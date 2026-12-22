import GaudisCrypt.Logic.StmtEquiv
import GaudisCrypt.Logic.ProofMemo
import GaudisCrypt.Logic.ECReport

/-!
# Judgments about statements, generically

Many proof steps change only the *statement* of a judgment — regrouping a sequence, inlining a
call — and prove the old statement equivalent to the new one, possibly along a renaming lens
(`StmtWithHoles.Equiv`, `StmtWithHoles.EquivInLens`).  What differs between `hoareStmt`,
`phoareStmt` (and later the two sides of a relational judgment) is only how the judgment is
transported along that equivalence.  A `JudgmentDesc` records exactly that, and the steps are
implemented once, for every registered judgment:

* `Judgment.onStmt` — rewrite the statement with a `Stmt.Equiv` proof (`hoare_split`, …);
* `Judgment.inline` (`Logic/Inline.lean`) — rewrite along `EquivInLens`, reading the conditions
  through the renaming.

A judgment registers itself (`registerJudgment`) in a file that imports this one — the registry
is an environment extension, which exists only downstream of its declaring file; Hoare triples
register in `Logic/TacticMisc.lean`.  The generic steps find the descriptor from the goal's head
constant.
-/

namespace GaudisCrypt

open Lean Meta

/-- How a judgment about one statement is transported along an equivalence of statements.  A
relational judgment registers one descriptor per side (`side` 1 and 2): what a step does to one
side's statement, its transport lemmas and wp rules. -/
structure JudgmentDesc where
  /-- The head constant of the judgment (`hoareStmt`). -/
  head : Name
  /-- The side of a relational judgment this descriptor is about (1 or 2); 0 for a judgment
  about one statement. -/
  side : Nat := 0
  /-- The position of the statement among the head's arguments. -/
  stmtArg : Nat
  /-- `J … s' … → J … s …` from `s.Equiv s'`, conditions unchanged (`hoareStmt_of_equiv`).  Its
  arguments are found by unification: one of type `_.Equiv _` (or `EquivInLens`), and the
  judgment about `s'` last. -/
  equivLemma : Name
  /-- `J … s' … → J … s …` from `s.EquivInLens s' l`, with one equation
  `(fun τ => C (l.get τ)) = C'` per condition `C` (`hoareStmt_of_equivInLens`).  Arguments found
  as for `equivLemma`; each equation by its type. -/
  transportLemma : Name
  /-- Simp lemmas (theorems rewritten with, definitions unfolded) run on a condition after the
  inliner's own cleaning, e.g. to put an expectation in the form the judgment's tactics expect. -/
  condSimp : List Name := []
  /-- Simprocs run along with `condSimp`. -/
  condSimprocs : List Name := []
  /-- The position of the postcondition (the condition wp steps rewrite) among the head's
  arguments. -/
  postArg : Nat := 2
  /-- `J A s (fun σ => B (upd σ)) … → J A (s; d) B …` from `d.Det upd` (`Stmt.Det`): the wp rule
  for deterministic code, the same in every judgment.  Arguments by unification, the `Det` proof
  by its type, the judgment about `s` last. -/
  detLemma : Option Name := none
  /-- The judgment's rule for a trailing sampling `x <$ e`: `J A s ‹post'› … → J A (s; x <$ e) B …`.
  Judgment-specific (`∀ a ∈ support` for Hoare triples, an average for `phoare`). -/
  sampleLemma : Option Name := none
  /-- The judgment's rule for a trailing call without a specification, if it has one (`phoare`:
  the callee's expectation, symbolically). -/
  callLemma : Option Name := none
  /-- The judgment's rule for a trailing conditional that is not deterministic code (a call or a
  sampling in a branch), if it has one (`phoare`: the branches' expectations, by cases on the
  condition). -/
  ifLemma : Option Name := none
  /-- Simp lemmas (theorems rewritten with, definitions unfolded) and simprocs for the
  postcondition after each wp step: reads through writes, and whatever the judgment's
  conditions need. -/
  postSimp : List Name := []
  postSimprocs : List Name := []
  deriving Inhabited

/-- Add a descriptor to the registry: it replaces the one for the same head and side. -/
def addJudgmentDesc (m : NameMap (Array JudgmentDesc)) (d : JudgmentDesc) :
    NameMap (Array JudgmentDesc) :=
  let ds := ((m.find? d.head).getD #[]).filter (·.side != d.side) |>.push d
  m.insert d.head (ds.qsort (·.side < ·.side))

/-- The registered judgments, by head constant: one descriptor, or one per side. -/
initialize judgmentExt :
    SimplePersistentEnvExtension JudgmentDesc (NameMap (Array JudgmentDesc)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addJudgmentDesc
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl addJudgmentDesc m) {}
  }

/-- Register a judgment, or one side of a relational one (in the file that proves its transport
lemmas). -/
def registerJudgment (d : JudgmentDesc) : CoreM Unit :=
  modifyEnv (judgmentExt.addEntry · d)

/-- The descriptors of a goal's judgment (one per side), if its head is registered. -/
def judgmentOf? (ty : Lean.Expr) : CoreM (Option (Array JudgmentDesc)) := do
  let some c := ty.getAppFn.constName? | return none
  return (judgmentExt.getState (← getEnv)).find? c

/-! ## Deterministic statements

A statement is deterministic if it maps the state by a function `upd` and always terminates:
then its weakest precondition, for a postcondition of *any* kind, is the postcondition after
`upd`.  `Stmt.Det d upd` says this of the wp, which is all the rules use. -/

/-- `d` runs as the state update `upd`: its wp of any postcondition is that postcondition after
`upd`. -/
def Stmt.Det (d : Stmt) (upd : ProgramState → ProgramState) : Prop :=
  ∀ (f : Unit × ProgramState → ENNReal) (σ : ProgramState),
    (programDenotation d).wp f σ = f ((), upd σ)

theorem Stmt.Det.skip : Stmt.Det (StmtWithHoles.skip) id := fun f σ => by
  simp only [programDenotation, ProgramDenotation.skip, wp_pure, id]

theorem Stmt.Det.assign {α} (x : LValue α) (e : RValue α) :
    Stmt.Det (StmtWithHoles.assign x e) (fun σ => x.set (e.get σ) σ) := fun f σ => by
  simp only [StmtWithHoles.assign, RValue.pure, programDenotation, wp_bind, wp_get_g, wp_lift,
    wp_set_g, AsGetter.toG, RValue.get, LValue.set, AsSetter.toS, id_eq, expected_pure]

theorem Stmt.Det.seq {p q : Stmt} {up uq : ProgramState → ProgramState} (hp : Stmt.Det p up)
    (hq : Stmt.Det q uq) : Stmt.Det (StmtWithHoles.seq p q) (fun σ => uq (up σ)) := fun f σ => by
  simp only [programDenotation, wp_bind]
  rw [hp]
  exact hq f (up σ)

theorem Stmt.Det.ite {c : RValue Bool} {p q : Stmt}
    {up uq : ProgramState → ProgramState} (hp : Stmt.Det p up) (hq : Stmt.Det q uq) :
    Stmt.Det (StmtWithHoles.ifThenElse c p q) (fun σ => if c.get σ then up σ else uq σ) :=
  fun f σ => by
    simp only [programDenotation, wp_bind, wp_get_g, AsGetter.toG, RValue.get, id_eq, wp_ite]
    by_cases h : c.getter.get σ = true
    · simp only [RValue.get, h, if_true]; exact hp f σ
    · simp only [RValue.get, h, if_false]; exact hq f σ

/-- A read of a conditional state is the conditional of the reads — what a deterministic `if`
leaves in a postcondition (`Stmt.Det.ite` updates the state conditionally). -/
theorem Getter.get_ite {α m : Type*} (g : Getter α m) (c : Prop) [Decidable c] (a b : m) :
    g.get (if c then a else b) = if c then g.get a else g.get b :=
  apply_ite _ _ _ _

theorem ProgramState.globals_ite (c : Prop) [Decidable c] (a b : ProgramState) :
    (if c then a else b).globals = if c then a.globals else b.globals :=
  apply_ite _ _ _ _

/-- A statement with the `let`s on its spine substituted and metadata dropped. -/
partial def stripLets : Lean.Expr → Lean.Expr
  | .letE _ _ v b _ => stripLets (b.instantiate1 v)
  | .mdata _ b => stripLets b
  | e => e

/-- The state update of a deterministic statement, and the proof of `Stmt.Det`, built from its
syntax: assignments (resets included), `skip`, sequences and conditionals of those.  `none` for
anything else (sampling, calls, loops).  `let`s on the statement are zeta-reduced. -/
partial def detOf? (s : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let s := stripLets (← instantiateMVars s)
  match s.getAppFn.constName? with
  | some ``StmtWithHoles.skip =>
      let pf ← mkConstWithFreshMVarLevels ``Stmt.Det.skip
      return some (← mkAppOptM ``id #[mkConst ``ProgramState], pf)
  | some ``StmtWithHoles.assign =>
      let (x, e) := (s.getArg! 2, s.getArg! 3)
      let pf ← mkAppM ``Stmt.Det.assign #[x, e]
      let ty ← inferType pf
      return some (ty.appArg!, pf)
  | some ``StmtWithHoles.seq =>
      let some (_, hp) ← detOf? (s.getArg! 1) | return none
      let some (_, hq) ← detOf? (s.getArg! 2) | return none
      let pf ← mkAppM ``Stmt.Det.seq #[hp, hq]
      return some ((← inferType pf).appArg!, pf)
  | some ``StmtWithHoles.ifThenElse =>
      let some (_, hp) ← detOf? (s.getArg! 2) | return none
      let some (_, hq) ← detOf? (s.getArg! 3) | return none
      let pf ← mkAppOptM ``Stmt.Det.ite #[some (s.getArg! 1), none, none, none, none, some hp,
        some hq]
      return some ((← inferType pf).appArg!, pf)
  | _ => return none

/-- `decide` of equal propositions, whatever the instances. -/
theorem decide_congr_inst {p q : Prop} (h : p = q) (hp : Decidable p) (hq : Decidable q) :
    @decide p hp = @decide q hq := by
  subst h; congr

/-- `@decide p inst` ↦ `@decide p' inst'`, where `p'` is `p` simplified and `inst'` an instance
synthesized for it, or `Classical.propDecidable p'` if there is none.  Used by the inliner's
cleaning and by every tactic's `simpWithNames`.  Not left to `simp`'s
congruence: that re-synthesizes the instance too, and when it cannot (a condition decided
classically, as `open Classical in` decides an equality on a type without `DecidableEq`) it leaves
`p` alone, the reads in it keeping their wrappers. -/
simproc_decl reduceDecide (decide _) := fun e => do
  unless e.isAppOfArity ``decide 2 do return .continue
  let p := e.getArg! 0
  let r ← Simp.simp p
  if r.proof?.isNone && r.expr == p then return .continue
  let inst' ← match ← trySynthInstance (mkApp (mkConst ``Decidable) r.expr) with
    | .some i => pure i
    | _ => pure (mkApp (mkConst ``Classical.propDecidable) r.expr)
  let proof :=
    mkApp5 (mkConst ``GaudisCrypt.decide_congr_inst) p r.expr (← r.getProof) (e.getArg! 1) inst'
  return .done { expr := mkApp2 (mkConst ``decide) r.expr inst', proof? := some proof }

namespace Judgment

/-- The descriptors of the goal `g`'s judgment (one, or one per side of a relational judgment),
or an error naming the registered ones; with `side? = some i`, only side `i`'s. -/
def descsOf (g : MVarId) (side? : Option Nat := none) : MetaM (Array JudgmentDesc × Lean.Expr) := do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some ds ← judgmentOf? ty
    | let known := (judgmentExt.getState (← getEnv)).toList.map (·.1)
      throwError "not a goal about a statement judgment (registered: {known}):{indentExpr ty}"
  let ds ← match side? with
    | none => pure ds
    | some i =>
        let ds' := ds.filter (·.side == i)
        if ds'.isEmpty then
          throwError "the judgment `{ds[0]!.head}` has no side {i} \
            (sides: {ds.toList.map (·.side)})"
        pure ds'
  for d in ds do
    unless ty.getAppNumArgs > max d.stmtArg d.postArg do
      throwError "the judgment `{d.head}` is not fully applied:{indentExpr ty}"
  return (ds, ty)

/-- The descriptor of the goal `g`'s judgment, of side `side?` for a relational one (which then
has to be given). -/
def descOf (g : MVarId) (side? : Option Nat := none) : MetaM (JudgmentDesc × Lean.Expr) := do
  let (ds, ty) ← descsOf g side?
  let #[d] := ds
    | throwError "the judgment `{ds[0]!.head}` is relational: choose a side, `\{1}` or `\{2}`"
  return (d, ty)

/-- Run `step` on each side `side?` selects (all of them for `none`), in order, each time on the
goal the previous one left. -/
def forSides (side? : Option Nat) (g : MVarId) (step : Option Nat → MVarId → MetaM MVarId) :
    MetaM MVarId := do
  let (ds, _) ← descsOf g side?
  if ds.size == 1 then return ← step side? g
  let mut g := g
  for d in ds do g ← step (some d.side) g
  return g

/-- Simplify `e` with `simp only` over the declarations `decls` (theorems rewritten with,
definitions unfolded; the set built once for a file, `ProofMemo.simpTheoremsOf`) and the
simprocs `procs` along with the default ones.

`proofsOfRfl`: a rewrite by a lemma proved by `rfl` (`globals_rename_get`: the globals read
through a renaming of the locals are the state's) is recorded with its proof
(`implicitDefEqProofs := false`).  Without one, `simp` takes the two sides as equal by
definition, and where that has to be checked (a branch of an `if`, through `ite_congr`) the
unifier finds it out again, which for these lemmas it does by evaluating the renaming on the
whole state first: 68 s for one condition of `Handle.PFf_Cf`.  Not the default, because the two
ways differ on a `decide`: with a proof its instance is made again for the new proposition,
without one it stays as it was, about the old one, and the reads in it then do not generalize
(`TacticMisc.normDecide`); proofs are written on what the tactics leave there. -/
def simpWithNames (decls procs : List Name) (e : Lean.Expr) (proofsOfRfl : Bool := false) :
    MetaM Simp.Result :=
    StepProfile.step "simp (names)" do
  let thms ← ProofMemo.simpTheoremsOf decls
  let mut sp ← Simp.getSimprocs
  for n in ``reduceDecide :: procs do sp ← sp.add n (post := true)
  let ctx ← Simp.mkContext (config := { decide := true, implicitDefEqProofs := !proofsOfRfl })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx #[sp]).1

/-- Is `t` (up to instantiation) the type of a statement equivalence? -/
def isEquivType (t : Lean.Expr) : MetaM Bool := do
  let t ← whnfR (← instantiateMVars t)
  return t.isAppOf ``StmtWithHoles.EquivInLens || t.isAppOf ``StmtWithHoles.Equiv

/-- Apply the transport lemma `lem` of `d` to the goal `g` (of type `ty`) with the equivalence
proof `p`: unify the lemma's conclusion with the goal, the equivalence argument with `p`, and run
`solveEq` on each remaining equation argument; the judgment about the new statement is returned
as the new goal. -/
def applyTransport (d : JudgmentDesc) (lem : Name) (g : MVarId) (ty p : Lean.Expr)
    (solveEq : Lean.Expr → MetaM Simp.Result) : MetaM MVarId := StepProfile.step "transport" do
  let c ← mkConstWithFreshMVarLevels lem
  let (ms, _, concl) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq concl ty do
    throwError "`{lem}` does not apply to{indentExpr ty}"
  let some he ← ms.findM? fun m => do isEquivType (← inferType m)
    | throwError "`{lem}` has no statement-equivalence argument"
  unless ← isDefEq he p do
    throwError "`{lem}`: the equivalence{indentExpr (← inferType p)}\ndoes not fit"
  let some hJ := ms.back? | throwError "`{lem}` has no arguments"
  unless (← instantiateMVars (← inferType hJ)).isAppOf d.head do
    throwError "`{lem}`: its last argument is not a `{d.head}` judgment"
  -- the equations, one per condition: `(fun τ => C (l.get τ)) = ?C'`
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    let some (_, lhs, rhs) := t.eq? | continue
    let r ← solveEq lhs
    unless ← isDefEq rhs r.expr do
      throwError "`{lem}`: cannot set the condition{indentExpr rhs}"
    m.mvarId!.assign (← r.getProof)
  -- (the footprint proofs of the new statement's r- and l-values moved out of the term: the
  -- rewriting casts them, and they would grow with every step, `compactValueProofs`)
  let g' ← mkFreshExprSyntheticOpaqueMVar
    (← compactValueProofs (← instantiateMVars (← inferType hJ))) (← g.getTag)
  unless ← isDefEq hJ g' do throwError "`{lem}`: cannot set the new judgment"
  g.assign (← instantiateMVars (mkAppN c ms))
  return g'.mvarId!

/-- On a goal about a registered judgment: rewrite its statement with `f`, which returns the new
statement `s'` and a proof of `s.Equiv s'` (as `flattenSeq` and `HoareSplit.splitSeq` do), and
continue with the judgment about `s'`, conditions unchanged.  On a relational judgment, the
statement of side `side?`, or of each side in turn for `none`. -/
def onStmt (f : Lean.Expr → MetaM (Lean.Expr × Lean.Expr)) (g : MVarId)
    (side? : Option Nat := none) : MetaM MVarId :=
  forSides side? g fun side? g => g.withContext do
    let (d, ty) ← descOf g side?
    let (_, p) ← f (ty.getArg! d.stmtArg)
    applyTransport d d.equivLemma g ty p fun e => return { expr := e }

/-- A side selector in a tactic, `{1}` or `{2}`: the side of a relational judgment the tactic works
on (EasyCrypt's `wp{1}`, `inline{2}`).  Without it, a tactic works on every side. -/
syntax judgmentSide := "{" num "}"

/-- The side a `judgmentSide` selects. -/
def sideOf? (s? : Option (TSyntax ``judgmentSide)) : Option Nat :=
  s?.bind fun s => s.raw[1].isNatLit?

end Judgment

end GaudisCrypt
