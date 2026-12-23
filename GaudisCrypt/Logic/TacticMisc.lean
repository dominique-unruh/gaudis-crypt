import GaudisCrypt.Logic.Judgment
import GaudisCrypt.Logic.ECReport
import GaudisCrypt.Language.ModuleGlobals

/-!
# Meta helpers for statement rewriting

Generic pieces of the statement-rewriting tactics: exposing a statement's head (`openStmt`),
re-associating sequences (`flattenSeq`), and running a statement rewriter on the statement of a
Hoare triple (`hoareOnStmt`).  A rewriter returns its result together with a proof of
`StmtWithHoles.Equiv` (`Logic/StmtEquiv.lean`).  Users: `Inline.lean` and `HoareSplit.lean`.
-/

namespace GaudisCrypt.TacticMisc

open Lean Meta

/-! ## Exposing statements -/

/-- The statement heads a traversal stops at.  `call` is one: `whnf` would step through it to the
`call'` it is defined as, which spreads the callee over several arguments and no longer prints as
a call.  `applyLens` and `weaken` are the inliner's (`Inline.lean`, which imports this file), and
so are named unchecked. -/
def stmtHeads : Array Name :=
  #[``StmtWithHoles.skip, ``StmtWithHoles.sample, ``StmtWithHoles.call', ``StmtWithHoles.call,
    ``Stmt.call, ``StmtWithHoles.hole, ``StmtWithHoles.seq, ``StmtWithHoles.ifThenElse,
    ``StmtWithHoles.while, ``StmtWithHoles.assign,
    `GaudisCrypt.StmtWithHoles.applyLens, `GaudisCrypt.StmtWithHoles.weaken]

/-- Head reduction that keeps `let`s: beta, iota and projections only. -/
def whnfNoZeta (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with zeta := false, zetaDelta := false }) (whnfCore e)

/-- Expose a statement position: reduce until a statement head (or a `let`) is visible, without
zeta-reducing and without stepping through `assign` or `call`. -/
partial def openStmt (e : Lean.Expr) : MetaM Lean.Expr := do
  let e' ← whnfNoZeta e
  if e'.isLet then return e'
  if let some n := e'.getAppFn.constName? then
    if stmtHeads.contains n then return e'
  match ← unfoldDefinition? e' with
  | some e'' => openStmt e''
  | none => return e'

/-- The statement `s` resets locals (`reset_vars S`, what inlining a call leaves for the callee's
locals): not one of EC's statements, which inlines without them. -/
def isReset (s : Lean.Expr) : MetaM Bool := do
  let s ← openStmt s
  return s.isAppOf ``StmtWithHoles.assign && s.getAppArgs.any (·.isAppOf ``resetSetter)

/-- Whether each statement along the right spine of `s` is a reset (`isReset`), through the
`let`s of the locals. -/
partial def spineResets (s : Lean.Expr) : MetaM (List Bool) := do
  let s ← openStmt s
  if let .letE n ty val body _ := s then
    return ← withLetDecl n ty val fun fv => spineResets (body.instantiate1 fv)
  if s.isAppOfArity ``StmtWithHoles.seq 3 then
    return (← isReset (s.getArg! 1)) :: (← spineResets (s.getArg! 2))
  return [← isReset s]

/-- EC's statements of a spine (`spineResets`) as groups of ours: each with the resets just before
it (the sizes of the groups, in order). -/
def ecGroups (rs : List Bool) : Array Nat := Id.run do
  let mut out := #[]
  let mut pending := 0
  for r in rs do
    if r then pending := pending + 1
    else
      out := out.push (pending + 1)
      pending := 0
  if pending > 0 then out := out.push pending
  return out

/-- **EC's code gap `pos`** in the statement `s`, as our gap (the number of our statements before
it): `pos ≥ 0` after EC's first `pos` statements, `-k` after the `k`-th from the end (`-1`: after
the last); EC's statements are `ecGroups` (the resets inlining leaves belong to the statement
after them, so they are not counted). -/
def ecGapIn (pos : Int) (s : Lean.Expr) : MetaM Nat := do
  let gs := ecGroups (← spineResets s)
  let n := gs.size
  let gap : Int := if pos ≥ 0 then pos else n + pos + 1
  unless 0 ≤ gap ∧ gap ≤ n do
    throwError "position {pos} is outside a statement of {n} statements"
  return (gs.extract 0 gap.toNat).foldl (· + ·) 0

/-- Is this `skip`? -/
def isSkip (e : Lean.Expr) : Bool := e.isAppOf ``StmtWithHoles.skip

/-- Is this `_ <- e`, an assignment with no effect? -/
def isThrowawayAssign (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``StmtWithHoles.assign 4 && (e.getArg! 2).isAppOf ``Setter.throwaway

/-- `a.Equiv a`. -/
def mkEquivRefl (s : Lean.Expr) : MetaM Lean.Expr := mkAppM ``StmtWithHoles.Equiv.refl #[s]

/-! ## `flattenSeq` -/

/-- Concatenate two already right-nested sequences, dropping `skip`s and `_ <- e`s: returns the
result together with a proof of `(a.seq b).Equiv result`. -/
partial def concatSeq (a b : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  if isSkip a then return (b, ← mkAppM ``StmtWithHoles.Equiv.skip_seq #[b])
  if isSkip b then return (a, ← mkAppM ``StmtWithHoles.Equiv.seq_skip #[a])
  if isThrowawayAssign a then
    return (b, ← mkAppM ``StmtWithHoles.Equiv.throwaway_seq #[a.getArg! 3, b])
  if isThrowawayAssign b then
    return (a, ← mkAppM ``StmtWithHoles.Equiv.seq_throwaway #[a, b.getArg! 3])
  if a.isAppOfArity ``StmtWithHoles.seq 3 then
    let x := a.getAppArgs[1]!
    let y := a.getAppArgs[2]!
    let (r, p) ← concatSeq y b
    let p₁ ← mkAppM ``StmtWithHoles.Equiv.seq_assoc #[x, y, b]
    let p₂ ← mkAppM ``StmtWithHoles.EquivInLens.seq #[← mkEquivRefl x, p]
    let (r', p₃) ← if isSkip r then pure (x, ← mkAppM ``StmtWithHoles.Equiv.seq_skip #[x])
      else do let s ← mkAppM ``StmtWithHoles.seq #[x, r]; pure (s, ← mkEquivRefl s)
    return (r', ← mkAppM ``StmtWithHoles.Equiv.trans
      #[← mkAppM ``StmtWithHoles.Equiv.trans #[p₁, p₂], p₃])
  let s ← mkAppM ``StmtWithHoles.seq #[a, b]
  return (s, ← mkEquivRefl s)

/-- Re-associate `seq` to the right and drop `skip`s and `_ <- e`s, returning the result and a
proof of `‹input›.Equiv result`.  Never fails; `if`s are not otherwise touched. -/
partial def flattenSeq (s₀ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let s ← openStmt s₀
  match s with
  | .letE n ty val body _ =>
      withLetDecl n ty val fun fv => do
        let (r, p) ← flattenSeq (body.instantiate1 fv)
        return (← mkLetFVars #[fv] r (usedLetOnly := false),
                ← mkLetFVars #[fv] p (usedLetOnly := false))
  | _ =>
    let args := s.getAppArgs
    match s.getAppFn.constName? with
    | some ``StmtWithHoles.seq =>
        let (a, pa) ← flattenSeq args[1]!
        let (b, pb) ← flattenSeq args[2]!
        let (r, p) ← concatSeq a b
        let pseq ← mkAppM ``StmtWithHoles.EquivInLens.seq #[pa, pb]
        return (r, ← mkAppM ``StmtWithHoles.Equiv.trans #[pseq, p])
    | some ``StmtWithHoles.ifThenElse =>
        let (t, pt) ← flattenSeq args[2]!
        let (e, pe) ← flattenSeq args[3]!
        return (← mkAppM ``StmtWithHoles.ifThenElse #[args[1]!, t, e],
                ← mkAppM ``StmtWithHoles.Equiv.ifThenElse #[args[1]!, pt, pe])
    | some ``StmtWithHoles.while =>
        let (b, pb) ← flattenSeq args[2]!
        return (← mkAppM ``StmtWithHoles.while #[args[1]!, b],
                ← mkAppM ``StmtWithHoles.Equiv.while #[args[1]!, pb])
    | _ => return (s, ← mkEquivRefl s)

/-! ## Rewriting the statement of a triple -/

/-- The wp rule for trailing deterministic code (`Stmt.Det`), for Hoare triples. -/
theorem hoare_seq_det {A B : ProgramState → Prop} {s d : Stmt} {upd : ProgramState → ProgramState}
    (hd : Stmt.Det d upd) (h : hoareStmt A s (fun σ => B (upd σ))) :
    hoareStmt A (.seq s d) B :=
  hoare_seq (hoareStmt_of_wp fun σ hB => by
    rw [hd]
    exact Set.indicator_of_notMem (not_not.mpr hB) _) h

/-- The wp rule for a trailing sampling, for Hoare triples: every value in the support. -/
theorem hoare_seq_sample {α} {A B : ProgramState → Prop} {s : Stmt}
    {x : Setter α ProgramState} {e : Getter (SubProbability α) ProgramState}
    (h : hoareStmt A s (fun σ => ∀ a ∈ (e.get σ).support, B (x.set a σ))) :
    hoareStmt A (.seq s (.sample x e)) B :=
  hoare_seq (hoare_sample_wp x B) h

run_meta registerJudgment {
  head := ``hoareStmt
  stmtArg := 1
  equivLemma := ``hoareStmt_of_equiv
  transportLemma := ``hoareStmt_of_equivInLens }

/-- On a goal about a statement judgment (`hoareStmt A s B`, or any registered one): rewrite the
statement with `f`, which returns the new statement `s'` and a proof of `s.Equiv s'` (as
`flattenSeq` and `HoareSplit.splitSeq` do), and continue with the judgment about `s'`.  The
conditions are untouched — `conv` for the statement of a judgment (`Judgment.onStmt`). -/
def hoareOnStmt (f : Lean.Expr → MetaM (Lean.Expr × Lean.Expr)) (g : MVarId) : MetaM MVarId :=
  Judgment.onStmt f g

/-! ## Reads of the state as plain values

What the Hoare rules leave is a goal `∀ σ, … x.get σ …`: the state is only read, through lenses
(local variables, globals, anything else).  `generalizeReads` replaces each read by a universally
quantified value, giving `∀ x, … x …`; the same read, wherever it occurs, becomes the same value.

Only one direction is proved: the new goal implies the old one (a value for every read, not only
the values some state has).  So it is always sound, but the new goal can be strictly stronger: when
`σ` is still used elsewhere (it then stays, `∀ σ x, …`, with the link between `x` and `σ` cut), or
when two of the lenses overlap (a variable and a pair containing it, say), since their values are
then quantified independently.  For distinct variables and no other use of `σ`, nothing is lost. -/

/-- Wrappers a read is named through: the name comes from their last argument (the inner lens). -/
def readNameWrappers : List String :=
  ["chain", "chainGetter", "toGetter", "toG", "intoLocal", "intoGlobal", "liftLens"]

/-- Generic combinators a read is not named after. -/
def readNameStoplist : List String := ["mk", "pair", "fst", "snd", "id"]

/-- `s` as an identifier: only letters, digits, `_` and `'`, not starting with a digit, and `v`
if nothing is left (a made-up name like `@.x` becomes `x`). -/
def sanitizeName (s : String) : String :=
  let s := String.ofList (s.toList.filter fun c => c.isAlphanum || c == '_' || c == '\'')
  if s.isEmpty then "v" else if s.front.isDigit then "v" ++ s else s

/-- The parts of a name for the value a read through the getter `g` yields: the base name and,
for a variable of a module, the module.  The base name is the variable's name for a local or
global variable slot (`(varLens ⟨n, …⟩).intoLocal` / `.intoGlobal`, also spelled
`localVarLens n T`); else, through the wrappers of `readNameWrappers`, the last component of the
lens's head constant or the name of the local it is; else `v`.  The modules are the components
before the last of the head constant, the innermost first (`RO`, `F`, … for `F.RO.m`). -/
partial def readNameParts (g : Lean.Expr) : MetaM (String × List String) := do
  -- not `whnfR` on `g`: that turns `Lens.toGetter x` into the primitive projection `x.1`
  if let some n ← varName? g then return (sanitizeName n, [])
  match g.getAppFn with
  | .const c _ =>
      match c with
      | .str p s =>
          if readNameWrappers.contains s && g.getAppNumArgs > 0 then readNameParts g.appArg!
          else if readNameStoplist.contains s then return ("v", [])
          else return (sanitizeName s, prefixes p)
      | _ => return ("v", [])
  | .fvar x => return (sanitizeName (← x.getUserName).eraseMacroScopes.toString, [])
  | _ => return ("v", [])
where
  prefixes : Name → List String
    | .str p q => sanitizeName q :: prefixes p
    | _ => []
  varName? (l : Lean.Expr) : MetaM (Option String) := do
    let l ← whnfR l
    unless l.isAppOfArity ``Lens.intoLocal 2 || l.isAppOfArity ``Lens.intoGlobal 2 do
      return none
    let v ← whnfR l.appArg!
    unless v.isAppOfArity ``varLens 1 do return none
    let name ← whnfR v.appArg!
    unless name.isAppOfArity ``VariableName.mk 5 do return none
    let .lit (.strVal n) ← instantiateMVars (name.getArg! 0) | return none
    return some n

/-- The base name of `readNameParts`. -/
def readBaseName (g : Lean.Expr) : MetaM String := return (← readNameParts g).1

/-- `s` is the state `σ`, or its globals or locals. -/
def isStateOf (σ : FVarId) (s : Lean.Expr) : Bool :=
  s.isFVarOf σ ||
    ((s.isAppOfArity ``ProgramState.globals 1 || s.isAppOfArity ``ProgramState.locals 1)
      && s.appArg!.isFVarOf σ)

/-- `x.get s` for `x` a lens or getter into `ProgramState` or `VariableAssignment` (its type `X`):
a lens read through `Lens.toGetter`, and a read of the globals at `s.globals`.  `none` for any
other type. -/
def readOfContainer (X x s : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let X ← whnfR X
  let isLens := X.isAppOfArity ``Lens 2
  unless isLens || X.isAppOfArity ``Getter 2 do return none
  let M := X.appArg!
  let s ← if ← withReducible (isDefEq M (mkConst ``ProgramState)) then pure s
    else if ← withReducible (isDefEq M (mkConst ``VariableAssignment)) then
      pure (mkApp (mkConst ``ProgramState.globals) s)
    else return none
  let g ← if isLens then mkAppM ``Lens.toGetter #[x] else pure x
  return some (← mkAppM ``Getter.get #[g, s])

/-- One step of `unfoldReads` at `e`, if a rule applies.  Every rule is a definitional unfolding,
and fires only on a read of the state `σ` itself:

* `(Getter.mk f).get σ` ↦ `f σ`, and a `let` of the `CurrentState` (as `GaudiExpr[ ]` binds it)
  is substituted;
* `eval x` in the current state `⟨σ⟩` ↦ `x.get σ` (or `x.get σ.globals` for a global);
* `(AsGetter.toG x).get σ` ↦ `x.get σ`;
* `(x.pair y).get σ` ↦ `(x.get σ, y.get σ)`;
* `(x.chain Lens.fst).get σ` ↦ `(x.get σ).1`, and likewise for `Lens.snd`.

`eval`/`CurrentState` (`Syntax/ExpressionSyntax.lean`) are not imported here, so they are matched
by name. -/
partial def unfoldReadStep (σ : FVarId) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if e.isAppOfArity `GaudisCrypt.eval 5 then
    let cs := e.getArg! 3
    unless cs.isAppOfArity `GaudisCrypt.CurrentState.mk 1 && cs.appArg!.isFVarOf σ do
      return none
    return ← readOfContainer (← inferType (e.getArg! 4)) (e.getArg! 4) cs.appArg!
  unless e.isAppOfArity ``Getter.get 4 && isStateOf σ e.appArg! do return none
  let s := e.appArg!
  let g := e.getArg! 2
  if g.isAppOfArity ``Getter.mk 3 then
    let mut r := g.appArg!.beta #[s]
    while true do
      let .letE _ t v b _ := r | break
      unless t.isConstOf `GaudisCrypt.CurrentState do break
      r := b.instantiate1 v
    return some r
  if g.isAppOfArity ``AsGetter.toG 5 then
    return ← readOfContainer (← inferType g.appArg!) g.appArg! s
  unless g.isAppOfArity ``Lens.toGetter 3 do return none
  let l := g.appArg!
  let getAt (x s : Lean.Expr) : MetaM Lean.Expr := do
    mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x], s]
  if l.isAppOfArity ``Lens.pair 6 then
    return some (← mkAppM ``Prod.mk #[← getAt (l.getArg! 3) s, ← getAt (l.getArg! 4) s])
  if l.isAppOfArity ``Lens.chain 5 then
    let y := l.getArg! 4
    let fst := y.isAppOfArity ``Lens.fst 2
    unless fst || y.isAppOfArity ``Lens.snd 2 do return none
    let inner ← getAt (l.getArg! 3) s
    -- the component of a pair read directly, not as a projection of the pair
    if let some p ← unfoldReadStep σ inner then
      if p.isAppOfArity ``Prod.mk 4 then return some (p.getArg! (if fst then 2 else 3))
    return some (← mkAppM (if fst then ``Prod.fst else ``Prod.snd) #[inner])
  -- a pair or a component of one in the locals or globals: read it there
  if s.isFVarOf σ && (l.isAppOfArity ``Lens.intoGlobal 2 || l.isAppOfArity ``Lens.intoLocal 2) then
    let x := l.appArg!
    if x.isAppOfArity ``Lens.pair 6 || x.isAppOfArity ``Lens.chain 5 then
      let part := if l.isAppOfArity ``Lens.intoGlobal 2 then ``ProgramState.globals
        else ``ProgramState.locals
      return some (← getAt x (mkApp (mkConst part) s))
  return none

/-- Is `L` a renaming of the locals, by its form: `Flatten.trafo`, `Flatten.emb`,
`Flatten.rename ren`, `ProgramState.mapLocal m`, and chains of them?  Its reads keep the globals
(`globals_chain_get`, `globals_trafo_get`, …, by `rfl`). -/
partial def isLocalsRenaming (L : Lean.Expr) : Bool :=
  let L := L.consumeMData
  L.isConstOf `GaudisCrypt.Flatten.trafo || L.isConstOf `GaudisCrypt.Flatten.emb ||
    L.isAppOfArity `GaudisCrypt.Flatten.rename 1 ||
    L.isAppOfArity `GaudisCrypt.ProgramState.mapLocal 1 ||
    (L.isAppOfArity ``Lens.chain 5 && isLocalsRenaming (L.getArg! 3) &&
      isLocalsRenaming (L.getArg! 4))

/-- `s` with the renamings of the locals it is read through stripped (`(L.get s').globals` is
`s'.globals` for such an `L`), if what is left is the state `σ`. -/
partial def stripLocalsRenamings? (σ : FVarId) (s : Lean.Expr) : Option Lean.Expr :=
  let s := s.consumeMData
  if s.isFVarOf σ then some s
  else if s.isAppOfArity ``Getter.get 4 && (s.getArg! 2).isAppOfArity ``Lens.toGetter 3 &&
      isLocalsRenaming (s.getArg! 2).appArg! then stripLocalsRenamings? σ s.appArg!
  else none

/-- The globals of `σ` read through renamings of the locals (what an inlined call leaves,
`((Flatten.rename r).chain Flatten.trafo).get σ`) as `σ.globals`, by their form.  A definitional
rewrite, but one `isDefEq` would take long to confirm: it compares the renamed state with `σ`
first, field by field, and the locals differ (half a minute on SHA-3's `Gcol`). -/
def foldRenameGlobals (σ : FVarId) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun t =>
    let s? := if t.isAppOfArity ``ProgramState.globals 1 then some t.appArg!
      else match t with
        | .proj ``ProgramState 0 s => some s
        | _ => none
    match s? with
    | some s =>
      if s.consumeMData.isFVarOf σ then none
      else (stripLocalsRenamings? σ s).map (mkApp (mkConst ``ProgramState.globals))
    | none => none

/-- `foldRenameGlobals` on the target of `g`, for the states `σs`, without a definitional check
(see there). -/
def foldRenameGlobalsGoal (g : MVarId) (σs : Array FVarId) : MetaM MVarId :=
    StepProfile.step "reads: fold renamed globals" do
  let ty ← instantiateMVars (← g.getType)
  let ty' := σs.foldl (fun e σ => foldRenameGlobals σ e) ty
  if ty' == ty then return g
  g.replaceTargetDefEq ty'

/-- Unfold the reads of `σ` in `e` that are not reads of a lens or getter as it is, but of
an expression built around them (`unfoldReadStep`), until none is left: what remains are reads
`x.get σ` (or `x.get σ.globals`) of the lenses and getters themselves.  A definitional rewrite. -/
def unfoldReads (σ : FVarId) (e : Lean.Expr) (foldRenames : Bool := true) : MetaM Lean.Expr :=
  StepProfile.step "reads: unfold" do
  -- every rule of `unfoldReadStep`, and the folding of the renamed globals, is about a term
  -- that names one of these constants: without them there is nothing to unfold (and the walk
  -- below opens every binder of `e`)
  let forms : List Name := [`GaudisCrypt.eval, ``Getter.mk, ``AsGetter.toG, ``Lens.pair,
    ``Lens.chain, `GaudisCrypt.Flatten.trafo, `GaudisCrypt.Flatten.emb,
    `GaudisCrypt.Flatten.rename]
  if (e.find? fun t => match t with
      | .const c _ => forms.contains c
      | _ => false).isNone then return e
  Meta.transform e (post := fun e => do
    -- the globals of the state an inlined call renamed (`(Flatten.rename r).chain Flatten.trafo`,
    -- `Flatten.emb`): renaming touches the locals only, they are the state's globals (by `rfl`,
    -- `globals_chain_get`, …); generalized as a state of its own they would be unrelated to them
    if foldRenames && e.isAppOfArity ``ProgramState.globals 1 then
      let a := e.appArg!
      if a.isAppOfArity ``Getter.get 4 && isStateOf σ a.appArg! &&
          ((a.getArg! 2).find? fun t => t.isConstOf `GaudisCrypt.Flatten.trafo ||
            t.isConstOf `GaudisCrypt.Flatten.emb || t.isAppOf `GaudisCrypt.Flatten.rename).isSome then
        let s := a.appArg!
        let r := mkApp (mkConst ``ProgramState.globals) s
        if (← inferType s).isConstOf ``ProgramState then
          if ← withDefault (isDefEq e r) then return .visit r
    match ← unfoldReadStep σ e with
    | some r => return .visit r
    | none => return .done e)

/-- The state of `collectReadsOf`: the reads found (in order, and as a set) and the subterms
looked at. -/
structure ReadsFound where
  reads : Array Lean.Expr
  found : Std.HashSet Lean.Expr
  seen : Std.HashSet Lean.Expr := {}

/-- `collectReadsOf`, a subterm looked at once. -/
partial def collectReadsGo (σ : FVarId) (e : Lean.Expr) : StateM ReadsFound Unit := do
  -- a read of `σ` mentions `σ`
  unless e.hasFVar do return
  if e.isAppOfArity ``Getter.get 4 && isStateOf σ e.appArg! && !e.hasLooseBVars
      && !(e.getArg! 2).containsFVar σ then
    modify fun s =>
      if s.found.contains e then s
      else { s with reads := s.reads.push e, found := s.found.insert e }
  else
    let fresh ← modifyGet fun s =>
      if s.seen.contains e then (false, s) else (true, { s with seen := s.seen.insert e })
    unless fresh do return
    match e with
    | .app f a => collectReadsGo σ f; collectReadsGo σ a
    | .lam _ t b _ | .forallE _ t b _ => collectReadsGo σ t; collectReadsGo σ b
    | .letE _ t v b _ => collectReadsGo σ t; collectReadsGo σ v; collectReadsGo σ b
    | .mdata _ b | .proj _ _ b => collectReadsGo σ b
    | _ => pure ()

/-- The reads `Getter.get g s` in `e`, `s` the state `σ` or its globals or locals, in order of
appearance, without syntactic duplicates.  Only closed ones (a read under a binder that mentions the
bound variable cannot be generalized), and only through a getter that does not itself mention
`σ`.  A subterm is looked at once, however often it occurs: the conditions the rules build share
their subterms, and are far larger written out as trees. -/
def collectReadsOf (σ : FVarId) (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  (Id.run ((collectReadsGo σ e).run { reads := acc, found := acc.foldl (·.insert ·) {} })).2.reads

/-- The state of `binderNamesIn`: the names found (in order, and as a set) and the subterms
looked at. -/
structure NamesFound where
  names : Array String
  found : Std.HashSet String
  seen : Std.HashSet Lean.Expr := {}

/-- Add the binder name `n`, if it is new. -/
def NamesFound.add (s : NamesFound) (n : Name) : NamesFound :=
  let n := n.eraseMacroScopes.toString
  if s.found.contains n then s else { s with names := s.names.push n, found := s.found.insert n }

/-- `binderNamesIn`, a subterm looked at once. -/
partial def binderNamesGo (e : Lean.Expr) : StateM NamesFound Unit := do
  if e.isApp || e.isBinding || e.isLet || e.isMData || e.isProj then
    let fresh ← modifyGet fun s =>
      if s.seen.contains e then (false, s) else (true, { s with seen := s.seen.insert e })
    unless fresh do return
    match e with
    | .app f a => binderNamesGo f; binderNamesGo a
    | .lam n t b _ | .forallE n t b _ => modify (·.add n); binderNamesGo t; binderNamesGo b
    | .letE n t v b _ =>
        modify (·.add n); binderNamesGo t; binderNamesGo v; binderNamesGo b
    | .mdata _ b | .proj _ _ b => binderNamesGo b
    | _ => pure ()

/-- The binder names inside `e` (each once), so that a new name does not shadow them. -/
def binderNamesIn (e : Lean.Expr) (acc : Array String := #[]) : Array String :=
  (Id.run ((binderNamesGo e).run { names := acc, found := acc.foldl (·.insert ·) {} })).2.names

/-- The variable a read `x.get s` reads, where that can be read off its form: the state
variable, whether it is in its globals, and the variable's name.  Each such read is
`σ.globals ⟨n, …⟩` or `σ.locals ⟨n, …⟩` once unfolded (`varLens`, `Lens.intoGlobal`,
`Lens.intoLocal`, `localVarLens`), so two of them with different answers are not equal by
definition, at any transparency.  `none` for any other read. -/
def readKey? (r : Lean.Expr) : MetaM (Option (FVarId × Bool × String)) := do
  unless r.isAppOfArity ``Getter.get 4 do return none
  let g := r.getArg! 2
  unless g.isAppOfArity ``Lens.toGetter 3 do return none
  let x := g.appArg!
  let s := r.appArg!
  -- the state, and the lens into its globals or its locals
  let some (σ, glob, y) := (show Option (FVarId × Bool × Lean.Expr) from
      match s with
      | .fvar σ =>
          if x.isAppOfArity ``Lens.intoGlobal 2 then some (σ, true, x.appArg!)
          else if x.isAppOfArity ``Lens.intoLocal 2 then some (σ, false, x.appArg!)
          else if x.isAppOfArity ``localVarLens 5 then
            some (σ, false, mkApp (mkConst ``varLens) (mkApp5 (mkConst ``VariableName.mk)
              (x.getArg! 0) (x.getArg! 1) (x.getArg! 2) (x.getArg! 3) (x.getArg! 4)))
          else none
      | .app (.const ``ProgramState.globals _) (.fvar σ) => some (σ, true, x)
      | .app (.const ``ProgramState.locals _) (.fvar σ) => some (σ, false, x)
      | .proj ``ProgramState 0 (.fvar σ) => some (σ, true, x)
      | .proj ``ProgramState 1 (.fvar σ) => some (σ, false, x)
      | _ => none)
    | return none
  -- the variable: `varLens ⟨n, …⟩`, or a name for one (a `global_var`)
  let mut y := y
  for _ in [0:4] do
    if y.isAppOfArity ``varLens 1 then
      let v := y.appArg!
      if v.isAppOfArity ``VariableName.mk 5 then
        if let .lit (.strVal n) := v.getArg! 0 then return some (σ, glob, n)
      return none
    let y' ← whnfR y
    if y' == y then return none
    y := y'
  return none

/-- The answers of `readKey?`, by read. -/
abbrev ReadKeys := Std.HashMap Lean.Expr (Option (FVarId × Bool × String))

/-- Are the reads `r₁` and `r₂` different by their form (`readKey?`)?  Then they need not be
compared: the comparison (unfolding both) says no. -/
def readsDifferByForm (keys : IO.Ref ReadKeys) (r₁ r₂ : Lean.Expr) : MetaM Bool := do
  let key (r : Lean.Expr) : MetaM (Option (FVarId × Bool × String)) := do
    if let some k := (← keys.get)[r]? then return k
    let k ← readKey? r
    keys.modify (·.insert r k)
    return k
  match ← key r₁, ← key r₂ with
  | some k₁, some k₂ => return k₁ != k₂
  | _, _ => return false

/-! ### `generalize`, for reads

`MVarId.generalize` abstracts one term after the other with `kabstract`, which walks the goal as
a tree: a subterm that occurs a hundred times is walked a hundred times, for each of the fifty
reads (half a second for one `skip` in SHA-3's `Handle`).  For reads the same result is found in
one pass over the goal's distinct subterms. -/

/-- Is `e` a term `kabstract` compares with a read `Getter.get g s`: without bound variables,
its head `Getter.get` with four arguments, as `kabstract` reads heads (`Expr.toHeadIndex`,
`Expr.headNumArgs`: through applications, `let`s and annotations)? -/
def isReadShaped (e : Lean.Expr) : Bool :=
  (e.isApp || e.isMData || e.isLet) && !e.hasLooseBVars && e.headNumArgs == 4 &&
    e.toHeadIndex == .const ``Getter.get

/-- The state of `readShapedGo`: the read-shaped subterms found, whether one of them has another
inside, and for the subterms looked at whether a read-shaped one occurs in them. -/
structure ReadShaped where
  found : Std.HashSet Lean.Expr := {}
  nested : Bool := false
  seen : Std.HashMap Lean.Expr Bool := {}

/-- The read-shaped subterms of `e` (a subterm looked at once): does one occur in `e`? -/
partial def readShapedGo (e : Lean.Expr) : StateM ReadShaped Bool := do
  unless e.isApp || e.isBinding || e.isLet || e.isMData || e.isProj do return false
  if let some r := (← get).seen[e]? then return r
  let inner ← match e with
    | .app f a => do
        let x ← readShapedGo f
        let y ← readShapedGo a
        pure (x || y)
    | .lam _ t b _ | .forallE _ t b _ => do
        let x ← readShapedGo t
        let y ← readShapedGo b
        pure (x || y)
    | .letE _ t v b _ => do
        let x ← readShapedGo t
        let y ← readShapedGo v
        let z ← readShapedGo b
        pure (x || y || z)
    | .mdata _ b | .proj _ _ b => readShapedGo b
    | _ => pure false
  let here := isReadShaped e
  if here then
    modify fun s => { s with found := s.found.insert e, nested := s.nested || inner }
  modify fun s => { s with seen := s.seen.insert e (here || inner) }
  return here || inner

/-- **`g.generalize args` for reads**, with the same result: the goal `∀ x₁ … xₙ, T'`, every
subterm of the goal `T` that is one of the reads `args` up to instances transparency replaced by
the variable of that read (of the last such read, as `generalize` abstracts the last one
first), and the same error if `∀ x₁ … xₙ, T'` is not type correct.

Where this is not `generalize`'s result for sure, `generalize` itself is run: an argument that
is not read-shaped, a metavariable in the goal (the comparisons could assign it, in another
order), a read-shaped subterm inside another one (which of the two is abstracted depends on the
order of `generalize`'s passes). -/
def generalizeReadsAs (g : MVarId) (args : Array GeneralizeArg) :
    MetaM (Array FVarId × MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let es ← args.mapM fun a => instantiateMVars a.expr
  let plain := args.all (·.hName?.isNone) && es.all isReadShaped && !target.hasExprMVar &&
    !es.any (·.hasExprMVar)
  let (_, st) := Id.run ((readShapedGo target).run {})
  unless plain && !st.nested do return ← g.generalize args
  g.checkNotAssigned `generalize
  let tag ← g.getTag
  -- the read each read-shaped subterm is abstracted as: the last one it is equal to
  let n := es.size
  let keys ← IO.mkRef ({} : ReadKeys)
  let mut cls : Std.HashMap Lean.Expr Nat := {}
  for c in st.found do
    for k in [0:n] do
      let j := n - 1 - k
      if c == es[j]! then
        cls := cls.insert c j
        break
      -- (two reads of different variables are not compared: `readsDifferByForm`)
      if ← readsDifferByForm keys c es[j]! then continue
      if ← withTransparency .instances (isDefEq c es[j]!) then
        cls := cls.insert c j
        break
  let mut infos : Array (Name × (Array Lean.Expr → MetaM Lean.Expr)) := #[]
  for a in args, e in es do
    let ty ← instantiateMVars (← inferType e)
    let x ← match a.xName? with
      | some x => pure x
      | none => mkFreshUserName `x
    infos := infos.push (x, fun _ => pure ty)
  let targetNew ← withLocalDeclsD infos fun ys => do
    let body := target.replace fun e =>
      if isReadShaped e then (cls[e]?).map (ys[·]!) else none
    mkForallFVars ys body
  unless ← isTypeCorrect targetNew do
    throwTacticEx `generalize g m!"result is not type correct{indentExpr targetNew}"
  let mvarNew ← mkFreshExprSyntheticOpaqueMVar targetNew tag
  g.assign (mkAppN mvarNew (args.map (·.expr)))
  mvarNew.mvarId!.introNP n

/-- `base`, or `base1`, `base2`, … if taken. -/
def freshIn (used : Array String) (base : String) : String := Id.run do
  if !used.contains base then return base
  let mut i := 1
  while used.contains (base ++ toString i) do i := i + 1
  return base ++ toString i

/-- Names for the values of reads, given each read's base name, modules (innermost first) and
suffix (the side of a relational judgment, or none): the base name with the suffix (`m`, `m₁`).
Where that name is taken, in `used` or by another of the reads, a variable of a module is named
with the module (`RO_m`, `RO_m₁`), and with the modules further out as far as needed to tell it
from the context and from the other reads of that name (`F_RO_m`, `F2_RO_m`), so that its name
does not depend on a number.  A name still taken is numbered (`freshIn`). -/
def readValueNames (used : Array String) (parts : Array (String × List String × String)) :
    Array String := Id.run do
  let plain := parts.map fun (b, _, sfx) => b ++ sfx
  let qual (b : String) (qs : List String) (k : Nat) (sfx : String) : String :=
    "_".intercalate ((qs.take k).reverse ++ [b]) ++ sfx
  let mut taken := used
  let mut out : Array String := #[]
  for (b, qs, sfx) in parts do
    let n := b ++ sfx
    let mut cand := n
    if !qs.isEmpty && (used.contains n || plain.count n > 1) then
      let mut k := 1
      cand := qual b qs k sfx
      -- another read of the same name, of another variable, that this qualification does not
      -- tell apart
      let same (c : String) (k : Nat) : Bool := parts.any fun (b', qs', sfx') =>
        b' ++ sfx' == n && qs' != qs && qual b' qs' k sfx' == c
      while k < qs.length && (used.contains cand || same cand k) do
        k := k + 1
        cand := qual b qs k sfx
    let name := freshIn taken cand
    taken := taken.push name
    out := out.push name
  return out

/-- The `Decidable` instances under `decide p` re-synthesized for `p` as it stands: simplifying
the reads in `p` (`simp_reads`) leaves the instance about the old `p` — equal by unfolding, but
not at instances transparency, so that rewriting or generalizing a read through the `decide`
fails ("not type-correct").  Each instance is replaced by the synthesized one when the two are
equal by definition (a `change`). -/
def normDecide (e : Lean.Expr) : MetaM Lean.Expr := do
  -- nothing to do without a `decide` (the walk opens every binder of `e`)
  if (e.find? (·.isAppOfArity ``Decidable.decide 2)).isNone then return e
  Meta.transform e (post := fun t => do
    if t.isAppOfArity ``Decidable.decide 2 then
      let p := t.getArg! 0
      let i := t.getArg! 1
      if p.hasLooseBVars then return .continue
      try
        let j ← synthInstance (mkApp (mkConst ``Decidable) p)
        if j != i then
          if ← withDefault (isDefEq i j) then
            return .done (mkApp2 (mkConst ``Decidable.decide) p j)
      catch _ => pure ()
    return .continue)

/-- `normDecide` on the goal (a `change`). -/
def normDecideGoal (g : MVarId) : MetaM MVarId :=
    StepProfile.step "reads: decide instances" <| g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty' ← normDecide ty
  if ty' == ty then return g
  g.replaceTargetDefEq ty'

/-- The instance `i : Decidable c'` re-made for `c` (`c'` an older spelling of `c`): the same
instance constant with its arguments read off `c` (`instDecidableAnd`, `Int.decLe`,
`Classical.propDecidable`, …), the `Decidable` arguments re-made the same way; if `i` is not of
that shape, the synthesized instance of `c`.  (The instance's own structure first: a synthesized
instance in place of a classical one is not equal to it by definition.) -/
partial def respellInst (c i : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let s ← saveState
  if let some j ← sameHead then return some j
  s.restore
  try
    return some (← synthInstance (mkApp (mkConst ``Decidable) c))
  catch _ => return none
where
  sameHead : MetaM (Option Lean.Expr) := do
    let f := i.getAppFn
    unless f.isConst do return none
    let args := i.getAppArgs
    let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType f) (some args.size)
    unless ms.size == args.size do return none
    unless ← isDefEq ty (mkApp (mkConst ``Decidable) c) do return none
    for m in ms, a in args do
      unless (← instantiateMVars m).isMVar do continue
      let mt ← whnfR (← instantiateMVars (← inferType m))
      let mut v := a
      if mt.isAppOfArity ``Decidable 1 then
        let some v' ← respellInst (mt.getArg! 0) a | return none
        v := v'
      unless ← isDefEq m v do return none
    return some (← instantiateMVars (mkAppN f ms))

/-- The `Decidable` instance of every `decide c` and `if c then … else …` re-made for `c` as it
stands (`respellInst`), replaced when equal by definition.  `TacticMisc.normDecide` does the
synthesized case for `decide`; this also covers `if`, and instances that are not synthesized
(a classical one, a conjunction with a classical part). -/
def normInst (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun t => do
    let fn := t.getAppFn
    let k? := if fn.isConstOf ``Decidable.decide && t.getAppNumArgs == 2 then some 0
      else if (fn.isConstOf ``ite || fn.isConstOf ``dite) && t.getAppNumArgs ≥ 3 then some 1
      else none
    let some k := k? | return .continue
    let args := t.getAppArgs
    let c := args[k]!
    let i := args[k + 1]!
    if c.hasLooseBVars || i.hasLooseBVars then return .continue
    let some j ← respellInst c i | return .continue
    if j == i then return .continue
    if ← withDefault (isDefEq i j) then
      return .done (mkAppN fn (args.set! (k + 1) j))
    return .continue)

/-- `normInst` under the leading states of a goal `∀ σ₁ … σₙ : ProgramState, P` (the instances
in `P` mention the states, so they are re-made with the states in the context). -/
def normInstUnderStates (g : MVarId) : MetaM MVarId := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let rec count (t : Lean.Expr) (n : Nat) : Nat := match t with
    | .forallE _ dom b _ => if dom.isConstOf ``ProgramState then count b (n + 1) else n
    | _ => n
  let n := count ty 0
  if n == 0 then return g
  let (σs, g) ← g.introNP n
  let g ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let ty' ← normInst ty
    if ty' == ty then pure g else g.replaceTargetDefEq ty'
  let (_, g) ← g.revert σs (preserveOrder := true)
  return g

/-- Strict mode (`set_option ec.strict true`, `Logic/ECReport.lean`): a fallback is an error, and
a goal a rule leaves about the states whose reads do not generalize gets its instances normalized
(`normInst`) and is tried again. -/
def isStrict : CoreM Bool := return ec.strict.get (← getOptions)

/-- Concrete `glob` now builds a tuple of getters directly. Split it before
generalizing reads, just as for a tuple recovered from a footprint. -/
private def hasGlobTuple (e : Lean.Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``Footprint.touched_getter 2 ||
    t.isAppOfArity ``Getter.pair 5).isSome

/-- A region of variables, `X.footprint = R` (`X` their `Lens.pair`): equal on it is equal on
`X` (EC's `={glob C}` as `={C.c, C.queries}`). -/
theorem touched_getter_eq_iff_of_lens {β : Type} {X : Lens β VariableAssignment}
    {R : Footprint VariableAssignment} (hR : X.footprint = R) (a b : VariableAssignment) :
    (R.touched_getter.get a = R.touched_getter.get b) = (X.get a = X.get b) := by
  subst hR; exact propext (Lens.footprint_touched_getter_eq_iff X a b)

/-- The variables' lens of a region of variables `x₁.footprint ⊔ (x₂.footprint ⊔ …)`: their
`Lens.pair`. -/
partial def regionLens? (R : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let R ← instantiateMVars R
  if R.isAppOfArity ``Lens.footprint 3 then return some R.appArg!
  if R.getAppNumArgs ≥ 2 then
    let n := R.getAppNumArgs
    if R.isAppOf ``Max.max || R.isAppOf ``SemilatticeSup.sup then
      let some a ← regionLens? (R.getArg! (n - 2)) | return none
      let some b ← regionLens? (R.getArg! (n - 1)) | return none
      try
        -- `Lens.pair a b`, its instance `[Lens.Disjoint a b]` (trailing) synthesized
        let p ← mkAppM ``Lens.pair #[a, b]
        let .forallE _ d _ _ ← whnf (← inferType p) | return some p
        return some (mkApp p (← synthInstance d))
      catch _ => return none
  return none

/-- **EC's `glob M` of a concrete module given by its code**: for a region `R` (`FVP.fvP M`), a
proof of `∀ a b, (R.touched_getter.get a = R.touched_getter.get b) = (X.get a = X.get b)`, `X` the
pair of the variables `M` writes (`Logic/GlobWrites.lean` sets it: the reading needs the module
footprint tactics, which come later than this file). -/
initialize globRegionHook : IO.Ref (Lean.Expr → MetaM (Option Lean.Expr)) ←
  IO.mkRef fun _ => pure none

/-- A region of variables `x₁.footprint ⊔ (x₂.footprint ⊔ …)` (the region a call rule keeps
equal for `={x₁, x₂, …}`, or a concrete module's): its equalities `R.touched_getter.get a = R.touched_getter.get b` as the
variables' (`={C.c, C.queries}`: `touched_getter_eq_iff_of_lens` with their `Lens.pair`, the tuple
taken apart), before the reads are generalized (a generalized region would be a value unrelated
to the variables).  Nothing if no such region occurs. -/
def globTuples (g : MVarId) : MetaM MVarId :=
    StepProfile.step "reads: glob tuples" <| g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- nothing to do without a region (the walk below opens every binder of the goal)
  unless hasGlobTuple ty do return g
  let mut thms : SimpTheorems := {}
  let mut found := (ty.find? (·.isAppOfArity ``Getter.pair 5)).isSome
  if found then thms ← thms.addConst ``Getter.pair_get
  let mut seen : Array Lean.Expr := #[]
  let cands := (← (Meta.transform (m := StateT (Array Lean.Expr) MetaM) ty (pre := fun e => do
    if e.isAppOfArity ``Footprint.touched_getter 2 then
      modify (·.push e.appArg!)
    return .continue)).run #[]).2
  for R in cands do
    if seen.contains R || R.hasLooseBVars then continue
    seen := seen.push R
    let some X ← regionLens? R | do
      -- a concrete module's region, read off its code
      let some pf ← (try (← globRegionHook.get) R catch _ => pure none) | continue
      thms ← thms.add (.other (← mkFreshUserName `globTuple)) #[] pf
      found := true
      continue
    -- `X.footprint = R`, by `Footprint.lens_pair`
    let lhs ← mkAppM ``Lens.footprint #[X]
    let hR ← try
        let t ← ({} : SimpTheorems).addConst ``Footprint.lens_pair
        let ctx ← Simp.mkContext (simpTheorems := #[t]) (congrTheorems := ← getSimpCongrTheorems)
        let (r, _) ← simp lhs ctx
        unless ← isDefEq r.expr R do failure
        r.getProof
      catch _ => continue
    let pf ← mkAppM ``touched_getter_eq_iff_of_lens #[hR]
    let pf ← mkLambdaFVars #[] pf
    thms ← thms.add (.other (← mkFreshUserName `globTuple)) #[] pf
    found := true
  if !found then return g
  thms ← thms.addConst ``Prod.mk.injEq
  thms ← thms.addDeclToUnfold ``Lens.pair
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp ty ctx
  if r.expr == ty then return g
  applySimpResultToTarget g ty r

/-- `globTuples` on the target and on every hypothesis mentioning a region's `touched_getter`
(each reverted, rewritten, and introduced again under its name). -/
def globTuplesAll (g : MVarId) : MetaM MVarId := do
  let g ← globTuples g
  -- the hypotheses mentioning a region, reverted together (their ids change on reverting)
  let hs ← g.withContext do
    let mut hs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if hasGlobTuple t then hs := hs.push d.fvarId
    pure hs
  if hs.isEmpty then return g
  let (fvs, g1) ← g.revert hs (preserveOrder := true)
  let g2 ← globTuples g1
  let (_, g3) ← g2.introNP fvs.size
  return g3

/-- On a goal `∀ σ : ProgramState, P σ`: first unfold the reads of `σ` through expressions,
pairs and the like down to reads of lenses and getters (`unfoldReads`), then generalize every read
`g.get σ` (or `g.get σ.globals`) to a universally quantified value (named by `readValueNames`,
against the context, the goal's binders and each other).  Reads that agree up to reducible
unfolding become one value.  If `σ` is then unused it is dropped, giving `∀ m x …, P'`; otherwise
it stays in front, `∀ σ m x …, P'`.  With no read left, only the unfolding is done (and `σ`
dropped if unused).  Atomic: if it fails, nothing is assigned (callers fall back to the goal as
it was, and a half-done assignment would lose the new goal). -/
def generalizeReads (g : MVarId) : MetaM MVarId :=
    StepProfile.step "generalizeReads" <| commitIfNoEx <| g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let .forallE _ dom _ _ := ty
    | throwError "generalizeReads: expected a goal `∀ σ : ProgramState, …`, got{indentExpr ty}"
  unless ← isDefEq dom (mkConst ``ProgramState) do
    throwError "generalizeReads: the first binder is not a `ProgramState`:{indentExpr ty}"
  let (σ, g) ← g.intro1
  let g ← g.withContext (foldRenameGlobalsGoal g #[σ])
  g.withContext do
    let ty ← unfoldReads σ (← instantiateMVars (← g.getType))
    let g ← StepProfile.step "reads: change" (g.change ty)
    let g ← try globTuples g catch _ => pure g
    let body ← instantiateMVars (← g.getType)
    let mut used := binderNamesIn body
    for d in ← getLCtx do
      used := used.push d.userName.eraseMacroScopes.toString
    let mut reads : Array Lean.Expr := #[]
    let keys ← IO.mkRef ({} : ReadKeys)
    for r in collectReadsOf σ body do
      -- `generalize` abstracts up to instances-transparency defeq, so a read that agrees with
      -- an earlier one is taken by it, and would only leave an unused variable behind
      -- (reads of different variables are not compared: `readsDifferByForm`)
      if ← reads.anyM fun r' => do
          if ← readsDifferByForm keys r r' then pure false else withReducible (isDefEq r r')
        then continue
      reads := reads.push r
    let parts ← reads.mapM fun r => do
      let (b, q) ← readNameParts (r.getArg! 2)
      pure (b, q, "")
    let args : Array GeneralizeArg := (reads.zip (readValueNames used parts)).map fun (r, n) =>
      { expr := r, xName? := some (Name.mkSimple n) }
    let (xs, g) ← if args.isEmpty then pure (#[], g)
      else StepProfile.step "reads: generalize" (generalizeReadsAs g args)
    let (g, keepσ) ← try pure (← g.clear σ, false) catch _ => pure (g, true)
    let (_, g) ← g.revert (if keepσ then #[σ] ++ xs else xs) (preserveOrder := true)
    return g

/-- `generalizeReads`, for the tactic `tac`: if it fails, the goal stays about the states, and
`tac` says so (`ECReport.fallback`). -/
def generalizeReadsOr (tac : String) (g : MVarId) : MetaM MVarId := do
  -- no state to generalize (the goal is not `∀ σ : ProgramState, …`): nothing to do, nothing
  -- to say
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let .forallE _ dom _ _ := ty | return g
  unless ← isDefEq dom (mkConst ``ProgramState) do return g
  try generalizeReads g
  catch e =>
    -- strict mode: once more with the instances of `decide`/`if` normalized (only then: a goal
    -- whose reads generalize as they are is left as it is, and costs nothing)
    if ← isStrict then
      try return ← generalizeReads (← normInstUnderStates g) catch _ => pure ()
    ECReport.fallback tac m!"the reads are not generalized: the goal stays about the states" (some e)
    pure g

end GaudisCrypt.TacticMisc

open Lean Meta Elab Tactic in
/-- `TacticMisc.normDecide` on the goal and every hypothesis (the instances under `decide`
about the propositions as they stand). -/
elab "norm_decide" : tactic => withMainContext do
  let mut g ← getMainGoal
  g ← GaudisCrypt.TacticMisc.normDecideGoal g
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let t' ← GaudisCrypt.TacticMisc.normDecide t
    if t' != t then g ← g.replaceLocalDeclDefEq d.fvarId t'
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- EC's `={glob C}` of a concrete module as its variables' equalities (`TacticMisc.globTuples`),
in the goal and the hypotheses. -/
elab "glob_tuples" : tactic => withMainContext do
  replaceMainGoal [← GaudisCrypt.TacticMisc.globTuplesAll (← getMainGoal)]
