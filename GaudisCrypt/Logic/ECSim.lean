import GaudisCrypt.Logic.ScriptLookahead
import GaudisCrypt.Logic.PRHLWp
import GaudisCrypt.Logic.Inline
import GaudisCrypt.Logic.CalleeNorm
import GaudisCrypt.Logic.EqualOutside
import GaudisCrypt.Syntax.CloneRegistry
import GaudisCrypt.Logic.ECSimGlob
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Lib.EC.DProd
import GaudisCrypt.Logic.LensWriteNorm

/-!
# EasyCrypt's `inline*` and `sim`

    stmt_inline*     -- EC's `inline*`: every call whose callee is spelled out, on both sides
    stmt_inline*{i}  -- … on side `i`
    phoare_inline*, hoare_inline*
    sim              -- EC's `sim`, on a relational judgment about two statements

`inline*` inlines call sites until only calls of abstract procedures are left (EC's `inline*`,
which does not inline a declared module either).

`sim` goes backwards over the two statements, computing the relation needed before each step
from the one needed after it, as EC's `sim` does with its sets of equal variables, but with any
relation: deterministic code on either side by wp (`stmt_wp`: copies, dead assignments and
the frame resets of inlined calls disappear into the relation), samplings on both sides
coupled by the identity (`equiv_rnd`), calls of the same procedure on both sides from equal
arguments and globals (`equiv_call`), conditionals on both sides (`prhlStmt_seq_if_bwd`):
equal guards, each branch's relation found by `sim` on the branches (a branch it does not
finish stops it at the conditional), and loops on both sides (`prhlStmt_seq_while`): EC's
equality set as the invariant (the relation after the loops and the variables they mention
equal; failing that, EC's equality set of pairs: the locals at corresponding positions of the
two loops named differently on the two sides, an inlined callee's `i0` against `i`, equal), the
bodies by `sim`.  Where both statements are used up, the precondition must imply
what is left (`equiv_skip`), closed by `simp_all` if it can; anything else (calls of different
procedures, a sampling against other code) stops `sim` with that goal.
-/

namespace GaudisCrypt

section Rules

variable {A Aₜ Aₑ B : ProgramState → ProgramState → Prop} {c₁ c₂ : Getter Bool ProgramState}
  {s₁ s₂ t₁ t₂ e₁ e₂ : Stmt}

/-- **Conditionals on both sides, backwards** (EC's `sim` on `if`s): the branches related from
`Aₜ` and `Aₑ`, and before the conditionals equal guards and the branch's relation.  The branches'
judgments come first, so that their relations are found before the code before them is
processed. -/
theorem prhlStmt_seq_if_bwd (ht : prhlStmt Aₜ t₁ t₂ B) (he : prhlStmt Aₑ e₁ e₂ B)
    (h : prhlStmt A s₁ s₂ fun σ₁ σ₂ => c₁.get σ₁ = c₂.get σ₂ ∧
      (c₁.get σ₁ = true → Aₜ σ₁ σ₂) ∧ (c₁.get σ₁ = false → Aₑ σ₁ σ₂)) :
    prhlStmt A (.seq s₁ (.ifThenElse c₁ t₁ e₁)) (.seq s₂ (.ifThenElse c₂ t₂ e₂)) B := by
  refine prhlStmt_seq (prhlStmt_if (fun _ _ h => h.1) ?_ ?_) h
  · exact prhlStmt_pre ht fun _ _ h => h.1.2.1 h.2
  · exact prhlStmt_pre he fun _ _ h => h.1.2.2 h.2

/-- **Calls of the same procedure, the states equal outside `L`** (EC's `sim` with `={glob A}`):
a module `M` that does not touch `L`, called on both sides with equal arguments from states equal
outside `L`, returns the same result in states again equal outside `L`, each with its `L` as it
was (`prhlProc_self_equal_outside_module`): after the call, the same globals `g` on both sides
but for each side's own `L`. -/
theorem prhlStmt_seq_call_outside {Ω : Type} (L : Lens Ω VariableAssignment)
    {sig : ProcedureSignature} {M : Module.Proc sig} (hM : FVP.fvP M ≤ (L.footprint)ᶜ)
    {x₁ x₂ : Setter sig.ret ProgramState} {e₁ e₂ : Getter sig.ParamType ProgramState}
    (hpre : prhlStmt A s₁ s₂ fun σ₁ σ₂ => e₁.get σ₁ = e₂.get σ₂ ∧
      L.equal_outside σ₁.globals σ₂.globals ∧
      ∀ r g, B (x₁.set r (ProgramState.globalL.set (L.set (L.get σ₁.globals) g) σ₁))
        (x₂.set r (ProgramState.globalL.set (L.set (L.get σ₂.globals) g) σ₂))) :
    prhlStmt A (.seq s₁ (Stmt.call x₁ M.procedure e₁)) (.seq s₂ (Stmt.call x₂ M.procedure e₂)) B := by
  refine prhlStmt_seq (B := fun σ₁ σ₂ => _) ?_ hpre
  intro σ₁ σ₂ ⟨he, hL, hB⟩
  obtain ⟨μ, hm1, hm2, hsat⟩ := prhlProc_self_equal_outside_module L M hM
    (fun l₁ l₂ => l₁ = L.get σ₁.globals ∧ l₂ = L.get σ₂.globals)
    (e₁.get σ₁) (e₂.get σ₂) σ₁.globals σ₂.globals ⟨he, hL, rfl, rfl⟩
  refine ⟨μ >>= fun w => pure (((), x₁.set w.1.1 (ProgramState.globalL.set w.1.2 σ₁)),
    ((), x₂.set w.2.1 (ProgramState.globalL.set w.2.2 σ₂))), ?_, ?_, ?_⟩
  · refine SubProbability.marginal_fst_eq fun F => ?_
    rw [SubProbability.expected_map, SubProbability.expected_fst_of_marginal hm1
      (fun r => F ((), x₁.set r.1 (ProgramState.globalL.set r.2 σ₁))),
      programDenotation_call_apply, SubProbability.expected_hbind]
    simp only [expected_pure]
  · refine SubProbability.marginal_snd_eq fun F => ?_
    rw [SubProbability.expected_map, SubProbability.expected_snd_of_marginal hm2
      (fun r => F ((), x₂.set r.1 (ProgramState.globalL.set r.2 σ₂))),
      programDenotation_call_apply, SubProbability.expected_hbind]
    simp only [expected_pure]
  · refine SubProbability.satisfies_bind _ fun w hw => SubProbability.satisfies_pure _ _ ?_
    obtain ⟨hr, ⟨x, hx⟩, h1, h2⟩ := hsat w hw
    have e₁ : w.1.2 = L.set (L.get σ₁.globals) w.1.2 := by rw [← h1, L.get_set]
    have e₂ : w.2.2 = L.set (L.get σ₂.globals) w.1.2 := by
      rw [← hx, ← h2, ← hx, L.set_get]
    simp only
    rw [← hr, e₂]
    conv => arg 1; rw [e₁]
    exact hB _ _

end Rules

/-- States equal outside `L` as an equation: the second is the first with the second's `L`
written (so that `sim`'s implications are about chains of writes, `lensWriteNorm`). -/
theorem Lens.equal_outside_iff_set {Ω : Type} (L : Lens Ω VariableAssignment)
    (g₁ g₂ : VariableAssignment) : L.equal_outside g₁ g₂ ↔ L.set (L.get g₂) g₁ = g₂ := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [L.set_get]
  · exact fun h => ⟨L.get g₂, h⟩


namespace ECSim

open Lean Meta Elab Tactic PRHLWp

/-- EC's `inline*` on side `side?` of the goal `g` (a registered judgment): call sites inlined
(`Flatten.judgmentInline`) until every one left fails (an abstract procedure). -/
def inlineAll (g : MVarId) (side? : Option Nat) : MetaM MVarId := StepProfile.step "inline: all" do
  let mut g := g
  -- rounds: a call through a view of a concrete module (`PRIMITIVE.init Perm`, `Perm` a record
  -- of another module type) is read off by `ECProc.accessorNorm` (EC's structural subtyping),
  -- then inlined
  for _ in [0:8] do
    let mut k := 0
    for _ in [0:500] do
      let (d, ty) ← Judgment.descOf g side?
      let n ← Flatten.countCallSites (ty.getArg! d.stmtArg)
      if k ≥ n then break
      let s ← saveState
      try g ← Flatten.judgmentInline k g side?
      catch _ =>
        s.restore
        k := k + 1
    let g' ← try ECProc.accessorNorm g catch _ => pure g
    -- a call of a procedure alias is a call of the aliased procedure (EC's `inline*` sees it so)
    let g' ← try ECProc.aliasNorm g' catch _ => pure g'
    if g' == g then break
    g := g'
  return g

/-- `inlineAll` on both sides of a relational judgment, or on the one statement. -/
def inlineAllSides (g : MVarId) (side? : Option Nat) : MetaM MVarId := do
  let (descs, _) ← Judgment.descsOf g
  if side?.isNone && descs.size == 2 then
    inlineAll (← inlineAll g (some 1)) (some 2)
  else inlineAll g side?

/-- The kind of the last statement of `s`: `skip`, a conditional, a call, a sampling, or other. -/
inductive Last | skip | cond | call | sample | loop | other
  deriving BEq

/-- The last statement of the right-nested `s` (after `stripLets`). -/
partial def lastOf (s : Lean.Expr) : Lean.Expr :=
  let s := stripLets s
  if s.isAppOf ``StmtWithHoles.seq then
    let l := lastOf (s.getArg! 2)
    if (stripLets l).isAppOf ``StmtWithHoles.skip then lastOf (s.getArg! 1) else l
  else s

/-- The kind of the last statement of `s`. -/
def lastKind (s : Lean.Expr) : MetaM Last := do
  let l := stripLets (lastOf s)
  if l.isAppOf ``StmtWithHoles.skip then return .skip
  if l.isAppOf ``StmtWithHoles.ifThenElse then return .cond
  if l.isAppOf ``StmtWithHoles.call' || l.isAppOf ``Stmt.call || l.isAppOf ``StmtWithHoles.call
    then return .call
  if l.isAppOf ``StmtWithHoles.sample then return .sample
  if l.isAppOf ``StmtWithHoles.while then return .loop
  -- a call spelled through a definition
  if let some l' ← unfoldDefinition? l then
    if l'.isAppOf ``StmtWithHoles.call' then return .call
  return .other

/-- Close `∀ …, A → B` (what `equiv_skip` leaves) by `simp_all`, if it can.  The attempts by
`simp_all` alone go without a declared module's restrictions (`clear_decl_hyps`: a join of
dozens of footprints, which `simp_all` would simplify in each attempt); those through `glob A`
keep them, for `fp_disjoint`, and run only on a goal that has a region. -/
def closeImp (g : MVarId) : TacticM (List MVarId) := StepProfile.step "sim: close" do
  let s ← saveState
  -- the reads through writes to the state (`HoareWp.simpReadsDecls`: locals past resets and
  -- writes to globals, …), for the local copies inlining leaves (`hash0 <- §DPre.h`)
  let reads : Array Ident := (HoareWp.simpReadsDecls.map mkIdent).toArray ++
    #[mkIdent ``Setter.throwaway, mkIdent ``lensWriteNorm]
  let readsTac ← `(tactic| simp_all (config := { decide := true }) [$[$reads:ident],*])
  -- Between framed calls, discard unused results and read the updated globals
  -- before comparing the two chains of writes.
  let frameTac ← `(tactic| simp_all [Lens.set_get, Lens.get_of_disjoint_set, lensWriteNorm,
    Setter.throwaway_set, globals_globalL_set])
  -- the attempts through `glob A` only when the goal has a region (`glob A`, `globInvF`): they
  -- keep the restrictions, and a contextual `simp_all` over them fails slowly (half a minute)
  let ty ← instantiateMVars (← g.getType)
  let hasGlob := (ty.find? fun e =>
    e.isConstOf ``globInvF || e.isConstOf ``Footprint.touched_getter ||
      e.isConstOf ``Module.glob).isSome
  let globTac ← if hasGlob then `(tactic| first
      | (intros
         -- states agreeing on `glob A` and some variables (EC's `={glob A, x}`, the invariant
         -- `globInvF` of an abstract call): `glob A` past the writes outside it (`fp_disjoint`),
         -- the writes read through
         simp only [globInvF, Prod.mk.injEq] at *
         (try simp (disch := fp_disjoint) only [touched_set_of_le_compl,
           Module.glob_get_set_of_le_compl])
         simp_all (config := { contextual := true }) [Lens.set_get, Lens.get_of_disjoint_set,
           Setter.throwaway, ProgramState.globalL]
         done)
      | (intros
         -- … the variables' equations substituted first, the conditional writes split
         simp only [globInvF, Prod.mk.injEq] at *
         casesm* _ ∧ _
         (try split_ifs) <;> (try simp (disch := fp_disjoint) only [touched_set_of_le_compl,
           Module.glob_get_set_of_le_compl]) <;>
           simp_all (config := { contextual := true }) [Lens.set_get, Lens.get_of_disjoint_set,
             Setter.throwaway, ProgramState.globalL]
         done))
    else `(tactic| fail)
  try
    let gs ← evalTacticAt (← `(tactic| first
      | (clear_decl_hyps; intros; subst_vars; simp_all; done)
      | (clear_decl_hyps; intros; subst_vars; simp_all [lensWriteNorm]; done)
      | (clear_decl_hyps; intros
         -- states equal outside a frame: an equation of chains of writes
         simp only [Lens.equal_outside_iff_set] at *
         $frameTac:tactic; done)
      | (clear_decl_hyps; intros
         -- … with the same conditional writes on both sides, once the hypotheses are substituted
         simp only [Lens.equal_outside_iff_set] at *
         casesm* _ ∧ _
         subst_vars
         split_ifs <;> $frameTac:tactic; done)
      | (clear_decl_hyps; intros; simp_all [Setter.throwaway, ProgramState.globalL, lensWriteNorm]
         done)
      | (clear_decl_hyps; intros; subst_vars; $readsTac:tactic; done)
      | $globTac:tactic)) g
    if gs.isEmpty then return [] else s.restore; return [g]
  catch _ => s.restore; return [g]

/-- Run the tactic `stx` on `g`, the goals it leaves. -/
def runOn (g : MVarId) (stx : TSyntax `tactic) : TacticM (List MVarId) := evalTacticAt stx g

/-- EC's equality set of a relational precondition `A` (`fun σ₁ σ₂ => …`): the regions it keeps
equal (`R.touched_getter.get σ₁.globals = …`; `varsFootprint (globalsOfModule A)` for EC's `glob A`,
`(Module.glob A).get σ₁.globals = …`) and the global variables it reads. -/
def eqSetOf (A : Lean.Expr) : MetaM (Array Lean.Expr × Array Lean.Expr) :=
    StepProfile.step "sim: eq set" do
  let A ← instantiateMVars A
  if A.getAppFn.isMVar then return (#[], #[])
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    let body := (mkApp2 A σ₁ σ₂).headBeta
    let Rs ← IO.mkRef (#[] : Array Lean.Expr)
    let xs ← IO.mkRef (#[] : Array Lean.Expr)
    Meta.forEachExpr body fun e => do
      if e.isAppOfArity ``Getter.get 4 then
        let G := e.getArg! 2
        if G.isAppOf ``Footprint.touched_getter then
          let R := G.appArg!
          let local_ := R.containsFVar σ₁.fvarId! || R.containsFVar σ₂.fvarId!
          unless local_ || (← Rs.get).contains R do Rs.modify (·.push R)
        else if G.isAppOfArity ``Module.glob 3 then
          -- EC's `glob A` (`Module.glob A`): the region of `A`'s globals
          let R ← mkAppM ``varsFootprint
            #[← mkAppOptM ``globalsOfModule #[G.getArg! 0, G.getArg! 1, G.getArg! 2]]
          let local_ := R.containsFVar σ₁.fvarId! || R.containsFVar σ₂.fvarId!
          unless local_ || (← Rs.get).contains R do Rs.modify (·.push R)
        else if G.isAppOfArity ``Lens.toGetter 3 then
          let x := G.getArg! 2
          let t ← whnfR (← inferType x)
          if t.isAppOfArity ``Lens 2 && (t.getArg! 1).isConstOf ``VariableAssignment &&
              !(x.containsFVar σ₁.fvarId! || x.containsFVar σ₂.fvarId!) &&
              !(← xs.get).contains x then
            xs.modify (·.push x)
    return (← Rs.get, ← xs.get)

/-- `e` (a conjunction) has the conjunct `a.globals = b.globals`. -/
partial def hasGlobalsEq (a b : FVarId) (e : Lean.Expr) : Bool :=
  if e.isAppOfArity ``And 2 then hasGlobalsEq a b (e.getArg! 0) || hasGlobalsEq a b (e.getArg! 1)
  else match e.eq? with
    | some (_, x, y) =>
      x.isAppOfArity ``ProgramState.globals 1 && x.appArg! == .fvar a &&
        y.isAppOfArity ``ProgramState.globals 1 && y.appArg! == .fvar b
    | none => false

/-- Does the relational precondition `A` keep all globals equal (`σ₁.globals = σ₂.globals`, a
conjunct of it)? -/
def keepsAllGlobals (A : Lean.Expr) : MetaM Bool := do
  let A ← instantiateMVars A
  if A.getAppFn.isMVar then return false
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ =>
    return hasGlobalsEq σ₁.fvarId! σ₂.fvarId! (mkApp2 A σ₁ σ₂).headBeta

/-- Is the module `M` of a call a concrete one, a constant under its accessors and applications
(`T.fi (Module.app S X)`), which `inline*` opens?  Not a declared module's (`A(O).guess`). -/
partial def concreteCallee (M : Lean.Expr) : MetaM Bool := do
  if M.isAppOfArity ``Module.app 6 then return ← concreteCallee (M.getArg! 4)
  let some c := M.getAppFn.constName? | return false
  if M.getAppNumArgs ≥ 1 && (← Flatten.isAccessor c) then concreteCallee M.appArg!
  else return true

/-- The module called by the last statement of `s`, if that is a call of a module's procedure. -/
def lastCalleeModule? (s : Lean.Expr) : Option Lean.Expr := do
  let l := stripLets (lastOf s)
  guard (l.isAppOf ``Stmt.call || l.isAppOf ``StmtWithHoles.call)
  let p := l.getArg! (l.getAppNumArgs - 2)
  guard (p.isAppOfArity ``Module.Proc.procedure 2)
  return p.appArg!

/-- A proof (as a term) that the callee is outside `G.glob`, `G` a join of regions: each part by
`fp_disjoint`, joined by `Footprint.le_compl_glob_sup`. -/
partial def globCompl (G : Lean.Expr) : TacticM Term := do
  let n := G.getAppNumArgs
  if n ≥ 2 && (G.isAppOf ``Max.max || G.isAppOf ``SemilatticeSup.sup) then
    let a ← globCompl (G.getArg! (n - 2))
    let b ← globCompl (G.getArg! (n - 1))
    `(Footprint.le_compl_glob_sup (by fp_finite) (by fp_finite) (by fp_finite) $a $b)
  else `(by fp_disjoint)

/-- EC's `sim` through a call with an equality set: when the judgment's precondition keeps a
region `R` equal (`R.touched_getter.get σ₁.globals = R.touched_getter.get σ₂.globals`) that
contains the callee `M` (`fp_le`), the call rule `prhlStmt_seq_call_glob`, its frames the global
variables the precondition or the postcondition reads that `M` does not touch (`fp_disjoint`).
`none` if no region fits, with the reason. -/
def callGlob (g : MVarId) (eqset : Array Lean.Expr × Array Lean.Expr) :
    TacticM (Option MVarId × Option Exception) :=
    StepProfile.step "sim: call glob" <| g.withContext do
  let s ← saveState
  try
    let g ← HoareSplit.hoareSplit 1 g
    -- one procedure spelled in two ways (`F.RO.get`, `ROmap.get F.RO`): one spelling
    let g ← CalleeNorm.unifyCallees g
    let ty ← prhlGoal g "sim"
    -- the callee `M` (`M.procedure`) of the left side's last statement
    let st ← TacticMisc.openStmt (ty.getArg! 1)
    let last ← if st.isAppOfArity ``StmtWithHoles.seq 3 then TacticMisc.openStmt (st.getArg! 2)
      else pure st
    unless last.isAppOf ``Stmt.call || last.isAppOf ``StmtWithHoles.call do
      throwError "sim: not a call"
    let p := last.getArg! (last.getAppNumArgs - 2)
    unless p.isAppOf ``Module.Proc.procedure do throwError "sim: not a module's procedure"
    let M := p.appArg!
    -- the same callee on the right (the rule has one `M`), first: two callees that differ
    -- (`OSimulator(…(RFList)).fi`, `OSimulator(…(RFWhile)).fi`) take minutes to tell apart by
    -- unfolding, so past syntactic equality only within a budget, as `equiv_call`'s
    let st₂ ← TacticMisc.openStmt (ty.getArg! 2)
    let last₂ ← if st₂.isAppOfArity ``StmtWithHoles.seq 3 then
      TacticMisc.openStmt (st₂.getArg! 2) else pure st₂
    unless last₂.isAppOf ``Stmt.call || last₂.isAppOf ``StmtWithHoles.call do
      throwError "sim: not a call on the right"
    let p₂ ← instantiateMVars (last₂.getArg! (last₂.getAppNumArgs - 2))
    unless (← instantiateMVars p) == p₂ do
      let same ← tryCatchRuntimeEx
        (withCurrHeartbeats <|
          withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 * 1000 }) do
            withNewMCtxDepth (isDefEq p p₂))
        (fun _ => pure false)
      unless same do throwError "sim: the callees differ"
    let (Rs, xs) := eqset
    -- EC's call keeps every variable outside the callee: the frames also cover what the
    -- postcondition reads
    let (Qs, ys) ← eqSetOf (ty.getArg! 3)
    let xs := xs ++ ys.filter (!xs.contains ·)
    -- the region containing the callee
    let MS ← Term.exprToSyntax M
    let mut R? : Option Lean.Expr := none
    -- A call such as F(P).f may need both `glob F` and `glob P`. Try the
    -- individual regions first, then their union. The call rule splits agreement
    -- on the union back into the original equalities via ECGlob.globSimpDecls.
    let sets := Rs.filterMap fun r =>
      if r.isAppOfArity ``varsFootprint 1 then some r.appArg! else none
    let candidates ← if sets.size > 1 then do
      let u ← sets.pop.foldrM (fun t acc => mkAppM ``Union.union #[t, acc]) sets.back!
      pure (Rs.push (← mkAppM ``varsFootprint #[u]))
    else pure Rs
    for R in candidates do
      let s' ← saveState
      try
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[← mkAppM ``FVP.fvP #[M], R])
        let [] ← runOn m.mvarId! (← `(tactic| fp_le)) | failure
        R? := some R
        break
      catch _ => s'.restore
    -- none given (plain `sim`): EC's equality set for the call, the variables read after it that
    -- the callee touches (`F.RO.m` for `RO.get`), as one region
    if R?.isNone then
      let mut zs : Array Term := #[]
      for x in xs do
        let s' ← saveState
        let outside ← try
            let m ← mkFreshExprSyntheticOpaqueMVar
              (← mkAppM ``LE.le #[← mkAppM ``Lens.footprint #[x],
                ← mkAppM ``Compl.compl #[← mkAppM ``FVP.fvP #[M]]])
            let [] ← runOn m.mvarId! (← `(tactic| fp_disjoint)) | failure
            pure true
          catch _ => pure false
        s'.restore
        unless outside do zs := zs.push (← `(Lens.footprint $(← Term.exprToSyntax x)))
      if let some last := zs.back? then
        let RS ← zs.pop.foldrM (fun z acc => `($z ⊔ $acc)) last
        let R ← Term.elabTerm RS (some (← mkAppM ``Footprint #[mkConst ``VariableAssignment]))
        Term.synthesizeSyntheticMVarsNoPostponing
        let R ← instantiateMVars R
        let s' ← saveState
        try
          let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[← mkAppM ``FVP.fvP #[M], R])
          let [] ← runOn m.mvarId! (← `(tactic| fp_le)) | failure
          R? := some R
        catch _ => s'.restore
    let some R := R? | throwError "sim: no region contains the callee"
    -- the frames: the variables read that `M` does not touch
    let mut frames : Array Term := #[]
    for x in xs do
      let XS ← Term.exprToSyntax x
      let s' ← saveState
      try
        let m ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LE.le #[← mkAppM ``Lens.footprint #[x],
            ← mkAppM ``Compl.compl #[← mkAppM ``FVP.fvP #[M]]])
        let [] ← runOn m.mvarId! (← `(tactic| fp_disjoint)) | failure
        frames := frames.push (← `(Module.Proc.frame_lens $XS (by fp_disjoint)))
      catch _ => s'.restore
    -- … and the regions kept equal (`glob B` of a declared module, or several joined) that `M`
    -- stays out of
    for G in Rs ++ Qs.filter (!Rs.contains ·) do
      if G == R then continue
      let GS ← Term.exprToSyntax G
      let s' ← saveState
      let log ← Core.getMessageLog
      try
        let fr ← match ECGlob.globModuleOf? G with
          | some A => `(Module.Proc.frame_module_glob (M := $MS) $(← Term.exprToSyntax A)
              (by fp_disjoint))
          | none => `(Module.Proc.frame_glob (M := $MS) $GS (by fp_finite) $(← globCompl G))
        let e ← Term.withoutErrToSorry do
          let e ← Term.elabTerm fr none
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        if e.hasSorry || e.hasExprMVar then failure
        frames := frames.push (← Term.exprToSyntax e)
      catch _ => s'.restore; Core.setMessageLog log
    let fr ← match frames.back? with
      | none => `(Module.Proc.frame_true _)
      | some l => frames.pop.foldrM (fun f acc => `(Module.Proc.frame_and $f $acc)) l
    -- the rule, its arguments by hand: `R`, `M`, the bound (`fp_le`), the frame
    let c ← mkConstWithFreshMVarLevels ``prhlStmt_seq_call_glob
    let cTy ← inferType c
    let names := cTy.getForallBinderNames
    let (ms, _, concl) ← forallMetaTelescope cTy
    let idx (n : Name) : TacticM Nat := do
      let some i := names.findIdx? (· == n) | throwError "sim: no argument `{n}`"
      return i
    unless ← isDefEq ms[← idx `R]! R do throwError "sim: R"
    unless ← isDefEq ms[← idx `M]! M do throwError "sim: M"
    unless ← isDefEq concl (← g.getType) do throwError "sim: the call rule does not apply"
    let hM := ms[← idx `hM]!.mvarId!
    let [] ← runOn hM (← `(tactic| fp_le)) | throwError "sim: the callee is not in the region"
    let hFrM := ms[← idx `hFr]!
    let hFr ← Term.elabTermEnsuringType fr (← instantiateMVars (← inferType hFrM))
    Term.synthesizeSyntheticMVarsNoPostponing
    unless ← isDefEq hFrM (← instantiateMVars hFr) do throwError "sim: the frame"
    g.assign (mkAppN c ms)
    let hp := ms[← idx `hpre]!.mvarId!
    hp.setKind .syntheticOpaque
    return (some (← Judgment.simpArg hp 3 (relSimpDecls ++ ECGlob.globSimpDecls) []), none)
  catch e => s.restore; return (none, some e)

/-- The program variables the statements `ss` mention: the locals (`localVarLens`, of the
program state) and the global variables (`global_var`s, of the globals, or a clone's alias of one,
`FRO.m := ROhandle.FRO.m`, as written), in order. -/
def varsOf (ss : Array Lean.Expr) : MetaM (Array Lean.Expr × Array Lean.Expr) :=
    StepProfile.step "sim: vars" do
  let env ← getEnv
  let locals ← IO.mkRef (#[] : Array Lean.Expr)
  let globals ← IO.mkRef (#[] : Array Lean.Expr)
  for s in ss do
    Meta.forEachExpr (← instantiateMVars s) fun e => do
      -- (free variables are allowed: the section's instances, `[SLCommon.Params]`)
      if e.hasLooseBVars then return
      let some c := e.getAppFn.constName? | return
      if c == ``localVarLens || (c == ``Lens.intoLocal && e.isApp && e.appArg!.isAppOf ``varLens) then
        -- fully applied (the last argument is a proof of the name's key)
        let t ← whnfR (← inferType e)
        if t.isAppOfArity ``Lens 2 && !(← locals.get).contains e then locals.modify (·.push e)
      else if DeclareModule.isGlobalVar env c || (← isGlobalAlias env c e) then
        let t ← whnfR (← inferType e)
        if t.isAppOfArity ``Lens 2 && (t.getArg! 1).isConstOf ``VariableAssignment then
          unless (← globals.get).contains e do globals.modify (·.push e)
  return (← locals.get, ← globals.get)
where
  /-- `e` (headed by `c`) a reducible alias of a global variable. -/
  isGlobalAlias (env : Environment) (c : Name) (e : Lean.Expr) : MetaM Bool := do
    unless (← getReducibilityStatus c) == .reducible do return false
    let e' ← whnfR e
    let some c' := e'.getAppFn.constName? | return false
    return c' != c && DeclareModule.isGlobalVar env c'

/-- `set_option debug.sim true`: `sim` reports why it stops at two loops. -/
register_option debug.sim : Bool := {
  defValue := false
  descr := "sim: report why it stops at two loops"
}

/-- A set of program variables: the local slots and the globals (as `varsOf` returns them). -/
abbrev VarSet := Array Lean.Expr × Array Lean.Expr

/-- `x` among `xs`, as a variable (`lensKey`: a local's two spellings are one variable). -/
private def containsVar (xs : Array Lean.Expr) (x : Lean.Expr) : MetaM Bool := do
  let k ← lensKey x
  xs.anyM fun y => return (← lensKey y) == k

private def vsUnion (a b : VarSet) : MetaM VarSet := do
  let mut (ls, gs) := a
  for x in b.1 do unless ← containsVar ls x do ls := ls.push x
  for x in b.2 do unless ← containsVar gs x do gs := gs.push x
  return (ls, gs)

private def vsDiff (a b : VarSet) : MetaM VarSet :=
  return (← a.1.filterM fun x => return !(← containsVar b.1 x),
    ← a.2.filterM fun x => return !(← containsVar b.2 x))

private def vsMeets (a b : VarSet) : MetaM Bool :=
  return (← a.1.anyM (containsVar b.1)) || (← a.2.anyM (containsVar b.2))

/-- **EC's equality sets, backwards**: the variables that must be equal on the two sides before
`s` (run on both) for those of `S` to be equal after it.  An assignment or sampling to variables
of `S` replaces them by what it reads (otherwise it does not matter); a conditional adds its
guard; a loop the fixpoint of its body with its guard; anything else (a call, a hole) everything
it mentions. -/
partial def eqBack (s : Lean.Expr) (S : VarSet) : MetaM VarSet := do
  let s := stripLets (← instantiateMVars s)
  let args := s.getAppArgs
  let last (k : Nat) : Lean.Expr := args[args.size - k]!
  match s.getAppFn.constName? with
  | some ``StmtWithHoles.skip => return S
  | some ``StmtWithHoles.seq => eqBack (last 2) (← eqBack (last 1) S)
  | some ``StmtWithHoles.ifThenElse =>
    let t ← eqBack (last 2) S
    let e ← eqBack (last 1) S
    vsUnion (← vsUnion (← varsOf #[last 3]) t) e
  | some ``StmtWithHoles.while =>
    let c ← varsOf #[last 2]
    let mut I ← vsUnion S c
    for _ in [0:20] do
      let I' ← vsUnion I (← eqBack (last 1) I)
      if I'.1.size == I.1.size && I'.2.size == I.2.size then return I'
      I := I'
    return I
  | some ``StmtWithHoles.sample | some ``StmtWithHoles.assign =>
    let W ← varsOf #[last 2]
    if ← vsMeets W S then vsUnion (← vsDiff S W) (← varsOf #[last 1]) else return S
  | some ``StmtWithHoles.call' =>
    -- a concrete call `x <@ f(args)`: its result replaced by its arguments and the globals the
    -- callee mentions (its locals are its own frame's)
    let W ← varsOf #[last 7]
    let (_, gB) ← varsOf #[last 3, last 2]
    vsUnion (← vsUnion (← vsDiff S W) (← varsOf #[last 1])) (#[], gB)
  | some ``StmtWithHoles.call | some ``Stmt.call =>
    -- the same, the callee a `Procedure` (`x <@ p(args)`): the globals it mentions as written
    let W ← varsOf #[last 3]
    let (_, gB) ← varsOf #[last 2]
    vsUnion (← vsUnion (← vsDiff S W) (← varsOf #[last 1])) (#[], gB)
  | _ => vsUnion S (← varsOf #[s])

/-- EC's `sim` invariant of two loops: the relation `B` after them, and the variables both loops
mention equal on the two sides (a variable of one side only — `Perm.m` against `PRPi.m`, EC's
`sim (_: ={m,mi}(Perm,PRPi))` — is related by `B`, if at all). -/
def loopInv (B : Lean.Expr) (loops : Array Lean.Expr) : MetaM Lean.Expr := do
  let (ls, gs) ← if h : loops.size = 2 then do
      let (ls₁, gs₁) ← varsOf #[loops[0]]
      let (ls₂, gs₂) ← varsOf #[loops[1]]
      -- of those, the ones `B` and the loops need (EC's equality set, `eqBack`): not a local the
      -- body writes before reading it (an inlined callee's `x0`, named differently on the sides)
      let SB ← varsOf #[B]
      let (nl, ng) ← vsUnion (← eqBack loops[0] SB) (← eqBack loops[1] SB)
      pure (← ls₁.filterM fun x => return (← containsVar ls₂ x) && (← containsVar nl x),
        ← gs₁.filterM fun x => return (← containsVar gs₂ x) && (← containsVar ng x))
    else varsOf loops
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    let get (x st : Lean.Expr) : MetaM Lean.Expr := do
      mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x], st]
    let mut eqs : Array Lean.Expr := #[]
    for x in ls do eqs := eqs.push (← mkEq (← get x σ₁) (← get x σ₂))
    for x in gs do
      eqs := eqs.push (← mkEq (← get x (← mkAppM ``ProgramState.globals #[σ₁]))
        (← get x (← mkAppM ``ProgramState.globals #[σ₂])))
    -- EC's equality set, not `B` itself: the equalities `B` contains (under its `∀`s and `∧`s), a
    -- term of the left state against one of the right (`B` after a sampling reads `∀ a ∈ d.support,
    -- …`, which a body would have to re-establish; the equalities give `B` at the exit)
    let Bσ ← instantiateMVars (mkApp2 B σ₁ σ₂).headBeta
    let atoms ← IO.mkRef (#[] : Array Lean.Expr)
    Meta.forEachExpr Bσ fun e => do
      let some (_, l, r) := e.eq? | return
      if l.hasLooseBVars || r.hasLooseBVars then return
      let l1 := l.containsFVar σ₁.fvarId!
      let l2 := l.containsFVar σ₂.fvarId!
      let r1 := r.containsFVar σ₁.fvarId!
      let r2 := r.containsFVar σ₂.fvarId!
      unless l1 && !l2 && r2 && !r1 do return
      unless (← atoms.get).contains e do atoms.modify (·.push e)
    let atoms ← atoms.get
    let some last := (eqs ++ atoms).back? | throwError "sim: no equalities for the loops"
    let body ← (eqs ++ atoms).pop.foldrM (fun e acc => mkAppM ``And #[e, acc]) last
    mkLambdaFVars #[σ₁, σ₂] body

/-- EC's `sim` invariant of two loops as an **equality set**: the variables the relation `B` after
them reads, closed backwards through each loop (`eqBack`), equal on the two sides (`B` itself left
out: it may read what the loops change, `F.RO.m` at the loops' `p`; at the exit it follows from
the equalities). -/
def loopInvEq (B : Lean.Expr) (l₁ l₂ : Lean.Expr) : MetaM Lean.Expr := do
  let SB ← varsOf #[B]
  let (ls, gs) ← vsUnion (← eqBack l₁ SB) (← eqBack l₂ SB)
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    let get (x st : Lean.Expr) : MetaM Lean.Expr := do
      mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x], st]
    let mut eqs : Array Lean.Expr := #[]
    for x in ls do eqs := eqs.push (← mkEq (← get x σ₁) (← get x σ₂))
    for x in gs do
      eqs := eqs.push (← mkEq (← get x (← mkAppM ``ProgramState.globals #[σ₁]))
        (← get x (← mkAppM ``ProgramState.globals #[σ₂])))
    let some last := eqs.back? | throwError "sim: no variables for the loops' equality set"
    let body ← (eqs.pop).foldrM (fun e acc => mkAppM ``And #[e, acc]) last
    mkLambdaFVars #[σ₁, σ₂] body

/-- The variables (lenses of the state or of the globals) a relational precondition `A` keeps
equal, `x.get σ₁ = x.get σ₂`: EC's equality set. -/
def eqVarsOf (A : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let A ← instantiateMVars A
  if A.getAppFn.isMVar then return #[]
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    let body := (mkApp2 A σ₁ σ₂).headBeta
    let xs ← IO.mkRef (#[] : Array Lean.Expr)
    let lensOf? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
      if e.isAppOfArity ``Getter.get 4 && (e.getArg! 2).isAppOfArity ``Lens.toGetter 3 then
        some ((e.getArg! 2).getArg! 2, e.getArg! 3) else none
    Meta.forEachExpr body fun e => do
      let some (_, a, b) := e.eq? | return
      let some (x, sa) := lensOf? a | return
      let some (y, sb) := lensOf? b | return
      unless x == y && sa.containsFVar σ₁.fvarId! && sb.containsFVar σ₂.fvarId! do return
      if x.containsFVar σ₁.fvarId! || x.containsFVar σ₂.fvarId! then return
      unless (← xs.get).contains x do xs.modify (·.push x)
    xs.get

/-- The variables `s` writes (assignments and samplings, through conditionals and loops), or
`none` when it has a statement whose writes are not read off its syntax (a call, a hole). -/
partial def writesOf (s : Lean.Expr) : MetaM (Option VarSet) := do
  let s := stripLets (← instantiateMVars s)
  let args := s.getAppArgs
  let last (k : Nat) : Lean.Expr := args[args.size - k]!
  match s.getAppFn.constName? with
  | some ``StmtWithHoles.skip => return some (#[], #[])
  | some ``StmtWithHoles.seq | some ``StmtWithHoles.ifThenElse =>
    let some a ← writesOf (last 2) | return none
    let some b ← writesOf (last 1) | return none
    return some (← vsUnion a b)
  | some ``StmtWithHoles.while => writesOf (last 1)
  | some ``StmtWithHoles.sample | some ``StmtWithHoles.assign => return some (← varsOf #[last 2])
  | _ => return none

/-- `loopInvEq` under EC's frame of the loops' exit (`simWhileHook`): of the variables `B` reads,
only those a loop writes (the others the frame keeps, and they may differ between the sides:
`x0{1}` against `x1{2}`), closed backwards through each loop. -/
def loopInvEqWritten (B : Lean.Expr) (l₁ l₂ : Lean.Expr) : MetaM Lean.Expr := do
  let SB ← varsOf #[B]
  let SB ← match ← writesOf l₁, ← writesOf l₂ with
    | some w₁, some w₂ => do
      let W ← vsUnion w₁ w₂
      vsDiff SB (← vsDiff SB W)
    | _, _ => pure SB
  let (ls, gs) ← vsUnion (← eqBack l₁ SB) (← eqBack l₂ SB)
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    let get (x st : Lean.Expr) : MetaM Lean.Expr := do
      mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x], st]
    let mut eqs : Array Lean.Expr := #[]
    for x in ls do eqs := eqs.push (← mkEq (← get x σ₁) (← get x σ₂))
    for x in gs do
      eqs := eqs.push (← mkEq (← get x (← mkAppM ``ProgramState.globals #[σ₁]))
        (← get x (← mkAppM ``ProgramState.globals #[σ₂])))
    let some last := eqs.back? | throwError "sim: no variables for the loops' equality set"
    let body ← (eqs.pop).foldrM (fun e acc => mkAppM ``And #[e, acc]) last
    mkLambdaFVars #[σ₁, σ₂] body

/-- EC's `sim (_: J)` invariant of two loops: `J`, the variables both loops mention equal, and
of the precondition's equality set (its regions `Rs`, its variables `xs`) what neither or both
loops mention. -/
def loopInvWith (J : Lean.Expr) (Rs xs : Array Lean.Expr) (l₁ l₂ : Lean.Expr) :
    MetaM Lean.Expr := do
  -- the locals the bodies reset (inlining's temporaries, dead at the loop's head) are not kept
  let resets ← IO.mkRef (#[] : Array String)
  for l in [l₁, l₂] do
    Meta.forEachExpr (← instantiateMVars l) fun e => do
      if e.isAppOf ``resetSetter then
        Meta.forEachExpr e fun t => do
          if let .lit (.strVal str) := t then resets.modify (·.push str)
  let resets ← resets.get
  let reset (x : Lean.Expr) : Bool := (x.find? fun a =>
    match a with | .lit (.strVal str) => resets.contains str | _ => false).isSome
  let (ls₁, gs₁) ← varsOf #[l₁]
  let (ls₂, gs₂) ← varsOf #[l₂]
  let ls₁ := ls₁.filter (!reset ·)
  let ls₂ := ls₂.filter (!reset ·)
  let both (v : Lean.Expr) : Bool := (ls₁.contains v && ls₂.contains v) ||
    (gs₁.contains v && gs₂.contains v)
  let neither (v : Lean.Expr) : Bool := !(ls₁.contains v || ls₂.contains v ||
    gs₁.contains v || gs₂.contains v)
  let mut vs : Array Lean.Expr := ls₁.filter ls₂.contains ++ gs₁.filter gs₂.contains
  for x in xs do
    if (both x || neither x) && !vs.contains x then vs := vs.push x
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    -- a lens of the state or of the globals, or a region (`glob A`)
    let get (x st : Lean.Expr) : MetaM Lean.Expr := do
      let t ← whnfR (← inferType x)
      if let some A := ECGlob.globModuleOf? x then
        return ← mkAppM ``Getter.get #[← mkAppM ``Module.glob #[A],
          ← mkAppM ``ProgramState.globals #[st]]
      if t.isAppOf ``Footprint then
        return ← mkAppM ``Getter.get #[← mkAppM ``Footprint.touched_getter #[x],
          ← mkAppM ``ProgramState.globals #[st]]
      if t.isAppOfArity ``Lens 2 && (t.getArg! 1).isConstOf ``VariableAssignment then
        return ← mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x],
          ← mkAppM ``ProgramState.globals #[st]]
      mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x], st]
    let mut eqs : Array Lean.Expr := #[]
    for x in vs ++ Rs do eqs := eqs.push (← mkEq (← get x σ₁) (← get x σ₂))
    let body ← eqs.foldrM (fun e acc => mkAppM ``And #[e, acc]) (mkApp2 J σ₁ σ₂).headBeta
    mkLambdaFVars #[σ₁, σ₂] body

/-- A local's lens, fully applied (`localVarLens …`, `(varLens …).intoLocal`). -/
private def isLocalLens (e : Lean.Expr) : Bool :=
  match e.getAppFn.constName? with
  | some ``localVarLens => true
  | some ``Lens.intoLocal => e.isApp && e.appArg!.isAppOf ``varLens
  | _ => false

/-- **EC's equality set of pairs**: the locals at corresponding positions of two statements of
the same shape that are named differently on the two sides (an inlined callee's `i0` against `i`,
EC's `sim` relates them), as pairs `(x, y)`, each local in at most one pair.  `none` when the
statements differ in more than their locals' names. -/
partial def alignLocals (a b : Lean.Expr) (acc : Array (Lean.Expr × Lean.Expr)) :
    MetaM (Option (Array (Lean.Expr × Lean.Expr))) := do
  if a == b then return some acc
  -- an inlined call's frame reset names its temporaries, which differ with the names: not
  -- compared (the temporaries are dead at the loops' head, left out of the pairs)
  if a.isAppOf ``resetSetter && b.isAppOf ``resetSetter then return some acc
  -- proofs (a tuple assignment's disjointness of its locals, which names them) are irrelevant
  if !a.hasLooseBVars && !b.hasLooseBVars then
    if (← isProof a) && (← isProof b) then return some acc
  if isLocalLens a && isLocalLens b && !a.hasLooseBVars && !b.hasLooseBVars then
    let ka ← lensKey a
    let kb ← lensKey b
    if ka == kb then return some acc
    unless ← isDefEq (← inferType a) (← inferType b) do return none
    -- one partner each
    for (x, y) in acc do
      let kx ← lensKey x
      let ky ← lensKey y
      if kx == ka || ky == kb then return if kx == ka && ky == kb then some acc else none
    return some (acc.push (a, b))
  -- where the terms differ otherwise: closed terms without locals (a callee named through an
  -- alias on one side, `Pilot.HybridIROEager.fill_in` against the first port's, or one side's
  -- `.procedure` normalized to the procedure's declaration) are compared by definition, within
  -- a budget (as `callGlob`'s callees)
  let closedEq : MetaM (Option (Array (Lean.Expr × Lean.Expr))) := do
    if a.hasLooseBVars || b.hasLooseBVars then return none
    if (a.find? isLocalLens).isSome || (b.find? isLocalLens).isSome then return none
    let same ← tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 * 1000 }) do
          withNewMCtxDepth (isDefEq a b))
      (fun _ => pure false)
    return if same then some acc else none
  match a, b with
  | .app f₁ x₁, .app f₂ x₂ =>
    let r ← do
      let some acc ← alignLocals f₁ f₂ acc | pure none
      alignLocals x₁ x₂ acc
    if r.isSome then return r
    closedEq
  | .lam _ t₁ b₁ _, .lam _ t₂ b₂ _ | .forallE _ t₁ b₁ _, .forallE _ t₂ b₂ _ =>
    let some acc ← alignLocals t₁ t₂ acc | return none
    alignLocals b₁ b₂ acc
  | .letE _ t₁ v₁ b₁ _, .letE _ t₂ v₂ b₂ _ =>
    let some acc ← alignLocals t₁ t₂ acc | return none
    let some acc ← alignLocals v₁ v₂ acc | return none
    alignLocals b₁ b₂ acc
  | .mdata _ x, _ => alignLocals x b acc
  | _, .mdata _ y => alignLocals a y acc
  | .proj _ i₁ x₁, .proj _ i₂ x₂ => if i₁ == i₂ then alignLocals x₁ x₂ acc else return none
  | _, _ => closedEq

/-- The strings the `reset_vars` of `ss` name (an inlined call's temporaries). -/
private def resetNames (ss : List Lean.Expr) : MetaM (Array String) := do
  let resets ← IO.mkRef (#[] : Array String)
  for l in ss do
    Meta.forEachExpr (← instantiateMVars l) fun e => do
      if e.isAppOf ``resetSetter then
        Meta.forEachExpr e fun t => do
          if let .lit (.strVal str) := t then resets.modify (·.push str)
  resets.get

/-- EC's `sim` invariant of two loops with **pairs**, an equality set as EC's: the locals the
loops use at corresponding positions under different names equal (`alignLocals`; not an inlined
call's temporaries, which the bodies reset or write before reading), the variables both loops
need under the same name, and the equalities the relation `B` after the loops contains. -/
def loopInvPairs (B : Lean.Expr) (l₁ l₂ : Lean.Expr) : MetaM Lean.Expr := do
  let some pairs ← alignLocals (← instantiateMVars l₁) (← instantiateMVars l₂) #[]
    | throwError "sim: the loops differ in more than their locals' names"
  -- each side's own temporaries (the same name may be a temporary on one side only)
  let resets₁ ← resetNames [l₁]
  let resets₂ ← resetNames [l₂]
  let reset (rs : Array String) (x : Lean.Expr) : Bool := (x.find? fun a =>
    match a with | .lit (.strVal str) => rs.contains str | _ => false).isSome
  let pairs := pairs.filter fun (x, y) => !reset resets₁ x && !reset resets₂ y
  -- and only what the loops need at their head (EC's equality set, `eqBack` on each side: not a
  -- temporary the body writes before reading it)
  let SB ← varsOf #[B]
  let need₁ ← eqBack l₁ SB
  let need₂ ← eqBack l₂ SB
  let pairs ← pairs.filterM fun (x, y) =>
    return (← containsVar need₁.1 x) && (← containsVar need₂.1 y)
  if pairs.isEmpty then throwError "sim: no locals named differently in the loops"
  -- `loopInv`'s equalities of a variable with itself, but for a local of a pair on either side
  -- (the same name may be another variable on the other side: the left's bound `n0`, the right's
  -- temporary `n0`)
  let (ls₁, gs₁) ← varsOf #[l₁]
  let (ls₂, gs₂) ← varsOf #[l₂]
  let (nl, ng) ← vsUnion need₁ need₂
  let lefts ← pairs.mapM fun (x, _) => lensKey x
  let rights ← pairs.mapM fun (_, y) => lensKey y
  let ls ← ls₁.filterM fun x => do
    let k ← lensKey x
    return (← containsVar ls₂ x) && (← containsVar nl x) && !lefts.contains k && !rights.contains k
  let gs ← gs₁.filterM fun x => return (← containsVar gs₂ x) && (← containsVar ng x)
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    let get (x st : Lean.Expr) : MetaM Lean.Expr := do
      mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x], st]
    let mut eqs : Array Lean.Expr := #[]
    for (x, y) in pairs do eqs := eqs.push (← mkEq (← get x σ₁) (← get y σ₂))
    for x in ls do eqs := eqs.push (← mkEq (← get x σ₁) (← get x σ₂))
    for x in gs do
      eqs := eqs.push (← mkEq (← get x (← mkAppM ``ProgramState.globals #[σ₁]))
        (← get x (← mkAppM ``ProgramState.globals #[σ₂])))
    -- EC's equality set, not `B` itself: the equalities `B` contains (under its `∀`s and `∧`s), a
    -- term of the left state against one of the right (`B` after a sampling reads `∀ a ∈ d.support,
    -- …`, which a body would have to re-establish; the equalities give `B` at the exit)
    let Bσ ← instantiateMVars (mkApp2 B σ₁ σ₂).headBeta
    let atoms ← IO.mkRef (#[] : Array Lean.Expr)
    Meta.forEachExpr Bσ fun e => do
      let some (_, l, r) := e.eq? | return
      if l.hasLooseBVars || r.hasLooseBVars then return
      let l1 := l.containsFVar σ₁.fvarId!
      let l2 := l.containsFVar σ₂.fvarId!
      let r1 := r.containsFVar σ₁.fvarId!
      let r2 := r.containsFVar σ₂.fvarId!
      unless l1 && !l2 && r2 && !r1 do return
      unless (← atoms.get).contains e do atoms.modify (·.push e)
    let atoms ← atoms.get
    let some last := (eqs ++ atoms).back? | throwError "sim: no equalities for the loops"
    let body ← (eqs ++ atoms).pop.foldrM (fun e acc => mkAppM ``And #[e, acc]) last
    mkLambdaFVars #[σ₁, σ₂] body

/-- **EC's framed loop rule, for `sim`**: on a goal ending in two loops, with the invariant `I`,
`prhlStmt_seq_while_ec` with EC's frames of the relation after the loops (what the loops keep of
the variables it reads); the goals `body` and `hpre`.  `Logic/ECWhileRel.lean` sets it (the
frames need `Logic/ECConseqFrame.lean`, which comes later than this file). -/
initialize simWhileHook : IO.Ref (MVarId → Lean.Expr → MetaM (Option (MVarId × MVarId))) ←
  IO.mkRef fun _ _ => pure none

/-- **`sim` through a call of a declared module applied to oracles**: on `g`, both sides ending
with the call of the same `D(O)` procedure, with the equality set: EC's `call (_ : ={glob B, x,
…})`, the oracles' judgments closed by `sim`; the goal of the code before the call, or `none`.
`Logic/ECSimAbstract.lean` sets it (the call tactics come later than this file). -/
initialize simAbstractCallHook :
    IO.Ref (MVarId → Array Lean.Expr × Array Lean.Expr → TacticM (Option MVarId)) ←
  IO.mkRef fun _ _ => pure none

/-- `auto_close` (`Logic/ECClose.lean`, which imports this file) on `g`, when the environment has
it: the goals left (`[g]` if it does not close it). -/
def autoCloseIfAvailable (g : MVarId) : TacticM (List MVarId) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic "auto_close" | return [g]
  let s ← saveState
  try
    let gs ← evalTacticAt stx g
    if gs.isEmpty then return [] else s.restore; return [g]
  catch _ => s.restore; return [g]

/-- EC's `sim` on the relational goal `g`, backwards (see the module docstring); the goals left.
`open?`: the precondition is a metavariable to be found (a branch of a conditional), assigned the
relation left where the statements are used up. -/
partial def sim (g : MVarId) (frame? : Option Lean.Expr := none) (fuel : Nat := 400)
    (eqset : Array Lean.Expr × Array Lean.Expr := (#[], #[]))
    (inv? : Option (Lean.Expr × Array Lean.Expr) := none)
    (leaf? : Option (IO.Ref (Option MVarId)) := none) :
    TacticM (List MVarId) := do
  if fuel == 0 then return [g]
  -- the deterministic code at the end of both sides
  let g ← Judgment.wpDet g none
  let ty ← prhlGoal g "sim"
  -- EC's equality set: the precondition's, at the start (a branch's precondition is still open)
  let eqset ← if eqset.1.isEmpty && eqset.2.isEmpty then g.withContext (eqSetOf (ty.getArg! 0))
    else pure eqset
  let k₁ ← lastKind (ty.getArg! 1)
  let k₂ ← lastKind (ty.getArg! 2)
  match k₁, k₂ with
  | .skip, .skip =>
    -- both used up: an open precondition is what is left, else the implication
    let pre ← instantiateMVars (ty.getArg! 0)
    if pre.getAppFn.isMVar then
      let ty' ← g.getType
      let post := (← instantiateMVars ty').getArg! 3
      unless ← isDefEq pre post do return [g]
      let gs ← applyLemma ``prhlStmt_skip g
      for h in gs do
        let _ ← evalTacticAt (← `(tactic| exact fun _ _ h => h)) h
      return []
    if debug.sim.get (← getOptions) then
      IO.eprintln s!"sim (skip): precondition not open: {← ppExpr pre}"
    let g ← equivSkip g
    -- the implication at the top of the code, its closing attempts left to the caller where it
    -- asks for that (`leaf?`: in a script that goes on with this goal the attempts have to
    -- fail, `Logic/ScriptLookahead.lean`)
    if let some ref := leaf? then
      ref.set (some g)
      return [g]
    -- what `closeImp` leaves (the inlined calls' copies of parameters, pairs): `auto_close`, as
    -- for the loops' bodies
    (← closeImp g).flatMapM autoCloseIfAvailable
  | .cond, .cond =>
    let s ← saveState
    let g₀ := g
    let g ← HoareSplit.hoareSplit 1 g
    -- by hand, not `applyLemma`: the branches' relations `Aₜ`, `Aₑ` stay ordinary metavariables,
    -- for the branches' `sim` to assign
    let c ← mkConstWithFreshMVarLevels ``prhlStmt_seq_if_bwd
    let cTy ← inferType c
    let names := cTy.getForallBinderNames
    let (ms, _, concl) ← forallMetaTelescope cTy
    unless ← isDefEq concl (← g.getType) do return [g]
    let arg (n : Name) : TacticM MVarId := do
      let some i := names.findIdx? (· == n) | throwError "sim: no argument `{n}`"
      let m := ms[i]!.mvarId!
      m.setKind .syntheticOpaque
      return m
    let ht ← arg `ht
    let he ← arg `he
    let h ← arg `h
    g.assign (mkAppN c ms)
    let rt ← sim ht frame? (fuel - 1) eqset inv?
    let re ← sim he frame? (fuel - 1) eqset inv?
    -- a branch `sim` does not finish leaves its precondition open: EC's `sim` stops at the
    -- conditional then
    for n in [`Aₜ, `Aₑ] do
      let some i := names.findIdx? (· == n) | continue
      if (← instantiateMVars ms[i]!).getAppFn.isMVar then
        if debug.sim.get (← getOptions) then
          let left := if n == `Aₜ then rt else re
          let msg ← match left.head? with
            | some h => h.withContext do
                pure s!"{← ppExpr (← instantiateMVars (← h.getType))}"
            | none => pure "(no goal)"
          IO.eprintln s!"sim (if, branch {n} not finished): {msg}"
        s.restore
        return [g₀]
    let h ← Judgment.simpArg h 3 relSimpDecls []
    return rt ++ re ++ (← sim h frame? (fuel - 1) eqset inv? leaf?)
  | .call, .call =>
    -- with a frame: the call rule for states equal outside it, the callee's disjointness from
    -- it by `fp_disjoint`
    if let some L := frame? then
      let s ← saveState
      try
        let g ← HoareSplit.hoareSplit 1 g
        let c ← mkConstWithFreshMVarLevels ``prhlStmt_seq_call_outside
        let cTy ← inferType c
        let names := cTy.getForallBinderNames
        let (ms, _, concl) ← forallMetaTelescope cTy
        let some iL := names.findIdx? (· == `L) | throwError "sim: no `L`"
        unless ← isDefEq ms[iL]! L do throwError "sim: the frame does not fit"
        unless ← isDefEq concl (← g.getType) do throwError "sim: not the frame's call rule"
        g.assign (mkAppN c ms)
        let some iM := names.findIdx? (· == `hM) | throwError "sim: no `hM`"
        let some ip := names.findIdx? (· == `hpre) | throwError "sim: no `hpre`"
        let hM := ms[iM]!.mvarId!
        let [] ← runOn hM (← `(tactic| ((try simp only [Footprint.lens_pair]); fp_disjoint)))
          | throwError "sim: the callee touches the frame"
        let hp := ms[ip]!.mvarId!
        hp.setKind .syntheticOpaque
        return ← sim (← Judgment.simpArg hp 3 relSimpDecls []) frame? (fuel - 1) eqset inv? leaf?
      catch _ => s.restore
    -- EC's `sim` with an equality set: a region the precondition keeps equal, the callee in it
    -- (not when the precondition keeps all globals equal, `byequiv`'s `={glob}` of the whole
    -- memory: the plain call rule then keeps them, and the code after needs them all)
    -- (no equality set for the call found: the plain call rule below, which asks for all globals
    -- equal; said aloud if it is then used, `ECReport.fallback`)
    let mut noEqset? : Option Exception := none
    unless ← keepsAllGlobals ((← prhlGoal g "sim").getArg! 0) do
      match ← callGlob g eqset with
      | (some g', _) => return ← sim g' frame? (fuel - 1) eqset inv? leaf?
      | (none, e?) => noEqset? := e?
    -- a declared module applied to oracles: the equality set as the invariant of its oracles
    if noEqset?.isSome then
      if let some g' ← (← simAbstractCallHook.get) g eqset then
        return ← sim g' frame? (fuel - 1) eqset inv? leaf?
    -- two concrete callees the equality set's call rule does not take (they are not the same
    -- term: `S(IF'(F)).fi`, `S(Valid2(F)).fi`), in strict mode: `sim` stops here, and its caller
    -- inlines them, as EC's `sim` goes into such callees.  Not the plain call rule below on
    -- callees `simp` proves equal: there it is a fallback, an error
    if noEqset?.isSome && ec.strict.get (← getOptions) then
      let ty ← instantiateMVars (← g.getType)
      if let some M₁ := lastCalleeModule? (ty.getArg! 1) then
        if let some M₂ := lastCalleeModule? (ty.getArg! 2) then
          if (← concreteCallee M₁) && (← concreteCallee M₂) then return [g]
    let s ← saveState
    let called? ← try
      -- calls of procedures spelled differently (an abstract procedure with oracles that are
      -- the same once unfolded, `A(Bounder(FM(C,P)))` and `A(Bounder(FInit(C(P))))`): their
      -- equality by `simp` (the modules' `apply_simp` lemmas), then `rfl`
      let gs ← runOn g (← `(tactic| equiv_call))
      -- the callees' equality within a budget: oracles that differ (`A(Bounder(FInit(RO)))`,
      -- `A(Bounder(RO))`) fail it, and are left to EC's `call (_: ={…})`
      let gs ← gs.filterMapM fun h => do
        unless (← h.getTag).eraseMacroScopes == `callee do return some h
        let s ← saveState
        let ok ← tryCatchRuntimeEx
          (withCurrHeartbeats <|
            withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 * 1000 }) do
              -- (`simp` may close it alone: two aliases of the same procedure)
              let rest ← runOn h (← `(tactic| first | (simp <;> rfl) | rfl))
              pure rest.isEmpty)
          (fun _ => pure false)
        unless ok do s.restore; throwError "sim: the callees differ"
        return none
      pure (some gs)
    catch _ => pure none
    if called?.isSome then
      if let some e := noEqset? then
        ECReport.fallback "sim" m!"no equality set for the call (a region the precondition \
          keeps equal that contains the callee); using the plain call rule, which asks for all \
          globals equal" (some e)
    match called? with
    | some [g'] => sim g' frame? (fuel - 1) eqset inv? leaf?
    | some gs => return gs
    | none => s.restore; return [g]
  | .loop, .loop =>
    -- EC's `sim` through two loops: its equality set as the invariant (the relation after them,
    -- and the variables the loops mention equal; else, when the relation after them reads what
    -- the loops change, the equalities of the variables it reads instead of it); the bodies by
    -- `sim`, the guards agree and the exit by `closeImp`, then on before the loops.  Otherwise it
    -- stops at them.
    let s ← saveState
    -- (`mode`: 0 `loopInv`/EC's `sim (_: J)`, 1 the equality set alone, 2 with the locals
    -- named differently on the two sides paired, `loopInvPairs`)
    let attempt (mode : Nat) : TacticM (List MVarId) := do
      let g ← HoareSplit.hoareSplit 1 g
      let ty ← prhlGoal g "sim"
      let B ← instantiateMVars (ty.getArg! 3)
      if B.getAppFn.isMVar then throwError "sim: the relation after the loops is open"
      let l₁ := stripLets (lastOf (ty.getArg! 1))
      let l₂ := stripLets (lastOf (ty.getArg! 2))
      let I ← if mode == 1 then loopInvEq B l₁ l₂
        else if mode == 2 then loopInvPairs B l₁ l₂
        else match inv? with
        | some (J, xs) => loopInvWith J eqset.1 xs l₁ l₂
        | none => loopInv B #[l₁, l₂]
      let c ← mkConstWithFreshMVarLevels ``prhlStmt_seq_while
      let (ms, _, concl) ← forallMetaTelescope (← inferType c)
      unless ← isDefEq ms[0]! I do throwError "sim: the invariant"
      unless ← isDefEq concl ty do throwError "sim: not two loops"
      g.assign (← instantiateMVars (mkAppN c ms))
      let n := ms.size
      let (gGuard, gBody, gExit, gPre) :=
        (ms[n - 4]!.mvarId!, ms[n - 3]!.mvarId!, ms[n - 2]!.mvarId!, ms[n - 1]!.mvarId!)
      for m in [gGuard, gBody, gExit, gPre] do m.setKind .syntheticOpaque
      let rb ← sim (← Judgment.simpArg gBody 0 relSimpDecls []) frame? (fuel - 1) eqset inv?
      -- what `sim` leaves of the bodies (a relation between different variables, `glob A` past
      -- writes): `auto_close`
      let rb ← rb.flatMapM autoCloseIfAvailable
      if let some r := rb.head? then
        throwError "sim: the loops' bodies:{indentExpr (← instantiateMVars (← r.getType))}"
      for m in [gGuard, gExit] do
        let m ← generalizeReadsRelOr "sim" m
        let r ← closeImp m
        let r ← r.flatMapM autoCloseIfAvailable
        if let some m' := r.head? then
          throwError "sim: the loops' guards or exit:{indentExpr (← instantiateMVars (← m'.getType))}"
      sim gPre frame? (fuel - 1) eqset inv? leaf?
    try attempt 0
    catch e =>
      s.restore
      if debug.sim.get (← getOptions) then
        -- printed, not logged: an enclosing rule's `restore` would drop a log message
        IO.eprintln s!"sim (loops): {← e.toMessageData.toString}"
      if inv?.isSome then return [g]
      try attempt 1
      catch e =>
        s.restore
        if debug.sim.get (← getOptions) then
          IO.eprintln s!"sim (loops, equality set): {← e.toMessageData.toString}"
        -- the equality set with EC's frame on exit (`simWhileHook`): the relation after the
        -- loops may relate variables the loops keep (`x0{1}` with `x1{2}`), as it was before them
        try
          let g' ← HoareSplit.hoareSplit 1 g
          let ty ← prhlGoal g' "sim"
          let B ← instantiateMVars (ty.getArg! 3)
          if B.getAppFn.isMVar then throwError "sim: the relation after the loops is open"
          let I ← loopInvEqWritten B (stripLets (lastOf (ty.getArg! 1)))
            (stripLets (lastOf (ty.getArg! 2)))
          let some (gBody, gPre) ← (← simWhileHook.get) g' I
            | throwError "sim: no framed loop rule"
          for m in [gBody, gPre] do m.setKind .syntheticOpaque
          let rb ← sim (← Judgment.simpArg gBody 0 relSimpDecls []) frame? (fuel - 1) eqset inv?
          let rb ← rb.flatMapM autoCloseIfAvailable
          if let some r := rb.head? then
            throwError "sim: the loops' bodies:{indentExpr (← instantiateMVars (← r.getType))}"
          return ← sim gPre frame? (fuel - 1) eqset inv? leaf?
        catch e =>
          s.restore
          if debug.sim.get (← getOptions) then
            IO.eprintln s!"sim (loops, equality set, framed): {← e.toMessageData.toString}"
        -- EC's equality set of pairs: an inlined callee's locals, named differently on the two
        -- sides (`i0` against `i`), related at their corresponding positions
        try attempt 2
        catch e =>
          s.restore
          if debug.sim.get (← getOptions) then
            IO.eprintln s!"sim (loops, pairs): {← e.toMessageData.toString}"
          return [g]
  | .sample, .sample =>
    let s ← saveState
    try
      let gs ← runOn g (← `(tactic| equiv_rnd))
      match gs with
      | [g'] => sim g' frame? (fuel - 1) eqset inv? leaf?
      | _ => return gs
    catch _ =>
      s.restore
      -- a product sampling against two samplings (`x <$ d1 \`*\` d2` against `x₁ <$ d1;
      -- x₂ <$ d2`, either side), coupled by the identity: EC's `sample_sample2`
      try
        let gs ← runOn g (← `(tactic| equiv_rnd_dprod))
        match gs with
        | [g'] => sim g' frame? (fuel - 1) eqset inv? leaf?
        | _ => return gs
      catch _ => s.restore; return [g]
  | _, _ => return [g]

end ECSim

open Lean Elab Tactic ECSim in
/-- **EC's `inline*`** on a statement judgment, on both sides of a relational one or on side `i`
with `stmt_inline*{i}`. -/
-- two tokens: `stmt_inline*` would be read as `stmt_inline` and `*`
elab "stmt_inline" "*" s:(Judgment.judgmentSide)? : tactic =>
  liftMetaTactic1 fun g => some <$> inlineAllSides g (Judgment.sideOf? s)

open Lean Elab Tactic ECSim in
/-- **EC's `inline*`** on a `phoare` statement judgment. -/
elab "phoare_inline" "*" : tactic => liftMetaTactic1 fun g => some <$> inlineAllSides g none

open Lean Elab Tactic ECSim in
/-- **EC's `inline*`** on a Hoare triple about a statement. -/
elab "hoare_inline" "*" : tactic => liftMetaTactic1 fun g => some <$> inlineAllSides g none

open Lean Elab Tactic ECSim in
/-- **EC's `sim`**: see the module docstring. -/
elab "sim" : tactic => withMainContext do
  let self ← getRef
  -- does the script go on with this goal (`Logic/ScriptLookahead.lean`)?  The attempts to close
  -- the implication at the top of the code then have to fail, if that is all `sim` leaves
  let goesOn ← if (← getUnsolvedGoals).length == 1 then ScriptLookahead.nextNeedsGoal self
    else pure false
  let g ← ECProc.accessorNorm (← getMainGoal)
  let s ← saveState
  let leaf ← IO.mkRef (none : Option MVarId)
  let gs ← sim g (leaf? := if goesOn then some leaf else none)
  -- (with other goals left the attempts are made now, as `sim` makes them)
  let gs ← match ← leaf.get with
    | some h =>
      if gs == [h] then pure gs else
        gs.flatMapM fun h' => do
          if h' == h then (← closeImp h).flatMapM autoCloseIfAvailable else pure [h']
    | none => pure gs
  -- calls of different concrete procedures (`G4.S(F.LRO).f`, `S(IF).f`), where EC's `sim` goes
  -- into the callees: our call rule stops at them (inside a conditional, `sim` then stops before
  -- it and does nothing), so the callees inlined (`inline*`), then `sim` and `auto_close` on what
  -- it leaves — kept only if that closes the goal.  (Inlining inside a branch would put the
  -- branch's open precondition under the inliner's frame.)  Only when `sim` made no progress: a
  -- partial `sim` (EC's `sim;` before further steps) stays as it is.
  unless gs == [g] do replaceMainGoal gs; return
  let sPlain ← saveState
  s.restore
  let ok ← try
      let g' ← inlineAllSides g none
      if g' == g then pure false else
        let gs' ← sim g'
        let rest ← gs'.flatMapM autoCloseIfAvailable
        pure rest.isEmpty
    catch _ => pure false
  if ok then replaceMainGoal [] else
    sPlain.restore
    replaceMainGoal gs

open Lean Meta Elab Tactic ECSim PRHLWp in
/-- **EC's `sim (_: I)`**: `sim` with the relation `I` (`§x{1}`, `§y{2}`; EC's
`={m,mi}(Perm,PRPi)` is `§Perm.m{1} = §PRPi.m{2} ∧ …`) kept through loops, with EC's equality
set: the loops' invariant is `I`, the variables both loops mention equal, and the
precondition's equalities the loops keep. -/
elab "sim" " (" "_" " : " I:term ")" : tactic => withMainContext do
  let g ← ECProc.accessorNorm (← getMainGoal)
  let ty ← prhlGoal g "sim"
  let Ie ← g.withContext (elabRelCond ty I)
  let xs ← g.withContext (eqVarsOf (ty.getArg! 0))
  let gs ← sim g none 400 (#[], #[]) (some (Ie, xs))
  replaceMainGoal gs

open Lean Meta Elab Tactic ECSim PRHLWp in
/-- **EC's `sim n₁ n₂`**: `sim` on the code after the first `n₁` statements of the left side and
the first `n₂` of the right; the goal left is the code before, its postcondition what `sim` needs
(the relation between the two parts is open, for `sim` to compute). -/
elab "sim" ppSpace n₁:num ppSpace n₂:num : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← prhlGoal g "sim"
  let l₁ ← HoareSplit.seqLength (ty.getArg! 1)
  let l₂ ← HoareSplit.seqLength (ty.getArg! 2)
  unless n₁.getNat ≤ l₁ && n₂.getNat ≤ l₂ do
    throwError "sim: the sides have {l₁} and {l₂} statements"
  let g ← HoareSplit.hoareSplit (l₁ - n₁.getNat) g (some 1)
  let g ← HoareSplit.hoareSplit (l₂ - n₂.getNat) g (some 2)
  g.withContext do
    -- `prhlStmt_seq` by hand: its middle relation an ordinary metavariable, for `sim` to assign
    let c ← mkConstWithFreshMVarLevels ``prhlStmt_seq
    let (ms, _, concl) ← forallMetaTelescope (← inferType c)
    unless ← isDefEq concl (← g.getType) do throwError "sim: cannot cut the code"
    g.assign (mkAppN c ms)
    let hAfter := ms[ms.size - 2]!.mvarId!
    let hBefore := ms[ms.size - 1]!.mvarId!
    hAfter.setKind .syntheticOpaque
    hBefore.setKind .syntheticOpaque
    let rest ← sim hAfter
    replaceMainGoal (rest ++ [hBefore])

open Lean Elab Tactic ECSim in
/-- **EC's `sim` with a frame**: `sim / x₁, …, xₙ`, the states equal except on the globals `xᵢ`
(EC's `={glob A}`: variables the calls of the same procedure do not touch, written by one side
only or at different times), calls of the same procedure by `prhlStmt_seq_call_outside`. -/
elab "sim" " / " xs:term,+ : tactic => withMainContext do
  let xs := xs.getElems
  let some last := xs.back? | throwError "sim: a frame"
  let L ← (xs.pop).foldrM (fun x acc => `(Lens.pair $x $acc)) last
  let Le ← Term.elabTerm L none
  Term.synthesizeSyntheticMVarsNoPostponing
  let g ← getMainGoal
  -- the clone's names as the code spells them (`SRO.RO.m` ↦ `SecureRO.RO.m`)
  let gs ← sim g (some (← unfoldCloneAliases (← instantiateMVars Le)))
  replaceMainGoal gs

end GaudisCrypt
