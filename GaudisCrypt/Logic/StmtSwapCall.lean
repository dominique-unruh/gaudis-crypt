import GaudisCrypt.Logic.StmtSwap
import GaudisCrypt.Logic.PHoareWp
import GaudisCrypt.Logic.PRHLStmt
import GaudisCrypt.Logic.ECConseqAuto

/-!
# Swapping two probabilistic statements (EC's `swap`)

EC's `swap` exchanges two statements when neither writes what the other reads or writes.
`Logic/StmtSwap.lean` has the cases where one of the two is deterministic or a sampling.  Here:

* **two calls** whose callees have disjoint footprints (`Stmt.Swaps.call_call`, by
  `ProgramDenotation.commute_of_disjoint_footprint`); each call keeps what the other's
  arguments read, which may be the same local, or a global outside the other callee;
* a statement and a **conditional** whose guard it keeps, when it swaps with both branches
  (`Stmt.Swaps.ite_right`); a statement and a **sequence**, when it swaps with both parts.

"Keeps" is the frame of `Logic/ECConseqFrame.lean` (what a statement does not write, read off
its code).  `stmt_swap` tries these rules where it has no other (`StmtSwap.swapPairHook`), so EC's
`swap{1} [3..7] -2` moves a block of calls past a conditional that calls another module, before
any inlining.
-/

namespace GaudisCrypt

/-- `a; b` and `b; a` have the same expectations. -/
def Stmt.Swaps (a b : Stmt) : Prop :=
  ∀ (g : ProgramState → ENNReal) (σ : ProgramState),
    Stmt.ewp (StmtWithHoles.seq a b) g σ = Stmt.ewp (StmtWithHoles.seq b a) g σ

/-- Equivalent statements have the same expectations. -/
theorem Stmt.ewp_eq_of_equiv {a b : Stmt} (h : StmtWithHoles.Equiv a b)
    (g : ProgramState → ENNReal) (σ : ProgramState) : a.ewp g σ = b.ewp g σ :=
  phoareStmt_of_equiv (A := fun τ => τ = σ) (ρ := Eq) (r := fun _ => b.ewp g σ) h
    (fun _ hτ => by rw [hτ]) σ rfl

namespace Stmt.Swaps

theorem of_equiv {a b : Stmt}
    (h : StmtWithHoles.Equiv (.seq a b : Stmt) (.seq b a)) : Stmt.Swaps a b :=
  fun g σ => Stmt.ewp_eq_of_equiv h g σ

theorem equiv {a b : Stmt} (h : Stmt.Swaps a b) :
    StmtWithHoles.Equiv (.seq a b : Stmt) (.seq b a) :=
  Stmt.equiv_of_ewp h

theorem symm {a b : Stmt} (h : Stmt.Swaps a b) : Stmt.Swaps b a := fun g σ => (h g σ).symm

theorem skip_right {a : Stmt} : Stmt.Swaps a StmtWithHoles.skip := fun g σ => by
  rw [Stmt.ewp_seq, Stmt.ewp_seq, Stmt.ewp_skip, Stmt.ewp_skip]

theorem skip_left {a : Stmt} : Stmt.Swaps StmtWithHoles.skip a := skip_right.symm

/-- A statement that swaps with two statements swaps with their sequence. -/
theorem seq_right {a b₁ b₂ : Stmt} (h₁ : Stmt.Swaps a b₁) (h₂ : Stmt.Swaps a b₂) :
    Stmt.Swaps a (.seq b₁ b₂) := fun g σ => by
  have e₂ : a.ewp (b₂.ewp g) = b₂.ewp (a.ewp g) := funext fun τ => by
    have := h₂ g τ
    rwa [Stmt.ewp_seq, Stmt.ewp_seq] at this
  have e₁ := h₁ (b₂.ewp g) σ
  rw [Stmt.ewp_seq, Stmt.ewp_seq] at e₁
  rw [Stmt.ewp_seq, Stmt.ewp_seq, Stmt.ewp_seq, Stmt.ewp_seq, e₁, e₂]

theorem seq_left {a₁ a₂ b : Stmt} (h₁ : Stmt.Swaps a₁ b) (h₂ : Stmt.Swaps a₂ b) :
    Stmt.Swaps (.seq a₁ a₂) b :=
  (seq_right h₁.symm h₂.symm).symm

/-- A statement that keeps the guard of a conditional (`F` relates its start to its end, and the
guard is the same over `F`) and swaps with both branches swaps with the conditional. -/
theorem ite_right {a t e : Stmt} {c : Getter Bool ProgramState}
    (F : ProgramState → ProgramState → Prop)
    (hF : ∀ σ, (programDenotation a σ).satisfies fun r => F σ r.2)
    (hc : ∀ σ τ, F σ τ → c.get τ = c.get σ)
    (ht : Stmt.Swaps a t) (he : Stmt.Swaps a e) :
    Stmt.Swaps a (.ifThenElse c t e) := fun g σ => by
  have et : a.ewp (t.ewp g) σ = t.ewp (a.ewp g) σ := by
    have := ht g σ
    rwa [Stmt.ewp_seq, Stmt.ewp_seq] at this
  have ee : a.ewp (e.ewp g) σ = e.ewp (a.ewp g) σ := by
    have := he g σ
    rwa [Stmt.ewp_seq, Stmt.ewp_seq] at this
  rw [Stmt.ewp_seq, Stmt.ewp_seq, Stmt.ewp_ifThenElse, Stmt.ewp_ifThenElse]
  have key : a.ewp (fun τ => if c.get τ then t.ewp g τ else e.ewp g τ) σ
      = a.ewp (fun τ => if c.get σ then t.ewp g τ else e.ewp g τ) σ := by
    simp only [Stmt.ewp, ProgramDenotation.wp]
    exact SubProbability.expected_congr_satisfies (hF σ) fun r hr => by rw [hc σ r.2 hr]
  rw [key]
  by_cases h : c.get σ = true
  · simp only [h, if_true]; exact et
  · simp only [h]; exact ee

theorem ite_left {a t e : Stmt} {c : Getter Bool ProgramState}
    (F : ProgramState → ProgramState → Prop)
    (hF : ∀ σ, (programDenotation a σ).satisfies fun r => F σ r.2)
    (hc : ∀ σ τ, F σ τ → c.get τ = c.get σ)
    (ht : Stmt.Swaps t a) (he : Stmt.Swaps e a) :
    Stmt.Swaps (.ifThenElse c t e) a :=
  (ite_right F hF hc ht.symm he.symm).symm

end Stmt.Swaps

/-- Two procedures with disjoint footprints run on the globals in either order. -/
theorem Procedure.ewp_comm {sig₁ sig₂ : ProcedureSignature} {p₁ : Procedure sig₁}
    {p₂ : Procedure sig₂} {R₁ R₂ : Footprint VariableAssignment}
    (a₁ : sig₁.ParamType) (a₂ : sig₂.ParamType)
    (h₁ : (procedureDenotation p₁ a₁).inFootprint R₁)
    (h₂ : (procedureDenotation p₂ a₂).inFootprint R₂) (hd : R₁ ≤ R₂ᶜ)
    (G : sig₁.ret → sig₂.ret → VariableAssignment → ENNReal) (gl : VariableAssignment) :
    p₁.ewp a₁ (fun r₁ g₁ => p₂.ewp a₂ (fun r₂ g₂ => G r₁ r₂ g₂) g₁) gl
      = p₂.ewp a₂ (fun r₂ g₂ => p₁.ewp a₁ (fun r₁ g₁ => G r₁ r₂ g₁) g₂) gl := by
  have h := ProgramDenotation.commute_of_disjoint_footprint h₁ h₂ hd
  have key := congrArg (fun (q : ProgramDenotation VariableAssignment (sig₁.ret × sig₂.ret)) =>
    q.wp (fun r => G r.1.1 r.1.2 r.2) gl) h
  simpa only [wp_bind, wp_pure, Procedure.ewp] using key

/-- **Swap two calls** whose callees have disjoint footprints.  Each call keeps what the other's
arguments read (`F₁`, `F₂` relate a call's start to its end: the two calls may read the same
local, EC's `swap` asks only that neither writes what the other reads), and the result variables
are two variables outside the globals. -/
theorem Stmt.Swaps.call_call {sig₁ sig₂ : ProcedureSignature}
    {y₁ : Setter sig₁.ret ProgramState} {y₂ : Setter sig₂.ret ProgramState}
    {p₁ : Procedure sig₁} {p₂ : Procedure sig₂}
    {a₁ : Getter sig₁.ParamType ProgramState} {a₂ : Getter sig₂.ParamType ProgramState}
    {R₁ R₂ : Footprint VariableAssignment}
    (h₁ : ∀ a, (procedureDenotation p₁ a).inFootprint R₁)
    (h₂ : ∀ a, (procedureDenotation p₂ a).inFootprint R₂) (hd : R₁ ≤ R₂ᶜ)
    (F₁ F₂ : ProgramState → ProgramState → Prop)
    (hF₁ : ∀ σ, (programDenotation (Stmt.call y₁ p₁ a₁) σ).satisfies fun r => F₁ σ r.2)
    (hF₂ : ∀ σ, (programDenotation (Stmt.call y₂ p₂ a₂) σ).satisfies fun r => F₂ σ r.2)
    (ha₁ : ∀ σ τ, F₂ σ τ → a₁.get τ = a₁.get σ)
    (ha₂ : ∀ σ τ, F₁ σ τ → a₂.get τ = a₂.get σ)
    (hc₁ : ∀ v gl σ, y₁.set v (ProgramState.globalL.set gl σ)
      = ProgramState.globalL.set gl (y₁.set v σ))
    (hc₂ : ∀ v gl σ, y₂.set v (ProgramState.globalL.set gl σ)
      = ProgramState.globalL.set gl (y₂.set v σ))
    (hy : ∀ v₁ v₂ σ, y₁.set v₁ (y₂.set v₂ σ) = y₂.set v₂ (y₁.set v₁ σ)) :
    Stmt.Swaps (Stmt.call y₁ p₁ a₁) (Stmt.call y₂ p₂ a₂) := fun g σ => by
  have hg₁ : ∀ v gl, (y₁.set v (ProgramState.globalL.set gl σ)).globals = gl := fun v gl => by
    rw [hc₁, globals_globalL_set]
  have hg₂ : ∀ v gl, (y₂.set v (ProgramState.globalL.set gl σ)).globals = gl := fun v gl => by
    rw [hc₂, globals_globalL_set]
  have hs₁ : ∀ v₁ v₂ g₁ g₂, y₂.set v₂ (ProgramState.globalL.set g₂
      (y₁.set v₁ (ProgramState.globalL.set g₁ σ)))
      = y₂.set v₂ (y₁.set v₁ (ProgramState.globalL.set g₂ σ)) := fun v₁ v₂ g₁ g₂ => by
    rw [hc₁ v₁ g₁, ProgramState.globalL.set_set, ← hc₁]
  have hs₂ : ∀ v₁ v₂ g₁ g₂, y₁.set v₁ (ProgramState.globalL.set g₁
      (y₂.set v₂ (ProgramState.globalL.set g₂ σ)))
      = y₂.set v₂ (y₁.set v₁ (ProgramState.globalL.set g₁ σ)) := fun v₁ v₂ g₁ g₂ => by
    rw [hc₂ v₂ g₂, ProgramState.globalL.set_set, ← hc₂, hy]
  -- under the first call, the second's arguments are those at the start
  have e₁ : Stmt.ewp (Stmt.call y₁ p₁ a₁) (Stmt.ewp (Stmt.call y₂ p₂ a₂) g) σ
      = Stmt.ewp (Stmt.call y₁ p₁ a₁) (fun τ => p₂.ewp (a₂.get σ)
          (fun v gl => g (y₂.set v (ProgramState.globalL.set gl τ))) τ.globals) σ := by
    rw [Stmt.ewp_call y₂ p₂ a₂ g]
    simp only [Stmt.ewp, ProgramDenotation.wp]
    exact SubProbability.expected_congr_satisfies (hF₁ σ) fun r hr => by rw [ha₂ σ r.2 hr]
  have e₂ : Stmt.ewp (Stmt.call y₂ p₂ a₂) (Stmt.ewp (Stmt.call y₁ p₁ a₁) g) σ
      = Stmt.ewp (Stmt.call y₂ p₂ a₂) (fun τ => p₁.ewp (a₁.get σ)
          (fun v gl => g (y₁.set v (ProgramState.globalL.set gl τ))) τ.globals) σ := by
    rw [Stmt.ewp_call y₁ p₁ a₁ g]
    simp only [Stmt.ewp, ProgramDenotation.wp]
    exact SubProbability.expected_congr_satisfies (hF₂ σ) fun r hr => by rw [ha₁ σ r.2 hr]
  rw [Stmt.ewp_seq, Stmt.ewp_seq, e₁, e₂]
  simp only [Stmt.ewp_call, hg₁, hg₂, hs₁, hs₂]
  exact Procedure.ewp_comm (a₁.get σ) (a₂.get σ) (h₁ _) (h₂ _) hd
    (fun v₁ v₂ gl => g (y₂.set v₂ (y₁.set v₁ (ProgramState.globalL.set gl σ)))) σ.globals

namespace StmtSwapCall

open Lean Meta Elab Tactic TacticMisc

/-- The frame of the statement `s` for what the getter `e` reads (`ECConseqFrame.frameOf`), and
the proof that `e` is the same over it: `∀ σ τ, F σ τ → e.get τ = e.get σ`. -/
def keeps (s e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (ls, gls) ← ECSim.varsOf #[e]
  let xs := ls ++ (← gls.mapM fun x => mkAppM ``Lens.intoGlobal #[x])
  let rs ← ECConseqFrame.regionsOf #[e]
  let (F, hF) ← ECConseqFrame.frameOf s xs rs
  let ps := mkConst ``ProgramState
  let he ← withLocalDeclD `σ ps fun σ => withLocalDeclD `τ ps fun τ =>
    withLocalDeclD `hF (F.beta #[σ, τ]) fun h => do
      let eqs := (← ECConseqAuto.conjuncts h (← inferType h)).map (·.1)
      let r₁ ← Judgment.simpWithNames PRHLWp.relSimpDecls [] (← mkAppM ``Getter.get #[e, τ])
      let r₂ ← r₁.mkEqTrans (← ECConseqAuto.simpRules r₁.expr eqs [])
      let r₃ ← Judgment.simpWithNames PRHLWp.relSimpDecls [] (← mkAppM ``Getter.get #[e, σ])
      unless ← isDefEq r₂.expr r₃.expr do
        throwError "stmt_swap: the statement{indentExpr s}\nmay write what{indentExpr e}\n\
          reads"
      mkLambdaFVars #[σ, τ, h] (← mkEqTrans (← r₂.getProof) (← mkEqSymm (← r₃.getProof)))
  return (F, hF, he)

/-- Is `s` a call statement? -/
def isCall (s : Lean.Expr) : Bool :=
  s.isAppOf ``StmtWithHoles.call || s.isAppOf ``Stmt.call

/-- `Stmt.Swaps.call_call` for the two call statements `a`, `b`: the callees' footprints those of
their modules (`fp_disjoint`), the frames by `keeps`, the result variables' equations by
`StmtSwap.discharge`. -/
def callCall (a b : Lean.Expr) : MetaM Lean.Expr := do
  let parts (s : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
    let n := s.getAppNumArgs
    let p ← whnfR (s.getArg! (n - 2))
    unless p.isAppOfArity ``Module.Proc.procedure 2 do
      throwError "stmt_swap: the callee{indentExpr p}\nis not a module's procedure"
    return (s.getArg! (n - 3), s.getArg! (n - 2), s.appArg!, p.getArg! 1)
  let (y₁, p₁, a₁, M₁) ← parts a
  let (y₂, p₂, a₂, M₂) ← parts b
  let inFp (M : Lean.Expr) : MetaM Lean.Expr := do
    let sig := (← whnfR (← inferType M)).appArg!
    withLocalDeclD `a (← mkAppM ``ProcedureSignature.ParamType #[sig]) fun x => do
      mkLambdaFVars #[x] (← mkAppM ``Module.Proc.inFootprint_fvP #[M, x])
  let h₁ ← inFp M₁
  let h₂ ← inFp M₂
  let R₁ ← mkAppM ``FVP.fvP #[M₁]
  let R₂ ← mkAppM ``FVP.fvP #[M₂]
  let hd ← ECConseqFrame.byTactic
    (← mkAppM ``LE.le #[R₁, ← mkAppM ``Compl.compl #[R₂]]) (← `(tactic| fp_disjoint))
  let (F₂, hF₂, ha₁) ← keeps b a₁
  let (F₁, hF₁, ha₂) ← keeps a a₂
  let c ← mkConstWithFreshMVarLevels ``Stmt.Swaps.call_call
  let cTy ← inferType c
  let names := cTy.getForallBinderNames
  let (ms, _, _) ← forallMetaTelescope cTy
  let set (n : Name) (v : Lean.Expr) : MetaM Unit := do
    let some i := names.findIdx? (· == n) | throwError "stmt_swap: no `{n}` in `call_call`"
    unless ← isDefEq ms[i]! v do throwError "stmt_swap: `{n}` of `call_call` does not fit"
  for (n, v) in [(`sig₁, a.getArg! (a.getAppNumArgs - 4)),
      (`sig₂, b.getArg! (b.getAppNumArgs - 4)), (`y₁, y₁), (`y₂, y₂), (`p₁, p₁), (`p₂, p₂),
      (`a₁, a₁), (`a₂, a₂), (`h₁, h₁), (`h₂, h₂), (`hd, hd), (`F₁, F₁), (`F₂, F₂),
      (`hF₁, hF₁), (`hF₂, hF₂), (`ha₁, ha₁), (`ha₂, ha₂)] do
    set n v
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    unless ← isProp t do continue
    let pf ← StmtSwap.discharge t none
    unless ← isDefEq m pf do throwError "stmt_swap: cannot use the proof of{indentExpr t}"
  instantiateMVars (mkAppN c ms)

/-- A proof of `Stmt.Swaps a b`, by the statements' syntax: the rules of `Logic/StmtSwap.lean`
where one of them is deterministic or a sampling, two calls by `callCall`, a conditional or a
sequence by its parts. -/
partial def swapsOf (a b : Lean.Expr) : MetaM Lean.Expr := do
  let goal ← mkAppM ``Stmt.Swaps #[a, b]
  let a' ← openStmt (stripLets (← instantiateMVars a))
  let b' ← openStmt (stripLets (← instantiateMVars b))
  let simple (s : Lean.Expr) : MetaM Bool := do
    if s.isAppOf ``StmtWithHoles.sample then return true
    return (← detOf? s).isSome
  let byParts : MetaM Lean.Expr := do
    if b'.isAppOf ``StmtWithHoles.skip then
      mkAppOptM ``Stmt.Swaps.skip_right #[a]
    else if a'.isAppOf ``StmtWithHoles.skip then
      mkAppOptM ``Stmt.Swaps.skip_left #[b]
    else if isCall a' && isCall b' then
      callCall a' b'
    else if b'.isAppOfArity ``StmtWithHoles.seq 3 then
      mkAppM ``Stmt.Swaps.seq_right
        #[← swapsOf a (b'.getArg! 1), ← swapsOf a (b'.getArg! 2)]
    else if a'.isAppOfArity ``StmtWithHoles.seq 3 then
      mkAppM ``Stmt.Swaps.seq_left
        #[← swapsOf (a'.getArg! 1) b, ← swapsOf (a'.getArg! 2) b]
    else if b'.isAppOfArity ``StmtWithHoles.ifThenElse 4 then
      let (F, hF, hc) ← keeps a (b'.getArg! 1)
      mkAppOptM ``Stmt.Swaps.ite_right #[a, b'.getArg! 2, b'.getArg! 3, b'.getArg! 1, F, hF, hc,
        ← swapsOf a (b'.getArg! 2), ← swapsOf a (b'.getArg! 3)]
    else if a'.isAppOfArity ``StmtWithHoles.ifThenElse 4 then
      let (F, hF, hc) ← keeps b (a'.getArg! 1)
      mkAppOptM ``Stmt.Swaps.ite_left #[b, a'.getArg! 2, a'.getArg! 3, a'.getArg! 1, F, hF, hc,
        ← swapsOf (a'.getArg! 2) b, ← swapsOf (a'.getArg! 3) b]
    else throwError "stmt_swap: no rule to swap{indentExpr a}\nwith{indentExpr b}"
  let pf ← if (← simple a') || (← simple b') then
      let st ← saveState
      try mkAppM ``Stmt.Swaps.of_equiv #[← StmtSwap.swapPairBasic a b]
      catch _ => st.restore; byParts
    else byParts
  mkExpectedTypeHint pf goal

initialize StmtSwap.swapPairHook.set fun a b => do
  return some (← mkAppM ``Stmt.Swaps.equiv #[← swapsOf a b])

end StmtSwapCall

end GaudisCrypt
