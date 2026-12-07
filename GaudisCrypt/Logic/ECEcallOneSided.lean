import GaudisCrypt.Logic.ECCallOneSided
import GaudisCrypt.Logic.AbstractCallUpto
import GaudisCrypt.Logic.ECCallUpto
import GaudisCrypt.Logic.SyntacticFrame
import GaudisCrypt.Logic.ECSim

/-!
# EasyCrypt's one-sided `ecall{i}` with a probability-one specification

    equiv_ecall{2} (h e₁ … eₙ)        -- EC's `ecall {2} (h e₁ … eₙ)`
    equiv_call{2} h                   -- EC's `call {2} h`, `h : phoare[ f : P ==> Q ] = 1`

On a relational judgment whose side `i` ends with a call `x <@ f(args)`, where
`h : ∀ z₁ … zₙ, phoare[ f : P ==> Q ] = 1` is a specification of the callee that holds with
probability `1` (EasyCrypt's way to use a deterministic procedure on one side: the Jasmin
procedures against a functional specification).  `e₁ … eₙ` are the values of the logical
variables, relational terms over the two states before the call (`§Glob.mem{2}`, `§state{2}`).

It leaves the judgment about the code before the call, whose postcondition is `P` at the call's
arguments and the old postcondition after any result and globals that `Q` allows
(`prhlStmt_seq_ecall_right`, `prhlStmt_seq_ecall_left`): the call terminates from `P`, and all
its outcomes satisfy `Q`.

As in EasyCrypt, what the callee does not write is kept: for the global variables that the
postcondition reads and that no statement of the callee's code assigns (`StmtWithHoles.WritesKeep`,
`Logic/SyntacticFrame.lean`), the globals `g` after the call have the value of before
(`prhlStmt_seq_ecall_right_frame`).  So a specification need not say that the memory is unchanged
when the procedure only reads it.

`equiv_call{i} H` with `H : islossless f` is `Logic/ECCallOneSided.lean`.
-/

namespace GaudisCrypt

variable {sig : ProcedureSignature} {p : Procedure sig}
  {P : sig.ParamType → VariableAssignment → Prop} {Q : sig.ret → VariableAssignment → Prop}

/-- A procedure with a specification that holds with probability `1` terminates from its
precondition. -/
theorem Procedure.ewp_one_of_phoareProc_eq_one
    (h : phoareProc P p (fun r g => indicatorE (Q r g)) Eq (fun _ _ => 1)) {a : sig.ParamType}
    {g : VariableAssignment} (hP : P a g) : p.ewp a (fun _ _ => 1) g = 1 :=
  le_antisymm (Procedure.ewp_const_le p a 1 g) <|
    calc (1 : ENNReal) = p.ewp a (fun r g => indicatorE (Q r g)) g := (h a g hP).symm
      _ ≤ p.ewp a (fun _ _ => 1) g := Procedure.ewp_mono p a (fun _ _ => indicatorE_le_one _) g

/-- A call terminates when its callee does, from the arguments and globals of the call. -/
theorem Stmt.call_wp_one_at (x : Setter sig.ret ProgramState)
    (args : Getter sig.ParamType ProgramState) (σ : ProgramState)
    (hp : p.ewp (args.get σ) (fun _ _ => 1) σ.globals = 1) :
    (programDenotation (Stmt.call x p args)).wp (fun _ => 1) σ = 1 := by
  have h := congrFun (Stmt.ewp_call x p args (fun _ => 1)) σ
  simp only [Stmt.ewp] at h
  exact h.trans hp

variable {A B : ProgramState → ProgramState → Prop} {s₁ s₂ : Stmt}

/-- **EC's `ecall{1} (h …)`** with `h` a specification that holds with probability `1`, chosen by
the two states before the call: the call `x₁ <- p(e₁)` at the end of the left side, nothing on
the right. -/
theorem prhlStmt_seq_ecall_left
    {P : ProgramState → ProgramState → sig.ParamType → VariableAssignment → Prop}
    {Q : ProgramState → ProgramState → sig.ret → VariableAssignment → Prop}
    (hp : ∀ σ₁ σ₂, phoareProc (P σ₁ σ₂) p (fun r g => indicatorE (Q σ₁ σ₂ r g)) Eq
      (fun _ _ => 1))
    {x₁ : Setter sig.ret ProgramState} {e₁ : Getter sig.ParamType ProgramState}
    (hpre : prhlStmt A s₁ s₂ fun σ₁ σ₂ => P σ₁ σ₂ (e₁.get σ₁) σ₁.globals ∧
      ∀ r g, Q σ₁ σ₂ r g → B (x₁.set r (ProgramState.globalL.set g σ₁)) σ₂) :
    prhlStmt A (.seq s₁ (Stmt.call x₁ p e₁)) s₂ B :=
  prhlStmt_seq_left (prhlStmt_post hpre fun σ₁ σ₂ hB =>
    ⟨Stmt.call_wp_one_at _ _ _ (Procedure.ewp_one_of_phoareProc_eq_one (hp σ₁ σ₂) hB.1),
      Stmt.call_satisfies fun r hr => hB.2 r.1 r.2
        ((hoareProc_of_phoareProc_eq_one (hp σ₁ σ₂)).satisfies hB.1 r hr)⟩)

/-- **EC's `ecall{2} (h …)`**: the mirror of `prhlStmt_seq_ecall_left`. -/
theorem prhlStmt_seq_ecall_right
    {P : ProgramState → ProgramState → sig.ParamType → VariableAssignment → Prop}
    {Q : ProgramState → ProgramState → sig.ret → VariableAssignment → Prop}
    (hp : ∀ σ₁ σ₂, phoareProc (P σ₁ σ₂) p (fun r g => indicatorE (Q σ₁ σ₂ r g)) Eq
      (fun _ _ => 1))
    {x₂ : Setter sig.ret ProgramState} {e₂ : Getter sig.ParamType ProgramState}
    (hpre : prhlStmt A s₁ s₂ fun σ₁ σ₂ => P σ₁ σ₂ (e₂.get σ₂) σ₂.globals ∧
      ∀ r g, Q σ₁ σ₂ r g → B σ₁ (x₂.set r (ProgramState.globalL.set g σ₂))) :
    prhlStmt A s₁ (.seq s₂ (Stmt.call x₂ p e₂)) B :=
  prhlStmt_of_symm (prhlStmt_seq_ecall_left (P := fun σ₂ σ₁ => P σ₁ σ₂)
    (Q := fun σ₂ σ₁ => Q σ₁ σ₂) (fun σ₂ σ₁ => hp σ₁ σ₂) hpre.symm)

/-- `prhlStmt_seq_ecall_left` with the syntactic frame: the callee's code keeps `G` of the
globals. -/
theorem prhlStmt_seq_ecall_left_frame {β : Type} (G : VariableAssignment → β)
    (hG : StmtWithHoles.WritesKeep G p.body)
    {P : ProgramState → ProgramState → sig.ParamType → VariableAssignment → Prop}
    {Q : ProgramState → ProgramState → sig.ret → VariableAssignment → Prop}
    (hp : ∀ σ₁ σ₂, phoareProc (P σ₁ σ₂) p (fun r g => indicatorE (Q σ₁ σ₂ r g)) Eq
      (fun _ _ => 1))
    {x₁ : Setter sig.ret ProgramState} {e₁ : Getter sig.ParamType ProgramState}
    (hpre : prhlStmt A s₁ s₂ fun σ₁ σ₂ => P σ₁ σ₂ (e₁.get σ₁) σ₁.globals ∧
      ∀ r g, G g = G σ₁.globals → Q σ₁ σ₂ r g →
        B (x₁.set r (ProgramState.globalL.set g σ₁)) σ₂) :
    prhlStmt A (.seq s₁ (Stmt.call x₁ p e₁)) s₂ B :=
  prhlStmt_seq_left (prhlStmt_post hpre fun σ₁ σ₂ hB =>
    ⟨Stmt.call_wp_one_at _ _ _ (Procedure.ewp_one_of_phoareProc_eq_one (hp σ₁ σ₂) hB.1),
      Stmt.call_satisfies fun r hr => hB.2 r.1 r.2
        (Procedure.satisfies_of_writesKeep G p hG _ _ r hr)
        ((hoareProc_of_phoareProc_eq_one (hp σ₁ σ₂)).satisfies hB.1 r hr)⟩)

/-- The mirror of `prhlStmt_seq_ecall_left_frame`. -/
theorem prhlStmt_seq_ecall_right_frame {β : Type} (G : VariableAssignment → β)
    (hG : StmtWithHoles.WritesKeep G p.body)
    {P : ProgramState → ProgramState → sig.ParamType → VariableAssignment → Prop}
    {Q : ProgramState → ProgramState → sig.ret → VariableAssignment → Prop}
    (hp : ∀ σ₁ σ₂, phoareProc (P σ₁ σ₂) p (fun r g => indicatorE (Q σ₁ σ₂ r g)) Eq
      (fun _ _ => 1))
    {x₂ : Setter sig.ret ProgramState} {e₂ : Getter sig.ParamType ProgramState}
    (hpre : prhlStmt A s₁ s₂ fun σ₁ σ₂ => P σ₁ σ₂ (e₂.get σ₂) σ₂.globals ∧
      ∀ r g, G g = G σ₂.globals → Q σ₁ σ₂ r g →
        B σ₁ (x₂.set r (ProgramState.globalL.set g σ₂))) :
    prhlStmt A s₁ (.seq s₂ (Stmt.call x₂ p e₂)) B :=
  prhlStmt_of_symm (prhlStmt_seq_ecall_left_frame G hG (P := fun σ₂ σ₁ => P σ₁ σ₂)
    (Q := fun σ₂ σ₁ => Q σ₁ σ₂) (fun σ₂ σ₁ => hp σ₁ σ₂) hpre.symm)

namespace ECEcallOneSided

open Lean Meta Elab Tactic PRHLWp

/-- `G := fun g => (x₁.get g, …, xₙ.get g)` for the global variables `xs`, with a proof that the
code of `p` keeps it (every write of the code, its callees' included, is to a local variable or
leaves these alone by `rfl`), if there is one. -/
def keeps? (p : Lean.Expr) (xs : Array Lean.Expr) : TacticM (Option (Lean.Expr × Lean.Expr)) := do
  let s ← saveState
  try
    let G ← withLocalDeclD `g (mkConst ``VariableAssignment) fun g => do
      let vals ← xs.mapM fun x => do mkAppM ``Getter.get #[← mkAppM ``Lens.toGetter #[x], g]
      let body ← vals.pop.foldrM (fun v acc => mkAppM ``Prod.mk #[v, acc]) vals.back!
      mkLambdaFVars #[g] body
    let goal ← mkAppM ``StmtWithHoles.WritesKeep #[G, ← mkAppM ``ProcedureWithHoles.body #[p]]
    let m ← mkFreshExprMVar goal
    let leaves ← writesKeepSplit m.mvarId!
    for l in leaves do
      let rest ← Tactic.run l (evalTactic (← `(tactic| exact fun _ _ => rfl)))
      unless rest.isEmpty do throwError "open"
    return some (G, ← instantiateMVars m)
  catch _ =>
    s.restore
    return none

/-- The step: the specification `h` at the relational terms `es`, on side `side` of the main
goal. -/
def step (side : Nat) (h : Term) (es : Array Term) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← prhlGoal g "equiv_ecall"
  let hE ← elabTerm h none
  -- `fun σ₁ σ₂ => h (e₁ σ₁ σ₂) … (eₙ σ₁ σ₂)`
  let hp ← withLocalDeclD `σ₁ (mkConst ``ProgramState) fun σ₁ =>
    withLocalDeclD `σ₂ (mkConst ``ProgramState) fun σ₂ => do
      let mut hσ := hE
      for e in es do
        let hTy ← whnf (← instantiateMVars (← inferType hσ))
        let .forallE _ α _ _ := hTy
          | throwErrorAt e "equiv_ecall: the specification has no variable for this argument"
        let f ← elabRelTerm ty e α
        hσ := mkApp hσ (mkApp2 f σ₁ σ₂).headBeta
      let spec ← whnfR (← instantiateMVars (← inferType hσ))
      unless spec.isAppOf ``phoareProc do
        throwError "equiv_ecall: not `phoare[ f : P ==> Q ] = 1` at the given arguments:\
          {indentExpr spec}"
      let callee := spec.getArg! 2
      if callee.containsFVar σ₁.fvarId! || callee.containsFVar σ₂.fvarId! then
        throwError "equiv_ecall: the callee depends on the state:{indentExpr callee}"
      return (← mkLambdaFVars #[σ₁, σ₂] (← mkExpectedTypeHint hσ spec), callee)
  let (hp, callee) := hp
  -- EC's frame: the global variables the postcondition reads that the callee does not write
  let (_, gls) ← ECSim.varsOf #[ty.getArg! 3]
  let kept ← gls.filterM fun x => return (← keeps? callee #[x]).isSome
  let frame? ← if kept.isEmpty then pure none else keeps? callee kept
  let g ← HoareSplit.hoareSplit 1 g (some side)
  setGoals [g]
  let gs ← g.withContext do
    let hps ← Term.exprToSyntax hp
    match frame? with
    | some (G, hG) =>
      let lem := mkIdent (if side == 1 then ``prhlStmt_seq_ecall_left_frame
        else ``prhlStmt_seq_ecall_right_frame)
      Tactic.run g (evalTactic (← `(tactic|
        refine $lem $(← Term.exprToSyntax G) $(← Term.exprToSyntax hG) $hps ?_)))
    | none =>
      let lem := mkIdent (if side == 1 then ``prhlStmt_seq_ecall_left
        else ``prhlStmt_seq_ecall_right)
      Tactic.run g (evalTactic (← `(tactic| refine $lem $hps ?_)))
  let gs ← gs.mapM fun g' => do
    try Judgment.simpArg g' 3 relSimpDecls [] catch _ => pure g'
  replaceMainGoal gs

end ECEcallOneSided

/-- **EC's `ecall{i} (h e₁ … eₙ)`** with a specification that holds with probability `1`: see
the module docstring. -/
syntax (name := equivEcallOneSided) "equiv_ecall" Judgment.judgmentSide
  " (" term:max (ppSpace colGt term:max)* ")" : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| equiv_ecall $s:judgmentSide ($h $es*)) => do
    let some side := Judgment.sideOf? (some s) | throwError "equiv_ecall: a side, 1 or 2"
    ECEcallOneSided.step side h es

-- EC's `call{i} h` with `h : phoare[ f : P ==> Q ] = 1` (no logical variable): the same rule.
-- (`equiv_call{i} H` with `H : islossless f` is the rule of `Logic/ECCallOneSided.lean`.)
open Lean Meta Elab Tactic in
elab_rules (kind := equivCallOneSided) : tactic
  | `(tactic| equiv_call $s:judgmentSide $h:term) => do
    let some side := Judgment.sideOf? (some s) | throwUnsupportedSyntax
    let isSpec ← withMainContext do
      let s ← saveState
      try
        let hE ← elabTerm h none
        let ty ← whnfR (← instantiateMVars (← inferType hE))
        s.restore
        pure (ty.isAppOf ``phoareProc)
      catch _ => s.restore; pure false
    unless isSpec do throwUnsupportedSyntax
    ECEcallOneSided.step side h #[]

end GaudisCrypt
