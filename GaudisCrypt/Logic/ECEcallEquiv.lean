import GaudisCrypt.Logic.ECCallEquiv

/-!
# Two-sided EasyCrypt `ecall`

    equiv_ecall (h §x{1} §y{2})

Apply a relational procedure specification `h` to the last calls on both sides.
The logical arguments of `h` are evaluated in the two states just before the calls.
Their values stay fixed even if the callees overwrite the globals they read.
The remaining goal relates the prefixes, with the same frame conditions as `equiv_call`.
-/

namespace GaudisCrypt

/-- Instantiate a relational specification at the two states immediately before the calls. -/
theorem prhlStmt_seq_ecall {sig₁ sig₂ : ProcedureSignature}
    {p₁ : Module.Proc sig₁} {p₂ : Module.Proc sig₂}
    {P : ProgramState → ProgramState → sig₁.ParamType → VariableAssignment →
      sig₂.ParamType → VariableAssignment → Prop}
    {Q : ProgramState → ProgramState → sig₁.ret → VariableAssignment →
      sig₂.ret → VariableAssignment → Prop}
    (h : ∀ s t, prhlProc (P s t) p₁.procedure p₂.procedure (Q s t))
    {Fr₁ Fr₂ : VariableAssignment → VariableAssignment → Prop}
    (hf₁ : p₁.Frame Fr₁) (hf₂ : p₂.Frame Fr₂)
    {x₁ : Setter sig₁.ret ProgramState} {e₁ : Getter sig₁.ParamType ProgramState}
    {x₂ : Setter sig₂.ret ProgramState} {e₂ : Getter sig₂.ParamType ProgramState}
    {A B : ProgramState → ProgramState → Prop} {s₁ s₂ : Stmt}
    (hp : prhlStmt A s₁ s₂ fun s t => P s t (e₁.get s) s.globals (e₂.get t) t.globals ∧
      ∀ r g u f, Fr₁ s.globals g → Fr₂ t.globals f → Q s t r g u f →
        B (x₁.set r (ProgramState.globalL.set g s)) (x₂.set u (ProgramState.globalL.set f t))) :
    prhlStmt A (.seq s₁ (Stmt.call x₁ p₁.procedure e₁))
      (.seq s₂ (Stmt.call x₂ p₂.procedure e₂)) B := by
  refine prhlStmt_seq (B := fun _ _ => _) ?_ hp
  intro s t hst
  have hc : prhlStmt (fun a b => a = s ∧ b = t)
      (Stmt.call x₁ p₁.procedure e₁) (Stmt.call x₂ p₂.procedure e₂) B := by
    refine prhlStmt_of_equiv_left (StmtWithHoles.Equiv.skip_seq _).symm ?_
    refine prhlStmt_of_equiv_right (StmtWithHoles.Equiv.skip_seq _).symm ?_
    refine prhlStmt_seq_call_frame (h s t) hf₁ hf₂ (prhlStmt_skip ?_)
    rintro _ _ ⟨rfl, rfl⟩
    exact hst
  exact hc s t ⟨rfl, rfl⟩

open Lean Meta Elab Tactic PRHLWp ECCallEquiv in
/-- Use a proved relational specification with logical arguments from either side. -/
elab "equiv_ecall" " (" h:term:max es:term:max+ ")" : tactic => withMainContext do
  let g ← HoareSplit.hoareSplit 1 (← getMainGoal)
  let ty ← prhlGoal g "equiv_ecall"
  let spec ← elabTerm h none
  let hp ← withLocalDeclD `s (mkConst ``ProgramState) fun s =>
    withLocalDeclD `t (mkConst ``ProgramState) fun t => do
      let mut proof := spec
      for e in es do
        let .forallE _ α _ _ ← whnf (← instantiateMVars (← inferType proof))
          | throwErrorAt e "equiv_ecall: too many arguments"
        let f ← elabRelTerm ty e α
        proof := mkApp proof (mkApp2 f s t).headBeta
      let tp ← whnfR (← instantiateMVars (← inferType proof))
      unless tp.isAppOf ``prhlProc do
        throwError "equiv_ecall: expected a relational procedure judgment{indentExpr tp}"
      mkLambdaFVars #[s, t] (← mkExpectedTypeHint proof tp)
  let M₁ ← lastCallee (ty.getArg! 1)
  let M₂ ← lastCallee (ty.getArg! 2)
  let post := ty.getArg! 3
  let (_, gls) ← ECSim.varsOf #[post]
  let rs ← ECConseqFrame.regionsOf #[post]
  let fr₁ ← Term.exprToSyntax (← frameFor M₁ gls rs)
  let fr₂ ← Term.exprToSyntax (← frameFor M₂ gls rs)
  replaceMainGoal [g]
  let [gp] ← withoutRecover <| g.withContext <| evalTacticAt (← `(tactic| refine
      prhlStmt_seq_ecall $(← Term.exprToSyntax hp) $fr₁ $fr₂ ?_)) g
    | throwError "equiv_ecall: expected a proved relational judgment"
  replaceMainGoal [← Judgment.simpArg gp 3 relSimpDecls []]

end GaudisCrypt
