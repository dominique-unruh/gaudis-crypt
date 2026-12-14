import GaudisCrypt.Logic.ECCallEquiv

/-!
# EasyCrypt's two-sided `ecall`

    equiv_ecall (h §x{1} §y{2})        -- EC's `ecall (h x{1} y{2})`

On a relational judgment whose two sides end with calls, with `h : ∀ z₁ … zₙ, equiv[ f ~ g : P
==> Q ]` a specification of the two callees with logical variables.  `e₁ … eₙ` are the values of
the variables: relational terms over the two states just before the calls (`§cell{1}`), so they
keep their values even where the callees overwrite the globals they read.

It leaves the judgment about the code before the calls, whose postcondition is `P` at the calls'
arguments and the old postcondition after any results and globals that `Q` relates, with the
frames of `equiv_call`: what a callee does not touch keeps its value (`prhlStmt_seq_ecall`).

The one-sided `equiv_ecall{i} (h …)`, with `h` a specification that holds with probability `1`,
is `Logic/ECEcallOneSided.lean`.
-/

namespace GaudisCrypt

/-- **EC's `ecall (h …)`** on two calls: the callees' judgment chosen by the two states just
before the calls; `prhlStmt_seq_call_frame` with the judgment `h σ₁ σ₂` at the states `σ₁`,
`σ₂`. -/
theorem prhlStmt_seq_ecall {sig₁ sig₂ : ProcedureSignature}
    {M₁ : Module.Proc sig₁} {M₂ : Module.Proc sig₂}
    {P : ProgramState → ProgramState → sig₁.ParamType → VariableAssignment →
      sig₂.ParamType → VariableAssignment → Prop}
    {Q : ProgramState → ProgramState → sig₁.ret → VariableAssignment →
      sig₂.ret → VariableAssignment → Prop}
    (h : ∀ σ₁ σ₂, prhlProc (P σ₁ σ₂) M₁.procedure M₂.procedure (Q σ₁ σ₂))
    {Fr₁ Fr₂ : VariableAssignment → VariableAssignment → Prop}
    (hFr₁ : M₁.Frame Fr₁) (hFr₂ : M₂.Frame Fr₂)
    {x₁ : Setter sig₁.ret ProgramState} {e₁ : Getter sig₁.ParamType ProgramState}
    {x₂ : Setter sig₂.ret ProgramState} {e₂ : Getter sig₂.ParamType ProgramState}
    {A B : ProgramState → ProgramState → Prop} {s₁ s₂ : Stmt}
    (hpre : prhlStmt A s₁ s₂ fun σ₁ σ₂ =>
      P σ₁ σ₂ (e₁.get σ₁) σ₁.globals (e₂.get σ₂) σ₂.globals ∧
      ∀ r₁ g₁ r₂ g₂, Fr₁ σ₁.globals g₁ → Fr₂ σ₂.globals g₂ → Q σ₁ σ₂ r₁ g₁ r₂ g₂ →
        B (x₁.set r₁ (ProgramState.globalL.set g₁ σ₁))
          (x₂.set r₂ (ProgramState.globalL.set g₂ σ₂))) :
    prhlStmt A (.seq s₁ (Stmt.call x₁ M₁.procedure e₁))
      (.seq s₂ (Stmt.call x₂ M₂.procedure e₂)) B := by
  refine prhlStmt_seq (B := fun _ _ => _) ?_ hpre
  intro σ₁ σ₂ hst
  have hc : prhlStmt (fun a b => a = σ₁ ∧ b = σ₂)
      (Stmt.call x₁ M₁.procedure e₁) (Stmt.call x₂ M₂.procedure e₂) B := by
    refine prhlStmt_of_equiv_left (StmtWithHoles.Equiv.skip_seq _).symm ?_
    refine prhlStmt_of_equiv_right (StmtWithHoles.Equiv.skip_seq _).symm ?_
    refine prhlStmt_seq_call_frame (h σ₁ σ₂) hFr₁ hFr₂ (prhlStmt_skip ?_)
    rintro _ _ ⟨rfl, rfl⟩
    exact hst
  exact hc σ₁ σ₂ ⟨rfl, rfl⟩

open Lean Meta Elab Tactic PRHLWp ECCallEquiv in
/-- **EC's `ecall (h e₁ … eₙ)`** on a relational judgment whose two sides end with calls: `h` is
a relational specification of the two callees with logical variables, `e₁ … eₙ` their values,
relational terms over the two states before the calls (`§x{1}`, `§y{2}`); see the module
docstring.  Goal: the code before the calls. -/
syntax (name := equivEcall) "equiv_ecall" " (" term:max (ppSpace colGt term:max)+ ")" : tactic

open Lean Meta Elab Tactic PRHLWp ECCallEquiv in
elab_rules (kind := equivEcall) : tactic
  | `(tactic| equiv_ecall ($h $es*)) => withMainContext do
    let g ← HoareSplit.hoareSplit 1 (← getMainGoal)
    let ty ← prhlGoal g "equiv_ecall"
    let callee (side : String) (s : Lean.Expr) : TacticM Lean.Expr := do
      try lastCallee s
      catch _ => throwError "equiv_ecall: the {side} side does not end with a call of a module's \
        procedure"
    let M₁ ← callee "left" (ty.getArg! 1)
    let M₂ ← callee "right" (ty.getArg! 2)
    let spec ← elabTerm h none
    -- `fun σ₁ σ₂ => h (e₁ σ₁ σ₂) … (eₙ σ₁ σ₂)`
    let hp ← withLocalDeclD `σ₁ (mkConst ``ProgramState) fun σ₁ =>
      withLocalDeclD `σ₂ (mkConst ``ProgramState) fun σ₂ => do
        let mut proof := spec
        for e in es do
            -- (the judgment itself is not unfolded into its quantifiers)
          let tp ← whnfR (← instantiateMVars (← inferType proof))
          if tp.isAppOf ``prhlProc then
            throwErrorAt e "equiv_ecall: the specification has no logical variable for this \
              argument"
          let tp ← if tp.isForall then pure tp else whnf tp
          let .forallE _ α _ _ := tp
            | throwErrorAt e "equiv_ecall: the specification has no logical variable for this \
                argument"
          let f ← elabRelTerm ty e α
          proof := mkApp proof (mkApp2 f σ₁ σ₂).headBeta
        let tp ← whnfR (← instantiateMVars (← inferType proof))
        unless tp.isAppOfArity ``prhlProc 6 do
          throwError "equiv_ecall: not a relational judgment `equiv[ f ~ g : P ==> Q ]` at the \
            given arguments:{indentExpr tp}"
        -- the specification's procedures are the two callees
        for (side, M, p) in [("left", M₁, tp.getArg! 3), ("right", M₂, tp.getArg! 4)] do
          if p.containsFVar σ₁.fvarId! || p.containsFVar σ₂.fvarId! then
            throwError "equiv_ecall: the callee depends on the state:{indentExpr p}"
          unless ← isDefEq p (← mkAppM ``Module.Proc.procedure #[M]) do
            throwError "equiv_ecall: the specification is about{indentExpr p}\nand the {side} \
              side calls{indentExpr M}"
        mkLambdaFVars #[σ₁, σ₂] (← mkExpectedTypeHint proof tp)
    let post := ty.getArg! 3
    let (_, gls) ← ECSim.varsOf #[post]
    let rs ← ECConseqFrame.regionsOf #[post]
    let fr₁ ← Term.exprToSyntax (← frameFor M₁ gls rs)
    let fr₂ ← Term.exprToSyntax (← frameFor M₂ gls rs)
    replaceMainGoal [g]
    let [gp] ← withoutRecover <| g.withContext <| evalTacticAt (← `(tactic| refine
        prhlStmt_seq_ecall $(← Term.exprToSyntax hp) $fr₁ $fr₂ ?_)) g
      | throwError "equiv_ecall: the call rule left more than the code before the calls"
    replaceMainGoal [← Judgment.simpArg gp 3 relSimpDecls []]

end GaudisCrypt
