import GaudisCrypt.Logic.ECConseq
import GaudisCrypt.Logic.CallSpec

/-!
# EasyCrypt's `ecall` on a Hoare triple

    hoare_ecall (h e₁ … eₙ)

EC's `ecall (h e₁{hr} … eₙ{hr})` on `hoare[ c; x <@ p(args) : P ==> Q ]`: the last statement is a
call, and `h : ∀ z₁ … zₙ, hoare[ p : P' ==> Q' ]` is a specification of the callee with logical
variables (`hoare[ M.copy : a = a0 ==> res = a0 ]` for every `a0`).  The variables are given as
expressions over the state before the call, written as in a condition of the triple (`§a`, the
code's variables by name); `hoare_call h` has no place for them, a logical variable being the
same for every state.

It leaves the triple about `c` whose postcondition is `P'` at the arguments and `Q` after any
result and globals that `Q'` allows, both at `e₁ … eₙ` (the rule is `hoare_ecall_wp`).
-/

namespace GaudisCrypt

/-- The wp rule for a call whose specification is chosen by the state before it (EC's
`ecall`): `hoare_call_wp` with the triple `hp σ` at the state `σ`. -/
theorem hoare_ecall_wp {sig} (x : Setter sig.ret ProgramState) (p : Procedure sig)
    (args : Getter sig.ParamType ProgramState)
    {P : ProgramState → sig.ParamType → VariableAssignment → Prop}
    {Q : ProgramState → sig.ret → VariableAssignment → Prop}
    (hp : ∀ σ, hoareProc (P σ) p (Q σ)) (B : ProgramState → Prop) :
    hoareStmt
      (fun σ => P σ (args.get σ) σ.globals ∧
        ∀ r g, Q σ r g → B (x.set r (ProgramState.globalL.set g σ)))
      (Stmt.call x p args) B :=
  fun σ h => hoare_call_wp x p args (hp σ) B σ h

namespace ECEcall

open Lean Meta Elab Tactic

/-- A term of type `α` over the state, written as in a condition of the judgment `ty` (`§x`, the
code's variables by name): the function `ProgramState → α`. -/
def elabStateTerm (ty : Lean.Expr) (stmtIdx : Nat) (t : Term) (α : Lean.Expr) :
    TacticM Lean.Expr := do
  let vars := (← ProgramSyntax.frameVars #[ty.getArg! 0, ty.getArg! stmtIdx] #[]).filter
    (·.nameable)
  let mut stx ← `((GaudiExpr[ $t ] : Getter $(← Term.exprToSyntax α) ProgramState).get)
  for v in vars.reverse do
    let some slot := v.slots[0]? | continue
    stx ← `(letI $(mkIdent (.mkSimple v.name)) := $(← Term.exprToSyntax slot); $stx)
  let e ← Term.elabTermEnsuringType stx (← mkArrow (mkConst ``ProgramState) α)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- The rule `hoare_ecall_wp` for the specification `h` at the arguments `es` (terms over the
state of the judgment `ty`): a term of type `∀ B, hoareStmt … (Stmt.call ?x p ?args) B`. -/
def rule (ty : Lean.Expr) (h : Lean.Expr) (es : Array Term) : TacticM Lean.Expr :=
  withLocalDeclD `σ (mkConst ``ProgramState) fun σ => do
    let mut hσ := h
    for e in es do
      let hTy ← whnf (← inferType hσ)
      let .forallE _ α _ _ := hTy
        | throwErrorAt e "hoare_ecall: the specification has no variable for this argument"
      let f ← elabStateTerm ty 1 e α
      hσ := mkApp hσ (mkApp f σ).headBeta
    let spec ← whnfR (← instantiateMVars (← inferType hσ))
    unless spec.isAppOfArity ``hoareProc 4 do
      throwError "hoare_ecall: not a procedure triple at the given arguments:{indentExpr spec}"
    let #[sig, P, p, Q] := spec.getAppArgs | unreachable!
    if p.containsFVar σ.fvarId! then
      throwError "hoare_ecall: the callee depends on the state:{indentExpr p}"
    let hp ← mkLambdaFVars #[σ] (← mkExpectedTypeHint hσ spec)
    -- `hoare_ecall_wp sig ?x p ?args P Q hp`: the call's `x` and `args` are the goal's
    let c ← mkConstWithFreshMVarLevels ``hoare_ecall_wp
    let (ms, _, _) ← forallMetaTelescope (← inferType c)
    for (i, v) in [(0, sig), (2, p), (4, ← mkLambdaFVars #[σ] P), (5, ← mkLambdaFVars #[σ] Q),
        (6, hp)] do
      unless ← isDefEq ms[i]! v do
        throwError "hoare_ecall: the specification does not fit the rule:{indentExpr v}"
    instantiateMVars (mkAppN c ms[:7])

end ECEcall

open Lean Meta Elab Tactic in
/-- **EC's `ecall (h e₁{hr} … eₙ{hr})`** on a Hoare triple whose code ends with a call: `h` is a
specification of the callee with logical variables, `e₁ … eₙ` their values, expressions over the
state before the call (`§a`); see the module docstring. -/
syntax "hoare_ecall" " (" term:max (ppSpace colGt term:max)* ")" : tactic

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| hoare_ecall ($h $es*)) => withMainContext do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    unless ty.isAppOfArity ``hoareStmt 3 do
      throwError "hoare_ecall: expected a goal `hoareStmt A s B`, got{indentExpr ty}"
    let h ← elabTerm h none
    let r ← ECEcall.rule ty h es
    replaceMainGoal (← HoareWp.hoareCallStep r g)

end GaudisCrypt
