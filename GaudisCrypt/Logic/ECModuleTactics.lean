import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.PrTactics

/-!
# Applying lemmas to concrete modules

These tactics use the same restriction solver and module projections as the call tactics.
-/

namespace GaudisCrypt

open Lean Elab Tactic in
/-- Build a region from globals, modules and other regions using the names accepted by
`declare module`. For example, `(by ec_region R, Counter.c)` extends `R` by one global. -/
elab "ec_region " xs:ident,+ : tactic => withMainContext do
  let region ← DeclareModule.restrictionTerm xs.getElems
  evalTactic (← `(tactic| exact $region))

/-- Supply the module in an existential module binder and discharge its restriction. -/
macro "ec_exists_module " m:term : tactic =>
  `(tactic| refine ⟨$m, by fp_disjoint, ?_⟩)

open Lean Meta Elab Tactic in
/-- Rewrite an equality of probabilities using equality of the two runs. If the lemma
uses the procedures directly, resolve record projections and retry the rewrite. -/
elab "pr_rewrite " h:term : tactic => withMainContext do
  let (rel, l, r) ← PrTactics.goalRel
  unless rel == ``Eq do throwError "pr_rewrite: expected an equality"
  unless (PrTactics.prParts? l).isSome && (PrTactics.prParts? r).isSome do
    throwError "pr_rewrite: expected probabilities on both sides"
  let rewriteRuns ← `(tactic| (unfold Procedure.Pr
                               rw [($h)] <;> first | ec_module | fp_disjoint))
  if (← observing? (withoutRecover (evalTactic rewriteRuns))).isSome then return
  let mut goal ← getMainGoal
  for side in [l, r], i in [1, 2] do
    let some p := PrTactics.prParts? side | throwError "pr_rewrite: expected a probability"
    unless p[1]!.isAppOfArity ``Module.Proc.procedure 2 do continue
    let mut m := p[1]!.appArg!
    let mut res : Simp.Result := { expr := m }
    while (← Flatten.isAccessor (m.getAppFn.constName?.getD .anonymous)) do
      let some step ← Flatten.moduleStep? m | break
      res ← res.mkEqTrans step
      m := step.expr
    if m == p[1]!.appArg! then continue
    let ty ← whnfR (← instantiateMVars (← goal.getType))
    unless ty.isAppOfArity ``Eq 3 do throwError "expected equality"
    let rp ← Flatten.liftResultAt p[1]! 1 res
    let pr ← Flatten.liftResultAt side.appArg! 1 rp
    let real ← Flatten.liftResultAt side 0 pr
    goal ← applySimpResultToTarget goal ty (← Flatten.liftResultAt ty i real)
  replaceMainGoal [goal]
  evalTactic rewriteRuns

end GaudisCrypt
