import GaudisCrypt.Logic.ECModuleTactics
import GaudisCrypt.Logic.DependsOnlyOn

/-! Tactics for proving procedure restrictions and using agreement on a singleton region. -/

namespace GaudisCrypt

/-- Expand a module abbreviation and apply composed functors to their arguments. -/
macro "ec_unfold " ms:ident,+ : tactic =>
  `(tactic| (unfold $[$ms:ident]*; repeat' erw [Module.app_comp]))

/-- Read agreement on the region framed by a call as agreement on the globals
of the individual modules. -/
macro "ec_globs" : tactic =>
  `(tactic| simp only [varsFootprint_union_touched_getter_eq_iff,
    varsFootprint_globals_touched_getter_eq_iff])

open Lean Meta Elab Tactic in
/-- Check an oracle restriction on a concrete module by unfolding the listed modules
and their public procedures. The input equality is used only for the allowed field. -/
elab "ec_depends " "[" ms:ident,+ "]" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``GaudisCrypt.Module.DependsOnlyOn 5 do
    throwError "ec_depends: expected a DependsOnlyOn goal"
  let entry := t.getArg! 3
  let d ← Term.exprToSyntax entry
  let ext := t.appArg!
  let mut rules : Array Term := #[]
  for id in ms.getElems do
    let c ← realizeGlobalConstNoOverloadWithInfo id
    let lem := c ++ `apply_simp
    let some ci := (← getEnv).find? lem | throwErrorAt id "missing module application lemma"
    rules := rules.push (mkCIdent lem)
    for f in ci.type.getUsedConstants do
      if f.getPrefix == c && (← getEnv).contains (f ++ `apply_simp) then
        rules := rules.push (mkCIdent (f ++ `apply_simp))
  if entry.isAppOfArity ``GaudisCrypt.Module.comp 8 then
    let f := entry.getArg! 6
    if f.isAppOf ``ModuleTypeUtilities.accessorModule then
      rules := rules.push (← `(($(← Term.exprToSyntax f.appArg!)).apply_simp))
  if ext.isAppOf ``GaudisCrypt.Module.toUnit then
    evalTactic (← `(tactic| (
      intro X Y _
      change Module.app $d X = Module.app $d Y
      simp [Module.app_comp, $[$rules:term],*])))
  else
    unless ext.isAppOf ``ModuleTypeUtilities.accessorModule do
      throwError "ec_depends: expected a procedure projection or an empty oracle list"
    let e ← Term.exprToSyntax ext
    let u ← Term.exprToSyntax ext.appArg!
    evalTactic (← `(tactic| (
      intro X Y h
      change Module.app $e X = Module.app $e Y at h
      rw [($u).apply_simp, ($u).apply_simp] at h
      change Module.app $d X = Module.app $d Y
      simp [h, $[$rules:term],*])))

/-- Specialize an abstract agreement on a module's globals to its sole global.
The restriction solver checks both inclusions for the projected module type. -/
macro "ec_glob " m:term:max " = " x:ident " at " hs:ident,+ : tactic =>
  `(tactic| (
    have vars : globalsOfModule $m = {(Lens.globalVarName $x)} :=
      Finset.Subset.antisymm (by fp_disjoint) (by fp_disjoint)
    have agree : ∀ {g g' : VariableAssignment},
        (Module.glob $m).get g = (Module.glob $m).get g' ↔ ($x).get g = ($x).get g' := by
      intro g g'
      rw [Module.glob_get_eq_iff]
      simp only [vars, Finset.mem_singleton, forall_eq]
      rfl
    simp only [eval_getter_global, agree] at $[$hs:ident]*
    clear agree vars))

end GaudisCrypt
