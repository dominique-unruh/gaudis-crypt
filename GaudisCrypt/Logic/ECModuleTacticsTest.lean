import GaudisCrypt.Logic.ECModuleAgreement
import GaudisCrypt.Logic.ECModuleBindersTest
import GaudisCrypt.Syntax.PrSyntax

/-! Tests for module instantiation and probability rewrites. -/
namespace GaudisCrypt.ECModuleTacticsTest

global_var counter : ℤ

moduletype Oracle {
  proc get () → ℤ;
}

-- The imported functor Twice reaches seen through Observe. Its definition
-- lives outside both Examples and Lib. Dropping it would give an empty restriction.
section
open GaudisCrypt.ECModuleBindersTest
run_meta do
  unless DeclareModule.globalVarsOf (← Lean.getEnv) #[``Twice] == #[``seen] do
    throwError "expected Twice to reach seen through Observe"

/-- error: restriction `-Twice` needs a module value, global variable or region. Name the slots or a region explicitly. -/
#guard_msgs in
declare module Bad <: Oracle {-Twice}

noncomputable abbrev seenRegion : Finset VariableName := by ec_region seen
declare module D <: Oracle {-seenRegion}

example : Module.Declared D {seen.var} := by assumption
end

module Empty : Oracle {
  proc get () : ℤ { return 0 };
}

module Count : Oracle {
  proc get () : ℤ { return $counter };
}

example (g g' : VariableAssignment)
    (h : (Module.glob Count).get g = (Module.glob Count).get g') :
    counter.get g = counter.get g' := by
  fail_if_success ec_glob Empty = counter at h
  ec_glob Count = counter at h
  exact h

example : ∃ (M <: Oracle {-counter}), M = Empty := by
  ec_exists_module Empty
  rfl

example (R : Finset VariableName) :
    (by ec_region R, counter : Finset VariableName) = R ∪ {counter.var} := by
  rfl

module Game using (O : Oracle) {
  proc left () : ℤ { return 0 };
  proc right = O.get;
}

example : Module.DependsOnlyOn Game.right Oracle.get.utilities.accessorModule := by
  ec_depends [Game.right]

module Wrapper using (O : Oracle) : Oracle {
  proc get = O.get;
}

noncomputable def Twice : Oracle →ₘ Oracle := Module.comp Wrapper Wrapper

example (O : Oracle) : Twice(O) = Wrapper(Wrapper(O)) := by
  ec_unfold Twice

-- Both the return value and the final memory may occur in the event.
example (O : Oracle) (m : VariableAssignment)
    (h : procedureDenotation Game.right(O).procedure () =
      procedureDenotation (Game.left).procedure ()) :
    Pr[ Game(O).left () @ &m : §res = §counter ] =
      Pr[ Game(O).right () @ &m : §res = §counter ] := by
  pr_rewrite h

-- The lemma may also refer to the projections themselves.
example (O : Oracle) (m : VariableAssignment)
    (h : procedureDenotation (Game(O).right).procedure () =
      procedureDenotation (Game(O).left).procedure ()) :
    Pr[ Game(O).left () @ &m : §res = §counter ] =
      Pr[ Game(O).right () @ &m : §res = §counter ] := by
  pr_rewrite h

end GaudisCrypt.ECModuleTacticsTest
