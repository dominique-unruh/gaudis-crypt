import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.PrSyntax
import GaudisCrypt.Logic.ECModuleAgreement
import GaudisCrypt.Logic.ECProcInv
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.PrTactics

/-! A small port with two clones and a restricted adversary.
Run from the repository root with
`lake env lean .agents/skills/ec-transfer/references/OracleAccess.lean`.
-/
namespace GaudisCrypt.TransferExample

-- Match the project option when checking this file directly with lean.
set_option backward.isDefEq.respectTransparency.types false
set_option ec.strict true

moduletype Oracle {
  proc init () → Unit;
  proc get (x : ℤ) → ℤ;
}

namespace Store

theory_params where
  start : ℤ
  nonneg : 0 ≤ start

module_var O.c : ℤ

module O : Oracle {
  proc init () : Unit { O.c <- start; return () };
  proc get (x : ℤ) : ℤ { return $x };
}

theorem start_ge_zero : 0 ≤ start := nonneg

end Store

clone Store as A with op start <- 1
  proof * by decide
clone Store as B with op start <- 2
  proof * by decide

-- A library callback extracts a single procedure from a record.
abbrev ADV := Oracle →ₘ procmod () → Bool

module Game using (O : Oracle, D : ADV) {
  proc main () : Bool {
    var b : Bool;
    b <- call D(O).run ();
    return $b
  };
}

section
declare module D <: ADV {-A.O.c, -B.O.c}

-- EC gives D's entry point the list {O.get}. Neither game calls init.
variable (onlyGet : Module.DependsOnlyOn D Oracle.get.utilities.accessorModule)

include onlyGet in
theorem switch_get :
    equiv[ Game(A.O, D).main ~ Game(B.O, D).main :
      ={glob D, A.O.c, B.O.c} ==> ={res, A.O.c, B.O.c} ] := by
  -- EC: proc; call (_ : ={A.O.c, B.O.c}).
  equiv_proc
  equiv_call (_ : §A.O.c{1} = §A.O.c{2} ∧ §B.O.c{1} = §B.O.c{2})
  · equiv_proc; equiv_auto
  equiv_auto

end

module Check using (O : Oracle) {
  proc run () : Bool {
    var x : ℤ;
    x <- call O.get ((0 : ℤ));
    return decide ($x = 0)
  };
}

theorem check_get :
    Module.DependsOnlyOn Check.run Oracle.get.utilities.accessorModule := by
  ec_depends [Check.run]

theorem same_result (m : VariableAssignment) :
    Pr[ Game(A.O, Check.run).main () @ &m : §res ] =
      Pr[ Game(B.O, Check.run).main () @ &m : §res ] := by
  byequiv (switch_get(Check.run) check_get)

end GaudisCrypt.TransferExample
