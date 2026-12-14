import GaudisCrypt.Logic.ECEcallEquiv
import GaudisCrypt.Logic.ECEcallOneSided
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Syntax.Syntax

/-! Both logical arguments refer to the globals before the calls overwrite them. -/

set_option ec.strict true
namespace GaudisCrypt.ECEcallEquivTest

global_var cell : ℕ

module ReadClear {
  proc get () : ℕ {
    var x : ℕ;
    x <- $cell;
    cell <- 0;
    return $x
  };
}

module Game {
  proc main (n : ℕ) : ℕ {
    var r : ℕ;
    cell <- $n;
    r <- call ReadClear.get ();
    return $r
  };
}

private theorem read_clear (x y : ℕ) :
    equiv[ ReadClear.get ~ ReadClear.get :
      §cell{1} = x ∧ §cell{2} = y ==> §res{1} = x ∧ §res{2} = y ] := by
  equiv_proc; ec_auto; ec_progress

example : equiv[ Game.main ~ Game.main :
    §arg{1} < §arg{2} ==> §res{1} < §res{2} ] := by
  equiv_proc
  equiv_ecall (read_clear §cell{1} §cell{2})
  ec_auto; ec_progress

end GaudisCrypt.ECEcallEquivTest
