import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.FelTactic
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Syntax.Syntax

/-! Only the first procedure is charged. The second has a different signature. -/

namespace GaudisCrypt.FelTest

global_var count : ℤ

moduletype Oracle {
  proc tick () -> Unit;
  proc echo (b : Bool) -> Bool;
}

module O : Oracle {
  proc tick () : Unit {
    if (decide ($count < 1)) {
      count <- $count + 1;
    }
    return ()
  };
  proc echo (b : Bool) : Bool {
    return $b
  };
}

abbrev Adv := Oracle →ₘ procmod () → Bool

module Game using (A : Adv) {
  proc main () : Bool {
    var b : Bool;
    count <- 0;
    b <- call A(O).run ();
    return $b
  };
}

declare module A <: Adv {-count}

example : phoare[ Game(A).main : True ==> §count < 0 ] ≤ 0 := by
  phoare_proc
  fail_if_success fel §count (fun _ => 0) 1 (§count < 0) [§count < 1] (0 ≤ §count)
  fel §count (fun _ => 0) 1 (§count < 0) [§count < 1, False] (0 ≤ §count)
  case sum => simp
  case init => hoare_auto
  case echo.lt => simp
  case echo.step => phoare_proc; phoare_auto; ec_progress
  case tick.step => phoare_proc; phoare_auto; ec_progress; rw [indicatorE_of_not (by omega)]
  case tick.incr | echo.incr | tick.same | echo.same =>
    intro c; hoare_proc; hoare_auto; ec_progress
  case tick.keep | echo.keep => hoare_proc; hoare_auto; ec_progress

end GaudisCrypt.FelTest
