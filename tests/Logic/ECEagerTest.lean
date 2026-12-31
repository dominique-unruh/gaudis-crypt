import GaudisCrypt.Logic.ECConseq
import GaudisCrypt.Logic.ECEager
import GaudisCrypt.Logic.ECInline
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Syntax.Syntax

namespace GaudisCrypt.ECEagerTest

open GaudisCrypt

global_var counter : ℕ
global_var unrelated : ℕ

module Counter {
  proc tick () : Unit {
    counter <- $counter + 1;
    return ()
  };
  proc add (n : ℕ) : Bool {
    counter <- $counter + $n;
    return $n == 0
  };
  proc other (n : ℕ) : Bool {
    unrelated <- $n;
    return $n == 0
  };
}

private theorem tick_within :
    (procedureDenotation Counter.tick.procedure ()).inFootprint counter.footprint :=
  procedureDenotation_inFootprint_of_within _ (by within_lens) (by within_lens) _

-- The two procedures return a Boolean. The tactic infers its type and uses the supplied name.
example (n : ℕ) :
    ProgramDenotation.eagerR (procedureDenotation Counter.tick.procedure ())
      (procedureDenotation Counter.tick.procedure ()) Eq
      (procedureDenotation Counter.add.procedure n)
      (procedureDenotation Counter.add.procedure n) Eq := by
  eager_proc counter using tick_within as answer
  equiv_exists* §answer{1}
  intro b
  stmt_inline*
  equiv_auto
  intros
  omega

-- Even identical calls cannot use a region that omits their writes.
/-- unrelated.intoGlobal.set -/
#guard_msgs (substring := true) in
example (n : ℕ) :
    ProgramDenotation.eagerR (procedureDenotation Counter.tick.procedure ())
      (procedureDenotation Counter.tick.procedure ()) Eq
      (procedureDenotation Counter.other.procedure n)
      (procedureDenotation Counter.other.procedure n) Eq := by
  eager_proc counter using tick_within as answer
  stmt_inline*
  equiv_auto

end GaudisCrypt.ECEagerTest
