import GaudisCrypt.Logic.ECSimAbstract
import GaudisCrypt.Logic.ECProcInvTest

/-!
# Tests of `sim` through a call of a declared module (`Logic/ECSimAbstract.lean`)

The modules of `Logic/ECProcInvTest.lean`: the oracle `Inc` counting in `pCount`, a declared
adversary `A` with oracle access.
-/

namespace GaudisCrypt.ECSimAbstractTest

open GaudisCrypt GaudisCrypt.ECProcInvTest

module Game using (A : ADV) {
  proc main () : ℤ {
    var r : ℤ;
    pCount <- 0;
    r <- call A(Inc).run ();
    return $r
  };
}

section

declare module A <: ADV {-pCount, -pOther}

-- EC's `proc; sim`: the call of `A(Inc)` with the equality set `={pCount}` as the invariant of
-- its oracle, whose judgment `sim` closes (`proc; sim`)
example : equiv[ Game(A).main ~ Game(A).main : ={glob_old A} ==> ={res, pCount} ] := by
  equiv_proc
  sim

end

end GaudisCrypt.ECSimAbstractTest
