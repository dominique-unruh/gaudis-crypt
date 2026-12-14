import GaudisCrypt.Logic.LosslessBranches

/-! A lossless abstract oracle can be called in either level of a nested
conditional. Both calls should leave a losslessness obligation. -/

set_option ec.strict true
namespace GaudisCrypt.LosslessBranchesTest
open GaudisCrypt.EC

abbrev Oracle := procmod () → Bool

module Nested using (O : Oracle) {
  proc main (b : Bool) : Bool {
    var r : Bool;
    if ($b) {
      r <- call O ();
      if ($r) {
        r <- call O ();
      } else {
        r <- false;
      }
    } else {
      r <- true;
    }
    return $r
  };
}

example (O : Oracle) (h : O.procedure.IsLossless) :
    (Module.app Nested.main O).procedure.IsLossless := by
  islossless_branches
  · exact h
  · exact h

end GaudisCrypt.LosslessBranchesTest
