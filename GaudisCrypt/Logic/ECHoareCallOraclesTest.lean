import GaudisCrypt.Logic.ECHoareCallOracles
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Syntax.Syntax

/-! A pair of oracle interfaces with three procedures preserving the same invariant. -/

set_option ec.strict true
namespace GaudisCrypt.ECHoareCallOraclesTest

global_var count : ℕ

moduletype Counter {
  proc inc () -> ℕ;
  proc reset () -> ℕ;
}

moduletype Reader {
  proc read (b : Bool) -> Bool;
}

module C : Counter {
  proc inc () : ℕ {
    count <- $count + 1;
    return $count
  };
  proc reset () : ℕ {
    count <- 1;
    return $count
  };
}

module R : Reader {
  proc read (b : Bool) : Bool {
    return $b
  };
}

abbrev Adv := Counter ×ₘ Reader →ₘ procmod () → Bool

module Game using (A : Adv) {
  proc main () : Bool {
    var r : Bool;
    count <- 1;
    r <- call A(C, R).run ();
    return $r
  };
}

section
declare module A <: Adv {-count}

-- The right interface comes first, then the two procedures of the left interface.
/--
trace: case oracle
A : Adv
inst✝ : Module.Declared A count.footprint
⊢ hoareProc (fun x g ↦ 0 < count.get g) R.read.procedure fun x g' ↦ 0 < count.get g'
---
trace: case oracle
A : Adv
inst✝ : Module.Declared A count.footprint
⊢ hoareProc (fun x g ↦ 0 < count.get g) C.inc.procedure fun x g' ↦ 0 < count.get g'
---
trace: case oracle
A : Adv
inst✝ : Module.Declared A count.footprint
⊢ hoareProc (fun x g ↦ 0 < count.get g) C.reset.procedure fun x g' ↦ 0 < count.get g'
-/
#guard_msgs in
example : hoare[ Game(A).main : True ==> 0 < §count ] := by
  hoare_proc
  hoare_call_oracles (: 0 < §count)
  · trace_state
    hoare_proc; ec_auto
  · trace_state
    hoare_proc; ec_auto
  · trace_state
    hoare_proc; ec_auto
  · ec_auto

end
end GaudisCrypt.ECHoareCallOraclesTest
