import GaudisCrypt.Logic.ECHoareCallOracles
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Syntax.Syntax

/-!
# Tests: `hoare_call (: inv)` on an abstract module with several oracle procedures

The goals' order is EasyCrypt's (checked against `call (: 0 < C.count)` on the same programs):
the last interface first, the procedures of an interface in the order of their declaration, then
the code before the call.
-/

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

moduletype Third {
  proc t1 () -> Bool;
  proc t2 () -> Bool;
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

module T3 : Third {
  proc t1 () : Bool {
    return true
  };
  proc t2 () : Bool {
    return false
  };
}

/-! ### Two interfaces, three procedures -/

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
inst✝ : Module.Declared A {count.var}
⊢ hoareProc (fun x g ↦ 0 < count.get g) R.read.procedure fun x g' ↦ 0 < count.get g'
---
trace: case oracle
A : Adv
inst✝ : Module.Declared A {count.var}
⊢ hoareProc (fun x g ↦ 0 < count.get g) C.inc.procedure fun x g' ↦ 0 < count.get g'
---
trace: case oracle
A : Adv
inst✝ : Module.Declared A {count.var}
⊢ hoareProc (fun x g ↦ 0 < count.get g) C.reset.procedure fun x g' ↦ 0 < count.get g'
-/
#guard_msgs in
example : hoare[ Game(A).main : True ==> 0 < §count ] := by
  hoare_proc
  hoare_call (: 0 < §count)
  · trace_state
    hoare_proc; hoare_auto
  · trace_state
    hoare_proc; hoare_auto
  · trace_state
    hoare_proc; hoare_auto
  · hoare_auto

end

/-! ### Three interfaces: `T3.t1`, `T3.t2`, `R.read`, `C.inc`, `C.reset`, as EasyCrypt -/

abbrev Adv3 := Counter ×ₘ Reader ×ₘ Third →ₘ procmod () → Bool

module Game3 using (A : Adv3) {
  proc main () : Bool {
    var r : Bool;
    count <- 1;
    r <- call A(C, R, T3).run ();
    return $r
  };
}

section
declare module A <: Adv3 {-count}

example : hoare[ Game3(A).main : True ==> 0 < §count ] := by
  hoare_proc
  hoare_call (: 0 < §count)
  · show hoareProc _ (Third.t1 T3).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Third.t2 T3).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Reader.read R).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Counter.inc C).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Counter.reset C).procedure _
    hoare_proc; hoare_auto
  · hoare_auto

end

/-! ### One interface declared by `moduletype`, no `T.ext` written by hand -/

abbrev Adv1 := Counter →ₘ procmod () → Bool

module Game1 using (A : Adv1) {
  proc main () : Bool {
    var r : Bool;
    count <- 1;
    r <- call A(C).run ();
    return $r
  };
}

section
declare module A <: Adv1 {-count}

example : hoare[ Game1(A).main : True ==> 0 < §count ] := by
  hoare_proc
  hoare_call (: 0 < §count)
  · show hoareProc _ (Counter.inc C).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Counter.reset C).procedure _
    hoare_proc; hoare_auto
  · hoare_auto

end

/-! ### An adversary with named procedures: `A(C, R).guess`

EC's `module type Adv (C : Counter) (R : Reader) = { proc guess … }`: the same goals, for a call
of the adversary's only procedure and of one of several. -/

moduletype Guesser {
  proc guess () -> Bool;
}

abbrev AdvG := Counter ×ₘ Reader →ₘ Guesser

module GameG using (A : AdvG) {
  proc main () : Bool {
    var r : Bool;
    count <- 1;
    r <- call A(C, R).guess ();
    return $r
  };
}

section
declare module A <: AdvG {-count}

example : hoare[ GameG(A).main : True ==> 0 < §count ] := by
  hoare_proc
  hoare_call (: 0 < §count)
  · show hoareProc _ (Reader.read R).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Counter.inc C).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Counter.reset C).procedure _
    hoare_proc; hoare_auto
  · hoare_auto

end

moduletype TwoProcs {
  proc choose () -> ℕ;
  proc guess (n : ℕ) -> Bool;
}

abbrev Adv2 := Counter →ₘ TwoProcs

module Game2 using (A : Adv2) {
  proc main () : Bool {
    var n : ℕ, r : Bool;
    count <- 1;
    n <- call A(C).choose ();
    r <- call A(C).guess ($n);
    return $r
  };
}

section
declare module A <: Adv2 {-count}

example : hoare[ Game2(A).main : True ==> 0 < §count ] := by
  hoare_proc
  hoare_call (: 0 < §count)
  · show hoareProc _ (Counter.inc C).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Counter.reset C).procedure _
    hoare_proc; hoare_auto
  hoare_call (: 0 < §count)
  · show hoareProc _ (Counter.inc C).procedure _
    hoare_proc; hoare_auto
  · show hoareProc _ (Counter.reset C).procedure _
    hoare_proc; hoare_auto
  · hoare_auto

end

/-! ### A concrete callee: a clear message -/

module GameC {
  proc main () : Bool {
    var r : Bool;
    count <- 1;
    r <- call R.read (true);
    return $r
  };
}

/--
error: hoare_call (: inv): the callee is not an abstract module applied to its oracles (`A(O)`, `A(O).f`):
  R.read
-/
#guard_msgs in
example : hoare[ GameC.main : True ==> 0 < §count ] := by
  hoare_proc
  hoare_call (: 0 < §count)

end GaudisCrypt.ECHoareCallOraclesTest
