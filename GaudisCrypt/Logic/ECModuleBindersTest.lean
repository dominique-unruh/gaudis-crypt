import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Syntax.ModuleSubtype

/-! Tests of a lemma applied to modules, `L(M₁, …)` (`Logic/ECModuleBinders.lean`). -/

namespace GaudisCrypt.ECModuleBindersTest

open GaudisCrypt

moduletype Coin {
  proc flip () -> Bool;
  proc neg (n : Int) -> Int;
}

moduletype Flip {
  proc flip () -> Bool;
}

module_subtype Coin <: Flip

module Wrap using (C : Coin) : Coin {
  proc flip () : Bool {
    var b : Bool;
    b <- call C.flip ();
    return $b
  };
  proc neg (n : Int) : Int {
    return - $n
  };
}

module UseFlip using (F : Flip) {
  proc main () : Bool {
    var b : Bool;
    b <- call F.flip ();
    return $b
  };
}

-- EC's `h (Wrap(C)) _`: the module application `Wrap(C)`, a `Coin`, for the lemma's `F <: Flip`
-- (EC's subtyping), and the statement is about `UseFlip(Wrap(C))` as that path is written
example (C : Coin) (h : ∀ (F <: Flip), islossless F.flip → islossless UseFlip(F).main)
    (hw : ∀ F : Flip, islossless F.flip) : islossless UseFlip(Wrap(C)).main :=
  h(Wrap(C)) (hw _)

-- A distinguisher wrapped twice. Reducing the outer call can leave a
-- substitution under a binder, but both wrappers have typed source expressions.
abbrev Observer := Coin ×ₘ Coin →ₘ procmod () → Bool
global_var seen : Bool

set_option linter.gaudisCrypt.using false in
module Observe (A : Observer) using (C : Coin, D : Coin) : (procmod () → Bool) {
  proc run () : Bool {
    var b : Bool;
    b <- call (Module.app A (Module.pair C D)) ();
    seen <- $b;
    return $b
  };
}

set_option linter.gaudisCrypt.using false in
module Twice (A : Observer) using (C : Coin) : (procmod () → Bool) {
  proc run () : Bool {
    var b : Bool;
    b <- call (Module.app (Observe A) (Module.pair (Module.app Wrap C) C)) ();
    return $b
  };
}

example (A : Observer) {R : Finset VariableName} [Module.ECGlob A R] :
    Module.ECGlob (Twice A) (R ∪ {seen.var}) := by
  fp_disjoint

end GaudisCrypt.ECModuleBindersTest
