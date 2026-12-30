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
moduletype Observation {
  proc run () → Bool;
}
abbrev Observer := Coin ×ₘ Coin →ₘ Observation
global_var seen : Bool

set_option linter.gaudisCrypt.using false in
module Observe (A : Observer) using (C : Coin, D : Coin) : Observation {
  proc run () : Bool {
    var b : Bool;
    b <- call A(C, D).run ();
    seen <- $b;
    return $b
  };
}

set_option linter.gaudisCrypt.using false in
module Twice (A : Observer) using (C : Coin) : Observation {
  proc run () : Bool {
    var b : Bool;
    b <- call Observe(A, Wrap(C), C).run ();
    return $b
  };
}

example (A : Observer) :
    globalsOfModule (Twice A) ⊆ globalsOfModule A ∪ {seen.var} := by
  fp_disjoint

-- An implicit finite set is inferred from the result. It must not consume
-- the next module argument in the application.
example (C D : Coin) (S : Finset VariableName)
    (h : ∀ (X : Coin) {R : Finset VariableName} (Y : Coin),
      Disjoint (globalsOfModule X ∪ globalsOfModule Y) R) :
    Disjoint (globalsOfModule C ∪ globalsOfModule D) S :=
  h(C, D)

-- A caller can pass several exclusions as a single module of variable names.
example (C D O : Coin)
    [Module.Declared O (globalsOfModule (Module.varset (globalsOfModule C ∪ globalsOfModule D)))]
    (h : ∀ (F <: Coin {-D}), islossless F.flip) : islossless O.flip :=
  h(O)

-- Equality of global sets also applies to products.
example (C D : Coin) : globalsOfModule C ⊆ globalsOfModule (Module.pair C D) := by
  fp_disjoint

-- The whole product is also available as a single exclusion.
example (A C D : Coin) [Module.Declared A (globalsOfModule (Module.pair C D))] :
    Disjoint (globalsOfModule A) (globalsOfModule (Module.pair C D)) := by
  fp_disjoint

-- Application gives only an upper bound. An argument can be ignored.
example (F : Coin →ₘ Coin) (C : Coin) :
    globalsOfModule (Module.app F C) ⊆ globalsOfModule F ∪ globalsOfModule C := by
  fail_if_success
    have : globalsOfModule C ⊆ globalsOfModule (Module.app F C) := by fp_disjoint
  fp_disjoint

end GaudisCrypt.ECModuleBindersTest
