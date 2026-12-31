import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Logic.DeclareModule

/-! Section restrictions follow the declared module, even when other modules
use the same globals or the same clone name (issue #3). -/

namespace GaudisCrypt.ModuleSectionBindersTest
open GaudisCrypt

moduletype Adv {
  proc main () → Bool;
}

section
variable (X : Adv)
declare module HA <: Adv {-X}

set_option linter.gaudisCrypt.using false in
module ReadsX : Adv {
  proc main = X.main;
}

module ReadsHA : Adv {
  proc main = HA.main;
}
end

-- The excluded module alone does not require the adversary. The converse does.
noncomputable example : Adv → Adv := @ReadsX
noncomputable example : (X HA : Adv) → [Module.Declared HA (globalsOfModule X)] → Adv :=
  @ReadsHA

namespace WithCounter

theory_params where
  n : ℤ

module_var Counter.c : ℤ
module_var Other.d : ℤ

section
declare module HA <: Adv {-Counter.c}
variable (HB : Adv) [hB : Module.Declared HB {Lens.globalVarName Counter.c}]

module Wrapped using (B : Adv) : Adv {
  proc main () : Bool {
    var b : Bool;
    Counter.c <- 0;
    b <- call B.main ();
    return $b
  };
}

module Different using (B : Adv) : Adv {
  proc main () : Bool {
    var b : Bool;
    Other.d <- 0;
    b <- call B.main ();
    return $b
  };
}

module UsesHA : Adv {
  proc main = HA.main;
}

module UsesHB : Adv {
  proc main = HB.main;
}
end
end WithCounter

open WithCounter

-- Check the generated procedure as well as the module that contains it.
noncomputable example : String → Adv →ₘ Adv := @Wrapped
noncomputable example : String → Adv →ₘ procmod () → Bool := @Wrapped.main
noncomputable example : String → Adv →ₘ Adv := @Different

-- Each module carries just its own restriction, including the implicit clone name.
noncomputable example : (cn : String) → (A : Adv) →
    [Module.Declared A {Lens.globalVarName (@Counter.c cn)}] → Adv := @UsesHA
noncomputable example : (cn : String) → (A : Adv) →
    [Module.Declared A {Lens.globalVarName (@Counter.c cn)}] → Adv := @UsesHB

end GaudisCrypt.ModuleSectionBindersTest
