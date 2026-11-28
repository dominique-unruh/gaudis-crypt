import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Syntax.ProgramSyntax

/-!
# Tests of cloneable theories (`Syntax/Theory.lean`)

* `T`: a theory with two types, operators, an axiom and two module variables; its definitions
  and lemmas use the operators bare.
* `C1`, `C2`: two clones of `T` at the same types: their variables are their own.
* `X`: another theory, whose variable is disjoint from `C1`'s (inside `X`, where `X`'s clone name
  is unknown).
* `B`: a theory that clones `T` inside, then `D`, a clone of `B`.
-/

namespace GaudisCrypt.TheoryTest

open GaudisCrypt

set_option linter.unusedSectionVars false

namespace T

variable {α β : Type} [Inhabited α] [Inhabited β]

theory_params where
  f : α → β
  f_inj : ∀ x y, f x = f y → x = y
  n : Nat

module_var M.x : α
module_var M.y : List β

def img (a : α) : β := f a
theorem img_inj (a b : α) (h : img a = img b) : a = b := f_inj a b h
def nn : Nat := n + 1
theorem nn_pos : 0 < nn := Nat.succ_pos _
theorem nn_eq : nn = n + 1 := rfl

-- a statement on the theory's variables and operators
noncomputable def push : Stmt := GaudiProg[
  M.y <- f $M.x :: $M.y;
]

-- inside the theory, at its unknown clone name
example : Lens.Disjoint M.x M.y := inferInstance
example : Lens.Disjoint M.y M.x := inferInstance
-- not found: the same variable at two parameter packages (they may have the same clone name)
example : True := by
  fail_if_success have : ∀ p q : @Params α β, Lens.Disjoint (@M.x α β _ p) (@M.x α β _ q) :=
    fun _ _ => inferInstance
  trivial
-- not found: a theory's variable and a plain `global_var` (which has no `SuffixKey`)
global_var g : Nat
example : True := by
  fail_if_success have : Lens.Disjoint M.x g := inferInstance
  trivial

end T

clone T as C1 with type α <- Nat, type β <- Nat, op f <- id, op n <- 3
  proof * by intro x y h; exact h
clone T as C2 with type α <- Nat, type β <- Nat, op f <- id, op n <- 4
  proof * by intro x y h; exact h

example : C1.nn = 4 := rfl
-- the aliases read at the clone
/-- info: GaudisCrypt.TheoryTest.C1.img_inj (a b : ℕ) (h : C1.img a = C1.img b) : a = b -/
#guard_msgs in
#check C1.img_inj
/-- info: GaudisCrypt.TheoryTest.C1.M.x : Lens ℕ VariableAssignment -/
#guard_msgs in
#check C1.M.x
/-- info: GaudisCrypt.TheoryTest.C1.push : Stmt -/
#guard_msgs in
#check C1.push
-- the clone's variables at their names
example : Lens.IsGlobalVar C1.M.x
    (VariableName.mk "GaudisCrypt.TheoryTest.C1/GaudisCrypt.TheoryTest.T.M.x" ℕ) := inferInstance
example : C2.nn = 5 := rfl
example (a b : Nat) (h : C1.img a = C1.img b) : a = b := C1.img_inj a b h
example : 0 < C1.nn := C1.nn_pos
-- two clones at the same types: their own variables
example : Lens.Disjoint C1.M.x C2.M.x := inferInstance
example : Lens.Disjoint C1.M.x C1.M.y := inferInstance
example : Lens.Disjoint C2.M.y C1.M.y := inferInstance

-- Dominique's case: a theory's variable vs another theory's clone, inside the theory
namespace X

variable {γ : Type} [Inhabited γ]

theory_params

module_var N.z : γ

example : Lens.Disjoint N.z C1.M.x := inferInstance
example : Lens.Disjoint C1.M.x N.z := inferInstance

end X

-- a clone inside a cloneable theory
namespace B

variable {δ : Type} [Inhabited δ]

theory_params where
  k : Nat

module_var V.w : δ

clone T as C with type α <- δ, type β <- δ, op f <- id, op n <- k
  proof * by intro x y h; exact h

noncomputable def kk : Nat := C.nn
theorem kk_eq : kk = k + 1 := C.nn_eq

example : Lens.Disjoint V.w C.M.x := inferInstance
example : Lens.Disjoint C.M.x V.w := inferInstance
example : Lens.Disjoint C.M.x C.M.y := inferInstance
-- vs a clone of `T` outside
example : Lens.Disjoint C.M.x C1.M.x := inferInstance
example : Lens.Disjoint C1.M.x C.M.x := inferInstance

end B

clone B as D with type δ <- Nat, op k <- 7

example : D.kk = 8 := rfl
example : D.C.nn = 8 := rfl
example : Lens.Disjoint D.C.M.x C1.M.x := inferInstance
example : Lens.Disjoint D.C.M.x D.V.w := inferInstance
example : Lens.Disjoint D.C.M.x D.C.M.y := inferInstance
-- (the default key tactic evaluates the 80-character name's key)
set_option maxRecDepth 4000 in
example : Lens.IsGlobalVar D.C.M.x (VariableName.mk
    "GaudisCrypt.TheoryTest.D/GaudisCrypt.TheoryTest.B.C/GaudisCrypt.TheoryTest.T.M.x" ℕ) :=
  inferInstance

end GaudisCrypt.TheoryTest
