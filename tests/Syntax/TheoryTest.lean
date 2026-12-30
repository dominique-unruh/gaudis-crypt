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
* `R`: a declaration's section variables are those in scope where it was declared, without its
  own parameters.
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
-- not found: the same variable at two clone names (they may be the same)
noncomputable example (c : String) : Lens α VariableAssignment := @M.x α _ c
example : True := by
  fail_if_success have : ∀ c d : String, Lens.Disjoint (@M.x α _ c) (@M.x α _ d) :=
    fun _ _ => inferInstance
  trivial
-- a theory's variable and a plain `global_var`
global_var g : Nat
example : Lens.Disjoint M.x g := inferInstance
example : Lens.Disjoint g M.x := inferInstance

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
    (VariableName.mk "GaudisCrypt.TheoryTest.T.M.x/GaudisCrypt.TheoryTest.C1" ℕ) := inferInstance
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

-- the alias of an alias is the theory's declaration at once: `D.C.nn` is `T.nn …`, not
-- `B.C.nn …` (the tactics follow an alias one step)
open Lean in
run_meta do
  let some v := ((← getEnv).find? ``D.C.nn).bind (·.value?) | throwError "no value"
  let rec body : Lean.Expr → Lean.Expr
    | .lam _ _ b _ => body b
    | e => e
  unless (body v).getAppFn.isConstOf ``T.nn do throwError "not the theory's: {v}"
example : Lens.Disjoint D.C.M.x C1.M.x := inferInstance
example : Lens.Disjoint D.C.M.x D.V.w := inferInstance
example : Lens.Disjoint D.C.M.x D.C.M.y := inferInstance
-- (the default key tactic evaluates the 80-character name's key)
set_option maxRecDepth 4000 in
example : Lens.IsGlobalVar D.C.M.x (VariableName.mk
    "GaudisCrypt.TheoryTest.T.M.x/GaudisCrypt.TheoryTest.B.C/GaudisCrypt.TheoryTest.D" ℕ) :=
  inferInstance

-- Count characters, including multibyte ones, in both the symbolic prefix and the
-- closed path. The instance must still name exactly the slot that the clone declares.
namespace Uδ
theory_params
module_var M.ξ : Bool
end Uδ

namespace Wδ
theory_params
clone Uδ as I₁
clone Uδ as I₂
example : Lens.Disjoint I₁.M.ξ I₂.M.ξ := inferInstance
end Wδ

clone Wδ as O₁
clone Wδ as O₂
example : Lens.IsGlobalVar O₁.I₁.M.ξ
    (@VariableName.mk
      "GaudisCrypt.TheoryTest.Uδ.M.ξ/GaudisCrypt.TheoryTest.Wδ.I₁/GaudisCrypt.TheoryTest.O₁"
      Bool _ _ O₁.I₁.M.ξ.key_eq) := inferInstance
example : Lens.Disjoint O₁.I₁.M.ξ O₂.I₁.M.ξ := inferInstance
example : True := by
  fail_if_success have : Lens.Disjoint O₁.I₁.M.ξ O₁.I₁.M.ξ := inferInstance
  trivial

/-! ## A declaration's section variables are recorded where it is declared -/

namespace R

variable {α : Type} [Inhabited α]

theory_params where
  f : α → α

-- `a` is a parameter of `app`; no section variable `a` yet
def app (a : α) : α := f a

variable (a : α)

-- a section variable `a` introduced later is not `app`'s: `app a` is `app` at the argument `a`
example : app a = f a := rfl
example (b : α) : app b = f b := rfl

-- a declaration that uses the section's `a` takes it, implicitly
def useA : α := f a
example : useA = f a := rfl

-- a parameter of its own that shadows the section's `a` is not the section's
set_option linter.unusedVariables false in
def shadow (a : α) : α := f (f a)
example (b : α) : shadow b = f (f b) := rfl
example : shadow a = f (f a) := rfl

end R

/-! ## A clone's package that takes hypotheses

`simp` asks for the congruence lemma `CH.params.congr_simp` wherever the package is an argument
it may rewrite.  Lean makes it on demand, for declarations registered for that
(`enableRealizationsForConst`); for others the request fails, and each failure waits for every
proof still being elaborated, so that the proofs of a file run one after the other. -/

section

variable (m : Nat) (hm : 0 < m)

clone T as CH with type α <- Nat, type β <- Nat, op f <- (fun x => m * x), op n <- m
  proof * by intro x y h; exact Nat.eq_of_mul_eq_mul_left hm h

example : True := by have := @CH.params.congr_simp; trivial

-- an operator whose value is a function (EC's `op f x <- m * x`): `simp` finds it at its use
set_option linter.flexible false in
example (P : Nat → Prop) (h : P (m * 3)) : P (CH.f m hm 3) := by
  simp; exact h

end

/-! ## `x <- v`: any section variable; what is not given stays open -/

-- the package written out (`type`, `op`, `proof *` are this, with the package built from the
-- operators)
clone T as E1 with α <- Nat, β <- Nat, params <- { f := id, f_inj := fun _ _ h => h, n := 5 }

example : E1.nn = 6 := rfl
example : Lens.Disjoint E1.M.x C1.M.x := inferInstance

-- a type left open, also before one that is given: a binder of the aliases that use it, with
-- the instance on it
clone T as E2 with β <- Nat

/-- info: @E2.M.x : {α : Type} → [Inhabited α] → Lens α VariableAssignment -/
#guard_msgs in
#check @E2.M.x
/-- info: GaudisCrypt.TheoryTest.E2.M.y : Lens (List ℕ) VariableAssignment -/
#guard_msgs in
#check E2.M.y
/-- info: @E2.nn : {α : Type} → T.Params → ℕ -/
#guard_msgs in
#check @E2.nn

-- a type left open, the package from the operators: it takes the type
clone R as E3 with op f <- id

example : E3.app (3 : Nat) = 3 := rfl
-- (`R.useA` takes the section's `a`, declared after `theory_params`: open too)
example : E3.useA (3 : Nat) = 3 := rfl

-- such a variable given
clone R as E5 with α <- Nat, a <- 7, op f <- id

example : E5.useA = 7 := rfl

-- a variable no declaration takes; the clone's name is not a variable to give
/-- error: clone: no declaration of GaudisCrypt.TheoryTest.T takes a section variable γ -/
#guard_msgs in
clone T as E4 with α <- Nat, β <- Nat, γ <- Nat

/-! ## Unfolding a cloned definition (Dominique's example)

EC: `clone X as Z. lemma test : Z.y = 5. rewrite /Z.y /Z.x.`: each step in the clone's names. -/

namespace U

theory_params where
  a : Nat

def x : Nat := a + 5
def y : Nat := x

end U

clone U as Z with op a <- 0

example (h : Z.x = 7) : Z.y = 7 := by
  rw [Z.y]
  guard_target =ₛ Z.x = 7
  exact h

-- an operator: the value the clone gave it
example (h : (0 : Nat) + 5 = 7) : Z.x = 7 := by
  rw [Z.x]
  guard_target =ₛ Z.a + 5 = 7
  rw [Z.a]
  guard_target =ₛ 0 + 5 = 7
  exact h

example (h : Z.x = 7) : Z.y = 7 := by
  unfold Z.y
  guard_target =ₛ Z.x = 7
  exact h

-- an operator under `simp`: the value the clone gave it (EC's `op f <- v` is a substitution), in
-- the clone's spelling and in the theory's; another clone of the theory is not touched
set_option linter.flexible false in
example (P : Nat → Prop) (a : Nat) (h : P a) : P (C1.f a) := by simp; exact h
set_option linter.flexible false in
example (P : Nat → Prop) (a : Nat) (h : P a) : P (T.f C1.params a) := by simp; exact h
example (P : (Nat → Nat) → Prop) (h : P id) : P id := by
  fail_if_success simp
  exact h

-- `simp only` with the clone's names unfolds to the theory's; with the theory's names it works
example (h : Z.a + 5 = 7) : Z.y = 7 := by
  simp only [U.y, U.x]
  exact h

-- a clone inside a theory, the theory cloned: the equations are in the outer clone's names
namespace V

theory_params where
  b : Nat

clone U as W with op a <- b

noncomputable def z : Nat := W.y + 1

end V

clone V as Z2 with op b <- 2

example (h : Z2.b + 5 + 1 = 9) : Z2.z = 9 := by
  rw [Z2.z, Z2.W.y, Z2.W.x, Z2.W.a]
  guard_target =ₛ Z2.b + 5 + 1 = 9
  exact h

/-! ## A host's instance that is only about another instance

SHA-3's hosts: `[SLCommon.Params] [BlockSponge.Params]`, the second a class over the first.  An
alias takes the instance its value mentions, not the one that is about it. -/

namespace HostTest

class Base where
  b : Nat

class Over [Base] where
  o : Nat

variable [Base] [Over]

clone X as HX with γ <- Fin (Base.b + 1)

/-- info: @HX.N.z : [inst : Base] → Lens (Fin (Base.b + 1)) VariableAssignment -/
#guard_msgs in
#check @HX.N.z
-- the theory's variable at the clone's name reads back as the alias
/-- info: HX.N.z : Lens (Fin (Base.b + 1)) VariableAssignment -/
#guard_msgs in
#check (X.N.z (γ := Fin (Base.b + 1)) "GaudisCrypt.TheoryTest.HostTest.HX")

end HostTest

/-! ## `clone include` and `rename`

EC's `clone include T with … rename "A" as "B"`: the clone's declarations in the current
namespace itself, the theory's `A` (and what belongs to it) under the name `B`. -/

namespace Inc

clone include T with type α <- Nat, type β <- Nat, op f <- id, op n <- 2
  rename "nn" as "count" [module] "M" as "Mem"
  proof * by intro x y h; exact h

-- included: `img`, not `C.img`; renamed: `T.nn` is `count`, `T.M.x` is `Mem.x`
example : img 5 = 5 := rfl
example : count = 3 := rfl
example : 0 < count := nn_pos
-- its variables are its own
example : Lens.Disjoint Mem.x C1.M.x := inferInstance
example : Lens.Disjoint Mem.x Mem.y := inferInstance
-- unfolding goes to the renamed and included names
example (h : n + 1 = 7) : count = 7 := by
  rw [count]
  guard_target =ₛ n + 1 = 7
  exact h

end Inc

-- from outside: under the namespace
example : Inc.count = 3 := rfl
/-- info: GaudisCrypt.TheoryTest.Inc.Mem.x : Lens ℕ VariableAssignment -/
#guard_msgs in
#check Inc.Mem.x
-- the theory's variable at the clone's name reads back as the alias
/-- info: Inc.Mem.x : Lens ℕ VariableAssignment -/
#guard_msgs in
#check (T.M.x (α := Nat) "GaudisCrypt.TheoryTest.Inc:GaudisCrypt.TheoryTest.T")

/-! ### A distribution among the operators

`op d <- μ`: the clone's `d` reads as `μ` to `simp`, and to the `auto` tactics by the simp set
`clone_distr`, which holds the distributions only (`k`, a number, is not in it). -/

namespace DT

theory_params where
  d : SubProbability Nat
  k : Nat

end DT

section
variable (μ : SubProbability Nat)

clone DT as DC with op d <- μ, op k <- 3

example (P : SubProbability Nat → Prop) (h : P μ) : P (DC.d μ) := by
  simp only [clone_distr]
  guard_target =ₛ P μ
  exact h
example (P : Nat → Prop) (h : P 3) : P (DC.k μ) := by
  fail_if_success simp only [clone_distr]
  simp only [DC.k.op_eq]
  guard_target =ₛ P 3
  exact h
end

/-! ### `clone export T as C`

The clone's names are names of the enclosing namespace too: who opens `Exp` sees the clone's
`nn`, `M.x`, as with EC's `export`. -/

namespace Exp

clone export T as K with type α <- Nat, type β <- Nat, op f <- id, op n <- 6
  proof * by intro x y h; exact h

example : K.nn = 7 := rfl
example : nn = 7 := rfl

end Exp

-- from outside: under the clone's name, and under the namespace's
example : Exp.K.nn = 7 := rfl
example : Exp.nn = 7 := rfl
example : Lens.Disjoint Exp.M.x C1.M.x := inferInstance

section
open Exp
example : nn = 7 := rfl
end

/-! ### A theory inside a theory; a clone of a clone

EC's `PRP.eca`: a theory with a type, and inside it the abstract theories `StrongPRP` and `RP`
(with an operator of its own).  `clone export PRP as PRPt with type D <- …`, then
`clone export StrongPRP as PRPSec` and `clone export RP as Perm with op dD <- … rename …`: clones
of theories inside the clone `PRPt`.  Such a clone is the theory it stands for, at what the
first clone gave and what the second gives.  Its variables are its own. -/

namespace Nest

namespace P
variable {D : Type} [Inhabited D]
theory_params

namespace S
theory_params
def two (x : D) : D × D := (x, x)
end S

namespace Rp
theory_params where
  dD : D
  n : Nat
module_var RP.m : D
def nn : Nat := n + 1
theorem nn_pos : 0 < nn := Nat.succ_pos _
noncomputable def push : Stmt := GaudiProg[
  RP.m <- dD;
]
end Rp
end P

-- the inner theory's declarations take its package, the outer theory's clone name
/-- info: @P.Rp.push : {D : Type} → [Inhabited D] → String → P.Rp.Params → Stmt -/
#guard_msgs in
#check @P.Rp.push

clone export P as Pt with type D <- Nat
-- the inner theory's operators stay open in the clone of the outer one
/-- info: Rp.nn : P.Rp.Params → ℕ -/
#guard_msgs in
#check @Pt.Rp.nn
example : Lens.IsGlobalVar Pt.Rp.RP.m
    (VariableName.mk "GaudisCrypt.TheoryTest.Nest.P.Rp.RP.m/GaudisCrypt.TheoryTest.Nest.Pt" ℕ) :=
  inferInstance

clone export S as PSec
example : PSec.two 3 = (3, 3) := rfl
example : two 3 = (3, 3) := rfl

clone export Rp as Perm with op dD <- 5, op n <- 2 rename [module] "RP" as "Perm"
example : Perm.nn = 3 := rfl
example : 0 < Perm.nn := Perm.nn_pos
-- the alias is the theory's declaration, one step
open Lean in
run_meta do
  let some v := ((← getEnv).find? ``Perm.nn).bind (·.value?) | throwError "no value"
  unless v.getAppFn.isConstOf ``P.Rp.nn do throwError "not the theory's: {v}"
-- its variable under the renamed module, and exported
example : Lens.IsGlobalVar Perm.Perm.m
    (VariableName.mk "GaudisCrypt.TheoryTest.Nest.P.Rp.RP.m/GaudisCrypt.TheoryTest.Nest.Perm" ℕ) :=
  inferInstance
example : Perm.m = Perm.Perm.m := rfl
example : Lens.Disjoint Perm.m Pt.Rp.RP.m := inferInstance

-- a clone of a clone (EC's `clone F as F2`): the same values, its own variables
clone Perm as Perm2
example : Perm2.nn = 3 := rfl
example : Lens.Disjoint Perm.m Perm2.RP.m := inferInstance
/-- error: clone: Perm has its operators already -/
#guard_msgs in
clone Perm as Perm3 with op n <- 4

-- inside a theory (EC's `Strong_RP_RF`), and that theory cloned
namespace SR
variable {E : Type} [Inhabited E]
theory_params where
  uD : E
  q : Nat
module_var ARP.coll : Bool

clone import P as Pt with type D <- E
clone import S as PSec
clone import Rp as Pi with op dD <- uD, op n <- q rename "RP" as "PRPi"

noncomputable def both : Stmt := GaudiProg[
  PRPi.m <- uD;
  ARP.coll <- true;
]
noncomputable def qq : Nat := Pi.nn
theorem qq_eq : qq = q + 1 := rfl
example : Lens.Disjoint PRPi.m ARP.coll := inferInstance
example (x : E) : PSec.two x = (x, x) := rfl
end SR

/-- info: @SR.Pi.PRPi.m : {E : Type} → [Inhabited E] → String → Lens E VariableAssignment -/
#guard_msgs in
#check @SR.Pi.PRPi.m
clone import SR as Sw with type E <- Nat, op uD <- 7, op q <- 9
example : Sw.qq = 10 := rfl
example : Sw.Pi.nn = 10 := rfl
example : Lens.Disjoint Sw.Pi.PRPi.m Perm.m := inferInstance
example : Lens.Disjoint Sw.Pi.PRPi.m Sw.ARP.coll := inferInstance

-- in a section with a host's instance (SHA-3's `Common`): the second clone finds it again
class Host where
  r : Nat
section
variable [Host]
def blk : Type := Fin (Host.r + 1)
instance : Inhabited blk := ⟨⟨0, Nat.succ_pos _⟩⟩
clone export P as Ht with type D <- blk
clone export Rp as HPerm with op dD <- (default : blk), op n <- Host.r
  rename [module type] "PRP" as "PRIMITIVE" [module] "RP" as "HP"
example : HPerm.nn = Host.r + 1 := rfl
end
-- (printed under its exported name)
/-- info: @HP.m : [inst : Host] → Lens blk VariableAssignment -/
#guard_msgs in
#check @HPerm.HP.m

end Nest

end GaudisCrypt.TheoryTest
