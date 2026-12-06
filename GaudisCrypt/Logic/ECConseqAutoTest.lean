import GaudisCrypt.Logic.ECConseqAuto
import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Logic.ECSp
import GaudisCrypt.Syntax.Syntax

/-! Tests of EC's `conseq=> />` (`Logic/ECConseqAuto.lean`).  The postconditions of the first two
are EC's own on the same judgments (`conseq=> />` after `proc`, EasyCrypt r2026.09). -/

namespace GaudisCrypt.ECConseqAutoTest

open GaudisCrypt

-- the code writes `y` and `w`: `={x}` and `p z{1}` hold from the start, `x{1}` is replaced by
-- `x{2}`, a premise that holds is dropped, and so is an implication whose conclusion holds
/--
trace: p : ℕ → Prop
f : ℕ → ℕ → ℕ
⊢ equiv[ ={x, y} ∧ p §z{1} ==>
    f §x{2} §y{1} = f §x{2} §y{2} ∧ ={y} ∧ f §x{2} §y{1} = f §x{2} §y{2} ∧ ={w} ] {
      var x : ℕ, y : ℕ, z : ℕ, w : ℕ;
      y <- f §y §x;
      w <- §y;
} ~ {
      var x : ℕ, y : ℕ, w : ℕ;
      y <- f §y §x;
      w <- §y;
}
-/
#guard_msgs (whitespace := lax) in
example (p : ℕ → Prop) (f : ℕ → ℕ → ℕ) :
    equiv[ ={x, y} ∧ p §z{1} ==>
      ={x} ∧ f §x{1} §y{1} = f §x{2} §y{2} ∧ (p §z{1} → §y{1} = §y{2}) ∧
      (∀ k, k = §x{1} → f k §y{1} = f §x{2} §y{2}) ∧ p §z{1} ∧ ={w} ∧
      (p §w{1} → ={x}) ] {
      var x : ℕ, y : ℕ, z : ℕ, w : ℕ;
      y <- f §y §x;
      w <- §y;
    } ~ {
      var x : ℕ, y : ℕ, w : ℕ;
      y <- f §y §x;
      w <- §y;
    } := by
  equiv_conseq />
  trace_state
  sim

-- nothing is left of the postcondition
/--
trace: p : ℕ → Prop
⊢ equiv[ ={x, y} ∧ p §z{1} ==> True ] {
      var x : ℕ, y : ℕ, z : ℕ;
      y <- §y + §x;
} ~ {
      var x : ℕ, y : ℕ;
      y <- §y + §x;
}
-/
#guard_msgs in
example (p : ℕ → Prop) :
    equiv[ ={x, y} ∧ p §z{1} ==> ={x} ∧ p §z{1} ] {
      var x : ℕ, y : ℕ, z : ℕ;
      y <- §y + §x;
    } ~ {
      var x : ℕ, y : ℕ;
      y <- §y + §x;
    } := by
  equiv_conseq />
  trace_state
  sim

-- a precondition under an existential (what `sp` leaves): its facts are used all the same; the
-- one about the witness is not
/--
trace: ⊢ equiv[ (∃ v, (={x} ∧ v = 0) ∧ §y{1} = v + 1) ∧ §y{2} = 1 ==> ={z} ] {
      var x : ℕ, y : ℕ, z : ℕ;
      z <- §x + §y;
} ~ {
      var x : ℕ, y : ℕ, z : ℕ;
      z <- §x + §y;
}
-/
#guard_msgs in
example : equiv[ (∃ v, (={x} ∧ v = 0) ∧ §y{1} = v + 1) ∧ §y{2} = 1 ==> ={x, z} ] {
      var x : ℕ, y : ℕ, z : ℕ;
      z <- §x + §y;
    } ~ {
      var x : ℕ, y : ℕ, z : ℕ;
      z <- §x + §y;
    } := by
  equiv_conseq />
  trace_state
  stmt_wp; equiv_skip
  rintro x₁ y₁ x₂ y₂ ⟨⟨v, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rfl

-- on a Hoare triple: `x` is `z` from the start
/--
trace: p : ℕ → Prop
⊢ hoare[ p §z ∧ §x = §z ==> §y = 1 ] {
      var z : ℕ, x : ℕ, y : ℕ;
      y <- 1;
}
-/
#guard_msgs in
example (p : ℕ → Prop) :
    hoare[ p §z ∧ §x = §z ==> p §x ∧ §y = 1 ∧ §z = §x ] {
      var x : ℕ, y : ℕ, z : ℕ;
      y <- 1;
    } := by
  hoare_conseq />
  trace_state
  hoare_wp 1
  hoare_skip
  simp

end GaudisCrypt.ECConseqAutoTest
