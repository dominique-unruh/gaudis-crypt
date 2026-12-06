import GaudisCrypt.Logic.ECTrans
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Syntax.Syntax

/-! Tests of `equiv_trans` (`Logic/ECTrans.lean`). -/

namespace GaudisCrypt.ECTransTest

open GaudisCrypt

/-- EC's `transitivity{1} { y <- 1; } (={y} ==> ={y}) (true ==> ={y})`. -/
example : equiv[ ={y} ==> ={y} ] {
      var x : ℕ, y : ℕ;
      x <- 1;
      y <- §x;
    } ~ {
      var y : ℕ;
      y <- 1;
    } := by
  equiv_trans{1} { y <- 1; } (={y} ==> ={y}) (True ==> ={y})
  · intro σ₁ σ₂ _; exact ⟨σ₁, by auto_close⟩
  · auto_close
  · equiv_auto
  · equiv_auto

/-- A name with one type on the left and another on the right (`b`): in the relation with the
middle code, which is over the left side's variables, `b{2}` is the middle code's `b`; in the
relation with the right side it is the right side's. -/
example : equiv[ True ==> (§b{1} = true ↔ §b{2} = 1) ] {
      var b : Bool;
      b <- true;
    } ~ {
      var b : ℕ;
      b <- 1;
    } := by
  equiv_trans{1} { b <- !false; } (True ==> §b{1} = §b{2}) (True ==> (§b{1} = true ↔ §b{2} = 1))
  · intros; exact ⟨‹ProgramState›, trivial⟩
  · intro τ₁ τ τ₂ h₁ h₂; rw [h₁]; exact h₂
  · equiv_auto
  · equiv_auto

end GaudisCrypt.ECTransTest
