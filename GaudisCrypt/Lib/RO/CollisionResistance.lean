import GaudisCrypt.Lib.RO.Games

/-!
# Collision resistance of a finite random oracle

After the adversary's rounds, the challenger queries both claimed inputs.
Success implies a collision in the table after at most `q + 2` calls.
The birthday bound applies even when the adversary can lose mass.
-/

set_option ec.strict true
namespace GaudisCrypt.Lib.RO.CollisionResistance
open GaudisCrypt GaudisCrypt.EC

variable {X Y : Type} [Inhabited X] [Inhabited Y] [DecidableEq X] [Fintype X] [Fintype Y]
theory_params

clone import GaudisCrypt.Lib.RO.Games as G with type X <- X, type Y <- Y
open G.H G.H.R G.H.R.Lazy

variable [DecidableEq Y]

module_var Collision.first : X
module_var Collision.second : X

module Collision (A : Step) (q : ℕ) using (O : POracle) {
  proc run (_u : Unit) : Bool {
    var y : Y, z : Y;
    _ <- call Rounds(A, q, O).run ();
    y <- call O.o ($Collision.first);
    z <- call O.o ($Collision.second);
    return decide ($Collision.first ≠ $Collision.second ∧ $y = $z)
  };
}

section
declare module A <: Step {-tables}

theorem cr_transfer (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Collision.run A q)).main (()) @ &m : §res ] =
    Pr[ Exp(Eager, (Collision.run A q)).main (()) @ &m : §res ] := by
  exact G.H.eq_eager_sampling((Collision.run A q)) m
end

section
declare module A <: Step {-LRO.m, -Limited.count}

/-- The two verification queries are part of the budget. -/
theorem cr_le_birthday (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(LRO, (Collision.run A q)).main (()) @ &m : §res ] ≤
    Pr[ Exp((Limited (q+2)), (Collision.run A q)).main (()) @ &m : FMap.collision §LRO.m ] := by
  byequiv; equiv_proc
  stmt_inline 1
  equiv_seq 3 3 : (={Collision.first, Collision.second, LRO.m} ∧ §Limited.count{2} = (q : ℤ))
  · stmt_inline*
    equiv_while (={i, glob A, Round.query, Round.answer, Collision.first,
      Collision.second, LRO.m} ∧ §Limited.count{2} = (§i{1} : ℤ) ∧ §i{1} ≤ q)
    · equiv_auto
      equiv_call (_ : ={glob A, Round.query, Round.answer, Collision.first, Collision.second})
      ro_agreement Round.answer
      equiv_auto; ec_progress
    equiv_auto; ec_progress
  stmt_inline*; equiv_auto; ec_intro
  rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩ a b
  have h0 : (q : ℤ) < ↑(q+2 : ℕ) := by omega
  have h1 : (q : ℤ) + 1 < ↑(q+2 : ℕ) := by omega
  simp only [ite_self, decide_eq_true_eq, ite_eq_left h0, ite_eq_left h1]
  rintro ⟨hne, heq⟩
  generalize ht : (if ¬m₁.dom first₁ then m₁.set first₁ a else m₁) = t at *
  have hf : t.dom first₁ := by
    rw [← ht]; split
    · exact (FMap.mem_set _ _ _ _).mpr (.inr rfl)
    · exact not_not.mp (by assumption)
  split at heq
  · rename_i h; rw [ite_eq_left h]
    exact ⟨first₁, second₁, hne, (FMap.mem_set _ _ _ _).mpr (.inl hf),
      (FMap.mem_set _ _ _ _).mpr (.inr rfl), by
        rw [FMap.get_set_neqE _ _ _ _ hne, FMap.get_some _ _ hf, heq]
        exact (FMap.get_some _ _ ((FMap.mem_set _ _ _ _).mpr (.inr rfl))).symm⟩
  · rename_i hs; rw [ite_eq_right hs]
    exact ⟨first₁, second₁, hne, hf, not_not.mp hs, by
      rw [FMap.get_some _ _ hf, heq]; exact (FMap.get_some _ _ (not_not.mp hs)).symm⟩

theorem cr_lazy_bound (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Collision.run A q)).main (()) @ &m : §res ] ≤
      ((q : ℝ) + 2) * (q + 1) / (2 * Fintype.card Y) := by
  rw [G.H.cache_equiv((Collision.run A q))]
  refine (cr_le_birthday q m).trans ?_
  simpa only [show q + 2 - 1 = q + 1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    G.birthday((Collision.run A q)) (q + 2) m
end

section
declare module B <: Step {-tables, -Limited.count}

theorem cr_eager_bound (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Eager, (Collision.run B q)).main (()) @ &m : §res ] ≤
      ((q : ℝ) + 2) * (q + 1) / (2 * Fintype.card Y) := by
  rw [← cr_transfer(B)]
  exact cr_lazy_bound(B) q m
end

end GaudisCrypt.Lib.RO.CollisionResistance
