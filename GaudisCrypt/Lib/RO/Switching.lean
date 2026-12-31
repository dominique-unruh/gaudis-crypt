import GaudisCrypt.Lib.RO.Games
import GaudisCrypt.Logic.ECCallUpto

/-!
# Switching with a query cap

On a fresh query the injection oracle first tries the same uniform draw as
the function oracle. If the image already contains that draw, it samples
uniformly from the unused outputs. On exhaustion it keeps the original draw.
For equal finite domains and codomains exhaustion cannot occur on a fresh
query. A repeated query returns the cached value.
-/

set_option ec.strict true
namespace GaudisCrypt.Lib.RO.Switching
open GaudisCrypt GaudisCrypt.EC

variable {X Y : Type} [Inhabited X] [Inhabited Y] [DecidableEq X] [Fintype X] [Fintype Y]
theory_params

clone import GaudisCrypt.Lib.RO.Games as G with type X <- X, type Y <- Y
open G.H G.H.R G.H.R.Lazy

variable [DecidableEq Y]

noncomputable def repair (t : FMap X Y) (y : Y) : SubProbability Y :=
  let unused := Finset.univ \ t.frng
  if h : y ∈ t.frng ∧ unused.Nonempty then
    SubProbability.uniformOfFinset unused h.2
  else pure y

omit [Inhabited X] [Inhabited Y] [DecidableEq X] [Fintype X] in
theorem repair_ll (t : FMap X Y) (y : Y) : is_lossless (repair t y) := by
  rw [is_lossless_iff_expected]
  dsimp only [repair]
  split
  · rename_i h
    rw [uniformOfFinset_expected, Finset.sum_const, nsmul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel (by simpa using h.2.card_pos.ne') (ENNReal.natCast_ne_top _)
  · rw [expected_pure]

omit [Inhabited X] [Inhabited Y] [Fintype X] in
theorem repair_same {t : FMap X Y} {y z : Y} (hz : z ∈ (repair t y).support) :
    z = y ∨ t.rng y := by
  by_cases hy : y ∈ t.frng
  · exact Or.inr ((FMap.mem_frng t y).mp hy)
  left
  simp [repair, hy, SubProbability.mem_support_iff] at hz
  apply SubProbability.satisfies_pure y (fun w => w = y) rfl z
  intro h; exact hz (by simp [SubProbability.ofEvent, h])

omit [Inhabited X] [Inhabited Y] [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem collision_of_rng {t : FMap X Y} {x : X} {y : Y}
    (hx : ¬ t.dom x) (hy : t.rng y) : (t.set x y).collision := by
  obtain ⟨k, hk⟩ := (FMap.rngE _ _).mp hy
  have hd : t.dom k := by rw [FMap.domE, hk]; simp
  have hn : k ≠ x := by rintro rfl; contradiction
  refine ⟨k, x, hn, (FMap.mem_set _ _ _ _).mpr (.inl hd),
    (FMap.mem_set _ _ _ _).mpr (.inr rfl), ?_⟩
  rw [FMap.get_set_neqE _ _ _ _ hn, hk, FMap.get_set_sameE]

module RP (q : ℕ) : Oracle {
  proc init = (Limited q).init;
  proc o (x : X) : Y {
    var y : Y, z : Y;
    y <$ (SubProbability.uniform : SubProbability Y);
    z <$ repair $LRO.m $y;
    if ($Limited.count < (q : ℤ)) {
      Limited.count <- $Limited.count + 1;
      if (decide (¬ FMap.dom $LRO.m $x)) {
        LRO.m <- FMap.set $LRO.m $x $z;
      }
    }
    return oget (FMap.get $LRO.m $x)
  };
}

section
declare module D <: Distinguisher {-LRO.m, -Limited.count}
variable (D_ll : ∀ (O <: POracle {-D}), islossless O.o → islossless D(O).run)

include D_ll in
theorem switch_equiv (q : ℕ) :
    equiv[ Exp((RP q), D).main ~ Exp((Limited q), D).main :
      ={glob D, arg} ==> ={res} ∨ FMap.collision §LRO.m{2} ] := by
  equiv_proc
  equiv_call (_ : FMap.collision §LRO.m, ={LRO.m, Limited.count}) (lossless := D_ll)
  · equiv_proc
    equiv_seq 2 1 : (={x, y, LRO.m, Limited.count} ∧
      (§z{1} = §y{2} ∨ FMap.rng §LRO.m{2} §y{2}))
    · equiv_rnd{1}; equiv_auto; ec_progress
      · exact (is_lossless_iff_expected _).mp (repair_ll _ _)
      · exact repair_same (by assumption)
    stmt_if!
    · equiv_seq 1 1 : (={x, y, LRO.m, Limited.count} ∧
        (§z{1} = §y{2} ∨ FMap.rng §LRO.m{2} §y{2}))
      · equiv_auto; ec_progress
      stmt_if! <;> equiv_auto; ec_progress
      all_goals exact absurd (collision_of_rng (by assumption) (by assumption)) (by assumption)
    · equiv_auto; ec_progress
  · phoare_proc; phoare_auto; ec_progress
    · exact uniform_ll
    · exact repair_ll _ _
  · phoare_proc; phoare_auto; ec_progress
    · exact uniform_ll
    · exact FMap.collision_set (by assumption) (by assumption) _
  · phoare_proc; phoare_auto; ec_progress; exact uniform_ll
  stmt_inline*; equiv_auto; ec_progress
  exact FMap.collision_empty (α := X) (β := Y) (by assumption)

include D_ll in
theorem switch_bound (q : ℕ) (m : VariableAssignment) :
    |Pr[ Exp((Limited q), D).main (()) @ &m : §res ] -
      Pr[ Exp((RP q), D).main (()) @ &m : §res ]| ≤
      (q : ℝ) * ((q - 1 : ℕ) : ℝ) / (2 * Fintype.card Y) := by
  refine le_trans ?_ (G.birthday(D) q m)
  have he := switch_equiv q
  have hr : Pr[ Exp((RP q), D).main (()) @ &m : §res ] ≤
      Pr[ Exp((Limited q), D).main (()) @ &m : §res ] +
      Pr[ Exp((Limited q), D).main (()) @ &m : FMap.collision §LRO.m ] := by
    byequiv he
  have hl : Pr[ Exp((Limited q), D).main (()) @ &m : §res ∧ ¬ FMap.collision §LRO.m ] ≤
      Pr[ Exp((RP q), D).main (()) @ &m : §res ] := by
    byequiv he.symm
    rintro r₁ g₁ r₂ g₂ (heq | hbad) ⟨hr, hn⟩
    · exact heq.trans hr
    · exact False.elim (hn hbad)
  have hs : Pr[ Exp((Limited q), D).main (()) @ &m : §res ] ≤
      Pr[ Exp((Limited q), D).main (()) @ &m : §res ∧ ¬ FMap.collision §LRO.m ] +
      Pr[ Exp((Limited q), D).main (()) @ &m : FMap.collision §LRO.m ] := by
    byequiv (prhlProc_refl _)
    rintro r₁ g₁ r₂ g₂ ⟨rfl, rfl⟩ h
    exact or_iff_not_imp_right.mpr fun hn => ⟨h, hn⟩
  rw [abs_sub_le_iff]
  constructor <;> linarith
end
end GaudisCrypt.Lib.RO.Switching
