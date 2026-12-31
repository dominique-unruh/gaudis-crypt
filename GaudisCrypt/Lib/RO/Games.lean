import GaudisCrypt.Logic.FelTactic
import GaudisCrypt.Lib.EC.Mu
import GaudisCrypt.Lib.EC.StdBigop
import GaudisCrypt.Logic.CallSpec
import GaudisCrypt.Logic.ECSeq
import GaudisCrypt.Lib.RO.Finite
import GaudisCrypt.Lib.RO.Agreement

/-!
# Bounded random-oracle experiments

Each round runs the adversary once and publishes the answer to its query.
In particular, an adversary can use the previous answer to choose its next
query. A budget of zero skips the rounds but still verifies the claim.
-/

set_option ec.strict true

namespace GaudisCrypt.Lib.RO.Games
open GaudisCrypt GaudisCrypt.EC

variable {X Y : Type} [Inhabited X] [Inhabited Y] [DecidableEq X] [Fintype X] [Fintype Y]
theory_params

clone import GaudisCrypt.Lib.RO.Finite as H with type X <- X, type Y <- Y
open H.R H.R.Lazy

moduletype Step {
  proc step () → Unit;
}

module_var Round.query : X
module_var Round.answer : Y

module Rounds (A : Step) (q : ℕ) using (O : POracle) {
  proc run () : Unit {
    var i : ℕ;
    i <- 0;
    while ($i < q) {
      _ <- call A.step ();
      Round.answer <- call O.o ($Round.query);
      i <- $i + 1;
    }
    return ()
  };
}

section
variable (A : Step) (A_ll : islossless A.step)
include A_ll in
theorem rounds_ll (q : ℕ) (O : POracle) (hO : islossless O.o) :
    islossless Rounds(A, q, O).run := by
  phoare_proc
  phoare_while True (q - §i)
  · intro k; stmt_wp; phoare_call hO; phoare_call A_ll
    rw [phoareStmt_skip_iff]; simp
    rintro σ hi rfl v g
    exact Nat.sub_lt_sub_left hi (Nat.lt_succ_self _)
  phoare_auto
end

module_var Key.secret : X

/-- After the initial hash, a client receives its value and access to the oracle. -/
abbrev Client := POracle →ₘ procmod (Y) → Bool

module Independent (f : Y → Y) using (D : Client) {
  proc main () : Bool {
    var mask : Y, b : Bool;
    _ <- call LRO.init ();
    Key.secret <$ (SubProbability.uniform : SubProbability X);
    mask <$ (SubProbability.uniform : SubProbability Y);
    b <- call D(LRO).run (f $mask);
    return $b
  };
}

/-- A fresh uniform key belongs to a table with at most `q` entries
with probability at most `q / |X|`. -/
theorem uniform_dom (t : FMap X Y) (q : ℕ) (hs : t.fdom.card ≤ q) :
    (∑ x, indicatorE (t.dom x) / (Fintype.card X : ENNReal)) ≤
      ENNReal.ofReal ((q : ℝ) / Fintype.card X) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  have he : ∑ x, indicatorE (t.dom x) = ((t.fdom.card : ℕ) : ENNReal) := by
    classical
    rw [show (t.fdom : Finset X) = Finset.univ.filter (FMap.dom t) from by
      ext; simp [FMap.mem_fdom]]
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : t.dom x <;> simp [indicatorE, h]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, he]; gcongr

module Challenge (D : Client) using (O : POracle) {
  proc run (_u : Unit) : Bool {
    var y : Y, b : Bool;
    Key.secret <$ (SubProbability.uniform : SubProbability X);
    y <- call O.o ($Key.secret);
    b <- call D(O).run ($y);
    return $b
  };
}

module Programmed (D : Client) using (O : POracle) {
  proc run (_u : Unit) : Bool {
    var y : Y, b : Bool;
    Key.secret <$ (SubProbability.uniform : SubProbability X);
    y <$ (SubProbability.uniform : SubProbability Y);
    LRO.m <- FMap.set FMap.empty $Key.secret $y;
    b <- call D(O).run ($y);
    return $b
  };
}

section
declare module D <: Client {-LRO.m}

theorem preprogram (m : VariableAssignment) :
    Pr[ Exp(Miss, (Challenge.run D)).main (()) @ &m : §res ] =
    Pr[ Exp(LRO, (Programmed.run D)).main (()) @ &m : §res ] := by
  rw [H.cache_equiv((Challenge.run D))]
  byequiv; equiv_proc; stmt_inline*
  stmt_wp
  equiv_call (_ : ={LRO.m})
  · equiv_proc; equiv_auto; ec_progress
  equiv_auto; ec_progress; simp [oget]
end

section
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

module_var OW.challenge : Y
module_var OW.response : X

module OW (A : Step) (q : ℕ) using (O : POracle) {
  proc run (y : Y) : Bool {
    var z : Y;
    OW.challenge <- $y;
    _ <- call Rounds(A, q, O).run ();
    z <- call O.o ($OW.response);
    return decide ($z = $y)
  };
}

noncomputable abbrev tables : Finset VariableName := by ec_region LRO.m, P.RO.m, P.FRO.m

section
declare module A <: Step {-tables}

theorem cr_transfer (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Collision.run A q)).main (()) @ &m : §res ] =
    Pr[ Exp(Eager, (Collision.run A q)).main (()) @ &m : §res ] := by
  exact H.eq_eager_sampling((Collision.run A q)) m
end

section
declare module A <: Step {-LRO.m}

theorem ow_preprogram (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Challenge.run (OW.run A q))).main (()) @ &m : §res ] =
    Pr[ Exp(LRO, (Programmed.run (OW.run A q))).main (()) @ &m : §res ] := by
  exact preprogram((OW.run A q)) m
end

section
declare module A <: Step {-tables}

theorem ow_transfer (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Challenge.run (OW.run A q))).main (()) @ &m : §res ] =
    Pr[ Exp(Eager, (Challenge.run (OW.run A q))).main (()) @ &m : §res ] := by
  exact H.eq_eager_sampling((Challenge.run (OW.run A q))) m
end
end

-- Count every call, including cache hits. Once the budget is exhausted the
-- oracle leaves the table unchanged. In Collision the cap is never exceeded.
module_var Limited.count : ℤ

module Limited (n : ℕ) : Oracle {
  proc init () : Unit {
    _ <- call LRO.init ();
    Limited.count <- 0;
    return ()
  };
  proc o (x : X) : Y {
    var y : Y;
    y <$ (SubProbability.uniform : SubProbability Y);
    if ($Limited.count < (n : ℤ)) {
      Limited.count <- $Limited.count + 1;
      if (decide (¬ FMap.dom $LRO.m $x)) {
        LRO.m <- FMap.set $LRO.m $x $y;
      }
    }
    return oget (FMap.get $LRO.m $x)
  };
}

section
declare module D <: Distinguisher {-LRO.m, -Limited.count}

private theorem birthday_sum (q : ℕ) :
    (∑ i ∈ Finset.Ico (0 : ℤ) (q : ℤ),
      (i.toNat : ENNReal) * (SubProbability.uniform : SubProbability Y).1 {default}) =
    ENNReal.ofReal ((q : ℝ) * ((q - 1 : ℕ) : ℝ) / (2 * Fintype.card Y)) := by
  have hp : (SubProbability.uniform : SubProbability Y).1 {default} =
      (Fintype.card Y : ENNReal)⁻¹ := by
    let : MeasurableSpace Y := ⊤
    change (UniformPMF.ofFintype Y).toMeasure {default} = _
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    simp
  rw [sum_Ico_toNat q (fun i => (i : ENNReal) *
    (SubProbability.uniform : SubProbability Y).1 {default}), ← Finset.sum_mul, hp,
    ← Nat.cast_sum]
  have hs : ((∑ i ∈ Finset.range q, i : ℕ) : ℝ) * 2 =
      (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_range_id_mul_two q
  rw [← hs, mul_comm _ (2 : ℝ), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_natCast, div_eq_mul_inv]

theorem birthday (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp((Limited q), D).main (()) @ &m : FMap.collision §LRO.m ] ≤
      (q : ℝ) * ((q - 1 : ℕ) : ℝ) / (2 * Fintype.card Y) := by
  byphoare (: True ==> _)
  · phoare_proc
    stmt_inline*
    fel §Limited.count (fun i => (i.toNat : ENNReal) *
      (SubProbability.uniform : SubProbability Y).1 {default}) (q : ℤ)
      (FMap.collision §LRO.m) [§Limited.count < (q : ℤ)]
      (((FMap.fdom §LRO.m).card : ℤ) ≤ §Limited.count)
    case sum => exact (birthday_sum q).le
    case init =>
      hoare_auto
      simpa using FMap.collision_empty (α := X) (β := Y)
    case step =>
      phoare_proc; phoare_auto; ec_intro
      rintro ⟨hi, hc, hb⟩
      simp only [decide_eq_true_eq, ite_eq_left hb]
      by_cases hx : FMap.dom LRO_m x1
      · simp [hx, indicatorE_of_not hc]
      simp only [ite_eq_left hx]
      rw [← uniform_expected]
      refine (mu_le fun a => indicatorE_le_of_imp (FMap.rng_of_collision_set hx hc)).trans ?_
      refine (FMap.mu_rng_le uniform_funi _).trans ?_
      gcongr
      omega
    case incr =>
      intro c; hoare_proc; hoare_auto; ec_intro
      rintro ⟨hi, _, hb, rfl⟩
      simp only [decide_eq_true_eq, ite_eq_left hb]
      intro a
      split
      · rename_i hx
        rw [FMap.fcard_set hx]; push_cast; omega
      · exact ⟨by omega, Or.inr (by omega)⟩
    case same =>
      intro c; hoare_proc; hoare_auto; ec_progress
    case keep =>
      hoare_proc; hoare_auto; ec_intro
      rintro ⟨hi, hc⟩
      simp only [decide_eq_true_eq]
      split
      · intro a
        split
        · rename_i hx
          exact ⟨by rw [FMap.fcard_set hx]; push_cast; omega, FMap.collision_set hx hc a⟩
        · exact ⟨by omega, hc⟩
      · exact fun _ => ⟨hi, hc⟩
end

section
variable [DecidableEq Y]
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
  rw [H.cache_equiv((Collision.run A q))]
  refine (cr_le_birthday q m).trans ?_
  simpa only [show q + 2 - 1 = q + 1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    birthday((Collision.run A q)) (q + 2) m
end

section
variable [DecidableEq Y]
declare module B <: Step {-tables, -Limited.count}

theorem cr_eager_bound (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Eager, (Collision.run B q)).main (()) @ &m : §res ] ≤
      ((q : ℝ) + 2) * (q + 1) / (2 * Fintype.card Y) := by
  rw [← cr_transfer(B)]
  exact cr_lazy_bound(B) q m
end
end GaudisCrypt.Lib.RO.Games
