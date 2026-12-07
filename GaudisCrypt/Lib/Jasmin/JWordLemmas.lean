import GaudisCrypt.Lib.Jasmin.JWordALU

/-!
# What the arithmetic instructions compute, as integers

The specifications of `addc`, `subc`, `mulu` (EasyCrypt's `addcP`, `subcP`, `muluP`): the result
with its carry is the exact sum, difference, product of the unsigned values.
-/

namespace GaudisCrypt.Jasmin

namespace JWord

variable {n : ℕ}

theorem b2i_nonneg (c : Bool) : 0 ≤ b2i c := (b2i_bounds c).1

theorem b2i_le_one (c : Bool) : b2i c ≤ 1 := (b2i_bounds c).2

theorem toNat_ofInt_b2i (c : Bool) (hn : 0 < n) :
    ((BitVec.ofInt n (b2i c)).toNat : ℤ) = b2i c := by
  have h2 : (1 : ℤ) < 2 ^ n := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    omega
  cases c
  · simp [b2i]
  · simp only [b2i, if_true, BitVec.toNat_ofInt]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    push_cast
    exact Int.emod_eq_of_lt (by norm_num) h2

/-- `addc`: the sum with its carry out is the sum of the values and the carry in. -/
theorem addc_spec (x y : BitVec n) (c : Bool) (hn : 0 < n) :
    ((addc x y c).2.toNat : ℤ) + 2 ^ n * b2i (addc x y c).1 = x.toNat + y.toNat + b2i c := by
  have hx : (x.toNat : ℤ) < 2 ^ n := by exact_mod_cast x.isLt
  have hy : (y.toNat : ℤ) < 2 ^ n := by exact_mod_cast y.isLt
  have hc0 := b2i_nonneg c
  have hc1 := b2i_le_one c
  have hs : (((x + y + BitVec.ofInt n (b2i c)).toNat : ℕ) : ℤ) =
      (x.toNat + y.toNat + b2i c) % 2 ^ n := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    push_cast
    rw [toNat_ofInt_b2i c hn]
    simp [Int.add_emod, Int.emod_emod_of_dvd]
  simp only [addc, hs]
  by_cases h : (2 : ℤ) ^ n ≤ x.toNat + y.toNat + b2i c
  · rw [decide_eq_true h]
    have : (x.toNat + y.toNat + b2i c) % 2 ^ n = x.toNat + y.toNat + b2i c - 2 ^ n := by
      rw [Int.emod_eq_sub_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; simp [b2i]
  · rw [decide_eq_false h]
    rw [Int.emod_eq_of_lt (by positivity) (by omega)]
    simp [b2i]

/-- `subc`: the difference with its borrow out is the difference of the values and the borrow
in. -/
theorem subc_spec (x y : BitVec n) (b : Bool) (hn : 0 < n) :
    ((subc x y b).2.toNat : ℤ) - 2 ^ n * b2i (subc x y b).1 = x.toNat - y.toNat - b2i b := by
  have hx : (x.toNat : ℤ) < 2 ^ n := by exact_mod_cast x.isLt
  have hy : (y.toNat : ℤ) < 2 ^ n := by exact_mod_cast y.isLt
  have hc0 := b2i_nonneg b
  have hc1 := b2i_le_one b
  have hs : (((x - (y + BitVec.ofInt n (b2i b))).toNat : ℕ) : ℤ) =
      (x.toNat - y.toNat - b2i b) % 2 ^ n := by
    have hz : (y + BitVec.ofInt n (b2i b)).toNat < 2 ^ n := (y + BitVec.ofInt n (b2i b)).isLt
    rw [BitVec.toNat_sub]
    push_cast [Nat.cast_sub hz.le]
    rw [BitVec.toNat_add]
    push_cast
    rw [toNat_ofInt_b2i b hn]
    have key : (2 : ℤ) ^ n - (↑y.toNat + b2i b) % 2 ^ n + ↑x.toNat =
        ↑x.toNat - ↑y.toNat - b2i b + 2 ^ n + 2 ^ n * ((↑y.toNat + b2i b) / 2 ^ n) := by
      have := Int.emod_add_mul_ediv (↑y.toNat + b2i b) ((2 : ℤ) ^ n)
      linarith
    rw [key, Int.add_mul_emod_self_left, Int.add_emod_right]
  simp only [subc, hs]
  by_cases h : (x.toNat : ℤ) < y.toNat + b2i b
  · rw [decide_eq_true h]
    have : (x.toNat - y.toNat - b2i b : ℤ) % 2 ^ n = x.toNat - y.toNat - b2i b + 2 ^ n := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; simp [b2i]
  · rw [decide_eq_false h]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [b2i]

/-- `mulu`: the two words of the result are the product of the values. -/
theorem mulu_spec (x y : BitVec n) :
    (mulu x y).1.toNat * 2 ^ n + (mulu x y).2.toNat = x.toNat * y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hlt : x.toNat * y.toNat / 2 ^ n < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.mul_lt_mul'' hx hy
  simp only [mulu, mulhi, BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
  rw [Nat.mul_comm, Nat.div_add_mod]

end JWord

end GaudisCrypt.Jasmin
