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

-- (the names `to_uint`, `of_int`, … are those of the theory, not the macro's own)
set_option hygiene false in
open Lean in
/-- `jasmin_word_lemmas W64 64`: the lemmas of the words of that size about their unsigned
values, under EasyCrypt's names (`W64.to_uint_cmp`, `W64.to_uintD_small`, `W64.to_uintM`,
`W64.to_uintB`, `W64.ultE`, `W64.shr_div`, …). -/
macro "jasmin_word_lemmas " W:ident n:num : command =>
  `(namespace $W
    theorem to_uint_cmp (x : t) : 0 ≤ to_uint x ∧ to_uint x < 2 ^ $n := by
      have := x.isLt
      simp only [to_uint]; omega
    theorem to_uint_eq (x y : t) : x = y ↔ to_uint x = to_uint y := by
      simp only [to_uint, Nat.cast_inj, BitVec.toNat_inj]
    theorem to_uintK (w : t) : of_int (to_uint w) = w := by
      simp [to_uint]
    theorem to_uintD_small (x y : t) (h : to_uint x + to_uint y < 2 ^ $n) :
        to_uint (x + y) = to_uint x + to_uint y := by
      simp only [to_uint] at *; bv_omega
    theorem of_uintK (k : ℤ) : to_uint (of_int k) = k % 2 ^ $n := by
      simp only [to_uint, BitVec.toNat_ofInt]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; norm_num
    theorem to_uint_small (k : ℤ) (h0 : 0 ≤ k) (h : k < 2 ^ $n) : to_uint (of_int k) = k := by
      rw [of_uintK, Int.emod_eq_of_lt h0 h]
    theorem ultE (x y : t) : JWord.ult x y = decide (to_uint x < to_uint y) := by
      simp [to_uint, BitVec.ult]
    theorem uleE (x y : t) : JWord.ule x y = decide (to_uint x ≤ to_uint y) := by
      simp [to_uint, BitVec.ule]
    theorem uleNgt (x y : t) : JWord.ule x y = !JWord.ult y x := by
      simp only [JWord.ule, JWord.ult, BitVec.ule, BitVec.ult]
      by_cases h : x.toNat ≤ y.toNat <;> simp [h]; omega
    theorem ultNge (x y : t) : JWord.ult x y = !JWord.ule y x := by
      rw [uleNgt, Bool.not_not]
    theorem to_uintM (x y : t) : to_uint (x * y) = (to_uint x * to_uint y) % 2 ^ $n := by
      simp only [to_uint, BitVec.toNat_mul]; push_cast; rfl
    theorem to_uintM_small (x y : t) (h : to_uint x * to_uint y < 2 ^ $n) :
        to_uint (x * y) = to_uint x * to_uint y := by
      rw [to_uintM, Int.emod_eq_of_lt (mul_nonneg (to_uint_cmp x).1 (to_uint_cmp y).1) h]
    theorem to_uintB (x y : t) (h : JWord.ule y x = true) :
        to_uint (x - y) = to_uint x - to_uint y := by
      simp only [to_uint, JWord.ule, BitVec.ule, decide_eq_true_eq] at *; bv_omega
    /-- EasyCrypt's `shr_div` (and `to_uint_shr`): a shift to the right divides. -/
    theorem shr_div (w : t) (c : BitVec 8) :
        to_uint (JWord.shr w c) = to_uint w / 2 ^ c.toNat := by
      simp only [to_uint, JWord.shr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      push_cast; rfl
    /-- EasyCrypt's `to_uint_shl`: a shift to the left multiplies, modulo the size. -/
    theorem to_uint_shl (w : t) (c : BitVec 8) :
        to_uint (JWord.shl w c) = (to_uint w * 2 ^ c.toNat) % 2 ^ $n := by
      simp only [to_uint, JWord.shl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      push_cast; rfl
    end $W)

jasmin_word_lemmas W8 8
jasmin_word_lemmas W16 16
jasmin_word_lemmas W32 32
jasmin_word_lemmas W64 64
jasmin_word_lemmas W128 128
jasmin_word_lemmas W256 256

/-- EasyCrypt's `to_uint_truncateu8`: the low byte of a word is its value modulo `256`. -/
theorem to_uint_truncateu8 {n : ℕ} (w : BitVec n) :
    W8.to_uint (truncateu8 w) = (w.toNat : ℤ) % 256 := by
  simp only [W8.to_uint, truncateu8, BitVec.toNat_setWidth]
  push_cast
  rfl

end GaudisCrypt.Jasmin
