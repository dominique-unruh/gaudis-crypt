import GaudisCrypt.Lib.Jasmin.JWordLemmas

/-!
# Multi-limb numbers (libjbn's `JBigNum.ec`, theory `BN`), first slice

A number of `k` limbs is given by its limbs `f 0, …, f (k - 1)`, the least significant first;
`bnk k f` is its value.  libjbn states this over its arrays of words; here the limbs are a
function `ℤ → BitVec n`, so the same lemmas serve every model of arrays: for the byte arrays,
the limbs of `a` are `BArray32.get64 a`.

The names are libjbn's: `dig`, `bnk`, `bnkN`, `bnk0`, `bnkS`, `bnk1`, `bnk_cmp`, `bnk_setO`,
`bnkS_eq`, `bn_inj`, `bn_digit`, `orw_eq0`, `xorw_eq0`.  A step of a multi-limb addition or
subtraction is `bnkS_addc`, `bnkS_subc`: what `addc`/`subc` on the limbs `k` does to the sum of
the first `k` limbs with its carry.

`dig` and `bnk` are irreducible: a closing tactic that tries `rfl` or `decide` must not compute
with the sum.
-/

namespace GaudisCrypt.Jasmin

namespace JBigNum

variable {n : ℕ}

/-- The limb `i` at its weight. -/
@[irreducible] def dig (f : ℤ → BitVec n) (i : ℤ) : ℤ := (f i).toNat * 2 ^ (n * i.toNat)

/-- The value of the first `k` limbs of `f`.  Irreducible, as `dig`: a closing tactic that
tries `rfl` or `decide` must not compute with the sum. -/
@[irreducible] def bnk (k : ℤ) (f : ℤ → BitVec n) : ℤ := ∑ j ∈ Finset.range k.toNat, dig f j

theorem bnkN (k : ℤ) (f : ℤ → BitVec n) (h : k ≤ 0) : bnk k f = 0 := by
  simp [bnk, Int.toNat_of_nonpos h]

@[simp] theorem bnk0 (f : ℤ → BitVec n) : bnk 0 f = 0 := bnkN 0 f le_rfl

theorem bnkS (k : ℤ) (f : ℤ → BitVec n) (h : 0 ≤ k) : bnk (k + 1) f = dig f k + bnk k f := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have e : ((m : ℤ) + 1).toNat = m + 1 := by omega
  simp [bnk, e, Finset.sum_range_succ, add_comm]

theorem bnk1 (f : ℤ → BitVec n) : bnk 1 f = (f 0).toNat := by
  have h := bnkS 0 f le_rfl
  simpa [dig] using h

/-- The weight of the limb after `k`: `2 ^ n` times that of the limb `k`. -/
theorem pow_succ_limb (k : ℤ) (h : 0 ≤ k) :
    (2 : ℤ) ^ (n * (k + 1).toNat) = 2 ^ (n * k.toNat) * 2 ^ n := by
  have e : (k + 1).toNat = k.toNat + 1 := by omega
  rw [e, Nat.mul_succ, pow_add]

theorem bnk_cmp (k : ℤ) (f : ℤ → BitVec n) : 0 ≤ bnk k f ∧ bnk k f < 2 ^ (n * k.toNat) := by
  rcases le_or_gt k 0 with h | h
  · simp [bnkN k f h, Int.toNat_of_nonpos h]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    clear h
    induction m with
    | zero => simp
    | succ m ih =>
      have hd : ((f m).toNat : ℤ) + 1 ≤ 2 ^ n := by exact_mod_cast (f m).isLt
      have hp : (0 : ℤ) < 2 ^ (n * (m : ℤ).toNat) := by positivity
      rw [Nat.cast_succ, bnkS _ _ (by omega), dig, pow_succ_limb _ (by omega)]
      refine ⟨by have := ih.1; positivity, ?_⟩
      nlinarith [ih.1, ih.2]

/-- The value of the first `k` limbs depends on them only (libjbn's `bnk_setO`: a write at a
limb from `k` on does not change it). -/
theorem bnk_setO (k : ℤ) (f g : ℤ → BitVec n) (h : ∀ j, 0 ≤ j → j < k → f j = g j) :
    bnk k f = bnk k g := by
  unfold bnk
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dig, dig, h j (by omega) (by have := Finset.mem_range.mp hj; omega)]

theorem bnkS_eq (k : ℤ) (f g : ℤ → BitVec n) (h : 0 ≤ k) (he : bnk (k + 1) f = bnk (k + 1) g) :
    f k = g k ∧ bnk k f = bnk k g := by
  rw [bnkS _ _ h, bnkS _ _ h, dig, dig] at he
  have hf := bnk_cmp k f
  have hg := bnk_cmp k g
  have hp : (0 : ℤ) < 2 ^ (n * k.toNat) := by positivity
  have hd : ((f k).toNat : ℤ) = (g k).toNat := by
    rcases lt_trichotomy ((f k).toNat : ℤ) (g k).toNat with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  refine ⟨BitVec.eq_of_toNat_eq (by exact_mod_cast hd), ?_⟩
  rw [hd] at he
  linarith

theorem bnkS_eq_iff (k : ℤ) (f g : ℤ → BitVec n) (h : 0 ≤ k) :
    bnk (k + 1) f = bnk (k + 1) g ↔ f k = g k ∧ bnk k f = bnk k g :=
  ⟨bnkS_eq k f g h, fun ⟨h1, h2⟩ => by rw [bnkS _ _ h, bnkS _ _ h, dig, dig, h1, h2]⟩

/-- Two numbers of the same value have the same limbs. -/
theorem bn_inj (k : ℤ) (f g : ℤ → BitVec n) (he : bnk k f = bnk k g) :
    ∀ j, 0 ≤ j → j < k → f j = g j := by
  rcases le_or_gt k 0 with h | h
  · intro j h0 hj; omega
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    clear h
    induction m with
    | zero => intro j h0 hj; omega
    | succ m ih =>
      rw [Nat.cast_succ] at he ⊢
      obtain ⟨hk, hlo⟩ := bnkS_eq _ f g (by omega) he
      intro j h0 hj
      rcases eq_or_lt_of_le (Int.lt_add_one_iff.mp hj) with rfl | hlt
      · exact hk
      · exact ih hlo j h0 hlt

/-- The value says which numbers are equal. -/
theorem bnk_eq_iff (k : ℤ) (f g : ℤ → BitVec n) :
    bnk k f = bnk k g ↔ ∀ j, 0 ≤ j → j < k → f j = g j :=
  ⟨bn_inj k f g, bnk_setO k f g⟩

/-- The number whose limbs are all zero. -/
theorem bnk_eq0 (k : ℤ) (f : ℤ → BitVec n) (h : ∀ j, 0 ≤ j → j < k → f j = 0) : bnk k f = 0 := by
  rw [bnk_setO k f (fun _ => 0) h]
  unfold bnk
  exact Finset.sum_eq_zero fun j _ => by simp [dig]

/-- The number of one limb: the limbs from `1` on are zero (libjbn's `bn_digit`). -/
theorem bn_digit (k : ℤ) (f : ℤ → BitVec n) (hk : 1 ≤ k) (h : ∀ j, 1 ≤ j → j < k → f j = 0) :
    bnk k f = (f 0).toNat := by
  induction k, hk using Int.le_induction with
  | base => exact bnk1 f
  | succ k hk ih =>
    rw [bnkS _ _ (by omega), ih fun j h1 hj => h j h1 (by omega), dig, h k hk (by omega)]
    simp

theorem orw_eq0 (w1 w2 : BitVec n) : w1 ||| w2 = 0 ↔ w1 = 0 ∧ w2 = 0 := BitVec.or_eq_zero_iff

theorem xorw_eq0 (w1 w2 : BitVec n) : w1 ^^^ w2 = 0 ↔ w1 = w2 := BitVec.xor_eq_zero_iff

/-- A step of a multi-limb addition: the limbs `k` of `g` and `h` are added with the carry `c`
of the first `k` limbs; `f'` is `f` with the sum at `k`. -/
theorem bnkS_addc {f f' g h : ℤ → BitVec n} {k : ℤ} {c : Bool} (hk : 0 ≤ k) (hn : 0 < n)
    (hinv : bnk k f + 2 ^ (n * k.toNat) * b2i c = bnk k g + bnk k h)
    (hlo : ∀ j, 0 ≤ j → j < k → f' j = f j) (hk' : f' k = (JWord.addc (g k) (h k) c).2) :
    bnk (k + 1) f' + 2 ^ (n * (k + 1).toNat) * b2i (JWord.addc (g k) (h k) c).1 =
      bnk (k + 1) g + bnk (k + 1) h := by
  rw [bnkS _ _ hk, bnkS _ _ hk, bnkS _ _ hk, bnk_setO k f' f hlo, dig, dig, dig, hk',
    pow_succ_limb k hk]
  linear_combination hinv + 2 ^ (n * k.toNat) * JWord.addc_spec (g k) (h k) c hn

/-- A step of a multi-limb subtraction, as `bnkS_addc`. -/
theorem bnkS_subc {f f' g h : ℤ → BitVec n} {k : ℤ} {c : Bool} (hk : 0 ≤ k) (hn : 0 < n)
    (hinv : bnk k f - 2 ^ (n * k.toNat) * b2i c = bnk k g - bnk k h)
    (hlo : ∀ j, 0 ≤ j → j < k → f' j = f j) (hk' : f' k = (JWord.subc (g k) (h k) c).2) :
    bnk (k + 1) f' - 2 ^ (n * (k + 1).toNat) * b2i (JWord.subc (g k) (h k) c).1 =
      bnk (k + 1) g - bnk (k + 1) h := by
  rw [bnkS _ _ hk, bnkS _ _ hk, bnkS _ _ hk, bnk_setO k f' f hlo, dig, dig, dig, hk',
    pow_succ_limb k hk]
  linear_combination hinv + 2 ^ (n * k.toNat) * JWord.subc_spec (g k) (h k) c hn

end JBigNum

end GaudisCrypt.Jasmin
