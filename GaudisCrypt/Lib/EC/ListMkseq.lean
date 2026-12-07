import GaudisCrypt.Lib.EC.ListLemmas

/-!
# More of EasyCrypt's list library (`theories/datatypes/List.ec`): `mkseq`, `nth`

The lemmas on `mkseq` and on lists compared by their `nth` that the SHA-3 implementation proofs
cite, under EasyCrypt's names and with its statements (on `int`, see `Lib/EC/List.lean`).  A file
of its own for the reason `ListLemmas.lean` is one: adding a lemma there rebuilds the SHA-3
security proof.
-/

namespace GaudisCrypt.EC

variable {α : Type*}

/-- `lemma nth_out`. -/
theorem nth_out (x0 : α) (s : List α) (n : ℤ) (h : ¬(0 ≤ n ∧ n < size s)) : nth x0 s n = x0 := by
  unfold nth size at *
  split_ifs with h0
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · rfl

/-- `lemma nth_mkseq`. -/
theorem nth_mkseq (x0 : α) (f : ℤ → α) (n i : ℤ) (h : 0 ≤ i ∧ i < n) :
    nth x0 (mkseq f n) i = f i := by
  unfold nth mkseq iota_
  simp only [h.1, if_true, List.map_map, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp [Int.toNat_of_nonneg h.1]

/-- `lemma eq_from_nth`: lists of the same size with the same elements are equal. -/
theorem eq_from_nth (x0 : α) (s1 s2 : List α) (hs : size s1 = size s2)
    (h : ∀ i, 0 ≤ i → i < size s1 → nth x0 s1 i = nth x0 s2 i) : s1 = s2 := by
  unfold size at hs h
  have hl : s1.length = s2.length := by exact_mod_cast hs
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k (Int.natCast_nonneg k) (by omega)
  unfold nth at this
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-- `lemma mkseq_add`. -/
theorem mkseq_add (f : ℤ → α) (n m : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    mkseq f (n + m) = mkseq f n ++ mkseq (fun i => f (n + i)) m := by
  unfold mkseq iota_
  rw [show (n + m).toNat = n.toNat + m.toNat by omega, List.range_add]
  simp only [List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  congr 1
  omega

/-- `lemma mkseqS`. -/
theorem mkseqS (f : ℤ → α) (n : ℤ) (hn : 0 ≤ n) : mkseq f (n + 1) = rcons (mkseq f n) (f n) := by
  rw [mkseq_add f n 1 hn (by omega)]
  simp [mkseq, iota_, rcons]

/-- `lemma mkseq1`. -/
theorem mkseq1 (f : ℤ → α) : mkseq f 1 = [f 0] := by simp [mkseq, iota_]

/-- `lemma size_drop`. -/
theorem size_drop (n : ℤ) (s : List α) (_h : 0 ≤ n) : size (drop n s) = max 0 (size s - n) := by
  simp only [size, drop, List.length_drop]
  omega

/-- `lemma drop_le0`. -/
theorem drop_le0 (n : ℤ) (s : List α) (h : n ≤ 0) : drop n s = s := by
  simp [drop, Int.toNat_of_nonpos h]

/-- `lemma nth_drop`. -/
theorem nth_drop (x0 : α) (n : ℤ) (s : List α) (i : ℤ) (hn : 0 ≤ n) (hi : 0 ≤ i) :
    nth x0 (drop n s) i = nth x0 s (n + i) := by
  unfold nth drop
  rw [if_pos hi, if_pos (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show (n + i).toNat = n.toNat + i.toNat by omega]

end GaudisCrypt.EC
