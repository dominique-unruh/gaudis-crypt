import GaudisCrypt.Lib.EC.ListMkseq

/-!
# Additions to EasyCrypt's library (EasyCrypt `proof/impl/EclibExtra.ec`), first slice

The list lemmas that the SHA-3 implementation proofs add to EasyCrypt's `List`, under the same
names, ported as the proofs need them.

Not ported yet: `chunkfill` and its lemmas (the definitions of `JWordList.lean` that use it in
EasyCrypt are stated here by their elements, see there), the lemmas on `drop`, `behead`, `chunk`,
`map2`.
-/

namespace GaudisCrypt.SHA3.Impl.Jasmin.EclibExtra

open GaudisCrypt.EC

variable {α : Type*}

/-- `lemma take_mkseq`. -/
theorem take_mkseq (n : ℤ) (f : ℤ → α) (k : ℤ) (_hn : 0 ≤ n) :
    take n (mkseq f k) = mkseq f (min n k) := by
  unfold take mkseq iota_
  rw [← List.map_take, ← List.map_take, List.take_range]
  congr 3
  omega

/-- `lemma take_take`. -/
theorem take_take (n1 n2 : ℤ) (l : List α) : take n1 (take n2 l) = take (min n1 n2) l := by
  unfold take
  rw [List.take_take]
  congr 1
  omega

/-- `lemma nth_nseq_dflt`. -/
theorem nth_nseq_dflt (d : α) (n i : ℤ) : nth d (nseq n d) i = d := by
  by_cases h : 0 ≤ i ∧ i < n
  · exact nth_nseq d n d i h
  · exact nth_out _ _ _ (by rw [size_nseq]; omega)

/-- A list of positive size is not empty. -/
theorem isEmpty_eq_false_of_size (l : List α) (h : 0 < size l) : l.isEmpty = false := by
  cases l with
  | nil => simp [size] at h
  | cons => rfl

end GaudisCrypt.SHA3.Impl.Jasmin.EclibExtra
