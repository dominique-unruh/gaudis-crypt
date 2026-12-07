import GaudisCrypt.Lib.EC.BitWordRing
import GaudisCrypt.Lib.EC.ListMkseq

/-!
# Bit words by their bits

`mkword s` read bit by bit (`nth false s i`): two words are equal, or one is the exclusive or of
two others, when their bit lists say so below the length.  This is what EasyCrypt's `wordP` and
`offunifE`/`getE` give; the SHA-3 implementation proofs compare blocks this way.
-/

namespace GaudisCrypt.EC.BitWord

variable {n : ℤ}

/-- A bit of `mkword s`. -/
theorem get_mkword (s : List Bool) (i : Fin n.toNat) :
    (mkword s : word n).get i = nth false s (i : ℕ) := by
  rw [mkword, List.Vector.get_ofFn]
  simp [nth]

/-- Words of bit lists that agree below the length are equal. -/
theorem mkword_ext (a b : List Bool)
    (h : ∀ i, 0 ≤ i → i < n → nth false a i = nth false b i) :
    (mkword a : word n) = mkword b := by
  apply List.Vector.ext
  intro i
  rw [get_mkword, get_mkword]
  exact h _ (Int.natCast_nonneg _) (by have := i.isLt; omega)

/-- The exclusive or of two words, bit by bit (EasyCrypt's `mkblock_xor`, without its
conditions on the sizes). -/
theorem mkword_xor (a b c : List Bool)
    (h : ∀ i, 0 ≤ i → i < n → nth false c i = xor (nth false a i) (nth false b i)) :
    (mkword a : word n) +^ mkword b = mkword c := by
  apply List.Vector.ext
  intro i
  rw [xorwE, get_mkword, get_mkword, get_mkword]
  exact (h _ (Int.natCast_nonneg _) (by have := i.isLt; omega)).symm

end GaudisCrypt.EC.BitWord
