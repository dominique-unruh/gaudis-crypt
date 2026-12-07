import GaudisCrypt.Examples.SHA3.Impl.Keccak_1600_ref

/-!
# The byte-level specification of the sponge (EasyCrypt `proof/impl/Spec1600.ec`), first slice

The implementation proofs of the CCS 2019 SHA-3 development go through a specification `Spec`
over a state of 25 words, proven equivalent to the `Sponge` of the security proof on one side
(`spec_correct` of this file) and to the Jasmin code on the other
(`Keccak_1600_corr.lean`).  The port follows EasyCrypt's file; what is here so far is what the
first lemmas of `Keccak_1600_corr.lean` need.

Translation:
* `type state = W64.t Array25.t`, with the byte view `state200 : state -> WArray200.t` and its
  inverse `state25`.  Here the extracted code keeps the state as the byte array `BArray200.t`
  (the array model of today's `jasmin2ec`), read as words with `BArray200.get64` and as bytes
  with `BArray200.get8`, so `state` is that type and the two views are one.  The array theory
  `BArray200` is the one the extracted file declares (EasyCrypt's `Array25.ec` and
  `WArray200.ec` are files of their own, required by both).

Not ported yet: the bit/byte/block lemmas, `addstate`, the absorb and squeeze operators, the
module `Spec`, `spec_correct`.
-/

namespace GaudisCrypt.SHA3.Impl.Spec1600

open GaudisCrypt GaudisCrypt.Jasmin Keccak_1600_ref

/-- EasyCrypt's `type state = W64.t Array25.t` (see the file's docstring). -/
abbrev state := BArray200.t

/-- `op st0 : state = Array25.create W64.zero`. -/
def st0 : state := fun _ => 0

/-- `lemma st0E`, as a fact about a word of `st0` (EasyCrypt's is about `st0` as a whole). -/
theorem st0E (i : ℤ) : BArray200.get64 st0 i = 0 := by
  unfold BArray200.get64 BArray.getW
  have h : ∀ j : ℤ, BArray.get8 st0 j = 0 := by
    intro j; unfold BArray.get8 st0; split <;> rfl
  simp only [h]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp [JWord.getLsbD_ofBytes]

end GaudisCrypt.SHA3.Impl.Spec1600
