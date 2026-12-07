import GaudisCrypt.Examples.Jasmin.Ex3
import GaudisCrypt.Lib.Jasmin.JTactics

/-!
# Multi-limb numbers as arrays: the loops of `ex3.jazz`

`Ex3.lean` is the output of `jasmin2ec --gaudi ex3.jazz -o Ex3.lean`, unmodified.  A loop over
the limbs is `hoare_while` with its invariant; what is left is closed by `smt_close` with the
read-after-write lemma of the array theory (`BArray32.get64_set64`).

The loop whose counter is a register (`bn_set0_while`) is proven by hand: the facts about a
64-bit counter (`i + 1` does not wrap below the bound, the unsigned comparison) are not yet
lemmas of the library.
-/

namespace Ex3

open GaudisCrypt GaudisCrypt.Jasmin

/-- `bn_set0`: every limb of the result is zero. -/
theorem bn_set0_spec :
    hoare[ M.bn_set0 (a) : True ==> ∀ j, 0 ≤ j → j < 4 → BArray32.get64 §res j = 0 ] := by
  hoare_proc
  hoare_while (0 ≤ §i ∧ §i ≤ 4 ∧ ∀ j, 0 ≤ j → j < §i → BArray32.get64 §a j = 0)
  · hoare_auto
    smt_close [BArray32.get64_set64]
  hoare_auto
  smt_close

/-- `bn_copy`: the limbs of the result are those of the argument. -/
theorem bn_copy_spec (a0 : BArray32.t) :
    hoare[ M.bn_copy (a) : §a = a0 ==>
      ∀ j, 0 ≤ j → j < 4 → BArray32.get64 §res j = BArray32.get64 a0 j ] := by
  hoare_proc
  hoare_while (§a = a0 ∧ 0 ≤ §i ∧ §i ≤ 4 ∧
    ∀ j, 0 ≤ j → j < §i → BArray32.get64 §r j = BArray32.get64 a0 j)
  · hoare_auto
    smt_close [BArray32.get64_set64]
  hoare_auto
  smt_close

/-- `bn_set0_while`: the same with a counter in a register. -/
theorem bn_set0_while_spec :
    hoare[ M.bn_set0_while (a) : True ==>
      ∀ j, 0 ≤ j → j < 4 → BArray32.get64 §res j = 0 ] := by
  hoare_proc
  hoare_while (§i ≤ 4 ∧ ∀ j, 0 ≤ j → j < W64.to_uint §i → BArray32.get64 §a j = 0)
  · hoare_auto
    rintro i a ⟨⟨h4, hinv⟩, hlt⟩
    have hlt' : i < 4 := by simpa [BitVec.ult_iff_lt] using hlt
    have hi : W64.to_uint (i + W64.of_int 1) = W64.to_uint i + 1 := by
      simp only [W64.to_uint]; bv_omega
    have h0 : 0 ≤ W64.to_uint i := by simp [W64.to_uint]
    have h3 : W64.to_uint i < 4 := by simp only [W64.to_uint]; bv_omega
    refine ⟨by bv_omega, fun j hj0 hj => ?_⟩
    rw [BArray32.get64_set64 _ _ _ _ h0 (by omega)]
    split_ifs
    · rfl
    · exact hinv j hj0 (by omega)
  hoare_auto
  intro a
  refine ⟨fun j h0 h => by simp [W64.to_uint] at h; omega,
    fun τ ⟨h4, hinv⟩ hlt j hj0 hj => ?_⟩
  refine hinv j hj0 ?_
  have hge : ¬ ((localVarLens "i" W64.t).get τ).toNat < 4 := by
    simpa [JWord.ult, BitVec.ult] using hlt
  simp only [W64.to_uint]; omega

end Ex3
