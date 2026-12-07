import GaudisCrypt.Examples.SHA3.Impl.Keccak_1600_corr
import GaudisCrypt.Logic.ECTransProc

/-!
# The Jasmin sponge computes the sponge of the security proof

The two halves of the implementation proof composed (this file has no EasyCrypt counterpart):
`Spec1600.spec_correct` (`Sponge(P).f ~ Spec.f`) and `Keccak_1600_corr.spec_correct`
(`Spec.f ~ M.__keccak_1600`) give, by transitivity through the byte-level specification,

    equiv[ Sponge(P).f ~ M.__keccak_1600 : … ==>
      Glob.mem{2} = stores8 mem (to_uint out_) (bits2w8L res{1}) ]

The Jasmin code is called on a message of whole bytes in memory, with the at most five further
bits `mbits` (the domain suffix) and the first padding bit in its trail byte; the sponge is
called on the bits of that message followed by `mbits`, for eight times as many bits as the
code writes bytes.  The memory at the output pointer then holds the bytes of the sponge's result.

`Sponge` is the module of `Examples/SHA3/Sponge.lean`, the one the indifferentiability theorem
is about.  The hypotheses are those of the two halves: the permutation `P` of the sponge and
the Jasmin `M.__keccak_f1600_ref` both compute `sponge_permutation`.
-/

namespace GaudisCrypt.SHA3.Impl.Correctness

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin Keccak_1600_ref JWordList Sponge1600
open EclibExtra Common Keccak_1600_corr
open Spec1600 hiding state
open GaudisCrypt.SHA3.Sponge

/-- The trail byte of at most five bits and the first padding bit is below `64`. -/
theorem to_uint_trail_byte_lt (mbits : List Bool) (h : size mbits < 6) :
    W8.to_uint (Spec1600.trail_byte mbits) < 64 := by
  have hs := size_ge0 mbits
  have e1 : size [true] = 1 := rfl
  have hlt : (Spec1600.trail_byte mbits).toNat < 2 ^ 6 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [BitVec.testBit_toNat, Spec1600.trail_byte, getLsbD_bits2w,
      nth_out _ _ _ (by rw [size_cat]; omega), Bool.and_false]
  unfold W8.to_uint
  omega

section

variable [SLCommon.Params] [BlockSponge.Params] [Sponge1600.Params] [SpongePermutation]

/-- **The Jasmin sponge computes the sponge of the security proof** (see the file's
docstring). -/
theorem keccak_1600_correct : ∀ (IdealizedPerm <: DPRIMITIVE {}),
    (∀ st : Spec1600.state, phoare[ IdealizedPerm.f (x) : match_state §x st ==>
      match_state §res (sponge_permutation st) ] = 1) →
    (∀ (mem : global_mem_t) (st : Spec1600.state),
      phoare[ M.__keccak_f1600_ref (state) : §state = st ∧ §Glob.mem = mem ==>
        §Glob.mem = mem ∧ §res = sponge_permutation st ] = 1) →
    ∀ (mbits : List Bool) (mem : global_mem_t) (out_ : W64.t),
    equiv[ Sponge(IdealizedPerm).f (x) ~
        M.__keccak_1600 (s_out, s_outlen, in_0, inlen, s_trail_byte, rate) :
      §Glob.mem{2} = mem ∧ inv_ptr §in_0{2} §inlen{2} §s_out{2} §s_outlen{2} ∧
        §x{1} = (w8L2bits (memread mem (W64.to_uint §in_0{2}) (W64.to_uint §inlen{2})) ++ mbits,
          8 * W64.to_uint §s_outlen{2}) ∧
        §s_out{2} = out_ ∧ size mbits < 6 ∧
        W64.to_uint §s_trail_byte{2} = W8.to_uint (Spec1600.trail_byte mbits) ∧
        W64.to_uint §rate{2} = rate8
      ==> §Glob.mem{2} = stores8 mem (W64.to_uint out_) (bits2w8L §res{1}) ] := by
  intro IdealizedPerm _ perm_correct permutation_instantiation mbits mem out_
  refine prhlProc_trans_ec ?hP ?hQ (Spec1600.spec_correct IdealizedPerm perm_correct mbits)
    (spec_correct permutation_instantiation mem out_)
  · rintro a₁ g₁ ⟨s_out, s_outlen, in_0, inlen, s_trail_byte, rate⟩ g₂ h
    obtain ⟨hmem, hptr, hx, hout, hmb, htb, hrate⟩ :
        Glob.mem.get g₂ = mem ∧ inv_ptr in_0 inlen s_out s_outlen ∧
          a₁ = (w8L2bits (memread mem (W64.to_uint in_0) (W64.to_uint inlen)) ++ mbits,
            8 * W64.to_uint s_outlen) ∧
          s_out = out_ ∧ size mbits < 6 ∧
          W64.to_uint s_trail_byte = W8.to_uint (Spec1600.trail_byte mbits) ∧
          W64.to_uint rate = rate8 := h
    have hlt : W64.to_uint s_trail_byte < 64 := by
      rw [htb]; exact to_uint_trail_byte_lt mbits hmb
    exact ⟨(Spec1600.trail_byte mbits, memread mem (W64.to_uint in_0) (W64.to_uint inlen),
      W64.to_uint s_outlen), g₂, ⟨hx, rfl, hmb⟩, hmem, hptr, rfl, hout, rfl, hlt, htb.symm,
      hrate⟩
  · intro r₁ g₁ r g r₂ g₂ (h₁ : r₁ = w8L2bits r)
      (h₂ : Glob.mem.get g₂ = stores8 mem (W64.to_uint out_) r)
    change Glob.mem.get g₂ = stores8 mem (W64.to_uint out_) (bits2w8L r₁)
    rw [h₁, w8L2bitsK]
    exact h₂

end

end GaudisCrypt.SHA3.Impl.Correctness
