import Symcrust.Properties.SHA3.StatefulXof
import GaudisCrypt.Examples.Aeneas.SymCrypt.Sha3Sponge

/-!
# SymCrypt's Rust SHAKE256 computes the sponge of the security proof

The statement of `Sha3Sponge.lean` for the extendable-output function SHAKE256, for every
output length:

    phoare[ Sponge(P).f (x) :
      §x = (bytesBits (bytes of data) ++ [true, true, true, true], 8 * out.length) ==>
      §res = bytesBits (rustShake256 data out) ] = 1

`rustShake256 data out` is what the Rust function `OneShotShake::xof` writes into the buffer
`out`, at the rate of 136 bytes; `[true, true, true, true]` is the domain suffix `1111`.  The
sponge is asked for as many bits as the buffer has, so for a long buffer its squeezing loop
runs many times, with a call of the primitive between two blocks; SHA3-256 stops in the first
block.

The steps are those of SHA3-256: SymCrypt's theorem about the code and its bridge to FIPS 202
(`xof_spec`; the bridge `shake256_extractOutput` is SymCrypt's proof for ML-KEM's use of
SHAKE256, restated here for the one-shot function), then `SpongeFun.sponge_f_fun` and
`SpongeBridge.spongeFun_eq_SPONGE`, which hold for every rate and every length.
-/

namespace GaudisCrypt.Examples.SymCryptSha3

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3 GaudisCrypt.SHA3.Common GaudisCrypt.SHA3.Sponge
open GaudisCrypt.SHA3.SpongeFun
open Aeneas Aeneas.Std Result
open symcrust symcrust.sha3.sha3_impl symcrust.sha3.sha3_variants symcrust.sha3.shake_variants
open scoped Spec.Notations
open scoped Spec.SHA3

/-- **SHAKE256 of FIPS 202** on lists of bytes, for `m` bytes of output: SymCrypt's
`Spec.SHA3.shake256`. -/
def shake256 (data : List U8) (m : ℕ) : List (BitVec 8) :=
  (Spec.SHA3.shake256 (specBytes data) m).toList

/-- SymCrypt's bridge from the bytes the code produces to the specification of SHAKE256, at
the ghost state of the one-shot function (the proof of `mlkem.hash.shake256_extractOutput`). -/
theorem extractOutput_shake256 (data : List U8) (m : ℕ) :
    (extractOutput ((GhostState.init (136#u32 : U32).val SHAKE_PADDING_VALUE rate_ok).append
      data false) m).map (·.bv) = Spec.SHA3.shake256 (specBytes data) m := by
  have hs : (4 : Nat) + 1 ≤ 8 := by decide
  have hsmall : (4 : Nat) + 1 < 8 := by decide
  have hr : (0 : Nat) < 136 ∧ 8 * 136 < Spec.SHA3.b := by decide
  have hpad : (31#u8 : U8) = encodePadVal Spec.SHA3.xofSuffix hs := by
    -- (SymCrypt's step, as in its proof: `decide` does not reduce the byte)
    unfold encodePadVal Spec.SHA3.xofSuffix; native_decide
  let msg : Vector U8 data.length := ⟨data.toArray, by simp⟩
  have hbits : bytesU8ToBits msg = Spec.bytesToBits (specBytes data) := by
    unfold bytesU8ToBits
    congr 1
    apply Vector.ext
    intro i hi
    simp [msg, specBytes]
  have hcode := code_toSpec msg Spec.SHA3.xofSuffix 136 m hs hsmall hr
  rw [hbits] at hcode
  have h := congrArg Spec.bitsToBytes hcode
  unfold bytesU8ToBits at h
  rw [Spec.bitsToBytes_bytesToBits] at h
  unfold extractOutput
  simp only [GhostState.append, GhostState.init, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.length_nil, SHAKE_PADDING_VALUE]
  unfold squeezeAfter
  rw [hpad]
  unfold Spec.SHA3.shake256 Spec.SHA3.SHAKE256 Spec.SHA3.KECCAK
  simp only [show (1600 - 512 : Nat) = 8 * 136 from rfl]
  exact h

/-- The one-shot extendable-output function at the rate of SHAKE256 (136 bytes), in the form of
an Aeneas specification: it fills the buffer with the bytes of SHAKE256. -/
theorem xof_spec (R : Usize) (data out : Slice U8) :
    OneShotShake.Insts.SymcrustHashOneShotXof.xof R 136#u32 data out
    ⦃ r => r.val.map (·.bv) = shake256 data.val out.length ⦄ := by
  refine WP.spec_mono (OneShotShake.xof.spec R 136#u32 data out rate_ok) ?_
  rintro r ⟨-, hr⟩
  rw [hr, shake256, ← extractOutput_shake256 data.val, Vector.toList_map]

/-- **The Rust SHAKE256 as a function**: the bytes the extracted code writes into the buffer
`out` on `data` (the buffer's length is the output length; its contents do not matter). -/
noncomputable def rustShake256 (data out : Slice U8) : List (BitVec 8) :=
  match OneShotShake.Insts.SymcrustHashOneShotXof.xof 0#usize 136#u32 data out with
  | ok r => r.val.map (·.bv)
  | _ => []

/-- The Rust function is SHAKE256 of FIPS 202: it does not fail, and it returns the bytes of
`Spec.SHA3.shake256`. -/
theorem rustShake256_eq (data out : Slice U8) :
    rustShake256 data out = shake256 data.val out.length := by
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists (xof_spec 0#usize data out)
  rw [rustShake256, hr]
  exact h

/-- The output of the Rust function, in bits, is the bit-level SHAKE256 of FIPS 202. -/
theorem bytesBits_rustShake256 (data out : Slice U8) :
    bytesBits (rustShake256 data out) =
      (Spec.SHA3.SHAKE256 (Spec.bytesToBits (specBytes data.val))
        (8 * out.length)).toList := by
  rw [rustShake256_eq, shake256, bytesBits_toList, Spec.SHA3.shake256,
    Spec.bytesToBits_bitsToBytes]

section
variable [SLCommon.Params] [BlockSponge.Params]

omit [BlockSponge.Params] in
/-- The pure statement: the sponge function of the security proof over Keccak-f, on the bits of
the message followed by the suffix `1111`, for as many bits as the buffer has, is the output of
the Rust function. -/
theorem spongeFun_rustShake256 (hR : r = 1088) (hC : c = 512) (data out : Slice U8) :
    spongeFun (onState Spec.SHA3.KECCAK_f)
        (bytesBits (data.val.map (·.bv)) ++ [true, true, true, true],
          8 * (out.length : ℤ)) =
      bytesBits (rustShake256 data out) := by
  have h := spongeFun_eq_SPONGE (R := 1088) (by rw [hR]; rfl) (by rw [hC]; rfl)
    (by decide) Spec.SHA3.KECCAK_f
    (Vector.append (Spec.bytesToBits (specBytes data.val)) Spec.SHA3.xofSuffix)
    (8 * out.length)
  rw [bytesBits_rustShake256, bytesBits_map_bv]
  have hl : (Vector.append (Spec.bytesToBits (specBytes data.val)) Spec.SHA3.xofSuffix).toList =
      (Spec.bytesToBits (specBytes data.val)).toList ++ [true, true, true, true] := by
    change (Spec.bytesToBits (specBytes data.val) ++ #v[true, true, true, true]).toList = _
    simp only [Vector.toList_append]
    rfl
  rw [hl] at h
  push_cast at h
  exact h

/-- **SymCrypt's Rust SHAKE256 computes the sponge of the security proof over Keccak-f**, for
every output length: for every primitive `P` whose `f` computes Keccak-f on states,
`Sponge(P).f` on the bits of the message followed by the domain suffix `1111`, asked for as
many bits as the buffer `out` has, returns the bits that the Rust function writes into `out`. -/
theorem rust_shake256_sponge (hR : r = 1088) (hC : c = 512) : ∀ (P <: DPRIMITIVE {}),
    (∀ st, phoare[ P.f (x) : §x = st ==> §res = onState Spec.SHA3.KECCAK_f st ] = 1) →
    ∀ data out : Slice U8,
    phoare[ Sponge(P).f (x) :
      §x = (bytesBits (data.val.map (·.bv)) ++ [true, true, true, true],
        8 * (out.length : ℤ)) ==>
      §res = bytesBits (rustShake256 data out) ] = 1 := by
  intro P _ hP data out
  have h := sponge_f_fun (onState Spec.SHA3.KECCAK_f) P hP
    (bytesBits (data.val.map (·.bv)) ++ [true, true, true, true]) (8 * (out.length : ℤ))
  rw [spongeFun_rustShake256 hR hC data out] at h
  exact h

end

end GaudisCrypt.Examples.SymCryptSha3
