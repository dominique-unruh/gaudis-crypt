import GaudisCrypt.Examples.Aeneas.SymCrypt.Shake256Sponge

/-!
# All of FIPS 202: SymCrypt's Rust hashes at every rate

`Sha3Sponge.lean` and `Shake256Sponge.lean` are about SHA3-256 and SHAKE256.  The Rust code is
generic in the rate `B` (in bytes) and, for the hashes, in the digest size `R`; so are
SymCrypt's theorems about it, and so are `SpongeFun.sponge_f_fun` and
`SpongeBridge.spongeFun_eq_SPONGE`.  This file states the result once for each of the two
families:

* `rust_sha3_sponge`: `OneShotSha3::hash` at any rate `B` and any digest size `R` computes
  `Sponge(P).f` on the message's bits followed by `01`, for `8 * R` bits, at the rate `8 * B`
  and the capacity `1600 - 8 * B`;
* `rust_shake_sponge`: `OneShotShake::xof` at any rate `B`, for any buffer, with the suffix
  `1111`.

The six functions of the standard are the instances `(B, R) = (144, 28)`, `(136, 32)`,
`(104, 48)`, `(72, 64)` for SHA3-224, -256, -384, -512, and `B = 168`, `136` for SHAKE128,
SHAKE256 (the examples at the end check that their rates are rates of the sponge).

`B` is a rate when `0 < B`, `8 * B < 1600` and `8 ∣ B`: SymCrypt's condition `h_rate`, which
the Rust code's lane-wise absorption needs.
-/

namespace GaudisCrypt.Examples.SymCryptSha3

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3 GaudisCrypt.SHA3.Common GaudisCrypt.SHA3.Sponge
open GaudisCrypt.SHA3.SpongeFun
open Aeneas Aeneas.Std Result
open symcrust symcrust.sha3.sha3_impl symcrust.sha3.sha3_variants symcrust.sha3.shake_variants
open scoped Spec.Notations
open scoped Spec.SHA3

/-- SymCrypt's condition on a rate of `B` bytes. -/
def IsRate (B : ℕ) : Prop := 0 < B ∧ 8 * B < Spec.SHA3.b ∧ B % 8 = 0

theorem IsRate.bits {B : ℕ} (h : IsRate B) : 0 < 8 * B ∧ 8 * B < 1600 :=
  ⟨by have := h.1; omega, h.2.1⟩

/-- The sponge of FIPS 202 over Keccak-f at the rate of `B` bytes, on the bits of `data`
followed by `suffix`, for `m` bytes of output. -/
def keccakBytes {B : ℕ} (hB : IsRate B) {s : ℕ} (suffix : Vector Bool s) (data : List U8)
    (m : ℕ) : List (BitVec 8) :=
  (Spec.bitsToBytes (Spec.SHA3.SPONGE Spec.SHA3.KECCAK_f (8 * B)
    (Vector.append (Spec.bytesToBits (specBytes data)) suffix) (8 * m) hB.bits
    (le_of_lt hB.bits.2))).toList

/-- SymCrypt's bridge `code_toSpec`, at the ghost state of a one-shot function: the bytes the
code produces are those of the sponge of FIPS 202, for any rate, any suffix of fewer than
seven bits with its padding byte, and any output length. -/
theorem extractOutput_keccakBytes {B : ℕ} (hB : IsRate B) {s : ℕ} (suffix : Vector Bool s)
    (hs : s + 1 ≤ 8) (hsmall : s + 1 < 8) (padVal : U8)
    (hpad : padVal = encodePadVal suffix hs) (data : List U8) (m : ℕ) :
    ((extractOutput ((GhostState.init B padVal hB).append data false) m).map (·.bv)).toList =
      keccakBytes hB suffix data m := by
  let msg : Vector U8 data.length := ⟨data.toArray, by simp⟩
  have hbits : bytesU8ToBits msg = Spec.bytesToBits (specBytes data) := by
    unfold bytesU8ToBits
    congr 1
    apply Vector.ext
    intro i hi
    simp [msg, specBytes]
  have hcode := code_toSpec msg suffix B m hs hsmall ⟨hB.1, hB.2.1⟩
  rw [hbits] at hcode
  have h := congrArg Spec.bitsToBytes hcode
  unfold bytesU8ToBits at h
  rw [Spec.bitsToBytes_bytesToBits] at h
  unfold extractOutput
  simp only [GhostState.append, GhostState.init, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.length_nil]
  unfold squeezeAfter
  rw [hpad, keccakBytes]
  exact congrArg Vector.toList h

/-- The padding byte of the hashes: the suffix `01` and the first bit of the padding. -/
theorem sha3_padding : SHA3_PADDING_VALUE = encodePadVal Spec.SHA3.hashSuffix (by decide) := by
  -- (SymCrypt's step, as in its proofs: `decide` does not reduce the byte)
  unfold SHA3_PADDING_VALUE encodePadVal Spec.SHA3.hashSuffix; native_decide

/-- The padding byte of the extendable-output functions: the suffix `1111` and the first bit of
the padding. -/
theorem shake_padding :
    SHAKE_PADDING_VALUE = encodePadVal Spec.SHA3.xofSuffix (by decide) := by
  unfold SHAKE_PADDING_VALUE encodePadVal Spec.SHA3.xofSuffix; native_decide

/-! ## The Rust functions -/

/-- **A Rust hash of the SHA-3 family as a function**: the bytes `OneShotSha3::hash` returns
at the rate of `B` bytes and the digest size `R`. -/
noncomputable def rustSha3 (B : U32) (R : Usize) (data : Slice U8) : List (BitVec 8) :=
  match OneShotSha3.Insts.SymcrustHashOneShotHash.hash (RESULT_SIZE := R) B data
    (Array.repeat R 0#u8) with
  | ok r => r.val.map (·.bv)
  | _ => []

/-- The Rust hash does not fail and returns the bytes of the sponge of FIPS 202 with the suffix
`01`. -/
theorem rustSha3_eq (B : U32) (R : Usize) (hB : IsRate B.val) (data : Slice U8) :
    rustSha3 B R data = keccakBytes hB Spec.SHA3.hashSuffix data.val R.val := by
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists
    (OneShotSha3.hash.spec (R := R) B data (Array.repeat R 0#u8) hB)
  rw [rustSha3, hr]
  simp only [h]
  rw [← extractOutput_keccakBytes hB Spec.SHA3.hashSuffix (by decide) (by decide) _
    sha3_padding, Vector.toList_map]

/-- **A Rust extendable-output function of the SHA-3 family as a function**: the bytes
`OneShotShake::xof` writes into the buffer `out` at the rate of `B` bytes. -/
noncomputable def rustShake (B : U32) (data out : Slice U8) : List (BitVec 8) :=
  match OneShotShake.Insts.SymcrustHashOneShotXof.xof 0#usize B data out with
  | ok r => r.val.map (·.bv)
  | _ => []

/-- The Rust function does not fail and fills the buffer with the bytes of the sponge of
FIPS 202 with the suffix `1111`. -/
theorem rustShake_eq (B : U32) (hB : IsRate B.val) (data out : Slice U8) :
    rustShake B data out = keccakBytes hB Spec.SHA3.xofSuffix data.val out.length := by
  obtain ⟨r, hr, -, h⟩ := WP.spec_imp_exists (OneShotShake.xof.spec 0#usize B data out hB)
  rw [rustShake, hr]
  simp only [h]
  rw [← extractOutput_keccakBytes hB Spec.SHA3.xofSuffix (by decide) (by decide) _
    shake_padding, Vector.toList_map]

/-! ## The sponge of the security proof -/

section
variable [SLCommon.Params] [BlockSponge.Params]

omit [BlockSponge.Params] in
/-- The pure statement for both families: the sponge function of the security proof over
Keccak-f, at the rate `8 * B`, is the sponge of FIPS 202 in bytes. -/
theorem spongeFun_keccakBytes {B : ℕ} (hB : IsRate B) (hR : r = 8 * (B : ℤ))
    (hC : c = 1600 - 8 * (B : ℤ)) {s : ℕ} (suffix : Vector Bool s) (data : List U8) (m : ℕ) :
    spongeFun (onState Spec.SHA3.KECCAK_f)
        (bytesBits (data.map (·.bv)) ++ suffix.toList, 8 * (m : ℤ)) =
      bytesBits (keccakBytes hB suffix data m) := by
  have h := spongeFun_eq_SPONGE (R := 8 * B) (by rw [hR]; push_cast; rfl)
    (by rw [hC]; push_cast; rfl) hB.bits Spec.SHA3.KECCAK_f
    (Vector.append (Spec.bytesToBits (specBytes data)) suffix) (8 * m)
  rw [keccakBytes, bytesBits_toList, Spec.bytesToBits_bitsToBytes, bytesBits_map_bv]
  have hl : (Vector.append (Spec.bytesToBits (specBytes data)) suffix).toList =
      (Spec.bytesToBits (specBytes data)).toList ++ suffix.toList := by
    change (Spec.bytesToBits (specBytes data) ++ suffix).toList = _
    simp only [Vector.toList_append]
  rw [hl] at h
  push_cast at h
  exact h

/-- **Every hash of the SHA-3 family, as SymCrypt's Rust code computes it, is the sponge of
the security proof over Keccak-f**: at the rate of `B` bytes and for a digest of `R` bytes,
`Sponge(P).f` on the bits of the message followed by `01`, asked for `8 * R` bits, returns the
bits of the Rust function's digest, for every primitive `P` that computes Keccak-f. -/
theorem rust_sha3_sponge (B : U32) (R : Usize) (hB : IsRate B.val) (hR : r = 8 * (B.val : ℤ))
    (hC : c = 1600 - 8 * (B.val : ℤ)) : ∀ (P <: DPRIMITIVE {}),
    (∀ st, phoare[ P.f (x) : §x = st ==> §res = onState Spec.SHA3.KECCAK_f st ] = 1) →
    ∀ data : Slice U8,
    phoare[ Sponge(P).f (x) :
      §x = (bytesBits (data.val.map (·.bv)) ++ [false, true], 8 * (R.val : ℤ)) ==>
      §res = bytesBits (rustSha3 B R data) ] = 1 := by
  intro P _ hP data
  have h := sponge_f_fun (onState Spec.SHA3.KECCAK_f) P hP
    (bytesBits (data.val.map (·.bv)) ++ [false, true]) (8 * (R.val : ℤ))
  have e := spongeFun_keccakBytes hB hR hC Spec.SHA3.hashSuffix data.val R.val
  rw [← rustSha3_eq B R hB data] at e
  rw [show Spec.SHA3.hashSuffix.toList = [false, true] from rfl] at e
  rw [e] at h
  exact h

/-- **Every extendable-output function of the SHA-3 family, as SymCrypt's Rust code computes
it, is the sponge of the security proof over Keccak-f**: at the rate of `B` bytes,
`Sponge(P).f` on the bits of the message followed by `1111`, asked for as many bits as the
buffer `out` has, returns the bits the Rust function writes into `out`. -/
theorem rust_shake_sponge (B : U32) (hB : IsRate B.val) (hR : r = 8 * (B.val : ℤ))
    (hC : c = 1600 - 8 * (B.val : ℤ)) : ∀ (P <: DPRIMITIVE {}),
    (∀ st, phoare[ P.f (x) : §x = st ==> §res = onState Spec.SHA3.KECCAK_f st ] = 1) →
    ∀ data out : Slice U8,
    phoare[ Sponge(P).f (x) :
      §x = (bytesBits (data.val.map (·.bv)) ++ [true, true, true, true],
        8 * (out.length : ℤ)) ==>
      §res = bytesBits (rustShake B data out) ] = 1 := by
  intro P _ hP data out
  have h := sponge_f_fun (onState Spec.SHA3.KECCAK_f) P hP
    (bytesBits (data.val.map (·.bv)) ++ [true, true, true, true]) (8 * (out.length : ℤ))
  have e := spongeFun_keccakBytes hB hR hC Spec.SHA3.xofSuffix data.val out.length
  rw [← rustShake_eq B hB data out] at e
  rw [show Spec.SHA3.xofSuffix.toList = [true, true, true, true] from rfl] at e
  rw [e] at h
  exact h

end

/-! ## The six functions of FIPS 202

Their rates, in bytes, are rates of the sponge: the theorems above apply to each. -/

example : IsRate (144#u32 : U32).val := by simp [IsRate, Spec.SHA3.b]  -- SHA3-224
example : IsRate (136#u32 : U32).val := by simp [IsRate, Spec.SHA3.b]  -- SHA3-256, SHAKE256
example : IsRate (104#u32 : U32).val := by simp [IsRate, Spec.SHA3.b]  -- SHA3-384
example : IsRate (72#u32 : U32).val := by simp [IsRate, Spec.SHA3.b]   -- SHA3-512
example : IsRate (168#u32 : U32).val := by simp [IsRate, Spec.SHA3.b]  -- SHAKE128

end GaudisCrypt.Examples.SymCryptSha3
