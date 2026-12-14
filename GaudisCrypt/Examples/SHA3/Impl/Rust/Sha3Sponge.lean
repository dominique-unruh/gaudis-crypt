import GaudisCrypt.Examples.SHA3.Impl.Rust.Sha3Rust
import GaudisCrypt.Examples.SHA3.Impl.Rust.SpongeBridge
import GaudisCrypt.Logic.ModuleFootprint

/-!
# SymCrypt's Rust SHA3-256 computes the sponge of the security proof

The final statement of the Rust route, the counterpart of
`Impl/Jasmin/Correctness.keccak_1600_sponge` for the Jasmin code:

    phoare[ Sponge(P).f (x) :
      §x = (bytesBits (bytes of data) ++ [false, true], 256) ==>
      §res = bytesBits (rustSha3_256 data) ] = 1

for every primitive `P` whose `f` computes Keccak-f on states.  `Sponge` is the module of
`Examples/SHA3/Sponge.lean`, the one the indifferentiability theorem is about, at the rate 1088
and the capacity 512; `rustSha3_256 data` is what the Rust function returns, as Aeneas extracts
it; `[false, true]` is the domain suffix `01` of SHA-3.

Three steps meet in pure functions:

1. `Sha3Rust.rustSha3_256_eq` (SymCrypt's proofs): the Rust code, a computation in Aeneas's
   `Result` monad, returns the bytes of `Spec.SHA3.sha3_256`, a pure function.
2. `SpongeFun.sponge_f_fun` (Gaudí's program logic): `Sponge(P).f` returns `spongeFun p`, a
   pure function, when `P.f` computes `p`.
3. `SpongeBridge.spongeFun_eq_SPONGE` (no program logic): the two functions agree.

As for the Jasmin code, this is functional correctness.  The indifferentiability theorem is
about `Sponge(Perm)` for a random permutation `Perm`; the two meet in the functor `Sponge`,
under the modelling assumption that Keccak-f behaves as a random permutation.

What is trusted on the Rust side is SymCrypt's own list (its `README-VERIFIEDCRYPTO.md`): the
extraction by Charon and Aeneas, one axiom about the routine that wipes memory, and the uses of
`native_decide` in its proofs.
-/

namespace GaudisCrypt.Examples.SymCryptSha3

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3 GaudisCrypt.SHA3.Common GaudisCrypt.SHA3.Sponge
open GaudisCrypt.SHA3.SpongeFun
open Aeneas Aeneas.Std
open scoped Spec.Notations
open scoped Spec.SHA3

/-- The bits of a list of bytes, each byte from its least significant bit (FIPS 202, B.1). -/
def bytesBits (l : List (BitVec 8)) : List Bool :=
  (Spec.bytesToBits (⟨l.toArray, rfl⟩ : Spec.𝔹 l.length)).toList

theorem bytesBits_toList {n : ℕ} (V : Spec.𝔹 n) :
    bytesBits V.toList = (Spec.bytesToBits V).toList := by
  rcases V with ⟨⟨l⟩, rfl⟩
  rfl

theorem bytesBits_map_bv (l : List U8) :
    bytesBits (l.map (·.bv)) = (Spec.bytesToBits (specBytes l)).toList := by
  rw [← bytesBits_toList]
  rfl

/-- The digest of the Rust function, in bits, is the bit-level SHA3-256 of FIPS 202. -/
theorem bytesBits_rustSha3_256 (data : Slice U8) :
    bytesBits (rustSha3_256 data) =
      (Spec.SHA3.SHA3_256 (Spec.bytesToBits (specBytes data.val))).toList := by
  rw [rustSha3_256_eq, sha3_256, bytesBits_toList, Spec.SHA3.sha3_256,
    Spec.bytesToBits_bitsToBytes]

section
variable [SLCommon.Params] [BlockSponge.Params]

omit [BlockSponge.Params] in
/-- The pure statement: the sponge function of the security proof over Keccak-f, on the bits of
the message followed by the suffix `01`, for 256 bits, is the digest of the Rust function. -/
theorem spongeFun_rustSha3_256 (hR : r = 1088) (hC : c = 512) (data : Slice U8) :
    spongeFun (onState Spec.SHA3.KECCAK_f)
        (bytesBits (data.val.map (·.bv)) ++ [false, true], 256) =
      bytesBits (rustSha3_256 data) := by
  have h := spongeFun_eq_SPONGE (R := 1088) (by rw [hR]; rfl) (by rw [hC]; rfl)
    (by decide) Spec.SHA3.KECCAK_f
    (Vector.append (Spec.bytesToBits (specBytes data.val)) Spec.SHA3.hashSuffix) 256
  rw [bytesBits_rustSha3_256, bytesBits_map_bv]
  have hl : (Vector.append (Spec.bytesToBits (specBytes data.val)) Spec.SHA3.hashSuffix).toList =
      (Spec.bytesToBits (specBytes data.val)).toList ++ [false, true] := by
    change (Spec.bytesToBits (specBytes data.val) ++ #v[false, true]).toList = _
    simp only [Vector.toList_append]
    rfl
  rw [hl] at h
  exact h

/-- **SymCrypt's Rust SHA3-256 computes the sponge of the security proof over Keccak-f**: for
every primitive `P` whose `f` computes Keccak-f on states, `Sponge(P).f` on the bits of the
message followed by the domain suffix `01`, asked for 256 bits, returns the bits of the digest
the Rust function returns (see the file's docstring). -/
theorem rust_sha3_256_sponge (hR : r = 1088) (hC : c = 512) : ∀ (P <: DPRIMITIVE {}),
    (∀ st, phoare[ P.f (x) : §x = st ==> §res = onState Spec.SHA3.KECCAK_f st ] = 1) →
    ∀ data : Slice U8,
    phoare[ Sponge(P).f (x) :
      §x = (bytesBits (data.val.map (·.bv)) ++ [false, true], 256) ==>
      §res = bytesBits (rustSha3_256 data) ] = 1 := by
  intro P _ hP data
  have h := sponge_f_fun (onState Spec.SHA3.KECCAK_f) P hP
    (bytesBits (data.val.map (·.bv)) ++ [false, true]) 256
  rw [spongeFun_rustSha3_256 hR hC data] at h
  exact h

/-! ## The statement is not empty

The theorem above is about every primitive that computes Keccak-f.  There is one: the module
`KeccakPrim` below, without variables, returns Keccak-f of its argument.  And the two
hypotheses on the parameters hold for the rate and the capacity of SHA3-256. -/

/-- Keccak-f on states, behind a name the tactics do not unfold. -/
@[irreducible] def keccakState : block × capacity → block × capacity :=
  onState Spec.SHA3.KECCAK_f

omit [BlockSponge.Params] in
theorem keccakState_eq : (keccakState : block × capacity → block × capacity) =
    onState Spec.SHA3.KECCAK_f := by
  unfold keccakState; rfl

-- The primitive that computes Keccak-f on states: a module without variables.  (`fi` is an
-- inverse of `f`; the sponge does not call it.)
module KeccakPrim : DPRIMITIVE {
  proc f (x : block × capacity) : (block × capacity) {
    return keccakState $x
  };
  proc fi (x : block × capacity) : (block × capacity) {
    return Function.invFun keccakState $x
  };
}

/-- **The sponge of the security proof over Keccak-f computes what the Rust function
computes**: `rust_sha3_256_sponge` at the primitive `KeccakPrim`. -/
theorem rust_sha3_256_sponge_keccak (hR : r = 1088) (hC : c = 512) (data : Slice U8) :
    phoare[ Sponge(KeccakPrim).f (x) :
      §x = (bytesBits (data.val.map (·.bv)) ++ [false, true], 256) ==>
      §res = bytesBits (rustSha3_256 data) ] = 1 := by
  refine @rust_sha3_256_sponge _ _ hR hC KeccakPrim
    (Module.Declared.mk (by fp_finite) (by fp_disjoint)) ?_ data
  intro st
  rw [← keccakState_eq]
  phoare_proc
  phoare_auto
  rintro x rfl
  rfl

end

/-- The hypotheses on the parameters hold at the rate 1088 and the capacity 512 of SHA3-256
(the parameters of `Realization.lean`). -/
example : ∃ p : SLCommon.Params, @r p.toParams = 1088 ∧ @c p.toParams = 512 :=
  ⟨{ toParams := ⟨1088, 512, by norm_num, by norm_num⟩, max_size := 2 ^ 64,
     max_ge0 := by norm_num }, rfl, rfl⟩

end GaudisCrypt.Examples.SymCryptSha3
