import Symcrust.Properties.SHA3.StatefulHash
import Symcrust.Properties.MLKEM.Hash

/-!
# SymCrypt's Rust SHA3-256 computes the function of FIPS 202

The Rust code is SymCrypt's (`SymCRust/src/sha3/`, Microsoft), extracted by Aeneas and proven
by its authors (the Lake package `symcrust`: `Symcrust.Code`, `Symcrust.Properties.SHA3`, the
specification `Spec.SHA3`).  This file states their result for the one-shot hash at the
parameters of SHA3-256, in one equation.

* The extracted function `OneShotSha3::hash` lives in Aeneas's `Result` monad (it can fail or
  diverge).  Their theorem `OneShotSha3.hash.spec` gives its result in an intermediate form
  (`extractOutput`), and `sha3_256_extractOutput` relates that form to the specification.
* `Spec.SHA3.sha3_256` is a pure function: the sponge construction `SPONGE` of FIPS 202 over
  the permutation `KECCAK_f`, on bit vectors.

`hash_eq`: on every input the Rust function returns, without failing, the bytes of
`Spec.SHA3.sha3_256`.  `sha3_256 data` is that function on lists of bytes; it is what the Gaudí
side talks about.
-/

namespace GaudisCrypt.Examples.SymCryptSha3

open Aeneas Aeneas.Std Result
open symcrust symcrust.sha3.sha3_impl symcrust.sha3.sha3_variants

/-- A list of Rust bytes as a byte vector of the specification. -/
def specBytes (l : List U8) : Spec.𝔹 l.length :=
  ⟨(l.map (·.bv)).toArray, by simp⟩

/-- **SHA3-256 of FIPS 202** on lists of bytes: SymCrypt's `Spec.SHA3.sha3_256`. -/
def sha3_256 (data : List U8) : List (BitVec 8) :=
  (Spec.SHA3.sha3_256 (specBytes data)).toList

theorem length_sha3_256 (data : List U8) : (sha3_256 data).length = 32 := by
  simp [sha3_256]

/-- The rate of SHA3-256, 136 bytes, is a rate of the sponge of FIPS 202. -/
theorem rate_ok : 0 < (136#u32 : U32).val ∧ 8 * (136#u32 : U32).val < Spec.SHA3.b ∧
    (136#u32 : U32).val % 8 = 0 := by
  simp [Spec.SHA3.b]

private theorem extractOutput_toList_congr (g : GhostState) {n m : Nat} (h : n = m) :
    (extractOutput g n).toList = (extractOutput g m).toList := by
  subst h; rfl

/-- SymCrypt's bridge from the bytes the code produces to the specification, at the ghost state
of the one-shot hash (`mlkem.hash.sha3_256_extractOutput`). -/
theorem extractOutput_eq (data : List U8) :
    (extractOutput ((GhostState.init (136#u32 : U32).val SHA3_PADDING_VALUE rate_ok).append
      data false) 32).map (·.bv) = Spec.SHA3.sha3_256 (specBytes data) := by
  apply mlkem.hash.sha3_256_extractOutput
  · intro i; simp [specBytes, GhostState.append, GhostState.init, Vector.get]
  · simp [GhostState.append, GhostState.init]
  · simp [GhostState.append, GhostState.init, SHA3_PADDING_VALUE]
  · simp [GhostState.append, GhostState.init]
  · simp [GhostState.append, GhostState.init]

/-- The one-shot hash at the parameters of SHA3-256 (digest of 32 bytes, rate of 136 bytes),
in the form of an Aeneas specification. -/
theorem hash_spec (data : Slice U8) (result : Array U8 32#usize) :
    OneShotSha3.Insts.SymcrustHashOneShotHash.hash 136#u32 data result
    ⦃ r => r.val.map (·.bv) = sha3_256 data.val ⦄ := by
  refine WP.spec_mono
    (OneShotSha3.hash.spec (R := 32#usize) 136#u32 data result rate_ok) ?_
  intro r hr
  have h32 : (32#usize : Usize).val = 32 := by simp
  rw [hr, extractOutput_toList_congr _ h32, sha3_256, ← extractOutput_eq data.val,
    Vector.toList_map]

/-- **The Rust function computes SHA3-256**: it does not fail, and its result is the digest of
FIPS 202. -/
theorem hash_eq (data : Slice U8) (result : Array U8 32#usize) :
    ∃ r, OneShotSha3.Insts.SymcrustHashOneShotHash.hash 136#u32 data result = ok r ∧
      r.val.map (·.bv) = sha3_256 data.val :=
  WP.spec_imp_exists (hash_spec data result)

/-- The value of a computation of Aeneas: its result, or a default if it fails. -/
def value {α : Type} [Inhabited α] : Result α → α
  | ok x => x
  | _ => default

/-- **The Rust SHA3-256 as a function**: the bytes the extracted code returns on `data` (it
writes into a buffer of 32 bytes, whose initial contents do not matter). -/
noncomputable def rustSha3_256 (data : Slice U8) : List (BitVec 8) :=
  (value (OneShotSha3.Insts.SymcrustHashOneShotHash.hash (RESULT_SIZE := 32#usize) 136#u32 data
    (Array.repeat 32#usize 0#u8))).val.map (·.bv)

/-- The Rust function is SHA3-256 of FIPS 202. -/
theorem rustSha3_256_eq (data : Slice U8) : rustSha3_256 data = sha3_256 data.val := by
  obtain ⟨r, hr, h⟩ := hash_eq data (Array.repeat 32#usize 0#u8)
  rw [rustSha3_256, hr]
  exact h

end GaudisCrypt.Examples.SymCryptSha3
