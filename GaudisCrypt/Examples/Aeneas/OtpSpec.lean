import GaudisCrypt.Examples.Aeneas.Otp

/-!
# What the Rust functions of `otp.rs` compute

`Otp.lean` is the output of Aeneas on `otp.rs`, unmodified.  Charon reads the Rust file and
Aeneas writes the Lean file (Aeneas at commit `74a460a2`, Charon at the commit it pins; the
project's `lakefile.toml` requires Aeneas's Lean library at the same commit):

    charon rustc --preset=aeneas --dest-file otp.llbc -- --crate-type=lib otp.rs
    aeneas -backend lean otp.llbc -dest . -namespace GaudisCrypt.Examples.RustOtp

Aeneas turns a Rust function into a Lean function in the monad `Result`: a value, a failure (a
panic, an overflow, an access out of bounds) or divergence.  This file proves, with the tactics
of Aeneas's Lean library, that the two functions never fail and what they return:

* `otp_eq`: `otp key msg` is `key ^^^ msg`;
* `otp_block_eq`: `otp_block key buf` is `xorBlock key buf`, the xor of the two blocks byte by
  byte.  In Rust the function has a loop and writes the buffer in place; here the loop is
  Aeneas's combinator `loop`, and the proof is by an invariant (`otp_block_loop_spec`).

Nothing of Gaudí's Crypt is used here.  `OtpSecrecy.lean` uses these functions in a game.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace GaudisCrypt.Examples.RustOtp

/-! ## On a machine word -/

/-- **What `otp` computes**: it never fails, and its result is the xor of its arguments. -/
theorem otp_eq (key msg : U32) : otp key msg = ok (key ^^^ msg) := rfl

/-! ## On a block of 16 bytes -/

/-- A block of 16 bytes: the keys, the messages and the ciphertexts. -/
abbrev block : Type := Array U8 16#usize

/-- Two blocks with the same 16 bytes are equal. -/
theorem block_ext (a b : block) (h : ∀ j, j < 16 → a.val[j]! = b.val[j]!) : a = b := by
  apply Subtype.ext
  apply List.ext_getElem!
  · have := a.property; have := b.property; scalar_tac
  · intro j
    by_cases hj : j < 16
    · exact h j hj
    · have h1 : a.val.length ≤ j := by have := a.property; scalar_tac
      have h2 : b.val.length ≤ j := by have := b.property; scalar_tac
      simp [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- The xor of two blocks, byte by byte. -/
def xorBlock (key buf : block) : block :=
  ⟨List.zipWith (· ^^^ ·) buf.val key.val, by
    have h1 := buf.property
    have h2 := key.property
    simp [h1, h2]⟩

theorem xorBlock_getElem! (key buf : block) (j : ℕ) (hj : j < 16) :
    (xorBlock key buf).val[j]! = buf.val[j]! ^^^ key.val[j]! := by
  have h1 : j < buf.val.length := by have := buf.property; scalar_tac
  have h2 : j < key.val.length := by have := key.property; scalar_tac
  simp [xorBlock, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

/-- The loop of `otp_block` started at position `i`: the bytes from `i` on are xored with the
key, the bytes before `i` are as they were. -/
theorem otp_block_loop_spec (key buf : block) (i : Usize) (hi : i.val ≤ 16) :
    otp_block_loop key buf i ⦃ out =>
      ∀ j, j < 16 →
        out.val[j]! = if i.val ≤ j then buf.val[j]! ^^^ key.val[j]! else buf.val[j]! ⦄ := by
  unfold otp_block_loop
  -- the invariant, for the buffer `p.1` and the position `p.2` of an iteration: the bytes
  -- from `i` up to the position are xored, the others are as they were
  apply loop.spec_decr_nat
    (measure := fun (p : block × Usize) => 16 - p.2.val)
    (inv := fun (p : block × Usize) => i.val ≤ p.2.val ∧ p.2.val ≤ 16 ∧
      ∀ j, j < 16 → p.1.val[j]! =
        if i.val ≤ j ∧ j < p.2.val then buf.val[j]! ^^^ key.val[j]! else buf.val[j]!)
  · rintro ⟨b, k⟩ ⟨hik, hk, hinv⟩
    simp only at hik hk hinv
    simp only [otp_block_loop.body]
    split
    · -- one iteration: the two reads, the xor, the write, the increment
      step as ⟨ x1, hx1 ⟩
      step as ⟨ x2, hx2 ⟩
      step as ⟨ x3, hx3, hx3bv ⟩
      step as ⟨ b', hb' ⟩
      step as ⟨ k', hk' ⟩
      have hx3' : x3 = x2 ^^^ x1 := by
        rw [UScalar.eq_equiv_bv_eq]; simpa using hx3bv
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      have hj' := hinv j hj
      subst hb' hx3' hx1 hx2
      rw [Array.set_val_eq]
      by_cases hjk : j = k.val
      · subst hjk
        have hklt : k.val < b.val.length := by scalar_tac
        have hklt' : k.val < key.val.length := by scalar_tac
        rw [if_pos ⟨hik, by scalar_tac⟩]
        rw [if_neg (by omega)] at hj'
        rw [← hj']
        simp [List.getElem?_set_self hklt, List.getElem?_eq_getElem hklt,
          List.getElem?_eq_getElem hklt']
      · have hc : (i.val ≤ j ∧ j < k'.val) ↔ (i.val ≤ j ∧ j < k.val) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by scalar_tac⟩
        rw [if_congr hc rfl rfl, ← hj']
        simp_lists
    · -- the exit: the position is 16
      simp only [WP.spec_ok]
      intro j hj
      have hj' := hinv j hj
      have hk16 : k.val = 16 := by scalar_tac
      rw [hj']
      have hc : (i.val ≤ j ∧ j < k.val) ↔ i.val ≤ j := by
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, by omega⟩
      rw [if_congr hc rfl rfl]
  · simp only
    refine ⟨le_refl _, hi, ?_⟩
    intro j hj
    have : ¬ (i.val ≤ j ∧ j < i.val) := by omega
    simp [this]

/-- `otp_block` never fails, and each byte of its result is the xor of the bytes of the buffer
and of the key. -/
theorem otp_block_spec (key buf : block) :
    otp_block key buf ⦃ out => ∀ j, j < 16 → out.val[j]! = buf.val[j]! ^^^ key.val[j]! ⦄ := by
  unfold otp_block
  step with otp_block_loop_spec as ⟨ out, hout ⟩
  rename_i j hj
  simpa using hout j hj

/-- **What `otp_block` computes**: it never fails, and its result is the xor of the two
blocks. -/
theorem otp_block_eq (key buf : block) : otp_block key buf = ok (xorBlock key buf) := by
  obtain ⟨out, hout, hspec⟩ := WP.spec_imp_exists (otp_block_spec key buf)
  rw [hout]
  congr 1
  apply block_ext
  intro j hj
  rw [hspec j hj, xorBlock_getElem! key buf j hj]

/-- Xoring twice with the same block gives the first block back. -/
theorem xorBlock_xorBlock (x m : block) : xorBlock (xorBlock x m) m = x := by
  apply block_ext
  intro j hj
  rw [xorBlock_getElem! _ _ j hj, xorBlock_getElem! _ _ j hj, UScalar.eq_equiv_bv_eq]
  simp only [UScalar.bv_xor]
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

end GaudisCrypt.Examples.RustOtp
