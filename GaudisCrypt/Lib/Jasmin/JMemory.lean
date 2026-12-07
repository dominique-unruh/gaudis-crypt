import GaudisCrypt.Lib.Jasmin.JWord
import GaudisCrypt.Language.Variables

/-!
# Jasmin's memory (EasyCrypt `eclib/JMemory.ec`), first slice

The memory is a map from addresses (integers) to bytes, the global variable `Glob.mem`;
`loadW64 m a` reads eight bytes at `a` (little endian), `storeW64 m a w` writes them.  Both are
irreducible, as the reads and writes of arrays (`JByteArray.lean`).
-/

namespace GaudisCrypt.Jasmin

/-- An address. -/
abbrev address := ℤ

/-- The memory: a byte at every address. -/
abbrev global_mem_t := ℤ → W8.t

/-- EasyCrypt's `module Glob = { var mem : global_mem_t }`. -/
global_var Glob.mem : global_mem_t

/-- The word of `k` bytes at `a`, little endian. -/
@[irreducible] def loadW (k : ℕ) (m : global_mem_t) (a : ℤ) : BitVec (8 * k) :=
  JWord.ofBytes k fun j => m (a + j)

/-- The memory with the `k` bytes of `w` at `a`, little endian. -/
@[irreducible] def storeW (k : ℕ) (m : global_mem_t) (a : ℤ) (w : BitVec (8 * k)) : global_mem_t :=
  fun b => if a ≤ b ∧ b < a + k then JWord.byte w (b - a).toNat else m b

/-- Loading what was stored. -/
theorem loadW_storeW_same (k : ℕ) (m : global_mem_t) (a : ℤ) (w : BitVec (8 * k)) :
    loadW k (storeW k m a w) a = w := by
  unfold loadW
  rw [JWord.ofBytes_congr (g := JWord.byte w), JWord.ofBytes_byte]
  intro j hj
  simp only [storeW]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 1; omega

/-- Loading apart from what was stored. -/
theorem loadW_storeW_disj (k k' : ℕ) (m : global_mem_t) (a b : ℤ) (w : BitVec (8 * k))
    (h : b + k' ≤ a ∨ a + k ≤ b) : loadW k' (storeW k m a w) b = loadW k' m b := by
  unfold loadW
  apply JWord.ofBytes_congr
  intro j hj
  simp only [storeW]
  have hd : ¬(a ≤ b + j ∧ b + j < a + k) := by omega
  rw [if_neg hd]

abbrev loadW8 (m : global_mem_t) (a : address) : W8.t := loadW 1 m a
abbrev loadW16 (m : global_mem_t) (a : address) : W16.t := loadW 2 m a
abbrev loadW32 (m : global_mem_t) (a : address) : W32.t := loadW 4 m a
abbrev loadW64 (m : global_mem_t) (a : address) : W64.t := loadW 8 m a
abbrev storeW8 (m : global_mem_t) (a : address) (w : W8.t) : global_mem_t := storeW 1 m a w
abbrev storeW16 (m : global_mem_t) (a : address) (w : W16.t) : global_mem_t := storeW 2 m a w
abbrev storeW32 (m : global_mem_t) (a : address) (w : W32.t) : global_mem_t := storeW 4 m a w
abbrev storeW64 (m : global_mem_t) (a : address) (w : W64.t) : global_mem_t := storeW 8 m a w

/-- EasyCrypt's `loadW8 m a = m.[a]`. -/
theorem loadW8E (m : global_mem_t) (a : ℤ) : loadW8 m a = m a := by
  change loadW 1 m a = m a
  unfold loadW
  rw [JWord.ofBytes_one]
  simp

/-- EasyCrypt's `storeW8 m a w = m.[a <- w]`. -/
theorem storeW8E (m : global_mem_t) (a : ℤ) (w : W8.t) :
    storeW8 m a w = fun b => if b = a then w else m b := by
  change storeW 1 m a w = _
  unfold storeW
  funext b
  by_cases h : b = a
  · subst h
    rw [if_pos ⟨le_refl _, by omega⟩, if_pos rfl, sub_self, Int.toNat_zero]
    exact JWord.byte_self w
  · rw [if_neg h, if_neg (by omega)]

/-- Loading the 64-bit word that was stored. -/
theorem loadW64_storeW64_same (m : global_mem_t) (a : ℤ) (w : W64.t) :
    loadW64 (storeW64 m a w) a = w := loadW_storeW_same 8 m a w

/-- Loading a 64-bit word apart from the one that was stored. -/
theorem loadW64_storeW64_disj (m : global_mem_t) (a b : ℤ) (w : W64.t)
    (h : b + 8 ≤ a ∨ a + 8 ≤ b) : loadW64 (storeW64 m a w) b = loadW64 m b :=
  loadW_storeW_disj 8 8 m a b w (by exact_mod_cast h)

end GaudisCrypt.Jasmin
