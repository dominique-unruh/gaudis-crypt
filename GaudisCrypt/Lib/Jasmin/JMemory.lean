import GaudisCrypt.Lib.Jasmin.JWord
import GaudisCrypt.Language.Variables

/-!
# Jasmin's memory (EasyCrypt `eclib/JMemory.ec`), first slice

The memory is a map from addresses (integers) to bytes, the global variable `Glob.mem`;
`loadW64 m a` reads eight bytes at `a` (little endian), `storeW64 m a w` writes them.
-/

namespace GaudisCrypt.Jasmin

/-- An address. -/
abbrev address := ℤ

/-- The memory: a byte at every address. -/
abbrev global_mem_t := address → W8.t

/-- EasyCrypt's `module Glob = { var mem : global_mem_t }`. -/
global_var Glob.mem : global_mem_t

/-- The word of `k` bytes at `a`, little endian. -/
def loadW (k : ℕ) (m : global_mem_t) (a : address) : BitVec (8 * k) :=
  BitVec.ofNat (8 * k) ((List.range k).foldr (fun i acc => (m (a + i)).toNat + 256 * acc) 0)

/-- The memory with the `k` bytes of `w` at `a`, little endian. -/
def storeW (k : ℕ) (m : global_mem_t) (a : address) (w : BitVec (8 * k)) : global_mem_t :=
  fun b => if a ≤ b ∧ b < a + k then (w >>> (8 * (b - a).toNat)).truncate 8 else m b

abbrev loadW8 (m : global_mem_t) (a : address) : W8.t := loadW 1 m a
abbrev loadW16 (m : global_mem_t) (a : address) : W16.t := loadW 2 m a
abbrev loadW32 (m : global_mem_t) (a : address) : W32.t := loadW 4 m a
abbrev loadW64 (m : global_mem_t) (a : address) : W64.t := loadW 8 m a
abbrev storeW8 (m : global_mem_t) (a : address) (w : W8.t) : global_mem_t := storeW 1 m a w
abbrev storeW16 (m : global_mem_t) (a : address) (w : W16.t) : global_mem_t := storeW 2 m a w
abbrev storeW32 (m : global_mem_t) (a : address) (w : W32.t) : global_mem_t := storeW 4 m a w
abbrev storeW64 (m : global_mem_t) (a : address) (w : W64.t) : global_mem_t := storeW 8 m a w

end GaudisCrypt.Jasmin
