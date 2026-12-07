import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Lib.Jasmin.JAttr
import Mathlib.Data.BitVec
import Batteries.Data.BitVec.Lemmas

/-!
# Jasmin's machine words (EasyCrypt `eclib/JWord.ec`), first slice

The Jasmin compiler extracts a Jasmin program to a module (`jasmin2ec`; with `--gaudi`, to a
Gaudí module).  The extracted code names the types and operators of Jasmin's EasyCrypt library
`eclib`; this directory defines them under the same names, so that the extracted file is the
EasyCrypt one in Gaudí's syntax.

A word of `n` bits is `BitVec n`: `W64.t` is `BitVec 64`, with `W64.of_int`, `W64.to_uint`,
`W64.to_sint`.  The operators EasyCrypt writes infix with a backslash (`\ult`, `\slt`, …) and the
shifts are functions of `JWord`.

The instructions with their flags (EasyCrypt's theories `ALU` and `SHIFT`) are in `JWordALU`.
`eclib/JWord.ec` is 3700 lines (definitions and lemmas), ported as the extracted programs need
them.
-/

namespace GaudisCrypt.Jasmin

/-- EasyCrypt's `witness`: an unspecified value of an inhabited type. -/
def witness {α : Type} [Inhabited α] : α := default

/-- `b2i`. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

@[simp, jasmin_simp] theorem b2i_false : b2i false = 0 := rfl
@[simp, jasmin_simp] theorem b2i_true : b2i true = 1 := rfl

theorem b2i_bounds (c : Bool) : 0 ≤ b2i c ∧ b2i c ≤ 1 := by cases c <;> simp

/-- The words of a size are finitely many (so that a random word, a random array can be
sampled). -/
instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.symm.toEquiv

namespace JWord

variable {n : ℕ}

/-- `addc`: the sum with a carry in, and the carry out. -/
def addc (x y : BitVec n) (c : Bool) : Bool × BitVec n :=
  (decide ((2 : ℤ) ^ n ≤ x.toNat + y.toNat + b2i c), x + y + BitVec.ofInt n (b2i c))

/-- `subc`: the difference with a borrow in, and the borrow out. -/
def subc (x y : BitVec n) (b : Bool) : Bool × BitVec n :=
  (decide ((x.toNat : ℤ) < y.toNat + b2i b), x - (y + BitVec.ofInt n (b2i b)))

/-- `mulhi`: the high word of the unsigned product. -/
def mulhi (x y : BitVec n) : BitVec n := BitVec.ofNat n (x.toNat * y.toNat / 2 ^ n)

/-- `mulu`: the unsigned product, high word and low word. -/
def mulu (x y : BitVec n) : BitVec n × BitVec n := (mulhi x y, x * y)

/-- `wmulhs`: the high word of the signed product. -/
def wmulhs (x y : BitVec n) : BitVec n := BitVec.ofInt n (x.toInt * y.toInt / 2 ^ n)

/-- The integer value of a double word, unsigned and signed. -/
def wdwordu (hi lo : BitVec n) : ℤ := hi.toNat * 2 ^ n + lo.toNat
def wdwords (hi lo : BitVec n) : ℤ := hi.toInt * 2 ^ n + lo.toNat

/-- `lsb`: the lowest bit. -/
def lsb (w : BitVec n) : Bool := w.getLsbD 0

/-- The byte `j` of a word, the lowest being byte `0`. -/
def byte (w : BitVec n) (j : ℕ) : BitVec 8 := (w >>> (8 * j)).setWidth 8

/-- The word of `k` bytes whose byte `j` is `f j` (little endian). -/
def ofBytes (k : ℕ) (f : ℕ → BitVec 8) : BitVec (8 * k) :=
  BitVec.ofFnLE fun b : Fin (8 * k) => (f (b / 8)).getLsbD (b % 8)

theorem getLsbD_ofBytes (k : ℕ) (f : ℕ → BitVec 8) (b : ℕ) :
    (ofBytes k f).getLsbD b = (decide (b < 8 * k) && (f (b / 8)).getLsbD (b % 8)) := by
  by_cases h : b < 8 * k
  · simp [ofBytes, h]
  · simp [h, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

theorem getLsbD_byte (w : BitVec n) (j b : ℕ) :
    (byte w j).getLsbD b = (decide (b < 8) && w.getLsbD (8 * j + b)) := by
  simp [byte]

/-- The bytes of the word made of the bytes `f`. -/
@[simp] theorem byte_ofBytes {k j : ℕ} (f : ℕ → BitVec 8) (h : j < k) :
    byte (ofBytes k f) j = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_byte, getLsbD_ofBytes]
  have h1 : 8 * j + b < 8 * k := by omega
  have h2 : (8 * j + b) / 8 = j := by omega
  have h3 : (8 * j + b) % 8 = b := by omega
  simp [hb, h1, h2, h3]

/-- A word is made of its bytes. -/
@[simp] theorem ofBytes_byte {k : ℕ} (w : BitVec (8 * k)) : ofBytes k (byte w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_ofBytes, getLsbD_byte]
  have h1 : b % 8 < 8 := Nat.mod_lt _ (by omega)
  have h2 : 8 * (b / 8) + b % 8 = b := Nat.div_add_mod b 8
  simp [hb, h1, h2]

theorem ofBytes_congr {k : ℕ} {f g : ℕ → BitVec 8} (h : ∀ j < k, f j = g j) :
    ofBytes k f = ofBytes k g := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_ofBytes, getLsbD_ofBytes, h (b / 8) (by omega)]

/-- The word of one byte is that byte. -/
theorem ofBytes_one (f : ℕ → BitVec 8) : ofBytes 1 f = f 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_ofBytes]
  have h1 : b / 8 = 0 := by omega
  have h2 : b % 8 = b := by omega
  simp [hb, h1, h2]

theorem ofBytes_zero (k : ℕ) : ofBytes k (fun _ => 0) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp [getLsbD_ofBytes]

/-- The word of the bytewise exclusive or. -/
theorem ofBytes_xor (k : ℕ) (f g : ℕ → BitVec 8) :
    ofBytes k (fun j => f j ^^^ g j) = ofBytes k f ^^^ ofBytes k g := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.getLsbD_xor, getLsbD_ofBytes, getLsbD_ofBytes, getLsbD_ofBytes, BitVec.getLsbD_xor]
  simp [hb]

theorem byte_xor (x y : BitVec n) (j : ℕ) : byte (x ^^^ y) j = byte x j ^^^ byte y j := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.getLsbD_xor, getLsbD_byte, getLsbD_byte, getLsbD_byte, BitVec.getLsbD_xor]
  simp [hb]

theorem byte_zero (j : ℕ) : byte (0 : BitVec n) j = 0 := by simp [byte]

theorem xor_zero (x : BitVec n) : x ^^^ 0 = x := by simp

/-- The only byte of a byte. -/
theorem byte_self (w : BitVec 8) : byte w 0 = w := by simp [byte]

end JWord

-- (the names `t`, `of_int`, … are those of the theory, not the macro's own)
set_option hygiene false in
set_option linter.style.whitespace false in
open Lean in
/-- `jasmin_word W64 64`: the theory of the words of that size, `W64.t`, `W64.of_int`, … -/
macro "jasmin_word " W:ident n:num : command =>
  `(namespace $W
    /-- The words of this size. -/
    abbrev t := BitVec $n
    /-- The word of an integer (modulo `2 ^ n`). -/
    abbrev of_int (i : ℤ) : t := BitVec.ofInt $n i
    /-- The unsigned value of a word. -/
    def to_uint (w : t) : ℤ := w.toNat
    /-- The signed value of a word. -/
    def to_sint (w : t) : ℤ := w.toInt
    /-- `addc`: the sum with a carry in, and the carry out. -/
    abbrev addc : t → t → Bool → Bool × t := JWord.addc
    /-- `subc`: the difference with a borrow in, and the borrow out. -/
    abbrev subc : t → t → Bool → Bool × t := JWord.subc
    /-- `mulu`: the unsigned product, high word and low word. -/
    abbrev mulu : t → t → t × t := JWord.mulu
    attribute [jasmin_simp] of_int to_uint to_sint addc subc mulu
    end $W)

jasmin_word W8 8
jasmin_word W16 16
jasmin_word W32 32
jasmin_word W64 64
jasmin_word W128 128
jasmin_word W256 256

namespace JWord

variable {n : ℕ}

/-- EasyCrypt's `\ult`, `\ule`, `\slt`, `\sle`. -/
@[jasmin_simp] abbrev ult (x y : BitVec n) : Bool := BitVec.ult x y
@[jasmin_simp] abbrev ule (x y : BitVec n) : Bool := BitVec.ule x y
@[jasmin_simp] abbrev slt (x y : BitVec n) : Bool := BitVec.slt x y
@[jasmin_simp] abbrev sle (x y : BitVec n) : Bool := BitVec.sle x y

/-- EasyCrypt's shifts `` `>>` ``, `` `<<` ``, `` `|>>` `` and rotations, by a byte. -/
def shr (x : BitVec n) (c : BitVec 8) : BitVec n := x >>> c.toNat
def shl (x : BitVec n) (c : BitVec 8) : BitVec n := x <<< c.toNat
def sar (x : BitVec n) (c : BitVec 8) : BitVec n := x.sshiftRight c.toNat
def rol (x : BitVec n) (c : BitVec 8) : BitVec n := x.rotateLeft c.toNat
def ror (x : BitVec n) (c : BitVec 8) : BitVec n := x.rotateRight c.toNat

end JWord

section Conversions

variable {n : ℕ}

/-- `invw`: the bitwise complement. -/
@[jasmin_simp] def invw (w : BitVec n) : BitVec n := ~~~w

/-- EasyCrypt's `truncateu8`, … (of the theories `W2u32`, …): the low bits of a word. -/
@[jasmin_simp] def truncateu8 (w : BitVec n) : W8.t := w.setWidth 8
@[jasmin_simp] def truncateu16 (w : BitVec n) : W16.t := w.setWidth 16
@[jasmin_simp] def truncateu32 (w : BitVec n) : W32.t := w.setWidth 32
@[jasmin_simp] def truncateu64 (w : BitVec n) : W64.t := w.setWidth 64
@[jasmin_simp] def truncateu128 (w : BitVec n) : W128.t := w.setWidth 128

/-- EasyCrypt's `zeroextu64`, …: the word extended with zeros. -/
@[jasmin_simp] def zeroextu16 (w : BitVec n) : W16.t := w.setWidth 16
@[jasmin_simp] def zeroextu32 (w : BitVec n) : W32.t := w.setWidth 32
@[jasmin_simp] def zeroextu64 (w : BitVec n) : W64.t := w.setWidth 64
@[jasmin_simp] def zeroextu128 (w : BitVec n) : W128.t := w.setWidth 128
@[jasmin_simp] def zeroextu256 (w : BitVec n) : W256.t := w.setWidth 256

/-- EasyCrypt's `sigextu64`, …: the word extended with its sign. -/
@[jasmin_simp] def sigextu16 (w : BitVec n) : W16.t := w.signExtend 16
@[jasmin_simp] def sigextu32 (w : BitVec n) : W32.t := w.signExtend 32
@[jasmin_simp] def sigextu64 (w : BitVec n) : W64.t := w.signExtend 64
@[jasmin_simp] def sigextu128 (w : BitVec n) : W128.t := w.signExtend 128
@[jasmin_simp] def sigextu256 (w : BitVec n) : W256.t := w.signExtend 256

end Conversions

end GaudisCrypt.Jasmin
