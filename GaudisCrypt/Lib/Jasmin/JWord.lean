import GaudisCrypt.Syntax.Syntax

/-!
# Jasmin's machine words (EasyCrypt `eclib/JWord.ec`), first slice

The Jasmin compiler extracts a Jasmin program to a module (`jasmin2ec`; with `--gaudi`, to a
Gaudí module).  The extracted code names the types and operators of Jasmin's EasyCrypt library
`eclib`; this directory defines them under the same names, so that the extracted file is the
EasyCrypt one in Gaudí's syntax.

A word of `n` bits is `BitVec n`: `W64.t` is `BitVec 64`, with `W64.of_int`, `W64.to_uint`,
`W64.to_sint`.  The operators EasyCrypt writes infix with a backslash (`\ult`, `\slt`, …) and the
shifts are functions of `JWord`.

Only what the examples use so far is here: `eclib/JWord.ec` is 3700 lines (definitions and
lemmas), ported as the extracted programs need them.
-/

namespace GaudisCrypt.Jasmin

/-- EasyCrypt's `int`, `bool`, `unit`, as the extracted declarations name them. -/
abbrev int := ℤ
abbrev bool := Bool
abbrev unit := Unit

/-- EasyCrypt's `witness`: an unspecified value of an inhabited type. -/
def witness {α : Type} [Inhabited α] : α := default

/-- `b2i`. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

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
    def of_int (i : ℤ) : t := BitVec.ofInt $n i
    /-- The unsigned value of a word. -/
    def to_uint (w : t) : ℤ := w.toNat
    /-- The signed value of a word. -/
    def to_sint (w : t) : ℤ := w.toInt
    /-- `addc`: the sum with a carry in, and the carry out. -/
    def addc (x y : t) (c : Bool) : Bool × t :=
      (decide (2 ^ $n ≤ to_uint x + to_uint y + b2i c), x + y + of_int (b2i c))
    /-- `subc`: the difference with a borrow in, and the borrow out. -/
    def subc (x y : t) (b : Bool) : Bool × t :=
      (decide (to_uint x < to_uint y + b2i b), x - (y + of_int (b2i b)))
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
abbrev ult (x y : BitVec n) : Bool := BitVec.ult x y
abbrev ule (x y : BitVec n) : Bool := BitVec.ule x y
abbrev slt (x y : BitVec n) : Bool := BitVec.slt x y
abbrev sle (x y : BitVec n) : Bool := BitVec.sle x y

/-- EasyCrypt's shifts `` `>>` ``, `` `<<` ``, `` `|>>` `` and rotations, by a byte. -/
def shr (x : BitVec n) (c : BitVec 8) : BitVec n := x >>> c.toNat
def shl (x : BitVec n) (c : BitVec 8) : BitVec n := x <<< c.toNat
def sar (x : BitVec n) (c : BitVec 8) : BitVec n := x.sshiftRight c.toNat
def rol (x : BitVec n) (c : BitVec 8) : BitVec n := x.rotateLeft c.toNat
def ror (x : BitVec n) (c : BitVec 8) : BitVec n := x.rotateRight c.toNat

end JWord

end GaudisCrypt.Jasmin
