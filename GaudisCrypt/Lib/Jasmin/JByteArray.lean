import GaudisCrypt.Lib.Jasmin.JWord

/-!
# Jasmin's byte arrays (EasyCrypt `eclib/JByte_array.ec`), first slice

`jasmin2ec`'s default array model: an array of the program is `BArrayN.t`, `N` bytes, read and
written as words of any size (`get64 a i` is the `i`-th 64-bit word, `get64d a i` the one at byte
`i`).  EasyCrypt has one cloned theory per size; here `BArray n` is one type family and
`jasmin_theory BArray32` names its instance as the extracted code does.
-/

namespace GaudisCrypt.Jasmin

/-- An array of `n` bytes. -/
def BArray (n : ℕ) : Type := Fin n → BitVec 8

instance (n : ℕ) : Inhabited (BArray n) := ⟨fun _ => 0⟩

namespace BArray

variable {n : ℕ}

/-- The byte at `i` (EasyCrypt's `t.[i]`; unspecified outside the array, here `0`). -/
def get8 (a : BArray n) (i : ℤ) : BitVec 8 :=
  if h : 0 ≤ i ∧ i < n then a ⟨i.toNat, by omega⟩ else 0

/-- The array with the byte `w` at `i`. -/
def set8 (a : BArray n) (i : ℤ) (w : BitVec 8) : BArray n :=
  fun j => if (j : ℤ) = i then w else a j

/-- The word of `k` bytes at byte `i`, little endian. -/
def getW (k : ℕ) (a : BArray n) (i : ℤ) : BitVec (8 * k) :=
  BitVec.ofNat (8 * k) ((List.range k).foldr (fun j acc => (a.get8 (i + j)).toNat + 256 * acc) 0)

/-- The array with the `k` bytes of `w` at byte `i`, little endian. -/
def setW (k : ℕ) (a : BArray n) (i : ℤ) (w : BitVec (8 * k)) : BArray n :=
  fun j => if i ≤ j ∧ (j : ℤ) < i + k then (w >>> (8 * ((j : ℤ) - i).toNat)).truncate 8 else a j

end BArray

open Lean Elab Command in
/-- `jasmin_theory BArray32`: EasyCrypt's `require import BArray32` (the clone of the byte arrays
at size 32 that `jasmin2ec` generates): the namespace `BArray32` with `t`, `get64`, `set64`, … -/
elab "jasmin_theory " T:ident : command => do
  let s := T.getId.toString
  unless s.startsWith "BArray" && (s.drop 6).all Char.isDigit && s.length > 6 do
    throwErrorAt T "jasmin_theory: `{s}` is not supported yet (only the byte arrays `BArrayN`)"
  let n := Syntax.mkNumLit (s.drop 6).toString
  let t := mkIdent `t
  elabCommand (← `(namespace $T))
  elabCommand (← `(abbrev $t := GaudisCrypt.Jasmin.BArray $n))
  for (w, k) in [("8", 1), ("16", 2), ("32", 4), ("64", 8), ("128", 16), ("256", 32)] do
    let kq := Syntax.mkNumLit (toString k)
    let wn : TSyntax `term := Syntax.mkNumLit (toString (8 * k))
    let name (pre suf : String) := mkIdent (Name.mkSimple (pre ++ w ++ suf))
    elabCommand (← `(abbrev $(name "get" "") (a : $t) (i : ℤ) : BitVec $wn :=
      GaudisCrypt.Jasmin.BArray.getW $kq a ($kq * i)))
    elabCommand (← `(abbrev $(name "get" "d") (a : $t) (i : ℤ) : BitVec $wn :=
      GaudisCrypt.Jasmin.BArray.getW $kq a i))
    elabCommand (← `(abbrev $(name "set" "") (a : $t) (i : ℤ) (w : BitVec $wn) : $t :=
      GaudisCrypt.Jasmin.BArray.setW $kq a ($kq * i) w))
    elabCommand (← `(abbrev $(name "set" "d") (a : $t) (i : ℤ) (w : BitVec $wn) : $t :=
      GaudisCrypt.Jasmin.BArray.setW $kq a i w))
  elabCommand (← `(end $T))

end GaudisCrypt.Jasmin
