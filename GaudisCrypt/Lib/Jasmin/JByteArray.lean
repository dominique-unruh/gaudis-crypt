import GaudisCrypt.Lib.Jasmin.JWord

/-!
# Jasmin's byte arrays (EasyCrypt `eclib/JByte_array.ec`), first slice

`jasmin2ec`'s default array model: an array of the program is `BArrayN.t`, `N` bytes, read and
written as words of any size (`get64 a i` is the `i`-th 64-bit word, `get64d a i` the one at byte
`i`).  EasyCrypt has one cloned theory per size; here `BArray n` is one type family and
`jasmin_theory BArray32` names its instance as the extracted code does.

The reads and writes are irreducible: one reasons about them with their lemmas (as about
EasyCrypt's operators), and a closing tactic that tries `rfl` or `decide` must not compute with
the bytes.
-/

namespace GaudisCrypt.Jasmin

/-- An array of `n` bytes. -/
def BArray (n : ℕ) : Type := Fin n → BitVec 8

instance (n : ℕ) : Inhabited (BArray n) := ⟨fun _ => 0⟩

instance (n : ℕ) : Fintype (BArray n) := inferInstanceAs (Fintype (Fin n → BitVec 8))

namespace BArray

variable {n : ℕ}

/-- The byte at `i` (EasyCrypt's `t.[i]`; unspecified outside the array, here `0`). -/
@[irreducible] def get8 (a : BArray n) (i : ℤ) : BitVec 8 :=
  if h : 0 ≤ i ∧ i < n then a ⟨i.toNat, by omega⟩ else 0

/-- The array with the byte `w` at `i`. -/
@[irreducible] def set8 (a : BArray n) (i : ℤ) (w : BitVec 8) : BArray n :=
  fun j => if (j : ℤ) = i then w else a j

/-- The word of `k` bytes at byte `i`, little endian. -/
@[irreducible] def getW (k : ℕ) (a : BArray n) (i : ℤ) : BitVec (8 * k) :=
  JWord.ofBytes k fun j => a.get8 (i + j)

/-- The array with the `k` bytes of `w` at byte `i`, little endian. -/
@[irreducible] def setW (k : ℕ) (a : BArray n) (i : ℤ) (w : BitVec (8 * k)) : BArray n :=
  fun j => if i ≤ j ∧ (j : ℤ) < i + k then JWord.byte w ((j : ℤ) - i).toNat else a j

/-- A byte of an array after a write. -/
theorem get8_setW (k : ℕ) (a : BArray n) (i : ℤ) (w : BitVec (8 * k)) (j : ℤ) :
    (setW k a i w).get8 j =
      if 0 ≤ j ∧ j < n ∧ i ≤ j ∧ j < i + k then JWord.byte w (j - i).toNat
      else a.get8 j := by
  unfold get8 setW
  by_cases hj : 0 ≤ j ∧ j < n
  · have h : ((⟨j.toNat, by omega⟩ : Fin n) : ℤ) = j := by simp [hj.1]
    simp only [dif_pos hj, h]
    by_cases hi : i ≤ j ∧ j < i + k
    · rw [if_pos hi, if_pos ⟨hj.1, hj.2, hi.1, hi.2⟩]
    · rw [if_neg hi, if_neg (fun h => hi ⟨h.2.2.1, h.2.2.2⟩)]
  · rw [dif_neg hj, dif_neg hj, if_neg (fun h => hj ⟨h.1, h.2.1⟩)]

/-- Reading what was written. -/
theorem getW_setW_same (k : ℕ) (a : BArray n) (i : ℤ) (w : BitVec (8 * k))
    (h0 : 0 ≤ i) (hn : i + k ≤ n) : (setW k a i w).getW k i = w := by
  unfold getW
  rw [JWord.ofBytes_congr (g := JWord.byte w), JWord.ofBytes_byte]
  intro j hj
  rw [get8_setW, if_pos (by omega)]
  congr 1; omega

/-- Reading apart from what was written. -/
theorem getW_setW_disj (k k' : ℕ) (a : BArray n) (i j : ℤ) (w : BitVec (8 * k))
    (h : j + k' ≤ i ∨ i + k ≤ j) : (setW k a i w).getW k' j = a.getW k' j := by
  unfold getW
  apply JWord.ofBytes_congr
  intro l hl
  rw [get8_setW, if_neg (by omega)]

/-- Reading a word after writing a word, both at a multiple of their size. -/
theorem getW_setW (k : ℕ) (a : BArray n) (i j : ℤ) (w : BitVec (8 * k))
    (h0 : 0 ≤ i) (hn : k * i + k ≤ n) :
    (setW k a (k * i) w).getW k (k * j) = if i = j then w else a.getW k (k * j) := by
  split_ifs with h
  · subst h; exact getW_setW_same k a _ w (by positivity) hn
  · apply getW_setW_disj
    rcases lt_or_gt_of_ne h with h | h
    · right; nlinarith
    · left; nlinarith

/-- The array of a list of words of `k` bytes, little endian, the first at byte `0`
(EasyCrypt's `of_list64`, …; `0` past the end of the list). -/
@[irreducible] def ofList (k : ℕ) (l : List (BitVec (8 * k))) : BArray n :=
  fun j => JWord.byte (l.getD ((j : ℕ) / k) 0) ((j : ℕ) % k)

/-- `darray`: a uniformly random array (what `randombytes` returns). -/
noncomputable def darray : SubProbability (BArray n) := SubProbability.uniform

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
    elabCommand (← `(theorem $(name "get" ("_set" ++ w)) (a : $t) (i j : ℤ) (w : BitVec $wn)
        (h0 : 0 ≤ i) (hn : $kq * i + $kq ≤ $n) :
        $(name "get" "") ($(name "set" "") a i w) j =
          if i = j then w else $(name "get" "") a j := by
      have h := GaudisCrypt.Jasmin.BArray.getW_setW $kq a i j w h0 (by exact_mod_cast hn)
      exact_mod_cast h))
    elabCommand (← `(theorem $(name "get" ("_set" ++ w ++ "_eq")) (a : $t) (i : ℤ)
        (w : BitVec $wn) (h0 : 0 ≤ i) (hn : $kq * i + $kq ≤ $n) :
        $(name "get" "") ($(name "set" "") a i w) i = w := by
      rw [$(name "get" ("_set" ++ w)) a i i w h0 hn, if_pos rfl]))
    elabCommand (← `(theorem $(name "get" ("_set" ++ w ++ "_ne")) (a : $t) (i j : ℤ)
        (w : BitVec $wn) (h : i ≠ j) :
        $(name "get" "") ($(name "set" "") a i w) j = $(name "get" "") a j := by
      have h' : ($kq : ℤ) * j + $kq ≤ $kq * i ∨ ($kq : ℤ) * i + $kq ≤ $kq * j := by omega
      exact GaudisCrypt.Jasmin.BArray.getW_setW_disj $kq $kq a _ _ w (by exact_mod_cast h')))
    elabCommand (← `(abbrev $(name "of_list" "") (l : List (BitVec $wn)) : $t :=
      GaudisCrypt.Jasmin.BArray.ofList $kq l))
  elabCommand (← `(noncomputable abbrev $(mkIdent `darray) : SubProbability $t :=
    GaudisCrypt.Jasmin.BArray.darray))
  elabCommand (← `(end $T))

end GaudisCrypt.Jasmin
