import GaudisCrypt.Lib.Jasmin.JWord
import GaudisCrypt.Lib.EC.List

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

/-- Byte `j` of the word at byte `i` is the byte at `i + j`. -/
theorem byte_getW (k : ℕ) (a : BArray n) (i : ℤ) {j : ℕ} (h : j < k) :
    JWord.byte (a.getW k i) j = a.get8 (i + j) := by
  unfold getW; exact JWord.byte_ofBytes _ h

/-- The word of one byte at `i` is the byte at `i`. -/
theorem getW_one (a : BArray n) (i : ℤ) : a.getW 1 i = a.get8 i := by
  unfold getW
  rw [JWord.ofBytes_one]
  simp

/-- Arrays with the same bytes are equal. -/
theorem ext_get8 (a b : BArray n) (h : ∀ i : ℤ, 0 ≤ i → i < n → a.get8 i = b.get8 i) :
    a = b := by
  funext j
  have hj : (0 : ℤ) ≤ (j : ℕ) ∧ ((j : ℕ) : ℤ) < n := ⟨by positivity, by exact_mod_cast j.2⟩
  have := h j hj.1 hj.2
  unfold get8 at this
  simpa only [dif_pos hj, Int.toNat_natCast, Fin.eta] using this

/-- Arrays of `m` words of `k` bytes with the same words are equal (EasyCrypt's `ext_eq` of an
array of words). -/
theorem ext_getW (k m : ℕ) (hn : n = k * m) (a b : BArray n)
    (h : ∀ i : ℤ, 0 ≤ i → i < m → a.getW k (k * i) = b.getW k (k * i)) : a = b := by
  apply ext_get8
  intro i h0 hi
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_mul] at hn; subst hn; simp at hi; omega
    · exact hk
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have hq := h (i / k) (Int.ediv_nonneg h0 hkz.le) (by
    apply Int.ediv_lt_of_lt_mul hkz
    subst hn; push_cast at hi; linarith [mul_comm (k : ℤ) m])
  have hr : (i % k).toNat < k := by
    have := Int.emod_lt_of_pos i hkz
    have := Int.emod_nonneg i hkz.ne'
    omega
  have hb := congrArg (fun w => JWord.byte w (i % k).toNat) hq
  simp only [byte_getW _ _ _ hr] at hb
  have e : (k : ℤ) * (i / k) + ((i % k).toNat : ℤ) = i := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg i hkz.ne')]
    exact Int.mul_ediv_add_emod i k
  rwa [e] at hb

/-- The array of a list of words of `k` bytes, little endian, the first at byte `0`
(EasyCrypt's `of_list64`, …; `0` past the end of the list). -/
@[irreducible] def ofList (k : ℕ) (l : List (BitVec (8 * k))) : BArray n :=
  fun j => JWord.byte (l.getD ((j : ℕ) / k) 0) ((j : ℕ) % k)

/-- A byte outside the array is `0`. -/
theorem get8_out (a : BArray n) (i : ℤ) (h : ¬(0 ≤ i ∧ i < n)) : a.get8 i = 0 := by
  unfold get8; rw [dif_neg h]

/-- A word outside the array is `0`. -/
theorem getW_out (k : ℕ) (a : BArray n) (i : ℤ) (h : i + k ≤ 0 ∨ (n : ℤ) ≤ i) :
    a.getW k i = 0 := by
  unfold getW
  rw [JWord.ofBytes_congr (g := fun _ => 0), JWord.ofBytes_zero]
  intro j hj
  exact get8_out a _ (by omega)

/-- A byte of the array of a list of words. -/
theorem get8_ofList (k : ℕ) (l : List (BitVec (8 * k))) (i : ℤ) (h0 : 0 ≤ i) (hn : i < n) :
    (ofList k l : BArray n).get8 i = JWord.byte (l.getD (i.toNat / k) 0) (i.toNat % k) := by
  unfold get8 ofList
  rw [dif_pos ⟨h0, hn⟩]

/-- A byte of the array of a list of words, the list read as in EasyCrypt. -/
theorem get8_ofList_nth (k : ℕ) (l : List (BitVec (8 * k))) (i : ℤ) (h0 : 0 ≤ i) (hn : i < n) :
    (ofList k l : BArray n).get8 i = JWord.byte (EC.nth 0 l (i / k)) (i % k).toNat := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [get8_ofList k l _ h0 hn]
  unfold EC.nth
  rw [if_pos (by positivity), Int.toNat_natCast]
  norm_cast

/-- A word of the array of a list of words (EasyCrypt's `get_of_list`). -/
theorem getW_ofList (k : ℕ) (l : List (BitVec (8 * k))) (i : ℤ) (h0 : 0 ≤ i)
    (hn : k * i + k ≤ n) : (ofList k l : BArray n).getW k (k * i) = EC.nth 0 l i := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn' : k * m + k ≤ n := by exact_mod_cast hn
  unfold getW EC.nth
  rw [if_pos h0, Int.toNat_natCast,
    JWord.ofBytes_congr (g := JWord.byte (l.getD m 0)), JWord.ofBytes_byte]
  intro j hj
  have e : ((k : ℤ) * (m : ℕ) + j).toNat = k * m + j := by
    rw [show ((k : ℤ) * (m : ℕ) + j) = ((k * m + j : ℕ) : ℤ) by push_cast; rfl]
    exact Int.toNat_natCast _
  have hk : 0 < k := by omega
  rw [get8_ofList k l _ (by positivity) (by exact_mod_cast (by omega : k * m + j < n)), e,
    Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- `darray`: a uniformly random array (what `randombytes` returns). -/
noncomputable def darray : SubProbability (BArray n) := SubProbability.uniform

end BArray

open Lean Elab Command in
/-- `jasmin_theory BArray32`: EasyCrypt's `require import BArray32` (the clone of the byte arrays
at size 32 that `jasmin2ec` generates): the namespace `BArray32` with `t`, `get64`, `set64`, …,
the read-after-write lemmas `get64_set64` (`_eq`, `_ne`), the words of the array of a list
`get64_of_list64` and extensionality `ext_eq64`. -/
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
    elabCommand (← `(theorem $(name "get" ("_of_list" ++ w)) (l : List (BitVec $wn)) (i : ℤ)
        (h0 : 0 ≤ i) (hn : $kq * i + $kq ≤ $n) :
        $(name "get" "") ($(name "of_list" "") l) i = GaudisCrypt.EC.nth 0 l i :=
      GaudisCrypt.Jasmin.BArray.getW_ofList $kq l i h0 (by exact_mod_cast hn)))
    -- an array that is a whole number of such words is determined by them
    let size := (s.drop 6).toString.toNat!
    if size % k == 0 then
      let m := Syntax.mkNumLit (toString (size / k))
      elabCommand (← `(theorem $(name "ext_eq" "") (a b : $t)
          (h : ∀ i : ℤ, 0 ≤ i → i < $m → $(name "get" "") a i = $(name "get" "") b i) : a = b :=
        GaudisCrypt.Jasmin.BArray.ext_getW $kq $m (by norm_num) a b
          (fun i h0 hi => h i h0 (by exact_mod_cast hi))))
  elabCommand (← `(noncomputable abbrev $(mkIdent `darray) : SubProbability $t :=
    GaudisCrypt.Jasmin.BArray.darray))
  elabCommand (← `(end $T))

end GaudisCrypt.Jasmin
