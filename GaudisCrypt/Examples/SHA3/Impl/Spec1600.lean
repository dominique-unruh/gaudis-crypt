import GaudisCrypt.Examples.SHA3.Impl.Keccak_1600_ref
import GaudisCrypt.Examples.SHA3.Impl.JWordList
import GaudisCrypt.Examples.SHA3.Impl.Sponge1600
import GaudisCrypt.Lib.EC.BitWordNth

/-!
# The byte-level specification of the sponge (EasyCrypt `proof/impl/Spec1600.ec`), first slice

The implementation proofs of the CCS 2019 SHA-3 development go through a specification `Spec`
over a state of 25 words, proven equivalent to the `Sponge` of the security proof on one side
(`spec_correct` of this file) and to the Jasmin code on the other
(`Keccak_1600_corr.lean`).  The port follows EasyCrypt's file; what is here so far is what the
first lemmas of `Keccak_1600_corr.lean` need.

Translation:
* `type state = W64.t Array25.t`, with the byte view `state200 : state -> WArray200.t` and its
  inverse `state25`.  Here the extracted code keeps the state as the byte array `BArray200.t`
  (the array model of today's `jasmin2ec`), read as words with `BArray200.get64` and as bytes
  with `BArray200.get8`, so `state` is that type and the two views are one.  The array theory
  `BArray200` is the one the extracted file declares (EasyCrypt's `Array25.ec` and
  `WArray200.ec` are files of their own, required by both).

* `op rate` with its axioms, and `clone import Sponge1600 as Spnge1600 with op rate = rate`: the
  parameters of the security proof with the class of `Sponge1600.lean` on them, `[Common.Params]
  [Sponge1600.Params]` (see there).
* `op addstate = Array25.map2 W64.(\`^\`)`: the exclusive or of the bytes, the same function on
  this state.  `addstate_getE` holds for every index (a word outside the array is `0` on both
  sides), so it has no hypothesis here.
* `state2w8L st = to_list (state200 st)` and `state2w64L st = to_list st` are the lists of the
  200 bytes and of the 25 words of the state.
* `op sponge_permutation : state -> state`, an abstract operator, is the field of the parameter
  class `SpongePermutation`.  The 2019 development has no functional specification of
  Keccak-f: the security proof's permutation and the implementation's are both assumed to
  compute this function (`perm_correct` here, `permutation_instantiation` in
  `Keccak_1600_corr.lean`).
* `w8L2state l = state25 (WArray200.of_list l)` and `w64L2state l = Array25.of_list W64.zero l`
  are the two readings `BArray200.of_list8` and `BArray200.of_list64` of a list as a state.

* The lemmas about blocks and capacities (`st0_r`, `addstate8_r`, `addstate_c`, `absorb_splitP`,
  `finalblockP`, `addfinalbitP`, …) are EasyCrypt's statements.  Their proofs compare bit lists
  bit by bit (`mkblock_ext`, `mkblock_xor`, `nth_state2bits`, `nth_w8L2bits`, `nth_mkpad`)
  where EasyCrypt goes through `map2`, `chunk` and `flatten`; EasyCrypt's lemmas that only
  serve those steps (`to_list_addstate8`, `pad2blocksE`, `block0star1P`, `chunk_r`, …) are not
  needed.  `head_pad2blocks` (the first block of a padded message is `mkblock (pad s)`) is
  ours.

Not ported yet: `spec_correct`.
-/

namespace GaudisCrypt.SHA3.Impl.Spec1600

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin Keccak_1600_ref JWordList Sponge1600
open EclibExtra Common

/-- EasyCrypt's `type state = W64.t Array25.t` (see the file's docstring). -/
abbrev state := BArray200.t

/-- `op st0 : state = Array25.create W64.zero`. -/
def st0 : state := fun _ => 0

/-- `lemma st0E`, as a fact about a word of `st0` (EasyCrypt's is about `st0` as a whole). -/
theorem st0E (i : ℤ) : BArray200.get64 st0 i = 0 := by
  unfold BArray200.get64 BArray.getW
  have h : ∀ j : ℤ, BArray.get8 st0 j = 0 := by
    intro j; unfold BArray.get8 st0; split <;> rfl
  simp only [h]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp [JWord.getLsbD_ofBytes]

/-- `op w8L2state`: the state of a list of bytes. -/
def w8L2state (l : List W8.t) : state := BArray200.of_list8 l

/-- `op w64L2state`: the state of a list of words. -/
def w64L2state (l : List W64.t) : state := BArray200.of_list64 l

/-- `lemma w8L2w64L2state`. -/
theorem w8L2w64L2state (l : List W8.t) : w64L2state (w8L2w64L l) = w8L2state l := by
  apply BArray.ext_get8
  intro i h0 hi
  have hr := Int.emod_nonneg i (show (8 : ℤ) ≠ 0 by norm_num)
  have hr' := Int.emod_lt_of_pos i (show (0 : ℤ) < 8 by norm_num)
  unfold w64L2state w8L2state
  rw [BArray.get8_ofList_nth 8 _ i h0 hi, BArray.get8_ofList_nth 1 _ i h0 hi, nth_w8L2w64L,
    JWord.byte_ofBytes _ (by omega)]
  simp only [Nat.cast_one, Int.ediv_one, Int.emod_one, Int.toNat_zero, JWord.byte_self]
  congr 1
  push_cast
  omega

/-- `state2w8L st`: the 200 bytes of the state. -/
def state2w8L (st : state) : List W8.t := mkseq (fun i => BArray200.get8 st i) 200

/-- `state2w64L st`: the 25 words of the state. -/
def state2w64L (st : state) : List W64.t := mkseq (fun i => BArray200.get64 st i) 25

/-- `lemma state2w8L2w64L`. -/
theorem state2w8L2w64L (st : state) : state2w8L st = w64L2w8L (state2w64L st) := by
  apply eq_from_nth 0
  · rw [state2w8L, size_mkseq, size_w64L2w8L, state2w64L, size_mkseq]; omega
  · rw [state2w8L, size_mkseq]
    intro i h0 hi
    have hr := Int.emod_nonneg i (show (8 : ℤ) ≠ 0 by norm_num)
    have hr' := Int.emod_lt_of_pos i (show (0 : ℤ) < 8 by norm_num)
    rw [nth_mkseq _ _ _ _ ⟨h0, by omega⟩, nth_w64L2w8L, state2w64L,
      nth_mkseq _ _ _ _ ⟨by omega, by omega⟩]
    change BArray.getW 1 st (1 * i) = JWord.byte (BArray.getW 8 st (8 * (i / 8))) (i % 8).toNat
    rw [BArray.getW_one, BArray.byte_getW _ _ _ (by omega)]
    congr 1; omega

/-- `lemma state_get8P`. -/
theorem state_get8P (st : state) (i : ℤ) (h : 0 ≤ i ∧ i < 200) :
    BArray200.get8 st i = nth 0 (state2w8L st) i := by
  rw [state2w8L, nth_mkseq _ _ _ _ h]

section

variable [Common.Params] [Sponge1600.Params]

/-! ## The rate in bytes and in words -/

/-- `op rate64`: the rate in 64-bit words. -/
def rate64 : ℤ := rate / 64

/-- `op rate8`: the rate in bytes. -/
def rate8 : ℤ := 8 * rate64

/-- `lemma rate64P`. -/
theorem rate64P : 64 * rate64 = rate := by
  have := rate_w64
  unfold rate64; omega

/-- `lemma rate64_bnds`. -/
theorem rate64_bnds : 0 < rate64 ∧ rate64 < 25 := by
  have := rate64P
  have := rate_bnds
  omega

/-- `lemma rate8P`. -/
theorem rate8P : 8 * rate8 = rate := by
  have := rate64P
  unfold rate8; omega

/-- `lemma rate8_bnds`. -/
theorem rate8_bnds : 0 < rate8 ∧ rate8 < 200 := by
  have := rate64_bnds
  unfold rate8; omega

end

/-! ## State addition -/

/-- `op addstate`: the exclusive or of two states. -/
def addstate (st1 st2 : state) : state := fun j => st1 j ^^^ st2 j

/-- `addstate8 st l`: the bytes `l` added to the state. -/
abbrev addstate8 (st : state) (l : List W8.t) : state := addstate st (w8L2state l)

/-- `addstate64 st l`: the words `l` added to the state. -/
abbrev addstate64 (st : state) (l : List W64.t) : state := addstate st (w64L2state l)

/-- `lemma addstate64_w8L`. -/
theorem addstate64_w8L (st : state) (l : List W8.t) :
    addstate64 st (w8L2w64L l) = addstate8 st l := by
  change addstate st (w64L2state (w8L2w64L l)) = _
  rw [w8L2w64L2state]

/-- A byte of the sum of two states. -/
theorem addstate_get8E (st1 st2 : state) (i : ℤ) :
    BArray.get8 (addstate st1 st2) i = BArray.get8 st1 i ^^^ BArray.get8 st2 i := by
  unfold BArray.get8 addstate
  split <;> simp

/-- A word of any size of the sum of two states. -/
theorem addstate_getWE (k : ℕ) (st1 st2 : state) (i : ℤ) :
    BArray.getW k (addstate st1 st2) i = BArray.getW k st1 i ^^^ BArray.getW k st2 i := by
  unfold BArray.getW
  rw [← JWord.ofBytes_xor]
  simp only [addstate_get8E]

/-- `lemma addstate_getE` (see the file's docstring). -/
theorem addstate_getE (st1 st2 : state) (i : ℤ) :
    BArray200.get64 (addstate st1 st2) i = BArray200.get64 st1 i ^^^ BArray200.get64 st2 i :=
  addstate_getWE 8 st1 st2 (8 * i)

/-- `addstate_getE` for a byte, read as the extracted code reads it. -/
theorem addstate_getE8 (st1 st2 : state) (i : ℤ) :
    BArray200.get8 (addstate st1 st2) i = BArray200.get8 st1 i ^^^ BArray200.get8 st2 i :=
  addstate_getWE 1 st1 st2 (1 * i)

/-- `lemma addstate64_getE`. -/
theorem addstate64_getE (st : state) (l : List W64.t) (i : ℤ) (h : 0 ≤ i ∧ i < 25) :
    BArray200.get64 (addstate64 st l) i = BArray200.get64 st i ^^^ nth 0 l i := by
  rw [addstate_getE, w64L2state, BArray200.get64_of_list64 l i h.1 (by omega)]

/-- `lemma addstate64_getE_out`. -/
theorem addstate64_getE_out (st : state) (l : List W64.t) (i : ℤ) (h : size l ≤ i) :
    BArray200.get64 (addstate64 st l) i = BArray200.get64 st i := by
  have hs := size_ge0 l
  by_cases hi : i < 25
  · rw [addstate64_getE _ _ _ ⟨by omega, hi⟩, nth_out _ _ _ (by omega), JWord.xor_zero]
  · have h0 : BArray200.get64 (w64L2state l) i = 0 := BArray.getW_out 8 _ _ (by omega)
    rw [addstate_getE, h0, JWord.xor_zero]

/-- `lemma addstate64_rcons`. -/
theorem addstate64_rcons (st : state) (l : List W64.t) (x : W64.t) (h : size l < 25) :
    addstate64 st (rcons l x) =
      BArray200.set64 (addstate64 st l) (size l) (BArray200.get64 st (size l) ^^^ x) := by
  have hs := size_ge0 l
  apply BArray200.ext_eq64
  intro i h0 hi
  rw [BArray200.get64_set64 _ _ _ _ hs (by omega), addstate64_getE _ _ _ ⟨h0, hi⟩, nth_rcons]
  by_cases e : size l = i
  · rw [if_pos e, if_neg (by omega), if_pos e.symm, e]
  · rw [if_neg e, addstate64_getE _ _ _ ⟨h0, hi⟩]
    by_cases h1 : i < size l
    · rw [if_pos h1]
    · rw [if_neg h1, if_neg (Ne.symm e), nth_out _ _ _ (by omega)]

/-- `lemma addstate64_rconsE`. -/
theorem addstate64_rconsE (i : ℤ) (st : state) (l : List W64.t) (x : W64.t) (hi : i = size l)
    (h : i < 25) :
    addstate64 st (rcons l x) =
      BArray200.set64 (addstate64 st l) i (BArray200.get64 st i ^^^ x) := by
  subst hi; exact addstate64_rcons st l x h

/-- `state_xor8 st i x`: the byte `x` added to the byte `i` of the state.  It is what the
extracted code writes (`state[:u8 i] ^= x`), so EasyCrypt's `upd8` and `upd8_state_xor8`, which
relate the two, are not needed. -/
abbrev state_xor8 (st : state) (i : ℤ) (x : W8.t) : state :=
  BArray200.set8 st i (BArray200.get8 st i ^^^ x)

/-- `lemma addstate8_get8E`. -/
theorem addstate8_get8E (st : state) (l : List W8.t) (i : ℤ) (h : 0 ≤ i ∧ i < 200) :
    BArray200.get8 (addstate8 st l) i = BArray200.get8 st i ^^^ nth 0 l i := by
  rw [addstate_getE8, w8L2state, BArray200.get8_of_list8 l i h.1 (by omega)]

/-- `lemma addstate8_get8E_out`. -/
theorem addstate8_get8E_out (st : state) (l : List W8.t) (i : ℤ) (h : size l ≤ i) :
    BArray200.get8 (addstate8 st l) i = BArray200.get8 st i := by
  have hs := size_ge0 l
  by_cases hi : i < 200
  · rw [addstate8_get8E _ _ _ ⟨by omega, hi⟩, nth_out _ _ _ (by omega), JWord.xor_zero]
  · have h0 : BArray200.get8 (w8L2state l) i = 0 := BArray.getW_out 1 _ _ (by omega)
    rw [addstate_getE8, h0, JWord.xor_zero]

/-- `lemma addstate8_rcons`. -/
theorem addstate8_rcons (st : state) (l : List W8.t) (x : W8.t) (h : size l < 200) :
    addstate8 st (rcons l x) = state_xor8 (addstate8 st l) (size l) x := by
  have hs := size_ge0 l
  apply BArray200.ext_eq8
  intro i h0 hi
  rw [BArray200.get8_set8 _ _ _ _ hs (by omega), addstate8_get8E _ _ _ ⟨h0, hi⟩, nth_rcons]
  by_cases e : size l = i
  · rw [if_pos e, if_neg (by omega), if_pos e.symm, addstate8_get8E_out _ _ _ (le_refl _), e]
  · rw [if_neg e, addstate8_get8E _ _ _ ⟨h0, hi⟩]
    by_cases h1 : i < size l
    · rw [if_pos h1]
    · rw [if_neg h1, if_neg (Ne.symm e), nth_out _ _ _ (by omega)]

/-- `lemma addstate8_rconsE`. -/
theorem addstate8_rconsE (i : ℤ) (st : state) (l : List W8.t) (x : W8.t) (hi : i = size l)
    (h : i < 200) : addstate8 st (rcons l x) = state_xor8 (addstate8 st l) i x := by
  subst hi; exact addstate8_rcons st l x h

/-- `lemma addstate64_nil`. -/
theorem addstate64_nil (st : state) : addstate64 st [] = st := by
  apply BArray200.ext_eq64
  intro i h0 hi
  rw [addstate64_getE _ _ _ ⟨h0, hi⟩, nth_out _ _ _ (by simp [size]), JWord.xor_zero]

/-- `lemma addstate8_nil`. -/
theorem addstate8_nil (st : state) : addstate8 st [] = st := by
  rw [← addstate64_w8L, w8L2w64L_nil, addstate64_nil]

/-! ## Absorbing -/

section

variable [Common.Params] [Sponge1600.Params]

/-- `op absorb_split`: the first block of a message and the rest. -/
def absorb_split (m : List W8.t) : List W8.t × List W8.t := (take rate8 m, drop rate8 m)

/-- `lemma size_absorb_split2`. -/
theorem size_absorb_split2 (m : List W8.t) (h : rate8 ≤ size m) :
    size (absorb_split m).2 = size m - rate8 := by
  have := rate8_bnds
  unfold absorb_split drop size at *
  simp only [List.length_drop]
  omega

/-- `op absorb_final`: the final block, with the byte that holds the first padding bit. -/
def absorb_final (lbyte : W8.t) (m : List W8.t) : List W8.t := m ++ [lbyte]

/-- `op addfinalbit`: the last bit of the padding (the "rate" bit) added to the state. -/
def addfinalbit (st : state) : state := state_xor8 st (rate8 - 1) (W8.of_int 128)

/-- `op addfinalblock`: the final block with its padding added to the state. -/
def addfinalblock (st : state) (l : List W8.t) : state := addfinalbit (addstate8 st l)

/-! ## Squeezing -/

/-- `op squeezestate`: the first `rate8` bytes of the state. -/
def squeezestate (st : state) : List W8.t := take rate8 (state2w8L st)

/-- `lemma size_squeezestate`. -/
theorem size_squeezestate (st : state) : size (squeezestate st) = rate8 := by
  have := rate8_bnds
  rw [squeezestate, size_take _ _ (by omega), state2w8L, size_mkseq]
  split_ifs <;> omega

/-- `op squeezestate64`: the first `rate64` words of the state. -/
def squeezestate64 (st : state) : List W64.t := take rate64 (state2w64L st)

/-- `lemma size_squeezestate64`. -/
theorem size_squeezestate64 (st : state) : size (squeezestate64 st) = rate64 := by
  have := rate64_bnds
  rw [squeezestate64, size_take _ _ (by omega), state2w64L, size_mkseq]
  split_ifs <;> omega

omit [Sponge1600.Params] in
/-- `lemma squeezestateE`. -/
theorem squeezestateE (st : state) : squeezestate st = w64L2w8L (squeezestate64 st) := by
  rw [squeezestate, squeezestate64, state2w8L2w64L, ← take_w64L2w8L]
  rfl

end

/-! ## Bits, blocks and capacities -/

/-- `op state2bits`: the 1600 bits of the state. -/
def state2bits (st : state) : List Bool := w8L2bits (state2w8L st)

/-- `lemma size_state2bits`. -/
theorem size_state2bits (st : state) : size (state2bits st) = 1600 := by
  rw [state2bits, size_w8L2bits, state2w8L, size_mkseq]
  omega

/-- A bit of the state. -/
theorem nth_state2bits (st : state) (i : ℤ) (h : 0 ≤ i ∧ i < 1600) :
    nth false (state2bits st) i = (BArray200.get8 st (i / 8)).getLsbD (i % 8).toNat := by
  rw [state2bits, nth_w8L2bits, state2w8L, nth_mkseq _ _ _ _ ⟨by omega, by omega⟩]

/-- A byte of the initial state. -/
theorem st0_get8E (i : ℤ) : BArray200.get8 st0 i = 0 := by
  change BArray.getW 1 st0 (1 * i) = 0
  rw [BArray.getW_one]
  unfold BArray.get8 st0
  split <;> rfl

/-- `lemma state2bits0`. -/
theorem state2bits0 : state2bits st0 = nseq 1600 false := by
  apply eq_from_nth false
  · rw [size_state2bits, size_nseq]; omega
  · intro i h0 hi
    rw [size_state2bits] at hi
    rw [nth_state2bits _ _ ⟨h0, hi⟩, st0_get8E, nth_nseq_dflt]
    simp

/-- The list `l` cut or filled with zeros to `n` elements, read below `n`. -/
theorem nth_take_cat_nseq (l : List W8.t) (n k : ℤ) (hn : 0 ≤ n) (h : k < n) :
    nth 0 (take n l ++ nseq (n - size l) 0) k = nth 0 l k := by
  have hs := size_ge0 l
  rw [nth_cat, size_take _ _ hn]
  split_ifs <;> first
    | exact nth_take _ _ _ _ hn h
    | omega
    | rw [nth_nseq_dflt, nth_out _ _ _ (by omega)]

section

variable [Common.Params] [Sponge1600.Params]

omit [Sponge1600.Params] in
theorem r_eq : r = rate := rfl

theorem c_eq : c = 1600 - rate := Sponge1600.Params.c_eq

omit [Sponge1600.Params] in
/-- Blocks of bit lists that agree below `r` are equal. -/
theorem mkblock_ext (a b : List Bool)
    (h : ∀ i, 0 ≤ i → i < r → nth false a i = nth false b i) : mkblock a = mkblock b :=
  BitWord.mkword_ext a b h

omit [Sponge1600.Params] in
/-- `lemma mkblock_xor`, bit by bit: EasyCrypt's is `mkblock l1 +^ mkblock l2 = mkblock (map2
Bool.(^^) l1 l2)` for lists of size `r`. -/
theorem mkblock_xor (a b d : List Bool)
    (h : ∀ i, 0 ≤ i → i < r → nth false d i = xor (nth false a i) (nth false b i)) :
    mkblock a +^ mkblock b = mkblock d :=
  BitWord.mkword_xor a b d h

omit [Sponge1600.Params] in
/-- Capacities of bit lists that agree below `c` are equal. -/
theorem mkcapacity_ext (a b : List Bool)
    (h : ∀ i, 0 ≤ i → i < c → nth false a i = nth false b i) : mkcapacity a = mkcapacity b :=
  BitWord.mkword_ext a b h

/-- `op state_r`: the block of the state, its first `r` bits. -/
def state_r (st : state) : block := mkblock (take r (state2bits st))

/-- `op w8L2block`: the block of a list of bytes, cut or filled with zeros. -/
def w8L2block (l : List W8.t) : block :=
  mkblock (w8L2bits (take rate8 l ++ nseq (rate8 - size l) 0))

/-- `op state_c`: the capacity of the state, its bits from `r` on. -/
def state_c (st : state) : capacity := mkcapacity (drop r (state2bits st))

omit [Sponge1600.Params] in
/-- `lemma st0_r`. -/
theorem st0_r : state_r st0 = b0 := by
  rw [state_r, state2bits0, b0P]
  apply mkblock_ext
  intro i h0 hi
  rw [nth_take _ _ _ _ ge0_r hi, nth_nseq_dflt, nth_nseq_dflt]

omit [Sponge1600.Params] in
/-- `lemma c0P`. -/
theorem c0P : c0 = mkcapacity (nseq c false) := by
  apply List.Vector.ext
  intro i
  simp only [c0, mkcapacity, BitWord.zerow, BitWord.mkword, nseq, List.Vector.get_replicate,
    List.Vector.get_ofFn, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

omit [Sponge1600.Params] in
/-- `lemma st0_c`. -/
theorem st0_c : state_c st0 = c0 := by
  rw [state_c, state2bits0, c0P]
  apply mkcapacity_ext
  intro i h0 hi
  rw [nth_drop _ _ _ _ ge0_r h0, nth_nseq_dflt, nth_nseq_dflt]

/-- `lemma addstate8_r`. -/
theorem addstate8_r (st : state) (l : List W8.t) :
    state_r (addstate8 st l) = state_r st +^ w8L2block l := by
  have hr : r = rate := rfl
  have h8 := rate8P
  have hb := rate8_bnds
  unfold state_r w8L2block
  symm
  apply mkblock_xor
  intro i h0 hi
  rw [nth_take _ _ _ _ ge0_r hi, nth_take _ _ _ _ ge0_r hi,
    nth_state2bits _ _ ⟨h0, by omega⟩, nth_state2bits _ _ ⟨h0, by omega⟩, nth_w8L2bits,
    addstate8_get8E _ _ _ ⟨by omega, by omega⟩, BitVec.getLsbD_xor,
    nth_take_cat_nseq _ _ _ (by omega) (by omega)]

/-- `lemma addstate_c`. -/
theorem addstate_c (st : state) (l : List W8.t) (h : size l ≤ rate8) :
    state_c (addstate8 st l) = state_c st := by
  have hr : r = rate := rfl
  have hc : c = 1600 - rate := c_eq
  have h8 := rate8P
  have hb := rate_bnds
  unfold state_c
  apply mkcapacity_ext
  intro i h0 hi
  rw [nth_drop _ _ _ _ ge0_r h0, nth_drop _ _ _ _ ge0_r h0,
    nth_state2bits _ _ ⟨by omega, by omega⟩, nth_state2bits _ _ ⟨by omega, by omega⟩,
    addstate8_get8E_out _ _ _ (by omega)]

/-- `op match_state`: a block and a capacity are those of a state. -/
def match_state (x : block × capacity) (st : state) : Prop := x = (state_r st, state_c st)

omit [Sponge1600.Params] in
/-- `lemma match_state_r`. -/
theorem match_state_r (x : block × capacity) (st : state) (h : match_state x st) :
    x.1 = state_r st := by rw [h]

omit [Sponge1600.Params] in
/-- `lemma match_state_c`. -/
theorem match_state_c (x : block × capacity) (st : state) (h : match_state x st) :
    x.2 = state_c st := by rw [h]

end

/-! ## Padding and the blocks of a message -/

section

variable [Common.Params] [Sponge1600.Params]

omit [Sponge1600.Params] in
/-- A bit of the padding. -/
theorem nth_mkpad (n j : ℤ) : nth false (mkpad n) j = decide (j = 0 ∨ j = num0 n + 1) := by
  have hz := num0_ge0 n
  unfold mkpad nth rcons nseq
  by_cases h0 : 0 ≤ j
  · rw [if_pos h0]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    cases k with
    | zero => simp
    | succ k =>
      rw [Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_append]
      simp only [List.length_replicate]
      by_cases h1 : k < (num0 n).toNat
      · rw [if_pos h1, List.getElem?_replicate, if_pos h1, Option.getD_some]
        exact (decide_eq_false (by omega)).symm
      · rw [if_neg h1]
        by_cases h2 : k = (num0 n).toNat
        · rw [h2, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact (decide_eq_true (Or.inr (by omega))).symm
        · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega),
            Option.getD_none]
          exact (decide_eq_false (by omega)).symm
  · rw [if_neg h0]
    exact (decide_eq_false (by omega)).symm

omit [Sponge1600.Params] in
/-- The first block of a padded message, by its bits. -/
theorem head_pad2blocks (s : List Bool) : head b0 (pad2blocks s) = mkblock (pad s) := by
  have hr := gt0_r
  have hs : r ≤ size (pad s) := by
    rw [size_pad]
    have := size_ge0 s
    have : 0 ≤ (size s + 1) / r := Int.ediv_nonneg (by omega) hr.le
    nlinarith
  simp only [pad2blocks, bits2blocks, Function.comp_apply, chunk]
  rw [chunk_cons' r _ hr hs]
  change mkblock (take r (pad s)) = _
  apply mkblock_ext
  intro i h0 hi
  rw [nth_take _ _ _ _ hr.le hi]

omit [Sponge1600.Params] in
/-- `lemma behead_pad2blocks`. -/
theorem behead_pad2blocks (m : List Bool) (h : r ≤ size m) :
    behead (pad2blocks m) = pad2blocks (drop r m) := by
  have hr := gt0_r
  have hs : r ≤ size (pad m) := by
    rw [pad, size_cat]; have := size_ge0 (mkpad (size m)); omega
  simp only [pad2blocks, bits2blocks, Function.comp_apply, chunk]
  rw [chunk_cons' r _ hr hs]
  change List.map mkblock (BitChunking.chunk r (drop r (pad m))) = _
  congr 2
  have e : size (drop r m) = size m - r := by rw [size_drop _ _ hr.le]; omega
  unfold pad
  rw [e]
  have en : num0 (size m - r) = num0 (size m) := by
    unfold num0
    rw [show -(size m - r + 2) = -(size m + 2) + r by ring, Int.add_emod_right]
  unfold mkpad
  rw [en]
  unfold drop size at *
  rw [List.drop_append_of_le_length (by omega)]

/-- `lemma absorb_splitP`. -/
theorem absorb_splitP (mbits : List Bool) (m : List W8.t) (h : rate8 ≤ size m) :
    w8L2block (absorb_split m).1 = head b0 (pad2blocks (w8L2bits m ++ mbits)) := by
  have hr : r = rate := rfl
  have h8 := rate8P
  have hb := rate8_bnds
  have hsb := size_ge0 mbits
  rw [head_pad2blocks]
  simp only [w8L2block, absorb_split]
  apply mkblock_ext
  intro i h0 hi
  rw [nth_w8L2bits, nth_take_cat_nseq _ _ _ (by omega) (by omega),
    nth_take _ _ _ _ (by omega) (by omega), pad, nth_cat,
    if_pos (by rw [size_cat, size_w8L2bits]; omega), nth_cat,
    if_pos (by rw [size_w8L2bits]; omega), nth_w8L2bits]

/-- `lemma addfullblockP`. -/
theorem addfullblockP (mbits : List Bool) (blk : block) (st : state) (m : List W8.t)
    (h : rate8 ≤ size m) (hst : blk = state_r st) :
    state_r (addstate8 st (absorb_split m).1) =
      blk +^ head b0 (pad2blocks (w8L2bits m ++ mbits)) := by
  rw [addstate8_r, ← hst, absorb_splitP mbits m h]

/-- `op block0star1`: the block of the last padding bit. -/
def block0star1 : block := mkblock (nseq (rate - 1) false ++ [true])

/-- A bit of `block0star1`. -/
theorem nth_block0star1 (i : ℤ) (h : 0 ≤ i ∧ i < rate) :
    nth false (nseq (rate - 1) false ++ [true]) i = decide (i = rate - 1) := by
  have hb := rate_bnds
  rw [nth_cat, size_nseq]
  split_ifs with h1
  · rw [nth_nseq_dflt]
    exact (decide_eq_false (by omega)).symm
  · rw [show i - max 0 (rate - 1) = 0 by omega]
    exact (decide_eq_true (by omega)).symm

/-- `op trail_byte`: the byte of the message's last bits and the first padding bit. -/
def trail_byte (mbits : List Bool) : W8.t := bits2w (mbits ++ [true])

/-- `lemma finalblockP`. -/
theorem finalblockP (mbits : List Bool) (m : List W8.t) (hmb : size mbits < 6)
    (hm : size m < rate8) :
    w8L2block (absorb_final (trail_byte mbits) m) +^ block0star1 =
      head b0 (pad2blocks (w8L2bits m ++ mbits)) := by
  have hr : r = rate := rfl
  have h8 := rate8P
  have hb := rate8_bnds
  have hsm := size_ge0 m
  have hsb := size_ge0 mbits
  rw [head_pad2blocks]
  unfold w8L2block block0star1
  apply mkblock_xor
  intro i h0 hi
  have hs : size (w8L2bits m ++ mbits) = 8 * size m + size mbits := by
    rw [size_cat, size_w8L2bits]
  have hn0 : num0 (8 * size m + size mbits) = r - (8 * size m + size mbits) - 2 := by
    unfold num0
    rw [show -(8 * size m + size mbits + 2) = (r - (8 * size m + size mbits) - 2) + (-1) * r
      by ring, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have e1 : size [trail_byte mbits] = 1 := rfl
  have e2 : size [true] = 1 := rfl
  rw [nth_w8L2bits, nth_take_cat_nseq _ _ _ (by omega) (by omega),
    nth_block0star1 i ⟨h0, by omega⟩, pad, nth_cat, hs, nth_mkpad, hn0]
  unfold absorb_final
  rw [nth_cat (0 : W8.t)]
  by_cases c1 : i / 8 < size m
  · rw [if_pos (by omega), if_pos c1, nth_cat, if_pos (by rw [size_w8L2bits]; omega),
      nth_w8L2bits, decide_eq_false (by omega), Bool.xor_false]
  · rw [if_neg c1]
    by_cases c2 : i / 8 = size m
    · have e0 : nth (0 : W8.t) [trail_byte mbits] (i / 8 - size m) = trail_byte mbits := by
        rw [show i / 8 - size m = 0 by omega]; rfl
      rw [e0]
      unfold trail_byte
      rw [getLsbD_bits2w, decide_eq_true (show (i % 8).toNat < 8 by omega), Bool.true_and,
        Int.toNat_of_nonneg (by omega), nth_cat false mbits]
      by_cases d1 : i % 8 < size mbits
      · rw [if_pos (by omega), if_pos d1, nth_cat, if_neg (by rw [size_w8L2bits]; omega),
          size_w8L2bits, show i - 8 * size m = i % 8 by omega, decide_eq_false (by omega),
          Bool.xor_false]
      · rw [if_neg (by omega), if_neg d1]
        by_cases d2 : i % 8 = size mbits
        · rw [show i % 8 - size mbits = 0 by omega, decide_eq_true (Or.inl (by omega)),
            decide_eq_false (by omega)]
          rfl
        · rw [nth_out _ _ _ (by omega), Bool.false_xor]
          by_cases d3 : i = rate - 1
          · rw [decide_eq_true (Or.inr (by omega)), decide_eq_true d3]
          · rw [decide_eq_false (by omega), decide_eq_false d3]
    · have z : ∀ b, (0 : W8.t).getLsbD b = false := fun b => by simp
      rw [nth_out (0 : W8.t) _ _ (by omega), if_neg (by omega), z, Bool.false_xor]
      by_cases d3 : i = rate - 1
      · rw [decide_eq_true (Or.inr (by omega)), decide_eq_true d3]
      · rw [decide_eq_false (by omega), decide_eq_false d3]

omit [Common.Params] [Sponge1600.Params] in
/-- The bits of the byte `128`. -/
theorem getLsbD_128 (b : ℕ) (h : b < 8) : (W8.of_int 128).getLsbD b = decide (b = 7) := by
  interval_cases b <;> rfl

/-- `lemma addfinalbitE`. -/
theorem addfinalbitE (st : state) :
    addfinalbit st = addstate8 st (nseq (rate8 - 1) 0 ++ [W8.of_int 128]) := by
  have hb := rate8_bnds
  have e1 : size [W8.of_int 128] = 1 := rfl
  unfold addfinalbit
  apply BArray200.ext_eq8
  intro i h0 hi
  rw [BArray200.get8_set8 _ _ _ _ (by omega) (by omega), addstate8_get8E _ _ _ ⟨h0, hi⟩,
    nth_cat, size_nseq]
  by_cases c : rate8 - 1 = i
  · rw [if_pos c, if_neg (by omega), show i - max 0 (rate8 - 1) = 0 by omega, c]
    rfl
  · rw [if_neg c]
    by_cases d : i < max 0 (rate8 - 1)
    · rw [if_pos d, nth_nseq_dflt, JWord.xor_zero]
    · rw [if_neg d, nth_out _ _ _ (by omega), JWord.xor_zero]

/-- `lemma addfinalbitP`. -/
theorem addfinalbitP (st : state) : state_r (addfinalbit st) = state_r st +^ block0star1 := by
  have hr : r = rate := rfl
  have h8 := rate8P
  have hb := rate8_bnds
  unfold state_r block0star1 addfinalbit
  symm
  apply mkblock_xor
  intro i h0 hi
  rw [nth_take _ _ _ _ ge0_r hi, nth_take _ _ _ _ ge0_r hi,
    nth_state2bits _ _ ⟨h0, by omega⟩, nth_state2bits _ _ ⟨h0, by omega⟩,
    nth_block0star1 i ⟨h0, by omega⟩, BArray200.get8_set8 _ _ _ _ (by omega) (by omega)]
  by_cases c : rate8 - 1 = i / 8
  · rw [if_pos c, BitVec.getLsbD_xor, c, getLsbD_128 _ (by omega)]
    congr 1
    by_cases d : i = rate - 1
    · rw [decide_eq_true d, decide_eq_true (by omega)]
    · rw [decide_eq_false d, decide_eq_false (by omega)]
  · rw [if_neg c, decide_eq_false (by omega), Bool.xor_false]

/-- `lemma addfinalblock_r`. -/
theorem addfinalblock_r (mbits : List Bool) (st : state) (m : List W8.t)
    (hmb : size mbits < 6) (hm : size m < rate8) :
    state_r (addfinalblock st (absorb_final (trail_byte mbits) m)) =
      state_r st +^ head b0 (pad2blocks (w8L2bits m ++ mbits)) := by
  unfold addfinalblock
  rw [addfinalbitP, addstate8_r, ← BitWord.xorwA, finalblockP mbits m hmb hm]

/-- `lemma addfinalbit_c`. -/
theorem addfinalbit_c (st : state) : state_c (addfinalbit st) = state_c st := by
  have hr : r = rate := rfl
  have hc : c = 1600 - rate := c_eq
  have h8 := rate8P
  have hb := rate8_bnds
  unfold state_c addfinalbit
  apply mkcapacity_ext
  intro i h0 hi
  rw [nth_drop _ _ _ _ ge0_r h0, nth_drop _ _ _ _ ge0_r h0,
    nth_state2bits _ _ ⟨by omega, by omega⟩, nth_state2bits _ _ ⟨by omega, by omega⟩,
    BArray200.get8_set8_ne _ _ _ _ (by omega)]

/-- `lemma size_absorb_split1`. -/
theorem size_absorb_split1 (m : List W8.t) (h : rate8 ≤ size m) :
    size (absorb_split m).1 = rate8 := by
  have := rate8_bnds
  simp only [absorb_split]
  rw [size_take _ _ (by omega)]
  split_ifs <;> omega

/-- `lemma size_pad2blocks8`. -/
theorem size_pad2blocks8 (mbits : List Bool) (m : List W8.t) (h : size mbits < 6) :
    size (pad2blocks (w8L2bits m ++ mbits)) = size m / rate8 + 1 := by
  have hr : r = rate := rfl
  have h8 := rate8P
  have hb := rate8_bnds
  have hsm := size_ge0 m
  have hsb := size_ge0 mbits
  rw [size_pad2blocks, size_cat, size_w8L2bits, hr, ← h8]
  congr 1
  have hq := Int.emod_add_mul_ediv (size m) rate8
  have ht0 := Int.emod_nonneg (size m) (by omega : rate8 ≠ 0)
  have ht1 := Int.emod_lt_of_pos (size m) hb.1
  exact ((Int.ediv_emod_unique (by omega : 0 < 8 * rate8)).mpr
    ⟨by linarith [hq], by omega, by omega⟩ :
      _ ∧ (8 * size m + size mbits + 1) % (8 * rate8) =
        8 * (size m % rate8) + size mbits + 1).1

/-- `lemma behead_pad2blocks8`. -/
theorem behead_pad2blocks8 (mbits : List Bool) (m : List W8.t) (h : rate8 ≤ size m) :
    behead (pad2blocks (w8L2bits m ++ mbits)) =
      pad2blocks (w8L2bits (absorb_split m).2 ++ mbits) := by
  have hr : r = rate := rfl
  have h8 := rate8P
  have hb := rate8_bnds
  have hsb := size_ge0 mbits
  have hsz := size_w8L2bits m
  rw [behead_pad2blocks _ (by rw [size_cat, size_w8L2bits]; omega)]
  congr 1
  simp only [absorb_split]
  rw [← drop_w8L2bits, hr, ← h8]
  unfold drop size at *
  rw [List.drop_append_of_le_length (by omega)]

/-- `lemma size_pad2blocks8_ge`. -/
theorem size_pad2blocks8_ge (x : ℤ) (m : List W8.t) (mbits : List Bool) (h : size mbits < 6) :
    x ≤ size (pad2blocks (w8L2bits m ++ mbits)) ↔ x * rate8 - rate8 ≤ size m := by
  have hb := rate8_bnds
  rw [size_pad2blocks8 _ _ h, show x * rate8 - rate8 = (x - 1) * rate8 by ring,
    ← Int.le_ediv_iff_mul_le hb.1]
  omega

/-- `lemma needed_blocks8P`. -/
theorem needed_blocks8P (n x : ℤ) : x < (8 * n + r - 1) / r ↔ 0 < n - x * rate8 := by
  have hr : r = rate := rfl
  have h8 := rate8P
  have hb := rate8_bnds
  have e : (x + 1) * r = 8 * (x * rate8) + r := by rw [hr, ← h8]; ring
  rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le gt0_r, e]
  omega

end

/-! ## The sponge permutation and the byte-level specification -/

/-- EasyCrypt's abstract `op sponge_permutation : state -> state`: the bridge between the
idealized permutation of the security proof and the Keccak-f[1600] of the implementation (see
the file's docstring). -/
class SpongePermutation where
  sponge_permutation : state → state

/-- `op sponge_permutation`. -/
def sponge_permutation [SpongePermutation] : state → state :=
  SpongePermutation.sponge_permutation

section

variable [Common.Params] [Sponge1600.Params] [SpongePermutation]

-- EasyCrypt's `module Spec`: the sponge on bytes, with the permutation as a function.
module Spec {
  proc f (trail_byte : W8.t, m : List W8.t, outlen : ℤ) : (List W8.t) {
    var result : List W8.t, l : List W8.t, st : state;
    result <- [];
    st <- st0;
    -- ABSORB
    while (rate8 ≤ size $m) {
      l, m <- absorb_split $m;
      st <- addstate8 $st $l;
      st <- sponge_permutation $st;
    }
    st <- addfinalblock $st (absorb_final $trail_byte $m);
    -- SQUEEZE
    while (rate8 < $outlen) {
      st <- sponge_permutation $st;
      l <- squeezestate $st;
      result <- $result ++ $l;
      outlen <- $outlen - rate8;
    }
    st <- sponge_permutation $st;
    l <- squeezestate $st;
    result <- $result ++ take $outlen $l;
    return $result
  };
}

end

end GaudisCrypt.SHA3.Impl.Spec1600
