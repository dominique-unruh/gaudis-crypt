import GaudisCrypt.Examples.SHA3.Impl.Keccak_1600_ref
import GaudisCrypt.Examples.SHA3.Impl.JWordList
import GaudisCrypt.Examples.SHA3.Impl.Sponge1600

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
  parameter class of `Sponge1600.lean`, taken here as `[Sponge1600.Params]`.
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

Not ported yet: the bit/byte/block lemmas (`state2bits`, `state_r`, `state_c`, `addstate8_r`,
…), `addfinalbitE` and the lemmas on blocks after it, `spec_correct`.
-/

namespace GaudisCrypt.SHA3.Impl.Spec1600

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin Keccak_1600_ref JWordList Sponge1600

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

variable [Params]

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

variable [Params]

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

/-- `lemma squeezestateE`. -/
theorem squeezestateE (st : state) : squeezestate st = w64L2w8L (squeezestate64 st) := by
  rw [squeezestate, squeezestate64, state2w8L2w64L, ← take_w64L2w8L]
  rfl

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

variable [Params] [SpongePermutation]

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
