import GaudisCrypt.Examples.SHA3.Impl.Jasmin.Spec1600
import GaudisCrypt.Lib.Jasmin.JTactics
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.ECWhile
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.PHoareConseqProc
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECWhileRel

/-!
# The Jasmin sponge computes its specification (EasyCrypt `proof/impl/keccak_1600_corr.ec`)

`Keccak_1600_ref.lean` is the extracted reference implementation; this file proves its
procedures against the operators of `Spec1600.lean`, as EasyCrypt's does: for each leaf
procedure a Hoare triple (`_spec_h`), its termination (`_spec_ll`) and the two together
(`_spec`), then `spec_correct`, the equivalence of `Spec.f` and `M.__keccak_1600`.

The whole file is ported: the lemmas of the five leaf procedures `M.st0`, `M.add_full_block`,
`M.add_final_block`, `M.xtr_full_block`, `M.xtr_bytes` (`_spec_h`, `_spec_ll`, `_spec` each) and
`spec_correct`.

Translation:
* EasyCrypt's `while (0 <= i <= 25 /\ forall k, 0 <= k < i => state.[k] = W64.zero)` is
  `hoare_while` with that invariant, the words read with `BArray200.get64`.
* `apply Array25.ext_eq` (an array is its words) is `BArray200.ext_eq64`.
* `islossless; while true (25 - i)` is `phoare_proc; phoare_while True ((25 - §i).toNat)`.
* `#[4:]pre`, `#[/1,4:-1]pre`, `#[/:-2]post` in a condition (a selection of the conjuncts of
  the precondition or the postcondition) are written out.
* `seq n : P` is `hoare_seq n : (P)`; `exists* e; elim* => x` is `stmt_exists* e; intro x`.  It
  adds `e = x` as the last conjunct of the precondition, EasyCrypt as the first: the selections
  above are written accordingly.
* The Jasmin code has a variable `state`, and the specification a type `state`.  A condition
  reads a variable by its name, which must not be a constant's that occurs in the goal: the
  type is `Spec1600.state` here (`open Spec1600 hiding state`).
* A variable of the code with the name of a constant (`rate64` in `M.xtr_full_block`): in a
  condition the name is the variable, as in EasyCrypt, and the constant is written with its
  namespace (`W64.to_uint §rate64 = Spec1600.rate64`).
* `ecall {2} (h e₁ … eₙ)` with `h` a specification `phoare[ f : P ==> Q ] = 1` is
  `equiv_ecall{2} (h §e₁{2} … §eₙ{2})`, and `call {2} st0_spec` is `equiv_call{2} st0_spec`
  (`Logic/ECEcallOneSided.lean`).  As in EasyCrypt, the memory is known unchanged after a call
  of a procedure that does not write it.
* `axiom permutation_instantiation` (in EasyCrypt's `section`) is a hypothesis of
  `spec_correct`.
* `upd8 W8.(\`^\`) st i x` (what the code writes) and `state_xor8 st i x` (the specification)
  are one term here, so `upd8_state_xor8` is no step.
* `progress` and the goals it numbers (`H3`, …): the conditions are introduced by name
  (`rintro`), the equations between variables substituted, and each of EasyCrypt's bullets is
  one step here, with its `rewrite` chain kept.
* `W64.modulus` is `2 ^ 64`; `to_uint_shr` on Jasmin's shift by a byte is `W64.shr_div`.

Gap list:
* GAP 1 (closed 2026-12-07): EasyCrypt's `conseq st0_spec_ll st0_spec_h`, a `phoare … = 1` of a
  procedure from its termination and its Hoare triple, is `phoare_conseq st0_spec_ll st0_spec_h`
  (`Logic/PHoareConseqProc.lean`).
* GAP 2 (closed 2026-12-07): EasyCrypt's `have Wbnds := W64.to_uint_cmp.` before `proc` made
  `stmt_sp` and `hoare_auto` reach the recursion limit: their closers called Lean's `trivial`,
  whose `contradiction` evaluates a closed hypothesis by `decide` (here over the `2 ^ 64` words).
  They call `ec_trivial` now (`Logic/ECTrivial.lean`), and the fact is stated as in EasyCrypt.
-/

namespace GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_corr

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin Keccak_1600_ref JWordList Sponge1600
open EclibExtra
open Spec1600 hiding state

/-- EC's `abbrev good_ptr`: the bounded memory assumption (established by the safety
analysis). -/
abbrev good_ptr (ptr : W64.t) (len : ℤ) : Prop := W64.to_uint ptr + len < 2 ^ 64

/-- EC's `op inv_ptr`. -/
def inv_ptr (in_0 inlen out outlen : W64.t) : Prop :=
  good_ptr in_0 (W64.to_uint inlen) ∧ good_ptr out (W64.to_uint outlen)

/-- EC's `lemma to_uintS_lt`. -/
theorem to_uintS_lt (x y : W64.t) (h : W64.to_uint x < W64.to_uint y) :
    W64.to_uint (x + W64.of_int 1) = W64.to_uint x + 1 := by
  have := W64.to_uint_cmp y
  have e1 : W64.to_uint (W64.of_int 1) = 1 := W64.to_uint_small 1 (by norm_num) (by norm_num)
  rw [W64.to_uintD_small _ _ (by rw [e1]; omega), e1]

/-! ## Specification of the leaf functions -/

/-- EC's `lemma st0_spec_h: hoare [ M.st0 : true ==> res = st0 ]`. -/
theorem st0_spec_h : hoare[ M.st0 () : True ==> §res = st0 ] := by
  -- EC: proc; sp.
  --     while (0 <= i <= 25 /\ forall k, 0 <= k < i => state.[k]=W64.zero).
  hoare_proc
  hoare_while (0 ≤ §i ∧ §i ≤ 25 ∧ ∀ k, 0 ≤ k → k < §i → BArray200.get64 §state k = 0)
  -- EC:  wp; skip; progress; first 2 smt().
  --      case: (k < i{hr}) => E.
  --       by rewrite set_neqiE 1,2:/# H1 /#.
  --      by rewrite set_eqiE /#.
  · hoare_auto
    smt_close [BArray200.get64_set64]
  -- EC: skip; progress; first smt().
  --     move: H2; have ->: i0 = 25 by smt().
  --     by move=> H2; apply Array25.ext_eq => ??; rewrite (H2 x) // /st0 createiE.
  hoare_auto
  refine ⟨fun k h0 h => by omega, fun τ ⟨_, h25, hinv⟩ hlt => ?_⟩
  have hi : 25 ≤ (localVarLens "i" ℤ).get τ := by simpa using hlt
  apply BArray200.ext_eq64
  intro k hk0 hk
  rw [st0E]
  exact hinv k hk0 (by omega)

/-- EC's `lemma st0_spec_ll: islossless M.st0`. -/
theorem st0_spec_ll : islossless M.st0 := by
  -- EC: islossless; while true (25 - i).
  --      by move=> ?; wp; skip => ? [??] /#.
  --     by skip => ??? /#.
  phoare_proc
  phoare_while True ((25 - §i).toNat)
  · intro z; phoare_auto; smt_close
  · phoare_auto

/-- EC's `lemma st0_spec: phoare [ M.st0 : true ==> res = st0 ] = 1%r`. -/
theorem st0_spec : phoare[ M.st0 () : True ==> §res = st0 ] = 1 := by
  -- EC: by conseq st0_spec_ll st0_spec_h.
  phoare_conseq st0_spec_ll st0_spec_h

variable [Common.Params] [Params]

/-- EC's `lemma add_full_block_spec_h`. -/
theorem add_full_block_spec_h (st : Spec1600.state) (in_ inlen_ r8_ : W64.t) :
    hoare[ M.add_full_block (state, in_0, inlen, r8) :
      §state = st ∧ §in_0 = in_ ∧ §inlen = inlen_ ∧ §r8 = r8_ ∧ good_ptr §in_0 rate8 ∧
        W64.to_uint §r8 = rate8
      ==> (§res).1 = addstate64 st (memread64 §Glob.mem (W64.to_uint in_) rate64) ∧
        (§res).2.1 = in_ + r8_ ∧ (§res).2.2 = inlen_ - r8_ ] := by
  -- EC: have Rbnds:= rate64_bnds.
  --     have Wbnds:= W64.to_uint_cmp.
  --     proc; simplify; wp; sp.
  --     while (#[4:]pre /\ to_uint r64 = rate64 /\ to_uint i <= rate64 /\
  --            state = addstate8 st
  --               (absorb_split (memread Glob.mem (to_uint in_) (8*to_uint i))).`1).
  have Rbnds := rate64_bnds
  have Wbnds := W64.to_uint_cmp
  have h8 : rate8 = 8 * rate64 := rfl
  hoare_proc
  stmt_wp
  stmt_sp
  hoare_while (§in_0 = in_ ∧ §inlen = inlen_ ∧ §r8 = r8_ ∧ good_ptr §in_0 rate8 ∧
      W64.to_uint §r8 = rate8 ∧ W64.to_uint §r64 = rate64 ∧ W64.to_uint §i ≤ rate64 ∧
      §state = addstate8 st
        (absorb_split (memread §Glob.mem (W64.to_uint in_) (8 * W64.to_uint §i))).1)
  -- EC:  wp; skip; rewrite ultE; progress.
  · hoare_auto
    rintro in_0 inlen r8 r64 i state mem ⟨⟨rfl, rfl, rfl, hptr, hr8, hr64, hi, rfl⟩, hlt⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    have hS := to_uintS_lt _ _ hlt
    have hi0 := (Wbnds i).1
    -- EC: + by rewrite to_uintD_small of_uintK modz_small /#.
    refine ⟨rfl, rfl, rfl, hptr, hr8, hr64, by omega, ?_⟩
    -- EC: + rewrite (to_uintS_lt _ _ H3).
    --       rewrite /absorb_split /= !take_memread 1,2:/# !min_ler 1,2:/#.
    --       rewrite -!addstate64_w8L -!memread64E memread64S 1:/#.
    --       rewrite (addstate64_rconsE (to_uint i{hr})) ?size_memread64 1..3:/#.
    --       rewrite addstate64_getE_out ?size_memread64 // 1:/#.
    --       rewrite to_uintD_small to_uintM of_uintK !modz_small //; smt().
    rw [hS]
    simp only [absorb_split]
    rw [take_memread _ _ _ _ (by omega), take_memread _ _ _ _ (by omega),
      min_eq_right (by omega), min_eq_right (by omega)]
    rw [← addstate64_w8L, ← addstate64_w8L, ← memread64E, ← memread64E, memread64S _ _ _ hi0,
      addstate64_rconsE (W64.to_uint i) _ _ _ (by rw [size_memread64 _ _ _ hi0]) (by omega),
      addstate64_getE_out _ _ _ (by rw [size_memread64 _ _ _ hi0])]
    have hM : W64.to_uint (W64.of_int 8 * i) = 8 * W64.to_uint i := by
      have e8 : W64.to_uint (W64.of_int 8) = 8 := W64.to_uint_small 8 (by norm_num) (by norm_num)
      rw [W64.to_uintM_small _ _ (by rw [e8]; omega), e8]
    rw [W64.to_uintD_small _ _ (by rw [hM]; omega), hM]
  -- EC: skip; progress.
  hoare_auto
  rintro state in_0 inlen r8 r64 i mem ⟨⟨⟨hst0, hin, hinlen, hr8e, hptr, hr8⟩, hr64e⟩, hie⟩
  subst hst0 hin hinlen hr8e hr64e hie
  -- EC: + by rewrite to_uint_shr /#.
  have hshr : W64.to_uint (JWord.shr r8 (W8.of_int 3)) = rate64 := by
    rw [W64.shr_div, hr8, h8]
    change 8 * rate64 / 8 = rate64
    omega
  have h0 : W64.to_uint (W64.of_int 0) = 0 := W64.to_uint_small 0 (by norm_num) (by norm_num)
  -- EC: + smt().
  refine ⟨⟨rfl, rfl, rfl, hptr, hr8, hshr, by rw [h0]; omega, ?_⟩, ?_⟩
  -- EC: + by rewrite /absorb_split /= addstate8_nil.
  · rw [h0, mul_zero, memread0]
    simp only [absorb_split, take, List.take_nil]
    exact (addstate8_nil _).symm
  -- EC: + have ->: to_uint i0 = rate64.
  --        by move: H1; rewrite -W64.uleNgt uleE to_uint_shr of_uintK //= /#.
  --       move: H5; rewrite /absorb_split /= take_oversize.
  --        by rewrite size_mkseq; smt().
  --       by move=>?; rewrite memread64E -addstate64_w8L.
  · intro τ hF hI hnlt
    obtain ⟨e1, e2, e3, e4, -, -, -, e5⟩ := hF
    obtain ⟨-, -, -, -, -, hr64', hi', hst⟩ := hI
    rw [W64.ultE, decide_eq_false_iff_not] at hnlt
    have hi64 : W64.to_uint ((localVarLens "i" W64.t).get τ) = rate64 := by omega
    rw [hi64] at hst
    refine ⟨?_, by rw [e1, e3], by rw [e2, e3]⟩
    rw [hst]
    simp only [absorb_split]
    rw [take_oversize _ _ (by rw [size_memread _ _ _ (by omega)]; omega), memread64E,
      ← addstate64_w8L]

omit [Common.Params] [Params] in
/-- EC's `lemma add_full_block_spec_ll: islossless M.add_full_block`. -/
theorem add_full_block_spec_ll : islossless M.add_full_block := by
  -- EC: proc; wp; sp; while true (to_uint r64-to_uint i).
  --      move=> ?; wp; skip; progress.
  --      move: H; rewrite ultE => ?.
  --      rewrite to_uintD_small of_uintK modz_small //.
  --       by move: (W64.to_uint_cmp r64{hr}) => /#.
  --      smt().
  --     skip; progress.
  --     by rewrite ultE /#.
  phoare_proc
  stmt_wp
  stmt_sp
  phoare_while True ((W64.to_uint §r64 - W64.to_uint §i).toNat)
  · intro z
    phoare_auto
    rintro i r64 ⟨hlt, rfl⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    rw [to_uintS_lt _ _ hlt]
    omega
  · phoare_auto

/-- EC's `lemma add_full_block_spec`. -/
theorem add_full_block_spec (st : Spec1600.state) (in_ inlen_ r8_ : W64.t) :
    phoare[ M.add_full_block (state, in_0, inlen, r8) :
      §state = st ∧ §in_0 = in_ ∧ §inlen = inlen_ ∧ §r8 = r8_ ∧ good_ptr §in_0 rate8 ∧
        W64.to_uint §r8 = rate8
      ==> (§res).1 = addstate64 st (memread64 §Glob.mem (W64.to_uint in_) rate64) ∧
        (§res).2.1 = in_ + r8_ ∧ (§res).2.2 = inlen_ - r8_ ] = 1 := by
  -- EC: by conseq add_full_block_spec_ll (add_full_block_spec_h st in_ inlen_ r8_).
  phoare_conseq add_full_block_spec_ll (add_full_block_spec_h st in_ inlen_ r8_)

/-- EC's `lemma add_final_block_spec_h`. -/
theorem add_final_block_spec_h (st : Spec1600.state) (in_ inlen_ : W64.t) (trail_byte_ : W8.t) :
    hoare[ M.add_final_block (state, in_0, inlen, trail_byte, r8) :
      §state = st ∧ §in_0 = in_ ∧ §inlen = inlen_ ∧ §trail_byte = trail_byte_ ∧
        W64.to_uint §r8 = rate8 ∧ W64.to_uint inlen_ < rate8 ∧
        good_ptr §in_0 (W64.to_uint inlen_)
      ==> §res = addfinalbit (addstate8 st
        (absorb_final (W8.of_int (W8.to_uint trail_byte_))
          (memread §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_)))) ] := by
  -- EC: have Rbnds:= rate64_bnds.
  --     have Wbnds:= W64.to_uint_cmp.
  --     proc; simplify.
  --     seq 4: (to_uint i = to_uint inlen_ %/ 8 /\
  --             state = addstate64 st
  --                       (memread64 Glob.mem (to_uint in_) (to_uint inlen_ %/ 8)) /\
  --             #[2:]pre /\ to_uint inlen8 = to_uint inlen_ %/ 8 ).
  have Rbnds := rate64_bnds
  have Wbnds := W64.to_uint_cmp
  have h8 : rate8 = 8 * rate64 := rfl
  hoare_proc
  hoare_seq 4 : (W64.to_uint §i = W64.to_uint inlen_ / 8 ∧
      §state = addstate64 st (memread64 §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_ / 8)) ∧
      §in_0 = in_ ∧ §inlen = inlen_ ∧ §trail_byte = trail_byte_ ∧
      W64.to_uint §r8 = rate8 ∧ W64.to_uint inlen_ < rate8 ∧
      good_ptr §in_0 (W64.to_uint inlen_) ∧ W64.to_uint §inlen8 = W64.to_uint inlen_ / 8)
  -- EC:  while (#[/3:]post /\ to_uint i <= to_uint inlen8 /\
  --             state = addstate64 st (memread64 Glob.mem (to_uint in_) (to_uint i))).
  · hoare_while (§in_0 = in_ ∧ §inlen = inlen_ ∧ §trail_byte = trail_byte_ ∧
        W64.to_uint §r8 = rate8 ∧ W64.to_uint inlen_ < rate8 ∧
        good_ptr §in_0 (W64.to_uint inlen_) ∧ W64.to_uint §inlen8 = W64.to_uint inlen_ / 8 ∧
        W64.to_uint §i ≤ W64.to_uint §inlen8 ∧
        §state = addstate64 st (memread64 §Glob.mem (W64.to_uint in_) (W64.to_uint §i)))
    -- EC:   wp; skip; rewrite !ultE; progress.
    --        by rewrite (to_uintS_lt _ _ H4) /#.
    --       rewrite (to_uintS_lt _ _ H4) memread64S 1:/# addstate64_rcons size_memread64
    --         1..3:/#.
    --       rewrite addstate64_getE_out ?size_memread64 // 1:/#.
    --       by rewrite to_uintD_small to_uintM of_uintK !modz_small // /#.
    · hoare_auto
      rintro in_0 inlen trail_byte r8 inlen8 i state mem
        ⟨⟨rfl, rfl, rfl, hr8, hlen, hptr, hinlen8, hi, rfl⟩, hlt⟩
      rw [W64.ultE, decide_eq_true_eq] at hlt
      have hS := to_uintS_lt _ _ hlt
      have hi0 := (Wbnds i).1
      have hl := Wbnds inlen
      refine ⟨rfl, rfl, rfl, hr8, hlen, hptr, hinlen8, by omega, ?_⟩
      rw [hS, memread64S _ _ _ hi0,
        addstate64_rcons _ _ _ (by rw [size_memread64 _ _ _ hi0]; omega),
        size_memread64 _ _ _ hi0, addstate64_getE_out _ _ _ (by rw [size_memread64 _ _ _ hi0])]
      have hM : W64.to_uint (W64.of_int 8 * i) = 8 * W64.to_uint i := by
        have e8 : W64.to_uint (W64.of_int 8) = 8 :=
          W64.to_uint_small 8 (by norm_num) (by norm_num)
        rw [W64.to_uintM_small _ _ (by rw [e8]; omega), e8]
      rw [W64.to_uintD_small _ _ (by rw [hM]; omega), hM]
    -- EC:  wp; skip; progress.
    --      + by rewrite to_uint_shr /#.
    --      + by rewrite to_uint_shr 1:/# /= divz_ge0 //= /#.
    --      + by rewrite addstate64_nil.
    --      + move: H7; rewrite to_uint_shr 1:/# /= => ?.
    --        by move: H2; rewrite ultE to_uint_shr /#.
    --      + move: H7; rewrite to_uint_shr 1:/# /= => ?.
    --        move: H2; rewrite ultE to_uint_shr 1:/# /= => ?.
    --        by rewrite (: to_uint i0 = to_uint inlen{hr} %/ 8) /#.
    hoare_auto
    rintro state in_0 inlen trail_byte r8 mem ⟨hst0, hin, hinlen, htb, hr8, hlen, hptr⟩
    subst hst0 hin hinlen htb
    have hshr : W64.to_uint (JWord.shr inlen (W8.of_int 3)) = W64.to_uint inlen / 8 := by
      rw [W64.shr_div]; rfl
    have h0 : W64.to_uint (W64.of_int 0) = 0 := W64.to_uint_small 0 (by norm_num) (by norm_num)
    have hl := Wbnds inlen
    refine ⟨⟨rfl, rfl, rfl, hr8, hlen, hptr, hshr, by rw [h0, hshr]; omega, ?_⟩, ?_⟩
    · rw [h0, memread64_0]
      exact (addstate64_nil _).symm
    · intro τ hF hI hnlt
      obtain ⟨c1, c2, c3, c4, c5, c6, hin8, hi', hst⟩ := hI
      rw [W64.ultE, decide_eq_false_iff_not] at hnlt
      have hieq : W64.to_uint ((localVarLens "i" W64.t).get τ) = W64.to_uint inlen / 8 := by
        omega
      rw [hieq] at hst
      exact ⟨hieq, hst, c1, c2, c3, c4, c5, c6, hin8⟩
  -- EC: exists* (addstate64 st
  --               (memread64 Glob.mem (to_uint in_) (to_uint inlen_ %/ 8))); elim* => st'.
  --     seq 2: (#[/1,4:-1]pre /\
  --             to_uint i = to_uint inlen_ /\
  --             state = addstate8 st (memread Glob.mem (to_uint in_) (to_uint inlen_))).
  stmt_exists* (addstate64 st (memread64 §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_ / 8)))
  intro st'
  hoare_seq 2 : (
      addstate64 st (memread64 §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_ / 8)) = st' ∧
      §in_0 = in_ ∧ §inlen = inlen_ ∧ §trail_byte = trail_byte_ ∧
      W64.to_uint §r8 = rate8 ∧ W64.to_uint inlen_ < rate8 ∧
      good_ptr §in_0 (W64.to_uint inlen_) ∧ W64.to_uint §i = W64.to_uint inlen_ ∧
      §state = addstate8 st (memread §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_)))
  -- EC:  while (#[/:-2]post /\ to_uint inlen_ %/ 8 * 8 <= to_uint i <= to_uint inlen_ /\
  --             to_uint inlen_ %/ 8 = to_uint i %/ 8 /\
  --             state = addstate8 st (memread Glob.mem (to_uint in_) (to_uint i))).
  · hoare_while (
        addstate64 st (memread64 §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_ / 8)) = st' ∧
        §in_0 = in_ ∧ §inlen = inlen_ ∧ §trail_byte = trail_byte_ ∧
        W64.to_uint §r8 = rate8 ∧ W64.to_uint inlen_ < rate8 ∧
        good_ptr §in_0 (W64.to_uint inlen_) ∧
        W64.to_uint inlen_ / 8 * 8 ≤ W64.to_uint §i ∧ W64.to_uint §i ≤ W64.to_uint inlen_ ∧
        W64.to_uint inlen_ / 8 = W64.to_uint §i / 8 ∧
        §state = addstate8 st (memread §Glob.mem (W64.to_uint in_) (W64.to_uint §i)))
    -- EC:   wp; skip; rewrite ultE => ?[[[?]]]; progress.
    --       + by rewrite (to_uintS_lt _ _ H6) /#.
    --       + by rewrite (to_uintS_lt _ _ H6) /#.
    --       + by rewrite (to_uintS_lt _ _ H6) /#.
    --       + rewrite (to_uintS_lt _ _ H6).
    --         rewrite memreadS 1:/# addstate8_rcons size_memread 1..3:/#.
    --         rewrite upd8_state_xor8 ?size_memread 1..3:/#.
    --         by rewrite to_uintD_small /#.
    · hoare_auto
      rintro mem in_0 inlen trail_byte r8 i state
        ⟨⟨hst', rfl, rfl, rfl, hr8, hlen, hptr, hlo, hhi, hdiv, rfl⟩, hlt⟩
      rw [W64.ultE, decide_eq_true_eq] at hlt
      have hS := to_uintS_lt _ _ hlt
      have hi0 := (Wbnds i).1
      refine ⟨hst', rfl, rfl, rfl, hr8, hlen, hptr, by omega, by omega, by omega, ?_⟩
      rw [hS, memreadS _ _ _ hi0, addstate8_rcons _ _ _ (by rw [size_memread _ _ _ hi0]; omega),
        size_memread _ _ _ hi0, W64.to_uintD_small _ _ (by omega)]
    -- EC:  wp; skip => ?[?]; progress.
    --      + by rewrite to_uint_shl of_uintK (modz_small 3) //= modz_small /#.
    --      + by rewrite to_uint_shl //= /#.
    --      + by rewrite to_uint_shl //= /#.
    --      + congr; rewrite memread64E to_uint_shl of_uintK modz_small //= 1:/#.
    --        by rewrite -H0 (mulzC 8) w8L2w64L2state.
    --      + by move: H5; rewrite -W64.uleNgt uleE /#.
    --      + by move: H5; rewrite -W64.uleNgt uleE /#.
    hoare_auto
    rintro i state mem in_0 inlen trail_byte r8 inlen8
      ⟨⟨hi, hst, hin, hinlen, htb, hr8, hlen, hptr, hin8⟩, hst'⟩
    subst hst hin hinlen htb
    have hl := Wbnds inlen
    have hshl : W64.to_uint (JWord.shl i (W8.of_int 3)) = 8 * W64.to_uint i := by
      rw [W64.to_uint_shl]
      change W64.to_uint i * 8 % 2 ^ 64 = 8 * W64.to_uint i
      omega
    refine ⟨⟨hst', rfl, rfl, rfl, hr8, hlen, hptr, by rw [hshl]; omega, by rw [hshl]; omega,
      by rw [hshl]; omega, ?_⟩, ?_⟩
    · rw [hshl, hi, memread64E, addstate64_w8L]
    · intro τ hF hI hnlt
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, hlo, hhi, hdiv, hst⟩ := hI
      rw [W64.ultE, decide_eq_false_iff_not, c2] at hnlt
      have hieq : W64.to_uint ((localVarLens "i" W64.t).get τ) = W64.to_uint inlen := by omega
      rw [hieq] at hst
      exact ⟨c0, c1, c2, c3, c4, c5, c6, hieq, hst⟩
  -- EC: exists* (addstate8 st (memread Glob.mem (to_uint in_) (to_uint inlen_))).
  --     elim*=> st''.
  --     seq 1: (#[/:-1]pre /\ state = state_xor8 st'' (to_uint inlen_) trail_byte_).
  stmt_exists* (addstate8 st (memread §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_)))
  intro st''
  hoare_seq 1 : (
      addstate8 st (memread §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_)) = st'' ∧
      addstate64 st (memread64 §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_ / 8)) = st' ∧
      §in_0 = in_ ∧ §inlen = inlen_ ∧ §trail_byte = trail_byte_ ∧
      W64.to_uint §r8 = rate8 ∧ W64.to_uint inlen_ < rate8 ∧
      good_ptr §in_0 (W64.to_uint inlen_) ∧ W64.to_uint §i = W64.to_uint inlen_ ∧
      §state = state_xor8 st'' (W64.to_uint inlen_) trail_byte_)
  -- EC:  wp; skip => ?[?[[?]]]; progress.
  --      rewrite upd8_state_xor8 ?size_memread 1..3:/#.
  --      by rewrite H H4.
  · hoare_auto
  -- EC: wp; skip => ?[[?[?]]] |> *.
  --     rewrite /addfinalbit /absorb_final H /state_xor_u8 /state_xor8.
  --     have ->: (to_uint (r8{hr} - W64.one)) = rate8-1.
  --      by rewrite to_uintB ?uleE /#.
  --     by rewrite cats1 -(addstate8_rconsE) 1:size_memread /#.
  hoare_auto
  rintro mem in_0 inlen trail_byte r8 i state
    ⟨hst'', -, rfl, rfl, rfl, hr8, hlen, hptr, hi, rfl⟩
  have hr : W64.to_uint (r8 - W64.of_int 1) = rate8 - 1 := by
    have e1 : W64.to_uint (W64.of_int 1) = 1 := W64.to_uint_small 1 (by norm_num) (by norm_num)
    rw [W64.to_uintB _ _ (by rw [W64.uleE, decide_eq_true_eq, e1]; omega), e1, hr8]
  have hl := Wbnds inlen
  rw [hr, W8.to_uintK]
  unfold addfinalbit absorb_final
  rw [cats1,
    addstate8_rconsE (W64.to_uint inlen) _ _ _ (by rw [size_memread _ _ _ hl.1]) (by omega),
    hst'']

omit [Common.Params] [Params] in
/-- EC's `lemma add_final_block_spec_ll: islossless M.add_final_block`. -/
theorem add_final_block_spec_ll : islossless M.add_final_block := by
  -- EC: islossless.
  --      while true (to_uint inlen - to_uint i).
  --       move=> ?; wp; skip; progress.
  --       move: H; rewrite ultE ltzE=> ?; rewrite to_uintD_small of_uintK modz_small //.
  --       by move: (W64.to_uint_cmp inlen{hr}); smt().
  --       smt().
  --      by skip; progress; rewrite ultE /#.
  --     while true (to_uint inlen8 - to_uint i).
  --      move=> ?; wp; skip; progress; rewrite to_uintD_small.
  --       by move: H (W64.to_uint_cmp inlen8{hr}); rewrite ultE ltzE; smt().
  --      by move: H; rewrite ultE /#.
  --     by skip; progress; rewrite ultE /#.
  phoare_proc
  stmt_wp
  phoare_while True ((W64.to_uint §inlen - W64.to_uint §i).toNat)
  · intro z
    phoare_auto
    rintro i inlen ⟨hlt, rfl⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    rw [to_uintS_lt _ _ hlt]
    omega
  · stmt_wp
    phoare_while True ((W64.to_uint §inlen8 - W64.to_uint §i).toNat)
    · intro z
      phoare_auto
      rintro i inlen8 ⟨hlt, rfl⟩
      rw [W64.ultE, decide_eq_true_eq] at hlt
      rw [to_uintS_lt _ _ hlt]
      omega
    · phoare_auto

/-- EC's `lemma add_final_block_spec`. -/
theorem add_final_block_spec (st : Spec1600.state) (in_ inlen_ : W64.t) (trail_byte_ : W8.t) :
    phoare[ M.add_final_block (state, in_0, inlen, trail_byte, r8) :
      §state = st ∧ §in_0 = in_ ∧ §inlen = inlen_ ∧ §trail_byte = trail_byte_ ∧
        W64.to_uint §r8 = rate8 ∧ W64.to_uint inlen_ < rate8 ∧
        good_ptr §in_0 (W64.to_uint inlen_)
      ==> §res = addfinalbit (addstate8 st
        (absorb_final (W8.of_int (W8.to_uint trail_byte_))
          (memread §Glob.mem (W64.to_uint in_) (W64.to_uint inlen_)))) ] = 1 := by
  -- EC: by conseq add_final_block_spec_ll (add_final_block_spec_h st in_ inlen_ trail_byte_).
  phoare_conseq add_final_block_spec_ll (add_final_block_spec_h st in_ inlen_ trail_byte_)

/-- EC's `lemma xtr_full_block_spec_h`. -/
theorem xtr_full_block_spec_h (mem : global_mem_t) (st : Spec1600.state) (out_ outlen_ : W64.t) :
    hoare[ M.xtr_full_block (state, out, outlen, rate) :
      §Glob.mem = mem ∧ §state = st ∧ §out = out_ ∧ §outlen = outlen_ ∧
        rate8 ≤ W64.to_uint §outlen ∧ W64.to_uint §rate = rate8 ∧ good_ptr out_ rate8
      ==> §Glob.mem = stores64 mem (W64.to_uint out_) (squeezestate64 st) ∧
        W64.to_uint (§res).1 = W64.to_uint out_ + rate8 ∧
        W64.to_uint (§res).2 = W64.to_uint outlen_ - rate8 ] := by
  -- EC: have Rbnds:= rate64_bnds.
  --     have Wbnds:= W64.to_uint_cmp.
  --     proc; simplify.
  --     wp; while (state = st /\ out = out_ /\ outlen = outlen_ /\
  --                good_ptr out_ rate8 /\ to_uint r64 = rate64 /\
  --                0 <= to_uint i <= to_uint r64 /\
  --                Glob.mem = stores64 mem (to_uint out_) (take (to_uint i)
  --                                    (squeezestate64 st))).
  -- (the code's variable is `rate64`, which hides the constant: `Spec1600.rate64`)
  have Rbnds := rate64_bnds
  have Wbnds := W64.to_uint_cmp
  have h8 : rate8 = 8 * rate64 := rfl
  hoare_proc
  stmt_wp
  hoare_while (§state = st ∧ §out = out_ ∧ §outlen = outlen_ ∧ good_ptr out_ rate8 ∧
      W64.to_uint §rate64 = Spec1600.rate64 ∧
      0 ≤ W64.to_uint §i ∧ W64.to_uint §i ≤ W64.to_uint §rate64 ∧
      §Glob.mem = stores64 mem (W64.to_uint out_)
        (take (W64.to_uint §i) (squeezestate64 st)))
  -- EC:  wp; skip; rewrite ultE => |> *.
  --      rewrite (to_uintS_lt _ _ H3); progress; first 2 smt().
  --      rewrite (take_nth W64.zero); first by rewrite size_squeezestate64 /#.
  --      rewrite stores64_rcons; congr.
  --       rewrite to_uintD_small to_uintM_small of_uintK modz_small // 1..3:/#.
  --       by rewrite size_take 1:/# size_squeezestate64 /#.
  --      rewrite /squeezestate64 nth_take 1,2:/# -get_to_list.
  --      by apply nth_inside; rewrite size_to_list /#.
  · hoare_auto
    rintro state out outlen r64 i Glob_mem ⟨⟨rfl, rfl, rfl, hptr, hr64, hi0, hi, rfl⟩, hlt⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    have hS := to_uintS_lt _ _ hlt
    refine ⟨rfl, rfl, rfl, hptr, hr64, by omega, by omega, ?_⟩
    have hn : nth 0 (squeezestate64 state) (W64.to_uint i) =
        BArray200.get64 state (W64.to_uint i) := by
      rw [squeezestate64, nth_take _ _ _ _ (by omega) (by omega), state2w64L,
        nth_mkseq _ _ _ _ ⟨hi0, by omega⟩]
    have hM : W64.to_uint (W64.of_int 8 * i) = 8 * W64.to_uint i := by
      have e8 : W64.to_uint (W64.of_int 8) = 8 := W64.to_uint_small 8 (by norm_num) (by norm_num)
      rw [W64.to_uintM_small _ _ (by rw [e8]; omega), e8]
    rw [hS, take_nth 0 _ _ ⟨hi0, by rw [size_squeezestate64]; omega⟩, stores64_rcons,
      size_take _ _ hi0, size_squeezestate64, if_pos (by omega), hn,
      W64.to_uintD_small _ _ (by rw [hM]; omega), hM]
  -- EC: wp; skip => |> *; progress.
  --     + by rewrite to_uint_shr of_uintK modz_small // /#.
  --     + by rewrite to_uint_shr of_uintK modz_small // /#.
  --     + by rewrite take0.
  --     + have ->: to_uint i0 = rate64.
  --        by move: H2; rewrite -W64.uleNgt uleE to_uint_shr /#.
  --       by rewrite take_take min_ler //.
  --     + by rewrite to_uintD_small H0.
  --     + by rewrite to_uintB ?uleE /#.
  hoare_auto
  rintro Glob_mem state out outlen rate ⟨hmem, hst, hout, houtlen, hlen, hrate, hptr⟩
  subst hmem hst hout houtlen
  have hshr : W64.to_uint (JWord.shr rate (W8.of_int 3)) = rate64 := by
    rw [W64.shr_div, hrate, h8]
    change 8 * rate64 / 8 = rate64
    omega
  have h0 : W64.to_uint (W64.of_int 0) = 0 := W64.to_uint_small 0 (by norm_num) (by norm_num)
  refine ⟨⟨rfl, rfl, rfl, hptr, hshr, by rw [h0, hshr]; omega, ?_⟩, ?_⟩
  · rw [h0, take0, stores64_nil]
  · intro τ hF hI hnlt
    obtain ⟨-, e2, e3, e4, -, -, -, -⟩ := hF
    obtain ⟨-, -, -, -, hr64, hi0, hi, hmem⟩ := hI
    rw [W64.ultE, decide_eq_false_iff_not] at hnlt
    have hi64 : W64.to_uint ((localVarLens "i" W64.t).get τ) = rate64 := by omega
    have ho := Wbnds out
    have hol := Wbnds outlen
    refine ⟨?_, ?_, ?_⟩
    · rw [hmem, hi64, squeezestate64, take_take, min_self]
    · rw [e2, e4, W64.to_uintD_small _ _ (by omega), hrate]
    · rw [e3, e4, W64.to_uintB _ _ (by rw [W64.uleE, decide_eq_true_eq]; omega), hrate]

omit [Common.Params] [Params] in
/-- EC's `lemma xtr_full_block_spec_ll: islossless M.xtr_full_block`. -/
theorem xtr_full_block_spec_ll : islossless M.xtr_full_block := by
  -- EC: islossless.
  --     while true (to_uint r64 - to_uint i).
  --      move=> ?; wp; skip; progress.
  --      move: H; rewrite ultE => ?.
  --      rewrite to_uintD_small of_uintK modz_small // 2:/#.
  --      by have /# := W64.to_uint_cmp r64{hr}.
  --     by skip; progress; rewrite ultE /#.
  phoare_proc
  stmt_wp
  phoare_while True ((W64.to_uint §rate64 - W64.to_uint §i).toNat)
  · intro z
    phoare_auto
    rintro i r64 ⟨hlt, rfl⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    rw [to_uintS_lt _ _ hlt]
    omega
  · phoare_auto

/-- EC's `lemma xtr_full_block_spec`. -/
theorem xtr_full_block_spec (mem : global_mem_t) (st : Spec1600.state) (out_ outlen_ : W64.t) :
    phoare[ M.xtr_full_block (state, out, outlen, rate) :
      §Glob.mem = mem ∧ §state = st ∧ §out = out_ ∧ §outlen = outlen_ ∧
        rate8 ≤ W64.to_uint §outlen ∧ W64.to_uint §rate = rate8 ∧ good_ptr out_ rate8
      ==> §Glob.mem = stores64 mem (W64.to_uint out_) (squeezestate64 st) ∧
        W64.to_uint (§res).1 = W64.to_uint out_ + rate8 ∧
        W64.to_uint (§res).2 = W64.to_uint outlen_ - rate8 ] = 1 := by
  -- EC: by conseq xtr_full_block_spec_ll (xtr_full_block_spec_h mem st out_ outlen_).
  phoare_conseq xtr_full_block_spec_ll (xtr_full_block_spec_h mem st out_ outlen_)

/-- EC's `lemma xtr_bytes_spec_h`. -/
theorem xtr_bytes_spec_h (mem : global_mem_t) (st : Spec1600.state) (out_ outlen_ : W64.t) :
    hoare[ M.xtr_bytes (state, out, outlen) :
      §Glob.mem = mem ∧ §state = st ∧ §out = out_ ∧ §outlen = outlen_ ∧
        W64.to_uint outlen_ ≤ rate8 ∧ good_ptr out_ (W64.to_uint outlen_)
      ==> §Glob.mem = stores8 mem (W64.to_uint out_)
        (take (W64.to_uint outlen_) (squeezestate st)) ] := by
  -- EC: have Rbnds:= rate64_bnds.
  --     have Wbnds:= W64.to_uint_cmp.
  --     proc; simplify.
  --     while (#[2,-2:]pre /\ outlen_ = outlen /\ out_ = out /\
  --            to_uint outlen_ %/ 8 * 8 <= to_uint i <= to_uint outlen_ /\
  --            Glob.mem = stores8 mem (to_uint out_) (take (to_uint i)
  --                                                        (squeezestate st))).
  have Rbnds := rate64_bnds
  have Wbnds := W64.to_uint_cmp
  have h8 : rate8 = 8 * rate64 := rfl
  hoare_proc
  hoare_while (§state = st ∧ W64.to_uint outlen_ ≤ rate8 ∧
      good_ptr out_ (W64.to_uint outlen_) ∧ outlen_ = §outlen ∧ out_ = §out ∧
      W64.to_uint outlen_ / 8 * 8 ≤ W64.to_uint §i ∧ W64.to_uint §i ≤ W64.to_uint outlen_ ∧
      §Glob.mem = stores8 mem (W64.to_uint out_) (take (W64.to_uint §i) (squeezestate st)))
  -- EC:  wp; skip; rewrite !ultE => |> *.
  --      rewrite (to_uintS_lt _ _ H3); progress; first 2 smt().
  --      rewrite (take_nth W8.zero) ?size_squeezestate 1:/#.
  --      rewrite stores8_rcons; congr.
  --       by rewrite to_uintD_small 1:/# size_take ?size_squeezestate /#.
  --       by rewrite state_get8P nth_take /#.
  · hoare_auto
    rintro state outlen out i Glob_mem ⟨⟨rfl, hlen, hptr, rfl, rfl, hlo, hhi, rfl⟩, hlt⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    have hS := to_uintS_lt _ _ hlt
    have hi0 := (Wbnds i).1
    have hsq := size_squeezestate state
    refine ⟨rfl, hlen, hptr, rfl, rfl, by omega, by omega, ?_⟩
    have hn : nth 0 (squeezestate state) (W64.to_uint i) =
        BArray200.get8 state (W64.to_uint i) := by
      rw [state_get8P _ _ ⟨hi0, by omega⟩, squeezestate, nth_take _ _ _ _ (by omega) (by omega)]
    rw [hS, take_nth 0 _ _ ⟨hi0, by omega⟩, stores8_rcons, size_take _ _ hi0, if_pos (by omega),
      hn, W64.to_uintD_small _ _ (by omega)]
  -- EC: wp; while (#[2:]pre /\ 0 <= to_uint i <= to_uint outlen_ %/ 8 /\ out = out_ /\
  --                to_uint outlen8 = to_uint outlen %/ 8 /\
  --                Glob.mem = stores64 mem (to_uint out_) (take (to_uint i)
  --                                                             (squeezestate64 st))).
  stmt_wp
  hoare_while (§state = st ∧ §out = out_ ∧ §outlen = outlen_ ∧ W64.to_uint outlen_ ≤ rate8 ∧
      good_ptr out_ (W64.to_uint outlen_) ∧
      0 ≤ W64.to_uint §i ∧ W64.to_uint §i ≤ W64.to_uint outlen_ / 8 ∧ §out = out_ ∧
      W64.to_uint §outlen8 = W64.to_uint §outlen / 8 ∧
      §Glob.mem = stores64 mem (W64.to_uint out_) (take (W64.to_uint §i) (squeezestate64 st)))
  -- EC:  wp; skip; rewrite !ultE => |> *.
  --      rewrite (to_uintS_lt _ _ H4).
  --      have ->: to_uint (out{hr} + W64.of_int 8 * i{hr})
  --               = to_uint out{hr} + 8 * to_uint i{hr}.
  --       by rewrite to_uintD_small to_uintM_small of_uintK modz_small //= /#.
  --      progress; first 2 smt().
  --      + rewrite (take_nth W64.zero) ?size_squeezestate64 1:/#.
  --        rewrite stores64_rcons; congr.
  --         by rewrite size_take ?size_squeezestate64 /#.
  --        rewrite nth_take 1,2:/# -Array25.get_to_list.
  --        by apply nth_inside; rewrite Array25.size_to_list /#.
  · hoare_auto
    rintro state out outlen i outlen8 Glob_mem
      ⟨⟨rfl, rfl, rfl, hlen, hptr, hi0, hi, -, hout8, rfl⟩, hlt⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    have hS := to_uintS_lt _ _ hlt
    have hl := Wbnds outlen
    refine ⟨rfl, rfl, rfl, hlen, hptr, by omega, by omega, rfl, hout8, ?_⟩
    have hn : nth 0 (squeezestate64 state) (W64.to_uint i) =
        BArray200.get64 state (W64.to_uint i) := by
      rw [squeezestate64, nth_take _ _ _ _ (by omega) (by omega), state2w64L,
        nth_mkseq _ _ _ _ ⟨hi0, by omega⟩]
    have hM : W64.to_uint (W64.of_int 8 * i) = 8 * W64.to_uint i := by
      have e8 : W64.to_uint (W64.of_int 8) = 8 := W64.to_uint_small 8 (by norm_num) (by norm_num)
      rw [W64.to_uintM_small _ _ (by rw [e8]; omega), e8]
    rw [hS, take_nth 0 _ _ ⟨hi0, by rw [size_squeezestate64]; omega⟩, stores64_rcons,
      size_take _ _ hi0, size_squeezestate64, if_pos (by omega), hn,
      W64.to_uintD_small _ _ (by rw [hM]; omega), hM]
  -- EC: wp; skip => |> *; progress.
  --     + smt().
  --     + by rewrite to_uint_shr of_uintK modz_small //.
  --     + by rewrite take0.
  --     + move: H1; rewrite ultE to_uint_shr of_uintK modz_small //= => ?.
  --       by rewrite to_uint_shl of_uintK modz_small //= /#.
  --     + by rewrite to_uint_shl of_uintK modz_small //= /#.
  --     + rewrite to_uint_shl of_uintK modz_small //= 1:/#.
  --       rewrite stores64_stores8; congr.
  --       have ->: to_uint i0 = to_uint outlen{hr} %/ 8.
  --        by move: H1; rewrite ultE to_uint_shr of_uintK //= /#.
  --       by rewrite squeezestateE (mulzC _ 8) take_w64L2w8L.
  --     + by move: H5; rewrite ultE //= /#.
  hoare_auto
  rintro Glob_mem state out outlen ⟨hmem, hst, hout, houtlen, hlen, hptr⟩
  subst hmem hst hout houtlen
  have hl := Wbnds outlen
  have hshr : W64.to_uint (JWord.shr outlen (W8.of_int 3)) = W64.to_uint outlen / 8 := by
    rw [W64.shr_div]; rfl
  have h0 : W64.to_uint (W64.of_int 0) = 0 := W64.to_uint_small 0 (by norm_num) (by norm_num)
  refine ⟨⟨rfl, rfl, rfl, hlen, hptr, by rw [h0]; omega, rfl, hshr, ?_⟩, ?_⟩
  · rw [h0, take0, stores64_nil]
  · intro τ hF hI hnlt
    obtain ⟨c1, c2, c3, -, -, hi0, hi, -, hout8, hmem⟩ := hI
    rw [W64.ultE, decide_eq_false_iff_not] at hnlt
    rw [c3] at hout8
    have hieq : W64.to_uint ((localVarLens "i" W64.t).get τ) = W64.to_uint outlen / 8 := by
      omega
    have hshl : W64.to_uint (JWord.shl ((localVarLens "i" W64.t).get τ) (W8.of_int 3)) =
        8 * (W64.to_uint outlen / 8) := by
      rw [W64.to_uint_shl, hieq]
      change W64.to_uint outlen / 8 * 8 % 2 ^ 64 = _
      omega
    refine ⟨⟨c1, hlen, hptr, c3.symm, c2.symm, by rw [hshl]; omega, by rw [hshl]; omega, ?_⟩,
      ?_⟩
    · rw [hmem, hshl, hieq, stores64_stores8, squeezestateE, take_w64L2w8L]
    · intro τ' hF' hI' hnlt'
      obtain ⟨-, -, -, d4, -, hlo, hhi, hmem'⟩ := hI'
      rw [W64.ultE, decide_eq_false_iff_not, ← d4] at hnlt'
      have hi' : W64.to_uint ((localVarLens "i" W64.t).get τ') = W64.to_uint outlen := by omega
      rw [hmem', hi']

omit [Common.Params] [Params] in
/-- EC's `lemma xtr_bytes_spec_ll: islossless M.xtr_bytes`. -/
theorem xtr_bytes_spec_ll : islossless M.xtr_bytes := by
  -- EC: islossless.
  --      while true (to_uint outlen - to_uint i).
  --       move=> ?; wp; skip => ?; rewrite ultE; progress.
  --       rewrite to_uintD_small 2:/#.
  --       move: (W64.to_uint_cmp outlen{hr}); smt().
  --      by skip; progress; rewrite ultE /#.
  --     while true (to_uint outlen8 - to_uint i).
  --       move=> ?; wp; skip => ?; rewrite ultE; progress.
  --       rewrite to_uintD_small 2:/#.
  --       move: (W64.to_uint_cmp outlen8{hr}); smt().
  --     by skip; progress; rewrite ultE /#.
  phoare_proc
  phoare_while True ((W64.to_uint §outlen - W64.to_uint §i).toNat)
  · intro z
    phoare_auto
    rintro i outlen ⟨hlt, rfl⟩
    rw [W64.ultE, decide_eq_true_eq] at hlt
    rw [to_uintS_lt _ _ hlt]
    omega
  · stmt_wp
    phoare_while True ((W64.to_uint §outlen8 - W64.to_uint §i).toNat)
    · intro z
      phoare_auto
      rintro i outlen8 ⟨hlt, rfl⟩
      rw [W64.ultE, decide_eq_true_eq] at hlt
      rw [to_uintS_lt _ _ hlt]
      omega
    · phoare_auto

/-- EC's `lemma xtr_bytes_spec`. -/
theorem xtr_bytes_spec (mem : global_mem_t) (st : Spec1600.state) (out_ outlen_ : W64.t) :
    phoare[ M.xtr_bytes (state, out, outlen) :
      §Glob.mem = mem ∧ §state = st ∧ §out = out_ ∧ §outlen = outlen_ ∧
        W64.to_uint outlen_ ≤ rate8 ∧ good_ptr out_ (W64.to_uint outlen_)
      ==> §Glob.mem = stores8 mem (W64.to_uint out_)
        (take (W64.to_uint outlen_) (squeezestate st)) ] = 1 := by
  -- EC: by conseq xtr_bytes_spec_ll (xtr_bytes_spec_h mem st out_ outlen_).
  phoare_conseq xtr_bytes_spec_ll (xtr_bytes_spec_h mem st out_ outlen_)

/-! ## Main result -/

section

variable [SpongePermutation]

-- EC's `axiom permutation_instantiation` of its section: the implementation of Keccak-f
-- computes the specification's permutation and leaves the memory alone.
variable (permutation_instantiation : ∀ (mem : global_mem_t) (st : Spec1600.state),
  phoare[ M.__keccak_f1600_ref (state) : §state = st ∧ §Glob.mem = mem ==>
    §Glob.mem = mem ∧ §res = sponge_permutation st ] = 1)

include permutation_instantiation in
/-- EC's `lemma spec_correct`: the Jasmin sponge writes to the memory what the specification
`Spec.f` returns. -/
theorem spec_correct (mem : global_mem_t) (out_ : W64.t) :
    equiv[ Spec.f (trail_byte, m, outlen) ~
        M.__keccak_1600 (s_out, s_outlen, in_0, inlen, s_trail_byte, rate) :
      §Glob.mem{2} = mem ∧ inv_ptr §in_0{2} §inlen{2} §s_out{2} §s_outlen{2} ∧
        §m{1} = memread mem (W64.to_uint §in_0{2}) (W64.to_uint §inlen{2}) ∧
        §s_out{2} = out_ ∧ §outlen{1} = W64.to_uint §s_outlen{2} ∧
        W64.to_uint §s_trail_byte{2} < 64 ∧
        W8.to_uint §trail_byte{1} = W64.to_uint §s_trail_byte{2} ∧
        W64.to_uint §rate{2} = rate8
      ==> §Glob.mem{2} = stores8 mem (W64.to_uint out_) §res{1} ] := by
  -- EC: have Rbnds:= rate64_bnds.
  --     have Wbnds:= W64.to_uint_cmp.
  --     proc; simplify; wp.
  --     ecall {2} (xtr_bytes_spec Glob.mem{2} state{2} out{2} outlen{2}); simplify.
  --     wp; ecall {2} (permutation_instantiation Glob.mem{2} state{2}); simplify.
  have Rbnds := rate64_bnds
  have Wbnds := W64.to_uint_cmp
  have h8 : rate8 = 8 * rate64 := rfl
  equiv_proc
  stmt_wp
  equiv_ecall{2} (xtr_bytes_spec §Glob.mem{2} §state{2} §out{2} §outlen{2})
  stmt_wp
  equiv_ecall{2} (permutation_instantiation §Glob.mem{2} §state{2})
  -- EC: wp; while (st{1}=state{2} /\ to_uint rate{2}=rate8 /\
  --            to_uint s_out{2} = to_uint out_ + size result{1} /\
  --            to_uint outlen{2} = to_uint s_outlen{2} /\
  --            outlen{1} = to_uint s_outlen{2} /\ good_ptr s_out{2} (to_uint s_outlen{2}) /\
  --            Glob.mem{2} = stores8 mem (to_uint out_) result{1}).
  -- (EC's `wp` finds nothing between the loop and the call)
  equiv_while (§st{1} = §state{2} ∧ W64.to_uint §rate{2} = rate8 ∧
      W64.to_uint §s_out{2} = W64.to_uint out_ + size §result{1} ∧
      W64.to_uint §outlen{2} = W64.to_uint §s_outlen{2} ∧
      §outlen{1} = W64.to_uint §s_outlen{2} ∧
      good_ptr §s_out{2} (W64.to_uint §s_outlen{2}) ∧
      §Glob.mem{2} = stores8 mem (W64.to_uint out_) §result{1})
  -- EC:  wp; ecall {2} (xtr_full_block_spec Glob.mem{2} state{2} out{2} outlen{2}); simplify.
  --      wp; ecall {2} (permutation_instantiation Glob.mem{2} state{2}); simplify.
  --      wp; skip; rewrite !ultE; progress; first 2 smt().
  --      + by rewrite size_cat H8 H0 size_squeezestate /#.
  --      + smt().
  --      + smt().
  --      + by rewrite H0 stores8_cat stores64_stores8 -squeezestateE.
  --      + by rewrite !ultE /#.
  --      + by move: H10; rewrite ultE /#.
  · stmt_wp
    equiv_ecall{2} (xtr_full_block_spec §Glob.mem{2} §state{2} §out{2} §outlen{2})
    stmt_wp
    equiv_ecall{2} (permutation_instantiation §Glob.mem{2} §state{2})
    stmt_wp; equiv_skip_ec
    rintro st₁ result₁ outlen₁ state₂ rate₂ s_out₂ outlen₂ s_outlen₂ mem₂
      ⟨⟨rfl, hrate, hsout, houtlen, rfl, hptr, rfl⟩, hg₁, hg₂⟩ r g hg ⟨-, rfl⟩
    rw [decide_eq_true_eq] at hg₁
    rw [W64.ultE, decide_eq_true_eq] at hg₂
    have hsq := size_squeezestate (sponge_permutation st₁)
    refine ⟨⟨by omega, hrate, by omega⟩, ?_⟩
    rintro r₁ g₁ ⟨hm, ho, hol⟩
    refine ⟨⟨rfl, hrate, by rw [size_cat, hsq]; omega, by omega, by omega, ?_⟩, ?_⟩
    · rw [hm, hg, stores64_stores8, stores8_cat, squeezestateE, hsout]
    · rw [W64.ultE, hrate, hol, houtlen]
  -- EC: wp; ecall {2} (add_final_block_spec state{2} in_0{2} inlen{2} trail_byte{2}); simplify.
  --     wp; while (st{1}=state{2} /\ to_uint rate{2} = rate8 /\
  --                m{1} = memread Glob.mem{2} (to_uint in_0{2}) (to_uint inlen{2}) /\
  --                good_ptr in_0{2} (to_uint inlen{2}) /\
  --                s_out{2} = out_ /\ outlen{1}=to_uint s_outlen{2} ).
  stmt_wp
  equiv_ecall{2} (add_final_block_spec §state{2} §in_0{2} §inlen{2} §trail_byte{2})
  stmt_wp
  equiv_while (§st{1} = §state{2} ∧ W64.to_uint §rate{2} = rate8 ∧
      §m{1} = memread §Glob.mem{2} (W64.to_uint §in_0{2}) (W64.to_uint §inlen{2}) ∧
      good_ptr §in_0{2} (W64.to_uint §inlen{2}) ∧ §s_out{2} = out_ ∧
      §outlen{1} = W64.to_uint §s_outlen{2})
  -- EC:  wp; ecall {2} (permutation_instantiation Glob.mem{2} state{2}); simplify.
  --      wp; ecall {2} (add_full_block_spec state{2} in_0{2} inlen{2} rate{2}); simplify.
  --      wp; skip; rewrite uleE; progress; first smt().
  --      + rewrite H5; congr; congr.
  --        rewrite /absorb_split /= memread64E -w8L2w64L2state; congr.
  --        by rewrite take_memread 1:/# min_lel /#.
  --      + rewrite /absorb_split /= drop_memread 1:/# H6 to_uintD_small ?H 1:/#.
  --        by rewrite H7 to_uintB ?uleE 1:/# H4.
  --      + by rewrite H6 H7 to_uintD_small 1:/# to_uintB ?uleE /#.
  --      + rewrite uleE H7 to_uintB ?uleE 1:/#.
  --        by move: H8; rewrite size_absorb_split2 size_mkseq /#.
  --      + move: H8; rewrite H7 uleE to_uintB ?uleE 1:/# => *.
  --        by rewrite size_absorb_split2 1:/# size_memread /#.
  · stmt_wp
    equiv_ecall{2} (permutation_instantiation §Glob.mem{2} §state{2})
    stmt_wp
    equiv_ecall{2} (add_full_block_spec §state{2} §in_0{2} §inlen{2} §rate{2})
    -- (EC's `wp` finds nothing before the call)
    equiv_skip_ec
    rintro st₁ m₁ outlen₁ state₂ rate₂ mem₂ in_0₂ inlen₂ s_out₂ s_outlen₂
      ⟨⟨rfl, hrate, rfl, hptr, rfl, rfl⟩, hg₁, hg₂⟩
    have hil := Wbnds inlen₂
    rw [decide_eq_true_eq, size_memread _ _ _ hil.1] at hg₁
    rw [W64.uleE, decide_eq_true_eq] at hg₂
    refine ⟨⟨by omega, hrate⟩, ?_⟩
    rintro r g hg ⟨hr1, hr2, hr3⟩ r₁ g₁ hg₁' ⟨-, hr₁⟩
    have h21 : W64.to_uint r.2.1 = W64.to_uint in_0₂ + rate8 := by
      rw [hr2, W64.to_uintD_small _ _ (by omega), hrate]
    have h22 : W64.to_uint r.2.2 = W64.to_uint inlen₂ - rate8 := by
      rw [hr3, W64.to_uintB _ _ (by rw [W64.uleE, decide_eq_true_eq]; exact hg₂), hrate]
    refine ⟨⟨?_, hrate, ?_, by omega, rfl, rfl⟩, ?_⟩
    · rw [hr₁, hr1, hg]
      congr 1
      simp only [absorb_split]
      rw [take_memread _ _ _ _ (by omega), min_eq_left hg₁, memread64E, addstate64_w8L]
      rfl
    · simp only [absorb_split]
      rw [drop_memread _ _ _ _ ⟨by omega, hg₁⟩, hg₁', hg, h21, h22]
    · rw [W64.uleE, h22, hrate,
        size_absorb_split2 _ (by rw [size_memread _ _ _ hil.1]; exact hg₁),
        size_memread _ _ _ hil.1]
  -- EC: wp; call {2} st0_spec; wp; skip; rewrite /inv_ptr => |> *; progress.
  --     + move: H4; rewrite size_mkseq uleE /max.
  --       by case: (0 < to_uint inlen{2}); smt().
  --     + move: H4; rewrite uleE H3 => ?.
  --       by rewrite size_memread /#.
  --     + by move: H5; rewrite uleE /#.
  --     + rewrite /addfinalblock; congr; congr; congr; congr.
  --       by apply W8.word_modeqP; rewrite to_uint_truncateu8 modz_mod H2.
  --     + by rewrite ultE H6.
  --     + by move: H9; rewrite ultE H6.
  --     + by move: H10; rewrite ultE H11 /#.
  --     + by rewrite H12 -stores8_cat.
  -- (the goal is one statement here: the conditions before the absorb loop, then, under the
  -- two loops' frames and invariants, those between them and those after the squeeze loop)
  stmt_wp
  equiv_call{2} st0_spec
  stmt_wp; equiv_skip_ec
  rintro m₁ outlen₁ trail_byte₁ rate₁ inlen₁ in_0₁ state₁ s_trail_byte₁ s_out₁ s_outlen₁ out₁
    outlen₁' mem₁ mem₂ in_0₂ inlen₂ s_out₂ s_outlen₂ s_trail_byte₂ rate₂ st₂ trail_byte₂ m₂
    result₂ outlen₂ out₂ outlen₂'
    ⟨rfl, ⟨hptr_in, hptr_out⟩, rfl, rfl, rfl, htb64, htb, hrate⟩ r g hg rfl
  have hil := Wbnds inlen₂
  have etb : truncateu8 s_trail_byte₂ = trail_byte₁ := by
    have e : W64.to_uint s_trail_byte₂ = (s_trail_byte₂.toNat : ℤ) := rfl
    rw [W8.to_uint_eq, to_uint_truncateu8, htb]
    omega
  refine ⟨⟨⟨rfl, hrate, by rw [hg], hptr_in, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [W64.uleE, size_memread _ _ _ hil.1, hrate]
  intro τ₁ τ₂ hF₁ hF₂ hI hc₁ hc₂
  obtain ⟨-, -, -, -, -, -, ftb, -, -, fres, foutlen, -, -, -, -, -, -⟩ := hF₁
  obtain ⟨fstb, -, -, -, fsout, -, -, fsoutlen, -, -, -, -, fmem⟩ := hF₂
  obtain ⟨hst, hrate', hm, hptr', -, houtlen⟩ := hI
  rw [W64.uleE, decide_eq_false_iff_not, hrate'] at hc₂
  refine ⟨⟨hrate', by omega, hptr'⟩, ?_⟩
  intro r' g' hg' hr'
  refine ⟨⟨⟨?_, hrate', ?_, houtlen, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hr', W8.to_uintK, fstb, etb, ftb, hst, hm, hg']
    rfl
  · rw [fsout, fres]
    exact (add_zero _).symm
  · rw [fsout, fsoutlen]
    exact hptr_out
  · rw [fres, stores8_nil, hg', fmem, hg]
  · rw [W64.ultE, hrate', houtlen]
  rintro τ₁' τ₂' hF₁' hF₂' hI' hc₁' hc₂' r'' g'' hg'' ⟨-, hr''⟩
  obtain ⟨hst', hrate'', hsout', houtlen2', houtlen', hptr'', hmem'⟩ := hI'
  rw [W64.ultE, decide_eq_false_iff_not, hrate''] at hc₂'
  refine ⟨⟨by omega, hptr''⟩, ?_⟩
  intro r₁ g₁ hm₁
  change Glob.mem.get g₁ = _
  rw [hm₁, hg'', hmem', hr'', hst', stores8_cat, hsout', houtlen']

end

end GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_corr
