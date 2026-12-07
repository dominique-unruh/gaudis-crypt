import GaudisCrypt.Examples.SHA3.Impl.Spec1600
import GaudisCrypt.Lib.Jasmin.JTactics
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.ECWhile
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.ECAutoStrict

/-!
# The Jasmin sponge computes its specification (EasyCrypt `proof/impl/keccak_1600_corr.ec`)

`Keccak_1600_ref.lean` is the extracted reference implementation; this file proves its
procedures against the operators of `Spec1600.lean`, as EasyCrypt's does: for each leaf
procedure a Hoare triple (`_spec_h`), its termination (`_spec_ll`) and the two together
(`_spec`), then `spec_correct`, the equivalence of `Spec.f` and `M.__keccak_1600`.

Ported so far: `st0_spec_h`, `st0_spec_ll`, `add_full_block_spec_h`, `add_full_block_spec_ll`.

Translation:
* EasyCrypt's `while (0 <= i <= 25 /\ forall k, 0 <= k < i => state.[k] = W64.zero)` is
  `hoare_while` with that invariant, the words read with `BArray200.get64`.
* `apply Array25.ext_eq` (an array is its words) is `BArray200.ext_eq64`.
* `islossless; while true (25 - i)` is `phoare_proc; phoare_while True ((25 - §i).toNat)`.
* `#[4:]pre` in an invariant (the conjuncts of the precondition from the fourth on) is written
  out.
* `progress` and the goals it numbers (`H3`, …): the conditions are introduced by name
  (`rintro`), the equations between variables substituted, and each of EasyCrypt's bullets is
  one step here, with its `rewrite` chain kept.
* `W64.modulus` is `2 ^ 64`; `to_uint_shr` on Jasmin's shift by a byte is `W64.shr_div`.

Gap list:
* GAP 1: EasyCrypt's `conseq st0_spec_ll st0_spec_h` (a `phoare … = 1` of a procedure from its
  termination and its Hoare triple, both lemmas).  `phoare_conseq (: _ ==> True) (: _ ==> _)`
  does this on a statement, with the two parts as goals; on a procedure with the two parts
  given there is no rule yet, so `st0_spec` and `add_full_block_spec` are not stated.
* GAP 2: EasyCrypt's `have Wbnds := W64.to_uint_cmp.` before `proc`: with that quantified fact in
  the context `stmt_sp` and `hoare_auto` reach the recursion limit.  The bounds are stated where
  they are used (`W64.to_uint_cmp i`).
-/

namespace GaudisCrypt.SHA3.Impl.Keccak_1600_corr

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin Keccak_1600_ref Spec1600 JWordList Sponge1600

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

section

variable [Params]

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
    have hi0 := (W64.to_uint_cmp i).1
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

end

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

end GaudisCrypt.SHA3.Impl.Keccak_1600_corr
