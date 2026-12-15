import GaudisCrypt.Examples.SHA3.SmartCounter.Gconcl_list
import GaudisCrypt.Examples.SHA3.Impl.Jasmin.Sponge1600

/-!
# A parser for the block sponge: EasyCrypt's axioms on `parse` realized

`BlockSponge.ec` declares an operator `parse` with no definition, and `BlockSponge.ec` and
`Gconcl_list.ec` state axioms about it.  In this port they are the parameter classes
`BlockSponge.Params` and `Gconcl_list.Params`, and EasyCrypt's lemmas (`SHA3Indiff`,
`SHA3OIndiff`, …) hold for every parser that satisfies the axioms.  This file gives such a
parser, `Realization.parse`, as instances of the two classes, so that the final theorems can be
stated with no hypothesis on a parser (`MainTheorem.lean`).  No EasyCrypt file corresponds to
this one.

The two classes have the axioms that the proofs use: `formatK`, `parseK`, `valid_spec`,
`parse_gt0`, `parse_not_valid` and `parse_twice` (exception E15 of `notes/SHA3/Exceptions.md`).

## The parser

A query to the block sponge is a list `p` of blocks and the number `n` of blocks to squeeze, and
`format p n` is `p` followed by `n - 1` zero blocks.  `parse bs` strips the zero blocks at the
end of `bs` (`Common.strip`).  If what is left is a valid padded message `p`, the answer is `p`
and the number of stripped blocks plus one; otherwise it is `bs` and `1`.  A valid padded
message ends in a block that is not zero (`Common.valid_block_ends_not_b0`), so stripping
`format p n` gives back `p` (`Common.extendK`).
-/

namespace GaudisCrypt.SHA3.Realization

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3.Common

variable [SLCommon.Params]

/-- The parser: the valid padded message before the trailing zero blocks, with their number
plus one; the whole list with `1` if there is no such message. -/
def parse (bs : List block) : List block × ℤ :=
  if valid_block (strip bs).1 then ((strip bs).1, (strip bs).2 + 1) else (bs, 1)

/-- EasyCrypt's `axiom formatK`. -/
theorem formatK (bs : List block) : BlockSponge.format (parse bs).1 (parse bs).2 = bs := by
  unfold parse
  by_cases hv : valid_block (strip bs).1
  · rw [if_pos hv]
    change (strip bs).1 ++ nseq ((strip bs).2 + 1 - 1) b0 = bs
    rw [add_sub_cancel_right]
    exact stripK bs
  · rw [if_neg hv]
    simp [BlockSponge.format, nseq]

/-- EasyCrypt's `axiom parseK`. -/
theorem parseK (p : List block) (n : ℤ) (hn : 0 < n) (h : valid_block p) :
    parse (BlockSponge.format p n) = (p, n) := by
  have hs : strip (BlockSponge.format p n) = (p, n - 1) :=
    extendK p (n - 1) (valid_block_ends_not_b0 p h) (by omega)
  unfold parse
  rw [hs]
  simp [h]

/-- EasyCrypt's `axiom valid_spec` (it does not depend on the parser). -/
theorem valid_spec (p : List block) (h : valid_block p) : p ≠ [] := by
  rintro rfl
  exact valid_block_ends_not_b0 [] h rfl

/-- EasyCrypt's `axiom parse_gt0`. -/
theorem parse_gt0 (x : List block) : 0 < (parse x).2 := by
  unfold parse
  by_cases hv : valid_block (strip x).1
  · rw [if_pos hv]
    change 0 < (strip x).2 + 1
    have := strip_ge0 x
    omega
  · rw [if_neg hv]
    exact one_pos

/-- If `x` followed by zero blocks is `c` followed by zero blocks, and `c` ends in a block that
is not zero, then `x` is `c` followed by zero blocks. -/
theorem eq_append_replicate_of_append_replicate (x c : List block) (m k : ℕ)
    (hc : last b0 c ≠ b0) (h : x ++ List.replicate m b0 = c ++ List.replicate k b0) :
    ∃ j : ℕ, x = c ++ List.replicate j b0 := by
  rcases List.append_eq_append_iff.mp h with ⟨a, hca, hrep⟩ | ⟨a, hxa, hrep⟩
  · -- `c = x ++ a`, and `a` consists of zero blocks: `a` is empty
    have hall : ∀ z ∈ a, z = b0 := fun z hz =>
      List.eq_of_mem_replicate (hrep ▸ List.mem_append_left _ hz)
    rcases List.eq_nil_or_concat a with rfl | ⟨a', z, rfl⟩
    · exact ⟨0, by simpa using hca.symm⟩
    · exfalso
      apply hc
      have hz : z = b0 := hall z (by simp)
      rw [hca, List.concat_eq_append, ← List.append_assoc]
      simp [last, hz]
  · -- `x = c ++ a`, and `a` consists of zero blocks
    have hall : ∀ z ∈ a, z = b0 := fun z hz =>
      List.eq_of_mem_replicate (hrep ▸ List.mem_append_left _ hz)
    exact ⟨a.length, by rw [hxa, List.eq_replicate_iff.mpr ⟨rfl, hall⟩]; simp⟩

/-- EasyCrypt's `axiom parse_not_valid`. -/
theorem parse_not_valid (x : List block) (hx : ¬ valid_block (parse x).1) (i : ℤ) :
    ¬ valid_block (parse (BlockSponge.format (parse x).1 i)).1 := by
  -- what is left of `x` after stripping is not valid, so `parse x = (x, 1)`
  have hcore : ¬ valid_block (strip x).1 := by
    intro hv
    apply hx
    unfold parse
    rw [if_pos hv]
    exact hv
  have hPx : parse x = (x, 1) := by
    unfold parse
    rw [if_neg hcore]
  rw [hPx]
  change ¬ valid_block (parse (BlockSponge.format x i)).1
  obtain ⟨y, hy⟩ : ∃ y, y = BlockSponge.format x i := ⟨_, rfl⟩
  rw [← hy]
  -- what is left of `y = format x i` after stripping is not valid: it would be what is left
  -- of `x`
  have ha : ¬ valid_block (strip y).1 := by
    intro hv
    have hlast := valid_block_ends_not_b0 _ hv
    have h1 : extend (strip y).1 (strip y).2 = BlockSponge.format x i := (stripK y).trans hy
    obtain ⟨j, hj⟩ := eq_append_replicate_of_append_replicate x (strip y).1 (i - 1).toNat
      (strip y).2.toNat hlast h1.symm
    have e : x = extend (strip y).1 (j : ℤ) := by simpa [extend, nseq] using hj
    apply hcore
    have hs : strip x = ((strip y).1, (j : ℤ)) := by
      conv_lhs => rw [e]
      exact extendK _ _ hlast (Int.natCast_nonneg j)
    rw [hs]
    exact hv
  -- and `y` itself is not valid: it would be what is left of itself
  have hb : ¬ valid_block y := by
    intro hv
    apply ha
    have hs : strip y = (y, 0) := by
      have := extendK y 0 (valid_block_ends_not_b0 y hv) le_rfl
      simpa [extend, nseq] using this
    rw [hs]
    exact hv
  unfold parse
  rw [if_neg ha]
  exact hb

/-- EasyCrypt's `axiom parse_twice`. -/
theorem parse_twice (p : List block) (n : ℤ) (x : List block) (h : (p, n) = parse x) (i : ℤ)
    (hi : 0 < i ∧ i ≤ n) : parse (BlockSponge.format p i) = (p, i) := by
  unfold parse at h
  by_cases hv : valid_block (strip x).1
  · rw [if_pos hv] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact parseK _ i hi.1 hv
  · rw [if_neg hv] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain rfl : i = 1 := by omega
    have hf : BlockSponge.format p 1 = p := by simp [BlockSponge.format, nseq]
    rw [hf]
    unfold parse
    rw [if_neg hv]

/-! ## The instances -/

/-- `BlockSponge.Params` has an instance: EasyCrypt's `op parse` with `formatK` and `parseK`. -/
instance instBlockSpongeParams : BlockSponge.Params := ⟨parse, formatK, parseK⟩

/-- `Gconcl_list.Params` has an instance, over the parser above: EasyCrypt's `valid_spec`,
`parse_gt0`, `parse_not_valid` and `parse_twice`. -/
instance instGconclListParams : Gconcl_list.Params where
  valid_spec := fun p h => valid_spec p (of_decide_eq_true h)
  parse_gt0 := parse_gt0
  parse_not_valid := fun x h i => decide_eq_false (parse_not_valid x (of_decide_eq_false h) i)
  parse_twice := parse_twice

end GaudisCrypt.SHA3.Realization

/-! ## The numeric parameters

The classes of numeric parameters have instances as well, here for the rate 1088 and the
capacity 512 of SHA3-256 with the bound `2 ^ 64`: `SLCommon.Params` (the rate, the capacity and
the bound on the number of calls to the permutation), the class of the theorems of
`MainTheorem.lean`, and with it `Impl.Jasmin.Sponge1600.Params`, the further class of the
theorem about the Jasmin code (`Impl.Jasmin.Correctness.keccak_1600_sponge`).  That theorem
takes `BlockSponge.Params` too, which has the instance above for every `SLCommon.Params`. -/

namespace GaudisCrypt.SHA3

example : ∃ p : SLCommon.Params, @Impl.Jasmin.Sponge1600.Params p.toParams :=
  ⟨{ toParams := ⟨1088, 512, by norm_num, by norm_num⟩, max_size := 2 ^ 64,
     max_ge0 := by norm_num },
    @Impl.Jasmin.Sponge1600.Params.mk (_) (by decide) (by decide) (by decide)⟩

end GaudisCrypt.SHA3
