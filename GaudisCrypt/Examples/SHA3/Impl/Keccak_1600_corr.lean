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

Ported so far: `st0_spec_h`, `st0_spec_ll`.

Translation:
* EasyCrypt's `while (0 <= i <= 25 /\ forall k, 0 <= k < i => state.[k] = W64.zero)` is
  `hoare_while` with that invariant, the words read with `BArray200.get64`.
* `apply Array25.ext_eq` (an array is its words) is `BArray200.ext_eq64`.
* `islossless; while true (25 - i)` is `phoare_proc; phoare_while True ((25 - §i).toNat)`.

Gap list:
* GAP 1: EasyCrypt's `conseq st0_spec_ll st0_spec_h` (a `phoare … = 1` of a procedure from its
  termination and its Hoare triple, both lemmas).  `phoare_conseq (: _ ==> True) (: _ ==> _)`
  does this on a statement, with the two parts as goals; on a procedure with the two parts
  given there is no rule yet, so `st0_spec` is not stated.
-/

namespace GaudisCrypt.SHA3.Impl.Keccak_1600_corr

open GaudisCrypt GaudisCrypt.Jasmin Keccak_1600_ref Spec1600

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

end GaudisCrypt.SHA3.Impl.Keccak_1600_corr
