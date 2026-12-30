import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Examples.Jasmin.Ex3
import GaudisCrypt.Lib.Jasmin.JTactics

/-!
# Multi-limb numbers as arrays: the loops of `ex3.jazz`

`Ex3.lean` is the output of `jasmin2ec --gaudi ex3.jazz -o Ex3.lean`, unmodified.

* A loop over the limbs is `hoare_while` with its invariant; what is left is closed by `smt_close`
  with the read-after-write lemma of the array theory (`BArray32.get64_set64`).
* A loop whose counter is a register (`bn_set0_while`): `jasmin_arith` knows the value of
  `i + 1` and of the unsigned comparison.
* The value of a number is `bnk 4 (BArray32.get64 a)` (`Lib/Jasmin/JBigNum.lean`, libjbn's
  `bnk`).  The comparison `bn_eq` keeps `acc = 0 ↔` the first `i` limbs agree (libjbn's `eqR_h`);
  the addition `bn_addc` keeps the sum of the first `i` limbs with its carry, a step being
  `bnkS_addc`.
* `test` calls the other procedures: each call is closed with the callee's specification,
  `hoare_ecall (bn_copy_spec §a)` when it has a logical variable (EC's `ecall`), `hoare_call`
  when it has none.
-/

namespace Ex3

open GaudisCrypt GaudisCrypt.Jasmin JBigNum

/-- `bn_set0`: every limb of the result is zero. -/
theorem bn_set0_spec :
    hoare[ M.bn_set0 (a) : True ==> ∀ j, 0 ≤ j → j < 4 → BArray32.get64 §res j = 0 ] := by
  hoare_proc
  hoare_while (0 ≤ §i ∧ §i ≤ 4 ∧ ∀ j, 0 ≤ j → j < §i → BArray32.get64 §a j = 0)
  · hoare_auto
    smt_close [BArray32.get64_set64]
  hoare_auto
  smt_close

/-- `bn_copy`: the limbs of the result are those of the argument. -/
theorem bn_copy_spec (a0 : BArray32.t) :
    hoare[ M.bn_copy (a) : §a = a0 ==>
      ∀ j, 0 ≤ j → j < 4 → BArray32.get64 §res j = BArray32.get64 a0 j ] := by
  hoare_proc
  hoare_while (§a = a0 ∧ 0 ≤ §i ∧ §i ≤ 4 ∧
    ∀ j, 0 ≤ j → j < §i → BArray32.get64 §r j = BArray32.get64 a0 j)
  · hoare_auto
    smt_close [BArray32.get64_set64]
  hoare_auto
  smt_close

/-- `bn_set0_while`: the same with a counter in a register. -/
theorem bn_set0_while_spec :
    hoare[ M.bn_set0_while (a) : True ==>
      ∀ j, 0 ≤ j → j < 4 → BArray32.get64 §res j = 0 ] := by
  hoare_proc
  hoare_while (W64.to_uint §i ≤ 4 ∧
    ∀ j, 0 ≤ j → j < W64.to_uint §i → BArray32.get64 §a j = 0)
  · hoare_auto
    rintro i a ⟨⟨h4, hinv⟩, hlt⟩
    have hi : W64.to_uint (i + W64.of_int 1) = W64.to_uint i + 1 := by jasmin_arith
    have h0 : 0 ≤ W64.to_uint i ∧ W64.to_uint i < 4 := by jasmin_arith
    smt_close [BArray32.get64_set64]
  hoare_auto
  refine fun a => ⟨fun j h0 h => ?_, fun τ ⟨h4, hinv⟩ hlt j hj0 hj => hinv j hj0 ?_⟩ <;>
    jasmin_arith

/-- `bn_eq`: `1` if the two numbers are equal, `0` if not. -/
theorem bn_eq_spec (a0 b0 : BArray32.t) :
    hoare[ M.bn_eq (a, b) : §a = a0 ∧ §b = b0 ==>
      §res = if bnk 4 (BArray32.get64 a0) = bnk 4 (BArray32.get64 b0) then 1 else 0 ] := by
  hoare_proc
  hoare_auto
  hoare_while (§a = a0 ∧ §b = b0 ∧ 0 ≤ §i ∧ §i ≤ 4 ∧
    (§acc = 0 ↔ bnk §i (BArray32.get64 a0) = bnk §i (BArray32.get64 b0)))
  · hoare_auto
    smt_close [orw_eq0, xorw_eq0, bnkS_eq_iff]
  hoare_auto
  simp only [jasmin_simp, BitVec.and_self, BitVec.ofNat_eq_ofNat]
  ec_progress <;> smt_close [bnk0]

/-- `bn_addc`: the sum of the two numbers, with its carry out. -/
theorem bn_addc_spec (a0 b0 : BArray32.t) :
    hoare[ M.bn_addc (a, b) : §a = a0 ∧ §b = b0 ==>
      bnk 4 (BArray32.get64 (§res).2) + 2 ^ 256 * b2i (§res).1 =
        bnk 4 (BArray32.get64 a0) + bnk 4 (BArray32.get64 b0) ] := by
  hoare_proc
  hoare_while (§b = b0 ∧ 1 ≤ §i ∧ §i ≤ 4 ∧
    (∀ j, §i ≤ j → j < 4 → BArray32.get64 §a j = BArray32.get64 a0 j) ∧
    bnk §i (BArray32.get64 §a) + 2 ^ (64 * (§i).toNat) * b2i §cf =
      bnk §i (BArray32.get64 a0) + bnk §i (BArray32.get64 b0))
  · hoare_auto
    rintro b i a cf ⟨⟨rfl, h1, h4, hfr, hinv⟩, hlt⟩
    have hlt := of_decide_eq_true hlt
    refine ⟨rfl, by omega, by omega, fun j hj hj4 => ?_, ?_⟩
    · rw [BArray32.get64_set64_ne _ _ _ _ (by omega)]
      exact hfr j (by omega) hj4
    · rw [hfr i le_rfl hlt]
      refine bnkS_addc (by omega) (by decide) hinv (fun j _ hj => ?_) ?_
      · rw [BArray32.get64_set64_ne _ _ _ _ (by omega)]
      · rw [BArray32.get64_set64_eq _ _ _ (by omega) (by omega)]
  hoare_auto
  rintro a b ⟨rfl, rfl⟩
  refine ⟨⟨rfl, fun j hj hj4 => ?_, ?_⟩, fun τ _ ⟨_, h1, h4, _, hinv⟩ hlt => ?_⟩
  · rw [BArray32.get64_set64_ne _ _ _ _ (by omega)]
  · rw [bnk1, bnk1, bnk1, BArray32.get64_set64_eq _ _ _ le_rfl (by omega)]
    jasmin_arith
  · have hi : (localVarLens "i" ℤ).get τ = 4 := by have := of_decide_eq_false hlt; omega
    rw [hi] at hinv
    simpa using hinv

/-- `test`: `2 * x` as a number of four limbs is zero exactly when `x` is.  The calls are
closed with the specifications above (`hoare_ecall`, `hoare_call`). -/
theorem test_spec (x0 : W64.t) :
    hoare[ M.test (x) : §x = x0 ==> §res = if x0 = 0 then 1 else 0 ] := by
  hoare_proc
  hoare_ecall (bn_eq_spec §a §b)
  hoare_call bn_set0_while_spec
  hoare_ecall (bn_addc_spec §a §b)
  hoare_ecall (bn_copy_spec §a)
  hoare_auto
  hoare_call bn_set0_spec
  hoare_auto
  rintro x rfl a1 - ha1 b1 - hb1 ⟨cf, a3⟩ - hadd b2 - hb2 _
  have hA : bnk 4 (BArray32.get64 (BArray32.set64 a1 0 x)) = x.toNat := by
    rw [bn_digit 4 _ (by omega) fun j h1 h4 => by
      rw [BArray32.get64_set64_ne _ _ _ _ (by omega)]; exact ha1 j (by omega) h4]
    rw [BArray32.get64_set64_eq _ _ _ le_rfl (by omega)]
  rw [bnk_setO 4 _ _ hb1, hA] at hadd
  rw [bnk_eq0 4 _ hb2]
  have h3 := bnk_cmp 4 (BArray32.get64 a3)
  have key : bnk 4 (BArray32.get64 a3) = 0 ↔ x = 0 := by
    constructor <;> intro h <;> jasmin_arith
  simp only [key]
  rfl

end Ex3
