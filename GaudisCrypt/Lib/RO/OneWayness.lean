import GaudisCrypt.Logic.ECCallFrame
import GaudisCrypt.Logic.PHoareSeq
import GaudisCrypt.Logic.ECWhileHoare
import GaudisCrypt.Logic.ECCallUpto
import GaudisCrypt.Logic.StmtSwap
import GaudisCrypt.Lib.RO.Games

/-!
# One-wayness by deferred sampling

Program a uniform challenge at a secret key, then remove the programming.
There are two ways to win. A query can hit the secret key or an independent
draw can match the challenge. The verification query counts in both bounds.
-/

set_option ec.strict true
namespace GaudisCrypt.Lib.RO.OneWayness
open GaudisCrypt GaudisCrypt.EC

variable {X Y : Type} [Inhabited X] [Inhabited Y] [DecidableEq X] [Fintype X] [Fintype Y]
theory_params

clone import GaudisCrypt.Lib.RO.Games as G with type X <- X, type Y <- Y
open G.H G.H.R G.H.R.Lazy

section
variable [DecidableEq Y]

module_var OW.challenge : Y
module_var OW.response : X

module OW (A : Step) (q : ℕ) using (O : POracle) {
  proc run (y : Y) : Bool {
    var z : Y;
    OW.challenge <- $y;
    _ <- call Rounds(A, q, O).run ();
    z <- call O.o ($OW.response);
    return decide ($z = $y)
  };
}

section
declare module A <: Step {-LRO.m}

theorem ow_preprogram (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Challenge.run (OW.run A q))).main (()) @ &m : §res ] =
    Pr[ Exp(LRO, (Programmed.run (OW.run A q))).main (()) @ &m : §res ] := by
  exact G.preprogram((OW.run A q)) m
end

section
declare module A <: Step {-tables}

theorem ow_transfer (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Challenge.run (OW.run A q))).main (()) @ &m : §res ] =
    Pr[ Exp(Eager, (Challenge.run (OW.run A q))).main (()) @ &m : §res ] := by
  exact G.H.eq_eager_sampling((Challenge.run (OW.run A q))) m
end
end

section
declare module D <: Client {-LRO.m, -Key.secret}
variable (D_ll : ∀ (O <: POracle {-D}), islossless O.o → islossless D(O).run)

include D_ll in
theorem unprogram (m : VariableAssignment) :
    Pr[ Exp(LRO, (Programmed.run D)).main (()) @ &m : §res ] ≤
    Pr[ Independent(id, D).main () @ &m : §res ] +
    Pr[ Independent(id, D).main () @ &m : FMap.dom §LRO.m §Key.secret ] := by
  byequiv; equiv_proc; stmt_inline*; stmt_wp
  equiv_call (_ : FMap.dom §LRO.m §Key.secret,
    FMap.eq_except (pred1 §Key.secret{2}) §LRO.m{1} §LRO.m{2}) (lossless := D_ll)
  · equiv_proc; equiv_auto; ec_progress
    all_goals simp only [FMap.eq_except, pred1, FMap.domE, FMap.get_setE] at *
    all_goals try grind
    rename_i heq h _ _
    exact congrArg oget (heq _ (by grind))
  · islossless
  · phoare_proc; phoare_auto; ec_progress
    · exact uniform_ll
    · rw [FMap.mem_set]; exact .inl (by assumption)
  · islossless
  equiv_auto; ec_progress
  simp only [pred1, FMap.get_setE] at *; grind
end

section
variable [DecidableEq Y]
declare module A <: Step {-LRO.m, -Key.secret}

/-- Defer the secret key draw until after all queries, including verification. -/
theorem key_bound (q : ℕ) (m : VariableAssignment) :
    Pr[ Independent(id, (OW.run A q)).main () @ &m : FMap.dom §LRO.m §Key.secret ] ≤
      ((q : ℝ) + 1) / Fintype.card X := by
  byphoare (: True ==> _)
  phoare_proc
  stmt_swap 2 2
  phoare_seq 3 : (True) 1 (ENNReal.ofReal (((q : ℝ) + 1) / Fintype.card X))
    1 0 ((FMap.fdom §LRO.m).card ≤ q + 1)
  case invariant =>
    stmt_inline*; hoare_auto
    hoare_while ((FMap.fdom §LRO.m).card ≤ §i ∧ §i ≤ q)
    · hoare_auto
      hoare_call (: True ==> True) / LRO.m
      hoare_auto; ec_progress
      rename_i hx; rw [FMap.fcard_set hx]; omega
    hoare_auto; ec_progress
    rename_i hx; rw [FMap.fcard_set hx]; omega
  case second_E =>
    phoare_auto; ec_intro; intro hs
    simpa using G.uniform_dom _ (q+1) hs
  case second_notE => phoare_auto; ec_progress
  case bound => simp
end

-- Keep the sampled output separate from the public, writable challenge.
module_var Target.value : Y

module Target (n : ℕ) using (D : Client) {
  proc main () : Bool {
    var b : Bool;
    _ <- call (Limited n).init ();
    Key.secret <$ (SubProbability.uniform : SubProbability X);
    Target.value <$ (SubProbability.uniform : SubProbability Y);
    b <- call D((Limited n)).run ($Target.value);
    return $b
  };
}

section
declare module D <: Client {-LRO.m, -Limited.count, -Target.value, -Key.secret}

/-- Each new entry matches the independent target with probability `1 / |Y|`. -/
theorem target_bound (n : ℕ) (m : VariableAssignment) :
    Pr[ Target(n, D).main () @ &m : FMap.rng §LRO.m §Target.value ] ≤
      (n : ℝ) / Fintype.card Y := by
  byphoare (: True ==> _)
  phoare_proc; stmt_inline*
  fel §Limited.count (fun _ => (Fintype.card Y : ENNReal)⁻¹) (n : ℤ)
    (FMap.rng §LRO.m §Target.value) [§Limited.count < (n : ℤ)] (True)
  case sum =>
    rw [sum_Ico_toNat n (fun _ => (Fintype.card Y : ENNReal)⁻¹),
      ENNReal.ofReal_div_of_pos (by positivity)]
    simp [div_eq_mul_inv]
  case init =>
    hoare_auto; ec_progress; exact FMap.rng_empty (α := X) _ (by assumption)
  case step =>
    phoare_proc; phoare_auto; ec_intro
    rintro ⟨hr, hn⟩
    by_cases hx : FMap.dom LRO_m x1
    · simp [hn, hx, indicatorE_of_not hr]
    simp only [decide_eq_true_eq, ite_eq_left hn, ite_eq_left hx]
    rw [Finset.sum_eq_single value]
    · simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_left (indicatorE_le_one ((LRO_m.set x1 value).rng value)) (Fintype.card Y : ENNReal)⁻¹
    · intro a _ ha; simp [indicatorE_of_not (mt (FMap.eq_of_rng_set hr) ha)]
    · simp
  case incr =>
    intro c; hoare_proc; hoare_auto; ec_progress
  case same =>
    intro c; hoare_proc; hoare_auto; ec_progress
  case keep =>
    hoare_proc; hoare_auto; ec_progress
    exact FMap.rng_set_of_rng (by assumption) (by assumption) _
end

section
variable [DecidableEq Y]
declare module A <: Step {-LRO.m, -Limited.count, -Target.value, -Key.secret}

theorem output_le_target (q : ℕ) (m : VariableAssignment) :
    Pr[ Independent(id, (OW.run A q)).main () @ &m : §res ] ≤
    Pr[ Target((q+1), (OW.run A q)).main () @ &m : FMap.rng §LRO.m §Target.value ] := by
  byequiv; equiv_proc
  stmt_inline 1
  equiv_seq 6 6 : (={OW.response, LRO.m} ∧ §y{1} = §Target.value{2} ∧
    §Limited.count{2} = (q : ℤ))
  · stmt_inline*
    equiv_while (={i, glob A, Round.query, Round.answer, OW.response, LRO.m} ∧
      §y{1} = §Target.value{2} ∧ §Limited.count{2} = (§i{1} : ℤ) ∧ §i{1} ≤ q)
    · equiv_auto
      equiv_call (_ : ={glob A, Round.query, Round.answer, OW.response})
      ro_agreement Round.answer
      equiv_auto; ec_progress
    equiv_auto; ec_progress
    apply agree_write _ rfl; ec_close
  stmt_inline*; equiv_auto; ec_progress
  · exact ⟨_, FMap.get_some _ _ (by assumption)⟩
  · exact ⟨_, FMap.get_some _ _ ((FMap.mem_set _ _ _ _).mpr (.inr rfl))⟩
end

section
variable [DecidableEq Y] (A : Step) (A_ll : islossless A.step)
include A_ll in
theorem ow_ll (q : ℕ) (O : POracle) (hO : islossless O.o) :
    islossless (Module.app (OW.run A q) O) := by
  phoare_proc; phoare_call hO; phoare_call (G.rounds_ll A A_ll q O hO); phoare_auto
end

section
variable [DecidableEq Y]
declare module A <: Step {-LRO.m, -Limited.count, -Target.value, -Key.secret}
variable (A_ll : islossless A.step)
include A_ll in
theorem ow_lazy_bound (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Challenge.run (OW.run A q))).main (()) @ &m : §res ] ≤
      ((q : ℝ) + 1) / Fintype.card Y + (q + 1) / Fintype.card X := by
  have ll := ow_ll q
  have h := unprogram((OW.run A q)) (fun O _ => ll O) m
  have hk := key_bound q m
  have hy := (output_le_target q m).trans (target_bound((OW.run A q)) (q+1) m)
  rw [ow_preprogram]
  exact h.trans (add_le_add (by simpa using hy) hk)
end

section
variable [DecidableEq Y]
declare module B <: Step {-tables, -Limited.count, -Target.value, -Key.secret}
variable (B_ll : islossless B.step)
include B_ll in
theorem ow_eager_bound (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Eager, (Challenge.run (OW.run B q))).main (()) @ &m : §res ] ≤
      ((q : ℝ) + 1) / Fintype.card Y + (q + 1) / Fintype.card X := by
  rw [← ow_transfer(B)]
  exact ow_lazy_bound(B) B_ll q m
end
end GaudisCrypt.Lib.RO.OneWayness
