import GaudisCrypt.Logic.PHoareRnd

/-!
# EasyCrypt's `conseq f_ll f_h` on `phoare[ f : P ==> Q ] = 1`

    phoare_conseq f_ll (f_h a b)        -- EC's `conseq f_ll (f_h a b)`

A procedure meets its specification with probability `1` when it is lossless (`f_ll : islossless
f`) and the specification holds as a Hoare triple (`f_h : hoare[ f : P ==> Q ]`).  This is the
form on a procedure with the two facts given as lemmas; on a statement, with the two facts as
goals, it is `phoare_conseq (: _ ==> True) (: _ ==> _)` (`Logic/PHoareRnd.lean`).
-/

namespace GaudisCrypt

/-- **EC's `conseq f_ll f_h`** on `phoare[ f : P ==> Q ] = 1`: the procedure is lossless, and `Q`
holds after it (a Hoare triple). -/
theorem phoareProc_eq_one_of_hoare_lossless {sig}
    {A : sig.ParamType → VariableAssignment → Prop} {p : Procedure sig}
    {Q : sig.ret → VariableAssignment → Prop} (hl : p.IsLossless) (hh : hoareProc A p Q) :
    phoareProc A p (fun v g => indicatorE (Q v g)) Eq (fun _ _ => 1) := by
  intro args σ hA
  have h0 : p.ewp args (fun v g => indicatorE (¬ Q v g)) σ = 0 :=
    hoareProc_iff_phoareProc.mp hh args σ hA
  have h1 : p.ewp args (fun v g => indicatorE (Q v g) + indicatorE (¬ Q v g)) σ = 1 := by
    simp only [indicatorE_add_not]; exact hl args σ
  rw [Procedure.ewp_add, h0, add_zero] at h1
  exact h1

/-- **EC's `conseq f_ll f_h`** on `phoare[ f : P ==> Q ] = 1` about a procedure: `f_ll` its
losslessness, `f_h` its Hoare triple with the same conditions (see the module docstring). -/
macro "phoare_conseq " hl:term:max ppSpace hh:term:max : tactic =>
  `(tactic| exact GaudisCrypt.phoareProc_eq_one_of_hoare_lossless $hl $hh)

end GaudisCrypt
