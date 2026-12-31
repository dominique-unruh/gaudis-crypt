import GaudisCrypt.Logic.PrTactics

/-! Splitting a procedure event and comparing probabilities up to a common bad event. -/

namespace GaudisCrypt.PrSplitTest

variable {sig : ProcedureSignature} (p q : Procedure sig) (a : sig.ParamType)
    (m : VariableAssignment) (E F bad : sig.ret → VariableAssignment → Prop)

-- Arbitrary procedures, including ones whose termination probability is less than one.
example : (p.Pr a m E : ℝ) = p.Pr a m (fun r g => E r g ∧ bad r g) +
    (p.Pr a m (fun r g => E r g ∧ ¬ bad r g) : ℝ) := by
  rw [Procedure.toReal_Pr_split p a m E bad]

-- Different events, both allowed to read the final memory. The bound fixes the bad event.
example (h : prhlProc (fun x g y g' => x = y ∧ g = g') p q
    (fun r g s g' => (bad r g ↔ bad s g') ∧ (¬ bad s g' → (E r g ↔ F s g')))) :
    |(p.Pr a m E : ℝ) - q.Pr a m F| ≤ q.Pr a m bad := by
  byequiv
  case judgment => exact h

-- A bound on a different run cannot supply the common bad event.
example (n : VariableAssignment)
    (h : |(p.Pr a m E : ℝ) - q.Pr a m F| ≤ q.Pr a n bad) :
    |(p.Pr a m E : ℝ) - q.Pr a m F| ≤ q.Pr a n bad := by
  fail_if_success byequiv
  exact h

-- The one-sided union bound still accepts an implication and does not require bad agreement.
example (h : prhlProc (fun x g y g' => x = y ∧ g = g') p q
    (fun r g s g' => E r g → F s g' ∨ bad s g')) :
    (p.Pr a m E : ℝ) ≤ q.Pr a m F + (q.Pr a m bad : ℝ) := by
  byequiv
  exact h

end GaudisCrypt.PrSplitTest
