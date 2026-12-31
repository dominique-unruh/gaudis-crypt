import GaudisCrypt.Logic.EagerBridge
import GaudisCrypt.Logic.OracleGoals

/-!
# Opening eager procedure judgments

`eager_proc X using h as r` opens the two composite programs as an `equiv` statement.
`X` describes the shared state and `h` shows that the resampling procedure stays within it.
Both concrete procedures are checked against the same state by `within_lens`.
The name after `as` is the local holding the result on both sides.
-/

namespace GaudisCrypt

macro "eager_proc " X:term:max " using " h:term:max " as " r:ident : tactic => do
  let name := Lean.Syntax.mkStrLit r.getId.toString
  `(tactic| (
    refine eagerR_of_prhlStmt $X _ _ _ _ (y := localVarLens $name _) (fun _ _ => rfl)
      $h
      (procedureDenotation_inFootprint_of_within _ (by within_lens) (by within_lens) _)
      (procedureDenotation_inFootprint_of_within _ (by within_lens) (by within_lens) _)
      (fun _ _ => rfl) ?_
    unfold eagerLeftStmt eagerRightStmt))

/-- For an abstract caller, supply representability and separation of its globals.
The remaining goal is the eager judgment for each oracle in the interface. -/
macro "eager_proc " X:term:max " using " h:term:max " with " repr:term:max disj:term:max : tactic =>
  `(tactic| refine eager_call_module $X _ _ $repr $disj (by oracle_countable) _ $h _ _ ?_ _)

end GaudisCrypt
