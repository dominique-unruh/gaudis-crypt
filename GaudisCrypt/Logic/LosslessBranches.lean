import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.ECIf

/-!
# Losslessness of nested conditionals with abstract calls

Use `islossless_branches` on a losslessness goal when a branch contains an
abstract call. Each branch must be lossless for every input. The tactic
leaves the losslessness of the abstract callees as separate goals.
-/

namespace GaudisCrypt

/-- A conditional is lossless if each branch is lossless on every input. -/
theorem phoareStmt_if_lossless {c : Getter Bool ProgramState} {t e : Stmt}
    (ht : phoareStmt (fun _ => True) t (fun _ => 1) Eq (fun _ => 1))
    (he : phoareStmt (fun _ => True) e (fun _ => 1) Eq (fun _ => 1)) :
    phoareStmt (fun _ => True) (StmtWithHoles.ifThenElse c t e)
      (fun _ => 1) Eq (fun _ => 1) :=
  phoareStmt_if (phoareStmt_pre ht (by simp)) (phoareStmt_pre he (by simp))

open Lean Elab Tactic in
/-- Separate the last statement of a nontrivial sequence. -/
elab "lossless_split_last" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOf ``phoareStmt do failure
  let n ← PHoareRnd.stmtLength (ty.getArg! 1)
  unless n > 1 do failure
  evalTactic (← `(tactic| phoare_seq_lossless $(Syntax.mkNumLit (toString (n - 1))) : (True)))

/-- Split nested conditionals and sequences in a losslessness proof.
Reuse islossless on the leaves, leaving abstract calls as side goals. -/
macro "islossless_branches" : tactic =>
  `(tactic| (
    first | phoare_proc | (module_norm; phoare_proc) | skip
    repeat' first | lossless_split_last | apply phoareStmt_if_lossless
    all_goals islossless))

end GaudisCrypt
