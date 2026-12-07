import GaudisCrypt.Logic.PHoareSeq
import GaudisCrypt.Logic.ECConseq

/-!
# EasyCrypt's `seq n : P` on a Hoare triple

    hoare_seq n : (P)        -- EC's `seq n : P`

Cut the code after its first `n` statements (EC's count), with the condition `P` in between.
Goals, in EC's order: `first`, the first `n` statements from the precondition to `P`; `second`,
the rest from `P` to the postcondition.  `P` is written like a condition of a `hoare[ ]` triple
(`§x`, the code's variables by name).  The rule is `hoare_seq` (`Logic/Hoare.lean`).
-/

namespace GaudisCrypt

open Lean Meta Elab Tactic GaudisCrypt.ECConseq PHoareSeq in
/-- **EC's `seq n : P`** on a Hoare triple: goals `first` and `second` (see the module
docstring). -/
elab "hoare_seq " n:num " : " P:term:max : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOfArity ``hoareStmt 3 do
    throwError "hoare_seq: expected a goal `hoareStmt A s B`, got{indentExpr ty}"
  let Pe ← elabCond ty 1 P
  liftMetaTactic1 fun g => some <$> Judgment.onStmt (splitLeading n.getNat) g
  let Ps ← Term.exprToSyntax Pe
  refineTagged (← `(hoare_seq (B := $Ps) ?second ?first)) [`first, `second]

end GaudisCrypt
