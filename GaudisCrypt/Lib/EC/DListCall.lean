import GaudisCrypt.Lib.EC.DList
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.PrTactics
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Syntax.PrSyntax

/-!
# List sampling by repeated independent draws

Both procedures give each list its mass under `dlist`, including for nonpositive sample counts.
-/

namespace GaudisCrypt.EC

namespace DList.Program

open GaudisCrypt

variable {t : Type} [Inhabited t] (params : Params (t := t))

theorem Sample.pr_sample (k : ℤ) (m : VariableAssignment) (xs : List t) :
    Pr[ Sample.sample (k) @ &m : §res = xs ] = mu1 (dlist d k) xs := by
  byphoare (: §n = k ==> _)
  case hx => exact ENNReal.toReal_nonneg
  phoare_proc; phoare_rnd (pred1 xs); phoare_auto
  rintro i rfl
  exact ⟨mu_pred1 _ _, fun _ _ => Iff.rfl⟩

theorem LoopSnoc.pr_result (k : ℤ) (m : VariableAssignment) (xs : List t) :
    Pr[ LoopSnoc.sample (k) @ &m : §res = xs ] = mu1 (dlist d k) xs := by
  have h := congrArg ENNReal.toReal (LoopSnoc.pr_sample k m xs)
  exact h

end DList.Program

end GaudisCrypt.EC
