import GaudisCrypt.Lib.EC.DListCall
import GaudisCrypt.Logic.ByPrEquiv

namespace GaudisCrypt.EC.DList.Program

variable {t : Type} [Inhabited t] (params : Params (t := t))

/-- EC's `equiv Sample_LoopSnoc_eq : Sample.sample ~ LoopSnoc.sample : ={n} ==> ={res}`. -/
theorem Sample_LoopSnoc_eq :
    equiv[ Sample.sample (n) ~ LoopSnoc.sample (n) : ={n} ==> ={res} ] := by
  bypr (res{1}) (res{2})
  rintro n m n' m' xs rfl
  exact (Sample.pr_sample n m xs).trans (LoopSnoc.pr_result n m' xs).symm

end GaudisCrypt.EC.DList.Program
