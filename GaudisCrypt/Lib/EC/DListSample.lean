import GaudisCrypt.Lib.EC.DListCall
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.ECInline
import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Syntax.Syntax

/-!
# EasyCrypt's `Sample_LoopSnoc_eq` (`DList.ec`, theory `Program`)

    equiv Sample_LoopSnoc_eq : Sample.sample ~ LoopSnoc.sample : ={n} ==> ={res}.

A lemma of the theory `Program` (a clone has it: `PBool.Sample_LoopSnoc_eq`), in a file of its
own: its proof is a script (`proc`, `inline`, `sim`), and `DList.lean` comes before the tactics.
EC proves it through `Sample_Loop_eq` and `Loop_LoopSnoc_eq`; here the sampling of `dlist d n` is
the run of `LoopSnoc.sample(n)` (`prhlStmt_dlist_left`, from `LoopSnoc.sample_denotation`).
-/

namespace GaudisCrypt.EC

namespace DList.Program

open GaudisCrypt

-- (the theory `Program` of `DList.lean`, continued: its section variables again)
variable {t : Type} [Inhabited t] (params : Params (t := t))

/-- EC's `equiv Sample_LoopSnoc_eq : Sample.sample ~ LoopSnoc.sample : ={n} ==> ={res}`. -/
theorem Sample_LoopSnoc_eq :
    equiv[ Sample.sample (n) ~ LoopSnoc.sample (n) : ={n} ==> ={res} ] := by
  equiv_proc
  refine prhlStmt_dlist_left _ (unsafe_make_rvalue (localVarLens "n" ℤ).toGetter) (fun _ => rfl) ?_
  stmt_inline{1} (LoopSnoc.sample)
  sim

end DList.Program

end GaudisCrypt.EC
