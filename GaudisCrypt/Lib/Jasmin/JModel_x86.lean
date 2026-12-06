import GaudisCrypt.Lib.Jasmin.JWord
import GaudisCrypt.Lib.Jasmin.JMemory
import GaudisCrypt.Lib.Jasmin.JByteArray

/-!
# Jasmin's x86-64 model (EasyCrypt `eclib/JModel_x86.ec`, `JModel_common.ec`), first slice

The file an extracted x86-64 program imports: the words, the memory, the arrays, and the
instructions.  So far: the add-with-carry and subtract-with-borrow of each size.
-/

namespace GaudisCrypt.Jasmin

abbrev adc_8 := W8.addc
abbrev adc_16 := W16.addc
abbrev adc_32 := W32.addc
abbrev adc_64 := W64.addc
abbrev sbb_8 := W8.subc
abbrev sbb_16 := W16.subc
abbrev sbb_32 := W32.subc
abbrev sbb_64 := W64.subc

/-- EasyCrypt's theory `SLH64` (speculative load hardening), which every extracted file imports;
its operators are not ported yet. -/
def SLH64.ported : Bool := false

end GaudisCrypt.Jasmin
