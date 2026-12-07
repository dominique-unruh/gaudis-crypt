import GaudisCrypt.Lib.Jasmin.JWordALU
import GaudisCrypt.Lib.Jasmin.JSlh
import GaudisCrypt.Lib.Jasmin.JMemory
import GaudisCrypt.Lib.Jasmin.JByteArray

/-!
# Jasmin's x86-64 model (EasyCrypt `eclib/JModel_x86.ec`, `JModel_common.ec`)

The file an extracted x86-64 program imports: the words, the memory, the arrays, speculative
load hardening, and the instructions.  The scalar instructions are here; the vector ones
(`VPADD_16u16`, …) are not ported yet.
-/

namespace GaudisCrypt.Jasmin

jasmin_alu 8
jasmin_alu 16
jasmin_alu 32
jasmin_alu 64

/-! ### `JModel_common` -/

def copy_8 {α : Type} (x : α) : α := x
def copy_16 {α : Type} (x : α) : α := x
def copy_32 {α : Type} (x : α) : α := x
def copy_64 {α : Type} (x : α) : α := x
def copy_128 {α : Type} (x : α) : α := x
def copy_256 {α : Type} (x : α) : α := x

def NOP (_ : Unit) : Unit := ()

/-! ### The instructions of `JModel_x86` -/

abbrev set0_128 : W128.t := 0
abbrev set0_256 : W256.t := 0

/-- `MOVZX32`: a 32-bit result written to a 64-bit register. -/
abbrev MOVZX32 (x : W32.t) : W64.t := W64.of_int (W32.to_uint x)

def MOV_8 (x : W8.t) : W8.t := x
def MOV_16 (x : W16.t) : W16.t := x
def MOV_32 (x : W32.t) : W32.t := x
def MOV_64 (x : W64.t) : W64.t := x

def MOVSX_u16s8 (x : W8.t) : W16.t := W16.of_int (W8.to_sint x)
def MOVSX_u32s8 (x : W8.t) : W32.t := W32.of_int (W8.to_sint x)
def MOVSX_u64s8 (x : W8.t) : W64.t := W64.of_int (W8.to_sint x)
def MOVSX_u16s16 (x : W16.t) : W16.t := W16.of_int (W16.to_sint x)
def MOVSX_u32s16 (x : W16.t) : W32.t := W32.of_int (W16.to_sint x)
def MOVSX_u64s16 (x : W16.t) : W64.t := W64.of_int (W16.to_sint x)
def MOVSX_u32s32 (x : W32.t) : W32.t := W32.of_int (W32.to_sint x)
def MOVSX_u64s32 (x : W32.t) : W64.t := W64.of_int (W32.to_sint x)

def MOVZX_u16u8 (x : W8.t) : W16.t := W16.of_int (W8.to_uint x)
def MOVZX_u32u8 (x : W8.t) : W32.t := W32.of_int (W8.to_uint x)
def MOVZX_u64u8 (x : W8.t) : W64.t := W64.of_int (W8.to_uint x)
def MOVZX_u32u16 (x : W16.t) : W32.t := W32.of_int (W16.to_uint x)
def MOVZX_u64u16 (x : W16.t) : W64.t := W64.of_int (W16.to_uint x)
def MOVZX_u64u32 (x : W32.t) : W64.t := W64.of_int (W32.to_uint x)

abbrev XCHG_8 (x y : W8.t) : W8.t × W8.t := swap_ x y
abbrev XCHG_16 (x y : W16.t) : W16.t × W16.t := swap_ x y
abbrev XCHG_32 (x y : W32.t) : W32.t × W32.t := swap_ x y
abbrev XCHG_64 (x y : W64.t) : W64.t × W64.t := swap_ x y

def CLC : Bool := false
def STC : Bool := true

def BSWAP_32 (w : W32.t) : W32.t := JWord.bswap 4 w
def BSWAP_64 (w : W64.t) : W64.t := JWord.bswap 8 w

end GaudisCrypt.Jasmin
