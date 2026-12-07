import GaudisCrypt.Lib.Jasmin.JWord

/-!
# The instructions with their flags (EasyCrypt `eclib/JWord.ec`, theories `ALU` and `SHIFT`)

EasyCrypt defines each instruction once per word size (`ADD_8`, …, `ADD_64`), by a template.
Here each is one definition over `BitVec n`, `JWord.ALU.ADD`, and `jasmin_alu 64` names its
instances as the extracted code does (`ADD_64`, …).

An instruction returns its flags before its result, in the order `OF`, `CF`, `SF`, `PF`, `ZF`.
A flag the instruction leaves unspecified is `undefined_flag`, about which nothing is known.

Not ported: `DIV`, `IDIV`, `BT`, `RCL`, `RCR`, `LZCNT`, `BSR`.
-/

namespace GaudisCrypt.Jasmin

/-- EasyCrypt's `undefined_flag`: the value of a flag an instruction leaves unspecified. -/
opaque undefined_flag : Bool

/-- The five flags `OF`, `CF`, `SF`, `PF`, `ZF`. -/
abbrev RFlags := Bool × Bool × Bool × Bool × Bool

@[jasmin_simp] def rflags_of_mul (ov : Bool) : RFlags :=
  (ov, ov, undefined_flag, undefined_flag, undefined_flag)

@[jasmin_simp] def rflags_undefined : RFlags :=
  (undefined_flag, undefined_flag, undefined_flag, undefined_flag, undefined_flag)

/-- The flags, then a result. -/
@[jasmin_simp]
def flags_w {α : Type} (fs : RFlags) (w : α) : Bool × Bool × Bool × Bool × Bool × α :=
  (fs.1, fs.2.1, fs.2.2.1, fs.2.2.2.1, fs.2.2.2.2, w)

/-- The flags, then two results. -/
@[jasmin_simp]
def flags_w2 {α : Type} (fs : RFlags) (w1 w2 : α) :
    Bool × Bool × Bool × Bool × Bool × α × α :=
  (fs.1, fs.2.1, fs.2.2.1, fs.2.2.2.1, fs.2.2.2.2, w1, w2)

/-- `swap_`. -/
@[jasmin_simp] def swap_ {α : Type} (x y : α) : α × α := (y, x)

namespace JWord

variable {n : ℕ}

/-- EasyCrypt's `` w `>>>` i `` and `` w `<<<` i `` at an integer `i`: a negative shift goes the
other way. -/
def shrI (w : BitVec n) (i : ℤ) : BitVec n := if 0 ≤ i then w >>> i.toNat else w <<< (-i).toNat
def shlI (w : BitVec n) (i : ℤ) : BitVec n := if 0 ≤ i then w <<< i.toNat else w >>> (-i).toNat

namespace ALU

@[jasmin_simp] def SF_of (w : BitVec n) : Bool := w.msb

@[jasmin_simp] def ZF_of (w : BitVec n) : Bool := decide (w = 0)

@[jasmin_simp] def rflags_of_bwop (w : BitVec n) : RFlags :=
  (false, false, SF_of w, undefined_flag, ZF_of w)

@[jasmin_simp] def rflags_of_aluop (w : BitVec n) (vu vs : ℤ) : RFlags :=
  (decide (w.toInt ≠ vs), decide ((w.toNat : ℤ) ≠ vu), SF_of w, undefined_flag, ZF_of w)

@[jasmin_simp] def rflags_of_andn (w : BitVec n) : RFlags :=
  (false, false, SF_of w, undefined_flag, ZF_of w)

@[jasmin_simp] def rflags_of_popcnt (w : BitVec n) : RFlags :=
  (false, false, false, false, ZF_of w)

@[jasmin_simp]
def rflags_of_aluop_nocf_w (w : BitVec n) (vs : ℤ) : Bool × Bool × Bool × Bool × BitVec n :=
  (decide (w.toInt ≠ vs), SF_of w, undefined_flag, ZF_of w, w)

@[jasmin_simp] def rflags_of_aluop_w (w : BitVec n) (vu vs : ℤ) :
    Bool × Bool × Bool × Bool × Bool × BitVec n :=
  flags_w (rflags_of_aluop w vu vs) w

@[jasmin_simp]
def rflags_of_bwop_w (w : BitVec n) : Bool × Bool × Bool × Bool × Bool × BitVec n :=
  flags_w (rflags_of_bwop w) w

/-- `set0_XX_`: the zero word, with the flags of `XOR x x`. -/
@[jasmin_simp] def set0 : Bool × Bool × Bool × Bool × Bool × BitVec n :=
  (false, false, false, false, false, 0)

@[jasmin_simp] def ADD (v1 v2 : BitVec n) :=
  rflags_of_aluop_w (v1 + v2) (v1.toNat + v2.toNat) (v1.toInt + v2.toInt)

@[jasmin_simp] def SUB (v1 v2 : BitVec n) :=
  rflags_of_aluop_w (v1 - v2) (v1.toNat - v2.toNat) (v1.toInt - v2.toInt)

@[jasmin_simp] def CMOVcc (b : Bool) (w2 w3 : BitVec n) : BitVec n := if b then w2 else w3

@[jasmin_simp] def MUL (v1 v2 : BitVec n) :=
  let hilo := mulu v1 v2
  flags_w2 (rflags_of_mul (decide ((2 : ℤ) ^ n - 1 < wdwordu hilo.1 hilo.2))) hilo.1 hilo.2

@[jasmin_simp] def IMUL_overflow (hi lo : BitVec n) : Bool :=
  let ov := wdwords hi lo
  decide (ov < -(2 : ℤ) ^ (n - 1)) || decide ((2 : ℤ) ^ (n - 1) - 1 < ov)

@[jasmin_simp] def IMUL (v1 v2 : BitVec n) :=
  let lo := v1 * v2
  let hi := wmulhs v1 v2
  flags_w2 (rflags_of_mul (IMUL_overflow hi lo)) hi lo

@[jasmin_simp] def IMULt (v1 v2 : BitVec n) :=
  let lo := v1 * v2
  let hi := wmulhs v1 v2
  flags_w (rflags_of_mul (IMUL_overflow hi lo)) lo

@[jasmin_simp] abbrev IMULr (v1 v2 : BitVec n) := IMULt v1 v2
@[jasmin_simp] abbrev IMULri (v1 v2 : BitVec n) := IMULt v1 v2

@[jasmin_simp] def CQO (w : BitVec n) : BitVec n := BitVec.ofInt n (if SF_of w then -1 else 0)

@[jasmin_simp] def ADC (v1 v2 : BitVec n) (c : Bool) :=
  let c := b2i c
  rflags_of_aluop_w (BitVec.ofInt n (v1.toNat + v2.toNat + c))
    (v1.toNat + v2.toNat + c) (v1.toInt + v2.toInt + c)

/-- `ADCX`, `ADOX`: the sum with the carry (the overflow) flag in and out, no other flag. -/
@[jasmin_simp] abbrev ADCX (v1 v2 : BitVec n) (c : Bool) : Bool × BitVec n := addc v1 v2 c
@[jasmin_simp] abbrev ADOX (v1 v2 : BitVec n) (c : Bool) : Bool × BitVec n := addc v1 v2 c

/-- `MULX`: the unsigned product, high word and low word, no flag. -/
@[jasmin_simp] abbrev MULX (v1 v2 : BitVec n) : BitVec n × BitVec n := mulu v1 v2
@[jasmin_simp]
def MULX_lo_hi (v1 v2 : BitVec n) : BitVec n × BitVec n := ((mulu v1 v2).2, (mulu v1 v2).1)
@[jasmin_simp] def MULX_hi (v1 v2 : BitVec n) : BitVec n := (mulu v1 v2).1

@[jasmin_simp] def SBB (v1 v2 : BitVec n) (c : Bool) :=
  let c := b2i c
  rflags_of_aluop_w (BitVec.ofInt n (v1.toNat - v2.toNat - c))
    (v1.toNat - (v2.toNat + c)) (v1.toInt - (v2.toInt + c))

@[jasmin_simp] def NEG (w : BitVec n) : Bool × Bool × Bool × Bool × Bool × BitVec n :=
  let v := -w
  (decide (v.toInt ≠ -w.toInt), decide (w ≠ 0), SF_of v, undefined_flag, ZF_of v, v)

@[jasmin_simp] def INC (w : BitVec n) := rflags_of_aluop_nocf_w (w + 1) (w.toInt + 1)

@[jasmin_simp] def DEC (w : BitVec n) := rflags_of_aluop_nocf_w (w - 1) (w.toInt - 1)

@[jasmin_simp] def LEA (addr : BitVec n) : BitVec n := addr

@[jasmin_simp] def TEST (x y : BitVec n) : RFlags := rflags_of_bwop (x &&& y)

@[jasmin_simp] def CMP (x y : BitVec n) : RFlags :=
  rflags_of_aluop (x - y) (x.toNat - y.toNat) (x.toInt - y.toInt)

@[jasmin_simp] def AND (v1 v2 : BitVec n) := rflags_of_bwop_w (v1 &&& v2)

@[jasmin_simp] def ANDN (v1 v2 : BitVec n) :=
  let w := ~~~v1 &&& v2
  flags_w (rflags_of_andn w) w

@[jasmin_simp] def OR (v1 v2 : BitVec n) := rflags_of_bwop_w (v1 ||| v2)

@[jasmin_simp] def XOR (v1 v2 : BitVec n) := rflags_of_bwop_w (v1 ^^^ v2)

@[jasmin_simp] def NOT (v : BitVec n) : BitVec n := ~~~v

/-- `TZCNT`: the number of trailing zeros (`n` for the zero word). -/
@[jasmin_simp] def TZCNT (w : BitVec n) : Bool × Bool × Bool × Bool × Bool × BitVec n :=
  let v := w.ctz
  (undefined_flag, ZF_of w, undefined_flag, undefined_flag, ZF_of v, v)

@[jasmin_simp] def POPCNT (w : BitVec n) :=
  let v := w.cpop
  flags_w (rflags_of_popcnt v) v

end ALU

namespace SHIFT

open ALU

/-- The shift count an instruction of this size uses. -/
def shift_mask (n : ℕ) (i : BitVec 8) : ℤ := (i.toNat : ℤ) % (if n ≤ 32 then 32 else n)

/-- The flags of a shift by `i`, then its result (`PF` is unspecified at size 8). -/
@[jasmin_simp] def rflags_OF (i : ℤ) (r : BitVec n) (rc OF : Bool) :
    Bool × Bool × Bool × Bool × Bool × BitVec n :=
  (if i = 1 then OF else undefined_flag, rc, SF_of r,
    if n = 8 then undefined_flag else lsb r, ZF_of r, r)

@[jasmin_simp] def ROR (v : BitVec n) (i : BitVec 8) : Bool × Bool × BitVec n :=
  let i := shift_mask n i
  if i = 0 then (undefined_flag, undefined_flag, v)
  else
    let r := v.rotateRight i.toNat
    let CF := SF_of r
    (if i = 1 then CF != SF_of v else undefined_flag, CF, r)

@[jasmin_simp] def ROL (v : BitVec n) (i : BitVec 8) : Bool × Bool × BitVec n :=
  let i := shift_mask n i
  if i = 0 then (undefined_flag, undefined_flag, v)
  else
    let r := v.rotateLeft i.toNat
    let CF := lsb r
    (if i = 1 then SF_of r != CF else undefined_flag, CF, r)

@[jasmin_simp] def SHL (v : BitVec n) (i : BitVec 8) :=
  let i := shift_mask n i
  if i = 0 then flags_w rflags_undefined v
  else
    let rc := SF_of (shlI v (i - 1))
    let r := shlI v i
    rflags_OF i r rc (SF_of r ^^ rc)

@[jasmin_simp] abbrev SAL (v : BitVec n) (i : BitVec 8) := SHL v i

@[jasmin_simp] def SHLD (v1 v2 : BitVec n) (i : BitVec 8) :=
  let i := shift_mask n i
  if i = 0 then flags_w rflags_undefined v1
  else
    let rc := SF_of (shlI v1 (i - 1))
    let r := shlI v1 i ^^^ shrI v2 (n - i)
    rflags_OF i r rc (SF_of r ^^ rc)

@[jasmin_simp] def SHR (v : BitVec n) (i : BitVec 8) :=
  let i := shift_mask n i
  if i = 0 then flags_w rflags_undefined v
  else
    let rc := lsb (shrI v (i - 1))
    let r := shrI v i
    rflags_OF i r rc (SF_of r)

@[jasmin_simp] def SHRD (v1 v2 : BitVec n) (i : BitVec 8) :=
  let i := shift_mask n i
  if i = 0 then flags_w rflags_undefined v1
  else
    let rc := lsb (shrI v1 (i - 1))
    let r := shrI v1 i ^^^ shlI v2 (n - i)
    rflags_OF i r rc (SF_of r ^^ SF_of v1)

@[jasmin_simp] def SAR (v : BitVec n) (i : BitVec 8) :=
  let i := shift_mask n i
  if i = 0 then flags_w rflags_undefined v
  else
    let rc := lsb (v.sshiftRight (i - 1).toNat)
    let r := v.sshiftRight i.toNat
    rflags_OF i r rc false

@[jasmin_simp]
def RORX (v : BitVec n) (i : BitVec 8) : BitVec n := v.rotateRight (shift_mask n i).toNat

@[jasmin_simp] def SARX (v i : BitVec n) : BitVec n := v.sshiftRight (i.toNat % n)

@[jasmin_simp] def SHRX (v i : BitVec n) : BitVec n := v >>> (i.toNat % n)

@[jasmin_simp] def SHLX (v i : BitVec n) : BitVec n := v <<< (i.toNat % n)

end SHIFT

/-- `BSWAP`: the bytes of a word of `k` bytes in the opposite order. -/
def bswap (k : ℕ) (w : BitVec (8 * k)) : BitVec (8 * k) :=
  BitVec.ofNat (8 * k) ((List.range k).foldl (fun acc j => acc * 256 + w.toNat / 256 ^ j % 256) 0)

end JWord

open Lean Elab Command in
/-- `jasmin_alu 64`: the instructions at that size under EasyCrypt's names, `ADD_64`, `SHR_64`,
…, `set0_64`, `adc_64`, `sbb_64`, `mulu_64`. -/
elab "jasmin_alu " n:num : command => do
  let sz := toString n.getNat
  let inst (ns : Name) (ops : List String) (lower : Bool := false) : CommandElabM Unit :=
    for op in ops do
      let id := mkIdent (Name.mkSimple ((if lower then op.toLower else op) ++ "_" ++ sz))
      let src := mkIdent (ns ++ Name.mkSimple op)
      elabCommand (← `(@[jasmin_simp] abbrev $id := @$src $n))
  inst `GaudisCrypt.Jasmin.JWord.ALU
    ["ADD", "SUB", "CMOVcc", "MUL", "IMUL", "IMULt", "IMULr", "IMULri", "CQO", "ADC", "ADCX",
      "ADOX", "MULX", "MULX_lo_hi", "MULX_hi", "SBB", "NEG", "INC", "DEC", "LEA", "TEST", "CMP",
      "AND", "ANDN", "OR", "XOR", "NOT", "TZCNT", "POPCNT"]
  inst `GaudisCrypt.Jasmin.JWord.SHIFT
    ["ROR", "ROL", "SHL", "SAL", "SHLD", "SHR", "SHRD", "SAR", "RORX", "SARX", "SHRX", "SHLX"]
  inst `GaudisCrypt.Jasmin.JWord.ALU ["set0"] (lower := true)
  let other (name : String) (src : Name) : CommandElabM Unit := do
    elabCommand (← `(@[jasmin_simp] abbrev $(mkIdent (Name.mkSimple (name ++ "_" ++ sz))) :=
      @$(mkIdent src) $n))
  other "adc" ``GaudisCrypt.Jasmin.JWord.addc
  other "sbb" ``GaudisCrypt.Jasmin.JWord.subc
  other "mulu" ``GaudisCrypt.Jasmin.JWord.mulu

end GaudisCrypt.Jasmin
