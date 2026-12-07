import GaudisCrypt.Lib.Jasmin.JWord

/-!
# Speculative load hardening (EasyCrypt `eclib/Jslh.ec`)

Jasmin's protection against Spectre keeps a *misspeculation flag* in a register and masks with it
what is loaded speculatively.  Sequentially the operators do nothing: `protect_64 x msf` is `x`.
The extracted code opens `SLH64`, the instance whose flag is a 64-bit word.
-/

namespace GaudisCrypt.Jasmin

namespace SLH64

/-- The misspeculation flag. -/
abbrev msf_t := W64.t

@[jasmin_simp] def init_msf : msf_t := W64.of_int 0

@[jasmin_simp] def mov_msf (msf : msf_t) : msf_t := msf

@[jasmin_simp] def protect_8 (x : W8.t) (_msf : msf_t) : W8.t := x
@[jasmin_simp] def protect_16 (x : W16.t) (_msf : msf_t) : W16.t := x
@[jasmin_simp] def protect_32 (x : W32.t) (_msf : msf_t) : W32.t := x
@[jasmin_simp] def protect_64 (x : W64.t) (_msf : msf_t) : W64.t := x
@[jasmin_simp] def protect_128 (x : W128.t) (_msf : msf_t) : W128.t := x
@[jasmin_simp] def protect_256 (x : W256.t) (_msf : msf_t) : W256.t := x
@[jasmin_simp] def protect_ptr {α : Type} (x : α) (_msf : msf_t) : α := x

@[jasmin_simp] def update_msf (b : Bool) (msf : msf_t) : msf_t := if b then msf else W64.of_int (-1)

end SLH64

end GaudisCrypt.Jasmin
