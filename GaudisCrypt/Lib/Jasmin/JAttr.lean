import Mathlib.Tactic.Attr.Register

/-!
# The simp set `jasmin_simp`

The definitions of Jasmin's library that a proof about an extracted program unfolds: the names
of an instruction at a size (`ADD_64` is `JWord.ALU.ADD` at 64), the instructions that are another
function under an x86 name (`ADCX` is `addc`), the flags of an instruction, and the conversions
between words and integers.  What is left is in terms of `BitVec` and of `JWord.addc`,
`JWord.subc`, `JWord.mulu`, whose specifications `jasmin_arith` uses.
-/

/-- The definitions of Jasmin's library unfolded by `jasmin_arith` and `simp [jasmin_simp]`. -/
register_simp_attr jasmin_simp
