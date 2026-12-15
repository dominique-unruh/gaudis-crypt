import GaudisCrypt.Examples.SHA3.Common

/-!
# The sponge for a state of 1600 bits (EasyCrypt `proof/impl/Sponge1600.ec`)

EasyCrypt's file fixes the width of the sponge of the security proof to 1600 bits: the rate is a
parameter, a multiple of 64 below 1600, and the capacity is what is left.

Translation:
* `op rate : int` with the axioms `rate_bnds`, `rate_w64`, and `clone export Common as
  Common1600 with op r = rate, op c = 1600 - r`: EasyCrypt instantiates the parameters of
  `Common` at the rate.  Here the security proof stays over its own parameters (`Common.Params`,
  which `SLCommon.Params` extends), and this theory is what the clone fixes about them, the
  class `Params`: `r` is a multiple of 64 below 1600, and `c = 1600 - r`.  `rate` is `r`.  So
  the lemmas of this directory are about the very `Sponge` of the security theorem
  (`Examples/SHA3/Sponge.lean`), with no second copy of the module and no second instance of
  the parameters.
* `clone include Indifferentiability …` and `module Sponge`: EasyCrypt's file declares the
  sponge again over the clone; here it is `Sponge.Sponge`, as said.
-/

namespace GaudisCrypt.SHA3.Impl.Jasmin.Sponge1600

/-- What EasyCrypt's `Sponge1600` fixes about the parameters of `Common`: its axioms
`rate_bnds` and `rate_w64` on `op rate` (here `r`), and `c = 1600 - r`. -/
class Params [Common.Params] : Prop where
  rate_bnds : 0 < Common.r ∧ Common.r < 1600
  rate_w64 : 64 ∣ Common.r
  c_eq : Common.c = 1600 - Common.r

/-- The class has instances, for example the rate 1088 and the capacity 512 of SHA3-256. -/
example : ∃ p : Common.Params, @Params p :=
  ⟨⟨1088, 512, by norm_num, by norm_num⟩, @Params.mk (_) (by decide) (by decide) (by decide)⟩

variable [Common.Params] [Params]

/-- `op rate`: the rate, in bits. -/
def rate : ℤ := Common.r

theorem rate_bnds : 0 < rate ∧ rate < 1600 := Params.rate_bnds
theorem rate_w64 : 64 ∣ rate := Params.rate_w64

omit [Params] in
/-- `lemma rate_ge2`. -/
theorem rate_ge2 : 2 ≤ rate := Common.ge2_r

end GaudisCrypt.SHA3.Impl.Jasmin.Sponge1600
