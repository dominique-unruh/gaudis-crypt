import GaudisCrypt.Examples.SHA3.Common

/-!
# The sponge for a state of 1600 bits (EasyCrypt `proof/impl/Sponge1600.ec`), first slice

EasyCrypt's file fixes the width of the sponge of the security proof to 1600 bits: the rate is a
parameter, a multiple of 64 below 1600, and the capacity is what is left.

Translation:
* `op rate : int` with the axioms `rate_bnds` and `rate_w64` is the parameter class `Params`,
  as `r` and `c` in `Common.lean`.
* `clone export Common as Common1600 with op r = rate, op c = 1600 - r` is the instance of
  `Common.Params` at these values.

Not ported yet: the rest of the file, the clone of `Indifferentiability` and the module `Sponge`
over this instance.
-/

namespace GaudisCrypt.SHA3.Impl.Sponge1600

/-- EasyCrypt's abstract constant `op rate : int` with its axioms `rate_bnds` and `rate_w64`. -/
class Params where
  rate : ℤ
  rate_bnds : 0 < rate ∧ rate < 1600
  rate_w64 : 64 ∣ rate

variable [Params]

/-- `op rate`: the rate, in bits. -/
def rate : ℤ := Params.rate

theorem rate_bnds : 0 < rate ∧ rate < 1600 := Params.rate_bnds
theorem rate_w64 : 64 ∣ rate := Params.rate_w64

/-- `lemma rate_ge2`. -/
theorem rate_ge2 : 2 ≤ rate := by
  have := rate_bnds
  have := rate_w64
  omega

/-- `clone export Common as Common1600 with op r = rate, op c = 1600 - r`. -/
instance : Common.Params where
  r := rate
  c := 1600 - rate
  ge2_r := rate_ge2
  gt0_c := by have := rate_bnds; omega

end GaudisCrypt.SHA3.Impl.Sponge1600
