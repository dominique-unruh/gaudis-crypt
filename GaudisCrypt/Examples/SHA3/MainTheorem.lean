import GaudisCrypt.Examples.SHA3.Realization
import GaudisCrypt.Examples.SHA3.SHA3_OIndiff

/-!
# The indifferentiability of the SHA-3 sponge, with no hypothesis on a parser

EasyCrypt's lemmas `SHA3Indiff` (`SHA3Indiff.lean`) and `SHA3OIndiff` (`SHA3_OIndiff.lean`) are
stated there for an abstract parser of the queries of the block sponge: they take instances of
the classes `BlockSponge.Params` and `Gconcl_list.Params`, EasyCrypt's axioms on `op parse`.
Here the same two statements stand for the parser of `Realization.lean`, which satisfies those
axioms.  Their proofs apply the lemmas.  No EasyCrypt file corresponds to this one.

What the theorems still take as parameters is `SLCommon.Params`: the rate `r` with `2 ≤ r`, the
capacity `c` with `0 < c`, and `max_size` with `0 ≤ max_size` (`limit` in the statements), the
bound on the number of calls to the permutation that the distinguisher's queries amount to: a
query to the permutation counts one, a query to the sponge the blocks it absorbs and squeezes
(`SHA3Indiff.DRestr`).

The parser occurs in the statements through the simulator (`SHA3Indiff.Simulator`, and
`SHA3_OIndiff.OSimulator` over it), which parses a path of the sponge into a padded message and
a number of blocks.

The distinguisher is declared as in the two files: with EasyCrypt's restriction, the variables of
the modules that the proof goes through, and a region `R` for its `glob` (exception E14).

The theorems of `SHA3Security.lean` and `SHA3OSecurity.lean` take the same two classes; where
`Realization.lean` is imported they can be used at its instances in the same way.
-/

namespace GaudisCrypt.SHA3.MainTheorem

section Indiff

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3.Common GaudisCrypt.SHA3.Sponge
open GaudisCrypt.SHA3.Sponge.BIRO GaudisCrypt.SHA3.SHA3Indiff

variable [SLCommon.Params]

declare module Dist <: DISTINGUISHER {-Perm, -Gconcl_list.SimLast, -IRO, -Cntr,
  -BlockSponge.BIRO.IRO, -Simulator, -BlockSponge.C, -Gconcl.S, -SLCommon.F.RO, -SLCommon.F.FRO,
  -SLCommon.Redo, -SLCommon.C, -Gconcl_list.BIRO2.IRO, -Gconcl_list.F2.RO, -Gconcl_list.F2.FRO,
  -Gconcl_list.Simulator,
  -Sponge.HybridIRO.HybridIROLazy.mp, -Sponge.HybridIRO.HybridIROEager.mp,
  -Sponge.HybridIRO.ERO.RO.m, -Sponge.HybridIRO.ERO.FRO.m,
  -Gconcl_list.Simplify_Simulator.IRO2.RO.m,
  -Gconcl_list.Simplify_Simulator.IRO2.FRO.m,
  -GaudisCrypt.SHA3.Handle.G1, -GaudisCrypt.SHA3.Gext.G2, -GaudisCrypt.SHA3.ConcreteF.PF,
  -GaudisCrypt.SHA3.Handle.FRO.m, -GaudisCrypt.SHA3.Handle.ROhandle.RO,
  -Gext.ReSample.count, -Gcol.Gcol.sample_c, -ConcreteF.Switching.DBounder,
  -ConcreteF.Switching.ARP, -ConcreteF.Switching.PRPi.PRPi} with glob R

set_option synthInstance.maxHeartbeats 400000 in
-- the restriction checks by instance search, as in `SHA3Indiff.lean`
set_option synthInstance.maxSize 1024 in
/-- EasyCrypt's `lemma SHA3Indiff`, for the parser `Realization.parse`: the sponge over an ideal
permutation is indifferentiable from the infinite random oracle `IRO`, with the simulator
`Simulator`, for a distinguisher whose queries amount to at most `limit` calls to the
permutation (`DRestr`).

`|Pr[RealIndif(Sponge, Perm, DRestr(Dist)).main() @ &m : res] -
Pr[IdealIndif(IRO, Simulator, DRestr(Dist)).main() @ &m : res]| <=
(limit ^ 2 - limit)%r / (2 ^ (r + c + 1))%r + (4 * limit ^ 2)%r / (2 ^ c)%r`. -/
theorem SHA3Indiff (m : VariableAssignment) :
    (∀ (F <: DFUNCTIONALITY {-R}), ∀ (P <: DPRIMITIVE {-R}),
      islossless P.f → islossless P.fi → islossless F.f → islossless Dist(F, P).distinguish) →
    |Pr[ RealIndif(Sponge, Perm, DRestr(Dist)).main () @ &m : §res ] -
      Pr[ IdealIndif(IRO, Simulator, DRestr(Dist)).main () @ &m : §res ]| ≤
    ((limit ^ 2 - limit : ℤ) : ℝ) / ((2 ^ (r + c + 1).toNat : ℤ) : ℝ) +
      ((4 * limit ^ 2 : ℤ) : ℝ) / ((2 ^ c.toNat : ℤ) : ℝ) :=
  GaudisCrypt.SHA3.SHA3Indiff.SHA3Indiff Dist m

end Indiff

section OIndiff

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3.Common GaudisCrypt.SHA3.Sponge
open GaudisCrypt.SHA3.Sponge.BIRO
open GaudisCrypt.SHA3.SHA3Indiff (Simulator Cntr FC PC DRestr limit)
open GaudisCrypt.SHA3.SHA3_OIndiff GaudisCrypt.SHA3.SHA3_OIndiff.OIndif

variable [SLCommon.Params]

declare module Dist <: ODISTINGUISHER {-Counter, -Perm, -IRO, -BlockSponge.BIRO.IRO, -Cntr,
  -Simulator, -Gconcl_list.SimLast, -BlockSponge.C, -Gconcl.S, -SLCommon.F.RO, -SLCommon.F.FRO,
  -SLCommon.Redo, -SLCommon.C, -Gconcl_list.BIRO2.IRO, -Gconcl_list.F2.RO, -Gconcl_list.F2.FRO,
  -Gconcl_list.Simulator, -OSimulator,
  -Sponge.HybridIRO.HybridIROLazy.mp, -Sponge.HybridIRO.HybridIROEager.mp,
  -Sponge.HybridIRO.ERO.RO.m, -Sponge.HybridIRO.ERO.FRO.m,
  -Gconcl_list.Simplify_Simulator.IRO2.RO.m,
  -Gconcl_list.Simplify_Simulator.IRO2.FRO.m,
  -GaudisCrypt.SHA3.Handle.G1, -GaudisCrypt.SHA3.Gext.G2, -GaudisCrypt.SHA3.ConcreteF.PF,
  -GaudisCrypt.SHA3.Handle.FRO.m, -GaudisCrypt.SHA3.Handle.ROhandle.RO,
  -Gext.ReSample.count, -Gcol.Gcol.sample_c, -ConcreteF.Switching.DBounder,
  -ConcreteF.Switching.ARP, -ConcreteF.Switching.PRPi.PRPi} with glob R

include R

set_option synthInstance.maxHeartbeats 400000 in
-- the restriction checks by instance search, as in `SHA3_OIndiff.lean`
set_option synthInstance.maxSize 1024 in
/-- EasyCrypt's `lemma SHA3OIndiff`, for the parser `Realization.parse`: the same bound for the
games whose oracles may fail (their answers are options).

`|Pr[OGReal(CSome(Sponge), PSome(Perm), ODRestr(Dist)).main() @ &m : res] -
Pr[OGIdeal(FSome(IRO), OSimulator, ODRestr(Dist)).main() @ &m : res]| <=
(limit ^ 2 - limit)%r / (2 ^ (r + c + 1))%r + (4 * limit ^ 2)%r / (2 ^ c)%r`. -/
theorem SHA3OIndiff (m : VariableAssignment) :
    (∀ (F <: ODFUNCTIONALITY), ∀ (P <: ODPRIMITIVE),
      islossless P.f → islossless P.fi → islossless F.f → islossless Dist(F, P).distinguish) →
    |Pr[ OGReal(CSome(Sponge), PSome(Perm), ODRestr(Dist)).main () @ &m : §res ] -
      Pr[ OGIdeal(FSome(IRO), OSimulator, ODRestr(Dist)).main () @ &m : §res ]| ≤
    ((limit ^ 2 - limit : ℤ) : ℝ) / ((2 ^ (r + c + 1).toNat : ℤ) : ℝ) +
      ((4 * limit ^ 2 : ℤ) : ℝ) / ((2 ^ c.toNat : ℤ) : ℝ) :=
  GaudisCrypt.SHA3.SHA3_OIndiff.SHA3OIndiff (R := R) Dist m

end OIndiff

end GaudisCrypt.SHA3.MainTheorem
