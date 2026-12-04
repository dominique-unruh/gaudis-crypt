import GaudisCrypt.Examples.SHA3.Indifferentiability
import GaudisCrypt.Logic.Representation
import GaudisCrypt.Logic.ConcreteFootprint

/-!
# The views of EC's subtyping in `Indifferentiability`

EC passes a `FUNCTIONALITY` where a `DFUNCTIONALITY` is expected, and a `PRIMITIVE` where a
`DPRIMITIVE` is (the distinguisher's view: the same module without `init`).  Here the views are
functions.  Not EasyCrypt's: it is what the port adds to the theory `Indifferentiability`
(`Indifferentiability.lean`, EC's declarations only) for EC's subtyping.

(What EC's module type `SIMULATOR` says about the oracles of each procedure needs no definition of
its own: `f`, `fi` may call all of the oracle, and `init { }` is the promise
`Module.CallsNoOracle PRIMITIVE.init S`, `Logic/CallsNoOracle.lean`.)
-/

namespace GaudisCrypt.SHA3.Indifferentiability

open GaudisCrypt

variable {p f_in f_out : Type}

/-- The distinguisher's view of a functionality (EC's subtyping `FUNCTIONALITY <:
DFUNCTIONALITY`), as a function. -/
noncomputable def FUNCTIONALITY.view (F : FUNCTIONALITY) : DFUNCTIONALITY :=
  DFUNCTIONALITY.mk { f := FUNCTIONALITY.f F }

/-- The distinguisher's view of a primitive (EC's subtyping `PRIMITIVE <: DPRIMITIVE`), as a
function. -/
noncomputable def PRIMITIVE.view (P : PRIMITIVE) : DPRIMITIVE :=
  DPRIMITIVE.mk { f := PRIMITIVE.f P, fi := PRIMITIVE.fi P }

/-- The view's `f` is the primitive's.  Not an EC lemma (EC's subtyping). -/
theorem PRIMITIVE.view_f (P : PRIMITIVE) : DPRIMITIVE.f (PRIMITIVE.view P) = PRIMITIVE.f P := by
  simp [PRIMITIVE.view]

end GaudisCrypt.SHA3.Indifferentiability
