import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.ModuleApplicationSyntax
import GaudisCrypt.Syntax.ModuleSubtype
import GaudisCrypt.Logic.Granular
import GaudisCrypt.Syntax.Theory

/-!
# Indifferentiability (EasyCrypt `proof/Indifferentiability.eca`) — EC-fidelity port

A construction `C` of a functionality from a primitive is indifferentiable from an ideal
functionality `F` when some simulator `S` makes `Indif(C(P), P, D)` and `Indif(F, S(F), D)`
indistinguishable to every distinguisher `D`.

A cloneable theory (`Syntax/Theory.lean`): its types are section variables, its `theory_params`
has no field: a clone is `clone Indifferentiability as Indiff0 with type p <- …`, and inside the
theory nothing is written.  EC's subtyping of module types (`FUNCTIONALITY <: DFUNCTIONALITY`) is
`module_subtype`.  EC's call restrictions (`{ P.f }`) are not part of a module type (exception
E2 of the port): they are the `ext` of `declare module`'s representability.
-/

namespace GaudisCrypt.SHA3.Indifferentiability

open GaudisCrypt

variable {p f_in f_out : Type}

/-- EC's `type p.`, `type f_in, f_out.`: the theory's types (a clone fixes them). -/
theory_params

/-! A primitive: the building block we assume ideal. -/

moduletype PRIMITIVE {
  proc init () -> Unit;
  proc f (x : p) -> p;
  proc fi (x : p) -> p;
}

moduletype DPRIMITIVE {
  proc f (x : p) -> p;
  proc fi (x : p) -> p;
}

/-! A functionality: the target construction. -/

moduletype FUNCTIONALITY {
  proc init () -> Unit;
  proc f (x : f_in) -> f_out;
}

moduletype DFUNCTIONALITY {
  proc f (x : f_in) -> f_out;
}

/-- A `PRIMITIVE` is a `DPRIMITIVE` (its `f`, `fi`). -/
module_subtype PRIMITIVE <: DPRIMITIVE

/-- A `FUNCTIONALITY` is a `DFUNCTIONALITY` (its `f`). -/
module_subtype FUNCTIONALITY <: DFUNCTIONALITY

/-- EC's `module type CONSTRUCTION (P : DPRIMITIVE) = { proc init() : unit {}
proc f(x : f_in): f_out { P.f } }`. -/
abbrev CONSTRUCTION := DPRIMITIVE →ₘ FUNCTIONALITY

/-- EC's `module type SIMULATOR (F : DFUNCTIONALITY) = { proc init() : unit { }
proc f(x : p) : p { F.f } proc fi(x : p) : p { F.f } }`. -/
abbrev SIMULATOR := DFUNCTIONALITY →ₘ PRIMITIVE

moduletype DistResult {
  proc distinguish () → Bool;
}

/-- EC's `module type DISTINGUISHER (F : DFUNCTIONALITY, P : DPRIMITIVE) =
{ proc distinguish(): bool }`. -/
abbrev DISTINGUISHER := DFUNCTIONALITY ×ₘ DPRIMITIVE →ₘ DistResult

module Indif using (F : FUNCTIONALITY, P : PRIMITIVE, D : DISTINGUISHER) {
  proc main () : Bool {
    var b : Bool;
    _ <- call P.init ();
    _ <- call F.init ();
    b <- call D(F, P).distinguish ();
    return $b
  };
}

/-- `module GReal(C : CONSTRUCTION, P : PRIMITIVE) = Indif(C(P), P)`,
as its procedure `main`. -/
noncomputable abbrev GReal (C : CONSTRUCTION) (P : PRIMITIVE) (D : DISTINGUISHER) :
    procmod () → Bool :=
  Indif(«C»(P), P, D).main

/-- `module GIdeal(F : FUNCTIONALITY, S : SIMULATOR) = Indif(F, S(F))`,
as its procedure `main`. -/
noncomputable abbrev GIdeal (F : FUNCTIONALITY) (S : SIMULATOR) (D : DISTINGUISHER) :
    procmod () → Bool :=
  Indif(F, S(F), D).main

end GaudisCrypt.SHA3.Indifferentiability
