import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.ModuleApplicationSyntax
import GaudisCrypt.Syntax.ModuleSubtype
import GaudisCrypt.Logic.Granular
import GaudisCrypt.Syntax.Theory

/-!
# Indifferentiability with failing oracles (EasyCrypt `proof/OptionIndifferentiability.eca`) —
EC-fidelity port

`Indifferentiability.eca` with procedures that may fail: the primitive and the functionality
return `option`s, and every name gets an `O` prefix.  The translation is that of
`Indifferentiability.lean`: a cloneable theory (`Syntax/Theory.lean`) whose types are section
variables and whose `theory_params` has no field, so a clone is
`clone OptionIndifferentiability as OIndif with type p <- …`; EC's subtyping of module types is
`module_subtype`; EC's call
restrictions (`{ P.f }`) are not part of a module type (exception E2 of the port), they are the
`ext` of `declare module`'s representability.
-/

namespace GaudisCrypt.SHA3.OptionIndifferentiability

open GaudisCrypt

variable {p f_in f_out : Type}

/-- EC's `type p.`, `type f_in, f_out.`: the theory's types (a clone fixes them). -/
theory_params

/-! A primitive: the building block we assume ideal. -/

moduletype OPRIMITIVE {
  proc init () -> Unit;
  proc f (x : p) -> (Option p);
  proc fi (x : p) -> (Option p);
}

moduletype ODPRIMITIVE {
  proc f (x : p) -> (Option p);
  proc fi (x : p) -> (Option p);
}

/-! A functionality: the target construction. -/

moduletype OFUNCTIONALITY {
  proc init () -> Unit;
  proc f (x : f_in) -> (Option f_out);
}

moduletype ODFUNCTIONALITY {
  proc f (x : f_in) -> (Option f_out);
}

/-- An `OPRIMITIVE` is an `ODPRIMITIVE` (its `f`, `fi`). -/
module_subtype OPRIMITIVE <: ODPRIMITIVE

/-- An `OFUNCTIONALITY` is an `ODFUNCTIONALITY` (its `f`). -/
module_subtype OFUNCTIONALITY <: ODFUNCTIONALITY

/-- EC's `module type OCONSTRUCTION (P : ODPRIMITIVE) = { proc init() : unit {}
proc f(x : f_in): f_out option { P.f } }`. -/
abbrev OCONSTRUCTION := ODPRIMITIVE →ₘ OFUNCTIONALITY

/-- EC's `module type OSIMULATOR (F : ODFUNCTIONALITY) = { proc init() : unit { }
proc f(x : p) : p option { F.f } proc fi(x : p) : p option { F.f } }`. -/
abbrev OSIMULATOR := ODFUNCTIONALITY →ₘ OPRIMITIVE

moduletype ODistResult {
  proc distinguish () → Bool;
}

/-- EC's `module type ODISTINGUISHER (F : ODFUNCTIONALITY, P : ODPRIMITIVE) =
{ proc distinguish(): bool }`. -/
abbrev ODISTINGUISHER := ODFUNCTIONALITY ×ₘ ODPRIMITIVE →ₘ ODistResult

module OIndif using (F : OFUNCTIONALITY, P : OPRIMITIVE, D : ODISTINGUISHER) {
  proc main () : Bool {
    var b : Bool;
    _ <- call P.init ();
    _ <- call F.init ();
    b <- call D(F, P).distinguish ();
    return $b
  };
}

/-- `module OGReal(C : OCONSTRUCTION, P : OPRIMITIVE) = OIndif(C(P), P)`,
as its procedure `main`. -/
noncomputable abbrev OGReal (C : OCONSTRUCTION) (P : OPRIMITIVE) (D : ODISTINGUISHER) :
    procmod () → Bool :=
  OIndif(«C»(P), P, D).main

/-- `module OGIdeal(F : OFUNCTIONALITY, S : OSIMULATOR) = OIndif(F, S(F))`,
as its procedure `main`. -/
noncomputable abbrev OGIdeal (F : OFUNCTIONALITY) (S : OSIMULATOR) (D : ODISTINGUISHER) :
    procmod () → Bool :=
  OIndif(F, S(F), D).main

end GaudisCrypt.SHA3.OptionIndifferentiability
