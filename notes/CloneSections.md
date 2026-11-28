# Cloneable theories as sections (branch `clone-sections`)

Started 2026-11-28 from Dominique's plan.  An experiment next to the existing `clone` (which is
unchanged): a theory marked with `theory_params` is cloned by the new path, every other
namespace by the old one.  Code: `GaudisCrypt/Syntax/Theory.lean`, `TheoryRegistry.lean`,
`ClonePath.lean`; golden test `GaudisCrypt/Syntax/TheoryTest.lean`.

## The plan

* `clone` takes the theory, a section, and makes a new one with copies (aliases) of its
  definitions and theorems.  What the clone does not instantiate stays open; what it
  instantiates is replaced by its definition.  `def hello := x + y`, internally
  `def hello x y := x + y`, becomes `def C.hello y := T.hello 1 y`.
* The theory's parameters (operators, axioms, the clone name) are one section variable, a
  structure, instead of one variable each.
* A variable's name is its clone path (Dominique: `c ++ "/X.Y.Z.M.x"`, cloning as `A.B.C` sets
  `c := "A.B.C"`, or `c' ++ "/A.B.C"` inside a cloneable theory with clone name `c'`).
  Built in the reverse order (Denis, 2026-11-28: no change to `Language/`): `M.x` of `X.Y.Z` is
  `"X.Y.Z.M.x/" ++ c`, cloning as `A.B.C` sets `c := "A.B.C"`, or `"A.B.C/" ++ c'`.  The key
  `encode` shows a name's beginning, so the known part must come first for instance search to
  read it off the key.  (Dominique's order would need `encode` to encode the reversed string, a
  one-line change in `Language/`; the first commit worked around it with reversed keys emitted as
  instances, and could not compare with `global_var`s.)

## What is built

* `theory_params where f : t …`: the structure `T.Params` (fields `cloneName` and the `f`s), the
  section variable `params : T.Params …`, an accessor `T.f := params.f` per field (a reducible
  definition, or a theorem), and the registry entry that makes `T` cloneable.  Types stay section
  variables of their own.
* Implicit application (Lean 3's `parameter`): inside a cloneable theory, a constant of the
  theory, bare or at the head of an application, is applied to the section variables named like
  its leading binders.  Two term elaborators (`ident`, `app`); no per-constant registry.
* `module_var` inside a cloneable theory: the slot `"<full name>/" ++ params.cloneName`, its key
  `P + 0x110000 ^ L * encode params.cloneName` with `P`, `L` literals.
* `clone T as C with type a <- τ, op f <- e proof * by tac` for a cloneable `T`: `C.params`,
  aliases `C.x` (types folded to the aliases), and per module variable a `Lens.IsGlobalVar`
  instance at the clone's name (literal at top level, `literal ++ params.cloneName` inside a
  cloneable theory), recorded so that a clone of the enclosing theory names it in turn.
* Disjointness by instance search (`ClonePath.lean`): two keys compared on the digits of the
  shorter known part, the literal arithmetic evaluated by the unifier.  Tested: two variables of
  one theory; two clones at the same types; a theory's variable vs another theory's clone
  (Dominique's case); a theory's variable vs a plain `global_var`; a clone inside a theory vs the
  theory's own variables and vs a clone outside; the outer theory cloned.  Correctly not found:
  one variable at two parameter packages.

## Not yet

* A clone that leaves some operators open (then a theory of its own, with its own `Params`).
  Today all operators must be given; types left open stay binders, but only after the last one
  given.
* A delaborator hiding the implicitly applied variables (goals show `T.f params x`).
* `module`, `moduletype`, `module_subtype` inside such theories; `declare module` restrictions
  and `glob` against clone paths.
* Long names: a clone path is the sum of full names, about 80 characters two levels deep.
  `variable_name_key` (the default `keyCorrect` tactic) then needs more `maxRecDepth`; the
  generated instances do not use it.
* Caveat of implicit application: a theory declaration's binder named like a section variable
  but meaning something else is filled with the section variable.  Don't shadow.
