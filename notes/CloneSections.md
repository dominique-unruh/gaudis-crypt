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

## Pilot: ROM, OW, BR93 (2026-11-28)

`Lib/EC/ROM.lean`, `Lib/EC/OW.lean`, and both theories of `Examples/BR93.lean` (`BR93`,
`BR93Concrete`) are cloneable theories; BR93 builds with every EC lemma proven.  The conversion
of a theory: section variables first, `class Params (… : outParam Type)` becomes `theory_params`,
`export Params (…)` and `[Params …]` go, and the explicit `(α := α)` arguments that only told the
types can go (named arguments still work).  What the pilot needed in the infrastructure:

* implicit application also for dotted names (`LRO.m.footprint`), projections (`h.2.1`), named
  arguments, identifiers a quotation made (pre-resolved), and tactics run in a fresh context
  (the registry records the theory's section variables); a local shadows a dotted name's head;
* `Params` takes all the theory's types (field `types`), so that the package determines them;
* `module`/`moduletype` take the package only where a mentioned constant takes it, and take a
  variable group's names one by one (`{a b : Type}` used for `a` only takes `a`);
* `M(…)` paths do not count the implicitly applied parameters (`leanArity`);
* `concreteBound` (footprints read off code) applies a theory variable at the module's arguments
  by name; a module variable's key theorem is named `key_eq`, the framework's marker of a variable;
* the two delaborators (inside: hide the applied variables; outside: fold to the clone's alias).

In BR93 the conversion closed GAP 10 (two clones of ROM now have their own `LRO.m`; the bridges
read as EC's) and a hand rewrite of GAP 13; it opened GAP 14 (rewriting with an invariant between
two reads).  Mixed use does not work well: a new-style clone inside an old-style theory loses the
old instance's determination of the host's types, so a theory and the theories it clones are
converted together.

## The SHA-3 patterns (2026-11-28)

`Examples/SHA3/CloneSectionsTest.lean`: the port's `Indifferentiability` and `IRO` as cloneable
theories (copies: converting the real ones pulls in their old-style users, `IndifRO_is_secure`,
`SHA3Security`), and the two uses the redesign is for.  Both work with no change to the
infrastructure:

* two clones of `Indifferentiability` at different types in one file (`Gconcl_list`'s case):
  constructors by record notation (`IA.FUNCTIONALITY.mk { init := …, f := … }`), the subtyping
  coercions, `GReal`/`GIdeal` at each;
* two clones of `IRO` at the same types with different operators (`BIRO`, `BIRO2`): their own
  maps, found disjoint; a game calling both; `fill_in` and `f` related across them
  (`equiv_if`, `stmt_rcondt`, `equiv_while`, `equiv_call fill_in_eq`) in EC's script shape.

What is left for SHA-3 is the conversion itself: the abstract theories in families (a theory and
the theories it clones), then the first port's stand-ins (lens-parameter `IRO`, the abbreviation
blocks) replaced by clones.

## Types in the package? (2026-11-28, tried and reverted)

The plan puts all parameters in one package.  The operators, axioms and clone name are; the
types stay section variables.  Tried with ROM's four types as fields of its `theory_params`
(`in_t : Type`, …, instances declared after the package): ROM, the abstract half of BR93 and its
clone of ROM build, and instance search finds everything inside the theory (local instances over
`in_t params`) and at the clones (`Inhabited (in_t H.params)` is `Inhabited rand`).  What breaks:
module types then depend on the package, so two clones of ROM at the same types have different
module types (`ROM.Oracle (BR93.H.params Instance.params)` against `ROM.POracle H.params`), and
BR93Concrete's bridge, which passes one clone's oracle where the other's module type is
expected (EC's module types are structural), no longer typechecks.  With the types as section
variables both are `ROM.Oracle rand ptxt`.  Kept from the experiment: `clone` fills a package
field from `type a <- τ`; `module`/`moduletype` take an instance variable about the package's
constants; alias types are folded up to eta (instances synthesized eta-expanded).

## The package as a class instance? (2026-11-28, tried and dropped)

Tried on a branch `clone-instance` (kept as a stash, "clone-instance experiment"): the package a
class with the section's local instance, found by Lean's instance search inside the theory, and
never registered at a clone; the implicit-application elaborators and the inside-theory printer
removed.  The golden test, ROM and OW built unchanged.  BR93 does not, for a reason of
principle.  Three things are wanted at once:

1. bare names get the section's types inside the theory (`using (H : Oracle)`);
2. nothing about a clone is found by instance search (problem 1);
3. a module type is the same in every clone at the same types.

For 1 by instance search, a declaration that mentions a theory type needs an instance argument;
by 3 not the package, so a `Prop`-valued class `Types (… : outParam Type)` was added.  At a clone
the aliases pass it, but Lean synthesizes an instance argument again even where it is already
determined (record notation: `POracle.mk { o := … }` fails with "failed to synthesize
`ROM.Types rand ptxt Unit Bool`").  For that synthesis to succeed the clone's instance must be
registered; its types are `outParam`s (for 1), which Lean erases before the search: the latest
clone wins, which is problem 1.  So 1 by instance search and 2 exclude each other; the old
mechanism gives up 2, this branch gives up instance search for 1 (the explicit `params` and
implicit application).  A clone's package is also not what a class is for: there are several at
the same types, and which one is meant is a choice.

## Hardening: a declaration's section variables are recorded (2026-11-29)

Implicit application used to fill a binder when a section variable of its name was in scope at
the use: BR93's `A_CPA (A : Adv)`, declared before the section's `declare module A`, got that `A`
and then the written one.  Now each declaration of a cloneable theory is recorded with the
section variables in scope where it is declared, without the names it binds itself (its own
binders where the user wrote it; the Lean parameters of the `module` command that generated it),
and implicit application, the printer and the module paths' arity all read that record.  How:
a command elaborator on `declaration` that runs Lean's and then records the new constants; what
`clone` declares inside a theory is recorded with the variables it took.  BR93's `A_CPA` has its
`A` back; `Syntax/TheoryTest.lean` (`R`) has both cases (a section variable introduced later, a
parameter shadowing one in scope).

## Not yet

* A clone that leaves some operators open (then a theory of its own, with its own `Params`).
  Today all operators must be given; types left open stay binders, but only after the last one
  given.
* `declare module` restrictions and `glob` against clone paths: tested through BR93 only.
* Long names: a clone path is the sum of full names, about 80 characters two levels deep.
  `variable_name_key` (the default `keyCorrect` tactic) then needs more `maxRecDepth`; the
  generated instances do not use it.
* Infix notation over an accessor (`+^` for `add`) prints as `add a b`.
