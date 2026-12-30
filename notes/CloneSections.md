# Cloneable theories as sections (branch `clone-sections`)

Started 2026-11-28 from Dominique's plan.  An experiment next to the existing `clone` (which is
unchanged): a theory marked with `theory_params` is cloned by the new path, every other
namespace by the old one.  Code: `GaudisCrypt/Syntax/Theory.lean`, `TheoryRegistry.lean`,
`ClonePath.lean`; golden test `tests/Syntax/TheoryTest.lean`.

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

(As first built.  Since 2026-11-30 the clone name is a section variable of its own and the
package an ordinary structure: "Uniform section variables" below.)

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

Tried on a branch `clone-instance` (not kept): the package a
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
`A` back; `tests/Syntax/TheoryTest.lean` (`R`) has both cases (a section variable introduced later, a
parameter shadowing one in scope).

## SHA-3 conversion survey (2026-11-29)

**Theories and their clones today.**  Real `clone` commands (old mechanism) in SHA-3: six.

| theory (file, lines) | cloned in | as |
|---|---|---|
| `Pilot.Indifferentiability` (230) | IndifRO_is_secure | `Indiff0` |
| `SecureRO` (891) | IndifRO_is_secure | `SRO` |
| `IndifRO_is_secure` (298) | SHA3Security | `S` |
| `Pilot.OptionIndifferentiability` (183) | SecureHash | `OIndif` |
| `SecureHash` (164) | SHA3OSecurity | `SH` |
| `SecureORO` (991) | SHA3OSecurity | `SORO` |

EC's other clones are stand-ins (first-port declarations with explicit types or lens parameters,
abbreviation blocks, namespaces of abbreviations):

* `Indifferentiability`: SLCommon, BlockSponge, Sponge, SHA3Indiff, used on in Gconcl,
  Gconcl_list (56 references);
* `OptionIndifferentiability`: SHA3_OIndiff, SHA3OSecurity (27 references);
* `IRO` as `BIRO` (BlockSponge, Sponge) and `BIRO2` (Gconcl_list): the first port's
  lens-parameter `IRO` (15 references); the port's `Pilot.IRO` has no user;
* `PROM.FullRO` (`Lib/EC/PROM.lean`, 2,088 lines, lens-parameter style) as `RO` (SecureRO,
  SecureORO), `F` (SLCommon), `F2`, `IRO2` (Gconcl_list), `ERO` (Sponge), `Eager`
  (SHA3OSecurity): 145 references in 12 files;
* `Strong_RP_RF`, `RP` (ConcreteF, Handle), `Program` (Sponge, SHA3Security, SHA3OSecurity),
  `HybridIRO` (local to Sponge), and `local clone import Gext as Gext0` (Gconcl: a clone of a
  whole concrete file, today `Gext` opened).

The first-port sections hold about 7,650 lines in 16 files (Handle 3,122, Gconcl_list 1,115,
Sponge 909).

**No partial clones.**  Every EC clone in SHA-3 gives all types and operators (axioms by
`proof *`).  Two special forms: `clone F as F2` (a clone of a clone: a second clone of
`FullRO` at `F`'s parameters) and the clone of `Gext`.

**What must go together.**  A theory with type parameters and the theories cloned inside it
(pilot lesson).  The concrete hosts (SHA3Security, SHA3OSecurity, Gconcl_list, BlockSponge,
Common: `class Params` without type parameters) have no types to determine; that a cloneable
theory's clone works inside them unchanged is expected, not yet tested.

**Order.**

1. Family A: `Indifferentiability`, `SecureRO`, `IndifRO_is_secure` (about 1,400 lines); check
   SHA3Security's clone `S`.  Tests the concrete-host assumption.
2. Family B: `OptionIndifferentiability`, `SecureHash`, `SecureORO` (about 1,340 lines); then
   SHA3_OIndiff's `OIndif` as a real clone next to SHA3OSecurity's `SH` (problem 1's second
   site: GAP 3 and GAP 6 of SHA3OSecurity, the bridge lemmas).
3. `Indifferentiability`'s stand-ins as clones: SLCommon, BlockSponge, Sponge, SHA3Indiff, and
   their two clones met in Gconcl_list (problem 1's first site).
4. `IRO`: `Pilot.IRO` cloneable; `BIRO`, `BIRO2` as clones (problem 2); the first port's `IRO`
   goes.
5. Optional: `PROM` as a cloneable theory, and `Strong_RP_RF`, `RP`.  Their lens parameters
   already give each clone its own variables, so this is fidelity only (namespaces of
   abbreviations become `clone` lines), at the largest cost (145 references).

One full build per step.  GAP 14 (`auto_progress` rewriting with an invariant between two
clones' variables) is expected at step 4.

## Conversion step 1: `Indifferentiability`, `SecureRO`, `IndifRO_is_secure` (2026-11-29)

The three theories are cloneable; `IndifRO_is_secure`'s clones `SRO` and `Indiff0` and
SHA3Security's clone `S` (inside a concrete host with old-style parameter classes) are new-style
clones.  The concrete-host assumption holds: `S` needed no change at the clone line.

In the theories the change is the recipe (variables first, `theory_params where …`, no `export`,
no `[Params]`).  In SHA3Security: closers name the clone's operators (`SRO.increase_counter`,
not `SecureRO.increase_counter`, 16 places), and 21 hand steps after `ec_auto` went (`ec_auto`
closes those goals alone now).

What the step asked of the mechanism:

* **Abbreviations and projections.**  A theory constant used inside an `abbrev` of the same
  name's prefix (`RO.m` inside `abbrev RO`) was taken for the declaration being made and left
  unapplied; `sampleto.1 {h}` (a projection of an accessor, then arguments) was not handled.
  Both are (`autoApply`, `elabTheoryApp`).
* **The key proof is a theorem.**  A slot's key proof was `key_append … rfl rfl` inside the slot
  term: every `Meta.check` of an instance about the slot evaluated `encode p` again (115 ms a
  disjointness query, SecureRO over its heartbeats).  Now `module_var M.x` declares
  `M.x.key_eq : ∀ c, P + 0x110000 ^ L * encode c = encode (p ++ c)` once
  (`ClonePath.addPrefixKeyTheorem`) and the slot cites it (5.8 ms a query).
* **Cost of the hooks.**  The term elaborators run on every identifier.  `mayNameDecl` (is some
  component of the name the last component of a recorded declaration?) rejects most at once, and
  the `declaration` wrapper records the names it reads off the syntax instead of comparing
  environments.
* **Generated lemmas keep the theory's spelling.**  A module type's `mk_simp`, `apply_simp`,
  `mk_destruct`, `destruct_mk` are aliased with their statements as they are; folded to the
  clone's aliases, the `module` command no longer found its parameter names in them.
* **The package is registered for realizations.**  `S.params` takes the host's hypotheses, and
  `simp` asks for `S.params.congr_simp` wherever the package is an argument it may rewrite.
  Lean makes such lemmas on demand only for declarations registered with
  `enableRealizationsForConst`; for others the request fails, and *each failure waits for every
  proof still being elaborated* (`Environment.findAsync?` on a reserved name that does not
  exist).  With 3,002 such failures SHA3Security's proofs ran one after the other: 333 s
  against 150 s, wall time equal to CPU time.  `clone` now registers the package (the aliases
  already were); `TheoryTest` has the case.

How the last one was found, for the next file that builds serially: `/usr/bin/time` shows wall
time equal to CPU time; thread stacks sampled under `gdb` show one worker in
`lean_task_get ← Environment.findAsyncCore? ← mkCongrSimpForConst?`; and
`-Dtrace.congr.thm=true` names the constant (`failed to generate …congr_simp`).  Any constant
that a command adds with `addDecl` and that `simp` may meet applied needs
`enableRealizationsForConst`.

Build times, old style against new (wall, same infrastructure): SecureRO 41 s → 47 s,
IndifRO_is_secure 33 s → 37 s, SHA3Security 150 s → 140 s.

## Uniform section variables (2026-11-29/30)

Agreed with Dominique: `clone` treats every section variable of a theory alike, and the package
is nothing special.  (His other point, the package as a class that is not searched for, fails
outside the theory: Lean runs instance search for an instance argument even where unification
has determined it, so structure notation, pattern matching and the theory's lemmas by name fail
at a clone whose package is not registered.  With `params` an ordinary argument none of that
arises.)

**The clone name is a section variable.**  `theory_params` declares `cloneName : String` and,
only if operators are given, the structure `Params` (no hidden fields any more: neither
`cloneName` nor `types`) and `params`.  `module_var M.x` is the slot `"X.Y.Z.M.x/" ++ cloneName`;
a declaration takes `cloneName` where it mentions a module variable, `params` where it mentions
an operator (the `module` command: `sectionBinders`, for either).  A theory without operators
has no package.

**`x <- v` for any section variable.**  `clone T as C with x <- v, …`: a type (`type x <- τ` is
this), the package (`params <- { f := …, ax := … }`; `op f <- e` and `proof * by tac` build this
value and declare it as `C.params`), a variable declared later in the theory (a module of a
`declare module`, a hypothesis), a named instance.  Unnamed instance variables are found by
instance search where the clone is made.  A `v` is elaborated at the type the first declaration
that takes `x` gives it.  A name no declaration takes is an error.

**What is not given stays open**: a binder of the aliases that use it, in the order the
theory's declaration takes it; an instance on an open type likewise.  (Before: only after the
last variable given.)  How: a first pass over the theory's declarations with a metavariable for
each open variable, then the open variables as locals for the pass that declares the aliases.

**The name of a clone inside a theory** is `ClonePath.sub "N.C/" cloneName`, a definition of
its own for `"N.C/" ++ cloneName`.  When the theory is cloned in turn at top level both parts are
literals, and `simp` merged them into one literal in some occurrences of a variable and not in
others: SHA3Security then had the same variable in two spellings (`SRO_RO_m`, `SecureRO_RO_m`
among the generalized reads), 16 errors.

**Cost in converted files**: one, BR93's `@Instance.Reduction _ _ _ _ _ _ (A_CPA A) …` (GAP
13), a positional application that counts the section variables: one more `_`.

**Unfolding a cloned definition** (Dominique's example; decided 2026-11-30: (a)).  With
`def y := x` in the theory and `clone X as Z`, EC's `rewrite /Z.y` gives `Z.x`.  An alias alone
does not: `rw [Z.y]` removed the alias and left the theory's `X.y` (printed as `Z.y` again where
the printer can tell the clone), and the next `rw [Z.x]` failed.

* (a), built: for each alias of a definition the clone declares `Z.y.eq_1`,
  `Z.y.eq_def : Z.y = Z.x`, the body in the clone's names (`addAliasEqns`); Lean's `rw [Z.y]` and
  `unfold Z.y` use equations of these names where they exist.  An operator unfolds to the value
  the clone gave it (`rw [Z.a]`: `0`).  The alias of an alias (a clone made inside a theory, the
  theory cloned) takes the inner alias's equation, so its body is in the outer clone's names.
  The equations are declared after all aliases, which they may mention.
  Not covered: `simp only [Z.y]` still gives the theory's `X.y`, since `simp` unfolds a
  definition that is not recursive by its value before it tries its equations.  There:
  `simp only [X.y, X.x]`, the theory's names (they match at a clone, aliases being reducible), or
  the equations by name (`simp only [Z.y.eq_def]`).
* (b), not done: the clone re-declares each definition with its body in the clone's names
  (Dominique's "rewrite everything").  Then `Z.y` is no longer reducibly the theory's `X.y`: the
  theory's instances and simp lemmas stop applying to a clone, so instances and attributes have
  to be copied too; structures and module types stay aliases in any case; and each
  `Z.thm := X.thm …` is checked by unfolding both sides.  Cost not measured.

## The package as an instance supplied by `clone`, tried on BR93 (2026-11-30)

Dominique's variant, now on the uniform mechanism: `class Params`, the section variable
`[params : Params …]`, the clone's package a definition that is *not* registered as an
instance, applied by `clone` in every alias; the theory's names never used outside it.
(`notes/clone-class-experiment-2.patch`, against `f971cda`.)  Two lines in `theory_params`.

* The clone tests, ROM and OW build unchanged.  Everything that goes through an alias works.
* BR93, first run, 16 errors, one cause, ours: `sectionBinders` lets an instance variable come
  along with the variables it is about, so ROM's module types and their instances (`IsModule
  POracle`, `Coe Oracle POracle`) took the package; the coercion at `Log(LRO)` then asks instance
  search for a `ROM.Params`, and none is registered.  With that rule off for the package (and
  the like rule in the clone's choice of an alias's variables): 2 errors.
* Error 1, Lean's: `simp` does not reduce a projection of a class at an instance that is not a
  constructor application (`Simp.reduceProjFn?`: only on request), so an operator at a clone,
  `dout r` at `H.params`, no longer simplifies to the value the clone gave it (`dptxt`).  With a
  structure it does.  Would need a simp lemma per operator and clone.
* Error 2, not pinned down: a variable of a clone made inside the theory in two spellings, the
  alias and the theory's constant at the clone's name, in one goal (`Instance.Log.qs`, whose type
  is built from an operator, so that the alias takes the package as an instance); the printer
  does not fold it back either.
* Lean's own doing, measured apart: a `theorem` in the theory takes the package whenever its
  statement mentions the package's types, used or not (structures, definitions and instances do
  not).  Harmless through an alias; by the theory's name the instance is searched for and not
  found.
* Structures that take the package (where structure notation, patterns and projections would
  search for it): 3 of 18 module types in the converted theories, all in `BR93Concrete`
  (signatures over types built from an operator).  None was met outside its theory.

Reading: "always through the clone's names" removes most of what was feared; what is left is
the simp behaviour of operators and one unexplained spelling problem, against no gain as long as
implicit application supplies the package inside the theory anyway.  The gain would be a theory
that needs no implicit application; that also needs the types as `outParam`s (or an operator
that mentions no type does not elaborate), the clone name back in the package, and
`declare module` variables written out: not tried.

## Conversion step 2: `OptionIndifferentiability`, `SecureHash`, `SecureORO` (2026-11-30)

The three theories are cloneable; `SecureHash`'s clone `OIndif` and SHA3OSecurity's clones `SH`
and `SORO` are new-style clones.  The theories built at once after the recipe (variables first,
`theory_params where …`, no `export`, no `[Params]`).  SHA3OSecurity (4,864 lines) needed one
change: the bridge lemma `PSome_Perm_init` (GAP 6) named the nested clone's projection by its
theory name with the types counted out, `@SecureHash.OIndif.OPRIMITIVE.init (List Bool) f_out
state _ _ _ SH.params P`; it is `SH.OIndif.OPRIMITIVE.init P` now.

**The stand-ins as clones** (2026-11-30).  SHA3_OIndiff's `OIndif` and the first-port part of
SHA3OSecurity's `SH.OIndif` were namespaces of abbreviations over the first port's
`OptionIndifferentiability` (explicit type arguments); they are clones of the theory now.  The
sponge's `OIndif` and `SH.OIndif` are then the same module types (a module type takes the types
it uses, here `state`), and what bridged them went: the three lemmas of SHA3OSecurity's GAP 6
(`OPRIMITIVE_coe_eq`, stated with a record, `OSponge_app`, `PSome_Perm_init`) with their uses,
and three `module_subtype` declarations.  The latter had become duplicates of the theory's own
coercions, and cost time while they stayed: SHA3OSecurity 484 s wall / 3,053 s CPU with them,
454 s / 2,776 s without (445 s / 2,845 s before the step).  A duplicate coercion does not fail;
it shows only in the build time.

Not reached: SHA3_OIndiff's GAP 4, the records built by hand at `phoare_call (h …)`.  EC's `call
(h (OFC(DFSome(F))) (OPC(DPSome(P))) _ _ _)` needs a module application as a term (only a
procedure path `M(A).f` is one) and a call rule that finds `h` at the coerced modules equal to
the call (tried with `Module.app`: `whnf` over the heartbeats).  For the tactic batch.

The first port's `OptionIndifferentiability` (first half of the file) has no user left.

## Conversion of the examples' theories (2026-11-30)

`PKE_CPA`, `CommitmentProtocol`, `SigmaProtocol`, `Bigop`, `FixedBiased` (`DBoolBiased.lean`)
and `WhileSamplingFixedTest` are cloneable theories; their clones in ElGamal, HashedElGamal,
Pedersen, SchnorrPK, PIR, VonNeumann and Dice4_6 are new-style clones.  No clone line changed.
What the examples needed:

* **A file with implicit section variables that makes a clone is a theory.**  ElGamal is
  abstract in `{group exp}`; the clone's aliases take the section variables they use
  (`PKE.Adversary` takes `{group}`), and outside a theory nothing supplies them: `(A :
  Adversary)` was stuck on `CommGroup ?m`.  With `theory_params` (no field) in ElGamal they are
  applied implicitly, as are the section's `declare module A` and its `include`d hypotheses:
  `rw [cpa_ddh0 m, ddh1_gb m, Gb_half m]`, EC's `rewrite (cpa_ddh0 &m) (ddh1_gb &m)
  (Gb_half &m)`.  (The old clone got the types from the host's `outParam` class among an
  alias's instance binders; SchnorrPK still does, and builds without the marker.)
* **Outside the theory, the clone's names.**  Dice4_6 wrote `WhileSamplingFixedTest.dt` at the
  clone: `D4_6.dt`.  SchnorrPK opened the theory's `R` next to the clone's: ambiguous now; the
  `open` is gone.
* GAP (SchnorrPK; closed with conversion step 3): `simp [R]` with a clone's operator unfolded
  the alias to the theory's accessor at the clone's package and stopped; the set had to name
  both, `simp [R, SigmaProtocol.R, R_DL]`.  The clone's operators are simp lemmas now.
* In the theories: `Params.add` is `add`, `(in01_p (self := ‹_›))` is `in01_p`, and
  `abbrev transcript [Params …]` loses its instance argument.

Left as classes, cloned by no `clone` command: `CyclicGroup` (`Lib/EC/Group.lean`, the host
class of the group examples; its operators feed notation, `g ^ x`, found by instance search: a
typeclass in Lean's own sense), OTP, WhileSampling, HashedElGamal's own parameters.

**The old `clone` is gone** (2026-11-30).  `Syntax/Clone.lean` keeps the command's syntax and two
helpers; its tests (`tests/Syntax/CloneTest.lean`, `tests/Logic/ECProcViewsTest.lean`) are on cloneable
theories.  A `clone` of a namespace without `theory_params` is an error that says so.

## Conversion step 3: `IRO`, with `BIRO`, `BIRO2` as clones (2026-11-30)

`IRO.lean` is a cloneable theory; BlockSponge's `BIRO`, Sponge's `BIRO` and Gconcl_list's
`BIRO2` were namespaces with a hand-declared `global_var IRO.mp` and abbreviations over the
first port's lens-parameter `IRO`; they are clones, each with its own `IRO.mp`.  The first
port's `IRO` and its two footprint lemmas are gone (and the first port's
`OptionIndifferentiability`, unused since step 2).  BlockSponge and Sponge built at once;
Gconcl_list (4,800 lines, the two clones in one invariant, `INV_L4_ideal F.RO.m{1}
BIRO.IRO.mp{2} F2.RO.m{1} BIRO2.IRO.mp{2}`) had nine errors, from two defects of the mechanism:

* **An alias took instances it does not use.**  `BIRO2.IRO.mp` took `[SLCommon.Params]
  [BlockSponge.Params] [Gconcl_list.Params]`, its value only the first: the rule "the section's
  instances about what is taken come along" (for `[Inhabited pkey]`, for a host's
  `[CyclicGroup.Params group exp]`) also took a class declared over another instance.  With
  such an argument the theory's variable at the clone's name is not read back as the alias (the
  argument stays undetermined): the goal had `IRO.IRO.mp "…BIRO2"` next to `BIRO2.IRO.mp`, a
  closer lost the link between the two, and a lemma could not `omit` a class any more.  Now an
  instance comes along only if it is about a variable that is no instance
  (`usedSectionVars`; `TheoryTest`, `HostTest`).
* **An operator did not simplify to its value.**  EC's `op dto <- bdistr` is a substitution.
  Here the theory's code at a clone has the theory's accessor at the clone's package,
  `IRO.dto BIRO.params`, which `simp` does not open; a goal `BIRO.dto.expected … = 1` stayed
  where the stand-in, with `bdistr` written in, had closed (also SchnorrPK's GAP, `simp [R]`).
  Now the clone declares for each operator the simp lemma `C.f.op_eq : T.f … C.params = v`.
  Fallout in the files already converted: one `smt_close` after `equiv_auto` in Dice4_6 (EC:
  `by auto`), and in SHA3OSecurity three hand bullets the automation now closes and three
  closers that named a read it now generalizes.  SchnorrPK's closer is as it was before the
  conversion.

Build times, before and after (single-thread full builds): Gconcl_list 340 s → 358 s, Sponge
45 s → 49 s, SHA3Security 139 s → 159 s (155 s wall / 458 s CPU measured alone, 140 s / 423 s
before: more rewriting, no blocked lookup), SHA3OSecurity within its run-to-run spread.

GAP 14 (`auto_progress` rewriting with an invariant between two clones' variables), expected
here, did not show: Gconcl_list's proofs state the invariant as one predicate over the four
maps.

## `clone include` and `rename` (2026-11-30)

EC's `clone include T with … rename [module] "GReal" as "RealIndif"` (SLCommon, BlockSponge and
Sponge clone `Indifferentiability` so): the clone's declarations in the current namespace
itself, and a declaration under another name.  `clone include T with … rename "A" as "B" …`:
the aliases are declared in the current namespace; the theory's `A` and what belongs to it
(`A.main`) are `B`, `B.main` (the kind in brackets is read and not used).  The clone's name, for
its module variables, is the namespace's with the theory's (`"N:T"`).

The registry of clones (`Syntax/CloneRegistry.lean`) no longer reads an alias off its name
(clone namespace + theory name): it records each alias with the declaration it stands for and
its clone.  `cloneBase`, `globalVarsOf`, the inliner's and `proc`'s test for an alias, and the
printer read that record.

## Conversion step 4: `Indifferentiability`'s stand-ins are `clone include` (2026-11-30)

SLCommon, BlockSponge and Sponge had ten to twelve abbreviations each over the first port's
`Indifferentiability` (explicit type arguments), for EC's

    clone include Indifferentiability with type p <- state, type f_in <- block list,
      type f_out <- block rename [module] "GReal" as "RealIndif" [module] "GIdeal" as "IdealIndif".

They are that line now.  The theory has the namespace the first port's copy had
(`SHA3.Indifferentiability`, no `Pilot`), and that copy is gone; `Indifferentiability.lean`
holds EC's declarations only.  The whole chain built without a proof changed; the other
references to the theory's names lost their three type arguments.

What the first port's copy held beyond EC's theory (the views of the subtyping as functions,
the oracle signatures `distHoles`/`simHoles`, `SIMULATOR.Representable`; all gone since
2026-12-04, see E2 in [SHA-3 exceptions](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/Exceptions.md)) was in
`SimulatorRepresentable.lean`, with the lemmas that were there, and `IndifferentiabilityCalls.lean`
is as it was (the call rules of an abstract simulator): both state their declarations with the
types implicit, as the theory does.  These two files are not EC's: they are exception E2 (EC's
call restrictions are part of a module type; here they are a hypothesis and three call rules,
about 230 lines).  Untouched by this step, and a debt of the module system, not of clones.

Build times (single-thread full builds, before → after): unchanged within the run-to-run spread
for twelve of the thirteen files of the chain; Gconcl_list 369 s → 404 s (439 s while a
`module_subtype` between SLCommon's and BlockSponge's primitives, a duplicate now, was still
there).

Removed with the stand-ins: nine `module_subtype` declarations (the theory's own subtyping in
each of the three files, and what bridged SLCommon's and BlockSponge's primitives in Gconcl_list
and Sponge): duplicates of the theory's coercions once both sides are clones of it at the same
`state`.

## Conversion step 5: `PROM.FullRO` is a cloneable theory (2026-11-30)

EC's library theory of programmable random oracles (`Lib/EC/PROM.lean`) took its four types,
`dout` and the two module variables as explicit arguments of every declaration (about 390
places in the file), and each of its eight clones in the SHA-3 development was a namespace of
abbreviations with its own `global_var`s and, for five of them, a restated `RO_LRO_D`.  Now:

    namespace FullRO
    variable {in_t out_t d_in_t d_out_t : Type}
    theory_params where
      dout : in_t → SubProbability out_t
    …
    module_var RO.m : FMap in_t out_t

and the clones are EC's lines: `clone import PROM.FullRO as RO with …` (SecureRO, SecureORO),
`… as F` (SLCommon), `clone export … as ROhandle` (Handle), `F2`, `IRO2` (Gconcl_list), `ERO`
(Sponge), `Eager` (SHA3OSecurity).  The names are EC's as a consequence: `SRO.RO.RO.m`,
`SRO.RO.FRO`, `F.FullEager.RO_LRO_D`.  The proofs inside `PROM.lean` are unchanged.

What the mechanism needed:

* **`clone export T as C`**: the clone, opened, and Lean's `export` of each of its aliases
  (`ns.x` is a name of `ns.C.x`), so that a file opening the enclosing namespace sees the
  clone's names, as with EC's `export`.
* **An alias of an alias is flattened** (`flattenAlias`): `SRO.RO.RO.get` (IndifRO_is_secure's
  clone of SecureRO, which clones PROM) is defined as the theory's `FullRO.RO.get` at the
  values, not as `SecureRO.RO.RO.get …`.  The tactics unfold one alias to reach the theory's
  module; two levels stopped `sim` and `inline`.  `declare module`'s restriction reader
  (`globalVarsOf`) follows the registry instead of the alias's value.
* **An operator whose value is a function**: `C.f.op_eq` is stated at the function's arguments
  (`T.dout … C.params x = sampleto`), which is how `simp` finds it at a use `dout x`.
* **`clone_distr`**, a simp set of the `op_eq` lemmas of the clones' distributions, used by
  `lossless_simp` (the `auto` tactics): after `auto` a side goal reads `sampleto`, not
  `RO.dout x`, as in EC, where `op dout <- …` is a substitution.  (Before `phoare_skip`
  generalises the reads: with the operator still applied to `x`, the goal kept a quantifier
  over `x`.)  Only distributions: with every operator in the set, closers after `auto` in
  Gconcl_list met `valid_block …` where they named `valid … = true` (`op valid <- …` of `BIRO`).
  EC shows the value everywhere; here that is `simp`'s reading only.
* **A module declared at a clone's module type** (`module FInit : SRO.RO.RO_T { … }`) was built
  as nested pairs: `moduletypeMk?` looked for `SRO.RO.RO_T.Structure`, which a clone does not
  alias.  It follows the alias to the theory's record now, and uses the clone's `mk`.

  A consequence, in `sim`: SLCommon's and BlockSponge's modules at the included
  `PRIMITIVE`/`FUNCTIONALITY` had been pairs since the stand-ins, and `sim`'s last resort at two
  calls (the plain call rule, when `simp` proves the callees equal) could not see that
  `S(IF'(F)).fi` and `S(Valid2(F)).fi` are one procedure; it stopped, and its caller inlined
  them.  With records `simp` proves it, the last resort fired, and strict mode reported it.
  `sim` now stops at two concrete callees that are not the same term (strict mode only, where
  the last resort is an error anyway), so they are inlined as before.

What the files needed:

* `F.RO.get` for the oracle's procedure in the games that call it (Handle and Gext had the
  accessor on the module, `ROmap.get … F.RO`).  With the stand-in, `F.RO.get` *was* the accessor
  on the module (Lean's field notation on an abbreviation); now it is the clone's alias of the
  procedure, another term.  (The call tactics did not identify the two at first, and `Gconcl`'s
  `IF` kept the accessor spelling; closed the next day, see "One procedure, several spellings"
  below.)
* Gext's abbreviations `Eager`, `RRO` (EC's `clone include EagerCore`) are an `export` of the
  clone's names: an abbreviation of an alias hid the module from the triple syntax.
* A hand step on a sampling's mass after `ec_progress` (Gconcl_list's GAP 2,
  `simp only [bdistr_expected_one]`) is `lossless_simp`: the mass is `(F.dout x).expected …`
  and only that tactic reads the clone's distribution as `bdistr`.
* Sponge's `ERO` and SHA3OSecurity's `Eager` had named the view `RO.asRO` `RO`; with the clone
  their `RO` is the theory's module (at `ROmap`), coerced where EC passes it as a module of
  type `RO`.  (`equiv_call (RO_LRO_D D …)` on the coerced module ran out of recursion depth at
  first, and the two files wrote `ERO.RO.asRO`; closed the next day, see below.)
* EC's `call (RO_LRO_D D _)`: the `_` (`dout_ll`) is given as a term, `fun _ => dunifin_ll`.
  The five restated `RO_LRO_D`s hid it; EC makes it a goal.  GAP: a hole in the lemma of
  `equiv_call`/`byequiv` is not turned into a goal.

Not EC's: Gconcl_list's `clone F as F2` (a clone of a clone) is written as a second clone of
`PROM.FullRO` with `F`'s substitution (GAP: cloning a clone).

Build times (single-thread full builds; before the conversion → after it, with the two fixes
below; the spread between runs is about ±10%: Gext was 241 s, 271 s and 274 s in three builds of
the previous state):

| file | before | after |
|---|---|---|
| SecureRO | 52 s | 49 s |
| IndifRO_is_secure | 37 s | 37 s |
| SecureORO | 109 s | 95 s |
| SLCommon | 34 s | 34 s |
| Handle | 217 s | 213 s |
| Gcol | 91 s | 95 s |
| Gext | 241 s | 254 s |
| Gconcl | 120 s | 130 s |
| Gconcl_list | 404 s | 416 s |
| Sponge | 46 s | 48 s |
| SHA3Indiff | 47 s | 49 s |
| SHA3_OIndiff | 152 s | 156 s |
| SHA3Security | 143 s | 146 s |
| SHA3OSecurity | 438 s | 405 s |
| BR93 | 92 s | 84 s |

**A `clone` waited for the proofs before it.**  The conversion's first commit had Gconcl_list
at 501 s.  Its third clone (the section's `IRO2`) comes after the file's long proofs, and the
command took 317 s (`lean -Dtrace.profiler=true`: `[Elab.command] [317.4] clone …`), nearly
all of it waiting; what follows the clone could not start meanwhile.  Two calls of the command
wait for every proof of the file that is still being checked:

* `env.constants` (the list of the theory's declarations): the table belongs to the checked
  environment.  An imported theory's declarations are read off the imported modules' tables
  now (`env.header.moduleData`); the environment's table only for a theory with declarations
  in the file of the clone.
* `env.find?` of a reserved name that is not declared (`T.x.eq_def`, in `addAliasEqns`): Lean
  then waits for all realizations.  With `skipRealize := true` it does not; an equation that a
  clone declared is a constant, and is found.

Measured on a clone after a proof that sleeps for 8 s: 8.7 s before, 0.85 s with both (each
alone leaves 8 s).  Not the cause, and looked at first: instance search for the clones'
variables (1 ms a query, as for plain variables), duplicate coercions (none).
How to see it: the `[Elab.command]` time of a command far above its own work, and
`blocked (unaccounted)` in `-Dprofiler=true`; then timing prints at the command's phases, run
after a `theorem … := by sleep 8000; trivial`.

## One procedure, several spellings (2026-12-02)

The conversion of PROM left two workarounds, both about a thing with two spellings that the
call tactics took for two things.  EC has one name for a procedure; here `get` of a clone's `RO`
is `F.RO.get` (the procedure), `ROmap.get F.RO` (the module type's accessor on the module: what
a functor's code has once applied) and `RO_T.get F.RO.asRO` (the accessor on a view, or on the
record a `module_subtype` coercion builds).  They are equal by lemmas (`T.f.mk_simp`), not by
unfolding: an accessor is not computed.  The stand-ins had hidden this, because their
`F.RO.get` was Lean's field notation for the accessor.

* **Two calls of a goal** (`Logic/CalleeNorm.lean`).  `canon` gives a module expression one
  spelling: clone aliases opened, a module named by a definition whose value is a record (`RO`,
  the view `RO.asRO`) opened to the record, accessors read off records, the fields of a record
  and the argument of a functor application likewise.  A functor is not applied: `S(F).fi`,
  `S(F').fi` stay different (the tactics inline those).  `sim`, `equiv_call (_ : ={…})` and
  `equiv_call` give the two last callees one spelling first (`unifyCallees`) where they are one
  procedure.  The form itself is never shown.
* **A lemma and the goal** (`equiv_call H`, `Logic/ECProcInv.lean`).  A rule for this was there:
  `H` is taken to the callees as the calls spell them, by their bodies, or by unfolding.  In
  the last case it handed `H` on unchanged, at its own type, and so came back to itself: that
  was the "maximum recursion depth" of `equiv_call (ERO.FullEager.RO_LRO_D D …)` on
  `EROExper(ERO.RO, D)`.  It hands `H` on at the goal's spelling now.  (And it no longer
  restores the state after elaborating `H`: the proofs of `H`'s side conditions declare
  auxiliary lemmas, which the restored state lacked; the kernel then met an unknown constant.)

With that the workarounds went: Sponge and SHA3OSecurity pass `ERO.RO`, `Eager.RO` as EC does,
and `Gconcl`'s `IF` is `{ init := F.RO.init, f := F.RO.get }`, EC's
`module IF = { proc init = F.RO.init  proc f = F.RO.get }`.

One script changed.  Sponge had `equiv_call (_ : ={glob Perm})` followed by `· equiv_proc; sim`
twice (EC: `call (_ : ={glob Perm}); first sim`), a goal the rule left because the two sides
spelled `Perm.f` differently.  There is no such goal now, as wherever the spellings coincided
before.  (EC always leaves that goal for a concrete procedure; our call rule closes it for one
procedure by its footprint.  That deviation is older than this change; it no longer depends on
the spelling.)

Tests: `tests/Logic/CalleeNormTest.lean` (the comparison itself; `equiv_call` and `sim` over the three
spellings; `RO_LRO_D` on a coerced module, which fails with the old rule).

Not done: the SmartCounter files still write `F.RO.asRO` where EC has `F.RO` (`G3(F.RO)`); the
tactics no longer need it.

## A theory inside a theory; a clone of a clone (2026-12-03)

EC's `PRP.eca` is a theory with the type `D` and, inside it, the abstract theories `StrongPRP`
and `RP` (`RP` with an operator `dD` of its own).  `Common.ec` and `Strong_RP_RF.eca` clone it
in three lines:

    clone export PRP as PRPt with type D <- block * capacity.
    clone export StrongPRP as PRPSec.
    clone export RP as Perm with op dD <- bdistr `*` cdistr rename … "RP" as "Perm" proof dD_ll.

The second and third clone theories *inside the clone* `PRPt`.  Gconcl_list's `clone F as F2`
clones a clone outright.  Neither was possible: these were the stand-ins of `Common`, of
`ConcreteF` (`Switching`) and Gconcl_list's GAP.  Both are now.

* **A theory inside a theory**: a namespace with a `theory_params` of its own, inside a theory.
  It declares its own package (its operators and axioms); the clone name and the types are the
  enclosing theory's.  A clone of the outer theory leaves the inner package open (a binder of
  the aliases that use it) and gives the inner theory's module variables slots at its own name.
* **`clone K as C`, `clone K.Sub as C`** for a clone `K`: the theory it stands for (`K`'s theory,
  or the namespace `Sub` of it), at what `K` gave its section variables and what the new clone
  gives; the new clone's name, so its own module variables.  What `K` gave is read off `K`'s
  aliases: `K.x := fun sec opens => T.x vals`, `vals` by the names of `T.x`'s binders (its
  record).  `sec`, the section variables of the place `K` was made at, are found again where the
  new clone is made: named ones by name, instances by search.  (So a clone is cloned where its
  section variables are in scope; SHA-3's `[Params]` is.)  The registry records for each alias
  how many of its binders are `sec` (`CloneState.sec`).
* **`rename` on a named clone** (it was `clone include`'s only), with EC's kinds
  (`[module type]`, `[module]`; read and not used).

Converted with it:

* `Lib/EC/PRP.lean`: a cloneable theory with `StrongPRP` and `RP` inside.  `RP.m`, `RP.mi` are
  `module_var`s; `f_ll`, `fi_ll` take `is_full dD` only, as EC's.
* `Common.lean`: EC's three clone lines (22 lines of stand-in went).  `Perm`, `Perm.m`,
  `Perm.mi`, `dD_ll`, `PRPSec.IND` are the clones' exported names.
* `Lib/EC/Strong_RP_RF.lean`: a cloneable theory (was: 1,790 lines over lens parameters, each
  lemma with up to fifteen `[Lens.Disjoint …]` hypotheses and a finiteness hypothesis).  Its
  types `D`, `K`; `uD`, `uD_uf_fu`, `dK`, `dK_ll`, `q`, `ge0_q` in `theory_params`; EC's three
  clones of `PRP` inside; `ARP.*`, `DBounder.FBounder.c` `module_var`s.  The variable of the
  section `Upto`'s local module stays a lens parameter (exception E6: `PartialConclusion` chooses
  it fresh for the distinguisher).  `Conclusion` has EC's statement (it was ConcreteF's wrapper).
* `ConcreteF.lean`: `clone import Strong_RP_RF as Switching with type D <- state, op uD <-
  dstate, type K <- Unit, op dK <- dunit (), op q <- max_size proof * by …` (36 lines of
  stand-in and the wrapper lemma went).
* `Gconcl_list.lean`: `clone SLCommon.F as F2`.

What the conversion asked of the tactic layer:

* **Parameter names through an alias.**  `*_proc_to_stmt` names the variables of a procedure by
  the names recorded on its constant.  A clone's alias of a module type's accessor had none
  (`arg1`), which also changed which locals an inlining renames (`x0`).  `recordedParamNames?`
  follows the registry (`cloneBase`).
* **`writes_keep` and constant lenses.**  Its leaf `∀ v σ, G ((liftLens X).set v σ).globals = …`
  was closed by `touched_set_of_le_compl (by assumption)`, `X` found by unification.  With `X`
  a constant unification opens `X` too and does not find it, and `assumption` then takes any
  hypothesis.  The tactic reads `X` off the goal (`writes_keep_lens`).
* **Unification on reads.**  Old-style proofs that close a goal by `exact lemma _ _ …` over the
  reads `X.get σ.globals` time out when `X` is a constant (it is unfolded): in the one section
  concerned (`CollisionProbability`) the variables are `local irreducible`.

**`Perm.f` in the files that open `Common`.**  With the stand-in, `Perm.f` was Lean's field
notation: the module type's accessor on `Perm`, the spelling of a functor's code
(`SqueezelessSponge(Perm)` calls `P.f` at `P := Perm`) and of a lemma about `P.f` at `P := Perm`
(`Pr_restr Perm … p_ll`).  With `clone export`, `Perm.f` first resolved to the exported
procedure constant (`Perm.Perm.f`), equal to the accessor by a lemma only: `phoare_call p_ll`
no longer met its call, and `p_ll` no longer fit `Pr_restr`'s hypothesis.  `clone export`
therefore does not export the procedures of an exported module: `X.f` stays field notation.
(`Lib/EC/PRP.lean` states `f_ll` on the accessor for the same reason.)  Test:
`tests/Logic/CalleeNormTest.lean`, `Exported`.

**`glob` of a clone's module.**  `glob M` of a concrete module is its variables
(`ECGlob.moduleVars`: the `M.x` its code mentions).  For an alias the lookup found none, and
`glob Perm` fell back to the footprint `FVP.fvP Perm`; `Sponge`'s conseq against
`Sponge_Raise_BlockSponge_f` (stated with `={glob Perm}`) then failed.  The lookup follows the
registry: a clone's module has the theory module's variables under the clone's names.  Their
order is that of the theory module's code (`Perm.mi`, `Perm.m`): one hand step in `Sponge`
that spells the tuple out was turned around.  Test: `CalleeNormTest`, `glob_region`.

**An operator in arithmetic.**  `op q <- max_size`: the clone's code has `Switching.q`, which
`simp` reads as `max_size` (`Switching.q.op_eq`) and `omega` does not.  One closer in ConcreteF
names it (`simp only [Switching.q.op_eq] at *; omega`).

**Long names.**  `Switching.PRPi.PRPi.m` is the slot
`…PRP.RP.RP.m/…Strong_RP_RF.PRPi/…ConcreteF.Switching` (about 100 characters).  Two ConcreteF
lemmas need `maxRecDepth 4000` for the disjointness of such variables.

**Names where two clones meet.**  `ConcreteF` sees `Common`'s `PRPSec` and `Switching`'s.  EC's
later `import` shadows; Lean's `open` does not, and the two `PRPSec.IND` are ambiguous.  There
the name is written in full (`Switching.PRPSec.IND`).  Inside a theory the theory's own clone
wins (namespaces before `open`s).

**Build times** (wall, two threads, before → after): Handle 213 → 211 s, Gcol 95 → 93,
Gext 254 → 251, Gconcl 130 → 130, Gconcl_list 427 → 415, Sponge 48 → 53, SHA3Indiff 49 → 48,
SHA3Security 147 → 150, SHA3_OIndiff 173 → 175, SHA3OSecurity 396 → 391.  ConcreteF 162 s (not
measured before; its `DoubleBounding` needs twice the heartbeats it did, 8M).
Strong_RP_RF 16 s.

**Limits.**  One open package per clone: two inner theories with operators of their own, both
left open by a clone of the outer theory, would both be called `params`.  A clone of a clone of
a theory that has clones inside folds the types of its aliases less (the inner clone's
declarations are met in the theory's spelling); they are the same types.

## `Program` (2026-12-03)

`DList.Program` (`Lib/EC/DList.lean`, continued in `DListCall.lean`) is a cloneable theory: type
`t`, operator `d`.  Its five stand-ins (an `abbrev LoopSnoc.sample := DList.Program.LoopSnoc.sample
Bool dbool` each) are EC's lines: `clone DList.Program as Prog with type t <- Bool, op d <- dbool`
in Sponge, `clone import … as Prog` / `Prog2` / `Prog3` in SHA3Security, `… as PBool` in
SHA3OSecurity.  Two things met:

* a `private` lemma of a theory is not applied implicitly (the two helper lemmas of
  `LoopSnoc.sample_ewp` are ordinary lemmas now);
* `C.M.f.procedure` is the alias of the theory's `M.f.procedure` (the procedure with holes), not
  `(C.M.f).procedure`: write the parentheses.

Stand-ins left in SHA-3: `HybridIRO` (an abstract theory inside `Sponge.ec`, cloned once),
`local clone import Gext as Gext0` (Gconcl), `BitWord` (`Common`'s `Block`, `Capacity`).

## Not yet

* A clone that gives some operators and leaves others open (`op f <- e` without the rest).
  All or none today: none leaves the whole package open.
* `declare module` restrictions and `glob` against clone paths: tested through BR93 only.
* Long names: a clone path is the sum of full names, about 80 characters two levels deep.
  `variable_name_key` (the default `keyCorrect` tactic) then needs more `maxRecDepth`; the
  generated instances do not use it.
* Infix notation over an accessor (`+^` for `add`) prints as `add a b`.
