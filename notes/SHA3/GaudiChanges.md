# Gaudí changes for the SHA-3 port

The starting point is Dominique's `glob-definition2` at `7547044`. On that branch,
module restrictions already use finite sets of variable names. The logic still
uses footprints for frame proofs. Dominique's
[`FVP.fvP_le_globals`](../../GaudisCrypt/Logic/GlobalsFootprint.lean#L166)
connects the two by proving that a module touches only its globals. This port
keeps that theorem, the semantics of modules and procedures, and the proof rules
unchanged.

## Framework changes

**[Module syntax](../../GaudisCrypt/Syntax/ModuleSyntax.lean).**
Single-procedure modules follow Dominique’s record convention, including the
`vars` field. SHA-3 uses named result types such as `DistResult` and passes
`.distinguish` or `.guess` to libraries that expect a procedure callback.
When a functor calls another functor, generation of `globals_subset` now follows
nested reductions and composes the proved inclusions. When normalization rearranges
a set, the elaborator tries to prove equality by membership first. This avoids
unfolding whole modules during a failed reflexivity check.

**[Lemma applications](../../GaudisCrypt/Logic/ECModuleBinders.lean).**
The syntax `L(M)` now supplies the theory arguments that ordinary application
would supply to a cloned lemma. For module restrictions it first looks for a
matching local hypothesis at reducible transparency, then uses the restriction
solver before general instance search. This avoids evaluating long unions of
variable names just to compare two declarations.

**[Theory cloning](../../GaudisCrypt/Syntax/Theory.lean#L1050).**
Each `clone` command indexes its aliases by the original declaration name.
Rewriting a constant application now needs one lookup followed by the same
argument checks. The persistent registry and declaration order are unchanged.
The [SHA-3 benchmark](TacticReview.md#2026-12-24--clone-lookup-experiment)
measured a 22-second saving across the 40 targets.

**[Variable names](../../GaudisCrypt/Language/Variables.lean#L552).**
The kernel checks literal keys and [prefix lengths](../../GaudisCrypt/Syntax/ClonePath.lean)
on explicit character lists. [Clone paths](../../GaudisCrypt/Syntax/Theory.lean#L485)
use the same lists to prove concatenation, keeping any abstract suffix intact.
The name encoding and the generated instance types are unchanged. In a
[nested-clone prototype](TacticReview.md#2026-12-26--variable-name-proofs),
the outer clone took 1.86 seconds, down from 38.32 seconds.

**[Fresh variables](../../GaudisCrypt/Logic/FreshVariable.lean).**
`VariableName.named` constructs a typed variable from a string.
`VariableName.exists_fresh` produces a name outside any finite set of globals
and proves disjointness. The existing fresh-lens helpers share the constructor.
The switching proof can now refer to its local Boolean flag by name.

**[Restriction solver](../../GaudisCrypt/Logic/Restriction.lean).**
`procedure_globals` lets the solver recover the module behind an extracted
procedure. When a bound still contains an unresolved reduction, the solver can
bound the globals using the original typed module expression. The typing proof
provides termination. Reduction can discard an argument, so this bound may
include unused variables. It justifies inclusion in one direction only.
When key comparison cannot distinguish two closed clone paths, the solver
proves that their full names differ. This lets `SHA3Indiff.security` apply
`Sponge.conclusion` without listing the simulator's globals by hand.

## Shared library impact

The [switching proof](../../GaudisCrypt/Lib/EC/Strong_RP_RF.lean) accepts a finite
set of variable names and uses `Module.Declared` for oracle restrictions.
SHA-3 uses the default set for the distinguisher. The new
[oracle freshness proof](../../GaudisCrypt/Lib/EC/OracleFreshness.lean)
transfers losslessness by simulating an oracle in fresh state. The
[three interface lemmas](../../GaudisCrypt/Examples/SHA3/OracleFreshness.lean)
let SHA-3 use direct exclusions throughout. See
[E14](Exceptions.md#e14--losslessness-for-a-wrapper-around-a-declared-module).

## Verification

All 41 SHA-3 targets and the root `GaudisCrypt` module built. The SHA-3 run
rebuilt 26 targets in 27 min 11 s with six Lean threads and reused the other
15 from cache. Compared with `7faa4a7`, Lean verified 21 identical statements
and 16 direct specializations. It also checked proofs of all 16 previous
signatures from the new lemmas. All 42 axiom checks reported only `propext`,
`Classical.choice` and `Quot.sound`.

The earlier framework regression run covered 63 targets including BR93
and Pedersen. It also checked generation of `Gcol.globals_eq` and `G2.globals_eq`.
