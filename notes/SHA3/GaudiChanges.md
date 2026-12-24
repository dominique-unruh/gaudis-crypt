# Gaudí changes for the SHA-3 port

The starting point is Dominique's `glob-definition2` at `7547044`. On that branch,
module restrictions already use finite sets of variable names. The logic still
uses footprints for frame proofs. Dominique's
[`FVP.fvP_le_globals`](../../GaudisCrypt/Logic/GlobalsFootprint.lean#L166)
connects the two by proving that a module touches only its globals. This port
keeps that theorem, the semantics of modules and procedures, and the proof rules
unchanged.

## Framework changes

**[Module syntax](../../GaudisCrypt/Syntax/ModuleSyntax.lean).** A module with
an explicit `procmod` result can return its one procedure directly. This lets a
wrapper such as `DRestr` satisfy the same procedure interface as the distinguisher
it wraps. The elaborator requires exactly one procedure and no module variables
for this form. Inferred records still retain their variables. When a functor
calls another functor, generation of `globals_subset` now follows nested
reductions and composes the proved inclusions. When normalization rearranges
a set, the elaborator tries to prove equality by membership first. This avoids
unfolding whole modules during a failed reflexivity check.

**[Lemma applications](../../GaudisCrypt/Logic/ECModuleBinders.lean).**
The syntax `L(M)` now supplies the theory arguments that ordinary application
would supply to a cloned lemma. For module restrictions it first looks for a
matching local hypothesis at reducible transparency, then uses the restriction
solver before general instance search. This avoids evaluating long unions of
variable names just to compare two declarations.

**[Theory cloning](../../GaudisCrypt/Syntax/Theory.lean#L1012).**
Each `clone` command indexes its aliases by the original declaration name.
Rewriting a constant application now needs one lookup followed by the same
argument checks. The persistent registry and declaration order are unchanged.
The [SHA-3 benchmark](TacticReview.md#2026-12-24--clone-lookup-experiment)
measured a 22-second saving across the 40 targets.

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

The [switching proof](../../GaudisCrypt/Lib/EC/Strong_RP_RF.lean) changes its
caller interface. `Conclusion` and `Conclusion_of_region` use a finite set of
variable names for the region and `Module.Declared` for oracle restrictions.
Callers supply the corresponding inclusion and disjointness proofs. The
probability bound is unchanged. [Exception E14](Exceptions.md#e14--losslessness-for-a-wrapper-around-a-declared-module)
explains why a wrapper may supply a larger set than the globals of its reduced
expression.

## Verification

All 40 SHA-3 targets imported by `GaudisCrypt.lean` and nine regression targets
built. Lean reported only `propext`, `Classical.choice`, and `Quot.sound` for
29 checked results, including the final security theorems. Lean also confirmed
that the elaborator generated both `Gcol.globals_eq` and `G2.globals_eq`.
