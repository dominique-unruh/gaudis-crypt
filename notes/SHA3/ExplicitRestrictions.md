# Explicit oracle restrictions in SHA-3

Gaudí uses `Module.Varset` for additional oracle exclusions. The comparison
below records the experiment against `c8be13d` that led to this choice.

Write `{-D, -Z}` on the oracles, supply the additional state at a wrapper and
use the empty set at the public boundary. Name each long list of game variables
once and reuse it for both declarations.

## What the restriction means

A wrapper `A(D)` might never use a variable owned by `D`. An oracle avoiding
`A(D)` may still write that variable. If we want to use a hypothesis for oracles
avoiding `D`, we must ensure that the oracle also avoids `D`. The caller can do
that by instantiating the extra set with `D`'s globals.

The old `with glob R` declaration has been removed. It introduced an upper
bound on the globals of `D` and required that bound to avoid the game state.
The exclusion `{-D}` itself always meant the globals of `D`. Only `{-R}`
excluded the upper bound. An earlier up-to-bad tactic could also select
that bound implicitly.

Now give the extra exclusion as a separate module argument. At a call with
a nondefault losslessness premise, name the proof explicitly.

```lean
equiv_call (_ : max_size < §C.c, ={glob P, glob CO, glob C})
  (lossless := D_ll)
```

The tactic reads the exclusions separately from each oracle binder of `D_ll`
and checks both concrete sides. Omitting the argument generates the usual
losslessness goal against the adversary's own globals. The invariant and
the abstract call rule stay the same.

## Choosing the type of Z

All three versions passed the same 21 linked proofs extracted from SHA-3.
The five outer axiom checks passed in each version. All use the same named
sets of game variables so the repetition in the literal port does not affect the
comparison. There are ten declarations of `Z`. In addition to passing it along
unchanged, callers construct nine arguments. Three protect a single adversary,
four combine several modules and two choose the empty set.

| Type of Z | Single adversary | Several modules | Empty set |
| --- | --- | --- | --- |
| `Module.Varset` | `Module.varset (by ec_region A)` | `Module.varset (by ec_region D, Z, C)` | `Module.varset ∅` |
| `moduletype NoProcs {}` | `NoProcs.mk {vars := Module.varset (by ec_region A)}` | Same constructor around the combined set | `NoProcs.mk {}` |
| `{T : Type 1} [IsModule T]` | `A` | `Module.pair (Module.pair D Z) C` | `Module.varset ∅` |

**Empty interface.** Lean accepts `NoProcs = Module.Varset` by reflexivity.
There is still a difference at a call site. Gaudí can give a concrete module
a [structural view](../../GaudisCrypt/Syntax/ModuleApplicationSyntax.lean) by
retaining its own declared variables and the selected procedures. An empty
interface selects no procedures. In [ECCallsTest](../../GaudisCrypt/Logic/ECCallsTest.lean),
`Inc.get` writes the external counter `cCount`. I checked that `Inc` has the
singleton global set containing that counter, while its empty view has no globals.
The explicit construction in the table preserves the counter. This example also
shows why passing a module's `.vars` field directly can be wrong.

```lean
-- In namespace GaudisCrypt.ECCallsTest
moduletype NoProcs {}
example : NoProcs = Module.Varset := rfl
example : globalsOfModule Inc = {cCount.var} := Inc.globals_eq
example : globalsOfModule (NoProcs.mk {vars := Inc.vars}) = ∅ := by
  simp only [NoProcs.mk_globals, Inc.vars, globalsOfModule_varset]
```

**Generic module.** The three single-adversary applications are attractive.
With today's [module application elaborator](../../GaudisCrypt/Logic/ECModuleBinders.lean),
`lemma(D, Z)` tried to resolve `IsModule` while the type of `Z` was still
unknown. Ordinary Lean application inferred the type, but lost automatic
discharge of several restrictions. The four combined arguments also needed
`globalsOfModule_pair` simplifications.

I also moved the instance after its argument, which lets the first module use
the usual notation.

```lean
variable {T : Type 1} (Z : T) [IsModule T] [hZ : Module.Declared Z gameVars]
-- At a call site
refine SHA3Indiff.security(DSetSize(DPre(A))) A (hZ := by fp_disjoint) ?_ m
```

This worked, including at the single-adversary applications. Removing the
explicit `hZ` from all 12 calls written this way caused instance synthesis
to fail at 10 of them. Two additional clone applications used explicit
parameters in every version of the extracted test and are outside that count.

**Varset.** The integrated proof uses the existing `lemma(D, Z)` notation for
all nine arguments. The tactic now handles the seven simplifications that
previously appeared in the proof scripts.

## Sharing the game restrictions

Both the adversary and the additional state must avoid the same game variables.
[SLCommon.lean](../../GaudisCrypt/Examples/SHA3/SmartCounter/SLCommon.lean)
defines the set once. The existing `ec_region` tactic interprets the names
using the same rules as `declare module`.

```lean
noncomputable abbrev counterGameVars : Finset VariableName := by
  ec_region C, P, CO

variable (D : DISTINGUISHER) [Module.Declared D (counterGameVars P CO)]
variable (Z : Module.Varset) [Module.Declared Z (counterGameVars P CO)]
variable (D_ll : ∀ (F <: DFUNCTIONALITY {-D, -Z}), ∀ (P <: DPRIMITIVE {-D, -Z}),
  islossless P.f → islossless P.fi → islossless F.f → islossless D(F, P).distinguish)
```

Ten pairs of declarations and four other declarations now use nine named
sets. Across these declarations 478 occurrences of excluded names became
165. The ten edited SHA-3 files are 89 lines shorter than the first explicit
version and 25 lines shorter than `c8be13d`. These counts exclude the two
files containing the older transfer argument, since removed.

In [Gconcl_list.concl](../../GaudisCrypt/Examples/SHA3/SmartCounter/Gconcl_list.lean),
the caller protects the state of `D`, the caller's own exclusions `Z`, and the counter `C`.

```lean
have hll := A_lossless D Z D_lossless
have := Gconcl.Real_Ideal(A(D), (Module.varset (by ec_region D, Z, C)))
  (fun F _ P _ => hll(F, P)) m
```

[The restriction solver](../../GaudisCrypt/Logic/Restriction.lean) first tries
the original set before rewriting it. To prove
`B ⊆ S`, it can now use a proof of `S = S′` and continue with `B ⊆ S′`.
This covers both variable sets and module products. A bound `S ⊆ S′` alone
would give no such inference. The [regression tests](../../GaudisCrypt/Logic/ECModuleBindersTest.lean)
include a functor whose argument may be ignored.

An earlier test passed a finite set directly with a disjointness hypothesis
in 21 extracted SHA-3 proofs and in BR93. The integrated
[BR93 proof](../../GaudisCrypt/Examples/BR93.lean) uses the same `Module.Varset`
convention as SHA-3. It supplies `A_a2_ll` at the up-to-bad call and passes the
original adversary's globals when applying the cloned reduction to `A_CPA(A)`.

```lean
refine Instance.Reduction(A_CPA(A), (Module.varset (by ec_region A))) ?_ ?_ m
```

## Scope of the equivalence

If `R` contains the globals of `X`, setting `Z = R` gives exactly the same union.
Conversely, if `X` and `Z` each avoid the game state, their union is a valid
upper bound. This applies to any property of the **combined** set. It gives
no inclusion from the globals of a wrapper back to the globals of its argument.

The [shared switching theorem](../../GaudisCrypt/Lib/EC/Strong_RP_RF.lean)
uses `{-Dist, -Z}` and takes `Z` as an ordinary module argument. Its lower-level
`Conclusion_of_region` still takes an explicit set, an inclusion and a disjointness
proof. In [ConcreteF.lean](../../GaudisCrypt/Examples/SHA3/SmartCounter/ConcreteF.lean),
`Real_Concrete` supplies the extra state in the same way as other wrappers.

```lean
have := Switching.Conclusion(D'.distinguish(D),
  (Module.varset (by ec_region D, Z, C.c, C.queries, Redo.prefixes))) m ?D'_ll
```

<details>
<summary>Lean check of the two encodings</summary>

```lean
import GaudisCrypt.Logic.DeclareModule
open GaudisCrypt

theorem explicitRegions {M : Type 1} [IsModule M] (X : M)
    (game : Finset VariableName) (P : Finset VariableName → Prop) :
    (∀ R, globalsOfModule X ⊆ R → Disjoint R game → P R) ↔
    (Module.Declared X game → ∀ Z : Module.Varset,
      Module.Declared Z game → P (globalsOfModule X ∪ globalsOfModule Z)) := by
  constructor
  · intro h hX Z hZ
    exact h _ Finset.subset_union_left (Finset.disjoint_union_left.mpr ⟨hX.restr, hZ.restr⟩)
  · intro h R hXR hR
    have hX : Module.Declared X game := ⟨Disjoint.mono_left hXR hR⟩
    have hZ : Module.Declared (Module.varset R) game := ⟨by
      simpa only [globalsOfModule_varset] using hR⟩
    simpa only [globalsOfModule_varset, Finset.union_eq_right.mpr hXR] using h hX _ hZ

#print axioms explicitRegions
```

</details>

## Verification

These figures describe the initial migration at `7f106d7`, before removal of the old declaration.

- All 40 SHA-3 targets built. The complete `lake build GaudisCrypt` passed
  (3,291 jobs), including BR93, Pedersen, the module application tests and
  the up-to-bad call tests.
- I compared 16,753 non-private, non-internal theorem types in 12 SHA-3
  modules with the first explicit version. Of these, 16,689 were identical.
  Lean's kernel accepted the remaining 64 proofs at the old types. For generated
  statements that refer to private simplification proofs, I loaded the old
  helpers under fresh names and checked their proofs as well.
- Against `c8be13d`, 21 selected statements still work directly, including
  the outer results. Lean recovered the 16 earlier intermediate statements
  by specializing `Z` to the empty module.
- All 38 axiom checks, including the shared switching theorem, reported only
  `propext`, `Classical.choice` and `Quot.sound`. Importing the SHA-3 results
  alone brought in neither the generic transfer theorem nor the SHA-3 helper.

### Timing

Both versions rebuilt the same 30 SHA-3 modules using six Lean threads.
The table sums Lake's reported times per module. Some compilations overlapped.

| Modules | First explicit version | Shared sets and solver change |
| --- | ---: | ---: |
| Seven SmartCounter files | 1,281 s | 1,286 s |
| `SHA3OSecurity` | 314 s | 357 s |
| Other 22 files | 615 s | 604 s |
| Total | 2,210 s | 2,247 s |

The sum rose by 1.7%. The first explicit version took 28m58s wall time. The
new run used several Lake invocations after correcting an import in `SLCommon`.
Different scheduling and machine load limit the comparison. A single run
cannot establish whether the slower `SHA3OSecurity` time is repeatable.
