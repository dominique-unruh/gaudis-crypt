# Model modules and restrict adversaries

Read the declarations of both the producer and its consumer. Draw a small table with one row per entry point. Record arguments and result, mutable globals, oracle procedures the source allows, any initialization the game performs separately, and which of these obligations the caller must prove.

## Preserve interfaces and procedure identities

| Intended shape | Gaudí idiom |
| --- | --- |
| Record interface | `moduletype Oracle { proc get (x : ℤ) → ℤ; }` |
| Concrete record | `module Id : Oracle { proc get (x : ℤ) : ℤ { return $x }; }` |
| Functor with a record result | `module Wrap using (O : Oracle) : Oracle { proc get = O.get; }` |
| Type of a functor returning a record | `abbrev F := Oracle →ₘ Oracle` |
| Type of a procedure callback | `abbrev ADV := Oracle →ₘ procmod () → Bool` |
| Call on a record | `x <- call Wrap(O).get ($y);` |
| Call on a callback, as in the example | `b <- call D(O).run ();` |
| Composition of functors | `noncomputable def Twice : Oracle →ₘ Oracle := Module.comp Wrap Wrap` |

A module command builds a record, even when it declares only one procedure. Retain the record when clients use a named field. Give the result a named `moduletype` if it is part of an interface. When an API accepts a procedure callback, pass the projected field, for example `Check.run` or `RODist.distinguish`. A module and its sole procedure have different types. In a proof use the path that identifies the actual callee. A generated declaration named `Game.left.procedure` can differ from the projection `(Game.left).procedure` even if the pretty-printer displays the same text.

Use `using (O : Oracle)` for a module argument over which code is abstracted. An ordinary parameter before `using` can capture an already fixed adversary, as in `module RODist (D : T) using (O : Oracle) { … }`. Check the type after partial application. An extra wrapper procedure that calls `O.get` changes the program seen by `inline`, `seq` and `swap`. Translate a procedure alias as `proc get = O.get;`.

For a module with extra helper procedures, declare the full module and use the required view at the call site. A named module with the appropriate procedures can be passed structurally. Declare `module_subtype RF_T <: Oracle` for a reusable relation between named interfaces when needed. Check for an existing inherited coercion. Prefer a qualified clone path or a selective `export` to layers of aliases when parameter names disappear from a judgment.

## Translate the program

- Declare project state with `global_var Counter.c : ℤ` and clone-local state with `module_var` in the theory. Declare procedure locals with `var x : T;`. A local introduced in a transitivity program needs a declaration if its name also denotes a Lean constant.
- Read a variable in code with `$x`, write it with `x <- e;`, sample with `x <$ d;`, call with `x <- call M.f ($a);`, discard the result with `_ <- call M.init ();`, and finish with `return e`. In judgments use `§x` and, for relational reads, `§x{1}` or `§x{2}`.
- Inspect the parameter tuple, including `()`, at the module interface. If the signature takes one pair, preserve that pairing at calls. Give ambiguous literals an explicit type, for example `call O.get ((0 : ℤ))`. The expected argument can be a projected type that numeral elaboration cannot infer.
- Compare initialization order, number of samples, assignment versus alias, failure behavior, early exits and the final memory. Keep an option-valued result distinct from an unconditional return. An EasyCrypt module update may require writing out the new module. Compare all inherited procedures as well as the changed one.

## Separate three kinds of restriction

### 1. What must be disjoint?

In a Lean `section`, write `declare module D <: ADV {-Counter, -Log.m}`. The restriction concerns names of global variables. Use a quantified binder such as `∀ (F <: Oracle {-D}), …` when the source quantifies a module inside the lemma. Use `variable (D_ll : …)` for an assumed property and `include D_ll in` only where the proof needs it.

Source-local modules and clones can be fresh by scope. Identify the corresponding globals when declaring the enclosing adversary. Check whether a restriction refers to a module, a module variable or a whole region. A new exclusion changes the domain of the theorem. Document the source freshness fact that warrants it.

Apply a lemma with module binders as `L(M₁, M₂) args`. The binder elaborator supplies theory arguments, checks restrictions and resolves module views. To witness an existential module binder use `ec_exists_module (SimSetSize Simulator)`, then prove the remaining property, splitting a conjunction with `constructor` if needed.

### 2. Which globals must the wrapper cover?

Use `={glob D}` for equality on D's globals. Use the existing Gaudí definition even if EasyCrypt accounts for an unused functor argument differently. Reduction can discard an argument. An upper bound on the globals of an application does not establish that the application uses every global of its argument.

For losslessness, start with a direct exclusion such as `∀ (F <: Oracle {-D}), …`. When the client is a wrapper, check whether you can already discharge the premise. For instance, `SHA3Indiff.security(OD(Dist))` needs no extra region. If the proof uses the underlying adversary's losslessness for oracles avoiding its own state, use a transfer lemma for the relevant interface. The SHA-3 port has two typical applications.

```lean
have hc := concl(Neg_D(D))
  (OracleFreshness.distinguisher_lossless _ _ (Neg_D_lossless D D_lossless)) m

refine SHA3Indiff.security(DSetSize(DPre(A)))
  (OracleFreshness.distinguisher_lossless _ (by ec_region A) ?_) m
```

In the first application Lean infers the exclusion set from `Neg_D_lossless`. In the second, `ec_region A` selects the globals of `A` for the pending losslessness proof. The [SHA-3 interface lemmas](../../../../GaudisCrypt/Examples/SHA3/OracleFreshness.lean) cover three first-order interfaces. The [shared proof](../../../../GaudisCrypt/Lib/EC/OracleFreshness.lean) simulates an oracle using fresh state. Check that the premise quantifies over all lossless oracles avoiding the chosen set and allows this copy. Preserve any state shared between procedures. This argument transfers termination only.

If a theorem genuinely needs an explicit upper bound, `declare module D <: T {-C, -P} with glob R` supplies the inclusion of D's globals in `R` and disjointness of `R` from the exclusions. Pass the region immediately after the module. The tactic `ec_region` forms a union of existing regions, modules or individual globals. Check the direction of every inclusion, particularly under an implication or universal quantifier.

After a framed call, `ec_globs` expresses agreement by module. If a hypothesis names a module with exactly one global, `ec_glob (IRO : DFUNCTIONALITY) = IRO.mp at hf, hfi` checks both inclusions and rewrites the selected hypotheses. For several concrete globals use the normal tuple and value tactics.

### 3. Which oracle procedures may a particular entry point use?

The restriction is a hypothesis about the **adversary or simulator entry point**. It says that oracles agreeing on the permitted projection give equivalent results as modules. It does not certify that a syntactic reordering of calls is valid.

| Source access | Hypothesis for the abstract call | Oracle judgments |
| --- | --- | --- |
| Full oracle | No additional access hypothesis | Full list |
| Callback `D` with `{O.get}` | `Module.DependsOnlyOn D Oracle.get.utilities.accessorModule` | `get` |
| Record entry `S.query` with `{O.get}` | `Module.DependsOnlyOn (Module.comp Entries.query.utilities.accessorModule S) Oracle.get.utilities.accessorModule` | `get` |
| Record entry `S.start` with `{ }` | `Module.DependsOnlyOn (Module.comp Entries.start.utilities.accessorModule S) (Module.toUnit _)` | None for `start` |

Place the hypothesis in scope for the exact entry point. In a section, use `include onlyGet in` on the theorem. `equiv_proc (I)` and `equiv_call (_ : I)` recognize the empty and single-projection forms. A promise about `start` leaves `query` unrestricted. For a proper subset with several procedures, check current support before using a more restrictive assumption. Prove the full set of required judgments if possible or record the unsupported projection and the exact missing rule.

At a concrete application, prove the property. For example, `ec_depends [Check.run]` proves the restriction in [OracleAccess.lean](OracleAccess.lean). With nested wrappers, list the exposed callback and the functors needed to show independence, as in `ec_depends [HybridIRODist.distinguish, RaiseHybridIRO, LowerHybridIRO]`. The tactic uses the generated application equations. If it fails, trace whether an excluded field actually influences the code. A game may still call an initializer outside the restricted callback.

## Regression checks

- Remove the access hypothesis in a scratch example. Both oracle obligations should return. Add it on a sibling entry point and check the same thing.
- Pick initializers that update different counters while the permitted queries agree. Check that the proof uses only the permitted query. Try a concrete callback that uses the forbidden initializer and check that the proposed dependency proof fails.
- Keep a positive and a negative check for a singleton region. A module with a different set of globals must fail the equality test.
- Compare `GaudisCrypt/Logic/ECProcInvTest.lean`, `ECModuleTacticsTest.lean` and `ECTransTest.lean`. The examples in `SHA3/Sponge.lean` and `SHA3/SHA3Indiff.lean` show both the abstract promise and its concrete discharge.
