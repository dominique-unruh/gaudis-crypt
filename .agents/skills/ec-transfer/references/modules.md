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

In a Lean `section`, write `declare module D <: ADV {-A.O.c, -B.O.c}` as in [OracleAccess.lean](OracleAccess.lean). Each exclusion names the state the adversary must avoid. The same choices apply to `ec_region`.

| What is in scope | Example | Excluded state |
| --- | --- | --- |
| A value of module type, including a module parameter | `-D` | The module's globals |
| A global variable | `-A.O.c` | That single slot |
| A named `Finset VariableName` | `-gameVars` | Precisely the listed region |

A namespace or a definition still waiting for an ordinary Lean parameter does not give a module value. For example, `tests/Logic/ECModuleTacticsTest.lean` rejects `-Twice` and uses `seenRegion` for the intended global. When migrating, identify the state the source excludes, list the slots explicitly or group them once with `ec_region`, then check a caller across the import boundary. For a larger example see `Instance.gameVars` in `GaudisCrypt/Examples/BR93.lean`.

Use a quantified binder such as `∀ (F <: Oracle {-D}), …` when the source quantifies a module inside the lemma. Use `variable (D_ll : …)` for an assumed property and `include D_ll in` only where the proof needs it.

Source-local modules and clones can be fresh by scope. Identify the corresponding globals when declaring the enclosing adversary. Check whether a restriction refers to a module, a module variable or a whole region. A new exclusion changes the domain of the theorem. Document the source freshness fact that warrants it.

Apply a lemma with module binders as `L(M₁, M₂) args`. The binder elaborator supplies theory arguments, checks restrictions and resolves module views. To witness an existential module binder use `ec_exists_module (SimSetSize Simulator)`, then prove the remaining property, splitting a conjunction with `constructor` if needed.

### 2. Which globals must the wrapper cover?

Use `={glob D}` for equality on D's globals. Use the existing Gaudí definition even if EasyCrypt accounts for an unused functor argument differently. Reduction can discard an argument. An upper bound on the globals of an application does not establish that the application uses every global of its argument.

Start with a direct exclusion such as `∀ (F <: Oracle {-D}), …`. At each application inspect what the oracle must avoid in the proof being reused. For instance, an oracle avoiding `Wrap(D)` may still write a variable of `D` that the wrapper ignores. A losslessness proof for oracles avoiding `D` alone cannot justify that call.

**Use an explicit extra exclusion when needed.** The following pattern uses the names of [OracleAccess.lean](OracleAccess.lean) and requires `import GaudisCrypt.Logic.ECModuleTactics` for `ec_region`.

```lean
noncomputable abbrev gameVars : Finset VariableName := by
  ec_region A.O.c, B.O.c

section
variable (D : ADV) [Module.Declared D gameVars]
variable (Z : Module.Varset) [Module.Declared Z gameVars]
variable (D_ll : ∀ (O <: Oracle {-D, -Z}), islossless O.get → islossless D(O).run)

include D_ll in
theorem run_A (h : islossless (Oracle.get A.O)) : islossless D(A.O).run :=
  D_ll(A.O) h
end
```

Here `Oracle.get A.O` projects the procedure from the record, exactly as the binder of `D_ll` does. The generated procedure `A.O.get` can print identically while requiring a separate rewrite.

1. Name the game variables once. Declare both `D` and `Z` against that set when the game needs both exclusions. `Z` may overlap `D`. The two declarations do not imply that they are disjoint from each other.
2. On each relevant oracle binder, list exactly the state it must avoid. `{-D, -Z}` excludes the union. Keep `={glob D}` in the invariant when the proof only needs equality on `D`. Adding `Z` to an exclusion leaves the meaning of `glob D` unchanged.
3. Pass the set as an ordinary module argument. Use `Module.varset (by ec_region D, Z, C)` to combine the original adversary, inherited exclusions and counter. A module's `.vars` field alone can omit external state accessed by its procedures. `ec_region` accepts the same typed inputs as `declare module`.
4. At an up-to-bad call, use `equiv_call (_ : bad, I) (lossless := D_ll)` if the hypothesis has extra exclusions. The tactic checks each oracle binder on both sides. Omitting `lossless` generates the usual obligation against the adversary's own globals.
5. Where the public theorem needs only `{-D}`, apply the intermediate result with `Module.varset ∅`. Check this application before porting later games. Requiring clients to avoid additional state could change the theorem.

The [SHA-3 wrapper application](https://github.com/dfirsov/fm-sha3/blob/main/SHA3/SmartCounter/Gconcl_list.lean) and [public specialization](https://github.com/dfirsov/fm-sha3/blob/main/SHA3/SHA3Indiff.lean) illustrate steps 3 and 5.

```lean
-- Inside Gconcl_list.concl
have hll := A_lossless D Z D_lossless
have := Gconcl.Real_Ideal(A(D), (Module.varset (by ec_region D, Z, C)))
  (fun F _ P _ => hll(F, P)) m

-- Inside SHA3Indiff.SHA3Indiff
exact security(Dist, (Module.varset ∅)) (fun F _ P _ => h(F, P)) m
```

**Migrating an old port.** Replace an implicit bound `R` on `D` with the explicit extra module above when the proof only uses the combined exclusion. To reproduce a previous bound, pass `Module.varset R` and prove `globalsOfModule D ⊆ R`. The union then equals `R`. If the theorem needs an inclusion or disjointness fact about a particular set independently, state that fact directly. See the [comparison of encodings](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/ExplicitRestrictions.md).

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
- Test a wrapper that ignores its argument. An oracle writing an excluded counter must fail the call check. Verify the empty specialization as well. See `tests/Logic/ECCallsTest.lean` and `tests/Logic/ECModuleBindersTest.lean`.
- Keep a positive and a negative check for a singleton region. A module with a different set of globals must fail the equality test.
- Compare `tests/Logic/ECProcInvTest.lean`, `tests/Logic/ECModuleTacticsTest.lean` and `tests/Logic/ECTransTest.lean`. The examples in `SHA3/Sponge.lean` and `SHA3/SHA3Indiff.lean` show both the abstract promise and its concrete discharge.
