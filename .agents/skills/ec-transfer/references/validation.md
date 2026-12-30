# Verify a port and investigate failures

## Start with a reproducible check

Run the sample and framework checks from the Gaudí root. Run the port's own build and theorem checks from its package root. Read `lean-toolchain`, `lakefile.toml`, the target's imports and its nearest tests. Use the project's configured versions. Keep scratch files outside the source tree. Run one Lake build for targets with shared dependencies. Concurrent builds or direct Lean checks while Lake replaces imports can cause transient missing object files.

The paired example provides a small check of the toolchain. These commands assume the project's dependencies are available. The EasyCrypt check requires EasyCrypt on the path.

```sh
sample=.agents/skills/ec-transfer/references/OracleAccess
easycrypt compile -no-eco "$sample.ec"
lake build GaudisCrypt.Syntax.Theory GaudisCrypt.Syntax.Syntax GaudisCrypt.Syntax.PrSyntax \
  GaudisCrypt.Logic.ECModuleAgreement GaudisCrypt.Logic.ECProcInv \
  GaudisCrypt.Logic.ECAutoStrict GaudisCrypt.Logic.ECProgress GaudisCrypt.Logic.PrTactics
lake env lean "$sample.lean"
```

Compare [the source](OracleAccess.ec) with [the port](OracleAccess.lean). The essential correspondence is `Adv.run` with `{O.get}` to `onlyGet`, the explicit side condition `check_get` at the final use, and one `get` judgment in `switch_get`. The two executable files can be run independently. Successful checks establish each proof in its own system. Read the statements to establish the correspondence.

For a new project replay the upstream commands for its own revision and search paths. When the source tactic's behavior is unclear, use a small source file with opaque types, tests and predicates. In an EasyCrypt environment that supports it, use `pragma Goals:printall.` in the CLI and inspect the goals immediately after the tactic. Compare bullet order, cut positions, side conditions and frame with Lean. For instance, an EC declaration that initializes three locals can account for three statements.

## Check a file and its clients

From Gaudí, run `python3 scripts/check_tactics.py path/to/Port.lean` to catch alternate spellings before building. With no arguments the script scans the library, examples and transfer examples. It checks source conventions. Lean verifies the judgment and the proof.

Use `lake build <module>` for the actual target and its imports. For rapid iteration, `lake env lean -Dbackward.isDefEq.respectTransparency.types=false path/to/File.lean` checks a source file against **already built** dependencies. The flag matches Gaudí's type transparency setting on Lean 4.37.1. Direct Lean checks do not rebuild changed imports or automatically inherit the package's Lean options. If you extract a lemma into a scratch file, import the last built prerequisites, preserve the section variables and local instances, and avoid shadowing the very theorem being proved.

For a long proof, isolate the first failing branch. Retain the same hypotheses, notation, options and preceding steps. Check that the isolated goal matches the source file's goal. Reintegrate the fix and rebuild the complete declaration. Keep temporary admissions and debugging commands out of the port.

Run the framework checks from the Gaudí repository.

```sh
lake build tests.Syntax.TheoryTest tests.Logic.ECModuleTacticsTest tests.Logic.ECProcInvTest \
  tests.Logic.ECTransTest GaudisCrypt.Examples.BR93 GaudisCrypt.Examples.Pedersen
```

When a tactic changes, include unaffected callers and both successful and failing cases. Tests using `#guard_msgs` may intentionally expose incomplete goals. Inspect changed output before updating an expectation. For shared automation, run all tests with `lake test` and build the whole example set with `lake build` (which does not include the tests). For the SHA-3 port, run the following in [fm-sha3](https://github.com/dfirsov/fm-sha3). Its manifest pins Gaudí. When testing a framework change, check that the dependency points to the revision under test.

```sh
lake build SHA3.MainTheorem SHA3.SHA3Security SHA3.SHA3OSecurity
lake build
lake env lean scripts/CheckAxioms.lean
```

The axiom check covers a named list of results. Extend it when adding a public result. The [SymCrypt bridge](https://github.com/dfirsov/fm-sha3/blob/main/symcrypt/README.md) has its own Lake package and verification commands. Run those separately when the change affects the bridge or its dependencies.

Cross-check the set against the project directory and declaration map. Transitive imports, scratch files, omitted files and additional implementation targets can change the counts. Select the corresponding project prefix for another development.

## Compare statements and assumptions

Create a scratch file importing the public entry points. For example, after building the SHA-3 targets use

```lean
import SHA3.MainTheorem
import SHA3.SHA3Security
open GaudisCrypt.SHA3
#check @MainTheorem.SHA3Indiff
#check @SHA3Security.Preimage.Sponge_preimage_resistant
#print axioms MainTheorem.SHA3Indiff
#print axioms SHA3Security.Preimage.Sponge_preimage_resistant
```

Save the output at the comparison revision and again after migration. Keep the toolchain and pretty-printer settings fixed. A textual diff is useful for triage. If a changed presentation is supposed to be definitionally equal, test the actual new theorem against the expected type in a separate `example`. Avoid proving that wrapper by the very assumption being checked.

| Compare | Common silent discrepancy |
| --- | --- |
| Quantifiers and instances | Extra section variables, hidden `Inhabited`, `Countable` or uninstantiated parameter packages |
| Adversaries and wrappers | Larger exclusion set, narrower allowed procedure list, stronger losslessness premise, different shared state |
| Program and experiment | Lost initialization, a new abort, an extra query, a different event, input pair in the wrong order |
| Algebraic expression | A missing absolute value, reversed inequality, floor division in a real bound, cast of a negative integer to a natural |
| Public concrete theorem | A purported instantiation that still requires the original laws as a class parameter |

`#print axioms` reports global logical dependencies. Investigate `sorryAx`, custom axioms and unexpected trust assumptions. Ordinary Lean results may use `propext`, `Classical.choice` and `Quot.sound`. The output cannot tell you whether explicit hypotheses or a class of parameters are satisfiable. Check them in the theorem type and at a real application.

Review source coverage and proof hygiene. Adapt these searches to the target directory.

```sh
rg -n '\b(sorry|admit|axiom|unsafe|trace_state)\b' SHA3 -g '*.lean'
rg -n 'localVarLens|Lens\.|fp_disjoint|varsFootprint|procedureDenotation|prhlStmt|\.mk_simp' \
  SHA3 -g '*.lean'
git diff --check
```

Treat hits as leads. Distinguish source comments, intentionally negative tests, implementation bridges and framework lemmas from ordinary game proofs. In `fm-sha3`, `python3 scripts/ec_fidelity.py` and `--list raw`, `--list den`, `--list fp`, `--list unmatched` use the SHA-3 mapping. The script is a project-specific heuristic. A renamed or nested declaration can appear unmatched. Verify coverage by qualified name before assigning a status.

## Localize a slowdown

1. Measure the same target set with the same dependencies already built. Record the revision, machine load when relevant, parallelism, cache state, rebuilt modules and wall time. Compare per-module timings as well as total elapsed time. A cached no-op run is a cache check.
2. Run `/usr/bin/time -p lake build <targets>` if available. For one file with built imports use `lake env lean -Dbackward.isDefEq.respectTransparency.types=false -Dprofiler=true -Dprofiler.threshold=1000 path/to/File.lean`. Trace individual commands with `-Dtrace.profiler=true -Dtrace.profiler.threshold=500`. A waiting command can include time spent on earlier asynchronous proofs.
3. Isolate the declaration using a local `set_option profiler true in`. For a heartbeat experiment, account for asynchronous elaboration. Keep expensive reporting local. Do not compare a traced run with a normal wall-clock baseline.
4. Identify the first expensive tactic or generated declaration. Make one change and remeasure. If a nested timeout occurs in `simp` or `inline`, inspect the preceding work before increasing the declaration budget.
5. Keep a necessary `set_option maxHeartbeats N in` local and explain the heavy proof. Treat a repeated cost across many files as a candidate for a separately tested automation change.

| Profile observation | First experiment |
| --- | --- |
| `sim` expands nested branches | Use an explicit `stmt_if`, call lemma or `equiv_seq` at the branch boundary |
| Inlined code drags a large invariant through every path | Inline only the relevant calls, or use consequence to reduce the required postcondition in that branch |
| Instance search dominates a call | Check the module type, clone identity, section binders and duplicate coercions. Use the lemma's module binder form |
| Slow proof following a clone or local syntax command | Inspect command timings and preceding asynchronous work. Declare shared local tactic syntax before large proofs once its dependencies are available |
| Repeated failed simplification | Narrow the rewrite set, expose the intended operator once, and check if `sp` or `wp` is actually changing the program |

## Finish a milestone

Report the exact targets checked, source replay status, any admitted or missing source obligations, material differences from the source theorem, remaining assumptions, and timing methodology. Keep the comparison artifacts reproducible. If the task is a review, distinguish a proof that builds from a claim that has been audited against the intended source.
