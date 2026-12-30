# Plan and maintain a large port

## Establish the source

Record the EasyCrypt repository and revision, the entry points to prove, the source search paths, and any local extensions or generated files. Read the upstream build or test configuration to identify which files are checked together. Reuse an existing checkout when possible. Keep external source trees outside the target project unless the project vendors them.

For a first inventory, run these queries from the source tree.

```sh
git rev-parse HEAD
rg --files -g '*.ec' -g '*.eca' | sort
rg -n '^\s*((from\s+\S+\s+)?require|import|export|clone|realize|include)\b' -g '*.ec' -g '*.eca'
rg -n '^\s*((local|abstract|declare)\s+)*(theory|section|module|type|op|pred|axiom|lemma|equiv|hoare|phoare)\b' -g '*.ec' -g '*.eca'
```

These queries find candidates. Read multiline declarations, nested theories, comments, implicit imports and clone bodies in context. Record which files are generated or external and which source goals are admitted or assumed. If the matching EasyCrypt setup is available, check the selected upstream targets there. Otherwise report the source comparison as a reading of the text. Do not equate that with replaying the source proofs.

## Make the dependency graph usable

Start from each requested conclusion and work backwards. Track four kinds of dependencies.

| Edge | Record | Typical ordering consequence |
| --- | --- | --- |
| File or theory import | Fully qualified name, exported names and any shadowing | Build shared data operations and interfaces first |
| Clone | Parent, substitutions, retained assumptions, realization obligations, state identity | Test two clients of the same theory before translating the largest one |
| Game application | Expected result type, called entry point, state the caller and callee share | Check a concrete call before fixing the interface |
| Proof application | Required lemma, section variables, adversary restrictions, events and bound | Test how a downstream lemma instantiates a wrapper |

Keep the source-to-Lean path convention predictable. For a separate package, follow [fm-sha3's Lake configuration](https://github.com/dfirsov/fm-sha3/blob/main/lakefile.toml). Pin the Gaudí revision and commit the manifest. Match its `lean-toolchain` and the `backward.isDefEq.respectTransparency.types = false` setting under `[leanOptions]`. Put `<Project>/<File>.lean` under the package's own library root and import it as `<Project>.<File>`. A declaration can still use the namespace `GaudisCrypt.<Project>.<File>`. Check that a second file can import a module, name its globals in a restriction and apply a theorem.

For an in-tree example use `GaudisCrypt/Examples/<Project>/<File>.lean` and add it to the appropriate import list. Put reusable standard-library counterparts in the established library only when the change is in scope. Inspect `GaudisCrypt/Lib/EC` before reimplementing an operation. Avoid a dependency from a generic library back into an example.

Preserve source declaration order within each file where dependencies permit. Hoist shared facts out of a section when later sections reuse them. Give repeated local names distinct namespaces. For a cycle, separate common definitions from applications and inspect the resulting parameters for accidental generalization. Keep the public theorem reachable under the chosen source name.

For a representative graph see [SHA-3 dependencies](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/Dependencies.md). The path from `SLCommon` through the counter games feeds `BlockSponge`. Independent generic security theories can be checked before either top-level application. The two paths meet at statements whose interfaces must agree.

## Track coverage and deviations

Keep a reviewable map beside the project notes. For a small port the same information can live in the file header. Use qualified names and the source revision so that line numbers remain useful after reordering.

| Source path and location | Kind and qualified name | Lean module and name | State | Evidence or exception |
| --- | --- | --- | --- | --- |
| `proof/smart_counter/Gext.eca`, line 702 | lemma `Real_G2` | `SHA3.SmartCounter.Gext`, `GaudisCrypt.SHA3.Gext.Real_G2` | checked | Both events use `pr_rewrite` with the library equality |

Distinguish mapped, statement checked, proof checked, checked at a client, deferred, and intentionally omitted. Choose states that match the actual project. Count source declarations once even if they map to multiple Lean declarations. Mark reused library results by name. Give a reason and a replacement for any merged or omitted declaration. Count Lean-only helpers separately.

For a change in meaning, record the source obligation, Lean obligation, direction of implication, justification, affected callers and a test. Examples include an additional nonemptiness assumption, a stronger freshness restriction, a changed distribution support or a different bound for zero queries. Record whether the difference is mathematical, a representation choice, or a proof-engineering workaround. The [mapping](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/Mapping.md) and [exception register](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/Exceptions.md) illustrate separate records for coverage and reasoning.

## Deliver in checked increments

1. **Interface slice.** Translate a theory, a concrete module and one consumer. Include a difficult feature early, such as a same-type clone, a local module with mutable state, or an adversary with two entry points. Check the client with the intended hypotheses.
2. **Reusable facts.** Translate shared data lemmas, distribution facts and call specifications. Keep pure mathematics separate from game judgments. A property proved by several source scripts can often be shared under one public name.
3. **Games.** Translate each program literally enough to compare the ordered calls, sample sites, tests and state changes. Check one hop at a time. Avoid changing both the representation and the proof path in the same experiment.
4. **Composition.** Reconstruct the source calculation in order, then instantiate the reduction with actual wrappers. Check the full probability expression after the substitutions. Test the final theorems under concrete parameter packages where intended.
5. **Maintenance.** Update imports and documentation together. Check the actual downstream targets rather than assuming a project umbrella imports all new files. Run the [validation procedure](validation.md).

When resuming across sessions, record the last checked revision, working changes, exact target command, last successful client, first divergent goal, outstanding logical decisions and the next dependency. Keep the project map independent of temporary paths, session IDs and private scratch files.

## Migrating an older port

Find the first game, assumption or invariant that differs. Test the source-shaped statement against the existing modules before editing a proof. Common causes of long scripts are an extra wrapper call in place of a procedure alias, a tuple whose components were modeled as separate arguments, and an oracle type exposing more procedures than the source allows.

When replacing an interface, compile one alternative under a fresh namespace or in scratch, compare the public types and prove a representative caller. Migrate dependent files in import order. Remove duplicate definitions and stale comments once the clients build. Preserve source-specific deviations in the project notes so the general skill stays usable across developments.
