# Porting the EasyCrypt SHA-3 development

The security proofs follow [the EasyCrypt SHA-3 project](https://gitlab.com/easycrypt/sha3)
at `4315ef7` (2026-05-07), accompanying *Machine-Checked Proofs for Cryptographic
Standards: Indifferentiability of Sponge and Secure High-Assurance Implementations of
SHA-3* (CCS 2019). The source inventory covers 21 files from `proof/` and
`proof/smart_counter/`. The Jasmin and Rust implementation work under `Impl/` is
separate. The inventory also excludes the unused `utils/DomainSeparation.eca`.

For the general method see [Transferring EasyCrypt developments to Gaudí](../../.agents/skills/ec-transfer/SKILL.md).
It includes a small example in both languages and a tactic index. This directory
records the decisions specific to SHA-3.

## Reading the port

All file names below are relative to [the SHA-3 example](../../GaudisCrypt/Examples/SHA3).

| Question | Where to start |
| --- | --- |
| What are the indifferentiability statements at the realized parser? | [MainTheorem.lean](../../GaudisCrypt/Examples/SHA3/MainTheorem.lean) and [Realization.lean](../../GaudisCrypt/Examples/SHA3/Realization.lean) |
| How do the simulator and block sponge enter the proof? | `SHA3Indiff.lean`, `SHA3_OIndiff.lean`, `Sponge.lean` and `BlockSponge.lean` |
| Which game hops bound the bad events? | `SmartCounter/ConcreteF.lean`, `Handle.lean`, `Gcol.lean`, `Gext.lean`, `Gconcl.lean` and `Gconcl_list.lean` |
| How are preimage, second-preimage and collision resistance derived? | `SHA3Security.lean` and `SHA3OSecurity.lean`, with the generic results in `IndifRO_is_secure.lean`, `SecureRO.lean`, `SecureORO.lean` and `SecureHash.lean` |
| Where did a particular source declaration go? | [Declaration map](Mapping.md) and [dependency graph](Dependencies.md) |
| Which assumptions and proof steps differ? | [Exceptions](Exceptions.md) and the translation notes in each Lean file |
| What changed in Gaudí? | [One-page framework recap](GaudiChanges.md) and [tactic log](Tooling.md) |

The two theorems in `MainTheorem.lean` use the parser proved in `Realization.lean`.
Their numeric parameters include the rate, capacity and query budget. Distinguishers
still have explicit restrictions and losslessness premises. The separate results in
`SHA3Security` and `SHA3OSecurity` remain conditional on output encoding and
distribution packages. See [E15](Exceptions.md#e15-two-unused-axioms-on-parse-are-not-carried-over-the-parameter-classes-have-instances).

## Conventions

- **Paths and names.** `proof/X.ec` and `proof/X.eca` map to `X.lean`.
  `proof/smart_counter/` maps to `SmartCounter/`. Look up `GaudisCrypt.SHA3.<File>`
  and any nested theory or section namespace. Keep EasyCrypt names, using Lean
  escapes such as `«from»` and `«to»` when needed. Some file and namespace
  spellings differ, so use the file's actual `namespace` declaration.
- **Proof shape.** Compare the source games and event, then the sequence of
  equivalences, call and loop invariants, sampling couplings and final arithmetic.
  Short `-- EC:` comments associate proof blocks with their source. A source
  `smt` may need explicit data lemmas or a separate arithmetic proof.
- **Libraries.** `GaudisCrypt/Lib/EC` supplies the EasyCrypt-style integer and list
  operations, maps, finite sets, word operations, distributions, random oracles
  and switching theorem. In particular `size` and list indices use `ℤ`. Keep the
  source behavior for negative indices and the cast to real probabilities.
- **Theories and clones.** Cloneable theories use `theory_params` and `module_var`
  for state owned by each clone. Repeated clones at the same types can still
  have different operators and state. Project-wide parameters such as
  `SLCommon.Params` remain classes. Use the actual clone's name to disambiguate
  procedures and operators. See the [clone inventory](Dependencies.md#non-local-clones-and-nested-theories)
  for both copies of `Handle0` and their nested theories.
- **Modules.** A one-procedure module is a record. Pass its field, for example
  `RODist.distinguish(D)`, when a library expects a callback. Use procedure
  aliases for aliases in the source. A concrete module with extra helper
  procedures can be passed at a smaller interface.
- **Globals.** `declare module D <: T {-M}` excludes the variable names associated
  with `M`. A source-local clone can be fresh by scope. Here the corresponding
  exclusions appear in the declaration of `D`. Name the modules in scope directly,
  as in `{-Perm, -BlockSim, …}` in `Sponge.conclusion`. A wrapper can discard globals of its
  argument. Intermediate losslessness lemmas use
  [explicit oracle restrictions](ExplicitRestrictions.md) of the form `{-D, -Z}`.
  The adversary `D` and the additional state `Z` share a named set of game
  variables to avoid. [E14](Exceptions.md#e14--losslessness-for-a-wrapper-around-a-declared-module)
  explains why this suffices without a separate transfer proof.
- **Oracle access.** `Module.DependsOnlyOn` records a restriction on a particular
  entry point. `D_f` allows the hybrid distinguisher to query only `f`.
  `BlockSim_init` gives the simulator's initializer the empty oracle list.
  `HybridIRODist_dependsOnlyOn_f` and `SimLast_init` discharge those conditions
  for concrete modules. See [E2](Exceptions.md#e2-procedure-specific-oracle-restrictions).

## Rechecking

From the repository root, build the security results with

```sh
lake build GaudisCrypt.Examples.SHA3.MainTheorem \
  GaudisCrypt.Examples.SHA3.SHA3Security GaudisCrypt.Examples.SHA3.SHA3OSecurity
```

For all SHA-3 imports, regression targets and theorem inspection see
[validation](../../.agents/skills/ec-transfer/references/validation.md).
`scripts/ec_fidelity.py` is a syntactic report over the historical declaration
map. Its counts can include superseded entries or miss renamed declarations.

The original inventory recorded that EasyCrypt r2026.09-1-g311ba5d checked
20 of the 21 source files. It reported `InvalidGoalShape` inside `sim` at line
418 of `smart_counter/ConcreteF.eca`. That historical source run is separate
from checking the Lean development.

[Refactor.md](Refactor.md), [TacticReview.md](TacticReview.md) and
[GlobGranularity.md](GlobGranularity.md) describe earlier designs and measurements.
References there to pilot namespaces, explicit lens parameters and hand-written
footprint bounds describe intermediate versions of the port.
