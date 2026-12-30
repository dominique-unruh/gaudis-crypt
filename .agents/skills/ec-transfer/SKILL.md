---
name: ec-transfer
description: Port EasyCrypt .ec and .eca theories, modules, game-based security proofs and probability bounds to Gaudí in Lean 4. Use for a single lemma, a multi-file development, migration of an older GaudisCrypt port, or a fidelity review against EasyCrypt.
---

# Transfer EasyCrypt developments to Gaudí

Start from the source theorem and its applications. Preserve the games, admissible adversaries, oracle access, hypotheses, events and bound. Keep the sequence of game hops and their invariants recognizable. Reuse an existing proof when it expresses that argument clearly. Replace an awkward proof path when a direct translation works better.

This skill lives at `.agents/skills/ec-transfer`. Use the Gaudí checkout for framework commands and the port's own checkout for its Lake targets. Paths beginning with `GaudisCrypt/` or `tests/` are relative to Gaudí. Read only the references needed for the current stage.

## Choose a starting point

| Task | Start with | First result to check |
| --- | --- | --- |
| New development or a partially ported tree | [Project planning](references/project.md) | Source revision, dependency order, declaration map and one representative proof |
| Abstract theory, data or clone | [Theories and declarations](references/declarations.md) | One client can use the cloned theorem with the intended types and state |
| Module, wrapper, adversary or simulator | [Modules and access restrictions](references/modules.md) | One client can instantiate the interface and prove its restriction |
| Game hop or failed proof | [Proof construction](references/proofs.md) and [tactic index](references/tactics.md) | First differing goal identified and accounted for |
| Existing port or release review | [Validation](references/validation.md) | Statement comparison, assumption audit, target builds and remaining differences |

Compare [OracleAccess.ec](references/OracleAccess.ec) with [OracleAccess.lean](references/OracleAccess.lean). The port clones a theory twice, declares a restricted adversary, proves an equivalence with one oracle obligation, discharges the restriction for a concrete callback and derives equality of probabilities. Follow the [validation commands](references/validation.md#start-with-a-reproducible-check) to check both versions from the Gaudí root.

## Work in dependency order

1. **Fix the comparison point.** Identify the exact source file, revision, enclosing theory or section, imported names, clone substitutions and the target Lean declaration. For an existing port compare with the current source, including the surrounding declarations. An old Lean proof can encode assumptions that the source never made.
2. **Check the interface first.** Write the module types, globals and hypotheses. Inspect which declarations are fresh, which share state and which procedures the adversary may use. Check one concrete application across the next file boundary. A proof that only works under an unusable interface will cost more to repair after clients accumulate.
3. **Translate the statement.** Use `equiv[ … ]`, `hoare[ … ]`, `phoare[ … ]`, `Pr[ … ]` and `islossless`. Compare quantifier order, argument types, both initial memories, returned values, events and arithmetic domains before tackling the proof.
4. **Translate by proof block.** Mark the corresponding source step with a short `-- EC:` comment where it helps alignment. Preserve the reason for each `seq`, `call`, `while`, `rnd`, `swap` and transitivity step. Inspect the first divergent goal before adding automation. Prove arithmetic and data facts with ordinary Lean.
5. **Keep the proof at the game level.** Prefer named variables, regions, call specifications and invariants. When a step starts manipulating lenses, footprints, raw statements or denotations, check the module declarations and tactic choice. Reproduce recurring difficulties in a small test. Keep framework work within the scope authorized for the project. Separate a proposed change to rules, semantics, elaborators or module syntax from a tactic improvement.
6. **Check downstream use.** Build the changed file and a client. Maintain the declaration map and exceptions as you go. At a milestone, build the selected dependency closure and inspect the public theorem types and axioms. Record any unverified source steps, assumptions and unresolved gaps.

## Fidelity decisions

- Give `declare module`, quantified restrictions and `ec_region` typed module values, explicit globals or named regions. A namespace or a definition waiting for an ordinary Lean argument cannot stand in for its globals. See [restriction examples](references/modules.md#1-what-must-be-disjoint).
- Use the repository's current `glob` semantics. A global exclusion, an upper bound on a wrapper's globals and a procedure-specific oracle list express three different facts. Keep them separate.
- At a wrapper application, check which state each oracle must avoid. A wrapper may ignore its argument. When an intermediate result needs extra exclusions, use [an explicit `Z : Module.Varset`](references/modules.md#2-which-globals-must-the-wrapper-cover) and write `{-D, -Z}` on the relevant binders. Recover the direct public statement with `Module.varset ∅`.
- Make an EasyCrypt restriction explicit where Gaudí requires it. Explain its source and prove it for concrete applications. Never discard an inconvenient oracle goal by assuming a stronger restriction.
- Extra Lean hypotheses can change a result even when the displayed bound is identical. Classify each one and check whether it can be derived or discharged at a concrete instance.
- A different invariant, additional game, stronger theorem or material change in proof order deserves a short justification. For a numerical or semantic discrepancy, record both statements and settle it before claiming equivalence.
- Keep temporary probes outside the deliverable. A passing build alone does not establish coverage, realizability of assumptions or fidelity to the source.

## Repository examples

Paths starting with `SHA3/` are relative to [fm-sha3](https://github.com/dfirsov/fm-sha3). Its Lean modules use the `SHA3.` prefix and the theorem names retain the `GaudisCrypt.SHA3` namespace.

| Look for | Files |
| --- | --- |
| Small complete commitments and a reduction | `GaudisCrypt/Examples/Pedersen.lean`, `GaudisCrypt/Examples/BR93.lean` |
| Same-type clones and checks for independent state | `tests/Syntax/TheoryTest.lean` and [OracleAccess.lean](references/OracleAccess.lean) |
| Two specializations of `SHA3/IRO.lean` | `SHA3/BlockSponge.lean` (`BIRO`), `SHA3/SmartCounter/Gconcl_list.lean` (`BIRO2`) |
| Nested theories and `clone export` | `SHA3/Common.lean`, `SHA3/SmartCounter/Gext.lean` |
| Abstract oracle restrictions and their concrete proofs | `SHA3/Sponge.lean`, `SHA3/SHA3Indiff.lean` |
| A sequence of large game hops with local modules | `SHA3/SmartCounter/Handle.lean` through `SHA3/SmartCounter/Gconcl_list.lean` |
| Concrete models and specialized conclusions | `SHA3/Realization.lean`, `SHA3/MainTheorem.lean` |

For the SHA-3 development itself, [the project notes](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/README.md) identify its exact source, coverage and exceptions. Treat those decisions as examples when working on another project.
