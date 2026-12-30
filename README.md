# Gaudí's Crypt

We are developing a framework for cryptographic proofs in Lean.

## Build

With elan installed, run `lake exe cache get` and `lake build`. The project
uses Lean, Mathlib and doc-gen4 v4.37.1. The default build includes the framework
and examples such as BR93, Pedersen and Jasmin. Run the tests in `tests/` with `lake test`.

The [SHA-3 development](https://github.com/dfirsov/fm-sha3) builds as a separate
Lean package with a pinned Gaudí dependency. It includes the EasyCrypt port
and the Jasmin Keccak implementation proofs.

Gaudí keeps Lean 4.31's type transparency for rewriting under dependent lenses
and kernels. To use the same setting in a downstream package, add
`backward.isDefEq.respectTransparency.types = false` under `[leanOptions]` in
`lakefile.toml`. For a standalone check, use
`lake env lean -Dbackward.isDefEq.respectTransparency.types=false File.lean`.

The Rust implementation proofs and Aeneas one-time pad example live in the
separate `gaudi-symcrypt` package, pinned to Lean 4.31.0 and
[Gaudí 98ff6bf](https://github.com/dominique-unruh/gaudis-crypt/tree/98ff6bf767f76813659c80beadb215a80d6e876d).
The [archived module calculus](notes/Attic/TypedModules.lean) depends on
Metatheory-Unruh and is outside the build. Use the same historical revision to build it.

## Porting proofs

For an EasyCrypt port, start with the [transfer guide](.agents/skills/ec-transfer/SKILL.md).
It covers single lemmas and multi-file developments, with a [tactic index](.agents/skills/ec-transfer/references/tactics.md)
and an example in [EasyCrypt](.agents/skills/ec-transfer/references/OracleAccess.ec)
and [Lean](.agents/skills/ec-transfer/references/OracleAccess.lean).
The [SHA-3 notes](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/README.md) show how the approach scales to a larger proof.

In case of questions, do not hesitate to contact us (Dominique Unruh, Denis Firsov).

The project is named after the **crypt** of Gaudí's Church of Colònia Güell, known for its **lean**ing pillars.
