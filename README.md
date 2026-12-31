# Gaudí's Crypt

We are developing a framework for cryptographic proofs in Lean.

## Build

With elan installed, run `lake exe cache get` and `lake build`. The project
uses Lean, Mathlib and doc-gen4 v4.37.1. The default build includes the framework
and examples such as BR93, Pedersen and Jasmin. Run the tests in `tests/` with `lake test`.

The [SHA-3 development](https://github.com/dfirsov/fm-sha3) builds as a separate
Lean package with a pinned Gaudí dependency. It includes the EasyCrypt port
and the Jasmin Keccak implementation proofs. The [SymCrypt Rust proofs](https://github.com/dfirsov/fm-sha3/tree/main/symcrypt)
use the same Lean 4.37.1 toolchain in a separate Lake package. Building Gaudí
requires neither Aeneas nor SymCrypt.

Gaudí uses a compatibility setting for rewriting under dependent lenses
and kernels. To use the same setting in a downstream package, add
`backward.isDefEq.respectTransparency.types = false` under `[leanOptions]` in
`lakefile.toml`. For a standalone check, use
`lake env lean -Dbackward.isDefEq.respectTransparency.types=false File.lean`.

The [archived module calculus](notes/Attic/TypedModules.lean) depends on
Metatheory-Unruh and is outside the build. To build it, use
[Gaudí 98ff6bf](https://github.com/dominique-unruh/gaudis-crypt/tree/98ff6bf767f76813659c80beadb215a80d6e876d).

## Library

The [library guide](GaudisCrypt/Lib/README.md) lists the random-oracle and
hashed one-time pad theories, their assumptions, and checked examples of
cloning and applying them.

## Porting proofs

For an EasyCrypt port, start with the [transfer guide](.agents/skills/ec-transfer/SKILL.md).
It covers single lemmas and multi-file developments, with a [tactic index](.agents/skills/ec-transfer/references/tactics.md)
and an example in [EasyCrypt](.agents/skills/ec-transfer/references/OracleAccess.ec)
and [Lean](.agents/skills/ec-transfer/references/OracleAccess.lean).
The [SHA-3 notes](https://github.com/dfirsov/fm-sha3/blob/main/notes/SHA3/README.md) show how the approach scales to a larger proof.

In case of questions, do not hesitate to contact us (Dominique Unruh, Denis Firsov).

The project is named after the **crypt** of Gaudí's Church of Colònia Güell, known for its **lean**ing pillars.
