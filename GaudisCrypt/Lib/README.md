# Using the library

The [EC theories](EC) provide the data types, distributions, modules and
proofs used by EasyCrypt ports. [Jasmin](Jasmin) supplies the word, array
and memory models for implementation proofs. For random-oracle games, use
`import GaudisCrypt.Lib.RO`. For hashed encryption, use
`import GaudisCrypt.Lib.Enc.HashedOTP`.

## Choosing a random-oracle theory

Clone one of the following theories at finite, inhabited types `X` and `Y`.
The input type needs decidable equality. Output comparisons also need
decidable equality. The pad uses addition in a commutative group on `Y`.

| Theory | Main theorems | Result |
| --- | --- | --- |
| [RO.Finite](RO/Finite.lean) | `cache_equiv`, `eq_eager_sampling` | Equal acceptance probabilities with sampling on a miss, sampling on every call, or sampling the whole table at initialization |
| [RO.CollisionResistance](RO/CollisionResistance.lean) | `cr_lazy_bound`, `cr_eager_bound` | Collision probability at most `(q + 2)(q + 1) / (2 · card Y)` |
| [RO.OneWayness](RO/OneWayness.lean) | `ow_lazy_bound`, `ow_eager_bound` | Preimage probability at most `(q + 1) / card Y + (q + 1) / card X` |
| [RO.Switching](RO/Switching.lean) | `switch_bound` | Absolute difference at most `q(q − 1) / (2 · card Y)` for the two capped oracles |
| [Enc.HashedOTP](Enc/HashedOTP.lean) | `enc_ind_secure`, `enc_eager_secure` | For any two messages, the first acceptance probability is at most the second plus `q / card X` |

For example, the following instantiation gives each module variable its own
name under `P`. The two types can have different cardinalities.

```lean
import GaudisCrypt.Lib.RO
open GaudisCrypt GaudisCrypt.EC

clone GaudisCrypt.Lib.RO.OneWayness as P with type X <- Bool, type Y <- Fin 3
open P P.G P.G.H P.G.H.R
```

See the checked [random-oracle clients](../../tests/Lib/ROTest.lean) and
[pad client](../../tests/Lib/OTPTest.lean) for concrete modules, restrictions
and lemma applications. The theories that clone `Games` expose it as `G`.
Use the variables in that same clone when writing the adversary.

## What the adversary sees

* A `Step` module runs once per round. It writes `Round.query`. The game
  calls the oracle and writes `Round.answer`. The next round can use that
  answer. The game leaves initial shared values to the starting memory.
* The collision game reads `Collision.first` and `Collision.second` after
  the rounds and makes two verification queries. The preimage game publishes
  `OW.challenge` and checks `OW.response` with one final query. Both games
  perform verification even at `q = 0`.
* The pad game publishes `Pad.ciphertext` and reads `Pad.guess` after the
  rounds. The challenger's initial hash of the key is outside the adversary's
  budget. Only adversary queries can set the private flag `Track.hit`.
* The switching theorem allows an adaptive distinguisher to call `POracle.o`.
  Both oracles count every call and stop changing the table after `q` calls.
  A lookup then returns the cached value, or the default on a miss. For
  permutation switching, use equal domain and codomain sizes. With more
  inputs than outputs, the resampler keeps the original draw on exhaustion.

## Assumptions and proof structure

The sampling equivalences and collision bounds do not require losslessness.
The preimage and pad bounds require a lossless step. Switching requires a
distinguisher that is lossless with lossless oracles. These hypotheses let
`equiv_call` complete both runs after a bad event.

Restrictions on the private variables are explicit. Lazy games exclude the
table `LRO.m`. The eager comparison also excludes both auxiliary tables of
the programmable oracle, grouped with `LRO.m` in `tables`. Collision,
preimage and switching use `Limited.count`. Preimage protects `Key.secret`
and an independent target in `Target.value`. The pad protects
`Key.secret` and `Track.hit`. The shared query, answer and response slots
remain accessible. [Agreement](RO/Agreement.lean) handles the case where
those slots are also in the adversary's globals.

## Shared code

[Games](RO/Games.lean) implements the query protocol, the first-query
programming proof and the general birthday bound. In the collision game
the table can grow by at most two entries after the adversary stops.
In the one-wayness game the final verification contributes one more
opportunity both to query the key and to match the challenge. The pad
game has no verification query.

The public results concern the probabilities of events in the module
games. The sampling equivalence compares acceptance probabilities.
Switching compares Boolean distinguishers that can only query the oracle.

The framework uses [InstantiateCommon](RO/InstantiateCommon.lean),
[Coupling](RO/Coupling.lean) and [GlobTransfer](RO/GlobTransfer.lean) to
justify abstract calls and framing. They are independent of any concrete
random oracle. See the [game proof guide](../../notes/RO/PerGamePattern.md)
for how to build on the module theories.
