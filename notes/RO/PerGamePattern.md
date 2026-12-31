# Adding a random-oracle game

Start with [CollisionResistance.lean](../../GaudisCrypt/Lib/RO/CollisionResistance.lean)
for a game with a fixed number of rounds. Use [Switching.lean](../../GaudisCrypt/Lib/RO/Switching.lean)
for a distinguisher that chooses when to call the oracle. The
[library guide](../../GaudisCrypt/Lib/README.md) lists the available bounds.

## Choose an interface

1. Give the game its own namespace, finite types and `theory_params`.
   Clone `GaudisCrypt.Lib.RO.Games` as `G` once. Use `G.H` for the
   sampling schedules and `G.H.R` for the experiment and oracle types.
2. Declare game state with `module_var`. Keep values used only within a
   procedure local. For example, `OW.run` publishes the challenge and
   retains the original parameter to verify the response.
3. For round-based games, take an adversary of type `Step` and call
   `Rounds(A, q, O).run`. To allow arbitrary oracle calls, give the
   distinguisher a query-only `POracle`. Leave initialization to `Exp`.
4. Declare the adversary with the exact exclusions used in each lemma.
   Include private bookkeeping when a proof introduces a counter or a flag.
   Leave the communication slots shared. A concrete client should still
   be able to read an answer and write the next query.

## Prove the game hops

* Use `G.H.cache_equiv` to replace sampling on a cache miss by the standard
  lazy oracle. Use `G.H.eq_eager_sampling` to transfer acceptance to the
  finite eager oracle. Account for the auxiliary tables in `tables`.
* When the challenger starts with the hash of a fresh key, use
  `G.preprogram`. It exposes the first output sample and records it in the
  empty table. [HashedOTP.lean](../../GaudisCrypt/Lib/Enc/HashedOTP.lean)
  couples two masks with `equiv_rnd` to publish the same ciphertext.
* For an upper bound on a bad event, use `byphoare` and `fel` with a
  counter, a per-call probability and an invariant. Count the verification
  queries as well. If the proof uses a capped oracle, show that the
  experiment stays within the cap using `equiv_while`.
* For a coupling up to a bad event, state the losslessness hypothesis
  required by `equiv_call`. Use `G.rounds_ll` to derive losslessness of the
  rounds from the step and oracle hypotheses.
* Use `stmt_swap` to defer a secret draw only after removing its use from
  the preceding code. [OneWayness.lean](../../GaudisCrypt/Lib/RO/OneWayness.lean)
  combines `G.uniform_dom` for the deferred draw with a separate bound on
  matching a sampled output.

## Check the public theorem

Add a client in [tests/Lib](../../tests/Lib). Instantiate the theorem through
the clone, including a concrete proof of losslessness when required. Test
the zero budget and try an adversary that accesses a private variable.
Run `lake build`, `lake test` and `python3 scripts/check_tactics.py`.
