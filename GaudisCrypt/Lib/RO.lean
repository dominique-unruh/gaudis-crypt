import GaudisCrypt.Lib.RO.Preimage
import GaudisCrypt.Lib.RO.Switch
import GaudisCrypt.Lib.RO.ROEquiv

/-!
# Random oracles

For a new game, clone `GaudisCrypt.Lib.RO.Games` at the finite types `X` and `Y`.
The oracle interface is the query-only `H.R.POracle`. An adaptive `Step` module
writes `Round.query` and receives the result in `Round.answer`. See
`tests/Lib/ROTest.lean` for a complete client.

* `GaudisCrypt.Lib.RO.Finite` gives the sampling schedules and the equivalence
  for arbitrary query-only distinguishers.
* `GaudisCrypt.Lib.RO.Games` gives the round protocol, first-query programming,
  the collision and preimage experiments and the birthday bound.
* `GaudisCrypt.Lib.RO.Preimage` proves one-wayness for lossless steps.
* `GaudisCrypt.Lib.RO.Switch` compares the capped function and injection
  oracles for lossless distinguishers.

The import of `ROEquiv` also exports the underlying denotational API for
clients of `Basic`, `TransferConvert` and `OracleLoop`. Its distribution and
expectation results for arbitrary programs are separate from the module games.
-/
