import GaudisCrypt.Lib.RO.CollisionResistance
import GaudisCrypt.Lib.RO.OneWayness
import GaudisCrypt.Lib.RO.Switching

/-!
# Random oracles

Clone the theory for the game of interest at finite types `X` and `Y`.
Each game owns a clone `G` of `Games`, including the shared query protocol,
first-query programming and the capped oracle. Its clone `G.H` of `Finite`
provides the lazy and eager sampling schedules.

See `tests/Lib/ROTest.lean` for concrete clients of all three theories.
-/
