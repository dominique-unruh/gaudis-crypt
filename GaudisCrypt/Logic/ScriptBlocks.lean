import Lean

/-!
# The `by` blocks of the file being checked

The state of `Logic/ScriptLookahead.lean`, in a file of its own: a reference made by `initialize`
cannot be read while its own file is being checked.
-/

namespace GaudisCrypt.ScriptLookahead

open Lean

/-- A `by` block as it was elaborated: where it stands, the hash of its text (in an editor the
text changes, and a block recorded before is then about another script), and its syntax. -/
structure Block where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  textHash : UInt64
  stx : Syntax

/-- The `by` blocks elaborated so far, by their positions (the last one elaborated there). -/
initialize blocks : IO.Ref (Std.HashMap (Nat × Nat) Block) ← IO.mkRef {}

end GaudisCrypt.ScriptLookahead
