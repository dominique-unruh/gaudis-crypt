import GaudisCrypt.Logic.ScriptBlocks
import GaudisCrypt.Logic.StepProfile

/-!
# What the script does next

EasyCrypt's `auto` closes the trivial goals it leaves, so `equiv_auto` (and `hoare_auto`, …) ends
with an attempt to close its goal, and when the attempt fails the goal stays as it was.  Most of
the time it fails: the script goes on with `ec_close`, `smt_close [...]` or steps by hand, and
the attempt (several `simp_all`s on all the hypotheses) is then seconds of work for nothing.

Whether the attempt can succeed is written in the script.  If the tactic is one item of a
sequence of tactics, there is exactly one goal, and the next item of the same sequence is a
tactic that needs a goal (`ec_close`, `rintro`, a bullet, …), then a successful attempt would
leave that tactic without a goal, and the script would not check.  **In a script that checks,
the attempt fails**; so it is not made.  The goal the tactic leaves is the one a failed attempt
leaves, and every script that checked before checks as before.  (A script in which the next
tactic is superfluous, because the attempt would have closed the goal, is accepted now, where
it was an error.)

The argument needs the error of the next tactic to be an error of the script.  Under `first`,
`try`, `repeat` or `<|>` an error is caught and the script goes another way, so nothing is
skipped unless every tactic around the sequence, up to the top of the proof, is one of a short
list that passes errors on (a bullet, `case`, `have … := by`, parentheses, …).

How a tactic sees the script: every `by` block is recorded as it is elaborated (`recordByBlock`,
a term elaborator that declines, so that the block is then elaborated as usual), and
`nextNeedsGoal` finds the tactic in its block by its position.  A tactic that comes out of a
macro has no position of its own and is not found: nothing is skipped there.

`set_option ec.lookahead false` switches the look-ahead off.
-/

namespace GaudisCrypt.ScriptLookahead

open Lean Elab Term Tactic

/-- `set_option ec.lookahead false`: the closing attempt of `equiv_auto` (and the tactics like it)
is made whatever the script does next. -/
register_option ec.lookahead : Bool := {
  defValue := true
  descr := "closers: leave out a closing attempt that the next tactic of the script shows must fail"
}

/-- Records the `by` block (see the module docstring), and declines. -/
@[term_elab Lean.Parser.Term.byTactic] def recordByBlock : TermElab := fun stx _ => do
  if let some r := stx.getRange? (canonicalOnly := true) then
    let src := (← getFileMap).source
    let b : Block := { start := r.start, stop := r.stop, stx,
                       textHash := hash (String.Pos.Raw.extract src r.start r.stop) }
    blocks.modify (·.insert (r.start.byteIdx, r.stop.byteIdx) b)
  throwUnsupportedSyntax

/-- The path from `root` down to the node of kind `kind` at `start`–`stop` (the deepest one, if
several nodes have this extent): each node on the way with the index of the child taken. -/
partial def pathTo (root : Syntax) (start stop : String.Pos.Raw) (kind : SyntaxNodeKind) :
    Option (Array (Syntax × Nat)) :=
  go root #[]
where
  go (node : Syntax) (path : Array (Syntax × Nat)) : Option (Array (Syntax × Nat)) := do
    let args := node.getArgs
    let mut i := 0
    for child in args do
      if let some r := child.getRange? (canonicalOnly := true) then
        if r.start.byteIdx ≤ start.byteIdx && stop.byteIdx ≤ r.stop.byteIdx then
          let path' := path.push (node, i)
          if let some p := go child path' then return p
          if child.getKind == kind && r.start == start && r.stop == stop then return path'
      i := i + 1
    none

/-- The first token of `stx`. -/
partial def firstToken : Syntax → Option String
  | .atom _ v => some v
  | .ident _ raw _ _ => some raw.toString
  | .node _ _ args => args.findSome? firstToken
  | .missing => none

/-- Tactics that fail when there is no goal (by their first token). -/
def needsGoalTokens : List String :=
  [ -- ours: the closers (`focus …`) and the steps on the main goal
    "ec_close", "ec_progress", "ec_prep", "ec_intro", "ec_intros", "ec_values", "ec_skip",
    "hoare_auto", "equiv_auto", "phoare_auto", "smt_close", "auto_close", "auto_progress",
    -- a bullet, a case
    "·", "case", "next",
    -- Lean's and Mathlib's
    "rintro", "intro", "intros", "simp", "simp_all", "dsimp", "simpa", "exact", "refine",
    "apply", "have", "obtain", "rcases", "cases", "induction", "constructor", "omega", "subst",
    "subst_vars", "rw", "rwa", "rename_i", "show", "change", "split_ifs", "by_cases",
    "left", "right", "exfalso", "contradiction", "norm_num", "linarith", "nlinarith",
    "positivity", "decide", "rfl", "assumption", "trivial", "exists", "use", "ext", "funext",
    "calc", "conv", "specialize", "generalize", "clear", "revert", "unfold" ]

/-- Tactics that succeed when there is no goal and make none (by their first token): the
look-ahead goes past them. -/
def transparentTokens : List String :=
  ["auto_prep", "all_goals", "try", "skip", "rotate_left", "rotate_right"]

/-- Tactics with tactic blocks inside that pass an error of the block on (by their first
token): around a sequence, they leave the argument of the module docstring intact.  A tactic
that is not listed (`first`, `try`, `repeat`, anything unknown) may catch errors. -/
def containerTokens : List String :=
  ["·", "case", "next", "focus", "all_goals", "on_goals", "have", "obtain", "refine", "exact",
   "apply", "show", "suffices", "calc", "induction", "cases", "rcases", "by_cases", "classical",
   "(", "{"]

/-- **Does the script go on working on the goal of the tactic `stx`?**  True when `stx` is an
item of a sequence of tactics and the next item of that sequence (past items that do nothing
when there is no goal) is a tactic that fails without a goal, and no tactic around the sequence
can catch that failure (`containerTokens`).  With exactly one goal, an attempt of `stx` to close
it then has to fail (see the module docstring).  False whenever this cannot be read off the
script: `stx` comes out of a macro, is not an item of a sequence (the right side of `<;>`, say),
is the last item, or the next tactic is not one of `needsGoalTokens`. -/
def nextNeedsGoal (stx : Syntax) : TacticM Bool := StepProfile.step "lookahead" do
  unless ec.lookahead.get (← getOptions) do return false
  let some r := stx.getRange? (canonicalOnly := true) | return false
  let src := (← getFileMap).source
  -- the outermost recorded block around the tactic (the proof's own `by`), its text as it was
  -- when it was recorded
  let mut best : Option Block := none
  for (_, b) in ← blocks.get do
    unless b.start.byteIdx ≤ r.start.byteIdx && r.stop.byteIdx ≤ b.stop.byteIdx do continue
    if let some c := best then
      unless b.start.byteIdx ≤ c.start.byteIdx && c.stop.byteIdx ≤ b.stop.byteIdx do continue
    unless hash (String.Pos.Raw.extract src b.start b.stop) == b.textHash do continue
    best := some b
  let some b := best | return false
  let some path := pathTo b.stx r.start r.stop stx.getKind | return false
  let isSeq (n : Syntax) : Bool :=
    n.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented ||
      n.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed
  -- the tactic is an item (at an even index: the separators are the odd ones) of the items of a
  -- sequence of tactics
  let some (items, i) := path.back? | return false
  unless path.size ≥ 2 && items.getKind == nullKind && i % 2 == 0 &&
      isSeq path[path.size - 2]!.1 do return false
  -- the tactics around it pass errors on
  for k in [0:path.size - 1] do
    let (node, _) := path[k]!
    if node.getArgs.any fun a => a matches .atom _ "<|>" then return false
    -- an item of a sequence further up: a tactic around ours
    if k ≥ 2 && path[k - 1]!.1.getKind == nullKind && isSeq path[k - 2]!.1 then
      let some tok := firstToken node | return false
      unless containerTokens.contains tok do return false
  -- the next item, past the ones that do nothing without a goal
  let mut j := i + 2
  while j < items.getNumArgs do
    let some tok := firstToken items[j] | return false
    if needsGoalTokens.contains tok then return true
    unless transparentTokens.contains tok do return false
    j := j + 2
  return false

end GaudisCrypt.ScriptLookahead
