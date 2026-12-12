import Lean

/-!
# Where a tactic spends its time

Most of our tactics are one `elab`: in Lean's profile (`trace.profiler`) such a tactic is a single
node, however long it runs, and what it does inside (splitting a sequence, applying a rule,
normalizing a condition, generalizing the reads) does not show.  `StepProfile.step name x` runs
`x` as a step called `name`:

* with `trace.profiler` on, the step is a node of the profile (class `ec.step`), like a tactic;
* with the environment variable `GAUDI_STEP_PROFILE=FILE` set when `lean` starts, the time of
  every step is added up by name, and the table is written to `FILE` (every two seconds, and
  so at the end, up to the last two seconds): one line per name, `milliseconds  calls  name`,
  the longest first (`StepProfile.count` adds events that are only counted).  A step inside another one is counted in both.  This costs two readings of
  the clock for a step, where the profile of small steps costs minutes for a file.

Otherwise a step is `x` and a test of one flag.
-/

namespace GaudisCrypt.StepProfile

open Lean Meta

initialize registerTraceClass `ec.step

/-- The file the table of steps goes to (`GAUDI_STEP_PROFILE`), if any. -/
initialize outFile : Option String ← IO.getEnv "GAUDI_STEP_PROFILE"

/-- The steps so far: by name, the number of calls and the nanoseconds. -/
initialize table : IO.Ref (Std.HashMap String (Nat × Nat)) ← IO.mkRef {}

/-- When the table was last written (nanoseconds of the monotonic clock). -/
initialize lastWrite : IO.Ref Nat ← IO.mkRef 0

/-- Write the table to `file`. -/
def write (file : String) : IO Unit := do
  let rows := (← table.get).toArray.qsort fun a b => a.2.2 > b.2.2
  let lines := rows.map fun (name, calls, ns) => s!"{ns / 1000000}\t{calls}\t{name}"
  IO.FS.writeFile file ("\n".intercalate lines.toList ++ "\n")

/-- Add a call of `name` that took `ns` nanoseconds, ended at `now`. -/
def record (file name : String) (ns now : Nat) : BaseIO Unit := do
  table.modify fun t =>
    let (calls, total) := t.getD name (0, 0)
    t.insert name (calls + 1, total + ns)
  if now - (← lastWrite.get) > 2000000000 then
    lastWrite.set now
    discard <| (write file).toBaseIO

/-- Count an event `name` in the table of steps (with `GAUDI_STEP_PROFILE`; nothing otherwise). -/
def count (name : String) : BaseIO Unit := do
  if outFile.isSome then
    table.modify fun t =>
      let (calls, total) := t.getD name (0, 0)
      t.insert name (calls + 1, total)

/-- `step`, in `MetaM`. -/
def stepCore {α : Type} (name : String) (x : MetaM α) : MetaM α := do
  match outFile with
  | some file =>
      let t0 ← IO.monoNanosNow
      try x
      finally
        let t1 ← IO.monoNanosNow
        record file name (t1 - t0) t1
  | none =>
      if (← getOptions).hasTrace then withTraceNode `ec.step (fun _ => return m!"{name}") x
      else x

/-- **`x`, as the step `name`** of a tactic (see the module docstring), in `MetaM` and the monads
built on it. -/
def step {m : Type → Type} [Monad m] [MonadControlT MetaM m] {α : Type} (name : String)
    (x : m α) : m α :=
  mapMetaM (stepCore name) x

end GaudisCrypt.StepProfile
