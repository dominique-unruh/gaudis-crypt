import GaudisCrypt.Syntax.CloneRegistry

/-!
# The variables of a concrete module (for EasyCrypt's `glob M`)

`ECGlob.moduleVars`: what `glob M` is made of for a concrete module (`Logic/ECGlob.lean`).  In a
file of its own: the printer of relational conditions (`Syntax/PRHLSyntax.lean`) asks it whether
`(FVP.fvP M).touched_getter` is what `glob M` stands for, without importing the keyword `glob`.
-/

namespace GaudisCrypt

namespace ECGlob

open Lean

/-- EC's variables of the concrete module `c`: the `global_var`s `c.x` (those with a `c.x.key_eq`)
that `c`'s definition and its procedures' (`c.f`, `c.f.procedure`, …) mention.  A clone's module
(`Perm` of `clone RP as Perm`, an alias of the theory's `RP`) has the theory's module's
variables, under the clone's names (`Perm.m` for `RP.m`). -/
partial def moduleVars (env : Environment) (c : Name) : Array Name := Id.run do
  if let some (b, k) := (cloneExt.getState env).base.find? c then
    if b != c then
      return (moduleVars env b).map fun v => (cloneRename? env k v).getD v
  let mut seen : NameSet := {}
  let mut todo := #[c]
  let mut out := #[]
  for _ in [0:256] do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let some v := ci.value? | continue
    for u in v.getUsedConstants do
      if env.contains (u ++ `key_eq) then
        if u.getPrefix == c && !out.contains u then out := out.push u
      else if c.isPrefixOf u && !seen.contains u then todo := todo.push u
  return out

/-- EC's `glob M` of a concrete module with no variable of its own name (`module IF = { proc
init = F.RO.init … }`, EC's `module P = Perm`): the region of the variables its code uses, their
footprints joined, where that can be read off the code (`Logic/GlobWrites.lean` sets it: the
reading needs the module footprint tactics, which come later than `glob`). -/
initialize codeRegionHook : IO.Ref (Lean.Expr → Lean.MetaM (Option Lean.Expr)) ←
  IO.mkRef fun _ => pure none

end ECGlob

end GaudisCrypt
