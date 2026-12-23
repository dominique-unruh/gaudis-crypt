import GaudisCrypt.FV
import GaudisCrypt.Syntax.ExpressionSyntax
import GaudisCrypt.Logic.ECGlobVars

/-!
# `glob_old M`: EasyCrypt's `glob M` as a footprint region (the old `glob`)

    equiv[ CF(DRestr(D)).main ~ G1(DRestr(D)).main : ={glob_old D} ==> … ]

(`glob M` itself is now `Syntax/ModuleGlobSyntax.lean`'s, from the modules' variable sets; this is
the old, footprint-based one, which the EC tactics still read.)

`glob_old M` is the part of the globals the module `M` touches: the getter `R.touched_getter` of a
region `R` (`glob_region M`), whose value at two global states agrees exactly when they agree on
`R` (`Language/Footprint.lean`).  A getter is read like a variable, so `={glob_old D}` in a
relational condition is `§(glob_old D){1} = §(glob_old D){2}`, EC's `={glob D}`.

The region is EC's:
* a concrete module's `glob` is its variables (EC's `var`s of the module, here the `global_var`s
  `C.x` its procedures use): their footprints joined, `C.c.footprint ⊔ C.queries.footprint` for
  `module C` with `C.c`, `C.queries` (the region of their tuple `Lens.pair C.c C.queries`); the
  closers read `={glob_old C}` as `={C.c, C.queries}` (`TacticMisc.globTuples`);
* a concrete module with no variable of its own name (`module IF = { proc init = F.RO.init;
  proc f = F.RO.get }`, EC's `module P = Perm`) has the variables its code uses, read off the
  code (`GlobWrites.codeRegion`): `F.RO.m.footprint` for `IF`;
* any other module (a declared one, an application to one) has the footprint `FVP.fvP M`.

`glob_old` is a keyword where this file is imported: the call tactics
(`equiv_call (_ : ={glob_old A, …})`, the frames `/ glob_old A`) read it in this form.
-/

namespace GaudisCrypt

/-- EC's `glob M` as a region: see the module docstring. -/
syntax (name := ecGlobRegion) "glob_region " term:max : term

open Lean Elab Term in
elab_rules : term
  | `(glob_region $M) => do
    let e ← instantiateMVars (← elabTerm M none)
    if let some c := e.getAppFn.constName? then
      let vs := ECGlob.moduleVars (← getEnv) c
      if let some last := vs.back? then
        -- EC's tuple of the module's variables, as a region: their footprints joined
        let fp (v : Name) : TermElabM Term := `(Lens.footprint $(mkCIdent v))
        let R ← (vs.pop).foldrM (fun v acc => do `($(← fp v) ⊔ $acc)) (← fp last)
        return ← elabTerm R none
      -- no variable of its own name: the variables its code uses, if it is all code
      if let some R ← (try (← ECGlob.codeRegionHook.get) e catch _ => pure none) then
        return R
    elabTerm (← `(FVP.fvP $M)) none

/-- The old `glob M` (EC's `glob M`): the getter of the region `glob_region M`. -/
syntax (name := ecGlobOld) "glob_old " term:max : term

macro_rules
  | `(glob_old $M) => `((glob_region $M).touched_getter)

end GaudisCrypt
