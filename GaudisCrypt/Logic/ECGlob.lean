import GaudisCrypt.FV
import GaudisCrypt.Syntax.ExpressionSyntax
import GaudisCrypt.Logic.ECGlobVars
import GaudisCrypt.Logic.GlobalsFootprint
import GaudisCrypt.Syntax.ModuleGlobSyntax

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

/-! ## `glob X` in the EC tactics

The call tactics keep a region equal across calls (`F.touched_getter`).  For `glob X`
(`Syntax/ModuleGlobSyntax.lean`, EC's reading of it) the region is that of the globals of the
abstract modules among its pieces, `varsFootprint (globalsOfModule A₁ ∪ …)`, and its variables
are kept equal like variables named in `={…}` themselves.  The goals the tactics leave state the
region as `glob A₁`, … again (`ECGlob.globSimpDecls`). -/

namespace ECGlob

open Lean Meta Elab Term

/-- The lemmas that turn the region of `glob A₁, …` back into `glob A₁`, …:
`(varsFootprint (globalsOfModule A)).touched_getter.get a = … b` is
`(Module.glob A).get a = (Module.glob A).get b` (and `True ∧ P` is `P`: an equation of units,
`() = ()`, that this simplification closes). -/
def globSimpDecls : List Name :=
  [``varsFootprint_union_touched_getter_eq_iff, ``varsFootprint_globals_touched_getter_eq_iff,
    ``true_and]

/-- The term `x` for the variable `x.var` of a `global_var x` (or a clone's module variable,
`ModuleGlobSyntax.varLensTerm?`), else `varLens v`. -/
def varItem (v : Lean.Expr) : TermElabM Term := do
  match ← ModuleGlobSyntax.varLensName? v with
  | some x => return mkCIdent x
  | none => match ← ModuleGlobSyntax.varLensTerm? v with
    | some x => exprToSyntax x
    | none => `(varLens $(← exprToSyntax v))

/-- The items of a `={…}` with each `glob X` taken apart (EC's reading of it): the abstract
modules among its pieces (each once), and the other items, the variables of the pieces among
them (each once). -/
def splitGlobItems (xs : Array Term) : TermElabM (Array Lean.Expr × Array Term) := do
  let mut atoms : Array Lean.Expr := #[]
  let mut items : Array Term := #[]
  for x in xs do
    match x with
    | `(glob $X) =>
      let e ← instantiateMVars (← elabTerm X none)
      let (as, vs) ← ModuleGlobSyntax.ecGlobPieces e
      for a in as do
        unless ← atoms.anyM (isDefEq · a) do atoms := atoms.push a
      for v in vs do
        let t ← varItem v
        unless items.any (·.raw == t.raw) do items := items.push t
    | _ =>
      unless items.any (·.raw == x.raw) do items := items.push x
  return (atoms, items)

/-- The region of `glob A₁, …`: `varsFootprint (globalsOfModule A₁ ∪ (… ∪ globalsOfModule Aₙ))`
(`varsFootprint ∅` for none). -/
def globsRegion (atoms : Array Lean.Expr) : MetaM Lean.Expr := do
  let sets ← atoms.mapM fun a => mkAppM ``globalsOfModule #[a]
  let S ← match sets.back? with
    | some last => sets.pop.foldrM (fun s acc => mkAppM ``Union.union #[s, acc]) last
    | none => do
      let setT ← mkAppM ``Finset #[mkConst ``VariableName]
      mkAppOptM ``EmptyCollection.emptyCollection #[some setT, none]
  mkAppM ``varsFootprint #[S]

/-- The module `A` if `F` is the region of its globals, `varsFootprint (globalsOfModule A)` (EC's
`glob A`, read as `Module.glob A`). -/
def globModuleOf? (F : Lean.Expr) : Option Lean.Expr :=
  if F.isAppOfArity ``varsFootprint 1 && F.appArg!.isAppOfArity ``globalsOfModule 3 then
    some F.appArg!.appArg!
  else none

/-- A proof of `FVP.fvP D ≤ globsRegion atoms`, for `D` the first of `atoms`. -/
def fvPLeGlobsRegion (atoms : Array Lean.Expr) : TermElabM Term :=
  if atoms.size ≤ 1 then `(FVP.fvP_le_varsFootprint _ (Finset.Subset.refl _))
  else `(FVP.fvP_le_varsFootprint _ Finset.subset_union_left)

end ECGlob

end GaudisCrypt
