import GaudisCrypt.FV
import GaudisCrypt.Syntax.ExpressionSyntax
import GaudisCrypt.Logic.GlobalsFootprint
import GaudisCrypt.Syntax.ModuleGlobSyntax

/-!
# EasyCrypt's `glob X` in the EC tactics

The call tactics keep a region equal across calls (`F.touched_getter`).  For `glob X`
(`Syntax/ModuleGlobSyntax.lean`, EC's reading of it) the region is that of the globals of the
abstract modules among its pieces, `varsFootprint (globalsOfModule A₁ ∪ …)`, and its variables
are kept equal like variables named in `={…}` themselves.  The goals the tactics leave state the
region as `glob A₁`, … again (`ECGlob.globSimpDecls`).
-/

namespace GaudisCrypt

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
