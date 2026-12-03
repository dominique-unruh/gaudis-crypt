import Lean

/-!
# The registry of EasyCrypt clones

The clones `clone` (`Syntax/Theory.lean`) has made, and how a name of a clone's theory reads in
the clone: what the framework needs to know of clones (`declare module`'s restrictions and the
footprints of concrete modules find a clone's variables under the clone's names; module paths
follow a clone's aliases to the theory's modules).  Apart from the command, so that the command
can change without the framework being rebuilt.
-/

/-- The distributions among the clones' operators, at their values: `T.d … C.params = v` for a
clone's `op d <- v` with `v` a distribution (`C.d.op_eq`, `Syntax/Theory.lean`).  In EC that
clause is a substitution: the clone's code samples from `v`, and `auto` knows `v` lossless.  The
`auto` tactics rewrite with this set (`lossless_simp`) before they look for lossless
distributions. -/
register_simp_attr clone_distr

namespace GaudisCrypt

open Lean

/-- A clone: its theory, and the alias it has for each declaration of the theory (the clone's
namespace and the theory's name, `C.x` for `T.x`, unless the clone is included in the current
namespace or renames the declaration: EC's `clone include`, `rename "A" as "B"`). -/
structure CloneInfo where
  theory : Name
  aliases : NameMap Name := {}
  deriving Inhabited

/-- What `clone` records: a clone (by its key, the clone's name as a name of one component), one
of its aliases, its parameter package. -/
inductive CloneEntry where
  | clone (key theory : Name)
  | alias (key base alias : Name) (nsec : Nat := 0)
  | params (c key : Name)

/-- The clones made so far, by key; for each alias the declaration it stands for and its clone;
the clone of each parameter package. -/
structure CloneState where
  clones : NameMap CloneInfo := {}
  base : NameMap (Name × Name) := {}
  /-- For an alias: how many of its leading binders are section variables of the place the clone
  was made at (the others: the theory's variables the clone left open). -/
  sec : NameMap Nat := {}
  params : NameMap Name := {}
  deriving Inhabited

def CloneState.add (s : CloneState) : CloneEntry → CloneState
  | .clone k t => { s with clones := s.clones.insert k { theory := t } }
  | .alias k b a n =>
    let i := (s.clones.find? k).getD { theory := .anonymous }
    { s with clones := s.clones.insert k { i with aliases := i.aliases.insert b a }
             base := s.base.insert a (b, k)
             sec := if n == 0 then s.sec else s.sec.insert a n }
  | .params c k => { s with params := s.params.insert c k }

initialize cloneExt : SimplePersistentEnvExtension CloneEntry CloneState ←
  registerSimplePersistentEnvExtension {
    addEntryFn := CloneState.add
    addImportedFn := fun as => as.foldl (init := {}) fun s es => es.foldl CloneState.add s }

/-- The key of the clone named `s` (`"N.C"`; an included clone has a name of its own). -/
def cloneKey (s : String) : Name := Name.mkSimple s

/-- Is `c` an alias a clone made? -/
def isCloneAlias (env : Environment) (c : Name) : Bool :=
  (cloneExt.getState env).base.contains c

/-- The clone (its key) that made the alias `c`. -/
def cloneKeyOf? (env : Environment) (c : Name) : Option Name :=
  ((cloneExt.getState env).base.find? c).map (·.2)

/-- The name `v` (of the clone's theory) as the clone `key` has it, if the clone has it: its
alias (`C.x` for `T.x`; another name for an included or renamed declaration). -/
def cloneRename? (env : Environment) (key v : Name) : Option Name :=
  ((cloneExt.getState env).clones.find? key).bind (·.aliases.find? v)

/-- `e` with the aliases of clones unfolded (`SRO.RO.m` ↦ `SecureRO.RO.m` at the clone's
values): as code spells them, which reads the theory's definitions.  For tactics that take
variables or modules from the user (`equiv_call (_ : ={…})`, a frame). -/
def unfoldCloneAliases (e : Expr) : MetaM Expr := Meta.transform e (post := fun x => do
  let some c := x.getAppFn.constName? | return .continue
  unless isCloneAlias (← getEnv) c do return .continue
  match ← Meta.unfoldDefinition? x with
  | some x' => return .visit x'.headBeta
  | none => return .continue)

/-- The declaration an alias of a clone stands for, through nested clones (`S.SRO.Bounder` ↦
`IndifRO_is_secure.SRO.Bounder` ↦ `SecureRO.Bounder`); any other name itself. -/
partial def cloneBase (env : Environment) (c : Name) : Name :=
  match (cloneExt.getState env).base.find? c with
  | some (c', _) => if c' == c then c else cloneBase env c'
  | none => c

end GaudisCrypt
