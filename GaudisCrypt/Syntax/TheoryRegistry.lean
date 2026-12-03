import Lean

/-!
# The registry of cloneable theories

The theories `theory_params` (`Syntax/Theory.lean`) has marked cloneable, with their parameter
structures (if they have one) and module variables.  A module of its own: the elaborators of
`Syntax/Theory.lean` read it from the moment they are declared.
-/

namespace GaudisCrypt.Theory

open Lean

/-- A cloneable theory: its parameter structure (anonymous: the theory has no operators) and its
module variables (a declaration and its slot's known beginning, `"X.Y.Z.M.x/"`, followed by the
clone name). -/
structure Info where
  params : Name
  /-- The section variables in scope at `theory_params` (with the clone name and the package):
  the names implicit application fills where the elaboration context has lost the section's (a
  tactic run in a fresh context). -/
  secVars : Array Name := #[]
  vars : Array (Name × String) := #[]
  deriving Inhabited

inductive Entry where
  | theory (ns params : Name) (secVars : Array Name)
  | var (ns decl : Name) (suffix : String)

def Entry.add (m : NameMap Info) : Entry → NameMap Info
  | .theory ns p vs => m.insert ns { params := p, secVars := vs }
  | .var ns d s => match m.find? ns with
    | some i => m.insert ns { i with vars := i.vars.push (d, s) }
    | none => m

initialize registerTraceClass `gaudi.theory

initialize theoryExt : SimplePersistentEnvExtension Entry (NameMap Info) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Entry.add
    addImportedFn := fun as => as.foldl (init := {}) fun m es => es.foldl Entry.add m }

/-- The cloneable theory whose namespace `ns` is in (the innermost), if any. -/
def theoryOf? (env : Environment) (ns : Name) : Option (Name × Info) := Id.run do
  let m := theoryExt.getState env
  let mut p := ns
  while !p.isAnonymous do
    if let some i := m.find? p then return some (p, i)
    p := p.getPrefix
  return none

/-- The module variables of the theory `T` and of the theories inside it (a theory of EC's
inside a theory: a namespace with a `theory_params` of its own). -/
def varsUnder (env : Environment) (T : Name) : Array (Name × String) :=
  (theoryExt.getState env).foldl (init := #[]) fun acc ns i =>
    if T.isPrefixOf ns then acc ++ i.vars else acc

/-- The records of the declarations of cloneable theories (`declVarsExt`): for a declaration, the
section variables implicit application supplies to it; and the last components of the recorded
names, a first test of whether an identifier can name one. -/
structure DeclVars where
  vars : NameMap (Array Name) := {}
  lasts : NameSet := {}
  deriving Inhabited

def DeclVars.add (m : DeclVars) (c : Name) (vs : Array Name) : DeclVars :=
  { vars := m.vars.insert c vs
    lasts := match c with
      | .str _ s => m.lasts.insert (Name.mkSimple s)
      | _ => m.lasts }

/-- For a declaration of a cloneable theory: the section variables implicit application supplies
to it, by name: those in scope where it was declared, without the names it binds itself.  (A
section variable introduced later, or a parameter of its own with a section variable's name, is
then not taken for one.) -/
initialize declVarsExt : SimplePersistentEnvExtension (Name × Array Name) DeclVars ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (c, vs) => m.add c vs
    addImportedFn := fun as => as.foldl (init := {}) fun m es =>
      es.foldl (init := m) fun m (c, vs) => m.add c vs }

/-- The section variables recorded for the declaration `c`, or for the declaration it belongs to
(a structure's projection or constructor, an auxiliary constant: `Foo.mk` has `Foo`'s). -/
def declVars? (env : Environment) (c : Name) : Option (Array Name) := Id.run do
  let m := (declVarsExt.getState env).vars
  let mut p := c
  while !p.isAnonymous do
    if let some vs := m.find? p then return some vs
    p := p.getPrefix
  return none

/-- Can the identifier `n` name a recorded declaration (or a field of one)?  One of its components
is the last component of a recorded name.  A cheap test, before any name resolution. -/
def mayNameDecl (env : Environment) (n : Name) : Bool :=
  let lasts := (declVarsExt.getState env).lasts
  let rec go : Name → Bool
    | .str p s => lasts.contains (Name.mkSimple s) || go p
    | .num p _ => go p
    | .anonymous => false
  go n

/-- The Lean parameters a `module`/`moduletype` command writes itself (`module X (A : Adv) …`),
with the position of that command: its generated declarations bind them, and the section's
variables too, as binders of their own, so the record of such a declaration leaves these names
out (`Syntax/Theory.lean`). -/
initialize ownBindersRef : IO.Ref (String.Pos.Raw × Array Name) ← IO.mkRef (0, #[])

/-- The name of the parameter package's section variable. -/
def paramsVar : Name := `params

/-- The name of the section variable that holds the clone's name (`Syntax/ClonePath.lean`): a
module variable's slot is named after it. -/
def cloneNameVar : Name := `cloneName

/-- The section variables `theory_params` declares.  No declaration writes their names: one takes
them where it mentions a constant that does (`Syntax/ModuleSyntax.lean`, `sectionBinders`). -/
def markerVars : List Name := [cloneNameVar, paramsVar]

end GaudisCrypt.Theory
