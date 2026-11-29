import Lean

/-!
# The registry of cloneable theories

The theories `theory_params` (`Syntax/Theory.lean`) has marked cloneable, with their parameter
structures and module variables.  A module of its own: the elaborators of `Syntax/Theory.lean`
read it from the moment they are declared.
-/

namespace GaudisCrypt.Theory

open Lean

/-- A cloneable theory: its parameter structure and its module variables (a declaration and its
slot's known beginning, `"X.Y.Z.M.x/"`, followed by the clone name). -/
structure Info where
  params : Name
  /-- The section variables in scope at `theory_params` (and the package): the names implicit
  application fills where the elaboration context has lost the section's (a tactic run in a
  fresh context). -/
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

/-- For a declaration of a cloneable theory: the section variables implicit application supplies
to it, by name: those in scope where it was declared, without the names it binds itself.  (A
section variable introduced later, or a parameter of its own with a section variable's name, is
then not taken for one.) -/
initialize declVarsExt : SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (c, vs) => m.insert c vs
    addImportedFn := fun as => as.foldl (init := {}) fun m es =>
      es.foldl (init := m) fun m (c, vs) => m.insert c vs }

/-- The section variables recorded for the declaration `c` (`declVarsExt`), if it has a record. -/
def declVars? (env : Environment) (c : Name) : Option (Array Name) :=
  (declVarsExt.getState env).find? c

/-- The Lean parameters a `module`/`moduletype` command writes itself (`module X (A : Adv) …`),
with the position of that command: its generated declarations bind them, and the section's
variables too, as binders of their own, so the record of such a declaration leaves these names
out (`Syntax/Theory.lean`). -/
initialize ownBindersRef : IO.Ref (String.Pos.Raw × Array Name) ← IO.mkRef (0, #[])

/-- The field of the parameter package that mentions the theory's types (`∀ (_ : α) …, True`),
so that the package's structure takes them all. -/
def typesField : Name := `types

/-- The name of the parameter package's section variable. -/
def paramsVar : Name := `params

end GaudisCrypt.Theory
