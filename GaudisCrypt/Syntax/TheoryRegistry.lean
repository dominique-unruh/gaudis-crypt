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
  vars : Array (Name × String) := #[]
  deriving Inhabited

inductive Entry where
  | theory (ns params : Name)
  | var (ns decl : Name) (suffix : String)

def Entry.add (m : NameMap Info) : Entry → NameMap Info
  | .theory ns p => m.insert ns { params := p }
  | .var ns d s => match m.find? ns with
    | some i => m.insert ns { i with vars := i.vars.push (d, s) }
    | none => m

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

/-- The name of the parameter package's section variable. -/
def paramsVar : Name := `params

end GaudisCrypt.Theory
