import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.ModuleGlobSyntax

/-! # Tests for `glob_vars` and `globalsOfModule` -/

open GaudisCrypt

namespace ModuleGlobSyntaxTest

global_var cnt : Nat
global_var flag : Bool

moduletype Counter {
  proc incr () -> Unit;
  proc get () -> Nat;
}

module C : Counter {
  proc incr () : Unit {
    cnt <- $cnt + 1;
    return ()
  };
  proc get () : Nat {
    return $cnt
  };
}

/-- `C`'s globals are the variable of its code. -/
example : globalsOfModule C = {cnt.var} := by
  change globalsOfModule (Module.pair' C.incr C.get) = _
  simp only [globalsOfModule_pair', C.incr, C.get, globalsOfModule_proc', C.incr.procedure,
    C.get.procedure, Finset.union_self]

/-! ### `glob_vars`: fine for an abstract module, a warning otherwise -/

section
variable (A : Counter)

/-- info: globOfModule A : Getter ((x : ↑↑(globalsOfModule A)) → (↑x).type) VariableAssignment -/
#guard_msgs in
#check glob_vars A

end

/--
warning: `glob_vars` of something other than a single abstract module: `C` is a concrete module (a definition). EasyCrypt would rewrite `glob` here into the `glob`s of the module's parts, which need not agree with the globals its procedures declare.
---
info: globOfModule C : Getter ((x : ↑↑(globalsOfModule C)) → (↑x).type) VariableAssignment
-/
#guard_msgs in
#check glob_vars C

end ModuleGlobSyntaxTest
