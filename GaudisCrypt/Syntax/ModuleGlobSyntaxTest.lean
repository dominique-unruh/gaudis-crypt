import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.ModuleGlobSyntax

/-! # Tests for `glob_vars`, `Module.glob` and `globalsOfModule` -/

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

/-- `D` calls `C` and has a variable of its own. -/
global_var D.z : Nat

module D : Counter {
  proc incr () : Unit {
    _ <- call C.incr ();
    D.z <- 2;
    return ()
  };
  proc get () : Nat {
    return $D.z
  };
}

/-- `G` calls its argument, `H` does not. -/
global_var G.w : Nat
global_var H.v : Nat

module G using (O : Counter) : Counter {
  proc incr () : Unit {
    _ <- call O.incr ();
    G.w <- 3;
    return ()
  };
  proc get () : Nat {
    return $G.w
  };
}

module H using (O : Counter) : Counter {
  proc incr () : Unit {
    H.v <- 3;
    return ()
  };
  proc get () : Nat {
    return $H.v
  };
}

/-! ### `glob_vars`: EasyCrypt's rewriting

Each `-- EC:` line is what EasyCrypt (`print` of a lemma about `glob …`) gives for the same
modules, with `C`'s variable called `C.x` there (and an unused `C.unused`, `C.y` as well: EC's
`glob C` has all the variables a module declares, while here `C` has only those of its code). -/

section
variable (A B Zed Ab : Counter) (F : Counter →ₘ Counter)

/--
info: Module.glob A : Getter (Module.Glob A) VariableAssignment
-/
#guard_msgs in
#check glob_vars A
-- EC: (glob B, glob F)
/--
warning: Your input `glob_vars (Module.app F B)` was rewritten to `(glob B, glob F)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app F B)`, write `Module.glob (Module.app F B)` instead.
---
info: (Module.glob B).pair (Module.glob F) : Getter (Module.Glob B × Module.Glob F) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app F B)
-- EC: (glob F, C.x)
/--
warning: Your input `glob_vars (Module.app F C)` was rewritten to `(glob F, cnt)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app F C)`, write `Module.glob (Module.app F C)` instead.
---
info: (Module.glob F).pair cnt.toGetter : Getter (Module.Glob F × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app F C)
-- EC: (C.unused, C.x, C.y): all of `C`'s variables
/--
warning: Your input `glob_vars C` was rewritten to `cnt`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `C`, write `Module.glob C` instead.
---
info: cnt.toGetter : Getter ℕ VariableAssignment
-/
#guard_msgs in
#check glob_vars C
-- EC: (C.x, D.z)
/--
warning: Your input `glob_vars D` was rewritten to `(cnt, D.z)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `D`, write `Module.glob D` instead.
---
info: cnt.pair D.z.toGetter : Getter (ℕ × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars D
-- EC: (glob A, G.w)
/--
warning: Your input `glob_vars (Module.app G A)` was rewritten to `(glob A, G.w)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app G A)`, write `Module.glob (Module.app G A)` instead.
---
info: (Module.glob A).pair G.w.toGetter : Getter (Module.Glob A × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app G A)
-- EC: (C.x, G.w)
/--
warning: Your input `glob_vars (Module.app G C)` was rewritten to `(cnt, G.w)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app G C)`, write `Module.glob (Module.app G C)` instead.
---
info: cnt.pair G.w.toGetter : Getter (ℕ × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app G C)
-- EC: H.v: `H` does not call `A`
/--
warning: Your input `glob_vars (Module.app H A)` was rewritten to `H.v`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app H A)`, write `Module.glob (Module.app H A)` instead.
---
info: H.v.toGetter : Getter ℕ VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app H A)
-- EC: (glob Zed, G.w): abstract modules first
/--
warning: Your input `glob_vars (Module.app G Zed)` was rewritten to `(glob Zed, G.w)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app G Zed)`, write `Module.glob (Module.app G Zed)` instead.
---
info: (Module.glob Zed).pair G.w.toGetter : Getter (Module.Glob Zed × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app G Zed)
-- EC: (glob Ab, glob F)
/--
warning: Your input `glob_vars (Module.app F Ab)` was rewritten to `(glob Ab, glob F)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app F Ab)`, write `Module.glob (Module.app F Ab)` instead.
---
info: (Module.glob Ab).pair (Module.glob F) : Getter (Module.Glob Ab × Module.Glob F) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app F Ab)
-- EC: G.w: without its parameter
/--
warning: Your input `glob_vars G` was rewritten to `G.w`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `G`, write `Module.glob G` instead.
---
info: G.w.toGetter : Getter ℕ VariableAssignment
-/
#guard_msgs in
#check glob_vars G
-- EC: glob F
/--
info: Module.glob F : Getter (Module.Glob F) VariableAssignment
-/
#guard_msgs in
#check glob_vars F
-- EC: (glob F, C.x, D.z)
/--
warning: Your input `glob_vars (Module.app F D)` was rewritten to `(glob F, cnt, D.z)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app F D)`, write `Module.glob (Module.app F D)` instead.
---
info: (Module.glob F).pair (cnt.pair D.z.toGetter) : Getter (Module.Glob F × ℕ × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app F D)
-- EC: (glob A, G.w)
/--
warning: Your input `glob_vars (Module.app G (Module.app G A))` was rewritten to `(glob A, G.w)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(Module.app G (Module.app G A))`, write `Module.glob (Module.app G (Module.app G A))` instead.
---
info: (Module.glob A).pair G.w.toGetter : Getter (Module.Glob A × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars (Module.app G (Module.app G A))
/--
info: Module.glob F(B) : Getter (Module.Glob F(B)) VariableAssignment
-/
#guard_msgs in
#check Module.glob (Module.app F B)

end

/-- A concrete module calling a module of the section directly (EC's module calling a declared
module): that module's `glob` and its own variables. -/
global_var K.k : Nat

section
variable (A : Counter)

module K : Counter {
  proc incr () : Unit {
    _ <- call A.incr ();
    K.k <- 1;
    return ()
  };
  proc get () : Nat {
    return $K.k
  };
}

/--
warning: Your input `glob_vars (K A)` was rewritten to `(glob A, K.k)`, since this is how EasyCrypt parses `glob`. If you actually meant the globals of `(K A)`, write `Module.glob (K A)` instead.
---
info: (Module.glob A).pair K.k.toGetter : Getter (Module.Glob A × ℕ) VariableAssignment
-/
#guard_msgs in
#check glob_vars (K A)
end

end ModuleGlobSyntaxTest
