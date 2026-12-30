import GaudisCrypt.Syntax.ModuleSyntax

/-! # Tests for `ModuleSyntax` -/

open GaudisCrypt

namespace Experiment

/-

Define a toplevel command `moduletype` that would transform something like the following
to the sequence of commands given below between START and END. Of course, this should not be restricted to allowing only two fields (main, aux)
but an arbitrary number.


moduletype TestModuleTypeRep {
  main : Module (ModuleTypeRep.proc (procsig (String,Nat) -> Bool));
  module aux : Module (ModuleTypeRep.proc (procsig (Nat) -> String)) (ModuleTypeRep.unit));
}

-/

moduletype TestModule {
  -- module main : ModuleTypeRep.proc (procsig (String, Nat) -> Bool);
  proc main (String, Nat) -> Bool;
  module aux : .arr (.proc (procsig (Nat) -> String)) .unit;
}
#check TestModule.mk

/- With a *single* field the accessor is the identity and its `accessorModule` is `.abs (.var 0)` —
the one case where `accessorApply` has nothing left to normalise after the first `simp only`, which
is why its trailing steps are `try`s. -/
moduletype OneField {
  proc only (Nat) -> Bool;
}
#check OneField.only.utilities.apply_simp
#check OneField.only.utilities.expression_eq

/- ### `ModuleTypeRep` concrete syntax (`.proc`, `.arr`, `.prod`, `.unit`)

`ModuleTypeRep`'s constructors are written by dot notation wherever the expected type says so.
`procmod (…) -> R` is *not* one of them — it is the module **type** `Module.Proc (procsig (…) -> R)`
(see below), as `→ₘ`/`×ₘ` are `Module.Arr`/`Module.Prod` rather than `.arr`/`.prod`. -/

example : (.proc (procsig (Nat) -> String) : ModuleTypeRep)
    = ModuleTypeRep.proc (ProcedureSignature.mk [Nat] String) := rfl

example : (.arr (.proc (procsig (Nat) -> String)) .unit : ModuleTypeRep)
    = ModuleTypeRep.arr (ModuleTypeRep.proc (procsig (Nat) -> String)) ModuleTypeRep.unit := rfl

example : (.prod (.proc (procsig () -> Bool)) .unit : ModuleTypeRep)
    = ModuleTypeRep.prod (ModuleTypeRep.proc (procsig () -> Bool)) ModuleTypeRep.unit := rfl

-- `procsig` and the `moduletype` proc-field accept the `→` arrow spelling too
example : (procsig (Nat) → String) = procsig (Nat) -> String := rfl

moduletype UnicodeArrowField {
  proc f (Nat) → Bool;
  module g : .arr (.proc (procsig (Bool) → Nat)) .unit;
}

-- prints back in the concrete form
#check (.arr (.proc (procsig (Nat) -> String)) .unit : ModuleTypeRep)
#check (.arr (.prod .unit .unit) .unit : ModuleTypeRep)

/- ### Module-type concrete syntax (`→ₘ` = `Module.Arr`, `×ₘ` = `Module.Prod`) -/

example : (TestModule →ₘ TestModule ×ₘ TestModule) = Module.Arr TestModule
    (Module.Prod TestModule TestModule) := rfl

-- `×ₘ` binds tighter than `→ₘ`, and `→ₘ` is right-associative
example : (TestModule ×ₘ TestModule →ₘ TestModule →ₘ TestModule)
    = Module.Arr (Module.Prod TestModule TestModule) (Module.Arr TestModule TestModule) := rfl

-- `procmod (…) -> R` is the module type of a procedure, i.e. `Module.Proc (procsig (…) -> R)` —
-- so it composes with `→ₘ`/`×ₘ` (its return type binds tighter than a trailing operator)
example : (procmod (Nat) -> String) = Module.Proc (procsig (Nat) -> String) := rfl
example : (procmod (Nat) → String) = procmod (Nat) -> String := rfl
example : (TestModule →ₘ procmod (Nat) -> String)
    = Module.Arr TestModule (Module.Proc (procsig (Nat) -> String)) := rfl

axiom testMain : procmod (String, Nat) -> Bool
axiom testAux : Module (.arr (.proc (procsig (Nat) -> String)) .unit)

noncomputable
def myMod := TestModule.mk {main := testMain, aux := testAux}

theorem test : myMod.main = testMain := by
  simp [TestModule.main, myMod]

moduletype M2 {
  proc g() -> Unit;
  proc h() -> Unit;
}


/- ### `module` declarations -/

module X using (A : Module.Arr TestModule (procmod () → Unit), B : TestModule) : M2 {
  proc g() : Unit {
    _ <- call (Module.app A myMod) ();
    _ <- call (Module.app A myMod) ();   -- same callee ⇒ same hole
    _ <- call (myMod.main)  ("hello", 5);
    return ();
  };
  proc h() : Unit {
    return ();
  };
}

-- `g` calls the parameter `A` (⇒ one hole) and the closed module `myMod.main` (⇒ a plain call)
#check (X.g.procedure : proctype () -> Unit uses (() → Unit))
#check (X.h.procedure : proctype () -> Unit)
#print X.g.procedure
#print X
#print X.g

-- `g` uses `A` but not `B`, so `X.g` abstracts over `A` alone; `h` uses no parameter at all
#check (X.g : Module.Arr (Module.Arr TestModule (procmod () → Unit))
                (Module.Proc (procsig () -> Unit)))
#check (X.h : Module.Proc (procsig () -> Unit))
#print X.g
#print X

-- two parameters, two holes; `B.main` reaches the parameter through a `moduletype` accessor
module Y using (A : Module.Arr TestModule (procmod () → Unit), B : TestModule) : M2 {
  proc g() : Unit {
    _ <- call (B.main) ("hi", (3 : Nat));
    _ <- call (Module.app A myMod) ();
    return ();
  };
  proc h() : Unit { return (); };
}
#check (Y.g.procedure : proctype () -> Unit uses ((String, Nat) → Bool, () → Unit))
#check (Y.g : Module.Arr (Module.Arr TestModule (procmod () → Unit))
                (Module.Arr TestModule (Module.Proc (procsig () -> Unit))))
-- and it applies to modules of those types, in that order
#check fun (a : Module.Arr TestModule (procmod () → Unit)) (b : TestModule) =>
  (Module.app (Module.app Y.g a) b : Module.Proc (procsig () -> Unit))

-- `X` itself takes *all* the parameters — `B` too, which only `Y` uses — as one tuple
#check (X : Module.Arr (Module.Prod (Module.Arr TestModule (procmod () → Unit)) TestModule)
             M2)
#check (Y : Module.Arr (Module.Prod (Module.Arr TestModule (procmod () → Unit)) TestModule)
             M2)
#print X
-- it applies to a tuple of them, and the fields are then projected out with the `M2` accessors
#check fun (a : Module.Arr TestModule (procmod () → Unit)) (b : TestModule) =>
  (M2.g (Module.app X (Module.pair a b)) : Module.Proc (procsig () -> Unit))

-- `X.apply_simp` does that application: each field gets the parameters *it* uses (`g` gets `A`
-- alone, `h` none), so a projection out of an applied module reduces to an applied procedure
#print X.apply_simp
#print Y.apply_simp
example (a : Module.Arr TestModule (procmod () → Unit)) (b : TestModule) :
    M2.g (Module.app X (Module.pair a b))
      = (Module.app X.g a : Module.Proc (procsig () -> Unit)) := by
  simp only [M2.g, M2.mk, X.apply_simp, Module.fst_pair']
example (a : Module.Arr TestModule (procmod () → Unit)) (b : TestModule) :
    M2.h (Module.app X (Module.pair a b)) = (X.h : Module.Proc (procsig () -> Unit)) := by
  simp [M2.h, M2.mk]

-- `X.g.apply_simp` carries the application on down to a procedure: `X.g` applied to `A` is
-- `X.g.procedure` with its one hole filled by the callee that hole was made from
#check (X.g.apply_simp :
  ∀ (A : Module.Arr TestModule (procmod () → Unit)),
    Module.app X.g A
      = Module.proc (X.g.procedure.instantiate
          (Module.Proc.procedure (Module.app A myMod))))

-- `h` has no hole to fill — and hence no parameter to take: it *is* its procedure
#check (X.h.apply_simp : X.h = Module.proc X.h.procedure)

-- two holes: an instantiation is a tuple in declaration order, which is index order — the
-- *first*-declared hole is `HoleIndex.zero` and the first component of the tuple
#check (Y.g.apply_simp :
  ∀ (A : Module.Arr TestModule (procmod () → Unit)) (B : TestModule),
    Module.app (Module.app Y.g A) B
      = Module.proc (Y.g.procedure.instantiate
          (Module.Proc.procedure B.main, Module.Proc.procedure (Module.app A myMod))))

-- the two lemmas chain: projecting a field out of an applied `X` gets all the way to the procedure
example (a : Module.Arr TestModule (procmod () → Unit)) (b : TestModule) :
    M2.g (Module.app X (Module.pair a b))
      = Module.proc (X.g.procedure.instantiate
          (Module.Proc.procedure (Module.app a myMod))) := by
  simp [M2.g, M2.mk]

-- `X.g.procedure.apply_simp` takes the last step, from the `instantiate` to a hole-free procedure:
-- the body as declared, with the hole calls turned back into ordinary calls of `args <index>`
#check (X.g.procedure.apply_simp :
  ∀ (args : (HoleSigs.cons (procsig () → Unit) HoleSigs.empty).Instantiation),
    X.g.procedure.instantiate args
      = proc () : Unit {
          _ <- call (args.lookup HoleIndex.zero) ();
          _ <- call (args.lookup HoleIndex.zero) ();
          _ <- call (myMod.main.procedure) ("hello", (5 : Nat));
          return ();
        })

-- two holes: the *first*-declared one is `.zero`, the second is `.zero.succ`
#check (Y.g.procedure.apply_simp :
  ∀ (args : (HoleSigs.cons (procsig (String, Nat) → Bool)
        (HoleSigs.cons (procsig () → Unit) HoleSigs.empty)).Instantiation),
    Y.g.procedure.instantiate args
      = proc () : Unit {
          _ <- call (args.lookup HoleIndex.zero) ("hi", (3 : Nat));
          _ <- call (args.lookup HoleIndex.zero.succ) ();
          return ();
        })

-- nothing to fill: the lemma of a hole-free procedure is that procedure, unchanged
#check (X.h.procedure.apply_simp :
  ∀ (args : HoleSigs.empty.Instantiation),
    X.h.procedure.instantiate args = proc () : Unit { return (); })

/- ### An instantiation is a tuple

`HoleSigs.Instantiation` is the tuple of the procedures filling the holes, right-nested and in
declaration order — which is also index order, `HoleIndex.zero` being the first hole the body
declared.  A one-hole instantiation is its procedure rather than a pair, so there is no trailing
unit: one is written and read as an ordinary Lean tuple, in the order the calls appear. -/

noncomputable example (a : Procedure (procsig (String, Nat) -> Bool))
    (b : Procedure (procsig () -> Unit)) : Procedure (procsig () -> Unit) :=
  Y.g.procedure.instantiate (a, b)

-- `Y.g` calls the `(String, Nat) → Bool` hole first, so `a` is `HoleIndex.zero` and comes first
example (a : Procedure (procsig (String, Nat) -> Bool)) (b : Procedure (procsig () -> Unit)) :
    (Y.g.procedure.instantiate (a, b)).body
      = (Y.g.procedure.instantiate (a, b)).body := by
  simp only [Y.g.procedure.apply_simp]

example (args : (HoleSigs.cons (procsig (String, Nat) → Bool)
      (HoleSigs.cons (procsig () → Unit) HoleSigs.empty)).Instantiation) :
    args.lookup HoleIndex.zero = args.1 ∧ args.lookup HoleIndex.zero.succ = args.2 :=
  ⟨rfl, rfl⟩

-- and now all three families chain: a field of an applied `X` all the way to a plain `Procedure`.
-- The last of them, `X.g.procedure.apply_simp`, has to be named: it is deliberately not `@[simp]`,
-- since its right-hand side is the whole procedure body.
-- (`Module.Proc.procedure (Module.app …)` rather than `(Module.app …).procedure`: written prefix,
-- the expected type `Module (.proc _)` reaches `Module.app`'s result type before `a`'s type does,
-- which is how the generated lemmas spell it — the two are defeq but not syntactically equal.)
example (a : Module.Arr TestModule (procmod () → Unit)) (b : TestModule) :
    M2.g (Module.app X (Module.pair a b))
      = Module.proc (proc () : Unit {
          _ <- call (Module.Proc.procedure (Module.app a myMod)) ();
          _ <- call (Module.Proc.procedure (Module.app a myMod)) ();
          _ <- call (Module.Proc.procedure myMod.main) ("hello", (5 : Nat));
          return ();
        }) := by
  simp [M2.g, M2.mk, X.g.procedure.apply_simp]

-- `M2.g.mk_simp`, the `@[simp]` lemma the `moduletype` command emits per field: it is what carries
-- an `apply_simp` (whose right-hand side is an `M2.mk`) on to the field actually being read
#check (M2.g.mk_simp : ∀ s : M2.Structure, M2.g (M2.mk s) = s.g)
#check (M2.h.mk_simp : ∀ s : M2.Structure, M2.h (M2.mk s) = s.h)
example (a : Module.Arr TestModule (procmod () → Unit)) (b : TestModule) :
    M2.g (Module.app Y (Module.pair a b))
      = (Module.app (Module.app Y.g a) b : Module.Proc (procsig () -> Unit)) := by
      simp only [Y.apply_simp, M2.g.mk_simp]
-- it is `@[simp]`, so it also fires on its own
example (s : M2.Structure) : M2.h (M2.mk s) = s.h := by simp


def M3 := M2

-- the parameter list is optional; without it `X` is the module type itself …
module NoParams : M2 {
  proc g() : Unit { return (); };
  proc h() : Unit { return (); };
}
#check (NoParams.g.procedure : proctype () -> Unit)
#check (NoParams.g : Module.Proc (procsig () -> Unit))
#check (NoParams : M2)
-- (no `NoParams.apply_simp`: with no parameter list there is nothing to apply `NoParams` to)
#check X.apply_simp

-- … whereas an empty one still makes it a function, of the empty tuple
module EmptyParams using () : M2 {
  proc g() : Unit { return (); };
  proc h() : Unit { return (); };
}
#check EmptyParams.apply_simp
#check (EmptyParams : Module.Arr Module.Unit M2)

-- the module type is optional too; without it `X` gets the module type `X.ModuleType`, declared
-- with it (`moduletype X.ModuleType { proc g () -> Unit; proc h () -> Bool; }`)
module NoType using (A : Module.Arr TestModule (procmod () → Unit)) {
  proc g() : Unit {
    _ <- call (Module.app A myMod) ();
    return ();
  };
  proc h() : Bool { return true; };
}
#check (NoType : Module.Arr (Module.Arr TestModule (procmod () → Unit)) NoType.ModuleType)
-- and `apply_simp` builds the record with its `mk`
#print NoType.apply_simp
example (a : Module.Arr TestModule (procmod () → Unit)) :
    NoType.ModuleType.g (Module.app NoType a) = Module.app NoType.g a :=
  by simp

-- three parameters, so `apply_simp`'s proof has to get through the deeper projections
-- `fst (snd t)` and `snd (snd t)` — and `g` takes two of them, in declaration order
module Deep using (A : Module.Arr TestModule (procmod () → Unit), B : TestModule,
                   C : Module.Arr TestModule (procmod () → Unit)) : M2 {
  proc g() : Unit {
    _ <- call (Module.app C myMod) ();
    _ <- call (Module.app A myMod) ();
    return ();
  };
  proc h() : Unit {
    _ <- call (B.main) ("hi", (3 : Nat));
    return ();
  };
}
#check (Deep.apply_simp :
  ∀ (A : Module.Arr TestModule (procmod () → Unit)) (B : TestModule)
    (C : Module.Arr TestModule (procmod () → Unit)),
  Module.app Deep (Module.pair A (Module.pair B C))
    = M2.mk { g := Module.app (Module.app Deep.g A) C, h := Module.app Deep.h B })

-- `g` takes two of the three parameters, so its `apply_simp` binds those two — and has to β-reduce
-- twice, with the argument of the first β sitting under the second binder in between
#check (Deep.g.apply_simp :
  ∀ (A : Module.Arr TestModule (procmod () → Unit))
    (C : Module.Arr TestModule (procmod () → Unit)),
    Module.app (Module.app Deep.g A) C
      = Module.proc (Deep.g.procedure.instantiate
          (Module.Proc.procedure (Module.app C myMod),
           Module.Proc.procedure (Module.app A myMod))))

-- one `using` binder may name several parameters of the same module type, exactly as writing
-- them out one by one does
module SharedType using (A B : TestModule) : M2 {
  proc g() : Unit {
    _ <- call (A.main) ("hi", (3 : Nat));
    _ <- call (B.main) ("ho", (4 : Nat));
    return ();
  };
  proc h() : Unit { return (); };
}
#check (SharedType : Module.Arr (Module.Prod TestModule TestModule) M2)
#check (SharedType.g :
  Module.Arr TestModule (Module.Arr TestModule (Module.Proc (procsig () -> Unit))))

module NoTypeNoParams {
  proc g() : Unit { return (); };
}
-- a one-procedure module is a record too, of type `NoTypeNoParams.ModuleType`
#check (NoTypeNoParams : NoTypeNoParams.ModuleType)

-- a procedure module called in a block of statements outside a `module` (EasyCrypt's
-- `x <@ M.f(a)` in a `transitivity` block): its procedure is called, `(M).procedure` by hand
example : (GaudiProg[ call NoTypeNoParams.g (); ] : Stmt) =
    GaudiProg[ call (NoTypeNoParams.g).procedure (); ] :=
  rfl
-- a procedure is called as it is
example (p : Procedure (procsig () -> Unit)) :
    (GaudiProg[ call p (); ] : Stmt) = StmtWithHoles.call Setter.throwaway p GaudiExpr[ () ] :=
  rfl


/- ### Lean parameters

Both commands take ordinary Lean binders between the name and the rest of the header.  Every
generated declaration is abstracted over them, and refers to its siblings with them applied. -/

moduletype Sized (n : Nat) {
  proc gen () -> (Fin (n+1));
  proc use (Fin (n+1)) -> Bool;
}

-- `n` reaches the field types, and the generated declarations pass it to one another
#check (Sized.gen : (n : Nat) → Sized n → Module.Proc (procsig () -> (Fin (n+1))))
#check (Sized.mk_destruct :
  ∀ (n : Nat) (s : Sized.Structure n), Sized.structure n (Sized.mk n s) = s)
-- `mk_simp` carries the parameters the same way, and still fires from its `@[simp]` alone
#check (Sized.gen.mk_simp :
  ∀ (n : Nat) (s : Sized.Structure n), Sized.gen n (Sized.mk n s) = s.gen)
example (n : Nat) (s : Sized.Structure n) : Sized.use n (Sized.mk n s) = s.use := by simp

-- implicit and instance parameters too; `Poly.typeRep` needs `α` passed to it *by name*, since
-- `@` would also expose any auto-included section variable
moduletype Poly {α : Type} [Inhabited α] {
  proc gen () -> α;
  proc use (α) -> Bool;
}
#check (Poly.typeRep : {α : Type} → [Inhabited α] → ModuleTypeRep)

-- Lean parameters and module parameters at once: `n` before `using`, `S` after it
module Twice (n : Nat) using (S : Sized n) {
  proc main() : Bool {
    var x : Fin (n+1);
    var b : Bool;
    x <- call S.gen ();
    b <- call S.use ($x);
    return $b
  };
}
#check (Twice : (n : Nat) → Module.Arr (Sized n) (Twice.ModuleType n))
#check (Twice.main.apply_simp : ∀ (n : Nat) (S : Sized n),
  Module.app (Twice.main n) S = Module.proc ((Twice.main.procedure n).instantiate
    (Module.Proc.procedure (Sized.gen n S), Module.Proc.procedure (Sized.use n S))))

-- Lean parameters with no `using`: the module is a function, but not a module function
module Fixed (k : Nat) {
  proc main(y : Fin (k+1)) : (Fin (k+1)) { return $y };
}
#check (Fixed : (k : Nat) → Fixed.ModuleType k)

/- A Lean parameter may be named after one of the binders the commands invent for themselves —
the module an accessor takes, the record `mk` takes, the expression a `proj` takes, a hole
instantiation, the empty parameter tuple.  Those are hygienic, so it cannot capture them; before
they were, a `moduletype Foo (m : Nat)` produced `def Foo.gen (m : Nat) (m : Foo (m := m)) : …`,
whose field type read the module where it wanted the number, and the whole batch failed. -/
moduletype AllTheNames (m : Nat) (s : Nat) (e : Nat) (args : Nat) (t : Nat) {
  proc gen () -> (Fin (m + s + e + args + t + 1));
  proc use (Fin (m + s + e + args + t + 1)) -> Bool;
}
#check (AllTheNames.gen : (m s e args t : Nat) → AllTheNames m s e args t →
  Module.Proc (procsig () -> (Fin (m + s + e + args + t + 1))))

module UsesThemToo (args : Nat) using (S : OneField) {
  proc main() : Bool {
    var b : Bool;
    b <- call S.only (args);
    return $b
  };
}
#check (UsesThemToo : (args : Nat) → Module.Arr OneField (UsesThemToo.ModuleType args))

/- ### Section variables

A Lean parameter may come from a section `variable`, and is then not written on the declaration at
all: one a declaration mentions anywhere — a field type, a procedure body, the type of a module
parameter — becomes a parameter of it, in front of the ones it does write, together with the
instance variables that are about it.  A variable it does not mention stays out, and so does one
whose name it binds itself. -/
section
variable {α : Type} [Inhabited α] (k : Nat) (untouched : Bool)

moduletype Boxed {
  proc gen () -> α;
  proc use (α) -> (Fin (k+1));
}
-- `α` and `k` are mentioned, `[Inhabited α]` comes along with `α`, `untouched` stays out
#check (Boxed.typeRep : {α : Type} → [Inhabited α] → (k : Nat) → ModuleTypeRep)

module Unbox using (S : Boxed (α := α) k) {
  proc main() : (Fin (k+1)) {
    var x : α;
    var i : Fin (k+1);
    x <- call S.gen ();
    i <- call S.use ($x);
    return $i
  };
}
#check (Unbox : {α : Type} → [Inhabited α] → (k : Nat) →
  Module.Arr (Boxed (α := α) k) (Unbox.ModuleType k))

-- a written binder wins over the section variable of the same name: one `k`, not two
moduletype Shadow (k : Nat) {
  proc gen () -> (Fin (k+1));
  proc use (Fin (k+1)) -> Bool;
}
#check (Shadow.typeRep : (k : Nat) → ModuleTypeRep)

end

-- a module parameter hides the section variable of its name too (EasyCrypt: the parameter `D` of
-- a local module in a section that declares a module `D`): `Hides` takes no Lean parameter
section
variable (S : Shadow 0)

module Hides using (S : Shadow 1) {
  proc main () : Bool {
    var i : Fin (1+1);
    var b : Bool;
    i <- call S.gen ();
    b <- call S.use ($i);
    return $b
  };
}
#check (Hides : Module.Arr (Shadow 1) Hides.ModuleType)

end

/- ### A parameterised `moduletype` as a declared type

`module X … : T` builds the record of its procedures with `T.mk { f₁ := …, … }` when `T` is a
`moduletype` with exactly these fields, and with an anonymous nest of `Module.pair`s otherwise
(`moduletypeMk?`).  A parameterised `T` is written applied — `: (Sized n)` — and its constructor
takes the same arguments, `Sized.mk n`, the command having given `T` and `T.mk` the same binders. -/

module MkSized (n : Nat) : (Sized n) {
  proc gen() : (Fin (n+1)) { return 0 };
  proc use(_x : Fin (n+1)) : Bool { return true };
}
-- the named form is what makes this reduce: a `Module.pair` record has no `Sized.gen` to project
example (n : Nat) : Sized.gen n (MkSized n) = MkSized.gen n := by
  simp only [MkSized, Sized.gen, Sized.mk, Module.fst_pair']

-- all-implicit parameters have to be passed by name, which reaches the constructor unchanged
module MkPoly {α : Type} [Inhabited α] : (Poly (α := α)) {
  proc gen() : α { return (default : α) };
  proc use(_x : α) : Bool { return true };
}
example {α : Type} [Inhabited α] : Poly.use (MkPoly (α := α)) = MkPoly.use (α := α) := by
  simp only [MkPoly, Poly.use, Poly.mk, Module.snd_pair', Module.fst_pair']

-- and with module parameters as well, so that `apply_simp`'s right-hand side is the record too
module WrapSized (n : Nat) using (S : Sized n) : (Sized n) {
  proc gen() : (Fin (n+1)) { var r : Fin (n+1); r <- call S.gen (); return $r };
  proc use(x : Fin (n+1)) : Bool { var b : Bool; b <- call S.use ($x); return $b };
}
#check (WrapSized.apply_simp : ∀ (n : Nat) (S : Sized n),
  Module.app (WrapSized n) S
    = Sized.mk n { gen := Module.app (WrapSized.gen n) S,
                   use := Module.app (WrapSized.use n) S })

/- ### The generated `@[simp]` lemmas are found at a *reducible* instantiation

A generated lemma is stated over the declaration's Lean parameters, and simp files it under a
discrimination key computed at reducible transparency.  Instantiate such a parameter with a
`@[reducible]` definition and the goal's key has the field types already reduced past the parameter
— a different key, so the lemma would silently not be retrieved.  The commands keep those positions
out of the key with `no_index` (see `ModuleSyntax.lean`); these are the regression tests.

Each example is `X = X`, which `simp only` closes either way — what is being checked is the absence
of "This simp argument is unused", i.e. that the lemma was retrieved at all. -/

@[reducible] def three : Nat := 3

example (s : Sized.Structure three) : Sized.gen three (Sized.mk three s)
    = Sized.gen three (Sized.mk three s) := by simp only [Sized.gen.mk_simp]
example (s : Sized.Structure three) : Sized.structure three (Sized.mk three s)
    = Sized.structure three (Sized.mk three s) := by simp only [Sized.mk_destruct]
example (m : Sized three) : Sized.mk three (Sized.structure three m)
    = Sized.mk three (Sized.structure three m) := by simp only [Sized.destruct_mk]
example (S : Sized three) : Module.app (WrapSized three) S
    = Module.app (WrapSized three) S := by simp only [WrapSized.apply_simp]
example (S : Sized three) : Module.app (WrapSized.gen three) S
    = Module.app (WrapSized.gen three) S := by simp only [WrapSized.gen.apply_simp]
example (holeArgs : (HoleSigs.cons (procsig () -> (Fin (three+1))) HoleSigs.empty).Instantiation) :
    (WrapSized.gen.procedure three).instantiate holeArgs
      = (WrapSized.gen.procedure three).instantiate holeArgs := by
  simp only [WrapSized.gen.procedure.apply_simp]

/- A comma-separated group is what the module parameters used to look like, and is not a Lean
binder list; it is rejected by name rather than by the parser complaining about the comma. -/
/--
error: module: a comma-separated group is not a Lean parameter list.  If these are the module parameters, write them after `using`.
-/
#guard_msgs(error, drop info) in
module Grouped (A : TestModule, B : TestModule) {
  proc g() : Unit { return (); };
}

/- A single module-typed Lean parameter *is* a Lean binder list, so it elaborates — with a
warning, since it is much more likely to be a module parameter written without `using`. -/
/--
warning: module: the Lean parameter `A` has a module type (TestModule).  If it is meant to be a module parameter, write it after `using`.

Disable this warning with `set_option linter.gaudisCrypt.using false`.
-/
#guard_msgs(warning, drop info) in
module Warned (A : TestModule) {
  proc g() : Unit { return (); };
}

-- and the option turns it off (no expected message: any warning here would fail the check)
#guard_msgs(drop info) in
set_option linter.gaudisCrypt.using false in
module Quiet (A : TestModule) {
  proc g() : Unit { return (); };
}


/- ### Hole names

A hole is named after the callee it was made from — `S.gen` gives the hole `S_gen` — so that a
printed procedure says which call each of its holes stands for.  A callee with no name to take
(an applied one, as in `X` and `Deep` above) falls back to `_holeᵢ`, and a name already in use —
by a parameter, a local, or an earlier hole — gets a `2`, `3`, … appended. -/
module HoleNames using (S : TestModule, T : TestModule) : M2 {
  proc g() : Unit {
    var S_main : Bool;
    S_main <- call (S.main) ("hi", (3 : Nat));
    _ <- call (T.main) ("ho", (4 : Nat));
    return ();
  };
  proc h() : Unit { return (); };
}

/--
info: def Experiment.HoleNames.g.procedure : proctype () → Unit uses ((String, ℕ) → Bool, (String, ℕ) → Bool) :=
proc () uses (S_main2 : (String, ℕ) → Bool, T_main : (String, ℕ) → Bool) : Unit {
    var S_main : Bool;
    S_main <- call S_main2 ("hi", 3);
    call T_main ("ho", 4);
    return ()
}
-/
#guard_msgs in
#print HoleNames.g.procedure

/- ### Named parameters and `@[gaudiProcParamNames]`

A `proc` field of a `moduletype` may name its arguments, and a `module`'s procedures name them
anyway.  A `ProcedureSignature` records types only, so the names go into the
`@[gaudiProcParamNames]` attribute on the declaration that names the procedure — the accessor
`MT.f`, and a `module`'s `X.f` and `X.f.procedure`.  That is what lets notation about a
procedure bind its parameters by name even when the procedure is abstract (a field of an
arbitrary module of a declared module type has no body to read names off). -/

moduletype NamedParams {
  proc commit (h : Nat, m : Bool) -> Bool;
  proc gen () -> Nat;
  proc unnamed (Nat) -> Nat;
  module plain : ModuleTypeRep.unit;
}

module NamedProcs {
  proc p (a b : Nat) : Nat { return $a; };
}

open Lean in
/--
info: NamedParams.commit: (some #[h, m])
NamedParams.gen: (some #[])
NamedParams.unnamed: none
NamedParams.plain: none
NamedProcs.p: (some #[a, b])
NamedProcs.p.procedure: (some #[a, b])
-/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  for d in [``NamedParams.commit, ``NamedParams.gen, ``NamedParams.unnamed,
            ``NamedParams.plain, ``NamedProcs.p, ``NamedProcs.p.procedure] do
    IO.println s!"{d.replacePrefix `Experiment .anonymous}: \
      {gaudiProcParamNamesAttr.getParam? env d}"

-- the names are documentation for the *signature*: it holds only the types, and prints that way
example : (NamedParams.typeRep) = (NamedParams.typeRep) := rfl
#check (NamedParams.commit : NamedParams → procmod (Nat, Bool) -> Bool)

-- naming only some of a field's parameters records nothing, and says so
/--
warning: only some parameters of this procedure are named; names are recorded only if all are
---
info: Defined:
def PartlyNamed.typeRep — the underlying ModuleTypeRep
def PartlyNamed — the module type itself
instance instIsModulePartlyNamed — its IsModule instance
structure PartlyNamed.Structure — the record of its fields
def PartlyNamed.f — the field f
def PartlyNamed.f.utilities — that field as a module, and the lemmas about it
@[simp] lemma PartlyNamed.f.mk_simp — that field of a module built by mk
def PartlyNamed.vars — the field vars
def PartlyNamed.vars.utilities — that field as a module, and the lemmas about it
@[simp] lemma PartlyNamed.vars.mk_simp — that field of a module built by mk
def PartlyNamed.mk — the module built from a record
@[simp] lemma PartlyNamed.mk_globals — the globals of a module built by mk
def PartlyNamed.structure — the record of a module's fields
@[simp] lemma PartlyNamed.mk_destruct — round-trip: destructing a built module
@[simp] lemma PartlyNamed.destruct_mk — round-trip: rebuilding a destructed module

(Click to insert `#check symbolname`.)
-/
#guard_msgs in
moduletype PartlyNamed {
  proc f (h : Nat, Bool) -> Bool;
}

open Lean in
/-- info: none -/
#guard_msgs in
#eval show CoreM _ from do
  return gaudiProcParamNamesAttr.getParam? (← getEnv) ``PartlyNamed.f

/- ### Procedure aliases (`proc f = c;`)

EasyCrypt's `proc f = M.g`: `f` is the procedure `c` itself, not a procedure calling it.  `X.f` is
`c` abstracted over the module parameters it uses, and `X.f.apply_simp` gives `c` back. -/

-- an alias of a parameter's procedure, as the whole of a module
module Fwd using (S : OneField) : OneField {
  proc only = S.only;
}

/-- info: Experiment.Fwd.only.apply_simp (S : OneField) : Module.app Fwd.only S = S.only -/
#guard_msgs in
#check Fwd.only.apply_simp

-- the module, applied, has the parameter's procedure as its field: `simp` gets there with the
-- module's lemma, the field lemma, and the alias's lemma
example (S : OneField) : OneField.only (Module.app Fwd S) = OneField.only S := by
  simp only [Fwd.apply_simp, OneField.only.mk_simp, Fwd.only.apply_simp]

-- aliases and ordinary procedures in one module, and an alias of a sibling of the parameter
module Mixed using (A : M2) : M2 {
  proc g = A.h;
  proc h() : Unit {
    _ <- call (A.g) ();
    return ();
  };
}

/-- info: Experiment.Mixed.g.apply_simp (A : M2) : Module.app Mixed.g A = A.h -/
#guard_msgs in
#check Mixed.g.apply_simp

example (A : M2) : M2.g (Module.app Mixed A) = A.h := by
  simp only [Mixed.apply_simp, M2.g.mk_simp, Mixed.g.apply_simp]

-- an alias of a functor applied: to a closed module, and to another parameter
module Applied using (A : Module.Arr TestModule (procmod () → Unit), B : TestModule) {
  proc closed = Module.app A myMod;
  proc open_ = Module.app A B;
}

/--
info: Experiment.Applied.closed.apply_simp (A : TestModule →ₘ procmod () → Unit) :
  Module.app Applied.closed A = Module.app A myMod
-/
#guard_msgs in
#check Applied.closed.apply_simp

/--
info: Experiment.Applied.open_.apply_simp (A : TestModule →ₘ procmod () → Unit) (B : TestModule) :
  Module.app (Module.app Applied.open_ A) B = Module.app A B
-/
#guard_msgs in
#check Applied.open_.apply_simp

-- an alias of a closed procedure: the procedure itself, by definition
module Closed {
  proc main = myMod.main;
}

/-- info: Experiment.Closed.main.apply_simp : Closed.main = myMod.main -/
#guard_msgs in
#check Closed.main.apply_simp

-- the alias is tagged (it has no `.procedure`), and takes the parameter names its callee records
module NamedAlias using (S : NamedParams) {
  proc commit = S.commit;
}

open Lean in
/--
info: Fwd.only: true none
Mixed.g: true (some #[])
Mixed.h: true (some #[])
NamedAlias.commit: true (some #[h, m])
Closed.main: true none
-/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  for d in [``Fwd.only, ``Mixed.g, ``Mixed.h, ``NamedAlias.commit, ``Closed.main] do
    IO.println s!"{d.replacePrefix `Experiment .anonymous}: {isModuleProc env d} \
      {gaudiProcParamNamesAttr.getParam? env d}"

-- a callee through a Lean definition that builds a module from a procedure module applied to the
-- parameter, passed on to a functor (the first SHA-3 port's `Valid2`): read through when the alias
-- is built, named in its lemma, and the two are not compared — the error says to make it a
-- `module`
module Inner using (S : OneField) {
  proc only (n : Nat) : Bool {
    var b : Bool;
    b <- call S.only ($n);
    return $b
  };
}
noncomputable def Rewrapped (S : OneField) : OneField :=
  OneField.mk { only := Module.app Inner.only S }
module Outer using (T : OneField) : OneField {
  proc only (n : Nat) : Bool {
    var b : Bool;
    b <- call T.only ($n);
    return !$b
  };
}

/--
error: module: could not prove that the alias `ThroughDef.only`, applied, is its callee.  If the callee goes through a Lean definition that builds a module (`T.mk …`), declare that definition as a `module` instead.

Tactic `apply` failed: could not unify the conclusion of `@ModuleExpression.reduce_snd_congr`
  (ModuleExpression.snd ?a).reduce = (ModuleExpression.snd ?c).reduce
with the goal
  (Outer.expression.app ((Inner.only.expression.app S.expression).pair (ModuleExpression.varset ∅))).fst.reduce =
    (Outer.expression.app (Rewrapped S).expression).fst.reduce

Note: The full type of `@ModuleExpression.reduce_snd_congr` is
  ∀ {a c : ModuleExpression}, a.reduce = c.reduce → a.snd.reduce = c.snd.reduce

S : OneField
⊢ (Outer.expression.app ((Inner.only.expression.app S.expression).pair (ModuleExpression.varset ∅))).fst.reduce =
    (Outer.expression.app (Rewrapped S).expression).fst.reduce
-/
#guard_msgs(error, drop info) in
module ThroughDef using (S : OneField) {
  proc only = OneField.only (Module.app Outer (Rewrapped S));
}

-- the callee has to be a procedure
/--
error: module: `proc aux = …;` is an alias of a procedure, but
  S.aux
is a module of type
  GaudisCrypt.Module ((ModuleTypeRep.proc (procsig (ℕ) → String)).arr ModuleTypeRep.unit)
-/
#guard_msgs(error, drop info) in
module NotAProc using (S : TestModule) {
  proc aux = S.aux;
}

end Experiment

/-! ### Module variables (`var x : T;`)

`module X { var x : T; … }` declares the global variable `X.x` (named as `global_var` would name
it), and its varset is the last component of `X`'s record (the field `vars` of a `moduletype`).
`X.globals_eq` lists the globals of `X`: its own variables, and those its procedures use (callees'
included). -/

namespace ModuleVarTest

moduletype Counter {
  proc incr () -> Unit;
  proc get () -> Nat;
}

global_var other : Nat

module C : Counter {
  var x : Nat;
  var unused : Bool;
  proc incr () : Unit { C.x <- $C.x + $other; return () };
  proc get () : Nat { return $x };
}

-- `$x` inside `C` is `C.x`; the variable name of `C.x` is `C.x.var`
example : C.x = varLens C.x.var := rfl
example : Counter.vars C = Module.varset {C.x.var, C.unused.var} := by
  simp only [C, Counter.vars.mk_simp]
-- a declared variable counts even if no procedure uses it
example : globalsOfModule C = {C.x.var, C.unused.var, other.var} := C.globals_eq

-- a module without variables: `vars` keeps its default
module D : Counter {
  proc incr () : Unit { _ <- call C.incr (); return () };
  proc get = C.get;
}
example : globalsOfModule D = {C.x.var, other.var} := D.globals_eq
-- (`D.vars` exists all the same)
example : D.vars = Module.varset ∅ := rfl

-- a functor: the parameters contribute nothing, the callees that are not parameters do
module G using (O : Counter) : Counter {
  var w : Nat;
  proc incr () : Unit { _ <- call O.incr (); G.w <- 3; return () };
  proc get () : Nat { _ <- call C.incr (); return $G.w };
}
example : globalsOfModule G = {G.w.var, C.x.var, other.var} := G.globals_eq

module H using (O : Counter, P : Counter) : Counter {
  proc incr () : Unit { _ <- call O.incr (); _ <- call P.incr (); return () };
  proc get = P.get;
}
example : globalsOfModule H = ∅ := H.globals_eq

-- the per-procedure lemmas it is computed from
example : G.incr.procedure.globals = {G.w.var} := G.incr.procedure.globals_eq

-- a module without a module type: `module X { … }` is `moduletype X.ModuleType { … }` followed by
-- `module X : X.ModuleType { … }`
module Anon1 { proc f () : Nat { return 1 }; }
example : (Anon1 : Anon1.ModuleType) = Anon1.ModuleType.mk { f := Anon1.f } := rfl
module Anon2 { var q : Nat; proc f () : Nat { return $Anon2.q }; }
example : (Anon2 : Anon2.ModuleType) =
    Anon2.ModuleType.mk { f := Anon2.f, vars := Module.varset {Anon2.q.var} } := rfl
-- an alias, and a procedure without its return type: their signatures are inferred
module Anon3 using (O : Counter) {
  proc get = O.get;
  proc three () { return 3 };
}
#check (Anon3.ModuleType.get : Anon3.ModuleType → procmod () → Nat)
#check (Anon3.ModuleType.three : Anon3.ModuleType → procmod () → Nat)
example : Anon2.vars = Module.varset {Anon2.q.var} := rfl
example : globalsOfModule Anon2 = {Anon2.q.var} := Anon2.globals_eq

-- A single-procedure functor returns a record, including its variable set.
moduletype Runner {
  proc run () → Nat;
}

module ReadBoth using (O : Counter, P : Counter) : Runner {
  proc run () : Nat {
    var n : Nat;
    _ <- call O.incr ();
    n <- call P.get ();
    return $n + $other
  };
}
#check (ReadBoth : Counter ×ₘ Counter →ₘ Runner)
example : globalsOfModule ReadBoth = {other.var} := ReadBoth.globals_eq

-- A hole filled with an abstract functor applied to another functor leaves nested
-- reductions. Its globals are bounded by those of the functor and its argument.
set_option linter.gaudisCrypt.using false in
module Wrap (A : Counter →ₘ Runner) using (O : Counter) : Runner {
  proc run () : Nat {
    var n : Nat;
    n <- call (Runner.run (Module.app A (Module.app G O))) ();
    return $n
  };
}
example (A : Counter →ₘ Runner) :
    globalsOfModule (Wrap A) ⊆ {G.w.var, C.x.var, other.var} ∪ globalsOfModule A :=
  Wrap.globals_subset A

end ModuleVarTest
