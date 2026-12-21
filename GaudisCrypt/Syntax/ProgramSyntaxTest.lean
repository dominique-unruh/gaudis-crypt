import GaudisCrypt.Syntax.ProgramSyntax

/-! # Tests for `ProgramSyntax` -/

/-! ## Experiments for programs -/

namespace GaudisCrypt.ProgTest

open GaudisCrypt

axiom a : Lens Nat VariableAssignment
axiom b : Lens Nat VariableAssignment
axiom c : Lens Bool VariableAssignment
axiom d : Lens Nat VariableAssignment

-- `Lens.pair` needs disjointness of the paired lenses (resolved at the concrete lenses).
-- For nested tuples `(a, b), d` the `disjoint3'` instance derives
-- `Lens.Disjoint (a.pair b) d` from the pairwise ones.
axiom a_b_disjoint : Lens.Disjoint a b
axiom a_d_disjoint : Lens.Disjoint a d
axiom b_d_disjoint : Lens.Disjoint b d
attribute [instance] a_b_disjoint a_d_disjoint b_d_disjoint

noncomputable def prog_assign : Stmt := GaudiProg[
  a <- $a + 1;
  b <- $a + $b;
]

noncomputable def prog_if : Stmt := GaudiProg[
  if ($a == $b) {
    a <- 0;
  } else {
    a <- $b;
  }
]

noncomputable def prog_while : Stmt := GaudiProg[
  while ($a == 0) {
    a <- $a + 1;
  }
]

noncomputable def prog_sample : Stmt := GaudiProg[
  c <$ GaudisCrypt.SubProbability.uniform;
]

noncomputable def split : Stmt := GaudiProg[
  (a,b) <- (1,2);
]

noncomputable def split2 : Stmt := GaudiProg[
  a,b <- (1,2);
]

noncomputable def split3 : Stmt := GaudiProg[
  (a,b),d <- ((1,3),2);
]


#check @prog_assign
#print prog_if

/- ### Procedures -/

-- one param, no locals, return type inferred
noncomputable def proc_inc := proc (x : Nat) {
  return $x + 1
}
#check @proc_inc

-- params + a local + body + explicit return type
noncomputable def proc_sum := proc (x : Nat, y : Nat) : Nat {
  var u : Nat;
  u <- $x + $y;
  return $u
}
#print proc_sum

-- no params, a local, control flow, writes to a global
noncomputable def proc_loop := proc () {
  var i : Nat;
  i <- 0;
  while ($i == 0) {
    i <- $i + 1;
    a <- $a + $i;
  }
  return $i
}
#check @proc_loop

/- ### Procedure calls -/

-- store the result of a one-argument call
noncomputable def prog_call : Stmt := GaudiProg[
  a <- call proc_inc ($a);
]
#print prog_call

-- a two-argument call (the argument tuple matches the callee's `ParamType`)
noncomputable def prog_call2 : Stmt := GaudiProg[
  a <- call proc_sum ($a, $b);
]

-- discard the result (uses `Lens.throwaway`); `()` still required
noncomputable def prog_call_void : Stmt := GaudiProg[
  call proc_inc ($a);
]
#check @prog_call_void

/- ### Holes (adversary placeholders) -/

-- A `uses` clause declares holes; `call A (…)` on a hole name becomes `StmtWithHoles.hole`.
noncomputable def proc_with_hole := proc (x : Nat) uses (A : (Nat) → Nat) : Nat {
  var y : Nat;
  y <- call A ($x);          -- hole call (A is a HoleIndex)
  return $y
}
#print proc_with_hole

-- two holes + a concrete procedure call, mixed in one body
noncomputable def proc_two_holes := proc (x : Nat) uses (A : (Nat) → Bool, B : (Bool) → Nat) {
  var u : Bool;
  var v : Nat;
  u <- call A ($x);          -- hole A
  v <- call B ($u);          -- hole B
  v <- call proc_inc ($v);   -- concrete procedure (still `call`)
  call A ($v);               -- discarded hole result
  return $v
}
#check @proc_two_holes
#print proc_two_holes

/- ### Procedure *type* syntax -/

-- `proctype (…) -> W` is `Procedure { params := […], ret := W }`
example : (proctype (Nat, Bool) -> Nat) = Procedure { params := [Nat, Bool], ret := Nat } := rfl
#check (proc_inc : proctype (Nat) -> Nat)
#check (proc_sum : proctype (Nat, Nat) -> Nat)

-- `proctype (…) -> W uses (…)` is the corresponding `ProcedureWithHoles`
#check (proc_two_holes : proctype (Nat) -> Nat uses ((Nat) → Bool, (Bool) → Nat))
#check (proc_with_hole : proctype (Nat) -> Nat uses ((Nat) → Nat))

-- the types also print back as `proctype …` (unexpanders)
#check proctype (Nat) -> Nat
#check proctype (Nat, Bool) -> Nat uses ((Nat) → Bool, (Bool) → Nat)

-- `procsig (…) -> W` is the bare signature; `Procedure (procsig …) = proctype …`
example : (procsig (Nat, Bool) -> Nat) = ({ params := [Nat, Bool], ret := Nat } : ProcedureSignature) :=
  rfl
example : Procedure (procsig (Nat) -> Nat) = proctype (Nat) -> Nat := rfl
#check procsig (Nat, Bool) -> Nat
#check ProcedureSignature.mk [String,String] Nat
#check Procedure (ProcedureSignature.mk [String,String] Nat)
#check ProcedureWithHoles (.cons (procsig () -> Unit) .empty) (ProcedureSignature.mk [String,String] Nat)
-- TODO: Can we make test cases that trigger if the terms above don't print the way we want?

-- both arrow spellings accepted: `->` and `→`
example : (procsig (Nat) → Bool) = (procsig (Nat) -> Bool) := rfl
example : (proctype (Nat) → Bool) = (proctype (Nat) -> Bool) := rfl
#check (proc_two_holes : proctype (Nat) → Nat uses ((Nat) → Bool, (Bool) → Nat))

/- ### Named argument slots

An argument of a `procsig`/`proctype` may carry a name (`proc_arg`).  A `ProcedureSignature`
records types only, so the name is documentation here — `moduletype` and `module` are the two
commands that keep it (in `@[gaudiProcParamNames]`, see `ModuleSyntaxTest.lean`). -/

example : (procsig (n : Nat, b : Bool) -> Nat) = (procsig (Nat, Bool) -> Nat) := rfl
example : (proctype (n : Nat) -> Bool) = (proctype (Nat) -> Bool) := rfl
-- named and unnamed slots may be mixed
example : (procsig (Nat, b : Bool) -> Nat) = (procsig (Nat, Bool) -> Nat) := rfl
-- the name is not part of the elaborated signature, so it cannot print back
/-- info: procsig (ℕ, Bool) → ℕ : ProcedureSignature -/
#guard_msgs in
#check procsig (n : Nat, b : Bool) -> Nat

-- a slot's type is still parsed as a full term, names or not
example : (procsig (p : Nat × Bool) -> Nat) = (procsig (Nat × Bool) -> Nat) := rfl

-- the attribute the two module commands write can also be attached by hand, to an
-- axiomatized procedure that has no declaration to read names off
@[gaudiProcParamNames lo, hi]
axiom procAxiomatized : proctype (Nat, Nat) -> Bool

open Lean in
/-- info: some #[`lo, `hi] -/
#guard_msgs in
#eval show CoreM _ from do
  return gaudiProcParamNamesAttr.getParam? (← getEnv) ``procAxiomatized

/-! ### Printing and round-tripping

`#roundtrip t` prints `t` with the delaborators of `ProgramSyntax.lean`, parses the printed
text again and checks that what comes back is definitionally equal to `t`.  The printed text
is logged and pinned by the `#guard_msgs` docstrings — a delaborator that quietly gave up
(so that Lean printed the raw constructor term) would still round-trip, but would not print
the surface syntax, and the docstring catches that. -/

open Lean Elab Term PrettyPrinter in
/-- Print `e`, parse the printed text, elaborate it at `e`'s type, and check the result is defeq
to `e`.  Returns the printed text.  (Also used by the flattening tests, on what they produce.) -/
def roundtrip (e : Lean.Expr) : TermElabM String := do
  let ty ← Meta.inferType e
  let text := (← ppExpr e).pretty
  let stx ← match Parser.runParserCategory (← getEnv) `term text "<roundtrip>" with
    | .ok stx => pure stx
    | .error msg => throwError "printed term does not parse:{indentD text}\n{msg}"
  let e' ← Term.elabTerm (TSyntax.mk stx : Term) (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e' ← instantiateMVars e'
  unless ← Meta.isDefEq e e' do
    throwError "round-trip changed the term:{indentD text}\nelaborated back to\
      {indentD (← Meta.ppExpr e')}"
  return text

open Lean Elab Command Term in
/-- `#roundtrip t`: print `t`, parse the printed text, elaborate it, and check the result is
defeq to `t`.  Logs the printed text. -/
elab "#roundtrip " t:term : command => Command.runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  logInfo (← roundtrip (← instantiateMVars e))

/--
info: GaudiProg[
    a <- §a + 1;
    b <- §a + §b;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ a <- $a + 1; b <- $a + $b; ]

-- tuple l-values, a nested tuple, and the throwaway `_`
/--
info: GaudiProg[
    a, b <- (1, 2);
    (a, b), d <- ((1, 2), 3);
    _ <- 4;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ a, b <- (1, 2); (a, b), d <- ((1, 2), 3); _ <- 4; ]

-- control flow; `if` without an `else` prints in its short form again
/--
info: GaudiProg[
    if (§a == 0) {
      a <- 1;
    } else {
      a <- 2;
    }
    if (§a == 0) {
      a <- 1;
    }
    while (§a == 0) {
      a <- §a + 1;
    }
]
-/
#guard_msgs in
#roundtrip GaudiProg[
  if ($a == 0) { a <- 1; } else { a <- 2; }
  if ($a == 0) { a <- 1; }
  while ($a == 0) { a <- $a + 1; }
]

-- a `seq` in the left position of a `seq` has to print as a block, or re-parsing would
-- re-associate it
/--
info: GaudiProg[
    {
      a <- 1;
      b <- 2;
    }
    a <- 3;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ { a <- 1; b <- 2; } a <- 3; ]

-- Lean binders in statement position.  A binder at the very top of a program wraps the whole
-- `StmtWithHoles`, so the term's head is a `let`, not a `StmtWithHoles` constructor, and it is
-- Lean's own `let` delaborator that prints it — outside the `GaudiProg[ ]` brackets.  That
-- re-parses to the same term, so the round trip holds either way.
/--
info: let n := 1;
have m := n + 1;
GaudiProg[
    a <- n;
    b <- m;
]
-/
#guard_msgs in
#roundtrip GaudiProg[
  let n := 1;
  have m : Nat := n + 1;
  a <- n;
  b <- m;
]

-- `letI`/`haveI` inline their value during elaboration, so no binder of theirs is left in the
-- term: what prints is the inlined program
/--
info: GaudiProg[
    a <- 1;
    b <- 2;
]
-/
#guard_msgs in
#roundtrip GaudiProg[
  letI n : Nat := 1;
  haveI m : Nat := 2;
  a <- n;
  b <- m;
]

-- a binder carries the statements it scopes over, so in the *left* position of a `seq` it has
-- to print as a block — re-parsing it flat would let it swallow the statements that follow
/--
info: GaudiProg[
    {
      let n : ℕ := 1;
      a <- n;
    }
    b <- 2;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ { let n := 1; a <- n; } b <- 2; ]

-- a binder inside a branch scopes over the rest of that branch only
/--
info: GaudiProg[
    if (§a == 0) {
      let n : ℕ := 1;
      a <- n;
    }
    b <- 2;
]
-/
#guard_msgs in
#roundtrip GaudiProg[
  if ($a == 0) {
    let n := 1;
    a <- n;
  }
  b <- 2;
]

-- in a `proc`: the parameter and local-variable lenses are in scope in the binder's value
/--
info: proc (x : ℕ) : ℕ {
    var u : ℕ;
    let k : ℕ := 7;
    u <- §x + k;
    return §u
}
-/
#guard_msgs in
#roundtrip proc (x : Nat) : Nat {
  var u : Nat;
  let k := 7;
  u <- $x + k;
  return $u
}

-- a binder on the body's spine scopes over the `return` expression as well: the macro repeats
-- it around the return value, which is a field of its own
/--
info: proc (x : ℕ) : ℕ {
    var u : ℕ;
    let k : ℕ := 7;
    u <- §x;
    return §u + k
}
-/
#guard_msgs in
#roundtrip proc (x : Nat) : Nat {
  var u : Nat;
  let k := 7;
  u <- $x;
  return $u + k
}

-- an instance bound by `have` is likewise available to the `return` expression (the linter is
-- off because a binder used only by instance resolution counts as unreferenced)
/--
info: proc () : ℕ {
    have inst : Inhabited ℕ := { default := 3 };
    skip;
    return default
}
-/
#guard_msgs in
set_option linter.unusedVariables false in
#roundtrip proc () : Nat {
  have inst : Inhabited Nat := ⟨3⟩;
  return default
}

/- An *anonymous* binder, `have _ : T := v;` — the usual spelling for one bound only to be found
by instance resolution — prints as the `_` it was written as.  Lean gives it an inaccessible name
(`x✝`), which is not a name one could write back, so it is the one binder whose printed name is
not its name in the term. -/
/--
info: proc () : Bool {
    have _ : Inhabited ℕ := { default := 3 };
    skip;
    return true
}
-/
#guard_msgs in
#roundtrip proc () : Bool {
  have _ : Inhabited Nat := ⟨3⟩;
  return true
}

-- one binder may name several variables of one type, in the parameter list and in a `var` line
-- alike; it stands for the same list as writing them out, which is how it prints back
/--
info: proc (x : ℕ, y : ℕ) : ℕ {
    var u : ℕ, w : ℕ;
    u <- §x;
    w <- §y;
    return §u + §w
}
-/
#guard_msgs in
#roundtrip proc (x y : Nat) : Nat {
  var u w : Nat;
  u <- $x;
  w <- $y;
  return $u + $w
}

-- sampling and calls: no arguments, one argument, two arguments, result discarded
/--
info: GaudiProg[
    c <$ SubProbability.uniform;
    a <- call proc_loop ();
    a <- call proc_inc (§a);
    a <- call proc_sum (§a, §b);
    call proc_inc (§a);
]
-/
#guard_msgs in
#roundtrip GaudiProg[
  c <$ GaudisCrypt.SubProbability.uniform;
  a <- call proc_loop ();
  a <- call proc_inc ($a);
  a <- call proc_sum ($a, $b);
  call proc_inc ($a);
]

-- outside of a `proc` there is no name for a hole, so the internal `holecall` is printed
/--
info: GaudiProg[
    a <- holecall HoleIndex.zero (§a);
]
-/
#guard_msgs in
#roundtrip GaudiProg[
  a <- holecall (HoleIndex.zero (Γ := .empty) (a := procsig (Nat) -> Nat)) ($a);
]

-- procedures: parameters, locals, an explicit return type (always printed)
/--
info: proc (x : ℕ, y : ℕ) : ℕ {
    var u : ℕ;
    u <- §x + §y;
    return §u
}
-/
#guard_msgs in
#roundtrip proc (x : Nat, y : Nat) : Nat {
  var u : Nat;
  u <- $x + $y;
  return $u
}

-- no parameters, no locals, empty body (the body is `skip`)
/--
info: proc () : ℕ {
    skip;
    return 0
}
-/
#guard_msgs in
#roundtrip proc () { return 0 }

-- holes print as `call A (…)` inside the `proc` that declares `A`
/--
info: proc (x : ℕ) uses (A : (ℕ) → Bool, B : (Bool) → ℕ) : ℕ {
    var u : Bool, v : ℕ;
    u <- call A (§x);
    v <- call B (§u);
    call A (§x);
    return §v
}
-/
#guard_msgs in
#roundtrip proc (x : Nat) uses (A : (Nat) → Bool, B : (Bool) → Nat) : Nat {
  var u : Bool;
  var v : Nat;
  u <- call A ($x);
  v <- call B ($u);
  call A ($x);
  return $v
}

-- a procedure literal in callee position prints (and re-parses) as one
/--
info: GaudiProg[
    a <- call
    (proc (x : ℕ) : ℕ {
        skip;
        return §x + 1
  }) (§a);
]
-/
#guard_msgs in
#roundtrip GaudiProg[ a <- call (proc (x : Nat) : Nat { return $x + 1 }) ($a); ]

/- #### A `Getter` on its own

Outside a statement, where `$`/`§` is available without a wrapper, a `Getter` prints as the
`GaudiExpr[ … ]` that builds it. -/

/-- info: GaudiExpr[ §a + 1 ] : Getter ℕ ProgramState -/
#guard_msgs in
#check (GaudiExpr[ §a + 1 ] : Getter Nat ProgramState)

#roundtrip (GaudiExpr[ §a + 1 ] : Getter Nat ProgramState)

-- a getter whose body reads the state binder is not `GaudiExpr[ ]`-shaped, so it prints as the
-- structure it is
/-- info: { get := fun st ↦ st.globals } : Getter VariableAssignment ProgramState -/
#guard_msgs in
#check (Getter.mk (fun st : ProgramState => st.globals) : Getter VariableAssignment ProgramState)

-- `GaudiExpr[ ]` can only build a getter over a `ProgramState` — its `CurrentState` instance
-- holds one — so a getter over the globals is left alone, or printing it
-- would not parse back
/-- info: { get := fun st ↦ a.get st } : Getter ℕ VariableAssignment -/
#guard_msgs in
#check (Getter.mk (fun st => a.get st) : Getter Nat VariableAssignment)

-- the surface syntax steps aside when Lean is told to print the term as it is
/-- info: StmtWithHoles.assign (liftLens a) { get := fun st ↦ 1 } : StmtWithHoles HoleSigs.empty -/
#guard_msgs in
set_option pp.notation false in
#check (GaudiProg[ a <- 1; ] : Stmt)

/-- info: @StmtWithHoles.skip HoleSigs.empty : StmtWithHoles HoleSigs.empty -/
#guard_msgs in
set_option pp.explicit true in
#check (GaudiProg[ skip; ] : Stmt)

-- `pp.gaudisCrypt false` steps aside too, but only these delaborators: Lean's own notation
-- is untouched, so the `parameterNames` list still prints as `[…]` and not as
-- `List.cons … List.nil`.  The variables show as the slots they elaborate to, key proof
-- included: it is a constant (`ProgramSyntax.varKey`), and Lean elides only compound proofs.
/--
info: { parameterNames := ["x"], parameterNames_length := ⋯, parameterNames_nodup := ⋯,
  body :=
    StmtWithHoles.assign (liftLens (localVarLens "u" ℕ VariableName.encode._key.u))
      { get := fun st ↦ §(localVarLens "x" ℕ VariableName.encode._key.x) },
  return_val := { get := fun st ↦ §(localVarLens "u" ℕ VariableName.encode._key.u) } } : proctype (ℕ) -> ℕ
-/
#guard_msgs in
set_option pp.gaudisCrypt false in
#check (proc (x : Nat) : Nat { var u : Nat; u <- $x; return $u })

/-! ### Program variables

A parameter or `var` stands for its slot `localVarLens "x" T` in the locals; printing turns the
slots back into names where it can. -/

-- the variable is the slot: no binder is left in the term
example : (proc (x : Nat) : Nat { return $x })
    = { parameterNames := ["x"], body := .skip,
        return_val := unsafe_make_rvalue ⟨fun st => (localVarLens "x" Nat).get st⟩ } := rfl

-- a statement sequence with local variables
/--
info: GaudiProg[
    var i : ℕ, j : ℕ;
    i <- 0;
    j <- §i + §a;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ var i j : Nat; i <- 0; j <- $i + $a; ]

-- a tuple of two locals: their disjointness is found by instance search (distinct names)
/--
info: proc () : ℕ {
    var u : ℕ, w : ℕ;
    u, w <- (1, 2);
    return §u + §w
}
-/
#guard_msgs in
#roundtrip proc () : Nat { var u w : Nat; u, w <- (1, 2); return $u + $w }

-- a global next to a local in a tuple has to be lifted by hand (`.intoGlobal`): the components
-- are paired before they are lifted (see *L-value pairing* in `ProgramSyntax.lean`)
/--
info: proc () : ℕ {
    var u : ℕ;
    u, a.intoGlobal <- (1, 2);
    return §u
}
-/
#guard_msgs in
#roundtrip proc () : Nat { var u : Nat; u, a.intoGlobal <- (1, 2); return $u }

-- a name that is not a plain identifier prints with `«»` quoting
/--
info: proc («x y» : ℕ) : ℕ {
    skip;
    return §«x y»
}
-/
#guard_msgs in
#roundtrip proc («x y» : Nat) : Nat { return $«x y» }

-- two types for one name: the name is ambiguous, so the slots stay printed as slots
/--
info: GaudiProg[
    (localVarLens "x" ℕ) <- 1;
    (localVarLens "x" Bool) <- true;
]
-/
#guard_msgs in
#roundtrip GaudiProg[
  (localVarLens "x" Nat) <- 1;
  (localVarLens "x" Bool) <- true;
]

-- a local named like a global constant (`a`) could not be told apart from it, so it stays a slot
/--
info: GaudiProg[
    (localVarLens "a" ℕ) <- §a;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ (localVarLens "a" Nat) <- $a; ]

-- a `proc` literal nested in another `proc` is a frame of its own and declares its own variables
/--
info: proc (x : ℕ) : ℕ {
    var y : ℕ;
    y <- call
    (proc (x : ℕ) : ℕ {
        var z : ℕ;
        z <- §x + 1;
        return §z
  }) (§x);
    return §y
}
-/
#guard_msgs in
#roundtrip proc (x : Nat) : Nat {
  var y : Nat;
  y <- call (proc (x : Nat) : Nat { var z : Nat; z <- $x + 1; return $z }) ($x);
  return $y
}

-- a Lean binder of the same name shadows the program variable, as any Lean binder does
set_option linter.unusedVariables false in
example : (proc (x : Nat) : Nat { let x := 5; return x }).return_val.get = fun _ => 5 := rfl

/-! #### Statements the macros did not build

A statement built by hand or left behind by a rewrite prints as well, as long as its l-values
are lenses. -/

-- an expression slot that reads the state directly; the l-value is a lens used as a setter
/--
info: GaudiProg[
    a <- §a + 1;
]
-/
#guard_msgs in
#roundtrip (StmtWithHoles.assign (unsafe_make_lvalue a.intoGlobal.toSetter)
  (unsafe_make_rvalue ⟨fun st => a.get st.globals + 1⟩) : Stmt)

-- a getter that is not a `Getter.mk`, and a lens used as a getter
/--
info: fun g ↦
  GaudiProg[
      a <- §g;
]
-/
#guard_msgs in
#roundtrip fun g : Getter Nat ProgramState =>
  (StmtWithHoles.assign (unsafe_make_lvalue (liftLens a)) (unsafe_make_rvalue g) : Stmt)

/--
info: GaudiProg[
    var u : ℕ;
    a <- §u;
]
-/
#guard_msgs in
#roundtrip (StmtWithHoles.assign (unsafe_make_lvalue (liftLens a))
  (unsafe_make_rvalue (localVarLens "u" Nat).toGetter) : Stmt)

-- a condition of the same kind
/--
info: GaudiProg[
    while (decide (§a = 0)) {
      a <- 1;
    }
]
-/
#guard_msgs in
#roundtrip (StmtWithHoles.while (unsafe_make_rvalue ⟨fun st => decide (a.get st.globals = 0)⟩)
  GaudiProg[ a <- 1; ] : Stmt)

-- `Stmt.call`, with local slots written as the `varLens` they unfold to
/--
info: fun p ↦
  GaudiProg[
      var r : Bool, n : ℕ;
      r <- call p (§n);
]
-/
#guard_msgs in
#roundtrip fun p : Procedure (procsig (Nat) -> Bool) =>
  Stmt.call (unsafe_make_lvalue (varLens (.mk "r" Bool)).intoLocal.toSetter) p
    (unsafe_make_rvalue (varLens (.mk "n" Nat)).intoLocal.toGetter)

-- such a slot that cannot print under its name (`a` is a constant) prints as `localVarLens`
/--
info: GaudiProg[
    (localVarLens "a" ℕ) <- §a;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ ((varLens (.mk "a" Nat)).intoLocal) <- $a; ]

-- a setter that is not a lens is an l-value as it is; assigning to `resetSetter S` (put the
-- locals named in `S` back to their initial values; flattening emits this for a callee's frame)
-- is the `reset_vars S;` statement, and prints as one
/--
info: GaudiProg[
    reset_vars Set.univ;
    a <- 1;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ (resetSetter Set.univ) <- (); a <- 1; ]

/--
info: GaudiProg[
    reset_vars {"a", "b"} \ {"b"};
    a <- 1;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ reset_vars {"a", "b"} \ {"b"}; a <- 1; ]

-- `reset_vars` is not reserved: still a name
/--
info: GaudiProg[
    var reset_vars : ℕ;
    reset_vars <- 1;
]
-/
#guard_msgs in
#roundtrip GaudiProg[ var reset_vars : ℕ; reset_vars <- 1; ]

/-! #### Rejected declarations -/

/-- error: `x` is declared twice -/
#guard_msgs in
#check proc (x : Nat) { var x : Nat; return $x }

/-- error: `u` is declared twice -/
#guard_msgs in
#check GaudiProg[ var u : Nat, u : Bool; skip; ]

/-- error: program variable names must be atomic, but `a.b` is not -/
#guard_msgs in
#check proc (a.b : Nat) { return 0 }

-- a variable standing for a statement (EC's abstract statement): `stmt w;`
/--
trace: w : Stmt
h :
  GaudiProg[
        a <- 1;
        stmt w;
  ] =
    GaudiProg[
        a <- 1;
        stmt w;
  ]
⊢ True
-/
#guard_msgs in
example (w : Stmt) : True := by
  have h : GaudiProg[ a <- 1; stmt w; ] = StmtWithHoles.seq GaudiProg[ a <- 1; ] w := rfl
  trace_state
  trivial

end GaudisCrypt.ProgTest
