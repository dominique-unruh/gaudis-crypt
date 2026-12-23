import GaudisCrypt.Syntax.PrSyntax
-- for `#roundtrip`
import GaudisCrypt.Syntax.ProgramSyntaxTest

/-! # Tests for `ModuleApplicationSyntax` -/

set_option linter.style.longLine false

namespace GaudisCrypt.ModuleApplicationSyntaxTest

open GaudisCrypt

moduletype Coin {
  proc flip () -> Bool;
  proc neg (n : Int) -> Int;
}

module FairCoin : Coin {
  proc flip () : Bool {
    var b : Bool;
    b <$ SubProbability.uniform;
    return $b
  };
  proc neg (n : Int) : Int {
    return - $n
  };
}

-- a functor with a declared type: `.f` is the accessor
module Swap using (C : Coin) : Coin {
  proc flip () : Bool {
    var b : Bool;
    b <- call C.flip ();
    return !$b
  };
  proc neg (n : Int) : Int {
    var r : Int;
    r <- call C.neg ($n);
    return $r
  };
}

-- a single-procedure functor of two arguments: `.main` names its procedure
module Both using (C : Coin, D : Coin) {
  proc main () : Bool {
    var b1 : Bool, b2 : Bool;
    b1 <- call C.flip ();
    b2 <- call D.flip ();
    return $b1 && $b2
  };
}

example : Swap(FairCoin).flip = Coin.flip (Module.app Swap FairCoin) := rfl
example : Both(FairCoin, Swap(FairCoin)).main =
    Both.ModuleType.main (Module.app Both (Module.pair FairCoin (Module.app Swap FairCoin))) := rfl
-- an argument that is a Lean term
example : Both((Coin.mk { flip := FairCoin.flip, neg := FairCoin.neg }), FairCoin).main =
    Both.ModuleType.main (Module.app Both (Module.pair
      (Coin.mk { flip := FairCoin.flip, neg := FairCoin.neg }) FairCoin)) := rfl

#roundtrip Swap(FairCoin).flip
#roundtrip Swap(Swap(FairCoin)).neg
#roundtrip Both(FairCoin, Swap(FairCoin)).main
#roundtrip Both((Coin.mk { flip := FairCoin.flip, neg := FairCoin.neg }), FairCoin).main

-- in the judgments
variable (m : VariableAssignment)
#roundtrip Pr[ Both(FairCoin, Swap(FairCoin)).main () @ &m : §res ]
#roundtrip Pr[ Swap(FairCoin).neg (3) @ &m : §res = -3 ]
#roundtrip hoare[ Swap(FairCoin).neg : §n = 3 ==> §res = -3 ]
-- field notation after a path
example : Swap(FairCoin).neg.procedure = (Coin.neg (Module.app Swap FairCoin)).procedure := rfl
#roundtrip (Swap(FairCoin).neg).procedure
#roundtrip phoare[ Both(FairCoin, FairCoin).main : True ==> §res ] = (1 / 4)

-- EC's `M.f(x)`, without the space, is still the procedure's arguments
noncomputable example : ℝ := Pr[ FairCoin.neg(3) @ &m : §res = -3 ]

/-- error: the module type `GaudisCrypt.ModuleApplicationSyntaxTest.Both.ModuleType` has no procedure `run` (its procedures: [main]) -/
#guard_msgs in
noncomputable example := Both(FairCoin, FairCoin).run

-- the parameter names of a single-procedure module's procedure, through `Module.app`
module One using (C : Coin) {
  proc main (k : Int) : Int {
    var r : Int;
    r <- call C.neg ($k);
    return $r
  };
}

#roundtrip hoare[ One(FairCoin).main : §k = 1 ==> §res = -1 ]

-- EC's subtyping by a coercion: the record it builds prints as the module
moduletype Flip {
  proc flip () -> Bool;
}

noncomputable instance : Coe Coin Flip := ⟨fun C => Flip.mk { flip := Coin.flip C }⟩

module UseFlip using (F : Flip) {
  proc main () : Bool {
    var b : Bool;
    b <- call F.flip ();
    return $b
  };
}

#roundtrip UseFlip(FairCoin).main
#roundtrip UseFlip(Swap(FairCoin)).main

-- EC's subtyping of a concrete module: a module with more procedures than the module type
-- (EC's `module IRO : IRO` with its own `fill_in`), named where the module type is expected,
-- is the record of its procedures of the module type's names, and prints as the module
module Rich {
  proc helper () : Bool {
    return true
  };
  proc flip () : Bool {
    var b : Bool;
    b <- call Rich.helper ();
    return $b
  };
}

#roundtrip UseFlip(Rich).main

/-- info: UseFlip(Rich).main : procmod () → Bool -/
#guard_msgs in
#check UseFlip(Rich).main

example : UseFlip(Rich).main =
    UseFlip.ModuleType.main (Module.app UseFlip (Flip.mk { flip := Rich.flip })) := rfl

-- the same in a Lean term, by a type ascription
example : UseFlip(Rich).main = UseFlip.ModuleType.main (Module.app UseFlip (Rich : Flip)) := rfl

/-- info: (Rich : Flip) : Flip -/
#guard_msgs in
#check (Rich : Flip)

-- (an ascription that goes through as it stands, or by a declared coercion, is Lean's own)
example : (FairCoin : Flip) = Flip.mk { flip := Coin.flip FairCoin } := rfl

-- the same for a Lean parameter of the head (EC's module alias as a definition)
noncomputable def UseFlip' (F : Flip) : UseFlip.ModuleType := Module.app UseFlip F

example : UseFlip'(Rich).main = UseFlip(Rich).main := rfl

/-- info: (UseFlip' (Rich : Flip)).main : procmod () → Bool -/
#guard_msgs in
#check UseFlip'(Rich).main

-- (the parameter's module type may depend on an instance of the context, as a clone's on its
-- `[Params]`)
class Cfg where
  n : Nat

abbrev FlipC [Cfg] := Flip

noncomputable def UseFlipC [Cfg] (F : FlipC) : UseFlip.ModuleType := Module.app UseFlip F

example [Cfg] : UseFlipC(Rich).main = UseFlip(Rich).main := rfl

-- in the body of a module with parameters: the record of closed modules (here of three
-- procedures) is under the parameters' substitution, which passes through it
moduletype Flip3 {
  proc flip () -> Bool;
  proc again () -> Bool;
  proc more () -> Bool;
}

module Rich3 {
  proc helper () : Bool {
    return true
  };
  proc flip () : Bool {
    return true
  };
  proc again () : Bool {
    return false
  };
  proc more () : Bool {
    return false
  };
}

module UseFlip3 using (F : Flip3, C : Coin) {
  proc main () : Bool {
    var b : Bool, c : Bool;
    b <- call F.again ();
    c <- call C.flip ();
    return $b
  };
}

module Outer using (C : Coin) {
  proc main () : Bool {
    var b : Bool;
    b <- call UseFlip3(Rich3, C).main ();
    return $b
  };
  proc again = UseFlip3(Rich3, C).main;
}

#roundtrip Outer(FairCoin).main

-- a concrete module given at a smaller module type by a declared coercion, in the body of a
-- module with parameters: the record's fields are the accessors on the module (`Coin3.flip M3`),
-- and are read back as that (not as the module's own procedure `M3.flip`, which field notation
-- would print them as)
moduletype Coin3 {
  proc flip () -> Bool;
  proc neg (n : Int) -> Int;
  proc extra () -> Bool;
}

module M3 : Coin3 {
  proc flip () : Bool {
    return true
  };
  proc neg (n : Int) : Int {
    return - $n
  };
  proc extra () : Bool {
    return false
  };
}

noncomputable instance : Coe Coin3 Coin :=
  ⟨fun s => Coin.mk { flip := Coin3.flip s, neg := Coin3.neg s }⟩

module TwoCoins using (F : Coin, C : Coin) {
  proc main () : Bool {
    var b : Bool, c : Bool;
    b <- call F.flip ();
    c <- call C.flip ();
    return $b
  };
}

module Outer3 using (C : Coin) {
  proc main () : Bool {
    var b : Bool;
    b <- call TwoCoins(M3, C).main ();
    return $b
  };
  proc again = TwoCoins(M3, C).main;
}

-- a module without a procedure of the module type: no view, the usual error
module Poor {
  proc helper () : Bool {
    return true
  };
  proc other () : Bool {
    return false
  };
}

/--
error: Type mismatch
  Poor
has type
  Poor.ModuleType
but is expected to have type
  Flip
-/
#guard_msgs in
noncomputable example := UseFlip(Poor).main

-- EC's `module M : T` with a procedure `T` does not list: `M` is `T`'s record, `M.extra` a
-- procedure of its own
module Loaded : Coin {
  proc flip () : Bool {
    return true
  };
  proc neg (k : Int) : Int {
    return -$k
  };
  proc extra (k : Int) : Int {
    return $k + 1
  };
}

noncomputable example : Coin := Loaded
#check (Loaded.extra : procmod (Int) → Int)

-- a module without a module type and with several parameters: the path takes them all, each
-- procedure the ones it uses; a sibling procedure is called by its path
module Two using (C : Coin, F : Flip) {
  proc first () : Bool {
    var b : Bool;
    b <- call F.flip ();
    return $b
  };
  proc second (k : Int) : Int {
    var r : Int;
    r <- call C.neg ($k);
    return $r
  };
  proc both (k : Int) : Int {
    var b : Bool, r : Int;
    b <- call Two(C, F).first ();
    r <- call Two(C, F).second ($k);
    return $r
  };
}

noncomputable example : procmod () → Bool := Two(FairCoin, ((FairCoin : Flip))).first
noncomputable example : procmod (Int) → Int := Two(FairCoin, ((FairCoin : Flip))).second
noncomputable example : procmod (Int) → Int := Two(FairCoin, ((FairCoin : Flip))).both

-- procedure aliases (`proc f = c;`): the path names them as it names ordinary procedures (the
-- field of `Pick.ModuleType`), and the alias then is its callee
module Pick using (C : Coin, F : Flip) {
  proc coin = C.neg;
  proc other = F.flip;
  proc call_ () : Bool {
    var b : Bool;
    b <- call Pick(C, F).other ();
    return $b
  };
}

example : Pick(FairCoin, ((FairCoin : Flip))).coin = Coin.neg FairCoin := by
  simp only [Pick.apply_simp, Pick.ModuleType.coin.mk_simp, Pick.coin.apply_simp]
example : Pick(FairCoin, ((FairCoin : Flip))).other = Flip.flip (FairCoin : Flip) := by
  simp only [Pick.apply_simp, Pick.ModuleType.other.mk_simp, Pick.other.apply_simp]
#roundtrip Pick(FairCoin, FairCoin).coin
-- the parameter names, from the callee (`Coin.neg`'s `n`)
#roundtrip hoare[ Pick(FairCoin, FairCoin).coin : §n = 3 ==> §res = -3 ]

/-! ### EC's inner modules: `X(a₁, …, aₙ).Y.f`

EC declares a module inside another (`module G (D) (C) = { module S = { … C … } … }`) and names
its procedures through the outer one, `G(D, C).S.f`.  Here the inner module is a module of its
own, `G.S`, declared with those of `G`'s parameters that it uses, under their names; EC's path
is read as `G.S`'s, with those arguments. -/

module Game.S using (C : Coin) {
  proc f (n : Int) : Int {
    var k : Int;
    k <- call C.neg (§n);
    return §k
  };
}

module Game.T {
  proc g () : Bool {
    return true
  };
}

module Game using (F : Flip, C : Coin) {
  proc main () : Int {
    var k : Int;
    k <- call Game.S(C).f ((1 : Int));
    return §k
  };
}

-- the inner module takes the outer one's second parameter
example : Game(FairCoin, Swap(FairCoin)).S.f = Game.S(Swap(FairCoin)).f := rfl
-- an inner module without parameters: the outer one's arguments are dropped
example : Game(FairCoin, FairCoin).T.g = Game.T.g := rfl
-- the outer module's own procedure is not an inner module
#roundtrip Game(FairCoin, FairCoin).main
-- (printed as the inner module's own path)
/-- info: Game.S(Swap(FairCoin)).f : procmod (ℤ) → ℤ -/
#guard_msgs in
#check Game(FairCoin, Swap(FairCoin)).S.f

/-! ### A module expression as a term: `M(A₁, …, Aₙ)`

EC's `module GReal (C, P, D) = Indif(C(P), P, D)` and a module handed to a lemma
(`D_ll (DFRestr(F))`): the application without a procedure.  No space before the parenthesis. -/

example : Swap(FairCoin) = Module.app Swap FairCoin := rfl
example : Swap(Swap(FairCoin)) = Module.app Swap (Module.app Swap FairCoin) := rfl
example : Both(FairCoin, Swap(FairCoin)) =
    Module.app Both (Module.pair FairCoin (Module.app Swap FairCoin)) := rfl
-- EC's subtyping in an argument, as in a procedure's path
example : UseFlip(Rich) = Module.app UseFlip (Rich : Flip) := rfl
#roundtrip Swap(Swap(FairCoin))
/-- info: Swap(Swap(FairCoin)) : Coin -/
#guard_msgs in
#check Swap(Swap(FairCoin))
-- an alias in EC's form
noncomputable abbrev SwapTwice (C : Coin) : Coin := Swap(Swap(C))
example : SwapTwice FairCoin = Module.app Swap (Module.app Swap FairCoin) := rfl
-- in front of `.f` it is the procedure's path, as before
example : Swap(FairCoin).flip = Coin.flip (Swap(FairCoin)) := rfl

end GaudisCrypt.ModuleApplicationSyntaxTest

/-! ## `X.globals_eq` of modules applying functors -/

namespace GaudisCrypt.ModuleApplicationGlobalsTest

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

module G using (O : Counter) : Counter {
  var w : Nat;
  proc incr () : Unit { _ <- call O.incr (); G.w <- 3; return () };
  proc get () : Nat { _ <- call C.incr (); return $G.w };
}

-- calling a functor application: `G`'s globals count, whatever the argument
module U using (O : Counter) : Counter {
  var u : Nat;
  proc incr () : Unit { _ <- call G(O).incr (); return () };
  proc get () : Nat { _ <- call G(C).incr (); return $U.u };
}
example : globalsOfModule U = {U.u.var, G.w.var, C.x.var, other.var} := U.globals_eq

-- an alias of a functor application's procedure
module V using (O : Counter) : Counter {
  proc incr = G(O).incr;
  proc get () : Nat { return $other };
}
example : globalsOfModule V = {G.w.var, other.var} := V.globals_eq

-- no parameters, calling a functor applied to a closed module
module W : Counter {
  proc incr () : Unit { _ <- call G(C).incr (); return () };
  proc get () : Nat { return 0 };
}
example : globalsOfModule W = {G.w.var, C.x.var, other.var} := W.globals_eq

-- a functor applied to a parameter and a closed module: only the closed module's procedures that
-- fill holes count (`C.incr`, not `C.unused`)
module H2 using (O : Counter, P : Counter) : Counter {
  var h : Nat;
  proc incr () : Unit { _ <- call O.incr (); _ <- call P.incr (); H2.h <- 1; return () };
  proc get () : Nat { return 0 };
}
module M using (O : Counter) : Counter {
  proc incr () : Unit { _ <- call H2(O, C).incr (); return () };
  proc get = H2(C, O).get;
}
example : globalsOfModule M = {H2.h.var, C.x.var, other.var} := M.globals_eq

end GaudisCrypt.ModuleApplicationGlobalsTest
