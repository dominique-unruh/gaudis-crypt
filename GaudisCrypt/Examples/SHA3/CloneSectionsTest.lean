import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.ModuleApplicationSyntax
import GaudisCrypt.Syntax.ModuleVar
import GaudisCrypt.Syntax.ModuleSubtype
import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Syntax.PRHLSyntax
import GaudisCrypt.Lib.EC.List
import GaudisCrypt.Lib.EC.Distr
import GaudisCrypt.Lib.EC.FMap
import GaudisCrypt.Lib.EC.FSet
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Logic.PRHLWp
import GaudisCrypt.Logic.ECIf
import GaudisCrypt.Logic.ECWhile
import GaudisCrypt.Logic.ECWhileRel
import GaudisCrypt.Logic.ECLoop
import GaudisCrypt.Examples.SHA3.SmartCounter.Gconcl_list
import GaudisCrypt.Examples.SHA3.SecureRO
import GaudisCrypt.Examples.SHA3.SecureORO
import GaudisCrypt.Examples.SHA3.SecureHash

/-!
# The SHA-3 patterns for cloneable theories (branch `clone-sections`)

The port's `Indifferentiability` and `IRO` (`Examples/SHA3/Indifferentiability.lean`,
`Examples/SHA3/IRO.lean`) as cloneable theories (`Syntax/Theory.lean`), and the uses the first
port's versions stand in for today:

* two clones of `Indifferentiability` at different types in one file (`Gconcl_list`'s
  `SLCommon` and `BlockSponge` clones; problem 1 of `notes/CloneRedesign.md`): their module types'
  constructors with record notation, their subtyping coercions, `GReal`/`GIdeal`;
* two clones of `IRO` at the same types with different operators (`Gconcl_list`'s `BIRO` with
  `valid_block` and `BIRO2` with `predT`; problem 2): their own variables, one game calling both,
  a relational proof across them.

The last section checks state separation in the actual SHA-3 theories.
-/

set_option linter.dupNamespace false
set_option linter.unusedSectionVars false

namespace GaudisCrypt.SHA3.CloneSectionsTest

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.EC.FSet

/-! ## The theories -/

namespace Indifferentiability

variable {p f_in f_out : Type}

/-- EC's `type p.`, `type f_in, f_out.` -/
theory_params

moduletype PRIMITIVE {
  proc init () -> Unit;
  proc f (x : p) -> p;
  proc fi (x : p) -> p;
}

moduletype DPRIMITIVE {
  proc f (x : p) -> p;
  proc fi (x : p) -> p;
}

moduletype FUNCTIONALITY {
  proc init () -> Unit;
  proc f (x : f_in) -> f_out;
}

moduletype DFUNCTIONALITY {
  proc f (x : f_in) -> f_out;
}

module_subtype PRIMITIVE <: DPRIMITIVE

module_subtype FUNCTIONALITY <: DFUNCTIONALITY

abbrev CONSTRUCTION := DPRIMITIVE →ₘ FUNCTIONALITY

abbrev SIMULATOR := DFUNCTIONALITY →ₘ PRIMITIVE

moduletype DistResult {
  proc distinguish () → Bool;
}

abbrev DISTINGUISHER := DFUNCTIONALITY ×ₘ DPRIMITIVE →ₘ DistResult

module Indif using (F : FUNCTIONALITY, P : PRIMITIVE, D : DISTINGUISHER) {
  proc main () : Bool {
    var b : Bool;
    _ <- call P.init ();
    _ <- call F.init ();
    b <- call D(F, P).distinguish ();
    return $b
  };
}

noncomputable abbrev GReal (C : CONSTRUCTION) (P : PRIMITIVE) (D : DISTINGUISHER) :
    procmod () → Bool :=
  Indif(«C»(P), P, D).main

noncomputable abbrev GIdeal (F : FUNCTIONALITY) (S : SIMULATOR) (D : DISTINGUISHER) :
    procmod () → Bool :=
  Indif(F, S(F), D).main

end Indifferentiability

namespace IRO

variable {«to» «from» : Type} [DecidableEq «from»] [Inhabited «to»] [Inhabited «from»]

/-- EC's `type to, from.`, `op valid`, `op dto`. -/
theory_params where
  valid : «from» → Bool
  dto : SubProbability «to»

moduletype IRO_T {
  proc init () -> Unit;
  proc f (xn : «from» × ℤ) -> (List «to»);
}

module_var IRO.mp : FMap («from» × ℤ) «to»

module IRO {
  proc init () : Unit {
    IRO.mp <- FMap.empty;
    return ()
  };
  proc fill_in (x : «from», n : ℤ) : «to» {
    var r : «to»;
    if (!(decide (FMap.dom $IRO.mp ($x, $n)))) {
      r <$ dto;
      IRO.mp <- FMap.set $IRO.mp ($x, $n) $r;
    }
    return oget (FMap.get $IRO.mp ($x, $n))
  };
  proc f (xn : «from» × ℤ) : (List «to») {
    var x : «from», n : ℤ, b : «to», bs : List «to», i : ℤ;
    x, n <- $xn;
    i <- 0;
    bs <- [];
    if (valid $x) {
      while ($i < $n) {
        b <- call IRO.fill_in ($x, $i);
        bs <- rcons $bs $b;
        i <- $i + 1;
      }
    }
    return $bs
  };
}

end IRO

/-! ## Problem 1: two clones at different types in one file -/

clone Indifferentiability as IA with type p <- Bool, type f_in <- ℕ, type f_out <- Bool
clone Indifferentiability as IB with type p <- ℕ, type f_in <- List Bool, type f_out <- ℕ

/-- A functionality of each clone, by its constructor and record notation. -/
noncomputable def FA : IA.FUNCTIONALITY :=
  IA.FUNCTIONALITY.mk { init := Module.proc (proc () : Unit { return () }),
                        f := Module.proc (proc (x : ℕ) : Bool { return true }) }

noncomputable def FB : IB.FUNCTIONALITY :=
  IB.FUNCTIONALITY.mk { init := Module.proc (proc () : Unit { return () }),
                        f := Module.proc (proc (x : List Bool) : ℕ { return 0 }) }

-- the subtyping coercions, each at its clone
noncomputable example : IA.DFUNCTIONALITY := FA
noncomputable example : IB.DFUNCTIONALITY := FB

-- the games of each clone
noncomputable example (S : IA.SIMULATOR) (D : IA.DISTINGUISHER) : procmod () → Bool :=
  IA.GIdeal FA S D
noncomputable example (C : IB.CONSTRUCTION) (P : IB.PRIMITIVE) (D : IB.DISTINGUISHER) :
    procmod () → Bool :=
  IB.GReal C P D

/-! ## Problem 2: two clones at the same types with different operators -/

/-- `Gconcl_list`'s `valid_block`, a stand-in. -/
def valid_block (bs : List Bool) : Bool := !bs.isEmpty

clone IRO as BIRO with type «to» <- Bool, type «from» <- List Bool,
  op valid <- valid_block, op dto <- dbool
clone IRO as BIRO2 with type «to» <- Bool, type «from» <- List Bool,
  op valid <- fun _ => true, op dto <- dbool

-- each its own map
example : Lens.Disjoint BIRO.IRO.mp BIRO2.IRO.mp := inferInstance
example : Lens.Disjoint BIRO2.IRO.mp BIRO.IRO.mp := inferInstance

-- Generated globals lemmas keep the clone suffix separate from the shared slot prefix.
-- Compare two such paths, then a path against a clone's variable alias.
example : Disjoint (globalsOfModule BIRO.IRO) (globalsOfModule BIRO2.IRO) := by
  fp_disjoint

example : Module.Declared BIRO.IRO {Lens.globalVarName BIRO2.IRO.mp} := by
  fp_disjoint

example : True := by
  fail_if_success
    have : Module.Declared BIRO.IRO {Lens.globalVarName BIRO.IRO.mp} := by fp_disjoint
  fail_if_success
    have : ∀ v w : VariableName, Disjoint ({v} : Finset VariableName) {w} := by
      intro v w
      fp_disjoint
  trivial

-- a game calling both
module G {
  proc main (x : List Bool) : Bool {
    var b1 : List Bool, b2 : List Bool;
    _ <- call BIRO.IRO.init ();
    _ <- call BIRO2.IRO.init ();
    b1 <- call BIRO.IRO.f (($x, 2));
    b2 <- call BIRO2.IRO.f (($x, 2));
    return decide ($b1 = $b2)
  };
}

/-- The two oracles' `fill_in`, related through their two maps (EC's invariant
`BIRO.IRO.mp{1} = BIRO2.IRO.mp{2}`). -/
theorem fill_in_eq :
    equiv[ BIRO.IRO.fill_in ~ BIRO2.IRO.fill_in :
      ={x, n} ∧ §BIRO.IRO.mp{1} = §BIRO2.IRO.mp{2} ==>
      ={res} ∧ §BIRO.IRO.mp{1} = §BIRO2.IRO.mp{2} ] := by
  -- EC: proc; if => //; auto.
  equiv_proc; stmt_if!
  · equiv_auto
  · equiv_skip; ec_close

/-- The two oracles' `f` on a valid input (`BIRO`'s `valid_block`, `BIRO2`'s `predT`): the loop
calls `fill_in`, related by `fill_in_eq`. -/
theorem f_eq :
    equiv[ BIRO.IRO.f ~ BIRO2.IRO.f :
      ={xn} ∧ valid_block §xn{1}.1 = true ∧ §BIRO.IRO.mp{1} = §BIRO2.IRO.mp{2} ==>
      ={res} ∧ §BIRO.IRO.mp{1} = §BIRO2.IRO.mp{2} ] := by
  -- EC: proc; sp; rcondt{1} 1 => //; rcondt{2} 1 => //.
  --     while (={x, n, i, bs} /\ BIRO.IRO.mp{1} = BIRO2.IRO.mp{2}); auto.
  --     by call fill_in_eq; auto.
  equiv_proc; stmt_sp
  stmt_rcondt{1} 1
  · hoare_auto
  stmt_rcondt{2} 1
  · hoare_auto
  equiv_while (={x, n, i, bs} ∧ §BIRO.IRO.mp{1} = §BIRO2.IRO.mp{2})
  · stmt_wp; equiv_call fill_in_eq; equiv_auto
  · equiv_auto

/-! ## State owned by the two copies of Handle -/

section
variable [SLCommon.Params]

example : Lens.Disjoint Gext.Gcol0.Handle0.G1.m Gconcl_list.Handle0.G1.m := inferInstance
example : Lens.Disjoint Gext.Gcol0.Handle0.ConcreteF1.PF.m
    Gconcl_list.Handle0.ConcreteF1.PF.m := inferInstance
example : Lens.Disjoint Gext.Gcol0.Handle0.ROhandle.RO.m
    Gconcl_list.Handle0.ROhandle.RO.m := inferInstance
example : Lens.Disjoint Gext.Gcol0.Handle0.ROhandle.FRO.m
    Gconcl_list.Handle0.ROhandle.FRO.m := inferInstance
example : Lens.Disjoint Gext.Gcol0.Handle0.ConcreteF1.Switching.ARP.m
    Gconcl_list.Handle0.ConcreteF1.Switching.ARP.m := inferInstance

end

/-! ## Counters of two instances at the same types -/

clone SecureRO as R1 with type «from» <- Bool, type «to» <- Bool
clone SecureRO as R2 with type «from» <- Bool, type «to» <- Bool
clone SecureORO as O1 with type «from» <- Bool, type «to» <- Bool
clone SecureORO as O2 with type «from» <- Bool, type «to» <- Bool
clone SecureHash as H1 with type «from» <- Bool, type «to» <- Bool, type block <- Bool
clone SecureHash as H2 with type «from» <- Bool, type «to» <- Bool, type block <- Bool

example : Lens.Disjoint R1.Counter.c R2.Counter.c := inferInstance
example : Lens.Disjoint R1.Bounder.bounder R2.Bounder.bounder := inferInstance
example : Lens.Disjoint O1.Bounder.bounder O2.Bounder.bounder := inferInstance
example : Lens.Disjoint H1.Bounder.bounder H2.Bounder.bounder := inferInstance

end GaudisCrypt.SHA3.CloneSectionsTest
