import GaudisCrypt.Lib.EC.PROM
import GaudisCrypt.Lib.EC.Distr
import GaudisCrypt.Logic.CalleeNorm
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECSeq
import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.ECCallEquiv
import GaudisCrypt.Logic.ECProcInv
import GaudisCrypt.Logic.ECConseq
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.PrTactics
import GaudisCrypt.Logic.ByPrEquiv
import GaudisCrypt.Logic.ModuleFootprint
import GaudisCrypt.Syntax.PrSyntax

/-!
# One procedure, several spellings: tests (`Logic/CalleeNorm.lean`)

A clone `T` of EC's `PROM.FullRO`.  Its oracle's procedure `get` is called as `T.RO.get` (EC's
name), through the module type's accessor on the module, and through the accessor on the view
`T.RO.asRO`: the call tactics take them for one procedure.  A module handed to a declared one as
EC writes it (`E(T.RO, D)`, a coercion) is the view `T.RO.asRO` a library lemma is stated on.
-/

set_option ec.strict true

namespace GaudisCrypt.CalleeNormTest

open GaudisCrypt GaudisCrypt.EC

clone GaudisCrypt.EC.PROM.FullRO as T with
  type in_t <- Nat, type out_t <- Bool, op dout <- fun _ => dbool,
  type d_in_t <- Unit, type d_out_t <- Bool

/-! ### The comparison itself -/

open Lean Elab Command Meta in
/-- `#same_module a , b`: are the two module expressions one module, by `CalleeNorm.eqProof?`
(the proof checked)? -/
elab "#same_module " a:term " , " b:term : command => runTermElabM fun _ => do
  let a ← Term.elabTerm a none
  let b ← Term.elabTerm b none
  Term.synthesizeSyntheticMVarsNoPostponing
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  match ← GaudisCrypt.CalleeNorm.eqProof? a b with
  | some h =>
    unless ← isDefEq (← inferType h) (← mkEq a b) do throwError "not a proof of the equation"
    check h
    logInfo "same"
  | none => logInfo "different"

/-- info: same -/
#guard_msgs in
#same_module T.RO.get , T.ROmap.get T.RO
/-- info: same -/
#guard_msgs in
#same_module T.RO.get , T.RO_T.get T.RO.asRO
/-- info: same -/
#guard_msgs in
#same_module T.RO.get , T.RO_T.get (T.RO : T.RO_T)
-- `LRO`'s `get` is `RO`'s (`proc get = RO.get`), its `sample` is not
/-- info: same -/
#guard_msgs in
#same_module T.RO.get , T.RO_T.get T.LRO
/-- info: different -/
#guard_msgs in
#same_module T.RO.sample , T.RO_T.sample T.LRO
-- the coercion of `RO` to the module type `RO` is the view
/-- info: same -/
#guard_msgs in
#same_module (T.RO : T.RO_T) , T.RO.asRO
/-- info: different -/
#guard_msgs in
#same_module T.FullEager.RRO , T.FRO

/-! ### `equiv_call`, `sim` on two spellings of one callee -/

module G1 {
  proc f (x : Nat) : Bool {
    var r : Bool;
    r <- call T.RO.get ($x);
    return $r
  };
}

module G2 {
  proc f (x : Nat) : Bool {
    var r : Bool;
    r <- call (T.ROmap.get T.RO) ($x);
    return $r
  };
}

module G3 {
  proc f (x : Nat) : Bool {
    var r : Bool;
    r <- call (T.RO_T.get T.RO.asRO) ($x);
    return $r
  };
}

-- EC's `call (_: ={RO.m})` on the same procedure: no judgment about the callees is left
theorem G1_G2 : equiv[ G1.f ~ G2.f : ={x, T.RO.m} ==> ={res, T.RO.m} ] := by
  equiv_proc
  equiv_call (_ : ={T.RO.m})
  ec_auto

theorem G3_G1 : equiv[ G3.f ~ G1.f : ={x, T.RO.m} ==> ={res, T.RO.m} ] := by
  equiv_proc
  equiv_call (_ : ={T.RO.m})
  ec_auto

theorem G2_G3_sim : equiv[ G2.f ~ G3.f : ={x, T.RO.m} ==> ={res, T.RO.m} ] := by
  equiv_proc; sim

theorem G1_G3_sim : equiv[ G1.f ~ G3.f : ={x, T.RO.m} ==> ={res, T.RO.m} ] := by
  equiv_proc; sim

/-! ### A library lemma on a view, the goal on the coerced module -/

module E using (O : T.RO_T, D : T.RO_Distinguisher) {
  proc main () : Bool {
    var b : Bool;
    b <- call D(O).distinguish (());
    return $b
  };
}

-- EC: `byequiv=> //; proc; call (RO_LRO_D D _); auto`, the modules written as EC writes them
-- (`T.RO` where a module of type `RO` is expected, a coercion; the lemma is stated on the view
-- `T.RO.asRO`).  `equiv_call H` (`Logic/ECProcInv.lean`) takes the lemma to the goal's spelling;
-- it used to hand it on unchanged where the two are the same by unfolding only, and came back
-- to itself without end ("maximum recursion depth", `Sponge`'s `LRO_RO`).
theorem E_RO_LRO : ∀ (D <: T.RO_Distinguisher {-T.RO.m, -T.FRO.m}), ∀ m : VariableAssignment,
    Pr[ E(T.RO, D).main () @ &m : §res ] = Pr[ E(T.LRO, D).main () @ &m : §res ] := by
  intro D _ m
  byequiv; equiv_proc
  equiv_call (T.FullEager.RO_LRO_D D fun _ => dbool_ll)
  ec_auto

/-! ### `equiv_conseq H` on an oracle of a declared module

A declared module handed `T.RO` asks about its oracles as the module type's accessors on the
coerced module (`T.RO_T.get ↑T.RO`); a lemma names the procedure (`T.RO.get`), as EC's goal
does.  `equiv_conseq H` reads the accessor off. -/

theorem RO_get_eq :
    equiv[ T.RO.get (x) ~ T.RO.get (x) : ={x, T.RO.m} ==> ={res, T.RO.m} ] := by
  equiv_proc; sim

example : equiv[ (T.RO_T.get (T.RO : T.RO_T)) ~ (T.RO_T.get (T.RO : T.RO_T)) :
    ={arg, T.RO.m} ==> ={res, T.RO.m} ] := by
  equiv_conseq RO_get_eq
  -- (the conditions: the accessor's one parameter is the procedure's `x`)
  all_goals exact fun _ _ _ _ h => h

/-! ### An exported clone's module: its procedures by field notation

`clone export` does not export the procedures of an exported module: in a file that opens the
namespace, `RO.get` is Lean's field notation, the module type's accessor on `RO`, as a functor's
code and a lemma about `O.get` at `O := RO` have it; the procedure constant is `X.RO.get`. -/

namespace Exported

clone export GaudisCrypt.EC.PROM.FullRO as X with
  type in_t <- Nat, type out_t <- Bool, op dout <- fun _ => dbool,
  type d_in_t <- Unit, type d_out_t <- Bool

end Exported

section
open Exported

-- the accessor on the module (not the constant `X.RO.get`, which is equal by a lemma only)
example : RO.get = X.ROmap.get RO := rfl
-- the module and its variable are exported
example : RO = X.RO := rfl
example : RO.m = X.RO.m := rfl
-- EC's `glob` of a clone's module: its variables, under the clone's names (`Logic/ECGlobVars`)
example : glob_region RO = RO.m.footprint := rfl
example : glob_region T.RO = T.RO.m.footprint := rfl

end

end GaudisCrypt.CalleeNormTest
