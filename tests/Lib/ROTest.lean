import GaudisCrypt.Lib.RO

/-! A client using public clone paths, including a shared answer and an empty budget. -/
set_option ec.strict true
namespace GaudisCrypt.ROTest
open GaudisCrypt GaudisCrypt.EC

clone GaudisCrypt.Lib.RO.CollisionResistance as Test with type X <- Bool, type Y <- Bool
open Test Test.G Test.G.H Test.G.H.R

module Choose : Test.G.Step {
  proc step () : Unit {
    Test.G.Round.query <- $Test.G.Round.answer;
    Test.Collision.first <- true;
    Test.Collision.second <- false;
    return ()
  };
}

example (m : VariableAssignment) :
    Pr[ Exp(Miss, (Collision.run Choose 0)).main (()) @ &m : §res ] ≤
      ((0 : ℝ) + 2) * (0 + 1) / (2 * Fintype.card Bool) :=
  Test.cr_lazy_bound(Choose) 0 m

example (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Eager, (Collision.run Choose q)).main (()) @ &m : §res ] ≤
      ((q : ℝ) + 2) * (q + 1) / (2 * Fintype.card Bool) :=
  Test.cr_eager_bound(Choose) q m

module Reset : Test.G.Step {
  proc step () : Unit {
    Test.G.Limited.count <- 0;
    return ()
  };
}

example (_m : VariableAssignment) : True := by
  fail_if_success have := Test.cr_lazy_bound(Reset) 1 _m
  trivial

end GaudisCrypt.ROTest

namespace GaudisCrypt.PreimageTest
open GaudisCrypt GaudisCrypt.EC

clone GaudisCrypt.Lib.RO.OneWayness as P with type X <- Bool, type Y <- Fin 3
open P P.G P.G.H P.G.H.R

module Answer : Step {
  proc step () : Unit {
    Round.query <- false;
    OW.response <- true;
    return ()
  };
}

theorem answer_ll : islossless (Step.step Answer) := by islossless

example (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Eager, (Challenge.run (OW.run Answer q))).main (()) @ &m : §res ] ≤
      ((q : ℝ) + 1) / Fintype.card (Fin 3) + (q + 1) / Fintype.card Bool :=
  P.ow_eager_bound(Answer) answer_ll q m

end GaudisCrypt.PreimageTest

namespace GaudisCrypt.SwitchTest
open GaudisCrypt GaudisCrypt.EC

clone GaudisCrypt.Lib.RO.Switching as S with type X <- Bool, type Y <- Bool
open S S.G S.G.H S.G.H.R

module One using (O : POracle) {
  proc run (_u : Unit) : Bool {
    var y : Bool;
    y <- call O.o (true);
    return $y
  };
}

example (m : VariableAssignment) :
    |Pr[ Exp((Limited 1), One.run).main (()) @ &m : §res ] -
      Pr[ Exp((RP 1), One.run).main (()) @ &m : §res ]| ≤ 0 := by
  have h := S.switch_bound(One.run) (by
    intro O _ hO; phoare_proc; phoare_call hO; phoare_auto) 1 m
  simpa using h

end GaudisCrypt.SwitchTest
