import GaudisCrypt.Logic.StmtSwapCall
import GaudisCrypt.Logic.PHoareExact
import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Syntax.Syntax

/-! Tests of `stmt_swap` on two probabilistic statements (`Logic/StmtSwapCall.lean`). -/

namespace GaudisCrypt.StmtSwapCallTest

open GaudisCrypt

global_var tA : ℕ
global_var tB : ℕ
global_var tC : ℕ

module MA {
  proc get (x : ℕ) : ℕ {
    var r : ℕ;
    r <$ SubProbability.uniform (α := Fin 2);
    tA <- $tA + $x + $r;
    return $tA
  };
}

module MB {
  proc get (x : ℕ) : ℕ {
    var r : ℕ;
    r <$ SubProbability.uniform (α := Fin 2);
    tB <- $tB + $x + $r + $tC;
    return $tB
  };
}

-- EC's `swap 1`: two calls that read the same local `x` (one also a global the other keeps),
-- their modules' variables apart
/--
trace: ⊢ hoare[ True ==> True ] {
      var b : ℕ, x : ℕ, a : ℕ;
      b <- call MB.get.procedure (§x + §tC);
      a <- call MA.get.procedure (§x);
}
-/
#guard_msgs in
example : hoare[ True ==> True ] {
      var x : ℕ, a : ℕ, b : ℕ;
      a <- call MA.get (§x);
      b <- call MB.get (§x + §tC);
    } := by
  stmt_swap 1
  trace_state
  exact hoareStmt_true _ _

-- EC's `swap 2 -1`: a call past a conditional that calls the other module and samples; the
-- guard reads a global that the moved call keeps
/--
trace: ⊢ hoare[ True ==> True ] {
      var w : ℕ, x : ℕ, u : ℕ, z : ℕ;
      w <- call MB.get.procedure (§x);
      if (decide (§tC < §x)) {
        u <- call MA.get.procedure (§x);
        z <- §x + 1;
      } else {
        u <$ pure 0;
      }
}
-/
#guard_msgs in
example : hoare[ True ==> True ] {
      var x : ℕ, u : ℕ, w : ℕ, z : ℕ;
      if (decide (§tC < §x)) {
        u <- call MA.get (§x);
        z <- §x + 1;
      } else {
        u <$ pure 0;
      }
      w <- call MB.get (§x);
    } := by
  stmt_swap 2 -1
  trace_state
  exact hoareStmt_true _ _

-- not when the conditional writes what the call reads
/--
error: stmt_swap: cannot swap
  GaudiProg[
      var x : ℕ, a : ℕ;
      if (decide (§tC < §x)) {
        a <- call MA.get.procedure (§x);
        x <- §x + 1;
      }
]
with
  GaudiProg[
      var b : ℕ, x : ℕ;
      b <- call MB.get.procedure (§x);
]
(neither is deterministic or a sampling)
stmt_swap: no rule to swap
  GaudiProg[
      var x : ℕ;
      x <- §x + 1;
]
with
  GaudiProg[
      var b : ℕ, x : ℕ;
      b <- call MB.get.procedure (§x);
]
-/
#guard_msgs in
example : hoare[ True ==> True ] {
      var x : ℕ, a : ℕ, b : ℕ;
      if (decide (§tC < §x)) {
        a <- call MA.get (§x);
        x <- §x + 1;
      }
      b <- call MB.get (§x);
    } := by
  stmt_swap 2 -1

end GaudisCrypt.StmtSwapCallTest
