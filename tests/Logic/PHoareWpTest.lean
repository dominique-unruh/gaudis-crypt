import GaudisCrypt.Logic.PHoareWp
import GaudisCrypt.Syntax.PHoareSyntax

/-! # Tests for the `phoare` tactics -/

namespace GaudisCrypt.PHoareWpTest

open GaudisCrypt

moduletype Coin {
  proc flip () -> Bool;
}

module FairCoin : Coin {
  proc flip () : Bool {
    var b : Bool;
    b <$ SubProbability.uniform;
    return $b
  };
}

theorem flip_half : phoare[ FairCoin.flip : True ==> §res = true ] = (1 / 2) := by
  phoare_proc_to_stmt
  phoare_inline 0
  phoare_wp 3
  phoare_skip
  simp

/- ### Calls with a specification -/

module Relay using (C : Coin) {
  proc run () : Bool {
    var b : Bool;
    b <- call C.flip ();
    return $b
  };
}

-- modular: `FairCoin.flip` is not inlined, its judgment is used
example : phoare[ (Module.app Relay.run FairCoin) : True ==> §res = true ] = (1 / 2) := by
  phoare_proc_to_stmt
  phoare_inline 0
  phoare_wp 1
  -- (the call is to `Coin.flip FairCoin`, the record's field: `FairCoin.flip` by `mk_simp`)
  simp only [FairCoin, Coin.flip.mk_simp]
  phoare_call flip_half
  phoare_wp 1
  phoare_skip
  simp

-- an abstract coin, known only by an upper bound
example (C : Coin) (hC : phoare[ C.flip : True ==> §res = true ] ≤ (1 / 3)) :
    phoare[ (Module.app Relay.run C) : True ==> §res = true ] ≤ (1 / 3) := by
  phoare_proc_to_stmt
  phoare_inline 0
  phoare_wp 1
  phoare_call hC
  phoare_wp 1
  phoare_skip
  simp

module TwoFlips using (C : Coin) {
  proc both () : Bool {
    var a : Bool, b : Bool;
    a <- call C.flip ();
    b <- call C.flip ();
    return $a && $b
  };
}

-- the continuation of the second call still depends on `a`: the judgment as a rewrite rule
example : phoare[ (Module.app TwoFlips.both FairCoin) : True ==> §res = true ] = (1 / 4) := by
  phoare_proc_to_stmt
  phoare_inline 0
  phoare_wp 4
  phoare_skip
  phoare_simp [flip_half]
  intro _
  norm_num [← ENNReal.mul_inv]

/- ### The judgment-generic steps (`Logic/Judgment.lean`, `Logic/JudgmentWp.lean`): `stmt_inline`,
`stmt_split`, `stmt_wp` dispatch on the goal's judgment -/

example : phoare[ FairCoin.flip : True ==> §res = true ] = (1 / 2) := by
  phoare_proc_to_stmt
  stmt_inline 0
  stmt_split 3
  stmt_wp 3
  phoare_skip
  simp

example : hoare[ FairCoin.flip : True ==> §res = true ∨ §res = false ] := by
  hoare_proc_to_stmt
  stmt_inline 0
  stmt_split 3
  stmt_wp 3
  hoare_skip
  intro _ a _
  cases a <;> simp

/-! ### `hoare_wp` through a conditional whose branch samples (`hoare_seq_if`) -/

axiom hx : Lens Bool VariableAssignment

example : hoare[ True ==> §hx = true ∨ §hx = false ] {
  var c : Bool;
  c <$ SubProbability.uniform;
  if ($c) {
    hx <$ SubProbability.uniform;
  } else {
    hx <- false;
  }
} := by
  hoare_wp 2
  hoare_skip
  intros
  split_ifs <;> simp

end GaudisCrypt.PHoareWpTest
