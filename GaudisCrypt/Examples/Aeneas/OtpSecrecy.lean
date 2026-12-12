import GaudisCrypt.Examples.Aeneas.OtpSpec
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.PrSyntax
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.PrTactics
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.ECCallEquiv
import GaudisCrypt.Logic.ECRnd
import Mathlib.Data.Fintype.Vector

/-!
# A one-time pad written in Rust is perfectly secret

The cipher of this file is the Rust function `otp_block` of `otp.rs`, as Aeneas extracts it
(`Otp.lean`): the game calls the extracted function itself.  The games and the theorem are those
of `Examples/OTP.lean`.  The adversary picks a block `m`, sees a ciphertext and guesses a bit.
In the real game the ciphertext is `otp_block k m` for a fresh uniform key `k`; in the ideal
game it is a uniform block.  The two games are equivalent for every adversary (`real_ideal`),
so the guess has the same distribution in both (`real_ideal_Pr`).

How the two worlds meet:

* Aeneas gives a function into `Result`.  A game needs a value: `value x` is the result of the
  computation `x`, and a default if `x` fails.  `OtpSpec.otp_block_eq` says that `otp_block`
  never fails and returns `xorBlock k m`, so `value (otp_block k m) = xorBlock k m`
  (`value_otp_block`).
* An expression of a game is any Lean term, so the extracted function stands in the program as
  it is.  The proof is the one of `Examples/OTP.lean`: the sampling rule with the bijection
  `fun k => xorBlock k m`, which is its own inverse (`OtpSpec.xorBlock_xorBlock`).
* Sampling a key needs the type of blocks to be finite: instances below.
-/

set_option ec.strict true
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false

namespace GaudisCrypt.Examples.RustOtp

open GaudisCrypt GaudisCrypt.EC

/-! ## The blocks are finitely many -/

/-- A byte has finitely many values. -/
instance : Fintype Aeneas.Std.U8 :=
  Fintype.ofEquiv (Fin (2 ^ 8))
    (BitVec.equivFin.symm.toEquiv.trans
      ⟨fun b => (⟨b⟩ : Aeneas.Std.U8), fun x => x.bv, fun _ => rfl, fun _ => rfl⟩)

theorem usize16_val : (Aeneas.Std.Usize.ofNat 16 (by scalar_tac)).val = 16 := by scalar_tac

/-- There are finitely many blocks. -/
noncomputable instance : Fintype block :=
  Fintype.ofEquiv (List.Vector Aeneas.Std.U8 16)
    (Equiv.subtypeEquivRight fun l => by rw [usize16_val])

/-- The uniform distribution on blocks. -/
noncomputable abbrev dblock : SubProbability block := SubProbability.uniform

/-! ## From `Result` to a value -/

/-- The result of an extracted computation; a default value if it fails. -/
def value {α : Type} [Inhabited α] (x : Aeneas.Std.Result α) : α :=
  match x with
  | .ok v => v
  | _ => default

/-- The value of the Rust function: it does not fail (`otp_block_eq`). -/
@[simp] theorem value_otp_block (k m : block) : value (otp_block k m) = xorBlock k m := by
  rw [otp_block_eq]; rfl

/-! ## The games -/

moduletype Adversary {
  proc choose () -> block;
  proc guess (c : block) -> Bool;
}

module Real using (A : Adversary) {
  proc main () : Bool {
    var m : block, k : block, c : block, b : Bool;
    m <- call A.choose ();
    k <$ dblock;
    c <- (value (otp_block $k $m));
    b <- call A.guess ($c);
    return $b
  };
}

module Ideal using (A : Adversary) {
  proc main () : Bool {
    var m : block, c : block, b : Bool;
    m <- call A.choose ();
    c <$ dblock;
    b <- call A.guess ($c);
    return $b
  };
}

section

declare module A <: Adversary

/-- **Perfect secrecy of the Rust one-time pad**: the real and the ideal game are equivalent,
for every adversary. -/
theorem real_ideal :
    equiv[ Real(A).main ~ Ideal(A).main : ={glob A} ==> ={res, glob A} ] := by
  equiv_proc
  equiv_call (_ : True); stmt_wp
  equiv_rnd (fun k => xorBlock k §m{1}) (fun c => xorBlock c §m{1})
  equiv_call (_ : True)
  equiv_auto
  smt_close [xorBlock_xorBlock, value_otp_block]

/-- **Perfect secrecy, as probabilities**: the guess has the same distribution in the two
games. -/
theorem real_ideal_Pr (m : VariableAssignment) :
    Pr[ Real(A).main () @ &m : §res ] = Pr[ Ideal(A).main () @ &m : §res ] := by
  byequiv (real_ideal A)

end

end GaudisCrypt.Examples.RustOtp
