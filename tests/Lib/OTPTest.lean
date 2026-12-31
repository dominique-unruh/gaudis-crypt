import GaudisCrypt.Lib.Enc.HashedOTP

/-! A concrete client of the hashed one-time pad. -/
set_option ec.strict true
namespace GaudisCrypt.OTPTest
open GaudisCrypt GaudisCrypt.EC

clone GaudisCrypt.Lib.Enc.HashedOTP as T with type X <- ZMod 2, type Y <- ZMod 2
open T T.G T.G.H T.G.H.R

module ReadCiphertext : Step {
  proc step () : Unit {
    Round.query <- $T.Pad.ciphertext;
    Pad.guess <- $Round.answer == $T.Pad.ciphertext;
    return ()
  };
}

theorem reader_ll : islossless (Step.step ReadCiphertext) := by islossless

example (a b : ZMod 2) (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Encrypt ReadCiphertext q a)).main (()) @ &m : §res ] ≤
    Pr[ Exp(Miss, (Encrypt ReadCiphertext q b)).main (()) @ &m : §res ] +
      (q : ℝ) / Fintype.card (ZMod 2) :=
  T.enc_ind_secure(ReadCiphertext) reader_ll a b q m

end GaudisCrypt.OTPTest
