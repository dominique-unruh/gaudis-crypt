import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Logic.ECCallFrame
import GaudisCrypt.Logic.PHoareSeq
import GaudisCrypt.Logic.ECWhileHoare
import GaudisCrypt.Logic.ECCallUpto
import GaudisCrypt.Logic.StmtSwap
import GaudisCrypt.Lib.RO.Games

/-!
# Hashed one-time pad

The key is the input of the initial hash in `G.Challenge`. Only the adversary's
subsequent queries count as hits. Both games publish the ciphertext and read
the guess through shared variables, as in `HashedOTP.lean`.
-/

set_option ec.strict true
namespace GaudisCrypt.Lib.Enc.OTP
open GaudisCrypt GaudisCrypt.EC

variable {X Y : Type} [Inhabited X] [Inhabited Y] [DecidableEq X] [Fintype X] [Fintype Y]
theory_params

clone import GaudisCrypt.Lib.RO.Games as G with type X <- X, type Y <- Y
open G.H G.H.R G.H.R.Lazy

module_var Track.hit : Bool

module Track using (O : POracle) : POracle {
  proc o (x : X) : Y {
    var y : Y;
    y <- call O.o ($x);
    if (decide ($x = $Key.secret)) {
      Track.hit <- true;
    }
    return $y
  };
}

module_var Pad.ciphertext : Y
module_var Pad.guess : Bool

variable [AddCommGroup Y]

module Submit (A : Step) (q : ℕ) using (O : POracle) {
  proc run (c : Y) : Bool {
    Pad.ciphertext <- $c;
    _ <- call Rounds(A, q, O).run ();
    return $Pad.guess
  };
}

module Pad (D : Client) (msg : Y) using (O : POracle) {
  proc run (mask : Y) : Bool {
    var b : Bool;
    Track.hit <- false;
    b <- call D(Track(O)).run ($mask + msg);
    return $b
  };
}

noncomputable abbrev Encrypt (A : Step) (q : ℕ) (msg : Y) : Distinguisher :=
  Challenge.run (Pad.run (Submit.run A q) msg)

section
declare module D <: Client {-LRO.m}
theorem enc_game_eq_pre (msg : Y) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Challenge.run (Pad.run D msg))).main (()) @ &m : §res ] =
    Pr[ Exp(LRO, (Programmed.run (Pad.run D msg))).main (()) @ &m : §res ] := by
  exact G.preprogram((Pad.run D msg)) m
end

section
declare module A <: Step {-tables}

theorem enc_transfer (msg : Y) (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Encrypt A q msg)).main (()) @ &m : §res ] =
    Pr[ Exp(Eager, (Encrypt A q msg)).main (()) @ &m : §res ] := by
  unfold Encrypt
  exact G.H.eq_eager_sampling((Challenge.run (Pad.run (Submit.run A q) msg))) m
end

noncomputable abbrev WithPad (msg : Y) (D : Client) : Distinguisher :=
  Programmed.run (Pad.run D msg)

section
declare module D <: Client {-LRO.m, -Track.hit, -Key.secret}
variable (D_ll : ∀ (O <: POracle {-D}), islossless O.o → islossless D(O).run)

include D_ll in
/-- Shift the mask to keep the ciphertext fixed until the first query at the key. -/
theorem guess_le (a b : Y) (m : VariableAssignment) :
    Pr[ Exp(LRO, (WithPad a D)).main (()) @ &m : §res ] ≤
    Pr[ Exp(LRO, (WithPad b D)).main (()) @ &m : §res ] +
    Pr[ Exp(LRO, (WithPad b D)).main (()) @ &m : §Track.hit ] := by
  unfold WithPad
  byequiv; equiv_proc; stmt_inline*; stmt_wp
  equiv_call (_ : §Track.hit, ={Key.secret} ∧
    FMap.eq_except (pred1 §Key.secret{2}) §LRO.m{1} §LRO.m{2}) (lossless := D_ll)
  · equiv_proc; stmt_inline*; equiv_auto; ec_progress
    all_goals simp only [FMap.eq_except, pred1, FMap.domE, FMap.get_setE] at *
    all_goals grind
  · islossless
  · phoare_proc; stmt_inline*; phoare_auto; ec_progress; exact uniform_ll
  · islossless
  stmt_wp
  equiv_rnd (fun x => x + a - b) (fun x => x + b - a)
  equiv_auto; ec_progress
  simp only [pred1, FMap.get_setE] at *; grind

include D_ll in
/-- An independent table detects the first query at the key through its domain. -/
theorem hit_le (msg : Y) (m : VariableAssignment) :
    Pr[ Exp(LRO, (WithPad msg D)).main (()) @ &m : §Track.hit ] ≤
    Pr[ Independent((fun y => y + msg), D).main () @ &m : FMap.dom §LRO.m §Key.secret ] := by
  unfold WithPad
  byequiv; equiv_proc; stmt_inline*; stmt_wp
  equiv_call (_ : FMap.dom §LRO.m §Key.secret, ={Key.secret} ∧ ¬ §Track.hit{1} ∧
    FMap.eq_except (pred1 §Key.secret{2}) §LRO.m{1} §LRO.m{2}) (lossless := D_ll)
  · equiv_proc; stmt_inline*; equiv_auto; ec_progress
    all_goals simp only [FMap.eq_except, pred1, FMap.domE, FMap.get_setE] at *
    all_goals grind
  · islossless
  · phoare_proc; phoare_auto; ec_progress
    · exact uniform_ll
    · rw [FMap.mem_set]; exact .inl (by assumption)
  · islossless
  equiv_auto; ec_progress
  simp only [pred1, FMap.get_setE] at *; grind
end

section
declare module A <: Step {-LRO.m, -Track.hit, -Key.secret}

/-- After deferring the key draw, the adversary has stored at most `q` distinct inputs. -/
theorem independent_bound (msg : Y) (q : ℕ) (m : VariableAssignment) :
    Pr[ Independent((fun y => y + msg), (Submit.run A q)).main () @ &m : FMap.dom §LRO.m §Key.secret ] ≤
      (q : ℝ) / Fintype.card X := by
  byphoare (: True ==> _)
  phoare_proc
  stmt_swap 2 2
  phoare_seq 3 : (True) 1 (ENNReal.ofReal ((q : ℝ) / Fintype.card X)) 1 0 ((FMap.fdom §LRO.m).card ≤ q)
  case invariant =>
    stmt_inline*; stmt_wp
    hoare_while ((FMap.fdom §LRO.m).card ≤ §i ∧ §i ≤ q)
    · hoare_auto
      hoare_call (: True ==> True) / LRO.m
      hoare_auto; ec_progress
      rename_i hx; rw [FMap.fcard_set hx]; omega
    hoare_auto; ec_progress
  case second_E =>
    phoare_auto; ec_intro; intro hs
    exact G.uniform_dom _ q hs
  case second_notE => phoare_auto; ec_progress
  case bound => simp

end

section
variable (A : Step)
variable (A_ll : islossless A.step)
include A_ll in
theorem submit_ll (q : ℕ) (O : POracle) (hO : islossless O.o) :
    islossless (Module.app (Submit.run A q) O) := by
  phoare_proc; phoare_call (G.rounds_ll A A_ll q O hO); phoare_auto
end

section
declare module A <: Step {-LRO.m, -Track.hit, -Key.secret}

variable (A_ll : islossless A.step)
include A_ll in
theorem enc_ind_secure (a b : Y) (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Miss, (Encrypt A q a)).main (()) @ &m : §res ] ≤
    Pr[ Exp(Miss, (Encrypt A q b)).main (()) @ &m : §res ] +
      (q : ℝ) / Fintype.card X := by
  have ll := submit_ll q
  have ha := enc_game_eq_pre((Submit.run A q)) a m
  have hb := enc_game_eq_pre((Submit.run A q)) b m
  have h := guess_le((Submit.run A q)) (fun O _ => ll O) a b m
  have hk := hit_le((Submit.run A q)) (fun O _ => ll O) b m
  exact ha.le.trans (h.trans (add_le_add hb.ge (hk.trans (independent_bound b q m))))
end

section
declare module B <: Step {-tables, -Track.hit, -Key.secret}
variable (B_ll : islossless B.step)
include B_ll in
theorem enc_eager_secure (a b : Y) (q : ℕ) (m : VariableAssignment) :
    Pr[ Exp(Eager, (Encrypt B q a)).main (()) @ &m : §res ] ≤
    Pr[ Exp(Eager, (Encrypt B q b)).main (()) @ &m : §res ] +
      (q : ℝ) / Fintype.card X := by
  rw [← enc_transfer(B), ← enc_transfer(B)]
  exact enc_ind_secure(B) B_ll a b q m
end
end GaudisCrypt.Lib.Enc.OTP
