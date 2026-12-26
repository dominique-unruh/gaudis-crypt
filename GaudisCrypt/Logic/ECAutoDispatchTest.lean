import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Syntax.Syntax

/-!
# Judgment-specific automation

Check that each command accepts only its own judgment. A single probabilistic
command covers both support obligations and expectations.
-/

namespace GaudisCrypt.ECAutoDispatchTest

open GaudisCrypt GaudisCrypt.EC

-- A removed command should not become an alternative spelling through an import.
run_cmd do
  if let .ok _ := Lean.Parser.runParserCategory (← Lean.getEnv) `tactic "ec_auto" then
    throwError "unexpected generic auto tactic"

example : hoare[ True ==> True ] { skip; } := by
  fail_if_success equiv_auto
  fail_if_success phoare_auto
  hoare_auto

example : equiv[ True ==> True ] { skip; } ~ { skip; } := by
  fail_if_success hoare_auto
  fail_if_success phoare_auto
  equiv_auto

example : phoare[ True ==> True ] = 1 { skip; } := by
  fail_if_success hoare_auto
  fail_if_success equiv_auto
  phoare_auto

example (P : Prop) : P → P := by
  fail_if_success hoare_auto
  fail_if_success equiv_auto
  fail_if_success phoare_auto
  ec_close

variable (d : SubProbability Bool) (R : Bool → Prop)

-- An exact bound of one on an event generates a losslessness condition
-- and a universal quantifier restricted to the support.
example (hd : is_lossless d) (hR : ∀ v, R v) :
    phoare[ True ==> R §outcome ] = 1 {
      var outcome : Bool;
      outcome <$ d;
    } := by
  phoare_auto
  guard_target =ₛ is_lossless d ∧ ∀ v ∈ d.support, R v
  exact ⟨hd, fun v _ => hR v⟩

-- The constant expectation one is treated as the event True on the event path.
example (h : (d.expected fun _ => 1) = 1) :
    phoare[ True ==> 1 ] = 1 {
      var outcome : Bool;
      outcome <$ d;
    } := by
  phoare_auto
  guard_target =ₛ is_lossless d
  exact (is_lossless_iff_expected d).mpr h

-- An upper bound of one does not justify the event rule.
example (h : (d.expected fun v => indicatorE (R v)) ≤ 1) :
    phoare[ True ==> R §outcome ] ≤ 1 {
      var outcome : Bool;
      outcome <$ d;
    } := by
  phoare_auto
  show (d.expected fun v => indicatorE (R v)) ≤ 1
  exact h

-- Equality at a different bound must still compute an expectation.
example (h : (d.expected fun v => indicatorE (R v)) = 0) :
    phoare[ True ==> R §outcome ] = 0 {
      var outcome : Bool;
      outcome <$ d;
    } := by
  phoare_auto
  show (d.expected fun v => indicatorE (R v)) = 0
  exact h

-- Even at bound one, a general payoff need not be an event.
example (payoff : Bool → ENNReal) (h : d.expected payoff = 1) :
    phoare[ True ==> payoff §outcome ] = 1 {
      var outcome : Bool;
      outcome <$ d;
    } := by
  phoare_auto
  show (d.expected fun v => payoff v) = 1
  exact h

-- Conditional sampling can leave an expectation. The preceding assignment
-- must still be processed, even when the calculation started with an event.
example (h : (d.expected fun _ => 1) = 1) :
    phoare[ True ==> 1 ] = 1 {
      var flag : Bool, outcome : Bool;
      flag <- true;
      if ($flag) { outcome <$ d; }
    } := by
  phoare_auto

global_var checkFlag : Bool

-- A read of a fixed memory stays linked to that memory.
example (m : VariableAssignment) :
    hoare[ §allGlobals = m ==> §checkFlag = checkFlag.get m ] { skip; } := by
  hoare_auto

-- A probability statement can fix the initial globals independently of the event.
example (m : VariableAssignment) (hd : is_lossless d) (hR : ∀ v, R v) :
    phoare[ §allGlobals = m ==> R §outcome ] = 1 {
      var outcome : Bool;
      outcome <$ d;
    } := by
  phoare_auto
  guard_target =ₛ ∀ g : VariableAssignment, g = m → is_lossless d ∧ ∀ v ∈ d.support, R v
  exact fun _ _ => ⟨hd, fun v _ => hR v⟩

-- Arbitrary predicates on states cannot be normalized into value goals.
example (P Q : ProgramState → Prop) (h : ∀ s, P s → Q s) :
    hoareStmt P StmtWithHoles.skip Q := by
  fail_if_success hoare_auto
  fail_if_success ec_skip
  exact hoare_skip_of_imp h

example (P : ProgramState → ProgramState → Prop) :
    prhlStmt P StmtWithHoles.skip StmtWithHoles.skip P := by
  fail_if_success equiv_auto
  fail_if_success ec_skip
  apply prhlStmt_skip
  exact fun _ _ h => h

end GaudisCrypt.ECAutoDispatchTest
