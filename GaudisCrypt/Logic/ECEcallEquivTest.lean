import GaudisCrypt.Logic.ECEcallEquiv
import GaudisCrypt.Logic.ECEcallOneSided
import GaudisCrypt.Logic.ECAuto
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Syntax.Syntax

/-!
# Tests: the two-sided `equiv_ecall (h e₁ … eₙ)`

The logical arguments are read in the states before the calls, which then overwrite the globals
they come from.
-/

set_option ec.strict true
namespace GaudisCrypt.ECEcallEquivTest

global_var cell : ℕ
global_var other : ℕ

module ReadClear {
  proc get () : ℕ {
    var x : ℕ;
    x <- $cell;
    cell <- 0;
    return $x
  };
  proc add (k : ℕ) : ℕ {
    var x : ℕ;
    x <- $cell + $k;
    cell <- 0;
    return $x
  };
}

module Game {
  proc main (n : ℕ) : ℕ {
    var r : ℕ;
    cell <- $n;
    r <- call ReadClear.get ();
    return $r
  };
  proc main2 (n : ℕ) : ℕ {
    var r : ℕ;
    cell <- $n;
    r <- call ReadClear.add ($n);
    return $r
  };
  proc nocall (n : ℕ) : ℕ {
    var r : ℕ;
    cell <- $n;
    r <- $cell;
    return $r
  };
}

private theorem read_clear (x y : ℕ) :
    equiv[ ReadClear.get ~ ReadClear.get :
      §cell{1} = x ∧ §cell{2} = y ==> §res{1} = x ∧ §res{2} = y ] := by
  equiv_proc; equiv_auto; ec_progress

private theorem read_add (x y a b : ℕ) :
    equiv[ ReadClear.add ~ ReadClear.add :
      §cell{1} = x ∧ §cell{2} = y ∧ §arg{1} = a ∧ §arg{2} = b ==>
      §res{1} = x + a ∧ §res{2} = y + b ] := by
  equiv_proc; equiv_auto; ec_progress

-- strictly ordered inputs give strictly ordered results
example : equiv[ Game.main ~ Game.main :
    §arg{1} < §arg{2} ==> §res{1} < §res{2} ] := by
  equiv_proc
  equiv_ecall (read_clear §cell{1} §cell{2})
  equiv_auto; ec_progress

-- EC's frame: a global the callees leave alone keeps its value
example : equiv[ Game.main ~ Game.main :
    §arg{1} < §arg{2} ∧ ={other} ==> §res{1} < §res{2} ∧ ={other} ] := by
  equiv_proc
  equiv_ecall (read_clear §cell{1} §cell{2})
  equiv_auto; ec_progress

-- callees with arguments; a local variable and a global as logical arguments
example : equiv[ Game.main2 ~ Game.main2 :
    §arg{1} < §arg{2} ==> §res{1} < §res{2} ] := by
  equiv_proc
  equiv_ecall (read_add §cell{1} §cell{2} §n{1} §n{2})
  equiv_auto; ec_progress

/-! ### Messages -/

/-- error: equiv_ecall: the specification has no logical variable for this argument -/
#guard_msgs in
example : equiv[ Game.main ~ Game.main :
    §arg{1} < §arg{2} ==> §res{1} < §res{2} ] := by
  equiv_proc
  equiv_ecall (read_clear §cell{1} §cell{2} §cell{2})

/--
error: equiv_ecall: the specification is about
  ReadClear.add.procedure
and the left side calls
  ReadClear.get
-/
#guard_msgs in
example : equiv[ Game.main ~ Game.main :
    §arg{1} < §arg{2} ==> §res{1} < §res{2} ] := by
  equiv_proc
  equiv_ecall (read_add §cell{1} §cell{2} §n{1} §n{2})

/-- error: equiv_ecall: the left side does not end with a call of a module's procedure -/
#guard_msgs in
example : equiv[ Game.nocall ~ Game.nocall :
    §arg{1} < §arg{2} ==> §res{1} < §res{2} ] := by
  equiv_proc
  equiv_ecall (read_clear §cell{1} §cell{2})

end GaudisCrypt.ECEcallEquivTest
