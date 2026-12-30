import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Logic.ECGoals

/-!
# Golden tests of the closer on goals about values (`Logic/ECProgress.lean`)

See `Logic/ECAutoTest.lean` for the format; `scripts/update_golden.py` refreshes the expected
text.
-/

namespace GaudisCrypt.ECProgressTest

open GaudisCrypt

variable (P Q : ℤ → Prop)

/-! ## `ec_intros`, `ec_prep` -/

-- every binder introduced: the values under their names, the hypotheses without one
/--
trace: P Q : ℤ → Prop
a b : ℤ
a✝¹ : P a
c : ℤ
a✝ : a = c
⊢ Q b
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : ∀ a b : ℤ, P a → ∀ c : ℤ, a = c → Q b := by
  ec_intros
  trace_state
  sorry

-- the goal of `Logic/ECCloseTest.lean`'s `auto_prep` test: the same steps, the values named
/--
trace: P Q : ℤ → Prop
b c : ℤ
a✝ : Q c → P b
left✝ : P b
right✝ : b < c
⊢ Q b ∧ P c
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : ∀ a b c : ℤ, (P a ∧ a = b) ∧ decide (b < c) = true → (Q c → P b) → Q a ∧ P c := by
  ec_prep
  trace_state
  sorry

-- a witness (no name) equal to a value (named): the name stays
/--
trace: P Q : ℤ → Prop
a : ℤ
right✝ : Q a
⊢ P a
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : ∀ a : ℤ, (∃ w, w = a ∧ Q w) → P a := by
  ec_prep
  trace_state
  sorry

-- after `hoare_auto`: the precondition taken apart, the test a proposition
/--
trace: P Q : ℤ → Prop
x : ℤ
left✝ : P x
right✝ : 0 ≤ x
⊢ Q (if x < 3 then x else 3)
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : hoare[ P §x ∧ 0 ≤ §x ==> Q §y ] {
      var x : ℤ, y : ℤ;
      if (decide ($x < 3)) { y <- $x; } else { y <- 3; }
    } := by
  hoare_auto
  ec_prep
  trace_state
  sorry

-- states of the context: their reads are values, and a frame between two of them an equation
-- of values, which is substituted
/--
trace: P Q : ℤ → Prop
x y : Lens ℤ VariableAssignment
σ τ : VariableAssignment
v✝ v : ℤ
left✝ : P v✝
⊢ Q (v✝ + (v + 1))
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (x y : Lens ℤ VariableAssignment) (σ τ : VariableAssignment) :
    P (x.get σ) ∧ x.get τ = x.get σ ∧ y.get τ = y.get σ + 1 → Q (x.get τ + y.get τ) := by
  ec_prep
  trace_state
  sorry

-- tuples of variables (EC's `sp` over `(p, n) <- e`): by components, then substituted
/--
trace: P Q : ℤ → Prop
R : ℤ → ℤ → Prop
e : ℤ × ℤ
a✝ : R e.1 e.2
⊢ R e.1 e.2
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) (e : ℤ × ℤ) :
    ∀ p n p' n' : ℤ, (p, n) = e → e = (p', n') → R p n → R p' n' := by
  ec_prep
  trace_state
  sorry

#guard_msgs in
example (R : ℤ → ℤ → Prop) (e : ℤ × ℤ) :
    ∀ p n p' n' : ℤ, (p, n) = e → e = (p', n') → R p n → R p' n' := by
  ec_close

/-! ## `ec_values`: the states first -/

-- a rule's side goal about two states (the guards of a two-sided `if`): the reads are values
/--
trace: P Q : ℤ → Prop
x : Lens ℤ ProgramState
⊢ ∀ (x₁ x₂ : ℤ), x₁ = x₂ ∧ P x₁ → decide (x₁ < 3) = decide (x₂ < 3)
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (x : Lens ℤ ProgramState) : ∀ σ₁ σ₂ : ProgramState,
    x.get σ₁ = x.get σ₂ ∧ P (x.get σ₁) → (decide (x.get σ₁ < 3) = decide (x.get σ₂ < 3)) := by
  ec_values
  trace_state
  sorry

-- … and `ec_close` closes it
#guard_msgs in
example (x : Lens ℤ ProgramState) : ∀ σ₁ σ₂ : ProgramState,
    x.get σ₁ = x.get σ₂ ∧ P (x.get σ₁) → (decide (x.get σ₁ < 3) = decide (x.get σ₂ < 3)) := by
  ec_close

-- a state used other than by a read: an error, at the first phase
/--
error: ec_values: a state is still used after the reads are generalized
a state is used other than by a read in normal form in
  R σ✝
goal:
  ∀ (σ : ProgramState), R σ → R σ
-/
#guard_msgs in
example (R : ProgramState → Prop) : ∀ σ : ProgramState, R σ → R σ := by
  ec_close

-- states bound further in (the final memories of a `while` or `conseq`): values too, when the
-- introduction reaches them; the frame `x.get τ = x.get σ` is then an equation of values
/--
trace: P Q : ℤ → Prop
x y : Lens ℤ ProgramState
y1 x2 : ℤ
a✝ : P x2
⊢ Q (x2 + (y1 + 1))
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (x y : Lens ℤ ProgramState) : ∀ σ : ProgramState, P (x.get σ) →
    ∀ τ : ProgramState, x.get τ = x.get σ ∧ y.get τ = y.get σ + 1 → Q (x.get τ + y.get τ) := by
  ec_prep
  trace_state
  sorry

-- a memory in the context (the other side's, in a one-sided rule's side goal): its reads are
-- values too, so that the equations about them are used
/--
trace: P Q : ℤ → Prop
x y : Lens ℤ ProgramState
μ : ProgramState
v : ℤ
a✝ : P (v + 1)
⊢ P (v + 1)
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (x y : Lens ℤ ProgramState) (μ : ProgramState) : ∀ σ : ProgramState,
    x.get σ = x.get μ ∧ y.get μ = x.get μ + 1 → P (y.get μ) → P (x.get σ + 1) := by
  ec_prep
  trace_state
  sorry

#guard_msgs in
example (x y : Lens ℤ ProgramState) (μ : ProgramState) : ∀ σ : ProgramState,
    x.get σ = x.get μ ∧ y.get μ = x.get μ + 1 → P (y.get μ) → P (x.get σ + 1) := by
  ec_close

/-! ## `ec_progress`, `ec_close` -/

-- the goal split, what closes closed, the rest left
/--
trace: case right.left
P Q : ℤ → Prop
b : ℤ
left✝ : 0 ≤ b
right✝ : P b
⊢ Q b
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : ∀ a b : ℤ, 0 ≤ a ∧ a = b ∧ P a → 0 ≤ b + 1 ∧ Q b ∧ P b := by
  ec_progress
  trace_state
  sorry

-- a conditional conclusion: one goal per branch
/--
trace: case pos
P Q : ℤ → Prop
a : ℤ
a✝ : P a
h✝ : a < 3
⊢ Q a
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : ∀ a : ℤ, P a → if a < 3 then Q a else P a := by
  ec_progress
  trace_state
  sorry

-- `ec_close` closes
#guard_msgs in
example : ∀ a b : ℤ, (0 ≤ a ∧ a = b) → 0 ≤ b + 1 := by
  ec_close

-- … or fails, the goal as it was
/--
error: ec_close: a goal is left (state the lemmas EC's `smt` is given, or close it by hand)
P Q : ℤ → Prop
a : ℤ
a✝ : P a
⊢ Q a
-/
#guard_msgs in
example : ∀ a : ℤ, P a → Q a := by
  ec_close

/-! ## Logical goals and mixed goal lists -/

example (a b : ℤ) (h : a = b) : ∀ c : ℤ, c = b → c = a := by
  ec_close

-- the goal as it is, not introduced first: `ec_close` takes the hypotheses apart itself
example : ∀ a b : ℤ, (P a ∧ a = b) ∧ Q b → P b ∧ Q b := by
  ec_close

-- not closed: the error of `ec_close`, nothing changed
/--
error: ec_close: a goal is left (state the lemmas EC's `smt` is given, or close it by hand)
P Q : ℤ → Prop
a : ℤ
a✝ : P a
⊢ Q a
-/
#guard_msgs in
example : ∀ a : ℤ, P a → Q a := by
  ec_close

-- EC's `1,2: auto` over a value goal and a judgment
example : (∀ a : ℤ, a = a) ∧ hoare[ P §x ==> P §x ] {
      var x : ℤ;
      skip;
    } := by
  refine ⟨?_, ?_⟩
  · ec_close
  · hoare_auto

/-! ## `hoare_auto`: a closing attempt that runs into a runtime limit leaves the goal -/

-- `simp_all` on `x = f x` rewrites without end (maximum recursion depth, which `try` does not
-- catch); EC's `auto` leaves what it cannot close, and so does `hoare_auto`: the goal as `ec_skip`
-- left it
/--
trace: P Q : ℤ → Prop
f : ℕ → ℕ
R : ℕ → Prop
⊢ ∀ (x : ℕ), x = f x → R x
---
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option maxRecDepth 200 in
example (f : ℕ → ℕ) (R : ℕ → Prop) : hoare[ §x = f §x ==> R §x ] { var x : ℕ; skip; } := by
  hoare_auto
  trace_state
  sorry

/-! ## Pairs and the memories' equation -/

-- A destructured argument can be used as the value of the whole pair.
-- The two original names must remain available for the rest of the proof.
example (R : ℤ × ℤ → Prop) (a b : ℤ) (h : R (a, b)) :
    ∀ p : ℤ × ℤ, (a, b) = p → R p := by
  ec_prep -splitPairs
  guard_target =ₛ R (a, b)
  exact h

-- a pair's components known equal (`={sa, sc}` taken apart at `x <- (sa, sc)`): the pair put back
-- together (`pair_ext_hyps`, in `ec_prep`)
example (R : ℤ × ℤ → Prop) (a b : ℤ × ℤ) (h₁ : a.1 = b.1) (h₂ : a.2 = b.2) (h : R a) : R b := by
  ec_close

-- two pairs whose components are known as the same values (`x <- (sa, sc)` on both sides, after
-- `sa`, `sc` were taken to one value): one pair
example (R : ℤ × ℤ → Prop) (a b : ℤ × ℤ) (u v : ℤ) (h₁ : a.1 = u + 1) (h₂ : a.2 = v)
    (h₁' : b.1 = u + 1) (h₂' : b.2 = v) (h : R a) : R b := by
  ec_close

-- … also where they are the same values only once another pair is put together (`p`, `q`)
example (R : ℤ × ℤ → Prop) (a b p q : ℤ × ℤ) (hp₁ : p.1 = q.1) (hp₂ : p.2 = q.2)
    (h₁ : a.1 = p.1 + 1) (h₂ : a.2 = p.2) (h₁' : b.1 = q.1 + 1) (h₂' : b.2 = q.2) (h : R a) :
    R b := by
  ec_prep
  assumption

global_var pCount : ℤ
global_var pFlag : Bool

-- the memories' equation that `sp` leaves (`X.set v (… x) = Y.set w (… y)`): a variable both
-- writes leave alone is equal in the two memories (`mem_eq_read`, in `ec_progress`)
example (g₁ g₂ : VariableAssignment) (v w : ℤ) (h : pCount.set v g₁ = pCount.set w g₂) :
    pFlag.get g₁ = pFlag.get g₂ := by
  ec_close

-- A call frame can still mention writes when the program states have been
-- eliminated. Both the conclusion and earlier hypotheses must see the same value.
example (g : VariableAssignment) (flag : Bool) (n : ℤ) (h : pFlag.get g = flag) :
    pFlag.get (pCount.set n g) = flag := by
  ec_close

example (g : VariableAssignment) (n : ℤ) (R : Bool → Prop)
    (h : R (pFlag.get (pCount.set n g))) : R (pFlag.get g) := by
  ec_close

example (g : VariableAssignment) (n : ℤ) (b : Bool) :
    pFlag.get (pFlag.set b (pCount.set n g)) = b := by
  ec_close

-- An arbitrary module sees the same globals on either branch of a conditional
-- update outside its region. No variable name or concrete module is required.
example {M : Type _} [IsModule M] (A : M) (g g' : VariableAssignment)
    (X : Lens ℤ VariableAssignment) (i : ℤ) (b : Bool)
    (h : X.footprint ≤ (varsFootprint (globalsOfModule A))ᶜ)
    (he : (Module.glob A).get g = (Module.glob A).get g') :
    (Module.glob A).get (if b then X.set i g else g) = (Module.glob A).get g' := by
  ec_close

/-! ## Boolean guards -/

-- a split loop's guard, `(a && b) = true` or `= false`, and `decide p = !false`: taken apart
-- for `omega` (`ec_progress`'s alternative; the goals it does not close keep the guards)
example (i n : ℤ) (h : (decide (i < n) && decide (i + 1 < n)) = true) : i + 1 < n := by
  ec_close

example (i n : ℤ) (h : (decide (i < n) && decide (i < n - 1)) = false) (h' : i < n) :
    n ≤ i + 1 := by
  ec_close

example (i n : ℤ) (h : decide (i < n) = !false) : i < n := by
  ec_close

-- The synchronized split proves the guard and keeps both branch goals.
example : equiv[ ={b} ==> ={y} ] {
      var b : Bool, y : ℕ;
      if ($b) { y <- 0; } else { y <- 2; }
    } ~ {
      var b : Bool, y : ℕ;
      if ($b) { y <- 0; } else { y <- 2; }
    } := by
  stmt_if!
  case «then» => equiv_auto
  case «else» => equiv_auto

-- A common postcondition does not imply that the two tests agree.
example : equiv[ True ==> ={y} ] {
      var b : Bool, y : ℕ;
      if ($b) { y <- 1; } else { y <- 1; }
    } ~ {
      var b : Bool, y : ℕ;
      if ($b) { y <- 1; } else { y <- 1; }
    } := by
  fail_if_success stmt_if!
  stmt_if{1} <;> stmt_if{2} <;> equiv_auto

end GaudisCrypt.ECProgressTest
