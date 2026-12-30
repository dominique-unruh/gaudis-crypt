import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.PHoare
import GaudisCrypt.Logic.PRHLStmt

/-!
# Code that computes a function

A procedure of an extracted program that samples nothing, whose loops terminate, and that
touches only its own variables computes a function of its arguments.  This file derives that
function from the code, without a hand-written specification:

* `Stmt.FunL c u`: the statement `c` runs as the function `u` on the locals — it terminates,
  and from any globals and the locals `l` it ends with the same globals and the locals `u l`.
  Rules by the shape of the code: `Stmt.FunL.assign`, `seq`, `ite`, `call`, and
  `while_of_hoare` for a loop, whose function is `whileFun` (iterate the body's function while
  the test holds) once a variant decreases — a Hoare triple about the body, proven with the
  tactics of the logic.  The side conditions "reads and writes locals only" are equations
  between states that hold by `rfl` for code over local variables.
* `Procedure.IsFun p F`: the procedure `p` returns `F a` on the arguments `a` and leaves the
  globals alone, with probability one (`Procedure.IsFun.of_body`).  It is lossless, and a call
  of it is a function on the caller's locals (`Stmt.FunL.call`).

The function obtained is a composition of the code's own steps (`whileFun`, the assignments'
updates): it says *that* the code computes a function, not which one.
-/

namespace GaudisCrypt

open VariableAssignment in
/-- `c` runs as the function `u` on the locals: it terminates, and from the globals `g` and the
locals `l` it ends with the same globals and the locals `u l`, whatever the globals. -/
def Stmt.FunL (c : Stmt) (u : VariableAssignment → VariableAssignment) : Prop :=
  ∀ (g : ProgramState → ENNReal) (σ : ProgramState), c.ewp g σ = g ⟨σ.globals, u σ.locals⟩

namespace Stmt.FunL

variable {p q body : Stmt} {up uq u : VariableAssignment → VariableAssignment}

/-- An assignment that reads and writes locals only. -/
theorem assign {α} (x : Setter α ProgramState) (e : Getter α ProgramState)
    (h : ∀ gl l, x.set (e.get ⟨gl, l⟩) ⟨gl, l⟩ =
      ⟨gl, (x.set (e.get ⟨VariableAssignment.init, l⟩) ⟨VariableAssignment.init, l⟩).locals⟩) :
    Stmt.FunL (StmtWithHoles.assign x e) (fun l =>
      (x.set (e.get ⟨VariableAssignment.init, l⟩) ⟨VariableAssignment.init, l⟩).locals) := by
  intro g σ
  rw [Stmt.ewp_assign]
  exact congrArg g (h σ.globals σ.locals)

theorem skip_stmt : Stmt.FunL StmtWithHoles.skip id := by
  intro g σ
  simp only [Stmt.ewp, programDenotation, ProgramDenotation.skip, wp_pure, id]

theorem seq (hp : Stmt.FunL p up) (hq : Stmt.FunL q uq) :
    Stmt.FunL (StmtWithHoles.seq p q) (fun l => uq (up l)) := by
  intro g σ
  rw [Stmt.ewp_seq, hp, hq]

/-- A conditional whose test reads locals only. -/
theorem ite {c : Getter Bool ProgramState}
    (hc : ∀ gl l, c.get ⟨gl, l⟩ = c.get ⟨VariableAssignment.init, l⟩)
    (hp : Stmt.FunL p up) (hq : Stmt.FunL q uq) :
    Stmt.FunL (StmtWithHoles.ifThenElse c p q)
      (fun l => if c.get ⟨VariableAssignment.init, l⟩ then up l else uq l) := by
  intro g σ
  have hp' := hp g σ
  have hq' := hq g σ
  simp only [Stmt.ewp] at hp' hq' ⊢
  simp only [programDenotation, wp_bind, wp_get_g, AsGetter.toG, id_eq, wp_ite]
  rw [← hc σ.globals σ.locals]
  cases c.get σ
  · simpa using hq'
  · simpa using hp'

/-- What a Hoare triple says of a statement that runs as a function. -/
theorem of_hoare (hb : Stmt.FunL body u) {A B : ProgramState → Prop} (h : hoareStmt A body B)
    (σ : ProgramState) (hA : A σ) : B ⟨σ.globals, u σ.locals⟩ := by
  classical
  have h0 := hoareStmt_iff_wp.mp h σ hA
  have h1 := hb (fun τ => if B τ then 0 else 1) σ
  simp only [Stmt.ewp] at h1
  have e : (Set.indicator {r : Unit × ProgramState | ¬ B r.2} fun _ => (1 : ENNReal)) =
      fun r => if B r.2 then 0 else 1 := by
    funext r
    by_cases hr : B r.2 <;> simp [Set.indicator, hr]
  rw [e, h1] at h0
  by_contra hB
  simp [hB] at h0

end Stmt.FunL

/-- The function of a loop: `u` while `b`, for a body that decreases the variant `V`. -/
noncomputable def whileFun (b : VariableAssignment → Bool)
    (u : VariableAssignment → VariableAssignment) (V : VariableAssignment → ℕ)
    (hV : ∀ l, b l = true → V (u l) < V l) (l : VariableAssignment) : VariableAssignment :=
  if _h : b l = true then whileFun b u V hV (u l) else l
termination_by V l
decreasing_by exact hV l ‹_›

namespace Stmt.FunL

variable {body : Stmt} {u : VariableAssignment → VariableAssignment}

/-- A loop whose test reads locals only and whose body decreases the variant `V`. -/
theorem while_of_variant {c : Getter Bool ProgramState}
    (hc : ∀ gl l, c.get ⟨gl, l⟩ = c.get ⟨VariableAssignment.init, l⟩)
    (hb : Stmt.FunL body u) (V : VariableAssignment → ℕ)
    (hV : ∀ l, c.get ⟨VariableAssignment.init, l⟩ = true → V (u l) < V l) :
    Stmt.FunL (StmtWithHoles.while c body)
      (whileFun (fun l => c.get ⟨VariableAssignment.init, l⟩) u V hV) := by
  intro g σ
  obtain ⟨gl, l⟩ := σ
  suffices H : ∀ n l, V l = n → Stmt.ewp (StmtWithHoles.while c body) g ⟨gl, l⟩ =
      g ⟨gl, whileFun (fun l => c.get ⟨VariableAssignment.init, l⟩) u V hV l⟩ from H _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn
    rw [Stmt.ewp_while_unfold, whileFun]
    by_cases h : c.get ⟨VariableAssignment.init, l⟩ = true
    · rw [hc gl l, if_pos h, hb, dif_pos h]
      exact ih _ (hn ▸ hV l h) _ rfl
    · rw [hc gl l, if_neg h, dif_neg h]

/-- `while_of_variant`, the variant's decrease given as a Hoare triple about the body (proven
with the tactics of the logic).  The variant `V` is written over the program state; it is read
at the locals. -/
theorem while_of_hoare {c : Getter Bool ProgramState}
    (hc : ∀ gl l, c.get ⟨gl, l⟩ = c.get ⟨VariableAssignment.init, l⟩)
    (hb : Stmt.FunL body u) (V : ProgramState → ℕ)
    (hV : ∀ z, hoareStmt (fun σ => c.get σ = true ∧ V σ = z) body (fun σ => V σ < z)) :
    Stmt.FunL (StmtWithHoles.while c body)
      (whileFun (fun l => c.get ⟨VariableAssignment.init, l⟩) u
        (fun l => V ⟨VariableAssignment.init, l⟩)
        (fun l hl => by
          have h := hb.of_hoare (hV (V ⟨VariableAssignment.init, l⟩))
            ⟨VariableAssignment.init, l⟩ ⟨hl, rfl⟩
          exact h)) :=
  while_of_variant hc hb _ _

end Stmt.FunL

/-- `p` computes the function `F` of its arguments, and leaves the globals alone: it terminates,
with the result `F a` and the globals it started from. -/
def Procedure.IsFun {sig} (p : Procedure sig) (F : sig.ParamType → sig.ret) : Prop :=
  ∀ (a : sig.ParamType) (G : sig.ret → VariableAssignment → ENNReal) (gl : VariableAssignment),
    p.ewp a G gl = G (F a) gl

/-- A procedure whose body runs as a function on the locals, and returns a value of the
locals, computes a function. -/
theorem Procedure.IsFun.of_body {sig} {p : Procedure sig}
    {u : VariableAssignment → VariableAssignment} (hb : Stmt.FunL p.body u)
    (hr : ∀ gl l, p.return_val.get ⟨gl, l⟩ = p.return_val.get ⟨VariableAssignment.init, l⟩) :
    p.IsFun (fun a => p.return_val.get ⟨VariableAssignment.init, u (p.initLocals a)⟩) := by
  intro a G gl
  rw [Procedure.ewp_eq_body_ret, hb, hr]

/-- A call of a procedure that computes a function, with arguments and result in locals. -/
theorem Stmt.FunL.call {sig} {p : Procedure sig} {F : sig.ParamType → sig.ret} (hp : p.IsFun F)
    (x : Setter sig.ret ProgramState) (args : Getter sig.ParamType ProgramState)
    (h : ∀ gl l, x.set (F (args.get ⟨gl, l⟩)) ⟨gl, l⟩ =
      ⟨gl, (x.set (F (args.get ⟨VariableAssignment.init, l⟩))
        ⟨VariableAssignment.init, l⟩).locals⟩) :
    Stmt.FunL (Stmt.call x p args)
      (fun l => (x.set (F (args.get ⟨VariableAssignment.init, l⟩))
        ⟨VariableAssignment.init, l⟩).locals) := by
  intro g σ
  rw [Stmt.ewp_call]
  simp only
  rw [hp]
  exact congrArg g (h σ.globals σ.locals)

/-- A procedure that computes `F` is lossless. -/
theorem Procedure.IsFun.lossless {sig} {p : Procedure sig} {F : sig.ParamType → sig.ret}
    (h : p.IsFun F) : p.IsLossless := fun a gl => h a _ gl

/-- The specification, with probability one, of a procedure that computes `F`: a postcondition
that holds of `F a` and the globals at the start. -/
theorem Procedure.IsFun.phoare {sig} {p : Procedure sig} {F : sig.ParamType → sig.ret}
    (h : p.IsFun F) {A : sig.ParamType → VariableAssignment → Prop}
    {Q : sig.ret → VariableAssignment → Prop} (hQ : ∀ a g, A a g → Q (F a) g) :
    phoareProc A p (fun r g => indicatorE (Q r g)) Eq (fun _ _ => 1) := by
  intro a g hA
  change p.ewp a _ g = 1
  rw [h]
  exact indicatorE_of (hQ a g hA)

/-- The function a procedure computes is unique. -/
theorem Procedure.IsFun.unique {sig} {p : Procedure sig} {F F' : sig.ParamType → sig.ret}
    (h : p.IsFun F) (h' : p.IsFun F') : F = F' := by
  classical
  funext a
  by_contra hne
  have e := (h a (fun r _ => if r = F a then 1 else 0) VariableAssignment.init).symm.trans
    (h' a (fun r _ => if r = F a then 1 else 0) VariableAssignment.init)
  simp [Ne.symm hne] at e

/-! ## Steps

`funl_auto` takes a goal `Stmt.FunL c ?u` apart along the code as far as assignments,
sequences and conditionals go; what is left are the loops (`funl_while V`) and the calls
(`funl_call h`). -/

open Lean Elab Tactic Meta in
/-- The goals that are propositions first: the steps below leave the functions still to be found
as goals among the judgments, and they are filled by solving the judgments. -/
elab "props_first" : tactic => do
  let gs ← getUnsolvedGoals
  let (ps, ns) ← gs.partitionM fun g => g.withContext do isProp (← g.getType)
  setGoals (ps ++ ns)

/-- `Stmt.FunL` of an assignment over locals. -/
macro "funl_assign" : tactic =>
  `(tactic| (refine Stmt.FunL.assign _ _ ?_; intro _ _; rfl))

open Lean Elab Tactic Meta in
/-- Match statement constructors without unfolding `Stmt.FunL` into an expectation
when a rule does not apply. Local state equations still reduce normally. -/
elab "funl_steps" : tactic =>
  withCanUnfoldPred (fun cfg info =>
      if info.name == ``Stmt.FunL then pure false else canUnfoldDefault cfg info) do
    evalTactic (← `(tactic| repeat' first
      | exact Stmt.FunL.skip_stmt
      | funl_assign
      | apply Stmt.FunL.seq
      | focus (apply Stmt.FunL.ite; all_goals try (intro _ _; rfl))))

/-- `Stmt.FunL` of straight-line code: sequences, assignments, conditionals, `skip`; loops and
calls are left as goals, in the order of the code (with the functions still to be found, which
the later steps fill). -/
macro "funl_auto" : tactic => `(tactic| (funl_steps; props_first))

/-- `funl_while V`: a loop with the variant `V` (a natural number of the program state): goals
`hV`, the decrease of `V` as a Hoare triple for every value `z`, and `hb`, the body. -/
macro "funl_while " V:term:max : tactic =>
  `(tactic| (focus (apply Stmt.FunL.while_of_hoare (V := $V) <;> try (intro _ _; rfl))
             props_first))

/-- `funl_call h`: a call of a procedure that computes a function (`h : Procedure.IsFun p F`). -/
macro "funl_call " h:term:max : tactic =>
  `(tactic| (refine Stmt.FunL.call $h _ _ ?_; intro _ _; rfl))

end GaudisCrypt
