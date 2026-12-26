import GaudisCrypt.Logic.ECProcInv
import GaudisCrypt.Logic.ECCallFrame
import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Syntax.Syntax

/-!
# Golden tests of `equiv_proc (I)` and `equiv_conseq_frame H`

(`Logic/ECProcInv.lean`; see `Logic/ECAutoTest.lean` for the format, `scripts/update_golden.py`
refreshes the expected text.)  Two oracles that count in steps of one and of two, a declared
adversary with one procedure, and a declared functor with two procedures: one with a rule tagged
`@[proc_inv]` (its oracle list a hypothesis), one without (it may call all of the oracles).
-/

namespace GaudisCrypt.ECProcInvTest

open GaudisCrypt

global_var pCount : ℤ
global_var pOther : ℤ

moduletype Orc {
  proc get (x : ℤ) -> ℤ;
}

moduletype Two {
  proc p (x : ℤ) -> ℤ;
  proc q (x : ℤ) -> ℤ;
}

/-- An adversary with oracle access. -/
abbrev ADV := Orc →ₘ procmod () → ℤ

/-- A functor with two procedures (a simulator). -/
abbrev SIM := Orc →ₘ Two

module Inc : Orc {
  proc get (x : ℤ) : ℤ {
    pCount <- $pCount + 1;
    return $x
  };
}

module Inc2 : Orc {
  proc get (x : ℤ) : ℤ {
    pCount <- $pCount + 2;
    return $x
  };
}

/-- `Inc.get` touches `pCount` (EC reads a concrete module's globals off its code). -/
@[fp_bound] theorem fvP_Inc_get : FVP.fvP Inc.get ≤ pCount.footprint := by
  fp_module pCount

/-- `Inc2.get` touches `pCount`. -/
@[fp_bound] theorem fvP_Inc2_get : FVP.fvP Inc2.get ≤ pCount.footprint := by
  fp_module pCount

/-- The two oracles keep `pCount{2} = 2 * pCount{1}`. -/
theorem Inc_Inc2 : equiv[ Inc.get (x) ~ Inc2.get (x) :
    ={x} ∧ §pCount{2} = 2 * §pCount{1} ==> ={res} ∧ §pCount{2} = 2 * §pCount{1} ] := by
  equiv_proc; equiv_auto
  rintro _ _ _ _ ⟨rfl, h⟩
  exact ⟨rfl, by rw [h]; ring⟩

/-! ## `hoare_call (: P ==> Q) / x` -/

-- EC's `call (: true ==> true)` in a Hoare triple, past `pOther`, which `Inc.get` does not write
-- (EC, for the side goal of `rcondt`: `by auto; inline*; auto; conseq (: _ ==> true); auto`); the
-- trivial triple about the callee is closed
/--
trace: ⊢ hoare[ §pOther = 0 ==> ∀ (r : ℤ) (g : VariableAssignment), pOther.get g = §pOther → pOther.get g = 0 ] {
      skip;
}
-/
#guard_msgs in
example : hoare[ §pOther = 0 ==> §pOther = 0 ] {
      var x : ℤ, r : ℤ;
      r <- call (Inc.get).procedure (§x);
    } := by
  hoare_call (: True ==> True) / pOther
  trace_state
  hoare_auto

/-! ## `clear_decl_hyps` (what the closers do in front of `simp_all`) -/

-- a declared module's restriction is cleared (`simp_all` would simplify it, at a cost); the
-- other hypotheses stay
/--
trace: A : Orc
p : Prop
hp : p
⊢ p
-/
#guard_msgs in
example (A : Orc) [Module.Declared A {pCount.var}] (p : Prop) (hp : p) : p := by
  clear_decl_hyps
  trace_state
  exact hp

/-! ## `equiv_call (H)`, the callees spelled differently -/

-- EC's `call Inc_Inc2` where the calls name the oracles behind a record (a game that passes its
-- oracle on as `Orc.mk { get := … }`): `H` is taken to the callees as the calls spell them
/--
trace: ⊢ equiv[ ={x} ∧ §pCount{2} = 2 * §pCount{1} ==>
      (={x} ∧ §pCount{2} = 2 * §pCount{1}) ∧
        ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
          r₁ = r₂ ∧ pCount.get g₂ = 2 * pCount.get g₁ → r₁ = r₂ ∧ pCount.get g₂ = 2 * pCount.get g₁ ]
      {
      var x : ℤ;
      skip;
} ~
    {
      skip;
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : equiv[ ={x} ∧ §pCount{2} = 2 * §pCount{1} ==> ={r} ∧ §pCount{2} = 2 * §pCount{1} ] {
      var x : ℤ, r : ℤ;
      r <- call ((Orc.mk { get := Inc.get }).get).procedure (§x);
    } ~ {
      var x : ℤ, r : ℤ;
      r <- call ((Orc.mk { get := Inc2.get }).get).procedure (§x);
    } := by
  equiv_call (Inc_Inc2)
  trace_state
  sorry

/-! ## `equiv_conseq_frame H` -/

-- EC's `conseq H`: `pOther`, which the goal's postcondition reads and the procedures do not
-- write, keeps its value (the two frames of `post`); `pre` is closed
/--
trace: case post
R : ℤ → ℤ → Prop
⊢ ∀ (a₁ : (procsig (ℤ) → ℤ).ParamType) (g₁ : VariableAssignment) (a₂ : (procsig (ℤ) → ℤ).ParamType)
    (g₂ : VariableAssignment),
    a₁ = a₂ ∧ pCount.get g₂ = 2 * pCount.get g₁ →
      ∀ (r₁ : ℤ) (τ₁ : VariableAssignment) (r₂ : ℤ) (τ₂ : VariableAssignment),
        r₁ = r₂ ∧ pCount.get τ₂ = 2 * pCount.get τ₁ →
          pOther.get τ₁ = pOther.get g₁ → pOther.get τ₂ = pOther.get g₂ → R (pOther.get τ₁) (pOther.get τ₂)
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) : equiv[ Inc.get (x) ~ Inc2.get (x) :
    ={x} ∧ §pCount{2} = 2 * §pCount{1} ==> R §pOther{1} §pOther{2} ] := by
  equiv_conseq_frame Inc_Inc2
  trace_state
  all_goals sorry

-- both implications trivial: no goal is left (EC's `by conseq H`)
example : equiv[ Inc.get (x) ~ Inc2.get (x) :
    ={x, pOther} ∧ §pCount{2} = 2 * §pCount{1} ==>
    ={res, pOther} ∧ §pCount{2} = 2 * §pCount{1} ] := by
  equiv_conseq_frame Inc_Inc2

/-! ## `equiv_proc (I)` on a declared adversary -/

section

declare module A <: ADV {-pCount, -pOther}

-- EC's `proc (I)`: the oracle's judgment, EC's `={arg} ∧ I ==> ={res} ∧ I` (the oracles' writes
-- keep `glob A`); the two implications are closed
/--
trace: case oracle
A : ADV
inst✝ : Module.Declared A ({pCount.var} ∪ {pOther.var})
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ pCount.get g₂ = 2 * pCount.get g₁) Inc.get.procedure Inc2.get.procedure
    fun r₁ g₁ r₂ g₂ ↦ r₁ = r₂ ∧ pCount.get g₂ = 2 * pCount.get g₁
-/
#guard_msgs in
example : equiv[ A(Inc).run ~ A(Inc2).run :
    ={glob A} ∧ §pCount{2} = 2 * §pCount{1} ==> ={res} ∧ §pCount{2} = 2 * §pCount{1} ] := by
  equiv_proc (§pCount{2} = 2 * §pCount{1})
  trace_state
  -- (the oracle is `Orc.get Inc`, the record's field: `Inc.get` by `mk_simp`)
  simp only [Inc, Inc2, Orc.get.mk_simp]
  exact Inc_Inc2

end

/-! ## Procedure-specific oracle restrictions in `equiv_call` and `equiv_proc` -/

namespace Restricted

set_option ec.strict true

global_var cCount : ℤ
moduletype Oracle {
  proc init () → Unit;
  proc get (x : ℤ) → ℤ;
}
abbrev ADV := Oracle →ₘ procmod () → Bool

module Game using (O : Oracle, A : ADV) {
  proc main () : Bool {
    var r : Bool;
    r <- call A(O).run ();
    return $r
  };
}

module Left : Oracle {
  proc init () : Unit { cCount <- 1; return () };
  proc get (x : ℤ) : ℤ { return $x };
}

module Right : Oracle {
  proc init () : Unit { cCount <- 2; return () };
  proc get (x : ℤ) : ℤ { return $x };
}

section
declare module D <: ADV {-cCount}

-- Without a restriction both procedures must preserve the invariant.
example :
    equiv[ Game(Left, D).main ~ Game(Left, D).main : ={glob D, cCount} ==> ={res, cCount} ] := by
  equiv_proc
  equiv_call (_ : §cCount{1} = §cCount{2})
  · equiv_proc; equiv_auto
  · equiv_proc; equiv_auto
  equiv_auto

example (D_init : Module.DependsOnlyOn D Oracle.init.utilities.accessorModule) :
    equiv[ Game(Left, D).main ~ Game(Left, D).main : ={glob D, cCount} ==> ={res, cCount} ] := by
  equiv_proc
  equiv_call (_ : §cCount{1} = §cCount{2})
  · equiv_proc; equiv_auto
  equiv_auto

-- The initializers disagree on cCount. Only the get calls can be equivalent.
variable (D_get : Module.DependsOnlyOn D Oracle.get.utilities.accessorModule)
include D_get in
example :
    equiv[ Game(Left, D).main ~ Game(Right, D).main : ={glob D, cCount} ==> ={res, cCount} ] := by
  equiv_proc
  equiv_call (_ : §cCount{1} = §cCount{2})
  · equiv_proc; equiv_auto
  equiv_auto
end

moduletype Entries {
  proc start () → Unit;
  proc query (x : ℤ) → ℤ;
}
abbrev Sim := Oracle →ₘ Entries

-- Clones can name the same accessor through a different declaration.
noncomputable abbrev startView := Entries.start.utilities

section
declare module S <: Sim {-cCount}
variable (noCalls : Module.DependsOnlyOn (Module.comp startView.accessorModule S)
    (Module.toUnit _))

include noCalls in
example : equiv[ S(Left).start ~ S(Right).start :
    ={glob S, cCount} ==> ={res, glob S, cCount} ] := by
  equiv_proc (§cCount{1} = §cCount{2})

include noCalls in
example : equiv[ S(Left).start ~ S(Right).start : ={glob S} ==> ={res, glob S} ] := by
  equiv_proc (True)

include noCalls in
example (getOnly : Module.DependsOnlyOn (Module.comp Entries.query.utilities.accessorModule S)
    Oracle.get.utilities.accessorModule) :
    equiv[ S(Left).query ~ S(Right).query :
      ={x, glob S, cCount} ==> ={res, glob S, cCount} ] := by
  equiv_proc (§cCount{1} = §cCount{2})
  · equiv_proc; equiv_auto

-- A promise about start alone leaves both obligations for query.
include noCalls in
example : equiv[ S(Left).query ~ S(Left).query :
    ={x, glob S, cCount} ==> ={res, glob S, cCount} ] := by
  equiv_proc (§cCount{1} = §cCount{2})
  · equiv_proc; equiv_auto
  · equiv_proc; equiv_auto
end

end Restricted

/-! ## `equiv_proc (I)` by a rule (`@[proc_inv]`) -/

abbrev orcHoles : HoleSigs := .cons (procsig (ℤ) -> ℤ) .empty

/-- EC's module type of `S` lists the oracles of its procedures (`proc p(x : int) : int {O.get}`):
each procedure of `S(O)` is code with a hole for `O.get`. -/
def SIM.Rep (S : SIM) : Prop :=
  ∃ pp pq : ProcedureWithHoles orcHoles (procsig (ℤ) -> ℤ),
    (∀ O a, procedureDenotation (Two.p (Module.app S O)).procedure a =
      procedureDenotation (pp.instantiate (Orc.get O).procedure) a) ∧
    (∀ O a, procedureDenotation (Two.q (Module.app S O)).procedure a =
      procedureDenotation (pq.instantiate (Orc.get O).procedure) a) ∧
    FVP.fvP_proc pp ⊔ FVP.fvP_proc pq ≤ FVP.fvP S

/-- The abstract call rule for `S(O).p` (none is given for `S(O).q`). -/
@[proc_inv] theorem SIM.call_p {Ω : Type} (L : Lens Ω VariableAssignment) (S : SIM)
    (hS : SIM.Rep S) (F : Footprint VariableAssignment) (hSF : FVP.fvP S ≤ F)
    (hFL : F ≤ (L.footprint)ᶜ) (I : Ω → Ω → Prop) (O₁ O₂ : Orc)
    (horacle : prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (Orc.get O₁).procedure (Orc.get O₂).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂)) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (Two.p (Module.app S O₁)).procedure (Two.p (Module.app S O₂)).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂) := by
  obtain ⟨pp, pq, hp, -, hle⟩ := hS
  intro a₁ a₂
  rw [hp O₁ a₁, hp O₂ a₂]
  exact prhlProc_abstract_callF L (show orcHoles.Instantiation from (Orc.get O₁).procedure)
    (show orcHoles.Instantiation from (Orc.get O₂).procedure) pp F
    ((le_sup_left.trans hle).trans hSF) hFL I
    (fun n => by cases n with
      | zero => exact inferInstanceAs (Countable ℤ)
      | succ n => nomatch n)
    (fun n => by cases n with
      | zero => exact horacle
      | succ n => nomatch n) a₁ a₂

section

declare module S <: SIM {-pCount, -pOther}

-- a procedure without a rule may call all of the functor's oracles: the rule of
-- `equiv_call (_ : I)` through the module type's accessor, at the goal's region; the oracle's
-- judgment in EC's form, the two implications closed.  No hypothesis about `S`.
/--
trace: case oracle
S : SIM
inst✝ : Module.Declared S ({pCount.var} ∪ {pOther.var})
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ pCount.get g₂ = 2 * pCount.get g₁) Inc.get.procedure Inc2.get.procedure
    fun r₁ g₁ r₂ g₂ ↦ r₁ = r₂ ∧ pCount.get g₂ = 2 * pCount.get g₁
-/
#guard_msgs in
example : equiv[ S(Inc).q (x) ~ S(Inc2).q (x) :
    ={x, glob S} ∧ §pCount{2} = 2 * §pCount{1} ==>
    ={res, glob S} ∧ §pCount{2} = 2 * §pCount{1} ] := by
  equiv_proc (§pCount{2} = 2 * §pCount{1})
  trace_state
  -- (the oracle is `Orc.get Inc`, the record's field: `Inc.get` by `mk_simp`)
  simp only [Inc, Inc2, Orc.get.mk_simp]
  exact Inc_Inc2

variable (S_rep : SIM.Rep S)

-- EC's `proc (I)` on a procedure of the functor: the rule's premises about `S` from the context,
-- the oracle's judgment in EC's form, the two implications closed
include S_rep in
/--
trace: case oracle
S : SIM
inst✝ : Module.Declared S ({pCount.var} ∪ {pOther.var})
S_rep : S.Rep
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ pCount.get g₂ = 2 * pCount.get g₁) Inc.get.procedure Inc2.get.procedure
    fun r₁ g₁ r₂ g₂ ↦ r₁ = r₂ ∧ pCount.get g₂ = 2 * pCount.get g₁
-/
#guard_msgs in
example : equiv[ S(Inc).p (x) ~ S(Inc2).p (x) :
    ={x, glob S} ∧ §pCount{2} = 2 * §pCount{1} ==>
    ={res, glob S} ∧ §pCount{2} = 2 * §pCount{1} ] := by
  equiv_proc (§pCount{2} = 2 * §pCount{1})
  trace_state
  -- (the oracle is `Orc.get Inc`, the record's field: `Inc.get` by `mk_simp`)
  simp only [Inc, Inc2, Orc.get.mk_simp]
  exact Inc_Inc2

-- EC's `call (_ : ={glob S} ∧ I)` on the procedure as the last statement: the same rule; the
-- oracle's judgment, then the code before the calls
include S_rep in
/--
trace: case oracle
S : SIM
inst✝ : Module.Declared S ({pCount.var} ∪ {pOther.var})
S_rep : S.Rep
R : ℤ → ℤ → Prop
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ pCount.get g₂ = 2 * pCount.get g₁) Inc.get.procedure Inc2.get.procedure
    fun r₁ g₁ r₂ g₂ ↦ r₁ = r₂ ∧ pCount.get g₂ = 2 * pCount.get g₁

case pre
S : SIM
inst✝ : Module.Declared S ({pCount.var} ∪ {pOther.var})
S_rep : S.Rep
R : ℤ → ℤ → Prop
⊢ prhlStmt (fun σ₁ σ₂ ↦ (§(localVarLens "x" ℤ) = §(localVarLens "x" ℤ) ∧ §(glob S) = §(glob S)) ∧ §pCount = 2 * §pCount)
    (GaudiProg[
        var x : ℤ;
        x <- §x + 1;
  ])
    (GaudiProg[
        var x : ℤ;
        x <- §x + 1;
  ])
    fun σ₁ σ₂ ↦
    (§(localVarLens "x" ℤ) = §(localVarLens "x" ℤ) ∧
        (glob S).get σ₁.globals = (glob S).get σ₂.globals ∧ pCount.get σ₂.globals = 2 * pCount.get σ₁.globals) ∧
      ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
        r₁ = r₂ ∧ (glob S).get g₁ = (glob S).get g₂ ∧ pCount.get g₂ = 2 * pCount.get g₁ →
          R §(localVarLens "r" ℤ) §(localVarLens "r" ℤ)
---
warning: declaration uses `sorry`
---
warning: The following tactic starts with 2 goals and ends with 2 goals, 2 of which are not operated on.
  trace_state
Please focus on the current goal, for instance using `·` (typed as "\.").

Note: This linter can be disabled with `set_option linter.style.multiGoal false`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) : equiv[ ={x, glob S} ∧ §pCount{2} = 2 * §pCount{1} ==> R §r{1} §r{2} ] {
      var x : ℤ, r : ℤ;
      x <- §x + 1;
      r <- call (S(Inc).p).procedure (§x);
    } ~ {
      var x : ℤ, r : ℤ;
      x <- §x + 1;
      r <- call (S(Inc2).p).procedure (§x);
    } := by
  equiv_call (_ : ={glob S} ∧ §pCount{2} = 2 * §pCount{1})
  trace_state
  all_goals sorry

end

/-! ## `equiv_proc (I)` on a procedure that calls no oracle -/

section

declare module S <: SIM {-pCount, -pOther}

-- EC's module type says `proc q(x : int) : int { }`: the promise is in the context
variable (S_q : Module.CallsNoOracle Two.q S)

-- A constant invariant reads no globals. The precondition still supplies the frame.
include S_q in
example : equiv[ S(Inc).q (x) ~ S(Inc2).q (x) :
    ={x, glob S} ==> ={res, glob S} ] := by
  equiv_proc (True)

-- EC's `proc (I)`: no oracle's judgment, the two implications closed
include S_q in
example : equiv[ S(Inc).q (x) ~ S(Inc2).q (x) :
    ={x, glob S} ∧ §pCount{2} = 2 * §pCount{1} ==>
    ={res, glob S} ∧ §pCount{2} = 2 * §pCount{1} ] := by
  equiv_proc (§pCount{2} = 2 * §pCount{1})

-- EC's `call (_ : ={glob S} ∧ I)` on the procedure as the last statement: the code before is left
include S_q in
/--
trace: case pre
S : SIM
inst✝ : Module.Declared S ({pCount.var} ∪ {pOther.var})
S_q : Module.CallsNoOracle Two.q S
R : ℤ → ℤ → Prop
⊢ prhlStmt (fun σ₁ σ₂ ↦ (§(localVarLens "x" ℤ) = §(localVarLens "x" ℤ) ∧ §(glob S) = §(glob S)) ∧ §pCount = 2 * §pCount)
    (GaudiProg[
        var x : ℤ;
        x <- §x + 1;
  ])
    (GaudiProg[
        var x : ℤ;
        x <- §x + 1;
  ])
    fun σ₁ σ₂ ↦
    (§(localVarLens "x" ℤ) = §(localVarLens "x" ℤ) ∧
        (glob S).get σ₁.globals = (glob S).get σ₂.globals ∧ pCount.get σ₂.globals = 2 * pCount.get σ₁.globals) ∧
      ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
        r₁ = r₂ ∧ (glob S).get g₁ = (glob S).get g₂ ∧ pCount.get g₂ = 2 * pCount.get g₁ →
          R §(localVarLens "r" ℤ) §(localVarLens "r" ℤ)
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) : equiv[ ={x, glob S} ∧ §pCount{2} = 2 * §pCount{1} ==> R §r{1} §r{2} ] {
      var x : ℤ, r : ℤ;
      x <- §x + 1;
      r <- call (S(Inc).q).procedure (§x);
    } ~ {
      var x : ℤ, r : ℤ;
      x <- §x + 1;
      r <- call (S(Inc2).q).procedure (§x);
    } := by
  equiv_call (_ : ={glob S} ∧ §pCount{2} = 2 * §pCount{1})
  trace_state
  all_goals sorry

end

end GaudisCrypt.ECProcInvTest
