import GaudisCrypt.Logic.DependsOnlyOn

/-!
# A procedure that calls no oracle (EC's `proc f(…) : t { }`)

EasyCrypt's module type of a functor lists, per procedure, the oracle procedures it may call.
The empty list, `proc init() : unit { }`, is here the promise

    Module.CallsNoOracle T.init S      -- `S(O).init` is the same procedure at every oracle `O`

for a functor `S : O →ₘ T` and the accessor `T.init` of its result's module type.  It is a
hypothesis on a declared functor (`variable (S_init : Module.CallsNoOracle T.init S)`), and holds
by unfolding for a concrete one (`Module.callsNoOracle_of_procedure`).

`prhlProc_abstract_call_noOracle` is the abstract call rule from it: no premise about an oracle.
The procedure is closed code (`S(O₀).init` at any oracle `O₀`), so nothing is extracted from the
functor; the oracle `O₀` is `ModuleTypeRep.trivial`, a module that touches nothing, which every
module type whose procedures have nonempty result types has (`ModuleTypeRep.ResultsNonempty`,
discharged by `results_nonempty`).

The promise is `Module.DependsOnlyOn` with "keep nothing" (`Logic/DependsOnlyOn.lean`,
`Module.dependsOnlyOn_toUnit_iff`), stated for a module type's accessor.
-/

namespace GaudisCrypt

/-! ## A module that touches nothing, at any module type -/

/-- Every procedure of the module type has a nonempty result type. -/
def ModuleTypeRep.ResultsNonempty : ModuleTypeRep → Prop
  | .proc s => Nonempty s.ret
  | .unit => True
  | .varset => True
  | .prod a b => a.ResultsNonempty ∧ b.ResultsNonempty
  | .arr _ b => b.ResultsNonempty

theorem ModuleTypeRep.ResultsNonempty.proc' {s : ProcedureSignature} (h : Nonempty s.ret) :
    (ModuleTypeRep.proc s).ResultsNonempty := h

theorem ModuleTypeRep.ResultsNonempty.unit' : ModuleTypeRep.unit.ResultsNonempty := trivial

theorem ModuleTypeRep.ResultsNonempty.varset' : ModuleTypeRep.varset.ResultsNonempty := trivial

theorem ModuleTypeRep.ResultsNonempty.prod' {a b : ModuleTypeRep} (ha : a.ResultsNonempty)
    (hb : b.ResultsNonempty) : (ModuleTypeRep.prod a b).ResultsNonempty := ⟨ha, hb⟩

theorem ModuleTypeRep.ResultsNonempty.arr' {a b : ModuleTypeRep} (hb : b.ResultsNonempty) :
    (ModuleTypeRep.arr a b).ResultsNonempty := hb

/-- Discharge `(Module.moduleTypeRep T).ResultsNonempty` for a literal module type: the
constructor lemmas, unification unfolding the type down to its representation; a procedure's
result type by instance search.  Fails if a goal is left. -/
macro "results_nonempty" : tactic =>
  `(tactic| focus ((repeat' (first
      | exact ModuleTypeRep.ResultsNonempty.unit'
      | exact ModuleTypeRep.ResultsNonempty.varset'
      | exact ModuleTypeRep.ResultsNonempty.proc' inferInstance
      | refine ModuleTypeRep.ResultsNonempty.prod' ?_ ?_
      | refine ModuleTypeRep.ResultsNonempty.arr' ?_)); done))

open Wrapper in
/-- The procedure that does nothing and returns some value. -/
noncomputable def Procedure.trivial (s : ProcedureSignature) (h : Nonempty s.ret) : Procedure s :=
  ({ parameterNames := wNames s.params 0
     parameterNames_length := wNames_length _ _
     parameterNames_nodup := wNames_nodup _ _
     body := .skip
     return_val := { globals := ∅, locals := ∅, getter := ⟨fun _ => Classical.choice h⟩,
                     footprint := fun _ _ _ => rfl } } : ProcedureWithHoles .empty s)

theorem Procedure.fvP_trivial_le (s : ProcedureSignature) (h : Nonempty s.ret)
    (R : Footprint VariableAssignment) : FVP.fvP_proc (Procedure.trivial s h) ≤ R :=
  FVP.fvP_proc_le_of_localsOnly (Procedure.trivial s h)
    (show StmtWithHoles.LocalsOnly (.skip) from True.intro) (fun _ _ => rfl) R

/-- A closed expression of type `T` built from trivial procedures. -/
noncomputable def ModuleTypeRep.trivialExpr :
    (T : ModuleTypeRep) → T.ResultsNonempty → ModuleExpression
  | .proc s, h => .proc (Procedure.trivial s h)
  | .unit, _ => .unit
  | .varset, _ => .varset ∅
  | .prod a b, h => .pair (a.trivialExpr h.1) (b.trivialExpr h.2)
  | .arr _ b, h => .abs (b.trivialExpr h)

theorem ModuleTypeRep.trivialExpr_hasType : ∀ (T : ModuleTypeRep) (h : T.ResultsNonempty)
    (Δ : ModuleContext), (T.trivialExpr h).HasType Δ T
  | .proc _, _, _ => .proc _
  | .unit, _, _ => .unit
  | .varset, _, _ => .varset ∅
  | .prod a b, h, Δ =>
    .pair (ModuleTypeRep.trivialExpr_hasType a h.1 Δ) (ModuleTypeRep.trivialExpr_hasType b h.2 Δ)
  | .arr a b, h, Δ => .abs (ModuleTypeRep.trivialExpr_hasType b h (a :: Δ))

theorem ModuleTypeRep.evalMexpr_trivialExpr_le : ∀ (T : ModuleTypeRep) (h : T.ResultsNonempty),
    FVP.fvpInductiveFunctionGS.evalMexpr (T.trivialExpr h) ≤ ⊥
  | .proc s, h => Procedure.fvP_trivial_le s h ⊥
  | .unit, _ => le_rfl
  | .varset, _ => le_rfl
  | .prod a b, h => sup_le (ModuleTypeRep.evalMexpr_trivialExpr_le a h.1)
      (ModuleTypeRep.evalMexpr_trivialExpr_le b h.2)
  | .arr _ b, h => ModuleTypeRep.evalMexpr_trivialExpr_le b h

/-- **A module of type `T` that touches nothing.** -/
noncomputable def ModuleTypeRep.trivial (T : ModuleTypeRep) (h : T.ResultsNonempty) : Module T :=
  (T.trivialExpr h).toModule (T.trivialExpr_hasType h [])

theorem ModuleTypeRep.fvP_trivial_le (T : ModuleTypeRep) (h : T.ResultsNonempty)
    (R : Footprint VariableAssignment) : FVP.fvP (T.trivial h) ≤ R :=
  ((evalMexpr_toModule_le (T := T) _ (T.trivialExpr_hasType h [])).trans
    (T.evalMexpr_trivialExpr_le h)).trans bot_le

/-- **An oracle that touches nothing**, at any module type whose procedures return something. -/
theorem Module.exists_trivial (T : Type 1) [iT : IsModule T]
    (hT : (Module.moduleTypeRep T).ResultsNonempty) : ∃ O₀ : T, FVP.fvP O₀ ≤ ⊥ := by
  cases iT with
  | mk rep h =>
    cases h
    exact ⟨ModuleTypeRep.trivial rep hT, ModuleTypeRep.fvP_trivial_le rep hT ⊥⟩

/-! ## The promise, and its call rule -/

section

variable {T B : Type 1} [IsModule T] [IsModule B] {sig : ProcedureSignature}

/-- **EC's `proc f(…) : t { }`**: the procedure `acc` of the functor `D`'s result calls no oracle.
It is the same procedure module at every oracle. -/
def Module.CallsNoOracle (acc : B → Module.Proc sig) (D : Module.Arr T B) : Prop :=
  ∀ O O' : T, acc (Module.app D O) = acc (Module.app D O')

/-- For a concrete functor: the procedure is the same at every oracle. -/
theorem Module.callsNoOracle_of_procedure {acc : B → Module.Proc sig} {D : Module.Arr T B}
    (h : ∀ O O', (acc (Module.app D O)).procedure = (acc (Module.app D O')).procedure) :
    Module.CallsNoOracle acc D := fun O O' =>
  Module.ext (by rw [Module.procedure_spec, Module.procedure_spec, h O O'])

/-- A module is the module of its procedure. -/
theorem Module.proc_procedure (m : Module.Proc sig) : Module.proc m.procedure = m :=
  Module.ext (by
    change (ModuleExpression.proc m.procedure).reduce = m.expression
    rw [ModuleExpression.reduce_proc, ← Module.procedure_spec m])

/-- `acc` is an accessor of a module type: a projection, as a module that touches nothing. -/
def Module.IsAccessor (acc : B → Module.Proc sig) : Prop :=
  ∃ f : Module.Arr B (Module.Proc sig), FVP.fvP f ≤ ⊥ ∧ ∀ m, Module.app f m = acc m

variable {Ω : Type} (L : Lens Ω VariableAssignment)

/-- **The abstract call rule for a procedure that calls no oracle** (EC's `call (_ : I)` on
`S(F).init`): it keeps the invariant, at any region `F ⊇ glob D` outside the view `L`.  No premise
about the oracles. -/
theorem prhlProc_abstract_call_noOracle {acc : B → Module.Proc sig} (D : Module.Arr T B)
    (hD : Module.CallsNoOracle acc D) (hacc : Module.IsAccessor acc)
    (hT : (Module.moduleTypeRep T).ResultsNonempty)
    (F : Footprint VariableAssignment) (hDF : FVP.fvP D ≤ F) (hFL : F ≤ (L.footprint)ᶜ)
    (I : Ω → Ω → Prop) (O₁ O₂ : T) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (acc (Module.app D O₁)).procedure (acc (Module.app D O₂)).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂) := by
  obtain ⟨f, hf, hfacc⟩ := hacc
  -- an oracle that touches nothing
  obtain ⟨O₀, hO₀⟩ := Module.exists_trivial T hT
  rw [hD O₁ O₀, hD O₂ O₀]
  have hfp : FVP.fvP_proc (acc (Module.app D O₀)).procedure ≤ F := by
    rw [← FVP.fvP_module_proc, Module.proc_procedure, ← hfacc]
    exact (FVP.fvP_app _ _).trans (sup_le (hf.trans bot_le)
      ((FVP.fvP_app _ _).trans (sup_le hDF (hO₀.trans bot_le))))
  have h := prhlProc_abstract_callF (holes := .empty) L PUnit.unit PUnit.unit
    (acc (Module.app D O₀)).procedure F hfp hFL I (fun n => nomatch n) (fun n => nomatch n)
  simpa only [ProcedureWithHoles.instantiate_empty] using h

end

end GaudisCrypt
