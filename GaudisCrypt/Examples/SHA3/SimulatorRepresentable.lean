import GaudisCrypt.Examples.SHA3.Indifferentiability
import GaudisCrypt.Logic.Representation
import GaudisCrypt.Logic.ConcreteFootprint
import GaudisCrypt.Logic.DependsOnlyOn

/-!
# What a simulator may call

EC's module type `SIMULATOR (F : DFUNCTIONALITY)` lists the oracle procedures of each procedure:
`proc init() : unit { }`, `proc f(_ : p) : p { F.f }`, `proc fi(_ : p) : p { F.f }`.  A module
type here carries no such lists.

* `f`, `fi` may call all of the oracle (`F.f` is its one procedure), so nothing is to be said:
  each, as a functor of the oracle (`SIMULATOR.fF`, `SIMULATOR.fiF`: the simulator followed by a
  projection), is code with a hole for `F.f`
  (`Module.exists_representation_of_firstOrder`).
* `init` may call nothing.  That is the promise `SIMULATOR.InitCallsNoOracle S`: `init`, as a
  functor of the oracle (`SIMULATOR.initF`), depends on nothing of it
  (`Module.DependsOnlyOn … (Module.toUnit _)`, `Logic/DependsOnlyOn.lean`); equivalently, it is
  the same procedure at every oracle (`SIMULATOR.initCallsNoOracle_iff`).  It is a hypothesis on
  an abstract simulator (EC's `declare module S <: SIMULATOR`), and holds by unfolding for a
  concrete one whose `init` calls nothing.

None of this is EasyCrypt's: it is what the port adds to the theory `Indifferentiability`
(`Indifferentiability.lean`, EC's declarations only) for EC's call restrictions.  First the
definitions: the views of EC's subtyping as functions, and the signatures of the oracles a
distinguisher or a simulator may call.  The call rules are in `IndifferentiabilityCalls.lean`.
-/

namespace GaudisCrypt.SHA3.Indifferentiability

open GaudisCrypt

variable {p f_in f_out : Type}

/-- The distinguisher's view of a functionality (EC's subtyping `FUNCTIONALITY <:
DFUNCTIONALITY`), as a function. -/
noncomputable def FUNCTIONALITY.view (F : FUNCTIONALITY) : DFUNCTIONALITY :=
  DFUNCTIONALITY.mk { f := FUNCTIONALITY.f F }

/-- The distinguisher's view of a primitive (EC's subtyping `PRIMITIVE <: DPRIMITIVE`), as a
function. -/
noncomputable def PRIMITIVE.view (P : PRIMITIVE) : DPRIMITIVE :=
  DPRIMITIVE.mk { f := PRIMITIVE.f P, fi := PRIMITIVE.fi P }

/-- The view's `f` is the primitive's.  Not an EC lemma (EC's subtyping). -/
theorem PRIMITIVE.view_f (P : PRIMITIVE) : DPRIMITIVE.f (PRIMITIVE.view P) = PRIMITIVE.f P := by
  simp [PRIMITIVE.view]

/-- The oracle procedures a `DISTINGUISHER` may call (EC's `OI.allowed`): `F.f`, `P.f`, `P.fi`.
The holes of its representation (`Module.Representable`, exception E2). -/
abbrev distHoles : HoleSigs :=
  .cons (procsig (f_in) -> f_out) (.cons (procsig (p) -> p) (.cons (procsig (p) -> p) .empty))

/-- `F.f`, `P.f`, `P.fi` out of the oracles `(F, P)`. -/
noncomputable def distExt (FP : DFUNCTIONALITY ×ₘ DPRIMITIVE) : (distHoles).Instantiation :=
  ((DFUNCTIONALITY.f (Module.fst FP)).procedure,
   (DPRIMITIVE.f (Module.snd FP)).procedure,
   (DPRIMITIVE.fi (Module.snd FP)).procedure)

/-- The oracle procedure a `SIMULATOR`'s `f` and `fi` may call (EC's `{ F.f }`): `F.f`.  Its
`init` may call none (`{ }`). -/
abbrev simHoles : HoleSigs := .cons (procsig (f_in) -> f_out) .empty

/-- `F.f` out of the oracle `F`. -/
noncomputable def simExt (F : DFUNCTIONALITY) : (simHoles).Instantiation :=
  (DFUNCTIONALITY.f F).procedure

/-- The simulator's `init`, as a functor of the oracle. -/
noncomputable def SIMULATOR.initF (S : SIMULATOR) :
    GaudisCrypt.Module (.arr (DFUNCTIONALITY.typeRep) (.proc (procsig () -> Unit))) :=
  (ModuleExpression.abs (.fst (.app S.expression (.var 0)))).toModule
    (.abs (.fst (.app (Module.typed_weaken S _) (.var 0 (by simp)))))

/-- Applying `SIMULATOR.initF` is taking the `init` of the simulator's result. -/
theorem SIMULATOR.initF_app (S : SIMULATOR) (F : DFUNCTIONALITY) :
    Module.app' (SIMULATOR.initF S) F =
      PRIMITIVE.init (Module.app S F) := by
  apply Module.ext
  show (ModuleExpression.app (ModuleExpression.abs _).reduce F.expression).reduce =
    (ModuleExpression.fst (Module.app S F).expression).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  show (ModuleExpression.fst (ModuleExpression.app
      (S.expression.substituteSimultaneously _) F.expression)).reduce = _
  rw [Module.substituteSimultaneously_expression]
  refine ModuleExpression.reduce_fst_cong _ _ ?_
  exact (ModuleExpression.reduce_idempotent _).symm

/-- The simulator's `f`, as a functor of the oracle. -/
noncomputable def SIMULATOR.fF (S : SIMULATOR) :
    GaudisCrypt.Module (.arr (DFUNCTIONALITY.typeRep) (.proc (procsig (p) -> p))) :=
  (ModuleExpression.abs (.fst (.snd (.app S.expression (.var 0))))).toModule
    (.abs (.fst (.snd (.app (Module.typed_weaken S _) (.var 0 (by simp))))))

/-- The simulator's `fi`, as a functor of the oracle. -/
noncomputable def SIMULATOR.fiF (S : SIMULATOR) :
    GaudisCrypt.Module (.arr (DFUNCTIONALITY.typeRep) (.proc (procsig (p) -> p))) :=
  (ModuleExpression.abs (.snd (.snd (.app S.expression (.var 0))))).toModule
    (.abs (.snd (.snd (.app (Module.typed_weaken S _) (.var 0 (by simp))))))

/-- Applying `SIMULATOR.fF` is taking the `f` of the simulator's result. -/
theorem SIMULATOR.fF_app (S : SIMULATOR) (F : DFUNCTIONALITY) :
    Module.app' (SIMULATOR.fF S) F = PRIMITIVE.f (Module.app S F) := by
  apply Module.ext
  show (ModuleExpression.app (ModuleExpression.abs _).reduce F.expression).reduce =
    (ModuleExpression.fst (ModuleExpression.snd (Module.app S F).expression).reduce).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta,
    ModuleExpression.reduce_fst_inner]
  show (ModuleExpression.fst (ModuleExpression.snd (ModuleExpression.app
      (S.expression.substituteSimultaneously _) F.expression))).reduce = _
  rw [Module.substituteSimultaneously_expression]
  refine ModuleExpression.reduce_fst_cong _ _ (ModuleExpression.reduce_snd_cong _ _ ?_)
  exact (ModuleExpression.reduce_idempotent _).symm

/-- Applying `SIMULATOR.fiF` is taking the `fi` of the simulator's result. -/
theorem SIMULATOR.fiF_app (S : SIMULATOR) (F : DFUNCTIONALITY) :
    Module.app' (SIMULATOR.fiF S) F = PRIMITIVE.fi (Module.app S F) := by
  apply Module.ext
  show (ModuleExpression.app (ModuleExpression.abs _).reduce F.expression).reduce =
    (ModuleExpression.snd (ModuleExpression.snd (Module.app S F).expression).reduce).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta,
    ModuleExpression.reduce_snd_inner]
  show (ModuleExpression.snd (ModuleExpression.snd (ModuleExpression.app
      (S.expression.substituteSimultaneously _) F.expression))).reduce = _
  rw [Module.substituteSimultaneously_expression]
  refine ModuleExpression.reduce_snd_cong _ _ (ModuleExpression.reduce_snd_cong _ _ ?_)
  exact (ModuleExpression.reduce_idempotent _).symm

/-- A procedure `f_in -> f_out` that touches no global (an oracle for `init`'s hole). -/
noncomputable def constProc [Nonempty f_in] [Nonempty f_out] :
    Procedure (procsig (f_in) -> f_out) :=
  proc (_x : f_in) : f_out { return (Classical.ofNonempty : f_out) }

/-- `constProc` touches no global. -/
theorem fvP_constProc [Nonempty f_in] [Nonempty f_out] (R : Footprint VariableAssignment) :
    FVP.fvP_proc (constProc (f_in := f_in) (f_out := f_out)) ≤ R :=
  FVP.fvP_proc_le_of_localsOnly _ (by locals_only) (by locals_only) _

/-- The oracle type of a simulator is first-order. -/
theorem DFUNCTIONALITY.typeRep_firstOrder :
    (DFUNCTIONALITY.typeRep (f_in := f_in) (f_out := f_out)).FirstOrder := by
  simp [DFUNCTIONALITY.typeRep, ModuleTypeRep.FirstOrder]

/-- The parameter and result types of the oracle's procedure are nonempty. -/
theorem DFUNCTIONALITY.holes_nonempty [Nonempty f_in] [Nonempty f_out]
    {sig' : ProcedureSignature}
    (n : HoleIndex ((DFUNCTIONALITY.typeRep (f_in := f_in) (f_out := f_out)).holesApp .empty)
      sig') : (∀ U ∈ sig'.params, Nonempty U) ∧ Nonempty sig'.ret := by
  cases n with
  | zero => exact ⟨fun U hU => by simp at hU; subst hU; infer_instance, inferInstance⟩
  | succ n => nomatch n

/-- The simulator's `init`, as a functor of the oracle, touches no more than the simulator. -/
theorem SIMULATOR.fvP_initF_le (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out)) :
    FVP.fvpInductiveFunctionGS.evalMexpr (SIMULATOR.initF S).expression ≤ FVP.fvP S :=
  (FVP.fvPMexpr_upper_bound _).trans (le_of_eq (sup_bot_eq _))

/-- Likewise `f`. -/
theorem SIMULATOR.fvP_fF_le (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out)) :
    FVP.fvpInductiveFunctionGS.evalMexpr (SIMULATOR.fF S).expression ≤ FVP.fvP S :=
  (FVP.fvPMexpr_upper_bound _).trans (le_of_eq (sup_bot_eq _))

/-- Likewise `fi`. -/
theorem SIMULATOR.fvP_fiF_le (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out)) :
    FVP.fvpInductiveFunctionGS.evalMexpr (SIMULATOR.fiF S).expression ≤ FVP.fvP S :=
  (FVP.fvPMexpr_upper_bound _).trans (le_of_eq (sup_bot_eq _))

/-- **EC's `proc init() : unit { }`**: the simulator's `init` calls no oracle.  As a functor of
the oracle it depends on nothing of it (`Module.DependsOnlyOn`, `Logic/DependsOnlyOn.lean`). -/
def SIMULATOR.InitCallsNoOracle (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out)) : Prop :=
  (SIMULATOR.initF S).DependsOnlyOn (Module.toUnit _)

/-- `init` calls no oracle: it is the same procedure module at every oracle. -/
theorem SIMULATOR.initCallsNoOracle_iff
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out)) :
    SIMULATOR.InitCallsNoOracle S ↔
      ∀ F F' : DFUNCTIONALITY,
        PRIMITIVE.init (Module.app S F) = PRIMITIVE.init (Module.app S F') := by
  rw [SIMULATOR.InitCallsNoOracle, Module.dependsOnlyOn_toUnit_iff]
  constructor
  · intro h F F'
    have e : Module.app' (SIMULATOR.initF S) F = Module.app' (SIMULATOR.initF S) F' := h F F'
    rwa [SIMULATOR.initF_app, SIMULATOR.initF_app] at e
  · intro h F F'
    change Module.app' (SIMULATOR.initF S) F = Module.app' (SIMULATOR.initF S) F'
    rw [SIMULATOR.initF_app, SIMULATOR.initF_app]
    exact h F F'

/-- For a concrete simulator: `init` is the same procedure at every oracle. -/
theorem SIMULATOR.initCallsNoOracle_of_procedure
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out))
    (hinit : ∀ F F', (PRIMITIVE.init (Module.app S F)).procedure =
      (PRIMITIVE.init (Module.app S F')).procedure) :
    SIMULATOR.InitCallsNoOracle S :=
  (SIMULATOR.initCallsNoOracle_iff S).mpr fun F F' =>
    Module.ext (by rw [Module.procedure_spec, Module.procedure_spec, hinit F F'])

/-- **`init` is code without holes**: from the promise, by `Module.DependsOnlyOn.representable`
with the oracle `constProc` (which touches nothing) for the way back. -/
theorem SIMULATOR.exists_init [Nonempty f_in] [Nonempty f_out]
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out))
    (hS : SIMULATOR.InitCallsNoOracle S) :
    ∃ pinit : ProcedureWithHoles .empty (procsig () -> Unit),
      FVP.fvP_proc pinit ≤ FVP.fvP S ∧ ∀ F a,
        procedureDenotation (PRIMITIVE.init (Module.app S F)).procedure a =
          procedureDenotation (pinit.instantiate PUnit.unit) a := by
  obtain ⟨pinit, hrep⟩ := hS.representable_toUnit (Module.proc constProc)
    ((FVP.fvP_module_proc _).le.trans (fvP_constProc _))
  refine ⟨pinit, hrep.fvP_le.trans (SIMULATOR.fvP_initF_le S), fun F a => ?_⟩
  rw [← SIMULATOR.initF_app]
  exact hrep.denote F a

/-- **`f` is code with a hole for `F.f`**: no promise is needed, the oracle has no other
procedure. -/
theorem SIMULATOR.exists_f [Nonempty f_in] [Nonempty f_out]
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out)) :
    ∃ pf : ProcedureWithHoles simHoles (procsig (p) -> p),
      FVP.fvP_proc pf ≤ FVP.fvP S ∧ ∀ F a,
        procedureDenotation (PRIMITIVE.f (Module.app S F)).procedure a =
          procedureDenotation (pf.instantiate (simExt F)) a := by
  obtain ⟨pf, hpf, hdf⟩ := Module.exists_representation_of_firstOrder
    DFUNCTIONALITY.typeRep_firstOrder DFUNCTIONALITY.holes_nonempty (SIMULATOR.fF S)
  refine ⟨pf, hpf.trans (SIMULATOR.fvP_fF_le S), fun F a => ?_⟩
  rw [← SIMULATOR.fF_app]
  exact congrFun (hdf F) a

/-- **`fi` is code with a hole for `F.f`.** -/
theorem SIMULATOR.exists_fi [Nonempty f_in] [Nonempty f_out]
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out)) :
    ∃ pfi : ProcedureWithHoles simHoles (procsig (p) -> p),
      FVP.fvP_proc pfi ≤ FVP.fvP S ∧ ∀ F a,
        procedureDenotation (PRIMITIVE.fi (Module.app S F)).procedure a =
          procedureDenotation (pfi.instantiate (simExt F)) a := by
  obtain ⟨pfi, hpfi, hdfi⟩ := Module.exists_representation_of_firstOrder
    DFUNCTIONALITY.typeRep_firstOrder DFUNCTIONALITY.holes_nonempty (SIMULATOR.fiF S)
  refine ⟨pfi, hpfi.trans (SIMULATOR.fvP_fiF_le S), fun F a => ?_⟩
  rw [← SIMULATOR.fiF_app]
  exact congrFun (hdfi F) a

end GaudisCrypt.SHA3.Indifferentiability
