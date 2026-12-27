import GaudisCrypt.Lib.EC.OracleFreshness
import GaudisCrypt.Lib.EC.Strong_RP_RF
import GaudisCrypt.Examples.SHA3.SecureRO
import GaudisCrypt.Examples.SHA3.Indifferentiability
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.FreshVariable

/-!
# Oracle losslessness for the three interfaces used in SHA-3

When a wrapper calls an adversary, its losslessness proof may need oracles
disjoint from the adversary's entire state. The wrapper's own globals need
not include that state. Prove losslessness first for oracles avoiding the
required finite set `S`, then use the corresponding lemma below to obtain
the usual hypothesis for the wrapper. All procedures in an interface use
the same fresh slot, preserving any state they share.
-/

namespace GaudisCrypt.SHA3.OracleFreshness

open GaudisCrypt GaudisCrypt.OracleFreshness
noncomputable section

open GaudisCrypt.SHA3.SecureRO

section
variable {α β : Type} [DecidableEq α] [Inhabited α] [Inhabited β] [Countable α]
local notation "OT" => (@Oracle α β _ _ _)

/-- Losslessness of a client with a single `get` oracle transfers from an arbitrary
finite exclusion set to the client's own globals. -/
theorem oracle_lossless {sig : ProcedureSignature} (D : OT →ₘ Module.Proc sig)
    (S : Finset VariableName)
    (hll : ∀ (F : OT) [Module.Declared F S], (Oracle.get F).procedure.IsLossless →
      (Module.app D F).procedure.IsLossless) :
    ∀ (F : OT) [Module.Declared F (globalsOfModule D)], (Oracle.get F).procedure.IsLossless →
      (Module.app D F).procedure.IsLossless := by
  intro F hF hf
  let G := globalsOfModule F
  haveI : Nonempty (Pack G) := ⟨(packed G).get VariableAssignment.init⟩
  obtain ⟨n, hn⟩ := VariableName.exists_fresh (Pack G) (globalsOfModule D ∪ G ∪ S)
  let v := VariableName.named (Pack G) n
  let X : Lens v.type VariableAssignment := packed G
  let F' : OT := Oracle.mk { get := Module.proc (copy (Oracle.get F).procedure v X) }
  obtain ⟨hfr, hs⟩ := Finset.disjoint_union_left.mp hn
  have hD : Module.Representable D Oracle.ext := by
    refine Module.representable_of_firstOrder (by module_first_order) ?_ _ (by intro O; rfl) _
    apply HoleIndex.forall_cons
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨inferInstance, inferInstance⟩
    · apply HoleIndex.forall_empty
  refine lossless_transfer Oracle.ext hD ?_ G v X (footprint G) _ (FVP.fvP_le_globals D)
    F F' hF.restr.symm hfr ?_ ?_
  · apply HoleIndex.forall_cons
    · change Countable α; infer_instance
    · apply HoleIndex.forall_empty
  · apply HoleIndex.forall_cons
    · change _ ∧ _ ∧ _
      simp only [HoleSigs.Instantiation.lookup, Oracle.ext, F', Oracle.get.mk_simp,
        Module.procedure_proc']
      exact copy_spec (Oracle.get F) v X G (footprint G) (by unfold G; fp_disjoint)
    · apply HoleIndex.forall_empty
  · haveI : Module.Declared F' S := by
      constructor
      simp only [F', module_globals, globalsOfModule_proc, globalsOfModule_varset,
        Finset.union_empty]
      exact hs.symm
    apply hll
    simp only [F', Oracle.get.mk_simp, Module.procedure_proc']
    exact copy_ll _ _ _ hf
end

open GaudisCrypt.SHA3.Indifferentiability

section
variable {p a b : Type} [Nonempty p] [Nonempty a] [Nonempty b] [Countable p] [Countable a]
local notation "FT" => (@DFUNCTIONALITY a b)
local notation "PT" => (@DPRIMITIVE p)
local notation "HT" => HoleSigs.cons (procsig (a) → b)
  (HoleSigs.cons (procsig (p) → p) (HoleSigs.cons (procsig (p) → p) HoleSigs.empty))

/-- The two-oracle case. The three procedures can share state arbitrarily.
We only require their combined state to be disjoint from the distinguisher. -/
theorem distinguisher_lossless (D : @DISTINGUISHER p a b) (S : Finset VariableName)
    (hll : ∀ (F : FT) [Module.Declared F S] (P : PT) [Module.Declared P S],
      islossless P.f → islossless P.fi → islossless F.f → islossless D(F, P).distinguish) :
    ∀ (F : FT) [Module.Declared F (globalsOfModule D)]
      (P : PT) [Module.Declared P (globalsOfModule D)],
      islossless P.f → islossless P.fi → islossless F.f → islossless D(F, P).distinguish := by
  intro F hF P hP hf hi hg
  let G := globalsOfModule F ∪ globalsOfModule P
  haveI : Nonempty (Pack G) := ⟨(packed G).get VariableAssignment.init⟩
  obtain ⟨n, hn⟩ := VariableName.exists_fresh (Pack G) (globalsOfModule D ∪ G ∪ S)
  let v := VariableName.named (Pack G) n
  let X : Lens v.type VariableAssignment := packed G
  let F' : FT := DFUNCTIONALITY.mk { f := Module.proc (copy F.f.procedure v X) }
  let P' : PT := DPRIMITIVE.mk {
    f := Module.proc (copy P.f.procedure v X)
    fi := Module.proc (copy P.fi.procedure v X) }
  obtain ⟨hfr, hs⟩ := Finset.disjoint_union_left.mp hn
  let ext : (FT ×ₘ PT) → (HT).Instantiation := fun O =>
    ((Module.fst O).f.procedure, (Module.snd O).f.procedure, (Module.snd O).fi.procedure)
  let A := Module.comp DistResult.distinguish.utilities.accessorModule D
  have hD : Module.Representable A ext := Module.representable_comp_firstOrder _ _ ext
  have hK : FVP.fvP A ≤ varsFootprint (globalsOfModule D) :=
    FVP.fvP_comp_le_of_pure (by unfold DistResult.distinguish.utilities; dsimp only; fp_module)
      (FVP.fvP_le_globals D)
  have he (O : FT ×ₘ PT) : Module.app A O = (Module.app D O).distinguish := by
    unfold A; rw [Module.app_comp, DistResult.distinguish.utilities.apply_simp]
  rw [← he]
  refine lossless_transfer ext hD ?_ G v X (footprint G) _ hK _ (Module.pair F' P')
    (Finset.disjoint_union_right.mpr ⟨hF.restr.symm, hP.restr.symm⟩) hfr ?_ ?_
  · repeat' first | apply HoleIndex.forall_cons | apply HoleIndex.forall_empty
    all_goals simp only [ProcedureSignature.ParamType, typeListToTuple]; infer_instance
  · repeat' first | apply HoleIndex.forall_cons | apply HoleIndex.forall_empty
    all_goals simp only [HoleSigs.Instantiation.lookup, ext, F', P', Module.fst_pair,
      Module.snd_pair, DFUNCTIONALITY.f.mk_simp, DPRIMITIVE.f.mk_simp, DPRIMITIVE.fi.mk_simp,
      Module.procedure_proc']
    · exact copy_spec F.f v X G (footprint G) (by unfold G; fp_disjoint)
    · exact copy_spec P.f v X G (footprint G) (by unfold G; fp_disjoint)
    · exact copy_spec P.fi v X G (footprint G) (by unfold G; fp_disjoint)
  · haveI : Module.Declared F' S := by
      constructor
      simp only [F', module_globals, Finset.union_empty]
      exact hs.symm
    haveI : Module.Declared P' S := by
      constructor
      simp only [P', module_globals, Finset.union_empty]
      exact Finset.disjoint_union_left.mpr ⟨hs.symm, hs.symm⟩
    rw [he]
    apply hll
    all_goals simp only [P', F', DPRIMITIVE.f.mk_simp, DPRIMITIVE.fi.mk_simp,
      DFUNCTIONALITY.f.mk_simp, Module.procedure_proc']
    · exact copy_ll _ _ _ hf
    · exact copy_ll _ _ _ hi
    · exact copy_ll _ _ _ hg
end

open GaudisCrypt.EC GaudisCrypt.EC.PRP.StrongPRP

section
variable {p : Type} [DecidableEq p] [Inhabited p] [Countable p]
local notation "OT2" => (@PRP.StrongPRP.SPRP_Oracles p _ _)

/-- Transfer losslessness for a switching distinguisher with forward and inverse calls. -/
theorem switching_lossless (D : OT2 →ₘ procmod () → Bool) (S : Finset VariableName)
    (hll : ∀ (O : OT2) [Module.Declared O S],
      islossless O.f → islossless O.fi → islossless (Module.app D O)) :
    ∀ (O : OT2) [Module.Declared O (globalsOfModule D)],
      islossless O.f → islossless O.fi → islossless (Module.app D O) := by
  intro O hO hf hi
  let G := globalsOfModule O
  haveI : Nonempty (Pack G) := ⟨(packed G).get VariableAssignment.init⟩
  obtain ⟨n, hn⟩ := VariableName.exists_fresh (Pack G) (globalsOfModule D ∪ G ∪ S)
  let v := VariableName.named (Pack G) n
  let X : Lens v.type VariableAssignment := packed G
  let O' : OT2 := SPRP_Oracles.mk {
    f := Module.proc (copy O.f.procedure v X)
    fi := Module.proc (copy O.fi.procedure v X) }
  obtain ⟨hfr, hs⟩ := Finset.disjoint_union_left.mp hn
  refine lossless_transfer Strong_RP_RF.SPRP_Oracles.ext
    (Strong_RP_RF.Distinguisher.representable D) ?_
    G v X (footprint G) _ (FVP.fvP_le_globals D) O O' hO.restr.symm hfr ?_ ?_
  · repeat' first | apply HoleIndex.forall_cons | apply HoleIndex.forall_empty
    all_goals simp only [ProcedureSignature.ParamType, typeListToTuple]; infer_instance
  · repeat' first | apply HoleIndex.forall_cons | apply HoleIndex.forall_empty
    all_goals simp only [HoleSigs.Instantiation.lookup, Strong_RP_RF.SPRP_Oracles.ext, O',
      SPRP_Oracles.f.mk_simp, SPRP_Oracles.fi.mk_simp, Module.procedure_proc']
    · exact copy_spec O.f v X G (footprint G) (by unfold G; fp_disjoint)
    · exact copy_spec O.fi v X G (footprint G) (by unfold G; fp_disjoint)
  · haveI : Module.Declared O' S := by
      constructor
      simp only [O', module_globals, Finset.union_empty]
      exact Finset.disjoint_union_left.mpr ⟨hs.symm, hs.symm⟩
    apply hll
    all_goals simp only [O', SPRP_Oracles.f.mk_simp, SPRP_Oracles.fi.mk_simp,
      Module.procedure_proc']
    · exact copy_ll _ _ _ hf
    · exact copy_ll _ _ _ hi
end
end
end GaudisCrypt.SHA3.OracleFreshness
