import GaudisCrypt.Logic.ECModuleAgreement
import GaudisCrypt.Logic.GlobalsFootprint

/-!
# Shared variables in oracle rounds

The adversary and the caller can both write the query and answer slots.
Agreement of two copies of the adversary therefore has to survive a write
even when the updated slot belongs to the adversary's own globals.
-/

namespace GaudisCrypt.Lib.RO

private theorem slotRegion {T : Type} (x : Lens T VariableAssignment)
    {v : VariableName} [h : Lens.IsGlobalVar x v] :
    x.footprint = varsFootprint {v} := by
  obtain ⟨ht, he⟩ := h
  subst T; cases eq_of_heq he
  exact (varsFootprint_singleton v).symm

private theorem agree_cons {T : Type} (x : Lens T VariableAssignment)
    {v : VariableName} [Lens.IsGlobalVar x v] {R : Footprint VariableAssignment}
    {a b : VariableAssignment} (h : ∃ S, R = varsFootprint S) :
    (x.footprint ⊔ R).touched_getter.get a = (x.footprint ⊔ R).touched_getter.get b ↔
      x.get a = x.get b ∧ R.touched_getter.get a = R.touched_getter.get b := by
  obtain ⟨S, rfl⟩ := h
  rw [slotRegion x, ← varsFootprint_union, varsFootprint_union_touched_getter_eq_iff,
    ← slotRegion x, Lens.footprint_touched_getter_eq_iff]

/-- The same write to both memories preserves agreement, including on shared slots. -/
theorem agree_write {M : Type 1} [IsModule M] {A : M} {T : Type}
    {x : Lens T VariableAssignment} {v : VariableName} [h : Lens.IsGlobalVar x v]
    {a b : VariableAssignment} {u w : T}
    (hab : (Module.glob A).get a = (Module.glob A).get b) (hu : u = w) :
    (Module.glob A).get (x.set u a) = (Module.glob A).get (x.set w b) := by
  obtain ⟨ht, he⟩ := h
  subst T; cases eq_of_heq he; subst w
  rw [Module.glob_get_eq_iff] at hab ⊢
  intro i hi
  by_cases hv : i = v
  · subst i; simp [varLens_set]
  · simpa only [varLens_set, Function.update_of_ne hv] using hab i hi

private noncomputable def updateGlob {M : Type 1} [IsModule M] (A : M) {T : Type}
    (x : Lens T VariableAssignment) (u : T) (g : Module.Glob A) : Module.Glob A :=
  (Module.glob A).get (x.set u ((varsetLens ↑(globalsOfModule A)).set g VariableAssignment.init))

private theorem glob_update {M : Type 1} [IsModule M] {A : M} {T : Type}
    (x : Lens T VariableAssignment) {v : VariableName} [Lens.IsGlobalVar x v]
    (a : VariableAssignment) (u : T) :
    (Module.glob A).get (x.set u a) = updateGlob A x u ((Module.glob A).get a) := by
  apply agree_write _ rfl
  exact ((varsetLens ↑(globalsOfModule A)).set_get VariableAssignment.init _).symm

/-- Split the shared part of a call frame and normalize a synchronized write.
The slot may also be in the called module's globals. -/
scoped macro "ro_agreement " x:ident : tactic =>
  `(tactic| (
    simp (disch := (try simp only [slotRegion, ← varsFootprint_union]) <;> exact ⟨_, rfl⟩) only
      [agree_cons, varsFootprint_globals_touched_getter_eq_iff]
    simp only [glob_update $x]))

end GaudisCrypt.Lib.RO
