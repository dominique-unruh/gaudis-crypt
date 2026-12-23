import GaudisCrypt.Logic.WithinFootprint
import GaudisCrypt.Language.ModuleGlobals

/-!
# The globals of a module bound its footprint

`globalsOfModule A` is the finite set of global variables the procedures of `A` declare (and its
variable sets).  Its footprint, `varsFootprint (globalsOfModule A)` (the join of the slots of
those variables), bounds the semantic footprint `FVP.fvP A` (`FVP.fvP_le_globals`): each
procedure's code touches the globals only through `varsetLens ↑p.globals`
(`ProcedureWithHoles.body_within`), and that lens's footprint is the join of the slots
(`varsetLens_footprint_le`).

So disjoint globals give disjoint footprints (`varsFootprint_le_compl_of_disjoint`): this is what
turns a restriction `A{-X}`, stated on the globals, into what the footprint reasoning needs.
-/

namespace GaudisCrypt

/-- The footprint of the slots of the variables in `G`. -/
noncomputable def varsFootprint (G : Finset VariableName) : Footprint VariableAssignment :=
  ⨆ v ∈ G, (varLens v).footprint

theorem varsFootprint_mono {G H : Finset VariableName} (h : G ⊆ H) :
    varsFootprint G ≤ varsFootprint H :=
  iSup₂_le fun v hv => le_iSup₂_of_le (f := fun v (_ : v ∈ H) => (varLens v).footprint) v (h hv)
    le_rfl

theorem varLens_footprint_le_varsFootprint {v : VariableName} {G : Finset VariableName}
    (hv : v ∈ G) : (varLens v).footprint ≤ varsFootprint G :=
  le_iSup₂_of_le (f := fun v (_ : v ∈ G) => (varLens v).footprint) v hv le_rfl

@[simp] theorem varsFootprint_empty : varsFootprint ∅ = ⊥ := by
  simp [varsFootprint]

@[simp] theorem varsFootprint_union (G H : Finset VariableName) :
    varsFootprint (G ∪ H) = varsFootprint G ⊔ varsFootprint H := by
  simp only [varsFootprint]
  exact Finset.iSup_union

@[simp] theorem varsFootprint_insert (v : VariableName) (G : Finset VariableName) :
    varsFootprint (insert v G) = (varLens v).footprint ⊔ varsFootprint G := by
  simp only [varsFootprint]
  exact Finset.iSup_insert v G _

@[simp] theorem varsFootprint_singleton (v : VariableName) :
    varsFootprint {v} = (varLens v).footprint := by
  simp [varsFootprint]

/-- **Disjoint variable sets have disjoint footprints.** -/
theorem varsFootprint_le_compl_of_disjoint {G H : Finset VariableName} (h : Disjoint G H) :
    varsFootprint G ≤ (varsFootprint H)ᶜ := by
  refine iSup₂_le fun v hv => ?_
  rw [Footprint.le_compl_comm]
  refine iSup₂_le fun w hw => ?_
  have hne : w ≠ v := fun e => Finset.disjoint_left.mp h hv (e ▸ hw)
  haveI := varLens_disjoint hne
  exact Lens.footprint_le_compl_of_disjoint _ _

theorem varsFootprint_finitelySupported (G : Finset VariableName) :
    (varsFootprint G).FinitelySupported :=
  ⟨G.toList, iSup₂_le fun v hv =>
    le_iSup₂_of_le (f := fun v (_ : v ∈ G.toList) => (varLens v).footprint) v
      (Finset.mem_toList.mpr hv) le_rfl⟩

/-! ## The footprint of `varsetLens` -/

section VarsetLens

/-- The slot of `v` and the slots of `G`, for `v ∉ G`, do not interfere. -/
theorem varLens_varsetLens_disjoint {v : VariableName} {G : Set VariableName} (hv : v ∉ G) :
    Lens.Disjoint (varLens v) (varsetLens G) := by
  classical
  refine ⟨fun s a f => ?_⟩
  funext w
  by_cases hw : w = v
  · subst hw
    simp [varLens_set, varsetLens_set_apply, hv]
  · by_cases hG : w ∈ G <;> simp [varLens_set, varsetLens_set_apply, hw, hG]

/-- A value for each variable of `insert v G` is one for `v` and one for each of `G`
(`v ∉ G`). -/
noncomputable def varsetInsertEquiv (v : VariableName) (G : Set VariableName) (hv : v ∉ G) :
    ((w : ↑(insert v G)) → w.1.type) ≃ v.type × ((w : ↑G) → w.1.type) where
  toFun f := (f ⟨v, Set.mem_insert v G⟩, fun w => f ⟨w.1, Set.mem_insert_of_mem v w.2⟩)
  invFun p w := if h : w.1 = v then cast (congrArg VariableName.type h.symm) p.1 else
    p.2 ⟨w.1, (Set.mem_insert_iff.mp w.2).resolve_left h⟩
  left_inv f := by
    funext ⟨w, hw⟩
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  right_inv p := by
    obtain ⟨a, g⟩ := p
    refine Prod.ext ?_ ?_
    · simp
    · funext ⟨w, hw⟩
      have h : w ≠ v := fun e => hv (e ▸ hw)
      simp [h]

theorem varsetLens_insert (v : VariableName) (G : Set VariableName) (hv : v ∉ G) :
    varsetLens (insert v G) =
      @Lens.chain _ _ _
        (@Lens.pair _ _ _ (varLens v) (varsetLens G) (varLens_varsetLens_disjoint hv))
        (Lens.bijection (varsetInsertEquiv v G hv)) := by
  classical
  refine Lens.ext _ _ fun f s => ?_
  funext w
  simp only [Lens.chain, Lens.pair, Lens.bijection, varsetInsertEquiv, Equiv.coe_fn_mk,
    varsetLens_set_apply, varLens_set]
  by_cases h : w = v
  · subst h; simp
  · by_cases hG : w ∈ G
    · simp [h, hG, varsetLens_set_apply]
    · simp [h, hG, varsetLens_set_apply]

/-- **The footprint of `varsetLens` is that of its slots.** -/
theorem varsetLens_footprint_le (G : Finset VariableName) :
    (varsetLens ↑G).footprint ≤ varsFootprint G := by
  induction G using Finset.induction_on with
  | empty =>
      haveI : IsEmpty (↑(↑(∅ : Finset VariableName) : Set VariableName)) :=
        ⟨fun ⟨v, hv⟩ => by simp at hv⟩
      rw [Lens.footprint_eq_bot_of_subsingleton]
      exact bot_le
  | insert v G hv ih =>
      have hv' : v ∉ (↑G : Set VariableName) := hv
      have hc : (↑(insert v G) : Set VariableName) = insert v ↑G := Finset.coe_insert v G
      rw [varsFootprint_insert]
      have key : (varsetLens (insert v ↑G)).footprint ≤
          (varLens v).footprint ⊔ varsFootprint G := by
        rw [varsetLens_insert v _ hv', Lens.footprint_chain, Lens.bijection_footprint,
          Lens.liftFootprint_top, Footprint.lens_pair]
        exact sup_le_sup_left ih _
      convert key using 3; rw [hc]

end VarsetLens

/-! ## The globals bound the footprint -/

/-- **A procedure touches only its declared globals.** -/
theorem FVP.fvP_proc_le_globals {h : HoleSigs} {sig : ProcedureSignature}
    (p : ProcedureWithHoles h sig) : FVP.fvP_proc p ≤ varsFootprint p.globals :=
  (FVP.fvP_proc_le_of_within p p.body_within p.return_val_within).trans
    (varsetLens_footprint_le _)

theorem FVP.fvPMexpr_le_globals (e : ModuleExpression) :
    FVP.fvPMexpr e ≤ varsFootprint e.globals := by
  induction e with
  | «proc» p => exact FVP.fvP_proc_le_globals p
  | procHoles _ p => exact FVP.fvP_proc_le_globals p
  | «var» _ => exact bot_le
  | unit => exact bot_le
  | varset _ => exact bot_le
  | app a b iha ihb =>
      simp only [ModuleExpression.globals, varsFootprint_union]
      exact sup_le_sup iha ihb
  | pair a b iha ihb =>
      simp only [ModuleExpression.globals, varsFootprint_union]
      exact sup_le_sup iha ihb
  | fst _ ih => exact ih
  | snd _ ih => exact ih
  | abs _ ih => exact ih

/-- **A module touches only its globals.** -/
theorem FVP.fvP_le_globals {M : Type _} [IsModule M] (A : M) :
    FVP.fvP A ≤ varsFootprint (globalsOfModule A) :=
  FVP.fvPMexpr_le_globals _

/-- A module's footprint is finitely supported. -/
theorem FVP.fvP_finitelySupported {M : Type _} [IsModule M] (A : M) :
    (FVP.fvP A).FinitelySupported :=
  (varsFootprint_finitelySupported _).mono (FVP.fvP_le_globals A)

/-- **Modules with disjoint globals have disjoint footprints.** -/
theorem FVP.fvP_le_compl_of_disjoint_globals {M N : Type _} [IsModule M] [IsModule N] (A : M)
    (B : N) (h : Disjoint (globalsOfModule A) (globalsOfModule B)) :
    FVP.fvP A ≤ (FVP.fvP B)ᶜ :=
  (FVP.fvP_le_globals A).trans <| (varsFootprint_le_compl_of_disjoint h).trans <|
    Footprint.compl_antimono (FVP.fvP_le_globals B)

/-! ## `glob A` as a region

The EC tactics keep regions equal across calls (`F.touched_getter`).  `glob A` (`Module.glob A`,
the values of `A`'s global variables) is the region `varsFootprint (globalsOfModule A)`: the two
agree exactly on the same states (`varsFootprint_globals_touched_getter_eq_iff`), which is how
the tactics turn the region back into `glob A` in the goals they leave. -/

/-- **The footprint of `varsetLens` is that of its slots**, exactly. -/
theorem varsetLens_footprint_eq (G : Finset VariableName) :
    (varsetLens ↑G).footprint = varsFootprint G := by
  induction G using Finset.induction_on with
  | empty =>
      haveI : IsEmpty (↑(↑(∅ : Finset VariableName) : Set VariableName)) :=
        ⟨fun ⟨v, hv⟩ => by simp at hv⟩
      rw [Lens.footprint_eq_bot_of_subsingleton, varsFootprint_empty]
  | insert v G hv ih =>
      have hv' : v ∉ (↑G : Set VariableName) := hv
      have hc : (↑(insert v G) : Set VariableName) = insert v ↑G := Finset.coe_insert v G
      rw [varsFootprint_insert, ← ih]
      have key : (varsetLens (insert v ↑G)).footprint =
          (varLens v).footprint ⊔ (varsetLens ↑G).footprint := by
        rw [varsetLens_insert v _ hv', Lens.footprint_chain, Lens.bijection_footprint,
          Lens.liftFootprint_top, Footprint.lens_pair]
      convert key using 3; rw [hc]

/-- Two states agree on the region of the variables `G` iff they agree on each of them. -/
theorem varsFootprint_touched_getter_eq_iff (G : Finset VariableName)
    {a b : VariableAssignment} :
    (varsFootprint G).touched_getter.get a = (varsFootprint G).touched_getter.get b ↔
      ∀ v ∈ G, a v = b v := by
  rw [← varsetLens_footprint_eq, Lens.footprint_touched_getter_eq_iff, varsetLens_get_eq_iff]
  simp only [Finset.mem_coe]

/-- **`glob A` as a region**: agreeing on the region of `A`'s globals is agreeing on `glob A`. -/
@[simp] theorem varsFootprint_globals_touched_getter_eq_iff {M : Type _} [IsModule M] (A : M)
    {a b : VariableAssignment} :
    (varsFootprint (globalsOfModule A)).touched_getter.get a =
        (varsFootprint (globalsOfModule A)).touched_getter.get b ↔
      (Module.glob A).get a = (Module.glob A).get b := by
  rw [varsFootprint_touched_getter_eq_iff, Module.glob_get_eq_iff]

/-- Agreeing on the region of `G ∪ H` is agreeing on that of `G` and on that of `H` (`={glob A,
glob B}` as one region). -/
@[simp] theorem varsFootprint_union_touched_getter_eq_iff (G H : Finset VariableName)
    {a b : VariableAssignment} :
    (varsFootprint (G ∪ H)).touched_getter.get a = (varsFootprint (G ∪ H)).touched_getter.get b ↔
      (varsFootprint G).touched_getter.get a = (varsFootprint G).touched_getter.get b ∧
        (varsFootprint H).touched_getter.get a = (varsFootprint H).touched_getter.get b := by
  simp only [varsFootprint_touched_getter_eq_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
    fun ⟨h₁, h₂⟩ v hv => hv.elim (h₁ v) (h₂ v)⟩

/-- The region of `glob A` contains everything `A` touches (`FVP.fvP_le_globals`), and so does
that of any superset of its globals. -/
theorem FVP.fvP_le_varsFootprint {M : Type _} [IsModule M] (A : M) {G : Finset VariableName}
    (h : globalsOfModule A ⊆ G) : FVP.fvP A ≤ varsFootprint G :=
  (FVP.fvP_le_globals A).trans (varsFootprint_mono h)

/-- `touched_getter_get_ite` for EC's `glob A` (`Module.glob A`). -/
theorem Module.glob_get_ite {M : Type _} [IsModule M] (A : M) (c : Prop) [Decidable c]
    (a b : VariableAssignment) :
    (Module.glob A).get (if c then a else b) =
      if c then (Module.glob A).get a else (Module.glob A).get b :=
  apply_ite _ _ _ _

/-- A write through a lens outside `A`'s globals leaves EC's `glob A` (`Module.glob A`) as it
is (`touched_set_of_le_compl`). -/
theorem Module.glob_get_set_of_le_compl {M : Type _} [IsModule M] (A : M) {β : Type}
    {X : Lens β VariableAssignment} (h : X.footprint ≤ (varsFootprint (globalsOfModule A))ᶜ)
    (v : β) (g : VariableAssignment) :
    (Module.glob A).get (X.set v g) = (Module.glob A).get g :=
  (varsFootprint_globals_touched_getter_eq_iff A).mp (touched_set_of_le_compl h v g)

end GaudisCrypt
