import GaudisCrypt.Logic.Representation

/-!
# The footprint of code confined to a lens

A procedure whose reads and writes touch the globals only through a lens `X`
(`StmtWithHoles.Within X`) touches only `X` (`FVP.fvP_proc_le_of_within`): such reads and writes
are zooms along the pair of the locals and `X` (`ProgramState.withinL X`).

This sits below `FootprintSolver`, so that the globals a procedure declares
(`ProcedureWithHoles.globals`, with `body_within`) bound its footprint there.
-/

namespace GaudisCrypt

local notation "rg" => Lens.reduceFootprint ProgramState.globalL

/-- **A zoomed program touches only its lens**, for a lens content in any universe (unlike
`Lib.RO.Instantiate.lift_inFootprint_self`, whose content and state share one). -/
theorem ProgramDenotation.footprint_zoom_le {c : Type*} {s : Type*} {a : Type} (L : Lens c s)
    (q : ProgramDenotation c a) : (ProgramDenotation.zoom L q).footprint ≤ L.footprint := by
  classical
  rw [ProgramDenotation.footprint, Footprint.from_le_iff]
  rintro _ ⟨y, rfl⟩
  convert Mlocalized_in_footprint L
    (fun mc => q mc >>= fun xc : a × c => if xc.1 = y then pure xc.2 else ⊥) using 1
  funext st
  simp only [ProgramDenotation.zoom, SubProbability.hbind_bind, SubProbability.bind_hbind,
    SubProbability.pure_bind]
  congr 1; funext xc
  by_cases h : xc.1 = y
  · simp [h, SubProbability.pure_hbind]
  · simp [h, SubProbability.bot_hbind]

section Within

universe u

variable {Ω : Type u} (X : Lens Ω VariableAssignment)

instance ProgramState.disjoint_localL_chain :
    Lens.Disjoint ProgramState.localL (ProgramState.globalL.chain X) := ⟨fun _ _ _ => rfl⟩

/-- The locals and `X`'s part of the globals, as one lens. -/
abbrev ProgramState.withinL : Lens (VariableAssignment × Ω) ProgramState :=
  Lens.pair ProgramState.localL (ProgramState.globalL.chain X)

theorem reduce_globalL_withinL_le :
    Lens.reduceFootprint ProgramState.globalL (ProgramState.withinL X).footprint ≤ X.footprint := by
  rw [Footprint.lens_pair, Lens.reduceFootprint_sup]
  exact sup_le (reduce_globalL_le_of_le_compl
      (Lens.footprint_le_compl_of_disjoint ProgramState.localL ProgramState.globalL) _)
    (by rw [Lens.footprint_chain]; exact (FVP.Lens.reduceFootprint_extend _ _).le)

theorem footprint_zoom_withinL_le {α : Type} (q : ProgramDenotation (VariableAssignment × Ω) α) :
    (ProgramDenotation.zoom (ProgramState.withinL X) q).footprint ≤
      (ProgramState.withinL X).footprint :=
  ProgramDenotation.footprint_zoom_le _ q

variable {X}

theorem Getter.Within.reduce_le {α : Type} {e : Getter α ProgramState} (he : e.Within X) :
    Lens.reduceFootprint ProgramState.globalL (ProgramDenotation.get e).footprint ≤
      X.footprint := by
  have hz : e = (ProgramState.withinL X).chainGetter
      ⟨fun p => e.get ⟨X.set p.2 VariableAssignment.init, p.1⟩⟩ := by
    cases e with
    | mk f =>
      congr 1; funext σ
      exact (he (X.set (X.get σ.globals) VariableAssignment.init) σ (X.set_get _ _)).symm
  rw [hz, ← ProgramDenotation.zoom_get]
  exact (Lens.reduceFootprint_mono _ (footprint_zoom_withinL_le X _)).trans
    (reduce_globalL_withinL_le X)

theorem Setter.Within.reduce_le {α : Type} {x : Setter α ProgramState} (hx : x.Within X) :
    Lens.reduceFootprint ProgramState.globalL
      (ProgramDenotation.footprint' (ProgramDenotation.set x)) ≤ X.footprint := by
  refine (Lens.reduceFootprint_mono _ (iSup_le fun v => ?_)).trans (reduce_globalL_withinL_le X)
  have hz : ProgramDenotation.set x v = ProgramDenotation.zoom (ProgramState.withinL X)
      (fun p => pure ((), ((x.set v ⟨X.set p.2 VariableAssignment.init, p.1⟩).locals,
        X.get (x.set v ⟨X.set p.2 VariableAssignment.init, p.1⟩).globals))) := by
    funext σ
    rw [ProgramDenotation.set_apply']
    simp only [ProgramDenotation.zoom, SubProbability.pure_hbind]
    have h1 := hx v (X.set (X.get σ.globals) VariableAssignment.init) σ (X.set_get _ _)
    have h2 := hx v σ.globals σ rfl
    congr 2
    change x.set v σ = ⟨X.set (X.get (x.set v ⟨X.set (X.get σ.globals) VariableAssignment.init,
      σ.locals⟩).globals) σ.globals, (x.set v ⟨X.set (X.get σ.globals) VariableAssignment.init,
      σ.locals⟩).locals⟩
    rw [h1]
    dsimp only
    rw [X.set_get]
    exact h2
  rw [hz]
  exact footprint_zoom_withinL_le X _

/-- A write of the locals alone is within any `X`. -/
theorem Setter.within_of_locals {α : Type} {x : Setter α ProgramState}
    (hl : ∀ v g σ, x.set v ⟨g, σ.locals⟩ = ⟨g, (x.set v σ).locals⟩)
    (hg : ∀ v σ, (x.set v σ).globals = σ.globals) : x.Within X := by
  intro v g σ h
  rw [hl, hg, ← h, X.get_set]

/-- A write of `X` itself is within `X`. -/
theorem Setter.within_self {Ω : Type} {X : Lens Ω VariableAssignment} {x : Setter Ω ProgramState}
    (hx : ∀ v σ, x.set v σ = ⟨X.set v σ.globals, σ.locals⟩) : x.Within X := by
  intro v g σ _
  rw [hx, hx, X.set_get]

/-- Writing through a disjoint lens keeps a lens's `get` (`Lens.get_of_disjoint_set`, with the
disjointness the other way round). -/
theorem Lens.get_of_disjoint_set' {a b m : Type*} (L : Lens a m) (M : Lens b m)
    [hd : Lens.Disjoint L M] (v : b) (s : m) : L.get (M.set v s) = L.get s :=
  @Lens.get_of_disjoint_set _ _ _ L M hd.symm v s

/-- Writing back a disjoint lens's own content after a write is no write. -/
theorem Lens.set_get_of_disjoint_set {a b m : Type*} (L : Lens a m) (M : Lens b m)
    [Lens.Disjoint M L] (v : b) (s : m) : L.set (L.get s) (M.set v s) = M.set v s := by
  rw [← Lens.get_of_disjoint_set L M v s, L.get_set]

theorem Lens.set_get_of_disjoint_set' {a b m : Type*} (L : Lens a m) (M : Lens b m)
    [hd : Lens.Disjoint L M] (v : b) (s : m) : L.set (L.get s) (M.set v s) = M.set v s :=
  @Lens.set_get_of_disjoint_set _ _ _ L M hd.symm v s

/-- A write of a global `Y` that changes the globals only in `X`, as a function of `X` (`Y` a
component of a pair `X`, …), is within `X`. -/
theorem Setter.within_of_global {β : Type} {Y : Lens β VariableAssignment}
    {x : Setter β ProgramState} (hx : ∀ v σ, x.set v σ = ⟨Y.set v σ.globals, σ.locals⟩)
    (hY : ∀ v g, X.set (X.get (Y.set v g)) g = Y.set v g)
    (hYX : ∀ v g g', X.get g = X.get g' → X.get (Y.set v g) = X.get (Y.set v g')) :
    x.Within X := by
  intro v g σ h
  rw [hx, hx]
  dsimp only
  rw [← hYX v g σ.globals h, hY]

/-- **A statement within `X` has its globals' share in `X`.** -/
theorem StmtWithHoles.Within.reduce_le {h : HoleSigs} :
    ∀ s : StmtWithHoles h, s.Within X → rg (FVP.fvpInductiveFunctionGS.stmt s) ≤ X.footprint
  | .skip, _ => by
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_nothing]
      exact reduce_globalL_le_of_le_compl bot_le _
  | .sample x e, hs => by
      obtain ⟨hx, he⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter, fvpGS_setter,
        Lens.reduceFootprint_sup]
      exact sup_le hx.reduce_le he.reduce_le
  | .call' x ns hl hn b r p, hs => by
      obtain ⟨hx, hb, hr, hp⟩ := (show _ ∧ _ ∧ _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, InductiveFunctionGettersSetters.transfer,
        fvpGS_join, fvpGS_getter, fvpGS_setter, fvpGS_reduce, Lens.reduceFootprint_sup]
      refine sup_le hx.reduce_le (sup_le ?_ (sup_le ?_ hp.reduce_le))
      · exact (FVP.Lens.reduceFootprint_extend_le _ _).trans
          (StmtWithHoles.Within.reduce_le b hb)
      · exact (FVP.Lens.reduceFootprint_extend_le _ _).trans hr.reduce_le
  | .hole n x p, hs => by
      obtain ⟨hx, hp⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter, fvpGS_setter,
        Lens.reduceFootprint_sup]
      exact sup_le hx.reduce_le hp.reduce_le
  | .seq s t, hs => by
      obtain ⟨h1, h2⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, Lens.reduceFootprint_sup]
      exact sup_le (StmtWithHoles.Within.reduce_le s h1) (StmtWithHoles.Within.reduce_le t h2)
  | .ifThenElse c t e, hs => by
      obtain ⟨hc, h1, h2⟩ := (show _ ∧ _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter,
        Lens.reduceFootprint_sup]
      exact sup_le hc.reduce_le
        (sup_le (StmtWithHoles.Within.reduce_le t h1) (StmtWithHoles.Within.reduce_le e h2))
  | .while c t, hs => by
      obtain ⟨hc, h1⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter,
        Lens.reduceFootprint_sup]
      exact sup_le hc.reduce_le (StmtWithHoles.Within.reduce_le t h1)
termination_by s => s.depth
decreasing_by all_goals simp [StmtWithHoles.depth]; try omega

/-- **A procedure within `X` touches only `X`.** -/
theorem FVP.fvP_proc_le_of_within {h : HoleSigs} {sig : ProcedureSignature}
    (p : ProcedureWithHoles h sig) (hb : p.body.Within X) (hr : p.return_val.Within X) :
    FVP.fvP_proc p ≤ X.footprint := by
  simp only [FVP.fvP_proc, InductiveFunctionGettersSetters.proc, fvpGS_reduce, fvpGS_getter]
  exact sup_le (StmtWithHoles.Within.reduce_le _ hb) hr.reduce_le

/-- A procedure within `X` runs confined to `X`. -/
theorem procedureDenotation_inFootprint_of_within {sig : ProcedureSignature} (p : Procedure sig)
    (hb : p.body.Within X) (hr : p.return_val.Within X) (a : sig.ParamType) :
    (procedureDenotation p a).inFootprint X.footprint :=
  ProgramDenotation.inFootprint_mono
    (Lib.RO.Instantiate.procedureDenotation_inFootprint_fvP_proc p a)
    (FVP.fvP_proc_le_of_within p hb hr)

end Within

end GaudisCrypt
