import GaudisCrypt.Lib.RO.Coupling

/-!
# Global agreement for the abstract call rule

The coupling preserves agreement on globals by lifting changes outside
the procedure's globals to changes outside its procedure footprint.
-/

namespace GaudisCrypt.Lib.RO.Instantiate

open GaudisCrypt

/-- A `satisfies` of the first marginal holds on the coupling's support. -/
lemma coupling_satisfies_fst {γ δ : Type u} {μ : SubProbability (γ × δ)}
    {B : γ → Prop}
    (h : (μ >>= fun x => (pure x.1 : SubProbability γ)).satisfies B) :
    μ.satisfies (fun x => B x.1) := by
  intro x hx
  apply h x.1
  rw [SubProbability.marginal_fst_singleton]
  have hle : μ.1 {(x.1, x.2)} ≤ ∑' b, μ.1 {(x.1, b)} := le_tsum (f := fun b => μ.1 {(x.1, b)}) x.2
  intro h0
  rw [h0] at hle
  exact hx (le_antisymm hle zero_le)

/-- A `satisfies` of the second marginal holds on the coupling's support. -/
lemma coupling_satisfies_snd {γ δ : Type u} {μ : SubProbability (γ × δ)}
    {B : δ → Prop}
    (h : (μ >>= fun x => (pure x.2 : SubProbability δ)).satisfies B) :
    μ.satisfies (fun x => B x.2) := by
  intro x hx
  apply h x.2
  rw [SubProbability.marginal_snd_singleton]
  have hle : μ.1 {(x.1, x.2)} ≤ ∑' a, μ.1 {(a, x.2)} := le_tsum (f := fun a => μ.1 {(a, x.2)}) x.1
  intro h0
  rw [h0] at hle
  exact hx (le_antisymm hle zero_le)

/-- **Self-coupling along an orbit of confined-complement updates.**  A program confined
    to `F` couples with itself across any zig-zag of updates from `U ⊆ Fᶜ`: each step is
    mapped through `p` pointwise (`inFootprint_subprob`), and `prhl2.refl/symm/trans`
    compose the zig-zag.  The coupled final states are again `U`-orbit-related. -/
theorem prhl2_self_of_orbit {s : Type*} {γ : Type} {F : Footprint s} {p : ProgramDenotation s γ}
    (hp : p.inFootprint F) (U : Set (Function.End s))
    (hU : ∀ f ∈ U, diracKer f ∈ (Fᶜ).updates) :
    ProgramDenotation.prhl2
      (Relation.EqvGen fun a b => ∃ f ∈ U, f a = b) p p
      (fun u v => u.1 = v.1 ∧ Relation.EqvGen (fun a b => ∃ f ∈ U, f a = b) u.2 v.2) := by
  intro σ₁ σ₂ horb
  suffices hJ : ProgramDenotation.prhl2 (fun x y => x = σ₁ ∧ y = σ₂) p p
      (fun u v => u.1 = v.1 ∧ Relation.EqvGen (fun a b => ∃ f ∈ U, f a = b) u.2 v.2) from
    hJ σ₁ σ₂ ⟨rfl, rfl⟩
  induction horb with
  | rel a b hab =>
      intro x y hxy
      rw [hxy.1, hxy.2]
      obtain ⟨f, hfU, hfab⟩ := hab
      refine ⟨p a >>= fun w => pure (w, (w.1, f w.2)), ?_, ?_, ?_⟩
      · rw [SubProbability.bind_assoc]
        have hinner : ∀ w : γ × s,
            ((pure (w, (w.1, f w.2)) : SubProbability ((γ × s) × (γ × s))) >>= fun z =>
              (pure z.1 : SubProbability (γ × s))) = pure w := by
          intro w; rw [SubProbability.pure_bind]
        simp only [hinner]
        exact SubProbability.bind_pure _
      · rw [SubProbability.bind_assoc]
        have hinner : ∀ w : γ × s,
            ((pure (w, (w.1, f w.2)) : SubProbability ((γ × s) × (γ × s))) >>= fun z =>
              (pure z.2 : SubProbability (γ × s))) = pure (w.1, f w.2) := by
          intro w; rw [SubProbability.pure_bind]
        simp only [hinner]
        rw [← hfab]
        exact (inFootprint_subprob hp (hU f hfU) a).symm
      · refine SubProbability.satisfies_bind _ (fun w _ => ?_)
        exact SubProbability.satisfies_pure _ _
          ⟨rfl, Relation.EqvGen.rel _ _ ⟨f, hfU, rfl⟩⟩
        -- (the recorded step is `f w.2 = f w.2`)
  | refl a =>
      intro x y hxy
      rw [hxy.1, hxy.2]
      refine ⟨p a >>= fun w => pure (w, w), ?_, ?_, ?_⟩
      · rw [SubProbability.bind_assoc]
        have hinner : ∀ w : γ × s,
            ((pure (w, w) : SubProbability ((γ × s) × (γ × s))) >>= fun z =>
              (pure z.1 : SubProbability (γ × s))) = pure w := by
          intro w; rw [SubProbability.pure_bind]
        simp only [hinner]
        exact SubProbability.bind_pure _
      · rw [SubProbability.bind_assoc]
        have hinner : ∀ w : γ × s,
            ((pure (w, w) : SubProbability ((γ × s) × (γ × s))) >>= fun z =>
              (pure z.2 : SubProbability (γ × s))) = pure w := by
          intro w; rw [SubProbability.pure_bind]
        simp only [hinner]
        exact SubProbability.bind_pure _
      · refine SubProbability.satisfies_bind _ (fun w _ => ?_)
        exact SubProbability.satisfies_pure _ _ ⟨rfl, Relation.EqvGen.refl _⟩
  | symm a b _ ih =>
      exact (ProgramDenotation.prhl2.symm ih).conseq
        (fun x y h => ⟨h.2, h.1⟩)
        (fun v u h => ⟨h.1.symm, Relation.EqvGen.symm _ _ h.2⟩)
  | trans a b c _ _ ih₁ ih₂ =>
      exact (ProgramDenotation.prhl2.trans ih₁ ih₂).conseq
        (fun x y h => ⟨b, ⟨h.1, rfl⟩, rfl, h.2⟩)
        (fun u v h => by
          obtain ⟨w, hw1, hw2⟩ := h
          exact ⟨hw1.1.trans hw2.1, Relation.EqvGen.trans _ _ _ hw1.2 hw2.2⟩)

/-- **The bridge**: a global update commuting with everything `A` may touch globally
    (`(FVP.fvP_proc A)ᶜ`), lifted through `globalL`, commutes with everything `A` may
    touch as a procedure (`(fvP_proc A)ᶜ`).  Both `fvP_proc`s decompose (definitionally)
    into body ⊔ return, with the global one the `globalL`-reduction of the procedure one;
    per component the commutation transfers by `Footprint.liftSubProbability_comm_reduce_compl`. -/
theorem lifted_step_mem_fvP_proc_compl {sig : ProcedureSignature}
    {holes : HoleSigs} (A : ProcedureWithHoles holes sig) {f : Function.End state}
    (hf : diracKer f ∈ ((FVP.fvP_proc A)ᶜ).updates) :
    diracKer (ProgramState.globalL.liftFunction f)
      ∈ ((fvP_proc A)ᶜ).updates := by
  have hdecompG : FVP.fvP_proc A
      = Lens.reduceFootprint ProgramState.globalL (FVP.fvP_stmt A.body) ⊔
        Lens.reduceFootprint ProgramState.globalL
          ((ProgramDenotation.get A.return_val).footprint) := rfl
  -- Per component: `X ≤ (from {lifted step})ᶜ` whenever `f` commutes with `X`'s reduction.
  have hsing : ∀ X : Footprint ProgramState,
      diracKer f ∈ ((Lens.reduceFootprint ProgramState.globalL X)ᶜ).updates →
      X ≤ (Footprint.from
        {diracKer (ProgramState.globalL.liftFunction f)})ᶜ := by
    intro X hfX
    rw [← Footprint.le_compl_comm]
    refine (Footprint.from_le_iff _ _).mpr ?_
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    rw [← FVP.updateK_diracKer]
    change ProgramState.globalL.liftSubProbability (diracKer f)
        ∈ Submonoid.centralizer X.updates
    rw [Submonoid.mem_centralizer_iff]
    intro k hk
    exact (Footprint.liftSubProbability_comm_reduce_compl hfX hk).symm
  -- Transport `hf` to the two components of the global decomposition.
  have hble : Lens.reduceFootprint ProgramState.globalL (FVP.fvP_stmt A.body) ≤ FVP.fvP_proc A := by
    rw [hdecompG]; exact le_sup_left
  have hrle : Lens.reduceFootprint ProgramState.globalL
      ((ProgramDenotation.get A.return_val).footprint) ≤ FVP.fvP_proc A := by
    rw [hdecompG]; exact le_sup_right
  have h1 := le_trans (fvP_stmt_le_FVP A.body)
    (hsing _ (Footprint.compl_antimono hble hf))
  have h2 := hsing _ (Footprint.compl_antimono hrle hf)
  -- Reassemble at the procedure level.
  have hsup : fvP_proc A ≤ (Footprint.from
      {diracKer (ProgramState.globalL.liftFunction f)})ᶜ := by
    exact sup_le h1 h2
  exact (Footprint.from_le_iff _ _).mp
    ((Footprint.le_compl_comm _ _).mpr hsup) (Set.mem_singleton _)

end GaudisCrypt.Lib.RO.Instantiate
