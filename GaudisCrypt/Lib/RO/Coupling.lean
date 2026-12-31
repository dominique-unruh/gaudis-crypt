import GaudisCrypt.Lib.RO.InstantiateCommon
import GaudisCrypt.FV

/-!
# Coupling procedures with abstract oracles

A global invariant lifts to procedure states by requiring equal locals.
The body induction combines the coupling of each oracle call with the
confinement of the other operations.
-/

namespace GaudisCrypt.Lib.RO.Instantiate

open GaudisCrypt
open Classical

/-- Lift a state relation `P` to a post-relation on `(result, state)` pairs:
    require equal results and `P` on the states. -/
def liftPost {α : Type} (P : state → state → Prop) : α × state → α × state → Prop :=
  fun u v => u.1 = v.1 ∧ P u.2 v.2

/-- Lift a relation on globals to procedures with identical locals. -/
def liftRel (P : state → state → Prop) : ProgramState → ProgramState → Prop :=
  fun ps₁ ps₂ => P ps₁.globals ps₂.globals ∧ ps₁.locals = ps₂.locals

/-- Post-relation on `(result, procedure state)`: equal results, `liftRel P` on states. -/
def liftRelPost {α : Type} (P : state → state → Prop) :
    α × ProgramState → α × ProgramState → Prop :=
  fun u v => u.1 = v.1 ∧ liftRel P u.2 v.2

/-- Read coupling: a getter returns equal values and preserves `liftRel P`.
    Used both for `Bool` guards (`if`/`while`) and the oracle's params getter. -/
def GetOK {γ : Type} (P : state → state → Prop) (g : Getter γ ProgramState) : Prop :=
  ProgramDenotation.prhl2 (liftRel P) (ProgramDenotation.get g) (ProgramDenotation.get g)
      (liftRelPost P)

/-- Each operation outside an oracle call preserves the lifted relation. -/
def LocP {holes : HoleSigs} (P : state → state → Prop) : StmtWithHoles holes → Prop
  | .skip => True
  | .sample x e => ProgramDenotation.prhl2 (liftRel P) (programDenotation (StmtWithHoles.sample x e
      : Stmt))
      (programDenotation (StmtWithHoles.sample x e : Stmt)) (liftRelPost P)
  | .call' x ns hl hn b r p => ProgramDenotation.prhl2 (liftRel P)
      (programDenotation (StmtWithHoles.call' x ns hl hn b r p : Stmt))
      (programDenotation (StmtWithHoles.call' x ns hl hn b r p : Stmt)) (liftRelPost P)
  | .hole _ x p => GetOK P p ∧
      (∀ ret, ProgramDenotation.prhl2 (liftRel P) (ProgramDenotation.set x ret)
          (ProgramDenotation.set x ret) (liftRelPost P))
  | .seq s1 s2 => LocP P s1 ∧ LocP P s2
  | .ifThenElse c t e => GetOK P c ∧ LocP P t ∧ LocP P e
  | .while c t => GetOK P c ∧ LocP P t

/-- Every program confined to a compatible region preserves the relation. -/
def FootprintCompat (P : state → state → Prop)
    (R : Footprint ProgramState) : Prop :=
  ∀ {γ : Type} {p : ProgramDenotation ProgramState γ}, p.inFootprint R →
    ProgramDenotation.prhl2 (liftRel P) p p (liftRelPost P)

variable {P : state → state → Prop}

/-- **Body induction**: an arbitrary adversary body `A` preserves the lifted invariant relationally,
    given `LocP` and a per-hole coupling `hhole` (the oracle preserves the invariant).  Threads the
    `prhl2` composition rules (`bind`/`cond`/`while_loop`) over the statement structure. -/
theorem body_prhl2_gen :
    ∀ {holes : HoleSigs} (A : StmtWithHoles holes)
      (eagerInst lazyInst : holes.Instantiation),
      LocP P A →
      (∀ {sig} (n : HoleIndex holes sig)
          (x : Setter sig.ret ProgramState)
          (p : Getter sig.ParamType ProgramState),
          GetOK P p →
          (∀ ret, ProgramDenotation.prhl2 (liftRel P) (ProgramDenotation.set x ret)
              (ProgramDenotation.set x ret) (liftRelPost P)) →
          ProgramDenotation.prhl2 (liftRel P)
            (programDenotation (StmtWithHoles.call x (eagerInst.lookup n) p))
            (programDenotation (StmtWithHoles.call x (lazyInst.lookup n) p)) (liftRelPost P)) →
      ProgramDenotation.prhl2 (liftRel P)
        (programDenotation (A.instantiate eagerInst))
        (programDenotation (A.instantiate lazyInst)) (liftRelPost P) := by
  intro holes A
  induction A with
  | skip =>
      intro eagerInst lazyInst _ _
      simp only [StmtWithHoles.instantiate, programDenotation, ProgramDenotation.skip]
      exact ProgramDenotation.prhl2.pure_pure (fun _ _ h => ⟨rfl, h⟩)
  | sample x e =>
      intro eagerInst lazyInst hloc _
      simp only [StmtWithHoles.instantiate]
      exact hloc
  | call' x ns hl hn b r p =>
      intro eagerInst lazyInst hloc _
      simp only [StmtWithHoles.instantiate]
      exact hloc
  | hole n x p =>
      intro eagerInst lazyInst hloc hhole
      simp only [StmtWithHoles.instantiate]
      exact hhole n x p hloc.1 hloc.2
  | seq s1 s2 ih1 ih2 =>
      intro eagerInst lazyInst hloc hhole
      simp only [StmtWithHoles.instantiate, programDenotation]
      refine ProgramDenotation.prhl2.bind (ih1 eagerInst lazyInst hloc.1 hhole) (fun _ _ => ?_)
      exact ProgramDenotation.prhl2.conseq (ih2 eagerInst lazyInst hloc.2 hhole)
        (fun _ _ hpre => hpre.2) (fun _ _ hB => hB)
  | ifThenElse c t e iht ihe =>
      intro eagerInst lazyInst hloc hhole
      simp only [StmtWithHoles.instantiate, programDenotation]
      exact ProgramDenotation.prhl2.cond hloc.1 (iht eagerInst lazyInst hloc.2.1 hhole)
        (ihe eagerInst lazyInst hloc.2.2 hhole)
  | «while» c t iht =>
      intro eagerInst lazyInst hloc hhole
      simp only [StmtWithHoles.instantiate, programDenotation]
      refine ProgramDenotation.prhl2.conseq
        (ProgramDenotation.prhl2.while_loop (PostC := fun _ => liftRel P) hloc.1 ?_)
        (fun _ _ h => h) (fun _ _ hB => ⟨rfl, hB⟩)
      exact ProgramDenotation.prhl2.conseq (iht eagerInst lazyInst hloc.2 hhole)
        (fun _ _ h => h) (fun _ _ hB => hB.2)

/-- **Coupling lift through `zoom globalL`** (the `prhl2` analogue of
    `transferBy_zoom`): a state-level coupling of `c`, `d` under `P` lifts to a
    `ProgramState` coupling of their `zoom`s under `liftRel P`, threading the
    (equal) locals.  Used to lift the per-query hypothesis `h` to the oracle hole. -/
theorem prhl2_zoom {γ : Type}
    {c d : ProgramDenotation state γ} {B : γ × state → γ × state → Prop}
    (hcd : ProgramDenotation.prhl2 P c d B) :
    ProgramDenotation.prhl2 (liftRel P)
      (ProgramDenotation.zoom ProgramState.globalL c)
      (ProgramDenotation.zoom ProgramState.globalL d)
      (fun u v => B (u.1, u.2.globals) (v.1, v.2.globals) ∧ u.2.locals = v.2.locals) := by
  intro ps₁ ps₂ hrel
  obtain ⟨μ, hm1, hm2, hsat⟩ := hcd ps₁.globals ps₂.globals hrel.1
  refine ⟨μ >>= fun w => pure ((w.1.1, (⟨w.1.2, ps₁.locals⟩ : ProgramState)),
                               (w.2.1, (⟨w.2.2, ps₂.locals⟩ : ProgramState))), ?_, ?_, ?_⟩
  · simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
    show (μ >>= fun w => pure (w.1.1, (⟨w.1.2, ps₁.locals⟩ : ProgramState)))
        = c ps₁.globals >>= fun as => pure (as.1, (⟨as.2, ps₁.locals⟩ : ProgramState))
    rw [← hm1]
    simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
  · simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
    show (μ >>= fun w => pure (w.2.1, (⟨w.2.2, ps₂.locals⟩ : ProgramState)))
        = d ps₂.globals >>= fun as => pure (as.1, (⟨as.2, ps₂.locals⟩ : ProgramState))
    rw [← hm2]
    simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
  · exact SubProbability.satisfies_bind _
      (fun w hw => SubProbability.satisfies_pure _ _ ⟨hsat w hw, hrel.2⟩)

/-- Lift the coupling of procedure bodies to a coupling of their results and globals. -/
theorem prhl_wrapper_gen {holes : HoleSigs} {sig : ProcedureSignature}
    (eagerInst lazyInst : holes.Instantiation)
    (A : ProcedureWithHoles holes sig) (args : sig.ParamType)
    (hbody : ProgramDenotation.prhl2 (liftRel P)
      (programDenotation (A.body.instantiate eagerInst))
      (programDenotation (A.body.instantiate lazyInst)) (liftRelPost P))
    (hret : ∀ ps₁ ps₂, liftRel P ps₁ ps₂ → A.return_val.get ps₁ = A.return_val.get ps₂) :
    ProgramDenotation.prhl2 P
      (procedureDenotation (A.instantiate eagerInst) args)
      (procedureDenotation (A.instantiate lazyInst) args) (liftPost P) := by
  intro st₁ st₂ hP
  obtain ⟨μ, hm1, hm2, hsat⟩ :=
    hbody ⟨st₁, A.initLocals args⟩ ⟨st₂, A.initLocals args⟩ ⟨hP, rfl⟩
  refine ⟨μ >>= fun w => pure ((A.return_val.get w.1.2, w.1.2.globals),
                               (A.return_val.get w.2.2, w.2.2.globals)), ?_, ?_, ?_⟩
  · simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
    rw [procedureDenotation_eq_procWrap_gen]
    show (μ >>= fun w => pure (A.return_val.get w.1.2, w.1.2.globals))
        = (programDenotation (A.body.instantiate eagerInst))
            ⟨st₁, A.initLocals args⟩ >>= fun p => pure (A.return_val.get p.2, p.2.globals)
    rw [← hm1]
    simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
  · simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
    rw [procedureDenotation_eq_procWrap_gen]
    show (μ >>= fun w => pure (A.return_val.get w.2.2, w.2.2.globals))
        = (programDenotation (A.body.instantiate lazyInst))
            ⟨st₂, A.initLocals args⟩ >>= fun p => pure (A.return_val.get p.2, p.2.globals)
    rw [← hm2]
    simp only [SubProbability.bind_assoc', SubProbability.pure_bind]
  · refine SubProbability.satisfies_bind _ (fun w hw => SubProbability.satisfies_pure _ _ ?_)
    have hlr := hsat w hw
    exact ⟨hret w.1.2 w.2.2 hlr.2, hlr.2.1⟩

/-- Confinement preserves the contents of a disjoint, resettable region. -/
theorem inFootprint_preserves_touched {s : Type*} {a : Type} {R S : Footprint s}
    {p : ProgramDenotation s a}
    (hp : p.inFootprint R) (hSc : S ≤ Rᶜ) {σ : s} (hS : S.HasReset σ) :
    (p σ).satisfies (fun xs => S.touched_getter.get xs.2 = S.touched_getter.get σ) := by
  obtain ⟨f, hgen, hfix, hcollapse⟩ := hS
  have hmem : diracKer f ∈ Rᶜ.updates := hSc hgen
  have hstep := inFootprint_subprob hp hmem σ
  rw [hfix] at hstep
  rw [hstep]
  exact SubProbability.satisfies_bind _
    (fun xs _ => SubProbability.satisfies_pure _ _ (hcollapse xs.2))

/-- Confinement in a compatible region implies relational locality. -/
theorem confinedP_locP {holes : HoleSigs}
    (R : Footprint ProgramState)
    (hR : FootprintCompat P R)
    (hc : ∀ {sig : ProcedureSignature}, HoleIndex holes sig → Countable sig.ParamType) :
    ∀ (A : StmtWithHoles holes), ConfinedP R A → LocP P A
  | .skip, _ => trivial
  | .sample _ _, h => hR h
  | .call' _ _ _ _ _ _ _, h => hR h
  | .hole n _ _, h =>
      haveI := hc n
      ⟨hR h.1, fun ret => hR (h.2 ret)⟩
  | .seq s1 s2, h =>
      ⟨confinedP_locP R hR hc s1 h.1, confinedP_locP R hR hc s2 h.2⟩
  | .ifThenElse _ t e, h =>
      ⟨hR h.1, confinedP_locP R hR hc t h.2.1, confinedP_locP R hR hc e h.2.2⟩
  | .«while» _ t, h =>
      ⟨hR h.1, confinedP_locP R hR hc t h.2⟩

/-- A read confined to a compatible region yields equal results on related states. -/
theorem reads_equal_of_footprintCompat {γ : Type} {R : Footprint ProgramState}
    (hR : FootprintCompat P R) {g : Getter γ ProgramState}
    (hg : (ProgramDenotation.get g).inFootprint R)
    {ps₁ ps₂ : ProgramState} (hpre : liftRel P ps₁ ps₂) :
    g.get ps₁ = g.get ps₂ := by
  obtain ⟨μ, hm1, hm2, hsat⟩ := hR hg ps₁ ps₂ hpre
  -- Push each marginal to its first *value* component; the two `get`/`get` marginals are point
  -- masses, so `pure (g.get ps₁) = pure (g.get ps₂)` follows from the a.e. post `x.1.1 = x.2.1`.
  -- The values are lifted to `ULift γ`, the universe of `μ` (the state is in `Type 1`).
  suffices hU : (ULift.up (g.get ps₁) : ULift.{1} γ) = ULift.up (g.get ps₂) from
    ULift.up.inj hU
  have hget : ∀ ps, (ProgramDenotation.get g) ps = pure (g.get ps, ps) := fun _ => rfl
  have h1 : (μ >>= fun x => (pure (ULift.up x.1.1) : SubProbability (ULift.{1} γ)))
      = pure (ULift.up (g.get ps₁)) := by
    have hrw : (μ >>= fun x => (pure (ULift.up x.1.1) : SubProbability (ULift.{1} γ)))
        = (μ >>= fun x => (pure x.1 : SubProbability (γ × ProgramState)))
          >>= fun y => (pure (ULift.up y.1) : SubProbability (ULift.{1} γ)) := by
      rw [SubProbability.bind_assoc]
      exact SubProbability.bind_congr_support _ (fun x _ => by rw [SubProbability.pure_bind])
    rw [hrw, hm1, hget, SubProbability.pure_bind]
  have h2 : (μ >>= fun x => (pure (ULift.up x.2.1) : SubProbability (ULift.{1} γ)))
      = pure (ULift.up (g.get ps₂)) := by
    have hrw : (μ >>= fun x => (pure (ULift.up x.2.1) : SubProbability (ULift.{1} γ)))
        = (μ >>= fun x => (pure x.2 : SubProbability (γ × ProgramState)))
          >>= fun y => (pure (ULift.up y.1) : SubProbability (ULift.{1} γ)) := by
      rw [SubProbability.bind_assoc]
      exact SubProbability.bind_congr_support _ (fun x _ => by rw [SubProbability.pure_bind])
    rw [hrw, hm2, hget, SubProbability.pure_bind]
  have h12 : (μ >>= fun x => (pure (ULift.up x.1.1) : SubProbability (ULift.{1} γ)))
      = (μ >>= fun x => (pure (ULift.up x.2.1) : SubProbability (ULift.{1} γ))) :=
    SubProbability.bind_congr_support _ (fun x hx => by rw [(hsat x hx).1])
  have hpe : (pure (ULift.up (g.get ps₁)) : SubProbability (ULift.{1} γ))
      = pure (ULift.up (g.get ps₂)) := by
    rw [← h1, ← h2, h12]
  -- `pure`-injectivity on `SubProbability (ULift γ)`: evaluate the dirac measures at a singleton.
  letI : MeasurableSpace (ULift.{1} γ) := ⊤
  haveI : MeasurableSingletonClass (ULift.{1} γ) := ⟨fun _ => trivial⟩
  have hdirac : (MeasureTheory.Measure.dirac (ULift.up (g.get ps₁) : ULift.{1} γ))
        {ULift.up (g.get ps₁)}
      = (MeasureTheory.Measure.dirac (ULift.up (g.get ps₂) : ULift.{1} γ))
        {ULift.up (g.get ps₁)} :=
    congrFun (congrArg DFunLike.coe (congrArg Subtype.val hpe)) {ULift.up (g.get ps₁)}
  by_contra hne
  rw [MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton _),
    MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton _)] at hdirac
  rw [Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (fun h => hne (Set.mem_singleton_iff.mp h).symm)] at hdirac
  exact one_ne_zero hdirac

/-- Couple two instantiations using a compatible procedure region and per-hole couplings. -/
theorem instantiate_of_fvP_gen {holes : HoleSigs} {sig : ProcedureSignature}
    (eagerInst lazyInst : holes.Instantiation)
    (A : ProcedureWithHoles holes sig) (args : sig.ParamType)
    (hcompat : FootprintCompat P (fvP_proc A))
    (hc : ∀ {sig' : ProcedureSignature}, HoleIndex holes sig' → Countable sig'.ParamType)
    (hhole : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig')
        (x : Setter sig'.ret ProgramState)
        (p : Getter sig'.ParamType ProgramState),
        GetOK P p →
        (∀ ret, ProgramDenotation.prhl2 (liftRel P) (ProgramDenotation.set x ret)
            (ProgramDenotation.set x ret) (liftRelPost P)) →
        ProgramDenotation.prhl2 (liftRel P)
          (programDenotation (StmtWithHoles.call x (eagerInst.lookup n) p))
          (programDenotation (StmtWithHoles.call x (lazyInst.lookup n) p)) (liftRelPost P)) :
    ProgramDenotation.prhl2 P
      (procedureDenotation (A.instantiate eagerInst) args)
      (procedureDenotation (A.instantiate lazyInst) args)
      (liftPost P) :=
  prhl_wrapper_gen eagerInst lazyInst A args
    (body_prhl2_gen A.body eagerInst lazyInst
      (confinedP_locP (fvP_proc A) hcompat hc A.body
        (confinedP_of_fv (fvP_proc A) hc A.body
          (fvP_stmt_body_le_fvP_proc A)))
      (fun n x p hp hx => hhole n x p hp hx))
    (fun _ _ hpre => reads_equal_of_footprintCompat hcompat
      (ProgramDenotation.inFootprint_of_footprint_le (get_return_val_le_fvP_proc A)) hpre)

end GaudisCrypt.Lib.RO.Instantiate
