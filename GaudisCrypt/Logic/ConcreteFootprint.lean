import GaudisCrypt.Logic.Representation
import GaudisCrypt.Logic.SyntacticFrame
import GaudisCrypt.Logic.PRHLWp
import GaudisCrypt.Logic.FrameTactics

/-!
# The footprint of concrete code that only uses locals

`FVP.fvP` of a module is a syntactic over-approximation of what it touches.  For a concrete
procedure whose reads and writes are all on local variables (`StmtWithHoles.LocalsOnly`), it is
`⊥` (`FVP.fvP_proc_le_of_localsOnly`): such reads and writes are zooms along `localL`, which is
disjoint from the globals.  `locals_only` proves `LocalsOnly` for a module's procedure,
unfolding it as the inliner does and closing the reads and writes of local variables by `rfl`.
What it cannot close is a read or write of a global.

This is what makes a concrete wrapper of abstract modules (`RODist(D)`, …) finitely supported
when the abstract modules are.

More generally, a procedure whose reads and writes touch the globals only through a lens `X`
(`StmtWithHoles.Within X`) touches only `X` (`FVP.fvP_proc_le_of_within`): such reads and writes
are zooms along the pair of the locals and `X` (`ProgramState.withinL X`).  `within_lens` proves
`Within X` as `locals_only` proves `LocalsOnly`.  This is how a concrete oracle (PROM's
`RRO.resample`) is confined to its module variable.
-/

namespace GaudisCrypt

/-- A read that does not depend on the globals. -/
def Getter.LocalsOnly {α : Type} (e : Getter α ProgramState) : Prop :=
  ∀ g σ, e.get (ProgramState.globalL.set g σ) = e.get σ

/-- A write that keeps the globals and commutes with writing them. -/
def Setter.LocalsOnly {α : Type} (x : Setter α ProgramState) : Prop :=
  ∀ v g σ, x.set v (ProgramState.globalL.set g σ) = ProgramState.globalL.set g (x.set v σ) ∧
    (x.set v σ).globals = σ.globals

theorem Getter.LocalsOnly.footprint_le {α : Type} {e : Getter α ProgramState}
    (he : e.LocalsOnly) :
    (ProgramDenotation.get e).footprint ≤ (ProgramState.globalL.footprint)ᶜ := by
  have hz : ProgramDenotation.get e = ProgramDenotation.get
      (⟨fun σ => (⟨fun m => e.get ⟨VariableAssignment.init, m⟩⟩ :
        Getter α VariableAssignment).get σ.locals⟩ : Getter α ProgramState) := by
    funext σ
    rw [ProgramDenotation.get_apply', ProgramDenotation.get_apply']
    congr 2
    exact he σ.globals ⟨VariableAssignment.init, σ.locals⟩
  rw [hz]
  exact footprint_get_locals_le _

theorem Setter.LocalsOnly.footprint'_le {α : Type} {x : Setter α ProgramState}
    (hx : x.LocalsOnly) :
    ProgramDenotation.footprint' (ProgramDenotation.set x) ≤
      (ProgramState.globalL.footprint)ᶜ := by
  refine footprint'_set_le_of_locals x
    (fun v m => (x.set v ⟨VariableAssignment.init, m⟩).locals) fun v σ => ?_
  obtain ⟨h1, h2⟩ := hx v σ.globals ⟨VariableAssignment.init, σ.locals⟩
  have hσ : ProgramState.globalL.set σ.globals ⟨VariableAssignment.init, σ.locals⟩ = σ := rfl
  rw [hσ] at h1
  rw [h1]
  change (⟨σ.globals, _⟩ : ProgramState) = ⟨σ.globals, _⟩
  rfl

/-- Every read and write of the statement, its callees' included, is on the locals alone. -/
def StmtWithHoles.LocalsOnly {h : HoleSigs} : StmtWithHoles h → Prop
  | .skip => True
  | .sample x e => x.setter.LocalsOnly ∧ e.getter.LocalsOnly
  | .call' x _ _ _ b r p =>
      x.setter.LocalsOnly ∧ b.LocalsOnly ∧ r.getter.LocalsOnly ∧ p.getter.LocalsOnly
  | .hole _ x p => x.setter.LocalsOnly ∧ p.getter.LocalsOnly
  | .seq s t => s.LocalsOnly ∧ t.LocalsOnly
  | .ifThenElse c t e => c.getter.LocalsOnly ∧ t.LocalsOnly ∧ e.LocalsOnly
  | .while c t => c.getter.LocalsOnly ∧ t.LocalsOnly

local notation "rg" => Lens.reduceFootprint ProgramState.globalL

/-- **A statement on the locals alone has no globals' share.** -/
theorem StmtWithHoles.LocalsOnly.reduce_le {h : HoleSigs} (R : Footprint VariableAssignment) :
    ∀ s : StmtWithHoles h, s.LocalsOnly → rg (FVP.fvpInductiveFunctionGS.stmt s) ≤ R
  | .skip, _ => by
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_nothing]
      exact reduce_globalL_le_of_le_compl bot_le R
  | .sample x e, hs => by
      obtain ⟨hx, he⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter, fvpGS_setter,
        Lens.reduceFootprint_sup]
      exact sup_le (reduce_globalL_le_of_le_compl hx.footprint'_le R)
        (reduce_globalL_le_of_le_compl he.footprint_le R)
  | .call' x ns hl hn b r p, hs => by
      obtain ⟨hx, hb, hr, hp⟩ := (show _ ∧ _ ∧ _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, InductiveFunctionGettersSetters.transfer,
        fvpGS_join, fvpGS_getter, fvpGS_setter, fvpGS_reduce, Lens.reduceFootprint_sup]
      refine sup_le (reduce_globalL_le_of_le_compl hx.footprint'_le R) (sup_le ?_ (sup_le ?_
        (reduce_globalL_le_of_le_compl hp.footprint_le R)))
      · exact (FVP.Lens.reduceFootprint_extend_le _ _).trans
          (StmtWithHoles.LocalsOnly.reduce_le R b hb)
      · exact (FVP.Lens.reduceFootprint_extend_le _ _).trans
          (reduce_globalL_le_of_le_compl hr.footprint_le R)
  | .hole n x p, hs => by
      obtain ⟨hx, hp⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter, fvpGS_setter,
        Lens.reduceFootprint_sup]
      exact sup_le (reduce_globalL_le_of_le_compl hx.footprint'_le R)
        (reduce_globalL_le_of_le_compl hp.footprint_le R)
  | .seq s t, hs => by
      obtain ⟨h1, h2⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, Lens.reduceFootprint_sup]
      exact sup_le (StmtWithHoles.LocalsOnly.reduce_le R s h1)
        (StmtWithHoles.LocalsOnly.reduce_le R t h2)
  | .ifThenElse c t e, hs => by
      obtain ⟨hc, h1, h2⟩ := (show _ ∧ _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter,
        Lens.reduceFootprint_sup]
      exact sup_le (reduce_globalL_le_of_le_compl hc.footprint_le R)
        (sup_le (StmtWithHoles.LocalsOnly.reduce_le R t h1)
          (StmtWithHoles.LocalsOnly.reduce_le R e h2))
  | .while c t, hs => by
      obtain ⟨hc, h1⟩ := (show _ ∧ _ from hs)
      simp only [InductiveFunctionGettersSetters.stmt, fvpGS_join, fvpGS_getter,
        Lens.reduceFootprint_sup]
      exact sup_le (reduce_globalL_le_of_le_compl hc.footprint_le R)
        (StmtWithHoles.LocalsOnly.reduce_le R t h1)
termination_by s => s.depth
decreasing_by all_goals simp [StmtWithHoles.depth]; try omega

/-- **A procedure on the locals alone touches no globals.** -/
theorem FVP.fvP_proc_le_of_localsOnly {h : HoleSigs} {sig : ProcedureSignature}
    (p : ProcedureWithHoles h sig) (hb : p.body.LocalsOnly) (hr : p.return_val.getter.LocalsOnly)
    (R : Footprint VariableAssignment) : FVP.fvP_proc p ≤ R := by
  simp only [FVP.fvP_proc, InductiveFunctionGettersSetters.proc, fvpGS_reduce, fvpGS_getter]
  exact sup_le (StmtWithHoles.LocalsOnly.reduce_le R _ hb)
    (reduce_globalL_le_of_le_compl hr.footprint_le R)

/-! ## `fvP` of module expressions, by the expression -/

local notation "E" => FVP.fvpInductiveFunctionGS.evalMexpr

@[simp] theorem evalMexpr_app (a b : ModuleExpression) : E (.app a b) = E a ⊔ E b := rfl
@[simp] theorem evalMexpr_abs (b : ModuleExpression) : E (.abs b) = E b := rfl
@[simp] theorem evalMexpr_pair (a b : ModuleExpression) : E (.pair a b) = E a ⊔ E b := rfl
@[simp] theorem evalMexpr_var (n : Nat) : E (.var n) = ⊥ := rfl
@[simp] theorem evalMexpr_unit : E .unit = ⊥ := rfl
@[simp] theorem evalMexpr_varset (vs : Finset VariableName) : E (.varset vs) = ⊥ := rfl
@[simp] theorem evalMexpr_fst (e : ModuleExpression) : E (.fst e) = E e := rfl
@[simp] theorem evalMexpr_snd (e : ModuleExpression) : E (.snd e) = E e := rfl
@[simp] theorem evalMexpr_proc {sig} (p : Procedure sig) : E (.proc p) = FVP.fvP_proc p := rfl
@[simp] theorem evalMexpr_procHoles {holes sig} (ne : holes.NonEmpty)
    (p : ProcedureWithHoles holes sig) : E (.procHoles ne p) = FVP.fvP_proc p := rfl

theorem evalMexpr_toModule_le {T : ModuleTypeRep} (m : ModuleExpression) (h : m.HasType [] T) :
    E (m.toModule h).expression ≤ E m := FVP.fvPMexpr_upper_bound h

theorem evalMexpr_procWithHoles_le {holes : HoleSigs} {sig : ProcedureSignature}
    (p : ProcedureWithHoles holes sig) : E (Module.procWithHoles p).expression ≤ FVP.fvP_proc p := by
  cases holes with
  | empty =>
      simp only [Module.procWithHoles, Module.const, Module.proc]
      refine (evalMexpr_toModule_le _ _).trans ?_
      simp only [evalMexpr_abs]
      refine (evalMexpr_toModule_le _ _).trans ?_
      simp
  | cons s h =>
      simp only [Module.procWithHoles]
      exact (evalMexpr_toModule_le _ _).trans le_rfl

open Lean Elab Tactic in
/-- `locals_only`: on a goal `StmtWithHoles.LocalsOnly s` (or `Getter.LocalsOnly`,
`Setter.LocalsOnly`), the conditions on the single reads and writes of `s`, callees included;
those on local variables are closed by `rfl`. -/
elab "locals_only" : tactic => do
  liftMetaTactic (stmtPredSplit ``StmtWithHoles.LocalsOnly ·)
  evalTactic (← `(tactic| all_goals first
    | exact fun _ _ => rfl
    | exact fun _ _ _ => ⟨rfl, rfl⟩
    | skip))

section Within

variable {Ω : Type} (X : Lens Ω VariableAssignment)

instance ProgramState.disjoint_localL_chain :
    Lens.Disjoint ProgramState.localL (ProgramState.globalL.chain X) := ⟨fun _ _ _ => rfl⟩

/-- The locals and `X`'s part of the globals, as one lens. -/
abbrev ProgramState.withinL : Lens (VariableAssignment × Ω) ProgramState :=
  Lens.pair ProgramState.localL (ProgramState.globalL.chain X)

/-- A read that depends on the globals only through `X`. -/
def Getter.Within {α : Type} (e : Getter α ProgramState) : Prop :=
  ∀ g σ, X.get g = X.get σ.globals → e.get ⟨g, σ.locals⟩ = e.get σ

/-- A write that changes the globals only through `X`, as a function of the locals and `X`. -/
def Setter.Within {α : Type} (x : Setter α ProgramState) : Prop :=
  ∀ v g σ, X.get g = X.get σ.globals →
    x.set v ⟨g, σ.locals⟩ = ⟨X.set (X.get (x.set v σ).globals) g, (x.set v σ).locals⟩

theorem reduce_globalL_withinL_le :
    Lens.reduceFootprint ProgramState.globalL (ProgramState.withinL X).footprint ≤ X.footprint := by
  rw [Footprint.lens_pair, Lens.reduceFootprint_sup]
  exact sup_le (reduce_globalL_le_of_le_compl
      (Lens.footprint_le_compl_of_disjoint ProgramState.localL ProgramState.globalL) _)
    (by rw [Lens.footprint_chain]; exact (FVP.Lens.reduceFootprint_extend _ _).le)

theorem footprint_zoom_withinL_le {α : Type} (q : ProgramDenotation (VariableAssignment × Ω) α) :
    (ProgramDenotation.zoom (ProgramState.withinL X) q).footprint ≤
      (ProgramState.withinL X).footprint := by
  have hz : ProgramDenotation.zoom (ProgramState.withinL X) q =
      (ProgramState.withinL X).lift q := by
    funext σ
    simp only [ProgramDenotation.zoom, Lens.lift]
    rw [SubProbability.hbind_eq_bind]
  rw [hz]
  exact ProgramDenotation.footprint_le_of_inFootprint (Lib.RO.Instantiate.lift_inFootprint_self _ _)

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
theorem Setter.within_self {x : Setter Ω ProgramState}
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

/-- Every read and write of the statement, its callees' included, touches the globals only
through `X`. -/
def StmtWithHoles.Within (X : Lens Ω VariableAssignment) {h : HoleSigs} :
    StmtWithHoles h → Prop
  | .skip => True
  | .sample x e => x.setter.Within X ∧ e.getter.Within X
  | .call' x _ _ _ b r p => x.setter.Within X ∧ b.Within X ∧ r.getter.Within X ∧ p.getter.Within X
  | .hole _ x p => x.setter.Within X ∧ p.getter.Within X
  | .seq s t => s.Within X ∧ t.Within X
  | .ifThenElse c t e => c.getter.Within X ∧ t.Within X ∧ e.Within X
  | .while c t => c.getter.Within X ∧ t.Within X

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
    (p : ProcedureWithHoles h sig) (hb : p.body.Within X) (hr : p.return_val.getter.Within X) :
    FVP.fvP_proc p ≤ X.footprint := by
  simp only [FVP.fvP_proc, InductiveFunctionGettersSetters.proc, fvpGS_reduce, fvpGS_getter]
  exact sup_le (StmtWithHoles.Within.reduce_le _ hb) hr.reduce_le

/-- A procedure within `X` runs confined to `X`. -/
theorem procedureDenotation_inFootprint_of_within {sig : ProcedureSignature} (p : Procedure sig)
    (hb : p.body.Within X) (hr : p.return_val.getter.Within X) (a : sig.ParamType) :
    (procedureDenotation p a).inFootprint X.footprint :=
  ProgramDenotation.inFootprint_mono
    (Lib.RO.Instantiate.procedureDenotation_inFootprint_fvP_proc p a)
    (FVP.fvP_proc_le_of_within p hb hr)

end Within

open Lean Meta in
/-- Unfold every module procedure (`Module.Proc.procedure M`) in the goal, as the inliner does. -/
partial def unfoldModuleProcs (g : MVarId) (fuel : Nat := 64) : MetaM MVarId := do
  if fuel == 0 then return g
  let ty ← instantiateMVars (← g.getType)
  let some p := ty.find? (·.isAppOf ``Module.Proc.procedure) | return g
  let r ← Flatten.unfoldProcedure p
  let g ← match r.proof? with
    | none => g.replaceTargetDefEq (ty.replace fun e => if e == p then some r.expr else none)
    | some h => do
      let res ← g.rewrite ty h
      g.replaceTargetEq res.eNew res.eqProof
  unfoldModuleProcs g (fuel - 1)

open Lean Meta in
/-- Unfold a procedure definition a return value is read off (`(P …).return_val`, `P` a definition
of a procedure, as the `module` command generates them), down to the return value's getter. -/
partial def unfoldReturnVals (g : MVarId) (fuel : Nat := 16) : MetaM MVarId := do
  if fuel == 0 then return g
  let ty ← instantiateMVars (← g.getType)
  let isTarget (e : Lean.Expr) : Bool :=
    e.isAppOf ``ProcedureWithHoles.return_val &&
      match e.getAppArgs.back? with
      | some p => p.getAppFn.isConst && !p.isAppOf ``ProcedureWithHoles.mk
      | none => false
  let some e := ty.find? isTarget | return g
  -- the procedure spelled out, its return value taken from it (not `whnf e`, which would go on
  -- unfolding the return value itself, an `unsafe_make_rvalue` into its structure)
  let pW ← whnf e.getAppArgs.back!
  unless pW.isAppOfArity ``ProcedureWithHoles.mk 7 do return g
  let e' := pW.getArg! 6
  let g ← g.replaceTargetDefEq (ty.replace fun x => if x == e then some e' else none)
  unfoldReturnVals g (fuel - 1)

open Lean Elab Tactic in
/-- `within_lens`: on a goal `StmtWithHoles.Within X s` (or `Getter.Within`, `Setter.Within`), the
conditions on the single reads and writes of `s`, callees included.  Reads and writes of local
variables, writes of `X` (or of a component of it, `X` a pair of variables) and reads of
expressions in `X` (or its components) and the locals are closed. -/
elab "within_lens" : tactic => do
  StepProfile.step "within: split" (liftMetaTactic (stmtPredSplit ``StmtWithHoles.Within ·))
  -- a return value: unfold the procedure it is read off, if any
  StepProfile.step "within: unfold" do
    evalTactic (← `(tactic| all_goals run_tac liftMetaTactic1 fun g => some <$> unfoldModuleProcs g))
    evalTactic (← `(tactic| all_goals run_tac liftMetaTactic1 fun g => some <$> unfoldReturnVals g))
  -- the rules, in the order they are tried (the first that closes the goal; a goal none closes
  -- is left)
  let alts : Array (TSyntax `tactic) := #[
    ← `(tactic| exact fun _ _ _ => rfl),
    ← `(tactic| exact Setter.within_of_locals (fun _ _ _ => rfl) (fun _ _ => rfl)),
    ← `(tactic| exact Setter.within_self (fun _ _ => rfl)),
    -- a write of a component of `X` (a pair of variables)
    ← `(tactic| exact Setter.within_of_global (fun _ _ => rfl)
        (fun _ _ => by
          simp only [Lens.pair, Lens.get_set, Lens.set_get]
          try simp only [Lens.get_set, Lens.set_get, Lens.get_of_disjoint_set,
            Lens.get_of_disjoint_set', Lens.set_get_of_disjoint_set,
            Lens.set_get_of_disjoint_set'])
        (fun _ _ _ h => by
          simp only [Lens.pair, Prod.mk.injEq] at h
          simp only [Lens.pair, Lens.set_get, Lens.get_of_disjoint_set,
            Lens.get_of_disjoint_set', h])),
    -- a read of `X`, or of components of it
    ← `(tactic| exact fun _ _ h => by
        try simp only [Lens.pair, Prod.mk.injEq] at h
        simp_reads
        try simp only [h]
        try rfl
        -- under a `decide` whose instance is stated in another form: compare the propositions
        try (first | (refine congrArg pure ?_; rw [decide_eq_decide]) | rw [decide_eq_decide])
          <;> simp only [h] <;> exact Iff.rfl)]
  -- Which rules can close a goal is read off its form (the goals are `Getter.Within X e` and
  -- `Setter.Within X x` unfolded: two variables before the hypothesis for a read, three for a
  -- write), and they are tried first: a rule that does not fit fails by an `rfl` that has to
  -- unfold the read or the write to find out (25 ms each; under the old order a read of `X` paid
  -- for four rules before its own).  The other rules follow, so that a goal is closed whenever
  -- some rule closes it, as before.
  let env ← getEnv
  let readsGlobals (e : Lean.Expr) : Bool :=
    (e.find? fun t => match t with
      | .const c _ => c == ``ProgramState.globals || c == ``ProgramState.globalL ||
          c == ``Lens.intoGlobal || env.contains (c ++ `key_eq)
      | .proj ``ProgramState 0 _ => true
      | _ => false).isSome
  let rec vars (t : Lean.Expr) (n : Nat) : Nat × Lean.Expr := match t with
    | .forallE _ d b _ => if d.isAppOf ``Eq then (n, b) else vars b (n + 1)
    | _ => (n, t)
  let mut left : Array MVarId := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    let (n, concl) := vars ty 0
    let (kind, order) :=
      if n == 2 then
        -- a read: of the locals only (rule 1), or of `X` (rule 5)
        ("read", if readsGlobals concl then [4, 0, 1, 2, 3] else [0, 4, 1, 2, 3])
      else if n == 3 then ("write", [1, 2, 3, 0, 4])
      else ("goal", [0, 1, 2, 3, 4])
    let mut closed := false
    for k in order do
      let s ← saveState
      let ok ← StepProfile.step s!"within: a {kind}, rule {k + 1}" do
        try
          -- (as under `first`: an error is the rule's failure, not a `sorry` with a message)
          let gs ← withoutRecover (evalTacticAt alts[k]! g)
          if gs.isEmpty then pure true else s.restore; pure false
        catch _ => s.restore; pure false
      if ok then
        StepProfile.count s!"within: a {kind} closed by rule {k + 1}"
        closed := true
        break
    unless closed do left := left.push g
  setGoals left.toList

/-! ## `fp_module`: the footprint of a concrete module -/

namespace FpModule

open Lean Meta Elab Tactic

/-- Run the tactic `stx` on the goal `g`, returning the new goals. -/
def runOn (g : MVarId) (stx : TSyntax `tactic) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic stx
  getGoals

/-- At a closed module `c` inside the module being bounded (a `module` applied to its Lean
arguments, a clone's module): `c`'s own bound `FVP.fvP c ≤ B_c` from the bound hook (read off
`c`'s code once per file and cached, `Logic/ModuleFootprint.lean`), then `B_c ≤ B` (each of `B_c`'s
variables among `B`'s, `fp_sub`).  `false`, and the goal untouched, if there is no such bound or
it does not fit: the caller then unfolds `c`.  A sub-module met several times (`DSqueeze2` in
`Gconcl_list.D5`, `FC`, `PC` in `D2` … `D6`) is so read once, not at each occurrence. -/
def subBound (g : MVarId) (c : Lean.Expr) : TacticM Bool := g.withContext do
  unless c.getAppFn.isConst do return false
  let some pf ← (← FootprintSolver.defaultBoundHook.get) c | return false
  let s ← saveState
  try
    let gs ← runOn g (← `(tactic| refine LE.le.trans $(← Term.exprToSyntax pf) ?_))
    for g' in gs do
      let r ← runOn g' (← `(tactic| first
        | exact bot_le
        | exact le_rfl
        | (simp only [Footprint.lens_pair]; fp_sub)))
      unless r.isEmpty do throwError "fp_module: the sub-module's bound does not fit"
    return true
  catch _ =>
    s.restore
    return false

/-- Bound `L ≤ B`, `L` a join of `FVP.fvP M`, `evalMexpr` of module expressions and procedure
footprints, through the module's expression down to its procedures, each closed by `close`.
`atRoot`: still at the module being bounded itself, before its expression is taken apart; below
it, a closed sub-module is bounded by its own bound where it has one (`subBound`). -/
partial def go (close : TSyntax `tactic) (g : MVarId) (fuel : Nat := 64) (atRoot : Bool := true) :
    TacticM Unit :=
    g.withContext do
  if fuel == 0 then throwError "fp_module: gave up"
  let ty ← instantiateMVars (← g.getType)
  let_expr LE.le _ _ L _ := ty | throwError "fp_module: not an inequality:{indentExpr ty}"
  let L ← whnfR L
  let next (stx : TSyntax `tactic) (atRoot' : Bool := atRoot) : TacticM Unit := do
    for g' in ← runOn g stx do go close g' (fuel - 1) atRoot'
  if L.isAppOfArity ``Max.max 4 then
    return ← next (← `(tactic| refine sup_le ?_ ?_))
  if L.isAppOf ``Bot.bot then
    return ← next (← `(tactic| exact bot_le))
  if L.isAppOf ``FVP.fvP_proc then
    let gs ← runOn g close
    unless gs.isEmpty do throwError "fp_module: could not bound{indentExpr L}"
    return
  if L.isAppOf ``FVP.fvP then
    return ← next (← `(tactic|
      show FVP.fvpInductiveFunctionGS.evalMexpr (Module.expression _) ≤ _))
  unless L.isAppOf ``InductiveFunctionGettersSetters.evalMexpr do
    throwError "fp_module: cannot bound{indentExpr L}"
  let e := L.appArg!
  -- a module expression the simp set did not take apart
  let_expr Module.expression _ c := e
    | next (atRoot' := false) (← `(tactic| simp only [evalMexpr_abs, evalMexpr_app, evalMexpr_pair,
        evalMexpr_fst, evalMexpr_snd, evalMexpr_var, evalMexpr_unit, evalMexpr_proc,
        evalMexpr_procHoles, sup_bot_eq, bot_sup_eq]))
  let c ← whnfR c
  if c.isAppOf ``Module.procWithHoles then
    return ← next (atRoot' := false)
      (← `(tactic| refine (evalMexpr_procWithHoles_le _).trans ?_))
  if c.isAppOf ``ModuleExpression.toModule then
    return ← next (atRoot' := false) (← `(tactic| (
      refine (evalMexpr_toModule_le _ _).trans ?_
      try simp only [evalMexpr_abs, evalMexpr_app, evalMexpr_pair, evalMexpr_fst,
        evalMexpr_snd, evalMexpr_var, evalMexpr_unit, evalMexpr_proc, evalMexpr_procHoles,
        sup_bot_eq, bot_sup_eq])))
  -- a closed sub-module with a bound of its own
  if !atRoot then
    if ← subBound g c then return
  -- a named module (a `module`, one of its procedures): unfold it
  let some c' ← unfoldDefinition? c
    | -- an abstract module (a parameter): its footprint must be part of the bound
      let gs ← runOn g (← `(tactic| first
        | exact le_rfl | exact le_sup_of_le_left le_rfl | exact le_sup_of_le_right le_rfl))
      unless gs.isEmpty do throwError "fp_module: cannot unfold{indentExpr c}"
      return
  let L' := mkApp L.appFn! (mkApp e.appFn! c')
  go close (← g.replaceTargetDefEq (← mkAppM ``LE.le #[L', ty.getArg! 3])) (fuel - 1) atRoot

end FpModule

open Lean Elab Tactic in
/-- `fp_module X`: prove `FVP.fvP M ≤ B` for a concrete module `M` (a `module`, or a functor of
modules: the parameters contribute nothing) whose procedures read and write the globals only
through the lens `X` (`within_lens`), with `X.footprint ≤ B` (by `le_rfl`, after splitting `X`'s
pairs, or `B = F ⊔ X.footprint`).  An abstract module `A` inside `M` (a Lean parameter) needs
`B = FVP.fvP A ⊔ …`.  `fp_module` alone: `M`'s procedures use locals only (`locals_only`), and `B`
is anything, `⊥` in particular.  EasyCrypt reads a concrete module's globals off its code. -/
elab "fp_module" X:(ppSpace colGt term)? : tactic => do
  let close ← match X with
    | some X => `(tactic| exact (FVP.fvP_proc_le_of_within (X := $X) _ (by within_lens)
        (by within_lens)).trans (by first
          | exact le_rfl
          | (simp only [Footprint.lens_pair]; exact le_rfl)
          | exact le_sup_of_le_right le_rfl
          | (simp only [Footprint.lens_pair]; exact le_sup_of_le_right le_rfl)))
    | none => `(tactic| exact FVP.fvP_proc_le_of_localsOnly _ (by locals_only) (by locals_only) _)
  FpModule.go close (← getMainGoal)

end GaudisCrypt
