import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.EagerBridge
import Mathlib.Logic.Small.Basic

/-!
# Losslessness under fresh copies of first-order oracles

Suppose a client terminates almost surely for every lossless oracle avoiding a
given finite set S of globals. For each supported interface, copy the oracle into a
fresh slot outside S and apply `lossless_transfer` to obtain termination for
every lossless oracle disjoint from the client. The proof makes no inclusion assumption
between the client's globals and S.

We pack a finite family of typed variables into one fresh variable. Each oracle
procedure samples the joint distribution of its result and the new packed state.
The simulation invariant equates the original oracle state on the left with the
packed state on the right. All procedures share the same packed state, even
across different oracle records. The existing abstract call rule then gives
equal total mass for the two client runs.

This uses universal quantification over Gaudí oracles. It does not impose any
efficiency or computability restriction on those oracles. It concerns total
termination probability and gives no rule to drop disjointness in general.
-/
namespace GaudisCrypt.OracleFreshness
open GaudisCrypt

noncomputable section

/-- A value of the correct type for each variable in the finite set. -/
abbrev State (G : Finset VariableName) := (w : ↑(↑G : Set VariableName)) → w.1.type

/-- Shrink the universe so a single Gaudí variable can store the tuple. -/
abbrev Pack (G : Finset VariableName) := Shrink.{0} (State G)

def packed (G : Finset VariableName) : Lens (Pack G) VariableAssignment :=
  (varsetLens ↑G).chain (Lens.bijection (equivShrink.{0} (State G)).symm)

theorem footprint (G : Finset VariableName) : (packed G).footprint = varsFootprint G := by
  rw [packed, Lens.footprint_chain, Lens.bijection_footprint, Lens.liftFootprint_top,
    varsetLens_footprint_eq]

section
variable {α β : Type} [Nonempty α] [Nonempty β] (p : Procedure (procsig (α) → β))
variable (v : VariableName) (X : Lens v.type VariableAssignment)

def copySet : Setter (β × v.type) ProgramState where
  set z s :=
    ⟨(varLens v).set z.2 s.globals, (varLens (VariableName.named β "r")).set z.1 s.locals⟩
  set_set := by intros; simp only [Setter.set_set]

/-- Read the argument and packed state. The original code can only observe `X`,
so we can fill in all other slots from the initial assignment. -/
def copyGet : Getter (SubProbability (β × v.type)) ProgramState :=
  ⟨fun s => (procedureDenotation p (s.locals (VariableName.named α "a"))
    (X.set (s.globals v) VariableAssignment.init)).hbind fun z => pure (z.1, X.get z.2)⟩

def copy : Procedure (procsig (α) → β) where
  parameterNames := ["a"]
  body := .sample (copySet v) (copyGet p v X)
  return_val := ⟨fun s => s.locals (VariableName.named β "r")⟩
  globals := {v}
  body_within := by
    constructor
    · intro z g s h
      have hw := (Lens.within_intoGlobal_varLens (G := ↑({v} : Finset _)) (v := v)
        (by simp)).setter z.2 g s h
      exact congrArg (fun t : ProgramState =>
        (⟨t.globals, (varLens (VariableName.named β "r")).set z.1 s.locals⟩ : ProgramState)) hw
    · intro g s h
      simp only [copyGet, varsetLens_get_eq_iff.mp h v (by simp)]
  return_val_within := by intro g s h; rfl

theorem copy_expected (a : α) (g : VariableAssignment) (f : β × VariableAssignment → ENNReal) :
    (procedureDenotation (copy p v X) a g).expected f =
    (procedureDenotation p a (X.set (g v) VariableAssignment.init)).expected
      (fun z => f (z.1, (varLens v).set (X.get z.2) g)) := by
  conv_lhs => unfold procedureDenotation
  rw [SubProbability.expected_hbind]
  simp only [copy, programDenotation_sample_apply, SubProbability.expected_hbind, expected_pure,
    copySet, copyGet, ProcedureWithHoles.initLocals, VariableAssignment.setParams,
    varLens_set, Function.update_self]

theorem copy_ll (h : p.IsLossless) : (copy p v X).IsLossless := by
  intro a g
  unfold Procedure.ewp ProgramDenotation.wp
  rw [copy_expected]
  exact h a _

/-- One step preserves the correspondence of old state and fresh state. -/
theorem copy_equiv (hp : ∀ a, (procedureDenotation p a).inFootprint X.footprint) :
    prhlProc (fun a s b t => a = b ∧ X.get s = t v) p (copy p v X)
      (fun r s r' t => r = r' ∧ X.get s = t v) := by
  rintro a _ g t ⟨rfl, e⟩
  obtain ⟨μ, h1, h2, hs⟩ := prhlProc_refl_of_inFootprint X p hp a a g
    (X.set (t v) VariableAssignment.init) ⟨rfl, by rw [X.set_get]; exact e⟩
  refine ⟨μ >>= fun z => pure (z.1, z.2.1, (varLens v).set (X.get z.2.2) t), ?_, ?_, ?_⟩
  · refine SubProbability.marginal_fst_eq fun f => ?_
    rw [SubProbability.expected_map]
    exact SubProbability.expected_fst_of_marginal h1 f
  · refine SubProbability.marginal_snd_eq fun f => ?_
    rw [SubProbability.expected_map, copy_expected]
    exact SubProbability.expected_snd_of_marginal h2
      (fun z => f (z.1, (varLens v).set (X.get z.2) t))
  · refine SubProbability.satisfies_bind _ fun z hz => SubProbability.satisfies_pure _ _ ?_
    obtain ⟨hr, hg⟩ := hs z hz
    exact ⟨hr, hg.trans ((varLens v).set_get t _).symm⟩
end

/-- Transfer termination from the fresh execution back to the original client.
`K` covers the client, `G` covers the original oracle, and `v` is the fresh slot.
The client can have any representable interface satisfying the hypotheses. -/
theorem lossless_transfer {M : Type 1} [IsModule M] {sig : ProcedureSignature}
    {holes : HoleSigs} {D : Module.Arr M (Module.Proc sig)}
    (ext : M → holes.Instantiation) (hD : Module.Representable D ext)
    (hc : ∀ {s : ProcedureSignature}, HoleIndex holes s → Countable s.ParamType)
    (G : Finset VariableName) (v : VariableName) (X : Lens v.type VariableAssignment)
    (hx : X.footprint = varsFootprint G)
    (K : Finset VariableName) (hK : FVP.fvP D ≤ varsFootprint K) (O O' : M) (ho : Disjoint K G)
    (hf : Disjoint (K ∪ G) {v})
    (sim : ∀ {s : ProcedureSignature} (n : HoleIndex holes s),
      let p := (ext O).lookup n
      let q := (ext O').lookup n
      (∀ a, (procedureDenotation p a).inFootprint X.footprint) ∧
      (∀ a, (procedureDenotation q a).inFootprint (varLens v).footprint) ∧
      prhlProc (fun a s b t => a = b ∧ X.get s = t v) p q
        (fun r s r' t => r = r' ∧ X.get s = t v))
    (hll : (Module.app D O').procedure.IsLossless) :
    (Module.app D O).procedure.IsLossless := by
  obtain ⟨hdv,hgv⟩ := Finset.disjoint_union_left.mp hf
  haveI : X.Disjoint (varLens v) := Lens.disjoint_of_footprint_le_compl _ _ (by
    rw [hx, ← varsFootprint_singleton]; exact varsFootprint_le_compl_of_disjoint hgv)
  let L := X.pair (varLens v)
  have he : L.footprint = X.footprint ⊔ (varLens v).footprint := Footprint.lens_pair _ _
  have hdis : varsFootprint K ≤ L.footprintᶜ := by
    rw [he, hx, ← varsFootprint_singleton, ← varsFootprint_union]
    exact varsFootprint_le_compl_of_disjoint (Finset.disjoint_union_right.mpr ⟨ho,hdv⟩)
  let I := fun x y : v.type × v.type => x.1 = y.2
  have h := prhlProc_abstract_call_moduleF L D ext hD _ hK hdis I hc O O'
  have heq : ∀ a g,
      (procedureDenotation (Module.app D O).procedure a g).expected (fun _ => 1) = 1 := by
    have H := h (by
      intro s n
      obtain ⟨ha,hb,hp⟩ := sim n
      apply prhlProc_globInvF_of_confined L hdis
      · intro a; exact ProgramDenotation.inFootprint_mono (ha a) (by rw [he]; exact le_sup_left)
      · intro a; exact ProgramDenotation.inFootprint_mono (hb a) (by rw [he]; exact le_sup_right)
      · exact hp)
    intro a g
    let t := (varLens v).set (X.get g) g
    have hinit : globInvF L (varsFootprint K) I g t := by
      constructor
      · exact (touched_set_of_le_compl (X := varLens v) (by
          rw [← varsFootprint_singleton]
          exact varsFootprint_le_compl_of_disjoint hdv.symm) _ _).symm
      · exact ((varLens v).set_get g _).symm
    obtain ⟨μ, h1, h2, _⟩ := H a a g t ⟨rfl, hinit⟩
    rw [← SubProbability.expected_fst_of_marginal h1]
    exact (SubProbability.expected_snd_of_marginal h2 (fun _ => 1)).trans (hll a t)
  exact heq

section
variable {α β : Type} [Nonempty α] [Nonempty β]

/-- Combine confinement of the two procedures with the one-step simulation. -/
theorem copy_spec (p : Module.Proc (procsig (α) → β)) (v : VariableName)
    (X : Lens v.type VariableAssignment) (G : Finset VariableName)
    (hx : X.footprint = varsFootprint G)
    (hp : globalsOfModule p ⊆ G) :
    let q := copy p.procedure v X
    (∀ a, (procedureDenotation p.procedure a).inFootprint X.footprint) ∧
    (∀ a, (procedureDenotation q a).inFootprint (varLens v).footprint) ∧
    prhlProc (fun a s b t => a = b ∧ X.get s = t v) p.procedure q
      (fun r s r' t => r = r' ∧ X.get s = t v) := by
  have h : ∀ a, (procedureDenotation p.procedure a).inFootprint X.footprint :=
    fun a => ProgramDenotation.inFootprint_mono (Module.Proc.inFootprint_fvP p a)
      (by rw [hx]; exact FVP.fvP_le_varsFootprint p hp)
  refine ⟨h, ?_, copy_equiv _ _ _ h⟩
  let q := Module.proc (copy p.procedure v X)
  intro a
  have hq := ProgramDenotation.inFootprint_mono (Module.Proc.inFootprint_fvP q a)
    (FVP.fvP_le_globals q)
  simp only [q, Module.procedure_proc', globalsOfModule_proc,
    show (copy p.procedure v X).globals = {v} from rfl, varsFootprint_singleton] at hq
  exact hq
end

end
end GaudisCrypt.OracleFreshness
