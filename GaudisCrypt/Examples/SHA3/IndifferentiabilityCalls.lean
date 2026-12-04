import GaudisCrypt.Examples.SHA3.SimulatorRepresentable
import GaudisCrypt.Logic.AbstractCall

/-!
# Abstract calls of a simulator

EasyCrypt's `call (_ : inv)` on a simulator's procedure `S(F).init`, `S(F).f`, `S(F).fi` (in
`proc (inv)` of an outer abstract call): each is a procedure with the hole `F.f` (none for
`init`), and the abstract call rule applies at a region `F ⊇ glob S`
(`prhlProc_abstract_callF`).  Used for the nested calls `Dist(…, S(F))` of the
indifferentiability proofs.

The rules for `f` and `fi` have no hypothesis on the simulator: they may call all of the oracle
(`SIMULATOR.exists_f`, `SIMULATOR.exists_fi`).  The rule for `init` takes EC's `{ }` as the
promise `SIMULATOR.InitCallsNoOracle S` (`SimulatorRepresentable.lean`).
-/

namespace GaudisCrypt.SHA3.Indifferentiability
open GaudisCrypt
variable {p f_in f_out : Type} {Ω : Type} (L : Lens Ω VariableAssignment)

/-- The abstract call rule for a simulator's `init` (no oracle). -/
theorem SIMULATOR.call_init [Nonempty f_in] [Nonempty f_out]
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out))
    (hS : SIMULATOR.InitCallsNoOracle S)
    (F : Footprint VariableAssignment) (hSF : FVP.fvP S ≤ F) (hFL : F ≤ (L.footprint)ᶜ)
    (I : Ω → Ω → Prop) (F₁ F₂ : DFUNCTIONALITY) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (PRIMITIVE.init (Module.app S F₁)).procedure
      (PRIMITIVE.init (Module.app S F₂)).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂) := by
  obtain ⟨pinit, hfp, hrep⟩ := SIMULATOR.exists_init S hS
  intro a₁ a₂
  rw [hrep F₁ a₁, hrep F₂ a₂]
  exact prhlProc_abstract_callF (holes := .empty) L PUnit.unit PUnit.unit pinit F
    (hfp.trans hSF) hFL I (fun n => nomatch n) (fun n => nomatch n) a₁ a₂

/-- The abstract call rule for a simulator's `f`, whose oracle is the functionality's `f`. -/
theorem SIMULATOR.call_f [Nonempty f_in] [Nonempty f_out]
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out))
    (F : Footprint VariableAssignment) (hSF : FVP.fvP S ≤ F) (hFL : F ≤ (L.footprint)ᶜ)
    (I : Ω → Ω → Prop) [Countable f_in] (F₁ F₂ : DFUNCTIONALITY)
    (horacle : prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (DFUNCTIONALITY.f F₁).procedure (DFUNCTIONALITY.f F₂).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂)) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (PRIMITIVE.f (Module.app S F₁)).procedure
      (PRIMITIVE.f (Module.app S F₂)).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂) := by
  obtain ⟨pf, hfp, hrep⟩ := SIMULATOR.exists_f S
  intro a₁ a₂
  rw [hrep F₁ a₁, hrep F₂ a₂]
  exact prhlProc_abstract_callF L (simExt F₁) (simExt F₂) pf F (hfp.trans hSF) hFL I
    (fun n => by cases n with
      | zero => exact inferInstanceAs (Countable f_in)
      | succ n => nomatch n)
    (fun n => by cases n with
      | zero => exact horacle
      | succ n => nomatch n) a₁ a₂

/-- The abstract call rule for a simulator's `fi`. -/
theorem SIMULATOR.call_fi [Nonempty f_in] [Nonempty f_out]
    (S : SIMULATOR (p := p) (f_in := f_in) (f_out := f_out))
    (F : Footprint VariableAssignment) (hSF : FVP.fvP S ≤ F) (hFL : F ≤ (L.footprint)ᶜ)
    (I : Ω → Ω → Prop) [Countable f_in] (F₁ F₂ : DFUNCTIONALITY)
    (horacle : prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (DFUNCTIONALITY.f F₁).procedure (DFUNCTIONALITY.f F₂).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂)) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (PRIMITIVE.fi (Module.app S F₁)).procedure
      (PRIMITIVE.fi (Module.app S F₂)).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂) := by
  obtain ⟨pfi, hfp, hrep⟩ := SIMULATOR.exists_fi S
  intro a₁ a₂
  rw [hrep F₁ a₁, hrep F₂ a₂]
  exact prhlProc_abstract_callF L (simExt F₁) (simExt F₂) pfi F (hfp.trans hSF) hFL I
    (fun n => by cases n with
      | zero => exact inferInstanceAs (Countable f_in)
      | succ n => nomatch n)
    (fun n => by cases n with
      | zero => exact horacle
      | succ n => nomatch n) a₁ a₂

end GaudisCrypt.SHA3.Indifferentiability
