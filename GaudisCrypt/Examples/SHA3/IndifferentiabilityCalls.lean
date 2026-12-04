import GaudisCrypt.Examples.SHA3.SimulatorRepresentable
import GaudisCrypt.Logic.AbstractCall

/-!
# The abstract call of a simulator's `init`

EasyCrypt's `call (_ : inv)` on `S(F).init` for a declared simulator `S`: `init` calls no oracle
(EC's `proc init() : unit { }`, here the promise `SIMULATOR.InitCallsNoOracle S`,
`SimulatorRepresentable.lean`), so it is code without holes and the abstract call rule applies
with no premise about an oracle, at a region `F ⊇ glob S` (`prhlProc_abstract_callF`).

`S(F).f` and `S(F).fi` may call all of the oracle: they need no rule of their own
(`equiv_proc (I)`, `Logic/ECProcInv.lean`).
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

end GaudisCrypt.SHA3.Indifferentiability
