import GaudisCrypt.Logic.ModuleEquiv
import GaudisCrypt.Logic.ModuleComp
import GaudisCrypt.Logic.ConcreteFootprint
import GaudisCrypt.Logic.FootprintUpper

/-!
# A functor that uses its oracle only in part

EasyCrypt's module types list, per procedure, the oracle procedures it may call
(`proc init() : unit { }`, `proc f(x) : t { F.f }`).  A module type here carries no such list: the
restriction is a predicate on the module, next to its type.

For a functor `D : A → B` and a functor `ext : A → U` that keeps the allowed part of the oracle
(for instance `fun O => O.f`, or `fun O => ()` for "nothing"):

* `Module.DependsOnlyOn D ext`: two oracles that `ext` does not tell apart give equivalent modules
  (`Module.Equiv`).
* `Module.FactorsThrough D ext`: `D` is equivalent to some functor `M` after `ext`.
* `Module.FactorsThroughWithin D ext`: the same, and `M` touches no more than `D`.

All three are stated with equality of modules (normal forms), not with denotations.

**How they relate.**  `FactorsThroughWithin → FactorsThrough → DependsOnlyOn`, always.  Back,
given a *way back* `s : U → A` with `ext (s (ext X)) = ext X`: `DependsOnlyOn → FactorsThrough`,
and `→ FactorsThroughWithin` if `s` touches no more than `D`.  Without a way back the converse is
false (`tests/Logic/DependsOnlyOnTest.lean`: an `ext` that wraps its argument, an oracle type without a
module).  For an `ext` that keeps a part of the oracle the way back fills the dropped part with
any module `d` (`Module.withFst`, `Module.withSnd`, `Module.constF`).

**What it is for.**  `Module.DependsOnlyOn.representable`: a functor to a procedure that depends
only on a first-order part of its oracle is `Module.Representable` (`Logic/AbstractCall.lean`) over
the procedures of that part, so the abstract call rules apply to it with premises for those
procedures only.  The procedure with holes itself comes from the flattening theorem
(`Module.exists_representation_of_firstOrder`), applied to `D` after the way back.

The footprint clause of `FactorsThroughWithin` is what the call rules need of the witness; it is
not kept by `Module.Equiv` (a module may hand on a procedure that is never called), which is why
`FactorsThrough` alone does not give it without a way back.
-/

namespace GaudisCrypt

/-! ## Composition and identity, on module types as `ModuleTypeRep`s -/

/-- Composition of functor modules. -/
noncomputable def Module.comp' {A B C : ModuleTypeRep} (f : Module (.arr B C))
    (g : Module (.arr A B)) : Module (.arr A C) :=
  Module.comp (A := Module A) (B := Module B) (C := Module C) f g

theorem Module.app'_comp' {A B C : ModuleTypeRep} (f : Module (.arr B C)) (g : Module (.arr A B))
    (x : Module A) : Module.app' (Module.comp' f g) x = Module.app' f (Module.app' g x) :=
  Module.app_comp (A := Module A) (B := Module B) (C := Module C) f g x

theorem Module.fvP_comp'_le {A B C : ModuleTypeRep} (f : Module (.arr B C))
    (g : Module (.arr A B)) : FVP.fvP (Module.comp' f g) ≤ FVP.fvP f ⊔ FVP.fvP g :=
  FVP.fvP_comp_le (A := Module A) (B := Module B) (C := Module C) f g

/-- The identity functor: the whole oracle is kept. -/
noncomputable def Module.idF (A : ModuleTypeRep) : Module (.arr A A) :=
  (ModuleExpression.abs (.var 0)).toModule (.abs (.var 0 (by simp)))

theorem Module.app'_idF {A : ModuleTypeRep} (x : Module A) :
    Module.app' (Module.idF A) x = x := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs (.var 0)).reduce x.expression).reduce =
    x.expression
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  simp [ModuleExpression.substitute, ModuleExpression.substituteSimultaneously,
    ModuleExpression.variableSubstitution]

/-! ## The three predicates -/

/-- **`D` depends on its oracle only through `ext`** (EC's `{F.f}`): two oracles that `ext` does
not tell apart give equivalent modules. -/
def Module.DependsOnlyOn {A U B : ModuleTypeRep} (D : Module (.arr A B))
    (ext : Module (.arr A U)) : Prop :=
  ∀ X X' : Module A, Module.app' ext X = Module.app' ext X' →
    Module.Equiv B (Module.app' D X) (Module.app' D X')

/-- **`D` factors through `ext`**: it is equivalent to some functor after `ext`. -/
def Module.FactorsThrough {A U B : ModuleTypeRep} (D : Module (.arr A B))
    (ext : Module (.arr A U)) : Prop :=
  ∃ M : Module (.arr U B), Module.Equiv (.arr A B) D (Module.comp' M ext)

/-- **`D` factors through `ext` within its own footprint**: it is equivalent to some functor after
`ext` that touches no more than `D`. -/
def Module.FactorsThroughWithin {A U B : ModuleTypeRep} (D : Module (.arr A B))
    (ext : Module (.arr A U)) : Prop :=
  ∃ M : Module (.arr U B), FVP.fvP M ≤ FVP.fvP D ∧
    Module.Equiv (.arr A B) D (Module.comp' M ext)

section Relations

variable {A U B : ModuleTypeRep} {D : Module (.arr A B)} {ext : Module (.arr A U)}

theorem Module.FactorsThroughWithin.factorsThrough (h : D.FactorsThroughWithin ext) :
    D.FactorsThrough ext :=
  let ⟨M, _, hM⟩ := h
  ⟨M, hM⟩

theorem Module.FactorsThrough.dependsOnlyOn (h : D.FactorsThrough ext) : D.DependsOnlyOn ext := by
  obtain ⟨M, heq⟩ := h
  intro X X' hX
  have e1 : Module.Equiv B (Module.app' D X) (Module.app' (Module.comp' M ext) X) := heq X
  have e2 : Module.Equiv B (Module.app' D X') (Module.app' (Module.comp' M ext) X') := heq X'
  rw [Module.app'_comp'] at e1 e2
  rw [hX] at e1
  exact Module.Equiv.trans B e1 (Module.Equiv.symm B e2)

theorem Module.FactorsThroughWithin.dependsOnlyOn (h : D.FactorsThroughWithin ext) :
    D.DependsOnlyOn ext :=
  h.factorsThrough.dependsOnlyOn

/-- `D` is `D` after the way back, after `ext`. -/
theorem Module.DependsOnlyOn.equiv_comp (h : D.DependsOnlyOn ext) (s : Module (.arr U A))
    (hs : ∀ X, Module.app' ext (Module.app' s (Module.app' ext X)) = Module.app' ext X) :
    Module.Equiv (.arr A B) D (Module.comp' (Module.comp' D s) ext) := fun X => by
  rw [Module.app'_comp', Module.app'_comp']
  exact h X _ (hs X).symm

/-- Given a way back `s` on what `ext` produces. -/
theorem Module.DependsOnlyOn.factorsThrough (h : D.DependsOnlyOn ext) (s : Module (.arr U A))
    (hs : ∀ X, Module.app' ext (Module.app' s (Module.app' ext X)) = Module.app' ext X) :
    D.FactorsThrough ext :=
  ⟨Module.comp' D s, h.equiv_comp s hs⟩

/-- Given a way back `s` on what `ext` produces that touches no more than `D`. -/
theorem Module.DependsOnlyOn.factorsThroughWithin (h : D.DependsOnlyOn ext)
    (s : Module (.arr U A))
    (hs : ∀ X, Module.app' ext (Module.app' s (Module.app' ext X)) = Module.app' ext X)
    (hfp : FVP.fvP s ≤ FVP.fvP D) : D.FactorsThroughWithin ext :=
  ⟨Module.comp' D s, (Module.fvP_comp'_le D s).trans (sup_le le_rfl hfp), h.equiv_comp s hs⟩

theorem Module.factorsThrough_iff_dependsOnlyOn (s : Module (.arr U A))
    (hs : ∀ X, Module.app' ext (Module.app' s (Module.app' ext X)) = Module.app' ext X) :
    D.FactorsThrough ext ↔ D.DependsOnlyOn ext :=
  ⟨fun h => h.dependsOnlyOn, fun h => h.factorsThrough s hs⟩

theorem Module.factorsThroughWithin_iff_dependsOnlyOn (s : Module (.arr U A))
    (hs : ∀ X, Module.app' ext (Module.app' s (Module.app' ext X)) = Module.app' ext X)
    (hfp : FVP.fvP s ≤ FVP.fvP D) :
    D.FactorsThroughWithin ext ↔ D.DependsOnlyOn ext :=
  ⟨fun h => h.dependsOnlyOn, fun h => h.factorsThroughWithin s hs hfp⟩

/-- The footprint clause comes back by changing the witness to `D` after the way back. -/
theorem Module.FactorsThrough.factorsThroughWithin (h : D.FactorsThrough ext)
    (s : Module (.arr U A))
    (hs : ∀ X, Module.app' ext (Module.app' s (Module.app' ext X)) = Module.app' ext X)
    (hfp : FVP.fvP s ≤ FVP.fvP D) : D.FactorsThroughWithin ext :=
  h.dependsOnlyOn.factorsThroughWithin s hs hfp

end Relations

/-- **No restriction, no promise**: every functor factors through the whole oracle. -/
theorem Module.factorsThroughWithin_idF {A B : ModuleTypeRep} (D : Module (.arr A B)) :
    D.FactorsThroughWithin (Module.idF A) :=
  ⟨D, le_rfl, fun x => by
    rw [Module.app'_comp', Module.app'_idF]
    exact Module.Equiv.refl _ _⟩

theorem Module.dependsOnlyOn_idF {A B : ModuleTypeRep} (D : Module (.arr A B)) :
    D.DependsOnlyOn (Module.idF A) :=
  (Module.factorsThroughWithin_idF D).dependsOnlyOn

/-! ## To the abstract call rules -/

section Representable

variable {A U : ModuleTypeRep} {sig : ProcedureSignature} {D : Module (.arr A (.proc sig))}
  {ext : Module (.arr A U)}

/-- A functor to a procedure that factors, within its footprint, through a first-order part of
its oracle is `Module.Representable` over the procedures of that part. -/
theorem Module.FactorsThroughWithin.representable (h : D.FactorsThroughWithin ext)
    (hU : U.FirstOrder)
    (hne : ∀ {sig' : ProcedureSignature}, HoleIndex (U.holesApp .empty) sig' →
      (∀ V ∈ sig'.params, Nonempty V) ∧ Nonempty sig'.ret) :
    Module.Representable (T := Module A) (sig := sig) D
      (fun O => U.extOf (Module.app' ext O)) := by
  obtain ⟨M, hfp, heq⟩ := h
  obtain ⟨p, hp, hd⟩ := Module.exists_representation_of_firstOrder hU hne M
  refine ⟨p, ⟨fun O a => ?_, hp.trans hfp⟩⟩
  have e1 : Module.app' D O = Module.app' (Module.comp' M ext) O := heq O
  change procedureDenotation (Module.Proc.procedure (Module.app' D O)) a = _
  rw [e1, Module.app'_comp']
  exact congrFun (hd (Module.app' ext O)) a

/-- **The promise gives `Module.Representable`** over the procedures `ext` keeps, given a way
back `s` that touches no more than `D`: the abstract call rules apply, with premises for those
procedures only. -/
theorem Module.DependsOnlyOn.representable (h : D.DependsOnlyOn ext) (s : Module (.arr U A))
    (hs : ∀ X, Module.app' ext (Module.app' s (Module.app' ext X)) = Module.app' ext X)
    (hfp : FVP.fvP s ≤ FVP.fvP D) (hU : U.FirstOrder)
    (hne : ∀ {sig' : ProcedureSignature}, HoleIndex (U.holesApp .empty) sig' →
      (∀ V ∈ sig'.params, Nonempty V) ∧ Nonempty sig'.ret) :
    Module.Representable (T := Module A) (sig := sig) D
      (fun O => U.extOf (Module.app' ext O)) :=
  (h.factorsThroughWithin s hs hfp).representable hU hne

end Representable

/-! ## Keeping a part of the oracle, and the way back

The way back fills the dropped part with a module `d`; it touches what `d` touches. -/

section Parts

variable {A₁ A₂ : ModuleTypeRep}

/-- `fun X => X.1`: keep the first part of the oracle. -/
noncomputable def Module.fstF (A₁ A₂ : ModuleTypeRep) : Module (.arr (.prod A₁ A₂) A₁) :=
  (ModuleExpression.abs (.fst (.var 0))).toModule (.abs (.fst (.var 0 (by simp))))

/-- `fun X => X.2`: keep the second part of the oracle. -/
noncomputable def Module.sndF (A₁ A₂ : ModuleTypeRep) : Module (.arr (.prod A₁ A₂) A₂) :=
  (ModuleExpression.abs (.snd (.var 0))).toModule (.abs (.snd (.var 0 (by simp))))

theorem Module.app'_fstF (X : Module (.prod A₁ A₂)) :
    Module.app' (Module.fstF A₁ A₂) X = Module.fst' X := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs (.fst (.var 0))).reduce X.expression).reduce =
    (ModuleExpression.fst X.expression).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  rfl

theorem Module.app'_sndF (X : Module (.prod A₁ A₂)) :
    Module.app' (Module.sndF A₁ A₂) X = Module.snd' X := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs (.snd (.var 0))).reduce X.expression).reduce =
    (ModuleExpression.snd X.expression).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  rfl

/-- `fun Y => (d, Y)`: the first part filled with `d`. -/
noncomputable def Module.withFst (d : Module A₁) : Module (.arr A₂ (.prod A₁ A₂)) :=
  (ModuleExpression.abs (.pair d.expression (.var 0))).toModule
    (.abs (.pair (Module.typed_weaken d _) (.var 0 (by simp))))

/-- `fun Y => (Y, d)`: the second part filled with `d`. -/
noncomputable def Module.withSnd (d : Module A₂) : Module (.arr A₁ (.prod A₁ A₂)) :=
  (ModuleExpression.abs (.pair (.var 0) d.expression)).toModule
    (.abs (.pair (.var 0 (by simp)) (Module.typed_weaken d _)))

theorem Module.app'_withFst (d : Module A₁) (Y : Module A₂) :
    Module.app' (Module.withFst d) Y = Module.pair' d Y := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs _).reduce Y.expression).reduce =
    (ModuleExpression.pair d.expression Y.expression).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  simp only [ModuleExpression.substitute, ModuleExpression.substituteSimultaneously,
    ModuleExpression.variableSubstitution, Module.substituteSimultaneously_expression]

theorem Module.app'_withSnd (d : Module A₂) (Y : Module A₁) :
    Module.app' (Module.withSnd d) Y = Module.pair' Y d := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs _).reduce Y.expression).reduce =
    (ModuleExpression.pair Y.expression d.expression).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  simp only [ModuleExpression.substitute, ModuleExpression.substituteSimultaneously,
    ModuleExpression.variableSubstitution, Module.substituteSimultaneously_expression]

theorem Module.fvP_withFst_le (d : Module A₁) :
    FVP.fvP (Module.withFst (A₂ := A₂) d) ≤ FVP.fvP d := by
  refine (evalMexpr_toModule_le (T := .arr A₂ (.prod A₁ A₂)) _
    (.abs (.pair (Module.typed_weaken d _) (.var 0 (by simp))))).trans ?_
  change FVP.fvpInductiveFunctionGS.evalMexpr d.expression ⊔ ⊥ ≤ _
  rw [sup_bot_eq]
  exact le_of_eq rfl

theorem Module.fvP_withSnd_le (d : Module A₂) :
    FVP.fvP (Module.withSnd (A₁ := A₁) d) ≤ FVP.fvP d := by
  refine (evalMexpr_toModule_le (T := .arr A₁ (.prod A₁ A₂)) _
    (.abs (.pair (.var 0 (by simp)) (Module.typed_weaken d _)))).trans ?_
  change ⊥ ⊔ FVP.fvpInductiveFunctionGS.evalMexpr d.expression ≤ _
  rw [bot_sup_eq]
  exact le_of_eq rfl

/-- The way back of `Module.sndF`. -/
theorem Module.sndF_withFst (d : Module A₁) (X : Module (.prod A₁ A₂)) :
    Module.app' (Module.sndF A₁ A₂)
        (Module.app' (Module.withFst d) (Module.app' (Module.sndF A₁ A₂) X)) =
      Module.app' (Module.sndF A₁ A₂) X := by
  rw [Module.app'_sndF, Module.app'_withFst, Module.app'_sndF, Module.snd_pair']

/-- The way back of `Module.fstF`. -/
theorem Module.fstF_withSnd (d : Module A₂) (X : Module (.prod A₁ A₂)) :
    Module.app' (Module.fstF A₁ A₂)
        (Module.app' (Module.withSnd d) (Module.app' (Module.fstF A₁ A₂) X)) =
      Module.app' (Module.fstF A₁ A₂) X := by
  rw [Module.app'_fstF, Module.app'_withSnd, Module.app'_fstF, Module.fst_pair']

variable {B : ModuleTypeRep}

/-- For "keep the second part", the three predicates are one, given a module `d` of the first
part that touches no more than `D`. -/
theorem Module.factorsThroughWithin_sndF_iff (D : Module (.arr (.prod A₁ A₂) B))
    (d : Module A₁) (hd : FVP.fvP d ≤ FVP.fvP D) :
    D.FactorsThroughWithin (Module.sndF A₁ A₂) ↔ D.DependsOnlyOn (Module.sndF A₁ A₂) :=
  Module.factorsThroughWithin_iff_dependsOnlyOn (Module.withFst d) (Module.sndF_withFst d)
    ((Module.fvP_withFst_le d).trans hd)

theorem Module.factorsThrough_sndF_iff (D : Module (.arr (.prod A₁ A₂) B)) (d : Module A₁) :
    D.FactorsThrough (Module.sndF A₁ A₂) ↔ D.DependsOnlyOn (Module.sndF A₁ A₂) :=
  Module.factorsThrough_iff_dependsOnlyOn (Module.withFst d) (Module.sndF_withFst d)

/-- For "keep the first part", likewise. -/
theorem Module.factorsThroughWithin_fstF_iff (D : Module (.arr (.prod A₁ A₂) B))
    (d : Module A₂) (hd : FVP.fvP d ≤ FVP.fvP D) :
    D.FactorsThroughWithin (Module.fstF A₁ A₂) ↔ D.DependsOnlyOn (Module.fstF A₁ A₂) :=
  Module.factorsThroughWithin_iff_dependsOnlyOn (Module.withSnd d) (Module.fstF_withSnd d)
    ((Module.fvP_withSnd_le d).trans hd)

theorem Module.factorsThrough_fstF_iff (D : Module (.arr (.prod A₁ A₂) B)) (d : Module A₂) :
    D.FactorsThrough (Module.fstF A₁ A₂) ↔ D.DependsOnlyOn (Module.fstF A₁ A₂) :=
  Module.factorsThrough_iff_dependsOnlyOn (Module.withSnd d) (Module.fstF_withSnd d)

end Parts

/-! ## Keeping nothing (EC's `{ }`) -/

section Nothing

variable {A : ModuleTypeRep}

/-- `fun X => ()`: keep nothing of the oracle. -/
noncomputable def Module.toUnit (A : ModuleTypeRep) : Module (.arr A .unit) :=
  (ModuleExpression.abs .unit).toModule (.abs .unit)

/-- `fun _ => d`: the way back from nothing. -/
noncomputable def Module.constF {U : ModuleTypeRep} (d : Module A) : Module (.arr U A) :=
  (ModuleExpression.abs d.expression).toModule (.abs (Module.typed_weaken d _))

theorem Module.app'_toUnit (X X' : Module A) :
    Module.app' (Module.toUnit A) X = Module.app' (Module.toUnit A) X' :=
  Module.ext ((Module.expression_unit _).trans (Module.expression_unit _).symm)

theorem Module.app'_constF {U : ModuleTypeRep} (d : Module A) (Y : Module U) :
    Module.app' (Module.constF d) Y = d := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs _).reduce Y.expression).reduce = d.expression
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  simp only [ModuleExpression.substitute, Module.substituteSimultaneously_expression,
    Module.reduce_expression]

theorem Module.fvP_constF_le {U : ModuleTypeRep} (d : Module A) :
    FVP.fvP (Module.constF (U := U) d) ≤ FVP.fvP d :=
  evalMexpr_toModule_le (T := .arr U A) _ (.abs (Module.typed_weaken d _))

/-- `D` depends on nothing of its oracle: it is the same module at every oracle. -/
theorem Module.dependsOnlyOn_toUnit_iff {B : ModuleTypeRep} (D : Module (.arr A B)) :
    D.DependsOnlyOn (Module.toUnit A) ↔
      ∀ X X' : Module A, Module.Equiv B (Module.app' D X) (Module.app' D X') :=
  ⟨fun h X X' => h X X' (Module.app'_toUnit X X'), fun h X X' _ => h X X'⟩

/-- **A functor to a procedure that depends on nothing of its oracle** is code without holes,
given one oracle `d` that touches no more than `D`: EC's `{ }`. -/
theorem Module.DependsOnlyOn.representable_toUnit {sig : ProcedureSignature}
    {D : Module (.arr A (.proc sig))} (h : D.DependsOnlyOn (Module.toUnit A)) (d : Module A)
    (hd : FVP.fvP d ≤ FVP.fvP D) :
    Module.Representable (T := Module A) (sig := sig) (holes := .empty) D
      (fun _ => PUnit.unit) :=
  h.representable (Module.constF d) (fun _ => Module.app'_toUnit _ _)
    ((Module.fvP_constF_le d).trans hd) trivial (fun n => nomatch n)

end Nothing

end GaudisCrypt
