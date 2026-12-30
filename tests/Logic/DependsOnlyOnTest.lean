import GaudisCrypt.Logic.DependsOnlyOn

/-!
# Tests of `Logic/DependsOnlyOn.lean`

On the smallest setting: one signature (no parameter, result `Unit`), a procedure `q` with one
hole that calls it, an oracle of two procedures `(init, f)` and EC's list `{O.f}` as the functor
`extSnd := fun O => O.f`.

* `fun O => q[O.f]` depends only on `f` (and factors through it), `fun O => q[O.init]` does not.
* Nested applications (`fun O => q[q[O.f]]`) and a functor that returns the oracle's procedure
  (`fun O => O.f`) depend only on `f`, and are `Module.Representable` over `f` alone: the two
  shapes for which no single procedure with holes is *equal* to the module
  (`Logic/RepresentationTest.lean`).
* A witness of `Module.FactorsThrough` may touch more than the functor (`Mjunk_witness`,
  `fvP_Mjunk`): the footprint clause of `Module.FactorsThroughWithin` does not follow from that
  witness.
* Without a way back `DependsOnlyOn` does not give `FactorsThrough`: for an oracle type without
  a module (`idE_dependsOnlyOn`, `idE_not_factorsThrough`), and for an `ext` that wraps its
  argument (`id_dependsOnlyOn_wrap`, `id_not_factorsThrough_wrap`); both `ext`s touch nothing.
-/

namespace GaudisCrypt.DependsOnlyOnTest

open GaudisCrypt

/-! ## An oracle with two procedures, `(init, f)` -/

abbrev sig : ProcedureSignature := ⟨[], Unit⟩
abbrev holes : HoleSigs := .cons sig .empty

def x0 : Setter sig.ret ProgramState := { set := fun _ σ => σ, set_set := fun _ _ _ => rfl }
def a0 : Getter sig.ParamType ProgramState := ⟨fun _ => ()⟩
def r0 : Getter sig.ret ProgramState := ⟨fun _ => ()⟩

def skipP : Procedure sig :=
  ({ parameterNames := [], body := .skip, return_val := r0, globals := ∅ } : ProcedureWithHoles .empty sig)
def seqP : Procedure sig :=
  ({ parameterNames := [], body := .seq .skip .skip, return_val := r0, globals := ∅ } :
    ProcedureWithHoles .empty sig)

/-- A procedure with one hole: it calls the hole. -/
def q : ProcedureWithHoles holes sig :=
  { parameterNames := [], body := .hole .zero x0 a0, return_val := r0, globals := ∅ }

abbrev Qe : ModuleExpression := .procHoles (holes := holes) trivial q

/-- `fun X => q[e]`, for a component `e` of `X`. -/
noncomputable def callOn {A : ModuleTypeRep} (e : ModuleExpression)
    (he : e.HasType [A] (.proc sig)) : Module (.arr A (.proc sig)) :=
  (ModuleExpression.abs (.app Qe (.pair e .unit))).toModule
    (.abs (.app (.procHoles (holes := holes) trivial q) (.pair he .unit)))

theorem callOn_app {A : ModuleTypeRep} (e : ModuleExpression) (he : e.HasType [A] (.proc sig))
    (X : Module A) (P : Procedure sig) (hP : (e.substitute X.expression).reduce = .proc P) :
    Module.app' (callOn e he) X = Module.proc (q.instantiate P) := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs _).reduce X.expression).reduce =
    (ModuleExpression.proc _).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta, ModuleExpression.reduce_proc]
  have hQ : (Module.procWithHoles q).expression = Qe := ModuleExpression.reduce_of_normal .procHoles
  change (ModuleExpression.app Qe (.pair (e.substitute X.expression) .unit)).reduce = _
  rw [← hQ]
  exact Module.reduce_app_procWithHoles q _ (P : holes.Instantiation)
    (Module.reduce_pair_of .proc .unit hP (ModuleExpression.reduce_of_normal .unit))

/-- The oracle type: two procedures, `init` first, `f` second. -/
abbrev A2 : ModuleTypeRep := .prod (.proc sig) (.proc sig)

theorem hv : (ModuleExpression.var 0).HasType [A2] A2 := .var 0 (by simp)

/-- `fun O => q[O.f]`: calls `f` only. -/
noncomputable def Dsnd : Module (.arr A2 (.proc sig)) := callOn (.snd (.var 0)) (.snd hv)
/-- `fun O => q[O.init]`: calls `init`. -/
noncomputable def Dfst : Module (.arr A2 (.proc sig)) := callOn (.fst (.var 0)) (.fst hv)
/-- EC's `{O.f}`: `fun O => O.f`. -/
noncomputable def extSnd : Module (.arr A2 (.proc sig)) :=
  (ModuleExpression.abs (.snd (.var 0))).toModule (.abs (.snd hv))
/-- `fun Y => q[Y]`. -/
noncomputable def Mq : Module (.arr (.proc sig) (.proc sig)) :=
  callOn (.var 0) (.var 0 (by simp))

theorem extSnd_app (X : Module A2) : Module.app' extSnd X = Module.snd' X := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs (.snd (.var 0))).reduce X.expression).reduce =
    (ModuleExpression.snd X.expression).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  rfl

theorem Dsnd_app (X : Module A2) :
    Module.app' Dsnd X = Module.proc (q.instantiate (Module.Proc.procedure (Module.snd' X))) :=
  callOn_app _ _ X _ (Module.procedure_spec (Module.snd' X))

theorem Dfst_app (X : Module A2) :
    Module.app' Dfst X = Module.proc (q.instantiate (Module.Proc.procedure (Module.fst' X))) :=
  callOn_app _ _ X _ (Module.procedure_spec (Module.fst' X))

theorem Mq_app (Y : Module (.proc sig)) :
    Module.app' Mq Y = Module.proc (q.instantiate (Module.Proc.procedure Y)) :=
  callOn_app _ _ Y _ (by
    change Y.expression.reduce = _
    rw [Module.reduce_expression]
    exact Module.procedure_spec Y)

local notation "E" => FVP.fvpInductiveFunctionGS.evalMexpr

/-- **The functor that calls `f` only keeps the promise `{O.f}`.** -/
theorem Dsnd_factors : Dsnd.FactorsThroughWithin extSnd := by
  refine ⟨Mq, ?_, fun X => ?_⟩
  · have n1 : (ModuleExpression.abs (.app Qe (.pair (.var 0) .unit))).Normal :=
      .abs (.neutral (.appProcHoles (holes := holes) trivial (.pair (.neutral .var) .unit)
        (by simp [ModuleExpression.IsProcTuple])))
    have n2 : (ModuleExpression.abs (.app Qe (.pair (.snd (.var 0)) .unit))).Normal :=
      .abs (.neutral (.appProcHoles (holes := holes) trivial (.pair (.neutral (.snd .var)) .unit)
        (by simp [ModuleExpression.IsProcTuple])))
    change E (ModuleExpression.reduce _) ≤ E (ModuleExpression.reduce _)
    rw [ModuleExpression.reduce_of_normal n1, ModuleExpression.reduce_of_normal n2]
    exact le_of_eq rfl
  · change Module.app' Dsnd X = Module.app' (Module.comp' Mq extSnd) X
    rw [Module.app'_comp', extSnd_app, Dsnd_app, Mq_app]

def cb : {h : HoleSigs} → StmtWithHoles h → Option (StmtWithHoles .empty)
  | _, .call' _ _ _ _ b _ _ => some b
  | _, _ => none

/-- The functor that calls `f` only depends only on `f`. -/
theorem Dsnd_dependsOnlyOn : Dsnd.DependsOnlyOn extSnd := by
  intro X X' hX
  rw [extSnd_app, extSnd_app] at hX
  change Module.app' Dsnd X = Module.app' Dsnd X'
  rw [Dsnd_app, Dsnd_app, hX]

/-- The functor that calls `init` does not. -/
theorem Dfst_not_dependsOnlyOn : ¬ Dfst.DependsOnlyOn extSnd := by
  intro h
  have hX : Module.app' extSnd (Module.pair' (Module.proc skipP) (Module.proc skipP)) =
      Module.app' extSnd (Module.pair' (Module.proc seqP) (Module.proc skipP)) := by
    rw [extSnd_app, extSnd_app, Module.snd_pair', Module.snd_pair']
  have h0 : Module.app' Dfst _ = Module.app' Dfst _ := h _ _ hX
  have h1 := congrArg Module.Proc.procedure h0
  rw [Dfst_app, Dfst_app, Module.fst_pair', Module.fst_pair'] at h1
  simp only [Module.procedure_proc'] at h1
  have h2 := congrArg (fun P : Procedure sig => cb P.body) h1
  simp [ProcedureWithHoles.instantiate, q, StmtWithHoles.instantiate, StmtWithHoles.call, cb,
    skipP, seqP] at h2

/-- The way back: `fun Y => (skip, Y)`. -/
noncomputable def sSnd : Module (.arr (.proc sig) A2) :=
  (ModuleExpression.abs (.pair (.proc skipP) (.var 0))).toModule
    (.abs (.pair (.proc skipP) (.var 0 (by simp))))

theorem sSnd_app (Y : Module (.proc sig)) :
    Module.app' sSnd Y = Module.pair' (Module.proc skipP) Y := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs _).reduce Y.expression).reduce =
    (ModuleExpression.pair (ModuleExpression.proc skipP).reduce Y.expression).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta, ModuleExpression.reduce_proc]
  rfl

theorem fvP_sSnd (R : Footprint VariableAssignment) : FVP.fvP sSnd ≤ R := by
  refine (evalMexpr_toModule_le (T := .arr (.proc sig) A2) _
    (.abs (.pair (.proc skipP) (.var 0 (by simp))))).trans ?_
  change FVP.fvP_proc skipP ⊔ ⊥ ≤ R
  rw [sup_bot_eq]
  exact FVP.fvP_proc_le_of_localsOnly skipP trivial (fun _ _ => rfl) R

/-- The whole chain on the example: the promise, then today's `Representable` over `f`. -/
theorem Dsnd_representable :
    Module.Representable (T := Module A2) (sig := sig) Dsnd
      (fun O => (ModuleTypeRep.proc sig).extOf (Module.app' extSnd O)) :=
  Dsnd_dependsOnlyOn.representable sSnd
    (fun Y => by rw [extSnd_app, sSnd_app, Module.snd_pair']) (fvP_sSnd _) trivial
    (fun n => by
      cases n with
      | zero => exact ⟨fun V hV => by simp at hV, inferInstance⟩
      | succ j => nomatch j)

/-- ... nor does it factor through `f`. -/
theorem Dfst_not_factorsThroughWithin : ¬ Dfst.FactorsThroughWithin extSnd :=
  fun h => Dfst_not_dependsOnlyOn h.dependsOnlyOn

/-! ## Nested applications, and a functor that returns the oracle's procedure -/

theorem Qe_app_reduce (t : ModuleExpression) (P : Procedure sig) (h : t.reduce = .proc P) :
    (ModuleExpression.app Qe (.pair t .unit)).reduce = .proc (q.instantiate P) := by
  have hQ : (Module.procWithHoles q).expression = Qe := ModuleExpression.reduce_of_normal .procHoles
  rw [← hQ]
  exact Module.reduce_app_procWithHoles q _ (P : holes.Instantiation)
    (Module.reduce_pair_of .proc .unit h (ModuleExpression.reduce_of_normal .unit))

/-- Nested, with a restriction: `fun O => q[q[O.f]]`. -/
noncomputable def Dnest : Module (.arr A2 (.proc sig)) :=
  callOn (.app Qe (.pair (.snd (.var 0)) .unit))
    (.app (.procHoles (holes := holes) trivial q) (.pair (.snd hv) .unit))

theorem Dnest_app (X : Module A2) : Module.app' Dnest X =
    Module.proc (q.instantiate (q.instantiate (Module.Proc.procedure (Module.snd' X)))) :=
  callOn_app _ _ X _ (by
    change (ModuleExpression.app Qe (.pair (.snd X.expression) .unit)).reduce = _
    exact Qe_app_reduce _ _ (Module.procedure_spec (Module.snd' X)))

theorem Dnest_dependsOnlyOn : Dnest.DependsOnlyOn extSnd := by
  intro X X' hX
  rw [extSnd_app, extSnd_app] at hX
  change Module.app' Dnest X = Module.app' Dnest X'
  rw [Dnest_app, Dnest_app, hX]

/-- The functor that returns the oracle's procedure itself: `fun O => O.f`. -/
theorem extSnd_dependsOnlyOn : extSnd.DependsOnlyOn extSnd := fun _ _ hX => hX

theorem hne1 {sig' : ProcedureSignature}
    (n : HoleIndex ((ModuleTypeRep.proc sig).holesApp .empty) sig') :
    (∀ V ∈ sig'.params, Nonempty V) ∧ Nonempty sig'.ret := by
  cases n with
  | zero => exact ⟨fun V hV => by simp at hV, inferInstance⟩
  | succ j => nomatch j

/-- Both are `Representable` (today's notion) over `f` alone. -/
theorem Dnest_representable :
    Module.Representable (T := Module A2) (sig := sig) Dnest
      (fun O => (ModuleTypeRep.proc sig).extOf (Module.app' extSnd O)) :=
  Dnest_dependsOnlyOn.representable sSnd
    (fun Y => by rw [extSnd_app, sSnd_app, Module.snd_pair']) (fvP_sSnd _) trivial hne1

theorem extSnd_representable :
    Module.Representable (T := Module A2) (sig := sig) extSnd
      (fun O => (ModuleTypeRep.proc sig).extOf (Module.app' extSnd O)) :=
  extSnd_dependsOnlyOn.representable sSnd
    (fun Y => by rw [extSnd_app, sSnd_app, Module.snd_pair']) (fvP_sSnd _) trivial hne1

/-! ## A witness with a footprint of its own

`Module.Equiv` does not keep the footprint: a witness of `Module.FactorsThroughWithin` may hand on a
procedure that is never called. -/

abbrev holes2 : HoleSigs := .cons sig (.cons sig .empty)

/-- A procedure with two holes that calls the first only. -/
def q2 : ProcedureWithHoles holes2 sig :=
  { parameterNames := [], body := .hole .zero x0 a0, return_val := r0, globals := ∅ }

/-- `fun Y => q2[Y, junk]`: `junk` is handed over and never called. -/
noncomputable def Mjunk (junk : Procedure sig) : Module (.arr (.proc sig) (.proc sig)) :=
  (ModuleExpression.abs (.app (.procHoles (holes := holes2) trivial q2)
      (.pair (.var 0) (.pair (.proc junk) .unit)))).toModule
    (.abs (.app (.procHoles (holes := holes2) trivial q2)
      (.pair (.var 0 (by simp)) (.pair (.proc junk) .unit))))

theorem Mjunk_app (junk : Procedure sig) (Y : Module (.proc sig)) :
    Module.app' (Mjunk junk) Y =
      Module.proc (q2.instantiate ((Module.Proc.procedure Y, junk) : holes2.Instantiation)) := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs _).reduce Y.expression).reduce =
    (ModuleExpression.proc _).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta, ModuleExpression.reduce_proc]
  have hQ : (Module.procWithHoles q2).expression =
      ModuleExpression.procHoles (holes := holes2) trivial q2 :=
    ModuleExpression.reduce_of_normal .procHoles
  change (ModuleExpression.app (.procHoles (holes := holes2) trivial q2)
    (.pair Y.expression (.pair (.proc junk) .unit))).reduce = _
  rw [← hQ]
  refine Module.reduce_app_procWithHoles q2 _
    ((Module.Proc.procedure Y, junk) : holes2.Instantiation)
    (Module.reduce_pair_of .proc (.pair .proc .unit) ?_
      (ModuleExpression.reduce_of_normal (.pair .proc .unit)))
  rw [Module.reduce_expression]
  exact Module.procedure_spec Y

/-- The procedure handed to the second hole does not show in the result. -/
theorem q2_instantiate (P junk junk' : Procedure sig) :
    q2.instantiate ((P, junk) : holes2.Instantiation) =
      q2.instantiate ((P, junk') : holes2.Instantiation) := rfl

/-- **Any `junk` gives a witness** for `D := fun Y => q2[Y, skip]` (through the whole oracle). -/
theorem Mjunk_witness (junk : Procedure sig) :
    Module.Equiv (.arr (.proc sig) (.proc sig)) (Mjunk skipP)
      (Module.comp' (Mjunk junk) (Module.idF (.proc sig))) := by
  intro Y
  change Module.app' (Mjunk skipP) Y = Module.app' (Module.comp' (Mjunk junk) (Module.idF _)) Y
  rw [Module.app'_comp', Module.app'_idF, Mjunk_app, Mjunk_app, q2_instantiate _ skipP junk]

/-- **and that witness's footprint has `junk`'s in it.** -/
theorem fvP_Mjunk (junk : Procedure sig) :
    FVP.fvP (Mjunk junk) = FVP.fvP_proc q2 ⊔ FVP.fvP_proc junk := by
  have n : (ModuleExpression.abs (.app (.procHoles (holes := holes2) trivial q2)
      (.pair (.var 0) (.pair (.proc junk) .unit)))).Normal :=
    .abs (.neutral (.appProcHoles (holes := holes2) trivial
      (.pair (.neutral .var) (.pair .proc .unit)) (by simp [ModuleExpression.IsProcTuple])))
  change FVP.fvpInductiveFunctionGS.evalMexpr (ModuleExpression.reduce _) = _
  rw [ModuleExpression.reduce_of_normal n]
  change FVP.fvP_proc q2 ⊔ (⊥ ⊔ (FVP.fvP_proc junk ⊔ ⊥)) = _
  simp

/-! ## Without a way back, `DependsOnlyOn` does not give `FactorsThroughWithin`

### No oracle at all -/

/-- A signature whose result type is empty: no procedure has it. -/
abbrev sigE : ProcedureSignature := ⟨[], Empty⟩

theorem noModule (X : Module (.proc sigE)) : False :=
  ((Module.Proc.procedure X).return_val.get ⟨VariableAssignment.init, VariableAssignment.init⟩).elim

/-- `fun X => ()`: keep nothing. -/
noncomputable def extNone : Module (.arr (.proc sigE) .unit) :=
  (ModuleExpression.abs .unit).toModule (.abs .unit)

theorem idE_dependsOnlyOn : (Module.idF (.proc sigE)).DependsOnlyOn extNone :=
  fun X _ _ => (noModule X).elim

theorem idE_not_factorsThrough : ¬ (Module.idF (.proc sigE)).FactorsThrough extNone :=
  fun ⟨M, _⟩ => noModule (Module.app' M Module.unit)

/-! ### An `ext` no module can undo: `fun X => q[X]` -/

open ModuleExpression

def isSkip : {h : HoleSigs} → StmtWithHoles h → Bool
  | _, .skip => true
  | _, _ => false

theorem isSkip_instantiate {h : HoleSigs} (s : StmtWithHoles h) (i : h.Instantiation) :
    isSkip (s.instantiate i) = isSkip s := by
  cases s <;> rfl

/-- The callee of a call: its signature, parameter names, body and return value. -/
def calleeOf : {h : HoleSigs} → StmtWithHoles h →
    Option (Σ s : ProcedureSignature, List String × Stmt × Getter s.ret ProgramState)
  | _, .call' (sig := s) _ ns _ _ b r _ => some ⟨s, ns, b, r⟩
  | _, _ => none

/-- `q[P]` has `P` in it: the wrapping is injective. -/
theorem q_instantiate_inj (P P' : Procedure sig) (h : q.instantiate P = q.instantiate P') :
    P = P' := by
  have h1 := congrArg (fun R : Procedure sig => calleeOf R.body) h
  have h2 := congrArg ProcedureWithHoles.globals h
  obtain ⟨n, l, d, b, r, G, hb, hr⟩ := P
  obtain ⟨n', l', d', b', r', G', hb', hr'⟩ := P'
  simp [ProcedureWithHoles.instantiate, q, StmtWithHoles.instantiate, StmtWithHoles.call,
    calleeOf] at h1
  simp [ProcedureWithHoles.instantiate, q, HoleSigs.Instantiation.unionGlobals,
    StmtWithHoles.holeGlobals] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h1
  subst h2
  rfl

/-- The identity depends only on the wrapped oracle `q[X]` (which determines `X`). -/
theorem id_dependsOnlyOn_wrap : (Module.idF (.proc sig)).DependsOnlyOn Mq := by
  intro Y Y' h
  rw [Mq_app, Mq_app] at h
  have h1 := congrArg Module.Proc.procedure h
  simp only [Module.procedure_proc'] at h1
  have h2 := q_instantiate_inj _ _ h1
  change Module.app' (Module.idF _) Y = Module.app' (Module.idF _) Y'
  rw [Module.app'_idF, Module.app'_idF]
  apply Module.ext
  rw [Module.procedure_spec Y, Module.procedure_spec Y', h2]

theorem tuple_isProcTuple : ∀ (holes : HoleSigs) {a : ModuleExpression},
    a.HasType [] holes.toModuleTypeRepTuple → a.NormalClosed → a.IsProcTuple
  | .empty, a, ht, hn => by
    have ht' : a.HasType [] .unit := ht
    cases hn with
    | unit => trivial
    | «proc» => cases ht'
    | procHoles => cases ht'
    | abs _ => cases ht'
    | varset => cases ht'
    | pair _ _ => cases ht'
  | .cons s rest, a, ht, hn => by
    have ht' : a.HasType [] (.prod (.proc s) rest.toModuleTypeRepTuple) := ht
    cases hn with
    | pair ha hb =>
      cases ht' with
      | pair hta htb =>
        obtain ⟨p, rfl⟩ := proc_type_is_proc hta ha
        have hb' := tuple_isProcTuple rest htb hb
        simpa [ModuleExpression.IsProcTuple] using hb'
    | «proc» => cases ht'
    | procHoles => cases ht'
    | abs _ => cases ht'
    | unit => cases ht'
    | varset => cases ht'

/-- A procedure with holes applied to a closed argument is that procedure, instantiated. -/
theorem procHoles_app_reduce {holes : HoleSigs} {sig' : ProcedureSignature} (ne : holes.NonEmpty)
    (p : ProcedureWithHoles holes sig') {T : ModuleExpression}
    (hT : T.HasType [] holes.toModuleTypeRepTuple) :
    ∃ inst : holes.Instantiation,
      (ModuleExpression.app (.procHoles ne p) T).reduce = .proc (p.instantiate inst) := by
  obtain ⟨inst, hinst⟩ := exists_toModuleExpr (reduce_hasType hT)
    (tuple_isProcTuple holes (reduce_hasType hT) (reduce_normalClosed hT))
  refine ⟨inst, ?_⟩
  rw [← reduce_app_right, hinst, reduce_step (.delta ne p inst), reduce_proc]

theorem foProj_var {e : ModuleExpression} (hp : e.FOProj) :
    ∀ {T : ModuleTypeRep}, e.HasType [.proc sig] T → e = .var 0 ∧ T = .proc sig := by
  induction hp with
  | «var» n =>
    intro T h
    obtain ⟨hn, rfl⟩ := h.var_inv
    have : n = 0 := by simpa using hn
    subst this
    exact ⟨rfl, rfl⟩
  | fst _ ih =>
    intro T h
    obtain ⟨B, h'⟩ := h.fst_inv
    exact absurd (ih h').2 (by simp)
  | snd _ ih =>
    intro T h
    obtain ⟨B, h'⟩ := h.snd_inv
    exact absurd (ih h').2 (by simp)

/-- A functor from one procedure to one procedure is constant, the identity, or one fixed
procedure with holes, instantiated. -/
theorem M_cases (M : Module (.arr (.proc sig) (.proc sig))) :
    (∃ c : Procedure sig, ∀ Z, Module.app' M Z = Module.proc c) ∨
    (∀ Z, Module.app' M Z = Z) ∨
    (∃ (holes : HoleSigs) (p : ProcedureWithHoles holes sig), ∀ Z,
      ∃ inst : holes.Instantiation, Module.app' M Z = Module.proc (p.instantiate inst)) := by
  rcases Module.expression_shape (T := .proc sig) trivial M with
    ⟨holes, ne, p, he⟩ | ⟨b, he, hb, hty⟩
  · exfalso
    have ht := M.typed
    rw [he] at ht
    have hinv := ht.procHoles_inv
    injection hinv with h1 _
    cases holes with
    | empty => exact ne
    | cons s r => simp [HoleSigs.toModuleTypeRepTuple] at h1
  · have happ : ∀ Z : Module (.proc sig),
        (Module.app' M Z).expression = (b.substitute Z.expression).reduce := fun Z => by
      change (ModuleExpression.app M.expression Z.expression).reduce = _
      rw [he, reduce_beta]
    cases hb with
    | «proc» p =>
      have hs := hty.proc_inv
      injection hs with hs
      subst hs
      exact .inl ⟨p, fun Z => Module.ext (by rw [happ]; rfl)⟩
    | unit => exact absurd hty.unit_inv (by simp)
    | varset => exact absurd hty.varset_inv (by simp)
    | pair _ _ =>
      obtain ⟨_, _, h, _, _⟩ := hty.pair_inv
      cases h
    | proj hp =>
      obtain ⟨rfl, -⟩ := foProj_var hp hty
      refine .inr (.inl fun Z => Module.ext ?_)
      rw [happ]
      exact Module.reduce_expression Z
    | appProcHoles ne p harg hnot =>
      obtain ⟨A', hf, ha⟩ := hty.app_inv
      have hinv := hf.procHoles_inv
      injection hinv with hA hs
      injection hs with hs
      subst hs
      subst hA
      refine .inr (.inr ⟨_, p, fun Z => ?_⟩)
      obtain ⟨inst, hinst⟩ := procHoles_app_reduce ne p (ha.substitute Z.typed)
      exact ⟨inst, Module.ext (by rw [happ]; exact hinst.trans (reduce_proc _).symm)⟩

/-- **No functor undoes the wrapping**: the identity does not factor through `fun X => q[X]`. -/
theorem id_not_factorsThrough_wrap : ¬ (Module.idF (.proc sig)).FactorsThrough Mq := by
  rintro ⟨M, h⟩
  have key : ∀ P : Procedure sig,
      Module.app' M (Module.proc (q.instantiate P)) = Module.proc P := fun P => by
    have e : Module.app' (Module.idF _) (Module.proc P) =
        Module.app' (Module.comp' M Mq) (Module.proc P) := h (Module.proc P)
    rw [Module.app'_idF, Module.app'_comp', Mq_app, Module.procedure_proc'] at e
    exact e.symm
  rcases M_cases M with ⟨c, hc⟩ | hid | ⟨holes, p, hp⟩
  · have h1 := (hc _).symm.trans (key skipP)
    have h2 := (hc _).symm.trans (key seqP)
    have h3 := congrArg Module.Proc.procedure (h1.symm.trans h2)
    simp only [Module.procedure_proc'] at h3
    have h4 := congrArg (fun R : Procedure sig => isSkip R.body) h3
    simp [skipP, seqP, isSkip] at h4
  · have h1 := congrArg Module.Proc.procedure ((hid _).symm.trans (key skipP))
    simp only [Module.procedure_proc'] at h1
    have h2 := congrArg (fun R : Procedure sig => isSkip R.body) h1
    simp [ProcedureWithHoles.instantiate, q, StmtWithHoles.instantiate, StmtWithHoles.call, skipP,
      isSkip] at h2
  · obtain ⟨i1, h1⟩ := hp (Module.proc (q.instantiate skipP))
    obtain ⟨i2, h2⟩ := hp (Module.proc (q.instantiate seqP))
    have e1 := congrArg Module.Proc.procedure (h1.symm.trans (key skipP))
    have e2 := congrArg Module.Proc.procedure (h2.symm.trans (key seqP))
    simp only [Module.procedure_proc'] at e1 e2
    have f1 := congrArg (fun R : Procedure sig => isSkip R.body) e1
    have f2 := congrArg (fun R : Procedure sig => isSkip R.body) e2
    simp only [ProcedureWithHoles.instantiate, isSkip_instantiate] at f1 f2
    rw [f1] at f2
    simp [skipP, seqP, isSkip] at f2

/-! ### Both have an `ext` that touches nothing -/

theorem fvP_q : FVP.fvP_proc q = ⊥ :=
  le_bot_iff.mp (FVP.fvP_proc_le_of_localsOnly q
    (show StmtWithHoles.LocalsOnly (.hole .zero x0 a0) from
      ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩) (fun _ _ => rfl) ⊥)

/-- The wrapping `fun X => q[X]` touches nothing. -/
theorem fvP_Mq : FVP.fvP Mq = ⊥ := by
  have n : (ModuleExpression.abs (.app Qe (.pair (.var 0) .unit))).Normal :=
    .abs (.neutral (.appProcHoles (holes := holes) trivial (.pair (.neutral .var) .unit)
      (by simp [ModuleExpression.IsProcTuple])))
  change FVP.fvpInductiveFunctionGS.evalMexpr (ModuleExpression.reduce _) = ⊥
  rw [ModuleExpression.reduce_of_normal n]
  change FVP.fvP_proc q ⊔ (⊥ ⊔ ⊥) = ⊥
  rw [fvP_q]
  simp

/-- "Keep nothing" touches nothing. -/
theorem fvP_extNone : FVP.fvP extNone = ⊥ := by
  change FVP.fvpInductiveFunctionGS.evalMexpr (ModuleExpression.reduce _) = ⊥
  rw [ModuleExpression.reduce_of_normal (.abs .unit)]
  rfl

end GaudisCrypt.DependsOnlyOnTest
