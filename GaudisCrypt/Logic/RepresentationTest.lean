import GaudisCrypt.Logic.Representation
import GaudisCrypt.Logic.ModuleComp

/-!
# A module is not *equal* to one procedure with holes

`Module.RepresentedBy` (`Logic/AbstractCall.lean`) compares denotations.  The stronger statement
with equality of modules,

    ∀ O, Module.app D O = Module.proc (p.instantiate (ext O)),

fails for two functors over a first-order oracle type, both represented in the denotational
sense (`Module.representable_of_firstOrder`):

* `ce1`: a nested application `fun O => q[q[O]]`.  A call's callee body is closed
  (`StmtWithHoles.call'`), so one procedure with holes has no place for a callee that depends on
  the oracle.
* `ce2`: the identity `fun O => O`.  `p.instantiate …` has `p`'s parameter names and body shape;
  it is an arbitrary procedure `O` only up to a wrapper.

`Logic/DependsOnlyOn.lean` states the restriction to a part of the oracle with equality of
modules all the same, by comparing `D` at two oracles and not `D` with a procedure with holes.
-/

namespace GaudisCrypt.RepresentationTest

open GaudisCrypt

/-- One procedure signature: no parameter, result `Unit`. -/
abbrev sig : ProcedureSignature := ⟨[], Unit⟩

/-- One hole, of that signature: the oracle's procedure. -/
abbrev holes : HoleSigs := .cons sig .empty

def x0 : LValue sig.ret where
  globals := ∅
  locals := ∅
  setter := { set := fun _ σ => σ, set_set := fun _ _ _ => rfl }
  footprint_writes _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  footprint_reads _ _ _ h := h
def a0 : RValue sig.ParamType where
  globals := ∅
  locals := ∅
  getter := ⟨fun _ => ()⟩
  footprint _ _ _ := rfl
def r0 : RValue sig.ret where
  globals := ∅
  locals := ∅
  getter := ⟨fun _ => ()⟩
  footprint _ _ _ := rfl

/-- Two oracle procedures with different bodies. -/
def skipP : Procedure sig :=
  ({ parameterNames := [], body := .skip, return_val := r0 } : ProcedureWithHoles .empty sig)
def seqP : Procedure sig :=
  ({ parameterNames := [], body := .seq .skip .skip, return_val := r0 } :
    ProcedureWithHoles .empty sig)

/-- A procedure with one hole: it calls the hole. -/
def q : ProcedureWithHoles holes sig :=
  { parameterNames := [], body := .hole .zero x0 a0, return_val := r0 }

/-- The callee body of a call. -/
def cb : {h : HoleSigs} → StmtWithHoles h → Option (StmtWithHoles .empty)
  | _, .call' _ _ _ _ b _ _ => some b
  | _, _ => none

/-- The callee body of the callee body. -/
def cb2 {h : HoleSigs} (s : StmtWithHoles h) : Option (StmtWithHoles .empty) := (cb s).bind cb

def isSkip : {h : HoleSigs} → StmtWithHoles h → Bool
  | _, .skip => true
  | _, _ => false

/-! ### At the level of procedures -/

/-- No procedure with a hole is, filled with `O`, the procedure `O` itself (for all `O`). -/
theorem core2 (p : ProcedureWithHoles holes sig) :
    ¬ ∀ O : Procedure sig, p.instantiate O = O := by
  intro h
  have h1 := congrArg (fun P : Procedure sig => isSkip P.body) (h skipP)
  have h2 := congrArg (fun P : Procedure sig => isSkip P.body) (h seqP)
  obtain ⟨ns, hl, hn, body, rv⟩ := p
  cases body <;>
    simp [ProcedureWithHoles.instantiate, StmtWithHoles.instantiate, StmtWithHoles.call, isSkip,
      skipP, seqP] at h1 h2

/-- No procedure with a hole is, filled with `O`, the nested `q[q[O]]` (for all `O`). -/
theorem core1 (p : ProcedureWithHoles holes sig) :
    ¬ ∀ O : Procedure sig, p.instantiate O = q.instantiate (q.instantiate O) := by
  intro h
  have key : ∀ O : Procedure sig, cb2 (p.body.instantiate O) = some O.body := fun O => by
    have := congrArg (fun P : Procedure sig => cb2 P.body) (h O)
    simpa [ProcedureWithHoles.instantiate, q, StmtWithHoles.instantiate, StmtWithHoles.call, cb2,
      cb] using this
  have h1 := key skipP
  have h2 := key seqP
  obtain ⟨ns, hl, hn, body, rv⟩ := p
  cases body with
  | hole n x a =>
    cases n with
    | zero => simp [StmtWithHoles.instantiate, StmtWithHoles.call, cb2, cb, skipP] at h1
    | succ j => nomatch j
  | call' x ns' hl' hn' b r a =>
    have h12 := h1.symm.trans h2
    simp [skipP, seqP] at h12
  | «skip» => simp [StmtWithHoles.instantiate, cb2, cb] at h1
  | sample x e => simp [StmtWithHoles.instantiate, cb2, cb] at h1
  | seq s t => simp [StmtWithHoles.instantiate, cb2, cb] at h1
  | ifThenElse c s t => simp [StmtWithHoles.instantiate, cb2, cb] at h1
  | «while» c s => simp [StmtWithHoles.instantiate, cb2, cb] at h1

/-! ### At the level of modules -/

/-- The identity functor: `fun O => O`. -/
noncomputable def idF : Module.Arr (Module.Proc sig) (Module.Proc sig) :=
  (ModuleExpression.abs (.var 0)).toModule (.abs (.var 0 (by simp)))

theorem idF_app (O : Module.Proc sig) : Module.app idF O = O := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs (.var 0)).reduce O.expression).reduce =
    O.expression
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
  simp [ModuleExpression.substitute, ModuleExpression.substituteSimultaneously,
    ModuleExpression.variableSubstitution]

/-- Counterexample 2: the identity functor has no syntactic representation. -/
theorem ce2 : ¬ ∃ p : ProcedureWithHoles holes sig,
    ∀ O : Module.Proc sig, Module.app idF O = Module.proc (p.instantiate O.procedure) := by
  rintro ⟨p, h⟩
  refine core2 p fun P => ?_
  have := congrArg Module.Proc.procedure (h (Module.proc P))
  rw [idF_app] at this
  simpa using this.symm

/-- `q` as a functor module, in an expression. -/
noncomputable abbrev Q : ModuleExpression := (Module.procWithHoles q).expression

/-- The nested functor: `fun O => q[q[O]]`. -/
noncomputable def nestF : Module.Arr (Module.Proc sig) (Module.Proc sig) :=
  (ModuleExpression.abs (.app Q (.pair (.app Q (.pair (.var 0) .unit)) .unit))).toModule
    (.abs (.app (Module.typed_weaken (Module.procWithHoles q) _)
      (.pair (.app (Module.typed_weaken (Module.procWithHoles q) _)
        (.pair (.var 0 (by simp)) .unit)) .unit)))

theorem nestF_app (O : Module.Proc sig) :
    Module.app nestF O = Module.proc (q.instantiate (q.instantiate O.procedure)) := by
  apply Module.ext
  change (ModuleExpression.app (ModuleExpression.abs _).reduce O.expression).reduce =
    (ModuleExpression.proc _).reduce
  rw [ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta, ModuleExpression.reduce_proc]
  simp only [ModuleExpression.substitute, ModuleExpression.substituteSimultaneously,
    ModuleExpression.variableSubstitution, Module.substituteSimultaneously_expression]
  have hO : O.expression.reduce = .proc O.procedure := by
    rw [Module.reduce_expression, Module.procedure_spec]
  have hin : (ModuleExpression.app Q (.pair O.expression .unit)).reduce =
      .proc (q.instantiate O.procedure) :=
    Module.reduce_app_procWithHoles q _ (O.procedure : holes.Instantiation)
      (Module.reduce_pair_of .proc .unit hO (ModuleExpression.reduce_of_normal .unit))
  exact Module.reduce_app_procWithHoles q _ (q.instantiate O.procedure : holes.Instantiation)
    (Module.reduce_pair_of .proc .unit hin (ModuleExpression.reduce_of_normal .unit))

/-- Counterexample 1: the nested functor has no syntactic representation. -/
theorem ce1 : ¬ ∃ p : ProcedureWithHoles holes sig,
    ∀ O : Module.Proc sig, Module.app nestF O = Module.proc (p.instantiate O.procedure) := by
  rintro ⟨p, h⟩
  refine core1 p fun P => ?_
  have := congrArg Module.Proc.procedure (h (Module.proc P))
  rw [nestF_app] at this
  simpa using this.symm


end GaudisCrypt.RepresentationTest
