import Lean
import Lean.Elab.Term
import Mathlib.Data.Fintype.Basic
import GaudisCrypt.Language.Semantics
import GaudisCrypt.Language.Footprint
import GaudisCrypt.Language.Variables

namespace GaudisCrypt

open GaudisCrypt
open GaudisCrypt

structure ProcedureSignature where
  params : List Type
  ret : Type

def ProcedureSignature.ParamType (sig : ProcedureSignature) := typeListToTuple sig.params

/-- A sequence of procedure signatures, describing the holes of a program.

A **cons** list, head first: `.cons X (.cons Y .empty)` is the context of a body that calls `X`
and then `Y`.  Everything indexed by it agrees on that order — `HoleIndex.zero` is the head,
`HoleSigs.Instantiation` is the tuple with the head's procedure first, `toList`,
`toModuleTypeRepTuple` and `toModuleExpr` all put the head first, and the `uses (…)` display lists
it first.  So "hole 0" means one thing throughout: the first hole the body declares. -/
inductive HoleSigs where
  | empty : HoleSigs
  | cons  : ProcedureSignature → HoleSigs → HoleSigs

def HoleSigs.length : HoleSigs → Nat
  | .empty     => 0
  | .cons _ h => h.length.succ

def HoleSigs.NonEmpty : HoleSigs → Prop
| .empty => False
| _ => True

def HoleSigs.toList : HoleSigs → List ProcedureSignature
  | .empty      => []
  | .cons sig h => sig :: HoleSigs.toList h

inductive HoleIndex : HoleSigs → ProcedureSignature → Type _ where
  | zero {a} {Γ : HoleSigs} : HoleIndex (.cons a Γ) a
  | succ {a b} : HoleIndex Γ a → HoleIndex (.cons b Γ) a
  deriving DecidableEq

def HoleIndex.toFin {holes sig} : HoleIndex holes sig → Fin holes.length
  | .zero =>
      ⟨0, by simp [HoleSigs.length]⟩
  | .succ i =>
      let j : Fin _ := HoleIndex.toFin (holes := _) (sig := _) i
      ⟨j.val.succ, Nat.succ_lt_succ j.isLt⟩

theorem HoleIndex.toFin_inj {holes sig} :
    ∀ (i1 i2 : HoleIndex holes sig), i1.toFin = i2.toFin → i1 = i2
  | .zero,    .zero,    _ => rfl
  | .zero,    .succ i2, h => by
      have : (0 : Nat) = Nat.succ (i2.toFin.val) := by
        simpa [HoleIndex.toFin] using congrArg Fin.val h
      exact (Nat.succ_ne_zero _ this.symm).elim
  | .succ i1, .zero,    h => by
      have : Nat.succ (i1.toFin.val) = 0 := by
        simpa [HoleIndex.toFin] using congrArg Fin.val h
      exact (Nat.succ_ne_zero _ this).elim
  | .succ i1, .succ i2, h => by
      have hv : Nat.succ (i1.toFin.val) = Nat.succ (i2.toFin.val) := by
        simpa [HoleIndex.toFin] using congrArg Fin.val h
      have hv' : i1.toFin.val = i2.toFin.val := Nat.succ.inj hv
      have ht : i1.toFin = i2.toFin := Fin.ext hv'
      exact congrArg HoleIndex.succ (HoleIndex.toFin_inj i1 i2 ht)

noncomputable instance {holes sig} : Fintype (HoleIndex holes sig) := by
  refine Fintype.ofInjective (HoleIndex.toFin (holes := holes) (sig := sig))
    (by
      intro i1 i2 h
      exact HoleIndex.toFin_inj (holes := holes) (sig := sig) i1 i2 h)

abbrev Var a := Lens a VariableAssignment
abbrev Expr a := Getter a VariableAssignment

/-- Syntactic program (with arbitrary Lean terms as expressions).  Every statement runs on a
`ProgramState`: the globals, and the locals of the running procedure (its parameters among
them). -/
inductive StmtWithHoles : HoleSigs → Type _ where
  | skip : StmtWithHoles h
  | sample {a : Type} : Setter a ProgramState → Getter (SubProbability a) ProgramState →
      StmtWithHoles h
  | call' {sig : ProcedureSignature} :
      -- We have to spell out all parts of the procedure, unfortunately
      -- (Lean forbids the mutual induction with `Procedure`)
      Setter sig.ret ProgramState
        → (parameterNames : List String) → parameterNames.length = sig.params.length
        → parameterNames.Nodup
        → StmtWithHoles .empty                    -- callee body
        → Getter sig.ret ProgramState             -- callee return value
        → Getter sig.ParamType ProgramState       -- arguments, read in the caller's state
        → StmtWithHoles h
  | hole {sig} (n : HoleIndex h sig) : Setter sig.ret ProgramState →
      Getter sig.ParamType ProgramState → StmtWithHoles h
  | seq : StmtWithHoles h → StmtWithHoles h → StmtWithHoles h                   -- c1; c2
  | ifThenElse : Getter Bool ProgramState → StmtWithHoles h → StmtWithHoles h → StmtWithHoles h
  | while : Getter Bool ProgramState → StmtWithHoles h → StmtWithHoles h          -- while b do c

def Stmt := StmtWithHoles .empty

/-- A structural size measure used to justify termination of `programDenotation`.
    The auto-generated `sizeOf` for `StmtWithHoles` is trivially `0` (the inductive
    lives in a higher universe because its constructors quantify over `a : Type`), so
    we define our own. -/
def StmtWithHoles.depth {h} : StmtWithHoles h → Nat
  | .skip           => 0
  | .sample _ _     => 0
  | .hole _ _ _     => 0
  | .call' _ _ _ _ body _ _ => body.depth + 1
  | .seq p q        => max p.depth q.depth + 1
  | .ifThenElse _ p q => max p.depth q.depth + 1
  | .while _ p      => p.depth + 1

/-! ## Code that touches the globals only through a lens -/

section Within

universe u

variable {Ω : Type u}

/-- A read that depends on the globals only through `X`. -/
def Getter.Within (X : Lens Ω VariableAssignment) {α : Type} (e : Getter α ProgramState) : Prop :=
  ∀ g σ, X.get g = X.get σ.globals → e.get ⟨g, σ.locals⟩ = e.get σ

/-- A write that changes the globals only through `X`, as a function of the locals and `X`. -/
def Setter.Within (X : Lens Ω VariableAssignment) {α : Type} (x : Setter α ProgramState) : Prop :=
  ∀ v g σ, X.get g = X.get σ.globals →
    x.set v ⟨g, σ.locals⟩ = ⟨X.set (X.get (x.set v σ).globals) g, (x.set v σ).locals⟩

/-- Every read and write of the statement, its callees' included, touches the globals only
through `X`.  A hole contributes its result write and its arguments only: what the procedure
filling it touches is that procedure's business. -/
def StmtWithHoles.Within (X : Lens Ω VariableAssignment) {h : HoleSigs} :
    StmtWithHoles h → Prop
  | .skip => True
  | .sample x e => x.Within X ∧ e.Within X
  | .call' x _ _ _ b r p => x.Within X ∧ b.Within X ∧ r.Within X ∧ p.Within X
  | .hole _ x p => x.Within X ∧ p.Within X
  | .seq s t => s.Within X ∧ t.Within X
  | .ifThenElse c t e => c.Within X ∧ t.Within X ∧ e.Within X
  | .while c t => c.Within X ∧ t.Within X

end Within

section WithinMono

variable {G G' : Set VariableName}

/-- A read within the variables `G` is within any larger set. -/
theorem Getter.Within.mono {α : Type} {e : Getter α ProgramState}
    (he : e.Within (varsetLens G)) (hG : G ⊆ G') : e.Within (varsetLens G') := by
  intro g σ h
  have h' := varsetLens_get_eq_iff.1 h
  exact he g σ (varsetLens_get_eq_iff.2 fun v hv => h' v (hG hv))

/-- A write within the variables `G` is within any larger set. -/
theorem Setter.Within.mono {α : Type} {x : Setter α ProgramState}
    (hx : x.Within (varsetLens G)) (hG : G ⊆ G') : x.Within (varsetLens G') := by
  classical
  intro v g σ h
  have h' := varsetLens_get_eq_iff.1 h
  rw [hx v g σ (varsetLens_get_eq_iff.2 fun w hw => h' w (hG hw))]
  have h0 := congrArg (fun s : ProgramState => s.globals) (hx v σ.globals σ rfl)
  congr 1
  funext w
  simp only [varsetLens_set_apply]
  by_cases hw : w ∈ G
  · simp only [hw, hG hw, dite_true]; rfl
  · by_cases hw' : w ∈ G'
    · have hw0 := congrFun h0 w
      simp only [varsetLens_set_apply, hw, dite_false] at hw0
      simp only [hw, hw', dite_true, dite_false]
      exact (h' w hw').trans hw0.symm
    · simp only [hw, hw', dite_false]

/-- A statement within the variables `G` is within any larger set. -/
theorem StmtWithHoles.Within.mono {h : HoleSigs} (hG : G ⊆ G') :
    ∀ s : StmtWithHoles h, s.Within (varsetLens G) → s.Within (varsetLens G')
  | .skip, _ => trivial
  | .sample _ _, hs => by
      obtain ⟨hx, he⟩ := (show _ ∧ _ from hs)
      exact show _ ∧ _ from ⟨hx.mono hG, he.mono hG⟩
  | .call' _ _ _ _ b _ _, hs => by
      obtain ⟨hx, hb, hr, hp⟩ := (show _ ∧ _ ∧ _ ∧ _ from hs)
      exact show _ ∧ _ ∧ _ ∧ _ from
        ⟨hx.mono hG, StmtWithHoles.Within.mono hG b hb, hr.mono hG, hp.mono hG⟩
  | .hole _ _ _, hs => by
      obtain ⟨hx, hp⟩ := (show _ ∧ _ from hs)
      exact show _ ∧ _ from ⟨hx.mono hG, hp.mono hG⟩
  | .seq s t, hs => by
      obtain ⟨h1, h2⟩ := (show _ ∧ _ from hs)
      exact show _ ∧ _ from
        ⟨StmtWithHoles.Within.mono hG s h1, StmtWithHoles.Within.mono hG t h2⟩
  | .ifThenElse _ s t, hs => by
      obtain ⟨hc, h1, h2⟩ := (show _ ∧ _ ∧ _ from hs)
      exact show _ ∧ _ ∧ _ from
        ⟨hc.mono hG, StmtWithHoles.Within.mono hG s h1, StmtWithHoles.Within.mono hG t h2⟩
  | .while _ s, hs => by
      obtain ⟨hc, h1⟩ := (show _ ∧ _ from hs)
      exact show _ ∧ _ from ⟨hc.mono hG, StmtWithHoles.Within.mono hG s h1⟩
termination_by s => s.depth
decreasing_by all_goals simp [StmtWithHoles.depth]; try omega

end WithinMono

/-- Proves the conditions `body_within`/`return_val_within` of a `ProcedureWithHoles` written
out, as their default.  The rules are added where the tactics they need are
(`Logic/ConcreteFootprint.lean`). -/
syntax (name := procedureWithin) "procedure_within" : tactic

/-- A procedure: its body and return value run on a `ProgramState`, and on a call the arguments
are written into the local slots named `parameterNames` (with the types `sig.params`), see
`ProcedureWithHoles.initLocals`.

`globals` is a set of global variables that the body (callees included, holes excluded) and the
return value touch the globals only through: `body_within`, `return_val_within`.  Any superset
of what the code touches will do; the `proc` syntax takes the variables the code mentions, and
the `globals` of the procedures it calls. -/
structure ProcedureWithHoles (holeSigs : HoleSigs) (sig : ProcedureSignature) where
  parameterNames : List String
  parameterNames_length : parameterNames.length = sig.params.length := by rfl
  parameterNames_nodup : parameterNames.Nodup := by decide
  body : StmtWithHoles holeSigs
  return_val : Getter sig.ret ProgramState
  globals : Finset VariableName
  body_within : body.Within (varsetLens ↑globals) := by procedure_within
  return_val_within : return_val.Within (varsetLens ↑globals) := by procedure_within

def Procedure sig := ProcedureWithHoles .empty sig

/-- Two procedures are equal if their parameter names, bodies, return values and `globals` are
(the rest are proofs). -/
theorem ProcedureWithHoles.ext_of {h : HoleSigs} {sig : ProcedureSignature}
    {p q : ProcedureWithHoles h sig} (hn : p.parameterNames = q.parameterNames)
    (hb : p.body = q.body) (hr : p.return_val = q.return_val) (hg : p.globals = q.globals) :
    p = q := by
  cases p; cases q
  cases hn; cases hb; cases hr; cases hg
  rfl

/-- The signature of a procedure-with-holes as a *term* — `sig` is otherwise only reachable as
an implicit argument of the type, which makes it awkward to name in generated code. -/
abbrev ProcedureWithHoles.signature {holes sig}
    (_p : ProcedureWithHoles holes sig) : ProcedureSignature := sig

/-- The locals a call of `p` with arguments `args` starts with: the arguments in the parameter
slots, everything else at `VariableAssignment.init`. -/
noncomputable def ProcedureWithHoles.initLocals {holes sig} (p : ProcedureWithHoles holes sig)
    (args : sig.ParamType) : VariableAssignment :=
  VariableAssignment.setParams p.parameterNames sig.params p.parameterNames_length args
    VariableAssignment.init

@[match_pattern]
def StmtWithHoles.call {sig} (x : Setter sig.ret ProgramState) (proc : Procedure sig)
      (params : Getter sig.ParamType ProgramState) : StmtWithHoles h :=
  StmtWithHoles.call' x proc.parameterNames proc.parameterNames_length proc.parameterNames_nodup
    proc.body proc.return_val params

noncomputable
def StmtWithHoles.assign
  (x : Setter a ProgramState) (e : Getter a ProgramState) : StmtWithHoles h :=
  StmtWithHoles.sample x ⟨fun st => pure (e.get st)⟩

open Classical in
/-- The setter that puts the local variables with a name in `S` (of every type) back to
`VariableAssignment.init`, the value every local has when a procedure starts, and leaves every
other one alone; the value written, `()`, is ignored.  The values put back form a
`VariableAssignment`, which lives in `Type 1`, so they cannot themselves be the value of an
`assign`; `assign (resetSetter S) ⟨fun _ => ()⟩` is the reset, `reset_vars S;` in the surface
syntax.  Flattening (`Logic/Inline.lean`)
emits it for the frame of the callee it inlines. -/
noncomputable
def resetSetter (S : Set String) : Setter Unit ProgramState where
  set _ σ := ⟨σ.globals, fun v => if v.name ∈ S then VariableAssignment.init v else σ.locals v⟩
  set_set σ _ _ := by
    congr 1
    funext v
    by_cases h : v.name ∈ S <;> simp [h]

def Stmt.call {sig} (x : Setter sig.ret ProgramState) (proc : Procedure sig)
      (params : Getter sig.ParamType ProgramState) : Stmt
     := StmtWithHoles.call x proc params

/-! ## Proving `Within`, rule by rule

The rules `procedure_within` applies (`Syntax/ProgramSyntax.lean`): one per statement former,
the procedures called (their `globals` must be among the variables), and the l-values (local
variables, global variables in the set, pairs of them). -/

section WithinRules

universe u

variable {Ω : Type u} {X : Lens Ω VariableAssignment} {h : HoleSigs}

theorem StmtWithHoles.within_skip : (StmtWithHoles.skip : StmtWithHoles h).Within X := trivial

theorem StmtWithHoles.within_sample {a : Type} {x : Setter a ProgramState}
    {e : Getter (SubProbability a) ProgramState} (hx : x.Within X) (he : e.Within X) :
    (StmtWithHoles.sample x e : StmtWithHoles h).Within X := ⟨hx, he⟩

theorem StmtWithHoles.within_assign {a : Type} {x : Setter a ProgramState}
    {e : Getter a ProgramState} (hx : x.Within X) (he : e.Within X) :
    (StmtWithHoles.assign x e : StmtWithHoles h).Within X :=
  ⟨hx, fun g σ hg => show pure (e.get _) = pure (e.get _) by rw [he g σ hg]⟩

theorem StmtWithHoles.within_call' {sig : ProcedureSignature} {x : Setter sig.ret ProgramState}
    {ns : List String} {hl : ns.length = sig.params.length} {hn : ns.Nodup} {b : Stmt}
    {r : Getter sig.ret ProgramState} {p : Getter sig.ParamType ProgramState}
    (hx : x.Within X) (hb : b.Within X) (hr : r.Within X) (hp : p.Within X) :
    (StmtWithHoles.call' x ns hl hn b r p : StmtWithHoles h).Within X := ⟨hx, hb, hr, hp⟩

theorem StmtWithHoles.within_call {sig : ProcedureSignature} {x : Setter sig.ret ProgramState}
    {C : Procedure sig} {p : Getter sig.ParamType ProgramState}
    (hx : x.Within X) (hb : C.body.Within X) (hr : C.return_val.Within X) (hp : p.Within X) :
    (StmtWithHoles.call x C p : StmtWithHoles h).Within X := ⟨hx, hb, hr, hp⟩

theorem StmtWithHoles.within_hole {sig : ProcedureSignature} {n : HoleIndex h sig}
    {x : Setter sig.ret ProgramState} {p : Getter sig.ParamType ProgramState}
    (hx : x.Within X) (hp : p.Within X) : (StmtWithHoles.hole n x p).Within X := ⟨hx, hp⟩

theorem StmtWithHoles.within_seq {s t : StmtWithHoles h} (hs : s.Within X) (ht : t.Within X) :
    (StmtWithHoles.seq s t).Within X := ⟨hs, ht⟩

theorem StmtWithHoles.within_ifThenElse {c : Getter Bool ProgramState} {s t : StmtWithHoles h}
    (hc : c.Within X) (hs : s.Within X) (ht : t.Within X) :
    (StmtWithHoles.ifThenElse c s t).Within X := ⟨hc, hs, ht⟩

theorem StmtWithHoles.within_while {c : Getter Bool ProgramState} {s : StmtWithHoles h}
    (hc : c.Within X) (hs : s.Within X) : (StmtWithHoles.while c s).Within X := ⟨hc, hs⟩

/-- The body of a procedure is within any set of variables containing its `globals`. -/
theorem ProcedureWithHoles.body_within_of_subset {sig : ProcedureSignature}
    (C : ProcedureWithHoles h sig) {G : Set VariableName} (hG : ↑C.globals ⊆ G) :
    C.body.Within (varsetLens G) :=
  C.body_within.mono hG

/-- The return value of a procedure is within any set of variables containing its `globals`. -/
theorem ProcedureWithHoles.return_val_within_of_subset {sig : ProcedureSignature}
    (C : ProcedureWithHoles h sig) {G : Set VariableName} (hG : ↑C.globals ⊆ G) :
    C.return_val.Within (varsetLens G) :=
  C.return_val_within.mono hG

theorem Setter.within_throwaway {a : Type} :
    (Setter.throwaway : Setter a ProgramState).Within X := by
  intro _ g σ hg
  change (⟨g, σ.locals⟩ : ProgramState) = ⟨X.set (X.get σ.globals) g, σ.locals⟩
  rw [← hg, X.get_set]

theorem Setter.within_resetSetter (S : Set String) : (resetSetter S).Within X := by
  intro _ g σ hg
  change (⟨g, _⟩ : ProgramState) = ⟨X.set (X.get σ.globals) g, _⟩
  rw [← hg, X.get_set]
  rfl

/-- A lens on the program state that reads and writes the globals only through `X`. -/
def Lens.Within {a : Type} (L : Lens a ProgramState) (X : Lens Ω VariableAssignment) : Prop :=
  L.toGetter.Within X ∧ L.toSetter.Within X

theorem Lens.Within.setter {a : Type} {L : Lens a ProgramState} (hL : L.Within X) :
    L.toSetter.Within X := hL.2

theorem Lens.Within.getter {a : Type} {L : Lens a ProgramState} (hL : L.Within X) :
    L.toGetter.Within X := hL.1

/-- A local variable (any lens into the locals) is within every `X`. -/
theorem Lens.within_intoLocal {a : Type} (L : Lens a VariableAssignment) :
    L.intoLocal.Within X := by
  refine ⟨fun _ _ _ => rfl, fun _ g σ hg => ?_⟩
  change (⟨g, _⟩ : ProgramState) = ⟨X.set (X.get σ.globals) g, _⟩
  rw [← hg, X.get_set]
  rfl

/-- A global variable in `G` is within `G`. -/
theorem Lens.within_intoGlobal_varLens {G : Set VariableName} {v : VariableName} (hv : v ∈ G) :
    (varLens v).intoGlobal.Within (varsetLens G) := by
  classical
  refine ⟨fun g σ hg => varsetLens_get_eq_iff.1 hg v hv, fun a g σ hg => ?_⟩
  have hg' := varsetLens_get_eq_iff.1 hg
  change (⟨Function.update g v a, σ.locals⟩ : ProgramState) =
    ⟨(varsetLens G).set ((varsetLens G).get (Function.update σ.globals v a)) g, σ.locals⟩
  congr 1
  funext w
  rw [varsetLens_set_apply]
  simp only [varsetLens_get_apply]
  by_cases hw : w = v
  · subst hw
    simp only [hv, dite_true, Function.update_self]
  · by_cases hwG : w ∈ G
    · simp only [hwG, dite_true, Function.update_of_ne hw]
      exact hg' w hwG
    · simp only [hwG, dite_false, Function.update_of_ne hw]

/-- Writing within `X` twice is writing within `X`. -/
private theorem within_set_comp {f f' : ProgramState → ProgramState}
    (hf : ∀ g σ, X.get g = X.get σ.globals →
      f ⟨g, σ.locals⟩ = ⟨X.set (X.get (f σ).globals) g, (f σ).locals⟩)
    (hf' : ∀ g σ, X.get g = X.get σ.globals →
      f' ⟨g, σ.locals⟩ = ⟨X.set (X.get (f' σ).globals) g, (f' σ).locals⟩)
    (g : VariableAssignment) (σ : ProgramState) (hg : X.get g = X.get σ.globals) :
    f' (f ⟨g, σ.locals⟩) = ⟨X.set (X.get (f' (f σ)).globals) g, (f' (f σ)).locals⟩ := by
  rw [hf g σ hg, hf' _ (f σ) (X.set_get _ _), X.set_set]

theorem Lens.Within.pair {a b : Type} {L₁ : Lens a ProgramState} {L₂ : Lens b ProgramState}
    [Lens.Disjoint L₁ L₂] (h₁ : L₁.Within X) (h₂ : L₂.Within X) :
    (Lens.pair L₁ L₂).Within X := by
  refine ⟨fun g σ hg => ?_, fun v g σ hg => ?_⟩
  · change (L₁.get _, L₂.get _) = (L₁.get _, L₂.get _)
    rw [h₁.1 g σ hg, h₂.1 g σ hg]
  · obtain ⟨u, w⟩ := v
    exact within_set_comp (f := L₂.set w) (f' := L₁.set u) (h₂.2 w) (h₁.2 u) g σ hg

/-- A pair of lenses into the globals, each within `X`, is within `X`. -/
theorem Lens.Within.intoGlobal_pair {a b : Type} {L₁ : Lens a VariableAssignment}
    {L₂ : Lens b VariableAssignment} [Lens.Disjoint L₁ L₂] (h₁ : L₁.intoGlobal.Within X)
    (h₂ : L₂.intoGlobal.Within X) : (Lens.pair L₁ L₂).intoGlobal.Within X :=
  Lens.Within.pair h₁ h₂

end WithinRules

/-- The procedures filling the holes `holes`, as a **tuple**: right-nested, with `HoleIndex.zero`
— the *last*-appended hole — as the first component, the same order as
`HoleSigs.Instantiation.toList` and `HoleSigs.Instantiation.toModuleExpr`.  No holes at all is
`PUnit`, so what one writes is

```
p.instantiate (c₁, c₂, c₃)   -- three holes, in the order the body declares them
p.instantiate c              -- one hole: the tuple is its element
```

and nothing else is needed to build one: `Prod.mk` is the only constructor involved.  Reading a
hole out is `HoleSigs.Instantiation.lookup`.

A one-hole instantiation is the procedure itself rather than a pair with `PUnit`, which is what
keeps the written form free of a trailing `⟨⟩`.  The cost is that knowing `Instantiation (cons sig
holes)` is a pair takes *two* constructors, not one — so every function that recurses on `holes`
and takes an instantiation apart splits on both levels, `cons _ .empty` beside `cons _ (.cons ..)`.
Do that split in the function itself; routing it through `head`/`tail` helpers instead makes them
stuck at a variable `holes`, and then nothing about them is `rfl` any more.

It is a tuple rather than the function `∀ {sig}, HoleIndex holes sig → Procedure sig` it used to
be so that instantiations can be *written* and *read* as ordinary Lean tuples — the function form
made every instantiation an implicit-lambda chain, in the source and in every goal that mentioned
one.  The price is that `holes` has to be concrete for the type to reduce: an instantiation at a
symbolic `holes` can still be taken as a hypothesis and looked up (`lookup` recurses on the index,
which refines `holes`), but not built or taken apart without recursing on `holes` in step.

The universe is written out only because `PUnit` would otherwise take one of its own: nothing in the
`.empty` branch constrains its level, so `Type _` gives the definition a universe parameter that no
argument determines, and a use site inside an inductive (`ModuleExpression.ReductionStep`) then has
nothing to infer it from. -/
def HoleSigs.Instantiation : HoleSigs → Type 1
  | .empty           => PUnit
  | .cons sig .empty => Procedure sig
  | .cons sig holes  => Procedure sig × HoleSigs.Instantiation holes

/-- The procedure filling hole `idx`.  Recursion is on the index, which refines `holes` as it goes
— which is what lets this work at a `holes` that is still a variable. -/
def HoleSigs.Instantiation.lookup : {holes : HoleSigs} → {sig : ProcedureSignature} →
    holes.Instantiation → HoleIndex holes sig → Procedure sig
  | .cons _ .empty,     _, inst, .zero   => inst
  | .cons _ .empty,     _, _,    .succ j => nomatch j
  | .cons _ (.cons ..), _, inst, .zero   => inst.1
  | .cons _ (.cons ..), _, inst, .succ j => HoleSigs.Instantiation.lookup inst.2 j

/-- The only hole of a one-hole instantiation is the instantiation itself. -/
@[simp] theorem HoleSigs.Instantiation.lookup_zero_single {sig : ProcedureSignature}
    (inst : (HoleSigs.cons sig .empty).Instantiation) :
    inst.lookup HoleIndex.zero = inst := rfl

/-- The first hole of a tuple of two or more: its first component. -/
@[simp] theorem HoleSigs.Instantiation.lookup_zero_cons {holes : HoleSigs}
    {sig sig' : ProcedureSignature}
    (inst : (HoleSigs.cons sig (.cons sig' holes)).Instantiation) :
    inst.lookup HoleIndex.zero = inst.1 := rfl

/-- Any later hole: the rest of the tuple. -/
@[simp] theorem HoleSigs.Instantiation.lookup_succ {holes : HoleSigs}
    {sig sig' sig'' : ProcedureSignature}
    (inst : (HoleSigs.cons sig (.cons sig' holes)).Instantiation)
    (i : HoleIndex (HoleSigs.cons sig' holes) sig'') :
    inst.lookup (HoleIndex.succ i) = inst.2.lookup i := rfl

/-- Convert an instantiation into a plain list of procedures (tagged by their signature),
in the same right-nested order as the tuple itself and as `HoleSigs.Instantiation.toModuleExpr`.

The head of the list corresponds to the most-recently appended hole signature. -/
def HoleSigs.Instantiation.toList :
    {holes : HoleSigs} → holes.Instantiation → List (Σ sig, Procedure sig)
  | .empty,               _    => []
  | .cons sig .empty,     inst => [⟨sig, inst⟩]
  | .cons sig (.cons ..), inst => ⟨sig, inst.1⟩ :: HoleSigs.Instantiation.toList inst.2

/-- Instantiate all holes in a statement using `resolve`, turning each `.hole` into a
    `.call'` of the resolved procedure.  Hole-free constructors are simply re-typed. -/
def StmtWithHoles.instantiate {holes : HoleSigs}
    (stmt : StmtWithHoles holes)
    (instantiation : holes.Instantiation) :
    Stmt := match stmt with
  | .skip            => .skip
  | .sample x e      => .sample x e
  | .call' x ns hl hn b r p => .call' x ns hl hn b r p
  | .hole n x p      => StmtWithHoles.call x (instantiation.lookup n) p
  | .seq s1 s2       =>
      .seq (s1.instantiate instantiation) (s2.instantiate instantiation)
  | .ifThenElse c t e =>
      .ifThenElse c (StmtWithHoles.instantiate t instantiation)
                    (StmtWithHoles.instantiate e instantiation)
  | .while c t       => .while c (StmtWithHoles.instantiate t instantiation)

/-- The `globals` of the procedures filling the holes that occur in a statement (a hole that
does not occur contributes nothing). -/
noncomputable def StmtWithHoles.holeGlobals {holes : HoleSigs} (inst : holes.Instantiation) :
    StmtWithHoles holes → Finset VariableName
  | .hole n _ _ => (inst.lookup n).globals
  | .seq s t => s.holeGlobals inst ∪ t.holeGlobals inst
  | .ifThenElse _ s t => s.holeGlobals inst ∪ t.holeGlobals inst
  | .while _ s => s.holeGlobals inst
  | _ => ∅

/-- The `globals` of `proc` filled with `inst`: `G`, the procedure's own, together with those of
the procedures filling the holes its body `s` uses (`StmtWithHoles.holeGlobals`).  Without holes
it is `G` itself (by `rfl`), which keeps `ProcedureWithHoles.instantiate` of a hole-free procedure
close to the procedure. -/
noncomputable def HoleSigs.Instantiation.unionGlobals :
    {holes : HoleSigs} → holes.Instantiation → StmtWithHoles holes → Finset VariableName →
      Finset VariableName
  | .empty,    _,    _, G => G
  | .cons _ _, inst, s, G => G ∪ s.holeGlobals inst

theorem HoleSigs.Instantiation.subset_unionGlobals :
    {holes : HoleSigs} → (inst : holes.Instantiation) → (s : StmtWithHoles holes) →
      (G : Finset VariableName) → G ⊆ inst.unionGlobals s G
  | .empty,    _, _, G => Finset.Subset.refl G
  | .cons _ _, _, _, _ => Finset.subset_union_left

/-- A statement without holes uses none. -/
theorem StmtWithHoles.holeGlobals_empty (inst : HoleSigs.empty.Instantiation) :
    ∀ s : Stmt, s.holeGlobals inst = ∅
  | .skip => rfl
  | .sample _ _ => rfl
  | .call' _ _ _ _ _ _ _ => rfl
  | .seq s t => by
      simp only [StmtWithHoles.holeGlobals, holeGlobals_empty inst s, holeGlobals_empty inst t,
        Finset.union_empty]
  | .ifThenElse _ s t => by
      simp only [StmtWithHoles.holeGlobals, holeGlobals_empty inst s, holeGlobals_empty inst t,
        Finset.union_empty]
  | .while _ s => by simp only [StmtWithHoles.holeGlobals, holeGlobals_empty inst s]
termination_by s => s.depth
decreasing_by all_goals simp only [StmtWithHoles.depth]; omega

theorem HoleSigs.Instantiation.holeGlobals_subset_unionGlobals :
    {holes : HoleSigs} → (inst : holes.Instantiation) → (s : StmtWithHoles holes) →
      (G : Finset VariableName) → s.holeGlobals inst ⊆ inst.unionGlobals s G
  | .empty,    inst, s, _ => by
      rw [StmtWithHoles.holeGlobals_empty inst s]; exact Finset.empty_subset _
  | .cons _ _, _,    _, _ => Finset.subset_union_right

/-- `holeGlobals` depends on the procedures of the instantiation only. -/
theorem StmtWithHoles.holeGlobals_congr {holes : HoleSigs} (inst inst' : holes.Instantiation)
    (h : ∀ {sig} (i : HoleIndex holes sig), inst.lookup i = inst'.lookup i) :
    ∀ s : StmtWithHoles holes, s.holeGlobals inst = s.holeGlobals inst'
  | .skip => rfl
  | .sample _ _ => rfl
  | .call' _ _ _ _ _ _ _ => rfl
  | .hole n _ _ => by simp only [StmtWithHoles.holeGlobals, h n]
  | .seq s t => by
      simp only [StmtWithHoles.holeGlobals, holeGlobals_congr inst inst' h s,
        holeGlobals_congr inst inst' h t]
  | .ifThenElse _ s t => by
      simp only [StmtWithHoles.holeGlobals, holeGlobals_congr inst inst' h s,
        holeGlobals_congr inst inst' h t]
  | .while _ s => by simp only [StmtWithHoles.holeGlobals, holeGlobals_congr inst inst' h s]

/-- `unionGlobals` depends on the procedures of the instantiation only. -/
theorem HoleSigs.Instantiation.unionGlobals_congr :
    {holes : HoleSigs} → (inst inst' : holes.Instantiation) →
      (∀ {sig} (i : HoleIndex holes sig), inst.lookup i = inst'.lookup i) →
      (s : StmtWithHoles holes) → (G : Finset VariableName) →
        inst.unionGlobals s G = inst'.unionGlobals s G
  | .empty,    _,    _,     _, _, _ => rfl
  | .cons _ _, inst, inst', h, s, G => by
      simp only [unionGlobals, StmtWithHoles.holeGlobals_congr inst inst' h s]

/-- Instantiating the holes keeps a statement within a set of variables that contains the
`globals` of the procedures filling the holes it uses. -/
theorem StmtWithHoles.Within.instantiate {holes : HoleSigs} {G : Set VariableName}
    (inst : holes.Instantiation) :
    ∀ s : StmtWithHoles holes, ↑(s.holeGlobals inst) ⊆ G → s.Within (varsetLens G) →
      (s.instantiate inst).Within (varsetLens G)
  | .skip, _, _ => trivial
  | .sample _ _, _, hs => hs
  | .call' _ _ _ _ _ _ _, _, hs => hs
  | .hole n _ _, hG, hs => by
      obtain ⟨hx, hp⟩ := (show _ ∧ _ from hs)
      exact show _ ∧ _ ∧ _ ∧ _ from
        ⟨hx, (inst.lookup n).body_within.mono hG,
          (inst.lookup n).return_val_within.mono hG, hp⟩
  | .seq s t, hG, hs => by
      obtain ⟨h1, h2⟩ := (show _ ∧ _ from hs)
      rw [StmtWithHoles.holeGlobals, Finset.coe_union, Set.union_subset_iff] at hG
      exact show _ ∧ _ from ⟨StmtWithHoles.Within.instantiate inst s hG.1 h1,
        StmtWithHoles.Within.instantiate inst t hG.2 h2⟩
  | .ifThenElse _ s t, hG, hs => by
      obtain ⟨hc, h1, h2⟩ := (show _ ∧ _ ∧ _ from hs)
      rw [StmtWithHoles.holeGlobals, Finset.coe_union, Set.union_subset_iff] at hG
      exact show _ ∧ _ ∧ _ from ⟨hc, StmtWithHoles.Within.instantiate inst s hG.1 h1,
        StmtWithHoles.Within.instantiate inst t hG.2 h2⟩
  | .while _ s, hG, hs => by
      obtain ⟨hc, h1⟩ := (show _ ∧ _ from hs)
      exact show _ ∧ _ from ⟨hc, StmtWithHoles.Within.instantiate inst s hG h1⟩

/-- Fill the holes of `proc`.  The result's `globals` are `proc`'s and those of the procedures
filling the holes its body uses (`HoleSigs.Instantiation.unionGlobals`). -/
noncomputable def ProcedureWithHoles.instantiate {holes : HoleSigs} {sig}
    (proc : ProcedureWithHoles holes sig)
    (instantiation : holes.Instantiation)
     : Procedure sig :=
  ⟨proc.parameterNames, proc.parameterNames_length, proc.parameterNames_nodup,
    StmtWithHoles.instantiate proc.body instantiation, proc.return_val,
    instantiation.unionGlobals proc.body proc.globals,
    StmtWithHoles.Within.instantiate instantiation _
      (Finset.coe_subset.2 (instantiation.holeGlobals_subset_unionGlobals _ _))
      (proc.body_within.mono (Finset.coe_subset.2 (instantiation.subset_unionGlobals _ _))),
    proc.return_val_within.mono (Finset.coe_subset.2 (instantiation.subset_unionGlobals _ _))⟩


/-- A hole-free statement has nothing to instantiate: every constructor is re-typed as itself, and
the `.hole` case cannot occur (`HoleIndex .empty _` is empty).  Recursion is on `depth` — the
statement's own index `HoleSigs.empty` is not a variable, so the equation compiler cannot recurse
on it structurally. -/
theorem StmtWithHoles.instantiate_empty (inst : HoleSigs.empty.Instantiation) :
    ∀ s : Stmt, s.instantiate inst = s
  | .skip => rfl
  | .sample _ _ => rfl
  | .call' _ _ _ _ _ _ _ => rfl
  | .seq s1 s2 => by
      simp only [StmtWithHoles.instantiate, instantiate_empty inst s1, instantiate_empty inst s2]
  | .ifThenElse _ s1 s2 => by
      simp only [StmtWithHoles.instantiate, instantiate_empty inst s1, instantiate_empty inst s2]
  | .while _ s => by simp only [StmtWithHoles.instantiate, instantiate_empty inst s]
termination_by s => s.depth
decreasing_by all_goals simp only [StmtWithHoles.depth]; omega

/-- Instantiating a procedure that has no holes leaves it alone. -/
@[simp] theorem ProcedureWithHoles.instantiate_empty {sig} (p : ProcedureWithHoles .empty sig)
    (inst : HoleSigs.empty.Instantiation) : p.instantiate inst = p := by
  obtain ⟨names, hlen, hnodup, body, ret, _, hb, hr⟩ := p
  simp only [ProcedureWithHoles.instantiate, StmtWithHoles.instantiate_empty]
  rfl

noncomputable
def programDenotation : Stmt → ProgramDenotation ProgramState Unit
| .skip => ProgramDenotation.skip
| .sample x e => do let μ : SubProbability _ <- ProgramDenotation.get e; let v <-
    μ.toProgramDenotation; ProgramDenotation.set x v
| .seq p q => do let _ <- programDenotation p; programDenotation q
| .ifThenElse c p q => do if ← ProgramDenotation.get c then programDenotation p else
    programDenotation q
| .while c p => while_loop (ProgramDenotation.get c) (programDenotation p)
| .call' (sig:=sig) (x : Setter sig.ret _) names hlen hnodup body ret args => do
    let argValues <- ProgramDenotation.get args
    -- `procedureDenotation' names hlen body ret argValues`, spelled out (see there)
    let retVal <- ProgramDenotation.zoom ProgramState.globalL fun st =>
      (programDenotation body
        ⟨st, VariableAssignment.setParams names sig.params hlen argValues
          VariableAssignment.init⟩).hbind fun p =>
        pure (ret.get p.2, p.2.globals)
    ProgramDenotation.set x retVal
termination_by stmt => stmt.depth
decreasing_by all_goals simp [StmtWithHoles.depth]; try omega

/-- Run `proc` on fresh locals (`ProcedureWithHoles.initLocals`); the callee's locals are
discarded at the end, only the globals are kept.  The state and the result live in different
universes, hence `hbind` in place of `do`.

Not mutual with `programDenotation`, whose `call'` case repeats this body. -/
noncomputable
def procedureDenotation {sig} (proc : Procedure sig) (args : sig.ParamType) :
   ProgramDenotation VariableAssignment sig.ret := fun st =>
    (programDenotation proc.body ⟨st, proc.initLocals args⟩).hbind fun p =>
      pure (proc.return_val.get p.2, p.2.globals)

/-- `procedureDenotation` from the parts of a procedure: its parameter names, body and return
value.  What a `call'` runs, whose callee is spelled out without `globals` (and so is no
`Procedure`). -/
noncomputable
def procedureDenotation' {sig : ProcedureSignature} (names : List String) (hlen : names.length = sig.params.length)
    (body : Stmt) (ret : Getter sig.ret ProgramState) (args : sig.ParamType) :
    ProgramDenotation VariableAssignment sig.ret := fun st =>
  (programDenotation body
    ⟨st, VariableAssignment.setParams names sig.params hlen args VariableAssignment.init⟩).hbind
    fun p => pure (ret.get p.2, p.2.globals)

theorem procedureDenotation_eq' {sig : ProcedureSignature} (proc : Procedure sig) (args : sig.ParamType) :
    procedureDenotation proc args = procedureDenotation' proc.parameterNames
      proc.parameterNames_length proc.body proc.return_val args := rfl

/-- The denotation of the parts of a procedure is the procedure's: what resurfaces a named
procedure after a `call'` was taken apart (`programDenotation_call'`). -/
@[simp] theorem procedureDenotation'_eta {sig : ProcedureSignature} (p : Procedure sig)
    (args : sig.ParamType) :
    procedureDenotation' p.parameterNames p.parameterNames_length p.body p.return_val args =
      procedureDenotation p args := rfl

/-- The `call'` case of `programDenotation`, with the callee run folded into
`procedureDenotation'`. -/
-- TODO-CLAUDE Analogue theorem programDenotation_call for call instead of call'
theorem programDenotation_call' {sig : ProcedureSignature} (x : Setter sig.ret ProgramState)
    (names : List String) (hlen : names.length = sig.params.length) (hnodup : names.Nodup) (body : Stmt) (ret : Getter sig.ret ProgramState)
    (args : Getter sig.ParamType ProgramState) :
    programDenotation (.call' x names hlen hnodup body ret args) = (do
      let argValues <- ProgramDenotation.get args
      let retVal <- ProgramDenotation.zoom ProgramState.globalL
        (procedureDenotation' names hlen body ret argValues)
      ProgramDenotation.set x retVal) := by
  rw [programDenotation]; rfl
/-- The procedure denotation as an explicit wrapper: initialise locals, run the
    body, extract `(return_val, globals)`. -/
noncomputable def procWrap {sig : ProcedureSignature}
    (rv : Getter sig.ret ProgramState) (initL : VariableAssignment)
    (B : ProgramDenotation ProgramState Unit) : ProgramDenotation VariableAssignment sig.ret :=
  fun st => (B ⟨st, initL⟩).hbind fun p => pure (rv.get p.2, p.2.globals)

/-- `procedureDenotation` of an instantiated procedure is `procWrap` of its body
    (generic over the holes and their instantiation). -/
theorem procedureDenotation_eq_procWrap_gen {holes : HoleSigs} {sig : ProcedureSignature}
    (A : ProcedureWithHoles holes sig) (args : sig.ParamType) (inst : holes.Instantiation) :
    procedureDenotation (A.instantiate inst) args
      = procWrap A.return_val (A.initLocals args)
          (programDenotation (A.body.instantiate inst)) := by
  rfl


end GaudisCrypt
