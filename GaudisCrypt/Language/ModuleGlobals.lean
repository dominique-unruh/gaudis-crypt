import GaudisCrypt.Language.Modules
import GaudisCrypt.Language.Modules.InductiveFunctions

/-!
# The global variables of a module

Every procedure declares the finite set of global variables it touches
(`ProcedureWithHoles.globals`), and a `varset vs` module expression is the set `vs` itself.  The
globals of a module are those of all the procedures and variable sets in its expression
(`globalsOfModule`), and `Module.glob A` is the getter of their values, of type `Module.Glob A`:
the part of the global state that `A` may touch.  (For a single abstract module that is EC's
`glob A`; for anything else EC's `glob` means something else, see `Syntax/ModuleGlobSyntax.lean`.)

For a functor, the procedures with holes count with their own globals; what fills the holes is
the argument's business.
-/

namespace GaudisCrypt

/-- The global variables of the procedures and variable sets of a module expression. -/
noncomputable def ModuleExpression.globals : ModuleExpression → Finset VariableName
  | .proc p => p.globals
  | .procHoles _ p => p.globals
  | .varset vs => vs
  | .var _ => ∅
  | .unit => ∅
  | .app f a => f.globals ∪ a.globals
  | .fst e => e.globals
  | .snd e => e.globals
  | .abs e => e.globals
  | .pair a b => a.globals ∪ b.globals

/-- The global variables of a module: those of all the procedures and variable sets in it. -/
noncomputable def globalsOfModule {M : Type _} [IsModule M] (A : M) : Finset VariableName :=
  (Module.cast M A).expression.globals

/-- The content of `Module.glob A`: a value for each global variable of `A`
(`(x : globalsOfModule A) → x.type`).  EC calls this type `glob A`, too. -/
abbrev Module.Glob {M : Type _} [IsModule M] (A : M) : Type 1 :=
  (x : ↑(↑(globalsOfModule A) : Set VariableName)) → x.1.type

/-- The values of the global variables of the module `A` (`globalsOfModule A`): a getter of the
global state with content `Module.Glob A`.  For a single abstract module this is EC's `glob A`. -/
noncomputable def Module.glob {M : Type _} [IsModule M] (A : M) :
    Getter (Module.Glob A) VariableAssignment :=
  (varsetLens ↑(globalsOfModule A)).toGetter

/-- Two getters side by side: the pair of their values. -/
def Getter.pair {α β m : Type _} (g : Getter α m) (h : Getter β m) : Getter (α × β) m :=
  ⟨fun s => (g.get s, h.get s)⟩

/-- The getter of nothing. -/
def Getter.unit {m : Type _} : Getter Unit m := ⟨fun _ => ()⟩

@[simp] theorem Getter.pair_get {α β m : Type _} (g : Getter α m) (h : Getter β m) (s : m) :
    (g.pair h).get s = (g.get s, h.get s) := rfl

@[simp] theorem ModuleExpression.globals_proc {sig} (p : Procedure sig) :
    (ModuleExpression.proc p).globals = p.globals := rfl

@[simp] theorem ModuleExpression.globals_procHoles {holes sig} (ne : holes.NonEmpty)
    (p : ProcedureWithHoles holes sig) : (ModuleExpression.procHoles ne p).globals = p.globals :=
  rfl

@[simp] theorem ModuleExpression.globals_varset (vs : Finset VariableName) :
    (ModuleExpression.varset vs).globals = vs := rfl

@[simp] theorem ModuleExpression.globals_pair (a b : ModuleExpression) :
    (a.pair b).globals = a.globals ∪ b.globals := rfl

@[simp] theorem ModuleExpression.globals_unit : ModuleExpression.unit.globals = ∅ := rfl

/-- The globals of a procedure with its holes filled: its own, and those of the procedures filling
the holes its body uses. -/
theorem ProcedureWithHoles.globals_instantiate {holes : HoleSigs} {sig}
    (p : ProcedureWithHoles holes sig) (inst : holes.Instantiation) :
    (p.instantiate inst).globals = inst.unionGlobals p.body p.globals := rfl

/-- An assignment fills no hole. -/
@[simp] theorem StmtWithHoles.holeGlobals_assign {holes : HoleSigs} (inst : holes.Instantiation)
    {a : Type} (x : Setter a ProgramState) (e : Getter a ProgramState) :
    (StmtWithHoles.assign x e : StmtWithHoles holes).holeGlobals inst = ∅ := rfl

/-- A call of a procedure (not of a hole) fills no hole. -/
@[simp] theorem StmtWithHoles.holeGlobals_call {holes : HoleSigs} (inst : holes.Instantiation)
    {sig} (x : Setter sig.ret ProgramState) (p : Procedure sig) (args : Getter sig.ParamType ProgramState) :
    (StmtWithHoles.call x p args : StmtWithHoles holes).holeGlobals inst = ∅ := rfl

@[simp] theorem globalsOfModule_module {T : ModuleTypeRep} (A : Module T) :
    globalsOfModule A = A.expression.globals := rfl

/-- `globalsOfModule_module` the other way round: the globals of a closed module's expression are
the module's (for rewriting with the module's own lemmas, `X.globals_eq`).  Not `@[simp]`: it
would undo `globalsOfModule_module`. -/
theorem ModuleExpression.globals_expression {T : ModuleTypeRep} (A : Module T) :
    A.expression.globals = globalsOfModule A := rfl

@[simp, module_globals] theorem globalsOfModule_proc {sig} (p : Procedure sig) :
    globalsOfModule (Module.proc p) = p.globals := by
  change (ModuleExpression.proc p).reduce.globals = _
  rw [ModuleExpression.reduce_of_normal (ModuleExpression.NormalClosed.proc).normal]
  rfl

/-- `globalsOfModule_proc` with `Module.proc p` seen as a `Module (.proc sig)` (as in a pair). -/
@[simp, module_globals] theorem globalsOfModule_proc' {sig} (p : Procedure sig) :
    globalsOfModule (M := Module (.proc sig)) (Module.proc p) = p.globals :=
  globalsOfModule_proc p

@[simp, module_globals] theorem globalsOfModule_pair' {T U : ModuleTypeRep} (a : Module T)
    (b : Module U) :
    globalsOfModule (Module.pair' a b) = globalsOfModule a ∪ globalsOfModule b := by
  simp [Module.pair',
    ModuleExpression.reduce_of_normal (ModuleExpression.NormalClosed.pair a.normal b.normal).normal]

@[simp, module_globals] theorem globalsOfModule_varset (vs : Finset VariableName) :
    globalsOfModule (Module.varset vs) = vs := by
  change (Module.varset vs).expression.globals = _
  rw [Module.varset_expression]; rfl

/-- The globals of a pair of modules (of any module types) are those of its components. -/
@[simp, module_globals] theorem globalsOfModule_pair {M N : Type 1} [IsModule M] [IsModule N]
    (a : M) (b : N) :
    globalsOfModule (Module.pair a b) = globalsOfModule a ∪ globalsOfModule b := by
  have hc : Module.cast _ (Module.pair a b) = Module.pair' (Module.cast M a) (Module.cast N b) := by
    unfold Module.cast Module.pair
    simp only [eqRec_eq_cast]
  change (Module.cast _ (Module.pair a b)).expression.globals =
    (Module.cast M a).expression.globals ∪ (Module.cast N b).expression.globals
  rw [hc]
  exact globalsOfModule_pair' (Module.cast M a) (Module.cast N b)

/-- Two global states give `glob A` the same value iff they agree on `A`'s variables. -/
theorem Module.glob_get_eq_iff {M : Type _} [IsModule M] (A : M) {g g' : VariableAssignment} :
    (Module.glob A).get g = (Module.glob A).get g' ↔ ∀ v ∈ globalsOfModule A, g v = g' v := by
  simp only [Module.glob, varsetLens_get_eq_iff, Finset.mem_coe]

/-! ### `globals` as an `InductiveFunction`

`ModuleExpression.globals` is the `InductiveFunction` of the procedures' `globals` and the
variable sets themselves, joined by `∪`.  So the general bounds apply: the globals of an
application, a projection, are within those of its parts (`globalsOfModule_app_subset`, …). -/

/-- The globals of the procedure filling a hole lie in the union of the globals of all the
procedures of the instantiation. -/
theorem HoleSigs.Instantiation.globals_lookup_subset :
    {holes : HoleSigs} → {sig : ProcedureSignature} → (inst : holes.Instantiation) →
      (n : HoleIndex holes sig) →
      (inst.lookup n).globals ⊆ inst.toList.foldr (fun p acc => p.2.globals ∪ acc) ∅
  | .cons _ .empty, _, _, .zero => by
      simp [HoleSigs.Instantiation.toList]
  | .cons _ .empty, _, _, .succ j => nomatch j
  | .cons _ (.cons ..), _, _, .zero => by
      simp only [HoleSigs.Instantiation.lookup, HoleSigs.Instantiation.toList, List.foldr_cons]
      exact Finset.subset_union_left
  | .cons _ (.cons ..), _, inst, .succ j => by
      simp only [HoleSigs.Instantiation.lookup, HoleSigs.Instantiation.toList, List.foldr_cons]
      exact (globals_lookup_subset inst.2 j).trans Finset.subset_union_right

/-- The globals of the procedures filling the holes a statement uses lie in the union of the
globals of all the procedures of the instantiation. -/
theorem StmtWithHoles.holeGlobals_subset {holes : HoleSigs} (inst : holes.Instantiation) :
    ∀ s : StmtWithHoles holes,
      s.holeGlobals inst ⊆ inst.toList.foldr (fun p acc => p.2.globals ∪ acc) ∅
  | .skip => Finset.empty_subset _
  | .sample _ _ => Finset.empty_subset _
  | .call' .. => Finset.empty_subset _
  | .hole n _ _ => HoleSigs.Instantiation.globals_lookup_subset inst n
  | .seq s t => Finset.union_subset (holeGlobals_subset inst s) (holeGlobals_subset inst t)
  | .ifThenElse _ s t =>
      Finset.union_subset (holeGlobals_subset inst s) (holeGlobals_subset inst t)
  | .while _ s => holeGlobals_subset inst s

private theorem foldr_union_globals (l : List (Σ sig, Procedure sig)) (G : Finset VariableName) :
    l.foldr (fun p acc => p.2.globals ∪ acc) G =
      l.foldr (fun p acc => p.2.globals ∪ acc) ∅ ∪ G := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.foldr_cons, ih, Finset.union_assoc]

/-- The globals of a module expression, as an `InductiveFunction`. -/
noncomputable def globalsInductiveFunction : InductiveFunction (Finset VariableName) where
  nothing := ∅
  join := (· ∪ ·)
  proc p := p.globals
  varset vs := vs

noncomputable instance : Reducible globalsInductiveFunction where
  toPreorder := inferInstance
  comm := Finset.union_comm
  assoc := Finset.union_assoc
  join_mono_left h := Finset.union_subset_union h subset_rfl
  join_mono_right h := Finset.union_subset_union subset_rfl h
  le_join_left _ _ := Finset.subset_union_left
  le_join_right _ _ := Finset.subset_union_right
  join_idem x := by simp [globalsInductiveFunction]
  delta_bound := by
    intro holes _ proc args
    change (proc.instantiate args).globals ⊆
      args.toList.foldr (fun p acc => p.2.globals ∪ acc) proc.globals
    rw [ProcedureWithHoles.globals_instantiate, foldr_union_globals]
    cases holes with
    | empty => simp [HoleSigs.Instantiation.unionGlobals]
    | cons _ _ =>
        simp only [HoleSigs.Instantiation.unionGlobals]
        exact Finset.union_subset Finset.subset_union_right
          ((StmtWithHoles.holeGlobals_subset args proc.body).trans Finset.subset_union_left)

theorem ModuleExpression.globals_eq_evalMexpr (e : ModuleExpression) :
    e.globals = globalsInductiveFunction.evalMexpr e := by
  induction e <;>
    simp_all [ModuleExpression.globals, InductiveFunction.evalMexpr, globalsInductiveFunction]

theorem globalsOfModule_eq_eval {M : Type _} [IsModule M] (A : M) :
    globalsOfModule A = globalsInductiveFunction.eval A :=
  ModuleExpression.globals_eq_evalMexpr _

/-- Reducing a terminating module expression loses globals at most (those of procedures it does
not call): the bound `X.globals_subset` gives where an exact `X.globals_eq` keeps a `reduce`. -/
theorem ModuleExpression.globals_reduce_subset (e : ModuleExpression) (h : e.Terminating) :
    e.reduce.globals ⊆ e.globals := by
  simp only [ModuleExpression.globals_eq_evalMexpr]
  exact evalMexpr_reduce globalsInductiveFunction e h

theorem ModuleExpression.globals_reduce_subset_of_eq {e : ModuleExpression}
    {S : Finset VariableName} (h : e.Terminating) (hS : e.globals = S) :
    e.reduce.globals ⊆ S :=
  hS ▸ globals_reduce_subset e h

theorem globalsOfModule_subset_of_eq_of_subset {M : Type _} [IsModule M] {A : M}
    {R R' : Finset VariableName} (h : globalsOfModule A = R) (h' : R ⊆ R') :
    globalsOfModule A ⊆ R' :=
  h ▸ h'

/-- The globals of an application are within those of the functor and of the argument (those of
the argument the functor does not call drop out). -/
theorem globalsOfModule_app_subset {A B : Type 1} [IsModule A] [IsModule B] (F : Module.Arr A B)
    (X : A) : globalsOfModule (Module.app F X) ⊆ globalsOfModule F ∪ globalsOfModule X := by
  simp only [globalsOfModule_eq_eval]
  exact InductiveFunction.app globalsInductiveFunction F X

theorem globalsOfModule_fst_subset {A B : Type 1} [IsModule A] [IsModule B]
    (m : Module.Prod A B) : globalsOfModule (Module.fst m) ⊆ globalsOfModule m := by
  simp only [globalsOfModule_eq_eval]
  exact InductiveFunction.fst globalsInductiveFunction m

theorem globalsOfModule_snd_subset {A B : Type 1} [IsModule A] [IsModule B]
    (m : Module.Prod A B) : globalsOfModule (Module.snd m) ⊆ globalsOfModule m := by
  simp only [globalsOfModule_eq_eval]
  exact InductiveFunction.snd globalsInductiveFunction m

theorem globalsOfModule_fst'_subset {T U : ModuleTypeRep} (m : Module (.prod T U)) :
    globalsOfModule (Module.fst' m) ⊆ globalsOfModule m := by
  simp only [globalsOfModule_eq_eval]
  exact InductiveFunction.fst' globalsInductiveFunction m

theorem globalsOfModule_snd'_subset {T U : ModuleTypeRep} (m : Module (.prod T U)) :
    globalsOfModule (Module.snd' m) ⊆ globalsOfModule m := by
  simp only [globalsOfModule_eq_eval]
  exact InductiveFunction.snd' globalsInductiveFunction m

end GaudisCrypt
