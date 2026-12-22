import GaudisCrypt.Language.Modules

/-!
# The global variables of a module

Every procedure declares the finite set of global variables it touches
(`ProcedureWithHoles.globals`), and a `varset vs` module expression is the set `vs` itself.  The
globals of a module are those of all the procedures and variable sets in its expression
(`globalsOfModule`), and `globOfModule A` is the getter of their values: the part of the global
state that `A` may touch, EC's `glob A`.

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

/-- The values of the global variables of the module `A` (`globalsOfModule A`), EC's `glob A`:
a getter of the global state, with content type `(x : globalsOfModule A) → x.type`. -/
noncomputable def globOfModule {M : Type _} [IsModule M] (A : M) :
    Getter ((x : ↑(↑(globalsOfModule A) : Set VariableName)) → x.1.type) VariableAssignment :=
  (varsetLens ↑(globalsOfModule A)).toGetter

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

@[simp] theorem globalsOfModule_module {T : ModuleTypeRep} (A : Module T) :
    globalsOfModule A = A.expression.globals := rfl

@[simp] theorem globalsOfModule_proc {sig} (p : Procedure sig) :
    globalsOfModule (Module.proc p) = p.globals := by
  change (ModuleExpression.proc p).reduce.globals = _
  rw [ModuleExpression.reduce_of_normal (ModuleExpression.NormalClosed.proc).normal]
  rfl

/-- `globalsOfModule_proc` with `Module.proc p` seen as a `Module (.proc sig)` (as in a pair). -/
@[simp] theorem globalsOfModule_proc' {sig} (p : Procedure sig) :
    globalsOfModule (M := Module (.proc sig)) (Module.proc p) = p.globals :=
  globalsOfModule_proc p

@[simp] theorem globalsOfModule_pair' {T U : ModuleTypeRep} (a : Module T) (b : Module U) :
    globalsOfModule (Module.pair' a b) = globalsOfModule a ∪ globalsOfModule b := by
  simp [Module.pair',
    ModuleExpression.reduce_of_normal (ModuleExpression.NormalClosed.pair a.normal b.normal).normal]

/-- Two global states give `glob A` the same value iff they agree on `A`'s variables. -/
theorem globOfModule_get_eq_iff {M : Type _} [IsModule M] (A : M) {g g' : VariableAssignment} :
    (globOfModule A).get g = (globOfModule A).get g' ↔ ∀ v ∈ globalsOfModule A, g v = g' v := by
  simp only [globOfModule, varsetLens_get_eq_iff, Finset.mem_coe]

end GaudisCrypt
