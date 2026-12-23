import GaudisCrypt.Logic.Representation
import GaudisCrypt.Logic.FootprintSolver
import GaudisCrypt.Logic.GlobMono
import GaudisCrypt.Syntax.CloneRegistry

/-!
# EasyCrypt's `declare module`

    declare module A <: AdvPreimage «from» «to» {-RO, -Preimage}

declares an abstract module `A` of a module type for the rest of the section, with EasyCrypt's
restriction: `A`'s globals and those of `RO` and `Preimage` are disjoint.  It is

    variable (A : AdvPreimage «from» «to») [Module.Declared A S]

with `S` the union of those globals (`Module.Declared A S`: `Disjoint (globalsOfModule A) S`,
`Logic/Restriction.lean`).  As an instance-implicit section variable it is part of exactly the
lemmas that mention `A` — EC's generalization over `A` when the section is closed — and
`fp_disjoint` reads it.

**The restriction.**  Each `-X` names a module, a global variable or a region:
* a module (a definition or a section variable): its globals, `globalsOfModule X`;
* a global variable `x`: `{x.var}`;
* a region (a section variable, of `declare module … with glob R`): itself.

`{-A(D')}` is not `{-A, -D'}`: the globals of an application are those of the functor and of the
argument it calls, `globalsOfModule (A D') ⊆ globalsOfModule A ∪ globalsOfModule D'`, so
`{-A, -D'}` gives `{-A(D')}`, not the other way round.

**A region for `glob A`** (exception E14 of the SHA-3 port).

    declare module D <: DISTINGUISHER {-C, -Perm} with glob R

also declares a region `R`, a set of variables containing `D`'s globals, restricted like `D`
(`Module.ECGlob D R`, `RestrictedRegion R S`), and `{-R}` in a restriction names it:

    variable (D_ll : ∀ (F <: DFUNCTIONALITY {-R}), ∀ (P <: DPRIMITIVE {-R}), … → islossless D(F, P).distinguish)

A lemma stated against `R` is applied to a module built from a declared one, `A(D')`, with the
region written out (`globalsOfModule A ∪ globalsOfModule D'`, an instance
`Module.ECGlob (A D') _`, and `RestrictedRegion _ _` by `⟨by fp_disjoint⟩`); to a declared module
with `R` its globals (`Module.ECGlob.self`, `RestrictedRegion.glob_declared`).

**Representability** (exception E2 of the SHA-3 port) is not a hypothesis: over a first-order
module type it is a theorem (`Module.representable_of_firstOrder`), and
`Module.Declared.ecModule A ext` gives `Module.ECModule A ext` with its side conditions
discharged by default (`ext` the module type's canonical one, as `Oracle.ext` is).
-/

namespace GaudisCrypt

open Lean

/-- `S` is a sub-union of `S₀`: every part of `S` is one of `S₀` (or `∅`), found by instance
search on the two unions.  What lets a module declared against `S₀` be used where a lemma
declares it against less (`Module.Declared.weaken`): a lemma of a theory, used in a clone whose
declaration restricts more (EC's `exact (RO_is_collision_resistant A &m)`). -/
class RestrictionLe (S S₀ : Finset VariableName) : Prop where
  le : S ⊆ S₀

instance (priority := high) RestrictionLe.refl (S : Finset VariableName) : RestrictionLe S S :=
  ⟨subset_rfl⟩

instance RestrictionLe.empty (S : Finset VariableName) : RestrictionLe ∅ S :=
  ⟨Finset.empty_subset S⟩

instance RestrictionLe.bot (S : Finset VariableName) : RestrictionLe ⊥ S :=
  ⟨Finset.empty_subset S⟩

instance RestrictionLe.union {a b S : Finset VariableName} [ha : RestrictionLe a S]
    [hb : RestrictionLe b S] : RestrictionLe (a ∪ b) S := ⟨Finset.union_subset ha.le hb.le⟩

instance (priority := low) RestrictionLe.left {x l r : Finset VariableName}
    [h : RestrictionLe x l] : RestrictionLe x (l ∪ r) := ⟨h.le.trans Finset.subset_union_left⟩

instance (priority := low) RestrictionLe.right {x l r : Finset VariableName}
    [h : RestrictionLe x r] : RestrictionLe x (l ∪ r) := ⟨h.le.trans Finset.subset_union_right⟩

set_option synthInstance.checkSynthOrder false in
/-- A module declared against `S₀` is declared against any sub-union `S` of it.  The declaration
is found first, its `S₀` unknown (a local hypothesis: `declare module`'s, an introduced binder's),
then `S` checked against it: the synthesis order the check would not accept. -/
instance (priority := low) Module.Declared.weaken {M : Type 1} [IsModule M] {A : M}
    {S₀ S : Finset VariableName} [h : Module.Declared A S₀] [hS : RestrictionLe S S₀] :
    Module.Declared A S :=
  ⟨Finset.disjoint_of_subset_right hS.le h.restr⟩

/-- Every module is declared against nothing (EC's `A <: Adv`).  Not an instance: it would answer
`Module.Declared A ?S₀` in `Module.Declared.weaken`'s search, which then tries every union below
`∅`; `fp_disjoint` shows it. -/
theorem Module.Declared.empty {M : Type 1} [IsModule M] (A : M) : Module.Declared A ∅ :=
  ⟨Finset.disjoint_empty_right _⟩

theorem Module.Declared.bot {M : Type 1} [IsModule M] (A : M) : Module.Declared A ⊥ :=
  ⟨disjoint_bot_right⟩

/-- **A functor applied to a module** is declared where both are (EC's restriction of `F(A)`):
the globals of the application are within theirs. -/
instance Module.Declared.app {A B : Type 1} [IsModule A] [IsModule B] {F : Module.Arr A B} {X : A}
    {S : Finset VariableName} [hF : Module.Declared F S] [hX : Module.Declared X S] :
    Module.Declared (Module.app F X) S :=
  ⟨Finset.disjoint_of_subset_left (globalsOfModule_app_subset F X)
    (Finset.disjoint_union_left.mpr ⟨hF.restr, hX.restr⟩)⟩

instance Module.Declared.pair {A B : Type 1} [IsModule A] [IsModule B] {a : A} {b : B}
    {S : Finset VariableName} [ha : Module.Declared a S] [hb : Module.Declared b S] :
    Module.Declared (Module.pair a b) S :=
  ⟨by rw [globalsOfModule_pair]; exact Finset.disjoint_union_left.mpr ⟨ha.restr, hb.restr⟩⟩

instance Module.Declared.fst {A B : Type 1} [IsModule A] [IsModule B] {m : Module.Prod A B}
    {S : Finset VariableName} [h : Module.Declared m S] : Module.Declared (Module.fst m) S :=
  ⟨Finset.disjoint_of_subset_left (globalsOfModule_fst_subset m) h.restr⟩

instance Module.Declared.snd {A B : Type 1} [IsModule A] [IsModule B] {m : Module.Prod A B}
    {S : Finset VariableName} [h : Module.Declared m S] : Module.Declared (Module.snd m) S :=
  ⟨Finset.disjoint_of_subset_left (globalsOfModule_snd_subset m) h.restr⟩

/-- `simp` leaves the restriction of a declared module alone (see
`RestrictedRegion.restrictedStatement`). -/
simproc ↓ Module.declaredStatement (Module.Declared _ _) := fun e =>
  return .done { expr := e }

/-- `simp` leaves the region given for a module alone (see
`RestrictedRegion.restrictedStatement`). -/
simproc ↓ Module.ecGlobStatement (Module.ECGlob _ _) := fun e =>
  return .done { expr := e }

/-! ### A region for `glob A` (`declare module … with glob R`) -/

-- TODO (`ECGlob.self` instance): make this a low-priority instance, so that a region
-- `Module.ECGlob A (globalsOfModule A)` is found without being given by hand (BR93's `Reduction`
-- in `BR93Concrete`, GAP 13).  Not done yet: it changes instance search for every `ECGlob` goal.
/-- A module's globals are a region for it. -/
theorem Module.ECGlob.self {M : Type 1} [IsModule M] (A : M) :
    Module.ECGlob A (globalsOfModule A) :=
  ⟨subset_rfl⟩

set_option synthInstance.checkSynthOrder false in
/-- A module is declared against what its region is restricted against (EC's restriction of a
local module, `{-PRPi}` on `D'`). -/
instance (priority := low) Module.Declared.ofECGlob {M : Type 1} [IsModule M] {A : M}
    {R S₀ S : Finset VariableName} [h : Module.ECGlob A R] [hR : RestrictedRegion R S₀]
    [hS : RestrictionLe S S₀] : Module.Declared A S :=
  ⟨Finset.disjoint_of_subset_left h.le (Finset.disjoint_of_subset_right hS.le hR.restr)⟩

set_option synthInstance.checkSynthOrder false in
/-- A region restricted against `S₀` is restricted against any sub-union `S` of it
(as `Module.Declared.weaken`). -/
instance (priority := low) RestrictedRegion.weaken {R S₀ S : Finset VariableName}
    [h : RestrictedRegion R S₀] [hS : RestrictionLe S S₀] : RestrictedRegion R S :=
  ⟨Finset.disjoint_of_subset_right hS.le h.restr⟩

/-- **A declared module's globals are a restricted region**: the lemma stated against a region is
applied to a declared module with `R` its globals. -/
theorem RestrictedRegion.glob_declared {M : Type 1} [IsModule M] (A : M)
    {S : Finset VariableName} [h : Module.Declared A S] :
    RestrictedRegion (globalsOfModule A) S :=
  ⟨h.restr⟩

/-- The `glob` of a finitely supported footprint is finitely supported: within the same
variables. -/
theorem Footprint.FinitelySupported.glob {F : Footprint VariableAssignment}
    (hF : F.FinitelySupported) : F.glob.FinitelySupported := by
  letI := variableGranularity
  obtain ⟨vs, hvs⟩ := hF
  refine ⟨vs, ?_⟩
  unfold Footprint.glob
  rw [dif_pos (Footprint.FinitelySupported.isSubGranular ⟨vs, hvs⟩),
    Footprint.IsSubGranular.granularCover_footprint_eq_sSup]
  refine sSup_le fun g ⟨hg, hFg⟩ => ?_
  obtain ⟨w, rfl, -⟩ := hg
  by_contra hle
  apply hFg
  refine hvs.trans (iSup₂_le fun v hv => ?_)
  have hne : v ≠ w := by
    rintro rfl
    exact hle (le_iSup₂_of_le (f := fun v (_ : v ∈ vs) => (GaudisCrypt.varLens v).footprint) v hv
      le_rfl)
  haveI := varLens_disjoint hne
  exact Lens.footprint_le_compl_of_disjoint (GaudisCrypt.varLens v) (GaudisCrypt.varLens w)

/-- Every procedure signature of `holes` has nonempty parameter and result types. -/
def HoleSigs.AllNonempty : HoleSigs → Prop
  | .empty => True
  | .cons s h => ((∀ U ∈ s.params, Nonempty U) ∧ Nonempty s.ret) ∧ h.AllNonempty

theorem HoleSigs.AllNonempty.index {holes : HoleSigs} (h : holes.AllNonempty) :
    ∀ {sig : ProcedureSignature}, HoleIndex holes sig →
      (∀ U ∈ sig.params, Nonempty U) ∧ Nonempty sig.ret
  | _, .zero => h.1
  | _, .succ n => HoleSigs.AllNonempty.index h.2 n

theorem ModuleTypeRep.FirstOrder.proc' (s : ProcedureSignature) :
    (ModuleTypeRep.proc s).FirstOrder := trivial

theorem ModuleTypeRep.FirstOrder.unit' : ModuleTypeRep.unit.FirstOrder := trivial

theorem ModuleTypeRep.FirstOrder.varset' : ModuleTypeRep.varset.FirstOrder := trivial

theorem ModuleTypeRep.FirstOrder.prod' {a b : ModuleTypeRep} (ha : a.FirstOrder)
    (hb : b.FirstOrder) : (ModuleTypeRep.prod a b).FirstOrder := ⟨ha, hb⟩

theorem HoleSigs.AllNonempty.nil : HoleSigs.empty.AllNonempty := trivial

theorem HoleSigs.AllNonempty.cons {s : ProcedureSignature} {h : HoleSigs}
    (hp : ∀ U ∈ s.params, Nonempty U) (hr : Nonempty s.ret) (hh : h.AllNonempty) :
    (HoleSigs.cons s h).AllNonempty := ⟨⟨hp, hr⟩, hh⟩

/-- Discharge `(Module.moduleTypeRep T).FirstOrder` for a literal module type: the constructor
lemmas, unification unfolding the type down to its representation. -/
macro "module_first_order" : tactic =>
  `(tactic| repeat' (first
    | exact ModuleTypeRep.FirstOrder.proc' _
    | exact ModuleTypeRep.FirstOrder.unit'
    | exact ModuleTypeRep.FirstOrder.varset'
    | refine ModuleTypeRep.FirstOrder.prod' ?_ ?_))

/-- Discharge `HoleSigs.AllNonempty holes` for literal signatures: one goal per parameter and
result type, by instance search. -/
macro "holes_nonempty" : tactic =>
  `(tactic| (repeat' (first
      | exact HoleSigs.AllNonempty.nil
      | refine HoleSigs.AllNonempty.cons ?_ ?_ ?_)) <;>
    (try simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff,
      forall_const, and_true]) <;>
    (try and_intros) <;> infer_instance)

/-- **A declared module is EasyCrypt-like** (`Module.ECModule`): its footprint is finitely
supported (every module's is), and over a first-order module type its representability is a theorem
(`Module.representable_of_firstOrder`).  The side conditions are discharged by default for a
module type declared by `moduletype` and its canonical `ext` (each procedure in order). -/
theorem Module.Declared.ecModule {T : Type 1} [IsModule T] {sig : ProcedureSignature}
    (A : Module.Arr T (Module.Proc sig))
    (ext : T → ((Module.moduleTypeRep T).holesApp .empty).Instantiation)
    (hT : (Module.moduleTypeRep T).FirstOrder := by module_first_order)
    (hne : ((Module.moduleTypeRep T).holesApp .empty).AllNonempty := by holes_nonempty)
    (hext : ∀ O, ext O = (Module.moduleTypeRep T).extOf (Module.cast T O) := by
      intro _; rfl) :
    Module.ECModule A ext :=
  ⟨Module.representable_of_firstOrder hT (fun n => hne.index n) ext hext A,
    FVP.fvP_finitelySupported A⟩

/-- A global variable's footprint is finitely supported (one variable): what `Module.Declared`'s
finite support combines with for the modules built from declared ones and the theory's variables. -/
theorem Lens.IsGlobalVar.footprint_finitelySupported {T : Type} (x : Lens T VariableAssignment)
    {v : VariableName} [h : Lens.IsGlobalVar x v] : x.footprint.FinitelySupported := by
  obtain ⟨hT, hx⟩ := h
  cases v
  subst hT
  cases eq_of_heq hx
  exact Footprint.FinitelySupported.varLens _

namespace DeclareModule

open Meta

/-- `c` is a `global_var` or a `module_var`: its value is `varLens …` under the binders of its
implicit arguments (and `module_var`'s `have`s). -/
def isGlobalVar (env : Environment) (c : Name) : Bool := Id.run do
  let some ci := env.find? c | return false
  let some v := ci.value? | return false
  -- under the binders of the implicit arguments and the `have`s of `module_var`
  let rec body : Lean.Expr → Lean.Expr
    | .lam _ _ b _ => body b
    | .letE _ _ _ b _ => body b
    | e@(.app (.app (.app (.app (.const ``letFun _) _) _) _) f) =>
      match f with
      | .lam _ _ b _ => body b
      | _ => e
    | e => e
  return (body v).isAppOf ``varLens

/-- Whether to look into the definition `c` for globals: ours (this file, the examples, the
libraries), not the framework's or mathlib's. -/
def inScope (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    (`GaudisCrypt.Examples).isPrefixOf m || (`GaudisCrypt.Lib).isPrefixOf m

/-- The `global_var`s the code of the definitions `roots` mentions, through the definitions it
uses (EC's `glob` of a concrete module), in the order first met.  Under an alias of a clone
(`Syntax/Clone.lean`), a variable of the clone's theory is the clone's (`SRO.RO.m` for
`SecureRO.RO.m`), nested clones innermost first: the name that elaborates where the clone is used
(the theory's own would need the theory's instance, which a clone does not register). -/
def globalVarsOf (env : Environment) (roots : Array Name) (cap : Nat := 20000) : Array Name :=
  Id.run do
    let mut out : Array Name := #[]
    let mut seen : Std.HashSet (Name × List Name) := {}
    let mut todo : List (Name × List Name) := roots.toList.map (·, [])
    let mut n := 0
    while n < cap do
      match todo with
      | [] => break
      | (c, ctx) :: rest =>
        todo := rest
        n := n + 1
        if seen.contains (c, ctx) then continue
        seen := seen.insert (c, ctx)
        -- an alias of a clone: the declaration it stands for, under that clone (the registry's
        -- record, not the alias's value: the alias of an alias has the theory's declaration
        -- there, past the clones in between)
        if let some (b, k) := (cloneExt.getState env).base.find? c then
          todo := (b, k :: ctx) :: todo
          continue
        if isGlobalVar env c then
          let v := ctx.foldl (fun v k => (cloneRename? env k v).getD v) c
          unless out.contains v do out := out.push v
          continue
        unless inScope env c do continue
        let some ci := env.find? c | continue
        unless ci matches .defnInfo _ do continue
        todo := (ci.value!.getUsedConstants.toList.map (·, ctx)) ++ todo
    return out

open Elab Term in
/-- The restriction `{-X₁, …, -Xₖ}` as a set of variable names, resolved in the current context,
as `declare module` resolves it: a region (a local of type `Finset VariableName`, of
`declare module … with glob R`) itself; a module (a local or a definition) its globals,
`globalsOfModule X`; a global variable `x` itself, `{x.var}`.  A definition that is neither (a
procedure, …): the global variables its code mentions. -/
def restrictionTerm (xs : Array Ident) : Elab.Term.TermElabM (TSyntax `term) := do
  let mut out : Array (TSyntax `term) := #[]
  for x in xs do
    if let some d := (← getLCtx).findFromUserName? x.getId then
      if (← whnfR (← instantiateMVars d.type)).isAppOf ``Finset then
        out := out.push x
      else
        out := out.push (← `(globalsOfModule $x))
      continue
    let c ← Elab.realizeGlobalConstNoOverloadWithInfo x
    let env ← getEnv
    if isGlobalVar env c then
      -- its `x.var`, or (an alias of a clone's variable) the name its instance gives
      let v : TSyntax `term ← if env.contains (c ++ `var) then pure ⟨(mkCIdent (c ++ `var)).raw⟩
        else `(Lens.globalVarName $(mkCIdent c))
      out := out.push (← `((Singleton.singleton $v : Finset VariableName)))
      continue
    let ci ← getConstInfo c
    if (← synthInstance? (mkApp (mkConst ``IsModule) ci.type)).isSome then
      out := out.push (← `(globalsOfModule $(mkCIdent c)))
      continue
    let vars := globalVarsOf env #[c]
    if vars.isEmpty then
      logWarningAt x m!"`{c}` mentions no global variable: the restriction `-{x}` is empty"
    for v in vars do
      let n : TSyntax `term ← if env.contains (v ++ `var) then pure ⟨(mkCIdent (v ++ `var)).raw⟩
        else `(Lens.globalVarName $(mkCIdent v))
      out := out.push (← `((Singleton.singleton $n : Finset VariableName)))
  match out.toList with
  | [] => `((∅ : Finset VariableName))
  | j :: js => js.foldlM (fun acc t => `($acc ∪ $t)) j

end DeclareModule

/-- An argument of the module type in `declare module`: a name or a parenthesized term (so that
the restriction `{-…}` that follows is not read as one more argument). -/
declare_syntax_cat declare_module_arg
syntax ident : declare_module_arg
syntax "(" term ")" : declare_module_arg

/-- `declare module A <: T a₁ … aₙ {-X₁, …, -Xₖ}`: see the module docstring. -/
syntax (name := declareModule) "declare " "module " ident " <: " ident (ppSpace declare_module_arg)*
  (" {" ("-" ident),* "}")? : command

open Elab Command Term Meta DeclareModule in
elab_rules : command
  | `(declare module $A:ident <: $T:ident $args:declare_module_arg* $[{ $[- $xs:ident],* }]?) => do
    let argTs : Array Term ← args.mapM fun
      | `(declare_module_arg| $x:ident) => pure (x : Term)
      | `(declare_module_arg| ($t:term)) => `(($t))
      | _ => throwUnsupportedSyntax
    let ty ← `($T $argTs*)
    let xs := (xs.getD #[])
    -- the restriction, each `-X` resolved in the section's context
    let S ← runTermElabM fun _ => restrictionTerm xs
    elabCommand (← `(variable ($A : $ty) [Module.Declared $A $S]))
    -- EC generalizes every lemma of the section that mentions `A` over the declaration, the
    -- restriction included whether the proof needs it or not
    elabCommand (← `(set_option linter.unusedSectionVars false))

/-- `declare module A <: T a₁ … aₙ {-X₁, …, -Xₖ} with glob R`: `declare module`, and a region `R`
above `A`'s footprint, restricted like `A` (`{-R}` names it in a restriction): see the module
docstring. -/
syntax (name := declareModuleGlob) "declare " "module " ident " <: " ident
  (ppSpace declare_module_arg)* (" {" ("-" ident),* "}")? " with " "glob " ident : command

open Elab Command Term Meta DeclareModule in
elab_rules : command
  | `(declare module $A:ident <: $T:ident $args:declare_module_arg* $[{ $[- $xs:ident],* }]?
      with glob $R:ident) => do
    let argTs : Array Term ← args.mapM fun
      | `(declare_module_arg| $x:ident) => pure (x : Term)
      | `(declare_module_arg| ($t:term)) => `(($t))
      | _ => throwUnsupportedSyntax
    let ty ← `($T $argTs*)
    let xs := (xs.getD #[])
    let S ← runTermElabM fun _ => restrictionTerm xs
    elabCommand (← `(variable ($A : $ty) [Module.Declared $A $S]
      {$R : Finset VariableName} [Module.ECGlob $A $R] [RestrictedRegion $R $S]))
    elabCommand (← `(set_option linter.unusedSectionVars false))

open Lean Meta Elab Tactic in
/-- **`clear_decl_hyps`**: clear the hypotheses that state a declared module's restrictions
(`Module.Declared A S`, `RestrictedRegion R S`, `Module.ECGlob A R`: instances that
`declare module` puts in the context), where nothing depends on them.

For the closers, in front of `simp_all`: it simplifies every hypothesis, and a restriction is a
union of dozens of sets that it can do nothing with (measured: 4 s per call under
`SHA3Security.ec`'s adversary, in every `auto`; 7 s per call under `SHA3OSecurity.ec`'s, in
`sim`'s closer before it cleared them).  Only where the goal is then closed or the step undone:
the footprint tactics need these hypotheses. -/
elab "clear_decl_hyps" : tactic => liftMetaTactic1 fun g => g.withContext do
  let classes : List Name := [``Module.Declared, ``RestrictedRegion, ``Module.ECGlob]
  let mut g := g
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    let some c := ty.getAppFn.constName? | continue
    unless classes.contains c do continue
    g ← g.tryClear d.fvarId
  return some g

end GaudisCrypt
