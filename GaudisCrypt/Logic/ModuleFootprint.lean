import GaudisCrypt.Logic.ConcreteFootprint
import GaudisCrypt.Logic.DeclareModule

/-!
# Footprints of concrete modules, read off their code

EasyCrypt reads a concrete module's globals off its code: no lemma states what `Bounder` or
`D1(A)` touches.  Here the same, for the footprint solver:

* `fp_disjoint` (this file's elaborator, extending `Logic/FootprintSolver.lean`'s): a concrete
  `module` `M` with no `@[fp_bound]` bound is bounded by the globals its code mentions
  (`DeclareModule.globalVarsOf`, through the modules and definitions it uses) and the abstract
  modules among its Lean arguments, `FVP.fvP M ≤ FVP.fvP A ⊔ (Lens.pair x₁ (… xₙ)).footprint`,
  proven by `fp_module`;
* `fp_finite`: `F.FinitelySupported` for a join of module footprints and variables (every
  module's footprint is, `FVP.fvP_finitelySupported`);
* `ec_module`: `Module.ECModule D ext` for a concrete `D` over a first-order module type, its
  representability `Module.representable_of_firstOrder`, its finite support `fp_finite`.
-/

namespace GaudisCrypt.ModuleFootprint

open Lean Meta Elab Tactic

/-- `c` is a `module` (its definition mentions procedures `c.f`, `isModuleProc`). -/
def isModule (env : Environment) (c : Name) : Bool := Id.run do
  let some ci := env.find? c | return false
  let some v := ci.value? | return false
  return v.getUsedConstants.any fun d => d.getPrefix == c && isModuleProc env d

/-- The constant `v` applied to the arguments `named` by its binders' names, its other implicit
arguments by unification and its instances by search: a variable of a cloneable theory at a
module's arguments.  `none` where an explicit binder is not among `named`, or nothing matched. -/
def applyAtNamed (v : Name) (named : Array (Name × Lean.Expr)) : MetaM (Option Lean.Expr) := do
  let mut e ← mkConstWithFreshMVarLevels v
  let mut ty ← inferType e
  let mut used := false
  let mut insts : Array Lean.Expr := #[]
  repeat
    let .forallE n d b bi ← whnf ty | break
    if let some (_, a) := named.find? (·.1 == n) then
      if ← isDefEq d (← inferType a) then
        e := mkApp e a; ty := b.instantiate1 a; used := true; continue
    if bi.isExplicit then return none
    let m ← mkFreshExprMVar d
    if bi.isInstImplicit then insts := insts.push m
    e := mkApp e m; ty := b.instantiate1 m
  unless used do return none
  for m in insts do
    unless ← m.mvarId!.isAssigned do
      let some i ← synthInstance? (← instantiateMVars (← inferType m)) | return none
      unless ← isDefEq m i do return none
  let r ← instantiateMVars e
  return if r.hasMVar then none else some r

/-- Run `k` in the local context cut down to what a statement about the module `M` can rest on:
the variables of `M`, the local instances, the variables of their types, and the hypotheses that
are about these variables only.

For the bounds read off the code: `fp_module` is a tactic script with tactic blocks nested in
its terms, and Lean, before it runs such a block, shares the terms of the block's whole context
(`instantiateMVarDeclMVars`, a pass over every hypothesis).  In a proof about programs the
context holds their code, the invariants and the memories, and the pass takes a third of a
second, for every block.  A module's bound rests on none of that. -/
def withModuleContext {α : Type} (M : Lean.Expr) (k : MetaM α) : MetaM α := do
  let lctx ← getLCtx
  let insts ← getLocalInstances
  -- the variables: those of `M` and of the local instances, and those of their types
  let mut s : CollectFVars.State := collectFVars {} M
  for i in insts do s := collectFVars s i.fvar
  let mut i := 0
  while i < s.fvarIds.size do
    if let some d := lctx.find? s.fvarIds[i]! then
      s := collectFVars s (← instantiateMVars d.type)
      if let some v := d.value? then s := collectFVars s (← instantiateMVars v)
    i := i + 1
  -- the hypotheses about them only (in the order of the context)
  let mut keep := s.fvarSet
  let mut lctx' := lctx
  for d in lctx do
    if keep.contains d.fvarId then continue
    let t ← instantiateMVars d.type
    let about := !d.isImplementationDetail && d.value?.isNone && !t.hasMVar &&
      (!t.hasFVar || (t.find? fun e => e.isFVar && !keep.contains e.fvarId!).isNone)
    if about && (← isProp t) then keep := keep.insert d.fvarId
    else lctx' := lctx'.erase d.fvarId
  withLCtx lctx' insts k

/-- A bound `FVP.fvP M ≤ B` for the concrete module `M` (a `module` applied to its Lean
arguments): `B` the footprint of its abstract module argument (at most one) and of the globals of
its code, proven by `fp_module` (in the context `withModuleContext` leaves). -/
def concreteBound (M : Lean.Expr) : MetaM (Option Lean.Expr) :=
    StepProfile.step "fp: concrete bound" do
  let M ← instantiateMVars M
  withModuleContext M do
  let env ← getEnv
  -- `Module.proc p` unfolded (`⟨(ModuleExpression.proc p).reduce, …⟩`, what a solver leaves
  -- after unfolding definitions): folded back, by definition
  let M ← do
    if M.isAppOfArity ``Module.mk 4 then
      let e := M.getArg! 1
      if e.isAppOfArity ``ModuleExpression.reduce 1 && e.appArg!.isAppOf ``ModuleExpression.proc then
        if let some M' ← observing? (mkAppM ``Module.proc #[e.appArg!.appArg!]) then
          pure M' else pure M
      else pure M
    else pure M
  -- a `module`'s procedure as a procedure module, `Module.proc (X.f.procedure args)` (what a
  -- call inside inlined code names): read off `X.f.procedure`'s code, at `args`
  let (hd, hdArgs) ← do
    if M.isAppOf ``Module.proc then
      let P := M.appArg!
      let some c := P.getAppFn.constName? | return none
      unless c.getString! == "procedure" && env.contains c.getPrefix do return none
      pure (P.getAppFn, P.getAppArgs)
    else pure (M.getAppFn, M.getAppArgs)
  let some c := hd.constName? | return none
  -- an alias of a clone stands for the theory's module; a `module`'s procedure (`X.f`, ordinary
  -- or an alias) is bounded as a module is
  let b := cloneBase env c
  unless M.isAppOf ``Module.proc || isModule env b || isModuleProc env b do
    return none
  -- the abstract modules among the explicit arguments
  let binfos ← forallTelescope (← getConstInfo c).type fun xs _ =>
    xs.mapM fun x => x.fvarId!.getBinderInfo
  let mut mods : Array Lean.Expr := #[]
  -- the global variables passed as lens arguments (`RO.asRO … RO.m`): the module's code writes
  -- its parameter, which is them
  let mut argLenses : Array Lean.Expr := #[]
  for a in hdArgs, bi in binfos do
    if bi.isExplicit then
      if let some fa ← observing? (mkAppM ``FVP.fvP #[a]) then mods := mods.push fa
      else if let some d := a.getAppFn.constName? then
        if DeclareModule.isGlobalVar env d then argLenses := argLenses.push a
  if mods.size > 1 then return none
  let vars := DeclareModule.globalVarsOf env #[c]
  -- the module's arguments by their binders' names: a variable of a cloneable theory
  -- (`Syntax/Theory.lean`) is applied to the module's types and parameter package
  let named ← forallTelescope (← getConstInfo c).type fun xs _ =>
    (xs.zip hdArgs).mapM fun (x, a) => return ((← x.fvarId!.getDecl).userName, a)
  Term.TermElabM.run' do
    -- the variables, their implicit arguments (the theory's types) by unification and instances
    let lenses ← vars.mapM fun v => do
      if let some e ← applyAtNamed v named then return e
      let e ← Term.elabTerm (mkCIdent v) none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let lenses := lenses ++ argLenses.filter fun a => !lenses.contains a
    let lensT ← match lenses.back? with
      | none => pure none
      | some last => do
        let mut acc ← Term.exprToSyntax last
        for l in (lenses.pop).reverse do
          acc ← `(Lens.pair $(← Term.exprToSyntax l) $acc)
        pure (some acc)
    let L? ← lensT.mapM fun t => do
      let e ← Term.elabTerm t none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let varsB ← L?.mapM fun L => mkAppM ``Lens.footprint #[L]
    let B ← match mods[0]?, varsB with
      | some m, some v => mkAppM ``Max.max #[m, v]
      | some m, none => pure m
      | none, some v => pure v
      | none, none => do
        -- a module with no globals at all (`RF(R)`, its procedures `R`'s): `⊥`, elaborated (the
        -- universe levels of `Footprint VariableAssignment` are not `0`)
        let e ← Term.elabTerm (← `((⊥ : Footprint VariableAssignment))) none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
    let goal ← mkAppM ``LE.le #[← mkAppM ``FVP.fvP #[M], B]
    let mv ← mkFreshExprSyntheticOpaqueMVar goal
    let tac ← match lensT with
      | some t => `(tactic| fp_module $t)
      | none => `(tactic| fp_module)
    -- without error recovery: a goal `fp_module` cannot close is a failure here, not a `sorry`
    -- in a bound that is then cached (and an error logged in the caller's proof); `SimLast(S)`,
    -- its argument's variables met in its code, was one
    let log ← Core.getMessageLog
    Core.resetMessageLog
    try
      let gs ← try Term.withoutErrToSorry <| Tactic.run mv.mvarId! (withoutRecover (evalTactic tac))
        catch _ => return none
      unless gs.isEmpty do return none
      if (← Core.getMessageLog).hasErrors then return none
      let pf ← instantiateMVars mv
      if pf.hasSorry then return none
      return some pf
    finally
      Core.setMessageLog log

/-- The modules found to have no bound read off their code, kept for the file (as the bounds
are): closed ones (a module with a free variable is the same module only within its proof). -/
initialize noBoundCache : IO.Ref (Std.HashSet (Lean.Expr × UInt64)) ← IO.mkRef {}

/-- `concreteBound`, each module bounded once for a file: `concreteBound` is slow (`fp_module`
over the module's code, seconds for a module of SHA-3), and the same modules are asked for in
every proof.  The bound is an answer of `ProofMemo.memoOnce` (the question: the module; found
by one proof at a time, the others waiting for it): kept closed
over the module's variables and the hypotheses the proof uses, so that it serves the other proofs
of the file about the same module, and with the auxiliary lemmas `fp_module` made replaced by
their proofs, so that it stays good when the attempt it was found in is undone. -/
def cachedBound : FootprintSolver.BoundHook := fun M => do
  let M ← instantiateMVars M
  let closed := !M.hasFVar && !M.hasMVar
  let run ← ProofMemo.runTag
  if closed && (← noBoundCache.get).contains (M, run) then
    StepProfile.count "fp: no bound, found before"
    return none
  -- the question "a bound of `M`", as a term: the answer proves `FVP.fvP M ≤ B` for some `B`
  let question := mkApp (mkConst `GaudisCrypt.ModuleFootprint.cachedBound.question) M
  try
    let pf ← ProofMemo.memoOnce ProofMemo.boundsInFlight ProofMemo.boundTable question
        FootprintSolver.restrictionLike (inlineAux := true) do
      -- (in the table of steps, by module: which modules are read, and how often)
      let name := s!"fp: the code of {M.getAppFn.constName?.getD .anonymous}"
      let some pf ← StepProfile.step name (concreteBound M)
        | throwError "no bound read off the code of{indentExpr M}"
      pure pf
    return some pf
  catch e =>
    if e.isRuntime then throw e
    if closed then noBoundCache.modify (·.insert (M, run))
    return none

/-- The footprints read off the code, for every caller of the solver. -/
initialize FootprintSolver.defaultBoundHook.set cachedBound

/-- A proof of `F.FinitelySupported`: a join of variables (`global_var`s, `module_var`s, pairs of
them) and module footprints (every module's is: `FVP.fvP_finitelySupported`), else from a
hypothesis (`Module.ECModule`), built by the module combinators, or concrete (`hook`). -/
partial def finite (hook : FootprintSolver.BoundHook) (F : Lean.Expr) (fuel : Nat := 64) :
    MetaM Lean.Expr := do
  if fuel == 0 then throwError "fp_finite: gave up on{indentExpr F}"
  let F ← instantiateMVars F
  -- within the slots of finitely many variables (every module is, `FVP.fvP_le_globals`)
  if let some pf ← observing? (do
      let (G, pf) ← RestrictionSolver.bound F
      mkAppM ``Footprint.FinitelySupported.mono
        #[pf, ← mkAppM ``varsFootprint_finitelySupported #[G]]) then
    return pf
  let viaBound (pf : Lean.Expr) : MetaM Lean.Expr := do
    let_expr LE.le _ _ _ B := ← inferType pf | throwError "fp_finite: not a bound"
    mkAppM ``Footprint.FinitelySupported.mono #[pf, ← finite hook B (fuel - 1)]
  if let some (a, b) := FootprintSolver.sup? F then
    return ← mkAppM ``Footprint.FinitelySupported.sup
      #[← finite hook a (fuel - 1), ← finite hook b (fuel - 1)]
  if F.isAppOf ``Bot.bot then return mkConst ``Footprint.FinitelySupported.bot
  if F.isAppOf ``Lens.footprint then
    let x := F.appArg!
    if x.isAppOf ``Lens.pair then
      -- the pair's own disjointness instance (`mkAppM` leaves a trailing instance argument)
      let pf ← mkAppM ``le_of_eq #[← mkAppOptM ``Footprint.lens_pair
        #[none, none, none, x.getArg! 3, x.getArg! 4, x.getArg! 5]]
      return ← viaBound pf
    -- `{v} [Lens.IsGlobalVar x v]` after `x`: the instance (its `outParam` `v`) by search
    return ← mkAppOptM ``Lens.IsGlobalVar.footprint_finitelySupported #[none, x, none, none]
  if let some pf ← observing? (FootprintSolver.finitelySupported F) then return pf
  let_expr FVP.fvP _ _ M := F | throwError "fp_finite: cannot show finite support of{indentExpr F}"
  -- a module with an `@[fp_bound]` bound (as `fp_disjoint`: matched at reducible transparency)
  for lem in ← labelled `fp_bound do
    let s ← saveState
    try
      let c ← mkConstWithFreshMVarLevels lem
      let (args, binfos, bty) ← forallMetaTelescope (← inferType c)
      let_expr LE.le _ _ L _ := bty | failure
      unless ← withReducible (isDefEq L F) do failure
      for a in args, bi in binfos do
        if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
          a.mvarId!.assign (← synthInstance (← inferType a))
      return ← viaBound (← instantiateMVars (mkAppN c args))
    catch _ => s.restore
  let M ← whnfCore M
  if M.isAppOfArity ``Module.app 6 then
    return ← viaBound (← mkAppM ``FVP.fvP_app #[M.getArg! 4, M.getArg! 5])
  if M.isAppOfArity ``Module.pair 6 then
    return ← viaBound (← mkAppM ``le_of_eq #[← mkAppM ``FVP.fvP_pair #[M.getArg! 4, M.getArg! 5]])
  -- the combinators a module type's constructor and accessors unfold to (as `fp_disjoint`)
  if M.isAppOfArity ``Module.pair' 4 then
    return ← viaBound
      (← mkAppM ``le_of_eq #[← mkAppM ``FVP.fvP_pair' #[M.getArg! 2, M.getArg! 3]])
  for (c, n, lem) in [(``Module.fst, 5, ``FVP.fvP_fst), (``Module.snd, 5, ``FVP.fvP_snd),
      (``Module.fst', 3, ``FVP.fvP_fst'), (``Module.snd', 3, ``FVP.fvP_snd')] do
    if M.isAppOfArity c n then
      return ← viaBound (← mkAppM lem #[M.getArg! (n - 1)])
  -- a typed module without parameters (a `Module.pair` of its procedures): its procedures first
  if let some M' ← unfoldDefinition? M then
    if M'.isAppOf ``Module.pair then
      let pf ← finite hook (← mkAppM ``FVP.fvP #[M']) (fuel - 1)
      return ← mkExpectedTypeHint pf (← mkAppM ``Footprint.FinitelySupported #[F])
  if let some pf ← hook M then return ← viaBound pf
  let some M' ← unfoldDefinition? M
    | throwError "fp_finite: no finite support for{indentExpr F}"
  let pf ← finite hook (← mkAppM ``FVP.fvP #[M']) (fuel - 1)
  mkExpectedTypeHint pf (← mkAppM ``Footprint.FinitelySupported #[F])

/-- `fp_disjoint` on the goal `g`, with the footprints of concrete modules read off their code
(see the module docstring). -/
def fpDisjoint (g : MVarId) : MetaM Unit := g.withContext do
  -- against nothing (`F ≤ ⊥ᶜ`, a module declared without restriction, EC's `A <: Adv`):
  -- always, by `⊥ ≤ Fᶜ`; read off the goal's syntax, so the other goals pay nothing
  let ty ← instantiateMVars (← g.getType)
  if let some (_, _, F, rhs) := ty.app4? ``LE.le then
    if let some (_, _, S) := rhs.app3? ``Compl.compl then
      if S.isAppOf ``Bot.bot then
        g.assign (← mkAppM ``Iff.mpr #[← mkAppM ``Footprint.le_compl_comm #[F, S],
          ← mkAppOptM ``bot_le #[none, none, none, ← mkAppM ``Compl.compl #[F]]])
        return
  FootprintSolver.solveMemo ProofMemo.disjointTable g cachedBound

/-- `fp_finite` on the goal `g` (see the module docstring). -/
def fpFinite (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Footprint.FinitelySupported 1 do
    throwError "fp_finite: expected `F.FinitelySupported`, got{indentExpr ty}"
  g.assign (← ProofMemo.memo ProofMemo.finiteTable ty FootprintSolver.restrictionLike
    (finite cachedBound ty.appArg!) (inlineAux := true))

end ModuleFootprint

open Lean Meta Elab Tactic ModuleFootprint in
/-- `fp_disjoint`, with the footprints of concrete modules read off their code (see the module
docstring). -/
elab_rules : tactic
  | `(tactic| fp_disjoint) => liftMetaFinishingTactic fpDisjoint

open Lean Elab Tactic ModuleFootprint in
/-- `fp_finite`: close `F.FinitelySupported` (see the module docstring). -/
elab "fp_finite" : tactic => liftMetaFinishingTactic fpFinite

/-! ## Without a tactic block

Where `fp_disjoint` or `fp_finite` stands as a tactic block of its own inside a term or as
`simp`'s discharger, Lean runs it by `Term.runTactic`, which first shares the terms of the whole
context the block is in (`instantiateMVarDeclMVars`: a pass over every hypothesis).  In a proof
about programs that pass takes about half a second, and the answer itself is found in a
millisecond (it is in the table, `ProofMemo`): of the CPU time of `SHA3OSecurity`, 22% was that
pass.  The two elaborators below ask the solver directly, in the same context, for the same
answer.  `set_option ec.direct false` turns them off. -/

namespace ModuleFootprint

open Lean Meta Elab Tactic

/-- The solver a tactic block stands for, if it is `fp_disjoint` or `fp_finite` alone. -/
def soleSolver? (seq : Syntax) : Option (MVarId → MetaM Unit) :=
  match seq with
  | `(tacticSeq| fp_disjoint) => some fpDisjoint
  | `(tacticSeq| fp_finite) => some fpFinite
  | _ => none

/-- `fp_disjoint` as `simp`'s discharger: a proof of the side condition `e`, or `none`.  As the
tactic block run by `simp` (`Lean.Elab.Tactic.tacticToDischarge`): a failure is `none`, a proof
with a metavariable left is `none`, and the metavariable context is as it was afterwards. -/
def fpDischarge (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let saved ← get
  try
    let m ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars e) `simp.discharger
    fpDisjoint m.mvarId!
    let r ← instantiateMVars m
    return if r.hasExprMVar then none else some r
  catch _ => return none
  finally set saved

/-- **`simp (disch := fp_disjoint) …`, the side conditions answered by the solver directly**:
Lean's `simp` (`Lean.Elab.Tactic.evalSimp`) with the discharger a function, not a tactic block.
Any other `simp` is left to Lean. -/
@[tactic Lean.Parser.Tactic.simp] def evalSimpDischFpDisjoint : Tactic := fun stx => do
  -- "simp" optConfig (discharger)? (" only")? (" [" … "]")? (location)?
  unless ProofMemo.ec.direct.get (← getOptions) && stx[2].getNumArgs == 1 do throwUnsupportedSyntax
  let `(tacticSeq| fp_disjoint) := stx[2][0][3] | throwUnsupportedSyntax
  withMainContext do withSimpDiagnostics do
    let r ← mkSimpContext (stx.setArg 2 mkNullNode) (eraseLocal := false)
    if r.ctx.config.suggestions then
      throwError "+suggestions requires using simp? instead of simp"
    let stats ← withLoopChecking r do
      simpLocation r.ctx r.simprocs (some fun e => fpDischarge e) (expandOptLocation stx[5])
    if tactic.simp.trace.get (← getOptions) then
      traceSimpCall stx stats.usedTheorems
    else if Linter.getLinterValue linter.unusedSimpArgs (← Linter.getLinterOptions) then
      withRef stx do
        warnUnusedSimpArgs r.simpArgs stats.usedTheorems
    return stats.diag

/-- **`by fp_disjoint` and `by fp_finite` inside a term a tactic builds, answered when the term
is elaborated**: once the type asked for is known, the solver's proof is the term.  While the
type has a metavariable the question is put off, and where it cannot be put off any longer the
block is Lean's.  A block written in a proof script (its `by` has a position in the file) is
left to Lean as well: the editor shows its goal. -/
@[term_elab Lean.Parser.Term.byTactic] def elabByFootprintSolver : Term.TermElab :=
    fun stx expectedType? => do
  unless ProofMemo.ec.direct.get (← getOptions) do throwUnsupportedSyntax
  if stx[0].getHeadInfo matches .original .. then throwUnsupportedSyntax
  let some solve := soleSolver? stx[1] | throwUnsupportedSyntax
  let some ty := expectedType? | throwUnsupportedSyntax
  let ty ← instantiateMVars ty
  if ty.hasExprMVar then
    Term.tryPostpone
    throwUnsupportedSyntax
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  solve m.mvarId!
  instantiateMVars m

end ModuleFootprint

/-- `ec_module`: close `Module.ECModule D ext` for a module `D` over a first-order module type
whose `ext` is the canonical one (see the module docstring). -/
macro "ec_module" : tactic => `(tactic|
  exact ⟨Module.representable_of_firstOrder (by module_first_order)
    (fun n => (by holes_nonempty : HoleSigs.AllNonempty _).index n) _ (fun _ => rfl) _,
    by fp_finite⟩)

end GaudisCrypt
