import GaudisCrypt.Syntax.ExpressionSyntax

/-!
# `procedure_within`: the global variables of a procedure

A `ProcedureWithHoles` carries the set `globals` of the global variables its code touches (callees
included, holes excluded), and proofs `body_within`/`return_val_within` that it touches no others
(`StmtWithHoles.Within (varsetLens ↑globals)`).  `procedure_within` proves them, rule by rule
(the rules are in `Language/Programs.lean`): a statement former at a time, the procedures called
(whose `globals` must be among the variables), the l-values (local variables, global variables
in the set, pairs of them) and the expressions (reads of local variables and of global variables
in the set).  It sees through global variables and the user's lens- and statement-valued
definitions.  It is the default of the two fields, so a procedure written out with its
`globals` needs no proof.

`procedure_globals_eq` proves two procedures' `globals` equal (as sets), for the `module`
command's lemmas about instantiated procedures.

This file needs no more than the expression syntax, so that files which do not import the
statement syntax (where `proc` is a keyword) can write procedures out too.
-/

namespace GaudisCrypt

universe u

namespace ProcedureWithin

theorem intoLocal_get {a : Type} (L : Lens a VariableAssignment) (σ : ProgramState) :
    L.intoLocal.get σ = L.get σ.locals := rfl

theorem intoGlobal_get {a : Type} (L : Lens a VariableAssignment) (σ : ProgramState) :
    L.intoGlobal.get σ = L.get σ.globals := rfl

theorem chain_globalL_get {a : Type} (L : Lens a VariableAssignment) (σ : ProgramState) :
    (ProgramState.globalL.chain L).get σ = L.get σ.globals := rfl

theorem chain_localL_get {a : Type} (L : Lens a VariableAssignment) (σ : ProgramState) :
    (ProgramState.localL.chain L).get σ = L.get σ.locals := rfl

theorem liftLens_global {Ω : Type u} {X : Lens Ω VariableAssignment} {a : Type}
    {L : Lens a VariableAssignment} (h : L.intoGlobal.Within X) : (liftLens L).Within X := h.2

theorem liftLens_state {Ω : Type u} {X : Lens Ω VariableAssignment} {a : Type}
    {L : Lens a ProgramState} (h : L.Within X) : (liftLens L).Within X := h.2

open Lean Meta Elab Tactic

/-- `c` is a global variable declared by `global_var` (it has the key theorem `c.key_eq`). -/
def isGlobalVar (env : Environment) (c : Name) : Bool := env.contains (c ++ `key_eq)

/-- Close a goal `v ∈ ↑G` or `↑C ⊆ ↑G`, `G` a union of literal sets and `globals` of procedures. -/
def closeMembership (g : MVarId) : TacticM Unit := do
  let gs ← evalTacticAt (← `(tactic| first
    | (simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, true_or, or_true]; done)
    | (refine Finset.coe_subset.2 fun _w hw => ?_
       simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hw, true_or,
         or_true]; done)
    | simp [*])) g
  unless gs.isEmpty do throwError "procedure_within: could not show{indentExpr (← g.getType)}"

/-- Close `Getter.Within (varsetLens ↑G) e`, a read of local variables and of global variables in
`G`: unfold the reads to the slots, and replace each global slot of the changed globals by the
same slot of the original ones. -/
def closeRead (g : MVarId) : TacticM Unit := do
  let gs ← evalTacticAt (← `(tactic| (
    intro _g _σ hg
    have hg' := varsetLens_get_eq_iff.1 hg
    clear hg
    try simp only [eval_getter_global, eval_getter_full, eval_lens_global, eval_lens_full,
      varLens_get, intoLocal_get, intoGlobal_get, chain_globalL_get, chain_localL_get,
      allGlobals_get]
    try simp (disch := simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, true_or,
      or_true]) only [hg']
    try rfl))) g
  unless gs.isEmpty do
    throwError "procedure_within: could not show that the expression reads only the declared \
      globals:{indentExpr (← g.getType)}"

/-- The lens-valued definitions `procedure_within` sees through: the global variables, their
names `x.var`, and the user's lenses into the globals or the program state (`def roG :=
ProgramState.globalL.chain random_oracle_state`), but not the lenses of the framework, which the
rules are about. -/
def unfoldable (env : Environment) (c : Name) : MetaM Bool := do
  if isGlobalVar env c then return true
  if let .str p "var" := c then
    if isGlobalVar env p then return true
  if [``varLens, ``localVarLens, ``Lens.intoLocal, ``Lens.intoGlobal, ``Lens.chain, ``Lens.pair,
      ``ProgramState.globalL, ``ProgramState.localL, ``varsetLens, ``liftLens].contains c then
    return false
  let some info := env.find? c | return false
  unless info.hasValue && !(isInstanceCore env c) do return false
  -- a lens into the globals or the program state, possibly after parameters
  let ty ← forallTelescopeReducing info.type fun _ b => whnfR b
  return ty.isAppOfArity ``Lens 2 &&
    (ty.appArg!.isConstOf ``VariableAssignment || ty.appArg!.isConstOf ``ProgramState)

/-- The goal with the global variables of its target unfolded to their slots (`varLens v`), and
the user's lens definitions to what they stand for (`unfoldable`). -/
partial def unfoldGlobals (g : MVarId) (fuel : Nat := 8) : MetaM MVarId := do
  let env ← getEnv
  let ty ← instantiateMVars (← g.getType)
  let mut cs : Std.HashSet Name := {}
  for c in ty.getUsedConstants do
    if ← unfoldable env c then cs := cs.insert c
  if cs.isEmpty || fuel == 0 then return g
  -- again, for what the definitions stand for (an alias `PRPi.m := RP.m …` of a variable)
  unfoldGlobals (← g.replaceTargetDefEq (← deltaExpand ty cs.contains)) (fuel - 1)

/-- Apply `lem` to `g`, returning the new goals. -/
def applyLemma (g : MVarId) (lem : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels lem)

/-- Prove a `Within` goal of `procedure_within`, rule by rule. -/
partial def solve (g : MVarId) : TacticM Unit := g.withContext do
  let g ← unfoldGlobals g
  let ty ← instantiateMVars (← g.getType)
  let fn := ty.getAppFn
  let some c := fn.constName? | throwError "procedure_within: unexpected goal{indentExpr ty}"
  let next (lem : Name) : TacticM Unit := do
    for g' in ← applyLemma g lem do solve g'
  match c with
  | ``StmtWithHoles.Within =>
    let s ← whnfCore ty.appArg!
    let g ← g.replaceTargetDefEq (mkApp ty.appFn! s)
    let next (lem : Name) : TacticM Unit := do
      for g' in ← applyLemma g lem do solve g'
    match s.getAppFn.constName? with
    | some ``StmtWithHoles.skip => next ``StmtWithHoles.within_skip
    | some ``StmtWithHoles.sample => next ``StmtWithHoles.within_sample
    | some ``StmtWithHoles.assign => next ``StmtWithHoles.within_assign
    | some ``StmtWithHoles.call' => next ``StmtWithHoles.within_call'
    | some ``StmtWithHoles.call => next ``StmtWithHoles.within_call
    | some ``StmtWithHoles.hole => next ``StmtWithHoles.within_hole
    | some ``StmtWithHoles.seq => next ``StmtWithHoles.within_seq
    | some ``StmtWithHoles.ifThenElse => next ``StmtWithHoles.within_ifThenElse
    | some ``StmtWithHoles.while => next ``StmtWithHoles.within_while
    | some ``ProcedureWithHoles.body => next ``ProcedureWithHoles.body_within_of_subset
    | _ =>
      -- a statement named by a definition: its body
      let s' ← if s.getAppFn.isConst then unfoldDefinition? s else pure none
      let some s' := s'
        | throwError "procedure_within: cannot show that the statement touches only the \
            declared globals:{indentExpr s}"
      solve (← g.replaceTargetDefEq (mkApp ty.appFn! s'))
  | ``Getter.Within =>
    let e ← whnfCore ty.appArg!
    if e.isAppOf ``ProcedureWithHoles.return_val then
      next ``ProcedureWithHoles.return_val_within_of_subset
    else if e.isAppOf ``Lens.toGetter then
      let g ← g.replaceTargetDefEq (mkApp ty.appFn! e)
      for g' in ← applyLemma g ``Lens.Within.getter do solve g'
    else
      closeRead (← g.replaceTargetDefEq (mkApp ty.appFn! e))
  | ``Setter.Within =>
    let x ← whnfCore ty.appArg!
    let g ← g.replaceTargetDefEq (mkApp ty.appFn! x)
    let next (lem : Name) : TacticM Unit := do
      for g' in ← applyLemma g lem do solve g'
    match x.getAppFn.constName? with
    | some ``Setter.throwaway => next ``Setter.within_throwaway
    | some ``resetSetter => next ``Setter.within_resetSetter
    | some ``Lens.toSetter => next ``Lens.Within.setter
    | some ``liftLens =>
      let L := x.appArg!
      let Lty ← whnfR (← inferType L)
      if Lty.appArg!.isConstOf ``VariableAssignment then next ``liftLens_global
      else next ``liftLens_state
    | _ =>
      -- a setter named by a definition: its body
      if x.getAppFn.isConst then
        if let some x' ← unfoldDefinition? x then
          return ← solve (← g.replaceTargetDefEq (mkApp ty.appFn! x'))
      -- a written-out setter that writes nothing
      let gs ← try evalTacticAt (← `(tactic| exact Setter.within_throwaway)) g
        catch _ => throwError "procedure_within: cannot show that the write touches only the \
          declared globals:{indentExpr x}"
      unless gs.isEmpty do throwError "procedure_within: cannot show that the write touches \
        only the declared globals:{indentExpr x}"
  | ``Lens.Within =>
    -- `Lens.Within L X`: `L` is the argument before the last
    let args := ty.getAppArgs
    let L ← whnfR args[args.size - 2]!
    let g ← g.replaceTargetDefEq (mkAppN fn (args.set! (args.size - 2) L))
    let next (lem : Name) : TacticM Unit := do
      for g' in ← applyLemma g lem do solve g'
    let isChain (base : Name) : Bool :=
      L.isAppOfArity ``Lens.chain 5 && (L.getArg! 3).isConstOf base
    match L.getAppFn.constName? with
    | some ``Lens.intoLocal => next ``Lens.within_intoLocal
    | some ``Lens.pair => next ``Lens.Within.pair
    | some ``Lens.chain =>
      if isChain ``ProgramState.localL then next ``Lens.within_intoLocal
      else if isChain ``ProgramState.globalL then
        let L₀ ← whnfR L.appArg!
        if L₀.isAppOf ``varLens then
          for g' in ← applyLemma g ``Lens.within_intoGlobal_varLens do closeMembership g'
        else if L₀.isAppOf ``Lens.pair then next ``Lens.Within.intoGlobal_pair
        else throwError "procedure_within: cannot show that the variable is among the declared \
          globals:{indentExpr L₀}"
      else throwError "procedure_within: cannot show that the variable touches only the \
        declared globals:{indentExpr L}"
    | some ``Lens.intoGlobal =>
      let L₀ ← whnfR L.appArg!
      if L₀.isAppOf ``varLens then
        for g' in ← applyLemma g ``Lens.within_intoGlobal_varLens do closeMembership g'
      else if L₀.isAppOf ``Lens.pair then next ``Lens.Within.intoGlobal_pair
      else throwError "procedure_within: cannot show that the variable is among the declared \
        globals:{indentExpr L₀}"
    | _ => throwError "procedure_within: cannot show that the variable touches only the \
        declared globals:{indentExpr L}"
  | ``LE.le | ``HasSubset.Subset | ``Membership.mem => closeMembership g
  | _ => throwError "procedure_within: unexpected goal{indentExpr ty}"

end ProcedureWithin

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| procedure_within) => do
    ProcedureWithin.solve (← getMainGoal)
    setGoals []

open Lean Meta in
/-- `s.holeGlobals inst` worked out for a statement `s` written out (or named by definitions): the
union of the `globals` of `inst.lookup n` over the holes `n` of `s`. -/
partial def evalHoleGlobals (ty inst s : Lean.Expr) : MetaM Lean.Expr := do
  let s ← whnf s
  let args := s.getAppArgs
  let empty := mkAppOptM ``EmptyCollection.emptyCollection #[some ty, none]
  let union (a b : Lean.Expr) : MetaM Lean.Expr := do
    mkAppM ``Max.max #[← evalHoleGlobals ty inst a, ← evalHoleGlobals ty inst b]
  match s.getAppFn.constName? with
  | some ``StmtWithHoles.hole =>
    mkAppM ``ProcedureWithHoles.globals #[← mkAppM ``HoleSigs.Instantiation.lookup #[inst, args[2]!]]
  | some ``StmtWithHoles.seq => union args[1]! args[2]!
  | some ``StmtWithHoles.ifThenElse => union args[2]! args[3]!
  | some ``StmtWithHoles.while => evalHoleGlobals ty inst args[2]!
  | some ``StmtWithHoles.skip | some ``StmtWithHoles.sample | some ``StmtWithHoles.call' => empty
  | _ => mkAppM ``StmtWithHoles.holeGlobals #[inst, s]

open Lean Meta Elab Tactic in
/-- `procedure_globals_eq`: prove `p.globals = q.globals` for procedures written out or named by
definitions (`instantiate`d ones included): each side is unfolded to the union of literal sets
and `globals` of other procedures it stands for, and the two are compared as sets. -/
elab "procedure_globals_eq" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let ty' ← Meta.transform ty (post := fun e => do
    if e.isAppOfArity ``ProcedureWithHoles.globals 3 then
      let c := e.appArg!
      let c' ← whnfCore c
      let c' ← if c'.isAppOf ``ProcedureWithHoles.mk then pure (some c')
        else (← unfoldDefinition? c').mapM fun d => (whnfCore d : MetaM _)
      if let some c' := c' then
        if c'.isAppOfArity ``ProcedureWithHoles.mk 10 then
          return .visit c'.getAppArgs[7]!
    -- the globals of the holes used: `G ∪ s.holeGlobals inst`, worked out
    if e.isAppOfArity ``HoleSigs.Instantiation.unionGlobals 4 then
      if let some e' ← unfoldDefinition? e then
        let e' ← whnfCore e'
        if e' != e then return .visit e'
    if e.isAppOfArity ``StmtWithHoles.holeGlobals 3 then
      let e' ← evalHoleGlobals (← inferType e) (e.getArg! 1) (e.getArg! 2)
      if e' != e then return .done e'
    return .continue)
  let g ← g.replaceTargetDefEq ty'
  let gs ← evalTacticAt (← `(tactic| (
    simp only [HoleSigs.Instantiation.unionGlobals, HoleSigs.Instantiation.lookup_zero_single,
      HoleSigs.Instantiation.lookup_zero_cons, HoleSigs.Instantiation.lookup_succ]
    try (refine Finset.ext fun _w => ?_
         simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
           Finset.notMem_empty, or_false, false_or]
         try tauto)))) g
  replaceMainGoal gs


end GaudisCrypt
