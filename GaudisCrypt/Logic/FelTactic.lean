import GaudisCrypt.Logic.OracleGoals

/-!
# EasyCrypt's `fel`, as a tactic

    fel cntr step q bad [pre₁, …, preₙ] inv

on a goal `phoare[ P ==> bad ] ≤ r { s₀; x <- call D(O) (…); }` — `D` a declared module, the call
last (a `wp` first for what follows it) — applies `phoareStmt_fel`, EC's `fel`.  The arguments are
EC's: the counter `cntr` (an `ℤ` read off the state, `§Bounder.bounder`), the bound `step i` for a
call at counter `i`, the number of calls `q`, the event `bad`, the oracle's precondition `pre`
(the calls that may set `bad`), the invariant `inv` — the state-dependent ones written as the
judgment's conditions (`§x`).  What EC needs no words for is done here: the state view the
conditions read (the `global_var`s they mention, paired into one lens `L`), the representation of
`D` and its oracles' signatures (from `declare module` and the canonical representation of the oracle interface), the
disjointness of `D` and `L` (`fp_disjoint`), the result variable `x` outside `L`.

Goals left, in EC's order: `sum` (`∑_{i ∈ [0, q)} step i ≤ r`), `init` (`s₀` establishes `inv`,
`¬ bad`, `cntr = 0`), and per oracle the premises of `FelOracle`: `lt`, `step`, `incr`, `same`,
`keep`.  Supply one precondition per procedure in declaration order. With multiple procedures,
use `case f.step`, `case f.incr`, etc. for the obligations of procedure `f`.
-/

namespace GaudisCrypt.FelTactic

open Lean Meta Elab Tactic

/-- `t` is the read `X.get g` of the lens `X` (`Getter.get (Lens.toGetter X) g`) at `g`: `X`. -/
def readOf? (g t : Lean.Expr) : Option Lean.Expr := do
  guard (t.isAppOfArity ``GaudisCrypt.Getter.get 4 && t.appArg! == g)
  let self := t.getArg! 2
  guard (self.isAppOfArity ``GaudisCrypt.Lens.toGetter 3)
  return self.appArg!

/-- The globals `X` read as `X.get τ.globals` in `e`, in order of first occurrence. -/
def globalReads (τ : Lean.Expr) (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let acc ← IO.mkRef (#[] : Array Lean.Expr)
  let globals := mkApp (mkConst ``GaudisCrypt.ProgramState.globals) τ
  forEachExpr e fun t => do
    if let some X := readOf? globals t then
      unless (← acc.get).contains X do acc.modify (·.push X)
  acc.get

/-- The state function `f : ProgramState → α`, its reads simplified (`X.get τ.globals`), as a
body in the fresh variable `τ`. -/
def readBody (f : Lean.Expr) (τ : Lean.Expr) : MetaM Lean.Expr := do
  let b ← Core.betaReduce (mkApp f τ)
  let r ← Judgment.simpWithNames HoareWp.simpReadsDecls [] b
  instantiateMVars r.expr

/-- The `i`-th of `k` components of `s : X₁ × (X₂ × … Xₖ)`. -/
def proj (s : Lean.Expr) : Nat → Nat → MetaM Lean.Expr
  | _, 1 => pure s
  | 0, _ => mkAppM ``Prod.fst #[s]
  | i + 1, k + 1 => do proj (← mkAppM ``Prod.snd #[s]) i k
  | _, _ => pure s

/-- `body` with each read `Xᵢ.get τ.globals` replaced by the `i`-th component of `s`; fails if `τ`
is still used (a read of a local, or of something not a global). -/
def abstractReads (τ : Lean.Expr) (Xs : Array Lean.Expr) (s : Lean.Expr) (body : Lean.Expr) :
    MetaM Lean.Expr := do
  let globals := mkApp (mkConst ``GaudisCrypt.ProgramState.globals) τ
  let projs ← (Array.range Xs.size).mapM fun i => proj s i Xs.size
  let body' := body.replace fun t => do
    let X ← readOf? globals t
    (Xs.findIdx? (· == X)).map (projs[·]!)
  if body'.containsFVar τ.fvarId! then
    throwError "fel: the condition reads the state other than through global variables:\
      {indentExpr body}"
  return body'

/-- The view of the state functions `fs` (each `ProgramState → _`): the globals they read, paired
into one lens `L` (`Lens.pair`, disjointness by instance search), and each function as a function
of `L`'s value (`f τ` is `f' (L.get τ.globals)` by definition). -/
def inferView (fs : List Lean.Expr) : MetaM (Lean.Expr × Array Lean.Expr) := do
  withLocalDeclD `τ (mkConst ``GaudisCrypt.ProgramState) fun τ => do
    let bodies ← fs.mapM (readBody · τ)
    let mut Xs : Array Lean.Expr := #[]
    for b in bodies do
      for X in ← globalReads τ b do
        unless Xs.contains X do Xs := Xs.push X
    if Xs.isEmpty then throwError "the conditions read no global variable"
    let some last := Xs.back? | unreachable!
    -- `Lens.pair x y [x.Disjoint y]`: the disjointness by instance search
    let L ← (Xs.pop).foldrM (fun X acc => do
      let c ← mkConstWithFreshMVarLevels ``GaudisCrypt.Lens.pair
      let (ms, bis, _) ← forallMetaTelescope (← inferType c)
      let some ix := (List.range ms.size).reverse.find? (bis[·]! == .default)
        | throwError "unexpected `Lens.pair`"
      unless ← isDefEq ms[ix - 1]! X <&&> isDefEq ms[ix]! acc do
        throwError "cannot pair the views{indentExpr X}\nand{indentExpr acc}"
      for m in ms, bi in bis do
        if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
          m.mvarId!.assign (← synthInstance (← inferType m))
      instantiateMVars (mkAppN c ms)) last
    let LT ← whnfR (← inferType L)
    unless LT.isAppOfArity ``GaudisCrypt.Lens 2 do
      throwError "the view is not a lens:{indentExpr LT}"
    let Ω := LT.getArg! 0
    let fs' ← bodies.toArray.mapM fun b =>
      withLocalDeclD `s Ω fun s => do mkLambdaFVars #[s] (← abstractReads τ Xs s b)
    return (L, fs')

/-- Discharge the side conditions of an abstract call common to `fel` and `hoare_call (: inv)`:
the footprints, the countability of the oracles' arguments, the result outside the view. -/
def closeTagged (tag : Name) (tac : TSyntax `tactic) : TacticM Unit := do
  let gs ← getGoals
  let some g ← gs.findM? (fun g => return (← g.getTag) == tag) | return
  let s ← saveState
  try
    let rest ← evalTacticAt tac g
    unless rest.isEmpty do throwError "not closed"
    setGoals (gs.filter (· != g))
  catch _ => s.restore

/-- The goal tags without macro scopes (the holes of a quotation are hygienic), as `case` names. -/
def untagGoals : TacticM Unit := do
  for g in ← getGoals do g.setTag (← g.getTag).eraseMacroScopes

/-- The last call of an applied module in the goal's statement: `D` and the oracles `O`, the
oracles' module type's `T.ext`. -/
def abstractCall (ty : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Name) := do
  let some callee := ty.find? (·.isAppOfArity ``GaudisCrypt.Module.app 6)
    | throwError "no call of an applied module in{indentExpr ty}"
  let O := callee.getArg! 5
  let T ← whnfR (← inferType O)
  let some C := T.getAppFn.constName?
    | throwError "the oracles' type is not a module type:{indentExpr T}"
  let extC := C ++ `ext
  unless (← getEnv).contains extC do
    throwError "no `{extC}` (the oracles' procedures, `T.ext`) for the module type `{C}`"
  return (mkAppN (← mkConstWithFreshMVarLevels extC) T.getAppArgs, callee.getArg! 4, C)

end FelTactic

open Lean Meta Elab Tactic FelTactic PHoareWp in
/-- **EC's `fel cntr step q bad [pre₁, …, preₙ] inv`** (see the module docstring). -/
elab "fel " cntr:term:max step:term:max q:term:max bad:term:max " [" pres:term,* "] "
    inv:term:max : tactic => do
  -- the statement as `s₀; x <- call D(O) (…)`
  liftMetaTactic1 fun g => some <$> Judgment.onStmt (HoareSplit.splitSeq 1) g
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some callee ← g.withContext (ECCall.lastCalleeModule? (ty.getArg! 1))
    | throwError "fel: the last statement is not a procedure call"
  unless callee.isAppOfArity ``GaudisCrypt.Module.app 6 do
    throwError "fel: expected a call of a module applied to its oracles"
  let O := callee.getArg! 5
  let T ← g.withContext (whnfR (← inferType O))
  let some C := T.getAppFn.constName? | throwError "fel: expected an oracle interface"
  let TS ← Term.exprToSyntax T
  let ext ← `(fun O => (Module.moduleTypeRep $TS).extOf (Module.cast $TS O))
  let ps ← g.withContext (ECCall.procsOf T O)
  let some fields := getStructureFields? (← getEnv) (C ++ `Structure)
    | throwError "fel: expected an oracle interface declared with moduletype"
  let names := fields.filter (· != `vars)
  let pres := pres.getElems
  if pres.isEmpty || pres.size != names.size then
    throwError "fel: expected one precondition for each of {names}, got {pres.size}"
  let cntrF ← elabGoalFunction cntr (mkConst ``Int)
  let badF ← elabGoalFunction bad (mkSort Level.zero)
  let invF ← elabGoalFunction inv (mkSort Level.zero)
  let preFs ← pres.mapM fun pre => elabGoalFunction pre (mkSort Level.zero)
  let (stepE, qE) ← withMainContext do
    let s ← Term.elabTermEnsuringType step (← mkArrow (mkConst ``Int) (mkConst ``ENNReal))
    let q ← Term.elabTermEnsuringType q (mkConst ``Int)
    Term.synthesizeSyntheticMVarsNoPostponing
    return (← instantiateMVars s, ← instantiateMVars q)
  -- the view: the globals the conditions read, paired
  let (L, fs) ← g.withContext (inferView ([cntrF, badF, invF] ++ preFs.toList))
  let (cntr', bad', inv') := (fs[0]!, fs[1]!, fs[2]!)
  -- A dependent family indexed by the oracle signatures. The last case is
  -- constant. Splitting the holes below checks the exact number of procedures.
  let mut pre ← `(fun _ => $(← Term.exprToSyntax fs.back!))
  for f in (fs.extract 3 (fs.size - 1)).reverse do
    pre ← `(HoleIndex.consFun (F := fun _ => _ → Prop) $(← Term.exprToSyntax f) $pre)
  -- the rule, its side conditions discharged, EC's goals left
  let stx ← `(tactic| refine phoareStmt_fel (L := $(← Term.exprToSyntax L))
      (cntr := $(← Term.exprToSyntax cntr')) (step := $(← Term.exprToSyntax stepE))
      (q := $(← Term.exprToSyntax qE)) (bad := $(← Term.exprToSyntax bad'))
      (inv := $(← Term.exprToSyntax inv')) _ $ext
      (Module.Declared.ecModule _ $ext).representable ?hdisj ?hc _
      $pre ?horacle ?hx ?init ?sum)
  evalTactic stx
  untagGoals
  closeTagged `hdisj (← `(tactic| ((try simp only [Footprint.lens_pair]); fp_disjoint)))
  closeTagged `hx (← `(tactic| (intro _ _; rfl)))
  let mut oracles := #[]
  let mut rest := #[]
  for goal in ← getGoals do
    match ← goal.getTag with
    | `hc =>
      ECCall.countableArgs (← ECCall.splitHoles goal names.size)
    | `horacle =>
      for go in ← ECCall.splitHoles goal names.size, name in names, p in ps, cond in fs.extract 3 fs.size do
        let go ← ECCall.niceGoal go O p p
        -- Reduce the indexed family to the corresponding predicate before
        -- splitting the fields, so no dependent matches leak into the proof.
        let go ← go.withContext do
          let ty ← instantiateMVars (← go.getType)
          unless ty.isAppOf ``FelOracle do
            throwError "fel: expected an oracle obligation"
          go.change (mkApp2 ty.appFn!.appFn! cond ty.appArg!)
        let obligations ← evalTacticAt
          (← `(tactic| refine FelOracle.mk ?lt ?step ?incr ?same ?keep)) go
        for h in obligations do
          let tag := (← h.getTag).eraseMacroScopes
          h.setTag (if names.size == 1 then tag else name ++ tag)
          if tag == `lt then
            let saved ← saveState
            let gs ← evalTacticAt (← `(tactic| try (intros; first | assumption | omega))) h
            if gs.isEmpty then continue
            saved.restore
          oracles := oracles.push h
    | _ => rest := rest.push goal
  let sum ← rest.filterM fun h => return (← h.getTag) == `sum
  setGoals (sum ++ rest.filter (!sum.contains ·) ++ oracles).toList

end GaudisCrypt
