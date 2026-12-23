import GaudisCrypt.Logic.ECProcInv

/-!
# EasyCrypt's `sim` through a call of a declared module

    -- EC: sim.          on  …; b <@ D(F, S(G)).distinguish() ~ …; b <@ D(F, S(G)).distinguish()

`sim` takes a call of the same concrete procedure on both sides by its equality set
(`ECSim.callGlob`).  A call of a declared module applied to oracles, the same on both sides, it
takes as EC does: the equality set is the invariant of the oracles (EC's `call (_ : ={glob B,
x, …})`), and each oracle's judgment is closed by `sim` in turn — `proc; sim` for a concrete
oracle, `proc (I); …` for a procedure of another declared module applied to oracles.  If an
oracle's judgment is not closed that way, `sim` stops at the call as before.

`ECSim.sim` asks for this through `ECSim.simAbstractCallHook`, set here: the call tactics come
later than `Logic/ECSim.lean`.
-/

namespace GaudisCrypt

namespace ECSimAbstract

open Lean Meta Elab Tactic ECSim PRHLWp

/-- The parts of a join of regions. -/
partial def joinParts (R : Lean.Expr) : Array Lean.Expr :=
  let n := R.getAppNumArgs
  if n ≥ 2 && (R.isAppOf ``Max.max || R.isAppOf ``SemilatticeSup.sup) then
    joinParts (R.getArg! (n - 2)) ++ joinParts (R.getArg! (n - 1))
  else #[R]

/-- The declared module (a free variable) that the module or procedure `e` applies to oracles:
the first `Module.app D O` in it with `D` free. -/
def declaredHead? (e : Lean.Expr) : Option Lean.Expr :=
  (e.find? fun x => x.isAppOfArity ``Module.app 6 && (x.getArg! 4).isFVar).map (·.getArg! 4)

/-- EC's equality set `(Rs, xs)` as the items of an invariant: the modules whose `glob` it keeps
equal, and the global variables.  `none` if a region is neither a module's footprint nor a
variable's. -/
def invItems (eqset : Array Lean.Expr × Array Lean.Expr) :
    Option (Array Lean.Expr × Array Lean.Expr) := Id.run do
  let mut globs : Array Lean.Expr := #[]
  let mut xs := eqset.2
  for R in eqset.1 do
    for P in joinParts R do
      if P.isAppOfArity ``FVP.fvP 3 then
        unless globs.contains P.appArg! do globs := globs.push P.appArg!
      else if let some A := ECGlob.globModuleOf? P then
        -- EC's `glob A`: the region of `A`'s globals
        unless globs.contains A do globs := globs.push A
      else if P.isAppOfArity ``Lens.footprint 3 then
        unless xs.contains P.appArg! do xs := xs.push P.appArg!
      else return none
  return some (globs, xs)

/-- `§x{1} = §x{2} ∧ …` for the variables `xs` (`none` for no variable). -/
def varsTerm (xs : Array Lean.Expr) : TermElabM (Option Term) := do
  let es ← xs.mapM fun x => do
    let X ← Term.exprToSyntax x
    `(§$X{1} = §$X{2})
  let some last := es.back? | return none
  return some (← es.pop.foldrM (fun e acc => `($e ∧ $acc)) last)

/-- `glob M` for each of the modules `Ms`, by name (the call tactics read `glob` of a module
name): a declared module's, or a constant's. -/
def globTerms (Ms : Array Lean.Expr) : TermElabM (Array Term) :=
  Ms.mapM fun M => do
    if M.isFVar then
      `(glob $(mkIdent (← M.fvarId!.getUserName)))
    else if let some c := M.getAppFn.constName? then
      `(glob $(mkCIdent c))
    else throwError "sim: `glob` of{indentExpr M}"

/-- Close the judgment `g` of an oracle (`prhlProc … p p …`) as `sim` does: `proc; sim` for a
concrete procedure; for a procedure of a declared module `H` applied to oracles, `proc (I)` with
the invariant's other items (`globs`, `xs`), then its oracles the same way.  `false`, the state
restored, if a goal is left. -/
partial def simProc (g : MVarId) (globs xs : Array Lean.Expr) (fuel : Nat := 8) :
    TacticM Bool := g.withContext do
  if fuel == 0 then return false
  let s ← saveState
  -- a concrete procedure
  let done ← try
      let gs ← runOn g (← `(tactic| equiv_proc))
      let rest ← gs.flatMapM fun h => sim h
      let rest ← rest.flatMapM autoCloseIfAvailable
      pure rest.isEmpty
    catch _ => pure false
  if done then return true
  s.restore
  -- a procedure of a declared module applied to oracles
  try
    let ty ← instantiateMVars (← g.getType)
    let some H := declaredHead? ty | throwError "sim: not a declared module's procedure"
    let globs' := globs.filter (· != H)
    let I : Term ← do
      let gs ← globTerms globs'
      match gs.isEmpty, ← varsTerm xs with
      | true, none => `(True)
      | true, some r => pure r
      | false, none => `(={$gs,*})
      | false, some r => `(={$gs,*} ∧ $r)
    let gs ← runOn g (← `(tactic| equiv_proc ($I)))
    for h in gs do
      let t ← instantiateMVars (← h.getType)
      if t.isAppOf ``prhlProc then
        unless ← simProc h globs' xs (fuel - 1) do throwError "sim: an oracle's judgment"
      else
        let rest ← if t.isAppOf ``prhlStmt then sim h else pure [h]
        let [] ← rest.flatMapM autoCloseIfAvailable | throwError "sim: a goal is left"
    return true
  catch _ => s.restore; return false

/-- **`sim` through a call of a declared module applied to oracles**
(`ECSim.simAbstractCallHook`): on `g`, both sides ending with the call of the same `D(O)`
procedure, EC's `call (_ : ={glob B, …} ∧ x{1} = x{2} ∧ …)` with the equality set `eqset` (the
other declared modules' `glob`s and the variables), its oracles by `simProc`; the goal of the
code before the call.  `none`, the state restored, if that does not go through. -/
def simAbstractCall (g : MVarId) (eqset : Array Lean.Expr × Array Lean.Expr) :
    TacticM (Option MVarId) := g.withContext do
  let dbg (m : MessageData) : TacticM Unit := do
    if debug.sim.get (← getOptions) then IO.eprintln s!"sim (declared callee): {← m.toString}"
  let ty ← prhlGoal g "sim"
  let some M := ECSim.lastCalleeModule? (ty.getArg! 1)
    | dbg "no callee on the left"; return none
  let some M₂ := ECSim.lastCalleeModule? (ty.getArg! 2)
    | dbg "no callee on the right"; return none
  let some D := declaredHead? M | dbg m!"not a declared module's: {M}"; return none
  -- the same callee on both sides, possibly spelled in two ways: within a budget, as
  -- `ECSim.callGlob`'s
  unless (← instantiateMVars M) == (← instantiateMVars M₂) do
    let same ← tryCatchRuntimeEx
      (withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 * 1000 }) do
          withNewMCtxDepth (isDefEq M M₂))
      (fun _ => pure false)
    unless same do dbg "the callees differ"; return none
  -- the equality set of a precondition as written (`§x{1}`, after `seq`): read off it with its
  -- reads unfolded
  let eqset ← if eqset.1.isEmpty && eqset.2.isEmpty then (do
      let s ← saveState
      let es ← try
          let g' ← Judgment.simpArg g 0 relSimpDecls []
          eqSetOf ((← prhlGoal g' "sim").getArg! 0)
        catch _ => pure eqset
      s.restore
      pure es) else pure eqset
  -- … and what the relation after the call reads (EC's set is computed backwards)
  let (Qs, ys) ← eqSetOf (ty.getArg! 3)
  let eqset :=
    (eqset.1 ++ Qs.filter (!eqset.1.contains ·), eqset.2 ++ ys.filter (!eqset.2.contains ·))
  let some (globs, xs) := invItems eqset | dbg m!"a region of {eqset.1}"; return none
  unless globs.contains D do
    dbg m!"no `glob` of the callee in {globs}, of {eqset.1} and {eqset.2}"; return none
  let s ← saveState
  try
    -- (`glob D` is not listed: the rule keeps it, and joins the listed ones to it as the
    -- precondition has them, `glob D ⊔ (glob B ⊔ …)`)
    let others := globs.filter (· != D)
    let gs ← globTerms others
    let r ← (do match ← varsTerm xs with
      | some r => pure r
      | none => `(True) : TermElabM Term)
    let goals ← if others.isEmpty then runOn g (← `(tactic| equiv_call (_ : $r)))
      else runOn g (← `(tactic| equiv_call (_ : ={$gs,*} ∧ $r)))
    let mut pre? : Option MVarId := none
    for h in goals do
      let t ← instantiateMVars (← h.getType)
      if t.isAppOf ``prhlProc then
        unless ← simProc h others xs do throwError "sim: an oracle's judgment"
      else if t.isAppOf ``prhlStmt && pre?.isNone then
        pre? := some h
      else
        let [] ← autoCloseIfAvailable h | throwError "sim: a goal is left"
    let some pre := pre? | throwError "sim: no goal for the code before the call"
    return some pre
  catch e => s.restore; dbg e.toMessageData; return none

initialize ECSim.simAbstractCallHook.set simAbstractCall

end ECSimAbstract

end GaudisCrypt
