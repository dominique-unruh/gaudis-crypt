import GaudisCrypt.Logic.Fel
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.PHoareSeq

/-!
# Splitting the oracle obligations of abstract calls

The call and failure-event tactics enumerate procedures in signature order.
-/

namespace GaudisCrypt

/-- A statement about every oracle of a module type with one more procedure: the first one, and
every other. -/
theorem HoleIndex.forall_cons {s : ProcedureSignature} {holes : HoleSigs}
    {P : ∀ {sig' : ProcedureSignature}, HoleIndex (.cons s holes) sig' → Prop}
    (h0 : P .zero) (hs : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'), P (.succ n)) :
    ∀ {sig' : ProcedureSignature} (n : HoleIndex (.cons s holes) sig'), P n := by
  intro _ n
  cases n with
  | zero => exact h0
  | succ n => exact hs n

/-- A statement about every oracle of a module type without procedures. -/
theorem HoleIndex.forall_empty {P : ∀ {sig' : ProcedureSignature}, HoleIndex .empty sig' → Prop} :
    ∀ {sig' : ProcedureSignature} (n : HoleIndex .empty sig'), P n :=
  fun n => nomatch n

namespace FelTactic
open Lean

/-- The fields of the structure `n`, if it is one. -/
def getStructureFields? (env : Environment) (n : Name) : Option (Array Name) :=
  if isStructure env n then some (getStructureFields env n) else none

end FelTactic

namespace ECCall
open FelTactic

open Lean Meta Elab Tactic

/-- `holes` as a literal `.cons s₁ (… .empty)` (the signatures left as they are). -/
partial def holesLit (h : Lean.Expr) : MetaM Lean.Expr := do
  let h ← whnf h
  if h.isAppOfArity ``HoleSigs.cons 2 then
    return mkApp2 h.getAppFn (h.getArg! 0) (← holesLit (h.getArg! 1))
  return h

/-- Split a goal `∀ {sig'} (n : HoleIndex holes sig'), P n` over the `k` holes. -/
partial def splitHoles (g : MVarId) (k : Nat) : TacticM (List MVarId) := do
  -- the holes as a literal, for `HoleIndex.forall_cons` to apply
  let ty ← instantiateMVars (← g.getType)
  let g ← match ty.find? (·.isAppOfArity ``HoleIndex 2) with
    | some hi =>
      let h := hi.getArg! 0
      if h.isAppOf ``HoleSigs.cons || h.isAppOf ``HoleSigs.empty then pure g
      else g.withContext do
        let lit ← holesLit h
        g.change (ty.replace fun e => if e == h then some lit else none)
    | none => pure g
  if k == 0 then
    let [] ← evalTacticAt (← `(tactic| apply HoleIndex.forall_empty)) g
      | throwError "more oracle procedures than expected"
    return []
  let [g0, g1] ← evalTacticAt (← `(tactic| apply HoleIndex.forall_cons)) g
    | throwError "fewer oracle procedures than expected"
  return g0 :: (← splitHoles g1 (k - 1))

/-- Split a universally quantified oracle obligation in signature order. -/
def oracleGoals (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some hi := ty.find? (·.isAppOfArity ``HoleIndex 2)
    | throwError "oracle_cases: expected a goal quantified over oracle procedures"
  let mut holes ← holesLit (hi.getArg! 0)
  let mut k := 0
  while holes.isAppOfArity ``HoleSigs.cons 2 do
    k := k + 1
    holes := holes.getArg! 1
  unless holes.isAppOf ``HoleSigs.empty do
    throwError "oracle_cases: expected a concrete oracle signature"
  splitHoles g k

/-- Prove a family of judgments one oracle procedure at a time. -/
elab "oracle_cases" : tactic => do
  replaceMainGoal (← oracleGoals (← getMainGoal))

/-- Discharge countability for the parameter tuples of a concrete interface. -/
def countableArgs (gs : List MVarId) : TacticM Unit := do
  for h in gs do
    let [] ← evalTacticAt (← `(tactic| first
        | infer_instance
        | (dsimp only [ProcedureSignature.ParamType, typeListToTuple]; infer_instance))) h
      | throwError "could not establish countability of an oracle's arguments"

/-- Prove countability for all argument types in an oracle interface. -/
elab "oracle_countable" : tactic => do
  countableArgs (← oracleGoals (← getMainGoal))
  replaceMainGoal []

/-- The procedures of a module `X` of a module type `C` declared by `moduletype` (its fields, in
order, without the varset `vars`), as `(C.f X).procedure`. -/
def procsOf (C X : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let some c := C.getAppFn.constName?
    | throwError "equiv_call: the oracles' type is not a module type:{indentExpr C}"
  let some fs := getStructureFields? (← getEnv) (c ++ `Structure)
    | throwError "equiv_call: `{c}` is not a module type declared by `moduletype`"
  (fs.filter (· != `vars)).mapM fun f => do
    let acc ← mkConstWithFreshMVarLevels (c ++ f)
    mkAppM ``GaudisCrypt.Module.Proc.procedure #[mkAppN acc (C.getAppArgs.push X)]

/-- In the goal `g` about the hole `k`: each `(ext O).lookup _` the procedure of `O₁` or `O₂` it
is (`procs₁[k]`, `procs₂[k]`); the views `L.get g` taken apart (`Lens.pair`); the goal's
remaining `fun`s applied. -/
def niceGoal (g : MVarId) (O₁ : Lean.Expr) (p₁ p₂ : Lean.Expr) : TacticM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty' := ty.replace fun e =>
    if e.isAppOf ``HoleSigs.Instantiation.lookup then
      some (if (e.find? (· == O₁)).isSome then p₁ else p₂)
    else none
  let g ← g.change ty'
  let [g] ← evalTacticAt (← `(tactic|
      ((try dsimp only [Lens.pair]); (try simp only [Module.fst_pair, Module.snd_pair])))) g
    | return g
  return g


/-- The module `M` of the last statement `x <- call M.procedure (e)` of `s`, if it is one. -/
def lastCalleeModule? (s : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let st ← TacticMisc.openStmt s
  let last ← if st.isAppOfArity ``StmtWithHoles.seq 3 then TacticMisc.openStmt (st.getArg! 2)
    else pure st
  unless last.isAppOf ``Stmt.call || last.isAppOf ``StmtWithHoles.call do return none
  let p := last.getArg! (last.getAppNumArgs - 2)
  unless p.isAppOfArity ``Module.Proc.procedure 2 do return none
  return some p.appArg!

end ECCall

end GaudisCrypt
