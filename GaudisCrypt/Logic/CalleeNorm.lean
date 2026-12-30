import GaudisCrypt.Logic.Inline

/-!
# One procedure, several spellings

In EasyCrypt a procedure has one name.  Here the procedure `get` of a concrete module `RO` can be
written in several ways that are equal, but not syntactically and not by unfolding (a module
type's accessor is not computed, its equations are lemmas):

* `RO.get`, the procedure (for a clone: `F.RO.get`, the clone's alias of it);
* `ROmap.get RO`, the module type's accessor on the module (what a functor's code has once the
  functor is applied to `RO`);
* `RO_T.get RO.asRO`, the accessor on a view of the module at another module type, or on the
  record a `module_subtype` coercion builds (`RO_T.mk { get := ROmap.get RO, … }`).

Likewise a module handed to an abstract one: `D(RO.asRO)` and `D(↑RO)`.

`canon` brings a module expression to one spelling: clone aliases opened to the theory's
declarations, a module named by a definition whose value is a record (`RO`, `RO.asRO`) opened to
the record, accessors read off records, the fields of a record and the argument of a functor
application in the same form.  A functor is *not* applied: `S(F).fi` and `S(F').fi` stay
different, also where `fi` does not use the parameter (the tactics inline such callees).

The form is not shown: it serves `eqProof?`, which says that two module expressions are one, and
`unifyCallees`, with which the call tactics (`equiv_call`, `sim`) give the two calls of a goal
one spelling before their rules apply.  (A lemma about callees spelled differently from the
goal's is taken to the goal's spelling by `equiv_call H` itself, `Logic/ECProcInv.lean`.)
-/

namespace GaudisCrypt.CalleeNorm

open Lean Meta

/-- A speculative match of a procedure judgment should fail at different callees.
Unfolding the denotations compares measures before we can try the alias lemmas. -/
def matchProcedures {α} (k : Elab.Tactic.TacticM α) : Elab.Tactic.TacticM α :=
  withCanUnfoldPred (fun cfg info =>
    if info.name == ``procedureDenotation then pure false else canUnfoldDefault cfg info) k

/-- Is `c` a module type's constructor `T.mk` (a clone's alias of one counts)? -/
def isRecordMk (env : Environment) (c : Name) : Bool :=
  match cloneBase env c with
  | .str t "mk" => env.contains (t ++ `Structure)
  | _ => false

/-- The canonical spelling of the module expression `e` (see the module docstring), with the
proof that it is `e`. -/
partial def canon (e : Lean.Expr) (fuel : Nat := 32) : MetaM Simp.Result := do
  if fuel == 0 then return { expr := e }
  let some c := e.getAppFn.constName? | return { expr := e }
  let env ← getEnv
  let args := e.getAppArgs
  -- a functor application: the functor and its argument (the functor is not applied)
  if e.isAppOfArity ``Module.app 6 then
    let rf ← canon args[4]! (fuel - 1)
    let r₁ ← Flatten.liftResultAt e 4 rf
    let ra ← canon args[5]! (fuel - 1)
    return ← r₁.mkEqTrans (← Flatten.liftResultAt r₁.expr 5 ra)
  -- a clone's alias: the theory's declaration at the clone's values, by definition
  if isCloneAlias env c then
    if let some e' ← unfoldDefinition? e then
      return ← canon e'.headBeta (fuel - 1)
  -- a record: its fields
  if isRecordMk env c && !args.isEmpty then
    let i := args.size - 1
    let s := args[i]!
    let some sc := s.getAppFn.constName? | return { expr := e }
    let some (.ctorInfo ci) := env.find? sc | return { expr := e }
    let mut rs : Simp.Result := { expr := s }
    for j in [ci.numParams : s.getAppNumArgs] do
      let rj ← canon (rs.expr.getArg! j) (fuel - 1)
      rs ← rs.mkEqTrans (← Flatten.liftResultAt rs.expr j rj)
    return ← Flatten.liftResultAt e i rs
  -- an accessor: off its module, where that is a record
  if !args.isEmpty && (← Flatten.isAccessor c) then
    let i := args.size - 1
    let ra ← canon args[i]! (fuel - 1)
    let r₁ ← Flatten.liftResultAt e i ra
    let a := ra.expr
    let isRecord := match a.getAppFn.constName? with
      | some ac => isRecordMk env ac
      | none => false
    if isRecord || a.isAppOf ``Module.pair || a.isAppOf ``Module.pair' then
      let st? ← withTransparency .default (Flatten.moduleStep? r₁.expr (views := true))
      if let some st := st? then
        return ← (← r₁.mkEqTrans st).mkEqTrans (← canon st.expr (fuel - 1))
    return r₁
  -- a module named by a definition whose value is a record (`RO`, a view `RO.asRO`), by
  -- definition
  if let some v ← unfoldDefinition? e then
    let v := v.headBeta
    if let some vc := v.getAppFn.constName? then
      if isRecordMk env vc then return ← canon v (fuel - 1)
  return { expr := e }

/-- A proof of `M₁ = M₂` if the two module expressions have the same canonical spelling. -/
def eqProof? (M₁ M₂ : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let s ← saveState
  try
    let r₁ ← canon M₁
    let r₂ ← canon M₂
    unless r₁.expr == r₂.expr || (← withReducible (isDefEq r₁.expr r₂.expr)) do
      s.restore
      return none
    let h₁ ← match r₁.proof? with
      | some h => pure h
      | none => mkEqRefl M₁
    let h₁ ← mkExpectedTypeHint h₁ (← mkEq M₁ r₁.expr)
    let h₂ ← match r₂.proof? with
      | some h => pure h
      | none => mkEqRefl M₂
    let h₂ ← mkExpectedTypeHint h₂ (← mkEq M₂ r₁.expr)
    return some (← mkEqTrans h₁ (← mkEqSymm h₂))
  catch _ =>
    s.restore
    return none

/-- The goal `g` with the module expression `M` written as `M'` (`h : M = M'`) everywhere. -/
def rewriteModule (g : MVarId) (h : Lean.Expr) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let r ← g.rewrite ty h
  unless r.mvarIds.isEmpty do throwError "CalleeNorm: the rewrite left goals"
  g.replaceTargetEq r.eNew r.eqProof

/-- The modules whose procedures the last statements of the two sides of a relational judgment
call (`x <- call M.procedure (e)`), if both end with such a call. -/
def lastCallees? (ty : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let callee (s : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let st ← TacticMisc.openStmt s
    let last ← if st.isAppOfArity ``StmtWithHoles.seq 3 then TacticMisc.openStmt (st.getArg! 2)
      else pure st
    unless last.isAppOf ``Stmt.call || last.isAppOf ``StmtWithHoles.call do return none
    let p := last.getArg! (last.getAppNumArgs - 2)
    unless p.isAppOfArity ``Module.Proc.procedure 2 do return none
    return some p.appArg!
  let some M₁ ← callee (ty.getArg! 1) | return none
  let some M₂ ← callee (ty.getArg! 2) | return none
  return some (M₁, M₂)

/-- The two last calls of the relational goal `g` (its last statements split off already) given
one spelling, the left one's, if they call one procedure spelled in two ways.  Otherwise `g`. -/
def unifyCallees (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (M₁, M₂) ← lastCallees? ty | return g
  if M₁ == M₂ then return g
  if ← withReducible (isDefEq M₁ M₂) then return g
  let some h ← eqProof? M₂ M₁ | return g
  try rewriteModule g h catch _ => pure g

end GaudisCrypt.CalleeNorm
