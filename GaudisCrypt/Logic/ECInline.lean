import GaudisCrypt.Logic.Inline

/-!
# EasyCrypt's `inline M.f`: inlining by name

    stmt_inline (BlockSponge.Sponge(Perm).f)       -- EC's `inline BlockSponge.Sponge(Perm).f`
    stmt_inline{2} (M.f)                           -- EC's `inline{2} M.f`

Every call of the procedure `M.f` (a procedure module, or a procedure) in the statement, on every
side (or on side `i`), is inlined, in the order of the call sites (`stmt_inline n` inlines call
site `n`).  With several procedures, `stmt_inline (M₁) … (Mₙ)` (EC's `inline M₁ … Mₙ`), the calls
of all of them, until none is left.  A callee is the procedure when the two agree at reducible
transparency: the path is the callee as the module command reads it back.
-/

namespace GaudisCrypt

namespace Flatten

open Lean Meta Elab Tactic

/-- The callees of the call sites of a statement, in the pre-order `stmt_inline n` numbers them
(`none` for a hole or a call already spelled out). -/
partial def callees (e₀ : Expr) : MetaM (Array (Option Expr)) := do
  -- `openStmt`, not `unfoldStmt`: `whnf` would turn a `call` into the `call'` it is defined as
  let e ← TacticMisc.openStmt e₀
  if isCallSite e then
    match e.getAppFn.constName? with
    | some ``StmtWithHoles.call | some ``Stmt.call =>
      return #[some e.getAppArgs[e.getAppNumArgs - 2]!]
    | _ => return #[none]
  match e with
  | .letE _ _ _ body _ => callees body
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn.constName? with
    | some ``StmtWithHoles.seq => return (← callees args[1]!) ++ (← callees args[2]!)
    | some ``StmtWithHoles.ifThenElse => return (← callees args[2]!) ++ (← callees args[3]!)
    | some ``StmtWithHoles.while => callees args[2]!
    | _ => return #[]

/-- A callee `M.procedure` with its module `M` evaluated by the module steps (`moduleStep?`): a
procedure reached through a module type's accessor (`StdAdversary.guess (StdRedAdversary(L))`,
how an experiment calls its parameter) and the module's own procedure
(`StdRedAdversary(L).guess`, how it is named) then are the same term. -/
partial def normCallee (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  if fuel == 0 || !e.isAppOfArity ``Module.Proc.procedure 2 then return e
  match ← moduleStep? e.appArg! (views := true) with
  | some r => normCallee (mkApp e.appFn! r.expr) (fuel - 1)
  | none => return e

/-- Inline the calls of `p` on side `side?` of the goal, as long as one is left (at most `fuel`). -/
partial def inlineByName (p : Expr) (g : MVarId) (side? : Option Nat) (fuel : Nat := 32) :
    MetaM MVarId := g.withContext do
  if fuel == 0 then return g
  let (d, ty) ← Judgment.descOf g side?
  let cs ← callees (ty.getAppArgs[d.stmtArg]!)
  let mut k? : Option Nat := none
  let p' ← normCallee p
  for c? in cs, i in [0:cs.size] do
    if let some c := c? then
      if ← withNewMCtxDepth (withReducible (isDefEq c p)) <||>
          (do withNewMCtxDepth (withReducible (isDefEq (← normCallee c) p'))) then
        k? := some i
        break
  let some k := k? | return g
  inlineByName p (← judgmentInline k g side?) side? (fuel - 1)

/-- `stmt_inline (M)`, `stmt_inline{i} (M)`, and EC's `inline M₁ … Mₙ` as
`stmt_inline (M₁) … (Mₙ)`: see the module docstring.  As EC's, a list is inlined until no call
of any of its procedures is left (a call that the inlining of another brings in too), and a
procedure of the list that has no call is passed over.  (EC accepts an `inline` that finds no
call at all; here that is an error: a path that names no callee is a misspelt one.) -/
elab "stmt_inline" s:(Judgment.judgmentSide)? Ms:(ppSpace "(" term ")")+ : tactic =>
    withMainContext do
  let g₀ ← getMainGoal
  let side? := Judgment.sideOf? s
  let ps ← Ms.mapM fun M => g₀.withContext do
    let M : Term := ⟨M.raw[1]⟩
    let Me ← Term.elabTerm M none
    Term.synthesizeSyntheticMVarsNoPostponing
    let Me ← instantiateMVars Me
    -- a procedure module stands for its procedure
    try mkAppM ``Module.Proc.procedure #[Me] catch _ => pure Me
  let mut g := g₀
  let mut progress := true
  let mut fuel := 64
  while progress && fuel > 0 do
    progress := false
    fuel := fuel - 1
    for p in ps do
      let (ds, _) ← Judgment.descsOf g side?
      let before := g
      if ds.size == 1 then
        g ← inlineByName p g side?
      else
        for d in ds do g ← inlineByName p g (some d.side)
      if g != before then progress := true
  if g == g₀ then
    let names := MessageData.joinSep (ps.toList.map (m!"{·}")) "\n"
    throwError "stmt_inline: no call of{indentD names}"
  replaceMainGoal [g]

end Flatten

end GaudisCrypt
