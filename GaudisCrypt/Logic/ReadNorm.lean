import GaudisCrypt.Logic.PRHLWp
import GaudisCrypt.Logic.PHoareWp
import GaudisCrypt.Logic.RenameReads

/-!
# The read normal form, and a strict `skip`

What a judgment tactic leaves for the logic is a goal about program states `σ` (one, or two for a
relational judgment).  The closers work on goals about plain values.  The step between the two,
generalizing every read of a state to a value, only works when the reads are spelled one way.

## The read normal form

A proposition `P` is in **read normal form** for the states `σ₁ … σₙ` when

* (atoms) every occurrence of a state is inside a read
  `x.get σ` (a lens or getter `x` on the program state: a local variable) or
  `X.get σ.globals` (a global variable, a region's getter), where `x`, `X` mention no state;
* (no expressions around reads) no `eval`, no `(Getter.mk f).get σ`, no read of a pair or a
  component lens: `(x.pair y).get σ` is `(x.get σ, y.get σ)`;
* (no reads through writes) no state other than the `σᵢ` themselves: `x.get (y.set v σ)` is
  `x.get σ` (or `v`), a reset or an inliner's renaming under a read is gone;
* (tests) the `Decidable` instance of every `decide`/`if` is the one of the proposition as it
  stands, so that a read inside an instance is the same atom as the visible one;
* (regions) a region that is a set of variables is read as the variables
  (`TacticMisc.globTuples`).

`ReadNorm.normalize` brings a goal to this form with the existing steps, all of them, in one
order: `relSimpDecls` (reads through writes), `unfoldReads`, `normDecideGoal`, `normInst`,
`globTuples`.
Until now each path applied its own subset (the Hoare and pHL paths no `normDecide`: the reads
then do not generalize, and the goal silently stays about the states).

`ReadNorm.offenders` lists the places where a state is used other than by an atom.

## `ec_skip`

EC's `skip` on a Hoare triple, a `phoare` judgment or a relational one whose code is used up:
the implication, **normalized, with every read generalized to a value**.  Unlike `hoare_skip`,
`phoare_skip` and `equiv_skip`, it fails if a state survives, and says where it is still used.
The generalized values are named after their variables (`x`, or `x₁`/`x₂` by side).

New name, old tactics unchanged: proofs move to it one file at a time
(`notes/SHA3/TacticReview.md`, step 3).
-/

namespace GaudisCrypt.ReadNorm

open Lean Meta TacticMisc

/-- The target of `g`, a proposition about the states `σs` (free variables of its context), in
read normal form (see the module docstring). -/
def normalize (g : MVarId) (σs : Array FVarId) : MetaM MVarId :=
    StepProfile.step "skip: normalize" <| g.withContext do
  -- reads through writes, resets, renamings
  let g ← do
    let ty ← instantiateMVars (← g.getType)
    -- (and a discarded result's write, `_ <- call …`, which writes nothing: EC's reads see
    -- through it; the older tactics' `simp_reads` leave it for the hand proofs written on them)
    -- Inlined calls can leave local reads under a chain of renamings. Use the
    -- same fixed-point lemma as `rename_reads` only when there is a renaming.
    -- A local actually moved by the permutation must never be treated as fixed.
    let renameExpr := ty.find? fun e => e.isConstOf ``Flatten.rename ||
      e.isConstOf ``Flatten.trafo || e.isConstOf ``ProgramState.mapLocal
    let decls := PRHLWp.relSimpDecls ++ [``Setter.throwaway_set]
    let decls := if renameExpr.isSome then decls ++ [``Lens.chain_get_apply, ``Flatten.rename,
      ``Flatten.trafo, ``localVarLens_get_mapLocal_embed_of_fix,
      ``ProgramState.mapLocal_get_globals] else decls
    let r ← Judgment.simpWithNames decls [] ty
    if r.expr == ty then pure g else applySimpResultToTarget g ty r
  g.withContext do
    -- expressions around reads
    let mut ty ← instantiateMVars (← g.getType)
    for σ in σs do
      ty ← unfoldReads σ ty
    let g ← g.change ty
    -- the tests' instances, then the regions of variables
    let g ← normDecideGoal g
    let g ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let ty' ← normInst ty
      if ty' == ty then pure g else g.replaceTargetDefEq ty'
    globTuples g

/-- The subterms of `e` that use a state of `σs` other than by a read in normal form: an
application with a state (or its globals) as an argument that is not a read `x.get σ` with `x`
free of states.  Empty for a proposition in read normal form.  Each comes with its printed form,
made where it stands (under the binders it is under, so that their variables print by name). -/
partial def offenders (σs : Array FVarId) (e : Lean.Expr) :
    StateT (Array (Lean.Expr × MessageData)) MetaM Unit := do
  let isState (s : Lean.Expr) : Bool := σs.any (isStateOf · s)
  let hasState (t : Lean.Expr) : Bool := σs.any t.containsFVar
  let add (t : Lean.Expr) : StateT (Array (Lean.Expr × MessageData)) MetaM Unit := do
    unless (← get).any (·.1 == t) do
      let m ← addMessageContext m!"{t}"
      modify (·.push (t, m))
  if !hasState e then return
  if e.isAppOfArity ``Getter.get 4 && isState e.appArg! && !hasState (e.getArg! 2) then return
  if e.isAppOfArity ``ProgramState.globals 1 && isState e then return
  if e.isApp && e.getAppArgs.any isState then return ← add e
  match e with
  | .app f a => offenders σs f; offenders σs a
  | .lam n t b bi | .forallE n t b bi =>
      offenders σs t
      withLocalDecl n bi t fun x => offenders σs (b.instantiate1 x)
  | .letE n t v b _ =>
      offenders σs t; offenders σs v
      withLetDecl n t v fun x => offenders σs (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => offenders σs b
  | _ => add e

/-- A goal `∀ σ₁ … σₙ : ProgramState, P` (`n` is 1 or 2): `P` normalized and every read
generalized, `∀ x₁ … xₖ, P'`.  Fails if a state is still used, naming the places. -/
def generalizeStrict (tac : String) (g : MVarId) : MetaM MVarId := do
  -- the leading states
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let rec count (t : Lean.Expr) (n : Nat) : Nat := match t with
    | .forallE _ dom b _ => if dom.isConstOf ``ProgramState then count b (n + 1) else n
    | _ => n
  let n := count ty 0
  unless n == 1 || n == 2 do
    throwError "{tac}: expected a goal about one or two program states, `∀ σ, …`, got{indentExpr ty}"
  let (σs, g1) ← g.introN n
  let g2 ← normalize g1 σs
  -- where a state is used other than by a read (printed in the states' context): for the error
  -- messages, so looked for when there is an error
  let bad : MetaM MessageData := g2.withContext do
    let (_, bs) ← (offenders σs (← instantiateMVars (← g2.getType))).run #[]
    if bs.isEmpty then pure m!"" else
      addMessageContext m!"\na state is used other than by a read in normal form in{indentD
        (MessageData.joinSep (bs.toList.map (·.2)) Format.line)}"
  -- A unary goal may fix the initial globals (for example after `byphoare`).
  -- Use the relational rule for whole memories before generalizing local reads.
  let (globals, g2) ← if let #[σ] := σs then
      PRHLWp.generalizeGlobals g2 [(σ, "globals")]
    else pure (#[], g2)
  let (_, g3) ← g2.revert σs (preserveOrder := true)
  let g4 ← try
      if n == 1 then generalizeReads g3 else PRHLWp.generalizeReadsRel g3 (normDec := true)
    catch e => throwError "{tac}: the reads cannot be generalized{← bad}\n{e.toMessageData}"
  -- no state may be left
  let ty4 ← instantiateMVars (← g4.getType)
  if (count (← whnfR ty4) 0) > 0 then
    throwError "{tac}: a state is still used after the reads are generalized{← bad}\
      \ngoal:{indentExpr ty4}"
  if globals.isEmpty then return g4
  return (← g4.revert globals (preserveOrder := true)).2

/-- EC's `skip` on a judgment whose code is used up (see the module docstring). -/
def ecSkip (g : MVarId) : MetaM MVarId := StepProfile.step "ec_skip" <| g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let g ← if ty.isAppOf ``hoareStmt then do
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``hoare_skip_of_imp)
      let [g] := gs | throwError "ec_skip: `hoare_skip_of_imp` left {gs.length} goals"
      pure g
    else if ty.isAppOf ``phoareStmt then do
      let gs ← PHoareWp.applyIffMpr ``phoareStmt_skip_iff g
      let [g] := gs | throwError "ec_skip: `phoareStmt_skip_iff` left {gs.length} goals"
      pure g
    else if ty.isAppOf ``prhlStmt then do
      let gs ← PRHLWp.applyLemma ``prhlStmt_skip g
      let #[g] := gs | throwError "ec_skip: `prhlStmt_skip` left {gs.size} goals"
      pure g
    else throwError "ec_skip: not a Hoare, phoare or relational judgment:{indentExpr ty}"
  let g ← g.withContext do
    g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))
  generalizeStrict "ec_skip" g

end GaudisCrypt.ReadNorm

open Lean Elab Tactic in
/-- **EC's `skip`, strict**: on a Hoare triple, a `phoare` judgment or a relational judgment
whose code is `skip`, the implication in read normal form with every read a value
(`Logic/ReadNorm.lean`).  Fails if a state survives. -/
elab "ec_skip" : tactic => liftMetaTactic1 fun g => some <$> GaudisCrypt.ReadNorm.ecSkip g
