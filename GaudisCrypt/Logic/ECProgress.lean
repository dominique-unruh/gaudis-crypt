import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Logic.ECIf
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECTrivial

/-!
# The closer on goals about values: `ec_prep`, `ec_progress`, `ec_close`

    ec_values     -- a goal `∀ σ, …` about program states: every read a value, or an error
    ec_prep       -- introduce, take the hypotheses apart, substitute, simplify the tests
    ec_progress   -- EC's `progress`: `ec_prep`, split the goal, close what closes
    ec_close      -- EC's `auto => /#`: the same, an error if a goal is left

The closer works in two phases.

**First the states go** (`ec_values`): a goal `∀ σ, P` or `∀ σ₁ σ₂, P` about program states (the
side goal of a rule: the guards of an `if`, a `conseq`) is brought to the read normal form and
every read is generalized to a value, as `ec_skip` does (`Logic/ReadNorm.lean`); **a state that
survives is an error** naming the place. Goals already about values, such as those left by
`hoare_auto`, `equiv_auto` or `ec_skip`, stay as they are. The same is done at states bound further
in (EC's final memories, `P → ∀ τ₁ τ₂, frames → Q`, of a `while` or `conseq`), when the
introduction reaches them.  A memory that is in the context (EC's `&m`; the other side's memory
in the side goal of a one-sided `rcond`) is not bound by the goal: its reads, in the goal and the
hypotheses, are made values after the introduction (`generalize_reads_all`), without the check
that it does not survive.

**Preparing the logical goal.** `ec_prep` introduces values under their binder names
and hypotheses anonymously. It simplifies composite reads and reads through writes
before generalizing reads from memories in the context. This keeps frame equalities
available when one side reads a pair and the other reads its components.

It then takes hypotheses apart (`∧`, `∃`, `∨`), uses implications with known premises,
substitutes frame equalities and variables, and simplifies tests and indicators.
For the tuple assignment `(p, n) <- e`, it turns `(p, n) = e` into `p = e.1` and
`n = e.2`. Use `ec_prep -splitPairs` to substitute a whole pair and keep the
components of a destructured argument available by name.

Use `ec_prep`, `ec_progress` and `ec_close` in proof scripts. The older helpers
in `Logic/ECClose.lean` are used internally by simulation and `smt_close`.
-/

namespace GaudisCrypt.ECProgress

open Lean Meta

/-- Introduce every leading binder of the goal (as it is spelled: no unfolding): one that is not
a hypothesis under its own name, a hypothesis without a name.  At a binder that is a program state
(the final memories under the hypotheses of a `while` or `conseq` goal, `P → ∀ τ₁ τ₂, …`) the
rest of the goal is first brought to values, as at the top (`ReadNorm.generalizeStrict`: an error
if such a state survives). -/
partial def introAll (tac : String) (g : MVarId) : MetaM MVarId := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  match ty with
  | .forallE _ dom _ _ =>
      if dom.isConstOf ``ProgramState then
        introAll tac (← ReadNorm.generalizeStrict tac g)
      else if ← isProp dom then introAll tac (← g.intro1).2
      else introAll tac (← g.intro1P).2
  | .letE .. => introAll tac (← g.intro1P).2
  | _ => return g

/-- The first phase: a goal `∀ σ, P` or `∀ σ₁ σ₂, P` about program states in read normal form,
every read a value (`ReadNorm.generalizeStrict`: an error if a state survives); any other goal
as it is. -/
def valuesFirst (tac : String) (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  match ty with
  | .forallE _ dom _ _ =>
      if dom.isConstOf ``ProgramState then ReadNorm.generalizeStrict tac g else return g
  | _ => return g

/-- `e` is a variable or a tuple of variables. -/
partial def varTuple (e : Lean.Expr) : Bool :=
  e.isFVar || (e.isAppOfArity ``Prod.mk 4 && varTuple (e.getArg! 2) && varTuple (e.getArg! 3))

/-- One hypothesis `(x, y) = e` or `e = (x, y)` — a tuple of variables and a term that is not
written as a pair — replaced by the two component equations, `x = e.1` and `y = e.2`.  `none` if
there is no such hypothesis. -/
def splitPairEq (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    let isPair (e : Lean.Expr) : Bool := e.isAppOfArity ``Prod.mk 4
    let (l₁, r₁, l₂, r₂) ←
      if isPair a && varTuple a && !isPair b then
        pure (a.getArg! 2, ← mkAppM ``Prod.fst #[b], a.getArg! 3, ← mkAppM ``Prod.snd #[b])
      else if isPair b && varTuple b && !isPair a then
        pure (← mkAppM ``Prod.fst #[a], b.getArg! 2, ← mkAppM ``Prod.snd #[a], b.getArg! 3)
      else continue
    let T ← whnf (← inferType a)
    let lvls := T.getAppFn.constLevels!
    let proj (c : Name) : Lean.Expr := mkAppN (mkConst c lvls) #[T.getArg! 0, T.getArg! 1]
    let g ← g.assert d.userName (← mkEq l₂ r₂) (← mkCongrArg (proj ``Prod.snd) d.toExpr)
    let g ← g.assert d.userName (← mkEq l₁ r₁) (← mkCongrArg (proj ``Prod.fst) d.toExpr)
    let (_, g) ← g.introNP 2
    return some (← g.clear d.fvarId)
  return none

/-- The facts `mem_eq_reads` read off so far, shared by the tactic runs of a file: for a memories'
equation (its type) and a read `G`, the fact's type.  `ec_progress` runs `ec_prep` again on each
part of the goal it splits, where the fact read off before is still in the context: it is copied
then, not read off again (`simp` by `fp_disjoint`, seconds each). -/
initialize memEqReadCache : IO.Ref (Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr) ←
  IO.mkRef {}

end GaudisCrypt.ECProgress

open Lean Elab Tactic in
/-- EC's `sp` over `(x, y) <- e` leaves `(x, y) = e`: every such hypothesis (a tuple of variables
equal to a term not written as a pair) becomes the component equations `x = e.1`, `y = e.2`,
which the substitution then uses. -/
elab "split_pair_eqs" : tactic => do
  let mut g ← getMainGoal
  for _ in [0:64] do
    let some g' ← GaudisCrypt.ECProgress.splitPairEq g | break
    g := g'
  replaceMainGoal [g]

open Lean Elab Tactic in
/-- **The closer's first phase**: a goal about one or two program states, `∀ σ, P`, in read normal
form with every read a value; an error if a state survives.  Any other goal is left as it is. -/
elab "ec_values" : tactic =>
  liftMetaTactic1 fun g => some <$> GaudisCrypt.ECProgress.valuesFirst "ec_values" g

open Lean Elab Tactic in
/-- Introduce every leading binder: a value under its own name, a hypothesis without a name
(`ec_intro` stops at the first hypothesis; this goes on).  A program state among the binders is
not introduced: its reads are generalized to values first (an error if it survives). -/
elab "ec_intros" : tactic =>
  liftMetaTactic1 fun g => some <$> GaudisCrypt.ECProgress.introAll "ec_intros" g

open Lean Elab Tactic Meta in
/-- **The memories' equation read off, for every read of the goal** (before the reads become
values): for each hypothesis equating two memories' globals as chains of writes (`X.set v (… x)
= Y.set w (… y)`, what `sp` leaves from `byequiv`'s `={glob}`, also inside a conjunction) and each
read `G.get x` of a memory in the goal (a variable, a `glob` region), the hypothesis
`G.get x = G.get y`, when reading `G` through both sides' writes gives that
(`touched_set_of_le_compl` by `fp_disjoint`, the reads' lemmas). -/
elab "mem_eq_reads" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let isVA (e : Lean.Expr) : MetaM Bool := do
    return (← instantiateMVars (← inferType e)).isConstOf ``GaudisCrypt.VariableAssignment
  -- the memories' equations, inside conjunctions
  let hasSet (e : Lean.Expr) : Bool := (e.find? fun t =>
    t.isAppOf ``GaudisCrypt.Setter.set).isSome
  let rec eqsOf (t pf : Lean.Expr) (fuel : Nat) : MetaM (Array Lean.Expr) := do
    match fuel with
    | 0 => return #[]
    | fuel + 1 =>
      let t ← instantiateMVars t
      if t.isAppOfArity ``And 2 then
        return (← eqsOf (t.getArg! 0) (← mkAppM ``And.left #[pf]) fuel) ++
          (← eqsOf (t.getArg! 1) (← mkAppM ``And.right #[pf]) fuel)
      let some (ty, a, b) := t.eq? | return #[]
      if ty.isConstOf ``GaudisCrypt.VariableAssignment && (hasSet a || hasSet b) then
        return #[pf]
      return #[]
  let mut eqs : Array Lean.Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    eqs := eqs ++ (← eqsOf d.type d.toExpr 8)
  if eqs.isEmpty then throwError "mem_eq_reads: no equation of the memories"
  -- the reads of memories in the goal
  let Gs ← IO.mkRef (#[] : Array Lean.Expr)
  Meta.forEachExpr tgt fun e => do
    if e.isAppOfArity ``GaudisCrypt.Getter.get 4 && e.appArg!.isFVar && !e.hasLooseBVars then
      if ← isVA e.appArg! then
        let G := e.getArg! 2
        unless (← Gs.get).contains G do Gs.modify (·.push G)
  let Gs ← Gs.get
  if Gs.isEmpty then throwError "mem_eq_reads: no read of a memory in the goal"
  let mut added := false
  for pf in eqs do
    let eqTy ← instantiateMVars (← inferType pf)
    for G in Gs do
      -- read off before, the fact still in the context: a copy of it (as reading it off again
      -- would give, under the same name)
      if let some T := (← GaudisCrypt.ECProgress.memEqReadCache.get)[(eqTy, G)]? then
        let copied ← withMainContext do
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            unless (← instantiateMVars d.type) == T do continue
            let (_, g') ← (← (← getMainGoal).assert d.userName T d.toExpr).intro1P
            replaceMainGoal [g']
            return true
          return false
        if copied then
          added := true
          continue
      let s ← saveState
      try
        let f ← mkAppM ``GaudisCrypt.Getter.get #[G]
        let pf' ← mkCongrArg f pf
        let pfS ← Term.exprToSyntax pf'
        evalTactic (← `(tactic| (
          have hmem := $pfS
          (try simp (disch := fp_disjoint) only [GaudisCrypt.touched_set_of_le_compl,
            GaudisCrypt.Module.glob_get_set_of_le_compl] at hmem))))
        -- `try simp only [relSimpDecls] at hmem` (`hmem` the last hypothesis), with the theorem
        -- set built once for the file (`ProofMemo.simpOnlyTheoremsOf`): the tactic resolves its
        -- seventy names at every call
        let s' ← saveState
        try
          withMainContext do
            let some d := (← getLCtx).lastDecl | throwError "mem_eq_reads: no hypothesis"
            let ctx ← Simp.mkContext
              (simpTheorems := #[← GaudisCrypt.ProofMemo.simpOnlyTheoremsOf
                GaudisCrypt.PRHLWp.relSimpDecls])
              (congrTheorems := ← getSimpCongrTheorems)
            match (← simpGoal (← getMainGoal) ctx (simprocs := #[])
                (fvarIdsToSimp := #[d.fvarId])).1 with
            | none => replaceMainGoal []
            | some (_, g') => replaceMainGoal [g']
        catch _ => s'.restore
        -- kept only as `G.get x = G.get y`, two memories' reads
        let ok ← withMainContext do
          let some d := (← getLCtx).lastDecl | return false
          let T ← instantiateMVars d.type
          let some (_, l, r) := T.eq? | return false
          let ok := l.isAppOfArity ``GaudisCrypt.Getter.get 4 &&
            r.isAppOfArity ``GaudisCrypt.Getter.get 4 && l.appArg!.isFVar &&
            r.appArg!.isFVar && l.appArg! != r.appArg!
          if ok && !T.hasMVar then
            GaudisCrypt.ECProgress.memEqReadCache.modify (·.insert (eqTy, G) T)
          return ok
        if ok then added := true else s.restore
      catch _ => s.restore
  unless added do throwError "mem_eq_reads: nothing read off"

open Lean Elab Tactic Meta in
/-- **Pairs put back together**: for hypotheses `a.1 = b.1` and `a.2 = b.2` (`a`, `b` variables
of a product type, what taking `={sa, sc}` apart at `x <- (sa, sc)` leaves), the hypothesis
`a = b` (`Prod.ext`), which `subst_vars` then uses (EC's `auto` sees the pair).  Likewise where
a component of both is known as the same value (`a.1 = e`, `b.1 = e`: `x <- (sa, sc)` on both
sides, after `sa`, `sc` were taken to one value). -/
elab "pair_ext_hyps" : tactic => withMainContext do
  -- the equations of the context about a component of a variable
  let isComp (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && e.appArg!.isFVar
  let mut eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  let mut vars : Array Lean.Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    unless isComp l || isComp r do continue
    eqs := eqs.push (l, r, d.toExpr)
    for s in [l, r] do
      if isComp s && !vars.contains s.appArg! then vars := vars.push s.appArg!
  -- a proof of `a.k = b.k` from them (`k` the first or the second component): an equation
  -- between the two, or one of each to the same value.  The components are recognised by their
  -- variable, not by the term: the two may spell the product's types differently.
  let compOf? (e : Lean.Expr) (fst : Bool) : Option Lean.Expr :=
    if e.isAppOfArity (if fst then ``Prod.fst else ``Prod.snd) 3 && e.appArg!.isFVar then
      some e.appArg! else none
  let sides (a : Lean.Expr) (fst : Bool) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
    let mut out := #[]
    for (l, r, h) in eqs do
      if compOf? l fst == some a then out := out.push (r, h)
      else if compOf? r fst == some a then out := out.push (l, ← mkEqSymm h)
    return out
  let proveEq (a b : Lean.Expr) (fst : Bool) : MetaM (Option Lean.Expr) := do
    let xs ← sides a fst
    if let some (_, h) := xs.find? (compOf? ·.1 fst == some b) then return some h
    let ys ← sides b fst
    for (e, h) in xs do
      for (e', h') in ys do
        if e == e' || (← withReducible (isDefEq e e')) then
          return some (← mkEqTrans h (← mkEqSymm h'))
    return none
  -- (not for two variables whose equation is there already: one that `subst_vars` leaves)
  let mut known : Array (Lean.Expr × Lean.Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    if l.isFVar && r.isFVar then known := known.push (l, r)
  let mut added := false
  let mut done : Array Lean.Expr := #[]
  for a in vars, i in [0:vars.size] do
    if done.contains a then continue
    for b in vars[i+1:] do
      if done.contains b || known.contains (a, b) || known.contains (b, a) then continue
      let s ← saveState
      let pf? ← try
          let some h₁ ← proveEq a b true | pure none
          let some h₂ ← proveEq a b false | pure none
          pure (some (← mkAppM ``Prod.ext #[h₁, h₂]))
        catch _ => s.restore; pure none
      let some pf := pf? | continue
      let g ← getMainGoal
      let (_, g') ← (← g.assert `hpair (← inferType pf) pf).intro1
      replaceMainGoal [g']
      added := true
      done := done.push b
  unless added do throwError "pair_ext_hyps: no pair's components"

open Lean Elab Tactic in
/-- Normalize composite reads before generalization. A frame can equate two
individual variables while the goal reads their pair. The pair must be
exposed before we turn the reads into independent values. -/
elab "normalize_frame_reads" : tactic => withMainContext do
  let mentions (name : Name) (e : Expr) := (e.find? (·.isAppOf name)).isSome
  let ty ← instantiateMVars (← getMainTarget)
  let ctx ← getLCtx
  let occurs (name : Name) :=
    mentions name ty || ctx.any fun d => !d.isImplementationDetail && mentions name d.type
  let hasWrite := occurs ``GaudisCrypt.Setter.set
  if hasWrite || occurs ``GaudisCrypt.Getter.get then
    evalTactic (← `(tactic| (
      try simp_reads_all
      all_goals try glob_tuples)))
  if hasWrite then
    evalTactic (← `(tactic| all_goals try simp (disch := fp_disjoint) only
      [GaudisCrypt.touched_set_of_le_compl, GaudisCrypt.Module.glob_get_set_of_le_compl,
       GaudisCrypt.touched_getter_get_ite, GaudisCrypt.Module.glob_get_ite, ite_self] at *))

/-- Prepare a goal about values. Use `ec_prep -splitPairs` to substitute whole pairs
when a proof continues with the components of a destructured argument. -/
macro "ec_prep" noSplit:("-splitPairs")? : tactic => do
  let split ← if noSplit.isSome then `(tactic| skip) else `(tactic| try split_pair_eqs)
  `(tactic| (
  (try mem_eq_reads)
  ec_values
  -- Procedure argument getters can be hidden behind local let bindings.
  (try dsimp only []) <;> ec_intros
  -- the memories' equation that `sp` leaves, read off for the goal's reads before they become
  -- values (`mem_eq_reads`)
  all_goals try mem_eq_reads
  all_goals normalize_frame_reads
  -- a memory of the context (the other side's, in the side goal of a one-sided rule): its reads
  -- values too
  all_goals try generalize_reads_all
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try mp_hyps
  all_goals try casesm* _ ∧ _
  all_goals try subst_frames
  all_goals $split:tactic
  all_goals try subst_named
  all_goals try subst_vars
  all_goals try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true',
    Bool.not_eq_eq_eq_not, Bool.not_true, not_lt, not_le, and_true, true_and,
    GaudisCrypt.indicatorE_eq_one_iff, ite_true, ite_false, Prod.mk.injEq, ite_self] at *
  -- what the simplification took apart
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try mp_hyps
  all_goals try casesm* _ ∧ _
  all_goals try subst_named
  all_goals try subst_vars
  -- the pairs taken apart, put back together (`x <- (sa, sc)` against `={sa, sc}`); again
  -- after one is: two pairs can have the same components only then
  all_goals repeat (pair_ext_hyps; subst_vars)))

open Lean Elab Tactic Meta in
/-- **The memories' equation read off** (EC's `auto` after `sp` through a game's initializations):
a goal `G.get x = G.get y` (a variable or a `glob` region read in two memories), and a hypothesis
`a = b` equating the two memories' globals as chains of writes (`X.set v (… x) = Y.set w (… y)`,
what `sp` leaves from `byequiv`'s `={glob}`): `G.get` of both sides, read through the writes
(`simp_reads_all`; `touched_set_of_le_compl` by `fp_disjoint` for a region), is the goal. -/
elab "mem_eq_read" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, l, r) := tgt.eq? | throwError "mem_eq_read: not an equation"
  unless l.isAppOfArity ``GaudisCrypt.Getter.get 4 && r.isAppOfArity ``GaudisCrypt.Getter.get 4 do
    throwError "mem_eq_read: not an equation of reads"
  let G := l.getArg! 2
  unless ← isDefEq G (r.getArg! 2) do throwError "mem_eq_read: two different reads"
  let hasSet (e : Lean.Expr) : Bool := (e.find? fun t =>
    t.isAppOf ``GaudisCrypt.Setter.set).isSome
  let Gs ← Term.exprToSyntax G
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (ty, a, b) := (← instantiateMVars d.type).eq? | continue
    unless ty.isConstOf ``GaudisCrypt.VariableAssignment && (hasSet a || hasSet b) do continue
    let s ← saveState
    try
      let hs ← Term.exprToSyntax d.toExpr
      let hG := mkIdent `hG_mem
      evalTactic (← `(tactic| (
        have $hG := congrArg (GaudisCrypt.Getter.get $Gs) $hs
        (try simp (disch := fp_disjoint) only [GaudisCrypt.touched_set_of_le_compl,
          GaudisCrypt.Module.glob_get_set_of_le_compl] at $hG:ident)
        (try simp_reads_all)
        first | exact $hG | exact ($hG).symm)))
      return
    catch _ => s.restore
  throwError "mem_eq_read: no equation of the memories gives it"

/-- **EC's `progress`** on a goal about values: `ec_prep`, the goal split (`∧`, `if`), each part
closed by `rfl`, an assumption (either way round), `trivial`, `omega` (also with the boolean
guards `(a && b) = true`/`= false` taken apart) or `simp_all`; the parts it cannot close are left
as they were. -/
syntax "ec_progress" : tactic

macro_rules
  | `(tactic| ec_progress) => `(tactic| focus (
      ec_prep
      all_goals first
        | done
        | ec_trivial
        | rfl
        | assumption
        | (apply Eq.symm; assumption)
        | omega
        -- a split loop's guard, `(a && b) = true` or `= false` (and `decide p = !false`), taken
        -- apart for `omega` only where that closes the goal: a `= false` is a case split, which
        -- would leave two goals where there was one
        | (simp only [Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_false, decide_eq_true_eq,
            decide_eq_false_iff_not] at *; omega)
        | (apply And.intro <;> ec_progress)
        | (split_ifs <;> ec_progress)
        | (intro _; ec_progress)
        | mem_eq_read
        | simp_all_done_safe
        | skip))

/-- **EC's `auto => /#`** on a goal about values: `ec_progress`, an error if a goal is left
(then nothing is changed). -/
macro "ec_close" : tactic => `(tactic| focus (
  ec_progress
  first
    | done
    | fail "ec_close: a goal is left (state the lemmas EC's `smt` is given, or close it by hand)"))

/-- Two-sided `stmt_if` with agreement of the tests proved by `ec_close`.
Leaves the then and else branches in order. Use plain `stmt_if` to prove the guard by hand. -/
macro "stmt_if!" : tactic => `(tactic| focus (stmt_if; case guard => ec_close))
