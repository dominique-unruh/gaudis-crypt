import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Logic.ReadNorm
import GaudisCrypt.Logic.StateEq
import GaudisCrypt.Logic.GlobWrites
import GaudisCrypt.Logic.ECLossless
import GaudisCrypt.Logic.ECTrivial
import GaudisCrypt.Logic.ScriptLookahead

/-!
# Judgment-specific automation

* `hoare_auto` and `equiv_auto` run backwards over the code, then use the same
  strict `ec_skip` and closing steps. A call or loop leaves a program judgment.
* `phoare_auto` shares unary weakest preconditions with `hoare_auto`. The expectation
  path shares the strict finish. `PHoareRnd` handles events at exact probability
  one using the event rules.
* For a logical goal, use `ec_close` from `ECProgress`.

The following tactics work on expectations left by a sampling:

    rnd_pred1 v    -- EC's `rnd (pred1 v)`: `f a ≤ [v = a]`, bounded by `d {v}`
    rnd_bound      -- EC's `rnd` with a lossless distribution: `f a ≤ r` for every `a`
    rnd_null       -- EC's `hoare`: `f` is `0` on the support, whatever the bound

Each leaves the pointwise goal (the obligation EC's `auto` would leave after the step).
-/

namespace GaudisCrypt

namespace SubProbability

variable {α : Type} {d : SubProbability α} {f : α → ENNReal} {r : ENNReal}

/-- EC's `rnd (pred1 v)` on an upper bound: an expectation below the indicator of `v` is at most
the mass of `v`. -/
theorem expected_le_of_le_pred1 (v : α) (h : ∀ a, f a ≤ indicatorE (v = a))
    (hv : d.1 {v} ≤ r) : d.expected f ≤ r := by
  refine le_trans ?_ hv
  calc d.expected f ≤ d.expected (fun a => indicatorE (v = a)) := by
        rw [SubProbability.expected_eq_tsum, SubProbability.expected_eq_tsum]
        exact ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
    _ ≤ d.1 {v} := by
        rw [SubProbability.expected_eq_tsum,
          tsum_eq_single v (fun a ha => by simp [indicatorE, Ne.symm ha])]
        simp [indicatorE]

/-- EC's `rnd` on a lossless distribution: a pointwise bound is a bound of the expectation (the
total mass is at most `1`). -/
theorem expected_le_of_le (h : ∀ a, f a ≤ r) : d.expected f ≤ r := by
  calc d.expected f ≤ d.expected (fun _ => r) := by
        rw [SubProbability.expected_eq_tsum, SubProbability.expected_eq_tsum]
        exact ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
    _ ≤ r := by
        letI : MeasurableSpace α := ⊤
        change ∫⁻ _, r ∂d.1 ≤ r
        rw [MeasureTheory.lintegral_const]
        calc r * d.1 Set.univ ≤ r * 1 := by gcongr; exact d.2.1
          _ = r := mul_one r

/-- EC's `hoare` (probability `0`): an expectation null on the support is below anything. -/
theorem expected_le_of_null (h : ∀ a ∈ d.support, f a = 0) : d.expected f ≤ r :=
  (le_of_eq (SubProbability.expected_eq_zero_of_support h)).trans bot_le

end SubProbability

/-- An event's indicator is `1` exactly when the event holds (what a `phoare … = 1` leaves). -/
@[simp] theorem indicatorE_eq_one_iff (Q : Prop) : indicatorE Q = 1 ↔ Q := by
  by_cases h : Q <;> simp [indicatorE, h]

/-- Equal on a region `R` (EC's `={glob C}`), so equal on each variable inside it
(`={C.c, C.queries}`, a concrete module's `glob` being its variables). -/
theorem Lens.get_eq_of_touched_getter_eq {β m : Type*} (x : Lens β m) {R : Footprint m}
    (hx : x.footprint ≤ R) {σ σ' : m} (h : R.touched_getter.get σ = R.touched_getter.get σ') :
    x.get σ = x.get σ' :=
  (Lens.footprint_touched_getter_eq_iff x σ σ').1 (Footprint.touched_getter_eq_of_le hx h)

namespace ECAuto

open Lean Meta Elab Tactic in
/-- **EC's `={glob C}` as the equalities of `C`'s variables**: for each hypothesis
`R.touched_getter.get a = R.touched_getter.get b`, the hypotheses `x.get a = x.get b` for the
variables `x` read at `a` or `b` (in the goal or a hypothesis) that lie inside `R`: `R` a region of
variables among which `x` is (`fp_le`), or a concrete module's footprint and the module writes `x`
(`fp_writes`). -/
def globReads (g : MVarId) : TacticM MVarId := g.withContext do
  let lctx ← getLCtx
  -- the regions kept equal
  let mut eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, l, r) := ty.eq? | continue
    unless l.isAppOfArity ``Getter.get 4 && r.isAppOfArity ``Getter.get 4 do continue
    let (G, G') := (l.getArg! 2, r.getArg! 2)
    unless G.isAppOfArity ``Footprint.touched_getter 2 && G == G' do continue
    eqs := eqs.push (d.toExpr, G.appArg!, l.getArg! 3, r.getArg! 3)
  if eqs.isEmpty then return g
  -- the variables read
  let mut texts : Array Lean.Expr := #[← instantiateMVars (← g.getType)]
  for d in lctx do
    unless d.isImplementationDetail do texts := texts.push (← instantiateMVars d.type)
  let mut g := g
  for (h, R, a, b) in eqs do
    let xs ← IO.mkRef (#[] : Array Lean.Expr)
    for t in texts do
      Meta.forEachExpr t fun e => do
        if e.isAppOfArity ``Getter.get 4 && (e.getArg! 2).isAppOfArity ``Lens.toGetter 3 then
          let st := e.getArg! 3
          let x := (e.getArg! 2).appArg!
          if (st == a || st == b) && !x.hasLooseBVars &&
              !(← xs.get).contains x then
            xs.modify (·.push x)
    for x in ← xs.get do
      let s ← saveState
      -- `x` inside `R`: a region of variables among which `x` is (`fp_le`), or a concrete
      -- module's that writes `x` (`fp_writes`)
      let viaLe : TacticM Lean.Expr := do
        let hle ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LE.le #[← mkAppM ``Lens.footprint #[x], R])
        let [] ← Tactic.run hle.mvarId! (evalTactic (← `(tactic| fp_le))) | failure
        mkAppM ``Lens.get_eq_of_touched_getter_eq #[x, ← instantiateMVars hle, h]
      let viaWrites : TacticM Lean.Expr := do
        let hw ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Footprint.HasWrites #[R, x])
        GlobWrites.goModule hw.mvarId!
        mkAppM ``Lens.get_eq_of_touched_getter_eq_of_hasWrites #[x, ← instantiateMVars hw, h]
      try
        let pf ← try viaLe catch _ => s.restore; viaWrites
        let (_, g') ← (← g.assert `hglob (← inferType pf) pf).intro1P
        g := g'
      catch _ => s.restore
  return g

open Lean Meta Elab Tactic

/-- EC's `auto` on the statement judgment `g` (a registered one): wp over the statements from the
end (`Judgment.wpOne`: deterministic code, samplings, conditionals) until a call or `skip`. -/
def wpAll (g : MVarId) : MetaM MVarId := StepProfile.step "wp: all" do
  let mut g := g
  for _ in [0:1000] do
    let (d, ty) ← Judgment.descOf g none
    let st := ty.getArg! d.stmtArg
    let k ← ECSim.lastKind st
    if k == .skip || k == .call then break
    let s ← saveState
    try g ← Judgment.wpOne g none
    catch _ =>
      s.restore
      break
  return g

/-- The precondition (argument `0`) with its reads of pairs of globals taken apart
(`(§(Lens.pair X Y)).1` is `§X`), so that `skip` generalizes the reads to plain variables (as
`fel`'s view of several variables reads them). -/
def splitPairReads (g : MVarId) : MetaM MVarId := do
  let s ← saveState
  try Judgment.simpArg g 0 [``Lens.pair, ``eval_lens_global] []
  catch _ => s.restore; return g

/-- Hoare and probabilistic Hoare statements use the same backwards traversal.
The registered rules determine how to handle a sampling. -/
def wpUnary : TacticM Unit :=
  liftMetaTactic1 fun g => some <$> (wpAll g >>= splitPairReads)

end ECAuto

open Lean Elab Tactic in
/-- **EC's `={glob C}` as `={C.c, C.queries}`** in a closer: see `ECAuto.globReads`. -/
elab "glob_reads" : tactic => do replaceMainGoal [← ECAuto.globReads (← getMainGoal)]

/-- The samplings' mass where the distribution is lossless (`@[ec_lossless]`, EC's `auto`), in the
goal, and nothing else: the other reductions of `simp` (projections, `β`, `ζ`, …) are off
(`Simp.neutralConfig`), so that the goal keeps the form the hand proofs after `auto` read.  A
clone's distribution is read as the value the clone gave it (`clone_distr`: EC's `op dout <- v`
is a substitution, the clone's code samples from `v`). -/
macro "lossless_simp" : tactic => `(tactic|
  simp (config := Lean.Meta.Simp.neutralConfig) only [clone_distr, ec_lossless])

namespace ECAuto

open Lean Meta Elab Tactic

/-- Check the judgment before any program transformation. One-sided rules can leave
an outer memory binder. -/
def requireJudgment (tac : String) (expected : Name) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  let ty := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
  unless ty.isAppOf expected do
    throwError "{tac}: expected a {expected} judgment, got{indentExpr ty}"

/-- Is the code of the judgment `g` used up (`skip`, on both sides of a relational one)? -/
def codeIsSkip (g : MVarId) : MetaM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let isSkip (st : Lean.Expr) : MetaM Bool := do return (← ECSim.lastKind st) == .skip
  if ty.isAppOfArity ``prhlStmt 4 then
    return (← isSkip (ty.getArg! 1)) && (← isSkip (ty.getArg! 2))
  if ty.isAppOf ``hoareStmt || ty.isAppOf ``phoareStmt then
    let (d, ty') ← Judgment.descOf g none
    return ← isSkip (ty'.getArg! d.stmtArg)
  return false

/-- Finish a Hoare, expectation or relational calculation. Keep the judgment if there
is code left. Otherwise require every state read to become a value. -/
def finish (self : Syntax) : TacticM Unit := do
  -- the samplings' mass where the distribution is lossless (`ec_lossless`)
  evalTactic (← `(tactic| try lossless_simp))
  -- the code used up: the strict `skip`
  if ← codeIsSkip (← getMainGoal) then
    liftMetaTactic1 fun g => some <$> ReadNorm.ecSkip g
    -- `glob A` read past writes outside it (EC's `auto` reads `glob` off the code: the
    -- initializations of other modules' variables leave it alone): `touched_set_of_le_compl`,
    -- `Module.glob_get_set_of_le_compl`
    let globPastWrite ← withMainContext do
      let ty ← instantiateMVars (← getMainTarget)
      return (ty.find? fun e => e.isAppOfArity ``GaudisCrypt.Getter.get 4 &&
        ((e.getArg! 2).isAppOf ``GaudisCrypt.Footprint.touched_getter ||
          (e.getArg! 2).isAppOf ``GaudisCrypt.Module.glob) &&
        (e.getArg! 3).isAppOf ``GaudisCrypt.Setter.set).isSome
    if globPastWrite then
      evalTactic (← `(tactic|
        try simp (disch := fp_disjoint) only [GaudisCrypt.touched_set_of_le_compl,
          GaudisCrypt.Module.glob_get_set_of_le_compl]))
    -- what EC's `auto` closes by itself (closed, or left as `ec_skip` left it; also when an
    -- attempt runs into a runtime limit, maximum recursion depth in `simp_all` on quantified
    -- facts about a map being set, which `try` does not catch).  Not attempted where the script
    -- goes on with this goal: the attempt then has to fail (`Logic/ScriptLookahead.lean`)
    if (← getUnsolvedGoals).length == 1 then
      if ← ScriptLookahead.nextNeedsGoal self then return
    let s ← saveState
    tryCatchRuntimeEx (evalTactic (← `(tactic| (intros; first
      | rfl
      | ec_trivial
      | exact le_rfl
      | (clear_decl_hyps; simp_all; done)
      | ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *)
         casesm* _ ∧ _; (try subst_vars); glob_reads
         first | assumption | (clear_decl_hyps; simp_all; done))
      -- the states before the same initializations on both sides, equal (EC's memories after
      -- `sp`: `={glob D}` for any `D`): `subst_states`, then the states are one
      | (casesm* _ ∧ _, Exists _; subst_states; (try subst_vars);
         first | rfl | (clear_decl_hyps; simp_all; done))))))
      fun _ => s.restore

end ECAuto

open Lean Elab Tactic ECAuto in
/-- Reduce a Hoare statement to a value goal or a remaining call or loop. -/
elab "hoare_auto" : tactic => do
  let self ← getRef
  requireJudgment "hoare_auto" ``hoareStmt
  wpUnary
  finish self

open Lean Elab Tactic ECAuto in
/-- Work backwards on both sides, coupling paired samplings before trying
a one-sided sampling. -/
elab "equiv_auto" : tactic => do
  let self ← getRef
  requireJudgment "equiv_auto" ``prhlStmt
  evalTactic (← `(tactic| (
    (try stmt_wp)
    (repeat (first
      | (equiv_rnd; try stmt_wp)
      | (equiv_rnd{1}; try stmt_wp)
      | (equiv_rnd{2}; try stmt_wp))))))
  finish self

-- the variables the steps introduce (`a`, `ha`) are the proof's to name: not hygienic
set_option hygiene false

/-- **EC's `rnd (pred1 v)`** on a goal `d.expected f ≤ r`: the goal `f a ≤ [v = a]` for every
`a` (`a` introduced), then `d {v} ≤ r` unless `le_rfl` closes it. -/
macro "rnd_pred1 " v:term:max : tactic => `(tactic|
  (refine SubProbability.expected_le_of_le_pred1 $v (fun a => ?_) ?_
   rotate_left
   first | exact le_rfl | rotate_right))

/-- **EC's `rnd`** with a lossless distribution, on a goal `d.expected f ≤ r`: the goal
`f a ≤ r` for every `a` (`a` introduced). -/
macro "rnd_bound" : tactic => `(tactic|
  refine SubProbability.expected_le_of_le (fun a => ?_))

/-- **EC's `hoare`** (probability `0`) on a goal `d.expected f ≤ r`: the goal `f a = 0` for every
`a` in the support (`a`, `ha` introduced). -/
macro "rnd_null" : tactic => `(tactic|
  refine SubProbability.expected_le_of_null (fun a ha => ?_))

set_option hygiene true

end GaudisCrypt
