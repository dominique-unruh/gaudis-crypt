import Lean

/-!
# `ec_trivial`: Lean's `trivial` for the side goals of the judgment tactics

The judgment tactics close their side goals in the user's context, which may hold any fact stated
before (EC's `have Wbnds := W64.to_uint_cmp.` in front of `proc`).  Lean's `trivial` calls
`contradiction`, which evaluates every hypothesis without free variables by `decide`; a fact
`∀ x : W64.t, …` is decidable by going through the `2 ^ 64` words, and the evaluation ends in
"maximum recursion depth has been reached", an error that `first` and `try` do not catch.
`ec_trivial` is `trivial` with that evaluation left out for hypotheses with a binder.
-/

open Lean Meta Elab Tactic in
/-- Lean's `contradiction`, except that a closed hypothesis with a binder in it is not evaluated
by `decide`.  `contradiction` evaluates every hypothesis without free variables; for one like
EC's `have Wbnds := W64.to_uint_cmp` (`∀ x : W64.t, …`, decidable by going through the `2 ^ 64`
words) that evaluation runs into the recursion limit, an error that `first` does not catch. -/
elab "ec_contradiction" : tactic => liftMetaTactic fun g => g.withContext do
  if ← g.contradictionCore { useDecide := false } then return []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.hasFVar || t.hasMVar then continue
    if (t.find? fun e => e.isForall || e.isLambda).isSome then continue
    try
      let dec ← mkDecide t
      let r ← withDefault <| whnf dec
      if r.isConstOf ``false then
        let hn := mkAppN (mkConst ``of_decide_eq_false) <| dec.getAppArgs.push (← mkEqRefl dec)
        g.assign (← mkAbsurd (← g.getType) d.toExpr hn)
        return []
    catch _ => pure ()
  throwTacticEx `ec_contradiction g

/-- Lean's `trivial` with `ec_contradiction` for `contradiction`: what the judgment tactics close
their side goals with, in a context that may hold any fact the user stated (see
`ec_contradiction`). -/
syntax "ec_trivial" : tactic

macro_rules | `(tactic| ec_trivial) => `(tactic| assumption)
macro_rules | `(tactic| ec_trivial) => `(tactic| rfl)
macro_rules | `(tactic| ec_trivial) => `(tactic| ec_contradiction)
macro_rules | `(tactic| ec_trivial) => `(tactic| decide)
macro_rules | `(tactic| ec_trivial) => `(tactic| apply True.intro)
macro_rules | `(tactic| ec_trivial) => `(tactic| apply And.intro <;> ec_trivial)
