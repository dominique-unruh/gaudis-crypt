import GaudisCrypt.Logic.ECAuto

/-! # Introducing the named values left by strict statement automation -/

open Lean Meta Elab Tactic in
/-- **`ec_intro`**: introduce the values a strict `skip` generalized (the goal's leading binders
that are not hypotheses) under their own names (`x`, `x₁`, `rnCount`, …), so that the proof refers
to them by name.  The hypotheses stay in the goal (`intro h`, `rintro ⟨h₁, h₂⟩`). -/
elab "ec_intro" : tactic => liftMetaTactic1 fun g => g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let n ← forallTelescope ty fun xs _ => do
    let mut n := 0
    for x in xs do
      if ← isProp (← inferType x) then break
      n := n + 1
    return n
  let (_, g) ← g.introNP n
  return some g
