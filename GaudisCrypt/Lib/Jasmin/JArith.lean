import GaudisCrypt.Lib.Jasmin.JWordLemmas

/-!
# `jasmin_arith`: the arithmetic of carries

A specification of multi-limb arithmetic is an equation between integers; the program computes
with `addc`, `subc`, `mulu`.  `jasmin_arith` closes such a goal: it unfolds the library's names
(`jasmin_simp`), states for every `addc`, `subc`, `mulu` of the goal what it computes
(`JWord.addc_spec`, …), bounds every word and every carry, and calls `omega`.

It also knows the values of sums, differences and comparisons of words modulo `2 ^ n` (as
`bv_omega`), which is what a loop counter in a register needs: `to_uint (i + 1) = to_uint i + 1`
from `i \ult 4`.
-/

namespace GaudisCrypt.Jasmin

open Lean Elab Tactic Meta

namespace JArith

/-- The subterms of `e` that satisfy `p` (no bound variable in them), each once. -/
partial def collect (p : Lean.Expr → Bool) (e : Lean.Expr) (acc : Array Lean.Expr) :
    Array Lean.Expr :=
  let acc := if p e && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collect p a (collect p f acc)
  | .lam _ t b _ | .forallE _ t b _ => collect p b (collect p t acc)
  | .letE _ t v b _ => collect p b (collect p v (collect p t acc))
  | .mdata _ b | .proj _ _ b => collect p b acc
  | _ => acc

/-- The subterms satisfying `p` in the goal and its hypotheses. -/
def collectAll (p : Lean.Expr → Bool) : TacticM (Array Lean.Expr) := withMainContext do
  let mut acc := collect p (← instantiateMVars (← getMainTarget)) #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      acc := collect p (← instantiateMVars d.type) acc
  return acc

/-- Add the fact proved by `pr` to the goal. -/
def addFact (pr : Lean.Expr) : TacticM Unit := do
  let g ← getMainGoal
  let g ← g.assert `h (← inferType pr) pr
  let (_, g) ← g.intro1
  replaceMainGoal [g]

end JArith

open JArith in
/-- `jasmin_arith` closes an arithmetic goal about `addc`, `subc`, `mulu` and the values of
words: it unfolds the names of Jasmin's library, adds the specification of every `addc`, `subc`,
`mulu` and the bounds of every word and carry, and calls `omega`. -/
elab "jasmin_arith" : tactic => do
  evalTactic (← `(tactic| try simp only [jasmin_simp, BitVec.ofInt_ofNat] at *))
  -- what each carry operation computes
  for (op, spec) in [(``JWord.addc, ``JWord.addc_spec), (``JWord.subc, ``JWord.subc_spec)] do
    for e in ← collectAll (fun e => e.isAppOfArity op 4) do
      withMainContext do
        let args := e.getAppArgs
        let hn ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, args[0]!])
        addFact (← mkAppM spec #[args[1]!, args[2]!, args[3]!, hn])
  for e in ← collectAll (fun e => e.isAppOfArity ``JWord.mulu 3) do
    withMainContext do
      let args := e.getAppArgs
      addFact (← mkAppM ``JWord.mulu_spec #[args[1]!, args[2]!])
  -- the values of sums, differences, comparisons of words (what `bv_omega` knows)
  evalTactic (← `(tactic| try simp only [bitvec_to_nat, BitVec.ult, BitVec.ule,
    decide_eq_true_eq, decide_eq_false_iff_not] at *))
  -- the bounds of the words and of the carries
  for e in ← collectAll (fun e => e.isAppOfArity ``BitVec.toNat 2) do
    withMainContext do addFact (← mkAppM ``BitVec.isLt #[e.appArg!])
  for e in ← collectAll (fun e => e.isAppOfArity ``b2i 1) do
    withMainContext do addFact (← mkAppM ``b2i_bounds #[e.appArg!])
  evalTactic (← `(tactic| try simp only [b2i_false, b2i_true, BitVec.toNat_ofNat,
    BitVec.toNat_zero, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.zero_mod,
    Nat.cast_zero, Nat.cast_ofNat] at *))
  evalTactic (← `(tactic| omega))

end GaudisCrypt.Jasmin
