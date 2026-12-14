import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.FelTactic

/-!
# EasyCrypt's `call (: inv)` on an abstract module, in a Hoare triple

    hoare_call (: 0 < §count)

On a Hoare triple about a statement ending in `x <- call A(O) (…)`, `A` an abstract module applied
to its oracles `O` (one module, or several: `A(C, R)`, a product of oracle interfaces): the
oracles' procedures keep `inv`, and before the call `inv` holds and every result and globals
keeping it give the postcondition (`hoareStmt_call_inv`).

Goals, in EC's order: one per oracle procedure (`oracle`: the interfaces from the last to the
first, the procedures of each interface in the order of their declaration, as `equiv_call` has
them), then the code before the call (`pre`).  `inv` is written like the triple's conditions; it
reads global variables outside `A`'s footprint.

The representation of `A` is the canonical one of its oracles' module type
(`hoare_oracle_repr`): no `T.ext` written by hand is needed.  `A`'s disjointness from what `inv`
reads and the countability of the oracles' arguments are discharged as for `fel`.
-/

namespace GaudisCrypt

/-- The canonical representation of a functor over a first-order oracle interface (a module type,
or a product of them). -/
theorem hoare_oracle_repr {T : Type 1} [IsModule T] {sig : ProcedureSignature}
    (A : Module.Arr T (Module.Proc sig))
    (ext : T → ((Module.moduleTypeRep T).holesApp .empty).Instantiation)
    (hT : (Module.moduleTypeRep T).FirstOrder := by module_first_order)
    (hne : ((Module.moduleTypeRep T).holesApp .empty).AllNonempty := by holes_nonempty)
    (hext : ∀ O, ext O = (Module.moduleTypeRep T).extOf (Module.cast T O) := by
      intro _; rfl) :
    Module.Representable A ext :=
  Module.representable_of_firstOrder hT (fun n => hne.index n) ext hext A

open Lean Meta Elab Tactic FelTactic ECCall in
/-- **EC's `call (: inv)` on an abstract module**, in a Hoare triple about a statement ending in
`x <- call A(O) (…)`: the oracles keep `inv` (goals `oracle`, one triple per oracle procedure),
and before the call `inv` holds and every result and globals keeping it give the postcondition
(goal `pre`).  EC's order: the oracles' procedures (the last interface first, each interface's
procedures in the order of their declaration), then `pre`.  See the module docstring. -/
elab "hoare_call" " (" ": " I:term ")" : tactic => focus do
  liftMetaTactic1 fun g => some <$> Judgment.onStmt (HoareSplit.splitSeq 1) g
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``GaudisCrypt.hoareStmt 3 do
    throwError "hoare_call (: inv): expected a goal `hoareStmt A s B`, got{indentExpr ty}"
  let some callee ← g.withContext (lastCalleeModule? (ty.getArg! 1))
    | throwError "hoare_call (: inv): the last statement is not a call of a module's procedure"
  unless callee.isAppOfArity ``GaudisCrypt.Module.app 6 do
    if (callee.find? (·.isAppOfArity ``GaudisCrypt.Module.app 6)).isSome then
      throwError "hoare_call (: inv): a procedure of an abstract module with several \
        procedures (`A(O).f`) is not supported yet:{indentExpr callee}"
    throwError "hoare_call (: inv): the callee is not an abstract module applied to its \
      oracles (`A(O)`):{indentExpr callee}"
  let O := callee.getArg! 5
  -- `inv` as a function of the state, as `hoare_while` reads its invariant
  let IF ← g.withContext do
    let vars := (← ProgramSyntax.frameVars #[ty.getArg! 0, ty.getArg! 1, ty.getArg! 2] #[]).filter
      (·.nameable)
    let mut stx ← `((GaudiExpr[ $I ] : Getter Prop ProgramState).get)
    for v in vars.reverse do
      let some slot := v.slots[0]? | continue
      stx ← `(letI $(mkIdent (.mkSimple v.name)) := $(← Term.exprToSyntax slot); $stx)
    let e ← Term.elabTermEnsuringType stx (← mkArrow (mkConst ``GaudisCrypt.ProgramState)
      (mkSort Level.zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let (L, fs) ← g.withContext (inferView [IF])
  -- the oracles' procedures as the canonical `ext` of their module type gives them
  let T ← g.withContext (inferType O)
  let (rule, comps) ← g.withContext do
    let TS ← Term.exprToSyntax T
    let ext ← `(fun O => (Module.moduleTypeRep $TS).extOf (Module.cast $TS O))
    let rule ← `(tactic| refine hoareStmt_call_inv (L := $(← Term.exprToSyntax L)) _
      $ext (hoare_oracle_repr _ $ext) ?hdisj ?hc _ $(← Term.exprToSyntax fs[0]!) ?oracle ?pre)
    pure (rule, ← components T O false)
  evalTactic rule
  untagGoals
  closeTagged `hdisj (← `(tactic| ((try simp only [Footprint.lens_pair]); fp_disjoint)))
  let ps ← g.withContext (comps.mapM fun (C, X) => procsOf C X)
  let k := ps.flatten.size
  let mut oracles : Array MVarId := #[]
  let mut rest : Array MVarId := #[]
  for goal in ← getGoals do
    match ← goal.getTag with
    | `hc =>
      for h in ← splitHoles goal k do
        let [] ← evalTacticAt (← `(tactic| first | infer_instance |
          (dsimp only [ProcedureSignature.ParamType, typeListToTuple]; infer_instance))) h
          | throwError "hoare_call (: inv): an oracle's argument type is not countable"
    | `oracle =>
      -- the holes run from the first interface to the last: the groups reversed, each in order
      let hs := (← splitHoles goal k).toArray
      let mut start := k
      for group in ps.reverse do
        start := start - group.size
        for i in [:group.size] do
          let h ← niceGoal hs[start + i]! O group[i]! group[i]!
          h.setTag `oracle
          oracles := oracles.push h
    | _ => rest := rest.push goal
  -- EC's order: the oracles, then the code before the call
  let pre ← rest.filterM fun g' => return (← g'.getTag) == `pre
  setGoals (oracles ++ pre ++ rest.filter (!pre.contains ·)).toList

end GaudisCrypt
