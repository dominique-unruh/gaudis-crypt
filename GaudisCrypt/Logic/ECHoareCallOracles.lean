import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.FelTactic

/-!
# Hoare calls with several oracle procedures

    hoare_call_oracles (: §Counter.left ≤ §Counter.right)

For a last call to an abstract module applied to a product of oracle interfaces,
prove the invariant for each oracle procedure and then for the code before the call.
As in `equiv_call`, the interfaces are visited from right to left and the procedures
of each interface in declaration order. The invariant can read globals outside
the abstract module's footprint.
-/

namespace GaudisCrypt

/-- Use the canonical representation of a first-order oracle interface, including products. -/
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
/-- Apply the invariant call rule, leaving one goal per oracle procedure and a prefix goal. -/
elab "hoare_call_oracles" " (" ": " inv:term ")" : tactic => focus <| withMainContext do
  liftMetaTactic1 fun g => some <$> Judgment.onStmt (HoareSplit.splitSeq 1) g
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``hoareStmt 3 do
    throwError "hoare_call_oracles: expected a Hoare statement"
  let some callee ← lastCalleeModule? (ty.getArg! 1)
    | throwError "hoare_call_oracles: expected a final procedure call"
  let some c := callee.find? (·.isAppOfArity ``GaudisCrypt.Module.app 6)
    | throwError "hoare_call_oracles: expected a call with oracle arguments"
  let O := c.getArg! 5
  let T ← inferType O
  let TS ← Term.exprToSyntax T
  let ext ← `(fun O => (Module.moduleTypeRep $TS).extOf (Module.cast $TS O))
  let I ← Term.elabTerm (← `((GaudiExpr[ $inv ] : Getter Prop ProgramState).get)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let (L, fs) ← inferView [← instantiateMVars I]
  evalTactic (← `(tactic| refine hoareStmt_call_inv (L := $(← Term.exprToSyntax L)) _
    $ext (hoare_oracle_repr _ $ext) ?hdisj ?hc _
    $(← Term.exprToSyntax fs[0]!) ?oracle ?pre))
  untagGoals
  closeTagged `hdisj (← `(tactic| ((try simp only [Footprint.lens_pair]); fp_disjoint)))
  let cs ← components T O false
  let ps ← cs.mapM fun (C, X) => procsOf C X
  let k := ps.flatten.size
  let mut result := #[]
  for goal in ← getGoals do
    match ← goal.getTag with
    | `hc =>
      for h in ← splitHoles goal k do
        let [] ← evalTacticAt (← `(tactic| first | infer_instance |
          (dsimp only [ProcedureSignature.ParamType, typeListToTuple]; infer_instance))) h
          | throwError "hoare_call_oracles: expected countable oracle arguments"
    | `oracle =>
      -- Hole indices run left to right. Reverse the groups, keeping each group in order.
      let hs := (← splitHoles goal k).toArray
      let mut start := k
      for group in ps.reverse do
        start := start - group.size
        for i in [:group.size] do
          let h ← niceGoal hs[start + i]! O group[i]! group[i]!
          h.setTag `oracle
          result := result.push h
    | _ => result := result.push goal
  setGoals result.toList

end GaudisCrypt
