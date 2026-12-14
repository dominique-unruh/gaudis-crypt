import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.FelTactic

/-!
# EasyCrypt's `call (: inv)` on an abstract module, in a Hoare triple

    hoare_call (: 0 < §count)

On a Hoare triple about a statement ending in `x <- call A(O) (…)`, `A` an abstract module applied
to its oracles `O` (one module, or several: `A(C, R)`, a product of oracle interfaces), or in a
call of a named procedure of it, `x <- call A(O).f (…)` (`hoareStmt_call_inv_accessor`): the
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

/-- `hoareStmt_call_inv` for a named procedure `A(O).f` of an abstract module (`A : T →ₘ B`, `B`
a module type with procedures, `acc` its accessor `B.f`): the rule for the functor `B.f ∘ A` into
a procedure, the accessor touching nothing. -/
theorem hoareStmt_call_inv_accessor {Ω : Type} {L : Lens Ω VariableAssignment}
    {T B : Type 1} [IsModule T] [IsModule B] {sig : ProcedureSignature} {holes : HoleSigs}
    {acc : B → Module.Proc sig} (U : ModuleTypeUtilities B (Module.Proc sig) acc)
    (D : Module.Arr T B) (ext : T → holes.Instantiation)
    (hD : Module.Representable (Module.comp U.accessorModule D) ext)
    (hacc : FVP.fvP U.accessorModule ≤ ⊥) (hdisj : FVP.fvP D ≤ (L.footprint)ᶜ)
    (hc : ∀ {sig' : ProcedureSignature}, HoleIndex holes sig' → Countable sig'.ParamType)
    (O : T) (I : Ω → Prop)
    (horacle : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      hoareProc (fun _ g => I (L.get g)) ((ext O).lookup n) (fun _ g' => I (L.get g')))
    {P Q : ProgramState → Prop} {s₀ : Stmt} {x : Setter sig.ret ProgramState}
    {e : Getter sig.ParamType ProgramState}
    (hpre : hoareStmt P s₀ fun σ => I (L.get σ.globals) ∧
      ∀ r g, I (L.get g) → Q (x.set r (ProgramState.globalL.set g σ))) :
    hoareStmt P (.seq s₀ (Stmt.call x (acc (Module.app D O)).procedure e)) Q := by
  have h := hoareStmt_call_inv (L := L) (x := x) (e := e) (Module.comp U.accessorModule D) ext hD
    (FVP.fvP_comp_le_of_pure hacc hdisj) hc O I horacle hpre
  rwa [Module.app_comp, U.apply_simp] at h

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
  -- the callee: `A(O)` itself (`A` a functor into a procedure), or a named procedure `A(O).f`
  -- (`A` a functor into a module type with procedures, `f` its accessor)
  let (app, acc?) ← g.withContext do
    if callee.isAppOfArity ``GaudisCrypt.Module.app 6 then pure (callee, none)
    else if callee.isApp && callee.appArg!.isAppOfArity ``GaudisCrypt.Module.app 6 then
      let some a ← accessorOfCall? (← mkAppM ``Module.Proc.procedure #[callee]) callee.appArg!
        | throwError "hoare_call (: inv): the callee is not a procedure of a module type \
            declared by `moduletype`:{indentExpr callee}"
      pure (callee.appArg!, some a)
    else
      throwError "hoare_call (: inv): the callee is not an abstract module applied to its \
        oracles (`A(O)`, `A(O).f`):{indentExpr callee}"
  let O := app.getArg! 5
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
    let LS ← Term.exprToSyntax L
    let IS ← Term.exprToSyntax fs[0]!
    let rule ← match acc? with
      | none => `(tactic| refine hoareStmt_call_inv (L := $LS) _
          $ext (hoare_oracle_repr _ $ext) ?hdisj ?hc _ $IS ?oracle ?pre)
      | some (U, u) => `(tactic| refine hoareStmt_call_inv_accessor (L := $LS)
          $(← Term.exprToSyntax U) _ $ext (Module.representable_comp_firstOrder _ _ $ext)
          (by unfold $(mkIdent u):ident; dsimp only; fp_module) ?hdisj ?hc _ $IS ?oracle ?pre)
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
