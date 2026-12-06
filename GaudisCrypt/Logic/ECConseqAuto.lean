import GaudisCrypt.Logic.ECConseq

/-!
# EasyCrypt's `conseq` without a specification

    equiv_conseq />               -- EC's `conseq=> />` (`conseq />`) on a relational judgment
    hoare_conseq />               -- … on a Hoare triple

EC's `/>` on a program judgment (`t_conseqauto`): the postcondition is simplified with what the
precondition says about the variables the code does not modify, and what is left of it is the new
postcondition.  From `c₁ ~ c₂ : ={x, y} /\ p z{1} ==> ={x} /\ f x{1} y{1} = f x{2} y{2} /\ p z{1}`
where the code writes `y` only, EC goes to the postcondition `f x{2} y{1} = f x{2} y{2}`: `={x}`
and `p z{1}` hold from the start, and `x{1}` is replaced by `x{2}`.

Here: the frames of the two sides (`Logic/ECConseqFrame.lean`) take the precondition's facts to the
final states (those about modified variables are dropped); the postcondition is simplified with
them (an equation with a variable on one side replaces the variable, as EC's substitution does;
the premises of the postcondition's implications are used in their conclusions), and the result
is the new postcondition.  The simplification's own proof is the side condition of
`prhlStmt_conseq_frame`: no goal is left but the judgment.
-/

namespace GaudisCrypt.ECConseqAuto

open Lean Meta Elab Tactic

/-- The conjuncts of the fact `pf : ty`, each with its proof. -/
partial def conjuncts (pf ty : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let ty := (← instantiateMVars ty).cleanupAnnotations.headBeta
  match_expr ty with
  | And a b =>
    return (← conjuncts (mkApp3 (mkConst ``And.left) a b pf) a) ++
      (← conjuncts (mkApp3 (mkConst ``And.right) a b pf) b)
  | True => return #[]
  | _ => return #[(pf, ty)]

/-- `k` on the conjuncts of the fact `pf : ty`, an existential among them opened (what `sp`
leaves: EC's `/>` takes its witness): the conjuncts that do not mention a witness.  The proof
`k` builds is closed over the witnesses, which its type may not mention. -/
partial def withFacts (pf ty : Lean.Expr)
    (k : Array (Lean.Expr × Lean.Expr) → MetaM Lean.Expr) (ws : Array Lean.Expr := #[]) :
    MetaM Lean.Expr := do
  let ty := (← instantiateMVars ty).cleanupAnnotations.headBeta
  match_expr ty with
  | And a b =>
    withFacts (mkApp3 (mkConst ``And.left) a b pf) a (ws := ws) fun fa =>
      withFacts (mkApp3 (mkConst ``And.right) a b pf) b (ws := ws) fun fb => k (fa ++ fb)
  | True => k #[]
  | Exists α p =>
    withLocalDeclD `v α fun v => do
      let pv := (p.beta #[v]).headBeta
      withLocalDeclD `hv pv fun hv => do
        let body ← withFacts hv pv k (ws := ws.push v)
        let bty ← instantiateMVars (← inferType body)
        if (bty.find? fun e => e == v || e == hv).isSome then
          throwError "conseq />: the simplified postcondition mentions a witness of the \
            precondition{indentExpr bty}"
        mkAppOptM ``Exists.elim #[α, p, bty, pf, ← mkLambdaFVars #[v, hv] body]
  | _ =>
    if (ty.find? fun e => ws.contains e).isSome then k #[] else k #[(pf, ty)]

/-- A read of one of the states `τs` (a variable, a `glob` region). -/
def isRead (τs : Array Lean.Expr) (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``Getter.get 4 &&
    (τs.contains e.appArg! ||
      (e.appArg!.isAppOfArity ``ProgramState.globals 1 && τs.contains e.appArg!.appArg!))

/-- The fact `pf : ty` as a rewrite rule: an equation with a read on one side replaces the read
(the left one when both are, as EC's substitution); any other equation is known to hold. -/
def ruleOf (τs : Array Lean.Expr) (pf ty : Lean.Expr) : MetaM Lean.Expr := do
  let some (_, l, r) := ty.eq? | return pf
  if isRead τs l && (r.find? (· == l)).isNone then return pf
  if isRead τs r && (l.find? (· == r)).isNone then return ← mkEqSymm pf
  mkEqTrue pf

/-- The logic the simplification knows (EC's `/=` in `/>`). -/
def logicDecls : List Name :=
  [``true_and, ``and_true, ``false_and, ``and_false, ``true_implies, ``implies_true,
    ``forall_const, ``forall_eq, ``forall_eq', ``imp_self, ``and_self, ``eq_self_iff_true,
    ``not_true_eq_false, ``not_false_eq_true, ``if_true, ``if_false, ``ne_eq]

/-- `simp only` of `e` with the proofs `rules` and the declarations `decls`. -/
def simpRules (e : Lean.Expr) (rules : Array Lean.Expr) (decls : List Name)
    (contextual : Bool := false) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for n in decls do
    if (← getConstInfo n) matches .thmInfo _ then thms ← thms.addConst n
    else thms ← thms.addDeclToUnfold n
  for h in rules, i in [0:rules.size] do
    thms ← thms.add (.other ((`conseq_fact).appendIndexAfter i)) #[] h
  let ctx ← Simp.mkContext (config := { contextual }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx #[← Simp.getSimprocs]).1

/-- **EC's `/>` on a program judgment**: for the conditions `A`, `B` (over one state per
statement of `cs`), the new postcondition `B'`, each statement's frame with its proof, and the
proof of `∀ σs, A σs → ∀ τs, (frames) → B' τs → B τs`. -/
def autoPost (A B : Lean.Expr) (cs : Array Lean.Expr) :
    MetaM (Lean.Expr × Array (Lean.Expr × Lean.Expr) × Lean.Expr) := do
  let (ls, gls) ← ECSim.varsOf #[A, B]
  let xs := ls ++ (← gls.mapM fun x => mkAppM ``Lens.intoGlobal #[x])
  let rs ← ECConseqFrame.regionsOf #[A, B]
  let frames ← cs.mapM fun c => ECConseqFrame.frameOf c xs rs
  let ps := mkConst ``ProgramState
  let name (b : String) (i : Nat) : Name :=
    .mkSimple (b ++ if cs.size == 1 then "" else if i == 0 then "₁" else "₂")
  let states (b : String) : Array (Name × (Array Lean.Expr → MetaM Lean.Expr)) :=
    (Array.range cs.size).map fun i => (name b i, fun _ => pure ps)
  -- (the final states under the names the conditions' states have)
  withLocalDeclsD (states "ρ") fun σs =>
  withLocalDeclD `hA (A.beta σs) fun hA =>
  withLocalDeclsD (states "σ") fun τs =>
  withLocalDeclsD ((Array.range cs.size).map fun i =>
      (name "hF" i, fun _ => pure (frames[i]!.1.beta #[σs[i]!, τs[i]!]))) fun hFs => do
    -- what the code keeps, read from the final states
    let mut back : Array Lean.Expr := #[]
    for hF in hFs do
      for (pf, _) in ← conjuncts hF (← inferType hF) do
        back := back.push (← mkEqSymm pf)
    -- the precondition's facts at the final states (the conditions' reads in normal form first,
    -- as the judgment tactics leave them)
    let mp (r : Simp.Result) (pf : Lean.Expr) : MetaM Lean.Expr :=
      match r.proof? with
      | some h => mkEqMP h pf
      | none => pure pf
    let rA ← Judgment.simpWithNames PRHLWp.relSimpDecls [] (A.beta σs)
    let post ← IO.mkRef (mkConst ``True)
    let start := σs ++ #[hA] ++ hFs
    let pf ← withFacts (← mp rA hA) rA.expr fun facts => do
      let mut rules : Array Lean.Expr := #[]
      for (pf, ty) in facts do
        let r ← simpRules ty back []
        trace[ec.frame] "fact: {ty}\nat the end: {r.expr}"
        if (r.expr.find? fun e => σs.contains e).isSome then continue
        rules := rules.push (← ruleOf τs (← mp r pf) r.expr)
      let rB ← Judgment.simpWithNames PRHLWp.relSimpDecls [] (B.beta τs)
      let r ← rB.mkEqTrans (← simpRules rB.expr rules logicDecls (contextual := true))
      if (r.expr.find? fun e => start.contains e).isSome then
        throwError "conseq />: the simplified postcondition is not about the final states \
          alone{indentExpr r.expr}"
      post.set r.expr
      withLocalDeclD `hB r.expr fun hB => do
        let pf ← match r.proof? with
          | some h => mkEqMPR h hB
          | none => pure hB
        mkLambdaFVars #[hB] pf
    let B' ← mkLambdaFVars τs (← post.get)
    return (B', frames, ← mkLambdaFVars (σs ++ #[hA] ++ τs ++ hFs) pf)

end GaudisCrypt.ECConseqAuto

open Lean Meta Elab Tactic GaudisCrypt GaudisCrypt.ECConseq PRHLWp in
/-- **EC's `conseq=> />`** (`conseq />`) on a relational judgment about statements: the
postcondition simplified with what the precondition says about the variables the code does not
modify (`ECConseqAuto.autoPost`); the judgment with that postcondition is the goal. -/
elab "equiv_conseq" " />" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← prhlGoal g "equiv_conseq />"
  let #[A, c₁, c₂, B] := ty.getAppArgs | unreachable!
  let (B', frames, hB) ← ECConseqAuto.autoPost A B #[c₁, c₂]
  let j ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``prhlStmt #[A, c₁, c₂, B']) (← g.getTag)
  let hA ← withLocalDeclD `σ₁ (mkConst ``ProgramState) fun σ₁ =>
    withLocalDeclD `σ₂ (mkConst ``ProgramState) fun σ₂ =>
    withLocalDeclD `h (A.beta #[σ₁, σ₂]) fun h => mkLambdaFVars #[σ₁, σ₂, h] h
  g.assign (← mkAppOptM ``prhlStmt_conseq_frame #[A, A, B, B', c₁, c₂, frames[0]!.1,
    frames[1]!.1, frames[0]!.2, frames[1]!.2, j, hA, hB])
  replaceMainGoal [j.mvarId!]

open Lean Meta Elab Tactic GaudisCrypt GaudisCrypt.ECConseq in
/-- **EC's `conseq=> />`** (`conseq />`) on a Hoare triple: as `equiv_conseq />`. -/
elab "hoare_conseq" " />" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``hoareStmt 3 do throwError "hoare_conseq />: not a Hoare triple"
  let #[A, c, B] := ty.getAppArgs | unreachable!
  let (B', frames, hB) ← ECConseqAuto.autoPost A B #[c]
  let j ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``hoareStmt #[A, c, B']) (← g.getTag)
  let hA ← withLocalDeclD `σ (mkConst ``ProgramState) fun σ =>
    withLocalDeclD `h (A.beta #[σ]) fun h => mkLambdaFVars #[σ, h] h
  g.assign (← mkAppOptM ``hoareStmt_conseq_frame #[A, A, B, B', c, frames[0]!.1,
    frames[0]!.2, j, hA, hB])
  replaceMainGoal [j.mvarId!]
