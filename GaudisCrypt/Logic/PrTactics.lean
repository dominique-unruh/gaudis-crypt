import GaudisCrypt.Logic.PRHLWp
import GaudisCrypt.Logic.PHoare
import GaudisCrypt.Syntax.PRHLSyntax
import GaudisCrypt.Logic.ECTrivial

/-!
# EasyCrypt's `byequiv` and `byphoare`, on probabilities

A goal about probabilities, as `Pr[ M (a) @ &m : E ]` writes them (`Syntax/PrSyntax.lean`: the
real `(Procedure.Pr p a m E : ℝ)`), is turned into a judgment:

* `byequiv` — `Pr[ p₁ … ] = Pr[ p₂ … ]` (or `≤`, or EC's up to bad `Pr[ p₁ : E₁ ] ≤
  Pr[ p₂ : E₂ ] + Pr[ p₂ : F₂ ]`, `Q` giving `E₂ ∨ F₂`) from `equiv[ p₁ ~ p₂ : P ==> Q ]`, with the
  precondition holding of the two runs' arguments and memories and `Q` relating the events
  (`E₁ ↔ E₂`, for `≤` `E₁ → E₂`).  Without a term, the judgment is the new goal with EC's
  defaults: `P` is `={arg, glob}` (the arguments and the globals agree) when both sides run on the
  same arguments from the same memory, else `arg{i} = aᵢ ∧ glob{i} = mᵢ`; `Q` relates the events.
  With a term `h` (a judgment), the side conditions are the goals.
* Bare `byequiv` on `|Pr[ p : E ] - Pr[ q : F ]| ≤ Pr[ q : bad ]` uses a common signature,
  input and initial memory. The judgment requires agreement on `bad` and, outside `bad`,
  equivalence of the two events.
* `byphoare` — `Pr[ p … ] ≤ x` (or `=`, `≥`) from `phoare[ p : P ==> E ] ≤ r` (`=`, `≥`), the
  bound `r` read at the run's arguments and memory against `ENNReal.ofReal x` (EC's bounds are
  reals).  Without a term, the judgment is the new goal, with the precondition
  `arg = a ∧ glob = m` and the bound `ENNReal.ofReal x`.

The side conditions left are tried by `rfl`/`trivial`/`simp_all`; `0 ≤ x` (a bound below a
probability is non-negative) by `positivity`.
-/

namespace GaudisCrypt

section Rules

variable {sig : ProcedureSignature} {A : sig.ParamType → VariableAssignment → Prop}
  {p : Procedure sig} {E : sig.ret → VariableAssignment → Prop}
  {r : sig.ParamType → VariableAssignment → ENNReal} {a : sig.ParamType}
  {σ : VariableAssignment} {x : ℝ}

/-- `byphoare` for `≤`. -/
theorem Procedure.toReal_Pr_le_of_phoareProc
    (h : phoareProc A p (fun v g => indicatorE (E v g)) (· ≤ ·) r) (hA : A a σ)
    (hr : r a σ ≤ ENNReal.ofReal x) (hx : 0 ≤ x) : (p.Pr a σ E : ℝ) ≤ x := by
  have h1 : ((p.Pr a σ E : NNReal) : ENNReal) ≤ ENNReal.ofReal x :=
    (Procedure.Pr_of_phoareProc h hA).trans hr
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal hx] at this

/-- `byphoare` for `≥`. -/
theorem Procedure.le_toReal_Pr_of_phoareProc
    (h : phoareProc A p (fun v g => indicatorE (E v g)) (· ≥ ·) r) (hA : A a σ)
    (hr : ENNReal.ofReal x ≤ r a σ) : x ≤ (p.Pr a σ E : ℝ) := by
  have h1 : ENNReal.ofReal x ≤ ((p.Pr a σ E : NNReal) : ENNReal) :=
    hr.trans (Procedure.Pr_of_phoareProc h hA)
  have := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp h1
  rwa [ENNReal.coe_toReal] at this

/-- `byphoare` for `=`. -/
theorem Procedure.toReal_Pr_eq_of_phoareProc
    (h : phoareProc A p (fun v g => indicatorE (E v g)) Eq r) (hA : A a σ)
    (hr : r a σ = ENNReal.ofReal x) (hx : 0 ≤ x) : (p.Pr a σ E : ℝ) = x := by
  have h1 : ((p.Pr a σ E : NNReal) : ENNReal) = ENNReal.ofReal x :=
    (Procedure.Pr_of_phoareProc h hA).trans hr
  have := congrArg ENNReal.toReal h1
  rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal hx] at this

end Rules

section Rules2

variable {sig₁ sig₂ : ProcedureSignature}
  {A : sig₁.ParamType → VariableAssignment → sig₂.ParamType → VariableAssignment → Prop}
  {p₁ : Procedure sig₁} {p₂ : Procedure sig₂}
  {B : sig₁.ret → VariableAssignment → sig₂.ret → VariableAssignment → Prop}

/-- `byequiv` for `=`, on real probabilities. -/
theorem Procedure.toReal_Pr_eq_of_prhlProc (h : prhlProc A p₁ p₂ B)
    {E₁ : sig₁.ret → VariableAssignment → Prop} {E₂ : sig₂.ret → VariableAssignment → Prop}
    (hE : ∀ r₁ g₁ r₂ g₂, B r₁ g₁ r₂ g₂ → (E₁ r₁ g₁ ↔ E₂ r₂ g₂))
    {a₁ : sig₁.ParamType} {a₂ : sig₂.ParamType} {σ₁ σ₂ : VariableAssignment}
    (hA : A a₁ σ₁ a₂ σ₂) : (p₁.Pr a₁ σ₁ E₁ : ℝ) = p₂.Pr a₂ σ₂ E₂ :=
  congrArg NNReal.toReal (Procedure.Pr_eq_of_prhlProc h hE hA)

/-- `byequiv` for `≤`, on real probabilities. -/
theorem Procedure.toReal_Pr_le_of_prhlProc (h : prhlProc A p₁ p₂ B)
    {E₁ : sig₁.ret → VariableAssignment → Prop} {E₂ : sig₂.ret → VariableAssignment → Prop}
    (hE : ∀ r₁ g₁ r₂ g₂, B r₁ g₁ r₂ g₂ → E₁ r₁ g₁ → E₂ r₂ g₂)
    {a₁ : sig₁.ParamType} {a₂ : sig₂.ParamType} {σ₁ σ₂ : VariableAssignment}
    (hA : A a₁ σ₁ a₂ σ₂) : (p₁.Pr a₁ σ₁ E₁ : ℝ) ≤ p₂.Pr a₂ σ₂ E₂ :=
  NNReal.coe_le_coe.mpr (Procedure.Pr_le_of_prhlProc h hE hA)

/-- `byequiv` up to a bad event (EC's `byequiv … => //#` on `Pr[p₁ : E₁] <= Pr[p₂ : E₂] +
Pr[p₂ : F₂]`): the judgment gives `E₂ ∨ F₂` from `E₁`, then the union bound. -/
theorem Procedure.toReal_Pr_le_add_of_prhlProc (h : prhlProc A p₁ p₂ B)
    {E₁ : sig₁.ret → VariableAssignment → Prop} {E₂ F₂ : sig₂.ret → VariableAssignment → Prop}
    (hE : ∀ r₁ g₁ r₂ g₂, B r₁ g₁ r₂ g₂ → E₁ r₁ g₁ → E₂ r₂ g₂ ∨ F₂ r₂ g₂)
    {a₁ : sig₁.ParamType} {a₂ : sig₂.ParamType} {σ₁ σ₂ : VariableAssignment}
    (hA : A a₁ σ₁ a₂ σ₂) :
    (p₁.Pr a₁ σ₁ E₁ : ℝ) ≤ p₂.Pr a₂ σ₂ E₂ + p₂.Pr a₂ σ₂ F₂ := by
  have h1 := Procedure.Pr_le_of_prhlProc (E₂ := fun r g => E₂ r g ∨ F₂ r g) h hE hA
  have h2 := h1.trans (Procedure.Pr_or_le p₂ a₂ σ₂ E₂ F₂)
  exact_mod_cast h2

/-- Default judgment for EC's `byequiv : (bad)`, reading the common bad event from the bound. -/
theorem Procedure.toReal_Pr_abs_sub_le_bad {sig : ProcedureSignature} {p q : Procedure sig}
    {a : sig.ParamType} {m : VariableAssignment} {E F bad : sig.ret → VariableAssignment → Prop}
    (h : prhlProc (fun x g y g' => x = y ∧ g = g') p q
      (fun r g s g' => (bad r g ↔ bad s g') ∧ (¬ bad s g' → (E r g ↔ F s g')))) :
    |(p.Pr a m E : ℝ) - q.Pr a m F| ≤ q.Pr a m bad :=
  Procedure.Pr_abs_sub_le_of_prhlProc_upto h (bad₁ := bad)
    (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h.2) ⟨rfl, rfl⟩

end Rules2

namespace PrTactics

open Lean Meta Elab Tactic

/-- `NNReal.toReal (Procedure.Pr p a m E)`: `(sig, p, a, m, E)`. -/
def prParts? (e : Lean.Expr) : Option (Array Lean.Expr) := do
  guard (e.isAppOfArity ``NNReal.toReal 1)
  let pr := e.appArg!
  guard (pr.isAppOfArity ``Procedure.Pr 5)
  return pr.getAppArgs

/-- The goal's relation (`Eq`, `LE.le`, `GE.ge` at `ℝ`) and its two sides. -/
def goalRel : TacticM (Name × Lean.Expr × Lean.Expr) := do
  let ty ← instantiateMVars (← whnfR (← getMainTarget))
  match_expr ty with
  | Eq _ l r => return (``Eq, l, r)
  | LE.le _ _ l r => return (``LE.le, l, r)
  | GE.ge _ _ l r => return (``GE.ge, l, r)
  | _ => throwError "expected a (in)equation between probabilities, got{indentExpr ty}"

/-- Try to close the side goals a rule leaves (each left as it is on failure). -/
def closeSide (gs : List MVarId) : TacticM (List MVarId) := do
  let mut left := []
  for g in gs do
    if ← g.isAssigned then continue
    let s ← saveState
    let closed ← try
        let gs' ← evalTacticAt (← `(tactic| first
          | exact ⟨rfl, rfl⟩ | exact ⟨rfl, rfl, rfl, rfl⟩ | ec_trivial | rfl | exact le_rfl
          -- the events' condition when the postcondition is the events' implication itself
          -- (`byequiv` on `≤` without a judgment)
          | exact fun _ _ _ _ h => h
          | positivity
          | (intros; subst_vars; rfl) | (intros; simp_all))) g
        pure gs'.isEmpty
      catch _ => pure false
    -- a tactic that made progress without closing the goal: undo it
    unless closed do
      s.restore
      left := left ++ [g]
  return left

end PrTactics

open Lean Meta Elab Tactic PrTactics in
/-- **EC's `byequiv`**, see the module docstring. -/
elab "byequiv" h?:(ppSpace colGt term:max)? : tactic => withMainContext do
  let (rel, l, r) ← goalRel
  if rel == ``LE.le && l.isAppOf ``abs && h?.isNone then
    -- Avoid unfolding procedure bodies to unify a bound on a different run.
    try
      evalTactic (← `(tactic| with_reducible refine Procedure.toReal_Pr_abs_sub_le_bad ?judgment))
    catch _ =>
      throwError "byequiv: expected |Pr[p : E] - Pr[q : F]| ≤ Pr[q : bad] with a common \
        signature, argument and initial memory"
    let g ← getMainGoal
    g.setTag (← g.getTag).eraseMacroScopes
    try evalTactic (← `(tactic| beta_reduce)) catch _ => pure ()
    return
  let some L := prParts? l | throwError "byequiv: the left side is not a probability{indentExpr l}"
  -- EC's up to bad: `Pr[ p₁ : E₁ ] ≤ Pr[ p₂ : E₂ ] + Pr[ p₂ : F₂ ]` (the same run on the right)
  let upto? : Option (Array Lean.Expr × Array Lean.Expr) := do
    guard (rel == ``LE.le && r.isAppOfArity ``HAdd.hAdd 6)
    let R₁ ← prParts? (r.getArg! 4)
    let R₂ ← prParts? (r.getArg! 5)
    return (R₁, R₂)
  let some R := (upto?.map (·.1)) <|> prParts? r
    | throwError "byequiv: the right side is not a probability{indentExpr r}"
  let rule ← match rel, upto? with
    | ``Eq, _ => pure ``Procedure.toReal_Pr_eq_of_prhlProc
    | ``LE.le, some _ => pure ``Procedure.toReal_Pr_le_add_of_prhlProc
    | ``LE.le, none => pure ``Procedure.toReal_Pr_le_of_prhlProc
    | _, _ => throwError "byequiv: `=` or `≤` between two probabilities"
  let (hT, preT?, postT?) ← match h? with
    | some h => pure (h, none, none)
    | none => do
      let E₁ ← Term.exprToSyntax L[4]!
      let E₂ ← Term.exprToSyntax R[4]!
      let sameRun ← withReducible (isDefEq L[2]! R[2]!) <&&> withReducible (isDefEq L[3]! R[3]!)
      let pre ← if sameRun then
          `(fun x₁ g₁ x₂ g₂ => x₁ = x₂ ∧ g₁ = g₂)
        else
          let a₁ ← Term.exprToSyntax L[2]!
          let m₁ ← Term.exprToSyntax L[3]!
          let a₂ ← Term.exprToSyntax R[2]!
          let m₂ ← Term.exprToSyntax R[3]!
          -- the arguments' types (different signatures: they are not known before the rule's)
          let T₁ ← Term.exprToSyntax (← inferType L[2]!)
          let T₂ ← Term.exprToSyntax (← inferType R[2]!)
          `(fun (x₁ : $T₁) g₁ (x₂ : $T₂) g₂ => x₁ = $a₁ ∧ g₁ = $m₁ ∧ x₂ = $a₂ ∧ g₂ = $m₂)
      let post ← match rel, upto? with
        | ``Eq, _ => `(fun r₁ g₁ r₂ g₂ => ($E₁ r₁ g₁ ↔ $E₂ r₂ g₂))
        | _, some (_, R₂) => do
          let F₂ ← Term.exprToSyntax R₂[4]!
          `(fun r₁ g₁ r₂ g₂ => ($E₁ r₁ g₁ → $E₂ r₂ g₂ ∨ $F₂ r₂ g₂))
        | _, none => `(fun r₁ g₁ r₂ g₂ => ($E₁ r₁ g₁ → $E₂ r₂ g₂))
      pure (← `(?judgment), some pre, some post)
  -- Unifying a projected procedure with a callback can unfold the entire game.
  -- Align concrete projections first. Keep expected-type elaboration for holes.
  let align (hT : Term) : TacticM Term := do
    unless h?.isSome && L[1]!.isAppOfArity ``Module.Proc.procedure 2 &&
        R[1]!.isAppOfArity ``Module.Proc.procedure 2 do return hT
    let M₁ := L[1]!.appArg!
    let M₂ := R[1]!.appArg!
    unless (← PRHLWp.projectedCallee M₁) || (← PRHLWp.projectedCallee M₂) do return hT
    let aligned ← observing? (withoutRecover do
      let h ← Term.elabTerm hT none
      Term.synthesizeSyntheticMVarsNoPostponing
      let h ← instantiateMVars h
      if h.hasExprMVar then throwError "expected type needed"
      Term.exprToSyntax (← PRHLWp.alignProjections h M₁ M₂))
    pure (aligned.getD hT)
  let hT ← align hT
  let ruleId := mkIdent rule
  let sig₁ ← Term.exprToSyntax L[0]!
  let sig₂ ← Term.exprToSyntax R[0]!
  let stx ← match preT?, postT? with
    | some pre, some post =>
      `(tactic| refine $ruleId (sig₁ := $sig₁) (sig₂ := $sig₂) (A := $pre) (B := $post) $hT ?hE ?hA)
    | _, _ => `(tactic| refine $ruleId $hT ?hE ?hA)
  evalTactic stx
  let gs ← getGoals
  -- the quotation's tags are hygienic: compared, and left, without their macro scopes
  for g in gs do g.setTag (← g.getTag).eraseMacroScopes
  let judgment ← gs.filterM fun g => return (← g.getTag) == `judgment
  let side := gs.filter (!judgment.contains ·)
  let left ← closeSide side
  setGoals (judgment ++ left)
  if !judgment.isEmpty then
    try evalTactic (← `(tactic| beta_reduce)) catch _ => pure ()

/-- A lossless procedure's probability of an event that always holds is `1` (EC's
`byphoare Hl` with `Hl : islossless p` on `Pr[ p @ &m : true ] = 1%r`). -/
theorem Procedure.toReal_Pr_eq_one_of_isLossless {sig : ProcedureSignature} {p : Procedure sig}
    (h : p.IsLossless) {a : sig.ParamType} {σ : VariableAssignment}
    {E : sig.ret → VariableAssignment → Prop} (hE : ∀ v g, E v g) :
    ((p.Pr a σ E : NNReal) : ℝ) = 1 := by
  have : (p.Pr a σ E : ENNReal) = 1 := by
    rw [Procedure.Pr_eq_ewp, ← h a σ]
    congr 1; funext v g; simp [indicatorE, hE v g]
  have h2 := congrArg ENNReal.toReal this
  simpa using h2

open Lean Meta Elab Tactic PrTactics in
/-- **EC's `byphoare`**, see the module docstring. -/
elab "byphoare" h?:(ppSpace colGt term:max)? : tactic => withMainContext do
  let (rel, l, r) ← goalRel
  -- the probability on the left for `≤`/`=`, on the right for `≥` (`x ≤ Pr` is `Pr ≥ x`)
  let (rule, P, x) ← match rel, prParts? l, prParts? r with
    | ``Eq, some P, _ => pure (``Procedure.toReal_Pr_eq_of_phoareProc, P, r)
    | ``LE.le, some P, _ => pure (``Procedure.toReal_Pr_le_of_phoareProc, P, r)
    | ``LE.le, none, some P => pure (``Procedure.le_toReal_Pr_of_phoareProc, P, l)
    | ``GE.ge, some P, _ => pure (``Procedure.le_toReal_Pr_of_phoareProc, P, r)
    | _, _, _ => throwError "byphoare: expected `Pr[ … ] ≤ x`, `= x` or `≥ x`"
  if rel == ``GE.ge then evalTactic (← `(tactic| show _ ≤ _))
  let ruleId := mkIdent rule
  let xT ← Term.exprToSyntax x
  -- `0 ≤ x` is a premise of the `≤` and `=` rules only
  let hasHx := rule != ``Procedure.le_toReal_Pr_of_phoareProc
  match h? with
  | some h =>
    -- EC's `islossless p` is the judgment `phoare[ p : true ==> true ] = 1%r`: on
    -- `Pr[ p (a) @ &m : E ] = 1` with `E` true (its `let`s unfolded), ours is
    -- `Procedure.IsLossless p`, through `toReal_Pr_eq_one_of_isLossless`
    -- (a hypothesis's name only, its type read without side effects: a term with named holes,
    -- `(?j : phoare[ … ])`, must be elaborated once, by the rule)
    let name := if h.raw.isOfKind ``Lean.Parser.Term.paren then h.raw[1] else h.raw
    let isLossless ← if name.isIdent then withoutModifyingState do
        let hTy ← whnfR (← instantiateMVars (← inferType (← Term.elabTerm h none)))
        pure (hTy.isAppOf ``Procedure.IsLossless)
      else pure false
    if isLossless then
      unless rel == ``Eq do
        throwError "byphoare: with `islossless p`, the goal is `Pr[ p (a) @ &m : true ] = 1`"
      let pT ← Term.exprToSyntax P[1]!
      let aT ← Term.exprToSyntax P[2]!
      let mT ← Term.exprToSyntax P[3]!
      let eT ← Term.exprToSyntax P[4]!
      evalTactic (← `(tactic|
        refine Eq.trans (Procedure.toReal_Pr_eq_one_of_isLossless (p := $pT) (a := $aT)
          (σ := $mT) (E := $eT) (show Procedure.IsLossless $pT from $h) ?hE) ?hx))
      evalTactic (← `(tactic| case hE => intro _ _; simp))
      evalTactic (← `(tactic| case hx => norm_num))
      return
    if hasHx then evalTactic (← `(tactic| refine $ruleId $h ?hA ?hr ?hx))
    else evalTactic (← `(tactic| refine $ruleId $h ?hA ?hr))
  | none =>
    let aT ← Term.exprToSyntax P[2]!
    let mT ← Term.exprToSyntax P[3]!
    -- the signature first: the precondition's `x = a` is elaborated before unification
    let sigT ← Term.exprToSyntax P[0]!
    if hasHx then evalTactic (← `(tactic|
      refine $ruleId (sig := $sigT) (A := fun x g => x = $aT ∧ g = $mT)
        (r := fun _ _ => ENNReal.ofReal $xT) ?judgment ?hA ?hr ?hx))
    else evalTactic (← `(tactic|
      refine $ruleId (sig := $sigT) (A := fun x g => x = $aT ∧ g = $mT)
        (r := fun _ _ => ENNReal.ofReal $xT) ?judgment ?hA ?hr))
  let gs ← getGoals
  -- the quotation's tags are hygienic: compared, and left, without their macro scopes
  for g in gs do g.setTag (← g.getTag).eraseMacroScopes
  let judgment ← gs.filterM fun g => return (← g.getTag) == `judgment
  let side := gs.filter (!judgment.contains ·)
  let left ← closeSide side
  setGoals (judgment ++ left)
  if !judgment.isEmpty then
    try evalTactic (← `(tactic| beta_reduce)) catch _ => pure ()

end GaudisCrypt

open Lean Meta Elab Tactic GaudisCrypt GaudisCrypt.PrTactics in
/-- **EC's `byequiv (_ : P ==> Q)`**: `byequiv` with the judgment `equiv[ p₁ ~ p₂ : P ==> Q ]`
(`P`, `Q` relational conditions on the two procedures, `res` their results) as the new goal; the
side conditions (`P` of the two runs, `Q` implying the events) as goals when not closed. -/
elab "byequiv" " (" "_" " : " P:term " ==> " Q:term ")" : tactic => withMainContext do
  let (_, l, r) ← goalRel
  let some L := prParts? l | throwError "byequiv: the left side is not a probability{indentExpr l}"
  let some R := prParts? r | throwError "byequiv: the right side is not a probability{indentExpr r}"
  let p₁ ← Term.exprToSyntax L[1]!
  let p₂ ← Term.exprToSyntax R[1]!
  evalTactic (← `(tactic| byequiv (?judgment : equiv[ $p₁ ~ $p₂ : $P ==> $Q ])))
