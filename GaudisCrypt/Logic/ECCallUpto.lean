import GaudisCrypt.Logic.CallsNoOracle
import GaudisCrypt.Logic.SyntacticFrame
import GaudisCrypt.Logic.PRHLStmt
import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.FrameTactics
import GaudisCrypt.Logic.ModuleFootprint
import GaudisCrypt.Logic.ECCallEquiv

/-!
# EasyCrypt's up-to-bad abstract call `call (_: bad, I, J)` — the rule

    equiv_call (_ : §G1.bcol ∨ §G1.bext, ={C.c, C.queries} ∧ INV …, FMap.dom §C.queries{2} [])

EC's `call (_: bad, I, J)` on `D(O₁).f ~ D(O₂).f` (`D` declared, `O₁`, `O₂` concrete): before
the bad event (on the right) the two runs agree on `glob D`, the results and `I`; after it, only
`J` is kept.  `prhlProc_abstract_call_upto_ec` is `prhlProc_abstract_call_upto_module`
(`Logic/AbstractCallUpto.lean`) with EC's premises:

* per oracle procedure `o`, EC's `equiv[ O₁.o ~ O₂.o : !bad{2} /\ ={arg} /\ I ==>
  if bad{2} then J else ={res} /\ I ]`, `={glob D}` framed syntactically (the oracles' writes keep
  `glob D`, `StmtWithHoles.WritesKeep`);
* EC's right premise `forall &1, phoare[ O₂.o : bad /\ J ==> bad /\ J ] = 1`;
* the left premise as a Hoare triple `J` is kept by `O₁.o` after `bad`;
* `D(O₁)` and `D(O₂)` lossless.

**Deviation** (exception E11 of the SHA-3 port, `notes/SHA3/Exceptions.md`): EC asks the left
oracles lossless only after the bad event (`forall &2, bad{2} => phoare[ O₁.o : J ==> J ] = 1`),
and `D_ll` with them; the rule here asks `D(O₁)`, `D(O₂)` lossless outright (the tactic derives
that from `D_ll` and each oracle's `islossless`), since its coupling after the bad event needs the
adversary's remaining runs lossless.  Every use in the SHA-3 proofs proves the oracles lossless
outright.

**The tactic** `equiv_call (_ : bad, I[, J])` (`bad` unsided, about the right state; `I`, `J`
relational): the global variables the three read become the view `L` (EC's invariants on memories,
here on `L`'s contents), and the goals come in EC's order —
1. `D_ll`'s statement (`∀ (F <: … {-D}) (P <: … {-D}), islossless P.f → … → islossless D(F, P)`,
   the oracles' procedures in EC's order: the last component's first). By default, close
   it with `exact D_ll`. Write `equiv_call (_ : bad, I) (lossless := D_ll)` to use the supplied
   proof directly. Its binders specify the exclusions checked for each concrete
   oracle on each side. The invariant still determines which globals stay equal.
2. per oracle procedure, the equivalence, preservation of a two-sided `J` on the left
   (`left_keep`), the left oracle's `islossless`, the right
   one's `phoare[ … : bad ∧ J ==> bad ∧ J ] = 1`, and (the deviation) the right one's
   `islossless`;
3. the code before the calls.
The frame (`={glob D}` kept by the oracles), `L`'s disjointness from `D`, the oracles' countable
arguments and, when `J` does not read the left side, `J`'s preservation on the left are closed.
-/

namespace GaudisCrypt

/-- `phoare[ p : A ==> B ] = 1`: `B` holds after every run from `A` (a Hoare triple). -/
theorem hoareProc_of_phoareProc_eq_one {sig : ProcedureSignature}
    {A : sig.ParamType → VariableAssignment → Prop} {p : Procedure sig}
    {B : sig.ret → VariableAssignment → Prop}
    (h : phoareProc A p (fun v g => indicatorE (B v g)) Eq (fun _ _ => 1)) : hoareProc A p B := by
  rw [hoareProc_iff_phoareProc]
  intro a σ hA
  have hle : p.ewp a (fun v g => indicatorE (B v g) + indicatorE (¬ B v g)) σ ≤ 1 := by
    refine (Procedure.ewp_mono _ _ (G := fun _ _ => 1) (fun v g => ?_) _).trans
      (Procedure.ewp_const_le _ _ _ _)
    by_cases hb : B v g <;> simp [indicatorE, hb]
  have h1 : p.ewp a (fun v g => indicatorE (B v g)) σ = 1 := h a σ hA
  rw [Procedure.ewp_add, h1] at hle
  change _ = 0
  exact nonpos_iff_eq_zero.mp
    ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hle))

open GaudisCrypt.Instantiate

variable {Ω : Type} (L : Lens Ω VariableAssignment)

open Classical in
/-- **EC's `call (_: bad, I, J)` on an abstract procedure**: see the module docstring. -/
theorem prhlProc_abstract_call_upto_ec {T : Type 1} [IsModule T] {sig : ProcedureSignature}
    {holes : HoleSigs} (D : Module.Arr T (Module.Proc sig)) (ext : T → holes.Instantiation)
    (hD : Module.Representable D ext) (F : Footprint VariableAssignment) (hDF : FVP.fvP D ≤ F)
    (hDL : F ≤ (L.footprint)ᶜ)
    (hc : ∀ {sig' : ProcedureSignature}, HoleIndex holes sig' → Countable sig'.ParamType)
    (bad : Ω → Prop) (I Q : Ω → Ω → Prop) (O₁ O₂ : T)
    (hll₁ : (Module.app D O₁).procedure.IsLossless)
    (hll₂ : (Module.app D O₂).procedure.IsLossless)
    (hwk₁ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      StmtWithHoles.WritesKeep F.touched_getter.get ((ext O₁).lookup n).body)
    (hwk₂ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      StmtWithHoles.WritesKeep F.touched_getter.get ((ext O₂).lookup n).body)
    (horacle : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      prhlProc (fun a₁ g₁ a₂ g₂ => ¬ bad (L.get g₂) ∧ a₁ = a₂ ∧ I (L.get g₁) (L.get g₂))
        ((ext O₁).lookup n) ((ext O₂).lookup n)
        (fun r₁ g₁ r₂ g₂ => if bad (L.get g₂) then Q (L.get g₁) (L.get g₂)
          else r₁ = r₂ ∧ I (L.get g₁) (L.get g₂)))
    (hQ₁ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig') (ω₂ : Ω), bad ω₂ →
      hoareProc (fun _ g => Q (L.get g) ω₂) ((ext O₁).lookup n) (fun _ g => Q (L.get g) ω₂))
    (hQ₂ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig') (ω₁ : Ω),
      phoareProc (fun _ g => bad (L.get g) ∧ Q ω₁ (L.get g)) ((ext O₂).lookup n)
        (fun _ g => indicatorE (bad (L.get g) ∧ Q ω₁ (L.get g))) Eq (fun _ _ => 1)) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ syncInv L F I bad g₁ g₂)
      (Module.app D O₁).procedure (Module.app D O₂).procedure
      (fun r₁ g₁ r₂ g₂ => badInv L bad Q g₁ g₂ ∨
        (r₁ = r₂ ∧ syncInv L F I bad g₁ g₂)) := by
  refine prhlProc_conseq (prhlProc_abstract_call_upto_module L D ext hD F hDF hDL hc
    bad I Q O₁ O₂ hll₁ hll₂ (fun n => prhlProc_upto_of_writesKeep L (hwk₁ n) (hwk₂ n)
      (prhlProc_conseq (horacle n) (fun _ _ _ _ ⟨ha, hI, hb⟩ => ⟨hb, ha, hI⟩)
        (fun _ _ _ _ h => ?_))) hQ₁
    (fun n ω₁ => hoareProc_of_phoareProc_eq_one (hQ₂ n ω₁)))
    (fun _ _ _ _ h => Or.inr h) (fun _ _ _ _ h => h)
  split_ifs at h with hb
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨h.1, h.2, hb⟩

open Classical in
/-- **EC's `call (_: bad, I, J)` with `={glob P, …}` in `I`**: `prhlProc_abstract_call_upto_ec`
with the region `F` of those `glob`s (and `glob D`) kept equal, which the oracles' judgments
keep themselves (they may change it: `glob P` of an oracle's own module). -/
theorem prhlProc_abstract_call_upto_ecF {T : Type 1} [IsModule T] {sig : ProcedureSignature}
    {holes : HoleSigs} (D : Module.Arr T (Module.Proc sig)) (ext : T → holes.Instantiation)
    (hD : Module.Representable D ext) (F : Footprint VariableAssignment) (hDF : FVP.fvP D ≤ F)
    (hFL : F ≤ (L.footprint)ᶜ)
    (hc : ∀ {sig' : ProcedureSignature}, HoleIndex holes sig' → Countable sig'.ParamType)
    (bad : Ω → Prop) (I Q : Ω → Ω → Prop) (O₁ O₂ : T)
    (hll₁ : (Module.app D O₁).procedure.IsLossless)
    (hll₂ : (Module.app D O₂).procedure.IsLossless)
    (horacle : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      prhlProc (fun a₁ g₁ a₂ g₂ => ¬ bad (L.get g₂) ∧ a₁ = a₂ ∧
          F.touched_getter.get g₁ = F.touched_getter.get g₂ ∧ I (L.get g₁) (L.get g₂))
        ((ext O₁).lookup n) ((ext O₂).lookup n)
        (fun r₁ g₁ r₂ g₂ => if bad (L.get g₂) then Q (L.get g₁) (L.get g₂)
          else r₁ = r₂ ∧ F.touched_getter.get g₁ = F.touched_getter.get g₂ ∧
            I (L.get g₁) (L.get g₂)))
    (hQ₁ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig') (ω₂ : Ω), bad ω₂ →
      hoareProc (fun _ g => Q (L.get g) ω₂) ((ext O₁).lookup n) (fun _ g => Q (L.get g) ω₂))
    (hQ₂ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig') (ω₁ : Ω),
      phoareProc (fun _ g => bad (L.get g) ∧ Q ω₁ (L.get g)) ((ext O₂).lookup n)
        (fun _ g => indicatorE (bad (L.get g) ∧ Q ω₁ (L.get g))) Eq (fun _ _ => 1)) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ syncInv L F I bad g₁ g₂)
      (Module.app D O₁).procedure (Module.app D O₂).procedure
      (fun r₁ g₁ r₂ g₂ => badInv L bad Q g₁ g₂ ∨ (r₁ = r₂ ∧ syncInv L F I bad g₁ g₂)) := by
  refine prhlProc_conseq (prhlProc_abstract_call_upto_module L D ext hD F hDF hFL hc bad I Q O₁ O₂
    hll₁ hll₂ (fun n => prhlProc_conseq (horacle n)
      (fun _ _ _ _ ⟨ha, hF, hI, hb⟩ => ⟨hb, ha, hF, hI⟩) (fun _ _ _ _ h => ?_)) hQ₁
    (fun n ω₁ => hoareProc_of_phoareProc_eq_one (hQ₂ n ω₁)))
    (fun _ _ _ _ h => Or.inr h) (fun _ _ _ _ h => h)
  split_ifs at h with hb
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨h.1, h.2.1, h.2.2, hb⟩

open Classical in
/-- `prhlProc_abstract_call_upto_ecF` with EC's precondition in full: the bad event may have
happened before the call (then only `bad` and `J` are asked: EC's `if bad{2} then J else
={args, glob} /\ I`). -/
theorem prhlProc_abstract_call_upto_ecF_bad {T : Type 1} [IsModule T] {sig : ProcedureSignature}
    {holes : HoleSigs} (D : Module.Arr T (Module.Proc sig)) (ext : T → holes.Instantiation)
    (hD : Module.Representable D ext) (F : Footprint VariableAssignment) (hDF : FVP.fvP D ≤ F)
    (hFL : F ≤ (L.footprint)ᶜ)
    (hc : ∀ {sig' : ProcedureSignature}, HoleIndex holes sig' → Countable sig'.ParamType)
    (bad : Ω → Prop) (I Q : Ω → Ω → Prop) (O₁ O₂ : T)
    (hll₁ : (Module.app D O₁).procedure.IsLossless)
    (hll₂ : (Module.app D O₂).procedure.IsLossless)
    (horacle : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      prhlProc (fun a₁ g₁ a₂ g₂ => ¬ bad (L.get g₂) ∧ a₁ = a₂ ∧
          F.touched_getter.get g₁ = F.touched_getter.get g₂ ∧ I (L.get g₁) (L.get g₂))
        ((ext O₁).lookup n) ((ext O₂).lookup n)
        (fun r₁ g₁ r₂ g₂ => if bad (L.get g₂) then Q (L.get g₁) (L.get g₂)
          else r₁ = r₂ ∧ F.touched_getter.get g₁ = F.touched_getter.get g₂ ∧
            I (L.get g₁) (L.get g₂)))
    (hQ₁ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig') (ω₂ : Ω), bad ω₂ →
      hoareProc (fun _ g => Q (L.get g) ω₂) ((ext O₁).lookup n) (fun _ g => Q (L.get g) ω₂))
    (hQ₂ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig') (ω₁ : Ω),
      phoareProc (fun _ g => bad (L.get g) ∧ Q ω₁ (L.get g)) ((ext O₂).lookup n)
        (fun _ g => indicatorE (bad (L.get g) ∧ Q ω₁ (L.get g))) Eq (fun _ _ => 1)) :
    prhlProc (fun a₁ g₁ a₂ g₂ => badInv L bad Q g₁ g₂ ∨ (a₁ = a₂ ∧ syncInv L F I bad g₁ g₂))
      (Module.app D O₁).procedure (Module.app D O₂).procedure
      (fun r₁ g₁ r₂ g₂ => badInv L bad Q g₁ g₂ ∨ (r₁ = r₂ ∧ syncInv L F I bad g₁ g₂)) := by
  refine prhlProc_conseq (prhlProc_abstract_call_upto_module L D ext hD F hDF hFL hc bad I Q O₁ O₂
    hll₁ hll₂ (fun n => prhlProc_conseq (horacle n)
      (fun _ _ _ _ ⟨ha, hF, hI, hb⟩ => ⟨hb, ha, hF, hI⟩) (fun _ _ _ _ h => ?_)) hQ₁
    (fun n ω₁ => hoareProc_of_phoareProc_eq_one (hQ₂ n ω₁)))
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  split_ifs at h with hb
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨h.1, h.2.1, h.2.2, hb⟩

/-- **EC's abstract `call (_: ={…} /\ I)`** with the region `F` of `glob D` alone: the oracles'
judgments are EC's `={arg} /\ I ==> ={res} /\ I`, `={glob D}` framed syntactically (their writes
keep `glob D`, `StmtWithHoles.WritesKeep`). -/
theorem prhlProc_abstract_call_module_ec {T : Type 1} [IsModule T] {sig : ProcedureSignature}
    {holes : HoleSigs} (D : Module.Arr T (Module.Proc sig)) (ext : T → holes.Instantiation)
    (hD : Module.Representable D ext) (F : Footprint VariableAssignment) (hDF : FVP.fvP D ≤ F)
    (hFL : F ≤ (L.footprint)ᶜ) (I : Ω → Ω → Prop)
    (hc : ∀ {sig' : ProcedureSignature}, HoleIndex holes sig' → Countable sig'.ParamType)
    (O₁ O₂ : T)
    (hwk₁ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      StmtWithHoles.WritesKeep F.touched_getter.get ((ext O₁).lookup n).body)
    (hwk₂ : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      StmtWithHoles.WritesKeep F.touched_getter.get ((ext O₂).lookup n).body)
    (horacle : ∀ {sig' : ProcedureSignature} (n : HoleIndex holes sig'),
      prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ I (L.get g₁) (L.get g₂))
        ((ext O₁).lookup n) ((ext O₂).lookup n)
        (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ I (L.get g₁) (L.get g₂))) :
    prhlProc (fun a₁ g₁ a₂ g₂ => a₁ = a₂ ∧ globInvF L F I g₁ g₂)
      (Module.app D O₁).procedure (Module.app D O₂).procedure
      (fun r₁ g₁ r₂ g₂ => r₁ = r₂ ∧ globInvF L F I g₁ g₂) :=
  prhlProc_abstract_call_moduleF L D ext hD F hDF hFL I hc O₁ O₂ fun n =>
    prhlProc_globInvF_of_writesKeep L (hwk₁ n) (hwk₂ n) (horacle n)

end GaudisCrypt

namespace GaudisCrypt.ECCallUpto

open Lean Meta Elab Tactic PRHLWp FelTactic ECCall

/-- The region of `glob A₁, …` in the goal `g` stated as `glob A₁`, … again
(`ECGlob.globSimpDecls`); `g` itself if there is none. -/
def globSimpGoal (g : MVarId) : TacticM MVarId := do
  let ids : Array Ident := ECGlob.globSimpDecls.toArray.map mkCIdent
  let s ← saveState
  try
    let [g'] ← evalTacticAt (← `(tactic| simp only [$[$ids:ident],*])) g | s.restore; pure g
    pure g'
  catch _ => s.restore; pure g

/-- The frame goals `StmtWithHoles.WritesKeep F.touched_getter.get o.body` of the `k` oracle
procedures (one goal `gw` for all holes), `F` the region of `glob D`: each split down to its
writes, a write to a local or a global outside `F` (`D`'s restriction, `fp_disjoint`) closed. -/
def closeWritesKeep (gw : MVarId) (k : Nat) (F O₁ : Lean.Expr) (fs₁ fs₂ : Array Lean.Expr) :
    TacticM Unit := do
  let hs ← ECCall.splitHoles gw k
  for (h, i) in hs.zipIdx do
    let h ← ECCall.niceGoal h O₁ fs₁[i]! fs₂[i]!
    let saved ← getGoals
    let rest ← h.withContext do
      setGoals [h]
      liftMetaTactic (writesKeepSplit ·)
      evalTactic (← `(tactic| all_goals try exact fun _ _ => rfl))
      -- a write to a global `X`: `X` outside `glob D` (the declaration's restriction)
      let FS ← Term.exprToSyntax F
      for leaf in ← getGoals do
        let lty ← instantiateMVars (← leaf.getType)
        let some lift := lty.find? (·.isAppOfArity ``liftLens 4) | continue
        let XS ← Term.exprToSyntax lift.appArg!
        let [] ← leaf.withContext <| withoutRecover <| evalTacticAt (← `(tactic|
            exact fun v σ => touched_set_of_le_compl
              (show Lens.footprint $XS ≤ ($FS)ᶜ by fp_disjoint) v σ.globals))
            leaf
          | pure ()
      (← getGoals).filterM fun g => return !(← g.isAssigned)
    setGoals saved
    unless rest.isEmpty do
      throwError "equiv_call: an oracle writes `glob` of the abstract module"

/-- `§x` without a side ↦ `§x{2}`: EC's `bad` is about the right memory. -/
partial def onRight (stx : Syntax) : MacroM Syntax :=
  stx.replaceM fun s => do
    if s.getKind == ``relEval then return some s
    match s with
    | `(§$x:term) => return some (← `(§$x{2}))
    | _ => return none

/-- A read `eval` at `CurrentState.mk σ` of `x`: `(σ, x)`. -/
def readOf? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  if e.isAppOfArity ``eval 5 then
    let cs := e.getArg! 3
    if cs.isAppOfArity ``CurrentState.mk 1 then some (cs.appArg!, e.getArg! 4) else none
  else none

/-- The conditions `bad`, `I`, `J` (functions of the two states) on the contents of the global
variables they read: the lens `L` of those variables (in order of appearance), its content type
`Ω`, and `bad`, `I`, `J` as predicates on `Ω`. -/
def onGlobals (fs : Array Lean.Expr) :
    TacticM (Lean.Expr × Lean.Expr × Array Lean.Expr) := do
  let ps := mkConst ``ProgramState
  withLocalDeclD `σ₁ ps fun σ₁ => withLocalDeclD `σ₂ ps fun σ₂ => do
    let es ← fs.mapM fun f => do
      zetaReduce (← instantiateMVars (mkApp2 f σ₁ σ₂)).headBeta
    -- the global variables read
    let xsRef ← IO.mkRef (#[] : Array Lean.Expr)
    for e in es do
      Meta.forEachExpr e fun s => do
        if let some (σ, x) := readOf? s then
          if σ == σ₁ || σ == σ₂ then
            unless (← xsRef.get).contains x do xsRef.modify (·.push x)
    let xs ← xsRef.get
    if xs.isEmpty then
      -- A state-independent invariant such as EC's `call (_ : true)` has an empty view.
      for e in es do
        if e.containsFVar σ₁.fvarId! || e.containsFVar σ₂.fvarId! then
          throwError "equiv_call: a condition reads the states other than through global variables:{indentExpr e}"
      let Ω := mkConst ``Unit
      let L ← Term.elabTerm (← `((Lens.punit : Lens Unit VariableAssignment))) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let preds := es.map fun e => mkLambda `u .default Ω (mkLambda `v .default Ω e)
      return (← instantiateMVars L, Ω, preds)
    let tys ← xs.mapM fun x => do
      let t ← whnfR (← inferType x)
      unless t.isAppOfArity ``Lens 2 && (t.getArg! 1).isConstOf ``VariableAssignment do
        throwError "equiv_call: the conditions read{indentExpr x}\nwhich is not a global variable"
      return t.getArg! 0
    let Ω ← tys.pop.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) tys.back!
    let xsS ← xs.mapM fun x => (Term.exprToSyntax x : TermElabM Term)
    let LS ← xsS.pop.foldrM (fun x acc => `(Lens.pair $x $acc)) xsS.back!
    let L ← Term.elabTermEnsuringType LS (← mkAppM ``Lens #[Ω, mkConst ``VariableAssignment])
    Term.synthesizeSyntheticMVarsNoPostponing
    let L ← instantiateMVars L
    withLocalDeclD `ω₁ Ω fun ω₁ => withLocalDeclD `ω₂ Ω fun ω₂ => do
      let proj (k : Nat) (ω : Lean.Expr) : MetaM Lean.Expr := do
        let mut e := ω
        for _ in [0:k] do e ← mkAppM ``Prod.snd #[e]
        if k + 1 < xs.size then e ← mkAppM ``Prod.fst #[e]
        return e
      let subst (e : Lean.Expr) : MetaM Lean.Expr := do
        let e' ← Meta.transform e (pre := fun s => do
          if let some (σ, x) := readOf? s then
            if let some k := xs.idxOf? x then
              if σ == σ₁ then return .done (← proj k ω₁)
              if σ == σ₂ then return .done (← proj k ω₂)
          return .continue)
        if e'.containsFVar σ₁.fvarId! || e'.containsFVar σ₂.fvarId! then
          throwError "equiv_call: a condition reads the states other than through global \
            variables:{indentExpr e'}"
        return e'
      let preds ← es.mapM fun e => do mkLambdaFVars #[ω₁, ω₂] (← subst e)
      return (L, Ω, preds)


/-- EC's `={glob X, …}` in the invariant `I` of `call (_: bad, I, J)` (`I` that or `={…} ∧ rest`):
each `glob X` taken apart (`ECGlob.splitGlobItems`): its abstract modules leave `={…}`, their
`glob`s join the region kept equal (returned, the modules); its variables stay in `={…}`. -/
def splitGlobs (I : Term) : TacticM (Term × Array Lean.Expr) := do
  let (some eqs, rest?) ← (match I with
      | `(={ $xs,* } ∧ $r) => pure (some xs.getElems, some r)
      | `(={ $xs,* }) => pure (some xs.getElems, none)
      | _ => pure (none, none) : TacticM (Option (Array Term) × Option Term))
    | return (I, #[])
  let (globs, items) ← ECGlob.splitGlobItems eqs
  let sep : Syntax.TSepArray `term "," := .ofElems items
  let eqT ← `(={ $sep,* })
  let I' ← match rest? with
    | some r => if items.isEmpty then pure r else `($eqT ∧ $r)
    | none => pure eqT
  return (I', globs)

/-- Hole `i`'s component and its position in it, for components with `nprocs` procedures. -/
def holeComp (nprocs : Array Nat) (i : Nat) : Nat × Nat := Id.run do
  let mut c := 0
  let mut off := i
  while c < nprocs.size && off ≥ nprocs[c]! do
    off := off - nprocs[c]!
    c := c + 1
  return (c, off)

/-- EC's `D_ll`: `∀ (X₁ : C₁) [Module.Declared X₁ G] …, islossless (in `order`) → islossless
D(X₁, …)`, over the oracles' component module types `Cs`. -/
def llStatement (D : Lean.Expr) (regions : Array Lean.Expr) (Cs : Array Lean.Expr)
    (order : Array Nat) (accFn? : Option Lean.Expr := none) : MetaM Lean.Expr := do
  let rec go (j : Nat) (xs : Array Lean.Expr) : MetaM Lean.Expr := do
    if h : j < Cs.size then
      withLocalDecl (Name.mkSimple s!"O{j}") .default Cs[j] fun X => do
        let decl ← mkAppM ``Module.Declared #[X, regions[j]!]
        withLocalDecl `inst .instImplicit decl fun i => do
          mkForallFVars #[X, i] (← go (j + 1) (xs.push X))
    else
      let mut O := xs.back!
      for X in xs.pop.reverse do O ← mkAppM ``GaudisCrypt.Module.pair #[X, O]
      let ps ← (List.range xs.size).toArray.mapM fun c => procsOf Cs[c]! xs[c]!
      let nprocs := ps.map (·.size)
      let prems ← order.mapM fun i => do
        let (c, off) := holeComp nprocs i
        let pc := ps[c]!
        mkAppM ``Procedure.IsLossless #[pc[off]!]
      -- (a declared module with several procedures: the one called, `acc (D(…))`)
      let DO ← mkAppM ``GaudisCrypt.Module.app #[D, O]
      let M := match accFn? with
        | some acc => mkApp acc DO
        | none => DO
      let concl ← mkAppM ``Procedure.IsLossless #[← mkAppM ``GaudisCrypt.Module.Proc.procedure
        #[M]]
      prems.foldrM (fun p acc => mkArrow p acc) concl
  go 0 #[]

/-- The oracles can frame the caller's globals for a single entry point, whether
it is a procedure or the only procedure of a record. Keep the region rule for
multi-procedure callers, whose oracles can call back into the same module. -/
private def singleEntry (acc? : Option (Lean.Expr × Name)) : MetaM Bool := do
  let some (_, u) := acc? | return true
  let some fields := getStructureFields? (← getEnv) (u.getPrefix.getPrefix ++ `Structure)
    | return false
  return (fields.filter (· != `vars)).size == 1

end GaudisCrypt.ECCallUpto

namespace GaudisCrypt

open Lean Meta Elab Tactic PRHLWp FelTactic ECCallUpto ECCall

/-- **EC's `call (_: bad, I, J)`**: see the module docstring. -/
syntax (name := equivCallUpto) "equiv_call" " (" "_" " : " term ", " term (", " term)? ")"
  (" (" &"lossless" " := " term ")")? : tactic

elab_rules (kind := equivCallUpto) : tactic
  | `(tactic| equiv_call (_ : $bad, $I $[, $J]?) $[(lossless := $proof)]?) => withMainContext do
    let g ← getMainGoal
    let ty0 ← prhlGoal g "equiv_call"
    -- the conditions, as functions of the two states (`bad` on the right)
    let badStx : Term := ⟨← liftMacroM (onRight bad)⟩
    let badF ← elabRelCond ty0 badStx
    let (I, globs) ← splitGlobs I
    let IF ← elabRelCond ty0 I
    let JF ← elabRelCond ty0 (← match J with | some J => pure J | none => `(True))
    let (L, _Ω, preds) ← onGlobals #[badF, IF, JF]
    let badΩ ← withLocalDeclD `ω₁ _Ω fun ω₁ => do
      let b := (mkApp preds[0]! ω₁).headBeta
      if b.hasLooseBVars then throwError "equiv_call: `bad` reads the left state"
      return b
    let g ← HoareSplit.hoareSplit 1 g
    setGoals [g]
    let ty ← instantiateMVars (← g.getType)
    g.withContext do
      let st ← TacticMisc.openStmt (ty.getArg! 1)
      let last ← if st.isAppOfArity ``StmtWithHoles.seq 3 then TacticMisc.openStmt (st.getArg! 2)
        else pure st
      let some callee := last.find? (·.isAppOfArity ``GaudisCrypt.Module.app 6)
        | throwError "equiv_call: no call of an applied module last on the left"
      let T ← inferType (callee.getArg! 5)
      let TS ← Term.exprToSyntax T
      let extS ← `(fun O => (Module.moduleTypeRep $TS).extOf (Module.cast $TS O))
      let LS ← Term.exprToSyntax L
      let badS ← Term.exprToSyntax badΩ
      let IS ← Term.exprToSyntax preds[1]!
      let QS ← Term.exprToSyntax preds[2]!
      let D := callee.getArg! 4
      -- A record's procedure is the accessor composed with `D`.
      let acc? ← accessorOfCall? last callee
      -- the region kept equal: `glob D`, and the other `glob`s named
      let atoms := #[D] ++ (← globs.filterM fun a => return !(← isDefEq a D))
      let F ← ECGlob.globsRegion atoms
      let FS ← Term.exprToSyntax F
      let fple ← ECGlob.fvPLeGlobsRegion atoms
      let (wrap, repr, fple) ← accPieces acc? extS fple
      if globs.isEmpty && (← singleEntry acc?) then
        let inner ← wrap (← `(prhlProc_abstract_call_upto_ec (L := $LS) _ $extS
              $repr $FS $fple ?hdisj ?hc $badS $IS
              $QS _ _ ?ll₁ ?ll₂ ?wk₁ ?wk₂ ?oracle ?left ?right))
        evalTactic (← `(tactic| refine prhlStmt_seq_call $inner ?pre))
      else
        -- `={glob X, …}` in `I`: the region `glob D, glob X, …` kept equal, by the oracles
        -- (for a procedure of a module with several: EC's precondition in full, the bad event
        -- before the call included)
        let rule := mkIdent (if acc?.isSome then ``prhlProc_abstract_call_upto_ecF_bad
          else ``prhlProc_abstract_call_upto_ecF)
        let inner ← wrap (← `($rule (L := $LS) _ $extS
              $repr $FS $fple ?hdisj ?hc $badS
              $IS $QS _ _ ?ll₁ ?ll₂ ?oracle ?left ?right))
        try evalTactic (← seqCallTactic acc? inner ty)
        catch e => throwError "equiv_call: the up-to-bad rule does not apply to this \
          call{indentD e.toMessageData}"
      accGoalsBack acc?
      untagGoals
      -- the oracles' procedures, hole by hole, and EC's order of them (the last component first)
      let O₁ := callee.getArg! 5
      let comps₁ ← components T O₁
      -- the right oracles, out of the goal about `D(O₂)`'s losslessness
      let some gll₂ ← (← getGoals).findM? (fun g => return (← g.getTag) == `ll₂)
        | throwError "equiv_call: the right oracles not found"
      let some O₂ := ((← instantiateMVars (← gll₂.getType)).find?
          (·.isAppOfArity ``GaudisCrypt.Module.app 6)).map (·.getArg! 5)
        | throwError "equiv_call: the right oracles not found"
      let comps₂ ← components T O₂
      let procs₁ := (← comps₁.mapM fun (C, X) => procsOf C X).flatten
      let procs₂ := (← comps₂.mapM fun (C, X) => procsOf C X).flatten
      -- the same, as `T`'s canonical `ext` reduces to them (`Module.fst`, `Module.snd`)
      let procsFS (O : Lean.Expr) : MetaM (Array Lean.Expr) := do
        return (← (← components T O false).mapM fun (C, X) => procsOf C X).flatten
      let fs₁ ← procsFS O₁
      let fs₂ ← procsFS O₂
      let nprocs ← comps₁.mapM fun (C, X) => return (← procsOf C X).size
      -- hole indices of each component, and EC's order: components reversed
      let mut start := 0
      let mut groups : Array (Array Nat) := #[]
      for n in nprocs do
        groups := groups.push ((List.range n).toArray.map (start + ·))
        start := start + n
      let ecOrder := groups.reverse.flatten
      let k := procs₁.size
      let byTag (t : Name) : TacticM (Option MVarId) := do
        (← getGoals).findM? fun g => return (← g.getTag) == t
      -- side conditions
      let splitSup ← `(tactic| repeat' apply sup_le)
      closeTagged `hdisj
        (← `(tactic| ((try simp only [Footprint.lens_pair]); $splitSup; all_goals fp_disjoint)))
      let mut done : Array MVarId := #[]
      if let some gc ← byTag `hc then
        ECCall.countableArgs (← splitHoles gc k)
        done := done.push gc
      for t in [`wk₁, `wk₂] do
        if let some gw ← byTag t then
          closeWritesKeep gw k F O₁ fs₁ fs₂
          done := done.push gw
      -- `J` kept by the left oracles: closed when `J` does not read the left side
      let mut leftGs : Array MVarId := #[]
      if let some gl ← byTag `left then
        let s ← saveState
        try
          let [] ← evalTacticAt (← `(tactic| (intro _ _ _ _; exact hoareProc_const _ _))) gl
            | throwError "no"
        catch _ =>
          s.restore
          -- A two-sided J leaves a preservation judgment for each left procedure.
          let hs := (← splitHoles gl k).toArray
          for i in ecOrder do
            let [h] ← evalTacticAt (← `(tactic| intro _ _)) hs[i]!
              | throwError "equiv_call: left preservation"
            let h ← niceGoal h O₁ fs₁[i]! fs₁[i]!
            h.setTag `left_keep
            leftGs := leftGs.push h
        done := done.push gl
      -- the per-oracle goals, in EC's order
      let mut oracleGs : Array MVarId := #[]
      if let some go ← byTag `oracle then
        let hs := (← splitHoles go k).toArray
        for i in ecOrder do
          let h ← niceGoal hs[i]! O₁ fs₁[i]! fs₂[i]!
          let h ← globSimpGoal h
          h.setTag `oracle
          oracleGs := oracleGs.push h
        done := done.push go
      let mut rightGs : Array MVarId := #[]
      if let some gr ← byTag `right then
        let hs := (← splitHoles gr k).toArray
        for i in ecOrder do
          let [h] ← evalTacticAt (← `(tactic| intro _)) hs[i]! | throwError "equiv_call: right"
          let h ← niceGoal h O₁ fs₁[i]! fs₂[i]!
          h.setTag `right
          rightGs := rightGs.push h
        done := done.push gr
      -- the losslessness of `D(O₁)`, `D(O₂)` from EC's `D_ll` and the oracles' losslessness
      let llOf (p : Lean.Expr) : MetaM Lean.Expr := mkAppM ``Procedure.IsLossless #[p]
      let llL ← ecOrder.mapM fun i => do
        let m ← mkFreshExprSyntheticOpaqueMVar (← llOf procs₁[i]!) `left
        pure (i, m)
      let llR ← ecOrder.mapM fun i => do
        let m ← mkFreshExprSyntheticOpaqueMVar (← llOf procs₂[i]!) `right_ll
        pure (i, m)
      -- `D_ll`'s statement: `∀ (X₁ <: C₁ {-D}) …, islossless …(EC's order) → islossless D(…)`
      let accFn? := acc?.map fun (U, u) =>
        mkAppN (Lean.mkConst u.getPrefix U.getAppFn.constLevels!) U.getAppArgs
      -- With a supplied proof, infer each exclusion set by checking the whole
      -- losslessness statement. A module's own globals are the only default.
      let globals ← mkAppM ``globalsOfModule #[D]
      let regions ← comps₁.mapM fun _ => do
        if proof.isSome then mkFreshExprMVar (← inferType globals) else pure globals
      let llTy ← llStatement D regions (comps₁.map (·.1)) ecOrder accFn?
      let (llM, llGoals) ← match proof with
        | none => do
          let m ← mkFreshExprSyntheticOpaqueMVar llTy `ll
          pure (m, #[m.mvarId!])
        | some h => do
          let e ← Term.elabTermEnsuringType h llTy
          Term.synthesizeSyntheticMVarsNoPostponing
          pure (← instantiateMVars e, #[])
      let regions ← regions.mapM instantiateMVars
      if regions.any (·.hasExprMVar) then
        throwError "equiv_call: could not infer oracle exclusions from the losslessness proof"
      let declProof (X G : Lean.Expr) : TacticM Lean.Expr := do
        let e ← Term.elabTermEnsuringType
          (← `((by fp_disjoint)))
          (← mkAppM ``Module.Declared #[X, G])
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      for (tag, comps, lls) in [(`ll₁, comps₁, llL), (`ll₂, comps₂, llR)] do
        if let some gll ← byTag tag then
          let mut args : Array Lean.Expr := #[]
          for (_, X) in comps, G in regions do
            args := args.push X
            args := args.push (← declProof X G)
          args := args ++ lls.map (·.2)
          let pf := mkAppN llM args
          unless ← isDefEq (← gll.getType) (← inferType pf) do
            throwError "equiv_call: the losslessness of the adversary, from `D_ll`'s form"
          gll.assign pf
          done := done.push gll
      -- the code before the calls: its postcondition with the invariants unfolded
      let pre ← byTag `pre
      let pre ← match pre with
        | some p => do
          if acc?.isSome then
            -- (the postcondition only, and its reads through the call's write-back)
            let p' ← (do try Judgment.simpArg p 3 [``syncInv, ``badInv, ``globInvF, ``Lens.pair] []
                         catch _ => pure p : TacticM MVarId)
            let p' ← (do try Judgment.simpArg p' 3 (relSimpDecls ++ ECGlob.globSimpDecls) []
                         catch _ => pure p' : TacticM MVarId)
            p'.setTag `pre
            pure (some p')
          else
          let [p'] ← evalTacticAt (← `(tactic|
              dsimp only [syncInv, badInv, globInvF, Lens.pair])) p | pure (some p)
          let p' ← globSimpGoal p'
          p'.setTag `pre
          pure (some p')
        | none => pure none
      -- EC's order: `D_ll`, then per oracle its judgment, the left oracle's losslessness, the
      -- right one's `phoare`, and (the deviation) the right one's losslessness; then the code
      -- before the calls
      let others ← (← getGoals).filterM fun g => do
        return !done.contains g && some g != pre && !(← g.isAssigned)
      let mut out : Array MVarId := llGoals
      for j in [0:k] do
        out := out.push oracleGs[j]!
        if let some h := leftGs[j]? then out := out.push h
        out := out.push llL[j]!.2.mvarId!
        out := out.push rightGs[j]!
        out := out.push llR[j]!.2.mvarId!
      let others ← others.filterM fun g => return !out.contains g
      setGoals (out.toList ++ others ++ pre.toList)

end GaudisCrypt

namespace GaudisCrypt

/-- A region's view of a conditional state is the conditional of the views (a conditional write,
`RO.get`'s `if (x ∉ m) m.[x] <- r`, under `glob D`). -/
theorem touched_getter_get_ite {F : Footprint VariableAssignment} (c : Prop) [Decidable c]
    (a b : VariableAssignment) :
    F.touched_getter.get (if c then a else b) =
      if c then F.touched_getter.get a else F.touched_getter.get b :=
  apply_ite _ _ _ _

open Lean Elab Tactic in
/-- Succeeds when the goal shows a write under a getter, `g.get (x.set v σ)`: the shape
`touched_set_of_le_compl` rewrites.  `glob_simp`'s guard: the `rw` with the lemma's pattern left
open, when nothing matches, tries to unify it with every `get` in the goal, and on a large
invariant that is seconds (1.3G heartbeats a call in `Handle.CF_G1`). -/
elab "glob_set_present" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  let found := ty.find? fun e =>
    e.isAppOfArity ``Getter.get 4 && e.appArg!.consumeMData.isAppOf ``Setter.set
  if found.isNone then throwError "glob_set_present: no write under a getter in the goal"

end GaudisCrypt

/-- EC's implicit `={glob D}` across code writing outside `glob D`: each write `x.set v g` under
`(Module.glob D).get` or `(FVP.fvP D).touched_getter.get` removed
(`Module.glob_get_set_of_le_compl`, `touched_set_of_le_compl`, `x` outside `glob D` by
`fp_disjoint`), as long as one is found (`glob_set_present` says whether there is one to look
for); the view taken into conditional states first. -/
macro "glob_simp" : tactic => `(tactic| (
  (try simp only [GaudisCrypt.touched_getter_get_ite, GaudisCrypt.Module.glob_get_ite])
  repeat (glob_set_present; first
    | (rw [GaudisCrypt.touched_set_of_le_compl ?_]; rotate_left; fp_disjoint)
    | (rw [GaudisCrypt.Module.glob_get_set_of_le_compl _ ?_]; rotate_left; fp_disjoint))
  (try simp only [ite_self])))

namespace GaudisCrypt

open Lean Meta Elab Tactic PRHLWp FelTactic ECCallUpto ECCall

/-- The oracle map and its representability proof must select exactly the procedures
for which the abstract call will generate goals. -/
private structure RestrictedOracles where
  ext : Term
  repr : Term
  accessors : Array Lean.Expr

/-- Look for the oracle list of this particular entry point. A hypothesis about
`T.p ∘ D` cannot be used for `T.q ∘ D`. The two EC forms are `{}` (keep nothing)
and `{O.f}` (a projection supplied by `moduletype`). -/
private def restrictedOracles? (D T : Lean.Expr) (result? : Option (Lean.Expr × Name)) :
    TacticM (Option RestrictedOracles) := do
  for decl in ← getLCtx do
    let ty := decl.type.consumeMData
    unless ty.isAppOfArity ``GaudisCrypt.Module.DependsOnlyOn 5 do continue
    let entry := ty.getArg! 3
    match result? with
    | none => unless entry == D do continue
    | some (u, _) =>
      unless entry.isAppOfArity ``GaudisCrypt.Module.comp 8 && entry.appArg! == D do continue
      let f := entry.getArg! 6
      unless f.isAppOf ``ModuleTypeUtilities.accessorModule && (← isDefEq f.appArg! u) do continue
    let proj := ty.appArg!
    -- Use the accessor of the call throughout. A cloned hypothesis can use a
    -- definitionally equal name that the footprint proof in accPieces cannot unfold.
    let DS ← Term.exprToSyntax D
    let callee ← match result? with
      | none => pure DS
      | some (u, _) => `(Module.comp ($(← Term.exprToSyntax u)).accessorModule $DS)
    let h ← Term.exprToSyntax decl.toExpr
    if proj.isAppOf ``GaudisCrypt.Module.toUnit then
      let ext ← `(_)
      let repr ← `(Module.DependsOnlyOn.representable_toUnit (D := $callee) $h
        (ModuleTypeRep.trivial _ (by results_nonempty)) (ModuleTypeRep.fvP_trivial_le _ _ _))
      return some { ext, repr, accessors := #[] }
    unless proj.isAppOfArity ``ModuleTypeUtilities.accessorModule 6 do continue
    let u := proj.appArg!
    let acc := proj.getArg! 4
    let some name := acc.getAppFn.constName? | continue
    let some fields := getStructureFields? (← getEnv) (name.getPrefix ++ `Structure) | continue
    let some i := fields.findIdx? (· == Name.mkSimple name.getString!) | continue
    unless (← whnf (ty.getArg! 1)).isAppOf ``ModuleTypeRep.proc do continue
    -- A module type is a right-nested product ending in the declared variables.
    -- Reinsert the selected field, filling its siblings with modules that touch nothing.
    -- The kernel checks both the projection equation and the footprint bound.
    let mut sectionTerm ← `(Module.withSnd (ModuleTypeRep.trivial _ (by results_nonempty)))
    let mut sectionEq ← `(tactic| erw [Module.app'_withSnd, Module.fst_pair'])
    let mut sectionFp ← `(tactic| exact (Module.fvP_withSnd_le _).trans
      (ModuleTypeRep.fvP_trivial_le _ _ _))
    for _ in [:i] do
      sectionTerm ← `(Module.comp' (Module.withFst (ModuleTypeRep.trivial _
        (by results_nonempty))) $sectionTerm)
      sectionEq ← `(tactic| (erw [Module.app'_comp', Module.app'_withFst, Module.snd_pair']
                             $sectionEq:tactic))
      sectionFp ← `(tactic| (
        refine (Module.fvP_comp'_le _ _).trans (sup_le ?_ ?_)
        · exact (Module.fvP_withFst_le _).trans (ModuleTypeRep.fvP_trivial_le _ _ _)
        $sectionFp:tactic))
    let TS ← Term.exprToSyntax T
    let US ← Term.exprToSyntax (ty.getArg! 1)
    let accS ← Term.exprToSyntax acc
    let uS ← Term.exprToSyntax u
    let ext ← `(fun O : $TS => ModuleTypeRep.extOf $US ($accS O))
    let repr ← `((by
      have he : ∀ X : $TS, Module.app' ($uS).accessorModule X = $accS X := ($uS).apply_simp
      have rep := Module.DependsOnlyOn.representable (D := $callee) $h $sectionTerm
        (by intro X; rw [he, he]; unfold $(mkIdent name):ident; $sectionEq:tactic)
        (by $sectionFp:tactic) (by module_first_order)
        (HoleSigs.AllNonempty.index (by holes_nonempty))
      simp only [he] at rep
      exact rep))
    return some { ext, repr, accessors := #[acc] }
  return none

/-- **EC's `call (_: ={glob A, x, …} /\ I)`** on an abstract procedure `D(O₁) ~ D(O₂)` (`D`
declared): the declared modules' `glob`s (and `glob D`) a region kept equal, the other items and
the variables `I` reads a view `L` on which the whole invariant is a relation
(`prhlProc_abstract_call_moduleF`). A matching `Module.DependsOnlyOn` hypothesis
can restrict the list to a single procedure or the empty list. Otherwise the tactic
uses the full list. Goals follow EC order, with the last component first, followed by
the code before the call. -/
syntax (name := equivCallInvAnd) "equiv_call" " (" "_" " : " "={" term,+ "}" " ∧ " term ")" :
  tactic

/-- `equiv_call (_ : cond)` for `cond` an invariant `={…} ∧ I`, or `={…}` alone (see
`equivCallInvAnd`).

For `equiv_proc (I)` on a procedure of a declared module with several procedures
(`Logic/ECProcInv.lean`): `region?` is the region kept equal, as the goal has it (instead of
`glob D` and the `glob`s `cond` names; the region rule is then the one used), and `oracleHook?`
shapes each oracle's goal, given that region (instead of unfolding the invariant in it). -/
def equivCallInvAndCore (cond : Term) (region? : Option Lean.Expr := none)
    (oracleHook? : Option (MVarId → Lean.Expr → TacticM MVarId) := none) : TacticM Unit :=
    withMainContext do
    let g ← getMainGoal
    let ty0 ← prhlGoal g "equiv_call"
    let (I, globs) ← splitGlobs cond
    let IF ← elabRelCond ty0 I
    let (L, _Ω, preds) ← onGlobals #[IF]
    let g₀ ← getMainGoal
    let go (ec : Bool) : TacticM Unit := do
      let g := g₀
      let g ← HoareSplit.hoareSplit 1 g
      setGoals [g]
      let ty ← instantiateMVars (← g.getType)
      g.withContext do
        let lastCall (stmt : Lean.Expr) : MetaM (Option Lean.Expr) := do
          let st ← TacticMisc.openStmt stmt
          let last ← if st.isAppOfArity ``StmtWithHoles.seq 3 then
              TacticMisc.openStmt (st.getArg! 2) else pure st
          return last.find? (·.isAppOfArity ``GaudisCrypt.Module.app 6)
        let some c₁ ← lastCall (ty.getArg! 1)
          | throwError "equiv_call: no call of an applied module last on the left"
        let some c₂ ← lastCall (ty.getArg! 2)
          | throwError "equiv_call: no call of an applied module last on the right"
        let D := c₁.getArg! 4
        unless D.isFVar do throwError "equiv_call: the callee{indentExpr D}\nis not declared"
        let O₁ := c₁.getArg! 5
        let O₂ := c₂.getArg! 5
        -- a declared module with several procedures: the callee is an accessor of `D(O)`
        let st₁ ← TacticMisc.openStmt (ty.getArg! 1)
        let last₁ ← if st₁.isAppOfArity ``StmtWithHoles.seq 3 then
            TacticMisc.openStmt (st₁.getArg! 2) else pure st₁
        let acc? ← accessorOfCall? last₁ c₁
        -- the region kept equal: `glob D`, and the other `glob`s named
        let atoms := #[D] ++ (← globs.filterM fun a => return !(← isDefEq a D))
        let F ← match region? with
          | some R => pure R
          | none => ECGlob.globsRegion atoms
        let FS ← Term.exprToSyntax F
        let fpleD ← match region? with
          | some _ => `((by fp_le))
          | none => ECGlob.fvPLeGlobsRegion atoms
        let T ← inferType O₁
        let TS ← Term.exprToSyntax T
        let restricted ← restrictedOracles? D T acc?
        let extS ← match restricted with
          | some r => pure r.ext
          | none => `(fun O => (Module.moduleTypeRep $TS).extOf (Module.cast $TS O))
        let LS ← Term.exprToSyntax L
        let IS ← Term.exprToSyntax preds[0]!
        -- no other `glob`s: EC's oracle judgments (`={glob D}` framed by their writes), else the
        -- region kept by them (also for an accessor of `D(O)`: the rule at the region `glob D`)
        let (wrap, repr, fple) ← accPieces acc? extS fpleD
        let repr := (restricted.map (·.repr)).getD repr
        if ec && (← singleEntry acc?) then
          let inner ← wrap (← `(prhlProc_abstract_call_module_ec (L := $LS) _ $extS
                $repr $FS $fple ?hdisj $IS ?hc _ _ ?wk₁ ?wk₂ ?oracle))
          evalTactic (← `(tactic| refine prhlStmt_seq_call $inner ?pre))
        else
          let inner ← wrap (← `(prhlProc_abstract_call_moduleF (L := $LS) _ $extS
                $repr $FS $fple ?hdisj $IS ?hc _ _ ?oracle))
          evalTactic (← seqCallTactic acc? inner ty)
        accGoalsBack acc?
        untagGoals
        let splitSup ← `(tactic| repeat' apply sup_le)
        -- A constant invariant reads no state, just as in ECProcInv.byRule.
        if L.isAppOf ``Lens.punit then
          closeTagged `hdisj (← `(tactic|
            rw [Footprint.le_compl_comm, Lens.footprint_eq_bot_of_subsingleton] <;> exact bot_le))
        else
          closeTagged `hdisj (← `(tactic|
            ((try simp only [Footprint.lens_pair]); $splitSup; all_goals fp_disjoint)))
        -- the oracles' procedures, and EC's order of them (the last component first)
        let nprocs ← match restricted with
          | some r => pure #[r.accessors.size]
          | none => (← components T O₁).mapM fun (C, X) => return (← procsOf C X).size
        let k := nprocs.foldl (· + ·) 0
        let mut start := 0
        let mut groups : Array (Array Nat) := #[]
        for n in nprocs do
          groups := groups.push ((List.range n).toArray.map (start + ·))
          start := start + n
        let ecOrder := groups.reverse.flatten
        let procsFS (O : Lean.Expr) : MetaM (Array Lean.Expr) := do
          if let some r := restricted then
            return ← r.accessors.mapM fun acc =>
              mkAppM ``GaudisCrypt.Module.Proc.procedure #[mkApp acc O]
          return (← (← components T O false).mapM fun (C, X) => procsOf C X).flatten
        let fs₁ ← procsFS O₁
        let fs₂ ← procsFS O₂
        let byTag (t : Name) : TacticM (Option MVarId) := do
          (← getGoals).findM? fun g => return (← g.getTag) == t
        let mut done : Array MVarId := #[]
        if let some gc ← byTag `hc then
          ECCall.countableArgs (← splitHoles gc k)
          done := done.push gc
        for t in [`wk₁, `wk₂] do
          if let some gw ← byTag t then
            closeWritesKeep gw k F O₁ fs₁ fs₂
            done := done.push gw
        let mut oracleGs : Array MVarId := #[]
        if let some go ← byTag `oracle then
          let hs := (← splitHoles go k).toArray
          for i in ecOrder do
            let h ← niceGoal hs[i]! O₁ fs₁[i]! fs₂[i]!
            let h ← match oracleHook? with
              | some hook => do
                let F ← h.withContext do
                  let F ← Term.elabTerm FS none
                  Term.synthesizeSyntheticMVarsNoPostponing
                  instantiateMVars F
                hook h F
              | none => do
                let h ← (do
                  let [h'] ← evalTacticAt (← `(tactic| dsimp only [globInvF])) h | pure h
                  pure h') <|> pure h
                globSimpGoal h
            h.setTag `oracle
            oracleGs := oracleGs.push h
          done := done.push go
        let rest ← (← getGoals).filterM fun g' => return !done.contains g'
        let rest ← rest.mapM fun g' => do
          if (← g'.getTag) == `pre then
            if acc?.isSome then
              -- (the postcondition only: a tuple l-value of the code is a `Lens.pair` too)
              let p ← (do try Judgment.simpArg g' 3 [``globInvF, ``Lens.pair] []
                          catch _ => pure g' : TacticM MVarId)
              let p ← (do try Judgment.simpArg p 3 (relSimpDecls ++ ECGlob.globSimpDecls) []
                          catch _ => pure p : TacticM MVarId)
              p.setTag `pre
              pure p
            else
            let [p'] ← evalTacticAt (← `(tactic| dsimp only [globInvF, Lens.pair])) g' | pure g'
            let p' ← globSimpGoal p'
            p'.setTag `pre
            pure p'
          else pure g'
        setGoals (oracleGs.toList ++ rest)
    -- no other `glob`s: EC's rule (`prhlProc_abstract_call_module_ec`), unless its frame goals
    -- are out of reach (an oracle through a view the frame splitter cannot open): the region rule
    if globs.isEmpty && region?.isNone then
      let s ← saveState
      try go true
      catch e =>
        s.restore
        -- the weaker rule, said aloud (`ECReport.fallback`)
        ECReport.fallback "equiv_call" m!"EC's rule for the oracles (`=\{arg} ∧ I ==> =\{res} ∧ \
          I`, `glob D` kept by their writes) does not apply; the oracles keep the region \
          `glob D` themselves" (some e)
        go false
    else go false

elab_rules (kind := equivCallInvAnd) : tactic
  | `(tactic| equiv_call (_ : ={ $xs,* } ∧ $rest)) => do
    equivCallInvAndCore (← `(={ $xs,* } ∧ $rest))

/-- The declared module `D` of the left side's last statement, a call of `D(O)` (`D` a local),
if it is one; the goal left as it is. -/
def declaredCallee? : TacticM (Option Lean.Expr) := do
  let s ← saveState
  try
    let g ← HoareSplit.hoareSplit 1 (← getMainGoal)
    let r ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let st ← TacticMisc.openStmt (ty.getArg! 1)
      let last ← if st.isAppOfArity ``StmtWithHoles.seq 3 then
          TacticMisc.openStmt (st.getArg! 2) else pure st
      let some c := last.find? (·.isAppOfArity ``GaudisCrypt.Module.app 6) | return none
      let D := c.getArg! 4
      return if D.isFVar then some D else none
    s.restore
    return r
  catch _ =>
    s.restore
    return none

/-- **EC's `call (: ={x₁, …} /\ I)` on concrete callees** (no declared module's call last): the
callees' judgment `={arg, x₁, …} ∧ I ==> ={res, x₁, …} ∧ I` a goal, then the code before, as EC's
(`equiv_call (_ : P ==> Q)`, `Logic/ECCallEquiv.lean`).  On a declared module's call: the rule
above. -/
elab_rules (kind := equivCallInvAnd) : tactic
  | `(tactic| equiv_call (_ : ={ $xs,* } ∧ $rest)) => withMainContext do
    if (← declaredCallee?).isSome then throwUnsupportedSyntax
    -- (`arg`, `res` unhygienic: the names the conditions give a procedure's argument and result)
    let argI := mkIdent `arg
    let resI := mkIdent `res
    evalTactic (← `(tactic|
      equiv_call (_ : ={$argI, $xs,*} ∧ $rest ==> ={$resI, $xs,*} ∧ $rest)))

/-- **EC's `call (_: ={glob A, x₁, …})` on the adversary `A(O₁) ~ A(O₂)`**: EC's oracle
judgments, `={arg, x₁, …} ==> ={res, x₁, …}`, without `={glob A}` (the oracles' writes keep it),
as `equiv_call (_ : ={x₁, …} ∧ …)` does (`equivCallInvAndCore`).  `glob A` of the callee may be
written or left out.  With another declared module's `glob` (a region), or where that rule does
not apply: the region rule of `Logic/ECCallAbstract.lean` (`glob A` in the oracles' judgments). -/
elab_rules (kind := equivCallInv) : tactic
  | `(tactic| equiv_call (_ : ={ $xs:term,* })) => withMainContext do
    let some D ← declaredCallee? | throwUnsupportedSyntax
    let mut items : Array Term := #[]
    for x in xs.getElems do
      match x with
      | `(glob $a:ident) =>
        match (← getLCtx).findFromUserName? a.getId with
        | some d => unless d.toExpr == D do throwUnsupportedSyntax
        | none => items := items.push x
      | _ => items := items.push x
    if items.isEmpty then throwUnsupportedSyntax
    let sep : Syntax.TSepArray `term "," := .ofElems items
    let s ← saveState
    try equivCallInvAndCore (← `(={ $sep,* }))
    catch _ =>
      s.restore
      throwUnsupportedSyntax

/-- Do both sides of the relational goal end with a call of an applied declared module
(`D(O₁) ~ D(O₂)`, `D` a local)? -/
def lastCallsDeclared : TacticM Bool := withMainContext do
  let s ← saveState
  try
    let g ← getMainGoal
    let _ ← prhlGoal g "equiv_call"
    let g ← HoareSplit.hoareSplit 1 g
    let ty ← instantiateMVars (← g.getType)
    g.withContext do
      let lastCall (stmt : Lean.Expr) : MetaM (Option Lean.Expr) := do
        let st ← TacticMisc.openStmt stmt
        let last ← if st.isAppOfArity ``StmtWithHoles.seq 3 then
            TacticMisc.openStmt (st.getArg! 2) else pure st
        return last.find? (·.isAppOfArity ``GaudisCrypt.Module.app 6)
      let some c₁ ← lastCall (ty.getArg! 1) | return false
      let some c₂ ← lastCall (ty.getArg! 2) | return false
      return (c₁.getArg! 4).isFVar && (c₂.getArg! 4).isFVar
  catch _ => return false
  finally s.restore

/-- **EC's `call (_: ={glob M₁, …, glob Mₙ})`** on an abstract procedure `D(O₁) ~ D(O₂)`, every
item a `glob`: the invariant form (`equivCallInvAnd`) without an invariant — a concrete module's
`glob` is its variables' equalities, a declared one's a region, `glob D` is kept without being
named, and the oracles' goals are EC's `={arg, …} ==> ={res, …}`.  (The form of
`Logic/ECCallAbstract.lean` wants a variable among the items; with only `glob`s it had no
rule.)  Any other `equiv_call (_ : ={…})` goes on to that form. -/
elab_rules (kind := equivCallInv) : tactic
  | `(tactic| equiv_call (_ : ={ $xs,* })) => do
    let isGlob : Term → Bool := fun t => match t with
      | `(glob $_) => true
      | _ => false
    unless xs.getElems.all isGlob do throwUnsupportedSyntax
    unless ← lastCallsDeclared do throwUnsupportedSyntax
    equivCallInvAndCore (← `(={ $xs,* }))

/-- **EC's `call (_ : I)`** on an abstract procedure `D(O₁) ~ D(O₂)` (`D` declared), `I` without
a `={…}` part: the invariant form (`equivCallInvAnd`) with no equalities.  `glob D` is kept
without being named, and the oracles' goals are EC's `={arg} ∧ I ==> ={res} ∧ I`.  The condition
is read off `equiv_call`'s general form (its argument `(_ : I)`, which no other rule takes); a
condition with a `={…}` part, and a call that is not of a declared module, are left to the
other forms. -/
elab_rules (kind := GaudisCrypt.PRHLWp.tacticEquiv_call___) : tactic
  | `(tactic| equiv_call $h:term) => do
    let `(term| (_ : $I)) := h | throwUnsupportedSyntax
    match I with
    | `(={ $_,* } ∧ $_) | `(={ $_,* }) => throwUnsupportedSyntax
    | _ => pure ()
    unless ← lastCallsDeclared do throwUnsupportedSyntax
    equivCallInvAndCore I

end GaudisCrypt
