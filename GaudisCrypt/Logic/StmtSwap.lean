import GaudisCrypt.Logic.HoareWp
import GaudisCrypt.Logic.PHoare
import GaudisCrypt.Logic.PRHL.Prhl
import GaudisCrypt.Logic.FootprintSolver
import GaudisCrypt.Logic.Granular
import GaudisCrypt.Logic.LoopCommute
import GaudisCrypt.Logic.LensWriteNorm
import GaudisCrypt.Logic.SyntacticFrame
import GaudisCrypt.Logic.ProofMemo

/-!
# Swapping statements (EC's `swap`)

Two adjacent statements can be exchanged when neither sees the other's effect.  Two cases cover
what game hops need:

* a **deterministic** statement `d` (`Stmt.Det d u`: it runs as the update `u`) and a statement
  `s` that **commutes with `u`** (`Stmt.CommutesWith s u`): `d; s ≡ s; d` (`Stmt.swap_det`);
* a **sampling** `x <$ e` from a distribution that does not depend on the state, and a statement
  that commutes with every write to `x`: `x <$ e; s ≡ s; x <$ e` (`Stmt.swap_sample`, by Fubini
  for the two independent draws).

`Stmt.CommutesWith s u` — running `s` from `u σ` is running it from `σ` and applying `u` after —
is stated on expectations, and proved syntax-directed (assignments, samplings, calls,
conditionals, sequences) from **state equations** that `simp` settles for distinct variables:
the update leaves what `s` reads alone, and commutes with what `s` writes.  A call commutes with
an update of the caller's locals that does not touch the result variable or the arguments: the
callee runs on its own locals.

Like `split` and `inline`, a swap is an equivalence of statements, so it works on every
registered judgment (`stmt_swap`).  Also here: splitting a tuple assignment into one assignment
per component (`Stmt.split_pair`), which is how a swap reaches one parameter of an inlined call.
-/

namespace GaudisCrypt

/-- `s` commutes with the state update `u`: from `u σ` it does what it does from `σ`, followed by
`u`. -/
def Stmt.CommutesWith (s : Stmt) (u : ProgramState → ProgramState) : Prop :=
  ∀ (g : ProgramState → ENNReal) (σ : ProgramState), s.ewp g (u σ) = s.ewp (fun τ => g (u τ)) σ

/-- A program in the footprint `R`, started after a deterministic update `f` from `Rᶜ`, ends as
if `f` were applied after it (`ProgramDenotation.inFootprint` at the kernel `pure ∘ f`). -/
theorem ProgramDenotation.wp_of_inFootprint_det {a : Type}
    {p : ProgramDenotation VariableAssignment a} {R : Footprint VariableAssignment}
    (hp : p.inFootprint R) {f : VariableAssignment → VariableAssignment}
    (hf : (fun σ => (pure (f σ) : SubProbability VariableAssignment)) ∈ Rᶜ.updates)
    (G : a × VariableAssignment → ENNReal) (σ : VariableAssignment) :
    p.wp G (f σ) = p.wp (fun r => G (r.1, f r.2)) σ := by
  have h := congrFun (hp _ hf) σ
  simp only [SubProbability.pure_bind, Prod.mk.eta, SubProbability.bind_pure] at h
  simp only [ProgramDenotation.wp]
  rw [h, SubProbability.expected_bind]
  simp only [expected_pure]

namespace Stmt.CommutesWith

variable {u : ProgramState → ProgramState}

theorem «skip» : Stmt.CommutesWith StmtWithHoles.skip u := fun g σ => by
  simp only [Stmt.ewp_skip]

theorem seq {s₁ s₂ : Stmt} (h₁ : s₁.CommutesWith u) (h₂ : s₂.CommutesWith u) :
    Stmt.CommutesWith (.seq s₁ s₂) u := fun g σ => by
  rw [Stmt.ewp_seq, Stmt.ewp_seq, h₁]
  congr 1
  funext τ
  exact h₂ g τ

theorem sample {α : Type} {y : LValue α} {e : RValue (SubProbability α)}
    (he : ∀ σ, e.get (u σ) = e.get σ) (hy : ∀ v σ, y.set v (u σ) = u (y.set v σ)) :
    Stmt.CommutesWith (.sample y e) u := fun g σ => by
  simp only [Stmt.ewp_sample, he, hy]

theorem assign {α : Type} {y : LValue α} {e : RValue α}
    (h : ∀ σ, y.set (e.get (u σ)) (u σ) = u (y.set (e.get σ) σ)) :
    Stmt.CommutesWith (StmtWithHoles.assign y e) u := fun g σ => by
  simp only [Stmt.ewp_assign, h]

theorem ite {c : RValue Bool} {t e : Stmt} (hc : ∀ σ, c.get (u σ) = c.get σ)
    (ht : t.CommutesWith u) (he : e.CommutesWith u) :
    Stmt.CommutesWith (.ifThenElse c t e) u := fun g σ => by
  simp only [Stmt.ewp_ifThenElse, hc]
  split
  · exact ht g σ
  · exact he g σ

/-- A loop commutes with `u` when its guard does not see `u` and its body commutes with it
(`ProgramDenotation.CommutesU.while_loop`, the Kleene argument). -/
theorem «while» {c : RValue Bool} {b : Stmt} (hc : ∀ σ, c.get (u σ) = c.get σ)
    (hb : b.CommutesWith u) : Stmt.CommutesWith (StmtWithHoles.while c b) u := by
  have hbU : (programDenotation b).CommutesU u := fun σ =>
    SubProbability.ext_of_expected fun F => by
      rw [SubProbability.expected_mapState]
      have h := hb (fun τ => F ((), τ)) σ
      simp only [Stmt.ewp, ProgramDenotation.wp] at h
      exact h
  have hL : (while_loop (ProgramDenotation.get c) (programDenotation b)).CommutesU u :=
    ProgramDenotation.CommutesU.while_loop (ProgramDenotation.CommutesU.get c.getter hc) hbU
  intro g σ
  simp only [Stmt.ewp, ProgramDenotation.wp, programDenotation]
  rw [hL σ, SubProbability.expected_mapState]

theorem «call» {sig : ProcedureSignature} {y : LValue sig.ret} {p : Procedure sig}
    {args : RValue sig.ParamType} (ha : ∀ σ, args.get (u σ) = args.get σ)
    (hg : ∀ σ, (u σ).globals = σ.globals)
    (hy : ∀ v gl σ, y.set v (ProgramState.globalL.set gl (u σ))
      = u (y.set v (ProgramState.globalL.set gl σ))) :
    Stmt.CommutesWith (Stmt.call y p args) u := fun g σ => by
  simp only [Stmt.ewp_call, ha, hg, hy]

/-- A call commutes with an update of the globals from outside the callee's footprint (EC's
`swap` past an abstract call, justified by the callee's memory restriction): the callee lies in `R`
on every argument, the update `u` applies `f` to the globals, and `f` is a deterministic update
from `Rᶜ`, so it can be applied before the call or after it.  The arguments must not see `u`, and
the result variable must not interfere with it. -/
theorem call_footprint {sig : ProcedureSignature} {y : LValue sig.ret}
    {p : Procedure sig} {args : RValue sig.ParamType}
    {R : Footprint VariableAssignment} (hp : ∀ a, (procedureDenotation p a).inFootprint R)
    {f : ProgramState → VariableAssignment → VariableAssignment}
    (hf : ∀ σ, (fun g => (pure (f σ g) : SubProbability VariableAssignment)) ∈ Rᶜ.updates)
    (hu : ∀ σ, u σ = ProgramState.globalL.set (f σ σ.globals) σ)
    (ha : ∀ σ, args.get (u σ) = args.get σ)
    (hy : ∀ v gl σ, y.set v (ProgramState.globalL.set (f σ gl) σ)
      = u (y.set v (ProgramState.globalL.set gl σ))) :
    Stmt.CommutesWith (Stmt.call y p args) u := fun g σ => by
  have hg : (u σ).globals = f σ σ.globals := by
    rw [hu σ]; exact ProgramState.globalL.set_get σ _
  have hs : ∀ gl, ProgramState.globalL.set gl (u σ) = ProgramState.globalL.set gl σ := by
    intro gl; rw [hu σ]; exact ProgramState.globalL.set_set σ _ _
  simp only [Stmt.ewp_call, ha, Procedure.ewp, hg, hs]
  rw [ProgramDenotation.wp_of_inFootprint_det (hp _) (hf σ)]
  simp only [hy]

/-- `call_footprint` for the update of an assignment `X <- e` to a global variable `X` outside the
callee's footprint (`X.footprint ≤ Rᶜ`).  `X` and `e` come first, for the tactic to supply. -/
theorem call_assign_global {α : Type} (X : Lens α VariableAssignment)
    (e : RValue α) {sig : ProcedureSignature} {y : LValue sig.ret}
    {p : Procedure sig} {args : RValue sig.ParamType}
    {R : Footprint VariableAssignment} {u : ProgramState → ProgramState}
    (hp : ∀ a, (procedureDenotation p a).inFootprint R) (hX : X.footprint ≤ Rᶜ)
    (hu : ∀ σ, u σ = ProgramState.globalL.set (X.set (e.get σ) σ.globals) σ)
    (ha : ∀ σ, args.get (u σ) = args.get σ)
    (hy : ∀ v gl σ, y.set v (ProgramState.globalL.set (X.set (e.get σ) gl) σ)
      = u (y.set v (ProgramState.globalL.set gl σ))) :
    Stmt.CommutesWith (Stmt.call y p args) u :=
  call_footprint hp (f := fun σ => X.set (e.get σ))
    (fun σ => hX (X.diracKer_liftFunction_mem_footprint (Function.const _ (e.get σ)))) hu ha hy

/-- `call_assign_global` where the value `e` reads globals the callee cannot touch (EC's `swap`
of `X <- X || f(K)` past a call that stays out of `X` and `K`): the write commutes for the
globals `gl` a run of the callee ends in, which keep `K` (`Procedure.satisfies_frame`). -/
theorem call_assign_global_frame {α : Type} (X : Lens α VariableAssignment)
    (e : RValue α) {sig : ProcedureSignature} {y : LValue sig.ret}
    {p : Procedure sig} {args : RValue sig.ParamType}
    {R : Footprint VariableAssignment} {u : ProgramState → ProgramState}
    (hp : ∀ a, (procedureDenotation p a).inFootprint R) (hX : X.footprint ≤ Rᶜ)
    {β : Type} (K : Lens β VariableAssignment) (hK : K.footprint ≤ Rᶜ)
    (hu : ∀ σ, u σ = ProgramState.globalL.set (X.set (e.get σ) σ.globals) σ)
    (ha : ∀ σ, args.get (u σ) = args.get σ)
    (hy : ∀ v gl σ, K.get gl = K.get σ.globals →
      y.set v (ProgramState.globalL.set (X.set (e.get σ) gl) σ)
        = u (y.set v (ProgramState.globalL.set gl σ))) :
    Stmt.CommutesWith (Stmt.call y p args) u := fun g σ => by
  have hfX : (fun gl => (pure (X.set (e.get σ) gl) : SubProbability VariableAssignment)) ∈
      Rᶜ.updates := hX (X.diracKer_liftFunction_mem_footprint (Function.const _ (e.get σ)))
  have hg : (u σ).globals = X.set (e.get σ) σ.globals := by
    rw [hu σ]; exact ProgramState.globalL.set_get σ _
  have hs : ∀ gl, ProgramState.globalL.set gl (u σ) = ProgramState.globalL.set gl σ := by
    intro gl; rw [hu σ]; exact ProgramState.globalL.set_set σ _ _
  simp only [Stmt.ewp_call, ha, Procedure.ewp, hg, hs]
  rw [ProgramDenotation.wp_of_inFootprint_det (hp _) hfX]
  simp only [ProgramDenotation.wp]
  exact SubProbability.expected_congr_satisfies
    (Procedure.satisfies_frame hp K hK (args.get σ) σ.globals)
    fun r hr => by rw [hy r.1 r.2 σ hr]

/-- `call_assign_global_frame` where the callee reads what the value `e` reads, but does not
write it (EC's `swap`, by read and write sets: `C.c <- C.c + f(C.queries)` past a call that reads
`C.queries`): `K` is kept by every write of the callee's code (`StmtWithHoles.WritesKeep`), not
outside its footprint. -/
theorem call_assign_global_keeps {α : Type} (X : Lens α VariableAssignment)
    (e : RValue α) {sig : ProcedureSignature} {y : LValue sig.ret}
    {p : Procedure sig} {args : RValue sig.ParamType}
    {R : Footprint VariableAssignment} {u : ProgramState → ProgramState}
    (hp : ∀ a, (procedureDenotation p a).inFootprint R) (hX : X.footprint ≤ Rᶜ)
    {β : Type} (K : Lens β VariableAssignment) (hK : StmtWithHoles.WritesKeep K.get p.body)
    (hu : ∀ σ, u σ = ProgramState.globalL.set (X.set (e.get σ) σ.globals) σ)
    (ha : ∀ σ, args.get (u σ) = args.get σ)
    (hy : ∀ v gl σ, K.get gl = K.get σ.globals →
      y.set v (ProgramState.globalL.set (X.set (e.get σ) gl) σ)
        = u (y.set v (ProgramState.globalL.set gl σ))) :
    Stmt.CommutesWith (Stmt.call y p args) u := fun g σ => by
  have hfX : (fun gl => (pure (X.set (e.get σ) gl) : SubProbability VariableAssignment)) ∈
      Rᶜ.updates := hX (X.diracKer_liftFunction_mem_footprint (Function.const _ (e.get σ)))
  have hg : (u σ).globals = X.set (e.get σ) σ.globals := by
    rw [hu σ]; exact ProgramState.globalL.set_get σ _
  have hs : ∀ gl, ProgramState.globalL.set gl (u σ) = ProgramState.globalL.set gl σ := by
    intro gl; rw [hu σ]; exact ProgramState.globalL.set_set σ _ _
  simp only [Stmt.ewp_call, ha, Procedure.ewp, hg, hs]
  rw [ProgramDenotation.wp_of_inFootprint_det (hp _) hfX]
  simp only [ProgramDenotation.wp]
  exact SubProbability.expected_congr_satisfies
    (Procedure.satisfies_of_writesKeep K.get p hK (args.get σ) σ.globals)
    fun r hr => by rw [hy r.1 r.2 σ hr]

/-- A call commutes with an update `u` that keeps the globals and the arguments, if the result's
write commutes with `u` whenever a lens `K` outside the callee's footprint has kept its value
(EC's `swap` of a call past `x <- e`, `e` reading a global the callee cannot touch: the callee's
run keeps `K`, `Procedure.satisfies_frame`). -/
theorem call_frame {sig : ProcedureSignature} {y : LValue sig.ret}
    {p : Procedure sig} {args : RValue sig.ParamType}
    {R : Footprint VariableAssignment} (hp : ∀ a, (procedureDenotation p a).inFootprint R)
    {β : Type} (K : Lens β VariableAssignment) (hK : K.footprint ≤ Rᶜ)
    (hg : ∀ σ, (u σ).globals = σ.globals) (ha : ∀ σ, args.get (u σ) = args.get σ)
    (hy : ∀ v gl σ, K.get gl = K.get σ.globals →
      y.set v (ProgramState.globalL.set gl (u σ)) = u (y.set v (ProgramState.globalL.set gl σ))) :
    Stmt.CommutesWith (Stmt.call y p args) u := fun g σ => by
  simp only [Stmt.ewp_call, ha, hg, Procedure.ewp, ProgramDenotation.wp]
  exact SubProbability.expected_congr_satisfies
    (Procedure.satisfies_frame hp K hK (args.get σ) σ.globals)
    fun r hr => by rw [hy r.1 r.2 σ hr]

/-- A statement commutes with the identity update (of `skip`). -/
theorem id_update {s : Stmt} : s.CommutesWith fun σ => σ := fun _ _ => rfl

/-- A statement commuting with two updates commutes with the one after the other (the update of
a sequence of deterministic statements, `Stmt.Det.seq`). -/
theorem comp {s : Stmt} {u₁ u₂ : ProgramState → ProgramState} (h₁ : s.CommutesWith u₁)
    (h₂ : s.CommutesWith u₂) : s.CommutesWith fun σ => u₂ (u₁ σ) := fun g σ => by
  rw [h₂ g (u₁ σ), h₁ (fun τ => g (u₂ τ)) σ]

/-- A call commutes with the update of a deterministic `if` (`Stmt.Det.ite`) if it commutes with
both branches' updates and keeps the condition: what the condition reads is the caller's locals
other than the result, and globals `K` outside the callee's footprint (EC's `swap` of a call past
`if (…) {X <- …}`, `X` outside the callee). -/
theorem call_ite {sig : ProcedureSignature} {y : LValue sig.ret}
    {p : Procedure sig} {args : RValue sig.ParamType}
    {R : Footprint VariableAssignment} (hp : ∀ a, (procedureDenotation p a).inFootprint R)
    {β : Type} (K : Lens β VariableAssignment) (hK : K.footprint ≤ Rᶜ)
    {c : RValue Bool} {u₁ u₂ : ProgramState → ProgramState}
    (h₁ : (Stmt.call y p args).CommutesWith u₁) (h₂ : (Stmt.call y p args).CommutesWith u₂)
    (hc : ∀ v gl σ, K.get gl = K.get σ.globals →
      c.get (y.set v (ProgramState.globalL.set gl σ)) = c.get σ) :
    (Stmt.call y p args).CommutesWith fun σ => if c.get σ then u₁ σ else u₂ σ := fun g σ => by
  have hsame : ∀ (G : ProgramState → ENNReal),
      (Stmt.call y p args).ewp G σ = (Stmt.call y p args).ewp
        (fun τ => if c.get τ = c.get σ then G τ else 0) σ := by
    intro G
    simp only [Stmt.ewp_call, Procedure.ewp, ProgramDenotation.wp]
    exact SubProbability.expected_congr_satisfies
      (Procedure.satisfies_frame hp K hK (args.get σ) σ.globals)
      fun r hr => by simp only [hc r.1 r.2 σ hr, if_true]
  beta_reduce
  cases hcσ : c.get σ
  · rw [show (if false = true then u₁ σ else u₂ σ) = u₂ σ by simp, h₂ g σ, hsame, hsame (fun τ => g (if c.get τ = true then u₁ τ else u₂ τ))]
    congr 1; funext τ
    split_ifs <;> simp_all
  · rw [show (if true = true then u₁ σ else u₂ σ) = u₁ σ by simp, h₁ g σ, hsame, hsame (fun τ => g (if c.get τ = true then u₁ τ else u₂ τ))]
    congr 1; funext τ
    split_ifs <;> simp_all

/-- `call_ite` for a condition that reads no globals (only the caller's locals other than the
result). -/
theorem call_ite_local {sig : ProcedureSignature} {y : LValue sig.ret}
    {p : Procedure sig} {args : RValue sig.ParamType}
    {c : RValue Bool} {u₁ u₂ : ProgramState → ProgramState}
    (h₁ : (Stmt.call y p args).CommutesWith u₁) (h₂ : (Stmt.call y p args).CommutesWith u₂)
    (hc : ∀ v gl σ, c.get (y.set v (ProgramState.globalL.set gl σ)) = c.get σ) :
    (Stmt.call y p args).CommutesWith fun σ => if c.get σ then u₁ σ else u₂ σ := fun g σ => by
  have hsame : ∀ (G : ProgramState → ENNReal),
      (Stmt.call y p args).ewp G σ = (Stmt.call y p args).ewp
        (fun τ => if c.get τ = c.get σ then G τ else 0) σ := by
    intro G
    simp only [Stmt.ewp_call, hc, if_true]
  beta_reduce
  cases hcσ : c.get σ
  · rw [show (if false = true then u₁ σ else u₂ σ) = u₂ σ by simp, h₂ g σ, hsame, hsame (fun τ => g (if c.get τ = true then u₁ τ else u₂ τ))]
    congr 1; funext τ
    split_ifs <;> simp_all
  · rw [show (if true = true then u₁ σ else u₂ σ) = u₁ σ by simp, h₁ g σ, hsame, hsame (fun τ => g (if c.get τ = true then u₁ τ else u₂ τ))]
    congr 1; funext τ
    split_ifs <;> simp_all

end Stmt.CommutesWith

/-! ## Equivalences -/

/-- Fubini for two independent expectations (discrete measures). -/
theorem SubProbability.expected_comm {A : Type*} {B : Type*} (μ : SubProbability A)
    (ν : SubProbability B) (G : A → B → ENNReal) :
    μ.expected (fun a => ν.expected (G a)) = ν.expected (fun b => μ.expected fun a => G a b) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSpace B := ⊤
  exact (lintegral_lintegral_swap_discrete μ.2.2 ν.2.2 G).symm

/-- Statements with the same expectations are equivalent. -/
theorem Stmt.equiv_of_ewp {a b : Stmt} (h : ∀ g σ, a.ewp g σ = b.ewp g σ) :
    StmtWithHoles.Equiv a b := by
  have hden : programDenotation a = programDenotation b := funext fun σ =>
    SubProbability.ext_of_expected fun F => h (fun τ => F ((), τ)) σ
  intro inst sa sb hab
  rw [StmtWithHoles.instantiate_empty, StmtWithHoles.instantiate_empty, hden]
  subst hab
  exact SubProbability.bind_pure _

/-- **Swap a deterministic statement** with one that commutes with its update. -/
theorem Stmt.swap_det {d s : Stmt} {u : ProgramState → ProgramState} (hd : Stmt.Det d u)
    (hs : s.CommutesWith u) : StmtWithHoles.Equiv (.seq d s : Stmt) (.seq s d) :=
  Stmt.equiv_of_ewp fun g σ => by
    have hd' : ∀ g, d.ewp g = fun σ => g (u σ) := fun g => funext fun σ => hd _ σ
    rw [Stmt.ewp_seq, Stmt.ewp_seq, hd', hd']
    exact hs g σ

/-- **Swap a sampling** from a distribution that does not depend on the state with a statement
that commutes with every write to the sampled variable. -/
theorem Stmt.swap_sample {α : Type} {x : LValue α}
    {e : RValue (SubProbability α)} {s : Stmt} (he : ∀ σ τ, e.get σ = e.get τ)
    (hs : ∀ a, s.CommutesWith (x.set a)) :
    StmtWithHoles.Equiv (.seq (.sample x e) s : Stmt) (.seq s (.sample x e)) :=
  Stmt.equiv_of_ewp fun g σ => by
    rw [Stmt.ewp_seq, Stmt.ewp_seq, Stmt.ewp_sample, Stmt.ewp_sample]
    simp only [hs _ g]
    have : (fun τ => (e.get τ).expected fun a => g (x.set a τ))
        = fun τ => (e.get σ).expected fun a => g (x.set a τ) := funext fun τ => by rw [he τ σ]
    rw [this]
    simp only [Stmt.ewp, ProgramDenotation.wp]
    exact (SubProbability.expected_comm _ _ _).symm

/-- **Swap a sampling with a call** whose write-back leaves the distribution unchanged (it reads
only what the call keeps: the caller's locals, say), the call commuting with every write to the
sampled variable.  EC's `swap` of `c <$ dout x` past a call that does not write `x`. -/
theorem Stmt.swap_sample_call {α : Type} {x : LValue α}
    {e : RValue (SubProbability α)} {sig : ProcedureSignature}
    {y : LValue sig.ret} {p : Procedure sig} {args : RValue sig.ParamType}
    (he : ∀ v gl σ, e.get (y.set v (ProgramState.globalL.set gl σ)) = e.get σ)
    (hs : ∀ a, (Stmt.call y p args).CommutesWith (x.set a)) :
    StmtWithHoles.Equiv (.seq (.sample x e) (Stmt.call y p args) : Stmt)
      (.seq (Stmt.call y p args) (.sample x e)) :=
  Stmt.equiv_of_ewp fun g σ => by
    rw [Stmt.ewp_seq, Stmt.ewp_seq, Stmt.ewp_sample, Stmt.ewp_sample]
    simp only [hs _ g]
    simp only [Stmt.ewp_call, he]
    simp only [Procedure.ewp, ProgramDenotation.wp]
    exact (SubProbability.expected_comm _ _ _).symm

/-- **Split a pair assignment** `(x, y) <- e` into `x <- e.1; y <- e.2`, when the second
component does not read `x`. -/
theorem Stmt.split_pair {α β : Type} {x : Lens α ProgramState} {y : Lens β ProgramState}
    [hxy : Lens.Disjoint x y] {e : RValue (α × β)}
    (h2 : ∀ v σ, (e.get (x.set v σ)).2 = (e.get σ).2) :
    StmtWithHoles.Equiv (StmtWithHoles.assign (unsafe_make_lvalue (Lens.pair x y).toSetter) e : Stmt)
      (.seq (StmtWithHoles.assign (unsafe_make_lvalue x.toSetter)
          (unsafe_make_rvalue ⟨fun σ => (e.get σ).1⟩))
        (StmtWithHoles.assign (unsafe_make_lvalue y.toSetter)
          (unsafe_make_rvalue ⟨fun σ => (e.get σ).2⟩))) :=
  Stmt.equiv_of_ewp fun g σ => by
    rw [Stmt.ewp_seq, Stmt.ewp_assign, Stmt.ewp_assign, Stmt.ewp_assign]
    simp only [unsafe_make_rvalue_get, unsafe_make_lvalue_set, h2]
    change g (x.set _ (y.set _ σ)) = _
    rw [hxy.commute]

/-! ## State equations

What the side conditions of `Stmt.CommutesWith` reduce to, after the reads through writes are
simplified: equations between states written in different orders.  `Lens.set_outward X` moves
the writes through `X` outwards past writes through lenses disjoint from it, which normalizes
both sides; resets of other names are passed the same way (`resetSetter_set_intoLocal`). -/

/-- A write through `X` moves out past a write through a disjoint lens. -/
theorem Lens.set_outward {α m : Type*} (X : Lens α m) {β : Type*} (Y : Lens β m)
    [hd : Lens.Disjoint Y X] (w : β) (v : α) (s : m) :
    Y.set w (X.set v s) = X.set v (Y.set w s) :=
  hd.commute s w v

/-- A write to a local variable moves out past a reset of other names. -/
theorem resetSetter_set_intoLocal (S : Set String) (v : VariableName) (hv : v.name ∉ S)
    (u : Unit) (a : v.type) (σ : ProgramState) :
    (resetSetter S).set u ((varLens v).intoLocal.set a σ)
      = (varLens v).intoLocal.set a ((resetSetter S).set u σ) := by
  classical
  obtain ⟨g, l⟩ := σ
  simp only [resetSetter, Lens.intoLocal, Lens.chain, ProgramState.localL, varLens]
  congr 1
  funext w
  by_cases hw : w = v
  · subst hw; simp [hv]
  · simp [Function.update_of_ne hw]

/-- `resetSetter_set_intoLocal` at the spelling a program's local variables carry. -/
theorem resetSetter_set_localVarLens (S : Set String) (n : String) (T : Type) [Nonempty T]
    {key : Nat} (kc : key = VariableName.encode n) (hn : n ∉ S) (u : Unit) (a : T)
    (σ : ProgramState) :
    (resetSetter S).set u ((localVarLens n T kc).set a σ)
      = (localVarLens n T kc).set a ((resetSetter S).set u σ) :=
  resetSetter_set_intoLocal S (@VariableName.mk n T _ key kc) hn u a σ

/-- `resetSetter_set_intoLocal` with the variable name spelled out (as the inliner writes the
variables it makes up): stated for `v`, the slot's type would be the projection `v.type`, which
`simp` cannot match against a concrete type before `v` is known. -/
theorem resetSetter_set_varLens (S : Set String) (n : String) (T : Type) (i : Nonempty T)
    (key : Nat) (kc : key = VariableName.encode n) (hn : n ∉ S) (u : Unit) (a : T)
    (σ : ProgramState) :
    (resetSetter S).set u ((@Lens.intoLocal T (varLens (@VariableName.mk n T i key kc))).set a σ)
      = (@Lens.intoLocal T (varLens (@VariableName.mk n T i key kc))).set a
          ((resetSetter S).set u σ) :=
  resetSetter_set_intoLocal S (@VariableName.mk n T i key kc) hn u a σ

/-- A write to a global moves out past a reset of locals. -/
theorem resetSetter_set_intoGlobal (S : Set String) {a : Type*} (X : Lens a VariableAssignment)
    (u : Unit) (v : a) (σ : ProgramState) :
    (resetSetter S).set u (X.intoGlobal.set v σ) = X.intoGlobal.set v ((resetSetter S).set u σ) :=
  rfl

/-- A reset of locals leaves the globals alone. -/
theorem resetSetter_set_globals (S : Set String) (u : Unit) (σ : ProgramState) :
    ((resetSetter S).set u σ).globals = σ.globals :=
  rfl

/-- Two resets of locals commute (both write the initial values; `simp` orders them). -/
theorem resetSetter_comm (S T : Set String) (u v : Unit) (σ : ProgramState) :
    (resetSetter S).set u ((resetSetter T).set v σ)
      = (resetSetter T).set v ((resetSetter S).set u σ) := by
  simp only [resetSetter]
  congr 1
  funext w
  by_cases h₁ : w.name ∈ S <;> by_cases h₂ : w.name ∈ T <;> simp [h₁, h₂]

/-- A pair of variables is disjoint from what both components are disjoint from. -/
instance Lens.Disjoint.pair_left {a b c m : Type*} {x : Lens a m} {y : Lens b m}
    {z : Lens c m} [Lens.Disjoint x y] [hxz : Lens.Disjoint x z] [hyz : Lens.Disjoint y z] :
    Lens.Disjoint (Lens.pair x y) z where
  commute s v w := by
    change x.set v.1 (y.set v.2 (z.set w s)) = z.set w (x.set v.1 (y.set v.2 s))
    rw [hyz.commute, hxz.commute]

instance Lens.Disjoint.pair_right {a b c m : Type*} {x : Lens a m} {y : Lens b m}
    {z : Lens c m} [Lens.Disjoint x y] [hzx : Lens.Disjoint z x] [hzy : Lens.Disjoint z y] :
    Lens.Disjoint z (Lens.pair x y) where
  commute s v w := by
    change z.set v (x.set w.1 (y.set w.2 s)) = x.set w.1 (y.set w.2 (z.set v s))
    rw [hzx.commute, hzy.commute]

namespace StmtSwap

open Lean Meta Elab Tactic TacticMisc

/-- The lens (into the program state) behind a setter: `Lens.toSetter X`, or an l-value
`liftLens X` (`X` itself for a lens into the program state, `X.intoGlobal` for a global). -/
def lensOfSetter? (x : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let x := (← instantiateMVars x).unwrapUnsafeValue
  if x.isAppOfArity ``Lens.toSetter 3 then return some x.appArg!
  if x.isAppOfArity `GaudisCrypt.liftLens 4 then
    let X := x.appArg!
    let .app (.app (.const ``Lens _) _) M ← whnfR (← inferType X) | return none
    if ← isDefEq M (mkConst ``ProgramState) then return some X
    if ← isDefEq M (mkConst ``VariableAssignment) then
      return some (← mkAppM ``Lens.intoGlobal #[X])
  return none

/-- The names of `discharge`'s rules: reads through writes, and resets. -/
def dischargeDecls : List Name :=
  HoareWp.simpReadsDecls ++
    [``resetSetter_set_varLens, ``resetSetter_set_localVarLens, ``resetSetter_comm,
      ``resetSetter_set_intoGlobal, ``resetSetter_set_globals,
      ``Setter.throwaway, ``Lens.Disjoint.pair_left,
      ``Lens.Disjoint.pair_right]

/-- Prove the side condition `ty` (a state equation, or a getter's independence of a write) by
`simp`: reads through writes (`HoareWp.simpReadsDecls`), writes through `X?` pushed outward,
writes to locals pushed out past resets. -/
def dischargeCore (ty : Lean.Expr) (X? : Option Lean.Expr) : MetaM Lean.Expr :=
    StepProfile.step "swap: discharge" do
  let m ← mkFreshExprMVar ty
  let (hs, g) ← m.mvarId!.intros
  -- the instances under `decide` about the propositions as they stand (`normDecide`), so that
  -- the frame's equations rewrite inside a `decide`
  let g ← try TacticMisc.normDecideGoal g catch _ => pure g
  -- a frame of several variables (`K` their `Lens.pair`): its equation as each one's
  let (hs, g) ← g.withContext do
    let pt ← ProofMemo.simpTheoremsOf [``Lens.pair, ``Prod.mk.injEq]
    let ctxP ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[pt])
      (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simpGoal g ctxP (fvarIdsToSimp := hs)
    let some (_, g) := r | return (hs, g)
    let g ← g.casesAnd
    return ((← g.withContext getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.fvarId, g)
  let mut thms : SimpTheorems := {}
  -- the equations it assumes (a frame's `K.get gl = K.get σ.globals`), rewritten with
  let mut eqs := false
  for h in hs do
    let hty ← g.withContext do instantiateMVars (← h.getType)
    if hty.isAppOfArity ``Eq 3 then
      thms ← g.withContext do thms.add (.fvar h) #[] (mkFVar h)
      eqs := true
  -- (with no such equation, the rules alone: the set built once for the file)
  if eqs then
    for n in dischargeDecls do
      if (← getConstInfo n) matches .thmInfo _ then thms ← thms.addConst n
      else thms ← thms.addDeclToUnfold n
  else
    thms ← ProofMemo.simpTheoremsOf dischargeDecls
  -- (the rules without `Lens.set_outward`, for the last pass: it and `lensWriteNorm` disagree)
  let thms₀ := thms
  if let some X := X? then
    -- `Lens.set_outward X`, the other lens's universe left as a parameter for `simp`
    let .app (.app (.const ``Lens _) α) m ← whnfR (← inferType X)
      | throwError "stmt_swap: not a lens:{indentExpr X}"
    let lα ← getLevel α
    let lm ← getLevel m
    let lvl (l : Level) : MetaM Level := do
      match (← instantiateLevelMVars l).dec with
      | some l' => return l'
      | none => throwError "stmt_swap: unexpected universe {l}"
    let pf := mkAppN (mkConst ``Lens.set_outward [← lvl lα, ← lvl lm, .param `u])
      #[α, m, X]
    thms ← thms.add (.stx (← mkFreshId) .missing) #[`u] pf
  let ctx ← Simp.mkContext (config := { decide := true, failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let procs := #[← Simp.getSimprocs]
  let (r, _) ← simpGoal g ctx procs
  if let some (_, g') := r then
    try g'.refl
    catch _ =>
      -- the default simp set as well
      let ctx' ← Simp.mkContext (config := { decide := true, failIfUnchanged := false })
        (simpTheorems := #[thms, ← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
      let (r', _) ← simpGoal g' ctx' procs
      if let some (_, g'') := r' then
        try g''.refl
        catch _ =>
          -- the update of a deterministic `if` (`Stmt.Det.ite`): by cases on its condition, the
          -- case's equation `c = b` a rewrite rule (reads through writes then settle the other
          -- side's condition)
          -- last: chains of writes in normal form (writes of disjoint lenses in a fixed order)
          let s ← saveState
          let ok ← splitClose g'' thms procs 4
          let ok ← if ok then pure true else do
            s.restore
            let procsNorm := procs.push
              (← ({} : Simp.Simprocs).add ``ECSim.lensWriteNorm (post := true))
            -- by cases on the conditions first (the default set would rewrite them away), else
            -- on the chains of writes alone
            let s' ← saveState
            if ← splitClose g'' thms₀ procsNorm 4 then pure true else do
              s'.restore
              let ctxN ← Simp.mkContext (config := { decide := true, failIfUnchanged := false })
                (simpTheorems := #[thms₀, ← getSimpTheorems])
                (congrTheorems := ← getSimpCongrTheorems)
              let (rN, _) ← simpGoal g'' ctxN procsNorm
              match rN with
              | none => pure true
              | some (_, gN) => try gN.refl; pure true catch _ => pure false
          unless ok do
            -- (printed in its own context: its free variables are the commutation's states)
            let msg ← g''.withContext do
              addMessageContext m!"{indentExpr (← instantiateMVars (← g''.getType))}"
            throwError "stmt_swap: cannot show that the statements commute; left to prove:{msg}"
  instantiateMVars m
where
  /-- Close `g` by splitting its `if`s (up to `fuel` deep), each case simplified with its
  condition's equation added to `thms`. -/
  splitClose (g : MVarId) (thms : SimpTheorems) (procs : Array Simp.Simprocs) :
      Nat → MetaM Bool
    | 0 => pure false
    | fuel + 1 => do
      let some (c₁, c₂) ← splitIfTarget? g | return false
      for c in [c₁, c₂] do
        let ok ← c.mvarId.withContext do
          let hty ← instantiateMVars (← c.fvarId.getType)
          -- `¬ (b = true)` as `b = false`, so that it rewrites
          let (hpf, hty) ← match hty with
            | .app (.const ``Not _) (.app (.app (.app (.const ``Eq _) (.const ``Bool [])) b)
                (.const ``Bool.true [])) =>
              let e ← mkEq b (mkConst ``Bool.false)
              pure (← mkAppM ``eq_false_of_ne_true #[mkFVar c.fvarId], e)
            | _ => pure (mkFVar c.fvarId, hty)
          let thms' ← if hty.isAppOfArity ``Eq 3 then
              thms.add (.stx (← mkFreshId) .missing) #[] hpf
            else pure thms
          let ctx ← Simp.mkContext (config := { decide := true, failIfUnchanged := false })
            (simpTheorems := #[thms', ← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
          let (r, _) ← simpGoal c.mvarId ctx procs
          match r with
          | none => pure true
          | some (_, g') =>
            try g'.refl; pure true
            catch _ => splitClose g' thms' procs fuel
        unless ok do return false
      return true

/-- **`dischargeCore`, each side condition settled once for a file** (`ProofMemo.memo`): a frame
asks whether a write keeps a variable for every variable a condition reads and every write of the
code, at every `conseq`, `while` and `call`.  (With `X?`, `stmt_swap`'s own conditions, as
before.) -/
def discharge (ty : Lean.Expr) (X? : Option Lean.Expr) : MetaM Lean.Expr := do
  if X?.isSome then return ← dischargeCore ty X?
  ProofMemo.memo ProofMemo.dischargeTable ty (fun _ => false) (dischargeCore ty none)
    (perDecl := true)

/-- A proof of `ty` by the rule `lem`: its conclusion unified with `ty`; its premises about
sub-statements (`Stmt.CommutesWith t u`) by `sub`, the others by `discharge`. -/
def applyRule (lem : Name) (ty : Lean.Expr) (X? : Option Lean.Expr)
    (sub : Lean.Expr → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let c ← mkConstWithFreshMVarLevels lem
  let (ms, _, concl) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq concl ty do throwError "stmt_swap: `{lem}` does not apply to{indentExpr ty}"
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    let pf ← if t.isAppOfArity ``Stmt.CommutesWith 2 then sub (t.getArg! 0) (t.getArg! 1)
      else discharge t X?
    unless ← isDefEq m pf do throwError "stmt_swap: cannot use the proof of{indentExpr t}"
  instantiateMVars (mkAppN c ms)

/-- `∀ a, (procedureDenotation p a).inFootprint ?R` for the callee `p`: `M`'s footprint for the
procedure of a module `M` (`Module.Proc.inFootprint_fvP`), or a hypothesis. -/
def calleeFootprint (ty : Lean.Expr) : MetaM Lean.Expr := do
  let .forallE n dom body bi := ty | throwError "stmt_swap: not a footprint premise:{indentExpr ty}"
  let some pf ← withLocalDecl n bi dom fun a => do
      let body := body.instantiate1 a
      let_expr ProgramDenotation.inFootprint _ _ den _ := body | return none
      unless den.isAppOfArity ``procedureDenotation 3 do return none
      let p ← whnfR (den.getArg! 1)
      unless p.isAppOfArity ``Module.Proc.procedure 2 do return none
      let pf ← mkAppM ``Module.Proc.inFootprint_fvP #[p.getArg! 1, a]
      unless ← isDefEq body (← inferType pf) do return none
      return some (← mkLambdaFVars #[a] pf)
    | do
      for h in ← getLCtx do
        if h.isImplementationDetail then continue
        if ← isDefEq h.type ty then return h.toExpr
      throwError "stmt_swap: no footprint for the callee in{indentExpr ty}"
  return pf

/-- A proof that the call `s` commutes with the update `u` of the assignment `X <- e` to the
global variable `X`, `X` outside the callee's footprint (`Stmt.CommutesWith.call_assign_global`;
the disjointness by `fp_disjoint`, from the restriction hypotheses in context). -/
def callGlobal (s u X e : Lean.Expr) : MetaM Lean.Expr := do
  let c ← mkAppOptM ``Stmt.CommutesWith.call_assign_global #[none, some X, some e]
  let (ms, _, concl) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq concl (← mkAppM ``Stmt.CommutesWith #[s, u]) do
    throwError "stmt_swap: `call_assign_global` does not apply to{indentExpr s}"
  let X? := some (← mkAppM ``Lens.intoGlobal #[X])
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    -- data (the callee's footprint `R`) is fixed by the premise about the callee
    unless ← isProp t do continue
    let isFootprint ← forallTelescope t fun _ b => pure (b.isAppOf ``ProgramDenotation.inFootprint)
    let pf ← if isFootprint then calleeFootprint t
      else if t.isAppOfArity ``LE.le 4 then do
        let g ← mkFreshExprSyntheticOpaqueMVar t
        let hook ← FootprintSolver.defaultBoundHook.get
        try FootprintSolver.solveMemo ProofMemo.disjointTable g.mvarId! hook
        catch err => throwError "stmt_swap: cannot show that{indentExpr X}\nlies outside the \
          callee's footprint: {err.toMessageData}"
        instantiateMVars g
      else discharge t X?
    unless ← isDefEq m pf do throwError "stmt_swap: cannot use the proof of{indentExpr t}"
  instantiateMVars (mkAppN c ms)

/-- The global variables the getter `e` reads (closed applications of `global_var`s), as one
lens: their `Lens.pair` (the disjointness instances synthesized); `none` if it reads none. -/
def globalsLensIn? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let env ← getEnv
  let xs ← IO.mkRef (#[] : Array Lean.Expr)
  Meta.forEachExpr (← instantiateMVars e) fun x => do
    if x.hasLooseBVars then return
    let some c := x.getAppFn.constName? | return
    -- a `global_var`, or a clone's alias of one (`Handle.FRO.m`), kept as written
    let isVar ← if env.contains (c ++ `key_eq) then pure true else do
      let some c' := (← whnfR x).getAppFn.constName? | pure false
      pure (c' != c && env.contains (c' ++ `key_eq))
    unless isVar do return
    unless (← whnfR (← inferType x)).isAppOf ``Lens do return
    unless (← xs.get).contains x do xs.modify (·.push x)
  let xs ← xs.get
  let some last := xs.back? | return none
  let pair (a b : Lean.Expr) : MetaM Lean.Expr := do
    let p ← mkAppM ``Lens.pair #[a, b]
    let .forallE _ d _ _ ← whnf (← inferType p) | return p
    return mkApp p (← synthInstance d)
  some <$> xs.pop.foldrM pair last

/-- `callGlobal` with the frame of what the value reads (`Stmt.CommutesWith.call_assign_global_frame`:
`K` the globals `e` reads, outside the callee's footprint). -/
def callGlobalFrame (s u X e K : Lean.Expr) : MetaM Lean.Expr := do
  let c ← mkAppOptM ``Stmt.CommutesWith.call_assign_global_frame #[none, some X, some e]
  let cTy ← inferType c
  let (ms, _, concl) ← forallMetaTelescope cTy
  let some iK := cTy.getForallBinderNames.findIdx? (· == `K)
    | throwError "stmt_swap: `call_assign_global_frame` has no `K`"
  unless ← isDefEq ms[iK]! K do throwError "stmt_swap: the frame{indentExpr K}"
  unless ← isDefEq concl (← mkAppM ``Stmt.CommutesWith #[s, u]) do
    throwError "stmt_swap: `call_assign_global_frame` does not apply to{indentExpr s}"
  let X? := some (← mkAppM ``Lens.intoGlobal #[X])
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    unless ← isProp t do continue
    let isFootprint ← forallTelescope t fun _ b => pure (b.isAppOf ``ProgramDenotation.inFootprint)
    let pf ← if isFootprint then calleeFootprint t
      else if t.isAppOfArity ``LE.le 4 then do
        let g ← mkFreshExprSyntheticOpaqueMVar t
        let hook ← FootprintSolver.defaultBoundHook.get
        try FootprintSolver.solveMemo ProofMemo.disjointTable g.mvarId! hook
        catch err => throwError "stmt_swap: cannot show that{indentExpr t}\n: {err.toMessageData}"
        instantiateMVars g
      else discharge t X?
    unless ← isDefEq m pf do throwError "stmt_swap: cannot use the proof of{indentExpr t}"
  instantiateMVars (mkAppN c ms)

/-- `callGlobalFrame` where the callee reads `K` and does not write it
(`Stmt.CommutesWith.call_assign_global_keeps`): `K` kept by each write of the callee's code
(`writesKeepSplit`, each leaf by `discharge`). -/
def callGlobalKeeps (s u X e K : Lean.Expr) : MetaM Lean.Expr := do
  let c ← mkAppOptM ``Stmt.CommutesWith.call_assign_global_keeps #[none, some X, some e]
  let cTy ← inferType c
  let (ms, _, concl) ← forallMetaTelescope cTy
  let some iK := cTy.getForallBinderNames.findIdx? (· == `K)
    | throwError "stmt_swap: `call_assign_global_keeps` has no `K`"
  unless ← isDefEq ms[iK]! K do throwError "stmt_swap: the frame{indentExpr K}"
  unless ← isDefEq concl (← mkAppM ``Stmt.CommutesWith #[s, u]) do
    throwError "stmt_swap: `call_assign_global_keeps` does not apply to{indentExpr s}"
  let X? := some (← mkAppM ``Lens.intoGlobal #[X])
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType m)
    unless ← isProp t do continue
    let isFootprint ← forallTelescope t fun _ b => pure (b.isAppOf ``ProgramDenotation.inFootprint)
    let pf ← if isFootprint then calleeFootprint t
      else if t.isAppOfArity ``LE.le 4 then do
        let g ← mkFreshExprSyntheticOpaqueMVar t
        let hook ← FootprintSolver.defaultBoundHook.get
        try FootprintSolver.solveMemo ProofMemo.disjointTable g.mvarId! hook
        catch err => throwError "stmt_swap: cannot show that{indentExpr t}\n: {err.toMessageData}"
        instantiateMVars g
      else if t.isAppOf ``StmtWithHoles.WritesKeep then do
        let g ← mkFreshExprSyntheticOpaqueMVar t
        let leaves ← try writesKeepSplit g.mvarId!
          catch err => throwError "stmt_swap: the callee's writes: {err.toMessageData}"
        for l in leaves do
          let lt ← instantiateMVars (← l.getType)
          let lp ← try discharge lt none
            catch err => throwError "stmt_swap: the callee writes what the moved value reads:\
              {indentExpr lt}\n{err.toMessageData}"
          l.assign lp
        instantiateMVars g
      else discharge t X?
    unless ← isDefEq m pf do throwError "stmt_swap: cannot use the proof of{indentExpr t}"
  instantiateMVars (mkAppN c ms)

/-- A global variable that the getter `e` reads, if any: the first closed application of a
`global_var` or `module_var` (a constant with its key theorem `x.key_eq`), or of a clone's alias
of one (`Handle.FRO.m`, kept as written), outermost first (the variable applied to all its
arguments). -/
def globalLensIn? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let env ← getEnv
  let found ← IO.mkRef (none : Option Lean.Expr)
  Meta.forEachExpr e fun x => do
    if (← found.get).isSome || x.hasLooseBVars then return
    let some c := x.getAppFn.constName? | return
    let isVar ← if env.contains (c ++ `key_eq) then pure true
      else if (← getReducibilityStatus c) != .reducible then pure false
      else pure <| match (← whnfR x).getAppFn.constName? with
        | some c' => c' != c && env.contains (c' ++ `key_eq)
        | none => false
    if isVar then found.set (some x)
  found.get

mutual

/-- A proof that the statement `s` commutes with the update `u` (`Stmt.CommutesWith s u`), built
from its syntax; `X?` is the lens `u` writes through, if any, and `e?` the value written, if `u`
is an assignment's update; `d?` the deterministic statement whose update `u` is (`detOf?`), taken
apart where a call meets it (`callDet`). -/
partial def commutesOf (s u : Lean.Expr) (X? : Option Lean.Expr) (e? : Option Lean.Expr := none)
    (d? : Option Lean.Expr := none) : MetaM Lean.Expr := do
  let s ← openStmt (stripLets (← instantiateMVars s))
  let ty ← mkAppM ``Stmt.CommutesWith #[s, u]
  let some h := s.getAppFn.constName? | throwError "stmt_swap: not a statement:{indentExpr s}"
  let lem ← match h with
    | ``StmtWithHoles.skip => pure ``Stmt.CommutesWith.«skip»
    | ``StmtWithHoles.seq => pure ``Stmt.CommutesWith.seq
    | ``StmtWithHoles.sample => pure ``Stmt.CommutesWith.sample
    | ``StmtWithHoles.assign => pure ``Stmt.CommutesWith.assign
    | ``StmtWithHoles.ifThenElse => pure ``Stmt.CommutesWith.ite
    | ``StmtWithHoles.while => pure ``Stmt.CommutesWith.«while»
    | ``StmtWithHoles.call | ``Stmt.call | ``StmtWithHoles.call' =>
        -- a call commutes with an update of the caller's locals; with an assignment to a global
        -- variable, if the variable lies outside the callee's footprint
        let st ← saveState
        try return ← applyRule ``Stmt.CommutesWith.«call» ty X? fun t u' => commutesOf t u' X? e? d?
        catch err =>
          st.restore
          -- the update of a deterministic statement other than one assignment: by its parts
          if let some d := d? then
            let d' ← openStmt (stripLets (← instantiateMVars d))
            unless d'.isAppOf ``StmtWithHoles.assign do
              let st₀ ← saveState
              try return ← callDet s d'
              catch err₀ =>
                st₀.restore
                throwError "{err.toMessageData}\n(by the parts of{indentExpr d'}\n: \
                  {err₀.toMessageData})"
          let (some X, some e) := (X?, e?) | throw err
          if X.isAppOf ``Lens.intoGlobal then
            let st₁ ← saveState
            try return ← callGlobal s u X.appArg! e
            catch err₁ =>
              -- the value reads globals: their frame (outside the callee too)
              st₁.restore
              let some K ← globalsLensIn? (← instantiateMVars e) | throw err₁
              try return ← callGlobalFrame s u X.appArg! e K
              catch err₂ =>
                st₁.restore
                -- the callee reads them too, and writes none (EC's read and write sets)
                try return ← callGlobalKeeps s u X.appArg! e K
                catch err₃ =>
                  st₁.restore
                  throwError "{err₁.toMessageData}\n(with the frame of what the value reads: \
                    {err₂.toMessageData})\n(the callee writing none of it: \
                    {err₃.toMessageData})"
          -- an assignment to a local whose value reads one global, outside the callee's footprint
          let some K ← globalLensIn? (← instantiateMVars e)
            | throwError "{err.toMessageData}\n(no global read in{indentExpr e})"
          let c ← mkConstWithFreshMVarLevels ``Stmt.CommutesWith.call_frame
          let ty' ← inferType c
          let st' ← saveState
          try
            let (ms, _, concl) ← forallMetaTelescope ty'
            let some iK := ty'.getForallBinderNames.findIdx? (· == `K)
              | throwError "stmt_swap: `call_frame` has no `K`"
            unless ← isDefEq ms[iK]! K do throwError "stmt_swap: the frame{indentExpr K}"
            unless ← isDefEq concl ty do throwError "stmt_swap: `call_frame` does not apply"
            for mv in ms do
              if ← mv.mvarId!.isAssigned then continue
              let t ← instantiateMVars (← inferType mv)
              -- data (the footprint `R`, …) is found by unification with the premises
              unless ← isProp t do continue
              let isFp ← forallTelescope t fun _ b =>
                pure (b.isAppOf ``ProgramDenotation.inFootprint)
              let pf ← if isFp then calleeFootprint t
                else if t.isAppOfArity ``LE.le 4 then do
                  let gm ← mkFreshExprSyntheticOpaqueMVar t
                  FootprintSolver.solveMemo ProofMemo.disjointTable gm.mvarId!
                    (← FootprintSolver.defaultBoundHook.get)
                  instantiateMVars gm
                -- (the assigned local pushed outward past the result's and the globals' writes)
                else discharge t X?
              unless ← isDefEq mv pf do throwError "stmt_swap: cannot use the proof of{indentExpr t}"
            return ← instantiateMVars (mkAppN c ms)
          catch e₂ =>
            st'.restore
            throwError "{err.toMessageData}\n(with the callee's frame: {e₂.toMessageData})"
    | _ => throwError "stmt_swap: no commutation rule for{indentExpr s}"
  applyRule lem ty X? fun t u' => commutesOf t u' X? e? d?

/-- A proof that the call `s` commutes with the update of the deterministic statement `d`, by
`d`'s parts: an assignment as `commutesOf` does, a sequence by `Stmt.CommutesWith.comp`, a
conditional by `Stmt.CommutesWith.call_ite` (its condition kept by the call: the globals it reads
outside the callee's footprint) or `call_ite_local`, `skip` by `id_update`. -/
partial def callDet (s d : Lean.Expr) : MetaM Lean.Expr := do
  let d ← openStmt (stripLets (← instantiateMVars d))
  let some (u, _) ← detOf? d | throwError "stmt_swap: not deterministic:{indentExpr d}"
  if d.isAppOf ``StmtWithHoles.skip then
    return ← mkAppOptM ``Stmt.CommutesWith.id_update #[some s]
  if d.isAppOf ``StmtWithHoles.assign then
    return ← commutesOf s u (← lensOfSetter? (d.getArg! 2)) (some d.appArg!)
  if d.isAppOfArity ``StmtWithHoles.seq 3 then
    return ← mkAppM ``Stmt.CommutesWith.comp
      #[← callDet s (d.getArg! 1), ← callDet s (d.getArg! 2)]
  unless d.isAppOf ``StmtWithHoles.ifThenElse do
    throwError "stmt_swap: no rule for a call against{indentExpr d}"
  let n := d.getAppNumArgs
  let (c, t, e) := (d.getArg! (n - 3), d.getArg! (n - 2), d.getArg! (n - 1))
  let h₁ ← callDet s t
  let h₂ ← callDet s e
  let K? ← globalsLensIn? (← instantiateMVars c)
  let lem := if K?.isSome then ``Stmt.CommutesWith.call_ite else ``Stmt.CommutesWith.call_ite_local
  let cst ← mkConstWithFreshMVarLevels lem
  let cTy ← inferType cst
  let (ms, _, concl) ← forallMetaTelescope cTy
  let names := cTy.getForallBinderNames
  let idx (nm : Name) : MetaM Nat := do
    let some i := names.findIdx? (· == nm) | throwError "stmt_swap: `{lem}` has no `{nm}`"
    return i
  if let some K := K? then
    unless ← isDefEq ms[← idx `K]! K do throwError "stmt_swap: the frame{indentExpr K}"
  unless ← isDefEq ms[← idx `c]! c do throwError "stmt_swap: the condition{indentExpr c}"
  unless ← isDefEq ms[← idx `h₁]! h₁ do throwError "stmt_swap: the `then` branch's update"
  unless ← isDefEq ms[← idx `h₂]! h₂ do throwError "stmt_swap: the `else` branch's update"
  unless ← isDefEq concl (← mkAppM ``Stmt.CommutesWith #[s, u]) do
    throwError "stmt_swap: `{lem}` does not apply to{indentExpr s}"
  for mv in ms do
    if ← mv.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType mv)
    unless ← isProp ty do continue
    let isFp ← forallTelescope ty fun _ b => pure (b.isAppOf ``ProgramDenotation.inFootprint)
    let pf ← if isFp then calleeFootprint ty
      else if ty.isAppOfArity ``LE.le 4 then do
        let gm ← mkFreshExprSyntheticOpaqueMVar ty
        let hook ← FootprintSolver.defaultBoundHook.get
        try FootprintSolver.solveMemo ProofMemo.disjointTable gm.mvarId! hook
        catch err => throwError "stmt_swap: cannot show that{indentExpr ty}\n: {err.toMessageData}"
        instantiateMVars gm
      else discharge ty none
    unless ← isDefEq mv pf do throwError "stmt_swap: cannot use the proof of{indentExpr ty}"
  instantiateMVars (mkAppN cst ms)

end

/-- The sampling `x <$ e` in `s`, if `s` is one. -/
def sample? (s : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let s ← openStmt (stripLets (← instantiateMVars s))
  unless s.isAppOf ``StmtWithHoles.sample do return none
  return some (s.getArg! (s.getAppNumArgs - 2), s.appArg!)

/-- A proof of `(a; b).Equiv (b; a)`: one of them deterministic and the other commuting with its
update, or one of them a sampling from a constant distribution and the other commuting with
writes to its variable. -/
def swapPairBasic (a b : Lean.Expr) : MetaM Lean.Expr := do
  let detSwap (d s : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some (u, hd) ← detOf? d | return none
    let d' ← openStmt (stripLets d)
    let X? ← if d'.isAppOf ``StmtWithHoles.assign then lensOfSetter? (d'.getArg! 2)
      else pure none
    let e? := if d'.isAppOf ``StmtWithHoles.assign then some d'.appArg! else none
    some <$> mkAppM ``Stmt.swap_det #[hd, ← commutesOf s u X? e? (some d')]
  let sampleSwap (smp s : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some (x, e) ← sample? smp | return none
    let X? ← lensOfSetter? x
    let heTy ← withLocalDeclD `σ (mkConst ``ProgramState) fun σ =>
      withLocalDeclD `τ (mkConst ``ProgramState) fun τ => do
        mkForallFVars #[σ, τ]
          (← mkEq (← mkAppM ``RValue.get #[e, σ]) (← mkAppM ``RValue.get #[e, τ]))
    let .forallE _ α _ _ ← whnf (← inferType (← mkAppM ``LValue.set #[x])) | failure
    let hs ← withLocalDeclD `a α fun av => do
      -- a sampling into a global variable, past a call: the write of the sampled value is the
      -- assignment of a constant (`callGlobal`: the variable outside the callee's footprint)
      let e? ← (do
        match X? with
        | some X =>
          if X.isAppOf ``Lens.intoGlobal then
            return some (← mkAppM ``unsafe_make_rvalue #[← mkAppM ``Getter.mk
              #[Lean.Expr.lam `σ (mkConst ``ProgramState) av .default]])
          else return none
        | none => return none : MetaM (Option Lean.Expr))
      mkLambdaFVars #[av] (← commutesOf s (← mkAppM ``LValue.set #[x, av]) X? e?)
    -- a distribution constant up to reducible unfolding (a clone's `op dout _ <- bdistr`: the
    -- sampling `r <$ dout x` does not read `x`), by `rfl`
    let constRefl? ← withLocalDeclD `σ (mkConst ``ProgramState) fun σ =>
      withLocalDeclD `τ (mkConst ``ProgramState) fun τ => do
        let a ← mkAppM ``RValue.get #[e, σ]
        let b ← mkAppM ``RValue.get #[e, τ]
        let st ← saveState
        if ← withReducible (isDefEq (← stripUnsafeValues a) (← stripUnsafeValues b)) then
          return some (← mkLambdaFVars #[σ, τ]
            (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b)))
        st.restore; return none
    if let some he := constRefl? then
      return some (← mkAppM ``Stmt.swap_sample #[he, hs])
    let st ← saveState
    try
      let he ← mkExpectedTypeHint (← discharge (← stripUnsafeValues heTy) none) heTy
      return some (← mkAppM ``Stmt.swap_sample #[he, hs])
    catch _ =>
      st.restore
      -- a call: the distribution only has to survive the call's write-back
      let s' ← openStmt (stripLets (← instantiateMVars s))
      unless s'.isAppOf ``StmtWithHoles.call || s'.isAppOf ``Stmt.call do
        throwError "stmt_swap: the distribution of{indentExpr smp}\ndepends on the state"
      let n := s'.getAppNumArgs
      let y := s'.getArg! (n - 3)
      let .forallE _ β _ _ ← whnf (← inferType (← mkAppM ``LValue.set #[y])) | failure
      let heTy ← withLocalDeclD `v β fun v =>
        withLocalDeclD `gl (mkConst ``VariableAssignment) fun gl =>
          withLocalDeclD `σ (mkConst ``ProgramState) fun σ => do
            let gset ← mkAppM ``Lens.toSetter #[mkConst ``ProgramState.globalL]
            let st' ← mkAppM ``LValue.set #[y, v, ← mkAppM ``Setter.set #[gset, gl, σ]]
            mkForallFVars #[v, gl, σ]
              (← mkEq (← mkAppM ``RValue.get #[e, st']) (← mkAppM ``RValue.get #[e, σ]))
      let he ← try mkExpectedTypeHint (← discharge (← stripUnsafeValues heTy) none) heTy
        catch _ => throwError "stmt_swap: the distribution of{indentExpr smp}\ndepends on what \
          the call{indentExpr s}\nwrites"
      let xTy ← whnf (← inferType x)
      let pf ← mkAppOptM ``Stmt.swap_sample_call #[some (xTy.getArg! 0), some x, some e,
        some (s'.getArg! (n - 4)), some y, some (s'.getArg! (n - 2)), some s'.appArg!, some he,
        some hs]
      let pf ← instantiateMVars pf
      if pf.hasExprMVar then throwError "stmt_swap: unassigned metavariables in{indentExpr pf}"
      return some pf
  let symm (p : Lean.Expr) : MetaM Lean.Expr := mkAppM ``StmtWithHoles.Equiv.symm #[p]
  let attempts : List (MetaM (Option Lean.Expr)) :=
    [detSwap a b, (do return (← (← detSwap b a).mapM symm)),
     sampleSwap a b, (do return (← (← sampleSwap b a).mapM symm))]
  let mut err : Option MessageData := none
  for t in attempts do
    let st ← saveState
    try
      if let some p ← t then return p
    catch e =>
      st.restore
      if err.isNone then err := some e.toMessageData
  throwError "stmt_swap: cannot swap{indentExpr a}\nwith{indentExpr b}\n{err.getD m!"(neither \
    is deterministic or a sampling)"}"

/-- Further rules for `(a; b).Equiv (b; a)`, tried where `swapPairBasic` has none: two
probabilistic statements (`Logic/StmtSwapCall.lean`, which needs the frames of
`Logic/ECConseqFrame.lean`). -/
initialize swapPairHook : IO.Ref (Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr)) ←
  IO.mkRef fun _ _ => pure none

/-- A proof of `(a; b).Equiv (b; a)`: `swapPairBasic`, else the rules of `swapPairHook`. -/
def swapPair (a b : Lean.Expr) : MetaM Lean.Expr := StepProfile.step "swap: pair" do
  let st ← saveState
  try swapPairBasic a b
  catch e =>
    st.restore
    -- (the further rules' own reason, when they have one, after the basic rules')
    let r? ← try (← swapPairHook.get) a b
      catch e' => st.restore; throwError "{e.toMessageData}\n{e'.toMessageData}"
    match r? with
    | some pf => return pf
    | none => st.restore; throw e

/-- Swap the statements at positions `p` and `p + 1` (from 0) of the right-nested sequence `s`;
the result and the proof of `s.Equiv result`. -/
partial def swapAt (p : Nat) (s₀ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let s ← openStmt s₀
  if let .letE n ty val body _ := s then
    return ← withLetDecl n ty val fun fv => do
      let (r, pr) ← swapAt p (body.instantiate1 fv)
      return (← mkLetFVars #[fv] r (usedLetOnly := false),
              ← mkLetFVars #[fv] pr (usedLetOnly := false))
  unless s.isAppOfArity ``StmtWithHoles.seq 3 do
    throwError "stmt_swap: no statement at position {p + 1}"
  let a := s.getArg! 1
  let rest ← openStmt (s.getArg! 2)
  if p > 0 then
    let (rest', pr) ← swapAt (p - 1) rest
    return (← mkAppM ``StmtWithHoles.seq #[a, rest'],
            ← mkAppM ``StmtWithHoles.EquivInLens.seq #[← mkEquivRefl a, pr])
  if rest.isAppOfArity ``StmtWithHoles.seq 3 then
    let b := rest.getArg! 1
    let r := rest.getArg! 2
    let hab ← swapPair a b
    let p1 ← mkAppM ``StmtWithHoles.Equiv.symm
      #[← mkAppM ``StmtWithHoles.Equiv.seq_assoc #[a, b, r]]
    let p2 ← mkAppM ``StmtWithHoles.EquivInLens.seq #[hab, ← mkEquivRefl r]
    let p3 ← mkAppM ``StmtWithHoles.Equiv.seq_assoc #[b, a, r]
    let pr ← mkAppM ``StmtWithHoles.Equiv.trans
      #[p1, ← mkAppM ``StmtWithHoles.Equiv.trans #[p2, p3]]
    return (← mkAppM ``StmtWithHoles.seq #[b, ← mkAppM ``StmtWithHoles.seq #[a, r]], pr)
  return (← mkAppM ``StmtWithHoles.seq #[rest, a], ← swapPair a rest)

/-- Move the statement at position `p` by `k` positions (later for `k > 0`), one swap at a time. -/
def moveStmt (p : Nat) (k : Int) (s : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) :=
    StepProfile.step "swap: move" do
  let mut cur := s
  let mut pr ← mkEquivRefl s
  let mut pos := p
  for _ in [0:k.natAbs] do
    let at_ := if k > 0 then pos else pos - 1
    if k < 0 && pos == 0 then throwError "stmt_swap: cannot move the first statement earlier"
    let (s', p') ← swapAt at_ cur
    pr ← mkAppM ``StmtWithHoles.Equiv.trans #[pr, p']
    cur := s'
    pos := if k > 0 then pos + 1 else pos - 1
  return (cur, pr)

/-- `stmt_swap n k`: move the statement at position `n` (from 1, EC's) by `k` positions — later for
`k > 0`, earlier for `-k` (EC's `swap`).  Each step exchanges two neighbours, one deterministic
and the other commuting with its update, or one a sampling from a constant distribution and the
other commuting with the writes to its variable; the commutation is shown by `simp`.  Any
registered judgment; on a relational one, `stmt_swap{i} n k` on side `i`.  Positions are EC's
(the resets inlining leaves are not counted, and move with the statement after them). -/
syntax "stmt_swap" (Judgment.judgmentSide)? ppSpace num ppSpace ("-")? num : tactic

/-- **`stmt_swap_raw n k`**: `stmt_swap n k` in *our* positions (from 1, every statement counted,
the resets inlining leaves included).  For the older ports, written against our positions; EC-form
proofs use `stmt_swap n k` (EC's positions). -/
syntax "stmt_swap_raw" (Judgment.judgmentSide)? ppSpace num ppSpace ("-")? num : tactic

elab_rules : tactic
  | `(tactic| stmt_swap_raw $[$s]? $n:num $[-%$neg]? $k:num) => do
    let k : Int := if neg.isSome then -(k.getNat : Int) else k.getNat
    if n.getNat == 0 then throwError "stmt_swap_raw: positions count from 1"
    liftMetaTactic1 fun g => some <$>
      Judgment.onStmt (moveStmt (n.getNat - 1) k) g (Judgment.sideOf? s)

/-- `stmt_swap [a..b] k` (EC's `swap [a..b] k`): move the block of statements `a` to `b` by `k`
positions, in EC's positions (from 1, the resets inlining leaves not counted: each moves with
the statement after it), one of our statements at a time (`moveStmt`). -/
syntax "stmt_swap" (Judgment.judgmentSide)? " [" num ".." num "] " ("-")? num : tactic

/-- EC's statements of side `side?` as groups of ours (`ecGroups`). -/
def ecGroupsOf (g : MVarId) (side? : Option Nat) : MetaM (Array Nat) := g.withContext do
  let (d, ty) ← Judgment.descOf g side?
  return TacticMisc.ecGroups (← TacticMisc.spineResets (ty.getArg! d.stmtArg))

/-- EC's `swap [a..b] k` on side `side?`: see `stmt_swap [a..b] k`. -/
def swapBlock (a b : Nat) (k : Int) (side? : Option Nat) : TacticM Unit := do
  let gs ← ecGroupsOf (← getMainGoal) side?
  unless 1 ≤ a && a ≤ b && b ≤ gs.size do
    throwError "stmt_swap: the block [{a}..{b}] is not in the {gs.size} statements"
  -- our positions (from 0): the block's, and the distance in ours of `k` of EC's
  let start := (gs.extract 0 (a - 1)).foldl (· + ·) 0
  let stop := start + (gs.extract (a - 1) b).foldl (· + ·) 0
  let dist : Int ← if k > 0 then do
      unless b + k.toNat ≤ gs.size do throwError "stmt_swap: moved past the end"
      pure (Int.ofNat ((gs.extract b (b + k.toNat)).foldl (· + ·) 0))
    else do
      unless k.natAbs < a do throwError "stmt_swap: moved before the start"
      pure (-Int.ofNat ((gs.extract (a - 1 - k.natAbs) (a - 1)).foldl (· + ·) 0))
  -- moving earlier past resets (the callee's locals, `reset_vars`, EC has none): the resets in
  -- the region jumped over go to its front first (they commute with what does not touch the
  -- callee's locals), and the block lands after them — a reset of a variable the block writes
  -- would otherwise clear it
  let dist ← if k > 0 then pure dist else do
    let rs ← (← getMainGoal).withContext do
      let (d, ty) ← Judgment.descOf (← getMainGoal) side?
      pure (TacticMisc.spineResets (ty.getArg! d.stmtArg))
    let rs := (← rs).toArray
    let rStart := (Int.toNat (Int.ofNat start + dist))
    let resetsIn := (List.range (start - rStart)).filter fun i => rs[rStart + i]?.getD false
    let mut moved := 0
    for i in resetsIn do
      let pos := rStart + i
      let target := rStart + moved
      if pos > target then
        liftMetaTactic1 fun g => some <$>
          Judgment.onStmt (moveStmt pos (-(Int.ofNat (pos - target)))) g side?
      moved := moved + 1
    pure (dist + Int.ofNat moved)
  let order := if k > 0 then (List.range (stop - start)).reverse.map (· + start)
    else (List.range (stop - start)).map (· + start)
  for n in order do
    liftMetaTactic1 fun g => some <$> Judgment.onStmt (moveStmt n dist) g side?

elab_rules : tactic
  | `(tactic| stmt_swap $[$s]? [$a:num .. $b:num] $[-%$neg]? $k:num) => do
    let k : Int := if neg.isSome then -(k.getNat : Int) else k.getNat
    swapBlock a.getNat b.getNat k (Judgment.sideOf? s)

-- `stmt_swap n k` (declared above): EC's `swap n k`, the block `[n..n]` (EC's positions: the
-- resets inlining leaves move with the statement after them and are not counted)
elab_rules : tactic
  | `(tactic| stmt_swap $[$s]? $n:num $[-%$neg]? $k:num) => do
    let k : Int := if neg.isSome then -(k.getNat : Int) else k.getNat
    if n.getNat == 0 then throwError "stmt_swap: EC's positions count from 1"
    swapBlock n.getNat n.getNat k (Judgment.sideOf? s)

/-- **EC's `swap k`** (no position): the first statement `k` positions later, or with `-k` the
last one `k` positions earlier (EC's statements: the resets inlining leaves move with the
statement after them).  On a relational judgment both sides, or with `stmt_swap{i} k` side `i`. -/
syntax "stmt_swap" (Judgment.judgmentSide)? ppSpace ("-")? num : tactic

elab_rules : tactic
  | `(tactic| stmt_swap $[$s]? $[-%$neg]? $k:num) => do
    let k : Int := if neg.isSome then -(k.getNat : Int) else k.getNat
    let sides : List (Option Nat) ← match Judgment.sideOf? s with
      | some i => pure [some i]
      | none =>
        if (← instantiateMVars (← (← getMainGoal).getType)).isAppOf ``prhlStmt then
          pure [some 1, some 2]
        else pure [none]
    for side? in sides do
      if k > 0 then swapBlock 1 1 k side?
      else
        let n := (← ecGroupsOf (← getMainGoal) side?).size
        swapBlock n n k side?

/-- Split the pair assignment at position `p` into one assignment per component, recursively
for nested pairs (`Stmt.split_pair`). -/
partial def splitPairAt (p : Nat) (s₀ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let s ← openStmt s₀
  if let .letE n ty val body _ := s then
    return ← withLetDecl n ty val fun fv => do
      let (r, pr) ← splitPairAt p (body.instantiate1 fv)
      return (← mkLetFVars #[fv] r (usedLetOnly := false),
              ← mkLetFVars #[fv] pr (usedLetOnly := false))
  let (a, rest?) := if s.isAppOfArity ``StmtWithHoles.seq 3 then
      (s.getArg! 1, some (s.getArg! 2))
    else (s, none)
  if p > 0 then
    let some rest := rest? | throwError "stmt_split_pair: no statement at position {p}"
    let (rest', pr) ← splitPairAt (p - 1) rest
    return (← mkAppM ``StmtWithHoles.seq #[a, rest'],
            ← mkAppM ``StmtWithHoles.EquivInLens.seq #[← mkEquivRefl a, pr])
  let (a', pa) ← splitPair a
  match rest? with
  | none => return (a', pa)
  | some rest =>
    return (← mkAppM ``StmtWithHoles.seq #[a', rest],
            ← mkAppM ``StmtWithHoles.EquivInLens.seq #[pa, ← mkEquivRefl rest])
where
  /-- `(x, y) <- e` ↦ `x <- e.1; y <- e.2`, the second split further if it is a pair. -/
  splitPair (a₀ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let a ← openStmt (stripLets (← instantiateMVars a₀))
    unless a.isAppOf ``StmtWithHoles.assign do
      throwError "stmt_split_pair: not an assignment:{indentExpr a}"
    let some L ← lensOfSetter? (a.getArg! 2)
      | throwError "stmt_split_pair: not an assignment to variables:{indentExpr a}"
    unless L.isAppOfArity ``Lens.pair 6 do
      throwError "stmt_split_pair: not a tuple assignment:{indentExpr a}"
    let c ← mkConstWithFreshMVarLevels ``Stmt.split_pair
    let (ms, _, concl) ← forallMetaTelescope (← inferType c)
    -- `concl` is `(assign (pair x y) e).Equiv …`: unify its left side with `a`
    unless concl.isAppOfArity ``StmtWithHoles.Equiv 3 do
      throwError "stmt_split_pair: unexpected lemma"
    unless ← isDefEq (concl.getArg! 1) a do
      throwError "stmt_split_pair: cannot match{indentExpr a}"
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let t ← instantiateMVars (← inferType m)
      if (← isClass? t).isSome then
        unless ← isDefEq m (← synthInstance t) do throwError "stmt_split_pair: instance"
      else
        unless ← isDefEq m (← discharge t (some (L.getArg! 3))) do
          throwError "stmt_split_pair: the second component reads the first:{indentExpr t}"
    let pf ← instantiateMVars (mkAppN c ms)
    let rhs := (← instantiateMVars concl).getArg! 2
    -- the components' getters, reduced (`(⟨fun σ => (f σ, g σ)⟩.get σ).1` is `f σ`)
    let rhs ← Meta.transform (← stripUnsafeValues rhs) (post := fun e => do
      if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
        let e' ← whnfR e
        if e' != e then return .visit e'
      if e.isAppOfArity ``Getter.get 4 then
        let e' ← whnfR e
        if e' != e then return .visit e'
      return .continue)
    let pf ← mkExpectedTypeHint pf (← mkAppM ``StmtWithHoles.Equiv #[a, rhs])
    -- split the second component further
    let second := rhs.getArg! 2
    let (second', p2) ← try splitPair second catch _ => pure (second, ← mkEquivRefl second)
    let rhs' ← mkAppM ``StmtWithHoles.seq #[rhs.getArg! 1, second']
    let p2' ← mkAppM ``StmtWithHoles.EquivInLens.seq #[← mkEquivRefl (rhs.getArg! 1), p2]
    return (rhs', ← mkAppM ``StmtWithHoles.Equiv.trans #[pf, p2'])

/-- `stmt_split_pair n`: split the tuple assignment at position `n` (from 0) into one assignment
per component (`Stmt.split_pair`; each component must not read the ones before it).  Any
registered judgment; `stmt_split_pair{i} n` on side `i` of a relational one. -/
elab "stmt_split_pair" s:(Judgment.judgmentSide)? ppSpace n:num : tactic =>
  liftMetaTactic1 fun g => some <$>
    Judgment.onStmt (fun st => do
      let (s₁, p₁) ← splitPairAt n.getNat st
      let (s₂, p₂) ← flattenSeq s₁
      return (s₂, ← mkAppM ``StmtWithHoles.Equiv.trans #[p₁, p₂])) g (Judgment.sideOf? s)

end StmtSwap

end GaudisCrypt
