import GaudisCrypt.Language.Semantics
import GaudisCrypt.Language.Programs

open GaudisCrypt

namespace GaudisCrypt

/-!
# Discrete subprobability monad
-/

/-- Expected value of f under the distribution μ -/
noncomputable
def _root_.GaudisCrypt.SubProbability.expected (μ : SubProbability a) (f : a → ENNReal) : ENNReal :=
  ∫⁻ x, f x ∂μ.1

theorem uniform_expected [Fintype a] [Nonempty a] (f : a → ENNReal) :
  SubProbability.uniform.expected f = ∑ x:a, f x / Fintype.card a
  := by
  letI : MeasurableSpace a := ⊤
  change ∫⁻ x, f x ∂(PMF.uniformOfFintype a).toMeasure = _
  rw [MeasureTheory.lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, ← div_eq_mul_inv]

/-- Sampling uniformly from a finite set `fs` averages over `fs` — for any ambient type, finite or
    not (the measure is discrete and supported on `fs`). -/
theorem uniformOfFinset_expected {a : Type u} (fs : Finset a) (hs : fs.Nonempty)
    (f : a → ENNReal) :
    (SubProbability.uniformOfFinset fs hs).expected f = ∑ x ∈ fs, f x / fs.card := by
  classical
  letI : MeasurableSpace a := ⊤
  change ∫⁻ x, f x ∂(SubProbability.uniformOfFinset fs hs).1 = _
  rw [lintegral_eq_tsum_smul (SubProbability.uniformOfFinset fs hs).2.2 f]
  -- the atoms: `1/|fs|` on `fs`, nothing elsewhere
  have hatom : ∀ x, (SubProbability.uniformOfFinset fs hs).1 {x} * f x
      = if x ∈ fs then f x / (fs.card : ENNReal) else 0 := fun x => by
    change (PMF.uniformOfFinset fs hs).toMeasure {x} * f x = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFinset_apply]
    by_cases hx : x ∈ fs
    · rw [if_pos hx, if_pos hx, mul_comm, ← div_eq_mul_inv]
    · rw [if_neg hx, if_neg hx, zero_mul]
  simp_rw [hatom]
  rw [tsum_eq_sum (s := fs) fun x hx => if_neg hx]
  exact Finset.sum_congr rfl fun x hx => if_pos hx

theorem expected_pure (x : a) : (pure x : SubProbability a).expected f = f x := by
  have h : (pure x : SubProbability a) = ⟨@MeasureTheory.Measure.dirac _ ⊤ x, _⟩ := rfl
  simp [SubProbability.expected, h]

/-- SubProbability expected-bind: integrate `F` against `μ >>= k` by integrating
    `(k ·).expected F` against `μ`. -/
lemma SubProbability.expected_bind {α β : Type u} (μ : SubProbability α)
    (k : α → SubProbability β) (F : β → ENNReal) :
    (μ >>= k).expected F = μ.expected (fun a => (k a).expected F) := by
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSpace β := ⊤
  show ∫⁻ x, F x ∂((μ >>= k).1) = ∫⁻ a, (k a).expected F ∂μ.1
  have heq : ((μ >>= k).1 : MeasureTheory.Measure β)
      = MeasureTheory.Measure.bind μ.1 (fun a => (k a).1) := rfl
  rw [heq, MeasureTheory.Measure.lintegral_bind
        measurable_from_top.aemeasurable measurable_from_top.aemeasurable]
  rfl

/-- `SubProbability.expected_bind` across universes. -/
lemma SubProbability.expected_hbind {α : Type u} {β : Type v} (μ : SubProbability α)
    (k : α → SubProbability β) (F : β → ENNReal) :
    (μ.hbind k).expected F = μ.expected (fun a => (k a).expected F) := by
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSpace β := ⊤
  change ∫⁻ x, F x ∂(MeasureTheory.Measure.bind μ.1 (fun a => (k a).1))
    = ∫⁻ a, (k a).expected F ∂μ.1
  rw [MeasureTheory.Measure.lintegral_bind
        measurable_from_top.aemeasurable measurable_from_top.aemeasurable]
  rfl

theorem expectation_indicator (mu : SubProbability a) (s : Set a) c :
  mu.expected (s.indicator (fun _ => c)) = c * mu.ofEvent s := by
    letI : MeasurableSpace a := ⊤
    have hfin : mu.1 s ≠ (⊤ : ENNReal) :=
      ((MeasureTheory.measure_mono (Set.subset_univ s)).trans mu.2.1).trans_lt
        ENNReal.one_lt_top |>.ne
    simp only [SubProbability.expected, SubProbability.ofEvent, ENNReal.coe_toNNReal hfin]
    exact MeasureTheory.lintegral_indicator_const (show MeasurableSet s from trivial) c

@[fun_prop]
theorem expectation_mono [Preorder i]
  (μ : i → SubProbability a) (f : i → a → ENNReal)
  (hμ : Monotone μ) (hf : Monotone f) :
  Monotone fun x => (μ x).expected (f x) := by
    intro x y hxy; exact MeasureTheory.lintegral_mono' (hμ hxy) (hf hxy)


theorem recursion_expected {b : a → Type u}
  (F : ((x : a) → SubProbability (b x)) →𝒄 ((x : a) → SubProbability (b x)))
  (Ψ : ((x : a) → (b x → ENNReal) →o ENNReal) →o ((x : a) → (b x → ENNReal) →o ENNReal))
  (h : ∀ (X : (x : a) → SubProbability (b x)),
      Ψ (fun (x : a) ↦ ⟨fun (f : b x → ENNReal) ↦ (X x).expected f, by fun_prop⟩)
         = fun (x : a) ↦ ⟨fun (f : b x → ENNReal) ↦ (F X x).expected f, by fun_prop⟩)
  (x : a) (f : b x → ENNReal)
 : (F.lfp x).expected f = Ψ.lfp x f := by
  -- ΦF maps a postcondition g to its expected value under F.lfp, pointwise in the initial state.
  -- This is the expected-value transformer induced by the least fixed point of F.
  let ΦF : (x : a) → (b x → ENNReal) →o ENNReal :=
    fun y ↦ ⟨fun g => (F.lfp y).expected g, by fun_prop⟩
  -- ΦF is a fixed point of Ψ: apply h at F.lfp, then use F(F.lfp) = F.lfp (the lfp equation).
  have hfixed : Ψ ΦF = ΦF := by
    funext y; ext g
    have h1 := DFunLike.congr_fun (congr_fun (h F.lfp) y) g
    rw [(ContinuousHom.lfp_isLfp F).1] at h1
    exact h1
  -- Easy direction: Ψ.lfp ≤ ΦF because ΦF is a fixed point and Ψ.lfp is the least one.
  have hΨ_le : Ψ.lfp ≤ ΦF := Ψ.lfp_le_fixed hfixed
  -- Hard direction: ΦF ≤ Ψ.lfp, i.e. ΦF is below every pre-fixed point of Ψ.
  -- We show this by induction on the Kleene iterates F^n ⊥, then take the supremum via MCT.
  have hΦ_le : ΦF ≤ Ψ.lfp := by
    apply OrderHom.le_lfp
    intro φ hφ  -- φ is an arbitrary pre-fixed point: Ψ φ ≤ φ
    -- Induction: each finite iterate F^n ⊥ already satisfies E[g | F^n ⊥ y] ≤ φ g y.
    have hind : ∀ n (y : a) (g : b y → ENNReal), (F^[n] ⊥ y).expected g ≤ φ y g := by
      intro n; induction n with
      | zero =>
        -- F^0 ⊥ = ⊥, the zero measure; lintegral against zero is 0.
        intro y g
        simp only [SubProbability.expected,
          show (F^[0] ⊥ y).1 = (0 : @MeasureTheory.Measure (b y) ⊤) from rfl,
          MeasureTheory.lintegral_zero_measure, zero_le]
      | succ n ih =>
        intro y g
        -- hstep: Ψ applied to the transformer of F^n ⊥ equals the transformer of F(F^n ⊥).
        have hstep := h (F^[n] ⊥)
        -- Rewrite F^(n+1) ⊥ as F applied to F^n ⊥.
        have hiter : (F^[n+1] ⊥ y).expected g = (F (F^[n] ⊥) y).expected g :=
          congrArg (SubProbability.expected · g)
                (congr_fun (Function.iterate_succ_apply' (⇑F) n ⊥) y)
        rw [hiter]
        -- Use hstep to rewrite the expected value, then apply monotonicity of Ψ (induction
        -- hypothesis) and the pre-fixed point condition φ.
        calc (F (F^[n] ⊥) y).expected g
            = Ψ (fun y' ↦ ⟨fun g' => (F^[n] ⊥ y').expected g', by fun_prop⟩) y g :=
                (DFunLike.congr_fun (congr_fun hstep y) g).symm
          _ ≤ (Ψ φ) y g := Ψ.monotone (fun y' g' => ih y' g') y g
          _ ≤ φ y g := hφ y g
    -- Pass to the limit: F.lfp = ⨆ n, F^n ⊥ (Kleene's theorem), so by MCT the expected value
    -- under F.lfp equals ⨆ n, E[g | F^n ⊥ y], and each term is ≤ φ g y by hind.
    intro y g
    change (F.lfp y).expected g ≤ φ y g
    have hmono : Monotone fun n => (F^[n] ⊥ y).1 :=
      fun m n hmn => (Monotone.monotone_iterate_of_le_map F.monotone (OrderBot.bot_le _) hmn) y
    have hmct : (F.lfp y).expected g = ⨆ n, (F^[n] ⊥ y).expected g := by
      simp only [SubProbability.expected]
      -- (F.lfp y).1 = ⨆ n, (F^n ⊥ y).1 holds by rfl from the OCPO ωSup definition.
      letI : MeasurableSpace (b y) := ⊤
      rw [show (F.lfp y).1 = ⨆ n, (F^[n] ⊥ y).1 from rfl, lintegral_iSup_measure_nat hmono]
    rw [hmct]
    exact iSup_le (fun n => hind n y g)
  exact le_antisymm (hΦ_le x f) (hΨ_le x f)




/-!

# Stateful programs

-/

@[reducible]
def ProgramDenotation.Post s a := a × s → ENNReal
@[reducible]
def ProgramDenotation.Pre s := s → ENNReal

noncomputable
def _root_.GaudisCrypt.ProgramDenotation.wp (prog : ProgramDenotation s a) (f :
    ProgramDenotation.Post s a) : ProgramDenotation.Pre s :=
  fun st => (prog st).expected f

theorem final_probability_wp [DecidableEq a] (prog : ProgramDenotation s a) (st : s) (x : a) :
  ↑(prog.finalProb1 st x) = prog.wp (fun (y, _) => if y = x then 1 else 0) st := by
  symm
  calc
    prog.wp (fun (y, _) => if y = x then 1 else 0) st
        = prog.wp (({x} ×ˢ ⊤).indicator (fun _ => 1)) st := by
      congr 1; ext ⟨y, z⟩; simp [Set.indicator]
    _ = (prog st).ofEvent ({x} ×ˢ Set.univ) := by
      simp [ProgramDenotation.wp, expectation_indicator]
    _ = ↑(prog.finalProb1 st x) := by
      simp [ProgramDenotation.finalProb1, ProgramDenotation.finalProb]


theorem final_probability_wp' [DecidableEq a] (prog : ProgramDenotation s a) (st : s) (x : a) :
  prog.finalProb1 st x = (prog.wp (fun (y, _) => if y = x then 1 else 0) st).toNNReal :=
    (ENNReal.toNNReal_coe _).symm.trans (congrArg ENNReal.toNNReal (final_probability_wp prog st x))

theorem wp_lift {s : Type u} {a : Type v} (μ : SubProbability a) (f : ProgramDenotation.Post s a) :
    μ.toProgramDenotation.wp f = fun st => μ.expected (fun x => f (x, st)) := by
  letI : MeasurableSpace a := ⊤
  letI : MeasurableSpace s := ⊤
  letI : MeasurableSpace (a × s) := ⊤
  ext st
  change ∫⁻ x, f x ∂(MeasureTheory.Measure.bind μ.1
        (fun y => MeasureTheory.Measure.dirac (y, st))) = ∫⁻ x, f (x, st) ∂μ.1
  rw [MeasureTheory.Measure.bind_dirac_eq_map _ measurable_from_top,
      MeasureTheory.lintegral_map measurable_from_top measurable_from_top]

theorem wp_uniform [h : Fintype a] [h : Nonempty a] (f : ProgramDenotation.Post s a) :
  ProgramDenotation.uniform.wp f = (fun s => ∑ i:a, f (i,s) / Fintype.card a) := by
  simp [ProgramDenotation.uniform, wp_lift, uniform_expected]

theorem wp_uniformOfFinset {st : Type u} {a : Type v} (fs : Finset a) (hs : fs.Nonempty)
    (f : ProgramDenotation.Post st a) :
    (ProgramDenotation.uniformOfFinset fs hs).wp f = (fun σ => ∑ i ∈ fs, f (i, σ) / fs.card) := by
  simp [ProgramDenotation.uniformOfFinset, wp_lift, uniformOfFinset_expected]


theorem wp_bind {s : Type u} {α β : Type v} (prog : ProgramDenotation s α) (f : α → ProgramDenotation s β)
    (g : ProgramDenotation.Post s β) :
    (prog >>= f).wp g = prog.wp (fun (a, s') => (f a).wp g s') := by
  letI : MeasurableSpace (α × s) := ⊤
  letI : MeasurableSpace (β × s) := ⊤
  ext st
  change ∫⁻ x, g x ∂((prog >>= f) st).1
      = ∫⁻ x, (∫⁻ y, g y ∂((f x.1) x.2).1) ∂(prog st).1
  have heq : ((prog >>= f) st).1
      = MeasureTheory.Measure.bind (prog st).1 (fun p => ((f p.1) p.2).1) := rfl
  rw [heq, MeasureTheory.Measure.lintegral_bind measurable_from_top.aemeasurable
        measurable_from_top.aemeasurable]

theorem wp_pure {s : Type u} {α : Type v} (x : α) (f : ProgramDenotation.Post s α) :
    (pure x : ProgramDenotation s α).wp f = fun st => f (x, st) := by
    have h : (pure x : ProgramDenotation s α) = fun s => pure (x, s) := rfl
             -- Can't we somehow unfold `pure x` without auxiliary def?
    ext
    simp [h, ProgramDenotation.wp, expected_pure]

/-- `wp` of `f <$> prog`.  Needed since `ProgramDenotation` is a `LawfulMonad`: `simp` then
rewrites `prog >>= fun x => pure (f x)` (e.g. `ProgramDenotation.get`) to `f <$> prog` with the
core lemma `bind_pure_comp`. -/
theorem wp_map {s : Type u} {α β : Type v} (f : α → β) (prog : ProgramDenotation s α)
    (g : ProgramDenotation.Post s β) :
    (f <$> prog).wp g = prog.wp (fun (a, s') => g (f a, s')) := by
  rw [map_eq_pure_bind, wp_bind]
  simp only [wp_pure]

/-! ### Postcondition combinators for `wp`

  Basic monotonicity, the `0`-postcondition, the constant-postcondition bound
  (from sub-probability mass), linearity, and constant scaling. These are
  pure consequences of `wp = lintegral against the SubProb measure`. -/

/-- Pointwise monotonicity of `wp` in the postcondition. -/
theorem ProgramDenotation.wp_le_wp_of_le {s a : Type*} (p : ProgramDenotation s a)
    (F G : ProgramDenotation.Post s a) (h : ∀ x, F x ≤ G x) (σ : s) :
    p.wp F σ ≤ p.wp G σ := by
  letI : MeasurableSpace (a × s) := ⊤
  exact MeasureTheory.lintegral_mono h

/-- `wp` of the constant `0` postcondition is `0`. -/
theorem ProgramDenotation.wp_zero_post {s a : Type*} (p : ProgramDenotation s a) (σ : s) :
    p.wp (fun _ => (0 : ENNReal)) σ = 0 := by
  letI : MeasurableSpace (a × s) := ⊤
  exact MeasureTheory.lintegral_zero

/-- `wp` of the constant `c` postcondition is at most `c`, since the underlying
    measure is a sub-probability (total mass ≤ 1). -/
theorem ProgramDenotation.wp_const_le {s a : Type*} (p : ProgramDenotation s a) (c : ENNReal)
    (σ : s)
    :
    p.wp (fun _ => c) σ ≤ c := by
  letI : MeasurableSpace (a × s) := ⊤
  show ∫⁻ _, c ∂(p σ).1 ≤ c
  rw [MeasureTheory.lintegral_const]
  calc c * (p σ).1 Set.univ ≤ c * 1 := by gcongr; exact (p σ).2.1
    _ = c := mul_one _

/-- Linearity of `wp` in the postcondition. -/
theorem ProgramDenotation.wp_add {s a : Type*} (p : ProgramDenotation s a)
    (F G : ProgramDenotation.Post s a) (σ : s) :
    p.wp (fun aσ : a × s => F aσ + G aσ) σ = p.wp F σ + p.wp G σ := by
  letI : MeasurableSpace (a × s) := ⊤
  show ∫⁻ x, (F x + G x) ∂(p σ).1 = (∫⁻ x, F x ∂(p σ).1) + (∫⁻ x, G x ∂(p σ).1)
  exact MeasureTheory.lintegral_add_left measurable_from_top G

/-- Constant scaling of `wp`. -/
theorem ProgramDenotation.wp_const_mul {s a : Type*} (p : ProgramDenotation s a)
    (c : ENNReal) (F : ProgramDenotation.Post s a) (σ : s) :
    p.wp (fun aσ : a × s => c * F aσ) σ = c * p.wp F σ := by
  letI : MeasurableSpace (a × s) := ⊤
  show ∫⁻ x, c * F x ∂(p σ).1 = c * ∫⁻ x, F x ∂(p σ).1
  exact MeasureTheory.lintegral_const_mul c measurable_from_top

/-- `wp` commutes with finite sums of postconditions. -/
theorem ProgramDenotation.wp_finset_sum {s α β : Type*} [Fintype β]
    (p : ProgramDenotation s α) (F : β → α × s → ENNReal) (σ : s) :
    p.wp (fun aσ => ∑ b : β, F b aσ) σ = ∑ b : β, p.wp (F b) σ := by
  letI : MeasurableSpace (α × s) := ⊤
  show ∫⁻ aσ, (∑ b, F b aσ) ∂(p σ).1 = ∑ b, ∫⁻ aσ, F b aσ ∂(p σ).1
  exact MeasureTheory.lintegral_finset_sum _ (fun _ _ => measurable_from_top)

theorem wp_ite {α : Type*} (b : Bool) (p1 p2 : ProgramDenotation s α)
    (f : α × s → ENNReal) (st : s) :
    (if b then p1 else p2).wp f st = if b then p1.wp f st else p2.wp f st := by
  cases b <;> rfl

theorem wp_set_state (st' : s) (f : Unit × s → ENNReal) (st : s) :
    (ProgramDenotation.set_state st').wp f st = f ((), st') := by
  simp [ProgramDenotation.wp, ProgramDenotation.set_state, expected_pure]

theorem wp_get_state (f : ProgramDenotation.Post s s) :
    ProgramDenotation.get_state.wp f = fun st => f (st, st) := by
  ext
  simp [ProgramDenotation.wp, ProgramDenotation.get_state, expected_pure]

@[fun_prop]
theorem wp_mono [Preorder i]
  (μ : i → ProgramDenotation s a) (f : i → ProgramDenotation.Post s a)
  (hμ : Monotone μ) (hf : Monotone f) :
  Monotone fun x => (μ x).wp (f x) := by
    intro x y hxy st; exact MeasureTheory.lintegral_mono' (hμ hxy st) (hf hxy)

theorem recursion_wp {s : a → Type u} {b : a → Type v}
  (F : ((x : a) → ProgramDenotation (s x) (b x)) →𝒄 ((x : a) → ProgramDenotation (s x) (b x)))
  (Ψ : ((x : a) → ProgramDenotation.Post (s x) (b x) →o ProgramDenotation.Pre (s x)) →o
       ((x : a) → ProgramDenotation.Post (s x) (b x) →o ProgramDenotation.Pre (s x)))
  (h : ∀ (X : (x : a) → ProgramDenotation (s x) (b x)) (x : a) (f : ProgramDenotation.Post (s x) (b
      x)),
      Ψ (fun (x : a) => ⟨fun (f : ProgramDenotation.Post (s x) (b x)) => (X x).wp f, by fun_prop⟩) x
          f
         = (F X x).wp f)
  (x : a) (f : ProgramDenotation.Post (s x) (b x))
 : (recursion F x).wp f = Ψ.lfp x f := by
    ext st
    let curry : ((xst : Σ x : a, s x) → SubProbability (b xst.1 × s xst.1)) →𝒄
                ((x : a) → ProgramDenotation (s x) (b x)) :=
      OmegaCompletePartialOrder.ContinuousHom.ofFun fun f x st => f ⟨x, st⟩
    let uncurry : ((x : a) → ProgramDenotation (s x) (b x)) →𝒄
                  ((xst : Σ x : a, s x) → SubProbability (b xst.1 × s xst.1)) :=
      OmegaCompletePartialOrder.ContinuousHom.ofFun fun f xst => f xst.1 xst.2
    let F' : ((xst : Σ x : a, s x) → SubProbability (b xst.1 × s xst.1)) →𝒄
             ((xst : Σ x : a, s x) → SubProbability (b xst.1 × s xst.1)) :=
      uncurry.comp (F.comp curry)
    let conv1 : ((xst : Σ x : a, s x) → (b xst.1 × s xst.1 → ENNReal) →o ENNReal) →o
                ((x : a) → ProgramDenotation.Post (s x) (b x) →o ProgramDenotation.Pre (s x)) :=
      ⟨fun φ (x : a) => ⟨fun (post : ProgramDenotation.Post (s x) (b x)) st => φ ⟨x, st⟩ post,
                          fun _ _ hle st => (φ ⟨x, st⟩).monotone hle⟩,
       fun _ _ hle x post st => hle ⟨x, st⟩ post⟩
    let conv2 : ((x : a) → ProgramDenotation.Post (s x) (b x) →o ProgramDenotation.Pre (s x)) →o
                ((xst : Σ x : a, s x) → (b xst.1 × s xst.1 → ENNReal) →o ENNReal) :=
      ⟨fun φ xst => ⟨fun post => φ xst.1 post xst.2,
                      fun _ _ hle => (φ xst.1).monotone hle xst.2⟩,
       fun _ _ hle xst post => hle xst.1 post xst.2⟩
    let Ψ' : ((xst : Σ x : a, s x) → (b xst.1 × s xst.1 → ENNReal) →o ENNReal) →o
             ((xst : Σ x : a, s x) → (b xst.1 × s xst.1 → ENNReal) →o ENNReal) :=
      conv2.comp (Ψ.comp conv1)
    have h X :
      Ψ' (fun xst ↦ ⟨fun f ↦ (X xst).expected f, by fun_prop⟩)
           = fun xst ↦ ⟨fun f ↦ (F' X xst).expected f, by fun_prop⟩ := by
      ext xst trafo
      exact congr_fun (h (curry X) xst.1 trafo) xst.2
    calc
      (recursion F x).wp f st = (F.lfp x st).expected f := rfl
      _ = (F'.lfp ⟨x, st⟩).expected f := by
        simp only [F']
        simp only [← ContinuousHom.map_lfp_comp uncurry (F.comp curry)]
        have aux : (F.comp curry).comp uncurry = F := by
          ext; simp [uncurry, curry]
        simp [aux, uncurry]
      _ = Ψ'.lfp ⟨x, st⟩ f  := by
        apply recursion_expected; intro; apply h
      _ = Ψ.lfp x f st := by
        simp only [Ψ']
        have aux : (Ψ.comp conv1).comp conv2 = Ψ := by
          ext f x; simp only [conv1, conv2]; trivial
        rw [← OrderHom.map_lfp_comp conv2 (Ψ.comp conv1), aux]
        simp [conv2]

/-- For tailrecursive programs (in particular while-loops), we can write
    the wp iteration function (argument to `recursion_wp[_simple]`) as
    `tailrec_wp something`. In this case, we'll have some nicer properties.
    (See `while_wp_unfold` below for example.) -/
def tailrec_wp [CompleteLattice b] [CompleteLattice c] (Φ : a → b →o (c →o c)) :
  (a → b →o c) →o (a → b →o c) :=
  ⟨fun trafo x => ⟨fun (post:b) => Φ x post (trafo x post), by fun_prop⟩,
   by fun_prop⟩

noncomputable
def while_iteration_wp (c : ProgramDenotation s Bool) (p : ProgramDenotation s Unit) (_ : Unit) :
  (ProgramDenotation.Post s Unit) →o (ProgramDenotation.Pre s →o ProgramDenotation.Pre s) :=
  ⟨fun post => ⟨fun fp => c.wp (fun (b, st) =>
                  if b then
                    p.wp (fun ((),st) => fp st) st
                  else
                    post ((), st)),
     by fun_prop⟩,
   by fun_prop⟩

-- TODO allow types to depend on `a`
theorem wp_recursion_tailrec_simplify [CompleteLattice b] [CompleteLattice c]
    (Φ : a → b →o (c →o c)) post x :
    (tailrec_wp Φ).lfp x post = (Φ x post).lfp := by
  apply le_antisymm
  · have rhs_fp : tailrec_wp Φ (fun x' => ⟨fun p => (Φ x' p).lfp, by fun_prop⟩) =
                  fun x' => ⟨fun p => (Φ x' p).lfp, by fun_prop⟩ := by
      ext x' p; exact OrderHom.map_lfp (Φ x' p)
    exact (tailrec_wp Φ).lfp_le_fixed rhs_fp x post
  · apply (Φ x post).lfp_le_fixed
    exact DFunLike.congr_fun (congr_fun (OrderHom.map_lfp (tailrec_wp Φ)) x) post

theorem wp_while' :
  (while_loop c p).wp f = (tailrec_wp (while_iteration_wp c p)).lfp () f := by
  simp only [while_loop]
  apply recursion_wp (while_iteration c p) (tailrec_wp (while_iteration_wp c p)) _ () f
  simp [while_iteration, wp_bind, wp_ite, wp_pure, tailrec_wp, while_iteration_wp]

theorem wp_while :
  (while_loop c p).wp f = (while_iteration_wp c p () f).lfp := by
  simp [wp_while', wp_recursion_tailrec_simplify]

theorem wp_while_unfold (b : ProgramDenotation s Bool) (body : ProgramDenotation s Unit) (post) :
    (while_loop b body).wp post = b.wp fun (x,st) ↦
      if x then body.wp (fun (_,st) ↦ (while_loop b body).wp post st) st else post ((), st)
  := by calc
      _ = (while_iteration_wp b body () post).lfp := by simp [wp_while]
      _ = while_iteration_wp b body () post ((while_iteration_wp b body () post).lfp) := by simp
      _ = while_iteration_wp b body () post ((while_loop b body).wp post) := by simp only [wp_while]
      _ = _ := by simp [while_iteration_wp]

-- Loop invariant rule: if I is a pre-fixed-point of Ψ, then wp_while_val ≤ I.
-- Concretely: if (∀ s, if b s then wp body (fun (_, s') => I s') s else f ((), s)) ≤ I s,
-- then the loop's wp is bounded by I.
theorem wp_while_invariant (b : ProgramDenotation s Bool) (body : ProgramDenotation s Unit)
    (I : ProgramDenotation.Pre s) (f : ProgramDenotation.Post s Unit)
    (h : (b.wp fun (x, st) ↦ if x then body.wp (fun (_, st) ↦ I st) st else f ((), st))
         <= I) :
    (while_loop b body).wp f ≤ I := by
    simp only [wp_while]
    apply (while_iteration_wp b body () f).lfp_le h

theorem wp_get {α : Type v} (v : Lens α s) (f : ProgramDenotation.Post s α) :
    (ProgramDenotation.get v).wp f = fun st => f (v.get st, st) := by
  funext st
  exact expected_pure _

theorem wp_set {α : Type v} (v : Lens α s) (x : α) (f : ProgramDenotation.Post s Unit) :
    (ProgramDenotation.set v x).wp f = fun st => f ((), v.set x st) := by
  funext st
  exact expected_pure _

/-! ## Mass-1 (full probability) lemmas

A program `p` has *mass 1* at state `σ` iff `p.wp (fun _ => 1) σ = 1`, i.e.,
the total sub-probability mass produced by `p` at `σ` equals 1. This holds for
every "real" probabilistic operation in the language (pure, get, set, uniform,
…), and is preserved by `>>=`. The lemmas below let proofs about
identical-until-bad analyses and similar mass-conservation arguments compose
mass-1 facts cleanly. -/

/-- `pure x` has mass 1. -/
theorem ProgramDenotation.pure_mass_one {s α : Type*} (x : α) (σ : s) :
    (pure x : ProgramDenotation s α).wp (fun _ => (1 : ENNReal)) σ = 1 := by
  rw [wp_pure]

/-- `ProgramDenotation.get L` has mass 1. -/
theorem ProgramDenotation.get_mass_one {s α : Type*} (L : Lens α s) (σ : s) :
    (ProgramDenotation.get L).wp (fun _ => (1 : ENNReal)) σ = 1 := by
  rw [wp_get]

/-- `ProgramDenotation.set L v` has mass 1. -/
theorem ProgramDenotation.set_mass_one {s α : Type*} (L : Lens α s) (v : α) (σ : s) :
    (ProgramDenotation.set L v).wp (fun _ => (1 : ENNReal)) σ = 1 := by
  rw [wp_set]

/-- `ProgramDenotation.uniform` has mass 1 (the uniform distribution sums to 1 over its
    finite, non-empty support). -/
theorem ProgramDenotation.uniform_mass_one {s α : Type*} [Fintype α] [Nonempty α] (σ : s) :
    (ProgramDenotation.uniform : ProgramDenotation s α).wp (fun _ => (1 : ENNReal)) σ = 1 := by
  rw [wp_uniform]
  show ∑ _i : α, (1 : ENNReal) / (Fintype.card α : ENNReal) = 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one,
      ENNReal.div_self
        (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0))
        (ENNReal.natCast_ne_top _)]

/-- `ProgramDenotation.uniformOfFinset` has mass 1. -/
theorem ProgramDenotation.uniformOfFinset_mass_one {s α : Type*}
    (fs : Finset α) (hs : fs.Nonempty) (σ : s) :
    (ProgramDenotation.uniformOfFinset fs hs).wp (fun _ => (1 : ENNReal)) σ = 1 := by
  rw [wp_uniformOfFinset]
  show ∑ _i ∈ fs, (1 : ENNReal) / (fs.card : ENNReal) = 1
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
      ENNReal.div_self
        (by exact_mod_cast (Finset.card_ne_zero.mpr hs))
        (ENNReal.natCast_ne_top _)]

/-- **Mass-1 composes through `>>=`**: if `p` and every `k a` have mass 1, then
    so does `p >>= k`. The workhorse for chaining mass-conservation facts
    through composite programs. -/
theorem ProgramDenotation.mass_bind {s : Type u} {α β : Type v}
    (p : ProgramDenotation s α) (k : α → ProgramDenotation s β)
    (hp : ∀ σ, p.wp (fun _ => (1 : ENNReal)) σ = 1)
    (hk : ∀ a σ, (k a).wp (fun _ => (1 : ENNReal)) σ = 1)
    (σ : s) :
    (p >>= k).wp (fun _ => (1 : ENNReal)) σ = 1 := by
  rw [wp_bind]
  have h_post : (fun aσ : α × s => (k aσ.1).wp (fun _ => (1 : ENNReal)) aσ.2)
              = fun _ : α × s => (1 : ENNReal) := by
    funext aσ
    exact hk aσ.1 aσ.2
  rw [h_post]
  exact hp σ

/-! ## Getter/setter, `zoom`, and procedure-wrapper rules

The `wp` rules for the remaining `ProgramDenotation` primitives (generic getters and setters,
`zoom`), and for running procedures (`procWrap`): together they let a game's `wp` be pushed
through its whole call structure. -/

theorem wp_get_g {s : Type u} {α : Type v} {T : Type w} [AsGetter T α s] (v : T)
    (f : ProgramDenotation.Post s α) :
    (ProgramDenotation.get v).wp f = fun st => f ((AsGetter.toG v).get st, st) := by
  funext st
  exact expected_pure _

theorem wp_set_g {s : Type u} {α : Type v} {T : Type w} [AsSetter T α s] (v : T) (x : α)
    (f : ProgramDenotation.Post s Unit) :
    (ProgramDenotation.set v x).wp f = fun st => f ((), (AsSetter.toS v).set x st) := by
  funext st
  exact expected_pure _

theorem wp_zoom {s : Type u} {t : Type v} {α : Type w} (L : Lens s t)
    (p : ProgramDenotation s α) (f : ProgramDenotation.Post t α) :
    (ProgramDenotation.zoom L p).wp f
      = fun st => p.wp (fun as' => f (as'.1, L.set as'.2 st)) (L.get st) := by
  funext st
  change ((p (L.get st)).hbind fun as' =>
      (pure (as'.1, L.set as'.2 st) : SubProbability _)).expected f = _
  rw [SubProbability.expected_hbind]
  congr 1
  funext as'
  rw [expected_pure]

/-- `procedureDenotation` of a plain procedure is `procWrap` of its body (the closed-procedure
    sibling of `procedureDenotation_eq_procWrap_gen`). -/
theorem procedureDenotation_eq_procWrap {sig : ProcedureSignature}
    (p : Procedure sig) (args : sig.ParamType) :
    procedureDenotation p args
      = procWrap p.return_val (p.initLocals args) (programDenotation p.body) :=
  rfl

theorem wp_procWrap {sig : ProcedureSignature}
    (rv : Getter sig.ret ProgramState) (init : VariableAssignment)
    (B : ProgramDenotation ProgramState Unit)
    (f : ProgramDenotation.Post VariableAssignment sig.ret) :
    (procWrap rv init B).wp f
      = fun st => B.wp (fun p => f (rv.get p.2, p.2.globals)) ⟨st, init⟩ := by
  funext st
  change ((B ⟨st, init⟩).hbind fun p =>
      (pure (rv.get p.2, p.2.globals) : SubProbability _)).expected f = _
  rw [SubProbability.expected_hbind]
  congr 1
  funext p
  rw [expected_pure]

/-- Structure-eta for procedures, as a simp lemma: instantiation (and the `call'` denotation)
    decompose a procedure into its fields; this resurfaces the named procedure. -/
@[simp] theorem procedureWithHoles_eta {holes : HoleSigs}
    {sig : ProcedureSignature} (p : ProcedureWithHoles holes sig) :
    (⟨p.parameterNames, p.parameterNames_length, p.parameterNames_nodup, p.body, p.return_val,
      p.globals, p.body_within, p.return_val_within⟩ : ProcedureWithHoles holes sig) = p := rfl


/-! ## Generic program/wp toolkit (re-homed from `ProgramRange.lean`)

Range-free material: the deterministic-update embedding `liftF`, wp extensionality,
the bounded-loop combinator `loop_n` with its mass/linear-bound lemmas, value-marginal
bridges, `IgnoresLens`, the up-to-bad lemma, and the lens lift/factor constructions.
None of it mentions `DetermFootprint`/`inRange`; footprint-hypothesis variants live in
`ProgramRange.lean` (legacy) and `ProbProgramRange.lean` (current). -/

/-- Lift a deterministic state update `f : s → s` to a `ProgramDenotation s Unit`. -/
noncomputable def liftF {s : Type*} (f : s → s) : ProgramDenotation s Unit :=
  fun st => pure ((), f st)

/-- Programs equal at all postconditions of their `wp` are equal. -/
theorem ProgramDenotation.ext_of_wp {s a : Type*} (p q : ProgramDenotation s a)
    (h : ∀ f, p.wp f = q.wp f) : p = q := by
  funext st
  apply Subtype.ext
  letI : MeasurableSpace (a × s) := ⊤
  apply MeasureTheory.Measure.ext
  intro A hA
  have hf := congrFun (h (A.indicator 1)) st
  simp only [ProgramDenotation.wp, SubProbability.expected] at hf
  rwa [MeasureTheory.lintegral_indicator_one hA,
       MeasureTheory.lintegral_indicator_one hA] at hf

/-- The wp of `liftF f` simply applies the postcondition at the f-shifted state. -/
lemma wp_liftF {s : Type*} (f : s → s) (F : ProgramDenotation.Post s Unit) :
    (liftF f).wp F = fun st => F ((), f st) := by
  funext st
  show ((liftF f st).expected F : ENNReal) = F ((), f st)
  show ((pure ((), f st) : SubProbability (Unit × s)).expected F : ENNReal) = F ((), f st)
  exact expected_pure ((), f st)

/-! ## Bounded-loop combinator

A generic `n`-fold iterator and its basic invariance/bound theorems. -/

/-- Run `body` exactly `n` times. Generic bounded loop combinator. -/
noncomputable def loop_n {s : Type*} (n : ℕ) (body : ProgramDenotation s Unit) : ProgramDenotation s
    Unit :=
  match n with
  | 0 => pure ()
  | n + 1 => body >>= fun _ => loop_n n body

/-- **Mass conservation for `loop_n`**: if `body` has mass 1 at every state,
    then so does `loop_n n body`. -/
lemma loop_n_mass_one {s : Type*}
    (body : ProgramDenotation s Unit)
    (h_body : ∀ σ, body.wp (fun _ => (1 : ENNReal)) σ = 1)
    (n : ℕ) (σ : s) :
    (loop_n n body).wp (fun _ => (1 : ENNReal)) σ = 1 := by
  induction n generalizing σ with
  | zero => rw [show loop_n 0 body = pure () from rfl, wp_pure]
  | succ n ih =>
    show (body >>= fun _ => loop_n n body).wp (fun _ => (1 : ENNReal)) σ = 1
    rw [wp_bind]
    have h_post : (fun aσ : Unit × s =>
        (loop_n n body).wp (fun _ => (1 : ENNReal)) aσ.2)
      = fun _ : Unit × s => (1 : ENNReal) := by
      funext aσ
      exact ih aσ.2
    rw [h_post]
    exact h_body σ

/-- **Linear bump bound for `loop_n`** with respect to a state-projected potential.
    If `body` bumps `f` by ≤ `c` per iteration, then `loop_n n body` bumps `f` by ≤ `n*c`. -/
lemma loop_n_wp_linear_bound {s : Type*}
    (body : ProgramDenotation s Unit)
    (f : s → ENNReal) (c : ENNReal)
    (h_body : ∀ σ, body.wp (fun aσ : Unit × s => f aσ.2) σ ≤ f σ + c)
    (n : ℕ) (σ : s) :
    (loop_n n body).wp (fun aσ : Unit × s => f aσ.2) σ
    ≤ f σ + (n : ENNReal) * c := by
  induction n generalizing σ with
  | zero =>
    show (pure () : ProgramDenotation s Unit).wp _ σ ≤ _
    rw [wp_pure]; simp
  | succ n ih =>
    show (body >>= fun _ => loop_n n body).wp _ σ ≤ _
    rw [wp_bind]
    calc body.wp (fun yσ : Unit × s =>
            (loop_n n body).wp
              (fun yσ' : Unit × s => f yσ'.2) yσ.2) σ
        ≤ body.wp (fun yσ : Unit × s => f yσ.2 + (n : ENNReal) * c) σ := by
          apply ProgramDenotation.wp_le_wp_of_le
          intro yσ
          exact ih yσ.2
      _ = body.wp (fun yσ : Unit × s => f yσ.2) σ +
          body.wp (fun _ : Unit × s => (n : ENNReal) * c) σ := by
          rw [ProgramDenotation.wp_add]
      _ ≤ (f σ + c) + (n : ENNReal) * c := by
          gcongr
          · exact h_body σ
          · exact ProgramDenotation.wp_const_le _ _ _
      _ = f σ + ((n + 1 : ℕ) : ENNReal) * c := by
          push_cast; ring

/-- **wp of a value-only post = expected value under the value-marginal**. For
    any `G : α → ENNReal`, `p.wp (fun aσ => G aσ.1) σ` equals the expected
    value of `G` under the marginal distribution `(p σ).hbind fun aσ => pure aσ.1` (`hbind`:
    `α × s` and `α` may live in different universes). -/
lemma ProgramDenotation.wp_value_eq_marginal_expected {s : Type u} {α : Type v}
    (p : ProgramDenotation s α) (G : α → ENNReal) (σ : s) :
    p.wp (fun aσ : α × s => G aσ.1) σ
      = ((p σ).hbind fun aσ : α × s => (pure aσ.1 : SubProbability α)).expected G := by
  change (p σ).expected (fun aσ : α × s => G aσ.1)
       = ((p σ).hbind fun aσ : α × s => (pure aσ.1 : SubProbability α)).expected G
  rw [SubProbability.expected_hbind]
  congr 1
  funext aσ
  exact (expected_pure _).symm

/-- **Marginal-equality lifts to wp-equality for value-only posts**. If two
    programs agree on the value-marginal distribution at every starting state,
    they agree on the wp of any post of the form `fun aσ => G aσ.1`. This is
    the generic bridge from a SubProb-level transfer theorem to a wp-level
    one — used by `cr_transfer_wp_of_bit`, `ow_transfer_wp_of_bit`, etc. -/
lemma ProgramDenotation.wp_eq_of_marginal_eq {s : Type u} {α : Type v}
    {p q : ProgramDenotation s α}
    (h_marg : ∀ σ : s, ((p σ).hbind fun aσ : α × s => (pure aσ.1 : SubProbability α))
                       = ((q σ).hbind fun aσ : α × s => (pure aσ.1 : SubProbability α)))
    (G : α → ENNReal) (σ : s) :
    p.wp (fun aσ : α × s => G aσ.1) σ = q.wp (fun aσ : α × s => G aσ.1) σ := by
  rw [ProgramDenotation.wp_value_eq_marginal_expected p G σ,
      ProgramDenotation.wp_value_eq_marginal_expected q G σ, h_marg σ]

/-- A post `F` ignores lens `L` if it doesn't depend on `L`-content of
    its state argument: setting `L` to any value leaves `F` unchanged. -/
def IgnoresLens {γ s α : Type*} (L : Lens γ s) (F : α × s → ENNReal) : Prop :=
  ∀ (aσ : α × s) (v : γ), F (aσ.1, L.set v aσ.2) = F aσ

/-! ## Identical-until-bad

The "fundamental lemma of game-playing" (Bellare-Rogaway, one-sided form):
if two programs `p` and `q` agree on every postcondition that vanishes on
"bad" outcomes, then `p.wp G σ ≤ q.wp G σ + p.wp (G restricted to bad)`.

In our applications, `bad` is a state predicate (e.g., "the adversary
queried `chal_x`"), `p` is the original game, `q` is the simplified
"branch-eliminated" game, and `G` is the win indicator. We get
`P[p wins] ≤ P[q wins] + P[p triggered bad]`.
-/

/-- **Up-to-bad (wp form)**. If `p` and `q` agree on the restriction of any
    post to `¬ bad`, then `p.wp G σ ≤ q.wp G σ + p.wp (G | bad) σ`. -/
lemma ProgramDenotation.up_to_bad {s α : Type*}
    {p q : ProgramDenotation s α} {bad : s → Prop} [DecidablePred bad]
    (G : α × s → ENNReal)
    (h_agree_on_good : ∀ (σ : s),
        p.wp (fun aσ : α × s => if bad aσ.2 then 0 else G aσ) σ
        = q.wp (fun aσ : α × s => if bad aσ.2 then 0 else G aσ) σ)
    (σ : s) :
    p.wp G σ
    ≤ q.wp G σ
      + p.wp (fun aσ : α × s => if bad aσ.2 then G aσ else 0) σ := by
  -- Split G = (¬ bad ∧ G) + (bad ∧ G) on both sides via wp_add.
  have h_split : ∀ (r : ProgramDenotation s α),
      r.wp G σ
      = r.wp (fun aσ : α × s => if bad aσ.2 then 0 else G aσ) σ
        + r.wp (fun aσ : α × s => if bad aσ.2 then G aσ else 0) σ := by
    intro r
    rw [← ProgramDenotation.wp_add]
    congr 1
    funext aσ
    by_cases h : bad aσ.2
    · simp [h]
    · simp [h]
  rw [h_split p]
  rw [h_agree_on_good σ]
  -- Goal: q.wp (good_part G) σ + p.wp (bad_part G) σ ≤ q.wp G σ + p.wp (bad_part G) σ.
  -- It suffices to show q.wp (good_part G) σ ≤ q.wp G σ.
  gcongr
  apply ProgramDenotation.wp_le_wp_of_le
  intro aσ
  by_cases h : bad aσ.2
  · simp [h]
  · simp [h]

/-- Lift an "inner" program along a lens: `L.lift P` runs `P` on the
    L-content of state and writes the result back, leaving the outside
    untouched. -/
noncomputable def _root_.GaudisCrypt.Lens.lift {c s : Type u} {a : Type v} (L : Lens c s) (P :
    ProgramDenotation c a) :
    ProgramDenotation s a := fun σ =>
  P (L.get σ) >>= fun (xc : a × c) =>
    (pure (xc.1, L.set xc.2 σ) : SubProbability (a × s))

/-- Given `Adv : ProgramDenotation s a` confined to `L`'s range, factor it through an
    inner program `ProgramDenotation c a`. The construction picks an arbitrary state
    to "pad" the inner input; `factor_of_inRange` shows this padding doesn't
    matter when `Adv.inRange L.range`. -/
noncomputable def _root_.GaudisCrypt.Lens.factor {c s : Type u} {a : Type v} [Nonempty s]
    (L : Lens c s) (Adv : ProgramDenotation s a) : ProgramDenotation c a := fun c₀ =>
  Adv (L.set c₀ (Classical.arbitrary s)) >>= fun (xσ : a × s) =>
    (pure (xσ.1, L.get xσ.2) : SubProbability (a × c))

/-- SubProbability bind is associative. -/
lemma SubProbability.bind_assoc' {α β γ : Type u}
    (μ : SubProbability α) (g : α → SubProbability β) (h' : β → SubProbability γ) :
    (μ >>= g) >>= h' = μ >>= fun x => g x >>= h' := by
  apply Subtype.ext
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSpace β := ⊤
  letI : MeasurableSpace γ := ⊤
  exact MeasureTheory.Measure.bind_bind
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable

/-- **`ProgramDenotation.uniform` commutes with any program**. Because `ProgramDenotation.uniform`
    is state-preserving and produces an independent sample, it can be hoisted
    out of any preceding bind (and its output passed through to the
    continuation). The result of the preceding program is discarded.

    Generalises `adv_commutes_uniform` (formerly in `RO.lean`) to arbitrary
    programs and return types — the proof never used RO-specific facts. -/
theorem ProgramDenotation.bind_uniform_comm {s : Type u} {α β a : Type v} [Fintype α] [Nonempty α]
    (p : ProgramDenotation s β) (k : α → ProgramDenotation s a) :
    (p >>= fun _ => (ProgramDenotation.uniform : ProgramDenotation s α) >>= k)
    = (ProgramDenotation.uniform >>= fun y => p >>= fun _ => k y) := by
  apply ProgramDenotation.ext_of_wp
  intro f
  funext σ
  simp only [wp_bind, wp_uniform]
  change (p σ).expected (fun x => ∑ y, (k y).wp f x.2 / (Fintype.card α : ENNReal))
      = ∑ y, (p σ).expected (fun x => (k y).wp f x.2) / (Fintype.card α : ENNReal)
  simp only [SubProbability.expected]
  letI : MeasurableSpace (β × s) := ⊤
  rw [MeasureTheory.lintegral_finset_sum _ (fun _ _ => measurable_from_top)]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [div_eq_mul_inv]
  exact MeasureTheory.lintegral_mul_const _ measurable_from_top

/-- `wp` of a lifted program: run `P` on the `L`-content and re-set the result. -/
theorem ProgramDenotation.wp_lift {c s : Type u} {α : Type v} (L : Lens c s)
    (P : ProgramDenotation c α) (F : ProgramDenotation.Post s α) :
    (L.lift P).wp F = fun σ => P.wp (fun ac => F (ac.1, L.set ac.2 σ)) (L.get σ) := by
  funext σ
  show ((L.lift P) σ).expected F = _
  simp only [Lens.lift, SubProbability.expected_bind, expected_pure]
  rfl

/-- **Lift composes via `chain`.**  Lifting `Q` along `v` and then along `L`
    is lifting `Q` along the composite lens `L ∘ v`. -/
theorem Lens.lift_lift_chain {c s d : Type u} {a : Type v} (L : Lens c s) (v : Lens d c)
    (Q : ProgramDenotation d a) :
    L.lift (v.lift Q) = (L.chain v).lift Q := by
  funext σ
  simp only [Lens.lift, Lens.chain]
  rw [SubProbability.bind_assoc']
  congr 1
  funext xd
  rw [SubProbability.pure_bind]

/-- `wp` of a sampled value (`μ.toProgramDenotation`, the lift of `μ`): it samples its
    return from `μ` and leaves the state untouched. -/
theorem ProgramDenotation.wp_toProgramDenotation {s a : Type*} (μ : SubProbability a) (G :
    ProgramDenotation.Post s a) :
    (SubProbability.toProgramDenotation μ : ProgramDenotation s a).wp G = fun σ => μ.expected (fun x
        => G (x, σ)) := by
  funext σ
  show ((SubProbability.toProgramDenotation μ : ProgramDenotation s a) σ).expected G = _
  change ((μ.hbind fun x => (pure (x, σ) : SubProbability (a × s))).expected G) = _
  rw [SubProbability.expected_hbind]
  simp only [expected_pure]

end GaudisCrypt
