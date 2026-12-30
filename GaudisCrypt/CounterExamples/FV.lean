import GaudisCrypt.Language.Modules.InductiveFunctions
import GaudisCrypt.Attic.DetermFootprint
import GaudisCrypt.Attic.ProgramRange

/-!
# Deterministic footprint operations

In the deterministic model from `Attic/DetermFootprint`, extension and reduction
are monotone but neither preserves binary joins. In particular,
`fv_reduce_sup_counterexample` refutes the inequality required by
`ReducibleGettersSetters.reduce_join` for the usual footprint order.
Gaudí's active model uses probabilistic kernels in `GaudisCrypt/FV.lean`.
-/

open GaudisCrypt

namespace FV

abbrev FV := DetermFootprint VariableAssignment

noncomputable
def fv_getter {a : Type} {s : Type*} (getter : Getter a s) : DetermFootprint s :=
  ProgramDenotation.range (ProgramDenotation.get getter)

noncomputable
def fv_setter {a : Type} {s : Type*} (setter : Setter a s) : DetermFootprint s :=
  ProgramDenotation.range' (ProgramDenotation.set setter)

def fv_reduce {a b} (lens : Lens a b) (range : DetermFootprint b) : DetermFootprint a :=
  DetermFootprint.from { f | ∀ g ∈ range.updates, lens.liftFunction f * g = g * lens.liftFunction f}.centralizer

def fv_extend {a b} (lens : Lens a b) (range : DetermFootprint a) : DetermFootprint b :=
  DetermFootprint.from (lens.liftFunction '' range.updates)

private theorem from_updates {a} (s : Set (Function.End a)) :
    (DetermFootprint.from s).updates = s.centralizer.centralizer := by
  change (Submonoid.centralizer ((Submonoid.centralizer s).carrier) : Set (Function.End a))
      = s.centralizer.centralizer
  rw [Submonoid.coe_centralizer]
  rfl

private theorem closed {a} (r : DetermFootprint a) :
    r.updates.centralizer.centralizer = r.updates :=
  (from_updates r.updates).symm.trans r.double_commutant

private theorem centralizer_from {a} (s : Set (Function.End a)) :
    (DetermFootprint.from s).updates.centralizer = s.centralizer := by
  rw [from_updates, Set.centralizer_centralizer_centralizer]

private theorem centralizer_sup {a} (r s : DetermFootprint a) :
    (r ⊔ s).updates.centralizer = r.updates.centralizer ∩ s.updates.centralizer := by
  change (DetermFootprint.from (r.updates ∪ s.updates)).updates.centralizer = _
  rw [centralizer_from, Set.centralizer_union]

private theorem mem_reduce {a b} (lens : Lens a b) (r : DetermFootprint b) (f : Function.End a) :
    f ∈ (fv_reduce lens r).updates ↔
      ∀ g, lens.liftFunction g ∈ r.updates.centralizer → g * f = f * g := by
  unfold fv_reduce
  rw [from_updates, Set.centralizer_centralizer_centralizer, Set.mem_centralizer_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_centralizer_iff, eq_comm (a := lens.liftFunction _ * _)]

private theorem lift_mul {a b} (lens : Lens a b) (f g : Function.End a) :
    lens.liftFunction (f * g) = lens.liftFunction f * lens.liftFunction g := by
  funext s
  change lens.set (f (g (lens.get s))) s = lens.set (f (lens.get (lens.set (g (lens.get s)) s)))
    (lens.set (g (lens.get s)) s)
  rw [lens.set_get, lens.set_set]

private theorem lift_centralizer {a b} (lens : Lens a b) (r : DetermFootprint a)
    {g : Function.End a} (hg : g ∈ r.updates.centralizer) :
    lens.liftFunction g ∈ (fv_extend lens r).updates.centralizer := by
  rw [fv_extend, centralizer_from, Set.mem_centralizer_iff]
  rintro _ ⟨f, hf, rfl⟩
  rw [← lift_mul, ← lift_mul, Set.mem_centralizer_iff.mp hg f hf]

/-- Every update in the extension is a lift. Commutation with the lifted
centralizer forces its underlying update to belong to the original footprint. -/
theorem fv_extend_updates {a b} (lens : Lens a b) (range : DetermFootprint a) :
    (fv_extend lens range).updates = lens.liftFunction '' range.updates := by
  refine Set.Subset.antisymm ?_ (by
    rw [fv_extend, from_updates]
    exact Set.subset_centralizer_centralizer)
  intro h hh
  have hr : h ∈ lens.range.updates := by
    rw [← closed lens.range]
    rw [fv_extend, from_updates] at hh
    exact Set.centralizer_subset (Set.centralizer_subset
      (Set.image_mono (Set.subset_univ range.updates))) hh
  obtain ⟨f, _, rfl⟩ := hr
  rcases isEmpty_or_nonempty b with hempty | hb
  · exact ⟨id, range.id, funext fun x => isEmptyElim x⟩
  refine ⟨f, ?_, rfl⟩
  rw [← closed range, Set.mem_centralizer_iff]
  intro g hg
  have h := Set.mem_centralizer_iff.mp (lift_centralizer lens range hg) _ hh
  rw [← lift_mul, ← lift_mul] at h
  funext x
  obtain ⟨s, rfl⟩ := get_surjective lens x
  simpa only [Lens.liftFunction, lens.set_get] using congrArg lens.get (congrFun h.symm s)

/-- Reducing a lifted footprint introduces no new updates. -/
theorem fv_reduce_extend {a b} (lens : Lens a b) (r : DetermFootprint a) :
    fv_reduce lens (fv_extend lens r) ≤ r := by
  intro f hf
  rw [← closed r, Set.mem_centralizer_iff]
  exact fun g hg => (mem_reduce lens _ f).mp hf g (lift_centralizer lens r hg)

theorem fv_reduce_mono {a b} (lens : Lens a b) {r s : DetermFootprint b} (h : r ≤ s) :
    fv_reduce lens r ≤ fv_reduce lens s := by
  intro f hf
  exact (mem_reduce lens s f).mpr fun g hg =>
    (mem_reduce lens r f).mp hf g (Set.centralizer_subset h hg)

theorem fv_extend_mono {a b} (lens : Lens a b) {r s : DetermFootprint a} (h : r ≤ s) :
    fv_extend lens r ≤ fv_extend lens s := by
  change (fv_extend lens r).updates ⊆ (fv_extend lens s).updates
  rw [fv_extend_updates, fv_extend_updates]
  exact Set.image_mono h

/-! A marker writes one bit of the focused state into the other component.
An update of the focus commutes with the marker exactly when it preserves that bit. -/

private def mark {a} (p : a → Bool) : Function.End (a × Bool) :=
  fun x => (x.1, p x.1)

private theorem comm_mark {a} (p : a → Bool) (f : Function.End a) :
    Lens.fst.liftFunction f * mark p = mark p * Lens.fst.liftFunction f ↔
      ∀ x, p (f x) = p x := by
  constructor
  · intro h x
    exact congrArg Prod.snd (congrFun h.symm (x, false))
  · intro h
    funext x
    exact Prod.ext rfl (h x.1).symm

private theorem comm_generator {a} {f g : Function.End a} :
    g ∈ (DetermFootprint.from {f}).updates.centralizer ↔ f * g = g * f := by
  rw [centralizer_from, Set.mem_centralizer_iff]
  simp

section Extend

/-- Each reset fixes `none` and sends both present values to the same bit. -/
private def reset (b : Bool) : Function.End (Option Bool)
  | none => none
  | some _ => some b

private def resets (b : Bool) := DetermFootprint.from {reset b}

private lemma reset_preserves_presence (b : Bool) :
    mark Option.isSome ∈ (fv_extend Lens.fst (resets b)).updates.centralizer := by
  rw [fv_extend, centralizer_from, Set.mem_centralizer_iff]
  rintro _ ⟨f, hf, rfl⟩
  have fix (x : Option Bool) (hx : reset b x = x) : f x = x := by
    have hc : (show Function.End (Option Bool) from fun _ => x) ∈ (resets b).updates.centralizer :=
      comm_generator.mpr (funext fun _ => hx)
    exact congrFun (Set.mem_centralizer_iff.mp hc f hf) x
  have hcomm : reset b ∈ (resets b).updates.centralizer := comm_generator.mpr rfl
  rw [comm_mark]
  rintro (_ | x)
  · rw [fix none rfl]
  · have h : f (some b) = reset b (f (some x)) :=
      congrFun (Set.mem_centralizer_iff.mp hcomm f hf) (some x)
    rw [fix (some b) rfl] at h
    cases he : f (some x) with
    | none => rw [he] at h; contradiction
    | some => rfl

/-- The two resets have only one common fixed point. Thus every map commuting
with both fixes `none`, and the constant map to `none` belongs to their join.
It changes the presence bit, whereas both lifted footprints commute with the marker. -/
theorem fv_extend_sup_counterexample :
    ∃ r s : DetermFootprint (Option Bool),
      ¬ fv_extend (Lens.fst (b := Bool)) (r ⊔ s) ≤
        fv_extend Lens.fst r ⊔ fv_extend Lens.fst s := by
  refine ⟨resets false, resets true, ?_⟩
  let erase : Function.End (Option Bool) := fun _ => none
  have he : erase ∈ (resets false ⊔ resets true).updates := by
    rw [← closed, Set.mem_centralizer_iff]
    intro g hg
    rw [centralizer_sup] at hg
    have fix (b : Bool) : reset b (g none) = g none := by
      have h : g ∈ (resets b).updates.centralizer := by
        cases b
        · exact hg.1
        · exact hg.2
      exact congrFun (comm_generator.mp h) none
    have hnone : g none = none := by
      have h := (fix false).trans (fix true).symm
      cases hx : g none with
      | none => rfl
      | some x => simp [hx, reset] at h
    exact funext fun _ => hnone
  intro h
  have hm : mark Option.isSome ∈
      (fv_extend Lens.fst (resets false) ⊔ fv_extend Lens.fst (resets true)).updates.centralizer := by
    rw [centralizer_sup]
    exact ⟨reset_preserves_presence false, reset_preserves_presence true⟩
  have hbad := Set.mem_centralizer_iff.mp (Set.centralizer_subset h hm) _
    (show Lens.fst.liftFunction erase ∈
      (fv_extend (Lens.fst (b := Bool)) (resets false ⊔ resets true)).updates by
      rw [fv_extend_updates]
      exact ⟨erase, he, rfl⟩)
  exact Bool.false_ne_true ((comm_mark _ _).mp hbad (some true))

end Extend

section Reduce

private def marker {a} (p : a → Bool) := DetermFootprint.from {mark p}

private theorem comm_marker {a} (p : a → Bool) (f : Function.End a) :
    Lens.fst.liftFunction f ∈ (marker p).updates.centralizer ↔ ∀ x, p (f x) = p x := by
  rw [marker, comm_generator, eq_comm, comm_mark]

/-- If every fiber of `p` has a fixed-point-free update, an update commuting
with all `p`-preserving maps is the identity. For each `x` we can construct
such a map whose only fixed point is `x`. -/
private theorem reduce_marker {a} (p : a → Bool) (flip : Function.End a)
    (pres : ∀ x, p (flip x) = p x) (move : ∀ x, flip x ≠ x) :
    fv_reduce Lens.fst (marker p) ≤ ⊥ := by
  intro f hf
  suffices f = id by rw [this]; exact DetermFootprint.id _
  funext x
  let g : Function.End a := fun y => if p y = p x then x else flip y
  have hg : Lens.fst.liftFunction g ∈ (marker p).updates.centralizer := by
    refine (comm_marker p g).mpr fun y => ?_
    dsimp [g]
    split
    · rename_i h; exact h.symm
    · exact pres y
  have h : g (f x) = f (g x) := congrFun ((mem_reduce _ _ f).mp hf g hg) x
  rw [show g x = x by simp [g]] at h
  by_cases he : p (f x) = p x
  · simpa [g, he] using h.symm
  · exact (move (f x) (by simpa [g, he] using h)).elim

/-- Each marker alone reduces to bottom, but a focused update commuting
with both must preserve both coordinates. Thus their join reduces to top.
The universe lift allows the example at the state universe of the module evaluator. -/
theorem fv_reduce_sup_counterexample :
    ∃ r s : DetermFootprint (ULift.{1} (Bool × Bool) × Bool),
      ¬ fv_reduce Lens.fst (r ⊔ s) ≤ fv_reduce Lens.fst r ⊔ fv_reduce Lens.fst s := by
  let A := ULift.{1} (Bool × Bool)
  let p : A → Bool := fun x => x.down.1
  let q : A → Bool := fun x => x.down.2
  refine ⟨marker p, marker q, ?_⟩
  have hp := reduce_marker p (fun x => ⟨(p x, !q x)⟩) (fun _ => rfl)
    (fun x h => (Bool.not_eq_self _).mp (congrArg q h))
  have hq := reduce_marker q (fun x => ⟨(!p x, q x)⟩) (fun _ => rfl)
    (fun x h => (Bool.not_eq_self _).mp (congrArg p h))
  let zero : Function.End A := fun _ => ⟨(false, false)⟩
  let one : Function.End A := fun _ => ⟨(true, true)⟩
  have hz : zero ∈ (fv_reduce Lens.fst (marker p ⊔ marker q)).updates := by
    rw [mem_reduce]
    intro g hg
    rw [centralizer_sup] at hg
    have hid : g = id := by
      funext x
      exact ULift.ext (Prod.ext ((comm_marker p g).mp hg.1 x)
        ((comm_marker q g).mp hg.2 x))
    rw [hid]
    rfl
  intro h
  have hbot : zero ∈ (⊥ : DetermFootprint A).updates := (h.trans (sup_le hp hq)) hz
  have hc : one ∈ (⊥ : DetermFootprint A).updates.centralizer := by
    change one ∈ (DetermFootprint.from ∅).updates.centralizer
    rw [centralizer_from, Set.centralizer_empty]
    trivial
  have he := Set.mem_centralizer_iff.mp hc zero hbot
  exact Bool.false_ne_true (congrArg p (congrFun he ⟨(false, false)⟩))

end Reduce

noncomputable
def fvInductiveFunctionGS : InductiveFunctionGettersSetters DetermFootprint where
  nothing := ⊥
  join := (· ⊔ ·)
  getter := fv_getter
  setter := fv_setter
  reduce := fv_reduce
  extend := fv_extend

noncomputable
def fvMexpr (m : ModuleExpression) : (DetermFootprint VariableAssignment) :=
  fvInductiveFunctionGS.evalMexpr m

noncomputable
def fv (m : Module t) : FV := fvInductiveFunctionGS.eval m

theorem fv_pair (a : Module A) (b : Module B) :
    fv (.pair a b) = fv a ⊔ fv b :=
    InductiveFunction.pair _ _ _

@[simp]
theorem fv_unit (a : Module .unit) : fv a = ⊥ :=
  InductiveFunction.unit _ _

noncomputable
def fv_proc {sig holes} (proc : ProcedureWithHoles holes sig) :
    DetermFootprint VariableAssignment :=
  fvInductiveFunctionGS.proc proc

noncomputable
def fv_stmt {holes} (stmt : StmtWithHoles holes) : DetermFootprint ProgramState :=
  fvInductiveFunctionGS.stmt stmt

end FV
