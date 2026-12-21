import GaudisCrypt.Language.Modules

/-!
# Equivalence of modules

`Module.Equiv T m n`: the modules `m` and `n` do the same in every context.  At a procedure type
this is equality (of the procedures, as code: no denotations), at `varset` equality of the
variable sets, at a product it is componentwise, at a functor type it is equivalence of the results
on every (closed) argument.  It differs from equality at functor types only, where the module
calculus has no η: a procedure with holes and its η-expansion `fun X => q[X]` are two normal forms.

* `Module.Equiv` is an equivalence relation (`refl`, `symm`, `trans`).
* At a first-order type it is equality (`Module.Equiv.eq_of_firstOrder`).
* **A context keeps it** (`Module.Equiv.app_congr`): equivalent functors applied to equivalent
  arguments give equivalent modules.  By a logical relation on closed expressions
  (`ModuleExpression.Rel`: related arguments to related results) and its fundamental lemma
  (`ModuleExpression.Rel.fundamental`, by induction on the typing derivation); the relation and
  `Module.Equiv` agree on modules (`Module.equiv_iff_rel`).
* The relation comes in a second, *lax* version that relates any two `varset`s (`Rel true`).  Its
  fundamental lemma says that no context sees the variable sets: a functor applied to two
  arguments that differ only in their `varset`s gives results that differ only in theirs, and the
  same procedure at a procedure type.  `Logic/Representation.lean` uses this.

Used by `Logic/DependsOnlyOn.lean` and `Logic/Representation.lean`.
-/

namespace GaudisCrypt

/-! ## First-order module types -/

/-- First-order module types: products of procedures (and `unit`, `varset`), no functors. -/
def ModuleTypeRep.FirstOrder : ModuleTypeRep → Prop
  | .proc _ => True
  | .unit => True
  | .varset => True
  | .prod a b => a.FirstOrder ∧ b.FirstOrder
  | .arr _ _ => False

/-- Module types with no `varset` anywhere. -/
def ModuleTypeRep.VarsetFree : ModuleTypeRep → Prop
  | .proc _ => True
  | .unit => True
  | .varset => False
  | .prod a b => a.VarsetFree ∧ b.VarsetFree
  | .arr a b => a.VarsetFree ∧ b.VarsetFree

theorem HoleSigs.toModuleTypeRepTuple_firstOrder :
    ∀ holes : HoleSigs, holes.toModuleTypeRepTuple.FirstOrder
  | .empty => trivial
  | .cons _ h => ⟨trivial, HoleSigs.toModuleTypeRepTuple_firstOrder h⟩

theorem HoleSigs.toModuleTypeRepTuple_varsetFree :
    ∀ holes : HoleSigs, holes.toModuleTypeRepTuple.VarsetFree
  | .empty => trivial
  | .cons _ h => ⟨trivial, HoleSigs.toModuleTypeRepTuple_varsetFree h⟩

/-! ## The equivalence -/

/-- **Two modules do the same in every context**: the same procedure at a procedure type, the
same variables at `varset`, componentwise at a product, equivalent results on every (closed)
argument at a functor type.  Equality of normal forms after the substitution; no denotations. -/
def Module.Equiv : (T : ModuleTypeRep) → Module T → Module T → Prop
  | .proc _, m, n => m = n
  | .unit, _, _ => True
  | .varset, m, n => m = n
  | .prod A B, m, n => Module.Equiv A m.fst' n.fst' ∧ Module.Equiv B m.snd' n.snd'
  | .arr A B, m, n => ∀ x : Module A, Module.Equiv B (Module.app' m x) (Module.app' n x)

theorem Module.Equiv.refl : ∀ (T : ModuleTypeRep) (m : Module T), Module.Equiv T m m
  | .proc _, _ => rfl
  | .unit, _ => trivial
  | .varset, _ => rfl
  | .prod A B, _ => ⟨Module.Equiv.refl A _, Module.Equiv.refl B _⟩
  | .arr _ B, _ => fun _ => Module.Equiv.refl B _

theorem Module.Equiv.symm : ∀ (T : ModuleTypeRep) {m n : Module T},
    Module.Equiv T m n → Module.Equiv T n m
  | .proc _, _, _, h => Eq.symm h
  | .unit, _, _, _ => trivial
  | .varset, _, _, h => Eq.symm h
  | .prod A B, _, _, h => ⟨Module.Equiv.symm A h.1, Module.Equiv.symm B h.2⟩
  | .arr _ B, _, _, h => fun x => Module.Equiv.symm B (h x)

theorem Module.Equiv.trans : ∀ (T : ModuleTypeRep) {m n k : Module T},
    Module.Equiv T m n → Module.Equiv T n k → Module.Equiv T m k
  | .proc _, _, _, _, h, h' => Eq.trans h h'
  | .unit, _, _, _, _, _ => trivial
  | .varset, _, _, _, h, h' => Eq.trans h h'
  | .prod A B, _, _, _, h, h' =>
    ⟨Module.Equiv.trans A h.1 h'.1, Module.Equiv.trans B h.2 h'.2⟩
  | .arr _ B, _, _, _, h, h' => fun x => Module.Equiv.trans B (h x) (h' x)

/-- The only module of type `unit`. -/
theorem Module.expression_unit (m : Module .unit) : m.expression = .unit := by
  obtain ⟨e, ht, hn⟩ := m
  cases hn with
  | unit => rfl
  | «proc» => cases ht
  | procHoles => cases ht
  | abs _ => cases ht
  | pair _ _ => cases ht
  | varset => cases ht

/-- A module of type `varset` is a `varset`. -/
theorem Module.exists_expression_varset (m : Module .varset) : ∃ vs, m.expression = .varset vs := by
  obtain ⟨e, ht, hn⟩ := m
  cases hn with
  | varset => exact ⟨_, rfl⟩
  | unit => cases ht
  | «proc» => cases ht
  | procHoles => cases ht
  | abs _ => cases ht
  | pair _ _ => cases ht

/-- At a first-order type, equivalent modules are equal. -/
theorem Module.Equiv.eq_of_firstOrder : ∀ (T : ModuleTypeRep), T.FirstOrder →
    ∀ {m n : Module T}, Module.Equiv T m n → m = n
  | .proc _, _, _, _, h => h
  | .unit, _, m, n, _ =>
    Module.ext ((Module.expression_unit m).trans (Module.expression_unit n).symm)
  | .varset, _, _, _, h => h
  | .prod A B, hT, m, n, h => by
    rw [← Module.pair_fst_snd' (m := m), ← Module.pair_fst_snd' (m := n),
      Module.Equiv.eq_of_firstOrder A hT.1 h.1, Module.Equiv.eq_of_firstOrder B hT.2 h.2]
  | .arr _ _, hT, _, _, _ => hT.elim

/-! ## A context keeps the equivalence

By a logical relation on closed expressions (related arguments to related results), which agrees
with `Module.Equiv` on modules. -/

namespace ModuleExpression

/-- The logical relation: equal normal forms at a procedure type, related results on related
(closed, typed) arguments at a functor type.  At `varset` equal normal forms, unless `lax`, which
relates any two. -/
def Rel (lax : Bool) : ModuleTypeRep → ModuleExpression → ModuleExpression → Prop
  | .proc _, e, e' => e.reduce = e'.reduce
  | .unit, _, _ => True
  | .varset, e, e' => lax = true ∨ e.reduce = e'.reduce
  | .prod A B, e, e' => Rel lax A (.fst e) (.fst e') ∧ Rel lax B (.snd e) (.snd e')
  | .arr A B, e, e' => ∀ x x' : ModuleExpression, x.HasType [] A → x'.HasType [] A →
      Rel lax A x x' → Rel lax B (.app e x) (.app e' x')

theorem Rel.conv {lax : Bool} : ∀ (T : ModuleTypeRep) {e e₁ e' e₁' : ModuleExpression},
    e.reduce = e₁.reduce → e'.reduce = e₁'.reduce → Rel lax T e e' → Rel lax T e₁ e₁'
  | .proc _, _, _, _, _, h, h', hr => (h.symm.trans hr).trans h'
  | .unit, _, _, _, _, _, _, _ => trivial
  | .varset, _, _, _, _, h, h', hr => hr.imp id fun hr => (h.symm.trans hr).trans h'
  | .prod A B, _, _, _, _, h, h', hr =>
    ⟨Rel.conv A (reduce_fst_cong _ _ h) (reduce_fst_cong _ _ h') hr.1,
      Rel.conv B (reduce_snd_cong _ _ h) (reduce_snd_cong _ _ h') hr.2⟩
  | .arr _ B, _, _, _, _, h, h', hr => fun x x' hx hx' hxx =>
    Rel.conv B (reduce_app_congr h rfl) (reduce_app_congr h' rfl) (hr x x' hx hx' hxx)

theorem Rel.reduce_iff {lax : Bool} (T : ModuleTypeRep) (e e' : ModuleExpression) :
    Rel lax T e.reduce e'.reduce ↔ Rel lax T e e' :=
  ⟨Rel.conv T (reduce_idempotent e) (reduce_idempotent e'),
    Rel.conv T (reduce_idempotent e).symm (reduce_idempotent e').symm⟩

theorem Rel.symm {lax : Bool} : ∀ (T : ModuleTypeRep) {e e' : ModuleExpression},
    Rel lax T e e' → Rel lax T e' e
  | .proc _, _, _, h => Eq.symm h
  | .unit, _, _, _ => trivial
  | .varset, _, _, h => h.imp id Eq.symm
  | .prod A B, _, _, h => ⟨Rel.symm A h.1, Rel.symm B h.2⟩
  | .arr A B, _, _, h => fun x x' hx hx' hxx => Rel.symm B (h x' x hx' hx (Rel.symm A hxx))

theorem Rel.trans {lax : Bool} : ∀ (T : ModuleTypeRep) {e₁ e₂ e₃ : ModuleExpression},
    Rel lax T e₁ e₂ → Rel lax T e₂ e₃ → Rel lax T e₁ e₃
  | .proc _, _, _, _, h, h' => Eq.trans h h'
  | .unit, _, _, _, _, _ => trivial
  | .varset, _, _, _, h, h' => h.elim Or.inl fun e => h'.imp id e.trans
  | .prod A B, _, _, _, h, h' => ⟨Rel.trans A h.1 h'.1, Rel.trans B h.2 h'.2⟩
  | .arr A B, _, _, _, h, h' => fun x x' hx hx' hxx =>
    Rel.trans B (h x x hx hx (Rel.trans A hxx (Rel.symm A hxx))) (h' x x' hx hx' hxx)

/-- At a first-order type, related closed expressions have the same normal form; for the lax
relation only at a type without `varset`. -/
theorem Rel.reduce_eq_of_firstOrder {lax : Bool} : ∀ (T : ModuleTypeRep), T.FirstOrder →
    (lax = false ∨ T.VarsetFree) →
    ∀ {x x' : ModuleExpression}, x.HasType [] T → x'.HasType [] T → Rel lax T x x' →
      x.reduce = x'.reduce
  | .proc _, _, _, _, _, _, _, h => h
  | .unit, _, _, x, x', hx, hx', _ =>
    (Module.expression_unit (x.toModule hx)).trans (Module.expression_unit (x'.toModule hx')).symm
  | .varset, _, hV, _, _, _, _, h => by
    rcases hV with rfl | hV
    · exact h.resolve_left Bool.false_ne_true
    · exact hV.elim
  | .prod A B, hT, hV, x, x', hx, hx', h => by
    have ha := Rel.reduce_eq_of_firstOrder A hT.1 (hV.imp id And.left) (.fst hx) (.fst hx') h.1
    have hb := Rel.reduce_eq_of_firstOrder B hT.2 (hV.imp id And.right) (.snd hx) (.snd hx') h.2
    have hm : x.toModule hx = x'.toModule hx' := by
      rw [← Module.pair_fst_snd' (m := x.toModule hx),
        ← Module.pair_fst_snd' (m := x'.toModule hx')]
      have h1 : Module.fst' (x.toModule hx) = Module.fst' (x'.toModule hx') := by
        apply Module.ext
        change (ModuleExpression.fst x.reduce).reduce = (ModuleExpression.fst x'.reduce).reduce
        rw [reduce_fst_inner, reduce_fst_inner, ha]
      have h2 : Module.snd' (x.toModule hx) = Module.snd' (x'.toModule hx') := by
        apply Module.ext
        change (ModuleExpression.snd x.reduce).reduce = (ModuleExpression.snd x'.reduce).reduce
        rw [reduce_snd_inner, reduce_snd_inner, hb]
      rw [h1, h2]
    exact congrArg Module.expression hm
  | .arr _ _, hT, _, _, _, _, _, _ => hT.elim

/-- A substitution with a new first entry. -/
def scons (x : ModuleExpression) (σ : Nat → ModuleExpression) : Nat → ModuleExpression
  | 0 => x
  | n + 1 => σ n

theorem scons_eq (x : ModuleExpression) (σ : Nat → ModuleExpression) :
    (fun n => Nat.rec x (fun k _ => σ k) n) = scons x σ := by
  funext n
  cases n <;> rfl

/-- **The fundamental lemma**: a typed expression, under two substitutions of related closed
expressions, gives related expressions. -/
theorem Rel.fundamental {lax : Bool} {t : ModuleExpression} {Δ : ModuleContext}
    {T : ModuleTypeRep} (h : t.HasType Δ T) :
    ∀ {σ σ' : Nat → ModuleExpression}, HasType.IsSubst Δ [] σ → HasType.IsSubst Δ [] σ' →
      (∀ n (hn : n < Δ.length), Rel lax (Δ[n]) (σ n) (σ' n)) →
      Rel lax T (t.substituteSimultaneously σ) (t.substituteSimultaneously σ') := by
  induction h with
  | «proc» p => intro σ σ' _ _ _; exact rfl
  | procHoles ne p =>
    intro σ σ' _ _ _ x x' hx hx' hxx
    exact reduce_app_congr rfl
      (Rel.reduce_eq_of_firstOrder _ (HoleSigs.toModuleTypeRepTuple_firstOrder _)
        (Or.inr (HoleSigs.toModuleTypeRepTuple_varsetFree _)) hx hx' hxx)
  | «var» n hn => intro σ σ' _ _ hr; exact hr n hn
  | app _ ha ihf iha =>
    intro σ σ' hσ hσ' hr
    exact ihf hσ hσ' hr _ _ (ha.substituteSimultaneously hσ) (ha.substituteSimultaneously hσ')
      (iha hσ hσ' hr)
  | fst _ ihe => intro σ σ' hσ hσ' hr; exact (ihe hσ hσ' hr).1
  | snd _ ihe => intro σ σ' hσ hσ' hr; exact (ihe hσ hσ' hr).2
  | abs _ ihb =>
    intro σ σ' hσ hσ' hr x x' hx hx' hxx
    have key : ∀ (τ : Nat → ModuleExpression) (y b : ModuleExpression),
        (b.substituteSimultaneously (scons y τ)).reduce =
          (ModuleExpression.app (.abs (b.substituteSimultaneously (liftSubst τ))) y).reduce := by
      intro τ y b
      rw [reduce_beta, substitute_substituteSimultaneously_liftSubst, scons_eq]
    have hs : ∀ {τ : Nat → ModuleExpression} {y : ModuleExpression} {A : ModuleTypeRep}
        {Δ : ModuleContext}, HasType.IsSubst Δ [] τ → y.HasType [] A →
          HasType.IsSubst (A :: Δ) [] (scons y τ) := by
      intro τ y A Δ hτ hy n hn
      cases n with
      | zero => simpa [scons] using hy
      | succ k =>
        have hk : k < Δ.length := by simpa using hn
        simpa [scons] using hτ hk
    refine Rel.conv _ (key σ x _) (key σ' x' _) (ihb (hs hσ hx) (hs hσ' hx') ?_)
    intro n hn
    cases n with
    | zero => simpa [scons] using hxx
    | succ k =>
      have hk := Nat.lt_of_succ_lt_succ hn
      simpa [scons] using hr k hk
  | pair _ _ iha ihb =>
    intro σ σ' hσ hσ' hr
    exact ⟨Rel.conv _ (reduce_fst _ _).symm (reduce_fst _ _).symm (iha hσ hσ' hr),
      Rel.conv _ (reduce_snd _ _).symm (reduce_snd _ _).symm (ihb hσ hσ' hr)⟩
  | unit => intro σ σ' _ _ _; trivial
  | varset vs => intro σ σ' _ _ _; exact Or.inr rfl

/-- A closed typed expression is related to itself. -/
theorem Rel.refl_closed {lax : Bool} {e : ModuleExpression} {T : ModuleTypeRep}
    (h : e.HasType [] T) : Rel lax T e e := by
  have hσ : HasType.IsSubst [] [] (fun n => ModuleExpression.var n) :=
    fun {n} hn => absurd hn (by simp)
  have := Rel.fundamental (lax := lax) h hσ hσ (fun n hn => absurd hn (by simp))
  rwa [h.substituteSimultaneously_eq_self (fun n hn => absurd hn (by simp))] at this

end ModuleExpression

open ModuleExpression in
/-- `Module.Equiv` (the same argument on both sides) is the (strict) logical relation. -/
theorem Module.equiv_iff_rel : ∀ (T : ModuleTypeRep) (m n : Module T),
    Module.Equiv T m n ↔ Rel false T m.expression n.expression
  | .proc _, m, n => by
    constructor
    · rintro rfl; rfl
    · intro h
      apply Module.ext
      have h' : m.expression.reduce = n.expression.reduce := h
      rwa [Module.reduce_expression, Module.reduce_expression] at h'
  | .unit, _, _ => Iff.rfl
  | .varset, m, n => by
    constructor
    · rintro rfl; exact Or.inr rfl
    · intro h
      apply Module.ext
      have h' : m.expression.reduce = n.expression.reduce := h.resolve_left Bool.false_ne_true
      rwa [Module.reduce_expression, Module.reduce_expression] at h'
  | .prod A B, m, n => by
    have ha := Module.equiv_iff_rel A (Module.fst' m) (Module.fst' n)
    have hb := Module.equiv_iff_rel B (Module.snd' m) (Module.snd' n)
    constructor
    · intro h
      exact ⟨(Rel.reduce_iff A _ _).mp (ha.mp h.1), (Rel.reduce_iff B _ _).mp (hb.mp h.2)⟩
    · intro h
      exact ⟨ha.mpr ((Rel.reduce_iff A _ _).mpr h.1), hb.mpr ((Rel.reduce_iff B _ _).mpr h.2)⟩
  | .arr A B, m, n => by
    constructor
    · intro h x x' hx hx' hxx
      have h1 : Rel false B (.app m.expression x) (.app m.expression x') :=
        Rel.refl_closed m.typed x x' hx hx' hxx
      have h2 : Rel false B (.app m.expression x') (.app n.expression x') := by
        have := (Module.equiv_iff_rel B _ _).mp (h (x'.toModule hx'))
        refine Rel.conv B ?_ ?_ this
        · change (ModuleExpression.app m.expression x'.reduce).reduce.reduce = _
          rw [reduce_idempotent, reduce_app_right]
        · change (ModuleExpression.app n.expression x'.reduce).reduce.reduce = _
          rw [reduce_idempotent, reduce_app_right]
      exact Rel.trans B h1 h2
    · intro h x
      refine (Module.equiv_iff_rel B _ _).mpr ?_
      exact (Rel.reduce_iff B _ _).mpr
        (h x.expression x.expression x.typed x.typed (Rel.refl_closed x.typed))

open ModuleExpression in
/-- **A context keeps `Equiv`**: equivalent functors applied to equivalent arguments give
equivalent modules, at every type. -/
theorem Module.Equiv.app_congr {A B : ModuleTypeRep} {C C' : Module (.arr A B)}
    {M N : Module A}
    (hC : Module.Equiv (.arr A B) C C') (h : Module.Equiv A M N) :
    Module.Equiv B (Module.app' C M) (Module.app' C' N) :=
  (Module.equiv_iff_rel B _ _).mpr ((Rel.reduce_iff B _ _).mpr
    ((Module.equiv_iff_rel (.arr A B) C C').mp hC _ _ M.typed N.typed
      ((Module.equiv_iff_rel A M N).mp h)))

end GaudisCrypt
