import GaudisCrypt.Logic.EagerBridge
import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.ECInline
import GaudisCrypt.Logic.ECLoop
import GaudisCrypt.Logic.ECConseq
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.ECWhile
import GaudisCrypt.Logic.ECWhileRel
import GaudisCrypt.Logic.ECCallEquiv
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.CallSpec
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Lib.EC.List
import GaudisCrypt.Logic.PRHLWp

/-!
# EasyCrypt's iteration of a procedure over a list (`theories/looping/IterProc.eca`)

The abstract type `t` is a section variable, so a `clone` is an application.  Only what ported
developments use is here.

`Iter(O).iter l` calls `O.f` on the elements of `l` in order.

* `iter_ll` and `iter_inv` express losslessness and preservation of an invariant.
* `iter_cat` splits a list into two passes. When adjacent calls commute, `iter_perm` and
  `iter1_perm` allow reordering the list while preserving agreement on the oracle globals.
-/

namespace GaudisCrypt.EC.IterProc

open GaudisCrypt GaudisCrypt.EC

variable (t : Type) [Inhabited t]

moduletype Orcl {
  proc f (x : t) -> Unit;
}

module Iter using (O : Orcl t) {
  proc iter (l : List t) : Unit {
    while (!(List.isEmpty $l)) {
      _ <- call O.f (head (default : t) $l);
      l <- drop 1 $l;
    }
    return ()
  };
  proc iters (l1 : List t, l2 : List t) : Unit {
    _ <- call (Module.app (Iter.iter t) O) ($l1);
    _ <- call (Module.app (Iter.iter t) O) ($l2);
    return ()
  };
  proc iter_1s (x : t, l : List t) : Unit {
    _ <- call O.f ($x);
    _ <- call (Module.app (Iter.iter t) O) ($l);
    return ()
  };
  proc iter_12 (t1 : t, t2 : t) : Unit {
    _ <- call O.f ($t1);
    _ <- call O.f ($t2);
    return ()
  };
  proc iter_21 (t1 : t, t2 : t) : Unit {
    _ <- call O.f ($t2);
    _ <- call O.f ($t1);
    return ()
  };
}

variable {t : Type} [Inhabited t]
variable (O : Orcl t)

/-- EC's `iter_ll`. -/
theorem iter_ll (hf : islossless (Orcl.f t O)) :
    islossless (Module.app (Iter.iter t) O) := by
  phoare_proc
  phoare_while True (List.length §l)
  · intro k; stmt_wp; phoare_call hf
    rw [phoareStmt_skip_iff]; simp_reads
    rintro σ ⟨h, rfl⟩
    apply indicatorE_of; intro v g
    have shorter (l : List t) (hne : (!l.isEmpty) = true) :
        (drop 1 l).length < l.length := by cases l <;> simp_all [drop]
    exact shorter _ h
  phoare_auto

/-- EC's `iter_inv`. -/
theorem iter_inv (P : t → Prop) (Inv : VariableAssignment → VariableAssignment → Prop)
    (hf : equiv[ (Orcl.f t O) (x) ~ (Orcl.f t O) (x) :
      ={x} ∧ P §x{1} ∧ Inv §allGlobals{1} §allGlobals{2} ==>
      Inv §allGlobals{1} §allGlobals{2} ]) :
    equiv[ (Module.app (Iter.iter t) O) (l) ~ (Module.app (Iter.iter t) O) (l) :
      ={l} ∧ (∀ x ∈ §l{1}, P x) ∧ Inv §allGlobals{1} §allGlobals{2} ==>
      Inv §allGlobals{1} §allGlobals{2} ] := by
  equiv_proc
  equiv_while (={l} ∧ (∀ x ∈ §l{1}, P x) ∧ Inv §allGlobals{1} §allGlobals{2})
  · stmt_wp; equiv_call hf; equiv_auto
    rintro _ _ l _ ⟨⟨rfl, hp, hi⟩, hl, _⟩
    cases l with
    | nil => simp at hl
    | cons x xs => simp_all [head, drop]; exact hp.1
  · equiv_auto

theorem iters_ll (hf : islossless (Orcl.f t O)) :
    islossless (Module.app (Iter.iters t) O) := by
  phoare_proc; phoare_call (iter_ll O hf); phoare_call (iter_ll O hf); phoare_auto

theorem iter_1s_ll (hf : islossless (Orcl.f t O)) :
    islossless (Module.app (Iter.iter_1s t) O) := by
  phoare_proc; phoare_call (iter_ll O hf); phoare_call hf; phoare_auto

/-! ## Splitting and permuting iterations

The proof works for any observation of the state whose equality is preserved by `O.f`.
EasyCrypt's statements use `glob O`. The eager proof uses the identity observation so it
can rewrite the complete state after resampling. Both use the same permutation argument.
-/

section Invariant

variable {α : Type*} (view : VariableAssignment → α)
    (hf : equiv[ (Orcl.f t O) (x) ~ (Orcl.f t O) (x) :
      ={x} ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ])

include hf

theorem iter_cat_view :
    equiv[ (Module.app (Iter.iter t) O) (l) ~ (Module.app (Iter.iters t) O) (l1, l2) :
      view §allGlobals{1} = view §allGlobals{2} ∧ §l{1} = §l1{2} ++ §l2{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ] := by
  equiv_proc
  stmt_inline*
  equiv_exists* §l2{2}
  intro ys
  stmt_splitwhile{1} 1 : List.length §l > ys.length
  equiv_while (view §allGlobals{1} = view §allGlobals{2} ∧ §l{1} = §l3{2})
  · stmt_wp; equiv_call hf; equiv_auto
  stmt_wp
  equiv_while (view §allGlobals{1} = view §allGlobals{2} ∧ §l{1} = §l0{2} ++ ys ∧ §l2{2} = ys)
  · stmt_wp; equiv_call hf; equiv_auto
    rintro _ _ _ xs _ ⟨⟨hg, rfl, rfl⟩, _, hn⟩
    cases xs with
    | nil => simp at hn
    | cons x xs => cases xs <;> simp [hg, head, drop] <;> rfl
  equiv_auto
  rintro _ _ _ _ _ xs _ _ _ ⟨⟨hg, rfl⟩, rfl⟩
  constructor
  · cases xs <;> simp [hg]
  · rintro _ _ _ _ ⟨hg, hl, hy⟩ _ hn
    simp at hn
    simp [hl, hn, hy, hg]
    exact fun _ _ h _ _ _ => h

theorem iter_1s_eq :
    equiv[ (Module.app (Iter.iter_1s t) O) (x, l) ~ (Module.app (Iter.iter t) O) (l) :
      §l{2} = §x{1} :: §l{1} ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ] := by
  equiv_proc
  stmt_rcondt{2} 1
  · hoare_auto
  stmt_inline{1} 1
  equiv_while (§l0{1} = §l{2} ∧ view §allGlobals{1} = view §allGlobals{2})
  · stmt_wp; equiv_call hf; equiv_auto
  stmt_wp; equiv_call hf; equiv_auto
  rintro _ _ _ _ _ ⟨rfl, h⟩
  exact ⟨⟨rfl, h⟩, fun _ _ _ _ hi => ⟨⟨⟨rfl, hi⟩, rfl⟩, fun _ _ hp _ _ => hp.2⟩⟩

theorem iter_12_eq :
    equiv[ (Module.app (Iter.iter_12 t) O) (t1, t2) ~ (Module.app (Iter.iter t) O) (l) :
      §l{2} = [§t1{1}, §t2{1}] ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ] := by
  equiv_proc
  stmt_rcondt{2} 1
  · hoare_auto
  stmt_rcondt{2} 3
  · intro; stmt_wp; hoare_call; hoare_auto; rintro _ _ ⟨rfl, _⟩; intros; rfl
  stmt_rcondf{2} 5
  · intro; stmt_wp; hoare_call; stmt_wp; hoare_call; hoare_auto; rintro _ _ ⟨rfl, _⟩; intros; rfl
  stmt_wp; equiv_call hf; stmt_wp; equiv_call hf; equiv_auto
  rintro _ _ _ _ _ ⟨rfl, h⟩
  exact ⟨⟨rfl, h⟩, fun _ _ _ _ hi => ⟨⟨rfl, hi⟩, fun _ _ _ _ h => h⟩⟩

theorem iter_21_eq :
    equiv[ (Module.app (Iter.iter_21 t) O) (t1, t2) ~ (Module.app (Iter.iter t) O) (l) :
      §l{2} = [§t2{1}, §t1{1}] ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ] := by
  equiv_proc
  stmt_rcondt{2} 1
  · hoare_auto
  stmt_rcondt{2} 3
  · intro; stmt_wp; hoare_call; hoare_auto; rintro _ _ ⟨rfl, _⟩; intros; rfl
  stmt_rcondf{2} 5
  · intro; stmt_wp; hoare_call; stmt_wp; hoare_call; hoare_auto; rintro _ _ ⟨rfl, _⟩; intros; rfl
  stmt_wp; equiv_call hf; stmt_wp; equiv_call hf; equiv_auto
  rintro _ _ _ _ _ ⟨rfl, h⟩
  exact ⟨⟨rfl, h⟩, fun _ _ _ _ hi => ⟨⟨rfl, hi⟩, fun _ _ _ _ h => h⟩⟩

variable (comm : equiv[
    (Module.app (Iter.iter_12 t) O) (t1, t2) ~ (Module.app (Iter.iter_21 t) O) (t1, t2) :
      ={t1, t2} ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ])

include comm

/-- Induct on the permutation. For a common head, factor out one call. For a swap,
split off the first two calls and apply commutation to that prefix. -/
private theorem perm_fixed {xs ys : List t} (hp : xs.Perm ys) :
    equiv[ (Module.app (Iter.iter t) O) (l) ~ (Module.app (Iter.iter t) O) (l) :
      §l{1} = xs ∧ §l{2} = ys ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ] := by
  have self := iter_inv O (fun _ => True) (fun g h => view g = view h)
    (prhlProc_conseq hf (fun _ _ _ _ h => ⟨h.1, h.2.2⟩) (fun _ _ _ _ h => h))
  induction hp with
  | nil =>
    exact prhlProc_conseq self (fun _ _ _ _ h =>
      ⟨h.1.trans h.2.1.symm, fun _ _ => trivial, h.2.2⟩) (fun _ _ _ _ h => h)
  | @cons x xs ys _ ih =>
    have step : equiv[
        (Module.app (Iter.iter_1s t) O) (x, l) ~ (Module.app (Iter.iter_1s t) O) (x, l) :
        ={x} ∧ §l{1} = xs ∧ §l{2} = ys ∧ view §allGlobals{1} = view §allGlobals{2} ==>
        view §allGlobals{1} = view §allGlobals{2} ] := by
      equiv_proc; equiv_call ih; equiv_call hf; equiv_auto
    have e := iter_1s_eq O view hf
    refine prhlProc_conseq (e.symm.trans (step.trans e)) ?_ ?_
    · exact fun _ g _ h ⟨hl, hr, he⟩ =>
        ⟨(x, xs), g, ⟨hl, rfl⟩, (x, ys), h, ⟨rfl, rfl, rfl, he⟩, hr, rfl⟩
    · exact fun _ _ _ _ ⟨_, _, h, _, _, h', h''⟩ => h.symm.trans (h'.trans h'')
  | swap x y xs =>
    have pair : equiv[ (Module.app (Iter.iter t) O) (l) ~ (Module.app (Iter.iter t) O) (l) :
        §l{1} = [y, x] ∧ §l{2} = [x, y] ∧ view §allGlobals{1} = view §allGlobals{2} ==>
        view §allGlobals{1} = view §allGlobals{2} ] := by
      refine prhlProc_conseq ((iter_12_eq O view hf).symm.trans
        (comm.trans (iter_21_eq O view hf))) ?_ ?_
      · exact fun _ g _ h ⟨hl, hr, he⟩ =>
          ⟨(y, x), g, ⟨hl, rfl⟩, (y, x), h, ⟨⟨rfl, rfl⟩, he⟩, hr, rfl⟩
      · exact fun _ _ _ _ ⟨_, _, h, _, _, h', h''⟩ => h.symm.trans (h'.trans h'')
    have step : equiv[
        (Module.app (Iter.iters t) O) (l1, l2) ~ (Module.app (Iter.iters t) O) (l1, l2) :
        §l1{1} = [y, x] ∧ §l1{2} = [x, y] ∧ ={l2} ∧ view §allGlobals{1} = view §allGlobals{2} ==>
        view §allGlobals{1} = view §allGlobals{2} ] := by
      equiv_proc; equiv_call self; equiv_call pair; equiv_auto
    have e := iter_cat_view O view hf
    refine prhlProc_conseq (e.trans (step.trans e.symm)) ?_ ?_
    · exact fun _ g _ h ⟨hl, hr, he⟩ =>
        ⟨([y, x], xs), g, ⟨rfl, hl⟩, ([x, y], xs), h, ⟨rfl, rfl, rfl, he⟩, rfl, hr⟩
    · exact fun _ _ _ _ ⟨_, _, h, _, _, h', h''⟩ => h.trans (h'.trans h''.symm)
  | @trans xs ys zs _ _ ih ih' =>
    refine prhlProc_conseq (ih.trans ih') ?_ ?_
    · exact fun _ g _ _ h => ⟨ys, g, ⟨h.1, rfl, rfl⟩, rfl, h.2⟩
    · exact fun _ _ _ _ ⟨_, _, h, h'⟩ => h.trans h'

theorem iter_perm_view :
    equiv[ (Module.app (Iter.iter t) O) (l) ~ (Module.app (Iter.iter t) O) (l) :
      (§l{1}).Perm §l{2} ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ] := by
  intro xs ys g₁ g₂ h
  exact perm_fixed O view hf comm h.1 xs ys g₁ g₂ ⟨rfl, rfl, h.2⟩

theorem iter1_perm_view :
    equiv[ (Module.app (Iter.iter_1s t) O) (x, l) ~ (Module.app (Iter.iter t) O) (l) :
      (§x{1} :: §l{1}).Perm §l{2} ∧ view §allGlobals{1} = view §allGlobals{2} ==>
      view §allGlobals{1} = view §allGlobals{2} ] := by
  refine prhlProc_conseq ((iter_1s_eq O view hf).trans (iter_perm_view O view hf comm)) ?_ ?_
  · exact fun a g _ _ h => ⟨a.1 :: a.2, g, ⟨rfl, rfl⟩, h⟩
  · exact fun _ _ _ _ ⟨_, _, h, h'⟩ => h.trans h'

end Invariant

private theorem oracle_self :
    equiv[ (Orcl.f t O) (x) ~ (Orcl.f t O) (x) : ={x} ∧ ={glob O} ==> ={glob O} ] := by
  equiv_proc_to_stmt; equiv_call (_ : True); equiv_auto

theorem iter_cat :
    equiv[ (Module.app (Iter.iter t) O) (l) ~ (Module.app (Iter.iters t) O) (l1, l2) :
      ={glob O} ∧ §l{1} = §l1{2} ++ §l2{2} ==> ={glob O} ] :=
  iter_cat_view O (Module.glob O).get (oracle_self O)

variable (iter2_eq : equiv[
    (Module.app (Iter.iter_12 t) O) (t1, t2) ~ (Module.app (Iter.iter_21 t) O) (t1, t2) :
      ={glob O, t1, t2} ==> ={glob O} ])

include iter2_eq in
theorem iter_perm :
    equiv[ (Module.app (Iter.iter t) O) (l) ~ (Module.app (Iter.iter t) O) (l) :
      (§l{1}).Perm §l{2} ∧ ={glob O} ==> ={glob O} ] :=
  iter_perm_view O (Module.glob O).get (oracle_self O)
    (prhlProc_conseq iter2_eq (fun _ _ _ _ h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => h))

include iter2_eq in
theorem iter1_perm :
    equiv[ (Module.app (Iter.iter_1s t) O) (x, l) ~ (Module.app (Iter.iter t) O) (l) :
      (§x{1} :: §l{1}).Perm §l{2} ∧ ={glob O} ==> ={glob O} ] :=
  iter1_perm_view O (Module.glob O).get (oracle_self O)
    (prhlProc_conseq iter2_eq (fun _ _ _ _ h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => h))

/-! ## Rewriting resampling programs

These equations connect the relational lemmas to the composite programs in `PROM`.
Only the empty loop and the two calls in `iter_1s` need evaluation.
-/

theorem Iter.iter_nil :
    procedureDenotation (Module.app (Iter.iter t) O).procedure [] = pure () := by
  rw [Iter.iter.apply_simp, Module.procedure_proc']
  funext g
  simp only [procedureDenotation, ProcedureWithHoles.instantiate, Iter.iter.procedure,
    StmtWithHoles.instantiate]
  rw [programDenotation_while_of_false]
  · rw [SubProbability.pure_hbind]; rfl
  · simp [ProcedureWithHoles.initLocals, VariableAssignment.setParams, localVarLens]
    exact (varLens (VariableName.mk "l" (List t))).set_get _ _

theorem Iter.iter_1s_denotation (x : t) (xs : List t) :
    procedureDenotation (Module.app (Iter.iter_1s t) O).procedure (x, xs) =
      (procedureDenotation (Orcl.f t O).procedure x >>= fun _ =>
        procedureDenotation (Module.app (Iter.iter t) O).procedure xs) := by
  rw [Iter.iter_1s.apply_simp, Module.procedure_proc']
  funext g
  refine SubProbability.ext_of_expected fun F => ?_
  rw [procedureDenotation]
  simp only [ProcedureWithHoles.instantiate, Iter.iter_1s.procedure,
    StmtWithHoles.instantiate, programDenotation_seq, ProgramDenotation.bind_apply,
    programDenotation_hcall_apply, SubProbability.expected_hbind, SubProbability.expected_bind,
    expected_pure]
  simp_reads
  simp only [ProcedureWithHoles.initLocals, VariableAssignment.setParams,
    HoleSigs.Instantiation.lookup]
  let X := varLens (VariableName.mk "x" t)
  let L := varLens (VariableName.mk "l" (List t))
  have : Lens.Disjoint L X := varLens_disjoint fun h => by
    have : "l" = "x" := congrArg VariableName.name h
    contradiction
  have hx : X.get (L.set xs (X.set x VariableAssignment.init)) = x :=
    (X.get_of_disjoint_set L _ _).trans (X.set_get _ _)
  have hl := L.set_get (X.set x VariableAssignment.init) xs
  change (procedureDenotation (Orcl.f t O).procedure
    (X.get (L.set xs (X.set x VariableAssignment.init))) g).expected
    (fun a => (procedureDenotation (Module.app (Iter.iter t) O).procedure
      (L.get (L.set xs (X.set x VariableAssignment.init))) a.2).expected F) = _
  rw [hx, hl]

theorem iter1_perm_denotation
    (comm : equiv[
      (Module.app (Iter.iter_12 t) O) (t1, t2) ~ (Module.app (Iter.iter_21 t) O) (t1, t2) :
        ={t1, t2} ∧ §allGlobals{1} = §allGlobals{2} ==> §allGlobals{1} = §allGlobals{2} ])
    {x : t} {l l₂ : List t} (h : (x :: l).Perm l₂) :
    (procedureDenotation (Orcl.f t O).procedure x >>= fun _ =>
        procedureDenotation (Module.app (Iter.iter t) O).procedure l) =
      procedureDenotation (Module.app (Iter.iter t) O).procedure l₂ := by
  rw [← Iter.iter_1s_denotation]
  have e := iter1_perm_view O id
    (prhlProc_conseq (prhlProc_refl _) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h.2)) comm
  funext g
  apply ProgramDenotation.eq_of_prhl2_eq
  exact (e (x, l) l₂).conseq (fun _ _ he => ⟨h, he⟩)
    (fun _ _ he => Prod.ext (Subsingleton.elim _ _) he)

end GaudisCrypt.EC.IterProc
