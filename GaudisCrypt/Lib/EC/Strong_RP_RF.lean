import GaudisCrypt.Logic.PHoareConseqProc
import GaudisCrypt.Logic.ByPrEquiv
import GaudisCrypt.Logic.ECTransProc
import GaudisCrypt.Logic.FelTactic
import GaudisCrypt.Logic.PrTactics
import GaudisCrypt.Logic.ECInline
import GaudisCrypt.Logic.ECCallUpto
import GaudisCrypt.Lib.EC.StdBigop
import GaudisCrypt.Lib.EC.Mu
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Lib.EC.PRP
import GaudisCrypt.Lib.EC.Dexcepted
import GaudisCrypt.Logic.PRHLWp
import GaudisCrypt.Logic.PHoareWp
import GaudisCrypt.Logic.SyntacticFrame
import GaudisCrypt.Logic.ExpectationCall
import GaudisCrypt.Logic.Representation
import GaudisCrypt.Logic.PHoare
import GaudisCrypt.FV
import GaudisCrypt.Logic.Granular
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Syntax.PrSyntax

/-!
# EasyCrypt's PRP/PRF switching lemma (`theories/crypto/prp_prf/Strong_RP_RF.eca`)

A cloneable theory (`Syntax/Theory.lean`): the types `D`, `K` are section variables, the
operators `uD`, `dK`, `q` with their axioms the fields of `theory_params`, the module variables
(`ARP.coll`, `ARP.m`, `ARP.mi`, `DBounder.FBounder.c`) `module_var`s, and EC's three clones of
`PRP` (`PRPt`, `PRPSec`, `PRPi`) are clones.  A development clones it as in EC:

    clone import Strong_RP_RF as Switching with
      type D <- state, op uD <- dstate, type K <- Unit, op dK <- dunit (), op q <- max_size
      proof * by …

Only what ported developments use is here: `ARP`, `DBounder` and `Conclusion` with its proof.

* The axiom `uD_uf_fu` (EC: `is_uniform uD /\ is_lossless uD /\ is_full uD`) is stated as
  lossless and uniform on the whole type, from which fullness follows (`uD_full`).
* The variable of the section `Upto`'s local module, `PRP_indirect_bad.bad`, is a named slot
  chosen fresh for the distinguisher in `PartialConclusion`.
-/

namespace GaudisCrypt.EC.Strong_RP_RF

open GaudisCrypt GaudisCrypt.EC

variable {D K : Type} [DecidableEq D] [Inhabited D]

/-- EC's `type D.`, `op uD: { D distr | is_uniform uD /\ is_lossless uD /\ is_full uD } as
uD_uf_fu.`, `type K.`, `op dK: { K distr | is_lossless dK } as dK_ll.`,
`op q : { int | 0 <= q } as ge0_q.` -/
theory_params where
  uD : SubProbability D
  uD_uf_fu : uD.1 Set.univ = 1 ∧ ∀ x y, uD.1 {x} = uD.1 {y}
  dK : SubProbability K
  dK_ll : is_lossless dK
  q : ℤ
  ge0_q : 0 ≤ q

/-- `uD` is lossless (part of `uD_uf_fu`). -/
theorem uD_ll : is_lossless uD := uD_uf_fu.1

clone import PRP as PRPt with type D <- D

clone import StrongPRP as PRPSec

clone import RP as PRPi with op dD <- uD rename "RP" as "PRPi"
  proof * by exact uD_ll

module_var ARP.coll : Bool
module_var ARP.m : FMap D D
module_var ARP.mi : FMap D D

-- An "almost random permutation": it keeps track of collisions explicitly.
module ARP : PRP {
  proc init () : Unit {
    ARP.m <- (FMap.empty : FMap D D);
    ARP.mi <- (FMap.empty : FMap D D);
    ARP.coll <- false;
    return ()
  };
  proc f (x : D) : D {
    var y : D;
    if (!(decide (FMap.dom ($ARP.m : FMap D D) $x))) {
      y <$ uD;
      ARP.coll <- $ARP.coll || decide (FMap.rng ($ARP.m : FMap D D) $y);
      ARP.m <- FMap.set $ARP.m $x $y;
      ARP.mi <- FMap.set $ARP.mi $y $x;
    }
    return oget (FMap.get $ARP.m $x)
  };
  proc fi (y : D) : D {
    var x : D;
    if (!(decide (FMap.dom ($ARP.mi : FMap D D) $y))) {
      x <$ uD;
      ARP.coll <- $ARP.coll || decide (FMap.rng ($ARP.mi : FMap D D) $x);
      ARP.m <- FMap.set $ARP.m $x $y;
      ARP.mi <- FMap.set $ARP.mi $y $x;
    }
    return oget (FMap.get $ARP.mi $y)
  };
}

/-! To factor out the difficult step, the PRP is parameterized by a procedure that samples its
output (EC's `Sample_t`), with two instantiations. -/

-- EC's `module type Sample_t = { proc sample(X:D -> bool): D }`
moduletype Sample_t {
  proc sample (X : D → Prop) -> D;
}

module Direct : Sample_t {
  proc sample (X : D → Prop) : D {
    var r : D;
    r <$ dexcepted uD $X;
    return $r
  };
}

open Classical in
module Indirect : Sample_t {
  proc sample (X : D → Prop) : D {
    var r : D;
    r <$ uD;
    if (decide ($X $r)) {
      r <$ dexcepted uD $X;
    }
    return $r
  };
}

section PRPi'

-- EC's `module PRPi'(S : Sample_t)`; its alias `proc init = PRPi.init` is wrapped in a call
module PRPi' using (S : Sample_t) : PRP {
  proc init () : Unit {
    _ <- call (PRP.init PRPi.PRPi) ();
    return ()
  };
  proc f (x : D) : D {
    var r : D;
    if (!(decide (FMap.dom ($PRPi.m : FMap D D) $x))) {
      r <- call S.sample (FMap.rng ($PRPi.m : FMap D D));
      PRPi.m <- FMap.set $PRPi.m $x $r;
      PRPi.mi <- FMap.set $PRPi.mi (oget (FMap.get ($PRPi.m : FMap D D) $x)) $x;
    }
    return oget (FMap.get ($PRPi.m : FMap D D) $x)
  };
  proc fi (x : D) : D {
    var r : D;
    if (!(decide (FMap.dom ($PRPi.mi : FMap D D) $x))) {
      r <- call S.sample (FMap.rng ($PRPi.mi : FMap D D));
      PRPi.mi <- FMap.set $PRPi.mi $x $r;
      PRPi.m <- FMap.set $PRPi.m (oget (FMap.get ($PRPi.mi : FMap D D) $x)) $x;
    }
    return oget (FMap.get ($PRPi.mi : FMap D D) $x)
  };
}

end PRPi'

/-! EC's lossless lemmas (`notin_supportIP`, `excepted_lossless`, `Indirect_ll`,
`PRPi'_Indirect_f_ll`, `PRPi'_Indirect_fi_ll`): only `excepted_lossless` is used downstream
(`ConcreteF`); `uD`'s fullness (`uD_full`) is part of EC's axiom `uD_uf_fu`. -/

/-- `uD` is full (EC's `is_full`, part of `uD_uf_fu`): lossless and uniform, no point has
probability `0`. -/
theorem uD_full (x : D) :
    uD.1 {x} ≠ 0 := by
  intro h0
  have hall : ∀ y, uD.1 {y} = 0 := fun y => (uD_uf_fu.2 y x).trans h0
  have h1 := (uD.toPMF uD_uf_fu.1).tsum_coe
  have : ∑' y, (uD.toPMF uD_uf_fu.1) y = 0 := ENNReal.tsum_eq_zero.mpr fun y => hall y
  rw [this] at h1
  exact zero_ne_one h1

/-- `lemma excepted_lossless (m : (D,D) fmap)`: `uD \ rng m` is lossless when `m` misses a key. -/
theorem excepted_lossless
    (m : FMap D D) (h : ∃ x, ¬ FMap.dom m x) : is_lossless (dexcepted uD (FMap.rng m)) := by
  obtain ⟨y, hy⟩ := FMap.endo_dom_rng m h
  exact dexcepted_ll uD _ uD_uf_fu.1 ⟨y, hy, uD_full y⟩

/-! ### The section `Upto`, with `declare module D <: Distinguisher {-PRPi, -ARP}` -/

/-- The slots of the two oracles, before adding the section's local flag. -/
noncomputable def oracleVars : Finset VariableName :=
  {Lens.globalVarName PRPi.m, Lens.globalVarName PRPi.mi, Lens.globalVarName ARP.coll,
    Lens.globalVarName ARP.m, Lens.globalVarName ARP.mi}

section Upto

/-! The local module's variable `PRP_indirect_bad.bad` is a slot chosen by name
(`badName`). -/
variable (badName : String)

noncomputable abbrev PRP_indirect_bad_bad : Lens Bool VariableAssignment :=
  varLens (VariableName.named Bool badName)

open Classical in
-- EC's `local module PRP_indirect_bad` (it has more procedures than `PRP`: no type annotation, its
-- `PRP` view is `PRP_indirect_bad.asPRP`)
module PRP_indirect_bad {
  proc init () : Unit {
    _ <- call (PRP.init PRPi.PRPi) ();
    PRP_indirect_bad_bad <- false;
    return ()
  };
  proc sample (X : D → Prop) : D {
    var r : D;
    r <$ uD;
    if (decide ($X $r)) {
      PRP_indirect_bad_bad <- true;
      r <$ dexcepted uD $X;
    }
    return $r
  };
  proc f (x : D) : D {
    var r : D;
    if (!(decide (FMap.dom ($PRPi.m : FMap D D) $x))) {
      r <- call PRP_indirect_bad.sample
        (FMap.rng ($PRPi.m : FMap D D));
      PRPi.m <- FMap.set $PRPi.m $x $r;
      PRPi.mi <- FMap.set $PRPi.mi (oget (FMap.get ($PRPi.m : FMap D D) $x)) $x;
    }
    return oget (FMap.get ($PRPi.m : FMap D D) $x)
  };
  proc fi (y : D) : D {
    var r : D;
    if (!(decide (FMap.dom ($PRPi.mi : FMap D D) $y))) {
      r <- call PRP_indirect_bad.sample
        (FMap.rng ($PRPi.mi : FMap D D));
      PRPi.mi <- FMap.set $PRPi.mi $y $r;
      PRPi.m <- FMap.set $PRPi.m (oget (FMap.get ($PRPi.mi : FMap D D) $y)) $y;
    }
    return oget (FMap.get ($PRPi.mi : FMap D D) $y)
  };
}

/-- `PRP_indirect_bad` at the module type `PRP`. -/
noncomputable def PRP_indirect_bad.asPRP : PRP :=
  PRP.mk
    { init := PRP_indirect_bad.init
      f := PRP_indirect_bad.f
      fi := PRP_indirect_bad.fi }


/-- The `f` bullet of EC's `call (_: ARP.coll, !PRP_indirect_bad.bad{1} /\\ ={m,mi}(PRPi,ARP),
(PRP_indirect_bad.bad{1} <=> ARP.coll{2}))` in `pr_PRPi'_Indirect_ARP` (EC's `proc; if; inline *;
swap{1} 1; seq 1 4 …; sp; if{1}`): before the bad event `ARP.coll`, the oracles agree; the bad
event comes with `PRP_indirect_bad.bad` (`excepted_lossless` for the resampling). -/
theorem PRP_indirect_bad_f_ARP_f
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.m] [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi] :
    equiv[ PRP_indirect_bad.f ~ (PRP.f ARP) (x) :
      ¬ §ARP.coll{2} ∧ ={arg} ∧ ¬ §PRP_indirect_bad_bad{1} ∧
        §PRPi.m{1} = §ARP.m{2} ∧ §PRPi.mi{1} = §ARP.mi{2} ==>
      if §ARP.coll{2} then (§PRP_indirect_bad_bad{1} ↔ §ARP.coll{2})
      else ={res} ∧ ¬ §PRP_indirect_bad_bad{1} ∧
        §PRPi.m{1} = §ARP.m{2} ∧ §PRPi.mi{1} = §ARP.mi{2} ] := by
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.m).symm
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.mi).symm
  equiv_proc
  stmt_inline*
  stmt_if
  case guard => intros; simp_all
  case «else» =>
    equiv_skip
    intros; simp_all
  case «then» =>
    stmt_wp
    equiv_seq_last 1 0 : (§r0{1} = §y{2} ∧ §X{1} = (§PRPi.m{1}).rng ∧ §x{1} = §x{2} ∧
      ¬ (§PRPi.m{1}).dom §x{1} ∧ (¬ §PRP_indirect_bad_bad{1} = true ∧
      §PRPi.m{1} = §ARP.m{2} ∧ §PRPi.mi{1} = §ARP.mi{2}) ∧ ¬ §ARP.coll{2} = true)
    · equiv_rnd
      stmt_wp
      equiv_skip
      rintro _ _ _ _ _ _ _ _ ⟨⟨_, rfl, _, rfl, rfl⟩, _⟩
      simp_all
    · stmt_if{1}
      case «then» =>
        stmt_wp{1} 2
        equiv_skip
        rintro σ₁ y₂ x0₂ m₂ mi₂ c₂ ⟨⟨rfl, hX, rfl, hd, ⟨_, rfl, rfl⟩, _⟩, hXr⟩
        refine ⟨?_, fun a _ => ?_⟩
        · rw [← is_lossless_iff_expected, hX]
          exact excepted_lossless _ ⟨_, hd⟩
        · simp only [decide_eq_true_eq] at hXr
          rw [hX] at hXr
          simp [hXr]
      case «else» =>
        equiv_skip
        rintro σ₁ y₂ x0₂ m₂ mi₂ c₂ ⟨⟨rfl, hX, rfl, hd, ⟨hb, rfl, rfl⟩, hc⟩, hXr⟩
        simp only [decide_eq_false_iff_not] at hXr
        rw [hX] at hXr
        simp_all [FMap.get_set_sameE, oget]

/-- The `fi` bullet of that `call`, as `PRP_indirect_bad_f_ARP_f`. -/
theorem PRP_indirect_bad_fi_ARP_fi
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.m] [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi] :
    equiv[ PRP_indirect_bad.fi ~ (PRP.fi ARP) (x) :
      ¬ §ARP.coll{2} ∧ ={arg} ∧ ¬ §PRP_indirect_bad_bad{1} ∧
        §PRPi.m{1} = §ARP.m{2} ∧ §PRPi.mi{1} = §ARP.mi{2} ==>
      if §ARP.coll{2} then (§PRP_indirect_bad_bad{1} ↔ §ARP.coll{2})
      else ={res} ∧ ¬ §PRP_indirect_bad_bad{1} ∧
        §PRPi.m{1} = §ARP.m{2} ∧ §PRPi.mi{1} = §ARP.mi{2} ] := by
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.m).symm
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.mi).symm
  equiv_proc
  stmt_inline*
  stmt_if
  case guard => intros; simp_all
  case «else» =>
    equiv_skip
    intros; simp_all
  case «then» =>
    stmt_wp
    equiv_seq_last 1 0 : (§r0{1} = §x{2} ∧ §X{1} = (§PRPi.mi{1}).rng ∧ §y{1} = §y{2} ∧
      ¬ (§PRPi.mi{1}).dom §y{1} ∧ (¬ §PRP_indirect_bad_bad{1} = true ∧
      §PRPi.m{1} = §ARP.m{2} ∧ §PRPi.mi{1} = §ARP.mi{2}) ∧ ¬ §ARP.coll{2} = true)
    · equiv_rnd
      stmt_wp
      equiv_skip
      rintro _ _ _ _ _ _ _ _ ⟨⟨_, rfl, _, rfl, rfl⟩, _⟩
      simp_all
    · stmt_if{1}
      case «then» =>
        stmt_wp{1} 2
        equiv_skip
        rintro σ₁ y₂ x0₂ m₂ mi₂ c₂ ⟨⟨rfl, hX, rfl, hd, ⟨_, rfl, rfl⟩, _⟩, hXr⟩
        refine ⟨?_, fun a _ => ?_⟩
        · rw [← is_lossless_iff_expected, hX]
          exact excepted_lossless _ ⟨_, hd⟩
        · simp only [decide_eq_true_eq] at hXr
          rw [hX] at hXr
          simp [hXr]
      case «else» =>
        equiv_skip
        rintro σ₁ y₂ x0₂ m₂ mi₂ c₂ ⟨⟨rfl, hX, rfl, hd, ⟨hb, rfl, rfl⟩, hc⟩, hXr⟩
        simp only [decide_eq_false_iff_not] at hXr
        rw [hX] at hXr
        simp_all [FMap.get_set_sameE, oget]

/-- EC's `PRP_indirect_bad.bad ==> PRP_indirect_bad.bad` for `f` (the left oracle keeps `invQ`
once `ARP.coll` holds). -/
theorem PRP_indirect_bad_f_bad [Lens.Disjoint PRP_indirect_bad_bad PRPi.m]
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi] :
    hoare[ PRP_indirect_bad.f : §PRP_indirect_bad_bad ==> §PRP_indirect_bad_bad ] := by
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.m).symm
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.mi).symm
  hoare_proc; stmt_inline*; hoare_auto; ec_progress

/-- `PRP_indirect_bad_f_bad` for `fi`. -/
theorem PRP_indirect_bad_fi_bad [Lens.Disjoint PRP_indirect_bad_bad PRPi.m]
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi] :
    hoare[ PRP_indirect_bad.fi : §PRP_indirect_bad_bad ==> §PRP_indirect_bad_bad ] := by
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.m).symm
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.mi).symm
  hoare_proc; stmt_inline*; hoare_auto; ec_progress

/-- `ARP.f` keeps `ARP.coll` and `invQ` (EC's `move=> &1; proc; if; auto`). -/
theorem ARP_f_coll (b : Bool) :
    hoare[ (PRP.f ARP) (x) : §ARP.coll ∧ (b = true ↔ §ARP.coll) ==>
      §ARP.coll ∧ (b = true ↔ §ARP.coll) ] := by
  hoare_proc; hoare_auto; ec_progress

/-- `ARP_f_coll` for `fi`. -/
theorem ARP_fi_coll (b : Bool) :
    hoare[ (PRP.fi ARP) (x) : §ARP.coll ∧ (b = true ↔ §ARP.coll) ==>
      §ARP.coll ∧ (b = true ↔ §ARP.coll) ] := by
  hoare_proc; hoare_auto; ec_progress

/-- `ARP.f` is lossless. -/
theorem ARP_f_ll : islossless (PRP.f ARP) := by
  phoare_proc; phoare_auto; ec_progress; exact (is_lossless_iff_expected _).mp uD_ll

/-- `ARP.fi` is lossless. -/
theorem ARP_fi_ll : islossless (PRP.fi ARP) := by
  phoare_proc; phoare_auto; ec_progress; exact (is_lossless_iff_expected _).mp uD_ll

/-- `PRP_indirect_bad.f` is lossless (EC: `seq 2: (X = rng PRPi.m /\\ x \\notin PRPi.m) …`,
`excepted_lossless`). -/
theorem PRP_indirect_bad_f_ll : islossless PRP_indirect_bad.f := by
  phoare_proc; stmt_inline*; phoare_auto
  intro m x
  split
  · rename_i h
    have he := (is_lossless_iff_expected _).mp (excepted_lossless m ⟨x, by simpa using h⟩)
    simp [he, (is_lossless_iff_expected _).mp uD_ll]
  · rfl

/-- `PRP_indirect_bad.fi` is lossless. -/
theorem PRP_indirect_bad_fi_ll : islossless PRP_indirect_bad.fi := by
  phoare_proc; stmt_inline*; phoare_auto
  intro m x
  split
  · rename_i h
    have he := (is_lossless_iff_expected _).mp (excepted_lossless m ⟨x, by simpa using h⟩)
    simp [he, (is_lossless_iff_expected _).mp uD_ll]
  · rfl


/-- EC's up-to-bad call. The tables agree before a collision and the two flags
agree afterwards. Both instantiations of the distinguisher are lossless. -/
theorem pr_PRPi'_Indirect_ARP_equiv [Countable D]
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.m] [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi]
    [Lens.Disjoint PRP_indirect_bad_bad ARP.m] [Lens.Disjoint PRP_indirect_bad_bad ARP.mi]
    [Lens.Disjoint PRP_indirect_bad_bad ARP.coll]
    (Dist : Distinguisher) (G : Finset VariableName) (hDG : globalsOfModule Dist ⊆ G)
    (hG : Disjoint G (oracleVars ∪ {VariableName.named Bool badName}))
    (D_ll : ∀ O : SPRP_Oracles, Module.Declared O G →
      islossless O.f → islossless O.fi →
      islossless (Module.app Dist O)) :
    equiv[ IND(PRP_indirect_bad.asPRP, Dist).main ~ IND(ARP, Dist).main :
      §allGlobals{1} = §allGlobals{2} ==>
      (§ARP.coll{2} ∧ (§PRP_indirect_bad_bad{1} ↔ §ARP.coll{2})) ∨
      (={res} ∧ ¬ §PRP_indirect_bad_bad{1} ∧ ¬ §ARP.coll{2}) ] := by
  equiv_proc
  stmt_inline*
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad ARP.coll).symm
  have hd : Disjoint (globalsOfModule Dist) (oracleVars ∪ {VariableName.named Bool badName}) :=
    Disjoint.mono_left hDG hG
  equiv_call (_ : §ARP.coll, ¬ §PRP_indirect_bad_bad{1} ∧ §PRPi.m{1} = §ARP.m{2} ∧
    §PRPi.mi{1} = §ARP.mi{2}, §PRP_indirect_bad_bad{1} ↔ §ARP.coll{2}) (lossless := D_ll)
  · simp only [SPRP_Oracles.f.mk_simp, PRP_indirect_bad.asPRP, PRP.f.mk_simp]
    refine prhlProc_conseq PRP_indirect_bad_f_ARP_f (fun _ _ _ _ h => h) ?_
    intro _ _ _ _; simp_reads; split <;> simp_all
  · rename_i ω hb
    simp only [SPRP_Oracles.f.mk_simp, PRP_indirect_bad.asPRP, PRP.f.mk_simp, hb, iff_true]
    exact PRP_indirect_bad_f_bad
  · simp only [SPRP_Oracles.f.mk_simp, PRP_indirect_bad.asPRP, PRP.f.mk_simp]
    exact PRP_indirect_bad_f_ll
  · rename_i ω
    simp only [SPRP_Oracles.f.mk_simp]
    phoare_conseq ARP_f_ll (ARP_f_coll ω.2.1)
  · simp only [SPRP_Oracles.f.mk_simp]; exact ARP_f_ll
  · simp only [SPRP_Oracles.fi.mk_simp, PRP_indirect_bad.asPRP, PRP.fi.mk_simp]
    refine prhlProc_conseq PRP_indirect_bad_fi_ARP_fi (fun _ _ _ _ h => h) ?_
    intro _ _ _ _; simp_reads; split <;> simp_all
  · rename_i ω hb
    simp only [SPRP_Oracles.fi.mk_simp, PRP_indirect_bad.asPRP, PRP.fi.mk_simp, hb, iff_true]
    exact PRP_indirect_bad_fi_bad
  · simp only [SPRP_Oracles.fi.mk_simp, PRP_indirect_bad.asPRP, PRP.fi.mk_simp]
    exact PRP_indirect_bad_fi_ll
  · rename_i ω
    simp only [SPRP_Oracles.fi.mk_simp]
    phoare_conseq ARP_fi_ll (ARP_fi_coll ω.2.1)
  · simp only [SPRP_Oracles.fi.mk_simp]; exact ARP_fi_ll
  · unfold oracleVars at hd
    equiv_auto; ec_progress

/-- Monitoring the extra flag does not change the result of the game. -/
theorem PRPi'_Indirect_eq [Countable D]
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.m] [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi]
    (Dist : Distinguisher)
    (hd : Disjoint (globalsOfModule Dist)
      {Lens.globalVarName PRPi.m, Lens.globalVarName PRPi.mi, VariableName.named Bool badName})
    (m : VariableAssignment) :
    Pr[ IND(PRPi'(Indirect), Dist).main () @ &m : §res ] =
      Pr[ IND(PRP_indirect_bad.asPRP, Dist).main () @ &m : §res ] := by
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.m).symm
  have := (inferInstance : Lens.Disjoint PRP_indirect_bad_bad PRPi.mi).symm
  byequiv
  equiv_proc
  stmt_inline*
  equiv_call (_ : ={PRPi.m, PRPi.mi})
  · equiv_proc; stmt_inline*; sim
  · equiv_proc; stmt_inline*; sim
  · equiv_auto; ec_progress

/-- EC's `pr_PRPi'_Indirect_ARP`, for a distinguisher whose globals are in a region `G` outside the
oracles' variables, lossless with oracles outside `G` (`G = glob D` is EC's statement; a region
lets `PartialConclusion` apply it to `DBounder(D)`, whose `glob` is not `D`'s). -/
theorem pr_PRPi'_Indirect_ARP_of_region [Countable D]
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.m] [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi]
    [Lens.Disjoint PRP_indirect_bad_bad ARP.m] [Lens.Disjoint PRP_indirect_bad_bad ARP.mi]
    [Lens.Disjoint PRP_indirect_bad_bad ARP.coll]
    (Dist : Distinguisher) (G : Finset VariableName) (hDG : globalsOfModule Dist ⊆ G)
    (hG : Disjoint G (oracleVars ∪ {VariableName.named Bool badName}))
    (D_ll : ∀ O : SPRP_Oracles, Module.Declared O G →
      islossless O.f → islossless O.fi →
      islossless (Module.app Dist O))
    (m : VariableAssignment) :
    |Pr[ IND(PRPi'(Indirect), Dist).main () @ &m : §res ] -
      Pr[ IND(ARP, Dist).main () @ &m : §res ]| ≤
      Pr[ IND(ARP, Dist).main () @ &m : §ARP.coll ] := by
  have heq := PRPi'_Indirect_eq Dist (Disjoint.mono_right
    (by unfold oracleVars; grind) (Disjoint.mono_left hDG hG)) m
  rw [heq]
  have h := pr_PRPi'_Indirect_ARP_equiv Dist G hDG hG D_ll
  refine Procedure.Pr_abs_sub_le_of_prhlProc_upto h
    (bad₁ := fun _ g => PRP_indirect_bad_bad.get g = true) ?_ ?_ rfl
  · rintro r₁ g₁ r₂ g₂ (⟨_, hq⟩ | ⟨_, hb, hc⟩)
    · exact hq
    · exact ⟨fun h => absurd h hb, fun h => absurd h hc⟩
  · rintro r₁ g₁ r₂ g₂ (⟨hc, _⟩ | ⟨rfl, _, _⟩) hnc
    · exact absurd hc hnc
    · exact Iff.rfl

/-- EC's `lemma pr_PRPi'_Indirect_ARP &m`, for `declare module D <: Distinguisher {-PRPi, -ARP}`
with the axiom `D_ll` (the restriction stated against `glob D`; the local module's
variable is a named slot, disjoint from the theory's). -/
theorem pr_PRPi'_Indirect_ARP [Countable D]
    [Lens.Disjoint PRP_indirect_bad_bad PRPi.m] [Lens.Disjoint PRP_indirect_bad_bad PRPi.mi]
    [Lens.Disjoint PRP_indirect_bad_bad ARP.m] [Lens.Disjoint PRP_indirect_bad_bad ARP.mi]
    [Lens.Disjoint PRP_indirect_bad_bad ARP.coll]
    (Dist : Distinguisher)
    (hDg : Disjoint (globalsOfModule Dist) (oracleVars ∪ {VariableName.named Bool badName}))
    (D_ll : ∀ O : SPRP_Oracles, Module.Declared O (globalsOfModule Dist) →
      islossless O.f → islossless O.fi →
      islossless (Module.app Dist O))
    (m : VariableAssignment) :
    |Pr[ IND(PRPi'(Indirect), Dist).main () @ &m : §res ] -
      Pr[ IND(ARP, Dist).main () @ &m : §res ]| ≤
      Pr[ IND(ARP, Dist).main () @ &m : §ARP.coll ] :=
  pr_PRPi'_Indirect_ARP_of_region Dist _ (Finset.Subset.refl _) hDg D_ll m

end Upto

section DBounder

module_var DBounder.FBounder.c : ℤ

-- EC's `DBounder(D, F).FBounder`
module DBounder.FBounder using (F : SPRP_Oracles) : SPRP_Oracles {
  proc f (x : D) : D {
    var r : D;
    r <- default;
    if (decide ($DBounder.FBounder.c < q)) {
      r <- call F.f ($x);
      DBounder.FBounder.c <- $DBounder.FBounder.c + 1;
    }
    return $r
  };
  proc fi (x : D) : D {
    var r : D;
    r <- default;
    if (decide ($DBounder.FBounder.c < q)) {
      r <- call F.fi ($x);
      DBounder.FBounder.c <- $DBounder.FBounder.c + 1;
    }
    return $r
  };
}

-- EC's `DBounder(D : Distinguisher, F : SPRP_Oracles)`, with `D` a Lean parameter so that
-- `DBounder.distinguish Dist` is a `Distinguisher`
set_option linter.gaudisCrypt.using false in
module DBounder (Dist : Distinguisher) using (F : SPRP_Oracles) {
  proc distinguish () : Bool {
    var b : Bool;
    DBounder.FBounder.c <- 0;
    b <- call (Module.app Dist (Module.app DBounder.FBounder F)) ();
    return $b
  };
}

/-- `DBounder.FBounder(O).f` is lossless if `O.f` is (EC: `proc; sp; if; wp; call O_f_ll`). -/
theorem FBounder_f_ll (O : SPRP_Oracles) (hO : islossless O.f) :
    islossless (SPRP_Oracles.f (Module.app DBounder.FBounder O)) := by
  rw [Procedure.isLossless_iff_phoareProc] at hO
  phoare_proc; phoare_auto; phoare_simp [hO]; simp

/-- `DBounder.FBounder(O).fi` is lossless if `O.fi` is. -/
theorem FBounder_fi_ll (O : SPRP_Oracles) (hO : islossless O.fi) :
    islossless (SPRP_Oracles.fi (Module.app DBounder.FBounder O)) := by
  rw [Procedure.isLossless_iff_phoareProc] at hO
  phoare_proc; phoare_auto; phoare_simp [hO]; simp

/-- `DBounder(D)` is lossless with `O` if `D` is with `DBounder.FBounder(O)` (EC's
`call (D_ll (<: DBounder(D,O).FBounder) _ _)` in `PartialConclusion`). -/
theorem DBounder_ll (Dist : Distinguisher) (O : SPRP_Oracles)
    (hll : islossless (Module.app Dist (Module.app DBounder.FBounder O))) :
    islossless (Module.app (DBounder.distinguish Dist) O) := by
  phoare_proc; phoare_call hll; phoare_auto

end DBounder

/-! ### Collision probability

The two procedures share a counter. Each admitted call adds at most one
entry to each table and can collide only with an existing value.
-/

section CollisionProbability

theorem range_bound {d : SubProbability D} (hfu : is_funiform d) (m : FMap D D) (c : ℤ)
    (hc : (m.fdom.card : ℤ) ≤ c) :
    d.expected (fun a => indicatorE (FMap.rng m a)) ≤ (c.toNat : ENNReal) * d.1 {default} := by
  refine (mu_le fun a => indicatorE_le_of_imp ?_).trans ((FMap.mu_rng_le hfu m).trans ?_)
  · rw [FMap.rngE]; rintro ⟨x, hx⟩
    exact ⟨x, (FMap.domE m x).mpr (by rw [hx]; simp), hx⟩
  · gcongr; omega

omit [DecidableEq D] in
theorem collision_sum (d : SubProbability D) (q : ℤ) (hn : 0 ≤ q) :
    ∑ i ∈ Finset.Ico (0 : ℤ) q, (i.toNat : ENNReal) * d.1 {default} ≤
      ENNReal.ofReal (((q ^ 2 - q : ℤ) : ℝ) / 2 * (d.1 {default}).toReal) := by
  have hs := sum_Ico_toNat q.toNat (fun i => (i : ENNReal) * d.1 {default})
  rw [Int.toNat_of_nonneg hn] at hs
  have h : ((∑ i ∈ Finset.range q.toNat, i : ℕ) : ℝ) = ((q ^ 2 - q : ℤ) : ℝ) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Finset.sum_range_id_mul_two]
    rcases hn.eq_or_lt with he | hp
    · simp [← he]
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    rw [show (q.toNat : ℝ) = (q : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn]
    push_cast; ring
  rw [hs, ← Finset.sum_mul, ← Nat.cast_sum, ← h, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (mu_ne_top _ _)]

theorem pr_PRFi_collision [Countable D] (hfu : is_funiform uD)
    (Dist : Distinguisher)
    (hDd : Disjoint (globalsOfModule Dist) {Lens.globalVarName ARP.coll, Lens.globalVarName ARP.m,
      Lens.globalVarName ARP.mi, Lens.globalVarName DBounder.FBounder.c}) (m : VariableAssignment) :
    Pr[ IND(ARP, DBounder.distinguish(Dist)).main () @ &m : §ARP.coll ] ≤
      ((q ^ 2 - q : ℤ) : ℝ) / 2 * (uD.1 {default}).toReal := by
  byphoare (: True ==> _)
  · phoare_proc
    stmt_inline*
    stmt_wp
    fel §DBounder.FBounder.c (fun i => (i.toNat : ENNReal) * uD.1 {default}) q
      §ARP.coll [§DBounder.FBounder.c < q, §DBounder.FBounder.c < q]
      (((FMap.fdom §ARP.m).card : ℤ) ≤ §DBounder.FBounder.c ∧
       ((FMap.fdom §ARP.mi).card : ℤ) ≤ §DBounder.FBounder.c)
    case sum => exact collision_sum uD q ge0_q
    case init => hoare_auto
    case f.step | fi.step =>
      phoare_proc; stmt_inline*; phoare_auto; ec_intro
      rintro ⟨⟨hm, hi⟩, hb, hq⟩
      simp [hq, hb]
      split
      · exact zero_le
      · apply range_bound hfu; assumption
    case f.incr | fi.incr =>
      intro c; hoare_proc; stmt_inline*; hoare_auto; ec_intro
      rintro ⟨⟨hm, hi⟩, _, hq, rfl⟩
      simp only [decide_eq_true_eq, ite_eq_left hq]
      constructor
      · intro _ a _
        refine ⟨⟨?_, ?_⟩, Or.inr (by omega)⟩ <;>
          rw [FMap.fdom_set] <;> apply le_trans (Int.ofNat_le.mpr (Finset.card_insert_le _ _)) <;> omega
      · intro _; exact ⟨⟨by omega, by omega⟩, Or.inr (by omega)⟩
    case f.same | fi.same =>
      intro c; hoare_proc; stmt_inline*; hoare_auto; ec_progress
    case f.keep | fi.keep =>
      hoare_proc; stmt_inline*; hoare_auto; ec_intro
      rintro ⟨⟨hm, hi⟩, hb⟩
      simp only [hb, Bool.true_or, and_true]
      split
      · constructor
        · intro _ a _
          constructor <;> rw [FMap.fdom_set] <;>
            apply le_trans (Int.ofNat_le.mpr (Finset.card_insert_le _ _)) <;> omega
        · intro _; constructor <;> omega
      · exact ⟨hm, hi⟩
  · have : 0 ≤ q ^ 2 - q := by nlinarith
    positivity

end CollisionProbability

section

/-- `PartialConclusion` with `D`'s losslessness over a region `G` containing `D` and outside the
module variables. -/
theorem PartialConclusion_of_region [Countable D]
    (Dist : Distinguisher) (G : Finset VariableName) (hDG : globalsOfModule Dist ⊆ G)
    (hG : Disjoint G (oracleVars ∪ {Lens.globalVarName DBounder.FBounder.c}))
    (D_ll : ∀ O : SPRP_Oracles, Module.Declared O G →
      islossless O.f → islossless O.fi →
      islossless (Module.app Dist O))
    (m : VariableAssignment) :
    |Pr[ IND(PRPi'(Indirect), DBounder.distinguish(Dist)).main () @ &m : §res ] -
      Pr[ IND(ARP, DBounder.distinguish(Dist)).main () @ &m : §res ]| ≤
      ((q ^ 2 - q : ℤ) : ℝ) / 2 * (uD.1 {default}).toReal := by
  -- Choose the local flag outside the region of DBounder(D) and both oracles.
  obtain ⟨badName, hb⟩ := VariableName.exists_fresh Bool
    (G ∪ {Lens.globalVarName DBounder.FBounder.c} ∪ oracleVars)
  obtain ⟨hbc, hbo⟩ := Finset.disjoint_union_left.mp hb
  have fresh {T : Type} (x : Lens T VariableAssignment) {v : VariableName}
      [hx : Lens.IsGlobalVar x v] (hv : v ∈ oracleVars) : Lens.Disjoint PRP_indirect_bad_bad x :=
    Lens.IsGlobalVar.disjoint (v := VariableName.named Bool badName) ⟨rfl, HEq.rfl⟩ hx
      (fun e => Finset.disjoint_singleton_right.mp hbo (e.symm ▸ hv))
  have : Lens.Disjoint PRP_indirect_bad_bad PRPi.m :=
    fresh PRPi.m (by simp [oracleVars, Lens.globalVarName])
  have : Lens.Disjoint PRP_indirect_bad_bad PRPi.mi :=
    fresh PRPi.mi (by simp [oracleVars, Lens.globalVarName])
  have : Lens.Disjoint PRP_indirect_bad_bad ARP.coll :=
    fresh ARP.coll (by simp [oracleVars, Lens.globalVarName])
  have : Lens.Disjoint PRP_indirect_bad_bad ARP.m :=
    fresh ARP.m (by simp [oracleVars, Lens.globalVarName])
  have : Lens.Disjoint PRP_indirect_bad_bad ARP.mi :=
    fresh ARP.mi (by simp [oracleVars, Lens.globalVarName])
  have hDist := Disjoint.mono_left hDG hG
  have hBound : globalsOfModule (DBounder.distinguish Dist) ⊆
      globalsOfModule Dist ∪ {Lens.globalVarName DBounder.FBounder.c} := by fp_disjoint
  have hupto := pr_PRPi'_Indirect_ARP_of_region (DBounder.distinguish Dist)
    (G ∪ {Lens.globalVarName DBounder.FBounder.c})
    (hBound.trans (Finset.union_subset_union hDG subset_rfl))
    (Finset.disjoint_union_right.mpr ⟨by fp_disjoint, hbc⟩)
    (fun O hO hf hfi => DBounder_ll Dist O (D_ll _ (by fp_disjoint)
      (FBounder_f_ll O hf) (FBounder_fi_ll O hfi))) m
  -- `pr_PRFi_collision`
  have hcoll := pr_PRFi_collision uD_uf_fu.2 Dist (by fp_disjoint) m
  exact hupto.trans hcoll

/-- EC's `lemma PartialConclusion (D <: Distinguisher {-PRPi, -ARP, -DBounder}) &m`.  The section
`Upto`'s local variable `PRP_indirect_bad.bad` is chosen fresh, outside `glob D`
too; `pr_PRPi'_Indirect_ARP` is applied to `DBounder(D)` at the region `glob D ⊔ DBounder.c`. -/
theorem PartialConclusion [Countable D]
    (Dist : Distinguisher)
    (hDg : Disjoint (globalsOfModule Dist) (oracleVars ∪ {Lens.globalVarName DBounder.FBounder.c}))
    (D_ll : ∀ O : SPRP_Oracles, Module.Declared O (globalsOfModule Dist) →
      islossless O.f → islossless O.fi →
      islossless (Module.app Dist O))
    (m : VariableAssignment) :
    |Pr[ IND(PRPi'(Indirect), DBounder.distinguish(Dist)).main () @ &m : §res ] -
      Pr[ IND(ARP, DBounder.distinguish(Dist)).main () @ &m : §res ]| ≤
      ((q ^ 2 - q : ℤ) : ℝ) / 2 * (uD.1 {default}).toReal :=
  PartialConclusion_of_region Dist _ (Finset.Subset.refl _) hDg D_ll m
end

/-! ### The section `PRPi_PRPi'_Indirect`

`local clone include Dexcepted.TwoStepSampling with type i <- unit, type t <- D, op dt _ <- uD`
is `dexcepted_indirect` (`Lib/EC/Dexcepted.lean`). -/

section PRPi_PRPi'_Indirect

/-- The direct sampler and the two-step sampler return identically distributed
results by `dexcepted_indirect`. Both procedures use only locals. -/
theorem eq_Direct_Indirect :
    equiv[ (Sample_t.sample Direct) (X) ~ (Sample_t.sample Indirect) (X) :
      ={arg} ==> ={res} ] := by
  bypr (res{1}) (res{2})
  rintro pred m _ m' v rfl
  trans mu1 (dexcepted uD pred) v
  · byphoare (: §X = pred ==> _)
    case hx => exact ENNReal.toReal_nonneg
    phoare_proc; phoare_rnd (pred1 v); phoare_auto
    rintro _ rfl
    exact ⟨mu_pred1 _ _, fun _ _ => Iff.rfl⟩
  · symm
    byphoare (: §X = pred ==> _)
    case hx => exact ENNReal.toReal_nonneg
    phoare_proc; phoare_auto
    rintro X rfl
    rw [mu1, ENNReal.ofReal_toReal (mu_ne_top _ _), mu1_eq_expected]
    conv_rhs => rw [← dexcepted_indirect uD X uD_ll, SubProbability.expected_bind]
    refine congrArg uD.expected (funext fun a => ?_)
    by_cases ha : X a <;> simp [ha, expected_pure, indicatorE]

/-- The first half of EC's `transitivity PRPi'Direct.f` in `eq_PRPi_PRPi'_f_Indirect`:
`PRPi.f ~ PRPi'Direct.f` (EC's `proc; inline *; if; auto`). -/
theorem eq_PRPi_PRPi'_f_Direct :
    equiv[ (PRP.f PRPi.PRPi) (x) ~ (PRP.f (Module.app PRPi' Direct)) (x) :
      ={arg, PRPi.m, PRPi.mi} ==>
      ={res, PRPi.m, PRPi.mi} ] := by
  equiv_proc
  stmt_inline*
  stmt_if
  case guard => intros; simp_all
  case «else» => equiv_auto; intros; simp_all
  case «then» =>
    equiv_auto
    intros; simp_all [FMap.get_set_sameE, oget]

/-- The second half: `PRPi'Direct.f ~ PRPi'Indirect.f` (EC's `proc; if; wp;
call eq_Direct_Indirect`). -/
theorem eq_PRPi'_f_Direct_Indirect :
    equiv[ (PRP.f (Module.app PRPi' Direct)) (x) ~ (PRP.f (Module.app PRPi' Indirect)) (x) :
      ={arg, PRPi.m, PRPi.mi} ==>
      ={res, PRPi.m, PRPi.mi} ] := by
  equiv_proc
  stmt_if
  case guard => intros; simp_all
  case «else» => equiv_auto; intros; simp_all
  case «then» =>
    stmt_wp
    equiv_call eq_Direct_Indirect
    equiv_auto; ec_progress

/-- `eq_PRPi_PRPi'_f_Direct` for `fi`. -/
theorem eq_PRPi_PRPi'_fi_Direct :
    equiv[ (PRP.fi PRPi.PRPi) (x) ~ (PRP.fi (Module.app PRPi' Direct)) (x) :
      ={arg, PRPi.m, PRPi.mi} ==>
      ={res, PRPi.m, PRPi.mi} ] := by
  equiv_proc
  stmt_inline*
  stmt_if
  case guard => intros; simp_all
  case «else» => equiv_auto; intros; simp_all
  case «then» =>
    equiv_auto
    intros; simp_all [FMap.get_set_sameE, oget]

/-- `eq_PRPi'_f_Direct_Indirect` for `fi`. -/
theorem eq_PRPi'_fi_Direct_Indirect :
    equiv[ (PRP.fi (Module.app PRPi' Direct)) (x) ~ (PRP.fi (Module.app PRPi' Indirect)) (x) :
      ={arg, PRPi.m, PRPi.mi} ==>
      ={res, PRPi.m, PRPi.mi} ] := by
  equiv_proc
  stmt_if
  case guard => intros; simp_all
  case «else» => equiv_auto; intros; simp_all
  case «then» =>
    stmt_wp
    equiv_call eq_Direct_Indirect
    equiv_auto; ec_progress

/-- EC's `local equiv eq_PRPi_PRPi'_f_Indirect : PRPi.f ~ PRPi'Indirect.f :
={x, PRPi.m, PRPi.mi} ==> ={res, PRPi.m, PRPi.mi}`, by EC's `transitivity PRPi'Direct.f` (`equiv_trans`). -/
theorem eq_PRPi_PRPi'_f_Indirect :
    equiv[ (PRP.f PRPi.PRPi) (x) ~ (PRP.f (Module.app PRPi' Indirect)) (x) :
      ={arg, PRPi.m, PRPi.mi} ==>
      ={res, PRPi.m, PRPi.mi} ] := by
  equiv_trans (PRP.f (Module.app PRPi' Direct))
    (={arg, PRPi.m, PRPi.mi} ==> ={res, PRPi.m, PRPi.mi})
    (={arg, PRPi.m, PRPi.mi} ==> ={res, PRPi.m, PRPi.mi})
  case hP => exact fun a g _ _ h => ⟨a, g, ⟨rfl, rfl, rfl⟩, h⟩
  case hQ => exact fun _ _ _ _ _ _ h h' => ⟨Eq.trans h.1 h'.1, Eq.trans h.2.1 h'.2.1, Eq.trans h.2.2 h'.2.2⟩
  case h₁ => exact eq_PRPi_PRPi'_f_Direct
  case h₂ => exact eq_PRPi'_f_Direct_Indirect

/-- EC's `local equiv eq_PRPi_PRPi'_fi_Indirect`, as `eq_PRPi_PRPi'_f_Indirect`. -/
theorem eq_PRPi_PRPi'_fi_Indirect :
    equiv[ (PRP.fi PRPi.PRPi) (x) ~ (PRP.fi (Module.app PRPi' Indirect)) (x) :
      ={arg, PRPi.m, PRPi.mi} ==>
      ={res, PRPi.m, PRPi.mi} ] := by
  equiv_trans (PRP.fi (Module.app PRPi' Direct))
    (={arg, PRPi.m, PRPi.mi} ==> ={res, PRPi.m, PRPi.mi})
    (={arg, PRPi.m, PRPi.mi} ==> ={res, PRPi.m, PRPi.mi})
  case hP => exact fun a g _ _ h => ⟨a, g, ⟨rfl, rfl, rfl⟩, h⟩
  case hQ => exact fun _ _ _ _ _ _ h h' => ⟨Eq.trans h.1 h'.1, Eq.trans h.2.1 h'.2.1, Eq.trans h.2.2 h'.2.2⟩
  case h₁ => exact eq_PRPi_PRPi'_fi_Direct
  case h₂ => exact eq_PRPi'_fi_Direct_Indirect

/-- The two sampling implementations agree on the permutation tables. -/
theorem pr_PRPi_PRPi'_Indirect [Countable D] (Dist : Distinguisher)
    (hd : Disjoint (globalsOfModule Dist) {Lens.globalVarName PRPi.m, Lens.globalVarName PRPi.mi})
    (m : VariableAssignment) :
    Pr[ IND(PRPi.PRPi, Dist).main () @ &m : §res ] =
      Pr[ IND(PRPi'(Indirect), Dist).main () @ &m : §res ] := by
  byequiv
  equiv_proc
  stmt_inline*
  equiv_call (_ : ={PRPi.m, PRPi.mi})
  · simp only [SPRP_Oracles.f.mk_simp]; exact eq_PRPi_PRPi'_f_Indirect
  · simp only [SPRP_Oracles.fi.mk_simp]; exact eq_PRPi_PRPi'_fi_Indirect
  · equiv_auto; ec_progress

end PRPi_PRPi'_Indirect

/-- `Conclusion` with `D`'s losslessness over a region `G` containing `D` and outside the module
variables. -/
theorem Conclusion_of_region [Countable D]
    (Dist : Distinguisher) (G : Finset VariableName) (hDG : globalsOfModule Dist ⊆ G)
    (hG : Disjoint G (oracleVars ∪ {Lens.globalVarName DBounder.FBounder.c}))
    (m : VariableAssignment) :
    (∀ O : SPRP_Oracles, Module.Declared O G →
      islossless O.f → islossless O.fi →
      islossless (Module.app Dist O)) →
    |Pr[ IND(PRPi.PRPi, DBounder.distinguish(Dist)).main () @ &m : §res ] -
      Pr[ IND(ARP, DBounder.distinguish(Dist)).main () @ &m : §res ]| ≤
      ((q ^ 2 - q : ℤ) : ℝ) / 2 * (uD.1 {default}).toReal := by
  intro D_ll
  have hDist := Disjoint.mono_left hDG hG
  have heq := pr_PRPi_PRPi'_Indirect (DBounder.distinguish Dist) (by fp_disjoint) m
  rw [heq]
  exact PartialConclusion_of_region Dist G hDG hG D_ll m

/-- The state reserved for the switching game. -/
noncomputable abbrev switchingGameVars : Finset VariableName :=
  oracleVars ∪ {Lens.globalVarName DBounder.FBounder.c}

/-- EC's `lemma Conclusion (D <: Distinguisher {-PRPi, -ARP, -DBounder}) &m:
(forall (O <: SPRP_Oracles{-D}), islossless O.f => islossless O.fi =>
islossless D(O).distinguish) => `|Pr[IND(PRPi,DBounder(D)).main() @ &m: res] -
Pr[IND(ARP,DBounder(D)).main() @ &m: res]| <= (q^2 - q)%r / 2%r * mu uD (pred1 witness)`.
`mu uD (pred1 witness)` is the probability of `default`.  The oracle must avoid both
the distinguisher and any extra state `Z` protected by the caller. Use `Module.varset ∅`
when the distinguisher's own globals suffice. -/
theorem Conclusion [Countable D]
    (Dist : Distinguisher) [hD : Module.Declared Dist switchingGameVars]
    (Z : Module.Varset) [hZ : Module.Declared Z switchingGameVars]
    (m : VariableAssignment) :
    (∀ (O <: SPRP_Oracles {-Dist, -Z}), islossless O.f → islossless O.fi →
      islossless (Module.app Dist O)) →
    |Pr[ IND(PRPi.PRPi, DBounder.distinguish(Dist)).main () @ &m : §res ] -
      Pr[ IND(ARP, DBounder.distinguish(Dist)).main () @ &m : §res ]| ≤
      ((q ^ 2 - q : ℤ) : ℝ) / 2 * (uD.1 {default}).toReal := by
  intro hll
  exact Conclusion_of_region Dist (globalsOfModule Dist ∪ globalsOfModule Z)
    Finset.subset_union_left (Finset.disjoint_union_left.mpr ⟨hD.restr, hZ.restr⟩)
    m (fun O h => @hll O h)

end GaudisCrypt.EC.Strong_RP_RF
