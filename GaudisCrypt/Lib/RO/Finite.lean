import GaudisCrypt.Lib.EC.ROM
import GaudisCrypt.Syntax.PrSyntax
import GaudisCrypt.Logic.PrTactics
import GaudisCrypt.Logic.ECIf
import GaudisCrypt.Logic.ECInline
import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.ECCallEquiv
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.ECRnd
import GaudisCrypt.Lib.EC.PROM
import GaudisCrypt.Logic.ECWhile
import GaudisCrypt.Logic.ECWhileRel

/-!
# Finite random oracles

The three sampling schedules use the same query interface. A distinguisher
can query it but cannot reinitialize it or inspect the table. The eager
experiment enumerates the domain, as in EasyCrypt's `ROM.FiniteEager`.
Each input receives an independent uniform output during initialization.

The proof follows `ROM.LazyEager` in `theories/crypto/ROM.eca`. The two
experiments share a slot since their tables never coexist. The two auxiliary
tables of the programmable oracle are explicit exclusions on the distinguisher.
Only the cache comparison works without these auxiliary exclusions.
-/

set_option ec.strict true
namespace GaudisCrypt.Lib.RO.Finite
open GaudisCrypt GaudisCrypt.EC

variable {X Y : Type} [Inhabited X] [Inhabited Y] [DecidableEq X] [Fintype X] [Fintype Y]
theory_params

clone import GaudisCrypt.EC.ROM as R with
  type in_t <- X, type out_t <- Y, type d_in_t <- Unit, type d_out_t <- Bool,
  op dout <- fun _ => SubProbability.uniform

open R.Lazy

-- The sampling schedule of Lib/RO/Basic.lean.
module Miss : Oracle {
  proc init = LRO.init;
  proc o (x : X) : Y {
    var r : Y;
    if (decide (¬ FMap.dom $LRO.m $x)) {
      r <$ (SubProbability.uniform : SubProbability Y);
      LRO.m <- FMap.set $LRO.m $x $r;
    }
    return oget (FMap.get $LRO.m $x)
  };
}

section
declare module D <: Distinguisher {-LRO.m}

/-- A query-only distinguisher cannot observe the discarded draws. -/
theorem cache_equiv (m : VariableAssignment) :
    Pr[ Exp(Miss, D).main (()) @ &m : §res ] =
    Pr[ Exp(LRO, D).main (()) @ &m : §res ] := by
  byequiv
  equiv_proc
  equiv_call (_ : ={LRO.m})
  · equiv_proc; stmt_if{1}
    · stmt_rcondt{2} 2
      · hoare_auto; ec_progress
      equiv_auto; ec_progress
    · stmt_rcondf{2} 2
      · hoare_auto; ec_progress
      equiv_rnd{2}; equiv_auto; ec_progress
  stmt_inline*; equiv_auto
end

noncomputable def enum : List X := Finset.univ.toList

module Eager : Oracle {
  proc init () : Unit {
    var w : List X, y : Y;
    LRO.m <- FMap.empty;
    w <- enum;
    while (!List.isEmpty $w) {
      y <$ (SubProbability.uniform : SubProbability Y);
      LRO.m <- FMap.set $LRO.m (head (default : X) $w) $y;
      w <- List.tail $w;
    }
    return ()
  };
  proc o (x : X) : Y {
    return oget (FMap.get $LRO.m $x)
  };
}

-- Wrap calls sample once for each input. PROM.RO fills a missing entry
-- while PROM.LRO does nothing. Both answer subsequent get calls identically.
clone GaudisCrypt.EC.PROM.FullRO as P with
  type in_t <- X, type out_t <- Y, type d_in_t <- Unit, type d_out_t <- Bool,
  op dout <- fun _ => SubProbability.uniform

module Wrap using (O : P.RO_T) : Oracle {
  proc init () : Unit {
    var w : List X;
    _ <- call O.init ();
    w <- enum;
    while (!List.isEmpty $w) {
      _ <- call O.sample (head (default : X) $w);
      w <- List.tail $w;
    }
    return ()
  };
  proc o = O.get;
}

module Run (D : Distinguisher) using (O : P.RO_T) {
  proc distinguish (u : Unit) : Bool {
    var r : Bool;
    _ <- call Wrap(O).init ();
    r <- call D(Wrap(O)).run ($u);
    return $r
  };
}

module Hybrid using (O : P.RO_T, A : P.RO_Distinguisher) {
  proc main () : Bool {
    var r : Bool;
    _ <- call O.init ();
    r <- call A(O).distinguish (());
    return $r
  };
}

section
declare module D <: Distinguisher {-LRO.m, -P.RO.m, -P.FRO.m}

theorem hybrids (m : VariableAssignment) :
    Pr[ Hybrid(P.RO, (Run.distinguish D)).main () @ &m : §res ] =
    Pr[ Hybrid(P.LRO, (Run.distinguish D)).main () @ &m : §res ] := by
  byequiv; equiv_proc
  equiv_call (P.FullEager.RO_LRO_D (Run.distinguish D) fun _ => uniform_ll)
  stmt_inline*; equiv_auto

theorem lazy_hybrid (m : VariableAssignment) :
    Pr[ Exp(LRO, D).main (()) @ &m : §res ] =
    Pr[ Hybrid(P.LRO, (Run.distinguish D)).main () @ &m : §res ] := by
  byequiv; equiv_proc; stmt_inline*; stmt_wp
  equiv_call (_ : §LRO.m{1} = §P.RO.m{2})
  · equiv_proc; equiv_auto; ec_progress
  equiv_while{2} (True) (§w{2}.length)
  · while_ll_phoare; intro; phoare_auto
  · intro σ z; hoare_auto; ec_progress; cases w <;> simp_all
  equiv_auto

theorem eager_hybrid (m : VariableAssignment) :
    Pr[ Exp(Eager, D).main (()) @ &m : §res ] =
    Pr[ Hybrid(P.RO, (Run.distinguish D)).main () @ &m : §res ] := by
  byequiv; equiv_proc
  -- Inline Run, leaving the two initialization procedures for the call rule.
  stmt_inline{2} 1
  stmt_wp
  equiv_call (_ : §LRO.m{1} = §P.RO.m{2} ∧ ∀ x, FMap.dom §LRO.m{1} x)
  · equiv_proc; equiv_auto; ec_progress
  equiv_call (_ : True ==> §LRO.m{1} = §P.RO.m{2} ∧ ∀ x, FMap.dom §LRO.m{1} x)
  · equiv_proc; stmt_inline*
    -- The unprocessed suffix contains exactly the missing keys.
    equiv_while (={w} ∧ §LRO.m{1} = §P.RO.m{2} ∧ §w{1}.Nodup ∧
      ∀ x, x ∈ §w{1} ↔ ¬ FMap.dom §LRO.m{1} x)
    · equiv_auto; ec_progress
      · exfalso; refine ((‹∀ x, x ∈ w₂ ↔ ¬m₂.dom x› (head default w₂)).mp ?_) (by assumption)
        cases w₂ <;> simp_all [head]
      · rw [FMap.mem_set, not_or, ← (‹∀ x, x ∈ w₂ ↔ ¬m₂.dom x› x)]
        cases w₂ with
        | nil => simp_all
        | cons a t => by_cases h : x = a <;> simp_all [head]
    equiv_auto; ec_progress <;> simp [enum, FMap.mem_empty]
    exact Finset.nodup_toList _
  stmt_inline*; equiv_auto

/-- Finite eager sampling preserves every query-only acceptance probability. -/
theorem eq_eager_sampling (m : VariableAssignment) :
    Pr[ Exp(Miss, D).main (()) @ &m : §res ] =
    Pr[ Exp(Eager, D).main (()) @ &m : §res ] := by
  rw [cache_equiv, lazy_hybrid, eager_hybrid, hybrids]

end
end GaudisCrypt.Lib.RO.Finite
