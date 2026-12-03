import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Syntax.ModuleSubtype
import GaudisCrypt.Lib.EC.List
import GaudisCrypt.Lib.EC.FMap
import GaudisCrypt.Lib.EC.Distr
import GaudisCrypt.Lib.EC.Dexcepted
import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Logic.ECIf

/-!
# EasyCrypt's pseudo-random permutations (`theories/crypto/PRP.eca`)

A cloneable theory (`Syntax/Theory.lean`) with EC's two theories inside it: the type `D` is a
section variable; `StrongPRP` and `RP` are theories of their own (`abstract theory StrongPRP.`,
`abstract theory RP.`), `RP` with its operator `dD` and axiom `dD_ll` as its `theory_params` and
its module variables `RP.m`, `RP.mi` as `module_var`s.  A development clones them as in EC:

    clone export PRP as PRPt with type D <- block × capacity
    clone export StrongPRP as PRPSec
    clone export RP as Perm with op dD <- dprod bdistr cdistr rename [module] "RP" as "Perm"
      proof * by …

(the second and third are clones of theories inside the clone `PRPt`).  Only what ported
developments use is here (`WeakPRP`, `PseudoRP`, `RP.RP_RF` are not).

EC's `module RP` has no module type (EC's are structural); here it is declared at
`StrongPRP.PRP`, as its uses take it.
-/

-- EasyCrypt names a module after its theory (`RP.RP`, `IRO.IRO`); kept (exception E1)
set_option linter.dupNamespace false

namespace GaudisCrypt.EC.PRP

open GaudisCrypt GaudisCrypt.EC

variable {D : Type} [DecidableEq D] [Inhabited D]

/-- EC's `type D.` -/
theory_params

namespace StrongPRP

/-- EC's `abstract theory StrongPRP.` -/
theory_params

-- EC's `StrongPRP.PRP`
moduletype PRP {
  proc init () -> Unit;
  proc f (x : D) -> D;
  proc fi (x : D) -> D;
}

-- EC's `StrongPRP.SPRP_Oracles`
moduletype SPRP_Oracles {
  proc f (x : D) -> D;
  proc fi (x : D) -> D;
}

/-- A `PRP` is an `SPRP_Oracles` (its `f`, `fi`). -/
module_subtype PRP <: SPRP_Oracles

/-- EC's `module type Distinguisher (P : SPRP_Oracles) = { proc distinguish(): bool }`. -/
abbrev Distinguisher := SPRP_Oracles →ₘ procmod () → Bool

module IND using (P : PRP, Dist : Distinguisher) {
  proc main () : Bool {
    var b : Bool;
    _ <- call P.init ();
    b <- call Dist(P).distinguish ();
    return $b
  };
}

end StrongPRP

namespace RP

/-- EC's `abstract theory RP.` with `op dD: { D distr | is_lossless dD } as dD_ll.` -/
theory_params where
  dD : SubProbability D
  dD_ll : is_lossless dD

module_var RP.m : FMap D D
module_var RP.mi : FMap D D

-- EC's `RP.RP`
module RP : (StrongPRP.PRP) {
  proc init () : Unit {
    RP.m <- (FMap.empty : FMap D D);
    RP.mi <- (FMap.empty : FMap D D);
    return ()
  };
  proc f (x : D) : D {
    var y : D;
    if (!(decide (FMap.dom ($RP.m : FMap D D) $x))) {
      y <$ dexcepted dD (FMap.rng ($RP.m : FMap D D));
      RP.m <- FMap.set $RP.m $x $y;
      RP.mi <- FMap.set $RP.mi $y $x;
    }
    return oget (FMap.get $RP.m $x)
  };
  proc fi (y : D) : D {
    var x : D;
    if (!(decide (FMap.dom ($RP.mi : FMap D D) $y))) {
      x <$ dexcepted dD (FMap.rng ($RP.mi : FMap D D));
      RP.mi <- FMap.set $RP.mi $y $x;
      RP.m <- FMap.set $RP.m $x $y;
    }
    return oget (FMap.get $RP.mi $y)
  };
}

/-- `lemma f_ll: is_full dD => islossless RP.f` (with the theory's axiom `dD_ll`; `RP.f` as a
client's field notation has it, the module type's accessor on `RP`): `RP.f`
samples from `dD \ rng RP.m`, which keeps a value when `RP.m` misses the queried key
(`endo_dom_rng`). -/
theorem f_ll (dD_fu : is_full dD) : (StrongPRP.PRP.f RP).procedure.IsLossless := by
  rw [Procedure.isLossless_iff_phoareProc]
  phoare_proc; stmt_if
  · phoare_auto
    intro m1 x h
    obtain ⟨y, hy⟩ := FMap.endo_dom_rng m1 ⟨x, by simpa using h⟩
    exact (is_lossless_iff_expected _).mp (dexcepted_ll dD _ dD_ll ⟨y, hy, (dD_fu y).ne'⟩)
  · phoare_auto

/-- `lemma fi_ll: is_full dD => islossless RP.fi` (as `f_ll`). -/
theorem fi_ll (dD_fu : is_full dD) : (StrongPRP.PRP.fi RP).procedure.IsLossless := by
  rw [Procedure.isLossless_iff_phoareProc]
  phoare_proc; stmt_if
  · phoare_auto
    intro m1 y h
    obtain ⟨x, hx⟩ := FMap.endo_dom_rng m1 ⟨y, by simpa using h⟩
    exact (is_lossless_iff_expected _).mp (dexcepted_ll dD _ dD_ll ⟨x, hx, (dD_fu x).ne'⟩)
  · phoare_auto

end RP

end GaudisCrypt.EC.PRP
