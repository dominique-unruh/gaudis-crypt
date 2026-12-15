import GaudisCrypt.Lib.Jasmin.JModel_x86
import GaudisCrypt.Lib.Jasmin.JLeakage

open GaudisCrypt GaudisCrypt.Jasmin

set_option maxRecDepth 100000

namespace GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_ref_CT

open SLH64

jasmin_theory BArray40
jasmin_theory BArray192
jasmin_theory BArray200

module M {
  proc index (x : ℤ, y : ℤ) : (JLeakage.leakage × ℤ) {
    var leak : JLeakage.leakages, r : ℤ;
    leak <- [];
    r <- (($x % 5) + (5 * ($y % 5)));
    return ((LeakList $leak), $r)
  };
  proc rOL64 (x : W64.t, c : ℤ) : (JLeakage.leakage × W64.t) {
    var leak : JLeakage.leakages, oF : Bool, cF : Bool, y : W64.t;
    leak <- [];
    oF, cF, y <- (ROL_64 $x (W8.of_int $c));
    return ((LeakList $leak), $y)
  };
  proc theta (a : BArray200.t) : (JLeakage.leakage × BArray200.t) {
    var _b : JLeakage.leakages, _b_0 : JLeakage.leakages,
    leak : JLeakage.leakages, leak_0 : JLeakage.leakages,
    leak_1 : JLeakage.leakages, leak_cond : JLeakage.leakages,
    leak_cond_0 : JLeakage.leakages, x : ℤ, c : BArray40.t, y : ℤ,
    d : BArray40.t, aux : Bool, aux_0 : Bool, aux_1 : W64.t;
    c <- witness;
    d <- witness;
    leak <- [];
    x <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    while ((decide ($x < 5))) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $x)])]);
      c <- (BArray40.set64 $c $x (W64.of_int 0));
      y <- 0;
      leak_cond_0 <- [];
      _b_0 <- [];
      leak_cond_0 <-
      ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      while ((decide ($y < 5))) {
        leak_1 <- [];
        leak_1 <-
        ($leak_1 ++ [(LeakList [(Leak_int ($x + (5 * $y))), (Leak_int $x)])]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $x)])]);
        c <-
        (BArray40.set64 $c $x
        ((BArray40.get64 $c $x) ^^^ (BArray200.get64 $a ($x + (5 * $y)))));
        y <- ($y + 1);
        _b_0 <- ($_b_0 ++ [(LeakList $leak_1)]);
        leak_cond_0 <-
        ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      }
      leak_0 <-
      ($leak_0 ++ [(LeakList [(LeakList $leak_cond_0), (LeakList $_b_0)])]);
      x <- ($x + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    x <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    while ((decide ($x < 5))) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (($x + 1) % 5))])]);
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $x)])]);
      d <- (BArray40.set64 $d $x (BArray40.get64 $c (($x + 1) % 5)));
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $x)])]);
      aux, aux_0, aux_1 <- (ROL_64 (BArray40.get64 $d $x) (W8.of_int 1));
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $x)])]);
      d <- (BArray40.set64 $d $x $aux_1);
      leak_0 <-
      ($leak_0 ++ [(LeakList [(Leak_int (($x + 4) % 5)), (Leak_int $x)])]);
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $x)])]);
      d <-
      (BArray40.set64 $d $x
      ((BArray40.get64 $d $x) ^^^ (BArray40.get64 $c (($x + 4) % 5))));
      x <- ($x + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    x <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    while ((decide ($x < 5))) {
      leak_0 <- [];
      y <- 0;
      leak_cond_0 <- [];
      _b_0 <- [];
      leak_cond_0 <-
      ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      while ((decide ($y < 5))) {
        leak_1 <- [];
        leak_1 <-
        ($leak_1 ++ [(LeakList [(Leak_int $x), (Leak_int ($x + (5 * $y)))])]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int ($x + (5 * $y)))])]);
        a <-
        (BArray200.set64 $a ($x + (5 * $y))
        ((BArray200.get64 $a ($x + (5 * $y))) ^^^ (BArray40.get64 $d $x)));
        y <- ($y + 1);
        _b_0 <- ($_b_0 ++ [(LeakList $leak_1)]);
        leak_cond_0 <-
        ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      }
      leak_0 <-
      ($leak_0 ++ [(LeakList [(LeakList $leak_cond_0), (LeakList $_b_0)])]);
      x <- ($x + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return ((LeakList $leak), $a)
  };
  proc keccakRhoOffsets (i : ℤ) : (JLeakage.leakage × ℤ) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_1 : JLeakage.leakages,
    leak_cond : JLeakage.leakages, r : ℤ, x : ℤ, y : ℤ, t : ℤ,
    z : ℤ;
    leak <- [];
    r <- 0;
    x <- 1;
    y <- 0;
    t <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($t < 24)))])]);
    while ((decide ($t < 24))) {
      leak_0 <- [];
      leak_0 <-
      ($leak_0 ++ [(LeakList [(Leak_bool ($i == ($x + (5 * $y))))])]);
      if (($i == ($x + (5 * $y)))) {
        leak_1 <- [];
        r <- (((($t + 1) * ($t + 2)) / 2) % 64);
        leak_0 <- ($leak_0 ++ [(LeakList $leak_1)]);
      } else {
        leak_1 <- [];
        leak_0 <- ($leak_0 ++ [(LeakList $leak_1)]);
      }
      z <- (((2 * $x) + (3 * $y)) % 5);
      x <- $y;
      y <- $z;
      t <- ($t + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($t < 24)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return ((LeakList $leak), $r)
  };
  proc rho (a : BArray200.t) : (JLeakage.leakage × BArray200.t) {
    var _b : JLeakage.leakages, _b_0 : JLeakage.leakages,
    leak : JLeakage.leakages, leak_0 : JLeakage.leakages,
    leak_1 : JLeakage.leakages, leak_c : JLeakage.leakage,
    leak_cond : JLeakage.leakages, leak_cond_0 : JLeakage.leakages, x : ℤ,
    y : ℤ, i : ℤ, z : ℤ, aux : Bool, aux_0 : Bool, aux_1 : W64.t;
    leak <- [];
    x <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    while ((decide ($x < 5))) {
      leak_0 <- [];
      y <- 0;
      leak_cond_0 <- [];
      _b_0 <- [];
      leak_cond_0 <-
      ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      while ((decide ($y < 5))) {
        leak_1 <- [];
        leak_c, i <- call M.index ($x, $y);
        leak_1 <- ($leak_1 ++ [$leak_c]);
        leak_c, z <- call M.keccakRhoOffsets ($i);
        leak_1 <- ($leak_1 ++ [$leak_c]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $i)])]);
        aux, aux_0, aux_1 <- (ROL_64 (BArray200.get64 $a $i) (W8.of_int $z));
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $i)])]);
        a <- (BArray200.set64 $a $i $aux_1);
        y <- ($y + 1);
        _b_0 <- ($_b_0 ++ [(LeakList $leak_1)]);
        leak_cond_0 <-
        ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      }
      leak_0 <-
      ($leak_0 ++ [(LeakList [(LeakList $leak_cond_0), (LeakList $_b_0)])]);
      x <- ($x + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return ((LeakList $leak), $a)
  };
  proc pi (a : BArray200.t) : (JLeakage.leakage × BArray200.t) {
    var _b : JLeakage.leakages, _b_0 : JLeakage.leakages,
    leak : JLeakage.leakages, leak_0 : JLeakage.leakages,
    leak_1 : JLeakage.leakages, leak_c : JLeakage.leakage,
    leak_cond : JLeakage.leakages, leak_cond_0 : JLeakage.leakages, i : ℤ,
    t : W64.t, b : BArray200.t, y : ℤ, x : ℤ;
    b <- witness;
    leak <- [];
    i <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($i < 25)))])]);
    while ((decide ($i < 25))) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $i)])]);
      t <- (BArray200.get64 $a $i);
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $i)])]);
      b <- (BArray200.set64 $b $i $t);
      i <- ($i + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($i < 25)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    x <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    while ((decide ($x < 5))) {
      leak_0 <- [];
      y <- 0;
      leak_cond_0 <- [];
      _b_0 <- [];
      leak_cond_0 <-
      ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      while ((decide ($y < 5))) {
        leak_1 <- [];
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int ($x + (5 * $y)))])]);
        t <- (BArray200.get64 $b ($x + (5 * $y)));
        leak_c, i <- call M.index ($y, ((2 * $x) + (3 * $y)));
        leak_1 <- ($leak_1 ++ [$leak_c]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $i)])]);
        a <- (BArray200.set64 $a $i $t);
        y <- ($y + 1);
        _b_0 <- ($_b_0 ++ [(LeakList $leak_1)]);
        leak_cond_0 <-
        ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
      }
      leak_0 <-
      ($leak_0 ++ [(LeakList [(LeakList $leak_cond_0), (LeakList $_b_0)])]);
      x <- ($x + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return ((LeakList $leak), $a)
  };
  proc chi (a : BArray200.t) : (JLeakage.leakage × BArray200.t) {
    var _b : JLeakage.leakages, _b_0 : JLeakage.leakages,
    leak : JLeakage.leakages, leak_0 : JLeakage.leakages,
    leak_1 : JLeakage.leakages, leak_c : JLeakage.leakage,
    leak_cond : JLeakage.leakages, leak_cond_0 : JLeakage.leakages, x : ℤ,
    y : ℤ, i : ℤ, c : BArray40.t;
    c <- witness;
    leak <- [];
    y <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
    while ((decide ($y < 5))) {
      leak_0 <- [];
      x <- 0;
      leak_cond_0 <- [];
      _b_0 <- [];
      leak_cond_0 <-
      ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
      while ((decide ($x < 5))) {
        leak_1 <- [];
        leak_c, i <- call M.index (($x + 1), $y);
        leak_1 <- ($leak_1 ++ [$leak_c]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $i)])]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $x)])]);
        c <- (BArray40.set64 $c $x (BArray200.get64 $a $i));
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $x)])]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $x)])]);
        c <- (BArray40.set64 $c $x (invw (BArray40.get64 $c $x)));
        leak_c, i <- call M.index (($x + 2), $y);
        leak_1 <- ($leak_1 ++ [$leak_c]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $i), (Leak_int $x)])]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $x)])]);
        c <-
        (BArray40.set64 $c $x
        ((BArray40.get64 $c $x) &&& (BArray200.get64 $a $i)));
        leak_c, i <- call M.index ($x, $y);
        leak_1 <- ($leak_1 ++ [$leak_c]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $i), (Leak_int $x)])]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $x)])]);
        c <-
        (BArray40.set64 $c $x
        ((BArray40.get64 $c $x) ^^^ (BArray200.get64 $a $i)));
        x <- ($x + 1);
        _b_0 <- ($_b_0 ++ [(LeakList $leak_1)]);
        leak_cond_0 <-
        ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
      }
      leak_0 <-
      ($leak_0 ++ [(LeakList [(LeakList $leak_cond_0), (LeakList $_b_0)])]);
      x <- 0;
      leak_cond_0 <- [];
      _b_0 <- [];
      leak_cond_0 <-
      ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
      while ((decide ($x < 5))) {
        leak_1 <- [];
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int $x)])]);
        leak_1 <- ($leak_1 ++ [(LeakList [(Leak_int ($x + (5 * $y)))])]);
        a <- (BArray200.set64 $a ($x + (5 * $y)) (BArray40.get64 $c $x));
        x <- ($x + 1);
        _b_0 <- ($_b_0 ++ [(LeakList $leak_1)]);
        leak_cond_0 <-
        ($leak_cond_0 ++ [(LeakList [(Leak_bool (decide ($x < 5)))])]);
      }
      leak_0 <-
      ($leak_0 ++ [(LeakList [(LeakList $leak_cond_0), (LeakList $_b_0)])]);
      y <- ($y + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($y < 5)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return ((LeakList $leak), $a)
  };
  proc iota_0 (a : BArray200.t, c : W64.t) :
      (JLeakage.leakage × BArray200.t) {
    var leak : JLeakage.leakages;
    leak <- [];
    leak <- ($leak ++ [(LeakList [(Leak_int 0)])]);
    leak <- ($leak ++ [(LeakList [(Leak_int 0)])]);
    a <- (BArray200.set64 $a 0 ((BArray200.get64 $a 0) ^^^ $c));
    return ((LeakList $leak), $a)
  };
  proc keccakP1600_round (state : BArray200.t, c : W64.t) :
      (JLeakage.leakage × BArray200.t) {
    var leak : JLeakage.leakages, leak_c : JLeakage.leakage;
    leak <- [];
    leak_c, state <- call M.theta ($state);
    leak <- ($leak ++ [$leak_c]);
    leak_c, state <- call M.rho ($state);
    leak <- ($leak ++ [$leak_c]);
    leak_c, state <- call M.pi ($state);
    leak <- ($leak ++ [$leak_c]);
    leak_c, state <- call M.chi ($state);
    leak <- ($leak ++ [$leak_c]);
    leak_c, state <- call M.iota_0 ($state, $c);
    leak <- ($leak ++ [$leak_c]);
    return ((LeakList $leak), $state)
  };
  proc keccakRoundConstants () : (JLeakage.leakage × BArray192.t) {
    var leak : JLeakage.leakages, constants : BArray192.t, t : W64.t;
    constants <- witness;
    leak <- [];
    t <- (W64.of_int 1);
    leak <- ($leak ++ [(LeakList [(Leak_int 0)])]);
    constants <- (BArray192.set64 $constants 0 $t);
    t <- (W64.of_int 32898);
    leak <- ($leak ++ [(LeakList [(Leak_int 1)])]);
    constants <- (BArray192.set64 $constants 1 $t);
    t <- (W64.of_int 9223372036854808714);
    leak <- ($leak ++ [(LeakList [(Leak_int 2)])]);
    constants <- (BArray192.set64 $constants 2 $t);
    t <- (W64.of_int 9223372039002292224);
    leak <- ($leak ++ [(LeakList [(Leak_int 3)])]);
    constants <- (BArray192.set64 $constants 3 $t);
    t <- (W64.of_int 32907);
    leak <- ($leak ++ [(LeakList [(Leak_int 4)])]);
    constants <- (BArray192.set64 $constants 4 $t);
    t <- (W64.of_int 2147483649);
    leak <- ($leak ++ [(LeakList [(Leak_int 5)])]);
    constants <- (BArray192.set64 $constants 5 $t);
    t <- (W64.of_int 9223372039002292353);
    leak <- ($leak ++ [(LeakList [(Leak_int 6)])]);
    constants <- (BArray192.set64 $constants 6 $t);
    t <- (W64.of_int 9223372036854808585);
    leak <- ($leak ++ [(LeakList [(Leak_int 7)])]);
    constants <- (BArray192.set64 $constants 7 $t);
    t <- (W64.of_int 138);
    leak <- ($leak ++ [(LeakList [(Leak_int 8)])]);
    constants <- (BArray192.set64 $constants 8 $t);
    t <- (W64.of_int 136);
    leak <- ($leak ++ [(LeakList [(Leak_int 9)])]);
    constants <- (BArray192.set64 $constants 9 $t);
    t <- (W64.of_int 2147516425);
    leak <- ($leak ++ [(LeakList [(Leak_int 10)])]);
    constants <- (BArray192.set64 $constants 10 $t);
    t <- (W64.of_int 2147483658);
    leak <- ($leak ++ [(LeakList [(Leak_int 11)])]);
    constants <- (BArray192.set64 $constants 11 $t);
    t <- (W64.of_int 2147516555);
    leak <- ($leak ++ [(LeakList [(Leak_int 12)])]);
    constants <- (BArray192.set64 $constants 12 $t);
    t <- (W64.of_int 9223372036854775947);
    leak <- ($leak ++ [(LeakList [(Leak_int 13)])]);
    constants <- (BArray192.set64 $constants 13 $t);
    t <- (W64.of_int 9223372036854808713);
    leak <- ($leak ++ [(LeakList [(Leak_int 14)])]);
    constants <- (BArray192.set64 $constants 14 $t);
    t <- (W64.of_int 9223372036854808579);
    leak <- ($leak ++ [(LeakList [(Leak_int 15)])]);
    constants <- (BArray192.set64 $constants 15 $t);
    t <- (W64.of_int 9223372036854808578);
    leak <- ($leak ++ [(LeakList [(Leak_int 16)])]);
    constants <- (BArray192.set64 $constants 16 $t);
    t <- (W64.of_int 9223372036854775936);
    leak <- ($leak ++ [(LeakList [(Leak_int 17)])]);
    constants <- (BArray192.set64 $constants 17 $t);
    t <- (W64.of_int 32778);
    leak <- ($leak ++ [(LeakList [(Leak_int 18)])]);
    constants <- (BArray192.set64 $constants 18 $t);
    t <- (W64.of_int 9223372039002259466);
    leak <- ($leak ++ [(LeakList [(Leak_int 19)])]);
    constants <- (BArray192.set64 $constants 19 $t);
    t <- (W64.of_int 9223372039002292353);
    leak <- ($leak ++ [(LeakList [(Leak_int 20)])]);
    constants <- (BArray192.set64 $constants 20 $t);
    t <- (W64.of_int 9223372036854808704);
    leak <- ($leak ++ [(LeakList [(Leak_int 21)])]);
    constants <- (BArray192.set64 $constants 21 $t);
    t <- (W64.of_int 2147483649);
    leak <- ($leak ++ [(LeakList [(Leak_int 22)])]);
    constants <- (BArray192.set64 $constants 22 $t);
    t <- (W64.of_int 9223372039002292232);
    leak <- ($leak ++ [(LeakList [(Leak_int 23)])]);
    constants <- (BArray192.set64 $constants 23 $t);
    return ((LeakList $leak), $constants)
  };
  proc __keccak_f1600_ref (state : BArray200.t) :
      (JLeakage.leakage × BArray200.t) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_c : JLeakage.leakage,
    leak_cond : JLeakage.leakages, constants : BArray192.t, round : ℤ;
    constants <- witness;
    leak <- [];
    leak_c, constants <- call M.keccakRoundConstants ();
    leak <- ($leak ++ [$leak_c]);
    round <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($round < 24)))])]);
    while ((decide ($round < 24))) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $round)])]);
      leak_c, state <- call M.keccakP1600_round ($state,
      (BArray192.get64 $constants $round));
      leak_0 <- ($leak_0 ++ [$leak_c]);
      round <- ($round + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($round < 24)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return ((LeakList $leak), $state)
  };
  proc st0 () : (JLeakage.leakage × BArray200.t) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_cond : JLeakage.leakages,
    state : BArray200.t, i : ℤ;
    state <- witness;
    leak <- [];
    i <- 0;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (decide ($i < 25)))])]);
    while ((decide ($i < 25))) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int $i)])]);
      state <- (BArray200.set64 $state $i (W64.of_int 0));
      i <- ($i + 1);
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (decide ($i < 25)))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return ((LeakList $leak), $state)
  };
  proc add_full_block (state : BArray200.t, in_0 : W64.t, inlen : W64.t,
                       r8 : W64.t) :
      (JLeakage.leakage × BArray200.t × W64.t × W64.t) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_cond : JLeakage.leakages, r64 : W64.t,
    i : W64.t, t : W64.t;
    leak <- [];
    r64 <- $r8;
    r64 <- (JWord.shr $r64 (W8.of_int 3));
    i <- (W64.of_int 0);
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $r64))])]);
    while ((JWord.ult $i $r64)) {
      leak_0 <- [];
      leak_0 <-
      ($leak_0 ++
      [(LeakList [(Leak_int (W64.to_uint ($in_0 + ((W64.of_int 8) * $i))))])]);
      t <- (loadW64 $Glob.mem (W64.to_uint ($in_0 + ((W64.of_int 8) * $i))));
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      state <-
      (BArray200.set64 $state (W64.to_uint $i)
      ((BArray200.get64 $state (W64.to_uint $i)) ^^^ $t));
      i <- ($i + (W64.of_int 1));
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $r64))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    in_0 <- ($in_0 + $r8);
    inlen <- ($inlen - $r8);
    return ((LeakList $leak), $state, $in_0, $inlen)
  };
  proc add_final_block (state : BArray200.t, in_0 : W64.t, inlen : W64.t,
                        trail_byte : W8.t, r8 : W64.t) :
      (JLeakage.leakage × BArray200.t) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_cond : JLeakage.leakages,
    inlen8 : W64.t, i : W64.t, t : W64.t, c : W8.t;
    leak <- [];
    inlen8 <- $inlen;
    inlen8 <- (JWord.shr $inlen8 (W8.of_int 3));
    i <- (W64.of_int 0);
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $inlen8))])]);
    while ((JWord.ult $i $inlen8)) {
      leak_0 <- [];
      leak_0 <-
      ($leak_0 ++
      [(LeakList [(Leak_int (W64.to_uint ($in_0 + ((W64.of_int 8) * $i))))])]);
      t <- (loadW64 $Glob.mem (W64.to_uint ($in_0 + ((W64.of_int 8) * $i))));
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      state <-
      (BArray200.set64 $state (W64.to_uint $i)
      ((BArray200.get64 $state (W64.to_uint $i)) ^^^ $t));
      i <- ($i + (W64.of_int 1));
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $inlen8))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    i <- (JWord.shl $i (W8.of_int 3));
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $inlen))])]);
    while ((JWord.ult $i $inlen)) {
      leak_0 <- [];
      leak_0 <-
      ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint ($in_0 + $i)))])]);
      c <- (loadW8 $Glob.mem (W64.to_uint ($in_0 + $i)));
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      state <-
      (BArray200.set8 $state (W64.to_uint $i)
      ((BArray200.get8 $state (W64.to_uint $i)) ^^^ $c));
      i <- ($i + (W64.of_int 1));
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $inlen))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    leak <- ($leak ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
    leak <- ($leak ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
    state <-
    (BArray200.set8 $state (W64.to_uint $i)
    ((BArray200.get8 $state (W64.to_uint $i)) ^^^ $trail_byte));
    i <- $r8;
    i <- ($i - (W64.of_int 1));
    leak <- ($leak ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
    leak <- ($leak ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
    state <-
    (BArray200.set8 $state (W64.to_uint $i)
    ((BArray200.get8 $state (W64.to_uint $i)) ^^^ (W8.of_int 128)));
    return ((LeakList $leak), $state)
  };
  proc xtr_full_block (state : BArray200.t, out : W64.t, outlen : W64.t,
                       rate : W64.t) : (JLeakage.leakage × W64.t × W64.t) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_cond : JLeakage.leakages,
    rate64 : W64.t, i : W64.t, t : W64.t;
    leak <- [];
    rate64 <- $rate;
    rate64 <- (JWord.shr $rate64 (W8.of_int 3));
    i <- (W64.of_int 0);
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $rate64))])]);
    while ((JWord.ult $i $rate64)) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      t <- (BArray200.get64 $state (W64.to_uint $i));
      leak_0 <-
      ($leak_0 ++
      [(LeakList [(Leak_int (W64.to_uint ($out + ((W64.of_int 8) * $i))))])]);
      Glob.mem <-
      (storeW64 $Glob.mem (W64.to_uint ($out + ((W64.of_int 8) * $i))) $t);
      i <- ($i + (W64.of_int 1));
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $rate64))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    out <- ($out + $rate);
    outlen <- ($outlen - $rate);
    return ((LeakList $leak), $out, $outlen)
  };
  proc xtr_bytes (state : BArray200.t, out : W64.t, outlen : W64.t) :
      (JLeakage.leakage) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_cond : JLeakage.leakages,
    outlen8 : W64.t, i : W64.t, t : W64.t, c : W8.t;
    leak <- [];
    outlen8 <- $outlen;
    outlen8 <- (JWord.shr $outlen8 (W8.of_int 3));
    i <- (W64.of_int 0);
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $outlen8))])]);
    while ((JWord.ult $i $outlen8)) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      t <- (BArray200.get64 $state (W64.to_uint $i));
      leak_0 <-
      ($leak_0 ++
      [(LeakList [(Leak_int (W64.to_uint ($out + ((W64.of_int 8) * $i))))])]);
      Glob.mem <-
      (storeW64 $Glob.mem (W64.to_uint ($out + ((W64.of_int 8) * $i))) $t);
      i <- ($i + (W64.of_int 1));
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $outlen8))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    i <- (JWord.shl $i (W8.of_int 3));
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $outlen))])]);
    while ((JWord.ult $i $outlen)) {
      leak_0 <- [];
      leak_0 <- ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint $i))])]);
      c <- (BArray200.get8 $state (W64.to_uint $i));
      leak_0 <-
      ($leak_0 ++ [(LeakList [(Leak_int (W64.to_uint ($out + $i)))])]);
      Glob.mem <- (storeW8 $Glob.mem (W64.to_uint ($out + $i)) $c);
      i <- ($i + (W64.of_int 1));
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $i $outlen))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    return (LeakList $leak)
  };
  proc __keccak_1600 (s_out : W64.t, s_outlen : W64.t, in_0 : W64.t,
                      inlen : W64.t, s_trail_byte : W64.t, rate : W64.t) :
      (JLeakage.leakage) {
    var _b : JLeakage.leakages, leak : JLeakage.leakages,
    leak_0 : JLeakage.leakages, leak_c : JLeakage.leakage,
    leak_cond : JLeakage.leakages, state : BArray200.t, s_in : W64.t,
    s_inlen : W64.t, s_rate : W64.t, t : W64.t, trail_byte : W8.t,
    outlen : W64.t, out : W64.t;
    state <- witness;
    leak <- [];
    leak_c, state <- call M.st0 ();
    leak <- ($leak ++ [$leak_c]);
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ule $rate $inlen))])]);
    while ((JWord.ule $rate $inlen)) {
      leak_0 <- [];
      leak_c, state, in_0, inlen <- call M.add_full_block ($state, $in_0,
      $inlen, $rate);
      leak_0 <- ($leak_0 ++ [$leak_c]);
      s_in <- $in_0;
      s_inlen <- $inlen;
      s_rate <- $rate;
      leak_c, state <- call M.__keccak_f1600_ref ($state);
      leak_0 <- ($leak_0 ++ [$leak_c]);
      inlen <- $s_inlen;
      in_0 <- $s_in;
      rate <- $s_rate;
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ule $rate $inlen))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    t <- $s_trail_byte;
    trail_byte <- (truncateu8 $t);
    leak_c, state <- call M.add_final_block ($state, $in_0, $inlen,
    $trail_byte, $rate);
    leak <- ($leak ++ [$leak_c]);
    outlen <- $s_outlen;
    leak_cond <- [];
    _b <- [];
    leak_cond <-
    ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $rate $outlen))])]);
    while ((JWord.ult $rate $outlen)) {
      leak_0 <- [];
      s_outlen <- $outlen;
      s_rate <- $rate;
      leak_c, state <- call M.__keccak_f1600_ref ($state);
      leak_0 <- ($leak_0 ++ [$leak_c]);
      out <- $s_out;
      outlen <- $s_outlen;
      rate <- $s_rate;
      leak_c, out, outlen <- call M.xtr_full_block ($state, $out, $outlen,
      $rate);
      leak_0 <- ($leak_0 ++ [$leak_c]);
      s_outlen <- $outlen;
      s_out <- $out;
      _b <- ($_b ++ [(LeakList $leak_0)]);
      leak_cond <-
      ($leak_cond ++ [(LeakList [(Leak_bool (JWord.ult $rate $outlen))])]);
    }
    leak <- ($leak ++ [(LeakList [(LeakList $leak_cond), (LeakList $_b)])]);
    leak_c, state <- call M.__keccak_f1600_ref ($state);
    leak <- ($leak ++ [$leak_c]);
    out <- $s_out;
    outlen <- $s_outlen;
    leak_c <- call M.xtr_bytes ($state, $out, $outlen);
    leak <- ($leak ++ [$leak_c]);
    return (LeakList $leak)
  };
  proc keccak_1600 (out : W64.t, outlen : W64.t, in_0 : W64.t, inlen : W64.t,
                    config : W64.t) : (JLeakage.leakage) {
    var leak : JLeakage.leakages, leak_c : JLeakage.leakage, s_out : W64.t,
    s_outlen : W64.t, trail_byte : W64.t, s_trail_byte : W64.t, rate : W64.t;
    leak <- [];
    s_out <- $out;
    s_outlen <- $outlen;
    leak <-
    ($leak ++
    [(LeakList [(Leak_int (W64.to_uint ($config + (W64.of_int (8 * 0)))))])]);
    trail_byte <-
    (zeroextu64
    (loadW8 $Glob.mem (W64.to_uint ($config + (W64.of_int (8 * 0))))));
    s_trail_byte <- $trail_byte;
    leak <-
    ($leak ++
    [(LeakList [(Leak_int (W64.to_uint ($config + (W64.of_int (8 * 1)))))])]);
    rate <-
    (loadW64 $Glob.mem (W64.to_uint ($config + (W64.of_int (8 * 1)))));
    leak_c <- call M.__keccak_1600 ($s_out, $s_outlen, $in_0, $inlen,
    $s_trail_byte, $rate);
    leak <- ($leak ++ [$leak_c]);
    return (LeakList $leak)
  };
}

end GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_ref_CT
