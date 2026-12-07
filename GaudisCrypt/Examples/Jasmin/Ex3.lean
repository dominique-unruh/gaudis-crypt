import GaudisCrypt.Lib.Jasmin.JModel_x86

open GaudisCrypt GaudisCrypt.Jasmin

namespace Ex3

open SLH64

jasmin_theory BArray32

module M {
  proc bn_set0 (a : BArray32.t) : (BArray32.t) {
    var i : ℤ;
    i <- 0;
    while ((decide ($i < 4))) {
      a <- (BArray32.set64 $a $i (W64.of_int 0));
      i <- ($i + 1);
    }
    return $a
  };
  proc bn_copy (a : BArray32.t) : (BArray32.t) {
    var r : BArray32.t, i : ℤ, t : W64.t;
    r <- witness;
    i <- 0;
    while ((decide ($i < 4))) {
      t <- (BArray32.get64 $a $i);
      r <- (BArray32.set64 $r $i $t);
      i <- ($i + 1);
    }
    return $r
  };
  proc bn_eq (a : BArray32.t, b : BArray32.t) : (W64.t) {
    var oF : Bool, sF : Bool, pF : Bool, cF : Bool, res_0 : W64.t,
    acc : W64.t, i : ℤ, t : W64.t, zf : Bool, one : W64.t;
    acc <- (W64.of_int 0);
    i <- 0;
    while ((decide ($i < 4))) {
      t <- (BArray32.get64 $a $i);
      t <- ($t ^^^ (BArray32.get64 $b $i));
      acc <- ($acc ||| $t);
      i <- ($i + 1);
    }
    oF, cF, sF, pF, zf, acc <- (AND_64 $acc $acc);
    res_0 <- (W64.of_int 0);
    one <- (W64.of_int 1);
    res_0 <- (if $zf then $one else $res_0);
    return $res_0
  };
  proc bn_addc (a : BArray32.t, b : BArray32.t) : (Bool × BArray32.t) {
    var cf : Bool, t : W64.t, i : ℤ, aux : W64.t;
    t <- (BArray32.get64 $b 0);
    cf, aux <- (adc_64 (BArray32.get64 $a 0) $t false);
    a <- (BArray32.set64 $a 0 $aux);
    i <- 1;
    while ((decide ($i < 4))) {
      t <- (BArray32.get64 $b $i);
      cf, aux <- (adc_64 (BArray32.get64 $a $i) $t $cf);
      a <- (BArray32.set64 $a $i $aux);
      i <- ($i + 1);
    }
    return ($cf, $a)
  };
  proc bn_set0_while (a : BArray32.t) : (BArray32.t) {
    var i : W64.t;
    i <- (W64.of_int 0);
    while ((JWord.ult $i (W64.of_int 4))) {
      a <- (BArray32.set64 $a (W64.to_uint $i) (W64.of_int 0));
      i <- ($i + (W64.of_int 1));
    }
    return $a
  };
  proc test (x : W64.t) : (W64.t) {
    var r : W64.t, a : BArray32.t, b : BArray32.t, cf : Bool;
    a <- witness;
    b <- witness;
    a <- call M.bn_set0 ($a);
    a <- (BArray32.set64 $a 0 $x);
    b <- call M.bn_copy ($a);
    cf, a <- call M.bn_addc ($a, $b);
    b <- call M.bn_set0_while ($b);
    r <- call M.bn_eq ($a, $b);
    return $r
  };
}

end Ex3
