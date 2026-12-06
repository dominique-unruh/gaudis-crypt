import GaudisCrypt.Lib.Jasmin.JModel_x86

open GaudisCrypt GaudisCrypt.Jasmin

namespace Ex1

open SLH64

jasmin_theory BArray32

module M {
  proc sum4 (a : BArray32.t) : (W64.t) {
    var s : W64.t, i : int;
    s <- (W64.of_int 0);
    i <- 0;
    while ((decide ($i < 4))) {
      s <- ($s + (BArray32.get64 $a $i));
      i <- ($i + 1);
    }
    return $s
  };
  proc add3 (x : W64.t, y : W64.t) : (W64.t) {
    var r : W64.t;
    r <- $x;
    r <- ($r + $y);
    r <- ($r + (W64.of_int 3));
    return $r
  };
  proc count (n : W64.t) : (W64.t) {
    var r : W64.t, i : W64.t;
    r <- (W64.of_int 0);
    i <- (W64.of_int 0);
    while ((JWord.ult $i $n)) {
      r <- ($r + $i);
      i <- ($i + (W64.of_int 1));
    }
    return $r
  };
  proc fill (x : W64.t) : (W64.t) {
    var r : W64.t, i : int, a : BArray32.t;
    a <- witness;
    i <- 0;
    while ((decide ($i < 4))) {
      a <- (BArray32.set64 $a $i $x);
      i <- ($i + 1);
    }
    r <- call M.sum4 ($a);
    return $r
  };
  proc load (p : W64.t) : (W64.t) {
    var r : W64.t, cf : bool, c : W64.t, u__ : bool;
    r <- (loadW64 $Glob.mem (W64.to_uint $p));
    cf, r <-
    (adc_64 $r (loadW64 $Glob.mem (W64.to_uint ($p + (W64.of_int 8)))) false);
    c <- (W64.of_int 0);
    u__, c <- (adc_64 $c (W64.of_int 0) $cf);
    Glob.mem <- (storeW64 $Glob.mem (W64.to_uint ($p + (W64.of_int 16))) $c);
    return $r
  };
}

end Ex1
