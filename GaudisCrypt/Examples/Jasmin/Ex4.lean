import GaudisCrypt.Lib.Jasmin.JModel_x86

open GaudisCrypt GaudisCrypt.Jasmin

namespace Ex4

open SLH64

jasmin_theory BArray32

module M {
  proc bn_load (p : W64.t) : (BArray32.t) {
    var a : BArray32.t, i : ℤ, t : W64.t;
    a <- witness;
    i <- 0;
    while ((decide ($i < 4))) {
      t <- (loadW64 $Glob.mem (W64.to_uint ($p + (W64.of_int (8 * $i)))));
      a <- (BArray32.set64 $a $i $t);
      i <- ($i + 1);
    }
    return $a
  };
  proc bn_store (p : W64.t, a : BArray32.t) : Unit {
    var i : ℤ, t : W64.t;
    i <- 0;
    while ((decide ($i < 4))) {
      t <- (BArray32.get64 $a $i);
      Glob.mem <-
      (storeW64 $Glob.mem (W64.to_uint ($p + (W64.of_int (8 * $i)))) $t);
      i <- ($i + 1);
    }
    return ()
  };
  proc bn_move (dst : W64.t, src : W64.t) : Unit {
    var a : BArray32.t;
    a <- witness;
    a <- call M.bn_load ($src);
    _ <- call M.bn_store ($dst, $a);
    return ()
  };
  proc swap_0 (p : W64.t, q : W64.t) : Unit {
    var x : W64.t, y : W64.t;
    x <- (loadW64 $Glob.mem (W64.to_uint $p));
    y <- (loadW64 $Glob.mem (W64.to_uint $q));
    Glob.mem <- (storeW64 $Glob.mem (W64.to_uint $p) $y);
    Glob.mem <- (storeW64 $Glob.mem (W64.to_uint $q) $x);
    return ()
  };
  proc sum_bytes (p : W64.t, n : W64.t) : (W64.t) {
    var s : W64.t, i : W64.t, t : W64.t;
    s <- (W64.of_int 0);
    i <- (W64.of_int 0);
    while ((JWord.ult $i $n)) {
      t <- (zeroextu64 (loadW8 $Glob.mem (W64.to_uint ($p + $i))));
      s <- ($s + $t);
      i <- ($i + (W64.of_int 1));
    }
    return $s
  };
}

end Ex4
