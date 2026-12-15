import GaudisCrypt.Lib.Jasmin.JModel_x86

open GaudisCrypt GaudisCrypt.Jasmin

namespace GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_ref

open SLH64

jasmin_theory BArray40
jasmin_theory BArray192
jasmin_theory BArray200

module M {
  proc index (x : ℤ, y : ℤ) : (ℤ) {
    var r : ℤ;
    r <- (($x % 5) + (5 * ($y % 5)));
    return $r
  };
  proc rOL64 (x : W64.t, c : ℤ) : (W64.t) {
    var oF : Bool, cF : Bool, y : W64.t;
    oF, cF, y <- (ROL_64 $x (W8.of_int $c));
    return $y
  };
  proc theta (a : BArray200.t) : (BArray200.t) {
    var x : ℤ, c : BArray40.t, y : ℤ, d : BArray40.t, aux : Bool,
    aux_0 : Bool, aux_1 : W64.t;
    c <- witness;
    d <- witness;
    x <- 0;
    while ((decide ($x < 5))) {
      c <- (BArray40.set64 $c $x (W64.of_int 0));
      y <- 0;
      while ((decide ($y < 5))) {
        c <-
        (BArray40.set64 $c $x
        ((BArray40.get64 $c $x) ^^^ (BArray200.get64 $a ($x + (5 * $y)))));
        y <- ($y + 1);
      }
      x <- ($x + 1);
    }
    x <- 0;
    while ((decide ($x < 5))) {
      d <- (BArray40.set64 $d $x (BArray40.get64 $c (($x + 1) % 5)));
      aux, aux_0, aux_1 <- (ROL_64 (BArray40.get64 $d $x) (W8.of_int 1));
      d <- (BArray40.set64 $d $x $aux_1);
      d <-
      (BArray40.set64 $d $x
      ((BArray40.get64 $d $x) ^^^ (BArray40.get64 $c (($x + 4) % 5))));
      x <- ($x + 1);
    }
    x <- 0;
    while ((decide ($x < 5))) {
      y <- 0;
      while ((decide ($y < 5))) {
        a <-
        (BArray200.set64 $a ($x + (5 * $y))
        ((BArray200.get64 $a ($x + (5 * $y))) ^^^ (BArray40.get64 $d $x)));
        y <- ($y + 1);
      }
      x <- ($x + 1);
    }
    return $a
  };
  proc keccakRhoOffsets (i : ℤ) : (ℤ) {
    var r : ℤ, x : ℤ, y : ℤ, t : ℤ, z : ℤ;
    r <- 0;
    x <- 1;
    y <- 0;
    t <- 0;
    while ((decide ($t < 24))) {
      if (($i == ($x + (5 * $y)))) {
        r <- (((($t + 1) * ($t + 2)) / 2) % 64);
      }
      z <- (((2 * $x) + (3 * $y)) % 5);
      x <- $y;
      y <- $z;
      t <- ($t + 1);
    }
    return $r
  };
  proc rho (a : BArray200.t) : (BArray200.t) {
    var x : ℤ, y : ℤ, i : ℤ, z : ℤ, aux : Bool, aux_0 : Bool,
    aux_1 : W64.t;
    x <- 0;
    while ((decide ($x < 5))) {
      y <- 0;
      while ((decide ($y < 5))) {
        i <- call M.index ($x, $y);
        z <- call M.keccakRhoOffsets ($i);
        aux, aux_0, aux_1 <- (ROL_64 (BArray200.get64 $a $i) (W8.of_int $z));
        a <- (BArray200.set64 $a $i $aux_1);
        y <- ($y + 1);
      }
      x <- ($x + 1);
    }
    return $a
  };
  proc pi (a : BArray200.t) : (BArray200.t) {
    var i : ℤ, t : W64.t, b : BArray200.t, y : ℤ, x : ℤ;
    b <- witness;
    i <- 0;
    while ((decide ($i < 25))) {
      t <- (BArray200.get64 $a $i);
      b <- (BArray200.set64 $b $i $t);
      i <- ($i + 1);
    }
    x <- 0;
    while ((decide ($x < 5))) {
      y <- 0;
      while ((decide ($y < 5))) {
        t <- (BArray200.get64 $b ($x + (5 * $y)));
        i <- call M.index ($y, ((2 * $x) + (3 * $y)));
        a <- (BArray200.set64 $a $i $t);
        y <- ($y + 1);
      }
      x <- ($x + 1);
    }
    return $a
  };
  proc chi (a : BArray200.t) : (BArray200.t) {
    var x : ℤ, y : ℤ, i : ℤ, c : BArray40.t;
    c <- witness;
    y <- 0;
    while ((decide ($y < 5))) {
      x <- 0;
      while ((decide ($x < 5))) {
        i <- call M.index (($x + 1), $y);
        c <- (BArray40.set64 $c $x (BArray200.get64 $a $i));
        c <- (BArray40.set64 $c $x (invw (BArray40.get64 $c $x)));
        i <- call M.index (($x + 2), $y);
        c <-
        (BArray40.set64 $c $x
        ((BArray40.get64 $c $x) &&& (BArray200.get64 $a $i)));
        i <- call M.index ($x, $y);
        c <-
        (BArray40.set64 $c $x
        ((BArray40.get64 $c $x) ^^^ (BArray200.get64 $a $i)));
        x <- ($x + 1);
      }
      x <- 0;
      while ((decide ($x < 5))) {
        a <- (BArray200.set64 $a ($x + (5 * $y)) (BArray40.get64 $c $x));
        x <- ($x + 1);
      }
      y <- ($y + 1);
    }
    return $a
  };
  proc iota_0 (a : BArray200.t, c : W64.t) : (BArray200.t) {
    a <- (BArray200.set64 $a 0 ((BArray200.get64 $a 0) ^^^ $c));
    return $a
  };
  proc keccakP1600_round (state : BArray200.t, c : W64.t) : (BArray200.t) {
    state <- call M.theta ($state);
    state <- call M.rho ($state);
    state <- call M.pi ($state);
    state <- call M.chi ($state);
    state <- call M.iota_0 ($state, $c);
    return $state
  };
  proc keccakRoundConstants () : (BArray192.t) {
    var constants : BArray192.t, t : W64.t;
    constants <- witness;
    t <- (W64.of_int 1);
    constants <- (BArray192.set64 $constants 0 $t);
    t <- (W64.of_int 32898);
    constants <- (BArray192.set64 $constants 1 $t);
    t <- (W64.of_int 9223372036854808714);
    constants <- (BArray192.set64 $constants 2 $t);
    t <- (W64.of_int 9223372039002292224);
    constants <- (BArray192.set64 $constants 3 $t);
    t <- (W64.of_int 32907);
    constants <- (BArray192.set64 $constants 4 $t);
    t <- (W64.of_int 2147483649);
    constants <- (BArray192.set64 $constants 5 $t);
    t <- (W64.of_int 9223372039002292353);
    constants <- (BArray192.set64 $constants 6 $t);
    t <- (W64.of_int 9223372036854808585);
    constants <- (BArray192.set64 $constants 7 $t);
    t <- (W64.of_int 138);
    constants <- (BArray192.set64 $constants 8 $t);
    t <- (W64.of_int 136);
    constants <- (BArray192.set64 $constants 9 $t);
    t <- (W64.of_int 2147516425);
    constants <- (BArray192.set64 $constants 10 $t);
    t <- (W64.of_int 2147483658);
    constants <- (BArray192.set64 $constants 11 $t);
    t <- (W64.of_int 2147516555);
    constants <- (BArray192.set64 $constants 12 $t);
    t <- (W64.of_int 9223372036854775947);
    constants <- (BArray192.set64 $constants 13 $t);
    t <- (W64.of_int 9223372036854808713);
    constants <- (BArray192.set64 $constants 14 $t);
    t <- (W64.of_int 9223372036854808579);
    constants <- (BArray192.set64 $constants 15 $t);
    t <- (W64.of_int 9223372036854808578);
    constants <- (BArray192.set64 $constants 16 $t);
    t <- (W64.of_int 9223372036854775936);
    constants <- (BArray192.set64 $constants 17 $t);
    t <- (W64.of_int 32778);
    constants <- (BArray192.set64 $constants 18 $t);
    t <- (W64.of_int 9223372039002259466);
    constants <- (BArray192.set64 $constants 19 $t);
    t <- (W64.of_int 9223372039002292353);
    constants <- (BArray192.set64 $constants 20 $t);
    t <- (W64.of_int 9223372036854808704);
    constants <- (BArray192.set64 $constants 21 $t);
    t <- (W64.of_int 2147483649);
    constants <- (BArray192.set64 $constants 22 $t);
    t <- (W64.of_int 9223372039002292232);
    constants <- (BArray192.set64 $constants 23 $t);
    return $constants
  };
  proc __keccak_f1600_ref (state : BArray200.t) : (BArray200.t) {
    var constants : BArray192.t, round : ℤ;
    constants <- witness;
    constants <- call M.keccakRoundConstants ();
    round <- 0;
    while ((decide ($round < 24))) {
      state <- call M.keccakP1600_round ($state,
      (BArray192.get64 $constants $round));
      round <- ($round + 1);
    }
    return $state
  };
  proc st0 () : (BArray200.t) {
    var state : BArray200.t, i : ℤ;
    state <- witness;
    i <- 0;
    while ((decide ($i < 25))) {
      state <- (BArray200.set64 $state $i (W64.of_int 0));
      i <- ($i + 1);
    }
    return $state
  };
  proc add_full_block (state : BArray200.t, in_0 : W64.t, inlen : W64.t,
                       r8 : W64.t) : (BArray200.t × W64.t × W64.t) {
    var r64 : W64.t, i : W64.t, t : W64.t;
    r64 <- $r8;
    r64 <- (JWord.shr $r64 (W8.of_int 3));
    i <- (W64.of_int 0);
    while ((JWord.ult $i $r64)) {
      t <- (loadW64 $Glob.mem (W64.to_uint ($in_0 + ((W64.of_int 8) * $i))));
      state <-
      (BArray200.set64 $state (W64.to_uint $i)
      ((BArray200.get64 $state (W64.to_uint $i)) ^^^ $t));
      i <- ($i + (W64.of_int 1));
    }
    in_0 <- ($in_0 + $r8);
    inlen <- ($inlen - $r8);
    return ($state, $in_0, $inlen)
  };
  proc add_final_block (state : BArray200.t, in_0 : W64.t, inlen : W64.t,
                        trail_byte : W8.t, r8 : W64.t) : (BArray200.t) {
    var inlen8 : W64.t, i : W64.t, t : W64.t, c : W8.t;
    inlen8 <- $inlen;
    inlen8 <- (JWord.shr $inlen8 (W8.of_int 3));
    i <- (W64.of_int 0);
    while ((JWord.ult $i $inlen8)) {
      t <- (loadW64 $Glob.mem (W64.to_uint ($in_0 + ((W64.of_int 8) * $i))));
      state <-
      (BArray200.set64 $state (W64.to_uint $i)
      ((BArray200.get64 $state (W64.to_uint $i)) ^^^ $t));
      i <- ($i + (W64.of_int 1));
    }
    i <- (JWord.shl $i (W8.of_int 3));
    while ((JWord.ult $i $inlen)) {
      c <- (loadW8 $Glob.mem (W64.to_uint ($in_0 + $i)));
      state <-
      (BArray200.set8 $state (W64.to_uint $i)
      ((BArray200.get8 $state (W64.to_uint $i)) ^^^ $c));
      i <- ($i + (W64.of_int 1));
    }
    state <-
    (BArray200.set8 $state (W64.to_uint $i)
    ((BArray200.get8 $state (W64.to_uint $i)) ^^^ $trail_byte));
    i <- $r8;
    i <- ($i - (W64.of_int 1));
    state <-
    (BArray200.set8 $state (W64.to_uint $i)
    ((BArray200.get8 $state (W64.to_uint $i)) ^^^ (W8.of_int 128)));
    return $state
  };
  proc xtr_full_block (state : BArray200.t, out : W64.t, outlen : W64.t,
                       rate : W64.t) : (W64.t × W64.t) {
    var rate64 : W64.t, i : W64.t, t : W64.t;
    rate64 <- $rate;
    rate64 <- (JWord.shr $rate64 (W8.of_int 3));
    i <- (W64.of_int 0);
    while ((JWord.ult $i $rate64)) {
      t <- (BArray200.get64 $state (W64.to_uint $i));
      Glob.mem <-
      (storeW64 $Glob.mem (W64.to_uint ($out + ((W64.of_int 8) * $i))) $t);
      i <- ($i + (W64.of_int 1));
    }
    out <- ($out + $rate);
    outlen <- ($outlen - $rate);
    return ($out, $outlen)
  };
  proc xtr_bytes (state : BArray200.t, out : W64.t, outlen : W64.t) : Unit {
    var outlen8 : W64.t, i : W64.t, t : W64.t, c : W8.t;
    outlen8 <- $outlen;
    outlen8 <- (JWord.shr $outlen8 (W8.of_int 3));
    i <- (W64.of_int 0);
    while ((JWord.ult $i $outlen8)) {
      t <- (BArray200.get64 $state (W64.to_uint $i));
      Glob.mem <-
      (storeW64 $Glob.mem (W64.to_uint ($out + ((W64.of_int 8) * $i))) $t);
      i <- ($i + (W64.of_int 1));
    }
    i <- (JWord.shl $i (W8.of_int 3));
    while ((JWord.ult $i $outlen)) {
      c <- (BArray200.get8 $state (W64.to_uint $i));
      Glob.mem <- (storeW8 $Glob.mem (W64.to_uint ($out + $i)) $c);
      i <- ($i + (W64.of_int 1));
    }
    return ()
  };
  proc __keccak_1600 (s_out : W64.t, s_outlen : W64.t, in_0 : W64.t,
                      inlen : W64.t, s_trail_byte : W64.t, rate : W64.t) :
      Unit {
    var state : BArray200.t, s_in : W64.t, s_inlen : W64.t, s_rate : W64.t,
    t : W64.t, trail_byte : W8.t, outlen : W64.t, out : W64.t;
    state <- witness;
    state <- call M.st0 ();
    while ((JWord.ule $rate $inlen)) {
      state, in_0, inlen <- call M.add_full_block ($state, $in_0, $inlen,
      $rate);
      s_in <- $in_0;
      s_inlen <- $inlen;
      s_rate <- $rate;
      state <- call M.__keccak_f1600_ref ($state);
      inlen <- $s_inlen;
      in_0 <- $s_in;
      rate <- $s_rate;
    }
    t <- $s_trail_byte;
    trail_byte <- (truncateu8 $t);
    state <- call M.add_final_block ($state, $in_0, $inlen, $trail_byte,
    $rate);
    outlen <- $s_outlen;
    while ((JWord.ult $rate $outlen)) {
      s_outlen <- $outlen;
      s_rate <- $rate;
      state <- call M.__keccak_f1600_ref ($state);
      out <- $s_out;
      outlen <- $s_outlen;
      rate <- $s_rate;
      out, outlen <- call M.xtr_full_block ($state, $out, $outlen, $rate);
      s_outlen <- $outlen;
      s_out <- $out;
    }
    state <- call M.__keccak_f1600_ref ($state);
    out <- $s_out;
    outlen <- $s_outlen;
    _ <- call M.xtr_bytes ($state, $out, $outlen);
    return ()
  };
  proc keccak_1600 (out : W64.t, outlen : W64.t, in_0 : W64.t, inlen : W64.t,
                    config : W64.t) : Unit {
    var s_out : W64.t, s_outlen : W64.t, trail_byte : W64.t,
    s_trail_byte : W64.t, rate : W64.t;
    s_out <- $out;
    s_outlen <- $outlen;
    trail_byte <-
    (zeroextu64
    (loadW8 $Glob.mem (W64.to_uint ($config + (W64.of_int (8 * 0))))));
    s_trail_byte <- $trail_byte;
    rate <-
    (loadW64 $Glob.mem (W64.to_uint ($config + (W64.of_int (8 * 1)))));
    _ <- call M.__keccak_1600 ($s_out, $s_outlen, $in_0, $inlen,
    $s_trail_byte, $rate);
    return ()
  };
}

end GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_ref
