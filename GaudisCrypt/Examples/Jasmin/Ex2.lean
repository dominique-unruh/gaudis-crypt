import GaudisCrypt.Lib.Jasmin.JModel_x86

open GaudisCrypt GaudisCrypt.Jasmin

namespace Ex2

open SLH64

module M {
  proc add2 (a0 : W64.t, a1 : W64.t, b0 : W64.t, b1 : W64.t) :
      (W64.t × W64.t) {
    var cf : Bool, u__ : Bool;
    cf, a0 <- (adc_64 $a0 $b0 false);
    u__, a1 <- (adc_64 $a1 $b1 $cf);
    return ($a0, $a1)
  };
  proc sub2 (a0 : W64.t, a1 : W64.t, b0 : W64.t, b1 : W64.t) :
      (W64.t × W64.t × W64.t) {
    var borrow : W64.t, cf : Bool, u__ : Bool;
    cf, a0 <- (sbb_64 $a0 $b0 false);
    cf, a1 <- (sbb_64 $a1 $b1 $cf);
    borrow <- (W64.of_int 0);
    u__, borrow <- (adc_64 $borrow (W64.of_int 0) $cf);
    return ($a0, $a1, $borrow)
  };
  proc mul1 (x : W64.t, y : W64.t) : (W64.t × W64.t) {
    var hi : W64.t, lo : W64.t, rdx : W64.t;
    rdx <- $x;
    hi, lo <- (MULX_64 $rdx $y);
    return ($hi, $lo)
  };
  proc add3x (x : W64.t, y : W64.t, z : W64.t) : (W64.t × W64.t) {
    var sF : Bool, zF : Bool, pF : Bool, lo : W64.t, hi : W64.t, of_0 : Bool,
    cf : Bool, zero : W64.t;
    of_0, cf, sF, pF, zF, zero <- (set0_64);
    hi <- (W64.of_int 0);
    lo <- $x;
    cf, lo <- (ADCX_64 $lo $y $cf);
    cf, hi <- (ADCX_64 $hi $zero $cf);
    of_0, lo <- (ADOX_64 $lo $z $of_0);
    of_0, hi <- (ADOX_64 $hi $zero $of_0);
    return ($lo, $hi)
  };
  proc select (mask : W64.t, x : W64.t, y : W64.t) : (W64.t) {
    var r : W64.t, nmask : W64.t;
    r <- $x;
    r <- ($r &&& $mask);
    nmask <- $mask;
    nmask <- (invw $nmask);
    y <- ($y &&& $nmask);
    r <- ($r ||| $y);
    return $r
  };
  proc min (x : W64.t, y : W64.t) : (W64.t) {
    var r : W64.t;
    r <- $x;
    r <- (if (JWord.ult $y $x) then $y else $r);
    return $r
  };
}

end Ex2
