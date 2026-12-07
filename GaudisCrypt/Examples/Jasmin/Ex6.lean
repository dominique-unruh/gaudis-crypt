import GaudisCrypt.Lib.Jasmin.JModel_x86

open GaudisCrypt GaudisCrypt.Jasmin

namespace Ex6

open SLH64

module M {
  proc guarded_load (p : W64.t, n : W64.t, i : W64.t) : (W64.t) {
    var r : W64.t, msf : W64.t, b : Bool;
    msf <- (init_msf);
    r <- (W64.of_int 0);
    b <- (JWord.ult $i $n);
    if ($b) {
      msf <- (update_msf $b $msf);
      r <- (loadW64 $Glob.mem (W64.to_uint ($p + ((W64.of_int 8) * $i))));
      r <- (protect_64 $r $msf);
    } else {
      msf <- (update_msf (! $b) $msf);
    }
    return $r
  };
}

end Ex6
