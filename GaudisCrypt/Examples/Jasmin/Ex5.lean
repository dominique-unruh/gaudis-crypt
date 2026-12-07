import GaudisCrypt.Lib.Jasmin.JModel_x86

open GaudisCrypt GaudisCrypt.Jasmin

namespace Ex5

open SLH64

jasmin_theory BArray8
jasmin_theory BArray32

abbrev table :=
(BArray32.of_list64
[(W64.of_int 1), (W64.of_int 2), (W64.of_int 3), (W64.of_int 4)])

moduletype Syscall_t {
  proc randombytes_8 (u_ : BArray8.t) -> (BArray8.t);
}

module Syscall {
  proc randombytes_8 (a : BArray8.t) : (BArray8.t) {
    a <$ BArray8.darray;
    return $a
  };
}

module M using (SC : Syscall_t) {
  proc random_word () : (W64.t) {
    var r : W64.t, buf : BArray8.t, bufp : BArray8.t;
    buf <- witness;
    bufp <- witness;
    bufp <- $buf;
    bufp <- call SC.randombytes_8 ($bufp);
    r <- (BArray8.get64 $bufp 0);
    return $r
  };
  proc lookup (i : W64.t) : (W64.t) {
    var r : W64.t, t : BArray32.t;
    t <- witness;
    t <- table;
    i <- ($i &&& (W64.of_int 3));
    r <- (BArray32.get64 $t (W64.to_uint $i));
    return $r
  };
  proc random_entry () : (W64.t) {
    var r : W64.t, i : W64.t;
    i <- call M(SC).random_word ();
    r <- call M(SC).lookup ($i);
    return $r
  };
}

end Ex5
