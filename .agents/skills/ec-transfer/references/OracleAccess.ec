require import AllCore.

module type Oracle = {
  proc init() : unit
  proc get(x : int) : int
}.

abstract theory Store.
  op start : int.
  axiom nonneg : 0 <= start.

  module O : Oracle = {
    var c : int
    proc init() : unit = { c <- start; }
    proc get(x : int) : int = { return x; }
  }.

  lemma start_ge_zero : 0 <= start by exact nonneg.
end Store.

clone Store as A with op start <- 1 proof * by trivial.
clone Store as B with op start <- 2 proof * by trivial.

module type Adv(O : Oracle) = {
  proc run() : bool {O.get}
}.

module Game(O : Oracle, D : Adv) = {
  proc main() : bool = {
    var b;
    b <@ D(O).run();
    return b;
  }
}.

equiv switch_get (D <: Adv {-A.O, -B.O}) :
  Game(A.O,D).main ~ Game(B.O,D).main :
    ={glob D, A.O.c, B.O.c} ==> ={res, A.O.c, B.O.c}.
proof.
  proc; call (_ : ={A.O.c, B.O.c}).
  + by proc; auto.
  by auto.
qed.

module Check(O : Oracle) = {
  proc run() : bool = {
    var x;
    x <@ O.get(0);
    return x = 0;
  }
}.

lemma same_result &m :
  Pr[Game(A.O,Check).main() @ &m : res] =
  Pr[Game(B.O,Check).main() @ &m : res].
proof. by byequiv (switch_get Check). qed.
