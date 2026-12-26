import GaudisCrypt.Examples.SHA3.Impl.Jasmin.Keccak_1600_ref_CT
import GaudisCrypt.Lib.Jasmin.JTactics
import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Logic.ECWhileRel
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECProgress

/-!
# The Jasmin sponge is constant time

`Keccak_1600_ref_CT.lean` is `jasmin2ec -m CT --gaudi` of `keccak_1600_ref.jazz`, unmodified: the
same code, each procedure also returning its leakage — the conditions of its branches and
loops, the addresses of its memory accesses, the indices of its array accesses, the bounds of
its loops (`Lib/Jasmin/JLeakage.lean`).

A procedure is constant time when two runs that agree on its public inputs have the same
leakage, whatever its other inputs and the memory hold:

    equiv[ M.f ~ M.f : ={public inputs} ==> ={leakage} ]

This file proves it for every procedure, up to `keccak_1600_ct` (the sponge
`M.__keccak_1600`: public are the two pointers, the two lengths and the rate) and
`keccak_1600_export_ct` (the exported `M.keccak_1600`).  The message, the state and the rest
of the memory are not in the preconditions: they are the secrets.

The proofs (no EasyCrypt counterpart for this implementation; the 2019 development has them for
its scalar and AVX2 variants, by `inline *; sim`):
* a procedure that calls no other: `sim`;
* a procedure with calls: its loops by `equiv_while` with "the counters and the leakage
  variables agree" as invariant, each call by the callee's lemma (`equiv_call`).  `inline *;
  sim` proves these too (`M.rho` in 50 s, against 5 s this way).

What this establishes: constant time of the Jasmin source in the leakage model of the
extraction.  That the compiler preserves it down to assembly is the Jasmin compiler's own
theorem.  The module here is the leakage-instrumented extraction, a different module from
`Keccak_1600_ref.M`, of which the correctness theorems speak.
-/

namespace GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_ref_CT_proof

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin Keccak_1600_ref_CT

/-- `M.index`: the index and its leakage depend on the arguments only. -/
theorem index_ct : equiv[ M.index (x, y) ~ M.index (x, y) : ={x, y} ==> ={res} ] := by
  equiv_proc
  sim

/-- `M.keccakRhoOffsets`: the offset and its leakage depend on the argument only. -/
theorem keccakRhoOffsets_ct :
    equiv[ M.keccakRhoOffsets (i) ~ M.keccakRhoOffsets (i) : ={i} ==> ={res} ] := by
  equiv_proc
  sim

set_option maxHeartbeats 4000000 in
-- `sim` on the three loops, two of them nested
/-- `M.theta` leaks nothing about its state. -/
theorem theta_ct :
    equiv[ M.theta (a) ~ M.theta (a) : True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  sim

/-- `M.iota_0` leaks nothing about its state and constant. -/
theorem iota_0_ct :
    equiv[ M.iota_0 (a, c) ~ M.iota_0 (a, c) : True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  sim

/-- `M.keccakRoundConstants`: a constant and its leakage. -/
theorem keccakRoundConstants_ct :
    equiv[ M.keccakRoundConstants () ~ M.keccakRoundConstants () : True ==> ={res} ] := by
  equiv_proc
  sim

/-- `M.st0` leaks nothing. -/
theorem st0_ct :
    equiv[ M.st0 () ~ M.st0 () : True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  sim

/-- `M.add_full_block`: the leakage and the new pointer and length depend on the pointer, the
length and the rate only — not on the state or the memory. -/
theorem add_full_block_ct :
    equiv[ M.add_full_block (state, in_0, inlen, r8) ~ M.add_full_block (state, in_0, inlen, r8) :
      ={in_0, inlen, r8} ==>
      (§res{1}).1 = (§res{2}).1 ∧ (§res{1}).2.2 = (§res{2}).2.2 ] := by
  equiv_proc
  sim

/-- `M.add_final_block`: the leakage depends on the pointer, the length and the rate only. -/
theorem add_final_block_ct :
    equiv[ M.add_final_block (state, in_0, inlen, trail_byte, r8) ~
        M.add_final_block (state, in_0, inlen, trail_byte, r8) :
      ={in_0, inlen, r8} ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  sim

/-- `M.xtr_full_block`: the leakage and the new pointer and length depend on the pointer, the
length and the rate only. -/
theorem xtr_full_block_ct :
    equiv[ M.xtr_full_block (state, out, outlen, rate) ~
        M.xtr_full_block (state, out, outlen, rate) :
      ={out, outlen, rate} ==>
      (§res{1}).1 = (§res{2}).1 ∧ (§res{1}).2 = (§res{2}).2 ] := by
  equiv_proc
  sim

/-- `M.xtr_bytes`: the leakage depends on the pointer and the length only. -/
theorem xtr_bytes_ct :
    equiv[ M.xtr_bytes (state, out, outlen) ~ M.xtr_bytes (state, out, outlen) :
      ={out, outlen} ==> ={res} ] := by
  equiv_proc
  sim

/-- `M.rho` leaks nothing about its state. -/
theorem rho_ct :
    equiv[ M.rho (a) ~ M.rho (a) : True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  stmt_wp
  equiv_while (={x, leak, leak_cond, _b})
  · stmt_wp
    equiv_while (={x, y, leak, leak_cond, _b, leak_0, leak_cond_0, _b_0})
    · stmt_wp
      equiv_call keccakRhoOffsets_ct
      stmt_wp
      equiv_call index_ct
      equiv_auto
    equiv_auto
  stmt_wp; equiv_skip; ec_close

/-- `M.pi` leaks nothing about its state. -/
theorem pi_ct :
    equiv[ M.pi (a) ~ M.pi (a) : True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  stmt_wp
  equiv_while (={x, leak, leak_cond, _b})
  · stmt_wp
    equiv_while (={x, y, leak, leak_cond, _b, leak_0, leak_cond_0, _b_0})
    · stmt_wp
      equiv_call index_ct
      equiv_auto
    equiv_auto
  stmt_wp
  equiv_while (={i, leak, leak_cond, _b})
  · equiv_auto
  equiv_auto

/-- `M.chi` leaks nothing about its state. -/
theorem chi_ct :
    equiv[ M.chi (a) ~ M.chi (a) : True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  stmt_wp
  equiv_while (={y, leak, leak_cond, _b})
  · stmt_wp
    equiv_while (={x, y, leak, leak_cond, _b, leak_0, leak_cond_0, _b_0})
    · equiv_auto
    stmt_wp
    equiv_while (={x, y, leak, leak_cond, _b, leak_0, leak_cond_0, _b_0})
    · stmt_wp
      equiv_call index_ct
      stmt_wp
      equiv_call index_ct
      stmt_wp
      equiv_call index_ct
      equiv_auto
    equiv_auto
  stmt_wp; equiv_skip; ec_close

/-- `M.keccakP1600_round` leaks nothing about its state and constant. -/
theorem keccakP1600_round_ct :
    equiv[ M.keccakP1600_round (state, c) ~ M.keccakP1600_round (state, c) :
      True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  stmt_wp
  equiv_call iota_0_ct
  stmt_wp
  equiv_call chi_ct
  stmt_wp
  equiv_call pi_ct
  stmt_wp
  equiv_call rho_ct
  stmt_wp
  equiv_call theta_ct
  equiv_auto

/-- **The permutation is constant time**: `M.__keccak_f1600_ref` leaks nothing about its state. -/
theorem keccak_f1600_ref_ct :
    equiv[ M.__keccak_f1600_ref (state) ~ M.__keccak_f1600_ref (state) :
      True ==> (§res{1}).1 = (§res{2}).1 ] := by
  equiv_proc
  stmt_wp
  equiv_while (={round, leak, leak_cond, _b})
  · stmt_wp
    equiv_call keccakP1600_round_ct
    equiv_auto
  stmt_wp
  equiv_call keccakRoundConstants_ct
  equiv_auto

set_option maxHeartbeats 4000000 in
-- two loops and seven calls: the steps together exceed the default budget
/-- **The sponge is constant time**: the leakage of `M.__keccak_1600` depends on its pointers,
lengths and rate only — not on the message, the state, the output or anything else in memory. -/
theorem keccak_1600_ct :
    equiv[ M.__keccak_1600 (s_out, s_outlen, in_0, inlen, s_trail_byte, rate) ~
        M.__keccak_1600 (s_out, s_outlen, in_0, inlen, s_trail_byte, rate) :
      ={s_out, s_outlen, in_0, inlen, rate} ==> ={res} ] := by
  equiv_proc
  stmt_wp
  equiv_call xtr_bytes_ct
  stmt_wp
  equiv_call keccak_f1600_ref_ct
  stmt_wp
  equiv_while (={rate, outlen, s_out, s_outlen, leak, leak_cond, _b})
  · stmt_wp
    equiv_call xtr_full_block_ct
    stmt_wp
    equiv_call keccak_f1600_ref_ct
    equiv_auto
  stmt_wp
  equiv_call add_final_block_ct
  stmt_wp
  equiv_while (={rate, in_0, inlen, s_out, s_outlen, leak, leak_cond, _b})
  · stmt_wp
    equiv_call keccak_f1600_ref_ct
    stmt_wp
    equiv_call add_full_block_ct
    equiv_auto
  stmt_wp
  equiv_call st0_ct
  equiv_auto

/-- **The exported function is constant time**: the leakage of `M.keccak_1600` depends on its
pointers and lengths and on the rate it reads at the configuration pointer. -/
theorem keccak_1600_export_ct :
    equiv[ M.keccak_1600 (out, outlen, in_0, inlen, config) ~
        M.keccak_1600 (out, outlen, in_0, inlen, config) :
      ={out, outlen, in_0, inlen, config} ∧
        loadW64 §Glob.mem{1} (W64.to_uint (§config{1} + W64.of_int (8 * 1))) =
          loadW64 §Glob.mem{2} (W64.to_uint (§config{2} + W64.of_int (8 * 1)))
      ==> ={res} ] := by
  equiv_proc
  stmt_wp
  equiv_call keccak_1600_ct
  equiv_auto

end GaudisCrypt.SHA3.Impl.Jasmin.Keccak_1600_ref_CT_proof
