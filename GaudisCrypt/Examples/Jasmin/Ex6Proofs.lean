import GaudisCrypt.Examples.Jasmin.Ex6
import GaudisCrypt.Lib.Jasmin.JTactics

/-!
# Speculative load hardening: `ex6.jazz`

`Ex6.lean` is the output of `jasmin2ec --gaudi ex6.jazz -o Ex6.lean`, unmodified.  Sequentially
the misspeculation flag does nothing (`protect_64 x msf` is `x`), so the specification is the one
of the unprotected program.
-/

namespace Ex6

open GaudisCrypt GaudisCrypt.Jasmin

/-- `guarded_load`: the word at index `i` if `i` is below the bound, zero if not. -/
theorem guarded_load_spec (p0 n0 i0 : W64.t) (m : global_mem_t) :
    hoare[ M.guarded_load (p, n, i) : §p = p0 ∧ §n = n0 ∧ §i = i0 ∧ §Glob.mem = m ==>
      §res = if i0 < n0 then loadW64 m (W64.to_uint (p0 + 8 * i0)) else 0 ] := by
  hoare_proc
  hoare_auto
  rintro p n i mem ⟨rfl, rfl, rfl, rfl⟩
  simp [SLH64.protect_64, BitVec.ult_iff_lt]

end Ex6
