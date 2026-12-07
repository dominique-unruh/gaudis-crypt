import GaudisCrypt.Examples.Jasmin.Ex4
import GaudisCrypt.Lib.Jasmin.JTactics

/-!
# Memory: `ex4.jazz`

`Ex4.lean` is the output of `jasmin2ec --gaudi ex4.jazz -o Ex4.lean`, unmodified.  The memory is
the global variable `Glob.mem`; a load after a store is `loadW64_storeW64_same` or
`loadW64_storeW64_disj`.
-/

namespace Ex4

open GaudisCrypt GaudisCrypt.Jasmin

/-- `swap`: the two words, which do not overlap, are exchanged. -/
theorem swap_spec (p0 q0 : W64.t) (m : global_mem_t)
    (hd : W64.to_uint p0 + 8 ≤ W64.to_uint q0 ∨ W64.to_uint q0 + 8 ≤ W64.to_uint p0) :
    hoare[ M.swap_0 (p, q) : §p = p0 ∧ §q = q0 ∧ §Glob.mem = m ==>
      loadW64 §Glob.mem (W64.to_uint p0) = loadW64 m (W64.to_uint q0) ∧
      loadW64 §Glob.mem (W64.to_uint q0) = loadW64 m (W64.to_uint p0) ] := by
  hoare_proc
  hoare_auto
  rintro p q mem ⟨rfl, rfl, rfl⟩
  constructor
  · rw [loadW64_storeW64_disj _ _ _ _ (by omega), loadW64_storeW64_same]
  · rw [loadW64_storeW64_same]

end Ex4
