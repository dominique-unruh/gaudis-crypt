import GaudisCrypt.Examples.Jasmin.Ex1
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.ECAuto

/-!
# A first proof about an extracted Jasmin program

`Ex1.lean` is the output of `jasmin2ec --gaudi ex1.jazz -o Ex1.lean` (the Jasmin compiler with
the Gaudí printer, branch `gaudi` of the fork), unmodified.  Here: the Jasmin function `add3`
computes `x + y + 3` on 64-bit words.
-/

namespace Ex1

open GaudisCrypt GaudisCrypt.Jasmin

/-- `add3` returns `x + y + 3` (modulo `2 ^ 64`). -/
theorem add3_spec (a b : W64.t) :
    hoare[ M.add3 (x, y) : §x = a ∧ §y = b ==> §res = a + b + 3 ] := by
  hoare_proc
  hoare_auto
  rintro x y ⟨rfl, rfl⟩
  rfl

end Ex1
