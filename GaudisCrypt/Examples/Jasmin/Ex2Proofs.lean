import GaudisCrypt.Examples.Jasmin.Ex2
import GaudisCrypt.Lib.Jasmin.JArith
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.ECAuto

/-!
# Arithmetic on registers: what the functions of `ex2.jazz` compute

`Ex2.lean` is the output of `jasmin2ec --gaudi ex2.jazz -o Ex2.lean`, unmodified.  Each proof is
`hoare_proc; hoare_auto`, which leaves a fact about words, and one step for that fact:
`jasmin_arith` for the arithmetic of carries, `bv_decide` or `simp` for bits.
-/

namespace Ex2

open GaudisCrypt GaudisCrypt.Jasmin

/-- `add2`: the sum of two two-limb numbers, modulo `2 ^ 128`. -/
theorem add2_spec (x0 x1 y0 y1 : W64.t) :
    hoare[ M.add2 (a0, a1, b0, b1) : §a0 = x0 ∧ §a1 = x1 ∧ §b0 = y0 ∧ §b1 = y1 ==>
      W64.to_uint (§res).1 + 2 ^ 64 * W64.to_uint (§res).2 =
        (W64.to_uint x0 + 2 ^ 64 * W64.to_uint x1 + W64.to_uint y0 + 2 ^ 64 * W64.to_uint y1)
          % 2 ^ 128 ] := by
  hoare_proc
  hoare_auto
  rintro a0 a1 b0 b1 ⟨rfl, rfl, rfl, rfl⟩
  jasmin_arith

/-- `sub2`: the difference of two two-limb numbers, with the borrow as a third result. -/
theorem sub2_spec (x0 x1 y0 y1 : W64.t) :
    hoare[ M.sub2 (a0, a1, b0, b1) : §a0 = x0 ∧ §a1 = x1 ∧ §b0 = y0 ∧ §b1 = y1 ==>
      W64.to_uint (§res).1 + 2 ^ 64 * W64.to_uint (§res).2.1
          - 2 ^ 128 * W64.to_uint (§res).2.2 =
        W64.to_uint x0 + 2 ^ 64 * W64.to_uint x1
          - (W64.to_uint y0 + 2 ^ 64 * W64.to_uint y1) ] := by
  hoare_proc
  hoare_auto
  rintro a0 a1 b0 b1 ⟨rfl, rfl, rfl, rfl⟩
  jasmin_arith

/-- `mul1`: the two words of the result are the product. -/
theorem mul1_spec (a b : W64.t) :
    hoare[ M.mul1 (x, y) : §x = a ∧ §y = b ==>
      W64.to_uint (§res).1 * 2 ^ 64 + W64.to_uint (§res).2 = W64.to_uint a * W64.to_uint b ] := by
  hoare_proc
  hoare_auto
  rintro x y ⟨rfl, rfl⟩
  jasmin_arith

/-- `add3x`: the two carry chains of `ADCX` and `ADOX` give the exact sum of three words. -/
theorem add3x_spec (a b c : W64.t) :
    hoare[ M.add3x (x, y, z) : §x = a ∧ §y = b ∧ §z = c ==>
      W64.to_uint (§res).1 + 2 ^ 64 * W64.to_uint (§res).2 =
        W64.to_uint a + W64.to_uint b + W64.to_uint c ] := by
  hoare_proc
  hoare_auto
  rintro x y z ⟨rfl, rfl, rfl⟩
  jasmin_arith

/-- `select`: the bits of `x` where the mask is set, those of `y` elsewhere. -/
theorem select_spec (a b m : W64.t) :
    hoare[ M.select (mask, x, y) : §mask = m ∧ §x = a ∧ §y = b ==>
      §res = (a &&& m) ||| (b &&& ~~~m) ] := by
  hoare_proc
  hoare_auto
  rintro mask x y ⟨rfl, rfl, rfl⟩
  rfl

/-- `min`: the smaller of two unsigned words. -/
theorem min_spec (a b : W64.t) :
    hoare[ M.min (x, y) : §x = a ∧ §y = b ==> §res = if b < a then b else a ] := by
  hoare_proc
  hoare_auto
  rintro x y ⟨rfl, rfl⟩
  simp [BitVec.ult_iff_lt]

end Ex2
