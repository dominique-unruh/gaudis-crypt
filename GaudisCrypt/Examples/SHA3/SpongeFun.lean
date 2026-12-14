import GaudisCrypt.Examples.SHA3.Sponge
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.ECWhile
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.PHoareConseqProc
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECEcall
import GaudisCrypt.Logic.ECLoop
import GaudisCrypt.Logic.ECEcallOneSided
import GaudisCrypt.Logic.ECCallUpto
import GaudisCrypt.Logic.ECWhileHoare
import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Logic.ECIf
import GaudisCrypt.Logic.ECSeqHoare

/-!
# The sponge as a function

`Sponge(P).f` of `Examples/SHA3/Sponge.lean`, the construction the indifferentiability theorem
is about, is a procedure that calls a primitive `P`.  When `P.f` computes a function `p` on the
state (a block and a capacity), the sponge computes a function too.  This file writes that
function down and proves it:

* `absorbFun p s xs`: the state after absorbing the blocks `xs` from the state `s`;
* `squeezeFun p k s`: `k` blocks of output squeezed from the state `s`;
* `spongeFun p (bs, n)`: pad `bs`, absorb, squeeze enough blocks, keep `n` bits.

`sponge_f_fun`: if `P.f` returns `p st` on `st` with probability one, for every `st`, then
`Sponge(P).f` returns `spongeFun p x` on `x` with probability one.  It is the composition of
the partial correctness `sponge_f_h` (two loop invariants) and the termination `sponge_f_ll`
(two variants).

A function is what an implementation outside Gaudí can be compared with: a pure Lean function
proven equal to `spongeFun p` computes what the sponge of the security proof computes
(`Examples/Aeneas/SymCrypt` does this for a Rust implementation).  This file has no EasyCrypt
counterpart.
-/

namespace GaudisCrypt.SHA3.SpongeFun

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3.Common GaudisCrypt.SHA3.Sponge

variable [SLCommon.Params] [BlockSponge.Params]

/-- The state after absorbing the blocks `xs` from the state `s`: each block is added to the
block of the state, then the primitive is applied. -/
def absorbFun (p : block × capacity → block × capacity) :
    block × capacity → List block → block × capacity
  | s, [] => s
  | s, x :: xs => absorbFun p (p (s.1 +^ x, s.2)) xs

/-- `k` blocks of output squeezed from the state `s`: the block of the state, then the primitive
is applied. -/
def squeezeFun (p : block × capacity → block × capacity) :
    ℕ → block × capacity → List Bool
  | 0, _ => []
  | k + 1, s => ofblock s.1 ++ squeezeFun p k (p s)

/-- **The sponge as a function** of the padded input's blocks: absorb them from the zero state,
squeeze `⌈n / r⌉` blocks, keep the first `n` bits. -/
def spongeFun (p : block × capacity → block × capacity) (x : List Bool × ℤ) : List Bool :=
  take x.2 (squeezeFun p ((x.2 + r - 1) / r).toNat (absorbFun p (b0, c0) (pad2blocks x.1)))

omit [BlockSponge.Params] in
/-- One more block squeezed: the loop's step. -/
theorem squeezeFun_step (p : block × capacity → block × capacity) (k i : ℕ) (h : i < k)
    (s : block × capacity) :
    squeezeFun p (k - i) s = ofblock s.1 ++ squeezeFun p (k - (i + 1)) (p s) := by
  obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
  rw [hm, show k - (i + 1) = m by omega]
  rfl

/-- Partial correctness: `Sponge(P).f` returns `spongeFun p` of its argument when `P.f`
computes `p`. -/
theorem sponge_f_h (p : block × capacity → block × capacity) : ∀ (P <: DPRIMITIVE {}),
    (∀ st, hoare[ P.f (x) : §x = st ==> §res = p st ]) →
    ∀ (bs0 : List Bool) (n0 : ℤ),
    hoare[ Sponge(P).f (x) : §x = (bs0, n0) ==> §res = spongeFun p (bs0, n0) ] := by
  intro P _ hP bs0 n0
  hoare_proc
  hoare_seq 6 : (§n = n0 ∧ §z = [] ∧ §i = 0 ∧
    (§sa, §sc) = absorbFun p (b0, c0) (pad2blocks bs0))
  · hoare_while (§n = n0 ∧ §z = [] ∧ §i = 0 ∧
      absorbFun p (§sa, §sc) §xs = absorbFun p (b0, c0) (pad2blocks bs0))
    · stmt_wp
      hoare_ecall (hP (§sa +^ head b0 §xs, §sc))
      hoare_auto
      rintro n z i sa sc xs ⟨⟨hn, hz, hi, hinv⟩, hne⟩ r g rfl
      refine ⟨hn, hz, hi, ?_⟩
      cases xs with
      | nil => simp at hne
      | cons x xs => simpa [absorbFun, head, behead] using hinv
    · hoare_auto
      rintro x rfl
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      rintro τ - ⟨hn, hz, hi, hinv⟩ hxs
      refine ⟨hn, hz, hi, ?_⟩
      have hnil : (localVarLens "xs" (List block)).get τ = [] := by
        simpa using hxs
      rw [hnil] at hinv
      simpa [absorbFun] using hinv
  · hoare_while (§n = n0 ∧ 0 ≤ §i ∧
      §z ++ squeezeFun p (((n0 + r - 1) / r).toNat - (§i).toNat) (§sa, §sc) =
        squeezeFun p ((n0 + r - 1) / r).toNat (absorbFun p (b0, c0) (pad2blocks bs0)))
    · hoare_seq 2 : (§n = n0 ∧ 0 ≤ §i ∧
        §z ++ squeezeFun p (((n0 + r - 1) / r).toNat - (§i).toNat) (p (§sa, §sc)) =
          squeezeFun p ((n0 + r - 1) / r).toNat (absorbFun p (b0, c0) (pad2blocks bs0)))
      · hoare_auto
        rintro n i z sa sc ⟨⟨rfl, hi, hinv⟩, hlt⟩
        have hlt' := of_decide_eq_true hlt
        refine ⟨rfl, by omega, ?_⟩
        rw [List.append_assoc, show (i + 1).toNat = i.toNat + 1 by omega,
          ← squeezeFun_step p _ _ (by omega) (sa, sc)]
        exact hinv
      · stmt_if
        · hoare_ecall (hP (§sa, §sc))
          hoare_auto
        · hoare_auto
          rintro n i z sa sc ⟨⟨rfl, hi, hinv⟩, hlt⟩
          have hlt' := of_decide_eq_false hlt
          have hle : ((n + r - 1) / r).toNat - i.toNat = 0 := by omega
          rw [hle] at hinv ⊢
          exact ⟨rfl, hi, hinv⟩
    · hoare_auto
      rintro n z i sa sc ⟨rfl, rfl, rfl, hs⟩
      refine ⟨⟨rfl, le_refl _, by simp [hs]⟩, ?_⟩
      rintro τ hn ⟨-, hi, hinv⟩ hlt
      rw [hn]
      have hlt' := of_decide_eq_false hlt
      rw [hn] at hlt'
      have hle : ((n + r - 1) / r).toNat - ((localVarLens "i" ℤ).get τ).toNat = 0 := by omega
      rw [hle] at hinv
      simp only [squeezeFun, List.append_nil] at hinv
      rw [hinv]
      rfl

/-- The sponge terminates when its primitive does. -/
theorem sponge_f_ll : ∀ (P <: DPRIMITIVE {}), islossless P.f → islossless Sponge(P).f := by
  intro P _ hll
  phoare_proc
  phoare_while True (((§n + r - 1) / r - §i).toNat)
  · intro v
    stmt_sp 2
    stmt_if
    · phoare_call hll
      phoare_auto
      rintro n z sa i ⟨⟨v1, ⟨v2, ⟨h1, rfl⟩, -⟩, rfl⟩, -⟩
      have := of_decide_eq_true h1
      omega
    · phoare_auto
      rintro n z sa i ⟨⟨v1, ⟨v2, ⟨h1, rfl⟩, -⟩, rfl⟩, -⟩
      have := of_decide_eq_true h1
      omega
  · phoare_while True ((size §xs).toNat)
    · intro v
      stmt_wp
      phoare_call hll
      phoare_auto
      rintro xs ⟨hne, rfl⟩
      cases xs with
      | nil => simp at hne
      | cons x xs => simp [size, behead]
    · phoare_auto

/-- **The sponge computes `spongeFun`**: over a primitive whose `f` computes the function `p`,
`Sponge(P).f` returns `spongeFun p` of its argument, with probability one. -/
theorem sponge_f_fun (p : block × capacity → block × capacity) : ∀ (P <: DPRIMITIVE {}),
    (∀ st, phoare[ P.f (x) : §x = st ==> §res = p st ] = 1) →
    ∀ (bs0 : List Bool) (n0 : ℤ),
    phoare[ Sponge(P).f (x) : §x = (bs0, n0) ==> §res = spongeFun p (bs0, n0) ] = 1 := by
  intro P _ hP bs0 n0
  have hll : islossless P.f := by
    intro a g
    exact Procedure.ewp_one_of_phoareProc_eq_one (hP a) rfl
  have hh : ∀ st, hoare[ P.f (x) : §x = st ==> §res = p st ] :=
    fun st => hoareProc_of_phoareProc_eq_one (hP st)
  phoare_conseq (sponge_f_ll P hll) (sponge_f_h p P hh bs0 n0)

end GaudisCrypt.SHA3.SpongeFun
