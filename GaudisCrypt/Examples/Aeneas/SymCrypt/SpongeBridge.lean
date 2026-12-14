import GaudisCrypt.Examples.SHA3.SpongeFun
import GaudisCrypt.Lib.EC.BitWordNth
import Spec.SHA3.Properties

/-!
# The sponge of the security proof is the sponge of FIPS 202

Two pure functions are compared here, with no program logic:

* `SpongeFun.spongeFun p` (`Examples/SHA3/SpongeFun.lean`): what `Sponge(P).f`, the sponge of
  the indifferentiability theorem, computes when its primitive computes `p`.  Its state is a
  block of `r` bits and a capacity of `c` bits; its input a list of bits.
* `Spec.SHA3.SPONGE f R N d` (SymCrypt's Lean specification of FIPS 202, Algorithm 8): the
  sponge over a function `f` on strings of 1600 bits, at the rate `R`, on bit vectors.

`spongeFun_eq_SPONGE`: at the rate `r = R` and the capacity `c = 1600 - R`, the first function
over `onState f` returns the bits of the second over `f`, on every input and for every output
length.  `enc` writes a state as a string of 1600 bits (the block, then the capacity), `dec`
reads it back, and `onState f = dec ∘ f ∘ enc` is `f` as a function on states.

The proof follows the two phases.  Absorption (`absorb_eq`): both sides fold the same step over
the same blocks, since the two paddings agree (`toList_pad`) and so do the two ways of cutting
blocks (`bits2blocks_blockVec`, `toList_blocks`); a step adds a block to the state
(`enc_xor`) and applies the function (`enc_onState`).  Squeezing (`getD_squeezeFun`): bit `j`
of the output is bit `j % R` of the state after `j / R` applications, on both sides
(SymCrypt's `squeezeBlocks_getElem`).
-/

namespace GaudisCrypt.Examples.SymCryptSha3

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.SHA3 GaudisCrypt.SHA3.Common GaudisCrypt.SHA3.SpongeFun
open Spec.SHA3 (SPONGE KECCAK_f)
open scoped Spec.Notations
open scoped Spec.SHA3

variable [SLCommon.Params] [BlockSponge.Params]

/-- A state of the sponge of the security proof, a block and a capacity, as the bit string of
FIPS 202: the block's bits, then the capacity's. -/
def enc (s : block × capacity) : Vector Bool 1600 :=
  Vector.ofFn fun i : Fin 1600 => (ofblock s.1 ++ ofcapacity s.2).getD i false

/-- A bit string as a state: its first `r` bits, and the rest. -/
def dec (S : Vector Bool 1600) : block × capacity :=
  (mkblock (S.toList.take r.toNat), mkcapacity (S.toList.drop r.toNat))

/-- A function on bit strings as a function on states. -/
def onState (f : Vector Bool 1600 → Vector Bool 1600) (s : block × capacity) :
    block × capacity :=
  dec (f (enc s))

/-- A block as a bit vector of the rate's length. -/
def blockVec (R : ℕ) (x : block) : Vector Bool R :=
  Vector.ofFn fun i : Fin R => (ofblock x).getD i false

section
variable {R : ℕ}

omit [BlockSponge.Params] in
/-- A block has `R` bits. -/
theorem length_ofblock (hR : r = (R : ℤ)) (x : block) : (ofblock x).length = R := by
  have h : size (ofblock x) = r := BitWord.size_word ge0_r x
  rw [hR] at h
  have h' : ((ofblock x).length : ℤ) = R := h
  exact_mod_cast h'

omit [BlockSponge.Params] in
/-- The rate as a natural number. -/
theorem r_toNat (hR : r = (R : ℤ)) : r.toNat = R := by rw [hR]; simp

omit [BlockSponge.Params] in
/-- A capacity has `1600 - R` bits. -/
theorem length_ofcapacity (hC : c = 1600 - (R : ℤ)) (y : capacity) :
    (ofcapacity y).length = 1600 - R := by
  have h : size (ofcapacity y) = c := BitWord.size_word ge0_c y
  rw [hC] at h
  have h' : ((ofcapacity y).length : ℤ) = 1600 - R := h
  omega

omit [BlockSponge.Params] in
/-- The first `R` bits of an encoding are the block's. -/
theorem enc_getElem_lt (hR : r = (R : ℤ)) (hRb : R < 1600) (s : block × capacity) (i : ℕ)
    (hi : i < R) :
    (enc s)[i]'(by omega) = (ofblock s.1)[i]'(by rw [length_ofblock hR]; exact hi) := by
  have hl := length_ofblock hR s.1
  simp [enc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : i < (ofblock s.1).length),
    List.getElem?_eq_getElem (by omega : i < (ofblock s.1).length)]

omit [BlockSponge.Params] in
/-- The bits of an encoding from `R` on are the capacity's. -/
theorem enc_getElem_ge (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (s : block × capacity)
    (i : ℕ) (hi : R ≤ i) (hi' : i < 1600) :
    (enc s)[i] = (ofcapacity s.2)[i - R]'(by rw [length_ofcapacity hC]; omega) := by
  have hl := length_ofblock hR s.1
  have hl' := length_ofcapacity hC s.2
  simp [enc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : (ofblock s.1).length ≤ i), hl,
    List.getElem?_eq_getElem (by omega : i - R < (ofcapacity s.2).length)]

omit [BlockSponge.Params] in
/-- A bit string is the encoding of the state it decodes to. -/
theorem enc_dec (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (hRb : R < 1600)
    (S : Vector Bool 1600) : enc (dec S) = S := by
  have hb : ofblock (dec S).1 = S.toList.take R := by
    simp only [dec, r_toNat hR]
    exact BitWord.ofwordK _ (by simp [size, hR]; omega)
  have hcp : ofcapacity (dec S).2 = S.toList.drop R := by
    simp only [dec, r_toNat hR]
    exact BitWord.ofwordK _ (by simp [size, hC]; omega)
  apply Vector.ext
  intro i hi
  by_cases h : i < R
  · rw [enc_getElem_lt hR hRb _ i h]
    simp [hb]
  · rw [enc_getElem_ge hR hC _ i (by omega) hi]
    simp [hcp]
    congr 1; omega

omit [BlockSponge.Params] in
/-- `onState f` acts on encodings as `f`. -/
theorem enc_onState (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (hRb : R < 1600)
    (f : Vector Bool 1600 → Vector Bool 1600) (s : block × capacity) :
    enc (onState f s) = f (enc s) :=
  enc_dec hR hC hRb _

omit [BlockSponge.Params] in
/-- The bits of a sum of blocks. -/
theorem ofblock_xor (a b : block) :
    ofblock (a +^ b) = List.zipWith xor (ofblock a) (ofblock b) := by
  obtain ⟨la, ha⟩ := a
  obtain ⟨lb, hb⟩ := b
  rfl

omit [SLCommon.Params] [BlockSponge.Params] in
/-- The bits of the zero string of the specification. -/
theorem zero_getElem (i : ℕ) (hi : i < 1600) : (0 : Vector Bool 1600)[i] = false := by
  change (Spec.Bits.ofNatLE 0 : Vector Bool 1600)[i] = false
  simp [Spec.Bits.ofNatLE]

omit [SLCommon.Params] [BlockSponge.Params] in
/-- The bits of the specification's exclusive or. -/
theorem xor_getElem {n : ℕ} (a b : Vector Bool n) (i : ℕ) (hi : i < n) :
    (a ⊕ b)[i] = (a[i] != b[i]) := by
  change (Vector.zipWith (· != ·) a b)[i] = _
  simp

omit [BlockSponge.Params] in
/-- The zero state is the zero bit string. -/
theorem enc_zero (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (hRb : R < 1600) :
    enc (b0, c0) = (0 : Vector Bool 1600) := by
  apply Vector.ext
  intro i hi
  rw [zero_getElem i hi]
  by_cases h : i < R
  · rw [enc_getElem_lt hR hRb _ i h]
    change (List.replicate _ false)[i]'_ = false
    simp
  · rw [enc_getElem_ge hR hC _ i (by omega) hi]
    change (List.replicate _ false)[i - R]'_ = false
    simp

omit [BlockSponge.Params] in
/-- Adding a block to the state's block is the exclusive or with the block, zero-extended. -/
theorem enc_xor (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (hRb : R < 1600)
    (s : block × capacity) (x : block) :
    enc (s.1 +^ x, s.2) = enc s ⊕ Spec.Bits.zeroExtend (blockVec R x) 1600 := by
  have hlx := length_ofblock hR x
  have hls := length_ofblock hR s.1
  apply Vector.ext
  intro i hi
  rw [xor_getElem _ _ i hi]
  by_cases h : i < R
  · rw [enc_getElem_lt hR hRb _ i h, enc_getElem_lt hR hRb _ i h]
    simp [ofblock_xor, Spec.Bits.zeroExtend, blockVec, h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < (ofblock x).length)]
  · rw [enc_getElem_ge hR hC _ i (by omega) hi, enc_getElem_ge hR hC _ i (by omega) hi]
    simp [Spec.Bits.zeroExtend, h]

omit [BlockSponge.Params] in
/-- Absorbing blocks, on encodings: the fold of FIPS 202's absorption step. -/
theorem enc_absorbFun (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (hRb : R < 1600)
    (f : Vector Bool 1600 → Vector Bool 1600) (s : block × capacity) (xs : List block) :
    enc (absorbFun (onState f) s xs) =
      (xs.map (blockVec R)).foldl (fun S Pi => f (S ⊕ Spec.Bits.zeroExtend Pi 1600)) (enc s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [absorbFun, List.map_cons, List.foldl_cons]
    rw [ih, enc_onState hR hC hRb, enc_xor hR hC hRb]

omit [BlockSponge.Params] in
/-- The padding of FIPS 202 (`pad10*1`) is the padding of the security proof. -/
theorem toList_pad (hR : r = (R : ℤ)) {l : ℕ} (N : Vector Bool l) :
    (N ‖ Spec.SHA3.«pad10*1» R l).toList = pad N.toList := by
  have h0 : (0 : ℤ) ≤ num0 (l : ℤ) := num0_ge0 _
  simp [pad, mkpad, rcons, nseq, num0, size, hR, Spec.SHA3.«pad10*1»,
    Spec.SHA3.padLen.j]
  rw [show (-2 + -(l : ℤ)) = -(l : ℤ) - 2 by ring]
  change (N ++ ((#v[true] ++ Vector.replicate _ false) ++ #v[true])).toList = _
  simp only [Vector.toList_append]
  rfl

omit [BlockSponge.Params] in
/-- The blocks of a list of `k * R` bits, as bit vectors. -/
theorem bits2blocks_blockVec (hR : r = (R : ℤ)) (hR0 : 0 < R) (k : ℕ) (lst : List Bool)
    (hl : lst.length = k * R) :
    (bits2blocks lst).map (blockVec R) =
      List.ofFn (fun i : Fin k =>
        (Vector.ofFn fun j : Fin R => lst.getD (i * R + j) false : Vector Bool R)) := by
  induction k generalizing lst with
  | zero =>
    have : lst = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this
    simp [bits2blocks, chunk_nil]
  | succ k ih =>
    have hr0 : (0 : ℤ) < r := by rw [hR]; exact_mod_cast hR0
    have hsz : r ≤ size lst := by simp only [size, hR, hl]; push_cast; nlinarith
    have hd : (drop r lst).length = k * R := by
      simp only [drop, r_toNat hR, List.length_drop, hl]
      rw [Nat.succ_mul]; omega
    have ht : ofblock (mkblock (take r lst)) = lst.take R := by
      simp only [take, r_toNat hR]
      exact BitWord.ofwordK _ (by simp [size, hR, hl]; nlinarith)
    rw [bits2blocks, chunk, chunk_cons' r lst hr0 hsz, List.map_cons, List.map_cons,
      List.ofFn_succ]
    congr 1
    · apply Vector.ext
      intro j hj
      simp [blockVec, ht, List.getD_eq_getElem?_getD]
    · have := ih (drop r lst) hd
      rw [bits2blocks, chunk] at this
      rw [this]
      congr 1
      funext i
      congr 1
      funext j
      simp only [drop, r_toNat hR, List.getD_eq_getElem?_getD, List.getElem?_drop, Fin.val_succ]
      congr 2
      ring

omit [SLCommon.Params] [BlockSponge.Params] in
/-- The blocks of FIPS 202's `blocks`, as a list. -/
theorem toList_blocks (hR0 : 0 < R) {m k : ℕ} (P : Vector Bool m) (hm : m = k * R)
    (hdiv : m % R = 0) :
    (Spec.SHA3.blocks P R hR0 hdiv).toList =
      List.ofFn (fun i : Fin k =>
        (Vector.ofFn fun j : Fin R => P.toList.getD (i * R + j) false : Vector Bool R)) := by
  have hk : m / R = k := by rw [hm]; exact Nat.mul_div_cancel _ hR0
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2
    have hi : i < k := by simpa using h2
    have hb : i * R + R ≤ m := by rw [hm]; nlinarith
    simp only [Spec.SHA3.blocks, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_ofFn,
      Spec.slice]
    apply Vector.ext
    intro j hj
    simp [List.getD_eq_getElem?_getD, Vector.getElem?_eq_getElem (by omega : i * R + j < m)]

omit [BlockSponge.Params] in
/-- **Absorption**: the state FIPS 202 reaches on the padded input is the encoding of the state
of `absorbFun` on the input's padded blocks. -/
theorem absorb_eq (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (hRb : 0 < R ∧ R < 1600)
    (f : Vector Bool 1600 → Vector Bool 1600) {l : ℕ} (N : Vector Bool l) :
    Spec.SHA3.SPONGE.absorb f R (N ‖ Spec.SHA3.«pad10*1» R l)
        (Spec.SHA3.padLen_dvd R l hRb.1) hRb.1 =
      enc (absorbFun (onState f) (b0, c0) (pad2blocks N.toList)) := by
  have hdiv := Spec.SHA3.padLen_dvd R l hRb.1
  have hm : l + Spec.SHA3.padLen R l = (l + Spec.SHA3.padLen R l) / R * R :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)).symm
  have hlen : (pad N.toList).length = (l + Spec.SHA3.padLen R l) / R * R := by
    rw [← toList_pad hR N, Vector.length_toList]; exact hm
  rw [Spec.SHA3.SPONGE_absorb_eq_blocks, Spec.SHA3.absorbBlocks, ← Vector.foldl_toList,
    toList_blocks hRb.1 _ hm hdiv, toList_pad hR N,
    ← bits2blocks_blockVec hR hRb.1 _ _ hlen, enc_absorbFun hR hC hRb.2,
    enc_zero hR hC hRb.2]
  rfl

omit [SLCommon.Params] [BlockSponge.Params] in
/-- `getD` inside a vector's bounds (stated for any vector: nothing to compute). -/
theorem vector_getD_eq_getElem {α : Type} {n : ℕ} (v : Vector α n) (i : ℕ) (h : i < n) (d : α) :
    v.getD i d = v[i] := by
  simp [Vector.getD, h]

omit [SLCommon.Params] [BlockSponge.Params] in
/-- `getD` inside a list's bounds. -/
theorem list_getD_eq_getElem {α : Type} (l : List α) (i : ℕ) (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

omit [BlockSponge.Params] in
/-- `k` squeezed blocks have `k * R` bits. -/
theorem length_squeezeFun (hR : r = (R : ℤ)) (p : block × capacity → block × capacity) (k : ℕ)
    (s : block × capacity) : (squeezeFun p k s).length = k * R := by
  induction k generalizing s with
  | zero => simp [squeezeFun]
  | succ k ih => simp [squeezeFun, ih, length_ofblock hR]; ring

omit [BlockSponge.Params] in
/-- **Squeezing**, bit by bit: bit `j` of the output is bit `j % R` of the state after `j / R`
applications of the permutation. -/
theorem getD_squeezeFun (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ)) (hRb : 0 < R ∧ R < 1600)
    (f : Vector Bool 1600 → Vector Bool 1600) (k : ℕ) (s : block × capacity) (j : ℕ)
    (hj : j < k * R) :
    (squeezeFun (onState f) k s).getD j false = (f^[j / R] (enc s)).getD (j % R) false := by
  induction k generalizing s j with
  | zero => simp at hj
  | succ k ih =>
    have hl := length_ofblock hR s.1
    rw [squeezeFun]
    by_cases h : j < R
    · rw [List.getD_append _ _ _ _ (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
        Function.iterate_zero, id, vector_getD_eq_getElem _ j (by omega),
        enc_getElem_lt hR hRb.2 s j h, list_getD_eq_getElem _ j (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl,
        ih (onState f s) (j - R) (by rw [Nat.succ_mul] at hj; omega),
        enc_onState hR hC hRb.2, ← Function.iterate_succ_apply,
        Nat.div_eq_sub_div hRb.1 (by omega : R ≤ j), Nat.mod_eq_sub_mod (by omega : j ≥ R)]

omit [BlockSponge.Params] in
/-- **The sponge of the security proof is the sponge of FIPS 202.**  At the rate `R` (and the
capacity `1600 - R`), over the function `onState f` on states, `spongeFun` returns the bits of
`SPONGE f R N d` on the bits of `N`. -/
theorem spongeFun_eq_SPONGE (hR : r = (R : ℤ)) (hC : c = 1600 - (R : ℤ))
    (hRb : 0 < R ∧ R < 1600) (f : Vector Bool 1600 → Vector Bool 1600) {l : ℕ}
    (N : Vector Bool l) (d : ℕ) :
    spongeFun (onState f) (N.toList, (d : ℤ)) =
      (SPONGE f R N d hRb (le_of_lt hRb.2)).toList := by
  have hK : d ≤ (((d : ℤ) + r - 1) / r).toNat * R := by
    have h1 := needed_blocks_suff (d : ℤ)
    have h2 : (0 : ℤ) ≤ ((d : ℤ) + r - 1) / r :=
      Int.ediv_nonneg (by have := ge2_r; omega) ge0_r
    rw [hR] at h1 h2 ⊢
    zify
    rw [Int.toNat_of_nonneg h2]
    exact h1
  have hsq := Spec.SHA3.SPONGE_squeeze_eq_trunc_blocks f
    (Spec.SHA3.SPONGE.absorb f R (N ‖ Spec.SHA3.«pad10*1» R l)
      (Spec.SHA3.padLen_dvd R l hRb.1) hRb.1) hRb _ hK
  have hS : SPONGE f R N d hRb (le_of_lt hRb.2) =
      Spec.SHA3.SPONGE.squeeze f R #v[] (Spec.SHA3.SPONGE.absorb f R
        (N ‖ Spec.SHA3.«pad10*1» R l) (Spec.SHA3.padLen_dvd R l hRb.1) hRb.1) hRb := by
    unfold SPONGE; rfl
  rw [hS, hsq, absorb_eq hR hC hRb]
  apply List.ext_getElem
  · simp [spongeFun, take, length_squeezeFun hR]
    exact hK
  · intro j h1 h2
    have hjd : j < d := by simpa using h2
    have hjK : j < (((d : ℤ) + r - 1) / r).toNat * R := lt_of_lt_of_le hjd hK
    have hg := getD_squeezeFun hR hC hRb f _
      (absorbFun (onState f) (b0, c0) (pad2blocks N.toList)) j hjK
    simp only [spongeFun, take, Int.toNat_natCast, List.getElem_take, Vector.getElem_toList,
      Spec.SHA3.Trunc_getElem' _ _ j hjd, Vector.getElem_cast,
      Spec.SHA3.squeezeBlocks_getElem f R hRb.1 (le_of_lt hRb.2) _ _ j hjK]
    have hm : j % R < 1600 := by have := Nat.mod_lt j hRb.1; omega
    rw [list_getD_eq_getElem _ j (by rw [length_squeezeFun hR]; exact hjK),
      vector_getD_eq_getElem _ _ hm] at hg
    exact hg

end
end GaudisCrypt.Examples.SymCryptSha3
