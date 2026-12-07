import GaudisCrypt.Examples.SHA3.Impl.EclibExtra
import GaudisCrypt.Lib.Jasmin.JMemory
import GaudisCrypt.Lib.Jasmin.JWordLemmas

/-!
# Lists of Jasmin words (EasyCrypt `proof/impl/JWordList.ec`), first slice

Lists of bytes and of 64-bit words, the conversion between them, and the lists read from memory
(`memread`, `memread64`), under EasyCrypt's names, ported as the proofs need them.

Translation:
* `op w8L2w64L (l : W8.t list) = map W8u8.pack8 (chunk 8 (chunkfill W8.zero 8 l))`: the bytes
  in groups of eight, the last group filled with zeros.  Here it is defined by what EasyCrypt
  proves about it (`size_w8L2w64L`, `nth_w8L2w64L`): the list of `(size l - 1) / 8 + 1` words
  whose `i`-th is made of the bytes `8 * i + j` of `l`.  `pack8` of eight bytes is
  `JWord.ofBytes 8`.
* `w64L2w8L`, `stores8`, `stores64` likewise: by their elements, EasyCrypt's lemmas kept.
* `m.[a]`, a byte of the memory, is `m a`; `loadW8 m a` is that byte (`loadW8E`).

Not ported yet: the lists of bits (`w8L2bits`, `w64L2bits` and back) and the lemmas on `drop`,
`cat`, `split`.
-/

namespace GaudisCrypt.SHA3.Impl.JWordList

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin EclibExtra

/-! ## `W8` lists to `W64` lists -/

/-- `op w8L2w64L` (see the file's docstring). -/
def w8L2w64L (l : List W8.t) : List W64.t :=
  mkseq (fun i => JWord.ofBytes 8 fun j => nth 0 l (8 * i + j)) ((size l - 1) / 8 + 1)

/-- `lemma w8L2w64L_nil`. -/
theorem w8L2w64L_nil : w8L2w64L [] = [] := by
  simp [w8L2w64L, size, mkseq, iota_]

/-- `lemma size_w8L2w64L`. -/
theorem size_w8L2w64L (l : List W8.t) : size (w8L2w64L l) = (size l - 1) / 8 + 1 := by
  have := size_ge0 l
  rw [w8L2w64L, size_mkseq]
  omega

/-- `lemma size_w8L2w64L'`. -/
theorem size_w8L2w64L' (l : List W8.t) (h : 8 ∣ size l) : size (w8L2w64L l) = size l / 8 := by
  rw [size_w8L2w64L]
  omega

/-- `lemma nth_w8L2w64L`. -/
theorem nth_w8L2w64L (l : List W8.t) (i : ℤ) :
    nth 0 (w8L2w64L l) i = JWord.ofBytes 8 fun j => nth 0 l (8 * i + j) := by
  have hs := size_ge0 l
  by_cases h : 0 ≤ i ∧ i < (size l - 1) / 8 + 1
  · rw [w8L2w64L, nth_mkseq _ _ _ _ h]
  · rw [nth_out _ _ _ (by rw [size_w8L2w64L]; exact h),
      JWord.ofBytes_congr (g := fun _ => 0), JWord.ofBytes_zero]
    intro j hj
    exact nth_out _ _ _ (by omega)

/-! ## `W64` lists to `W8` lists -/

/-- `op w64L2w8L (l : W64.t list) = flatten (map W8u8.to_list l)`: the bytes of the words.  As
`w8L2w64L`, defined by its elements (`size_w64L2w8L`, `nth_w64L2w8L`). -/
def w64L2w8L (l : List W64.t) : List W8.t :=
  mkseq (fun i => JWord.byte (nth 0 l (i / 8)) (i % 8).toNat) (8 * size l)

/-- `lemma w64L2w8L_nil`. -/
theorem w64L2w8L_nil : w64L2w8L [] = [] := by
  simp [w64L2w8L, size, mkseq, iota_]

/-- `lemma size_w64L2w8L`. -/
theorem size_w64L2w8L (l : List W64.t) : size (w64L2w8L l) = 8 * size l := by
  have := size_ge0 l
  rw [w64L2w8L, size_mkseq]
  omega

/-- `lemma nth_w64L2w8L`. -/
theorem nth_w64L2w8L (l : List W64.t) (i : ℤ) :
    nth 0 (w64L2w8L l) i = JWord.byte (nth 0 l (i / 8)) (i % 8).toNat := by
  have hs := size_ge0 l
  by_cases h : 0 ≤ i ∧ i < 8 * size l
  · rw [w64L2w8L, nth_mkseq _ _ _ _ h]
  · rw [nth_out _ _ _ (by rw [size_w64L2w8L]; exact h), nth_out _ _ _ (by omega),
      JWord.byte_zero]

/-- `lemma take_w64L2w8L`. -/
theorem take_w64L2w8L (n : ℤ) (l : List W64.t) :
    take (8 * n) (w64L2w8L l) = w64L2w8L (take n l) := by
  by_cases hn : n ≤ 0
  · rw [take_le0 _ _ (by omega), take_le0 _ _ hn, w64L2w8L_nil]
  have hs := size_ge0 l
  apply eq_from_nth 0
  · rw [size_take _ _ (by omega), size_w64L2w8L, size_w64L2w8L, size_take _ _ (by omega)]
    split_ifs <;> omega
  · intro i h0 hi
    rw [size_take _ _ (by omega), size_w64L2w8L] at hi
    have hi' : i < 8 * n := by split_ifs at hi <;> omega
    rw [nth_take _ _ _ _ (by omega) hi', nth_w64L2w8L, nth_w64L2w8L,
      nth_take _ _ _ _ (by omega) (by omega)]

/-! ## Memory operations -/

/-- `op stores8 mem out l` (EasyCrypt's `stores` under a name of its own): the memory with the
bytes `l` at `out`.  EasyCrypt folds `storeW8` over the list; here the memory is given byte by
byte, and the lemmas are EasyCrypt's.  (The address is written `ℤ`, which `address` abbreviates:
`omega` does not read a comparison stated at the abbreviation.) -/
def stores8 (m : global_mem_t) (a : ℤ) (l : List W8.t) : global_mem_t :=
  fun b => if a ≤ b ∧ b < a + size l then nth 0 l (b - a) else m b

/-- `lemma stores8_nil`. -/
theorem stores8_nil (mem : global_mem_t) (out : ℤ) : stores8 mem out [] = mem := by
  have e : size ([] : List W8.t) = 0 := rfl
  funext b
  unfold stores8
  split_ifs <;> first | omega | rfl

/-- `lemma stores8_rcons`. -/
theorem stores8_rcons (mem : global_mem_t) (out : ℤ) (x : W8.t) (xs : List W8.t) :
    stores8 mem out (rcons xs x) = storeW8 (stores8 mem out xs) (out + size xs) x := by
  have hs := size_ge0 xs
  funext b
  simp only [storeW8E]
  unfold stores8
  rw [size_rcons, nth_rcons]
  split_ifs <;> first | omega | rfl

/-- `lemma stores8_cat`. -/
theorem stores8_cat (mem : global_mem_t) (out : ℤ) (l1 l2 : List W8.t) :
    stores8 mem out (l1 ++ l2) = stores8 (stores8 mem out l1) (out + size l1) l2 := by
  have hs1 := size_ge0 l1
  have hs2 := size_ge0 l2
  funext b
  unfold stores8
  rw [size_cat, nth_cat]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- `op stores64 mem a w`: the memory with the words `w` at `a` (see `stores8`). -/
def stores64 (m : global_mem_t) (a : ℤ) (w : List W64.t) : global_mem_t :=
  fun b => if a ≤ b ∧ b < a + 8 * size w then
    JWord.byte (nth 0 w ((b - a) / 8)) ((b - a) % 8).toNat else m b

/-- `lemma stores64_nil`. -/
theorem stores64_nil (mem : global_mem_t) (a : ℤ) : stores64 mem a [] = mem := by
  have e : size ([] : List W64.t) = 0 := rfl
  funext b
  unfold stores64
  split_ifs <;> first | omega | rfl

/-- `lemma stores64_rcons`. -/
theorem stores64_rcons (mem : global_mem_t) (out : ℤ) (xs : List W64.t) (x : W64.t) :
    stores64 mem out (rcons xs x) = storeW64 (stores64 mem out xs) (out + 8 * size xs) x := by
  have hs := size_ge0 xs
  funext b
  change _ = storeW 8 (stores64 mem out xs) (out + 8 * size xs) x b
  unfold storeW stores64
  rw [size_rcons, nth_rcons]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- `lemma stores64_stores8`. -/
theorem stores64_stores8 (mem : global_mem_t) (out : ℤ) (l : List W64.t) :
    stores64 mem out l = stores8 mem out (w64L2w8L l) := by
  funext b
  unfold stores64 stores8
  rw [size_w64L2w8L, nth_w64L2w8L]

/-- `op memread`: the list of `sz` bytes of the memory at `a`. -/
def memread (m : global_mem_t) (a : address) (sz : ℤ) : List W8.t := mkseq (fun i => m (a + i)) sz

/-- `lemma size_memread`. -/
theorem size_memread (mem : global_mem_t) (a sz : ℤ) (h : 0 ≤ sz) :
    size (memread mem a sz) = sz := by
  rw [memread, size_mkseq]; omega

/-- `lemma nth_memread`. -/
theorem nth_memread (mem : global_mem_t) (in_ inlen i : ℤ) (h : 0 ≤ i ∧ i < inlen) :
    nth 0 (memread mem in_ inlen) i = loadW8 mem (in_ + i) := by
  rw [memread, nth_mkseq _ _ _ _ h, loadW8E]

/-- `lemma memread0`. -/
theorem memread0 (mem : global_mem_t) (in_ : ℤ) : memread mem in_ 0 = [] := rfl

/-- `lemma memread1`. -/
theorem memread1 (mem : global_mem_t) (in_ : ℤ) : memread mem in_ 1 = [loadW8 mem in_] := by
  rw [memread, mkseq1, loadW8E, add_zero]

/-- `lemma memread_add`. -/
theorem memread_add (mem : global_mem_t) (in_ x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    memread mem in_ (x + y) = memread mem in_ x ++ memread mem (in_ + x) y := by
  simp only [memread, mkseq_add _ _ _ hx hy, add_assoc]

/-- `lemma memreadS`. -/
theorem memreadS (mem : global_mem_t) (in_ x : ℤ) (hx : 0 ≤ x) :
    memread mem in_ (x + 1) = rcons (memread mem in_ x) (loadW8 mem (in_ + x)) := by
  rw [memread_add _ _ _ _ hx (by norm_num), memread1, cats1]

/-- `lemma drop_memread`. -/
theorem drop_memread (n : ℤ) (mem : global_mem_t) (ptr k : ℤ) (h : 0 ≤ n ∧ n ≤ k) :
    drop n (memread mem ptr k) = memread mem (ptr + n) (k - n) := by
  have e : memread mem ptr k = memread mem ptr n ++ memread mem (ptr + n) (k - n) := by
    rw [← memread_add _ _ _ _ h.1 (by omega)]
    congr 1; omega
  have hs : (memread mem ptr n).length = n.toNat := by
    have := size_memread mem ptr n h.1
    unfold size at this
    omega
  rw [e]
  unfold drop
  rw [← hs, List.drop_left]

/-- `lemma take_memread`. -/
theorem take_memread (n : ℤ) (mem : global_mem_t) (ptr k : ℤ) (hn : 0 ≤ n) :
    take n (memread mem ptr k) = memread mem ptr (min n k) := by
  rw [memread, take_mkseq _ _ _ hn, memread]

/-- `op memread64`: the list of `n` 64-bit words of the memory at `a`. -/
def memread64 (m : global_mem_t) (a : address) (n : ℤ) : List W64.t :=
  mkseq (fun i => loadW64 m (a + 8 * i)) n

/-- `lemma memread64_0`. -/
theorem memread64_0 (mem : global_mem_t) (in_ : ℤ) : memread64 mem in_ 0 = [] := rfl

/-- `lemma memread64_1`. -/
theorem memread64_1 (mem : global_mem_t) (in_ : ℤ) :
    memread64 mem in_ 1 = [loadW64 mem in_] := by
  rw [memread64, mkseq1, mul_zero, add_zero]

/-- `lemma size_memread64`. -/
theorem size_memread64 (mem : global_mem_t) (a sz : ℤ) (h : 0 ≤ sz) :
    size (memread64 mem a sz) = sz := by
  rw [memread64, size_mkseq]; omega

/-- `lemma nth_memread64`. -/
theorem nth_memread64 (m : global_mem_t) (a sz i : ℤ) (h : 0 ≤ i ∧ i < sz) :
    nth 0 (memread64 m a sz) i = loadW64 m (a + 8 * i) := by
  rw [memread64, nth_mkseq _ _ _ _ h]

/-- `lemma memread64E`. -/
theorem memread64E (m : global_mem_t) (a sz : ℤ) :
    memread64 m a sz = w8L2w64L (memread m a (8 * sz)) := by
  apply eq_from_nth 0
  · rw [memread64, size_mkseq, size_w8L2w64L, memread, size_mkseq]; omega
  · rw [memread64, size_mkseq]
    intro i h0 hi
    rw [nth_w8L2w64L, ← memread64, nth_memread64 _ _ _ _ ⟨h0, by omega⟩]
    change loadW 8 m (a + 8 * i) = _
    unfold loadW
    apply JWord.ofBytes_congr
    intro j hj
    rw [nth_memread _ _ _ _ ⟨by omega, by omega⟩, loadW8E, add_assoc]

/-- `lemma memread64_add`. -/
theorem memread64_add (mem : global_mem_t) (in_ x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    memread64 mem in_ (x + y) = memread64 mem in_ x ++ memread64 mem (in_ + 8 * x) y := by
  simp only [memread64, mkseq_add _ _ _ hx hy, mul_add, add_assoc]

/-- `lemma memread64S`. -/
theorem memread64S (mem : global_mem_t) (in_ i : ℤ) (hi : 0 ≤ i) :
    memread64 mem in_ (i + 1) = rcons (memread64 mem in_ i) (loadW64 mem (in_ + 8 * i)) := by
  rw [memread64_add _ _ _ _ hi (by norm_num), memread64_1, cats1]

end GaudisCrypt.SHA3.Impl.JWordList
