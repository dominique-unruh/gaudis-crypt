import GaudisCrypt.Language.Variables

/-!
# Variable names as clone paths

A module variable `M.x` of a cloneable theory `X.Y.Z` (`Syntax/Theory.lean`) is the slot named
`"X.Y.Z.M.x/" ++ c`, where `c` is the theory's clone name, unknown inside the theory.  A clone
named `A.B.C` sets `c` to `"A.B.C"` (outside any cloneable theory) or to `"A.B.C/" ++ c'`
(inside a cloneable theory whose clone name is `c'`; written `sub "A.B.C/" c'`).  The full name
of a variable is the path of clones that leads to it, innermost first:
`"X.Y.Z.M.x/A.B.C/A.B.D"` is `M.x` of the clone `A.B.C` of `X.Y.Z` made inside a theory that was
then cloned as `A.B.D`.

The known part comes first so that the key, `VariableName.encode`, shows it: `encode` is a
numeral whose least significant digits are the first characters, and
`encode (p ++ c) = encode p + 0x110000 ^ p.length * encode c` (`encode_append`).  A slot
`p ++ c` carries this key with `encode p` and `p.length` as literals, and instance search
compares two keys on the digits both know (`natNe_gen₁`, `natNe_lit₁`, …), with the literal
arithmetic evaluated by the unifier (`NatNe'`).  A plain `global_var`'s literal key is compared
the same way: its name has no `/`, so it differs from every clone path.
-/

namespace GaudisCrypt.ClonePath

open GaudisCrypt

/-- The name of a clone made inside a cloneable theory: `a`, the clone's full name and `/`,
before `c`, that theory's clone name.  A definition of its own, not `a ++ c`: where both are
literals (the theory cloned in turn, at top level), `simp` would merge them into one literal in
some occurrences of a variable and not in others, and a variable would have two spellings. -/
def sub (a c : String) : String := a ++ c

local notation "B" => (1114112 : Nat)
local notation "BP" L => Nat.pow 1114112 L

theorem encodeChars_append (cs ds : List Char) :
    VariableName.encodeChars (cs ++ ds) =
      VariableName.encodeChars cs + B ^ cs.length * VariableName.encodeChars ds := by
  induction cs with
  | nil => simp [VariableName.encodeChars]
  | cons c cs ih =>
    simp only [List.cons_append, VariableName.encodeChars, ih, List.length_cons]; ring

theorem encode_append (p c : String) :
    VariableName.encode (p ++ c) =
      VariableName.encode p + B ^ p.toList.length * VariableName.encode c := by
  simp only [VariableName.encode, String.toList_append, encodeChars_append]

/-- The key of the slot `p ++ c`, in the form instance search reads: `P` and `L` literals. -/
theorem key_append (p c : String) {P L : Nat} (hP : P = VariableName.encode p)
    (hL : L = p.toList.length) :
    P + (BP L) * VariableName.encode c = VariableName.encode (p ++ c) := by
  rw [encode_append, hP, hL, Nat.pow_eq]

private theorem length_of_list (cs : List Char) (n : Nat) (h : n = cs.length) :
    n = (String.ofList cs).toList.length := by
  simpa only [String.toList_ofList] using h

open Lean Meta in
/-- The theorem `name : ∀ c, P + 0x110000 ^ L * encode c = encode (p ++ c)`, `P` and `L` the
literals of `p`. Prove both the key and length on the same explicit character list once,
then reuse the theorem for every instantiation of the slot. -/
def addPrefixKeyTheorem (name : Name) (p : String) : MetaM Unit := do
  let chars := toExpr p.toList
  let P := mkNatLit (VariableName.encode p)
  let L := mkNatLit p.toList.length
  let keyPf := VariableName.mkKeyProof chars P
  let lenPf := mkApp3 (mkConst ``length_of_list) chars L
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) L)
  let val := Expr.lam `c (mkConst ``String)
    (mkAppN (mkConst ``ClonePath.key_append) #[mkStrLit p, .bvar 0, P, L, keyPf, lenPf])
    .default
  let ty ← inferType val
  addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })

theorem mod_shift (p L k n : Nat) (hn : n ≤ L) : (p + (BP L) * k) % (BP n) = p % (BP n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.pow_eq]
  rw [pow_add, mul_assoc, Nat.add_mul_mod_self_left]

/-- `a ≤ b`, for literals (`a ≤ a`, or `a < b` by `NatLt`). -/
class NatLe (a b : Nat) : Prop where
  le : a ≤ b
instance (a : Nat) : NatLe a a := ⟨le_rfl⟩
instance (a b : Nat) [h : NatLt a b] : NatLe a b := ⟨h.lt.le⟩

/-- `0 < n`, for `n` a closed expression on literals: the pattern `k + 1` is an offset, so the
unifier evaluates `n`. -/
class NatPos (n : Nat) : Prop where
  pos : 0 < n
instance (k : Nat) : NatPos (k + 1) := ⟨by omega⟩

/-- `x ≠ y`, for closed expressions on literals (`NatNe` needs literals on one side). -/
class NatNe' (x y : Nat) : Prop where
  ne : x ≠ y
instance (x y : Nat) [h : NatPos (y - x)] : NatNe' x y := ⟨by have := h.pos; omega⟩
instance (x y : Nat) [h : NatPos (x - y)] : NatNe' x y := ⟨by have := h.pos; omega⟩

/-! Keys of two clone paths: compared on the shorter known part's digits.  Tried first (`high`):
inside a theory every pair of its variables is of this form, and the instances for a literal key
below fail slowly on it (their arithmetic on a key that is no literal is not evaluated but
unfolded). -/

instance (priority := high) natNe_gen₁ (p₁ p₂ L₁ L₂ k₁ k₂ : Nat) [hl : NatLe L₁ L₂]
    [h : NatNe' (p₁ % (BP L₁)) (p₂ % (BP L₁))] :
    NatNe (p₁ + (BP L₁) * k₁) (p₂ + (BP L₂) * k₂) :=
  ⟨fun e => h.ne (by rw [← mod_shift p₁ L₁ k₁ L₁ le_rfl, ← mod_shift p₂ L₂ k₂ L₁ hl.le, e])⟩

instance (priority := high) natNe_gen₂ (p₁ p₂ L₁ L₂ k₁ k₂ : Nat) [hl : NatLe L₂ L₁]
    [h : NatNe' (p₁ % (BP L₂)) (p₂ % (BP L₂))] :
    NatNe (p₁ + (BP L₁) * k₁) (p₂ + (BP L₂) * k₂) :=
  ⟨fun e => h.ne (by rw [← mod_shift p₁ L₁ k₁ L₂ hl.le, ← mod_shift p₂ L₂ k₂ L₂ le_rfl, e])⟩

/-! A literal key and a clone path's key.  Tried last (`low`), see above. -/

instance (priority := low) natNe_lit₁ (a p L k : Nat) [h : NatNe' (a % (BP L)) (p % (BP L))] :
    NatNe a (p + (BP L) * k) :=
  ⟨fun e => h.ne (by rw [e, mod_shift p L k L le_rfl])⟩

instance (priority := low) natNe_lit₂ (a p L k : Nat) [h : NatNe' (a % (BP L)) (p % (BP L))] :
    NatNe (p + (BP L) * k) a :=
  ⟨fun e => h.ne (by rw [← e, mod_shift p L k L le_rfl])⟩

/-! The same clone name after known parts of which one extends the other: `p₁ ++ c` and
`p₂ ++ c` with `p₁` a proper prefix of `p₂` differ by length. -/

instance natNe_same₁ (p₁ p₂ L₁ L₂ k : Nat) [hl : NatLe L₁ L₂] [hp : NatLt p₁ p₂] :
    NatNe (p₁ + (BP L₁) * k) (p₂ + (BP L₂) * k) :=
  ⟨fun e => by
    have h1 : (BP L₁) * k ≤ (BP L₂) * k :=
      Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by norm_num) hl.le)
    have := hp.lt; omega⟩

instance natNe_same₂ (p₁ p₂ L₁ L₂ k : Nat) [hl : NatLe L₁ L₂] [hp : NatLt p₁ p₂] :
    NatNe (p₂ + (BP L₂) * k) (p₁ + (BP L₁) * k) :=
  ⟨fun e => (natNe_same₁ p₁ p₂ L₁ L₂ k).ne e.symm⟩

/-- A clone's module variable, at its own name: the alias `C.M.x` is the theory's slot at the
clone's name `n`, here stated at `m` (the name with its known part in one literal), with the
key `k` in the form instance search reads. -/
theorem isGlobalVar_of_name_eq {T : Type} {i : Nonempty T} {n m : String} {k₀ : Nat}
    {h₀ : k₀ = VariableName.encode n} (h : n = m) {k : Nat} (hk : k = VariableName.encode m) :
    Lens.IsGlobalVar (varLens (@VariableName.mk n T i k₀ h₀)) (@VariableName.mk m T i k hk) := by
  subst h; subst h₀; subst hk; exact ⟨rfl, HEq.rfl⟩

end GaudisCrypt.ClonePath
