import GaudisCrypt.Language.Variables

/-!
# Variable names as clone paths

A module variable `M.x` of a cloneable theory `X.Y.Z` (`Syntax/Theory.lean`) is the slot named
`c ++ "/X.Y.Z.M.x"`, where `c` is the theory's clone name, unknown inside the theory.  A clone
named `A.B.C` sets `c` to `"A.B.C"` (outside any cloneable theory) or to `c' ++ "/A.B.C"` (inside
a cloneable theory whose clone name is `c'`).  The full name of a variable is then the path of
clones that leads to it: `"A.B.D/A.B.C/X.Y.Z.M.x"` is `M.x` of the clone `A.B.C` of `X.Y.Z` made
inside a theory that was then cloned as `A.B.D`.

Names whose beginning is unknown are found different by instance search
(`VariableName.NameNe`) from their known ends:

* `c ++ s₁` and `c ++ s₂` (the same `c`) differ when the literals `s₁` and `s₂` do;
* `c ++ s₁` and `d ++ s₂` (any `c`, `d`), or a literal name `n` and `d ++ s₂`, differ when their
  known ends differ in a position both have: compared on the reversed strings' encodings,
  `rkey`, modulo `0x110000 ^ L` with `L` the shorter end's length.

The known ends' encodings are literals that instance search reads off `SuffixKey` instances,
which `module_var` and `clone` emit for every end they make.  A literal name without one (a
`global_var`'s) is compared with a clone path only through `Language`'s instance on literal keys,
that is, not at all: such a pair is not found disjoint.
-/

namespace GaudisCrypt.ClonePath

open GaudisCrypt

local notation "B" => (1114112 : Nat)

theorem encodeChars_append (cs ds : List Char) :
    VariableName.encodeChars (cs ++ ds) =
      VariableName.encodeChars cs + B ^ cs.length * VariableName.encodeChars ds := by
  induction cs with
  | nil => simp [VariableName.encodeChars]
  | cons c cs ih =>
    simp only [List.cons_append, VariableName.encodeChars, ih, List.length_cons]; ring

/-- The encoding of the reversed string: its first digits are the string's last characters. -/
def rkey (s : String) : Nat := VariableName.encodeChars s.toList.reverse

theorem rkey_append (c s : String) :
    rkey (c ++ s) = rkey s + B ^ s.toList.length * rkey c := by
  simp only [rkey, String.toList_append, List.reverse_append, encodeChars_append,
    List.length_reverse]

theorem mod_shift (p L k n : Nat) (hn : n ≤ L) :
    (p + Nat.pow B L * k) % Nat.pow B n = p % Nat.pow B n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.pow_eq]
  rw [pow_add, mul_assoc, Nat.add_mul_mod_self_left]

/-- The literal encodings of a known end `s`: `fk` its key, `rk` its reversed key, `len` its
length.  Emitted by `module_var` and `clone` for every end they make. -/
class SuffixKey (s : String) (fk rk len : outParam Nat) : Prop where
  fk_eq : fk = VariableName.encode s
  rk_eq : rk = rkey s
  len_eq : len = s.toList.length

/-- `n` ends with a string of reversed key `rk` and length `len`. -/
class NameTail (n : String) (rk len : outParam Nat) : Prop where
  tail : ∃ k, rkey n = rk + Nat.pow B len * k

instance (priority := high) nameTail_append (c s : String) {fk rk len : Nat}
    [h : SuffixKey s fk rk len] : NameTail (c ++ s) rk len :=
  ⟨⟨rkey c, by rw [rkey_append, h.rk_eq, h.len_eq, Nat.pow_eq]⟩⟩

instance nameTail_lit (n : String) {fk rk len : Nat} [h : SuffixKey n fk rk len] :
    NameTail n rk len :=
  ⟨⟨0, by rw [h.rk_eq]; simp⟩⟩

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

theorem ne_of_tails {n₁ n₂ : String} {r₁ r₂ L₁ L₂ L : Nat} (h₁ : NameTail n₁ r₁ L₁)
    (h₂ : NameTail n₂ r₂ L₂) (hL₁ : L ≤ L₁) (hL₂ : L ≤ L₂)
    (h : r₁ % Nat.pow B L ≠ r₂ % Nat.pow B L) : n₁ ≠ n₂ := by
  rintro rfl
  obtain ⟨k₁, e₁⟩ := h₁.tail
  obtain ⟨k₂, e₂⟩ := h₂.tail
  apply h
  rw [← mod_shift r₁ L₁ k₁ L hL₁, ← mod_shift r₂ L₂ k₂ L hL₂, ← e₁, ← e₂]

/-- Two names whose known ends differ in a position both have. -/
instance nameNe_tails₁ (n₁ n₂ : String) (T₁ T₂ : Type) (i₁ : Nonempty T₁) (i₂ : Nonempty T₂)
    (k₁ k₂ : Nat) (h₁ : k₁ = VariableName.encode n₁) (h₂ : k₂ = VariableName.encode n₂)
    {r₁ r₂ L₁ L₂ : Nat} [t₁ : NameTail n₁ r₁ L₁] [t₂ : NameTail n₂ r₂ L₂] [hl : NatLe L₁ L₂]
    [h : NatNe' (r₁ % Nat.pow B L₁) (r₂ % Nat.pow B L₁)] :
    VariableName.NameNe (@VariableName.mk n₁ T₁ i₁ k₁ h₁) (@VariableName.mk n₂ T₂ i₂ k₂ h₂) :=
  ⟨ne_of_tails t₁ t₂ le_rfl hl.le h.ne⟩

instance nameNe_tails₂ (n₁ n₂ : String) (T₁ T₂ : Type) (i₁ : Nonempty T₁) (i₂ : Nonempty T₂)
    (k₁ k₂ : Nat) (h₁ : k₁ = VariableName.encode n₁) (h₂ : k₂ = VariableName.encode n₂)
    {r₁ r₂ L₁ L₂ : Nat} [t₁ : NameTail n₁ r₁ L₁] [t₂ : NameTail n₂ r₂ L₂] [hl : NatLe L₂ L₁]
    [h : NatNe' (r₁ % Nat.pow B L₂) (r₂ % Nat.pow B L₂)] :
    VariableName.NameNe (@VariableName.mk n₁ T₁ i₁ k₁ h₁) (@VariableName.mk n₂ T₂ i₂ k₂ h₂) :=
  ⟨ne_of_tails t₁ t₂ hl.le le_rfl h.ne⟩

/-- Two names with the same unknown beginning and different known ends. -/
instance (priority := high) nameNe_append_left (c s₁ s₂ : String) (T₁ T₂ : Type)
    (i₁ : Nonempty T₁) (i₂ : Nonempty T₂) (k₁ k₂ : Nat)
    (h₁ : k₁ = VariableName.encode (c ++ s₁)) (h₂ : k₂ = VariableName.encode (c ++ s₂))
    {f₁ r₁ L₁ f₂ r₂ L₂ : Nat} [e₁ : SuffixKey s₁ f₁ r₁ L₁] [e₂ : SuffixKey s₂ f₂ r₂ L₂]
    [h : NatNe f₁ f₂] :
    VariableName.NameNe (@VariableName.mk (c ++ s₁) T₁ i₁ k₁ h₁)
      (@VariableName.mk (c ++ s₂) T₂ i₂ k₂ h₂) :=
  ⟨fun e => h.ne (by
    have e' : c.toList ++ s₁.toList = c.toList ++ s₂.toList := by
      simpa only [String.toList_append] using congrArg String.toList e
    rw [e₁.fk_eq, e₂.fk_eq, VariableName.encode, VariableName.encode,
      List.append_cancel_left e'])⟩

/-- A clone's module variable, at its own name: the alias `C.M.x` is the theory's slot at the
clone's name `n` (a clone path `c ++ s` with `s` known, or a literal), here stated at `m`, the
name with its known part in one literal. -/
theorem isGlobalVar_of_name_eq {T : Type} {i : Nonempty T} {n m : String} (h : n = m) {k : Nat}
    (hk : k = VariableName.encode m) :
    Lens.IsGlobalVar (varLens (@VariableName.mk n T i (VariableName.encode n) rfl))
      (@VariableName.mk m T i k hk) := by
  subst h; subst hk; exact ⟨rfl, HEq.rfl⟩

open Lean Meta Elab Command in
/-- The instance `SuffixKey s fk rk len`, its literals computed here and checked once by the
kernel (`rfl`); named after `s`'s key, in namespace `GaudisCrypt.ClonePath.Keys`, and added only
once. -/
def addSuffixKey (s : String) : CoreM Unit := do
  let fk := VariableName.encode s
  let name := `GaudisCrypt.ClonePath.Keys ++ Name.mkSimple s!"k{fk}"
  if (← getEnv).contains name then return
  let rk := rkey s
  let len := s.toList.length
  let nat := mkConst ``Nat
  let lit (n : Nat) := mkRawNatLit n
  let ty := mkApp4 (mkConst ``SuffixKey) (mkStrLit s) (lit fk) (lit rk) (lit len)
  let refl (n : Nat) := mkApp2 (mkConst ``Eq.refl [Level.one]) nat (lit n)
  let val := mkApp7 (mkConst ``SuffixKey.mk) (mkStrLit s) (lit fk) (lit rk) (lit len)
    (refl fk) (refl rk) (refl len)
  addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })
  (addInstance name .global (eval_prio default)).run'

open Lean Elab Command in
/-- `suffix_key "s"`: the instance `SuffixKey "s" …` (`addSuffixKey`). -/
elab "suffix_key " s:str : command => liftCoreM (addSuffixKey s.getString)

end GaudisCrypt.ClonePath
