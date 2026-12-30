import GaudisCrypt.Lib.Jasmin.JMemory

/-!
# Jasmin's leakages (EasyCrypt `eclib/JLeakage.ec`)

What an execution reveals to an observer of its timing: `jasmin2ec -m CT` extracts a program
whose procedures also return their leakage — the conditions of `if` and `while`, the addresses
of memory accesses, the indices of array accesses, the bounds of `for` loops — as a tree
`leakage`.  A program is constant time when two runs on the same public inputs have the same
leakage. See the [Keccak proof](https://github.com/dfirsov/fm-sha3/blob/main/SHA3/Impl/Jasmin/Keccak_1600_ref_CT_proof.lean).

As in EasyCrypt, the constructors the extracted code uses (`Leak_int`, `Leak_bool`, `LeakList`,
…) are opaque: a proof of constant time compares leakages, it does not look into them.
-/

namespace GaudisCrypt.Jasmin

namespace JLeakage

/-- `type leakage_glob_t` (the deprecated model with a global variable of leakages). -/
inductive leakage_glob_t where
  | LeakAddr (l : List address)
  | LeakCond (b : Bool)

/-- `type leakages_glob_t`. -/
abbrev leakages_glob_t := List leakage_glob_t

/-- `type base_leakage`: a leaked value. -/
inductive base_leakage where
  | Leak_int_ (i : ℤ)
  | Leak_bool_ (b : Bool)
  | LeakW8_ (w : W8.t)
  | LeakW16_ (w : W16.t)
  | LeakW32_ (w : W32.t)
  | LeakW64_ (w : W64.t)
  | LeakW128_ (w : W128.t)
  | LeakW256_ (w : W256.t)
  | LeakArrW8_ (l : List W8.t)
  | LeakArrW16_ (l : List W16.t)
  | LeakArrW32_ (l : List W32.t)
  | LeakArrW64_ (l : List W64.t)
  | LeakArrW128_ (l : List W128.t)
  | LeakArrW256_ (l : List W256.t)

/-- `type leakage`: a tree of leaked values. -/
inductive leakage where
  | LeakBase (b : base_leakage)
  | LeakNode (l r : leakage)
  | LeakEmpty

instance : Inhabited leakage := ⟨.LeakEmpty⟩

/-- `type leakages = leakage list`. -/
abbrev leakages := List leakage

@[irreducible] def Leak_int (x : ℤ) : leakage := .LeakBase (.Leak_int_ x)
@[irreducible] def Leak_bool (x : Bool) : leakage := .LeakBase (.Leak_bool_ x)
@[irreducible] def Leak_W8 (x : W8.t) : leakage := .LeakBase (.LeakW8_ x)
@[irreducible] def Leak_W16 (x : W16.t) : leakage := .LeakBase (.LeakW16_ x)
@[irreducible] def Leak_W32 (x : W32.t) : leakage := .LeakBase (.LeakW32_ x)
@[irreducible] def Leak_W64 (x : W64.t) : leakage := .LeakBase (.LeakW64_ x)
@[irreducible] def Leak_W128 (x : W128.t) : leakage := .LeakBase (.LeakW128_ x)
@[irreducible] def Leak_W256 (x : W256.t) : leakage := .LeakBase (.LeakW256_ x)
@[irreducible] def Leak_arrW8 (x : List W8.t) : leakage := .LeakBase (.LeakArrW8_ x)
@[irreducible] def Leak_arrW16 (x : List W16.t) : leakage := .LeakBase (.LeakArrW16_ x)
@[irreducible] def Leak_arrW32 (x : List W32.t) : leakage := .LeakBase (.LeakArrW32_ x)
@[irreducible] def Leak_arrW64 (x : List W64.t) : leakage := .LeakBase (.LeakArrW64_ x)
@[irreducible] def Leak_arrW128 (x : List W128.t) : leakage := .LeakBase (.LeakArrW128_ x)
@[irreducible] def Leak_arrW256 (x : List W256.t) : leakage := .LeakBase (.LeakArrW256_ x)

/-- `op LeakList_`: the tree of a list of leakages. -/
def LeakList_ : leakages → leakage
  | [] => .LeakEmpty
  | x :: xs => .LeakNode x (LeakList_ xs)

/-- `op [opaque] LeakList`. -/
@[irreducible] def LeakList (l : leakages) : leakage := LeakList_ l

end JLeakage

export JLeakage (Leak_int Leak_bool Leak_W8 Leak_W16 Leak_W32 Leak_W64 Leak_W128 Leak_W256
  Leak_arrW8 Leak_arrW16 Leak_arrW32 Leak_arrW64 Leak_arrW128 Leak_arrW256 LeakList)

end GaudisCrypt.Jasmin
