import Lean
import Lean.Elab.Term
import Mathlib.Data.Fintype.Basic
import GaudisCrypt.Language.Semantics
import GaudisCrypt.Language.Footprint
import GaudisCrypt.Language.Variables

namespace GaudisCrypt

open GaudisCrypt
open GaudisCrypt

structure ProcedureSignature where
  params : List Type
  ret : Type

def ProcedureSignature.ParamType (sig : ProcedureSignature) := typeListToTuple sig.params

/-- A sequence of procedure signatures, describing the holes of a program.

A **cons** list, head first: `.cons X (.cons Y .empty)` is the context of a body that calls `X`
and then `Y`.  Everything indexed by it agrees on that order — `HoleIndex.zero` is the head,
`HoleSigs.Instantiation` is the tuple with the head's procedure first, `toList`,
`toModuleTypeRepTuple` and `toModuleExpr` all put the head first, and the `uses (…)` display lists
it first.  So "hole 0" means one thing throughout: the first hole the body declares. -/
inductive HoleSigs where
  | empty : HoleSigs
  | cons  : ProcedureSignature → HoleSigs → HoleSigs

def HoleSigs.length : HoleSigs → Nat
  | .empty     => 0
  | .cons _ h => h.length.succ

def HoleSigs.NonEmpty : HoleSigs → Prop
| .empty => False
| _ => True

def HoleSigs.toList : HoleSigs → List ProcedureSignature
  | .empty      => []
  | .cons sig h => sig :: HoleSigs.toList h

inductive HoleIndex : HoleSigs → ProcedureSignature → Type _ where
  | zero {a} {Γ : HoleSigs} : HoleIndex (.cons a Γ) a
  | succ {a b} : HoleIndex Γ a → HoleIndex (.cons b Γ) a
  deriving DecidableEq

def HoleIndex.toFin {holes sig} : HoleIndex holes sig → Fin holes.length
  | .zero =>
      ⟨0, by simp [HoleSigs.length]⟩
  | .succ i =>
      let j : Fin _ := HoleIndex.toFin (holes := _) (sig := _) i
      ⟨j.val.succ, Nat.succ_lt_succ j.isLt⟩

theorem HoleIndex.toFin_inj {holes sig} :
    ∀ (i1 i2 : HoleIndex holes sig), i1.toFin = i2.toFin → i1 = i2
  | .zero,    .zero,    _ => rfl
  | .zero,    .succ i2, h => by
      have : (0 : Nat) = Nat.succ (i2.toFin.val) := by
        simpa [HoleIndex.toFin] using congrArg Fin.val h
      exact (Nat.succ_ne_zero _ this.symm).elim
  | .succ i1, .zero,    h => by
      have : Nat.succ (i1.toFin.val) = 0 := by
        simpa [HoleIndex.toFin] using congrArg Fin.val h
      exact (Nat.succ_ne_zero _ this).elim
  | .succ i1, .succ i2, h => by
      have hv : Nat.succ (i1.toFin.val) = Nat.succ (i2.toFin.val) := by
        simpa [HoleIndex.toFin] using congrArg Fin.val h
      have hv' : i1.toFin.val = i2.toFin.val := Nat.succ.inj hv
      have ht : i1.toFin = i2.toFin := Fin.ext hv'
      exact congrArg HoleIndex.succ (HoleIndex.toFin_inj i1 i2 ht)

noncomputable instance {holes sig} : Fintype (HoleIndex holes sig) := by
  refine Fintype.ofInjective (HoleIndex.toFin (holes := holes) (sig := sig))
    (by
      intro i1 i2 h
      exact HoleIndex.toFin_inj (holes := holes) (sig := sig) i1 i2 h)

/-- `s` and `s'` agree on the global variables in `G` and on the local variables in `L`. -/
def ProgramState.AgreeOn (G L : Set VariableName) (s s' : ProgramState) : Prop :=
  (∀ v ∈ G, s.globals v = s'.globals v) ∧ (∀ v ∈ L, s.locals v = s'.locals v)

structure RValue a where
  /-- The global variables the getter may read. -/
  globals : Finset VariableName
  /-- The local variables the getter may read. -/
  locals : Finset VariableName
  getter : Getter a ProgramState
  /-- The getter reads only `globals` and `locals`. -/
  footprint : ∀ s s', s.AgreeOn globals locals s' → getter.get s = getter.get s'

structure LValue a where
  /-- The global variables the setter may write. -/
  globals : Finset VariableName
  /-- The local variables the setter may write. -/
  locals : Finset VariableName
  setter : Setter a ProgramState
  /-- The setter writes only `globals` and `locals`: every other variable keeps its value. -/
  footprint_writes : ∀ x s, (setter.set x s).AgreeOn (↑globals)ᶜ (↑locals)ᶜ s
  /-- What the setter writes into `globals` and `locals` depends only on their old values. -/
  footprint_reads : ∀ x s s', s.AgreeOn globals locals s' →
    (setter.set x s).AgreeOn globals locals (setter.set x s')

/-- **Unsound, temporary.**  Admits the footprint of any getter, for any variable sets: false
whenever the getter reads a variable outside them.  Used (through `unsafe_rvalue%`) by the parser
until it computes real footprints. -/
axiom RValue.unsafe_footprint {a : Type _} (globals locals : Finset VariableName)
    (getter : Getter a ProgramState) :
    ∀ s s', s.AgreeOn globals locals s' → getter.get s = getter.get s'

/-- **Unsound, temporary.**  Admits the write footprint of any setter, for any variable sets. -/
axiom LValue.unsafe_footprint_writes {a : Type _} (globals locals : Finset VariableName)
    (setter : Setter a ProgramState) :
    ∀ x s, (setter.set x s).AgreeOn (↑globals)ᶜ (↑locals)ᶜ s

/-- **Unsound, temporary.**  Admits the read footprint of any setter, for any variable sets. -/
axiom LValue.unsafe_footprint_reads {a : Type _} (globals locals : Finset VariableName)
    (setter : Setter a ProgramState) :
    ∀ x s s', s.AgreeOn globals locals s' →
      (setter.set x s).AgreeOn globals locals (setter.set x s')

/-- **Unsound, temporary.**  `unsafe_rvalue% g`: the getter `g` as the r-value literal
`⟨∅, ∅, g, RValue.unsafe_footprint …⟩`, its footprint admitted. -/
macro "unsafe_rvalue% " g:term:max : term =>
  `(RValue.mk ∅ ∅ $g (RValue.unsafe_footprint _ _ _))

/-- **Unsound, temporary.**  `unsafe_lvalue% x`: the setter `x` as the l-value literal
`⟨∅, ∅, x, …⟩`, its footprint admitted. -/
macro "unsafe_lvalue% " x:term:max : term =>
  `(LValue.mk ∅ ∅ $x (LValue.unsafe_footprint_writes _ _ _) (LValue.unsafe_footprint_reads _ _ _))

/-- The value of an `RValue` in a state. -/
abbrev RValue.get {a : Type _} (e : RValue a) : ProgramState → a := e.getter.get

/-- Writing through an `LValue`. -/
abbrev LValue.set {a : Type _} (x : LValue a) : a → ProgramState → ProgramState := x.setter.set

@[simp] theorem RValue.mk_get {a : Type _} (G L : Finset VariableName) (g : Getter a ProgramState)
    (fp) : (RValue.mk G L g fp).get = g.get := rfl

@[simp] theorem LValue.mk_set {a : Type _} (G L : Finset VariableName) (x : Setter a ProgramState)
    (fw fr) : (LValue.mk G L x fw fr).set = x.set := rfl

@[simp] theorem RValue.mk_getter {a : Type _} (G L : Finset VariableName)
    (g : Getter a ProgramState) (fp) : (RValue.mk G L g fp).getter = g := rfl

@[simp] theorem LValue.mk_setter {a : Type _} (G L : Finset VariableName)
    (x : Setter a ProgramState) (fw fr) : (LValue.mk G L x fw fr).setter = x := rfl

instance {a : Type _} : AsGetter (RValue a) a ProgramState := ⟨RValue.getter⟩
instance {a : Type _} : AsSetter (LValue a) a ProgramState := ⟨LValue.setter⟩

/-- For meta code: the getter of an r-value literal `RValue.mk G L g _` or the setter of an
l-value literal `LValue.mk G L x _ _`, and any other expression unchanged. -/
def _root_.Lean.Expr.unwrapValueLiteral (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``RValue.mk 5 || e.isAppOfArity ``LValue.mk 6 then e.getArg! 3 else e

/-- For meta code: the getter of an r-value literal `RValue.mk G L g _` or the setter of an
l-value literal `LValue.mk G L x _ _`, if `e` is one.  (Whether the footprint is admitted cannot
be told: in a definition, the proof is abstracted into an auxiliary `_proof_n`.) -/
def _root_.Lean.Expr.valueLiteralInner? (e : Lean.Expr) : Option Lean.Expr :=
  if e.isAppOfArity ``RValue.mk 5 || e.isAppOfArity ``LValue.mk 6 then some (e.getArg! 3)
  else none

/-- For meta code that scans a term (for variable names, binders, …): `e` with the footprint
proofs of its r- and l-value literals replaced by `True.intro`.  The proofs are not part of what
a statement says, and `simp` does not rewrite them (it casts them), so they may still mention
names from before a renaming.  Not type correct: only for scanning. -/
partial def _root_.Lean.Expr.eraseValueProofs (e : Lean.Expr) : Lean.Expr :=
  if (e.find? fun t => t.isConstOf ``RValue.mk || t.isConstOf ``LValue.mk).isNone then e else
  -- (`Expr.replace` visits shared subterms once)
  e.replace fun t =>
    if t.isAppOfArity ``RValue.mk 5 || t.isAppOfArity ``LValue.mk 6 then
      let args := t.getAppArgs
      some (Lean.mkAppN t.getAppFn ((args.extract 0 4).map (·.eraseValueProofs) ++
        (args.extract 4 args.size).map fun _ => Lean.mkConst ``True.intro))
    else none

/-- Diagnostics (temporary): how `compactValueProofs` compacts: `off`, `per-literal` (one aux
theorem per proof), `bundled` (one aux theorem, projections), `axiom` (the proofs made anew from
the unsound footprint axioms). -/
register_option gaudi.compactValueProofs : String :=
  { defValue := "per-literal", descr := "how to compact footprint proofs of r-/l-value literals" }

/-- A footprint proof that `compactValueProofs` leaves alone: a constant applied to free
variables (an axiom, an aux theorem), or `And.left`/`And.right` projections of one. -/
private partial def isCompactValueProof (p : Lean.Expr) : Bool :=
  if p.isAppOfArity ``And.left 3 || p.isAppOfArity ``And.right 3 then isCompactValueProof p.appArg!
  else p.getAppFn.isConst && p.getAppArgs.all (·.isFVar)

private abbrev CollectM :=
  StateT (Std.HashSet Lean.Expr × Std.HashSet Lean.Expr × Array (Lean.Expr × Lean.Expr))
    Lean.Meta.MetaM

open Lean Meta in
/-- The footprint proofs of the r- and l-value literals in `e` that are not compact, with their
types, each once.  Literals under binders (with loose bound variables) are skipped. -/
private partial def collectValueProofs (e : Lean.Expr) : CollectM Unit := do
  if (← get).1.contains e then return
  modify fun (v, ps, out) => (v.insert e, ps, out)
  -- the proof `p` of the field whose type is the domain of `head`'s type
  let add (head p : Lean.Expr) : CollectM Unit := do
    if isCompactValueProof p || p.hasMVar || (← get).2.1.contains p then return
    let .forallE _ ty _ _ ← whnf (← inferType head) | return
    modify fun (v, ps, out) => (v, ps.insert p, out.push (p, ty))
  let lit := e.isAppOfArity ``RValue.mk 5 || e.isAppOfArity ``LValue.mk 6
  if lit then
    let args := e.getAppArgs
    for a in args.extract 0 4 do collectValueProofs a
    unless e.hasLooseBVars do
      let head := mkAppN e.getAppFn (args.extract 0 4)
      add head args[4]!
      if args.size == 6 then add (mkApp head args[4]!) args[5]!
    return
  match e with
  | .app f a => collectValueProofs f; collectValueProofs a
  | .lam _ t b _ | .forallE _ t b _ => collectValueProofs t; collectValueProofs b
  | .letE _ t v b _ => collectValueProofs t; collectValueProofs v; collectValueProofs b
  | .mdata _ b | .proj _ _ b => collectValueProofs b
  | _ => pure ()

open Lean in
/-- The balanced conjunction of `ps[lo:hi]` (proofs with their types): its type and proof. -/
private partial def conjOfProofs (ps : Array (Lean.Expr × Lean.Expr)) (lo hi : Nat) :
    Lean.Expr × Lean.Expr :=
  if hi - lo ≤ 1 then (ps[lo]!.2, ps[lo]!.1) else
  let mid := (lo + hi) / 2
  let (t₁, p₁) := conjOfProofs ps lo mid
  let (t₂, p₂) := conjOfProofs ps mid hi
  (mkApp2 (mkConst ``And) t₁ t₂, mkApp4 (mkConst ``And.intro) t₁ t₂ p₁ p₂)

open Lean in
/-- Each of `ps[lo:hi]`'s proofs, mapped to its projection out of `base`, a proof of their
balanced conjunction (`conjOfProofs`). -/
private partial def conjProjections (ps : Array (Lean.Expr × Lean.Expr)) (lo hi : Nat)
    (base : Lean.Expr) (acc : Std.HashMap Lean.Expr Lean.Expr) : Std.HashMap Lean.Expr Lean.Expr :=
  if hi - lo ≤ 1 then acc.insert ps[lo]!.1 base else
  let mid := (lo + hi) / 2
  let t₁ := (conjOfProofs ps lo mid).1
  let t₂ := (conjOfProofs ps mid hi).1
  let acc := conjProjections ps lo mid (mkApp3 (mkConst ``And.left) t₁ t₂ base) acc
  conjProjections ps mid hi (mkApp3 (mkConst ``And.right) t₁ t₂ base) acc

open Lean in
/-- `e` with the footprint proofs of its literals replaced as `m` says. -/
private partial def replaceValueProofs (m : Std.HashMap Lean.Expr Lean.Expr) (e : Lean.Expr) :
    Lean.Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``RValue.mk 5 || t.isAppOfArity ``LValue.mk 6 then
      let args := t.getAppArgs
      some (mkAppN t.getAppFn ((args.extract 0 4).map (replaceValueProofs m) ++
        (args.extract 4 args.size).map fun p => m.getD p p))
    else none

open Lean in
/-- (Diagnostics, mode `axiom`.)  `e` with the footprint proofs of its literals made anew from
the unsound axioms `RValue.unsafe_footprint`, `LValue.unsafe_footprint_writes`/`_reads`. -/
private partial def reaxiomValueProofs (e : Lean.Expr) : Lean.Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``RValue.mk 5 || t.isAppOfArity ``LValue.mk 6 then
      let args := t.getAppArgs
      let us := t.getAppFn.constLevels!
      let a4 := (args.extract 0 4).map reaxiomValueProofs
      if args.size == 5 then
        some (mkAppN t.getAppFn (a4.push (mkAppN (mkConst ``RValue.unsafe_footprint us) a4)))
      else
        some (mkAppN t.getAppFn (a4 ++ #[mkAppN (mkConst ``LValue.unsafe_footprint_writes us) a4,
          mkAppN (mkConst ``LValue.unsafe_footprint_reads us) a4]))
    else none

open Lean Meta in
/-- For meta code: `e` with the footprint proofs of its r- and l-value literals moved into one
auxiliary theorem (`Lean.Meta.mkAuxTheorem`) stating their conjunction, each proof replaced by
its projection; proofs already compact (`isCompactValueProof`) stay.  Rewriting the getter or
setter of a literal (`simp`) casts its proofs, and the cast holds the old and new getter and the
rewrite proof: without this, a statement grows with every rewrite.  One theorem for all of them,
so that the kernel checks what the casts share once.  Equal to `e` by proof irrelevance. -/
def compactValueProofs (e : Lean.Expr) : MetaM Lean.Expr := do
  profileitM Exception "compactValueProofs" (← getOptions) do
  let e ← instantiateMVars e
  let mode := gaudi.compactValueProofs.get (← getOptions)
  if mode == "off" then return e
  if (e.find? fun t => t.isConstOf ``RValue.mk || t.isConstOf ``LValue.mk).isNone then return e
  if mode == "axiom" then return reaxiomValueProofs e
  let ((), (_, _, ps)) ← (collectValueProofs e).run ({}, {}, #[])
  if ps.isEmpty then return e
  if mode == "per-literal" then
    let mut m : Std.HashMap Lean.Expr Lean.Expr := {}
    for (p, ty) in ps do
      m := m.insert p (← profileitM Exception "compactValueProofs.mkAuxTheorem" (← getOptions)
        (mkAuxTheorem ty p))
    return replaceValueProofs m e
  let (ty, pf) := conjOfProofs ps 0 ps.size
  let aux ← profileitM Exception "compactValueProofs.mkAuxTheorem" (← getOptions)
    (mkAuxTheorem ty pf)
  return replaceValueProofs (conjProjections ps 0 ps.size aux {}) e

open Lean Meta in
private def emptyVarSet : MetaM Lean.Expr := do
  mkAppOptM ``EmptyCollection.emptyCollection
    #[some (← mkAppM ``Finset #[mkConst ``VariableName]), none]

open Lean Meta in
/-- For meta code: `unsafe_rvalue% g` as an expression (an `RValue a`, given `a`; by default `a`
is read off the type of `g`). -/
def mkUnsafeRValue (g : Lean.Expr) (a : Option Lean.Expr := none) : MetaM Lean.Expr := do
  let empty ← emptyVarSet
  let fp ← mkAppOptM ``RValue.unsafe_footprint #[a, some empty, some empty, some g]
  mkAppOptM ``RValue.mk #[a, some empty, some empty, some g, some fp]

open Lean Meta in
/-- For meta code: `unsafe_lvalue% x` as an expression (an `LValue a`, given `a`; by default `a`
is read off the type of `x`). -/
def mkUnsafeLValue (x : Lean.Expr) (a : Option Lean.Expr := none) : MetaM Lean.Expr := do
  let empty ← emptyVarSet
  let fw ← mkAppOptM ``LValue.unsafe_footprint_writes #[a, some empty, some empty, some x]
  let fr ← mkAppOptM ``LValue.unsafe_footprint_reads #[a, some empty, some empty, some x]
  mkAppOptM ``LValue.mk #[a, some empty, some empty, some x, some fw, some fr]

open Lean Meta in
/-- For meta code: the read `e.get` of an r-value `e` (applied to `args`), as `g.get` when `e` is
a literal with getter `g`; `e.get` also for a getter `e`. -/
def mkRValueGet (e : Lean.Expr) (args : Array Lean.Expr := #[]) : MetaM Lean.Expr := do
  if e.isAppOfArity ``RValue.mk 5 then return ← mkAppM ``Getter.get (#[e.getArg! 3] ++ args)
  if (← whnfR (← inferType e)).isAppOf ``Getter then return ← mkAppM ``Getter.get (#[e] ++ args)
  mkAppM ``RValue.get (#[e] ++ args)

/-- Syntactic program (with arbitrary Lean terms as expressions).  Every statement runs on a
`ProgramState`: the globals, and the locals of the running procedure (its parameters among
them). -/
inductive StmtWithHoles : HoleSigs → Type _ where
  | skip : StmtWithHoles h
  | sample {a : Type} : LValue a → RValue (SubProbability a) → StmtWithHoles h
  | call' {sig : ProcedureSignature} :
      -- We have to spell out all parts of the procedure, unfortunately
      -- (Lean forbids the mutual induction with `Procedure`)
      LValue sig.ret
        → (parameterNames : List String) → parameterNames.length = sig.params.length
        → parameterNames.Nodup
        → StmtWithHoles .empty                    -- callee body
        → RValue sig.ret                          -- callee return value
        → RValue sig.ParamType                    -- arguments, read in the caller's state
        → StmtWithHoles h
  | hole {sig} (n : HoleIndex h sig) : LValue sig.ret → RValue sig.ParamType → StmtWithHoles h
  | seq : StmtWithHoles h → StmtWithHoles h → StmtWithHoles h                   -- c1; c2
  | ifThenElse : RValue Bool → StmtWithHoles h → StmtWithHoles h → StmtWithHoles h
  | while : RValue Bool → StmtWithHoles h → StmtWithHoles h          -- while b do c

def Stmt := StmtWithHoles .empty

/-- A procedure: its body and return value run on a `ProgramState`, and on a call the arguments
are written into the local slots named `parameterNames` (with the types `sig.params`), see
`ProcedureWithHoles.initLocals`. -/
structure ProcedureWithHoles (holeSigs : HoleSigs) (sig : ProcedureSignature) where
  parameterNames : List String
  parameterNames_length : parameterNames.length = sig.params.length := by rfl
  parameterNames_nodup : parameterNames.Nodup := by decide
  body : StmtWithHoles holeSigs
  return_val : RValue sig.ret

def Procedure sig := ProcedureWithHoles .empty sig

/-- The signature of a procedure-with-holes as a *term* — `sig` is otherwise only reachable as
an implicit argument of the type, which makes it awkward to name in generated code. -/
abbrev ProcedureWithHoles.signature {holes sig}
    (_p : ProcedureWithHoles holes sig) : ProcedureSignature := sig

/-- The locals a call of `p` with arguments `args` starts with: the arguments in the parameter
slots, everything else at `VariableAssignment.init`. -/
noncomputable def ProcedureWithHoles.initLocals {holes sig} (p : ProcedureWithHoles holes sig)
    (args : sig.ParamType) : VariableAssignment :=
  VariableAssignment.setParams p.parameterNames sig.params p.parameterNames_length args
    VariableAssignment.init

@[match_pattern]
def StmtWithHoles.call {sig} (x : LValue sig.ret) (proc : Procedure sig)
      (params : RValue sig.ParamType) : StmtWithHoles h :=
  StmtWithHoles.call' x proc.parameterNames proc.parameterNames_length proc.parameterNames_nodup
    proc.body proc.return_val params

/-- The point distribution on an `RValue`, reading what it reads. -/
noncomputable def RValue.pure {a : Type} (e : RValue a) : RValue (SubProbability a) where
  globals := e.globals
  locals := e.locals
  getter := ⟨fun st => Pure.pure (e.getter.get st)⟩
  footprint s s' h := by simp only [e.footprint s s' h]

private def chainRValueName : Lean.Name := `GaudisCrypt.Lens.chainRValue
private def chainLValueName : Lean.Name := `GaudisCrypt.Lens.chainLValue

open Lean Meta in
/-- For meta code: rewrite, by definitional unfolding, the reads and writes through r- or l-value
literals to the getter and setter inside (`(RValue.mk G L g _).get` to `g.get`,
`(LValue.mk G L x _ _).set` to `x.set`, and `.getter`/`.setter` of a literal to its field;
`RValue.pure` and `Lens.chainRValue`/`chainLValue` are unfolded to literals first). -/
def reduceValueLiterals (e : Lean.Expr) : MetaM Lean.Expr := do
  if (e.find? fun t => t.isConstOf ``RValue.mk || t.isConstOf ``LValue.mk ||
      t.isConstOf ``RValue.pure || t.isConstOf chainRValueName ||
      t.isConstOf chainLValueName).isNone
  then return e
  Meta.transform e (post := fun t => do
    let args := t.getAppArgs
    -- `Lens.chainRValue`/`chainLValue` (`Logic/StmtEquiv.lean`): unfolded to literals
    if t.isAppOfArity chainRValueName 3 || t.isAppOfArity chainLValueName 3 then
      if let some u ← unfoldDefinition? t then return .visit u
    let rebuild (head : Name) : MetaM TransformStep := do
      let inner := args[1]!.getArg! 3
      return .done (mkAppN (← mkAppM head #[inner]) (args.extract 2 args.size))
    if (t.isAppOf ``RValue.get && args.size ≥ 2 && args[1]!.isAppOfArity ``RValue.mk 5)
    then return ← rebuild ``Getter.get
    if (t.isAppOf ``LValue.set && args.size ≥ 2 && args[1]!.isAppOfArity ``LValue.mk 6)
    then return ← rebuild ``Setter.set
    -- the getter of `e.pure`: unfolded, `⟨fun st => pure (e.get st)⟩`
    if t.isAppOfArity ``RValue.getter 2 && args[1]!.isAppOfArity ``RValue.pure 2 then
      if let some u ← unfoldDefinition? args[1]! then
        return .visit (← whnfR (mkAppN t.getAppFn #[args[0]!, u]))
    if (t.isAppOfArity ``RValue.getter 2 && args[1]!.isAppOfArity ``RValue.mk 5) ||
        (t.isAppOfArity ``LValue.setter 2 && args[1]!.isAppOfArity ``LValue.mk 6) then
      return .done (args[1]!.getArg! 3)
    return .continue)


noncomputable
def StmtWithHoles.assign (x : LValue a) (e : RValue a) : StmtWithHoles h :=
  StmtWithHoles.sample x e.pure

open Classical in
/-- The setter that puts the local variables with a name in `S` (of every type) back to
`VariableAssignment.init`, the value every local has when a procedure starts, and leaves every
other one alone; the value written, `()`, is ignored.  The values put back form a
`VariableAssignment`, which lives in `Type 1`, so they cannot themselves be the value of an
`assign`; `assign (resetSetter S) ⟨fun _ => ()⟩` is the reset, `reset_vars S;` in the surface
syntax.  Flattening (`Logic/Inline.lean`)
emits it for the frame of the callee it inlines. -/
noncomputable
def resetSetter (S : Set String) : Setter Unit ProgramState where
  set _ σ := ⟨σ.globals, fun v => if v.name ∈ S then VariableAssignment.init v else σ.locals v⟩
  set_set σ _ _ := by
    congr 1
    funext v
    by_cases h : v.name ∈ S <;> simp [h]

def Stmt.call {sig} (x : LValue sig.ret) (proc : Procedure sig)
      (params : RValue sig.ParamType) : Stmt
     := StmtWithHoles.call x proc params

/-- The procedures filling the holes `holes`, as a **tuple**: right-nested, with `HoleIndex.zero`
— the *last*-appended hole — as the first component, the same order as
`HoleSigs.Instantiation.toList` and `HoleSigs.Instantiation.toModuleExpr`.  No holes at all is
`PUnit`, so what one writes is

```
p.instantiate (c₁, c₂, c₃)   -- three holes, in the order the body declares them
p.instantiate c              -- one hole: the tuple is its element
```

and nothing else is needed to build one: `Prod.mk` is the only constructor involved.  Reading a
hole out is `HoleSigs.Instantiation.lookup`.

A one-hole instantiation is the procedure itself rather than a pair with `PUnit`, which is what
keeps the written form free of a trailing `⟨⟩`.  The cost is that knowing `Instantiation (cons sig
holes)` is a pair takes *two* constructors, not one — so every function that recurses on `holes`
and takes an instantiation apart splits on both levels, `cons _ .empty` beside `cons _ (.cons ..)`.
Do that split in the function itself; routing it through `head`/`tail` helpers instead makes them
stuck at a variable `holes`, and then nothing about them is `rfl` any more.

It is a tuple rather than the function `∀ {sig}, HoleIndex holes sig → Procedure sig` it used to
be so that instantiations can be *written* and *read* as ordinary Lean tuples — the function form
made every instantiation an implicit-lambda chain, in the source and in every goal that mentioned
one.  The price is that `holes` has to be concrete for the type to reduce: an instantiation at a
symbolic `holes` can still be taken as a hypothesis and looked up (`lookup` recurses on the index,
which refines `holes`), but not built or taken apart without recursing on `holes` in step.

The universe is written out only because `PUnit` would otherwise take one of its own: nothing in the
`.empty` branch constrains its level, so `Type _` gives the definition a universe parameter that no
argument determines, and a use site inside an inductive (`ModuleExpression.ReductionStep`) then has
nothing to infer it from. -/
def HoleSigs.Instantiation : HoleSigs → Type 1
  | .empty           => PUnit
  | .cons sig .empty => Procedure sig
  | .cons sig holes  => Procedure sig × HoleSigs.Instantiation holes

/-- The procedure filling hole `idx`.  Recursion is on the index, which refines `holes` as it goes
— which is what lets this work at a `holes` that is still a variable. -/
def HoleSigs.Instantiation.lookup : {holes : HoleSigs} → {sig : ProcedureSignature} →
    holes.Instantiation → HoleIndex holes sig → Procedure sig
  | .cons _ .empty,     _, inst, .zero   => inst
  | .cons _ .empty,     _, _,    .succ j => nomatch j
  | .cons _ (.cons ..), _, inst, .zero   => inst.1
  | .cons _ (.cons ..), _, inst, .succ j => HoleSigs.Instantiation.lookup inst.2 j

/-- The only hole of a one-hole instantiation is the instantiation itself. -/
@[simp] theorem HoleSigs.Instantiation.lookup_zero_single {sig : ProcedureSignature}
    (inst : (HoleSigs.cons sig .empty).Instantiation) :
    inst.lookup HoleIndex.zero = inst := rfl

/-- The first hole of a tuple of two or more: its first component. -/
@[simp] theorem HoleSigs.Instantiation.lookup_zero_cons {holes : HoleSigs}
    {sig sig' : ProcedureSignature}
    (inst : (HoleSigs.cons sig (.cons sig' holes)).Instantiation) :
    inst.lookup HoleIndex.zero = inst.1 := rfl

/-- Any later hole: the rest of the tuple. -/
@[simp] theorem HoleSigs.Instantiation.lookup_succ {holes : HoleSigs}
    {sig sig' sig'' : ProcedureSignature}
    (inst : (HoleSigs.cons sig (.cons sig' holes)).Instantiation)
    (i : HoleIndex (HoleSigs.cons sig' holes) sig'') :
    inst.lookup (HoleIndex.succ i) = inst.2.lookup i := rfl

/-- Convert an instantiation into a plain list of procedures (tagged by their signature),
in the same right-nested order as the tuple itself and as `HoleSigs.Instantiation.toModuleExpr`.

The head of the list corresponds to the most-recently appended hole signature. -/
def HoleSigs.Instantiation.toList :
    {holes : HoleSigs} → holes.Instantiation → List (Σ sig, Procedure sig)
  | .empty,               _    => []
  | .cons sig .empty,     inst => [⟨sig, inst⟩]
  | .cons sig (.cons ..), inst => ⟨sig, inst.1⟩ :: HoleSigs.Instantiation.toList inst.2

/-- Instantiate all holes in a statement using `resolve`, turning each `.hole` into a
    `.call'` of the resolved procedure.  Hole-free constructors are simply re-typed. -/
def StmtWithHoles.instantiate {holes : HoleSigs}
    (stmt : StmtWithHoles holes)
    (instantiation : holes.Instantiation) :
    Stmt := match stmt with
  | .skip            => .skip
  | .sample x e      => .sample x e
  | .call' x ns hl hn b r p => .call' x ns hl hn b r p
  | .hole n x p      => StmtWithHoles.call x (instantiation.lookup n) p
  | .seq s1 s2       =>
      .seq (s1.instantiate instantiation) (s2.instantiate instantiation)
  | .ifThenElse c t e =>
      .ifThenElse c (StmtWithHoles.instantiate t instantiation)
                    (StmtWithHoles.instantiate e instantiation)
  | .while c t       => .while c (StmtWithHoles.instantiate t instantiation)

def ProcedureWithHoles.instantiate {holes : HoleSigs} {sig}
    (proc : ProcedureWithHoles holes sig)
    (instantiation : holes.Instantiation)
     : Procedure sig :=
  ⟨proc.parameterNames, proc.parameterNames_length, proc.parameterNames_nodup,
    StmtWithHoles.instantiate proc.body instantiation, proc.return_val⟩


/-- A structural size measure used to justify termination of `programDenotation`.
    The auto-generated `sizeOf` for `StmtWithHoles` is trivially `0` (the inductive
    lives in a higher universe because its constructors quantify over `a : Type`), so
    we define our own. -/
def StmtWithHoles.depth {h} : StmtWithHoles h → Nat
  | .skip           => 0
  | .sample _ _     => 0
  | .hole _ _ _     => 0
  | .call' _ _ _ _ body _ _ => body.depth + 1
  | .seq p q        => max p.depth q.depth + 1
  | .ifThenElse _ p q => max p.depth q.depth + 1
  | .while _ p      => p.depth + 1

/-- A hole-free statement has nothing to instantiate: every constructor is re-typed as itself, and
the `.hole` case cannot occur (`HoleIndex .empty _` is empty).  Recursion is on `depth` — the
statement's own index `HoleSigs.empty` is not a variable, so the equation compiler cannot recurse
on it structurally. -/
theorem StmtWithHoles.instantiate_empty (inst : HoleSigs.empty.Instantiation) :
    ∀ s : Stmt, s.instantiate inst = s
  | .skip => rfl
  | .sample _ _ => rfl
  | .call' _ _ _ _ _ _ _ => rfl
  | .seq s1 s2 => by
      simp only [StmtWithHoles.instantiate, instantiate_empty inst s1, instantiate_empty inst s2]
  | .ifThenElse _ s1 s2 => by
      simp only [StmtWithHoles.instantiate, instantiate_empty inst s1, instantiate_empty inst s2]
  | .while _ s => by simp only [StmtWithHoles.instantiate, instantiate_empty inst s]
termination_by s => s.depth
decreasing_by all_goals simp only [StmtWithHoles.depth]; omega

/-- Instantiating a procedure that has no holes leaves it alone. -/
@[simp] theorem ProcedureWithHoles.instantiate_empty {sig} (p : ProcedureWithHoles .empty sig)
    (inst : HoleSigs.empty.Instantiation) : p.instantiate inst = p := by
  obtain ⟨names, hlen, hnodup, body, ret⟩ := p
  simp only [ProcedureWithHoles.instantiate, StmtWithHoles.instantiate_empty]

noncomputable
def programDenotation : Stmt → ProgramDenotation ProgramState Unit
| .skip => ProgramDenotation.skip
| .sample x e => do let μ : SubProbability _ <- ProgramDenotation.get e; let v <-
    μ.toProgramDenotation; ProgramDenotation.set x v
| .seq p q => do let _ <- programDenotation p; programDenotation q
| .ifThenElse c p q => do if ← ProgramDenotation.get c then programDenotation p else
    programDenotation q
| .while c p => while_loop (ProgramDenotation.get c) (programDenotation p)
| .call' (sig:=sig) (x : LValue sig.ret) names hlen hnodup body ret args => do
    let proc : Procedure sig := ⟨names, hlen, hnodup, body, ret⟩
    let argValues <- ProgramDenotation.get args
    -- `procedureDenotation proc argValues`, spelled out (see there)
    let retVal <- ProgramDenotation.zoom ProgramState.globalL fun st =>
      (programDenotation body ⟨st, proc.initLocals argValues⟩).hbind fun p =>
        pure (ret.get p.2, p.2.globals)
    ProgramDenotation.set x retVal
termination_by stmt => stmt.depth
decreasing_by all_goals simp [StmtWithHoles.depth]; try omega

/-- Run `proc` on fresh locals (`ProcedureWithHoles.initLocals`); the callee's locals are
discarded at the end, only the globals are kept.  The state and the result live in different
universes, hence `hbind` in place of `do`.

Not mutual with `programDenotation`, whose `call'` case repeats this body. -/
noncomputable
def procedureDenotation {sig} (proc : Procedure sig) (args : sig.ParamType) :
   ProgramDenotation VariableAssignment sig.ret := fun st =>
    (programDenotation proc.body ⟨st, proc.initLocals args⟩).hbind fun p =>
      pure (proc.return_val.get p.2, p.2.globals)

/-- The `call'` case of `programDenotation`, with the callee run folded into
`procedureDenotation`. -/
-- TODO-CLAUDE Analogue theorem programDenotation_call for call instead of call'
theorem programDenotation_call' {sig : ProcedureSignature} (x : LValue sig.ret)
    (names hlen hnodup) (body : Stmt) (ret : RValue sig.ret)
    (args : RValue sig.ParamType) :
    programDenotation (.call' x names hlen hnodup body ret args) = (do
      let argValues <- ProgramDenotation.get args
      let retVal <- ProgramDenotation.zoom ProgramState.globalL
        (procedureDenotation ⟨names, hlen, hnodup, body, ret⟩ argValues)
      ProgramDenotation.set x retVal) := by
  rw [programDenotation]; rfl
/-- The procedure denotation as an explicit wrapper: initialise locals, run the
    body, extract `(return_val, globals)`. -/
noncomputable def procWrap {sig : ProcedureSignature}
    (rv : RValue sig.ret) (initL : VariableAssignment)
    (B : ProgramDenotation ProgramState Unit) : ProgramDenotation VariableAssignment sig.ret :=
  fun st => (B ⟨st, initL⟩).hbind fun p => pure (rv.get p.2, p.2.globals)

/-- `procedureDenotation` of an instantiated procedure is `procWrap` of its body
    (generic over the holes and their instantiation). -/
theorem procedureDenotation_eq_procWrap_gen {holes : HoleSigs} {sig : ProcedureSignature}
    (A : ProcedureWithHoles holes sig) (args : sig.ParamType) (inst : holes.Instantiation) :
    procedureDenotation (A.instantiate inst) args
      = procWrap A.return_val (A.initLocals args)
          (programDenotation (A.body.instantiate inst)) := by
  rfl


end GaudisCrypt
