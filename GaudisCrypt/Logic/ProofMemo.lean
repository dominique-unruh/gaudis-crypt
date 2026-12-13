import Lean
import GaudisCrypt.Logic.StepProfile

/-!
# Answers found before

Some of our solvers are asked the same question again and again: the side conditions of a frame
(`StmtSwap.discharge`: does a write keep a variable?) for every variable a condition reads against
every write of the code, at every `conseq`, `while` and `call`; the footprint solver
(`fp_disjoint`) as the discharger of a rewrite, once for every place the rewrite applies; and
all of them again in the next proof of the file about the same code.  EasyCrypt answers such a
question by looking at the syntax; here an answer is a proof, found by search.  `ProofMemo.memo`
keeps the answers found in a file:

* **a proof** is kept closed over the free variables of the question and over the hypotheses the
  proof uses.  It answers the same question in any later proof where hypotheses of the same types
  are in the context (found by their types), and where the constants of this file it names are
  there, with the types they had (a proof found in a later declaration may use a lemma an earlier
  one, checked at the same time, does not have).  The auxiliary lemmas the solver made on the way
  are replaced by their proofs (`inlineNewTheorems`): they exist in the declaration they were
  made in;
* **a failure** is kept for the declaration it was found in, the options, and the hypotheses it
  can depend on (`relevant`, and the local instances): the same question with the same
  hypotheses fails again.  A solver that ran out of heartbeats or recursion depth has not
  answered, and nothing is kept.

**What is assumed.**  The answer of a solver to a question depends on the question, on the
hypotheses and on the constants it names.  A proof found under an attribute, an instance or an
option that is local to a part of the file is used in the rest of the file too
(`set_option ec.memo false` switches the tables off for a part of a file where that matters).

The tables live in `IO.Ref`s, so they are per file (per `lean` process), shared by its proofs.
In the editor, where one process checks a file again after every edit, an answer is used only in
the run of the declaration it was found in (`runTag`).
What a solver does is unchanged: with or without the table it gives a proof of the question or
fails.
-/

namespace GaudisCrypt.ProofMemo

open Lean Meta

/-- `set_option ec.memo false`: every question is answered anew (no answer of `ProofMemo.memo`'s
tables is used, none is kept). -/
register_option ec.memo : Bool := {
  defValue := true
  descr := "solvers: use the answers found before in this file (Logic/ProofMemo.lean)"
}

/-- `set_option ec.setCache false`: the theorem sets built from lists of names are built at
every call. -/
register_option ec.setCache : Bool := {
  defValue := true
  descr := "tactics: build each `simp only` set of a list of names once for a file"
}

/-- `set_option ec.direct false`: `fp_disjoint` and `fp_finite` are run as tactic blocks where
they stand as one (`simp (disch := fp_disjoint)`, a `by fp_disjoint` inside a term a tactic
builds), not asked directly (`Logic/ModuleFootprint.lean`, "Without a tactic block"). -/
register_option ec.direct : Bool := {
  defValue := true
  descr := "solvers: `fp_disjoint`/`fp_finite` as a `simp` discharger or a nested `by` are asked \
    directly, not run as a tactic block"
}

/-- **The run an answer belongs to.**  `lake build` checks a file once: an answer serves the
whole file, and the tag is `0`.  The editor checks a file again and again in one process, and
what an answer rests on can have changed in between (the code of a module edited, the proofs
below it checked again, the old footprint still in the table): there an answer is used only in
the run of the declaration it was found in, which the tag names (the name generator's prefix and
the heartbeat count the run started at).

`perDecl`: the same in every case.  For the answers that are found by search over the context
(the side conditions of frames, by `simp`): such a search can succeed in one context and fail in
another with the same hypotheses about the question, and the proofs of a file are checked at
the same time, so an answer of one proof used in another would make what a tactic leaves depend
on which proof came first.  The footprint solver's answers do not depend on the context beyond
the restrictions the proof names, and serve the whole file. -/
def runTag (perDecl : Bool := false) : MetaM UInt64 := do
  unless perDecl || Elab.inServer.get (← getOptions) do return 0
  return mixHash (hash (← getThe Core.State).ngen.namePrefix)
    (mixHash 1 (hash (← readThe Core.Context).initHeartbeats))

/-- A proof found for a question: closed over the free variables of the question (first) and
then over the further hypotheses it uses; the types of these hypotheses, each under the
variables before it; and the constants of the proof that this file declares, each with its
type. -/
structure Found where
  proof : Expr
  extraTypes : Array Expr
  consts : Array (Name × Expr)
  /-- the run it was found in (`runTag`) -/
  run : UInt64

/-- A proof as it was given for a question, with its free variables and the constants of this
file it names (each with its type). -/
structure Direct where
  proof : Expr
  fvars : Array FVarId
  consts : Array (Name × Expr)
  /-- the run it was given in (`runTag`) -/
  run : UInt64

/-- The answers found so far: proofs by question (the question closed over its free variables),
and the questions that failed, each with the place it failed in (`failureScope`). -/
structure Table where
  found : Std.HashMap Expr (Array Found) := {}
  failed : Std.HashMap (Expr × UInt64) MessageData := {}
  /-- The questions as they were asked (their free variables in them), with the proof given:
  the same question in a context that has the proof's free variables has the same proof.  Looked
  up first: the solvers ask the same question in the same proof hundreds of times, and finding
  the hypotheses of a closed proof again by their types costs two milliseconds each time. -/
  direct : Std.HashMap Expr Direct := {}

instance : Inhabited Table := ⟨{}⟩

/-- The free variables of `e` and, transitively, of their types, in the order of the local
context.  `none` if a metavariable or a `let` variable is involved. -/
def closure (e : Expr) : MetaM (Option (Array Expr)) := do
  if e.hasMVar then return none
  unless e.hasFVar do return some #[]
  let lctx ← getLCtx
  let mut s : CollectFVars.State := collectFVars {} e
  let mut i := 0
  while i < s.fvarIds.size do
    let some d := lctx.find? s.fvarIds[i]! | return none
    if d.isLet then return none
    let t ← instantiateMVars d.type
    if t.hasMVar then return none
    s := collectFVars s t
    i := i + 1
  return some ((lctx.sortFVarsByContextOrder s.fvarIds).map mkFVar)

/-- A hash of the options: whether a solver fails can depend on them. -/
def optionsHash (o : Options) : UInt64 := Id.run do
  let mut h : UInt64 := 7
  for (k, v) in o do
    let hv : UInt64 := match v with
      | .ofString s => hash s
      | .ofBool b => hash b
      | .ofName n => hash n
      | .ofNat n => hash n
      | .ofInt i => hash i
      | .ofSyntax _ => 13
    h := mixHash h (mixHash (hash k) hv)
  return h

/-- Where a failure was found: the declaration being checked (the name generator's prefix, which
a proof checked on its own has its own, and the heartbeat count the check of the command started
at), the options, the variables of the question, the local instances and the hypotheses
`relevant` selects, each with its type. -/
def failureScope (relevant : LocalDecl → Bool) (xs : Array Expr) : MetaM UInt64 := do
  let mut h : UInt64 := hash (← getThe Core.State).ngen.namePrefix
  h := mixHash h (hash (← readThe Core.Context).initHeartbeats)
  h := mixHash h (optionsHash (← getOptions))
  for x in xs do h := mixHash h (hash x.fvarId!.name)
  let insts ← getLocalInstances
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if relevant d || insts.any (·.fvar.fvarId! == d.fvarId) then
      h := mixHash (mixHash h (hash d.fvarId.name)) d.type.hash
  return h

/-- Is the constant `c` in the environment branch being checked, with the type `type`?  Answered
without waiting for another proof of the file (as `Environment.find?` would, for a constant
another proof makes): a constant of another branch is not there. -/
def onBranch (env : Environment) (c : Name) (type : Expr) : Bool :=
  env.containsOnBranch c && (env.findConstVal? c).any (·.type == type)

/-- Is `c` named as an auxiliary declaration (`Decl._simp_1_2`: the last part of its name
starts with `_`)? -/
def isAuxName : Name → Bool
  | .str _ s => s.startsWith "_"
  | _ => false

/-- `e`, with the theorems made on the way replaced by their proofs: those made since the
environment `before` (not in it, on the branch being checked), and those Lean makes on demand
(the equation lemmas of a definition of this file, `f.eq_1`).  A solver makes auxiliary lemmas
(`simp` states a lemma that is not an equation as one, `Decl._simp_k`) and asks for equation
lemmas: they are in the environment from then on, and no longer once the step is undone (a failed
alternative of a `first`; every call of a tactic as `simp`'s discharger); their proofs can be
used anywhere.

`aux`: also the auxiliary lemmas made before (`isAuxName`: the theorem sets the tactics keep
name such lemmas, made by an earlier step of the proof, which may be undone later). -/
partial def inlineNewTheorems (before : Environment) (e : Expr) (aux : Bool := false) :
    MetaM Expr := do
  let env ← getEnv
  let isNew (c : Name) : Bool :=
    (before.getModuleIdxFor? c).isNone && env.containsOnBranch c &&
      (!before.containsOnBranch c || isReservedName env c || (aux && isAuxName c))
  if (e.find? fun t => t.isConst && isNew t.constName!).isNone then return e
  let e' := e.replace fun t =>
    match t with
    | .const c us =>
      if isNew c then
        match env.find? c with
        | some (.thmInfo v) => some (v.value.instantiateLevelParams v.levelParams us)
        | _ => none
      else none
    | _ => none
  if e' == e then return e else inlineNewTheorems before e' aux

/-- Keep the proof `pf` of the question `key` (closed over `xs`): closed over `xs` and the
hypotheses it uses, the lemmas made since `before` replaced by their proofs
(`inlineNewTheorems`).  Not kept if a metavariable or a `let` variable is involved, or a universe
parameter the question does not have. -/
def keep (table : IO.Ref Table) (key : Expr) (xs : Array Expr) (pf : Expr)
    (before : Environment) (run : UInt64) (aux : Bool := false) : MetaM Unit := do
  if pf.hasMVar then
    StepProfile.count "memo: not kept (a metavariable in the proof)"
    return
  let pf ← inlineNewTheorems before pf aux
  let some all ← closure pf
    | StepProfile.count "memo: not kept (a `let` variable in the proof)"
  let extras := all.filter fun x => !xs.contains x
  let args := xs ++ extras
  let cl ← mkLambdaFVars args pf
  if cl.hasFVar || cl.hasMVar then
    StepProfile.count "memo: not kept (the proof does not close)"
    return
  let keyParams := (collectLevelParams {} key).params
  unless (collectLevelParams {} cl).params.all keyParams.contains do
    StepProfile.count "memo: not kept (a universe parameter)"
    return
  let mut extraTypes : Array Expr := #[]
  for x in extras do
    let T ← instantiateMVars (← inferType x)
    extraTypes := extraTypes.push (T.abstract (args.extract 0 (xs.size + extraTypes.size)))
  -- the constants this file declares (the imported ones are everywhere in the file)
  let env ← getEnv
  let mut consts : Array (Name × Expr) := #[]
  for c in cl.getUsedConstants do
    if (env.getModuleIdxFor? c).isSome then continue
    unless env.containsOnBranch c do
      StepProfile.count s!"memo: not kept (a constant of another branch: …{c.components.getLast!})"
      return
    let some v := env.findConstVal? c | return
    consts := consts.push (c, v.type)
  let f : Found := { proof := cl, extraTypes, consts, run }
  -- (the answers of an earlier run are dropped: they are not used again)
  table.modify fun t => { t with
    found := t.found.insert key (((t.found.getD key #[]).filter (·.run == f.run)).push f) }

/-- Remember `pf` as the proof of the question `ty` as it was asked (`Table.direct`). -/
def keepDirect (table : IO.Ref Table) (ty pf : Expr) (run : UInt64) : MetaM Unit := do
  if pf.hasMVar || ty.hasMVar then return
  let env ← getEnv
  let mut consts : Array (Name × Expr) := #[]
  for c in pf.getUsedConstants do
    if (env.getModuleIdxFor? c).isSome then continue
    unless env.containsOnBranch c do return
    let some v := env.findConstVal? c | return
    consts := consts.push (c, v.type)
  let d : Direct := { proof := pf, fvars := (collectFVars {} pf).fvarIds, consts, run }
  table.modify fun t => { t with direct := t.direct.insert ty d }

/-- **An answer found before, or `prove`'s** (see the module docstring): a proof of `ty`.
`relevant` selects the hypotheses, besides the local instances, that `prove`'s failure can
depend on.  `perDecl`: the answer is kept for the declaration being checked only (`runTag`).
`inlineAux`: the proof is kept, and given back, without any auxiliary lemma of the declaration
(`inlineNewTheorems (aux := true)`), so that it stays good when the steps before it are undone:
for the footprint solver, whose answers `simp` asks for as side conditions, each call undone. -/
def memo {m : Type → Type} [Monad m] [MonadLiftT MetaM m] [MonadExceptOf Exception m]
    (table : IO.Ref Table) (ty : Expr) (relevant : LocalDecl → Bool) (prove : m Expr)
    (perDecl : Bool := false) (inlineAux : Bool := false) : m Expr := do
  unless ec.memo.get (← (getOptions : MetaM _)) do return ← prove
  let ty ← (instantiateMVars ty : MetaM Expr)
  let run ← (runTag perDecl : MetaM _)
  -- the same question, asked before in a context this one extends
  unless ty.hasMVar do
    if let some d := (← (table.get : MetaM _)).direct[ty]? then
      let lctx ← (getLCtx : MetaM _)
      let env ← (getEnv : MetaM _)
      if d.run == run && d.fvars.all lctx.contains &&
          d.consts.all (fun (c, type) => onBranch env c type) then
        (StepProfile.count "memo: the same question, the same context" : MetaM Unit)
        return d.proof
  let some xs ← (closure ty : MetaM _)
    | do (StepProfile.count "memo: not asked (a metavariable or a `let` variable)" : MetaM Unit)
         prove
  let key ← (mkForallFVars xs ty : MetaM Expr)
  if key.hasFVar || key.hasMVar then return ← prove
  let lctx ← (getLCtx : MetaM _)
  let env ← (getEnv : MetaM _)
  let t ← (table.get : MetaM _)
  -- a proof found before: its further hypotheses, by their types, in this context
  for f in t.found.getD key #[] do
    unless f.run == run do continue
    unless f.consts.all (fun (c, type) => onBranch env c type) do
      (StepProfile.count "memo: a proof found before, its constants not here" : MetaM Unit)
      continue
    let mut args := xs
    let mut ok := true
    for T in f.extraTypes do
      let T := T.instantiateRev args
      let h? ← (lctx.findDeclRevM? fun d => do
        if d.isImplementationDetail then return none
        if (← instantiateMVars d.type) == T then return some d.toExpr else return none : MetaM _)
      match h? with
      | some h => args := args.push h
      | none =>
          (StepProfile.count "memo: a proof found before, a hypothesis not here" : MetaM Unit)
          ok := false; break
    if ok then
      (StepProfile.count "memo: a proof found before" : MetaM Unit)
      let pf := f.proof.beta args
      (keepDirect table ty pf run : MetaM Unit)
      return pf
  -- a failure found before, in this proof, with these hypotheses
  let scope ← (failureScope relevant xs : MetaM _)
  let before := env
  if let some msg := t.failed[(key, scope)]? then
    (StepProfile.count "memo: a failure found before" : MetaM Unit)
    -- the solver's own message, as when it failed
    return ← (throwError msg : MetaM Expr)
  let pf ← tryCatch (do let pf ← prove; (instantiateMVars pf : MetaM Expr)) fun e => do
    if (e matches .error ..) && !e.isRuntime then
      (StepProfile.count "memo: failed" : MetaM Unit)
      (table.modify fun t =>
        { t with failed := t.failed.insert (key, scope) e.toMessageData } : MetaM Unit)
    throw e
  -- kept, closed over the question's variables and the hypotheses it uses
  (StepProfile.count "memo: proved" : MetaM Unit)
  let pf ← (if inlineAux && !pf.hasMVar then inlineNewTheorems before pf (aux := true)
    else pure pf : MetaM Expr)
  (keep table key xs pf before run inlineAux : MetaM Unit)
  (keepDirect table ty pf run : MetaM Unit)
  return pf

/-- The questions being answered at this moment (`memoOnce`), each with the thread that is
answering it. -/
abbrev InFlight := Std.HashMap Expr UInt64

/-- **`memo`, one proof answering at a time**: a proof that asks while another one is answering
the same question waits for that answer.  For the expensive answers the proofs of a file ask for
at the same time: two long proofs both start by asking for the footprint of the same module
(nine seconds of work for `Handle`'s `G1.S`), and each would find it for itself.

The wait is bounded (two minutes; then the proof finds the answer itself), and a thread does
not wait for itself, so that no proof can wait forever, whatever the questions asked while
answering a question are. -/
def memoOnce (inFlight : IO.Ref InFlight) (table : IO.Ref Table) (ty : Expr)
    (relevant : LocalDecl → Bool) (prove : MetaM Expr) (inlineAux : Bool := false) :
    MetaM Expr := do
  unless ec.memo.get (← getOptions) do return ← prove
  let ty ← instantiateMVars ty
  let some xs ← closure ty | memo table ty relevant prove (inlineAux := inlineAux)
  let key ← mkForallFVars xs ty
  if key.hasFVar || key.hasMVar then
    return ← memo table ty relevant prove (inlineAux := inlineAux)
  let me ← IO.getTID
  -- while another thread is answering: wait (the answer then is in the table, or it failed)
  let mut waited := 0
  repeat
    let some owner := (← inFlight.get)[key]? | break
    if owner == me || waited ≥ 6000 then break
    if waited == 0 then StepProfile.count "memo: waited for another proof's answer"
    IO.sleep 20
    Core.checkInterrupted
    waited := waited + 1
  let mine ← inFlight.modifyGet fun m =>
    if m.contains key then (false, m) else (true, m.insert key me)
  try
    memo table ty relevant prove (inlineAux := inlineAux)
  finally
    if mine then inFlight.modify (·.erase key)

/-! ### The tables

Declared here, in a file of their own: a reference made by `initialize` cannot be read while
its own file is being checked, and the files of the tactics also run them. -/

/-- The side conditions `StmtSwap.discharge` has settled. -/
initialize dischargeTable : IO.Ref Table ← IO.mkRef {}

/-- The goals `fp_disjoint` (with the footprints read off the code) has settled. -/
initialize disjointTable : IO.Ref Table ← IO.mkRef {}

/-- The goals the footprint solver has settled without the footprints read off the code (its
callers that do not ask for them). -/
initialize disjointBasicTable : IO.Ref Table ← IO.mkRef {}

/-- The bounds of concrete modules read off their code (`ModuleFootprint.cachedBound`). -/
initialize boundTable : IO.Ref Table ← IO.mkRef {}

/-- The modules whose code is being read at this moment (`memoOnce`). -/
initialize boundsInFlight : IO.Ref InFlight ← IO.mkRef {}

/-- Whether two footprints are the same by definition (`FootprintSolver.sameFootprint`). -/
initialize sameFootprintCache : IO.Ref (Std.HashMap (Expr × Expr × UInt64) Bool) ← IO.mkRef {}

/-- The goals `fp_finite` has settled. -/
initialize finiteTable : IO.Ref Table ← IO.mkRef {}

/-- The frames found: `Stmt.Keeps x s`. -/
initialize keepsTable : IO.Ref Table ← IO.mkRef {}

/-- The frames found for regions: `Stmt.KeepsRegion F s`. -/
initialize keepsRegionTable : IO.Ref Table ← IO.mkRef {}

/-- The frames of callees found (`ECCallEquiv.frameFor`): what a callee keeps, by variable and
by region. -/
initialize calleeFrameTable : IO.Ref Table ← IO.mkRef {}

/-! ### Theorem sets built from names

The tactics run `simp only` with sets built from lists of names (`HoareWp.simpReadsDecls`, …).
Building such a set takes milliseconds, and the same few sets are asked for at every step
(`simp_reads_all` once for each hypothesis, a frame once for each variable and each write), so a
set that was built is kept.

**Where a kept set can be used.**  `simp` rewrites with equations; a lemma that is not one
(`a ↔ b`, `¬ p`, a fact `p`) it first states as one, in an auxiliary lemma
(`mkSimpTheoremFromConst`: `Meta.mkAuxLemma`, named after the declaration being checked).  Such a
lemma exists in the environment it was made in: the proof of that declaration, and no longer
there once a failed alternative of a `first` is undone.  So a set that names auxiliary lemmas is
kept with them, and used where they all are in the environment with the types they were made
with (`BuiltSet.usable`); a set that names none serves the whole file. -/

/-- A theorem set under construction: the set, the auxiliary lemmas its rules are proved by (each
with its type and universe parameters), and the definitions whose equation lemmas it uses. -/
structure SetBuilder where
  thms : SimpTheorems := {}
  aux : Array (Name × Expr × List Name) := #[]
  eqnDefs : Array Name := #[]

namespace SetBuilder

/-- Record the auxiliary lemma of the rule `thm`, if it has one: a rule that comes from a
declaration and is proved by another constant. -/
def note (b : SetBuilder) (thm : SimpTheorem) : MetaM SetBuilder := do
  let .decl d _ _ := thm.origin | return b
  let .const c _ := thm.proof | return b
  if c == d then return b
  let v ← getConstVal c
  return { b with aux := b.aux.push (c, v.type, v.levelParams) }

/-- Add the rule `thm` (`SimpTheorems.addSimpTheorem`). -/
def addThm (b : SetBuilder) (thm : SimpTheorem) : MetaM SetBuilder := do
  let b ← b.note thm
  return { b with thms := b.thms.addSimpTheorem thm }

/-- Add the theorem `n` as a rewrite rule: what `SimpTheorems.addConst` does. -/
def addConst (b : SetBuilder) (n : Name) (post := true) : MetaM SetBuilder := do
  let mut b := b
  for thm in ← mkSimpTheoremFromConst n (post := post) do b ← b.addThm thm
  return b

/-- Add the definition `n` to unfold: what `SimpTheorems.addDeclToUnfold` does. -/
def addDeclToUnfold (b : SetBuilder) (n : Name) : MetaM SetBuilder := do
  let entries ← mkSimpEntryOfDeclToUnfold n
  let mut b := b
  if entries.any (fun e => e matches .thm _ | .toUnfoldThms ..) then
    b := { b with eqnDefs := b.eqnDefs.push n }
  for e in entries do
    if let .thm thm := e then b ← b.note thm
    b := { b with thms := b.thms.addSimpEntry e }
  return b

end SetBuilder

/-- A theorem set that was built (see `SetBuilder`). -/
structure BuiltSet where
  thms : SimpTheorems
  aux : Array (Name × Expr × List Name)
  eqnDefs : Array Name
  /-- the run it was built in (`runTag`) -/
  run : UInt64

/-- Are the auxiliary lemmas of the set in the environment branch being checked, as they were
made?  (No waiting for another proof of the file: `onBranch`.) -/
def BuiltSet.usable (s : BuiltSet) (env : Environment) : Bool :=
  s.aux.all fun (c, type, params) =>
    env.containsOnBranch c &&
      (env.findConstVal? c).any fun v => v.levelParams == params && v.type == type

/-- The sets built, by the kind of set, the declaration they were built in (anonymous: a set
without auxiliary lemmas, for the whole file) and the list of names; the newest first. -/
initialize builtSets : IO.Ref (Std.HashMap (Name × Name × List Name) (Array BuiltSet)) ←
  IO.mkRef {}

/-- The theorem set `build` makes for the names `decls` (`kind`: which way of making a set), or
the one made before where that can be used (see above).  `build` has to depend on `kind` and
`decls` only. -/
def builtSet (kind : Name) (decls : List Name) (build : MetaM SetBuilder) : MetaM SimpTheorems := do
  unless ec.setCache.get (← getOptions) do return (← build).thms
  let env ← getEnv
  let decl := (← getDeclNGen).namePrefix
  let run ← runTag
  let sets ← builtSets.get
  for key in [(kind, Name.anonymous, decls), (kind, decl, decls)] do
    for s in sets.getD key #[] do
      if s.run == run && s.usable env then
        -- the equation lemmas the set uses are made on demand: known in this environment too
        for n in s.eqnDefs do discard <| getEqnsFor? n
        return s.thms
  StepProfile.count "theorem set: built"
  let b ← StepProfile.step "theorem set: build" build
  let s : BuiltSet := { thms := b.thms, aux := b.aux, eqnDefs := b.eqnDefs, run }
  let key := (kind, if s.aux.isEmpty then Name.anonymous else decl, decls)
  -- the few newest of this run: the sets of a declaration whose auxiliary lemmas were undone
  -- are dead, and so are those of an earlier run
  builtSets.modify fun m =>
    m.insert key (#[s] ++ ((m.getD key #[]).filter (·.run == run)).extract 0 3)
  return s.thms

/-- `simp only`'s theorem set for the declarations `decls`, added in this order: theorems are
rewritten with, definitions unfolded.  Kept once built (`builtSet`). -/
def simpTheoremsOf (decls : List Name) : MetaM SimpTheorems :=
  builtSet `GaudisCrypt.ProofMemo.simpTheoremsOf decls do
    let mut b : SetBuilder := {}
    for n in decls do
      if (← getConstInfo n) matches .thmInfo _ then b ← b.addConst n
      else b ← b.addDeclToUnfold n
    return b

/-- The theorem set of the tactic `simp only [c₁, …, cₙ]` for the constants `decls`, assembled as
`Elab.Tactic.mkSimpContext` assembles it: `simpOnlyBuiltins` (`eq_self`, `iff_self`) first, then
each constant as a rewrite rule if its type is a proposition, else as a definition to unfold.
Kept once built (`builtSet`): the tactic itself resolves its names and builds the set at every
call. -/
def simpOnlyTheoremsOf (decls : List Name) : MetaM SimpTheorems :=
  builtSet `GaudisCrypt.ProofMemo.simpOnlyTheoremsOf decls do
    let mut b : SetBuilder := {}
    for n in Elab.Tactic.simpOnlyBuiltins do b ← b.addConst n
    for n in decls do
      if ← isProp (← getConstVal n).type then b ← b.addConst n
      else b ← b.addDeclToUnfold n
    return b

/-- The inliner's simprocs (`Flatten.cleanContext`): declarations of the library, the same in
the whole file. -/
initialize cleanProcsCache : IO.Ref (Option Simp.Simprocs) ← IO.mkRef none

end GaudisCrypt.ProofMemo
