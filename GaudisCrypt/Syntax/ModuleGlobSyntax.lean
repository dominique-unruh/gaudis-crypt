import GaudisCrypt.Language.ModuleGlobals

/-!
# `glob X`: EasyCrypt's `glob`, as EasyCrypt parses it

For a single abstract module `A` (a module parameter, a declared module, an opaque constant),
`glob A` is `Module.glob A`, the getter of the values of `A`'s global variables
(`Language/ModuleGlobals.lean`).  (The EC tactics still read the old, footprint-based `glob`,
now `glob_old`, `Logic/ECGlob.lean`.)

For anything else EasyCrypt does not take the globals of the module: its parser rewrites
`glob X` into a tuple of more elementary pieces (`EcEnv.NormMp.norm_glob`, checked against
EasyCrypt itself), and `glob` does the same, with a warning:

* the pieces are the `glob A` of the abstract modules `A` that `X` is made of, and the variables
  that `X`'s code touches;
* a concrete module contributes its variables: here, those it declares (`var x : T;`) and the
  `globals` of its procedures (which include those of the concrete procedures they call);
* an application `F(B)` contributes `F`'s pieces and those of the procedures of `B` that `F`
  calls: all of `B`'s procedures for an abstract `F`, the ones its holes are filled with for a
  concrete `F` (`F.apply_simp`).  So `glob F(B)` is `(glob B, glob F)` for abstract `F`, `B`, and
  an argument that the functor never calls does not occur at all;
* the abstract modules come first, sorted by name, then the variables, sorted by their module
  path and then their name; no piece occurs twice;
* no piece is `()`, one piece is itself, several are their tuple.

This is not `glob` of the module, not even up to a bijection: `Module.glob X` is that.

The result prints as the tuple (of `Module.glob A` and variables) it is, never back as
`glob X`.
-/

namespace GaudisCrypt

namespace ModuleGlobSyntax

open Lean Meta

/-- What EC's `glob` of a module is made of: abstract modules and variables (as `VariableName`
terms), each once, in the order found. -/
structure Uses where
  atoms : Array Lean.Expr := #[]
  vars : Array Lean.Expr := #[]

/-- The traversal state: the pieces found, and the steps left (definitions unfold as it goes). -/
abbrev UsesM := StateT (Uses × Nat) MetaM

private def addAtom (e : Lean.Expr) : UsesM Unit := do
  let e ← instantiateMVars e
  modify fun (u, n) => (if u.atoms.contains e then u else { u with atoms := u.atoms.push e }, n)

private def addVar (v : Lean.Expr) : UsesM Unit := do
  let v ← instantiateMVars v
  modify fun (u, n) => (if u.vars.contains v then u else { u with vars := u.vars.push v }, n)

private def tick : UsesM Unit := do
  let (u, n) ← get
  if n == 0 then throwError "too many unfoldings"
  set (u, n - 1)

/-- The last `k` arguments of `e`, if it is an application of `c` with at least `k` arguments. -/
private def lastArgs? (e : Lean.Expr) (c : Name) (k : Nat) : Option (Array Lean.Expr) :=
  if e.isAppOf c && e.getAppNumArgs ≥ k then
    let as := e.getAppArgs
    some (as.extract (as.size - k) as.size)
  else none

/-- Is `ty` a module type (an `IsModule` instance)? -/
private def isModuleType (ty : Lean.Expr) : MetaM Bool := do
  try
    let inst ← mkAppM ``IsModule #[ty]
    return (← synthInstance? inst).isSome
  catch _ => return false

/-- The innermost function of nested `Module.app`s. -/
private partial def appHead (e : Lean.Expr) : Lean.Expr :=
  match lastArgs? e ``Module.app 2 with
  | some as => appHead as[0]!
  | none => match lastArgs? e ``Module.app' 2 with
    | some as => appHead as[0]!
    | none => e

/-- Rewrites `e` with the `apply_simp` that the `module` command made for the head constant `X`
of `e` (`X.apply_simp : ∀ …, Module.app X … = …`), if it applies to `e` as it stands. -/
private def applySimp? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some X := (appHead e).getAppFn.constName? | return none
  let thm := X ++ `apply_simp
  unless (← getEnv).contains thm do return none
  let c ← mkConstWithFreshMVarLevels thm
  let (_, _, ty) ← forallMetaTelescopeReducing (← inferType c)
  let some (_, lhs, rhs) := ty.eq? | return none
  if ← isDefEq lhs e then return some (← instantiateMVars rhs) else return none

/-- A name to sort an abstract module by, EC's: the module's own name. -/
def atomKey (e : Lean.Expr) : MetaM String := do
  match e.getAppFn with
  | .fvar f => return (← f.getUserName).toString
  | .const c _ => return c.components.getLast?.map (·.toString) |>.getD c.toString
  | _ => return toString (← ppExpr e)

/-- A variable name `x.var` (as `global_var x` declares it) as `x`. -/
def varLensName? (v : Lean.Expr) : MetaM (Option Name) := do
  let some n := v.constName? | return none
  unless n.isStr && n.getString! == "var" do return none
  let x := n.getPrefix
  return if (← getEnv).contains x then some x else none

/-- The leading string literal of a string expression (`"N.x/" ++ cloneName` gives `"N.x/"`). -/
private partial def leadingString? (e : Lean.Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | e' => if e'.isAppOfArity ``HAppend.hAppend 6 then leadingString? (e'.getArg! 4) else none

/-- The lens of the variable `v` as its declaration spells it, for a variable that is not a
constant `x.var`: a theory's module variable in a clone (`Log.qs`, named `"N.Log.qs/" ++
cloneName`), the constant `N.Log.qs` applied to the arguments that make it `varLens v`. -/
def varLensTerm? (v : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let v' ← whnfR v
  unless v'.isAppOf ``VariableName.mk do return none
  let some s := leadingString? (v'.getArg! 0) | return none
  let x := (s.splitOn "/").head!.toName
  unless (← getEnv).contains x do return none
  let s0 ← saveState
  try
    let c ← mkConstWithFreshMVarLevels x
    let (args, bis, _) ← forallMetaTelescope (← inferType c)
    let e := mkAppN c args
    unless ← isDefEq e (← mkAppM ``varLens #[v]) do s0.restore; return none
    -- the instances the slot does not mention (`[Inhabited rand]`): by instance search
    for a in args, bi in bis do
      if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
        a.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType a)))
    let e ← instantiateMVars e
    if e.hasExprMVar then s0.restore; return none
    return some e
  catch _ => s0.restore; return none

/-- A name to sort a variable by, EC's: its module path, then its own name. -/
def varKey (v : Lean.Expr) : MetaM (Name × String) := do
  match ← varLensName? v with
  | some x => return (x.getPrefix, x.components.getLast?.map (·.toString) |>.getD "")
  | none => return (.anonymous, toString (← ppExpr v))

/-- Runs `k` with each of the metavariables `ms` assigned a fresh local (of its type). -/
private def withLocalsFor (ms : List Lean.Expr) (k : Array Lean.Expr → UsesM Unit)
    (acc : Array Lean.Expr := #[]) : UsesM Unit :=
  match ms with
  | [] => k acc
  | m :: rest => do
    withLocalDeclD `param (← instantiateMVars (← inferType m)) fun x => do
      m.mvarId!.assign x
      withLocalsFor rest k (acc.push x)

mutual

/-- The pieces of EC's `glob` of the functor `e` (made by `module X using …`, here not applied
to its module parameters): those of its body, less those of the parameters (EC's `rm`). -/
partial def functorUses (e : Lean.Expr) (procsOnly : Bool) : UsesM Bool := do
  let some X := e.getAppFn.constName? | return false
  let thm := X ++ `apply_simp
  unless (← getEnv).contains thm do return false
  let c ← mkConstWithFreshMVarLevels thm
  let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType c)
  let some (_, lhs, rhs) := ty.eq? | return false
  unless ← isDefEq (appHead lhs) e do return false
  let params ← ms.toList.filterM fun m => return !(← m.mvarId!.isAssigned)
  withLocalsFor params fun xs => do
    modUses (← instantiateMVars rhs) procsOnly
    let mentions (a : Lean.Expr) := xs.any fun x => a.containsFVar x.fvarId!
    modify fun (u, n) =>
      (Uses.mk (u.atoms.filter (mentions · == false)) (u.vars.filter (mentions · == false)), n)
  return true

/-- The pieces of EC's `glob` of the module `e`.  With `procsOnly`, only those of its procedures
(what calling them touches), as for a functor's argument. -/
partial def modUses (e : Lean.Expr) (procsOnly : Bool := false) : UsesM Unit := do
  tick
  let e ← whnfCore (← instantiateMVars e)
  -- an application: by the functor's own `apply_simp` if it has one
  if let some as := (lastArgs? e ``Module.app 2) <|> (lastArgs? e ``Module.app' 2) then
    if let some r ← applySimp? e then return ← modUses r procsOnly
    modUses as[0]! procsOnly
    -- an abstract functor may call every procedure of its argument
    return ← modUses as[1]! true
  if let some as := (lastArgs? e ``Module.pair 2) <|> (lastArgs? e ``Module.pair' 2) then
    modUses as[0]! procsOnly; return ← modUses as[1]! procsOnly
  if let some as := (lastArgs? e ``Module.cast 1) <|> (lastArgs? e ``Module.cast' 1) then
    return ← modUses as[0]! procsOnly
  if let some as := lastArgs? e ``Module.proc 1 then return ← procUses as[0]!
  -- the variables a module declares (`var x : T;`): EC's all of a concrete module's variables
  if let some as := lastArgs? e ``Module.varset 1 then
    unless procsOnly do globalsUses as[0]!
    return
  -- a part of a module: (EC has no such thing; the pieces of) the whole module
  for c in [``Module.fst, ``Module.snd, ``Module.fst', ``Module.snd'] do
    if let some as := lastArgs? e c 1 then return ← modUses as[0]! procsOnly
  if let some as := lastArgs? e ``ModuleExpression.toModule 2 then
    return ← exprUses as[0]! procsOnly
  match e.getAppFn with
  | .fvar _ => addAtom e
  | .const c _ =>
    if let some r ← applySimp? e then return ← modUses r procsOnly
    let some info := (← getEnv).find? c | return ← addAtom e
    if info.isCtor then
      -- a record of modules: its fields
      for a in e.getAppArgs do
        if ← isModuleType (← inferType a) then modUses a procsOnly
      return
    if !info.hasValue then return ← addAtom e
    if ← functorUses e procsOnly then return
    if (``Module).isPrefixOf c || (``ModuleExpression).isPrefixOf c then
      throwError "cannot see through `{c}`"
    let some e' ← unfoldDefinition? e | return ← addAtom e
    modUses e' procsOnly
  | _ => throwError "not a module I can analyze: {e}"

/-- The pieces of a module *expression* (under `ModuleExpression.toModule`). -/
partial def exprUses (m : Lean.Expr) (procsOnly : Bool) : UsesM Unit := do
  tick
  let m ← whnfCore (← instantiateMVars m)
  if let some as := lastArgs? m ``Module.expression 1 then return ← modUses as[0]! procsOnly
  if let some as := lastArgs? m ``ModuleExpression.app 2 then
    exprUses as[0]! procsOnly; return ← exprUses as[1]! true
  if let some as := lastArgs? m ``ModuleExpression.pair 2 then
    exprUses as[0]! procsOnly; return ← exprUses as[1]! procsOnly
  if let some as := lastArgs? m ``ModuleExpression.proc 1 then return ← procUses as[0]!
  if let some as := lastArgs? m ``ModuleExpression.varset 1 then
    unless procsOnly do globalsUses as[0]!
    return
  throwError "not a module expression I can analyze: {m}"

/-- The pieces of what running the procedure `p` touches (EC's `gen_fun_use`). -/
partial def procUses (p : Lean.Expr) : UsesM Unit := do
  tick
  let p ← whnfCore (← instantiateMVars p)
  if let some as := lastArgs? p ``Module.Proc.procedure 1 then return ← modUses as[0]! true
  if let some as := lastArgs? p ``ProcedureWithHoles.instantiate 2 then
    procUses as[0]!; return ← instUses as[1]!
  if p.isAppOf ``ProcedureWithHoles.mk && p.getAppNumArgs ≥ 8 then
    return ← globalsUses p.getAppArgs[7]!
  match p.getAppFn with
  | .const c _ =>
    if (``Module).isPrefixOf c || (``ProcedureWithHoles).isPrefixOf c then
      throwError "cannot see through `{c}`"
    let some p' ← unfoldDefinition? p | throwError "an abstract procedure: {p}"
    procUses p'
  | _ => throwError "a procedure I can analyze: {p}"

/-- The pieces of the procedures filling holes (a tuple of them). -/
partial def instUses (inst : Lean.Expr) : UsesM Unit := do
  tick
  let inst ← whnfCore (← instantiateMVars inst)
  if let some as := lastArgs? inst ``Prod.mk 2 then
    procUses as[0]!; return ← instUses as[1]!
  if inst.isAppOf ``PUnit.unit then return
  procUses inst

/-- The pieces of a `globals` set as the `proc` parser writes it: variables, and the `globals` of
procedures it calls. -/
partial def globalsUses (g : Lean.Expr) : UsesM Unit := do
  tick
  let g ← instantiateMVars g
  if let some as := lastArgs? g ``Union.union 2 then
    globalsUses as[0]!; return ← globalsUses as[1]!
  if let some as := lastArgs? g ``Insert.insert 2 then
    addVar as[0]!; return ← globalsUses as[1]!
  if let some as := lastArgs? g ``Singleton.singleton 1 then return ← addVar as[0]!
  if g.isAppOf ``EmptyCollection.emptyCollection then return
  if let some as := lastArgs? g ``ProcedureWithHoles.globals 1 then return ← procUses as[0]!
  match g.getAppFn with
  | .const c _ =>
    if let some g' ← unfoldDefinition? g then
      unless (``Finset).isPrefixOf c do return ← globalsUses g'
    throwError "a set of variables I can analyze: {g}"
  | _ => throwError "a set of variables I can analyze: {g}"

end

/-- EC's pieces of `glob X` for the module `e`, sorted as EC sorts them: the abstract modules by
name, then the variables by module path and name. -/
def ecGlobPieces (e : Lean.Expr) : MetaM (Array Lean.Expr × Array Lean.Expr) := do
  let ((), (u, _)) ← (modUses e).run ({}, 1000)
  let atoms ← u.atoms.mapM fun a => return (← atomKey a, a)
  let vars ← u.vars.mapM fun v => return (← varKey v, v)
  let atoms := atoms.insertionSort (fun a b => a.1 < b.1) |>.map (·.2)
  let vars := vars.insertionSort (fun a b =>
    Name.lt a.1.1 b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)) |>.map (·.2)
  return (atoms, vars)

end ModuleGlobSyntax

/-- `glob X`: EasyCrypt's `glob X`, rewritten into its pieces the way EasyCrypt's parser
rewrites it (with a warning) unless `X` is a single abstract module: see the module docstring.
`Module.glob X` is the values of the globals of `X` itself. -/
syntax (name := globStx) "glob " term:max : term

open Lean Elab Term Meta in
elab_rules : term
  | `(glob $X) => do
    let e ← instantiateMVars (← elabTerm X none)
    unless ← ModuleGlobSyntax.isModuleType (← inferType e) do
      throwErrorAt X "`glob`: `{e}` is not a module"
    let (atoms, vars) ← try ModuleGlobSyntax.ecGlobPieces e
      catch ex => throwErrorAt X "`glob`: cannot work out how EasyCrypt would read \
        `glob` of this module ({ex.toMessageData}); write `Module.glob {X}` for its globals"
    -- a single abstract module: `glob` of it, as it stands
    if vars.isEmpty && atoms.size == 1 && atoms[0]! == e then
      return ← elabTerm (← `(Module.glob $X)) none
    let atomTerms ← atoms.mapM fun a => do `(Module.glob $(← exprToSyntax a))
    let varTerms ← vars.mapM fun v => do
      match ← ModuleGlobSyntax.varLensName? v with
      | some x => `(Lens.toGetter $(mkCIdent x))
      | none => match ← ModuleGlobSyntax.varLensTerm? v with
        | some x => `(Lens.toGetter $(← exprToSyntax x))
        | none => `(Lens.toGetter (varLens $(← exprToSyntax v)))
    let pieces := atomTerms ++ varTerms
    let t ← match pieces.back? with
      | none => `((Getter.unit : Getter Unit VariableAssignment))
      | some last => pieces.pop.foldrM (fun p acc => `(Getter.pair $p $acc)) last
    let r ← elabTerm t none
    -- the warning shows the pieces the way EC would print them
    let atomMsgs ← atoms.mapM fun a => return m!"glob {a}"
    let varMsgs ← vars.mapM fun v => do
      match ← ModuleGlobSyntax.varLensName? v with
      | some x => return m!"{.ofConstName x}"
      | none => match ← ModuleGlobSyntax.varLensTerm? v with
        | some x => return m!"{x}"
        | none => return m!"{v}"
    let ms := atomMsgs ++ varMsgs
    let shown : MessageData := match ms.toList with
      | [] => m!"()"
      | [m] => m
      | m :: rest => m!"({rest.foldl (fun acc x => m!"{acc}, {x}") m})"
    -- the input as written (the formatter would break it into lines)
    let src := ((X.raw.getSubstring? false false).map (toString ·.toString.trimAscii)).getD
      (toString X)
    logWarningAt X m!"Your input `glob {src}` was rewritten to `{shown}`, since this is how \
      EasyCrypt parses `glob`. If you actually meant the globals of `{src}`, write \
      `Module.glob {src}` instead."
    return r

open Lean PrettyPrinter Delaborator SubExpr in
/-- `Module.glob A` prints as `glob A` where `glob A` reads back as it: `A` a single abstract
module (`ModuleGlobSyntax.ecGlobPieces`). -/
@[delab app.GaudisCrypt.Module.glob]
def delabModuleGlob : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 3)
  let A := e.appArg!
  let (atoms, vars) ← try ModuleGlobSyntax.ecGlobPieces A catch _ => failure
  guard (vars.isEmpty && atoms.size == 1 && atoms[0]! == A)
  let AS ← withAppArg delab
  `(glob $AS)

end GaudisCrypt
