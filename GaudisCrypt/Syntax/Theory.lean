import GaudisCrypt.Syntax.Clone
import GaudisCrypt.Syntax.ModuleVar
import GaudisCrypt.Syntax.ClonePath
import GaudisCrypt.Syntax.TheoryRegistry

/-!
# Cloneable theories as sections

Experimental (branch `clone-sections`): a theory is a section whose section variables are
applied implicitly, and `clone` instantiates them.

    namespace T
    variable {in_t out_t : Type} [DecidableEq in_t]
    theory_params where
      dout : in_t → SubProbability out_t
      dout_ll : ∀ x, (dout x).mass = 1
    module_var RO.m : FMap in_t out_t
    def f (x : in_t) := dout x          -- `dout` is `T.dout params`
    end T

    clone T as C with type in_t <- ℕ, type out_t <- Bool, op dout <- …  proof * by …

* **The parameter package.**  `theory_params where f₁ : t₁ …` declares the structure
  `T.Params` with fields `cloneName : String` and `f₁ : t₁ …`, the section variable
  `params : T.Params …`, and for every field an accessor `T.fᵢ := params.fᵢ` (a reducible
  definition, or a theorem for a proposition).  The types stay section variables of their own
  (filled by name).  It also marks `T` as a cloneable theory.
* **Implicit application.**  Inside a cloneable theory, a constant of the theory used bare or
  as the head of an application is applied to its section variables: `f` is
  `@T.f in_t out_t inst params`.  Implicit and instance binders in between are inferred.
  (`@T.f …` is the explicit form.)  So the theory reads as if Lean 4 had Lean 3's `parameter`s.
  Which of a declaration's binders are section variables is recorded when it is declared: the
  section variables in scope there, without its own parameters.  A parameter named like a
  section variable, one in scope or one introduced later, is therefore not taken for it.
* **Module variables.**  `module_var M.x : τ` inside `X.Y.Z` is the slot
  `"X.Y.Z.M.x/" ++ params.cloneName` (`Syntax/ClonePath.lean`).
* **Clones.**  `clone T as C …` makes `C.params : T.Params τ…` (the `op`s, the axioms by
  `proof *`, and `cloneName := "N.C"`, the clone's full name, or `"N.C/" ++ params.cloneName`
  inside a cloneable theory), an alias `C.x` for every definition and theorem `T.x` (`T.x` at
  the clone's types and `C.params`), and, for every module variable, the clone's slot at its full
  name (an instance of `Lens.IsGlobalVar` at a literal name, or at a literal `++
  params.cloneName` inside a cloneable theory).

* **Printing.**  Inside the theory, a theory constant prints without the variables implicit
  application supplies (`f x`); outside, a theory constant at a clone's parameters prints as the
  clone's alias (`H.Lazy.LRO.m`, nested clones too).  What is printed reads back to the same
  term, which the `module` command relies on.

`moduletype`, `module`, `module_subtype` work inside such theories: a declaration takes the
package where it mentions a constant that takes it (`Syntax/ModuleSyntax.lean`), so a module type
that mentions none is the same in every clone at the same types, as EC's are, structurally.

Not yet: a clone that leaves some operators open (a theory of its own).
-/

-- the quotations' layout trips the whitespace linter
set_option linter.style.whitespace false

namespace GaudisCrypt.Theory

open Lean Meta Elab Term Command

/-! ## The section variables of a declaration

Recorded when the declaration is made (`declVarsExt`): implicit application supplies these and no
others. -/

/-- The binders a declaration writes itself, by name (`def f (x : α) [inst : C α] …`,
`structure S (n : ℕ) …`). -/
def ownBinderNames (stx : Syntax) : CommandElabM (Array Name) := do
  let isBinder (k : SyntaxNodeKind) := k == ``Lean.Parser.Term.explicitBinder ||
    k == ``Lean.Parser.Term.implicitBinder || k == ``Lean.Parser.Term.strictImplicitBinder ||
    k == ``Lean.Parser.Term.instBinder
  let mut out : Array Name := #[]
  -- the signature's binders (`declSig`, `optDeclSig`), and a structure's or an inductive's
  -- parameters: binders that are direct children of the declaration's nodes
  let mut todo : Array Syntax := #[stx]
  for _ in [0:4] do
    let mut next : Array Syntax := #[]
    for t in todo do
      for a in t.getArgs do
        if isBinder a.getKind then
          out := out ++ (← getBracketedBinderIds a).filter (!·.isAnonymous)
        else if a.isIdent then pure ()
        else if a.getKind == ``Lean.Parser.Command.declSig ||
            a.getKind == ``Lean.Parser.Command.optDeclSig then
          for b in a[0].getArgs do
            if isBinder b.getKind then
              out := out ++ (← getBracketedBinderIds b).filter (!·.isAnonymous)
            else if b.isIdent then out := out.push b.getId
        else if a.getKind == nullKind || a.getKind == ``Lean.Parser.Command.declaration ||
            (`Lean.Parser.Command).isPrefixOf a.getKind then
          next := next.push a
    todo := next
  return out

/-- A declaration inside a cloneable theory: elaborated as usual, then recorded with the section
variables in scope, without the names it binds itself (its own binders, where the user wrote it;
the Lean parameters of the `module` command that generated it). -/
@[command_elab Lean.Parser.Command.declaration] def elabTheoryDeclaration : CommandElab :=
  fun stx => do
    let ns ← getCurrNamespace
    let some _ := theoryOf? (← getEnv) ns | throwUnsupportedSyntax
    Lean.Elab.Command.elabDeclaration stx
    let scopeNames := (← (← getScope).varDecls.flatMapM fun b =>
      getBracketedBinderIds b).filter (!·.isAnonymous)
    let own ← if stx.getHeadInfo matches .original .. then ownBinderNames stx else do
      let (pos, names) ← ownBindersRef.get
      pure (if pos == (← read).cmdPos then names else #[])
    let names := scopeNames.filter (!own.contains ·)
    -- the declared names (a `mutual` block has several); what belongs to one (a structure's
    -- projections, auxiliary constants) is looked up through it (`declVars?`)
    let mut ids : Array Name := #[]
    for t in stx.topDown do
      if t.getKind == ``Lean.Parser.Command.declId then
        ids := ids.push (ns ++ t[0].getId.eraseMacroScopes)
    modifyEnv fun env => ids.foldl (fun env n => declVarsExt.addEntry env (n, names)) env

/-! ## Implicit application of section variables -/

/-- `c` applied to the section variables named like its leading binders, if `c` is a constant
of a cloneable theory the current namespace is in and takes at least one. -/
def autoApply (id : Syntax) (named : Array (Name × Syntax) := #[]) :
    TermElabM (Option (Expr × Array (Name × Syntax) × List String)) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  -- inside a cloneable theory only, and not for a local of that name
  let some (_, thInfo) := theoryOf? env ns | return none
  let .ident _ _ n pre := id | return none
  -- (most identifiers name no declaration of a theory: told from their components alone)
  unless mayNameDecl env n do return none
  -- (a local shadows a constant, also as the head of a dotted name: `I.invert` with `I` local)
  let lctx ← getLCtx
  let mut q := n
  while !q.isAnonymous do
    -- (the auxiliary local of the declaration being elaborated, `RO` in `abbrev RO := … RO.m`,
    -- is no head of a dotted name: Lean reads `RO.m` as the constant there too)
    if let some d := lctx.findFromUserName? q then
      if q == n || !d.isAuxDecl then return none
    q := q.getPrefix
  -- the constant, and the fields of a dotted name past it (`LRO.m.footprint`)
  -- (the longest constant: `LRO.m` is the variable, not the field `m` of the module `LRO`)
  -- (an identifier a quotation made comes resolved: `mkCIdent`, `` `(X.f) ``)
  let preDecls := pre.filterMap fun | .decl c fs => some (c, fs) | _ => none
  let resolved ← if preDecls.isEmpty then resolveGlobalName n else pure preDecls
  let cands := resolved.filter fun (c, _) => (env.find? c).isSome
  let some (c, fields) := cands.foldl (init := none) fun
      | none, x => some x
      | some b, x => if x.2.length < b.2.length then some x else some b
    | return none
  -- a constant of a cloneable theory the current namespace is in
  let mut p := ns
  let mut ok := false
  while !p.isAnonymous do
    if (theoryExt.getState env).contains p && p.isPrefixOf c then ok := true; break
    p := p.getPrefix
  unless ok do return none
  let ctx ← read
  let mut e ← mkConstWithFreshMVarLevels c
  let mut ty ← inferType e
  let mut applied := false
  let mut pending : Array Expr := #[]
  let mut named := named
  repeat
    let .forallE b d body bi ← whnf ty | break
    -- a binder the application names (`f (α := τ)`): its argument
    if let some i := named.findIdx? (·.1 == b) then
      let v ← elabTermEnsuringType named[i]!.2 d
      named := named.eraseIdx! i
      for m in pending do e := mkApp e m
      pending := #[]
      e := mkApp e v; ty := body.instantiate1 v
      continue
    -- a section variable's name, at the innermost local of that name (the section variable, or
    -- the binder a command re-binds it as: `module`'s parameters)
    -- (the declaration's record of its section variables; without one, a constant not declared
    -- through `elabTheoryDeclaration`, the section's variables by name)
    let fillable := match declVars? env c with
      | some names => names.contains b
      | none => ctx.sectionVars.contains b || thInfo.secVars.contains b
    let v? := if fillable then
      lctx.findFromUserName? b |>.map (·.toExpr) else none
    match v? with
    | some v =>
      unless ← isDefEq d (← inferType v) do break
      for m in pending do e := mkApp e m
      pending := #[]
      e := mkApp e v; ty := body.instantiate1 v; applied := true
    | none =>
      if bi.isExplicit then break
      let m ← if bi.isInstImplicit then mkInstMVar d else mkFreshExprMVar d
      pending := pending.push m; ty := body.instantiate1 m
  -- the implicit binders after the last section variable are left to Lean, with the named
  -- arguments not used here
  return if applied then some (e, named, fields) else none

/-- `e` followed by the projections `fields` and then the arguments `args` (named `named`), as
Lean elaborates `(e).f₁.f₂ a …`. -/
def elabWithFields (e : Expr) (fields : List String) (named : Array NamedArg)
    (args : Array Syntax) (expectedType? : Option Expr) : TermElabM Expr := do
  if fields.isEmpty then
    return ← elabAppArgs e named (args.map Arg.stx) expectedType? false false
  let mut stx : Term ← exprToSyntax e
  for f in fields do
    stx ← `($stx |>.$(mkIdent (Name.mkSimple f)):ident)
  let namedStx : Array Syntax ← named.mapM fun a => match a.val with
    | .stx v => `(Lean.Parser.Term.namedArgument| ($(mkIdent a.name) := $(⟨v⟩)))
    | .expr v => do `(Lean.Parser.Term.namedArgument| ($(mkIdent a.name) := $(← exprToSyntax v)))
  let all := namedStx ++ args
  if all.isEmpty then elabTerm stx expectedType?
  else elabTerm (← `($stx $(all.map (⟨·⟩))*)) expectedType?

/-- A theory constant used bare: see `autoApply`. -/
@[term_elab ident] def elabTheoryIdent : TermElab := fun stx expectedType? => do
  match ← autoApply stx with
  -- (the implicit and instance binders after the section variables, as for any identifier)
  | some (e, _, fields) => elabWithFields e fields #[] #[] expectedType?
  | none => throwUnsupportedSyntax

/-- The projection chain `s` (`h.2.1`) with its identifier at the bottom replaced by the theory
constant it names, applied (`autoApply`); `none` if it names none. -/
partial def projLeaf (s : Syntax) : TermElabM (Option Syntax) := do
  let b := s[0]
  if b.isIdent then
    match ← autoApply b with
    | some (e, _, fields) =>
      let e ← elabWithFields e fields #[] #[] none
      return some (s.setArg 0 (← exprToSyntax e))
    | none => return none
  else if b.getKind == ``Lean.Parser.Term.proj then
    return (← projLeaf b).map (s.setArg 0 ·)
  else return none

/-- A theory constant projected, `h.1`: see `autoApply`. -/
@[term_elab Lean.Parser.Term.proj] def elabTheoryProj : TermElab := fun stx expectedType? => do
  match ← projLeaf stx with
  | some s => elabTerm s expectedType?
  | none => throwUnsupportedSyntax

/-- A theory constant at the head of an application: see `autoApply`. -/
@[term_elab app] def elabTheoryApp : TermElab := fun stx expectedType? => do
  let f := stx[0]
  -- a projection of a theory constant at the head (`sampleto.1 {h}`)
  if f.getKind == ``Lean.Parser.Term.proj then
    match ← projLeaf f with
    | some f' => return ← elabTerm (stx.setArg 0 f') expectedType?
    | none => throwUnsupportedSyntax
  unless f.isIdent do throwUnsupportedSyntax
  let all := stx[1].getArgs
  -- (`..` is left to Lean)
  if all.any (·.getKind == ``Lean.Parser.Term.ellipsis) then throwUnsupportedSyntax
  let isNamed (a : Syntax) := a.getKind == ``Lean.Parser.Term.namedArgument
  -- `(x := e)`: the name `x`, the argument `e`
  let named := all.filter isNamed |>.map fun a => (a[1].getId.eraseMacroScopes, a[3])
  let args := all.filter (!isNamed ·)
  match ← autoApply f named with
  | some (e, rest, fields) =>
    let rest := rest.map fun (n, v) => ({ name := n, val := .stx v } : NamedArg)
    elabWithFields e fields rest args expectedType?
  | none => throwUnsupportedSyntax

/-! ## Printing

Inside a cloneable theory, a theory constant applied to the section variables prints without
them, as it is written and read back (`f x`, not `f in_t out_t params x`): implicit application
puts them back. -/

open PrettyPrinter Delaborator SubExpr in
/-- A theory constant applied to locals named like the section variables its leading binders
are: printed without them. -/
@[delab app] def delabTheoryApp : Delab := whenNotPPOption getPPExplicit do
  let e ← getExpr
  let some c := e.getAppFn.constName? | failure
  let env ← getEnv
  let ns ← getCurrNamespace
  -- the enclosing cloneable theories, the section variables they record
  let mut secVars : Array Name := #[]
  let mut ours := false
  let mut p := ns
  while !p.isAnonymous do
    if let some i := (theoryExt.getState env).find? p then
      secVars := secVars ++ i.secVars
      if p.isPrefixOf c then ours := true
    p := p.getPrefix
  unless ours do failure
  let args := e.getAppArgs
  let lctx ← getLCtx
  -- the arguments implicit application supplies: leading binders named like a section variable,
  -- at the local of that name
  let (hidden, explicitRest) ← forallTelescope (← getConstInfo c).type fun xs _ => do
    let mut hidden : Array Nat := #[]
    let mut rest : Array Nat := #[]
    let mut stop := false
    for i in [0:xs.size] do
      let d ← xs[i]!.fvarId!.getDecl
      if i ≥ args.size then break
      let a := args[i]!
      let recorded := match declVars? env c with
        | some names => names.contains d.userName
        | none => secVars.contains d.userName
      let isSec := !stop && recorded && a.isFVar &&
        (lctx.find? a.fvarId!).any (·.userName == d.userName)
      if isSec then hidden := hidden.push i
      else if d.binderInfo.isExplicit then
        stop := true
        rest := rest.push i
    for i in [xs.size:args.size] do rest := rest.push i
    return (hidden, rest)
  if hidden.isEmpty then failure
  let fn ← withNaryFn delabConst
  let argStx ← explicitRest.mapM fun i => withNaryArg i delab
  if argStx.isEmpty then return fn
  `($fn $argStx*)

/-- `e`, a theory constant applied to a clone's parameters `C.params …` (a theory marked by
`theory_params`), folded to the clone's alias `C.x …`; again for the clone of a clone. -/
partial def foldAlias? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some c := e.getAppFn.constName? | return none
  let env ← getEnv
  let args := e.getAppArgs
  for i in [0:args.size] do
    let some pc := args[i]!.getAppFn.constName? | continue
    unless pc matches .str _ "params" do continue
    let C := pc.getPrefix
    let some T := (cloneExt.getState env).find? C | continue
    unless T.isPrefixOf c && ((theoryExt.getState env).contains T) do continue
    let al := C ++ c.replacePrefix T .anonymous
    let some ai := env.find? al | continue
    let some v := ai.value? | continue
    -- the alias's own binders (the section variables where the clone was made), by unification
    let rec lams : Lean.Expr → Nat
      | .lam _ _ b _ => lams b + 1
      | _ => 0
    let aE ← mkConstWithFreshMVarLevels al
    let (xs, _, _) ← forallMetaBoundedTelescope (← inferType aE) (lams v)
    let pre := mkAppN e.getAppFn (args.extract 0 (i + 1))
    unless ← withReducible (isDefEq (mkAppN aE xs) pre) do continue
    let r ← instantiateMVars (mkAppN (mkAppN aE xs) (args.extract (i + 1) args.size))
    if r.hasMVar then continue
    return some ((← foldAlias? r).getD r)
  return none

open PrettyPrinter Delaborator SubExpr in
/-- A theory constant at a clone's parameters: printed as the clone's alias (`H.Lazy.LRO.m` for
`ROM.Lazy.LRO.m H.params`), as EC prints it. -/
@[delab app] def delabCloneAliasApp : Delab := whenNotPPOption getPPExplicit do
  let e ← getExpr
  let some e' ← foldAlias? e | failure
  PrettyPrinter.delab e'

/-! ## `theory_params` -/

/-- `theory_params where f : t …`: see the module docstring. -/
syntax (name := theoryParams) (docComment)? "theory_params"
  (" where" manyIndent(ppLine (docComment)? ident " : " term))? : command

elab_rules : command
  | `($[$doc?]? theory_params $[where $[$[$ds]? $fs : $ts]*]?) => do
    let fs := fs.getD #[]
    let ts := ts.getD #[]
    let ds := ds.getD (fs.map fun _ => none)
    let ns ← getCurrNamespace
    let P := mkIdent `Params
    let cn := mkIdent `cloneName
    -- every type among the section variables, mentioned by the field `types` so that the
    -- structure takes them all: the package then determines all the theory's types (also those
    -- no operator mentions, which a `module_subtype` instance or a module type may take)
    let tyNames ← runTermElabM fun vars => do
      vars.filterMapM fun v => do
        if (← whnf (← inferType v)).isSort then return some (← v.fvarId!.getDecl).userName
        else return none
    let tyIds := tyNames.map mkIdent
    let tyField ← if tyIds.isEmpty then `(True) else
      tyIds.foldrM (fun a acc => `(∀ (_ : $a), $acc)) (← `(True))
    let tf := mkIdent typesField
    elabCommand (← `($[$doc?]? structure $P:ident where
      $cn:ident : String
      $tf:ident : $tyField
      $[$[$ds]? $fs:ident : $ts]*))
    let pn := ns ++ `Params
    -- the section variable `params : @Params a b …`, at the section variables `Params` took
    let info ← getConstInfo pn
    let argNames ← liftTermElabM <| forallTelescope info.type fun xs _ =>
      xs.mapM fun x => return (← x.fvarId!.getDecl).userName
    let argIds := argNames.map mkIdent
    let pv := mkIdent paramsVar
    elabCommand (← `(variable ($pv : @$P $argIds*)))
    let secVars := (← (← getScope).varDecls.flatMapM fun b => getBracketedBinderIds b).filter
      (!·.isAnonymous)
    modifyEnv (theoryExt.addEntry · (.theory ns pn secVars))
    -- the accessors, in order, so that each field's type reads the earlier ones' accessors
    for ((f, t), d) in (fs.zip ts).zip ds do
      let proj := pn ++ f.getId
      let isProof ← liftTermElabM do
        let pinfo ← getConstInfo proj
        forallTelescope pinfo.type fun _ b => Meta.isProp b
      let val := mkIdent (paramsVar ++ f.getId)
      if isProof then
        -- (the section's instances on the types come along unused)
        elabCommand (← `(set_option linter.unusedSectionVars false in
          set_option linter.unusedDecidableInType false in
          $[$d]? theorem $f:ident : $t := $val))
      else
        elabCommand (← `($[$d]? @[reducible] def $f:ident : $t := $val))

/-! ## Module variables of a cloneable theory -/

elab_rules : command
  | `($[$doc?]? module_var $x : $T) => do
    let ns ← getCurrNamespace
    let some (th, _) := theoryOf? (← getEnv) ns | throwUnsupportedSyntax
    let full := ns ++ x.getId.eraseMacroScopes
    -- the slot `"<full name>/" ++ cloneName`, its key `P + 0x110000 ^ L * encode cloneName`
    let p := full.toString ++ "/"
    -- (named `key_eq` as `global_var`'s: the framework takes a constant with one for a
    -- variable; here it states the slot's key for every clone name,
    -- `∀ c, P + 0x110000 ^ L * encode c = encode ("<full name>/" ++ c)`)
    let kx := mkIdent (x.getId ++ `key_eq)
    liftTermElabM (ClonePath.addPrefixKeyTheorem (full ++ `key_eq) p)
    let P := Syntax.mkNumLit (toString (VariableName.encode p))
    let L := Syntax.mkNumLit (toString p.toList.length)
    let cn := mkIdent (paramsVar ++ `cloneName)
    let v ← `(@VariableName.mk ($(quote p) ++ $cn) $T _
      ($P:num + (Nat.pow 1114112 $L:num) * VariableName.encode $cn) ($kx $cn))
    elabCommand (← `($[$doc?]? noncomputable def $x : Lens $T VariableAssignment := varLens $v))
    elabCommand (← `(instance : Lens.IsGlobalVar ($x : Lens $T VariableAssignment) $v :=
      ⟨rfl, HEq.rfl⟩))
    modifyEnv (theoryExt.addEntry · (.var th full p))

/-! ## Cloning a cloneable theory -/

/-- The instance `Lens.IsGlobalVar` of a clone's module variable `av` (an alias of the
theory's, whose slot is named `p ++ cloneName`) at the clone's name: the literal `m` (key
theorem `kx`), at top level; inside a cloneable theory (parameter structure `opn`), the name
`tail ++ params.cloneName` with `tail = p ++ a` one literal (key theorem `kx` for `tail`). -/
def addSlotInstance (av : Name) (p : String) (nested : Option (Name × String × String))
    (kx : Name) (m? : Option String) : TermElabM Unit := do
  let info ← getConstInfo av
  forallTelescope info.type fun xs body => do
    let app := mkAppN (Lean.mkConst av (info.levelParams.map mkLevelParam)) xs
    let T := body.getAppArgs[0]!
    -- unfold the alias and the theory's variable down to `varLens v`
    let mut slot := app
    while slot.getAppFn.constName? != some ``varLens do
      let some e ← unfoldDefinition? slot
        | throwError "clone: {av} is not a module variable's slot"
      slot := e.headBeta
    let vn := slot.appArg!
    let n := vn.getAppArgs[0]!
    let i := vn.getAppArgs[2]!
    let (v', h, nStated) ← match nested, m? with
      | some (opn, a, tail), _ =>
        let some pfv ← xs.findM? fun x => do
            return (← inferType x).getAppFn.constName? == some opn
          | throwError "clone: no parameters of the enclosing theory in {av}"
        let pc ← mkAppM (opn ++ `cloneName) #[pfv]
        let name ← mkAppM ``HAppend.hAppend #[mkStrLit tail, pc]
        let pow := mkApp2 (Lean.mkConst ``Nat.pow) (mkNatLit 1114112)
          (mkNatLit tail.toList.length)
        let key ← mkAppM ``HAdd.hAdd #[mkNatLit (VariableName.encode tail),
          ← mkAppM ``HMul.hMul #[pow, mkApp (Lean.mkConst ``VariableName.encode) pc]]
        let hk := mkApp (Lean.mkConst kx) pc
        let v' := mkAppN (Lean.mkConst ``VariableName.mk) #[name, T, i, key, hk]
        let nStated ← mkAppM ``HAppend.hAppend #[mkStrLit p,
          ← mkAppM ``HAppend.hAppend #[mkStrLit a, pc]]
        let h₁ ← mkEqSymm (mkAppN (Lean.mkConst ``String.append_assoc)
          #[mkStrLit p, mkStrLit a, pc])
        let lhs ← mkAppM ``HAppend.hAppend #[mkStrLit p, mkStrLit a]
        let dec ← mkDecideProof (← mkEq lhs (mkStrLit tail))
        let f ← withLocalDeclD `t (Lean.mkConst ``String) fun t => do
          mkLambdaFVars #[t] (← mkAppM ``HAppend.hAppend #[t, pc])
        let h₂ ← mkCongrArg f dec
        pure (v', ← mkEqTrans h₁ h₂, nStated)
      | none, some m =>
        let k := mkNatLit (VariableName.encode m)
        let v' := mkAppN (Lean.mkConst ``VariableName.mk) #[mkStrLit m, T, i, k, Lean.mkConst kx]
        pure (v', ← mkDecideProof (← mkEq n (mkStrLit m)), n)
      | none, none => throwError "clone: addSlotInstance"
    unless ← isDefEq n nStated do throwError "clone: the slot of {av} is not named {nStated}"
    let pf := mkAppN (Lean.mkConst ``ClonePath.isGlobalVar_of_name_eq)
      #[T, i, nStated, v'.getAppArgs[0]!, vn.getAppArgs[3]!, vn.getAppArgs[4]!, h,
        v'.getAppArgs[3]!, v'.getAppArgs[4]!]
    let ty ← mkAppM ``Lens.IsGlobalVar #[app, v']
    unless ← isDefEq ty (← inferType pf) do
      throwError "clone: the instance of {av}{indentExpr ty}\ndoes not check"
    let ty ← instantiateMVars (← mkForallFVars xs ty)
    let pf ← instantiateMVars (← mkLambdaFVars xs pf)
    let name := av ++ `instIsGlobalVar
    addDecl (.thmDecl { name, levelParams := info.levelParams, type := ty, value := pf })
    addInstance name .global (eval_prio high)

/-- A slot's key theorem (`M.x.key_eq`, `C.M.x.key_eq`), made by `module_var` and `clone`
for their own slots: not aliased. -/
def isSlotKey : Name → Bool
  | .str _ s => s == "prefix_key_eq" || s == "key_eq"
  | _ => false

open Clone in
elab_rules : command
  | `(cloneCmd| clone $[import%$imp]? $T:ident as $C:ident $[with $substs,*]?
        $[proof * $tac?]?) => do
    let env ← getEnv
    let some T' := (← resolveNamespace T).head? | throwUnsupportedSyntax
    let some info := (theoryExt.getState env).find? T' | throwUnsupportedSyntax
    let substs := (substs.map (·.getElems)).getD #[]
    let tys : Array (Name × Term) := substs.filterMap fun s =>
      if s.raw.isOfKind ``cloneType then
        some (s.raw[1].getId.eraseMacroScopes, ⟨s.raw[3]⟩) else none
    let ops : Array (Ident × Term) := substs.filterMap fun s =>
      if s.raw.isOfKind ``cloneOp then some (⟨s.raw[1]⟩, ⟨s.raw[3]⟩) else none
    let ns ← getCurrNamespace
    let Cn := ns ++ C.getId
    -- inside a cloneable theory, the clone's name extends the theory's
    let outer := theoryOf? env ns
    let cloneNameStx : Term ← match outer with
      | some _ => `($(quote (Cn.toString ++ "/")) ++ $(mkIdent (paramsVar ++ `cloneName)))
      | none => `($(quote Cn.toString))
    modifyEnv (cloneExt.addEntry · (Cn, T'))
    let pn := info.params
    let consts := env.constants.fold (init := #[]) fun acc n _ =>
      if T'.isPrefixOf n && n != T' && !(pn.isPrefixOf n) && !skip env n &&
          -- instances and slot keys: the clone makes its own (its variables' slots)
          !isInstanceCore env n && !isSlotKey n then acc.push n
      else acc
    let consts := consts.qsort Name.lt
    runTermElabM fun vars => do
      let types ← tys.foldlM (init := ({} : NameMap Expr)) fun m (n, τ) => do
        return m.insert n (← instantiateMVars (← elabType τ))
      -- `C.params`
      let pInfo ← getConstInfo pn
      let tyArgs ← forallTelescope pInfo.type fun xs _ => xs.mapM fun x => do
        let n := (← x.fvarId!.getDecl).userName.eraseMacroScopes
        match types.find? n with
        | some τ => pure τ
        | none =>
          throwErrorAt T "clone: the theory's type {n} is not instantiated (`type {n} <- …`)"
      let pTy := mkAppN (Lean.mkConst pn (pInfo.levelParams.map fun _ => Level.one)) tyArgs
      let fields := getStructureFieldsFlattened env pn (includeSubobjectFields := false)
      let mut vals : Array Term := #[]
      for f in fields do
        if f == `cloneName then vals := vals.push cloneNameStx; continue
        if f == typesField then vals := vals.push (← `(by intros; trivial)); continue
        -- a type of the theory that is a field of the package (`in_t : Type`)
        if let some (_, τ) := tys.find? (·.1 == f) then vals := vals.push τ; continue
        match ops.find? (·.1.getId.eraseMacroScopes == f) with
        | some (_, e) => vals := vals.push e
        | none =>
          match tac? with
          | some tac => vals := vals.push ⟨tac.raw⟩
          | none => throwErrorAt T "clone: {f} is neither an `op` nor proved (`proof * by …`)"
      let pv ← elabTermEnsuringType (← `(⟨$vals,*⟩)) pTy
      synthesizeSyntheticMVarsNoPostponing
      let pv ← instantiateMVars pv
      let used ← usedVars vars #[pv]
      let lam ← instantiateMVars (← mkLambdaFVars used pv)
      let cpn := Cn ++ `params
      addDecl (.defnDecl { name := cpn, levelParams := [], type := ← inferType lam, value := lam,
                           hints := ReducibilityHints.abbrev, safety := .safe })
      modifyEnv (addNoncomputable · cpn)
      setReducibilityStatus cpn .reducible
      -- without this `simp` cannot make `C.params.congr_simp` (the package of a clone that takes
      -- hypotheses), and each failed lookup of it waits for every proof still being elaborated:
      -- the file's proofs then run one after the other
      enableRealizationsForConst cpn
      addDocStringCore cpn "The clone's parameters (EC's `with op … proof *`) and its name."
      -- inside a cloneable theory, what the clone declares takes that theory's section
      -- variables: recorded, as for a declaration written there
      let record (n : Name) (used : Array Expr) : MetaM Unit := do
        if outer.isSome then
          let names ← used.mapM fun v => return (← v.fvarId!.getDecl).userName
          modifyEnv (declVarsExt.addEntry · (n, names.filter (!·.hasMacroScopes)))
      record cpn used
      let params := mkAppN (Lean.mkConst cpn) used
      -- each theory declaration at the clone's types and parameters
      let inst (c : Name) : MetaM Expr := do
        let info ← getConstInfo c
        let mut e := Lean.mkConst c (info.levelParams.map mkLevelParam)
        let mut t := info.type
        repeat
          let .forallE n d b bi := t | break
          let v? ← if bi.isImplicit || bi.isStrictImplicit then
              pure (types.find? n.eraseMacroScopes)
            else if bi.isInstImplicit then
              try pure (some (← synthInstance d)) catch _ => pure none
            else if d.getAppFn.constName? == some pn then pure (some params)
            else pure none
          let some v := v? | break
          unless ← isDefEq d (← inferType v) do break
          e := mkApp e v
          t := b.instantiate1 v
        instantiateMVars e
      let mut insts : Array (Name × Name × Expr) := #[]
      for c in consts do
        let aliasN := Cn ++ c.replacePrefix T' .anonymous
        if (← getEnv).contains aliasN then continue
        let s ← saveState
        let e? ← try
            let e ← inst c
            pure (if e.hasMVar then none else some e)
          catch _ => pure none
        match e? with
        | some e => insts := insts.push (c, aliasN, e)
        | none => s.restore
      -- the theory's declarations in the aliases' types are the clone's aliases
      let mut folds : Array (Expr × Expr) := #[]
      for (c, aliasN, e) in insts do
        let used ← usedVars vars #[e]
        let info ← getConstInfo c
        let r := mkAppN (Lean.mkConst aliasN (info.levelParams.map mkLevelParam)) used
        folds := folds.push (e, r)
      let fold (t : Expr) : MetaM Expr := Meta.transform t (post := fun x => do
        let some f := x.getAppFn.constName? | return .continue
        for (e, r) in folds do
          if e.getAppFn.constName? == some f then
            let k := e.getAppNumArgs
            -- (the arguments up to eta: instances synthesized for the package's types come as
            -- `fun a b => inst a b` and as `inst`)
            if x.getAppNumArgs ≥ k then
              let same := ((x.getAppArgs.extract 0 k).zip e.getAppArgs).all fun (a, b) =>
                a == b || a.eta == b.eta
              if same then
                return .done (mkAppN r (x.getAppArgs.extract k x.getAppNumArgs))
        return .continue)
      -- the lemmas the `module` and `moduletype` commands generate state code: kept as the
      -- theory spells it, as the code inside the theory's definitions is (what `inline` and
      -- `simp` rewrite with must match what they rewrite)
      let generated (c : Name) : Bool := match c with
        | .str _ s => s == "apply_simp" || s == "mk_simp" || s == "mk_destruct" ||
            s == "destruct_mk"
        | _ => false
      let mut pending : Array (Name × Name × Expr × Expr) := #[]
      for (c, aliasN, e) in insts do
        let ty0 ← instantiateMVars (← inferType e)
        pending := pending.push (c, aliasN, e, ← if generated c then pure ty0 else fold ty0)
      let mut progress := true
      while progress && !pending.isEmpty do
        progress := false
        let mut rest := #[]
        for (c, aliasN, e, ty0) in pending do
          unless ty0.getUsedConstants.all (← getEnv).contains do
            rest := rest.push (c, aliasN, e, ty0)
            continue
          progress := true
          let s ← saveState
          try
            let used ← usedVars vars #[e, ty0]
            let lam ← instantiateMVars (← mkLambdaFVars used e)
            let ty ← instantiateMVars (← mkForallFVars used ty0)
            let info ← getConstInfo c
            let lps := info.levelParams
            match info with
            | .thmInfo _ =>
              addDecl (.thmDecl { name := aliasN, levelParams := lps, type := ty, value := lam })
            | _ =>
              addDecl (.defnDecl { name := aliasN, levelParams := lps, type := ty, value := lam,
                                   hints := ReducibilityHints.abbrev, safety := .safe })
              modifyEnv (addNoncomputable · aliasN)
              setReducibilityStatus aliasN .reducible
              enableRealizationsForConst aliasN
            if let some doc ← findDocString? (← getEnv) c then addDocStringCore aliasN doc
            record aliasN used
          catch _ => s.restore
        pending := rest
    -- the clone's module variables at their names
    for (v, p) in info.vars do
      let av := Cn ++ v.replacePrefix T' .anonymous
      unless (← getEnv).contains av do continue
      let kx := C.getId ++ v.replacePrefix T' .anonymous ++ `key_eq
      match outer with
      | some (th, oinfo) =>
        let a := Cn.toString ++ "/"
        let tail := p ++ a
        liftTermElabM (ClonePath.addPrefixKeyTheorem (ns ++ kx) tail)
        liftTermElabM (addSlotInstance av p (some (oinfo.params, a, tail)) (ns ++ kx) none)
        modifyEnv (theoryExt.addEntry · (.var th av tail))
      | none =>
        let m := p ++ Cn.toString
        elabCommand (← `(variable_name_key_theorem $(mkIdent kx) $(quote m)))
        liftTermElabM (addSlotInstance av p none (ns ++ kx) (some m))
    if imp.isSome then
      modifyScope fun sc => { sc with openDecls := .simple Cn [] :: sc.openDecls }

end GaudisCrypt.Theory
