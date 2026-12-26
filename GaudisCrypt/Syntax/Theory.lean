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
    def f (x : in_t) := dout x          -- `dout` is `T.dout params`, `RO.m` is `T.RO.m cloneName`
    end T

    clone T as C with type in_t <- ℕ, type out_t <- Bool, op dout <- …  proof * by …
    clone T as D with in_t <- ℕ, out_t <- Bool, params <- { dout := …, dout_ll := … }

* **The marker and the parameter package.**  `theory_params` marks `T` as a cloneable theory and
  declares the section variable `cloneName : String`, the clone's name.  With `where f₁ : t₁ …`
  it also declares the structure `T.Params` with fields `f₁ : t₁ …` (an ordinary structure: the
  operators and axioms), the section variable `params : T.Params …`, and for every field an
  accessor `T.fᵢ := params.fᵢ` (a reducible definition, or a theorem for a proposition).  The
  types stay section variables of their own (filled by name).
* **Implicit application.**  Inside a cloneable theory, a constant of the theory used bare or
  as the head of an application is applied to its section variables: `f` is
  `@T.f in_t out_t inst params`.  Implicit and instance binders in between are inferred.
  (`@T.f …` is the explicit form.)  So the theory reads as if Lean 4 had Lean 3's `parameter`s.
  Which of a declaration's binders are section variables is recorded when it is declared: the
  section variables in scope there, without its own parameters.  A parameter named like a
  section variable, one in scope or one introduced later, is therefore not taken for it.
* **Module variables.**  `module_var M.x : τ` inside `X.Y.Z` is the slot
  `"X.Y.Z.M.x/" ++ cloneName` (`Syntax/ClonePath.lean`).
* **Clones.**  `clone T as C with x <- v, …` gives the theory's section variables their
  values, any of them by name: a type, the package (`params <- { f := … }`), a variable declared
  later in the theory, a named instance.  `type x <- τ` is `x <- τ`; `op f <- e` and
  `proof * by tac` build the package's value and declare it as `C.params`.  The clone's name is
  set by `clone`: `cloneName := "N.C"`, the clone's full name, or `"N.C/" ++ cloneName` inside a
  cloneable theory.  Unnamed instance variables are found where the clone is made.  A variable
  not given stays open: a binder of the aliases that use it.  The clone makes an alias `C.x`
  for every definition and theorem `T.x` (`T.x` at these values; for a definition also its
  unfolding equation in the clone's names, `C.y = C.x`: `addAliasEqns`) and, for every module
  variable,
  the clone's slot at its full name (an instance of `Lens.IsGlobalVar` at a literal name, or at
  a literal `++ cloneName` inside a cloneable theory).

  `clone include T with … rename "A" as "B"` (EC's): the aliases in the current namespace
  itself, the theory's `A` under the name `B` (`rename` also on a named clone).
  `clone import T as C` opens `C`;
  `clone export T as C` also makes the clone's names names of the current namespace, for who
  opens it (Lean's `export`); a procedure of an exported module `X` is reached as `X.f`, field
  notation (the module type's accessor on `X`).  An operator the clone gives a value
  (`op f <- v`) reads as `v` to `simp` (`C.f.op_eq`); a distribution also to the `auto` tactics
  (the simp set `clone_distr`).

* **Theories inside a theory.**  EC's `abstract theory RP. … end RP.` inside `PRP` is a namespace
  with a `theory_params` of its own, inside the theory's: its operators are its own package, its
  clone name and types the enclosing theory's.  A clone of the outer theory leaves the inner
  package open.
* **A clone of a clone**, or of a theory inside one (EC's `clone F as F2`; `clone PRP as PRPt
  with type D <- τ` then `clone RP as Perm with op dD <- d`, `RP` being `PRPt.RP`): the theory it
  stands for, at what the first clone gave its section variables (read off that clone's aliases)
  and what this one gives; its name, and so its module variables, its own.  Made where the first
  clone's section variables are in scope (they are found by name, instances by search).
* **Printing.**  Inside the theory, a theory constant prints without the variables implicit
  application supplies (`f x`); outside, a theory constant at a clone's name or package prints as
  the clone's alias (`H.Lazy.LRO.m`, nested clones too).  What is printed reads back to the same
  term, which the `module` command relies on.

`moduletype`, `module`, `module_subtype` work inside such theories: a declaration takes the
clone name or the package where it mentions a constant that takes it
(`Syntax/ModuleSyntax.lean`), so a module type that mentions none is the same in every clone at
the same types, as EC's are, structurally.

Not yet: a clone that gives some operators of the package and leaves the others open.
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

/-- The clone (its key) an argument of a theory constant names: its package `C.params …`, or its
name, the literal `"N.C"` or `ClonePath.sub "N.C/" c` (a clone made inside a cloneable
theory). -/
def cloneOfArg? (env : Environment) (a : Lean.Expr) : Option Name :=
  match a with
  | .lit (.strVal s) => some (cloneKey s)
  | _ =>
    match a.getAppFn.constName? with
    | some ``ClonePath.sub =>
      if a.getAppNumArgs != 2 then none else
      match a.getAppArgs[0]! with
      | .lit (.strVal s) => if s.endsWith "/" then some (cloneKey (s.dropEnd 1).toString) else none
      | _ => none
    | some pc => (cloneExt.getState env).params.find? pc
    | none => none

/-- `e`, a theory constant applied to what a clone `C` gives its section variables (a theory
marked by `theory_params`), folded to the clone's alias `C.x …`; again for the clone of a clone.
The clone is read off an argument: its name or its package. -/
partial def foldAlias? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some c := e.getAppFn.constName? | return none
  let env ← getEnv
  let args := e.getAppArgs
  for i in [0:args.size] do
    let some key := cloneOfArg? env args[i]! | continue
    let some ci := (cloneExt.getState env).clones.find? key | continue
    let some al := ci.aliases.find? c | continue
    let some ai := env.find? al | continue
    let some v := ai.value? | continue
    -- the alias's own binders (the section variables where the clone was made), by unification
    let rec lams : Lean.Expr → Nat
      | .lam _ _ b _ => lams b + 1
      | _ => 0
    let nl := lams v
    -- how many of the constant's arguments the alias gives is not read off its value (the alias
    -- of an alias has the theory's declaration there, `flattenAlias`): the first number that fits
    for k in [i + 1 : args.size + 1] do
      let st ← saveState
      let aE ← mkConstWithFreshMVarLevels al
      let (xs, _, _) ← forallMetaBoundedTelescope (← inferType aE) nl
      let pre := mkAppN e.getAppFn (args.extract 0 k)
      if ← withReducible (isDefEq (mkAppN aE xs) pre) then
        let r ← instantiateMVars (mkAppN (mkAppN aE xs) (args.extract k args.size))
        unless r.hasMVar do return some ((← foldAlias? r).getD r)
      st.restore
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
    -- the clone's name: a section variable, which `clone` sets (a theory inside a theory, EC's
    -- `abstract theory RP. … end RP.` inside `PRP`: the enclosing theory's)
    unless (theoryOf? (← getEnv) ns).isSome do
      elabCommand (← `(variable ($(mkIdent cloneNameVar) : String)))
    -- the package: an ordinary structure of the operators and axioms, and the section variable
    -- `params : @Params a b …` at the section variables the structure took (its instances found
    -- again)
    let mut pn := Name.anonymous
    unless fs.isEmpty do
      let P := mkIdent `Params
      elabCommand (← `($[$doc?]? structure $P:ident where
        $[$[$ds]? $fs:ident : $ts]*))
      pn := ns ++ `Params
      let info ← getConstInfo pn
      let argIds : Array Term ← liftTermElabM <| forallTelescope info.type fun xs _ =>
        xs.mapM fun x => do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then `(_) else pure ⟨mkIdent d.userName⟩
      elabCommand (← `(variable ($(mkIdent paramsVar) : @$P $argIds*)))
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
    -- (`cloneName` the section variable)
    let p := full.toString ++ "/"
    -- (named `key_eq` as `global_var`'s: the framework takes a constant with one for a
    -- variable; here it states the slot's key for every clone name,
    -- `∀ c, P + 0x110000 ^ L * encode c = encode ("<full name>/" ++ c)`)
    let kx := mkIdent (x.getId ++ `key_eq)
    liftTermElabM (ClonePath.addPrefixKeyTheorem (full ++ `key_eq) p)
    let P := Syntax.mkNumLit (toString (VariableName.encode p))
    let L := Syntax.mkNumLit (toString p.toList.length)
    let cn := mkIdent cloneNameVar
    let v ← `(@VariableName.mk ($(quote p) ++ $cn) $T _
      ($P:num + (Nat.pow 1114112 $L:num) * VariableName.encode $cn) ($kx $cn))
    elabCommand (← `($[$doc?]? noncomputable def $x : Lens $T VariableAssignment := varLens $v))
    elabCommand (← `(instance : Lens.IsGlobalVar ($x : Lens $T VariableAssignment) $v :=
      ⟨rfl, HEq.rfl⟩))
    modifyEnv (theoryExt.addEntry · (.var th full p))

/-! ## Cloning a cloneable theory -/

-- Check concatenation on character lists too. Inside a theory the final suffix is
-- symbolic, so only the literal prefix can be combined.
private theorem joinClosed (a b : List Char) (t : String) (h : t = String.ofList b) :
    String.ofList a ++ t = String.ofList (a ++ b) := by
  rw [h, String.ofList_append]

private theorem joinOpen (a b : List Char) (t c : String) (h : t = String.ofList b ++ c) :
    String.ofList a ++ t = String.ofList (a ++ b) ++ c := by
  rw [h, String.ofList_append, String.append_assoc]

/-- Normalize the literal parts of a clone path. The final suffix, when present,
    is the enclosing theory's clone-name variable. -/
private def joinPath? (e : Expr) (suffix : Option Expr) : Option (List Char × Expr) := do
  let refl (v : Expr) := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``String) v
  if let .lit (.strVal s) := e then
    guard suffix.isNone
    return (s.toList, refl e)
  guard (e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``ClonePath.sub 2)
  let .app (.app _ (.lit (.strVal a))) t := e | none
  if suffix == some t then return (a.toList, refl e)
  let (b, h) ← joinPath? t suffix
  let xs := toExpr a.toList
  let ys := toExpr b
  let pf := match suffix with
    | none => mkApp4 (Lean.mkConst ``joinClosed) xs ys t h
    | some c => mkApp5 (Lean.mkConst ``joinOpen) xs ys t c h
  return (a.toList ++ b, pf)

/-- The instance `Lens.IsGlobalVar` of a clone's module variable `av` (an alias of the
theory's, whose slot is named `p ++ cloneName`) at the clone's name: the literal `m` (key
theorem `kx`), at top level; inside a cloneable theory, the name `tail ++ cloneName` (that
theory's clone name) with `tail = p ++ a` one literal (key theorem `kx` for `tail`). -/
def addSlotInstance (av : Name) (p : String) (nested : Option (String × String))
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
      | some (a, tail), _ =>
        let some pc ← xs.findM? fun x => do
            return (← x.fvarId!.getDecl).userName == cloneNameVar
          | throwError "clone: {av} does not take the enclosing theory's clone name"
        let name ← mkAppM ``HAppend.hAppend #[mkStrLit tail, pc]
        let pow := mkApp2 (Lean.mkConst ``Nat.pow) (mkNatLit 1114112)
          (mkNatLit tail.toList.length)
        let key ← mkAppM ``HAdd.hAdd #[mkNatLit (VariableName.encode tail),
          ← mkAppM ``HMul.hMul #[pow, mkApp (Lean.mkConst ``VariableName.encode) pc]]
        let hk := mkApp (Lean.mkConst kx) pc
        let v' := mkAppN (Lean.mkConst ``VariableName.mk) #[name, T, i, key, hk]
        if let some (_, h) := joinPath? n (some pc) then
          pure (v', h, n)
        else
          -- Keep the general proof for expressions outside the literal path syntax.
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
        let h ← match joinPath? n none with
          | some (_, h) => pure h
          | none => mkDecideProof (← mkEq n (mkStrLit m))
        pure (v', h, n)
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

/-- An operator of the package (the structure `pn`) at a clone's package,
`Params.f (C.params …)`: the value the clone gave it. -/
def opValue (pn : Name) (b : Lean.Expr) : MetaM Lean.Expr := do
  let .const pf _ := b.getAppFn | return b
  let some pi ← getProjectionFnInfo? pf | return b
  unless !pn.isAnonymous && pi.ctorName.getPrefix == pn do return b
  let args := b.getAppArgs
  unless pi.numParams < args.size do return b
  let some pkg ← unfoldDefinition? args[pi.numParams]! | return b
  let some b' ← unfoldDefinition? (mkAppN b.getAppFn (args.set! pi.numParams pkg)) | return b
  whnfCore b'

/-- The unfolding equations of the alias `al := fun used => c args` (`e` is `c args`) of a
definition `c`: `al used ys = b`, with `b` the body of `c` at `args` in the clone's names
(`fold`), an operator of the package at the value the clone gave it.  As EC unfolds a cloned
operator: `rewrite /Z.y` gives `Z.x`, not the theory's `X.y`.  Named as Lean's own (`eq_1`,
`eq_def`): `rw [Z.y]` and `unfold Z.y` use them.  For an operator also the simp lemma
`Z.f.op_eq : X.f … Z.params = v`: `simp` reads the clone's operator as its value (and the
`auto` tactics a distribution, by the set `clone_distr`).  (`simp only [Z.y]` does not: `simp`
unfolds a definition that is not recursive by its value first, to the theory's `X.y`.) -/
def addAliasEqns (pn al c : Name) (e : Lean.Expr) (used : Array Lean.Expr)
    (fold : Lean.Expr → MetaM Lean.Expr) : MetaM Unit := do
  let some (.defnInfo ci) := (← getEnv).find? c | return
  let lvls := ci.levelParams.map mkLevelParam
  let args := e.getAppArgs
  let add (ys : Array Lean.Expr) (b : Lean.Expr) : MetaM Unit := do
    let b₀ ← fold b
    let b ← opValue pn b₀
    let lhs := mkAppN (mkAppN (Lean.mkConst al lvls) used) ys
    unless ← isDefEq lhs b do return
    let ty ← instantiateMVars (← mkForallFVars (used ++ ys) (← mkEq lhs b))
    let pf ← instantiateMVars (← mkLambdaFVars (used ++ ys) (← mkEqRefl lhs))
    for sfx in ["eq_1", "eq_def"] do
      addDecl (.thmDecl { name := .str al sfx, levelParams := ci.levelParams, type := ty,
                          value := pf })
    -- an operator: EC's `op f <- v` is a substitution, the clone's `f` *is* `v`.  Here the
    -- theory's code at the clone has the theory's accessor at the clone's package, which `simp`
    -- does not open by itself: a simp lemma for it, `T.f … C.params = v`
    -- (a value that is a function, `op dout _ <- sampleto`: stated at its arguments,
    -- `T.dout … C.params x = sampleto`, which is how `simp` finds it at a use `dout x`)
    if b != b₀ then
      lambdaTelescope b fun zs body => do
        let lhs' := mkAppN (mkAppN e ys) zs
        let ty ← instantiateMVars (← mkForallFVars (used ++ ys ++ zs) (← mkEq lhs' body))
        let pf ← instantiateMVars (← mkLambdaFVars (used ++ ys ++ zs) (← mkEqRefl lhs'))
        let name := Name.str al "op_eq"
        addDecl (.thmDecl { name, levelParams := ci.levelParams, type := ty, value := pf })
        addSimpTheorem simpExtension name (post := true) (inv := false) AttributeKind.global
          (eval_prio default)
        -- … a distribution also in the set the `auto` tactics rewrite with (`clone_distr`),
        -- which know the value lossless, not the clone's name for it
        if (← whnfR (← inferType body)).isAppOf ``SubProbability then
          if let some ext ← getSimpExtension? `clone_distr then
            addSimpTheorem ext name (post := true) (inv := false) AttributeKind.global
              (eval_prio default)
  -- the body of `c` at `args`: its own unfolding equation's where it has one (`c` an alias, of
  -- a clone made inside the theory: the body in that clone's names), else its value
  -- (`skipRealize`: `c.eq_def` is a reserved name, and the lookup of a reserved name that is not
  -- declared waits for every proof of the file still being checked; an equation a clone
  -- declared is a constant, found without that)
  match (← getEnv).find? (.str c "eq_def") (skipRealize := true) with
  | some ei =>
    if ei.levelParams != ci.levelParams then return
    forallTelescope (← instantiateForall ei.type args) fun ys t => do
      let some (_, _, rhs) := t.eq? | return
      add ys rhs
  | none => lambdaTelescope (ci.value.beta args) fun ys b => add ys b

/-- The section variables `vars` that an alias built from `es` takes: those that occur, those
their types mention, and the section's instances about what is taken — an instance variable
whose type mentions a variable that is no instance (`[Inhabited pkey]`, a host's
`[CyclicGroup.Params group exp]`: where the alias is used alone it is what determines the types),
all of what it mentions being taken.  Not an instance that is only about other instances
(`[BlockSponge.Params]`, a class over `[SLCommon.Params]`): an alias would take it unused, and a
theory constant at the clone's values would then no longer be read back as the alias. -/
def usedSectionVars (vars : Array Lean.Expr) (es : Array Lean.Expr) :
    MetaM (Array Lean.Expr) := do
  let mut s : CollectFVars.State := {}
  for e in es do s := collectFVars s (← instantiateMVars e)
  let mut changed := true
  while changed do
    changed := false
    for v in vars do
      if s.fvarSet.contains v.fvarId! then
        let s' := collectFVars s (← instantiateMVars (← inferType v))
        if s'.fvarSet.size != s.fvarSet.size then
          s := s'
          changed := true
    for v in vars do
      if s.fvarSet.contains v.fvarId! then continue
      let d ← v.fvarId!.getDecl
      unless d.binderInfo.isInstImplicit do continue
      let ts := (collectFVars {} (← instantiateMVars d.type)).fvarIds
      let aboutPlain ← ts.anyM fun f => do
        return !(← f.getDecl).binderInfo.isInstImplicit
      if aboutPlain && ts.all (s.fvarSet.contains ·) then
        s := { s with fvarSet := s.fvarSet.insert v.fvarId!, fvarIds := s.fvarIds.push v.fvarId! }
        changed := true
  return vars.filter fun v => s.fvarSet.contains v.fvarId!

/-- `e`, an application of a clone's alias, at the declaration the alias stands for, through
nested clones: `B.C.x args` is `T.x …`.  The value of the alias a clone of `B` makes for
`B.C.x`: every alias is then one step from the theory's declaration (the tactics that open a
module type's accessor under an alias look one step). -/
partial def flattenAlias (e : Lean.Expr) : MetaM Lean.Expr := do
  let some c := e.getAppFn.constName? | return e
  unless isCloneAlias (← getEnv) c do return e
  match ← unfoldDefinition? e with
  | some e' => flattenAlias e'.headBeta
  | none => return e

/-- `x <- v` in a `clone`: the theory's section variable `x` at `v`.  Any named section
variable: a type (`type x <- τ` is this), the package (`params <- { f := … }`, what `op …` and
`proof *` build), the module of a `declare module`, a named instance. -/
syntax (name := cloneVar) ident " <- " withPosition(term) : cloneSubst

/-- What a clone gives the theory's section variables. -/
structure CloneVars where
  /-- The values, by name: given, or left open. -/
  vals : NameMap Lean.Expr := {}
  /-- `x <- v`, elaborated when the first declaration takes `x`, at its type there. -/
  pending : NameMap Term := {}
  /-- The variables left open, in the order met: the name (none: an instance), the
  metavariable that stands for it until it is a local, the binder. -/
  opens : Array (Option Name × Lean.Expr × BinderInfo) := #[]
  /-- The open variables are locals: no further one. -/
  frozen : Bool := false
  /-- The first error of a `v`. -/
  error : Option Exception := none

/-- The value of the section variable `n`, of type `d`: given, or left open. -/
def CloneVars.value (r : IO.Ref CloneVars) (n : Name) (d : Lean.Expr) (bi : BinderInfo) :
    TermElabM Lean.Expr := do
  let s ← r.get
  if let some v := s.vals.find? n then return ← instantiateMVars v
  if let some stx := s.pending.find? n then
    try
      let v ← elabTermEnsuringType stx d
      synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      r.modify fun s => { s with vals := s.vals.insert n v }
      return v
    catch ex =>
      r.modify fun s => { s with error := s.error <|> some ex }
      throw ex
  if s.frozen then throwError "clone: the section variable {n} is met late"
  let m ← mkFreshExprMVar d .syntheticOpaque n
  r.modify fun s => { s with vals := s.vals.insert n m, opens := s.opens.push (some n, m, bi) }
  return m

/-- An instance of `d`: found here, or left open. -/
def CloneVars.inst (r : IO.Ref CloneVars) (d : Lean.Expr) : TermElabM (Option Lean.Expr) := do
  let d ← instantiateMVars d
  for (n?, m, _) in (← r.get).opens do
    if n?.isNone && (← instantiateMVars (← inferType m)) == d then
      return some (← instantiateMVars m)
  try return some (← synthInstance d)
  catch _ =>
    if (← r.get).frozen then return none
    let m ← mkFreshExprMVar d .syntheticOpaque
    r.modify fun s => { s with opens := s.opens.push (none, m, .instImplicit) }
    return some m

/-- `e : t` at what the clone gives its leading binders: a section variable (`recorded`, the
declaration's) at its value, an instance binder at an instance. -/
def CloneVars.apply (r : IO.Ref CloneVars) (e t : Lean.Expr) (recorded : Array Name) :
    TermElabM Lean.Expr := do
  let mut e := e
  let mut t := t
  repeat
    let .forallE n d b bi := t | break
    let n := n.eraseMacroScopes
    let isVar := recorded.contains n
    let s ← r.get
    let v? ← if bi.isInstImplicit && !(isVar && (s.vals.contains n || s.pending.contains n)) then
        CloneVars.inst r d
      else if isVar then some <$> CloneVars.value r n d bi
      else pure none
    let some v := v? | break
    unless ← isDefEq d (← inferType v) do break
    e := mkApp e v
    t := b.instantiate1 v
  instantiateMVars e

/-- The variables left open, as locals (the metavariables that stood for them assigned). -/
partial def CloneVars.withOpens {α} (r : IO.Ref CloneVars) (k : Array Lean.Expr → TermElabM α)
    (i : Nat := 0) (xs : Array Lean.Expr := #[]) : TermElabM α := do
  let s ← r.get
  if h : i < s.opens.size then
    let (n?, m, bi) := s.opens[i]
    let ty ← instantiateMVars (← inferType m)
    let n ← match n? with
      | some n => pure n
      | none => mkFreshUserName `inst
    withLocalDecl n bi ty fun x => do
      m.mvarId!.assign x
      CloneVars.withOpens r k (i + 1) (xs.push x)
  else
    r.modify fun s => { s with frozen := true }
    k xs

/-- EC's `clone include T with … rename …`: the clone's declarations in the current namespace
itself (`foo`, and `N.foo` from outside), not in a namespace of their own. -/
syntax (name := cloneIncludeCmd) "clone " &"include " ident
  (" with " sepBy1(cloneSubst, ", "))? (" rename " (ppSpace cloneRename)+)?
  (&"proof" "*" ppSpace Lean.Parser.Term.byTactic)? : command

open Clone in
/-- The `clone` command: `T` cloned as the namespace `C?` (opened if `imp`; if `exp`, its names
are names of the current namespace too, EC's `clone export`), or, with no `C?`, included in the
current namespace; `renames`: `("A", "B")` of `rename "A" as "B"`. -/
def elabClone (T : Ident) (C? : Option Ident) (imp : Bool) (substs : Array (TSyntax `cloneSubst))
    (renames : Array (String × String)) (tac? : Option (TSyntax ``Lean.Parser.Term.byTactic))
    (exp : Bool := false) : CommandElabM Unit := do
    let env ← getEnv
    -- `T`: a cloneable theory, or a clone `K` or a namespace inside one (EC's clone of a clone,
    -- `clone F as F2`; of a theory inside a clone, `clone PRP as PRPt` then `clone RP as Perm`).
    -- The latter is the theory it stands for (`B`), at what `K` gave it (`src?`: `K`'s key)
    let cst := cloneExt.getState env
    let srcOf (n : Name) : Option (Name × Name) := Id.run do
      let mut p := n
      while !p.isAnonymous do
        if let some ci := cst.clones.find? (cloneKey p.toString) then
          return some (cloneKey p.toString, ci.theory ++ n.replacePrefix p .anonymous)
        p := p.getPrefix
      return none
    let cands ← resolveNamespace T
    let some T' := (cands.find? fun n =>
        (theoryExt.getState env).contains n || (srcOf n).isSome) <|> cands.head?
      | throwErrorAt T "clone: unknown theory {T}"
    let src? : Option Name := if (theoryExt.getState env).contains T' then none
      else (srcOf T').map (·.1)
    let B : Name := match src? with
      | some _ => ((srcOf T').map (·.2)).getD T'
      | none => T'
    let some (th, info) := theoryOf? env B
      | throwErrorAt T "clone: {T'} is not a cloneable theory (`theory_params` marks one)"
    unless src?.isSome || th == B do
      throwErrorAt T "clone: {T'} is not a cloneable theory (`theory_params` marks one)"
    -- (a namespace inside a theory that is no theory itself has no package of its own)
    let info := if th == B then info else { info with params := .anonymous }
    let tys : Array (Name × Term) := substs.filterMap fun s =>
      if s.raw.isOfKind ``cloneType then
        some (s.raw[1].getId.eraseMacroScopes, ⟨s.raw[3]⟩) else none
    let ops : Array (Ident × Term) := substs.filterMap fun s =>
      if s.raw.isOfKind ``cloneOp then some (⟨s.raw[1]⟩, ⟨s.raw[3]⟩) else none
    let given : Array (Ident × Term) := substs.filterMap fun s =>
      if s.raw.isOfKind ``cloneVar then some (⟨s.raw[0]⟩, ⟨s.raw[2]⟩) else none
    let pn := info.params
    for (x, _) in given do
      let n := x.getId.eraseMacroScopes
      if n == cloneNameVar then throwErrorAt x "clone: the clone's name is set by `clone`"
      if n == paramsVar && (!ops.isEmpty || tac?.isSome) then
        throwErrorAt x "clone: the package (`params <- …`) or its fields (`op …`, `proof *`)"
    let ns ← getCurrNamespace
    -- the namespace of the aliases, and the clone's name: the namespace's, or, for a clone
    -- included in the current namespace, that namespace's with the theory's
    let Cn := match C? with
      | some C => ns ++ C.getId
      | none => ns
    let cname : String := match C? with
      | some _ => Cn.toString
      | none => ns.toString ++ ":" ++ B.toString
    let key := cloneKey cname
    -- the clone's name for the theory's `c` (EC's `rename`: by the first component of its name
    -- in the theory)
    let aliasOf (c : Name) : Name :=
      let n := c.replacePrefix B .anonymous
      let n' := match n.components with
        | h :: t =>
          match renames.find? (·.1 == h.toString) with
          | some (_, b) => t.foldl (· ++ ·) (Name.mkSimple b)
          | none => n
        | [] => n
      Cn ++ n'
    -- inside a cloneable theory, the clone's name extends the theory's
    let outer := theoryOf? env ns
    let cloneNameStx : Term ← match outer with
      | some _ => `(ClonePath.sub $(quote (cname ++ "/")) $(mkIdent cloneNameVar))
      | none => `($(quote cname))
    modifyEnv (cloneExt.addEntry · (.clone key B))
    let keep (n : Name) : Bool :=
      B.isPrefixOf n && n != B && (pn.isAnonymous || !pn.isPrefixOf n) && !skip env n &&
        -- instances and slot keys: the clone makes its own (its variables' slots)
        !isInstanceCore env n && !isSlotKey n
    -- The theory's declarations.  Those of imported modules from the modules' tables: the
    -- environment's own table of constants (`env.constants`) waits for every proof of this file
    -- still being checked, so a clone after long proofs held up everything after it (Gconcl_list:
    -- five minutes, with `addAliasEqns`' lookup).  Only for a theory with declarations in this
    -- file is that table read.
    let mut found : Array Name := #[]
    for md in env.header.moduleData do
      for n in md.constNames do
        if keep n then found := found.push n
    let here := (theoryExt.getEntries env).any (fun
        | .theory ns .. => B.isPrefixOf ns
        | .var ns .. => B.isPrefixOf ns) ||
      (declVarsExt.getEntries env).any fun (c, _) => B.isPrefixOf c
    if here then
      found := env.constants.map₂.foldl (init := found) fun acc n _ =>
        if keep n then acc.push n else acc
    let consts := found.qsort Name.lt
    runTermElabM fun vars => do
      -- what the clone gives the theory's section variables, by name: the types and the clone's
      -- name now; a `x <- v` when a declaration takes `x`; the package below
      let types ← tys.foldlM (init := ({} : NameMap Expr)) fun m (n, τ) => do
        return m.insert n (← instantiateMVars (← elabType τ))
      let cnE ← elabTermEnsuringType cloneNameStx (Lean.mkConst ``String)
      synthesizeSyntheticMVarsNoPostponing
      let r ← IO.mkRef ({
        vals := types.insert cloneNameVar (← instantiateMVars cnE)
        pending := given.foldl (init := {}) fun m (x, v) => m.insert x.getId.eraseMacroScopes v
        : CloneVars })
      -- a clone of the clone `K`: what `K` gave the theory's section variables, read off its
      -- aliases (`K.x := fun sec opens => T.x vals`: `vals`, by the names of `T.x`'s binders).
      -- `sec`, the section variables of where `K` was made, are those in scope here, by name
      -- (instances: found); `opens`, what `K` left open, is left open or given here.
      if let some kkey := src? then
        let kci := (cst.clones.find? kkey).getD { theory := .anonymous }
        let mut kv : NameMap Expr := {}
        let mut failed : Option Name := none
        for (c, a) in kci.aliases do
          unless T'.isPrefixOf a && !isCloneAlias env c do continue
          let some recorded := declVars? env c | continue
          let some (.defnInfo ai) := env.find? a | continue
          unless ai.levelParams.isEmpty do continue
          let nsec := (cst.sec.find? a).getD 0
          let mut xs : Array Expr := #[]
          let mut body := ai.value
          let mut holes : Array MVarId := #[]
          let mut ok := true
          while ok do
            let .lam n d b bi := body | break
            let d := d.instantiateRev xs
            let n := n.eraseMacroScopes
            let s ← r.get
            let x? : Option Expr ←
              if xs.size < nsec then
                if bi.isInstImplicit then
                  try some <$> synthInstance d catch _ => pure none
                else vars.findSomeM? fun x => do
                  let ld ← x.fvarId!.getDecl
                  if ld.userName.eraseMacroScopes == n && (← isDefEq ld.type d) then
                    return some x
                  else return none
              else if !bi.isInstImplicit && (s.vals.contains n || s.pending.contains n) then
                some <$> CloneVars.value r n d bi
              else
                let m ← mkFreshExprMVar d
                holes := holes.push m.mvarId!
                pure (some m)
            match x? with
            | some x => xs := xs.push x; body := b
            | none => ok := false
          unless ok do failed := failed <|> some a; continue
          let app := (body.instantiateRev xs).headBeta
          unless app.getAppFn.constName? == some c do continue
          let args := app.getAppArgs
          let mut t := (← getConstInfo c).type
          for i in [0:args.size] do
            let .forallE n _ b bi := t | break
            let n := n.eraseMacroScopes
            t := b
            if recorded.contains n then
              let s ← r.get
              unless n == cloneNameVar || s.vals.contains n || s.pending.contains n ||
                  kv.contains n do
                let val ← instantiateMVars args[i]!
                unless (val.findMVar? holes.contains).isSome do kv := kv.insert n val
            else unless bi.isInstImplicit do break
        if let some a := failed then
          if kv.isEmpty then
            throwErrorAt T "clone: {a} takes section variables that are not in scope here \
              (the clone {T} is cloned where its section variables are)"
        if kv.contains paramsVar && (!ops.isEmpty || tac?.isSome) then
          throwErrorAt T "clone: {T} has its operators already"
        let vals := kv.foldl (init := (← r.get).vals) fun m n v =>
          if m.contains n then m else m.insert n v
        r.modify fun s => { s with vals }
      -- a theory declaration at these: its leading binders that are section variables (its
      -- record), by name; its instance binders, found here
      let inst (c : Name) : TermElabM Expr := do
        let ci ← getConstInfo c
        CloneVars.apply r (Lean.mkConst c (ci.levelParams.map mkLevelParam)) ci.type
          ((declVars? (← getEnv) c).getD info.secVars)
      -- the package from `op … proof *`: its type now, its value (`C.params`) below
      let mut pkg? : Option Expr := none
      if !pn.isAnonymous && !(← r.get).pending.contains paramsVar &&
          (!ops.isEmpty || tac?.isSome) then
        let pInfo ← getConstInfo pn
        let pTy ← CloneVars.apply r (Lean.mkConst pn (pInfo.levelParams.map fun _ => Level.one))
          pInfo.type info.secVars
        unless (← whnf (← inferType pTy)).isSort do
          throwErrorAt T "clone: no instance for the package{indentExpr pTy}"
        let ph ← mkFreshExprMVar pTy .syntheticOpaque
        r.modify fun s => { s with vals := s.vals.insert paramsVar ph }
        pkg? := some ph
      -- a first pass over the declarations: the variables they take that the clone does not
      -- give stay open
      for c in consts do
        try discard <| inst c catch _ => pure ()
      if let some ex := (← r.get).error then throw ex
      for (x, _) in given do
        unless (← r.get).vals.contains x.getId.eraseMacroScopes do
          throwErrorAt x "clone: no declaration of {B} takes a section variable {x}"
      CloneVars.withOpens r fun opens => do
      -- the variables an alias takes: the section's here, then the open ones in the order the
      -- declaration takes them
      let usedOf (es : Array Expr) : MetaM (Array Expr) := do
        let mut s : CollectFVars.State := {}
        for e in es do s := collectFVars s (← instantiateMVars e)
        -- (the open ones that occur, and those their types mention)
        let mut os : Array Expr := #[]
        for o in opens.reverse do
          if s.fvarSet.contains o.fvarId! then
            os := os.push o
            s := collectFVars s (← instantiateMVars (← inferType o))
        let args := (← instantiateMVars es[0]!).getAppArgs
        let pos (x : Expr) : Nat := (args.findIdx? (· == x)).getD args.size
        let sec ← usedSectionVars vars (es ++ (← os.mapM (inferType ·)))
        return sec ++ os.reverse.insertionSort fun a b => pos a < pos b
      -- inside a cloneable theory, what the clone declares takes that theory's section
      -- variables: recorded, as for a declaration written there
      let record (n : Name) (used : Array Expr) : MetaM Unit := do
        if outer.isSome then
          let names ← (used.filter vars.contains).mapM fun v =>
            return (← v.fvarId!.getDecl).userName
          modifyEnv (declVarsExt.addEntry · (n, names.filter (!·.hasMacroScopes)))
      -- `C.params`
      if let some ph := pkg? then
        let pTy ← instantiateMVars (← inferType ph)
        let fields := getStructureFieldsFlattened env pn (includeSubobjectFields := false)
        let mut vals : Array Term := #[]
        for f in fields do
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
        let used ← usedOf #[pv]
        let lam ← instantiateMVars (← mkLambdaFVars used pv)
        let cpn := match C? with
          | some _ => Cn ++ `params
          | none => Cn ++ Name.mkSimple (B.getString! ++ "_params")
        addDecl (.defnDecl { name := cpn, levelParams := [], type := ← inferType lam, value := lam,
                             hints := ReducibilityHints.abbrev, safety := .safe })
        modifyEnv (addNoncomputable · cpn)
        setReducibilityStatus cpn .reducible
        -- without this `simp` cannot make `C.params.congr_simp` (the package of a clone that
        -- takes hypotheses), and each failed lookup of it waits for every proof still being
        -- elaborated: the file's proofs then run one after the other
        enableRealizationsForConst cpn
        addDocStringCore cpn "The clone's parameters (EC's `with op … proof *`)."
        record cpn used
        modifyEnv (cloneExt.addEntry · (.params cpn key))
        ph.mvarId!.assign (mkAppN (Lean.mkConst cpn) used)
      let mut insts : Array (Name × Name × Expr) := #[]
      for c in consts do
        let aliasN := aliasOf c
        if (← getEnv).contains aliasN then continue
        let s ← saveState
        let e? ← try
            let e ← inst c
            pure (if e.hasMVar then none else some e)
          catch _ => pure none
        match e? with
        | some e => insts := insts.push (c, aliasN, e)
        | none => s.restore
      -- Rewrite theory declarations in alias types to the clone's aliases.
      -- Each declaration occurs once and instantiation keeps its head constant,
      -- so each application needs just one lookup before comparing arguments.
      let mut folds : Std.HashMap Name (Expr × Expr) := {}
      for (c, aliasN, e) in insts do
        let used ← usedOf #[e]
        let info ← getConstInfo c
        let r := mkAppN (Lean.mkConst aliasN (info.levelParams.map mkLevelParam)) used
        folds := folds.insert c (e, r)
      let fold (t : Expr) : MetaM Expr := Meta.transform t (post := fun x => do
        let some f := x.getAppFn.constName? | return .continue
        if let some (e, r) := folds[f]? then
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
      let mut eqns : Array (Name × Name × Expr × Array Expr) := #[]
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
            let used ← usedOf #[e, ty0]
            let lam ← instantiateMVars (← mkLambdaFVars used (← flattenAlias e))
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
              eqns := eqns.push (aliasN, c, e, used)
            if let some doc ← findDocString? (← getEnv) c then addDocStringCore aliasN doc
            record aliasN used
            modifyEnv (cloneExt.addEntry · (.alias key c aliasN
              (used.takeWhile vars.contains).size))
          catch _ => s.restore
        pending := rest
      -- the definitions' unfolding equations, once every alias they may mention is declared
      -- (one that does not check is left out)
      for (aliasN, c, e, used) in eqns do
        let s ← saveState
        try addAliasEqns pn aliasN c e used fold catch _ => s.restore
    -- the clone's module variables at their names
    for (v, p) in varsUnder env B do
      let av := aliasOf v
      unless (← getEnv).contains av do continue
      let kx := av.replacePrefix ns .anonymous ++ `key_eq
      match outer with
      | some (th, _) =>
        let a := cname ++ "/"
        let tail := p ++ a
        liftTermElabM (ClonePath.addPrefixKeyTheorem (ns ++ kx) tail)
        liftTermElabM (addSlotInstance av p (some (a, tail)) (ns ++ kx) none)
        modifyEnv (theoryExt.addEntry · (.var th av tail))
      | none =>
        let m := p ++ cname
        elabCommand (← `(variable_name_key_theorem $(mkIdent kx) $(quote m)))
        liftTermElabM (addSlotInstance av p none (ns ++ kx) (some m))
    if (imp || exp) && C?.isSome then
      modifyScope fun sc => { sc with openDecls := .simple Cn [] :: sc.openDecls }
    -- `clone export`: the clone's names are names of the enclosing theory too, for who opens it
    -- (EC's `export C`).  Lean's `export`: `ns.x` is a name of `ns.C.x`
    -- Not a procedure of an exported module: `X.f` is then Lean's field notation on the module
    -- `X`, the module type's accessor on it (`T.f X`), which is how a functor's code and a lemma
    -- about `P.f` at `P := X` spell that procedure.  (The constant itself is `C.X.f`.  The two
    -- are equal by a lemma, not by unfolding: one spelling in the files that open the namespace.)
    if exp && C?.isSome then
      if let some ci := (cloneExt.getState (← getEnv)).clones.find? key then
        let byField : NameSet ← liftTermElabM do
          let env ← getEnv
          let mut acc : NameSet := {}
          for (_, a) in ci.aliases do
            let .str p f := a | continue
            unless Cn.isPrefixOf a && isCloneAlias env p do continue
            let some pinfo := env.find? p | continue
            let isProc ← forallTelescope pinfo.type fun _ t => do
              let t ← instantiateMVars t
              let some T := t.getAppFn.constName? | return false
              return !t.isSort &&
                (env.contains (.str T f) || env.contains (.str (cloneBase env T) f))
            if isProc then acc := acc.insert a
          return acc
        modifyEnv fun env => ci.aliases.foldl (init := env) fun env _ a =>
          if Cn.isPrefixOf a && !byField.contains a then addAlias env (a.replacePrefix Cn ns) a
          else env

/-- `("A", "B")` of each `rename "A" as "B"`. -/
def renamesOf (rs : Option (Array (TSyntax ``cloneRename))) : Array (String × String) :=
  (rs.getD #[]).filterMap fun r =>
    match r.raw[1].isStrLit?, r.raw[3].isStrLit? with
    | some a, some b => some (a, b)
    | _, _ => none

elab_rules : command
  | `(cloneCmd| clone $T:ident as $C:ident $[with $substs,*]? $[rename $rs*]?
        $[proof * $tac?]?) =>
    elabClone T (some C) false ((substs.map (·.getElems)).getD #[]) (renamesOf rs) tac?
  | `(cloneCmd| clone import $T:ident as $C:ident $[with $substs,*]? $[rename $rs*]?
        $[proof * $tac?]?) =>
    elabClone T (some C) true ((substs.map (·.getElems)).getD #[]) (renamesOf rs) tac?
  | `(cloneCmd| clone export $T:ident as $C:ident $[with $substs,*]? $[rename $rs*]?
        $[proof * $tac?]?) =>
    elabClone T (some C) false ((substs.map (·.getElems)).getD #[]) (renamesOf rs) tac?
      (exp := true)
  | `(cloneIncludeCmd| clone include $T:ident $[with $substs,*]? $[rename $rs*]?
        $[proof * $tac?]?) =>
    elabClone T none false ((substs.map (·.getElems)).getD #[]) (renamesOf rs) tac?

end GaudisCrypt.Theory
