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
  as the head of an application is applied to the section variables named like its leading
  binders (with the binder's type): `f` is `@T.f in_t out_t inst params`.  Implicit and
  instance binders in between are inferred.  (`@T.f …` is the explicit form.)  So the theory
  reads as if Lean 4 had Lean 3's `parameter`s.  A binder of a theory declaration that has the
  name of a section variable but means something else would be filled wrongly: don't shadow
  section variables.
* **Module variables.**  `module_var M.x : τ` inside `X.Y.Z` is the slot
  `"X.Y.Z.M.x/" ++ params.cloneName` (`Syntax/ClonePath.lean`).
* **Clones.**  `clone T as C …` makes `C.params : T.Params τ…` (the `op`s, the axioms by
  `proof *`, and `cloneName := "N.C"`, the clone's full name, or `"N.C/" ++ params.cloneName`
  inside a cloneable theory), an alias `C.x` for every definition and theorem `T.x` (`T.x` at
  the clone's types and `C.params`), and, for every module variable, the clone's slot at its full
  name (an instance of `Lens.IsGlobalVar` at a literal name, or at a literal `++
  params.cloneName` inside a cloneable theory).

Not yet: a clone that leaves some operators open (a theory of its own); a delaborator that hides
the implicitly applied variables; module types, `module_subtype`, and the `module` command inside
such theories.
-/

-- the quotations' layout trips the whitespace linter
set_option linter.style.whitespace false

namespace GaudisCrypt.Theory

open Lean Meta Elab Term Command

/-! ## Implicit application of section variables -/

/-- `c` applied to the section variables named like its leading binders, if `c` is a constant
of a cloneable theory the current namespace is in and takes at least one. -/
def autoApply (id : Syntax) : TermElabM (Option Expr) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  -- inside a cloneable theory only, and not for a local of that name
  let some _ := theoryOf? env ns | return none
  let .ident _ _ n _ := id | return none
  if (← getLCtx).findFromUserName? n |>.isSome then return none
  let c ← try resolveGlobalConstNoOverload id catch _ => return none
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
  repeat
    let .forallE b d body bi ← whnf ty | break
    match ctx.sectionVars.find? b |>.bind ctx.sectionFVars.find? with
    | some v =>
      unless ← isDefEq d (← inferType v) do break
      for m in pending do e := mkApp e m
      pending := #[]
      e := mkApp e v; ty := body.instantiate1 v; applied := true
    | none =>
      if bi.isExplicit then break
      let m ← if bi.isInstImplicit then mkInstMVar d else mkFreshExprMVar d
      pending := pending.push m; ty := body.instantiate1 m
  -- the implicit binders after the last section variable are left to Lean
  return if applied then some e else none

/-- A theory constant used bare: see `autoApply`. -/
@[term_elab ident] def elabTheoryIdent : TermElab := fun stx _ => do
  match ← autoApply stx with
  | some e => return e
  | none => throwUnsupportedSyntax

/-- A theory constant at the head of an application: see `autoApply`. -/
@[term_elab app] def elabTheoryApp : TermElab := fun stx expectedType? => do
  let f := stx[0]
  unless f.isIdent do throwUnsupportedSyntax
  let args := stx[1].getArgs
  -- positional arguments only (named arguments and `..` are left to Lean)
  unless args.all (fun a => a.getKind != ``Lean.Parser.Term.namedArgument &&
      a.getKind != ``Lean.Parser.Term.ellipsis) do throwUnsupportedSyntax
  match ← autoApply f with
  | some e => elabAppArgs e #[] (args.map Arg.stx) expectedType? false false
  | none => throwUnsupportedSyntax

/-! ## `theory_params` -/

/-- `theory_params where f : t …`: see the module docstring. -/
syntax (name := theoryParams) "theory_params" (" where" manyIndent(ppLine ident " : " term))? :
  command

elab_rules : command
  | `(theory_params $[where $[$fs : $ts]*]?) => do
    let fs := fs.getD #[]
    let ts := ts.getD #[]
    let ns ← getCurrNamespace
    let P := mkIdent `Params
    let cn := mkIdent `cloneName
    elabCommand (← `(structure $P:ident where
      $cn:ident : String
      $[$fs:ident : $ts]*))
    let pn := ns ++ `Params
    -- the section variable `params : @Params a b …`, at the section variables `Params` took
    let info ← getConstInfo pn
    let argNames ← liftTermElabM <| forallTelescope info.type fun xs _ =>
      xs.mapM fun x => return (← x.fvarId!.getDecl).userName
    let argIds := argNames.map mkIdent
    let pv := mkIdent paramsVar
    elabCommand (← `(variable ($pv : @$P $argIds*)))
    modifyEnv (theoryExt.addEntry · (.theory ns pn))
    -- the accessors, in order, so that each field's type reads the earlier ones' accessors
    for (f, t) in fs.zip ts do
      let proj := pn ++ f.getId
      let isProof ← liftTermElabM do
        let pinfo ← getConstInfo proj
        forallTelescope pinfo.type fun _ b => Meta.isProp b
      let val := mkIdent (paramsVar ++ f.getId)
      if isProof then
        elabCommand (← `(theorem $f:ident : $t := $val))
      else
        elabCommand (← `(@[reducible] def $f:ident : $t := $val))

/-! ## Module variables of a cloneable theory -/

elab_rules : command
  | `($[$doc?]? module_var $x : $T) => do
    let ns ← getCurrNamespace
    let some (th, _) := theoryOf? (← getEnv) ns | throwUnsupportedSyntax
    let full := ns ++ x.getId.eraseMacroScopes
    -- the slot `"<full name>/" ++ cloneName`, its key `P + 0x110000 ^ L * encode cloneName`
    let p := full.toString ++ "/"
    let kx := mkIdent (x.getId ++ `prefix_key_eq)
    elabCommand (← `(variable_name_key_theorem $kx $(quote p)))
    let P := Syntax.mkNumLit (toString (VariableName.encode p))
    let L := Syntax.mkNumLit (toString p.toList.length)
    let cn := mkIdent (paramsVar ++ `cloneName)
    let v ← `(@VariableName.mk ($(quote p) ++ $cn) $T _
      ($P:num + (Nat.pow 1114112 $L:num) * VariableName.encode $cn)
      (ClonePath.key_append _ _ $kx rfl))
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
        let hk := mkAppN (Lean.mkConst ``ClonePath.key_append)
          #[mkStrLit tail, pc, mkNatLit (VariableName.encode tail),
            mkNatLit tail.toList.length, Lean.mkConst kx, ← mkEqRefl (mkNatLit tail.toList.length)]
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

/-- A slot's key theorem (`M.x.prefix_key_eq`, `C.M.x.key_eq`), made by `module_var` and `clone`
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
      addDocStringCore cpn "The clone's parameters (EC's `with op … proof *`) and its name."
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
            if x.getAppNumArgs ≥ k && (x.getAppArgs.extract 0 k) == e.getAppArgs then
              return .done (mkAppN r (x.getAppArgs.extract k x.getAppNumArgs))
        return .continue)
      let mut pending : Array (Name × Name × Expr × Expr) := #[]
      for (c, aliasN, e) in insts do
        pending := pending.push (c, aliasN, e, ← fold (← instantiateMVars (← inferType e)))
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
        elabCommand (← `(variable_name_key_theorem $(mkIdent kx) $(quote tail)))
        liftTermElabM (addSlotInstance av p (some (oinfo.params, a, tail)) (ns ++ kx) none)
        modifyEnv (theoryExt.addEntry · (.var th av tail))
      | none =>
        let m := p ++ Cn.toString
        elabCommand (← `(variable_name_key_theorem $(mkIdent kx) $(quote m)))
        liftTermElabM (addSlotInstance av p none (ns ++ kx) (some m))
    if imp.isSome then
      modifyScope fun sc => { sc with openDecls := .simple Cn [] :: sc.openDecls }

end GaudisCrypt.Theory
