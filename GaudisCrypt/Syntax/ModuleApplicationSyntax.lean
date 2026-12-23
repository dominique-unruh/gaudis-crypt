import GaudisCrypt.Syntax.ModuleSyntax
import GaudisCrypt.Syntax.ModuleSubtype
import GaudisCrypt.Syntax.CloneRegistry
import GaudisCrypt.Syntax.TheoryRegistry

/-!
# EasyCrypt's module paths: `M(A, B).f`

EasyCrypt names a procedure of an applied functor as `M(A, B).f`.  Here that is a term:

    Preimage(A, RO).main        -- a procedure module (`Module.Proc sig`)

where `M(A₁, …, Aₙ)` is `Module.app M (Module.pair A₁ (… Aₙ))` and `.f` picks the procedure:

* the result is of a `moduletype` `C`: `.f` is its accessor, `C.f (Module.app M …)`;
* the result is a procedure module itself (a `module` with a single procedure and no declared
  type): `.f` must be the name of that procedure, `M.f`.

The arguments are module paths again: a name (`RO`), an application (`Bounder(RO)`), or any Lean
term in parentheses (`(RO.asRF sampleto m)`).  An argument is taken at the module type of the
parameter it fills, by EC's subtyping: as it stands, by a declared coercion (`module_subtype`),
or, for the name of a `module` with more procedures than the module type (EC's `module IRO : IRO`
with its own `fill_in`, given as a functionality), as the record of its procedures of those
names (`structuralView?`).  The head `M` is a name.  A module that takes Lean
parameters before its module parameters (`module D1 (A : Adv) using (F : RO_T)`, so that `D1 A`
is a module of its own, EC's partial application `D1(A)`) takes them first: `D1(A, F)` is
`Module.app (D1 A) F`, its first arguments the head's explicit Lean parameters.

The form exists at the term level only with the trailing `.f`.  Without it, `M(x)` would also
read EasyCrypt's `M.f(x)` of a `Pr[ ]` or of a procedure judgment as a module application.

Printing: an accessor applied to a module application, and a single-procedure module applied,
print in this form whenever their heads are names (`ModuleApplicationSyntaxTest.lean`).
-/

namespace GaudisCrypt

open Lean

/-- A module path: a name, an application `M(A, …)`, or a Lean term in parentheses. -/
declare_syntax_cat ec_mod
-- at `max`, like the path itself: the default (`lead`) precedence of these nodes would make the
-- parenthesizer wrap a path wherever a `term:max` is expected
syntax:max ident : ec_mod
syntax:max ident noWs "(" ec_mod,+ ")" : ec_mod
syntax:max "(" term ")" : ec_mod

/-- `M(A₁, …, Aₙ).f`: the procedure `f` of the module `M` applied to `A₁, …, Aₙ`.  `atomic`, so
that EC's `M.f(x)` (the procedure `M.f` and its arguments, as in `Pr[ M.f(x) @ &m : E ]`) falls
back to the name `M.f` instead of failing as a path without its `.f`. -/
syntax:max (name := ecProcPath) atomic(ident noWs "(" ec_mod,+ ")" noWs "." noWs ident) : term

/-- `M(A₁, …, Aₙ)`: the module `M` applied to `A₁, …, Aₙ`, EC's module expression (in
`module GReal (C, P, D) = Indif(C(P), P, D)`, or a module handed to a lemma, `D_ll (DFRestr(F))`).
No space before the parenthesis (with one it is Lean's application to a tuple), and not in front
of `.f`, which is the path of a procedure (`M(A).procedure` is the module's field, though).
With a lemma about declared modules for `M`, its application to them
(`Logic/ECModuleBinders.lean`). -/
syntax:max (name := ecModPath) atomic(ident noWs "(" ec_mod,+ ")" notFollowedBy(".")) : term

namespace ModuleApplication

/-- The explicit Lean parameters of the constant `m` (none for a local), the leading arguments of
a path `m(…)` that are not module arguments: the name of each and its type, where that does not
depend on another parameter. -/
def leanParamsNamed (m : Ident) : Elab.TermElabM (Array (Name × Option Lean.Expr)) := do
  let lctx ← getLCtx
  if lctx.findFromUserName? m.getId |>.isSome then return #[]
  let some (c, _) := (← resolveGlobalName m.getId).find? (·.2.isEmpty) | return #[]
  -- inside a cloneable theory (`Syntax/Theory.lean`), the parameters named like the section's
  -- variables are applied implicitly: not written in the path
  let env ← getEnv
  let ctxVars := ((← read).sectionVars.toList.map (·.1)).toArray
  let secVars : Array Name := match Theory.theoryOf? env (← getCurrNamespace) with
    | some (_, i) => i.secVars ++ ctxVars
    | none => #[]
  -- (the declaration's record of its section variables, where it has one)
  let filled (x : Name) := match Theory.declVars? env c with
    | some names => names.contains x
    | none => secVars.contains x
  let implicitlyApplied (x : Name) := filled x && (lctx.findFromUserName? x).isSome
  -- the binders' names, then their types with the instances of the context filled in (a
  -- clone's `[Params]`, which the module types depend on)
  let names := binderNames (← getConstInfo c).type
  let st ← saveState
  try
    let cTy ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels c)
    let (xs, bis, _) ← Meta.forallMetaTelescope cTy
    for x in xs, bi in bis do
      if bi.isInstImplicit then
        try x.mvarId!.assign (← Meta.synthInstance (← Meta.inferType x)) catch _ => pure ()
    let mut out := #[]
    for x in xs, bi in bis, n in names do
      if bi.isExplicit && !implicitlyApplied n then
        let t ← instantiateMVars (← Meta.inferType x)
        out := out.push (n, if t.hasMVar then none else some t)
    return out
  finally st.restore
where
  binderNames : Lean.Expr → Array Name
    | .forallE n _ b _ => #[n] ++ binderNames b
    | _ => #[]

@[inherit_doc leanParamsNamed]
def leanParams (m : Ident) : Elab.TermElabM (Array (Option Lean.Expr)) :=
  return (← leanParamsNamed m).map (·.2)

/-- The number of explicit Lean parameters of the constant `m` (none for a local): the leading
arguments of a path `m(…)` that are not module arguments. -/
def leanArity (m : Ident) : Elab.TermElabM Nat := return (← leanParams m).size

/-- EC's subtyping of a concrete module: the name `a` of a `module` whose own type is not the
module type `t` (and has no declared coercion to it), but which has a procedure `a.f` for every
procedure `f` of `t`, is taken as the record of those procedures, `T.mk { f := a.f, … }`.  It
prints back as `a` (`delabPairArgs`).  `none` where the argument goes through as it stands. -/
def structuralView? (a : Term) (t : Lean.Expr) : Elab.TermElabM (Option Term) := do
  unless a.raw.isIdent do return none
  let x := a.raw.getId
  if ((← getLCtx).findFromUserName? x).isSome then return none
  let env ← getEnv
  let some C0 := (← Meta.whnfR t).getAppFn.constName? | return none
  let C := ModuleSubtype.resolveModuleType env (cloneBase env C0)
  let some fields := ModuleSubtype.getStructureFields? env (C ++ `Structure) | return none
  let some (.ctorInfo ctor) := env.find? (C ++ `Structure ++ `mk) | return none
  let some mkInfo := env.find? (C ++ `mk) | return none
  -- every procedure of the module type is one of the module's (and the record's `vars` are the
  -- module's own, `x.vars`, which `module` declares; `∅` for a module built otherwise)
  let hasVars := (← resolveGlobalName (x ++ `vars)).any (·.2.isEmpty)
  for f in fields do
    unless f == `vars || (← resolveGlobalName (x ++ f)).any (·.2.isEmpty) do return none
  -- as it stands, or by a declared coercion: nothing to do
  let tStx ← Elab.Term.exprToSyntax t
  let s ← saveState
  let ok ← try
      let e ← Elab.Term.withoutErrToSorry <| Elab.Term.withSynthesize <|
        Elab.Term.elabTerm (← `((($a :) : $tStx))) none
      pure !e.hasSyntheticSorry
    catch _ => pure false
  s.restore
  if ok then return none
  let mkArity ← Meta.forallTelescope mkInfo.type fun xs _ => pure xs.size
  let hole ← `(_)
  let vals : Array Term ← fields.mapM fun f =>
    if f == `vars && !hasVars then `(GaudisCrypt.Module.varset ∅)
    else pure (mkIdentFrom a (x ++ f) : Term)
  let record ← `(@$(mkCIdent (C ++ `Structure ++ `mk))
    $(Array.replicate ctor.numParams hole)* $vals*)
  let body ← `(@$(mkCIdent (C ++ `mk)) $(Array.replicate (mkArity - 1) hole)* $record)
  return some (← `(($body : $tStx)))

/-- The leading arguments `args` of a path `m(…)`, those for `m`'s Lean parameters (a module with
Lean parameters, `IdealIndif(F, S, D)` for a definition `IdealIndif F S D`): each as it is, or as
its view at the parameter's module type (`structuralView?`). -/
def leanArgTerms (m : Ident) (args : Array Term) : Elab.TermElabM (Array Term) := do
  let tys ← leanParams m
  args.mapIdxM fun i a => do
    match tys[i]? with
    | some (some t) => return (← structuralView? a t).getD a
    | _ => return a

/-- The Lean term of a module path. -/
partial def ecModTerm : TSyntax `ec_mod → Elab.TermElabM Term
  | `(ec_mod| $x:ident) => pure x
  | `(ec_mod| ($t:term)) => pure t
  | `(ec_mod| $m:ident($args,*)) => do
    let args ← args.getElems.mapM ecModTerm
    -- the head's own Lean parameters first (`D1(A, F)` is `Module.app (D1 A) F`)
    let k ← leanArity m
    let head ← if k == 0 then pure (m : Term)
      else `($m $(← leanArgTerms m (args.extract 0 k))*)
    if args.size ≤ k then return head
    let margs := args.extract k args.size
    -- each argument at its component of the head's parameter type, when that is known
    let comps ← componentTypes head margs.size
    let margs ← match comps with
      | some tys => (margs.zip tys).mapM fun (a, t) => do
        match ← structuralView? a t with
        | some v => pure v
        | none => `((($a :) : $(← Elab.Term.exprToSyntax t)))
      | none => pure margs
    Elab.liftMacroM <| appTerm head margs
  | _ => Elab.throwUnsupportedSyntax
where
  /-- The module types of the `n` components of the parameter of the functor `head`
  (`Module.Arr (A₁ ×ₘ … ×ₘ Aₙ) B`), if its type shows them: an argument elaborated on its own
  is then coerced to its component (EC's subtyping inside a pair of arguments, `D(F, P)` with
  `F : FUNCTIONALITY` for a `DFUNCTIONALITY`). -/
  componentTypes (head : Term) (n : Nat) : Elab.TermElabM (Option (Array Lean.Expr)) := do
    let s ← saveState
    try
      let h ← Elab.Term.withoutErrToSorry <| Elab.Term.elabTerm head none
      let ty ← Meta.whnfR (← instantiateMVars (← Meta.inferType h))
      unless ty.isAppOfArity ``Module.Arr 4 do s.restore; return none
      let mut M := ty.getArg! 0
      let mut out := #[]
      for _ in [0:n - 1] do
        let M' ← Meta.whnfR (← instantiateMVars M)
        unless M'.isAppOfArity ``Module.Prod 4 do s.restore; return none
        out := out.push (M'.getArg! 0)
        M := M'.getArg! 1
      out := out.push M
      if out.any (·.hasMVar) then s.restore; return none
      return some out
    catch _ => s.restore; return none
  /-- `Module.app m (Module.pair a₁ (… aₙ))`.  Each argument is elaborated on its own, `(aᵢ :)`,
  and then coerced to the parameter's module type: so EC's subtyping of module types (an `RF`
  where an `Oracle` is expected, `A(Bounder(F))`) goes through a coercion on the argument,
  instead of the expected type being pushed into it (where `Bounder`'s own type would have to
  change). -/
  appTerm (m : Term) (args : Array Term) : MacroM Term := do
    let args ← args.mapM fun a => `(($a :))
    let some last := args.back? | Macro.throwUnsupported
    let arg ← (args.pop).foldrM (fun a acc => `(Module.pair $a $acc)) last
    `(Module.app $m $arg)

/-- The procedures of the `module` `x`: the constants `x.f` its definition mentions that are
procedures of it (`isModuleProc`: a `x.f.procedure`, or an alias). -/
def moduleProcs (env : Environment) (x : Name) : Array Name := Id.run do
  let some ci := env.find? x | return #[]
  let some v := ci.value? | return #[]
  let mut out := #[]
  for c in v.getUsedConstants do
    if c.getPrefix == x && isModuleProc env c && !out.contains c then
      out := out.push c
  return out

/-- The components of a right-nested `Module.pair`. -/
partial def pairComponents (e : Lean.Expr) : Array Lean.Expr :=
  if e.isAppOfArity ``Module.pair 6 then #[e.getArg! 4] ++ pairComponents (e.getArg! 5) else #[e]

/-- The arguments of a chain `Module.app (… (Module.app h a₁) …) aₙ` with the constant `h` at
its head. -/
partial def appChain? (h : Name) (e : Lean.Expr) : Option (Array Lean.Expr) :=
  if e.getAppFn.isConstOf h then some #[]
  else if e.isAppOfArity ``Module.app 6 then
    (appChain? h (e.getArg! 4)).map (·.push (e.getArg! 5))
  else none

/-- The positions, in the parameter list of the `module` `x`, of the parameters its procedure
`xf` uses, in the order `xf` takes them — read off `x.apply_simp`, which states the module
applied to its parameters as the record of its procedures, each applied to its own. -/
def usedParams? (x xf : Name) : Meta.MetaM (Option (Array Nat)) := do
  -- (an alias of a clone stands for the theory's module, whose lemma it is)
  let (x, xf) := (cloneBase (← getEnv) x, cloneBase (← getEnv) xf)
  let some ci := (← getEnv).find? (x ++ `apply_simp) | return none
  Meta.forallTelescope ci.type fun _ body => do
    let some (_, lhs, rhs) := body.eq? | return none
    unless lhs.isAppOfArity ``Module.app 6 do return none
    let params := pairComponents (lhs.getArg! 5)
    -- the outermost application of `xf` in the record
    let some t := rhs.find? fun e => (appChain? xf e).isSome | return none
    let some as := appChain? xf t | return none
    return as.mapM fun a => params.findIdx? (· == a)

/-- The names of the module parameters the procedure `xf` of a `module` takes, in its order —
read off `xf.apply_simp`. -/
def usedParamNames? (xf : Name) : Meta.MetaM (Option (Array Name)) := do
  let some ci := (← getEnv).find? (xf ++ `apply_simp) | return none
  Meta.forallTelescope ci.type fun _ body => do
    let some (_, lhs, _) := body.eq? | return none
    let some as := appChain? xf lhs | return none
    let mut names := #[]
    for a in as do
      unless a.isFVar do return none
      names := names.push (← a.fvarId!.getUserName)
    return some names

/-- The names of the parameters of the `module` `m`, as a path `m(a₁, …, aₙ)` takes them: its
Lean parameters, then its module parameters (read off `m.apply_simp`, which states the module
applied to them). -/
def pathParamNames (m : Ident) : Elab.TermElabM (Array Name) := do
  let lean := (← leanParamsNamed m).map (·.1)
  let some (c, _) := (← resolveGlobalName m.getId).find? (·.2.isEmpty) | return lean
  let c := cloneBase (← getEnv) c
  let some ci := (← getEnv).find? (c ++ `apply_simp) | return lean
  let mods ← Meta.forallTelescope ci.type fun _ body => do
    let some (_, lhs, _) := body.eq? | return #[]
    unless lhs.isAppOfArity ``Module.app 6 do return #[]
    (pairComponents (lhs.getArg! 5)).filterMapM fun a => do
      if a.isFVar then return some (← a.fvarId!.getUserName) else return none
  return lean ++ mods

/-- `c` is the accessor of a `moduletype`'s field (it has `c.utilities`). -/
def isAccessor (env : Environment) (c : Name) : Bool :=
  env.contains (c ++ `utilities)

end ModuleApplication

open Elab Term ModuleApplication in
/-- EC's subtyping of a concrete module in a Lean term: `(M : T)` for the name `M` of a `module`
and a module type `T` it has the procedures of is the record `structuralView?` builds, where the
ascription does not go through as it stands or by a declared coercion.  (Any other ascription is
left to Lean's elaborator.) -/
@[term_elab Lean.Parser.Term.typeAscription] def elabModuleView : TermElab := fun stx _ => do
  match stx with
  | `(($x:ident : $T)) =>
    -- the cheap tests first: a global name, at a `moduletype`
    if ((← getLCtx).findFromUserName? x.getId).isSome then throwUnsupportedSyntax
    let h? : Option Name := match T with
      | `($f:ident $_*) => some f.getId
      | `($f:ident) => some f.getId
      | _ => none
    let some h := h? | throwUnsupportedSyntax
    let some (c, _) := (← resolveGlobalName h).find? (·.2.isEmpty) | throwUnsupportedSyntax
    let env ← getEnv
    let C := ModuleSubtype.resolveModuleType env (cloneBase env c)
    unless isStructure env (C ++ `Structure) do throwUnsupportedSyntax
    let some v ← structuralView? x (← elabType T) | throwUnsupportedSyntax
    elabTerm v none
  | _ => throwUnsupportedSyntax

open Elab Term Meta ModuleApplication in
/-- The procedure module `xf` of a `module` without a module type, applied to the arguments of
a path `M(a₁, …, aₙ).f`: `xf`'s Lean parameters first (the leading arguments), then the module
parameters `pick` selects of the rest, one application each.  `none` if `pick` fails or the
result is not a procedure. -/
def ModuleApplication.applyProc (xf : Ident) (args : Array (TSyntax `ec_mod))
    (pick : Array (TSyntax `ec_mod) → Option (Array (TSyntax `ec_mod))) :
    TermElabM (Option Lean.Expr) := do
  let k ← leanArity xf
  unless k ≤ args.size do return none
  let leanArgs ← leanArgTerms xf (← (args.extract 0 k).mapM ecModTerm)
  let some margs := pick (args.extract k args.size) | return none
  let head : Lean.Term ← if k == 0 then pure ⟨xf.raw⟩ else `($xf $leanArgs*)
  let margs ← margs.mapM ecModTerm
  let t ← margs.foldlM (fun (acc : Lean.Term) a => `(Module.app $acc ($a :))) head
  let s ← saveState
  try
    let e ← withSynthesize <| elabTerm t none
    if e.hasSyntheticSorry then s.restore; return none
    if (← whnfR (← instantiateMVars (← inferType e))).isAppOf ``Module.Proc then return some e
    s.restore; return none
  catch _ => s.restore; return none

open Elab Term Meta ModuleApplication in
elab_rules : term
  | `($m:ident($args,*).$f:ident) => do
    -- a field of the module itself, `M(A).procedure` (the procedure of a procedure module, as an
    -- abstract one's call prints): not a procedure's name
    if let fld :: rest := f.getId.components then
      if fld == `procedure || fld == `expression then
        let app ← ecModTerm (← `(ec_mod| $m:ident($args,*)))
        let proj ← `(($app).$(mkIdentFrom f fld):ident)
        if rest.isEmpty then return ← elabTerm proj none
        return ← elabTerm (← `(($proj).$(mkIdentFrom f (Name.fromComponents rest)):ident)) none
    -- EC's inner module, `X(a₁, …, aₙ).Y.f` for `module X (…) = { module Y = { … } … }`: here
    -- `X.Y` is a module of its own, declared with those of `X`'s parameters that it uses, under
    -- their names; the path is `X.Y`'s, with those arguments
    if let y :: rest@(_ :: _) := f.getId.components then
      let x? ← try some <$> realizeGlobalConstNoOverloadWithInfo m catch _ => pure none
      if let some x := x? then
        let env ← getEnv
        let xy := x ++ y
        if env.contains xy && !isModuleProc env xy && !isAccessor env xy then
          let my := mkIdentFrom m (m.getId ++ y)
          let xNames ← pathParamNames m
          let yNames ← pathParamNames my
          let picked? : Option (Array (TSyntax `ec_mod)) := yNames.mapM fun n =>
            (xNames.idxOf? n).bind fun i => args.getElems[i]?
          if let some picked := picked? then
            -- (the outer module's application is checked, then dropped)
            let outer ← ecModTerm (← `(ec_mod| $m:ident($args,*)))
            discard <| withSynthesize <| elabTerm outer none
            let restId := mkIdentFrom f (Name.fromComponents rest)
            if picked.isEmpty then
              return ← elabTerm (mkIdentFrom m (m.getId ++ f.getId)) none
            return ← elabTerm (← `($my:ident($picked,*).$restId:ident)) none
    -- `M(A).f.g` is `(M(A).f).g`: field notation after a path prints this way
    if let fname :: rest@(_ :: _) := f.getId.components then
      let path ← `($m:ident($args,*).$(mkIdent fname):ident)
      return ← elabTerm (← `(($path).$(mkIdent (Name.fromComponents rest)):ident)) none
    -- inside `module M`'s own declaration (`M` is not there yet, its procedure `M.f` is): a
    -- call of a sibling procedure, `M(A, B).f` with the module's parameters as arguments
    if (← (try some <$> realizeGlobalConstNoOverloadWithInfo m catch _ => pure none)).isNone
        && ((← getLCtx).findFromUserName? m.getId).isNone then
      let mf := mkIdent (m.getId ++ f.getId)
      if let some xf ← (try some <$> realizeGlobalConstNoOverloadWithInfo mf catch _ => pure none)
      then
        if let some names ← usedParamNames? xf then
          let pick (margs : Array (TSyntax `ec_mod)) : Option (Array (TSyntax `ec_mod)) :=
            names.mapM fun n => margs.find? fun a => match a with
              | `(ec_mod| $y:ident) => y.getId == n
              | _ => false
          if let some e' ← applyProc mf args.getElems pick then return e'
    let app ← ecModTerm (← `(ec_mod| $m:ident($args,*)))
    let e ← withSynthesize <| elabTerm app none
    if e.hasSyntheticSorry then throwAbortTerm
    let ty ← instantiateMVars (← inferType e)
    let fname := f.getId
    -- a `moduletype`: its accessor (the type as written, or what an abbreviation of it stands
    -- for: `abbrev DPRIMITIVE := Indifferentiability.DPRIMITIVE state (List block) block`)
    for ty' in [ty, ← whnfR ty] do
      if let some C := ty'.getAppFn.constName? then
        let acc := C ++ fname
        if isAccessor (← getEnv) acc then
          return mkAppN (← mkConstWithFreshMVarLevels acc) (ty'.getAppArgs.push e)
        -- a `moduletype` without that field: name the ones it has
        let env ← getEnv
        if isStructure env (C ++ `Structure) then
          let fs := (getStructureFields env (C ++ `Structure)).filter
            fun n => n != `vars && isAccessor env (C ++ n)
          throwErrorAt f "the module type `{C}` has no procedure `{fname}` (its procedures: {
            fs.toList.map (·.getString!)})"
    -- a procedure module: `f` names the module's procedure
    if (← whnfR ty).isAppOf ``Module.Proc then
      -- an abstract module (a variable, EC's `declare module A`): its type does not record the
      -- procedure's name, so `f` is taken as written
      if (← getLCtx).findFromUserName? m.getId |>.isSome then return e
      -- an alias of a clone stands for the theory's module
      let x := cloneBase (← getEnv) (← realizeGlobalConstNoOverloadWithInfo m)
      let procs := moduleProcs (← getEnv) x
      -- a definition building the module (EC's module alias `GReal(C, P) = Indif(C(P), P)`):
      -- it records no procedure name either
      if procs.isEmpty then return e
      unless procs.contains (x ++ fname) do
        throwErrorAt f "the module `{x}` has no procedure `{fname}`{if procs.isEmpty then
          m!"" else m!" (its procedure: {procs.map (·.getString!)})"}"
      return e
    -- a module without a module type (EC's `module Eager(D) = { proc main1 …; proc main2 … }`,
    -- the product of its procedures): its procedure `f` is the module `M.f` the `module` command
    -- declares, applied to the same arguments
    if let some x ← (try some <$> realizeGlobalConstNoOverloadWithInfo m catch _ => pure none) then
      let xf := x ++ fname
      if (← getEnv).contains xf then
        -- the procedure takes the parameters it uses, one by one
        if let some used ← usedParams? x xf then
          if let some e' ← applyProc (mkIdent xf) args.getElems (fun margs => used.mapM (margs[·]?))
            then return e'
        let app' ← ecModTerm (← `(ec_mod| $(mkIdent xf):ident($args,*)))
        let e' ← withSynthesize <| elabTerm app' none
        if (← whnfR (← inferType e')).isAppOf ``Module.Proc then return e'
    throwErrorAt f "`{fname}` is not a procedure of this module, of type{indentExpr ty}"

open Elab Term ModuleApplication in
@[term_elab ecModPath] def elabEcModPath : TermElab := fun stx ty? => do
  match stx with
  | `($m:ident($args,*)) => elabTerm (← ecModTerm (← `(ec_mod| $m:ident($args,*)))) ty?
  | _ => throwUnsupportedSyntax

/-! ## Printing -/

section Printing
open PrettyPrinter Delaborator SubExpr Meta ModuleApplication

/-- `T.mk (T.Structure.mk (C.f₁ X) … (C.fₙ X))`, a `moduletype`'s record whose fields are all
accessors applied to one module `X` (what a coercion for EC's subtyping builds): the index, in the
structure constructor's arguments, of the first field. -/
def subRecordField? (e : Lean.Expr) : MetaM (Option Nat) := do
  let env ← getEnv
  let some ctorFn := e.getAppFn.constName? | return none
  unless ctorFn.getString! == "mk" && env.contains (ctorFn.getPrefix ++ `mk_destruct) do
    return none
  unless e.getAppNumArgs ≥ 1 do return none
  let s := e.appArg!
  let some ctor := s.getAppFn.constName? | return none
  let some (.ctorInfo ci) := env.find? ctor | return none
  let args := s.getAppArgs
  unless args.size == ci.numParams + ci.numFields && ci.numFields ≥ 1 do return none
  let names := getStructureFields env ci.induct
  let fields := args.extract ci.numParams args.size
  let some X := (fields[0]!).getAppArgs.back? | return none
  for f in fields, n in names do
    -- (the `vars` a coercion leaves at their default, `Module.varset ∅`)
    if n == `vars && f.isAppOf ``Module.varset then continue
    let some c := f.getAppFn.constName? | return none
    unless isAccessor env c && f.getAppArgs.back? == some X do return none
  return some ci.numParams

/-- `T.mk (T.Structure.mk (M.f₁ as) … (M.fₙ as))`, a `moduletype`'s record whose field `fᵢ` is
the procedure `M.fᵢ` of one `module` `M` (what EC's subtyping of a concrete module builds,
`ModuleApplication.ecModTerm.structuralView?`): the module, `M as`. -/
def ownRecord? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let env ← getEnv
  let some ctorFn := e.getAppFn.constName? | return none
  unless ctorFn.getString! == "mk" && env.contains (ctorFn.getPrefix ++ `mk_destruct) do
    return none
  unless e.getAppNumArgs ≥ 1 do return none
  let s := e.appArg!
  let some ctor := s.getAppFn.constName? | return none
  let some (.ctorInfo ci) := env.find? ctor | return none
  let args := s.getAppArgs
  unless args.size == ci.numParams + ci.numFields && ci.numFields ≥ 1 do return none
  let names := getStructureFields env ci.induct
  unless names.size == ci.numFields do return none
  let fields := args.extract ci.numParams args.size
  let .const c0 us := (fields[0]!).getAppFn | return none
  let M := c0.getPrefix
  let as := (fields[0]!).getAppArgs
  let some mInfo := env.find? M | return none
  unless mInfo.levelParams.length == us.length do return none
  for f in fields, n in names do
    -- (`vars`: the module's own, `M.vars`, or `Module.varset ∅` for a module without `M.vars`)
    if n == `vars && f.isAppOf ``Module.varset && !env.contains (M ++ `vars) then continue
    unless f.getAppFn.isConstOf (M ++ n) && f.getAppArgs == as do return none
  let m := mkAppN (.const M us) as
  -- (a module, not a namespace's constant of another kind)
  unless (← try (fun _ => true) <$> inferType m catch _ => pure false) do return none
  return some m

/-- The arguments of a module application: a right-nested `Module.pair` chain split into its
components, each printed as a module path. -/
partial def delabPairArgs : DelabM (Array (TSyntax `ec_mod)) := do
  if (← getExpr).isAppOfArity ``Module.pair 6 then
    let hd ← withNaryArg 4 delabEcMod
    return #[hd] ++ (← withNaryArg 5 delabPairArgs)
  return #[← delabEcMod]
where
  /-- A module path: `M(…)` for an application with a name for its head, a name, or a
  parenthesized term. -/
  delabEcMod : DelabM (TSyntax `ec_mod) := do
    if let some (m, args) ← delabApp? then return ← `(ec_mod| $m:ident($args,*))
    -- EC's subtyping: a record of another module's own fields (`RF.mk { init := X.init, get :=
    -- X.get }`, what a coercion builds) prints as that module, which elaborates back through the
    -- coercion
    if let some i ← subRecordField? (← getExpr) then
      return ← withAppArg <| withNaryArg i <| withAppArg delabEcMod
    -- EC's subtyping of a concrete module: the record of a module's procedures of the module
    -- type's names (`structuralView?`) prints as the module
    if let some m ← ownRecord? (← getExpr) then
      if let `($x:ident) ← SubExpr.descend m 0 delab then return ← `(ec_mod| $x:ident)
    let t ← delab
    if let `($x:ident) := t then return ← `(ec_mod| $x:ident)
    `(ec_mod| ($t))
  /-- `Module.app M A` with `M` printing as a name, or as a name applied to all its explicit
  Lean parameters (`D1 A`, read back from `D1(A, F)`): the name and the argument paths. -/
  delabApp? : DelabM (Option (Ident × Array (TSyntax `ec_mod))) := do
    unless (← getExpr).isAppOfArity ``Module.app 6 do return none
    let args ← withNaryArg 5 delabPairArgs
    match ← withNaryArg 4 delab with
    | `($m:ident) => return some (m, args)
    | `($m:ident $xs*) =>
      let some c := ((← getExpr).getArg! 4).getAppFn.constName? | return none
      -- all of them, so that the elaborator splits the path the same way
      let k ← forallTelescope (← getConstInfo c).type fun ys _ =>
        ys.foldlM (fun n y => return if (← y.fvarId!.getBinderInfo).isExplicit then n + 1
          else n) 0
      unless xs.size == k do return none
      let leanArgs ← xs.mapM fun x => match x with
        | `($y:ident) => `(ec_mod| $y:ident)
        | t => `(ec_mod| ($(⟨t⟩)))
      return some (m, leanArgs ++ args)
    | _ => return none

/-- The record of a `module`'s own procedures at a module type (EC's subtyping of a concrete
module, `ModuleApplication.structuralView?`), in a Lean term: the ascription `(M : T)` it is read
from.  (As the argument of a path it prints as `M`, `delabPairArgs`.) -/
@[delab app]
def delabOwnRecord : Delab := do
  guardSurfaceSyntax
  let e ← getExpr
  let some c := e.getAppFn.constName? | failure
  guard (c.getString! == "mk")
  let some m ← ownRecord? e | failure
  let `($x:ident) ← SubExpr.descend m 0 delab | failure
  let T ← withType delab
  `(($x : $T))

/-- `C.f (Module.app M A)` for a `moduletype` accessor `C.f`: `M(A).f`. -/
@[delab app]
def delabAccessorPath : Delab := do
  guardSurfaceSyntax
  let e ← getExpr
  let some c := e.getAppFn.constName? | failure
  guard (isAccessor (← getEnv) c && e.getAppNumArgs ≥ 1 && e.appArg!.isAppOfArity ``Module.app 6)
  let some (m, args) ← withAppArg delabPairArgs.delabApp? | failure
  `($m:ident($args,*).$(mkIdent (Name.mkSimple c.getString!)):ident)

/-- `C.f U` for a `moduletype` accessor `C.f` of a theory and a module `U` whose type is a
clone's alias of `C` (`U : CM.Unhider`, `CommitmentProtocol.Unhider.choose U`): `U.choose`, as it
is written (Lean's field notation does not see through the alias). -/
@[delab app]
def delabCloneAccessor : Delab := do
  guardSurfaceSyntax
  let e ← getExpr
  let some c := e.getAppFn.constName? | failure
  guard (isAccessor (← getEnv) c && e.getAppNumArgs ≥ 1)
  let some t := (← instantiateMVars (← inferType e.appArg!)).getAppFn.constName? | failure
  guard (← getPPOption getPPFieldNotation)
  guard (t != c.getPrefix && cloneBase (← getEnv) t == c.getPrefix)
  let `($x:ident) ← withAppArg delab | failure
  return mkIdent (x.getId ++ Name.mkSimple c.getString!)

/-- `Module.app M A` with `M` a name (or a name applied to its Lean parameters): `M(A₁, …, Aₙ)`.
(Declared before `delabProcModulePath`, which comes first: a single-procedure `module` prints
with its procedure.) -/
@[delab app.GaudisCrypt.Module.app]
def delabModulePath : Delab := do
  guardSurfaceSyntax
  guard ((← getExpr).isAppOfArity ``Module.app 6)
  let some (m, args) ← delabPairArgs.delabApp? | failure
  `($m:ident($args,*))

/-- `Module.app X A` of a single-procedure `module` `X` with procedure `f`: `X(A).f`. -/
@[delab app.GaudisCrypt.Module.app]
def delabProcModulePath : Delab := do
  guardSurfaceSyntax
  let e ← getExpr
  guard (e.getAppNumArgs == 6)
  let some x := (e.getArg! 4).getAppFn.constName? | failure
  -- (an alias of a clone stands for the theory's module, as when the path is read)
  let #[f] := moduleProcs (← getEnv) (cloneBase (← getEnv) x) | failure
  guard ((← whnfR (e.getArg! 1)).isAppOf ``Module.Proc)
  let some (m, args) ← delabPairArgs.delabApp? | failure
  `($m:ident($args,*).$(mkIdent (Name.mkSimple f.getString!)):ident)

end Printing

end GaudisCrypt
