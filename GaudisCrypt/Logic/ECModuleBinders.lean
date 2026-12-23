import GaudisCrypt.Syntax.ModuleApplicationSyntax
import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Logic.ModuleFootprint
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.PHoare

/-!
# EasyCrypt's module binders in formulas, and `islossless`

    ∃ (S <: SIMULATOR {-Bounder, -A}), P      -- EC's `exists (S <: SIMULATOR {-Bounder, -A}), P`
    ∀ (F <: FUNCTIONALITY), P                 -- EC's `forall (F <: FUNCTIONALITY), P`
    islossless S(F).init                      -- EC's `islossless S(F).init`

A module bound in a formula is a declared module (`declare module`): with EC's restriction.  So
`∃ (S <: T {-X}), P` is `∃ (S : T) (_ : Module.Declared S R), P` and
`∀ (F <: T {-X}), P` is `∀ (F : T) [Module.Declared F R], P`, `R` the restriction's set of
variables computed as `declare module` computes it (`∅` for an `∃` without one).  Introduced
(`rintro ⟨S, _, …⟩`, `intro F _`), the declaration is an instance in context, which
`fp_disjoint` reads.  `∀ (F <: T), P` without a restriction is `∀ F : T, P`: EC's `forall` then
asks nothing of `F`, and the formula applies to a concrete module as it stands (EC's
`S_ll RO _`), with no declaration to show.

`islossless M` is `M.procedure.IsLossless` for a procedure module `M` (a path `S(F).init`, a
field `F.get`).
-/

namespace GaudisCrypt

open Lean Elab Term Meta DeclareModule

/-- `∃ (S <: T {-X₁, …}), P`: see the module docstring. -/
syntax (name := existsDeclared) "∃ " "(" ident " <: " term:max (" {" ("-" ident),* "}")? ")"
  ", " term : term

/-- `∀ (F <: T {-X₁, …}), P`: see the module docstring. -/
syntax (name := forallDeclared) "∀ " "(" ident " <: " term:max (" {" ("-" ident),* "}")? ")"
  ", " term : term

elab_rules : term
  | `(∃ ($S:ident <: $T $[{ $[- $xs:ident],* }]?), $P) => do
    let R ← DeclareModule.restrictionTerm (xs.getD #[])
    elabTerm (← `(Exists fun ($S : $T) => Exists fun (_ : Module.Declared $S $R) => $P)) none
  | `(∀ ($F:ident <: $T $[{ $[- $xs:ident],* }]?), $P) => do
    match xs with
    | none => elabTerm (← `(∀ ($F : $T), $P)) none
    | some xs =>
      let R ← DeclareModule.restrictionTerm xs
      elabTerm (← `(∀ ($F : $T) [Module.Declared $F $R], $P)) none

/-- **A lemma about declared modules applied to modules**, `L(M₁, …, Mₙ)` (EC's
`L (M₁) … (Mₙ)`): `L` a theorem or a hypothesis `∀ (F <: T {-X}) …, P`.  The modules are its
first explicit arguments, each taken at its binder's module type as EC's subtyping takes it
(`L(OPC(P))` for a binder `P <: DPRIMITIVE`); each `Module.Declared Mᵢ R` it asks for is found
among the instances (a declared module) or shown (`fp_disjoint`: a concrete one, EC's check of
the restriction), so no `@L … M (by fp_disjoint)`.  Further arguments follow as usual,
`L(M₁, M₂) h &m`.  A lemma of a section with `declare module D … with glob R` takes the region
next, in the list too: `L(M, (R ∪ {x.var})) &m`, its `ECGlob` and `RestrictedRegion` found or
shown likewise. -/
@[term_elab ecModPath] def elabLemmaOfModules : TermElab := fun stx ty? => do
  match stx with
  | `($m:ident($args,*)) => do
    -- the head: a hypothesis or a constant whose statement is a proposition
    let hty? ← match (← getLCtx).findFromUserName? m.getId with
      | some d => pure (some (← instantiateMVars d.type))
      | none => do
        match (← resolveGlobalName m.getId).find? (·.2.isEmpty) with
        | some (c, _) => pure (some (← getConstInfo c).type)
        | none => pure none
    let some hty := hty? | throwUnsupportedSyntax
    unless ← forallTelescope hty fun _ b => isProp b do throwUnsupportedSyntax
    let mut rest := args.getElems.toList
    let mut out : Array Term := #[]
    let mut T := hty
    -- The explicit application below bypasses the theory elaborator. Supply the
    -- section arguments a cloned lemma would get in ordinary application syntax.
    if let some (head, _, []) ← Theory.autoApply m then
      T ← inferType head
      out ← head.getAppArgs.mapM exprToSyntax
    let mut go := true
    -- (the binders' types, to read a concrete module at a module type of fewer procedures:
    -- metavariables for the earlier arguments, the instances found)
    let mut vars : Array Lean.Expr := #[]
    while go do
      match T with
      | .forallE _ d b bi =>
        let dty := d.instantiateRev vars
        let v ← mkFreshExprMVar dty
        -- (the restrictions are shown below, once the modules are known: searched for here, with
        -- a module still a metavariable, an instance search runs out of heartbeats, which
        -- `catch` does not catch)
        let restr := [``Module.Declared, ``Module.ECGlob, ``RestrictedRegion].any
          (dty.getAppFn.isConstOf ·)
        if bi.isInstImplicit && !restr then
          tryCatchRuntimeEx (v.mvarId!.assign (← synthInstance dty)) fun _ => pure ()
        if bi.isExplicit then
          match rest with
          | a :: remaining =>
            let t ← ModuleApplication.ecModTerm a
            let dty ← instantiateMVars dty
            let view? ← ModuleApplication.structuralView? t dty
            -- at the binder's module type, as an argument of a module application is taken at
            -- its parameter's: by EC's subtyping (a declared coercion), the argument elaborated
            -- on its own first (`OPC(P)`, a `PRIMITIVE`, for a binder `P <: DPRIMITIVE`)
            let isModTy ← if dty.hasExprMVar then pure false else
              try discard <| synthInstance (← mkAppM ``IsModule #[dty]); pure true
              catch _ => pure false
            out := out.push (← match view? with
              | some v => pure v
              | none => if isModTy then do `((($t :) : $(← exprToSyntax dty))) else pure t)
            rest := remaining
          | [] => go := false
        else if bi.isInstImplicit && d.getAppFn.isConstOf ``Module.Declared then
          -- Even a declared module may need weakening through a clone's variable aliases.
          -- Keep the fast path reducible. Full definitional equality can compute the
          -- entire union of names before the restriction solver even gets a turn.
          out := out.push (← `((by first | (with_reducible assumption) | fp_disjoint | infer_instance)))
        else if !bi.isInstImplicit && d.getAppFn.isConstOf ``Finset && !rest.isEmpty then
          -- the region of `declare module D … with glob R`, an implicit argument of the
          -- section's lemmas: named in the list as well
          match rest with
          | a :: remaining =>
            out := out.push (← ModuleApplication.ecModTerm a)
            rest := remaining
          | [] => pure ()
        else if bi.isInstImplicit && d.getAppFn.isConstOf ``Module.ECGlob then
          -- (`declare module D … with glob R`: the region's instances, for a region given in
          -- the list, `L(M, (R ∪ {x.var}))`)
          out := out.push (← `((by first | (with_reducible assumption) | fp_disjoint | infer_instance)))
        else if bi.isInstImplicit && d.getAppFn.isConstOf ``RestrictedRegion then
          out := out.push (← `((by first | (with_reducible assumption) | fp_disjoint | infer_instance)))
        else out := out.push (← `(_))
        if go then
          T := b
          vars := vars.push v
      | _ => go := false
    unless rest.isEmpty do
      throwErrorAt m "`{m.getId}` takes fewer modules than the {args.getElems.size} given"
    elabTerm (← `(@$m $out*)) ty?
  | _ => throwUnsupportedSyntax

/-- EC's `islossless M`: the procedure module `M` terminates with probability `1`. -/
macro "islossless " M:term:max : term => `(Procedure.IsLossless (Module.Proc.procedure $M))

end GaudisCrypt
