import GaudisCrypt.Syntax.CloneRegistry

/-!
# EasyCrypt's `clone`: the syntax

    clone import GaudisCrypt.SHA3.SecureRO as SRO with
      type «from» <- f_in, type «to» <- f_out,
      op bound <- limit, op sampleto <- sampleto
      proof * by first | exact limit_gt0 | exact sampleto_ll

The command's syntax, and two helpers of its implementation.  The command itself is
`Syntax/Theory.lean`'s: a clone of a cloneable theory (a namespace marked by `theory_params`).

(Until 2026-11-30 this file held an implementation of its own, for theories whose operators were
an instance `[T.Params …]` with `outParam` types: the clone's package was a registered instance,
so that clones of one theory competed in instance search, and a clone's module variables were the
theory's.  `notes/CloneSections.md`.)
-/

namespace GaudisCrypt

open Lean Meta Elab Command Term

declare_syntax_cat cloneSubst (behavior := symbol)
syntax (name := cloneType) &"type" ident " <- " withPosition(term) : cloneSubst
syntax (name := cloneOp) &"op" ident " <- " withPosition(term) : cloneSubst

/-- EC's `rename [kind] "A" as "B"`: the theory's declaration `A` (and what belongs to it,
`A.main`) is `B` in the clone.  The kind is read and not used: names are not shared across
kinds here. -/
syntax cloneRename :=
  ("[" (atomic("module" &"type") <|> "module" <|> ident) "]")? str " as " str

/-- EasyCrypt's `clone [import | export] T as C with type a <- τ, op o <- e rename "A" as "B"
proof * by tac`: see the module docstring. -/
syntax (name := cloneCmd) "clone " (&"import" <|> &"export")? ident ppSpace &"as" ppSpace ident
  (" with " sepBy1(cloneSubst, ", "))? (" rename " (ppSpace cloneRename)+)?
  (&"proof" "*" ppSpace Lean.Parser.Term.byTactic)? : command

namespace Clone

/-- Declarations of the theory that are not aliased: internal ones, the generated equations and
auxiliary recursors, Lean's reserved names (`T.x.congr_simp`, `T.x.eq_def`, …: Lean makes them
on demand for the alias `C.x` itself; a copy, a statement about `T.x`, would be found in their
place, and `simp` panics on a `congr_simp` it did not make), instances, and inductive types with
their constructors and recursors (an alias of a structure would not have its constructor
notation). -/
def skip (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isPrivateName n || isAuxRecursor env n || isNoConfusion env n ||
    isReservedName env n ||
    (match env.find? n with
     | some (.defnInfo _) | some (.thmInfo _) => false
     | _ => true)

/-- The free variables `e` depends on, closed under the types of those variables. -/
def usedVars (vars : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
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
  -- the section's instances on what is used (the current theory's `Params`, as `module_var`
  -- takes them): where the alias is used alone they are what determines the types
  changed := true
  while changed do
    changed := false
    for v in vars do
      if s.fvarSet.contains v.fvarId! then continue
      let d ← v.fvarId!.getDecl
      unless d.binderInfo.isInstImplicit do continue
      let ts := collectFVars {} (← instantiateMVars d.type)
      if !ts.fvarSet.isEmpty && ts.fvarIds.all (s.fvarSet.contains ·) then
        s := { s with fvarSet := s.fvarSet.insert v.fvarId!, fvarIds := s.fvarIds.push v.fvarId! }
        changed := true
  return vars.filter fun v => s.fvarSet.contains v.fvarId!

end Clone

end GaudisCrypt
