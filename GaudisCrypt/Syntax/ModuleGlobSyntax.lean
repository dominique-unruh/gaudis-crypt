import GaudisCrypt.Language.ModuleGlobals

/-!
# `glob_vars A`: the global variables of a module, as a getter

`glob_vars A` is `globOfModule A`, the values of the global variables of the module `A`
(`Language/ModuleGlobals.lean`).  (It is to become `glob A` once the EC tactics, which read
`glob` as a footprint region, `Logic/ECGlob.lean`, are moved over to it.)

It is meant for a single abstract module: a module parameter, a declared module, or an opaque
constant.  For anything else, a module defined by `module A` (or any definition) or an
application `A(B)`, it warns: EasyCrypt's parser rewrites `glob` of such a module into the `glob`s
of its parts (the variables of its code, the `glob` of its arguments), which need not be the
globals that the module's procedures declare.
-/

namespace GaudisCrypt

namespace ModuleGlobSyntax

open Lean Meta

/-- Why `glob_vars` of the elaborated `e` (written as the syntax `stx`) is not EC's `glob`, if it
is not: `none` for a single abstract module. -/
def concreteReason (stx : Syntax) (e : Lean.Expr) : MetaM (Option MessageData) := do
  unless stx.isIdent do
    return some m!"it is not a single module name"
  let e ← instantiateMVars e
  match e.getAppFn with
  | .fvar _ => return none
  | .const c _ =>
    let some info := (← getEnv).find? c | return none
    if info.hasValue then
      return some m!"`{.ofConstName c}` is a concrete module (a definition)"
    return none
  | _ => return some m!"it is not a single module name"

end ModuleGlobSyntax

/-- `glob_vars A`: the values of the global variables of the module `A` (`globOfModule A`).
Warns unless `A` is a single abstract module (see the module docstring). -/
syntax (name := globVarsStx) "glob_vars " term:max : term

open Lean Elab Term in
elab_rules : term
  | `(glob_vars $A) => do
    let e ← elabTerm (← `(globOfModule $A)) none
    let e ← instantiateMVars e
    if e.isAppOf ``globOfModule then
      if let some why ← ModuleGlobSyntax.concreteReason A e.appArg! then
        logWarningAt A m!"`glob_vars` of something other than a single abstract module: {why}. \
          EasyCrypt would rewrite `glob` here into the `glob`s of the module's parts, which need \
          not agree with the globals its procedures declare."
    return e

end GaudisCrypt
