import GaudisCrypt.Syntax.ProgramSyntax
import GaudisCrypt.Language.Modules
import GaudisCrypt.Syntax.CloneRegistry
import GaudisCrypt.Syntax.TheoryRegistry
import GaudisCrypt.Syntax.ModuleVar
import GaudisCrypt.Language.ModuleGlobals

open GaudisCrypt

/-!
# Concrete syntax for modules

Surface syntax for module types (`procmod`, `×ₘ`, `→ₘ`), for the `moduletype` and `module`
commands, and the tactics the commands use in the proofs they emit.  Program and procedure
syntax is in `ProgramSyntax.lean`.

## Module types — `moduletype Name { … }`

A top-level command declaring a record-like module type, e.g.:
```
moduletype TwoProcs {
  proc enc (k : Nat, m : Nat) -> Bool;
  module aux : ModuleTypeRep.arr (ModuleTypeRep.proc (procsig (Nat) -> Nat)) ModuleTypeRep.unit;
}
```
where each field's type is a `ModuleTypeRep`.  A field may also be written `proc fᵢ (A₁, …) -> R;` as
shorthand for `module fᵢ : ModuleTypeRep.proc (procsig (A₁, …) -> R);`, with the arguments
optionally named as above — the one place where a parameter name is kept (in
`@[gaudiProcParamNames]`, a `ProcedureSignature` holding only types).  It generates `Name`
(the corresponding `Module`), a record `Name.Structure` with fields `fᵢ : Module Tᵢ` — a `proc`
field getting the `Module.Proc (procsig …)` spelling of that, the one a `module`-declared procedure
carries — accessors `Name.fᵢ`, a constructor `Name.mk`, a destructor `Name.structure`, and
`@[simp]` lemmas relating them: `Name.fᵢ.mk_simp` reads a field back off a `mk`, and
`Name.mk_destruct`/`Name.destruct_mk` are the round trip through `Name.structure`.
-/

namespace GaudisCrypt

/-! ### Module type of a procedure — `procmod (…) -> R`

`procmod (T, …) -> R` is `Module.Proc (procsig (T,…) -> R)`: the same surface as `proctype`, but
producing the *module* type of a procedure rather than the `Procedure` type.  It is a `Type`, and
so composes with the other module type formers (`Module.Arr`/`→ₘ`, `Module.Prod`/`×ₘ`), not with
the `ModuleTypeRep` constructors — for a type rep write `.proc (procsig (…) -> R)`.

The return type is parsed at precedence `36`, above the usual infix operators, so a trailing one
groups as `(procmod (…) -> R) ⊙ …` rather than folding into `R`.  A product/function *return* type
therefore needs parentheses: `procmod (…) -> (A × B)`.  (No `uses` clause: for a
procedure-with-holes module type write `ModuleTypeRep.arr` explicitly.)

An argument may be named — `procmod (h : G, m : F) -> Bool` — and the name is then dropped, a
`ProcedureSignature` recording types only.  `moduletype` is the one place where a name is kept
(in `@[gaudiProcParamNames]`). -/

syntax "procmod " "(" proc_arg,* ")" (" → " <|> " -> ") term:36 : term

macro_rules
  | `(procmod ( $params:proc_arg,* ) → $ret:term) => `(procmod ( $params,* ) -> $ret)
  | `(procmod ( $params:proc_arg,* ) -> $ret:term) =>
      -- the names, if any, go the same way as in `procsig`: nowhere
      `(_root_.GaudisCrypt.Module.Proc (procsig ( $params,* ) -> $ret))

open Lean PrettyPrinter in
@[app_unexpander _root_.GaudisCrypt.Module.Proc]
def unexpandProcMod : Unexpander
  | `($_ $sig) => do
      let some (ps, r) := procsigParts? sig.raw | throw ()
      `(procmod ( $ps,* ) → $r)
  | _ => throw ()

end GaudisCrypt

open GaudisCrypt

/-! ## Concrete syntax for module types

`M →ₘ N` is `Module.Arr M N` and `M ×ₘ N` is `Module.Prod M N`: the arrow and the product on the
*types* of modules (`Module T`, a name declared by `moduletype`, …), each side classified by an
`IsModule` instance.  Precedences mirror `→`/`×`: `×ₘ` (35) binds tighter than `→ₘ` (25), both
right-associative.  Both are `scoped` to `GaudisCrypt`, so `open`ing that namespace activates them.

`procmod (…) -> R` is the third of them: the module type `Module.Proc (procsig (…) -> R)`.

`ModuleTypeRep` itself has no infix notation; its constructors are written
`.proc`/`.arr`/`.prod`/`.unit` by dot notation. -/
namespace GaudisCrypt
scoped infixr:35 " ×ₘ " => _root_.GaudisCrypt.Module.Prod
scoped infixr:25 " →ₘ " => _root_.GaudisCrypt.Module.Arr

/-- The expression of an application `F(X)` of modules: the application of their expressions,
reduced. -/
theorem Module.expression_app {M N : Type 1} [IsModule M] [IsModule N] (F : Module.Arr M N)
    (X : M) :
    (Module.cast N (Module.app F X)).expression =
      ((Module.cast _ F).expression.app (Module.cast M X).expression).reduce := by
  rw [Module.cast_app]; rfl

open Lean Meta in
/-- `(F(X)).expression = (F.expression.app X.expression).reduce`, its right side and proof, for
`e` that expression; `none` if `e` is not one or the casts do not drop. -/
def Module.expressionApp? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) :=
  -- (at default transparency: a module type `Orc` is a definition of `Module Orc.typeRep`, which
  -- `simp`'s transparency does not unfold)
  withDefault do
    let_expr Module.expression _ a := e | return none
    let_expr Module.app M N iM iN F X := a | return none
    try
      let rhs ← mkAppM ``ModuleExpression.reduce #[← mkAppM ``ModuleExpression.app
        #[← mkAppM ``Module.expression #[F], ← mkAppM ``Module.expression #[X]]]
      let pf := mkAppN (mkConst ``Module.expression_app) #[M, N, iM, iN, F, X]
      let ty ← mkEq e rhs
      unless ← isDefEq (← inferType pf) ty do return none
      return some (rhs, ← mkExpectedTypeHint pf ty)
    catch _ => return none

open Lean Meta in
/-- `(F(X)).expression` is `(F.expression.app X.expression).reduce` (`Module.expression_app`, the
casts along `rfl` of a module type's `IsModule` dropped): what a functor applied to a module inside
another one's procedure (`A(Log(O))`) is normalized with, by the `X.expression_eq` the `module`
command proves. -/
simproc_decl Module.expressionAppSimproc (Module.expression _) := fun e => do
  let some (rhs, pf) ← Module.expressionApp? e | return .continue
  return .done { expr := rhs, proof? := some pf }

/-- The δ-step under `reduce`: a procedure with holes applied to the tuple of the procedures
filling them is the procedure instantiated. -/
theorem ModuleExpression.reduce_delta {holes : HoleSigs} {sig : ProcedureSignature}
    (ne : holes.NonEmpty) (p : ProcedureWithHoles holes sig) (inst : holes.Instantiation) :
    ((ModuleExpression.procHoles ne p).app inst.toModuleExpr).reduce =
      .proc (p.instantiate inst) := by
  rw [ModuleExpression.reduce_step (.delta ne p inst), ModuleExpression.reduce_proc]

open Lean Meta in
/-- The instantiation of `holes` that the tuple `T` writes out (`(proc q₁).pair (… unit)`, as
`HoleSigs.Instantiation.toModuleExpr` gives it), or `none`. -/
partial def ModuleExpression.instantiationOf? (holes T : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let_expr HoleSigs.cons _ rest := ← whnf holes | return none
  let_expr ModuleExpression.pair a b := T | return none
  let_expr ModuleExpression.proc _ q := a | return none
  if (← whnf rest).isConstOf ``HoleSigs.empty then
    return if b.isConstOf ``ModuleExpression.unit then some q else none
  let some i ← instantiationOf? rest b | return none
  return some (← mkAppM ``Prod.mk #[q, i])

open Lean Meta in
/-- `((procHoles ne p).app T).reduce = .proc (p.instantiate inst)` for `T` the tuple of the
procedures filling `p`'s holes (`ModuleExpression.reduce_delta`): its right side and proof. -/
def ModuleExpression.reduceDelta? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) :=
  withDefault do
    let_expr ModuleExpression.reduce m := e | return none
    let_expr ModuleExpression.app f T := m | return none
    let_expr ModuleExpression.procHoles holes sig ne p := f | return none
    try
      let some inst ← ModuleExpression.instantiationOf? holes T | return none
      let pf := mkAppN (mkConst ``ModuleExpression.reduce_delta) #[holes, sig, ne, p, inst]
      let rhs ← mkAppM ``ModuleExpression.proc
        #[mkAppN (mkConst ``ProcedureWithHoles.instantiate) #[holes, sig, p, inst]]
      let ty ← mkEq e rhs
      unless ← isDefEq (← inferType pf) ty do return none
      return some (rhs, ← mkExpectedTypeHint pf ty)
    catch _ => return none

/-- The δ-step `ModuleExpression.reduceDelta?`, which `reduce_simp` does not take: what a functor
applied to a module inside another one's procedure (`A(Log(O))`) is normalized with, by the
`X.expression_eq` the `module` command proves. -/
simproc_decl ModuleExpression.reduceDeltaSimproc (ModuleExpression.reduce _) := fun e => do
  let some (rhs, pf) ← ModuleExpression.reduceDelta? e | return .continue
  return .done { expr := rhs, proof? := some pf }

open Lean Meta in
/-- `acc (Module.pair' …)`, a module type's accessor (`Oracle.o`, one with an `acc.mk_simp`) applied
to a record already unfolded to its pairs, unfolded to its `Module.fst'`/`snd'` chain (which
`Module.fst_pair'`/`snd_pair'` then take apart).  `acc.mk_simp` comes too late for this: `N.mk` is
unfolded under the accessor first (`Oracle.o LRO` with the module `LRO` unfolded).  Only for a
record: the `apply_simp` of a functor is stated on its accessors (`Oracle.o (Log X)`). -/
def Module.accessorOfPair? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let .const c _ := e.getAppFn | return none
  unless (← getEnv).contains (c ++ `mk_simp) do return none
  let some arg := e.getAppArgs.back? | return none
  unless arg.isAppOf ``Module.pair' do return none
  withDefault (delta? e)

dsimproc_decl Module.accessorPairSimproc (_) := fun e => do
  let some e' ← Module.accessorOfPair? e | return .continue
  return .visit e'
end GaudisCrypt

/-! ## Reporting what a command declared

`moduletype` and `module` both emit a whole batch of declarations from one command.  Each of them
is described by a `DeclInfo`, which carries the two things a user can be told about a generated
name: a one-line `blurb`, listed by `logDeclared` in an info message right after the command, and
a full `doc`, attached by `docDeclared` as the declaration's docstring so that hovering over
`X.f.apply_simp` explains what that lemma is.  Both live here, ahead of both commands, because
`moduletype` (below) is the first user. -/
namespace GaudisCrypt.ModuleDecl

open Lean Elab Command

/-- One declaration a `module`/`moduletype` command generated, and what to say about it: `blurb`
is the one-line description `logDeclared` puts in the `Defined:` listing, `doc` the Markdown
docstring `docDeclared` attaches to the declaration itself.

`name` is the *short* name, as the command spelled it — it is resolved against the current
namespace, which is where the commands put what they declare. -/
structure DeclInfo where
  /-- The generated declaration's name, as the command spelled it (short, unqualified by the
  current namespace). -/
  name : Name
  /-- One line, for the `Defined:` listing: what this declaration is. -/
  blurb : String
  /-- The docstring to attach, in Markdown: what this declaration is *for*, spelled out. -/
  doc : String

/-- The full name of a generated declaration: `declared` holds short names, and the commands put
what they declare in the current namespace.  `none` if no such constant exists — a `moduletype`
field or a `proc` whose declaration failed leaves gaps. -/
private def resolveDeclared (n : Name) : CommandElabM (Option Name) := do
  let env ← getEnv
  let qualified := (← getCurrNamespace) ++ n
  if env.contains qualified then return some qualified
  if env.contains n then return some n
  return none

/-- Attach each generated declaration's docstring, so that hovering over it in the editor — and
doc-gen4's API docs — explain what the command made it for.  The declarations these commands emit
have no source text of their own to carry a doc comment, so the docstring is put into the
environment directly (`addDocStringCore`, i.e. Markdown, as if it had been written as `/-- … -/`
in front of the declaration).

Silently skips a name that does not resolve: a batch is reported even when a field or a procedure
failed to elaborate. -/
def docDeclared (declared : Array DeclInfo) : CommandElabM Unit := do
  for d in declared do
    if let some n ← resolveDeclared d.name then
      addDocStringCore n d.doc

/-- The keyword a generated declaration would carry had it been written by hand — `def`, `lemma`,
`instance`, `structure` — so that the `Defined:` listing says what kind of thing each name is.

Read off the environment rather than being told by the command: what was actually declared cannot
drift from what is reported.  `none` when the name does not resolve, a batch being reported even
when a field or a procedure failed to elaborate. -/
private def declKeyword (n : Name) : CommandElabM (Option String) := do
  let some n ← resolveDeclared n | return none
  let env ← getEnv
  let some info := env.find? n | return none
  -- an instance is a `def` in the environment; the attribute is what tells the two apart
  if Meta.isInstanceCore env n then return some "instance"
  return some <| match info with
    | .thmInfo _ => "lemma"
    | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque"
    | .inductInfo _ => if isStructure env n then "structure" else "inductive"
    | .ctorInfo _ => "constructor"
    | _ => "def"

/-- A link that inserts `suggestion` over `range` and then moves the cursor to `newSelection`.
Same idea as `Lean.Meta.Hint.textInsertionWidget` — whose link text is fixed to `[apply]` and
which leaves the cursor where it was — and as ProofWidgets' `MakeEditLink`, which needs the
document's URI up front; here it is read from the infoview's position context instead. -/
@[widget_module]
def insertLinkWidget : Widget.Module where
  javascript := "
import * as React from 'react';
import { EditorContext, EnvPosContext } from '@leanprover/infoview';

const e = React.createElement;
export default function ({ range, suggestion, newSelection, hoverText, linkText }) {
  const pos = React.useContext(EnvPosContext)
  const ec = React.useContext(EditorContext)
  async function onClick() {
    await ec.api.applyEdit({ changes: { [pos.uri]: [{ range, newText: suggestion }] } })
    if (newSelection) await ec.revealLocation({ uri: pos.uri, range: newSelection })
  }
  return e('span', {
      onClick,
      title: hoverText,
      className: 'link pointer dim font-code',
      style: { color: 'var(--vscode-textLink-foreground)' }
    },
    linkText)
}"

/-- The width of `s` in UTF-16 code units — what LSP positions count in. -/
private def utf16Width (s : String) : Nat := s.foldl (fun w c => w + c.utf16Size.toNat) 0

/-- Report the declarations a `module`/`moduletype` command generated, as
```
Defined:
  def X.g.procedure — body of proc g
```
where each *name* is a link that inserts `#check <name>` right after the command and puts the
cursor at the end of the inserted line (the same edit is also offered as a code action).  Each
`DeclInfo`'s `blurb` is the description shown after the name; its `doc` is what `docDeclared`
attaches to the declaration, and is not repeated here.

Each name is prefixed as it would be written by hand: the `@[simp]` attribute when the generated
lemma carries it — so the listing says not only what exists but what will fire on its own — and
then the declaration's keyword (`declKeyword`), which distinguishes the definitions from the
lemmas about them. -/
def logDeclared (ref : Syntax) (declared : Array DeclInfo) : CommandElabM Unit := do
  if declared.isEmpty then return
  -- read off the attribute rather than being told about it: the commands apply `@[simp]` with the
  -- declaration, so the extension's state is the one thing that cannot drift from what was emitted.
  -- `declared` holds the *short* names (see below), so a name is looked up in the current namespace
  -- as well, which is where the commands put what they declare.
  let simpLemmas := (Meta.simpExtension.getState (← getEnv)).lemmaNames
  let ns ← getCurrNamespace
  let isSimp := fun (n : Name) =>
    simpLemmas.contains (.decl (ns ++ n)) || simpLemmas.contains (.decl n)
  -- the edit's range is empty and sits at the command's tail, so applying it *inserts* the
  -- `#check` on the following line rather than overwriting anything
  let some tailPos := ref.getTailPos? | return
  let range : Lean.Syntax.Range := ⟨tailPos, tailPos⟩
  let lspRange := (← getFileMap).utf8RangeToLspRange range
  let mut msg : MessageData := "Defined:"
  for ⟨n, blurb, _⟩ in declared do
    let line := s!"#check {n}"
    let newText := "\n" ++ line
    let title := s!"Insert `{line}`"
    -- end of the inserted line: one line below the command, past the text just written
    let caret : Lsp.Position := ⟨lspRange.start.line + 1, utf16Width line⟩
    -- the code-action (lightbulb) counterpart of the link
    pushInfoLeaf <| .ofCustomInfo {
      stx := Syntax.ofRange (ref.getRange?.getD range)
      value := Dynamic.mk ({ edit := { range := lspRange, newText := newText }
                             codeActionTitle := title
                             suggestion := { suggestion := newText } } :
                           Lean.Meta.Tactic.TryThis.TryThisInfo) }
    let link : MessageData := .ofWidget
      { id := ``insertLinkWidget
        javascriptHash := insertLinkWidget.javascriptHash
        props := return json%
          { range: $(lspRange),
            suggestion: $(newText),
            newSelection: $(({ start := caret, «end» := caret } : Lsp.Range)),
            hoverText: $(title),
            linkText: $(n.toString) } }
      n.toString
    let attrs := if isSimp n then "@[simp] " else ""
    let kw := ((← declKeyword n).map (· ++ " ")).getD ""
    msg := msg ++ m!"\n{attrs}{kw}{link} — {blurb}"
  msg := msg ++ "\n\n(Click to insert `#check symbolname`.)"
  logInfoAt ref msg

end GaudisCrypt.ModuleDecl

/-! ## Lean parameters of a `module`/`moduletype` declaration

Both commands take, after the name, a list of ordinary Lean binders — types, values, implicit and
instance arguments — exactly as `def` and `theorem` do:
```
moduletype Sized (n : Nat) { proc f (Fin n) -> Bool; }
module Twice (n : Nat) using (S : Sized n) { … }
```
Every declaration the command generates is abstracted over those binders, and every reference one
generated declaration makes to another passes them along by name (`X.typeRep (n := n)`, so that
implicit and instance parameters travel too).  That is the whole of the semantics: a parameterised
declaration is the declaration it would be with those binders written on it by hand.

A parameter may also come from a section `variable`, and then need not be written at all:
```
variable (n : Nat)

moduletype Sized { proc f (Fin n) -> Bool; }
module Twice using (S : Sized n) { … }
```
means the same as the pair above.  A section variable the declaration mentions anywhere — in a
field type, in a procedure body, in a module parameter's type — becomes a Lean parameter of it,
in front of the ones it writes itself, together with the variables it depends on and the instance
variables that are about them (`variable {α} [Inhabited α]`; using `α` brings the instance too).
Lean's own auto-inclusion is left the variables no declaration of the batch mentions (instance
variables about nothing the batch mentions, say): it works per declaration, by use, and the
generated declarations of one command refer to one another and so all have to take the same
parameters.

The *module* parameters are a different thing and are now written after `using`.  They used to be
written in the same position as the Lean parameters are, and they look like a Lean binder list
that got a comma in it — which is not valid Lean binder syntax.  Rather than let that fail in the
parser with a message about the comma, `gaudi_param` parses such a group and the commands reject it
themselves, pointing at `using`.  A single module parameter, `(S : CommitmentScheme)`, *is* valid
Lean binder syntax and so parses as a Lean parameter; that is a warning (`linter.gaudisCrypt.using`,
below), not an error, since a module-typed Lean parameter is a legitimate — if unusual — thing to
want. -/

open Lean Parser Term in
/-- `Lean.Parser.Term.bracketedBinder` under a name that `syntax` will accept: the core one is not
tagged for use in generated parsers ("refusing to generate code for imported parser declaration"),
and the attribute is what makes an alias of it usable. -/
@[run_parser_attribute_hooks] def gaudiBinder : Parser := bracketedBinder

/-- One entry of a `module`/`moduletype` parameter list: an ordinary Lean binder, or a
parenthesised comma-separated group, which is only ever the old spelling of *module* parameters
and exists here to be rejected with a message naming `using`. -/
declare_syntax_cat gaudi_param

syntax (name := gaudiParamBinder) gaudiBinder : gaudi_param
syntax (name := gaudiParamGroup) "(" proc_binder ("," proc_binder)+ ")" : gaudi_param

register_option linter.gaudisCrypt.using : Bool := {
  defValue := true
  descr := "(GaudisCrypt) warn when the last Lean parameter of a `module` declaration has a \
module type (`IsModule`), which usually means `using` was meant instead"
}

namespace GaudisCrypt.ModuleDecl

open Lean Elab Command Meta Term

/-- The binder syntax of a `gaudi_param` list, with the comma groups rejected.  `what` names the
command, for the error message. -/
def paramBinders (what : String) (ps : Array (TSyntax `gaudi_param)) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  ps.mapM fun (p : TSyntax `gaudi_param) =>
    if p.raw.getKind == ``gaudiParamBinder then
      pure ⟨p.raw[0]!⟩
    else
      throwErrorAt p
        s!"{what}: a comma-separated group is not a Lean parameter list.  If these are the \
module parameters, write them after `using`."

/-- A binder one of the commands invents for itself — the module an accessor takes, the record
`mk` takes, and so on.  Hygienic, so that a Lean parameter of the same name cannot capture it: the
generated declarations refer to these binders by name, and a user parameter called `m` used to
shadow the module binder in `def X.gen (m : Nat) (m : X (m := m)) : … (Fin (m+1))`, whereupon the
field type read the module where it wanted the number and the whole batch failed from there.

The names are also spelled out rather than single letters, which is a separate matter from the
capture: these are what shows up in every `#check` of a generated declaration and in every goal
one appears in, and the delaborator strips the macro scopes again, so what a reader sees is
`theRecord`, not `theRecord✝`.  Renaming alone would only have moved the collision to a less
likely name; hygiene alone would have left the single letters on display. -/
def internalIdent (base : Name) : CommandElabM Ident :=
  return mkIdent (← MonadQuotation.addMacroScope base)

/-- A name for an anonymous binder position. -/
private def freshParamName (i : Nat) : Ident := mkIdent (Name.mkSimple s!"_gaudiParam{i}")

/-- The Lean parameters of a `module`/`moduletype` declaration: the binders every generated
declaration is abstracted over, and the names that pass them from one to the next. -/
structure LeanParams where
  /-- The binders, every position named (see `nameParams`). -/
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  /-- Their names, in order. -/
  args : Array Ident := #[]

/-- Give every binder position a name, and return the binders so named together with the arguments
that pass them on.  A reference from one generated declaration to another names each parameter, so
it needs a name even for the positions the user left anonymous (`[Inhabited α]`, `(_ : T)`). -/
def nameParams (bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :
    CommandElabM LeanParams := do
  let mut out : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  let mut args : Array Ident := #[]
  let mut n := 0
  for b in bs do
    let k := b.raw.getKind
    if k == ``Lean.Parser.Term.instBinder then
      let opt := b.raw[1]
      if opt.getNumArgs == 0 then
        let id := freshParamName n
        n := n + 1
        let ty : Term := ⟨b.raw[2]⟩
        out := out.push (← `(bracketedBinder| [$id : $ty]))
        args := args.push id
      else
        out := out.push b
        args := args.push ⟨opt[0]⟩
    else if k == ``Lean.Parser.Term.explicitBinder || k == ``Lean.Parser.Term.implicitBinder ||
        k == ``Lean.Parser.Term.strictImplicitBinder then
      let mut ids : Array Syntax := #[]
      for idStx in b.raw[1].getArgs do
        if idStx.isIdent then
          ids := ids.push idStx
          args := args.push ⟨idStx⟩
        else
          let id := freshParamName n
          n := n + 1
          ids := ids.push id.raw
          args := args.push id
      out := out.push ⟨b.raw.setArg 1 (Syntax.node .none nullKind ids)⟩
    else
      throwErrorAt b "module: unsupported parameter binder"
  return { binders := out, args }

/-- Does `s` mention one of the identifiers `names`?  A name also counts as mentioned when it heads
a field access (`types.Value` is one identifier, not two). -/
partial def mentions (names : List Name) (s : Syntax) : Bool :=
  if s.isIdent then names.any fun n => n == s.getId || n.isPrefixOf s.getId
  else s.getArgs.any (mentions names)

/-- Does `s` mention a constant that takes the section variable `v` of a cloneable theory (a
binder named `v`: the clone name, `Theory.cloneNameVar`, or the parameter package,
`Theory.paramsVar`)?  Identifiers are resolved as they would be here. -/
partial def mentionsConstTaking (v : Name) (s : Syntax) : CommandElabM Bool := do
  let rec takes : Lean.Expr → Bool
    | .forallE n _ b _ => n == v || takes b
    | _ => false
  if s.isIdent then
    let env ← getEnv
    let cs ← try resolveGlobalName s.getId catch _ => pure []
    return cs.any fun (c, _) => (env.find? c).any (takes ·.type)
  s.getArgs.anyM (mentionsConstTaking v)

/-- The subject of each section restriction, indexed by binder position. Use the
elaborated class application so named instances and `declare module` agree. The logic
layer defines `Module.Declared` and need not be imported to use module syntax. -/
private def restrictionSubjects (vars : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :
    CommandElabM (Std.HashMap Nat (Array Name)) := do
  let declared := `GaudisCrypt.Module.Declared
  unless (← getEnv).contains declared do return {}
  let instIndices := (Array.range vars.size).filter fun i =>
    vars[i]!.raw.getKind == ``Lean.Parser.Term.instBinder
  if instIndices.isEmpty then return {}
  runTermElabM fun xs => do
    -- Grouped section variables can contribute several locals, but each instance
    -- binder contributes exactly one, in declaration order.
    let insts ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isInstImplicit
    let mut subjects := {}
    for i in instIndices, inst in insts do
      let ty ← whnfR (← instantiateMVars (← inferType inst))
      if ty.isAppOfArity declared 4 then
        let subject := ty.getArg! 2
        let deps ← (collectFVars {} subject).fvarIds.mapM fun f => return (← f.getDecl).userName
        subjects := subjects.insert i deps
    return subjects

/-- The section variables (`variable (types : CommitmentTypes)`) that a declaration written as
`stx` uses, to go in front of the parameters `own` it writes itself: the ones whose names `stx`
mentions, the ones those in turn mention, and the instance variables among them that are about
variables already taken.  A variable whose name `own` binds is left alone — the written binder
wins — and so is one whose name is in `shadow`, the module parameters of a `module` (`using (O,
D)`): as in EasyCrypt, where a local module's parameter `D` hides the section's declared `D`.

The section variables a declaration uses have to *become* Lean parameters of it rather than be
left to Lean's own auto-inclusion, because a `module`/`moduletype` is a batch of declarations that
refer to one another by name (`X.typeRep (types := types)`): auto-inclusion puts a variable only
in those declarations whose body happens to mention it, and a reference from one of the batch to
another would then be missing an argument.  Only the variables that no declaration of the batch
takes a stand on — mentioned by none of them — are left to it. -/
def sectionBinders (stx : Syntax) (own : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (shadow : Array Name := #[]) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  -- inside a cloneable theory (`Syntax/Theory.lean`), one binder per name (`{α β : Type}` as
  -- `{α : Type} {β : Type}`): a declaration takes the variables it uses, not the whole group one
  -- of them was declared in (elsewhere the group: code writes its types as arguments,
  -- `DPRIMITIVE p f_in f_out`)
  let inTheory := (Theory.theoryOf? (← getEnv) (← getCurrNamespace)).isSome
  let vars := (← getScope).varDecls.flatMap fun b =>
    let k := b.raw.getKind
    if inTheory && (k == ``Lean.Parser.Term.explicitBinder ||
        k == ``Lean.Parser.Term.implicitBinder || k == ``Lean.Parser.Term.strictImplicitBinder) &&
        b.raw[1].getNumArgs > 1 then
      b.raw[1].getArgs.map fun id => ⟨b.raw.setArg 1 (Syntax.node .none nullKind #[id])⟩
    else #[b]
  let ownNames ← own.flatMapM fun b => getBracketedBinderIds b.raw
  -- (for the record of the generated declarations' section variables, `Syntax/Theory.lean`)
  Theory.ownBindersRef.set ((← read).cmdPos, ownNames.filter (!·.isAnonymous))
  if vars.isEmpty then return #[]
  -- what each section binder declares, without the anonymous positions (`[Inhabited α]`) and
  -- without the names the declaration binds itself
  let names ← vars.mapM fun b => return (← getBracketedBinderIds b.raw).toList.filter fun n =>
    n != .anonymous && !ownNames.contains n && !shadow.contains n
  let mut used := vars.map fun _ => false
  -- inside a cloneable theory (`Syntax/Theory.lean`), a declaration that mentions a constant
  -- taking the clone name or the parameter package takes it too: such a constant is applied to
  -- it implicitly, without its name being written.  (One that mentions none does not: a module
  -- type of the theory is then the same in every clone at the same types, as EC's are,
  -- structurally.)
  let marker := if inTheory then Theory.markerVars else []
  let taken ← marker.filterM fun v => mentionsConstTaking v stx
  for i in [0 : vars.size] do
    if !names[i]!.isEmpty && (mentions names[i]! stx ||
        taken.any (names[i]!.contains ·)) then
      used := used.set! i true
  -- inside a cloneable theory, an instance variable about a constant that takes the package
  -- (`[Inhabited rand]`, `rand := BitWord.word l` with `l` an operator of the theory) is about
  -- the package (the clone name likewise)
  let about ← vars.mapM fun b =>
    if b.raw.getKind == ``Lean.Parser.Term.instBinder then
      marker.filterM fun v => mentionsConstTaking v b.raw
    else pure []
  -- A used binder needs its entire type. In the reverse direction, [Module.Declared A S]
  -- belongs to A. Using S (or just its clone name) must not introduce A.
  let subjects ← restrictionSubjects vars
  for _ in [0 : vars.size] do
    let mut changed := false
    for i in [0 : vars.size] do
      let isInst := vars[i]!.raw.getKind == ``Lean.Parser.Term.instBinder
      for j in [0 : vars.size] do
        if i == j || names[j]!.isEmpty then continue
        unless mentions names[j]! vars[i]!.raw ||
            about[i]!.any (names[j]!.contains ·) do continue
        if used[i]! && !used[j]! then
          used := used.set! j true
          changed := true
        if used[j]! && !used[i]! && isInst then
          if let some deps := subjects[i]? then
            unless names[j]!.any deps.contains do continue
          used := used.set! i true
          changed := true
    unless changed do break
  return (Array.range vars.size).filterMap fun i => if used[i]! then some vars[i]! else none

/-- How a generated declaration refers to another one: bare when there are no parameters, and
`X.f (a₁ := a₁) … (aₙ := aₙ)` when there are.  *Named* arguments, not `@`: `@` would also expose
the section variables auto-included in the referenced declaration,
which are none of this command's business, while a name reaches an implicit or instance parameter
without disturbing them. -/
def LeanParams.ref (P : LeanParams) (id : Ident) : CommandElabM Term := do
  if P.args.isEmpty then return id
  let named : Array (TSyntax ``Lean.Parser.Term.namedArgument) ←
    P.args.mapM fun a => `(Lean.Parser.Term.namedArgument| ($a := $a))
  `($id $(named.map fun a => (⟨a.raw⟩ : Term))*)

/-- Run `k` with the Lean parameters in the local context, so that a term mentioning them (a
procedure body, a signature to be read back) can be elaborated. -/
def LeanParams.withBinders {α} (P : LeanParams) (k : TermElabM α) : TermElabM α :=
  Term.elabBinders (P.binders.map (·.raw)) fun _ => k

/-- Warn when the last Lean parameter of a `module` declaration has a module type, which almost
always means the module parameters were written without `using`.  Silent when the declaration has a
`using` clause (the author has then clearly chosen), and suppressed by
`set_option linter.gaudisCrypt.using false`. -/
def warnModuleTypedParam (P : LeanParams) : CommandElabM Unit := do
  let bs := P.binders
  unless (← getOptions).get linter.gaudisCrypt.using.name true do return
  let some last := bs.back? | return
  unless last.raw.getKind == ``Lean.Parser.Term.explicitBinder do return
  unless last.raw[1].getNumArgs == 1 && last.raw[2].getNumArgs == 2 do return
  let x : Term := ⟨last.raw[1][0]⟩
  let ty : Term := ⟨last.raw[2][1]⟩
  let isMod ← runTermElabM fun _ => do
    try
      Term.elabBinders (bs.pop.map (·.raw)) fun _ => do
        let tyE ← Term.elabType ty
        Term.synthesizeSyntheticMVarsNoPostponing
        let cls ← mkAppM ``GaudisCrypt.IsModule #[← instantiateMVars tyE]
        return (← synthInstance? cls).isSome
    catch _ => return false
  if isMod then
    logWarningAt last m!"module: the Lean parameter `{x}` has a module type ({ty}).  If it is \
meant to be a module parameter, write it after `using`.\n\n\
Disable this warning with `set_option linter.gaudisCrypt.using false`."

end GaudisCrypt.ModuleDecl

namespace GaudisCrypt

open Lean Elab Tactic Meta in
/-- `intro _`: introduce one hypothesis under an inaccessible name.  Same step
`Elab.Tactic.evalIntro` takes for a `_` argument (`MVarId.intro `_`). -/
def introAnonymous : TacticM Unit :=
  liftMetaTactic fun g => return [(← g.intro `_).2]

open Lean Elab Tactic Meta in
/-- `apply c` for a constant `c`, named rather than parsed.  `Elab.Tactic.evalApply` on an ident
resolves it to exactly this constant (`Term.resolveId?`) and then calls `MVarId.apply`; the
`synthesizeSyntheticMVarsNoPostponing` afterwards is its too, for the instance metavariables the
`apply` may leave. -/
def applyConst (c : Name) : TacticM Unit := withMainContext do
  let e ← mkConstWithFreshMVarLevels c
  let gs ← (← getMainGoal).apply e (term? := some m!"`{e}`")
  Term.synthesizeSyntheticMVarsNoPostponing
  replaceMainGoal gs

/-- `try tac`, which is `first | tac | skip`.

The `first | t₁ | … | tₙ` these scripts use is spelled `t₁ <|> … <|> tₙ` below: that is what
`Elab.Tactic.evalFirst` chains its alternatives with, and `TacticM`'s `MonadExcept` instance is the
backtracking one (`Tactic.tryCatchRestore`), so a failed alternative is rolled back. -/
def tryTac (tac : Lean.Elab.Tactic.TacticM Unit) : Lean.Elab.Tactic.TacticM Unit :=
  tac <|> pure ()

open Lean Elab Tactic in
/-- `repeat tac`: run `tac` on the main goal until it fails, rolling the failing attempt back.
The loop `Elab.Tactic.evalRepeat` runs, including its `withoutRecover`. -/
def repeatTac (tac : TacticM Unit) : TacticM Unit :=
  withoutRecover do
    while true do
      try tac
      catch _ => break

open Lean Elab Tactic Meta in
/-- `repeat' tac`: apply `tac` to every goal, recursively to the subgoals it produces, until it
fails on all of them.  `Elab.Tactic.evalRepeat'` is `Meta.repeat'` over the goal list with `tac`
run on one goal at a time, which is what this is. -/
def repeatAllTac (tac : TacticM Unit) : TacticM Unit := do
  let step (g : MVarId) : TacticM (List MVarId) := do
    setGoals [g]; tac; getGoals
  setGoals (← Meta.repeat' step (← getGoals))

open Lean Elab Tactic Meta in
/-- `simp only [c₁, …, cₙ]` on the main goal, as a `TacticM` function, with the constants given as
`Name`s instead of as syntax — so that a rename of one of them is a compile error here rather than
a proof that stops working somewhere downstream.

Assembled the way `Elab.Tactic.mkSimpContext` assembles a `simp only`: the theorem set starts from
`simpOnlyBuiltins` (`eq_self`, `iff_self`) and nothing else, there are no simprocs, and each
argument is added as a rewrite rule or as a definition to unfold according to whether its type is a
`Prop` — the same split `Elab.Tactic.elabDeclToUnfoldOrTheorem` makes.  `extraSets` are whole simp
sets (`simp only [module_accessor]`), which `simp only` keeps in their own slots of the theorem
array rather than merging into the argument set.

Failure on a goal it does not change is `Simp.Config.failIfUnchanged`, on by default and left that
way: the `try`s and `first`s around these scripts depend on it. -/
def simpOnlyConsts (names : Array Name) (extraSets : Array SimpTheorems := #[]) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let mut thms ← simpOnlyBuiltins.foldlM (·.addConst ·) ({} : SimpTheorems)
    for n in names do
      if (← isProp (← getConstVal n).type) then
        thms ← thms.addConst n
      else
        thms ← thms.addDeclToUnfold n
    let ctx ← Simp.mkContext (simpTheorems := #[thms] ++ extraSets)
      (congrTheorems := ← getSimpCongrTheorems)
    match (← simpGoal mvarId ctx (simprocs := #[])).1 with
    | none => replaceMainGoal []
    | some (_, mvarId) => replaceMainGoal [mvarId]

open Lean Elab Tactic Meta in
/-- The `module_accessor` simp set (`Modules.lean`), as `simp only [module_accessor]` picks it up:
a whole extension, pushed into its own slot of the theorem array rather than merged in with the
named constants. -/
def moduleAccessorTheorems : TacticM SimpTheorems := do
  let some ext ← getSimpExtension? `module_accessor
    | throwError "the `module_accessor` simp set is not registered"
  ext.getTheorems

open Lean Elab Tactic in
/-- The accessor `moduletype` hands these tactics is spelled relative to the namespace the
declaration sits in (`TestModule.f` inside `namespace Experiment`), so it has to be resolved where
the proof runs, exactly as the ident spliced into a `simp only` used to be.  The fixed lemma names
around it need none of this: they are `` `` ``-literals, resolved when this file compiles. -/
def resolveHere (n : Name) : TacticM Name :=
  realizeGlobalConstNoOverload (mkIdent n)

/-! The lemma lists these scripts share.  They were spelled out in each script while the scripts
were tactic quotations, where nothing could be named or reused; as `Array Name`s they are written
once. -/

/-- Pushes a `.reduce` out of a `.fst`/`.snd`, undoing what a `toModule` left *inside* a composite
expression. -/
def reduceStripInner : Array Lean.Name :=
  #[``ModuleExpression.reduce_fst_inner, ``ModuleExpression.reduce_snd_inner]

/-- `reduceStripInner` with the `.app` and `.pair` positions in front of it: the whole set of
stripping lemmas, for the scripts that unfold `Module.pair` as well. -/
def reduceStripComposite : Array Lean.Name :=
  #[``ModuleExpression.reduce_app_left, ``ModuleExpression.reduce_app_right,
    ``ModuleExpression.reduce_pair_left, ``ModuleExpression.reduce_pair_right] ++ reduceStripInner

/-- The `Module`-level combinators, unfolded down to the `toModule`s they are built from. -/
def moduleCombinators : Array Lean.Name :=
  #[``Module.app, ``Module.app', ``Module.pair, ``Module.pair',
    ``Module.fst, ``Module.fst', ``Module.snd, ``Module.snd',
    ``Module.moduleTypeRep, ``ModuleExpression.toModule, ``Module.varset]

/-- A module's expression is normal. -/
theorem Module.normal_expression {T} (m : Module T) : m.expression.Normal := m.normal.normal

/-- A tuple is normal when its components are (an equivalence, so that `simp` proves the
normality of a nested tuple in one side goal, whatever its depth). -/
theorem ModuleExpression.normal_pair_iff {a b : ModuleExpression} :
    (ModuleExpression.pair a b).Normal ↔ a.Normal ∧ b.Normal :=
  ⟨fun h => by
    cases h with
    | neutral hn => cases hn
    | pair ha hb => exact ⟨ha, hb⟩,
   fun ⟨ha, hb⟩ => .pair ha hb⟩

/-- A record of closed modules built in place (`T.mk { f := M.f, g := M.g }`, EC's subtyping of a
concrete module) unfolds to the `.reduce` of the tuple of their expressions, which is its own
normal form: with these, `simp` drops that `.reduce` (the tuple's components are modules'
expressions, normal), so that a substitution around it reaches the components and passes. -/
def closedRecord : Array Lean.Name :=
  #[``ModuleExpression.reduce_of_normal, ``ModuleExpression.normal_pair_iff,
    ``Module.normal_expression, ``ModuleExpression.Normal.varset, ``and_self, ``and_true]

/-- The opening step `moduleApply` and `procApply` share: unfold the declaration `x`, then the
`Module` combinators, then strip the `.reduce`s that exposes. -/
def moduleUnfoldStep (x : Lean.Name) : Array Lean.Name :=
  #[x] ++ moduleCombinators ++ reduceStripComposite

open Lean Elab Tactic in
/-- Proves the `apply_simp` field of the `X.f.utilities : ModuleTypeUtilities …` that `moduletype`
emits for each field — `∀ m, Module.app accessorModule m = X.f m`, relating the accessor *as a
module* (a projection `.abs` of `ModuleExpression`s) to the accessor *as a Lean function* (a chain
of `Module.fst'`s and `Module.snd'`s).  `acc` is the accessor, unfolded by name; the module needs no
name, being the sibling field's value and hence already inlined in the goal.

Same shape as `moduleApply`: normalise both sides.  Unfolding `acc` and the `Module`-level
combinators leaves `ModuleExpression`s under `.reduce`; the stripping lemmas remove the inner
`.reduce`s that `toModule` left behind, exposing the β-redex `.app (.abs proj) m.expression`, and
`reduce_simp` takes it.  The two trailing steps are `try`: for the *single-field* case the accessor
is the identity, the first `simp only` already closes the goal, and a bare `reduce_simp` would then
fail with "no goals".

A `TacticM` function rather than a `syntax`/`macro_rules` pair, so it adds nothing to the tactic
grammar, and no tactic quotation either: every lemma it names is a `` `` ``-literal, checked when
this file compiles.  `moduletype`'s elaborator passes the accessor's `Name` and invokes it with
`run_tac`. -/
def accessorApply (acc : Name) : TacticM Unit := do
  introAnonymous
  simpOnlyConsts #[← resolveHere acc]
  applyConst ``Module.ext
  -- not `moduleCombinators`/`reduceStripComposite`: the accessor is a `.fst`/`.snd` chain, so the
  -- `.pair` cases of both are not in this script's set and adding them would change what it does
  simpOnlyConsts <| #[``Module.app, ``Module.app', ``Module.fst, ``Module.fst',
    ``Module.snd, ``Module.snd', ``Module.moduleTypeRep, ``ModuleExpression.toModule,
    ``ModuleExpression.reduce_app_left, ``ModuleExpression.reduce_app_right] ++ reduceStripInner
  tryTac reduceSimp
  tryTac <| simpOnlyConsts <| #[``Module.reduce_expression] ++ reduceStripInner

open Lean Elab Tactic in
/-- Proves the `expression_eq` field of `X.f.utilities` — `∀ m, (X.f m).expression =
(proj m.expression).reduce`, the accessor read at the level of expressions.  `acc` is the accessor.

No normalisation here, only unfolding: `Module.fst'`/`snd'` are `toModule`s of the projection, and
each of them leaves a `.reduce` *inside* the next, which the two stripping lemmas pull out until
what is left is one `.reduce` of the whole chain — the right-hand side.  `Module.reduce_expression`
is for the single-field case, where the chain is empty and the two sides differ by exactly the
outermost `.reduce`.

A `TacticM` function, like `accessorApply`, and reached the same way — `moduletype`'s elaborator
passes the accessor's `Name` and invokes it with `run_tac`.  No tactic quotation: the script is
`intro _` followed by one `simp only`, both spelled against the `Meta` API, so every lemma it names
is checked when this file compiles. -/
def accessorExpression (acc : Name) : TacticM Unit := do
  introAnonymous
  simpOnlyConsts <| #[← resolveHere acc,
    ``Module.cast, ``Module.fst', ``Module.snd',
    ``ModuleExpression.toModule, ``Module.reduce_expression] ++ reduceStripInner

end GaudisCrypt

/-- A field `f : Module T` of a `moduletype` declaration. -/
/- A field of a `moduletype` declaration: either `module f : T;` (explicit module type)
or the shorthand `proc f (T₁, …) -> R;` (a procedure field). -/
declare_syntax_cat moduletypeField
syntax "module " ident " : " term ";" : moduletypeField
syntax "proc " ident " (" proc_arg,* ")" (" → " <|> " -> ") term ";" : moduletypeField

/-- `moduletype Name { module f₁ : T₁; … ; module fₙ : Tₙ }` declares a record-like module
type, where each `Tᵢ` is a `ModuleTypeRep`.  A field may also be written
`proc fᵢ (A₁, …) -> R;`, shorthand for `module fᵢ : ModuleTypeRep.proc (procsig (A₁, …) -> R);`.
It expands to: `Name := Module (ModuleTypeRep.prod T₁ (… (ModuleTypeRep.prod Tₙ .varset)))`
(right-nested product of the field types, and last the set of variables the module declares:
every module type has this synthetic last field `vars : Module.Varset`, so that `module X : Name
{ var x : T; … }` fits, and the variables of an abstract module are part of it), a record
`Name.Structure` with fields `fᵢ : Module Tᵢ` (and `vars`, by default `Module.varset ∅`) — written
`Module.Proc sig`
for a `proc` field, so that the record and the procedures a `module` declaration puts into it are
stated in the same terms, which is what lets `simp` chain `X.apply_simp` into `X.f.apply_simp` —
accessors `Name.fᵢ`
(via `Module.fst'`/`Module.snd'`), a constructor `Name.mk`, a destructor `Name.structure`, and
three kinds of `@[simp]` lemma: `Name.fᵢ.mk_simp` (`Name.fᵢ (Name.mk r) = r.fᵢ` — the one that
carries an `X.apply_simp`'s right-hand side on to the field the caller asked for) and the two
round-trips `Name.mk_destruct` / `Name.destruct_mk`; also `Name.mk_globals` (`globalsOfModule
(Name.mk r)` is the union of those of the fields, in the `module_globals` simp set).

What is derivable about an accessor goes into a single `Name.fᵢ.utilities :
ModuleTypeUtilities …` per field — the accessor as a *module* (a projection is a module morphism),
`Name.fᵢ.utilities.accessorModule : Name →ₘ Tᵢ`, plus `…utilities.apply_simp`
(`Module.app …accessorModule m = Name.fᵢ m`) and `…utilities.expression_eq` (the accessor at the
level of expressions: `(Name.fᵢ m).expression = (proj m.expression).reduce`).  Bundling them keeps
one name per field in the namespace instead of one per fact.

A `proc` field may **name** its arguments — `proc commit (h : Value, m : Message) -> Bool;` —
which a `ProcedureSignature` cannot record, holding only their types.  When every argument of a
field has a name, the names are put on that field's accessor in the
`@[gaudiProcParamNames]` attribute (and into its docstring, printing having nowhere to show
them), so that notation about `Name.fᵢ` can bind the parameters by name even for an *abstract*
module of this type — which has no procedure body to read names off.  Naming only some
arguments of a field records nothing and warns.

`Name` may take ordinary Lean parameters, written as for a `def`:
`moduletype Sized (n : Nat) { proc f (Fin n) -> Bool; }`.  Every declaration above is then
abstracted over them and refers to its siblings with them applied (see the section on Lean
parameters).

Everything it declares is reported by `logDeclared`. -/
-- `atomic`, because an implicit parameter `{α : Type}` and the `{ … }` body start with the same
-- token: without it the parser commits to reading the body as one more parameter
syntax "moduletype " ident (atomic(ppSpace gaudi_param))* "{" moduletypeField* "}" : command

open Lean Elab Command GaudisCrypt.ModuleDecl in
elab_rules : command
  | `(moduletype $nm:ident $params:gaudi_param* { $fields:moduletypeField* }) => do
      let ownBs ← paramBinders "moduletype" params
      let P ← nameParams ((← sectionBinders (← getRef) ownBs) ++ ownBs)
      let bs := P.binders
      -- per field: the field name and its `ModuleTypeRep`
      let fns ← fields.mapM fun f => match f with
        | `(moduletypeField| module $fn:ident : $_ ;)         => pure fn
        | `(moduletypeField| proc $fn:ident ( $_,* ) -> $_ ;) => pure fn
        | `(moduletypeField| proc $fn:ident ( $_,* ) → $_ ;)  => pure fn
        | _ => throwUnsupportedSyntax
      -- the argument list of a `proc` field: the declared types, and the names where the field
      -- wrote them (`proc f (h : G, m : F) -> Bool;`).  A `module` field has neither.
      let procArgs ← fields.mapM fun f => match f with
        | `(moduletypeField| proc $_ ( $ps:proc_arg,* ) -> $_ ;)
        | `(moduletypeField| proc $_ ( $ps:proc_arg,* ) → $_ ;) => do
            let some ns := ProgramSyntax.procArgNames ps.getElems | throwUnsupportedSyntax
            let some tys := ProgramSyntax.procArgTypes ps.getElems | throwUnsupportedSyntax
            return some (ns, tys)
        | _ => pure none
      -- the names to record in `@[gaudiProcParamNames]`: all of a field's slots or none of them.
      -- An empty list is still a record — "this procedure is known to take no parameters".
      let mut fieldParamNames : Array (Option (Array Ident)) := #[]
      for i in [0:fields.size] do
        match procArgs[i]! with
        | none => fieldParamNames := fieldParamNames.push none
        | some (ns, _) =>
            if ns.all (·.isSome) then
              fieldParamNames := fieldParamNames.push (some (ns.map (·.get!)))
            else
              if ns.any (·.isSome) then
                logWarningAt fields[i]! "only some parameters of this procedure are named; \
                  names are recorded only if all are"
              fieldParamNames := fieldParamNames.push none
      let Ts ← fields.mapIdxM fun i f => match f with
        | `(moduletypeField| module $_ : $T:term ;) => pure T
        | `(moduletypeField| proc $_ ( $_,* ) -> $ret:term ;)
        | `(moduletypeField| proc $_ ( $_,* ) → $ret:term ;) => do
            let some (_, tys) := procArgs[i]! | throwUnsupportedSyntax
            `(_root_.GaudisCrypt.ModuleTypeRep.proc (ProcedureSignature.mk [$tys,*] $ret))
        | _ => throwUnsupportedSyntax
      -- the field/accessor types are `Module Tᵢ` — except for a `proc` field, which gets the
      -- `Module.Proc sig` spelling of it, the one `module`-declared procedures carry (so that the
      -- record built by `mk` and the procedures put into it are stated in the same terms)
      let fts ← fields.mapIdxM fun i f => match f with
        | `(moduletypeField| module $_ : $T:term ;) => `(_root_.GaudisCrypt.Module $T)
        | `(moduletypeField| proc $_ ( $_,* ) -> $ret:term ;)
        | `(moduletypeField| proc $_ ( $_,* ) → $ret:term ;) => do
            let some (_, tys) := procArgs[i]! | throwUnsupportedSyntax
            `(_root_.GaudisCrypt.Module.Proc (ProcedureSignature.mk [$tys,*] $ret))
        | _ => throwUnsupportedSyntax
      -- the last component of every module type: the set of variables the module declares
      -- (`var x : T;` in `module`), the synthetic field `vars`
      let varsId := mkIdent `vars
      let varsT ← `(_root_.GaudisCrypt.Module.Varset)
      let fns := fns.push varsId
      let Ts := Ts.push (← `(_root_.GaudisCrypt.ModuleTypeRep.varset))
      let fts := fts.push varsT
      fieldParamNames := fieldParamNames.push none
      let n := fns.size
      -- right-nested product of the underlying types
      let prodT ← Ts.pop.foldrM
        (fun T acc => `(_root_.GaudisCrypt.ModuleTypeRep.prod $T $acc)) Ts.back!
      -- generated names
      let nb := nm.getId
      let structId := mkIdent (nb.str "Structure")
      let ctorId   := mkIdent ((nb.str "Structure").str "mk")
      let mkId     := mkIdent (nb.str "mk")
      let structFn := mkIdent (nb.str "structure")
      let moduleTypeId := mkIdent (nb.str "typeRep")
      let accIds   := fns.map fun f => mkIdent (nb ++ f.getId)
      let projId : Nat → Ident := fun i => mkIdent ((nb.str "Structure") ++ fns[i]!.getId)
      let mId ← internalIdent `theModule
      let sId ← internalIdent `theRecord
      -- how the generated declarations refer to one another: with the Lean parameters applied
      let typeRepR ← P.ref moduleTypeId
      let nmR      ← P.ref nm
      let structR  ← P.ref structId
      let ctorR    ← P.ref ctorId
      let mkR      ← P.ref mkId
      let structFnR ← P.ref structFn
      let accRs    ← accIds.mapM P.ref
      let projRs   ← (Array.range n).mapM fun i => P.ref (projId i)
      -- (1) `X.typeRep` names the underlying `ModuleTypeRep`; `X := Module X.typeRep`.  `X` is a
      -- plain (non-reducible) def, so the `IsModule (Module t)` instance does not apply to it and
      -- it gets its own — without which `X` could not appear in a `Module.Arr`/`Module.Prod`.
      elabCommand (← `(def $moduleTypeId $bs* : _root_.GaudisCrypt.ModuleTypeRep := $prodT))
      elabCommand (← `(def $nm $bs* := _root_.GaudisCrypt.Module $typeRepR))
      -- the instance is named explicitly with the very name Lean's own `mkInstanceName` would
      -- have invented for it (`instIsModuleX`), so that it can be reported below — the two cannot
      -- drift apart, since it is the same function that picks it
      let instTy ← `(_root_.GaudisCrypt.IsModule $nmR)
      let instId := mkIdent (← mkInstanceName (bs.map (·.raw)) instTy)
      elabCommand (← `(instance $instId:ident $bs* : $instTy where moduleTypeRep := $typeRepR))
      -- (2) the record structure
      -- (the declared fields, and `vars`, empty unless given)
      let ownFns := fns.pop
      let ownFts := fts.pop
      elabCommand (← `(structure $structId $bs* where
        $[$ownFns:ident : $ownFts:term]*
        $varsId:ident : $varsT := _root_.GaudisCrypt.Module.varset ∅))
      -- (3) accessors: field `i` is `fst (snd^i m)`, or `snd^(n-1) m` for the last.  Beside the
      -- accessor `X.fᵢ` itself, what is derivable about it goes into one `X.fᵢ.utilities :
      -- ModuleTypeUtilities …` — the accessor as a *module* (a projection is a module morphism),
      -- and the two lemmas relating that module and the accessor's expression to the projection.
      -- One declaration per field, rather than one per fact.
      let utilIds := accIds.map fun a => mkIdent (a.getId.str "utilities")
      let eId ← internalIdent `theExpression
      for i in [0:n] do
        let accId := accIds[i]!
        let ft := fts[i]!
        let mut e : Term := mId
        let mut me ← `(_root_.GaudisCrypt.ModuleExpression.var 0)
        let mut pe : Term := eId
        for _ in [0:i] do
          e ← `(_root_.GaudisCrypt.Module.snd' $e)
          me ← `(_root_.GaudisCrypt.ModuleExpression.snd $me)
          pe ← `(_root_.GaudisCrypt.ModuleExpression.snd $pe)
        if i + 1 < n then
          e ← `(_root_.GaudisCrypt.Module.fst' $e)
          me ← `(_root_.GaudisCrypt.ModuleExpression.fst $me)
          pe ← `(_root_.GaudisCrypt.ModuleExpression.fst $pe)
        -- a `proc` field whose parameters are all named also records those names, so that
        -- notation about `MT.f` can bind them even for an abstract module of this type
        match fieldParamNames[i]! with
        | some pns =>
            elabCommand (← `(@[module_accessor, gaudiProcParamNames $pns,*]
              noncomputable def $accId $bs* ($mId : $nmR) : $ft := $e))
        | none =>
            elabCommand (← `(@[module_accessor] noncomputable def $accId $bs* ($mId : $nmR) :
              $ft := $e))
        elabCommand (← `(noncomputable def $(utilIds[i]!) $bs* :
            _root_.GaudisCrypt.ModuleTypeUtilities $nmR $ft $(accRs[i]!) where
          proj := fun $eId => $pe
          accessorModule := _root_.GaudisCrypt.ModuleExpression.toModule
            (m := _root_.GaudisCrypt.ModuleExpression.abs $me)
          apply_simp := by run_tac _root_.GaudisCrypt.accessorApply $(quote accId.getId)
          expression_eq := by run_tac _root_.GaudisCrypt.accessorExpression $(quote accId.getId)))
      -- (4) constructor: right-nested `Module.pair`
      let mut mkBody : Term ← `($(projRs[n-1]!) $sId)
      for i in [0:n-1] do
        let j := n - 2 - i
        let pj := projRs[j]!
        mkBody ← `(_root_.GaudisCrypt.Module.pair' ($pj $sId) $mkBody)
      elabCommand (← `(@[reducible] noncomputable def $mkId $bs* ($sId : $structR) : $nmR :=
        $mkBody))
      -- (4') the globals of a built module: those of its fields (`vars` included)
      let mkGlobalsId := mkIdent (nb.str "mk_globals")
      let fieldGlobals ← (Array.range n).mapM fun i => do
        `(_root_.GaudisCrypt.globalsOfModule ($(projRs[i]!) $sId))
      let globalsRhs ← fieldGlobals.pop.foldrM (fun g acc => `($g ∪ $acc)) fieldGlobals.back!
      elabCommand (← `(@[simp, module_globals] theorem $mkGlobalsId $bs* ($sId : $structR) :
          _root_.GaudisCrypt.globalsOfModule ($mkR $sId) = $globalsRhs := by
        change _root_.GaudisCrypt.ModuleExpression.globals
          (_root_.GaudisCrypt.Module.expression ($mkR $sId)) = _
        simp only [$mkId:ident, _root_.GaudisCrypt.Module.expression_pair',
          _root_.GaudisCrypt.ModuleExpression.globals]
        try rfl))
      -- (5) destructor
      let args ← (Array.range n).mapM fun i => do
        let accR : Term := accRs[i]!
        `($accR $mId)
      elabCommand (← `(noncomputable def $structFn $bs* ($mId : $nmR) : $structR :=
        $ctorR $args*))
      -- (6) reading a field back off a built module: `X.fᵢ (X.mk r) = r.fᵢ`.  Only in the
      -- single-field case is this `rfl`; in general `mk` is a nest of `Module.pair'`s and the
      -- accessor a chain of `fst'`/`snd'`, and the `@[simp]` `Module.fst_pair'`/`Module.snd_pair'`
      -- do the cancelling.  `@[simp]`, because it is what turns an `X.apply_simp` (whose right-hand
      -- side is an `X.mk`) into the field the caller actually asked for.
      let mkSimpIds := accIds.map fun a => mkIdent (a.getId.str "mk_simp")
      for i in [0:n] do
        let unfold : Array Ident := #[mkId, accIds[i]!]
        elabCommand (← `(@[simp] theorem $(mkSimpIds[i]!) $bs* ($sId : $structR) :
          $(accRs[i]!) ($mkR $sId) = $(projRs[i]!) $sId := by
            simp [$[$unfold:ident],*]))
      -- (7) / (8) round-trip lemmas
      let baseLemmas : Array Ident := #[mkId, structFn] ++ accIds
      elabCommand (← `(@[simp] theorem $(mkIdent (nb.str "mk_destruct")) $bs*
          ($sId : $structR) :
          $structFnR ($mkR $sId) = $sId := by simp [$[$baseLemmas:ident],*]))
      let dmLemmas : Array Ident := baseLemmas.push (mkIdent `Module.pair_fst_snd')
      elabCommand (← `(@[simp] theorem $(mkIdent (nb.str "destruct_mk")) $bs* ($mId : $nmR) :
          $mkR ($structFnR $mId) = $mId := by simp [$[$dmLemmas:ident],*]))
      -- (9) report the batch, the same way the `module` command does: a docstring on every
      -- generated declaration, and the `Defined:` listing
      let accList := ", ".intercalate (accIds.toList.map fun a => s!"`{a.getId}`")
      let mkSimpList := ", ".intercalate (accIds.toList.map fun a => s!"`{a.getId}.mk_simp`")
      let fieldList := ", ".intercalate (fns.toList.map fun f => s!"`{f.getId}`")
      let mut declared : Array DeclInfo :=
        #[⟨moduleTypeId.getId, "the underlying ModuleTypeRep",
            s!"The `ModuleTypeRep` underlying `{nb}`, the module type declared by `moduletype \
              {nb}`: the right-nested product of its {n} field types, in declaration order.\n\n\
              `{nb}` is by definition `Module {nb}.typeRep`."⟩,
          ⟨nb, "the module type itself",
            s!"The module type declared by `moduletype {nb}`, with fields {fieldList}: the type \
              `Module {nb}.typeRep` of modules that are a right-nested tuple of the field types.\n\
              \nBuild one from a record of its fields with `{nb}.mk`, read a single field off one \
              with the accessors {accList}, and get the whole record back with \
              `{nb}.structure`."⟩,
          ⟨instId.getId, "its IsModule instance",
            s!"The `IsModule {nb}` instance: `{nb}` is a module type, with representation \
              `{nb}.typeRep`.\n\nIt is what lets the *name* `{nb}` stand where a module type is \
              expected — in `Module.Arr`/`Module.Prod` (`→ₘ`/`×ₘ`), say — which the underlying \
              `Module {nb}.typeRep` would do on its own but `{nb}`, a plain (non-reducible) `def`, \
              would not."⟩,
          ⟨structId.getId, "the record of its fields",
            s!"The record of the fields of a module of type `{nb}`: the fields {fieldList}, one \
              per `moduletype` field, each of that field's own module type.\n\n`{nb}.mk` turns \
              such a record into a `{nb}`, `{nb}.structure` turns a `{nb}` back into one."⟩]
      for i in [0:n] do
        let acc := accIds[i]!.getId
        let fn := fns[i]!.getId
        -- a signature records types only, so a printed one shows `proc f (G) -> Bool` even for a
        -- field declared `proc f (h : G) -> Bool`; the docstring is where the names can be read
        let paramNote := match fieldParamNames[i]! with
          | none => ""
          | some pns =>
            let l := ", ".intercalate (pns.toList.map fun (p : Ident) => s!"`{p.getId}`")
            if pns.isEmpty then
              s!"\n\nIt takes no parameters (recorded in `@[gaudiProcParamNames]`)."
            else
              s!"\n\nIts parameters are named {l}, in that order (recorded in \
                `@[gaudiProcParamNames]`, a `ProcedureSignature` holding only their types)."
        declared := declared.push ⟨acc, s!"the field {fn}",
          s!"The field `{fn}` of a module of type `{nb}`: the projection onto component {i} of \
            the right-nested tuple `{nb}.typeRep`, as a chain of `Module.fst'`/`Module.snd'`. \
            Tagged `@[module_accessor]`.\n\n`{acc}.mk_simp` reads this field back off a module \
            built by `{nb}.mk`; `{acc}.utilities` has the accessor as a module, and the lemmas \
            about it.{paramNote}"⟩
        declared := declared.push ⟨utilIds[i]!.getId,
          s!"that field as a module, and the lemmas about it",
          s!"What is derivable about the accessor `{acc}`, bundled into one \
            `ModuleTypeUtilities` (one name per field in the namespace, rather than one per \
            fact):\n\n\
            * `{acc}.utilities.accessorModule : {nb} →ₘ …` — the accessor as a *module*, a \
            projection being a module morphism;\n\
            * `{acc}.utilities.apply_simp` — `Module.app {acc}.utilities.accessorModule m = \
            {acc} m`: applying that module is the accessor;\n\
            * `{acc}.utilities.expression_eq` — the same at the level of expressions: \
            `({acc} m).expression = ({acc}.utilities.proj m.expression).reduce`."⟩
        declared := declared.push ⟨mkSimpIds[i]!.getId,
          s!"that field of a module built by mk",
          s!"`@[simp]`: reading the field `{fn}` back off a module built from a record — \
            `{acc} ({nb}.mk r) = r.{fn}`.\n\nIt is what carries the right-hand side of an \
            `X.apply_simp` (which is an `{nb}.mk`) on to the field the caller actually asked \
            for, so that `simp` chains `X.apply_simp` into `X.{fn}.apply_simp`."⟩
      declared := declared ++
        #[⟨mkId.getId, "the module built from a record",
            s!"Builds a module of type `{nb}` from the record `{nb}.Structure` of its fields, as \
              a right-nested `Module.pair'`.  `@[reducible]`.\n\nInverse of `{nb}.structure` \
              (`{nb}.mk_destruct`, `{nb}.destruct_mk`); a single field of a module built this way \
              is read back by the `@[simp]` lemmas {mkSimpList}."⟩,
          ⟨nb.str "mk_globals", "the globals of a module built by mk",
            s!"`@[simp]`: the globals of `{nb}.mk r` (`globalsOfModule`) are those of its \
              fields, `vars` (the variables the module declares) included."⟩,
          ⟨structFn.getId, "the record of a module's fields",
            s!"The record of a module's fields: `{nb}.structure m` is `{nb}.Structure.mk` applied \
              to {accList} of `m`.\n\nInverse of `{nb}.mk` (`{nb}.mk_destruct`, \
              `{nb}.destruct_mk`)."⟩,
          ⟨nb.str "mk_destruct", "round-trip: destructing a built module",
            s!"`@[simp]`: `{nb}.structure ({nb}.mk r) = r` — destructing a module built from a \
              record gives that record back."⟩,
          ⟨nb.str "destruct_mk", "round-trip: rebuilding a destructed module",
            s!"`@[simp]`: `{nb}.mk ({nb}.structure m) = m` — rebuilding a module from its own \
              fields gives that module back."⟩]
      GaudisCrypt.ModuleDecl.docDeclared declared
      GaudisCrypt.ModuleDecl.logDeclared (← getRef) declared

/-! ## Module definitions — `module X … using (…) : T { proc f (…) : R { … }; … }`

```
module X using (A : Module.Arr TestModule (procmod () → Unit), B : TestModule) : M2 {
  proc g () : Unit {
    _ <- call (Module.app A myMod) ();
    _ <- call (myMod.main) ("hello", 5);
    return ();
  };
  proc h () : Unit { return (); };
}
```
declares a module `X` with module *parameters* `A`, `B` (the `using` clause is optional) whose
fields are the procedures `g`, `h`.  Procedure bodies use the ordinary statement syntax, except
that the callee of a `call` is a *module* (`Module.Proc sig`) rather than a bare `Procedure sig`.

Between the name and `using` come ordinary Lean parameters, as for a `def` — `module Twice (n : Nat)
using (S : CommitmentScheme) { … }`.  Every declaration listed below is abstracted over them and
refers to its siblings with them applied; see the section on Lean parameters.  They are a different
thing from the module parameters, which is why the latter now need `using` to introduce them: a
module parameter list is *almost* a Lean binder list, and one that happens to be exactly a Lean
binder list — a single `(S : CommitmentScheme)` — would otherwise be read as either at the parser's
whim.  Written without `using`, that is now a Lean parameter, with a warning
(`linter.gaudisCrypt.using`) saying so.

Elaboration is in two passes.  First the whole body of each procedure is type-checked *as
written* — with the module parameters in the local context and every callee in place (each callee
that mentions a parameter ascribed to `Module (.proc ?sig)`).  Only then, from the signatures that
this typing assigns to those `?sig`, is each procedure emitted as a constant
`X.<f>.procedure : ProcedureWithHoles …`, in which
* a `call` whose callee mentions a module parameter has become a **hole** (the callee, having
  done its job for typing, is dropped).  Two calls with the same callee syntax share one hole.
  The hole is named after that callee, `S.gen` giving the hole `S_gen`, so that a printed
  procedure still says which call each of its holes stands for;
* every other callee is a closed module expression, converted with `Module.Proc.procedure`.

A procedure's parameter names are recorded in `@[gaudiProcParamNames]` on both
`X.<f>.procedure` and `X.<f>`, as `moduletype` does for a named `proc` field — the names are in
the source but not in the `ProcedureSignature`, which holds only their types.

Each procedure also gets a *module* `X.<f>`.  When it uses no module parameter that is simply
`Module.proc X.<f>.procedure`.  Otherwise it is curried over the parameters it does use, in
declaration order — `X.<f> : Module.Arr T₁ (… (Module.Arr Tₖ (Module.Proc sig)))` — as
`Module.procWithHoles X.<f>.procedure` applied to the tuple of its callees, under `k` `.abs`
binders.  The callees are *read back* from their elaborated form for this: each is either closed
(then it is used as it stands) or built from the parameters with `Module.app`/`fst`/`snd`/`pair`,
possibly after unfolding — a callee that is anything else has no `ModuleExpression` counterpart
and is rejected.

Finally `X` itself is the record of those procedures (a right-nested `.pair`, as `moduletype`
nests its fields), abstracted over *all* the parameters — used or not — which it takes as one
right-nested tuple: `X : Module.Arr (Module.Prod T₁ (… Tₙ)) M`, where `M` is the module type
written after the `:` (see below for a declaration without one).  With an empty parameter list
that tuple is `Module.Unit`; with no parameter list at all `X` is not a function but an `M`.

A declaration *with* a parameter list also gets the `@[simp]` lemma `X.apply_simp` for applying
`X`: `Module.app X (Module.pair A (… Z)) = M.mk { f₁ := Module.app X.f₁ A, … }`, i.e. the record of
the procedures, each applied to the parameters it uses.  So the two ways of instantiating a
module — applying the record `X` or applying the individual `X.f` — agree, by `simp`.

## Without a module type

`module X ‹params› { … }` with no `: M` is
```
moduletype X.ModuleType ‹params› { proc f (x : T, …) -> R; … }
module X ‹params› : X.ModuleType ‹params› { … }
```
both elaborated by the same code as when written out (`anonModuleCommands`).  Each field is the
procedure's signature: read off its header when it has one, otherwise (an alias `proc f = c;`, or
a procedure with no written return type) found by elaborating the procedure first, in a sandbox
whose declarations are discarded.  So even a one-procedure module is a record, `X(A).f` its
procedure (`X.ModuleType.f`), as in EasyCrypt.

Every procedure gets one of its own, `X.<f>.apply_simp`, which carries the application all the way
down to a procedure: `Module.app (… (Module.app X.f A) …) Z = Module.proc
(X.f.procedure.instantiate …)`, the holes filled by the callees they were made from (each of them
as written, with the arguments in place of the module parameters).  A procedure with no holes uses
no parameter either, and the lemma is then just `X.f = Module.proc X.f.procedure`.

The last step — getting rid of the `instantiate` — is `X.<f>.procedure.apply_simp`, the one lemma
of the batch that is *not* `@[simp]`:
```
theorem X.f.procedure.apply_simp (args : ‹hole context›.Instantiation) :
    X.f.procedure.instantiate args = proc (x : T, …) : R { … }
```
whose right-hand side is the procedure as it was declared, only with each hole call written back as
an ordinary `call args ‹the hole's index›` (so the callees of the body appear as
`args.lookup HoleIndex.zero`, `args.lookup HoleIndex.zero.succ`, …, the *first*-declared hole
being `.zero`).  After
`X.<f>.apply_simp` — and with `HoleSigs.Instantiation.lookup_zero`/`_succ` to look the indices up —
naming it takes an application of `X` all the way to a hole-free `Procedure`.

It is left out of the `simp` set on purpose.  Its right-hand side is the whole procedure body, so as
a `@[simp]` lemma it turns every goal that so much as mentions an instantiated procedure into that
body; inlining a procedure is a step to ask for by name.  The `@[simp]` lemmas above it stop exactly
at `Module.proc (X.<f>.procedure.instantiate …)`.

## Module variables — `var x : T;`

EasyCrypt's `var x : T` in a module: `var x : T;` (also `var x y : T, z : U;`) among the
procedures declares the global variable `X.x` with `module_var` (its slot named after its full
name, as `global_var` names it, which is what a clone renames), usable in the procedures as `X.x`
or plainly `x`.  The set of the module's variables, `{X.x.var, …}`, is the record's last component
`vars` (`Module.varset`), empty when the module declares none.

## Global variables — `X.globals_eq`

Every module gets `X.globals_eq : globalsOfModule X = {…}`: its variables, then those its
procedures use (those of the procedures they call included, the parameters contributing nothing).
It is computed by rewriting `globalsOfModule X` with lemmas generated along with the declarations
it meets, never looking at a procedure's body:
* each procedure `X.f.procedure` gets `X.f.procedure.globals_eq` (the `globals` of its literal)
  and, if it has holes, `X.f.procedure.globals_instantiate` (with its holes filled by `args`: its
  own and those of the procedures `args.lookup i` filling them);
* a functor (a module with a parameter list) gets `X.expression_eq`, the normal form of its
  expression, by which a module applying it reduces the application;
* a module with no parameter list is tagged `@[gaudiModuleRecord]`: it is the record of its
  procedures, which may be unfolded to get at them.
See `elabGlobalsEq`.

## Procedure aliases — `proc f = c;`

EasyCrypt's `proc f = M.g` makes `f` the procedure `M.g` itself.  Inside `module` that is
```
module Valid2 using (F : RO_T) : RO_T {
  proc init = F.init;
  proc get (x : List block) : block { … };
}
```
where the callee `c` is any procedure-valued module term over the module parameters (what a `call`
accepts as callee).  An alias has no body, hence no `X.<f>.procedure`: `X.<f>` is `c` itself when
`c` mentions no module parameter, and otherwise `c` read back as a module expression (as a hole's
callee is) under one `.abs` per parameter it uses.  Its `@[simp]` lemma `X.<f>.apply_simp` is
`Module.app (… (Module.app X.f A) …) Z = c`, so that after `simp` the alias *is* its callee —
no call in between, nothing to inline.  `X` and `X.apply_simp` treat an alias as any other field.

`X.<f>` is tagged `@[gaudiModuleAlias]`, which is how the tools that recognise a `module`'s
procedure by its `X.<f>.procedure` know it is one (`isModuleProc`), and gets
`@[gaudiProcParamNames]` when the head of `c` records them. -/

/-- One procedure of a `module` declaration: `proc f (x : T, …) : R { … };`.  Same shape as
the `proc` *term* syntax (which it expands to), plus a name and a trailing `;`. -/
declare_syntax_cat gaudi_module_proc

-- the type ascriptions are parsed at `term:max` (as in the `proc` term syntax): a lower
-- precedence would let the type swallow the `{ … }` block that follows it as a structure instance
syntax "proc " ident "(" proc_binder,* ")" (" : " term:max)? "{"
         ("var" proc_binder,* ";")*
         gaudi_stmt*
         "return" term (";")?
       "}" (";")? : gaudi_module_proc

/-- A procedure alias, EasyCrypt's `proc f = M.g`: `f` *is* the procedure `c` (any
procedure-valued module term over the module parameters), not a procedure calling it.  The `;` is
required: without it the callee term would run on into the next `proc`. -/
syntax (name := gaudiModuleProcAlias) "proc " ident " = " term ";" : gaudi_module_proc

/-- A variable of the module, EasyCrypt's `var x : T`: declares the global variable `X.x` (with
`module_var`), and puts it into the module's set of variables (the `vars` component). -/
syntax (name := gaudiModuleVar) "var " proc_binder,* ";" : gaudi_module_proc

-- `atomic` on the Lean parameters, because an implicit one (`{α : Type}`) and the `{ … }` body
-- start with the same token: without it the parser commits to reading the body as one more
-- parameter
syntax "module " ident (atomic(ppSpace gaudi_param))*
         (ppSpace "using" " (" proc_binder,* ")")? (" : " term:max)? "{"
         gaudi_module_proc*
       "}" : command

namespace GaudisCrypt

open Lean Elab Tactic in
/-- Proves `Module.app X (Module.pair A (… Z)) = <record of the procedures of X, applied to the
parameters each of them uses>` for the module `X` of a `module X (…) { … }` declaration — the
`X.apply_simp` lemma the command emits (`ModuleDecl.elabApplySimp`).  `X` must be given as its
name, which the script unfolds.

Both sides are `.reduce`s of concrete expressions, so this is a normalisation proof: unfold both
sides down to `ModuleExpression`s, normalise, compare.

* the first `simp only` unfolds — `X` itself, then the `Module`-level combinators, down to the
  `toModule`s they are built from.  The four `reduce_app_left`/`_right`/`reduce_pair_left`/`_right`
  (and the `fst`/`snd` variants) strip the `.reduce`s those `toModule`s leave behind *inside* a
  composite expression, which is what exposes the β-redex `.app (.abs body) (.pair …)` to the next
  step;
* `reduce_simp` then normalises: β, the substitution it produces, and the projections
  `.fst`/`.snd` of the argument tuple that the substitution puts in place;
* the last `simp only` finishes at the `Module` level, where `reduce_simp` cannot reach:
  `Module.substituteSimultaneously_expression` (a procedure's own expression is closed, so the
  substitution passes through it) and `Module.reduce_expression` (a module's expression is already
  normal) — `Module` is defined *after* `reduce_simp` in `Modules.lean`, so its simp set can't know
  either.  The stripping lemmas run once more, to put the `.reduce`s that surface here in the same
  places on both sides.

A `TacticM` function, not a `syntax`/`macro_rules` pair, so it adds nothing to the tactic grammar,
and no tactic quotation either.  `X` comes in as a `Name`, since the only caller is
`elabApplySimp`, which reaches this through `run_tac`. -/
def moduleApply (x : Name) : TacticM Unit := do
  applyConst ``Module.ext
  simpOnlyConsts (moduleUnfoldStep (← resolveHere x))
  reduceSimp
  simpOnlyConsts <|
    #[``Module.substituteSimultaneously_expression, ``Module.reduce_expression]
      ++ reduceStripComposite

/-- Proves `X.reduce = Y.reduce` for two module expressions that differ only by `reduce`s at
inner positions: through `app`/`pair`/`fst`/`snd` component by component
(`ModuleExpression.reduce_app_congr` and friends), each leaf by `rfl` or `reduce_idempotent`, and a
doubled `reduce` on the way stripped by `reduce_idempotent`. -/
syntax "module_reduce_congr" : tactic

macro_rules
  | `(tactic| module_reduce_congr) => `(tactic| first
      | rfl
      | (simp only [ModuleExpression.reduce_idempotent, Module.reduce_expression]; done)
      -- a `reduce` of a `reduce` at an inner position (`(e.reduce.snd).reduce`, where the callee
      -- applies a module to an applied parameter, `G(F(P))`): strip it, then go on descending
      | (simp only [ModuleExpression.reduce_idempotent]; module_reduce_congr)
      | (apply ModuleExpression.reduce_app_congr <;> module_reduce_congr)
      | (apply ModuleExpression.reduce_pair_congr <;> module_reduce_congr)
      | (apply ModuleExpression.reduce_fst_congr <;> module_reduce_congr)
      | (apply ModuleExpression.reduce_snd_congr <;> module_reduce_congr))

open Lean Elab Tactic in
/-- Discharges one component of the callee tuple in `procApply`: `c.reduce = m.expression`, where
`c` is the adapter expression the `module` command derived from the call site and `m` the callee
module itself.

Both sides are the same term up to `reduce`s sitting at *inner* positions, and `reduce ∘ reduce =
reduce` is propositional, not definitional — so `rfl` only works when the adapter is trivial:

* callee a bare module parameter (`c = B.expression`): `Module.reduce_expression`;
* callee a field of a module parameter (`c = S.expression.snd.snd`): the accessor `S.verify` is a
  chain of `Module.fst'`/`Module.snd'`, each of which wraps its argument in a `toModule`, i.e. in a
  `reduce`.  Unfolding the accessor — hence the `module_accessor` simp set, since its name is not
  known here — and pushing those `reduce`s out with `reduce_fst_inner`/`reduce_snd_inner` makes the
  two sides equal.

A `TacticM` function, not a `syntax`/`macro_rules` pair.  Its only caller is `procApply`, which is
one too and so can call it directly — no tactic keyword is needed for the two to compose.

`rfl` stays a quotation, and is the one step here that does.  It is not a single tactic but three
`macro_rules` alternatives in core (`exact HEq.rfl`, `eq_refl`, `apply_rfl`, tried in that order),
so spelling it out by hand would freeze a copy of that chain that core could later grow past.  It
also names no lemma of ours, so writing it out would buy none of the compile-time checking that is
the point of the rest. -/
def moduleCallee : TacticM Unit := do
  (do evalTactic (← `(tactic| rfl))) <|> do
    simpOnlyConsts
      (#[``Module.cast, ``Module.cast', ``Module.fst', ``Module.snd',
         ``ModuleExpression.toModule, ``Module.reduce_expression,
         -- a callee built from several parameters (`D(F, P)` in a module of three or more
         -- parameters) keeps the substitutions of the outer parameters around the inner ones:
         -- evaluate them on variables, and let them pass through closed expressions
         ``ModuleExpression.rename, ``ModuleExpression.substituteSimultaneously,
         ``ModuleExpression.liftSubst, ``ModuleExpression.variableSubstitution,
         ``Nat.succ_eq_add_one, ``zero_add,
         ``Module.rename_expression, ``Module.substituteSimultaneously_expression]
        -- a callee whose argument applies a module to a record built in place
        -- (`A(F(P.mk …), …)`): unfold the `Module` combinators there too, `X.mk` (reducible) being
        -- a nest of `Module.pair'`s
        ++ moduleCombinators
        ++ reduceStripComposite
        -- a callee with a record of closed modules as an argument (`Indif(IRO, …)` with `IRO`
        -- at a module type of fewer procedures), under the substitution of the parameters
        ++ closedRecord)
      (extraSets := #[← moduleAccessorTheorems])
    -- what is left differs only by `reduce`s at inner positions (under an application, inside a
    -- tuple): compare the two sides component by component
    unless (← getGoals).isEmpty do
      evalTactic (← `(tactic| module_reduce_congr))

open Lean Elab Tactic in
/-- Proves `Module.app (… (Module.app X.f A₁) …) Aₖ = Module.proc (X.f.procedure.instantiate …)`
for one procedure `f` of a `module X (…) { … }` declaration — the `X.f.apply_simp` lemma the
command emits (`ModuleDecl.elabProcApplySimp`).  `X.f` must be given as its name, which the script
unfolds.

Like `moduleApply` this is a normalisation proof, but it ends at the δ-rule rather than at a
record: `X.f` is `Module.procWithHoles X.f.procedure` applied to the tuple of its callees, under
one `.abs` per parameter it uses.

* the first `simp only` unfolds `X.f` and the `Module`-level combinators down to `toModule`s, the
  stripping lemmas removing the `.reduce`s those leave inside a composite expression (as in
  `moduleApply`);
* the loop then alternates `reduce_simp` with the `Module`-level rewrites it cannot do itself:
  β-reducing one parameter at a time leaves both a substitution and a `rename` (from `liftSubst`,
  going under the *next* binder) sitting on the argument's expression, and only
  `Module.substituteSimultaneously_expression`/`Module.rename_expression` — a module's expression
  being closed — get them out of the way so that the next redex becomes visible.  `Module` is
  defined after `reduce_simp` in `Modules.lean`, hence the alternation;
* what is left is `reduce (.app (Module.procWithHoles p).expression <tuple of callees>)`, which
  `Module.reduce_app_procWithHoles` turns into the instantiated procedure once its side goal — the
  tuple reduces to the instantiation's own tuple — is discharged.  That side goal carries a
  *written-out* instantiation, so `HoleSigs.Instantiation.toModuleExpr` computes on it and both
  sides become plain expression tuples; `Module.reduce_pair_of` then peels them component by
  component, each component discharged by `moduleCallee` (after `Module.procedure_spec` turns the
  `.proc` node back into the callee's expression).  Peeling at the expression level keeps
  `HoleSigs.Instantiation` out of the unification problem, which matters because it does not reduce
  while its hole context is a metavariable.

A `TacticM` function, not a `syntax`/`macro_rules` pair, so it adds nothing to the tactic grammar;
`X.f` comes in as a `Name`, since the only caller is `elabProcApplySimp`, which reaches this
through `run_tac`.

`exact`, `refine` and `rw` are the steps that stay quotations, for the reason `rfl` does in
`moduleCallee`: reproducing them means reproducing elaboration against an expected type, postponed
synthetic holes, and `rw`'s motive — where a hand-written copy can silently drift from the tactic.
What does *not* stay syntax is any name of ours: every lemma below is spliced in from a
`` `` ``-literal, so a rename is an error here rather than a proof that stops working downstream.
The `_`/`?_` placeholders and the dot-notation (`.unit`, `.proc`) have to stay in the quotation, as
they are resolved from the expected type. -/
def procApply (x : Name) : TacticM Unit := do
  applyConst ``Module.ext
  simpOnlyConsts (moduleUnfoldStep (← resolveHere x))
  repeatTac <| reduceSimp <|> simpOnlyConsts
    (#[``Module.substituteSimultaneously_expression, ``Module.rename_expression,
       ``Module.reduce_expression, ``Module.proc, ``Module.toModule_expression,
       ``ModuleExpression.reduce_proc] ++ reduceStripComposite
       -- a record of closed modules among a callee's arguments (EC's subtyping of a concrete
       -- module, `A(M, P)` with `M` at a module type of fewer procedures): its tuple is normal
       -- and closed, so the parameters' substitution passes — here, while the components are
       -- still modules' expressions (`moduleCallee` unfolds the accessors in them)
       ++ closedRecord ++ #[``ModuleExpression.substituteSimultaneously])
  evalTactic (← `(tactic|
    refine $(mkIdent ``Module.reduce_app_procWithHoles) _ _ _ ?_))
  -- the instantiation in the goal is a written-out tuple, so `toModuleExpr` computes: the
  -- right-hand side becomes a plain expression pair, peeled component by component with
  -- `Module.reduce_pair_of` and each component discharged by `moduleCallee`
  simpOnlyConsts #[``HoleSigs.Instantiation.toModuleExpr]
  -- the alternatives that need no `moduleCallee`
  let peel : TacticM Unit := do
    evalTactic (← `(tactic|
        (first
          | exact $(mkIdent ``ModuleExpression.reduce_of_normal) .unit
          | exact $(mkIdent ``ModuleExpression.Normal.unit)
          | exact $(mkIdent ``ModuleExpression.Normal.proc)
          | refine $(mkIdent ``ModuleExpression.Normal.pair) ?_ ?_
          | refine $(mkIdent ``Module.reduce_pair_of) .proc ?_ ?_ ?_)))
  -- the component goal is `c.reduce = .proc m.procedure`, while `moduleCallee` proves
  -- `c.reduce = m.expression`; `procedure_spec` is the step between.  It is taken only right
  -- before `moduleCallee` (not as a `peel` step of its own: the loop would then retry it on the
  -- rewritten goal, where it fails, after searching the whole callee — seconds on a large one,
  -- twice, `Gconcl_list.D2`)
  let spec : TacticM Unit := do
    evalTactic (← `(tactic| rw [← $(mkIdent ``Module.procedure_spec)]))
  -- (`rw`'s closing `rfl` may already prove the rewritten goal: a callee built in place,
  -- `{ expression := c.reduce, … }`)
  repeatAllTac <| peel <|> (do spec; unless (← getGoals).isEmpty do moduleCallee) <|> moduleCallee

open Lean Elab Tactic in
/-- Proves `Module.app (… (Module.app X.f A₁) …) Aₖ = c` for an alias `proc f = c;` of a
`module X (…) { … }` declaration — the `X.f.apply_simp` lemma `ModuleDecl.elabAlias` emits.

`procApply` without its last part: `X.f` is the callee's own module expression under one `.abs` per
parameter it uses, so unfolding and β-reducing (the same loop) leaves `c'.reduce = c.expression`,
with `c'` the callee read back by the command — which is `moduleCallee`'s goal. -/
def aliasApply (x : Name) : TacticM Unit := do
  applyConst ``Module.ext
  simpOnlyConsts (moduleUnfoldStep (← resolveHere x))
  repeatTac <| reduceSimp <|> simpOnlyConsts
    (#[``Module.substituteSimultaneously_expression, ``Module.rename_expression,
       ``Module.reduce_expression, ``Module.proc, ``Module.toModule_expression,
       ``ModuleExpression.reduce_proc] ++ reduceStripComposite
       -- a record of closed modules among a callee's arguments (EC's subtyping of a concrete
       -- module, `A(M, P)` with `M` at a module type of fewer procedures): its tuple is normal
       -- and closed, so the parameters' substitution passes — here, while the components are
       -- still modules' expressions (`moduleCallee` unfolds the accessors in them)
       ++ closedRecord ++ #[``ModuleExpression.substituteSimultaneously])
  unless (← getGoals).isEmpty do
    try moduleCallee catch ex =>
      -- the usual cause: a Lean definition building a module (`def V (F) := T.mk …`) on the way
      -- to the callee, read through when `X.f` was built and named in the lemma
      throwError "module: could not prove that the alias `{x}`, applied, is its callee.  If the \
        callee goes through a Lean definition that builds a module (`T.mk …`), declare that \
        definition as a `module` instead.\n\n{ex.toMessageData}"

end GaudisCrypt

namespace GaudisCrypt.ModuleDecl

open Lean Elab Command Meta Term

/-- Elaborate a theorem the `module` command generates, without Lean's check for section variables
the theorem includes and does not use (`linter.unusedSectionVars`).  Its warning is nothing the
user can act on (the statement and the proof are the command's), and the check is slow here: it
searches the proof for each unused variable as a tree, without the sharing of the term, and a
proof by `procApply`/`aliasApply` is a tower of `simp` steps over the same callee — seconds per
lemma, and close to an hour per lemma for `Gconcl_list`'s `D2` … `D6` (2026-12-05). -/
def elabGenerated (cmd : TSyntax `command) : CommandElabM Unit := do
  elabCommand (← `(command| set_option linter.unusedSectionVars false in $cmd))

/-! ### Keeping the generated `@[simp]` lemmas findable

A generated lemma is stated over the declaration's Lean parameters — `∀ (types : CommitmentTypes),
Module.app (X.main types) S = …` — and `simp` files it under a discrimination key computed from its
left-hand side at *reducible* transparency.  The key therefore contains, at the type arguments of
`Module.app` and friends, the field types as the abstract parameter spells them
(`ProcedureSignature.mk [types.Message] Bool`).  A caller who instantiates that parameter with a
`@[reducible]` definition — as `Pedersen.lean` does, deliberately, with
`@[reducible] def PedersenGroup.types` — gives simp a goal whose key has those same positions
already reduced (`ProcedureSignature.mk [group.F] Bool`).  Different key, so the lemma is never
retrieved and silently does not fire, and the caller is pushed back to `rw`.

The fix is `no_index`, which tells the discrimination tree to index a subterm as a wildcard.  The
type arguments carry no information that is not already in the head of the function argument
(`X.main`), so blanking them costs no selectivity and makes the lemma fire at every instantiation.
The helpers below are the only places these applications are written, so every generated lemma gets
it — the module-type arguments of `Module.app`/`Module.pair` and the hole/signature arguments of
`ProcedureWithHoles.instantiate`.

`no_index` is a reducible identity, so what it changes is the index and nothing else: the lemma
states the same proposition it did before. -/

/-- `Module.app f x`, with the two module types kept out of simp's discrimination key. -/
def appR (f x : Term) : CommandElabM Term :=
  `(GaudisCrypt.Module.app (M := no_index _) (N := no_index _) $f $x)

/-- `Module.pair a b`, with the two module types kept out of simp's discrimination key. -/
def pairR (a b : Term) : CommandElabM Term :=
  `(GaudisCrypt.Module.pair (M := no_index _) (N := no_index _) $a $b)

/-- `p.instantiate args`, with the hole signatures and the procedure signature kept out of simp's
discrimination key. -/
def instantiateR (p args : Term) : CommandElabM Term :=
  `(GaudisCrypt.ProcedureWithHoles.instantiate (holes := no_index _) (sig := no_index _) $p $args)

/-- The positional name of the `i`-th generated hole.  Only a fallback: a hole is normally
named after the callee it stands for, see `holeIdentsOfCallees`. -/
def holeIdent (i : Nat) : Ident := mkIdent (Name.mkSimple s!"_hole{i}")

/-- `holeIdent` in callee position.  Used for the first, throw-away rewriting pass, the one
that only collects the callees — the names the holes end up with are made from those. -/
def holeCallee (i : Nat) : Term := holeIdent i

/-- Strip the redundant parentheses a callee is usually written with (`(S.gen)`).  A tuple and
a type ascription have kinds of their own, so only real parentheses are stripped. -/
partial def unparen (s : Syntax) : Syntax :=
  if s.getKind == ``Lean.Parser.Term.paren then unparen (s.getArg 1) else s

/-- The name a hole takes from the callee it was made from: that callee's own name with the
dots turned into underscores, `S.gen ↦ S_gen`.  `none` for a callee that is not a plain
identifier (an applied one, say), which then falls back to `holeIdent`. -/
def holeNameOfCallee? (callee : Term) : Option Name := do
  let raw := unparen callee.raw
  guard raw.isIdent
  let n := raw.getId
  guard !n.hasMacroScopes
  let cs ← n.components.mapM fun
    | .str .anonymous s => some s
    | _ => none
  guard !cs.isEmpty
  return Name.mkSimple (String.intercalate "_" cs)

/-- Names for the holes made from `callees`, in hole order.  A hole is named after its callee,
and the name is kept clear of `used` (the binders already in scope where the hole will be) and
of the other holes' names by appending `2`, `3`, … — two calls of `B.bind` on different
parameters give `B_bind` and `B_bind2`. -/
def holeIdentsOfCallees (used : Array Name) (callees : Array Term) : Array Ident := Id.run do
  let mut taken := used
  let mut out := #[]
  for i in [0 : callees.size] do
    let base := (holeNameOfCallee? callees[i]!).getD (holeIdent i).getId
    let mut nm := base
    let mut k := 2
    while taken.contains nm do
      nm := Name.mkSimple s!"{base}{k}"
      k := k + 1
    taken := taken.push nm
    out := out.push (mkIdent nm)
  return out

/-- The names a `proc_binder` declares (`x y : T` declares two). -/
def binderNames (b : TSyntax `proc_binder) : Array Ident :=
  match b with
  | `(proc_binder| $id:ident : $_:term) => #[id]
  | `(proc_binder| $id:ident $ids:ident* : $_:term) => #[id] ++ ids
  | _ => #[]

/-- Syntactic equality ignoring source positions — two calls of the same module argument
should share a single hole. -/
partial def sameSyntax : Syntax → Syntax → Bool
  | .missing, .missing => true
  | .atom _ v, .atom _ v' => v == v'
  | .ident _ _ v _, .ident _ _ v' _ => v == v'
  | .node _ k as, .node _ k' as' =>
      k == k' && as.size == as'.size && (as.zip as').all fun (a, b) => sameSyntax a b
  | _, _ => false

/-- Rewrite the `call`s of a module body (recursing through the whole statement tree).  A callee
that mentions a module parameter is replaced by `mkCallee i` for its (deduplicated) hole number
`i`, and the state accumulates those callees in hole order.  Any other callee is a `Module.Proc`,
so `Module.Proc.procedure` extracts the procedure the `call` statement expects.

Two runs with the same `params` produce the same hole numbering, which is what lets the
type-checking pass and the final pass agree on it. -/
partial def rewriteCalls (params : List Name) (mkCallee : Nat → Term) (s : Syntax) :
    StateM (Array Term) Syntax := do
  let k := s.getKind
  if k == ``GaudisCrypt.callStore || k == ``GaudisCrypt.callVoid then
    let i := if k == ``GaudisCrypt.callStore then 3 else 1
    let callee : Term := ⟨s.getArg i⟩
    if mentions params callee.raw then
      let holes ← get
      let idx := (holes.findIdx? fun c => sameSyntax c.raw callee.raw).getD holes.size
      if idx == holes.size then set (holes.push callee)
      return s.setArg i (mkCallee idx)
    else
      return s.setArg i (Syntax.mkCApp ``GaudisCrypt.Module.Proc.procedure #[callee])
  else match s with
    | .node info k args => return .node info k (← args.mapM (rewriteCalls params mkCallee))
    | _ => return s

/-- The named metavariable `?_holeSigᵢ` standing for the signature of the `i`-th hole: it is
solved by elaborating the body with the real callees in place, and read back afterwards. -/
def sigHole (i : Nat) : Term :=
  ⟨mkNode ``Lean.Parser.Term.syntheticHole #[mkAtom "?", mkIdent (sigName i)]⟩
  where sigName (i : Nat) : Name := Name.mkSimple s!"_holeSig{i}"

/-- Bring the module parameters into the local context (with their declared types) so that a
callee mentioning them can be elaborated.  The continuation gets their free variables, in
declaration order. -/
def withParams {α} : List (Ident × Term) → (Array Lean.Expr → TermElabM α) → TermElabM α
  | [], k => k #[]
  | (id, ty) :: rest, k => do
      let tyE ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      withLocalDeclD id.getId (← instantiateMVars tyE) fun x =>
        withParams rest fun xs => k (#[x] ++ xs)

/-- Read a `List` literal off an `Expr`. -/
partial def listLit? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then
    return some []
  else if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    match ← listLit? args[2]! with
    | some rest => return some (args[1]! :: rest)
    | none => return none
  else
    return none

/-- How many errors a message log holds (used to tell whether the type-checking pass failed). -/
def errorCount (msgs : MessageLog) : Nat :=
  msgs.toList.countP (·.severity == MessageSeverity.error)

/-- Split a solved `?_holeSigᵢ` into the syntax of its parameter types and its return type (for
the `uses` clause of the generated `proc`). -/
def sigSyntax (callee : Term) (sigMVar : Lean.Expr) : TermElabM (Array Term × Term) := do
  let sig ← whnf (← instantiateMVars sigMVar)
  let fail {α} : TermElabM α :=
    throwErrorAt callee
      "module: the signature of this call must elaborate to a literal `procsig (…) -> …`, \
       but it is{indentExpr sig}"
  unless sig.isAppOfArity ``GaudisCrypt.ProcedureSignature.mk 2 do fail
  let args := sig.getAppArgs
  let some ps ← listLit? args[0]! | fail
  let psStx ← ps.toArray.mapM fun p => PrettyPrinter.delab p
  return (psStx, ← PrettyPrinter.delab args[1]!)

/-- The name of the placeholder standing for the module parameter declared at position `i`
inside a callee's `ModuleExpression`. -/
def paramName (i : Nat) : Name := Name.mkSimple s!"_param{i}"

/-- The placeholder for the `i`-th module parameter.  A callee is read back with these in place of
the parameters, because the two consumers need different things there: `X.<f>` substitutes a de
Bruijn `.var` (it is curried over the parameters it uses), `X` a projection of its single argument
tuple. -/
def paramPlaceholder (i : Nat) : Term := mkIdent (paramName i)

/-- Replace the parameter placeholders of `s`: the one for position `i` by `subst[i]`. -/
partial def substParams (subst : Array Term) (s : Syntax) : Syntax :=
  if s.isIdent then
    match (Array.range subst.size).find? fun i => s.getId == paramName i with
    | some i => subst[i]!
    | none => s
  else match s with
    | .node info k args => .node info k (args.map (substParams subst))
    | _ => s

/-- Translate a module-valued term into `ModuleExpression` *syntax*, with the module parameters
(given as `params`, each with the position at which it was declared) becoming `paramPlaceholder`s.

A subterm mentioning no parameter is closed, so it is emitted as `Module.expression ‹subterm›`.
Otherwise the head has to be one of the module operations handled below; anything else is
unfolded and retried, and if that gets stuck the term is rejected.  (Rejecting is the only
option: a Lean function `T → Module _` cannot in general be reflected into a `.abs`.) -/
partial def toModuleExpr (params : List (FVarId × Nat)) (e : Lean.Expr) : TermElabM Term := do
  let e ← instantiateMVars e
  let isParam := fun id => (params.find? (·.1 == id)).isSome
  unless e.hasAnyFVar isParam do
    -- `.expression` as an explicit application: field notation would look the field up under the
    -- head of the type, which for a module type synonym (`TestModule`, `Module.Arr …`) is not
    -- `Module`
    -- (no field notation: an accessor on a concrete module, `T.f M`, would print as `M.f`, which
    -- reads back as the module's own procedure `M.f`, another term)
    let stx ← withOptions (fun o => o.setBool `pp.fieldNotation false) <| PrettyPrinter.delab e
    return Syntax.mkCApp ``GaudisCrypt.Module.expression #[stx]
  if let .fvar id := e then
    if let some (_, i) := params.find? (·.1 == id) then
      return paramPlaceholder i
  let args := e.getAppArgs
  let n := args.size
  -- the arguments of interest are the last ones (`Module.app` & co. carry leading implicit and
  -- instance arguments), so we count from the end
  let un (ctor : Name) : TermElabM Term := do
    return Syntax.mkCApp ctor #[← toModuleExpr params args[n-1]!]
  let bin (ctor : Name) : TermElabM Term := do
    return Syntax.mkCApp ctor #[← toModuleExpr params args[n-2]!, ← toModuleExpr params args[n-1]!]
  if let .const c _ := e.getAppFn then
    if n ≥ 2 && (c == ``GaudisCrypt.Module.app || c == ``GaudisCrypt.Module.app') then
      return ← bin ``GaudisCrypt.ModuleExpression.app
    if n ≥ 2 && (c == ``GaudisCrypt.Module.pair || c == ``GaudisCrypt.Module.pair') then
      return ← bin ``GaudisCrypt.ModuleExpression.pair
    if n ≥ 1 && (c == ``GaudisCrypt.Module.fst || c == ``GaudisCrypt.Module.fst') then
      return ← un ``GaudisCrypt.ModuleExpression.fst
    if n ≥ 1 && (c == ``GaudisCrypt.Module.snd || c == ``GaudisCrypt.Module.snd') then
      return ← un ``GaudisCrypt.ModuleExpression.snd
    -- `cast`/`cast'` only move between `Module T` and a type synonym for it
    if n ≥ 1 && (c == ``GaudisCrypt.Module.cast || c == ``GaudisCrypt.Module.cast') then
      return ← toModuleExpr params args[n-1]!
  let e' ← whnfCore e
  if e' != e then return ← toModuleExpr params e'
  match ← unfoldDefinition? e with
  | some e' => toModuleExpr params e'
  | none =>
      throwError "module: cannot read{indentExpr e}\nas a module expression built from the \
        module parameters — its head is none of `Module.app`, `Module.fst`, `Module.snd`, \
        `Module.pair` and it cannot be unfolded any further"

/-- The signature of an already-declared procedure, as syntax (`procsig (…) -> …`).  Used for the
type of the generated module, where `ProcedureWithHoles.signature p` would work too but would show
up unevaluated in every hover. -/
def procSig (P : LeanParams) (procRef : Term) : TermElabM Term :=
  P.withBinders do
    let e ← Term.elabTerm (← `(GaudisCrypt.ProcedureWithHoles.signature $procRef)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    PrettyPrinter.delab (← whnf (← instantiateMVars e))

/-- Type-check a procedure body with the module parameters in the local context and the *real*
callees in place (each hole callee ascribed to `Module (.proc ?_holeSigᵢ)`), and return, for each
hole, the signature that this elaboration assigns to its `?_holeSigᵢ` together with the callee
read back as a `ModuleExpression` over the parameters (which appear in it as `paramPlaceholder`s).

Holes are made only afterwards, from these signatures — so a call is typed exactly as written
before it loses its callee. -/
def checkBody (P : LeanParams) (paramBs : List (Ident × Term)) (callees : Array Term)
    (body : Term) : TermElabM (Array (Array Term × Term) × Array Term) :=
  P.withBinders <| withParams paramBs fun fvars => do
    -- create the `?_holeSigᵢ` up front: `elabSyntheticHole` reuses a metavariable of that name
    let mvars ← (Array.range callees.size).mapM fun i =>
      mkFreshExprMVar (Lean.mkConst ``GaudisCrypt.ProcedureSignature)
        (userName := sigHole.sigName i)
    discard <| Term.elabTerm body none
    Term.synthesizeSyntheticMVarsNoPostponing
    let sigs ← (callees.zip mvars).mapM fun (c, mv) => sigSyntax c mv
    let params : List (FVarId × Nat) :=
      (fvars.toList.zipIdx).map fun (x, i) => (x.fvarId!, i)
    -- re-elaborate each callee on its own (same ascription as in the body, whose elaboration has
    -- by now solved `?_holeSigᵢ`) to get hold of its `Expr`
    let exprs ← callees.mapIdxM fun i c => do
      let stx ← `(($c : GaudisCrypt.Module (GaudisCrypt.ModuleTypeRep.proc $(sigHole i))))
      toModuleExpr params (← instantiateMVars (← Term.elabTerm stx none))
    return (sigs, exprs)

/-- What `elabProcedure` leaves for `elabProcModule` to work with. -/
structure ProcResult where
  /-- The procedure's name as written in the declaration. -/
  fn : Ident
  /-- The constant just declared: `X.<f>.procedure`. -/
  declId : Ident
  /-- The same constant, with the Lean parameters applied — how everything else refers to it. -/
  declRef : Term
  /-- The positions (in the module's parameter list) of the parameters this procedure uses,
  in declaration order. -/
  usedPos : Array Nat
  /-- Its hole callees as `ModuleExpression`s over the module parameters (which appear in them as
  `paramPlaceholder`s), in hole order. -/
  calleeExprs : Array Term
  /-- The same callees as they were written — module terms, mentioning the module parameters by
  name, in hole order.  `X.<f>.apply_simp` states what applying `X.<f>` to those parameters is, and
  names the callees this way (`Module.Proc.procedure` of each). -/
  callees : Array Term
  /-- The name of the `X.<f>.procedure.apply_simp` lemma declared alongside `X.<f>.procedure`. -/
  instThmId : Ident
  /-- Its parameter names, as the declaration wrote them (a binder naming several parameters
  contributing one each).  Recorded in `@[gaudiProcParamNames]` on both `X.<f>.procedure` and
  `X.<f>`. -/
  paramNames : Array Ident
  /-- For an alias `proc f = c;` (`elabAlias`), the signature of `c`, as syntax: an alias has no
  `X.<f>.procedure` to read it off, and `declId`, `declRef`, `instThmId` are then `X.<f>`,
  `X.<f>` with the Lean parameters applied, and `X.<f>.apply_simp`. -/
  aliasSig? : Option Term := none

/-- Declare `X.<f>.procedure` for one `proc f (…) : R { … }` of a `module X (…)` declaration.
Returns `none` if the body does not type-check (the errors have then been reported already). -/
def elabProcedure (nm : Ident) (P : LeanParams) (paramBs : Array (Ident × Term))
    (p : TSyntax `gaudi_module_proc) : CommandElabM (Option ProcResult) := do
  let bs := P.binders
  let `(gaudi_module_proc| proc $fn:ident ( $ps:proc_binder,* ) $[: $rty:term]? {
          $[var $locals:proc_binder,* ;]*
          $stmts:gaudi_stmt*
          return $rv:term $[;]?
        } $[;]?) := p | throwUnsupportedSyntax
  -- (`uses` is a keyword, hence the name `hbs?`)
  let mkProc (body : Array (TSyntax `gaudi_stmt))
      (hbs? : Option (Array (TSyntax `hole_binder))) : CommandElabM Term :=
    match hbs? with
    | none | some #[] =>
        `(proc ( $ps,* ) $[: $rty]? { $[var $locals,* ;]* $body* return $rv })
    | some hbs =>
        `(proc ( $ps,* ) uses ( $hbs,* ) $[: $rty]? { $[var $locals,* ;]* $body* return $rv })
  let paramNames := paramBs.toList.map (·.1.getId)
  -- the callees, in hole order — the hole names are made from them, so this pass throws its
  -- rewritten body away and only keeps the state
  let callees := ((stmts.mapM fun s => rewriteCalls paramNames holeCallee s.raw).run #[]).2
  let procBinders := ps.getElems ++ (locals.map (·.getElems)).flatten
  let bound := paramBs.map (·.1.getId)
      ++ (procBinders.map fun b => (binderNames b).map (·.getId)).flatten
  let holeIds := holeIdentsOfCallees bound callees
  -- the final (hole) form of the body
  let (holeStmts, _) :=
    (stmts.mapM fun s => rewriteCalls paramNames (holeIds[·]!) s.raw).run #[]
  -- pass 1 (only for a body that calls a module parameter): the body with its callees intact,
  -- elaborated with the module parameters in the local context — this is where the whole body
  -- (holes included) is type-checked, and what determines the hole signatures
  let checked ← callees.mapIdxM fun i c =>
    `(GaudisCrypt.Module.Proc.procedure
        ($c : GaudisCrypt.Module (GaudisCrypt.ModuleTypeRep.proc $(sigHole i))))
  let (checkStmts, _) :=
    (stmts.mapM fun s => rewriteCalls paramNames (checked[·]!) s.raw).run #[]
  let checkTerm ← mkProc (checkStmts.map (⟨·⟩)) none
  -- the parameters this procedure uses
  let usedPos := (Array.range paramBs.size).filter fun i =>
    callees.any fun c => mentions [paramBs[i]!.1.getId] c.raw
  let errsBefore := errorCount (← get).messages
  -- A body that calls no module parameter has no hole whose signature this pass would find, and
  -- pass 2 then elaborates the very same term (`checkStmts` and `holeStmts` differ only at the
  -- hole calls): it is type-checked there, once, not here and there.
  let (holeSigs, calleeExprs) ←
    if callees.isEmpty then pure (#[], #[])
    else runTermElabM fun _ => checkBody P paramBs.toList callees checkTerm
  -- a body that does not type-check has already been reported against its real callees;
  -- elaborating the hole version too would only duplicate the errors
  if errorCount (← get).messages > errsBefore then return none
  -- pass 2: now that they are typed, the parameter calls become holes
  let holeBinders ← holeSigs.mapIdxM fun i (hps, hret) =>
    `(hole_binder| $(holeIds[i]!):ident : ( $hps,* ) → $hret)
  let procTerm ← mkProc (holeStmts.map (⟨·⟩)) (some holeBinders)
  let declId := mkIdent (nm.getId ++ fn.getId ++ `procedure)
  -- the parameter names as the declaration wrote them (a binder naming several contributes one
  -- each).  A `ProcedureSignature` keeps only their types, so they are recorded separately.
  let procParamIds := (ps.getElems.map binderNames).flatten
  elabCommand (← `(command| @[gaudiProcParamNames $procParamIds,*]
    noncomputable def $declId:ident $bs* := $procTerm))
  -- (without pass 1, this is where a body that does not type-check is reported)
  if callees.isEmpty && errorCount (← get).messages > errsBefore then return none
  let declRef ← P.ref declId
  -- pass 3: the same body once more, with each hole call `call args ‹its index›` instead — the
  -- right-hand side of `X.<f>.procedure.apply_simp`
  let argsId ← internalIdent `holeArgs
  let nh := callees.size
  let instCallees ← (Array.range nh).mapM fun k => do
    let mut idx ← `(GaudisCrypt.HoleIndex.zero)
    for _ in [0 : k] do idx ← `(GaudisCrypt.HoleIndex.succ $idx)
    `(GaudisCrypt.HoleSigs.Instantiation.lookup $argsId $idx)
  let (instStmts, _) :=
    (stmts.mapM fun s => rewriteCalls paramNames (instCallees[·]!) s.raw).run #[]
  let instTerm ← mkProc (instStmts.map (⟨·⟩)) none
  -- a cons list, built from the back forwards; the term still reads in declaration order
  let mut hCtx ← `(GaudisCrypt.HoleSigs.empty)
  for (hps, hret) in holeSigs.reverse do
    let hargs ← hps.mapM GaudisCrypt.ProgramSyntax.mkProcArg
    hCtx ← `(GaudisCrypt.HoleSigs.cons (procsig ( $hargs,* ) -> $hret) $hCtx)
  let instThmId := mkIdent (declId.getId ++ `apply_simp)
  let instLhs ← instantiateR declRef argsId
  -- deliberately *not* `@[simp]`, unlike the other `apply_simp` lemmas: its right-hand side is the
  -- procedure's whole body written out, so letting it fire on its own turns any goal that mentions
  -- an instantiated procedure into that body.  Inlining a procedure is a step to ask for by name.
  elabGenerated (← `(command| theorem $instThmId:ident $bs* :
    ($argsId : GaudisCrypt.HoleSigs.Instantiation $hCtx) →
      $instLhs = $instTerm :=
    fun $argsId => GaudisCrypt.ProcedureWithHoles.ext_of rfl rfl rfl
      (by procedure_globals_eq)))
  return some { fn, declId, declRef, usedPos, calleeExprs, callees := callees.map (⟨·⟩),
                instThmId, paramNames := procParamIds }

/-- The `ModuleExpression` of the procedure `r`, with `subst[i]` put for the module parameter
declared at position `i`: either the closed `Module.proc X.<f>.procedure`, or
`Module.procWithHoles X.<f>.procedure` applied to the tuple of its callees.  That tuple is
right-nested in declaration order, matching `HoleSigs.toModuleTypeRepTuple` (the first-declared
hole is the outermost `.fst`). -/
def procApplied (r : ProcResult) (subst : Array Term) : CommandElabM Term := do
  if r.calleeExprs.isEmpty then
    `(GaudisCrypt.Module.expression (GaudisCrypt.Module.proc $(r.declRef)))
  else
    let mut tuple ← `(GaudisCrypt.ModuleExpression.unit)
    for c in r.calleeExprs.reverse do
      tuple ← `(GaudisCrypt.ModuleExpression.pair $(⟨substParams subst c⟩) $tuple)
    `(GaudisCrypt.ModuleExpression.app
        (GaudisCrypt.Module.expression (GaudisCrypt.Module.procWithHoles $(r.declRef))) $tuple)

/-- The constant `X.<f>` that `elabProcModule` declares for the procedure `r` of `module X`. -/
def procModId (nm : Ident) (r : ProcResult) : Ident := mkIdent (nm.getId ++ r.fn.getId)

/-- Declare the module `X.<f>` of a procedure already declared by `elabProcedure`: either
`Module.proc X.<f>.procedure` (no module parameter used), or `procApplied` abstracted over the
parameters it does use, of type `Module.Arr T₁ (… (Module.Arr Tₖ (Module.Proc sig)))`.  Returns
the constant it declared. -/
def elabProcModule (nm : Ident) (P : LeanParams) (paramBs : Array (Ident × Term))
    (r : ProcResult) : CommandElabM Ident := do
  let bs := P.binders
  let modId := procModId nm r
  let pns := r.paramNames
  if r.calleeExprs.isEmpty then
    elabCommand (← `(command| @[gaudiProcParamNames $pns,*]
      noncomputable def $modId:ident $bs* := GaudisCrypt.Module.proc $(r.declRef)))
  else
    let mut ty ← `(GaudisCrypt.Module.Proc $(← runTermElabM fun _ => procSig P r.declRef))
    for i in r.usedPos.reverse do ty ← `(GaudisCrypt.Module.Arr $(paramBs[i]!.2) $ty)
    -- the `j`-th used parameter is `.var (k-1-j)`: the first one is the outermost binder.  A
    -- parameter outside `usedPos` does not occur, so what it maps to is immaterial.
    let subst := (Array.range paramBs.size).map fun i =>
      match r.usedPos.findIdx? (· == i) with
      | some j => Syntax.mkCApp ``GaudisCrypt.ModuleExpression.var
                    #[Syntax.mkNatLit (r.usedPos.size - 1 - j)]
      | none => paramPlaceholder i
    let mut body ← procApplied r subst
    for _ in r.usedPos do body ← `(GaudisCrypt.ModuleExpression.abs $body)
    elabCommand (← `(command| @[gaudiProcParamNames $pns,*]
      noncomputable def $modId:ident $bs* : $ty :=
        GaudisCrypt.ModuleExpression.toModule (m := $body)))
  return modId

/-- Declare `X.<f>.apply_simp`, the `@[simp]` lemma that applies the procedure module `X.<f>` to the
parameters `f` uses:
```
theorem X.f.apply_simp (A : T₁) … (Z : Tₖ) :
    Module.app (… (Module.app X.f A) …) Z
      = Module.proc (X.f.procedure.instantiate
          (Module.Proc.procedure c₁, …, Module.Proc.procedure cₙ))
```
— the procedure with its holes filled by the callees `c₁ …` they were made from, each written as it
was in the body (with `A … Z` in place of the module parameters) and turned into a `Procedure` by
`Module.Proc.procedure`.  An instantiation is a tuple in declaration order, which is also index
order: `HoleIndex.zero` is the first hole the body declared, and a one-hole instantiation is its
procedure rather than a pair.

A procedure with no holes uses no parameter either (a hole is exactly a call to a callee mentioning
one), and `X.<f>` is then `Module.proc X.<f>.procedure` by definition — the lemma says just that.

Proved by `procApply`. -/
def elabProcApplySimp (nm : Ident) (P : LeanParams) (paramBs : Array (Ident × Term))
    (r : ProcResult) : CommandElabM Ident := do
  let bs := P.binders
  let modId := procModId nm r
  let modRef ← P.ref modId
  let thmId := mkIdent (modId.getId ++ `apply_simp)
  if r.callees.isEmpty then
    elabGenerated (← `(command| @[simp] theorem $thmId:ident $bs* :
      $modRef = GaudisCrypt.Module.proc $(r.declRef) := rfl))
    return thmId
  -- the instantiation as a tuple, in declaration order — which is index order, `HoleIndex.zero`
  -- being the first hole the body declared.  A one-hole instantiation is its procedure, so the
  -- fold starts at the last callee rather than at `⟨⟩`; `r.callees` is non-empty here.
  let procs ← r.callees.mapM fun c => `(GaudisCrypt.Module.Proc.procedure $c)
  let mut inst : Term := procs.back!
  for c in procs.pop.reverse do inst ← `(($c, $inst))
  let mut lhs : Term := modRef
  for i in r.usedPos do lhs ← appR lhs paramBs[i]!.1
  -- the statement, as a `(x : T) → …` chain (there is no binder syntax to splice into a `theorem`)
  let mut stmt ← `($lhs = GaudisCrypt.Module.proc
    (GaudisCrypt.ProcedureWithHoles.instantiate $(r.declRef) $inst))
  for i in [0 : r.usedPos.size] do
    let (x, ty) := paramBs[r.usedPos[r.usedPos.size - 1 - i]!]!
    stmt ← `(($x : $ty) → $stmt)
  let ids := r.usedPos.map (paramBs[·]!.1)
  elabGenerated (← `(command| @[simp] theorem $thmId:ident $bs* : $stmt := by
    intro $ids*
    run_tac _root_.GaudisCrypt.procApply $(quote modId.getId)))
  return thmId

/-- The `globals` field of the procedure literal (`ProcedureWithHoles.mk …`) that `p` is, or
unfolds to (`X.f.procedure`, the `proc` term it was defined as). -/
partial def procLiteralGlobals? (p : Lean.Expr) (fuel : Nat := 16) : MetaM (Option Lean.Expr) := do
  if fuel == 0 then return none
  let p ← whnfCore (← instantiateMVars p)
  if p.isAppOf ``ProcedureWithHoles.mk && p.getAppNumArgs ≥ 8 then return some p.getAppArgs[7]!
  let some p' ← unfoldDefinition? p | return none
  procLiteralGlobals? p' (fuel - 1)

/-- Add the theorem `name : ∀ xs, type := fun xs => value`, abstracted over the section variables
(and other free variables) it mentions, too.  Built as a term: its statement never goes through
syntax. -/
def addGeneratedTheorem (name : Name) (xs : Array Lean.Expr) (type value : Lean.Expr) :
    TermElabM Unit := do
  let type ← instantiateMVars (← mkForallFVars xs type)
  let value ← instantiateMVars (← mkLambdaFVars xs value)
  if type.hasMVar || value.hasMVar then throwError "`{name}`: unassigned metavariables"
  let res ← Closure.mkValueTypeClosure type value (zetaDelta := true)
  let thm : TheoremVal :=
    { name, levelParams := res.levelParams.toList, type := res.type, value := res.value }
  addDecl (Declaration.thmDecl thm)

/-- Declare the lemmas about the global variables of `X.<f>.procedure` that `X.globals_eq` (of `X`
and of the modules calling it) rewrites with, so that it never looks at the procedure's body:

* `X.f.procedure.globals_eq : X.f.procedure.globals = {…}`, the `globals` of the literal, by `rfl`;
* for a procedure with holes, `X.f.procedure.globals_instantiate (args) :
  (X.f.procedure.instantiate args).globals = {…}`, the `globals` of the right-hand side of
  `X.f.procedure.apply_simp` (where each hole call is a call of `args.lookup i`, whose `globals`
  count).

Returns what it declared, for `logDeclared`; warns (and declares nothing) if the literal is not found.
-/
def elabProcGlobals (P : LeanParams) (r : ProcResult) : CommandElabM (Array DeclInfo) := do
  let ns ← getCurrNamespace
  let eqId := r.declId.getId ++ `globals_eq
  let instId := r.declId.getId ++ `globals_instantiate
  let instRef ← P.ref r.instThmId
  let hasHoles := !r.callees.isEmpty
  let ok ← runTermElabM fun _ => Term.elabBinders P.binders fun xs => do
    let p ← Term.elabTerm r.declRef none
    Term.synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    let lhs ← mkAppM ``ProcedureWithHoles.globals #[p]
    let some g ← procLiteralGlobals? p | return false
    let eq ← mkEq lhs g
    addGeneratedTheorem (ns ++ eqId) xs eq (← mkExpectedTypeHint (← mkEqRefl lhs) eq)
    if hasHoles then
      let thm ← Term.elabTerm instRef none
      Term.synthesizeSyntheticMVarsNoPostponing
      let thm ← instantiateMVars thm
      let ok ← forallTelescopeReducing (← inferType thm) fun args body => do
        let some (_, l, rhs) := body.eq? | return false
        let some g' ← procLiteralGlobals? rhs | return false
        let lhs' ← mkAppM ``ProcedureWithHoles.globals #[l]
        let eq' ← mkEq lhs' g'
        let pf ← mkCongrArg lhs'.appFn! (mkAppN thm args)
        addGeneratedTheorem (ns ++ instId) (xs ++ args) eq' (← mkExpectedTypeHint pf eq')
        return true
      unless ok do return false
    return true
  let fn := r.fn.getId
  unless ok do
    logWarningAt r.fn m!"could not read off the global variables of `{r.declId.getId}`"
    return #[]
  let eqInfo : DeclInfo := ⟨eqId, s!"the global variables of proc {fn}",
    s!"`{r.declId.getId}.globals`, written out: the global variables `proc {fn}` uses (those of \
      the closed procedures it calls included).  True by `rfl`."⟩
  if !hasHoles then return #[eqInfo]
  return #[eqInfo, ⟨instId, s!"the global variables of proc {fn}, its holes filled",
    s!"The global variables of `{r.declId.getId}` with its holes filled by `holeArgs`: those of \
      `proc {fn}` itself, and those of the procedures `holeArgs.lookup …` filling the holes it \
      calls.  From `{r.instThmId.getId}`."⟩]

/-- Declare an alias `proc f = c;` of `module X (…)`, EasyCrypt's `proc f = M.g`:

* `X.<f>`, the callee `c` itself when it mentions no module parameter, and otherwise `c` read as a
  module expression (`toModuleExpr`, as a hole's callee is) abstracted over the parameters it uses,
  of type `Module.Arr T₁ (… (Module.Arr Tₖ (Module.Proc sig)))`;
* `@[simp] X.<f>.apply_simp : Module.app (… (Module.app X.<f> A₁) …) Aₖ = c`, by `rfl` or by
  `aliasApply` — so that after `simp` the alias *is* `c`, with no call in between.

`X.<f>` is tagged `@[gaudiModuleAlias]` (it has no `X.<f>.procedure`, by which the other tools
recognise a `module`'s procedure, `isModuleProc`), and gets `@[gaudiProcParamNames]` when the
head of `c` records them (an accessor, `F.init`).  Returns `none` if `c` is not a procedure (the
errors have then been reported). -/
def elabAlias (nm : Ident) (P : LeanParams) (paramBs : Array (Ident × Term)) (fn : Ident)
    (c : Term) : CommandElabM (Option ProcResult) := do
  let bs := P.binders
  let usedPos := (Array.range paramBs.size).filter fun i => mentions [paramBs[i]!.1.getId] c.raw
  let errsBefore := errorCount (← get).messages
  -- the callee, with the module parameters in the local context: its signature (as syntax), its
  -- module expression over the parameters, the parameter names its head records
  let res? ← try
      some <$> runTermElabM fun _ => P.withBinders <| withParams paramBs.toList fun fvars => do
        let sigMV ← mkFreshExprMVar (Lean.mkConst ``GaudisCrypt.ProcedureSignature)
        let e ← Term.elabTerm c none
        Term.synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        if e.hasSyntheticSorry then return none
        let ty ← inferType e
        unless ← isDefEq ty (mkApp (Lean.mkConst ``GaudisCrypt.Module)
            (mkApp (Lean.mkConst ``GaudisCrypt.ModuleTypeRep.proc) sigMV)) do
          throwErrorAt c "module: `proc {fn.getId} = …;` is an alias of a procedure, \
            but{indentExpr e}\nis a module of type{indentExpr ty}"
        let sig ← instantiateMVars sigMV
        if sig.hasExprMVar then
          throwErrorAt c "module: cannot determine the signature of the aliased \
            procedure{indentExpr e}"
        let params : List (FVarId × Nat) :=
          (fvars.toList.zipIdx).map fun (x, i) => (x.fvarId!, i)
        let ex ← if usedPos.isEmpty then pure c else toModuleExpr params e
        let names := e.getAppFn.constName?.bind (gaudiProcParamNamesAttr.getParam? (← getEnv))
        return some (← PrettyPrinter.delab (← whnf sig), ex, names)
    catch ex => logException ex; pure none
  if errorCount (← get).messages > errsBefore then return none
  let some (some (sig, expr, names?)) := res? | return none
  let modId := mkIdent (nm.getId ++ fn.getId)
  let thmId := mkIdent (modId.getId ++ `apply_simp)
  if usedPos.isEmpty then
    elabCommand (← `(command| noncomputable def $modId:ident $bs* :
      GaudisCrypt.Module.Proc $sig := $c))
  else
    let mut ty ← `(GaudisCrypt.Module.Proc $sig)
    for i in usedPos.reverse do ty ← `(GaudisCrypt.Module.Arr $(paramBs[i]!.2) $ty)
    -- the `j`-th used parameter is `.var (k-1-j)`, as in `elabProcModule`
    let subst := (Array.range paramBs.size).map fun i =>
      match usedPos.findIdx? (· == i) with
      | some j => Syntax.mkCApp ``GaudisCrypt.ModuleExpression.var
                    #[Syntax.mkNatLit (usedPos.size - 1 - j)]
      | none => paramPlaceholder i
    let mut body : Term := ⟨substParams subst expr⟩
    for _ in usedPos do body ← `(GaudisCrypt.ModuleExpression.abs $body)
    elabCommand (← `(command| noncomputable def $modId:ident $bs* : $ty :=
      GaudisCrypt.ModuleExpression.toModule (m := $body)))
  elabCommand (← `(command| attribute [gaudiModuleAlias] $modId:ident))
  let pns := (names?.getD #[]).map mkIdent
  if names?.isSome then
    elabCommand (← `(command| attribute [gaudiProcParamNames $pns,*] $modId:ident))
  let modRef ← P.ref modId
  if usedPos.isEmpty then
    elabGenerated (← `(command| @[simp] theorem $thmId:ident $bs* :
      $modRef = ($c : GaudisCrypt.Module.Proc $sig) := rfl))
  else
    let mut lhs : Term := modRef
    for i in usedPos do lhs ← appR lhs paramBs[i]!.1
    -- the statement, as a `(x : T) → …` chain (as in `elabProcApplySimp`)
    let mut stmt ← `($lhs = ($c : GaudisCrypt.Module.Proc $sig))
    for i in [0 : usedPos.size] do
      let (x, ty) := paramBs[usedPos[usedPos.size - 1 - i]!]!
      stmt ← `(($x : $ty) → $stmt)
    let ids := usedPos.map (paramBs[·]!.1)
    elabGenerated (← `(command| @[simp] theorem $thmId:ident $bs* : $stmt := by
      intro $ids*
      run_tac _root_.GaudisCrypt.aliasApply $(quote modId.getId)))
  return some { fn, declId := modId, declRef := modRef, usedPos, calleeExprs := #[],
                callees := #[c], instThmId := thmId, paramNames := pns, aliasSig? := some sig }

/-- `f x₁ (f x₂ (… xₙ))` — every tuple built here is right-nested, and a one-element one is just
its element (as in `moduletype`, whose product of `n` field types has `n-1` `.prod`s).  `xs` must
not be empty. -/
def rightNest (f : Term → Term → CommandElabM Term) (xs : Array Term) : CommandElabM Term := do
  let mut acc := xs[xs.size - 1]!
  for j in [0 : xs.size - 1] do acc ← f xs[xs.size - 2 - j]! acc
  return acc

/-- If the declared module type is one introduced by `moduletype` whose fields are exactly the
procedures declared here (same names, order immaterial), its constructor `N.mk`; `none` otherwise.
`N.mk` takes the record `N.Structure`, so the module can then be written
`N.mk { f₁ := …, fₙ := … }` rather than as a nest of `Module.pair`s.

The declared type may be applied to Lean parameters of its own — `: (Sized n)` for a `moduletype
Sized (n : Nat)` — and the constructor is then applied to the same arguments, `Sized.mk n`.  That
works positionally because the command gives `N` and `N.mk` the very same binders, so an argument
list that fits the type fits the constructor: `Sized n` ⟹ `Sized.mk n`, and a `Poly` whose
parameters are all implicit stays bare at both. -/
def moduletypeMk? (mt? : Option Term) (fns : Array Name) : CommandElabM (Option Term) := do
  let some mt := mt? | return none
  -- the declared type is parsed at `term:max`, so an applied one arrives parenthesised
  let mt ← match mt with
    | `(($t:term)) => pure t
    | _            => pure mt
  -- the head has to be a name, but it may carry arguments — taken off the raw syntax rather than
  -- matched as `$as:term*`, so that a named one (`Poly (α := α)`, the only way to write a
  -- moduletype whose parameters are implicit) passes through as it stands
  let (id, args) : Ident × Array Term ←
    if mt.raw.isIdent then
      pure ((⟨mt.raw⟩ : Ident), #[])
    else if mt.raw.getKind == ``Lean.Parser.Term.app && mt.raw[0]!.isIdent then
      pure ((⟨mt.raw[0]!⟩ : Ident), mt.raw[1]!.getArgs.map fun a => (⟨a⟩ : Term))
    else
      return none
  let some n ← (try pure (some (← resolveGlobalConstNoOverload id)) catch _ => pure none)
    | return none
  let env ← getEnv
  -- (an alias of a clone stands for the theory's module type: its record is the theory's, its
  -- `mk` the clone's alias of the theory's)
  let structName := (cloneBase env n).str "Structure"
  unless env.contains (n.str "mk") && isStructure env structName do return none
  -- (the record's `vars`, the module's variables, is not a procedure)
  let fields := (getStructureFields env structName).filter (· != `vars)
  unless fields.size == fns.size && fns.all fields.contains do return none
  let mkId := mkIdent (n.str "mk")
  if args.isEmpty then return some mkId else return some (← `($mkId $args*))

/-- The fields of the declared module type, when it is one introduced by `moduletype` (the head
name of `mt?`, as `moduletypeMk?` reads it). -/
def moduletypeFields? (mt? : Option Term) : CommandElabM (Option (Array Name)) := do
  let some mt := mt? | return none
  let mt ← match mt with
    | `(($t:term)) => pure t
    | _            => pure mt
  let id : Ident ←
    if mt.raw.isIdent then pure (⟨mt.raw⟩ : Ident)
    else if mt.raw.getKind == ``Lean.Parser.Term.app && mt.raw[0]!.isIdent then
      pure (⟨mt.raw[0]!⟩ : Ident)
    else return none
  let some n ← (try pure (some (← resolveGlobalConstNoOverload id)) catch _ => pure none)
    | return none
  let env ← getEnv
  -- (an alias of a clone stands for the theory's module type)
  let n := cloneBase env n
  let structName := n.str "Structure"
  unless env.contains (n.str "mk") && isStructure env structName do return none
  return some ((getStructureFields env structName).filter (· != `vars))

/-- EasyCrypt's `module M : T = { … }` may declare more procedures than `T` lists
(`ElGamal : Scheme` with its `dec`): the module `M` is then the record of `T`'s procedures, in
`T`'s order, and the others are procedures of their own (`M.dec`, declared like the rest).
The procedures the module itself is made of. -/
def procsOfType (mt? : Option Term) (procs : Array ProcResult) :
    CommandElabM (Array ProcResult) := do
  let some fields ← moduletypeFields? mt? | return procs
  unless fields.size < procs.size &&
      fields.all (fun f => procs.any (·.fn.getId == f)) do return procs
  return fields.filterMap fun f => procs.find? (·.fn.getId == f)

/-- The set of the variables `vars` (their `x.var` names), as a `Finset` literal. -/
def varsetLit (vars : Array Ident) : CommandElabM Term := do
  let some last := vars.back? | `((∅ : Finset GaudisCrypt.VariableName))
  vars.pop.foldrM (fun v acc => `(Insert.insert $v $acc))
    (← `((Singleton.singleton $last : Finset GaudisCrypt.VariableName)))

/-- The record whose field `i` is `fields[i]`: `N.mk { f₁ := …, fₙ := … }` when `mk?` is the
constructor of a `moduletype` with exactly these fields (see `moduletypeMk?`), and the right-nested
`Module.pair` of them — which is the same record, only anonymous — otherwise. -/
def mkRecord (mk? : Option Term) (procs : Array ProcResult) (fields : Array Term)
    (vars : Array Ident) (withVarset : Bool := true) : CommandElabM Term := do
  match mk? with
  | some mk =>
      let mut fs ← procs.mapIdxM fun i r =>
        `(Lean.Parser.Term.structInstField| $(r.fn):ident := $(fields[i]!))
      -- (`vars` is empty by default)
      unless vars.isEmpty do
        let vs ← varsetLit vars
        fs := fs.push (← `(Lean.Parser.Term.structInstField|
          $(mkIdent `vars):ident := GaudisCrypt.Module.varset $vs))
      `($mk { $fs:structInstField,* })
  | none =>
      let vs ← `(GaudisCrypt.Module.varset $(← varsetLit vars))
      rightNest (fun a b => `(GaudisCrypt.Module.pair $a $b))
        (if withVarset then fields.push vs else fields)

/-- Declare `X.apply_simp`, the `@[simp]` lemma that applies `X` to its parameters:
```
theorem X.apply_simp (A : T₁) … (Z : Tₙ) :
    Module.app X (Module.pair A (… Z)) = N.mk { f₁ := Module.app X.f₁ A, … }
```
— the record of the procedures, each applied to the parameters *it* uses (`Module.pair` in place of
`N.mk` when the module type is not a `moduletype` name, as in `mkRecord`).  For an empty parameter
list the tuple is the only argument `X` can take, a variable of `Module.Unit`.

Proved by `moduleApply`, which normalises both sides. -/
def elabApplySimp (nm : Ident) (P : LeanParams) (paramBs : Array (Ident × Term))
    (mkId? : Option Term) (procs : Array ProcResult) (vars : Array Ident)
    (withVarset : Bool := true) : CommandElabM Ident := do
  let bs := P.binders
  let n := paramBs.size
  let tId ← internalIdent `paramTuple
  -- the record of the procedures, each applied to the arguments at its `usedPos`
  let paramTerms : Array Term := paramBs.map fun b => b.1
  let rhs ← mkRecord mkId? procs (← procs.mapM fun r => do
    let mut e : Term ← P.ref (procModId nm r)
    for i in r.usedPos do e ← `(GaudisCrypt.Module.app $e $(paramTerms[i]!))
    pure e) vars withVarset
  let argTuple : Term ←
    if n == 0 then pure (tId : Term)
    else rightNest pairR paramTerms
  -- the statement, as a `(x : T) → …` chain (there is no binder syntax to splice into a `theorem`)
  let mut stmt ← `($(← appR (← P.ref nm) argTuple) = $rhs)
  if n == 0 then
    stmt ← `(($tId : GaudisCrypt.Module.Unit) → $stmt)
  else
    for i in [0 : n] do
      let (x, ty) := paramBs[n - 1 - i]!
      stmt ← `(($x : $ty) → $stmt)
  let ids := if n == 0 then #[tId] else paramBs.map (·.1)
  let thmId := mkIdent (nm.getId ++ `apply_simp)
  elabGenerated (← `(command| @[simp] theorem $thmId:ident $bs* : $stmt := by
    intro $ids*
    run_tac _root_.GaudisCrypt.moduleApply $(quote nm.getId)))
  return thmId

/-- The framework lemmas `X.globals_eq` rewrites with: the `globals` of module expressions and of
modules (with the `module_globals` simp set), procedures of modules, looking up the procedures
filling holes, accessors of anonymous records. -/
def globalsFixedLemmas : Array Name := #[
  ``ModuleExpression.globals, ``ModuleExpression.globals_expression, ``Module.procedure_proc',
  ``ProcedureWithHoles.instantiate_empty, ``HoleSigs.Instantiation.lookup_zero_single,
  ``HoleSigs.Instantiation.lookup_zero_cons, ``HoleSigs.Instantiation.lookup_succ,
  ``Module.fst_pair', ``Module.snd_pair', ``Finset.union_empty, ``Finset.empty_union,
  ``Module.accessorPairSimproc]

/-- The framework lemmas `X.expression_eq` (the normal form of a functor `X`) rewrites with, besides
reducing (`reduceSimp`): modules down to their expressions, substitution. -/
def exprFixedLemmas : Array Name := #[
  ``Module.toModule_expression, ``ModuleExpression.reduce_app_left, ``Module.varset_expression,
  ``Module.proc_expression, ``Module.procWithHoles_expression_cons,
  ``ModuleExpression.substituteSimultaneously_rename, ``ModuleExpression.rename,
  ``ModuleExpression.substituteSimultaneously, ``Function.comp_def,
  ``ModuleExpression.variableSubstitution, ``Module.substituteSimultaneously_expression,
  ``Module.rename_expression, ``Module.reduce_expression, ``ModuleExpression.reduce_proc,
  ``Module.expression_pair', ``Module.expressionAppSimproc, ``ModuleExpression.reduceDeltaSimproc,
  ``Module.fst_pair', ``Module.snd_pair', ``Module.accessorPairSimproc]

/-- `c` a reducible definition of a module that `module` declared (its record, or a functor with
`expression_eq`): the alias a clone makes of a theory's module (`H.Lazy.LRO`), unfolded to get at
that module. -/
def isModuleAlias (env : Environment) (c : Name) : Bool :=
  getReducibilityStatusCore env c == .reducible &&
    match (env.find? c).bind (·.value?) with
    | some v =>
      let rec body : Lean.Expr → Lean.Expr
        | .lam _ _ b _ => body b
        | e => e
      match (body v).getAppFn.constName? with
      | some d => gaudiModuleRecordAttr.hasTag env d || env.contains (d ++ `expression_eq) ||
          env.contains (d ++ `globals_eq)
      | none => false
    | none => false

/-- What `X.globals_eq` rewrites the constant `c` with: the lemmas generated for it — `globals_eq`
(of a module, or of a procedure literal), `globals_instantiate` (of a procedure literal with
holes), `apply_simp` (applying a functor or one of its procedures; not the one of a procedure
literal, which would inline its body), `mk_simp` (a module type's accessor) — and `c` itself if it
is a module record declared by `module` (`@[gaudiModuleRecord]`), to get at its fields. -/
def globalsConstLemmas (c : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out : Array Name := #[]
  for s in [`globals_eq, `globals_instantiate, `mk_simp] do
    if env.contains (c ++ s) then out := out.push (c ++ s)
  let procLiteral := c.getString! == "procedure" && isModuleProc env c.getPrefix
  if !procLiteral && env.contains (c ++ `apply_simp) then out := out.push (c ++ `apply_simp)
  if gaudiModuleRecordAttr.hasTag env c then out := out.push c
  -- (also where the clone aliased the theory module's lemmas: those do not reach its fields,
  -- `(Oracle.init LRO).procedure`)
  if isModuleAlias env c then out := out.push c
  return out

open Tactic in
/-- Run `tac` on the main goal; `true` if it changed it (else the state is restored). -/
def globalsTry (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let g ← getMainGoal
  let before ← instantiateMVars (← g.getType)
  try
    tac
    let after ← instantiateMVars (← getMainTarget)
    if after == before then s.restore; return false
    return true
  catch _ => s.restore; return false

open Tactic in
/-- `simp only` with the given lemmas (and simp sets). -/
def simpOnlyWith (ns : Array Name) (withModuleGlobals : Bool) : TacticM Unit := do
  let ids := ns.map mkCIdent
  if withModuleGlobals then evalTactic (← `(tactic| simp only [$[$ids:ident],*, module_globals]))
  else evalTactic (← `(tactic| simp only [$[$ids:ident],*]))

open Tactic in
/-- The constants on the left-hand side of the main goal (an equation). -/
def lhsConsts : TacticM (Array Name) := do
  let some (_, lhs, _) := (← instantiateMVars (← getMainTarget)).eq? | return #[]
  return lhs.getUsedConstants

open Tactic in
/-- Repeat `step` until it makes no progress (at most `fuel` times). -/
partial def repeatProgress (step : TacticM Bool) (fuel : Nat := 200) : TacticM Unit := do
  if fuel == 0 then return
  if ← step then repeatProgress step (fuel - 1)

open Tactic in
/-- One step of normalizing `globals …`: `simp only` with `globalsFixedLemmas`, `module_globals`,
and the lemmas of the constants on the left (`globalsConstLemmas`). -/
def globalsStep : TacticM Bool := do
  let consts ← lhsConsts
  let dyn ← consts.foldlM (fun acc c => return acc ++ (← globalsConstLemmas c)) #[]
  globalsTry (simpOnlyWith (globalsFixedLemmas ++ dyn) true)

open Tactic in
/-- One step of normalizing the expression of a functor: `simp only` with `exprFixedLemmas`, the
functor's own procedures `own` (unfolded), the normal forms `c.expression_eq` of the functors on
the left, and, for a closed module passed to a functor (`G(O, C)`), what takes `C` to the pair of
its procedures: unfolding `C` (`@[gaudiModuleRecord]`) and its module type's `N.mk`, and the
`apply_simp` of the procedures of such a `C` (`C.f = Module.proc C.f.procedure`); else a reduction step
(`reduceSimp`). -/
def exprStep (own : Array Name) : TacticM Bool := do
  let env ← getEnv
  let consts ← lhsConsts
  let dyn := consts.foldl (init := #[]) fun acc c =>
    if env.contains (c ++ `expression_eq) then acc.push (c ++ `expression_eq)
    else if gaudiModuleRecordAttr.hasTag env c || isModuleAlias env c then acc.push c
    else if c.getString! == "mk" && env.contains (c.getPrefix ++ `mk_destruct) then acc.push c
    else if gaudiModuleRecordAttr.hasTag env c.getPrefix && env.contains (c ++ `apply_simp) then
      acc.push (c ++ `apply_simp)
    else acc
  if ← globalsTry (simpOnlyWith (exprFixedLemmas ++ own ++ dyn) false) then return true
  globalsTry reduceSimp

/-- The elements and the other pieces of a set written with `∪`, `insert`, `{·}` and `∅`. -/
partial def globalsFlatten (e : Lean.Expr) (acc : Array Lean.Expr × Array Lean.Expr) :
    MetaM (Array Lean.Expr × Array Lean.Expr) := do
  let e ← instantiateMVars e
  let args := e.getAppArgs
  if e.isAppOfArity ``Max.max 4 then
    return ← globalsFlatten args[3]! (← globalsFlatten args[2]! acc)
  if e.isAppOfArity ``Insert.insert 5 then
    return ← globalsFlatten args[4]! (acc.1.push args[3]!, acc.2)
  if e.isAppOfArity ``Singleton.singleton 4 then return (acc.1.push args[3]!, acc.2)
  if e.isAppOf ``EmptyCollection.emptyCollection then return acc
  return (acc.1, acc.2.push e)

/-- `{v₁, …, vₙ} ∪ (o₁ ∪ (… ∪ oₘ))`, as a `Finset VariableName` (`∅` if there is nothing). -/
def globalsSetExpr (vs others : Array Lean.Expr) : MetaM Lean.Expr := do
  let vnT := Lean.mkConst ``VariableName
  let setT ← mkAppM ``Finset #[vnT]
  let lit? ← match vs.back? with
    | none => pure none
    | some last => do
      let single ← mkAppOptM ``Singleton.singleton #[vnT, setT, none, some last]
      pure (some (← vs.pop.foldrM
        (fun v s => mkAppOptM ``Insert.insert #[vnT, setT, none, some v, some s]) single))
  let pieces := lit?.toArray ++ others
  match pieces.back? with
  | none => mkAppOptM ``EmptyCollection.emptyCollection #[setT, none]
  | some last => pieces.pop.foldrM (fun p s => mkAppM ``Max.max #[p, s]) last

/-- Rewrite `lhs` to a right-hand side: run `tac` on the goal `lhs = ?r`, under a new metavariable
depth so that it cannot assign `?r` (as `rw`'s closing `rfl` would), take what the left-hand side
has become, `lhs'`, and make it the right-hand side `finish lhs'`. Use reflexivity when
unchanged and compare normalized sets by membership first. Returns the right-hand side and
the proof of `lhs = rhs`, or `none` if a step fails. -/
def rewriteToRhs (lhs : Lean.Expr) (tac : Tactic.TacticM Unit)
    (finish : Lean.Expr → MetaM Lean.Expr := pure) :
    TermElabM (Option (Lean.Expr × Lean.Expr)) := do
  let r ← mkFreshExprMVar (← inferType lhs)
  withNewMCtxDepth do
    let g ← mkFreshExprMVar (← mkEq lhs r)
    let gs ← try Tactic.run g.mvarId! tac catch _ => pure [g.mvarId!, g.mvarId!]
    let [g'] := gs | return none
    let some (_, lhs', _) := (← instantiateMVars (← g'.getType)).eq? | return none
    let rhs ← finish lhs'
    r.mvarId!.assign rhs
    -- Reordering a union or removing duplicates can make a failed `rfl` unfold
    -- entire module expressions. The membership proof treats their globals as atoms.
    let close ← if lhs' == rhs then `(tactic| rfl) else
      `(tactic| first
        | (ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, or_false, false_or]; try tauto; done)
        | rfl)
    let [] ← try Tactic.run g' (Tactic.evalTactic close)
        catch _ => pure [g']
      | return none
    -- (instantiated here: leaving the new depth forgets the assignments made under it)
    return some (← instantiateMVars rhs, ← instantiateMVars g)

/-- The pieces of `p₁ ∪ (p₂ ∪ (… ∪ pₙ))`, as `globalsSetExpr` builds a right-hand side. -/
partial def globalsPieces (e : Lean.Expr) : Array Lean.Expr :=
  if e.isAppOfArity ``Max.max 4 then #[e.getArg! 2] ++ globalsPieces (e.getArg! 3) else #[e]

/-- For a right-hand side `rhs` of `X.globals_eq` that keeps pieces `(e.reduce).globals` (an
expression `e` that does not reduce further, as `A(H)` for a module `A` that is a Lean variable):
a bound `rhs ⊆ B`, each such piece replaced by `e.globals` (`ModuleExpression.globals_reduce_subset`,
`e` terminating by `term`), normalized. Repeat for inner reductions exposed by this step,
as when a procedure hole is filled by an abstract functor application. -/
partial def globalsBound? (rhs : Lean.Expr) (term : TSyntax `tactic) :
    TermElabM (Option (Lean.Expr × Lean.Expr)) := do
  let pieces := globalsPieces rhs
  unless pieces.any (fun p => p.isAppOfArity ``ModuleExpression.globals 1 &&
      (p.getArg! 0).isAppOfArity ``ModuleExpression.reduce 1) do return none
  let flat (s : Lean.Expr) : MetaM Lean.Expr := do
    let (vs, os) ← globalsFlatten s (#[], #[])
    globalsSetExpr vs os
  let mut bounds : Array (Lean.Expr × Lean.Expr) := #[]
  for p in pieces do
    if p.isAppOfArity ``ModuleExpression.globals 1 &&
        (p.getArg! 0).isAppOfArity ``ModuleExpression.reduce 1 then
      let e := (p.getArg! 0).getArg! 0
      let ht ← mkFreshExprMVar (← mkAppM ``ModuleExpression.Terminating #[e])
      -- (quietly: a typing the tactic does not find is no error, just no bound)
      let msgs ← Core.getMessageLog
      Core.setMessageLog {}
      let ok ← Term.withoutErrToSorry do
        try pure (← Tactic.run ht.mvarId! (Tactic.evalTactic term)).isEmpty catch _ => pure false
      let ok := ok && !(← instantiateMVars ht).hasSorry && !(← MonadLog.hasErrors)
      Core.setMessageLog msgs
      unless ok do return none
      let some (s, pf) ← rewriteToRhs (← mkAppM ``ModuleExpression.globals #[e])
          (repeatProgress globalsStep) flat | return none
      let h ← mkAppM ``ModuleExpression.globals_reduce_subset_of_eq #[← instantiateMVars ht, pf]
      if let some (s', h') ← globalsBound? s term then
        bounds := bounds.push (s', ← mkAppM ``Finset.Subset.trans #[h, h'])
      else
        bounds := bounds.push (s, h)
    else
      bounds := bounds.push (p, ← mkAppM ``Finset.Subset.refl #[p])
  let some (last, hlast) := bounds.back? | return none
  let (B, h) ← bounds.pop.foldrM (fun (s, hs) (acc, hacc) => do
      return (← mkAppM ``Max.max #[s, acc], ← mkAppM ``Finset.union_subset_union #[hs, hacc]))
    (last, hlast)
  return some (B, h)

/-- Declare `X.globals_eq : globalsOfModule X = {…}`: the variables `X` declares, then the other
variables its procedures use (each once, those of the callees that are not parameters included),
then whatever else is left (the `globals` of a module that is a Lean variable, say).  For a functor
(`paramProd?`, the type of its parameter tuple), also `X.expression_eq : X.expression = …`, its
normal form.

The right-hand side is computed, not predicted: it starts as the left-hand side, which is
rewritten with a fixed set of lemmas only — those of the framework (`globalsFixedLemmas`) and those
generated for the constants it meets (`globalsConstLemmas`: `C.globals_eq` of another module,
`C.f.procedure.globals_eq`/`globals_instantiate` of a procedure, `apply_simp`, `mk_simp`) — until
none applies; then it is put in order and deduplicated.  What has no such lemma (a module that is a
Lean variable) stays as it is.  Nothing is unfolded but `X` itself and module records declared by
`module` (`@[gaudiModuleRecord]`, just the record of their procedures); no procedure body is ever
looked at.

For a functor, `globalsOfModule X` is the `globals` of the normal form of its expression, `.abs` of
the record: so that is computed first, `X.expression_eq`, by unfolding `X` and its own procedures,
taking the record apart (each component terminating, being well-typed, `moduletyping`) and reducing
(`reduceSimp`, with the normal forms `G.expression_eq` of the functors it applies).  The parameters
contribute nothing to the globals: they are variables.

Both lemmas are built as terms and added directly, their statements never going through syntax.
Warns and declares nothing if a proof fails, or runs out of heartbeats (it gets a budget of its own,
four times `maxHeartbeats`: reducing the record of a functor that applies others can take a while,
`SigmaProtocol`'s `SimulateHonestVerifier` some 240000). -/
def elabGlobalsEq (nm : Ident) (P : LeanParams) (procs : Array ProcResult)
    (vars : Array Ident) (paramProd? : Option Term := none) (withVarset : Bool := true) :
    CommandElabM (Array DeclInfo) := do
  let xRef ← P.ref nm
  let declared ← varsetLit vars
  let ns ← getCurrNamespace
  let globalsId := nm.getId ++ `globals_eq
  let subsetId := nm.getId ++ `globals_subset
  let exprId := nm.getId ++ `expression_eq
  let own ← procs.mapM fun r => do
    let id := procModId nm r
    return (← liftCoreM <| realizeGlobalConstNoOverload id)
  -- its own heartbeat budget, four times the usual: reducing a functor's record can take a while
  -- (`none`: not proved; `some b`: proved, with `X.globals_subset` as well if `b`)
  let ok? ← runTermElabM fun _ => Term.elabBinders P.binders fun xs => withCurrHeartbeats <|
   withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 4 * ctx.maxHeartbeats }) <|
   tryCatchRuntimeEx (do
    let xe ← Term.elabTerm xRef none
    let declaredE ← Term.elabTerm declared (← mkAppM ``Finset #[Lean.mkConst ``VariableName])
    Term.synthesizeSyntheticMVarsNoPostponing
    let xe ← instantiateMVars xe
    let declaredE ← instantiateMVars declaredE
    let some xc := xe.getAppFn.constName? | return none
    -- the right-hand side: the declared variables first, then the others, each once
    let finish (lhs' : Lean.Expr) : MetaM Lean.Expr := do
      let (dvs, _) ← globalsFlatten declaredE (#[], #[])
      let (fvs, others) ← globalsFlatten lhs' (#[], #[])
      let mut vs : Array Lean.Expr := #[]
      for v in dvs ++ fvs do
        unless vs.contains v do vs := vs.push v
      let mut os : Array Lean.Expr := #[]
      for o in others do
        unless os.contains o do os := os.push o
      globalsSetExpr vs os
    let lhs ← mkAppM ``globalsOfModule #[xe]
    -- where `rhs` keeps a `reduce` that does not go away: `X.globals_subset`, a bound
    let addBound (rhs pf : Lean.Expr) (Δ : Term) : TermElabM Bool := do
      let term ← `(tactic| exact GaudisCrypt.ModuleExpression.terminating_of_exists_hasType
        (Δ := $Δ) ⟨_, by
          moduletyping
          repeat' (apply GaudisCrypt.ModuleExpression.reduce_hasType <;> moduletyping)⟩)
      let some (B, hB) ← globalsBound? rhs term | return false
      -- in order and each once, as `rhs` (else as it is)
      let (B, hB) ← match ← rewriteToRhs B (pure ()) finish with
        | some (B', hEq) =>
          pure (B', ← mkAppM ``Finset.Subset.trans #[hB, ← mkAppM ``Eq.subset #[hEq]])
        | none => pure (B, hB)
      let ty ← mkAppM ``LE.le #[lhs, B]
      addGeneratedTheorem (ns ++ subsetId) xs ty
        (← mkAppM ``globalsOfModule_subset_of_eq_of_subset #[pf, hB])
      return true
    match paramProd? with
    | none =>
      let some (rhs, pf) ← rewriteToRhs lhs (repeatProgress globalsStep) finish | return none
      addGeneratedTheorem (ns ++ globalsId) xs (← mkEq lhs rhs) pf
      return some (← addBound rhs pf (← `([])))
    | some paramProd =>
      -- the normal form of `X`'s expression
      let ex ← mkAppM ``Module.expression #[xe]
      let splits : Array Ident :=
        #[mkCIdent ``ModuleExpression.reduce_abs_of_terminating] ++
        (Array.replicate (procs.size + (if withVarset then 1 else 0) - 1)
          (mkCIdent ``ModuleExpression.reduce_pair_terminating))
      let term ← `(tactic| exact GaudisCrypt.ModuleExpression.terminating_of_exists_hasType
        (Δ := [GaudisCrypt.Module.moduleTypeRep $paramProd]) ⟨_, by moduletyping⟩)
      let some (nf, pfE) ← rewriteToRhs ex (do
          Tactic.evalTactic (← `(tactic| simp only [$(mkCIdent xc):ident,
            GaudisCrypt.Module.toModule_expression]))
          Tactic.evalTactic (← `(tactic| rw [$[$splits:ident],*]))
          Tactic.evalTactic (← `(tactic| all_goals try ($term:tactic)))
          if (← Tactic.getGoals).length != 1 then throwError "a component does not terminate"
          repeatProgress (exprStep own))
        | return none
      addGeneratedTheorem (ns ++ exprId) xs (← mkEq ex nf) pfE
      -- its globals
      let gnf ← mkAppM ``ModuleExpression.globals #[nf]
      let some (rhs, pfG) ← rewriteToRhs gnf (repeatProgress globalsStep) finish | return none
      let eq ← mkEq lhs rhs
      let pf ← mkEqTrans (← mkCongrArg (Lean.mkConst ``ModuleExpression.globals) pfE) pfG
      let pf ← mkExpectedTypeHint pf eq
      addGeneratedTheorem (ns ++ globalsId) xs eq pf
      return some (← addBound rhs pf (← `([GaudisCrypt.Module.moduleTypeRep $paramProd]))))
    (fun _ => return none)
  let some withBound := ok? | do
    logWarningAt nm m!"could not prove `{nm.getId}.globals_eq`, `globalsOfModule {nm.getId} = …`; \
      not declared"
    return #[]
  let bInfo : Array DeclInfo := if withBound then #[⟨subsetId, "a bound on its global variables",
    s!"`globalsOfModule {nm.getId} ⊆ …`: where `{globalsId}` keeps the `reduce` of an expression \
      that reduces no further (a module that is a Lean variable, applied), the globals of that \
      expression instead."⟩] else #[]
  let gInfo : DeclInfo := ⟨globalsId, "its global variables",
    s!"`globalsOfModule {nm.getId}`, the global variables of the module: those it declares \
      (`var`), and those its procedures use (`globals`, those of the callees that are not \
      parameters included)."⟩
  if paramProd?.isNone then return #[gInfo] ++ bInfo
  return #[⟨exprId, "its normal form",
    s!"The expression of `{nm.getId}`, normalized: `.abs` of the record of its procedures, each \
      applied to the parameters it uses (and of its variables).  What `{globalsId}` reads off, and \
      what `globals_eq` of a module applying `{nm.getId}` reduces that application with."⟩, gInfo]
    ++ bInfo

/-- Declare the module `X` itself: the record of its procedures (a right-nested `.pair`, as
`moduletype` nests its fields) — each of them the constant `X.<f>` declared by `elabProcModule`,
applied to the parameters that `f` uses — abstracted over *all* the parameters at once, used or
not, which it takes as one right-nested tuple.  So `X : Module.Arr (Module.Prod T₁ (… Tₙ)) M`, with
`M` the declared module type, degenerating to `Module.Arr Module.Unit M` for an empty parameter list
and to plain `M` when the declaration has no parameter list at all.

(A declaration without a module type never gets here: it is the declaration of the module type
`X.ModuleType` followed by the declaration of `X` with it, see `anonModuleCommands`.)

With no parameter list there is no `.abs`, and no procedure can call a parameter either, so the
whole thing stays at the `Module` level: `X` is then `Module.pair X.f₁ (… X.fₙ)`, with no detour
through `ModuleExpression` and `toModule` — and when the declared module type is a `moduletype`
name `N` with exactly these fields, the named form `N.mk { f₁ := X.f₁, … }` instead.

With a parameter list `X` also gets the `@[simp]` lemma `X.apply_simp` for applying it to one (see
`elabApplySimp`).

Declares nothing (and returns `#[]`) if the declaration has no procedures.  The result lists what
was declared, for `logDeclared`. -/
def elabModule (nm : Ident) (P : LeanParams) (params? : Option (Array (Ident × Term)))
    (mt : Term) (procs : Array ProcResult) (vars : Array Ident) :
    CommandElabM (Array DeclInfo) := do
  if procs.isEmpty && vars.isEmpty then return #[]
  let bs := P.binders
  -- `X.vars`, the varset of the variables `X` declares, `∅` if none (what a view of `X` at a
  -- module type with fewer procedures, `structuralView?`, takes for its `vars`)
  let varsDecl : Array DeclInfo ← do
    let varsId := mkIdent (nm.getId ++ `vars)
    elabCommand (← `(command| noncomputable abbrev $varsId:ident $bs* :
        GaudisCrypt.Module.Varset := GaudisCrypt.Module.varset $(← varsetLit vars)))
    pure #[⟨varsId.getId, "its variables",
      s!"`Module.varset` of the variables `module {nm.getId}` declares (`var`), the last \
        component of its record."⟩]
  let paramBs := params?.getD #[]
  let n := paramBs.size
  let prod := fun (a b : Term) => `(GaudisCrypt.Module.Prod $a $b)
  let mkId? ← moduletypeMk? (some mt) (procs.map (·.fn.getId))
  -- (the record ends in the varset of the module's variables, as every module type does)
  let withVarset := true
  let paramProd ←
    if n == 0 then `(GaudisCrypt.Module.Unit) else rightNest prod (paramBs.map (·.2))
  let ty ← match params? with
    | none => pure mt
    | some _ => `(GaudisCrypt.Module.Arr $paramProd $mt)
  -- what the docstrings of `X` and `X.apply_simp` say about the declaration
  let procList := ", ".intercalate (procs.toList.map fun r => s!"`{nm.getId ++ r.fn.getId}`")
  let applyList := ", ".intercalate
    (procs.toList.map fun r => s!"`{nm.getId ++ r.fn.getId}.apply_simp`")
  let names := ", ".intercalate (paramBs.toList.map fun b => s!"`{b.1.getId}`")
  let paramList :=
    if n == 0 then "its empty parameter list"
    else if n == 1 then s!"its single parameter {names}"
    else s!"its {n} parameters {names}"
  let resultType := "with `M` the module type it was declared with"
  if params?.isNone then
    let body ← mkRecord mkId? procs (← procs.mapM fun r => P.ref (procModId nm r)) vars
      withVarset
    elabCommand (← `(command| noncomputable def $nm:ident $bs* : $ty := $body))
    elabCommand (← `(command| attribute [gaudiModuleRecord] $nm:ident))
    let globalsDecls ← elabGlobalsEq nm P procs vars none withVarset
    return varsDecl ++ globalsDecls ++ #[⟨nm.getId, "the module itself",
      s!"The module declared by `module {nm.getId}`: the record of its procedures {procList}.\n\n\
        The declaration has no parameter list, so no procedure of it can call one either and the \
        module is not a function — it is the plain record itself, and there is no \
        `{nm.getId}.apply_simp` to apply it with."⟩]
  -- the parameter at position `i` is the `i`-th component of the argument tuple `.var 0`
  let subst ← (Array.range n).mapM fun i => do
    let mut e ← `(GaudisCrypt.ModuleExpression.var 0)
    for _ in [0 : i] do e ← `(GaudisCrypt.ModuleExpression.snd $e)
    if i + 1 < n then e ← `(GaudisCrypt.ModuleExpression.fst $e)
    pure e
  -- each field is the already-declared `X.<f>`, applied to the parameters that `f` uses (in
  -- declaration order, the order `elabProcModule` abstracted them in)
  let fields ← procs.mapM fun r => do
    let mut e ← `(GaudisCrypt.Module.expression $(← P.ref (procModId nm r)))
    for i in r.usedPos do e ← `(GaudisCrypt.ModuleExpression.app $e $(subst[i]!))
    pure e
  let vsE ← `(GaudisCrypt.ModuleExpression.varset $(← varsetLit vars))
  let mut body ← rightNest (fun a b => `(GaudisCrypt.ModuleExpression.pair $a $b))
    (if withVarset then fields.push vsE else fields)
  if params?.isSome then body ← `(GaudisCrypt.ModuleExpression.abs $body)
  elabCommand (← `(command| noncomputable def $nm:ident $bs* : $ty :=
    GaudisCrypt.ModuleExpression.toModule (m := $body)))
  let thmId ← elabApplySimp nm P paramBs mkId? procs vars withVarset
  let globalsDecls ← elabGlobalsEq nm P procs vars (some paramProd) withVarset
  let abstraction :=
    if n == 0 then
      s!"abstracted over {paramList}: `Module.Arr Module.Unit M`, {resultType}, so that the only \
        argument it takes is the empty tuple"
    else
      s!"abstracted over {paramList}, which it takes as one right-nested tuple: `Module.Arr \
        (T₁ ×ₘ (… ×ₘ Tₙ)) M`, {resultType}"
  let applied :=
    if n == 0 then s!"applying `{nm.getId}` to the empty tuple"
    else s!"applying `{nm.getId}` to a tuple of {paramList}"
  return varsDecl ++ globalsDecls ++ #[⟨nm.getId, "the module itself",
      s!"The module declared by `module {nm.getId}`, {abstraction}.\n\nApplied to such a tuple it \
        is the record of its procedures {procList}, each applied to the parameters that procedure \
        itself uses — which is what the `@[simp]` lemma `{thmId.getId}` says."⟩,
    ⟨thmId.getId, "applying it to its parameters",
      s!"`@[simp]`: {applied} — the record of its \
        procedures {procList}, each applied to the parameters it uses.\n\nThis is the lemma that \
        unfolds a module *use*: `simp` rewrites with it, then with the field lemmas of the module \
        type (`N.f.mk_simp`) to get at the one procedure the goal is about, and then with \
        {applyList} to fill that procedure's holes."⟩]

/-- The Lean parameters `P` of a `module X (…) using (…) …` declaration (its own binders `lps`, and
the section variables it uses), and its module parameters (`using`; `none` without a list). -/
def moduleParams (lps : Array (TSyntax `gaudi_param))
    (params? : Option (Array (TSyntax `proc_binder))) :
    CommandElabM (LeanParams × Option (Array (Ident × Term))) := do
  let ownBs ← paramBinders "module" lps
  -- as in `proc`, a binder may name several parameters of one module type
  let paramBs? ← params?.mapM fun ps => return (← ps.mapM fun b => match b with
    | `(proc_binder| $id:ident : $ty:term) => pure #[(id, ty)]
    | `(proc_binder| $id:ident $ids:ident* : $ty:term) => pure ((#[id] ++ ids).map (·, ty))
    | _ => throwUnsupportedSyntax).flatten
  let paramBs := paramBs?.getD #[]
  -- (a module parameter hides the section variable of its name)
  let P ← nameParams
    ((← sectionBinders (← getRef) ownBs (paramBs.map (·.1.getId))) ++ ownBs)
  return (P, paramBs?)

/-- Declare the variables of `module X` (`var x : T;`, the global variable `X.x`, with
`module_var`).  Returns their names (`X.x.var`, in full) and what was declared. -/
def declareModuleVars (nm : Ident) (procs : Array (TSyntax `gaudi_module_proc)) :
    CommandElabM (Array Ident × Array DeclInfo) := do
  let mut declared : Array DeclInfo := #[]
  let mut vars : Array Ident := #[]
  for p in procs do
    if let `(gaudi_module_proc| var $bs:proc_binder,* ;) := p then
      for b in bs.getElems do
        let (ids, ty) ← match b with
          | `(proc_binder| $id:ident : $ty:term) => pure (#[id], ty)
          | `(proc_binder| $id:ident $ids:ident* : $ty:term) => pure (#[id] ++ ids, ty)
          | _ => throwUnsupportedSyntax
        for x in ids do
          let xId := mkIdentFrom x (nm.getId ++ x.getId)
          elabCommand (← `(module_var $xId : $ty))
          -- (the full name, as `module_var` gives it, so that it compares with the others)
          let xv := mkCIdentFrom x ((← getCurrNamespace) ++ nm.getId ++ x.getId ++ `var)
          if vars.any (·.getId == xv.getId) then
            throwErrorAt x "variable `{x.getId}` declared twice"
          vars := vars.push xv
          declared := declared.push ⟨nm.getId ++ x.getId, s!"var {x.getId}",
            s!"The variable `{x.getId}` of `module {nm.getId}` (EasyCrypt's `var {x.getId}`): \
              a global variable, declared with `module_var`, and one of the module's variables \
              (its `vars`)."⟩
  return (vars, declared)

/-- The `moduletype` field `proc f (a₁, …) -> R;` of a signature `sig` (an elaborated
`ProcedureSignature`), its arguments named `names` if there are as many of them as arguments. -/
def sigField (fn : Ident) (sig : Lean.Expr) (names : Array Ident) :
    TermElabM (TSyntax `moduletypeField) := do
  let (tys, ret) ← sigSyntax fn sig
  let args ← if names.size == tys.size then
      (names.zip tys).mapM fun (n, t) => `(proc_arg| $n:ident : $t)
    else tys.mapM fun t => `(proc_arg| $t:term)
  `(moduletypeField| proc $fn:ident ( $args,* ) -> $ret ;)

/-- The `moduletype` fields of the procedures of `module X { … }` (no module type) whose signature
is not written out — an alias `proc f = c;`, a procedure without its return type — inferred by
declaring them as `module` would (`elabAlias`/`elabProcedure`, after the variables) and reading
their signatures off.  All of it is undone afterwards (environment and messages); a procedure that
does not elaborate gets no field (`module` reports its errors when it declares it). -/
def inferProcFields (nm : Ident) (lps : Array (TSyntax `gaudi_param))
    (params? : Option (Array (TSyntax `proc_binder))) (procs : Array (TSyntax `gaudi_module_proc)) :
    CommandElabM (Array (Name × TSyntax `moduletypeField)) := do
  let saved ← get
  let res ← try
      let (P, paramBs?) ← moduleParams lps params?
      let paramBs := paramBs?.getD #[]
      discard <| declareModuleVars nm procs
      let mut out : Array (Name × TSyntax `moduletypeField) := #[]
      for p in procs do
        let some r ← match p with
            | `(gaudi_module_proc| proc $fn:ident = $c:term ;) => elabAlias nm P paramBs fn c
            | `(gaudi_module_proc| proc $_:ident ( $_,* ) { $[var $_,* ;]* $_* return $_ $[;]? }
                $[;]?) => elabProcedure nm P paramBs p
            | _ => pure none
          | continue
        let field ← runTermElabM fun _ => P.withBinders do
          let sig ← match r.aliasSig? with
            | some sig => Term.elabTerm sig (some (Lean.mkConst ``ProcedureSignature))
            | none => do
                let t ← `(GaudisCrypt.ProcedureWithHoles.signature $(r.declRef))
                Term.elabTerm t none
          Term.synthesizeSyntheticMVarsNoPostponing
          sigField r.fn (← instantiateMVars sig) r.paramNames
        out := out.push (r.fn.getId, field)
      pure (some out)
    catch _ => pure none
  -- (a procedure that does not elaborate gets no field: `module` reports its errors itself)
  set saved
  return res.getD #[]

/-- `module X … { … }` without a module type is `moduletype X.ModuleType … { … }` followed by
`module X … : X.ModuleType … { … }`: this builds the two commands.  The module type has the same
Lean parameters `lps` (and section variables), and a `proc` field for each procedure, in order:
`proc f (x : T, …) -> R;` from the header `proc f (x : T, …) : R { … }`, and for one whose
signature is not written out (an alias, a procedure without return type) the signature inferred by
`inferProcFields`.  The module type is referred to with its non-instance parameters given by name
(`X.ModuleType (n := n)`). -/
def anonModuleCommands (nm : Ident) (lps : Array (TSyntax `gaudi_param))
    (params? : Option (Array (TSyntax `proc_binder))) (procs : Array (TSyntax `gaudi_module_proc)) :
    CommandElabM (TSyntax `command × Term) := do
  -- (a malformed parameter list is reported as `module`'s, not as the module type's)
  discard <| paramBinders "module" lps
  -- the procedures whose signature is written out, and those to infer
  let written ← procs.filterMapM fun p => match p with
    | `(gaudi_module_proc| proc $fn:ident ( $bs:proc_binder,* ) : $rty:term {
          $[var $_,* ;]* $_* return $_ $[;]? } $[;]?) => do
        let args ← bs.getElems.flatMapM fun b => match b with
          | `(proc_binder| $id:ident : $ty:term) => return #[← `(proc_arg| $id:ident : $ty)]
          | `(proc_binder| $id:ident $ids:ident* : $ty:term) =>
              (#[id] ++ ids).mapM fun x => `(proc_arg| $x:ident : $ty)
          | _ => throwUnsupportedSyntax
        return some (fn.getId, ← `(moduletypeField| proc $fn:ident ( $args,* ) -> $rty ;))
    | _ => pure none
  let toInfer := procs.filter fun p =>
    p.raw.getKind != ``gaudiModuleVar && !written.any fun (n, _) => n == p.raw[1].getId
  let inferred ← if toInfer.isEmpty then pure #[] else inferProcFields nm lps params? toInfer
  let fields ← procs.filterMapM fun p => do
    if p.raw.getKind == ``gaudiModuleVar then return none
    let n := p.raw[1].getId
    return ((written ++ inferred).find? (·.1 == n)).map (·.2)
  let mtId := mkIdentFrom nm (nm.getId ++ `ModuleType)
  let cmd ← `(command| moduletype $mtId:ident $lps:gaudi_param* { $fields:moduletypeField* })
  -- its parameters, as `moduletype` computes them for that command
  let ownBs ← paramBinders "moduletype" lps
  let bs := (← sectionBinders cmd ownBs) ++ ownBs
  let mut named : Array Term := #[]
  for b in bs do
    if b.raw.getKind == ``Lean.Parser.Term.instBinder then continue
    for x in ← getBracketedBinderIds b.raw do
      if x.isAnonymous then continue
      let xi := mkIdent x
      named := named.push ⟨(← `(Lean.Parser.Term.namedArgument| ($xi:ident := $xi))).raw⟩
  let mt ← if named.isEmpty then pure (mtId : Term) else `($mtId:ident $named*)
  return (cmd, mt)

end GaudisCrypt.ModuleDecl

open Lean Elab Command GaudisCrypt.ModuleDecl in
elab_rules : command
  | `(module $nm:ident $lps:gaudi_param* $[using ( $params:proc_binder,* )]? $[: $mt:term]? {
        $procs:gaudi_module_proc*
      }) => do
    let some mt := mt | do
      -- no module type: `moduletype X.ModuleType … { … }`, then `module X … : X.ModuleType … { … }`
      let (mtCmd, mtTerm) ← anonModuleCommands nm lps (params.map (·.getElems)) procs
      elabCommand mtCmd
      elabCommand (← `(module $nm:ident $lps:gaudi_param* $[using ( $params,* )]? : $mtTerm {
          $procs:gaudi_module_proc* }))
    let (P, paramBs?) ← moduleParams lps (params.map (·.getElems))
    let paramBs := paramBs?.getD #[]
    if params.isNone then warnModuleTypedParam P
    let mut results : Array ProcResult := #[]
    -- the module's variables first (a procedure may use one declared after it)
    let (vars, varDecls) ← declareModuleVars nm procs
    let mut declared : Array DeclInfo := varDecls
    for p in procs do
      if let `(gaudi_module_proc| var $_:proc_binder,* ;) := p then continue
      if let `(gaudi_module_proc| proc $fn:ident = $c:term ;) := p then
        let some r ← elabAlias nm P paramBs fn c | continue
        results := results.push r
        let f := fn.getId
        let used := ", ".intercalate (r.usedPos.toList.map fun i => s!"`{paramBs[i]!.1.getId}`")
        declared := declared.push ⟨r.declId.getId,
          if r.usedPos.isEmpty then s!"proc {f}, an alias"
          else s!"proc {f}, an alias, in {used}",
          if r.usedPos.isEmpty then
            s!"`proc {f} = …;` of `module {nm.getId}`: an alias, EasyCrypt's `proc {f} = M.g`.  \
              Its callee mentions no module parameter, so `{r.declId.getId}` is the callee itself."
          else
            s!"`proc {f} = …;` of `module {nm.getId}`: an alias, EasyCrypt's \
              `proc {f} = M.g` — the callee itself, as a module abstracted over the module \
              parameters it uses ({used}, in declaration order).  It has no `{r.declId.getId}.procedure`: applied \
              with the `@[simp]` lemma `{r.instThmId.getId}`, it *is* the callee."⟩
        declared := declared.push ⟨r.instThmId.getId,
          if r.usedPos.isEmpty then s!"proc {f} as its callee"
          else s!"applying proc {f} to {used}",
          s!"`@[simp]`: the alias `{r.declId.getId}`{if r.usedPos.isEmpty then "" else
            s!", applied to the parameters its callee uses ({used}),"} is its callee, as written \
            in the declaration."⟩
        continue
      let some r ← elabProcedure nm P paramBs p | continue
      results := results.push r
      let fn := r.fn.getId
      let used := ", ".intercalate (r.usedPos.toList.map fun i => s!"`{paramBs[i]!.1.getId}`")
      let holes :=
        if r.callees.isEmpty then "it calls no module parameter, so it has no holes"
        else if r.callees.size == 1 then
          s!"the one call it makes to a module parameter ({used}) is its single hole"
        else s!"the {r.callees.size} calls it makes to module parameters ({used}) are its holes, \
          in the order the body makes them"
      -- the short names: the `#check`s are inserted right after the command, in the same namespace
      declared := declared.push ⟨r.declId.getId, s!"body of proc {fn}",
        s!"The body of `proc {fn}` of `module {nm.getId}`, as a procedure of its own: {holes}.\n\n\
          A hole stands for a call whose callee is not known here — a module parameter is supplied \
          only when the module is applied — so the body is a `ProcedureWithHoles`, to be \
          instantiated (see `{r.instThmId.getId}`) rather than run.  Use `{nm.getId ++ fn}` for \
          this procedure as a *module*."⟩
      declared := declared.push ⟨r.instThmId.getId,
        s!"instantiating the holes of proc {fn}",
        s!"Instantiating the holes of `{r.declId.getId}` with a tuple `holeArgs` of procedures: \
          the body of `proc {fn}` as written, with each hole call replaced by the matching \
          `holeArgs.lookup` (`HoleIndex.zero` being the first hole the body declared).  True by \
          `rfl`.\n\nDeliberately *not* `@[simp]`, unlike the other `apply_simp` lemmas: its \
          right-hand side is the whole body written out, so letting it fire on its own would turn \
          any goal mentioning an instantiated procedure into that body.  Inlining a procedure is a \
          step to ask for by name (`simp [{r.instThmId.getId}]`)."⟩
      declared := declared ++ (← elabProcGlobals P r)
      let modId ← elabProcModule nm P paramBs r
      declared := declared.push ⟨modId.getId,
        if r.usedPos.isEmpty then s!"proc {fn} as a module"
        else s!"proc {fn} as a module, in {used}",
        if r.usedPos.isEmpty then
          s!"`proc {fn}` of `module {nm.getId}` as a module: `Module.proc {r.declId.getId}`, of \
            type `Module.Proc (procsig …)`.  It uses no module parameter, so it is not a function \
            — `{modId.getId}.apply_simp` says exactly that."
        else
          s!"`proc {fn}` of `module {nm.getId}` as a module, abstracted over the module \
            parameters it uses ({used}, in declaration order): `Module.Arr … (Module.Proc \
            (procsig …))`.\n\nApply it with the `@[simp]` lemma `{modId.getId}.apply_simp`, which \
            fills the holes of `{r.declId.getId}` with the callees the body called."⟩
      let procThmId ← elabProcApplySimp nm P paramBs r
      declared := declared.push ⟨procThmId.getId,
        if r.usedPos.isEmpty then s!"proc {fn} as the procedure itself"
        else s!"applying proc {fn} to {used}",
        if r.usedPos.isEmpty then
          s!"`@[simp]`: `{modId.getId} = Module.proc {r.declId.getId}` — true by definition, \
            `proc {fn}` using no module parameter and so having no holes to fill."
        else
          s!"`@[simp]`: applying `{modId.getId}` to the parameters `proc {fn}` uses ({used}) is \
            `Module.proc ({r.declId.getId}.instantiate …)` — the procedure with its holes filled \
            by the callees they were made from, each written as it was in the body (with the \
            arguments in place of the module parameters) and turned into a `Procedure` by \
            `Module.Proc.procedure`."⟩
    -- `X` itself — only when every procedure made it (a missing field would not type-check)
    let nProcs := (procs.filter fun (p : TSyntax `gaudi_module_proc) =>
      p.raw.getKind != ``gaudiModuleVar).size
    if results.size == nProcs then
      declared := declared ++ (← elabModule nm P paramBs? mt (← procsOfType (some mt) results) vars)
    docDeclared declared
    logDeclared (← getRef) declared

