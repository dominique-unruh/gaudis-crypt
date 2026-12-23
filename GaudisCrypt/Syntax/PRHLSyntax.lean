import GaudisCrypt.Logic.PRHLStmt
import GaudisCrypt.Syntax.HoareSyntax
import GaudisCrypt.FV
import GaudisCrypt.Logic.ECGlobVars

/-!
# Concrete syntax for relational judgments (pRHL)

EasyCrypt's `equiv` judgments, in the two forms of `hoare[ … ]` (`Syntax/HoareSyntax.lean`):

    equiv[ P ==> Q ] { var x : X; … } ~ { var y : Y; … }     -- prhlStmt, about two statements
    equiv[ M₁ (x) ~ M₂ (y) : P ==> Q ]                       -- prhlProc, about two procedures

The conditions are about **two** states, and every read says which: `§x{1}` reads `x` in the
left state, `§x{2}` in the right one (EC's `x{1}`, `x{2}`); `={x, y}` is `§x{1} = §x{2} ∧
§y{1} = §y{2}` (EC's `={x, y}`).  A read without a side (`§x`, `$x`) is an error in a relational
condition.

In the statement form, each side may declare its local variables; a condition sees those of both
sides (a name declared on both sides must have the same type there).  In the procedure form, the
precondition sees each side's parameters and globals, the postcondition each side's result `res`
and globals: `§res{1} = §res{2}`, `§x{1}` for the left parameter `x`.  As for `hoare[ M (x) : … ]`,
the parameter names may be left out when they are recorded.

The sided reads are expanded when the condition is elaborated: `§x{1}` becomes
`@eval _ _ _ (CurrentState.mk σ₁) x`, a read at the left state `σ₁` the condition is a function
of — the read `§x` of a `hoare[ ]` condition, at a given state.  So the reads are what the
unary tactics already handle (`simpReads`, `generalizeReads`).  (No printer yet: a relational
judgment prints as the plain term.)
-/

namespace GaudisCrypt

open Lean

/-- `§x{1}`, `§x{2}`: the value of the program variable `x` in the left or the right state of a
relational condition (`equiv[ … ]`). -/
syntax (name := relEval) "§" noWs term:max noWs "{" num "}" : term

/-- `={x, y}`: `x` and `y` agree on the two sides of a relational condition (EC's `={x, y}`). -/
syntax (name := relEqs) "={" term,* "}" : term

macro_rules
  | `(relEval| §$_:term{$_:num}) =>
      Macro.throwError "a sided read `§x{i}` is only meaningful in a relational condition \
        (`equiv[ … ]`)"

macro_rules
  | `(={ $_,* }) =>
      Macro.throwError "`={…}` is only meaningful in a relational condition (`equiv[ … ]`)"

namespace RelSyntax

/-- The read of the program variable `x` at the state `st`: what `§x` means where `st` is the
current state. -/
def readAt (st : Term) (x : Term) : MacroM Term :=
  `(((@eval _ _ _ (CurrentState.mk $st) $x :)))

/-- Expand the sided reads of a relational condition: `§x{i}` ↦ a read at `states i` — of the
term `param i x` instead if that gives one (the parameters of a procedure judgment) — and
`={x, y}` ↦ the equations.  Unsided reads are rejected. -/
partial def expand (states : Nat → Option Term) (param : Nat → Name → Option Term)
    (stx : Syntax) : MacroM Syntax :=
  stx.replaceM fun s => do
    if s.getKind == ``relEval then
      let x : Term := ⟨s[1]⟩
      let some k := s[3].isNatLit? | Macro.throwErrorAt s "expected a side `{1}` or `{2}`"
      return some (← side k x)
    if s.getKind == ``relEqs then
      let xs := s[1].getSepArgs.map (⟨·⟩ : Syntax → Term)
      if xs.isEmpty then return some (← `(True))
      -- EC's `={glob A, glob B}` with the old `glob`: the globals of `A` and `B` together, one
      -- region (`glob_old A ⊔ glob_old B`; equal on each is weaker for footprints in general),
      -- where the first `glob_old` is.  (The new `glob`'s are just getters: no joining needed.)
      let isGlob (x : Term) : Bool := x.raw.getKind == `GaudisCrypt.ecGlobOld
      let globs := (xs.filter isGlob).map fun x => (⟨x.raw[1]⟩ : Term)
      let xs ← if globs.size ≤ 1 then pure xs else do
        -- each `glob A`'s region, `glob_region A` (`Logic/ECGlob.lean`, not imported here: the
        -- node built by its kind)
        let fps := globs.map fun a => (⟨Syntax.node .none `GaudisCrypt.ecGlobRegion
          #[Syntax.atom .none "glob_region", a.raw]⟩ : Term)
        let F ← fps.pop.foldrM (fun x acc => `($x ⊔ $acc)) fps.back!
        let j : Term ← `(($F).touched_getter)
        let some i := xs.findIdx? isGlob | unreachable!
        pure ((xs.filter (!isGlob ·)).insertIdx! i j)
      let eqs ← xs.mapM fun x => do `($(← side 1 x) = $(← side 2 x))
      return some (← eqs.pop.foldrM (fun e acc => `($e ∧ $acc)) eqs.back!)
    if s.isAntiquot then
      Macro.throwErrorAt s "in a relational condition, a read says which side it is about: \
        `§x{1}` or `§x{2}`"
    match s with
    | `(§$_:term) =>
        Macro.throwErrorAt s "in a relational condition, a read says which side it is about: \
          `§x{1}` or `§x{2}`"
    | _ => return none
where
  side (k : Nat) (x : Term) : MacroM Term := do
    let some st := states k
      | Macro.throwErrorAt x s!"a relational condition has the sides 1 and 2, not {k}"
    if x.raw.isIdent then
      if let some p := param k x.raw.getId.eraseMacroScopes then return ← readAt st p
    readAt st ⟨← expand states param x⟩

/-- The `letI` bindings of the local variables of the two sides: their union, a name declared on
both sides with the same type bound once.  A name declared with one type on the left and another
on the right (as inlining leaves them) is not in the union: it is two variables, returned with
their sides, and a read `§x{i}` means the one of side `i`. -/
def unionBinds (b₁ b₂ : Array (Ident × Term)) :
    MacroM (Array (Ident × Term) × Array (Nat × Ident × Term)) := do
  let same (a b : Ident) : Bool := a.getId.eraseMacroScopes == b.getId.eraseMacroScopes
  let clashes (id : Ident) (ty : Term) (other : Array (Ident × Term)) : Bool :=
    other.any fun (id', ty') => same id id' && !ty'.raw.structEq ty.raw
  let mut bs : Array (Ident × Term) := #[]
  let mut sided : Array (Nat × Ident × Term) := #[]
  for (id, ty) in b₁ do
    if clashes id ty b₂ then sided := sided.push (1, id, ty) else bs := bs.push (id, ty)
  for (id, ty) in b₂ do
    if clashes id ty b₁ then sided := sided.push (2, id, ty)
    else unless bs.any (same id ·.1) do bs := bs.push (id, ty)
  return (bs, sided)

/-- The local variables a `var …;` block declares. -/
def localsOf (locals : Array (Syntax.TSepArray `proc_binder ",")) :
    MacroM (Array (Ident × Term)) := do
  let bs := (← (locals.toList.flatMap (·.getElems.toList)).mapM ProgramSyntax.parseBinder).flatten
  ProgramSyntax.checkDistinct (bs.toArray.map (·.1))
  return bs.toArray

end RelSyntax

/-! ## Statement judgments -/

syntax ppGroup("equiv[ " term " ==> " term " ] " "{")
         (ppIndent(ppLine ppGroup("var " proc_binder,* ";")))*
         gaudi_stmt*
       ppDedent(ppDedent(ppLine)) "}" " ~ " "{"
         (ppIndent(ppLine ppGroup("var " proc_binder,* ";")))*
         gaudi_stmt*
       ppDedent(ppDedent(ppLine)) "}" : term

macro_rules
  | `(equiv[ $pre:term ==> $post:term ] {
        $[var $locals₁:proc_binder,* ;]*
        $stmts₁:gaudi_stmt*
      } ~ {
        $[var $locals₂:proc_binder,* ;]*
        $stmts₂:gaudi_stmt*
      }) => do
    let bs₁ ← RelSyntax.localsOf locals₁
    let bs₂ ← RelSyntax.localsOf locals₂
    let body (bs : Array (Ident × Term)) (stmts : Array (TSyntax `gaudi_stmt)) : MacroM Term := do
      let binds ← bs.mapM fun (id, ty) => ProgramSyntax.varBinding id ty
      ProgramSyntax.wrapLetI binds (← `((GaudiProg[ $stmts* ] : Stmt)))
    let (union, sided) ← RelSyntax.unionBinds bs₁ bs₂
    let binds ← union.mapM fun (id, ty) => ProgramSyntax.varBinding id ty
    -- a name with a type per side: one binding per side, under a fresh name
    let sidedBinds ← sided.mapM fun (k, id, ty) => do
      let (_, lensTy, slot) ← ProgramSyntax.varBinding id ty
      let n := id.getId.eraseMacroScopes
      let idk := mkIdentFrom id (← Macro.addMacroScope (n.appendAfter s!"_{k}"))
      return (k, n, idk, lensTy, slot)
    let param (k : Nat) (n : Name) : Option Term :=
      (sidedBinds.find? fun (k', n', _, _, _) => k' == k && n' == n).map
        fun (_, _, idk, _, _) => ⟨idk.raw⟩
    let cond (p : Term) : MacroM Term := do
      let σ₁ ← `(σ₁)
      let σ₂ ← `(σ₂)
      let states (k : Nat) : Option Term := if k == 1 then some σ₁ else if k == 2 then some σ₂
        else none
      let p' : Term := ⟨← RelSyntax.expand states param p⟩
      ProgramSyntax.wrapLetI (binds ++ sidedBinds.map fun (_, _, idk, lensTy, slot) =>
          (idk, lensTy, slot))
        (← `(fun ($σ₁ : ProgramState) ($σ₂ : ProgramState) => ($p' : Prop)))
    `(prhlStmt $(← cond pre) $(← body bs₁ stmts₁) $(← body bs₂ stmts₂) $(← cond post))

/-! ## Procedure judgments -/

syntax ppGroup("equiv[ " term:max (" (" ident,* ")")? " ~ " term:max (" (" ident,* ")")?
  " : " term " ==> " term " ]") : term

open Elab Term Meta in
elab_rules : term <= expectedType?
  | `(equiv[ $M₁:term $[( $written₁:ident,* )]? ~ $M₂:term $[( $written₂:ident,* )]? :
        $pre:term ==> $post:term ]) => do
    let side (M : Term) (written : Option (Array Ident)) :
        TermElabM (Term × Lean.Expr × Array Name × Term × Term) := do
      let (procExpr, procTerm, sig) ← procedureOf M
      let params ← whnf (mkApp (mkConst ``ProcedureSignature.params) sig)
      let some tys ← ModuleDecl.listLit? params
        | throwErrorAt M m!"the parameter list of this procedure's signature is not a list \
            literal:{indentExpr params}"
      let names ← paramNamesOf M written procExpr tys.length
      let paramTy ← exprToSyntax (← whnf (mkApp (mkConst ``ProcedureSignature.ParamType) sig))
      let retTy ← exprToSyntax (← whnf (mkApp (mkConst ``ProcedureSignature.ret) sig))
      return (procTerm, sig, names, paramTy, retTy)
    let (procTerm₁, sig₁, names₁, paramTy₁, retTy₁) ← side M₁ (written₁.map (·.getElems))
    let (procTerm₂, sig₂, names₂, paramTy₂, retTy₂) ← side M₂ (written₂.map (·.getElems))
    let args₁ := mkIdent `args₁
    let args₂ := mkIdent `args₂
    let g₁ := mkIdent `σ₁
    let g₂ := mkIdent `σ₂
    let pack (g : Ident) : TermElabM Term := `((⟨$g, VariableAssignment.init⟩ : ProgramState))
    let states₁ ← pack g₁
    let states₂ ← pack g₂
    let states (k : Nat) : Option Term :=
      if k == 1 then some states₁ else if k == 2 then some states₂ else none
    -- each side's parameters, bound to fresh names (the two sides may share them)
    let paramBinds (k : Nat) (names : Array Name) (args : Ident) :
        TermElabM (Array (Name × Ident × Term)) := do
      let n := names.size
      let mut bs := #[(`params, ← `(Getter.mk fun _ => $args))]
      for i in [0:n] do
        let slot ← liftMacroM (ProgramSyntax.mkChain (ProgramSyntax.navSteps i n))
        bs := bs.push (names[i]!, ← `(Getter.mk fun _ => ($slot).get $args))
      bs.mapM fun (nm, val) => do
        let id := mkIdent (← MonadQuotation.addMacroScope (nm.appendAfter s!"_{k}"))
        return (nm, id, val)
    let bs₁ ← paramBinds 1 names₁ args₁
    let bs₂ ← paramBinds 2 names₂ args₂
    let lookup (bs₁ bs₂ : Array (Name × Ident × Term)) (k : Nat) (n : Name) : Option Term :=
      let bs := if k == 1 then bs₁ else bs₂
      -- EC's `arg`: all the parameters (`params`), unless a parameter is named `arg`
      let n := if n == `arg && !bs.any (·.1 == `arg) then `params else n
      (bs.find? (·.1 == n)).map fun (_, id, _) => (id : Term)
    let wrap (bs : Array (Name × Ident × Term)) (body : Term) : TermElabM Term :=
      bs.foldrM (fun (_, id, val) acc => `(let $id:ident : Getter _ ProgramState := $val; $acc))
        body
    let preBody : Term := ⟨← liftMacroM (RelSyntax.expand states (lookup bs₁ bs₂) pre)⟩
    let preTerm ← `(fun ($args₁ : $paramTy₁) ($g₁ : VariableAssignment) ($args₂ : $paramTy₂)
        ($g₂ : VariableAssignment) => $(← wrap (bs₁ ++ bs₂) (← `(($preBody : Prop)))))
    let r₁ := mkIdent `r₁
    let r₂ := mkIdent `r₂
    let res₁ := #[(`res, mkIdent (← MonadQuotation.addMacroScope `res_1),
      ← `(Getter.mk fun _ => $r₁))]
    let res₂ := #[(`res, mkIdent (← MonadQuotation.addMacroScope `res_2),
      ← `(Getter.mk fun _ => $r₂))]
    let postBody : Term := ⟨← liftMacroM (RelSyntax.expand states (lookup res₁ res₂) post)⟩
    let postTerm ← `(fun ($r₁ : $retTy₁) ($g₁ : VariableAssignment) ($r₂ : $retTy₂)
        ($g₂ : VariableAssignment) => $(← wrap (res₁ ++ res₂) (← `(($postBody : Prop)))))
    elabTerm (← `(prhlProc (sig₁ := $(← exprToSyntax sig₁)) (sig₂ := $(← exprToSyntax sig₂))
      $preTerm $procTerm₁ $procTerm₂ $postTerm)) expectedType?

/-! ## Printing

`prhlStmt A c₁ c₂ B` prints as `equiv[ P ==> Q ] { … } ~ { … }` when both statements print as
statements and both conditions are functions of the two states that only *read* them: a read
`§x` at the left state (`eval` at `CurrentState.mk σ₁`, `x.get σ₁`, `g.get σ₁.globals` for a
global `g`) prints as `§x{1}`, at the right state as `§x{2}`.  Otherwise the judgment prints as
the plain term.  The reads are first replaced by `relRead σ i x` (the read, carrying its side),
which the unexpander prints as `§x{i}`; the variables are recovered over the two statements and
the two conditions together, each declared on the side whose statement uses it (the left one if
only the conditions do). -/

universe u v in
/-- The read of `x` at the state `σ` of side `i` of a relational condition — `§x{i}`.  Only the
printer builds it; it is the read `Evaluatable.eval σ x`. -/
def relRead {X : Type u} {T : Type v} [Evaluatable X T] (σ : ProgramState) (_i : Nat) (x : X) :
    T :=
  Evaluatable.eval σ x

section Printing
open PrettyPrinter Delaborator SubExpr ProgramSyntax Meta

@[app_unexpander relRead]
def unexpandRelRead : Unexpander
  | `($_ $_ $i $x) =>
      return Syntax.node .none ``relEval
        #[Syntax.atom .none "§", x, Syntax.atom .none "{", i, Syntax.atom .none "}"]
  | _ => throw ()

/-- The getter of the globals of the module `A` — `glob_old A`.  Only the printer builds it. -/
noncomputable def relGlob {M : Type 1} [IsModule M] (A : M) :=
  (FVP.fvP A).touched_getter

@[app_unexpander relGlob]
def unexpandRelGlob : Unexpander
  | `($_ $A) =>
    return Syntax.node .none `GaudisCrypt.ecGlobOld #[Syntax.atom .none "glob_old ", A]
  | _ => throw ()

/-- `(FVP.fvP A).touched_getter` ↦ `relGlob A` (it prints as `glob_old A`) — where that is what
`glob_old A` stands for: not for a concrete module with variables of its own, whose `glob` is those
(`Logic/ECGlob.lean`). -/
private def markGlob (x : Lean.Expr) : MetaM Lean.Expr := do
  unless x.isAppOfArity ``Footprint.touched_getter 2 && x.appArg!.isAppOfArity ``FVP.fvP 3 do
    return x
  let A := x.appArg!.appArg!
  if let some c := A.getAppFn.constName? then
    unless (ECGlob.moduleVars (← getEnv) c).isEmpty do return x
  try
    let g ← mkAppOptM ``relGlob #[none, none, some A]
    if ← isDefEq g x then return g else return x
  catch _ => return x

/-- `={x}` for `§x{1} = §x{2}`, and `={x, y}` for the conjunction of `={x}` and `={y}`: what
the parser reads `={x, y}` as (the equations, joined to the right).  Two `glob_old`s are not put
in one `={…}`: `={glob_old A, glob_old B}` is read as one equation, on the two regions joined.  On
the syntax of a printed condition, before it is parenthesized. -/
partial def sugarRelEqs : Syntax → Syntax
  | .node i k args =>
    let args := args.map sugarRelEqs
    let s := Syntax.node i k args
    let read? (t : Syntax) : Option (Syntax × Nat) :=
      if t.getKind == ``relEval then t[3].isNatLit?.map (t[1], ·) else none
    let eqs? (t : Syntax) : Option (Array Syntax) :=
      if t.getKind == ``relEqs then some t[1].getSepArgs else none
    let mkEqs (xs : Array Syntax) : Syntax :=
      Syntax.node .none ``relEqs #[Syntax.atom .none "={",
        Syntax.node .none nullKind (Syntax.mkSep xs (Syntax.atom .none ",")).getArgs,
        Syntax.atom .none "}"]
    if k == ``«term_=_» && args.size == 3 then
      match read? args[0]!, read? args[2]! with
      | some (x, 1), some (y, 2) => if x.structEq y then mkEqs #[x] else s
      | _, _ => s
    else if k == ``«term_∧_» && args.size == 3 then
      match eqs? args[0]!, eqs? args[2]! with
      | some xs, some ys =>
        if ((xs ++ ys).filter (·.getKind == `GaudisCrypt.ecGlobOld)).size ≤ 1 then mkEqs (xs ++ ys)
        else s
      | _, _ => s
    else s
  | s => s

/-- `s.globals`, as a projection function or a primitive projection, ↦ `s`. -/
private def globalsOf? (e : Lean.Expr) : Option Lean.Expr :=
  if e.isAppOfArity ``ProgramState.globals 1 then some e.appArg!
  else match e with
    | .proj ``ProgramState 0 s => some s
    | _ => none

/-- Replace the reads of the state `σ` in `e` by `relRead σ i x`: `eval` at `CurrentState.mk σ`,
`x.get σ`, `g.get σ.globals` for a global `g`, and `σ.globals` itself (`§allGlobals`). -/
def markReads (σ : Lean.Expr) (i : Nat) (e : Lean.Expr) : MetaM Lean.Expr := do
  let mk (x : Lean.Expr) : MetaM (Option Lean.Expr) := do
    try some <$> mkAppOptM ``relRead #[none, none, none, some σ, some (mkNatLit i),
      some (← markGlob x)]
    catch _ => pure none
  Meta.transform e
    (pre := fun e => do
      if e.isAppOfArity ``eval 5 then
        let cs := e.getArg! 3
        if cs.isAppOfArity ``CurrentState.mk 1 && cs.appArg! == σ then
          if let some r ← mk (e.getArg! 4) then return .done r
        return .continue
      -- a region's getter read at the globals: `F.touched_getter.get σ.globals` (EC's
      -- `glob_old A`), or `(Module.glob A).get σ.globals` (EC's `glob A`)
      if e.isAppOfArity ``Getter.get 4 && ((e.getArg! 2).isAppOf ``Footprint.touched_getter ||
            (e.getArg! 2).isAppOf ``Module.glob) &&
          globalsOf? (e.getArg! 3) == some σ then
        if let some r ← mk (e.getArg! 2) then
          if ← isDefEq r e then return .done r
        return .continue
      let some (l, s) := ProgramSyntax.lensGet? e | return .continue
      unless s == σ || globalsOf? s == some σ do return .continue
      let some r ← mk l | return .continue
      if ← isDefEq r e then return .done r else return .continue)
    (post := fun e => do
      unless globalsOf? e == some σ do return .continue
      let some r ← mk (mkConst ``allGlobals) | return .continue
      return .done r)

/-- A relational condition `fun σ₁ σ₂ => P` with its reads marked (`markReads`). -/
def markCond (c : Lean.Expr) : MetaM Lean.Expr := do
  let .lam n₁ t₁ (.lam n₂ t₂ b bi₂) bi₁ := c | failure
  guard (t₁.isConstOf ``ProgramState && t₂.isConstOf ``ProgramState)
  withLocalDecl n₁ bi₁ t₁ fun s₁ => withLocalDecl n₂ bi₂ t₂ fun s₂ => do
    let b ← markReads s₂ 2 (← markReads s₁ 1 (b.instantiateRev #[s₁, s₂]))
    mkLambdaFVars #[s₁, s₂] b

/-- What a marked relational condition reads at side `i`: the variables of its
`relRead … i x`. -/
partial def sideReads (i : Nat) (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  if e.isAppOfArity ``relRead 6 then
    if e.getArg! 4 == mkNatLit i then acc.push (e.getArg! 5) else acc
  else match e with
    | .app f a => sideReads i a (sideReads i f acc)
    | .lam _ t b _ | .forallE _ t b _ => sideReads i b (sideReads i t acc)
    | .letE _ t v b _ => sideReads i b (sideReads i v (sideReads i t acc))
    | .mdata _ b | .proj _ _ b => sideReads i b acc
    | _ => acc

/-- The terms of a relational judgment `prhlStmt A c₁ c₂ B` by side, for
`ProgramSyntax.frameVarsSided`: all of them, then each side's program with what the conditions
read on that side. -/
def relSideParts (ty : Lean.Expr) :
    MetaM (Array Lean.Expr × Array Lean.Expr × Array Lean.Expr) := do
  let args := ty.getAppArgs
  let mark (c : Lean.Expr) : MetaM Lean.Expr := do
    try markCond c catch _ => pure c
  let conds ← #[args[0]!, args[3]!].mapM mark
  return (args,
    #[args[1]!] ++ sideReads 1 conds[0]! ++ sideReads 1 conds[1]!,
    #[args[2]!] ++ sideReads 2 conds[0]! ++ sideReads 2 conds[1]!)

/-- Do the states (loose bound variables `0` and `1` of `e`) occur other than as the state of a
`relRead`? -/
private partial def statesEscape (e : Lean.Expr) (d : Nat := 0) : Bool :=
  if e.isAppOfArity ``relRead 6 then statesEscape (e.getArg! 5) d
  else match e with
    | .bvar j => j == d || j == d + 1
    | .app f a => statesEscape f d || statesEscape a d
    | .lam _ t b _ | .forallE _ t b _ => statesEscape t d || statesEscape b (d + 1)
    | .letE _ t v b _ => statesEscape t d || statesEscape v d || statesEscape b (d + 1)
    | .mdata _ b | .proj _ _ b => statesEscape b d
    | _ => false

/-- Print a marked relational condition `fun σ₁ σ₂ => P` as `P`. -/
def delabRelCond : DelabM Term := do
  let .lam _ _ (.lam _ _ b _) _ := ← getExpr | failure
  guard !(statesEscape b)
  return ⟨sugarRelEqs (← withBindingBody `σ₁ <| withBindingBody `σ₂ delab)⟩

/-- Print a relational judgment as `equiv[ P ==> Q ] { … } ~ { … }`. -/
@[delab app.GaudisCrypt.prhlStmt]
private def delabPrhlStmt : Delab := do
  guardSurfaceSyntax
  let e ← getExpr
  guard (e.getAppNumArgs == 4)
  let pre ← markCond (e.getArg! 0)
  let post ← markCond (e.getArg! 3)
  let parts := #[pre, e.getArg! 1, e.getArg! 2, post]
  -- (a name with one type on the left and another on the right: a variable per side)
  let (all, sided) ← frameVarsSided parts
    (#[e.getArg! 1] ++ sideReads 1 pre ++ sideReads 1 post)
    (#[e.getArg! 2] ++ sideReads 2 pre ++ sideReads 2 post)
  let common := all.filter (·.printable)
  let sidedAt (k : Nat) : Array FrameVar :=
    (sided.filter fun (k', v) => k' == k && v.printable).map (·.2)
  let vars := common ++ sidedAt 1 ++ sidedAt 2
  let occursIn (v : FrameVar) (s : Lean.Expr) : Bool :=
    v.slots.any fun t => (s.find? (· == t)).isSome
  let vars₂ := common.filter (occursIn · (e.getArg! 2)) ++ sidedAt 2
  let vars₁ := (common.filter fun v => occursIn v (e.getArg! 1) || !occursIn v (e.getArg! 2))
    ++ sidedAt 1
  withVarLocals vars.toList parts fun es => do
    let stmts₁ ← withExpr es[1]! (delabGaudiStmts #[])
    let stmts₂ ← withExpr es[2]! (delabGaudiStmts #[])
    -- the conditions do not see the statements' spine binders
    guard ((spineLetNames stmts₁).isEmpty && (spineLetNames stmts₂).isEmpty)
    let p ← withExpr es[0]! delabRelCond
    let q ← withExpr es[3]! delabRelCond
    let lines (vs : Array FrameVar) : DelabM (Array (Syntax.TSepArray `proc_binder ",")) := do
      let bs ← vs.mapM varBinder
      return if bs.isEmpty then #[] else #[bs]
    let l₁ ← lines vars₁
    let l₂ ← lines vars₂
    `(equiv[ $p ==> $q ] {
        $[var $l₁:proc_binder,* ;]*
        $stmts₁:gaudi_stmt* } ~ {
        $[var $l₂:proc_binder,* ;]*
        $stmts₂:gaudi_stmt* })

/-! ### The procedure form

`prhlProc A p₁ p₂ B` prints as `equiv[ M₁ (x) ~ M₂ (y) : P ==> Q ]` when both conditions have the
shape the elaborator builds: `fun args₁ σ₁ args₂ σ₂ => let x_1 := …; …; P`, one `Getter.mk`
`let` per parameter of each side (named `x_1`/`x_2`, `res_1`/`res_2` in the postcondition), and
the reads at `⟨σᵢ, VariableAssignment.init⟩`.  The two sides' getters of a name print as the one
variable `x`, the side in the read (`§x{1}`). -/

/-- The `let`s of a procedure-judgment condition, peeled: each one's base name, side and type,
and the body under them. -/
private partial def peelSidedLets (e : Lean.Expr) (acc : Array (Name × Nat × Lean.Expr)) :
    Option (Array (Name × Nat × Lean.Expr) × Lean.Expr) :=
  match e with
  | .letE nm ty v b _ => do
      guard (v.isAppOf ``Getter.mk)
      let .str p s := nm.eraseMacroScopes | none
      let k ← if s.endsWith "_1" then some 1 else if s.endsWith "_2" then some 2 else none
      peelSidedLets b (acc.push (.str p (s.dropEnd 2).toString, k, ty))
  | b => some (acc, b)

/-- Replace the reads at `⟨gᵢ, VariableAssignment.init⟩` in `e` by `relRead … i x`. -/
private def markPackedReads (g₁ g₂ : Lean.Expr) (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (pre := fun e => do
    unless e.isAppOfArity ``eval 5 do return .continue
    let cs := e.getArg! 3
    unless cs.isAppOfArity ``CurrentState.mk 1 do return .continue
    let st := cs.appArg!
    unless st.isAppOfArity ``ProgramState.mk 2 &&
        (st.getArg! 1).isConstOf ``VariableAssignment.init do return .continue
    let i ← if st.getArg! 0 == g₁ then pure 1 else if st.getArg! 0 == g₂ then pure 2
      else return .continue
    let r ← mkAppOptM ``relRead #[e.getArg! 0, e.getArg! 1, e.getArg! 2, some st,
      some (mkNatLit i), e.getArg! 4]
    return .done r)

/-- Does one of `fvs` occur in `e` other than as the state of a `relRead`? -/
private partial def fvarsEscape (fvs : Array Lean.Expr) (e : Lean.Expr) : Bool :=
  if e.isAppOfArity ``relRead 6 then fvarsEscape fvs (e.getArg! 5)
  else match e with
    | .fvar _ => fvs.contains e
    | .app f a => fvarsEscape fvs f || fvarsEscape fvs a
    | .lam _ t b _ | .forallE _ t b _ => fvarsEscape fvs t || fvarsEscape fvs b
    | .letE _ t v b _ => fvarsEscape fvs t || fvarsEscape fvs v || fvarsEscape fvs b
    | .mdata _ b | .proj _ _ b => fvarsEscape fvs b
    | _ => false

/-- Bind one local per name of `vs` (the first type given for it), for printing. -/
private partial def withPrintVars {α} (vs : List (Name × Lean.Expr))
    (acc : Array (Name × Lean.Expr)) (k : Array (Name × Lean.Expr) → DelabM α) : DelabM α :=
  match vs with
  | [] => k acc
  | (n, ty) :: rest =>
      if acc.any (·.1 == n) then withPrintVars rest acc k
      else withLocalDecl n .default ty fun fv => withPrintVars rest (acc.push (n, fv)) k

/-- A condition of a procedure judgment: the names its `let`s bind (with their sides), and the
condition printed with sided reads. -/
private def delabProcRelCond (e : Lean.Expr) : DelabM (Array (Name × Nat) × Term) := do
  let .lam n₁ t₁ (.lam n₂ t₂ (.lam n₃ t₃ (.lam n₄ t₄ body _) _) _) _ := e | failure
  let some (lets, inner) := peelSidedLets body #[] | failure
  guard !(lets.any fun (_, _, ty) => ty.hasLooseBVars)
  -- one type per name (but `params`, each side's tuple of parameters: its type differs when
  -- the two procedures do not take the same parameters; then it must not be read by name)
  for (n, _, ty) in lets do
    for (n', _, ty') in lets do
      if n == n' && n != `params then guard (← isDefEq ty ty')
  for k in [0:lets.size] do
    let (n, _, ty) := lets[k]!
    if n == `params then
      for (n', _, ty') in lets do
        if n' == `params && !(← isDefEq ty ty') then
          guard !(inner.hasLooseBVar (lets.size - 1 - k))
  withLocalDecl n₁ .default t₁ fun a₁ => withLocalDecl n₂ .default t₂ fun g₁ =>
  withLocalDecl n₃ .default t₃ fun a₂ => withLocalDecl n₄ .default t₄ fun g₂ =>
  withPrintVars (lets.toList.map fun (n, _, ty) => (n, ty)) #[] fun pvs => do
    let letVals := lets.map fun (n, _, _) => ((pvs.find? (·.1 == n)).map (·.2)).getD default
    let b := inner.instantiateRev (#[a₁, g₁, a₂, g₂] ++ letVals)
    let b ← markPackedReads g₁ g₂ b
    guard !(fvarsEscape #[a₁, g₁, a₂, g₂] b)
    return (lets.map fun (n, k, _) => (n, k), ⟨sugarRelEqs (← withExpr b delab)⟩)

/-- Print a procedure judgment as `equiv[ M₁ (x) ~ M₂ (y) : P ==> Q ]`. -/
@[delab app.GaudisCrypt.prhlProc]
private def delabPrhlProc : Delab := do
  guardSurfaceSyntax
  let e ← getExpr
  guard (e.getAppNumArgs == 6)
  let (preLets, pre) ← delabProcRelCond (e.getArg! 2)
  let (postLets, post) ← delabProcRelCond (e.getArg! 5)
  guard (postLets == #[(`res, 1), (`res, 2)])
  let names (k : Nat) := (preLets.filter (·.2 == k)).map (·.1)
  let (ns₁, ns₂) := (names 1, names 2)
  guard (ns₁[0]? == some `params && ns₂[0]? == some `params)
  let ids (ns : Array Name) : Option (Syntax.TSepArray `ident ",") :=
    if ns.size ≤ 1 then none else some (.ofElems ((ns.extract 1 ns.size).map mkIdent))
  let callee (i : Nat) : DelabM Term := withNaryArg i do
    if (procModule? (← getExpr)).isSome then withNaryArg 1 delab else delab
  let c₁ ← callee 3
  let c₂ ← callee 4
  let (o₁, o₂) := (ids ns₁, ids ns₂)
  `(equiv[ $c₁:term $[( $o₁,* )]? ~ $c₂:term $[( $o₂,* )]? : $pre ==> $post ])

end Printing

end GaudisCrypt
