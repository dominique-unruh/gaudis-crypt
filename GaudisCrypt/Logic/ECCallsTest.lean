import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.ECClose
import GaudisCrypt.Logic.ECProc
import GaudisCrypt.Logic.ECInline
import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Logic.ECSp
import GaudisCrypt.Logic.ECCallAbstract
import GaudisCrypt.Logic.ECCallEquiv
import GaudisCrypt.Logic.ECCallUpto
import GaudisCrypt.Logic.ECConseq
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.ECModuleBinders
import GaudisCrypt.Logic.FootprintUpper
import GaudisCrypt.Logic.PrTactics
import GaudisCrypt.Logic.ByPr
import GaudisCrypt.Logic.CallSpec
import GaudisCrypt.Syntax.PrSyntax
import GaudisCrypt.Syntax.Syntax

/-!
# Golden tests of `proc`, `inline`, `call` and `sim`

Each test pins the goals a rule leaves on small modules: a concrete oracle (two spellings of it),
a game calling an abstract adversary with the oracle, and a declared adversary (see
`Logic/ECAutoTest.lean` for the format; `scripts/update_golden.py` refreshes the expected text).
-/

namespace GaudisCrypt.ECCallsTest

open GaudisCrypt

global_var cCount : ℤ
global_var cFlag : Bool

moduletype Orc {
  proc get (x : ℤ) -> ℤ;
}

/-- An adversary with oracle access. -/
abbrev ADV := Orc →ₘ procmod () → ℤ

module Inc : Orc {
  proc get (x : ℤ) : ℤ {
    cCount <- $cCount + 1;
    return $x + $cCount
  };
}

module Inc2 : Orc {
  proc get (x : ℤ) : ℤ {
    var y : ℤ;
    y <- $x;
    cCount <- $cCount + 1;
    return $cCount + $y
  };
}

module Game using (O : Orc, A : ADV) {
  proc main () : ℤ {
    var r : ℤ;
    cFlag <- true;
    r <- call A(O).run ();
    return $r
  };
}

module Twice using (O : Orc) {
  proc main (x : ℤ) : ℤ {
    var r : ℤ;
    r <- call O.get ($x);
    r <- call O.get ($r);
    return $r
  };
}

/-- The two oracles agree. -/
theorem Inc_Inc2 : equiv[ Inc.get ~ Inc2.get : ={arg, cCount} ==> ={res, cCount} ] := by
  equiv_proc; equiv_auto
  rintro _ _ _ _ ⟨rfl, rfl⟩
  exact ⟨by ring, rfl⟩

/-! ## `proc`, `inline` -/

-- `proc` on concrete procedures: the bodies, the parameters as variables
/--
trace: R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==> R §r{1} §r{2} ] {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
      r <- call Inc.get.procedure (§r);
} ~ {
      var x : ℤ, r : ℤ;
      r <- call Inc2.get.procedure (§x);
      r <- call Inc2.get.procedure (§r);
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc2).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  trace_state
  sorry

-- `inline*`: the callees' code, their locals named per side
/--
trace: R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==> R §r{1} §r{2} ] {
      var x : ℤ, x0 : ℤ, r : ℤ, x1 : ℤ;
      reset_vars {"x0"} ∪ stringsStartingWith "@@." \ {"@@.x"};
      x0 <- §x;
      cCount <- §cCount + 1;
      r <- §x0 + §cCount;
      reset_vars {"x1"} ∪ stringsStartingWith "@." \ {"@.x"};
      x1 <- §r;
      cCount <- §cCount + 1;
      r <- §x1 + §cCount;
} ~ {
      var x : ℤ, x0 : ℤ, r : ℤ, x1 : ℤ, y : ℤ, y0 : ℤ;
      reset_vars {"x0", "y"} ∪ stringsStartingWith "@@." \ {"@@.x", "@@.y"};
      x0 <- §x;
      y <- §x0;
      cCount <- §cCount + 1;
      r <- §cCount + §y;
      reset_vars {"x1", "y0"} ∪ stringsStartingWith "@." \ {"@.x", "@.y"};
      x1 <- §r;
      y0 <- §x1;
      cCount <- §cCount + 1;
      r <- §cCount + §y0;
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc2).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc; stmt_inline*
  trace_state
  sorry

/-! ## `call` on concrete callees -/

-- `call (_ : P ==> Q)`: the callees' judgment, then the code before
/--
trace: case callee
R : ℤ → ℤ → Prop
⊢ equiv[ Inc.get (x) ~ Inc2.get (x) : ={params, cCount} ==> ={res, cCount} ]

R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==>
      ={r, cCount} ∧
        ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
          r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂ → R r₁ r₂ ]
      {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
} ~ {
      var x : ℤ, r : ℤ;
      r <- call Inc2.get.procedure (§x);
}
---
warning: declaration uses `sorry`
---
warning: The following tactic starts with 2 goals and ends with 2 goals, 2 of which are not operated on.
  trace_state
Please focus on the current goal, for instance using `·` (typed as "\.").

Note: This linter can be disabled with `set_option linter.style.multiGoal false`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc2).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call (_ : ={arg, cCount} ==> ={res, cCount})
  trace_state
  all_goals sorry

-- `call H`, `H` a judgment about the callees
/--
trace: R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==>
      ={r, cCount} ∧
        ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
          r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂ → R r₁ r₂ ]
      {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
} ~ {
      var x : ℤ, r : ℤ;
      r <- call Inc2.get.procedure (§x);
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc2).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  -- (`Twice` calls `Orc.get Inc`, `Inc_Inc2` is about `Inc.get`: the record's field, by `mk_simp`)
  simp only [Inc, Inc2, Orc.get.mk_simp]
  equiv_call Inc_Inc2
  trace_state
  all_goals sorry

-- `call H`, `H` a judgment about procedure aliases of the callees (`proc get = O.get;`, EC's
-- `call (RO_LRO_D (D2(D)))`): the aliases are rewritten to their callees first.  A module without
-- a module type (`Fw(Inc).get` is `Fw.ModuleType.get` of it applied), and one with a type
-- (`FwT(Inc).get` is `Orc.get` of it applied)
module Fw using (O : Orc) {
  proc get = O.get;
}

module FwT using (O : Orc) : Orc {
  proc get = O.get;
}

theorem Fw_Inc_Inc2 : equiv[ Fw(Inc).get ~ Fw(Inc2).get : ={arg, cCount} ==> ={res, cCount} ] := by
  simp only [Fw.apply_simp, Fw.ModuleType.get.mk_simp, Fw.get.apply_simp, Inc, Inc2,
    Orc.get.mk_simp]
  exact Inc_Inc2

theorem FwT_Inc_Inc2 :
    equiv[ FwT(Inc).get ~ FwT(Inc2).get : ={arg, cCount} ==> ={res, cCount} ] := by
  simp only [FwT.apply_simp, Orc.get.mk_simp, FwT.get.apply_simp, Inc, Inc2]
  exact Inc_Inc2

/--
trace: R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==>
      ={r, cCount} ∧
        ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
          r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂ → R r₁ r₂ ]
      {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
} ~ {
      var x : ℤ, r : ℤ;
      r <- call Inc2.get.procedure (§x);
}
---
trace: R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==>
      ={x, cCount} ∧
        ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
          r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂ →
            (r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂) ∧
              ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
                r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂ → R r₁ r₂ ]
      {
      var x : ℤ;
      skip;
} ~
    {
      skip;
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc2).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call Fw_Inc_Inc2
  trace_state
  equiv_call FwT_Inc_Inc2
  trace_state
  all_goals sorry

-- `call H` where the program calls the alias as `H` names it (EC's `proc; call (RO_LRO_D Dist _)`,
-- no `inline*` before): the judgment as written fits
#guard_msgs(drop warning) in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(FwT(Inc)).main ~ Twice(FwT(Inc2)).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call FwT_Inc_Inc2
  equiv_call FwT_Inc_Inc2
  all_goals sorry

-- `proc` and a call of a procedure alias: the call is one of the aliased procedure (EC's alias
-- is that procedure), so `FwT(O).get` reads `O.get` and the two sides are the same code (since
-- 2026-12-05 after `proc` itself; before, after `inline*`)
/--
trace: O : Orc
⊢ equiv[ ={x, glob O} ==> ={r, glob O} ] {
      var x : ℤ, r : ℤ;
      r <- call O.get.procedure (§x);
      r <- call O.get.procedure (§r);
} ~ {
      var x : ℤ, r : ℤ;
      r <- call O.get.procedure (§x);
      r <- call O.get.procedure (§r);
}
-/
#guard_msgs in
example (O : Orc) :
    equiv[ Twice(FwT(O)).main ~ Twice(O).main : ={arg, glob O} ==> ={res, glob O} ] := by
  equiv_proc
  trace_state
  sim

-- … and a concrete aliased procedure is then inlined as well
example : equiv[ Twice(FwT(Inc)).main ~ Twice(Inc).main : ={arg, cCount} ==> ={res, cCount} ] := by
  equiv_proc; stmt_inline*; sim

-- `call (_ : ={x})` on the same callee on both sides, no footprint stated for it: the one read
-- off its code (`fp_le`), and EC's frame (what the callee does not write is kept)
/--
trace: R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==>
      ={r, cCount.footprint.touched_getter} ∧
        ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
          r₁ = r₂ ∧ cCount.footprint.touched_getter.get g₁ = cCount.footprint.touched_getter.get g₂ → R r₁ r₂ ]
      {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
} ~ {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call (_ : ={cCount})
  trace_state
  all_goals sorry

/-- `Inc` touches `cCount` only (EC reads it off the code). -/
@[fp_bound] theorem fvP_Inc : FVP.fvP Inc ≤ cCount.footprint := by fp_module cCount

-- the same with the callee's footprint known
/--
trace: R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==>
      ={r, cCount.footprint.touched_getter} ∧
        ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
          r₁ = r₂ ∧ cCount.footprint.touched_getter.get g₁ = cCount.footprint.touched_getter.get g₂ → R r₁ r₂ ]
      {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
} ~ {
      var x : ℤ, r : ℤ;
      r <- call Inc.get.procedure (§x);
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call (_ : ={cCount})
  trace_state
  all_goals sorry

-- `call` alone on the same callee
/--
trace: case hpre
R : ℤ → ℤ → Prop
⊢ equiv[ ={x, cCount} ==> ={localVarLens "r" ℤ} ∧ ={allGlobals} ∧ ∀ (r : ℤ) (g : VariableAssignment), R r r ] {
      var x : ℤ;
      (localVarLens "r" ℤ) <- call Inc.get.procedure (§x);
} ~ {
      var x : ℤ;
      (localVarLens "r" ℤ) <- call Inc.get.procedure (§x);
}
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Twice(Inc).main ~ Twice(Inc).main : ={arg, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call
  trace_state
  all_goals sorry

/-! ## `call` on a declared adversary -/

section

declare module A <: ADV {-cCount, -cFlag}

-- `call (_ : ={glob A, x})`: the oracles' judgments, EC's `={arg, x} ==> ={res, x}` (without
-- `={glob A}`: their writes keep it), then the code before
/--
trace: case oracle
A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R : ℤ → ℤ → Prop
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ cCount.get g₁ = cCount.get g₂) Inc.get.procedure Inc2.get.procedure
    fun r₁ g₁ r₂ g₂ ↦ r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂

case pre
A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R : ℤ → ℤ → Prop
⊢ prhlStmt
    (fun σ₁ σ₂ ↦ (glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals)
    (GaudiProg[
        cFlag <- true;
  ])
    (GaudiProg[
        cFlag <- true;
  ])
    fun σ₁ σ₂ ↦
    ((glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals) ∧
      ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
        r₁ = r₂ ∧ (glob A).get g₁ = (glob A).get g₂ ∧ cCount.get g₁ = cCount.get g₂ →
          R ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₁ (ProgramState.globalL.set g₁ σ₁)))
            ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₂ (ProgramState.globalL.set g₂ σ₂)))
---
warning: declaration uses `sorry`
---
warning: The following tactic starts with 2 goals and ends with 2 goals, 2 of which are not operated on.
  trace_state
Please focus on the current goal, for instance using `·` (typed as "\.").

Note: This linter can be disabled with `set_option linter.style.multiGoal false`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Game(Inc, A).main ~ Game(Inc2, A).main : ={glob A, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call (_ : ={glob A, cCount})
  trace_state
  all_goals sorry

-- `call (_ : ={glob A} ∧ I)`: the oracles keep the invariant
/--
trace: case oracle
A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R : ℤ → ℤ → Prop
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ (glob A).get g₁ = (glob A).get g₂ ∧ cCount.get g₁ = cCount.get g₂)
    Inc.get.procedure Inc2.get.procedure fun r₁ g₁ r₂ g₂ ↦
    r₁ = r₂ ∧ (glob A).get g₁ = (glob A).get g₂ ∧ cCount.get g₁ = cCount.get g₂

case pre
A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R : ℤ → ℤ → Prop
⊢ prhlStmt
    (fun σ₁ σ₂ ↦ (glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals)
    (GaudiProg[
        cFlag <- true;
  ])
    (GaudiProg[
        cFlag <- true;
  ])
    fun σ₁ σ₂ ↦
    ((glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals) ∧
      ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
        r₁ = r₂ ∧ (glob A).get g₁ = (glob A).get g₂ ∧ cCount.get g₁ = cCount.get g₂ →
          R ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₁ (ProgramState.globalL.set g₁ σ₁)))
            ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₂ (ProgramState.globalL.set g₂ σ₂)))
---
warning: declaration uses `sorry`
---
warning: The following tactic starts with 2 goals and ends with 2 goals, 2 of which are not operated on.
  trace_state
Please focus on the current goal, for instance using `·` (typed as "\.").

Note: This linter can be disabled with `set_option linter.style.multiGoal false`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Game(Inc, A).main ~ Game(Inc2, A).main : ={glob A, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call (_ : ={glob A} ∧ §cCount{1} = §cCount{2})
  trace_state
  all_goals sorry

-- `call (_ : ={glob M})`, every item a `glob`: a concrete module's `glob` is its variables,
-- `glob A` is kept without being named, the oracles' goals are EC's `={arg, x} ==> ={res, x}`
/--
trace: case oracle
A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R : ℤ → ℤ → Prop
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ cCount.get g₁ = cCount.get g₂) Inc.get.procedure Inc2.get.procedure
    fun r₁ g₁ r₂ g₂ ↦ r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂

case pre
A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R : ℤ → ℤ → Prop
⊢ prhlStmt
    (fun σ₁ σ₂ ↦ (glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals)
    (GaudiProg[
        cFlag <- true;
  ])
    (GaudiProg[
        cFlag <- true;
  ])
    fun σ₁ σ₂ ↦
    ((glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals) ∧
      ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
        r₁ = r₂ ∧ (glob A).get g₁ = (glob A).get g₂ ∧ cCount.get g₁ = cCount.get g₂ →
          R ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₁ (ProgramState.globalL.set g₁ σ₁)))
            ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₂ (ProgramState.globalL.set g₂ σ₂)))
---
warning: declaration uses `sorry`
---
warning: The following tactic starts with 2 goals and ends with 2 goals, 2 of which are not operated on.
  trace_state
Please focus on the current goal, for instance using `·` (typed as "\.").

Note: This linter can be disabled with `set_option linter.style.multiGoal false`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Game(Inc, A).main ~ Game(Inc2, A).main : ={glob A, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call (_ : ={glob Inc})
  trace_state
  all_goals sorry

/-! ## `sim` -/

-- `sim` on equal code with an abstract call, after a write of a global on both sides: it asks for
-- all globals equal after the write, which the precondition does not give (EC's `sim` closes
-- this)
/--
warning: sim: no equality set for the call (a region the precondition keeps equal that contains the callee); using the plain call rule, which asks for all globals equal
reason: sim: no region contains the callee
---
error: unsolved goals
case h
A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
⊢ ∀ (globals₁ globals₂ : VariableAssignment),
    (glob A).get globals₁ = (glob A).get globals₂ ∧ cCount.get globals₁ = cCount.get globals₂ →
      cFlag.set true globals₁ = cFlag.set true globals₂
-/
#guard_msgs in
example : equiv[ Game(Inc, A).main ~ Game(Inc, A).main : ={glob A, cCount} ==> ={res, cCount} ] := by
  equiv_proc; sim

-- `sim` where the callees differ: it stops there
/--
trace: A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
⊢ equiv[ ={glob A, cCount} ==> ={r} ] {
      var r : ℤ;
      cFlag <- true;
      r <- call A(Inc).procedure ();
} ~ {
      var r : ℤ;
      cFlag <- true;
      r <- call A(Inc2).procedure ();
}
---
warning: declaration uses `sorry`
---
warning: 'sim' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
-/
#guard_msgs in
example : equiv[ Game(Inc, A).main ~ Game(Inc2, A).main : ={glob A, cCount} ==> ={res} ] := by
  equiv_proc; sim
  trace_state
  all_goals sorry

end

/-! ## A declared adversary with a region for its `glob` (`declare module … with glob R`)

The lemma's hypothesis restricts the oracles against the region `R` (`{-R}`), so that it applies
to an adversary built from a declared one (`Logic/DeclareModule.lean`). -/

section

declare module A <: ADV {-cCount, -cFlag} with glob R

variable (A_ll : ∀ (O <: Orc {-R}), islossless O.get → islossless A(O).run)

-- The default stays on A's own globals even in the presence of an ECGlob instance.
include A_ll in
example (own_ll : ∀ (O <: Orc {-A}), islossless O.get → islossless A(O).run) :
    equiv[ Game(Inc, A).main ~ Game(Inc, A).main :
    ={glob A, cCount} ∧ §cCount{2} ≤ 10 ==> ¬ (10 < §cCount{2}) → ={res} ] := by
  equiv_proc
  equiv_call (_ : 10 < §cCount, ={cCount})
  · fail_if_success exact A_ll
    exact own_ll
  · equiv_proc; equiv_auto; ec_close
  · phoare_proc; phoare_auto
  · phoare_proc; phoare_auto; ec_close
  · phoare_proc; phoare_auto
  · equiv_auto; ec_close

-- Inc writes cCount, so a proof requiring disjointness from cCount cannot apply.
-- The explicit proof against R should discharge the losslessness premise.
include A_ll in
example (_tooStrong : ∀ (O <: Orc {-cCount}), islossless O.get → islossless A(O).run) :
    equiv[ Game(Inc, A).main ~ Game(Inc, A).main :
    ={glob A, cCount} ∧ §cCount{2} ≤ 10 ==> ¬ (10 < §cCount{2}) → ={res} ] := by
  equiv_proc
  fail_if_success equiv_call (_ : 10 < §cCount, ={cCount}) (lossless := _tooStrong)
  equiv_call (_ : 10 < §cCount, ={cCount}) (lossless := A_ll)
  · equiv_proc; equiv_auto; ec_close
  · phoare_proc; phoare_auto
  · phoare_proc; phoare_auto; ec_close
  · phoare_proc; phoare_auto
  · equiv_auto; ec_close

-- EC's `A_ll (Inc) _`: a lemma about a declared module at a concrete one, `A_ll(Inc)`; the
-- restriction `{-R}` is shown for `Inc` (`fp_disjoint`), not given by hand
-- (`@A_ll Inc ⟨by fp_disjoint⟩ h`)
include A_ll in
example (h : islossless Inc.get) : islossless A(Inc).run :=
  A_ll(Inc) (by simpa only [Inc, Orc.get.mk_simp] using h)

-- `call (_ : I)`, `I` without a `={…}` part: `glob A` is kept without being named
/--
trace: case oracle
A : ADV
inst✝² : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R✝ : Finset VariableName
inst✝¹ : Module.ECGlob A R✝
inst✝ : RestrictedRegion R✝ ({cCount.var} ∪ {cFlag.var})
A_ll : ∀ (O : Orc) [Module.Declared O R✝], O.get.procedure.IsLossless → A(O).procedure.IsLossless
R : ℤ → ℤ → Prop
⊢ prhlProc (fun a₁ g₁ a₂ g₂ ↦ a₁ = a₂ ∧ cCount.get g₁ = cCount.get g₂) Inc.get.procedure Inc2.get.procedure
    fun r₁ g₁ r₂ g₂ ↦ r₁ = r₂ ∧ cCount.get g₁ = cCount.get g₂

case pre
A : ADV
inst✝² : Module.Declared A ({cCount.var} ∪ {cFlag.var})
R✝ : Finset VariableName
inst✝¹ : Module.ECGlob A R✝
inst✝ : RestrictedRegion R✝ ({cCount.var} ∪ {cFlag.var})
A_ll : ∀ (O : Orc) [Module.Declared O R✝], O.get.procedure.IsLossless → A(O).procedure.IsLossless
R : ℤ → ℤ → Prop
⊢ prhlStmt
    (fun σ₁ σ₂ ↦ (glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals)
    (GaudiProg[
        cFlag <- true;
  ])
    (GaudiProg[
        cFlag <- true;
  ])
    fun σ₁ σ₂ ↦
    ((glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals) ∧
      ∀ (r₁ : ℤ) (g₁ : VariableAssignment) (r₂ : ℤ) (g₂ : VariableAssignment),
        r₁ = r₂ ∧ (glob A).get g₁ = (glob A).get g₂ ∧ cCount.get g₁ = cCount.get g₂ →
          R ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₁ (ProgramState.globalL.set g₁ σ₁)))
            ((localVarLens "r" ℤ).get ((liftLens (localVarLens "r" ℤ)).set r₂ (ProgramState.globalL.set g₂ σ₂)))
---
warning: declaration uses `sorry`
---
warning: The following tactic starts with 2 goals and ends with 2 goals, 2 of which are not operated on.
  trace_state
Please focus on the current goal, for instance using `·` (typed as "\.").

Note: This linter can be disabled with `set_option linter.style.multiGoal false`
-/
#guard_msgs in
example (R : ℤ → ℤ → Prop) :
    equiv[ Game(Inc, A).main ~ Game(Inc2, A).main : ={glob A, cCount} ==> R §res{1} §res{2} ] := by
  equiv_proc
  equiv_call (_ : §cCount{1} = §cCount{2})
  trace_state
  all_goals sorry

-- the restrictions against the region, as EC checks them: a concrete module (its variables are
-- in `R`'s restriction), a module built from one declared against `R`
example : Module.Declared Inc R := ⟨by fp_disjoint⟩

-- declared against nothing (EC's `A <: T` without restriction, as `Neg_main(A)` of
-- `AdvAbsVal` asks of a concrete game)
example : Module.Declared Inc ⊥ := ⟨by fp_disjoint⟩

example (O : Orc) [Module.Declared O R] : FVP.fvP (Module.app Twice O) ≤ (varsFootprint R)ᶜ := by
  fp_disjoint

-- the region is restricted against less (as a declaration is)
example : RestrictedRegion R {cFlag.var} := inferInstance

example : Module.Declared A {cFlag.var} := inferInstance

-- `sim`'s closer with the restrictions in context (cleared for its `simp_all` attempts, which
-- would otherwise simplify them each time): the implication `equiv_skip` leaves is closed
#guard_msgs in
example : equiv[ ={cCount} ==> ={cCount} ] {
      cCount <- $cCount + 1;
    } ~ {
      cCount <- $cCount + 1;
    } := by
  sim

end

section

declare module B <: Orc {-cCount}
declare module A <: ADV {-cCount, -cFlag, -B} with glob R

-- an abstract module the region is restricted against
example : Module.Declared (Module.app Twice B) R := ⟨by fp_disjoint⟩

end

/-! ## EC's frame by writes: a callee that reads a variable without writing it keeps it -/

-- An oracle that reads `cFlag` (into a dead local) and writes only `cCount`: `cFlag` is in its
-- footprint, not among its writes.
module Peek : Orc {
  proc get (x : ℤ) : ℤ {
    var t : Bool;
    t <- $cFlag;
    cCount <- $cCount + 1;
    return $x + $cCount
  };
}

module Once using (O : Orc) {
  proc main (x : ℤ) : ℤ {
    var r : ℤ;
    r <- call O.get ($x);
    return $r
  };
}

-- `call (_ : ={cCount, cFlag})`: `cFlag{1} = true` holds after the call (the callee's judgment
-- gives `={cFlag}` only), the callee does not write it
example : equiv[ Once(Peek).main ~ Once(Peek).main :
    ={arg, cCount, cFlag} ∧ §cFlag{1} = true ==> ={res} ∧ §cFlag{1} = true ] := by
  equiv_proc
  equiv_call (_ : ={cCount, cFlag})
  equiv_auto

-- `conseq (: _ ==> ={r, cFlag})`: its frame keeps `cFlag{1} = true` across the call
example : equiv[ Once(Peek).main ~ Once(Peek).main :
    ={arg, cCount, cFlag} ∧ §cFlag{1} = true ==> ={res} ∧ §cFlag{1} = true ] := by
  equiv_proc
  equiv_conseq (: _ ==> ={r, cFlag})
  case post => auto_close
  sim

-- `call (: ={cCount} /\ I)` on two different concrete callees (`Inc`, `Inc2`): their judgment
-- `={arg, cCount} ∧ I ==> ={res, cCount} ∧ I` a goal (EC's), then the code before
example : equiv[ Once(Inc).main ~ Once(Inc2).main :
    ={arg, cCount} ∧ §cFlag{1} = §cFlag{2} ==> ={res, cCount} ∧ §cFlag{1} = §cFlag{2} ] := by
  equiv_proc
  equiv_call (_ : ={cCount} ∧ §cFlag{1} = §cFlag{2})
  · equiv_proc; equiv_auto; auto_close
  · equiv_auto

module Run using (O : Orc, A : ADV) {
  proc main () : ℤ {
    var r : ℤ;
    r <- call A(O).run ();
    return $r
  };
}

section

declare module A <: ADV {-cCount, -cFlag}

-- `glob A` past a write of another module's variable (`cCount`, outside `A`): the strict `auto`
-- reads it off (`touched_set_of_le_compl` by `fp_disjoint`), as EC's `auto` reads `glob` off the
-- code
example : equiv[ ={glob A} ==> ={glob A} ] {
      cCount <- 0;
    } ~ {
      cCount <- 1;
    } := by
  equiv_auto

-- `conseq (: _ ==> ={r, glob A, cCount})` before a call of the declared `A` on `Peek`: its frame
-- keeps `cFlag{1} = true` (EC's frame by writes through an abstract call: `A` stays out of
-- `cFlag`, `Peek` reads it without writing it), not `cCount` (`Peek` writes it)
/--
trace: A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
⊢ ∀ (σ₁ σ₂ : ProgramState),
    ((glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals) ∧
        cFlag.get σ₁.globals = true →
      ∀ (τ₁ τ₂ : ProgramState),
        cFlag.get τ₁.globals = cFlag.get σ₁.globals ∧ True →
          cFlag.get τ₂.globals = cFlag.get σ₂.globals ∧ True →
            §(localVarLens "r" ℤ) = §(localVarLens "r" ℤ) ∧ §(glob A) = §(glob A) ∧ §cCount = §cCount →
              (localVarLens "r" ℤ).get τ₁ = (localVarLens "r" ℤ).get τ₂ ∧ cFlag.get τ₁.globals = true
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example : equiv[ Run(Peek, A).main ~ Run(Peek, A).main :
    ={glob A, cCount} ∧ §cFlag{1} = true ==> ={res} ∧ §cFlag{1} = true ] := by
  equiv_proc
  equiv_conseq (: _ ==> ={r, glob A, cCount})
  case post => trace_state; sorry
  all_goals sorry

-- … not without frames by writes
/--
trace: A : ADV
inst✝ : Module.Declared A ({cCount.var} ∪ {cFlag.var})
⊢ ∀ (σ₁ σ₂ : ProgramState),
    ((glob A).get σ₁.globals = (glob A).get σ₂.globals ∧ cCount.get σ₁.globals = cCount.get σ₂.globals) ∧
        cFlag.get σ₁.globals = true →
      ∀ (τ₁ τ₂ : ProgramState),
        True →
          True →
            §(localVarLens "r" ℤ) = §(localVarLens "r" ℤ) ∧ §(glob A) = §(glob A) ∧ §cCount = §cCount →
              (localVarLens "r" ℤ).get τ₁ = (localVarLens "r" ℤ).get τ₂ ∧ cFlag.get τ₁.globals = true
---
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option ec.frameWrites false in
example : equiv[ Run(Peek, A).main ~ Run(Peek, A).main :
    ={glob A, cCount} ∧ §cFlag{1} = true ==> ={res} ∧ §cFlag{1} = true ] := by
  equiv_proc
  equiv_conseq (: _ ==> ={r, glob A, cCount})
  case post => trace_state; sorry
  all_goals sorry

end

/-- `Inc.get` touches `cCount` only (EC reads it off the code). -/
@[fp_bound] theorem fvP_Inc_get : FVP.fvP Inc.get ≤ cCount.footprint := by fp_module cCount

-- EC's `sim` through two loops that call a concrete procedure: the call's result `z`, written
-- before it is read, is not in the loops' equality set (EC's backward analysis replaces it by
-- the call's argument and the callee's globals), so `={z}` is not asked before the loops.  (The
-- assignment after the loops is `sim`'s progress, so it does not retry with the calls inlined.)
example : equiv[ ={i, s, cCount} ==> ={s, cCount} ] {
      var i : ℤ, s : ℤ, z : ℤ;
      while (decide (§i < 5)) {
        z <- call (Inc.get).procedure (§i); s <- §s + §z; i <- §i + 1;
      }
      s <- §s + 1;
    } ~ {
      var i : ℤ, s : ℤ, z : ℤ;
      while (decide (§i < 5)) {
        z <- call (Inc.get).procedure (§i); s <- §s + §z; i <- §i + 1;
      }
      s <- §s + 1;
    } := by
  sim

/-- A reducible alias of `Inc.get` (as a later port names an earlier port's procedure). -/
noncomputable abbrev IncGetAlias := Inc.get

-- EC's `sim` through two loops whose locals are named differently (`i` against `i0`) and whose
-- callee is named through a reducible alias on one side: the pairs, the callees the same by
-- definition.  (The assignment after the loops is `sim`'s progress, so it does not retry with
-- the calls inlined.)
example : equiv[ ={n, s, cCount} ==> ={s, cCount} ] {
      var i : ℤ, n : ℤ, s : ℤ, z : ℤ;
      i <- 0;
      while (decide (§i < §n)) { z <- call (Inc.get).procedure (§i); s <- §s + §z; i <- §i + 1; }
      s <- §s + 1;
    } ~ {
      var i0 : ℤ, n : ℤ, s : ℤ, z : ℤ;
      i0 <- 0;
      while (decide (§i0 < §n)) {
        z <- call IncGetAlias.procedure (§i0); s <- §s + §z; i0 <- §i0 + 1;
      }
      s <- §s + 1;
    } := by
  sim

/-! ## Procedure callbacks and record projections -/

-- A procedure variable has no projection to inspect, with or without a judgment.
example {sig : ProcedureSignature} (p q : Procedure sig)
    (a : sig.ParamType) (m : VariableAssignment)
    (h : prhlProc (fun _ _ _ _ => True) p q (fun x _ y _ => x = y))
    (E : sig.ret → Prop) :
    (p.Pr a m (fun x _ => E x) : ℝ) = (q.Pr a m (fun x _ => E x) : ℝ) := by
  byequiv h

example {sig : ProcedureSignature} (p q : Procedure sig)
    (a : sig.ParamType) (m : VariableAssignment)
    (h : prhlProc (fun x s y t => x = y ∧ s = t) p q (fun _ _ _ _ => True ↔ True)) :
    (p.Pr a m (fun _ _ => True) : ℝ) = (q.Pr a m (fun _ _ => True) : ℝ) := by
  byequiv
  exact h

section
variable (h : equiv[ (Module.app Twice.main Inc) ~ (Module.app Twice.main Inc2) :
    ={arg, cCount} ==> ={res, cCount} ])
include h

example (m : VariableAssignment) (x : ℤ) :
    Pr[ Twice(Inc).main (x) @ &m : §res = 0 ] =
    Pr[ Twice(Inc2).main (x) @ &m : §res = 0 ] := by
  byequiv h

example : equiv[ ={x, cCount} ==> ={y, cCount} ] {
      var x : ℤ, y : ℤ;
      y <- call Twice(Inc).main ($x);
    } ~ {
      var x : ℤ, y : ℤ;
      y <- call Twice(Inc2).main ($x);
    } := by
  equiv_call h
  equiv_auto

end

/-! ## A wrapper that writes a global outside the callee's footprint -/

module DiscardFirst {
  proc main (x : ℤ) : ℤ {
    var r : ℤ;
    _ <- call Inc.get ($x);
    r <- call Inc.get ($x);
    return $r
  };
}

module SetFlag {
  proc main (x : ℤ) : ℤ {
    var r : ℤ;
    cFlag <- true;
    r <- call DiscardFirst.main ($x);
    return $r
  };
}

-- The second call uses the updated globals even though the first result is discarded.
example (m : VariableAssignment) (x : ℤ) :
    Pr[ DiscardFirst.main (x) @ &m : §res = 0 ] = Pr[ SetFlag.main (x) @ &m : §res = 0 ] := by
  byequiv; equiv_proc
  stmt_inline{2} 0
  sim / cFlag

-- Both inline specifications take the whole argument and inherit the same real bound.
example (m : VariableAssignment) (input : ℤ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ m, cFlag.get m = true → Pr[ DiscardFirst.main (input) @ &m : §res = 0 ] ≤ b) :
    Pr[ SetFlag.main (input) @ &m : §res = 0 ] ≤ b := by
  byphoare (: §params = input ==> _)
  phoare_proc; stmt_sp
  phoare_call (: §params = input ∧ §cFlag = true ==> §res = 0)
  case spec =>
    bypr
    intro a m ⟨ha, hf⟩
    change a = input at ha
    subst a
    exact h m hf
  phoare_auto; ec_close

end GaudisCrypt.ECCallsTest
