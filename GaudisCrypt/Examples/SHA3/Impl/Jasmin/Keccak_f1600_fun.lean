import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Examples.SHA3.Impl.Jasmin.Keccak_1600_corr
import GaudisCrypt.Logic.DetFun

/-!
# The Jasmin Keccak-f computes a function

The implementation proof of the CCS 2019 development assumes that the Jasmin permutation
`M.__keccak_f1600_ref` computes an abstract function `sponge_permutation` and leaves the memory
alone (`permutation_instantiation` of `Keccak_1600_corr.lean`).  This file (no EasyCrypt
counterpart) proves it, for the function the code itself computes: every procedure of the
permutation — `index`, `keccakRhoOffsets`, `theta`, `rho`, `pi`, `chi`, `iota_0`, the round
constants, the round, the 24 rounds — samples nothing, has loops that terminate, and touches
only its own variables, so it computes a function of its arguments
(`Procedure.IsFun`, `Logic/DetFun.lean`).

* `keccak_f1600 : BArray200.t → BArray200.t` is the function `M.__keccak_f1600_ref` computes
  (`keccak_f1600_isFun`; it is unique, `Procedure.IsFun.unique`).
* `keccak_f1600_instantiation` is `permutation_instantiation` at `sponge_permutation :=
  keccak_f1600`.

What this says and does not say: the code is a terminating function of its input state that
does not touch the memory.  It does not say that this function is Keccak-f[1600] as FIPS 202
defines it; no specification of Keccak-f is in the 2019 development either.

Each proof follows the code: `funl_auto` for assignments and sequences, `funl_while` with the
loop's counter as variant (its decrease is a Hoare triple, closed by the Hoare tactics; a loop
or a call inside the body is passed with `hoare_while (True)`, `hoare_call`), `funl_call` with
the callee's lemma.
-/

namespace GaudisCrypt.SHA3.Impl.Jasmin.Keccak_f1600_fun

open GaudisCrypt GaudisCrypt.EC GaudisCrypt.Jasmin Keccak_1600_ref

/-- The variant of a counting loop `while (x < n)`. -/
local macro "ctr " x:str n:num : term =>
  `(fun σ : ProgramState => (($n : ℤ) - (localVarLens $x ℤ).get σ).toNat)

/-- `M.index` computes a function. -/
theorem index_fun : ∃ F, Procedure.IsFun (Module.Proc.procedure M.index) F := by
  rw [M.index.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.index.procedure
    dsimp only
    funl_auto
  · intro _ _; unfold M.index.procedure; rfl

/-- `M.keccakRhoOffsets` computes a function. -/
theorem keccakRhoOffsets_fun :
    ∃ F, Procedure.IsFun (Module.Proc.procedure M.keccakRhoOffsets) F := by
  rw [M.keccakRhoOffsets.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.keccakRhoOffsets.procedure
    dsimp only
    funl_auto
    funl_while (ctr "t" 24)
    case hV => intro z; hoare_auto
    case hb => funl_auto
  · intro _ _; unfold M.keccakRhoOffsets.procedure; rfl

/-- `M.rho` computes a function. -/
theorem rho_fun : ∃ F, Procedure.IsFun (Module.Proc.procedure M.rho) F := by
  obtain ⟨Fi, hi⟩ := index_fun
  obtain ⟨Fo, ho⟩ := keccakRhoOffsets_fun
  rw [M.rho.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.rho.procedure
    dsimp only
    funl_auto
    funl_while (ctr "x" 5)
    case hV =>
      intro z
      stmt_wp
      hoare_while (True)
      · stmt_wp
        hoare_call
        hoare_call
        hoare_auto
      hoare_auto
    case hb =>
      funl_auto
      funl_while (ctr "y" 5)
      case hV =>
        intro z
        stmt_wp
        hoare_call
        hoare_call
        hoare_auto
      case hb =>
        funl_auto
        · funl_call hi
        · funl_call ho
  · intro _ _; unfold M.rho.procedure; rfl

/-- `M.theta` computes a function. -/
theorem theta_fun : ∃ F, Procedure.IsFun (Module.Proc.procedure M.theta) F := by
  rw [M.theta.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.theta.procedure
    dsimp only
    funl_auto
    · funl_while (ctr "x" 5)
      case hV =>
        intro z
        stmt_wp
        hoare_while (True)
        · hoare_auto
        hoare_auto
      case hb =>
        funl_auto
        funl_while (ctr "y" 5)
        case hV => intro z; hoare_auto
        case hb => funl_auto
    · funl_while (ctr "x" 5)
      case hV => intro z; hoare_auto
      case hb => funl_auto
    · funl_while (ctr "x" 5)
      case hV =>
        intro z
        stmt_wp
        hoare_while (True)
        · hoare_auto
        hoare_auto
      case hb =>
        funl_auto
        funl_while (ctr "y" 5)
        case hV => intro z; hoare_auto
        case hb => funl_auto
  · intro _ _; unfold M.theta.procedure; rfl

/-- `M.pi` computes a function. -/
theorem pi_fun : ∃ F, Procedure.IsFun (Module.Proc.procedure M.pi) F := by
  obtain ⟨Fi, hi⟩ := index_fun
  rw [M.pi.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.pi.procedure
    dsimp only
    funl_auto
    · funl_while (ctr "i" 25)
      case hV => intro z; hoare_auto
      case hb => funl_auto
    · funl_while (ctr "x" 5)
      case hV =>
        intro z
        stmt_wp
        hoare_while (True)
        · stmt_wp
          hoare_call
          hoare_auto
        hoare_auto
      case hb =>
        funl_auto
        funl_while (ctr "y" 5)
        case hV =>
          intro z
          stmt_wp
          hoare_call
          hoare_auto
        case hb =>
          funl_auto
          funl_call hi
  · intro _ _; unfold M.pi.procedure; rfl

/-- `M.chi` computes a function. -/
theorem chi_fun : ∃ F, Procedure.IsFun (Module.Proc.procedure M.chi) F := by
  obtain ⟨Fi, hi⟩ := index_fun
  rw [M.chi.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.chi.procedure
    dsimp only
    funl_auto
    funl_while (ctr "y" 5)
    case hV =>
      intro z
      stmt_wp
      hoare_while (True)
      · hoare_auto
      stmt_wp
      hoare_while (True)
      · stmt_wp
        hoare_call
        stmt_wp
        hoare_call
        stmt_wp
        hoare_call
        hoare_auto
      hoare_auto
    case hb =>
      funl_auto
      · funl_while (ctr "x" 5)
        case hV =>
          intro z
          stmt_wp
          hoare_call
          stmt_wp
          hoare_call
          stmt_wp
          hoare_call
          hoare_auto
        case hb =>
          funl_auto
          all_goals funl_call hi
      · funl_while (ctr "x" 5)
        case hV => intro z; hoare_auto
        case hb => funl_auto
  · intro _ _; unfold M.chi.procedure; rfl

/-- `M.iota_0` computes a function. -/
theorem iota_0_fun : ∃ F, Procedure.IsFun (Module.Proc.procedure M.iota_0) F := by
  rw [M.iota_0.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.iota_0.procedure
    dsimp only
    funl_auto
  · intro _ _; unfold M.iota_0.procedure; rfl

/-- `M.keccakRoundConstants` computes a function (a constant). -/
theorem keccakRoundConstants_fun :
    ∃ F, Procedure.IsFun (Module.Proc.procedure M.keccakRoundConstants) F := by
  rw [M.keccakRoundConstants.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.keccakRoundConstants.procedure
    dsimp only
    funl_auto
  · intro _ _; unfold M.keccakRoundConstants.procedure; rfl

/-- `M.keccakP1600_round` computes a function. -/
theorem keccakP1600_round_fun :
    ∃ F, Procedure.IsFun (Module.Proc.procedure M.keccakP1600_round) F := by
  obtain ⟨Ft, ht⟩ := theta_fun
  obtain ⟨Fr, hr⟩ := rho_fun
  obtain ⟨Fp, hp⟩ := pi_fun
  obtain ⟨Fc, hc⟩ := chi_fun
  obtain ⟨Fi, hi⟩ := iota_0_fun
  rw [M.keccakP1600_round.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.keccakP1600_round.procedure
    dsimp only
    funl_auto
    · funl_call ht
    · funl_call hr
    · funl_call hp
    · funl_call hc
    · funl_call hi
  · intro _ _; unfold M.keccakP1600_round.procedure; rfl

/-- `M.__keccak_f1600_ref` computes a function. -/
theorem keccak_f1600_ref_fun :
    ∃ F, Procedure.IsFun (Module.Proc.procedure M.__keccak_f1600_ref) F := by
  obtain ⟨Fk, hk⟩ := keccakRoundConstants_fun
  obtain ⟨Fr, hr⟩ := keccakP1600_round_fun
  rw [M.__keccak_f1600_ref.apply_simp, Module.procedure_proc']
  apply Exists.intro
  apply Procedure.IsFun.of_body
  · unfold M.__keccak_f1600_ref.procedure
    dsimp only
    funl_auto
    · funl_call hk
    · funl_while (ctr "round" 24)
      case hV =>
        intro z
        stmt_wp
        hoare_call
        hoare_auto
      case hb =>
        funl_auto
        funl_call hr
  · intro _ _; unfold M.__keccak_f1600_ref.procedure; rfl

/-- **The function the Jasmin Keccak-f computes.** -/
noncomputable def keccak_f1600 : BArray200.t → BArray200.t :=
  Classical.choose keccak_f1600_ref_fun

/-- `M.__keccak_f1600_ref` returns `keccak_f1600` of its argument and leaves the globals
alone, with probability one. -/
theorem keccak_f1600_isFun :
    Procedure.IsFun (Module.Proc.procedure M.__keccak_f1600_ref) keccak_f1600 :=
  Classical.choose_spec keccak_f1600_ref_fun

/-- The Jasmin Keccak-f terminates. -/
theorem keccak_f1600_ref_ll : islossless M.__keccak_f1600_ref :=
  keccak_f1600_isFun.lossless

/-- EC's `axiom permutation_instantiation`, for the function the code computes. -/
theorem keccak_f1600_instantiation (mem : global_mem_t) (st : BArray200.t) :
    phoare[ M.__keccak_f1600_ref (state) : §state = st ∧ §Glob.mem = mem ==>
      §Glob.mem = mem ∧ §res = keccak_f1600 st ] = 1 :=
  keccak_f1600_isFun.phoare fun a g (h : a = st ∧ Glob.mem.get g = mem) =>
    (⟨h.2, by rw [h.1]⟩ : Glob.mem.get g = mem ∧ keccak_f1600 a = keccak_f1600 st)

end GaudisCrypt.SHA3.Impl.Jasmin.Keccak_f1600_fun
