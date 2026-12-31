# EasyCrypt to Gaudí tactic index

Read this as a lookup table. The forms below are schematic. Replace `P`, `Q`, `I`, `H`, procedure paths and positions with terms from the current goal. `{i}` denotes `{1}` or `{2}`. Use [proof construction](proofs.md) to choose a rule and diagnose its side goals.

## Choose the spelling from the goal

Read the **current** judgment after every step. A one-sided rule in an equivalence proof can generate a Hoare goal. Use the same column for `proc`, `call`, `seq`, `while`, `skip` and `auto` until the judgment changes. The arguments of each rule are described below.

| EasyCrypt | `hoare` | `phoare` | `equiv` |
| --- | --- | --- | --- |
| `proc` | `hoare_proc` | `phoare_proc` | `equiv_proc` |
| `call` | `hoare_call` | `phoare_call` | `equiv_call` |
| `seq` | `hoare_seq` | `phoare_seq` | `equiv_seq` |
| `while` | `hoare_while` | `phoare_while` | `equiv_while` |
| `skip` | `hoare_skip` | `phoare_skip` | `equiv_skip` |
| `auto` | `hoare_auto` | `phoare_auto` | `equiv_auto` |

For `inline`, `wp`, `sp` and `if`, use the shared `stmt_` commands for all three judgments. A side selector such as `{2}` limits the step to that program. Once the goal is a logical formula, use the [logical closers](#goal-control-and-closers).

## Find the imports

Most tactics live under `GaudisCrypt.Logic`. Start with the imports of a small working example. A parse error at a tactic can mean its syntax module is missing. Search the definition and its tests, for example `rg -n 'equiv_ecall' GaudisCrypt/Logic`. Import the defining module for specialized forms. Some names have several elaborators.

| Area | Modules under `GaudisCrypt.Logic` |
| --- | --- |
| Declarations, restrictions and wrappers | `DeclareModule`, `ECModuleBinders`, `ECModuleTactics`, `ECModuleAgreement` |
| Probability judgments and procedure bodies | `PrTactics`, `PHoare`, `ByPr`, `ByPrEquiv`, `ECProc`, `ECProcInv` |
| Sequential code | `PRHLWp`, `ECSp`, `ECInline`, `ECInlineParams`, `ECIf`, `ECSeq`, `ECSeqHoare`, `StmtSwap`, `StmtSwapCall` |
| Calls | `CallSpec`, `ECCallEquiv`, `ECCallAbstract`, `ECCallUpto`, `ECCallFrame`, `ECCallOneSided`, `ECHoareCallOracles` |
| Logical parameters of calls | `ECEcall`, `ECEcallEquiv`, `ECEcallOneSided` |
| Couplings and simulation | `ECRnd`, `ECSim`, `ECSimAbstract`, `ECTrans`, `ECTransProc` |
| Loops | `ECWhile`, `ECWhileRel`, `ECWhileHoare`, `ECLoop`, `PHoareWhileRev` |
| Consequence, elimination and aliases | `ECConseq`, `ECConseqAuto`, `ECConseqHoare`, `ECConseqFrame`, `ECElim`, `ECAlias` |
| Probability bounds | `PHoareSeq`, `PHoareExactTactics`, `PHoareRnd`, `PHoareLossless`, `PHoareConseqProc`, `FelTactic`, `FelInner` |
| Automation and goal selection | `ECAuto`, `ECAutoStrict`, `ECClose`, `ECProgress`, `ECGoals`, `ECHints` |

For notation inspect `GaudisCrypt.Syntax` modules `Syntax`, `Theory`, `ModuleVar`, `ModuleApplicationSyntax`, `ModuleSubtype`, `PRHLSyntax` and `PrSyntax`.

## Probability and judgment changes

| Source intent | Lean form | Use when |
| --- | --- | --- |
| `byequiv` | `byequiv` or `byequiv (_ : P ==> Q)` | Compare two runs, checking the initial condition and the implication between events |
| `byequiv : (bad)` | `byequiv` on an absolute difference bounded by the right run's bad probability | Use a shared signature, input and initial memory. Prove agreement on bad and equivalence of the events outside bad |
| `Pr[mu_split B]` | `rw [Procedure.toReal_Pr_split p a m E B]` | Partition the event by a predicate on the return value and final memory |
| Apply an equivalence | `byequiv (H)` | A procedure lemma already matches both games |
| `byphoare` | `byphoare (: P ==> _)` or `byphoare (H)` | Turn a probability claim into a unary bound |
| `bypr` | `bypr` | Reduce a probabilistic Hoare judgment to probabilities at initial inputs and memories |
| `bypr (res{1}) (res{2})` | `bypr (res{1}) (res{2})` | A result equality can be proved by point probabilities under the rule's hypotheses |
| Replace one probability by another | `calc`, `rw [h]` or `simp only [h]` | The lemma equates probabilities |
| Reuse an equality of runs | `pr_rewrite h` | Two probabilities have the same event, possibly reading final globals |
| `proc` | `equiv_proc`, `hoare_proc`, `phoare_proc` | Open the procedure body for the current judgment |
| `proc (I)` | `equiv_proc (I)` | The procedure is abstract and governed by oracle obligations |

## Position-sensitive steps

| EasyCrypt | Gaudí | Details |
| --- | --- | --- |
| `inline*` | `stmt_inline*`, `stmt_inline*{i}` | Inspect introduced parameters and fresh local names |
| `inline{1} M.f N.g` | `stmt_inline{1} (M.f) (N.g)` | Use parentheses for paths. Named calls exposed by other inlinings are also eligible |
| Individual parameter assignments | `stmt_split_params` | Use after inlining when EC counts separate assignments and Gaudí has a tuple assignment |
| `sp`, `sp n m` | `stmt_sp`, `stmt_sp n m` | Propagate a deterministic prefix |
| `wp`, `wp n m` | `stmt_wp`, `stmt_wp n m` | Propagate through a suffix. Check negative positions from the end |
| `seq n m : P` | `equiv_seq n m : (P)` | Cut after the indicated leading instructions on each side |
| Hoare `seq n : P` | `hoare_seq n : (P)` | First and second subprograms |
| `if`, `if{i}` | `stmt_if`, `stmt_if{i}` | On two sides expect guard agreement, then the two branches |
| `if => //` | `stmt_if!` | Close a routine guard with `ec_close` |
| `rcondt{i} n`, `rcondf{i} n` | `stmt_rcondt{i} n`, `stmt_rcondf{i} n` | Prove the guard fact on the prefix first |
| `swap{i} n k`, `swap{i} [a..b] k` | `stmt_swap{i} n k`, `stmt_swap{i} [a..b] k` | Import `StmtSwapCall` for probabilistic calls. Check reads, writes and guard stability |
| `alias{i} n x = e` | `stmt_alias{i} n x = e` | Give a value a new local name |
| `splitwhile{i} n : e`, `unroll{i} n` | `stmt_splitwhile{i} n : e`, `stmt_unroll{i} n` | Reinspect the residual loop and the next instruction position |

EC-style positions group resets from inlining with the next statement. Check the specific form before reusing a number. For example, `stmt_inline n` selects a call site and the one-number `stmt_wp k` works from the suffix. Raw position forms count internal statements. Prefer a named path to a brittle numeric site when the source gives one.

## Calls, couplings and consequence

| EasyCrypt | Gaudí | Main obligation |
| --- | --- | --- |
| `call H` | `equiv_call (H)`, `hoare_call H`, `phoare_call H` | Match the specification and prove the preceding code |
| Concrete `call (: P ==> Q)` | `equiv_call (_ : P ==> Q)`, `hoare_call (: P ==> Q)`, `phoare_call (: P ==> Q)` | Callee and caller obligations |
| Abstract `call (_ : I)` | `equiv_call (_ : ={glob A, x} ∧ I)` or `equiv_call (_ : I)` | Preserve the invariant for the allowed oracle procedures |
| Up to bad | `equiv_call (_ : bad, I, J)` | If `J` reads the left memory, prove its preservation in `case left_keep` for each left procedure. The right procedure must preserve the bad event and `J` with probability one. |
| Up to bad with explicit oracle exclusions | `equiv_call (_ : bad, I) (lossless := D_ll)` | Checks both concrete oracles against the restrictions in [the supplied proof](modules.md#2-which-globals-must-the-wrapper-cover) |
| Abstract Hoare call | `hoare_call (: I)` | Oracle invariants and the prefix |
| One-sided call | `equiv_call{i} H`, or framed `equiv_call{i} H / x, glob A` | Check the judgment of `H` and the required preserved state |
| `ecall` with pre-call values | `equiv_ecall (h §x{1} §y{2})`, `equiv_ecall{i} (h §x{i})`, `hoare_ecall (h §x)` | Instantiate logical arguments in the pre-call memories |
| `sim`, `sim n m` | `sim`, `sim n m`, `sim (_ : I)` | Backward simulation on aligned code |
| Simulation except changed globals | `sim / M.x, N.y` | Check exactly which global equalities may be dropped |
| `rnd`, `rnd{i}` | `equiv_rnd`, `equiv_rnd{i}`, `equiv_rnd_dprod` | Same draw, one-sided draw or product |
| `rnd f g` | `equiv_rnd f g` | Support, inverse and probability conditions. For an involution use `equiv_rnd f f` |
| `conseq` | `equiv_conseq (: P ==> Q)`, `hoare_conseq (: P ==> Q)` | Use `_` to keep a condition |
| `conseq H` | `equiv_conseq H`, `equiv_conseq_pre H`, `equiv_conseq_frame H` | Choose ordinary consequence, retention of the precondition or the frame |
| `conseq />` | `equiv_conseq />`, `hoare_conseq />` | Simplify the postcondition using preserved facts |
| Two Hoare postconditions | `hoare_conseq (: _ ==> Q) (: _ ==> R)` | Use both facts in `post`, then prove each triple from the same precondition |
| Unary fact about a procedure | `prhlProc_and_hoare_left h hp` or `prhlProc_and_hoare_right h hq` | Add a Hoare precondition and guarantee on the corresponding side of a procedure equivalence |
| Auxiliary unary property | `equiv_conseq (: P ==> Q) _ (: P₂ ==> Q₂)` | Prove the right program's own Hoare specification |
| `exists* e{1}, f{2}` | `equiv_exists* §e{1}, §f{2}` then `intro a b` | Retain intermediate values |
| `elim* => a b` | `equiv_elim* => a b`, `hoare_elim* => a` | Eliminate existentials after `sp` |
| `case`, `symmetry`, `exfalso` | `equiv_case (P)`, `equiv_sym`, `equiv_exfalso` | Split a relational goal, reverse it or discharge an impossible precondition |

## Loops and intermediate programs

| EasyCrypt | Gaudí | Inspect |
| --- | --- | --- |
| Two-sided `while I` | `equiv_while (I)` | Body plus guard agreement, then prefix plus framed exit |
| One-sided `while{i} I V` | `equiv_while{i} (I) (V)` | Losslessness, decrease and exit from the invariant |
| Hoare `while I` | `hoare_while (I)` | Preservation and prefix with final implication |
| Procedure transitivity | `equiv_trans (N.f) (P₁ ==> Q₁) (P₂ ==> Q₂)` | Intermediate argument and globals, postcomposition, then the two judgments |
| Statement transitivity | `equiv_trans{i} { code } (P₁ ==> Q₁) (P₂ ==> Q₂)` | Intermediate program over the side's variables |
| Witness for one changed local | `ec_witness σ₁ with n := n'` | The local must occur with an unambiguous type in the goal |
| Copy a global in a witness | `ec_witness g₁ with M.x from g₂` | Choose the base and source memories in the correct direction |

## Probability bounds and losslessness

| Source goal or step | Lean form | Inspect |
| --- | --- | --- |
| `seq` with event split | `phoare_seq n : (E) p₁ p₂ p₃ p₄ (I)` | Event, complement and invariant. Import `PHoareExactTactics` for exact bounds |
| Lossless sequence | `phoare_seq_lossless n : (I)` | A call separated from a prefix or suffix |
| Event split or change of bound | `phoare_case (E)`, `phoare_conseq (: _ ==> _ : = e)` | Bound direction and the arithmetic side goal |
| `conseq` with a specification | `phoare_conseq (: P ==> Q)` | Exact and one-sided bounds require different implications |
| Exact event from Hoare and losslessness | `phoare_conseq (: _ ==> True) (: _ ==> _)` or `phoare_conseq f_ll (f_h a b)` | Establish both the functional property and termination |
| Zero probability | `phoare_hoare`, `rnd_null` | Exclude the event on reachable results |
| `rnd E`, point probability | `phoare_rnd E`, `rnd_pred1 v`, `rnd_bound` | Match the form of the remaining sampling goal |
| Termination by a variant | `phoare_while I V` or `phoare_while I V k ε` | Integer variant and, for probabilistic termination, the lower bound on progress |
| `islossless` | `islossless`, `phoare_call H`, `phoare_auto` | Distributions and called procedures must be lossless where required |
| Sampling hint | `attribute [ec_random] d_ll` | Register a proved distribution law only at the intended scope |
| Failure event lemma | `fel §cnt (fun i => step) q (bad) [pre₁, …, preₙ] (inv)` | Put the call last. Supply one precondition per procedure in declaration order. Use `case step` for one procedure or `case f.step` for procedure `f` in a larger interface. |

For a failure event charged inside nested oracle calls, see `SHA3/SmartCounter/Gcol.lean`. For several named procedures see the list beginning `[ReSample.f : …, ReSample.f1 : …]` in `SHA3/SmartCounter/Gext.lean`. Both examples import `FelInner`. The basic example in `SHA3/SecureRO.lean` uses `FelTactic`.

## Goal control and closers

| EasyCrypt | Gaudí |
| --- | --- |
| Apply the next tactic to every generated goal | `t <;> u`. Lean's `t; u` continues on the first goal |
| `1,3: t`, `2..-2: t`, `-1: t` | `on_goals 1, 3 => t`, `on_goals 2..-2 => t`, `on_goals -1 => t`. Focus the parent with a bullet first |
| `last first`, `first last` | `rotate_right`, `rotate_left` |
| `auto` on `hoare` or `equiv` | `hoare_auto` or `equiv_auto` from `GaudisCrypt.Logic.ECAuto` |
| `auto` on `phoare` | `phoare_auto` from `GaudisCrypt.Logic.PHoareRnd`. At exact probability one, an event gives obligations for losslessness and the support. Other bounds use expectations. |
| `auto` on a logical goal | `ec_close` from `GaudisCrypt.Logic.ECProgress`. For synchronized branches, `stmt_if! <;> equiv_auto` first proves guard agreement and then processes both programs. |
| `skip` on empty code | `hoare_skip`, `phoare_skip` or `equiv_skip` according to the current judgment |
| Introduce program values | `ec_values` then `rintro …`, or `ec_intros` |
| Prepare a hand proof | `ec_prep`, then `obtain`, `refine`, `rw`, `simp` or arithmetic |
| `progress`, `/#`, `smt(…)` | `ec_progress`, `ec_close`, `smt_close [h₁, h₂]` |

When a proof destructures an argument with `move=> [a b]` and later uses `a` or `b`, use `ec_prep -splitPairs` to substitute the whole pair. The default `ec_prep` splits a pair equality into component equations and may replace the components by projections. Use `intros; ec_prep -splitPairs` when the remaining binders should be anonymous and the earlier components should retain their names.

For `ec_region`, `ec_exists_module`, `ec_glob`, `ec_globs` and `ec_depends`, see [modules and access restrictions](modules.md). Use `ec_unfold M, N` to expand module abbreviations and composed functors, and `module_norm` to expose a procedure selected through a module view.
