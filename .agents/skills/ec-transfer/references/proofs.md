# Construct and debug a game proof

Use the [tactic index](tactics.md) for spellings and imports. The main choice is which source obligation each tactic should preserve.

## Read the statement in both directions

Start with the exact source formulas, including the surrounding `section`, not just the line beginning `lemma`. Identify the event observed by the caller and the state required to prove it. Then read the game from initialization to return to check how each fact is established.

| Source shape | Lean shape | Check |
| --- | --- | --- |
| `equiv[ M.f ~ N.g : P ==> Q ]` | `equiv[ M.f (x) ~ N.g (y) : P ==> Q ]` | Bind parameters when their names matter. Verify the argument tuple on each side |
| `hoare[ M.f : P ==> Q ]` | `hoare[ M.f : P ==> Q ]` | The property applies to reachable returns. Total mass is a separate issue |
| `phoare[ M.f : P ==> Q ] <= r` | `phoare[ M.f : P ==> Q ] ≤ r` | Preserve equality versus upper or lower bound |
| `Pr[M(A).main(x) @ &m : res]` | `Pr[ M(A).main (x) @ &m : §res ]` | Bind `(m : VariableAssignment)`. Check event polarity, input and probability domain |
| `x{1}`, `M.c{2}`, `={glob A, res}` | `§x{1}`, `§M.c{2}`, `={glob A, res}` | Side numbers refer to the current pair of programs. A bare Lean variable is a logical value |
| `arg`, `res` | `={arg}`, `={res}`, or a read such as `§params` in a unary specification | Check which names the judgment binds before selecting tuple components |

An EasyCrypt memory appearing in a probability statement is part of the quantification. Two games started in the same `&m` differ from two runs started in arbitrary memories satisfying a relation. Check both the precondition and how the probability rule discharges it.

## Translate one block at a time

1. **Enter the right judgment.** For a chain of probabilities use `calc` or source-ordered rewrites. Prove an equality of games by `byequiv`. Use `byphoare` for one run and a bound. Keep any application of the triangle inequality or a union bound visible. If the event refers to a final map as well as the result, result equality alone is insufficient.
2. **Expose the code that the source proof sees.** Use `equiv_proc`, `hoare_proc` or `phoare_proc`. Inline the designated procedures, leaving abstract calls intact. Check the first and last executable statements. `stmt_sp` moves deterministic prefix facts forward. `stmt_wp` pulls a postcondition back through a deterministic suffix.
3. **Choose the structural rule.** Use `equiv_seq` for the source cut, `stmt_if` for a branch, a call rule at an oracle boundary, or a loop rule for the invariant. Compare the number and meaning of the resulting goals before writing the next block. Omit a source step if the same obligation has already closed, and explain any material change.
4. **Turn side conditions into value goals.** Choose `hoare_auto`, `phoare_auto` or `equiv_auto` from the current statement judgment. A side goal can have a different judgment from the enclosing theorem. For an explicit `skip` on empty code, keep the same judgment prefix. Use `ec_prep` or `ec_values` before manual reasoning. Name values that matter. Let `ec_progress` split routine conjunctions. Use `ec_close` when every branch should close.
5. **Supply the mathematical argument.** Try the source lemmas first. Expand a predicate deliberately, state a missing intermediate fact if it is mathematically useful, and check its hypotheses. A recurring fact about maps, lists or arithmetic is a candidate for a shared lemma.

## Worked example with a restricted oracle

Read [OracleAccess.lean](OracleAccess.lean) alongside this example. The intended source interface has `init` and `get`, and the adversary's only entry point has access to `{O.get}`. The [EasyCrypt source](OracleAccess.ec) and the Lean version can both be checked with the [validation commands](validation.md).

```easycrypt
module type Oracle = {
  proc init() : unit
  proc get(x : int) : int
}.
module type Adv(O : Oracle) = {
  proc run() : bool {O.get}
}.
```

The two parameterized oracles initialize distinct counters to different constants. Both `get` procedures return their input. The games run the adversary without calling `init`. The client observes its Boolean result. The proof also preserves equality of the two counters across the runs.

1. `theory_params` and the two `clone` commands produce distinct global names. `declare module D <: ADV {-A.O.c, -B.O.c}` excludes direct access to either counter.
2. `onlyGet` records the permitted oracle projection. Excluding direct access to a counter alone would still allow an adversary to call an initializer that changes the counter.
3. `equiv_proc` exposes the adversary call. `equiv_call (_ : …)` uses `onlyGet` to generate one oracle proof. `equiv_proc; equiv_auto` proves that `get` preserves the relation. The final `equiv_auto` handles the caller.
4. `Check` is a record. Its `run` procedure supplies the callback. `check_get` proves the restriction, so the final application `byequiv (switch_get(Check.run) check_get)` has no unproved access assumption.

In a scratch copy remove `include onlyGet in`. Compare the oracle goals. Merely adding bullets cannot prove the invariant for both initializers. Restoring the source restriction is the right repair. As a second check, change `Check.run` to call `O.init` first. The same concrete restriction proof should fail. Making the corresponding change in the EasyCrypt file causes the checker to reject `Check` at the game application.

For a real application compare `Sponge.HybridIRO.Exper_HybridIROLazy_LRO` and `HybridIRODist_dependsOnlyOn_f` in `SHA3/Sponge.lean`. Initialization still occurs in the enclosing experiment. Only the distinguisher's access is restricted.

## Call specifications and frames

- **Concrete lemma available.** Try `equiv_call (H)` directly. A record field and the callback that implements it can be different presentations of the same procedure. If the goal still exposes a view, inspect `module_norm` and the signature. Avoid reconstructing a module record just to match a lemma.
- **Pre-call values needed after writes.** Use `equiv_ecall` or `hoare_ecall` to instantiate a logical parameter from the pre-call state. For a value needed across several steps, capture it with `equiv_exists*`. Verify which side each expression reads.
- **Abstract adversary.** Start from the source invariant. Separate agreement on the adversary's state from the varying relation on oracle state. Include the globals that the call needs to preserve. Match the list of oracle subgoals against the procedure-specific access list. See [modules](modules.md).
- **Missing equality after a call.** Check whether the variable is written. A variable only read by a callee may be framed. An adversary can modify any state its interface permits. Check the source's freshness argument before changing an exclusion, the postcondition or the invariant.
- **Two games differ only after a bad event.** Preserve the good-case invariant, the direction of event implication and the side on which the bad flag is read. Check the losslessness premises generated by the up-to-bad rule. For [extra oracle exclusions](modules.md#2-which-globals-must-the-wrapper-cover), pass the proof explicitly with `(lossless := A_a2_ll)`. For an example see `BR93.pr_Game0_Game1` and the call on `Game1.r` and `Log.qs` in `BR93.lean`.
- **Failure probability over several procedures.** Use `fel` with one predicate per procedure in interface order. A predicate identifies calls that count towards the bound. Give an uncharged procedure the predicate `False`. Use the same predicate twice when both procedures draw on a shared budget. Prove the initial invariant, the sum bound, and for each procedure the probability bound, counter update, behavior on uncharged calls and persistence of the bad event. See `Strong_RP_RF.pr_PRFi_collision` for a shared budget and `tests/Logic/FelTest.lean` for distinct predicates.

## Eager sampling

For the equality case of EasyCrypt’s `eager [S, M.f ~ N.g, S : P ==> Q]`, check the order of the two programs first. The left runs `S` before the call. The right runs it afterwards. The two forms of `eager_proc` below apply to `ProgramDenotation.eagerR` with that same block on both sides, the same arguments and equality on the entire state and results. For a different invariant, use the corresponding rule from `Logic/EagerRhl.lean` or `Logic/EagerProc.lean`.

- For concrete procedures, use `eager_proc X using hS as result`. Choose the shared state `X` to cover the reads and writes of all three procedures. Supply the proof `hS` that the block stays within it. The tactic checks the two calls and opens a statement equivalence with a result local named `result` on both sides. Continue with `stmt_inline`, `equiv_case`, `equiv_exists*` and the ordinary relational tactics. See `FullEager.eager_get` in `GaudisCrypt/Lib/EC/PROM.lean`.
- For an abstract caller, use `eager_proc X using hS with hD.representable hdisj`. Here `hD` identifies the module and its oracle interface, and `hdisj` separates the caller’s private state from `X`. Apply `oracle_cases` and provide an eager proof for each procedure in interface order. See `FullEager.eager_D` and `FullEager.eager_D_RO`.
- If a draw depends on a local argument that a call preserves, try moving the draw past the call before inlining it. `FullEager.iter_perm2` uses this order so `stmt_swap` can verify independence from the call’s writes.

## Loops, branches and witnesses

For a two-sided `equiv_while (I)`, the body must reestablish the invariant and guard agreement. The other goal contains the prefix and a framed implication from the invariant and false guards at exit. Read that implication before strengthening the invariant. Distinguish facts about pre-loop inputs from facts about the changing variables. Use a one-sided variant when only one program advances.

For a list traversal, check `GaudisCrypt/Lib/EC/IterProc.lean` before unfolding the loop. Use `iter_inv` to preserve an invariant under each call and `iter_cat` to split a traversal. To reorder a traversal, first prove the two-call equivalence between `Iter.iter_12` and `Iter.iter_21` under agreement on the oracle globals and arguments. Apply `iter_perm` for two traversals or `iter1_perm` for a single call followed by a traversal. The remaining list fact is a Lean `List.Perm` proof.

At a loop exit use `ec_intros` for names chosen from the program or `ec_values` before an explicit `rintro` pattern. Simplify the guard to the actual data fact, such as `l = []` or `i = size bs`. If arithmetic unexpectedly sees two variants of the same index, inspect their types and convert reads together. See `SHA3/SpongeFun.lean` and `SHA3/SmartCounter/Handle.lean` at `PFf_Cf`.

With `stmt_if`, prove that both tests select the same branch before applying a synchronized branch proof. If the tests can differ, split one side or strengthen the preceding relation with a provable fact. When one case needs only a bad flag, use consequence to reduce the postcondition before running automation on a large invariant.

For transitivity, write both intermediate relations first. After `equiv_trans{1} { … } …`, the intermediate program occupies the right side of the first relation and the left side of the second. Its variables are drawn from side 1 and its explicit local declarations. For a local witness use `ec_witness σ₁ with n := n'`. For a global copied between memories use `ec_witness g₁ with M.x from g₂`. Check the composed postcondition before proving either hop.

## Distributional arguments

Use `equiv_rnd` to couple identical draws. For a reparameterized draw, name the forward and reverse functions and verify the direction against the goals. Prove the inverse laws on the required supports, the probability relation and the resulting postcondition. See the change of variables in `GaudisCrypt/Examples/Pedersen.lean`. When the source samples a list and the other program loops, look for a distribution lemma such as `DList.Program` and the `Sample.sample` and `LoopSnoc.sample` steps in `SHA3Security.Preimage.equiv_ro_iro`.

For a failure-event bound, identify the counter increment, query cap, first occurrence of bad and the precondition under which a charge is allowed. Check whether each branch increments, preserves the counter or makes the event impossible. Preserve the integer interval and cast into the probability domain at the same point as the source calculation. Check the zero-query case. The three sections of `SHA3/SecureRO.lean` show different charges for preimage, second preimage and collision.

Use `pr_rewrite` when an existing library theorem equates the two runs and the probability event is the same. See `Gext.Real_G2` for one equality applied to a result-only event and then to an event observing the final state. A theorem about the return distribution alone would not justify the latter step.

### Other worked probability proofs

| Problem | Example under `GaudisCrypt/Examples/` | What to reuse |
| --- | --- | --- |
| The source couples equivalent descriptions of a draw | `Dice4_6.lean`, `D4_Sample` | A residual equality of distributions can follow from `dinter_dexcepted`. For a pointwise proof first establish support and both masses |
| The source samples until a test succeeds | `Dice4_6.lean`, `D6_Sample`, and `WhileSampling.lean`, `Sample_lossless` | Check the first test, loop invariant, probability of progress and the distribution conditional on success |
| An exact bound splits over several events | `PIR.lean`, `Pr_PIR_s` and `Pr_PIR_s'` | Use `phoare_seq` with the event and its complement. Instantiate the four bounds in the order required by the rule |
| Equality of results follows by computing point probabilities | `VonNeumann.lean`, `SamplePair_Fair` | Use `bypr`, name the observed value independently of procedure locals, and select the event in `phoare_rnd` |

## Close residual goals

| Symptom | Next inspection |
| --- | --- |
| Large `smt` leaf | Extract hypotheses with `ec_prep`. Supply the relevant source lemmas to `smt_close [h₁, h₂]`, then separate data rewrites from arithmetic |
| A map lookup survives an update | Split on key equality, rewrite `FMap.get_setE`, and derive membership or nonmembership before simplifying the option |
| A pair equality hides two useful facts | Destructure the pair equality or use `Prod.mk.inj`. Check that both components use the same types |
| A list length or cardinality goal stalls | Normalize the index domain, establish sign and range conditions, then try `omega` for linear integer arithmetic |
| Probability arithmetic stalls | Distinguish real, nonnegative and extended nonnegative quantities. Prove finiteness or positivity before moving casts, division or inequalities |
| The source uses simplification to prove an implausibly strong fact | Check the selected branch, hidden assumptions and whether the context is contradictory. Trace the contradiction back to the source |
| A proof begins to manipulate raw program syntax | Compare the first differing goal, the declaration shape, call path and tactic imports. Capture a small reproduction before considering a tactic change |

When a new automation step closes a goal, remove obsolete follow-up tactics and recheck all branches. Keep meaningful comments about the source argument and the reason for each remaining difference.
