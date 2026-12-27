# Review of the EC-fidelity tactic layer (2026-11-12)

> This review records earlier versions of the tactics. For the current commands,
> see [Choosing an automation tactic](../Automation.md).

Scope: `GaudisCrypt/Logic/` as used by the pilots (the EC-fidelity port of SHA-3, then in
`GaudisCrypt/Examples/SHA3/Pilot/`; promoted to `GaudisCrypt/Examples/SHA3/` on 2026-11-15, and
the file paths below are the promoted ones)
(about 28k lines, 96 files, about 100 commits since 1 November).

Method: three independent reviewers read the code, the original [transfer guide](../../.agents/skills/ec-transfer/SKILL.md), the
pilots and the git history, one area each, without being given any conclusions. Nothing was
built or run; claims are from reading, with inferences marked in the per-area notes below.
Section 5 is the first-hand list from the porting sessions, kept separate.

## 1. Verdict

The question was whether fixing one failing proof at a time converges. It does not, in three of
the four parts of the layer:

| Part | Converging? | Why |
|---|---|---|
| Statement rewriting (inline, swap, wp, splitwhile, unroll, the judgment registry) | Yes | One shared model, documented, the inliner has real output tests |
| Closers (`auto_close`, `smt_close`, `*_auto`, `sp`'s conditions) | No | No normal form for reads; a 29-step heuristic script whose output is consumed by position |
| Rules (`call`, `while`, `conseq`, `sim`, `rcond`) | No | Each rule has its own frame, dispatch and fallback; failures are silent |
| Modules, `glob`, frames | No | A concrete module has no record of its variables; each tactic re-derives them |

The semantic core underneath (footprints, the judgments, the rule lemmas) is not in question.

## 2. What all three reviews found independently

1. **Failure is silent.** A step that does not apply is skipped (`try`), or a weaker rule is used
   instead (`catch`), or a variable is dropped from a frame. The result is a sound goal that
   cannot be proved, discovered later in a closer. Examples: 12 `try generalizeReads … catch`
   sites; `equiv_call` falling from the framed rule to the frameless one on any exception;
   frame builders dropping a variable they cannot prove kept.
2. **Nothing pins behaviour.** Outside `InlineTest`, tests are small proofs that close; none
   fixes a tactic's goal count, order, tags or shape. The closers have no tests at all. The
   regression suite is the pilots, at minutes per file.
3. **One concept, several implementations.** Reads: about nine spellings and four notions of
   "the same read". Frames: four or five builders on three semantics. "The variables of M": six
   derivations. `equiv_call`: eight syntaxes in five files. Skip-and-generalize: five variants.
4. **Their first recommendation is the same: tests that pin output, before any redesign.**

## 3. Findings by area

### Closers and reads
- The same read can be `eval` with the state in an instance argument, `(Getter.mk …).get σ`,
  `x.get σ`, `X.get σ.globals`, `X.intoGlobal.get σ`, a read through a write or a renaming, or a
  generalized variable. Six partial normalizers exist; the target form is stated in one
  docstring and checked nowhere.
- `auto_prep` grew from about 10 to 29 `try` steps in five days, each added for one gap. About
  65 hand proofs consume its output by position (`rename_i` lists of up to 44 names) or by
  typed patterns.
- Results depend on whether a name is accessible, on context order, and on ambient hypotheses.

### Rules
- Frames are best-effort: the rule collects what the postcondition reads and tries to prove
  each variable kept. EasyCrypt keeps everything the code does not write.
- Positions: `ecGroups` is a sound model for resets but is re-derived in five places and not
  applied by `sim n m`, `stmt_sp n` or `stmt_wp k`.
- The inliner's output contract (callee locals named per side, parameter assignment, resets) is
  not specified, and downstream tactics compensate case by case.
- Old and new forms coexist (`equiv_if`/`stmt_if`, `equiv_while_raw`/`_noframe`), also inside
  the pilots.

### Modules, `glob`, frames
- `glob M` of a concrete module means different sets in conditions, in `{-M}`, in the abstract
  call with `bad`, in `fp_disjoint`'s hook and in `globTuples`' hook.
- `Logic/GlobWrites.lean` (lower bounds, added this week) exists only because `glob` of a
  concrete module is the footprint's getter and has to be turned back into variables. It does
  not cover functors (Gext GAP 8), variables only read, or modules that read more than they
  write.
- Hidden state: two process-global caches, one of which caches failures with no scope check; a
  hook installed only if a later file is imported; two elaborators for `fp_disjoint` chosen by
  import order. (Editor staleness from the caches is an inference, not tested.)

## 4. Recommended plan

Stop adding special cases. In this order:

**Phase 0: make changes visible (2–3 days, low risk).**
- Golden tests: one minimal goal per tactic and per gap already fixed, pinning goal count,
  order, tags and printed goal (`#guard_msgs`). About 30 for the closers, about 40 for the rules.
- Every pilot in the build, including unfinished ones (a second target next to the barrel), so
  no file is outside the check.
- Report instead of swallow: a frame that drops a variable the postcondition reads, and a rule
  that falls back to a weaker one, say so.

**Phase 1: reads and closers (about 1–2 weeks).**
- One normal form for reads, one normalizer, and a checker at the exit of every judgment
  tactic, so a violation fails where it is produced.
- A closer in two phases with a contract: (A) resolve frames and `glob`, generalize all reads,
  fail if a state survives, with deterministic accessible names; (B) pure closing.
  This replaces `auto_prep`'s script and the positional `rename_i` proofs.

**Phase 2: modules and frames (about 2 weeks, the largest change).**
- The `module` command records, per procedure, read variables, written variables and abstract
  callees, and proves the bound once.
- `glob` defined syntactically (the recorded variables, joined with the `glob`s of module
  arguments); the footprint only as its soundness proof. A declared module carries a region
  above its footprint. No lower bounds are then needed; `GlobWrites.lean` and Gext GAP 8 go away.
- One write-based frame function shared by `call`, `conseq`, `while`, `sim` and `swap`.

**Phase 3: rules (about 1 week).**
- One `equiv_call` front end that picks exactly one rule from a table; weaker rules only under
  explicit names. One statement-view API behind every position argument. Inliner output in
  EasyCrypt's shape (names chosen per side).

Decisions this needs:
- Phase 2 reverses the choice recorded in `notes/SHA3/GlobGranularity.md` §5 (2026-11-01) and
  touches `Syntax/ModuleSyntax.lean`; it needs Dominique's agreement.
  (2026-11-13: Dominique prefers not to take over EC's `glob`; a smaller form is on trial, see
  "Step 4, tried another way" in §6.)
- Whether the port pauses for Phases 0–1, or continues in parallel with manual proofs wherever
  a closer misses.

## 5. First-hand observations from the porting sessions (not independent)

- On 2026-11-12 three changes to shared closers each made one new proof pass and broke proofs
  in other pilots (`Gconcl`, `Handle`, `SecureRO`, `SecureORO`, `SHA3Indiff`); one of them (a
  tuple rule in `subst_reads`) was taken out again the same day.
- Commit `a2601fb` went in with `SHA3Indiff.lean` broken: that file is outside the barrel,
  so the full build did not see it.
- The one change that was a real bug fix (`hoare_auto` generalizing reads before simplifying
  reads through writes) still changed goal shapes in two older pilots, because nothing pins
  what `hoare_auto` leaves.
- Where the closers miss, the manual proofs are short (a lemma application and `omega`), but
  they depend on hypothesis positions or on how a read is spelled.

## 6. Progress

### Step 1 done (2026-11-13): golden tests

66 tests in `Logic/ECAutoTest.lean`, `ECCloseTest.lean`, `ECRulesTest.lean`, `ECCallsTest.lean`,
all in the barrel; `scripts/update_golden.py` refreshes the expected text (it compiles under the
lakefile's `leanOptions`: a bare `lean` prints goals differently from the build).

### Step 2 done (2026-11-13): fallbacks report

`Logic/ECReport.lean`: `ECReport.fallback` (a warning; an error under `set_option ec.strict
true`) and the trace classes `ec.frame`, `ec.rule`, `ec.close`.  Converted: the un-generalized
reads (11 sites), the four rule fallbacks (`equiv_call H`, `equiv_call (_ : ={x})`,
`equiv_call (_ : … ∧ I)`, `sim`'s call), a nested failure that was logged next to a goal with a
`sorry` inside (now an exception), `rcond`'s unrolling (only on a loop); frames trace what they
keep and drop.  The frameless call rule has a name, `equiv_call_frameless`.

Measured on the full build (2841 jobs, green):

| Fallback | Fires | Where |
|---|---|---|
| Reads not generalized (the goal stays about states) | 81 | mostly `hoare_auto`, `phoare_skip`; 14 files |
| `sim`: no equality set for a call, all globals asked equal | 11 | `IndifRO_is_secure.lean` |
| `equiv_call (_ : ={x})`: frameless rule | 3 | `Sponge.lean` (2), `SmartCounter/ConcreteF.lean` (1) |
| `equiv_call H`, `equiv_call (_ : … ∧ I)`: weaker rule | 0 | |

75 of the 95 are in pilot files.

All 81 un-generalized reads report the same failure (`generalize`: result not type correct).
Traced on one of them (`SecureRO.lean:292`): a `decide (…)` whose `Decidable` instance
spells the read differently from the visible one; `norm_decide` first makes every read generalize
and the state disappear.  The relational `skip` (`equiv_skip_ec`) normalizes these instances
before generalizing; the Hoare and pHL paths do not.  The other 80 were not traced.

Not done from the inventory: the trace of `sp`'s choice of precondition form; letting errors
other than "no progress" through the best-effort simplifications (about 12 sites); keeping the
underlying error in reworded ones (about 8).

### Requirements for step 3 collected so far

1. The read normal form includes canonical `decide` instances, and it is applied on every path
   (Hoare, pHL, relational) before the reads are generalized: this alone accounts for the 81.
2. Changing that in place alters about 80 goals at once: the new closer goes in under a new name,
   pilots migrate file by file.
3. `sim`'s call case needs the write-based equality set (11 sites pass today only because their
   preconditions give all globals equal).

### Step 3, first two pieces (2026-11-12): the read normal form, `ec_skip`, `ec_auto`, `ec_intro`

`Logic/ReadNorm.lean` states the read normal form (atoms `x.get σ` / `X.get σ.globals`, no
expressions around reads, no reads through writes, canonical `decide` instances, regions of
variables read as variables) and has the one normalizer (`ReadNorm.normalize`: the existing four
steps, all of them, in one order), a checker (`ReadNorm.offenders`) and the strict skip:

    ec_skip     -- EC's `skip` on hoare / phoare / equiv; an error if a state survives

`Logic/ECAutoStrict.lean` builds EC's `auto` on it, for the three judgments:

    ec_auto     -- wp (and `rnd` on a relational judgment), then `ec_skip`, then the trivial closers
    ec_intro    -- the generalized values into the context under their own names

Old tactics (`hoare_auto`, `phoare_auto`, `equiv_auto`, the `*_skip` variants) are unchanged.
Golden tests: `Logic/ReadNormTest.lean`.

Trial migration, `SecureRO.lean`: its 13 sites where `hoare_auto`/`phoare_auto` left the
goal about a state are now `ec_auto`.  All 13 generalize (no other cause than the `decide`
instances turned up in this file).  The hand steps after them changed from

    intro τ h;  … (RO.m.get τ.globals) … ((localVarLens "x" «from»).get τ) …

to

    ec_intro;  intro h;  … m1 … x …

i.e. they name values, not reads of a state.  The file has no fallback warning left.

Second file, `SecureORO.lean` (19 sites): 18 generalize as they are.  The 19th, the
`skip` after a `phoare_call`, showed a second cause: an `if … then … else` whose instance is not
synthesized (`instDecidableAnd` over a classical part) and still spells the read through the
state the call rule built.  `ReadNorm.normInst` now re-makes the instance of every `decide` and
`if` along the instance's own structure (golden test "The instance of an `if`").

Remaining pilots (`Gcol` 7, `Gext` 12, `Handle` 6, `ConcreteF` 3): 28 sites, all generalize
with the normalizer as it is; four hand steps are closed by `ec_auto` itself.

### Step 3, third piece (2026-11-13): strict mode in the pilots

`set_option ec.strict true` at the top of every pilot that uses the tactic layer (12 files).
It means two things:

* a fallback (`ECReport.fallback`) is an error, not a warning;
* a goal that an old rule or closer leaves about the states (`while`/`if` exits, side goals,
  `hoare_auto`, the `*_skip`s) and whose reads do not generalize gets its instances normalized
  (`TacticMisc.normInst`) and is tried again.  A goal whose reads generalize as they are is not
  touched (normalizing at every exit timed out in `SmartCounter/Gconcl.lean`).

Files without the option behave as before.  The option is switched off, in the source, at the
six places where a rule falls back today (`set_option ec.strict false in …`):

| Where | Fallback |
|---|---|
| `IndifRO_is_secure.lean` (3 `sim`s, 11 calls) | no equality set for a call, all globals asked equal |
| `Sponge.lean` (2), `SmartCounter/ConcreteF.lean` (1) | `equiv_call (_ : ={x})` on a concrete callee: frameless rule |

Pilot check green.  Un-generalized reads left: none in the pilots; 12 in first-port files the
pilots import (`SmartCounter/Gconcl_list` 7, `SmartCounter/SLCommon` 2, `SmartCounter/ConcreteF`
1, `Lib/EC/Strong_RP_RF` 2), which stay on the old behaviour.

Still to do in step 3: `auto_prep`'s script and the positional `rename_i` proofs (the closer in
two phases); deleting the old skip variants needs the first-port files above migrated or retired.

Seen while migrating, changed on 2026-11-14 (below):
- The generalized values were named after the variable's last name component, numbered on a
  clash: with a memory `m` in the context `RO.m` was `m1`, and the local `m1` then `m11`.
- `ec_skip` printed a place under a binder with a loose index (`#1`).

### Step 3, fourth piece (2026-11-14): names, and the closer on values

Decided with Denis on 2026-11-13: no bulk rewrite of the 69 `auto_prep` sites of the pilots
(11 of them followed by `rename_i`; the rest go on with `refine`/`exact`/`simp`).  They stay on
the old tactics and move only when edited.  New proofs use the strict tactics.

* **Names** (`TacticMisc.readValueNames`): the variable's name; where it is taken (context, or
  another read) a module's variable is named with its module, `RO_m`, `RO_m₁`.  A name no longer
  depends on a number for the usual clash (a memory `m`, two modules' `m`).  Golden tests in
  `Logic/ReadNormTest.lean` ("The names of the values").  `SecureRO.lean` and `SecureORO.lean`
  followed (`m1` → `RO_m`, `m11` → `m1`).
* **`ec_skip`'s message** names a place under a binder with the binder's variable.
* **The closer on values** (`Logic/ECProgress.lean`, tests `Logic/ECProgressTest.lean`):
  `ec_values` (a goal `∀ σ, P` about states: every read a value, an error if a state survives),
  `ec_prep` (`ec_values`, then the steps of `auto_prep` that are logic: introduce — values under
  their names — take apart, substitute, simplify the tests), `ec_progress`, `ec_close`.  No step
  after `ec_values` looks at a state.  This is the two-phase closer of the plan, under new names;
  `auto_prep`, `auto_progress`, `auto_close` are unchanged.

What stays open in step 3: deleting the old skip variants and `auto_prep` (their users are the
first-port files and the pilot proofs written before 2026-11-13).

### The port on the strict tactics (2026-11-14): `SmartCounter/Gconcl_list.lean`, section `Ideal`

Six lemmas of `Gconcl_list.ec` (lines 334–964: `Ideal_equiv_valid`, `ideal_equiv2`,
`Ideal_equiv3`, `equiv_L3_L4`, `equiv_L4_ideal`, `equiv_ideal`), about 440 lines of EC script,
written on the new tactics only.  The numbers, against the one lemma of the file written before
(`ideal_equiv`, on the old tactics):

| | `ideal_equiv` (old tactics) | the six new lemmas |
|---|---:|---:|
| `-- EC:` blocks | 39 | 203 |
| `equiv_auto` / `hoare_auto` | 55 | 0 |
| `ec_auto` | — | 210 |
| `auto_close` / `auto_progress` | 27 | 0 |
| `ec_close` / `ec_progress` | — | 112 |
| `auto_prep` + `rename_i` | 3 + 6 | 0 |
| `ec_prep` (before a hand step) | — | 37 |
| `smt_close` | 21 | 12 |
| tactic fallbacks (strict mode) | 0 | 0 |
| `sorry` | 0 | 0 |

What this shows:

* **No positional proof**: not one `rename_i`.  A hand step names values (`x₂`, `F_RO_m₂`) and
  takes hypotheses by type (`‹inv_L_L3 _ _ _›`).
* **Every position of EC's script is EC's** (`rcond`, `wp n m`, `rnd{1}`, `seq`, `splitwhile`,
  about 90 position-taking steps), after one fix (`stmt_splitwhile`, below).
* **Hand steps are EC's `smt` calls**: where EC writes `smt(lemma1 parse_valid …)` the port
  applies those lemmas by hand, a line or two each.  `smt_close` was tried once per kind of goal
  and kept where it worked (12); with `parseK`-like hints it fails on an unknown free variable
  (`ec_instances`, known).

Changes to shared tactics made on the way, each with a golden test and none to make one proof
pass that the tactic's specification did not already promise:

| Change | Why | Test |
|---|---|---|
| `equiv_call (_ : ={glob M₁, …})`, only `glob`s, declared callee | had no rule (an error) | `ECCallsTest` |
| `ec_prep`: `(x, y) = e` ↦ `x = e.1`, `y = e.2` | what EC's `sp` leaves for `(x, y) <- e` | `ECProgressTest` |
| closer: states bound further in become values | `while`/`conseq` final memories were introduced as states | `ECProgressTest` |
| closer: reads of a memory in the context become values | the other side's memory in a one-sided `rcond` side goal | `ECProgressTest` |
| value names: module further out on a clash | `F.RO.m` and `F2.RO.m` were `RO_m`, `RO_m1` | `ReadNormTest` |
| `stmt_splitwhile` re-associates | the two loops were one block: positions after it off by one | `ECLoopTest` |

Gaps found and not fixed (worked around in the proof, listed in the pilot's header as GAP 3–7):
`glob M` of a concrete module in a `while` invariant stays a region; `equiv_conseq`'s frame over
a procedure that writes nothing; EC's `call (: I)` on two different concrete procedures has no
one-condition form; the frame of a call is the module's, not the procedure's; `hoare_conseq` and
the Hoare `while` have no frame.  The last three are rule gaps of the kind of step 5.

**Section `Real` (2026-11-13).**  The port did not need new declarations to go on: what stopped
`equiv_sponge` was the first port's alias `P` (`abbrev P : BlockSponge.PRIMITIVE := Perm`), which
`inline*` does not open.  EC's `module P = Perm` is an alias EC itself unfolds, so the statement
is written with `Perm`, with one `module_subtype` for `SqueezelessSponge(Perm)`, and
`glob P` as `Perm.m, Perm.mi` (GAP 3, as for `IF`).  Step 4 (`glob`) would turn the two maps
back into `glob P`; nothing else of section `Real` waits for it.

`equiv_sponge` (EC lines 1100–1434, 335 lines) is done on the strict tactics: 45 `-- EC:` blocks,
28 `ec_auto`, 29 `ec_close`/`ec_progress`, 6 `ec_prep`, 3 `smt_close`, no `rename_i`, no fallback,
no `sorry`.  The leaves `ec_progress` leaves are closed by hand with EC's lemmas (`smt_close`
was tried on four: three closed, one failed and is by hand).  What is new in it:

* EC proves the same five facts on `Redo.prefixes.[take (i+1) p <- v]` in both branches of the
  permutation's test (by `smt` and by hand, about 50 lines), and the fact "this prefix of
  `format p (i+1)` is known" at each `rcond` of the two inner loops.  Here each is a lemma stated once before
  the theorem (`absorb_*`, `squeeze_known_*`), and the leaves are one `exact` each.  This is the
  one place where the Lean proof is not EC's line for line; EC's lines are kept as comments.
* `Lib/EC/ListLemmas.lean`: EC's `List` lemmas the script cites (`take0`, `take_le0`,
  `take_oversize`, `size_take`, `nth_take`, `size_cat`, `size_nseq`, `nth_nseq`, `take_cat`,
  `last_cat`, `last_nseq`, `nth_last`, …), with EC's names and statements.  They were missing, or
  in first-port files under other names (`size_take'`, `nth_take_of_lt`).
* Gaps (pilot header, GAP 8–10): two states known equal by components only after `sp` over a
  pair assignment; the guard of a split loop `(a && b) = true` left as it is by the closer (third
  lemma where this costs a `simp only … at *; omega`: a candidate for `ec_prep`'s set, with a
  golden test); no `seq` on a Hoare triple; `splitwhile`'s condition does not see a variable
  that is only in the conditions; a goal prints as the plain term right after `sp`.
* No shared tactic was changed for this lemma.

`squeeze_squeezeless` (EC lines 1493–1744) and `pr_real` complete section `Real`:
35 `-- EC:` blocks, 32 `ec_auto`, 24 `ec_close`/`ec_progress`, 7 `ec_prep`, no `smt_close`, no
`rename_i`, no fallback, no `sorry`.  The same pattern as `equiv_sponge`: five plain lemmas for
facts EC proves inline at each use (`INV_Real_known_step` stands for a seven-line script EC
repeats five times).  One new gap: `inline*` leaves `Sponge(Perm)`'s calls of the permutation
behind the first port's `PRIMITIVE.view` (`Flatten.moduleStep?` keeps a record of another module
type closed, for the first port's proofs), so the proof has one bridge line,
`simp only [P_view]`.  The fix is an opt-in option of `inline` for the pilots, with a golden
test; it touches `Logic/Inline.lean` (a rebuild of everything), so it waits for a batch with
GAP 9 (`ec_prep` on split-loop guards) and the Hoare `seq`.

**Sections `Real_Ideal`, `Real_Ideal_Abs` (2026-11-13): what waits, and for what.**
`A_lossless` and `Neg_D_lossless` are done (EC's scripts, `phoare` tactics).  The rest waited for
three things, none of them a proof step:

* `concl` applied `Gconcl.Real_Ideal` to `A(D)` and waited for step 4: **done**, see "Step 4,
  tried another way" below.  `neg_D_concl`, `Inefficient_Real_Ideal` and the final `Real_Ideal` now wait
  only for the two lemmas below (`concl (Neg_D(D))` is the same application, with the region
  `glob D`).
* `Real_lossless`: EC's `call (: invm Perm.m Perm.mi)` on the abstract `D` in a `phoare … = 1`
  goal.  `phoare_call` has the rule for lossless oracles only.  (The first port avoided the
  invariant: `Perm.f` is lossless unconditionally; that is not EC's script.)
* `Ideal_lossless`: loops followed by sampling code in `phoare … = 1`; EC's `auto` passes the
  code after the loop, our `phoare` tactics have no such step.  One of its three oracles is done
  in a draft (not in the file).

Independent of all three: section `Simplify_Simulator` (EC l. 2008–2195).  Its local clone
`IRO2` is declared in the pilots' style (`global_var`s, where the first port has a lens
parameter with eighteen disjointness hypotheses); `L` is an alias.  `equal2` is done (EC's 25
lines; three new gaps, 14–16: `glob D` past initializations after `skip`, EC's bare `conseq`,
`sim` over differently named locals).  `equal1` (75 lines) and `Simplify_simulator` are done
(2026-11-13).  `equal1` follows EC's script; the fact EC derives inline three times is one plain
lemma; EC's proof that the last query is already sampled (`splitwhile`, two `rcond`s and `seq` on
a Hoare triple) is a loop invariant here, since there is no `seq` on a Hoare triple (GAP 9).
`Simplify_simulator` is EC's two lines, with two bridges from the alias `L` to the first port's
module `L D`, which `RO_LRO_D` takes (E5).

**`Gconcl_list` complete (2026-11-13).**  The last five lemmas, none needing a new tactic:
* `Ideal_lossless`: GAP 13 was not a missing step.  EC's `auto` passes the sampling behind the
  loop; `phoare_auto` does too and leaves `cdistr.expected fun _ => 1` as the postcondition,
  which `simp only [cdistr_expected_one]` turns back into `1` before `phoare_while`.
* `Real_lossless`: hand-closed (GAP 12 stays).  EC keeps `invm Perm.m Perm.mi` through the call
  of `D`, because EC's permutation samples losslessly only under it; here `Perm.f`, `Perm.fi`
  are lossless in every state, so the call is EC's `call (: true)`.
* `neg_D_concl`: `concl` applied to `Neg_D(D)` with the region of `D` (the second use of the
  region form).  Since 2026-11-20 EC's script with `AdvAbsVal` (GAP 17 closed).
* `Inefficient_Real_Ideal`, `Real_Ideal`: EC's lines.
All of section `Real_Ideal_Abs` and the last section declare `D` with a region, since
`SHA3Indiff` applies `Real_Ideal` to `LowerDist(Dist)`.

**Step 4, tried another way (2026-11-13): no syntactic `glob`; a region where `glob F(A)` is
needed.**  Dominique's concern: EasyCrypt's `glob` system may be inconsistent, and taking it over closely
is dangerous; where `glob F(A)` is needed, write `glob F` and `glob A` explicitly.  A lemma about
a module variable `D` cannot have `glob D` rewritten at its use, so the lemma takes it as a
parameter: `declare module D <: T {-…} with glob R` declares a region `R` above `D`'s footprint,
restricted like `D`, and `D_ll` restricts its oracles against `R` (`{-R}`).  The application to
`A(D)` gives `R ⊔ C.c.footprint`.  Every region is checked against the footprint by a proof;
nothing is read off EasyCrypt's `glob`.  This is exception E14 in the pilots
(`notes/SHA3/Exceptions.md`).  If the trial is kept, Phase 2's "`glob` defined syntactically"
is dropped.

What it took:
* `Logic/FootprintSolver.lean`: the class `Footprint.Restricted R S`, read by `fp_disjoint` as a
  restriction hypothesis; one more rule (an abstract module against a region).
* `Logic/DeclareModule.lean`: the command, `{-R}` in restrictions, the weakening instances (as a
  declaration's), `Footprint.FinitelySupported.glob`.
* `Logic/ECCallUpto.lean`: the up-to-bad call states `D_ll` against the region of a module that
  has one (`Module.ECGlob`); for every other module the goal is as before.
* Golden tests in `Logic/ECCallsTest.lean`.
* The pilots: two lines in each of six sections (`SLCommon`, `ConcreteF`, `Handle`, `Gext`,
  `Gconcl`, `Gconcl_list`), one instance generalized (`D'(D)`), one added (`A(D)`), no proof
  changed.  `concl` is EC's five lines; the region is written at the one application.

Still to come with the same form: `SHA3Indiff`'s `security` (`Real_Ideal` of `Gconcl_list` at
`LowerDist(Dist)`), `SHA3Security` (three `SHA3Indiff (DSetSize(…(A)))`, one
`Sponge_coll_resistant`), `SHA3OSecurity` (three), `SHA3_OIndiff` (one).

**The batch of rule fixes this port has collected** (each small, each with a golden test; the
first needs a full rebuild, so they go together):
1. `inline`: an option to open a record of another module type (GAP 11).
2. `ec_prep`: the guards of split loops, `(a && b) = true/false`, and `decide p = !false`
   (GAP 9; met in three lemmas).
3. `equiv_conseq` without a specification, EC's `conseq=> />` (GAP 15).
4. `skip`: `glob D` past writes outside `D`, as `sp` does (GAP 14).
5. `seq` on a Hoare triple (GAP 9); `splitwhile` reading the conditions' variables (GAP 10).
6. `phoare_call` with an invariant on an abstract module (GAP 12; `Real_lossless` is
   hand-closed without it).  (GAP 13 needed no step: `phoare_auto` and one rewrite.)
7. `smt_close`'s unknown free variable in `ec_instances` (GAP 2).
8. `sim` over differently named locals (GAP 16); pair states equal by components (GAP 8).
   **First half done 2026-11-21**: `sim`'s third loop attempt pairs the locals at corresponding
   positions of the two loops (`loopInvPairs`, EC's equality set of pairs; an EC probe showed
   EC's inliner also renames per side and its `sim` relates them).  The invariant is an
   equality set (pairs, the same-name variables the loops need, the equalities of the relation
   after them), not that relation.  Closed: Gconcl_list GAP 16 (both sites), SHA3Indiff GAP 2,
   two of SHA3_OIndiff's three.  Open: a relation after the loops that relates differently
   named variables through terms (`f x0{1} = f x1{2}`, SHA3_OIndiff's third site), which EC's
   `sim` leaves as its goal.  Also fixed: the `sim` elab ran outside the goal's context
   (`withMainContext`), so a relation mentioning intro'd locals failed silently.
9. EC's theory `AdvAbsVal` (`Neg_main`, `Neg_A`, `Neg_A_Pr`, `Neg_A_Pr_minus`): a small library
   file; needs `proc *` and `Pr[mu_not]` (GAP 17).  **Done 2026-11-20** (`Lib/EC/AdvAbsVal.lean`;
   `proc *` is `equiv_proc_to_stmt`, `Pr[mu_not]` is `Pr_mu_not`; on the way: procedure modules
   typed by an abbreviation, `byphoare Hl` with `Hl : islossless p`, `fp_disjoint` against `⊥`).
10. From `Sponge.lean` (its GAP 2–5): EC's path for a callee inside a library procedure;
   reads through a discarded call result in the strict `auto`; the oracle goals of an abstract
   call in the module's own procedure names, and only for the procedures the module type's
   `{…}` allows; `equiv_conseq H` closing its implications.

11. From `Sponge.lean`, the second half of `HybridIRO` (its GAP 6–13): the strict `auto` on a
   one-sided loop body whose invariant reads the other memory, and on a `skip ~ skip` goal with
   `bs{1} = take n1 bs{2}` next to `={bs}` (both run out of recursion depth); the frame of a
   one-sided loop's exit goal covering what the invariant reads; `transitivity N (…) (…)` on
   procedures as a tactic (the rule is `prhlProc_trans_ec`); a first-port fact about
   `X.f.procedure` fitting `equiv[ X.f ~ … ]`; `={bs}` in a condition of `equiv_trans` when
   the goal's two sides have a `bs` of different types; `sim` through an inlined call that
   copies its parameters and has a loop; `omega` on a guard's read against the invariant's.
   **EC's `call (: ={x…} /\ I)` on two different concrete callees done 2026-11-21**
   (`Logic/ECCallUpto.lean`): their judgment as a goal; Gconcl_list GAP 5, 18 sites in EC's
   one condition.  Golden test in `ECCallsTest` (`Once(Inc) ~ Once(Inc2)`).
   **The strict `auto`'s recursion depth done 2026-11-21**: a closing attempt that hits a
   runtime limit (`maxRecDepth` in `simp_all`) is caught (`tryCatchRuntimeEx`; `try` does not
   catch it) and leaves the goal (Sponge GAP 6, SHA3Security GAP 5).  Golden test in
   `ECProgressTest`.
   **Frames by writes done 2026-11-21**: `equiv_call`'s and `equiv_conseq`'s frames keep what
   the callee does not write (`Module.Proc.frame_lens_writes`, `Stmt.Keeps.call_writes`, by
   `writes_keep` on the callee's body when the footprint test fails); the call rule's frames come
   before the callees' postcondition (`simp_all` rewrites a premise with earlier ones only).
   Closed: Gconcl_list GAP 4 and GAP 6, Gext GAP 5.  Golden tests in `ECCallsTest` (`Peek`).
   `set_option ec.frameWrites false` turns it off (Gext: 3m55s with it, 4m32s without).
   **Frames by writes through an abstract call done 2026-11-21**: `equiv_conseq`'s frame keeps a
   global across `A(O).f` (`A` declared) when `A`'s restriction excludes it and every oracle
   procedure's writes keep it (`Stmt.Keeps.call_app_writes` from `Module.hoare_app_inv`;
   `ECConseqFrame.callAppWrites`).  For SHA3Security and SHA3OSecurity GAP 8.  Golden test in
   `ECCallsTest` (`Run(Peek, A)`, with and without `ec.frameWrites`).
   **Closer batch from the gap triage done 2026-11-22**: `ec_progress` reads the memories'
   equation `sp` leaves (`X.set v (… x) = Y.set w (… y)`) for a read of both memories
   (`mem_eq_read`; `mem_eq_reads` in `ec_prep` before the reads become values); `ec_prep` puts a
   pair back together from its components (`pair_ext_hyps`); the strict `auto` reads `glob A`
   past other modules' writes (`touched_set_of_le_compl`) and through a discarded result
   (`Setter.throwaway_set`, in `ReadNorm` only: the older tactics' hand proofs in `PROM` keep
   it).  Closed: SHA3Security GAP 2, 7; SHA3OSecurity GAP 4; Sponge GAP 3, 12; Gconcl_list
   GAP 14; ~60 hand steps gone.  Tests in `ECProgressTest`, `ECCallsTest`.
   **`equiv_conseq H` closes its logic side goals done 2026-11-22**: `pre`/`post` closed when they
   are logic alone (`simp_all`; equal arguments give equal parameters), else left; errors in the
   attempt are exceptions, a closed goal has no `sorry`.  Sponge GAP 5 closed (`conseq_side`
   gone).  Test in `ECConseqTest`.
   **Lossless distributions done 2026-11-22**: `@[ec_lossless]` facts `d.expected (fun _ => 1) = 1`
   (`Logic/ECLossless.lean`) are read by `phoare_auto`, `equiv_auto` and the strict `ec_auto` after
   samplings (`lossless_simp`: only those rewrites, `Simp.neutralConfig`; in `ec_prep` it broke
   hand proofs, so not there).  Gconcl_list GAP 13 closed, GAP 2 narrowed to two `conseq`
   postconditions.  Test in `ECAutoTest` (`dzero`).
   **`sim` through loops with EC's exit frame done 2026-11-21**: a fourth loop attempt, the
   equality set of what the loops write (`loopInvEqWritten`) under `prhlStmt_seq_while_ec`'s
   frames (`ECSim.simWhileHook`, set by `Logic/ECWhileRel.lean`): the relation after the loops may
   relate kept variables of different names (SHA3_OIndiff's third site, now EC's `sim`).  Test in
   `ECLoopTest` (`f §s{1} §x{1} = f §s{2} §y{2}`).
   **The exit frame done 2026-11-21**: `equiv_while{i} I V` frames what the postcondition or the
   invariant reads (`Logic/ECWhileRel.lean`; golden test in `ECWhileRelTest`).  The conjuncts
   added for it are gone (Sponge GAP 7, SHA3Security GAP 4).

**Added without waiting for the batch** (new names in new files, no existing tactic touched):
`equiv_conseq (: P ==> Q) _ (: P₂ ==> Q₂)`, EC's `conseq (_ : P ==> Q) _ (_ : P₂ ==> Q₂)`
(`Logic/ECConseqHoare.lean`, rule `prhlStmt_and_hoare_right`, test
`Logic/ECConseqHoareTest.lean`); used once, in `HybridIROEager_f_BlockIRO_f`.  In the same
file, `equiv_conseq_pre H`: EC's `conseq H` on procedures with `post` under the precondition
(rule `prhlProc_conseq_pre`); used once, in `HybridIROEager_BlockIRO_f`.  In the batch,
`equiv_conseq H` itself should state `post` so, and the side goals over parameters and results
should come in read normal form at the plain types.

Also added (2026-11-14, `Logic/ECProcInv.lean`, test `Logic/ECProcInvTest.lean`):
`equiv_proc (I)`, EC's `proc (I)` on an abstract procedure (a declared functor with one
procedure by the rule of `equiv_call (_ : I)`; any other by a rule tagged `@[proc_inv]`), and
`equiv_conseq_frame H`, EC's `conseq H` on procedures with EC's frame (rule
`prhlProc_conseq_frame`), which reads the goal's procedures off their module views, recognises a
procedure named differently from `H`'s by its body, and closes the implications that
simplification closes (with `={glob A, glob B}` giving `={glob B}`).  In the batch:
`equiv_conseq H` should become this one; `fp_disjoint` should find the finite support of a join
of regions itself (the tactic hands it over, `withFiniteRegions`); a concrete procedure's
footprint should be read off its code also for the first port's lens-parameterised modules (now
`@[fp_bound]` lemmas by `fp_module`).

The same file gives EC's `call (_ : I)` on a procedure with a rule
(`equiv_call (_ : ={glob M, …} ∧ I)` on a simulator's `init`, by `SIMULATOR.call_init`).  Two
more items for the batch, from the last lemmas of `Sponge.ec`: `sim` should take an equality set
made of a `glob` region and variables (GAP 15 of `Sponge.lean`; it needs "equal on a
region and on a variable outside it" as "equal on their join"), and `swap` past a procedure
whose oracle list is a hypothesis about its behaviour needs a semantic check, not the footprint
of its code (GAP 14).

## The final section of `Sponge.ec` (EC l. 1913–2163): decisions (2026-11-14)

The three questions below were decided as follows.
1. and 2. **One hypothesis**: the section assumes `SIMULATOR.Representable BlockSim` (the first
   port's exception E2), which is EC's module type with its oracle lists: `init` calls nothing,
   `f` and `fi` call `F.f`.  The init equation alone was not enough: no abstract call rule
   applies to `BlockSim(F).f` without the representation, and `declare module` gives one only
   for a functor with one procedure.  The two sites then read as EC's with `equiv_proc (I)`;
   the first version, the first port's rules applied by hand (about 50 lines for EC's six), was
   dropped.  Still open for the framework: oracle lists in `moduletype`/`declare module`, or the
   representation derived from the module calculus (a projection functor composed with the
   simulator), either of which removes the hypothesis.
3. **Footprints**: `fp_module` proves them; the failure was an `omit [BlockSponge.Params]` (the
   first port's unfolding lemma takes the instance).  Stated as `@[fp_bound]` lemmas.

## The final section of `Sponge.ec` (EC l. 1913–2163): what was open

Done in `Sponge.lean`: the section's two declarations (`BlockSim … with glob R`, `Dist`
restricted against `R`) and `RealIndif_Sponge_BlockSponge` (EC l. 1953).  The ideal side is the
first place the pilots meet an **abstract simulator** (`BlockSim <: BlockSponge.SIMULATOR`, a
declared functor whose result is a record of three procedures), and three things are missing.
They are decisions about the framework, so nothing was built for them:

1. **`proc init() : unit { }`** — EC's module type says `BlockSim(F).init` calls no oracle, and
   `call (_ : true)` on it (EC l. 1983, 2034, 2049, 2110) uses that: the two sides give
   `BlockSim` different functionalities.  `declare module` has no per-procedure oracle
   restriction (for `HYBRID_IRO_DIST`'s `{HI.f}` the missing restriction only cost one more
   goal, GAP 4; here the extra goal is false).  The first port carried a hypothesis
   (`SIMULATOR.ECModule`, exception E2).  Options: a section hypothesis in the pilot
   (`∀ F F', BlockSim(F).init = BlockSim(F').init`, stated once, read as the module type's
   `{ }`), or oracle restrictions in `moduletype`/`declare module`.
2. **`proc (I)` on an abstract procedure under an abstract call** (EC l. 1990–1997,
   2117–2122): `Dist`'s oracle `P.f` is `BlockSim(F).f`, itself abstract with oracle `F.f`.
   `equiv_proc_to_stmt` turns the procedure judgment into one about the call, and
   `equiv_call (_ : I)` then applies in principle; it was not tried to the end, because with
   `={glob BlockSim}` named the oracles' goals keep the region `glob Dist ⊔ glob BlockSim`, and a
   proven lemma about concrete procedures (`LowerFun_IRO_HybridIROLazy_f`) then needs a frame
   step that the rule does not do through the first port's records (same reason as below).
3. **Footprints of the first port's lens-parameterised procedures** (`HybridIROEager.f`,
   `BlockSponge.BIRO.IRO.f`): `fp_module` proves the bound for `fill_in` but stops at a
   procedure that calls another one of these ("no concrete procedure body").  Without the
   bound, `call (HybridIROEager_f_BlockIRO_f n' xs2)` in
   `RaiseHybridIRO_HybridIROEager_RaiseFun_BlockIRO_f` (EC l. 2070) has no frame for
   `={glob BlockSim}`.

Smaller findings from `RealIndif_Sponge_BlockSponge`:
* `equiv_call (_ : ={glob Perm})` on the abstract `Dist` falls through to the older rule's error
  (`the oracles' variables`); the glob-only rule of `Logic/ECCallUpto.lean` fails first and its
  error is not shown.  Written as an invariant, `equiv_call (_ : §Perm.m{1} = §Perm.m{2} ∧
  §Perm.mi{1} = §Perm.mi{2})`, the oracles' goals are EC's.
* A `seq` cut `={glob Dist, glob Perm}` generalizes the joint region to one value, unrelated to
  `Perm.m`, `Perm.mi`: written `={glob Dist, Perm.m, Perm.mi}`.
* `RaiseSim(S)` is `Module.comp S LowerFun`; a call of `RaiseSim(BlockSim, F).init` is seen as
  `BlockSim`'s after `simp only [RaiseSim, Module.app_comp]`.
* A declaration restricted against another module's region (`{-R}`) is an instance that mentions
  `R`: `include R`, or lemmas that do not mention the other module lose the instance.

## `SHA3Security.ec`, section `Preimage` (2026-11-14): findings and one batch of changes

Decisions taken alone while porting `Sponge_preimage_resistant` (EC l. 392–475).  The low-level
changes (1–3 and 8) were made in one batch, each with a golden test (`Syntax/CloneTest.lean`,
`Logic/ECProcInvTest.lean`, `Logic/PHoareSeqTest.lean`).

1. **`clone` copies the theory's `*.congr_simp` theorems** (`Syntax/Clone.lean`, `Clone.skip`):
   `S.DPre.h.congr_simp` is an alias whose statement is about the theory's `DPre.h`.  When simp
   wants the congruence lemma of the clone's constant it finds that name in the environment,
   without the entry of Lean's own table, and prints `PANIC at Lean.Meta.mkCongrSimpForConst?
   … unreachable code` (hundreds of lines with backtraces; the proofs still check).  Seen with
   `fp_module` through `DPre(A)` and in every `byequiv` of the section.  Fix: `skip` also skips
   `isReservedName env n` (Lean's auto-generated names: `congr_simp`, `eq_def`, `eq_unfold`, …),
   and each alias of a definition is registered for them (`enableRealizationsForConst`), so
   that `C.x.congr_simp` is Lean's own lemma about `C.x`, in the clone's file too.
2. **A module without globals** (`CSetSize(Sponge)`, bound `⊥`) has no `Footprint.Outside ⊥ S`
   instance, so `Module.Declared.ofGlobBound` does not apply: instance `Footprint.Outside.bot`
   in `Logic/DeclareModule.lean`.  With `Module.GlobBound`
   instances for `CSetSize Sponge`, `Perm`, `SimSetSize Simulator` *at the clone's module types*
   (`@Module.GlobBound Indiff0.PRIMITIVE _ Perm …`), EC's
   `rewrite (preimage_resistant_if_indifferentiable A A_ll (CSetSize(Sponge)) Perm &m ha init_ha)`
   is `refine S.preimage_resistant_if_indifferentiable A (CSetSize Sponge) Perm m ha init_ha ?_`
   and `exists (SimSetSize(Simulator))` is `refine ⟨SimSetSize Simulator, inferInstance, ?_, ?_⟩`:
   the restrictions are found by instance search, as EC checks them.
3. **`call H` where the calls spell the callees differently from `H`** (the game calls
   `(RF.mk { get := FInit(…).get }).get`, a functor has unfolded a view): `equiv_call (H)`
   compared the two up to definitional unfolding, which does not decide it for modules.  New
   fallback for `equiv_call (H)` only where the old rule fails: `H` is taken to the callees as
   the calls spell them by `ECProcInv.alignProc` (the same bodies), then the call is by that
   judgment (`Logic/ECProcInv.lean`).
4. **First-port modules under the clone's module types.**  `Indiff0.GReal(CSetSize(Sponge), Perm,
   D)` applies `CSetSize(Sponge)` at the clone's `DPRIMITIVE`; `inline` and the call lemmas
   (stated at the sponge's types) do not see through it.  Stated once as equations that hold by
   `rfl` (`CSetSize_Sponge_Perm_init`, `CSetSize_Sponge_Perm_f`, `SimSetSize_init_eq`) and
   rewritten right after `proc` (`erw`, one line; GAP 6 of the file).  The alternative, declaring
   the file's modules over the clone's types throughout, would re-open `equiv_sponge_perm`.
5. **`byequiv`'s inferred precondition** is `={glob}` when both runs start in the same memory; EC's
   also knows the memory (`DPre.h{1} = DPre.h{m} = ha`).  Written
   `byequiv (_ : §allGlobals{1} = §allGlobals{2} ∧ §DPre.h{1} = ha ==> ={res})`; a candidate
   change of the inferred form (always `g₁ = m ∧ g₂ = m`) is not made.
6. **EC's per-procedure `inline` lists** before an adversary's call: paths over the first port's
   views do not elaborate (GAP 3), so the calls before the adversary's are inlined by call site,
   `repeat stmt_inline{i} 0` (it stops at the abstract call).
7. **Cost: the closers' `simp_all` on a declared module's restrictions.**
   `Sponge_preimage_resistant` took 17 minutes to check.  The profiler (`set_option profiler
   true`) on its ideal half: 398 s in `simp` over 83 calls of 4–5 s each.  The cost does not
   depend on the goal: `equiv[ ={Cntr.c} ==> ={Cntr.c} ] { Cntr.c <- §Cntr.c + 1; } ~ { … }` by
   `ec_auto` takes 3.7 s inside the section that declares the adversary and no measurable time
   outside it.  The cause is the closing attempt of `auto` (`simp_all; done`): `simp_all`
   simplifies every hypothesis, and the adversary's restriction (`Module.Declared A S`, `S` a
   join of some sixty footprints; `Footprint.Restricted R S`) is one, which the default simp set
   can do nothing with but tries on every subterm.  Fix: `clear_decl_hyps` (`Logic/ECAuto.lean`)
   clears these hypotheses in front of `simp_all` in the closers of `equiv_auto`, `hoare_auto`,
   `ec_auto`, `auto_close`, `auto_progress` — only where the goal is then closed or the step
   undone, since the footprint tactics need them.  (`sim`'s closer is left alone: one of its
   alternatives discharges by `fp_disjoint`.)  Effect on the full build, seconds per file before
   and after: `SHA3Security.lean` 1026 → 74, `SHA3_OIndiff.lean` 1473 → 147,
   `SHA3Indiff.lean` 171 → 81, `SmartCounter/Gconcl_list.lean` 630 → 502, `SmartCounter/Gconcl.lean` 488 → 398,
   `SmartCounter/Gext.lean` 374 → 269, `SmartCounter/Gcol.lean` 205 → 150.
9. **The Hoare `call` had no frame** (the pHL and pRHL ones do).  EC's
   `rcondt{i} n; first by auto; inline*; auto; conseq (: _ ==> true); auto` asks, after a call
   to a procedure with loops, a condition on a counter the procedure does not write; with
   `hoare_call (: True ==> True)` the condition was asked of every final memory.  Added
   `hoare_call (: P ==> Q) / x₁, …, glob A` (`Logic/ECCallFrame.lean`, rules
   `hoareProc_and_frame`, `hoare_call_wp_frame`; golden test in `Logic/ECProcInvTest.lean`);
   eight uses in sections `SecondPreimage` and `Collision`.
8. **pHL `seq n : P` on a lossless goal** was missing (EC: `seq 1 : true; auto.` in each
   section's losslessness of `DSetSize(D(A))`): `phoare_seq_lossless n : (P)`
   (`Logic/PHoareSeq.lean`, rule `phoareStmt_seq_eq_one`).  A new name: `phoare_seq n : (P)`
   would be read as the start of the five-bound form.

## `SHA3OSecurity.ec`, section `Preimage` up to `rw_ideal_2` (2026-11-14): findings, no tactic change

Nothing was changed in the tactics for this stretch; these are the items for the next batch.

1. **`equiv_call (_ : ={x₁, …})` on a declared adversary puts `={glob A}` into the oracles'
   judgments** (`Logic/ECCallAbstract.lean`: "`glob A` … is always part of the invariant").
   EC's oracle judgments do not have it: the oracles cannot touch `glob A`.  With short oracle
   proofs (`sim`) it does not matter.  In `rw_ideal_2` the oracles' proofs are long: every
   `wp`/`sim n m` then carries `glob A` read over the written memory
   (`(FVP.fvP A).touched_getter.get (Counter.c.set … (Simulator.paths.set … allGlobals))`), the
   read is never simplified, and `stmt_inline` on such a goal ran out of 40M heartbeats (the
   `simp` after the unfolding goes through the postcondition).  Written instead in the general
   form, the same invariant in two parts, `(_ : ={x₁, …} ∧ ={y₁, …})`: EC's oracle judgments,
   and the whole first `have` in five minutes.  To do: either the `={…}` form gives EC's oracle
   judgments too (the abstract rule's invariant without the `glob A` part, which the rule
   already keeps by the adversary's restriction), or `wp` simplifies a `glob A` read over a
   write outside `A` (`touched_set_of_le_compl`, by `fp_disjoint`).
   **Done 2026-11-21** (the first): on a call `A(O₁) ~ A(O₂)` of a declared module, the `={…}`
   form goes to the general form's rule (`Logic/ECCallUpto.lean`, `equivCallInvAndCore`):
   EC's oracle judgments, `glob A` kept by the oracles' writes.  The old region rule stays for
   another declared module's `glob` in the set and as the fallback.  Full build unchanged in
   time; Gconcl's six `equiv_auto; auto_close` became EC's `auto`; `rw_ideal_2`'s invariants
   are EC's single sets again.
2. **Names across the two sides** (`eq_eager_ideal2`): `§x0{2}` is "Unknown identifier" when
   `x0` is also a variable of the other side, or of the precondition, at another type, and
   `splitwhile{1} 1 : i < k` cannot name `k` once no statement mentions it.  Written with the
   lenses.  To do: resolve `§x{i}` among side `i`'s variables first, and let conditions name
   every variable the precondition reads.
3. **Structural module types across clones** (`SH.AdvPreimage` given the sponge's primitive by
   the first port's `ODRestr`): `equiv_proc` does not see through the other module type's
   constructor.  One projection lemma per procedure, stated at the clone's name, and
   `simp only` in front of `proc`.  It goes away with the first port's `ODRestr` (the pilot's
   own would build the primitive at the clone's type), or with reducible module types.
4. **Speed.** `rw_ideal_2` takes about 18 minutes (measured: the first `have` 5, the last
   `byequiv` 3; the `eq_extend` hop is the rest, not measured by itself); in the last part `simp` is 96 s of 150 and instance search
   30 s.  `have h : Pr[…] = Pr[…]; rw [h]` leaves the equation among the hypotheses, where every
   closing `simp_all` goes through its two games: `clear h` after the `rw` (EC's `have ->:`
   consumes it) took 20% off the last part.  To do: profile the `eq_extend` hop; a `have ->`
   form (`ec_have_rw`?) that does not keep the equation.
5. **`rnd f g`** (next lemma, `rw_ideal`): `equiv_rnd f` asks the push-forward equation
   `d₁ >>= pure ∘ f = d₂`, which for `f = oget ∘ of_list` is the first port's `dlist_dout`; EC's
   three bijection conditions are not asked.  If that goes through, `rnd f g` stays
   `equiv_rnd f` with one lemma per pair of distributions.

6. **`rnd f g` did go through `equiv_rnd f`** (`rw_ideal`, three uses): the side goal is the
   push-forward equation, closed by the first port's `dlist_dout`.  No new tactic.
7. **`sim` on loops that call a concrete procedure** (`rw_real`): after `conseq (: _ ==>
   ={z0, n})` it closes two sponge loops with calls of `Poget(PSome(Perm)).f` (3 minutes); after
   `conseq (: _ ==> ={z0, n, glob Perm})`, on the same loops, it runs for minutes and fails
   without a message.  Worked around with the `while` rule and `call (_ : ={glob Perm})`.  To
   do: find what the kept `glob Perm` changes (`debug.sim`).
8. **`inline` and module types across clones, again** (`rw_real`): three `rfl` lemmas put
   `SH.Preimage(A, OSponge, PSome(Perm))` at the sponge's module types (the coercion of the
   primitive, `OSponge` applied, `PSome(Perm).init`).  The GAP 3 and GAP 6 workarounds of this file have
   the same root: module types of two theories that are equal by unfolding but not reducibly,
   and constructors/projections that are different constants.  A `clone` that makes the
   clone's module types reducible aliases of the first port's (or the first port's modules
   re-stated at the pilot's theories) removes all of them.
9. **`rcondt{2} 2` with `sp`'s chain of tuple equations** (`rw_ideal`): the side goal needs
   `x3 = oget (unpad_blocks (parse …).1)` from six equations of `sp`, which the closers do not
   chain (GAP 1 of `Gconcl_list`).  Avoided: `wp` through the right's deterministic
   conditional and the facts settled in the last goal, where the two sides are related.

## `SHA3OSecurity.ec`, section `SecondPreimage` (2026-11-14): one new tactic, findings

**New: `bypr`** (`Logic/ByPr.lean`, golden test `Logic/ByPrTest.lean`).  EC's `bypr` on a pHL
judgment about a procedure: `phoare[ p : P ==> E ] ≤ (ENNReal.ofReal x)` (`=`, `≥`) becomes
`∀ a σ, P → Pr[ p (a) @ &σ : E ] ≤ x` — the converse of `byphoare`, three rules
(`Procedure.phoareProc_le_of_toReal_Pr_le`, `…_ge_of_le_toReal_Pr`, `…_eq_of_toReal_Pr_eq`).
The event is rebuilt from the postcondition in the shape `Pr[ … ]` elaborates to, so the new
goal prints as a probability.  The precondition stays as the judgment has it (a `let` chain
over the arguments); `intro a m ⟨h₁, h₂⟩` destructs it.  Used once
(`Sponge_second_preimage_resistant`).  The pRHL form `bypr e₁ e₂` is still E12.

Items for the next batch (nothing else was changed):

1. **Parameter names of a procedure are not known through a clone's alias or a Lean
   parameter** (`paramNamesOf`, `Syntax/HoareSyntax.lean`): `SH.SecondPreimage(A, F, P).main`
   and `TOTO(A).main` give "no parameter names are known", so `byequiv (_ : P ==> Q)`,
   `byphoare (: P ==> _)`, `phoare_call (: P ==> Q)` cannot be used with `§m1` in `P`; the
   judgments are written out as terms, with their bound.  To do: `appliedModuleParamNames?`
   through `unfoldCloneAliases` and through an application to Lean arguments.
2. **`byphoare`'s judgment has its relation as a lambda** (`fun x1 x2 ↦ x1 ≤ x2`, from the
   rule's `(· ≤ ·)`), on which `phoareCallStep` fails ("the goal's relation is not …").  It
   went unnoticed because `phoare_seq` came between the two everywhere else.  To do: state the
   `byphoare` rules with `@LE.le ENNReal _` (as `phoare[ … ] ≤ r` elaborates), or eta-reduce
   in `phoareParts`.
3. **`sim / x` leaves the final implication** where the calls' results are discarded
   (`Setter.throwaway`) and the globals are read through `ProgramState.globalL.set`:
   `closeImp`'s `equal_outside` branch lacks `Setter.throwaway` and `globals_globalL_set`.
   One line by hand in the proof.  To do: add the two to that branch (golden test on a wrapper
   procedure that sets a variable and calls a game).
4. **`sp` over `X <- e` for a global `X` states `§X.intoGlobal = e`**; a later condition
   reading `§X` is generalized to a second value (`Dist_of_P2Adv_m`, `Dist_of_P2Adv_m1`), and
   the goal `auto` leaves is then false.  Avoided by leaving the assignment to `auto` (`wp`).
   To do: `sp`'s fact in the read normal form (`Lens.intoGlobal_get_eq`).
5. **`module … using (A : SH.AdvSecondPreimage)` calling the clone's game on `A`** fails in
   the `module` command's `apply_simp` proof (unsolved goal about
   `(SH.SecondPreimage.expression.app (A.expression.pair …)).reduce`); with `A` a Lean
   parameter it goes through.  To do: reproduce on a small clone.
6. **Speed**: `rw_ideal_2` 24 min, `rw_ideal` 12, `rw_real` 10, the final lemma 4 (its `sim /`
   2.5); the module takes about 55 minutes.

## `SHA3OSecurity.ec`, section `Collision` (2026-11-15): no tactic change

The section is `SecondPreimage`'s with the fixed message removed; its Lean text was generated
from that section's proofs.  One finding for the batch:

1. **Inlining renames a callee's locals against the *other* side's variables** (`m1` → `m10`
   on the left because the right game has an `m1`).  EC keeps the names (its memories are
   separate), so EC's `={m1, m2}` cannot be written as is, and `§m1{1}` for a variable the
   left side does not have is accepted silently (it reads an unrelated local).  To do: fresh
   names per side only; and an error (or a warning) when a relational condition reads a
   local that the side's statement does not declare.

## Aligning the first port's remainder (2026-11-15): what the declarations could not fix

After the promotion (`Refactor.md`, last sections) the first port's remaining declarations were
brought to the port's form where that is a matter of how they are written: games in EC's paths
with `module_subtype` in place of hand-built records, `global_var`s in place of lens parameters,
aliases in place of `def`s, duplicates of what the port has removed.  No shared tactic was
changed.  What is left of the misalignment comes from four limits of the infrastructure, each
with the glue it costs today:

1. **A procedure of a module of one clone's module type, read at another clone's** (EC: one
   module type).  `LowerDist(D, F, P)` hands `BlockSponge`'s primitive to the bit sponge's `D`;
   `Indifferentiability`'s `GReal` reads a `PRP` as a `PRIMITIVE` and that as a `DPRIMITIVE`.
   `*_proc` and `inline` do not open such a procedure (`Flatten.moduleStep?` switches the
   accessor only for `Module.app` arguments, or with `views := true`, which `module_norm` and
   `accessorNorm` use).  Glue: `module_norm` before `equiv_proc` at six goals (`Sponge`,
   `SHA3Indiff`); the `simp only [PRIMITIVE.view, Perm, PRP.RP.RP, …]` lists of GAP 1 in
   `SHA3Security`, `SHA3_OIndiff` and GAP 3 in `SHA3OSecurity`; `P_view` (GAP 11 of
   `Gconcl_list`).  It is also why the module types cannot yet become clones of the port's
   `Indifferentiability`: an accessor and a `mk` of two clones do not reduce
   (`T.f.mk_simp` is stated per instance).  To do: `*_proc` (and `inline`'s head step) retry
   after `ECProc.accessorNorm` when the head has no body; `views` was off by default because
   it changed goals of the first port's proofs, which are gone.  Golden test: an adversary of
   one clone given a module of another's type, `proc` on its oracle.
2. **EC's procedure aliases used as a module (exception E5)**: `call (RO_LRO_D (D2(D)) _)` on a
   goal whose call is the alias's target.  Our `D2 D` is a module with one procedure that calls
   the target, so the judgment is about another procedure than the goal's call.  Glue: the
   first port's `D2o`/`D2`/`D2o_D2`/`D2_D2o`/`L2_RO_LRO` and the three like it in
   `Gconcl_list` (about 400 lines, used once each in `equiv_ideal`, a declared deviation), and
   the port's own bridging equations `b1`, `b2` in `Simplify_simulator`.  To do: `equiv_call H`
   (and `byequiv H`) accept an `H` about a one-call wrapper of the goal's callee.
3. **`clone`**: two clones of one theory at the same types share its module variables, and
   with different operators they are not supported.  `IRO` is cloned as `BIRO` (`valid_block`)
   and `BIRO2` (`predT`) at the same types, so both still apply the first port's `IRO`, a module
   with a lens parameter, and the port's own `IRO` (with `module_var`s) has no user.  Same for
   `F`, `F2` (clones of `PROM.FullRO`, a library theory in the old style).  To do: per-clone
   module variables (the slot named after the clone), and the clone's operators selected by the
   clone, not by the types.
4. **`fp_le` has no bound for a `module`-declared procedure it is not told about**
   (`fp_le: no bound for FVP.fvP { expression := (ModuleExpression.proc X.f.procedure).reduce … }`).
   The frame rules of `call` on a concrete callee ask for one.  Glue: about 45 `@[fp_bound]`
   lemmas, each `by fp_module L` (tried without: `SLCommon`'s four were not needed; `Handle`'s
   and `Sponge`'s are).  To do: `fp_le` reads the procedure's code, as `fp_disjoint` does for a
   module (`Logic/ModuleFootprint.lean`).

Items 1 and 2 remove the most text; 1 also unblocks the clone-style module types.

### To do (saved 2026-11-15, not started): the plan for the four, in this order

Every change to a shared tactic invalidates the whole pilot check (about an hour): develop each
against its golden test and the fast files (`Sponge.lean` builds in a minute, `SHA3Indiff.lean`
in one and a half), then one full rebuild per item.

1. **Procedures across clones' module types** (item 1 above; the code is read, the fix small).
   `equiv_proc`, `hoare_proc`, `phoare_proc` are `ECProc.procStep` followed by
   `ECProc.accessorNorm`; `accessorNorm` (which `module_norm` is) already reads a procedure off
   a module of another module type (`Flatten.moduleStep?` with `views := true`).  Change: when
   `procStep` finds no body at the head, `accessorNorm` first and retry; the same retry in
   `inline`'s head step (`Flatten.unfoldProcedure`, as `GlobWrites` and `SyntacticFrame`
   already do with `catch _ => … (views := true)`).  Nothing that passes today changes: it acts
   only where `proc` fails.  Golden test: an adversary of one clone given a module of another
   clone's module type, `proc` on its oracle.  Then remove: the six `module_norm`s (`Sponge`,
   `SHA3Indiff`), the `simp only [PRIMITIVE.view, Perm, PRP.RP.RP, …]` lists (`SHA3Security`,
   `SHA3_OIndiff`, `SHA3OSecurity`), `P_view` (`Gconcl_list`).  Then the module types: the
   abbreviation blocks of `SLCommon`, `BlockSponge`, `Sponge`, `SHA3Security`, `SHA3_OIndiff`,
   `SHA3OSecurity` become `clone … Indifferentiability as … with type p <- …` (the alias
   modules written with `T.mk` take the clone's `mk`), and the first port's
   `Indifferentiability`/`OptionIndifferentiability` (`view`, `GReal`, `GIdeal`) go.
2. **`fp_le` on procedures** (item 4 above; mechanical).  `fp_disjoint` reads a concrete
   module's globals off its code (`ModuleFootprint.concreteBound`, cached); `fp_le`
   (`Logic/FootprintUpper.lean`) never asks it, and `concreteBound` knows whole modules only
   (`isModule`), not a procedure module such as `HybridIROEager.fill_in`.  Change:
   `concreteBound` for a `module`'s procedure (`X.f` with `X.f.procedure`), and `fp_le` falls
   back to the hook after the `@[fp_bound]` lemmas.  Then delete the stated footprint lemmas
   group by group, the build as judge; watch the timings (`concreteBound` runs `fp_module`).
3. **EC's aliases used as modules** (item 2 above; one probe, then a choice).
   Option A, the real fix: `module` accepts `proc f = M(args).g` with no body, the procedure
   being the target by definition (`apply_simp` gives it); exception E5 goes everywhere, not
   only in `Gconcl_list`.  Option B, the fallback: `equiv_call H` and `byequiv H` accept an `H`
   about a one-call wrapper of the goal's callee.  Probe first: whether a procedure taking `()`
   and one taking a `unit` argument have the same signature here (EC identifies them;
   `RO_Distinguisher`'s `distinguish` takes `d_in_t = unit`, and our wrappers are called with
   `(())`).  Then: `D2`, `D3`, `D5`, `D6` in `Gconcl_list` as EC's aliases, `equiv_ideal`'s
   four steps by `call (F.FullEager.RO_LRO_D (D2 D))` (the clone-level lemma stated once, as
   `SecureORO`'s), and the first port's `D2o`…`L4_F2_RO_LRO` deleted.
   *Status 2026-11-19:* option A done (`proc f = c;`, `notes/ModuleProcAlias.md`); the probe
   answered no (`procmod ()` ≠ `procmod (Unit)`), so PROM's `RO_LRO_D` takes any procedure
   signature; `equiv_call H` rewrites the aliases in `H`; `ec_auto` derives the memories'
   equality after the same initializations (`subst_states`).  `D2`, `D3` done (steps e3, e8 of
   `equiv_ideal` are EC's script; the first port's `D2o`…`L_RO_LRO`, `IF'`, `Valid2`, `L`, `L2`
   deleted).  `D5`, `D6` done the same day (with `S2(…)` for EC's `S(Last(…))`; the first port's
   `L4`, `L4F`, `L4G` and their bridges deleted): `equiv_ideal`'s four steps are EC's.  Cost:
   `Gconcl_list` 314 s → 406 s (the four `RO_LRO_D` side conditions, `ec_module`/`fp_disjoint`
   over `D2(D)` … `D6(D)`, run inside `equiv_ideal`, where the bridges' footprint lemmas ran in
   parallel).  `S2`, `DValid`, `SimLast` as aliases the next day (`cfe2989`;
   `equiv_L3_L4`, `equiv_L4_ideal` lost their extra inline after the simulator's call), with every
   other procedure alias of the port (SecureORO, SHA3_OIndiff, IndifRO_is_secure, SHA3Security,
   SHA3OSecurity): E5 is down to the whole-module aliases.
4. **`clone`'s module variables** (item 3 above; a design decision, the least certain).
   First a test (`Syntax/CloneTest.lean`): two clones of one theory at the same types with
   different operators, to see what breaks in fact (used through their namespaces they may
   mostly work).  Per-clone variables need the slot to depend on the clone; candidate: a tag
   carried by the theory's instance, which `module_var` puts in the slot's name.  It touches how
   variables are declared, next to `Language/`: to be agreed with Dominique before building.
   Then: `BIRO`, `BIRO2` (and `Sponge`'s `BIRO`) as clones of the port's `IRO`, and the first
   port's `IRO` (a lens parameter) goes.

### Status 2026-11-17

* **Item 1 (procedures across clones' module types): done.**  `Flatten.unfoldProcedure` retries
  through the views (`views := true`) where the plain pass finds no body, so `*_proc` and
  `inline` (and every other user of `unfoldProcedure`) open them.  Removed: the six
  `module_norm`s (`Sponge`, `SHA3Indiff`), the `simp only [PRIMITIVE.view, Perm, …]` lines
  (`SHA3Security`, `SHA3_OIndiff`), `P_view` (`Gconcl_list`).  Side effects, fixed: `inline*` now
  also inlines `Perm` behind the view (EC's `inline*` does too): `Real_lossless` keeps its
  deviation by `phoare_inline 0`; one inlined variable renamed in `Gconcl_list`.  Not yet done:
  the module types as clones (the first port's `Indifferentiability`/`OptionIndifferentiability`).
* **Item 4 (`fp_le` on procedures): done.**  `concreteBound` bounds a `module`'s procedure too, and
  `fp_le` asks `ModuleFootprint.cachedBound` (if the rest then goes through) before unfolding.
  Two `call H` side goals in `Sponge` changed shape (a frame where there was none): EC's
  `skip; progress; smt()` as `ec_progress` and one line.  Stated `@[fp_bound]` lemmas deleted
  (2026-11-18), the build as judge: 19 of the 45 that nothing names (Handle 5, Gext 5, Sponge 6,
  SHA3Indiff 2, SecureORO 1).  Still needed: those `stmt_swap` asks for (it reads footprints by
  `fp_disjoint` on the callee's procedure module, `Module.proc p`, not a named module: Gcol's
  `fvP_sample_c`, BR93's `fvP_Log`, Gext's procedure-module group and simulator accessors), and
  frames that are lost without them (Gconcl_list 3, SHA3Indiff `fvP_RaiseSim`, SHA3OSecurity 8).
  The rest (38) are named by `GlobBound` instances (restriction checks by instance search).
* **Item 3 (EC's aliases): parked** (Denis, 2026-11-17).  `proc f = M(O).g` is not accepted by
  `module`; for `RO_LRO_D`'s distinguisher also `procmod () → _` and `procmod (Unit) → _` are
  different signatures (EC identifies them), and a generic wrapper over a Lean function `X F` is
  refused by `module` (a call target must be a module expression).  The bridges stay; they can be
  shortened (path form, one shared bridge script, restriction proofs by the solvers).
* **Item 4 of the plan (per-clone variables): parked**, to agree with Dominique.


### Status 2026-11-18

* **`stmt_swap` reads footprints off the code** (`27e4ba6`): the solver's default bound hook
  (`FootprintSolver.defaultBoundHook`, set by `ModuleFootprint` to `cachedBound`) is passed by
  `stmt_swap` only (for every caller, Gext timed out).  Gcol's `fvP_sample_c` went; the other
  stated footprints stay (frames, speed).  76 stated before 2026-11-17, 56 now.
* **The first port's module types as clones (item 2 of the "what is left" plan): blocked by the
  clone design.**  Branch `wip/module-types-as-clones` (`cb41dd7`) switches `SLCommon`,
  `BlockSponge`, `Sponge`, the `Option` files to clones of the port's theories, deletes the first
  port's module types and views, and moves `SIMULATOR.call_*`, `representable_of_init` into the
  theory (so that clones alias them).  `SLCommon` … `Gconcl` and `BlockSponge` build; `Gconcl_list`
  and `Sponge` do not.  Cause: a theory's `Params` has its types as `outParam`s, which Lean erases
  before instance search, so the search answers with the latest clone's instance whatever the
  types; where two clones of one theory at different types meet (`SLCommon`'s and
  `BlockSponge`'s `Indifferentiability` in `Gconcl_list`, as in EC), record notation for `mk`, the
  subtyping coercions and unaliased theory lemmas fail at the other clone's types.  Tried:
  `semiOutParam` (the theory's own definitions get stuck), a universal instance for a field-less
  `Params` (Lean refuses instances with open out-params).  A fix changes how a theory receives
  its types (`Syntax/Clone.lean`): e.g. the types as ordinary parameters with the theory's
  declarations elaborated against its section variables, or the clone generating per-clone
  structures/coercions so that nothing at a use site searches for `Params`.  To agree with
  Dominique, like per-clone variables.
* **`BlockGen_loop_direct` in EC's script** (item 4 of the "what is left" plan): `bypr (res{1})
  (res{2})`, `byphoare`, `byequiv` with EC's `seq`/`while`, `PrLoopSnoc_sample`, `dlist1E`.  The
  first port's proof (`bdistr_dlist`, `BlockGenCall` and its two equivalences) and the GAP 9
  restatement go; EC's `DWord.dunifin1E` is `BitWord.dunifin1E` (`Lib/EC/BitWord.lean`, also
  used by `Gconcl_list`); exception E12 keeps only the `Sample`/`LoopSnoc` step.

### Build time (2026-11-19)

The full build took 95 min (4 threads), almost all of it the serial SHA-3 chain `ConcreteF` →
`Handle` → `Gcol` → `Gext` → `Gconcl` → `Gconcl_list` → `SHA3Indiff` → `SHA3_OIndiff` →
`SHA3OSecurity`.  Profiled (`-Dprofiler`, `trace.profiler`); kernel checking is about 1 min in
all.  The time is our tactics' failure paths:

* **`sim`'s closer** (`ECSim.closeImp`) tried up to eight `simp_all`s with the declared module's
  restrictions in context; under `SHA3OSecurity.ec`'s adversary (a restriction of ~40 modules) a
  `simp_all` on a trivial goal costs 7 s.  43 runs that closed nothing took ~170 CPU-min, the
  successful ones ~46.  Fixed: its `simp_all` attempts (and `ECProcInv`'s closer) go after
  `clear_decl_hyps`, as `auto`/`ec_close` already did (`clear_decl_hyps` moved to
  `DeclareModule.lean` so that `ECSim` can use it).  `SHA3OSecurity` 33.6 → 12.2 min, full build
  95 → 72 min.
* **`call`'s frame search** (`ECCallFrameRel.frameFor`) tries `fp_disjoint` for each global the
  condition reads; when the callee writes it, the solver fails after ~20 s.  `Gext` (21 min, one
  proof, `EG2_Gext`): 39 such failures, 12.7 min; `Handle`: ~17 CPU-min.  Cause, found by timing
  the solver's pieces: each lookup in the cache of bounds read off the code
  (`ModuleFootprint.cachedBound`) checked that the cached proof's free variables are in scope with
  `Expr.hasAnyFVar`, which walks the (large, shared) proof as a tree: 0.7 s per lookup under
  `Gext.M.f`, many lookups per `fp_disjoint`, failing or not.  Fixed: the free variables and
  constants are collected once, when the bound is cached.  `Gext` 1261 → 196 s, `Handle` 771 →
  271 s, `Gconcl` 401 → 215 s; full build 72 → 43 min.
* **`call`'s same-callee rule** (`PRHLWp.equivCallFrameless`, also inside `sim`) unified the two
  callees at default transparency with no limit: 185 s to find `OSimulator(…(RFList)).fi` and
  `OSimulator(…(RFWhile)).fi` different, in each section's `rw_ideal_2`.  Fixed: tried within
  `sim`'s callee budget (50M heartbeats); past it the callees' equality is the `callee` goal, as
  for callees that differ.  `SHA3OSecurity` 720 → 579 s; full build 43 → 40 min.
* **Syntax declarations mid-file are barriers**: a `macro`/`syntax`/`notation` (also `moduletype`,
  `clone`) waits for every proof before it (its parser is run at once); `module`, `def`,
  `instance`, `global_var`, `declare module` do not (measured with sleeping theorems).
  `Gconcl_list`'s six local tactic macros, declared at their first use, made it elaborate in
  stretches (181% CPU): declared after the namespace's header now, `Gconcl_list` 578 → 340 s;
  `Handle`'s `pf_bad_leaf` likewise, 268 → 179 s.  The proofs are unchanged (see the [profiling guide](../../.agents/skills/ec-transfer/references/validation.md#localize-a-slowdown)).
* Parallelism: `SHA3OSecurity` is 2389 s of work on one thread (`lean -j1`), 570 s by default
  (~590% CPU: 4.2× faster, ~40% overhead).  `LEAN_NUM_THREADS` does not limit the elaboration
  inside a file (588% CPU with it set to 1); `lean -j N` does.  The file's time is now its longest
  proofs (`rw_ideal_2`, `eager_ideal` of the three sections).
* Not ours: in `SHA3OSecurity` the same work (heartbeats) of a step took 16 s alone and up to
  22 min of wall time inside the file (`call (Eager.RO_LRO_D (Dist A))` in sections
  `SecondPreimage` and `Collision`, not in `Preimage`): a stall of Lean's parallel elaboration.
  Not reproduced with a sleeping or one heavy concurrent proof, nor with sleeping theorems
  around it; still 420 s of `Collision.eager_ideal`'s 774 s after the fixes, so it now sets the
  file's time.  Hypothesis (unchecked): the step waits for a small task (a lemma the `module Dist`
  command generates?) queued behind the heavy proofs.  Parked.
* Second round (work counted in heartbeats, `trace.profiler.useHeartbeats`, so contention does
  not distort it; Gconcl_list, Gconcl, Gext, Handle: 66G heartbeats).  Failing attempts were
  ~21% of it: two `rw`s 9.8% (fixed below), closers' `simp_all` 6.4%, `equiv_call`'s frame
  search (`fp_disjoint` per variable) 4.6%.  The footprint solver (`fp_module`) is 11–14%,
  nearly all successful.
  * The `module` command's procedure lemma (`procApply`) retried `rw [← procedure_spec]` twice
    on the goal it had just rewritten, failing after searching the whole callee: ~1G heartbeats
    per generated lemma with a large callee (`Gconcl_list.D2`, `D3`).  Fixed (`f3e7055`).
  * `glob_simp`'s `repeat (rw [touched_set_of_le_compl ?_]; …)` ended in a `rw` whose open
    pattern was unified with every `get` of the goal: 1.3G heartbeats a call in
    `Handle.CF_G1`.  Fixed by a syntactic guard, `glob_set_present` (`c17eace`).
  * `concreteBound` cached a `sorry`'d bound when `fp_module` failed under error recovery
    (`SimLast(S)`: a functor applied to a concrete module).  Fixed (`fa57869`, a correctness
    fix of the tactic, time neutral).  Open: `fp_module` could bound such a module by its
    argument's footprint.
  * Closers' failing `simp_all`s cost 270–570M heartbeats, successful ones up to 380M: no budget
    separates them.  Left as is.
  * The SHA-3 imports are a single chain (each file uses the previous one), so the build time is
    the sum along it; no import to trim.
  Full build 40.4 → 33.2 min.
* Third round (2026-11-19, after `equiv_ideal`'s lazy/eager steps moved to EC's form): the four
  `RO_LRO_D` side conditions (`ec_module`/`fp_disjoint` over `D2(D)` … `D6(D)`) ran inside
  `equiv_ideal`, 5.5G heartbeats, `D5`/`D6` 2.2G each, spread over `fp_module` reading the same
  sub-modules' code (`DSqueeze2` twice in each, `FC`, `PC`, `S2`) again and again; Gconcl_list
  320 → 406 s.  `fp_module` now bounds a closed sub-module below the root by its own bound (the
  bound hook, cached per file: `FpModule.subBound`), unfolding only where that bound does not
  fit.  Gconcl_list 304 s; full build 33.2 min, as before the change.

### `sim` through loops with calls (2026-11-22)

SHA3OSecurity GAP 7 (five sites) and Sponge GAP 13 closed in EC's script (`conseq; sim`,
`inline …; sim`), three changes to `Logic/ECSim.lean`:
* `eqBack` (EC's backward equality sets) had no case for calls: a call counted as reading
  everything it mentions, its result too, so a local written by a call before it is read
  (`z1 <@ Poget(PSome(Perm)).f(…)`) was asked equal before the loops.  Calls now replace their
  result by their arguments and the callee's globals (`call'`, `call`, `Stmt.call`).
* `alignLocals` (the pairs of differently named locals of two loops) compared the loops
  syntactically; a callee named through the port's alias on one side
  (`Pilot.HybridIROEager.fill_in` against the first port's) made the loops "differ".  Closed
  subterms without locals that differ are now compared by definition (50M-heartbeat budget).
* At the end of the code, `sim` closed the implication left with `closeImp` only; it now tries
  `auto_close` on what that leaves, as for the loops' bodies.  The closer after `sim` went at
  11 sites (SLCommon 3, ConcreteF 6, first-port proofs; Gconcl_list 1 and SHA3_OIndiff 1, now
  EC's bare `sim`).
Not done: SHA3_OIndiff GAP 2 is a difference of script shape (EC writes the `while`s there);
Sponge GAP 15 (an abstract call whose equality set mixes a `glob` and a variable) and
SHA3OSecurity GAP 10 remain.

### Build time (2026-12-13)

Branch `gaudi-optimization`.  The question: the SHA-3 files take 43 min, EasyCrypt 5.2 min; where
does the time go, and what of it is the tactics' own doing.  No proof script was changed.

**Result** (plain `lake build`, one thread, seconds; `ref` is the build of 2026-12-07):

| file | ref | now |
|---|---:|---:|
| `Gconcl_list` | 644 | 280 |
| `SHA3OSecurity` | 397 | 229 |
| `Gext` | 263 | 96 |
| `Handle` | 217 | 67 |
| `ConcreteF` | 161 | 102 |
| `SHA3_OIndiff` | 154 | 100 |
| `SHA3Security` | 149 | 89 |
| `Gconcl` | 134 | 88 |
| `Gcol` | 102 | 41 |
| `SecureORO` | 96 | 84 |
| `Sponge` | 57 | 30 |
| `SHA3Indiff` | 55 | 31 |
| `SecureRO` | 51 | 42 |
| `IndifRO_is_secure` | 38 | 32 |
| `SLCommon` | 37 | 18 |
| the other six | 33 | 31 |
| **all** | **2588 (43.1 min)** | **1360 (22.7 min)** |

Under the profiler, 24 files: wall 2979 → 1504 s, CPU 7853 → 3718 s (the state of round 6).

The table is the state before the last change (point 10 below), measured on a quiet machine.
The last change, measured while the machine was in use:

| file | before | after |
|---|---:|---:|
| `SHA3OSecurity` | 219 | 206 |
| `SHA3_OIndiff` | 92 | 74 |
| `SHA3Security` | 88 | 58 |
| **all** | **1362 (22.7 min)** | **1327 (22.1 min)** |

The CPU time of the build fell more than its wall time (3304 → 3024 s for the pilot build;
`SHA3OSecurity` 1194 → 935 s, both under the sampler, for 13 s of wall time).  The proofs of a
file are checked at the same time, four to five threads busy on average in that file; which
proofs its wall time now waits for was not looked at.  The other files are within 5% of the round
before in that build (`Gconcl_list` 287 → 299 s), which is the machine: checked alone afterwards
it takes 279 s, 520 CPU-s, as it did (272 s, 514 CPU-s).

**How it was measured.**  Each file alone with Lean's profiler (`-Dprofiler=true
-Dtrace.profiler=true -Dtrace.profiler.threshold=200`), the trace aggregated by tactic: time
inside a tactic, time of its own (not of the tactics under it), and the time of attempts that
ended in an error (the alternatives of a `first` that did not win, a `try` that caught).  That
tells which tactic is slow, not why: most of ours are one `elab`, a single node.  So the inside
of the tactics got names (`Logic/StepProfile.lean`, `StepProfile.step "wp: simp post" x`): with
`GAUDI_STEP_PROFILE=FILE lake env lean X.lean` the time and the calls of every step are added
up, at the cost of two clock readings per step.  Two guesses made by reading the code were
wrong (the traversals of `skip`, the splitting of `wp`); the table of steps showed what was.

Both see only what has a name: a trace node, a step.  Time spent inside Lean before our code
starts has neither (point 10 was half a second per call under a trace node with nothing below
it).  For that, a sampling profiler: `perf` is not allowed on the machine, so `gdb` runs `lean`
as its child, stops it four times a second and writes down the stack of every working thread
(`sampler/sampler.py` next to the logs; `summarize.py`, `callers.py`, `tactics.py` read the
samples).  The functions of Lean itself are compiled and have names; our tactic code is
interpreted and has none, but the tactic evaluators of Lean under it do.  A file takes 10%
longer with 120 frames per stack, four times longer with whole stacks.  What it shows, as shares
of CPU time (a sample counts for every function on its stack, so the shares overlap): in
`SHA3OSecurity` `simp` 46%, unification 25%, the pass of point 10 22% (31% in `SHA3Security`,
30% in `SHA3_OIndiff`, 1% in `Gconcl_list`, `Gext`, `Handle`, 5% in `ConcreteF`); in the seven
files sampled, freeing memory 11–20%, resolving names 1–6%, the kernel 1–6%.

**Where the time was** (24 files, 131 CPU-min, 50 min of wall time under the profiler):
27% in attempts that failed; kernel checking 3 CPU-min; our tactic code interpreted 23 CPU-min.

1. *Closing attempts that cannot succeed.*  `ec_auto`, `equiv_auto`, `hoare_auto`, `sim` end with
   an attempt to close the goal (EC's `auto` closes trivial goals); when it fails the goal stays.
   Each attempt is a few `simp_all`s, seconds on a goal with twenty hypotheses.  In 939 of 1588
   places the script goes on with `ec_close`, `smt_close`, `rintro`, a bullet: there the attempt
   has to fail, or the script would not check.  `Logic/ScriptLookahead.lean`: the tactic finds
   itself in the `by` block (recorded when the block is elaborated) and, if it is an item of a
   sequence, one goal is left, the next item needs a goal and nothing around the sequence
   catches errors, leaves the attempt out.  Exact for scripts that check.  (43.1 → 26.8 min,
   together with 2 and 3.)
2. *The same question answered again.*  Does this write keep that variable; is this variable
   outside that module; what is the footprint of this module.  Asked at every `conseq`, `call`,
   `while`, in every proof of the file about the same code, and as `simp`'s discharger once for
   every place a rewrite applies.  `Logic/ProofMemo.lean`: an answer is kept closed over the
   variables of the question and the hypotheses the proof uses, and used where hypotheses of
   these types are in context; a failure is kept for the declaration it was found in.
   The footprint of a module read off its code (`fp_module`, a second to nine seconds) was found
   602 times in `Gconcl_list` and 463 times in `SHA3OSecurity`: the old cache held proofs that
   named lemmas of the attempt they were found in (`simp`'s `_simp_k`, equation lemmas), and
   every undone attempt (each call of a tactic as a discharger is undone) made them useless.
   Kept answers now carry the proofs of such lemmas instead of their names.  The same question
   in the same context is answered by one lookup; two proofs asking for the same module at the
   same time: one reads its code, the other waits (`memoOnce`).
3. *`simp only` sets built at every call* from lists of sixty names: built once
   (`ProofMemo.builtSet`), with the same care about the auxiliary lemmas they name.
4. *Walking a shared term as a tree.*  `generalize` of the reads at `skip` uses `kabstract`, an
   uncached walk, once for each of fifty reads: half a second per `skip` in `Handle` (54 s of
   the file).  `TacticMisc.generalizeReadsAs` gives the same result in one pass.
5. *Proof search where the answer can be written down.*  The footprint solver looked for a
   variable in a join of forty footprints by applying a lemma to a goal at every `⊔`
   (unification, instances): `leSupProof` builds the term.  It compared the goal's module with
   every restriction's at every step, by unfolding (`sameFootprint`: kept).  `within_lens` tried
   five rules in a fixed order on every read and write of a module's code, each failure an
   `rfl` that unfolds the write: the rules that fit the goal's form go first (63 s → 41 s in
   `Handle`).
6. *`simp` on the restrictions.*  `simp_all` simplifies every hypothesis; the restriction of a
   declared module is a join of forty footprints, and at each `⊔` `simp` tries
   `sup_of_le_right` and to prove its side condition: 0.2 s each, 51 s for one `simp_all` in
   `byequiv`'s closer.  Simprocs on `Module.Declared`, `Module.ECGlob`, `Footprint.Restricted`
   keep `simp` out of these statements (what `clear_decl_hyps` does for the closers that have
   it; this also covers a `simp_all` written in a proof).
7. *One unification of 68 s* (`Handle.PFf_Cf`): the conditions of an inlined call are simplified
   with lemmas proved by `rfl` (`globals_rename_get`); `simp` records no proof for them, and where
   the equality has to be checked (a branch of an `if`, `ite_congr`) the unifier evaluates the
   renaming on the whole state to find it out.  With `implicitDefEqProofs := false` the proofs
   are recorded (`Handle` 118 → 67 s).  This is not neutral: with a proof `decide`'s instance is
   made again, without one it stays stale, the reads in it do not generalize, the older tactics
   fall back, and scripts are written on that (`PROM.lean` l. 1443, `ReadNormTest`, and with it
   on everywhere in strict mode `SHA3OSecurity` l. 827, through `try generalize_reads_all`).
   So it is on only for the conditions the inliner transports, in strict mode
   (`Judgment.simpWithNames (proofsOfRfl := …)`).
8. *`sp`*: of the two side conditions of `P /\ x = e` the one about the value is settled first
   (where the value reads its variable the precondition need not be looked at), and
   `intros; simp_reads` runs once for the two alternatives that started with it.

9. *Walks that find nothing.*  `normDecide`, `globTuples` and `unfoldReads` opened every
   binder of the goal to look for a `decide`, a region, a read through an expression: a goal
   that names none of these is left as it is.  Two reads of different variables were compared
   by unfolding both, for every pair, at every `skip`: they are told apart by their form
   (`TacticMisc.readKey?`).

10. *A tactic block inside a term costs a pass over the whole context.*  Before Lean runs a
   `by` that is nested in a term, or a tactic given to `simp` as its discharger, it instantiates
   the block's context and shares its terms (`Term.runTactic`: `instantiateMVarDeclMVars`,
   `ShareCommon.shareCommon'` on the local context).  At the level of the script the context
   is small (ten hypotheses, 500 objects, in `Preimage.eager_ideal`, the pass under a
   millisecond); inside the closers it is not (how large was not measured): there the pass
   takes half a second, and the answer of `fp_disjoint` behind it is a lookup.  It ran for
   every side condition of `touched_set_of_le_compl` (`simp (disch := fp_disjoint)` in
   `mem_eq_reads`, `ec_auto`, `sim`), for every write of an oracle in `equiv_call` and `equiv_proc`
   (`exact … (show … by fp_disjoint) …`), and three times for every procedure whose code
   `fp_module` reads, in the context of the proof that asked.  In `Logic/ModuleFootprint.lean`
   ("Without a tactic block"):
   * `simp (disch := fp_disjoint) …` is Lean's `simp` with the discharger a function that asks
     the solver (`evalSimpDischFpDisjoint`; the same answers, the metavariable context put back
     afterwards as for a tactic block);
   * `by fp_disjoint` and `by fp_finite` in a term a tactic builds are elaborated to the
     solver's proof once the type asked for has no metavariable (`elabByFootprintSolver`); where
     that never comes, and for a block written in a proof script (the editor shows its goal),
     the block is Lean's;
   * the bound of a module is read off its code in a context cut down to the module's
     variables, the local instances and the hypotheses about these only (`withModuleContext`).

   `Preimage.eager_ideal` alone: 85 → 38 s.

**Which answers are shared between the proofs of a file.**  The footprint solver's (bounds
of modules, `fp_disjoint`, `fp_finite`): its search does not depend on the context beyond the
restrictions its proof names.  Not the answers found by `simp` over the context (the side
conditions of frames and of `stmt_swap`, what a statement or a callee keeps): they are kept for
the declaration that found them (`ProofMemo.memo (perDecl := true)`).  Shared too they save
another 41 s (22.0 min), and all files checked that way as well; but such a search can succeed
in one context and fail in another, the proofs of a file are checked at the same time, and what
a tactic leaves would then depend on which proof came first.

**Switches** (all on by default): `set_option ec.lookahead false` (the closers attempt whatever
the script does next), `ec.memo false` (every question answered anew), `ec.setCache false`
(theorem sets built at every call), `ec.direct false` (`fp_disjoint` and `fp_finite` run as
tactic blocks wherever they stand as one).  **In the editor** one process checks a file again after
every edit, and what a kept answer rests on can have changed (the code of a module): there an
answer is used only within the run of the declaration it was found in (`ProofMemo.runTag`);
`lake build` keeps answers for the whole file.

**What is left**, in the order of what the table of steps shows after these changes
(`SHA3OSecurity`, 1160 CPU-s: `sp` 180, the inliner 130, footprints 80 + 47, `wp`'s `simp` 59,
`skip` 48, frames 70):
* `sp` proves for every statement that the whole precondition is kept, by `simp`, and the
  precondition grows with every statement.  EC looks at free variables.
* The inliner cleans the whole statement, and every condition, after every inlined call.
* `wp` simplifies the whole postcondition after every statement.
* `simp` itself on our terms: millions of unfoldings of `Lens.toGetter`/`Getter.get` in one
  proof (`set_option diagnostics true`), a read being three reducible layers.
* The closers' alternatives that fail before one closes the goal (`sim`: the `glob` alternative
  wins fourteen times after six `simp_all`s).
* The footprint of a module is read off its code in every file that uses the module (once per
  file now); a lemma made when the module is declared would do it once.
* Our tactic code is interpreted (23 CPU-min at the start).  `precompileModules` would compile
  it, and needs the Mathlib modules it imports compiled too.
* What is left of point 10: the tactic blocks nested in terms that are not the footprint
  solver's, in the scripts (`(by omega)`, `(by simp)`: 494 in the SHA-3 files) and in our
  tactic files (`(by simp …)`, `(by rw …)`: 144, lemmas' proofs included), each with its pass
  over the context where it runs.  After the change the pass is 4% of the CPU time of
  `SHA3OSecurity` (from 22%) and 11% of `SHA3Security` (from 31%); which blocks these are was
  not looked at.
* Resolving names, up to 8% of CPU time (`SHA3OSecurity` after the change): for every
  identifier a tactic elaborates (`apply c`, the head of a term, a name in `simp only [...]`)
  Lean first asks whether it is a global name, through every `open` in force (38 in
  `SHA3OSecurity`, each a few lookups in the environment), also for the names a macro has
  resolved already.  Half of it is under `apply`.  A tactic that builds the term (`mkConst`)
  instead of syntax does not pay this; which of ours run `apply` that often was not looked at.
* Freeing memory, 11–20% of CPU time (`lean_dec_ref_cold`), spread over everything: not one
  cause.

**Tried and taken out.**  Replacing the auxiliary lemmas (`_simp_k`) by their proofs in the kept
answers of every table, not only the footprint solver's:
`Sponge.next_block_split_BlockSpongeTrans` then breaks (l. 2077), its loop framed differently, so
somewhere an answer kept in one context is used where the search itself fails.  Not understood
(the build log is kept).  It was aimed at the 155 s of `touched_set_of_le_compl`'s side
conditions in `SHA3OSecurity` and `SHA3Security`, which were not the solver's time but the pass
of point 10.  For the footprint solver's tables alone it is in, and every file checks
(`SHA3Security`: 79 answers were refused for a lemma that was gone, now none; the build time is
the same).

**Not the tactics: declarations that wait** (measured, nothing changed).  An `inductive` is
added to the environment at once, and that waits for every proof before it in the file (as the
syntax declarations of 2026-11-19 do).  `Gconcl_list` has four in the middle (`inv_L_L3` l. 1061,
`INV_L4_ideal` l. 2094, `m_p` l. 2564, `INV_Real` l. 2572), at EC's positions; while the file
waits there, the proofs after them are not started.  The file as it is: 272 s; a copy with the
four (and `inv_map`) moved up to after the clones, nothing else changed: 121 s, the same proofs
checked, on more threads (CPU 514 → 620 s).  That is 2.5 of the 22.2 minutes.  No other SHA-3
file waits more than a few seconds this way (`Sponge`: 17 s at a `local notation`).

## 2026-12-24 — SHA-3 on `glob-definition2`

I measured the two slowest files at `9c71204`, then changed the layout of the proofs
and measured again with the original elaborator. These are single runs on a 24-core
host. Other Lean jobs shared the machine, particularly during the second
`SHA3OSecurity` run. CPU time includes user and system time.

| File | Wall before | Wall after reorganizing proofs | CPU before | CPU after |
| --- | ---: | ---: | ---: | ---: |
| `SmartCounter/Gconcl_list` | 495 s | 302 s | 834 s | 868 s |
| `SHA3OSecurity` | 331 s | 262 s | 1,016 s | 1,272 s |

Moving the four inductives and `inv_map` as described above lets more proofs run
concurrently. In each section of `SHA3OSecurity`, the first two local equivalences
in `rw_ideal_2` are now private lemmas. They can run alongside the last equivalence.
The isolated second-preimage proof went from 128 s to 73 s. Both changes trade more
CPU time for less elapsed time.

**Module elaboration.** The profile also showed expensive `eqRefl` and `applyRfl`
attempts. Replaying only the `D5` and `D6` declarations under fresh names in a file
importing `Gconcl_list` took 152 s, including 137 s in those attempts. Normalizing a
union of globals removes duplicates and changes the order. Trying reflexivity first
can unfold the modules even though the two expressions have different shapes.
`rewriteToRhs` now uses reflexivity for unchanged expressions and tries membership
extensionality first for changed sets, with reflexivity as a fallback. The same
two declarations took 18 s, with identical `globals_subset` statements.

**Combined result.** Lake reported 231 s for `Gconcl_list` and 248 s for
`SHA3OSecurity`, compared with 505 s and 355 s in the previous builds. These
per-file times come from unprofiled builds. All 40 SHA-3 targets and seven
regression targets passed. Comparing the Lean expressions in the original and
rebuilt modules found the same 1,868 and 2,847 non-internal theorem names and
types, respectively. All 29 results checked with `#print axioms` used only
`propext`, `Classical.choice` and `Quot.sound`.

To repeat a file measurement, build its imports first and run the following from the
repository root. Substitute `SHA3OSecurity.lean` for the other file.

```sh
/usr/bin/time -f 'wall %e user %U sys %S rss %M' lake env lean \
  -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true \
  -Dweak.linter.style.header=false -DmaxSynthPendingDepth=3 --profile -Dprofiler.threshold=100 \
  GaudisCrypt/Examples/SHA3/SmartCounter/Gconcl_list.lean
```

## 2026-12-24 — Clone lookup experiment

The [clone registry](../../GaudisCrypt/Syntax/CloneRegistry.lean) already indexes
clones and aliases by name in Lean's `NameMap`. The expensive search happens in
[`elabClone`](../../GaudisCrypt/Syntax/Theory.lean#L1050) while building a new clone.
For each constant application in an alias type or unfolding equation, `fold`
scans the array of candidate aliases. With A aliases and V visits to constant
applications this takes up to A × V head comparisons.

In an isolated copy I indexed the candidates by the original declaration name
using `Std.HashMap Name (Expr × Expr)`. Each declaration is instantiated once,
and `CloneVars.apply` preserves its head constant. The lookup still checks the
arguments, including eta equivalence. The index lasts for one clone command.
It leaves the persistent registry and the order of declaration generation alone.

For a synthetic chain of 256, 512 and 1,024 definitions, building the candidate
table and folding expressions took 64, 238 and 912 ms with the scan and 8, 15
and 30 ms with the index. The following times cover the entire clone command
in the corresponding SHA-3 file up through that command. Each entry is the mean
of two runs in scan, index, index, scan order.

| Clone | Candidates | Constant visits | Scan | Index |
| --- | ---: | ---: | ---: | ---: |
| `ConcreteF.Switching` | 456 | 25,920 | 3.26 s | 0.40 s |
| `IndifRO_is_secure.SRO` | 864 | 30,348 | 7.12 s | 0.75 s |
| `SHA3Security.S` | 1,139 | 50,746 | 14.86 s | 0.77 s |
| `SHA3OSecurity.SORO` | 853 | 38,028 | 9.22 s | 0.58 s |

These savings overlap with other proofs. In particular, Lake builds
`SHA3Security` in parallel with `SHA3_OIndiff`, which `SHA3OSecurity` imports.

For the full comparison I ran `lake build` on all 40 SHA-3 targets in two
separate trees with Lean 4.31.0. Both had the restriction solver change,
prebuilt framework dependencies and no cached SHA-3 artifacts. The only
difference was the local index in `elabClone`. Neither build used profiling.

| Target | Scan | Index |
| --- | ---: | ---: |
| `SHA3Security` | 78 s | 64 s |
| `SHA3_OIndiff` | 86 s | 85 s |
| `SHA3OSecurity` | 233 s | 221 s |
| All targets, wall time | 1,104.91 s | 1,082.95 s |

The index saved 21.96 s (2.0%) in this pair of builds. With one run per
version, the exact percentage is sensitive to normal timing variation.
The clearest benefit is faster elaboration of large individual clones.
Across the 40 modules, all 26,685 non-internal declarations had matching
names, types and available values, including proofs. All 29 axiom checks
reported only `propext`, `Classical.choice` and `Quot.sound`.

## 2026-12-26 — Variable name proofs

The kernel now checks keys, prefix lengths and concatenations using explicit
character lists. This keeps the existing encoding and leaves the suffix of a
path symbolic inside a cloneable theory.

I compared `495fcab` with the optimized version using the 40 SHA-3 imports in
`GaudisCrypt.lean`. Both trees had prebuilt dependencies and no cached SHA-3
artifacts. The builds ran concurrently on disjoint CPU sets with
`LEAN_NUM_THREADS=10` and profiling disabled.

| Workload | Before | After |
| --- | ---: | ---: |
| SHA-3 before the clone migration, wall time | 1,619.46 s | 1,602.84 s |
| Prototype, outer `clone GaudisCrypt.SHA3.Gext as A` | 38.322 s | 1.862 s |
| Isolated key proofs for 22 names | 28.827 s | 0.092 s |
| Isolated prefix proofs for 22 names | 26.405 s | 0.261 s |

The full build saved 16.62 s (1.0%) in one pair of runs. Normal variation
could account for that difference. Across the 41 compiled SHA-3 modules,
all 28,520 non-internal declarations matched in name, type and theorem status.
The 29 axiom checks gave identical results.

The last three rows measure separate experiments on one CPU with
`lean -j1 -DElab.async=false`. The prototype nests `ConcreteF1` inside
`Handle0` inside `Gcol0` inside a clone of `Gext`. Both versions imported the
same compiled prototype. Elaboration of the outer clone was about 20 times
faster, and its compiled file grew by 1.0%. All 66 printed types matched.
The optimized version passed all 484 pairwise disjointness checks between
the 22 variables in each of two clones. Both full builds in this comparison used
the old namespace openings. The next experiment changes the clone hierarchy.

## 2026-12-26 — SmartCounter clone exports

The [clone inventory](Dependencies.md#non-local-clones-and-nested-theories)
accounts for 36 non-local clone sites and two nested theories in the source.
Four ordinary `clone export` commands replace namespace openings. The two
copies of `Handle0` each own 20 variables, including their nested clones.
Lean verified all 400 pairwise disjointness judgments across those copies.
`CloneSectionsTest` retains representative cases and checks that two clones
at identical types have separate counters in each security theory.

In `Gconcl_list` the newly exported names include `lemma2` and
`bdistr_expected_one`. The local lemma is now `inv_L_L3.lemma2`, so the SMT
hint resolves unambiguously. The proof uses the exported losslessness theorem.
`Gext` and `Gconcl` need more recursion depth to compare long clone paths.
Neither change requires a new Gaudí rule.

| File | Before migration | With clone exports |
| --- | ---: | ---: |
| `ConcreteF` | 181 s | 250 s |
| `Handle` | 80 s | 97 s |
| `Gcol` | 62 s | 107 s |
| `Gext` | 156 s | 286 s |
| `Gconcl` | 127 s | 211 s |
| `Gconcl_list` | 431 s | 394 s |

The estimated build time rose from 26m 43s to about 31 minutes. The clean
run reached `BlockSponge` after 1,007 s, then encountered the name collision
in `Gconcl_list`. In the checkout, the successful build from `Gconcl_list`
through `SHA3OSecurity` took 850 s. The first five file times above come
from the clean run and the last from the successful retry. The two stages
used different CPU allocations. Their sum estimates the critical path and
excludes failed attempts. It is not a single uninterrupted timing.

All 40 SHA-3 targets built. I compared the types of 15 results from
`Gext.Real_G2` through the final security theorems with the baseline.
For this comparison I mapped the nested names in `Gext.Gcol0` to their
original declarations and represented each global name by its underlying
variable. All 15 types matched after those substitutions. The 29 axiom
reports were identical, with only `propext`, `Classical.choice` and
`Quot.sound`.

## 2026-12-26 — Strict tactics in SHA-3

The comparison starts from the SmartCounter clone exports above. Across 20
proof files, the migration uses `ec_auto` and the strict closers. In `Handle`,
`ec_intro` introduces program values under their binder names. The proof can
then destructure hypotheses separately, without enumerating every value in
the order the tactic happened to introduce it.

| Explicit calls across SHA-3 | Before | After |
| --- | ---: | ---: |
| `equiv_auto` | 208 | 3 |
| `hoare_auto` | 268 | 1 |
| `auto_prep`, `auto_progress`, `auto_close` | 192 | 29 |
| `generalize_reads_all` | 23 | 0 |
| `subst_vars` | 25 | 0 |
| `rename_i` | 20 | 1 |

A call can leave a read of a global both before and after a write. If those
reads are generalized first, the proof loses the link between them.
`ec_prep` now simplifies reads through writes in the goal and hypotheses
before generalizing reads from memories in context. The existing disjointness
proofs justify removing writes outside a module’s globals. Four examples in
`ECProgressTest` exercise this order, including a conditional update for an
arbitrary module. All four fail with the previous tactic.

Some proofs still use the older preparation steps. For example, `Handle`
keeps named pairs from `equiv_exists*` intact where splitting them would
change the hypotheses used by the hand proof. The remaining `rename_i`
names a single hypothesis in a losslessness proof.

All 41 SHA-3 files and 44 Logic test targets built. The types of 31,838
public theorem declarations under `GaudisCrypt.SHA3`, including generated
declarations, matched the starting snapshot directly. The same 29 axiom
reports matched byte for byte.

In a paired standalone run with the same imports, `ConcreteF` took 254 s
before and 226 s after. The final Lake run took 24m 14s with several
targets already built, including `SLCommon` and `ConcreteF` (27 s and
245 s in an earlier stage). These timings do not establish a clean-build
speedup.

### Deferred improvement — Invariant bookkeeping in Handle

In [`PFf_Cf`](../../GaudisCrypt/Examples/SHA3/SmartCounter/Handle.lean#L3945),
the proof repeatedly rebuilds `PJ2` and `PJ2L` from individual facts, then
passes long lists of placeholders to `PJ2_known` and `PJ2_fresh`.

When revisiting this, first try making parameters inferable from the
hypotheses implicit. Check whether the loop proof can reuse the named
invariants directly. Compare the result with EasyCrypt’s proof structure
and measure the build time. If reconstruction still recurs across proofs,
investigate whether tactics can preserve useful hypotheses independently
of variable names and binder order.

## Deferred improvement — Generic oracle losslessness transfer

The [wrapper problem in E14](Exceptions.md#e14--losslessness-for-a-wrapper-around-a-declared-module)
is resolved for SHA-3. The next step is to remove the three manual instantiations
in [the example](../../GaudisCrypt/Examples/SHA3/OracleFreshness.lean).
Keep the existing `glob` semantics and the direct exclusions in the statements.
The names below are proposals.

### Library experiment

1. Start with first-order oracle records and products whose procedures have one
   argument. Retain the nonempty parameter and result types and countable inputs
   used by the existing proofs. Define `OracleLossless` by recursion on the
   interface. A procedure must be lossless, a product requires both components,
   and unit and variable declarations contribute no obligation.
2. Use `ModuleTypeRep.holesApp`, `extOf` and `Module.representable_of_firstOrder`
   from [Representation.lean](../../GaudisCrypt/Logic/Representation.lean).
   Allocate one fresh variable for the union of all oracle globals. Copy each
   procedure using the [existing library construction](../../GaudisCrypt/Lib/EC/OracleFreshness.lean).
   Check whether `ModuleExpression.rebuild` suffices to assemble the copy.
   It rebuilds variable declarations as empty, so prove that extraction recovers
   the copied procedures and that the reconstructed globals avoid the chosen set.
   Preserve sharing across records, even if the original globals overlap.
3. Prove a single `lossless_of_fresh` theorem. If a client terminates almost surely
   for every lossless oracle avoiding a finite set `S`, it does so for every
   lossless oracle disjoint from the client. Discharge the simulation premises of
   `lossless_transfer` once by induction. Start with the two calls `f` and `fi`
   in `switching_lossless` and check `ConcreteF.Real_Concrete` before proceeding.

### Adoption criteria

- Exercise the single `get` interface and the paired functionality and primitive.
  The latter needs a projection of the client's `distinguish` field. Keep the
  original order of the user-facing losslessness hypotheses.
- Try ordinary lemma application first. If unpacking the premises recurs, consider
  a thin tactic such as `ec_fresh D` that selects the exclusion set and exposes
  the usual procedure hypotheses. It must work independently of local binder names.
- Remove the example-specific file only after all three interfaces work. Rebuild
  SHA-3 and compare theorem signatures, axioms and elapsed time under comparable
  cache and thread settings. Reassess before changing any framework internals.

### Scope of the argument

Disjointness from a wrapper does not imply disjointness from every global of
its argument. If the wrapper calls an oracle and ignores a declared `x`, that
oracle may legally write `x`. Moving its state to a fresh slot can preserve
the return value while changing whether `x` was written. Any later transfer
result for postconditions must prove that the observations and the assumptions
on the oracle survive the simulation. Keep explicit exclusions for named state
that must be protected.
