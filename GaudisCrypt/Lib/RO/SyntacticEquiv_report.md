# Lazy and eager sampling for syntactic adversaries

For a module proof, start with the [library guide](../README.md).
This walkthrough covers the transfer and coupling results for a procedure
with an oracle hole.

1. [TransferInstantiate](TransferInstantiate.lean) proves
   `ProgramDenotation.transfer_instantiate_of_fvP` by commuting table completion
   through the adversary's program.
2. [ROCouplingEquiv](ROCouplingEquiv.lean) proves `prhl_instantiate_of_fvP`
   and `prhl_instantiate_of_glob` by preserving a relation between two runs.
3. [GlobTransfer](GlobTransfer.lean) gives the corresponding results for
   games and observable events.

## 1. The setup, intuitively

A **random oracle** is a random function `input → output` the adversary queries.
Two standard ways to implement it:

* **Lazy** (`lazy_query`): begin with an *empty* table. On a query, if the input
  is already cached, return the cached value; otherwise sample a fresh random
  output, **store it**, and return it. (Sampling happens *on demand*.)
* **Eager** (`random_oracle_query`): at the very start, sample the *entire*
  function `input → output` and store it. On a query, just *read* the table.
  (All sampling happens *up front*.)

To any adversary these look the same — the output distribution is identical.
We want to prove that for *any* `A`, by induction on the structure of `A`.

### Why we cannot prove `A[lazy] = A[eager]` literally

These two programs are **not equal as programs**. They sample at *different
times* (lazy on-demand, eager up-front), so their *intermediate states* differ.
Any literal equality of the syntax trees, or of step-by-step behaviour, is false.
We need a coarser, semantic notion of "same".

---

## 2. The bridge: `convert`

The repository already provides the crucial gadget. `convert` (in `TransferConvert.lean`)
takes a *lazy* state (a partial table, some entries undefined) and **fills in all
the missing entries with fresh uniform samples**, turning a lazy state into an
eager-looking one.

The atomic fact (already proven: `lazy_query_convert_eq_convert_random_oracle_query`):

```
lazy_query x ; convert   =   convert ; random_oracle_query x
```

> *Query lazily and then fill in the rest of the table* = *fill in the whole
> table first and then read.* Both end with a fully-sampled table and the same
> answer distribution.

This single equation is the seed. Everything in Theorem 1 is about lifting it
from one query to a whole adversary.

---

## 3. Theorem 1 — `convert` slides across the whole adversary

**Statement (transfer form).** For a local adversary `A`,

```
A[lazy] ; convert   =   convert ; A[eager]
```

**The picture.** Think of `convert` as a token sitting at the *right end* of the
program. The theorem says the token can **slide all the way to the left**, and as
it passes each *lazy* query it rewrites it into an *eager* query. By the time it
reaches the start, every query has flipped from lazy to eager.

### 3.1 A generic sliding calculus (`transferBy`)

We abstract "`c` slides across, value preserved" into a relation parameterised by
*any* program `c`:

```
transferBy c p q   :=   (p >>= fun a => c >>= fun _ => pure a)  =  (c >>= fun _ => q)
```

(`ProgramDenotation.transfer` is exactly `transferBy convert`.) We then prove, **once and
generically**:

* `transferBy_pure`, `transferBy_bind` — the token slides across `pure` and
  through `;` (so sequencing is compositional);
* `zoom_pure`, `zoom_bind` — `ProgramDenotation.zoom` (running a program on a *sub-window*
  of the state) is a **monad morphism**;
* `transferBy_zoom` — therefore *any* sliding fact lifts through `zoom`. This is
  what carries the per-query fact (which lives on the global RO state) up to the
  full procedure state.

All of this is fully axiom-clean.

### 3.2 The structural induction (`body_transfer_gen`)

We induct on the seven `StmtWithHoles` constructors. Each case is one move:

| construct | how the token slides |
|---|---|
| `skip` / `pure` | trivially (`transferBy_pure`) |
| `s₁ ; s₂` | slide across `s₂`, then across `s₁` (`transferBy_bind`) |
| `if c then t else e` | slide past the guard, then into the taken branch |
| `while c do t` | the hard case — see §3.4 |
| adversary's own `sample`/assignment | `convert` *commutes* with it (it touches only the RO table, which these ops do not) |
| the **oracle hole** | the seed fires: `lazy_query ↦ eager_query` |

The oracle is modelled as a **hole** in the syntax; filling it (`instantiate`)
plugs in a procedure. The induction is parametric in the hole, so the
"lazy ↦ eager" step is supplied as a hypothesis and the structural plumbing is
uniform.

### 3.3 Locality of an adversary

`Loc A` requires each of the adversary's own operations to commute with
`convert`. The oracle hole uses a separate transfer proof. This distinction
matters because direct writes to the table could erase a completed entry.

[InstantiateCommon](InstantiateCommon.lean) proves `confinedP_of_fv`.
A bound on `fvP_stmt` gives confinement of the individual operations.
The transfer proof uses `confinedP_loc` to obtain locality. The coupling
proof uses `confinedP_locP` with the corresponding compatibility condition
on the invariant.

### 3.4 The hard case: `while` (a Kleene fixed point)

A loop is the *least fixed point* of its body — equivalently the supremum of its
finite unrollings `⊥, body;⊥, body;body;⊥, …`. To slide `convert` through it:

1. couple every finite unrolling of the lazy loop with the *same* unrolling of an
   intermediate transformer `Ψ` whose "exit" branch is `convert`
   (`whileBy_kleene_lazy`);
2. do the mirror for the eager side (`whileBy_kleene_eager`);
3. take the supremum: both sides agree at every stage, hence at the limit, using
   ω-Scott-continuity of `· ; convert` and `convert ; ·`.

`transferBy_while_loop` works with an arbitrary state and conversion.
`transferL_while_loop` specializes it to random oracles. The `Stable`
condition in `Loc` discharges the hypothesis on the guard.

### 3.5 From query *semantics* back to the *syntax* (the bridges)

The theorem is phrased via the syntax's `Procedure.instantiate`, which needs the
oracle to be an actual **syntactic procedure** — `RO_lazy`/`RO_eager`. We encode
the queries with the available statements (`sample` + assignment) and prove the
**bridges** `procedureDenotation RO_lazy_proc = lazy_query` (and eager). The lazy
bridge needs a cached/fresh **case split** and a `funext` argument: in the cached
branch the procedure *re-writes the same value* into the table, which is a no-op
(`set (get s) s = s`).

> *Aside:* a cleaner design would interpret the hole with a *semantic* oracle
> directly (no syntactic procedure, no bridges), but that requires extending the
> denotation layer (Dominique's active file). The bridges are the price of using
> the existing `instantiate` pipeline — and they are now proven.

### 3.6 The procedure wrapper

`A` is a *procedure*: running it means *initialise locals → run the body →
extract `(return value, global state)`*. The body-level transfer lifts to the
procedure level through `transfer_wrapper`, which pushes `convert` through the
init/extract. The one extra requirement: the **return value must not depend on
the RO table** (so that reading it commutes with `convert`).

---

## 4. Theorem 2 — a coupling that preserves an invariant

**Statement (relational `prhl` form).** Given a state relation `P` such that the
oracle preserves it (`h`) and `A`'s own operations preserve it, then

```
prhl P  A[eager]  A[lazy]  (liftPost P)
```

**The picture.** A *coupling* runs the two programs **in lockstep** as one joint
distribution whose marginals are the two programs and whose support lies in
`P`-related pairs. Theorem 2 says: if every step keeps the two runs `P`-related,
the whole adversary does. (This is the form used for game hops / `EncRO`-style
arguments.)

The architecture is the **mirror image of Theorem 1**, in the coupling world:

| Theorem 1 (transfer / equation) | Theorem 2 (coupling / `prhl2`) |
|---|---|
| `Stable` (commutes with `convert`) | `GetOK`/`LocP` (preserves the invariant relationally) |
| `body_transfer_gen` | `body_prhl2_gen` (7 cases via `bind`/`cond`/`while_loop`/`pure_pure`) |
| `transferBy_zoom` | `prhl2_zoom` (lift a coupling through `zoom`) |
| `transferL_while_loop` (Kleene) | `prhl2.while_loop` (synchronized-loop coupling) |
| RO hole via `transfer_lazy_query` | RO hole via `ro_hhole_prhl` (couples `eager_query` vs `lazy_query`, from `h`) |
| `transfer_wrapper` | `prhl_wrapper` |

Two things to note about the coupling cases:

* **`if`** uses a *synchronized* conditional rule: both runs take the **same
  branch** because the guard, evaluated on `P`-related states, returns **equal
  booleans** (that's what `GetOK` guarantees).
* **`while`** uses a *synchronized* loop rule: both loops run the **same number
  of iterations**, the body preserving the invariant each time.

The lifted relation `liftRel P` says "`P` on the global RO states **and identical
locals**" — because the adversary's local computation is byte-for-byte the same on
the eager and lazy sides; only the oracle differs.
