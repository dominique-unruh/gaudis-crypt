# SHA-3 port: deviations from the EasyCrypt structure

Each deviation from the mapping rules in `README.md`, with its reason.  Identifiers: `E<n>`.

## E1: EasyCrypt names are kept verbatim (project convention)

**Rule broken.** The project convention (CLAUDE.md, "Name spaces, file names, naming
convention") asks for Mathlib-style names.

**What we do instead.** The port keeps EasyCrypt's names exactly, including their
capitalization and underscores: `Sponge_coll_resistant`, `eager_invar`, `Gconcl_list`, ….
The Lean file names follow the EasyCrypt file names in the same way.

**Why.** The mapping must be mechanical: from an EasyCrypt name you find the Lean declaration
by `grep`, and the reverse.  It also keeps `Mapping.md` checkable.

## E2: procedure-specific oracle restrictions

**Current convention.** Express a restricted oracle list as a `Module.DependsOnlyOn`
hypothesis on the relevant procedure. For the full list the invariant call tactics derive
representability directly. The original port used an explicit representation as described below.

**Original port.** Besides the restriction on the globals of `D`, the abstract call
required `hD : Module.Representable D ext` (`Logic/AbstractCall.lean`). For any oracle
`O`, applying `D` to `O` has the same denotation as filling a procedure's holes with
`ext O`, using no more state than `D`. The list `ext O` gives the procedures `D` may
call. The original `Module.ECModule D ext` bundled this representation with finite
support (E6).

**EasyCrypt counterpart.** None is needed: `hD` holds in EasyCrypt by construction.
* An EasyCrypt module is program code.  Its module type lists the oracle procedures each
  procedure may call (`{ P.f }`, or all procedures of the parameters when there is no list).
* Applying a functor binds those calls to the given modules.  So "`D` applied to oracles is code
  with its oracle calls filled in" holds by definition.
* EasyCrypt's abstract call rule (`proc inv`, kernel function `equivF_abs_spec` in
  `src/phl/ecPhlFun.ml`) is a trusted kernel rule over that code.  It produces one premise per
  allowed oracle (`OI.allowed`), and it rejects an `inv` that depends on `glob D`
  (`PV.check_depend`).

**Why we need it.** Gaudí's module language is a small λ-calculus (functors, pairs, projections,
nested applications), so the representation must be proven.  Gaudí proves the abstract call rule
as a theorem, by induction over the adversary's code, so it needs that code
(`prhlProc_abstract_call_module`).

**Full oracle lists (2026-11-01).**
`Module.representable_of_firstOrder` (`Logic/Representation.lean`) proves `Module.Representable D
ext` for every functor module `D` over a first-order module type (a tree of products of
procedures, as `moduletype` builds them) whose `ext` is the full list of the type's procedures,
provided those procedures' parameter and result types are nonempty (they live in local slots of
the extracted code).  The representation is extracted from `D`'s own normal form; nested
applications are flattened by `ProcedureWithHoles.substHoles`, with the inliner's term-level
lemmas.  Instances: `PROM.FullRO.RO_Distinguisher.representable`,
`FRO_Distinguisher.representable` (so `RO_Distinguisher.ecModule` needs only finite support).

**Restricted lists (2026-12-04, branch `depends-only-on`).**
`Logic/DependsOnlyOn.lean`: for a functor `D : A → B` and a functor `ext : A → U` that keeps the
allowed part of the oracle, `Module.DependsOnlyOn D ext` says that two oracles which `ext` does
not tell apart give equivalent modules (`Module.Equiv`, `Logic/ModuleEquiv.lean`: equality of
modules up to η at functor types; an equivalence relation, kept by every context).  No denotation
and no procedure with holes in the statement.  `Module.DependsOnlyOn.representable` gives
`Module.Representable D` over the procedures `ext` keeps, given a way back from the kept part to an
oracle (the dropped procedures filled with ones that touch nothing: nonempty result types); the
procedure with holes still comes from the flattening theorem, applied to `D` after the way back.
The same promise as "`D` factors through `ext`" (`Module.FactorsThrough`) when there is a way
back, and strictly weaker without one (`Logic/DependsOnlyOnTest.lean`).  Why not equality of `D`
with one procedure with holes: `Logic/RepresentationTest.lean` (nested applications, a functor
that returns an oracle procedure).

**SHA-3 applications.** `equiv_call (_ : I)` and `equiv_proc (I)` use the hypothesis
for the matching entry point. The tactic in `Logic/ECCallUpto.lean` supports the two
restricted lists used in `Sponge.lean`.

* For `HYBRID_IRO_DIST`, EasyCrypt's `{HI.f}` becomes
  `Module.DependsOnlyOn D HYBRID_IRO.f.utilities.accessorModule`. The tactic fills the
  other fields with trivial modules, proves that projecting back preserves `f`, and uses
  `DependsOnlyOn.representable`. Only the judgment for `f` remains. The experiment itself
  still initializes the oracle. `HybridIRODist_dependsOnlyOn_f` proves the restriction
  for the concrete distinguisher.
* For `SIMULATOR`, `BlockSim_init` expresses EasyCrypt's `init { }` as
  `Module.DependsOnlyOn (Module.comp BlockSponge.PRIMITIVE.init.utilities.accessorModule BlockSim)
  (Module.toUnit _)`. The call uses `DependsOnlyOn.representable_toUnit` and has no oracle
  premise. `SHA3Indiff.SimLast_init` proves the restriction for the concrete simulator.
  The other two entry points may use the entire oracle.

The older `Module.CallsNoOracle` shorthand remains supported. The regression examples
in `Logic/ECProcInvTest.lean` check that a restriction on one procedure leaves the
obligations for its siblings intact.

## E3: a module type that shares its name with a module gets the suffix `_T`

**Rule broken.** EC names are kept verbatim (E1).

**What we do instead.** EasyCrypt keeps module types and modules in separate namespaces:
`IRO.eca` has both `module type IRO` and `module IRO`, and `SecureORO.eca` has both
`module type RF` and `module RF`.  In Lean they would clash, so the module type is named
`IRO_T` (`RF_T`).

**Affects** `IRO.eca` and `SecureORO.eca`.  These are the only two clashes in the development,
found from the inventory.

## E4 (resolved 2026-10-31): clones of a theory at the same types shared module variables

This exception no longer applies.  Generic modules declared their variables once
(`global_var PRP.RP.m : FMap D D`), so two clones at the same types shared them, where EasyCrypt
gives each clone its own copy.  `Gconcl_list` needs two random oracles at the same types in one
game (`F` and its clone `F2`, both `block list -> block`), so the sharing would have changed the
game.

**Now**: generic modules take their variables as lens parameters (`PRP.RP.RP D dD m mi`,
`PROM.FullRO.RO … m`, `IRO.IRO … mp`, `Strong_RP_RF.ARP … coll m mi`).  Each clone declares its
own `global_var`s under EasyCrypt's names (`Perm.m`, `F.RO.m`, `F2.RO.m`, `ROhandle.FRO.m`,
`Switching.PRPi.m`, `BIRO.IRO.mp` …) and passes them, as EasyCrypt's clone semantics demands.

## E5: whole-module aliases are modules of their own

**Rule broken.** EasyCrypt's `proc f = M.g` makes `f` the very procedure `M.g`, and
`module M (F) = N(F)` makes `M(F)` the very module `N(F)`.

**Procedure aliases: kept.** Since 2026-11-19/20 the `module` command has `proc f = c;`
(`notes/ModuleProcAlias.md`): `X.f.apply_simp` rewrites the alias to `c`, `stmt_inline*` and
`equiv_proc` treat a call of it as a call of `c`, `equiv_call` and `sim` see two aliases of one
procedure as that procedure.  Every procedure alias of the port is EC's: `Gconcl_list`'s `IF'`,
`Valid2`, `D2`, `D3`, `D5`, `D6`, `DValid`, `SimLast`'s `f`, `fi`, `S2`'s procedures;
`SecureORO`'s `RF`, `Bounder`; `SHA3_OIndiff`'s `FSome`; `IndifRO_is_secure`'s `FInit`, `GetF`,
`SInit`, `FM`, `DColl`; `SHA3Security`'s `CSetSize`, `FSetSize`, `DSetSize`; `SHA3OSecurity`'s
`FSetSize`, `FInit`, `PInit`, `OF`, `ExtendOutput`, `ExtendSample`, `Fill_In`, `Dist`.  (They were
procedures calling the aliased one, one call more; converting them dropped that call's `inline`
and shifted the inlined locals' names back to EC's.)

**What we still do instead: whole-module aliases.**
* `Gconcl_list.S2(F) = S(Last(F))`: `S` returns `SLCommon`'s `PRIMITIVE`, `S2` must be
  `BlockSponge`'s (one EC module type, two Lean instances), so `Module.comp` does not do; `S2` is a
  module of its own whose three procedures are aliases of `S(Last(F))`'s.  `D5`, `D6` write
  `S2(…)` where EC writes `S(Last(…))`.
* `Gconcl_list.Simplify_Simulator.L(F) = IdealIndif(BIRO.IRO, Simu(F), DRestr(D))`, used as an
  `IRO2.RO_Distinguisher` (`LF`): its `distinguish` calls the game's `main` (one call more).
  The alias itself is there too (`L`); what the wrapper adds is the argument of EC's
  `d_in_t = unit`, which a procedure without parameters does not have here.
* (Done 2026-12-05: `Sponge.LowerDist(D, F) = D(RaiseFun(F))` is the alias, `proc distinguish =
  D(RaiseFun(F), P).distinguish`.  A call of an alias is read as the call of the aliased
  procedure right after `proc` (`ECProc.aliasNorm`), so the rules of an abstract call apply to
  it; EC's `exact (Dist_lossless (RaiseFun(F)) P …)` is `module_norm; exact
  Dist_lossless(RaiseFun(F), P) …`.)

**How to remove it.** A module-level alias (`module X = expr`, the module expression itself), or
`Module.comp` where the module types agree (`BlockSponge.Sim`).

**Checked 2026-12-06.** `D5`, `D6` do elaborate with EC's `PC(S(Last(…)))` (the argument is taken at
`PC`'s parameter type).  But `L4`'s simulator is `S2`, and the call of `D(…, PC(S2(…)))` in `L4` is
then not recognised as `D5(D)`'s (`equiv_call (F.FullEager.RO_LRO_D (D5(D)) _)` fails): the two
are equal only through `S2`'s three procedure aliases.  So `S2` stays in `D5`, `D6` until `S2` is
the module expression itself.

## E6 — Freshness of local modules and clone variables

**Current formulation on `glob-definition2`** (2026-12-23)

The switching proof in `Strong_RP_RF` chooses a typed name for its local Boolean
flag with `VariableName.exists_fresh`. The finite set it avoids includes both
oracles and the bounded distinguisher. For fixed clone variables, the port
records the required exclusions in the module restrictions. See [E14](#e14--losslessness-for-a-wrapper-around-a-declared-module)
for how these restrictions pass through wrappers.

### Historical footprint formulation

**Rule broken.** A Lean statement has the EasyCrypt statement's hypotheses, no more.

**Why.** EasyCrypt gives a `local clone` (or a `local module`) declared in a section new variables,
disjoint from those of every module the section declares (`declare module D`).  The section's
lemmas may rely on that, and the non-local results do not mention the local variables at all.  A
fixed `global_var` cannot express this freshness: nothing stops an arbitrary `D` from touching it.
A local lemma would then need a hypothesis `D` disjoint from it, and the non-local result, which
is proven from the local lemmas, could not discharge that hypothesis.

**What we do instead.** The variables of a local clone are lens parameters of the local declarations
that mention them, with hypotheses that they are fresh for the section's modules:
* in `Sponge`'s `HybridIRO` section, `ERO`'s `ERO_RO_m`, `ERO_FRO_m` (hypotheses `_hDd`, `_hERO`);
* in `Sponge`'s last section, `HIRO`'s `HIRO_Lazy_mp`, `HIRO_Eager_mp` (`HIRO_fresh`, which also
  asks them finitely supported, as `HybridIROExper_Lazy_Eager` needs; `IdealIndif_IRO_BlockIRO`
  chooses them with `Footprint.exists_fresh`).
* in `SecureRO`, `SecureORO` and `SHA3OSecurity`, the variables of the sections' local modules
  (`SecondPreimage2.m2`, `D1.m1`, `Log.m`, `RFList.m`, `Dist_of_P2Adv.m` …; `LocalFresh` in
  `SHA3OSecurity`, and `SecondPreimage.DistFresh` for `Dist_of_P2Adv.m`, which also keeps `Log.m`
  and `Dist_of_P2Adv.m` off `SORO.RO.FRO.m`: that section's `A` avoids `SORO.RO.FRO` beyond
  `ARestrictions`).

The non-local results (`HybridIROExper_Lazy_Eager'`, `IdealIndif_IRO_BlockIRO`, `conclu`,
`conclusion`) have exactly EasyCrypt's hypotheses.  Their proofs need a **fresh-variable lemma**.

**The fresh-variable lemma needs finite support (2026-11-01).**  It is false for an arbitrary module,
representable or not: a statement's getters are arbitrary functions of the state, so a module may
read every `ℤ`-typed slot, and then no `ℤ` variable is fresh for it.  EasyCrypt's modules have
finitely many global variables.  `Logic/FreshVariable.lean` states that as
`Footprint.FinitelySupported` (the footprint lies within the slots of finitely many variable names)
and proves `Footprint.exists_fresh`: under it, there is a fresh variable of any nonempty type, itself
finitely supported, so several can be chosen in turn.  The non-local results therefore need finite
support of their abstract modules.  It is bundled with representability (E2): every abstract module
of a ported statement carries `Module.ECModule D ext := Module.Representable D ext ∧
(FVP.fvP D).FinitelySupported` ("`D` is an EasyCrypt-like module"; `SIMULATOR.ECModule` for a
simulator), decided 2026-11-01.

**Module variables of the generic theory, too (2026-11-01).** A fresh variable must avoid the
section's own module variables as well, and those are lens parameters (E4).  So a non-local result
that picks fresh local variables also takes finite support of the lens parameters it must avoid.
First case: `Sponge`'s `HybridIROExper_Lazy_Eager'` and `HybridIROExper_Lazy_Eager` take
`HybridIROLazy_mp.footprint.FinitelySupported` and `HybridIROEager_mp.footprint.FinitelySupported`.
A clone instantiating them with `global_var`s discharges them by
`Footprint.FinitelySupported.varLens`.

**Applied everywhere (audit 2026-11-01).** Every `local clone` and every `local module` with
variables in the development:
* `ConcreteF`: the clone `Switching` (`PRPi_m`, `PRPi_mi`, `ARP_coll`, `ARP_m`, `ARP_mi`,
  `DBounder_FBounder_c`; `DoubleBounding`);
* `Gcol`: `Gcol.count` (`Gcol_count`; `Pr_col`, `G1_col`);
* `Gext`: `ReSample.count` (`ReSample_count`; `Pr_ext`, `EG2_Gext`, and `RROset_inv_lt` with only
  `GcolFresh ReSample_count`, outside `G1` and `C`: it does not call `D`); `Real_G2` picks it with
  `Footprint.exists_fresh`;
* `Gconcl_list`: the clone `IRO2` (`IRO2_RO_m`; `equal1`, `equal2`);
* `Sponge`, `SecureRO`, `SecureORO`, `SHA3OSecurity`: as listed above.
  `SecureRO.RO_is_second_preimage_resistant` (proven 2026-11-01) picks `SecondPreimage2.m2` and
  `D1.m1` fresh, so it takes finite support of `Bounder.bounder`, `Counter.c`, `RO.m`, `FRO.m`
  (the clone's variables, lens parameters); `IndifRO_is_secure`'s
  `second_preimage_resistant_if_indifferentiable` passes the same four on for `SRO`.
  `SecureORO.RO_is_preimage_resistant` (proven 2026-11-02) picks `Preimage2.hash` fresh and takes
  finite support of `Bounder.bounder`, `RO.m`; `SecureORO.RO_is_second_preimage_resistant` picks
  `SecondPreimage2.m2`, `D1.m1` fresh and takes finite support of `Bounder.bounder`, `RO.m`,
  `FRO.m`.

The other local clones have no module variables (`ConcreteF`'s `ProdSampling`), or clone a theory
whose own local modules do not survive the clone.  `Gconcl`'s `local clone import Gext as Gext0` is
the exception: its (non-local) module variables are fixed `global_var`s (E13).


## E7 — Restrictions on named global variables

The current declaration `X <: T {-M}` excludes the variable names associated with
`M`. A wrapper's upper bound may contain names that disappear during reduction.
See [E14](#e14--losslessness-for-a-wrapper-around-a-declared-module). The logic can
still use footprints internally to justify frames.

### Historical footprint formulation

**Rule changed** (2026-11-01, Denis's decision; evaluation in `GlobGranularity.md`).  EasyCrypt's
`X <: T {-M}` for a module `M`, and a restriction like it in a lemma's or an axiom's premise
(`forall (F <: FUNCTIONALITY {-A})`), is

```
FVP.fvP X ≤ ((FVP.fvP M).glob ⊔ …)ᶜ
```

and no longer `FVP.fvP X ≤ (FVP.fvP M ⊔ …)ᶜ`.  `Footprint.glob` (`Logic/Granular.lean`) is
EasyCrypt's `glob M`: the slots of the variables `M`'s footprint touches, whole (its granular
cover under `variableGranularity`, whose grains are the variables).  Restrictions against
variables (`{-Bounder}` as `Bounder.bounder.footprint ⊔ Counter.c.footprint`, `{-C}` as
`C.footprint`) are unchanged: they are variables already.

**EasyCrypt counterpart.** Exactly `{-M}`: EasyCrypt's memory is a set of variables, and `{-M}`
excludes every variable of `glob M`.  The previous translation was weaker: two modules can have
disjoint footprints and still touch the same variable (one `v.1`, the other `v.2`).

**Why.** A one-sided run of an abstract procedure (EC's `call{1}`, as in `IndifRO_is_secure`'s
`GIdeal_Collision_RO`) must leave `={glob A}` intact, and the framework can frame a run only
against a region with a reset (`CounterExamples/FramingNeedsReset.lean` shows that
footprint-disjointness alone does not frame).  A `glob` is a lens region, so it frames
(`ProgramDenotation.preserves_touched_of_glob`).

**Consequences.**
* All 53 such hypotheses (52 in the SHA-3 files, 1 in `Lib/EC/Strong_RP_RF`) and the named
  restriction footprints (`SHA3Indiff.DistRestrictions.footprint`) were converted.
* A hypothesis about an abstract module's `glob` is a premise about whole variables, so a lemma
  with it in a hypothesis position asks more, and one with it in a premise (`D_ll`, `∃ S`) gives
  more: both as in EasyCrypt.
* `glob M ≥ fvP M` (`Footprint.le_glob`), so the old form follows; `fp_disjoint` uses it.  For a
  concrete module, `glob` is bounded by its variables (`FinitelySupported.glob_le_compl_varLens`).
* An abstract module against the module variables of a *generic* theory (lens parameters, E4/E6)
  is stated the other way round, as `(FVP.fvP X).glob ≤ (vars)ᶜ` (2026-11-02, `Strong_RP_RF`'s
  `Conclusion`, `PartialConclusion`, `pr_PRPi'_Indirect_ARP`): a lens parameter need not be a
  single variable, and `glob X` is outside it only if said so.  For `global_var` instances it
  follows from `FVP.fvP X ≤ (vars)ᶜ` and `X`'s finite support, which `fp_disjoint` does
  (`varLens_le_compl_glob`); `fp_disjoint` uses a hypothesis `glob X ≤ Sᶜ` for a lens parameter in
  `S` (and any `T ≤ Sᶜ` for a region `T`).

## E8: the abstract call rule's side conditions in a generic theory

**Rule added** (2026-11-01).  Where a lemma of a generic theory calls an abstract adversary with
the abstract call rule (`prhlProc_abstract_call_module`), it has two more hypotheses:
* `[Countable T]` for the type `T` of the oracle's arguments (the rule's `hc`): the coupling of
  the adversary's runs is glued along the oracle calls, which needs countably many call points;
* `[Lens.Disjoint X Y]` for the theory's module variables that make up the oracle state (E4: they
  are lens parameters), which the invariant reads as one lens (`Lens.pair`).

First used in `IndifRO_is_secure` (`GIdeal_Collision_RO`, and the three
`*_resistant_if_indifferentiable`): `[Countable f_in]` and the three disjointness instances of
`SRO_Bounder_bounder`, `SRO_Counter_c`, `SRO_RO_m`; the preimage lemmas also
`[Lens.Disjoint SRO_RO_m DPre_h]` (resp. `D2Pre_m2`), since `DPre.h` is read right after
`RO.init` writes `RO.m`.  `SecureRO.RO_is_collision_resistant` and `RO_is_preimage_resistant`
(EC's `fel` over the adversary) take `[Countable «from»]` and the disjointness of
`Bounder_bounder`, `Counter_c`, `RO_m`.  `RO_is_second_preimage_resistant` also uses `FullEager.RO_LRO_D`
(below): `[Countable «to»]`, `[Lens.Disjoint RO_m FRO_m]`, and `Bounder_bounder`, `Counter_c`
disjoint from `FRO_m` (`D1(A)` touches them and must stay outside `RO.m`, `FRO.m`); so does
`second_preimage_resistant_if_indifferentiable` for `SRO`.
`SecureORO`'s three lemmas (proven 2026-11-02) likewise take `[Countable «from»]` and
`[Lens.Disjoint Bounder_bounder RO_m]` (no `Counter` there); `RO_is_second_preimage_resistant` also
`[Countable «to»]`, `[Lens.Disjoint RO_m FRO_m]`, `[Lens.Disjoint Bounder_bounder FRO_m]`
(`RO_LRO_D (D1(A))`).
`Sponge`'s `Exper_HybridIROLazy_LRO` (resp. `Exper_RO_HybridIROEager`) takes
`[Lens.Disjoint HybridIROLazy_mp ERO_RO_m]` (resp. `[Lens.Disjoint ERO_RO_m HybridIROEager_mp]`):
the invariant `HybridIROLazy.mp{1} = ERO.RO.m{2}` relates two oracle states, read as one lens.  The
argument type `block list * int` is countable outright (`block` is finite).
`PROM.FullRO.RO_FRO_D`, `FullEager.LRO_RRO_D` and `FullEager.RO_LRO_D` take
`[Countable in_t] [Countable out_t]` (the arguments of `get` and `set`) and
`[Lens.Disjoint RO_m FRO_m]`; `FullEager.eager_D` and `Eager_1_2` take the countability.  So
`Sponge.HybridIRO.LRO_RO` takes `[Lens.Disjoint ERO_RO_m ERO_FRO_m]`, which
`HybridIROExper_Lazy_Eager'` discharges by choosing `ERO_FRO_m` fresh for `ERO_RO_m` as well.
`Lib/EC/Strong_RP_RF` (2026-11-02): the abstract calls of `D` (`pr_PRPi_PRPi'_Indirect`,
`PRPi'_Indirect_eq`, `pr_PRPi'_Indirect_ARP`, `pr_PRFi_collision`) take `[Countable D]` and the
disjointness of the module variables they read as one lens: `PRPi.m`, `PRPi.mi`,
`PRP_indirect_bad.bad`, `ARP.m`, `ARP.mi`, `ARP.coll`, `DBounder.FBounder.c` (all pairs, as
instances); `Conclusion` and `PartialConclusion` the same for the theory's variables, plus their
finite support (E6, to choose `PRP_indirect_bad.bad` fresh).

**EasyCrypt counterpart.** None needed.  EasyCrypt's distributions are discrete, which the rule's
countability stands in for, and distinct module variables are distinct memory locations.  A clone
that instantiates the lens parameters with `global_var`s discharges the disjointness by instance
search; the SHA-3 instance of `f_in` is `List Bool`, countable.

## E9: IterProc's permutation lemmas are denotational equalities

**Rule broken.** A Lean statement is EasyCrypt's statement.

**What EasyCrypt states.** `iter_cat`, `iter_perm`, `iter1_perm` (theory `IterProc`) are `equiv`s
between iterations over related lists, with `={glob O}` before and after, under `iter2_eq`
(`equiv[Iter(O).iter_12 ~ Iter(O).iter_21 : ={glob O, t1, t2} ==> ={glob O}]`).

**What we state.** Equalities of denotations (`Lib/EC/IterProc.lean`): e.g. `iter_perm` says
`procedureDenotation (Iter(O).iter) l₁ = procedureDenotation (Iter(O).iter) l₂` for `l₁ ~ l₂`, if two
calls of `O.f` commute denotationally.  EC's `Iter(O).iters` and `Iter(O).iter_1s` are spelled as the
composite denotations they stand for.  `iter_ll` and `iter_inv` are as in EasyCrypt.

**Why.** `={glob O}` for an arbitrary `O` needs a frame for `O`'s footprint (E7), while the
denotational form holds for every `O` with no hypothesis on it, is strictly stronger (it gives
EC's `equiv` under any relation), and is used by rewriting the iteration inside a judgment, where
EC uses `call (iter1_perm …)` or `transitivity`.  The proofs go through one characterization,
`Iter.iter_denotation` (the iteration is the calls of `O.f` in order).

## E10: PROM's eager lemmas are stated at equality invariants

**Rule broken.** A Lean statement is EasyCrypt's statement.

**What EasyCrypt states.** `eager_init` … `eager_allKnown` and `eager_D` (`PROM.FullEager`) are
`eager` judgments with partial-equality invariants, e.g.
`eager [RRO.resample();, FRO.get ~ RRO.get, RRO.resample(); : ={x, FRO.m} ==> ={res, FRO.m}]` and
`eager [RRO.resample();, D(FRO).distinguish ~ D(RRO).distinguish, RRO.resample(); :
={glob D, FRO.m, arg} ==> ={FRO.m, glob D} /\ ={res}]`.

**What we state.** The same judgments (`ProgramDenotation.eagerR`, with the block
`RRO.resampleDen`) at equality of the whole global state before and after, for equal arguments.
For the oracle procedures, which touch only `FRO.m`, this says the same as EasyCrypt's.

**Why.** The eager calculus composes equality-invariant judgments (`eagerR_seq`, `eager_call`,
`eager_call_module`): EasyCrypt's `eager proc` rule is `eager_call_module`, which needs no `={…}`
of the adversary since its steps swap with the block by footprint disjointness.  EasyCrypt's form
with an invariant follows by a self-coupling of one composite
(`ProgramDenotation.eagerR_of_self_right`), where a use needs it.

## E11: the up-to-bad abstract call rule asks the adversary lossless with both oracles

**Rule broken.** A Gaudí rule has EasyCrypt's premises.

**What EasyCrypt asks.** `call (: bad, invP, invQ)` on an abstract procedure (`equivF_abs_upto`,
`src/phl/ecPhlFun.ml`) asks: `A` lossless whenever its oracles are (`islossless`, from `D_ll`);
per oracle, the equivalence up to `bad`; the left oracle lossless and keeping `invQ` once `bad{2}`
holds (`phoare … = 1`); the right one lossless and keeping `bad /\ invQ`.

**What we ask.** `prhlProc_abstract_call_upto(_module)` (`Logic/AbstractCallUpto.lean`) asks `A`
lossless with each of the two given oracle instantiations, and the per-oracle `invQ`/`bad`
preservation as Hoare triples (`hoareProc`, no losslessness).  A caller derives the first from
`D_ll` with the two oracle modules, which needs them lossless everywhere, not only after `bad`.

**Why.** The coupling after `bad` is independent, so both remaining runs must be lossless.  The
Gaudí proof gets that from the losslessness of the whole run (`LosslessAt.of_bind`: almost every
intermediate state then has a lossless remainder).  EasyCrypt's weaker premise needs an argument
over every oracle behaviour (`A` lossless for *all* lossless oracles, applied to oracles that
replay the run's history), which the Gaudí rule does not formalize.  The oracles of the SHA-3 uses
(`SLCommon.Pr_restr`, `Handle.eca`) are lossless everywhere, so nothing is lost there.

## E12 — Sampling and loops in the two security proofs

**EasyCrypt.** `equiv_ro_iro` (`SHA3Security.ec`) and `rw_RF_List_While` (`SHA3OSecurity.ec`) go
from a sampling of `dlist` to a loop by two `transitivity` steps, through `Sample.sample` and
`LoopSnoc.sample` (theory `Program`, `Sample_LoopSnoc_eq`).

**First version.** The original port omitted `Sample`, so the two steps were one, through
`LoopSnoc.sample`, its first leg a sampling against the call of `LoopSnoc.sample`
(`dout_LoopSnoc`, `dlist_LoopSnoc`: `prhlStmt_seq_sample_run_map_right`, `prhlStmt_dlist_left`,
from `LoopSnoc.sample_denotation`).

**Closed (2026-12-06).** `Sample` and `Sample_LoopSnoc_eq` are in the theory `Program`
(`Lib/EC/DList.lean`, `Lib/EC/DListSample.lean`), and both proofs are EC's scripts with its two
`transitivity{1}` steps: `rw_RF_List_While` (`SHA3OSecurity`: `inline*; auto` and `call
(Sample_LoopSnoc_eq)`) and `equiv_ro_iro` (`SHA3Security`: `rnd to_list (fun x => oget (of_list
x))` with EC's conditions as side goals, then `call Sample_LoopSnoc_eq`).  The lemmas
`dlist_LoopSnoc`, `dout_LoopSnoc` and `dout_dlist` that stood for the first step are gone.
As of 2026-12-26, the first step of `equiv_ro_iro` also uses EasyCrypt's exact relation
`={glob SRO.RO.RO, x} ==> ={glob SRO.RO.RO, r}`. The concrete oracle's only global is its
map, so the existing rewrite applies directly.

**Closed (2026-11-18).** E12 also covered `BlockGen_loop_direct` (`Sponge.ec`), proven by two
equivalences through an auxiliary module `BlockGenCall` for want of a `bypr` rule, and EC's
`transitivity{2}` through code blocks in `HybridIROEagerTrans_BlockSpongeTrans_next_block`
(auxiliary modules `NextBlockSplitLoop`/`NextBlockSplitDirect`).  The latter is EC's
`transitivity{2}` since the port; `BlockGen_loop_direct` is EC's script since 2026-11-18:
`bypr (res{1}) (res{2})` (`Logic/ByPrEquiv.lean`), `byphoare` for `BlockGen.direct`, `byequiv`
with EC's `seq 2 2` and `while` for `BlockGen.loop` against `LoopSnoc.sample`, then
`PrLoopSnoc_sample` and `dlist1E`.

## E13 — Freshness of the local clone in `Gconcl`

The current `declare module D` in `Gconcl.lean` lists the additional globals
to exclude. The ordinary clones now own their maps. In particular,
`Gext.Gcol0.Handle0` is separate from `Gconcl_list.Handle0`. The local
`Gext0` is still represented by opening `Gext`, so the first copy must
remain outside the adversary's globals. The callers carry the corresponding exclusions through their module
binders. This preserves a source-level freshness requirement while making the
exclusions visible in the Lean theorem type. The older predicates below no
longer occur in the public statements.

### Historical formulation with `Gext0Fresh`

**Rule broken.** A Lean statement has the EasyCrypt statement's hypotheses, no more (as E6).

**Why.** `Gconcl.ec` declares `D <: DISTINGUISHER {-C, -Perm, -F.RO, -F.FRO, -S, -Redo}` and then
`local clone import Gext as Gext0`.  The clone copies `Gext` and, through its `clone export`s,
`Gcol`, `Handle`, `ConcreteF` and `ROhandle`, so `G1`, `PF`, `ROhandle.FRO`, `ROhandle.RO` are new
modules that `D` cannot touch.  The local games `G3`, `G4` and `Gext`'s `Real_G2` rely on it: their
oracles read and write `G1.m`, `G1.mh`, `FRO.m` … around `D`'s call.  In Lean those theories were
ported as plain theories: their module variables are fixed `global_var`s (`G1.m`, `PF.m`,
`ROhandle.FRO.m` …), not lens parameters, so the E6 remedy (lens parameters, chosen fresh with
`Footprint.exists_fresh` in the non-local result) is not available without making `Handle`,
`Gcol`, `Gext` and `ConcreteF` generic over their variables.

**What we do instead.** `Gconcl.Gext0Fresh D` (`D` outside `PF.m`, `PF.mi`, `G1.m`, `G1.mi`, `G1.mh`,
`G1.mhi`, `G1.chandle`, `G1.paths`, `G1.bext`, `G1.bcol`, `FRO.m`, `ROhandle.RO.m`) is a hypothesis of
the local lemmas `G2_G3`, `G3_G4`, `G4_Ideal` (as E6 allows) and of the non-local `Real_Ideal`.  With
`DRestrictions D` it gives `Real_G2`'s restriction.

**Consequences.** `Gconcl_list` uses `Real_Ideal` (for `A(D)`), so its results need `Gext0Fresh`
for the distinguisher it builds, and so on up to `SHA3Indiff`'s final theorem: the adversary must not
touch these proof-internal variables.  Propagated to `Gconcl_list` (its own `Gext0Fresh`, at
`BlockSponge`'s `DISTINGUISHER`: `concl`, `neg_D_concl`, `Inefficient_Real_Ideal`, `Real_Ideal`) and
to `SHA3Indiff` (`SHA3Indiff.Gext0Fresh Dist`, at the bit level: a hypothesis of `security` and of
the final `SHA3Indiff`).  And to `SHA3Security`: its sections' adversaries `A` get the hypothesis
`AGext0Fresh A` (the same variables), so that `DSetSize(D(A))` satisfies `SHA3Indiff`'s
`Gext0Fresh`.  And to `SHA3_OIndiff`: `SHA3OIndiff`'s `Dist` gets `OGext0Fresh Dist`, so that
`OD(Dist)` satisfies it.  And to `SHA3OSecurity`: its sections' adversaries get `AGext0Fresh A`
(over `Gext0Vars.footprint`), so that `Dist_of_P*Adv(A)` satisfies `OGext0Fresh`.

**How to remove it.** Make the variables of `Handle`, `Gcol`, `Gext` (and `ConcreteF`'s `PF`) lens
parameters, as `Sponge`'s `HybridIRO` section does (E6), and pick them fresh in `Real_Ideal` with
`Footprint.exists_fresh` (under finite support of `D`, which `Module.ECModule` provides).

## E14 — Losslessness for a wrapper around a declared module

**Current formulation on `glob-definition2`** (2026-12-26)

Use a direct exclusion whenever the modules are in scope. For instance, the oracles
in `SHA3Indiff.SHA3Indiff` exclude `Dist` with `{-Dist}`. In `Sponge.conclusion` the
distinguisher excludes `BlockSim` alongside the other modules in its declaration.
The top-level theorems in `MainTheorem` take no separate bound on the globals.

A generic lemma can receive a wrapper whose argument is only in scope at the
call site. In an equality, Gaudí reads `glob (Neg_D D)` as `glob D`, following
EasyCrypt. A module restriction uses the globals of the normalized expression.
For example, if `D` declares a variable that its procedure ignores, `Neg_D(D)`
can lose that variable. An oracle disjoint from the wrapper could then overlap
`D`, so the caller could no longer apply its losslessness hypothesis.

In these lemmas the caller supplies the relevant globals once. For example,
`SHA3Indiff.security(OD(Dist), (by ec_region Dist, Counter.c))` includes the
distinguisher and the wrapper's counter. The counting section of `SLCommon`
shows how a generic lemma receives the bound.

```lean
declare module D <: DISTINGUISHER {-C, -P, -CO} with glob R
variable (D_ll : ∀ (F <: DFUNCTIONALITY {-R}), ∀ (P <: DPRIMITIVE {-R}),
  islossless P.f → islossless P.fi → islossless F.f → islossless D(F, P).distinguish)
```

`Module.ECGlob D R` proves `globalsOfModule D ⊆ R`. The `RestrictedRegion` instance proves
that `R` is disjoint from the excluded globals. Taking `R = globalsOfModule D` recovers
the restriction on the declared distinguisher. A wrapper that adds state passes a
larger set, as in `Gconcl.Real_Ideal(A(D), (by ec_region R, C))`.
Here `ec_region` constructs `R ∪ globalsOfModule C` using the existing restriction syntax.
The restriction solver checks the inclusion and disjointness at that application.
The switching proof chooses its local flag outside the finite set using
`VariableName.exists_fresh`.

### Why the generic lemmas still take a bound

The direct signatures `{-D, -C}` for `A_lossless` and `{-D}` for `Neg_D_lossless`
work in isolation. The problem occurs when `neg_D_concl` applies `concl` to
`Neg_D(D)`. If `concl` mentions only its own module parameter, its premise
requires losslessness for every oracle disjoint from `Neg_D(D)`. The caller
has that guarantee only for oracles disjoint from `D`.

An equivalent encoding declares `Extra <: Module.Varset` with the same exclusions
as `D` and uses `{-D, -Extra}` on the oracles. Every admissible `R` can be passed
as `Module.varset R` because `R` already contains the globals of `D`. Conversely,
the union of the globals of `D` and `Extra` is an admissible `R`. This duplicates
the exclusion list. It also needs a union proof at the nested call and an explicit
`Module.ECGlob` instance for the up-to-bad call in `SLCommon.Pr_restr`.

### Historical footprint formulation

The notes below describe the earlier API and the motivation for E14. The
`Footprint.Restricted` and `GF` arguments below are obsolete.

**Rule broken.** A Lean statement has the EasyCrypt statement's hypotheses (as E6/E13).

**Why.** EasyCrypt's axiom `D_ll (F <: DFUNCTIONALITY{-D}) (P <: DPRIMITIVE{-D})` quantifies over
oracles outside `glob D`, and `glob (A(D))` contains `glob D` by construction. In Lean `glob X` is
built from `FVP.fvP X`, a syntactic over-approximation computed on the module's normal form. For an
abstract `D` (an opaque Lean variable) nothing yet shows `fvP D ≤ fvP (Module.app D O)`:
`Module.Representable` gives only `fvP_proc p ≤ fvP D`, and the bound would need metatheory on the
module-expression normaliser. `concl` applies `Gconcl.Real_Ideal` to `A(D)`, whose `D_ll` is over
`glob (A(D))`, while `A_lossless` is proven over `C.c ⊔ glob D`. `neg_D_concl` has the same gap,
with `Neg_D(D)` over `glob D`.

**What we do instead.** The `D_ll` hypothesis of `Handle.CF_G1`, `Handle.Real_G1`, `Gcol.Pr_col`,
`Gcol.G1_col`, `Gcol.Pr_G1col`, `Gext.Pr_ext`, `Gext.Real_G2` and `Gconcl.Real_Ideal` is over a
footprint parameter `G` rather than `(fvP D).glob`. A hypothesis `_hGd` says that `G` lies outside the
lemma's restriction footprint (the game's variables), which is all a proof can use about
`glob D`. EasyCrypt's statements are the instance `G := glob D`. `glob D` satisfies `_hGd` by
`Footprint.FinitelySupported.glob_le_compl_varLens` (`Gconcl_list.le_compl_glob_of_le_compl`,
`glob_hyps`). In `Gconcl_list`:
* `D_lossless_at D G`, `A_lossless_at` and `concl_at` are the `G` versions;
* `A_lossless` and `concl` are their `glob D` instances, with EasyCrypt's statements;
* `concl` uses `G := C.c ⊔ glob D` for `A(D)`;
* `neg_D_concl` uses `concl_at (Neg_D D)` with `G := glob D`.

`ConcreteF.Real_Concrete` has the same `G` form, so that `Real_G1` can pass its `D_ll` on.
`D_ll` is consumed by `Handle.CF_G1` and in `Real_Concrete` (`Pr_restr_of_region`, and `D'_ll` for
`Strong_RP_RF.Conclusion_of_region`): the oracles lie outside the game variables, and so outside
`G` (`fvP_G1M`, `fvP_G1S`, `fvP_PF_*`, `fvP_SqueezelessSponge`, `fvP_Perm`). Every other lemma
passes it on. `SLCommon.Pr_restr_of_region` and `Strong_RP_RF.(Partial)Conclusion_of_region` are
the `G` versions of `Pr_restr` and `(Partial)Conclusion`, which are their `glob D` instances.

**`Gconcl_list`'s last lemmas over `G`.** `SHA3Indiff.security` applies `Gconcl_list`'s
`Real_Ideal` to `LowerDist(Dist)`, whose `D_ll` EasyCrypt derives from `Dist_lossless` (over
`glob Dist`) — the same gap (`glob Dist ≤ glob (LowerDist Dist)`).  So `Real_Ideal`,
`Inefficient_Real_Ideal`, `Simplify_simulator`, `neg_D_concl`, `Ideal_lossless`, `Real_lossless`
(and `Neg_D_lossless`, `equal1`, `equal2`) have `_at` versions with `D_lossless_at D G` and the
region hypotheses of `concl_at` plus `RealIdealRegion G`; the EasyCrypt-named lemmas are their
`G := glob D` instances.  `security` uses `Inefficient_Real_Ideal_at` with `G := glob Dist`.

**`G` inside a finitely supported `glob GF`.** `Real_Concrete` chooses fresh lenses for the local
clone's variables `DBounder.FBounder.c` and `ARP.coll` (E6), and `Conclusion` a fresh bad flag;
these must lie outside `G` too, which a region `G` alone does not give. So `Real_Concrete`,
`Real_G1`, `Real_G2`, `Gconcl.Real_Ideal` and `concl_at` also take `GF` with
`GF.FinitelySupported` and `G ≤ GF.glob`: a variable chosen outside `glob GF`
(`Footprint.exists_fresh_glob`) is outside `G`. `concl` and `neg_D_concl` pass `GF := fvP D`
(`G := glob D`); `concl_at` passes `C.c ⊔ GF` for `A(D)`, and `Real_Concrete` passes
`GF ⊔ (fvP D ⊔ C ⊔ Redo)` to `Conclusion_of_region` (`Footprint.glob_mono`,
`Logic/GlobMono.lean`).

**How to remove it.** Prove `fvP D ≤ fvP (Module.app D O)` for representable `D`: substitution and
hole instantiation in the normaliser do not drop `D`'s code. Then derive `glob D ≤ glob (A D)` and
`glob D ≤ glob (Neg_D D)` (a call's footprint contains the callee's body; `Lens.reduceFootprint_extend`
is an equality), and restore `(fvP D).glob`.

**In `SHA3Indiff` and `SHA3Security`.** The same gap appears at the top: `SHA3Security` applies
`SHA3Indiff` to `DSetSize(D(A))` (`D` one of `DPre`, `D2Pre`, `DColl`).  `Dist_lossless` is over
`glob (DSetSize(D(A)))`, and the proof from `A_ll` needs the oracles outside `glob A`.  So:
* `SHA3Indiff.security_at` / `SHA3Indiff_at` take `Dist_lossless_at Dist G` over a region `G`
  (inside `glob GF`, `GF` finitely supported, `SecurityRegion G`: outside the proof's internal
  variables); `security` / `SHA3Indiff` are the instances at `glob Dist` (`glob_SecurityRegion`).
* `SHA3Security` uses `SHA3Indiff_at` with `G := glob A ⊔` the clone's counters (and `DPre.h` /
  `D2Pre.m2`).
* `SHA3_coll_resistant` applies `Sponge_coll_resistant` to `AdvCollisionSHA3(A)`, whose `A_ll` EC
  gets from `A`'s since `glob AdvCollisionSHA3(A) = glob A` syntactically.  Here
  `Sponge_coll_resistant_at` takes `A_ll` over a region (`IndifRO_is_secure.D_ll_at`), and so does
  `IndifRO_is_secure.coll_resistant_if_indifferentiable_at` (whose proof, as EC's, does not use it);
  `Sponge_coll_resistant` and `coll_resistant_if_indifferentiable` are the `glob A` instances, and
  `SHA3_coll_resistant` is `Sponge_coll_resistant_at (AdvCollisionSHA3 A)` at `glob A`.

**In the pilots (2026-11-13): `declare module … with glob R`.** The pilots keep E14, in one
statement per lemma instead of the pair `X_at` / `X`. This follows Dominique's proposal, taken up
as a trial: `glob` stays as it is (the footprint, rounded up to whole variables), EasyCrypt's
syntactic `glob` is not taken over, and where `glob F(A)` is needed it is written out as `glob F`
and `glob A`.

    declare module D <: DISTINGUISHER {-C, -Perm, …} with glob R
    variable (D_ll : ∀ (F <: DFUNCTIONALITY {-R}), ∀ (P <: DPRIMITIVE {-R}), … )

declares, with `D`, a region `R` above `D`'s footprint (`Module.ECGlob D R`), restricted like `D`
(`Footprint.Restricted R S`), and `{-R}` in a restriction names it (`Logic/DeclareModule.lean`).
Two lines per section differ from EasyCrypt: the declaration, and `{-R}` for `{-D}` in `D_ll`.
The proofs are unchanged: `fp_disjoint` reads the region's restriction, and the up-to-bad call
states its `D_ll` goal against `R`. The sections in this form: `SLCommon` (`COUNT`), `ConcreteF`
(`Real_Concrete`), `Handle` (`AUX`), `Gext` (`REAL`), `Gconcl` (`REAL`), `Gconcl_list`
(`Real_Ideal`).

A lemma in this form is applied to a module built from a declared one with the region written
out. `Gconcl_list.concl` applies `Real_Ideal` to `A(D)` with the region `R ⊔ C.c.footprint`: an
instance `Module.ECGlob (A D) (R ⊔ C.c.footprint)` (from the upper bound `fvP_A`), and the
region's restriction `⟨_, by fp_disjoint⟩` at the application. `ConcreteF`'s `D'(D)` is the same
(`R ⊔ (C.c, C.queries, Redo.prefixes)`). Applied to a declared module, the region is its `glob`
(`Module.ECGlob.declared`, `Footprint.Restricted.glob_declared`).

What this does not give: an equivalence about `glob F(A)` obtained by instantiating a lemma's
`={glob D}` at `F(A)` is about the footprint of the application, not about `glob F ⊔ glob A`.
No proof of the port needs it so far.

## E15: two unused axioms on `parse` are not carried over; the parameter classes have instances

**Rule broken.** Every EasyCrypt declaration has its Lean counterpart.

**What EasyCrypt states.** `BlockSponge.ec` declares `op parse : block list -> (block list * int)`
with no definition, and the axioms `formatK`, `parseK` and `parse_nil`.  `Gconcl_list.ec`, which
imports `BlockSponge`, adds `valid_spec`, `parse_gt0`, `parse_not_valid`, `parse_twice` and
`valid_uniq`.

**What we state.** `BlockSponge.Params` has `parse`, `formatK`, `parseK`, and
`Gconcl_list.Params` has `valid_spec`, `parse_gt0`, `parse_not_valid`, `parse_twice`.
`parse_nil` and `valid_uniq` have no counterpart.

**Why.** The classes hold the assumptions that the proofs depend on, and no proof uses
`parse_nil` or `valid_uniq`: in EasyCrypt neither name occurs outside its declaration, and the
Lean development builds without them.

**Instances.** `Examples/SHA3/Realization.lean` defines a parser (strip the zero blocks at the
end; if a valid padded message is left, the answer is that message and the number of stripped
blocks plus one, otherwise the whole list and 1) and proves the six axioms for it, as instances
of the two classes.  `Examples/SHA3/MainTheorem.lean` states `SHA3Indiff` and `SHA3OIndiff` for
this parser; the only class they take is `SLCommon.Params` (the rate, the capacity and the bound
on the calls to the permutation).  The numeric classes (`SLCommon.Params`,
`Impl.Jasmin.Sponge1600.Params`) have a witness in `Realization.lean`.

**What is left.** The classes `SHA3Security.Params` and `SHA3OSecurity.Params` (the output type
`f_out` with `dout`, `to_list`, `of_list`) have no instance in the development yet.  See the [guide to theory assumptions and models](../../.agents/skills/ec-transfer/references/declarations.md#check-the-assumptions-can-be-met).
