# Translate theories, clones and data

## Select a representation

Read the declaration and its clients together. Separate parameters that vary per clone from assumptions shared by the whole development. Search `GaudisCrypt/Lib/EC` for the EasyCrypt theory and inspect its exported names.

| Source construct | Lean starting point | Check at a use site |
| --- | --- | --- |
| `require import T`, `import U` | `import` the Lean file, then `open` its namespace as needed | Lean namespaces and file names can differ. Qualify or selectively export colliding names |
| Abstract `type` | `variable {α : Type}` and the instances actually needed | Check where equality, a default, finiteness or countability enters the proof |
| Concrete `type`, `op`, `pred` | `abbrev` for an intentional alias, `def` for a function or predicate, `structure` or `inductive` for constructors | Propositional predicates use `Prop`. A program guard may need a Boolean or `decide` |
| Abstract operators and their laws in a cloned theory | `theory_params where` with one field per operator or law | Check which fields each exported lemma actually takes |
| Project-wide numeric or encoding assumptions | Existing project parameter class or explicit variables | Verify an instance at intended parameters or report the result as conditional |
| `declare axiom` in a section | A named `variable (h : …)`, then `include h in` at its use | Inspect `#check @lemma` outside the section |
| `local` lemma or module | Keep the original name in a section or namespace. Make proof-only helpers private when appropriate | A later clone may need to see the declaration |
| `witness` | `default` with `Inhabited`, or the actual specified witness | Distinguish an arbitrary inhabitant from a value constrained by a law |

For a single theory used by many clients prefer the repository's `GaudisCrypt.Syntax.Theory` section mechanism. When extending an existing library first determine whether it uses that mechanism, an older parameter class or an explicit namespace of abbreviations. Converting a shared library is a separate scope decision.

## Build a cloneable theory

A complete small example is in [OracleAccess.lean](OracleAccess.lean). For type parameters as well as operator parameters, the following pattern follows `tests/Syntax/TheoryTest.lean`.

```lean
import GaudisCrypt.Syntax.Theory
open GaudisCrypt

namespace Encoding
variable {α β : Type} [Inhabited α]
theory_params where
  encode : α → β
  injective : ∀ x y, encode x = encode y → x = y

module_var Store.last : α

def image (x : α) : β := encode x
theorem recover (x y : α) (h : image x = image y) : x = y :=
  injective x y h
end Encoding

clone Encoding as E with type α <- Nat, type β <- Nat, op encode <- id
  proof * by intro x y h; exact h
```

1. Put the theory's type variables and genuine instance arguments **before** `theory_params`. Use the bare marker for a theory with no packaged fields. A generic client cloning a theory under its own variables may itself need the marker.
2. Keep abstract operations and the laws governing them together. The generated `Params` is a structure passed as a section parameter. Use field names inside the theory. The elaborator supplies the appropriate section parameters to ordinary references. Use `@T.name` in a probe to see the expanded type.
3. Use `module_var` for state that belongs to the clone. Two clones can have the same carrier types and different operators and globals. A plain project-level `global_var` would share that variable. If sharing is intentional, show the client that depends on it.
4. Instantiate the theory with `clone T as C with …`. Qualify the parent if necessary. Match name visibility to the source using the table below. Supply `proof * by …` for law obligations or a complete `params <- …` package when appropriate. Keep the correspondence with source `realize` proofs visible.
5. Exercise the clone. Check an operation, a theorem application and a stateful game. Instantiate twice at identical types when the source does so. Test that the two states are independent, and that supplying the same state twice cannot pass a disjointness check. See `tests/Syntax/TheoryTest.lean` for the two clones `C1` and `C2` and the negative check on `O₁.I₁.M.ξ`.

| Intended visibility | Form | What to check in a client |
| --- | --- | --- |
| Qualified clone | `clone T as C` | Refer to `C.x` |
| Open the clone here | `clone import T as C` | Use `x` in the current scope and qualify it outside |
| Expose names through the enclosing namespace | `clone export T as C` | In namespace `N`, check both `N.C.x` and `N.x` from outside |
| Put declarations directly in the current namespace | `clone include T` | Check `N.x` and adapt any `rename` clauses, including module names |

Use a fresh clone only when the source needs a distinct instance. To expose more names of an existing instance while preserving its state, use a selective `export`. Compare `clone export` of `Gcol` with the export from `Gcol0.Handle0.ROhandle.FullEager` in `SHA3/SmartCounter/Gext.lean`. For a source-local clone, inspect visibility and freshness separately. A Lean namespace alone does not impose a freshness restriction on an adversary.

Use `C.lemma` directly. Avoid restating a library lemma for every clone. In ordinary proof code prefer named arguments or the module binder application `L(M)` to positional strings of implicit arguments. For an operator substitution, `simp` can use the generated `C.f.op_eq` where available. For a cloned definition try `unfold C.y` or `rw [C.y]`. If `simp only [C.y]` stops at the original theory constant, inspect the alias and include the defining equation of the parent.

### Diagnose clone failures

| Symptom | Inspect before editing a proof |
| --- | --- |
| Stuck instance search immediately after cloning | Are the client's own type parameters in scope and recorded? Does the selected library use a class or a section package? |
| Two clones unexpectedly share a map | Trace the declaration of the mutable variable. Check that the alias carries the intended clone path |
| A lemma proves the right expression at another instance | Compare `#check @C.lemma` and `#check @T.lemma`, the qualified operator and its package |
| Extra coercions proliferate after migrating a clone | Check whether the parent already supplies the required module subtype. Remove duplicate views only after testing clients |
| A name resolves to the wrong game | Inspect namespace openings and clone imports. Write the qualified name at the ambiguity or selectively export the intended name |

## Preserve the mathematics of the data

Use the repository's EasyCrypt counterparts when the behavior at boundaries matters.

| EasyCrypt | Gaudí | Boundary to test |
| --- | --- | --- |
| `int`, `%/`, `%%`, divisibility | `ℤ`, `/`, `%`, `∣` | Negative indices, divisor assumptions and zero |
| `size`, `nth`, `take`, `drop`, `nseq`, `mkseq`, `range` | `GaudisCrypt.EC` list and integer operations | Out-of-range lookup, empty input, index origin and exclusive endpoint |
| `fmap`, `m.[x]`, update, domain, range | `FMap.get`, `FMap.set`, `FMap.dom`, `FMap.fdom`, `FMap.rng` | Missing keys, overwrite versus insertion and domain membership before `oget` |
| `fset` | `Finset` and `EC.FSet` helpers | Distinct elements versus a list with duplicates and casts of cardinalities |
| `distr`, event mass, point mass | `SubProbability`, event probabilities via `Pr[ … ]`, point mass `mu1` from `Lib/EC/Distr.lean` | Support, loss of mass, conditioning, empty or singleton distributions |
| Words and concatenation | `Lib/EC/BitWord.lean` and related modules | Fixed length, bit order, padding and the direction of round-trip laws |

Keep integer arithmetic until the source crosses into real probabilities. For example, `((bound + 1 : ℤ) : ℝ) * mu1 sampleto h` makes the cast explicit. Prove nonnegativity before converting with `.toNat`. Use the actual support hypotheses for inverse laws. An inverse on sampled values need not be an inverse on the whole carrier.

### Common library choices

- Look in `Lib/EC/DInterval.lean` for integer intervals and `Dexcepted.lean` for excluded outcomes. Check the normalization factor when translating conditional probabilities.
- For a list of independent draws inspect `DList.lean`, `DListSample.lean` and the loop correspondence before introducing an extra game.
- For products, uniforms and biased coins, inspect `Distr.lean`, `DBoolBiased.lean` and the relevant clone in `Examples/VonNeumann.lean`. Distinguish pointwise uniformity, full support and total mass.
- For a fold over a sequence inspect `Bigop.lean`. Keep the source order until the necessary commutativity or permutation lemma is available. See the clone in `Examples/PIR.lean`.
- For a cloned random oracle use `PROM.FullRO` and its full paths, such as `F.RO.get` and `F.FullEager.RO_LRO_D`. If a re-export loses a procedure's parameter names, inspect how `SHA3/SmartCounter/Gext.lean` exports the clone's aliases.

## Check the assumptions can be met

A theorem quantified over a parameter package can typecheck even if that package has no instances. Prove a model for the required laws when claiming an instantiation. For a reusable abstract theorem, say which laws remain parameters. If an assumption appears inconsistent, isolate the conflicting equations and flag the discrepancy. Removing a source axiom, even an apparently unused one, requires recording the change and checking all uses and clients.

See `SHA3/Realization.lean` for a model and `SHA3/MainTheorem.lean` for its use. The output encodings required by the separate SHA-3 security theorems are a distinct obligation.
