# Guide to the proof

A cycle means an isolated image of a nonconstant periodic solution. The count ignores multiplicity and the starting point used to trace the orbit. A positive cycle lies wholly inside the open positive quadrant. A nest consists of cycles surrounding the same equilibrium.

## Four comparison results

All names below are relative to `PositiveCycles`. The [statement file](RegistryChallenge.lean) gives the definitions and four statements with only Mathlib imports. The [solution file](RegistrySolution.lean) imports [Results](PositiveCycles/Results.lean), which assembles the proved statements. Each of these results uses only the standard Lean axioms.

| Result | Declaration | What it gives |
|---|---|---|
| Theorem A | `theorem_A_direct` | If a real planar field of degree at most two has weak inward signs on the two nonnegative coordinate rays and positive cycles occur in two distinct nests, exactly one positive cycle occurs in each. |
| Corollary B | `corollary_B_full` | With positive rate constants and at most two reactant molecules in each reaction, three positive limit cycles force all positive cycles to enclose the same equilibrium. The supremum is at least four exactly when one network has at least four positive cycles in a single nest. Product sizes are unrestricted. |
| Proposition C, eleven reactions | `eleven_full` | The specified rational network has a repelling cycle around (1,2) and an attracting cycle around (2,3). Both cycles are hyperbolic and positive. They exhaust the limit cycles of the plane. |
| Proposition C, eight reactions | `Examples.eight_cycles_direct` | An algebraic parameter gives the affine change of coordinates and the eight-reaction system. It retains two distinct positive cycles with their stability types and exhausts the plane. |

Start with [Definitions](PositiveCycles/Definitions.lean) for `PeriodicSolution`, `LimitCycle`, `Inside` and `PositiveNest`. The interior test uses a bounded connected component of the complement. [Targets](PositiveCycles/Targets.lean) defines counting by injections from finite sets and takes the supremum in the extended natural numbers. [Network](PositiveCycles/Examples/Network.lean) defines reaction lists, the size restrictions and the coefficient representation. [Dynamics](PositiveCycles/Dynamics.lean) uses the integral of divergence to distinguish the stability types. The nontrivial multiplier is the exponential of this integral. [Stability](PositiveCycles/Stability.lean) proves the first-return, eigenvector and orbital stability interpretations.

## Proof routes

**Distribution.** [Direct](PositiveCycles/Direct.lean) reduces the main result to the proved four-real-equilibrium bound. Its approximation keeps the two original equilibria fixed. The opposite-turn perturbations have to respect enough of the axis information to allow a four-real approximation. [IndexRoute](PositiveCycles/Coverage/IndexRoute.lean) gives a second proof by the index argument, including an approximating sequence, an angle chosen before approximation and three disjoint annuli. [Plane](PositiveCycles/Plane.lean) proves the unrestricted two-nest bound. That argument leaves the size of the larger nest unspecified.

**Finiteness for two occupied nests.** [PairFinite](PositiveCycles/Finiteness/PairFinite.lean) proves that a fixed real planar quadratic field with two occupied nests has finitely many limit cycles in the entire plane. If both nests are singletons, the conclusion follows directly. Otherwise [Original](PositiveCycles/Finiteness/Original.lean) puts both nests in one canonical field by a single change of coordinates. [HeightClosed](PositiveCycles/Finiteness/HeightClosed.lean) bounds the heights of its nested ovals, and [Rectangle](PositiveCycles/Finiteness/Rectangle.lean) puts each nest in a compact subset of its own open half-plane.

[SpinPeriod](PositiveCycles/Finiteness/SpinPeriod.lean) bounds the time for one traversal above and away from zero. [ZoomFinite](PositiveCycles/Finiteness/ZoomFinite.lean) excludes accumulation of distinct cycles. Rescaling at the intersection with a fixed vertical ray keeps the section transverse even if the intersections tend to the focus. Accumulating returns would force a whole interval of returns by analyticity, contradicting isolation. Thus `Coverage.before_integer` proves that the two positive counts are a positive integer and one, in some order. The integer may depend on the field.

**Return and perturbation.** [SectionVariation](PositiveCycles/Coverage/SectionVariation.lean) differentiates the first return to an arbitrary straight transversal. Changing return time adds a tangent vector. [AnyPeriod](PositiveCycles/Coverage/AnyPeriod.lean) accounts for integration over more than one traversal. [SharedSigns](PositiveCycles/Coverage/SharedSigns.lean) proves the paired perturbation signs in the normalized coordinates, and [SectionSigns](PositiveCycles/Coverage/SectionSigns.lean) accounts for either orientation of each section.

**Explicit examples.** [WholePlane](PositiveCycles/Examples/WholePlane.lean) proves exhaustion by a flux argument at one focus, reflection at the other and the two-nest bound. [DirectBounds](PositiveCycles/Examples/DirectBounds.lean) also obtains nearby rational eight-reaction rates by persistence. Rationality there concerns nearby realizations. The exact conjugate chart in the fourth comparison uses algebraic rates.

**Additional results.** [SongChart](PositiveCycles/Coverage/SongChart.lean) gives the exact three-plus-one count for the fixed Songling field and the three retained positive cycles. [Chen](PositiveCycles/Chen.lean) proves a lower count at a single pair of parameters. [FocalEnergy](PositiveCycles/Coverage/FocalEnergy.lean) checks the zero-parameter energy calculation. [Census](PositiveCycles/Census.lean) proves the classification counts and their use in excluding four reactions. [ReactionMinimum](PositiveCycles/ReactionMinimum.lean) shows that merging repetitions and removing null reactions leaves the minimum unchanged.

## Scope and assumptions

One supporting statement in [IntegerCounts](PositiveCycles/Coverage/IntegerCounts.lean), `Coverage.integer_count`, explicitly takes the degree-two case of [Bamón’s Theorem A, page 112](https://www.numdam.org/item/10.1007/BF02699193.pdf#page=3). This refereed theorem gives finiteness for each individual field. The affine case is proved separately. The four compared results, the finite-threshold argument and `Coverage.before_integer` are independent of this input. The hypothesis appears in the type and must be read alongside the dependency report.

The existence of four positive cycles in one nest under the quadratic reactant condition remains open. With reactant size at most two and product size at most three, the least reaction count for two positive cycles with disjoint interiors is between five and eight. Its exact value remains open. The exploratory survey supplies no proof premise.

## Checking the project

Start with the [verification instructions](README.md). For a quick inspection after the build, run

```sh
lake env lean PrintAxioms.lean
```

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the comparison targets first, then supporting declarations in source order. [Audit.lean](Audit.lean) requests all their dependency reports. [AUDIT_NOTES.md](AUDIT_NOTES.md) records the interpretation of the results and differences in the arguments.

The checker for the four statements is run separately.

```sh
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

The four comparison targets passed in standard and paranoid modes. Each run compared the proofs with the statements in the independent challenge. A separate run with the default Lean kernel and standalone NanoDa 0.4.32 also passed. To reproduce that run, make a copy of [comparator.json](comparator.json) called `external.json`. Add the two fields shown below to the existing top-level object, using the absolute path to the installed executable.

```json
{
  "enable_nanoda": false,
  "external_kernels": {"nanoda": ["/absolute/path/to/nanoda_bin"]}
}
```

Run `lake comparator --config=external.json`. The first setting turns off the bundled copy for this comparison. The second selects the standalone executable.

### Library checks

The build from an empty project cache covered 768 library modules. Native replay with Lean 4.35.0 accepted the 763 modules that contain declarations and the separate `RegistrySolution` module. Five parent modules contained no declarations. The largest measured resident memory was 3,959,152 KiB during the build and 5,459,760 KiB during replay of the census.

The [library replay script](scripts/kernel_replay.sh) provides a sequential check of the compiled library. The verification reported here grouped the native checks by module prefix and extended the export inventory to include private declarations. Of 8,503 distinct safe names, 7,970 were public and 533 were additional private names. All 8,503 were present in the export. Two generated unsafe recursion helpers were excluded. The export contained 64,488 declaration records including dependencies.

All seven checker runs on this export passed. Lean 4.35.0 accepted it in default and paranoid modes. Lean4Lean counted 64,485 declarations after grouping the four quotient records into one. Con-Leche and Con-Ron each checked 64,488 in verified mode. Bundled NanoDa and standalone NanoDa 0.4.32 are two runs of the same implementation. Each counted 66,867 declarations after expanding inductive records.

Each NanoDa run reported zero type-checking errors and one printing error, “Unable to print axioms”. Both configurations reject any declared axiom outside the three standard ones. The separate inventory of the export found only `propext`, `Classical.choice` and `Quot.sound`. The explicit hypothesis in `Coverage.integer_count` appears in its type.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
