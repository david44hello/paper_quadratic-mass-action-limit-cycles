# Guide to the Theorem A formalization

This package compares **Theorem A** alone of *Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium* (public `v3` edition, concept DOI `10.5281/zenodo.25110917`, `v3` record `10.5281/zenodo.25457063`, public `v3` tag commit `9dda302940798b79038e080e7c998a2fa74a64fe`, post-timestamp `main` base `5fd1a38c31f499c545712dfdcb8d5853f94d6f9b`; public `v3` TeX line 44, definitions lines 68–73, and Theorem A lines 74–81, with lines 68–81 byte-identical to public `v2` TeX lines 65–78).

## Single compared theorem

| Paper result | Declaration | Role | Module |
|---|---|---|---|
| Theorem A (two occupied positive nests) | `PlanarQuadraticCycles.two_occupied_positive_nests_unique` | Compared | [RegistryChallenge.lean](RegistryChallenge.lean) / [RegistrySolution.lean](RegistrySolution.lean) |
| Theorem A (underlying library theorem) | `PositiveCycles.theorem_A_direct` | Support | [PositiveCycles/Direct.lean](PositiveCycles/Direct.lean) |

The [statement file](RegistryChallenge.lean) imports only three targeted Mathlib modules (`Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Topology.Connected.Basic`, `Mathlib.Algebra.Ring.Periodic`), declares zero top-level custom definitions or structures (spelling out both degree-at-most-two polynomials and all orbit, cycle, and enclosure definitions via explicit theorem-local `let` bindings), and contains one intentional comparison placeholder. The [solution file](RegistrySolution.lean) declares the same three public Mathlib imports and privately imports `PositiveCycles.Direct`, proving `PlanarQuadraticCycles.two_occupied_positive_nests_unique` directly from `PositiveCycles.theorem_A_direct` with zero open proofs, zero warnings, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Mathematical definitions in the compared statement

- **Planar quadratic field:** `F = (P, Q)` is given directly by twelve real coefficients `(pc, px, py, pxx, pxy, pyy)` and `(qc, qx, qy, qxx, qxy, qyy)` via `evalQuad c x y xx xy yy z = c + x * z.1 + y * z.2 + xx * z.1 ^ 2 + xy * z.1 * z.2 + yy * z.2 ^ 2`. Lower-degree and degenerate fields are included.
- **Weak inward axis inequalities (`faces`):** `∀ y : ℝ, 0 ≤ y → 0 ≤ P(0, y)` and `∀ x : ℝ, 0 ≤ x → 0 ≤ Q(x, 0)`. Either component may vanish identically along its nonnegative coordinate ray.
- **Periodic solutions and orbits:** `periodicSolution F γ T` requires `0 < T`, `Function.Periodic γ T`, `∀ t : ℝ, HasDerivAt γ (F (γ t)) t` in the standard product topology and product norm on `ℝ × ℝ`, and nonconstancy `∃ s t : ℝ, γ s ≠ γ t`. `periodicOrbit F C` identifies a periodic orbit with its image `Set.range γ`, counting each image once regardless of parametrization, starting point, or multiple traversals.
- **Positive limit cycles:** `limitCycle F C` requires `C` to be a periodic orbit isolated among periodic orbits inside some open neighborhood `U` of `C` (`IsOpen U`, `C ⊆ U`, `∀ D, periodicOrbit F D → D ⊆ U → D = C`). No hyperbolicity or simplicity is assumed. `positiveCycle F C` additionally requires every `z ∈ C` to satisfy `0 < z.1 ∧ 0 < z.2`.
- **Enclosure and positive nests:** `inside C q` states `q ∉ C` and that `connectedComponentIn Cᶜ q` is bounded in `ℝ × ℝ` (note that the product max-norm on `ℝ × ℝ` defines the same bounded sets as the Euclidean norm). `surrounds F C q` states `F q = 0 ∧ inside C q`, and `positiveNest F q` is `{C | positiveCycle F C ∧ surrounds F C q}`.
- **Conclusion:** For any `p ≠ q`, if both `positiveNest F p` and `positiveNest F q` are nonempty, then `(∃! C, C ∈ positiveNest F p) ∧ (∃! C, C ∈ positiveNest F q)` — retaining both directions of uniqueness without prescribing the number or simplicity of equilibria.

## Proof architecture

The entire `PositiveCycles/` library (`add24e5e1ac93cdfd5bbf1489ea88dc972be1603`) and `PositiveCycles.lean` (`ef43cb2af4a34a0fa2b3dbdde3826f7bc262c3a2`) are preserved byte-for-byte identical to the signed public `v2` release (`ebd54e4295767a701d181ec6c3e53dbd74aadf00`, `HEAD:lean` tree `b608badd7adff6e5bca66d6c6d7a594774cf475b`) and unchanged in public `v3` (`9dda302940798b79038e080e7c998a2fa74a64fe`, post-timestamp `main` `5fd1a38c31f499c545712dfdcb8d5853f94d6f9b`). The proof of `PositiveCycles.theorem_A_direct` uses 171 transitive modules ending at `PositiveCycles.Direct` and does not depend on any cited external theorem or custom axiom:

1. **Proved Liénard comparison and four-equilibrium bound (`PositiveCycles.Lienard`, `PositiveCycles.Four`, `PositiveCycles.four_bound`):** Proves internally in Lean (via Mathlib calculus, connectedness, and ODE flow estimates) that a planar quadratic field with four distinct finite real equilibria and two occupied nests has at most one limit cycle in each nest (`FourBound`), rather than assuming Zegeling–Kooij or Zegeling's theorem as an axiom.
2. **Weak-sign perturbation selection and four-equilibrium reduction (`PositiveCycles.WeightPair`, `PositiveCycles.Weighted`, `PositiveCycles.Approximation`, `PositiveCycles.OneBound`):** Under the original weak axis signs (`Faces`), `PositiveCycles.Weighted.prescribed` (`PositiveCycles/WeightPair.lean` lines 42–54) and `PositiveCycles.Weighted.singleton` (`PositiveCycles/WeightPair.lean` lines 93–103) use those weak signs to choose a perturbation giving the required rotations at both nests and approximability by four-real-equilibrium fields fixing both equilibria, without requiring every perturbed field to satisfy `Faces`. If one nest had two cycles and the other one, the perturbation and a nearby four-real-equilibrium field fixing both equilibria would preserve that configuration, contrary to `PositiveCycles.four_bound`. The argument is applied in both orders (`PositiveCycles.singleton_of_four` and `PositiveCycles.theorem_A_of_four`, handling nonhyperbolic cycles and degenerate or axis-tangent fields).
3. **Standalone comparison bridge (`RegistrySolution.lean`):** Applies `PositiveCycles.theorem_A_direct` directly to the twelve real coefficients packed into `PositiveCycles.Field`, with zero additional axioms and zero extra lemmas.

## Scope boundaries and exclusions

This comparison covers **Theorem A alone**. The retained `PositiveCycles` library from public `v2` (unchanged in `v3`) also contains proofs of additional results from the paper that are **not** part of this comparison:

- **Excluded from comparison:** Corollary B (`corollary_B_full`), Proposition C and its eleven- and eight-reaction network realizations (`eleven_full`, `Examples.eight_cycles_direct`), the unrestricted two-nest bound, whole-plane finiteness or integer-count declarations, and the four-reaction census.
- **Separate supporting Bamón hypothesis (outside comparison):** One uncompared supporting declaration in the retained library, `PositiveCycles.Coverage.integer_count` in [PositiveCycles/Coverage/IntegerCounts.lean](PositiveCycles/Coverage/IntegerCounts.lean), explicitly takes the degree-two case of Bamón's 1986 finiteness theorem (`Coverage.Bamon`) as a hypothesis in its type. Neither `PlanarQuadraticCycles.two_occupied_positive_nests_unique` nor `PositiveCycles.theorem_A_direct` imports or uses `Coverage.integer_count` or `Coverage.Bamon`, and no whole-plane finiteness or global cycle-count claim follows from this comparison.
- **Open questions in the paper:** Both Section 7 questions (whether four positive cycles can occur in a single nest of a quadratic mass-action system, and the exact minimum number of reactions between five and eight for two positive cycles with disjoint interiors under product size at most three) remain open.

## Verification status

### Quick inspection and packaged check

After building, inspect the types and axiom dependencies of both indexed declarations with:

```bash
lake env lean -j1 PrintAxioms.lean
```

Run the full packaged check from `lean/`:

```bash
bash scripts/check.sh
```

Run Comparator in standard and paranoid modes from `lean/`:

```bash
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

To run Comparator with an explicit standalone `nanoda` 0.4.32 binary path, copy `comparator.json` to `external.json`, set `"enable_nanoda": false`, and add `"external_kernels": {"nanoda": ["/absolute/path/to/nanoda_bin"]}`, then run `lake comparator --config=external.json`.

### Completed verification evidence

- **Statement review:** Separate independent OpenAI Codex and Google Gemini sessions audited `RegistryChallenge.lean`, `RegistrySolution.lean`, and `comparator.json` and compared the mathematical statements with the public `v3` TeX (line 44, definitions lines 68–73, and Theorem A lines 74–81; lines 68–81 are byte-identical to public `v2` TeX lines 65–78) and with `PositiveCycles.theorem_A_direct`, confirming exact mathematical equivalence and scope boundaries (including a Lean reverse-implication check).
- **Rebased `v3` revision vs. carried-over proof and comparison evidence:** Relative to the prior independently verified Theorem A private package, this `v3` revision updates only six map, metadata, and documentation files (`README.md`, `lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`, `lean/FROZEN_STATEMENTS_SHA256SUMS` for the revised `CLAIM_MAP.tsv` digest, and `lean/formalization.yaml`). The 779 frozen input hashes, source hygiene scans, metadata contract checks, and packaged `scripts/check.sh` verification of the revised claim map and axiom audit apply directly to this rebased revision. All 778 Lean, comparator, Lake, and script files (`PositiveCycles/`, `PositiveCycles.lean`, `RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and `scripts/*`) remain byte-for-byte identical to those verified inputs, on which the following checks passed:
  - Cold `bash scripts/check.sh` passed all frozen input hashes, source scans across all 769 proof and solution Lean files plus the single intentional comparison placeholder in `RegistryChallenge.lean`, full build of `PositiveCycles` (768 modules), `RegistrySolution`, and `RegistryChallenge` (4,001 Lake jobs; 770 built modules matching 770 tracked targets; zero warnings in `PositiveCycles` and `RegistrySolution`), clean working tree, and axiom audit of `PlanarQuadraticCycles.two_occupied_positive_nests_unique` and `PositiveCycles.theorem_A_direct` strictly within `[propext, Classical.choice, Quot.sound]`.
  - Sandboxed `lake comparator` runs in standard, `--paranoid` (`lean4lean` 46,634 declarations, `con-leche` and `con-ron` each 46,637 verified declarations, Lean paranoid and default kernels, and NanoDa), and explicit standalone NanoDa `0.4.32` modes accepted `PlanarQuadraticCycles.two_occupied_positive_nests_unique`. A negative control changing the first positivity inequality from strict to weak built cleanly and was rejected by `lake comparator` with exit 1.
  - Native `leanchecker` replayed all `764` distinct declaring modules (`763` library modules plus `RegistrySolution`, with `5` empty parent modules; peak resident memory `5,500,860 KiB`).
  - All seven full-export checker runs passed across the 768 library modules plus `RegistrySolution` (`64,489` declaration records covering `8,504` distinct safe names — `7,971` public and `533` private, zero missing — with `2` generated unsafe recursion helpers excluded by both replay and export; Lean 4.35.0 default and paranoid, Lean4Lean `64,486`, con-leche and con-ron `64,489` verified, and bundled NanoDa and standalone NanoDa `0.4.32` — two runs of one implementation — each `66,868` type-checked with zero type-checking errors and one axiom-display diagnostic each).
- **Retained public `v2` / `v3` library provenance:** `PositiveCycles/` (`add24e5e1ac93cdfd5bbf1489ea88dc972be1603`) and `PositiveCycles.lean` (`ef43cb2af4a34a0fa2b3dbdde3826f7bc262c3a2`) are byte-for-byte identical to both signed public `v2` (`ebd54e4295767a701d181ec6c3e53dbd74aadf00`) and signed public `v3` (`9dda302940798b79038e080e7c998a2fa74a64fe`, post-timestamp `main` `5fd1a38c31f499c545712dfdcb8d5853f94d6f9b`, `HEAD:lean` tree `b608badd7adff6e5bca66d6c6d7a594774cf475b`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
