# Uniqueness in two occupied positive nests of planar quadratic fields

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles).

The [single compared theorem](RegistryChallenge.lean) (`PlanarQuadraticCycles.two_occupied_positive_nests_unique`) proves [Theorem A](https://doi.org/10.5281/zenodo.25110917) of *Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium* (public `v3` edition, [Zenodo `v3`](https://doi.org/10.5281/zenodo.25457063), public `v3` TeX line 44, definitions lines 68–73, and Theorem A lines 74–81) in Lean `v4.35.0`. For any real planar polynomial vector field `F = (P, Q)` of degree at most two with weak inward signs `P(0, y) ≥ 0` (`y ≥ 0`) and `Q(x, 0) ≥ 0` (`x ≥ 0`), if two distinct equilibria each have a nonempty nest of positive limit cycles, then each such nest contains a unique positive limit cycle. No hyperbolicity, simplicity, strict axis signs, or prescribed number of equilibria is required.

The [statement](RegistryChallenge.lean) imports only three Mathlib modules (`Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Topology.Connected.Basic`, and `Mathlib.Algebra.Ring.Periodic`), introduces zero top-level custom definitions (using explicit theorem-local `let` bindings) and zero custom interface structures, and contains one intentional comparison placeholder. The [proof](RegistrySolution.lean) uses the same three public Mathlib imports and privately imports `PositiveCycles.Direct`, proving the statement directly from `PositiveCycles.theorem_A_direct` with zero open proofs, zero warnings, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). See the [guide](WHAT_TO_READ.md) for definitions, proof architecture, scope boundaries, and verification details, and the [claim map](CLAIM_MAP.tsv) for the two indexed declarations. Corollary B, Proposition C and its network realizations, whole-plane counts, and the separate supporting `Coverage.integer_count` (which takes Bamón's theorem as an explicit hypothesis) remain outside this comparison.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/), Git, Bash, GNU coreutils, and Python 3. From this directory run

```bash
bash scripts/check.sh
```

Lake uses the pinned Lean and Mathlib versions (`v4.35.0`). The command checks the frozen input hashes, scans all Lean files for unchecked constructs, builds the full `PositiveCycles` library together with `RegistrySolution` and `RegistryChallenge`, and checks axiom dependencies for both indexed declarations. Allow memory for the full library build and any concurrent jobs (a serial build of the 768-module `PositiveCycles` library peaked at 3,959,152 KiB; native replay of the 764 declaring modules including `RegistrySolution` peaked at 5,500,860 KiB).

The independent statement module (`RegistryChallenge.lean`) has one intentional comparison placeholder warning; `RegistrySolution` and `PositiveCycles` compile with zero warnings and zero open proofs. On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator --config=comparator.json` and `lake comparator --paranoid --config=comparator.json` in this directory to compare `RegistrySolution` against `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
