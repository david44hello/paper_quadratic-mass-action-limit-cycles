<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-21-000004](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000004&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 21, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quadratic-mass-action-limit-cycles/
<!-- LIVE-LINKS-END -->

# Positive limit cycles of planar quadratic fields

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles).

With weak inward signs on the axes, two distinct nests containing positive limit cycles each contain exactly one positive limit cycle. In a two-species mass-action system with at most two molecules per reactant, three positive cycles force all positive cycles to surround one equilibrium. The proofs include two exact networks with one positive cycle in each of two nests.

The four comparison results and the integer counts for two occupied nests use only the three standard Lean axioms. One supplementary result, the integer count for an arbitrary field, takes Bamón’s finiteness theorem as a hypothesis. See [What to read](WHAT_TO_READ.md) for the statements, proof routes and scope of the checks.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/), Git, Bash, GNU coreutils and Python 3. From this directory run

```sh
bash scripts/check.sh
```

Lake uses the pinned Lean and Mathlib versions. The command checks the listed input hashes, searches the proof sources for unchecked constructs, builds the library and both comparison modules, then checks the dependency reports.

Allow memory for the build and for any concurrent jobs. The largest measured process used 3,959,152 KiB in a serial build. A separate native replay used 5,459,760 KiB, above 5 GiB.

The statement-only module `RegistryChallenge.lean` has four deliberately open proofs. Lean also warns about the name `Quad.dx._proof_1`. The challenge uses this name for the same proof about the numeral 2 that Lean generates in the library, so the two modules agree when compared. On success the last line reads

```text
Verified dependency reports for 424 mapped declarations including 4 comparison targets.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
