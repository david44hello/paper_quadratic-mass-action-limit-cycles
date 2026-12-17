# Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 11, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25110917](https://doi.org/10.5281/zenodo.25110917) | [Hexagon 2612.01344](https://hexagonmath.org/2612.01344)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v2/lean

[Read the v2 paper](paper/Goel_limit_cycles_v2.pdf) · [v2 LaTeX source](paper/Goel_limit_cycles_v2.tex) · [v1.91 paper](paper/Goel_limit_cycles_v1.91.pdf) · [v1.91 LaTeX source](paper/Goel_limit_cycles_v1.91.tex)

## Abstract

How can the limit cycles of a planar quadratic mass-action system be distributed among its equilibria? We prove that if cycles in the open positive quadrant surround two different equilibria, exactly one surrounds each, even when the cycles are nonhyperbolic. Thus any three or more positive limit cycles surround the same equilibrium. Building on Zegeling's distribution theorems for quadratic fields, we obtain the result from the signs of the vector field on the axes, without prescribing the number of equilibria. We give rigorous enclosures for the two cycles of an eleven-reaction network with rational rates and show that eight reactions suffice for one positive cycle around each of two equilibria. These results are verified in Lean.

## Lean 4 Formalization

The folder [`lean/`](lean/) contains a Lean 4 formalization of the main results of this paper (Theorem A, Corollary B, and both systems of Proposition C; zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## Reproducing the calculations

Download the [verification archive](supplement/quadratic-kinetics-companion-v1.1.tar.gz) and its [SHA-256 checksum](supplement/quadratic-kinetics-companion-v1.1.tar.gz.sha256) into the same directory. Run the commands below with Python 3.10 or newer, assertions enabled and SymPy installed.

```sh
sha256sum -c quadratic-kinetics-companion-v1.1.tar.gz.sha256
tar -xzf quadratic-kinetics-companion-v1.1.tar.gz
cd quadratic-kinetics-companion-v1.1
python3 replay.py
```

The replay checks 16 file digests and compares the outputs of five programs against the recorded results. For just the exact checks, use `python3 replay.py --exact-only`. The supplement covers the eleven-reaction example. Section 5.2 of the paper gives the eight-reaction construction. The numerical survey is exploratory.

## License

- **Manuscript, LaTeX source, and supplement (`paper/`, `supplement/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
