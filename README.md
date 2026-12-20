# Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 11, 2026; This version: December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25457063](https://doi.org/10.5281/zenodo.25457063) · [Zenodo (latest version): 10.5281/zenodo.25110917](https://doi.org/10.5281/zenodo.25110917) | [Hexagon 2612.01344](https://hexagonmath.org/2612.01344)  
**Lean 4 formalization (`v3`):** https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v3/lean

[Read the v3 paper](paper/Goel_limit_cycles_v3.pdf) (`MD5 2c7ba288395131b74b4d1e62045112bb`) · [v3 LaTeX source](paper/Goel_limit_cycles_v3.tex) (`MD5 7d8a83b629d52fc1536821561360a44e`)

## Abstract

How can the limit cycles of a planar quadratic mass-action system be distributed among its equilibria? We prove that if cycles in the open positive quadrant surround two different equilibria, exactly one surrounds each, even when the cycles are nonhyperbolic. Thus any three or more positive limit cycles surround the same equilibrium. Building on Zegeling's distribution theorems for quadratic fields, we obtain the result from the signs of the vector field on the axes, without prescribing the number of equilibria. We give rigorous enclosures for the two cycles of an eleven-reaction network with rational rates and show that eight reactions suffice for one positive cycle around each of two equilibria. These results are verified in Lean.

## Lean 4 Formalization

These results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32` (Theorem A, Corollary B, and both systems of Proposition C; zero custom axioms). See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (789 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 17:37:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v3_supplements`** — [`timestamps/v3_supplements/TIMESTAMP_PROOF.md`](timestamps/v3_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3_supplements/SHA256SUMS.txt`](timestamps/v3_supplements/SHA256SUMS.txt) (2 files: source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 17:40:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
