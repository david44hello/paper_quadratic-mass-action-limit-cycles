# Three or more positive limit cycles in a planar quadratic mass-action system surround the same equilibrium

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/UACIP.SHYLX  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25529639  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25110917  
**Hexagon Math:** https://hexagonmath.org/2612.01344

## Abstract

How can the limit cycles of a planar quadratic mass-action system be distributed among its equilibria? We prove that if cycles in the open positive quadrant surround two different equilibria, exactly one surrounds each, even when the cycles are nonhyperbolic. Thus any three or more positive limit cycles surround the same equilibrium. Building on Zegeling's distribution theorems for quadratic fields, we obtain the result from the signs of the vector field on the axes, without prescribing the number of equilibria. We give rigorous enclosures for the two cycles of an eleven-reaction network with rational rates and show that eight reactions suffice for one positive cycle around each of two equilibria.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v5/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry PALOMAR-2026-12-21-000004 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000004&version=1 registers 1 selected statement, Theorem A alone (uniqueness in two occupied positive nests of planar quadratic fields in the open positive quadrant, where nest membership also requires enclosing its equilibrium, excluding whole-plane counts, Corollary B, Proposition C, and the chemical network examples), on tag https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v3.01/lean ). All 4 checked statements (Theorem A, Corollary B, and both the 11-reaction and 8-reaction systems of Proposition C) are proved unconditionally using only Lean's three standard axioms (the separate non-Abstract integer-count remark after Corollary B relies on Bamón's 1986 finiteness theorem for quadratic vector fields and lies outside the four checked statements).

## Contents

- `paper/Goel_limit_cycles_v5.pdf`: the paper (v5, 12 pages).
- `paper/Goel_limit_cycles_v5.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `supplement/quadratic-kinetics-companion-v1.1.tar.gz`: numerical verification companion archive and SHA-256 checksum.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v3/SHA256SUMS.txt) (789 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 17:37:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v3_supplements`** — [`timestamps/v3_supplements/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v3_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3_supplements/SHA256SUMS.txt`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v3_supplements/SHA256SUMS.txt) (2 files: source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 17:40:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v4/SHA256SUMS.txt) (791 files: PDF, source archive, lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 01:47:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981005** (`2026-12-21 02:07:32 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/blob/main/timestamps/v5/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:36:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
