# Cryptographic Timestamp Proof — paper_quadratic-mass-action-limit-cycles (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_quadratic-mass-action-limit-cycles (v5)`
- **Proof Package Generated:** `2026-12-23 03:36:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `980ffe3480c4b318ef39f8ee5ce3eb081ea19f2752824f15effaa2a1a31d4c78`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:36:11 UTC** (signed by DigiCert, serial `0x3EF5876DE347DB213ECAA2385CC1335A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981270 at 2026-12-23 03:56:44 UTC** (block hash `00000000000000000001ebf01f7dd0538ecbb0bcbcbde857f33f7096a5a278e3`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_limit_cycles_v5.pdf` | 450,221 | `d1ad03d6866c7f0332b5228f1e514edc200eaaf8d6fea12402bcf7da19bbe277` |
| `Goel_limit_cycles_v5_source.zip` | 18,385 | `904782b46038f74643eaf5fa48eea988dff7a4fc823e35d775f997f2d8d35ab6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `980ffe3480c4b318ef39f8ee5ce3eb081ea19f2752824f15effaa2a1a31d4c78`) at **`2026-12-23 03:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_limit_cycles_v5.pdf.tsr` certifies `Goel_limit_cycles_v5.pdf` (SHA-256 `d1ad03d6866c7f0332b5228f1e514edc200eaaf8d6fea12402bcf7da19bbe277`) at **`2026-12-23 03:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `980ffe3480c4b318ef39f8ee5ce3eb081ea19f2752824f15effaa2a1a31d4c78`) — **Confirmed in Bitcoin block #981270 at `2026-12-23 03:56:44 UTC`** (block `00000000000000000001ebf01f7dd0538ecbb0bcbcbde857f33f7096a5a278e3`).
- **OpenTimestamps (`.ots`):** `Goel_limit_cycles_v5.pdf.ots` certifies `Goel_limit_cycles_v5.pdf` (SHA-256 `d1ad03d6866c7f0332b5228f1e514edc200eaaf8d6fea12402bcf7da19bbe277`) — **Confirmed in Bitcoin block #981270 at `2026-12-23 03:56:44 UTC`** (block `00000000000000000001ebf01f7dd0538ecbb0bcbcbde857f33f7096a5a278e3`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25529639
- **GitHub:** https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25529639`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v5`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_limit_cycles_v5.pdf` and `Goel_limit_cycles_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
