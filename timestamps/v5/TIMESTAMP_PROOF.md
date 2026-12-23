# Cryptographic Timestamp Proof — paper_quadratic-mass-action-limit-cycles (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_quadratic-mass-action-limit-cycles (v5)`
- **Proof Package Generated:** `2026-12-23 03:36:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `980ffe3480c4b318ef39f8ee5ce3eb081ea19f2752824f15effaa2a1a31d4c78`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:36:11 UTC** (signed by DigiCert, serial `0x3EF5876DE347DB213ECAA2385CC1335A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_limit_cycles_v5.pdf` | 450,221 | `d1ad03d6866c7f0332b5228f1e514edc200eaaf8d6fea12402bcf7da19bbe277` |
| `Goel_limit_cycles_v5_source.zip` | 18,385 | `904782b46038f74643eaf5fa48eea988dff7a4fc823e35d775f997f2d8d35ab6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `980ffe3480c4b318ef39f8ee5ce3eb081ea19f2752824f15effaa2a1a31d4c78`) at **`2026-12-23 03:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_limit_cycles_v5.pdf.tsr` certifies `Goel_limit_cycles_v5.pdf` (SHA-256 `d1ad03d6866c7f0332b5228f1e514edc200eaaf8d6fea12402bcf7da19bbe277`) at **`2026-12-23 03:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `980ffe3480c4b318ef39f8ee5ce3eb081ea19f2752824f15effaa2a1a31d4c78`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_limit_cycles_v5.pdf.ots` certifies `Goel_limit_cycles_v5.pdf` (SHA-256 `d1ad03d6866c7f0332b5228f1e514edc200eaaf8d6fea12402bcf7da19bbe277`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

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
