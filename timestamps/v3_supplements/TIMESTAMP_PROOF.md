# Cryptographic Timestamp Proof — paper_quadratic-mass-action-limit-cycles (v3_supplements)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_quadratic-mass-action-limit-cycles (v3_supplements)`
- **Proof Package Generated:** `2026-12-20 17:40:59 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a8afc739fdfb17c423a7fb3658c8e405109b2bd9bd5243afcfc8b3f51a722fe0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 17:40:58 UTC** (signed by DigiCert, serial `0xD6A8875C18FF3D4CEEEE85842FCCE6EF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 17:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `quadratic-kinetics-companion-v1.1.tar.gz` | 18,969 | `b309af347a26b3943777c22b210ec2df2966a7b69178073be25796bf0a14699c` |
| `quadratic-kinetics-companion-v1.1.tar.gz.sha256` | 107 | `ec8d6eec94383aea34aba8399d6a32906f7b83a80770d807a8a737739a4c062f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a8afc739fdfb17c423a7fb3658c8e405109b2bd9bd5243afcfc8b3f51a722fe0`) at **`2026-12-20 17:40:58 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a8afc739fdfb17c423a7fb3658c8e405109b2bd9bd5243afcfc8b3f51a722fe0`) — **Pending Bitcoin confirmation — submitted 2026-12-20 17:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25457063
- **GitHub:** https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25457063`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_quadratic-mass-action-limit-cycles`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
