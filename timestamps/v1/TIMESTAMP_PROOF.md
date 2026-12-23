# Cryptographic Timestamp Proof — paper_palindromic-van-der-waerden-3-28-threshold (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_palindromic-van-der-waerden-3-28-threshold (v1)`
- **Proof Package Generated:** `2026-12-23 12:18:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0e189012bd274ec0941aa1ff2b329c7121a2c33663214b9d24f21f0c61d5824f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:18:12 UTC** (signed by DigiCert, serial `0xDF0DB8171F84180E5C5AA31B9BCB203E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `palindromic_vdw_3_28_threshold_728_v1.pdf` | 518,527 | `9775244dd1a0662e7226e9cca40d8a1c3b4dbb9699121d88f487d2845e121506` |
| `palindromic_vdw_3_28_threshold_728_v1.tex` | 25,849 | `2bfa250ca30a998c4009587e484f7e1a2e7bc34b4fdd3b95b17fc89223b57a58` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0e189012bd274ec0941aa1ff2b329c7121a2c33663214b9d24f21f0c61d5824f`) at **`2026-12-23 12:18:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `palindromic_vdw_3_28_threshold_728_v1.pdf.tsr` certifies `palindromic_vdw_3_28_threshold_728_v1.pdf` (SHA-256 `9775244dd1a0662e7226e9cca40d8a1c3b4dbb9699121d88f487d2845e121506`) at **`2026-12-23 12:18:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0e189012bd274ec0941aa1ff2b329c7121a2c33663214b9d24f21f0c61d5824f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `palindromic_vdw_3_28_threshold_728_v1.pdf.ots` certifies `palindromic_vdw_3_28_threshold_728_v1.pdf` (SHA-256 `9775244dd1a0662e7226e9cca40d8a1c3b4dbb9699121d88f487d2845e121506`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25565468
- **GitHub:** https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25565468`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_palindromic-van-der-waerden-3-28-threshold (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `palindromic_vdw_3_28_threshold_728_v1.pdf` and `palindromic_vdw_3_28_threshold_728_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
