# Cryptographic Timestamp Proof — paper_palindromic-van-der-waerden-3-28-threshold (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_palindromic-van-der-waerden-3-28-threshold (v3)`
- **Proof Package Generated:** `2026-12-25 14:40:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e28af558d0c641fb5a5f9c84225a6ca98135eacfc10d3c05f640fdf1fe1d45f6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 14:40:20 UTC** (signed by DigiCert, serial `0x4D23CD9B7DF38B76D32A6F07AAF26FDE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 14:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `palindromic_vdw_3_28_v3.pdf` | 542,508 | `3e00defb528a267f62cd53311c30422da94e2ab2554d3423170d44c8d345b808` |
| `palindromic_vdw_3_28_v3.tex` | 34,939 | `0320e258f1a5accf6aaa1c31d6a58972c69ea66aff8f7137ec07b8a320364e12` |
| `palindromic_vdw_3_28_v3_source.zip` | 11,649 | `77c79d804925863cebdbcc20ef8e4f102d062781381e18d847762a8353aca001` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e28af558d0c641fb5a5f9c84225a6ca98135eacfc10d3c05f640fdf1fe1d45f6`) at **`2026-12-25 14:40:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `palindromic_vdw_3_28_v3.pdf.tsr` certifies `palindromic_vdw_3_28_v3.pdf` (SHA-256 `3e00defb528a267f62cd53311c30422da94e2ab2554d3423170d44c8d345b808`) at **`2026-12-25 14:40:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e28af558d0c641fb5a5f9c84225a6ca98135eacfc10d3c05f640fdf1fe1d45f6`) — **Pending Bitcoin confirmation — submitted 2026-12-25 14:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `palindromic_vdw_3_28_v3.pdf.ots` certifies `palindromic_vdw_3_28_v3.pdf` (SHA-256 `3e00defb528a267f62cd53311c30422da94e2ab2554d3423170d44c8d345b808`) — **Pending Bitcoin confirmation — submitted 2026-12-25 14:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25632089
- **GitHub:** https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25632089`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_palindromic-van-der-waerden-3-28-threshold (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `palindromic_vdw_3_28_v3.pdf` and `palindromic_vdw_3_28_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
