# Cryptographic Timestamp Proof — paper_palindromic-van-der-waerden-3-28-threshold (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_palindromic-van-der-waerden-3-28-threshold (v2)`
- **Proof Package Generated:** `2026-12-25 10:40:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a75d138e74d786c4a6ddbb17ef77f435418895ccca22b969cbe1d7e49cfad46f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 10:40:20 UTC** (signed by DigiCert, serial `0x01F30359B8DF9A424A50D838BDE8DB6E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 10:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `palindromic_vdw_3_28_v2.pdf` | 533,360 | `d07c3b602118eeae8c23039f6ed1e167d1ba982ee928af777be143b3287c4f47` |
| `palindromic_vdw_3_28_v2.tex` | 34,498 | `943d53d49813db1649e20719375de18b3bc79ba51d95b7f913834102c9030900` |
| `palindromic_vdw_3_28_v2_source.zip` | 11,593 | `ed83ae839b1b25ddf47801cb8203bc78f7401fac24ce80b661447a8ecfc397cb` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a75d138e74d786c4a6ddbb17ef77f435418895ccca22b969cbe1d7e49cfad46f`) at **`2026-12-25 10:40:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `palindromic_vdw_3_28_v2.pdf.tsr` certifies `palindromic_vdw_3_28_v2.pdf` (SHA-256 `d07c3b602118eeae8c23039f6ed1e167d1ba982ee928af777be143b3287c4f47`) at **`2026-12-25 10:40:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a75d138e74d786c4a6ddbb17ef77f435418895ccca22b969cbe1d7e49cfad46f`) — **Pending Bitcoin confirmation — submitted 2026-12-25 10:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `palindromic_vdw_3_28_v2.pdf.ots` certifies `palindromic_vdw_3_28_v2.pdf` (SHA-256 `d07c3b602118eeae8c23039f6ed1e167d1ba982ee928af777be143b3287c4f47`) — **Pending Bitcoin confirmation — submitted 2026-12-25 10:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25626697
- **GitHub:** https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25626697`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_palindromic-van-der-waerden-3-28-threshold (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `palindromic_vdw_3_28_v2.pdf` and `palindromic_vdw_3_28_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
