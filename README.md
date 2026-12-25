# The Palindromic van der Waerden Thresholds for (3, 28) Are (728, 743)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/YPWGH.JDZZJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25632089  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25565467

## Abstract

A palindromic red–blue coloring of {1, ..., n} is admissible for (3, 28) if it reads identically from both ends and contains neither a monochromatic red 3-term arithmetic progression nor a monochromatic blue 28-term arithmetic progression. Following Ahmed, Kullmann, and Snevily, the palindromic van der Waerden number pdw(2; 3, 28) = (p, q) consists of the largest integer p such that every length 1 <= n <= p admits an admissible coloring and the smallest integer q such that no length n >= q admits an admissible coloring; they conjectured the threshold pair (728, 743). Using parity-preserving end deletion together with two published admissible witnesses of lengths 727 and 742, we confirm that every odd length n <= 727 and every even length n <= 742 (hence every 1 <= n <= 728) is admissible, reducing pdw(2; 3, 28) = (728, 743) to the two finite exclusions at odd length 729 and even length 744. We give self-contained canonical DIMACS CNF specifications directly from the mathematical definition for both mirror-729.cnf (729 variables, 142,701 clauses) and mirror-744.cnf (744 variables, 148,638 clauses), and report complete independent binary LRAT unsatisfiability verification for both formulas using unmodified public Cube-and-Conquer and LRAT proof-checking tools (March, CaDiCaL, and LRAT-Trim). Version 1 established the odd exclusion at length 729 (p = 728); this second version adds the completed even exclusion at length 744 (982,019 verified terminal leaves, 11.429 TiB of binary LRAT certificates checked twice with LRAT-Trim, zero failures), completely settling pdw(2; 3, 28) = (728, 743) with palindromic span pds(2; 3, 28) = 15.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). Of the 12 compared statements, 10 — Lemma 2.1, Proposition 2.2 (with Table 1), Theorem 1.2, Proposition 3.1 (with Table 2), Proposition 3.2, and the Section 4 Cube-and-Conquer, pure-RUP soundness, leaf-count, and non-vacuity statements — are proved unconditionally using only Lean's three standard axioms, and the 2 forms of Corollary 4.1 deduce pdw(2; 3, 28) = (728, 743) and pds(2; 3, 28) = 15 given two external computer-checked unsatisfiability inputs (the `LRAT-Trim` refutations of `mirror-729.cnf` and `mirror-744.cnf`, passed as theorem inputs rather than axioms). The two external SAT/LRAT refutation runs (Section 4) and the canonical ASCII DIMACS file SHA-256 digests and byte lengths (Section 3) are not formalized in Lean.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_palindromic-van-der-waerden-3-28-threshold/

## Contents

- `paper/palindromic_vdw_3_28_v3.pdf`: the paper (v3, 8 pages).
- `paper/palindromic_vdw_3_28_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/blob/main/timestamps/v1/SHA256SUMS.txt) (2 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 12:18:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 10:40:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981544** (`2026-12-25 10:52:11 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 14:40:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981569** (`2026-12-25 15:46:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
