# The First Palindromic van der Waerden Threshold for (3, 28) Equals 728

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/YPWGH.JDZZJ](https://mathpreprints.org/YPWGH.JDZZJ)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25565468](https://doi.org/10.5281/zenodo.25565468) (all versions: [https://doi.org/10.5281/zenodo.25565467](https://doi.org/10.5281/zenodo.25565467))
**GitHub (v1):** [https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v1](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold/tree/v1)

## Abstract

A palindromic red–blue coloring of {1, ..., n} is admissible for (3, 28) if it reads identically from both ends and contains neither a monochromatic red 3-term arithmetic progression nor a monochromatic blue 28-term arithmetic progression. Following Ahmed, Kullmann, and Snevily, the first palindromic van der Waerden threshold p is the largest integer such that every positive length up to p admits an admissible coloring; they predicted the threshold pair (728, 743). Using parity-preserving end deletion together with two published admissible witnesses of lengths 727 and 742 (trimming seven positions from each end of the length-742 word yields an admissible word of length 728), we confirm that every length through 728 is admissible and reduce both the first threshold p = 728 and the largest admissible odd length 727 to the single exclusion of length 729. We give the complete, self-contained 729-variable, 142,701-clause DIMACS CNF specification encoding admissible length-729 colorings solely from the mathematical definition, and report complete independent LRAT verification of its unsatisfiability over an exhaustive depth-10 partition into 1,024 disjoint cases (each case checked twice with LRAT-Trim), establishing that the largest admissible odd length is 727 and that p = 728. Full compressed LRAT proof files are archived for 1,007 cases, with proofs of 17 cases to be stored (8 soon and 9 in January on new archive drives). The second palindromic threshold remains open.

## Contents

- `paper/palindromic_vdw_3_28_threshold_728_v1.pdf`: compiled PDF (6 pages, v1).
- `paper/palindromic_vdw_3_28_threshold_728_v1.tex`: standalone LaTeX source (self-contained bibliography, no external figures).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps).
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode palindromic_vdw_3_28_threshold_728_v1.tex
pdflatex -interaction=nonstopmode palindromic_vdw_3_28_threshold_728_v1.tex
pdflatex -interaction=nonstopmode palindromic_vdw_3_28_threshold_728_v1.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 12:18:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author assumes full responsibility for the correctness of this manuscript.

## Rights

All rights reserved.
