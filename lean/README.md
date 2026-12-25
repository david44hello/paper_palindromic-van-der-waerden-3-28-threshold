<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using named external computer checks for Corollary 4.1 (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_palindromic-van-der-waerden-3-28-threshold/
<!-- LIVE-LINKS-END -->

# The Palindromic van der Waerden Thresholds for (3, 28) Are (728, 743): Lean 4 proofs

Theorem numbers as in version 2 of the paper.

In Lean 4 (`v4.35.0`), 10 of the 12 compared theorems — Lemma 2.1, Proposition 2.2 (with Table 1), Theorem 1.2, Proposition 3.1 (with Table 2), Proposition 3.2, and the Section 4 Cube-and-Conquer, RUP soundness, leaf-count, and non-vacuity statements — are proved unconditionally with no external hypotheses and no axiom added. The two forms of Corollary 4.1 deduce `pdw(2; 3, 28) = (728, 743)` and `pds(2; 3, 28) = 15` given two external computer-checked unsatisfiability inputs (the `LRAT-Trim` refutations of `mirror-729.cnf` and `mirror-744.cnf`, which are not formalized in Lean and are passed as theorem inputs rather than axioms).

**Proved unconditionally (10 compared theorems, no external hypotheses):**

- **Lemma 2.1** (`PalindromicVDW.Paper.lemma_2_1`): parity-preserving end deletion for every length `n ≥ 3`, parity descent to all positive `m ≤ n` with `m ≡ n (mod 2)`, and its contrapositive.
- **Proposition 2.2 and Table 1** (`PalindromicVDW.Paper.proposition_2_2`): kernel-checked admissibility of the published length-727 (`33` left-half / `66` total red positions, blue center `364`) and length-742 (`34` left-half / `68` total red positions) colorings (Ahmed, Kullmann, and Snevily, 2014, Table A.15), the derived length-728 coloring (sevenfold end deletion of the length-742 witness), and existence of admissible colorings for all odd `1 ≤ n ≤ 727`, all even `2 ≤ n ≤ 742`, and all `1 ≤ n ≤ 728`.
- **Theorem 1.2** (`PalindromicVDW.Paper.theorem_1_2`): complete unconditional reduction of `pdw(2; 3, 28) = (728, 743)` and `pds(2; 3, 28) = 15` to the two finite exclusions at lengths `729` and `744`.
- **Proposition 3.1 and Table 2** (`PalindromicVDW.Paper.proposition_3_1_bijection`, `PalindromicVDW.Paper.proposition_3_1_counts`): exact bijection between satisfying truth assignments of `phiCNF n` and admissible palindromic `(3, 28)` colorings for every `n : ℕ` (in particular every `n ≥ 28`), exact clause widths (`2`, `3`, `28`), and exact clause counts for `phiCNF 729` (`728 + 132,496 + 9,477 = 142,701`) and `phiCNF 744` (`744 + 138,012 + 9,882 = 148,638`).
- **Proposition 3.2** (`PalindromicVDW.Paper.proposition_3_2`): unsatisfiability of `Φ_{729} ∧ X_{365}` and forced blue center position `365` in every admissible length-729 coloring.
- **Section 4 Cube-and-Conquer and RUP soundness** (`PalindromicVDW.Paper.cube_tree_partition_sound`, `PalindromicVDW.Paper.rup_refutation_sound`, `PalindromicVDW.Paper.refinement_counts_744`, `PalindromicVDW.Paper.nonvacuity_center_rup`): exact rational cover measure `∑ 2^{-|L|} = 1`, unique terminal leaf satisfaction, Cube-and-Conquer UNSAT transfer, pure-RUP refutation soundness, Section 4.2(a) and Table 3 leaf-count identities (`982,019` leaves, `65,403` refinements, `1,046,398` child cubes, `1,047,422` ledger records), and a valid RUP refutation witness for `Φ_{729} ∧ X_{365}` showing non-vacuity.

**Proved given external computer checks (2 compared theorems, no axiom added):**

- **Corollary 4.1** (`PalindromicVDW.Paper.corollary_4_1`, `PalindromicVDW.Paper.corollary_4_1_of_cube_rup`): deduces all parts (i)–(iii) (`pdw(2; 3, 28) = (728, 743)`, `pds(2; 3, 28) = 15`, largest admissible odd length `727`, largest admissible even length `742`) from the two external SAT/LRAT computer-checked unsatisfiability results for `mirror-729.cnf` (`phiCNF 729`) and `mirror-744.cnf` (`phiCNF 744`), passed as theorem inputs (either directly as unsatisfiability hypotheses or as complete binary decision tree partitions whose terminal leaf formulas each have a valid RUP refutation). These two external computer checks are not formalized in Lean.

**External inputs and items not formalized in Lean:**

- **External SAT/LRAT refutation runs (`mirror-729.cnf` and `mirror-744.cnf`, Section 4):** assumed as explicit hypotheses in Corollary 4.1 and not formalized in Lean. They were verified outside Lean using `March`, `CaDiCaL 2.1.3`, and `LRAT-Trim` (`1,024` depth-10 cubes for length `729`, checked with `--forward --rup` or `--no-trim`; `982,019` terminal leaves and `11.429 TiB` of binary LRAT certificates for length `744`, checked twice with `--forward --rup`, with `2,995` compressed samples retained and re-verified). Replaying `11.429 TiB` of binary LRAT proofs in Lean's kernel is impractical.
- **Canonical ASCII DIMACS file SHA-256 digests and byte lengths (Section 3):** not formalized in Lean; the ordered mathematical CNF formulas, widths, counts, and bijections are proved in Lean.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, definitions, and external checks. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-28-threshold).

`RegistryChallenge.lean` is the one file with open proofs. It states all 12 compared theorems with all definitions for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 12 distinct declarations across 12 mapped rows (2 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 10 Lean files with about 2,500 lines. The first build takes under a minute after Mathlib cache download. To print the kernel axiom dependencies of all 12 compared theorems directly, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
