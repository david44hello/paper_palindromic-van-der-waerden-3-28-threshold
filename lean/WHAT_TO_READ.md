# What to read in this Lean 4 library

This folder formalizes the mathematical results of *The Palindromic van der Waerden Thresholds for (3, 28) Are (728, 743)* (version 2) in Lean 4 (`v4.35.0`).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File guide

- `RegistryChallenge.lean` — Single self-contained statement file importing only Mathlib, with all definitions and the 12 compared theorems left open (`sorry`) for independent verification with `lake comparator`.
- `RegistrySolution.lean` — Publicly re-exports `PalindromicVDW` (zero new declarations) as the comparator solution target.
- `PalindromicVDW/Defs.lean` — All definitions used by the compared statements: `Color`, `Coloring`, `IsPalindromic`, `HasRedAP3`, `HasBlueAP28`, `IsAdmissible`, `HasAdmissible`, `IsFirstThreshold`, `IsSecondThreshold`, `IsThresholdPair`, `palindromicSpan`, `trimColoring`, Table 1 left-half red lists and colorings (`witness727`, `witness742`, `witness728`), `redCount`, propositional CNF types (`Lit`, `Clause`, `CNF`, `symClauses`, `redAP3Clauses`, `blueAP28Clauses`, `phiCNF`, `centerLit729`), `CubeTree`, `cubesMeasure`, `UnitPropConflict`, `IsRupClause`, `ValidRupRefutation`, and `table3Rows744`.
- `PalindromicVDW/Parity.lean` — Proves Lemma 2.1 (parity-preserving end deletion, parity descent, and contrapositive).
- `PalindromicVDW/Witnesses.lean` — Proves Proposition 2.2 and Table 1 directly in Lean's kernel (using no trusted compiler reduction): the published length-727 and length-742 colorings (Ahmed, Kullmann, and Snevily, 2014, Table A.15) are verified admissible via a soundness-proved binary search tree check for red 3-APs and a residue-class gap checker `coversGaps28` for blue 28-APs; `witness728` is proved equal to sevenfold end deletion of `witness742`; red counts (`66`, `68`, `68`) and the blue center position `364` of `witness727` are proved symbolically/in kernel; parity descent then covers all odd `1 ≤ n ≤ 727`, all even `2 ≤ n ≤ 742`, and all `1 ≤ n ≤ 728`.
- `PalindromicVDW/CNF.lean` — Proves Proposition 3.1 (the exact bijection `phiCNFEquiv` between satisfying assignments of `phiCNF n` and admissible palindromic `(3, 28)` colorings for every `n : ℕ`, exact clause widths `2`, `3`, `28`, and exact clause counts `142,701` for `n = 729` and `148,638` for `n = 744`) and Proposition 3.2 (unsatisfiability of `Φ_{729} ∧ X_{365}` and forced blue center `365`).
- `PalindromicVDW/CubeAndConquer.lean` — Proves the Section 4 Cube-and-Conquer binary decision tree partition theorem (exact rational cover measure `∑ 2^{-|L|} = 1`, unique satisfied terminal leaf cube for every truth assignment, and UNSAT transfer), pure-RUP refutation soundness (`ValidRupRefutation φ π → ¬ CNF.Satisfiable φ`, modeling the `--forward --rup` fragment of `LRAT-Trim`), a valid RUP refutation witness for `(phiCNF 729).withCube [centerLit729]` establishing non-vacuity of `ValidRupRefutation`, and the Section 4.2(a) / Table 3 leaf-count identities (`982,019` terminal leaves, `65,403` refinements, `1,046,398` child cubes, `1,047,422` ledger records).
- `PalindromicVDW/Paper.lean` — Assembles all 12 compared theorems in `PalindromicVDW.Paper`, including Theorem 1.2 and Corollary 4.1 (in both direct UNSAT and Cube-and-Conquer + RUP forms).
- `PrintAxioms.lean` — Prints `#check` and `#print axioms` for all 12 compared theorems.

## Indexing convention and mathematical notes

- **0-based vs. 1-based indexing:** A coloring of `{1, ..., n}` is represented as `w : Fin n → Color`, where 0-based index `i : Fin n` encodes 1-based position `i.val + 1`. Reflection `k ↦ n + 1 - k` pairs `i, j : Fin n` with `i.val + j.val + 1 = n`. Center position `364` of length `727` is `(363 : Fin 727)`, and center position `365` of length `729` is `(364 : Fin 729)`. The Table 1 lists `leftReds727`, `leftReds742`, and `leftReds728` store the exact 1-based indices printed in Table 1.
- **Alternative proof route for `witness727` and `witness742`:** Instead of iterating over all `O(n²)` arithmetic progressions, `Witnesses.lean` checks red 3-APs over the 66/68 red indices via a BST lookup (`noRedAP3Check`) and checks blue 28-APs by verifying along each step `1 ≤ d ≤ 27` and each residue class `0 ≤ r < d` that consecutive red quotients leave no gap of 28 blue positions (`coversGaps28`). Both checkers have elementary soundness proofs in `Witnesses.lean`.
- **Generality of `proposition_3_1_bijection` and `CubeTree`:** Proposition 3.1's bijection is proved for all `n : ℕ` (strengthening `n ≥ 28`), and `cube_tree_partition_sound` holds for any finite binary decision tree `CubeTree n` without requiring fresh-variable distinctness along a branch (strictly stronger than fresh-variable trees).

## External computer checks (not replayed in Lean)

Corollary 4.1 (`corollary_4_1` and `corollary_4_1_of_cube_rup`) takes as explicit typed theorem hypotheses the unsatisfiability of `phiCNF 729` and `phiCNF 744` (or, for the pure-RUP fragment, complete binary decision tree partitions `T729`, `T744` whose terminal leaf formulas each have a valid RUP refutation). These two finite exclusions were established outside Lean using unmodified public SAT and proof-checking tools (`March`, `CaDiCaL 2.1.3`, and `LRAT-Trim`):

1. **`mirror-729.cnf`** (`p cnf 729 142701`, SHA-256 `75ee275bbe206ea4d0af87dedd31c78a60198e41a0946f3aabd6a48a592d1816`): depth-10 partition `m10.icnf` (`1,024` root cubes, SHA-256 `051aa6d8e5060ee5c0f016e4f3b2b35d491444c2ce88874ba0923f5db58169f5`), adaptive refinements up to 6 levels, every terminal leaf checked twice with `LRAT-Trim` (`--forward --rup` or `--no-trim`), zero failures. Because `--no-trim` permits general LRAT/RAT steps beyond pure RUP, `corollary_4_1` applies directly to `mirror-729.cnf` regardless of checker mode.
2. **`mirror-744.cnf`** (`p cnf 744 148638`, `3,418,416` bytes, SHA-256 `5a9e77e618f78f68dc941809074d708da07c439db307bca78618daef3c5a1331`): depth-10 partition `m10_744.icnf` (`1,024` root cubes, SHA-256 `d3b267c5720029ab4b2d6332cf740c20a4bc9e11d63bb3ac97f7ed954180e871`), `65,403` multi-step refinements, `982,019` terminal leaves (`1,047,422`-line verification ledger SHA-256 `7c5f9e337f46cf8644a18a715426fefeadc21db43299dc5d75385ff97f6f8d8a`), `11.429 TiB` (`12,565,923,628,174` bytes) of binary LRAT proofs checked twice with `LRAT-Trim --forward --rup`, zero failures (`2,995` compressed proof samples retained and re-verified).

Replaying `11.429 TiB` of binary LRAT certificates inside Lean's kernel is impractical, so the two exclusions remain explicit hypotheses of Corollary 4.1 while the reduction (Theorem 1.2), all explicit witnesses (Proposition 2.2), the CNF encoding bijection and counts (Proposition 3.1), the forced blue center (Proposition 3.2), and the Cube-and-Conquer + RUP soundness theory (Section 4) are proved unconditionally from Lean's three standard axioms.

## Verification

- **Lean 4 (`v4.35.0`):** `./scripts/check.sh` verifies frozen statement hashes, scans all Lean files for forbidden constructs, rebuilds the library, and checks every mapped declaration's kernel axioms against Lean's three standard axioms.
- **`lake comparator` (standard and `--paranoid`):** independently compares `RegistryChallenge` against `RegistrySolution` under `comparator.json`, verifying exact definitional and statement agreement and confirming only the three permitted axioms are used.
- **`nanoda`:** independent proof checker run alongside `lake comparator` and on the exported declarations.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
