# Kernel axiom audit

Lean reported dependencies for 12 distinct declarations in 12 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PalindromicVDW.Paper.corollary_4_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.corollary_4_1_of_cube_rup` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.cube_tree_partition_sound` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.lemma_2_1` | 2 | `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.nonvacuity_center_rup` | 13 | `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.proposition_2_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.proposition_3_1_bijection` | 5 | `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.proposition_3_1_counts` | 6 | `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.proposition_3_2` | 7 | `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.refinement_counts_744` | 10 | `propext` |
| `PalindromicVDW.Paper.rup_refutation_sound` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PalindromicVDW.Paper.theorem_1_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
