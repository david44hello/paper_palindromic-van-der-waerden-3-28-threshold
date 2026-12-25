-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
import PalindromicVDW.Parity
import PalindromicVDW.Witnesses
import PalindromicVDW.CNF
import PalindromicVDW.CubeAndConquer

/-!
# Compared Theorems for Paper Version 2

Proves every numbered result of *The Palindromic van der Waerden Thresholds for (3, 28) Are
(728, 743)* (version 2) under the exact names and signatures matched by `RegistryChallenge.lean`.
-/

@[expose] public section

namespace PalindromicVDW.Paper

open PalindromicVDW

/-- **Lemma 2.1** (Parity-preserving end deletion): for every `n ≥ 3` and every admissible
    palindromic `(3, 28)` coloring `w` of length `n`, the trimmed coloring `trimColoring w` of
    length `n - 2` is admissible. Consequently:
    (i) an admissible coloring of length `n` yields an admissible coloring of every positive
    length `1 ≤ m ≤ n` with `m % 2 = n % 2`; and
    (ii) if positive length `n₀` admits no admissible coloring, then no length `n ≥ n₀` with
    `n % 2 = n₀ % 2` admits an admissible coloring. -/
theorem lemma_2_1 :
    (∀ (n : ℕ), 3 ≤ n → ∀ (w : Coloring n), IsAdmissible n w →
      1 ≤ n - 2 ∧ IsAdmissible (n - 2) (trimColoring w)) ∧
    (∀ (m n : ℕ), 1 ≤ m → m ≤ n → m % 2 = n % 2 → HasAdmissible n → HasAdmissible m) ∧
    (∀ (n₀ n : ℕ), 1 ≤ n₀ → n₀ ≤ n → n % 2 = n₀ % 2 → ¬ HasAdmissible n₀ → ¬ HasAdmissible n) := by
  exact ⟨fun _ hn _ hw => ⟨by omega, isAdmissible_trimColoring hn hw⟩,
         fun _ _ hm hmn hpar hn => hasAdmissible_of_le_of_parity hm hmn hpar hn,
         fun _ _ hn₀ hle hpar hfail => not_hasAdmissible_of_ge_of_parity hn₀ hle hpar hfail⟩

/-- **Proposition 2.2** and **Table 1** (Admissible colorings through lengths 727 and 742):
    the published Table 1 colorings `witness727` (33 left-half red positions, 66 red total, blue
    center position 364) and `witness742` (34 left-half red positions, 68 red total) are admissible,
    the Table 1 coloring `witness728` (34 left-half red positions, 68 red total) equals
    `witness742` trimmed by 7 positions from each end and is admissible, and hence every odd length
    `1 ≤ n ≤ 727`, every even length `2 ≤ n ≤ 742`, and every positive length `1 ≤ n ≤ 728` admits
    an admissible palindromic `(3, 28)` coloring. -/
theorem proposition_2_2 :
    IsAdmissible 727 witness727 ∧
    IsAdmissible 742 witness742 ∧
    IsAdmissible 728 witness728 ∧
    (∀ (i : Fin 728) (h : i.val + 7 < 742), witness728 i = witness742 ⟨i.val + 7, h⟩) ∧
    leftReds727.length = 33 ∧ redCount witness727 = 66 ∧
    witness727 (363 : Fin 727) = Color.blue ∧
    leftReds742.length = 34 ∧ redCount witness742 = 68 ∧
    leftReds728.length = 34 ∧ redCount witness728 = 68 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 727 → Odd n → HasAdmissible n) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 742 → Even n → HasAdmissible n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 728 → HasAdmissible n) := by
  rcases witness727_meta with ⟨h727l, h727r, h727c⟩
  rcases witness742_meta with ⟨h742l, h742r⟩
  rcases witness728_meta with ⟨h728l, h728r⟩
  exact ⟨isAdmissible_witness727, isAdmissible_witness742, isAdmissible_witness728,
         fun i _ => witness728_eq_trim7 i,
         h727l, h727r, h727c, h742l, h742r, h728l, h728r,
         fun _ h1 hle hodd => hasAdmissible_odd_le_727 h1 hle hodd,
         fun _ h2 hle heven => hasAdmissible_even_le_742 h2 hle heven,
         fun _ h1 hle => hasAdmissible_le_728 h1 hle⟩

/-- **Theorem 1.2** (Reduction to lengths 729 and 744):
    every odd length `1 ≤ n ≤ 727` and every even length `2 ≤ n ≤ 742` (hence every `1 ≤ n ≤ 728`)
    admits an admissible palindromic `(3, 28)` coloring. Consequently:
    (i) if length 729 admits no admissible coloring, then 727 is the largest admissible odd length
    and the first threshold is `p = 728`; and
    (ii) if neither length 729 nor length 744 admits an admissible coloring, then 742 is the
    largest admissible even length, no length `n ≥ 743` is admissible, the threshold pair is
    `pdw(2; 3, 28) = (728, 743)`, and the palindromic span is `pds(2; 3, 28) = 15`. -/
theorem theorem_1_2 :
    (∀ n : ℕ, 1 ≤ n → n ≤ 727 → Odd n → HasAdmissible n) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 742 → Even n → HasAdmissible n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 728 → HasAdmissible n) ∧
    (¬ HasAdmissible 729 →
      IsGreatest {n : ℕ | Odd n ∧ HasAdmissible n} 727 ∧
      IsFirstThreshold 728) ∧
    (¬ HasAdmissible 729 → ¬ HasAdmissible 744 →
      IsGreatest {n : ℕ | Even n ∧ HasAdmissible n} 742 ∧
      (∀ n : ℕ, 743 ≤ n → ¬ HasAdmissible n) ∧
      IsThresholdPair 728 743 ∧
      palindromicSpan 728 743 = 15) := by
  refine ⟨fun _ h1 hle hodd => hasAdmissible_odd_le_727 h1 hle hodd,
          fun _ h2 hle heven => hasAdmissible_even_le_742 h2 hle heven,
          fun _ h1 hle => hasAdmissible_le_728 h1 hle, ?_, ?_⟩
  · intro hno729
    have hodd_fail : ∀ n : ℕ, 729 ≤ n → Odd n → ¬ HasAdmissible n := by
      intro n hge hodd
      rcases hodd with ⟨k, rfl⟩
      exact not_hasAdmissible_of_ge_of_parity (by omega) hge (by omega) hno729
    refine ⟨⟨⟨⟨363, by omega⟩, ⟨witness727, isAdmissible_witness727⟩⟩, ?_⟩,
            ⟨fun n h1 hle => hasAdmissible_le_728 h1 hle, ?_⟩⟩
    · rintro n ⟨hodd, hadm⟩
      by_contra hgt
      have hge : 729 ≤ n := by
        rcases hodd with ⟨k, rfl⟩
        omega
      exact hodd_fail n hge hodd hadm
    · intro m hm
      by_contra hgt
      exact hno729 (hm 729 (by omega) (by omega))
  · intro hno729 hno744
    have hodd_fail : ∀ n : ℕ, 729 ≤ n → Odd n → ¬ HasAdmissible n := by
      intro n hge hodd
      rcases hodd with ⟨k, rfl⟩
      exact not_hasAdmissible_of_ge_of_parity (by omega) hge (by omega) hno729
    have heven_fail : ∀ n : ℕ, 744 ≤ n → Even n → ¬ HasAdmissible n := by
      intro n hge heven
      rcases heven with ⟨k, rfl⟩
      exact not_hasAdmissible_of_ge_of_parity (by omega) hge (by omega) hno744
    have hge743_fail : ∀ n : ℕ, 743 ≤ n → ¬ HasAdmissible n := by
      intro n hge
      rcases Nat.even_or_odd n with heven | hodd
      · have h744 : 744 ≤ n := by
          rcases heven with ⟨k, rfl⟩
          omega
        exact heven_fail n h744 heven
      · exact hodd_fail n (by omega) hodd
    have hfirst : IsFirstThreshold 728 := by
      refine ⟨fun n h1 hle => hasAdmissible_le_728 h1 hle, ?_⟩
      intro m hm
      by_contra hgt
      exact hno729 (hm 729 (by omega) (by omega))
    have hsecond : IsSecondThreshold 743 := by
      refine ⟨⟨by omega, hge743_fail⟩, ?_⟩
      rintro m ⟨_, hno_ge⟩
      by_contra hlt
      exact hno_ge 742 (by omega) ⟨witness742, isAdmissible_witness742⟩
    refine ⟨⟨⟨⟨371, by omega⟩, ⟨witness742, isAdmissible_witness742⟩⟩, ?_⟩,
            hge743_fail, ⟨hfirst, hsecond⟩, rfl⟩
    rintro n ⟨heven, hadm⟩
    by_contra hgt
    have h744 : 744 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    exact heven_fail n h744 heven hadm

/-- **Proposition 3.1** (exact encoding bijection): for every `n : ℕ` (in particular every
    `n ≥ 28`), truth assignments satisfying `phiCNF n` are in bijection with admissible palindromic
    `(3, 28)` colorings of `{1, ..., n}` via `w_i = red ↔ τ(X_i) = true`. -/
theorem proposition_3_1_bijection (n : ℕ) :
    ∃ e : {τ : Fin n → Bool // CNF.Satisfies τ (phiCNF n)} ≃
          {w : Coloring n // IsAdmissible n w},
      ∀ (τ : Fin n → Bool) (hτ : CNF.Satisfies τ (phiCNF n)) (i : Fin n),
        (e ⟨τ, hτ⟩).val i = if τ i then Color.red else Color.blue := by
  exact ⟨phiCNFEquiv n, fun _ _ _ => rfl⟩

/-- **Proposition 3.1** and **Table 2** (clause widths and counts): for every `n`, clauses in
    Families 1, 2, and 3 have widths 2, 3, and 28 respectively; `phiCNF 729` has
    `728 + 132,496 + 9,477 = 142,701` clauses; and `phiCNF 744` has
    `744 + 138,012 + 9,882 = 148,638` clauses. -/
theorem proposition_3_1_counts :
    (∀ n : ℕ, ∀ c ∈ symClauses n, c.length = 2) ∧
    (∀ n : ℕ, ∀ c ∈ redAP3Clauses n, c.length = 3) ∧
    (∀ n : ℕ, ∀ c ∈ blueAP28Clauses n, c.length = 28) ∧
    (symClauses 729).length = 728 ∧
    (redAP3Clauses 729).length = 132496 ∧
    (blueAP28Clauses 729).length = 9477 ∧
    (phiCNF 729).length = 142701 ∧
    (symClauses 744).length = 744 ∧
    (redAP3Clauses 744).length = 138012 ∧
    (blueAP28Clauses 744).length = 9882 ∧
    (phiCNF 744).length = 148638 := by
  rcases phiCNF_729_counts with ⟨a1, a2, a3, a4⟩
  rcases phiCNF_744_counts with ⟨b1, b2, b3, b4⟩
  exact ⟨symClauses_width, redAP3Clauses_width, blueAP28Clauses_width,
         a1, a2, a3, a4, b1, b2, b3, b4⟩

/-- **Proposition 3.2** (Forced blue center for odd length 729): `Φ_{729} ∧ X_{365}` is
    unsatisfiable, and equivalently every admissible palindromic `(3, 28)` coloring of length 729
    colors position 365 (0-based index 364) blue. -/
theorem proposition_3_2 :
    ¬ CNF.Satisfiable ((phiCNF 729).withCube [centerLit729]) ∧
    ∀ w : Coloring 729, IsAdmissible 729 w → w (364 : Fin 729) = Color.blue := by
  exact ⟨not_satisfiable_phiCNF_729_centerRed, fun _ hw => center_blue_of_isAdmissible_729 hw⟩

/-- **Section 4(b)** (Cube-and-Conquer binary decision partition soundness): every complete binary
    decision tree `T : CubeTree n` has exact rational cover measure `∑_L 2^{-|L|} = 1`, every truth
    assignment satisfies a unique terminal leaf cube of `T`, and if every terminal leaf formula
    `φ.withCube L` is unsatisfiable then `φ` is unsatisfiable. -/
theorem cube_tree_partition_sound (n : ℕ) (T : CubeTree n) :
    cubesMeasure T.leaves = 1 ∧
    (∀ τ : Fin n → Bool, ∃! i : Fin T.leaves.length, CubeSat τ (T.leaves.get i)) ∧
    (∀ φ : CNF n, (∀ L ∈ T.leaves, ¬ CNF.Satisfiable (φ.withCube L)) → ¬ CNF.Satisfiable φ) := by
  exact ⟨cubeTree_measure_eq_one T,
         fun τ => cubeTree_exists_unique_leaf T τ,
         fun φ h => unsat_of_cubeTree φ T h⟩

/-- **Section 4(c)** (RUP refutation soundness): every CNF formula `φ` admitting a valid RUP
    refutation is unsatisfiable, and if every terminal leaf formula of a complete binary decision
    tree `T` admits a valid RUP refutation then `φ` is unsatisfiable. -/
theorem rup_refutation_sound (n : ℕ) (φ : CNF n) :
    (∀ π : List (Clause n), ValidRupRefutation φ π → ¬ CNF.Satisfiable φ) ∧
    (∀ T : CubeTree n,
      (∀ L ∈ T.leaves, ∃ π : List (Clause n), ValidRupRefutation (φ.withCube L) π) →
      ¬ CNF.Satisfiable φ) := by
  exact ⟨fun _ h => rupRefutation_sound h,
         fun T h => unsat_of_cubeTree_rupRefuted φ T h⟩

/-- **Section 4.2(a)** and **Table 3** (Refinement-forest leaf counts for `mirror-744.cnf`):
    exact arithmetic identities for the 65,403 refinements (`65,353` of 16 children + `50` of 15),
    1,046,398 child cubes, 982,019 terminal leaves, 1,047,422 ledger records, 980,995 / 982,018
    binary branch nodes, and Table 3 column sums. -/
theorem refinement_counts_744 :
    65353 + 50 = 65403 ∧
    65353 * 16 + 50 * 15 = 1046398 ∧
    1024 + (1046398 - 65403) = 982019 ∧
    65403 + 982019 = 1047422 ∧
    982019 - 1024 = 980995 ∧
    982019 - 1 = 982018 ∧
    (table3Rows744.map fun r => r.2.1).sum = 1024 ∧
    (table3Rows744.map fun r => r.2.2.1).sum = 982019 ∧
    (table3Rows744.map fun r => r.2.2.2).sum = 65403 :=
  PalindromicVDW.refinement_counts_744

/-- **Corollary 4.1** (Complete palindromic van der Waerden thresholds for `(3, 28)`):
    given the two externally LRAT-verified unsatisfiability checks `h729 : ¬ CNF.Satisfiable (phiCNF 729)`
    and `h744 : ¬ CNF.Satisfiable (phiCNF 744)` (computer checks of `mirror-729.cnf` and
    `mirror-744.cnf`, Section 4), neither length 729 nor length 744 admits an admissible coloring,
    and hence:
    (i) the largest admissible odd length is 727 and the largest admissible even length is 742;
    (ii) every `1 ≤ n ≤ 728` is admissible, every odd `n ≥ 729` and every even `n ≥ 744` fails,
    and no `n ≥ 743` is admissible; and
    (iii) `pdw(2; 3, 28) = (728, 743)` with palindromic span `pds(2; 3, 28) = 15`. -/
theorem corollary_4_1
    (h729 : ¬ CNF.Satisfiable (phiCNF 729))
    (h744 : ¬ CNF.Satisfiable (phiCNF 744)) :
    ¬ HasAdmissible 729 ∧
    ¬ HasAdmissible 744 ∧
    IsGreatest {n : ℕ | Odd n ∧ HasAdmissible n} 727 ∧
    IsGreatest {n : ℕ | Even n ∧ HasAdmissible n} 742 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 728 → HasAdmissible n) ∧
    (∀ n : ℕ, 729 ≤ n → Odd n → ¬ HasAdmissible n) ∧
    (∀ n : ℕ, 744 ≤ n → Even n → ¬ HasAdmissible n) ∧
    (∀ n : ℕ, 743 ≤ n → ¬ HasAdmissible n) ∧
    IsThresholdPair 728 743 ∧
    palindromicSpan 728 743 = 15 := by
  have hno729 : ¬ HasAdmissible 729 := fun h => h729 ((satisfiable_phiCNF_iff 729).mpr h)
  have hno744 : ¬ HasAdmissible 744 := fun h => h744 ((satisfiable_phiCNF_iff 744).mpr h)
  rcases theorem_1_2 with ⟨_, _, hle728, hpart1, hpart2⟩
  rcases hpart1 hno729 with ⟨hmaxOdd, _⟩
  rcases hpart2 hno729 hno744 with ⟨hmaxEven, hge743, hpair, hspan⟩
  refine ⟨hno729, hno744, hmaxOdd, hmaxEven, hle728, ?_, ?_, hge743, hpair, hspan⟩
  · intro n hge hodd
    rcases hodd with ⟨k, rfl⟩
    exact not_hasAdmissible_of_ge_of_parity (by omega) hge (by omega) hno729
  · intro n hge heven
    rcases heven with ⟨k, rfl⟩
    exact not_hasAdmissible_of_ge_of_parity (by omega) hge (by omega) hno744

/-- **Corollary 4.1 (Cube-and-Conquer + RUP form)**:
    given complete binary decision trees `T729 : CubeTree 729` and `T744 : CubeTree 744` whose
    terminal leaf formulas `(phiCNF 729).withCube L` and `(phiCNF 744).withCube L` each have a
    valid RUP refutation (modeling the pure-RUP `LRAT-Trim --forward --rup` fragment used for
    `mirror-744.cnf` in Section 4.2(c); Section 4.1 checked `mirror-729.cnf` with `LRAT-Trim`
    using `--forward --rup` or `--no-trim`, which is covered directly by `corollary_4_1`),
    concludes the complete threshold pair `pdw(2; 3, 28) = (728, 743)` and span `15`. -/
theorem corollary_4_1_of_cube_rup
    (T729 : CubeTree 729)
    (hT729 : ∀ L ∈ T729.leaves, ∃ π : List (Clause 729), ValidRupRefutation ((phiCNF 729).withCube L) π)
    (T744 : CubeTree 744)
    (hT744 : ∀ L ∈ T744.leaves, ∃ π : List (Clause 744), ValidRupRefutation ((phiCNF 744).withCube L) π) :
    ¬ HasAdmissible 729 ∧
    ¬ HasAdmissible 744 ∧
    IsGreatest {n : ℕ | Odd n ∧ HasAdmissible n} 727 ∧
    IsGreatest {n : ℕ | Even n ∧ HasAdmissible n} 742 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 728 → HasAdmissible n) ∧
    (∀ n : ℕ, 729 ≤ n → Odd n → ¬ HasAdmissible n) ∧
    (∀ n : ℕ, 744 ≤ n → Even n → ¬ HasAdmissible n) ∧
    (∀ n : ℕ, 743 ≤ n → ¬ HasAdmissible n) ∧
    IsThresholdPair 728 743 ∧
    palindromicSpan 728 743 = 15 :=
  corollary_4_1
    (unsat_of_cubeTree_rupRefuted (phiCNF 729) T729 hT729)
    (unsat_of_cubeTree_rupRefuted (phiCNF 744) T744 hT744)

/-- Non-vacuity witness for `ValidRupRefutation`: `(phiCNF 729).withCube [centerLit729]` admits
    an explicit valid RUP refutation in Lean. -/
theorem nonvacuity_center_rup :
    ∃ π : List (Clause 729), ValidRupRefutation ((phiCNF 729).withCube [centerLit729]) π :=
  exists_rupRefutation_center729

end PalindromicVDW.Paper
