-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs

/-!
# Parity-Preserving End Deletion (Lemma 2.1)

Proves that trimming one position from each end of an admissible palindromic `(3, 28)` coloring
of length `n ≥ 3` yields an admissible palindromic `(3, 28)` coloring of length `n - 2`, together
with its parity-descent and contrapositive corollaries (Lemma 2.1 (i)–(ii)).
-/

@[expose] public section

namespace PalindromicVDW

/-- Lemma 2.1 (core step): trimming one position from each end preserves admissibility. -/
theorem isAdmissible_trimColoring {n : ℕ} (hn : 3 ≤ n) {w : Coloring n}
    (hw : IsAdmissible n w) : IsAdmissible (n - 2) (trimColoring w) := by
  rcases hw with ⟨hpal, hred, hblue⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hi : i.val + 1 < n := Nat.lt_of_succ_lt ((Nat.lt_sub_iff_add_lt (b := 2)).mp i.isLt)
    have hj : j.val + 1 < n := Nat.lt_of_succ_lt ((Nat.lt_sub_iff_add_lt (b := 2)).mp j.isLt)
    exact hpal ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ (by dsimp; omega)
  · rintro ⟨a, d, hd, h0, h1, h2, hr0, hr1, hr2⟩
    apply hred
    refine ⟨a + 1, d, hd, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · exact hr0
    · simpa [trimColoring, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr1
    · simpa [trimColoring, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr2
  · rintro ⟨a, d, hd, h27, hbl⟩
    apply hblue
    refine ⟨a + 1, d, hd, by omega, ?_⟩
    intro j hj hlt
    have hjd : j * d ≤ 27 * d := Nat.mul_le_mul_right d (by omega)
    have hlt' : a + j * d < n - 2 := by omega
    have hmem := hbl j hj hlt'
    simpa [trimColoring, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmem

/-- Iterating end deletion `k` times yields an admissible coloring of length `n - 2 * k`. -/
theorem hasAdmissible_sub_two_mul {n : ℕ} (k : ℕ) (hk : 2 * k + 1 ≤ n)
    (hn : HasAdmissible n) : HasAdmissible (n - 2 * k) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    have hk' : 2 * k + 1 ≤ n := by omega
    rcases ih hk' with ⟨w, hw⟩
    have hge3 : 3 ≤ n - 2 * k := by omega
    have htrim := isAdmissible_trimColoring hge3 hw
    have heq : n - 2 * (k + 1) = (n - 2 * k) - 2 := by omega
    rw [heq]
    exact ⟨trimColoring w, htrim⟩

/-- Lemma 2.1 (i): an admissible coloring of length `n` yields an admissible coloring of every
    positive length `m ≤ n` with `m ≡ n (mod 2)`. -/
theorem hasAdmissible_of_le_of_parity {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hpar : m % 2 = n % 2) (hn : HasAdmissible n) : HasAdmissible m := by
  have hsub : n - 2 * ((n - m) / 2) = m := by omega
  have hk : 2 * ((n - m) / 2) + 1 ≤ n := by omega
  rw [← hsub]
  exact hasAdmissible_sub_two_mul ((n - m) / 2) hk hn

/-- Lemma 2.1 (ii): if length `n₀` admits no admissible coloring, then no length `n ≥ n₀` with
    `n ≡ n₀ (mod 2)` admits an admissible coloring. -/
theorem not_hasAdmissible_of_ge_of_parity {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hle : n₀ ≤ n)
    (hpar : n % 2 = n₀ % 2) (hfail : ¬ HasAdmissible n₀) : ¬ HasAdmissible n := by
  intro hn
  exact hfail (hasAdmissible_of_le_of_parity hn₀ hle hpar.symm hn)

end PalindromicVDW
