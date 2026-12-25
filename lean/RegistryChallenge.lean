-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# The Palindromic van der Waerden Thresholds for (3, 28) Are (728, 743)

The definitions and the 12 compared theorems. This file imports Mathlib only and has open proofs.
The library in `PalindromicVDW/` proves all 12 theorems in `PalindromicVDW/Paper.lean`.
Theorem numbers match version 2 of the paper.

Indexing convention: a 0-based index `i : Fin n` encodes the 1-based position `i.val + 1` in
`{1, ..., n}`. Under this convention, reflection `k ↦ n + 1 - k` pairs indices `i, j : Fin n`
satisfying `i.val + j.val + 1 = n`.

The comments above the compared theorems name all hypotheses. All 10 theorems from Sections 1–4
(`lemma_2_1`, `proposition_2_2`, `theorem_1_2`, `proposition_3_1_bijection`,
`proposition_3_1_counts`, `proposition_3_2`, `cube_tree_partition_sound`, `rup_refutation_sound`,
`refinement_counts_744`, and `nonvacuity_center_rup`) are proved unconditionally from Lean's three
standard axioms. `corollary_4_1` and `corollary_4_1_of_cube_rup` deduce the complete threshold
pair `(728, 743)` and span `15` given the two externally LRAT-verified unsatisfiability checks for
`mirror-729.cnf` and `mirror-744.cnf` (Section 4 computer checks, stated as explicit theorem
hypotheses; zero custom axioms).
-/

@[expose] public section

namespace PalindromicVDW

/-- Red–blue color palette for `{1, ..., n}`. -/
inductive Color : Type
  | red
  | blue
  deriving DecidableEq, Repr

/-- A red–blue coloring of `{1, ..., n}` (0-based index `i : Fin n` encodes position `i.val + 1`). -/
abbrev Coloring (n : ℕ) : Type := Fin n → Color

/-- A coloring is palindromic if reflected positions `i, j : Fin n` (`i.val + j.val + 1 = n`,
    equivalently 1-based `I + J = n + 1`) receive the same color. -/
def IsPalindromic {n : ℕ} (w : Coloring n) : Prop :=
  ∀ (i j : Fin n), i.val + j.val + 1 = n → w i = w j

/-- A coloring contains a monochromatic red 3-term arithmetic progression `a, a + d, a + 2d`
    with positive step `d ≥ 1`. -/
def HasRedAP3 {n : ℕ} (w : Coloring n) : Prop :=
  ∃ (a d : ℕ), 1 ≤ d ∧
    ∃ (h0 : a < n) (h1 : a + d < n) (h2 : a + 2 * d < n),
      w ⟨a, h0⟩ = Color.red ∧ w ⟨a + d, h1⟩ = Color.red ∧ w ⟨a + 2 * d, h2⟩ = Color.red

/-- A coloring contains a monochromatic blue 28-term arithmetic progression `a + j*d`
    (`0 ≤ j < 28`) with positive step `d ≥ 1`. -/
def HasBlueAP28 {n : ℕ} (w : Coloring n) : Prop :=
  ∃ (a d : ℕ), 1 ≤ d ∧ a + 27 * d < n ∧
    ∀ (j : ℕ), j < 28 → ∀ (h : a + j * d < n), w ⟨a + j * d, h⟩ = Color.blue

/-- A coloring of `{1, ..., n}` is admissible for `(3, 28)` if it is palindromic and contains
    neither a red 3-term AP nor a blue 28-term AP (Definition 1.1). -/
def IsAdmissible (n : ℕ) (w : Coloring n) : Prop :=
  IsPalindromic w ∧ ¬ HasRedAP3 w ∧ ¬ HasBlueAP28 w

/-- Length `n` admits an admissible palindromic `(3, 28)` coloring. -/
def HasAdmissible (n : ℕ) : Prop :=
  ∃ w : Coloring n, IsAdmissible n w

/-- The first threshold `p` of `pdw(2; 3, 28)`: the largest nonnegative integer `p` such that
    every length `1 ≤ n ≤ p` admits an admissible coloring (Definition 1.1). -/
def IsFirstThreshold (p : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∀ n : ℕ, 1 ≤ n → n ≤ m → HasAdmissible n} p

/-- The second threshold `q` of `pdw(2; 3, 28)`: the smallest positive integer `q` such that
    no length `n ≥ q` admits an admissible coloring (Definition 1.1). -/
def IsSecondThreshold (q : ℕ) : Prop :=
  IsLeast {m : ℕ | 1 ≤ m ∧ ∀ n : ℕ, m ≤ n → ¬ HasAdmissible n} q

/-- The palindromic van der Waerden threshold pair `pdw(2; 3, 28) = (p, q)` (Definition 1.1). -/
def IsThresholdPair (p q : ℕ) : Prop :=
  IsFirstThreshold p ∧ IsSecondThreshold q

/-- The palindromic span `pds(2; 3, 28) := q - p` (Definition 1.1). -/
def palindromicSpan (p q : ℕ) : ℕ :=
  q - p

/-- Trimming one position from each end of a length-`n` coloring (intended for `n ≥ 3`; returns
    the empty coloring when `n ≤ 2`), giving a coloring of length `n - 2` via `w'_j = w_{j+1}`
    (Lemma 2.1). -/
def trimColoring {n : ℕ} (w : Coloring n) : Coloring (n - 2) :=
  fun j => w ⟨j.val + 1, Nat.lt_of_succ_lt ((Nat.lt_sub_iff_add_lt (b := 2)).mp j.isLt)⟩

/-- Left-half red positions (1-based, `1 ≤ i ≤ ⌊727/2⌋ = 363`) of the published length-727
    admissible coloring (Table 1). -/
def leftReds727 : List ℕ :=
  [27, 33, 47, 56, 76, 90, 101, 121, 134, 150, 158,
   159, 172, 174, 187, 188, 193, 203, 206, 222, 245, 261,
   264, 274, 280, 293, 295, 309, 324, 333, 346, 351, 362]

/-- Left-half red positions (1-based, `1 ≤ i ≤ ⌊742/2⌋ = 371`) of the published length-742
    admissible coloring (Table 1). -/
def leftReds742 : List ℕ :=
  [22, 45, 47, 52, 78, 89, 91, 115, 127, 128, 138, 146,
   150, 158, 159, 169, 184, 212, 213, 233, 251, 252, 256, 262,
   275, 287, 295, 305, 306, 314, 336, 349, 363, 370]

/-- Left-half red positions (1-based, `1 ≤ i ≤ ⌊728/2⌋ = 364`) of the derived length-728
    admissible coloring obtained by shifting `leftReds742` down by 7 (Table 1). -/
def leftReds728 : List ℕ :=
  [15, 38, 40, 45, 71, 82, 84, 108, 120, 121, 131, 139,
   143, 151, 152, 162, 177, 205, 206, 226, 244, 245, 249, 255,
   268, 280, 288, 298, 299, 307, 329, 342, 356, 363]

/-- Palindromic coloring of length `n` determined by a list of 1-based left-half red positions:
    position `k = i.val + 1` is red iff `k` or `n + 1 - k = n - i.val` lies in `leftReds`. -/
def coloringFromLeftReds (n : ℕ) (leftReds : List ℕ) : Coloring n :=
  fun i =>
    if (i.val + 1) ∈ leftReds ∨ (n - i.val) ∈ leftReds then Color.red else Color.blue

/-- Published admissible coloring of length 727 (Table 1). -/
def witness727 : Coloring 727 := coloringFromLeftReds 727 leftReds727

/-- Published admissible coloring of length 742 (Table 1). -/
def witness742 : Coloring 742 := coloringFromLeftReds 742 leftReds742

/-- Derived admissible coloring of length 728 (Table 1). -/
def witness728 : Coloring 728 := coloringFromLeftReds 728 leftReds728

/-- Number of red positions in a length-`n` coloring. -/
def redCount {n : ℕ} (w : Coloring n) : ℕ :=
  ((List.finRange n).filter fun i => decide (w i = Color.red)).length

/-- A signed Boolean literal on variable `var : Fin n` (`pos = true` is `X_{var+1}`,
    `pos = false` is `¬ X_{var+1}`). -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- Negation of a literal. -/
def Lit.neg {n : ℕ} (l : Lit n) : Lit n :=
  ⟨l.var, !l.pos⟩

/-- Evaluation of a literal under a truth assignment `τ : Fin n → Bool`. -/
def Lit.eval {n : ℕ} (τ : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pos then τ l.var else !(τ l.var)

/-- A disjunctive clause of literals on `Fin n`. -/
abbrev Clause (n : ℕ) : Type := List (Lit n)

/-- A CNF formula on `Fin n` (conjunction of clauses). -/
abbrev CNF (n : ℕ) : Type := List (Clause n)

/-- Evaluation of a clause under a truth assignment `τ`. -/
def Clause.eval {n : ℕ} (τ : Fin n → Bool) (c : Clause n) : Bool :=
  c.any (Lit.eval τ)

/-- Satisfaction of a CNF formula by a truth assignment `τ`. -/
def CNF.Satisfies {n : ℕ} (τ : Fin n → Bool) (φ : CNF n) : Prop :=
  ∀ c ∈ φ, Clause.eval τ c = true

/-- Satisfiability of a CNF formula. -/
def CNF.Satisfiable {n : ℕ} (φ : CNF n) : Prop :=
  ∃ τ : Fin n → Bool, CNF.Satisfies τ φ

/-- Family 1 of `Φ_n` (reflection symmetry, Section 3): for each `0 ≤ i < ⌊n/2⌋`
    (1-based `1 ≤ I ≤ ⌊n/2⌋`), both binary clauses `(¬ X_I ∨ X_{n+1-I})` and `(X_I ∨ ¬ X_{n+1-I})`. -/
def symClauses (n : ℕ) : CNF n :=
  (List.range (n / 2)).flatMap fun i =>
    if h1 : i < n then
      if h2 : n - 1 - i < n then
        [ [⟨⟨i, h1⟩, false⟩, ⟨⟨n - 1 - i, h2⟩, true⟩],
          [⟨⟨i, h1⟩, true⟩,  ⟨⟨n - 1 - i, h2⟩, false⟩] ]
      else []
    else []

/-- Family 2 of `Φ_n` (forbidden red 3-APs, Section 3): ordered by increasing step
    `d ∈ {1, ..., ⌊(n-1)/2⌋}` and increasing start `a ∈ {0, ..., n - 2d - 1}`, the ternary clause
    `¬ X_{a+1} ∨ ¬ X_{a+d+1} ∨ ¬ X_{a+2d+1}`. -/
def redAP3Clauses (n : ℕ) : CNF n :=
  (List.range ((n - 1) / 2)).flatMap fun d0 =>
    let d := d0 + 1
    (List.range (n - 2 * d)).flatMap fun a =>
      if h0 : a < n then
        if h1 : a + d < n then
          if h2 : a + 2 * d < n then
            [[⟨⟨a, h0⟩, false⟩, ⟨⟨a + d, h1⟩, false⟩, ⟨⟨a + 2 * d, h2⟩, false⟩]]
          else []
        else []
      else []

/-- The 28-literal positive clause `X_{a+1} ∨ X_{a+d+1} ∨ ... ∨ X_{a+27d+1}` forbidding a blue
    28-term AP starting at 0-based `a` with step `d`. -/
def blueAP28Clause (n a d : ℕ) : Clause n :=
  (List.range 28).flatMap fun j =>
    if h : a + j * d < n then [⟨⟨a + j * d, h⟩, true⟩] else []

/-- Family 3 of `Φ_n` (forbidden blue 28-APs, Section 3): ordered by increasing step
    `d ∈ {1, ..., ⌊(n-1)/27⌋}` and increasing start `a ∈ {0, ..., n - 27d - 1}`, the 28-literal
    clause `X_{a+1} ∨ X_{a+d+1} ∨ ... ∨ X_{a+27d+1}`. -/
def blueAP28Clauses (n : ℕ) : CNF n :=
  (List.range ((n - 1) / 27)).flatMap fun d0 =>
    let d := d0 + 1
    (List.range (n - 27 * d)).flatMap fun a =>
      if a + 27 * d < n then [blueAP28Clause n a d] else []

/-- Canonical CNF encoding `Φ_n` of admissible palindromic `(3, 28)` colorings of length `n`
    (Section 3). -/
def phiCNF (n : ℕ) : CNF n :=
  symClauses n ++ redAP3Clauses n ++ blueAP28Clauses n

/-- Positive literal `X_{365}` (0-based index `364`) for the center position of length 729. -/
def centerLit729 : Lit 729 :=
  ⟨(364 : Fin 729), true⟩

/-- Appending a cube of unit-clause assumptions `ℓ_1, ..., ℓ_m` to a CNF formula `φ`. -/
def CNF.withCube {n : ℕ} (φ : CNF n) (cube : List (Lit n)) : CNF n :=
  φ ++ cube.map fun l => [l]

/-- A truth assignment satisfies an assumption cube iff it satisfies every literal in the cube. -/
def CubeSat {n : ℕ} (τ : Fin n → Bool) (cube : List (Lit n)) : Prop :=
  ∀ l ∈ cube, Lit.eval τ l = true

/-- A complete binary decision tree of assumption cubes over `Fin n` (Section 4):
    each internal node branches on a variable `v : Fin n` into `+v` and `-v` subtrees. -/
inductive CubeTree (n : ℕ) : Type
  | leaf : CubeTree n
  | branch (v : Fin n) (posSub negSub : CubeTree n) : CubeTree n

/-- Terminal leaf cubes of a binary decision tree. -/
def CubeTree.leaves {n : ℕ} : CubeTree n → List (List (Lit n))
  | .leaf => [[]]
  | .branch v p neg =>
      (p.leaves.map fun L => ⟨v, true⟩ :: L) ++
      (neg.leaves.map fun L => ⟨v, false⟩ :: L)

/-- Rational cover measure `∑_{L ∈ leaves} 2^{-|L|}` of a list of cubes. -/
def cubesMeasure {n : ℕ} (cubes : List (List (Lit n))) : ℚ :=
  (cubes.map fun L => ((1 : ℚ) / 2) ^ L.length).sum

/-- Derivation of a unit-propagation conflict from CNF `φ` under assumed unit literals `units`. -/
inductive UnitPropConflict {n : ℕ} (φ : CNF n) : List (Lit n) → Prop
  | conflict {units : List (Lit n)} {d : Clause n}
      (hd : d ∈ φ) (hfalse : ∀ l ∈ d, l.neg ∈ units) :
      UnitPropConflict φ units
  | propagate {units : List (Lit n)} {d : Clause n} {u : Lit n}
      (hd : d ∈ φ) (hu : u ∈ d)
      (hrest : ∀ l ∈ d, l = u ∨ l.neg ∈ units)
      (hnext : UnitPropConflict φ (u :: units)) :
      UnitPropConflict φ units

/-- A clause `c` is a RUP (Reverse Unit Propagation) consequence of `φ` if assuming `¬ c`
    yields a unit-propagation conflict in `φ`. -/
def IsRupClause {n : ℕ} (φ : CNF n) (c : Clause n) : Prop :=
  UnitPropConflict φ (c.map Lit.neg)

/-- A valid RUP refutation of `φ`: a finite sequence of clauses, each RUP-implied by `φ`
    together with previously derived clauses, culminating in a formula containing the empty
    clause `[]`. -/
inductive ValidRupRefutation {n : ℕ} : CNF n → List (Clause n) → Prop
  | empty {φ : CNF n} (h : [] ∈ φ) : ValidRupRefutation φ []
  | step {φ : CNF n} {c : Clause n} {rest : List (Clause n)}
      (hrup : IsRupClause φ c)
      (hrest : ValidRupRefutation (c :: φ) rest) :
      ValidRupRefutation φ (c :: rest)

/-- Table 3 per-`k` distribution `(k, root cubes, verified leaves, refinement events)` for
    `mirror-744.cnf` (Section 4.2, Table 3). -/
def table3Rows744 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,   1,       1,      0),
   (1,  10,      10,      0),
   (2,  45,      45,      0),
   (3, 120,     120,      0),
   (4, 210,     375,     11),
   (5, 252,    6535,    419),
   (6, 210,   30284,   2005),
   (7, 120,  112494,   7492),
   (8,  45,  300600,  20038),
   (9,  10,  373492,  24900),
   (10,  1,  158063,  10538)]

namespace Paper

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
  sorry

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
  sorry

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
  sorry

/-- **Proposition 3.1** (exact encoding bijection): for every `n : ℕ` (in particular every
    `n ≥ 28`), truth assignments satisfying `phiCNF n` are in bijection with admissible palindromic
    `(3, 28)` colorings of `{1, ..., n}` via `w_i = red ↔ τ(X_i) = true`. -/
theorem proposition_3_1_bijection (n : ℕ) :
    ∃ e : {τ : Fin n → Bool // CNF.Satisfies τ (phiCNF n)} ≃
          {w : Coloring n // IsAdmissible n w},
      ∀ (τ : Fin n → Bool) (hτ : CNF.Satisfies τ (phiCNF n)) (i : Fin n),
        (e ⟨τ, hτ⟩).val i = if τ i then Color.red else Color.blue := by
  sorry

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
  sorry

/-- **Proposition 3.2** (Forced blue center for odd length 729): `Φ_{729} ∧ X_{365}` is
    unsatisfiable, and equivalently every admissible palindromic `(3, 28)` coloring of length 729
    colors position 365 (0-based index 364) blue. -/
theorem proposition_3_2 :
    ¬ CNF.Satisfiable ((phiCNF 729).withCube [centerLit729]) ∧
    ∀ w : Coloring 729, IsAdmissible 729 w → w (364 : Fin 729) = Color.blue := by
  sorry

/-- **Section 4(b)** (Cube-and-Conquer binary decision partition soundness): every complete binary
    decision tree `T : CubeTree n` has exact rational cover measure `∑_L 2^{-|L|} = 1`, every truth
    assignment satisfies a unique terminal leaf cube of `T`, and if every terminal leaf formula
    `φ.withCube L` is unsatisfiable then `φ` is unsatisfiable. -/
theorem cube_tree_partition_sound (n : ℕ) (T : CubeTree n) :
    cubesMeasure T.leaves = 1 ∧
    (∀ τ : Fin n → Bool, ∃! i : Fin T.leaves.length, CubeSat τ (T.leaves.get i)) ∧
    (∀ φ : CNF n, (∀ L ∈ T.leaves, ¬ CNF.Satisfiable (φ.withCube L)) → ¬ CNF.Satisfiable φ) := by
  sorry

/-- **Section 4(c)** (RUP refutation soundness): every CNF formula `φ` admitting a valid RUP
    refutation is unsatisfiable, and if every terminal leaf formula of a complete binary decision
    tree `T` admits a valid RUP refutation then `φ` is unsatisfiable. -/
theorem rup_refutation_sound (n : ℕ) (φ : CNF n) :
    (∀ π : List (Clause n), ValidRupRefutation φ π → ¬ CNF.Satisfiable φ) ∧
    (∀ T : CubeTree n,
      (∀ L ∈ T.leaves, ∃ π : List (Clause n), ValidRupRefutation (φ.withCube L) π) →
      ¬ CNF.Satisfiable φ) := by
  sorry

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
    (table3Rows744.map fun r => r.2.2.2).sum = 65403 := by
  sorry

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
  sorry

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
    palindromicSpan 728 743 = 15 := by
  sorry

/-- Non-vacuity witness for `ValidRupRefutation`: `(phiCNF 729).withCube [centerLit729]` admits
    an explicit valid RUP refutation in Lean. -/
theorem nonvacuity_center_rup :
    ∃ π : List (Clause 729), ValidRupRefutation ((phiCNF 729).withCube [centerLit729]) π := by
  sorry

end Paper
end PalindromicVDW
