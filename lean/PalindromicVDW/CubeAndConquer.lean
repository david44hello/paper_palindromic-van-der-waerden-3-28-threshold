-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
public import PalindromicVDW.CNF
import Mathlib.Tactic.Ring

/-!
# Cube-and-Conquer Partition Soundness, RUP Refutation Soundness, and Section 4.2 Counts

Proves:
- Exact rational cover measure `∑_{L ∈ T.leaves} 2^{-|L|} = 1` for every complete binary decision
  tree `T : CubeTree n`.
- Unique leaf cube satisfaction: every truth assignment `τ : Fin n → Bool` satisfies a unique
  terminal leaf cube of `T`.
- Cube-and-Conquer UNSAT transfer: if every terminal leaf formula `φ.withCube L` is unsatisfiable,
  then `φ` is unsatisfiable.
- RUP refutation soundness (`ValidRupRefutation φ π → ¬ CNF.Satisfiable φ`), matching
  `LRAT-Trim --forward --rup`.
- Concrete non-vacuity witness: an explicit 29-step `ValidRupRefutation` of
  `(phiCNF 729).withCube [centerLit729]`.
- Exact Section 4.2(a) refinement-forest leaf count identities and Table 3 column sums.
-/

@[expose] public section

namespace PalindromicVDW

/-! ### Exact rational cover measure and unique leaf satisfaction -/

private theorem cubesMeasure_append {n : ℕ} (a b : List (List (Lit n))) :
    cubesMeasure (a ++ b) = cubesMeasure a + cubesMeasure b := by
  simp [cubesMeasure, List.map_append, List.sum_append]

private theorem cubesMeasure_map_cons {n : ℕ} (l : Lit n) (cs : List (List (Lit n))) :
    cubesMeasure (cs.map fun L => l :: L) = ((1 : ℚ) / 2) * cubesMeasure cs := by
  induction cs with
  | nil => simp [cubesMeasure]
  | cons L rest ih =>
    simp only [cubesMeasure, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [pow_succ', ih]
    ring

/-- Every complete binary decision tree has exact rational cover measure `∑_L 2^{-|L|} = 1`. -/
theorem cubeTree_measure_eq_one {n : ℕ} (T : CubeTree n) :
    cubesMeasure T.leaves = 1 := by
  induction T with
  | leaf =>
    simp [CubeTree.leaves, cubesMeasure]
  | branch v p neg ihp ihn =>
    simp only [CubeTree.leaves, cubesMeasure_append, cubesMeasure_map_cons, ihp, ihn]
    ring

/-- Every truth assignment satisfies a unique terminal leaf cube of a complete binary decision tree. -/
theorem cubeTree_exists_unique_leaf {n : ℕ} (T : CubeTree n) (τ : Fin n → Bool) :
    ∃! i : Fin T.leaves.length, CubeSat τ (T.leaves.get i) := by
  induction T with
  | leaf =>
    refine ⟨⟨0, by simp [CubeTree.leaves]⟩, ?_, ?_⟩
    · intro l hl
      simp [CubeTree.leaves] at hl
    · intro j _
      ext
      have := j.isLt
      simp [CubeTree.leaves] at this
      omega
  | branch v p neg ihp ihn =>
    set lp := p.leaves.map fun L => (⟨v, true⟩ : Lit n) :: L
    set ln := neg.leaves.map fun L => (⟨v, false⟩ : Lit n) :: L
    have hlen : (CubeTree.branch v p neg).leaves = lp ++ ln := rfl
    cases hv : τ v with
    | true =>
      rcases ihp with ⟨ip, hsatp, huniqp⟩
      have hidx_lt : ip.val < (CubeTree.branch v p neg).leaves.length := by
        rw [hlen, List.length_append]
        have := ip.isLt
        simp only [lp, List.length_map]
        omega
      refine ⟨⟨ip.val, hidx_lt⟩, ?_, ?_⟩
      · dsimp only
        have hget : (CubeTree.branch v p neg).leaves.get ⟨ip.val, hidx_lt⟩ =
            ⟨v, true⟩ :: p.leaves.get ip := by
          simp only [hlen, List.get_eq_getElem]
          rw [List.getElem_append_left (by simp [lp])]
          simp [lp]
        rw [hget]
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp [Lit.eval, hv]
        · exact hsatp l hl
      · intro j hj
        by_cases hjlt : j.val < lp.length
        · have hj_p : j.val < p.leaves.length := by simpa [lp] using hjlt
          have hget : (CubeTree.branch v p neg).leaves.get j =
              ⟨v, true⟩ :: p.leaves.get ⟨j.val, hj_p⟩ := by
            simp only [hlen, List.get_eq_getElem]
            rw [List.getElem_append_left hjlt]
            simp [lp]
          rw [hget] at hj
          have hsub : CubeSat τ (p.leaves.get ⟨j.val, hj_p⟩) :=
            fun l hl => hj l (List.mem_cons_of_mem _ hl)
          have heq : (⟨j.val, hj_p⟩ : Fin p.leaves.length) = ip := huniqp ⟨j.val, hj_p⟩ hsub
          exact Fin.ext (show j.val = ip.val from congrArg Fin.val heq)
        · exfalso
          have hge : lp.length ≤ j.val := Nat.le_of_not_lt hjlt
          have hjlen : j.val < lp.length + ln.length := by
            simpa [hlen, List.length_append] using j.isLt
          have hj_n : j.val - lp.length < neg.leaves.length := by
            simp only [ln, List.length_map] at hjlen
            omega
          have hget : (CubeTree.branch v p neg).leaves.get j =
              ⟨v, false⟩ :: neg.leaves.get ⟨j.val - lp.length, hj_n⟩ := by
            simp only [hlen, List.get_eq_getElem]
            rw [List.getElem_append_right hge]
            simp [ln]
          rw [hget] at hj
          have hf := hj ⟨v, false⟩ List.mem_cons_self
          simp [Lit.eval, hv] at hf
    | false =>
      rcases ihn with ⟨in_, hsatn, huniqn⟩
      have hidx_lt : lp.length + in_.val < (CubeTree.branch v p neg).leaves.length := by
        rw [hlen, List.length_append]
        have := in_.isLt
        simp only [ln, List.length_map]
        omega
      refine ⟨⟨lp.length + in_.val, hidx_lt⟩, ?_, ?_⟩
      · dsimp only
        have hget : (CubeTree.branch v p neg).leaves.get ⟨lp.length + in_.val, hidx_lt⟩ =
            ⟨v, false⟩ :: neg.leaves.get in_ := by
          simp only [hlen, List.get_eq_getElem]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp [ln]
        rw [hget]
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp [Lit.eval, hv]
        · exact hsatn l hl
      · intro j hj
        by_cases hjlt : j.val < lp.length
        · exfalso
          have hj_p : j.val < p.leaves.length := by simpa [lp] using hjlt
          have hget : (CubeTree.branch v p neg).leaves.get j =
              ⟨v, true⟩ :: p.leaves.get ⟨j.val, hj_p⟩ := by
            simp only [hlen, List.get_eq_getElem]
            rw [List.getElem_append_left hjlt]
            simp [lp]
          rw [hget] at hj
          have hf := hj ⟨v, true⟩ List.mem_cons_self
          simp [Lit.eval, hv] at hf
        · have hge : lp.length ≤ j.val := Nat.le_of_not_lt hjlt
          have hjlen : j.val < lp.length + ln.length := by
            simpa [hlen, List.length_append] using j.isLt
          have hj_n : j.val - lp.length < neg.leaves.length := by
            simp only [ln, List.length_map] at hjlen
            omega
          have hget : (CubeTree.branch v p neg).leaves.get j =
              ⟨v, false⟩ :: neg.leaves.get ⟨j.val - lp.length, hj_n⟩ := by
            simp only [hlen, List.get_eq_getElem]
            rw [List.getElem_append_right hge]
            simp [ln]
          rw [hget] at hj
          have hsub : CubeSat τ (neg.leaves.get ⟨j.val - lp.length, hj_n⟩) :=
            fun l hl => hj l (List.mem_cons_of_mem _ hl)
          have heq : (⟨j.val - lp.length, hj_n⟩ : Fin neg.leaves.length) = in_ :=
            huniqn ⟨j.val - lp.length, hj_n⟩ hsub
          have hval : j.val - lp.length = in_.val := congrArg Fin.val heq
          exact Fin.ext (by dsimp; omega)

/-- Cube-and-Conquer UNSAT transfer: if every terminal leaf formula `φ.withCube L` of a complete
    binary decision tree `T` is unsatisfiable, then `φ` is unsatisfiable. -/
theorem unsat_of_cubeTree {n : ℕ} (φ : CNF n) (T : CubeTree n)
    (hleaves : ∀ L ∈ T.leaves, ¬ CNF.Satisfiable (φ.withCube L)) :
    ¬ CNF.Satisfiable φ := by
  rintro ⟨τ, hsat⟩
  rcases cubeTree_exists_unique_leaf T τ with ⟨i, hcube, _⟩
  apply hleaves (T.leaves.get i) (List.get_mem _ _)
  refine ⟨τ, ?_⟩
  intro c hc
  rw [CNF.withCube, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hsat c hc
  · rw [List.mem_map] at hc
    rcases hc with ⟨l, hl, rfl⟩
    simp [Clause.eval, hcube l hl]

/-! ### RUP (Reverse Unit Propagation) refutation soundness -/

private theorem eval_lit_neg {n : ℕ} (τ : Fin n → Bool) (l : Lit n) :
    Lit.eval τ l.neg = !(Lit.eval τ l) := by
  cases l with
  | mk v p => cases p <;> simp [Lit.neg, Lit.eval]

private theorem not_unitPropConflict_of_sat {n : ℕ} {φ : CNF n} {τ : Fin n → Bool}
    (hsat : CNF.Satisfies τ φ) {units : List (Lit n)}
    (hunits : ∀ l ∈ units, Lit.eval τ l = true)
    (hconf : UnitPropConflict φ units) : False := by
  induction hconf with
  | conflict hd hfalse =>
    have hcl := hsat _ hd
    rw [Clause.eval, List.any_eq_true] at hcl
    rcases hcl with ⟨l, hl, hlt⟩
    have hneg := hunits l.neg (hfalse l hl)
    rw [eval_lit_neg, hlt] at hneg
    simp at hneg
  | propagate hd hu hrest _ ih =>
    have hcl := hsat _ hd
    rw [Clause.eval, List.any_eq_true] at hcl
    rcases hcl with ⟨l, hl, hlt⟩
    rcases hrest l hl with rfl | hneg_mem
    · apply ih
      intro u' hu'
      simp only [List.mem_cons] at hu'
      rcases hu' with rfl | hu'
      · exact hlt
      · exact hunits u' hu'
    · have hneg := hunits l.neg hneg_mem
      rw [eval_lit_neg, hlt] at hneg
      simp at hneg

/-- Every RUP clause of `φ` is logically entailed by `φ`. -/
theorem eval_of_isRupClause {n : ℕ} {φ : CNF n} {c : Clause n} {τ : Fin n → Bool}
    (hsat : CNF.Satisfies τ φ) (hrup : IsRupClause φ c) :
    Clause.eval τ c = true := by
  cases h : Clause.eval τ c with
  | true => rfl
  | false =>
    exfalso
    apply not_unitPropConflict_of_sat hsat _ hrup
    intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨l0, hl0, rfl⟩
    have hfalse : Lit.eval τ l0 = false := by
      cases hval : Lit.eval τ l0
      · rfl
      · exfalso
        have htrue : Clause.eval τ c = true :=
          List.any_eq_true.mpr ⟨l0, hl0, hval⟩
        rw [htrue] at h
        cases h
    rw [eval_lit_neg, hfalse]
    rfl

/-- Soundness of RUP refutations: if `φ` admits a valid RUP refutation, then `φ` is unsatisfiable. -/
theorem rupRefutation_sound {n : ℕ} {φ : CNF n} {π : List (Clause n)}
    (h : ValidRupRefutation φ π) : ¬ CNF.Satisfiable φ := by
  rintro ⟨τ, hsat⟩
  induction h with
  | empty hempty =>
    have hfalse := hsat [] hempty
    simp [Clause.eval] at hfalse
  | step hrup _ ih =>
    have hc := eval_of_isRupClause hsat hrup
    apply ih
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hc
    · exact hsat d hd

/-- Combined Cube-and-Conquer + RUP UNSAT theorem: if `T` is a complete binary decision tree and
    every terminal leaf formula `φ.withCube L` admits a valid RUP refutation, then `φ` is
    unsatisfiable. -/
theorem unsat_of_cubeTree_rupRefuted {n : ℕ} (φ : CNF n) (T : CubeTree n)
    (hleaves : ∀ L ∈ T.leaves, ∃ π : List (Clause n), ValidRupRefutation (φ.withCube L) π) :
    ¬ CNF.Satisfiable φ :=
  unsat_of_cubeTree φ T (fun L hL =>
    let ⟨_, hπ⟩ := hleaves L hL
    rupRefutation_sound hπ)

/-! ### Non-vacuity witness: explicit 29-step RUP refutation of `Φ_{729} ∧ X_{365}` -/

private theorem isRup_neg_pos_of_lt28 {ψ : CNF 729}
    (hsub : ∀ c ∈ (phiCNF 729).withCube [centerLit729], c ∈ ψ)
    {a : ℕ} (ha : a < 28) :
    IsRupClause ψ [⟨⟨a, by omega⟩, false⟩] := by
  have ha729 : a < 729 := by omega
  have hsym_mem : [⟨⟨a, ha729⟩, false⟩, ⟨⟨728 - a, by omega⟩, true⟩] ∈ ψ := by
    apply hsub
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    rw [symClauses, List.mem_flatMap]
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    have h1 : a < 729 := ha729
    have h2 : 728 - a < 729 := by omega
    simp [h1, h2]
  have hcenter_mem : [centerLit729] ∈ ψ :=
    hsub [centerLit729] (List.mem_append_right _ (by simp))
  have hred_mem :
      [⟨⟨a, ha729⟩, false⟩, ⟨⟨364, by omega⟩, false⟩, ⟨⟨728 - a, by omega⟩, false⟩] ∈ ψ := by
    apply hsub
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    have hd : 1 ≤ 364 - a := by omega
    have h2 : a + 2 * (364 - a) < 729 := by omega
    have hc := mem_redAP3Clauses_of_bounds (n := 729) (a := a) (d := 364 - a) hd h2
    have heq1 : (⟨a + (364 - a), by omega⟩ : Fin 729) = ⟨364, by omega⟩ := Fin.ext (by dsimp; omega)
    have heq2 : (⟨a + 2 * (364 - a), h2⟩ : Fin 729) = ⟨728 - a, by omega⟩ := Fin.ext (by dsimp; omega)
    simpa [heq1, heq2] using hc
  unfold IsRupClause
  have hneg : ([⟨⟨a, ha729⟩, false⟩] : Clause 729).map Lit.neg = [⟨⟨a, ha729⟩, true⟩] := rfl
  rw [hneg]
  refine UnitPropConflict.propagate hcenter_mem List.mem_cons_self ?_ ?_
  · intro l hl
    simp only [List.mem_singleton] at hl
    exact Or.inl hl
  · refine UnitPropConflict.propagate (u := ⟨⟨728 - a, by omega⟩, true⟩) hsym_mem (by simp) ?_ ?_
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · right; simp [Lit.neg]
      · left; rfl
    · refine UnitPropConflict.conflict hred_mem ?_
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [Lit.neg]
      · simp [Lit.neg, centerLit729]
      · simp [Lit.neg]

private theorem unitProp_blue28_conflict {ψ : CNF 729}
    (hblue_mem : blueAP28Clause 729 0 1 ∈ ψ) :
    ∀ (k : ℕ) (hk : k ≤ 28) (units : List (Lit 729)),
      (∀ (j : ℕ) (hj : j < 28), j ≥ k → (⟨⟨j, by omega⟩, false⟩ : Lit 729) ∈ units) →
      (∀ (j : ℕ) (hj : j < k), [⟨⟨j, by omega⟩, false⟩] ∈ ψ) →
      UnitPropConflict ψ units
  | 0, _, units, hdone, _ => by
    refine UnitPropConflict.conflict hblue_mem ?_
    intro l hl
    rw [blueAP28Clause, List.mem_flatMap] at hl
    rcases hl with ⟨j, hj, hl⟩
    rw [List.mem_range] at hj
    have hlt : 0 + j * 1 < 729 := by omega
    simp only [hlt, ↓reduceDIte, List.mem_singleton] at hl
    subst hl
    have heq : (⟨⟨0 + j * 1, hlt⟩, true⟩ : Lit 729).neg = ⟨⟨j, by omega⟩, false⟩ := by
      simp [Lit.neg]
    rw [heq]
    exact hdone j hj (Nat.zero_le j)
  | k + 1, hk, units, hdone, hcl => by
    have hu_mem : [⟨⟨k, by omega⟩, false⟩] ∈ ψ := hcl k (Nat.lt_succ_self k)
    refine UnitPropConflict.propagate hu_mem List.mem_cons_self ?_ ?_
    · intro l hl
      simp only [List.mem_singleton] at hl
      exact Or.inl hl
    · refine unitProp_blue28_conflict hblue_mem k (by omega) _ ?_ ?_
      · intro j hj hjk
        by_cases hjeq : j = k
        · subst hjeq; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hdone j hj (by omega))
      · intro j hj
        exact hcl j (by omega)

private theorem build_center_rup :
    ∀ (rem : ℕ) (hrem : rem ≤ 28) (ψ : CNF 729),
      (∀ c ∈ (phiCNF 729).withCube [centerLit729], c ∈ ψ) →
      (∀ (j : ℕ) (hj : j < 28 - rem), [⟨⟨j, by omega⟩, false⟩] ∈ ψ) →
      ∃ π : List (Clause 729), ValidRupRefutation ψ π
  | 0, _, ψ, hsub, hall => by
    have hblue_mem : blueAP28Clause 729 0 1 ∈ ψ := by
      apply hsub
      apply List.mem_append_left
      apply List.mem_append_right
      exact mem_blueAP28Clauses_of_bounds (n := 729) (a := 0) (d := 1) (by omega) (by omega)
    have hrup_empty : IsRupClause ψ [] := by
      unfold IsRupClause
      simpa using unitProp_blue28_conflict hblue_mem 28 (le_refl 28) []
        (fun j hj hge => by omega) (fun j hj => hall j (by omega))
    exact ⟨[[]], ValidRupRefutation.step hrup_empty (ValidRupRefutation.empty List.mem_cons_self)⟩
  | rem + 1, hrem, ψ, hsub, hall => by
    set m := 28 - (rem + 1)
    have hm_lt : m < 28 := by omega
    have hrup_m : IsRupClause ψ [⟨⟨m, by omega⟩, false⟩] :=
      isRup_neg_pos_of_lt28 hsub hm_lt
    have hsub' : ∀ c ∈ (phiCNF 729).withCube [centerLit729],
        c ∈ ([⟨⟨m, by omega⟩, false⟩] :: ψ) :=
      fun c hc => List.mem_cons_of_mem _ (hsub c hc)
    have hall' : ∀ (j : ℕ) (hj : j < 28 - rem),
        [⟨⟨j, by omega⟩, false⟩] ∈ ([⟨⟨m, by omega⟩, false⟩] :: ψ) := by
      intro j hj
      by_cases hjm : j = m
      · subst hjm; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hall j (by omega))
    rcases build_center_rup rem (by omega) ([⟨⟨m, by omega⟩, false⟩] :: ψ) hsub' hall' with
      ⟨π, hπ⟩
    exact ⟨[⟨⟨m, by omega⟩, false⟩] :: π, ValidRupRefutation.step hrup_m hπ⟩

/-- Non-vacuity witness: `(phiCNF 729).withCube [centerLit729]` admits a genuine `ValidRupRefutation`
    (deriving the 28 unit clauses `¬ X_1, ..., ¬ X_28` and then the empty clause by RUP). -/
theorem exists_rupRefutation_center729 :
    ∃ π : List (Clause 729), ValidRupRefutation ((phiCNF 729).withCube [centerLit729]) π :=
  build_center_rup 28 (le_refl 28) _ (fun _ h => h) (fun _ hj => absurd hj (by omega))

/-! ### Section 4.2(a) & Table 3 arithmetic counts for `mirror-744.cnf` -/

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
  decide

end PalindromicVDW
