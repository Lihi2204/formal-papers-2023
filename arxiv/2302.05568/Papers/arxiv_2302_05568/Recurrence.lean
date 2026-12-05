module

/- Source paper attribution (adapted work):
   Adapted from: David J. Santana and Luis Rincón, "Ruin probabilities as recurrence sequences
   in a discrete-time risk process", arXiv:2302.05568 (v1), https://arxiv.org/abs/2302.05568v1.
   Copyright (c) 2023 David J. Santana and Luis Rincón, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2302_05568.GerberDickson

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bounded-Support Linear Recurrences and Initial Triangular System

This module develops the finite-order linear recurrence formulation of ultimate ruin probabilities
for bounded-support discrete claim distributions `μ` supported on `{0, ..., m}` (`m ≥ 2`),
covering Sections 2 and 3.2 of `arXiv:2302.05568v1`:

1. **Recurrence coefficients `α_k` (Eq. `\label{alphas-definition}`)**:
   `ruinRecCoeff μ 0 = (1 - f(1)) / f(0)` and `ruinRecCoeff μ k = -f(k + 1) / f(0)` for `k ≥ 1`,
   along with `α_0 > 1`, `α_k ≤ 0` (`1 ≤ k < m`), `α_{m-1} < 0`, `∑_{k=0}^{m-1} α_k = 1`, and the
   exact telescoping identities connecting `α_k` to `β_k = F̄(k) / f(0)`.
2. **Initial `m × m` lower-triangular Toeplitz system
   (`\label{Matrix-system-for-first-values-of-psi}`)**:
   `ruinInitMatrix μ m` has determinant `f(0)^m ≠ 0` under `μ_Y < 1` and uniquely determines
   `(ψ(1), ..., ψ(m))` from `ψ(0) = μ_Y`.
3. **Homogeneous linear recurrences**:
   - Order-`m` recurrence `ruinLinearRecurrence μ m` (`\label{Recursive-relation-4}`), satisfied
     by `u ↦ ψ(u + 1)`.
   - Reduced order-`(m - 1)` recurrence `ruinAltLinearRecurrence μ m` (Section 3.2), also satisfied
     by `u ↦ ψ(u + 1)`.

## Main declarations

* `Papers.arxiv_2302_05568.ruinRecCoeff`, `Papers.arxiv_2302_05568.ruinRecCoeff_zero_gt_one`,
  `Papers.arxiv_2302_05568.ruinRecCoeff_nonpos_of_pos`,
  `Papers.arxiv_2302_05568.ruinRecCoeff_last_neg`,
  `Papers.arxiv_2302_05568.sum_ruinRecCoeff_eq_one`
* `Papers.arxiv_2302_05568.ruinInitMatrix`, `Papers.arxiv_2302_05568.ruinInitRhs`,
  `Papers.arxiv_2302_05568.det_ruinInitMatrix`, `Papers.arxiv_2302_05568.isUnit_det_ruinInitMatrix`,
  `Papers.arxiv_2302_05568.ruinInitMatrix_mulVec_ruinProb`,
  `Papers.arxiv_2302_05568.ruinProb_init_eq_inv_mulVec`
* `Papers.arxiv_2302_05568.ruinLinearRecurrence`, `Papers.arxiv_2302_05568.ruinAltLinearRecurrence`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_rec_eq`,
  `Papers.arxiv_2302_05568.isSolution_ruinLinearRecurrence`,
  `Papers.arxiv_2302_05568.gerberDicksonRuinProb_altRec_eq`,
  `Papers.arxiv_2302_05568.isSolution_ruinAltLinearRecurrence`

## Source correspondence

* `Articulo-6.tex` (`arXiv:2302.05568v1`):
  - Section 2 (`\label{Recursive-relation-1}`, `\label{Recursive-relation-2}`,
    `\label{System-for-first-values-of-psi}`, `\label{Matrix-system-for-first-values-of-psi}`,
    `\label{alphas-definition}`, `\label{Recursive-relation-3}`, `\label{Recursive-relation-4}`):
    `ruinRecCoeff`, `ruinInitMatrix`, `ruinInitRhs`, `det_ruinInitMatrix`,
    `ruinInitMatrix_mulVec_ruinProb`, `ruinLinearRecurrence`,
    `gerberDicksonRuinProb_rec_eq`, `isSolution_ruinLinearRecurrence`.
  - Section 3.2 (reduced recurrence of order `m - 1`): `ruinAltLinearRecurrence`,
    `gerberDicksonRuinProb_altRec_eq`, `isSolution_ruinAltLinearRecurrence`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2302_05568

section BoundedSupportRecurrences

/-- Order-`m` linear recurrence coefficients (Eq. `\label{alphas-definition}`):
`α_0 = (1 - f(1)) / f(0)` and `α_k = -f(k + 1) / f(0)` for `k ≥ 1`. -/
noncomputable def ruinRecCoeff (μ : Measure ℕ) (k : ℕ) : ℝ :=
  if k = 0 then (1 - claimPmf μ 1) / claimPmf μ 0
  else -claimPmf μ (k + 1) / claimPmf μ 0

/-- Definitional unfolding of `ruinRecCoeff`. -/
theorem ruinRecCoeff_def (μ : Measure ℕ) (k : ℕ) :
    ruinRecCoeff μ k =
      if k = 0 then (1 - claimPmf μ 1) / claimPmf μ 0
      else -claimPmf μ (k + 1) / claimPmf μ 0 :=
  rfl

@[simp, grind =]
theorem ruinRecCoeff_zero (μ : Measure ℕ) :
    ruinRecCoeff μ 0 = (1 - claimPmf μ 1) / claimPmf μ 0 :=
  rfl

@[simp, grind =]
theorem ruinRecCoeff_succ (μ : Measure ℕ) (k : ℕ) :
    ruinRecCoeff μ (k + 1) = -claimPmf μ (k + 2) / claimPmf μ 0 :=
  rfl

/-- `α_0 > 1` when `m ≥ 2`, `μ (Ioi m) = 0`, `f(m) > 0`, and `μ_Y < 1`. -/
theorem ruinRecCoeff_zero_gt_one {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    1 < ruinRecCoeff μ 0 := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  rw [ruinRecCoeff_zero, one_lt_div hf0]
  have hsum := sum_claimPmf_range_succ_eq_one hsupp
  have hsub : ({0, 1, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle : ∑ k ∈ ({0, 1, m} : Finset ℕ), claimPmf μ k ≤
      ∑ k ∈ Finset.range (m + 1), claimPmf μ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ claimPmf_nonneg μ k)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 1 ≠ m), hsum] at hle
  linarith

/-- `α_k ≤ 0` for all `k ≥ 1`. -/
theorem ruinRecCoeff_nonpos_of_pos {μ : Measure ℕ} {k : ℕ} (hk : 1 ≤ k) :
    ruinRecCoeff μ k ≤ 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [ruinRecCoeff_succ, neg_div, neg_nonpos]
  exact div_nonneg (claimPmf_nonneg μ _) (claimPmf_nonneg μ 0)

/-- `α_{m-1} < 0` when `m ≥ 2`, `f(m) > 0`, and `μ_Y < 1`. -/
theorem ruinRecCoeff_last_neg {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hfm : 0 < claimPmf μ m)
    (hmean : claimMean μ < 1) :
    ruinRecCoeff μ (m - 1) < 0 := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  have hm1 : m - 1 ≠ 0 := by omega
  rw [ruinRecCoeff_def, ite_eq_right hm1, show m - 1 + 1 = m by omega, neg_div, neg_lt_zero]
  exact div_pos hfm hf0

/-- The recurrence coefficients satisfy `∑_{k=0}^{m-1} α_k = 1` (Section 2). -/
theorem sum_ruinRecCoeff_eq_one {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) :
    ∑ k ∈ Finset.range m, ruinRecCoeff μ k = 1 := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  have hsum := sum_claimPmf_range_succ_eq_one hsupp
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [ruinRecCoeff_zero, ruinRecCoeff_succ, neg_div, Finset.sum_neg_distrib,
    ← Finset.sum_div]
  have hsplit : ∑ k ∈ Finset.range (m' + 2), claimPmf μ k =
      claimPmf μ 0 + claimPmf μ 1 + ∑ k ∈ Finset.range m', claimPmf μ (k + 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    ring
  rw [hsplit] at hsum
  field_simp [hf0.ne']
  linarith

/-- Relation between `α_0` and `β_1 = F̄(1) / f(0)` for the factorization `(y - 1) q(y) = p(y)`. -/
theorem ruinRecCoeff_zero_eq_one_add_tail {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hf0 : claimPmf μ 0 ≠ 0) :
    ruinRecCoeff μ 0 = 1 + claimTail μ 1 / claimPmf μ 0 := by
  have hF1 : claimTail μ 1 = 1 - claimPmf μ 0 - claimPmf μ 1 := by
    rw [claimTail_eq_one_sub_claimCdf, claimCdf_eq_sum_claimPmf, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    ring
  rw [ruinRecCoeff_zero, hF1]
  field_simp [hf0]
  ring

/-- Difference relation `α_k = β_{k+1} - β_k` for `k ≥ 1` where `β_k = F̄(k) / f(0)`. -/
theorem ruinRecCoeff_eq_sub_tail {μ : Measure ℕ} [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) :
    ruinRecCoeff μ k = claimTail μ (k + 1) / claimPmf μ 0 - claimTail μ k / claimPmf μ 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [ruinRecCoeff_succ, ← sub_div, ← claimTail_sub_claimTail_succ (k' + 1)]
  ring

/-- Endpoint relation `α_{m-1} = -β_{m-1}` when `μ` is supported on `{0, ..., m}`. -/
theorem ruinRecCoeff_last_eq_neg_tail {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) :
    ruinRecCoeff μ (m - 1) = -(claimTail μ (m - 1) / claimPmf μ 0) := by
  have h := ruinRecCoeff_eq_sub_tail (μ := μ) (k := m - 1) (by omega)
  have h0 : claimTail μ (m - 1 + 1) = 0 := claimTail_eq_zero_of_ge hsupp (by omega)
  rw [h, h0, zero_div, zero_sub]

/-- Lower-triangular `m × m` Toeplitz matrix in Eq. `\label{Matrix-system-for-first-values-of-psi}`
determining `(ψ(1), ..., ψ(m))` from `ψ(0) = μ_Y`. -/
noncomputable def ruinInitMatrix (μ : Measure ℕ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then claimPmf μ 0
    else if i.1 = j.1 + 1 then claimPmf μ 1 - 1
    else if j.1 + 1 < i.1 then claimPmf μ (i.1 - j.1)
    else 0

/-- Definitional unfolding of `ruinInitMatrix`. -/
theorem ruinInitMatrix_def (μ : Measure ℕ) (m : ℕ) (i j : Fin m) :
    ruinInitMatrix μ m i j =
      if i.1 = j.1 then claimPmf μ 0
      else if i.1 = j.1 + 1 then claimPmf μ 1 - 1
      else if j.1 + 1 < i.1 then claimPmf μ (i.1 - j.1)
      else 0 :=
  rfl

/-- Right-hand side vector of the initial `m × m` system
Eq. `\label{Matrix-system-for-first-values-of-psi}`. -/
noncomputable def ruinInitRhs (μ : Measure ℕ) (m : ℕ) : Fin m → ℝ :=
  fun i ↦ if i.1 = 0 then claimMean μ - claimTail μ 0 else -claimTail μ i.1

/-- Definitional unfolding of `ruinInitRhs`. -/
theorem ruinInitRhs_def (μ : Measure ℕ) (m : ℕ) (i : Fin m) :
    ruinInitRhs μ m i = if i.1 = 0 then claimMean μ - claimTail μ 0 else -claimTail μ i.1 :=
  rfl

/-- `ruinInitMatrix μ m` is lower triangular. -/
theorem ruinInitMatrix_lowerTriangular (μ : Measure ℕ) (m : ℕ) :
    (ruinInitMatrix μ m).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.ofDual_lt_ofDual.mpr hij
  have hval : i.1 < j.1 := hlt
  rw [ruinInitMatrix_def, ite_eq_right (Nat.ne_of_lt hval), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- The determinant of `ruinInitMatrix μ m` is `(f(0))^m` (Section 2). -/
theorem det_ruinInitMatrix (μ : Measure ℕ) (m : ℕ) :
    (ruinInitMatrix μ m).det = claimPmf μ 0 ^ m := by
  rw [Matrix.det_of_isLowerTriangular _ (ruinInitMatrix_lowerTriangular μ m)]
  simp [ruinInitMatrix_def]

/-- Under the net profit condition `μ_Y < 1`, `ruinInitMatrix μ m` has strictly positive
determinant and is therefore invertible. -/
theorem isUnit_det_ruinInitMatrix {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) (m : ℕ) :
    IsUnit (ruinInitMatrix μ m).det := by
  rw [det_ruinInitMatrix]
  exact isUnit_iff_ne_zero.mpr
    (pow_ne_zero m (claimPmf_zero_pos_of_claimMean_lt_one hint hmean).ne')

/-- The initial ruin probabilities `(ψ(1), ..., ψ(m))` satisfy the `m × m` triangular linear system
Eq. `\label{Matrix-system-for-first-values-of-psi}`. -/
theorem ruinInitMatrix_mulVec_canonRuinProb {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hmean : claimMean μ < 1) (m : ℕ) :
    (ruinInitMatrix μ m).mulVec (fun i : Fin m ↦ canonRuinProb μ (i.1 + 1)) =
      ruinInitRhs μ m := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ruinInitRhs_def]
  have hfirst := canonRuinProb_firstStep μ i.1
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [ite_eq_left hi0]
    rw [Finset.sum_eq_single i]
    · simp only [ruinInitMatrix_def, ite_true, hi0, zero_add]
      rw [hi0, canonRuinProb_zero_eq_claimMean hint hmean, Finset.range_one,
        Finset.sum_singleton] at hfirst
      linarith
    · intro j _ hji
      have hlt : i.1 < j.1 := by omega
      rw [ruinInitMatrix_def, ite_eq_right (Nat.ne_of_lt hlt), ite_eq_right (by omega),
        ite_eq_right (by omega), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hipos.ne']
    have hsum_eq :
        ∑ j : Fin m, ruinInitMatrix μ m i j * canonRuinProb μ (j.1 + 1) =
          (∑ k ∈ Finset.range (i.1 + 1), canonRuinProb μ (i.1 + 1 - k) * claimPmf μ k) -
            canonRuinProb μ i.1 := by
      let jpred : Fin m := ⟨i.1 - 1, by omega⟩
      have hterm : ∀ j : Fin m,
          ruinInitMatrix μ m i j * canonRuinProb μ (j.1 + 1) =
            (if j.1 ≤ i.1 then claimPmf μ (i.1 - j.1) * canonRuinProb μ (j.1 + 1) else 0) -
              (if j = jpred then canonRuinProb μ i.1 else 0) := by
        intro j
        by_cases h1 : i.1 = j.1
        · have hjne : j ≠ jpred := fun h ↦ by
            have := congrArg Fin.val h
            dsimp [jpred] at this
            omega
          simp [ruinInitMatrix_def, h1, hjne]
        · by_cases h2 : i.1 = j.1 + 1
          · have hjeq : j = jpred := Fin.ext (by dsimp [jpred]; omega)
            have hle : j.1 ≤ i.1 := by omega
            have hsub : i.1 - j.1 = 1 := by omega
            simp only [ruinInitMatrix_def, ite_eq_right h1, ite_eq_left h2, ite_eq_left hle,
              hsub, ite_eq_left hjeq]
            have hsucc : j.1 + 1 = i.1 := h2.symm
            rw [hsucc]
            ring
          · have hjne : j ≠ jpred := fun h ↦ by
              have := congrArg Fin.val h
              dsimp [jpred] at this
              omega
            by_cases h3 : j.1 + 1 < i.1
            · have hle : j.1 ≤ i.1 := by omega
              simp [ruinInitMatrix_def, h1, h2, h3, hle, hjne]
            · have hnotle : ¬ j.1 ≤ i.1 := by omega
              simp [ruinInitMatrix_def, h1, h2, h3, hnotle, hjne]
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun j ↦ i.1 - j.1) (fun k ↦ ⟨i.1 - k, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
          omega
        · intro k hk
          simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Fin.ext (by simp only; omega)
        · intro k hk
          simp only [Finset.mem_range] at hk
          dsimp only
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [mul_comm, show i.1 + 1 - (i.1 - j.1) = j.1 + 1 by omega]
      · simp
    rw [hsum_eq]
    linarith

/-- The initial ruin probabilities `(ψ(1), ..., ψ(m))` are uniquely determined by the linear system
Eq. `\label{Matrix-system-for-first-values-of-psi}`. -/
theorem ruinInitMatrix_mulVec_ruinProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) (m : ℕ) :
    (ruinInitMatrix μ m).mulVec (fun i : Fin m ↦ gerberDicksonRuinProb P (i.1 + 1) Y) =
      ruinInitRhs μ m := by
  simp_rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact ruinInitMatrix_mulVec_canonRuinProb hint hmean m

/-- Uniqueness of the initial ruin vector `(ψ(1), ..., ψ(m))` as the inverse-matrix product. -/
theorem ruinProb_init_eq_inv_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hmean : claimMean μ < 1) (m : ℕ) :
    (fun i : Fin m ↦ gerberDicksonRuinProb P (i.1 + 1) Y) =
      (ruinInitMatrix μ m)⁻¹.mulVec (ruinInitRhs μ m) := by
  rw [← ruinInitMatrix_mulVec_ruinProb hY_meas hY_indep hY_law hint hmean m,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_ruinInitMatrix hint hmean m),
    Matrix.one_mulVec]

/-- Order-`m` homogeneous linear recurrence (Eq. `\label{Recursive-relation-4}`) associated with
a bounded-support claim law `μ` on `{0, ..., m}`. -/
noncomputable def ruinLinearRecurrence (μ : Measure ℕ) (m : ℕ) : LinearRecurrence ℝ where
  order := m
  coeffs := fun i ↦ ruinRecCoeff μ (m - 1 - i.1)

/-- Definitional unfolding of `ruinLinearRecurrence`. -/
theorem ruinLinearRecurrence_def (μ : Measure ℕ) (m : ℕ) :
    ruinLinearRecurrence μ m = ⟨m, fun i ↦ ruinRecCoeff μ (m - 1 - i.1)⟩ :=
  rfl

@[simp, grind =]
theorem ruinLinearRecurrence_order (μ : Measure ℕ) (m : ℕ) :
    (ruinLinearRecurrence μ m).order = m :=
  rfl

@[simp, grind =]
theorem ruinLinearRecurrence_coeffs (μ : Measure ℕ) (m : ℕ) (i : Fin m) :
    (ruinLinearRecurrence μ m).coeffs i = ruinRecCoeff μ (m - 1 - i.1) :=
  rfl

/-- Alternative order-`(m - 1)` homogeneous linear recurrence from Section 3.2, derived from
Eq. `\label{Recursive-equation-2}`. -/
noncomputable def ruinAltLinearRecurrence (μ : Measure ℕ) (m : ℕ) : LinearRecurrence ℝ where
  order := m - 1
  coeffs := fun i ↦ claimTail μ (m - 1 - i.1) / claimPmf μ 0

/-- Definitional unfolding of `ruinAltLinearRecurrence`. -/
theorem ruinAltLinearRecurrence_def (μ : Measure ℕ) (m : ℕ) :
    ruinAltLinearRecurrence μ m = ⟨m - 1, fun i ↦ claimTail μ (m - 1 - i.1) / claimPmf μ 0⟩ :=
  rfl

@[simp, grind =]
theorem ruinAltLinearRecurrence_order (μ : Measure ℕ) (m : ℕ) :
    (ruinAltLinearRecurrence μ m).order = m - 1 :=
  rfl

@[simp, grind =]
theorem ruinAltLinearRecurrence_coeffs (μ : Measure ℕ) (m : ℕ) (i : Fin (m - 1)) :
    (ruinAltLinearRecurrence μ m).coeffs i = claimTail μ (m - 1 - i.1) / claimPmf μ 0 :=
  rfl

/-- Bounded-support simplified first-step relation (Eq. `\label{Recursive-relation-1}`):
for `u ≥ m`, `ψ(u) = ∑_{k=0}^m ψ(u + 1 - k) f(k)`. -/
theorem canonRuinProb_eq_sum_bounded {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hsupp : μ (Set.Ioi m) = 0) {u : ℕ} (hu : m ≤ u) :
    canonRuinProb μ u =
      ∑ k ∈ Finset.range (m + 1), canonRuinProb μ (u + 1 - k) * claimPmf μ k := by
  have hfirst := canonRuinProb_firstStep μ u
  rw [claimTail_eq_zero_of_ge hsupp hu, add_zero] at hfirst
  rw [hfirst]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [claimPmf_eq_zero_of_gt hsupp (Nat.lt_of_succ_le hnot), mul_zero]

/-- Explicit order-`m` recurrence relation (Eqs. `\label{Recursive-relation-2}` and
`\label{Recursive-relation-3}`): for `u ≥ m`, `ψ(u + 1) = ∑_{k=0}^{m-1} α_k ψ(u - k)`. -/
theorem canonRuinProb_rec_of_ge {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) {u : ℕ} (hu : m ≤ u) :
    canonRuinProb μ (u + 1) =
      ∑ k ∈ Finset.range m, ruinRecCoeff μ k * canonRuinProb μ (u - k) := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  have h1 := canonRuinProb_eq_sum_bounded hsupp hu
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ'] at h1
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at h1
  rw [Finset.sum_range_succ' (f := fun k ↦ canonRuinProb μ (u - k) * claimPmf μ (k + 1))] at h1
  simp only [Nat.sub_zero] at h1
  rw [Finset.sum_range_succ']
  simp only [ruinRecCoeff_zero, ruinRecCoeff_succ, Nat.sub_zero, neg_div, neg_mul,
    Finset.sum_neg_distrib]
  have hshift :
      ∑ k ∈ Finset.range m', claimPmf μ (k + 2) / claimPmf μ 0 * canonRuinProb μ (u - (k + 1)) =
        (∑ k ∈ Finset.range m', canonRuinProb μ (u - (k + 1)) * claimPmf μ (k + 2)) /
          claimPmf μ 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hshift]
  field_simp [hf0.ne']
  linarith

/-- Shifted order-`m` recurrence (Eq. `\label{Recursive-relation-4}`):
`ψ(u + m + 1) = ∑_{k=0}^{m-1} α_k ψ(u + m - k)` for all `u ≥ 0`. -/
theorem canonRuinProb_rec_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) (u : ℕ) :
    canonRuinProb μ (u + m + 1) =
      ∑ k ∈ Finset.range m, ruinRecCoeff μ k * canonRuinProb μ (u + m - k) :=
  canonRuinProb_rec_of_ge hm hsupp hmean (Nat.le_add_left m u)

/-- Shifted order-`m` recurrence (Eq. `\label{Recursive-relation-4}`) for any i.i.d. process. -/
theorem gerberDicksonRuinProb_rec_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) (u : ℕ) :
    gerberDicksonRuinProb P (u + m + 1) Y =
      ∑ k ∈ Finset.range m, ruinRecCoeff μ k * gerberDicksonRuinProb P (u + m - k) Y := by
  simp_rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_rec_eq hm hsupp hmean u

/-- The shifted ruin sequence `u ↦ canonRuinProb μ (u + 1)` is a solution of the Mathlib
`LinearRecurrence` `ruinLinearRecurrence μ m`. -/
theorem isSolution_ruinLinearRecurrence_canon {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) :
    (ruinLinearRecurrence μ m).IsSolution (fun u ↦ canonRuinProb μ (u + 1)) := by
  intro u
  simp only [ruinLinearRecurrence_order, ruinLinearRecurrence_coeffs]
  rw [canonRuinProb_rec_eq hm hsupp hmean u]
  refine Finset.sum_nbij' (fun k ↦ ⟨m - 1 - k, by omega⟩) (fun i ↦ m - 1 - i.1) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro i _; exact Finset.mem_range.mpr (by omega)
  · intro k hk; rw [Finset.mem_range] at hk; dsimp only; omega
  · intro i _; exact Fin.ext (by dsimp only; omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    dsimp only
    rw [show m - 1 - (m - 1 - k) = k by omega, show u + (m - 1 - k) + 1 = u + m - k by omega]

/-- The shifted ruin sequence `u ↦ gerberDicksonRuinProb P (u + 1) Y` is a solution of
`ruinLinearRecurrence μ m` (Theorem `\label{Main-theorem}`, first part). -/
theorem isSolution_ruinLinearRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) :
    (ruinLinearRecurrence μ m).IsSolution (fun u ↦ gerberDicksonRuinProb P (u + 1) Y) := by
  have hfun : (fun u ↦ gerberDicksonRuinProb P (u + 1) Y) = fun u ↦ canonRuinProb μ (u + 1) :=
    funext fun u ↦ gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law (u + 1)
  rw [hfun]
  exact isSolution_ruinLinearRecurrence_canon hm hsupp hmean

/-- Alternative order-`(m - 1)` recurrence (Section 3.2):
`ψ(u + m) = ∑_{k=1}^{m-1} (F̄(k) / f(0)) ψ(u + m - k)` for all `u ≥ 0`. -/
theorem canonRuinProb_altRec_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) (u : ℕ) :
    canonRuinProb μ (u + m) =
      ∑ k ∈ Finset.Icc 1 (m - 1), (claimTail μ k / claimPmf μ 0) * canonRuinProb μ (u + m - k) := by
  have hint := integrable_natCast_of_support_le hsupp
  have hf0 : 0 < claimPmf μ 0 := claimPmf_zero_pos_of_claimMean_lt_one hint hmean
  have h2 := canonRuinProb_secondRec hint hmean (u + m)
  have htsum0 : ∑' k : ℕ, claimTail μ (u + m + k) = 0 := by
    rw [tsum_congr fun k ↦ claimTail_eq_zero_of_ge hsupp (by omega), tsum_zero]
  rw [htsum0, add_zero] at h2
  have htrunc :
      ∑ k ∈ Finset.range (u + m), canonRuinProb μ (u + m - k) * claimTail μ k =
        ∑ k ∈ Finset.range m, canonRuinProb μ (u + m - k) * claimTail μ k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left m u)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [claimTail_eq_zero_of_ge hsupp hnot, mul_zero]
  rw [htrunc] at h2
  have hsplit :
      ∑ k ∈ Finset.range m, canonRuinProb μ (u + m - k) * claimTail μ k =
        canonRuinProb μ (u + m) * claimTail μ 0 +
          ∑ k ∈ Finset.Icc 1 (m - 1), canonRuinProb μ (u + m - k) * claimTail μ k := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k _; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro k _; rfl
  rw [hsplit, claimTail_zero] at h2
  have hmul : canonRuinProb μ (u + m) * claimPmf μ 0 =
      ∑ k ∈ Finset.Icc 1 (m - 1), canonRuinProb μ (u + m - k) * claimTail μ k := by
    linarith
  have hdiv :
      ∑ k ∈ Finset.Icc 1 (m - 1), (claimTail μ k / claimPmf μ 0) * canonRuinProb μ (u + m - k) =
        (∑ k ∈ Finset.Icc 1 (m - 1), canonRuinProb μ (u + m - k) * claimTail μ k) /
          claimPmf μ 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiv, ← hmul, mul_div_cancel_right₀ _ hf0.ne']

/-- Alternative order-`(m - 1)` recurrence (Section 3.2) for any i.i.d. process. -/
theorem gerberDicksonRuinProb_altRec_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) (u : ℕ) :
    gerberDicksonRuinProb P (u + m) Y =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        (claimTail μ k / claimPmf μ 0) * gerberDicksonRuinProb P (u + m - k) Y := by
  simp_rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
  exact canonRuinProb_altRec_eq hm hsupp hmean u

/-- The shifted ruin sequence `u ↦ canonRuinProb μ (u + 1)` is a solution of the order-`(m - 1)`
alternative recurrence `ruinAltLinearRecurrence μ m` (Section 3.2). -/
theorem isSolution_ruinAltLinearRecurrence_canon {μ : Measure ℕ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) :
    (ruinAltLinearRecurrence μ m).IsSolution (fun u ↦ canonRuinProb μ (u + 1)) := by
  intro u
  simp only [ruinAltLinearRecurrence_order, ruinAltLinearRecurrence_coeffs]
  have heq := canonRuinProb_altRec_eq hm hsupp hmean u
  rw [show u + (m - 1) + 1 = u + m by omega, heq]
  refine Finset.sum_nbij' (fun k ↦ ⟨m - 1 - max k 1, by omega⟩) (fun i ↦ m - 1 - i.1)
    ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro i _; simp only [Finset.mem_Icc]; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; dsimp only; omega
  · intro i _; exact Fin.ext (by simp only; omega)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    dsimp only
    rw [show m - 1 - (m - 1 - max k 1) = k by omega,
      show u + (m - 1 - max k 1) + 1 = u + m - k by omega]

/-- The shifted ruin sequence `u ↦ gerberDicksonRuinProb P (u + 1) Y` is a solution of
`ruinAltLinearRecurrence μ m` (Section 3.2). -/
theorem isSolution_ruinAltLinearRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) {m : ℕ}
    (hm : 2 ≤ m) (hsupp : μ (Set.Ioi m) = 0) (hmean : claimMean μ < 1) :
    (ruinAltLinearRecurrence μ m).IsSolution (fun u ↦ gerberDicksonRuinProb P (u + 1) Y) := by
  have hfun : (fun u ↦ gerberDicksonRuinProb P (u + 1) Y) = fun u ↦ canonRuinProb μ (u + 1) :=
    funext fun u ↦ gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law (u + 1)
  rw [hfun]
  exact isSolution_ruinAltLinearRecurrence_canon hm hsupp hmean

end BoundedSupportRecurrences

end Papers.arxiv_2302_05568
