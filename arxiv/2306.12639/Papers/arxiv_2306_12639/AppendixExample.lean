module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassidy K. Buhler, Hande Y. Benson,
   "Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
   Sparsification", arXiv:2306.12639 (v1), https://arxiv.org/abs/2306.12639v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12639.CorrelationSparsification
public import Papers.arxiv_2306_12639.NeuralReduction
public import Papers.arxiv_2306_12639.VanderbeiLP

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank Deficiency, Worked Appendix Example, and Numerical Table Consistency

This module formalizes the rank-deficiency theorem, exact Appendix A.2 worked example, source
discrepancy counterexamples, and Section 4 numerical table consistency checks for Buhler and
Benson, *"Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
Sparsification"* (`arXiv:2306.12639v1`), under standard Lean axioms:

1. **Sample rank deficiency and correlation threshold equivalence** (Section 3):
   `exists_ne_zero_deviationMatrix_mulVec_eq_zero`, `not_posDef_deviationGram_of_card_le`,
   `not_posDef_popCovMatrix_of_card_le`, and `not_posDef_sampleCovMatrix_of_card_le` prove that any
   centered return matrix with at most as many observation periods as assets yields a singular
   covariance matrix (justifying the `500 > 374` test-window design), while
   `abs_covToCorr_le_iff_sq` converts correlation thresholding into an exact rational polynomial
   test.
2. **Exact Appendix worked example and source discrepancies** (Appendix A.2, Section 1,
   Section 2.2):
   exact `5 × 4` price matrix `appendixPriceMatrix`, derived returns `appendixReturnsExact`, exact
   sample covariance `appendixCovExact` with explicit null vector `appendixNullVec`, uniform
   portfolio `madRisk` collapse under `Aᵀ w`, strict correlation ordering across all seven
   exact sorted correlation magnitudes `appendixTau1`..`appendixTau7`, thresholding and partial
   matrix completion at `appendixTau1`..`appendixTau7` (including zeroing to `0 ⪰ 0` at
   `appendixTau7 = 1`), and indefiniteness counterexamples for both the printed `p_{t-1,t}` return
   formula and the rounded two-decimal covariance matrix `appendixCovPrinted`.
3. **Numerical table consistency** (Section 4): exact verification via `matlabLinspace` and
   `table1LambdaGrid` that the union of the nine Table 1 `linspace` segments contains `632`
   distinct `λ` grid points for any `200 < maxLambda` (`table1_lambda_grid_count_eq`), and exact
   consistency of `lpConfusionMatrix` and `lstmConfusionMatrix` counts, reduced matrix sizes, and
   class proportions across Tables 3–6 (`table456_counts_and_proportions`).

## Main declarations

- `exists_ne_zero_deviationMatrix_mulVec_eq_zero`, `not_posDef_deviationGram_of_card_le`,
  `not_posDef_popCovMatrix_of_card_le`, `not_posDef_sampleCovMatrix_of_card_le`,
  `split_window_card_and_rank_deficiency`, `covToCorr_sq`, `abs_covToCorr_le_iff_sq`,
  `corrThresholdMatrix_apply_eq_ite_sq`.
- `appendixPriceMatrix`, `appendixPriceMatrix_pos`, `appendixReturnsExact`,
  `appendixReturnsExact_eq`, `appendixEq1_erratum_separation`,
  `exists_printedEq1_ne_returnsMatrix`, `appendixCovExact`, `appendixCovExact_eq`,
  `posSemidef_appendixCovExact`, `appendixNullVec`, `appendixNullVec_ne_zero`,
  `appendixCovExact_mulVec_nullVec`, `not_posDef_appendixCovExact`,
  `appendixReturnsExact_uniform_madRisk_erratum`, `appendixCovExact_diag_pos`,
  `appendixTau1`..`appendixTau7`, `appendixCovExact_corr_ordering`,
  `not_posSemidef_appendixThresh1`, `appendixPartial1_eq_covExact`, `posDef_appendixThresh2`,
  `posDef_appendixThresh3`, `not_posSemidef_appendixThresh4`, `activeOffDiagCols_and_partial4`,
  `posDef_appendixPartial4`, `activeOffDiagCols_appendixThresh4`, `appendixPartial4_eq_thresh3`,
  `posDef_appendixThresh5`, `posDef_appendixThresh6`, `appendixThresh7_eq_zero`,
  `posSemidef_appendixThresh7`, `appendixCovPrinted`, `isSymm_appendixCovPrinted`,
  `not_posSemidef_appendixCovPrinted`.
- `matlabLinspace`, `table1LambdaGrid`, `table1_lambda_grid_count_eq`,
  `table456_counts_and_proportions`.

## Source correspondence

- `main.tex` (`arXiv:2306.12639v1`):
  - Section 1: Equation (1) (line 227).
  - Section 2.2: `Aᵀ w` MAD term (lines 351, 360).
  - Section 2.3: correlation threshold domain and Equation (7) (line 373).
  - Section 3: 75/25 train/test split and covariance rank-deficiency remark (line 448).
  - Section 4 and Section 5: Table 1 (lines 473–492), Tables 3–6 (lines 545–604), and class
    proportions (line 780).
  - Appendix A.2: worked `5 × 4` price matrix, exact/rounded covariance matrices, thresholding
    sequence `τ₁, …, τ₇`, and partial matrix completion (lines 880–1016).

## Source notes

1. Equation (1) (`main.tex` line 227) prints `p_{t-1,t}` in the numerator instead of `p_{t-1,j}`
   (`appendixEq1_erratum_separation`, `exists_printedEq1_ne_returnsMatrix`).
2. Section 2.2 (`main.tex` lines 351, 360) prints `Aᵀ w` instead of `A w`, collapsing
   to zero on uniform weights for `appendixReturnsExact`
   (`appendixReturnsExact_uniform_madRisk_erratum`).
3. Appendix A.2 (`main.tex` lines 904–910, 990–996) prints a two-decimal rounded
   covariance matrix `appendixCovPrinted` asserted to be positive semidefinite, whereas it is
   indefinite (`not_posSemidef_appendixCovPrinted`).
-/

public section

namespace Papers.arxiv_2306_12639

open Matrix Optimization

/-! ### 1. Rank Deficiency and Correlation Threshold Equivalence -/

section RankDeficiencyAndCorrSq

/-- Whenever the number of observation periods `τ` is at most the number of assets `ι` (with `ι`
nonempty), the centered return deviation matrix `deviationMatrix X` has a nontrivial right kernel
vector `v ≠ 0` with `deviationMatrix X *ᵥ v = 0`. -/
theorem exists_ne_zero_deviationMatrix_mulVec_eq_zero {τ ι : Type*} [Fintype τ] [Fintype ι]
    [Nonempty ι] (X : Matrix τ ι ℝ) (hle : Fintype.card τ ≤ Fintype.card ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ deviationMatrix X *ᵥ v = 0 := by
  classical
  rcases isEmpty_or_nonempty τ with hEmpty | hNonempty
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨Pi.single i₀ (1 : ℝ), ?_, ?_⟩
    · intro hzero
      have h1 := congrFun hzero i₀
      simp at h1
    · ext t
      exact hEmpty.elim t
  · obtain ⟨t₀⟩ := hNonempty
    let L : (ι → ℝ) →ₗ[ℝ] ({t : τ // t ≠ t₀} → ℝ) :=
      { toFun := fun v t ↦ (deviationMatrix X *ᵥ v) t.1
        map_add' := fun u v ↦ by
          ext t
          simp [Matrix.mulVec_add]
        map_smul' := fun c v ↦ by
          ext t
          simp [Matrix.mulVec_smul] }
    have hcard_lt : Fintype.card {t : τ // t ≠ t₀} < Fintype.card ι := by
      have hsub : Fintype.card {t : τ // t ≠ t₀} = (Finset.univ.erase t₀).card :=
        Fintype.card_of_subtype (Finset.univ.erase t₀) fun t ↦ by simp
      rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ] at hsub
      have hpos : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨t₀⟩
      omega
    have hfinrank :
        Module.finrank ℝ ({t : τ // t ≠ t₀} → ℝ) < Module.finrank ℝ (ι → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
      exact hcard_lt
    have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfinrank
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    refine ⟨v, hv_ne, ?_⟩
    have hv_rest : ∀ t : τ, t ≠ t₀ → (deviationMatrix X *ᵥ v) t = 0 := by
      intro t ht
      have hL : L v ⟨t, ht⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hv_mem]
        rfl
      exact hL
    have hsum_zero : ∑ t : τ, (deviationMatrix X *ᵥ v) t = 0 := by
      calc ∑ t : τ, (deviationMatrix X *ᵥ v) t
          = ∑ t : τ, ∑ j : ι, deviationMatrix X t j * v j := rfl
        _ = ∑ j : ι, ∑ t : τ, deviationMatrix X t j * v j := Finset.sum_comm
        _ = ∑ j : ι, (∑ t : τ, deviationMatrix X t j) * v j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ j : ι, 0 * v j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [deviationMatrix_col_sum_eq_zero]
        _ = 0 := by simp
    have ht₀ : (deviationMatrix X *ᵥ v) t₀ = 0 := by
      have hsplit :
          (deviationMatrix X *ᵥ v) t₀ +
              ∑ t ∈ Finset.univ.erase t₀, (deviationMatrix X *ᵥ v) t =
            ∑ t : τ, (deviationMatrix X *ᵥ v) t :=
        Finset.add_sum_erase Finset.univ (fun t ↦ (deviationMatrix X *ᵥ v) t) (Finset.mem_univ t₀)
      have herase : ∑ t ∈ Finset.univ.erase t₀, (deviationMatrix X *ᵥ v) t = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        exact hv_rest t (Finset.ne_of_mem_erase ht)
      linarith
    ext t
    by_cases h : t = t₀
    · subst h; exact ht₀
    · exact hv_rest t h

/-- Whenever `Fintype.card τ ≤ Fintype.card ι` (with `ι` nonempty), the unnormalized Gram
covariance matrix `deviationGram X` cannot be positive definite. -/
theorem not_posDef_deviationGram_of_card_le {τ ι : Type*} [Fintype τ] [Fintype ι]
    [Nonempty ι] (X : Matrix τ ι ℝ) (hle : Fintype.card τ ≤ Fintype.card ι) :
    ¬ (deviationGram X).PosDef := by
  intro hpd
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_ne_zero_deviationMatrix_mulVec_eq_zero X hle
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  have hzero : deviationGram X *ᵥ v = 0 := by
    rw [deviationGram_def, ← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_zero]
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Whenever `Fintype.card τ ≤ Fintype.card ι` (with `ι` nonempty), the population covariance
matrix `popCovMatrix X` cannot be positive definite. -/
theorem not_posDef_popCovMatrix_of_card_le {τ ι : Type*} [Fintype τ] [Fintype ι]
    [Nonempty ι] (X : Matrix τ ι ℝ) (hle : Fintype.card τ ≤ Fintype.card ι) :
    ¬ (popCovMatrix X).PosDef := by
  intro hpd
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_ne_zero_deviationMatrix_mulVec_eq_zero X hle
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  have hzero : popCovMatrix X *ᵥ v = 0 := by
    rw [popCovMatrix_eq_smul_deviationGram, Matrix.smul_mulVec, deviationGram_def,
      ← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_zero, smul_zero]
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Whenever `Fintype.card τ ≤ Fintype.card ι` (with `ι` nonempty), the Bessel-corrected sample
covariance matrix `sampleCovMatrix X` cannot be positive definite. -/
theorem not_posDef_sampleCovMatrix_of_card_le {τ ι : Type*} [Fintype τ] [Fintype ι]
    [Nonempty ι] (X : Matrix τ ι ℝ) (hle : Fintype.card τ ≤ Fintype.card ι) :
    ¬ (sampleCovMatrix X).PosDef := by
  intro hpd
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_ne_zero_deviationMatrix_mulVec_eq_zero X hle
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  have hzero : sampleCovMatrix X *ᵥ v = 0 := by
    rw [sampleCovMatrix_eq_smul_deviationGram, Matrix.smul_mulVec, deviationGram_def,
      ← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_zero, smul_zero]
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Arithmetic consistency of the 1999-day `1499 / 500` train/test split for `374` stocks,
together with rank deficiency whenever at most `374` return periods are observed. -/
theorem split_window_card_and_rank_deficiency :
    (1499 + 500 : ℕ) = 1999 ∧ (374 : ℕ) < 500 ∧ (374 : ℕ) < 1499 ∧
      ∀ {τ : Type*} [Fintype τ], Fintype.card τ ≤ 374 →
        ∀ (X : Matrix τ (Fin 374) ℝ), ¬ (sampleCovMatrix X).PosDef := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hle X ↦ ?_⟩
  exact not_posDef_sampleCovMatrix_of_card_le X (by simpa using hle)

/-- Squared correlation identity `(covToCorr cov i j) ^ 2 = cov i j ^ 2 / (cov i i * cov j j)`
whenever `0 < cov i i` and `0 < cov j j`. -/
theorem covToCorr_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) {i j : ι} (hi : 0 < cov i i) (hj : 0 < cov j j) :
    Matrix.covToCorr cov i j ^ 2 = cov i j ^ 2 / (cov i i * cov j j) := by
  rw [Matrix.covToCorr_apply]
  have hsi : Real.sqrt (cov i i) ^ 2 = cov i i := Real.sq_sqrt hi.le
  have hsj : Real.sqrt (cov j j) ^ 2 = cov j j := Real.sq_sqrt hj.le
  have hsi_ne : Real.sqrt (cov i i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
  have hsj_ne : Real.sqrt (cov j j) ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
  calc ((Real.sqrt (cov i i))⁻¹ * cov i j * (Real.sqrt (cov j j))⁻¹) ^ 2
      = cov i j ^ 2 / (Real.sqrt (cov i i) ^ 2 * Real.sqrt (cov j j) ^ 2) := by
          field_simp [hsi_ne, hsj_ne]
    _ = cov i j ^ 2 / (cov i i * cov j j) := by rw [hsi, hsj]

/-- Polynomial threshold equivalence avoiding square roots: for `0 ≤ tau`, `0 < cov i i`, and
`0 < cov j j`, `-tau ≤ Matrix.covToCorr cov i j ≤ tau` holds if and only if
`cov i j ^ 2 ≤ tau ^ 2 * (cov i i * cov j j)`. -/
theorem abs_covToCorr_le_iff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) {tau : ℝ} (htau : 0 ≤ tau) {i j : ι}
    (hi : 0 < cov i i) (hj : 0 < cov j j) :
    (-tau ≤ Matrix.covToCorr cov i j ∧ Matrix.covToCorr cov i j ≤ tau) ↔
      cov i j ^ 2 ≤ tau ^ 2 * (cov i i * cov j j) := by
  rw [← abs_le, ← sq_le_sq₀ (abs_nonneg _) htau, sq_abs, covToCorr_sq cov hi hj,
    div_le_iff₀ (mul_pos hi hj)]

/-- Entrywise characterization of `corrThresholdMatrix cov tau` via polynomial inequality
`cov i j ^ 2 ≤ tau ^ 2 * (cov i i * cov j j)` when `0 ≤ tau` and `0 < cov i i`, `0 < cov j j`. -/
theorem corrThresholdMatrix_apply_eq_ite_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) {tau : ℝ} (htau : 0 ≤ tau) (i j : ι)
    (hi : 0 < cov i i) (hj : 0 < cov j j) :
    corrThresholdMatrix cov tau i j =
      if cov i j ^ 2 ≤ tau ^ 2 * (cov i i * cov j j) then 0 else cov i j := by
  classical
  rw [corrThresholdMatrix_apply]
  exact ite_congr (propext (abs_covToCorr_le_iff_sq cov htau hi hj)) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma fin4_quad_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (a00 a01 a02 a03 a11 a12 a13 a22 a23 a33 : ℝ) (hM : M.IsSymm)
    (h00 : M 0 0 = a00) (h01 : M 0 1 = a01) (h02 : M 0 2 = a02) (h03 : M 0 3 = a03)
    (h11 : M 1 1 = a11) (h12 : M 1 2 = a12) (h13 : M 1 3 = a13)
    (h22 : M 2 2 = a22) (h23 : M 2 3 = a23) (h33 : M 3 3 = a33) :
    x ⬝ᵥ (M *ᵥ x) =
      a00 * x 0 ^ 2 + 2 * a01 * x 0 * x 1 + 2 * a02 * x 0 * x 2 + 2 * a03 * x 0 * x 3 +
      a11 * x 1 ^ 2 + 2 * a12 * x 1 * x 2 + 2 * a13 * x 1 * x 3 +
      a22 * x 2 ^ 2 + 2 * a23 * x 2 * x 3 + a33 * x 3 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  rw [hM.apply 0 1, hM.apply 0 2, hM.apply 0 3, hM.apply 1 2, hM.apply 1 3, hM.apply 2 3]
  rw [h00, h01, h02, h03, h11, h12, h13, h22, h23, h33]
  ring

/-- Helper proving positive definiteness of a `4 × 4` symmetric matrix from an explicit
four-term unit-lower-triangular sum-of-squares (`LDLᵀ`) decomposition with positive pivots. -/
private lemma posDef_of_sum_four_sq {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    (d0 d1 d2 d3 l10 l20 l21 l30 l31 l32 : ℝ)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hid : ∀ x : Fin 4 → ℝ,
      x ⬝ᵥ (M *ᵥ x) =
        d0 * (x 0 + l10 * x 1 + l20 * x 2 + l30 * x 3) ^ 2 +
        d1 * (x 1 + l21 * x 2 + l31 * x 3) ^ 2 +
        d2 * (x 2 + l32 * x 3) ^ 2 +
        d3 * (x 3) ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ ?_
  rw [star_trivial, hid x]
  have hs0 : 0 ≤ d0 * (x 0 + l10 * x 1 + l20 * x 2 + l30 * x 3) ^ 2 :=
    mul_nonneg hd0.le (sq_nonneg _)
  have hs1 : 0 ≤ d1 * (x 1 + l21 * x 2 + l31 * x 3) ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
  have hs2 : 0 ≤ d2 * (x 2 + l32 * x 3) ^ 2 := mul_nonneg hd2.le (sq_nonneg _)
  have hs3 : 0 ≤ d3 * (x 3) ^ 2 := mul_nonneg hd3.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have ht3 : d3 * (x 3) ^ 2 = 0 := by linarith
  have ht2 : d2 * (x 2 + l32 * x 3) ^ 2 = 0 := by linarith
  have ht1 : d1 * (x 1 + l21 * x 2 + l31 * x 3) ^ 2 = 0 := by linarith
  have ht0 : d0 * (x 0 + l10 * x 1 + l20 * x 2 + l30 * x 3) ^ 2 = 0 := by linarith
  have hx3 : x 3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht3).resolve_left hd3.ne')
  have hx2 : x 2 = 0 := by
    have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left hd2.ne')
    rwa [hx3, mul_zero, add_zero] at h
  have hx1 : x 1 = 0 := by
    have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left hd1.ne')
    rwa [hx2, hx3, mul_zero, mul_zero, add_zero, add_zero] at h
  have hx0 : x 0 = 0 := by
    have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht0).resolve_left hd0.ne')
    rwa [hx1, hx2, hx3, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at h
  apply hx
  ext i
  fin_cases i <;> assumption

end RankDeficiencyAndCorrSq

/-! ### 2. Exact Appendix Worked Example and Source Discrepancies -/

section AppendixExample

/-- The `5 × 4` closing-price matrix `P` from the worked example. -/
noncomputable def appendixPriceMatrix : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun t j ↦ match t.1, j.1 with
    | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 5 | 0, 3 => 2
    | 1, 0 => 6 | 1, 1 => 7 | 1, 2 => 9 | 1, 3 => 3
    | 2, 0 => 4 | 2, 1 => 8 | 2, 2 => 6 | 2, 3 => 5
    | 3, 0 => 5 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 2
    | 4, 0 => 2 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 6
    | _, _ => 0

/-- Every price entry in `appendixPriceMatrix` is strictly positive. -/
theorem appendixPriceMatrix_pos (t : Fin 5) (j : Fin 4) : 0 < appendixPriceMatrix t j := by
  fin_cases t <;> fin_cases j <;> norm_num [appendixPriceMatrix]

/-- Exact `4 × 4` daily percentage return matrix `returnsMatrix appendixPriceMatrix`. -/
noncomputable def appendixReturnsExact : Matrix (Fin 4) (Fin 4) ℝ :=
  returnsMatrix appendixPriceMatrix

lemma appendixReturnsExact_def :
    appendixReturnsExact = returnsMatrix appendixPriceMatrix := by rfl

/-- Exact rational entries of `appendixReturnsExact`. -/
theorem appendixReturnsExact_eq :
    appendixReturnsExact = Matrix.of fun t j ↦ match t.1, j.1 with
      | 0, 0 => 2      | 0, 1 => 4 / 3  | 0, 2 => 4 / 5  | 0, 3 => 1 / 2
      | 1, 0 => -1 / 3 | 1, 1 => 1 / 7  | 1, 2 => -1 / 3 | 1, 3 => 2 / 3
      | 2, 0 => 1 / 4  | 2, 1 => -3 / 4 | 2, 2 => -5 / 6 | 2, 3 => -3 / 5
      | 3, 0 => -3 / 5 | 3, 1 => 3 / 2  | 3, 2 => 2      | 3, 3 => 2
      | _, _ => 0 := by
  ext t j
  rw [appendixReturnsExact_def, returnsMatrix_apply]
  fin_cases t <;> fin_cases j <;> simp [appendixPriceMatrix] <;> norm_num

/-- Separation of the misprinted `p_{t-1,t}` numerator from the true percentage return on
`appendixPriceMatrix` at `(t, j) = (1, 0)`: `(P 1 0 - P 0 1) / P 0 0 = 3 / 2` while
`appendixReturnsExact 0 0 = 2`. -/
theorem appendixEq1_erratum_separation :
    (appendixPriceMatrix 1 0 - appendixPriceMatrix 0 1) / appendixPriceMatrix 0 0 = 3 / 2 ∧
      appendixReturnsExact 0 0 = 2 ∧
      (appendixPriceMatrix 1 0 - appendixPriceMatrix 0 1) / appendixPriceMatrix 0 0 ≠
        appendixReturnsExact 0 0 := by
  have h1 :
      (appendixPriceMatrix 1 0 - appendixPriceMatrix 0 1) / appendixPriceMatrix 0 0 = 3 / 2 := by
    norm_num [appendixPriceMatrix]
  have h2 : appendixReturnsExact 0 0 = 2 := by
    rw [appendixReturnsExact_eq]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Even on a `3 × 2` positive price matrix whose first asset has constant price `2`, the true
return `returnsMatrix P 0 0` is `0` while `(P 1 0 - P 0 1) / P 0 0 ≠ 0`. -/
theorem exists_printedEq1_ne_returnsMatrix :
    ∃ P : Matrix (Fin 3) (Fin 2) ℝ,
      (∀ t j, 0 < P t j) ∧
      (∀ t, P t 0 = 2) ∧
      returnsMatrix P 0 0 = 0 ∧
      (P 1 0 - P 0 1) / P 0 0 ≠ 0 := by
  let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun t j ↦ match t.1, j.1 with
    | _, 0 => 2
    | 0, 1 => 3
    | 1, 1 => 4
    | 2, 1 => 5
    | _, _ => 1
  refine ⟨P, fun t j ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · fin_cases t <;> fin_cases j <;> norm_num [P]
  · fin_cases t <;> norm_num [P]
  · simp [returnsMatrix_apply, P]
  · norm_num [P]

/-- Exact Bessel-corrected `4 × 4` sample covariance matrix `sampleCovMatrix appendixReturnsExact`.
-/
noncomputable def appendixCovExact : Matrix (Fin 4) (Fin 4) ℝ :=
  sampleCovMatrix appendixReturnsExact

lemma appendixCovExact_def :
    appendixCovExact = sampleCovMatrix appendixReturnsExact := by rfl

private noncomputable def appendixCovExactSpec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 19681 / 14400  | 0, 1 => 16103 / 60480
    | 0, 2 => -1691 / 21600  | 0, 3 => -3401 / 7200
    | 1, 0 => 16103 / 60480  | 1, 1 => 31721 / 28224
    | 1, 2 => 37649 / 30240  | 1, 3 => 28057 / 30240
    | 2, 0 => -1691 / 21600  | 2, 1 => 37649 / 30240
    | 2, 2 => 17203 / 10800  | 2, 3 => 13067 / 10800
    | 3, 0 => -3401 / 7200   | 3, 1 => 28057 / 30240
    | 3, 2 => 13067 / 10800  | 3, 3 => 1363 / 1200
    | _, _ => 0

/-- Exact rational entries of `appendixCovExact`. -/
theorem appendixCovExact_eq :
    appendixCovExact = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 19681 / 14400  | 0, 1 => 16103 / 60480
      | 0, 2 => -1691 / 21600  | 0, 3 => -3401 / 7200
      | 1, 0 => 16103 / 60480  | 1, 1 => 31721 / 28224
      | 1, 2 => 37649 / 30240  | 1, 3 => 28057 / 30240
      | 2, 0 => -1691 / 21600  | 2, 1 => 37649 / 30240
      | 2, 2 => 17203 / 10800  | 2, 3 => 13067 / 10800
      | 3, 0 => -3401 / 7200   | 3, 1 => 28057 / 30240
      | 3, 2 => 13067 / 10800  | 3, 3 => 1363 / 1200
      | _, _ => 0 := by
  ext i j
  rw [appendixCovExact_def, sampleCovMatrix_apply]
  simp only [deviationMatrix_apply, sampleMeanReturns_apply, appendixReturnsExact_eq,
    Fintype.card_fin, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `appendixCovExact` is positive semidefinite (and symmetric). -/
theorem posSemidef_appendixCovExact : appendixCovExact.PosSemidef := by
  exact posSemidef_sampleCovMatrix appendixReturnsExact

/-- Explicit null vector `![892060, -1752954, 233325, 1554350]` in the kernel of
`appendixCovExact`. -/
def appendixNullVec : Fin 4 → ℝ :=
  ![892060, -1752954, 233325, 1554350]

lemma appendixNullVec_def : appendixNullVec = ![892060, -1752954, 233325, 1554350] := by rfl

/-- `appendixNullVec` is nonzero. -/
theorem appendixNullVec_ne_zero : appendixNullVec ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [appendixNullVec] at h0

/-- Exact kernel check `appendixCovExact *ᵥ appendixNullVec = 0`. -/
theorem appendixCovExact_mulVec_nullVec : appendixCovExact *ᵥ appendixNullVec = 0 := by
  ext i
  rw [appendixCovExact_eq]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, appendixNullVec, Pi.zero_apply]
  fin_cases i <;> norm_num

/-- Because `appendixReturnsExact` is `4 × 4` (and `appendixNullVec` spans a nontrivial kernel),
`appendixCovExact` is not positive definite. -/
theorem not_posDef_appendixCovExact : ¬ appendixCovExact.PosDef := by
  exact not_posDef_sampleCovMatrix_of_card_le appendixReturnsExact le_rfl

/-- Separation on `appendixReturnsExact` for the `Aᵀ w` vs `A w` `L¹`-MAD expression: on the
uniform portfolio `w = (1/4, 1/4, 1/4, 1/4)`, `madRisk (deviationMatrix appendixReturnsExact)ᵀ w`
vanishes identically while `madRisk (deviationMatrix appendixReturnsExact) w = 1189 / 420 > 0`. -/
theorem appendixReturnsExact_uniform_madRisk_erratum :
    let w : Fin 4 → ℝ := fun _ ↦ (4 : ℝ)⁻¹
    w ∈ piStdSimplex (Fin 4) ∧
      madRisk (deviationMatrix appendixReturnsExact)ᵀ w = 0 ∧
      madRisk (deviationMatrix appendixReturnsExact) w = 1189 / 420 ∧
      0 < madRisk (deviationMatrix appendixReturnsExact) w := by
  intro w
  have hw_mem : w ∈ piStdSimplex (Fin 4) := by
    rw [mem_piStdSimplex_iff, isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [w], by simp [w]⟩
  have htrans : madRisk (deviationMatrix appendixReturnsExact)ᵀ w = 0 := by
    rw [madRisk_def]
    dsimp only [w]
    rw [deviationMatrix_transpose_mulVec_const_eq_zero appendixReturnsExact (4 : ℝ)⁻¹]
    simp
  have hmad : madRisk (deviationMatrix appendixReturnsExact) w = 1189 / 420 := by
    rw [madRisk_apply]
    simp only [deviationMatrix_apply, sampleMeanReturns_apply, appendixReturnsExact_eq,
      Fintype.card_fin, Fin.sum_univ_four]
    norm_num [w]
  exact ⟨hw_mem, htrans, hmad, by rw [hmad]; norm_num⟩

/-- Every diagonal variance of `appendixCovExact` is strictly positive. -/
theorem appendixCovExact_diag_pos (i : Fin 4) : 0 < appendixCovExact i i := by
  rw [appendixCovExact_eq]
  fin_cases i <;> norm_num

/-- First sorted unique correlation magnitude `|θ 0 2|` (`≈ 0.0531`) of `appendixCovExact`. -/
noncomputable def appendixTau1 : ℝ :=
  |Matrix.covToCorr appendixCovExact 0 2|

lemma appendixTau1_def :
    appendixTau1 = |Matrix.covToCorr appendixCovExact 0 2| := by rfl

/-- Second sorted unique correlation magnitude `|θ 0 1|` (`≈ 0.2148`) of `appendixCovExact`. -/
noncomputable def appendixTau2 : ℝ :=
  |Matrix.covToCorr appendixCovExact 0 1|

lemma appendixTau2_def :
    appendixTau2 = |Matrix.covToCorr appendixCovExact 0 1| := by rfl

/-- Third sorted unique correlation magnitude `|θ 0 3|` (`≈ 0.3791`) of `appendixCovExact`. -/
noncomputable def appendixTau3 : ℝ :=
  |Matrix.covToCorr appendixCovExact 0 3|

lemma appendixTau3_def :
    appendixTau3 = |Matrix.covToCorr appendixCovExact 0 3| := by rfl

/-- Fourth sorted unique correlation magnitude `|θ 1 3|` (`≈ 0.8212`) of `appendixCovExact`. -/
noncomputable def appendixTau4 : ℝ :=
  |Matrix.covToCorr appendixCovExact 1 3|

lemma appendixTau4_def :
    appendixTau4 = |Matrix.covToCorr appendixCovExact 1 3| := by rfl

/-- Fifth sorted unique correlation magnitude `|θ 2 3|` (`≈ 0.8995`) of `appendixCovExact`. -/
noncomputable def appendixTau5 : ℝ :=
  |Matrix.covToCorr appendixCovExact 2 3|

lemma appendixTau5_def :
    appendixTau5 = |Matrix.covToCorr appendixCovExact 2 3| := by rfl

/-- Sixth sorted unique correlation magnitude `|θ 1 2|` (`≈ 0.9305`) of `appendixCovExact`. -/
noncomputable def appendixTau6 : ℝ :=
  |Matrix.covToCorr appendixCovExact 1 2|

lemma appendixTau6_def :
    appendixTau6 = |Matrix.covToCorr appendixCovExact 1 2| := by rfl

/-- Seventh sorted unique correlation magnitude `1` (diagonal entries of `Matrix.covToCorr`). -/
def appendixTau7 : ℝ := 1

lemma appendixTau7_def : appendixTau7 = 1 := by rfl

/-- Exact strict ordering of all seven unique correlation magnitudes of `appendixCovExact`:
`0 < appendixTau1 < appendixTau2 < appendixTau3 < appendixTau4 < appendixTau5 < appendixTau6 <
appendixTau7 = 1`. -/
theorem appendixCovExact_corr_ordering :
    0 < appendixTau1 ∧ appendixTau1 < appendixTau2 ∧ appendixTau2 < appendixTau3 ∧
      appendixTau3 < appendixTau4 ∧ appendixTau4 < appendixTau5 ∧
      appendixTau5 < appendixTau6 ∧ appendixTau6 < appendixTau7 ∧ appendixTau7 = 1 := by
  have hsq : ∀ i j : Fin 4,
      |Matrix.covToCorr appendixCovExact i j| ^ 2 =
        appendixCovExact i j ^ 2 / (appendixCovExact i i * appendixCovExact j j) := fun i j ↦ by
    rw [sq_abs]
    exact covToCorr_sq appendixCovExact (appendixCovExact_diag_pos i)
      (appendixCovExact_diag_pos j)
  have hlt_sq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 < b ^ 2 → a < b :=
    fun ha hb h ↦ (sq_lt_sq₀ ha hb).mp h
  have h01 : 0 < appendixTau1 := by
    rw [appendixTau1_def]
    refine hlt_sq le_rfl (abs_nonneg _) ?_
    rw [hsq, appendixCovExact_eq]
    norm_num
  have h12 : appendixTau1 < appendixTau2 := by
    rw [appendixTau1_def, appendixTau2_def]
    refine hlt_sq (abs_nonneg _) (abs_nonneg _) ?_
    rw [hsq, hsq, appendixCovExact_eq]
    norm_num
  have h23 : appendixTau2 < appendixTau3 := by
    rw [appendixTau2_def, appendixTau3_def]
    refine hlt_sq (abs_nonneg _) (abs_nonneg _) ?_
    rw [hsq, hsq, appendixCovExact_eq]
    norm_num
  have h34 : appendixTau3 < appendixTau4 := by
    rw [appendixTau3_def, appendixTau4_def]
    refine hlt_sq (abs_nonneg _) (abs_nonneg _) ?_
    rw [hsq, hsq, appendixCovExact_eq]
    norm_num
  have h45 : appendixTau4 < appendixTau5 := by
    rw [appendixTau4_def, appendixTau5_def]
    refine hlt_sq (abs_nonneg _) (abs_nonneg _) ?_
    rw [hsq, hsq, appendixCovExact_eq]
    norm_num
  have h56 : appendixTau5 < appendixTau6 := by
    rw [appendixTau5_def, appendixTau6_def]
    refine hlt_sq (abs_nonneg _) (abs_nonneg _) ?_
    rw [hsq, hsq, appendixCovExact_eq]
    norm_num
  have h67 : appendixTau6 < appendixTau7 := by
    rw [appendixTau6_def, appendixTau7_def]
    refine hlt_sq (abs_nonneg _) zero_le_one ?_
    rw [hsq, appendixCovExact_eq]
    norm_num
  exact ⟨h01, h12, h23, h34, h45, h56, h67, appendixTau7_def⟩

private noncomputable def appendixThresh1Spec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then 0
    else appendixCovExactSpec i j

private noncomputable def appendixThresh2Spec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 2)) ∨ ((i.1 = 1 ∨ i.1 = 2) ∧ j.1 = 0) then 0
    else appendixCovExactSpec i j

private noncomputable def appendixThresh3Spec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) then 0 else appendixCovExactSpec i j

private noncomputable def appendixThresh4Spec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
        (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2)
    then appendixCovExactSpec i j else 0

private noncomputable def appendixThresh5Spec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1)
    then appendixCovExactSpec i j else 0

private noncomputable def appendixThresh6Spec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun i ↦ appendixCovExactSpec i i

private lemma appendixCovExact_eq_spec : appendixCovExact = appendixCovExactSpec := by
  exact appendixCovExact_eq

private lemma appendixCovExactSpec_ne_zero (i j : Fin 4) : appendixCovExactSpec i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [appendixCovExactSpec]

private lemma abs_covToCorr_appendixCovExact_eq (i j : Fin 4) :
    |Matrix.covToCorr appendixCovExact i j| =
      match i.1, j.1 with
      | 0, 2 => appendixTau1 | 2, 0 => appendixTau1
      | 0, 1 => appendixTau2 | 1, 0 => appendixTau2
      | 0, 3 => appendixTau3 | 3, 0 => appendixTau3
      | 1, 3 => appendixTau4 | 3, 1 => appendixTau4
      | 2, 3 => appendixTau5 | 3, 2 => appendixTau5
      | 1, 2 => appendixTau6 | 2, 1 => appendixTau6
      | _, _ => appendixTau7 := by
  have hsymm : (Matrix.covToCorr appendixCovExact).IsSymm :=
    isSymm_covToCorr_of_posSemidef posSemidef_appendixCovExact
  have hdiag : ∀ k : Fin 4, |Matrix.covToCorr appendixCovExact k k| = appendixTau7 := fun k ↦ by
    rw [covToCorr_apply_self_eq_one (appendixCovExact_diag_pos k), abs_one, appendixTau7_def]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> dsimp
  · exact hdiag 0
  · exact appendixTau2_def.symm
  · exact appendixTau1_def.symm
  · exact appendixTau3_def.symm
  · rw [hsymm.apply]; exact appendixTau2_def.symm
  · exact hdiag 1
  · exact appendixTau6_def.symm
  · exact appendixTau4_def.symm
  · rw [hsymm.apply]; exact appendixTau1_def.symm
  · rw [hsymm.apply]; exact appendixTau6_def.symm
  · exact hdiag 2
  · exact appendixTau5_def.symm
  · rw [hsymm.apply]; exact appendixTau3_def.symm
  · rw [hsymm.apply]; exact appendixTau4_def.symm
  · rw [hsymm.apply]; exact appendixTau5_def.symm
  · exact hdiag 3

private lemma corrThresholdMatrix_appendixCovExact_apply (tau : ℝ) (i j : Fin 4) :
    corrThresholdMatrix appendixCovExact tau i j =
      if |Matrix.covToCorr appendixCovExact i j| ≤ tau then 0 else appendixCovExact i j := by
  classical
  rw [corrThresholdMatrix_apply]
  exact ite_congr (propext abs_le.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma appendixThresh_eq_spec_aux (tau : ℝ) (spec : Matrix (Fin 4) (Fin 4) ℝ)
    (h : 0 < appendixTau1 → appendixTau1 < appendixTau2 → appendixTau2 < appendixTau3 →
      appendixTau3 < appendixTau4 → appendixTau4 < appendixTau5 →
      appendixTau5 < appendixTau6 → appendixTau6 < appendixTau7 → appendixTau7 = 1 →
      ∀ i j : Fin 4,
        (if (match i.1, j.1 with
          | 0, 2 => appendixTau1 | 2, 0 => appendixTau1
          | 0, 1 => appendixTau2 | 1, 0 => appendixTau2
          | 0, 3 => appendixTau3 | 3, 0 => appendixTau3
          | 1, 3 => appendixTau4 | 3, 1 => appendixTau4
          | 2, 3 => appendixTau5 | 3, 2 => appendixTau5
          | 1, 2 => appendixTau6 | 2, 1 => appendixTau6
          | _, _ => appendixTau7) ≤ tau
        then 0 else appendixCovExactSpec i j) = spec i j) :
    corrThresholdMatrix appendixCovExact tau = spec := by
  obtain ⟨h01, h12, h23, h34, h45, h56, h67, h7⟩ := appendixCovExact_corr_ordering
  ext i j
  rw [corrThresholdMatrix_appendixCovExact_apply, abs_covToCorr_appendixCovExact_eq,
    appendixCovExact_eq_spec]
  exact h h01 h12 h23 h34 h45 h56 h67 h7 i j

private lemma appendixThresh1_eq_spec :
    corrThresholdMatrix appendixCovExact appendixTau1 = appendixThresh1Spec := by
  refine appendixThresh_eq_spec_aux appendixTau1 appendixThresh1Spec
    fun _ h12 h23 h34 h45 h56 h67 _ i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [appendixThresh1Spec, Matrix.of_apply] <;>
    split_ifs <;> first | rfl | linarith | tauto

private lemma appendixThresh2_eq_spec :
    corrThresholdMatrix appendixCovExact appendixTau2 = appendixThresh2Spec := by
  refine appendixThresh_eq_spec_aux appendixTau2 appendixThresh2Spec
    fun _ h12 h23 h34 h45 h56 h67 _ i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [appendixThresh2Spec, Matrix.of_apply] <;>
    split_ifs <;> first | rfl | linarith | tauto

private lemma appendixThresh3_eq_spec :
    corrThresholdMatrix appendixCovExact appendixTau3 = appendixThresh3Spec := by
  refine appendixThresh_eq_spec_aux appendixTau3 appendixThresh3Spec
    fun _ h12 h23 h34 h45 h56 h67 _ i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [appendixThresh3Spec, Matrix.of_apply] <;>
    split_ifs <;> first | rfl | linarith | tauto

private lemma appendixThresh4_eq_spec :
    corrThresholdMatrix appendixCovExact appendixTau4 = appendixThresh4Spec := by
  refine appendixThresh_eq_spec_aux appendixTau4 appendixThresh4Spec
    fun _ h12 h23 h34 h45 h56 h67 _ i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [appendixThresh4Spec, Matrix.of_apply,
    Fin.ext_iff] <;> split_ifs <;> first | rfl | linarith | tauto

private lemma appendixThresh5_eq_spec :
    corrThresholdMatrix appendixCovExact appendixTau5 = appendixThresh5Spec := by
  refine appendixThresh_eq_spec_aux appendixTau5 appendixThresh5Spec
    fun _ h12 h23 h34 h45 h56 h67 _ i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [appendixThresh5Spec, Matrix.of_apply,
    Fin.ext_iff] <;> split_ifs <;> first | rfl | linarith | tauto

private lemma appendixThresh6_eq_spec :
    corrThresholdMatrix appendixCovExact appendixTau6 = appendixThresh6Spec := by
  refine appendixThresh_eq_spec_aux appendixTau6 appendixThresh6Spec
    fun _ h12 h23 h34 h45 h56 h67 _ i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [appendixThresh6Spec, Matrix.diagonal_apply,
    Fin.ext_iff] <;> split_ifs <;> first | rfl | linarith | tauto

/-- At threshold `appendixTau1`, `corrThresholdMatrix appendixCovExact appendixTau1` zeroes only
`(0, 2)` and `(2, 0)` and fails positive semidefiniteness, witnessed by `![10, -15, -3, 20]` with
quadratic form `-299591 / 705600 < 0`. -/
theorem not_posSemidef_appendixThresh1 :
    corrThresholdMatrix appendixCovExact appendixTau1 0 2 = 0 ∧
      corrThresholdMatrix appendixCovExact appendixTau1 2 0 = 0 ∧
      (∀ i j : Fin 4, ¬((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0)) →
        corrThresholdMatrix appendixCovExact appendixTau1 i j = appendixCovExact i j) ∧
      let v : Fin 4 → ℝ := ![10, -15, -3, 20]
      v ⬝ᵥ (corrThresholdMatrix appendixCovExact appendixTau1 *ᵥ v) = -299591 / 705600 ∧
      ¬ (corrThresholdMatrix appendixCovExact appendixTau1).PosSemidef := by
  have h02 : corrThresholdMatrix appendixCovExact appendixTau1 0 2 = 0 := by
    rw [appendixThresh1_eq_spec]
    simp [appendixThresh1Spec]
  have h20 : corrThresholdMatrix appendixCovExact appendixTau1 2 0 = 0 := by
    rw [appendixThresh1_eq_spec]
    simp [appendixThresh1Spec]
  have hrest : ∀ i j : Fin 4, ¬((i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0)) →
      corrThresholdMatrix appendixCovExact appendixTau1 i j = appendixCovExact i j := by
    intro i j hij
    rw [appendixThresh1_eq_spec, appendixCovExact_eq_spec, appendixThresh1Spec, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)
  let v : Fin 4 → ℝ := ![10, -15, -3, 20]
  have hquad :
      v ⬝ᵥ (corrThresholdMatrix appendixCovExact appendixTau1 *ᵥ v) = -299591 / 705600 := by
    rw [appendixThresh1_eq_spec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, appendixThresh1Spec,
      appendixCovExactSpec, Matrix.of_apply, v]
    norm_num
  refine ⟨h02, h20, hrest, hquad, fun hpsd ↦ ?_⟩
  have hnn : 0 ≤ v ⬝ᵥ (corrThresholdMatrix appendixCovExact appendixTau1 *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  linarith [hquad]

/-- At threshold `appendixTau1`, every column has a nonzero off-diagonal entry in
`corrThresholdMatrix appendixCovExact appendixTau1`, so partial matrix completion restores
`appendixCovExact` and preserves positive semidefiniteness. -/
theorem appendixPartial1_eq_covExact :
    activeOffDiagCols (corrThresholdMatrix appendixCovExact appendixTau1) = Finset.univ ∧
      corrPartialCompleteMatrix appendixCovExact appendixTau1 = appendixCovExact ∧
      (corrPartialCompleteMatrix appendixCovExact appendixTau1).PosSemidef := by
  have hcols :
      activeOffDiagCols (corrThresholdMatrix appendixCovExact appendixTau1) = Finset.univ := by
    rw [appendixThresh1_eq_spec]
    ext j
    rw [mem_activeOffDiagCols_iff]
    fin_cases j
    · exact iff_of_true ⟨1, by decide, by simp [appendixThresh1Spec, appendixCovExactSpec]⟩
        (by simp)
    · exact iff_of_true ⟨0, by decide, by simp [appendixThresh1Spec, appendixCovExactSpec]⟩
        (by simp)
    · exact iff_of_true ⟨1, by decide, by simp [appendixThresh1Spec, appendixCovExactSpec]⟩
        (by simp)
    · exact iff_of_true ⟨0, by decide, by simp [appendixThresh1Spec, appendixCovExactSpec]⟩
        (by simp)
  have heq : corrPartialCompleteMatrix appendixCovExact appendixTau1 = appendixCovExact := by
    ext i j
    rw [corrPartialCompleteMatrix_def]
    refine partialCompleteMatrix_apply_mem appendixCovExact (Matrix.covToCorr appendixCovExact)
      appendixTau1 ?_ ?_
    · rw [← corrThresholdMatrix_def, hcols]
      exact Finset.mem_univ i
    · rw [← corrThresholdMatrix_def, hcols]
      exact Finset.mem_univ j
  exact ⟨hcols, heq, heq.symm ▸ posSemidef_appendixCovExact⟩

/-- At threshold `appendixTau2`, `corrThresholdMatrix appendixCovExact appendixTau2` is positive
definite (and hence positive semidefinite). -/
theorem posDef_appendixThresh2 :
    (corrThresholdMatrix appendixCovExact appendixTau2).PosDef ∧
      (corrThresholdMatrix appendixCovExact appendixTau2).PosSemidef := by
  have hsymm : (corrThresholdMatrix appendixCovExact appendixTau2).IsSymm :=
    isSymm_corrThresholdMatrix (isSymm_sampleCovMatrix appendixReturnsExact) appendixTau2
  have hpd : (corrThresholdMatrix appendixCovExact appendixTau2).PosDef := by
    refine posDef_of_sum_four_sq hsymm
      (19681 / 14400) (31721 / 28224) (13727618 / 64235025) (15010891953361 / 291787109846640)
      0 0 (527086 / 475815) (-6802 / 19681) (392798 / 475815) (5849279 / 6863809)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x ↦ ?_
    rw [appendixThresh2_eq_spec]
    have hM : appendixThresh2Spec.IsSymm := appendixThresh2_eq_spec ▸ hsymm
    rw [fin4_quad_eq appendixThresh2Spec x (19681 / 14400) 0 0 (-3401 / 7200) (31721 / 28224)
      (37649 / 30240) (28057 / 30240) (17203 / 10800) (13067 / 10800) (1363 / 1200) hM
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])
      (by simp [appendixThresh2Spec, appendixCovExactSpec])]
    ring
  exact ⟨hpd, hpd.posSemidef⟩

/-- At threshold `appendixTau3`, `corrThresholdMatrix appendixCovExact appendixTau3` is positive
definite (and hence positive semidefinite). -/
theorem posDef_appendixThresh3 :
    (corrThresholdMatrix appendixCovExact appendixTau3).PosDef ∧
      (corrThresholdMatrix appendixCovExact appendixTau3).PosSemidef := by
  have hsymm : (corrThresholdMatrix appendixCovExact appendixTau3).IsSymm :=
    isSymm_corrThresholdMatrix (isSymm_sampleCovMatrix appendixReturnsExact) appendixTau3
  have hpd : (corrThresholdMatrix appendixCovExact appendixTau3).PosDef := by
    refine posDef_of_sum_four_sq hsymm
      (19681 / 14400) (31721 / 28224) (13727618 / 64235025) (1989427609 / 9266142150)
      0 0 (527086 / 475815) 0 (392798 / 475815) (5849279 / 6863809)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x ↦ ?_
    rw [appendixThresh3_eq_spec]
    have hM : appendixThresh3Spec.IsSymm := appendixThresh3_eq_spec ▸ hsymm
    rw [fin4_quad_eq appendixThresh3Spec x (19681 / 14400) 0 0 0 (31721 / 28224)
      (37649 / 30240) (28057 / 30240) (17203 / 10800) (13067 / 10800) (1363 / 1200) hM
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])
      (by simp [appendixThresh3Spec, appendixCovExactSpec])]
    ring
  exact ⟨hpd, hpd.posSemidef⟩

/-- At threshold `appendixTau4`, `corrThresholdMatrix appendixCovExact appendixTau4` retains only
the off-diagonals `(1, 2)`, `(2, 1)`, `(2, 3)`, and `(3, 2)` and fails positive semidefiniteness,
witnessed by `![0, -1, 1, -1]` with quadratic form `-2237929 / 2116800 < 0`. -/
theorem not_posSemidef_appendixThresh4 :
    (∀ i j : Fin 4,
      corrThresholdMatrix appendixCovExact appendixTau4 i j =
        if i = j ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
            (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2)
        then appendixCovExact i j else 0) ∧
      let v : Fin 4 → ℝ := ![0, -1, 1, -1]
      v ⬝ᵥ (corrThresholdMatrix appendixCovExact appendixTau4 *ᵥ v) = -2237929 / 2116800 ∧
      ¬ (corrThresholdMatrix appendixCovExact appendixTau4).PosSemidef := by
  have hent : ∀ i j : Fin 4,
      corrThresholdMatrix appendixCovExact appendixTau4 i j =
        if i = j ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
            (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2)
        then appendixCovExact i j else 0 := by
    intro i j
    rw [appendixThresh4_eq_spec, appendixCovExact_eq_spec]
    rfl
  let v : Fin 4 → ℝ := ![0, -1, 1, -1]
  have hquad :
      v ⬝ᵥ (corrThresholdMatrix appendixCovExact appendixTau4 *ᵥ v) = -2237929 / 2116800 := by
    rw [appendixThresh4_eq_spec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, appendixThresh4Spec,
      appendixCovExactSpec, Matrix.of_apply, v]
    norm_num
  refine ⟨hent, hquad, fun hpsd ↦ ?_⟩
  have hnn : 0 ≤ v ⬝ᵥ (corrThresholdMatrix appendixCovExact appendixTau4 *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  linarith [hquad]

/-- At threshold `appendixTau4`, the active off-diagonal columns are `{1, 2, 3}`: partial matrix
completion restores `(1, 3)` and `(3, 1)`, coincides with the `appendixTau3` thresholded matrix, is
positive definite, and reduces zero entries from `8` (`1 / 2` sparsity) to `6` (`3 / 8` sparsity).
-/
theorem activeOffDiagCols_and_partial4 :
    activeOffDiagCols (corrThresholdMatrix appendixCovExact appendixTau4) = {1, 2, 3} ∧
      corrPartialCompleteMatrix appendixCovExact appendixTau4 =
        corrThresholdMatrix appendixCovExact appendixTau3 ∧
      (corrPartialCompleteMatrix appendixCovExact appendixTau4).PosDef ∧
      (corrPartialCompleteMatrix appendixCovExact appendixTau4).PosSemidef ∧
      zeroEntryCount (corrThresholdMatrix appendixCovExact appendixTau4) = 8 ∧
      zeroEntryCount (corrPartialCompleteMatrix appendixCovExact appendixTau4) = 6 ∧
      matrixSparsity (corrThresholdMatrix appendixCovExact appendixTau4) = 1 / 2 ∧
      matrixSparsity (corrPartialCompleteMatrix appendixCovExact appendixTau4) = 3 / 8 := by
  have hcols :
      activeOffDiagCols (corrThresholdMatrix appendixCovExact appendixTau4) = {1, 2, 3} := by
    rw [appendixThresh4_eq_spec]
    ext j
    rw [mem_activeOffDiagCols_iff]
    fin_cases j
    · refine iff_of_false ?_ (by decide)
      rintro ⟨i, hi, hne⟩
      fin_cases i <;> simp_all [appendixThresh4Spec, appendixCovExactSpec]
    · exact iff_of_true ⟨2, by decide, by simp [appendixThresh4Spec, appendixCovExactSpec]⟩
        (by decide)
    · exact iff_of_true ⟨1, by decide, by simp [appendixThresh4Spec, appendixCovExactSpec]⟩
        (by decide)
    · exact iff_of_true ⟨2, by decide, by simp [appendixThresh4Spec, appendixCovExactSpec]⟩
        (by decide)
  have heq : corrPartialCompleteMatrix appendixCovExact appendixTau4 =
      corrThresholdMatrix appendixCovExact appendixTau3 := by
    ext i j
    rw [corrPartialCompleteMatrix_def]
    by_cases hmem : i ∈ activeOffDiagCols (corrThresholdMatrix appendixCovExact appendixTau4) ∧
        j ∈ activeOffDiagCols (corrThresholdMatrix appendixCovExact appendixTau4)
    · have h1 :=
        partialCompleteMatrix_apply_mem appendixCovExact (Matrix.covToCorr appendixCovExact)
          appendixTau4 (by rw [← corrThresholdMatrix_def]; exact hmem.1)
          (by rw [← corrThresholdMatrix_def]; exact hmem.2)
      rw [hcols] at hmem
      rw [h1, appendixThresh3_eq_spec, appendixCovExact_eq_spec]
      fin_cases i <;> fin_cases j <;>
        simp [appendixThresh3Spec, appendixCovExactSpec] at hmem ⊢
    · have h1 := partialCompleteMatrix_apply_notMem appendixCovExact
        (Matrix.covToCorr appendixCovExact) appendixTau4
        (by rwa [← corrThresholdMatrix_def])
      rw [hcols] at hmem
      rw [h1, ← corrThresholdMatrix_def, appendixThresh4_eq_spec, appendixThresh3_eq_spec]
      fin_cases i <;> fin_cases j <;>
        simp [appendixThresh4Spec, appendixThresh3Spec, appendixCovExactSpec] at hmem ⊢
  have hz4 : zeroEntryCount (corrThresholdMatrix appendixCovExact appendixTau4) = 8 := by
    rw [zeroEntryCount_def, appendixThresh4_eq_spec]
    trans (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        ¬(p.1 = p.2 ∨ (p.1.1 = 1 ∧ p.2.1 = 2) ∨ (p.1.1 = 2 ∧ p.2.1 = 1) ∨
          (p.1.1 = 2 ∧ p.2.1 = 3) ∨ (p.1.1 = 3 ∧ p.2.1 = 2))).card
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [appendixThresh4Spec, Matrix.of_apply]
      split_ifs with h
      · exact iff_of_false (appendixCovExactSpec_ne_zero i j) (not_not.mpr h)
      · exact iff_of_true rfl h
    · decide
  have hz3 : zeroEntryCount (corrPartialCompleteMatrix appendixCovExact appendixTau4) = 6 := by
    rw [heq, zeroEntryCount_def, appendixThresh3_eq_spec]
    trans (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        p.1 ≠ p.2 ∧ (p.1.1 = 0 ∨ p.2.1 = 0)).card
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [appendixThresh3Spec, Matrix.of_apply]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (appendixCovExactSpec_ne_zero i j) h
    · decide
  have hsp4 : matrixSparsity (corrThresholdMatrix appendixCovExact appendixTau4) = 1 / 2 := by
    rw [matrixSparsity_def, hz4]
    norm_num
  have hsp3 : matrixSparsity (corrPartialCompleteMatrix appendixCovExact appendixTau4) = 3 / 8 := by
    rw [matrixSparsity_def, hz3]
    norm_num
  exact ⟨hcols, heq, heq ▸ posDef_appendixThresh3.1, heq ▸ posDef_appendixThresh3.2,
    hz4, hz3, hsp4, hsp3⟩

/-- Standalone positive-definiteness corollary for
`corrPartialCompleteMatrix appendixCovExact appendixTau4`. -/
theorem posDef_appendixPartial4 :
    (corrPartialCompleteMatrix appendixCovExact appendixTau4).PosDef := by
      exact activeOffDiagCols_and_partial4.2.2.1

/-- Standalone active off-diagonal column-set corollary at threshold `appendixTau4`. -/
theorem activeOffDiagCols_appendixThresh4 :
    activeOffDiagCols (corrThresholdMatrix appendixCovExact appendixTau4) = {1, 2, 3} := by
      exact activeOffDiagCols_and_partial4.1

/-- Standalone identity `corrPartialCompleteMatrix appendixCovExact appendixTau4 =
corrThresholdMatrix appendixCovExact appendixTau3`. -/
theorem appendixPartial4_eq_thresh3 :
    corrPartialCompleteMatrix appendixCovExact appendixTau4 =
      corrThresholdMatrix appendixCovExact appendixTau3 := by
        exact activeOffDiagCols_and_partial4.2.1

/-- At threshold `appendixTau5`, `corrThresholdMatrix appendixCovExact appendixTau5` is positive
definite (and hence positive semidefinite). -/
theorem posDef_appendixThresh5 :
    (corrThresholdMatrix appendixCovExact appendixTau5).PosDef ∧
      (corrThresholdMatrix appendixCovExact appendixTau5).PosSemidef := by
  have hsymm : (corrThresholdMatrix appendixCovExact appendixTau5).IsSymm :=
    isSymm_corrThresholdMatrix (isSymm_sampleCovMatrix appendixReturnsExact) appendixTau5
  have hpd : (corrThresholdMatrix appendixCovExact appendixTau5).PosDef := by
    refine posDef_of_sum_four_sq hsymm
      (19681 / 14400) (31721 / 28224) (13727618 / 64235025) (1363 / 1200)
      0 0 (527086 / 475815) 0 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x ↦ ?_
    rw [appendixThresh5_eq_spec]
    have hM : appendixThresh5Spec.IsSymm := appendixThresh5_eq_spec ▸ hsymm
    rw [fin4_quad_eq appendixThresh5Spec x (19681 / 14400) 0 0 0 (31721 / 28224)
      (37649 / 30240) 0 (17203 / 10800) 0 (1363 / 1200) hM
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])
      (by simp [appendixThresh5Spec, appendixCovExactSpec])]
    ring
  exact ⟨hpd, hpd.posSemidef⟩

/-- At threshold `appendixTau6`, `corrThresholdMatrix appendixCovExact appendixTau6` is positive
diagonal and hence positive definite and positive semidefinite. -/
theorem posDef_appendixThresh6 :
    (corrThresholdMatrix appendixCovExact appendixTau6).PosDef ∧
      (corrThresholdMatrix appendixCovExact appendixTau6).PosSemidef := by
  have hpd : (corrThresholdMatrix appendixCovExact appendixTau6).PosDef := by
    rw [appendixThresh6_eq_spec]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num [appendixCovExactSpec]
  exact ⟨hpd, hpd.posSemidef⟩

private lemma abs_covToCorr_appendixCovExact_le_tau7 (i j : Fin 4) :
    |Matrix.covToCorr appendixCovExact i j| ≤ appendixTau7 := by
  rw [appendixTau7_def, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs,
    covToCorr_sq appendixCovExact (appendixCovExact_diag_pos i) (appendixCovExact_diag_pos j),
    one_pow, appendixCovExact_eq]
  fin_cases i <;> fin_cases j <;> norm_num

/-- At threshold `appendixTau7 = 1`, `corrThresholdMatrix appendixCovExact appendixTau7` zeroes
every entry (including the diagonal). -/
theorem appendixThresh7_eq_zero :
    corrThresholdMatrix appendixCovExact appendixTau7 = 0 := by
  ext i j
  rw [corrThresholdMatrix_appendixCovExact_apply, Matrix.zero_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦
    False.elim (hnot (abs_covToCorr_appendixCovExact_le_tau7 i j))

/-- At threshold `appendixTau7 = 1`, `corrThresholdMatrix appendixCovExact appendixTau7` is the zero
matrix and hence positive semidefinite. -/
theorem posSemidef_appendixThresh7 :
    (corrThresholdMatrix appendixCovExact appendixTau7).PosSemidef := by
  rw [appendixThresh7_eq_zero]
  exact Matrix.PosSemidef.zero

/-- Printed two-decimal `4 × 4` covariance matrix `S_print` obtained by rounding `appendixCovExact`
entrywise. -/
noncomputable def appendixCovPrinted : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 137 / 100 | 0, 1 => 27 / 100  | 0, 2 => -8 / 100  | 0, 3 => -47 / 100
    | 1, 0 => 27 / 100  | 1, 1 => 112 / 100 | 1, 2 => 125 / 100 | 1, 3 => 93 / 100
    | 2, 0 => -8 / 100  | 2, 1 => 125 / 100 | 2, 2 => 159 / 100 | 2, 3 => 121 / 100
    | 3, 0 => -47 / 100 | 3, 1 => 93 / 100  | 3, 2 => 121 / 100 | 3, 3 => 114 / 100
    | _, _ => 0

/-- `appendixCovPrinted` is symmetric. -/
theorem isSymm_appendixCovPrinted : appendixCovPrinted.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [appendixCovPrinted]

/-- Counterexample to positive semidefiniteness of the printed two-decimal matrix
`appendixCovPrinted`: evaluating on `![2, -4, 1, 3]` gives `-9 / 100 < 0`. -/
theorem not_posSemidef_appendixCovPrinted :
    let v : Fin 4 → ℝ := ![2, -4, 1, 3]
    v ⬝ᵥ (appendixCovPrinted *ᵥ v) = -9 / 100 ∧ ¬ appendixCovPrinted.PosSemidef := by
  intro v
  have hquad : v ⬝ᵥ (appendixCovPrinted *ᵥ v) = -9 / 100 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, appendixCovPrinted, Matrix.of_apply,
      v]
    norm_num
  refine ⟨hquad, fun hpsd ↦ ?_⟩
  have hnn : 0 ≤ v ⬝ᵥ (appendixCovPrinted *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  linarith [hquad]

end AppendixExample

/-! ### 3. Section 4 Tables Numerical Consistency -/

section NumericalTableConsistency

/-- MATLAB-style `linspace(x, y, n)` finite set of `n` evenly spaced points between `x` and `y`:
`{x + k * ((y - x) / (n - 1)) | k < n}`. -/
noncomputable def matlabLinspace (x y : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range n).image fun k : ℕ ↦ x + (k : ℝ) * ((y - x) / ((n - 1 : ℕ) : ℝ))

lemma matlabLinspace_def (x y : ℝ) (n : ℕ) :
    matlabLinspace x y n =
      (Finset.range n).image fun k : ℕ ↦ x + (k : ℝ) * ((y - x) / ((n - 1 : ℕ) : ℝ)) := by rfl

/-- Union of the nine `linspace` segments defining the `λ` grid in Table 1.
-/
noncomputable def table1LambdaGrid (maxLambda : ℝ) : Finset ℝ :=
  matlabLinspace 0 1 121 ∪
    matlabLinspace 1 2 61 ∪
    matlabLinspace 2 4 51 ∪
    matlabLinspace 4 7 61 ∪
    matlabLinspace 7 20 61 ∪
    matlabLinspace 21 60 81 ∪
    matlabLinspace 60 100 51 ∪
    matlabLinspace 100 200 71 ∪
    matlabLinspace 200 maxLambda 81

lemma table1LambdaGrid_def (maxLambda : ℝ) :
    table1LambdaGrid maxLambda =
      matlabLinspace 0 1 121 ∪
        matlabLinspace 1 2 61 ∪
        matlabLinspace 2 4 51 ∪
        matlabLinspace 4 7 61 ∪
        matlabLinspace 7 20 61 ∪
        matlabLinspace 21 60 81 ∪
        matlabLinspace 60 100 51 ∪
        matlabLinspace 100 200 71 ∪
        matlabLinspace 200 maxLambda 81 := by rfl

private lemma card_matlabLinspace_of_lt (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 2 ≤ n) :
    (matlabLinspace a b n).card = n := by
  rw [matlabLinspace_def, Finset.card_image_of_injective, Finset.card_range]
  intro k₁ k₂ hk
  have hstep : (b - a) / ((n - 1 : ℕ) : ℝ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hab.ne') (Nat.cast_ne_zero.mpr (by omega))
  exact Nat.cast_injective (mul_right_cancel₀ hstep (add_left_cancel hk))

private lemma mem_matlabLinspace_Icc (a b : ℝ) (hab : a ≤ b) (n : ℕ) (hn : 2 ≤ n)
    {z : ℝ} (hz : z ∈ matlabLinspace a b n) :
    a ≤ z ∧ z ≤ b := by
  rw [matlabLinspace_def, Finset.mem_image] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  rw [Finset.mem_range] at hk
  have hden_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep_nn : 0 ≤ (b - a) / ((n - 1 : ℕ) : ℝ) :=
    div_nonneg (sub_nonneg.mpr hab) hden_pos.le
  have hk_le : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ n - 1)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep_nn), ?_⟩
  have hmul : (k : ℝ) * ((b - a) / ((n - 1 : ℕ) : ℝ)) ≤
      ((n - 1 : ℕ) : ℝ) * ((b - a) / ((n - 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right hk_le hstep_nn
  rw [mul_div_cancel₀ _ hden_pos.ne'] at hmul
  linarith

private lemma left_mem_matlabLinspace (a b : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    a ∈ matlabLinspace a b n := by
  rw [matlabLinspace_def, Finset.mem_image]
  have hpos : 0 < n := by omega
  refine ⟨0, Finset.mem_range.mpr hpos, ?_⟩
  simp

private lemma right_mem_matlabLinspace (a b : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    b ∈ matlabLinspace a b n := by
  rw [matlabLinspace_def, Finset.mem_image]
  have hlt : n - 1 < n := by omega
  refine ⟨n - 1, Finset.mem_range.mpr hlt, ?_⟩
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hsub, mul_div_cancel₀ _ hden]
  ring

private lemma union_matlabLinspace_step {A : Finset ℝ} (b c : ℝ) (n : ℕ)
    (hA_le : ∀ z ∈ A, z ≤ b) (hb_mem : b ∈ A) (hbc : b < c) (hn : 2 ≤ n) :
    (A ∪ matlabLinspace b c n).card = A.card + n - 1 ∧
      (∀ z ∈ A ∪ matlabLinspace b c n, z ≤ c) ∧
      c ∈ A ∪ matlabLinspace b c n := by
  have hinter : A ∩ matlabLinspace b c n = {b} := by
    ext z
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzA, hzB⟩
      have h1 : z ≤ b := hA_le z hzA
      have h2 : b ≤ z := (mem_matlabLinspace_Icc b c hbc.le n hn hzB).1
      linarith
    · intro hzb
      rw [hzb]
      exact ⟨hb_mem, left_mem_matlabLinspace b c n hn⟩
  have hcard_un := Finset.card_union_add_card_inter A (matlabLinspace b c n)
  rw [hinter, Finset.card_singleton, card_matlabLinspace_of_lt b c hbc n hn] at hcard_un
  refine ⟨by omega, ?_, Finset.mem_union_right A (right_mem_matlabLinspace b c n hn)⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hzA | hzB
  · exact (hA_le z hzA).trans hbc.le
  · exact (mem_matlabLinspace_Icc b c hbc.le n hn hzB).2

private lemma union_matlabLinspace_disjoint_step {A : Finset ℝ} (a b c : ℝ) (n : ℕ)
    (hA_le : ∀ z ∈ A, z ≤ a) (hab : a < b) (hbc : b < c) (hn : 2 ≤ n) :
    (A ∪ matlabLinspace b c n).card = A.card + n ∧
      (∀ z ∈ A ∪ matlabLinspace b c n, z ≤ c) ∧
      c ∈ A ∪ matlabLinspace b c n := by
  have hdisj : Disjoint A (matlabLinspace b c n) := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have h1 : z ≤ a := hA_le z hzA
    have h2 : b ≤ z := (mem_matlabLinspace_Icc b c hbc.le n hn hzB).1
    linarith
  have hcard_un := Finset.card_union_of_disjoint hdisj
  rw [card_matlabLinspace_of_lt b c hbc n hn] at hcard_un
  refine ⟨hcard_un, ?_, Finset.mem_union_right A (right_mem_matlabLinspace b c n hn)⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hzA | hzB
  · exact (hA_le z hzA).trans (hab.trans hbc).le
  · exact (mem_matlabLinspace_Icc b c hbc.le n hn hzB).2

/-- For any `200 < maxLambda`, the union `table1LambdaGrid maxLambda` of the nine `linspace`
segments in Table 1 contains `632` distinct points. -/
theorem table1_lambda_grid_count_eq {maxLambda : ℝ} (hmax : 200 < maxLambda) :
    (table1LambdaGrid maxLambda).card = 632 := by
  have s1_card : (matlabLinspace 0 1 121).card = 121 :=
    card_matlabLinspace_of_lt 0 1 (by norm_num) 121 (by decide)
  have s1_le : ∀ z ∈ matlabLinspace 0 1 121, z ≤ 1 := fun z hz ↦
    (mem_matlabLinspace_Icc 0 1 (by norm_num) 121 (by decide) hz).2
  have s1_mem : (1 : ℝ) ∈ matlabLinspace 0 1 121 :=
    right_mem_matlabLinspace 0 1 121 (by decide)
  obtain ⟨s2_card, s2_le, s2_mem⟩ :=
    union_matlabLinspace_step 1 2 61 s1_le s1_mem (by norm_num) (by decide)
  obtain ⟨s3_card, s3_le, s3_mem⟩ :=
    union_matlabLinspace_step 2 4 51 s2_le s2_mem (by norm_num) (by decide)
  obtain ⟨s4_card, s4_le, s4_mem⟩ :=
    union_matlabLinspace_step 4 7 61 s3_le s3_mem (by norm_num) (by decide)
  obtain ⟨s5_card, s5_le, s5_mem⟩ :=
    union_matlabLinspace_step 7 20 61 s4_le s4_mem (by norm_num) (by decide)
  obtain ⟨s6_card, s6_le, s6_mem⟩ :=
    union_matlabLinspace_disjoint_step 20 21 60 81 s5_le (by norm_num) (by norm_num) (by decide)
  obtain ⟨s7_card, s7_le, s7_mem⟩ :=
    union_matlabLinspace_step 60 100 51 s6_le s6_mem (by norm_num) (by decide)
  obtain ⟨s8_card, s8_le, s8_mem⟩ :=
    union_matlabLinspace_step 100 200 71 s7_le s7_mem (by norm_num) (by decide)
  obtain ⟨s9_card, _, _⟩ :=
    union_matlabLinspace_step 200 maxLambda 81 s8_le s8_mem hmax (by decide)
  rw [table1LambdaGrid_def]
  omega

/-- Exact consistency among the reduced matrix sizes (`82`, `128`), confusion-matrix row and column
totals (`65` Class 1 and `309` Class 0 out of `374` stocks) in `lpConfusionMatrix` and
`lstmConfusionMatrix`, and reported class percentages (`17.38%` and `82.62%`). -/
theorem table456_counts_and_proportions :
    lpConfusionMatrix.predPosTotal = 82 ∧
      lstmConfusionMatrix.predPosTotal = 128 ∧
      lpConfusionMatrix.posTotal = 65 ∧
      lstmConfusionMatrix.posTotal = 65 ∧
      lpConfusionMatrix.negTotal = 309 ∧
      lstmConfusionMatrix.negTotal = 309 ∧
      lpConfusionMatrix.total = 374 ∧
      lstmConfusionMatrix.total = 374 ∧
      (17375 : ℝ) / 100000 < (lpConfusionMatrix.posTotal : ℝ) / (lpConfusionMatrix.total : ℝ) ∧
      (lpConfusionMatrix.posTotal : ℝ) / (lpConfusionMatrix.total : ℝ) < 17385 / 100000 ∧
      (82615 : ℝ) / 100000 < (lpConfusionMatrix.negTotal : ℝ) / (lpConfusionMatrix.total : ℝ) ∧
      (lpConfusionMatrix.negTotal : ℝ) / (lpConfusionMatrix.total : ℝ) < 82625 / 100000 := by
  have h1 : lpConfusionMatrix.predPosTotal = 82 := by
    simp [ConfusionMatrix.predPosTotal_def]
  have h2 : lstmConfusionMatrix.predPosTotal = 128 := by
    simp [ConfusionMatrix.predPosTotal_def]
  have h3 : lpConfusionMatrix.posTotal = 65 := by
    simp [ConfusionMatrix.posTotal_def]
  have h4 : lstmConfusionMatrix.posTotal = 65 := by
    simp [ConfusionMatrix.posTotal_def]
  have h5 : lpConfusionMatrix.negTotal = 309 := by
    simp [ConfusionMatrix.negTotal_def]
  have h6 : lstmConfusionMatrix.negTotal = 309 := by
    simp [ConfusionMatrix.negTotal_def]
  have h7 : lpConfusionMatrix.total = 374 := by
    simp [ConfusionMatrix.total_def]
  have h8 : lstmConfusionMatrix.total = 374 := by
    simp [ConfusionMatrix.total_def]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [h3, h5, h7]
      norm_num

end NumericalTableConsistency

attribute [nolint defsWithUnderscore]
  appendixPriceMatrix appendixReturnsExact appendixCovExact appendixNullVec
  appendixTau1 appendixTau2 appendixTau3 appendixTau4 appendixTau5 appendixTau6 appendixTau7
  appendixCovPrinted matlabLinspace table1LambdaGrid

end Papers.arxiv_2306_12639
