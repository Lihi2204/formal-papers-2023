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
# End-to-End Joint Intended-Domain Portfolio Optimization Pipeline Witness

This module formalizes an end-to-end joint intended-domain pipeline witness for Buhler and
Benson, *"Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
Sparsification"* (`arXiv:2306.12639v1`), under standard Lean axioms:

1. **Positive prices, returns, and covariance** (`jointPriceMatrix`, `jointReturnsMatrix`,
   `jointMean`, `jointDeviationSpec`, `jointCov`, `posDef_jointCov`).
2. **Markowitz optimality** (`jointOptWeights = ![1/2, 1/2, 0, 0]` at `λ = 1`,
   `isMarkowitzOptimal_jointOptWeights`, `isMarkowitzOptimal_joint_unique`,
   `isFrontierAsset_joint_0_1`).
3. **Vanderbei `L¹`-MAD LP frontier** (`isLPFrontierAsset_joint_0`, `isLPFrontierAsset_joint_1`,
   `joint_lp_omits_asset2_of_pos`).
4. **LSTM classifier and L2-regularized Adam step** (`jointLstmTrainInput`,
   `jointLstmClassifier_loss_nonneg`, `joint_adamStep_regularity` on the `38`-parameter space
   `Fin sampleLstmClassifier2.paramCount → ℝ`).
5. **Predicted-support dimension reduction** (`jointPredYHat`, `predictedSupport_jointPredYHat`,
   `markowitzVal_joint_reduced_eq`, `markowitzVal_joint_omitted_active_lt`).
6. **Correlation thresholding and partial completion** (`jointCov_diag_pos`,
   `joint_sparsification_and_completion`, `not_posSemidef_jointThresh70`, `posDef_jointPartial70`,
   `existsUnique_isMarkowitzOptimal_jointPartial70`).

## Source correspondence

- `main.tex` (`arXiv:2306.12639v1`): Sections 1, 2.1–2.3, 3, 4.1–4.2, and Appendix A.1.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2306_12639

open Matrix Optimization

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

private lemma corrThresholdMatrix_apply_eq_ite_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) {tau : ℝ} (htau : 0 ≤ tau) (i j : ι)
    (hi : 0 < cov i i) (hj : 0 < cov j j) :
    corrThresholdMatrix cov tau i j =
      if cov i j ^ 2 ≤ tau ^ 2 * (cov i i * cov j j) then 0 else cov i j := by
  classical
  rw [corrThresholdMatrix_apply]
  have hsq : Matrix.covToCorr cov i j ^ 2 = cov i j ^ 2 / (cov i i * cov j j) := by
    rw [Matrix.covToCorr_apply, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hi.le,
      Real.sq_sqrt hj.le, div_eq_mul_inv]
    ring
  have hiff : (-tau ≤ Matrix.covToCorr cov i j ∧ Matrix.covToCorr cov i j ≤ tau) ↔
      cov i j ^ 2 ≤ tau ^ 2 * (cov i i * cov j j) := by
    rw [← abs_le, ← sq_le_sq₀ (abs_nonneg _) htau, sq_abs, hsq, div_le_iff₀ (mul_pos hi hj)]
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ### 1. Positive Prices, Derived Returns, and Sample Covariance -/

section PricesReturnsAndCovariance

/-- Expected return vector `μ` for the four-asset joint pipeline witness. -/
noncomputable def jointMean : Fin 4 → ℝ :=
  ![9 / 40, 23 / 100, 1 / 20, 1 / 20]

lemma jointMean_def : jointMean = ![9 / 40, 23 / 100, 1 / 20, 1 / 20] := by rfl

/-- Centered `5 × 4` return deviation matrix `A` (with zero column sums) for the joint pipeline
witness. -/
noncomputable def jointDeviationSpec : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun t j ↦ match t.1, j.1 with
    | 0, 0 => 2 / 10  | 0, 1 => 1 / 10  | 0, 2 => 0       | 0, 3 => 0
    | 1, 0 => -2 / 10 | 1, 1 => 0       | 1, 2 => 0       | 1, 3 => 0
    | 2, 0 => 0       | 2, 1 => 2 / 10  | 2, 2 => 2 / 10  | 2, 3 => 1 / 10
    | 3, 0 => 0       | 3, 1 => -2 / 10 | 3, 2 => -2 / 10 | 3, 3 => -2 / 10
    | 4, 0 => 0       | 4, 1 => -1 / 10 | 4, 2 => 0       | 4, 3 => 1 / 10
    | _, _ => 0

/-- Historical `5 × 4` return matrix `X = 1 ⊗ μ + A` for the joint pipeline witness. -/
noncomputable def jointReturnsMatrix : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun t j ↦ jointMean j + jointDeviationSpec t j

lemma jointReturnsMatrix_def :
    jointReturnsMatrix = Matrix.of fun t j ↦ jointMean j + jointDeviationSpec t j := by rfl

@[simp, grind =]
lemma jointReturnsMatrix_apply (t : Fin 5) (j : Fin 4) :
    jointReturnsMatrix t j = jointMean j + jointDeviationSpec t j := by rfl

/-- Recursive closing-price sequence step generating `jointPriceMatrix`. -/
noncomputable def jointPriceStep : ℕ → Fin 4 → ℝ
  | 0, _ => 100
  | t + 1, j =>
    if h : t < 5 then
      jointPriceStep t j * (1 + jointReturnsMatrix ⟨t, h⟩ j)
    else
      jointPriceStep t j

/-- `6 × 4` strictly positive closing-price matrix `P` starting from `(100, 100, 100, 100)` and
generating `jointReturnsMatrix`. -/
noncomputable def jointPriceMatrix : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun t j ↦ jointPriceStep t.1 j

lemma jointPriceMatrix_def :
    jointPriceMatrix = Matrix.of fun t j ↦ jointPriceStep t.1 j := by rfl

private lemma one_add_jointReturnsMatrix_pos (t : Fin 5) (j : Fin 4) :
    0 < 1 + jointReturnsMatrix t j := by
  fin_cases t <;> fin_cases j <;>
    simp only [jointReturnsMatrix_apply, jointMean, jointDeviationSpec, Matrix.of_apply] <;>
    norm_num

private lemma jointPriceStep_pos (n : ℕ) (j : Fin 4) : 0 < jointPriceStep n j := by
  induction n with
  | zero => norm_num [jointPriceStep]
  | succ k ih =>
    rw [jointPriceStep]
    split_ifs with hk
    · exact mul_pos ih (one_add_jointReturnsMatrix_pos ⟨k, hk⟩ j)
    · exact ih

/-- Every entry of `jointPriceMatrix` is strictly positive. -/
theorem jointPriceMatrix_pos (t : Fin 6) (j : Fin 4) : 0 < jointPriceMatrix t j := by
  exact jointPriceStep_pos t.1 j

/-- `returnsMatrix jointPriceMatrix` recovers `jointReturnsMatrix` exactly. -/
theorem returnsMatrix_jointPriceMatrix : returnsMatrix jointPriceMatrix = jointReturnsMatrix := by
  ext t j
  rw [returnsMatrix_apply]
  have hpos : jointPriceMatrix t.castSucc j ≠ 0 := (jointPriceMatrix_pos t.castSucc j).ne'
  have hsucc : jointPriceMatrix t.succ j =
      jointPriceMatrix t.castSucc j * (1 + jointReturnsMatrix t j) := by
    rw [jointPriceMatrix_def, Matrix.of_apply, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc,
      jointPriceStep]
    split_ifs with h
    · rfl
    · exact False.elim (h t.isLt)
  rw [hsucc]
  field_simp [hpos]
  ring

private lemma jointDeviationSpec_col_sum (j : Fin 4) : ∑ t : Fin 5, jointDeviationSpec t j = 0 := by
  rw [Fin.sum_univ_five]
  fin_cases j <;> simp [jointDeviationSpec] <;> norm_num

/-- `sampleMeanReturns jointReturnsMatrix` equals `jointMean`. -/
theorem sampleMeanReturns_jointReturnsMatrix :
    sampleMeanReturns jointReturnsMatrix = jointMean := by
  ext j
  rw [sampleMeanReturns_apply]
  simp only [jointReturnsMatrix_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, jointDeviationSpec_col_sum, add_zero]
  norm_num

/-- `deviationMatrix jointReturnsMatrix` equals `jointDeviationSpec`. -/
theorem deviationMatrix_jointReturnsMatrix :
    deviationMatrix jointReturnsMatrix = jointDeviationSpec := by
  ext t j
  rw [deviationMatrix_apply, sampleMeanReturns_jointReturnsMatrix, jointReturnsMatrix_apply]
  ring

/-- Exact `4 × 4` sample covariance matrix `jointCov` of `jointReturnsMatrix`. -/
noncomputable def jointCov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 50  | 0, 1 => 1 / 200 | 0, 2 => 0       | 0, 3 => 0
    | 1, 0 => 1 / 200 | 1, 1 => 1 / 40  | 1, 2 => 1 / 50  | 1, 3 => 1 / 80
    | 2, 0 => 0       | 2, 1 => 1 / 50  | 2, 2 => 1 / 50  | 2, 3 => 3 / 200
    | 3, 0 => 0       | 3, 1 => 1 / 80  | 3, 2 => 3 / 200 | 3, 3 => 3 / 200
    | _, _ => 0

/-- `sampleCovMatrix jointReturnsMatrix` equals `jointCov` exactly. -/
theorem sampleCovMatrix_jointReturnsMatrix : sampleCovMatrix jointReturnsMatrix = jointCov := by
  ext i j
  rw [sampleCovMatrix_apply, deviationMatrix_jointReturnsMatrix]
  simp only [Fintype.card_fin, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [jointDeviationSpec, jointCov] <;> norm_num

/-- `jointCov` is symmetric. -/
theorem isSymm_jointCov : jointCov.IsSymm := by
  rw [← sampleCovMatrix_jointReturnsMatrix]
  exact isSymm_sampleCovMatrix jointReturnsMatrix

private lemma portfolioVariance_jointCov (x : Fin 4 → ℝ) :
    portfolioVariance jointCov x =
      (1 / 50) * x 0 ^ 2 + 2 * (1 / 200) * x 0 * x 1 +
      (1 / 40) * x 1 ^ 2 + 2 * (1 / 50) * x 1 * x 2 + 2 * (1 / 80) * x 1 * x 3 +
      (1 / 50) * x 2 ^ 2 + 2 * (3 / 200) * x 2 * x 3 + (3 / 200) * x 3 ^ 2 := by
  rw [portfolioVariance_def]
  rw [fin4_quad_eq jointCov x (1 / 50) (1 / 200) 0 0 (1 / 40) (1 / 50) (1 / 80)
    (1 / 50) (3 / 200) (3 / 200) isSymm_jointCov rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  ring

/-- `jointCov` is positive definite, certified by its `LDLᵀ` pivots `[1/50, 19/800, 3/950, 1/480]`.
-/
theorem posDef_jointCov : jointCov.PosDef := by
  refine posDef_of_sum_four_sq isSymm_jointCov
    (1 / 50) (19 / 800) (3 / 950) (1 / 480)
    (1 / 4) 0 (16 / 19) 0 (10 / 19) (17 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x ↦ ?_
  rw [← portfolioVariance_def, portfolioVariance_jointCov]
  ring

end PricesReturnsAndCovariance

/-! ### 2. Markowitz Optimality and Frontier Activity -/

section MarkowitzOptimality

/-- Optimal Markowitz portfolio `w* = ![1/2, 1/2, 0, 0]` at `λ = 1`. -/
noncomputable def jointOptWeights : Fin 4 → ℝ :=
  ![1 / 2, 1 / 2, 0, 0]

lemma jointOptWeights_def : jointOptWeights = ![1 / 2, 1 / 2, 0, 0] := by rfl

private lemma expectedReturn_jointMean (w : Fin 4 → ℝ) :
    expectedReturn jointMean w =
      (9 / 40) * w 0 + (23 / 100) * w 1 + (1 / 20) * w 2 + (1 / 20) * w 3 := by
  rw [expectedReturn_apply, Fin.sum_univ_four]
  rfl

/-- `jointOptWeights` belongs to `piStdSimplex (Fin 4)`. -/
theorem jointOptWeights_mem_stdSimplex : jointOptWeights ∈ piStdSimplex (Fin 4) := by
  rw [mem_piStdSimplex_iff, isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [jointOptWeights]
  · simp [Fin.sum_univ_four, jointOptWeights]
    norm_num

/-- Exact KKT quadratic-margin identity showing `markowitzObj jointMean jointCov 1 jointOptWeights`
exceeds `markowitzObj jointMean jointCov 1 w` on the affine hyperplane `∑ i, w i = 1` by
`(17/100) * w 2 + (13/80) * w 3 + portfolioVariance jointCov (w - jointOptWeights)`. -/
theorem markowitzObj_jointOptWeights_sub (w : Fin 4 → ℝ) (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    markowitzObj jointMean jointCov 1 jointOptWeights - markowitzObj jointMean jointCov 1 w =
      (17 / 100) * w 2 + (13 / 80) * w 3 + portfolioVariance jointCov (w - jointOptWeights) := by
  have hw0 : w 0 = 1 - w 1 - w 2 - w 3 := by linarith
  rw [markowitzObj_def, markowitzObj_def, expectedReturn_jointMean, expectedReturn_jointMean,
    portfolioVariance_jointCov, portfolioVariance_jointCov, portfolioVariance_jointCov]
  simp only [Pi.sub_apply, jointOptWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [hw0]
  ring

/-- `jointOptWeights` is the unique Markowitz-optimal portfolio for `(jointMean, jointCov, 1)`. -/
theorem isMarkowitzOptimal_jointOptWeights :
    IsMarkowitzOptimal jointMean jointCov 1 jointOptWeights := by
  rw [isMarkowitzOptimal_iff]
  refine ⟨jointOptWeights_mem_stdSimplex, fun w hw ↦ ?_⟩
  have hprob := mem_piStdSimplex_iff.mp hw
  have hsum : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa only [Fin.sum_univ_four] using hprob.sum_eq_one
  have hdiff := markowitzObj_jointOptWeights_sub w hsum
  have hvar : 0 ≤ portfolioVariance jointCov (w - jointOptWeights) :=
    portfolioVariance_nonneg_of_posSemidef posDef_jointCov.posSemidef (w - jointOptWeights)
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 100) (hprob.nonneg 2),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 80) (hprob.nonneg 3)]

/-- Uniqueness characterization of Markowitz optimality at `(jointMean, jointCov, 1)`. -/
theorem isMarkowitzOptimal_joint_unique (w : Fin 4 → ℝ) :
    IsMarkowitzOptimal jointMean jointCov 1 w ↔ w = jointOptWeights := by
  exact ⟨fun hw ↦ eq_of_isMarkowitzOptimal posDef_jointCov zero_lt_one hw
      isMarkowitzOptimal_jointOptWeights,
    fun heq ↦ heq ▸ isMarkowitzOptimal_jointOptWeights⟩

/-- Assets `0` and `1` are both active on the Markowitz efficient frontier for
`(jointMean, jointCov)`. -/
theorem isFrontierAsset_joint_0_1 :
    IsFrontierAsset jointMean jointCov 0 ∧ IsFrontierAsset jointMean jointCov 1 := by
  rw [isFrontierAsset_iff, isFrontierAsset_iff]
  refine ⟨⟨1, zero_le_one, jointOptWeights, isMarkowitzOptimal_jointOptWeights, ?_⟩,
    ⟨1, zero_le_one, jointOptWeights, isMarkowitzOptimal_jointOptWeights, ?_⟩⟩
  · norm_num [jointOptWeights]
  · norm_num [jointOptWeights]

end MarkowitzOptimality

/-! ### 3. Vanderbei `L¹`-MAD LP Frontier -/

section VanderbeiLPFrontier

private lemma lpMadObj_joint_upper (gamma : ℝ) (w : Fin 4 → ℝ) :
    lpMadObj jointMean (deviationMatrix jointReturnsMatrix) gamma (1 / 5) w ≤
      (gamma * (9 / 40) - 2 / 25) * w 0 + (gamma * (23 / 100) - 3 / 25) * w 1 +
        (gamma * (1 / 20) - 2 / 25) * w 2 + (gamma * (1 / 20) - 1 / 25) * w 3 := by
  rw [lpMadObj_def, expectedReturn_jointMean, madRisk_def, deviationMatrix_jointReturnsMatrix]
  have ha0 : (jointDeviationSpec *ᵥ w) 0 ≤ |(jointDeviationSpec *ᵥ w) 0| := le_abs_self _
  have ha1 : -(jointDeviationSpec *ᵥ w) 1 ≤ |(jointDeviationSpec *ᵥ w) 1| := neg_le_abs _
  have ha2 : (jointDeviationSpec *ᵥ w) 2 ≤ |(jointDeviationSpec *ᵥ w) 2| := le_abs_self _
  have ha3 : -(jointDeviationSpec *ᵥ w) 3 ≤ |(jointDeviationSpec *ᵥ w) 3| := neg_le_abs _
  have ha4 : -(jointDeviationSpec *ᵥ w) 4 ≤ |(jointDeviationSpec *ᵥ w) 4| := neg_le_abs _
  have hsum :
      (jointDeviationSpec *ᵥ w) 0 - (jointDeviationSpec *ᵥ w) 1 + (jointDeviationSpec *ᵥ w) 2 -
          (jointDeviationSpec *ᵥ w) 3 - (jointDeviationSpec *ᵥ w) 4 ≤
        ∑ t : Fin 5, |(jointDeviationSpec *ᵥ w) t| := by
    rw [Fin.sum_univ_five]
    linarith
  have hd0 : (jointDeviationSpec *ᵥ w) 0 = (2 / 10) * w 0 + (1 / 10) * w 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd1 : (jointDeviationSpec *ᵥ w) 1 = (-2 / 10) * w 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd2 : (jointDeviationSpec *ᵥ w) 2 =
      (2 / 10) * w 1 + (2 / 10) * w 2 + (1 / 10) * w 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd3 : (jointDeviationSpec *ᵥ w) 3 =
      (-2 / 10) * w 1 + (-2 / 10) * w 2 + (-2 / 10) * w 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd4 : (jointDeviationSpec *ᵥ w) 4 = (-1 / 10) * w 1 + (1 / 10) * w 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hdev_eq :
      (jointDeviationSpec *ᵥ w) 0 - (jointDeviationSpec *ᵥ w) 1 + (jointDeviationSpec *ᵥ w) 2 -
          (jointDeviationSpec *ᵥ w) 3 - (jointDeviationSpec *ᵥ w) 4 =
        (2 / 5) * w 0 + (3 / 5) * w 1 + (2 / 5) * w 2 + (1 / 5) * w 3 := by
    rw [hd0, hd1, hd2, hd3, hd4]
    ring
  rw [hdev_eq] at hsum
  linarith

/-- Asset `0` is active on the Vanderbei `L¹`-MAD frontier at `γ = 1` (witnessed by
`Pi.single 0 1`). -/
theorem isLPFrontierAsset_joint_0 :
    IsLPFrontierAsset jointMean (deviationMatrix jointReturnsMatrix) (1 / 5) 0 := by
  rw [isLPFrontierAsset_iff]
  refine ⟨1, zero_le_one, Pi.single 0 1, ?_, by simp⟩
  rw [isLPMadOptimal_iff]
  refine ⟨single_mem_piStdSimplex 0, fun w hw ↦ ?_⟩
  have hup := lpMadObj_joint_upper 1 w
  have hprob := mem_piStdSimplex_iff.mp hw
  have hsum : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa only [Fin.sum_univ_four] using hprob.sum_eq_one
  have hval0 :
      lpMadObj jointMean (deviationMatrix jointReturnsMatrix) 1 (1 / 5) (Pi.single 0 1) =
        29 / 200 := by
    rw [lpMadObj_def, expectedReturn_jointMean, madRisk_def, deviationMatrix_jointReturnsMatrix]
    simp only [Fin.sum_univ_five, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      jointDeviationSpec, Matrix.of_apply, Pi.single_apply]
    norm_num
  obtain ⟨hw0, hw1, hw2, hw3⟩ : 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ 0 ≤ w 3 :=
    ⟨hprob.nonneg 0, hprob.nonneg 1, hprob.nonneg 2, hprob.nonneg 3⟩
  linarith

/-- Asset `1` is active on the Vanderbei `L¹`-MAD frontier at `γ = 10` (witnessed by
`Pi.single 1 1`). -/
theorem isLPFrontierAsset_joint_1 :
    IsLPFrontierAsset jointMean (deviationMatrix jointReturnsMatrix) (1 / 5) 1 := by
  rw [isLPFrontierAsset_iff]
  refine ⟨10, by norm_num, Pi.single 1 1, ?_, by simp⟩
  rw [isLPMadOptimal_iff]
  refine ⟨single_mem_piStdSimplex 1, fun w hw ↦ ?_⟩
  have hup := lpMadObj_joint_upper 10 w
  have hprob := mem_piStdSimplex_iff.mp hw
  have hsum : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa only [Fin.sum_univ_four] using hprob.sum_eq_one
  have hval1 :
      lpMadObj jointMean (deviationMatrix jointReturnsMatrix) 10 (1 / 5) (Pi.single 1 1) =
        109 / 50 := by
    rw [lpMadObj_def, expectedReturn_jointMean, madRisk_def, deviationMatrix_jointReturnsMatrix]
    simp only [Fin.sum_univ_five, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      jointDeviationSpec, Matrix.of_apply, Pi.single_apply]
    norm_num
  obtain ⟨hw0, hw1, hw2, hw3⟩ : 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ 0 ≤ w 3 :=
    ⟨hprob.nonneg 0, hprob.nonneg 1, hprob.nonneg 2, hprob.nonneg 3⟩
  linarith

/-- Asset `2` has zero weight in every Vanderbei `L¹`-MAD optimal portfolio for
`(jointMean, deviationMatrix jointReturnsMatrix, 1 / 5)` whenever `γ > 0`. -/
theorem joint_lp_omits_asset2_of_pos :
    ∀ gamma : ℝ, 0 < gamma →
      ∀ w, IsLPMadOptimal jointMean (deviationMatrix jointReturnsMatrix) gamma (1 / 5) w →
        w 2 = 0 := by
  intro gamma hgamma w hw
  rw [isLPMadOptimal_iff] at hw
  by_contra hw2_ne
  have hprob := mem_piStdSimplex_iff.mp hw.1
  have hw0 : 0 ≤ w 0 := hprob.nonneg 0
  have hw1 : 0 ≤ w 1 := hprob.nonneg 1
  have hw2 : 0 ≤ w 2 := hprob.nonneg 2
  have hw3 : 0 ≤ w 3 := hprob.nonneg 3
  have hw2_pos : 0 < w 2 := lt_of_le_of_ne hw2 (Ne.symm hw2_ne)
  let w' : Fin 4 → ℝ := ![w 0 + w 2, w 1, 0, w 3]
  have hw' : w' ∈ piStdSimplex (Fin 4) := by
    rw [mem_piStdSimplex_iff, isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact add_nonneg hw0 hw2
      · exact hw1
      · exact le_rfl
      · exact hw3
    · have hsum := hprob.sum_eq_one
      simp only [Fin.sum_univ_four, w', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hsum ⊢
      linarith
  have hexp : expectedReturn jointMean w' = expectedReturn jointMean w + (7 / 40) * w 2 := by
    rw [expectedReturn_jointMean, expectedReturn_jointMean]
    simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hd0 : (jointDeviationSpec *ᵥ w) 0 = (2 / 10) * w 0 + (1 / 10) * w 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd1 : (jointDeviationSpec *ᵥ w) 1 = (-2 / 10) * w 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd2 : (jointDeviationSpec *ᵥ w) 2 =
      (2 / 10) * w 1 + (2 / 10) * w 2 + (1 / 10) * w 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd3 : (jointDeviationSpec *ᵥ w) 3 =
      (-2 / 10) * w 1 + (-2 / 10) * w 2 + (-2 / 10) * w 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd4 : (jointDeviationSpec *ᵥ w) 4 = (-1 / 10) * w 1 + (1 / 10) * w 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd0' : (jointDeviationSpec *ᵥ w') 0 = (2 / 10) * (w 0 + w 2) + (1 / 10) * w 1 := by
    simp [w', Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd1' : (jointDeviationSpec *ᵥ w') 1 = (-2 / 10) * (w 0 + w 2) := by
    simp [w', Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd2' : (jointDeviationSpec *ᵥ w') 2 = (2 / 10) * w 1 + (1 / 10) * w 3 := by
    simp [w', Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd3' : (jointDeviationSpec *ᵥ w') 3 = (-2 / 10) * w 1 + (-2 / 10) * w 3 := by
    simp [w', Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have hd4' : (jointDeviationSpec *ᵥ w') 4 = (-1 / 10) * w 1 + (1 / 10) * w 3 := by
    simp [w', Matrix.mulVec, dotProduct, Fin.sum_univ_four, jointDeviationSpec]
  have ha0 : |(jointDeviationSpec *ᵥ w) 0| = (2 / 10) * w 0 + (1 / 10) * w 1 := by
    rw [hd0, abs_of_nonneg (by linarith)]
  have ha1 : |(jointDeviationSpec *ᵥ w) 1| = (2 / 10) * w 0 := by
    rw [hd1, abs_of_nonpos (by linarith)]
    ring
  have ha2 : |(jointDeviationSpec *ᵥ w) 2| = (2 / 10) * w 1 + (2 / 10) * w 2 + (1 / 10) * w 3 := by
    rw [hd2, abs_of_nonneg (by linarith)]
  have ha3 : |(jointDeviationSpec *ᵥ w) 3| = (2 / 10) * w 1 + (2 / 10) * w 2 + (2 / 10) * w 3 := by
    rw [hd3, abs_of_nonpos (by linarith)]
    ring
  have ha0' : |(jointDeviationSpec *ᵥ w') 0| = (2 / 10) * (w 0 + w 2) + (1 / 10) * w 1 := by
    rw [hd0', abs_of_nonneg (by linarith)]
  have ha1' : |(jointDeviationSpec *ᵥ w') 1| = (2 / 10) * (w 0 + w 2) := by
    rw [hd1', abs_of_nonpos (by linarith)]
    ring
  have ha2' : |(jointDeviationSpec *ᵥ w') 2| = (2 / 10) * w 1 + (1 / 10) * w 3 := by
    rw [hd2', abs_of_nonneg (by linarith)]
  have ha3' : |(jointDeviationSpec *ᵥ w') 3| = (2 / 10) * w 1 + (2 / 10) * w 3 := by
    rw [hd3', abs_of_nonpos (by linarith)]
    ring
  have ha4' : |(jointDeviationSpec *ᵥ w') 4| = |(jointDeviationSpec *ᵥ w) 4| := by
    rw [hd4', hd4]
  have hmad : madRisk (deviationMatrix jointReturnsMatrix) w' =
      madRisk (deviationMatrix jointReturnsMatrix) w := by
    rw [madRisk_def, madRisk_def, deviationMatrix_jointReturnsMatrix, Fin.sum_univ_five,
      Fin.sum_univ_five, ha0, ha1, ha2, ha3, ha0', ha1', ha2', ha3', ha4']
    ring
  have hle := hw.2 w' hw'
  rw [lpMadObj_def, lpMadObj_def, hexp, hmad] at hle
  have hlt : 0 < gamma * ((7 / 40) * w 2) :=
    mul_pos hgamma (mul_pos (by norm_num) hw2_pos)
  linarith

end VanderbeiLPFrontier

/-! ### 4. LSTM Classifier Evaluation and Adam Optimization Regularity -/

section LstmAndAdamPipeline

/-- Single-asset training sequence extracted from `trainReturns jointReturnsMatrix 2 (by decide)`
as input to `sampleLstmClassifier2`. -/
noncomputable def jointLstmTrainInput (j : Fin 4) : Fin 2 → Fin 1 → ℝ :=
  fun r _ ↦ trainReturns jointReturnsMatrix 2 (by decide) r j

lemma jointLstmTrainInput_def (j : Fin 4) :
    jointLstmTrainInput j = fun r _ ↦ trainReturns jointReturnsMatrix 2 (by decide) r j := by rfl

/-- Evaluating `sampleLstmClassifier2` on each stock's `trainReturns` sequence yields strictly
positive class probabilities summing to `1` and nonnegative weighted cross-entropy loss against
the `lpFrontierTarget` class labels. -/
theorem jointLstmClassifier_loss_nonneg (j : Fin 4) :
    let yTarget : Fin 2 → ℝ := fun k ↦
      if k = 0 then
        1 - lpFrontierTarget jointMean (deviationMatrix jointReturnsMatrix) (1 / 5) j
      else
        lpFrontierTarget jointMean (deviationMatrix jointReturnsMatrix) (1 / 5) j
    let beta : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
    (∀ k : Fin 2, 0 < sampleLstmClassifier2.probs (jointLstmTrainInput j) k) ∧
      ∑ k : Fin 2, sampleLstmClassifier2.probs (jointLstmTrainInput j) k = 1 ∧
      0 ≤ weightedCrossEntropyLoss 4 beta yTarget
        (sampleLstmClassifier2.probs (jointLstmTrainInput j)) := by
  intro yTarget beta
  have hbeta : ∀ k : Fin 2, 0 ≤ beta k := fun k ↦ by
    fin_cases k <;> norm_num [beta]
  have hy : ∀ k : Fin 2, 0 ≤ yTarget k := by
    intro k
    by_cases hasset : IsLPFrontierAsset jointMean (deviationMatrix jointReturnsMatrix) (1 / 5) j
    · have ht1 : lpFrontierTarget jointMean (deviationMatrix jointReturnsMatrix) (1 / 5) j = 1 :=
        (lpFrontierTarget_eq_one_iff _ _ _ _).mpr hasset
      fin_cases k <;> norm_num [yTarget, ht1]
    · have ht0 : lpFrontierTarget jointMean (deviationMatrix jointReturnsMatrix) (1 / 5) j = 0 :=
        (lpFrontierTarget_eq_zero_iff _ _ _ _).mpr hasset
      fin_cases k <;> norm_num [yTarget, ht0]
  exact ⟨fun k ↦ sampleLstmClassifier2.probs_pos (by decide) (jointLstmTrainInput j) k,
    sampleLstmClassifier2.sum_probs_eq_one (by decide) (jointLstmTrainInput j),
    weightedCrossEntropyLoss_probs_nonneg sampleLstmClassifier2 (by decide) (by norm_num) hbeta hy
      (jointLstmTrainInput j)⟩

private noncomputable def jointLstmParamVec : Fin sampleLstmClassifier2.paramCount → ℝ :=
  fun i ↦
    have hi : i.1 < 38 :=
      lt_of_lt_of_eq i.isLt (by rw [sampleLstmClassifier2.paramCount_eq])
    if h32 : i.1 < 32 then
      let g := match i.1 / 8 with
        | 0 => sampleLstmClassifier2.lstm.inputGate
        | 1 => sampleLstmClassifier2.lstm.forgetGate
        | 2 => sampleLstmClassifier2.lstm.cellGate
        | _ => sampleLstmClassifier2.lstm.outputGate
      let r := i.1 % 8
      if r = 0 then g.inWeight 0 0 else if r = 1 then g.inWeight 1 0
      else if hr : r < 6 then g.recWeight ⟨(r - 2) / 2, by omega⟩ ⟨(r - 2) % 2, by omega⟩
      else g.bias ⟨r - 6, by omega⟩
    else
      let r := i.1 - 32
      if hr : r < 4 then sampleLstmClassifier2.head.weight ⟨r / 2, by omega⟩ ⟨r % 2, by omega⟩
      else sampleLstmClassifier2.head.bias ⟨r - 4, by omega⟩

/-- Regularity and one-step L2-regularized Adam update bound on the
`sampleLstmClassifier2.paramCount` (`= 38`) parameter space under `paperAdamParams` and
`l2RegGrad paperAdamL2Reg`. -/
theorem joint_adamStep_regularity :
    sampleLstmClassifier2.paramCount = 38 ∧
      paperAdamParams.IsAdmissible ∧
      (∀ (θ₀ g : Fin sampleLstmClassifier2.paramCount → ℝ)
          (i : Fin sampleLstmClassifier2.paramCount),
        let st₁ := Optimization.adamStep paperAdamParams (Optimization.AdamState.init θ₀)
          (l2RegGrad paperAdamL2Reg g θ₀)
        st₁.step = 1 ∧
          0 ≤ st₁.secondMoment i ∧
          0 ≤ Optimization.adamSecondMomentHat paperAdamParams st₁ i ∧
          0 < Real.sqrt (Optimization.adamSecondMomentHat paperAdamParams st₁ i) +
            paperAdamParams.eps ∧
          |st₁.params i - θ₀ i| < paperAdamParams.lr) ∧
      (∃ (θ₀ g : Fin sampleLstmClassifier2.paramCount → ℝ),
        θ₀ ≠ 0 ∧
          l2RegGrad paperAdamL2Reg g θ₀ ≠ g ∧
          let st₁ := Optimization.adamStep paperAdamParams (Optimization.AdamState.init θ₀)
            (l2RegGrad paperAdamL2Reg g θ₀)
          st₁.params ≠ θ₀ ∧
            ∀ i : Fin sampleLstmClassifier2.paramCount,
              |st₁.params i - θ₀ i| < paperAdamParams.lr) := by
  refine ⟨sampleLstmClassifier2.paramCount_eq, paperAdamParams_isAdmissible, ?_, ?_⟩
  · intro θ₀ g i
    refine ⟨rfl,
      Optimization.adamStep_secondMoment_nonneg paperAdamParams
        (Optimization.AdamState.init θ₀) (l2RegGrad paperAdamL2Reg g θ₀) i
        paperAdamParams_isAdmissible.beta2_nonneg
        paperAdamParams_isAdmissible.beta2_lt_one.le (by simp),
      Optimization.adamSecondMomentHat_adamStep_nonneg paperAdamParams
        (Optimization.AdamState.init θ₀) (l2RegGrad paperAdamL2Reg g θ₀) i
        paperAdamParams_isAdmissible.beta2_nonneg
        paperAdamParams_isAdmissible.beta2_lt_one (by simp),
      Optimization.sqrt_adamSecondMomentHat_add_eps_pos paperAdamParams _ i
        paperAdamParams_isAdmissible.eps_pos,
      abs_adamStep_init_paperAdam_lt θ₀ g i⟩
  · let i₀ : Fin sampleLstmClassifier2.paramCount :=
      ⟨0, by rw [sampleLstmClassifier2.paramCount_eq]; norm_num⟩
    have hval : jointLstmParamVec i₀ = 1 := by
      simp [jointLstmParamVec, i₀, sampleLstmClassifier2_def]
    refine ⟨jointLstmParamVec, fun _ ↦ 1, ?_, ?_, ?_,
      fun i ↦ abs_adamStep_init_paperAdam_lt jointLstmParamVec (fun _ ↦ 1) i⟩
    · intro h
      have h0 := congrFun h i₀
      rw [hval] at h0
      norm_num at h0
    · intro h
      have h0 := congrFun h i₀
      rw [l2RegGrad_apply, paperAdamL2Reg_def, hval] at h0
      norm_num at h0
    · intro h
      have h0 := congrFun h i₀
      rw [Optimization.adamStep_init_params paperAdamParams jointLstmParamVec
        (l2RegGrad paperAdamL2Reg (fun _ ↦ 1) jointLstmParamVec) i₀
        (by norm_num [paperAdamParams_def]) (by norm_num [paperAdamParams_def]),
        l2RegGrad_apply, paperAdamL2Reg_def, paperAdamParams_lr, paperAdamParams_eps, hval] at h0
      norm_num at h0

end LstmAndAdamPipeline

/-! ### 5. Predicted-Support Dimension Reduction -/

section DimensionReductionWitness

/-- Binary prediction vector `![1, 1, 0, 0]` retaining assets `{0, 1}`. -/
def jointPredYHat : Fin 4 → ℝ := ![1, 1, 0, 0]

lemma jointPredYHat_def : jointPredYHat = ![1, 1, 0, 0] := by rfl

/-- `predictedSupport jointPredYHat` equals `{0, 1}`. -/
theorem predictedSupport_jointPredYHat : predictedSupport jointPredYHat = {0, 1} := by
  ext i
  rw [mem_predictedSupport_iff]
  fin_cases i <;> simp [jointPredYHat]

/-- Reducing `(jointMean, jointCov)` onto `predictedSupport jointPredYHat = {0, 1}` preserves
Markowitz optimality of `jointOptWeights` and exact optimal value `171 / 800`. -/
theorem markowitzVal_joint_reduced_eq :
    Nonempty {i : Fin 4 // i ∈ predictedSupport jointPredYHat} ∧
      IsMarkowitzOptimal (reducedMean jointMean (predictedSupport jointPredYHat))
        (reducedCov jointCov (predictedSupport jointPredYHat)) 1
        (restrictPortfolio (predictedSupport jointPredYHat) jointOptWeights) ∧
      markowitzVal (reducedMean jointMean (predictedSupport jointPredYHat))
        (reducedCov jointCov (predictedSupport jointPredYHat)) 1 =
        markowitzVal jointMean jointCov 1 ∧
      markowitzVal jointMean jointCov 1 = 171 / 800 ∧
      ∀ uStar,
        IsMarkowitzOptimal (reducedMean jointMean (predictedSupport jointPredYHat))
            (reducedCov jointCov (predictedSupport jointPredYHat)) 1 uStar →
          IsMarkowitzOptimal jointMean jointCov 1
            (embedPortfolio (predictedSupport jointPredYHat) uStar) := by
  have hsupp : ∀ i : Fin 4, jointOptWeights i ≠ 0 → jointPredYHat i ≠ 0 := by
    intro i hi
    fin_cases i <;> simp [jointOptWeights, jointPredYHat] at hi ⊢
  obtain ⟨hne, hred, hval, hemb⟩ :=
    markowitzVal_reduced_predictedSupport_eq isMarkowitzOptimal_jointOptWeights hsupp
  have hval_exact : markowitzVal jointMean jointCov 1 = 171 / 800 := by
    rw [← isMarkowitzOptimal_jointOptWeights.markowitzObj_eq_markowitzVal, markowitzObj_def,
      expectedReturn_jointMean, portfolioVariance_jointCov]
    simp only [jointOptWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hne, hred, hval, hval_exact, hemb⟩

/-- Omitting active asset `1` (`S' = {0}`) strictly decreases the Markowitz optimal value relative
to `markowitzVal jointMean jointCov 1`. -/
theorem markowitzVal_joint_omitted_active_lt :
    let S' : Finset (Fin 4) := {0}
    Nonempty {i : Fin 4 // i ∈ S'} ∧
      markowitzVal (reducedMean jointMean S') (reducedCov jointCov S') 1 <
        markowitzVal jointMean jointCov 1 := by
  intro S'
  have hne : Nonempty {i : Fin 4 // i ∈ S'} := ⟨⟨0, by decide⟩⟩
  refine ⟨hne, markowitzVal_reduced_lt_of_omitted_active posDef_jointCov zero_lt_one
    isMarkowitzOptimal_jointOptWeights ⟨1, by decide, by norm_num [jointOptWeights]⟩⟩

end DimensionReductionWitness

/-! ### 6. Correlation Thresholding and Partial Matrix Completion -/

section SparsificationAndCompletionWitness

/-- Every diagonal variance of `jointCov` is strictly positive. -/
theorem jointCov_diag_pos (i : Fin 4) : 0 < jointCov i i := by
  fin_cases i <;> norm_num [jointCov]

private noncomputable def jointThresh70Spec : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
        (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2)
    then jointCov i j else 0

private lemma jointThresh70_eq_spec :
    corrThresholdMatrix jointCov (7 / 10) = jointThresh70Spec := by
  ext i j
  rw [corrThresholdMatrix_apply_eq_ite_sq jointCov (by norm_num) i j
    (jointCov_diag_pos i) (jointCov_diag_pos j)]
  fin_cases i <;> fin_cases j <;> simp [jointThresh70Spec, jointCov] <;> norm_num

/-- At correlation threshold `tau = 7 / 10`, `corrThresholdMatrix jointCov (7 / 10)` fails positive
semidefiniteness (witnessed by `![0, 1, -2, 2]` with quadratic form `-7 / 200 < 0`), while
`corrPartialCompleteMatrix jointCov (7 / 10)` has active off-diagonal columns `{1, 2, 3}`, restores
positive definiteness, and admits a unique Markowitz-optimal portfolio at `λ = 1`. -/
theorem joint_sparsification_and_completion :
    let v : Fin 4 → ℝ := ![0, 1, -2, 2]
    v ⬝ᵥ (corrThresholdMatrix jointCov (7 / 10) *ᵥ v) = -7 / 200 ∧
      ¬ (corrThresholdMatrix jointCov (7 / 10)).PosSemidef ∧
      activeOffDiagCols (corrThresholdMatrix jointCov (7 / 10)) = {1, 2, 3} ∧
      (corrPartialCompleteMatrix jointCov (7 / 10)).PosDef ∧
      ∃! w, IsMarkowitzOptimal jointMean (corrPartialCompleteMatrix jointCov (7 / 10)) 1 w := by
  intro v
  have hquad : v ⬝ᵥ (corrThresholdMatrix jointCov (7 / 10) *ᵥ v) = -7 / 200 := by
    rw [jointThresh70_eq_spec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, jointThresh70Spec, jointCov,
      Matrix.of_apply, v]
    norm_num
  have hnot_psd : ¬ (corrThresholdMatrix jointCov (7 / 10)).PosSemidef := by
    intro hpsd
    have hnn : 0 ≤ v ⬝ᵥ (corrThresholdMatrix jointCov (7 / 10) *ᵥ v) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
    linarith [hquad]
  have hcols : activeOffDiagCols (corrThresholdMatrix jointCov (7 / 10)) = {1, 2, 3} := by
    rw [jointThresh70_eq_spec]
    ext j
    rw [mem_activeOffDiagCols_iff]
    fin_cases j
    · refine iff_of_false ?_ (by decide)
      rintro ⟨i, hi, hne⟩
      fin_cases i <;> first | exact hi rfl | simp [jointThresh70Spec, jointCov] at hne
    · exact iff_of_true ⟨2, by decide, by simp [jointThresh70Spec, jointCov]⟩ (by decide)
    · exact iff_of_true ⟨1, by decide, by simp [jointThresh70Spec, jointCov]⟩ (by decide)
    · exact iff_of_true ⟨2, by decide, by simp [jointThresh70Spec, jointCov]⟩ (by decide)
  exact ⟨hquad, hnot_psd, hcols, posDef_corrPartialCompleteMatrix posDef_jointCov (by norm_num),
    existsUnique_isMarkowitzOptimal_corrPartialComplete jointMean posDef_jointCov (by norm_num)
      zero_lt_one⟩

/-- Standalone negative semidefiniteness result for `corrThresholdMatrix jointCov (7 / 10)`. -/
theorem not_posSemidef_jointThresh70 :
    ¬ (corrThresholdMatrix jointCov (7 / 10)).PosSemidef := by
      exact joint_sparsification_and_completion.2.1

/-- Standalone positive definiteness result for `corrPartialCompleteMatrix jointCov (7 / 10)`. -/
theorem posDef_jointPartial70 :
    (corrPartialCompleteMatrix jointCov (7 / 10)).PosDef := by
      exact joint_sparsification_and_completion.2.2.2.1

/-- Standalone existence and uniqueness of the Markowitz-optimal portfolio under partial matrix
completion of `jointCov` at threshold `7 / 10`. -/
theorem existsUnique_isMarkowitzOptimal_jointPartial70 :
    ∃! w, IsMarkowitzOptimal jointMean (corrPartialCompleteMatrix jointCov (7 / 10)) 1 w := by
      exact joint_sparsification_and_completion.2.2.2.2

end SparsificationAndCompletionWitness

attribute [nolint defsWithUnderscore]
  jointMean jointDeviationSpec jointReturnsMatrix jointPriceStep jointPriceMatrix
  jointCov jointOptWeights jointLstmTrainInput jointPredYHat

end Papers.arxiv_2306_12639
