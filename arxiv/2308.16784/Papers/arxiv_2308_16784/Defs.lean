module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuigen Liu, Sebastian Reich, and Xin T. Tong, "Dropout ensemble Kalman inversion for high
dimensional inverse problems", arXiv:2308.16784, https://arxiv.org/abs/2308.16784 (published in
SIAM J. Numer. Anal., 2025, https://doi.org/10.1137/23m159860x). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dropout Ensemble Kalman Inversion: Core Definitions, Expectations, and Assumptions

Core definitions and foundational properties for the Dropout Ensemble Kalman Inversion (DEKI)
algorithm of Liu, Reich, and Tong (`arXiv:2308.16784`, Section 2, Section 3.1, `eq:ExpC`,
`eq:pfGN`, and Appendix C).

## Main declarations
- Regularized problem and loss: `Papers.arxiv_2308_16784.regForward`,
  `Papers.arxiv_2308_16784.regData`, `Papers.arxiv_2308_16784.loss`,
  `Papers.arxiv_2308_16784.loss_regForward_eq`, `Papers.arxiv_2308_16784.jacMatrix`,
  `Papers.arxiv_2308_16784.jacMatrix_mulVec`,
  `Papers.arxiv_2308_16784.toEuclideanCLM_jacMatrix`,
  `Papers.arxiv_2308_16784.l2_opNorm_jacMatrix`, `Papers.arxiv_2308_16784.hasGradientAt_loss`,
  `Papers.arxiv_2308_16784.gradient_loss_eq`.
- Ensemble statistics and dropout: `Papers.arxiv_2308_16784.ensMean`,
  `Papers.arxiv_2308_16784.ensDev`, `Papers.arxiv_2308_16784.sum_ensDev_eq_zero`,
  `Papers.arxiv_2308_16784.empCov`, `Papers.arxiv_2308_16784.devMatrix`,
  `Papers.arxiv_2308_16784.empCov_eq_devMatrix_mul_transpose`,
  `Papers.arxiv_2308_16784.posSemidef_empCov_self`,
  `Papers.arxiv_2308_16784.rank_empCov_self_le`, `Papers.arxiv_2308_16784.trace_empCov_self`,
  `Papers.arxiv_2308_16784.l2_opNorm_devMatrix_sq`, `Papers.arxiv_2308_16784.dropVec`,
  `Papers.arxiv_2308_16784.dropEns`, `Papers.arxiv_2308_16784.dropCovUU`,
  `Papers.arxiv_2308_16784.dropCovUZ`, `Papers.arxiv_2308_16784.dropCovZZ`,
  `Papers.arxiv_2308_16784.dropCovUU_eq_diagonal_mul`,
  `Papers.arxiv_2308_16784.posSemidef_dropCovUU`,
  `Papers.arxiv_2308_16784.l2_opNorm_dropCovUU_le`,
  `Papers.arxiv_2308_16784.sum_dropVec_eq_zero`, `Papers.arxiv_2308_16784.rank_dropCovUU_le`.
- Bernoulli dropout expectation: `Papers.arxiv_2308_16784.bernoulliMaskMeasure`,
  `Papers.arxiv_2308_16784.isProbabilityMeasure_bernoulliMaskMeasure`,
  `Papers.arxiv_2308_16784.ae_mem_zero_one_bernoulliMaskMeasure`,
  `Papers.arxiv_2308_16784.ae_abs_le_one_bernoulliMaskMeasure`,
  `Papers.arxiv_2308_16784.integral_dropCovUU_entry`,
  `Papers.arxiv_2308_16784.integral_dropCovUU_eq`,
  `Papers.arxiv_2308_16784.loewner_le_integral_dropCovUU`,
  `Papers.arxiv_2308_16784.integral_quadForm_dropCovUU`,
  `Papers.arxiv_2308_16784.le_integral_quadForm_dropCovUU`.
- EKI and DEKI dynamics: `Papers.arxiv_2308_16784.ekiStep`,
  `Papers.arxiv_2308_16784.ekiStep_mem_span`, `Papers.arxiv_2308_16784.dekiMeanStep`,
  `Papers.arxiv_2308_16784.gaussNewtonStep`, `Papers.arxiv_2308_16784.dekiDevStep`,
  `Papers.arxiv_2308_16784.dekiDevSeq`, `Papers.arxiv_2308_16784.dekiMeanSeq`,
  `Papers.arxiv_2308_16784.sum_dekiDevStep_eq_zero`,
  `Papers.arxiv_2308_16784.sum_dekiDevSeq_eq_zero`,
  `Papers.arxiv_2308_16784.dekiMeanSeq_eq_of_prefix`.
- Regularity assumptions and linearization: `Papers.arxiv_2308_16784.HasBoundedHessian`,
  `Papers.arxiv_2308_16784.HasBoundedLinearizations`, `Papers.arxiv_2308_16784.IsLSmooth`,
  `Papers.arxiv_2308_16784.IsLSmooth.descent_le`, `Papers.arxiv_2308_16784.SatisfiesPL`,
  `Papers.arxiv_2308_16784.remark_linearize_transpose_mul`,
  `Papers.arxiv_2308_16784.remark_linearize_bounds`,
  `Papers.arxiv_2308_16784.reduced_qr_pseudoinverse_eq`,
  `Papers.arxiv_2308_16784.l2_opNorm_orth_mul_orth`.

## Source correspondence
- `DEKI.tex`: Section 2, Section 3.1, and
  Appendix C.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2308_16784

open Filter MeasureTheory Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ProbabilityTheory
  unitInterval

/-! ### 1. Regularized Inverse Problem, Loss, and Jacobian -/

section RegProblem

/-- Augmented forward operator stacking `G` and `C0InvSqrt *ᵥ u.ofLp`. -/
def regForward {d_u d_y : ℕ} (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (C0InvSqrt : Matrix (Fin d_u) (Fin d_u) ℝ) (u : EuclideanSpace ℝ (Fin d_u)) :
    EuclideanSpace ℝ (Fin (d_y + d_u)) :=
  WithLp.toLp 2 (Fin.append (G u).ofLp (C0InvSqrt *ᵥ u.ofLp))

lemma regForward_def {d_u d_y : ℕ} (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (C0InvSqrt : Matrix (Fin d_u) (Fin d_u) ℝ) (u : EuclideanSpace ℝ (Fin d_u)) :
    regForward G C0InvSqrt u = WithLp.toLp 2 (Fin.append (G u).ofLp (C0InvSqrt *ᵥ u.ofLp)) := rfl

@[simp]
lemma ofLp_regForward {d_u d_y : ℕ} (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (C0InvSqrt : Matrix (Fin d_u) (Fin d_u) ℝ) (u : EuclideanSpace ℝ (Fin d_u)) :
    (regForward G C0InvSqrt u).ofLp = Fin.append (G u).ofLp (C0InvSqrt *ᵥ u.ofLp) := rfl

/-- Augmented data vector appending `0 : Fin d_u → ℝ` below `y`. -/
def regData {d_u d_y : ℕ} (y : EuclideanSpace ℝ (Fin d_y)) : EuclideanSpace ℝ (Fin (d_y + d_u)) :=
  WithLp.toLp 2 (Fin.append y.ofLp (0 : Fin d_u → ℝ))

lemma regData_def {d_u d_y : ℕ} (y : EuclideanSpace ℝ (Fin d_y)) :
    regData (d_u := d_u) y = WithLp.toLp 2 (Fin.append y.ofLp (0 : Fin d_u → ℝ)) := rfl

@[simp] lemma ofLp_regData {d_u d_y : ℕ} (y : EuclideanSpace ℝ (Fin d_y)) :
    (regData (d_u := d_u) y).ofLp = Fin.append y.ofLp (0 : Fin d_u → ℝ) := rfl

/-- Least-squares objective `(1 / 2) * ‖z - H u‖ ^ 2`. -/
noncomputable def loss {d_u d_z : ℕ} (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (u : EuclideanSpace ℝ (Fin d_u)) : ℝ :=
  (1 / 2 : ℝ) * ‖z - H u‖ ^ 2

lemma loss_def {d_u d_z : ℕ} (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (u : EuclideanSpace ℝ (Fin d_u)) :
    loss H z u = (1 / 2 : ℝ) * ‖z - H u‖ ^ 2 := rfl

/-- The least-squares objective for `(regForward G C0InvSqrt, regData y)` decomposes into the
data-misfit term plus the Tikhonov regularization term. -/
theorem loss_regForward_eq {d_u d_y : ℕ}
    (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (C0InvSqrt : Matrix (Fin d_u) (Fin d_u) ℝ) (y : EuclideanSpace ℝ (Fin d_y))
    (u : EuclideanSpace ℝ (Fin d_u)) :
    loss (regForward G C0InvSqrt) (regData y) u =
      (1 / 2 : ℝ) * ‖y - G u‖ ^ 2 +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (C0InvSqrt *ᵥ u.ofLp)‖ ^ 2 := by
  simp only [loss_def, EuclideanSpace.norm_sq_eq]; rw [Fin.sum_univ_add, mul_add]
  congr 1 <;> congr 1
  · exact sum_congr rfl fun a _ ↦ by simp [Fin.append_left]
  · exact sum_congr rfl fun b _ ↦ by simp [Fin.append_right]

/-- Jacobian matrix of `H` at `u`, with `(s, t)` entry `(fderiv ℝ H u (e_t)).ofLp s`. -/
noncomputable def jacMatrix {d_u d_z : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (u : EuclideanSpace ℝ (Fin d_u)) : Matrix (Fin d_z) (Fin d_u) ℝ :=
  Matrix.of (fun s t ↦ (fderiv ℝ H u (EuclideanSpace.single t 1)).ofLp s)

lemma jacMatrix_def {d_u d_z : ℕ} (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (u : EuclideanSpace ℝ (Fin d_u)) :
    jacMatrix H u = Matrix.of (fun s t ↦ (fderiv ℝ H u (EuclideanSpace.single t 1)).ofLp s) := rfl

@[simp]
lemma jacMatrix_apply {d_u d_z : ℕ} (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (u : EuclideanSpace ℝ (Fin d_u)) (s : Fin d_z) (t : Fin d_u) :
    jacMatrix H u s t = (fderiv ℝ H u (EuclideanSpace.single t 1)).ofLp s := rfl

/-- Action of `jacMatrix H u` on `v.ofLp` coincides with `fderiv ℝ H u v`. -/
theorem jacMatrix_mulVec {d_u d_z : ℕ} (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (u v : EuclideanSpace ℝ (Fin d_u)) : (jacMatrix H u) *ᵥ v.ofLp = (fderiv ℝ H u v).ofLp := by
  have hv : v = ∑ t : Fin d_u, v.ofLp t • EuclideanSpace.single t (1 : ℝ) := by
    ext s; simp [EuclideanSpace.single, Pi.single_apply]
  have hlin : fderiv ℝ H u v =
      ∑ t : Fin d_u, v.ofLp t • fderiv ℝ H u (EuclideanSpace.single t (1 : ℝ)) := by
    conv_lhs => rw [hv]; simp only [map_sum, map_smul]
  ext s; simp [Matrix.mulVec, dotProduct, hlin, mul_comm]

/-- The continuous linear map induced by `jacMatrix H u` equals `fderiv ℝ H u`. -/
theorem toEuclideanCLM_jacMatrix {d_u d_z : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (u : EuclideanSpace ℝ (Fin d_u)) :
    (jacMatrix H u).toEuclideanLin.toContinuousLinearMap = fderiv ℝ H u := by
  ext v s; simpa [Matrix.toLpLin_apply] using congrFun (jacMatrix_mulVec H u v) s

/-- For square maps (`d_u = d_z`), `Matrix.toEuclideanCLM (jacMatrix H u)` equals
`fderiv ℝ H u`. -/
theorem toEuclideanCLM_jacMatrix_self {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacMatrix H u) = fderiv ℝ H u := by
  ext v s
  simpa [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toLpLin_apply] using congrFun (jacMatrix_mulVec H u v) s

/-- The `ℓ²` operator norm of `jacMatrix H u` equals `‖fderiv ℝ H u‖`. -/
theorem l2_opNorm_jacMatrix {d_u d_z : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (u : EuclideanSpace ℝ (Fin d_u)) :
    ‖jacMatrix H u‖ = ‖fderiv ℝ H u‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanCLM_jacMatrix]

/-- Explicit gradient witness for `loss H z` at any point where `H` is Fréchet
differentiable. -/
theorem hasGradientAt_loss {d_u d_z : ℕ}
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)} {z : EuclideanSpace ℝ (Fin d_z)}
    {u : EuclideanSpace ℝ (Fin d_u)} (hH : DifferentiableAt ℝ H u) :
    HasGradientAt (loss H z) (WithLp.toLp 2 ((jacMatrix H u)ᵀ *ᵥ (H u - z).ofLp)) u := by
  have hloss : HasFDerivAt (loss H z)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (z - H u)).comp (0 - fderiv ℝ H u))) u :=
    ((hasFDerivAt_const z u).fun_sub hH.hasFDerivAt).norm_sq.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]; convert hloss using 1; ext v
  have hinner :
      ⟪WithLp.toLp 2 ((jacMatrix H u)ᵀ *ᵥ (H u - z).ofLp), v⟫_ℝ = ⟪H u - z, fderiv ℝ H u v⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ t : Fin d_u, v.ofLp t * ((jacMatrix H u)ᵀ *ᵥ (H u - z).ofLp) t
        = ((jacMatrix H u)ᵀ *ᵥ (H u - z).ofLp) ⬝ᵥ v.ofLp := by simp [dotProduct, mul_comm]
      _ = (H u - z).ofLp ⬝ᵥ ((jacMatrix H u) *ᵥ v.ofLp) := by
            rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = ∑ s : Fin d_z, (fderiv ℝ H u v).ofLp s * (H u - z).ofLp s := by
            rw [jacMatrix_mulVec H u v]; simp [dotProduct, mul_comm]
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, zero_sub, innerSL_apply_apply,
    neg_apply, smul_eq_mul]
  rw [hinner, inner_neg_right, ← inner_neg_left, neg_sub]; ring

/-- The gradient of `loss H z` at a differentiable point `u` equals
`WithLp.toLp 2 ((jacMatrix H u)ᵀ *ᵥ (H u - z).ofLp)`. -/
theorem gradient_loss_eq {d_u d_z : ℕ}
    {H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)}
    {z : EuclideanSpace ℝ (Fin d_z)} {u : EuclideanSpace ℝ (Fin d_u)}
    (hH : DifferentiableAt ℝ H u) :
    gradient (loss H z) u = WithLp.toLp 2 ((jacMatrix H u)ᵀ *ᵥ (H u - z).ofLp) :=
  (hasGradientAt_loss hH).gradient

end RegProblem

/-! ### 2. Ensemble Means, Deviations, Empirical Covariances, and Dropout -/

section EnsembleCovariance

/-- Sample mean `(J : ℝ)⁻¹ • ∑ j : Fin J, u j` of an ensemble `u`. -/
noncomputable def ensMean {d J : ℕ} (u : Fin J → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (J : ℝ)⁻¹ • ∑ j : Fin J, u j

lemma ensMean_def {d J : ℕ} (u : Fin J → EuclideanSpace ℝ (Fin d)) :
    ensMean u = (J : ℝ)⁻¹ • ∑ j : Fin J, u j := rfl

@[simp] lemma ensMean_apply {d J : ℕ} (u : Fin J → EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    (ensMean u).ofLp s = (J : ℝ)⁻¹ * ∑ j : Fin J, (u j).ofLp s := by simp [ensMean_def]

/-- Ensemble deviation `u j - ensMean u`. -/
noncomputable def ensDev {d J : ℕ} (u : Fin J → EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    EuclideanSpace ℝ (Fin d) := u j - ensMean u

lemma ensDev_def {d J : ℕ} (u : Fin J → EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    ensDev u j = u j - ensMean u := rfl

@[simp]
lemma ensDev_apply {d J : ℕ} (u : Fin J → EuclideanSpace ℝ (Fin d)) (j : Fin J) (s : Fin d) :
    (ensDev u j).ofLp s = (u j).ofLp s - (ensMean u).ofLp s := rfl

/-- Centered ensemble deviations sum to zero whenever the ensemble size is positive. -/
theorem sum_ensDev_eq_zero {d J : ℕ} (hJ : 0 < J) (u : Fin J → EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin J, ensDev u j = 0 := by
  have hJne : (J : ℝ) ≠ 0 := by positivity
  simp only [ensDev_def, sum_sub_distrib, sum_const, card_fin, ensMean_def]
  rw [← Nat.cast_smul_eq_nsmul ℝ J, smul_smul, mul_inv_cancel₀ hJne, one_smul, sub_self]

/-- Unbiased empirical cross-covariance `((J : ℝ) - 1)⁻¹ • ∑ j, (x j) ⊗ (y j)`. -/
noncomputable def empCov {d₁ d₂ J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d₁))
    (y : Fin J → EuclideanSpace ℝ (Fin d₂)) : Matrix (Fin d₁) (Fin d₂) ℝ :=
  ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J, Matrix.vecMulVec (x j).ofLp (y j).ofLp

lemma empCov_def {d₁ d₂ J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d₁))
    (y : Fin J → EuclideanSpace ℝ (Fin d₂)) :
    empCov x y = ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J, Matrix.vecMulVec (x j).ofLp (y j).ofLp := rfl

@[simp]
lemma empCov_apply {d₁ d₂ J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d₁))
    (y : Fin J → EuclideanSpace ℝ (Fin d₂)) (s : Fin d₁) (t : Fin d₂) :
    empCov x y s t = ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, (x j).ofLp s * (y j).ofLp t := by
  simp [empCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

lemma empCov_transpose {d₁ d₂ J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d₁))
    (y : Fin J → EuclideanSpace ℝ (Fin d₂)) : (empCov x y)ᵀ = empCov y x := by
  ext s t; simp [mul_comm]

/-- Normalized ensemble deviation matrix `((J - 1)^(-1/2)) • [x_1, ..., x_J]`. -/
noncomputable def devMatrix {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin J) ℝ :=
  (Real.sqrt ((J : ℝ) - 1))⁻¹ • Matrix.of (fun s j ↦ (x j).ofLp s)

lemma devMatrix_def {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    devMatrix x = (Real.sqrt ((J : ℝ) - 1))⁻¹ • Matrix.of (fun s j ↦ (x j).ofLp s) := rfl

@[simp]
lemma devMatrix_apply {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d)) (s : Fin d) (j : Fin J) :
    devMatrix x s j = (Real.sqrt ((J : ℝ) - 1))⁻¹ * (x j).ofLp s := rfl

private lemma inv_sqrt_sub_one_sq {J : ℕ} (hJ : 2 ≤ J) :
    ((Real.sqrt ((J : ℝ) - 1))⁻¹) ^ 2 = ((J : ℝ) - 1)⁻¹ := by
  have hpos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  rw [inv_pow, Real.sq_sqrt hpos.le]

/-- Cross-covariance factored as `devMatrix x * (devMatrix y)ᵀ` for `2 ≤ J`. -/
theorem empCov_eq_devMatrix_mul_transpose_right {d₁ d₂ J : ℕ} (hJ : 2 ≤ J)
    (x : Fin J → EuclideanSpace ℝ (Fin d₁)) (y : Fin J → EuclideanSpace ℝ (Fin d₂)) :
    empCov x y = devMatrix x * (devMatrix y)ᵀ := by
  ext s t; simp only [empCov_apply, Matrix.mul_apply, Matrix.transpose_apply, devMatrix_apply]
  rw [← inv_sqrt_sub_one_sq hJ, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

/-- Self-covariance factored as `devMatrix x * (devMatrix x)ᵀ` for `2 ≤ J`. -/
theorem empCov_eq_devMatrix_mul_transpose {d J : ℕ} (hJ : 2 ≤ J)
    (x : Fin J → EuclideanSpace ℝ (Fin d)) : empCov x x = devMatrix x * (devMatrix x)ᵀ :=
  empCov_eq_devMatrix_mul_transpose_right hJ x x

/-- Empirical self-covariance is positive semidefinite for `2 ≤ J`. -/
theorem posSemidef_empCov_self {d J : ℕ} (hJ : 2 ≤ J) (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    (empCov x x).PosSemidef := by
  rw [empCov_eq_devMatrix_mul_transpose hJ]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (devMatrix x)

/-- Rank of `empCov x x` is at most `J - 1` whenever the deviations sum to zero (`2 ≤ J`). -/
theorem rank_empCov_self_le {d J : ℕ} (hJ : 2 ≤ J)
    {x : Fin J → EuclideanSpace ℝ (Fin d)} (hx : ∑ j : Fin J, x j = 0) :
    (empCov x x).rank ≤ J - 1 := by
  rw [empCov_eq_devMatrix_mul_transpose hJ, Matrix.rank_self_mul_transpose,
    Matrix.rank_eq_finrank_span_cols]
  let e : Fin ((J - 1) + 1) ≃ Fin J := finCongr (by omega)
  let colsRest : Fin (J - 1) → (Fin d → ℝ) := fun k ↦ (devMatrix x).col (e k.succ)
  have hcolSum : ∑ k : Fin ((J - 1) + 1), (devMatrix x).col (e k) = 0 := by
    ext s
    have hsumJ : ∑ j : Fin J, (x j).ofLp s = 0 := by
      have hxs : (∑ j : Fin J, x j).ofLp s = 0 := by rw [hx]; simp
      simpa using hxs
    simp only [Finset.sum_apply, Matrix.col_apply, devMatrix_apply, ← mul_sum,
      Equiv.sum_comp e (fun j ↦ (x j).ofLp s), hsumJ, mul_zero, Pi.zero_apply]
  have hcol0 : (devMatrix x).col (e 0) = - ∑ k : Fin (J - 1), colsRest k :=
    eq_neg_of_add_eq_zero_left ((Fin.sum_univ_succ _).symm.trans hcolSum)
  have hspan :
      Submodule.span ℝ (Set.range (devMatrix x).col) ≤ Submodule.span ℝ (Set.range colsRest) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; obtain ⟨k, rfl⟩ := e.surjective j
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · exact hcol0 ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun k' _ ↦
        Submodule.subset_span ⟨k', rfl⟩)
    · exact Submodule.subset_span ⟨k', rfl⟩
  exact (Submodule.finrank_mono hspan).trans
    (by simpa [Set.finrank, Fintype.card_fin] using finrank_range_le_card colsRest)

/-- Trace of `empCov x x` equals `((J : ℝ) - 1)⁻¹ * ∑ j, ‖x j‖ ^ 2`. -/
theorem trace_empCov_self {d J : ℕ} (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    (empCov x x).trace = ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, ‖x j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, empCov_apply, EuclideanSpace.norm_sq_eq]
  rw [← mul_sum, Finset.sum_comm]
  exact congrArg _ (sum_congr rfl fun j _ ↦ sum_congr rfl fun s _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, sq])

/-- Squared `ℓ²` operator norm of `devMatrix x` equals `‖empCov x x‖` for `2 ≤ J`. -/
theorem l2_opNorm_devMatrix_sq {d J : ℕ} (hJ : 2 ≤ J) (x : Fin J → EuclideanSpace ℝ (Fin d)) :
    ‖devMatrix x‖ ^ 2 = ‖empCov x x‖ := by
  rw [empCov_eq_devMatrix_mul_transpose hJ]
  have hT : ‖(devMatrix x)ᵀ‖ = ‖devMatrix x‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (devMatrix x)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hT, sq] using
    (Matrix.l2_opNorm_conjTranspose_mul_self (devMatrix x)ᵀ).symm

/-- Hadamard product of a mask vector `ρ : Fin d → ℝ` with a Euclidean vector `τ`. -/
def dropVec {d : ℕ} (ρ : Fin d → ℝ) (τ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun s ↦ ρ s * τ.ofLp s)

lemma dropVec_def {d : ℕ} (ρ : Fin d → ℝ) (τ : EuclideanSpace ℝ (Fin d)) :
    dropVec ρ τ = WithLp.toLp 2 (fun s ↦ ρ s * τ.ofLp s) := rfl

@[simp] lemma dropVec_apply {d : ℕ} (ρ : Fin d → ℝ) (τ : EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    (dropVec ρ τ).ofLp s = ρ s * τ.ofLp s := rfl

/-- Dropout ensemble member `uBar + ρ ∘ τ j`. -/
def dropEns {d J : ℕ} (uBar : EuclideanSpace ℝ (Fin d)) (τ : Fin J → EuclideanSpace ℝ (Fin d))
    (ρ : Fin d → ℝ) (j : Fin J) : EuclideanSpace ℝ (Fin d) := uBar + dropVec ρ (τ j)

lemma dropEns_def {d J : ℕ} (uBar : EuclideanSpace ℝ (Fin d))
    (τ : Fin J → EuclideanSpace ℝ (Fin d)) (ρ : Fin d → ℝ) (j : Fin J) :
    dropEns uBar τ ρ j = uBar + dropVec ρ (τ j) := rfl

/-- Dropout ensemble parameter covariance matrix. -/
noncomputable def dropCovUU {d J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d)) (ρ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  empCov (fun j ↦ dropVec ρ (τ j)) (fun j ↦ dropVec ρ (τ j))

lemma dropCovUU_def {d J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d)) (ρ : Fin d → ℝ) :
    dropCovUU τ ρ = empCov (fun j ↦ dropVec ρ (τ j)) (fun j ↦ dropVec ρ (τ j)) := rfl

/-- Dropout ensemble parameter-data cross-covariance matrix. -/
noncomputable def dropCovUZ {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) : Matrix (Fin d_u) (Fin d_z) ℝ :=
  empCov (fun j ↦ dropVec ρ (τ j)) (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j)

/-- Dropout ensemble data covariance matrix. -/
noncomputable def dropCovZZ {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) : Matrix (Fin d_z) (Fin d_z) ℝ :=
  empCov (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j)
    (fun j ↦ ensDev (fun k ↦ H (dropEns uBar τ ρ k)) j)

/-- Dropout covariance factors as `diag(ρ) * empCov τ τ * diag(ρ)`. -/
theorem dropCovUU_eq_diagonal_mul {d J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d)) (ρ : Fin d → ℝ) :
    dropCovUU τ ρ = Matrix.diagonal ρ * empCov τ τ * Matrix.diagonal ρ := by
  ext s t; simp only [dropCovUU_def, empCov_apply, dropVec_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Dropout covariance is positive semidefinite for `2 ≤ J`. -/
theorem posSemidef_dropCovUU {d J : ℕ} (hJ : 2 ≤ J) (τ : Fin J → EuclideanSpace ℝ (Fin d))
    (ρ : Fin d → ℝ) : (dropCovUU τ ρ).PosSemidef := posSemidef_empCov_self hJ _

/-- For any mask with entries in `[-1, 1]`, dropout does not increase the `ℓ²` operator norm
of the covariance matrix. -/
theorem l2_opNorm_dropCovUU_le {d J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d)) {ρ : Fin d → ℝ}
    (hρ : ∀ s, |ρ s| ≤ 1) : ‖dropCovUU τ ρ‖ ≤ ‖empCov τ τ‖ := by
  rw [dropCovUU_eq_diagonal_mul]
  have hdiag : ‖Matrix.diagonal ρ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s ↦ by simpa [Real.norm_eq_abs] using hρ s
  calc ‖Matrix.diagonal ρ * empCov τ τ * Matrix.diagonal ρ‖
      ≤ ‖Matrix.diagonal ρ‖ * ‖empCov τ τ‖ * ‖Matrix.diagonal ρ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖empCov τ τ‖ * 1 := by gcongr
    _ = ‖empCov τ τ‖ := by ring

/-- Hadamard masking preserves zero-sum ensembles. -/
theorem sum_dropVec_eq_zero {d J : ℕ} (ρ : Fin d → ℝ) {τ : Fin J → EuclideanSpace ℝ (Fin d)}
    (hτ : ∑ j : Fin J, τ j = 0) : ∑ j : Fin J, dropVec ρ (τ j) = 0 := by
  ext s; have hs : (∑ j : Fin J, τ j).ofLp s = 0 := by rw [hτ]; simp
  simp only [WithLp.ofLp_sum, Finset.sum_apply, dropVec_apply, PiLp.zero_apply] at hs ⊢
  rw [← mul_sum, hs, mul_zero]

/-- Rank of `dropCovUU τ ρ` is at most `J - 1` whenever `∑ j, τ j = 0` (`2 ≤ J`). -/
theorem rank_dropCovUU_le {d J : ℕ} (hJ : 2 ≤ J) (ρ : Fin d → ℝ)
    {τ : Fin J → EuclideanSpace ℝ (Fin d)} (hτ : ∑ j : Fin J, τ j = 0) :
    (dropCovUU τ ρ).rank ≤ J - 1 := rank_empCov_self_le hJ (sum_dropVec_eq_zero ρ hτ)

end EnsembleCovariance

/-! ### 3. Bernoulli Dropout Measure and Exact Expectation Identity (`eq:ExpC`) -/

section DropoutExpectation

/-- Product measure on `Fin d_u → ℝ` with i.i.d. `Bernoulli(p)` coordinates taking values in
`{0, 1}`. -/
noncomputable def bernoulliMaskMeasure (d_u : ℕ) (p : unitInterval) : Measure (Fin d_u → ℝ) :=
  Measure.pi (fun _ : Fin d_u ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p)

lemma bernoulliMaskMeasure_def (d_u : ℕ) (p : unitInterval) :
    bernoulliMaskMeasure d_u p =
      Measure.pi (fun _ : Fin d_u ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := rfl

/-- `bernoulliMaskMeasure d_u p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliMaskMeasure (d_u : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliMaskMeasure d_u p) := by
  rw [bernoulliMaskMeasure_def]; infer_instance

/-- `bernoulliMaskMeasure d_u p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliMaskMeasure (d_u : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliMaskMeasure d_u p) := inferInstance

/-- Almost every mask under `bernoulliMaskMeasure d_u p` has `{0, 1}` entries. -/
theorem ae_mem_zero_one_bernoulliMaskMeasure (d_u : ℕ) (p : unitInterval) :
    ∀ᵐ ρ ∂(bernoulliMaskMeasure d_u p), ∀ s : Fin d_u, ρ s = 0 ∨ ρ s = 1 := by
  let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  have h1d : ∀ᵐ x ∂μ, x = 0 ∨ x = 1 := by
    rw [ae_iff]; exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem p
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl (by simp) (by simp)
  rw [bernoulliMaskMeasure_def, ae_all_iff]
  exact fun s ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin d_u ↦ μ) s).ae h1d

/-- Almost every mask under `bernoulliMaskMeasure d_u p` has entries bounded in absolute value
by `1`. -/
theorem ae_abs_le_one_bernoulliMaskMeasure (d_u : ℕ) (p : unitInterval) :
    ∀ᵐ ρ ∂(bernoulliMaskMeasure d_u p), ∀ s : Fin d_u, |ρ s| ≤ 1 := by
  filter_upwards [ae_mem_zero_one_bernoulliMaskMeasure d_u p] with ρ hρ s
  rcases hρ s with hs | hs <;> simp [hs]

private lemma prod_ite_or_eq_mul {d_u : ℕ} [DecidableEq (Fin d_u)] {s t : Fin d_u}
    (hst : s ≠ t) (f : Fin d_u → ℝ) :
    (∏ i : Fin d_u, if i = s ∨ i = t then f i else 1) = f s * f t := by
  rw [← mul_prod_erase univ (fun i ↦ if i = s ∨ i = t then f i else 1) (mem_univ s),
    ← mul_prod_erase (univ.erase s) (fun i ↦ if i = s ∨ i = t then f i else 1)
      (mem_erase.mpr ⟨Ne.symm hst, mem_univ t⟩)]
  have hrest : ∏ i ∈ (univ.erase s).erase t, (if i = s ∨ i = t then f i else 1) = 1 :=
    prod_eq_one fun i hi ↦ by simp [(mem_erase.mp (mem_erase.mp hi).2).1, (mem_erase.mp hi).1]
  simp [hrest]

private lemma integrable_mask_mul {d_u : ℕ} (p : unitInterval) (s t : Fin d_u) :
    Integrable (fun ρ : Fin d_u → ℝ ↦ ρ s * ρ t) (bernoulliMaskMeasure d_u p) := by
  classical
  let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  by_cases hst : s = t
  · subst hst; simpa [bernoulliMaskMeasure_def] using MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin d_u ↦ μ)
      (ProbabilityTheory.integrable_bernoulliMeasure 1 0 p (fun x : ℝ ↦ x * x)) (i := s)
  · let g : Fin d_u → ℝ → ℝ := fun i x ↦ if i = s ∨ i = t then x else 1
    exact (by simpa [bernoulliMaskMeasure_def] using
      MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin d_u ↦ μ) fun i ↦
        ProbabilityTheory.integrable_bernoulliMeasure 1 0 p (g i) :
      Integrable (fun ρ : Fin d_u → ℝ ↦ ∏ i : Fin d_u, g i (ρ i))
        (bernoulliMaskMeasure d_u p)).congr (Eventually.of_forall fun ρ ↦ prod_ite_or_eq_mul hst ρ)

private lemma integrable_dropCovUU_entry {d_u J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (p : unitInterval) (s t : Fin d_u) :
    Integrable (fun ρ ↦ dropCovUU τ ρ s t) (bernoulliMaskMeasure d_u p) := by
  rw [show (fun ρ ↦ dropCovUU τ ρ s t) = fun ρ ↦ (ρ s * ρ t) * empCov τ τ s t by
    ext ρ; simp only [dropCovUU_eq_diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring]
  exact (integrable_mask_mul p s t).mul_const _

private lemma integral_double_sum {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {ι : Type*} [Fintype ι] (f : ι → ι → α → E)
    (hf : ∀ i j, Integrable (f i j) μ) :
    ∫ x, ∑ i : ι, ∑ j : ι, f i j x ∂μ = ∑ i : ι, ∑ j : ι, ∫ x, f i j x ∂μ := by
  rw [integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦ hf i j]
  exact sum_congr rfl fun i _ ↦ integral_finsetSum univ fun j _ ↦ hf i j

/-- `dropCovUU τ` is Bochner integrable with respect to `bernoulliMaskMeasure d_u p`. -/
theorem integrable_dropCovUU {d_u J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (p : unitInterval) : Integrable (fun ρ ↦ dropCovUU τ ρ) (bernoulliMaskMeasure d_u p) := by
  classical
  rw [show (fun ρ ↦ dropCovUU τ ρ) = fun ρ ↦ ∑ s : Fin d_u, ∑ t : Fin d_u,
      (dropCovUU τ ρ s t) • Matrix.single s t (1 : ℝ) by
    ext ρ i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]]
  exact integrable_finsetSum (univ : Finset (Fin d_u)) fun s _ ↦ integrable_finsetSum
    (univ : Finset (Fin d_u)) fun t _ ↦ (integrable_dropCovUU_entry τ p s t).smul_const _

private lemma integral_dropCovUU_apply {d_u J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (p : unitInterval) (s t : Fin d_u) :
    (∫ ρ, dropCovUU τ ρ ∂(bernoulliMaskMeasure d_u p)) s t =
      ∫ ρ, dropCovUU τ ρ s t ∂(bernoulliMaskMeasure d_u p) := by
  let L : Matrix (Fin d_u) (Fin d_u) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A s t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (L.toContinuousLinearMap.integral_comp_comm (integrable_dropCovUU τ p)).symm

/-- Entrywise expectation of `dropCovUU τ ρ` under i.i.d. `Bernoulli(p)` dropout masks. -/
theorem integral_dropCovUU_entry {d_u J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (p : unitInterval) (s t : Fin d_u) :
    ∫ ρ, dropCovUU τ ρ s t ∂(bernoulliMaskMeasure d_u p) =
      if s = t then (p : ℝ) * empCov τ τ s s else (p : ℝ) ^ 2 * empCov τ τ s t := by
  classical
  let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  rw [show (fun ρ ↦ dropCovUU τ ρ s t) = fun ρ ↦ (ρ s * ρ t) * empCov τ τ s t by
    ext ρ; simp only [dropCovUU_eq_diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring]
  rw [integral_mul_const]
  by_cases hst : s = t
  · subst hst
    have hcomp : ∫ ρ : Fin d_u → ℝ, ρ s * ρ s ∂(bernoulliMaskMeasure d_u p) =
        ∫ x : ℝ, x * x ∂μ := by
      simpa [bernoulliMaskMeasure_def] using MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin d_u ↦ μ) (f := fun x : ℝ ↦ x * x)
        (aestronglyMeasurable_id.mul aestronglyMeasurable_id) (i := s)
    rw [hcomp, ProbabilityTheory.integral_bernoulliMeasure]; simp
  · let g : Fin d_u → ℝ → ℝ := fun i x ↦ if i = s ∨ i = t then x else 1
    have hpi : ∫ ρ : Fin d_u → ℝ, ρ s * ρ t ∂(bernoulliMaskMeasure d_u p) =
        ∏ i : Fin d_u, ∫ x : ℝ, g i x ∂μ := by
      rw [show (fun ρ : Fin d_u → ℝ ↦ ρ s * ρ t) = fun ρ ↦ ∏ i : Fin d_u, g i (ρ i) from
        funext fun ρ ↦ (prod_ite_or_eq_mul hst ρ).symm]
      simpa [bernoulliMaskMeasure_def] using
        MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin d_u ↦ μ) g
    have hsplit : (∏ i : Fin d_u, ∫ x : ℝ, g i x ∂μ) = (p : ℝ) ^ 2 := by
      rw [show (fun i : Fin d_u ↦ ∫ x : ℝ, g i x ∂μ) =
        fun i ↦ if i = s ∨ i = t then ∫ x : ℝ, x ∂μ else ∫ _ : ℝ, (1 : ℝ) ∂μ by
          ext i; by_cases hi : i = s ∨ i = t <;> simp [g, hi]]
      simpa [μ, ProbabilityTheory.integral_bernoulliMeasure, sq] using
        prod_ite_or_eq_mul hst (fun _ ↦ ∫ x : ℝ, x ∂μ)
    rw [hpi, hsplit, ite_eq_right_iff.mpr fun h ↦ absurd h hst]

/-- Exact dropout covariance expectation identity:
`E[dropCovUU τ ρ] = p(1 - p) diag(empCov τ τ) + p^2 empCov τ τ`. -/
theorem integral_dropCovUU_eq {d_u J : ℕ} (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (p : unitInterval) :
    ∫ ρ, dropCovUU τ ρ ∂(bernoulliMaskMeasure d_u p) =
      ((p : ℝ) * (1 - (p : ℝ))) • Matrix.diagonal (Matrix.diag (empCov τ τ)) +
        ((p : ℝ) ^ 2) • empCov τ τ := by
  classical
  ext s t; rw [integral_dropCovUU_apply, integral_dropCovUU_entry]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diag_apply,
    smul_eq_mul]
  by_cases hst : s = t
  · subst hst; simp; ring
  · simp [hst]

/-- Loewner lower bound on the expected dropout covariance for `2 ≤ J`:
`p (1 - p) diag(empCov τ τ) ≤ E[dropCovUU τ ρ]`. -/
theorem loewner_le_integral_dropCovUU {d_u J : ℕ} (hJ : 2 ≤ J)
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) (p : unitInterval) :
    ((p : ℝ) * (1 - (p : ℝ))) • Matrix.diagonal (Matrix.diag (empCov τ τ)) ≤
      ∫ ρ, dropCovUU τ ρ ∂(bernoulliMaskMeasure d_u p) := by
  rw [integral_dropCovUU_eq, Matrix.le_iff, add_sub_cancel_left, ← Matrix.nonneg_iff_posSemidef]
  exact ((posSemidef_empCov_self hJ τ).smul (sq_nonneg (p : ℝ))).nonneg

private lemma quadForm_eq_sum {d_u d_z : ℕ} (G : Matrix (Fin d_z) (Fin d_u) ℝ)
    (A : Matrix (Fin d_u) (Fin d_u) ℝ) (v : EuclideanSpace ℝ (Fin d_z)) :
    ⟪v, WithLp.toLp 2 ((G * A * Gᵀ) *ᵥ v.ofLp)⟫_ℝ =
      ∑ s : Fin d_u, ∑ t : Fin d_u, (Gᵀ *ᵥ v.ofLp) s * (A s t * (Gᵀ *ᵥ v.ofLp) t) := by
  have h1 : ⟪v, WithLp.toLp 2 ((G * A * Gᵀ) *ᵥ v.ofLp)⟫_ℝ =
      (Gᵀ *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ (Gᵀ *ᵥ v.ofLp)) := by
    calc ⟪v, WithLp.toLp 2 ((G * A * Gᵀ) *ᵥ v.ofLp)⟫_ℝ
        = v.ofLp ⬝ᵥ ((G * A * Gᵀ) *ᵥ v.ofLp) := by simp [PiLp.inner_apply, dotProduct, mul_comm]
      _ = v.ofLp ⬝ᵥ (G *ᵥ (A *ᵥ (Gᵀ *ᵥ v.ofLp))) := by simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (Gᵀ *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ (Gᵀ *ᵥ v.ofLp)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1]; simp only [dotProduct, Matrix.mulVec, mul_sum]

/-- Linearity of the expected quadratic form `E[⟪v, (G * dropCovUU τ ρ * Gᵀ) v⟫]` under
`bernoulliMaskMeasure d_u p`. -/
theorem integral_quadForm_dropCovUU {d_u d_z J : ℕ}
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) (p : unitInterval)
    (G : Matrix (Fin d_z) (Fin d_u) ℝ) (v : EuclideanSpace ℝ (Fin d_z)) :
    ∫ ρ, ⟪v, WithLp.toLp 2 ((G * dropCovUU τ ρ * Gᵀ) *ᵥ v.ofLp)⟫_ℝ
        ∂(bernoulliMaskMeasure d_u p) =
      ⟪v, WithLp.toLp 2
        ((G * (∫ ρ, dropCovUU τ ρ ∂(bernoulliMaskMeasure d_u p)) * Gᵀ) *ᵥ v.ofLp)⟫_ℝ := by
  let w := Gᵀ *ᵥ v.ofLp
  have hL : (fun ρ ↦ ⟪v, WithLp.toLp 2 ((G * dropCovUU τ ρ * Gᵀ) *ᵥ v.ofLp)⟫_ℝ) =
      fun ρ ↦ ∑ s : Fin d_u, ∑ t : Fin d_u, w s * (dropCovUU τ ρ s t * w t) :=
    funext fun ρ ↦ quadForm_eq_sum G (dropCovUU τ ρ) v
  rw [hL, quadForm_eq_sum, integral_double_sum _ fun s t ↦
    ((integrable_dropCovUU_entry τ p s t).mul_const (w t)).const_mul (w s)]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ by
    rw [integral_const_mul, integral_mul_const, integral_dropCovUU_apply]

/-- Lower bound on the expected quadratic form when every diagonal entry of `empCov τ τ` is
bounded below by `cMin` (`2 ≤ J`). -/
theorem le_integral_quadForm_dropCovUU {d_u d_z J : ℕ} (hJ : 2 ≤ J)
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) (p : unitInterval)
    (G : Matrix (Fin d_z) (Fin d_u) ℝ) (v : EuclideanSpace ℝ (Fin d_z))
    {cMin : ℝ} (hc : ∀ s : Fin d_u, cMin ≤ empCov τ τ s s) :
    ((p : ℝ) * (1 - (p : ℝ))) * cMin * ‖WithLp.toLp 2 (Gᵀ *ᵥ v.ofLp)‖ ^ 2 ≤
      ∫ ρ, ⟪v, WithLp.toLp 2 ((G * dropCovUU τ ρ * Gᵀ) *ᵥ v.ofLp)⟫_ℝ
        ∂(bernoulliMaskMeasure d_u p) := by
  rw [integral_quadForm_dropCovUU]
  set Cbar := ∫ ρ, dropCovUU τ ρ ∂(bernoulliMaskMeasure d_u p)
  set D := ((p : ℝ) * (1 - (p : ℝ))) • Matrix.diagonal (Matrix.diag (empCov τ τ))
  have hDle :
      (Gᵀ *ᵥ v.ofLp) ⬝ᵥ (D *ᵥ (Gᵀ *ᵥ v.ofLp)) ≤ (Gᵀ *ᵥ v.ofLp) ⬝ᵥ (Cbar *ᵥ (Gᵀ *ᵥ v.ofLp)) := by
    have h := (Matrix.le_iff.mp (loewner_le_integral_dropCovUU hJ τ p)).dotProduct_mulVec_nonneg
      (Gᵀ *ᵥ v.ofLp)
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial] at h; linarith
  have hDval : (Gᵀ *ᵥ v.ofLp) ⬝ᵥ (D *ᵥ (Gᵀ *ᵥ v.ofLp)) =
      ((p : ℝ) * (1 - (p : ℝ))) * ∑ s : Fin d_u, empCov τ τ s s * (Gᵀ *ᵥ v.ofLp) s ^ 2 := by
    rw [show D *ᵥ (Gᵀ *ᵥ v.ofLp) = ((p : ℝ) * (1 - (p : ℝ))) •
        (Matrix.diagonal (Matrix.diag (empCov τ τ)) *ᵥ (Gᵀ *ᵥ v.ofLp)) from
      Matrix.smul_mulVec _ _ _, dotProduct_smul, smul_eq_mul]
    congr 1; simp only [Matrix.mulVec_diagonal, dotProduct, Matrix.diag_apply]
    exact sum_congr rfl fun s _ ↦ by ring
  have hcoeff : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
  have hnorm : ‖WithLp.toLp 2 (Gᵀ *ᵥ v.ofLp)‖ ^ 2 = ∑ s : Fin d_u, (Gᵀ *ᵥ v.ofLp) s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  calc ((p : ℝ) * (1 - (p : ℝ))) * cMin * ‖WithLp.toLp 2 (Gᵀ *ᵥ v.ofLp)‖ ^ 2
      = ((p : ℝ) * (1 - (p : ℝ))) * ∑ s : Fin d_u, cMin * (Gᵀ *ᵥ v.ofLp) s ^ 2 := by
          rw [hnorm, mul_sum, mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
    _ ≤ ((p : ℝ) * (1 - (p : ℝ))) * ∑ s : Fin d_u, empCov τ τ s s * (Gᵀ *ᵥ v.ofLp) s ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hc s) (sq_nonneg _)) hcoeff
    _ = (Gᵀ *ᵥ v.ofLp) ⬝ᵥ (D *ᵥ (Gᵀ *ᵥ v.ofLp)) := hDval.symm
    _ ≤ (Gᵀ *ᵥ v.ofLp) ⬝ᵥ (Cbar *ᵥ (Gᵀ *ᵥ v.ofLp)) := hDle
    _ = ⟪v, WithLp.toLp 2 ((G * Cbar * Gᵀ) *ᵥ v.ofLp)⟫_ℝ := by
          rw [quadForm_eq_sum]; simp only [dotProduct, Matrix.mulVec, mul_sum]

end DropoutExpectation

/-! ### 4. EKI Subspace Property and DEKI Dynamics -/

section Dynamics

/-- Single step of vanilla Tikhonov EKI. -/
noncomputable def ekiStep {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (h : ℝ)
    (u : Fin J → EuclideanSpace ℝ (Fin d_u)) (j : Fin J) : EuclideanSpace ℝ (Fin d_u) :=
  let τ := fun k ↦ ensDev u k
  let η := fun k ↦ ensDev (fun i ↦ H (u i)) k
  u j + WithLp.toLp 2 ((h • empCov τ η * (h • empCov η η + 1)⁻¹) *ᵥ (z - H (u j)).ofLp)

/-- Subspace property of vanilla EKI: every updated ensemble member stays in the linear span of
the current ensemble. -/
theorem ekiStep_mem_span {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (h : ℝ)
    (u : Fin J → EuclideanSpace ℝ (Fin d_u)) (j : Fin J) :
    ekiStep H z h u j ∈ Submodule.span ℝ (Set.range u) := by
  have hmean : ensMean u ∈ Submodule.span ℝ (Set.range u) :=
    ensMean_def u ▸ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩)
  have hdev : ∀ k : Fin J, ensDev u k ∈ Submodule.span ℝ (Set.range u) := fun k ↦
    ensDev_def u k ▸ Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩) hmean
  let τ := fun k ↦ ensDev u k; let η := fun k ↦ ensDev (fun i ↦ H (u i)) k
  let w : Fin d_z → ℝ := (h • empCov η η + 1)⁻¹ *ᵥ (z - H (u j)).ofLp
  have hcovVec : WithLp.toLp 2 ((h • empCov τ η) *ᵥ w) =
      (h * ((J : ℝ) - 1)⁻¹) • ∑ k : Fin J, ((η k).ofLp ⬝ᵥ w) • τ k := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Finset.sum_apply, mul_sum, sum_mul]
    rw [Finset.sum_comm]; refine sum_congr rfl fun k _ ↦ ?_; rw [← mul_sum]
    simp only [Matrix.smul_apply, empCov_apply, smul_eq_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [show ekiStep H z h u j = u j + WithLp.toLp 2 ((h • empCov τ η) *ᵥ w) by
    simp [ekiStep, τ, η, w, Matrix.mulVec_mulVec], hcovVec]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hdev k)))

/-- Single mean update of DEKI. -/
noncomputable def dekiMeanStep {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (hTilde : ℝ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) : EuclideanSpace ℝ (Fin d_u) :=
  uBar + WithLp.toLp 2
    ((hTilde • dropCovUZ H uBar τ ρ * (1 + hTilde • dropCovZZ H uBar τ ρ)⁻¹) *ᵥ
      (z - H uBar).ofLp)

/-- Gauss-Newton comparison step using the Jacobian `jacMatrix H uBar`. -/
noncomputable def gaussNewtonStep {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z))
    (z : EuclideanSpace ℝ (Fin d_z)) (hTilde : ℝ)
    (uBar : EuclideanSpace ℝ (Fin d_u)) (τ : Fin J → EuclideanSpace ℝ (Fin d_u))
    (ρ : Fin d_u → ℝ) : EuclideanSpace ℝ (Fin d_u) :=
  let C := dropCovUU τ ρ
  let G := jacMatrix H uBar
  uBar + WithLp.toLp 2 ((hTilde • C * Gᵀ * (1 + hTilde • (G * C * Gᵀ))⁻¹) *ᵥ (z - H uBar).ofLp)

/-- Single deviation update of DEKI using a linearized matrix `Hlin`. -/
noncomputable def dekiDevStep {d_u d_z J : ℕ} (Hlin : Matrix (Fin d_z) (Fin d_u) ℝ) (h : ℝ)
    (τ : Fin J → EuclideanSpace ℝ (Fin d_u)) (j : Fin J) : EuclideanSpace ℝ (Fin d_u) :=
  let C := empCov τ τ
  τ j - WithLp.toLp 2 ((h • C * Hlinᵀ * (1 + h • (Hlin * C * Hlinᵀ))⁻¹ * Hlin) *ᵥ (τ j).ofLp)

/-- Adaptive-stepsize DEKI deviation sequence with `h_n = θ * ‖C_n^{uu}‖⁻¹`. -/
noncomputable def dekiDevSeq {d_u d_z J : ℕ} (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ : ℝ)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) : ℕ → Fin J → EuclideanSpace ℝ (Fin d_u)
  | 0 => τ₀
  | n + 1 =>
    let τ := dekiDevSeq Hlin θ τ₀ n
    dekiDevStep (Hlin n) (θ * ‖empCov τ τ‖⁻¹) τ

@[simp] lemma dekiDevSeq_zero {d_u d_z J : ℕ} (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ : ℝ)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) : dekiDevSeq Hlin θ τ₀ 0 = τ₀ := rfl

lemma dekiDevSeq_succ {d_u d_z J : ℕ} (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ : ℝ)
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (n : ℕ) :
    dekiDevSeq Hlin θ τ₀ (n + 1) = dekiDevStep (Hlin n)
      (θ * ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖⁻¹)
      (dekiDevSeq Hlin θ τ₀ n) := rfl

/-- Adaptive-stepsize DEKI mean sequence with `h̃_n = μ * ‖C_n^{uu}‖⁻¹` driven by dropout masks
`ρ : ℕ → Fin d_u → ℝ`. -/
noncomputable def dekiMeanSeq {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (z : EuclideanSpace ℝ (Fin d_z))
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ μ : ℝ) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (ρ : ℕ → Fin d_u → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d_u)
  | 0 => uBar₀
  | n + 1 =>
    let τ := dekiDevSeq Hlin θ τ₀ n
    dekiMeanStep H z (μ * ‖empCov τ τ‖⁻¹) (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ n) τ (ρ n)

@[simp] lemma dekiMeanSeq_zero {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (z : EuclideanSpace ℝ (Fin d_z))
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ μ : ℝ) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (ρ : ℕ → Fin d_u → ℝ) :
    dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ 0 = uBar₀ := rfl

lemma dekiMeanSeq_succ {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (z : EuclideanSpace ℝ (Fin d_z))
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ μ : ℝ) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) (ρ : ℕ → Fin d_u → ℝ) (n : ℕ) :
    dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ (n + 1) = dekiMeanStep H z
      (μ * ‖empCov (dekiDevSeq Hlin θ τ₀ n) (dekiDevSeq Hlin θ τ₀ n)‖⁻¹)
      (dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ n) (dekiDevSeq Hlin θ τ₀ n) (ρ n) := rfl

/-- The linear DEKI deviation update preserves the zero-sum property of deviations. -/
theorem sum_dekiDevStep_eq_zero {d_u d_z J : ℕ} (Hlin : Matrix (Fin d_z) (Fin d_u) ℝ) (h : ℝ)
    {τ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ : ∑ j : Fin J, τ j = 0) :
    ∑ j : Fin J, dekiDevStep Hlin h τ j = 0 := by
  let M : Matrix (Fin d_u) (Fin d_u) ℝ :=
    h • empCov τ τ * Hlinᵀ * (1 + h • (Hlin * empCov τ τ * Hlinᵀ))⁻¹ * Hlin
  have heq : ∀ j : Fin J, dekiDevStep Hlin h τ j = τ j - M.toEuclideanLin (τ j) := fun _ ↦ rfl
  simp_rw [heq, sum_sub_distrib, hτ, zero_sub, neg_eq_zero, ← map_sum, hτ, map_zero]

/-- All iterates of `dekiDevSeq` remain zero-sum whenever `∑ j, τ₀ j = 0`. -/
theorem sum_dekiDevSeq_eq_zero {d_u d_z J : ℕ} (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ : ℝ)
    {τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)} (hτ : ∑ j : Fin J, τ₀ j = 0) (n : ℕ) :
    ∑ j : Fin J, dekiDevSeq Hlin θ τ₀ n j = 0 := by
  induction n with
  | zero => exact hτ
  | succ n ih => rw [dekiDevSeq_succ]; exact sum_dekiDevStep_eq_zero (Hlin n) _ ih

/-- The `n`-th iterate `dekiMeanSeq ... ρ n` depends only on the prefix `ρ 0, ..., ρ (n - 1)`. -/
theorem dekiMeanSeq_eq_of_prefix {d_u d_z J : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (z : EuclideanSpace ℝ (Fin d_z))
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (θ μ : ℝ) (uBar₀ : EuclideanSpace ℝ (Fin d_u))
    (τ₀ : Fin J → EuclideanSpace ℝ (Fin d_u)) {ρ₁ ρ₂ : ℕ → Fin d_u → ℝ} {n : ℕ}
    (hpref : ∀ k < n, ρ₁ k = ρ₂ k) :
    dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ₁ n = dekiMeanSeq H z Hlin θ μ uBar₀ τ₀ ρ₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dekiMeanSeq_succ, ih fun k hk ↦ hpref k (Nat.lt_succ_of_lt hk),
      hpref n (Nat.lt_succ_self n)]

end Dynamics

/-! ### 5. Standing Assumptions, Remark on Linearization Bounds, and Reduced QR -/

section Assumptions

/-- Uniform second-derivative (`C^2` Hessian) bound on a vector-valued forward map `H`. -/
def HasBoundedHessian {d_u d_z : ℕ}
    (H : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_z)) (Hbound : ℝ) : Prop :=
  ContDiff ℝ 2 H ∧ 0 < Hbound ∧ ∀ u : EuclideanSpace ℝ (Fin d_u),
    Real.sqrt (∑ s : Fin d_z,
      ‖fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ (H w).ofLp s) v) u‖ ^ 2) ≤ Hbound

/-- Uniform spectral sandwich `(γ ^ 2) • 1 ≤ (Hlin n)ᵀ * Hlin n ≤ (M ^ 2) • 1` on a sequence
of linearized operators `Hlin`. -/
def HasBoundedLinearizations {d_u d_z : ℕ}
    (Hlin : ℕ → Matrix (Fin d_z) (Fin d_u) ℝ) (γ M : ℝ) : Prop :=
  0 < γ ∧ γ ≤ M ∧ ∀ n : ℕ,
    (γ ^ 2) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) ≤ (Hlin n)ᵀ * Hlin n ∧
      (Hlin n)ᵀ * Hlin n ≤ (M ^ 2) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ)

/-- `L`-smoothness of a differentiable scalar objective `f` (`L > 0`). -/
def IsLSmooth {d_u : ℕ} (f : EuclideanSpace ℝ (Fin d_u) → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 < L ∧
    ∀ u v : EuclideanSpace ℝ (Fin d_u), ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖

/-- Quadratic descent upper bound for an `L`-smooth function. -/
theorem IsLSmooth.descent_le {d_u : ℕ} {f : EuclideanSpace ℝ (Fin d_u) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) (u v : EuclideanSpace ℝ (Fin d_u)) :
    f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2 := by
  rcases hf with ⟨hdiff, _, hlip⟩
  let d : EuclideanSpace ℝ (Fin d_u) := v - u
  let φ : ℝ → ℝ := fun t ↦ f (u + t • d) - f u - t * ⟪gradient f u, d⟫_ℝ
  let B : ℝ → ℝ := fun t ↦ (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ u + s • d) d t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const d).const_add u
  have hφ : ∀ t : ℝ, HasDerivAt φ (⟪gradient f (u + t • d) - gradient f u, d⟫_ℝ) t := fun t ↦ by
    have hfcomp : HasDerivAt (fun s : ℝ ↦ f (u + s • d)) (⟪gradient f (u + t • d), d⟫_ℝ) t := by
      simpa only [Function.comp_def, (hdiff (u + t • d)).hasGradientAt.fderiv_apply] using
        (hdiff (u + t • d)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f u, d⟫_ℝ) (⟪gradient f u, d⟫_ℝ) t := by
      simpa using (hasDerivAt_id t).mul_const (⟪gradient f u, d⟫_ℝ)
    exact ((hfcomp.sub_const (f u)).fun_sub hlin).congr_deriv (by rw [inner_sub_left])
  have hB : ∀ t : ℝ, HasDerivAt B (L * t * ‖d‖ ^ 2) t := fun t ↦
    ((((hasDerivAt_id t).pow 2).const_mul (L / 2)).mul_const (‖d‖ ^ 2)).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq, mul_one]; ring)
  have hmono : MonotoneOn (fun s ↦ B s - φ s) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ ((hB t).fun_sub (hφ t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hB t).fun_sub (hφ t)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [((hB t).fun_sub (hφ t)).deriv]
    have hgrad := hlip (u + t • d) u
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (interior_subset ht).1] at hgrad
    nlinarith [(real_inner_le_norm (gradient f (u + t • d) - gradient f u) d).trans
      (mul_le_mul_of_nonneg_right hgrad (norm_nonneg d))]
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [B, φ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_smul, add_zero, sub_self, one_pow, mul_one, one_smul] at h01
  rw [add_sub_cancel u v] at h01; linarith

/-- Polyak-Łojasiewicz (PL) condition for `f` with global minimum `fMin` and constant `c > 0`. -/
def SatisfiesPL {d_u : ℕ} (f : EuclideanSpace ℝ (Fin d_u) → ℝ) (fMin c : ℝ) : Prop :=
  0 < c ∧ (∀ u : EuclideanSpace ℝ (Fin d_u), fMin ≤ f u) ∧
    (∃ u : EuclideanSpace ℝ (Fin d_u), f u = fMin) ∧
    ∀ u : EuclideanSpace ℝ (Fin d_u), c * (f u - fMin) ≤ ‖gradient f u‖ ^ 2

private lemma transpose_mul_self_le_sq_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : ℝ} (hM : ‖A‖ ≤ M) : Aᵀ * A ≤ (M ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((Matrix.isHermitian_one.smul (IsSelfAdjoint.all (M ^ 2))).sub (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A)), fun x ↦ ?_⟩
  let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let Av : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ vx.ofLp)
  have hsq : ‖Av‖ ^ 2 ≤ M ^ 2 * ‖vx‖ ^ 2 := by
    have hop := (A.l2_opNorm_mulVec vx).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg vx))
    nlinarith [norm_nonneg Av, norm_nonneg vx]
  have hnormx : x ⬝ᵥ x = ‖vx‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [vx, dotProduct, Real.norm_eq_abs, sq]
  have hnormAx : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ‖Av‖ ^ 2 := by
    rw [show x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose],
      EuclideanSpace.norm_sq_eq]; simp [vx, Av, dotProduct, Real.norm_eq_abs, sq]
  simp only [star_trivial]; rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, hnormx, hnormAx]; linarith

private lemma self_le_l2_opNorm_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : A ≤ ‖A‖ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all ‖A‖)).sub hA, fun x ↦ ?_⟩
  let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hnormx : x ⬝ᵥ x = ‖vx‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [vx, dotProduct, Real.norm_eq_abs, sq]
  have hle : x ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ * ‖vx‖ ^ 2 := by
    rw [show x ⬝ᵥ (A *ᵥ x) = ⟪vx, WithLp.toLp 2 (A *ᵥ vx.ofLp)⟫_ℝ by
      simp [vx, PiLp.inner_apply, dotProduct, mul_comm]]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec vx) (norm_nonneg vx)).trans_eq (by ring))
  simp only [star_trivial]; rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, hnormx]; linarith

/-- Normal matrix identity `H_nᵀ * H_n = G_nᵀ * G_n + C0InvSqrtᵀ * C0InvSqrt` for the
vertically stacked linearization `H_n = [G_n; C0InvSqrt]`. -/
theorem remark_linearize_transpose_mul {d_u d_y : ℕ}
    (G_n : Matrix (Fin d_y) (Fin d_u) ℝ) (C0InvSqrt : Matrix (Fin d_u) (Fin d_u) ℝ) :
    let H_n : Matrix (Fin (d_y + d_u)) (Fin d_u) ℝ :=
      Matrix.of (fun i j ↦ Fin.addCases (fun a ↦ G_n a j) (fun b ↦ C0InvSqrt b j) i)
    H_nᵀ * H_n = G_nᵀ * G_n + C0InvSqrtᵀ * C0InvSqrt := by
  intro H_n; ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (sum_congr rfl fun a _ ↦ by simp [H_n])
    (sum_congr rfl fun b _ ↦ by simp [H_n])

/-- Loewner spectral sandwich for the vertically stacked linearization `H_n = [G_n; C0InvSqrt]`
when `‖G_n‖ ≤ M_G` and `(γ₀ ^ 2) • 1 ≤ C0InvSqrtᵀ * C0InvSqrt`. -/
theorem remark_linearize_bounds {d_u d_y : ℕ}
    (G_n : Matrix (Fin d_y) (Fin d_u) ℝ) (C0InvSqrt : Matrix (Fin d_u) (Fin d_u) ℝ)
    {M_G γ₀ : ℝ} (hG : ‖G_n‖ ≤ M_G)
    (hC0 : (γ₀ ^ 2) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) ≤ C0InvSqrtᵀ * C0InvSqrt) :
    let H_n : Matrix (Fin (d_y + d_u)) (Fin d_u) ℝ :=
      Matrix.of (fun i j ↦ Fin.addCases (fun a ↦ G_n a j) (fun b ↦ C0InvSqrt b j) i)
    (γ₀ ^ 2) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) ≤ H_nᵀ * H_n ∧
      H_nᵀ * H_n ≤ (M_G ^ 2 + ‖C0InvSqrtᵀ * C0InvSqrt‖) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) := by
  intro H_n; rw [remark_linearize_transpose_mul G_n C0InvSqrt]; refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hGtG : (G_nᵀ * G_n).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self G_n
    rw [show G_nᵀ * G_n + C0InvSqrtᵀ * C0InvSqrt - (γ₀ ^ 2) • (1 : Matrix (Fin d_u) (Fin d_u) ℝ) =
        G_nᵀ * G_n + (C0InvSqrtᵀ * C0InvSqrt - (γ₀ ^ 2) • 1) by abel]
    exact hGtG.add (Matrix.le_iff.mp hC0)
  · have h2 := self_le_l2_opNorm_smul_one (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self C0InvSqrt)
    exact (add_le_add (transpose_mul_self_le_sq_norm G_n hG) h2).trans_eq (add_smul _ _ _).symm

/-- Reduced QR formula for the cross-covariance pseudoinverse quotient:
given `T = V * Q` and `Y = W * R` with `Vᵀ * V = 1`, `IsUnit (Q * Qᵀ)`, and `2 ≤ J`,
`((J - 1)⁻¹ • (Y * Tᵀ)) * ((J - 1)⁻¹ • (T * Tᵀ)).covariancePseudoInverse` equals
`W * (R * Qᵀ * (Q * Qᵀ)⁻¹) * Vᵀ`. -/
theorem reduced_qr_pseudoinverse_eq {d_u d_y J r r' : ℕ} (hJ : 2 ≤ J)
    {T : Matrix (Fin d_u) (Fin J) ℝ} {Y : Matrix (Fin d_y) (Fin J) ℝ}
    {V : Matrix (Fin d_u) (Fin r) ℝ} {Q : Matrix (Fin r) (Fin J) ℝ}
    {W : Matrix (Fin d_y) (Fin r') ℝ} {R : Matrix (Fin r') (Fin J) ℝ}
    (hT : T = V * Q) (hY : Y = W * R) (hV : Vᵀ * V = 1) (hQ : IsUnit (Q * Qᵀ)) :
    ((J : ℝ) - 1)⁻¹ • (Y * Tᵀ) *
        (((J : ℝ) - 1)⁻¹ • (T * Tᵀ)).covariancePseudoInverse =
      W * (R * Qᵀ * (Q * Qᵀ)⁻¹) * Vᵀ := by
  let Λ : Matrix (Fin r) (Fin r) ℝ := Q * Qᵀ
  have hΛdet : IsUnit Λ.det := (Matrix.isUnit_iff_isUnit_det Λ).mp hQ
  have hΛL : Λ⁻¹ * Λ = 1 := Matrix.nonsing_inv_mul Λ hΛdet
  have hΛR : Λ * Λ⁻¹ = 1 := Matrix.mul_nonsing_inv Λ hΛdet
  have hTTt : T * Tᵀ = V * Λ * Vᵀ := by
    rw [hT, Matrix.transpose_mul]; simp only [Λ, Matrix.mul_assoc]
  have hCD : T * Tᵀ * (V * Λ⁻¹ * Vᵀ) = V * Vᵀ := by
    rw [hTTt]; simp only [Matrix.mul_assoc]; simp only [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
    simp only [← Matrix.mul_assoc Λ Λ⁻¹, hΛR, Matrix.one_mul]
  have hDC : V * Λ⁻¹ * Vᵀ * (T * Tᵀ) = V * Vᵀ := by
    rw [hTTt]; simp only [Matrix.mul_assoc]; simp only [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
    simp only [← Matrix.mul_assoc Λ⁻¹ Λ, hΛL, Matrix.one_mul]
  have hTTt_psd : (T * Tᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose T
  have hVVt : (V * Vᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self V
  have hpinv : (T * Tᵀ).covariancePseudoInverse = V * Λ⁻¹ * Vᵀ := by
    refine (Matrix.eq_covariancePseudoInverse_of_penrose hTTt_psd ?_ ?_ (hCD ▸ hVVt)
      (hDC ▸ hVVt)).symm
    · rw [hCD, hTTt]; simp only [Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
    · rw [Matrix.mul_assoc (V * Λ⁻¹ * Vᵀ), hCD]; simp only [Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
  have hJsub : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  rw [Matrix.covariancePseudoInverse_smul (T * Tᵀ) (inv_nonneg.mpr hJsub.le), hpinv, inv_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hJsub.ne', one_smul,
    hY, hT, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]; simp only [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, Λ]

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {m r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ = ‖Uᵀ * U‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
  have hone : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun _ ↦ by simp
  rw [hU] at h1; nlinarith [norm_nonneg U]

/-- Left and right multiplication by matrices with orthonormal columns preserves the `ℓ²`
operator norm: `‖W * A * Vᵀ‖ = ‖A‖` whenever `Vᵀ * V = 1` and `Wᵀ * W = 1`. -/
theorem l2_opNorm_orth_mul_orth {d_u d_y r r' : ℕ}
    {V : Matrix (Fin d_u) (Fin r) ℝ} {W : Matrix (Fin d_y) (Fin r') ℝ}
    (A : Matrix (Fin r') (Fin r) ℝ) (hV : Vᵀ * V = 1) (hW : Wᵀ * W = 1) :
    ‖W * A * Vᵀ‖ = ‖A‖ := by
  have hVle := l2_opNorm_le_one_of_transpose_mul_self_eq_one hV
  have hWle := l2_opNorm_le_one_of_transpose_mul_self_eq_one hW
  have hVtle : ‖Vᵀ‖ ≤ 1 := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hWtle : ‖Wᵀ‖ ≤ 1 := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hmul3 : ∀ {a b c d : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ)
      (Z : Matrix (Fin c) (Fin d) ℝ), ‖X‖ ≤ 1 → ‖Z‖ ≤ 1 → ‖X * Y * Z‖ ≤ ‖Y‖ := fun X Y Z hX hZ ↦
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (by calc (‖X‖ * ‖Y‖) * ‖Z‖ ≤ (1 * ‖Y‖) * 1 := by gcongr
        _ = ‖Y‖ := by ring)
  refine le_antisymm (hmul3 W A Vᵀ hWle hVtle) ?_
  conv_lhs => rw [show A = Wᵀ * (W * A * Vᵀ) * V by
    conv_lhs => rw [← Matrix.one_mul A, ← Matrix.mul_one A, ← hW, ← hV]
    simp only [Matrix.mul_assoc]]
  exact hmul3 Wᵀ (W * A * Vᵀ) V hWtle hVle

end Assumptions

end Papers.arxiv_2308_16784
