module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2310_19807.FisherBounds

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Empirical Natural Policy Gradient Objective and Sample Complexity

Population and empirical quadratic natural policy gradient (NPG) objectives, single-sample policy
gradient and outer-product Fisher estimators, pairwise-orthogonal Euclidean variance reduction,
federated `N`-agent `B`-trajectory mean-squared error bounds on general probability measure spaces,
and the sample complexity bound for estimating the exact NPG direction.

## Main declarations

- **Quadratic NPG objective and single-sample estimators**: `npgQuadLoss`, `npgQuadLoss_sub_eq`,
  `npgQuadLoss_min_iff`, `npgQuadLoss_avg_eq`, `samplePolicyGrad`, `norm_samplePolicyGrad_le`,
  `sampleFisherMatrix`, `sampleFisherMatrix_isHermitian`, `matVec_sampleFisherMatrix_eq`,
  `inner_sampleFisherMatrix_eq`, `sampleFisherMatrix_posSemidef`, `inner_sampleFisherMatrix_le`,
  `norm_matVec_sampleFisherMatrix_le`.
- **Pairwise-orthogonal Euclidean variance reduction**: `expected_norm_sub_mean_sq_eq`,
  `expected_norm_sub_mean_sq_le`, `expected_norm_avg_sub_sq_le`.
- **Federated empirical estimators and sample complexity**: `agentEmpiricalGrad`,
  `fedEmpiricalGrad`, `fedEmpiricalGrad_eq_prod_avg`, `agentEmpiricalFisher`,
  `fedEmpiricalFisher`, `fedEmpiricalFisher_zero_eq_prod_avg`, `fedEmpiricalFisher_isHermitian`,
  `inner_fedEmpiricalFisher_ge`, `federated_grad_mse_le`, `federated_fisher_vec_mse_le`,
  `measurable_matrix_inv`, `measurable_matVec`, `integrable_norm_exactNpgDir_sub_sq`,
  `npgSampleComplexityConst`, `norm_exactNpgDir_sub_sq_le`, `npg_direction_sample_complexity`,
  `agentEmpiricalFisher_posSemidef`, `inner_agentEmpiricalFisher_le`, `norm_agentEmpiricalGrad_le`,
  `norm_fedEmpiricalGrad_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Section 4 and
Appendix A):

- `\label{eq:empirical_object}` (and population quadratic NPG objective): `npgQuadLoss`,
  `npgQuadLoss_sub_eq`, `npgQuadLoss_min_iff`, `npgQuadLoss_avg_eq`, `samplePolicyGrad`,
  `norm_samplePolicyGrad_le`, `sampleFisherMatrix`, `sampleFisherMatrix_isHermitian`,
  `matVec_sampleFisherMatrix_eq`, `inner_sampleFisherMatrix_eq`, `sampleFisherMatrix_posSemidef`,
  `inner_sampleFisherMatrix_le`, `norm_matVec_sampleFisherMatrix_le`.
- `\label{lemma:sample_complexity}`: `expected_norm_sub_mean_sq_le`,
  `expected_norm_avg_sub_sq_le`, `agentEmpiricalGrad`, `fedEmpiricalGrad`,
  `fedEmpiricalGrad_eq_prod_avg`, `agentEmpiricalFisher`, `fedEmpiricalFisher`,
  `federated_grad_mse_le`, `federated_fisher_vec_mse_le`, `npgSampleComplexityConst`,
  `npg_direction_sample_complexity`. (See `FisherConcentration.lean` for the damped empirical
  Fisher instantiation `fedEmpirical_npg_direction_sample_complexity` eliminating any pointwise
  empirical curvature lower bound.)

## Formalization Notes

`npgQuadLoss` repairs the concave sign/factor discrepancy in Eqs. (24) and (26) (Formalization
Note #2 in `Papers/arxiv_2310_19807/README.md`).
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Population and empirical quadratic NPG loss and single-sample estimators -/

section QuadraticNpgAndSampleEstimators

variable {d : ℕ}

/-- Quadratic natural policy gradient loss `(1 / 2) * ⟪w, matVec F w⟫ - ⟪w, g⟫` whose unique
global minimizer for positive definite `F` is `exactNpgDir F g = F⁻¹ g`. -/
noncomputable def npgQuadLoss (F : Matrix (Fin d) (Fin d) ℝ)
    (g w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪w, matVec F w⟫ - ⟪w, g⟫

/-- Definitional unfolding of `npgQuadLoss`. -/
theorem npgQuadLoss_def (F : Matrix (Fin d) (Fin d) ℝ) (g w : EuclideanSpace ℝ (Fin d)) :
    npgQuadLoss F g w = (1 / 2 : ℝ) * ⟪w, matVec F w⟫ - ⟪w, g⟫ := by rfl

/-- Exact quadratic completion of `npgQuadLoss` around `exactNpgDir F g` when `F` is positive
definite. -/
theorem npgQuadLoss_sub_eq {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosDef)
    (g w : EuclideanSpace ℝ (Fin d)) :
    npgQuadLoss F g w - npgQuadLoss F g (exactNpgDir F g) =
      (1 / 2 : ℝ) * ⟪w - exactNpgDir F g, matVec F (w - exactNpgDir F g)⟫ := by
  rw [npgQuadLoss_def, npgQuadLoss_def, exactNpgDir_def]
  set wStar := matVec F⁻¹ g
  have hwStar : matVec F wStar = g := matVec_mulVec_inv hF g
  rw [matVec_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have hsymm : ⟪wStar, matVec F w⟫ = ⟪w, matVec F wStar⟫ := by
    rw [← inner_matVec_comm hF.isHermitian wStar w, real_inner_comm (matVec F wStar) w]
  rw [hsymm, hwStar]; ring

/-- Global optimality characterization for `npgQuadLoss`: when `F` is positive definite,
`exactNpgDir F g` is the unique global minimizer. -/
theorem npgQuadLoss_min_iff {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosDef)
    (g w : EuclideanSpace ℝ (Fin d)) :
    (∀ z : EuclideanSpace ℝ (Fin d), npgQuadLoss F g w ≤ npgQuadLoss F g z) ↔
      w = exactNpgDir F g := by
  refine ⟨fun hmin ↦ ?_, fun hw z ↦ ?_⟩
  · by_contra hne
    linarith [inner_matVec_pos hF (sub_ne_zero.mpr hne), npgQuadLoss_sub_eq hF g w,
      hmin (exactNpgDir F g)]
  · rw [hw]
    linarith [npgQuadLoss_sub_eq hF g z, inner_matVec_nonneg hF.posSemidef (z - exactNpgDir F g)]

/-- Sample average of single-sample quadratic losses equals `npgQuadLoss` evaluated at the
sample-averaged matrix and sample-averaged gradient vector. -/
theorem npgQuadLoss_avg_eq {κ : Type*} [Fintype κ]
    (F : κ → Matrix (Fin d) (Fin d) ℝ) (g : κ → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (Fintype.card κ : ℝ)⁻¹ * ∑ m : κ, npgQuadLoss (F m) (g m) w =
      npgQuadLoss ((Fintype.card κ : ℝ)⁻¹ • ∑ m : κ, F m)
        ((Fintype.card κ : ℝ)⁻¹ • ∑ m : κ, g m) w := by
  simp_rw [npgQuadLoss_def]
  rw [Finset.sum_sub_distrib, smul_matVec, sum_matVec, inner_smul_right, inner_smul_right,
    inner_sum, inner_sum, ← Finset.mul_sum]; ring

/-- Single-sample policy gradient estimator `(1 - γ)⁻¹ • (advHat • sVec)`. -/
noncomputable def samplePolicyGrad (γ advHat : ℝ)
    (sVec : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - γ)⁻¹ • (advHat • sVec)

/-- Definitional unfolding of `samplePolicyGrad`. -/
theorem samplePolicyGrad_def (γ advHat : ℝ) (sVec : EuclideanSpace ℝ (Fin d)) :
    samplePolicyGrad γ advHat sVec = (1 - γ)⁻¹ • (advHat • sVec) := by rfl

/-- Single-sample policy gradient norm bound
`‖samplePolicyGrad γ advHat sVec‖ ≤ G * R / (1 - γ)^2` when `γ < 1`, `|advHat| ≤ R / (1 - γ)`,
and `‖sVec‖ ≤ G`. -/
theorem norm_samplePolicyGrad_le {γ G R advHat : ℝ} (hγ1 : γ < 1)
    (hadv : |advHat| ≤ R / (1 - γ)) {sVec : EuclideanSpace ℝ (Fin d)} (hs : ‖sVec‖ ≤ G) :
    ‖samplePolicyGrad γ advHat sVec‖ ≤ G * R / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hR0 : 0 ≤ R / (1 - γ) := (abs_nonneg advHat).trans hadv
  rw [samplePolicyGrad_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h1γ)]
  calc (1 - γ)⁻¹ * (|advHat| * ‖sVec‖)
      ≤ (1 - γ)⁻¹ * (R / (1 - γ) * G) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hadv hs (norm_nonneg sVec) hR0)
          (inv_nonneg.mpr h1γ.le)
    _ = G * R / (1 - γ) ^ 2 := by field_simp [h1γ.ne']

/-- Single-sample outer-product Fisher estimator `sVec sVecᵀ` on `Fin d`. -/
noncomputable def sampleFisherMatrix (sVec : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ WithLp.ofLp sVec i * WithLp.ofLp sVec j

/-- Definitional unfolding of `sampleFisherMatrix`. -/
theorem sampleFisherMatrix_def (sVec : EuclideanSpace ℝ (Fin d)) :
    sampleFisherMatrix sVec =
      Matrix.of fun i j ↦ WithLp.ofLp sVec i * WithLp.ofLp sVec j := by rfl

/-- `sampleFisherMatrix sVec` is Hermitian (symmetric over `ℝ`). -/
theorem sampleFisherMatrix_isHermitian (sVec : EuclideanSpace ℝ (Fin d)) :
    (sampleFisherMatrix sVec).IsHermitian := by
  ext i j; simp [sampleFisherMatrix_def, Matrix.conjTranspose_apply, mul_comm]

/-- Matrix-vector action of `sampleFisherMatrix sVec`:
`matVec (sampleFisherMatrix sVec) v = ⟪sVec, v⟫ • sVec`. -/
theorem matVec_sampleFisherMatrix_eq (sVec v : EuclideanSpace ℝ (Fin d)) :
    matVec (sampleFisherMatrix sVec) v = ⟪sVec, v⟫ • sVec := by
  ext i
  rw [ofLp_matVec, sampleFisherMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic form identity `⟪v, matVec (sampleFisherMatrix sVec) v⟫ = ⟪sVec, v⟫^2`. -/
theorem inner_sampleFisherMatrix_eq (sVec v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, matVec (sampleFisherMatrix sVec) v⟫ = ⟪sVec, v⟫ ^ 2 := by
  rw [matVec_sampleFisherMatrix_eq, inner_smul_right, real_inner_comm v sVec, sq]

/-- `sampleFisherMatrix sVec` is positive semidefinite. -/
theorem sampleFisherMatrix_posSemidef (sVec : EuclideanSpace ℝ (Fin d)) :
    (sampleFisherMatrix sVec).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (sampleFisherMatrix_isHermitian sVec) fun x ↦ ?_
  have h := inner_sampleFisherMatrix_eq sVec (WithLp.toLp 2 x)
  rw [inner_matVec_right] at h
  have hsq : 0 ≤ ⟪sVec, WithLp.toLp 2 x⟫ ^ 2 := sq_nonneg _
  simpa [← h] using hsq

/-- Quadratic form upper bound `⟪v, matVec (sampleFisherMatrix sVec) v⟫ ≤ G^2 * ‖v‖^2` when
`‖sVec‖ ≤ G`. -/
theorem inner_sampleFisherMatrix_le {G : ℝ} {sVec : EuclideanSpace ℝ (Fin d)}
    (hs : ‖sVec‖ ≤ G) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, matVec (sampleFisherMatrix sVec) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_sampleFisherMatrix_eq]
  have hcs : |⟪sVec, v⟫| ≤ G * ‖v‖ :=
    (abs_real_inner_le_norm sVec v).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg v))
  calc ⟪sVec, v⟫ ^ 2 = |⟪sVec, v⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (G * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = G ^ 2 * ‖v‖ ^ 2 := by ring

/-- Operator-norm bound `‖matVec (sampleFisherMatrix sVec) v‖ ≤ G^2 * ‖v‖` when `‖sVec‖ ≤ G`. -/
theorem norm_matVec_sampleFisherMatrix_le {G : ℝ} {sVec : EuclideanSpace ℝ (Fin d)}
    (hs : ‖sVec‖ ≤ G) (v : EuclideanSpace ℝ (Fin d)) :
    ‖matVec (sampleFisherMatrix sVec) v‖ ≤ G ^ 2 * ‖v‖ := by
  have hG0 : 0 ≤ G := (norm_nonneg sVec).trans hs
  rw [matVec_sampleFisherMatrix_eq, norm_smul, Real.norm_eq_abs]
  have hcs : |⟪sVec, v⟫| ≤ G * ‖v‖ :=
    (abs_real_inner_le_norm sVec v).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg v))
  calc |⟪sVec, v⟫| * ‖sVec‖
      ≤ (G * ‖v‖) * G :=
        mul_le_mul hcs hs (norm_nonneg sVec) (mul_nonneg hG0 (norm_nonneg v))
    _ = G ^ 2 * ‖v‖ := by ring

end QuadraticNpgAndSampleEstimators

/-! ### Pairwise-orthogonal Euclidean variance reduction -/

section VarianceReduction

variable {d : ℕ}

/-- Exact Euclidean bias-variance decomposition `𝔼[‖Y - μVec‖^2] = 𝔼[‖Y‖^2] - ‖μVec‖^2` for an
unbiased square-integrable random vector `Y` with `∫ ω, Y ω ∂μ = μVec` under a probability
measure `μ`. -/
theorem expected_norm_sub_mean_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    {μVec : EuclideanSpace ℝ (Fin d)} (hY_int : Integrable Y μ)
    (hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) (hunbiased : ∫ ω, Y ω ∂μ = μVec) :
    ∫ ω, ‖Y ω - μVec‖ ^ 2 ∂μ = (∫ ω, ‖Y ω‖ ^ 2 ∂μ) - ‖μVec‖ ^ 2 := by
  have hexp : (fun ω ↦ ‖Y ω - μVec‖ ^ 2) =
      fun ω ↦ (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, μVec⟫) + ‖μVec‖ ^ 2 := by
    ext ω
    rw [norm_sub_sq_real]
  have hinner_int : Integrable (fun ω ↦ ⟪Y ω, μVec⟫) μ := hY_int.inner_const μVec
  have hcross : ∫ ω, ⟪Y ω, μVec⟫ ∂μ = ‖μVec‖ ^ 2 := by
    have h1 : (fun ω ↦ ⟪Y ω, μVec⟫) = fun ω ↦ ⟪μVec, Y ω⟫ :=
      funext fun ω ↦ real_inner_comm _ _
    rw [h1, integral_inner hY_int μVec, hunbiased, real_inner_self_eq_norm_sq]
  have hsub_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, μVec⟫) μ :=
    hY_sq_int.sub (hinner_int.const_mul 2)
  rw [hexp, integral_add hsub_int (integrable_const _),
    integral_sub hY_sq_int (hinner_int.const_mul 2), integral_const_mul, hcross,
    show (∫ _ : Ω, ‖μVec‖ ^ 2 ∂μ) = ‖μVec‖ ^ 2 by simp]
  ring

/-- Variance bound `∫ ω, ‖Y ω - μVec‖^2 ∂μ ≤ C^2` for any measurable unbiased random vector `Y`
bounded pointwise in norm by `C` under a probability measure `μ`. -/
theorem expected_norm_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → EuclideanSpace ℝ (Fin d)}
    {μVec : EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hunbiased : ∫ ω, Y ω ∂μ = μVec) {C : ℝ} (hbound : ∀ ω, ‖Y ω‖ ≤ C) :
    ∫ ω, ‖Y ω - μVec‖ ^ 2 ∂μ ≤ C ^ 2 := by
  have hY_int : Integrable Y μ :=
    Integrable.of_bound hY_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hbound)
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := by
    refine Integrable.of_bound (hY_meas.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound ω) 2
  rw [expected_norm_sub_mean_sq_eq μ hY_int hY_sq_int hunbiased]
  have h2nd : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ C ^ 2 := by
    calc ∫ ω, ‖Y ω‖ ^ 2 ∂μ
        ≤ ∫ _ : Ω, C ^ 2 ∂μ :=
          integral_mono hY_sq_int (integrable_const _) fun ω ↦
            pow_le_pow_left₀ (norm_nonneg _) (hbound ω) 2
      _ = C ^ 2 := by simp
  linarith [sq_nonneg ‖μVec‖]

/-- Pairwise centered-orthogonal sample-average variance reduction: averaging `|κ|` measurable
unbiased, pairwise centered-orthogonal random vectors bounded by `C` achieves mean-squared error at
most `C^2 / |κ|`. -/
theorem expected_norm_avg_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [Nonempty κ]
    {X : Ω → κ → EuclideanSpace ℝ (Fin d)} {μVec : EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ m : κ, Measurable (fun ω ↦ X ω m))
    (hunbiased : ∀ m : κ, ∫ ω, X ω m ∂μ = μVec)
    (horth : ∀ m₁ m₂ : κ, m₁ ≠ m₂ →
      ∫ ω, ⟪X ω m₁ - μVec, X ω m₂ - μVec⟫ ∂μ = 0)
    {C : ℝ} (hbound : ∀ ω m, ‖X ω m‖ ≤ C) :
    ∫ ω, ‖((Fintype.card κ : ℝ)⁻¹ • ∑ m : κ, X ω m) - μVec‖ ^ 2 ∂μ ≤
      C ^ 2 / (Fintype.card κ : ℝ) := by
  classical
  set K : ℝ := (Fintype.card κ : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hK_ne : K ≠ 0 := hK_pos.ne'
  let Z : Ω → κ → EuclideanSpace ℝ (Fin d) := fun ω m ↦ X ω m - μVec
  have hcenter : ∀ ω : Ω, (K⁻¹ • ∑ m : κ, X ω m) - μVec = K⁻¹ • ∑ m : κ, Z ω m := by
    intro ω
    have hsumZ : ∑ m : κ, Z ω m = (∑ m : κ, X ω m) - K • μVec := by
      dsimp only [Z, K]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsumZ, smul_sub, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
  have hnorm_sq : ∀ ω : Ω, ‖(K⁻¹ • ∑ m : κ, X ω m) - μVec‖ ^ 2 =
      (K ^ 2)⁻¹ * ∑ m₁ : κ, ∑ m₂ : κ, ⟪Z ω m₁, Z ω m₂⟫ := by
    intro ω
    rw [hcenter ω, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos), mul_pow,
      inv_pow, ← real_inner_self_eq_norm_sq]
    congr 1
    calc ⟪∑ m₁ : κ, Z ω m₁, ∑ m₂ : κ, Z ω m₂⟫
        = ⟪∑ m₂ : κ, Z ω m₂, ∑ m₁ : κ, Z ω m₁⟫ := real_inner_comm _ _
      _ = ∑ m₁ : κ, ⟪∑ m₂ : κ, Z ω m₂, Z ω m₁⟫ := inner_sum Finset.univ _ _
      _ = ∑ m₁ : κ, ∑ m₂ : κ, ⟪Z ω m₁, Z ω m₂⟫ :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm, inner_sum]
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero μ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hbound ω₀ (Classical.arbitrary κ))
  have hZ_meas : ∀ m : κ, Measurable (fun ω ↦ Z ω m) :=
    fun m ↦ (hX_meas m).sub measurable_const
  have hZ_int : ∀ m₁ m₂ : κ, Integrable (fun ω ↦ ⟪Z ω m₁, Z ω m₂⟫) μ := by
    intro m₁ m₂
    refine Integrable.of_bound
      ((hZ_meas m₁).aestronglyMeasurable.inner (hZ_meas m₂).aestronglyMeasurable)
      ((C + ‖μVec‖) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hZ_bd : ∀ m : κ, ‖Z ω m‖ ≤ C + ‖μVec‖ := fun m ↦
      (norm_sub_le _ _).trans (add_le_add (hbound ω m) le_rfl)
    calc ‖⟪Z ω m₁, Z ω m₂⟫‖
        ≤ ‖Z ω m₁‖ * ‖Z ω m₂‖ := norm_inner_le_norm _ _
      _ ≤ (C + ‖μVec‖) * (C + ‖μVec‖) :=
          mul_le_mul (hZ_bd m₁) (hZ_bd m₂) (norm_nonneg _) (add_nonneg hC0 (norm_nonneg _))
      _ = (C + ‖μVec‖) ^ 2 := (sq _).symm
  have hsum_Z : ∫ ω, (∑ m₁ : κ, ∑ m₂ : κ, ⟪Z ω m₁, Z ω m₂⟫) ∂μ ≤ K * C ^ 2 := by
    have hswap : ∫ ω, (∑ m₁ : κ, ∑ m₂ : κ, ⟪Z ω m₁, Z ω m₂⟫) ∂μ =
        ∑ m₁ : κ, ∑ m₂ : κ, ∫ ω, ⟪Z ω m₁, Z ω m₂⟫ ∂μ := by
      rw [integral_finsetSum Finset.univ fun m₁ _ ↦
        integrable_finsetSum Finset.univ fun m₂ _ ↦ hZ_int m₁ m₂]
      exact Finset.sum_congr rfl fun m₁ _ ↦
        integral_finsetSum Finset.univ fun m₂ _ ↦ hZ_int m₁ m₂
    rw [hswap]
    have hdiag : ∀ m₁ : κ, (∑ m₂ : κ, ∫ ω, ⟪Z ω m₁, Z ω m₂⟫ ∂μ) =
        ∫ ω, ‖X ω m₁ - μVec‖ ^ 2 ∂μ := fun m₁ ↦ by
      rw [Finset.sum_eq_single m₁ (fun m₂ _ hm₂ ↦ horth m₁ m₂ hm₂.symm)
        (fun h ↦ absurd (Finset.mem_univ m₁) h)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq _)
    simp_rw [hdiag]
    calc ∑ m₁ : κ, ∫ ω, ‖X ω m₁ - μVec‖ ^ 2 ∂μ
        ≤ ∑ _m₁ : κ, C ^ 2 := Finset.sum_le_sum fun m₁ _ ↦
          expected_norm_sub_mean_sq_le μ (hX_meas m₁) (hunbiased m₁) (fun ω ↦ hbound ω m₁)
      _ = K * C ^ 2 := by dsimp only [K]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ∫ ω, ‖(K⁻¹ • ∑ m : κ, X ω m) - μVec‖ ^ 2 ∂μ
      = ∫ ω, (K ^ 2)⁻¹ * ∑ m₁ : κ, ∑ m₂ : κ, ⟪Z ω m₁, Z ω m₂⟫ ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hnorm_sq)
    _ = (K ^ 2)⁻¹ * ∫ ω, (∑ m₁ : κ, ∑ m₂ : κ, ⟪Z ω m₁, Z ω m₂⟫) ∂μ :=
        integral_const_mul _ _
    _ ≤ (K ^ 2)⁻¹ * (K * C ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_Z (inv_nonneg.mpr (sq_nonneg K))
    _ = C ^ 2 / K := by field_simp [hK_ne]

end VarianceReduction

/-! ### Federated `N`-agent, `B`-trajectory MSE bounds and Lemma A.2 sample complexity -/

section FederatedSampleComplexity

variable {d : ℕ}

/-- Agent `i`'s local `B`-sample empirical policy gradient estimator. -/
noncomputable def agentEmpiricalGrad {Ω ι : Type*} {B : ℕ} (γ : ℝ)
    (advHat : Ω → ι → Fin B → ℝ) (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  (B : ℝ)⁻¹ • ∑ b : Fin B, samplePolicyGrad γ (advHat ω i b) (sVec ω i b)

/-- Definitional unfolding of `agentEmpiricalGrad`. -/
theorem agentEmpiricalGrad_def {Ω ι : Type*} {B : ℕ} (γ : ℝ)
    (advHat : Ω → ι → Fin B → ℝ) (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (i : ι) :
    agentEmpiricalGrad γ advHat sVec ω i =
      (B : ℝ)⁻¹ • ∑ b : Fin B, samplePolicyGrad γ (advHat ω i b) (sVec ω i b) := by rfl

/-- Federated `N`-agent, `B`-sample empirical policy gradient estimator. -/
noncomputable def fedEmpiricalGrad {Ω ι : Type*} [Fintype ι] {B : ℕ} (γ : ℝ)
    (advHat : Ω → ι → Fin B → ℝ) (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d))
    (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, agentEmpiricalGrad γ advHat sVec ω i

/-- Definitional unfolding of `fedEmpiricalGrad`. -/
theorem fedEmpiricalGrad_def {Ω ι : Type*} [Fintype ι] {B : ℕ} (γ : ℝ)
    (advHat : Ω → ι → Fin B → ℝ) (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d))
    (ω : Ω) :
    fedEmpiricalGrad γ advHat sVec ω =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, agentEmpiricalGrad γ advHat sVec ω i := by rfl

/-- `fedEmpiricalGrad` equals the uniform sample average over the joint index `ι × Fin B`. -/
theorem fedEmpiricalGrad_eq_prod_avg {Ω ι : Type*} [Fintype ι] {B : ℕ} (γ : ℝ)
    (advHat : Ω → ι → Fin B → ℝ) (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    fedEmpiricalGrad γ advHat sVec ω =
      (Fintype.card (ι × Fin B) : ℝ)⁻¹ •
        ∑ p : ι × Fin B, samplePolicyGrad γ (advHat ω p.1 p.2) (sVec ω p.1 p.2) := by
  rw [fedEmpiricalGrad_def]
  simp_rw [agentEmpiricalGrad_def]
  rw [← Finset.smul_sum, smul_smul, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_inv]

/-- Agent `i`'s local `B`-sample empirical Fisher estimator with damping parameter `reg : ℝ`
(`reg = 0` is undamped; `reg > 0` adds `reg • I`). -/
noncomputable def agentEmpiricalFisher {Ω ι : Type*} {B : ℕ} (reg : ℝ)
    (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (i : ι) : Matrix (Fin d) (Fin d) ℝ :=
  ((B : ℝ)⁻¹ • ∑ b : Fin B, sampleFisherMatrix (sVec ω i b)) +
    reg • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `agentEmpiricalFisher`. -/
theorem agentEmpiricalFisher_def {Ω ι : Type*} {B : ℕ} (reg : ℝ)
    (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : ι) :
    agentEmpiricalFisher reg sVec ω i =
      ((B : ℝ)⁻¹ • ∑ b : Fin B, sampleFisherMatrix (sVec ω i b)) +
        reg • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Federated `N`-agent, `B`-sample empirical Fisher estimator with damping `reg : ℝ`. -/
noncomputable def fedEmpiricalFisher {Ω ι : Type*} [Fintype ι] {B : ℕ} (reg : ℝ)
    (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, agentEmpiricalFisher reg sVec ω i

/-- Definitional unfolding of `fedEmpiricalFisher`. -/
theorem fedEmpiricalFisher_def {Ω ι : Type*} [Fintype ι] {B : ℕ} (reg : ℝ)
    (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    fedEmpiricalFisher reg sVec ω =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, agentEmpiricalFisher reg sVec ω i := by rfl

/-- Undamped (`reg = 0`) `fedEmpiricalFisher` equals the uniform sample average of
`sampleFisherMatrix` over `ι × Fin B`. -/
theorem fedEmpiricalFisher_zero_eq_prod_avg {Ω ι : Type*} [Fintype ι] {B : ℕ}
    (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    fedEmpiricalFisher 0 sVec ω =
      (Fintype.card (ι × Fin B) : ℝ)⁻¹ •
        ∑ p : ι × Fin B, sampleFisherMatrix (sVec ω p.1 p.2) := by
  rw [fedEmpiricalFisher_def]
  simp_rw [agentEmpiricalFisher_def, zero_smul, add_zero]
  rw [← Finset.smul_sum, smul_smul, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_inv]

/-- `fedEmpiricalFisher reg sVec ω` is Hermitian for every damping parameter `reg : ℝ`. -/
theorem fedEmpiricalFisher_isHermitian {Ω ι : Type*} [Fintype ι] {B : ℕ} (reg : ℝ)
    (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (fedEmpiricalFisher reg sVec ω).IsHermitian := by
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp [fedEmpiricalFisher_def, agentEmpiricalFisher_def, sampleFisherMatrix_def,
      Matrix.conjTranspose_apply]
  · have hkj : k ≠ j := Ne.symm hjk
    simp [fedEmpiricalFisher_def, agentEmpiricalFisher_def, sampleFisherMatrix_def,
      Matrix.conjTranspose_apply, Matrix.sum_apply, hjk, hkj, mul_comm]

/-- Quadratic lower bound `reg * ‖v‖^2 ≤ ⟪v, matVec (fedEmpiricalFisher reg sVec ω) v⟫` for any
nonempty agent set `[Nonempty ι]` and damping `reg : ℝ`. -/
theorem inner_fedEmpiricalFisher_ge {Ω ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (reg : ℝ) (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (v : EuclideanSpace ℝ (Fin d)) :
    reg * ‖v‖ ^ 2 ≤ ⟪v, matVec (fedEmpiricalFisher reg sVec ω) v⟫ := by
  have hN_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [fedEmpiricalFisher_def, smul_matVec, sum_matVec, inner_smul_right, inner_sum]
  have hagent : ∀ i : ι, reg * ‖v‖ ^ 2 ≤ ⟪v, matVec (agentEmpiricalFisher reg sVec ω i) v⟫ := by
    intro i
    rw [agentEmpiricalFisher_def, add_matVec, smul_matVec, sum_matVec, smul_matVec, one_matVec,
      inner_add_right, inner_smul_right, inner_sum, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnonneg : 0 ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, ⟪v, matVec (sampleFisherMatrix (sVec ω i b)) v⟫ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
        (Finset.sum_nonneg fun b _ ↦ by rw [inner_sampleFisherMatrix_eq]; exact sq_nonneg _)
    linarith
  calc reg * ‖v‖ ^ 2
      = (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, reg * ‖v‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ⟪v, matVec (agentEmpiricalFisher reg sVec ω i) v⟫ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hagent i)
          (inv_nonneg.mpr hN_pos.le)

/-- Borel measurability of matrix inversion `A ↦ A⁻¹` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem measurable_matrix_inv :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹) := by
  have hdet : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.det) :=
    continuous_id.matrix_det.measurable
  have hadj : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  have heq : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact Matrix.measurable_iff.mpr fun i j ↦
    hdet.inv.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hadj)

/-- Borel measurability of `matVec` on `(Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_matVec :
    Measurable
      (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ matVec p.1 p.2) := by
  have heq : (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ matVec p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin d, p.1 i j * p.2 j) := by
    funext p
    ext i
    simp [ofLp_matVec, Matrix.mulVec, dotProduct]
  rw [heq]
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp ?_
  refine measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_snd)

/-- Federated empirical gradient MSE bound across `N` agents and `B` samples per agent:
`𝔼[‖ĝ - ∇J‖^2] ≤ G^2 * R^2 / (N * B * (1 - γ)^4)`. -/
theorem federated_grad_mse_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {γ G R : ℝ} (hγ1 : γ < 1)
    {advHat : Ω → ι → Fin B → ℝ} (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b))
    (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    {gradTrue : EuclideanSpace ℝ (Fin d)}
    (hunbiased : ∀ i b,
      ∫ ω, samplePolicyGrad γ (advHat ω i b) (sVec ω i b) ∂μ = gradTrue)
    (horth : ∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ →
      ∫ ω, ⟪samplePolicyGrad γ (advHat ω p₁.1 p₁.2) (sVec ω p₁.1 p₁.2) - gradTrue,
        samplePolicyGrad γ (advHat ω p₂.1 p₂.2) (sVec ω p₂.1 p₂.2) - gradTrue⟫ ∂μ = 0) :
    ∫ ω, ‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖ ^ 2 ∂μ ≤
      G ^ 2 * R ^ 2 / ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hne : Nonempty (ι × Fin B) := ⟨⟨Classical.arbitrary ι, ⟨0, hB⟩⟩⟩
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 - γ)⁻¹ • (p.1 • p.2)) :=
    (continuous_fst.smul continuous_snd).const_smul (1 - γ)⁻¹
  have hX_meas : ∀ p : ι × Fin B,
      Measurable (fun ω ↦ samplePolicyGrad γ (advHat ω p.1 p.2) (sVec ω p.1 p.2)) := fun p ↦ by
    simp_rw [samplePolicyGrad_def]
    exact hcont.measurable.comp ((hadv_meas p.1 p.2).prodMk (hs_meas p.1 p.2))
  have hvar := @expected_norm_avg_sub_sq_le d Ω _ μ _ (ι × Fin B) _ hne
    (fun ω p ↦ samplePolicyGrad γ (advHat ω p.1 p.2) (sVec ω p.1 p.2)) gradTrue
    hX_meas (fun p ↦ hunbiased p.1 p.2) horth (G * R / (1 - γ) ^ 2)
    (fun ω p ↦ norm_samplePolicyGrad_le hγ1 (hadv ω p.1 p.2) (hs ω p.1 p.2))
  simp_rw [← fedEmpiricalGrad_eq_prod_avg] at hvar
  refine hvar.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp [h1γ.ne', hN_ne, hB_ne]

/-- Federated empirical Fisher-vector MSE bound across `N` agents and `B` samples per agent:
`𝔼[‖(F̂ - F) w_⋆‖^2] ≤ G^4 * ‖w_⋆‖^2 / (N * B)`. -/
theorem federated_fisher_vec_mse_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {G : ℝ} {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b))
    (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    {FTrue : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    (hunbiased : ∀ i b,
      ∫ ω, matVec (sampleFisherMatrix (sVec ω i b)) wStar ∂μ = matVec FTrue wStar)
    (horth : ∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ →
      ∫ ω, ⟪matVec (sampleFisherMatrix (sVec ω p₁.1 p₁.2)) wStar - matVec FTrue wStar,
        matVec (sampleFisherMatrix (sVec ω p₂.1 p₂.2)) wStar - matVec FTrue wStar⟫ ∂μ = 0) :
    ∫ ω, ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2 ∂μ ≤
      G ^ 4 * ‖wStar‖ ^ 2 / ((Fintype.card ι : ℝ) * (B : ℝ)) := by
  have hne : Nonempty (ι × Fin B) := ⟨⟨Classical.arbitrary ι, ⟨0, hB⟩⟩⟩
  have hcont : Continuous (fun s : EuclideanSpace ℝ (Fin d) ↦ ⟪wStar, s⟫ • s) :=
    (innerSL ℝ wStar).continuous.smul continuous_id
  have hX_meas : ∀ p : ι × Fin B,
      Measurable (fun ω ↦ matVec (sampleFisherMatrix (sVec ω p.1 p.2)) wStar) := fun p ↦ by
    have heq : (fun ω ↦ matVec (sampleFisherMatrix (sVec ω p.1 p.2)) wStar) =
        fun ω ↦ ⟪wStar, sVec ω p.1 p.2⟫ • sVec ω p.1 p.2 := by
      funext ω
      rw [matVec_sampleFisherMatrix_eq, real_inner_comm]
    rw [heq]
    exact hcont.measurable.comp (hs_meas p.1 p.2)
  have hvar := @expected_norm_avg_sub_sq_le d Ω _ μ _ (ι × Fin B) _ hne
    (fun ω p ↦ matVec (sampleFisherMatrix (sVec ω p.1 p.2)) wStar) (matVec FTrue wStar)
    hX_meas (fun p ↦ hunbiased p.1 p.2) horth (G ^ 2 * ‖wStar‖)
    (fun ω p ↦ norm_matVec_sampleFisherMatrix_le (hs ω p.1 p.2) wStar)
  have hmat : ∀ ω : Ω,
      ((Fintype.card (ι × Fin B) : ℝ)⁻¹ •
        ∑ p : ι × Fin B, matVec (sampleFisherMatrix (sVec ω p.1 p.2)) wStar) -
          matVec FTrue wStar =
        matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar := fun ω ↦ by
    rw [sub_matVec, fedEmpiricalFisher_zero_eq_prod_avg, smul_matVec, sum_matVec]
  simp_rw [hmat] at hvar
  refine hvar.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

/-- Sample-complexity prefactor `2 * G^2 * R^2 * (1 + G^4 / μ_F^2) / μ_hat^2` in Lemma A.2. -/
noncomputable def npgSampleComplexityConst (G R μF μHat : ℝ) : ℝ :=
  2 * G ^ 2 * R ^ 2 * (1 + G ^ 4 / μF ^ 2) / μHat ^ 2

/-- Definitional unfolding of `npgSampleComplexityConst`. -/
theorem npgSampleComplexityConst_def (G R μF μHat : ℝ) :
    npgSampleComplexityConst G R μF μHat =
      2 * G ^ 2 * R ^ 2 * (1 + G ^ 4 / μF ^ 2) / μHat ^ 2 := by rfl

/-- Nonnegativity of `npgSampleComplexityConst`. -/
theorem npgSampleComplexityConst_nonneg (G R μF μHat : ℝ) :
    0 ≤ npgSampleComplexityConst G R μF μHat := by
  rw [npgSampleComplexityConst_def]; positivity

/-- Pointwise perturbation bound for the estimated NPG direction:
`‖F̂⁻¹ ĝ - F⁻¹ g‖^2 ≤ (2 / μ_hat^2) * ‖ĝ - g‖^2 + (2 / μ_hat^2) * ‖(F̂ - F) (F⁻¹ g)‖^2`. -/
theorem norm_exactNpgDir_sub_sq_le {FTrue FHat : Matrix (Fin d) (Fin d) ℝ}
    {μF μHat : ℝ} (hμF : 0 < μF) (hμHat : 0 < μHat)
    (hFTrue_herm : FTrue.IsHermitian)
    (hFTrue_low : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫)
    (hFHat_herm : FHat.IsHermitian)
    (hFHat_low : ∀ v : EuclideanSpace ℝ (Fin d), μHat * ‖v‖ ^ 2 ≤ ⟪v, matVec FHat v⟫)
    (gradTrue gHat : EuclideanSpace ℝ (Fin d)) :
    ‖exactNpgDir FHat gHat - exactNpgDir FTrue gradTrue‖ ^ 2 ≤
      2 / μHat ^ 2 * ‖gHat - gradTrue‖ ^ 2 +
        2 / μHat ^ 2 * ‖matVec (FHat - FTrue) (exactNpgDir FTrue gradTrue)‖ ^ 2 := by
  have hFTrue_pos : FTrue.PosDef := posDef_of_quadratic_lower_bound hFTrue_herm hμF hFTrue_low
  have hFHat_pos : FHat.PosDef := posDef_of_quadratic_lower_bound hFHat_herm hμHat hFHat_low
  have hwStar : matVec FTrue (exactNpgDir FTrue gradTrue) = gradTrue := by
    rw [exactNpgDir_def]; exact matVec_mulVec_inv hFTrue_pos gradTrue
  set wStar := exactNpgDir FTrue gradTrue
  have hdiff : exactNpgDir FHat gHat - wStar =
      matVec FHat⁻¹ (gHat - gradTrue) + (-matVec FHat⁻¹ (matVec (FHat - FTrue) wStar)) := by
    have hw_inv : wStar = matVec FHat⁻¹ (matVec FHat wStar) :=
      (matVec_inv_mulVec hFHat_pos wStar).symm
    have hrhs : gHat - matVec FHat wStar = (gHat - gradTrue) - matVec (FHat - FTrue) wStar := by
      rw [sub_matVec, hwStar]; abel
    calc exactNpgDir FHat gHat - wStar
        = matVec FHat⁻¹ gHat - matVec FHat⁻¹ (matVec FHat wStar) := by
          rw [exactNpgDir_def, ← hw_inv]
      _ = matVec FHat⁻¹ (gHat - matVec FHat wStar) := (matVec_sub FHat⁻¹ _ _).symm
      _ = matVec FHat⁻¹ ((gHat - gradTrue) - matVec (FHat - FTrue) wStar) := by rw [hrhs]
      _ = matVec FHat⁻¹ (gHat - gradTrue) + (-matVec FHat⁻¹ (matVec (FHat - FTrue) wStar)) := by
          rw [matVec_sub, sub_eq_add_neg]
  have hyoung := norm_add_sq_le_young (matVec FHat⁻¹ (gHat - gradTrue))
    (-matVec FHat⁻¹ (matVec (FHat - FTrue) wStar)) zero_lt_one
  rw [← hdiff, norm_neg] at hyoung
  have hinv1 := norm_matVec_inv_le_of_quadratic_lower_bound hFHat_herm hμHat hFHat_low
    (gHat - gradTrue)
  have hinv2 := norm_matVec_inv_le_of_quadratic_lower_bound hFHat_herm hμHat hFHat_low
    (matVec (FHat - FTrue) wStar)
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hinv1 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hinv2 2
  calc ‖exactNpgDir FHat gHat - wStar‖ ^ 2
      ≤ 2 * ‖matVec FHat⁻¹ (gHat - gradTrue)‖ ^ 2 +
          2 * ‖matVec FHat⁻¹ (matVec (FHat - FTrue) wStar)‖ ^ 2 := by linarith
    _ ≤ 2 * (μHat⁻¹ * ‖gHat - gradTrue‖) ^ 2 +
          2 * (μHat⁻¹ * ‖matVec (FHat - FTrue) wStar‖) ^ 2 := by gcongr
    _ = 2 / μHat ^ 2 * ‖gHat - gradTrue‖ ^ 2 +
          2 / μHat ^ 2 * ‖matVec (FHat - FTrue) wStar‖ ^ 2 := by field_simp [hμHat.ne']

private theorem measurable_exactNpgDir_comp {Ω : Type*} [MeasurableSpace Ω]
    {FHat : Ω → Matrix (Fin d) (Fin d) ℝ} (hFHat_meas : Measurable FHat)
    {gHat : Ω → EuclideanSpace ℝ (Fin d)} (hgHat_meas : Measurable gHat) :
    Measurable (fun ω ↦ exactNpgDir (FHat ω) (gHat ω)) := by
  have heq : (fun ω ↦ exactNpgDir (FHat ω) (gHat ω)) =
      (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ matVec p.1 p.2) ∘
        fun ω ↦ ((FHat ω)⁻¹, gHat ω) := by
    funext ω
    rw [exactNpgDir_def]
    rfl
  rw [heq]
  exact measurable_matVec.comp ((measurable_matrix_inv.comp hFHat_meas).prodMk hgHat_meas)

/-- Integrability of `ω ↦ ‖exactNpgDir (FHat ω) (gHat ω) - wRef‖^2` on a finite measure space
when `FHat` and `gHat` are measurable, `FHat ω` satisfies the uniform quadratic lower bound
`μHat * ‖v‖^2 ≤ ⟪v, matVec (FHat ω) v⟫`, and `gHat` is uniformly norm-bounded. -/
theorem integrable_norm_exactNpgDir_sub_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {μHat : ℝ} (hμHat : 0 < μHat)
    {FHat : Ω → Matrix (Fin d) (Fin d) ℝ} (hFHat_meas : Measurable FHat)
    (hFHat_herm : ∀ ω, (FHat ω).IsHermitian)
    (hFHat_low : ∀ ω v, μHat * ‖v‖ ^ 2 ≤ ⟪v, matVec (FHat ω) v⟫)
    {gHat : Ω → EuclideanSpace ℝ (Fin d)} (hgHat_meas : Measurable gHat)
    {Cg : ℝ} (hgHat_bound : ∀ ω, ‖gHat ω‖ ≤ Cg)
    (wRef : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖exactNpgDir (FHat ω) (gHat ω) - wRef‖ ^ 2) μ := by
  have hdir_meas : Measurable (fun ω ↦ exactNpgDir (FHat ω) (gHat ω)) :=
    measurable_exactNpgDir_comp hFHat_meas hgHat_meas
  have hmeas : Measurable (fun ω ↦ ‖exactNpgDir (FHat ω) (gHat ω) - wRef‖ ^ 2) :=
    ((hdir_meas.sub measurable_const).norm).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((μHat⁻¹ * max Cg 0 + ‖wRef‖) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hinv : ‖exactNpgDir (FHat ω) (gHat ω)‖ ≤ μHat⁻¹ * max Cg 0 := by
    rw [exactNpgDir_def]
    refine (norm_matVec_inv_le_of_quadratic_lower_bound (hFHat_herm ω) hμHat
      (hFHat_low ω) (gHat ω)).trans ?_
    exact mul_le_mul_of_nonneg_left ((hgHat_bound ω).trans (le_max_left _ _))
      (inv_nonneg.mpr hμHat.le)
  have hdiff : ‖exactNpgDir (FHat ω) (gHat ω) - wRef‖ ≤ μHat⁻¹ * max Cg 0 + ‖wRef‖ :=
    (norm_sub_le _ _).trans (add_le_add hinv le_rfl)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2

/-- Lemma A.2: `O(1 / (N * B * (1 - γ)^4))` gradient and
Fisher-vector MSE bounds yield an `O(1 / (N * B * (1 - γ)^4))` MSE bound on `ŵ_⋆ = F̂⁻¹ ĝ`,
achieving `𝔼[‖ŵ_⋆ - w_⋆‖^2] ≤ eps'` whenever `B ≥ C / (N * (1 - γ)^4 * eps')`. -/
theorem npg_direction_sample_complexity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {G R μF μHat γ : ℝ} (hμF : 0 < μF) (hμHat : 0 < μHat) (hγ1 : γ < 1)
    {FTrue : Matrix (Fin d) (Fin d) ℝ} (hFTrue_herm : FTrue.IsHermitian)
    (hFTrue_low : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫)
    {gradTrue : EuclideanSpace ℝ (Fin d)}
    {FHat : Ω → Matrix (Fin d) (Fin d) ℝ} (hFHat_meas : Measurable FHat)
    (hFHat_herm : ∀ ω, (FHat ω).IsHermitian)
    (hFHat_low : ∀ ω v, μHat * ‖v‖ ^ 2 ≤ ⟪v, matVec (FHat ω) v⟫)
    {gHat : Ω → EuclideanSpace ℝ (Fin d)} (hgHat_meas : Measurable gHat)
    (hint_g : Integrable (fun ω ↦ ‖gHat ω - gradTrue‖ ^ 2) μ)
    (hint_F : Integrable (fun ω ↦ ‖matVec (FHat ω - FTrue) (exactNpgDir FTrue gradTrue)‖ ^ 2) μ)
    (hg_mse : ∫ ω, ‖gHat ω - gradTrue‖ ^ 2 ∂μ ≤
      G ^ 2 * R ^ 2 / ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4))
    (hF_mse : ∫ ω, ‖matVec (FHat ω - FTrue) (exactNpgDir FTrue gradTrue)‖ ^ 2 ∂μ ≤
      G ^ 6 * R ^ 2 / (μF ^ 2 * (Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4)) :
    (∫ ω, ‖exactNpgDir (FHat ω) (gHat ω) - exactNpgDir FTrue gradTrue‖ ^ 2 ∂μ ≤
        npgSampleComplexityConst G R μF μHat /
          ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4)) ∧
      (∀ eps' : ℝ, 0 < eps' →
        npgSampleComplexityConst G R μF μHat /
          ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps') ≤ (B : ℝ) →
        ∫ ω, ‖exactNpgDir (FHat ω) (gHat ω) - exactNpgDir FTrue gradTrue‖ ^ 2 ∂μ ≤
          eps') := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hN_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hdir_meas : Measurable (fun ω ↦ exactNpgDir (FHat ω) (gHat ω)) :=
    measurable_exactNpgDir_comp hFHat_meas hgHat_meas
  have herr_meas :
      Measurable (fun ω ↦ ‖exactNpgDir (FHat ω) (gHat ω) - exactNpgDir FTrue gradTrue‖ ^ 2) :=
    ((hdir_meas.sub measurable_const).norm).pow_const 2
  have h_int_rhs : Integrable (fun ω ↦
      2 / μHat ^ 2 * ‖gHat ω - gradTrue‖ ^ 2 +
        2 / μHat ^ 2 * ‖matVec (FHat ω - FTrue) (exactNpgDir FTrue gradTrue)‖ ^ 2) μ :=
    (hint_g.const_mul _).add (hint_F.const_mul _)
  have hint_dir : Integrable (fun ω ↦
      ‖exactNpgDir (FHat ω) (gHat ω) - exactNpgDir FTrue gradTrue‖ ^ 2) μ := by
    refine h_int_rhs.mono' herr_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_exactNpgDir_sub_sq_le hμF hμHat hFTrue_herm hFTrue_low (hFHat_herm ω)
      (hFHat_low ω) gradTrue (gHat ω)
  have hrate : ∫ ω, ‖exactNpgDir (FHat ω) (gHat ω) - exactNpgDir FTrue gradTrue‖ ^ 2 ∂μ ≤
      npgSampleComplexityConst G R μF μHat /
        ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4) := by
    calc ∫ ω, ‖exactNpgDir (FHat ω) (gHat ω) - exactNpgDir FTrue gradTrue‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 / μHat ^ 2 * ‖gHat ω - gradTrue‖ ^ 2 +
            2 / μHat ^ 2 *
              ‖matVec (FHat ω - FTrue) (exactNpgDir FTrue gradTrue)‖ ^ 2) ∂μ :=
          integral_mono hint_dir h_int_rhs fun ω ↦
            norm_exactNpgDir_sub_sq_le hμF hμHat hFTrue_herm hFTrue_low
              (hFHat_herm ω) (hFHat_low ω) gradTrue (gHat ω)
      _ = 2 / μHat ^ 2 * (∫ ω, ‖gHat ω - gradTrue‖ ^ 2 ∂μ) +
            2 / μHat ^ 2 * (∫ ω,
              ‖matVec (FHat ω - FTrue) (exactNpgDir FTrue gradTrue)‖ ^ 2 ∂μ) := by
          rw [integral_add (hint_g.const_mul _) (hint_F.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 / μHat ^ 2 * (G ^ 2 * R ^ 2 / ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4)) +
          2 / μHat ^ 2 * (G ^ 6 * R ^ 2 /
            (μF ^ 2 * (Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4)) := by gcongr
      _ = npgSampleComplexityConst G R μF μHat /
            ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4) := by
          rw [npgSampleComplexityConst_def]
          field_simp [hμF.ne', hμHat.ne', hN_pos.ne', hB_pos.ne', h1γ.ne']
  refine ⟨hrate, fun eps' heps hB_ge ↦ hrate.trans ?_⟩
  have hden1 : 0 < (Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4 := by positivity
  have hden2 : 0 < (Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps' := by positivity
  rw [div_le_iff₀ hden1]
  rw [div_le_iff₀ hden2] at hB_ge
  linarith [show (B : ℝ) * ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps') =
      eps' * ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4) by ring]

/-- Agent `i`'s damped empirical Fisher matrix is positive semidefinite for `0 ≤ reg`. -/
theorem agentEmpiricalFisher_posSemidef {Ω ι : Type*} {B : ℕ} {reg : ℝ} (hreg : 0 ≤ reg)
    (sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : ι) :
    (agentEmpiricalFisher reg sVec ω i).PosSemidef := by
  have hherm : (agentEmpiricalFisher reg sVec ω i).IsHermitian := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [agentEmpiricalFisher_def, sampleFisherMatrix_def, Matrix.conjTranspose_apply]
    · have hkj : k ≠ j := Ne.symm hjk
      simp [agentEmpiricalFisher_def, sampleFisherMatrix_def, Matrix.conjTranspose_apply,
        Matrix.sum_apply, hjk, hkj, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hv : ⟪WithLp.toLp 2 x, matVec (agentEmpiricalFisher reg sVec ω i) (WithLp.toLp 2 x)⟫ =
      (B : ℝ)⁻¹ * ∑ b : Fin B, ⟪sVec ω i b, WithLp.toLp 2 x⟫ ^ 2 +
        reg * ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [agentEmpiricalFisher_def, add_matVec, smul_matVec, sum_matVec, smul_matVec, one_matVec,
      inner_add_right, inner_smul_right, inner_sum, inner_smul_right, real_inner_self_eq_norm_sq]
    simp_rw [inner_sampleFisherMatrix_eq]
  have hnonneg : 0 ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, ⟪sVec ω i b, WithLp.toLp 2 x⟫ ^ 2 +
      reg * ‖WithLp.toLp 2 x‖ ^ 2 :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg hreg (sq_nonneg _))
  rw [inner_matVec_right] at hv
  simpa [star_trivial, ← hv] using hnonneg

/-- Quadratic upper bound `⟪v, matVec (agentEmpiricalFisher reg sVec ω i) v⟫ ≤ (G^2 + reg) * ‖v‖^2`
when `0 < B` and `‖sVec ω i b‖ ≤ G`. -/
theorem inner_agentEmpiricalFisher_le {Ω ι : Type*} {B : ℕ} (hB : 0 < B) (reg : ℝ)
    {G : ℝ} {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)} (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (ω : Ω) (i : ι) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, matVec (agentEmpiricalFisher reg sVec ω i) v⟫ ≤ (G ^ 2 + reg) * ‖v‖ ^ 2 := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [agentEmpiricalFisher_def, add_matVec, smul_matVec, sum_matVec, smul_matVec, one_matVec,
    inner_add_right, inner_smul_right, inner_sum, inner_smul_right, real_inner_self_eq_norm_sq]
  have hsum : ∑ b : Fin B, ⟪v, matVec (sampleFisherMatrix (sVec ω i b)) v⟫ ≤
      (B : ℝ) * (G ^ 2 * ‖v‖ ^ 2) := by
    calc ∑ b : Fin B, ⟪v, matVec (sampleFisherMatrix (sVec ω i b)) v⟫
        ≤ ∑ _b : Fin B, G ^ 2 * ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun b _ ↦ inner_sampleFisherMatrix_le (hs ω i b) v
      _ = (B : ℝ) * (G ^ 2 * ‖v‖ ^ 2) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have havg : (B : ℝ)⁻¹ * ∑ b : Fin B, ⟪v, matVec (sampleFisherMatrix (sVec ω i b)) v⟫ ≤
      G ^ 2 * ‖v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB_pos.le)
    rwa [inv_mul_cancel_left₀ hB_pos.ne'] at hmul
  linarith

/-- Pointwise norm bound `‖agentEmpiricalGrad γ advHat sVec ω i‖ ≤ G * R / (1 - γ)^2`. -/
theorem norm_agentEmpiricalGrad_le {Ω ι : Type*} {B : ℕ} (hB : 0 < B) {γ G R : ℝ} (hγ1 : γ < 1)
    {advHat : Ω → ι → Fin B → ℝ} (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)} (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (ω : Ω) (i : ι) :
    ‖agentEmpiricalGrad γ advHat sVec ω i‖ ≤ G * R / (1 - γ) ^ 2 := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [agentEmpiricalGrad_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos)]
  calc (B : ℝ)⁻¹ * ‖∑ b : Fin B, samplePolicyGrad γ (advHat ω i b) (sVec ω i b)‖
      ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, ‖samplePolicyGrad γ (advHat ω i b) (sVec ω i b)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hB_pos.le)
    _ ≤ (B : ℝ)⁻¹ * ∑ _b : Fin B, (G * R / (1 - γ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun b _ ↦ norm_samplePolicyGrad_le hγ1 (hadv ω i b) (hs ω i b))
          (inv_nonneg.mpr hB_pos.le)
    _ = G * R / (1 - γ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hB_pos.ne']

/-- Pointwise norm bound `‖fedEmpiricalGrad γ advHat sVec ω‖ ≤ G * R / (1 - γ)^2`. -/
theorem norm_fedEmpiricalGrad_le {Ω ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {γ G R : ℝ} (hγ1 : γ < 1) {advHat : Ω → ι → Fin B → ℝ}
    (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)} (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G) (ω : Ω) :
    ‖fedEmpiricalGrad γ advHat sVec ω‖ ≤ G * R / (1 - γ) ^ 2 := by
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [fedEmpiricalGrad_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)]
  calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, agentEmpiricalGrad γ advHat sVec ω i‖
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖agentEmpiricalGrad γ advHat sVec ω i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (G * R / (1 - γ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_agentEmpiricalGrad_le hB hγ1 hadv hs ω i)
          (inv_nonneg.mpr hN_pos.le)
    _ = G * R / (1 - γ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']

end FederatedSampleComplexity

end Papers.arxiv_2310_19807
