module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binxu Wang, John J. Vastola, "The Hidden
   Linear Structure in Score-Based Models and its Application", arXiv:2311.10892 (v1),
   https://arxiv.org/abs/2311.10892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2311_10892.Defs
public import Papers.arxiv_2311_10892.GaussianScoreODE
import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gaussian Mixture Score, Point-Cloud Score, and Hybrid Teleportation Sampler

This module formalizes the score identities for general and isotropic Gaussian mixture models,
exact point-cloud (delta mixture) scores and ideal endpoint denoisers, the EDM polynomial noise
schedule, and the hybrid Gaussian-teleportation Heun sampler under standard Lean axioms,
following Binxu Wang and John J. Vastola, *The Hidden Linear Structure in Score-Based Models and
its Application* (`arXiv:2311.10892v1`).

## Main declarations

* `Papers.arxiv_2311_10892.gradient_log_multivariateGaussianPDFReal`: gradient of the log
  multivariate Gaussian density $\nabla_x \log \mathcal{N}(x; \mu, S) = -S^{-1}(x - \mu)$.
* `Papers.arxiv_2311_10892.gmmDensity_pos`, `gmmWeight_nonneg`, `sum_gmmWeight`: positivity and
  simplex normalization of Gaussian mixture posterior weights.
* `Papers.arxiv_2311_10892.gradient_log_gmmDensity_eq_gmmScore`: exact score identity
  $\nabla_x \log q(x) = -\sum_i w_i(x) S_i^{-1}(x - \mu_i)$ for a general Gaussian mixture.
* `Papers.arxiv_2311_10892.gmmScore_time_woodbury_eq`: Woodbury-factored time-dependent score of
  a Gaussian mixture $\sum_i \pi_i \mathcal{N}(x; \mu_i, \sigma^2 I + S_i)$.
* `Papers.arxiv_2311_10892.gmmWeight_isotropic_eq_softmax`, `gmmScore_isotropic_eq`: softmax
  posterior weights and barycentric attraction formula for isotropic equal-weight mixtures.
* `Papers.arxiv_2311_10892.pointCloudScore_eq_isotropic_gmmScore`,
  `idealDenoiser_pointCloudScore_eq`: exact delta point-cloud score and softmax-weighted
  endpoint denoiser $\hat{x}_0(x) = \sum_i w_i(x) y_i$.
* `Papers.arxiv_2311_10892.edmNoiseSchedule_zero`, `edmNoiseSchedule_last`,
  `edmNoiseSchedule_strictAnti`: boundary values and strict monotonicity of the EDM schedule.
* `Papers.arxiv_2311_10892.hybridSampler_zero_skip`, `hybridSampler_nfe_saved`: reduction to
  standard Heun sampling at zero skipped steps and $2 \cdot \mathrm{skipIdx}$ NFE savings.

## Source correspondence

* Compiled source: `neurips_2023.tex` (`arXiv:2311.10892v1`).
* Section 6.2 (Idealized Score Approximations), Sections 6.3–6.4 (EDM schedule & Algorithm 1),
  Section 7.3 (General GMM score), Section 7.4 (Isotropic GMM score), and Section 7.5 (Delta
  mixture point-cloud score).
-/

public section

namespace ProbabilityTheory

open scoped Matrix InnerProductSpace

/-- Posterior data-association weights for a uniform Gaussian mixture. -/
noncomputable def gaussianAssocWeights {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (x : EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (i : κ) : ℝ :=
  Real.exp (-⟪μ i - x, (S i)⁻¹.toEuclideanLin (μ i - x)⟫_ℝ / 2) /
    ∑ j : κ, Real.exp (-⟪μ j - x, (S j)⁻¹.toEuclideanLin (μ j - x)⟫_ℝ / 2)

end ProbabilityTheory

namespace Papers.arxiv_2311_10892

open scoped Matrix InnerProductSpace

section GaussianAndGMMScore

/-- Gradient of `x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x)` for
positive-definite covariance `S` (HasGradientAt form). -/
theorem hasGradientAt_log_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S y))
      (-S⁻¹.toEuclideanLin (x - μ)) x := by
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc : 0 < c := by
    have hdet : 0 < S.det := hS.det_pos
    positivity
  have hlog_eq :
      (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S y)) =
        fun y ↦ Real.log c - (1 / 2 : ℝ) * ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫_ℝ := by
    ext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [hlog_eq]
  have hdiff_sub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι ↦ y - μ) x :=
    differentiableAt_id.sub (differentiableAt_const μ)
  have hdiff_lin :
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin (y - μ)) x :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.differentiableAt.comp x hdiff_sub
  have hdiff_quad :
      DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫_ℝ) x :=
    (hdiff_sub.inner ℝ hdiff_lin).const_mul (1 / 2 : ℝ)
  have hquad := hdiff_quad.hasGradientAt
  rw [ProbabilityTheory.gradient_half_inner_sub_toEuclideanLin] at hquad
  have hsymm : S⁻¹.transpose = S⁻¹ := by simpa using hS.inv.isHermitian.eq
  have hquad' :
      HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫_ℝ)
        (S⁻¹.toEuclideanLin (x - μ)) x := by
    convert hquad using 1
    rw [hsymm, ← two_smul ℝ S⁻¹, smul_smul]
    norm_num
  have hsub :
      HasFDerivAt (fun y ↦ Real.log c - (1 / 2 : ℝ) * ⟪y - μ, S⁻¹.toEuclideanLin (y - μ)⟫_ℝ)
        (0 - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (S⁻¹.toEuclideanLin (x - μ))) x :=
    (hasFDerivAt_const (Real.log c) x).sub hquad'.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  simpa only [zero_sub] using hsub

/-- Gradient of the log multivariate Gaussian density
`∇_x log N(x; μ, S) = -S⁻¹ (x - μ)` for positive-definite covariance `S`. -/
theorem gradient_log_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    gradient (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S y)) x =
      -S⁻¹.toEuclideanLin (x - μ) :=
  (hasGradientAt_log_multivariateGaussianPDFReal μ hS x).gradient

/-- Gradient of `TauCeti.Probability.multivariateGaussianPDFReal μ S` at `x` for positive-definite
covariance `S`. -/
theorem hasGradientAt_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (TauCeti.Probability.multivariateGaussianPDFReal μ S)
      (TauCeti.Probability.multivariateGaussianPDFReal μ S x •
        (-S⁻¹.toEuclideanLin (x - μ))) x := by
  have hpos : ∀ y, 0 < TauCeti.Probability.multivariateGaussianPDFReal μ S y :=
    fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ y
  have hexp_eq :
      TauCeti.Probability.multivariateGaussianPDFReal μ S =
        fun y ↦ Real.exp (Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S y)) :=
    funext fun y ↦ (Real.exp_log (hpos y)).symm
  have hlog := hasGradientAt_log_multivariateGaussianPDFReal μ hS x
  have hexp : HasFDerivAt
      (fun y ↦ Real.exp (Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S y)))
      (Real.exp (Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S x)) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (-S⁻¹.toEuclideanLin (x - μ))) x :=
    hlog.hasFDerivAt.exp
  rw [← hexp_eq, Real.exp_log (hpos x), ← map_smul] at hexp
  have hg := hexp.hasGradientAt
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hg

/-- Strict positivity of the Gaussian mixture density `gmmDensity π μ S x` when weights are
nonnegative, at least one weight is strictly positive, and all covariances are positive-definite. -/
theorem gmmDensity_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {π : κ → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_pos : ∃ i, 0 < π i)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ i, (S i).PosDef)
    (x : EuclideanSpace ℝ ι) :
    0 < gmmDensity π μ S x := by
  rw [gmmDensity_apply]
  obtain ⟨i₀, hi₀⟩ := hπ_pos
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact mul_nonneg (hπ_nonneg i)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ i) (S i) x)
  · exact mul_pos hi₀
      (TauCeti.Probability.multivariateGaussianPDFReal_pos (hS i₀).det_pos (μ i₀) x)

/-- Nonnegativity of the Gaussian mixture posterior responsibility weight `gmmWeight π μ S x i`
whenever the mixture weights `π` are nonnegative. -/
theorem gmmWeight_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {π : κ → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i)
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (i : κ) :
    0 ≤ gmmWeight π μ S x i := by
  rw [gmmWeight_apply, gmmDensity_apply]
  refine div_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ ?_)
  · exact mul_nonneg (hπ_nonneg i)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ i) (S i) x)
  · exact mul_nonneg (hπ_nonneg j)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ j) (S j) x)

/-- Simplex normalization `∑ i, gmmWeight π μ S x i = 1` of the Gaussian mixture posterior
responsibility weights. -/
theorem sum_gmmWeight {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {π : κ → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_pos : ∃ i, 0 < π i)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ i, (S i).PosDef)
    (x : EuclideanSpace ℝ ι) :
    ∑ i : κ, gmmWeight π μ S x i = 1 := by
  have hden_pos : 0 < gmmDensity π μ S x := gmmDensity_pos hπ_nonneg hπ_pos μ hS x
  simp_rw [gmmWeight_apply]
  rw [← Finset.sum_div, ← gmmDensity_apply, div_self hden_pos.ne']

/-- Exact score identity `∇_x log q(x) = gmmScore π μ S x` for a general Gaussian mixture
(Appendix A.3, Eqs. 771–774). -/
theorem gradient_log_gmmDensity_eq_gmmScore {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {π : κ → ℝ} (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_pos : ∃ i, 0 < π i)
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ i, (S i).PosDef)
    (x : EuclideanSpace ℝ ι) :
    gradient (fun y ↦ Real.log (gmmDensity π μ S y)) x = gmmScore π μ S x := by
  have hcomp : ∀ i : κ,
      HasFDerivAt (fun y ↦ π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) y)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
          ((π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) •
            (-(S i)⁻¹.toEuclideanLin (x - μ i)))) x := by
    intro i
    have hi :=
      (hasGradientAt_multivariateGaussianPDFReal (μ i) (hS i) x).hasFDerivAt.const_mul (π i)
    rw [← map_smul, smul_smul] at hi
    exact hi
  have hsum_raw := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hcomp i
  have hsum : HasFDerivAt (gmmDensity π μ S)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
        (∑ i : κ, (π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) •
          (-(S i)⁻¹.toEuclideanLin (x - μ i)))) x := by
    have hfun :
        (∑ i ∈ Finset.univ,
          fun y ↦ π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) y) =
        gmmDensity π μ S := by
      ext y
      simp only [Finset.sum_apply, gmmDensity_apply]
    rw [hfun, ← map_sum] at hsum_raw
    exact hsum_raw
  have hden_pos : 0 < gmmDensity π μ S x := gmmDensity_pos hπ_nonneg hπ_pos μ hS x
  have hlog : HasFDerivAt (fun y ↦ Real.log (gmmDensity π μ S y))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
        ((gmmDensity π μ S x)⁻¹ •
          ∑ i : κ, (π i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) •
            (-(S i)⁻¹.toEuclideanLin (x - μ i)))) x := by
    rw [map_smul]
    exact hsum.log hden_pos.ne'
  rw [hlog.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply, gmmScore_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gmmWeight_apply, smul_smul, smul_neg, neg_smul, inv_mul_eq_div]

/-- Component-wise score decomposition
`gmmScore π μ S x = ∑ i, gmmWeight π μ S x i • ∇_x log N(x; μ_i, S_i)` (Eq. 774). -/
theorem gmmScore_eq_sum_gmmWeight_smul_gradient_log {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ i, (S i).PosDef) (x : EuclideanSpace ℝ ι) :
    gmmScore π μ S x =
      ∑ i : κ, gmmWeight π μ S x i •
        gradient
          (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) y)) x := by
  rw [gmmScore_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_log_multivariateGaussianPDFReal (μ i) (hS i) x, smul_neg, neg_smul]

end GaussianAndGMMScore

section WoodburyGMMScore

/-- Woodbury-factored time-dependent score of a Gaussian mixture
`∑ i, π_i N(x; μ_i, σ^2 I + S_i)` (Appendix A.3, Eqs. 792 and 797). -/
theorem gmmScore_time_woodbury_eq {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype ν] [DecidableEq ν]
    (π : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} {U : κ → Matrix ι ν ℝ} {lam : κ → ν → ℝ}
    (hS : ∀ i, IsCompactEigendecomp (S i) (U i) (lam i))
    {σ : ℝ} (hσ : σ ≠ 0) (hdenom : ∀ i k, lam i k + σ ^ 2 ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    gmmScore π μ (fun i ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ) + S i) x =
      ∑ i : κ, gmmWeight π μ (fun j ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ) + S j) x i •
        woodburyGaussianScore (μ i) (U i) (lam i) σ x := by
  rw [gmmScore_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : x - μ i = -(μ i - x) := (neg_sub (μ i) x).symm
  rw [hsub, map_neg, smul_neg, neg_smul, neg_neg, ← gaussianScore_apply]
  rw [gaussianScore_eq_woodburyGaussianScore (hS i) hσ (hdenom i) (μ i) x]

end WoodburyGMMScore

section IsotropicGMMAndPointCloud

/-- Posterior responsibility weights of an equal-weight isotropic Gaussian mixture equal the
softmax of negative squared Euclidean distances scaled by `1 / (2 σ^2)` (Appendix A.4, Eq. 821). -/
theorem gmmWeight_isotropic_eq_softmax {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {σ π₀ : ℝ} (hσ : σ ≠ 0) (hπ₀ : 0 < π₀)
    (μ : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (i : κ) :
    gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) x i =
      Finset.univ.softmax (fun j ↦ -(1 / (2 * σ ^ 2)) * ‖x - μ j‖ ^ 2) i := by
  set S₀ : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hS₀ : S₀.PosDef := Matrix.PosDef.one.smul hσ2
  have hS₀_inv : S₀⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hσ2.ne', one_smul]
  have hquad : ∀ j : κ,
      -⟪x - μ j, S₀⁻¹.toEuclideanLin (x - μ j)⟫_ℝ / 2 = -(1 / (2 * σ ^ 2)) * ‖x - μ j‖ ^ 2 := by
    intro j
    rw [hS₀_inv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  set C : ℝ := π₀ * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2))
  have hC : 0 < C := by
    have hdet : 0 < S₀.det := hS₀.det_pos
    positivity
  have hterm : ∀ j : κ,
      π₀ * TauCeti.Probability.multivariateGaussianPDFReal (μ j) S₀ x =
        C * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - μ j‖ ^ 2) := by
    intro j
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, hquad j, C]
    ring
  rw [gmmWeight_apply, gmmDensity_apply, Finset.softmax_apply]
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hC.ne']

/-- Connection between equal-weight isotropic Gaussian mixture posterior weights and the
`ProbabilityTheory.gaussianAssocWeights` data-association weights. -/
theorem gmmWeight_isotropic_eq_gaussianAssocWeights {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {σ π₀ : ℝ} (hσ : σ ≠ 0) (hπ₀ : 0 < π₀)
    (μ : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (i : κ) :
    gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) x i =
      ProbabilityTheory.gaussianAssocWeights x (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) μ i := by
  rw [gmmWeight_isotropic_eq_softmax hσ hπ₀, Finset.softmax_apply,
    ProbabilityTheory.gaussianAssocWeights]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hS₀_inv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hσ2.ne', one_smul]
  have hquad : ∀ j : κ,
      -⟪μ j - x, ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (μ j - x)⟫_ℝ / 2 =
        -(1 / (2 * σ ^ 2)) * ‖x - μ j‖ ^ 2 := by
    intro j
    rw [hS₀_inv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_rev (μ j) x]
    ring
  simp_rw [hquad]

/-- Barycentric attraction formula `(1 / σ^2) ((∑ i, w_i(x) μ_i) - x)` for the score of an
equal-weight isotropic Gaussian mixture (Appendix A.4, Eqs. 816 and 825). -/
theorem gmmScore_isotropic_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {σ π₀ : ℝ} (hσ : σ ≠ 0) (hπ₀ : 0 < π₀)
    (μ : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    gmmScore (fun _ ↦ π₀) μ (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) x =
      (1 / σ ^ 2) •
        ((∑ i : κ,
          gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) x i • μ i) - x) := by
  set S₀ : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hS₀_inv : S₀⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hσ2.ne', one_smul]
  have hsum_w :
      ∑ i : κ, gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ S₀) x i = 1 := by
    have hsm : ∀ j : κ,
        gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ S₀) x j =
          Finset.univ.softmax (fun k ↦ -(1 / (2 * σ ^ 2)) * ‖x - μ k‖ ^ 2) j :=
      fun j ↦ gmmWeight_isotropic_eq_softmax hσ hπ₀ μ x j
    simp_rw [hsm]
    exact Finset.sum_softmax Finset.univ_nonempty _
  rw [gmmScore_apply]
  have hterm : ∀ i : κ,
      (-gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ S₀) x i) • (S₀⁻¹.toEuclideanLin (x - μ i)) =
        (1 / σ ^ 2) •
          (gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ S₀) x i • μ i -
            gmmWeight (fun _ ↦ π₀) μ (fun _ ↦ S₀) x i • x) := by
    intro i
    rw [hS₀_inv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      smul_comm, neg_smul, one_div]
    congr 1
    rw [← smul_neg, neg_sub, smul_sub]
  simp_rw [hterm]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul]

/-- Agreement of `pointCloudWeight` with the uniform-weight isotropic Gaussian mixture posterior
responsibility weight. -/
theorem pointCloudWeight_eq_gmmWeight {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) (i : κ) :
    pointCloudWeight y σ x i =
      gmmWeight (fun _ ↦ (1 / (Fintype.card κ : ℝ))) y
        (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) x i := by
  have hcard : 0 < (1 / (Fintype.card κ : ℝ)) := by
    have hc : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [gmmWeight_isotropic_eq_softmax hσ hcard, pointCloudWeight_apply]
  congr 1
  ext j
  rw [norm_sub_rev]

/-- Agreement of `pointCloudWeight` with `ProbabilityTheory.gaussianAssocWeights`. -/
theorem pointCloudWeight_eq_gaussianAssocWeights {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) (i : κ) :
    pointCloudWeight y σ x i =
      ProbabilityTheory.gaussianAssocWeights x (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) y i := by
  have hcard : 0 < (1 / (Fintype.card κ : ℝ)) := by
    have hc : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [pointCloudWeight_eq_gmmWeight y hσ x i,
    gmmWeight_isotropic_eq_gaussianAssocWeights hσ hcard]

/-- Equivalence between `pointCloudScore y σ x` and the score of the uniform isotropic Gaussian
mixture `(1 / N) ∑ i, N(x; y_i, σ^2 I)` (Appendix A.5, Eq. 854). -/
theorem pointCloudScore_eq_isotropic_gmmScore {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ]
    (y : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    pointCloudScore y σ x =
      gmmScore (fun _ ↦ (1 / (Fintype.card κ : ℝ))) y
        (fun _ ↦ (σ ^ 2) • (1 : Matrix ι ι ℝ)) x := by
  have hcard : 0 < (1 / (Fintype.card κ : ℝ)) := by
    have hc : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [gmmScore_isotropic_eq hσ hcard, pointCloudScore_apply]
  simp_rw [← pointCloudWeight_eq_gmmWeight y hσ x]
  rw [sub_eq_neg_add]

/-- Ideal EDM denoiser `D(x, σ) = x + σ^2 s(x, σ)` for the exact point-cloud score equals the
softmax-weighted barycenter `∑ i, w_i(x, σ) y_i` of the dataset (Eqs. 330 and 863). -/
theorem idealDenoiser_pointCloudScore_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (y : κ → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    idealDenoiser (fun z σ' ↦ pointCloudScore y σ' z) σ x =
      ∑ i : κ, pointCloudWeight y σ x i • y i := by
  rw [idealDenoiser_apply, pointCloudScore_apply, smul_smul,
    mul_one_div_cancel (pow_ne_zero 2 hσ), one_smul, add_neg_cancel_left]

end IsotropicGMMAndPointCloud

section EDMScheduleAndHybridSampler

/-- Initial noise level `edmNoiseSchedule σmin σmax ρ nStep 0 = σmax` at step `0` (Eq. 341). -/
theorem edmNoiseSchedule_zero (σmin : ℝ) {σmax ρ : ℝ} (hσmax : 0 < σmax) (hρ : ρ ≠ 0)
    (nStep : ℕ) :
    edmNoiseSchedule σmin σmax ρ nStep 0 = σmax := by
  rw [edmNoiseSchedule_def, Nat.cast_zero, zero_div, zero_mul, add_zero,
    ← Real.rpow_mul hσmax.le, one_div_mul_cancel hρ, Real.rpow_one]

/-- Final noise level `edmNoiseSchedule σmin σmax ρ nStep (nStep - 1) = σmin` at step `nStep - 1`
(Eq. 341). -/
theorem edmNoiseSchedule_last {σmin : ℝ} (σmax : ℝ) {ρ : ℝ} (hσmin : 0 < σmin) (hρ : ρ ≠ 0)
    {nStep : ℕ} (hn : 2 ≤ nStep) :
    edmNoiseSchedule σmin σmax ρ nStep (nStep - 1) = σmin := by
  have hn_pos : 0 < (nStep : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (nStep : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [edmNoiseSchedule_def, Nat.cast_sub (by omega : 1 ≤ nStep), Nat.cast_one,
    div_self hn_pos.ne', one_mul, add_sub_cancel, ← Real.rpow_mul hσmin.le,
    one_div_mul_cancel hρ, Real.rpow_one]

/-- Strict antitonicity of the EDM noise schedule: `σ_j < σ_i` whenever `i < j < nStep`
(Eq. 341). -/
theorem edmNoiseSchedule_strictAnti {σmin σmax ρ : ℝ}
    (hσmin : 0 < σmin) (hσ : σmin < σmax) (hρ : 0 < ρ)
    {nStep i j : ℕ} (hij : i < j) (hj : j < nStep) :
    edmNoiseSchedule σmin σmax ρ nStep j < edmNoiseSchedule σmin σmax ρ nStep i := by
  have hn_pos : 0 < (nStep : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (nStep : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    linarith
  have hpow_lt : σmin ^ (1 / ρ) < σmax ^ (1 / ρ) :=
    Real.rpow_lt_rpow hσmin.le hσ (one_div_pos.mpr hρ)
  have hdiff_neg : σmin ^ (1 / ρ) - σmax ^ (1 / ρ) < 0 := sub_neg.mpr hpow_lt
  set base : ℕ → ℝ := fun k ↦
    σmax ^ (1 / ρ) + ((k : ℝ) / ((nStep : ℝ) - 1)) * (σmin ^ (1 / ρ) - σmax ^ (1 / ρ))
  have hbase_j_pos : 0 < base j := by
    have hj_le : (j : ℝ) ≤ (nStep : ℝ) - 1 := by
      have hj1 : (j + 1 : ℕ) ≤ nStep := hj
      have hj1' : (j : ℝ) + 1 ≤ (nStep : ℝ) := by exact_mod_cast hj1
      linarith
    have hfrac_le : (j : ℝ) / ((nStep : ℝ) - 1) ≤ 1 := (div_le_one hn_pos).mpr hj_le
    have hmin_pos : 0 < σmin ^ (1 / ρ) := Real.rpow_pos_of_pos hσmin (1 / ρ)
    have hle : σmin ^ (1 / ρ) ≤ base j := by
      dsimp [base]
      nlinarith
    exact hmin_pos.trans_le hle
  have hbase_lt : base j < base i := by
    dsimp [base]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hdiv_lt : (i : ℝ) / ((nStep : ℝ) - 1) < (j : ℝ) / ((nStep : ℝ) - 1) :=
      div_lt_div_of_pos_right hij' hn_pos
    nlinarith
  rw [edmNoiseSchedule_def, edmNoiseSchedule_def]
  exact Real.rpow_lt_rpow hbase_j_pos.le hbase_lt hρ

/-- Strict positivity of every noise level `edmNoiseSchedule σmin σmax ρ nStep i` for `i < nStep`
when `0 < σmin < σmax` and `0 < ρ`. -/
theorem edmNoiseSchedule_pos {σmin σmax ρ : ℝ}
    (hσmin : 0 < σmin) (hσ : σmin < σmax) (hρ : 0 < ρ)
    {nStep i : ℕ} (hn : 2 ≤ nStep) (hi : i < nStep) :
    0 < edmNoiseSchedule σmin σmax ρ nStep i := by
  by_cases hlast : i = nStep - 1
  · subst hlast
    rw [edmNoiseSchedule_last σmax hσmin hρ.ne' hn]
    exact hσmin
  · have hlt : i < nStep - 1 := by omega
    calc
      0 < σmin := hσmin
      _ = edmNoiseSchedule σmin σmax ρ nStep (nStep - 1) :=
        (edmNoiseSchedule_last σmax hσmin hρ.ne' hn).symm
      _ < edmNoiseSchedule σmin σmax ρ nStep i :=
        edmNoiseSchedule_strictAnti hσmin hσ hρ hlt (by omega)

/-- At `skipIdx = 0`, `hybridSampler` starts directly at `xT` and reduces to the standard
`nStep - 1`-step Heun sampler (Algorithm 1). -/
theorem hybridSampler_zero_skip {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ) {lam : κ → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    {σSched : ℕ → ℝ} (hσ₀ : 0 < σSched 0)
    (nStep : ℕ) (xT : EuclideanSpace ℝ ι) :
    hybridSampler μ U lam s σSched 0 nStep xT =
      (List.range (nStep - 1)).foldl
        (fun acc j ↦ heunStep s (σSched j) (σSched (j + 1)) acc)
        xT := by
  rw [hybridSampler_def]
  have hdecomp :
      offManifoldProj U μ xT + ∑ k : κ, eigenModeCoeff U μ xT k • eigenColumn U k = xT - μ := by
    ext i
    rw [PiLp.add_apply, offManifoldProj_def, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Pi.sub_apply, PiLp.smul_apply, eigenModeCoeff_apply,
      eigenColumn_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    have hcomm :
        (∑ k : κ, ∑ j : ι, U j k * (xT - μ).ofLp j * U i k) =
          ∑ j : ι, ∑ k : κ, U i k * U j k * (xT - μ).ofLp j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hcomm]
  have hpsi : ∀ k : κ, edmPsi (σSched 0) (σSched 0) (lam k) = 1 := fun k ↦ by
    have hpos : 0 < (σSched 0) ^ 2 + lam k := by
      have hsq : 0 < (σSched 0) ^ 2 := sq_pos_of_ne_zero hσ₀.ne'
      linarith [hlam k]
    rw [edmPsi_def, div_self hpos.ne', Real.sqrt_one]
  have hinit :
      edmGaussianTrajectory μ U lam (fun t ↦ t) (σSched 0) xT (σSched 0) = xT := by
    rw [edmGaussianTrajectory_apply, div_self hσ₀.ne', one_smul]
    simp_rw [hpsi, one_mul]
    rw [add_assoc, hdecomp, add_sub_cancel]
  simp only [Nat.sub_zero, zero_add, hinit]

/-- Number of score evaluations in a single Heun step (`1` when `σNext = 0`, `2` otherwise). -/
noncomputable def heunStepNFE (σNext : ℝ) : ℕ :=
  if σNext = 0 then 1 else 2

lemma heunStepNFE_def (σNext : ℝ) :
    heunStepNFE σNext = if σNext = 0 then 1 else 2 := by
  unfold heunStepNFE; rfl

@[simp]
lemma heunStepNFE_apply (σNext : ℝ) :
    heunStepNFE σNext = if σNext = 0 then 1 else 2 := by
  unfold heunStepNFE; rfl

/-- Total number of score evaluations performed by `hybridSampler` over the remaining
`nStep - 1 - skipIdx` Heun steps. -/
noncomputable def hybridSamplerNFE (σSched : ℕ → ℝ) (skipIdx nStep : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (nStep - 1 - skipIdx), heunStepNFE (σSched (skipIdx + j + 1))

lemma hybridSamplerNFE_def (σSched : ℕ → ℝ) (skipIdx nStep : ℕ) :
    hybridSamplerNFE σSched skipIdx nStep =
      ∑ j ∈ Finset.range (nStep - 1 - skipIdx), heunStepNFE (σSched (skipIdx + j + 1)) := by
  unfold hybridSamplerNFE; rfl

/-- Closed-form NFE count `2 * (nStep - 1 - skipIdx) - 1` of `hybridSampler` when
`skipIdx < nStep - 1`, `σSched (nStep - 1) = 0`, and `σSched j ≠ 0` for `j < nStep - 1`
(Section 6.4). -/
theorem hybridSamplerNFE_eq {σSched : ℕ → ℝ} {skipIdx nStep : ℕ}
    (hσ_last : σSched (nStep - 1) = 0)
    (hσ_nz : ∀ j < nStep - 1, σSched j ≠ 0)
    (hskip : skipIdx < nStep - 1) :
    hybridSamplerNFE σSched skipIdx nStep = 2 * (nStep - 1 - skipIdx) - 1 := by
  rw [hybridSamplerNFE_def]
  set m : ℕ := nStep - 1 - skipIdx
  have hm : 1 ≤ m := by omega
  have hm_eq : m = (m - 1) + 1 := by omega
  rw [hm_eq, Finset.sum_range_succ]
  have hlast_idx : skipIdx + (m - 1) + 1 = nStep - 1 := by omega
  have hlast_term : heunStepNFE (σSched (skipIdx + (m - 1) + 1)) = 1 := by
    rw [hlast_idx, heunStepNFE_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hσ_last h)]
  have hinit_terms :
      ∑ j ∈ Finset.range (m - 1), heunStepNFE (σSched (skipIdx + j + 1)) =
        ∑ _j ∈ Finset.range (m - 1), 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hlt : skipIdx + j + 1 < nStep - 1 := by omega
    rw [heunStepNFE_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hσ_nz _ hlt))]
  rw [hlast_term, hinit_terms, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- Skipping `skipIdx` initial steps in `hybridSampler` reduces the score-network evaluations
from `2 * (nStep - 1) - 1` to `2 * (nStep - 1 - skipIdx) - 1`, saving `2 * skipIdx` NFE
(Section 6.4, Algorithm 1). -/
theorem hybridSampler_nfe_saved {σSched : ℕ → ℝ} {skipIdx nStep : ℕ}
    (hσ_last : σSched (nStep - 1) = 0)
    (hσ_nz : ∀ j < nStep - 1, σSched j ≠ 0)
    (hskip : skipIdx < nStep - 1) :
    hybridSamplerNFE σSched 0 nStep = 2 * (nStep - 1) - 1 ∧
      hybridSamplerNFE σSched skipIdx nStep = 2 * (nStep - 1 - skipIdx) - 1 ∧
      hybridSamplerNFE σSched 0 nStep - hybridSamplerNFE σSched skipIdx nStep = 2 * skipIdx := by
  have hzero : 0 < nStep - 1 := by omega
  have h0 := hybridSamplerNFE_eq hσ_last hσ_nz hzero
  have hs := hybridSamplerNFE_eq hσ_last hσ_nz hskip
  refine ⟨h0, hs, ?_⟩
  omega

end EDMScheduleAndHybridSampler

end Papers.arxiv_2311_10892

end
