module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Burroni, Justin Domke, Daniel
   Sheldon, "Sample Average Approximation for Black-Box VI", arXiv:2304.06803 (v2),
   https://arxiv.org/abs/2304.06803v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2304_06803.Defs
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unboundedness and Entropy-Gradient Equivalence for Dense-Covariance Gaussian VI

Formalizes the Gaussian reparameterization density formula, the closed-form Gaussian entropy and
naïve-vs-closed-form gradient estimator equivalence (`background.tex`, `experiments.tex`), and
Theorem 2 of Giordano, Ingram, and Broderick (2023) as presented and proved in Appendix E
(`appendix-addendum.tex`) of *Sample Average Approximation for Black-Box VI*
(`arXiv:2304.06803v2`):

1. **Gaussian pushforward and density under Cholesky reparameterization**: bridges
   `gaussianApprox` to both the affine pushforward of `stdGaussian` and `volume.withDensity`, and
   derives the exact log-density
   $\ln q_\theta(\mu + L \epsilon) = -\frac{d}{2} \ln(2\pi) - \sum_j \ln L_{jj} -
   \frac{1}{2} \|\epsilon\|^2$.
2. **Closed-form Gaussian entropy and naïve-vs-closed-form gradient equivalence**: computes the
   differential entropy $-\int \ln q_\theta(z)\, dq_\theta(z) = \frac{d}{2} \ln(2\pi) +
   \sum_j \ln L_{jj} + \frac{d}{2}$, bridges it to `InformationTheory.multivariateDiffEntropy`,
   shows that the reparameterized log-weight $v_\theta(\epsilon)$ differs from
   $\ln p(\mu + L\epsilon) + \mathbb{H}_\theta$ by the $\theta$-independent constant
   $\frac{1}{2} \|\epsilon\|^2 - \frac{d}{2}$, and deduces exact equality of Fréchet derivatives
   and Hilbert-space gradients with respect to arbitrary smooth or nonsmooth parameterizations.
3. **Orthogonal annihilator and Cholesky perturbation**: whenever $n < d$, constructs a nonzero
   vector $v \in \mathbb{R}^d$ orthogonal to $\epsilon_1, \dots, \epsilon_n$ normalized at its
   last nonzero coordinate $\ell$ ($v_\ell = 1$, $v_j = 0$ for $j > \ell$), defines the general
   rank-one perturbation matrix $L_\lambda$ replacing row $\ell$ of $I_d$ with
   $\lambda v^{\mathrm{T}}$, proves $(L_\lambda u)_\ell = 0$ and $L_\lambda u = L_0 u$ whenever
   $\langle v, u \rangle = 0$, and lifts $L_\lambda$ to a lower-triangular positive-diagonal
   Cholesky factor for $\lambda > 0$.
4. **Divergence and unboundedness (`n < d`)**: proves $L_\lambda \epsilon_i = L_0 \epsilon_i$ is
   independent of $\lambda$, $\hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(0, L_\lambda) =
   c + \ln \lambda$, $\lim_{\lambda \to \infty} \hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(0,
   L_\lambda) = \infty$, and unboundedness above of the Gaussian SAA ELBO when $1 \le n < d$.
5. **Sharpness, sample-size selection, and 2D non-vacuity witness**: verifies that a spanning
   sample admits no orthogonal annihilator, defines the addendum minimum sample size
   `addendumMinSampleSize d = 2 ^ Nat.clog 2 (2 * d + 1)` and proves $2d < n_0$, $d \le n_0$, and
   minimality among powers of two exceeding $2d$ (so $n < d$ is never triggered), and instantiates
   all theorem hypotheses on a concrete normalizable 2D Gaussian target ($d = 2, n = 1$).

## Main declarations

* `Papers.arxiv_2304_06803.gaussianApprox_eq_map_stdGaussian`,
  `Papers.arxiv_2304_06803.gaussianApprox_eq_withDensity`,
  `Papers.arxiv_2304_06803.log_gaussianApproxDensity_reparam`,
  `Papers.arxiv_2304_06803.logWeight_gaussian`.
* `Papers.arxiv_2304_06803.gaussianApprox_entropy`,
  `Papers.arxiv_2304_06803.gaussianApprox_multivariateDiffEntropy_eq`,
  `Papers.arxiv_2304_06803.logWeight_gaussian_sub_closedFormEntropy`,
  `Papers.arxiv_2304_06803.fderiv_logWeight_gaussian_eq_fderiv_closedFormEntropy`,
  `Papers.arxiv_2304_06803.gradient_logWeight_gaussian_eq_gradient_closedFormEntropy`.
* `Papers.arxiv_2304_06803.real_softplus_pos_and_surjective`.
* `Papers.arxiv_2304_06803.exists_normalized_orthogonal_of_lt`,
  `Papers.arxiv_2304_06803.rankOnePerturbedMatrix`,
  `Papers.arxiv_2304_06803.rankOnePerturbedMatrix_def`,
  `Papers.arxiv_2304_06803.rankOnePerturbedMatrix_apply`,
  `Papers.arxiv_2304_06803.toEuclideanLin_rankOnePerturbedMatrix_coord_eq_zero`,
  `Papers.arxiv_2304_06803.toEuclideanLin_rankOnePerturbedMatrix_eq_zero`,
  `Papers.arxiv_2304_06803.rankOnePerturbedCholesky`,
  `Papers.arxiv_2304_06803.rankOnePerturbedCholesky_coe`,
  `Papers.arxiv_2304_06803.rankOnePerturbedCholesky_apply`,
  `Papers.arxiv_2304_06803.gaussianSaaElbo_rankOnePerturbed_eq`.
* `Papers.arxiv_2304_06803.tendsto_gaussianSaaElbo_atTop`,
  `Papers.arxiv_2304_06803.gaussianSaaElbo_unboundedAbove`,
  `Papers.arxiv_2304_06803.not_bddAbove_range_gaussianSaaElbo`,
  `Papers.arxiv_2304_06803.iSup_ereal_gaussianSaaElbo_eq_top`.
* `Papers.arxiv_2304_06803.no_nonzero_orthogonal_of_span_eq_top`,
  `Papers.arxiv_2304_06803.two_mul_lt_pow_two_clog`,
  `Papers.arxiv_2304_06803.addendumMinSampleSize`,
  `Papers.arxiv_2304_06803.addendumMinSampleSize_spec`,
  `Papers.arxiv_2304_06803.not_addendumMinSampleSize_lt`,
  `Papers.arxiv_2304_06803.gaussianUnboundedness_planar_witness`.

## Source correspondence

* `background.tex` (, line 44) and
  `experiments.tex` (, lines 6, 12–13):
  `softplus` positive-diagonal Cholesky parameterization, closed-form Gaussian entropy, and
  equivalence of the naïve reparameterization gradient estimator with the closed-form-entropy
  gradient estimator.
* `appendix-addendum.tex`:
  Theorem 2 of Giordano et al. (2023) and its proof via $L_\lambda$, together with the power-of-two
  minimum sample size selection $n_0 > 2d$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_06803

open Filter MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace Matrix RealInnerProductSpace

section GaussianReparamDensity

/-- The dense-covariance Gaussian approximation `gaussianApprox d θ` is the pushforward of the
standard Gaussian along the Cholesky reparameterization `gaussianReparam d θ`. -/
theorem gaussianApprox_eq_map_stdGaussian (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (gaussianReparam d θ) = gaussianApprox d θ := by
  have hfun : gaussianReparam d θ = fun x ↦ θ.2.1.toEuclideanLin x + θ.1 := by
    ext x i
    simp [gaussianReparam_apply, add_comm]
  rw [hfun, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one θ.2.1 θ.1]
  simp [gaussianApprox_def, gaussianCov_coe]

/-- The dense-covariance Gaussian approximation `gaussianApprox d θ` equals Lebesgue measure
weighted by `TauCeti.Probability.multivariateGaussianPDF`. -/
theorem gaussianApprox_eq_withDensity (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    gaussianApprox d θ =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF θ.1 (gaussianCov θ.2)) := by
  rw [gaussianApprox_def]
  exact TauCeti.Probability.multivariateGaussian_eq_withDensity (gaussianCov_posDef θ.2) θ.1

/-- **Reparameterized multivariate Gaussian log-density**: for $\theta = (\mu, L)$ with $L$ lower
triangular and positive on the diagonal,
$\ln q_\theta(\mu + L \epsilon) = -\frac{d}{2} \ln(2\pi) - \sum_{j=0}^{d-1} \ln L_{jj} -
\frac{1}{2} \|\epsilon\|^2$. -/
theorem log_gaussianApproxDensity_reparam (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (ε : EuclideanSpace ℝ (Fin d)) :
    Real.log (gaussianApproxDensity d θ (gaussianReparam d θ ε)) =
      -((d : ℝ) / 2) * Real.log (2 * π) - (∑ j : Fin d, Real.log (θ.2.1 j j)) -
        ‖ε‖ ^ 2 / 2 := by
  have hL_pos : θ.2.1.IsPosDiagLowerTriangular :=
    Matrix.isPosDiagLowerTriangular_of_tauCeti θ.2
  have hL_det_unit : IsUnit θ.2.1.det := hL_pos.isUnit_det
  have hLt_det_unit : IsUnit θ.2.1ᵀ.det := by
    rw [Matrix.det_transpose]
    exact hL_det_unit
  have hquad_mat : θ.2.1ᴴ * (θ.2.1 * θ.2.1ᵀ)⁻¹ * θ.2.1 = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_inv_rev, ← Matrix.mul_assoc θ.2.1ᵀ,
      Matrix.mul_nonsing_inv _ hLt_det_unit, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hL_det_unit]
  have h1_lin : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ε = ε := by
    ext k
    simp [Matrix.toEuclideanLin]
  have hquad : ⟪θ.2.1.toEuclideanLin ε,
      (gaussianCov θ.2)⁻¹.toEuclideanLin (θ.2.1.toEuclideanLin ε)⟫_ℝ = ‖ε‖ ^ 2 := by
    rw [gaussianCov_coe, Matrix.inner_toEuclideanLin_toEuclideanLin, hquad_mat,
      h1_lin, real_inner_self_eq_norm_sq]
  have hL_det : θ.2.1.det = ∏ j : Fin d, θ.2.1 j j :=
    Matrix.det_of_isLowerTriangular θ.2.1 hL_pos.isLowerTriangular
  have hP_pos : 0 < ∏ j : Fin d, θ.2.1 j j :=
    Finset.prod_pos fun j _ ↦ hL_pos.diag_pos j
  have hdet_cov : (gaussianCov θ.2).det = (∏ j : Fin d, θ.2.1 j j) ^ 2 := by
    rw [gaussianCov_coe, Matrix.det_mul, Matrix.det_transpose, hL_det, sq]
  have hrpow_det : (gaussianCov θ.2).det ^ (-(1 : ℝ) / 2) =
      (∏ j : Fin d, θ.2.1 j j)⁻¹ := by
    rw [hdet_cov, ← Real.rpow_natCast (∏ j : Fin d, θ.2.1 j j) 2,
      ← Real.rpow_mul hP_pos.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [gaussianApproxDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [gaussianReparam_apply, add_sub_cancel_left, Fintype.card_fin]
  rw [hquad, hrpow_det, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (inv_ne_zero hP_pos.ne'),
    Real.log_rpow (by positivity), Real.log_inv,
    Real.log_prod (fun j _ ↦ (hL_pos.diag_pos j).ne'),
    Real.log_exp]
  ring

/-- **Reparameterized Gaussian log-weight**:
$v_\theta(\epsilon) = \ln p(\mu + L \epsilon) + \frac{d}{2} \ln(2\pi) +
\sum_{j=0}^{d-1} \ln L_{jj} + \frac{1}{2} \|\epsilon\|^2$. -/
theorem logWeight_gaussian (d : ℕ) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (ε : EuclideanSpace ℝ (Fin d)) :
    logWeight p (gaussianApproxDensity d) (gaussianReparam d) θ ε =
      Real.log (p (gaussianReparam d θ ε)) + ((d : ℝ) / 2) * Real.log (2 * π) +
        (∑ j : Fin d, Real.log (θ.2.1 j j)) + ‖ε‖ ^ 2 / 2 := by
  rw [logWeight_apply, log_gaussianApproxDensity_reparam]
  ring

end GaussianReparamDensity

section GaussianEntropyAndGradientEquivalence

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hvar := variance_eq_sub hmem
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hvar
  simp only [Pi.pow_apply, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hvar
  exact hvar.symm

private lemma integrable_and_integral_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun ε : EuclideanSpace ℝ (Fin d) ↦ ‖ε‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ ε : EuclideanSpace ℝ (Fin d), ‖ε‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) = μ.map (WithLp.toLp 2) := by
    rw [← multivariateGaussian_zero_one, TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    rfl
  have hmap_eval : ∀ i : Fin d, Measure.map (Function.eval i) μ = gaussianReal (0 : ℝ) 1 := by
    intro i
    rw [Measure.pi_map_eval]
    simp
  have hcoord_int : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ (x i) ^ 2) μ := by
    intro i
    have h1 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal (0 : ℝ) 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    rw [← hmap_eval i] at h1
    exact h1.comp_measurable (measurable_pi_apply i)
  have hcoord_val : ∀ i : Fin d, ∫ x : Fin d → ℝ, (x i) ^ 2 ∂μ = 1 := by
    intro i
    have hmap := MeasureTheory.integral_map (μ := μ) (φ := fun f : Fin d → ℝ ↦ f i)
      (f := fun t : ℝ ↦ t ^ 2) (measurable_pi_apply i).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable
    rw [hmap_eval i, integral_sq_gaussianReal_zero_one] at hmap
    exact hmap.symm
  have hnorm_eq : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_int : Integrable (fun x : Fin d → ℝ ↦ ∑ i : Fin d, (x i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i
  have hnorm_meas : AEStronglyMeasurable (fun ε : EuclideanSpace ℝ (Fin d) ↦ ‖ε‖ ^ 2)
      (μ.map (WithLp.toLp 2)) :=
    ((continuous_norm.pow 2).measurable).aestronglyMeasurable
  have htoLp_meas : AEMeasurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) μ :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
  rw [hstd]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hnorm_meas htoLp_meas]
    simpa [Function.comp_def, hnorm_eq] using hsum_int
  · rw [integral_map htoLp_meas hnorm_meas]
    simp_rw [hnorm_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
    simp [hcoord_val]

private lemma integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun ε : EuclideanSpace ℝ (Fin d) ↦ ‖ε‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (integrable_and_integral_norm_sq_stdGaussian d).1

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ ε : EuclideanSpace ℝ (Fin d), ‖ε‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d :=
  (integrable_and_integral_norm_sq_stdGaussian d).2

/-- **Closed-form differential entropy of a dense-covariance Gaussian**: for
$q_\theta = \mathcal{N}(\mu, L L^{\mathrm{T}})$ with $L$ lower triangular and positive on the
diagonal,
$-\int \ln q_\theta(z)\, dq_\theta(z) = \frac{d}{2} \ln(2\pi) + \sum_{j=0}^{d-1} \ln L_{jj} +
\frac{d}{2}$. -/
theorem gaussianApprox_entropy (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    -∫ z, Real.log (gaussianApproxDensity d θ z) ∂(gaussianApprox d θ) =
      ((d : ℝ) / 2) * Real.log (2 * π) + (∑ j : Fin d, Real.log (θ.2.1 j j)) + (d : ℝ) / 2 := by
  have hrep_meas : Measurable (gaussianReparam d θ) := by
    have hcont : Continuous (gaussianReparam d θ) := by
      have hfun : gaussianReparam d θ = fun ε ↦ θ.1 + θ.2.1.toEuclideanLin ε := by
        ext ε i
        simp [gaussianReparam_apply]
      rw [hfun]
      exact continuous_const.add (LinearMap.continuous_of_finiteDimensional _)
    exact hcont.measurable
  have hlog_meas : Measurable (fun z ↦ Real.log (gaussianApproxDensity d θ z)) := by
    rw [gaussianApproxDensity_def]
    exact Real.measurable_log.comp (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _)
  rw [← gaussianApprox_eq_map_stdGaussian d θ,
    integral_map hrep_meas.aemeasurable hlog_meas.aestronglyMeasurable]
  simp_rw [log_gaussianApproxDensity_reparam d θ]
  have hsub := integral_sub
    (integrable_const (-((d : ℝ) / 2) * Real.log (2 * π) -
      ∑ j : Fin d, Real.log (θ.2.1 j j)))
    ((integrable_norm_sq_stdGaussian d).div_const 2)
  rw [hsub, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_div, integral_norm_sq_stdGaussian]
  ring

/-- Bridge between the direct log-density integral formula `gaussianApprox_entropy` and the
canonical differential entropy `InformationTheory.multivariateDiffEntropy` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianApprox_multivariateDiffEntropy_eq (d : ℕ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d) :
    InformationTheory.multivariateDiffEntropy (gaussianApprox d θ) =
      ((-∫ z, Real.log (gaussianApproxDensity d θ z) ∂(gaussianApprox d θ) : ℝ) : EReal) := by
  have hL_pos : θ.2.1.IsPosDiagLowerTriangular :=
    Matrix.isPosDiagLowerTriangular_of_tauCeti θ.2
  have hL_det : θ.2.1.det = ∏ j : Fin d, θ.2.1 j j :=
    Matrix.det_of_isLowerTriangular θ.2.1 hL_pos.isLowerTriangular
  have hdet_cov : (gaussianCov θ.2).det = (∏ j : Fin d, θ.2.1 j j) ^ 2 := by
    rw [gaussianCov_coe, Matrix.det_mul, Matrix.det_transpose, hL_det, sq]
  have hlog_det : Real.log (gaussianCov θ.2).det = 2 * ∑ j : Fin d, Real.log (θ.2.1 j j) := by
    rw [hdet_cov, Real.log_pow, Real.log_prod (fun j _ ↦ (hL_pos.diag_pos j).ne')]
    simp
  have hlog_2pie : Real.log (2 * π * Real.exp 1) = Real.log (2 * π) + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [gaussianApprox_entropy, gaussianApprox_def,
    InformationTheory.multivariateDiffEntropy_multivariateGaussian θ.1 (gaussianCov_posDef θ.2)]
  congr 1
  rw [Fintype.card_fin, hlog_2pie, hlog_det]
  ring

/-- **Constant offset between the naïve log-weight and the closed-form-entropy integrand**:
for any dense-covariance Gaussian $q_\theta$ and noise sample $\epsilon \in \mathbb{R}^d$,
$v_\theta(\epsilon) - \bigl(\ln p(\mu + L \epsilon) + \mathbb{H}_\theta\bigr) =
\frac{1}{2} \|\epsilon\|^2 - \frac{d}{2}$, which is independent of $\theta$. -/
theorem logWeight_gaussian_sub_closedFormEntropy (d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (ε : EuclideanSpace ℝ (Fin d)) :
    logWeight p (gaussianApproxDensity d) (gaussianReparam d) θ ε -
      (Real.log (p (gaussianReparam d θ ε)) +
        (-∫ z, Real.log (gaussianApproxDensity d θ z) ∂(gaussianApprox d θ))) =
      ‖ε‖ ^ 2 / 2 - (d : ℝ) / 2 := by
  rw [logWeight_gaussian, gaussianApprox_entropy]
  ring

/-- **Equivalence of naïve and closed-form-entropy Fréchet derivatives for Gaussian VI**:
for any parameterization $\theta : \Phi \to \mathbb{R}^d \times \mathcal{L}_+^d$ on a real normed
space $\Phi$ and fixed noise $\epsilon$, the naïve reparameterized log-weight and the
closed-form-entropy objective have identical Fréchet derivatives at every $\varphi_0 \in \Phi$. -/
theorem fderiv_logWeight_gaussian_eq_fderiv_closedFormEntropy {Φ : Type*}
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : Φ → EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (φ₀ : Φ) (ε : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ
        (fun φ ↦ logWeight p (gaussianApproxDensity d) (gaussianReparam d) (θ φ) ε) φ₀ =
      fderiv ℝ
        (fun φ ↦ Real.log (p (gaussianReparam d (θ φ) ε)) +
          (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) φ₀ := by
  have hfun :
      (fun φ ↦ logWeight p (gaussianApproxDensity d) (gaussianReparam d) (θ φ) ε) =
        fun φ ↦ (Real.log (p (gaussianReparam d (θ φ) ε)) +
          (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) +
          (‖ε‖ ^ 2 / 2 - (d : ℝ) / 2) := by
    ext φ
    linarith [logWeight_gaussian_sub_closedFormEntropy d p (θ φ) ε]
  rw [hfun, fderiv_add_const]

/-- **Equivalence of naïve and closed-form-entropy gradients for Gaussian VI**:
for any parameterization $\theta : H \to \mathbb{R}^d \times \mathcal{L}_+^d$ on a real Hilbert
space $H$ and fixed noise $\epsilon$, the naïve reparameterized gradient estimator coincides
pointwise with the closed-form-entropy gradient estimator at every $\varphi_0 \in H$. -/
theorem gradient_logWeight_gaussian_eq_gradient_closedFormEntropy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : H → EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d)
    (φ₀ : H) (ε : EuclideanSpace ℝ (Fin d)) :
    gradient
        (fun φ ↦ logWeight p (gaussianApproxDensity d) (gaussianReparam d) (θ φ) ε) φ₀ =
      gradient
        (fun φ ↦ Real.log (p (gaussianReparam d (θ φ) ε)) +
          (-∫ z, Real.log (gaussianApproxDensity d (θ φ) z) ∂(gaussianApprox d (θ φ)))) φ₀ := by
  simp only [gradient, fderiv_logWeight_gaussian_eq_fderiv_closedFormEntropy]

end GaussianEntropyAndGradientEquivalence

section SoftplusParameterization

/-- The canonical softplus map $\mathrm{softplus}(x) = \ln(1 + e^x)$ is everywhere strictly
positive and maps $\mathbb{R}$ surjectively onto $(0, \infty)$, ensuring that parameterizing the
diagonal entries of the Cholesky factor $L$ via `Real.softplus` covers every strictly positive
diagonal. -/
theorem real_softplus_pos_and_surjective :
    (∀ x : ℝ, 0 < Real.softplus x) ∧ ∀ y : ℝ, 0 < y → ∃ x : ℝ, Real.softplus x = y := by
  refine ⟨Real.softplus_pos, fun y hy ↦ ?_⟩
  have hmem : y ∈ Set.range Real.softplus := by
    rw [Real.range_softplus]
    exact hy
  exact hmem

end SoftplusParameterization

section OrthogonalAndCholeskyPerturbation

/-- **Normalized orthogonal annihilator**: given $n < d$ vectors $\epsilon_0, \dots, \epsilon_{n-1}
\in \mathbb{R}^d$, there exist a vector $v \in \mathbb{R}^d$ and an index $\ell \in \mathrm{Fin}\,d$
such that $v_\ell = 1$, $v_j = 0$ for all $j > \ell$, and $\langle v, \epsilon_i \rangle = 0$
for every $i$. -/
theorem exists_normalized_orthogonal_of_lt {d n : ℕ} (hnd : n < d)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d),
      v ℓ = 1 ∧ (∀ j : Fin d, ℓ < j → v j = 0) ∧
        ∀ i : Fin n, ⟪v, ε i⟫_ℝ = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range ε)
  have hS_le : Module.finrank ℝ S ≤ n := by
    change Set.finrank ℝ (Set.range ε) ≤ n
    simpa using (finrank_range_le_card (R := ℝ) ε).trans (by simp)
  have hsum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
  have hOrt_pos : 0 < Module.finrank ℝ Sᗮ := by omega
  have hOrt_ne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hOrt_pos
    exact lt_irrefl 0 hOrt_pos
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hOrt_ne_bot
  let supp : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ w j ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hw_ne
    ext j
    by_contra hj
    have hmem : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hempty] at hmem
    simp at hmem
  let ℓ : Fin d := supp.max' hsupp_ne
  have hℓ_mem : ℓ ∈ supp := Finset.max'_mem supp hsupp_ne
  have hwℓ : w ℓ ≠ 0 := (Finset.mem_filter.mp hℓ_mem).2
  let v : EuclideanSpace ℝ (Fin d) := (w ℓ)⁻¹ • w
  refine ⟨v, ℓ, ?_, ?_, ?_⟩
  · simp [v, inv_mul_cancel₀ hwℓ]
  · intro j hlj
    have hnot : j ∉ supp := fun hmem ↦ (Finset.le_max' supp j hmem).not_gt hlj
    have hwj : w j = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [v, hwj]
  · intro i
    have hv_orth : v ∈ Sᗮ := Sᗮ.smul_mem (w ℓ)⁻¹ hw_mem
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S v).mp hv_orth (ε i) (Submodule.subset_span ⟨i, rfl⟩)

/-- **General rank-one perturbation matrix $L_\lambda$**: for any vector $v \in \mathbb{R}^d$,
index $\ell \in \mathrm{Fin}\,d$, and scalar $\lambda \in \mathbb{R}$ (including $\lambda = 0$),
replaces row $\ell$ of $I_d$ with $\lambda v^{\mathrm{T}}$. -/
def rankOnePerturbedMatrix {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (lam : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j ↦ if i = ℓ then lam * v j else if i = j then 1 else 0)

theorem rankOnePerturbedMatrix_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d)
    (lam : ℝ) :
    rankOnePerturbedMatrix v ℓ lam =
      Matrix.of (fun i j ↦ if i = ℓ then lam * v j else if i = j then 1 else 0) := by
  unfold rankOnePerturbedMatrix
  rfl

@[simp, grind =]
theorem rankOnePerturbedMatrix_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d)
    (lam : ℝ) (i j : Fin d) :
    rankOnePerturbedMatrix v ℓ lam i j =
      if i = ℓ then lam * v j else if i = j then 1 else 0 := by
  unfold rankOnePerturbedMatrix
  rfl

private lemma toEuclideanLin_rankOnePerturbedMatrix_of_inner_eq_zero {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ⟪v, u⟫_ℝ = 0) :
    (rankOnePerturbedMatrix v ℓ lam).toEuclideanLin u =
      WithLp.toLp 2 (fun k ↦ if k = ℓ then 0 else u k) := by
  ext k
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    rankOnePerturbedMatrix_apply, WithLp.ofLp_toLp]
  by_cases hk : k = ℓ
  · subst hk
    simp only [↓reduceIte]
    have hinner : ∑ j : Fin d, v j * u j = 0 := by
      simpa [PiLp.inner_apply, mul_comm] using hu
    calc ∑ j : Fin d, lam * v j * u j
      _ = lam * ∑ j : Fin d, v j * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = 0 := by rw [hinner, mul_zero]
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Ne.symm hjk]
    · simp

/-- Coordinate $\ell$ of $L_\lambda u$ vanishes for every $\lambda \in \mathbb{R}$ whenever
$\langle v, u \rangle = 0$, matching $(L_\lambda \epsilon_i)_\ell = 0 = (L_0 \epsilon_i)_\ell$ in
`appendix-addendum.tex`. -/
theorem toEuclideanLin_rankOnePerturbedMatrix_coord_eq_zero {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ⟪v, u⟫_ℝ = 0) :
    (rankOnePerturbedMatrix v ℓ lam).toEuclideanLin u ℓ = 0 := by
  rw [toEuclideanLin_rankOnePerturbedMatrix_of_inner_eq_zero v ℓ lam hu]
  simp

/-- **Orthogonal invariance of $L_\lambda$**: whenever $\langle v, u \rangle = 0$,
$L_\lambda u = L_0 u$ for all $\lambda \in \mathbb{R}$. -/
theorem toEuclideanLin_rankOnePerturbedMatrix_eq_zero {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ⟪v, u⟫_ℝ = 0) :
    (rankOnePerturbedMatrix v ℓ lam).toEuclideanLin u =
      (rankOnePerturbedMatrix v ℓ 0).toEuclideanLin u := by
  rw [toEuclideanLin_rankOnePerturbedMatrix_of_inner_eq_zero v ℓ lam hu,
    toEuclideanLin_rankOnePerturbedMatrix_of_inner_eq_zero v ℓ 0 hu]

/-- **Rank-one Cholesky perturbation $L_\lambda$**: given $v \in \mathbb{R}^d$ with $v_\ell = 1$,
$v_j = 0$ for $j > \ell$, and $\lambda > 0$, replaces row $\ell$ of $I_d$ with
$\lambda v^{\mathrm{T}}$. -/
def rankOnePerturbedCholesky {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d)
    (hvℓ : v ℓ = 1) (hv0 : ∀ j : Fin d, ℓ < j → v j = 0) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.PosDiagLowerTriangular d :=
  ⟨rankOnePerturbedMatrix v ℓ lam,
    by
      intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      rw [rankOnePerturbedMatrix_apply]
      split_ifs with h1 h2
      · subst h1
        rw [hv0 j hij', mul_zero]
      · exact False.elim (hij'.ne h2)
      · rfl,
    by
      intro i
      rw [rankOnePerturbedMatrix_apply]
      by_cases h : i = ℓ
      · subst h
        simpa [hvℓ] using hlam
      · simp [h]⟩

/-- Underlying matrix of `rankOnePerturbedCholesky` is `rankOnePerturbedMatrix v ℓ lam`. -/
theorem rankOnePerturbedCholesky_coe {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d)
    (hvℓ : v ℓ = 1) (hv0 : ∀ j : Fin d, ℓ < j → v j = 0) {lam : ℝ} (hlam : 0 < lam) :
    (rankOnePerturbedCholesky v ℓ hvℓ hv0 hlam).1 = rankOnePerturbedMatrix v ℓ lam := by
  unfold rankOnePerturbedCholesky
  rfl

theorem rankOnePerturbedCholesky_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d)
    (hvℓ : v ℓ = 1) (hv0 : ∀ j : Fin d, ℓ < j → v j = 0) {lam : ℝ} (hlam : 0 < lam)
    (i j : Fin d) :
    (rankOnePerturbedCholesky v ℓ hvℓ hv0 hlam).1 i j =
      if i = ℓ then lam * v j else if i = j then 1 else 0 := by
  rw [rankOnePerturbedCholesky_coe, rankOnePerturbedMatrix_apply]

private lemma sum_log_diag_rankOnePerturbedCholesky {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin d) (hvℓ : v ℓ = 1) (hv0 : ∀ j : Fin d, ℓ < j → v j = 0) {lam : ℝ}
    (hlam : 0 < lam) :
    ∑ j : Fin d, Real.log ((rankOnePerturbedCholesky v ℓ hvℓ hv0 hlam).1 j j) = Real.log lam := by
  rw [Finset.sum_eq_single ℓ]
  · simp [rankOnePerturbedCholesky_apply, hvℓ]
  · intro j _ hjℓ
    simp [rankOnePerturbedCholesky_apply, hjℓ]
  · simp

private lemma toEuclideanLin_rankOnePerturbedCholesky {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin d) (hvℓ : v ℓ = 1) (hv0 : ∀ j : Fin d, ℓ < j → v j = 0) {lam : ℝ}
    (hlam : 0 < lam) {u : EuclideanSpace ℝ (Fin d)} (hu : ⟪v, u⟫_ℝ = 0) :
    (rankOnePerturbedCholesky v ℓ hvℓ hv0 hlam).1.toEuclideanLin u =
      WithLp.toLp 2 (fun k ↦ if k = ℓ then 0 else u k) := by
  rw [rankOnePerturbedCholesky_coe]
  exact toEuclideanLin_rankOnePerturbedMatrix_of_inner_eq_zero v ℓ lam hu

end OrthogonalAndCholeskyPerturbation

section UnboundednessTheorem

/-- **Constant-plus-log-$\lambda$ formula along the Cholesky perturbation ray**: for $1 \le n < d$
and everywhere positive target density $p$, there exist a $\lambda$-indexed family of
lower-triangular positive-diagonal Cholesky factors $L_\lambda$ and a $\lambda$-independent
constant $c \in \mathbb{R}$ such that
$\hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(0, L_\lambda) = c + \ln \lambda$ for all
$\lambda > 0$. -/
theorem gaussianSaaElbo_rankOnePerturbed_eq {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ z, 0 < p z)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ (L : ∀ {lam : ℝ}, 0 < lam → TauCeti.PosDiagLowerTriangular d) (c : ℝ),
      ∀ {lam : ℝ} (hlam : 0 < lam),
        (∀ i : Fin n, 0 < p (gaussianReparam d (0, L hlam) (ε i))) ∧
          gaussianSaaElbo d p ε (0, L hlam) = c + Real.log lam := by
  obtain ⟨v, ℓ, hvℓ, hv0, horth⟩ := exists_normalized_orthogonal_of_lt hnd ε
  let L : ∀ {lam : ℝ}, 0 < lam → TauCeti.PosDiagLowerTriangular d :=
    fun {lam} hlam ↦ rankOnePerturbedCholesky v ℓ hvℓ hv0 hlam
  let z0 : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ WithLp.toLp 2 (fun k ↦ if k = ℓ then 0 else ε i k)
  let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n,
    (Real.log (p (z0 i)) + ((d : ℝ) / 2) * Real.log (2 * π) + ‖ε i‖ ^ 2 / 2)
  refine ⟨L, c, fun {lam} hlam ↦ ⟨fun i ↦ hp _, ?_⟩⟩
  have hrep : ∀ i : Fin n, gaussianReparam d (0, L hlam) (ε i) = z0 i := fun i ↦ by
    simp only [gaussianReparam_apply, zero_add]
    exact toEuclideanLin_rankOnePerturbedCholesky v ℓ hvℓ hv0 hlam (horth i)
  have hlog : ∀ i : Fin n,
      Real.log (p (gaussianReparam d (0, L hlam) (ε i))) -
        Real.log (gaussianApproxDensity d (0, L hlam) (gaussianReparam d (0, L hlam) (ε i))) =
      (Real.log (p (z0 i)) + ((d : ℝ) / 2) * Real.log (2 * π) + ‖ε i‖ ^ 2 / 2) +
        Real.log lam := fun i ↦ by
    have hlw := logWeight_gaussian d p (0, L hlam) (ε i)
    simp only [logWeight_apply] at hlw
    rw [hlw, hrep i, sum_log_diag_rankOnePerturbedCholesky v ℓ hvℓ hv0 hlam]
    ring
  rw [gaussianSaaElbo_apply]
  simp_rw [hlog]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← mul_assoc (n : ℝ)⁻¹, inv_mul_cancel₀ hn_ne, one_mul]

/-- **Divergence to $+\infty$ of the Gaussian SAA ELBO along the perturbation ray** as
$\lambda \to \infty$ when $1 \le n < d$. -/
theorem tendsto_gaussianSaaElbo_atTop {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ z, 0 < p z)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ L : ℝ → TauCeti.PosDiagLowerTriangular d,
      Tendsto (fun lam ↦ gaussianSaaElbo d p ε (0, L lam)) atTop atTop := by
  classical
  obtain ⟨Lpos, c, heq⟩ := gaussianSaaElbo_rankOnePerturbed_eq hn hnd hp ε
  let L : ℝ → TauCeti.PosDiagLowerTriangular d := fun lam ↦
    if h : 0 < lam then Lpos h else Lpos zero_lt_one
  refine ⟨L, ?_⟩
  have hevent : (fun lam ↦ c + Real.log lam) =ᶠ[atTop]
      fun lam ↦ gaussianSaaElbo d p ε (0, L lam) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [L]
    split_ifs with h
    · exact (heq hlam).2.symm
    · exact False.elim (h hlam)
  have hlim : Tendsto (fun lam ↦ c + Real.log lam) atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    exact (tendsto_atTop.mp Real.tendsto_log_atTop (M - c)).mono fun lam hlam ↦ by linarith
  exact hlim.congr' hevent

/-- **Theorem 2 of Giordano et al. (2023) (`appendix-addendum.tex`)**: for a dense-covariance
Gaussian variational family in dimension $d$ and any sample $\epsilon_1, \dots, \epsilon_n$ with
$1 \le n < d$ and positive target density $p$, the SAA ELBO training objective is unbounded above:
for every $M \in \mathbb{R}$, there exists $\theta = (\mu, L)$ with
$M < \hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\theta)$. -/
theorem gaussianSaaElbo_unboundedAbove {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ z, 0 < p z)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    ∃ θ : EuclideanSpace ℝ (Fin d) × TauCeti.PosDiagLowerTriangular d,
      M < gaussianSaaElbo d p ε θ := by
  obtain ⟨L, hlim⟩ := tendsto_gaussianSaaElbo_atTop hn hnd hp ε
  obtain ⟨lam, hlam⟩ := (tendsto_atTop.mp hlim (M + 1)).exists
  exact ⟨(0, L lam), by linarith⟩

/-- Range-unboundedness formulation of Theorem 2 of Giordano et al. (2023):
`Set.range (gaussianSaaElbo d p ε)` has no real upper bound when $1 \le n < d$. -/
theorem not_bddAbove_range_gaussianSaaElbo {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ z, 0 < p z)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) :
    ¬ BddAbove (Set.range (gaussianSaaElbo d p ε)) := by
  intro ⟨M, hM⟩
  obtain ⟨θ, hθ⟩ := gaussianSaaElbo_unboundedAbove hn hnd hp ε M
  exact hθ.not_ge (hM ⟨θ, rfl⟩)

/-- Extended-real supremum formulation of Theorem 2 of Giordano et al. (2023):
$\sup_{\theta \in \Theta} \hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\theta) = \infty$ when
$1 \le n < d$. -/
theorem iSup_ereal_gaussianSaaElbo_eq_top {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ z, 0 < p z)
    (ε : Fin n → EuclideanSpace ℝ (Fin d)) :
    (⨆ θ, (gaussianSaaElbo d p ε θ : EReal)) = ⊤ := by
  refine iSup_eq_top.mpr fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact ⟨(0, ⟨1, Matrix.isPosDiagLowerTriangular_one⟩), EReal.bot_lt_coe _⟩
  | coe r =>
      obtain ⟨θ, hθ⟩ := gaussianSaaElbo_unboundedAbove hn hnd hp ε r
      exact ⟨θ, EReal.coe_lt_coe_iff.mpr hθ⟩
  | top => exact False.elim (hb.ne rfl)

end UnboundednessTheorem

section SharpnessAndWitness

/-- **Sharpness of the annihilator step**: if the sample $\epsilon_1, \dots, \epsilon_n$ spans
all of $\mathbb{R}^d$ (which requires $d \le n$), no nonzero vector $v$ satisfies
$\langle v, \epsilon_i \rangle = 0$ for all $i$. -/
theorem no_nonzero_orthogonal_of_span_eq_top {d n : ℕ}
    {ε : Fin n → EuclideanSpace ℝ (Fin d)}
    (hspan : Submodule.span ℝ (Set.range ε) = ⊤) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ∀ i : Fin n, ⟪v, ε i⟫_ℝ = 0 := by
  rintro ⟨v, hv_ne, horth⟩
  have hv_mem : v ∈ (Submodule.span ℝ (Set.range ε))ᗮ := by
    refine (Submodule.mem_orthogonal _ v).mpr fun u hu ↦ ?_
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by simp [inner_add_left, hx, hy])
      (fun c x _ hx ↦ by simp [inner_smul_left, hx]) hu
    rcases hx with ⟨i, rfl⟩
    rw [real_inner_comm]
    exact horth i
  rw [hspan, Submodule.top_orthogonal_eq_bot] at hv_mem
  exact hv_ne hv_mem

/-- **Addendum minimum sample size rule (`appendix-addendum.tex`)**: choosing
$n_0 = 2^{\lceil \log_2 (2d + 1) \rceil}$ (modeled by `2 ^ Nat.clog 2 (2 * d + 1)`) is the
smallest power of two strictly exceeding $2d$, and hence satisfies $d \le n_0$, strictly avoiding
the $n < d$ unboundedness regime. -/
theorem two_mul_lt_pow_two_clog (d : ℕ) :
    2 * d < 2 ^ Nat.clog 2 (2 * d + 1) ∧ d ≤ 2 ^ Nat.clog 2 (2 * d + 1) ∧
      ∀ k : ℕ, 2 * d < 2 ^ k → 2 ^ Nat.clog 2 (2 * d + 1) ≤ 2 ^ k := by
  have hle : 2 * d + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (2 * d + 1)
  refine ⟨by omega, by omega, fun k hk ↦ ?_⟩
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hk)

/-- The addendum minimum sample size $n_0(d) = 2^{\lceil \log_2 (2d + 1) \rceil}$, defined as the
smallest power of two strictly exceeding $2d$. -/
def addendumMinSampleSize (d : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (2 * d + 1)

/-- Function-level definitional equation for `addendumMinSampleSize`. -/
theorem addendumMinSampleSize_def :
    addendumMinSampleSize = fun d : ℕ ↦ 2 ^ Nat.clog 2 (2 * d + 1) := by
  unfold addendumMinSampleSize
  rfl

/-- Pointwise definitional equation for `addendumMinSampleSize`. -/
@[simp, grind =]
theorem addendumMinSampleSize_apply (d : ℕ) :
    addendumMinSampleSize d = 2 ^ Nat.clog 2 (2 * d + 1) := by
  unfold addendumMinSampleSize
  rfl

/-- Characterization of `addendumMinSampleSize`: it strictly exceeds $2d$, dominates $d$, and is
minimal among all powers of two strictly exceeding $2d$. -/
theorem addendumMinSampleSize_spec (d : ℕ) :
    2 * d < addendumMinSampleSize d ∧ d ≤ addendumMinSampleSize d ∧
      ∀ k : ℕ, 2 * d < 2 ^ k → addendumMinSampleSize d ≤ 2 ^ k := by
  simpa only [addendumMinSampleSize_apply] using two_mul_lt_pow_two_clog d

/-- For every dimension $d$, `addendumMinSampleSize d` never falls into the $n < d$ unboundedness
regime. -/
theorem not_addendumMinSampleSize_lt (d : ℕ) : ¬ addendumMinSampleSize d < d :=
  Nat.not_lt.mpr (addendumMinSampleSize_spec d).2.1

/-- **Intended-domain 2D non-vacuity witness**: for $d = 2$ and $n = 1$ with standard normal target
density $p(z) = (2\pi)^{-1} \exp(-\|z\|^2 / 2)$ on $\mathbb{R}^2$ and sample $\epsilon_0 = e_0$,
the density is everywhere strictly positive, Lebesgue-integrable with integral $1$, and satisfies
every hypothesis of `gaussianSaaElbo_unboundedAbove` and `iSup_ereal_gaussianSaaElbo_eq_top`. -/
theorem gaussianUnboundedness_planar_witness :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let ε : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    (∀ z, 0 < p z) ∧ Measurable p ∧
      Integrable p volume ∧ ∫ z, p z ∂volume = 1 ∧
      (∀ M : ℝ, ∃ θ : EuclideanSpace ℝ (Fin 2) × TauCeti.PosDiagLowerTriangular 2,
        M < gaussianSaaElbo 2 p ε θ) ∧
      (⨆ θ, (gaussianSaaElbo 2 p ε θ : EReal)) = ⊤ := by
  intro p ε
  have hp_pos : ∀ z, 0 < p z := fun z ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos (by norm_num) 0 z
  have hp_meas : Measurable p :=
    TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1
  have hdens := TauCeti.Probability.multivariateGaussian_eq_withDensity
    (Matrix.PosDef.one (R := ℝ) (n := Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))
  have hlint : ∫⁻ z, ENNReal.ofReal (p z) ∂volume = 1 := by
    have h1 : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) Set.univ = 1 := by
      rw [← hdens]
      exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    simpa [p, TauCeti.Probability.multivariateGaussianPDF_def] using h1
  have hp_int : Integrable p volume := by
    refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (fun z ↦ ENNReal.ofReal ‖p z‖) = fun z ↦ ENNReal.ofReal (p z) := by
      ext z
      rw [Real.norm_of_nonneg (hp_pos z).le]
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  have hint_eq : ∫ z, p z ∂volume = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ (hp_pos z).le)
      hp_meas.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  exact ⟨hp_pos, hp_meas, hp_int, hint_eq,
    gaussianSaaElbo_unboundedAbove (by decide : 0 < 1) (by decide : 1 < 2) hp_pos ε,
    iSup_ereal_gaussianSaaElbo_eq_top (by decide : 0 < 1) (by decide : 1 < 2) hp_pos ε⟩

end SharpnessAndWitness

end Papers.arxiv_2304_06803
