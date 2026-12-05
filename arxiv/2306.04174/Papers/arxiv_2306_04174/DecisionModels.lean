module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Rychener, Daniel Kuhn, Tobias Sutter,
   "End-to-End Learning for Stochastic Optimization: A Bayesian Perspective", arXiv:2306.04174,
   https://arxiv.org/abs/2306.04174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_04174.BayesianTraining
public import Papers.arxiv_2306_04174.ErmTraining

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Moments.Variance

/-!
# Conjugate Gaussian MMSE, Decision Models, and Intended-Domain SGD Witnesses

Formalization of the concrete stochastic optimization models, conjugate Normal-Normal posterior
predictive derivations, minimum mean-square estimation (MMSE) shrinkage analysis, noisy
measurement observability limits, economic dispatch convexity and Lipschitz bounds, discrete
newsvendor posterior expectation reduction, and non-degenerate two-dimensional intended-domain
instantiations of the Bayesian and ERM SGD theorems from Rychener, Kuhn, and Sutter, *End-to-End
Learning for Stochastic Optimization: A Bayesian Perspective* (`arXiv:2306.04174`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_04174.normalPosteriorMean`, `Papers.arxiv_2306_04174.normalPosteriorVar`,
  `Papers.arxiv_2306_04174.ermMean`: conjugate Normal-Normal posterior predictive parameters
  and empirical sample mean.
* `Papers.arxiv_2306_04174.gaussianPDFReal_mul_bayes_factorization`,
  `Papers.arxiv_2306_04174.gaussianPDFReal_commonParent_marginal_eq`,
  `Papers.arxiv_2306_04174.hasLaw_normalPosterior_add_decomposition`: exact Gaussian Bayes
  density factorization, common-parent marginalization, and independent-sum decomposition.
* `Papers.arxiv_2306_04174.integral_sq_sub_eq_bias_add_var`,
  `Papers.arxiv_2306_04174.isMinOn_integral_sq_sub_iff`,
  `Papers.arxiv_2306_04174.gaussianPosterior_sq_loss_eq`,
  `Papers.arxiv_2306_04174.isMinOn_gaussianPosterior_sq_loss_iff`: quadratic-loss bias-variance
  decomposition and unique optimality of the posterior mean.
* `Papers.arxiv_2306_04174.mmseExperiment_posteriorMean_eq`,
  `Papers.arxiv_2306_04174.mmseExperiment_posteriorVar_eq`,
  `Papers.arxiv_2306_04174.mmseExperiment_shrinkage_towards_two`,
  `Papers.arxiv_2306_04174.ermMean_unbiased_gaussian`: closed forms, strict prior shrinkage
  towards `2`, and conditional unbiasedness of the sample mean.
* `Papers.arxiv_2306_04174.noisyMeasurementPosteriorMean_eq`,
  `Papers.arxiv_2306_04174.noisyMeasurementPosteriorVar_eq`,
  `Papers.arxiv_2306_04174.noisyMeasurementPosterior_density_factorization`,
  `Papers.arxiv_2306_04174.noisyMeasurementPosteriorMean_tendsto`,
  `Papers.arxiv_2306_04174.noisyMeasurementPosteriorVar_tendsto`: noisy-measurement posterior
  identities and zero-noise observability limits.
* `Papers.arxiv_2306_04174.economicDispatchLoss`,
  `Papers.arxiv_2306_04174.convexOn_economicDispatchLoss`,
  `Papers.arxiv_2306_04174.abs_economicDispatchLoss_sub_le`: economic dispatch loss convexity
  and Lipschitz continuity.
* `Papers.arxiv_2306_04174.newsvendorLoss`, `Papers.arxiv_2306_04174.convexOn_newsvendorLoss`,
  `Papers.arxiv_2306_04174.newsvendor_condExp_eq_sum`,
  `Papers.arxiv_2306_04174.newsvendor_condExp_eq_sum_of_condLaw`: newsvendor loss convexity
  and discrete posterior conditional-expectation reduction.
* `Papers.arxiv_2306_04174.witness_thm_equivalence_algo_1_fin2`,
  `Papers.arxiv_2306_04174.witness_thm_equivalence_algo_2_fin2`: non-degenerate two-dimensional
  intended-domain witnesses instantiating the Bayesian and ERM SGD theorems.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2306.04174`).
* Section 2 (L216–220): economic dispatch loss — `economicDispatchLoss`,
  `convexOn_economicDispatchLoss`, `abs_economicDispatchLoss_sub_le`.
* Section 2 (Figure 1a, L221–225): common-parent Normal-Normal posterior predictive law —
  `normalPosteriorMean`, `normalPosteriorVar`, `gaussianPDFReal_commonParent_marginal_eq`.
* Section 2 (Figure 1b, L227): noisy-measurement posterior and observability limits —
  `noisyMeasurementPosteriorMean_eq`, `noisyMeasurementPosteriorVar_eq`,
  `noisyMeasurementPosterior_density_factorization`, `noisyMeasurementPosteriorMean_tendsto`,
  `noisyMeasurementPosteriorVar_tendsto`.
* Section 4.2.2 (`\eqref{eq:mean-estimation}`, L514–522) & Appendix C.1 (L1013–1033): MMSE
  closed forms, independent Gaussian sum decomposition, prior shrinkage, and unbiasedness of the
  sample mean — `hasLaw_normalPosterior_add_decomposition`, `integral_sq_sub_eq_bias_add_var`,
  `isMinOn_integral_sq_sub_iff`, `gaussianPosterior_sq_loss_eq`,
  `isMinOn_gaussianPosterior_sq_loss_iff`, `mmseExperiment_posteriorMean_eq`,
  `mmseExperiment_posteriorVar_eq`, `mmseExperiment_shrinkage_towards_two`,
  `ermMean_unbiased_gaussian`.
* Section 5.1 (L739–745): discrete newsvendor loss and conditional-expectation identity —
  `newsvendorLoss`, `convexOn_newsvendorLoss`, `newsvendor_condExp_eq_sum`,
  `newsvendor_condExp_eq_sum_of_condLaw`.
* Theorems 4.3 & 4.5 (intended-domain non-vacuity checks on `ℝ²`) —
  `witness_thm_equivalence_algo_1_fin2`, `witness_thm_equivalence_algo_2_fin2`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2306_04174

/-! ### Conjugate Gaussian posterior predictive distribution and MMSE -/

section ConjugateGaussian

/-- Conjugate Normal-Normal posterior predictive mean given prior mean `μZ`, prior variance
`σZSq`, observation variance `σYSq`, and sample vector `x : Fin N → ℝ`. -/
def normalPosteriorMean {N : ℕ} (μZ σZSq σYSq : ℝ) (x : Fin N → ℝ) : ℝ :=
  (μZ / σZSq + (∑ n : Fin N, x n) / σYSq) / (1 / σZSq + (N : ℝ) / σYSq)

/-- Unapplied definitional equation for `normalPosteriorMean`. -/
theorem normalPosteriorMean_def {N : ℕ} (μZ σZSq σYSq : ℝ) :
    normalPosteriorMean (N := N) μZ σZSq σYSq =
      fun x ↦ (μZ / σZSq + (∑ n : Fin N, x n) / σYSq) / (1 / σZSq + (N : ℝ) / σYSq) := by rfl

/-- Pointwise evaluation formula for `normalPosteriorMean`. -/
@[simp]
theorem normalPosteriorMean_apply {N : ℕ} (μZ σZSq σYSq : ℝ) (x : Fin N → ℝ) :
    normalPosteriorMean μZ σZSq σYSq x =
      (μZ / σZSq + (∑ n : Fin N, x n) / σYSq) / (1 / σZSq + (N : ℝ) / σYSq) := by rfl

/-- Conjugate Normal-Normal posterior predictive variance given prior variance `σZSq`, observation
variance `σYSq`, and sample size `N`. -/
def normalPosteriorVar (σZSq σYSq : ℝ) (N : ℕ) : ℝ :=
  σYSq + (1 / σZSq + (N : ℝ) / σYSq)⁻¹

/-- Unapplied definitional equation for `normalPosteriorVar`. -/
theorem normalPosteriorVar_def (σZSq σYSq : ℝ) :
    normalPosteriorVar σZSq σYSq = fun N : ℕ ↦ σYSq + (1 / σZSq + (N : ℝ) / σYSq)⁻¹ := by rfl

/-- Pointwise evaluation formula for `normalPosteriorVar`. -/
@[simp]
theorem normalPosteriorVar_apply (σZSq σYSq : ℝ) (N : ℕ) :
    normalPosteriorVar σZSq σYSq N = σYSq + (1 / σZSq + (N : ℝ) / σYSq)⁻¹ := by rfl

/-- Strict positivity of the conjugate Normal-Normal posterior predictive variance. -/
theorem normalPosteriorVar_pos {σZSq σYSq : ℝ} (hZ : 0 < σZSq) (hY : 0 < σYSq) (N : ℕ) :
    0 < normalPosteriorVar σZSq σYSq N := by
  rw [normalPosteriorVar_apply]; positivity

/-- Sample mean (empirical risk minimizer under squared error loss) of a real sample vector. -/
def ermMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, x i

/-- Unapplied definitional equation for `ermMean`. -/
theorem ermMean_def {N : ℕ} :
    (ermMean (N := N)) = fun x ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N, x i := by rfl

/-- Pointwise evaluation formula for `ermMean`. -/
@[simp]
theorem ermMean_apply {N : ℕ} (x : Fin N → ℝ) :
    ermMean x = ((N : ℝ)⁻¹) * ∑ i : Fin N, x i := by rfl

/-- Exact two-variable Gaussian Bayes factorization: the joint density of `Z ~ N(μ, v₁)` and
`Y | Z ~ N(Z, v₂)` factors into the marginal density `N(μ, v₁ + v₂)` for `Y` times the conjugate
posterior density for `Z | Y`. -/
theorem gaussianPDFReal_mul_bayes_factorization (μ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (y z : ℝ) :
    gaussianPDFReal μ v₁ z * gaussianPDFReal z v₂ y =
      gaussianPDFReal μ (v₁ + v₂) y *
        gaussianPDFReal
          ((μ / (v₁ : ℝ) + y / (v₂ : ℝ)) / (1 / (v₁ : ℝ) + 1 / (v₂ : ℝ)))
          ⟨(1 / (v₁ : ℝ) + 1 / (v₂ : ℝ))⁻¹, by positivity⟩ z := by
  have h1 : (0 : ℝ) < v₁ := hv₁
  have h2 : (0 : ℝ) < v₂ := hv₂
  have h12 : (0 : ℝ) < (v₁ : ℝ) + v₂ := add_pos h1 h2
  have hprec : (0 : ℝ) < 1 / (v₁ : ℝ) + 1 / v₂ := by positivity
  let vPost : ℝ≥0 := ⟨(1 / (v₁ : ℝ) + 1 / v₂)⁻¹, by positivity⟩
  change gaussianPDFReal μ v₁ z * gaussianPDFReal z v₂ y =
    gaussianPDFReal μ (v₁ + v₂) y *
      gaussianPDFReal ((μ / v₁ + y / v₂) / (1 / (v₁ : ℝ) + 1 / v₂)) vPost z
  have hvPost_coe : (vPost : ℝ) = (1 / (v₁ : ℝ) + 1 / v₂)⁻¹ := rfl
  simp only [gaussianPDFReal_def, NNReal.coe_add, hvPost_coe]
  have hconst : (√(2 * Real.pi * v₁))⁻¹ * (√(2 * Real.pi * v₂))⁻¹ =
      (√(2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ *
        (√(2 * Real.pi * (1 / (v₁ : ℝ) + 1 / v₂)⁻¹))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp [h1.ne', h2.ne', h12.ne']; ring
  have hexp : -(z - μ) ^ 2 / (2 * v₁) + -(y - z) ^ 2 / (2 * v₂) =
      -(y - μ) ^ 2 / (2 * ((v₁ : ℝ) + v₂)) +
        -(z - (μ / v₁ + y / v₂) / (1 / (v₁ : ℝ) + 1 / v₂)) ^ 2 /
          (2 * (1 / (v₁ : ℝ) + 1 / v₂)⁻¹) := by
    field_simp [h1.ne', h2.ne', h12.ne', hprec.ne']; ring
  have hL : (√(2 * Real.pi * v₁))⁻¹ * Real.exp (-(z - μ) ^ 2 / (2 * v₁)) *
        ((√(2 * Real.pi * v₂))⁻¹ * Real.exp (-(y - z) ^ 2 / (2 * v₂))) =
      ((√(2 * Real.pi * v₁))⁻¹ * (√(2 * Real.pi * v₂))⁻¹) *
        Real.exp (-(z - μ) ^ 2 / (2 * v₁) + -(y - z) ^ 2 / (2 * v₂)) := by
    rw [Real.exp_add]; ring
  have hR : (√(2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ *
        Real.exp (-(y - μ) ^ 2 / (2 * ((v₁ : ℝ) + v₂))) *
        ((√(2 * Real.pi * (1 / (v₁ : ℝ) + 1 / v₂)⁻¹))⁻¹ *
          Real.exp (-(z - (μ / v₁ + y / v₂) / (1 / (v₁ : ℝ) + 1 / v₂)) ^ 2 /
            (2 * (1 / (v₁ : ℝ) + 1 / v₂)⁻¹))) =
      ((√(2 * Real.pi * ((v₁ : ℝ) + v₂)))⁻¹ *
          (√(2 * Real.pi * (1 / (v₁ : ℝ) + 1 / v₂)⁻¹))⁻¹) *
        Real.exp (-(y - μ) ^ 2 / (2 * ((v₁ : ℝ) + v₂)) +
          -(z - (μ / v₁ + y / v₂) / (1 / (v₁ : ℝ) + 1 / v₂)) ^ 2 /
            (2 * (1 / (v₁ : ℝ) + 1 / v₂)⁻¹)) := by
    rw [Real.exp_add]; ring
  rw [hL, hR, hconst, hexp]

private lemma gaussianPDFReal_likelihood_factorization {N : ℕ} (μZ : ℝ) {vZ vY : ℝ≥0}
    (hvZ : 0 < vZ) (hvY : 0 < vY) (x : Fin N → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ,
      gaussianPDFReal μZ vZ z * ∏ n : Fin N, gaussianPDFReal z vY (x n) =
        C * gaussianPDFReal (normalPosteriorMean μZ vZ vY x)
          ⟨(1 / (vZ : ℝ) + (N : ℝ) / vY)⁻¹, by positivity⟩ z := by
  have hZ : (0 : ℝ) < vZ := hvZ
  have hY : (0 : ℝ) < vY := hvY
  let τ : ℝ := 1 / (vZ : ℝ) + (N : ℝ) / vY
  have hτ : 0 < τ := by positivity
  let μPost : ℝ := normalPosteriorMean μZ vZ vY x
  let A : ℝ := (√(2 * Real.pi * vZ))⁻¹ * ((√(2 * Real.pi * vY))⁻¹) ^ N * √(2 * Real.pi * τ⁻¹)
  let E : ℝ := (μPost ^ 2 * τ - μZ ^ 2 / vZ - (∑ n : Fin N, (x n) ^ 2) / vY) / 2
  refine ⟨A * Real.exp E, mul_pos (by positivity) (Real.exp_pos E), fun z ↦ ?_⟩
  have hprod : ∏ n : Fin N, gaussianPDFReal z vY (x n) =
      ((√(2 * Real.pi * vY))⁻¹) ^ N * Real.exp (∑ n : Fin N, -(x n - z) ^ 2 / (2 * vY)) := by
    simp only [gaussianPDFReal_def]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
  have hsum_sq : ∑ n : Fin N, (x n - z) ^ 2 =
      (∑ n : Fin N, (x n) ^ 2) - 2 * z * (∑ n : Fin N, x n) + (N : ℝ) * z ^ 2 := by
    calc ∑ n : Fin N, (x n - z) ^ 2
        = ∑ n : Fin N, ((x n) ^ 2 - 2 * z * x n + z ^ 2) :=
          Finset.sum_congr rfl fun n _ ↦ by ring
      _ = (∑ n : Fin N, (x n) ^ 2) - 2 * z * (∑ n : Fin N, x n) + (N : ℝ) * z ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp : -(z - μZ) ^ 2 / (2 * vZ) + (∑ n : Fin N, -(x n - z) ^ 2 / (2 * vY)) =
      E + -(z - μPost) ^ 2 / (2 * τ⁻¹) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hsum_sq]
    dsimp only [E, μPost, τ, normalPosteriorMean]
    field_simp [hZ.ne', hY.ne', hτ.ne']; ring
  have hsqrt_pos : 0 < √(2 * Real.pi * τ⁻¹) := by positivity
  rw [hprod]
  simp only [gaussianPDFReal_def]
  calc (√(2 * Real.pi * vZ))⁻¹ * Real.exp (-(z - μZ) ^ 2 / (2 * vZ)) *
        (((√(2 * Real.pi * vY))⁻¹) ^ N * Real.exp (∑ n : Fin N, -(x n - z) ^ 2 / (2 * vY)))
      = (√(2 * Real.pi * vZ))⁻¹ * ((√(2 * Real.pi * vY))⁻¹) ^ N *
          (Real.exp E * Real.exp (-(z - μPost) ^ 2 / (2 * τ⁻¹))) := by
        rw [← Real.exp_add, ← hexp, Real.exp_add]; ring
    _ = A * Real.exp E * ((√(2 * Real.pi * τ⁻¹))⁻¹ * Real.exp (-(z - μPost) ^ 2 / (2 * τ⁻¹))) := by
        dsimp only [A]; field_simp [hsqrt_pos.ne']

/-- Exact marginalization of the Normal-Normal common-parent joint density over the latent
confounder `z`: the marginal density of `X = x` is strictly positive and the joint density
marginalized over `z` equals the marginal density of `X = x` times the Gaussian posterior
predictive density `N(normalPosteriorMean μZ vZ vY x, normalPosteriorVar vZ vY N)`. -/
theorem gaussianPDFReal_commonParent_marginal_eq {N : ℕ} (μZ : ℝ) {vZ vY : ℝ≥0}
    (hvZ : 0 < vZ) (hvY : 0 < vY) (x : Fin N → ℝ) (y : ℝ) :
    0 < (∫ z, gaussianPDFReal μZ vZ z * ∏ n : Fin N, gaussianPDFReal z vY (x n)) ∧
      (∫ z, gaussianPDFReal μZ vZ z *
            (gaussianPDFReal z vY y * ∏ n : Fin N, gaussianPDFReal z vY (x n))) =
        (∫ z, gaussianPDFReal μZ vZ z * ∏ n : Fin N, gaussianPDFReal z vY (x n)) *
          gaussianPDFReal (normalPosteriorMean μZ vZ vY x)
            ⟨normalPosteriorVar vZ vY N, (normalPosteriorVar_pos hvZ hvY N).le⟩ y := by
  let vPostZ : ℝ≥0 := ⟨(1 / (vZ : ℝ) + (N : ℝ) / vY)⁻¹, by positivity⟩
  have hvPostZ : 0 < vPostZ := by
    change (0 : ℝ) < (1 / (vZ : ℝ) + (N : ℝ) / vY)⁻¹; positivity
  obtain ⟨C, hC_pos, hfac⟩ := gaussianPDFReal_likelihood_factorization μZ hvZ hvY x
  have hmarg : (∫ z, gaussianPDFReal μZ vZ z * ∏ n : Fin N, gaussianPDFReal z vY (x n)) = C := by
    rw [show (fun z ↦ gaussianPDFReal μZ vZ z * ∏ n : Fin N, gaussianPDFReal z vY (x n)) =
        fun z ↦ C * gaussianPDFReal (normalPosteriorMean μZ vZ vY x) vPostZ z from funext hfac,
      integral_const_mul, integral_gaussianPDFReal_eq_one _ hvPostZ.ne', mul_one]
  refine ⟨hmarg.symm ▸ hC_pos, ?_⟩
  let vPostZY : ℝ≥0 := ⟨(1 / (vPostZ : ℝ) + 1 / vY)⁻¹, by positivity⟩
  have hvPostZY : 0 < vPostZY := by
    change (0 : ℝ) < (1 / (vPostZ : ℝ) + 1 / vY)⁻¹; positivity
  have hvPred_eq : vPostZ + vY =
      ⟨normalPosteriorVar vZ vY N, (normalPosteriorVar_pos hvZ hvY N).le⟩ := by
    apply NNReal.eq
    change (1 / (vZ : ℝ) + (N : ℝ) / vY)⁻¹ + (vY : ℝ) = normalPosteriorVar vZ vY N
    rw [normalPosteriorVar_apply]; ring
  have hintegrand :
      (fun z ↦ gaussianPDFReal μZ vZ z *
          (gaussianPDFReal z vY y * ∏ n : Fin N, gaussianPDFReal z vY (x n))) =
        fun z ↦ (C * gaussianPDFReal (normalPosteriorMean μZ vZ vY x) (vPostZ + vY) y) *
          gaussianPDFReal ((normalPosteriorMean μZ vZ vY x / vPostZ + y / vY) /
            (1 / (vPostZ : ℝ) + 1 / vY)) vPostZY z := funext fun z ↦ by
    have hmul : gaussianPDFReal μZ vZ z *
          (gaussianPDFReal z vY y * ∏ n : Fin N, gaussianPDFReal z vY (x n)) =
        (gaussianPDFReal μZ vZ z * ∏ n : Fin N, gaussianPDFReal z vY (x n)) *
          gaussianPDFReal z vY y := by ring
    rw [hmul, hfac z, mul_assoc, gaussianPDFReal_mul_bayes_factorization _ hvPostZ hvY y z]
    ring
  rw [hintegrand, integral_const_mul, integral_gaussianPDFReal_eq_one _ hvPostZY.ne', mul_one,
    hmarg, hvPred_eq]

/-- Independent Gaussian sum representation of the conjugate posterior predictive law:
if `A ~ N(0, vY)` and `B ~ N(0, (1 / vZ + N / vY)⁻¹)` are independent, then
`normalPosteriorMean μZ vZ vY x + A + B` has law
`N(normalPosteriorMean μZ vZ vY x, normalPosteriorVar vZ vY N)`. -/
theorem hasLaw_normalPosterior_add_decomposition {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μZ : ℝ) {vZ vY : ℝ≥0} (hvZ : 0 < vZ) (hvY : 0 < vY) (x : Fin N → ℝ)
    {A B : Ω → ℝ} (hAB : IndepFun A B P) (hA : HasLaw A (gaussianReal 0 vY) P)
    (hB : HasLaw B (gaussianReal 0 ⟨(1 / (vZ : ℝ) + (N : ℝ) / vY)⁻¹, by positivity⟩) P) :
    HasLaw (fun ω ↦ normalPosteriorMean μZ vZ vY x + A ω + B ω)
      (gaussianReal (normalPosteriorMean μZ vZ vY x)
        ⟨normalPosteriorVar vZ vY N, (normalPosteriorVar_pos hvZ hvY N).le⟩) P := by
  let vPostZ : ℝ≥0 := ⟨(1 / (vZ : ℝ) + (N : ℝ) / vY)⁻¹, by positivity⟩
  have hsum : HasLaw (fun ω ↦ A ω + B ω) (gaussianReal (0 + 0) (vY + vPostZ)) P :=
    ⟨hA.aemeasurable.add hB.aemeasurable, gaussianReal_add_gaussianReal_of_indepFun hAB hA hB⟩
  have hshift := gaussianReal_const_add hsum (normalPosteriorMean μZ vZ vY x)
  have hfun : (fun ω ↦ normalPosteriorMean μZ vZ vY x + (A ω + B ω)) =
      fun ω ↦ normalPosteriorMean μZ vZ vY x + A ω + B ω :=
    funext fun ω ↦ (add_assoc _ _ _).symm
  have hvar : vY + vPostZ =
      ⟨normalPosteriorVar vZ vY N, (normalPosteriorVar_pos hvZ hvY N).le⟩ := by
    apply NNReal.eq
    change (vY : ℝ) + (1 / (vZ : ℝ) + (N : ℝ) / vY)⁻¹ = normalPosteriorVar vZ vY N
    rw [normalPosteriorVar_apply]
  simpa only [hfun, zero_add, hvar] using hshift

/-- Bias-variance decomposition of the expected squared error under any finite-variance
probability measure `Q` on `ℝ`: `∫ y, (y - a)^2 ∂Q = (a - μ)^2 + ∫ y, (y - μ)^2 ∂Q`. -/
theorem integral_sq_sub_eq_bias_add_var {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hL2 : MemLp id 2 Q) (a : ℝ) :
    ∫ y, (y - a) ^ 2 ∂Q =
      (a - ∫ y, y ∂Q) ^ 2 + ∫ y, (y - ∫ y', y' ∂Q) ^ 2 ∂Q := by
  set μ : ℝ := ∫ y, y ∂Q
  have hid_int : Integrable (fun y : ℝ ↦ y) Q := hL2.integrable one_le_two
  have hsq_int : Integrable (fun y : ℝ ↦ (y - μ) ^ 2) Q := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, sq_abs] using
      (hL2.sub (memLp_const μ)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hlin_int : Integrable (fun y : ℝ ↦ 2 * (μ - a) * (y - μ)) Q :=
    (hid_int.sub (integrable_const μ)).const_mul (2 * (μ - a))
  have h12_int : Integrable (fun y : ℝ ↦ (y - μ) ^ 2 + 2 * (μ - a) * (y - μ)) Q :=
    hsq_int.add hlin_int
  have hlin_zero : ∫ y, 2 * (μ - a) * (y - μ) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub hid_int (integrable_const μ), integral_const,
      probReal_univ, one_smul]
    simp [μ]
  rw [show (fun y : ℝ ↦ (y - a) ^ 2) =
      fun y ↦ ((y - μ) ^ 2 + 2 * (μ - a) * (y - μ)) + (a - μ) ^ 2 from funext fun _ ↦ by ring,
    integral_add h12_int (integrable_const _), integral_add hsq_int hlin_int, hlin_zero,
    integral_const, probReal_univ, one_smul]
  ring

/-- Unique global optimality of the mean for expected squared loss under any finite-variance
probability measure `Q` on `ℝ`. -/
theorem isMinOn_integral_sq_sub_iff {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hL2 : MemLp id 2 Q) (a : ℝ) :
    IsMinOn (fun a' : ℝ ↦ ∫ y, (y - a') ^ 2 ∂Q) Set.univ a ↔ a = ∫ y, y ∂Q := by
  set μ : ℝ := ∫ y, y ∂Q
  constructor
  · intro hmin
    have hle : ∫ y, (y - a) ^ 2 ∂Q ≤ ∫ y, (y - μ) ^ 2 ∂Q := hmin (Set.mem_univ μ)
    rw [integral_sq_sub_eq_bias_add_var hL2 a] at hle
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · rintro rfl a' _
    change ∫ y, (y - μ) ^ 2 ∂Q ≤ ∫ y, (y - a') ^ 2 ∂Q
    rw [integral_sq_sub_eq_bias_add_var hL2 a']
    linarith [sq_nonneg (a' - μ)]

/-- Exact expected squared error under a Gaussian distribution `N(μ, v)`:
`∫ y, (y - a)^2 ∂(gaussianReal μ v) = (a - μ)^2 + v`. -/
theorem gaussianPosterior_sq_loss_eq (μ : ℝ) (v : ℝ≥0) (a : ℝ) :
    ∫ y, (y - a) ^ 2 ∂(gaussianReal μ v) = (a - μ) ^ 2 + (v : ℝ) := by
  rw [integral_sq_sub_eq_bias_add_var (memLp_id_gaussianReal 2) a, integral_id_gaussianReal]
  have hv := variance_id_gaussianReal (μ := μ) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq] at hv
  rw [integral_id_gaussianReal] at hv
  rw [hv]

/-- Unique global minimizer of the Gaussian posterior quadratic loss is the conjugate posterior
mean `normalPosteriorMean μZ σZSq σYSq x`. -/
theorem isMinOn_gaussianPosterior_sq_loss_iff {N : ℕ} (μZ σZSq σYSq : ℝ) (vPred : ℝ≥0)
    (x : Fin N → ℝ) (a : ℝ) :
    IsMinOn (fun a' : ℝ ↦
        ∫ y, (y - a') ^ 2 ∂(gaussianReal (normalPosteriorMean μZ σZSq σYSq x) vPred))
      Set.univ a ↔ a = normalPosteriorMean μZ σZSq σYSq x := by
  rw [isMinOn_integral_sq_sub_iff (memLp_id_gaussianReal 2) a, integral_id_gaussianReal]

/-- Closed-form conjugate posterior mean for prior `N(2, 1 / 4)`, observation variance `4`, and
sample size `20`. -/
theorem mmseExperiment_posteriorMean_eq (x : Fin 20 → ℝ) :
    normalPosteriorMean 2 (1 / 4) 4 x = (8 + (1 / 4) * ∑ i : Fin 20, x i) / 9 := by
  rw [normalPosteriorMean_apply]; norm_num; ring

/-- Closed-form conjugate posterior predictive variance for prior variance `1 / 4`, observation
variance `4`, and sample size `20`. -/
theorem mmseExperiment_posteriorVar_eq :
    normalPosteriorVar (1 / 4) 4 20 = 4 + ((1 : ℝ) / (1 / 4) + 20 / 4)⁻¹ ∧
      normalPosteriorVar (1 / 4) 4 20 = 37 / 9 := by
  rw [normalPosteriorVar_apply]; constructor <;> norm_num

/-- Strict shrinkage of the conjugate posterior mean towards the prior mean `2`: the deviation
from `2` equals `5 / 9` times the sample-mean deviation, yielding strictly smaller distance to
`2` whenever `ermMean x ≠ 2`. -/
theorem mmseExperiment_shrinkage_towards_two (x : Fin 20 → ℝ) :
    normalPosteriorMean 2 (1 / 4) 4 x - 2 = (5 / 9) * (ermMean x - 2) ∧
      (ermMean x ≠ 2 → |normalPosteriorMean 2 (1 / 4) 4 x - 2| < |ermMean x - 2|) := by
  have hlin : normalPosteriorMean 2 (1 / 4) 4 x - 2 = (5 / 9) * (ermMean x - 2) := by
    rw [mmseExperiment_posteriorMean_eq, ermMean_apply]; ring
  refine ⟨hlin, fun hne ↦ ?_⟩
  rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 9)]
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]

private lemma integrable_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert j s, f i ω) = fun ω ↦ f j ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert hj
    rw [heq]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hf_s : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert j s, f i ω) = fun ω ↦ f j ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert hj
    rw [heq, integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_finset_sum_real s hf_s), ih hf_s, Finset.sum_insert hj]

/-- Conditional unbiasedness of the sample mean `ermMean` under `N` i.i.d. Gaussian draws
`N(z, vY)` for any `N > 0`. -/
theorem ermMean_unbiased_gaussian {N : ℕ} (hN : 0 < N) (z : ℝ) (vY : ℝ≥0) :
    ∫ x, ermMean x ∂(Measure.pi fun _ : Fin N ↦ gaussianReal z vY) = z := by
  let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal z vY
  have hmap : ∀ i : Fin N, μN.map (Function.eval i) = gaussianReal z vY := fun i ↦
    (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal z vY) i).map_eq
  have hcoord_int : ∀ i : Fin N, Integrable (fun x : Fin N → ℝ ↦ x i) μN := fun i ↦ by
    have h1 : Integrable id (μN.map (Function.eval i)) := by
      rw [hmap i]; exact (memLp_id_gaussianReal 2).integrable one_le_two
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp h1
  have hcoord_eq : ∀ i : Fin N, ∫ x, x i ∂μN = z := fun i ↦ by
    have h := integral_map (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
      (μ := μN)
    rw [hmap i] at h
    simp only [id_eq] at h
    rw [integral_id_gaussianReal] at h
    exact h.symm
  rw [show (fun x : Fin N → ℝ ↦ ermMean x) = fun x ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N, x i from
      funext ermMean_apply,
    integral_const_mul, integral_finset_sum_real Finset.univ fun i _ ↦ hcoord_int i]
  simp only [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- Algebraic identity for the noisy-measurement Gaussian posterior mean when `Y ~ N(μY, σYSq)`
and `X | Y ~ N(Y, σXSq)`. -/
theorem noisyMeasurementPosteriorMean_eq {μY σYSq σXSq : ℝ} (hY : 0 < σYSq) (hX : 0 < σXSq)
    (x : ℝ) :
    (μY / σYSq + x / σXSq) / (1 / σYSq + 1 / σXSq) =
      μY + σYSq * (σYSq + σXSq)⁻¹ * (x - μY) := by
  have hYX : σYSq + σXSq ≠ 0 := (add_pos hY hX).ne'
  have hprec : 1 / σYSq + 1 / σXSq ≠ 0 := by positivity
  field_simp [hY.ne', hX.ne', hYX, hprec]; ring

/-- Algebraic identity for the noisy-measurement Gaussian posterior variance when `Y ~ N(μY, σYSq)`
and `X | Y ~ N(Y, σXSq)`. -/
theorem noisyMeasurementPosteriorVar_eq {σYSq σXSq : ℝ} (hY : 0 < σYSq) (hX : 0 < σXSq) :
    (1 / σYSq + 1 / σXSq)⁻¹ = σYSq - σYSq ^ 2 * (σYSq + σXSq)⁻¹ := by
  have hYX : σYSq + σXSq ≠ 0 := (add_pos hY hX).ne'
  have hprec : 1 / σYSq + 1 / σXSq ≠ 0 := by positivity
  field_simp [hY.ne', hX.ne', hYX, hprec]; ring

/-- Exact Gaussian density factorization for the noisy-measurement model `Y ~ N(μY, vY)` and
`X | Y ~ N(Y, vX)` expressing the joint density as marginal `N(μY, vY + vX)` times posterior
`N(μY + vY (vY + vX)⁻¹ (x - μY), vY - vY² (vY + vX)⁻¹)`. -/
theorem noisyMeasurementPosterior_density_factorization (μY : ℝ) {vY vX : ℝ≥0}
    (hvY : 0 < vY) (hvX : 0 < vX) (x y : ℝ) :
    gaussianPDFReal μY vY y * gaussianPDFReal y vX x =
      gaussianPDFReal μY (vY + vX) x *
        gaussianPDFReal (μY + (vY : ℝ) * ((vY : ℝ) + vX)⁻¹ * (x - μY))
          ⟨(vY : ℝ) - (vY : ℝ) ^ 2 * ((vY : ℝ) + vX)⁻¹, by
            rw [← noisyMeasurementPosteriorVar_eq (show (0 : ℝ) < vY from hvY)
              (show (0 : ℝ) < vX from hvX)]
            positivity⟩ y := by
  have hfac := gaussianPDFReal_mul_bayes_factorization μY hvY hvX x y
  have hmean := noisyMeasurementPosteriorMean_eq (show (0 : ℝ) < vY from hvY)
    (show (0 : ℝ) < vX from hvX) (μY := μY) x
  have hvar :
      (⟨(1 / (vY : ℝ) + 1 / vX)⁻¹, by positivity⟩ : ℝ≥0) =
        ⟨(vY : ℝ) - (vY : ℝ) ^ 2 * ((vY : ℝ) + vX)⁻¹, by
          rw [← noisyMeasurementPosteriorVar_eq (show (0 : ℝ) < vY from hvY)
            (show (0 : ℝ) < vX from hvX)]
          positivity⟩ := by
    apply NNReal.eq
    exact noisyMeasurementPosteriorVar_eq (show (0 : ℝ) < vY from hvY)
      (show (0 : ℝ) < vX from hvX)
  rwa [hmean, hvar] at hfac

/-- Zero-noise observability limit for the noisy-measurement posterior mean: as the measurement
noise variance `σXSq → 0⁺`, the posterior mean converges to the observation `x`. -/
theorem noisyMeasurementPosteriorMean_tendsto {μY σYSq : ℝ} (hY : 0 < σYSq) (x : ℝ) :
    Tendsto (fun σXSq : ℝ ↦ μY + σYSq * (σYSq + σXSq)⁻¹ * (x - μY)) (𝓝[>] 0) (𝓝 x) := by
  have hden : (σYSq + (0 : ℝ)) ≠ 0 := by linarith
  have hcont : ContinuousAt (fun σXSq : ℝ ↦ μY + σYSq * (σYSq + σXSq)⁻¹ * (x - μY)) 0 := by
    fun_prop (disch := assumption)
  have hval : μY + σYSq * (σYSq + 0)⁻¹ * (x - μY) = x := by
    rw [add_zero, mul_inv_cancel₀ hY.ne', one_mul]; ring
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [hval] at ht

/-- Zero-noise observability limit for the noisy-measurement posterior variance: as the measurement
noise variance `σXSq → 0⁺`, the posterior variance vanishes. -/
theorem noisyMeasurementPosteriorVar_tendsto {σYSq : ℝ} (hY : 0 < σYSq) :
    Tendsto (fun σXSq : ℝ ↦ σYSq - σYSq ^ 2 * (σYSq + σXSq)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hden : (σYSq + (0 : ℝ)) ≠ 0 := by linarith
  have hcont : ContinuousAt (fun σXSq : ℝ ↦ σYSq - σYSq ^ 2 * (σYSq + σXSq)⁻¹) 0 := by
    fun_prop (disch := assumption)
  have hval : σYSq - σYSq ^ 2 * (σYSq + 0)⁻¹ = 0 := by field_simp [hY.ne']; ring
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [hval] at ht

end ConjugateGaussian

/-! ### Economic dispatch and discrete newsvendor problem identities -/

section DispatchAndNewsvendor

/-- Economic dispatch loss capturing generator production cost `cᵀ a` and unmet-demand penalty
`p * max (d - y - ∑ j, a j) 0` for wind generation `y` and demand `d`. -/
def economicDispatchLoss {J : ℕ} (c : Fin J → ℝ) (p d y : ℝ) (a : Fin J → ℝ) : ℝ :=
  (∑ j : Fin J, c j * a j) + p * max (d - y - ∑ j : Fin J, a j) 0

/-- Unapplied definitional equation for `economicDispatchLoss`. -/
theorem economicDispatchLoss_def {J : ℕ} (c : Fin J → ℝ) (p d y : ℝ) :
    economicDispatchLoss c p d y =
      fun a ↦ (∑ j : Fin J, c j * a j) + p * max (d - y - ∑ j : Fin J, a j) 0 := by rfl

/-- Pointwise evaluation formula for `economicDispatchLoss`. -/
@[simp]
theorem economicDispatchLoss_apply {J : ℕ} (c : Fin J → ℝ) (p d y : ℝ) (a : Fin J → ℝ) :
    economicDispatchLoss c p d y a =
      (∑ j : Fin J, c j * a j) + p * max (d - y - ∑ j : Fin J, a j) 0 := by rfl

/-- Global convexity of the economic dispatch loss in the generator output vector `a` whenever
the unmet-demand penalty satisfies `0 ≤ p`. -/
theorem convexOn_economicDispatchLoss {J : ℕ} (c : Fin J → ℝ) {p : ℝ} (hp : 0 ≤ p) (d y : ℝ) :
    ConvexOn ℝ Set.univ (economicDispatchLoss c p d y) := by
  refine ⟨convex_univ, fun a₁ _ a₂ _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  simp only [economicDispatchLoss_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hlin : ∑ j : Fin J, c j * (t₁ * a₁ j + t₂ * a₂ j) =
      t₁ * (∑ j : Fin J, c j * a₁ j) + t₂ * (∑ j : Fin J, c j * a₂ j) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  have haff : d - y - ∑ j : Fin J, (t₁ * a₁ j + t₂ * a₂ j) =
      t₁ * (d - y - ∑ j : Fin J, a₁ j) + t₂ * (d - y - ∑ j : Fin J, a₂ j) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc d - y - (t₁ * ∑ j : Fin J, a₁ j + t₂ * ∑ j : Fin J, a₂ j)
        = (t₁ + t₂) * (d - y) - (t₁ * ∑ j : Fin J, a₁ j + t₂ * ∑ j : Fin J, a₂ j) := by
          rw [ht12, one_mul]
      _ = t₁ * (d - y - ∑ j : Fin J, a₁ j) + t₂ * (d - y - ∑ j : Fin J, a₂ j) := by ring
  have hmax : max (d - y - ∑ j : Fin J, (t₁ * a₁ j + t₂ * a₂ j)) 0 ≤
      t₁ * max (d - y - ∑ j : Fin J, a₁ j) 0 + t₂ * max (d - y - ∑ j : Fin J, a₂ j) 0 := by
    rw [haff]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂))
      (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _)))
  rw [hlin]
  nlinarith [mul_le_mul_of_nonneg_left hmax hp]

/-- Global Lipschitz bound for the economic dispatch loss in the generator output vector `a`
with respect to the supremum norm on `Fin J → ℝ`. -/
theorem abs_economicDispatchLoss_sub_le {J : ℕ} (c : Fin J → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (d y : ℝ) (a₁ a₂ : Fin J → ℝ) :
    |economicDispatchLoss c p d y a₁ - economicDispatchLoss c p d y a₂| ≤
      ((∑ j : Fin J, |c j|) + p * (J : ℝ)) * ‖a₁ - a₂‖ := by
  have hcoord : ∀ j : Fin J, |a₁ j - a₂ j| ≤ ‖a₁ - a₂‖ := fun j ↦ by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (a₁ - a₂) j
  have hpart1 : |∑ j : Fin J, c j * a₁ j - ∑ j : Fin J, c j * a₂ j| ≤
      (∑ j : Fin J, |c j|) * ‖a₁ - a₂‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    calc |∑ j : Fin J, (c j * a₁ j - c j * a₂ j)|
        ≤ ∑ j : Fin J, |c j * a₁ j - c j * a₂ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin J, |c j| * |a₁ j - a₂ j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, abs_mul]
      _ ≤ ∑ j : Fin J, |c j| * ‖a₁ - a₂‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
  have hmax_lip : ∀ u v : ℝ, |max u 0 - max v 0| ≤ |u - v| := fun u v ↦ by
    rw [abs_le]
    constructor <;> rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv <;>
      simp only [max_eq_right hu, max_eq_left hu, max_eq_right hv, max_eq_left hv] <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have hpart2 :
      |max (d - y - ∑ j : Fin J, a₁ j) 0 - max (d - y - ∑ j : Fin J, a₂ j) 0| ≤
        (J : ℝ) * ‖a₁ - a₂‖ := by
    calc |max (d - y - ∑ j : Fin J, a₁ j) 0 - max (d - y - ∑ j : Fin J, a₂ j) 0|
        ≤ |(d - y - ∑ j : Fin J, a₁ j) - (d - y - ∑ j : Fin J, a₂ j)| := hmax_lip _ _
      _ = |∑ j : Fin J, (a₁ j - a₂ j)| := by
          rw [show (d - y - ∑ j : Fin J, a₁ j) - (d - y - ∑ j : Fin J, a₂ j) =
            -(∑ j : Fin J, (a₁ j - a₂ j)) by rw [Finset.sum_sub_distrib]; ring, abs_neg]
      _ ≤ ∑ j : Fin J, |a₁ j - a₂ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin J, ‖a₁ - a₂‖ := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (J : ℝ) * ‖a₁ - a₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [economicDispatchLoss_apply, economicDispatchLoss_apply]
  have hsplit : (∑ j : Fin J, c j * a₁ j) + p * max (d - y - ∑ j : Fin J, a₁ j) 0 -
        ((∑ j : Fin J, c j * a₂ j) + p * max (d - y - ∑ j : Fin J, a₂ j) 0) =
      (∑ j : Fin J, c j * a₁ j - ∑ j : Fin J, c j * a₂ j) +
        p * (max (d - y - ∑ j : Fin J, a₁ j) 0 - max (d - y - ∑ j : Fin J, a₂ j) 0) := by ring
  rw [hsplit]
  calc |(∑ j : Fin J, c j * a₁ j - ∑ j : Fin J, c j * a₂ j) +
          p * (max (d - y - ∑ j : Fin J, a₁ j) 0 - max (d - y - ∑ j : Fin J, a₂ j) 0)|
      ≤ |∑ j : Fin J, c j * a₁ j - ∑ j : Fin J, c j * a₂ j| +
          p * |max (d - y - ∑ j : Fin J, a₁ j) 0 - max (d - y - ∑ j : Fin J, a₂ j) 0| := by
        simpa [abs_mul, abs_of_nonneg hp] using abs_add_le
          (∑ j : Fin J, c j * a₁ j - ∑ j : Fin J, c j * a₂ j)
          (p * (max (d - y - ∑ j : Fin J, a₁ j) 0 - max (d - y - ∑ j : Fin J, a₂ j) 0))
    _ ≤ (∑ j : Fin J, |c j|) * ‖a₁ - a₂‖ + p * ((J : ℝ) * ‖a₁ - a₂‖) :=
        add_le_add hpart1 (mul_le_mul_of_nonneg_left hpart2 hp)
    _ = ((∑ j : Fin J, |c j|) + p * (J : ℝ)) * ‖a₁ - a₂‖ := by ring

/-- Newsvendor cost `p * a - q * min a y` for wholesale price `p`, retail price `q`, realized
demand `y`, and order quantity `a`. -/
def newsvendorLoss (p q y a : ℝ) : ℝ :=
  p * a - q * min a y

/-- Unapplied definitional equation for `newsvendorLoss`. -/
theorem newsvendorLoss_def (p q y : ℝ) :
    newsvendorLoss p q y = fun a ↦ p * a - q * min a y := by rfl

/-- Pointwise evaluation formula for `newsvendorLoss`. -/
@[simp]
theorem newsvendorLoss_apply (p q y a : ℝ) :
    newsvendorLoss p q y a = p * a - q * min a y := by rfl

/-- Global convexity of the newsvendor cost in the order quantity `a` whenever `0 ≤ q`. -/
theorem convexOn_newsvendorLoss (p : ℝ) {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    ConvexOn ℝ Set.univ (newsvendorLoss p q y) := by
  refine ⟨convex_univ, fun a₁ _ a₂ _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  simp only [newsvendorLoss_apply, smul_eq_mul]
  have hmin : t₁ * min a₁ y + t₂ * min a₂ y ≤ min (t₁ * a₁ + t₂ * a₂) y :=
    le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht₁)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ht₂))
      (by
        calc t₁ * min a₁ y + t₂ * min a₂ y
            ≤ t₁ * y + t₂ * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ht₁)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) ht₂)
          _ = y := by rw [← add_mul, ht12, one_mul])
  nlinarith [mul_le_mul_of_nonneg_left hmin hq]

private lemma condExp_finset_sum_ae {ι Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Filter.EventuallyEq.of_eq condExp_zero
  | @insert j s hj ih =>
    have hf_j : Integrable (f j) P := hf j (Finset.mem_insert_self j s)
    have hf_s : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert j s, f i ω) = fun ω ↦ f j ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert hj
    rw [heq]
    filter_upwards [condExp_add hf_j (integrable_finset_sum_real s hf_s) m, ih hf_s] with ω hadd hih
    change P[f j + fun ω' ↦ ∑ i ∈ s, f i ω' | m] ω = ∑ i ∈ insert j s, P[f i | m] ω
    simp only [Pi.add_apply] at hadd
    rw [hadd, hih, Finset.sum_insert hj]

/-- Discrete newsvendor posterior expectation reduction: when the conditional expectation of each
demand-level indicator `1_{Y = j}` given `X` matches `𝔼[Z_j | X]`, the conditional expected
newsvendor loss given `X` equals `∑ j, newsvendorLoss p q (j + 1) a * 𝔼[Z_j | X]` almost surely. -/
theorem newsvendor_condExp_eq_sum {d : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Fin d} {Z : Ω → Fin d → ℝ} {X : Ω → 𝒳}
    (hY : Measurable Y)
    (hcond : ∀ j : Fin d,
      P[(Y ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        P[fun ω ↦ Z ω j | MeasurableSpace.comap X inferInstance])
    (p q a : ℝ) :
    P[fun ω ↦ newsvendorLoss p q ((Y ω : ℕ) + 1) a | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ∑ j : Fin d, newsvendorLoss p q ((j : ℕ) + 1) a *
        P[fun ω' ↦ Z ω' j | MeasurableSpace.comap X inferInstance] ω := by
  let 𝒢 : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  have hdecomp : (fun ω ↦ newsvendorLoss p q ((Y ω : ℕ) + 1) a) =
      fun ω ↦ ∑ j : Fin d, newsvendorLoss p q ((j : ℕ) + 1) a *
        (Y ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [Finset.sum_eq_single (Y ω)]
    · simp
    · intro j _ hj; simp [Set.indicator_of_notMem, Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ (Y ω)) hmem
  have hind_int : ∀ j : Fin d, Integrable (fun ω ↦ newsvendorLoss p q ((j : ℕ) + 1) a *
      (Y ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) ω) P := fun j ↦
    ((integrable_const (1 : ℝ)).indicator (hY (measurableSet_singleton j))).const_mul _
  have hlin := condExp_finset_sum_ae (m := 𝒢) Finset.univ fun j _ ↦ hind_int j
  have hterm : ∀ j : Fin d, P[fun ω ↦ newsvendorLoss p q ((j : ℕ) + 1) a *
        (Y ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢] =ᵐ[P]
      fun ω ↦ newsvendorLoss p q ((j : ℕ) + 1) a * P[fun ω' ↦ Z ω' j | 𝒢] ω := fun j ↦ by
    filter_upwards [condExp_smul (newsvendorLoss p q ((j : ℕ) + 1) a)
      ((Y ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ))) 𝒢, hcond j] with ω hsm hj
    change P[newsvendorLoss p q ((j : ℕ) + 1) a •
      (Y ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω = _
    dsimp only [𝒢] at hsm ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, hj]
  rw [hdecomp]
  refine hlin.trans ?_
  filter_upwards [ae_all_iff.mpr hterm] with ω hω
  exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- Tower-property derivation of the discrete newsvendor conditional expectation reduction from
the conditional demand-law identity `P[1_{Y = j} | X, Z] = Z_j`. -/
theorem newsvendor_condExp_eq_sum_of_condLaw {d : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → Fin d} {Z : Ω → Fin d → ℝ} {X : Ω → 𝒳}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hcond : ∀ j : Fin d,
      P[(Y ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance] =ᵐ[P]
        fun ω ↦ Z ω j)
    (p q a : ℝ) :
    P[fun ω ↦ newsvendorLoss p q ((Y ω : ℕ) + 1) a | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ∑ j : Fin d, newsvendorLoss p q ((j : ℕ) + 1) a *
        P[fun ω' ↦ Z ω' j | MeasurableSpace.comap X inferInstance] ω := by
  have hm₁₂ : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance :=
    (measurable_fst.comp (Measurable.of_comap_le (f := fun ω ↦ (X ω, Z ω)) le_rfl)).comap_le
  have hm₂ : MeasurableSpace.comap (fun ω ↦ (X ω, Z ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hX.prodMk hZ).comap_le
  have : IsFiniteMeasure (P.trim hm₂) := isFiniteMeasure_trim hm₂
  refine newsvendor_condExp_eq_sum hY (fun j ↦ ?_) p q a
  exact (condExp_condExp_of_le hm₁₂ hm₂).symm.trans (condExp_congr_ae (hcond j))

end DispatchAndNewsvendor

/-! ### Joint non-degenerate two-dimensional intended-domain SGD witnesses -/

section IntendedDomainWitnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def witnessVec0 : E2 := WithLp.toLp 2 ![1, 0]
private def witnessVec1 : E2 := WithLp.toLp 2 ![0, 1]

private lemma toLp_fin2_eq (f : Fin 2 → ℝ) :
    WithLp.toLp 2 f = f 0 • witnessVec0 + f 1 • witnessVec1 := by
  ext i; fin_cases i <;> simp [witnessVec0, witnessVec1]

private def witnessLoss (y a : E2) : ℝ :=
  ∑ i : Fin 2, (1 - Real.cos (a.ofLp i - y.ofLp i))

private def witnessGradLoss (y a : E2) : E2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ Real.sin (a.ofLp i - y.ofLp i))

private def witnessDecision {𝒳 : Type*} (φ : 𝒳 → E2) (w : E2) (x : 𝒳) : E2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ Real.sin (w.ofLp i + (φ x).ofLp i))

private def witnessDiagCLM (d : Fin 2 → ℝ) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ d i * v.ofLp i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun r u ↦ by ext i; simp; ring }

private def witnessDm {𝒳 : Type*} (φ : 𝒳 → E2) (w : E2) (x : 𝒳) : E2 →L[ℝ] E2 :=
  witnessDiagCLM (fun i ↦ Real.cos (w.ofLp i + (φ x).ofLp i))

private lemma witnessLoss_isBounded : IsBoundedLoss witnessLoss 4 := by
  rw [isBoundedLoss_iff]
  refine ⟨by norm_num, fun y a ↦ ?_⟩
  have hnn : 0 ≤ witnessLoss y a :=
    Finset.sum_nonneg fun i _ ↦ by linarith [Real.cos_le_one (a.ofLp i - y.ofLp i)]
  have hle : witnessLoss y a ≤ 4 := by
    calc witnessLoss y a
        ≤ ∑ _i : Fin 2, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [Real.neg_one_le_cos (a.ofLp i - y.ofLp i)]
      _ = 4 := by norm_num
  rwa [abs_of_nonneg hnn]

private lemma witnessLoss_isSmooth : IsSmoothLoss witnessLoss witnessGradLoss 2 1 := by
  rw [isSmoothLoss_iff]
  refine ⟨by norm_num, by norm_num, fun y a ↦ ?_, fun y a ↦ ?_, fun y a₁ a₂ ↦ ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    have hcoord : ∀ i : Fin 2,
        HasFDerivAt (fun a' : E2 ↦ 1 - Real.cos (a'.ofLp i - y.ofLp i))
          ((Real.sin (a.ofLp i - y.ofLp i)) • (EuclideanSpace.proj i : E2 →L[ℝ] ℝ)) a := fun i ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos (t - y.ofLp i))
          (Real.sin (a.ofLp i - y.ofLp i)) ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ) a) := by
        simpa using ((hasDerivAt_id (a.ofLp i)).sub_const (y.ofLp i)).cos.const_sub 1
      exact h1.comp_hasFDerivAt a (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcoord i).congr_fderiv ?_
    ext v
    simp [witnessGradLoss, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  · have hsq : ‖witnessGradLoss y a‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 2, ‖(witnessGradLoss y a).ofLp i‖ ^ 2
          = ∑ i : Fin 2, (Real.sin (a.ofLp i - y.ofLp i)) ^ 2 := by
            simp [witnessGradLoss, Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.sin_sq_le_one _
        _ ≤ (2 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (witnessGradLoss y a)]
  · rw [one_mul]
    have hsq : ‖witnessGradLoss y a₁ - witnessGradLoss y a₂‖ ^ 2 ≤ ‖a₁ - a₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlip : |Real.sin (a₁.ofLp i - y.ofLp i) - Real.sin (a₂.ofLp i - y.ofLp i)| ≤
          |a₁.ofLp i - a₂.ofLp i| := by
        simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
          Real.lipschitzWith_sin.dist_le_mul (a₁.ofLp i - y.ofLp i) (a₂.ofLp i - y.ofLp i)
      simpa [witnessGradLoss, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
    nlinarith [norm_nonneg (witnessGradLoss y a₁ - witnessGradLoss y a₂), norm_nonneg (a₁ - a₂)]

private lemma opNorm_witnessDiagCLM_le (d : Fin 2 → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i : Fin 2, |d i| ≤ C) : ‖witnessDiagCLM d‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖witnessDiagCLM d v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : (d i) ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    simpa [witnessDiagCLM, Real.norm_eq_abs, mul_pow] using
      mul_le_mul_of_nonneg_right hdi (sq_nonneg (v.ofLp i))
  nlinarith [norm_nonneg (witnessDiagCLM d v), mul_nonneg hC (norm_nonneg v)]

private lemma adjoint_witnessDiagCLM (d : Fin 2 → ℝ) :
    (witnessDiagCLM d).adjoint = witnessDiagCLM d := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [witnessDiagCLM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring

private lemma witnessDecision_isSmooth {𝒳 : Type*} (φ : 𝒳 → E2) :
    IsSmoothDecisionMap (witnessDecision φ) (witnessDm φ) 1 1 := by
  rw [isSmoothDecisionMap_iff]
  refine ⟨by norm_num, by norm_num, fun x w ↦ ?_, fun x w ↦ ?_, fun x w₁ w₂ ↦ ?_⟩
  · have hcoord : ∀ i : Fin 2,
        HasFDerivAt (fun w' : E2 ↦ Real.sin (w'.ofLp i + (φ x).ofLp i))
          ((Real.cos (w.ofLp i + (φ x).ofLp i)) • (EuclideanSpace.proj i : E2 →L[ℝ] ℝ)) w :=
      fun i ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t + (φ x).ofLp i))
            (Real.cos (w.ofLp i + (φ x).ofLp i)) ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ) w) := by
          simpa using ((hasDerivAt_id (w.ofLp i)).add_const ((φ x).ofLp i)).sin
        exact h1.comp_hasFDerivAt w (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt
    have hfun : (fun w' : E2 ↦ witnessDecision φ w' x) =
        fun w' ↦ Real.sin (w'.ofLp 0 + (φ x).ofLp 0) • witnessVec0 +
          Real.sin (w'.ofLp 1 + (φ x).ofLp 1) • witnessVec1 :=
      funext fun w' ↦ toLp_fin2_eq _
    rw [hfun]
    refine (((hcoord 0).smul_const witnessVec0).add
      ((hcoord 1).smul_const witnessVec1)).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [witnessDm, witnessDiagCLM, witnessVec0, witnessVec1]
  · exact opNorm_witnessDiagCLM_le _ zero_le_one fun i ↦ Real.abs_cos_le_one _
  · rw [one_mul]
    have hdiff : witnessDm φ w₁ x - witnessDm φ w₂ x =
        witnessDiagCLM (fun i ↦
          Real.cos (w₁.ofLp i + (φ x).ofLp i) - Real.cos (w₂.ofLp i + (φ x).ofLp i)) := by
      ext v i; simp [witnessDm, witnessDiagCLM, sub_mul]
    rw [hdiff]
    refine opNorm_witnessDiagCLM_le _ (norm_nonneg _) fun i ↦ ?_
    have hlip : |Real.cos (w₁.ofLp i + (φ x).ofLp i) - Real.cos (w₂.ofLp i + (φ x).ofLp i)| ≤
        |w₁.ofLp i - w₂.ofLp i| := by
      simpa [Real.dist_eq, add_sub_add_right_eq_sub] using
        Real.lipschitzWith_cos.dist_le_mul (w₁.ofLp i + (φ x).ofLp i) (w₂.ofLp i + (φ x).ofLp i)
    have hcoord : |w₁.ofLp i - w₂.ofLp i| ≤ ‖w₁ - w₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w₁ - w₂) i
    exact hlip.trans hcoord

private lemma witnessCompGrad_eq {𝒳 : Type*} (φ : 𝒳 → E2) (w : E2) (x : 𝒳) (y : E2) :
    compGrad witnessGradLoss (witnessDecision φ) (witnessDm φ) w x y =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        Real.cos (w.ofLp i + (φ x).ofLp i) *
          Real.sin (Real.sin (w.ofLp i + (φ x).ofLp i) - y.ofLp i)) := by
  rw [compGrad_apply, witnessDm, adjoint_witnessDiagCLM]
  ext i; simp [witnessDiagCLM, witnessGradLoss, witnessDecision]

private lemma continuous_witnessLoss : Continuous (Function.uncurry witnessLoss) := by
  have heq : Function.uncurry witnessLoss = fun q : E2 × E2 ↦
      (1 - Real.cos (q.2.ofLp 0 - q.1.ofLp 0)) + (1 - Real.cos (q.2.ofLp 1 - q.1.ofLp 1)) :=
    funext fun q ↦ by rw [Function.uncurry_apply_pair]; simp [witnessLoss, Fin.sum_univ_two]; ring
  rw [heq]
  have hterm : ∀ i : Fin 2, Continuous (fun q : E2 × E2 ↦ 1 - Real.cos (q.2.ofLp i - q.1.ofLp i)) :=
    fun i ↦ continuous_const.sub (Real.continuous_cos.comp
      (((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp continuous_snd).sub
        ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp continuous_fst)))
  exact (hterm 0).add (hterm 1)

private lemma continuous_witnessDecision {𝒳 : Type*} [TopologicalSpace 𝒳] {φ : 𝒳 → E2}
    (hφ : Continuous φ) (w : E2) : Continuous (witnessDecision φ w) := by
  rw [show witnessDecision φ w = fun x ↦
      Real.sin (w.ofLp 0 + (φ x).ofLp 0) • witnessVec0 +
        Real.sin (w.ofLp 1 + (φ x).ofLp 1) • witnessVec1 from funext fun _ ↦ toLp_fin2_eq _]
  have hc : ∀ i : Fin 2, Continuous (fun x : 𝒳 ↦ Real.sin (w.ofLp i + (φ x).ofLp i)) := fun i ↦
    Real.continuous_sin.comp
      (continuous_const.add ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp hφ))
  exact ((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)

private lemma continuous_witnessCompGrad {𝒳 : Type*} [TopologicalSpace 𝒳] {φ : 𝒳 → E2}
    (hφ : Continuous φ) :
    Continuous (Function.uncurry
      (fun (w : E2) (p : 𝒳 × E2) ↦
        compGrad witnessGradLoss (witnessDecision φ) (witnessDm φ) w p.1 p.2)) := by
  have heq : Function.uncurry (fun (w : E2) (p : 𝒳 × E2) ↦
        compGrad witnessGradLoss (witnessDecision φ) (witnessDm φ) w p.1 p.2) =
      fun q : E2 × (𝒳 × E2) ↦
        (Real.cos (q.1.ofLp 0 + (φ q.2.1).ofLp 0) *
          Real.sin (Real.sin (q.1.ofLp 0 + (φ q.2.1).ofLp 0) - q.2.2.ofLp 0)) • witnessVec0 +
        (Real.cos (q.1.ofLp 1 + (φ q.2.1).ofLp 1) *
          Real.sin (Real.sin (q.1.ofLp 1 + (φ q.2.1).ofLp 1) - q.2.2.ofLp 1)) • witnessVec1 :=
    funext fun q ↦ by rw [Function.uncurry_apply_pair, witnessCompGrad_eq, toLp_fin2_eq]
  rw [heq]
  have hc : ∀ i : Fin 2, Continuous (fun q : E2 × (𝒳 × E2) ↦
      Real.cos (q.1.ofLp i + (φ q.2.1).ofLp i) *
        Real.sin (Real.sin (q.1.ofLp i + (φ q.2.1).ofLp i) - q.2.2.ofLp i)) := fun i ↦ by
    have harg : Continuous (fun q : E2 × (𝒳 × E2) ↦ q.1.ofLp i + (φ q.2.1).ofLp i) :=
      ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp continuous_fst).add
        ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp
          (hφ.comp (continuous_fst.comp continuous_snd)))
    have hy : Continuous (fun q : E2 × (𝒳 × E2) ↦ q.2.2.ofLp i) :=
      (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp (continuous_snd.comp continuous_snd)
    exact (Real.continuous_cos.comp harg).mul
      (Real.continuous_sin.comp ((Real.continuous_sin.comp harg).sub hy))
  exact ((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)

private def twoPointProbMeasure {α : Type*} [MeasurableSpace α] (a b : α) : Measure α :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac a) + ((1 / 2 : ℝ≥0∞) • Measure.dirac b)

private lemma isProbabilityMeasure_twoPointProbMeasure {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure (twoPointProbMeasure a b) := by
  refine ⟨?_⟩
  simp only [twoPointProbMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma exists_iid_prod_invStep {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    let η : ℕ → ℝ := fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)
    let hη : ∀ k < 2, 0 < η k := fun k _ ↦
      div_pos one_pos (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (ξ : ℕ → Ω₀ → α) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ω₀ × Fin 2))),
      let P : Measure (Ω₀ × Fin 2) := P₀.prod (invStepWeightedMeasure η 2 (by norm_num) hη)
      (∀ n, Measurable (ξ n)) ∧
      (∀ n, P.map (fun p : Ω₀ × Fin 2 ↦ ξ n p.1) = μ) ∧
      (∀ k, Measurable[ℱ (k + 1)] (fun p : Ω₀ × Fin 2 ↦ ξ (k + 1) p.1)) ∧
      (∀ k, Indep ((inferInstance : MeasurableSpace α).comap
        (fun p : Ω₀ × Fin 2 ↦ ξ (k + 1) p.1)) (ℱ k) P) ∧
      P.map (Prod.snd : Ω₀ × Fin 2 → Fin 2) =
        invStepWeightedMeasure η 2 (by norm_num) hη := by
  intro η hη
  obtain ⟨Ω₀, _, P₀, ξ, hξ_meas, hξ_law, hξ_indep, hP₀⟩ := exists_iid ℕ μ
  let ν : Measure (Fin 2) := invStepWeightedMeasure η 2 (by norm_num) hη
  let P : Measure (Ω₀ × Fin 2) := P₀.prod ν
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ω₀ × Fin 2)) :=
    { seq := fun k ↦ ⨆ j ∈ {j : ℕ | 1 ≤ j ∧ j ≤ k},
        MeasurableSpace.comap (fun p : Ω₀ × Fin 2 ↦ ξ j p.1) inferInstance
      mono' := fun _ _ hab ↦ biSup_mono fun _ hj ↦ ⟨hj.1, hj.2.trans hab⟩
      le' := fun _ ↦ iSup₂_le fun j _ ↦ ((hξ_meas j).comp measurable_fst).comap_le }
  have hmap_fst : P.map Prod.fst = P₀ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hlaw : ∀ n, P.map (fun p : Ω₀ × Fin 2 ↦ ξ n p.1) = μ := fun n ↦ by
    change P.map ((ξ n) ∘ Prod.fst) = μ
    rw [← Measure.map_map (hξ_meas n) measurable_fst, hmap_fst, (hξ_law n).map_eq]
  have hindep_prod : iIndepFun (fun j (p : Ω₀ × Fin 2) ↦ ξ j p.1) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hξ_indep ⊢
    intro S sets hsets
    have hpre : (⋂ i ∈ S, (fun p : Ω₀ × Fin 2 ↦ ξ i p.1) ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, ξ i ⁻¹' sets i) := by ext ⟨_, _⟩; simp
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, ξ i ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ hξ_meas i (hsets i hi)
    rw [hpre, ← Measure.map_apply measurable_fst hmeas_inter, hmap_fst, hξ_indep S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    change P₀ (ξ i ⁻¹' sets i) = P (Prod.fst ⁻¹' (ξ i ⁻¹' sets i))
    rw [← Measure.map_apply measurable_fst (hξ_meas i (hsets i hi)), hmap_fst]
  refine ⟨Ω₀, inferInstance, P₀, hP₀, ξ, ℱ, hξ_meas, hlaw, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact Measurable.of_comap_le (le_iSup₂
      (f := fun j (_ : j ∈ {j : ℕ | 1 ≤ j ∧ j ≤ k + 1}) ↦
        MeasurableSpace.comap (fun p : Ω₀ × Fin 2 ↦ ξ j p.1) inferInstance)
      (k + 1) ⟨Nat.succ_le_succ (Nat.zero_le k), le_rfl⟩)
  · suffices Indep (⨆ j ∈ ({k + 1} : Set ℕ),
        MeasurableSpace.comap (fun p : Ω₀ × Fin 2 ↦ ξ j p.1) inferInstance) (ℱ k) P by
      simpa using this
    exact indep_iSup_of_disjoint (fun j ↦ ((hξ_meas j).comp measurable_fst).comap_le)
      hindep_prod (Set.disjoint_singleton_left.mpr (by simp))
  · simp only [Measure.map_snd_prod, measure_univ, one_smul]

/-- Joint non-degenerate two-dimensional intended-domain witness for the Bayesian SGD theorems:
on `W = 𝒜 = 𝒳 = 𝒴 = EuclideanSpace ℝ (Fin 2)` with bounded smooth non-constant cosine loss and
sine decision map, an i.i.d. two-point 2D sample stream and an independent inverse-step weighted
stopping index jointly satisfy both `thm_equivalence_algo_1_part_i` and
`thm_equivalence_algo_1_part_ii_rate` at horizon `K = 2`. -/
theorem witness_thm_equivalence_algo_1_fin2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X Y : Ω → EuclideanSpace ℝ (Fin 2))
      (ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Dm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (w₀ : Ω → EuclideanSpace ℝ (Fin 2))
      (Xk Yk : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (R : Ω → Fin 2),
      (∃ a₁ a₂, ℓ 0 a₁ ≠ ℓ 0 a₂) ∧ (∃ w₁ w₂, m w₁ 0 ≠ m w₂ 0) ∧
      IsBoundedLoss ℓ 4 ∧ IsSmoothLoss ℓ gradℓ 2 1 ∧ IsSmoothDecisionMap m Dm 1 1 ∧
      (∀ k : ℕ, P[alg1Grad gradℓ m Dm (fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)) w₀ Xk Yk k | ℱ k] =ᵐ[P]
        fun ω ↦ gradient (parametricExpectedLoss P X Y ℓ m)
          (alg1Iterate gradℓ m Dm (fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)) w₀ Xk Yk k ω)) ∧
      ∫ ω, ‖gradient (parametricExpectedLoss P X Y ℓ m)
          (alg1Iterate gradℓ m Dm (fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)) w₀ Xk Yk
            ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ≤
        (3 * ((2 * (4 : ℝ)) / 1 + 1 * smoothCompLip 2 1 1 1 * (1 * 2) ^ 2 +
          2 * (1 : ℝ) ^ 2 * (smoothCompLip 2 1 1 1) ^ 2 * (1 * 2) ^ 2)) / Real.sqrt 2 := by
  let μ₀ : Measure (E2 × E2) :=
    twoPointProbMeasure (0, witnessVec0) (witnessVec1, witnessVec0 + witnessVec1)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_twoPointProbMeasure _ _
  let η : ℕ → ℝ := fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)
  have hη : ∀ k < 2, 0 < η k := fun k _ ↦
    div_pos one_pos (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))
  obtain ⟨Ω₀, _, P₀, _, ξ, ℱ, hξ_meas, hlaw, hξk_meas, hindep_k, hR_law⟩ :=
    exists_iid_prod_invStep μ₀
  let P : Measure (Ω₀ × Fin 2) := P₀.prod (invStepWeightedMeasure η 2 (by norm_num) hη)
  let X : Ω₀ × Fin 2 → E2 := fun p ↦ (ξ 0 p.1).1
  let Y : Ω₀ × Fin 2 → E2 := fun p ↦ (ξ 0 p.1).2
  let Xk : ℕ → Ω₀ × Fin 2 → E2 := fun k p ↦ (ξ (k + 1) p.1).1
  let Yk : ℕ → Ω₀ × Fin 2 → E2 := fun k p ↦ (ξ (k + 1) p.1).2
  let w₀ : Ω₀ × Fin 2 → E2 := fun _ ↦ 0
  have hX : Measurable X := measurable_fst.comp ((hξ_meas 0).comp measurable_fst)
  have hY : Measurable Y := measurable_snd.comp ((hξ_meas 0).comp measurable_fst)
  have hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k) := fun k ↦ measurable_fst.comp (hξk_meas k)
  have hYk_meas : ∀ k, Measurable[ℱ (k + 1)] (Yk k) := fun k ↦ measurable_snd.comp (hξk_meas k)
  have hXY_law : ∀ k, P.map (fun p ↦ (Xk k p, Yk k p)) = P.map (fun p ↦ (X p, Y p)) :=
    fun k ↦ (hlaw (k + 1)).trans (hlaw 0).symm
  have hiter_fst : ∀ n : ℕ, ∃ f : Ω₀ → E2, Measurable f ∧
      alg1Iterate witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk n =
        fun p ↦ f p.1 := by
    intro n; induction n with
    | zero => exact ⟨fun _ ↦ 0, measurable_const, alg1Iterate_zero ..⟩
    | succ n ih =>
      obtain ⟨f, hf_meas, hf_eq⟩ := ih
      refine ⟨fun ω₀ ↦ f ω₀ - η n • compGrad witnessGradLoss (witnessDecision id) (witnessDm id)
          (f ω₀) (ξ (n + 1) ω₀).1 (ξ (n + 1) ω₀).2,
        hf_meas.sub (((continuous_witnessCompGrad continuous_id).measurable.comp
          (hf_meas.prodMk (hξ_meas (n + 1)))).const_smul (η n)), ?_⟩
      ext ⟨ω₀, r⟩; rw [alg1Iterate_succ, alg1Grad_apply, hf_eq]
  have hind_R : ∀ k : Fin 2, IndepFun (Prod.snd : Ω₀ × Fin 2 → Fin 2)
      (fun p ↦ ‖gradient (parametricExpectedLoss P X Y witnessLoss (witnessDecision id))
        (alg1Iterate witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk
          ((k : ℕ) + 1) p)‖ ^ 2) P := fun k ↦ by
    obtain ⟨f, hf_meas, hf_eq⟩ := hiter_fst ((k : ℕ) + 1)
    have hℓ_ae : ∀ w,
        AEStronglyMeasurable (fun p ↦ witnessLoss (Y p) (witnessDecision id w (X p))) P :=
      fun w ↦ (continuous_witnessLoss.stronglyMeasurable.comp_measurable
        (hY.prodMk
          ((continuous_witnessDecision continuous_id w).measurable.comp hX))).aestronglyMeasurable
    have hg_ae : ∀ w, AEStronglyMeasurable
        (fun p ↦ compGrad witnessGradLoss (witnessDecision id) (witnessDm id) w (X p) (Y p)) P :=
      fun w ↦ ((continuous_witnessCompGrad continuous_id).stronglyMeasurable.comp_measurable
        (measurable_const.prodMk (hX.prodMk hY))).aestronglyMeasurable
    have hgrad_cont : Continuous (gradient (parametricExpectedLoss P X Y witnessLoss
        (witnessDecision id))) := by
      have hgeq : gradient (parametricExpectedLoss P X Y witnessLoss (witnessDecision id)) =
          fun w ↦ ∫ p, compGrad witnessGradLoss (witnessDecision id) (witnessDm id)
            w (X p) (Y p) ∂P := funext fun w ↦ (hasGradientAt_parametricExpectedLoss
        witnessLoss_isBounded witnessLoss_isSmooth (witnessDecision_isSmooth id)
        hℓ_ae (hg_ae w)).gradient
      rw [hgeq]
      exact (hasLipschitzGrad_parametricExpectedLoss (P := P) witnessLoss_isBounded
        witnessLoss_isSmooth (witnessDecision_isSmooth id) hℓ_ae hg_ae).continuous_grad
    rw [hf_eq]
    exact (indepFun_prod (((hgrad_cont.norm.pow 2).measurable).comp hf_meas) measurable_id).symm
  have hw_meas : ∀ k, Measurable[ℱ k]
      (alg1Iterate witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk k) := by
    intro k; induction k with
    | zero => rw [alg1Iterate_zero]; exact measurable_const
    | succ k ih =>
      have hwk := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hgk : Measurable[ℱ (k + 1)]
          (alg1Grad witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk k) := by
        rw [show alg1Grad witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk k =
            (Function.uncurry (fun w (p : E2 × E2) ↦
              compGrad witnessGradLoss (witnessDecision id) (witnessDm id) w p.1 p.2)) ∘
              fun p ↦ (alg1Iterate witnessGradLoss (witnessDecision id) (witnessDm id)
                η w₀ Xk Yk k p, (Xk k p, Yk k p)) from funext fun _ ↦ alg1Grad_apply ..]
        exact (continuous_witnessCompGrad continuous_id).measurable.comp
          (hwk.prodMk ((hXk_meas k).prodMk (hYk_meas k)))
      rw [show alg1Iterate witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk (k + 1) =
          fun p ↦ alg1Iterate witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk k p -
            η k • alg1Grad witnessGradLoss (witnessDecision id) (witnessDm id) η w₀ Xk Yk k p from
          funext fun _ ↦ alg1Iterate_succ ..]
      exact hwk.sub (hgk.const_smul (η k))
  have hℓ_nc : witnessLoss 0 witnessVec0 ≠ witnessLoss 0 0 := by
    simp only [witnessLoss, Fin.sum_univ_two, witnessVec0, WithLp.ofLp_zero, Pi.zero_apply,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.cos_zero,
      sub_self, add_zero]
    have hlt : Real.cos 1 < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one
    linarith
  have hm_nc : witnessDecision id witnessVec0 0 ≠ witnessDecision id 0 0 := fun h ↦ by
    have h0 := congrArg (fun v : E2 ↦ v.ofLp 0) h
    simp only [witnessDecision, id_eq, witnessVec0, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      Pi.zero_apply, Matrix.cons_val_zero, add_zero, Real.sin_zero] at h0
    linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])]
  exact ⟨Ω₀ × Fin 2, inferInstance, P, inferInstance, ℱ, X, Y, witnessLoss, witnessGradLoss,
    witnessDecision id, witnessDm id, w₀, Xk, Yk, Prod.snd,
    ⟨witnessVec0, 0, hℓ_nc⟩, ⟨witnessVec0, 0, hm_nc⟩,
    witnessLoss_isBounded, witnessLoss_isSmooth, witnessDecision_isSmooth id,
    fun k ↦ thm_equivalence_algo_1_part_i hX hY witnessLoss_isBounded witnessLoss_isSmooth
      (witnessDecision_isSmooth id) continuous_witnessLoss.stronglyMeasurable
      (fun w ↦ (continuous_witnessDecision continuous_id w).measurable)
      (continuous_witnessCompGrad continuous_id).stronglyMeasurable
      ((hXk_meas k).mono (ℱ.le (k + 1)) le_rfl) ((hYk_meas k).mono (ℱ.le (k + 1)) le_rfl)
      (hXY_law k) (ℱ.le k) (hw_meas k) (hindep_k k),
    thm_equivalence_algo_1_part_ii_rate (P := P) (ℱ := ℱ) (K := 2) (c := 1)
      hX hY witnessLoss_isBounded witnessLoss_isSmooth (witnessDecision_isSmooth id)
      continuous_witnessLoss.stronglyMeasurable
      (fun w ↦ (continuous_witnessDecision continuous_id w).measurable)
      (continuous_witnessCompGrad continuous_id).stronglyMeasurable
      stronglyMeasurable_const (memLp_const _) hXk_meas hYk_meas hindep_k hXY_law
      (by norm_num) one_pos measurable_snd hR_law hind_R⟩

private def witnessAvg2 (x : Fin 2 → E2) : E2 :=
  ((2 : ℝ)⁻¹) • (x 0 + x 1)

private lemma continuous_witnessAvg2 : Continuous witnessAvg2 := by
  have heval : ∀ n : Fin 2, Continuous (fun x : Fin 2 → E2 ↦ x n) := fun n ↦ continuous_apply n
  exact ((heval 0).add (heval 1)).const_smul ((2 : ℝ)⁻¹)

private lemma continuous_witnessErmGrad :
    Continuous (Function.uncurry
      (ermCompGrad witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2))) := by
  have heval : ∀ n : Fin 2, Continuous (fun x : Fin 2 → E2 ↦ x n) := fun n ↦ continuous_apply n
  have heq : Function.uncurry
      (ermCompGrad witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2)) =
      fun q : E2 × (Fin 2 → E2) ↦ ((2 : ℝ)⁻¹) •
        (compGrad witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2)
            q.1 q.2 (q.2 0) +
          compGrad witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2)
            q.1 q.2 (q.2 1)) := funext fun q ↦ by
    rw [Function.uncurry_apply_pair, ermCompGrad_apply, Fin.sum_univ_two]; norm_num
  rw [heq]
  have ht : ∀ n : Fin 2, Continuous (fun q : E2 × (Fin 2 → E2) ↦
      compGrad witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2)
        q.1 q.2 (q.2 n)) := fun n ↦
    (continuous_witnessCompGrad continuous_witnessAvg2).comp
      (continuous_fst.prodMk (continuous_snd.prodMk ((heval n).comp continuous_snd)))
  exact ((ht 0).add (ht 1)).const_smul ((2 : ℝ)⁻¹)

private lemma measurable_witnessErmLoss (w : E2) :
    Measurable (fun x : Fin 2 → E2 ↦ ermLoss witnessLoss x (witnessDecision witnessAvg2 w x)) := by
  have heq : (fun x : Fin 2 → E2 ↦ ermLoss witnessLoss x (witnessDecision witnessAvg2 w x)) =
      fun x ↦ ((2 : ℝ)⁻¹) * (witnessLoss (x 0) (witnessDecision witnessAvg2 w x) +
        witnessLoss (x 1) (witnessDecision witnessAvg2 w x)) := funext fun x ↦ by
    rw [ermLoss_apply, Fin.sum_univ_two]; norm_num
  have heval : ∀ n : Fin 2, Continuous (fun x : Fin 2 → E2 ↦ x n) := fun n ↦ continuous_apply n
  have hdec : Continuous (witnessDecision witnessAvg2 w) :=
    continuous_witnessDecision continuous_witnessAvg2 w
  have ht : ∀ n : Fin 2, Continuous (fun x : Fin 2 → E2 ↦
      witnessLoss (x n) (witnessDecision witnessAvg2 w x)) := fun n ↦ by
    change Continuous ((Function.uncurry witnessLoss) ∘
      fun x : Fin 2 → E2 ↦ (x n, witnessDecision witnessAvg2 w x))
    exact continuous_witnessLoss.comp ((heval n).prodMk hdec)
  rw [heq]
  exact (continuous_const.mul ((ht 0).add (ht 1))).measurable

private lemma witnessErm_isMinOn (x : Fin 2 → E2)
    (hx : ∀ j : Fin 2, x j = witnessVec0 ∨ x j = witnessVec1) :
    IsMinOn (ermLoss witnessLoss x) Set.univ (witnessAvg2 x) := by
  intro a _
  simp only [ermLoss_apply, witnessLoss, Fin.sum_univ_two, witnessAvg2]
  have hcoord_min : ∀ i : Fin 2,
      (1 - Real.cos (((2 : ℝ)⁻¹ • (x 0 + x 1)).ofLp i - (x 0).ofLp i)) +
        (1 - Real.cos (((2 : ℝ)⁻¹ • (x 0 + x 1)).ofLp i - (x 1).ofLp i)) ≤
      (1 - Real.cos (a.ofLp i - (x 0).ofLp i)) +
        (1 - Real.cos (a.ofLp i - (x 1).ofLp i)) := fun i ↦ by
    let u : ℝ := (x 0).ofLp i
    let v : ℝ := (x 1).ofLp i
    have huv_diff : |u - v| ≤ 1 := by
      have hu : u = 0 ∨ u = 1 := by
        rcases hx 0 with h0 | h0 <;> simp only [u, h0] <;> fin_cases i <;>
          simp [witnessVec0, witnessVec1]
      have hv : v = 0 ∨ v = 1 := by
        rcases hx 1 with h1 | h1 <;> simp only [v, h1] <;> fin_cases i <;>
          simp [witnessVec0, witnessVec1]
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> norm_num
    have hcos_pos : 0 ≤ Real.cos ((u - v) / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp huv_diff).1, Real.two_le_pi],
        by linarith [(abs_le.mp huv_diff).2, Real.two_le_pi]⟩
    have hmid : ((2 : ℝ)⁻¹ • (x 0 + x 1)).ofLp i = (u + v) / 2 := by
      simp [u, v]; ring
    rw [hmid]
    change (1 - Real.cos ((u + v) / 2 - u)) + (1 - Real.cos ((u + v) / 2 - v)) ≤
      (1 - Real.cos (a.ofLp i - u)) + (1 - Real.cos (a.ofLp i - v))
    have hlhs : Real.cos ((u + v) / 2 - u) + Real.cos ((u + v) / 2 - v) =
        2 * Real.cos ((u - v) / 2) := by
      rw [show (u + v) / 2 - u = -((u - v) / 2) by ring,
        show (u + v) / 2 - v = (u - v) / 2 by ring, Real.cos_neg]; ring
    have hrhs : Real.cos (a.ofLp i - u) + Real.cos (a.ofLp i - v) =
        2 * Real.cos (a.ofLp i - (u + v) / 2) * Real.cos ((u - v) / 2) := by
      rw [show a.ofLp i - u = (a.ofLp i - (u + v) / 2) - (u - v) / 2 by ring,
        show a.ofLp i - v = (a.ofLp i - (u + v) / 2) + (u - v) / 2 by ring,
        Real.cos_sub, Real.cos_add]; ring
    nlinarith [Real.cos_le_one (a.ofLp i - (u + v) / 2)]
  have h01 := add_le_add (hcoord_min 0) (hcoord_min 1)
  have hhalf : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [Set.mem_ofPred_eq]
  nlinarith

/-- Joint non-degenerate two-dimensional intended-domain witness for the ERM equivalence and
SGD convergence theorems: on `W = 𝒜 = 𝒴 = EuclideanSpace ℝ (Fin 2)` with `N = 2` samples per
observation and horizon `K = 2`, the empirical sample-mean selector `mStar` jointly satisfies
both sides of `lemma_erm_equivalence`, while the ERM SGD recursion satisfies
`thm_equivalence_algo_2_part_ii_rate`. -/
theorem witness_thm_equivalence_algo_2_fin2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (m : EuclideanSpace ℝ (Fin 2) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2))
      (Dm : EuclideanSpace ℝ (Fin 2) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (mStar : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
      (w₀ : Ω → EuclideanSpace ℝ (Fin 2))
      (Xk : ℕ → Ω → Fin 2 → EuclideanSpace ℝ (Fin 2)) (R : Ω → Fin 2),
      IsBoundedLoss ℓ 4 ∧ IsSmoothLoss ℓ gradℓ 2 1 ∧ IsSmoothDecisionMap m Dm 1 1 ∧
      Measurable mStar ∧
      ((∀ f : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2), Measurable f →
          ermStaticExpectedLoss P X ℓ mStar ≤ ermStaticExpectedLoss P X ℓ f) ∧
        (∀ᵐ ω ∂P, IsMinOn (ermLoss ℓ (X ω)) Set.univ (mStar (X ω)))) ∧
      ∫ ω, ‖gradient (ermParametricExpectedLoss P X ℓ m)
          (alg2Iterate gradℓ m Dm (fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
            ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ≤
        (3 * (2 * (4 : ℝ) / 1 + 1 * smoothCompLip 2 1 1 1 * (1 * 2) ^ 2 +
          2 * (1 : ℝ) ^ 2 * smoothCompLip 2 1 1 1 ^ 2 * (1 * 2) ^ 2)) / Real.sqrt 2 := by
  let μY : Measure E2 := twoPointProbMeasure witnessVec0 witnessVec1
  have : IsProbabilityMeasure μY := isProbabilityMeasure_twoPointProbMeasure _ _
  let μ₁ : Measure (Fin 2 → E2) := Measure.pi fun _ : Fin 2 ↦ μY
  let η : ℕ → ℝ := fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)
  have hη : ∀ k < 2, 0 < η k := fun k _ ↦
    div_pos one_pos (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))
  obtain ⟨Ω₀, _, P₀, _, ξ, ℱ, hξ_meas, hlaw, hXk_meas, hindep_k, hR_law⟩ :=
    exists_iid_prod_invStep μ₁
  let P : Measure (Ω₀ × Fin 2) := P₀.prod (invStepWeightedMeasure η 2 (by norm_num) hη)
  let X : Ω₀ × Fin 2 → Fin 2 → E2 := fun p ↦ ξ 0 p.1
  let Xk : ℕ → Ω₀ × Fin 2 → Fin 2 → E2 := fun k p ↦ ξ (k + 1) p.1
  let w₀ : Ω₀ × Fin 2 → E2 := fun _ ↦ 0
  have hX : Measurable X := (hξ_meas 0).comp measurable_fst
  have hXk_law : ∀ k, P.map (Xk k) = P.map X := fun k ↦ (hlaw (k + 1)).trans (hlaw 0).symm
  have hiter_fst : ∀ n : ℕ, ∃ f : Ω₀ → E2, Measurable f ∧
      alg2Iterate witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2) η w₀ Xk n =
        fun p ↦ f p.1 := by
    intro n; induction n with
    | zero => exact ⟨fun _ ↦ 0, measurable_const, alg2Iterate_zero ..⟩
    | succ n ih =>
      obtain ⟨f, hf_meas, hf_eq⟩ := ih
      have hterm : Measurable (fun ω₀ ↦ η n • ermCompGrad witnessGradLoss
          (witnessDecision witnessAvg2) (witnessDm witnessAvg2) (f ω₀) (ξ (n + 1) ω₀)) :=
        (continuous_witnessErmGrad.measurable.comp
          (hf_meas.prodMk (hξ_meas (n + 1)))).const_smul (η n)
      refine ⟨fun ω₀ ↦ f ω₀ - η n • ermCompGrad witnessGradLoss (witnessDecision witnessAvg2)
          (witnessDm witnessAvg2) (f ω₀) (ξ (n + 1) ω₀), hf_meas.sub hterm, ?_⟩
      ext ⟨ω₀, r⟩; rw [alg2Iterate_succ, alg2Grad_apply, hf_eq]
  have hind_R : ∀ k : Fin 2, IndepFun (Prod.snd : Ω₀ × Fin 2 → Fin 2)
      (fun p ↦ ‖gradient (ermParametricExpectedLoss P X witnessLoss (witnessDecision witnessAvg2))
        (alg2Iterate witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2) η w₀ Xk
          ((k : ℕ) + 1) p)‖ ^ 2) P := fun k ↦ by
    obtain ⟨f, hf_meas, hf_eq⟩ := hiter_fst ((k : ℕ) + 1)
    have hg_ae : ∀ w, StronglyMeasurable (fun x : Fin 2 → E2 ↦
        ermCompGrad witnessGradLoss (witnessDecision witnessAvg2) (witnessDm witnessAvg2) w x) :=
      fun w ↦ (continuous_witnessErmGrad.comp
        (continuous_const.prodMk continuous_id)).stronglyMeasurable
    have hgrad_cont : Continuous (gradient (ermParametricExpectedLoss P X witnessLoss
        (witnessDecision witnessAvg2))) := by
      have hgeq : gradient
          (ermParametricExpectedLoss P X witnessLoss (witnessDecision witnessAvg2)) =
          fun w ↦ ∫ p, ermCompGrad witnessGradLoss (witnessDecision witnessAvg2)
            (witnessDm witnessAvg2) w (X p) ∂P :=
        funext fun w ↦ gradient_ermParametricExpectedLoss_eq (by norm_num) witnessLoss_isBounded
          witnessLoss_isSmooth (witnessDecision_isSmooth witnessAvg2) hX
          measurable_witnessErmLoss w (hg_ae w)
      rw [hgeq]
      exact (hasLipschitzGrad_ermParametricExpectedLoss (P := P) (X := X) (N := 2) (by norm_num)
        witnessLoss_isBounded witnessLoss_isSmooth (witnessDecision_isSmooth witnessAvg2) hX
        measurable_witnessErmLoss hg_ae).continuous_grad
    rw [hf_eq]
    exact (indepFun_prod (((hgrad_cont.norm.pow 2).measurable).comp hf_meas) measurable_id).symm
  have hmin_ae : ∀ᵐ p ∂P, IsMinOn (ermLoss witnessLoss (X p)) Set.univ (witnessAvg2 (X p)) := by
    have hμY_ae : ∀ᵐ v ∂μY, v = witnessVec0 ∨ v = witnessVec1 := by
      rw [ae_iff]
      have h0 : witnessVec0 ∉ {v : E2 | ¬ (v = witnessVec0 ∨ v = witnessVec1)} := by simp
      have h1 : witnessVec1 ∉ {v : E2 | ¬ (v = witnessVec0 ∨ v = witnessVec1)} := by simp
      have hms : MeasurableSet {v : E2 | ¬ (v = witnessVec0 ∨ v = witnessVec1)} :=
        ((measurableSet_singleton witnessVec0).union (measurableSet_singleton witnessVec1)).compl
      change ((1 / 2 : ℝ≥0∞) • Measure.dirac witnessVec0 +
          (1 / 2 : ℝ≥0∞) • Measure.dirac witnessVec1)
          {v : E2 | ¬ (v = witnessVec0 ∨ v = witnessVec1)} = 0
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hms,
        Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
      simp
    have hX_supp : ∀ᵐ p ∂P, ∀ j : Fin 2, X p j = witnessVec0 ∨ X p j = witnessVec1 :=
      ae_all_iff.mpr fun j ↦ ((measurePreserving_eval (fun _ : Fin 2 ↦ μY) j).comp
        ⟨hX, hlaw 0⟩).quasiMeasurePreserving.ae hμY_ae
    filter_upwards [hX_supp] with p hp
    exact witnessErm_isMinOn (X p) hp
  have hstatic_opt : ∀ f : (Fin 2 → E2) → E2, Measurable f →
      ermStaticExpectedLoss P X witnessLoss witnessAvg2 ≤
        ermStaticExpectedLoss P X witnessLoss f := by
    have heqv := lemma_erm_equivalence (P := P) (X := X) (𝒜₀ := Set.univ) (ℓ := witnessLoss)
      (B_ℓ := 4) (mStar := witnessAvg2) (by norm_num) hX
      (fun a _ ↦ (continuous_witnessLoss.comp (continuous_id.prodMk continuous_const)).measurable)
      (fun y ↦ (continuous_witnessLoss.comp (continuous_const.prodMk continuous_id)).continuousOn)
      witnessLoss_isBounded continuous_witnessAvg2.measurable (fun _ ↦ Set.mem_univ _)
    exact fun f hf ↦ (heqv.mpr hmin_ae) f hf (fun _ ↦ Set.mem_univ _)
  exact ⟨Ω₀ × Fin 2, inferInstance, P, inferInstance, X, witnessLoss, witnessGradLoss,
    witnessDecision witnessAvg2, witnessDm witnessAvg2, witnessAvg2, w₀, Xk, Prod.snd,
    witnessLoss_isBounded, witnessLoss_isSmooth, witnessDecision_isSmooth witnessAvg2,
    continuous_witnessAvg2.measurable, ⟨hstatic_opt, hmin_ae⟩,
    thm_equivalence_algo_2_part_ii_rate (P := P) (ℱ := ℱ) (K := 2) (c := 1)
      (by norm_num) (by norm_num) one_pos witnessLoss_isBounded witnessLoss_isSmooth
      (witnessDecision_isSmooth witnessAvg2) hX measurable_witnessErmLoss
      continuous_witnessErmGrad.stronglyMeasurable
      stronglyMeasurable_const (memLp_const _) hXk_meas hindep_k hXk_law
      measurable_snd hR_law hind_R⟩

end IntendedDomainWitnesses

end Papers.arxiv_2306_04174

end
end
