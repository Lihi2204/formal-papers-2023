module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luai Al-Labadi, Ayman Alzaatreh, Michael
   Evans, "How to Measure Evidence and Its Strength: Bayes Factors or Relative Belief Ratios?",
   arXiv:2301.08994, https://arxiv.org/abs/2301.08994v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2301_08994.Robustness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Geometric Contamination Robustness for Relative Belief Ratios and Bayes Factors

This module formalizes the geometric prior-contamination analysis for relative belief ratios and
discrete Bayes factors under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_08994.geomContamRatio`,
  `Papers.arxiv_2301_08994.geomContamNormalizer`,
  `Papers.arxiv_2301_08994.geomContamPriorDensity`,
  `Papers.arxiv_2301_08994.geomContamPredictive`,
  `Papers.arxiv_2301_08994.geomContamRB`,
  `Papers.arxiv_2301_08994.geomContamBF`: likelihood ratio $r = q/\pi$, normalizing constant
  $E_\pi(r^\varepsilon)$, geometrically contaminated prior density $\pi_\varepsilon$, prior
  predictive density $m_{\varepsilon,T}$, perturbed relative belief ratio $RB_\varepsilon$, and
  perturbed discrete Bayes factor $BF_\varepsilon$.
- `Papers.arxiv_2301_08994.hasDerivAt_geomContamNormalizer_zero`,
  `Papers.arxiv_2301_08994.hasDerivAt_geomContamPriorDensity_zero`,
  `Papers.arxiv_2301_08994.hasDerivAt_geomContamPredictive_zero`,
  `Papers.arxiv_2301_08994.hasDerivAt_log_geomContamPredictive_zero`: parametric differentiation
  under the integral sign at $\varepsilon = 0$ via dominated convergence.
- `Papers.arxiv_2301_08994.hasDerivAt_geomContamRB_zero`,
  `Papers.arxiv_2301_08994.hasDerivAt_log_geomContamRB_zero`,
  `Papers.arxiv_2301_08994.deriv_log_geomContamRB_zero`,
  `Papers.arxiv_2301_08994.deriv_log_geomContamRB_zero_indep`,
  `Papers.arxiv_2301_08994.integral_predictive_mul_deriv_log_geomContamRB_zero`: logarithmic
  derivative at $\varepsilon = 0$ of the relative belief ratio under geometric contamination,
  its parameter independence, and vanishing prior-predictive expectation.
- `Papers.arxiv_2301_08994.hasDerivAt_log_geomContamBF_zero`,
  `Papers.arxiv_2301_08994.deriv_log_geomContamBF_zero`,
  `Papers.arxiv_2301_08994.deriv_log_geomContamBF_zero_of_half`,
  `Papers.arxiv_2301_08994.abs_deriv_log_geomContamRB_lt_first_term_of_half`,
  `Papers.arxiv_2301_08994.geomContamBF_sign_erratum_counterexample`: logarithmic derivative at
  $\varepsilon = 0$ of the discrete Bayes factor under geometric contamination, equal-prior-odds
  specialization, leading-term sensitivity comparison, and counterexample to the printed sign on
  the first term.

## Source correspondence

- Geometric contamination definitions and predictive factorization (`main.tex`, Section 2.5.2):
  `geomContamRatio`, `geomContamNormalizer`, `geomContamPriorDensity`, `geomContamPredictive`,
  `geomContamPredictive_eq_mul_div`, `geomContamRB`, `geomContamBF`,
  `hasDerivAt_geomContamNormalizer_zero`, `hasDerivAt_geomContamPriorDensity_zero`,
  `hasDerivAt_geomContamPredictive_zero`, `hasDerivAt_log_geomContamPredictive_zero`.
- Proposition 8 (`main.tex`, Section 2.5.2): `hasDerivAt_geomContamRB_zero`,
  `hasDerivAt_log_geomContamRB_zero`, `deriv_log_geomContamRB_zero`,
  `deriv_log_geomContamRB_zero_indep`, `integral_predictive_mul_deriv_log_geomContamRB_zero`.
- Proposition 9 and Corollary 2 (`main.tex`, Section 2.5.2 and Appendix):
  `hasDerivAt_log_geomContamBF_zero`, `deriv_log_geomContamBF_zero`,
  `deriv_log_geomContamBF_zero_of_half`, `abs_deriv_log_geomContamRB_lt_first_term_of_half`,
  `geomContamBF_sign_erratum_counterexample`.

## Formalization Notes

1. **Proposition 9 and Corollary 2 (`main.tex`, Section 2.5.2 and Appendix)**: In the Appendix
   derivation of Proposition 9, the logarithmic derivative
   $\partial \log RB_\varepsilon(\theta \mid x) / \partial \varepsilon|_{\varepsilon=0}
   = E_\pi(\log r) - E_{\pi(\cdot \mid x)}(\log r)$ is substituted with reversed difference
   $E_{\pi(\cdot \mid x)}(\log r) - E_\pi(\log r)$, introducing a spurious minus sign in front
   of $\partial \log RB_\varepsilon(\theta \mid x) / \partial \varepsilon|_{\varepsilon=0}$ in
   both Proposition 9 and Corollary 2. The true identities have a plus sign on the first term,
   matching the general smooth-perturbation formula `hasDerivAt_log_perturbedBF_zero` and
   Corollary 1. The theorem `geomContamBF_sign_erratum_counterexample` constructs an explicit
   probability model on $\Theta = \mathrm{Fin}\,3$ and $\mathcal{T} = \mathrm{Bool}$ with
   $\pi(0) = q(0) = 1/2$ and $BF(0 \mid \mathrm{true}) = 1$ where the true logarithmic
   derivative equals $-\log 3 / 4$ whereas the printed minus-sign formula evaluates to
   $+\log 3 / 4$.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2301_08994

/-! ### Geometrically Contaminated Prior and Predictive Densities -/

section GeomContamPrior

variable {Θ : Type*}

/-- Contaminating-to-baseline density ratio $r(\theta) = q(\theta) / \pi(\theta)$. -/
noncomputable def geomContamRatio (π q : Θ → ℝ) (θ : Θ) : ℝ :=
  q θ / π θ

theorem geomContamRatio_def (π q : Θ → ℝ) :
    geomContamRatio π q = fun θ ↦ q θ / π θ := by
  rfl

@[grind =]
theorem geomContamRatio_apply (π q : Θ → ℝ) (θ : Θ) :
    geomContamRatio π q θ = q θ / π θ := by
  rfl

/-- Positivity of $r(\theta) = q(\theta) / \pi(\theta)$ when $\pi(\theta) > 0$ and
$q(\theta) > 0$. -/
theorem geomContamRatio_pos {π q : Θ → ℝ} {θ : Θ} (hπ : 0 < π θ) (hq : 0 < q θ) :
    0 < geomContamRatio π q θ :=
  div_pos hq hπ

/-- Nonnegativity of $r(\theta) = q(\theta) / \pi(\theta)$ when $\pi(\theta) \ge 0$ and
$q(\theta) \ge 0$. -/
theorem geomContamRatio_nonneg {π q : Θ → ℝ} {θ : Θ} (hπ : 0 ≤ π θ) (hq : 0 ≤ q θ) :
    0 ≤ geomContamRatio π q θ :=
  div_nonneg hq hπ

/-- Pointwise equivalence $r(\theta)^\varepsilon \pi(\theta) = \pi(\theta)^{1-\varepsilon}
q(\theta)^\varepsilon$ whenever $\pi(\theta) > 0$ and $q(\theta) \ge 0$. -/
theorem geomContamRatio_rpow_mul_prior {π q : Θ → ℝ} {ε : ℝ} {θ : Θ}
    (hπ : 0 < π θ) (hq : 0 ≤ q θ) :
    geomContamRatio π q θ ^ ε * π θ = π θ ^ (1 - ε) * q θ ^ ε := by
  rw [geomContamRatio_apply, Real.div_rpow hq hπ.le, Real.rpow_sub hπ 1 ε, Real.rpow_one]
  ring

end GeomContamPrior

section GeomContamMeasure

variable {Θ 𝒯 : Type*} [MeasurableSpace Θ]

/-- Normalizing constant $E_\pi(r^\varepsilon) = \int_\Theta r(\theta)^\varepsilon \,
\pi(\theta)\,d\upsilon(\theta)$ for geometric contamination of the prior. -/
noncomputable def geomContamNormalizer (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ) : ℝ :=
  ∫ θ, geomContamRatio π q θ ^ ε * π θ ∂υ

theorem geomContamNormalizer_def (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ) :
    geomContamNormalizer υ π q ε = ∫ θ, geomContamRatio π q θ ^ ε * π θ ∂υ := by
  rfl

@[grind =]
theorem geomContamNormalizer_apply (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ) :
    geomContamNormalizer υ π q ε = ∫ θ, geomContamRatio π q θ ^ ε * π θ ∂υ := by
  rfl

@[simp]
theorem geomContamNormalizer_zero (υ : Measure Θ) (π q : Θ → ℝ) :
    geomContamNormalizer υ π q 0 = ∫ θ, π θ ∂υ := by
  simp [geomContamNormalizer]

/-- When $\int_\Theta \pi(\theta)\,d\upsilon(\theta) = 1$, the normalizing constant at
$\varepsilon = 0$ equals $1$. -/
theorem geomContamNormalizer_zero_of_integral_one (υ : Measure Θ) {π : Θ → ℝ} (q : Θ → ℝ)
    (hπ_one : ∫ θ, π θ ∂υ = 1) :
    geomContamNormalizer υ π q 0 = 1 := by
  rw [geomContamNormalizer_zero, hπ_one]

/-- Integral representation $E_\pi(r^\varepsilon) = \int_\Theta \pi(\theta)^{1-\varepsilon}
q(\theta)^\varepsilon\,d\upsilon(\theta)$ when $\pi > 0$ and $q \ge 0$ everywhere. -/
theorem geomContamNormalizer_eq_rpow (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ)
    (hπ : ∀ θ, 0 < π θ) (hq : ∀ θ, 0 ≤ q θ) :
    geomContamNormalizer υ π q ε = ∫ θ, π θ ^ (1 - ε) * q θ ^ ε ∂υ := by
  rw [geomContamNormalizer_apply]
  congr 1 with θ
  exact geomContamRatio_rpow_mul_prior (hπ θ) (hq θ)

/-- Geometrically contaminated prior density
$\pi_\varepsilon(\theta) = \frac{r(\theta)^\varepsilon \pi(\theta)}{E_\pi(r^\varepsilon)}$. -/
noncomputable def geomContamPriorDensity (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ) (θ : Θ) : ℝ :=
  geomContamRatio π q θ ^ ε * π θ / geomContamNormalizer υ π q ε

theorem geomContamPriorDensity_def (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ) :
    geomContamPriorDensity υ π q ε =
      fun θ ↦ geomContamRatio π q θ ^ ε * π θ / geomContamNormalizer υ π q ε := by
  rfl

@[grind =]
theorem geomContamPriorDensity_apply (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ) (θ : Θ) :
    geomContamPriorDensity υ π q ε θ =
      geomContamRatio π q θ ^ ε * π θ / geomContamNormalizer υ π q ε := by
  rfl

/-- Representation $\pi_\varepsilon(\theta) = \frac{\pi(\theta)^{1-\varepsilon}
q(\theta)^\varepsilon}{\int_\Theta \pi(\vartheta)^{1-\varepsilon} q(\vartheta)^\varepsilon
\,d\upsilon(\vartheta)}$ when $\pi > 0$ and $q \ge 0$ everywhere. -/
theorem geomContamPriorDensity_eq_rpow (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ) (θ : Θ)
    (hπ : ∀ ϑ, 0 < π ϑ) (hq : ∀ ϑ, 0 ≤ q ϑ) :
    geomContamPriorDensity υ π q ε θ =
      (π θ ^ (1 - ε) * q θ ^ ε) / ∫ ϑ, π ϑ ^ (1 - ε) * q ϑ ^ ε ∂υ := by
  rw [geomContamPriorDensity_apply, geomContamRatio_rpow_mul_prior (hπ θ) (hq θ),
    geomContamNormalizer_eq_rpow υ π q ε hπ hq]

@[simp]
theorem geomContamPriorDensity_zero (υ : Measure Θ) {π : Θ → ℝ} (q : Θ → ℝ) (θ : Θ)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1) :
    geomContamPriorDensity υ π q 0 θ = π θ := by
  simp [geomContamPriorDensity, hπ_one]

/-- Nonnegativity of the geometrically contaminated prior density when $\pi(\theta) \ge 0$,
$q(\theta) \ge 0$, and $E_\pi(r^\varepsilon) > 0$. -/
theorem geomContamPriorDensity_nonneg (υ : Measure Θ) {π q : Θ → ℝ} {ε : ℝ} {θ : Θ}
    (hπ : 0 ≤ π θ) (hq : 0 ≤ q θ) (hZ : 0 < geomContamNormalizer υ π q ε) :
    0 ≤ geomContamPriorDensity υ π q ε θ := by
  rw [geomContamPriorDensity_apply]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (geomContamRatio_nonneg hπ hq) ε) hπ) hZ.le

/-- Normalization of the geometrically contaminated prior density whenever
$E_\pi(r^\varepsilon) \ne 0$. -/
theorem integral_geomContamPriorDensity (υ : Measure Θ) (π q : Θ → ℝ) (ε : ℝ)
    (hZ : geomContamNormalizer υ π q ε ≠ 0) :
    ∫ θ, geomContamPriorDensity υ π q ε θ ∂υ = 1 := by
  simp only [geomContamPriorDensity_apply]
  rw [integral_div, ← geomContamNormalizer_apply, div_self hZ]

/-- Prior predictive density $m_{\varepsilon,T}(t) = \int_\Theta f_{\theta,T}(t)\,
\pi_\varepsilon(\theta)\,d\upsilon(\theta)$ under geometric contamination of the prior. -/
noncomputable def geomContamPredictive (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (ε : ℝ) (t : 𝒯) : ℝ :=
  ∫ θ, f_T θ t * geomContamPriorDensity υ π q ε θ ∂υ

theorem geomContamPredictive_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (ε : ℝ) :
    geomContamPredictive υ f_T π q ε =
      fun t ↦ ∫ θ, f_T θ t * geomContamPriorDensity υ π q ε θ ∂υ := by
  rfl

@[grind =]
theorem geomContamPredictive_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (ε : ℝ) (t : 𝒯) :
    geomContamPredictive υ f_T π q ε t =
      ∫ θ, f_T θ t * geomContamPriorDensity υ π q ε θ ∂υ := by
  rfl

@[simp]
theorem geomContamPredictive_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) {π : Θ → ℝ} (q : Θ → ℝ)
    (t : 𝒯) (hπ_one : ∫ ϑ, π ϑ ∂υ = 1) :
    geomContamPredictive υ f_T π q 0 t = statPriorPredictive υ f_T π t := by
  simp only [geomContamPredictive_apply, statPriorPredictive_apply, geomContamPriorDensity_zero,
    hπ_one]

/-- Ratio expression $m_{\varepsilon,T}(t) = \frac{\int_\Theta f_{\theta,T}(t)\,
r(\theta)^\varepsilon \pi(\theta)\,d\upsilon(\theta)}{E_\pi(r^\varepsilon)}$. -/
theorem geomContamPredictive_eq_div_normalizer (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ)
    (π q : Θ → ℝ) (ε : ℝ) (t : 𝒯) :
    geomContamPredictive υ f_T π q ε t =
      (∫ θ, f_T θ t * (geomContamRatio π q θ ^ ε * π θ) ∂υ) /
        geomContamNormalizer υ π q ε := by
  have h_eq : (fun θ ↦ f_T θ t * geomContamPriorDensity υ π q ε θ) =
      fun θ ↦ (f_T θ t * (geomContamRatio π q θ ^ ε * π θ)) / geomContamNormalizer υ π q ε := by
    ext θ
    simp only [geomContamPriorDensity_apply]
    ring
  rw [geomContamPredictive_apply, h_eq, integral_div]

/-- Posterior expectation factorization
$m_{\varepsilon,T}(t) = m_T(t)\,\frac{E_{\pi(\cdot \mid t)}(r^\varepsilon)}{E_\pi(r^\varepsilon)}$
whenever $m_T(t) \ne 0$. -/
theorem geomContamPredictive_eq_mul_div (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (ε : ℝ) (t : 𝒯) (hm : statPriorPredictive υ f_T π t ≠ 0) :
    geomContamPredictive υ f_T π q ε t =
      statPriorPredictive υ f_T π t *
        (∫ θ, geomContamRatio π q θ ^ ε * statPosteriorDensity υ f_T π θ t ∂υ) /
        geomContamNormalizer υ π q ε := by
  have h_post : (∫ θ, geomContamRatio π q θ ^ ε * statPosteriorDensity υ f_T π θ t ∂υ) =
      (∫ θ, f_T θ t * (geomContamRatio π q θ ^ ε * π θ) ∂υ) / statPriorPredictive υ f_T π t := by
    have h_eq : (fun θ ↦ geomContamRatio π q θ ^ ε * statPosteriorDensity υ f_T π θ t) =
        fun θ ↦ (f_T θ t * (geomContamRatio π q θ ^ ε * π θ)) /
          statPriorPredictive υ f_T π t := by
      ext θ
      simp only [statPosteriorDensity_apply]
      ring
    rw [h_eq, integral_div]
  rw [geomContamPredictive_eq_div_normalizer, h_post, mul_div_cancel₀ _ hm]

/-- Perturbed relative belief ratio $RB_\varepsilon(\theta \mid t) =
f_{\theta,T}(t) / m_{\varepsilon,T}(t)$ under geometric contamination of the prior. -/
noncomputable def geomContamRB (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (ε : ℝ) (θ : Θ) (t : 𝒯) : ℝ :=
  f_T θ t / geomContamPredictive υ f_T π q ε t

theorem geomContamRB_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (ε : ℝ) :
    geomContamRB υ f_T π q ε =
      fun θ t ↦ f_T θ t / geomContamPredictive υ f_T π q ε t := by
  rfl

@[grind =]
theorem geomContamRB_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (ε : ℝ) (θ : Θ) (t : 𝒯) :
    geomContamRB υ f_T π q ε θ t = f_T θ t / geomContamPredictive υ f_T π q ε t := by
  rfl

@[simp]
theorem geomContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) {π : Θ → ℝ} (q : Θ → ℝ)
    (θ : Θ) (t : 𝒯) (hπ_one : ∫ ϑ, π ϑ ∂υ = 1) :
    geomContamRB υ f_T π q 0 θ t = statRelativeBelief υ f_T π θ t := by
  simp only [geomContamRB_apply, statRelativeBelief_apply, geomContamPredictive_zero, hπ_one]

/-- Perturbed discrete Bayes factor
$BF_\varepsilon(\theta \mid t) =
\frac{(1 - \pi_\varepsilon(\theta))\,RB_\varepsilon(\theta \mid t)}
{1 - \pi_\varepsilon(\theta)\,RB_\varepsilon(\theta \mid t)}$
under geometric contamination of the prior. -/
noncomputable def geomContamBF (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (ε : ℝ) (θ : Θ) (t : 𝒯) : ℝ :=
  (1 - geomContamPriorDensity υ π q ε θ) * geomContamRB υ f_T π q ε θ t /
    (1 - geomContamPriorDensity υ π q ε θ * geomContamRB υ f_T π q ε θ t)

theorem geomContamBF_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (ε : ℝ) :
    geomContamBF υ f_T π q ε =
      fun θ t ↦ (1 - geomContamPriorDensity υ π q ε θ) * geomContamRB υ f_T π q ε θ t /
        (1 - geomContamPriorDensity υ π q ε θ * geomContamRB υ f_T π q ε θ t) := by
  rfl

@[grind =]
theorem geomContamBF_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (ε : ℝ) (θ : Θ) (t : 𝒯) :
    geomContamBF υ f_T π q ε θ t =
      (1 - geomContamPriorDensity υ π q ε θ) * geomContamRB υ f_T π q ε θ t /
        (1 - geomContamPriorDensity υ π q ε θ * geomContamRB υ f_T π q ε θ t) := by
  rfl

@[simp]
theorem geomContamBF_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) {π : Θ → ℝ} (q : Θ → ℝ)
    (θ : Θ) (t : 𝒯) (hπ_one : ∫ ϑ, π ϑ ∂υ = 1) :
    geomContamBF υ f_T π q 0 θ t = statBayesFactor υ f_T π θ t := by
  simp only [geomContamBF_apply, statBayesFactor_apply, geomContamPriorDensity_zero,
    geomContamRB_zero, hπ_one]

end GeomContamMeasure

/-! ### Parametric Differentiation at $\varepsilon = 0$ -/

section GeomContamDeriv

variable {Θ 𝒯 : Type*} [MeasurableSpace Θ]

private lemma integrable_of_integral_eq_one_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (h : ∫ x, g x ∂μ = 1) : Integrable g μ := by
  by_contra hni
  rw [integral_undef hni] at h
  norm_num at h

private lemma hasDerivAt_integral_weight_mul_rpow_zero (υ : Measure Θ) (w r : Θ → ℝ)
    {δ : ℝ} {bound : Θ → ℝ} (hδ : 0 < δ)
    (hw_int : Integrable w υ)
    (hr_meas : AEMeasurable r υ)
    (hr_pos : ∀ᵐ θ ∂υ, 0 < r θ)
    (hbound_int : Integrable bound υ)
    (hbound : ∀ᵐ θ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖w θ * (r θ ^ ε * Real.log (r θ))‖ ≤ bound θ) :
    Integrable (fun θ ↦ w θ * Real.log (r θ)) υ ∧
      HasDerivAt (fun ε : ℝ ↦ ∫ θ, w θ * r θ ^ ε ∂υ)
        (∫ θ, w θ * Real.log (r θ) ∂υ) (0 : ℝ) := by
  have hs : Metric.ball (0 : ℝ) δ ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
  have hF_meas : ∀ᶠ ε in nhds (0 : ℝ), AEStronglyMeasurable (fun θ ↦ w θ * r θ ^ ε) υ :=
    Filter.Eventually.of_forall fun ε ↦
      hw_int.aestronglyMeasurable.mul (hr_meas.pow_const ε).aestronglyMeasurable
  have hF_int : Integrable (fun θ ↦ w θ * r θ ^ (0 : ℝ)) υ := by
    simpa only [Real.rpow_zero, mul_one] using hw_int
  have hmul_meas : AEStronglyMeasurable (fun θ ↦ w θ * Real.log (r θ)) υ :=
    hw_int.aestronglyMeasurable.mul hr_meas.log.aestronglyMeasurable
  have hF'_meas :
      AEStronglyMeasurable (fun θ ↦ w θ * (r θ ^ (0 : ℝ) * Real.log (r θ))) υ := by
    simpa only [Real.rpow_zero, one_mul] using hmul_meas
  have h_diff : ∀ᵐ θ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun e : ℝ ↦ w θ * r θ ^ e) (w θ * (r θ ^ ε * Real.log (r θ))) ε := by
    filter_upwards [hr_pos] with θ hθ ε _
    have hd : HasDerivAt (fun e : ℝ ↦ r θ ^ e) (r θ ^ ε * Real.log (r θ)) ε := by
      convert (hasDerivAt_id ε).const_rpow hθ using 1
      · rfl
      · change r θ ^ ε * Real.log (r θ) = Real.log (r θ) * 1 * r θ ^ ε
        ring
    exact hd.const_mul (w θ)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int h_diff
  simpa only [Real.rpow_zero, one_mul] using hmain

/-- Derivative at $\varepsilon = 0$ of the geometric contamination normalizing constant:
$\left.\frac{\partial}{\partial \varepsilon} E_\pi(r^\varepsilon)\right|_{\varepsilon=0} =
E_\pi(\log r) = \int_\Theta \log r(\theta)\,\pi(\theta)\,d\upsilon(\theta)$. -/
theorem hasDerivAt_geomContamNormalizer_zero (υ : Measure Θ) (π q : Θ → ℝ)
    {δ : ℝ} {bound : Θ → ℝ} (hδ : 0 < δ)
    (hπ_int : Integrable π υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ θ ∂υ, 0 < geomContamRatio π q θ)
    (hbound_int : Integrable bound υ)
    (hbound : ∀ᵐ θ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖π θ * (geomContamRatio π q θ ^ ε * Real.log (geomContamRatio π q θ))‖ ≤ bound θ) :
    HasDerivAt (fun ε ↦ geomContamNormalizer υ π q ε)
      (∫ θ, Real.log (geomContamRatio π q θ) * π θ ∂υ) 0 := by
  have h_eq : (fun ε ↦ geomContamNormalizer υ π q ε) =
      fun ε ↦ ∫ θ, π θ * geomContamRatio π q θ ^ ε ∂υ := by
    ext ε
    rw [geomContamNormalizer_apply]
    congr 1 with θ
    ring
  have h_int_eq : (∫ θ, Real.log (geomContamRatio π q θ) * π θ ∂υ) =
      ∫ θ, π θ * Real.log (geomContamRatio π q θ) ∂υ := by
    congr 1 with θ
    ring
  rw [h_eq, h_int_eq]
  exact (hasDerivAt_integral_weight_mul_rpow_zero υ π (geomContamRatio π q) hδ hπ_int hr_meas
    hr_pos hbound_int hbound).2

/-- Derivative at $\varepsilon = 0$ of the geometrically contaminated prior density:
$\left.\frac{\partial \pi_\varepsilon(\theta)}{\partial \varepsilon}\right|_{\varepsilon=0} =
(\log r(\theta) - E_\pi(\log r))\,\pi(\theta)$. -/
theorem hasDerivAt_geomContamPriorDensity_zero (υ : Measure Θ) (π q : Θ → ℝ) (θ : Θ)
    {δ : ℝ} {bound : Θ → ℝ} (hδ : 0 < δ)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hr_θ : 0 < geomContamRatio π q θ)
    (hbound_int : Integrable bound υ)
    (hbound : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound ϑ) :
    HasDerivAt (fun ε ↦ geomContamPriorDensity υ π q ε θ)
      ((Real.log (geomContamRatio π q θ) -
        ∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ) * π θ) 0 := by
  have hπ_int : Integrable π υ := integrable_of_integral_eq_one_real hπ_one
  have hnum : HasDerivAt (fun ε : ℝ ↦ geomContamRatio π q θ ^ ε * π θ)
      (Real.log (geomContamRatio π q θ) * π θ) (0 : ℝ) := by
    have hd : HasDerivAt (fun ε : ℝ ↦ geomContamRatio π q θ ^ ε)
        (Real.log (geomContamRatio π q θ)) (0 : ℝ) := by
      convert (hasDerivAt_id (0 : ℝ)).const_rpow hr_θ using 1
      · rfl
      · change Real.log (geomContamRatio π q θ) =
          Real.log (geomContamRatio π q θ) * 1 * geomContamRatio π q θ ^ (0 : ℝ)
        simp only [Real.rpow_zero, mul_one]
    exact hd.mul_const (π θ)
  have hden := hasDerivAt_geomContamNormalizer_zero υ π q hδ hπ_int hr_meas hr_pos
    hbound_int hbound
  have hZ0 : geomContamNormalizer υ π q 0 = 1 :=
    geomContamNormalizer_zero_of_integral_one υ q hπ_one
  have hZ0_ne : geomContamNormalizer υ π q 0 ≠ 0 := by
    rw [hZ0]
    exact one_ne_zero
  have hfun : (fun ε : ℝ ↦ geomContamPriorDensity υ π q ε θ) =
      fun ε ↦ geomContamRatio π q θ ^ ε * π θ / geomContamNormalizer υ π q ε := by
    ext ε
    exact geomContamPriorDensity_apply υ π q ε θ
  rw [hfun]
  convert hnum.div hden hZ0_ne using 1
  rw [hZ0]
  simp only [Real.rpow_zero, one_mul, one_pow, div_one, mul_one]
  ring

/-- Derivative at $\varepsilon = 0$ of the geometrically contaminated prior predictive density:
$\left.\frac{\partial m_{\varepsilon,T}(t)}{\partial \varepsilon}\right|_{\varepsilon=0} =
(E_{\pi(\cdot \mid t)}(\log r) - E_\pi(\log r))\,m_T(t)$. -/
theorem hasDerivAt_geomContamPredictive_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ)
    (π q : Θ → ℝ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hm_ne : statPriorPredictive υ f_T π t ≠ 0)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    HasDerivAt (fun ε ↦ geomContamPredictive υ f_T π q ε t)
      (((∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ) -
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ)) *
        statPriorPredictive υ f_T π t) 0 := by
  have hπ_int : Integrable π υ := integrable_of_integral_eq_one_real hπ_one
  have hnum_raw := (hasDerivAt_integral_weight_mul_rpow_zero υ (fun ϑ ↦ f_T ϑ t * π ϑ)
    (geomContamRatio π q) hδ₂ hfπ_int hr_meas hr_pos hbound₂_int hbound₂).2
  have hnum : HasDerivAt (fun ε : ℝ ↦ ∫ ϑ, f_T ϑ t * (geomContamRatio π q ϑ ^ ε * π ϑ) ∂υ)
      (∫ ϑ, (f_T ϑ t * π ϑ) * Real.log (geomContamRatio π q ϑ) ∂υ) (0 : ℝ) := by
    convert hnum_raw using 2 with ε
    congr 1 with ϑ
    ring
  have hden := hasDerivAt_geomContamNormalizer_zero υ π q hδ₁ hπ_int hr_meas hr_pos
    hbound₁_int hbound₁
  have hZ0 : geomContamNormalizer υ π q 0 = 1 :=
    geomContamNormalizer_zero_of_integral_one υ q hπ_one
  have hZ0_ne : geomContamNormalizer υ π q 0 ≠ 0 := by
    rw [hZ0]
    exact one_ne_zero
  have hfun : (fun ε ↦ geomContamPredictive υ f_T π q ε t) =
      fun ε ↦ (∫ ϑ, f_T ϑ t * (geomContamRatio π q ϑ ^ ε * π ϑ) ∂υ) /
        geomContamNormalizer υ π q ε := by
    ext ε
    exact geomContamPredictive_eq_div_normalizer υ f_T π q ε t
  rw [hfun]
  convert hnum.div hden hZ0_ne using 1
  rw [hZ0]
  simp only [Real.rpow_zero, mul_one, one_pow, div_one]
  have h_post_int :
      (∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ) =
      (∫ ϑ, (f_T ϑ t * π ϑ) * Real.log (geomContamRatio π q ϑ) ∂υ) /
        statPriorPredictive υ f_T π t := by
    have h_eq :
        (fun ϑ ↦ Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t) =
        fun ϑ ↦ ((f_T ϑ t * π ϑ) * Real.log (geomContamRatio π q ϑ)) /
          statPriorPredictive υ f_T π t := by
      ext ϑ
      simp only [statPosteriorDensity_apply]
      ring
    rw [h_eq, integral_div]
  rw [h_post_int]
  field_simp [hm_ne]
  rw [statPriorPredictive_apply]
  ring

/-- Logarithmic derivative at $\varepsilon = 0$ of the geometrically contaminated prior predictive
density: $\left.\frac{\partial \log m_{\varepsilon,T}(t)}{\partial \varepsilon}
\right|_{\varepsilon=0} = E_{\pi(\cdot \mid t)}(\log r) - E_\pi(\log r)$. -/
theorem hasDerivAt_log_geomContamPredictive_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ)
    (π q : Θ → ℝ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    HasDerivAt (fun ε ↦ Real.log (geomContamPredictive υ f_T π q ε t))
      ((∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ) -
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ)) 0 := by
  have hm_d := hasDerivAt_geomContamPredictive_zero υ f_T π q t hδ₁ hδ₂ hπ_one hfπ_int
    hr_meas hr_pos hm_pos.ne' hbound₁_int hbound₁ hbound₂_int hbound₂
  have hm0 : geomContamPredictive υ f_T π q 0 t = statPriorPredictive υ f_T π t :=
    geomContamPredictive_zero υ f_T q t hπ_one
  have hm0_ne : geomContamPredictive υ f_T π q 0 t ≠ 0 := by
    rw [hm0]
    exact hm_pos.ne'
  convert hm_d.log hm0_ne using 1
  rw [hm0]
  have hm_ne : statPriorPredictive υ f_T π t ≠ 0 := hm_pos.ne'
  field_simp [hm_ne]

end GeomContamDeriv

/-! ### Proposition 8: Relative Belief Sensitivity under Geometric Contamination -/

section GeomContamRB

variable {Θ 𝒯 : Type*} [MeasurableSpace Θ]

/-- Unlogged derivative at $\varepsilon = 0$ of the relative belief ratio under geometric
contamination of the prior:
$\left.\frac{\partial RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}\right|_{\varepsilon=0}
= (E_\pi(\log r) - E_{\pi(\cdot \mid t)}(\log r))\,RB(\theta \mid t)$. -/
theorem hasDerivAt_geomContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (θ : Θ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    HasDerivAt (fun ε ↦ geomContamRB υ f_T π q ε θ t)
      (((∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ) -
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ)) *
        statRelativeBelief υ f_T π θ t) 0 := by
  simp only [geomContamRB_apply, statRelativeBelief_apply]
  have hm_d := hasDerivAt_geomContamPredictive_zero υ f_T π q t hδ₁ hδ₂ hπ_one hfπ_int
    hr_meas hr_pos hm_pos.ne' hbound₁_int hbound₁ hbound₂_int hbound₂
  have hm0 : geomContamPredictive υ f_T π q 0 t = statPriorPredictive υ f_T π t :=
    geomContamPredictive_zero υ f_T q t hπ_one
  have hm0_ne : geomContamPredictive υ f_T π q 0 t ≠ 0 := by
    rw [hm0]
    exact hm_pos.ne'
  have hdiv := (hasDerivAt_const (0 : ℝ) (f_T θ t)).div hm_d hm0_ne
  convert hdiv using 1
  rw [hm0]
  have hm_ne : statPriorPredictive υ f_T π t ≠ 0 := hm_pos.ne'
  field_simp [hm_ne]
  ring

/-- Logarithmic derivative (`HasDerivAt` form) at $\varepsilon = 0$ of the relative belief ratio
under geometric contamination of the prior (Proposition 8):
$\left.\frac{\partial \log RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0} = E_\pi(\log r) - E_{\pi(\cdot \mid t)}(\log r)$. -/
theorem hasDerivAt_log_geomContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (θ : Θ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    HasDerivAt (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ t))
      ((∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ) -
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ)) 0 := by
  have hrb_d := hasDerivAt_geomContamRB_zero υ f_T π q θ t hδ₁ hδ₂ hπ_one hfπ_int
    hr_meas hr_pos hm_pos hbound₁_int hbound₁ hbound₂_int hbound₂
  have hrb0 : geomContamRB υ f_T π q 0 θ t = statRelativeBelief υ f_T π θ t :=
    geomContamRB_zero υ f_T q θ t hπ_one
  have hrb_pos : 0 < statRelativeBelief υ f_T π θ t := by
    rw [statRelativeBelief_apply]
    exact div_pos hf_pos hm_pos
  have hrb0_ne : geomContamRB υ f_T π q 0 θ t ≠ 0 := by
    rw [hrb0]
    exact hrb_pos.ne'
  convert hrb_d.log hrb0_ne using 1
  rw [hrb0]
  have hrb_ne : statRelativeBelief υ f_T π θ t ≠ 0 := hrb_pos.ne'
  field_simp [hrb_ne]

/-- Logarithmic derivative (`deriv` form) at $\varepsilon = 0$ of the relative belief ratio under
geometric contamination of the prior (Proposition 8). -/
theorem deriv_log_geomContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (θ : Θ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ t)) 0 =
      (∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ) -
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ) :=
  (hasDerivAt_log_geomContamRB_zero υ f_T π q θ t hδ₁ hδ₂ hπ_one hfπ_int hr_meas hr_pos
    hf_pos hm_pos hbound₁_int hbound₁ hbound₂_int hbound₂).deriv

/-- Parameter independence of the logarithmic derivative of the relative belief ratio at
$\varepsilon = 0$ under geometric contamination: for any $\theta_1, \theta_2$ with positive
reduced likelihood at $t$, the logarithmic derivatives coincide. -/
theorem deriv_log_geomContamRB_zero_indep (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (θ₁ θ₂ : Θ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hf₁ : 0 < f_T θ₁ t) (hf₂ : 0 < f_T θ₂ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ₁ t)) 0 =
      deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ₂ t)) 0 := by
  rw [deriv_log_geomContamRB_zero υ f_T π q θ₁ t hδ₁ hδ₂ hπ_one hfπ_int hr_meas hr_pos hf₁ hm_pos
      hbound₁_int hbound₁ hbound₂_int hbound₂,
    deriv_log_geomContamRB_zero υ f_T π q θ₂ t hδ₁ hδ₂ hπ_one hfπ_int hr_meas hr_pos hf₂ hm_pos
      hbound₁_int hbound₁ hbound₂_int hbound₂]

end GeomContamRB

section GeomContamRBExpectation

variable {Θ 𝒯 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒯]

/-- Under geometric contamination of the prior, the prior-predictive expectation of the
logarithmic derivative of the relative belief ratio at $\varepsilon = 0$ vanishes identically
(Proposition 8, second identity):
$E_{m_T}\left[\left.\frac{\partial \log RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}\right] = 0$. -/
theorem integral_predictive_mul_deriv_log_geomContamRB_zero
    (υ : Measure Θ) (μ_T : Measure 𝒯) [SFinite υ] [SFinite μ_T]
    (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (θ : Θ)
    {δ₁ : ℝ} {bound₁ : Θ → ℝ} {δ₂ : 𝒯 → ℝ} {bound₂ : 𝒯 → Θ → ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : ∀ t, 0 < δ₂ t)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hfπ_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hf_pos : ∀ t, 0 < f_T θ t)
    (hm_pos : ∀ t, 0 < statPriorPredictive υ f_T π t)
    (hbound₂_int : ∀ t, Integrable (bound₂ t) υ)
    (hbound₂ : ∀ t, ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) (δ₂ t),
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ t ϑ)
    (hm_one : ∫ t, statPriorPredictive υ f_T π t ∂μ_T = 1)
    (hf_marg : ∀ ϑ, ∫ t, f_T ϑ t ∂μ_T = 1)
    (hf_prod_int : Integrable
      (Function.uncurry fun t ϑ ↦ f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ))
      (μ_T.prod υ)) :
    ∫ t, statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ t)) 0 ∂μ_T = 0 := by
  let elog := ∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ
  have hm_int : Integrable (statPriorPredictive υ f_T π) μ_T :=
    integrable_of_integral_eq_one_real hm_one
  have hpoint : (fun t ↦ statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ t)) 0) =
      fun t ↦ statPriorPredictive υ f_T π t * elog -
        ∫ ϑ, f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ) ∂υ := by
    ext t
    rw [deriv_log_geomContamRB_zero υ f_T π q θ t hδ₁ (hδ₂ t) hπ_one (hfπ_int t) hr_meas hr_pos
      (hf_pos t) (hm_pos t) hbound₁_int hbound₁ (hbound₂_int t) (hbound₂ t)]
    have h_mul_post : statPriorPredictive υ f_T π t *
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ) =
        ∫ ϑ, f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ) ∂υ := by
      rw [← integral_const_mul]
      congr 1 with ϑ
      simp only [statPosteriorDensity_apply]
      have hm_ne : statPriorPredictive υ f_T π t ≠ 0 := (hm_pos t).ne'
      field_simp [hm_ne]
    calc
      statPriorPredictive υ f_T π t *
          (elog - ∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ) =
        statPriorPredictive υ f_T π t * elog -
          statPriorPredictive υ f_T π t *
            ∫ ϑ, Real.log (geomContamRatio π q ϑ) * statPosteriorDensity υ f_T π ϑ t ∂υ := by
          ring
      _ = statPriorPredictive υ f_T π t * elog -
            ∫ ϑ, f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ) ∂υ := by
          rw [h_mul_post]
  have h_inner_int : Integrable
      (fun t ↦ ∫ ϑ, f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ) ∂υ) μ_T :=
    hf_prod_int.integral_prod_left
  have h_fubini :
      (∫ t, ∫ ϑ, f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ) ∂υ ∂μ_T) = elog := by
    rw [integral_integral_swap hf_prod_int]
    have h_inner : (fun ϑ ↦ ∫ t, f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ) ∂μ_T) =
        fun ϑ ↦ Real.log (geomContamRatio π q ϑ) * π ϑ := by
      ext ϑ
      have h_eq : (fun t ↦ f_T ϑ t * π ϑ * Real.log (geomContamRatio π q ϑ)) =
          fun t ↦ f_T ϑ t * (π ϑ * Real.log (geomContamRatio π q ϑ)) := by
        ext t
        ring
      rw [h_eq, integral_mul_const, hf_marg ϑ]
      ring
    rw [h_inner]
  rw [hpoint, integral_sub (hm_int.mul_const elog) h_inner_int, integral_mul_const, hm_one,
    one_mul, h_fubini, sub_self]

end GeomContamRBExpectation

/-! ### Proposition 9 and Corollary 2: Discrete Bayes Factor Sensitivity -/

section GeomContamBF

variable {Θ 𝒯 : Type*} [MeasurableSpace Θ]

/-- Logarithmic derivative (`HasDerivAt` form) at $\varepsilon = 0$ of the discrete Bayes factor
under geometric contamination of the prior (Proposition 9, with corrected sign on the first
term):
$\left.\frac{\partial \log BF_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0} =
\left.\frac{\partial \log RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}\left(1 + \frac{\pi(\theta)}{1 - \pi(\theta)} BF(\theta \mid t)\right) +
(E_\pi(\log r) - \log r(\theta))\left(\frac{\pi(\theta)}{1 - \pi(\theta)}\right)
(1 - BF(\theta \mid t))$. -/
theorem hasDerivAt_log_geomContamBF_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (θ : Θ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hr_θ : 0 < geomContamRatio π q θ)
    (hπ_lt : π θ < 1)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ * statRelativeBelief υ f_T π θ t < 1)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    HasDerivAt (fun ε ↦ Real.log (geomContamBF υ f_T π q ε θ t))
      (deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ t)) 0 *
          (1 + (π θ / (1 - π θ)) * statBayesFactor υ f_T π θ t) +
        ((∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ) -
          Real.log (geomContamRatio π q θ)) *
          (π θ / (1 - π θ)) * (1 - statBayesFactor υ f_T π θ t)) 0 := by
  have hp_d := hasDerivAt_geomContamPriorDensity_zero υ π q θ hδ₁ hπ_one hr_meas hr_pos hr_θ
    hbound₁_int hbound₁
  have hrb_d := hasDerivAt_geomContamRB_zero υ f_T π q θ t hδ₁ hδ₂ hπ_one hfπ_int hr_meas hr_pos
    hm_pos hbound₁_int hbound₁ hbound₂_int hbound₂
  have hp0 : geomContamPriorDensity υ π q 0 θ = π θ :=
    geomContamPriorDensity_zero υ q θ hπ_one
  have hrb0 : geomContamRB υ f_T π q 0 θ t = statRelativeBelief υ f_T π θ t :=
    geomContamRB_zero υ f_T q θ t hπ_one
  have hrb_pos : 0 < geomContamRB υ f_T π q 0 θ t := by
    rw [hrb0, statRelativeBelief_apply]
    exact div_pos hf_pos hm_pos
  have hp_lt' : geomContamPriorDensity υ π q 0 θ < 1 := by rwa [hp0]
  have hprb_lt' : geomContamPriorDensity υ π q 0 θ * geomContamRB υ f_T π q 0 θ t < 1 := by
    rwa [hp0, hrb0]
  have hgen := hasDerivAt_log_perturbedBF_zero hp_d hrb_d hp_lt' hrb_pos hprb_lt'
  have hlog_rb := deriv_log_geomContamRB_zero υ f_T π q θ t hδ₁ hδ₂ hπ_one hfπ_int hr_meas
    hr_pos hf_pos hm_pos hbound₁_int hbound₁ hbound₂_int hbound₂
  simp only [geomContamBF_apply]
  convert hgen using 1
  rw [hp0, hrb0, hlog_rb, ← statBayesFactor_apply]
  have hrb_ne : statRelativeBelief υ f_T π θ t ≠ 0 := by
    rw [statRelativeBelief_apply]
    exact (div_pos hf_pos hm_pos).ne'
  have h1p_ne : 1 - π θ ≠ 0 := (sub_pos.mpr hπ_lt).ne'
  field_simp [hrb_ne, h1p_ne]
  ring

/-- Logarithmic derivative (`deriv` form) at $\varepsilon = 0$ of the discrete Bayes factor under
geometric contamination of the prior (Proposition 9, with corrected sign on the first term). -/
theorem deriv_log_geomContamBF_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (θ : Θ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hr_θ : 0 < geomContamRatio π q θ)
    (hπ_lt : π θ < 1)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ * statRelativeBelief υ f_T π θ t < 1)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    deriv (fun ε ↦ Real.log (geomContamBF υ f_T π q ε θ t)) 0 =
      deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ t)) 0 *
          (1 + (π θ / (1 - π θ)) * statBayesFactor υ f_T π θ t) +
        ((∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ) -
          Real.log (geomContamRatio π q θ)) *
          (π θ / (1 - π θ)) * (1 - statBayesFactor υ f_T π θ t) :=
  (hasDerivAt_log_geomContamBF_zero υ f_T π q θ t hδ₁ hδ₂ hπ_one hfπ_int hr_meas hr_pos hr_θ
    hπ_lt hf_pos hm_pos hprb_lt hbound₁_int hbound₁ hbound₂_int hbound₂).deriv

/-- Equal-prior-odds specialization ($\pi(\theta_0) = q(\theta_0) = 1/2$) of the logarithmic
derivative of the discrete Bayes factor under geometric contamination (Corollary 2, with
corrected sign on the first term):
$\left.\frac{\partial \log BF_\varepsilon(\theta_0 \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0} = \left.\frac{\partial \log RB_\varepsilon(\theta_0 \mid t)}
{\partial \varepsilon}\right|_{\varepsilon=0}(1 + BF(\theta_0 \mid t)) +
E_\pi(\log r)\,(1 - BF(\theta_0 \mid t))$. -/
theorem deriv_log_geomContamBF_zero_of_half (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (θ₀ : Θ) (t : 𝒯)
    {δ₁ δ₂ : ℝ} {bound₁ bound₂ : Θ → ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hπ_one : ∫ ϑ, π ϑ ∂υ = 1)
    (hfπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hr_meas : AEMeasurable (geomContamRatio π q) υ)
    (hr_pos : ∀ᵐ ϑ ∂υ, 0 < geomContamRatio π q ϑ)
    (hπ_half : π θ₀ = 1 / 2)
    (hq_half : q θ₀ = 1 / 2)
    (hf_pos : 0 < f_T θ₀ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1)
    (hbound₁_int : Integrable bound₁ υ)
    (hbound₁ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₁,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ)
    (hbound₂_int : Integrable bound₂ υ)
    (hbound₂ : ∀ᵐ ϑ ∂υ, ∀ ε ∈ Metric.ball (0 : ℝ) δ₂,
      ‖(f_T ϑ t * π ϑ) * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤
        bound₂ ϑ) :
    deriv (fun ε ↦ Real.log (geomContamBF υ f_T π q ε θ₀ t)) 0 =
      deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ₀ t)) 0 *
          (1 + statBayesFactor υ f_T π θ₀ t) +
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂υ) *
          (1 - statBayesFactor υ f_T π θ₀ t) := by
  have hr_one : geomContamRatio π q θ₀ = 1 := by
    rw [geomContamRatio_apply, hπ_half, hq_half]
    norm_num
  have hr_θ₀ : 0 < geomContamRatio π q θ₀ := by
    rw [hr_one]
    exact zero_lt_one
  have hπ_lt : π θ₀ < 1 := by linarith
  rw [deriv_log_geomContamBF_zero υ f_T π q θ₀ t hδ₁ hδ₂ hπ_one hfπ_int hr_meas hr_pos hr_θ₀
    hπ_lt hf_pos hm_pos hprb_lt hbound₁_int hbound₁ hbound₂_int hbound₂,
    hr_one, Real.log_one, hπ_half]
  ring

/-- Leading-term comparison in Corollary 2: when $\pi(\theta_0) < 1$, $RB(\theta_0 \mid t) > 0$,
$\pi(\theta_0)\,RB(\theta_0 \mid t) < 1$, and
$\partial \log RB_\varepsilon(\theta_0 \mid t) / \partial \varepsilon|_{\varepsilon=0} \ne 0$,
the first term
$\left|\left.\frac{\partial \log RB_\varepsilon(\theta_0 \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}(1 + BF(\theta_0 \mid t))\right|$
is strictly larger than
$\left|\left.\frac{\partial \log RB_\varepsilon(\theta_0 \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}\right|$. -/
theorem abs_deriv_log_geomContamRB_lt_first_term_of_half
    (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (θ₀ : Θ) (t : 𝒯)
    (hπ_lt : π θ₀ < 1)
    (hf_pos : 0 < f_T θ₀ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1)
    (hderiv_ne : deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ₀ t)) 0 ≠ 0) :
    |deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ₀ t)) 0| <
      |deriv (fun ε ↦ Real.log (geomContamRB υ f_T π q ε θ₀ t)) 0 *
        (1 + statBayesFactor υ f_T π θ₀ t)| := by
  have hrb_pos : 0 < statRelativeBelief υ f_T π θ₀ t := by
    rw [statRelativeBelief_apply]
    exact div_pos hf_pos hm_pos
  have hbf_pos : 0 < statBayesFactor υ f_T π θ₀ t := by
    rw [statBayesFactor_apply]
    exact div_pos (mul_pos (sub_pos.mpr hπ_lt) hrb_pos) (sub_pos.mpr hprb_lt)
  have h1bf : 1 < |1 + statBayesFactor υ f_T π θ₀ t| := by
    rw [abs_of_pos (by linarith)]
    linarith
  rw [abs_mul]
  exact lt_mul_of_one_lt_right (abs_pos.mpr hderiv_ne) h1bf

/-- Concrete counterexample on $\Theta = \mathrm{Fin}\,3$ and $\mathcal{T} = \mathrm{Bool}$
refuting the printed minus sign in front of
$\partial \log RB_\varepsilon(\theta \mid x) / \partial \varepsilon|_{\varepsilon=0}$ in
Proposition 9 and Corollary 2: with $\pi = (1/2, 1/4, 1/4)$, $q = (1/2, 1/8, 3/8)$, and
$f_T(\cdot, \mathrm{true}) = (1/2, 1/4, 3/4)$, we have $\pi(0) = q(0) = 1/2$ and
$BF(0 \mid \mathrm{true}) = 1$, the true logarithmic derivative at $\varepsilon = 0$ is
$-\log 3 / 4$, whereas the printed minus-sign formula evaluates to $+\log 3 / 4$. -/
theorem geomContamBF_sign_erratum_counterexample :
    ∃ (π q : Fin 3 → ℝ) (f_T : Fin 3 → Bool → ℝ),
      (∀ θ, 0 < π θ) ∧
      (∫ θ, π θ ∂Measure.count = 1) ∧
      (∀ θ, 0 < q θ) ∧
      (∫ θ, q θ ∂Measure.count = 1) ∧
      π 0 = 1 / 2 ∧
      q 0 = 1 / 2 ∧
      (∀ θ t, 0 < f_T θ t) ∧
      (∀ θ, ∫ t, f_T θ t ∂Measure.count = 1) ∧
      statBayesFactor Measure.count f_T π 0 true = 1 ∧
      deriv (fun ε ↦ Real.log (geomContamBF Measure.count f_T π q ε 0 true)) 0 =
        -Real.log 3 / 4 ∧
      (-deriv (fun ε ↦ Real.log (geomContamRB Measure.count f_T π q ε 0 true)) 0 *
          (1 + statBayesFactor Measure.count f_T π 0 true) +
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂Measure.count) *
          (1 - statBayesFactor Measure.count f_T π 0 true) =
        Real.log 3 / 4) ∧
      deriv (fun ε ↦ Real.log (geomContamBF Measure.count f_T π q ε 0 true)) 0 ≠
        -deriv (fun ε ↦ Real.log (geomContamRB Measure.count f_T π q ε 0 true)) 0 *
            (1 + statBayesFactor Measure.count f_T π 0 true) +
          (∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂Measure.count) *
            (1 - statBayesFactor Measure.count f_T π 0 true) := by
  let π : Fin 3 → ℝ := fun θ ↦
    match θ with
    | 0 => 1 / 2
    | 1 => 1 / 4
    | 2 => 1 / 4
  let q : Fin 3 → ℝ := fun θ ↦
    match θ with
    | 0 => 1 / 2
    | 1 => 1 / 8
    | 2 => 3 / 8
  let f_T : Fin 3 → Bool → ℝ := fun θ b ↦
    match θ, b with
    | 0, true => 1 / 2
    | 0, false => 1 / 2
    | 1, true => 1 / 4
    | 1, false => 3 / 4
    | 2, true => 3 / 4
    | 2, false => 1 / 4
  have hπ_one : ∫ θ, π θ ∂Measure.count = 1 := by
    rw [integral_count]
    simp only [Fin.sum_univ_three, π]
    norm_num
  have hq_one : ∫ θ, q θ ∂Measure.count = 1 := by
    rw [integral_count]
    simp only [Fin.sum_univ_three, q]
    norm_num
  have hm_true : statPriorPredictive Measure.count f_T π true = 1 / 2 := by
    rw [statPriorPredictive_apply, integral_count]
    simp only [Fin.sum_univ_three, π, f_T]
    norm_num
  have hrb_true : statRelativeBelief Measure.count f_T π 0 true = 1 := by
    rw [statRelativeBelief_apply, hm_true]
    change (1 / 2 : ℝ) / (1 / 2) = 1
    norm_num
  have hbf_true : statBayesFactor Measure.count f_T π 0 true = 1 := by
    rw [statBayesFactor_apply, hrb_true]
    change (1 - (1 / 2 : ℝ)) * 1 / (1 - (1 / 2) * 1) = 1
    norm_num
  have hr_pos : ∀ ϑ : Fin 3, 0 < geomContamRatio π q ϑ := by
    intro ϑ
    fin_cases ϑ <;> simp [geomContamRatio, π, q]
  have hr_meas : AEMeasurable (geomContamRatio π q) Measure.count :=
    (measurable_of_countable _).aemeasurable
  let bound₁ : Fin 3 → ℝ := fun ϑ ↦
    |π ϑ| * (max (geomContamRatio π q ϑ ^ (-1 : ℝ)) (geomContamRatio π q ϑ ^ (1 : ℝ)) *
      |Real.log (geomContamRatio π q ϑ)|)
  let bound₂ : Fin 3 → ℝ := fun ϑ ↦
    |f_T ϑ true * π ϑ| *
      (max (geomContamRatio π q ϑ ^ (-1 : ℝ)) (geomContamRatio π q ϑ ^ (1 : ℝ)) *
        |Real.log (geomContamRatio π q ϑ)|)
  have hr_ball : ∀ ϑ : Fin 3, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ)‖ ≤
        max (geomContamRatio π q ϑ ^ (-1 : ℝ)) (geomContamRatio π q ϑ ^ (1 : ℝ)) *
          |Real.log (geomContamRatio π q ϑ)| := by
    intro ϑ ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hr_pos ϑ).le ε)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rcases le_or_gt 1 (geomContamRatio π q ϑ) with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_le h1 hε.2.le).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge (hr_pos ϑ) h1.le hε.1.le).trans (le_max_left _ _)
  have hbound₁ : ∀ᵐ ϑ ∂Measure.count, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖π ϑ * (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₁ ϑ := by
    refine Filter.Eventually.of_forall fun ϑ ε hε ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hr_ball ϑ ε hε) (abs_nonneg _)
  have hbound₂ : ∀ᵐ ϑ ∂Measure.count, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖(f_T ϑ true * π ϑ) *
        (geomContamRatio π q ϑ ^ ε * Real.log (geomContamRatio π q ϑ))‖ ≤ bound₂ ϑ := by
    refine Filter.Eventually.of_forall fun ϑ ε hε ↦ ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hr_ball ϑ ε hε) (abs_nonneg _)
  have hrb_deriv :
      deriv (fun ε ↦ Real.log (geomContamRB Measure.count f_T π q ε 0 true)) 0 =
        -Real.log 3 / 8 := by
    rw [deriv_log_geomContamRB_zero Measure.count f_T π q 0 true zero_lt_one zero_lt_one hπ_one
      Integrable.of_finite hr_meas (Filter.Eventually.of_forall hr_pos)
      (by simp [f_T]) (by rw [hm_true]; norm_num)
      Integrable.of_finite hbound₁ Integrable.of_finite hbound₂]
    rw [integral_count, integral_count]
    simp only [Fin.sum_univ_three, statPosteriorDensity_apply, hm_true, geomContamRatio_apply,
      π, q, f_T]
    have h1 : (1 / 2 : ℝ) / (1 / 2) = 1 := by norm_num
    have h2 : (1 / 8 : ℝ) / (1 / 4) = 1 / 2 := by norm_num
    have h3 : (3 / 8 : ℝ) / (1 / 4) = 3 / 2 := by norm_num
    rw [h1, h2, h3, Real.log_one]
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hlog_three_halves : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [hlog_half, hlog_three_halves]
    ring
  have hbf_deriv :
      deriv (fun ε ↦ Real.log (geomContamBF Measure.count f_T π q ε 0 true)) 0 =
        -Real.log 3 / 4 := by
    rw [deriv_log_geomContamBF_zero_of_half Measure.count f_T π q 0 true zero_lt_one zero_lt_one
      hπ_one Integrable.of_finite hr_meas (Filter.Eventually.of_forall hr_pos)
      rfl rfl (by simp [f_T]) (by rw [hm_true]; norm_num)
      (by rw [hrb_true]; simp [π]; norm_num)
      Integrable.of_finite hbound₁ Integrable.of_finite hbound₂,
      hrb_deriv, hbf_true]
    ring
  have hprinted :
      -deriv (fun ε ↦ Real.log (geomContamRB Measure.count f_T π q ε 0 true)) 0 *
          (1 + statBayesFactor Measure.count f_T π 0 true) +
        (∫ ϑ, Real.log (geomContamRatio π q ϑ) * π ϑ ∂Measure.count) *
          (1 - statBayesFactor Measure.count f_T π 0 true) =
        Real.log 3 / 4 := by
    rw [hrb_deriv, hbf_true]
    ring
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨π, q, f_T, ?_, hπ_one, ?_, hq_one, rfl, rfl, ?_, ?_, hbf_true, hbf_deriv, hprinted, ?_⟩
  · intro θ
    fin_cases θ <;> simp [π]
  · intro θ
    fin_cases θ <;> simp [q]
  · intro θ t
    fin_cases θ <;> fin_cases t <;> simp [f_T]
  · intro θ
    rw [integral_count]
    fin_cases θ <;> simp [f_T] <;> norm_num
  · rw [hbf_deriv, hprinted]
    linarith

end GeomContamBF

end Papers.arxiv_2301_08994
