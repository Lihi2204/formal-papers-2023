module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashlyn Maria Mathai, Mahesh Kumar, "Optimal
   variable acceptance sampling plan for exponential distribution using Bayesian estimate under
   Type I hybrid censoring", arXiv:2311.16693, https://arxiv.org/abs/2311.16693v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Bayesian Estimation under Squared Error and Linex Loss Functions

Formalization of Section 2 (Equations (5)--(14)) of Mathai and Kumar, *Optimal variable acceptance
sampling plan for exponential distribution using Bayesian estimate under Type I hybrid censoring*
(`main.tex`, `arXiv:2311.16693v1`).

## Main declarations

- **SEL and posterior mean optimality** (Eqs. (5)--(6)): `Papers.arxiv_2311_16693.sqErrorLoss`,
  `Papers.arxiv_2311_16693.sqErrorLoss_nonneg`,
  `Papers.arxiv_2311_16693.sqErrorLoss_eq_zero_iff`,
  `Papers.arxiv_2311_16693.selBayesEstimate`,
  `Papers.arxiv_2311_16693.isProbabilityMeasure_withDensity_mul_div`,
  `Papers.arxiv_2311_16693.selBayesEstimate_withDensity_div`,
  `Papers.arxiv_2311_16693.integral_sqErrorLoss_eq_add_sq`,
  `Papers.arxiv_2311_16693.selBayesEstimate_le_sqErrorLoss`,
  `Papers.arxiv_2311_16693.eq_selBayesEstimate_of_sqErrorLoss_le`.
- **Inverted-gamma conjugacy, $\chi^2$ bridge, and SEL estimator** (Eqs. (7)--(9)):
  `Papers.arxiv_2311_16693.conjugate_inverseGamma_exp_likelihood`,
  `Papers.arxiv_2311_16693.conjugate_inverseGamma_nat_exp_likelihood`,
  `Papers.arxiv_2311_16693.posterior_withDensity_inverseGamma`,
  `Papers.arxiv_2311_16693.inverseGammaMeasure_chiSquared_bridge`,
  `Papers.arxiv_2311_16693.inverseGammaMeasure_div_eq_gammaMeasure`,
  `Papers.arxiv_2311_16693.chiSquaredMeasure_div_two_eq_gammaMeasure`,
  `Papers.arxiv_2311_16693.inverseGammaMeasure_div_eq_chiSquared_div_two`,
  `Papers.arxiv_2311_16693.selHybridEstimate`,
  `Papers.arxiv_2311_16693.selHybridEstimate_eq_integral_inverseGamma`,
  `Papers.arxiv_2311_16693.selHybridEstimate_optimal_sqErrorLoss`.
- **Linex loss, exact Bayes optimality, and Lindley's approximation** (Eqs. (10)--(14)):
  `Papers.arxiv_2311_16693.linexLoss`, `Papers.arxiv_2311_16693.linexLoss_nonneg`,
  `Papers.arxiv_2311_16693.linexLoss_eq_zero_iff`,
  `Papers.arxiv_2311_16693.linexLoss_neg_asymmetry`,
  `Papers.arxiv_2311_16693.linexLoss_pos_asymmetry`,
  `Papers.arxiv_2311_16693.linexBayesEstimate`,
  `Papers.arxiv_2311_16693.linexBayesEstimate_withDensity_div`,
  `Papers.arxiv_2311_16693.integral_linexLoss_eq_add_linexLoss`,
  `Papers.arxiv_2311_16693.linexBayesEstimate_optimal`,
  `Papers.arxiv_2311_16693.not_integrable_exp_neg_inverseGamma_of_neg`,
  `Papers.arxiv_2311_16693.lindleyLinexEstimate`, `Papers.arxiv_2311_16693.lindleyApprox`,
  `Papers.arxiv_2311_16693.hasDerivAt_expLogLik`,
  `Papers.arxiv_2311_16693.hasDerivAt_expLogLikDeriv1`,
  `Papers.arxiv_2311_16693.hasDerivAt_expLogLikDeriv2`,
  `Papers.arxiv_2311_16693.hasDerivAt_log_inverseGammaPDFReal`,
  `Papers.arxiv_2311_16693.hasDerivAt_exp_neg_mul`,
  `Papers.arxiv_2311_16693.hasDerivAt_deriv_exp_neg_mul`,
  `Papers.arxiv_2311_16693.lindley_exp_neg_approx_formula`,
  `Papers.arxiv_2311_16693.lindleyLinexEstimate_eq_neg_div_log_lindleyApprox`.
- **Source discrepancy counterexamples** (Eq. (8), lines 151, 155):
  `Papers.arxiv_2311_16693.literalPosteriorPDF`,
  `Papers.arxiv_2311_16693.not_integrableOn_literalPosteriorPDF_Ioi`,
  `Papers.arxiv_2311_16693.chiSquaredMeasure_mean_ne_printed_line151`,
  `Papers.arxiv_2311_16693.chiSquaredMeasure_ne_printed_line151`,
  `Papers.arxiv_2311_16693.chiSquaredMeasure_mean_ne_printed_line151_example`,
  `Papers.arxiv_2311_16693.selHybridEstimate_noninformative_ne_mle`,
  `Papers.arxiv_2311_16693.not_integrable_id_inverseGammaMeasure_one`.

## Source correspondence

From `main.tex` (Section 2, lines 125--184):
- Eq. (5) (`\label{eq5}`, lines 126--129): `Papers.arxiv_2311_16693.sqErrorLoss` and symmetry.
- Eq. (6) (`\label{eq6}`, lines 132--136): `Papers.arxiv_2311_16693.selBayesEstimate` and
optimality.
- Eq. (7) (`\label{eq7}`, lines 139--143): `TauCeti.Probability.inverseGammaPDFReal b a θ`.
- Eq. (8) (`\label{eq8}`, lines 146--150):
`Papers.arxiv_2311_16693.conjugate_inverseGamma_exp_likelihood`
  and `Papers.arxiv_2311_16693.not_integrableOn_literalPosteriorPDF_Ioi`.
- Line 151 & Eq. (9) (`\label{eq9}`, lines 151--155):
  `Papers.arxiv_2311_16693.inverseGammaMeasure_chiSquared_bridge`,
  `Papers.arxiv_2311_16693.selHybridEstimate`.
- Eq. (10) (`\label{eq10}`, lines 157--163): `Papers.arxiv_2311_16693.linexLoss` and asymmetry.
- Eqs. (11)--(13) (`\label{eq11}`--`\label{eq13}`, lines 164--178):
  `Papers.arxiv_2311_16693.linexBayesEstimate`,
  `Papers.arxiv_2311_16693.linexBayesEstimate_optimal`, and
  `Papers.arxiv_2311_16693.not_integrable_exp_neg_inverseGamma_of_neg`.
- Eq. (14) (`\label{eq14}`, lines 179--183): `Papers.arxiv_2311_16693.lindleyLinexEstimate` and
  `Papers.arxiv_2311_16693.lindley_exp_neg_approx_formula`.

## Formalization Notes

Three statement discrepancies in Section 2 (`lines 148, 151, 155`) of
`main.tex`:
1. Eq. (8) (`line 148`) writes `\exp\{(\mathcal{D}\hat{\vartheta}_{MLE}+a)/\vartheta\}` with a
   positive exponent, which is non-integrable on `(0, \infty)`.
2. `Line 151` writes `\chi^2_{2(b+a)}/2` instead of `\chi^2_{2(\mathcal{D}+b)}/2`.
3. `Line 155` claims Eq. (9) equals `\hat{\vartheta}_{MLE}` at `a = b = 0`, whereas Eq. (9) gives
   `\mathcal{D}\hat{\vartheta}_{MLE}/(\mathcal{D}-1) \ne \hat{\vartheta}_{MLE}` for
   `\mathcal{D} > 1` and diverges at `\mathcal{D} = 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_16693

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

/-! ### Squared Error Loss (SEL) and Posterior Mean Optimality (Eqs. (5)--(6)) -/

section SquaredErrorLoss

/-- Squared error loss `l₁(η, ηHat) = (ηHat - η)²` (Eq. (5)). -/
def sqErrorLoss (η ηHat : ℝ) : ℝ := (ηHat - η) ^ 2

/-- Unfolding equation for `Papers.arxiv_2311_16693.sqErrorLoss`. -/
lemma sqErrorLoss_def (η ηHat : ℝ) : sqErrorLoss η ηHat = (ηHat - η) ^ 2 := rfl

/-- Squared error loss vanishes when the estimate equals the parameter. -/
@[simp, grind =]
lemma sqErrorLoss_self (η : ℝ) : sqErrorLoss η η = 0 := by simp [sqErrorLoss_def]

/-- Squared error loss is symmetric in parameter and estimate. -/
lemma sqErrorLoss_comm (η ηHat : ℝ) : sqErrorLoss η ηHat = sqErrorLoss ηHat η := by
  simp only [sqErrorLoss_def]; ring

/-- Squared error loss is always nonnegative. -/
lemma sqErrorLoss_nonneg (η ηHat : ℝ) : 0 ≤ sqErrorLoss η ηHat := sq_nonneg _

/-- Squared error loss vanishes if and only if the estimate equals the parameter. -/
@[simp, grind =]
lemma sqErrorLoss_eq_zero_iff (η ηHat : ℝ) : sqErrorLoss η ηHat = 0 ↔ ηHat = η := by
  rw [sqErrorLoss_def, sq_eq_zero_iff, sub_eq_zero]

/-- Squared error loss is strictly positive if and only if `ηHat ≠ η`. -/
lemma sqErrorLoss_pos_iff (η ηHat : ℝ) : 0 < sqErrorLoss η ηHat ↔ ηHat ≠ η := by
  rw [lt_iff_le_and_ne, and_iff_right (sqErrorLoss_nonneg η ηHat), ne_comm, ne_eq,
    sqErrorLoss_eq_zero_iff]

/-- Bayes estimator of `g` under squared error loss with respect to `ν` (Eq. (6)). -/
def selBayesEstimate (ν : Measure ℝ) (g : ℝ → ℝ) : ℝ := ∫ θ, g θ ∂ν

/-- Unfolding equation for `Papers.arxiv_2311_16693.selBayesEstimate`. -/
lemma selBayesEstimate_def (ν : Measure ℝ) (g : ℝ → ℝ) :
    selBayesEstimate ν g = ∫ θ, g θ ∂ν := rfl

/-- Under a probability measure, the squared-error Bayes estimator of a constant is itself. -/
@[simp]
lemma selBayesEstimate_const (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
    selBayesEstimate ν (fun _ ↦ c) = c := by
  rw [selBayesEstimate_def, integral_const, probReal_univ, one_smul]

/-- A normalized product of nonnegative likelihood and prior densities with positive finite
normalizing integral defines a probability measure. -/
lemma isProbabilityMeasure_withDensity_mul_div {lik ρ : ℝ → ℝ}
    (hlik0 : ∀ θ, 0 ≤ lik θ) (hρ0 : ∀ θ, 0 ≤ ρ θ)
    (hint : Integrable (fun θ ↦ lik θ * ρ θ)) (hZ : 0 < ∫ θ, lik θ * ρ θ) :
    IsProbabilityMeasure
      (volume.withDensity fun θ ↦ ENNReal.ofReal (lik θ * ρ θ / ∫ t, lik t * ρ t)) := by
  set Z := ∫ t, lik t * ρ t
  have hnn : ∀ θ, 0 ≤ lik θ * ρ θ / Z := fun θ ↦ div_nonneg (mul_nonneg (hlik0 θ) (hρ0 θ)) hZ.le
  have hint_div : Integrable (fun θ ↦ lik θ * ρ θ / Z) := hint.div_const Z
  have hlint : ∫⁻ θ, ENNReal.ofReal (lik θ * ρ θ / Z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div (.of_forall hnn), integral_div,
      div_self hZ.ne', ENNReal.ofReal_one]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlint]

/-- Ratio representation of the squared-error Bayes estimator (Eq. (6)) for a posterior formed
from nonnegative measurable likelihood `lik` and prior density `ρ` with `0 < ∫ θ, lik θ * ρ θ`.
-/
theorem selBayesEstimate_withDensity_div {lik ρ g : ℝ → ℝ}
    (hlik : Measurable lik) (hlik0 : ∀ θ, 0 ≤ lik θ) (hρ : Measurable ρ) (hρ0 : ∀ θ, 0 ≤ ρ θ)
    (hZ : 0 < ∫ θ, lik θ * ρ θ) :
    selBayesEstimate
        (volume.withDensity fun θ ↦ ENNReal.ofReal (lik θ * ρ θ / ∫ t, lik t * ρ t)) g =
      (∫ θ, g θ * (lik θ * ρ θ)) / (∫ θ, lik θ * ρ θ) := by
  set Z := ∫ t, lik t * ρ t
  have hnn : 0 ≤ᵐ[volume] fun θ ↦ lik θ * ρ θ / Z :=
    .of_forall fun θ ↦ div_nonneg (mul_nonneg (hlik0 θ) (hρ0 θ)) hZ.le
  have hmeas : AEMeasurable (fun θ ↦ lik θ * ρ θ / Z) volume :=
    ((hlik.mul hρ).div_const Z).aemeasurable
  rw [selBayesEstimate_def, TauCeti.Probability.integral_withDensity_ofReal hmeas hnn]
  simp only [smul_eq_mul]
  have hrew : (fun θ ↦ lik θ * ρ θ / Z * g θ) = fun θ ↦ Z⁻¹ * (g θ * (lik θ * ρ θ)) := by
    ext θ; ring
  rw [hrew, integral_const_mul, inv_mul_eq_div]

/-- Bias–variance decomposition of posterior expected squared error loss for any square-integrable
estimand `g` under a probability measure `ν`. -/
theorem integral_sqErrorLoss_eq_add_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : MemLp g 2 ν) (c : ℝ) :
    ∫ θ, sqErrorLoss (g θ) c ∂ν =
      ∫ θ, sqErrorLoss (g θ) (selBayesEstimate ν g) ∂ν + (c - selBayesEstimate ν g) ^ 2 := by
  set m := selBayesEstimate ν g
  have hm_mem : MemLp (fun θ ↦ m - g θ) 2 ν := (memLp_const m).sub hg
  have hm_sq : Integrable (fun θ ↦ (m - g θ) ^ 2) ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using hm_mem.integrable_norm_pow two_ne_zero
  have hg1 : Integrable g ν := hg.integrable one_le_two
  have hcross : Integrable (fun θ ↦ 2 * (c - m) * (m - g θ)) ν :=
    ((integrable_const m).sub hg1).const_mul (2 * (c - m))
  have hsum : Integrable (fun θ ↦ (m - g θ) ^ 2 + 2 * (c - m) * (m - g θ)) ν :=
    hm_sq.add hcross
  have hcross_int : ∫ θ, 2 * (c - m) * (m - g θ) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub (integrable_const m) hg1, integral_const,
      probReal_univ, one_smul]
    change 2 * (c - m) * (m - m) = 0
    ring
  have hpt : (fun θ ↦ sqErrorLoss (g θ) c) =
      fun θ ↦ ((m - g θ) ^ 2 + 2 * (c - m) * (m - g θ)) + (c - m) ^ 2 := by
    ext θ; rw [sqErrorLoss_def]; ring
  rw [hpt, integral_add hsum (integrable_const _), integral_add hm_sq hcross, hcross_int,
    add_zero, integral_const, probReal_univ, one_smul]
  simp only [sqErrorLoss_def]

/-- Optimality of the posterior mean under squared error loss: `selBayesEstimate ν g` minimizes
the posterior expected squared error loss among all `c : ℝ`. -/
theorem selBayesEstimate_le_sqErrorLoss {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : MemLp g 2 ν) (c : ℝ) :
    ∫ θ, sqErrorLoss (g θ) (selBayesEstimate ν g) ∂ν ≤ ∫ θ, sqErrorLoss (g θ) c ∂ν := by
  rw [integral_sqErrorLoss_eq_add_sq hg c]
  linarith [sq_nonneg (c - selBayesEstimate ν g)]

/-- Uniqueness of the squared-error Bayes estimator: any `c : ℝ` achieving expected squared
error loss no greater than every competitor `d` equals `selBayesEstimate ν g`. -/
theorem eq_selBayesEstimate_of_sqErrorLoss_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : MemLp g 2 ν) {c : ℝ}
    (hle : ∀ d : ℝ, ∫ θ, sqErrorLoss (g θ) c ∂ν ≤ ∫ θ, sqErrorLoss (g θ) d ∂ν) :
    c = selBayesEstimate ν g := by
  have h1 := hle (selBayesEstimate ν g)
  rw [integral_sqErrorLoss_eq_add_sq hg c] at h1
  have hsq : (c - selBayesEstimate ν g) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end SquaredErrorLoss

/-! ### Inverted Gamma Prior, Conjugate Posterior, Chi-Squared Bridge, and SEL Estimator -/

section ConjugateInverseGamma

/-- Pointwise conjugacy factorization for an inverted-gamma prior `InvGamma(b, a)` (Eq. (7))
and censored exponential likelihood `θ ^ (-d) * exp (-W / θ)` on `θ > 0`: the product factors
into the marginal constant times `inverseGammaPDFReal (d + b) (W + a) θ`. -/
theorem conjugate_inverseGamma_exp_likelihood {b a d W : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hd : 0 ≤ d) (hW : 0 ≤ W) (θ : ℝ) :
    TauCeti.Probability.inverseGammaPDFReal b a θ *
        (if 0 < θ then θ ^ (-d) * Real.exp (-W / θ) else 0) =
      (a ^ b / Real.Gamma b * (Real.Gamma (d + b) / (W + a) ^ (d + b))) *
        TauCeti.Probability.inverseGammaPDFReal (d + b) (W + a) θ := by
  have hdb : 0 < d + b := add_pos_of_nonneg_of_pos hd hb
  have hWa : 0 < W + a := add_pos_of_nonneg_of_pos hW ha
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [inverseGammaPDFReal_of_nonpos hθ, inverseGammaPDFReal_of_nonpos hθ, zero_mul, mul_zero]
  · rw [ite_eq_left hθ, inverseGammaPDFReal_of_pos hb ha hθ,
      inverseGammaPDFReal_of_pos hdb hWa hθ]
    have hpow : θ ^ (-b - 1) * θ ^ (-d) = θ ^ (-(d + b) - 1) := by
      rw [← Real.rpow_add hθ]; congr 1; ring
    have hexp : Real.exp (-a / θ) * Real.exp (-W / θ) = Real.exp (-(W + a) / θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hG : Real.Gamma (d + b) ≠ 0 := (Real.Gamma_pos_of_pos hdb).ne'
    have hpowWa : (W + a) ^ (d + b) ≠ 0 := (Real.rpow_pos_of_pos hWa _).ne'
    calc (a ^ b / Real.Gamma b * θ ^ (-b - 1) * Real.exp (-a / θ)) * (θ ^ (-d) * Real.exp (-W / θ))
        = a ^ b / Real.Gamma b *
            ((θ ^ (-b - 1) * θ ^ (-d)) * (Real.exp (-a / θ) * Real.exp (-W / θ))) := by ring
      _ = a ^ b / Real.Gamma b * (θ ^ (-(d + b) - 1) * Real.exp (-(W + a) / θ)) := by
          rw [hpow, hexp]
      _ = (a ^ b / Real.Gamma b * (Real.Gamma (d + b) / (W + a) ^ (d + b))) *
            ((W + a) ^ (d + b) / Real.Gamma (d + b) * θ ^ (-(d + b) - 1) *
              Real.exp (-(W + a) / θ)) := by field_simp [hG, hpowWa]

/-- Natural-count specialization of
`Papers.arxiv_2311_16693.conjugate_inverseGamma_exp_likelihood`
with `d : ℕ`, inverse-power likelihood `(θ ^ d)⁻¹`, and `W = d * mle` for `0 ≤ mle`. -/
theorem conjugate_inverseGamma_nat_exp_likelihood {b a mle : ℝ} (d : ℕ)
    (hb : 0 < b) (ha : 0 < a) (hmle : 0 ≤ mle) (θ : ℝ) :
    TauCeti.Probability.inverseGammaPDFReal b a θ *
        ((θ ^ d)⁻¹ * Real.exp (-((d : ℝ) * mle) / θ)) =
      (a ^ b / Real.Gamma b *
          (Real.Gamma ((d : ℝ) + b) / ((d : ℝ) * mle + a) ^ ((d : ℝ) + b))) *
        TauCeti.Probability.inverseGammaPDFReal ((d : ℝ) + b) ((d : ℝ) * mle + a) θ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hW : (0 : ℝ) ≤ (d : ℝ) * mle := mul_nonneg hd hmle
  have hmain := conjugate_inverseGamma_exp_likelihood hb ha hd hW θ
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [inverseGammaPDFReal_of_nonpos hθ, inverseGammaPDFReal_of_nonpos hθ, zero_mul, mul_zero]
  · rw [ite_eq_left hθ, Real.rpow_neg hθ.le, Real.rpow_natCast] at hmain
    exact hmain

/-- The normalized posterior measure built from `InvGamma(b, a)` and the censored exponential
likelihood `if 0 < θ then θ ^ (-d) * exp (-W / θ) else 0` equals
`TauCeti.Probability.inverseGammaMeasure (d + b) (W + a)`. -/
theorem posterior_withDensity_inverseGamma {b a d W : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hd : 0 ≤ d) (hW : 0 ≤ W) :
    let lik : ℝ → ℝ := fun θ ↦ if 0 < θ then θ ^ (-d) * Real.exp (-W / θ) else 0
    volume.withDensity (fun θ ↦ ENNReal.ofReal
        (lik θ * TauCeti.Probability.inverseGammaPDFReal b a θ /
          ∫ t, lik t * TauCeti.Probability.inverseGammaPDFReal b a t)) =
      TauCeti.Probability.inverseGammaMeasure (d + b) (W + a) := by
  intro lik
  have hdb : 0 < d + b := add_pos_of_nonneg_of_pos hd hb
  have hWa : 0 < W + a := add_pos_of_nonneg_of_pos hW ha
  set Zconst : ℝ := a ^ b / Real.Gamma b * (Real.Gamma (d + b) / (W + a) ^ (d + b))
  have hZconst_pos : 0 < Zconst :=
    mul_pos (div_pos (Real.rpow_pos_of_pos ha _) (Real.Gamma_pos_of_pos hb))
      (div_pos (Real.Gamma_pos_of_pos hdb) (Real.rpow_pos_of_pos hWa _))
  have hprod : (fun θ ↦ lik θ * TauCeti.Probability.inverseGammaPDFReal b a θ) =
      fun θ ↦ Zconst * TauCeti.Probability.inverseGammaPDFReal (d + b) (W + a) θ := by
    ext θ; rw [mul_comm (lik θ), conjugate_inverseGamma_exp_likelihood hb ha hd hW θ]
  have hint_ig_eq_one : ∫ t, TauCeti.Probability.inverseGammaPDFReal (d + b) (W + a) t = 1 := by
    have hlint : ∫⁻ t, inverseGammaPDF (d + b) (W + a) t = 1 := by
      have hp := isProbabilityMeasure_inverseGammaMeasure hdb hWa
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← inverseGammaMeasure_eq_withDensity (d + b) (W + a), measure_univ]
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall (inverseGammaPDFReal_nonneg (d + b) (W + a)))
      (measurable_inverseGammaPDFReal (d + b) (W + a)).aestronglyMeasurable]
    simp_rw [← inverseGammaPDF_eq_ofReal]
    rw [hlint, ENNReal.toReal_one]
  have hZ_eq : ∫ t, lik t * TauCeti.Probability.inverseGammaPDFReal b a t = Zconst := by
    rw [hprod, integral_const_mul, hint_ig_eq_one, mul_one]
  rw [inverseGammaMeasure_eq_withDensity (d + b) (W + a)]
  congr 1
  ext θ
  rw [hZ_eq, congr_fun hprod θ, mul_div_cancel_left₀ _ hZconst_pos.ne',
    inverseGammaPDF_eq_ofReal]

/-- Repaired chi-squared posterior bridge (line 151 of the paper): if `ϑ ∼ InvGamma(d + b, r)`
with `0 < b`, `0 ≤ d`, and `0 < r`, then `2 * r / ϑ ∼ χ²_{2 * (d + b)}` (not `χ²_{2 * (b + a)}`).
-/
theorem inverseGammaMeasure_chiSquared_bridge {b d r : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (hr : 0 < r) :
    (TauCeti.Probability.inverseGammaMeasure (d + b) r).map (fun θ ↦ 2 * r / θ) =
      TauCeti.Probability.chiSquaredMeasure (2 * (d + b)) := by
  have hdb : 0 < d + b := add_pos_of_nonneg_of_pos hd hb
  have hcomp : (fun θ : ℝ ↦ 2 * r / θ) ∘ Inv.inv = fun x : ℝ ↦ (2 * r) * x := by
    ext x; simp [div_eq_mul_inv]
  rw [inverseGammaMeasure_of_pos hdb hr, Measure.map_map (by fun_prop) measurable_inv, hcomp,
    gammaMeasure_map_const_mul (by positivity : 0 < 2 * r),
    chiSquaredMeasure_eq_gammaMeasure (by positivity : 0 < 2 * (d + b))]
  congr 1
  · ring
  · field_simp [hr.ne']

/-- Pushing `InvGamma(d + b, r)` forward by `θ ↦ r / θ` gives `Gamma(d + b, 1)`. -/
theorem inverseGammaMeasure_div_eq_gammaMeasure {b d r : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (hr : 0 < r) :
    (TauCeti.Probability.inverseGammaMeasure (d + b) r).map (fun θ ↦ r / θ) =
      ProbabilityTheory.gammaMeasure (d + b) 1 := by
  have hdb : 0 < d + b := add_pos_of_nonneg_of_pos hd hb
  have hcomp : (fun θ : ℝ ↦ r / θ) ∘ Inv.inv = fun x : ℝ ↦ r * x := by
    ext x; simp [div_eq_mul_inv]
  rw [inverseGammaMeasure_of_pos hdb hr, Measure.map_map (by fun_prop) measurable_inv, hcomp,
    gammaMeasure_map_const_mul hr, div_self hr.ne']

/-- Halving a chi-squared law with `2 * α` (`0 < α`) degrees of freedom yields `Gamma(α, 1)`. -/
theorem chiSquaredMeasure_div_two_eq_gammaMeasure {α : ℝ} (hα : 0 < α) :
    (TauCeti.Probability.chiSquaredMeasure (2 * α)).map (· / 2) =
      ProbabilityTheory.gammaMeasure α 1 := by
  have hfun : (fun x : ℝ ↦ x / 2) = ((1 / 2 : ℝ) * ·) := by ext x; ring
  rw [chiSquaredMeasure_eq_gammaMeasure (by positivity : 0 < 2 * α), hfun,
    gammaMeasure_map_const_mul one_half_pos, div_self one_half_pos.ne']
  congr 1
  ring

/-- Repaired half-chi-squared bridge (line 151): pushing `InvGamma(d + b, r)` forward by
`θ ↦ r / θ` equals `χ²_{2 * (d + b)} / 2`. -/
theorem inverseGammaMeasure_div_eq_chiSquared_div_two {b d r : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (hr : 0 < r) :
    (TauCeti.Probability.inverseGammaMeasure (d + b) r).map (fun θ ↦ r / θ) =
      (TauCeti.Probability.chiSquaredMeasure (2 * (d + b))).map (· / 2) := by
  have hdb : 0 < d + b := add_pos_of_nonneg_of_pos hd hb
  rw [inverseGammaMeasure_div_eq_gammaMeasure hb hd hr,
    chiSquaredMeasure_div_two_eq_gammaMeasure hdb]

/-- Closed-form SEL Bayesian estimator of `ϑ` under `InvGamma(b, a)` prior (Eq. (9)):
`(d * mle + a) / (d + b - 1)`. -/
def selHybridEstimate (d a b mle : ℝ) : ℝ := (d * mle + a) / (d + b - 1)

/-- Unfolding equation for `Papers.arxiv_2311_16693.selHybridEstimate`. -/
lemma selHybridEstimate_def (d a b mle : ℝ) :
    selHybridEstimate d a b mle = (d * mle + a) / (d + b - 1) := rfl

/-- Positivity of `Papers.arxiv_2311_16693.selHybridEstimate` when `0 < d * mle + a` and `1 < d +
b`.
-/
lemma selHybridEstimate_pos {d a b mle : ℝ} (hr : 0 < d * mle + a) (hdb : 1 < d + b) :
    0 < selHybridEstimate d a b mle :=
  div_pos hr (sub_pos.mpr hdb)

/-- Exact posterior mean formula (Eq. (9)): when `0 < d * mle + a` and `1 < d + b`, the mean
of `InvGamma(d + b, d * mle + a)` equals `selHybridEstimate d a b mle`. -/
theorem selHybridEstimate_eq_integral_inverseGamma {d a b mle : ℝ}
    (hr : 0 < d * mle + a) (hdb : 1 < d + b) :
    ∫ θ, θ ∂TauCeti.Probability.inverseGammaMeasure (d + b) (d * mle + a) =
      selHybridEstimate d a b mle := by
  rw [integral_id_inverseGammaMeasure hr hdb, selHybridEstimate_def]

/-- Squared-error Bayes optimality of `Papers.arxiv_2311_16693.selHybridEstimate` when `0 < d *
mle + a`
and `2 < d + b`. -/
theorem selHybridEstimate_optimal_sqErrorLoss {d a b mle : ℝ}
    (hr : 0 < d * mle + a) (hdb : 2 < d + b) (c : ℝ) :
    ∫ θ, sqErrorLoss θ (selHybridEstimate d a b mle)
        ∂TauCeti.Probability.inverseGammaMeasure (d + b) (d * mle + a) ≤
      ∫ θ, sqErrorLoss θ c
        ∂TauCeti.Probability.inverseGammaMeasure (d + b) (d * mle + a) := by
  have hpos : 0 < d + b := by linarith
  have hp : IsProbabilityMeasure (inverseGammaMeasure (d + b) (d * mle + a)) :=
    isProbabilityMeasure_inverseGammaMeasure hpos hr
  have hint2 : Integrable (fun θ : ℝ ↦ θ ^ 2) (inverseGammaMeasure (d + b) (d * mle + a)) :=
    (integrable_pow_inverseGammaMeasure_iff hpos hr 2).2 (by norm_num; exact hdb)
  have hLp : MemLp id 2 (inverseGammaMeasure (d + b) (d * mle + a)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (by simpa using hint2)
  have hest : selBayesEstimate (inverseGammaMeasure (d + b) (d * mle + a)) id =
      selHybridEstimate d a b mle := by
    rw [selBayesEstimate_def]
    exact selHybridEstimate_eq_integral_inverseGamma hr (by linarith)
  simpa only [id_eq, hest] using selBayesEstimate_le_sqErrorLoss hLp c

end ConjugateInverseGamma

/-! ### Source Discrepancy Counterexamples (Eq. (8) and Lines 151, 155) -/

section Errata

/-- Literal printed Eq. (8) of `main.tex` (line 148), which writes
a positive exponent `+(d * mle + a) / θ` in `exp` instead of `-(d * mle + a) / θ`. -/
def literalPosteriorPDF (d a b mle θ : ℝ) : ℝ :=
  if 0 < θ then
    (d * mle + a) ^ (d + b) / Real.Gamma (d + b) * θ ^ (-(d + b + 1)) *
      Real.exp ((d * mle + a) / θ)
  else 0

/-- Unfolding equation for `Papers.arxiv_2311_16693.literalPosteriorPDF`. -/
lemma literalPosteriorPDF_def (d a b mle θ : ℝ) :
    literalPosteriorPDF d a b mle θ = if 0 < θ then
      (d * mle + a) ^ (d + b) / Real.Gamma (d + b) * θ ^ (-(d + b + 1)) *
        Real.exp ((d * mle + a) / θ) else 0 := rfl

/-- Evaluation of `Papers.arxiv_2311_16693.literalPosteriorPDF` at a positive point `θ > 0`. -/
@[simp]
lemma literalPosteriorPDF_of_pos (d a b mle : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    literalPosteriorPDF d a b mle θ =
      (d * mle + a) ^ (d + b) / Real.Gamma (d + b) * θ ^ (-(d + b + 1)) *
        Real.exp ((d * mle + a) / θ) := ite_eq_left hθ

/-- `Papers.arxiv_2311_16693.literalPosteriorPDF` vanishes on the nonpositive half-line. -/
@[simp]
lemma literalPosteriorPDF_of_nonpos (d a b mle : ℝ) {θ : ℝ} (hθ : θ ≤ 0) :
    literalPosteriorPDF d a b mle θ = 0 := ite_eq_right (not_lt.mpr hθ)

/-- Erratum 1 counterexample (Eq. (8), line 148): the literal printed density with positive
exponential sign is not Lebesgue integrable on `(0, ∞)` whenever `0 < d + b` and
`0 < d * mle + a`. -/
theorem not_integrableOn_literalPosteriorPDF_Ioi {d a b mle : ℝ}
    (hdb : 0 < d + b) (hr : 0 < d * mle + a) :
    ¬ IntegrableOn (literalPosteriorPDF d a b mle) (Set.Ioi 0) := by
  intro hint
  have hIoo : IntegrableOn (literalPosteriorPDF d a b mle) (Set.Ioo 0 1) :=
    hint.mono_set Ioo_subset_Ioi_self
  set C : ℝ := (d * mle + a) ^ (d + b) / Real.Gamma (d + b)
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos hdb)
  have hdom : IntegrableOn (fun θ : ℝ ↦ C * θ ^ (-(d + b + 1))) (Set.Ioo 0 1) := by
    refine Integrable.mono' hIoo (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hexp : 1 ≤ Real.exp ((d * mle + a) / θ) := Real.one_le_exp (div_pos hr hθ0).le
    have hpow : 0 ≤ θ ^ (-(d + b + 1)) := Real.rpow_nonneg hθ0.le _
    rw [literalPosteriorPDF_of_pos _ _ _ _ hθ0, Real.norm_of_nonneg (mul_nonneg hC.le hpow)]
    calc
      C * θ ^ (-(d + b + 1)) = C * θ ^ (-(d + b + 1)) * 1 := by ring
      _ ≤ C * θ ^ (-(d + b + 1)) * Real.exp ((d * mle + a) / θ) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le hpow)
  have hpow_int : IntegrableOn (fun θ : ℝ ↦ θ ^ (-(d + b + 1))) (Set.Ioo 0 1) := by
    refine IntegrableOn.congr_fun (hdom.const_mul C⁻¹) (fun θ _ ↦ ?_) measurableSet_Ioo
    simp [inv_mul_cancel_left₀ hC.ne']
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hpow_int
  linarith

/-- Erratum 2 counterexample (line 151): `χ²_{2(b+a)}` and `χ²_{2(d+b)}` have distinct means
whenever `0 < b + a`, `0 < d + b`, and `d ≠ a`. -/
theorem chiSquaredMeasure_mean_ne_printed_line151 {a b d : ℝ}
    (hba : 0 < b + a) (hdb : 0 < d + b) (hne : d ≠ a) :
    ∫ x, x ∂TauCeti.Probability.chiSquaredMeasure (2 * (b + a)) ≠
      ∫ x, x ∂TauCeti.Probability.chiSquaredMeasure (2 * (d + b)) := by
  rw [integral_id_chiSquaredMeasure (by positivity : 0 ≤ 2 * (b + a)),
    integral_id_chiSquaredMeasure (by positivity : 0 ≤ 2 * (d + b))]
  intro heq
  apply hne
  linarith

/-- Erratum 2 measure-level separation: `χ²_{2(b+a)} ≠ χ²_{2(d+b)}` whenever `0 < b + a`,
`0 < d + b`, and `d ≠ a`. -/
theorem chiSquaredMeasure_ne_printed_line151 {a b d : ℝ}
    (hba : 0 < b + a) (hdb : 0 < d + b) (hne : d ≠ a) :
    TauCeti.Probability.chiSquaredMeasure (2 * (b + a)) ≠
      TauCeti.Probability.chiSquaredMeasure (2 * (d + b)) := by
  intro heq
  apply chiSquaredMeasure_mean_ne_printed_line151 hba hdb hne
  rw [heq]

/-- Concrete witness for Erratum 2 using the paper's Section 4 parameters `a = 1.25`, `b = 2.5`,
and `d = 9`: `2 * (b + a) = 7.5 ≠ 23 = 2 * (d + b)`. -/
theorem chiSquaredMeasure_mean_ne_printed_line151_example :
    ∫ x, x ∂TauCeti.Probability.chiSquaredMeasure (2 * (2.5 + 1.25)) ≠
      ∫ x, x ∂TauCeti.Probability.chiSquaredMeasure (2 * (9 + 2.5)) :=
  chiSquaredMeasure_mean_ne_printed_line151 (by norm_num) (by norm_num) (by norm_num)

/-- Erratum 3 counterexample (line 155, part 1): setting `a = b = 0` in Eq. (9) gives
`d * mle / (d - 1) ≠ mle` whenever `1 < d` and `mle ≠ 0`. -/
theorem selHybridEstimate_noninformative_ne_mle {d mle : ℝ} (hd : 1 < d) (hmle : mle ≠ 0) :
    selHybridEstimate d 0 0 mle ≠ mle := by
  rw [selHybridEstimate_def]
  have hd1 : d - 1 ≠ 0 := by linarith
  intro h
  rw [add_zero, add_zero, div_eq_iff hd1] at h
  have : mle = 0 := by linarith
  exact hmle this

/-- Erratum 3 counterexample (line 155, part 2): when `a = b = 0` and `d = 1`, the posterior
`InvGamma(1, mle)` for `0 < mle` has no finite mean. -/
theorem not_integrable_id_inverseGammaMeasure_one {mle : ℝ} (hmle : 0 < mle) :
    ¬ Integrable id (TauCeti.Probability.inverseGammaMeasure 1 mle) :=
  not_integrable_id_inverseGammaMeasure one_pos hmle le_rfl

end Errata

/-! ### Linex Loss, Exact Bayes Optimality, and Lindley's Approximation (Eqs. (10)--(14)) -/

section LinexLoss

/-- Linear-exponential (Linex) asymmetric loss function
`l₂(η, ηHat) = exp (c * (ηHat - η)) - c * (ηHat - η) - 1` (Eq. (10)). -/
def linexLoss (c η ηHat : ℝ) : ℝ := Real.exp (c * (ηHat - η)) - c * (ηHat - η) - 1

/-- Unfolding equation for `Papers.arxiv_2311_16693.linexLoss`. -/
lemma linexLoss_def (c η ηHat : ℝ) :
    linexLoss c η ηHat = Real.exp (c * (ηHat - η)) - c * (ηHat - η) - 1 := rfl

/-- Linex loss vanishes when the estimate equals the parameter. -/
@[simp, grind =]
lemma linexLoss_self (c η : ℝ) : linexLoss c η η = 0 := by simp [linexLoss_def]

/-- Linex loss degenerates to zero when `c = 0`. -/
@[simp, grind =]
lemma linexLoss_zero_left (η ηHat : ℝ) : linexLoss 0 η ηHat = 0 := by simp [linexLoss_def]

/-- Linex loss is nonnegative for every `c`, `η`, and `ηHat`. -/
lemma linexLoss_nonneg (c η ηHat : ℝ) : 0 ≤ linexLoss c η ηHat := by
  rw [linexLoss_def]; linarith [Real.add_one_le_exp (c * (ηHat - η))]

/-- For nonzero `c`, Linex loss vanishes if and only if the estimate equals the parameter. -/
lemma linexLoss_eq_zero_iff {c : ℝ} (hc : c ≠ 0) (η ηHat : ℝ) :
    linexLoss c η ηHat = 0 ↔ ηHat = η := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  have hlt := Real.add_one_lt_exp (mul_ne_zero hc (sub_ne_zero.mpr hne))
  rw [linexLoss_def] at h; linarith

/-- For nonzero `c`, Linex loss is strictly positive if and only if `ηHat ≠ η`. -/
lemma linexLoss_pos_iff {c : ℝ} (hc : c ≠ 0) (η ηHat : ℝ) :
    0 < linexLoss c η ηHat ↔ ηHat ≠ η := by
  rw [lt_iff_le_and_ne, and_iff_right (linexLoss_nonneg c η ηHat), ne_comm, ne_eq,
    linexLoss_eq_zero_iff hc]

private lemma exp_neg_one_lt_exp_one_sub_two : Real.exp (-1) < Real.exp 1 - 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  have hval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_lb : (8 / 3 : ℝ) ≤ Real.exp 1 := hval ▸ hsum
  have hexp_inv : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg 1, inv_eq_one_div]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8 / 3) hexp_lb]
  linarith

/-- Directional asymmetry for `c < 0` (`c = -1`): underestimating by `1` is strictly more
costly than overestimating by `1`. -/
theorem linexLoss_neg_asymmetry : linexLoss (-1) 0 1 < linexLoss (-1) 1 0 := by
  simp only [linexLoss_def]
  have h1 : Real.exp (-1 * (1 - 0)) - -1 * (1 - 0) - 1 = Real.exp (-1) := by ring_nf
  have h2 : Real.exp (-1 * (0 - 1)) - -1 * (0 - 1) - 1 = Real.exp 1 - 2 := by ring_nf
  rw [h1, h2]; exact exp_neg_one_lt_exp_one_sub_two

/-- Directional asymmetry for `c > 0` (`c = 1`): overestimating by `1` is strictly more costly
than underestimating by `1`. -/
theorem linexLoss_pos_asymmetry : linexLoss 1 1 0 < linexLoss 1 0 1 := by
  simp only [linexLoss_def]
  have h1 : Real.exp (1 * (0 - 1)) - 1 * (0 - 1) - 1 = Real.exp (-1) := by ring_nf
  have h2 : Real.exp (1 * (1 - 0)) - 1 * (1 - 0) - 1 = Real.exp 1 - 2 := by ring_nf
  rw [h1, h2]; exact exp_neg_one_lt_exp_one_sub_two

/-- Bayes estimator of `g` under Linex loss with parameter `c` and posterior measure `ν`
(Eqs. (11), (13)): `-(1 / c) * Real.log (∫ θ, Real.exp (-c * g θ) ∂ν)`. -/
def linexBayesEstimate (ν : Measure ℝ) (c : ℝ) (g : ℝ → ℝ) : ℝ :=
  -(1 / c) * Real.log (∫ θ, Real.exp (-c * g θ) ∂ν)

/-- Unfolding equation for `Papers.arxiv_2311_16693.linexBayesEstimate`. -/
lemma linexBayesEstimate_def (ν : Measure ℝ) (c : ℝ) (g : ℝ → ℝ) :
    linexBayesEstimate ν c g = -(1 / c) * Real.log (∫ θ, Real.exp (-c * g θ) ∂ν) := rfl

/-- Under a probability measure and `c ≠ 0`, the Linex Bayes estimator of a constant is itself. -/
@[simp]
lemma linexBayesEstimate_const (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) (k : ℝ) :
    linexBayesEstimate ν c (fun _ ↦ k) = k := by
  rw [linexBayesEstimate_def, integral_const, probReal_univ, one_smul, Real.log_exp]
  field_simp [hc]

/-- Ratio representation of the Linex Bayes estimator (Eqs. (11)--(12)) for a posterior formed
from nonnegative measurable likelihood `lik` and prior density `ρ` with `0 < ∫ θ, lik θ * ρ θ`.
-/
theorem linexBayesEstimate_withDensity_div {lik ρ g : ℝ → ℝ}
    (hlik : Measurable lik) (hlik0 : ∀ θ, 0 ≤ lik θ) (hρ : Measurable ρ) (hρ0 : ∀ θ, 0 ≤ ρ θ)
    (hZ : 0 < ∫ θ, lik θ * ρ θ) (c : ℝ) :
    linexBayesEstimate
        (volume.withDensity fun θ ↦ ENNReal.ofReal (lik θ * ρ θ / ∫ t, lik t * ρ t)) c g =
      -(1 / c) * Real.log ((∫ θ, Real.exp (-c * g θ) * (lik θ * ρ θ)) / (∫ θ, lik θ * ρ θ)) := by
  rw [linexBayesEstimate_def]
  congr 2
  simpa only [selBayesEstimate_def] using
    selBayesEstimate_withDensity_div hlik hlik0 hρ hρ0 hZ (g := fun θ ↦ Real.exp (-c * g θ))

private lemma integral_linexLoss_eq_closed {ν : Measure ℝ} [IsProbabilityMeasure ν] (c : ℝ)
    {g : ℝ → ℝ} (hg : Integrable g ν) (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν)
    (y : ℝ) :
    ∫ θ, linexLoss c (g θ) y ∂ν =
      Real.exp (c * y) * (∫ θ, Real.exp (-c * g θ) ∂ν) + c * (∫ θ, g θ ∂ν) - c * y - 1 := by
  have hpt : (fun θ ↦ linexLoss c (g θ) y) = fun θ ↦
      Real.exp (c * y) * Real.exp (-c * g θ) + c * g θ + (-c * y - 1) := by
    ext θ; rw [linexLoss_def]
    have hexp_split : Real.exp (c * (y - g θ)) = Real.exp (c * y) * Real.exp (-c * g θ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]; ring
  have h1 : Integrable (fun θ ↦ Real.exp (c * y) * Real.exp (-c * g θ)) ν := hexp.const_mul _
  have h2 : Integrable (fun θ ↦ c * g θ) ν := hg.const_mul c
  have h12 : Integrable (fun θ ↦ Real.exp (c * y) * Real.exp (-c * g θ) + c * g θ) ν := h1.add h2
  rw [hpt, integral_add h12 (integrable_const _), integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- Excess Linex risk identity: for `c ≠ 0` and integrable `g` and `exp (-c * g)`, the expected
Linex loss at `ηHat` decomposes as the minimum risk at `linexBayesEstimate ν c g` plus
`linexLoss c (linexBayesEstimate ν c g) ηHat`. -/
theorem integral_linexLoss_eq_add_linexLoss {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν) (ηHat : ℝ) :
    ∫ θ, linexLoss c (g θ) ηHat ∂ν =
      ∫ θ, linexLoss c (g θ) (linexBayesEstimate ν c g) ∂ν +
        linexLoss c (linexBayesEstimate ν c g) ηHat := by
  set m := ∫ θ, Real.exp (-c * g θ) ∂ν
  set ηStar := linexBayesEstimate ν c g
  have hm_pos : 0 < m := by
    rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le) hexp]
    have hsupp : Function.support (fun θ ↦ Real.exp (-c * g θ)) = Set.univ := by ext θ; simp
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hcη : c * ηStar = -Real.log m := by
    rw [show ηStar = -(1 / c) * Real.log m from rfl]; field_simp [hc]
  have hexp_star : Real.exp (c * ηStar) = m⁻¹ := by rw [hcη, Real.exp_neg, Real.exp_log hm_pos]
  have hm_eq : m = Real.exp (-c * ηStar) := by
    rw [show -c * ηStar = -(c * ηStar) by ring, hcη, neg_neg, Real.exp_log hm_pos]
  rw [integral_linexLoss_eq_closed c hg hexp ηHat,
    integral_linexLoss_eq_closed c hg hexp ηStar, linexLoss_def]
  have hstar_term : Real.exp (c * ηStar) * m = 1 := by rw [hexp_star, inv_mul_cancel₀ hm_pos.ne']
  have hhat_term : Real.exp (c * ηHat) * m = Real.exp (c * (ηHat - ηStar)) := by
    rw [hm_eq, ← Real.exp_add]; congr 1; ring
  rw [hstar_term, hhat_term]; ring

/-- Non-strict optimality of `Papers.arxiv_2311_16693.linexBayesEstimate`: for `c ≠ 0` and
integrable
`g` and `exp (-c * g)`, `linexBayesEstimate ν c g` minimizes expected Linex loss. -/
theorem linexBayesEstimate_le_linexLoss {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν) (ηHat : ℝ) :
    ∫ θ, linexLoss c (g θ) (linexBayesEstimate ν c g) ∂ν ≤
      ∫ θ, linexLoss c (g θ) ηHat ∂ν := by
  rw [integral_linexLoss_eq_add_linexLoss hc hg hexp ηHat]
  linarith [linexLoss_nonneg c (linexBayesEstimate ν c g) ηHat]

/-- Unique Bayes optimality of `Papers.arxiv_2311_16693.linexBayesEstimate`: for `c ≠ 0` and
integrable `g` and `exp (-c * g)` under a probability measure `ν`, `linexBayesEstimate ν c g`
uniquely minimizes `ηHat ↦ ∫ θ, linexLoss c (g θ) ηHat ∂ν` (strictly for
`ηHat ≠ linexBayesEstimate ν c g`). -/
theorem linexBayesEstimate_optimal {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν) :
    (∀ ηHat : ℝ,
      ∫ θ, linexLoss c (g θ) (linexBayesEstimate ν c g) ∂ν ≤
        ∫ θ, linexLoss c (g θ) ηHat ∂ν) ∧
    (∀ ηHat : ℝ, ηHat ≠ linexBayesEstimate ν c g →
      ∫ θ, linexLoss c (g θ) (linexBayesEstimate ν c g) ∂ν <
        ∫ θ, linexLoss c (g θ) ηHat ∂ν) := by
  refine ⟨linexBayesEstimate_le_linexLoss hc hg hexp, fun ηHat hne ↦ ?_⟩
  rw [integral_linexLoss_eq_add_linexLoss hc hg hexp ηHat]
  linarith [(linexLoss_pos_iff hc (linexBayesEstimate ν c g) ηHat).mpr hne]

/-- Uniqueness of the Linex Bayes estimator from non-strict optimality. -/
theorem eq_linexBayesEstimate_of_linexLoss_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} (hg : Integrable g ν)
    (hexp : Integrable (fun θ ↦ Real.exp (-c * g θ)) ν) {ηHat : ℝ}
    (hle : ∀ d : ℝ, ∫ θ, linexLoss c (g θ) ηHat ∂ν ≤ ∫ θ, linexLoss c (g θ) d ∂ν) :
    ηHat = linexBayesEstimate ν c g := by
  by_contra hne
  exact absurd (hle (linexBayesEstimate ν c g))
    (not_le.mpr ((linexBayesEstimate_optimal hc hg hexp).2 ηHat hne))

/-- For `0 ≤ c`, `θ ↦ exp (-c * θ)` is integrable under `InvGamma(d + b, r)`. -/
theorem integrable_exp_neg_inverseGamma_of_nonneg {d b r c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun θ ↦ Real.exp (-c * θ))
      (TauCeti.Probability.inverseGammaMeasure (d + b) r) :=
  integrable_exp_mul_inverseGammaMeasure (neg_nonpos.mpr hc)

/-- For `c < 0`, `θ ↦ exp (-c * θ)` is not integrable under `InvGamma(d + b, r)` (`0 < d + b`,
`0 < r`), because the inverted-gamma law has a heavy polynomial right tail while `-c > 0`. -/
theorem not_integrable_exp_neg_inverseGamma_of_neg {d b r c : ℝ}
    (hdb : 0 < d + b) (hr : 0 < r) (hc : c < 0) :
    ¬ Integrable (fun θ ↦ Real.exp (-c * θ))
      (TauCeti.Probability.inverseGammaMeasure (d + b) r) :=
  not_integrable_exp_mul_inverseGammaMeasure hdb hr (neg_pos.mpr hc)

/-! ### Lindley's Approximation under Linex Loss (Eq. (14)) -/

/-- Lindley's approximate Bayesian estimator of `ϑ` under Linex loss and `InvGamma(b, a)` prior
(Eq. (14)): `mle - (1 / c) * log (1 + (c / (2 * d)) * (c * mle² - 2 * a + 2 * mle * (b - 1)))`.
-/
def lindleyLinexEstimate (d a b c mle : ℝ) : ℝ :=
  mle - (1 / c) * Real.log (1 + (c / (2 * d)) * (c * mle ^ 2 - 2 * a + 2 * mle * (b - 1)))

/-- Unfolding equation for `Papers.arxiv_2311_16693.lindleyLinexEstimate`. -/
lemma lindleyLinexEstimate_def (d a b c mle : ℝ) :
    lindleyLinexEstimate d a b c mle =
      mle - (1 / c) * Real.log (1 + (c / (2 * d)) * (c * mle ^ 2 - 2 * a + 2 * mle * (b - 1))) :=
  rfl

/-- One-parameter Lindley (1980) expansion for the posterior expectation of `u(θ)` around the
MLE (`ℓ'(mle) = 0`), given `u₀ = u(mle)`, `u₁ = u'(mle)`, `u₂ = u''(mle)`, `ρ₁ = (log ρ)'(mle)`,
`l₂ = ℓ''(mle)`, and `l₃ = ℓ'''(mle)`. -/
def lindleyApprox (u₀ u₁ u₂ ρ₁ l₂ l₃ : ℝ) : ℝ :=
  u₀ + (1 / 2 : ℝ) * (u₂ + 2 * u₁ * ρ₁) * (-l₂)⁻¹ + (1 / 2 : ℝ) * u₁ * l₃ * ((-l₂)⁻¹) ^ 2

/-- Unfolding equation for `Papers.arxiv_2311_16693.lindleyApprox`. -/
lemma lindleyApprox_def (u₀ u₁ u₂ ρ₁ l₂ l₃ : ℝ) :
    lindleyApprox u₀ u₁ u₂ ρ₁ l₂ l₃ =
      u₀ + (1 / 2 : ℝ) * (u₂ + 2 * u₁ * ρ₁) * (-l₂)⁻¹ +
        (1 / 2 : ℝ) * u₁ * l₃ * ((-l₂)⁻¹) ^ 2 := rfl

/-- First derivative of the log-likelihood `ℓ(θ) = -d * log θ - d * mle / θ` away from `0`. -/
theorem hasDerivAt_expLogLik {d mle θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun t ↦ -d * Real.log t - d * mle / t) (-d / θ + d * mle / θ ^ 2) θ := by
  have h1 : HasDerivAt (fun t ↦ -d * Real.log t) (-d * θ⁻¹) θ :=
    (Real.hasDerivAt_log hθ).const_mul (-d)
  have h2 : HasDerivAt (fun t ↦ d * mle / t) (d * mle * -(θ ^ 2)⁻¹) θ := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hθ).const_mul (d * mle)
  convert h1.sub h2 using 1
  ring

/-- The log-likelihood derivative vanishes at `θ = mle` (`mle ≠ 0`). -/
theorem hasDerivAt_expLogLik_at_mle {d mle : ℝ} (hmle : mle ≠ 0) :
    HasDerivAt (fun t ↦ -d * Real.log t - d * mle / t) 0 mle := by
  have h := hasDerivAt_expLogLik (d := d) (mle := mle) hmle
  have hzero : -d / mle + d * mle / mle ^ 2 = 0 := by field_simp [hmle]; ring
  rwa [hzero] at h

private lemma hasDerivAt_inv_pow_nat (n : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ n)⁻¹) (-(n : ℝ) * θ ^ (n - 1) / (θ ^ n) ^ 2) θ := by
  simpa only [neg_mul] using (hasDerivAt_pow n θ).fun_inv (pow_ne_zero n hθ)

/-- Second derivative of the log-likelihood: `ℓ''(θ) = d / θ² - 2 * d * mle / θ³` for `θ ≠ 0`.
-/
theorem hasDerivAt_expLogLikDeriv1 {d mle θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun t ↦ -d / t + d * mle / t ^ 2) (d / θ ^ 2 - 2 * d * mle / θ ^ 3) θ := by
  have h1 : HasDerivAt (fun t ↦ -d / t) (-d * -(θ ^ 2)⁻¹) θ := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hθ).const_mul (-d)
  have h2 : HasDerivAt (fun t ↦ d * mle / t ^ 2)
      (d * mle * (-((2 : ℕ) : ℝ) * θ ^ (2 - 1) / (θ ^ 2) ^ 2)) θ := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv_pow_nat 2 hθ).const_mul (d * mle)
  convert h1.add h2 using 1
  field_simp [hθ]
  ring

/-- Second derivative of the log-likelihood at `θ = mle`: `ℓ''(mle) = -d / mle²`. -/
theorem hasDerivAt_expLogLikDeriv1_at_mle {d mle : ℝ} (hmle : mle ≠ 0) :
    HasDerivAt (fun t ↦ -d / t + d * mle / t ^ 2) (-d / mle ^ 2) mle := by
  have h := hasDerivAt_expLogLikDeriv1 (d := d) (mle := mle) hmle
  have hval : d / mle ^ 2 - 2 * d * mle / mle ^ 3 = -d / mle ^ 2 := by field_simp [hmle]; ring
  rwa [hval] at h

/-- Third derivative of the log-likelihood: `ℓ'''(θ) = -2 * d / θ³ + 6 * d * mle / θ⁴` for
`θ ≠ 0`. -/
theorem hasDerivAt_expLogLikDeriv2 {d mle θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun t ↦ d / t ^ 2 - 2 * d * mle / t ^ 3)
      (-2 * d / θ ^ 3 + 6 * d * mle / θ ^ 4) θ := by
  have h1 : HasDerivAt (fun t ↦ d / t ^ 2)
      (d * (-((2 : ℕ) : ℝ) * θ ^ (2 - 1) / (θ ^ 2) ^ 2)) θ := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv_pow_nat 2 hθ).const_mul d
  have h2 : HasDerivAt (fun t ↦ 2 * d * mle / t ^ 3)
      (2 * d * mle * (-((3 : ℕ) : ℝ) * θ ^ (3 - 1) / (θ ^ 3) ^ 2)) θ := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv_pow_nat 3 hθ).const_mul (2 * d * mle)
  convert h1.sub h2 using 1
  field_simp [hθ]
  ring

/-- Third derivative of the log-likelihood at `θ = mle`: `ℓ'''(mle) = 4 * d / mle³`. -/
theorem hasDerivAt_expLogLikDeriv2_at_mle {d mle : ℝ} (hmle : mle ≠ 0) :
    HasDerivAt (fun t ↦ d / t ^ 2 - 2 * d * mle / t ^ 3) (4 * d / mle ^ 3) mle := by
  have h := hasDerivAt_expLogLikDeriv2 (d := d) (mle := mle) hmle
  have hval : -2 * d / mle ^ 3 + 6 * d * mle / mle ^ 4 = 4 * d / mle ^ 3 := by
    field_simp [hmle]; ring
  rwa [hval] at h

/-- Derivative of the log-prior `log (inverseGammaPDFReal b a θ)` on `θ > 0`:
`ρ₁(θ) = -(b + 1) / θ + a / θ²`. -/
theorem hasDerivAt_log_inverseGammaPDFReal {b a θ : ℝ} (hb : 0 < b) (ha : 0 < a) (hθ : 0 < θ) :
    HasDerivAt (fun t ↦ Real.log (TauCeti.Probability.inverseGammaPDFReal b a t))
      (-(b + 1) / θ + a / θ ^ 2) θ := by
  have hc_pos : 0 < a ^ b / Real.Gamma b :=
    div_pos (Real.rpow_pos_of_pos ha _) (Real.Gamma_pos_of_pos hb)
  have hev : (fun t ↦ Real.log (TauCeti.Probability.inverseGammaPDFReal b a t)) =ᶠ[𝓝 θ]
      fun t ↦ Real.log (a ^ b / Real.Gamma b) + (-b - 1) * Real.log t + (-a * t⁻¹) := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    have hpow_pos : 0 < t ^ (-b - 1) := Real.rpow_pos_of_pos ht _
    have hexp_pos : 0 < Real.exp (-a / t) := Real.exp_pos _
    rw [inverseGammaPDFReal_of_pos hb ha ht,
      Real.log_mul (mul_pos hc_pos hpow_pos).ne' hexp_pos.ne',
      Real.log_mul hc_pos.ne' hpow_pos.ne', Real.log_rpow ht, Real.log_exp]
    ring
  have h1 : HasDerivAt (fun _ : ℝ ↦ Real.log (a ^ b / Real.Gamma b)) 0 θ := hasDerivAt_const θ _
  have h2 : HasDerivAt (fun t ↦ (-b - 1) * Real.log t) ((-b - 1) * θ⁻¹) θ :=
    (Real.hasDerivAt_log hθ.ne').const_mul (-b - 1)
  have h3 : HasDerivAt (fun t ↦ -a * t⁻¹) (-a * -(θ ^ 2)⁻¹) θ :=
    (hasDerivAt_inv hθ.ne').const_mul (-a)
  refine (((h1.add h2).add h3).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- First derivative of `u(θ) = exp (-c * θ)`: `u'(θ) = -c * exp (-c * θ)`. -/
theorem hasDerivAt_exp_neg_mul (c θ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-c * t)) (-c * Real.exp (-c * θ)) θ := by
  have hlin : HasDerivAt (fun t ↦ -c * t) (-c) θ := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul (-c)
  convert hlin.exp using 1
  ring

/-- Second derivative of `u(θ) = exp (-c * θ)`: `u''(θ) = c² * exp (-c * θ)`. -/
theorem hasDerivAt_deriv_exp_neg_mul (c θ : ℝ) :
    HasDerivAt (fun t ↦ -c * Real.exp (-c * t)) (c ^ 2 * Real.exp (-c * θ)) θ := by
  convert (hasDerivAt_exp_neg_mul c θ).const_mul (-c) using 1
  ring

/-- Algebraic Lindley expansion identity for `u(θ) = exp (-c * θ)`: plugging in the exact
derivatives at `mle` yields
`exp (-c * mle) * (1 + (c / (2 * d)) * (c * mle² - 2 * a + 2 * mle * (b - 1)))`. -/
theorem lindley_exp_neg_approx_formula {d a b c mle : ℝ} (hd : d ≠ 0) (hmle : mle ≠ 0) :
    lindleyApprox (Real.exp (-c * mle)) (-c * Real.exp (-c * mle))
        (c ^ 2 * Real.exp (-c * mle)) (-(b + 1) / mle + a / mle ^ 2)
        (-d / mle ^ 2) (4 * d / mle ^ 3) =
      Real.exp (-c * mle) *
        (1 + (c / (2 * d)) * (c * mle ^ 2 - 2 * a + 2 * mle * (b - 1))) := by
  rw [lindleyApprox_def]
  field_simp [hd, hmle]
  ring

/-- Connecting the calculus derivatives of `ℓ(θ)`, `log ρ(θ)`, and `u(θ) = exp (-c * θ)` via
`Papers.arxiv_2311_16693.lindleyApprox` and `-(1 / c) * Real.log (...)` recovers Eq. (14)
(`Papers.arxiv_2311_16693.lindleyLinexEstimate`) whenever `1 + (c / (2 * d)) * (...) > 0`. -/
theorem lindleyLinexEstimate_eq_neg_div_log_lindleyApprox {d a b c mle : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hmle : 0 < mle) (hb : 0 < b) (ha : 0 < a)
    (hpos : 0 < 1 + (c / (2 * d)) * (c * mle ^ 2 - 2 * a + 2 * mle * (b - 1))) :
    -(1 / c) * Real.log (lindleyApprox (Real.exp (-c * mle))
        (deriv (fun t ↦ Real.exp (-c * t)) mle)
        (deriv (fun t ↦ deriv (fun s ↦ Real.exp (-c * s)) t) mle)
        (deriv (fun t ↦ Real.log (TauCeti.Probability.inverseGammaPDFReal b a t)) mle)
        (deriv (fun t ↦ deriv (fun s ↦ -d * Real.log s - d * mle / s) t) mle)
        (deriv (fun t ↦ deriv (fun s ↦ deriv (fun r ↦ -d * Real.log r - d * mle / r) s) t)
          mle)) =
      lindleyLinexEstimate d a b c mle := by
  have hu1 : (fun t ↦ deriv (fun s ↦ Real.exp (-c * s)) t) =
      fun t ↦ -c * Real.exp (-c * t) :=
    funext fun t ↦ (hasDerivAt_exp_neg_mul c t).deriv
  have hl1 : (fun t ↦ deriv (fun s ↦ -d * Real.log s - d * mle / s) t) =ᶠ[𝓝 mle]
      fun t ↦ -d / t + d * mle / t ^ 2 := by
    filter_upwards [Ioi_mem_nhds hmle] with t ht
    exact (hasDerivAt_expLogLik ht.ne').deriv
  have hl2 : (fun t ↦ deriv (fun s ↦ deriv (fun r ↦ -d * Real.log r - d * mle / r) s) t) =ᶠ[𝓝 mle]
      fun t ↦ d / t ^ 2 - 2 * d * mle / t ^ 3 := by
    have hl1' : ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (fun s ↦ -d * Real.log s - d * mle / s) t = -d / t + d * mle / t ^ 2 :=
      fun t ht ↦ (hasDerivAt_expLogLik ht.ne').deriv
    filter_upwards [Ioi_mem_nhds hmle] with t ht
    have hloc : (fun s ↦ deriv (fun r ↦ -d * Real.log r - d * mle / r) s) =ᶠ[𝓝 t]
        fun s ↦ -d / s + d * mle / s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hl1' s hs
    rw [hloc.deriv_eq, (hasDerivAt_expLogLikDeriv1 ht.ne').deriv]
  rw [(hasDerivAt_exp_neg_mul c mle).deriv, hu1, (hasDerivAt_deriv_exp_neg_mul c mle).deriv,
    (hasDerivAt_log_inverseGammaPDFReal hb ha hmle).deriv,
    hl1.deriv_eq, (hasDerivAt_expLogLikDeriv1_at_mle hmle.ne').deriv,
    hl2.deriv_eq, (hasDerivAt_expLogLikDeriv2_at_mle hmle.ne').deriv,
    lindley_exp_neg_approx_formula hd hmle.ne',
    Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, lindleyLinexEstimate_def]
  field_simp [hc]
  ring

end LinexLoss

end Papers.arxiv_2311_16693
