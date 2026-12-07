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

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Normal-Gamma Information Inconsistency and the Jeffreys-Lindley Limit

Formalization under standard Lean axioms of the univariate normal-gamma location-scale example
comparing the spike-and-slab mixture Bayes factor against the continuous-prior marginal relative
belief ratio for testing $H_0 : \mu = \mu_0$ under unknown variance $\sigma^2 > 0$.

Starting from product Gaussian sampling likelihoods integrated against `gaussianReal` and
`gammaMeasure`, this module derives: (1) Cochran's sufficient-statistic factorization in terms of
`sampleMean` and `sampleSumSqDev`; (2) closed-form null and slab predictive densities and the
spike-and-slab Bayes factor, with its positive limit $(1 + n\tau_0^2)^{-n/2 - \alpha_0 + 1/2} > 0$
as $\sqrt{n}|\bar{x} - \mu_0| \to \infty$ at fixed $s^2$ (information inconsistency); (3) conjugate
Normal-Gamma updating, Student-$t$ marginal densities (`studentTPDFReal`), the Savage-Dickey
identity, the Student-$t$ relative belief formula, and $RB_\Psi(\mu_0 \mid x) \to 0$ as
$\sqrt{n}|\bar{x} - \mu_0| \to \infty$; and (4) the Jeffreys-Lindley limit $BF, RB_\Psi \to \infty$
as $\tau_0^2 \to \infty$ for any fixed sample and arbitrarily large Student $t$-statistic.

## Main declarations

- `Papers.arxiv_2301_08994.normalSampleLikelihood`, `normalSampleLikelihood_inv_eq`,
  `normalSample_sufficientStatistic_law`: normal likelihood, Cochran factorization, and joint law.
- `Papers.arxiv_2301_08994.normalGammaNullPredictive`, `normalGammaSlabPredictive`,
  `normalGammaMixturePredictive`, `normalGammaBayesFactor`, `normalGammaBayesFactor_eq`: predictive
  integrals and closed-form spike-and-slab Bayes factor.
- `Papers.arxiv_2301_08994.tendsto_normalGammaBayesFactor_of_tendsto_abs_sampleMean`,
  `tendsto_normalGammaBayesFactor_of_sampleSumSqDev_const`, `sampleWithStats`,
  `informationInconsistencyWitnessSeq`: information inconsistency limit and sample sequence witness.
- `Papers.arxiv_2301_08994.normalGammaPostMean`, `normalGammaPostBeta`,
  `normalGammaPriorMuDensity`, `normalGammaPostMuDensity`,
  `normalGammaPostMuDensity_eq_priorMuDensity`, `normalGammaCondPredictive`,
  `normalGammaRelativeBelief`, `normalGammaRelativeBelief_eq_studentTRatio`,
  `normalGammaRelativeBelief_eq_savageDickey`: conjugate Student-$t$ densities and relative belief.
- `Papers.arxiv_2301_08994.tendsto_normalGammaRelativeBelief_zero_of_tendsto_abs_sampleMean`,
  `relativeBeliefConsistencyWitnessSeq`: vanishing limit of the relative belief ratio.
- `Papers.arxiv_2301_08994.sampleTStatistic`, `tendsto_normalGammaBayesFactor_atTop_of_tauSq`,
  `tendsto_normalGammaRelativeBelief_atTop_of_tauSq`, `jeffreysLindley_normalGamma_tendsto_atTop`:
  diffuse-prior divergence as $\tau_0^2 \to \infty$ for arbitrary Student $t$-statistics.

## Source correspondence

Corresponds to `arXiv:2301.08994` (`main.tex`):
- Section 2.6 (`\subsection{Information Inconsistency}`, lines 829–898):
  `normalSample_sufficientStatistic_law`, `normalSampleLikelihood_inv_eq`,
  `normalGammaNullPredictive_eq`, `normalGammaSlabPredictive_eq`, `normalGammaBayesFactor_eq`,
  `tendsto_normalGammaBayesFactor_of_sampleSumSqDev_const`, `normalGammaPostMean_eq_shift`,
  `normalGammaRelativeBelief_eq_studentTRatio`,
  `tendsto_normalGammaRelativeBelief_zero_of_tendsto_abs_sampleMean`,
  `relativeBeliefConsistencyWitnessSeq`.
- Section 3.2 (`\subsection{Measuring the Strength of Evidence: Calibration}`, lines 1004–1014):
  `sampleTStatistic`, `tendsto_normalGammaBayesFactor_atTop_of_tauSq`,
  `tendsto_normalGammaRelativeBelief_atTop_of_tauSq`,
  `jeffreysLindley_normalGamma_tendsto_atTop`.

## Formalization Notes

In Section 2.6 of `arXiv:2301.08994` (`main.tex`, lines 868–877), the intermediate displayed
Student-$t$ ratio for $RB_\Psi(\mu_0 \mid x) = \pi_\mu(\mu_0 \mid x) / \pi_\mu(\mu_0)$ under the
conjugate prior $\mu \mid \sigma^2 \sim N(\mu_0, \tau_0^2 \sigma^2)$,
$1/\sigma^2 \sim \mathrm{gamma}_{\mathrm{rate}}(\alpha_0, \beta_0)$ contains three algebraic
typos relative to the location-scale Student-$t$ densities with prior degrees of freedom
$\nu_0 = 2\alpha_0$, prior scale $s_0 = \sqrt{\tau_0^2 \beta_0 / \alpha_0}$, posterior degrees of
freedom $\nu_{\mathrm{post}} = n + 2\alpha_0$, and posterior scale
$s_{\mathrm{post}} = \sqrt{(n + 1/\tau_0^2)^{-1}\beta(x)/(n + 2\alpha_0)}$:
1. The numerator Gamma ratio is written with $(n - 1 + 2\alpha_0)/2$ and $(n + 2\alpha_0)/2$ in
   place of $(n + 2\alpha_0)/2$ and $(n + 1 + 2\alpha_0)/2$.
2. Both Student-$t$ normalizing constants omit the $1/\sqrt{\nu}$ factor accompanying $1/s$, so
   $s_0 / s_{\mathrm{post}}$ lacks the factor $\sqrt{2\alpha_0 / (n + 2\alpha_0)}$ (equivalently,
   $\sqrt{\nu_0} s_0 = \sqrt{2\tau_0^2 \beta_0}$ and
   $\sqrt{\nu_{\mathrm{post}}} s_{\mathrm{post}} = \sqrt{(n + 1/\tau_0^2)^{-1}\beta(x)}$).
3. Inside the quadratic term $(1 + (\mu_0 - \mu(x))^2 / (\nu_{\mathrm{post}} s_{\mathrm{post}}^2))$,
   where $\nu_{\mathrm{post}} s_{\mathrm{post}}^2 = (n + 1/\tau_0^2)^{-1}\beta(x)$, an extra factor
   $(n + 2\alpha_0)$ appears in the numerator.

The exact repaired identity is proved in `normalGammaRelativeBelief_eq_studentTRatio`, and concrete
counterexamples at $n = 2, \mu_0 = 0, \tau_0^2 = 1, \alpha_0 = 1, \beta_0 = 1$ (for both
$x = (0, 0)$ and the non-constant sample $x = (-1, 1)$ with $s^2 = 2 > 0$) are verified in
`normalGammaRelativeBelief_ne_displayedFormula_zero_sample` and
`normalGammaRelativeBelief_ne_displayedFormula_nonconstant_sample`. Both qualitative asymptotic
results stated in Section 2.6 and Section 3.2 ($RB_\Psi(\mu_0 \mid x) \to 0$ as
$\sqrt{n}|\bar{x} - \mu_0| \to \infty$ with $s^2$ constant, and $RB_\Psi(\mu_0 \mid x) \to \infty$
as $\tau_0^2 \to \infty$) hold without modification for the genuine relative belief ratio.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2301_08994

/-! ### Section 1: Normal Sampling Likelihood and Cochran Sufficient-Statistic Factorization -/

section SamplingModel

/-- Cochran's sufficient-statistic distributional factorization for an i.i.d. normal sample of size
`n > 0` with mean `μ` and standard deviation `σ > 0`: under the product law
`Measure.pi (fun _ : Fin n ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)`, the sample mean has law
`N(μ, σ ^ 2 / n)`, the scaled residual sum of squares `sampleSumSqDev x / σ ^ 2` has law
`χ²(n - 1)`, and `sampleMean` and `sampleSumSqDev` are independent. -/
theorem normalSample_sufficientStatistic_law {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (sampleMean : (Fin n → ℝ) → ℝ)
        (gaussianReal μ ⟨σ ^ 2 / n, by positivity⟩)
        (Measure.pi fun _ : Fin n ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) ∧
      HasLaw (fun x : Fin n → ℝ ↦ sampleSumSqDev x / σ ^ 2)
        (chiSquaredMeasure ((n : ℝ) - 1))
        (Measure.pi fun _ : Fin n ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) ∧
      IndepFun (sampleMean : (Fin n → ℝ) → ℝ) sampleSumSqDev
        (Measure.pi fun _ : Fin n ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨by simpa [Fintype.card_fin] using hasLaw_sampleMean_pi_gaussianReal (ι := Fin n) μ hσ,
    by simpa [Fintype.card_fin] using
      hasLaw_sampleSumSqDev_div_sq_pi_gaussianReal (ι := Fin n) μ hσ,
    indepFun_sampleMean_sampleSumSqDev_pi_gaussianReal (ι := Fin n) μ hσ⟩

/-- Joint Lebesgue probability density of an i.i.d. `N(μ, σSq)` sample `x : Fin n → ℝ`, defined as
the product `∏ i : Fin n, gaussianPDFReal μ σSq.toNNReal (x i)`. -/
def normalSampleLikelihood (n : ℕ) (μ σSq : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal μ σSq.toNNReal (x i)

/-- Unfolding lemma for `normalSampleLikelihood`. -/
lemma normalSampleLikelihood_def (n : ℕ) (μ σSq : ℝ) :
    normalSampleLikelihood n μ σSq =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDFReal μ σSq.toNNReal (x i) := by rfl

@[simp, grind =]
lemma normalSampleLikelihood_apply (n : ℕ) (μ σSq : ℝ) (x : Fin n → ℝ) :
    normalSampleLikelihood n μ σSq x =
      ∏ i : Fin n, gaussianPDFReal μ σSq.toNNReal (x i) := by rfl

/-- Nonnegativity of the normal sample likelihood for all parameter values. -/
lemma normalSampleLikelihood_nonneg (n : ℕ) (μ σSq : ℝ) (x : Fin n → ℝ) :
    0 ≤ normalSampleLikelihood n μ σSq x :=
  Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg μ σSq.toNNReal (x i)

/-- Strict positivity of the normal sample likelihood when `0 < σSq`. -/
lemma normalSampleLikelihood_pos (n : ℕ) (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (x : Fin n → ℝ) :
    0 < normalSampleLikelihood n μ σSq x := by
  have hv : σSq.toNNReal ≠ 0 := by simp [hσ]
  exact Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos μ σSq.toNNReal (x i) hv

/-- For `0 < σSq`, the product normal likelihood `normalSampleLikelihood n μ σSq` integrates to `1`
with respect to Lebesgue measure on `Fin n → ℝ`. -/
theorem integral_normalSampleLikelihood_eq_one (n : ℕ) (μ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    ∫ x : Fin n → ℝ, normalSampleLikelihood n μ σSq x = 1 := by
  have hv : σSq.toNNReal ≠ 0 := by simp [hσ]
  simp_rw [normalSampleLikelihood_apply]
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin n) (y : ℝ) ↦ gaussianPDFReal μ σSq.toNNReal y)]
  simp [integral_gaussianPDFReal_eq_one μ hv]

private lemma gaussianPDFReal_inv_precision_eq (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    gaussianPDFReal μ (lam⁻¹).toNNReal y =
      (lam / (2 * π)) ^ (1 / 2 : ℝ) * exp (-(lam / 2) * (y - μ) ^ 2) := by
  rw [gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal lam⁻¹ (inv_nonneg.mpr hlam.le)]
  have hsqrt : (√(2 * π * lam⁻¹))⁻¹ = (lam / (2 * π)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_eq_rpow]; congr 1; field_simp [hlam.ne', Real.pi_ne_zero]
  rw [hsqrt, show -(y - μ) ^ 2 / (2 * lam⁻¹) = -(lam / 2) * (y - μ) ^ 2 by field_simp [hlam.ne']]

/-- Cochran sufficient-statistic factorization of the normal sample likelihood in terms of
precision `lam = 1 / σ² > 0`, `sampleMean`, and `sampleSumSqDev`. -/
theorem normalSampleLikelihood_inv_eq (n : ℕ) (μ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin n → ℝ) :
    normalSampleLikelihood n μ lam⁻¹ x =
      (lam / (2 * π)) ^ ((n : ℝ) / 2) *
        exp (-(lam / 2) * (sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ) ^ 2)) := by
  simp_rw [normalSampleLikelihood_apply, gaussianPDFReal_inv_precision_eq μ hlam]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast ((lam / (2 * π)) ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul (by positivity),
    ← Real.exp_sum, ← Finset.mul_sum, show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
  have hss := sum_sq_sub_const_eq_sampleSumSqDev_add x μ
  rw [Fintype.card_fin] at hss
  rw [hss]

end SamplingModel

/-! ### Section 2: Normal-Gamma Integral Kernel and Spike-and-Slab Mixture Bayes Factor -/

section BayesFactor

private lemma div_two_pi_rpow_half_nat (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (lam / (2 * π)) ^ ((n : ℝ) / 2) = (2 * π) ^ (-(n : ℝ) / 2) * lam ^ ((n : ℝ) / 2) := by
  have h2pi : 0 < 2 * π := by positivity
  rw [Real.div_rpow hlam.le h2pi.le, div_eq_mul_inv,
    show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg h2pi.le, mul_comm]

private lemma inv_sqrt_two_pi_div_eq {τ₀Sq lam : ℝ} (hτ₀ : 0 < τ₀Sq) :
    (√(2 * π * (τ₀Sq / lam)))⁻¹ = (√(2 * π * τ₀Sq))⁻¹ * lam ^ (1 / 2 : ℝ) := by
  rw [show 2 * π * (τ₀Sq / lam) = (2 * π * τ₀Sq) / lam by ring,
    Real.sqrt_div (by positivity), inv_div, div_eq_inv_mul, ← Real.sqrt_eq_rpow lam]

private lemma integral_rpow_mul_exp_half_gammaMeasure {α₀ β₀ p q : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hp : 0 < p + α₀) (hq : 0 ≤ q) :
    ∫ lam, lam ^ p * exp (-(lam / 2) * q) ∂gammaMeasure α₀ β₀ =
      (β₀ ^ α₀ / Gamma α₀) * Gamma (p + α₀) * ((q + 2 * β₀) / 2) ^ (-(p + α₀)) := by
  have hrate : 0 < (q + 2 * β₀) / 2 := by linarith
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα₀ hβ₀]
  have hcongr : EqOn
      (fun lam : ℝ ↦ (β₀ ^ α₀ / Gamma α₀ * lam ^ (α₀ - 1) * exp (-(β₀ * lam))) •
        (lam ^ p * exp (-(lam / 2) * q)))
      (fun lam : ℝ ↦ (β₀ ^ α₀ / Gamma α₀) *
        (lam ^ (p + α₀ - 1) * exp (-(((q + 2 * β₀) / 2) * lam)))) (Ioi 0) := by
    intro lam hlam
    simp only [smul_eq_mul]
    have hpow : lam ^ (α₀ - 1) * lam ^ p = lam ^ (p + α₀ - 1) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    have hexp : exp (-(β₀ * lam)) * exp (-(lam / 2) * q) =
        exp (-(((q + 2 * β₀) / 2) * lam)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      β₀ ^ α₀ / Gamma α₀ * lam ^ (α₀ - 1) * exp (-(β₀ * lam)) * (lam ^ p * exp (-(lam / 2) * q))
          = (β₀ ^ α₀ / Gamma α₀) * ((lam ^ (α₀ - 1) * lam ^ p) *
              (exp (-(β₀ * lam)) * exp (-(lam / 2) * q))) := by ring
      _ = (β₀ ^ α₀ / Gamma α₀) *
            (lam ^ (p + α₀ - 1) * exp (-(((q + 2 * β₀) / 2) * lam))) := by rw [hpow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp hrate, one_div,
    ← Real.rpow_neg_one ((q + 2 * β₀) / 2), ← Real.rpow_mul hrate.le,
    show (-1 : ℝ) * (p + α₀) = -(p + α₀) by ring]
  ring

private lemma complete_square_normalGamma (n : ℕ) (μ₀ : ℝ) {τ₀Sq : ℝ} (hτ₀ : 0 < τ₀Sq)
    (xbar μ : ℝ) :
    (n : ℝ) * (xbar - μ) ^ 2 + (μ - μ₀) ^ 2 / τ₀Sq =
      ((n : ℝ) + 1 / τ₀Sq) *
          (μ - ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * xbar + μ₀ / τ₀Sq)) ^ 2 +
        (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (xbar - μ₀) ^ 2 := by
  have h1 : 0 < 1 + (n : ℝ) * τ₀Sq := by positivity
  rw [show (n : ℝ) + 1 / τ₀Sq = (1 + (n : ℝ) * τ₀Sq) / τ₀Sq by field_simp [hτ₀.ne']; ring]
  field_simp [hτ₀.ne', h1.ne']
  ring

private lemma integral_normalSampleLikelihood_gaussianReal (n : ℕ) (μ₀ : ℝ)
    {τ₀Sq lam : ℝ} (hτ₀ : 0 < τ₀Sq) (hlam : 0 < lam) (x : Fin n → ℝ) :
    ∫ μ, normalSampleLikelihood n μ lam⁻¹ x ∂gaussianReal μ₀ (τ₀Sq / lam).toNNReal =
      (1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) * (lam / (2 * π)) ^ ((n : ℝ) / 2) *
        exp (-(lam / 2) * (sampleSumSqDev x +
          (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2)) := by
  have hvar_pos : 0 < τ₀Sq / lam := div_pos hτ₀ hlam
  have hv : (τ₀Sq / lam).toNNReal ≠ 0 := by simp [hvar_pos]
  have h1 : 0 < 1 + (n : ℝ) * τ₀Sq := by positivity
  have hκ : 0 < (n : ℝ) + 1 / τ₀Sq := by positivity
  let m : ℝ := ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * sampleMean x + μ₀ / τ₀Sq)
  let A : ℝ := (lam / 2) * ((n : ℝ) + 1 / τ₀Sq)
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hfun : (fun μ : ℝ ↦ gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ •
        normalSampleLikelihood n μ lam⁻¹ x) =
      fun μ : ℝ ↦ ((√(2 * π * (τ₀Sq / lam)))⁻¹ * (lam / (2 * π)) ^ ((n : ℝ) / 2) *
        exp (-(lam / 2) * (sampleSumSqDev x +
          (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2))) *
          exp (-A * (μ - m) ^ 2) := by
    ext μ
    simp only [smul_eq_mul]
    rw [normalSampleLikelihood_inv_eq n μ hlam x, gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal (τ₀Sq / lam) hvar_pos.le,
      show -(μ - μ₀) ^ 2 / (2 * (τ₀Sq / lam)) = -(lam / 2) * ((μ - μ₀) ^ 2 / τ₀Sq) by
        field_simp [hτ₀.ne', hlam.ne']]
    have hcomb : exp (-(lam / 2) * ((μ - μ₀) ^ 2 / τ₀Sq)) *
          ((lam / (2 * π)) ^ ((n : ℝ) / 2) *
            exp (-(lam / 2) * (sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ) ^ 2))) =
        (lam / (2 * π)) ^ ((n : ℝ) / 2) *
          exp (-(lam / 2) * (sampleSumSqDev x +
            ((n : ℝ) * (sampleMean x - μ) ^ 2 + (μ - μ₀) ^ 2 / τ₀Sq))) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [mul_assoc, hcomb, complete_square_normalGamma n μ₀ hτ₀ (sampleMean x) μ]
    have hexp_split : -(lam / 2) * (sampleSumSqDev x +
          (((n : ℝ) + 1 / τ₀Sq) * (μ - m) ^ 2 +
            (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2)) =
        -(lam / 2) * (sampleSumSqDev x +
          (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2) +
          (-A * (μ - m) ^ 2) := by dsimp only [A]; ring
    rw [hexp_split, Real.exp_add]; ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ exp (-A * u ^ 2)) m, integral_gaussian A]
  have hrad : (√(2 * π * (τ₀Sq / lam)))⁻¹ * √(π / A) =
      (1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hinner : (2 * π * (τ₀Sq / lam))⁻¹ * (π / A) = (1 + (n : ℝ) * τ₀Sq)⁻¹ := by
      dsimp only [A]; field_simp [hτ₀.ne', hlam.ne', Real.pi_ne_zero, h1.ne', hκ.ne']; ring
    rw [hinner, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le]
  linear_combination (lam / (2 * π)) ^ ((n : ℝ) / 2) *
    exp (-(lam / 2) * (sampleSumSqDev x +
      (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2)) * hrad

/-- Null marginal predictive density $m_{\mu_0}(x)$ under $H_0 : \mu = \mu_0$ with precision prior
$1/\sigma^2 \sim \mathrm{Gamma}(\alpha_0, \beta_0)$, defined by integrating
`normalSampleLikelihood n μ₀ lam⁻¹ x` against `gammaMeasure α₀ β₀`. -/
def normalGammaNullPredictive (n : ℕ) (μ₀ α₀ β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ lam, normalSampleLikelihood n μ₀ lam⁻¹ x ∂gammaMeasure α₀ β₀

/-- Unfolding lemma for `normalGammaNullPredictive`. -/
lemma normalGammaNullPredictive_def (n : ℕ) (μ₀ α₀ β₀ : ℝ) :
    normalGammaNullPredictive n μ₀ α₀ β₀ =
      fun x : Fin n → ℝ ↦ ∫ lam, normalSampleLikelihood n μ₀ lam⁻¹ x ∂gammaMeasure α₀ β₀ := by rfl

@[simp, grind =]
lemma normalGammaNullPredictive_apply (n : ℕ) (μ₀ α₀ β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaNullPredictive n μ₀ α₀ β₀ x =
      ∫ lam, normalSampleLikelihood n μ₀ lam⁻¹ x ∂gammaMeasure α₀ β₀ := by rfl

/-- Representation of `normalGammaNullPredictive` as a Lebesgue integral over `(0, ∞)` weighted by
`gammaPDFReal α₀ β₀`. -/
theorem normalGammaNullPredictive_eq_integral_Ioi (n : ℕ) (μ₀ : ℝ) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    normalGammaNullPredictive n μ₀ α₀ β₀ x =
      ∫ lam in Ioi 0, normalSampleLikelihood n μ₀ lam⁻¹ x * gammaPDFReal α₀ β₀ lam := by
  rw [normalGammaNullPredictive_apply,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα₀ hβ₀]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le, smul_eq_mul, mul_comm]

/-- Closed-form evaluation of the null marginal predictive density `normalGammaNullPredictive` for
`0 < α₀` and `0 < β₀`. -/
theorem normalGammaNullPredictive_eq (n : ℕ) (μ₀ : ℝ) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    normalGammaNullPredictive n μ₀ α₀ β₀ x =
      (2 * π) ^ (-(n : ℝ) / 2) * (β₀ ^ α₀ / Gamma α₀) * Gamma ((n : ℝ) / 2 + α₀) *
        (((n : ℝ) * (sampleMean x - μ₀) ^ 2 + sampleSumSqDev x + 2 * β₀) / 2) ^
          (-((n : ℝ) / 2 + α₀)) := by
  let q : ℝ := sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ₀) ^ 2
  have hq : 0 ≤ q := add_nonneg (sampleSumSqDev_nonneg x) (by positivity)
  have hp : 0 < (n : ℝ) / 2 + α₀ := by positivity
  rw [normalGammaNullPredictive_apply]
  have hae : (fun lam : ℝ ↦ normalSampleLikelihood n μ₀ lam⁻¹ x) =ᵐ[gammaMeasure α₀ β₀]
      fun lam : ℝ ↦ (2 * π) ^ (-(n : ℝ) / 2) * (lam ^ ((n : ℝ) / 2) * exp (-(lam / 2) * q)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α₀ β₀] with lam hlam
    rw [normalSampleLikelihood_inv_eq n μ₀ hlam x, div_two_pi_rpow_half_nat n hlam]
    dsimp only [q]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_rpow_mul_exp_half_gammaMeasure hα₀ hβ₀ hp hq,
    show q + 2 * β₀ = (n : ℝ) * (sampleMean x - μ₀) ^ 2 + sampleSumSqDev x + 2 * β₀ by
      dsimp only [q]; ring]
  ring

/-- Strict positivity of `normalGammaNullPredictive` when `0 < α₀` and `0 < β₀`. -/
theorem normalGammaNullPredictive_pos (n : ℕ) (μ₀ : ℝ) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    0 < normalGammaNullPredictive n μ₀ α₀ β₀ x := by
  rw [normalGammaNullPredictive_eq n μ₀ hα₀ hβ₀ x]
  have hbase : 0 < ((n : ℝ) * (sampleMean x - μ₀) ^ 2 + sampleSumSqDev x + 2 * β₀) / 2 :=
    half_pos (add_pos_of_nonneg_of_pos
      (add_nonneg (by positivity) (sampleSumSqDev_nonneg x)) (by positivity))
  have hG1 : 0 < Gamma α₀ := Real.Gamma_pos_of_pos hα₀
  have hG2 : 0 < Gamma ((n : ℝ) / 2 + α₀) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Continuous normal-gamma slab prior predictive density $m(x)$, defined by iterated integration
of `normalSampleLikelihood n μ lam⁻¹ x` over `μ ~ gaussianReal μ₀ (τ₀Sq / lam).toNNReal` and
`lam ~ gammaMeasure α₀ β₀`. -/
def normalGammaSlabPredictive (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ lam, (∫ μ, normalSampleLikelihood n μ lam⁻¹ x ∂gaussianReal μ₀ (τ₀Sq / lam).toNNReal)
    ∂gammaMeasure α₀ β₀

/-- Unfolding lemma for `normalGammaSlabPredictive`. -/
lemma normalGammaSlabPredictive_def (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) :
    normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ = fun x : Fin n → ℝ ↦
      ∫ lam, (∫ μ, normalSampleLikelihood n μ lam⁻¹ x ∂gaussianReal μ₀ (τ₀Sq / lam).toNNReal)
        ∂gammaMeasure α₀ β₀ := by rfl

@[simp, grind =]
lemma normalGammaSlabPredictive_apply (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x =
      ∫ lam, (∫ μ, normalSampleLikelihood n μ lam⁻¹ x ∂gaussianReal μ₀ (τ₀Sq / lam).toNNReal)
        ∂gammaMeasure α₀ β₀ := by rfl

/-- Closed-form evaluation of the continuous normal-gamma slab prior predictive density
`normalGammaSlabPredictive` for `0 < τ₀Sq`, `0 < α₀`, and `0 < β₀`. -/
theorem normalGammaSlabPredictive_eq (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x =
      (1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) * (2 * π) ^ (-(n : ℝ) / 2) *
        (β₀ ^ α₀ / Gamma α₀) * Gamma ((n : ℝ) / 2 + α₀) *
        (((1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2 +
          sampleSumSqDev x + 2 * β₀) / 2) ^ (-((n : ℝ) / 2 + α₀)) := by
  let q : ℝ := sampleSumSqDev x + (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2
  have hq : 0 ≤ q := add_nonneg (sampleSumSqDev_nonneg x) (by positivity)
  have hp : 0 < (n : ℝ) / 2 + α₀ := by positivity
  rw [normalGammaSlabPredictive_apply]
  have hae : (fun lam : ℝ ↦
        ∫ μ, normalSampleLikelihood n μ lam⁻¹ x ∂gaussianReal μ₀ (τ₀Sq / lam).toNNReal)
      =ᵐ[gammaMeasure α₀ β₀]
      fun lam : ℝ ↦ ((1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) * (2 * π) ^ (-(n : ℝ) / 2)) *
        (lam ^ ((n : ℝ) / 2) * exp (-(lam / 2) * q)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α₀ β₀] with lam hlam
    rw [integral_normalSampleLikelihood_gaussianReal n μ₀ hτ₀ hlam x,
      div_two_pi_rpow_half_nat n hlam]
    dsimp only [q]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_rpow_mul_exp_half_gammaMeasure hα₀ hβ₀ hp hq,
    show q + 2 * β₀ = (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2 +
      sampleSumSqDev x + 2 * β₀ by dsimp only [q]; ring]
  ring

/-- Strict positivity of `normalGammaSlabPredictive` when `0 < τ₀Sq`, `0 < α₀`, and `0 < β₀`. -/
theorem normalGammaSlabPredictive_pos (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    0 < normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by
  rw [normalGammaSlabPredictive_eq n μ₀ hτ₀ hα₀ hβ₀ x]
  have hbase : 0 < ((1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2 +
      sampleSumSqDev x + 2 * β₀) / 2 :=
    half_pos (add_pos_of_nonneg_of_pos
      (add_nonneg (by positivity) (sampleSumSqDev_nonneg x)) (by positivity))
  have hG1 : 0 < Gamma α₀ := Real.Gamma_pos_of_pos hα₀
  have hG2 : 0 < Gamma ((n : ℝ) / 2 + α₀) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Marginal predictive density $m_{\mu_0, p}(x) = p m_{\mu_0}(x) + (1 - p) m(x)$ under the
spike-and-slab mixture prior
$\mu \mid \sigma^2 \sim p \delta_{\mu_0} + (1 - p) N(\mu_0, \tau_0^2 \sigma^2)$ with
$1/\sigma^2 \sim \mathrm{Gamma}(\alpha_0, \beta_0)$. -/
def normalGammaMixturePredictive (n : ℕ) (μ₀ p τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  p * normalGammaNullPredictive n μ₀ α₀ β₀ x +
    (1 - p) * normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x

/-- Unfolding lemma for `normalGammaMixturePredictive`. -/
lemma normalGammaMixturePredictive_def (n : ℕ) (μ₀ p τ₀Sq α₀ β₀ : ℝ) :
    normalGammaMixturePredictive n μ₀ p τ₀Sq α₀ β₀ = fun x : Fin n → ℝ ↦
      p * normalGammaNullPredictive n μ₀ α₀ β₀ x +
        (1 - p) * normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by rfl

@[simp, grind =]
lemma normalGammaMixturePredictive_apply (n : ℕ) (μ₀ p τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaMixturePredictive n μ₀ p τ₀Sq α₀ β₀ x =
      p * normalGammaNullPredictive n μ₀ α₀ β₀ x +
        (1 - p) * normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by rfl

/-- Bayes factor $BF_{\mu_0, \Psi}(\mu_0 \mid x) = m_{\mu_0}(x) / m(x)$ for testing
$H_0 : \mu = \mu_0$ under the spike-and-slab normal-gamma mixture prior. -/
def normalGammaBayesFactor (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  normalGammaNullPredictive n μ₀ α₀ β₀ x / normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x

/-- Unfolding lemma for `normalGammaBayesFactor`. -/
lemma normalGammaBayesFactor_def (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) :
    normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ = fun x : Fin n → ℝ ↦
      normalGammaNullPredictive n μ₀ α₀ β₀ x /
        normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by rfl

@[simp, grind =]
lemma normalGammaBayesFactor_apply (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ x =
      normalGammaNullPredictive n μ₀ α₀ β₀ x /
        normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by rfl

/-- For every prior null probability `p ∈ (0, 1)`, the ratio of posterior odds
`(p * m_{μ₀}(x) / m_{μ₀, p}(x)) / ((1 - p) * m(x) / m_{μ₀, p}(x))` to prior odds `p / (1 - p)`
equals `normalGammaBayesFactor`, independent of `p`. -/
theorem normalGammaBayesFactor_eq_oddsRatio (n : ℕ) (μ₀ : ℝ) {p τ₀Sq α₀ β₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (x : Fin n → ℝ) :
    ((p * normalGammaNullPredictive n μ₀ α₀ β₀ x /
          normalGammaMixturePredictive n μ₀ p τ₀Sq α₀ β₀ x) /
        ((1 - p) * normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x /
          normalGammaMixturePredictive n μ₀ p τ₀Sq α₀ β₀ x)) /
      (p / (1 - p)) =
      normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ x := by
  have hm0 : 0 < normalGammaNullPredictive n μ₀ α₀ β₀ x :=
    normalGammaNullPredictive_pos n μ₀ hα₀ hβ₀ x
  have hm1 : 0 < normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x :=
    normalGammaSlabPredictive_pos n μ₀ hτ₀ hα₀ hβ₀ x
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmix : 0 < normalGammaMixturePredictive n μ₀ p τ₀Sq α₀ β₀ x := by
    rw [normalGammaMixturePredictive_apply]; positivity
  rw [normalGammaBayesFactor_apply]
  field_simp [hp0.ne', h1p.ne', hm1.ne', hmix.ne']

/-- Exact closed-form formula for the spike-and-slab normal-gamma Bayes factor in terms of
`sampleMean` and `sampleSumSqDev`. -/
theorem normalGammaBayesFactor_eq (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ x =
      (1 + (n : ℝ) * τ₀Sq) ^ (1 / 2 : ℝ) *
        (((1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2 +
            sampleSumSqDev x + 2 * β₀) /
          ((n : ℝ) * (sampleMean x - μ₀) ^ 2 + sampleSumSqDev x + 2 * β₀)) ^
        ((n : ℝ) / 2 + α₀) := by
  let A : ℝ := (n : ℝ) * (sampleMean x - μ₀) ^ 2 + sampleSumSqDev x + 2 * β₀
  let B : ℝ := (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2 +
    sampleSumSqDev x + 2 * β₀
  let s : ℝ := (n : ℝ) / 2 + α₀
  have h1 : 0 < 1 + (n : ℝ) * τ₀Sq := by positivity
  have hA : 0 < A := add_pos_of_nonneg_of_pos
    (add_nonneg (by positivity) (sampleSumSqDev_nonneg x)) (by positivity)
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (add_nonneg (by positivity) (sampleSumSqDev_nonneg x)) (by positivity)
  rw [normalGammaBayesFactor_apply, normalGammaNullPredictive_eq n μ₀ hα₀ hβ₀ x,
    normalGammaSlabPredictive_eq n μ₀ hτ₀ hα₀ hβ₀ x]
  change ((2 * π) ^ (-(n : ℝ) / 2) * (β₀ ^ α₀ / Gamma α₀) * Gamma s * (A / 2) ^ (-s)) /
      ((1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) * (2 * π) ^ (-(n : ℝ) / 2) *
        (β₀ ^ α₀ / Gamma α₀) * Gamma s * (B / 2) ^ (-s)) =
      (1 + (n : ℝ) * τ₀Sq) ^ (1 / 2 : ℝ) * (B / A) ^ s
  rw [Real.rpow_neg h1.le, Real.rpow_neg (half_pos hA).le, Real.rpow_neg (half_pos hB).le]
  have hdiv : (B / 2) ^ s / (A / 2) ^ s = (B / A) ^ s := by
    rw [← Real.div_rpow (half_pos hB).le (half_pos hA).le]; congr 1; field_simp
  have hC1 : (2 * π) ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hC2 : β₀ ^ α₀ / Gamma α₀ ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hβ₀ _).ne' (Real.Gamma_pos_of_pos hα₀).ne'
  have hC3 : Gamma s ≠ 0 := (Real.Gamma_pos_of_pos (by dsimp only [s]; positivity)).ne'
  have hA_pow : (A / 2) ^ s ≠ 0 := (Real.rpow_pos_of_pos (half_pos hA) s).ne'
  have hB_pow : (B / 2) ^ s ≠ 0 := (Real.rpow_pos_of_pos (half_pos hB) s).ne'
  have h1_pow : (1 + (n : ℝ) * τ₀Sq) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  rw [← hdiv]
  field_simp [hC1, hC2, hC3, hA_pow, hB_pow, h1_pow]

/-- Strict positivity of `normalGammaBayesFactor` for `0 < τ₀Sq`, `0 < α₀`, and `0 < β₀`. -/
theorem normalGammaBayesFactor_pos (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    0 < normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ x :=
  div_pos (normalGammaNullPredictive_pos n μ₀ hα₀ hβ₀ x)
    (normalGammaSlabPredictive_pos n μ₀ hτ₀ hα₀ hβ₀ x)

end BayesFactor

/-! ### Section 3: Information Inconsistency Limit and Explicit Sample Witness -/

section InformationInconsistency

/-- **Information inconsistency of the spike-and-slab normal-gamma Bayes factor**: along any filter
where `√n * |sampleMean (x k) - μ₀| → ∞` and `sampleSumSqDev (x k) → sSq`, the Bayes factor
converges to `(1 + n * τ₀Sq) ^ (-n / 2 - α₀ + 1 / 2) > 0` rather than `0`. -/
theorem tendsto_normalGammaBayesFactor_of_tendsto_abs_sampleMean {ι : Type*} {l : Filter ι}
    {n : ℕ} (hn : 0 < n) (μ₀ sSq : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {x : ι → Fin n → ℝ}
    (hmean : Tendsto (fun k ↦ √(n : ℝ) * |sampleMean (x k) - μ₀|) l atTop)
    (hss : Tendsto (fun k ↦ sampleSumSqDev (x k)) l (𝓝 sSq)) :
    Tendsto (fun k ↦ normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ (x k)) l
      (𝓝 ((1 + (n : ℝ) * τ₀Sq) ^ (-(n : ℝ) / 2 - α₀ + 1 / 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 0 < 1 + (n : ℝ) * τ₀Sq := by positivity
  let u : ι → ℝ := fun k ↦ (n : ℝ) * (sampleMean (x k) - μ₀) ^ 2
  have hu_top : Tendsto u l atTop := by
    have hu_eq : u = fun k ↦ (√(n : ℝ) * |sampleMean (x k) - μ₀|) ^ 2 := by
      funext k; dsimp only [u]; rw [mul_pow, Real.sq_sqrt hn_pos.le, sq_abs]
    rw [hu_eq]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmean
  have hrem_zero : Tendsto (fun k ↦ (sampleSumSqDev (x k) + 2 * β₀) * (u k)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (hss.add tendsto_const_nhds).mul (tendsto_inv_atTop_zero.comp hu_top)
  have hnum : Tendsto (fun k ↦ (1 + (n : ℝ) * τ₀Sq)⁻¹ +
      (sampleSumSqDev (x k) + 2 * β₀) * (u k)⁻¹) l (𝓝 ((1 + (n : ℝ) * τ₀Sq)⁻¹)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem_zero
  have hden : Tendsto (fun k ↦ (1 : ℝ) + (sampleSumSqDev (x k) + 2 * β₀) * (u k)⁻¹) l (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem_zero
  have hquot_aux : Tendsto (fun k ↦
      ((1 + (n : ℝ) * τ₀Sq)⁻¹ + (sampleSumSqDev (x k) + 2 * β₀) * (u k)⁻¹) /
        (1 + (sampleSumSqDev (x k) + 2 * β₀) * (u k)⁻¹)) l (𝓝 ((1 + (n : ℝ) * τ₀Sq)⁻¹)) := by
    simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero
  have hquot : Tendsto (fun k ↦
      ((1 + (n : ℝ) * τ₀Sq)⁻¹ * u k + sampleSumSqDev (x k) + 2 * β₀) /
        (u k + sampleSumSqDev (x k) + 2 * β₀)) l (𝓝 ((1 + (n : ℝ) * τ₀Sq)⁻¹)) := by
    refine hquot_aux.congr' ?_
    filter_upwards [hu_top.eventually_gt_atTop 0] with k huk
    field_simp [huk.ne', h1.ne']; ring
  have hrpow : Tendsto (fun k ↦
      (((1 + (n : ℝ) * τ₀Sq)⁻¹ * u k + sampleSumSqDev (x k) + 2 * β₀) /
        (u k + sampleSumSqDev (x k) + 2 * β₀)) ^ ((n : ℝ) / 2 + α₀)) l
      (𝓝 (((1 + (n : ℝ) * τ₀Sq)⁻¹) ^ ((n : ℝ) / 2 + α₀))) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl (inv_pos.mpr h1).ne')).tendsto.comp hquot
  have hlim_eq : (1 + (n : ℝ) * τ₀Sq) ^ (1 / 2 : ℝ) *
      ((1 + (n : ℝ) * τ₀Sq)⁻¹) ^ ((n : ℝ) / 2 + α₀) =
      (1 + (n : ℝ) * τ₀Sq) ^ (-(n : ℝ) / 2 - α₀ + 1 / 2) := by
    rw [← Real.rpow_neg_one (1 + (n : ℝ) * τ₀Sq), ← Real.rpow_mul h1.le, ← Real.rpow_add h1]
    congr 1; ring
  have hprod := hrpow.const_mul ((1 + (n : ℝ) * τ₀Sq) ^ (1 / 2 : ℝ))
  rw [hlim_eq] at hprod
  refine hprod.congr fun k ↦ ?_
  rw [normalGammaBayesFactor_eq n μ₀ hτ₀ hα₀ hβ₀ (x k)]
  dsimp only [Function.comp_apply, u]
  congr 1; congr 1; ring

/-- Constant-`s²` specialization of `tendsto_normalGammaBayesFactor_of_tendsto_abs_sampleMean`:
when `sampleSumSqDev (x k) = sSq` is held fixed and `√n * |sampleMean (x k) - μ₀| → ∞`, the Bayes
factor converges to `(1 + n * τ₀Sq) ^ (-n / 2 - α₀ + 1 / 2)`. -/
theorem tendsto_normalGammaBayesFactor_of_sampleSumSqDev_const {ι : Type*} {l : Filter ι}
    {n : ℕ} (hn : 0 < n) (μ₀ sSq : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {x : ι → Fin n → ℝ}
    (hmean : Tendsto (fun k ↦ √(n : ℝ) * |sampleMean (x k) - μ₀|) l atTop)
    (hss : ∀ k, sampleSumSqDev (x k) = sSq) :
    Tendsto (fun k ↦ normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ (x k)) l
      (𝓝 ((1 + (n : ℝ) * τ₀Sq) ^ (-(n : ℝ) / 2 - α₀ + 1 / 2))) :=
  tendsto_normalGammaBayesFactor_of_tendsto_abs_sampleMean hn μ₀ sSq hτ₀ hα₀ hβ₀ hmean
    (tendsto_const_nhds.congr fun k ↦ (hss k).symm)

private def unitContrastVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then (√2)⁻¹ else if i.val = 1 then -(√2)⁻¹ else 0

private lemma sampleMean_unitContrastVec {n : ℕ} (hn : 2 ≤ n) :
    sampleMean (unitContrastVec n) = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  rw [sampleMean_apply]
  have hsum : ∑ i : Fin n, unitContrastVec n i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, unitContrastVec n i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : i.val ≠ 0 := fun hv ↦ hi0 (Fin.ext hv)
      have hv1 : i.val ≠ 1 := fun hv ↦ hi1 (Fin.ext hv)
      simp [unitContrastVec, hv0, hv1]
    rw [hrest, add_zero]; simp [unitContrastVec, i0, i1]
  rw [hsum, zero_div]

private lemma sampleSumSqDev_unitContrastVec {n : ℕ} (hn : 2 ≤ n) :
    sampleSumSqDev (unitContrastVec n) = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  rw [sampleSumSqDev_apply, sampleMean_unitContrastVec hn]
  simp only [sub_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (unitContrastVec n i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv0 : i.val ≠ 0 := fun hv ↦ hi0 (Fin.ext hv)
    have hv1 : i.val ≠ 1 := fun hv ↦ hi1 (Fin.ext hv)
    simp [unitContrastVec, hv0, hv1]
  rw [hrest, add_zero]
  simp only [unitContrastVec, i0, i1, ↓reduceIte, Nat.one_ne_zero, neg_sq, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Explicit sample vector `x : Fin n → ℝ` realizing prescribed sample mean `μ₀ + δ` and residual
sum of squared deviations `sSq` whenever `2 ≤ n` and `0 ≤ sSq`. -/
def sampleWithStats (n : ℕ) (μ₀ sSq δ : ℝ) : Fin n → ℝ :=
  fun i ↦ √sSq * unitContrastVec n i + (μ₀ + δ)

/-- Unfolding lemma for `sampleWithStats`. -/
lemma sampleWithStats_def (n : ℕ) (μ₀ sSq δ : ℝ) :
    sampleWithStats n μ₀ sSq δ = fun i : Fin n ↦
      √sSq * (if i.val = 0 then (√2)⁻¹ else if i.val = 1 then -(√2)⁻¹ else 0) + (μ₀ + δ) := by rfl

@[simp, grind =]
lemma sampleWithStats_apply (n : ℕ) (μ₀ sSq δ : ℝ) (i : Fin n) :
    sampleWithStats n μ₀ sSq δ i =
      √sSq * (if i.val = 0 then (√2)⁻¹ else if i.val = 1 then -(√2)⁻¹ else 0) + (μ₀ + δ) := by rfl

/-- For `2 ≤ n`, `sampleWithStats n μ₀ sSq δ` has exact sample mean `μ₀ + δ`. -/
theorem sampleMean_sampleWithStats {n : ℕ} (hn : 2 ≤ n) (μ₀ sSq δ : ℝ) :
    sampleMean (sampleWithStats n μ₀ sSq δ) = μ₀ + δ := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change sampleMean (fun i ↦ √sSq * unitContrastVec n i + (μ₀ + δ)) = μ₀ + δ
  rw [sampleMean_add_const, sampleMean_const_mul, sampleMean_unitContrastVec hn, mul_zero, zero_add]

/-- For `2 ≤ n` and `0 ≤ sSq`, `sampleWithStats n μ₀ sSq δ` has exact residual sum of squares
`sSq`. -/
theorem sampleSumSqDev_sampleWithStats {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) {sSq : ℝ}
    (hs : 0 ≤ sSq) (δ : ℝ) :
    sampleSumSqDev (sampleWithStats n μ₀ sSq δ) = sSq := by
  change sampleSumSqDev (fun i ↦ √sSq * unitContrastVec n i + (μ₀ + δ)) = sSq
  rw [sampleSumSqDev_add_const, sampleSumSqDev_const_mul, sampleSumSqDev_unitContrastVec hn,
    Real.sq_sqrt hs, mul_one]

/-- Explicit sequence of samples `k ↦ sampleWithStats n μ₀ sSq k` (`2 ≤ n`, `0 ≤ sSq`) witnessing
information inconsistency non-vacuously: `sampleSumSqDev` equals `sSq` for every `k`,
`√n * |sampleMean - μ₀| → ∞`, and `normalGammaBayesFactor` converges to the positive constant
`(1 + n * τ₀Sq) ^ (-n / 2 - α₀ + 1 / 2) > 0`. -/
theorem informationInconsistencyWitnessSeq {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) {sSq τ₀Sq α₀ β₀ : ℝ}
    (hs : 0 ≤ sSq) (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    (∀ k : ℕ, sampleSumSqDev (sampleWithStats n μ₀ sSq (k : ℝ)) = sSq) ∧
      Tendsto (fun k : ℕ ↦ √(n : ℝ) * |sampleMean (sampleWithStats n μ₀ sSq (k : ℝ)) - μ₀|)
        atTop atTop ∧
      Tendsto (fun k : ℕ ↦ normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀
          (sampleWithStats n μ₀ sSq (k : ℝ)))
        atTop (𝓝 ((1 + (n : ℝ) * τ₀Sq) ^ (-(n : ℝ) / 2 - α₀ + 1 / 2))) ∧
      0 < (1 + (n : ℝ) * τ₀Sq) ^ (-(n : ℝ) / 2 - α₀ + 1 / 2) := by
  have hn0 : 0 < n := by omega
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
  have hss : ∀ k : ℕ, sampleSumSqDev (sampleWithStats n μ₀ sSq (k : ℝ)) = sSq :=
    fun k ↦ sampleSumSqDev_sampleWithStats hn μ₀ hs (k : ℝ)
  have hmean : Tendsto
      (fun k : ℕ ↦ √(n : ℝ) * |sampleMean (sampleWithStats n μ₀ sSq (k : ℝ)) - μ₀|)
      atTop atTop := by
    have heq : (fun k : ℕ ↦ √(n : ℝ) * |sampleMean (sampleWithStats n μ₀ sSq (k : ℝ)) - μ₀|) =
        fun k : ℕ ↦ √(n : ℝ) * (k : ℝ) := by
      funext k
      rw [sampleMean_sampleWithStats hn, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [heq]
    exact Tendsto.const_mul_atTop hsqrt tendsto_natCast_atTop_atTop
  exact ⟨hss, hmean,
    tendsto_normalGammaBayesFactor_of_sampleSumSqDev_const hn0 μ₀ sSq hτ₀ hα₀ hβ₀ hmean hss,
    Real.rpow_pos_of_pos (by positivity) _⟩

end InformationInconsistency

/-! ### Section 4: Conjugate Normal-Gamma Relative Belief Ratio and Student-t Densities -/

section RelativeBeliefRatio

/-- Posterior conditional mean hyperparameter
$\mu(x) = (n + 1/\tau_0^2)^{-1} (n \bar{x} + \mu_0 / \tau_0^2)$ of $\mu \mid \sigma^2, x$ under the
continuous conjugate normal-gamma prior. -/
def normalGammaPostMean (n : ℕ) (μ₀ τ₀Sq : ℝ) (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * sampleMean x + μ₀ / τ₀Sq)

/-- Unfolding lemma for `normalGammaPostMean`. -/
lemma normalGammaPostMean_def (n : ℕ) (μ₀ τ₀Sq : ℝ) :
    normalGammaPostMean n μ₀ τ₀Sq = fun x : Fin n → ℝ ↦
      ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * sampleMean x + μ₀ / τ₀Sq) := by rfl

@[simp, grind =]
lemma normalGammaPostMean_apply (n : ℕ) (μ₀ τ₀Sq : ℝ) (x : Fin n → ℝ) :
    normalGammaPostMean n μ₀ τ₀Sq x =
      ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * sampleMean x + μ₀ / τ₀Sq) := by rfl

/-- Equivalent centered representation
$\mu(x) = (n + 1/\tau_0^2)^{-1} n (\bar{x} - \mu_0) + \mu_0$ for `0 < τ₀Sq`. -/
theorem normalGammaPostMean_eq_shift (n : ℕ) (μ₀ : ℝ) {τ₀Sq : ℝ} (hτ₀ : 0 < τ₀Sq)
    (x : Fin n → ℝ) :
    normalGammaPostMean n μ₀ τ₀Sq x =
      ((n : ℝ) + 1 / τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) + μ₀ := by
  have hκ : 0 < (n : ℝ) + 1 / τ₀Sq := by positivity
  rw [normalGammaPostMean_apply]; field_simp [hτ₀.ne', hκ.ne']; ring

/-- Posterior scale hyperparameter
$\beta(x) = (n + 1/\tau_0^2)^{-1} [n (\bar{x} - \mu_0)^2 / \tau_0^2] + s^2 + 2\beta_0$ (twice the
posterior Gamma rate parameter of $1/\sigma^2 \mid x$). -/
def normalGammaPostBeta (n : ℕ) (μ₀ τ₀Sq β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * (sampleMean x - μ₀) ^ 2 / τ₀Sq) +
    sampleSumSqDev x + 2 * β₀

/-- Unfolding lemma for `normalGammaPostBeta`. -/
lemma normalGammaPostBeta_def (n : ℕ) (μ₀ τ₀Sq β₀ : ℝ) :
    normalGammaPostBeta n μ₀ τ₀Sq β₀ = fun x : Fin n → ℝ ↦
      ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * (sampleMean x - μ₀) ^ 2 / τ₀Sq) +
        sampleSumSqDev x + 2 * β₀ := by rfl

@[simp, grind =]
lemma normalGammaPostBeta_apply (n : ℕ) (μ₀ τ₀Sq β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaPostBeta n μ₀ τ₀Sq β₀ x =
      ((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * (sampleMean x - μ₀) ^ 2 / τ₀Sq) +
        sampleSumSqDev x + 2 * β₀ := by rfl

private lemma normalGammaPostBeta_eq_inv_one_add (n : ℕ) (μ₀ : ℝ) {τ₀Sq : ℝ} (hτ₀ : 0 < τ₀Sq)
    (β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaPostBeta n μ₀ τ₀Sq β₀ x =
      (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2 +
        sampleSumSqDev x + 2 * β₀ := by
  have h1 : 0 < 1 + (n : ℝ) * τ₀Sq := by positivity
  rw [normalGammaPostBeta_apply,
    show (n : ℝ) + 1 / τ₀Sq = (1 + (n : ℝ) * τ₀Sq) / τ₀Sq by field_simp [hτ₀.ne']; ring]
  field_simp [hτ₀.ne', h1.ne']

/-- Strict positivity of `normalGammaPostBeta` when `0 < τ₀Sq` and `0 < β₀`. -/
theorem normalGammaPostBeta_pos (n : ℕ) (μ₀ : ℝ) {τ₀Sq β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    0 < normalGammaPostBeta n μ₀ τ₀Sq β₀ x := by
  rw [normalGammaPostBeta_eq_inv_one_add n μ₀ hτ₀ β₀ x]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (by positivity) (sampleSumSqDev_nonneg x)) (by positivity)

/-- Marginal prior Lebesgue density $\pi_\mu(\mu)$ of $\mu$ under the continuous normal-gamma
prior $\mu \mid \lambda \sim N(\mu_0, \tau_0^2 / \lambda)$,
$\lambda \sim \mathrm{Gamma}(\alpha_0, \beta_0)$. -/
def normalGammaPriorMuDensity (μ₀ τ₀Sq α₀ β₀ μ : ℝ) : ℝ :=
  ∫ lam, gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ ∂gammaMeasure α₀ β₀

/-- Unfolding lemma for `normalGammaPriorMuDensity`. -/
lemma normalGammaPriorMuDensity_def (μ₀ τ₀Sq α₀ β₀ : ℝ) :
    normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ = fun μ : ℝ ↦
      ∫ lam, gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ ∂gammaMeasure α₀ β₀ := by rfl

@[simp, grind =]
lemma normalGammaPriorMuDensity_apply (μ₀ τ₀Sq α₀ β₀ μ : ℝ) :
    normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ =
      ∫ lam, gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ ∂gammaMeasure α₀ β₀ := by rfl

/-- Closed-form Student-$t$ formula for the marginal prior density `normalGammaPriorMuDensity`
when `0 < τ₀Sq`, `0 < α₀`, and `0 < β₀`. -/
theorem normalGammaPriorMuDensity_eq (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (μ : ℝ) :
    normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ =
      (Gamma ((1 + 2 * α₀) / 2) / (Gamma (1 / 2) * Gamma (2 * α₀ / 2))) *
        (1 / √(2 * τ₀Sq * β₀)) *
        (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) ^ (-((1 + 2 * α₀) / 2)) := by
  let q : ℝ := (μ - μ₀) ^ 2 / τ₀Sq
  have hq : 0 ≤ q := by positivity
  have hp : 0 < (1 / 2 : ℝ) + α₀ := by linarith
  rw [normalGammaPriorMuDensity_apply]
  have hae : (fun lam : ℝ ↦ gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ) =ᵐ[gammaMeasure α₀ β₀]
      fun lam : ℝ ↦ (√(2 * π * τ₀Sq))⁻¹ * (lam ^ (1 / 2 : ℝ) * exp (-(lam / 2) * q)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α₀ β₀] with lam hlam
    rw [gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal (τ₀Sq / lam) (div_pos hτ₀ hlam).le, inv_sqrt_two_pi_div_eq hτ₀,
      show -(μ - μ₀) ^ 2 / (2 * (τ₀Sq / lam)) = -(lam / 2) * q by
        dsimp only [q]; field_simp [hτ₀.ne', hlam.ne'],
      mul_assoc]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_rpow_mul_exp_half_gammaMeasure hα₀ hβ₀ hp hq]
  have hquad_pos : 0 < 1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀) := by positivity
  rw [show (q + 2 * β₀) / 2 = β₀ * (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) by
        dsimp only [q]; field_simp [hτ₀.ne', hβ₀.ne']; ring,
    show (1 / 2 : ℝ) + α₀ = (1 + 2 * α₀) / 2 by ring,
    show 2 * α₀ / 2 = α₀ by ring,
    Real.mul_rpow hβ₀.le hquad_pos.le, Real.Gamma_one_half_eq]
  have hβ_pow : β₀ ^ α₀ * β₀ ^ (-((1 + 2 * α₀) / 2)) = (√β₀)⁻¹ := by
    rw [← Real.rpow_add hβ₀, show α₀ + -((1 + 2 * α₀) / 2) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hβ₀.le, ← Real.sqrt_eq_rpow]
  have hsqrt_split : (√(2 * π * τ₀Sq))⁻¹ * (√β₀)⁻¹ = (√π)⁻¹ * (1 / √(2 * τ₀Sq * β₀)) := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity),
      show 2 * π * τ₀Sq * β₀ = π * (2 * τ₀Sq * β₀) by ring,
      Real.sqrt_mul Real.pi_pos.le, mul_inv, one_div]
  have hG : Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : (√(2 * π * τ₀Sq))⁻¹ *
        (β₀ ^ α₀ / Gamma α₀ * Gamma ((1 + 2 * α₀) / 2) *
          (β₀ ^ (-((1 + 2 * α₀) / 2)) *
            (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) ^ (-((1 + 2 * α₀) / 2)))) =
      ((√(2 * π * τ₀Sq))⁻¹ * (β₀ ^ α₀ * β₀ ^ (-((1 + 2 * α₀) / 2)))) *
        (Gamma ((1 + 2 * α₀) / 2) / Gamma α₀) *
        (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) ^ (-((1 + 2 * α₀) / 2)) := by ring
  rw [h1, hβ_pow, hsqrt_split]
  field_simp [hG, hpi]

/-- Identification of `normalGammaPriorMuDensity` with the location-scale Student-$t$ density
`studentTPDFReal (2 * α₀) ((μ - μ₀) / s₀) / s₀` of scale `s₀ = √(τ₀Sq * β₀ / α₀)`. -/
theorem normalGammaPriorMuDensity_eq_studentTPDFReal (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (μ : ℝ) :
    normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ =
      studentTPDFReal (2 * α₀) ((μ - μ₀) / √(τ₀Sq * β₀ / α₀)) / √(τ₀Sq * β₀ / α₀) := by
  let s₀ : ℝ := √(τ₀Sq * β₀ / α₀)
  have hs₀_sq : s₀ ^ 2 = τ₀Sq * β₀ / α₀ := Real.sq_sqrt (by positivity)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have h2α : 0 < 2 * α₀ := by linarith
  rw [normalGammaPriorMuDensity_eq μ₀ hτ₀ hα₀ hβ₀ μ,
    TauCeti.Probability.studentTPDFReal_of_pos h2α, Real.Gamma_one_half_eq]
  have h2 : √(2 * α₀ * π) * s₀ = √π * √(2 * τ₀Sq * β₀) := by
    dsimp only [s₀]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul Real.pi_pos.le]
    congr 1; field_simp [hα₀.ne']
  rw [show (2 * α₀ + 1) / 2 = (1 + 2 * α₀) / 2 by ring,
    show ((μ - μ₀) / s₀) ^ 2 / (2 * α₀) = (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀) by
      rw [div_pow, hs₀_sq]; field_simp [hα₀.ne', hτ₀.ne', hβ₀.ne']]
  have hG : Gamma (2 * α₀ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrt : √(2 * τ₀Sq * β₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrtν : √(2 * α₀ * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    Gamma ((1 + 2 * α₀) / 2) / (√π * Gamma (2 * α₀ / 2)) * (1 / √(2 * τ₀Sq * β₀)) *
        (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) ^ (-((1 + 2 * α₀) / 2))
        = Gamma ((1 + 2 * α₀) / 2) / ((√π * √(2 * τ₀Sq * β₀)) * Gamma (2 * α₀ / 2)) *
            (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) ^ (-((1 + 2 * α₀) / 2)) := by
          field_simp [hG, hpi, hrt]
    _ = Gamma ((1 + 2 * α₀) / 2) / ((√(2 * α₀ * π) * s₀) * Gamma (2 * α₀ / 2)) *
          (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) ^ (-((1 + 2 * α₀) / 2)) := by rw [← h2]
    _ = Gamma ((1 + 2 * α₀) / 2) / (√(2 * α₀ * π) * Gamma (2 * α₀ / 2)) *
          (1 + (μ - μ₀) ^ 2 / (2 * τ₀Sq * β₀)) ^ (-((1 + 2 * α₀) / 2)) / s₀ := by
          field_simp [hG, hrtν, hs₀_pos.ne']

/-- Value of the marginal prior density `normalGammaPriorMuDensity` at the hypothesized point
`μ = μ₀`. -/
theorem normalGammaPriorMuDensity_at_null (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ₀ =
      (Gamma ((1 + 2 * α₀) / 2) / (Gamma (1 / 2) * Gamma (2 * α₀ / 2))) / √(2 * τ₀Sq * β₀) := by
  rw [normalGammaPriorMuDensity_eq μ₀ hτ₀ hα₀ hβ₀ μ₀]; simp [div_eq_mul_inv]

/-- Strict positivity of `normalGammaPriorMuDensity` everywhere on `ℝ` for valid hyperparameters. -/
theorem normalGammaPriorMuDensity_pos (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (μ : ℝ) :
    0 < normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ := by
  rw [normalGammaPriorMuDensity_eq_studentTPDFReal μ₀ hτ₀ hα₀ hβ₀ μ]
  exact div_pos (TauCeti.Probability.studentTPDFReal_pos (by linarith) _)
    (Real.sqrt_pos.mpr (by positivity))

/-- Marginal posterior Lebesgue density $\pi_\mu(\mu \mid x)$ of $\mu$ given sample $x$ under the
continuous normal-gamma prior, defined via Bayes' theorem as the marginal integral of the joint
likelihood-prior density divided by `normalGammaSlabPredictive`. -/
def normalGammaPostMuDensity (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  (∫ lam, normalSampleLikelihood n μ lam⁻¹ x *
      gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ ∂gammaMeasure α₀ β₀) /
    normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x

/-- Unfolding lemma for `normalGammaPostMuDensity`. -/
lemma normalGammaPostMuDensity_def (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x = fun μ : ℝ ↦
      (∫ lam, normalSampleLikelihood n μ lam⁻¹ x *
          gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ ∂gammaMeasure α₀ β₀) /
        normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by rfl

@[simp, grind =]
lemma normalGammaPostMuDensity_apply (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) (μ : ℝ) :
    normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x μ =
      (∫ lam, normalSampleLikelihood n μ lam⁻¹ x *
          gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ ∂gammaMeasure α₀ β₀) /
        normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by rfl

/-- **Normal-gamma posterior conjugacy**: the marginal posterior density `normalGammaPostMuDensity`
equals `normalGammaPriorMuDensity` evaluated at the updated conjugate hyperparameters
`normalGammaPostMean n μ₀ τ₀Sq x`, `(n + 1 / τ₀Sq)⁻¹`, `(n + 2 * α₀) / 2`, and
`normalGammaPostBeta n μ₀ τ₀Sq β₀ x / 2`. -/
theorem normalGammaPostMuDensity_eq_priorMuDensity (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) (μ : ℝ) :
    normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x μ =
      normalGammaPriorMuDensity (normalGammaPostMean n μ₀ τ₀Sq x) ((n : ℝ) + 1 / τ₀Sq)⁻¹
        (((n : ℝ) + 2 * α₀) / 2) (normalGammaPostBeta n μ₀ τ₀Sq β₀ x / 2) μ := by
  let κ : ℝ := (n : ℝ) + 1 / τ₀Sq
  let m : ℝ := normalGammaPostMean n μ₀ τ₀Sq x
  let βx : ℝ := normalGammaPostBeta n μ₀ τ₀Sq β₀ x
  let α' : ℝ := ((n : ℝ) + 2 * α₀) / 2
  let β' : ℝ := βx / 2
  have h1 : 0 < 1 + (n : ℝ) * τ₀Sq := by positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hα' : 0 < α' := by dsimp only [α']; positivity
  have hβx : 0 < βx := normalGammaPostBeta_pos n μ₀ hτ₀ hβ₀ x
  have hβ' : 0 < β' := half_pos hβx
  rw [normalGammaPostMuDensity_apply, normalGammaPriorMuDensity_apply,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα₀ hβ₀,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα' hβ', ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  simp only [smul_eq_mul]
  rw [normalSampleLikelihood_inv_eq n μ hlam x, div_two_pi_rpow_half_nat n hlam,
    normalGammaSlabPredictive_eq n μ₀ hτ₀ hα₀ hβ₀ x,
    (normalGammaPostBeta_eq_inv_one_add n μ₀ hτ₀ β₀ x).symm,
    gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal (τ₀Sq / lam) (div_pos hτ₀ hlam).le,
    Real.coe_toNNReal (κ⁻¹ / lam) (div_pos (inv_pos.mpr hκ) hlam).le,
    inv_sqrt_two_pi_div_eq hτ₀, inv_sqrt_two_pi_div_eq (inv_pos.mpr hκ)]
  have hpow : lam ^ (α₀ - 1) * (lam ^ ((n : ℝ) / 2) * lam ^ (1 / 2 : ℝ)) =
      lam ^ (α' - 1) * lam ^ (1 / 2 : ℝ) := by
    rw [← mul_assoc, ← Real.rpow_add hlam]
    congr 2; dsimp only [α']; ring
  have hexp : exp (-(β₀ * lam)) *
        (exp (-(lam / 2) * (sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ) ^ 2)) *
          exp (-(μ - μ₀) ^ 2 / (2 * (τ₀Sq / lam)))) =
      exp (-(β' * lam)) * exp (-(μ - m) ^ 2 / (2 * (κ⁻¹ / lam))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hq1 : -(μ - μ₀) ^ 2 / (2 * (τ₀Sq / lam)) = -(lam / 2) * ((μ - μ₀) ^ 2 / τ₀Sq) := by
      field_simp [hτ₀.ne', hlam.ne']
    have hq2 : -(μ - m) ^ 2 / (2 * (κ⁻¹ / lam)) = -(lam / 2) * (κ * (μ - m) ^ 2) := by
      field_simp [hκ.ne', hlam.ne']
    rw [hq1, hq2]
    have hcs := complete_square_normalGamma n μ₀ hτ₀ (sampleMean x) μ
    have hβ_alt := normalGammaPostBeta_eq_inv_one_add n μ₀ hτ₀ β₀ x
    dsimp only [β', βx, m, κ] at hq2 ⊢
    rw [normalGammaPostMean_apply, hβ_alt]
    linear_combination -(lam / 2) * hcs
  have hrad : (√(2 * π * τ₀Sq))⁻¹ / (1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) = (√(2 * π * κ⁻¹))⁻¹ := by
    rw [Real.rpow_neg h1.le, div_inv_eq_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv (2 * π * τ₀Sq),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    have hκ_eq : κ = (1 + (n : ℝ) * τ₀Sq) / τ₀Sq := by
      dsimp only [κ]; field_simp [hτ₀.ne']; ring
    rw [hκ_eq]; field_simp [hτ₀.ne', h1.ne', Real.pi_ne_zero]
  have hs_eq : (n : ℝ) / 2 + α₀ = α' := by dsimp only [α']; ring
  rw [hs_eq, Real.rpow_neg hβ'.le]
  have hC1 : (2 * π) ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hC2 : β₀ ^ α₀ / Gamma α₀ ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hβ₀ _).ne' (Real.Gamma_pos_of_pos hα₀).ne'
  have hG : Gamma α' ≠ 0 := (Real.Gamma_pos_of_pos hα').ne'
  have hβp : β' ^ α' ≠ 0 := (Real.rpow_pos_of_pos hβ' _).ne'
  have h1p : (1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  calc
    β₀ ^ α₀ / Gamma α₀ * lam ^ (α₀ - 1) * exp (-(β₀ * lam)) *
        ((2 * π) ^ (-(n : ℝ) / 2) * lam ^ ((n : ℝ) / 2) *
          exp (-(lam / 2) * (sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ) ^ 2)) *
          ((√(2 * π * τ₀Sq))⁻¹ * lam ^ (1 / 2 : ℝ) * exp (-(μ - μ₀) ^ 2 / (2 * (τ₀Sq / lam))))) /
        ((1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) * (2 * π) ^ (-(n : ℝ) / 2) *
          (β₀ ^ α₀ / Gamma α₀) * Gamma α' * (β' ^ α')⁻¹)
        = (((2 * π) ^ (-(n : ℝ) / 2) * (β₀ ^ α₀ / Gamma α₀)) * (√(2 * π * τ₀Sq))⁻¹ *
            (lam ^ (α₀ - 1) * (lam ^ ((n : ℝ) / 2) * lam ^ (1 / 2 : ℝ))) *
            (exp (-(β₀ * lam)) *
              (exp (-(lam / 2) * (sampleSumSqDev x + (n : ℝ) * (sampleMean x - μ) ^ 2)) *
                exp (-(μ - μ₀) ^ 2 / (2 * (τ₀Sq / lam)))))) /
          ((1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ)) *
            ((2 * π) ^ (-(n : ℝ) / 2) * (β₀ ^ α₀ / Gamma α₀)) * Gamma α' * (β' ^ α')⁻¹) := by ring
    _ = ((√(2 * π * τ₀Sq))⁻¹ / (1 + (n : ℝ) * τ₀Sq) ^ (-(1 / 2 : ℝ))) * (β' ^ α' / Gamma α') *
          (lam ^ (α' - 1) * lam ^ (1 / 2 : ℝ)) *
          (exp (-(β' * lam)) * exp (-(μ - m) ^ 2 / (2 * (κ⁻¹ / lam)))) := by
          rw [hpow, hexp]; field_simp [hC1, hC2, hG, hβp, h1p]
    _ = β' ^ α' / Gamma α' * lam ^ (α' - 1) * exp (-(β' * lam)) *
          ((√(2 * π * κ⁻¹))⁻¹ * lam ^ (1 / 2 : ℝ) * exp (-(μ - m) ^ 2 / (2 * (κ⁻¹ / lam)))) := by
          rw [hrad]; ring

/-- Closed-form Student-$t$ formula for the marginal posterior density `normalGammaPostMuDensity`
in terms of `normalGammaPostMean` (`μ(x)`) and `normalGammaPostBeta` (`β(x)`). -/
theorem normalGammaPostMuDensity_eq (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) (μ : ℝ) :
    normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x μ =
      (Gamma (((n : ℝ) + 1 + 2 * α₀) / 2) /
          (Gamma (1 / 2) * Gamma (((n : ℝ) + 2 * α₀) / 2))) *
        (1 / √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x)) *
        (1 + (μ - normalGammaPostMean n μ₀ τ₀Sq x) ^ 2 /
          (((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x)) ^
          (-(((n : ℝ) + 1 + 2 * α₀) / 2)) := by
  have hκ : 0 < ((n : ℝ) + 1 / τ₀Sq)⁻¹ := inv_pos.mpr (by positivity)
  have hα' : 0 < ((n : ℝ) + 2 * α₀) / 2 := by positivity
  have hβ' : 0 < normalGammaPostBeta n μ₀ τ₀Sq β₀ x / 2 :=
    half_pos (normalGammaPostBeta_pos n μ₀ hτ₀ hβ₀ x)
  rw [normalGammaPostMuDensity_eq_priorMuDensity n μ₀ hτ₀ hα₀ hβ₀ x μ,
    normalGammaPriorMuDensity_eq _ hκ hα' hβ' μ]
  have h1 : (1 + 2 * (((n : ℝ) + 2 * α₀) / 2)) / 2 = ((n : ℝ) + 1 + 2 * α₀) / 2 := by ring
  have h2 : 2 * (((n : ℝ) + 2 * α₀) / 2) / 2 = ((n : ℝ) + 2 * α₀) / 2 := by ring
  have h3 : 2 * ((n : ℝ) + 1 / τ₀Sq)⁻¹ * (normalGammaPostBeta n μ₀ τ₀Sq β₀ x / 2) =
      ((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x := by ring
  rw [h1, h2, h3]

/-- Identification of `normalGammaPostMuDensity` with the location-scale Student-$t$ density
`studentTPDFReal (n + 2 * α₀) ((μ - μ(x)) / s_post) / s_post` of scale
`s_post = √((n + 1 / τ₀Sq)⁻¹ * β(x) / (n + 2 * α₀))`. -/
theorem normalGammaPostMuDensity_eq_studentTPDFReal (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) (μ : ℝ) :
    normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x μ =
      studentTPDFReal ((n : ℝ) + 2 * α₀)
        ((μ - normalGammaPostMean n μ₀ τ₀Sq x) /
          √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x /
            ((n : ℝ) + 2 * α₀))) /
        √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x / ((n : ℝ) + 2 * α₀)) := by
  have hκ : 0 < ((n : ℝ) + 1 / τ₀Sq)⁻¹ := inv_pos.mpr (by positivity)
  have hα' : 0 < ((n : ℝ) + 2 * α₀) / 2 := by positivity
  have hβ' : 0 < normalGammaPostBeta n μ₀ τ₀Sq β₀ x / 2 :=
    half_pos (normalGammaPostBeta_pos n μ₀ hτ₀ hβ₀ x)
  rw [normalGammaPostMuDensity_eq_priorMuDensity n μ₀ hτ₀ hα₀ hβ₀ x μ,
    normalGammaPriorMuDensity_eq_studentTPDFReal _ hκ hα' hβ' μ,
    show 2 * (((n : ℝ) + 2 * α₀) / 2) = (n : ℝ) + 2 * α₀ by ring,
    show ((n : ℝ) + 1 / τ₀Sq)⁻¹ * (normalGammaPostBeta n μ₀ τ₀Sq β₀ x / 2) /
      (((n : ℝ) + 2 * α₀) / 2) =
      ((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x / ((n : ℝ) + 2 * α₀) by
      field_simp [hα'.ne']]

/-- Conditional prior predictive density $m(x \mid \mu = \mu_0)$ under the continuous normal-gamma
prior $\Pi$, where conditioning on $\mu = \mu_0$ updates the precision law to
$1/\sigma^2 \mid (\mu = \mu_0) \sim \mathrm{Gamma}(\alpha_0 + 1/2, \beta_0)$. -/
def normalGammaCondPredictive (n : ℕ) (μ₀ α₀ β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  normalGammaNullPredictive n μ₀ (α₀ + 1 / 2) β₀ x

/-- Unfolding lemma for `normalGammaCondPredictive`. -/
lemma normalGammaCondPredictive_def (n : ℕ) (μ₀ α₀ β₀ : ℝ) :
    normalGammaCondPredictive n μ₀ α₀ β₀ =
      normalGammaNullPredictive n μ₀ (α₀ + 1 / 2) β₀ := by rfl

@[simp, grind =]
lemma normalGammaCondPredictive_apply (n : ℕ) (μ₀ α₀ β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaCondPredictive n μ₀ α₀ β₀ x =
      ∫ lam, normalSampleLikelihood n μ₀ lam⁻¹ x ∂gammaMeasure (α₀ + 1 / 2) β₀ := by rfl

/-- Strict positivity of `normalGammaCondPredictive` when `0 < α₀` and `0 < β₀`. -/
theorem normalGammaCondPredictive_pos (n : ℕ) (μ₀ : ℝ) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    0 < normalGammaCondPredictive n μ₀ α₀ β₀ x :=
  normalGammaNullPredictive_pos n μ₀ (by linarith) hβ₀ x

/-- Marginal relative belief ratio $RB_\Psi(\mu_0 \mid x) = \pi_\mu(\mu_0 \mid x) / \pi_\mu(\mu_0)$
for $\Psi(\mu, \sigma^2) = \mu$ at $\mu_0$ under the continuous conjugate normal-gamma prior. -/
def normalGammaRelativeBelief (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x μ₀ / normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ₀

/-- Unfolding lemma for `normalGammaRelativeBelief`. -/
lemma normalGammaRelativeBelief_def (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) :
    normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ = fun x : Fin n → ℝ ↦
      normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x μ₀ /
        normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ₀ := by rfl

@[simp, grind =]
lemma normalGammaRelativeBelief_apply (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) :
    normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ x =
      normalGammaPostMuDensity n μ₀ τ₀Sq α₀ β₀ x μ₀ /
        normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ₀ := by rfl

/-- Exact Student-$t$ closed-form identity for the marginal relative belief ratio
`normalGammaRelativeBelief` when `0 < τ₀Sq`, `0 < α₀`, and `0 < β₀`. -/
theorem normalGammaRelativeBelief_eq_studentTRatio (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ x =
      ((Gamma (((n : ℝ) + 1 + 2 * α₀) / 2) /
          (Gamma (1 / 2) * Gamma (((n : ℝ) + 2 * α₀) / 2))) /
        (Gamma ((1 + 2 * α₀) / 2) / (Gamma (1 / 2) * Gamma (2 * α₀ / 2)))) *
        (√(2 * τ₀Sq * β₀) /
          √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x)) *
        (1 + (μ₀ - normalGammaPostMean n μ₀ τ₀Sq x) ^ 2 /
          (((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x)) ^
          (-(((n : ℝ) + 1 + 2 * α₀) / 2)) := by
  rw [normalGammaRelativeBelief_apply, normalGammaPostMuDensity_eq n μ₀ hτ₀ hα₀ hβ₀ x μ₀,
    normalGammaPriorMuDensity_at_null μ₀ hτ₀ hα₀ hβ₀]
  have hG0 : Gamma ((1 + 2 * α₀) / 2) / (Gamma (1 / 2) * Gamma (2 * α₀ / 2)) ≠ 0 := by
    have h1 : 0 < Gamma ((1 + 2 * α₀) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have h3 : 0 < Gamma (2 * α₀ / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hs0 : √(2 * τ₀Sq * β₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsp : √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr (by positivity))
      (normalGammaPostBeta_pos n μ₀ hτ₀ hβ₀ x))).ne'
  field_simp [hG0, hs0, hsp]

/-- Savage-Dickey representation of `normalGammaRelativeBelief`: the posterior-to-prior marginal
density ratio at `μ₀` equals the ratio `normalGammaCondPredictive / normalGammaSlabPredictive` of
the conditional prior predictive density given `μ = μ₀` to the marginal prior predictive density. -/
theorem normalGammaRelativeBelief_eq_savageDickey (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ x =
      normalGammaCondPredictive n μ₀ α₀ β₀ x / normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x := by
  have hprior_pos : 0 < normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ₀ :=
    normalGammaPriorMuDensity_pos μ₀ hτ₀ hα₀ hβ₀ μ₀
  have hα_half : 0 < α₀ + 1 / 2 := by linarith
  have hnum : (∫ lam, normalSampleLikelihood n μ₀ lam⁻¹ x *
        gaussianPDFReal μ₀ (τ₀Sq / lam).toNNReal μ₀ ∂gammaMeasure α₀ β₀) =
      normalGammaPriorMuDensity μ₀ τ₀Sq α₀ β₀ μ₀ *
        normalGammaCondPredictive n μ₀ α₀ β₀ x := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα₀ hβ₀,
      normalGammaCondPredictive_def,
      normalGammaNullPredictive_eq_integral_Ioi n μ₀ hα_half hβ₀ x,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    simp only [smul_eq_mul]
    rw [gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal (τ₀Sq / lam) (div_pos hτ₀ hlam).le, sub_self,
      show -(0 : ℝ) ^ 2 / (2 * (τ₀Sq / lam)) = 0 by ring, Real.exp_zero, mul_one,
      inv_sqrt_two_pi_div_eq hτ₀, TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      normalGammaPriorMuDensity_at_null μ₀ hτ₀ hα₀ hβ₀, Real.Gamma_one_half_eq]
    have hpow : lam ^ (α₀ - 1) * lam ^ (1 / 2 : ℝ) = lam ^ (α₀ + 1 / 2 - 1) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    have hβ_pow : β₀ ^ (α₀ + 1 / 2) = β₀ ^ α₀ * √β₀ := by
      rw [Real.rpow_add hβ₀, Real.sqrt_eq_rpow]
    have hsqrt_rel : √(2 * π * τ₀Sq) * √β₀ = √π * √(2 * τ₀Sq * β₀) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
    rw [show (1 + 2 * α₀) / 2 = α₀ + 1 / 2 by ring, show 2 * α₀ / 2 = α₀ by ring, hβ_pow]
    have hG1 : Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
    have hG2 : Gamma (α₀ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα_half).ne'
    have hrt1 : √(2 * π * τ₀Sq) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrt2 : √(2 * τ₀Sq * β₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrtβ : √β₀ ≠ 0 := (Real.sqrt_pos.mpr hβ₀).ne'
    have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc
      β₀ ^ α₀ / Gamma α₀ * lam ^ (α₀ - 1) * exp (-(β₀ * lam)) *
          (normalSampleLikelihood n μ₀ lam⁻¹ x * ((√(2 * π * τ₀Sq))⁻¹ * lam ^ (1 / 2 : ℝ)))
          = normalSampleLikelihood n μ₀ lam⁻¹ x * exp (-(β₀ * lam)) *
              (lam ^ (α₀ - 1) * lam ^ (1 / 2 : ℝ)) *
              (β₀ ^ α₀ / (Gamma α₀ * √(2 * π * τ₀Sq))) := by ring
      _ = normalSampleLikelihood n μ₀ lam⁻¹ x * exp (-(β₀ * lam)) *
            lam ^ (α₀ + 1 / 2 - 1) *
            ((β₀ ^ α₀ * √β₀) / (Gamma α₀ * (√(2 * π * τ₀Sq) * √β₀))) := by
            rw [hpow]; field_simp [hG1, hrt1, hrtβ]
      _ = normalSampleLikelihood n μ₀ lam⁻¹ x * exp (-(β₀ * lam)) *
            lam ^ (α₀ + 1 / 2 - 1) *
            ((β₀ ^ α₀ * √β₀) / (Gamma α₀ * (√π * √(2 * τ₀Sq * β₀)))) := by rw [hsqrt_rel]
      _ = Gamma (α₀ + 1 / 2) / (√π * Gamma α₀) / √(2 * τ₀Sq * β₀) *
            (normalSampleLikelihood n μ₀ lam⁻¹ x *
              (β₀ ^ α₀ * √β₀ / Gamma (α₀ + 1 / 2) *
                lam ^ (α₀ + 1 / 2 - 1) * exp (-(β₀ * lam)))) := by
            field_simp [hG1, hG2, hrt2, hpi]
  rw [normalGammaRelativeBelief_apply, normalGammaPostMuDensity_apply, hnum, div_div,
    mul_comm (normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x),
    mul_div_mul_left _ _ hprior_pos.ne']

/-- Exact proportionality bridge between `normalGammaRelativeBelief` and `normalGammaBayesFactor`:
their ratio `normalGammaCondPredictive / normalGammaNullPredictive` is strictly positive and
completely independent of the prior variance multiplier `τ₀Sq`. -/
theorem normalGammaRelativeBelief_eq_mul_bayesFactor (n : ℕ) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ x =
      (normalGammaCondPredictive n μ₀ α₀ β₀ x / normalGammaNullPredictive n μ₀ α₀ β₀ x) *
        normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ x := by
  have hm0 : normalGammaNullPredictive n μ₀ α₀ β₀ x ≠ 0 :=
    (normalGammaNullPredictive_pos n μ₀ hα₀ hβ₀ x).ne'
  have hm1 : normalGammaSlabPredictive n μ₀ τ₀Sq α₀ β₀ x ≠ 0 :=
    (normalGammaSlabPredictive_pos n μ₀ hτ₀ hα₀ hβ₀ x).ne'
  rw [normalGammaRelativeBelief_eq_savageDickey n μ₀ hτ₀ hα₀ hβ₀ x, normalGammaBayesFactor_apply]
  field_simp [hm0, hm1]

private def sourceDisplayedStudentTRatio (n : ℕ) (μ₀ τ₀Sq α₀ β₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ((Gamma (((n : ℝ) + 2 * α₀) / 2) /
      (Gamma (1 / 2) * Gamma (((n : ℝ) - 1 + 2 * α₀) / 2))) /
    (Gamma ((1 + 2 * α₀) / 2) / (Gamma (1 / 2) * Gamma (2 * α₀ / 2)))) *
    (√(τ₀Sq * β₀ / α₀) /
      √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x /
        ((n : ℝ) + 2 * α₀))) *
    (1 + ((n : ℝ) + 2 * α₀) * (μ₀ - normalGammaPostMean n μ₀ τ₀Sq x) ^ 2 /
      (((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ x)) ^
      (-(((n : ℝ) + 1 + 2 * α₀) / 2))

private lemma sourceDisplayed_ne_of_sampleMean_zero {x : Fin 2 → ℝ} (hx : sampleMean x = 0) :
    normalGammaRelativeBelief 2 0 1 1 1 x ≠ sourceDisplayedStudentTRatio 2 0 1 1 1 x := by
  let b : ℝ := normalGammaPostBeta 2 0 1 1 x
  have hb : 0 < b := normalGammaPostBeta_pos 2 0 one_pos one_pos x
  have hpost_m : normalGammaPostMean 2 0 1 x = 0 := by
    rw [normalGammaPostMean_apply, hx]; norm_num
  have hg5 : Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Gamma (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hg3 : Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √π := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi2 : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hrtb : √((1 / 3 : ℝ) * b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have htrue : normalGammaRelativeBelief 2 0 1 1 1 x =
      (3 / 2 : ℝ) * √2 / √((1 / 3 : ℝ) * b) := by
    rw [normalGammaRelativeBelief_eq_studentTRatio 2 0 one_pos one_pos one_pos x]
    push_cast
    change ((Gamma ((2 + 1 + 2 * 1) / 2) / (Gamma (1 / 2) * Gamma ((2 + 2 * 1) / 2))) /
          (Gamma ((1 + 2 * 1) / 2) / (Gamma (1 / 2) * Gamma (2 * 1 / 2)))) *
        (√(2 * 1 * 1) / √(((2 : ℝ) + 1 / 1)⁻¹ * b)) *
        (1 + (0 - normalGammaPostMean 2 0 1 x) ^ 2 / (((2 : ℝ) + 1 / 1)⁻¹ * b)) ^
          (-((2 + 1 + 2 * 1) / 2)) = _
    rw [hpost_m]
    norm_num [hg5, hg3, Real.Gamma_two, Real.Gamma_one, Real.Gamma_one_half_eq]
    field_simp [hpi, hrtb]
  have hdisp : sourceDisplayedStudentTRatio 2 0 1 1 1 x =
      (8 / π) / √((1 / 3 : ℝ) * b) := by
    dsimp only [sourceDisplayedStudentTRatio]
    change ((Gamma (((2 : ℝ) + 2 * 1) / 2) / (Gamma (1 / 2) * Gamma (((2 : ℝ) - 1 + 2 * 1) / 2))) /
          (Gamma ((1 + 2 * 1) / 2) / (Gamma (1 / 2) * Gamma (2 * 1 / 2)))) *
        (√((1 : ℝ) * 1 / 1) / √(((2 : ℝ) + 1 / 1)⁻¹ * b / ((2 : ℝ) + 2 * 1))) *
        (1 + ((2 : ℝ) + 2 * 1) * (0 - normalGammaPostMean 2 0 1 x) ^ 2 /
          (((2 : ℝ) + 1 / 1)⁻¹ * b)) ^ (-(((2 : ℝ) + 1 + 2 * 1) / 2)) = _
    have hsqrt4 : √(((1 / 3 : ℝ) * b) / 4) = √((1 / 3 : ℝ) * b) / 2 := by
      rw [Real.sqrt_div (by positivity : 0 ≤ (1 / 3 : ℝ) * b) 4,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hpost_m, show ((2 : ℝ) + 1 / 1)⁻¹ * b / ((2 : ℝ) + 2 * 1) =
        ((1 / 3 : ℝ) * b) / 4 by ring, hsqrt4]
    norm_num [hg3, Real.Gamma_two, Real.Gamma_one, Real.Gamma_one_half_eq]
    field_simp [hpi, Real.pi_ne_zero, hrtb]
    linear_combination -8 * hpi2
  rw [htrue, hdisp]
  intro heq
  field_simp [Real.pi_ne_zero, hrtb] at heq
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < π := Real.pi_pos
  have hsq : (3 * √2 * π) ^ 2 = (16 : ℝ) ^ 2 :=
    congrArg (· ^ 2) (show 3 * √2 * π = 16 by linarith)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith

/-- Concrete counterexample at `n = 2, μ₀ = 0, τ₀Sq = 1, α₀ = 1, β₀ = 1, x = (0, 0)` demonstrating
that the unedited intermediate Student-$t$ expression in the source text differs from the true
posterior-to-prior marginal density ratio `normalGammaRelativeBelief`. -/
theorem normalGammaRelativeBelief_ne_displayedFormula_zero_sample :
    normalGammaRelativeBelief 2 0 1 1 1 (fun _ : Fin 2 ↦ (0 : ℝ)) ≠
      ((Gamma (((2 : ℝ) + 2 * 1) / 2) /
          (Gamma (1 / 2) * Gamma (((2 : ℝ) - 1 + 2 * 1) / 2))) /
        (Gamma ((1 + 2 * 1) / 2) / (Gamma (1 / 2) * Gamma (2 * 1 / 2)))) *
        (√((1 : ℝ) * 1 / 1) /
          √(((2 : ℝ) + 1 / 1)⁻¹ *
            normalGammaPostBeta 2 0 1 1 (fun _ : Fin 2 ↦ (0 : ℝ)) / ((2 : ℝ) + 2 * 1))) *
        (1 + ((2 : ℝ) + 2 * 1) *
            (0 - normalGammaPostMean 2 0 1 (fun _ : Fin 2 ↦ (0 : ℝ))) ^ 2 /
          (((2 : ℝ) + 1 / 1)⁻¹ *
            normalGammaPostBeta 2 0 1 1 (fun _ : Fin 2 ↦ (0 : ℝ)))) ^
          (-(((2 : ℝ) + 1 + 2 * 1) / 2)) :=
  sourceDisplayed_ne_of_sampleMean_zero (by rw [sampleMean_apply]; simp)

/-- Non-constant sample counterexample at `n = 2, μ₀ = 0, τ₀Sq = 1, α₀ = 1, β₀ = 1, x = ![-1, 1]`
(with strictly positive residual sum of squares `sampleSumSqDev x = 2 > 0`) confirming the same
closed-form discrepancy on a non-degenerate sample. -/
theorem normalGammaRelativeBelief_ne_displayedFormula_nonconstant_sample :
    sampleSumSqDev (![-1, 1] : Fin 2 → ℝ) = 2 ∧
      normalGammaRelativeBelief 2 0 1 1 1 (![-1, 1] : Fin 2 → ℝ) ≠
        ((Gamma (((2 : ℝ) + 2 * 1) / 2) /
            (Gamma (1 / 2) * Gamma (((2 : ℝ) - 1 + 2 * 1) / 2))) /
          (Gamma ((1 + 2 * 1) / 2) / (Gamma (1 / 2) * Gamma (2 * 1 / 2)))) *
          (√((1 : ℝ) * 1 / 1) /
            √(((2 : ℝ) + 1 / 1)⁻¹ *
              normalGammaPostBeta 2 0 1 1 (![-1, 1] : Fin 2 → ℝ) / ((2 : ℝ) + 2 * 1))) *
          (1 + ((2 : ℝ) + 2 * 1) *
              (0 - normalGammaPostMean 2 0 1 (![-1, 1] : Fin 2 → ℝ)) ^ 2 /
            (((2 : ℝ) + 1 / 1)⁻¹ *
              normalGammaPostBeta 2 0 1 1 (![-1, 1] : Fin 2 → ℝ))) ^
            (-(((2 : ℝ) + 1 + 2 * 1) / 2)) := by
  have hm : sampleMean (![-1, 1] : Fin 2 → ℝ) = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_two]; simp
  refine ⟨?_, sourceDisplayed_ne_of_sampleMean_zero hm⟩
  rw [sampleSumSqDev_apply, Fin.sum_univ_two, hm]; norm_num

end RelativeBeliefRatio

/-! ### Section 5: Avoidance of Information Inconsistency and the Jeffreys-Lindley Paradox -/

section AsymptoticsAndJeffreysLindley

/-- **Avoidance of information inconsistency by the relative belief ratio**: along any filter where
`√n * |sampleMean (x k) - μ₀| → ∞` (`0 < n`, `0 < τ₀Sq`, `0 < α₀`, `0 < β₀`), the continuous-prior
marginal relative belief ratio `normalGammaRelativeBelief` converges to `0`. -/
theorem tendsto_normalGammaRelativeBelief_zero_of_tendsto_abs_sampleMean {ι : Type*} {l : Filter ι}
    {n : ℕ} (hn : 0 < n) (μ₀ : ℝ) {τ₀Sq α₀ β₀ : ℝ}
    (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) {x : ι → Fin n → ℝ}
    (hmean : Tendsto (fun k ↦ √(n : ℝ) * |sampleMean (x k) - μ₀|) l atTop) :
    Tendsto (fun k ↦ normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ (x k)) l (𝓝 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let C : ℝ := ((Gamma (((n : ℝ) + 1 + 2 * α₀) / 2) /
      (Gamma (1 / 2) * Gamma (((n : ℝ) + 2 * α₀) / 2))) /
    (Gamma ((1 + 2 * α₀) / 2) / (Gamma (1 / 2) * Gamma (2 * α₀ / 2)))) * √(2 * τ₀Sq * β₀)
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    have hG1 : 0 < Gamma (((n : ℝ) + 1 + 2 * α₀) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Gamma (((n : ℝ) + 2 * α₀) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hG3 : 0 < Gamma ((1 + 2 * α₀) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hG4 : 0 < Gamma (2 * α₀ / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hGhalf : 0 < Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hκ_pos : 0 < (n : ℝ) + 1 / τ₀Sq := by positivity
  let c₀ : ℝ := (((n : ℝ) + 1 / τ₀Sq)⁻¹) ^ 2 / τ₀Sq
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hu_top : Tendsto (fun k ↦ (n : ℝ) * (sampleMean (x k) - μ₀) ^ 2) l atTop := by
    have heq : (fun k ↦ (n : ℝ) * (sampleMean (x k) - μ₀) ^ 2) =
        fun k ↦ (√(n : ℝ) * |sampleMean (x k) - μ₀|) ^ 2 := by
      funext k; rw [mul_pow, Real.sq_sqrt hn_pos.le, sq_abs]
    rw [heq]; exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmean
  have hrad_arg_top : Tendsto
      (fun k ↦ ((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k)) l atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) (Tendsto.const_mul_atTop hc₀ hu_top)
    rw [normalGammaPostBeta_apply,
      show c₀ * ((n : ℝ) * (sampleMean (x k) - μ₀) ^ 2) =
        ((n : ℝ) + 1 / τ₀Sq)⁻¹ *
          (((n : ℝ) + 1 / τ₀Sq)⁻¹ * ((n : ℝ) * (sampleMean (x k) - μ₀) ^ 2 / τ₀Sq)) by
        dsimp only [c₀]; ring,
      mul_add, mul_add]
    have hrest : 0 ≤ ((n : ℝ) + 1 / τ₀Sq)⁻¹ * sampleSumSqDev (x k) +
        ((n : ℝ) + 1 / τ₀Sq)⁻¹ * (2 * β₀) :=
      add_nonneg (mul_nonneg (inv_nonneg.mpr hκ_pos.le) (sampleSumSqDev_nonneg (x k)))
        (by positivity)
    linarith
  have hsqrt_top : Tendsto
      (fun k ↦ √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k))) l atTop :=
    Real.tendsto_sqrt_atTop.comp hrad_arg_top
  have hupper_zero : Tendsto
      (fun k ↦ C * (√(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k)))⁻¹) l
      (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_zero
    (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [normalGammaRelativeBelief_eq_savageDickey n μ₀ hτ₀ hα₀ hβ₀ (x k)]
    exact div_nonneg (normalGammaCondPredictive_pos n μ₀ hα₀ hβ₀ (x k)).le
      (normalGammaSlabPredictive_pos n μ₀ hτ₀ hα₀ hβ₀ (x k)).le
  · rw [normalGammaRelativeBelief_eq_studentTRatio n μ₀ hτ₀ hα₀ hβ₀ (x k)]
    have hβx : 0 < normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k) :=
      normalGammaPostBeta_pos n μ₀ hτ₀ hβ₀ (x k)
    have hrpow_le : (1 + (μ₀ - normalGammaPostMean n μ₀ τ₀Sq (x k)) ^ 2 /
          (((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k))) ^
          (-(((n : ℝ) + 1 + 2 * α₀) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
        (neg_nonpos.mpr (by positivity))
    have hpref_nn : 0 ≤ C *
        (√(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k)))⁻¹ := by positivity
    rw [show ((Gamma (((n : ℝ) + 1 + 2 * α₀) / 2) /
            (Gamma (1 / 2) * Gamma (((n : ℝ) + 2 * α₀) / 2))) /
          (Gamma ((1 + 2 * α₀) / 2) / (Gamma (1 / 2) * Gamma (2 * α₀ / 2)))) *
          (√(2 * τ₀Sq * β₀) /
            √(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k))) =
        C * (√(((n : ℝ) + 1 / τ₀Sq)⁻¹ * normalGammaPostBeta n μ₀ τ₀Sq β₀ (x k)))⁻¹ by
      dsimp only [C]; ring]
    exact mul_le_of_le_one_right hpref_nn hrpow_le

/-- Explicit sample sequence witness (`k ↦ sampleWithStats n μ₀ sSq k`) demonstrating that while
`sampleSumSqDev` stays constant at `sSq` and `√n * |sampleMean - μ₀| → ∞`, the relative belief
ratio converges to `0` (`2 ≤ n`, `0 ≤ sSq`). -/
theorem relativeBeliefConsistencyWitnessSeq {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) {sSq τ₀Sq α₀ β₀ : ℝ}
    (hs : 0 ≤ sSq) (hτ₀ : 0 < τ₀Sq) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    (∀ k : ℕ, sampleSumSqDev (sampleWithStats n μ₀ sSq (k : ℝ)) = sSq) ∧
      Tendsto (fun k : ℕ ↦ √(n : ℝ) * |sampleMean (sampleWithStats n μ₀ sSq (k : ℝ)) - μ₀|)
        atTop atTop ∧
      Tendsto (fun k : ℕ ↦ normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀
          (sampleWithStats n μ₀ sSq (k : ℝ)))
        atTop (𝓝 0) := by
  obtain ⟨hss, hmean, _, _⟩ := informationInconsistencyWitnessSeq hn μ₀ hs hτ₀ hα₀ hβ₀
  exact ⟨hss, hmean,
    tendsto_normalGammaRelativeBelief_zero_of_tendsto_abs_sampleMean (by omega) μ₀ hτ₀ hα₀ hβ₀
      hmean⟩

/-- Unsigned one-sample Student $t$-statistic
$t = \sqrt{n} |\bar{x} - \mu_0| / \sqrt{s^2 / (n - 1)}$ for testing $H_0 : \mu = \mu_0$. -/
def sampleTStatistic (n : ℕ) (μ₀ : ℝ) (x : Fin n → ℝ) : ℝ :=
  √(n : ℝ) * |sampleMean x - μ₀| / √(sampleSumSqDev x / ((n : ℝ) - 1))

/-- Unfolding lemma for `sampleTStatistic`. -/
lemma sampleTStatistic_def (n : ℕ) (μ₀ : ℝ) :
    sampleTStatistic n μ₀ = fun x : Fin n → ℝ ↦
      √(n : ℝ) * |sampleMean x - μ₀| / √(sampleSumSqDev x / ((n : ℝ) - 1)) := by rfl

@[simp, grind =]
lemma sampleTStatistic_apply (n : ℕ) (μ₀ : ℝ) (x : Fin n → ℝ) :
    sampleTStatistic n μ₀ x =
      √(n : ℝ) * |sampleMean x - μ₀| / √(sampleSumSqDev x / ((n : ℝ) - 1)) := by rfl

/-- Every nonnegative Student $t$-statistic value `t₀ ≥ 0` is realized by an explicit sample of
size `n ≥ 2` with `sampleSumSqDev x = n - 1 > 0`. -/
theorem sampleTStatistic_sampleWithStats {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    sampleSumSqDev (sampleWithStats n μ₀ ((n : ℝ) - 1) (t₀ / √(n : ℝ))) = (n : ℝ) - 1 ∧
      0 < sampleSumSqDev (sampleWithStats n μ₀ ((n : ℝ) - 1) (t₀ / √(n : ℝ))) ∧
      sampleTStatistic n μ₀ (sampleWithStats n μ₀ ((n : ℝ) - 1) (t₀ / √(n : ℝ))) = t₀ := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hss := sampleSumSqDev_sampleWithStats hn μ₀ hn1_pos.le (t₀ / √(n : ℝ))
  refine ⟨hss, hss.symm ▸ hn1_pos, ?_⟩
  rw [sampleTStatistic_apply, hss, div_self hn1_pos.ne', Real.sqrt_one, div_one,
    sampleMean_sampleWithStats hn, add_sub_cancel_left, abs_of_nonneg (div_nonneg ht₀ hsqrt_pos.le),
    mul_div_cancel₀ _ hsqrt_pos.ne']

/-- **Jeffreys-Lindley diffuse-prior limit for the Bayes factor**: for any fixed sample
`x : Fin n → ℝ` (`0 < n`, `0 < α₀`, `0 < β₀`), as `τ₀Sq → ∞`, `normalGammaBayesFactor` diverges
to `+∞`. -/
theorem tendsto_normalGammaBayesFactor_atTop_of_tauSq {n : ℕ} (hn : 0 < n) (μ₀ : ℝ)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    Tendsto (fun τ₀Sq : ℝ ↦ normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ x) atTop atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hss : 0 ≤ sampleSumSqDev x := sampleSumSqDev_nonneg x
  let den : ℝ := (n : ℝ) * (sampleMean x - μ₀) ^ 2 + sampleSumSqDev x + 2 * β₀
  have hden_pos : 0 < den := add_pos_of_nonneg_of_pos (add_nonneg (by positivity) hss)
    (by positivity)
  have hnum_pos : 0 < sampleSumSqDev x + 2 * β₀ := add_pos_of_nonneg_of_pos hss (by positivity)
  let c₀ : ℝ := ((sampleSumSqDev x + 2 * β₀) / den) ^ ((n : ℝ) / 2 + α₀)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _
  have hlin_top : Tendsto (fun τ₀Sq : ℝ ↦ 1 + (n : ℝ) * τ₀Sq) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hn_pos tendsto_id)
  have hrpow_top : Tendsto (fun τ₀Sq : ℝ ↦ (1 + (n : ℝ) * τ₀Sq) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlin_top
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc₀_pos hrpow_top)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ₀Sq hτ₀
  rw [normalGammaBayesFactor_eq n μ₀ hτ₀ hα₀ hβ₀ x, mul_comm c₀]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow (div_nonneg hnum_pos.le hden_pos.le) ?_ (by positivity)
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hterm : 0 ≤ (1 + (n : ℝ) * τ₀Sq)⁻¹ * (n : ℝ) * (sampleMean x - μ₀) ^ 2 := by positivity
  linarith

/-- **Jeffreys-Lindley diffuse-prior limit for the relative belief ratio**: for any fixed sample
`x : Fin n → ℝ` (`0 < n`, `0 < α₀`, `0 < β₀`), as `τ₀Sq → ∞`, `normalGammaRelativeBelief`
diverges to `+∞`. -/
theorem tendsto_normalGammaRelativeBelief_atTop_of_tauSq {n : ℕ} (hn : 0 < n) (μ₀ : ℝ)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (x : Fin n → ℝ) :
    Tendsto (fun τ₀Sq : ℝ ↦ normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ x) atTop atTop := by
  let K : ℝ := normalGammaCondPredictive n μ₀ α₀ β₀ x / normalGammaNullPredictive n μ₀ α₀ β₀ x
  have hK_pos : 0 < K := div_pos (normalGammaCondPredictive_pos n μ₀ hα₀ hβ₀ x)
    (normalGammaNullPredictive_pos n μ₀ hα₀ hβ₀ x)
  have hmul := Tendsto.const_mul_atTop hK_pos
    (tendsto_normalGammaBayesFactor_atTop_of_tauSq hn μ₀ hα₀ hβ₀ x)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ₀Sq hτ₀
  exact (normalGammaRelativeBelief_eq_mul_bayesFactor n μ₀ hτ₀ hα₀ hβ₀ x).symm

/-- **Combined Jeffreys-Lindley paradox statement**: for every `n ≥ 2`, `0 < α₀`, `0 < β₀`, and
arbitrarily large prescribed Student $t$-statistic `t₀ ≥ 0`, there exists an explicit sample
`x : Fin n → ℝ` with `sampleSumSqDev x > 0` and `sampleTStatistic n μ₀ x = t₀` for which both
`normalGammaBayesFactor` and `normalGammaRelativeBelief` diverge to `+∞` as `τ₀Sq → ∞`. -/
theorem jeffreysLindley_normalGamma_tendsto_atTop {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ)
    {α₀ β₀ t₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (ht₀ : 0 ≤ t₀) :
    ∃ x : Fin n → ℝ, 0 < sampleSumSqDev x ∧ sampleTStatistic n μ₀ x = t₀ ∧
      Tendsto (fun τ₀Sq : ℝ ↦ normalGammaBayesFactor n μ₀ τ₀Sq α₀ β₀ x) atTop atTop ∧
      Tendsto (fun τ₀Sq : ℝ ↦ normalGammaRelativeBelief n μ₀ τ₀Sq α₀ β₀ x) atTop atTop := by
  have hn0 : 0 < n := by omega
  let x : Fin n → ℝ := sampleWithStats n μ₀ ((n : ℝ) - 1) (t₀ / √(n : ℝ))
  obtain ⟨_, hss_pos, ht⟩ := sampleTStatistic_sampleWithStats hn μ₀ ht₀
  exact ⟨x, hss_pos, ht,
    tendsto_normalGammaBayesFactor_atTop_of_tauSq hn0 μ₀ hα₀ hβ₀ x,
    tendsto_normalGammaRelativeBelief_atTop_of_tauSq hn0 μ₀ hα₀ hβ₀ x⟩

end AsymptoticsAndJeffreysLindley

end Papers.arxiv_2301_08994
