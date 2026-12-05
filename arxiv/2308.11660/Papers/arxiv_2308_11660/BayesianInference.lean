module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.LossFunctions
public import Papers.arxiv_2308_11660.PosteriorDistributions

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Distributions.Gamma.Measurability
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Conditional Posteriors and Bayesian Loss Estimation under T1–T2 Mixture Censoring

Formalizes Section 6 of K. K. Anakha and V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for
Lifetime Data Analysis* (`arXiv:2308.11660v1`, `mixture.tex:295-319`, Eqs. (9)–(13)):

1. **Conditional posterior of $\gamma$ given $(\delta, \underline{X})$** (§6, Eq. (12),
   `mixture.tex:313`):
   - Domain-guarded kernel `weibullCondPosteriorGammaKernel` ($\gamma > 0$), joint kernel
     factorization `weibullJointPosteriorKernel_eq_condGamma_mul`, 1D normalization and moment/MGF
     integrability for `weibullCondPosteriorGammaMeasure`, and Markov transition kernel
     `weibullCondPosteriorGammaMarkovKernel`.
2. **Conditional posterior of $\delta$ given $(\gamma, \underline{X})$ and disintegrations**
   (§6, Eq. (13), `mixture.tex:317`):
   - Exact normalized Gamma law `weibullCondPosteriorDeltaMeasure` and density
     `weibullCondPosteriorDeltaPDF`, marginal integration of `weibullJointPosteriorKernel`, Markov
     kernel `weibullCondPosteriorDeltaKernel`, and symmetric exact disintegrations of
     `weibullJointPosteriorMeasure` into both conditional posteriors
     (`weibullJointPosteriorMeasure_compProd_condDelta`,
     `weibullJointPosteriorMeasure_compProd_condGamma`).
3. **Squared-error and LINEX Bayes estimation** (§6, Eqs. (9)–(11), `mixture.tex:295-308`):
   - Squared-error risk optimality (`squaredErrorLoss`, `ProbabilityTheory.genQuadLoss`) and LINEX
     optimality (`ProbabilityTheory.linexLoss`, `ProbabilityTheory.linexBayesEst`,
     `paperLinexLoss`) instantiated on the joint posterior and both conditional posteriors, with
     closed-form Gamma mean, variance, and LINEX Bayes estimator formulas plus a concrete $w = 1$
     posterior counterexample (`linexBayesEst_ne_paperLinexLoss_minimizer`,
     `README.md#formalization-notes` Item 4).

## Main declarations

- `Papers.arxiv_2308_11660.weibullCondPosteriorGammaKernel`,
  `Papers.arxiv_2308_11660.weibullCondPosteriorGammaMeasure`,
  `Papers.arxiv_2308_11660.weibullCondPosteriorGammaMarkovKernel`
- `Papers.arxiv_2308_11660.weibullCondPosteriorDeltaMeasure`,
  `Papers.arxiv_2308_11660.weibullCondPosteriorDeltaPDF`,
  `Papers.arxiv_2308_11660.weibullCondPosteriorDeltaKernel`,
  `Papers.arxiv_2308_11660.weibullJointPosteriorKernel_div_integral_eq_gammaPDFReal`,
  `Papers.arxiv_2308_11660.weibullJointPosteriorMeasure_compProd_condDelta`,
  `Papers.arxiv_2308_11660.weibullJointPosteriorMeasure_compProd_condGamma`
- `Papers.arxiv_2308_11660.squaredErrorLoss`,
  `Papers.arxiv_2308_11660.squaredErrorRisk`,
  `Papers.arxiv_2308_11660.paperLinexLoss`,
  `Papers.arxiv_2308_11660.linexBayesEst_eq_neg_one_div_mul_log`,
  `Papers.arxiv_2308_11660.linexBayesEst_weibullCondPosteriorDeltaMeasure`,
  `Papers.arxiv_2308_11660.linexBayesEst_ne_paperLinexLoss_minimizer`

## Source correspondence

- `mixture.tex:297` (Eq. (9), squared error loss $L_{SE}$): `squaredErrorLoss`,
  `squaredErrorRisk`, `squaredErrorRisk_ge_posteriorMean`, `squaredErrorRisk_eq_posteriorMean_iff`,
  `squaredErrorRisk_jointGamma_ge_posteriorMean`, `squaredErrorRisk_jointDelta_ge_posteriorMean`,
  `squaredErrorRisk_condGamma_ge_posteriorMean`, `squaredErrorRisk_condDelta_ge_closedForm`,
  `integral_id_weibullCondPosteriorDeltaMeasure`.
- `mixture.tex:302, 306` (Eqs. (10)–(11), LINEX loss $L_{LL}$ and Bayes estimator
  $\hat{\theta}_{LL}$): `paperLinexLoss`, `paperLinexLoss_eq_linexLoss_neg`,
  `linexBayesEst_eq_neg_one_div_mul_log`, `paperLinexLoss_risk_ge_linexBayesEst_neg`,
  `paperLinexLoss_risk_jointGamma_ge`, `paperLinexLoss_risk_jointDelta_ge`,
  `paperLinexLoss_risk_condGamma_ge`, `linexBayesEst_weibullCondPosteriorDeltaMeasure`,
  `linexRisk_condDelta_ge_linexBayesEst`, `linexBayesEst_ne_paperLinexLoss_minimizer`.
- `mixture.tex:313` (Eq. (12), conditional posterior of $\gamma$):
  `weibullCondPosteriorGammaKernel`, `weibullJointPosteriorKernel_eq_condGamma_mul`,
  `weibullCondPosteriorGammaMeasure`, `isProbabilityMeasure_weibullCondPosteriorGammaMeasure`,
  `weibullCondPosteriorGammaMarkovKernel`, `weibullJointPosteriorMeasure_compProd_condGamma`.
- `mixture.tex:317` (Eq. (13), conditional posterior of $\delta$):
  `weibullCondPosteriorDeltaMeasure`, `weibullCondPosteriorDeltaPDF`,
  `isProbabilityMeasure_weibullCondPosteriorDeltaMeasure`,
  `integral_weibullJointPosteriorKernel_delta`,
  `weibullJointPosteriorKernel_div_integral_eq_gammaPDFReal`, `weibullCondPosteriorDeltaKernel`,
  `weibullJointPosteriorMeasure_compProd_condDelta`.

## Formalization Notes

- `mixture.tex:302, 306` (Eqs. (10)–(11), `README.md#formalization-notes` Item 4): Equation (10)
  writes the LINEX loss
  argument as $g(\theta) - \hat{g}(\theta)$ rather than $\hat{g}(\theta) - g(\theta)$, whereas
  Eq. (11) states $\hat{\theta}_{LL} = -\frac{1}{d}\log E_\theta[e^{-d\theta}]$ for
  `ProbabilityTheory.linexLoss d`. `linexBayesEst_ne_paperLinexLoss_minimizer` refutes equivalence
  on the genuine $w = 1$ conditional posterior
  `weibullCondPosteriorDeltaMeasure 1 1 (fun _ ↦ 1) 1 1 1 1 = gammaMeasure 2 2` at $d = 1$.
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal

/-! ### 1. Conditional Posterior of $\gamma$ given $(\delta, \underline{X})$ -/

section ConditionalPosteriorGamma

private lemma measurable_weibullQ_bi (n w : ℕ) (x : Fin w → ℝ) (U : ℝ) :
    Measurable (weibullQ n w x U) := by
  have h : weibullQ n w x U = fun γ : ℝ ↦ (∑ i : Fin w, x i ^ γ) + (n - w : ℕ) * U ^ γ :=
    funext (weibullQ_def n w x U)
  rw [h]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.pow measurable_id).add
    (measurable_const.mul (measurable_const.pow measurable_id))

private lemma weibullQ_nonneg_bi (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) (γ : ℝ) :
    0 ≤ weibullQ n w x U γ := by
  rw [weibullQ_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le γ)
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hU γ))

private lemma prod_x_rpow_sub_one_le_Q (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    {U : ℝ} (hU : 0 ≤ U) (γ : ℝ) :
    ∏ i : Fin w, x i ^ (γ - 1) ≤ (∏ i : Fin w, (x i)⁻¹) * weibullQ n w x U γ ^ w := by
  have hterm : ∀ i : Fin w, x i ^ (γ - 1) = (x i)⁻¹ * x i ^ γ := fun i ↦ by
    rw [Real.rpow_sub (hx i), Real.rpow_one, div_eq_inv_mul, mul_comm]
  simp_rw [hterm, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hx i)).le)
  have hQ_ge : ∀ i : Fin w, x i ^ γ ≤ weibullQ n w x U γ := fun i ↦ by
    have hxi_sum : x i ^ γ ≤ ∑ j : Fin w, x j ^ γ :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hx j).le γ) (Finset.mem_univ i)
    have htail : 0 ≤ (n - w : ℕ) * U ^ γ :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hU γ)
    rw [weibullQ_def]
    linarith
  calc ∏ i : Fin w, x i ^ γ
      ≤ ∏ _i : Fin w, weibullQ n w x U γ :=
        Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hx i).le γ) fun i _ ↦ hQ_ge i
    _ = weibullQ n w x U γ ^ w := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma lintegral_rpow_exp_neg_eq_bi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t : ℝ, ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) =
      ENNReal.ofReal (Real.Gamma a / r ^ a) := by
  have hconst_pos : 0 < r ^ a / Real.Gamma a :=
    div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos ha)
  have h_ae : (fun t : ℝ ↦ ENNReal.ofReal (r ^ a / Real.Gamma a) *
      ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) =ᵐ[volume]
      gammaPDF a r := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, ENNReal.ofReal_zero, mul_zero, gammaPDF_of_neg hlt]
    · rw [ite_eq_left hgt, ← ENNReal.ofReal_mul hconst_pos.le, gammaPDF_of_nonneg hgt.le]
      congr 1
      ring
  have hker_meas : Measurable
      (fun t : ℝ ↦ ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) :=
    (Measurable.ite measurableSet_Ioi
      ((measurable_id.pow_const (a - 1)).mul ((measurable_const_mul r).neg.exp))
      measurable_const).ennreal_ofReal
  have h1 : ENNReal.ofReal (r ^ a / Real.Gamma a) *
      (∫⁻ t : ℝ, ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) = 1 := by
    rw [← lintegral_const_mul _ hker_meas, lintegral_congr_ae h_ae,
      lintegral_gammaPDF_eq_one ha hr]
  have hinv : ENNReal.ofReal (r ^ a / Real.Gamma a)⁻¹ *
      (ENNReal.ofReal (r ^ a / Real.Gamma a) *
        ∫⁻ t : ℝ, ENNReal.ofReal (if 0 < t then t ^ (a - 1) * Real.exp (-(r * t)) else 0)) =
      ENNReal.ofReal (r ^ a / Real.Gamma a)⁻¹ * 1 := congrArg _ h1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hconst_pos.le),
    inv_mul_cancel₀ hconst_pos.ne', ENNReal.ofReal_one, one_mul, mul_one, inv_div] at hinv
  exact hinv

/-- **Equation (12) (`mixture.tex:313`)**: the conditional posterior kernel of $\gamma$ given
$(\delta, \underline{X})$ supported on $\gamma > 0$:
$\pi(\gamma \mid \delta, \underline{X}) \propto
\gamma^{\alpha_1 + w - 1} \left(\prod_{i=1}^w x_i^{\gamma - 1}\right)
\exp\left(-\delta \left[\sum_{i=1}^w x_i^\gamma + (n - w) U^\gamma\right] - \beta_1 \gamma\right)$.
-/
@[expose] noncomputable def weibullCondPosteriorGammaKernel (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ γ δ : ℝ) : ℝ :=
  if 0 < γ then
    γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
      Real.exp (-δ * weibullQ n w x U γ - β₁ * γ)
  else 0

/-- Definitional expansion of `weibullCondPosteriorGammaKernel`. -/
theorem weibullCondPosteriorGammaKernel_def (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ γ δ : ℝ) :
    weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ =
      if 0 < γ then
        γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
          Real.exp (-δ * weibullQ n w x U γ - β₁ * γ)
      else 0 := rfl

/-- Evaluation of `weibullCondPosteriorGammaKernel` for $\gamma > 0$. -/
theorem weibullCondPosteriorGammaKernel_of_pos (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ : ℝ) {γ : ℝ} (hγ : 0 < γ) (δ : ℝ) :
    weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ =
      γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
        Real.exp (-δ * weibullQ n w x U γ - β₁ * γ) :=
  ite_eq_left hγ

/-- `weibullCondPosteriorGammaKernel` vanishes for $\gamma \le 0$. -/
theorem weibullCondPosteriorGammaKernel_of_nonpos (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ : ℝ) {γ : ℝ} (hγ : γ ≤ 0) (δ : ℝ) :
    weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ = 0 :=
  ite_eq_right (not_lt.mpr hγ)

/-- Nonnegativity of `weibullCondPosteriorGammaKernel` when $x_i > 0$. -/
theorem weibullCondPosteriorGammaKernel_nonneg (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    (U α₁ β₁ γ δ : ℝ) :
    0 ≤ weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ := by
  rw [weibullCondPosteriorGammaKernel_def]
  split_ifs with hγ
  · have hprod : 0 ≤ ∏ i : Fin w, x i ^ (γ - 1) :=
      Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hx i) _).le
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hγ _).le hprod) (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `weibullCondPosteriorGammaKernel` for $\gamma > 0$ and $x_i > 0$. -/
theorem weibullCondPosteriorGammaKernel_pos (n w : ℕ) {x : Fin w → ℝ} (hx : ∀ i, 0 < x i)
    (U α₁ β₁ : ℝ) {γ : ℝ} (hγ : 0 < γ) (δ : ℝ) :
    0 < weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ := by
  rw [weibullCondPosteriorGammaKernel_of_pos n w x U α₁ β₁ hγ δ]
  have hprod : 0 < ∏ i : Fin w, x i ^ (γ - 1) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hγ _) hprod) (Real.exp_pos _)

/-- Joint measurability of `weibullCondPosteriorGammaKernel` in $(\delta, \gamma)$. -/
@[fun_prop]
theorem measurable_weibullCondPosteriorGammaKernel (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ weibullCondPosteriorGammaKernel n w x U α₁ β₁ p.2 p.1) := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hprod : Measurable (fun p : ℝ × ℝ ↦ ∏ i : Fin w, x i ^ (p.2 - 1)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_const.pow (measurable_snd.sub measurable_const)
  have hQ : Measurable (fun p : ℝ × ℝ ↦ weibullQ n w x U p.2) :=
    (measurable_weibullQ_bi n w x U).comp measurable_snd
  refine Measurable.ite hS ?_ measurable_const
  exact ((measurable_snd.pow measurable_const).mul hprod).mul
    (((measurable_fst.neg.mul hQ).sub (measurable_const.mul measurable_snd)).exp)

/-- For $\delta > 0$, the joint posterior kernel (Eq. (8)) factors into the conditional posterior
kernel of $\gamma$ (Eq. (12)) times $\delta^{\alpha_2 + w - 1} e^{-\delta \beta_2}$. -/
theorem weibullJointPosteriorKernel_eq_condGamma_mul (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ α₂ β₂ γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ =
      weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ *
        (δ ^ (α₂ + (w : ℝ) - 1) * Real.exp (-δ * β₂)) := by
  by_cases hγ : 0 < γ
  · rw [weibullJointPosteriorKernel_of_pos n w x U α₁ β₁ α₂ β₂ hγ hδ,
      weibullCondPosteriorGammaKernel_of_pos n w x U α₁ β₁ hγ δ]
    have hexp : Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ) =
        Real.exp (-δ * weibullQ n w x U γ - β₁ * γ) * Real.exp (-δ * β₂) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · have hnot : ¬ (0 < γ ∧ 0 < δ) := fun h ↦ hγ h.1
    rw [weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ hnot,
      weibullCondPosteriorGammaKernel_of_nonpos n w x U α₁ β₁ (not_lt.mp hγ) δ, zero_mul]

/-- **Normalized 1D conditional posterior probability measure of $\gamma$ given
$(\delta, \underline{X})$** (Eq. (12), `mixture.tex:313`), built on
`ProbabilityTheory.normalizedDensityMeasure`. -/
@[expose] noncomputable def weibullCondPosteriorGammaMeasure (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ δ : ℝ) : Measure ℝ :=
  normalizedDensityMeasure volume
    fun γ : ℝ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)

/-- Definitional expansion of `weibullCondPosteriorGammaMeasure`. -/
theorem weibullCondPosteriorGammaMeasure_def (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ δ : ℝ) :
    weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ =
      normalizedDensityMeasure volume
        fun γ : ℝ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ) :=
  rfl

private lemma lintegral_condGamma_moment_lt_top (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ : ℝ}
    (hα₁ : 0 < α₁) (hδ : 0 < δ) {p c₁ : ℝ} (_hp : 0 ≤ p) (hc₁ : c₁ < β₁) :
    (∫⁻ γ : ℝ, ENNReal.ofReal
      (γ ^ p * Real.exp (c₁ * γ) * weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) < ⊤ := by
  set β₁' := β₁ - c₁
  have hβ₁' : 0 < β₁' := sub_pos.mpr hc₁
  set a₁ := α₁ + (w : ℝ) + p
  have ha₁ : 0 < a₁ := by positivity
  set Cx := ∏ i : Fin w, (x i)⁻¹
  have hCx : 0 ≤ Cx := Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hx i)).le
  set Kbound := Cx * ((w.factorial : ℝ) / δ ^ w)
  have hKb : 0 ≤ Kbound := by positivity
  have hbound : ∀ γ : ℝ,
      ENNReal.ofReal (γ ^ p * Real.exp (c₁ * γ) *
        weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ) ≤
      ENNReal.ofReal Kbound *
        ENNReal.ofReal (if 0 < γ then γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) else 0) := by
    intro γ
    by_cases hγ : 0 < γ
    · have hg_nn : 0 ≤ γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) :=
        mul_nonneg (Real.rpow_pos_of_pos hγ _).le (Real.exp_pos _).le
      rw [ite_eq_left hγ, ← ENNReal.ofReal_mul hKb,
        weibullCondPosteriorGammaKernel_of_pos n w x U α₁ β₁ hγ δ]
      refine ENNReal.ofReal_le_ofReal ?_
      have hQ_nn : 0 ≤ weibullQ n w x U γ := weibullQ_nonneg_bi n w hx hU γ
      have hQexp_le : weibullQ n w x U γ ^ w * Real.exp (-δ * weibullQ n w x U γ) ≤
          (w.factorial : ℝ) / δ ^ w := by
        have hfac := Real.pow_div_factorial_le_exp (δ * weibullQ n w x U γ)
          (mul_nonneg hδ.le hQ_nn) w
        have hfac_pos : (0 : ℝ) < w.factorial := Nat.cast_pos.mpr (Nat.factorial_pos w)
        have hdw_pos : 0 < δ ^ w := pow_pos hδ w
        have hmul := mul_le_mul_of_nonneg_right hfac
          (mul_nonneg (div_nonneg hfac_pos.le hdw_pos.le)
            (Real.exp_pos (-δ * weibullQ n w x U γ)).le)
        have hL : (δ * weibullQ n w x U γ) ^ w / (w.factorial : ℝ) *
            ((w.factorial : ℝ) / δ ^ w * Real.exp (-δ * weibullQ n w x U γ)) =
            weibullQ n w x U γ ^ w * Real.exp (-δ * weibullQ n w x U γ) := by
          rw [mul_pow]
          field_simp [hfac_pos.ne', hdw_pos.ne']
        have hR : Real.exp (δ * weibullQ n w x U γ) *
            ((w.factorial : ℝ) / δ ^ w * Real.exp (-δ * weibullQ n w x U γ)) =
            (w.factorial : ℝ) / δ ^ w := by
          have hexp1 : Real.exp (δ * weibullQ n w x U γ) * Real.exp (-δ * weibullQ n w x U γ) =
              1 := by
            rw [← Real.exp_add, show δ * weibullQ n w x U γ + -δ * weibullQ n w x U γ = 0 by ring,
              Real.exp_zero]
          calc Real.exp (δ * weibullQ n w x U γ) *
                ((w.factorial : ℝ) / δ ^ w * Real.exp (-δ * weibullQ n w x U γ))
              = (Real.exp (δ * weibullQ n w x U γ) * Real.exp (-δ * weibullQ n w x U γ)) *
                  ((w.factorial : ℝ) / δ ^ w) := by ring
            _ = (w.factorial : ℝ) / δ ^ w := by rw [hexp1, one_mul]
        linarith [hmul, hL, hR]
      have hprod_le := prod_x_rpow_sub_one_le_Q n w hx hU γ
      have hprod_exp : (∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-δ * weibullQ n w x U γ) ≤
          Kbound := by
        calc (∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-δ * weibullQ n w x U γ)
            ≤ (Cx * weibullQ n w x U γ ^ w) * Real.exp (-δ * weibullQ n w x U γ) :=
              mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
          _ = Cx * (weibullQ n w x U γ ^ w * Real.exp (-δ * weibullQ n w x U γ)) := by ring
          _ ≤ Cx * ((w.factorial : ℝ) / δ ^ w) := mul_le_mul_of_nonneg_left hQexp_le hCx
          _ = Kbound := rfl
      have hγ_pow : γ ^ p * γ ^ (α₁ + (w : ℝ) - 1) = γ ^ (a₁ - 1) := by
        rw [← Real.rpow_add hγ]
        congr 1
        dsimp only [a₁]
        ring
      have hexp : Real.exp (c₁ * γ) * Real.exp (-δ * weibullQ n w x U γ - β₁ * γ) =
          Real.exp (-δ * weibullQ n w x U γ) * Real.exp (-(β₁' * γ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [β₁']
        ring
      calc γ ^ p * Real.exp (c₁ * γ) *
            (γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) *
              Real.exp (-δ * weibullQ n w x U γ - β₁ * γ))
          = ((∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-δ * weibullQ n w x U γ)) *
              (γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ))) := by
            calc _ = (γ ^ p * γ ^ (α₁ + (w : ℝ) - 1)) * (∏ i : Fin w, x i ^ (γ - 1)) *
                  (Real.exp (c₁ * γ) * Real.exp (-δ * weibullQ n w x U γ - β₁ * γ)) := by ring
              _ = _ := by rw [hγ_pow, hexp]; ring
        _ ≤ Kbound * (γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ))) :=
            mul_le_mul_of_nonneg_right hprod_exp hg_nn
    · rw [weibullCondPosteriorGammaKernel_of_nonpos n w x U α₁ β₁ (not_lt.mp hγ) δ, mul_zero,
        ENNReal.ofReal_zero]
      exact zero_le
  have hmeas : Measurable (fun γ : ℝ ↦
      ENNReal.ofReal (if 0 < γ then γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) else 0)) :=
    (Measurable.ite measurableSet_Ioi
      ((measurable_id.pow_const (a₁ - 1)).mul ((measurable_const_mul β₁').neg.exp))
      measurable_const).ennreal_ofReal
  calc (∫⁻ γ : ℝ, ENNReal.ofReal
          (γ ^ p * Real.exp (c₁ * γ) * weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ))
      ≤ ∫⁻ γ : ℝ, ENNReal.ofReal Kbound *
          ENNReal.ofReal (if 0 < γ then γ ^ (a₁ - 1) * Real.exp (-(β₁' * γ)) else 0) :=
        lintegral_mono hbound
    _ = ENNReal.ofReal Kbound * ENNReal.ofReal (Real.Gamma a₁ / β₁' ^ a₁) := by
        rw [lintegral_const_mul _ hmeas, lintegral_rpow_exp_neg_eq_bi ha₁ hβ₁']
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The normalizing constant $\int_{\mathbb{R}} \pi(\gamma \mid \delta, \underline{X})\,d\gamma$
of `weibullCondPosteriorGammaKernel` is strictly positive and finite. -/
theorem lintegral_weibullCondPosteriorGammaKernel_pos_and_lt_top (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ) :
    0 < (∫⁻ γ : ℝ, ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) ∧
      (∫⁻ γ : ℝ, ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) < ⊤ := by
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable
        (fun γ : ℝ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) :=
      ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
        measurable_prodMk_left).ennreal_ofReal
    rw [lintegral_pos_iff_support hmeas]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun γ : ℝ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) := by
      intro γ hγ
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact weibullCondPosteriorGammaKernel_pos n w hx U α₁ β₁ hγ δ
    have hvol : 0 < (volume : Measure ℝ) (Ioi (0 : ℝ)) := by
      rw [Real.volume_Ioi]
      exact pos_iff_ne_zero.mpr ENNReal.top_ne_zero
    exact hvol.trans_le (measure_mono hsub)
  · have h := lintegral_condGamma_moment_lt_top n w hx hU hα₁ hδ (p := 0) (c₁ := 0) le_rfl hβ₁
    simpa only [Real.rpow_zero, zero_mul, Real.exp_zero, mul_one, one_mul] using h

/-- For $\alpha_1, \beta_1, \delta, x_i > 0$ and $U \ge 0$, the 1D conditional posterior
`weibullCondPosteriorGammaMeasure` is a probability measure. -/
theorem isProbabilityMeasure_weibullCondPosteriorGammaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ) :
    IsProbabilityMeasure (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ) := by
  have ⟨hpos, htop⟩ :=
    lintegral_weibullCondPosteriorGammaKernel_pos_and_lt_top n w hx hU hα₁ hβ₁ hδ
  exact isProbabilityMeasure_normalizedDensityMeasure hpos htop.ne

/-- Almost every $\gamma$ under `weibullCondPosteriorGammaMeasure` is strictly positive. -/
theorem ae_pos_weibullCondPosteriorGammaMeasure (n w : ℕ) (x : Fin w → ℝ) (U α₁ β₁ δ : ℝ) :
    ∀ᵐ γ ∂weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ, 0 < γ := by
  have hS : MeasurableSet {γ : ℝ | ¬ (0 < γ)} := (measurableSet_Ioi (a := (0 : ℝ))).compl
  rw [ae_iff, weibullCondPosteriorGammaMeasure_def, normalizedDensityMeasure_apply _ _ hS]
  have hzero : (∫⁻ γ in {γ : ℝ | ¬ (0 < γ)},
      ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) = 0 := by
    have hmeas : Measurable
        (fun γ : ℝ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) :=
      ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
        measurable_prodMk_left).ennreal_ofReal
    refine (setLIntegral_eq_zero_iff hS hmeas).mpr (ae_of_all _ fun γ hγ ↦ ?_)
    rw [mem_ofPred_eq, not_lt] at hγ
    rw [weibullCondPosteriorGammaKernel_of_nonpos n w x U α₁ β₁ hγ δ, ENNReal.ofReal_zero]
  rw [hzero, mul_zero]

private lemma integrable_condGamma_of_bound (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ) {p c₁ : ℝ} (hp : 0 ≤ p) (hc₁ : c₁ < β₁)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ γ, 0 < γ → ‖f γ‖ ≤ γ ^ p * Real.exp (c₁ * γ)) :
    Integrable f (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ) := by
  have ⟨hpos, htop⟩ :=
    lintegral_weibullCondPosteriorGammaKernel_pos_and_lt_top n w hx hU hα₁ hβ₁ hδ
  have hK_meas : Measurable
      (fun γ : ℝ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)) :=
    ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
      measurable_prodMk_left).ennreal_ofReal
  rw [weibullCondPosteriorGammaMeasure_def,
    integrable_normalizedDensityMeasure_iff hK_meas hpos htop.ne]
  refine ⟨(hK_meas.ennreal_toReal.mul hf).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono fun γ ↦ ?_)
    (lintegral_condGamma_moment_lt_top n w hx hU hα₁ hδ hp hc₁)
  by_cases hγ : 0 < γ
  · have hK_nn : 0 ≤ weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ :=
      weibullCondPosteriorGammaKernel_nonneg n w hx U α₁ β₁ γ δ
    rw [ENNReal.toReal_ofReal hK_nn, norm_mul, Real.norm_of_nonneg hK_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ * ‖f γ‖
        ≤ weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ * (γ ^ p * Real.exp (c₁ * γ)) :=
          mul_le_mul_of_nonneg_left (hbound γ hγ) hK_nn
      _ = γ ^ p * Real.exp (c₁ * γ) * weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ := by ring
  · simp [weibullCondPosteriorGammaKernel_of_nonpos n w x U α₁ β₁ (not_lt.mp hγ) δ]

/-- First moment integrability of $\gamma$ under `weibullCondPosteriorGammaMeasure`. -/
theorem integrable_id_weibullCondPosteriorGammaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ) :
    Integrable id (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ) := by
  refine integrable_condGamma_of_bound n w hx hU hα₁ hβ₁ hδ
    (p := 1) (c₁ := 0) zero_le_one hβ₁ measurable_id fun γ hγ ↦ ?_
  simp [Real.norm_of_nonneg hγ.le]

/-- Second moment integrability of $\gamma$ under `weibullCondPosteriorGammaMeasure`. -/
theorem integrable_sq_weibullCondPosteriorGammaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ) :
    Integrable (fun γ : ℝ ↦ γ ^ 2) (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ) := by
  refine integrable_condGamma_of_bound n w hx hU hα₁ hβ₁ hδ
    (p := 2) (c₁ := 0) (by norm_num) hβ₁ (measurable_id.pow_const 2) fun γ _ ↦ ?_
  simp [Real.norm_of_nonneg (sq_nonneg γ)]

/-- Exponential moment integrability of $\exp(c_1 \gamma)$ ($c_1 < \beta_1$) under
`weibullCondPosteriorGammaMeasure`. -/
theorem integrable_exp_mul_weibullCondPosteriorGammaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ c₁ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ) (hc₁ : c₁ < β₁) :
    Integrable (fun γ : ℝ ↦ Real.exp (c₁ * γ))
      (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ) := by
  refine integrable_condGamma_of_bound n w hx hU hα₁ hβ₁ hδ
    (p := 0) (c₁ := c₁) le_rfl hc₁ (measurable_const_mul c₁).exp fun γ _ ↦ ?_
  simp [Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Conditional posterior distribution of $\gamma$ given $\delta$ as a `Kernel ℝ ℝ`, returning
`weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ` for $\delta > 0$ (and defaulting to $\delta = 1$
when $\delta \le 0$ so the kernel remains globally Markov). -/
noncomputable def weibullCondPosteriorGammaMarkovKernel (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ : ℝ) : Kernel ℝ ℝ :=
  ⟨fun δ ↦ weibullCondPosteriorGammaMeasure n w x U α₁ β₁ (if 0 < δ then δ else 1), by
    have hg : Measurable (fun δ : ℝ ↦ if 0 < δ then δ else (1 : ℝ)) :=
      Measurable.ite measurableSet_Ioi measurable_id measurable_const
    have hK_joint : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ p.2 p.1)) :=
      (measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).ennreal_ofReal
    have hbase : Measurable (fun δ' : ℝ ↦
        weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ') := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have htot : Measurable (fun δ' : ℝ ↦
          ∫⁻ γ : ℝ, ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ')) :=
        hK_joint.lintegral_prod_right'
      have hsub : Measurable (fun δ' : ℝ ↦
          ∫⁻ γ in s, ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ')) :=
        hK_joint.lintegral_prod_right'
      have hfun : (fun δ' : ℝ ↦ weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ' s) =
          fun δ' ↦ (∫⁻ γ : ℝ,
            ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ'))⁻¹ *
            ∫⁻ γ in s,
              ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ') := by
        ext δ'
        rw [weibullCondPosteriorGammaMeasure_def, normalizedDensityMeasure_apply _ _ hs]
      rw [hfun]
      exact (htot.inv).mul hsub
    exact hbase.comp hg⟩

/-- Evaluation of `weibullCondPosteriorGammaMarkovKernel` for $\delta > 0$. -/
@[simp]
theorem weibullCondPosteriorGammaMarkovKernel_apply_of_pos (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₁ β₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ δ =
      weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ := by
  change weibullCondPosteriorGammaMeasure n w x U α₁ β₁ (if 0 < δ then δ else 1) = _
  rw [ite_eq_left hδ]

/-- `weibullCondPosteriorGammaMarkovKernel` is a Markov kernel for $\alpha_1, \beta_1, x_i > 0$
and $U \ge 0$. -/
theorem isMarkovKernel_weibullCondPosteriorGammaMarkovKernel (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) :
    IsMarkovKernel (weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁) := by
  refine ⟨fun δ ↦ ?_⟩
  change IsProbabilityMeasure
    (weibullCondPosteriorGammaMeasure n w x U α₁ β₁ (if 0 < δ then δ else 1))
  refine isProbabilityMeasure_weibullCondPosteriorGammaMeasure n w hx hU hα₁ hβ₁ ?_
  split_ifs with hδ
  · exact hδ
  · exact zero_lt_one

end ConditionalPosteriorGamma

/-! ### 2. Conditional Posterior of $\delta$ given $(\gamma, \underline{X})$ and Disintegrations -/

section ConditionalPosteriorDelta

/-- **Equation (13) (`mixture.tex:317`)**: the conditional posterior probability law of $\delta$
given $(\gamma, \underline{X})$, defined on Mathlib's canonical `ProbabilityTheory.gammaMeasure`
carrier with shape $\alpha_2 + w$ and rate
$\beta_2 + Q(\gamma) = \beta_2 + \sum_{i=1}^w x_i^\gamma + (n - w) U^\gamma$. -/
@[expose] noncomputable def weibullCondPosteriorDeltaMeasure (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₂ β₂ γ : ℝ) : Measure ℝ :=
  gammaMeasure (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ)

/-- Definitional expansion of `weibullCondPosteriorDeltaMeasure`. -/
theorem weibullCondPosteriorDeltaMeasure_def (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₂ β₂ γ : ℝ) :
    weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ =
      gammaMeasure (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) := rfl

/-- The normalized conditional posterior density of $\delta$ given $(\gamma, \underline{X})$
(Eq. (13), `mixture.tex:317`), defined on Mathlib's `ProbabilityTheory.gammaPDFReal`. -/
@[expose] noncomputable def weibullCondPosteriorDeltaPDF (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₂ β₂ γ δ : ℝ) : ℝ :=
  gammaPDFReal (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) δ

/-- Definitional expansion of `weibullCondPosteriorDeltaPDF`. -/
theorem weibullCondPosteriorDeltaPDF_def (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₂ β₂ γ δ : ℝ) :
    weibullCondPosteriorDeltaPDF n w x U α₂ β₂ γ δ =
      gammaPDFReal (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) δ := rfl

/-- For $\alpha_2, \beta_2, x_i > 0$ and $U \ge 0$, the conditional posterior law
`weibullCondPosteriorDeltaMeasure` is a probability measure. -/
theorem isProbabilityMeasure_weibullCondPosteriorDeltaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (γ : ℝ) :
    IsProbabilityMeasure (weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ) :=
  isProbabilityMeasure_gammaMeasure (add_pos_of_pos_of_nonneg hα₂ (Nat.cast_nonneg w))
    (add_pos_of_pos_of_nonneg hβ₂ (weibullQ_nonneg_bi n w hx hU γ))

/-- Exact factorization of the joint posterior kernel (Eq. (8)) into a $\gamma$-only marginal factor
times the normalized conditional Gamma density `weibullCondPosteriorDeltaPDF` (Eq. (13)) for
$\gamma, \delta > 0$. -/
theorem weibullJointPosteriorKernel_eq_marginal_mul_condDeltaPDF (n w : ℕ) (x : Fin w → ℝ)
    (U α₁ β₁ α₂ β₂ : ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hα₂ : 0 < α₂ + (w : ℝ)) (hr : 0 < β₂ + weibullQ n w x U γ) :
    weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ =
      (Real.Gamma (α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) *
        γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-β₁ * γ)) *
        weibullCondPosteriorDeltaPDF n w x U α₂ β₂ γ δ := by
  rw [weibullJointPosteriorKernel_of_pos n w x U α₁ β₁ α₂ β₂ hγ hδ,
    weibullCondPosteriorDeltaPDF_def, gammaPDFReal_of_nonneg hδ.le]
  have hG : Real.Gamma (α₂ + (w : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hα₂).ne'
  have hr_pow : (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hr _).ne'
  have hexp : Real.exp (-δ * (β₂ + weibullQ n w x U γ) - β₁ * γ) =
      Real.exp (-β₁ * γ) * Real.exp (-((β₂ + weibullQ n w x U γ) * δ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [hG, hr_pow]

/-- **Marginalization of the joint posterior kernel over $\delta \in (0, \infty)$**:
for $\gamma > 0$, $\alpha_2 + w > 0$, and $\beta_2 + Q(\gamma) > 0$, integrating
`weibullJointPosteriorKernel` with respect to $\delta$ over $(0, \infty)$ yields
$\frac{\Gamma(\alpha_2 + w)}{(\beta_2 + Q(\gamma))^{\alpha_2 + w}}
\gamma^{\alpha_1 + w - 1} \left(\prod_{i=1}^w x_i^{\gamma - 1}\right) e^{-\beta_1 \gamma}$. -/
theorem integral_weibullJointPosteriorKernel_delta (n w : ℕ) (x : Fin w → ℝ)
    (U α₁ β₁ α₂ β₂ : ℝ) {γ : ℝ} (hγ : 0 < γ) (hα₂ : 0 < α₂ + (w : ℝ))
    (hr : 0 < β₂ + weibullQ n w x U γ) :
    (∫ δ in Ioi (0 : ℝ), weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ) =
      Real.Gamma (α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) *
        γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-β₁ * γ) := by
  set C := Real.Gamma (α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) *
    γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-β₁ * γ)
  have hcongr : EqOn (fun δ ↦ weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ)
      (fun δ ↦ C * gammaPDFReal (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) δ) (Ioi (0 : ℝ)) := by
    intro δ hδ
    exact weibullJointPosteriorKernel_eq_marginal_mul_condDeltaPDF n w x U α₁ β₁ α₂ β₂ hγ hδ
      hα₂ hr
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hint_one : ∫ δ in Ioi (0 : ℝ),
      gammaPDFReal (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) δ = 1 := by
    have hcongr2 : EqOn
        (fun δ ↦ gammaPDFReal (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) δ)
        (fun δ ↦ (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) / Real.Gamma (α₂ + (w : ℝ)) *
          (δ ^ (α₂ + (w : ℝ) - 1) * Real.exp (-((β₂ + weibullQ n w x U γ) * δ))))
        (Ioi (0 : ℝ)) := by
      intro δ hδ
      dsimp only
      rw [gammaPDFReal_of_nonneg (le_of_lt hδ), mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr2, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_Ioi hα₂ hr]
    have hG : Real.Gamma (α₂ + (w : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hα₂).ne'
    have hr_pow : (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hr _).ne'
    rw [Real.div_rpow zero_le_one hr.le, Real.one_rpow]
    field_simp [hG, hr_pow]
  rw [hint_one, mul_one]

/-- **Normalized conditional posterior density theorem for $\delta \mid (\gamma, \underline{X})$
(Eq. (13), `mixture.tex:317`)**: dividing the joint posterior kernel (Eq. (8)) by its marginal
integral over $\delta \in (0, \infty)$ yields the exact normalized Gamma density
`weibullCondPosteriorDeltaPDF n w x U α₂ β₂ γ δ` for $\gamma, \delta > 0$. -/
theorem weibullJointPosteriorKernel_div_integral_eq_gammaPDFReal (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) (U α₁ β₁ α₂ β₂ : ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hα₂ : 0 < α₂ + (w : ℝ)) (hr : 0 < β₂ + weibullQ n w x U γ) :
    weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ δ /
      (∫ t in Ioi (0 : ℝ), weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ γ t) =
      weibullCondPosteriorDeltaPDF n w x U α₂ β₂ γ δ := by
  rw [weibullJointPosteriorKernel_eq_marginal_mul_condDeltaPDF n w x U α₁ β₁ α₂ β₂ hγ hδ hα₂ hr,
    integral_weibullJointPosteriorKernel_delta n w x U α₁ β₁ α₂ β₂ hγ hα₂ hr]
  have hC_pos : 0 < Real.Gamma (α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) *
      γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-β₁ * γ) := by
    have hG : 0 < Real.Gamma (α₂ + (w : ℝ)) := Real.Gamma_pos_of_pos hα₂
    have hr_pow : 0 < (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) :=
      Real.rpow_pos_of_pos hr _
    have hγ_pow : 0 < γ ^ (α₁ + (w : ℝ) - 1) := Real.rpow_pos_of_pos hγ _
    have hprod : 0 < ∏ i : Fin w, x i ^ (γ - 1) :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
    positivity
  exact mul_div_cancel_left₀ _ hC_pos.ne'

/-- Conditional posterior distribution of $\delta$ given $\gamma$ as a Markov `Kernel ℝ ℝ`. -/
noncomputable def weibullCondPosteriorDeltaKernel (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₂ β₂ : ℝ) : Kernel ℝ ℝ :=
  ⟨fun γ ↦ weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ, by
    simpa only [Function.comp_def, weibullCondPosteriorDeltaMeasure_def] using
      measurable_gammaMeasure.comp
        ((measurable_const (a := α₂ + (w : ℝ))).prodMk
          ((measurable_weibullQ_bi n w x U).const_add β₂))⟩

/-- Pointwise evaluation of `weibullCondPosteriorDeltaKernel`. -/
@[simp]
theorem weibullCondPosteriorDeltaKernel_apply (n w : ℕ) (x : Fin w → ℝ) (U : ℝ)
    (α₂ β₂ γ : ℝ) :
    weibullCondPosteriorDeltaKernel n w x U α₂ β₂ γ =
      weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ := by
  change weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ = _
  rfl

/-- `weibullCondPosteriorDeltaKernel` is a Markov kernel for $\alpha_2, \beta_2, x_i > 0$,
$U \ge 0$. -/
theorem isMarkovKernel_weibullCondPosteriorDeltaKernel (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    IsMarkovKernel (weibullCondPosteriorDeltaKernel n w x U α₂ β₂) :=
  ⟨fun γ ↦ isProbabilityMeasure_weibullCondPosteriorDeltaMeasure n w hx hU hα₂ hβ₂ γ⟩

/-- **Exact joint-to-conditional posterior disintegration for $\delta \mid \gamma$ (Eqs. (8) and
(13), `mixture.tex:291, 317`)**: `weibullJointPosteriorMeasure` equals the composition product of
its $\gamma$-marginal and the conditional Gamma kernel `weibullCondPosteriorDeltaKernel`. -/
theorem weibullJointPosteriorMeasure_compProd_condDelta (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂).fst ⊗ₘ
        weibullCondPosteriorDeltaKernel n w x U α₂ β₂ =
      weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂ := by
  have := isProbabilityMeasure_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂
  have := isMarkovKernel_weibullCondPosteriorDeltaKernel n w hx hU hα₂ hβ₂
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  set μ := weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂
  set K : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)
  set Z := ∫⁻ p : ℝ × ℝ, K p
  have hK_meas : Measurable K :=
    (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal
  have hκ_meas : Measurable (fun γ ↦ weibullCondPosteriorDeltaKernel n w x U α₂ β₂ γ B) :=
    (weibullCondPosteriorDeltaKernel n w x U α₂ β₂).measurable_coe hB
  rw [Measure.compProd_apply_prod hA hB, Measure.fst]
  rw [setLIntegral_map hA hκ_meas measurable_fst]
  have hL : (∫⁻ p in Prod.fst ⁻¹' A, weibullCondPosteriorDeltaKernel n w x U α₂ β₂ p.1 B ∂μ) =
      Z⁻¹ * ∫⁻ p in Prod.fst ⁻¹' A,
        K p * weibullCondPosteriorDeltaKernel n w x U α₂ β₂ p.1 B := by
    rw [← lintegral_indicator (measurable_fst hA), ← lintegral_indicator (measurable_fst hA)]
    change (∫⁻ p, (Prod.fst ⁻¹' A).indicator
        (fun p ↦ weibullCondPosteriorDeltaKernel n w x U α₂ β₂ p.1 B) p ∂μ) = _
    have hf_meas : Measurable (fun p : ℝ × ℝ ↦ (Prod.fst ⁻¹' A).indicator
        (fun p ↦ weibullCondPosteriorDeltaKernel n w x U α₂ β₂ p.1 B) p) :=
      (hκ_meas.comp measurable_fst).indicator (measurable_fst hA)
    dsimp only [μ]
    rw [weibullJointPosteriorMeasure_def, lintegral_normalizedDensityMeasure _ hK_meas hf_meas]
    congr 1
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.1 ∈ A
    · simp [hp]
    · simp [hp]
  have hR : μ (A ×ˢ B) = Z⁻¹ * ∫⁻ p in A ×ˢ B, K p := by
    dsimp only [μ]
    rw [weibullJointPosteriorMeasure_def, normalizedDensityMeasure_apply _ _ (hA.prod hB)]
  rw [hL, hR]
  congr 1
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦
      K p * weibullCondPosteriorDeltaKernel n w x U α₂ β₂ p.1 B) :=
    hK_meas.mul (hκ_meas.comp measurable_fst)
  rw [Measure.volume_eq_prod, ← lintegral_indicator (measurable_fst hA),
    lintegral_prod _ (hmul_meas.indicator (measurable_fst hA)).aemeasurable,
    ← lintegral_indicator (hA.prod hB),
    lintegral_prod _ (hK_meas.indicator (hA.prod hB)).aemeasurable]
  refine lintegral_congr fun γ ↦ ?_
  by_cases hγA : γ ∈ A
  · have hL_sub : (fun δ : ℝ ↦ (Prod.fst ⁻¹' A).indicator
          (fun p ↦ K p * weibullCondPosteriorDeltaKernel n w x U α₂ β₂ p.1 B) (γ, δ)) =
        fun δ : ℝ ↦ K (γ, δ) * weibullCondPosteriorDeltaKernel n w x U α₂ β₂ γ B :=
      funext fun δ ↦ by simp [hγA]
    rw [hL_sub]
    by_cases hγ : 0 < γ
    · have hα₂' : 0 < α₂ + (w : ℝ) := add_pos_of_pos_of_nonneg hα₂ (Nat.cast_nonneg w)
      have hQ_nn : 0 ≤ weibullQ n w x U γ := weibullQ_nonneg_bi n w hx hU γ
      have hr : 0 < β₂ + weibullQ n w x U γ := add_pos_of_pos_of_nonneg hβ₂ hQ_nn
      set cγ := Real.Gamma (α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) *
        γ ^ (α₁ + (w : ℝ) - 1) * (∏ i : Fin w, x i ^ (γ - 1)) * Real.exp (-β₁ * γ)
      have hcγ_nn : 0 ≤ cγ := by
        have hG : 0 < Real.Gamma (α₂ + (w : ℝ)) := Real.Gamma_pos_of_pos hα₂'
        have hr_pow : 0 < (β₂ + weibullQ n w x U γ) ^ (α₂ + (w : ℝ)) :=
          Real.rpow_pos_of_pos hr _
        have hγ_pow : 0 < γ ^ (α₁ + (w : ℝ) - 1) := Real.rpow_pos_of_pos hγ _
        have hprod : 0 < ∏ i : Fin w, x i ^ (γ - 1) :=
          Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
        positivity
      have hfac_ae : (fun δ : ℝ ↦ K (γ, δ)) =ᵐ[volume]
          fun δ ↦ ENNReal.ofReal cγ *
            gammaPDF (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) δ := by
        filter_upwards [(volume : Measure ℝ).ae_ne 0] with δ hδ0
        rcases lt_or_gt_of_ne hδ0 with hδneg | hδpos
        · have hnot : ¬ (0 < γ ∧ 0 < δ) := fun h ↦ hδneg.not_gt h.2
          simp [K, weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ hnot,
            gammaPDF_of_neg hδneg]
        · dsimp only [K]
          rw [weibullJointPosteriorKernel_eq_marginal_mul_condDeltaPDF n w x U α₁ β₁ α₂ β₂
              hγ hδpos hα₂' hr, ENNReal.ofReal_mul hcγ_nn]
          rfl
      have hκB : weibullCondPosteriorDeltaKernel n w x U α₂ β₂ γ B =
          ∫⁻ δ in B, gammaPDF (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ) δ := by
        rw [weibullCondPosteriorDeltaKernel_apply, weibullCondPosteriorDeltaMeasure_def,
          gammaMeasure, withDensity_apply _ hB]
      have hint_tot : ∫⁻ δ : ℝ, K (γ, δ) = ENNReal.ofReal cγ := by
        rw [lintegral_congr_ae hfac_ae,
          lintegral_const_mul _ (measurable_gammaPDF _ _),
          lintegral_gammaPDF_eq_one hα₂' hr, mul_one]
      have h_rhs_sub : (∫⁻ δ : ℝ, (A ×ˢ B).indicator K (γ, δ)) = ∫⁻ δ in B, K (γ, δ) := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun δ ↦ ?_
        by_cases hδB : δ ∈ B <;> simp [hγA, hδB]
      have hK_slice : Measurable (fun δ : ℝ ↦ K (γ, δ)) := hK_meas.comp measurable_prodMk_left
      rw [lintegral_mul_const _ hK_slice, hint_tot, hκB, h_rhs_sub,
        ← lintegral_const_mul _ (measurable_gammaPDF _ _)]
      exact lintegral_congr_ae (ae_restrict_of_ae hfac_ae.symm)
    · have hzero : ∀ δ : ℝ, K (γ, δ) = 0 := fun δ ↦ by
        have hnot : ¬ (0 < γ ∧ 0 < δ) := fun h ↦ hγ h.1
        simp [K, weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ hnot]
      have h_ind : ∀ δ : ℝ, (A ×ˢ B).indicator K (γ, δ) = 0 := fun δ ↦ by
        by_cases hδ : (γ, δ) ∈ A ×ˢ B <;> simp [hδ, hzero]
      simp [hzero, h_ind]
  · simp [hγA]

/-- **Exact joint-to-conditional posterior disintegration for $\gamma \mid \delta$ (Eqs. (8) and
(12), `mixture.tex:291, 313`)**: swapping `(μ.snd ⊗ₘ weibullCondPosteriorGammaMarkovKernel)`
recovers the joint posterior `weibullJointPosteriorMeasure`. -/
theorem weibullJointPosteriorMeasure_compProd_condGamma (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    ((weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂).snd ⊗ₘ
        weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁).map Prod.swap =
      weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂ := by
  have := isProbabilityMeasure_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂
  have := isMarkovKernel_weibullCondPosteriorGammaMarkovKernel n w hx hU hα₁ hβ₁
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  set μ := weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂
  set K : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂ p.1 p.2)
  set Z := ∫⁻ p : ℝ × ℝ, K p
  have hK_meas : Measurable K :=
    (measurable_weibullJointPosteriorKernel n w x U α₁ β₁ α₂ β₂).ennreal_ofReal
  have hκ_meas : Measurable (fun δ ↦ weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ δ A) :=
    (weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁).measurable_coe hA
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hB hA, Measure.snd, setLIntegral_map hB hκ_meas measurable_snd]
  have hL : (∫⁻ p in Prod.snd ⁻¹' B,
        weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ p.2 A ∂μ) =
      Z⁻¹ * ∫⁻ p in Prod.snd ⁻¹' B,
        K p * weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ p.2 A := by
    rw [← lintegral_indicator (measurable_snd hB), ← lintegral_indicator (measurable_snd hB)]
    change (∫⁻ p, (Prod.snd ⁻¹' B).indicator
        (fun p ↦ weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ p.2 A) p ∂μ) = _
    have hf_meas : Measurable (fun p : ℝ × ℝ ↦ (Prod.snd ⁻¹' B).indicator
        (fun p ↦ weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ p.2 A) p) :=
      (hκ_meas.comp measurable_snd).indicator (measurable_snd hB)
    dsimp only [μ]
    rw [weibullJointPosteriorMeasure_def, lintegral_normalizedDensityMeasure _ hK_meas hf_meas]
    congr 1
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.2 ∈ B
    · simp [hp]
    · simp [hp]
  have hR : μ (A ×ˢ B) = Z⁻¹ * ∫⁻ p in A ×ˢ B, K p := by
    dsimp only [μ]
    rw [weibullJointPosteriorMeasure_def, normalizedDensityMeasure_apply _ _ (hA.prod hB)]
  rw [hL, hR]
  congr 1
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦
      K p * weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ p.2 A) :=
    hK_meas.mul (hκ_meas.comp measurable_snd)
  rw [Measure.volume_eq_prod, ← lintegral_indicator (measurable_snd hB),
    lintegral_prod_symm _ (hmul_meas.indicator (measurable_snd hB)).aemeasurable,
    ← lintegral_indicator (hA.prod hB),
    lintegral_prod_symm _ (hK_meas.indicator (hA.prod hB)).aemeasurable]
  refine lintegral_congr fun δ ↦ ?_
  by_cases hδB : δ ∈ B
  · have hL_sub : (fun γ : ℝ ↦ (Prod.snd ⁻¹' B).indicator
          (fun p ↦ K p * weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ p.2 A) (γ, δ)) =
        fun γ : ℝ ↦ K (γ, δ) * weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ δ A :=
      funext fun γ ↦ by simp [hδB]
    rw [hL_sub]
    by_cases hδ : 0 < δ
    · set Kγ : ℝ → ℝ≥0∞ :=
        fun γ ↦ ENNReal.ofReal (weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ)
      set cδ := δ ^ (α₂ + (w : ℝ) - 1) * Real.exp (-δ * β₂)
      have hcδ_nn : 0 ≤ cδ := mul_nonneg (Real.rpow_pos_of_pos hδ _).le (Real.exp_pos _).le
      have hKγ_meas : Measurable Kγ :=
        ((measurable_weibullCondPosteriorGammaKernel n w x U α₁ β₁).comp
          measurable_prodMk_left).ennreal_ofReal
      have hfac : ∀ γ : ℝ, K (γ, δ) = Kγ γ * ENNReal.ofReal cδ := fun γ ↦ by
        have hKγ_nn : 0 ≤ weibullCondPosteriorGammaKernel n w x U α₁ β₁ γ δ :=
          weibullCondPosteriorGammaKernel_nonneg n w hx U α₁ β₁ γ δ
        dsimp only [K, Kγ]
        rw [weibullJointPosteriorKernel_eq_condGamma_mul n w x U α₁ β₁ α₂ β₂ γ hδ,
          ENNReal.ofReal_mul hKγ_nn]
      have ⟨hZγ_pos, hZγ_top⟩ :=
        lintegral_weibullCondPosteriorGammaKernel_pos_and_lt_top n w hx hU hα₁ hβ₁ hδ
      have hint_tot : ∫⁻ γ : ℝ, K (γ, δ) = (∫⁻ γ : ℝ, Kγ γ) * ENNReal.ofReal cδ := by
        simp_rw [hfac]
        exact lintegral_mul_const _ hKγ_meas
      have hκA : weibullCondPosteriorGammaMarkovKernel n w x U α₁ β₁ δ A =
          (∫⁻ γ : ℝ, Kγ γ)⁻¹ * ∫⁻ γ in A, Kγ γ := by
        rw [weibullCondPosteriorGammaMarkovKernel_apply_of_pos _ _ _ _ _ _ hδ,
          weibullCondPosteriorGammaMeasure_def, normalizedDensityMeasure_apply _ _ hA]
      have h_rhs_sub : (∫⁻ γ : ℝ, (A ×ˢ B).indicator K (γ, δ)) = ∫⁻ γ in A, K (γ, δ) := by
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun γ ↦ ?_
        by_cases hγA : γ ∈ A <;> simp [hγA, hδB]
      have hint_sub : ∫⁻ γ in A, K (γ, δ) = (∫⁻ γ in A, Kγ γ) * ENNReal.ofReal cδ := by
        simp_rw [hfac]
        exact lintegral_mul_const _ hKγ_meas
      have hK_slice : Measurable (fun γ : ℝ ↦ K (γ, δ)) := hK_meas.comp measurable_prodMk_right
      rw [lintegral_mul_const _ hK_slice, hint_tot, hκA, h_rhs_sub, hint_sub]
      calc ((∫⁻ γ, Kγ γ) * ENNReal.ofReal cδ) * ((∫⁻ γ, Kγ γ)⁻¹ * ∫⁻ γ in A, Kγ γ)
          = ((∫⁻ γ, Kγ γ) * (∫⁻ γ, Kγ γ)⁻¹) * ((∫⁻ γ in A, Kγ γ) * ENNReal.ofReal cδ) := by
            ring
        _ = (∫⁻ γ in A, Kγ γ) * ENNReal.ofReal cδ := by
            rw [ENNReal.mul_inv_cancel hZγ_pos.ne' hZγ_top.ne, one_mul]
    · have hzero : ∀ γ : ℝ, K (γ, δ) = 0 := fun γ ↦ by
        have hnot : ¬ (0 < γ ∧ 0 < δ) := fun h ↦ hδ h.2
        simp [K, weibullJointPosteriorKernel_of_not_pos n w x U α₁ β₁ α₂ β₂ hnot]
      have h_ind : ∀ γ : ℝ, (A ×ˢ B).indicator K (γ, δ) = 0 := fun γ ↦ by
        by_cases hγ : (γ, δ) ∈ A ×ˢ B <;> simp [hγ, hzero]
      simp [hzero, h_ind]
  · simp [hδB]

end ConditionalPosteriorDelta

/-! ### 3. Squared-Error and LINEX Loss Functions and Bayes Estimators -/

section BayesianLossEstimation

/-- **Equation (9) (`mixture.tex:297`)**: squared-error loss function
$L_{SE}(g(\theta), \hat{g}(\theta)) = (g(\theta) - \hat{g}(\theta))^2$, defined as unit-weight
`ProbabilityTheory.genQuadLoss`. -/
@[expose] def squaredErrorLoss (θ θHat : ℝ) : ℝ := genQuadLoss (fun _ ↦ 1) θ θHat

/-- Definitional expansion of `squaredErrorLoss`. -/
theorem squaredErrorLoss_def (θ θHat : ℝ) :
    squaredErrorLoss θ θHat = genQuadLoss (fun _ ↦ 1) θ θHat := rfl

/-- Explicit squared-difference formula for `squaredErrorLoss`. -/
theorem squaredErrorLoss_eq_sub_sq (θ θHat : ℝ) :
    squaredErrorLoss θ θHat = (θ - θHat) ^ 2 := by
  simp [squaredErrorLoss, genQuadLoss_def]

/-- Squared-error Bayes risk $\mathbb{E}_\mu[(g(\theta) - \hat{g})^2]$ (`mixture.tex:297`). -/
@[expose] noncomputable def squaredErrorRisk {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (g : Θ → ℝ) (θHat : ℝ) : ℝ :=
  genQuadRisk μ (fun _ ↦ 1) g θHat

/-- Definitional expansion of `squaredErrorRisk`. -/
theorem squaredErrorRisk_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (g : Θ → ℝ)
    (θHat : ℝ) :
    squaredErrorRisk μ g θHat = ∫ θ, squaredErrorLoss (g θ) θHat ∂μ := rfl

/-- **Squared-error Bayes optimality (`mixture.tex:297`)**: on any probability measure, the
posterior mean $\mathbb{E}_\mu[g]$ uniquely minimizes `squaredErrorRisk`. -/
theorem squaredErrorRisk_ge_posteriorMean {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {g : Θ → ℝ} (h1 : Integrable g μ)
    (h2 : Integrable (fun θ ↦ g θ ^ 2) μ) (d : ℝ) :
    squaredErrorRisk μ g (∫ θ, g θ ∂μ) ≤ squaredErrorRisk μ g d := by
  have hmean : genQuadBayesEst μ (fun _ ↦ 1) g = ∫ θ, g θ ∂μ := by
    simp [genQuadBayesEst_def]
  rw [squaredErrorRisk, ← hmean]
  exact genQuadRisk_ge_genQuadBayesEst μ (integrable_const 1)
    (by simpa using h1) (by simpa using h2) (by simp) d

/-- Strict uniqueness of the posterior mean under `squaredErrorRisk`. -/
theorem squaredErrorRisk_eq_posteriorMean_iff {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {g : Θ → ℝ} (h1 : Integrable g μ)
    (h2 : Integrable (fun θ ↦ g θ ^ 2) μ) (d : ℝ) :
    squaredErrorRisk μ g d = squaredErrorRisk μ g (∫ θ, g θ ∂μ) ↔ d = ∫ θ, g θ ∂μ := by
  have hmean : genQuadBayesEst μ (fun _ ↦ 1) g = ∫ θ, g θ ∂μ := by
    simp [genQuadBayesEst_def]
  rw [squaredErrorRisk, ← hmean]
  exact genQuadRisk_eq_iff μ (integrable_const 1)
    (by simpa using h1) (by simpa using h2) (by simp) d

/-- **Squared-error optimality for $\gamma$ under the joint posterior**:
$\mathbb{E}[\gamma \mid \underline{X}]$ minimizes `squaredErrorRisk` over all real estimators. -/
theorem squaredErrorRisk_jointGamma_ge_posteriorMean (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (d : ℝ) :
    let μ := weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂
    squaredErrorRisk μ Prod.fst (∫ z, z.1 ∂μ) ≤ squaredErrorRisk μ Prod.fst d := by
  have := isProbabilityMeasure_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂
  exact squaredErrorRisk_ge_posteriorMean _
    (integrable_fst_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂)
    (integrable_sq_fst_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂) d

/-- **Squared-error optimality for $\delta$ under the joint posterior**:
$\mathbb{E}[\delta \mid \underline{X}]$ minimizes `squaredErrorRisk` over all real estimators. -/
theorem squaredErrorRisk_jointDelta_ge_posteriorMean (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (d : ℝ) :
    let μ := weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂
    squaredErrorRisk μ Prod.snd (∫ z, z.2 ∂μ) ≤ squaredErrorRisk μ Prod.snd d := by
  have := isProbabilityMeasure_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂
  exact squaredErrorRisk_ge_posteriorMean _
    (integrable_snd_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂)
    (integrable_sq_snd_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂) d

/-- **Squared-error optimality for $\gamma$ under its conditional posterior (Eq. (12))**. -/
theorem squaredErrorRisk_condGamma_ge_posteriorMean (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ) (d : ℝ) :
    let μ := weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ
    squaredErrorRisk μ id (∫ γ, γ ∂μ) ≤ squaredErrorRisk μ id d := by
  have := isProbabilityMeasure_weibullCondPosteriorGammaMeasure n w hx hU hα₁ hβ₁ hδ
  exact squaredErrorRisk_ge_posteriorMean _
    (integrable_id_weibullCondPosteriorGammaMeasure n w hx hU hα₁ hβ₁ hδ)
    (integrable_sq_weibullCondPosteriorGammaMeasure n w hx hU hα₁ hβ₁ hδ) d

/-- Closed-form conditional posterior mean of $\delta$ given $(\gamma, \underline{X})$ (Eq. (13)):
$\mathbb{E}[\delta \mid \gamma, \underline{X}] = \frac{\alpha_2 + w}{\beta_2 + Q(\gamma)}$. -/
theorem integral_id_weibullCondPosteriorDeltaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (γ : ℝ) :
    (∫ δ : ℝ, δ ∂(weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ)) =
      (α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ) :=
  integral_id_gammaMeasure (add_pos_of_pos_of_nonneg hα₂ (Nat.cast_nonneg w))
    (add_pos_of_pos_of_nonneg hβ₂ (weibullQ_nonneg_bi n w hx hU γ))

/-- Closed-form conditional posterior variance of $\delta$ given $(\gamma, \underline{X})$:
$\mathrm{Var}[\delta \mid \gamma, \underline{X}] = \frac{\alpha_2 + w}{(\beta_2 + Q(\gamma))^2}$. -/
theorem variance_id_weibullCondPosteriorDeltaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (γ : ℝ) :
    variance id (weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ) =
      (α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ) ^ 2 :=
  variance_id_gammaMeasure (add_pos_of_pos_of_nonneg hα₂ (Nat.cast_nonneg w))
    (add_pos_of_pos_of_nonneg hβ₂ (weibullQ_nonneg_bi n w hx hU γ))

/-- **Squared-error optimality for $\delta$ under its conditional posterior (Eq. (13))**:
the closed-form ratio $(\alpha_2 + w) / (\beta_2 + Q(\gamma))$ minimizes `squaredErrorRisk`. -/
theorem squaredErrorRisk_condDelta_ge_closedForm (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ : ℝ} (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (γ d : ℝ) :
    let μ := weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ
    squaredErrorRisk μ id ((α₂ + (w : ℝ)) / (β₂ + weibullQ n w x U γ)) ≤
      squaredErrorRisk μ id d := by
  have ha : 0 < α₂ + (w : ℝ) := add_pos_of_pos_of_nonneg hα₂ (Nat.cast_nonneg w)
  have hr : 0 < β₂ + weibullQ n w x U γ :=
    add_pos_of_pos_of_nonneg hβ₂ (weibullQ_nonneg_bi n w hx hU γ)
  have := isProbabilityMeasure_gammaMeasure ha hr
  have h1 : Integrable id (gammaMeasure (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ)) :=
    (integrable_pow_gammaMeasure ha hr 1).congr (ae_of_all _ fun δ ↦ pow_one δ)
  have h2 : Integrable (fun δ : ℝ ↦ δ ^ 2)
      (gammaMeasure (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ)) :=
    integrable_pow_gammaMeasure ha hr 2
  rw [← integral_id_weibullCondPosteriorDeltaMeasure n w hx hU hα₂ hβ₂ γ]
  exact squaredErrorRisk_ge_posteriorMean _ h1 h2 d

/-- **Equation (10) (`mixture.tex:302`)**: the LINEX loss function as printed in the source
preprint, $L_{LL}(g(\theta), \hat{g}(\theta)) = e^{d(g(\theta) - \hat{g}(\theta))} -
d(g(\theta) - \hat{g}(\theta)) - 1 = \mathrm{linexLoss}(-d, g(\theta), \hat{g}(\theta))$. -/
@[expose] noncomputable def paperLinexLoss (d θ θHat : ℝ) : ℝ :=
  linexLoss (-d) θ θHat

/-- Definitional expansion of `paperLinexLoss`. -/
theorem paperLinexLoss_def (d θ θHat : ℝ) :
    paperLinexLoss d θ θHat = linexLoss (-d) θ θHat := rfl

/-- Explicit exponential-linear formula for `paperLinexLoss` (`mixture.tex:302`). -/
theorem paperLinexLoss_eq (d θ θHat : ℝ) :
    paperLinexLoss d θ θHat = Real.exp (d * (θ - θHat)) - d * (θ - θHat) - 1 := by
  rw [paperLinexLoss_def, linexLoss_def]
  have harg : -d * (θHat - θ) = d * (θ - θHat) := by ring
  rw [harg]

/-- **Equation (11) (`mixture.tex:306`)**: unfolding `ProbabilityTheory.linexBayesEst` yields
$\hat{\theta}_{LL} = -\frac{1}{d}\log \mathbb{E}_\mu[e^{-d g(\theta)}]$. -/
theorem linexBayesEst_eq_neg_one_div_mul_log {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (d : ℝ) (g : Θ → ℝ) :
    linexBayesEst μ d g = -(1 / d) * Real.log (∫ θ, Real.exp (-d * g θ) ∂μ) := by
  rw [linexBayesEst_def, one_div]

/-- Global Bayes optimality of `linexBayesEst μ (-d) g` for the printed Eq. (10) loss
`paperLinexLoss`. -/
theorem paperLinexLoss_risk_ge_linexBayesEst_neg {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {d : ℝ} (hd : d ≠ 0) {g : Θ → ℝ}
    (hint_exp : Integrable (fun θ ↦ Real.exp (d * g θ)) μ) (hint_id : Integrable g μ)
    (θHat : ℝ) :
    (∫ θ, paperLinexLoss d (g θ) (linexBayesEst μ (-d) g) ∂μ) ≤
      ∫ θ, paperLinexLoss d (g θ) θHat ∂μ := by
  have hint_exp' : Integrable (fun θ ↦ Real.exp (-(-d) * g θ)) μ := by
    simpa only [neg_neg] using hint_exp
  simpa only [paperLinexLoss_def, ← linexRisk_def] using
    linexRisk_ge_linexBayesEst μ (neg_ne_zero.mpr hd) hint_exp' hint_id θHat

/-- **LINEX optimality for $\gamma$ under the joint posterior** (`paperLinexLoss` at asymmetry
parameter $d \ne 0$ with $d < \beta_1$). -/
theorem paperLinexLoss_risk_jointGamma_ge (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ d : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hd : d ≠ 0) (hdb : d < β₁) (θHat : ℝ) :
    let μ := weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂
    (∫ z, paperLinexLoss d z.1 (linexBayesEst μ (-d) Prod.fst) ∂μ) ≤
      ∫ z, paperLinexLoss d z.1 θHat ∂μ := by
  have := isProbabilityMeasure_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂
  exact paperLinexLoss_risk_ge_linexBayesEst_neg _ hd
    (integrable_exp_mul_fst_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂ hdb)
    (integrable_fst_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂) θHat

/-- **LINEX optimality for $\delta$ under the joint posterior** (`paperLinexLoss` at asymmetry
parameter $d \ne 0$ with $d < \beta_2$). -/
theorem paperLinexLoss_risk_jointDelta_ge (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ α₂ β₂ d : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hd : d ≠ 0) (hdb : d < β₂) (θHat : ℝ) :
    let μ := weibullJointPosteriorMeasure n w x U α₁ β₁ α₂ β₂
    (∫ z, paperLinexLoss d z.2 (linexBayesEst μ (-d) Prod.snd) ∂μ) ≤
      ∫ z, paperLinexLoss d z.2 θHat ∂μ := by
  have := isProbabilityMeasure_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂
  exact paperLinexLoss_risk_ge_linexBayesEst_neg _ hd
    (integrable_exp_mul_snd_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂ hdb)
    (integrable_snd_weibullJointPosteriorMeasure n w hx hU hα₁ hβ₁ hα₂ hβ₂) θHat

/-- **LINEX optimality for $\gamma$ under its conditional posterior (Eq. (12))** (`paperLinexLoss`
at $d \ne 0$ with $d < \beta_1$). -/
theorem paperLinexLoss_risk_condGamma_ge (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₁ β₁ δ d : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hδ : 0 < δ)
    (hd : d ≠ 0) (hdb : d < β₁) (θHat : ℝ) :
    let μ := weibullCondPosteriorGammaMeasure n w x U α₁ β₁ δ
    (∫ γ, paperLinexLoss d γ (linexBayesEst μ (-d) id) ∂μ) ≤
      ∫ γ, paperLinexLoss d γ θHat ∂μ := by
  have := isProbabilityMeasure_weibullCondPosteriorGammaMeasure n w hx hU hα₁ hβ₁ hδ
  exact paperLinexLoss_risk_ge_linexBayesEst_neg _ hd
    (integrable_exp_mul_weibullCondPosteriorGammaMeasure n w hx hU hα₁ hβ₁ hδ hdb)
    (integrable_id_weibullCondPosteriorGammaMeasure n w hx hU hα₁ hβ₁ hδ) θHat

/-- **Closed-form LINEX Bayes estimator for $\delta$ under its conditional posterior (Eqs. (11),
(13))**: for $-d < \beta_2 + Q(\gamma)$,
$\hat{\delta}_{LL} = -\frac{1}{d}\log \mathbb{E}[\exp(-d \delta) \mid \gamma, \underline{X}] =
\frac{\alpha_2 + w}{d} \log\left(1 + \frac{d}{\beta_2 + Q(\gamma)}\right)$. -/
theorem linexBayesEst_weibullCondPosteriorDeltaMeasure (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ γ d : ℝ}
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hd : -(β₂ + weibullQ n w x U γ) < d) :
    linexBayesEst (weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ) d id =
      ((α₂ + (w : ℝ)) / d) * Real.log (1 + d / (β₂ + weibullQ n w x U γ)) := by
  set a := α₂ + (w : ℝ)
  set r := β₂ + weibullQ n w x U γ
  have ha : 0 < a := add_pos_of_pos_of_nonneg hα₂ (Nat.cast_nonneg w)
  have hr : 0 < r := add_pos_of_pos_of_nonneg hβ₂ (weibullQ_nonneg_bi n w hx hU γ)
  have hnegd : -d < r := neg_lt.mpr hd
  have hmgf := mgf_id_gammaMeasure ha hr hnegd
  have hpos_arg : 0 < 1 + d / r := by
    have : 1 + d / r = (r + d) / r := by field_simp [hr.ne']
    rw [this]
    exact div_pos (by linarith) hr
  have hexp_eq : (∫ δ : ℝ, Real.exp (-d * δ) ∂(gammaMeasure a r)) =
      (1 + d / r) ^ (-a) := by
    have h1 : (∫ δ : ℝ, Real.exp (-d * δ) ∂(gammaMeasure a r)) =
        mgf id (gammaMeasure a r) (-d) := by
      simp [mgf]
    rw [h1, hmgf]
    congr 1
    ring
  rw [linexBayesEst_def, weibullCondPosteriorDeltaMeasure_def]
  simp only [id_eq]
  rw [hexp_eq, Real.log_rpow hpos_arg]
  ring

/-- **Standard LINEX optimality for $\delta$ under its conditional posterior (Eq. (13))**:
under `ProbabilityTheory.linexLoss d`, the closed-form estimator `linexBayesEst μ d id` minimizes
posterior risk over all real decisions when $-d < \beta_2 + Q(\gamma)$. -/
theorem linexRisk_condDelta_ge_linexBayesEst (n w : ℕ) {x : Fin w → ℝ}
    (hx : ∀ i, 0 < x i) {U : ℝ} (hU : 0 ≤ U) {α₂ β₂ γ d : ℝ}
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hd0 : d ≠ 0) (hd : -(β₂ + weibullQ n w x U γ) < d)
    (θHat : ℝ) :
    let μ := weibullCondPosteriorDeltaMeasure n w x U α₂ β₂ γ
    linexRisk μ d id (linexBayesEst μ d id) ≤ linexRisk μ d id θHat := by
  have ha : 0 < α₂ + (w : ℝ) := add_pos_of_pos_of_nonneg hα₂ (Nat.cast_nonneg w)
  have hr : 0 < β₂ + weibullQ n w x U γ :=
    add_pos_of_pos_of_nonneg hβ₂ (weibullQ_nonneg_bi n w hx hU γ)
  have := isProbabilityMeasure_gammaMeasure ha hr
  have h1 : Integrable id (gammaMeasure (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ)) :=
    (integrable_pow_gammaMeasure ha hr 1).congr (ae_of_all _ fun δ ↦ pow_one δ)
  have hexp : Integrable (fun δ : ℝ ↦ Real.exp (-d * δ))
      (gammaMeasure (α₂ + (w : ℝ)) (β₂ + weibullQ n w x U γ)) :=
    integrable_exp_mul_id_gammaMeasure ha hr (neg_lt.mpr hd)
  exact linexRisk_ge_linexBayesEst _ hd0 hexp h1 θHat

/-- **Counterexample to Eq. (11) under printed Eq. (10) (`README.md#formalization-notes` Item 4)**:
on the genuine $w = 1$ conditional posterior
`μ = weibullCondPosteriorDeltaMeasure 1 1 (fun _ ↦ 1) 1 1 1 1 = gammaMeasure 2 2` at $d = 1$, the
Eq. (11) estimator `linexBayesEst μ 1 id = 2 * log (3 / 2)` differs from the unique minimizer
`linexBayesEst μ (-1) id = 2 * log 2` of the printed Eq. (10) loss `paperLinexLoss 1`, and incurs
strictly greater expected `paperLinexLoss 1` risk. -/
theorem linexBayesEst_ne_paperLinexLoss_minimizer :
    let μ := weibullCondPosteriorDeltaMeasure 1 1 (fun _ ↦ 1) 1 1 1 1
    μ = gammaMeasure 2 2 ∧
      linexBayesEst μ 1 id = 2 * Real.log (3 / 2) ∧
      linexBayesEst μ (-1) id = 2 * Real.log 2 ∧
      linexBayesEst μ 1 id ≠ linexBayesEst μ (-1) id ∧
      (∫ θ, paperLinexLoss 1 θ (linexBayesEst μ (-1) id) ∂μ) <
        (∫ θ, paperLinexLoss 1 θ (linexBayesEst μ 1 id) ∂μ) := by
  intro μ
  have hx : ∀ _ : Fin 1, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hQ1 : weibullQ 1 1 (fun _ ↦ 1) 1 1 = 1 := by
    rw [weibullQ_def]
    norm_num
  have hμ_eq : μ = gammaMeasure 2 2 := by
    dsimp only [μ]
    rw [weibullCondPosteriorDeltaMeasure_def, hQ1]
    norm_num
  have hest1 : linexBayesEst μ 1 id = 2 * Real.log (3 / 2) := by
    have h := linexBayesEst_weibullCondPosteriorDeltaMeasure 1 1 hx zero_le_one
      zero_lt_one zero_lt_one (γ := 1) (d := 1) (by rw [hQ1]; norm_num)
    rw [hQ1] at h
    convert h using 1
    norm_num
  have hest_neg1 : linexBayesEst μ (-1) id = 2 * Real.log 2 := by
    have h := linexBayesEst_weibullCondPosteriorDeltaMeasure 1 1 hx zero_le_one
      zero_lt_one zero_lt_one (γ := 1) (d := -1) (by rw [hQ1]; norm_num)
    rw [hQ1] at h
    have hlog : Real.log (1 + (-1 : ℝ) / (1 + 1)) = -Real.log 2 := by
      rw [show (1 + (-1 : ℝ) / (1 + 1) : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h, hlog]
    norm_num
  have hne : linexBayesEst μ 1 id ≠ linexBayesEst μ (-1) id := by
    rw [hest1, hest_neg1]
    intro heq
    have hlt : Real.log (3 / 2) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hrisk_lt : (∫ θ, paperLinexLoss 1 θ (linexBayesEst μ (-1) id) ∂μ) <
      (∫ θ, paperLinexLoss 1 θ (linexBayesEst μ 1 id) ∂μ) := by
    have := isProbabilityMeasure_gammaMeasure zero_lt_two zero_lt_two
    have h1 : Integrable id (gammaMeasure 2 2) :=
      (integrable_pow_gammaMeasure zero_lt_two zero_lt_two 1).congr
        (ae_of_all _ fun δ ↦ pow_one δ)
    have hexp : Integrable (fun θ : ℝ ↦ Real.exp (-(-1 : ℝ) * id θ)) (gammaMeasure 2 2) := by
      simpa only [neg_neg, one_mul, id_eq] using
        integrable_exp_mul_id_gammaMeasure zero_lt_two zero_lt_two (by norm_num : (1 : ℝ) < 2)
    have hle := linexRisk_ge_linexBayesEst (gammaMeasure 2 2) (r := -1) (by norm_num) hexp h1
      (linexBayesEst (gammaMeasure 2 2) 1 id)
    have hne_eq :
        linexRisk (gammaMeasure 2 2) (-1) id (linexBayesEst (gammaMeasure 2 2) 1 id) ≠
          linexRisk (gammaMeasure 2 2) (-1) id (linexBayesEst (gammaMeasure 2 2) (-1) id) := by
      intro heq
      rw [linexRisk_eq_iff (gammaMeasure 2 2) (r := -1) (by norm_num) hexp h1] at heq
      rw [← hμ_eq] at heq
      exact hne heq
    have hlt' : linexRisk (gammaMeasure 2 2) (-1) id (linexBayesEst (gammaMeasure 2 2) (-1) id) <
        linexRisk (gammaMeasure 2 2) (-1) id (linexBayesEst (gammaMeasure 2 2) 1 id) :=
      lt_of_le_of_ne hle hne_eq.symm
    simpa only [← hμ_eq, linexRisk_def, paperLinexLoss_def, id_eq] using hlt'
  exact ⟨hμ_eq, hest1, hest_neg1, hne, hrisk_lt⟩

end BayesianLossEstimation

end Papers.arxiv_2308_11660
