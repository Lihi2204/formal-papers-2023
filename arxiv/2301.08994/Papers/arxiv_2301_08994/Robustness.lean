module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luai Al-Labadi, Ayman Alzaatreh, Michael
   Evans, "How to Measure Evidence and Its Strength: Bayes Factors or Relative Belief Ratios?",
   arXiv:2301.08994, https://arxiv.org/abs/2301.08994v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Robustness to the Prior for Relative Belief Ratios and Bayes Factors

This module formalizes the prior-robustness analysis for relative belief ratios and Bayes factors
under standard Lean axioms, covering sufficient-statistic invariance, linear prior contamination,
and geometric prior contamination.

## Main declarations

- `Papers.arxiv_2301_08994.relativeBelief_fisher_neyman_invariance`: invariance of the
  density-based relative belief ratio under Fisher-Neyman sufficient-statistic factorization.
- `Papers.arxiv_2301_08994.linContamPriorDensity`,
  `Papers.arxiv_2301_08994.linContamPredictive`,
  `Papers.arxiv_2301_08994.linContamRB`,
  `Papers.arxiv_2301_08994.linContamBF`: linearly contaminated prior density, prior predictive
  density, perturbed relative belief ratio, and perturbed discrete Bayes factor.
- `Papers.arxiv_2301_08994.hasDerivAt_log_linContamRB_zero`,
  `Papers.arxiv_2301_08994.deriv_log_linContamRB_zero`,
  `Papers.arxiv_2301_08994.deriv_log_linContamRB_zero_indep`,
  `Papers.arxiv_2301_08994.integral_predictive_mul_deriv_log_linContamRB_zero`,
  `Papers.arxiv_2301_08994.hasDerivAt_linContamRB_zero`: logarithmic derivative, parameter
  independence, zero prior-predictive expectation, and unlogged derivative of the relative belief
  ratio under linear contamination.
- `Papers.arxiv_2301_08994.hasDerivAt_log_perturbedBF_zero`,
  `Papers.arxiv_2301_08994.deriv_log_perturbedBF_zero`,
  `Papers.arxiv_2301_08994.hasDerivAt_log_linContamBF_zero`,
  `Papers.arxiv_2301_08994.deriv_log_linContamBF_zero`: general smooth-perturbation logarithmic
  derivative identity for discrete Bayes factors and its specialization to linear contamination.
- `Papers.arxiv_2301_08994.deriv_log_linContamBF_zero_of_half`,
  `Papers.arxiv_2301_08994.abs_deriv_log_linContamRB_le_linContamBF_of_half`,
  `Papers.arxiv_2301_08994.abs_deriv_log_linContamRB_lt_linContamBF_of_half`,
  `Papers.arxiv_2301_08994.linContamBF_expectation_erratum_counterexample`,
  `Papers.arxiv_2301_08994.integral_predictive_mul_deriv_log_linContamBF_zero_of_half`,
  `Papers.arxiv_2301_08994.integral_predictive_mul_deriv_log_linContamBF_zero_alt_of_half`,
  `Papers.arxiv_2301_08994.integral_predictive_mul_deriv_log_linContamBF_zero_eq_zero_of_eq`:
  equal-prior-odds sensitivity comparison, counterexample to the stated expectation formula, and
  sharp repaired prior-predictive expectation identities under linear contamination.

## Source correspondence

- Sufficient-statistic invariance (`main.tex`, Section 2.5, lines 621-625):
  `relativeBelief_fisher_neyman_invariance`.
- Linear prior contamination (`main.tex`, Section 2.5.1, lines 626-750, and Appendix,
  , lines 1254-1283):
  - Proposition 6: `hasDerivAt_log_linContamRB_zero`, `deriv_log_linContamRB_zero`,
    `deriv_log_linContamRB_zero_indep`, `integral_predictive_mul_deriv_log_linContamRB_zero`,
    `hasDerivAt_linContamRB_zero`.
  - Appendix  and Proposition 7: `hasDerivAt_log_perturbedBF_zero`,
    `deriv_log_perturbedBF_zero`, `hasDerivAt_log_linContamBF_zero`,
    `deriv_log_linContamBF_zero`.
  - Corollary 1: `deriv_log_linContamBF_zero_of_half`,
    `abs_deriv_log_linContamRB_le_linContamBF_of_half`,
    `abs_deriv_log_linContamRB_lt_linContamBF_of_half`,
    `linContamBF_expectation_erratum_counterexample`,
    `integral_predictive_mul_deriv_log_linContamBF_zero_of_half`,
    `integral_predictive_mul_deriv_log_linContamBF_zero_alt_of_half`,
    `integral_predictive_mul_deriv_log_linContamBF_zero_eq_zero_of_eq`.

## Formalization Notes

1. **Corollary 1, second statement (`main.tex`, lines 729-743)**: In the equal-prior-odds case
   $\pi(\theta_0) = q_*(\theta_0) = 1/2$, the proof substitutes
   $m_T(t)\,BF(\theta_0 \mid t) = f_{\theta_0, T}(t)$ (which holds for $RB(\theta_0 \mid t)$ rather
   than $BF(\theta_0 \mid t) = f_{\theta_0, T}(t) / (2 m_T(t) - f_{\theta_0, T}(t))$) and reverses
   the subtraction sign between lines 739 and 731, stating
   $E_{m_T}[\partial \log BF_\epsilon(\theta_0 \mid T(x)) / \partial \epsilon|_{\epsilon=0}]
   = c_q (E_{m_T^{(q_*)}}[RB(\theta_0 \mid t)] - 1)$. The theorem
   `linContamBF_expectation_erratum_counterexample` exhibits an explicit probability model on
   $\Theta = \mathrm{Fin}\,3$ and $\mathcal{T} = \mathrm{Bool}$ satisfying all hypotheses where the
   left-hand side equals $-1/16$ while $c_q (E_{m_T^{(q_*)}}[RB(0 \mid t)] - 1) = 1/30$ (and its
   negation is $-1/30$). The repaired identity
   `integral_predictive_mul_deriv_log_linContamBF_zero_of_half` proves that the expectation equals
   $c_q (E_{m_T}[BF(\theta_0 \mid t)] - E_{m_T^{(q_*)}}[BF(\theta_0 \mid t)])
   = \frac{c_q}{2}(1 - E_{m_{T,c}^{(q_*)}}[BF(\theta_0 \mid t)])$, which vanishes when $q_* = \pi$
   and is nonzero in general, preserving the qualitative conclusion of lines 745-749.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2301_08994

/-! ### Sufficient-Statistic Invariance of Relative Belief Ratios -/

section SufficientInvariance

variable {Θ 𝒳 𝒯 : Type*} [MeasurableSpace Θ]

/-- Under a Fisher-Neyman factorization $f_\theta(x) = f_{\theta,T}(T(x))\,h(x)$ with positive
baseline factor $h(x) > 0$ and positive reduced prior predictive density, the full-data prior
predictive density is positive and the full-data relative belief ratio equals the reduced relative
belief ratio based on $T(x)$. -/
theorem relativeBelief_fisher_neyman_invariance
    (prior : Measure Θ) (T : 𝒳 → 𝒯) (f : Θ → 𝒳 → ℝ) (f_T : Θ → 𝒯 → ℝ) (h : 𝒳 → ℝ)
    (θ : Θ) (x : 𝒳)
    (hfact : ∀ ϑ, f ϑ x = f_T ϑ (T x) * h x)
    (hh : 0 < h x)
    (hpos : 0 < ∫ ϑ, f_T ϑ (T x) ∂prior) :
    0 < (∫ ϑ, f ϑ x ∂prior) ∧
      f θ x / (∫ ϑ, f ϑ x ∂prior) = f_T θ (T x) / (∫ ϑ, f_T ϑ (T x) ∂prior) := by
  have h_int_eq : (∫ ϑ, f ϑ x ∂prior) = (∫ ϑ, f_T ϑ (T x) ∂prior) * h x := by
    calc
      (∫ ϑ, f ϑ x ∂prior) = ∫ ϑ, f_T ϑ (T x) * h x ∂prior := by
        congr 1 with ϑ
        exact hfact ϑ
      _ = (∫ ϑ, f_T ϑ (T x) ∂prior) * h x := integral_mul_const (h x) (fun ϑ ↦ f_T ϑ (T x))
  refine ⟨?_, ?_⟩
  · rw [h_int_eq]
    exact mul_pos hpos hh
  · rw [hfact θ, h_int_eq, mul_div_mul_right _ _ hh.ne']

end SufficientInvariance

/-! ### General Perturbed Discrete Bayes Factor Logarithmic Derivative -/

section GeneralPerturbedBF

private lemma perturbedBF_pos {p₀ rb₀ : ℝ} (hp_lt : p₀ < 1) (hrb_pos : 0 < rb₀)
    (hprb_lt : p₀ * rb₀ < 1) :
    0 < (1 - p₀) * rb₀ / (1 - p₀ * rb₀) :=
  div_pos (mul_pos (sub_pos.mpr hp_lt) hrb_pos) (sub_pos.mpr hprb_lt)

/-- General smooth-perturbation formula for the logarithmic derivative at $0$ of a perturbed
discrete Bayes factor $BF_\varepsilon = \frac{(1 - p_\varepsilon)\,rb_\varepsilon}
{1 - p_\varepsilon\,rb_\varepsilon}$ in terms of the derivatives of $p_\varepsilon$ and
$\log rb_\varepsilon$. -/
theorem hasDerivAt_log_perturbedBF_zero {p rb : ℝ → ℝ} {p' rb' : ℝ}
    (hp : HasDerivAt p p' 0) (hrb : HasDerivAt rb rb' 0)
    (hp_lt : p 0 < 1) (hrb_pos : 0 < rb 0) (hprb_lt : p 0 * rb 0 < 1) :
    let bf₀ := (1 - p 0) * rb 0 / (1 - p 0 * rb 0)
    HasDerivAt (fun ε ↦ Real.log ((1 - p ε) * rb ε / (1 - p ε * rb ε)))
      ((rb' / rb 0) * (1 + (p 0 / (1 - p 0)) * bf₀) - p' * ((1 - bf₀) / (1 - p 0))) 0 := by
  intro bf₀
  have h1p_pos : 0 < 1 - p 0 := sub_pos.mpr hp_lt
  have h1prb_pos : 0 < 1 - p 0 * rb 0 := sub_pos.mpr hprb_lt
  have hbf_pos : 0 < bf₀ := perturbedBF_pos hp_lt hrb_pos hprb_lt
  have hd_1p : HasDerivAt (fun ε ↦ 1 - p ε) (0 - p') 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hp
  have hd_num : HasDerivAt (fun ε ↦ (1 - p ε) * rb ε) ((0 - p') * rb 0 + (1 - p 0) * rb') 0 :=
    hd_1p.mul hrb
  have hd_prb : HasDerivAt (fun ε ↦ p ε * rb ε) (p' * rb 0 + p 0 * rb') 0 :=
    hp.mul hrb
  have hd_den : HasDerivAt (fun ε ↦ 1 - p ε * rb ε) (0 - (p' * rb 0 + p 0 * rb')) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hd_prb
  have hd_bf : HasDerivAt (fun ε ↦ (1 - p ε) * rb ε / (1 - p ε * rb ε))
      ((((0 - p') * rb 0 + (1 - p 0) * rb') * (1 - p 0 * rb 0) -
        ((1 - p 0) * rb 0) * (0 - (p' * rb 0 + p 0 * rb'))) / (1 - p 0 * rb 0) ^ 2) 0 :=
    hd_num.div hd_den h1prb_pos.ne'
  have hd_log := hd_bf.log hbf_pos.ne'
  convert hd_log using 1
  change (rb' / rb 0) * (1 + (p 0 / (1 - p 0)) * ((1 - p 0) * rb 0 / (1 - p 0 * rb 0))) -
      p' * ((1 - (1 - p 0) * rb 0 / (1 - p 0 * rb 0)) / (1 - p 0)) =
    ((((0 - p') * rb 0 + (1 - p 0) * rb') * (1 - p 0 * rb 0) -
      ((1 - p 0) * rb 0) * (0 - (p' * rb 0 + p 0 * rb'))) / (1 - p 0 * rb 0) ^ 2) /
      ((1 - p 0) * rb 0 / (1 - p 0 * rb 0))
  have h1p_ne : 1 - p 0 ≠ 0 := h1p_pos.ne'
  have hrb_ne : rb 0 ≠ 0 := hrb_pos.ne'
  have h1prb_ne : 1 - p 0 * rb 0 ≠ 0 := h1prb_pos.ne'
  field_simp [h1p_ne, hrb_ne, h1prb_ne]
  apply mul_right_cancel₀ h1prb_ne
  field_simp [h1prb_ne]
  ring

/-- `deriv` form of the general smooth-perturbation logarithmic derivative formula at $0$ for a
perturbed discrete Bayes factor. -/
theorem deriv_log_perturbedBF_zero {p rb : ℝ → ℝ}
    (hp : DifferentiableAt ℝ p 0) (hrb : DifferentiableAt ℝ rb 0)
    (hp_lt : p 0 < 1) (hrb_pos : 0 < rb 0) (hprb_lt : p 0 * rb 0 < 1) :
    let bf₀ := (1 - p 0) * rb 0 / (1 - p 0 * rb 0)
    deriv (fun ε ↦ Real.log ((1 - p ε) * rb ε / (1 - p ε * rb ε))) 0 =
      deriv (fun ε ↦ Real.log (rb ε)) 0 * (1 + (p 0 / (1 - p 0)) * bf₀) -
        deriv p 0 * ((1 - bf₀) / (1 - p 0)) := by
  intro bf₀
  have hlog_rb : deriv (fun ε ↦ Real.log (rb ε)) 0 = deriv rb 0 / rb 0 :=
    (hrb.hasDerivAt.log hrb_pos.ne').deriv
  rw [hlog_rb]
  exact (hasDerivAt_log_perturbedBF_zero hp.hasDerivAt hrb.hasDerivAt hp_lt hrb_pos hprb_lt).deriv

end GeneralPerturbedBF

/-! ### Linear Contamination of the Prior -/

section LinearContamPrior

variable {Θ : Type*}

/-- Linearly contaminated prior density
$\pi_\varepsilon(\theta) = \frac{1-\varepsilon}{1-\varepsilon+\varepsilon c_q}\pi(\theta) +
\frac{\varepsilon c_q}{1-\varepsilon+\varepsilon c_q}\frac{q(\theta)}{c_q}$. -/
noncomputable def linContamPriorDensity (π q : Θ → ℝ) (cq ε : ℝ) (θ : Θ) : ℝ :=
  ((1 - ε) / (1 - ε + ε * cq)) * π θ + (ε * cq / (1 - ε + ε * cq)) * (q θ / cq)

theorem linContamPriorDensity_def (π q : Θ → ℝ) (cq ε : ℝ) :
    linContamPriorDensity π q cq ε =
      fun θ ↦ ((1 - ε) / (1 - ε + ε * cq)) * π θ +
        (ε * cq / (1 - ε + ε * cq)) * (q θ / cq) := by
  rfl

@[grind =]
theorem linContamPriorDensity_apply (π q : Θ → ℝ) (cq ε : ℝ) (θ : Θ) :
    linContamPriorDensity π q cq ε θ =
      ((1 - ε) / (1 - ε + ε * cq)) * π θ + (ε * cq / (1 - ε + ε * cq)) * (q θ / cq) := by
  rfl

@[simp]
theorem linContamPriorDensity_zero (π q : Θ → ℝ) (cq : ℝ) (θ : Θ) :
    linContamPriorDensity π q cq 0 θ = π θ := by
  simp [linContamPriorDensity]

/-- Nonnegativity of the linearly contaminated prior density for $\varepsilon \in [0, 1]$ when
$c_q > 0$, $\pi(\theta) \ge 0$, and $q(\theta) \ge 0$. -/
theorem linContamPriorDensity_nonneg {π q : Θ → ℝ} {cq ε : ℝ} {θ : Θ}
    (hπ : 0 ≤ π θ) (hq : 0 ≤ q θ) (hcq : 0 < cq) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ linContamPriorDensity π q cq ε θ := by
  rw [linContamPriorDensity_apply]
  have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hden : 0 < 1 - ε + ε * cq := by
    rcases eq_or_lt_of_le hε0 with rfl | hεpos
    · simp
    · exact add_pos_of_nonneg_of_pos h1m (mul_pos hεpos hcq)
  have ht1 : 0 ≤ ((1 - ε) / (1 - ε + ε * cq)) * π θ :=
    mul_nonneg (div_nonneg h1m hden.le) hπ
  have ht2 : 0 ≤ (ε * cq / (1 - ε + ε * cq)) * (q θ / cq) :=
    mul_nonneg (div_nonneg (mul_nonneg hε0 hcq.le) hden.le) (div_nonneg hq hcq.le)
  exact add_nonneg ht1 ht2

private lemma hasDerivAt_linContamWeight_left {cq ε : ℝ} (hden : 1 - ε + ε * cq ≠ 0) :
    HasDerivAt (fun e : ℝ ↦ (1 - e) / (1 - e + e * cq))
      (-cq / (1 - ε + ε * cq) ^ 2) ε := by
  have hnum : HasDerivAt (fun e : ℝ ↦ 1 - e) (0 - 1) ε :=
    (hasDerivAt_const ε (1 : ℝ)).fun_sub (hasDerivAt_id ε)
  have hmul : HasDerivAt (fun e : ℝ ↦ e * cq) (1 * cq) ε :=
    (hasDerivAt_id ε).mul_const cq
  have hden_d : HasDerivAt (fun e : ℝ ↦ (1 - e) + e * cq) ((0 - 1) + 1 * cq) ε :=
    hnum.fun_add hmul
  convert hnum.div hden_d hden using 1
  field_simp [hden]
  ring

private lemma hasDerivAt_linContamWeight_right {cq ε : ℝ} (hden : 1 - ε + ε * cq ≠ 0) :
    HasDerivAt (fun e : ℝ ↦ (e * cq) / (1 - e + e * cq))
      (cq / (1 - ε + ε * cq) ^ 2) ε := by
  have h1 : HasDerivAt (fun e : ℝ ↦ 1 - e) (0 - 1) ε :=
    (hasDerivAt_const ε (1 : ℝ)).fun_sub (hasDerivAt_id ε)
  have hnum : HasDerivAt (fun e : ℝ ↦ e * cq) (1 * cq) ε :=
    (hasDerivAt_id ε).mul_const cq
  have hden_d : HasDerivAt (fun e : ℝ ↦ (1 - e) + e * cq) ((0 - 1) + 1 * cq) ε :=
    h1.fun_add hnum
  convert hnum.div hden_d hden using 1
  field_simp [hden]
  ring

/-- Derivative of the linearly contaminated prior density $\pi_\varepsilon(\theta)$ with respect to
$\varepsilon$: $\frac{\partial \pi_\varepsilon(\theta)}{\partial \varepsilon} =
\frac{c_q (q(\theta)/c_q - \pi(\theta))}{(1 - \varepsilon + \varepsilon c_q)^2}$. -/
theorem hasDerivAt_linContamPriorDensity (π q : Θ → ℝ) {cq ε : ℝ} (θ : Θ)
    (hden : 1 - ε + ε * cq ≠ 0) :
    HasDerivAt (fun e ↦ linContamPriorDensity π q cq e θ)
      (cq * (q θ / cq - π θ) / (1 - ε + ε * cq) ^ 2) ε := by
  simp only [linContamPriorDensity_apply]
  have h1 := (hasDerivAt_linContamWeight_left hden).mul_const (π θ)
  have h2 := (hasDerivAt_linContamWeight_right hden).mul_const (q θ / cq)
  convert h1.fun_add h2 using 1
  ring

/-- Derivative of $\pi_\varepsilon(\theta)$ at $\varepsilon = 0$:
$\left.\frac{\partial \pi_\varepsilon(\theta)}{\partial \varepsilon}\right|_{\varepsilon=0}
= c_q (q(\theta)/c_q - \pi(\theta))$. -/
theorem hasDerivAt_linContamPriorDensity_zero (π q : Θ → ℝ) (cq : ℝ) (θ : Θ) :
    HasDerivAt (fun e ↦ linContamPriorDensity π q cq e θ)
      (cq * (q θ / cq - π θ)) 0 := by
  have h := hasDerivAt_linContamPriorDensity π q (cq := cq) (ε := 0) θ (by norm_num)
  simpa using h

end LinearContamPrior

section LinearContamMeasure

variable {Θ 𝒯 : Type*} [MeasurableSpace Θ]

private lemma integrable_of_integral_eq_one_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (h : ∫ x, g x ∂μ = 1) : Integrable g μ := by
  by_contra hni
  rw [integral_undef hni] at h
  norm_num at h

/-- Normalization of the linearly contaminated prior density: when $\int \pi\,d\upsilon = 1$ and
$c_q = \int q\,d\upsilon > 0$, the contaminated density integrates to $1$ whenever
$1 - \varepsilon + \varepsilon c_q \ne 0$ (in particular for all $\varepsilon \in [0, 1]$). -/
theorem integral_linContamPriorDensity (υ : Measure Θ) {π q : Θ → ℝ} {cq ε : ℝ}
    (hπ_one : ∫ θ, π θ ∂υ = 1) (hcq_eq : ∫ θ, q θ ∂υ = cq) (hcq : 0 < cq)
    (hden : 1 - ε + ε * cq ≠ 0) :
    ∫ θ, linContamPriorDensity π q cq ε θ ∂υ = 1 := by
  have hπ_int : Integrable π υ := integrable_of_integral_eq_one_real hπ_one
  have hq_int : Integrable q υ := by
    by_contra hni
    rw [integral_undef hni] at hcq_eq
    linarith
  have hqstar_int : Integrable (fun θ ↦ q θ / cq) υ := hq_int.div_const cq
  have h1 : Integrable (fun θ ↦ ((1 - ε) / (1 - ε + ε * cq)) * π θ) υ :=
    hπ_int.const_mul _
  have h2 : Integrable (fun θ ↦ (ε * cq / (1 - ε + ε * cq)) * (q θ / cq)) υ :=
    hqstar_int.const_mul _
  calc
    (∫ θ, linContamPriorDensity π q cq ε θ ∂υ)
        = (∫ θ, ((1 - ε) / (1 - ε + ε * cq)) * π θ ∂υ) +
            (∫ θ, (ε * cq / (1 - ε + ε * cq)) * (q θ / cq) ∂υ) := by
          simp only [linContamPriorDensity_apply]
          exact integral_add h1 h2
    _ = ((1 - ε) / (1 - ε + ε * cq)) * (∫ θ, π θ ∂υ) +
          (ε * cq / (1 - ε + ε * cq)) * ((∫ θ, q θ ∂υ) / cq) := by
          rw [integral_const_mul, integral_const_mul, integral_div]
    _ = 1 := by
          rw [hπ_one, hcq_eq, div_self hcq.ne']
          field_simp [hden]

/-- Baseline statistic-reduced prior predictive density
$m_T(t) = \int_\Theta f_{\theta,T}(t)\,\pi(\theta)\,d\upsilon(\theta)$. -/
noncomputable def statPriorPredictive (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ)
    (t : 𝒯) : ℝ :=
  ∫ θ, f_T θ t * π θ ∂υ

theorem statPriorPredictive_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ) :
    statPriorPredictive υ f_T π = fun t ↦ ∫ θ, f_T θ t * π θ ∂υ := by
  rfl

@[grind =]
theorem statPriorPredictive_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ) (t : 𝒯) :
    statPriorPredictive υ f_T π t = ∫ θ, f_T θ t * π θ ∂υ := by
  rfl

/-- Statistic-reduced posterior density
$\pi(\theta \mid t) = f_{\theta,T}(t)\,\pi(\theta) / m_T(t)$. -/
noncomputable def statPosteriorDensity (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ)
    (θ : Θ) (t : 𝒯) : ℝ :=
  f_T θ t * π θ / statPriorPredictive υ f_T π t

theorem statPosteriorDensity_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ) :
    statPosteriorDensity υ f_T π =
      fun θ t ↦ f_T θ t * π θ / statPriorPredictive υ f_T π t := by
  rfl

@[grind =]
theorem statPosteriorDensity_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ)
    (θ : Θ) (t : 𝒯) :
    statPosteriorDensity υ f_T π θ t = f_T θ t * π θ / statPriorPredictive υ f_T π t := by
  rfl

/-- Baseline statistic-reduced relative belief ratio
$RB(\theta \mid t) = f_{\theta,T}(t) / m_T(t)$. -/
noncomputable def statRelativeBelief (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ)
    (θ : Θ) (t : 𝒯) : ℝ :=
  f_T θ t / statPriorPredictive υ f_T π t

theorem statRelativeBelief_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ) :
    statRelativeBelief υ f_T π = fun θ t ↦ f_T θ t / statPriorPredictive υ f_T π t := by
  rfl

@[grind =]
theorem statRelativeBelief_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ)
    (θ : Θ) (t : 𝒯) :
    statRelativeBelief υ f_T π θ t = f_T θ t / statPriorPredictive υ f_T π t := by
  rfl

/-- Baseline discrete Bayes factor at singleton $\{\theta\}$ expressed in terms of prior mass
$\pi(\theta)$ and relative belief ratio $RB(\theta \mid t)$:
$BF(\theta \mid t) =
\frac{(1 - \pi(\theta))\,RB(\theta \mid t)}{1 - \pi(\theta)\,RB(\theta \mid t)}$. -/
noncomputable def statBayesFactor (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ)
    (θ : Θ) (t : 𝒯) : ℝ :=
  (1 - π θ) * statRelativeBelief υ f_T π θ t / (1 - π θ * statRelativeBelief υ f_T π θ t)

theorem statBayesFactor_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ) :
    statBayesFactor υ f_T π =
      fun θ t ↦ (1 - π θ) * statRelativeBelief υ f_T π θ t /
        (1 - π θ * statRelativeBelief υ f_T π θ t) := by
  rfl

@[grind =]
theorem statBayesFactor_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π : Θ → ℝ)
    (θ : Θ) (t : 𝒯) :
    statBayesFactor υ f_T π θ t =
      (1 - π θ) * statRelativeBelief υ f_T π θ t /
        (1 - π θ * statRelativeBelief υ f_T π θ t) := by
  rfl

/-- Prior predictive density $m_{T,\varepsilon}(t) = \int_\Theta f_{\theta,T}(t)\,
\pi_\varepsilon(\theta)\,d\upsilon(\theta)$ under linear contamination of the prior. -/
noncomputable def linContamPredictive (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq ε : ℝ) (t : 𝒯) : ℝ :=
  ∫ θ, f_T θ t * linContamPriorDensity π q cq ε θ ∂υ

theorem linContamPredictive_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (cq ε : ℝ) :
    linContamPredictive υ f_T π q cq ε =
      fun t ↦ ∫ θ, f_T θ t * linContamPriorDensity π q cq ε θ ∂υ := by
  rfl

@[grind =]
theorem linContamPredictive_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq ε : ℝ) (t : 𝒯) :
    linContamPredictive υ f_T π q cq ε t =
      ∫ θ, f_T θ t * linContamPriorDensity π q cq ε θ ∂υ := by
  rfl

@[simp]
theorem linContamPredictive_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (t : 𝒯) :
    linContamPredictive υ f_T π q cq 0 t = statPriorPredictive υ f_T π t := by
  simp [linContamPredictive, statPriorPredictive]

/-- Convex-combination identity for the linearly contaminated prior predictive density:
$m_{T,\varepsilon}(t) = \frac{1-\varepsilon}{1-\varepsilon+\varepsilon c_q} m_T(t) +
\frac{\varepsilon c_q}{1-\varepsilon+\varepsilon c_q} m_T^{(q_*)}(t)$ where $q_* = q / c_q$. -/
theorem linContamPredictive_eq_comb (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq ε : ℝ) (t : 𝒯)
    (hπ_int : Integrable (fun θ ↦ f_T θ t * π θ) υ)
    (hq_int : Integrable (fun θ ↦ f_T θ t * q θ) υ) :
    linContamPredictive υ f_T π q cq ε t =
      ((1 - ε) / (1 - ε + ε * cq)) * statPriorPredictive υ f_T π t +
        (ε * cq / (1 - ε + ε * cq)) * statPriorPredictive υ f_T (fun θ ↦ q θ / cq) t := by
  have hqstar_int : Integrable (fun θ ↦ f_T θ t * (q θ / cq)) υ := by
    have : (fun θ ↦ f_T θ t * (q θ / cq)) = fun θ ↦ (f_T θ t * q θ) / cq := by
      ext θ
      ring
    rw [this]
    exact hq_int.div_const cq
  have h_eq : (fun θ ↦ f_T θ t * linContamPriorDensity π q cq ε θ) =
      fun θ ↦ ((1 - ε) / (1 - ε + ε * cq)) * (f_T θ t * π θ) +
        (ε * cq / (1 - ε + ε * cq)) * (f_T θ t * (q θ / cq)) := by
    ext θ
    simp only [linContamPriorDensity_apply]
    ring
  rw [linContamPredictive_apply, h_eq,
    integral_add (hπ_int.const_mul _) (hqstar_int.const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

/-- Derivative of the linearly contaminated prior predictive density with respect to $\varepsilon$:
$\frac{\partial m_{T,\varepsilon}(t)}{\partial \varepsilon} =
\frac{c_q}{(1 - \varepsilon + \varepsilon c_q)^2}\left(m_T^{(q_*)}(t) - m_T(t)\right)$. -/
theorem hasDerivAt_linContamPredictive (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    {cq ε : ℝ} (t : 𝒯)
    (hπ_int : Integrable (fun θ ↦ f_T θ t * π θ) υ)
    (hq_int : Integrable (fun θ ↦ f_T θ t * q θ) υ)
    (hden : 1 - ε + ε * cq ≠ 0) :
    HasDerivAt (fun e ↦ linContamPredictive υ f_T π q cq e t)
      ((cq / (1 - ε + ε * cq) ^ 2) *
        (statPriorPredictive υ f_T (fun θ ↦ q θ / cq) t - statPriorPredictive υ f_T π t)) ε := by
  have hfun : (fun e ↦ linContamPredictive υ f_T π q cq e t) =
      fun e ↦ ((1 - e) / (1 - e + e * cq)) * statPriorPredictive υ f_T π t +
        (e * cq / (1 - e + e * cq)) * statPriorPredictive υ f_T (fun θ ↦ q θ / cq) t := by
    ext e
    exact linContamPredictive_eq_comb υ f_T π q cq e t hπ_int hq_int
  rw [hfun]
  have h1 := (hasDerivAt_linContamWeight_left hden).mul_const (statPriorPredictive υ f_T π t)
  have h2 := (hasDerivAt_linContamWeight_right hden).mul_const
    (statPriorPredictive υ f_T (fun θ ↦ q θ / cq) t)
  convert h1.fun_add h2 using 1
  ring

/-- Perturbed relative belief ratio $RB_\varepsilon(\theta \mid t) =
f_{\theta,T}(t) / m_{T,\varepsilon}(t)$ under linear contamination of the prior. -/
noncomputable def linContamRB (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq ε : ℝ) (θ : Θ) (t : 𝒯) : ℝ :=
  f_T θ t / linContamPredictive υ f_T π q cq ε t

theorem linContamRB_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (cq ε : ℝ) :
    linContamRB υ f_T π q cq ε =
      fun θ t ↦ f_T θ t / linContamPredictive υ f_T π q cq ε t := by
  rfl

@[grind =]
theorem linContamRB_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq ε : ℝ) (θ : Θ) (t : 𝒯) :
    linContamRB υ f_T π q cq ε θ t = f_T θ t / linContamPredictive υ f_T π q cq ε t := by
  rfl

@[simp]
theorem linContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ) (t : 𝒯) :
    linContamRB υ f_T π q cq 0 θ t = statRelativeBelief υ f_T π θ t := by
  simp [linContamRB, statRelativeBelief]

/-- Perturbed discrete Bayes factor
$BF_\varepsilon(\theta \mid t) =
\frac{(1 - \pi_\varepsilon(\theta))\,RB_\varepsilon(\theta \mid t)}
{1 - \pi_\varepsilon(\theta)\,RB_\varepsilon(\theta \mid t)}$
under linear contamination of the prior. -/
noncomputable def linContamBF (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq ε : ℝ) (θ : Θ) (t : 𝒯) : ℝ :=
  (1 - linContamPriorDensity π q cq ε θ) * linContamRB υ f_T π q cq ε θ t /
    (1 - linContamPriorDensity π q cq ε θ * linContamRB υ f_T π q cq ε θ t)

theorem linContamBF_def (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (cq ε : ℝ) :
    linContamBF υ f_T π q cq ε =
      fun θ t ↦ (1 - linContamPriorDensity π q cq ε θ) * linContamRB υ f_T π q cq ε θ t /
        (1 - linContamPriorDensity π q cq ε θ * linContamRB υ f_T π q cq ε θ t) := by
  rfl

@[grind =]
theorem linContamBF_apply (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq ε : ℝ) (θ : Θ) (t : 𝒯) :
    linContamBF υ f_T π q cq ε θ t =
      (1 - linContamPriorDensity π q cq ε θ) * linContamRB υ f_T π q cq ε θ t /
        (1 - linContamPriorDensity π q cq ε θ * linContamRB υ f_T π q cq ε θ t) := by
  rfl

@[simp]
theorem linContamBF_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ) (t : 𝒯) :
    linContamBF υ f_T π q cq 0 θ t = statBayesFactor υ f_T π θ t := by
  simp [linContamBF, statBayesFactor]

/-- Equivalence between `linContamBF` and the posterior-to-prior odds ratio for the singleton
hypothesis $\{\theta\}$ under a discrete prior equipped with counting measure. -/
theorem linContamBF_eq_posterior_prior_odds
    (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (cq ε : ℝ) (θ : Θ) (t : 𝒯)
    (hp_pos : 0 < linContamPriorDensity π q cq ε θ)
    (hp_lt : linContamPriorDensity π q cq ε θ < 1)
    (hm_pos : 0 < linContamPredictive Measure.count f_T π q cq ε t)
    (hpost_lt : f_T θ t * linContamPriorDensity π q cq ε θ <
      linContamPredictive Measure.count f_T π q cq ε t) :
    let p_θ := linContamPriorDensity π q cq ε θ
    let m_ε := linContamPredictive Measure.count f_T π q cq ε t
    let post_θ := f_T θ t * p_θ / m_ε
    linContamBF Measure.count f_T π q cq ε θ t =
      (post_θ / (1 - post_θ)) / (p_θ / (1 - p_θ)) := by
  intro p_θ m_ε post_θ
  have hm_ne : m_ε ≠ 0 := hm_pos.ne'
  have hp_ne : p_θ ≠ 0 := hp_pos.ne'
  have h1p_ne : 1 - p_θ ≠ 0 := sub_ne_zero.mpr hp_lt.ne'
  have hdiff_ne : m_ε - f_T θ t * p_θ ≠ 0 := sub_ne_zero.mpr hpost_lt.ne'
  have h1post_ne : 1 - post_θ ≠ 0 := by
    change 1 - f_T θ t * p_θ / m_ε ≠ 0
    rw [sub_ne_zero]
    intro h_eq
    have hmul : 1 * m_ε = f_T θ t * p_θ := (eq_div_iff hm_ne).mp h_eq
    rw [one_mul] at hmul
    exact hdiff_ne (sub_eq_zero.mpr hmul)
  have h1prb_ne : 1 - p_θ * (f_T θ t / m_ε) ≠ 0 := by
    have h_eq : p_θ * (f_T θ t / m_ε) = post_θ := by
      change p_θ * (f_T θ t / m_ε) = f_T θ t * p_θ / m_ε
      ring
    rwa [h_eq]
  rw [linContamBF_apply, linContamRB_apply]
  change (1 - p_θ) * (f_T θ t / m_ε) / (1 - p_θ * (f_T θ t / m_ε)) =
    ((f_T θ t * p_θ / m_ε) / (1 - f_T θ t * p_θ / m_ε)) / (p_θ / (1 - p_θ))
  field_simp [hm_ne, hp_ne, h1p_ne, h1post_ne, h1prb_ne, hdiff_ne]

/-- Unlogged derivative at $\varepsilon = 0$ of the relative belief ratio under linear contamination
of the prior:
$\left.\frac{\partial RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}\right|_{\varepsilon=0}
= c_q \left(1 - \frac{m_T^{(q_*)}(t)}{m_T(t)}\right) RB(\theta \mid t)$. -/
theorem hasDerivAt_linContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hm_pos : 0 < statPriorPredictive υ f_T π t) :
    HasDerivAt (fun ε ↦ linContamRB υ f_T π q cq ε θ t)
      (cq * (1 - statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t /
        statPriorPredictive υ f_T π t) * statRelativeBelief υ f_T π θ t) 0 := by
  simp only [linContamRB_apply, statRelativeBelief_apply]
  have hm_d := hasDerivAt_linContamPredictive υ f_T π q (cq := cq) (ε := 0) t hπ_int hq_int
    (by norm_num)
  have hm0 : linContamPredictive υ f_T π q cq 0 t = statPriorPredictive υ f_T π t :=
    linContamPredictive_zero υ f_T π q cq t
  have hm0_ne : linContamPredictive υ f_T π q cq 0 t ≠ 0 := by
    rw [hm0]
    exact hm_pos.ne'
  have hdiv := (hasDerivAt_const (0 : ℝ) (f_T θ t)).div hm_d hm0_ne
  convert hdiv using 1
  rw [hm0]
  have hm_ne : statPriorPredictive υ f_T π t ≠ 0 := hm_pos.ne'
  field_simp [hm_ne]
  ring

/-- Logarithmic derivative (`HasDerivAt` form) at $\varepsilon = 0$ of the relative belief ratio
under linear contamination of the prior:
$\left.\frac{\partial \log RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0} = c_q \left(1 - \frac{m_T^{(q_*)}(t)}{m_T(t)}\right)$. -/
theorem hasDerivAt_log_linContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t) :
    HasDerivAt (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ t))
      (cq * (1 - statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t /
        statPriorPredictive υ f_T π t)) 0 := by
  have hrb_d := hasDerivAt_linContamRB_zero υ f_T π q cq θ t hπ_int hq_int hm_pos
  have hrb0 : linContamRB υ f_T π q cq 0 θ t = statRelativeBelief υ f_T π θ t :=
    linContamRB_zero υ f_T π q cq θ t
  have hrb_pos : 0 < statRelativeBelief υ f_T π θ t := div_pos hf_pos hm_pos
  have hrb0_ne : linContamRB υ f_T π q cq 0 θ t ≠ 0 := by
    rw [hrb0]
    exact hrb_pos.ne'
  convert hrb_d.log hrb0_ne using 1
  rw [hrb0]
  have hrb_ne : statRelativeBelief υ f_T π θ t ≠ 0 := hrb_pos.ne'
  field_simp [hrb_ne]

/-- Logarithmic derivative (`deriv` form) at $\varepsilon = 0$ of the relative belief ratio under
linear contamination of the prior. -/
theorem deriv_log_linContamRB_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t) :
    deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ t)) 0 =
      cq * (1 - statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t /
        statPriorPredictive υ f_T π t) :=
  (hasDerivAt_log_linContamRB_zero υ f_T π q cq θ t hπ_int hq_int hf_pos hm_pos).deriv

/-- Parameter independence of the logarithmic derivative of the relative belief ratio at
$\varepsilon = 0$ under linear contamination: for any $\theta_1, \theta_2$ with positive reduced
likelihood at $t$, the logarithmic derivatives coincide. -/
theorem deriv_log_linContamRB_zero_indep (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ₁ θ₂ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hf₁ : 0 < f_T θ₁ t) (hf₂ : 0 < f_T θ₂ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t) :
    deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ₁ t)) 0 =
      deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ₂ t)) 0 := by
  rw [deriv_log_linContamRB_zero υ f_T π q cq θ₁ t hπ_int hq_int hf₁ hm_pos,
    deriv_log_linContamRB_zero υ f_T π q cq θ₂ t hπ_int hq_int hf₂ hm_pos]

/-- Logarithmic derivative (`HasDerivAt` form) at $\varepsilon = 0$ of the discrete Bayes factor
under linear contamination of the prior. -/
theorem hasDerivAt_log_linContamBF_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_lt : π θ < 1)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ * statRelativeBelief υ f_T π θ t < 1) :
    HasDerivAt (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ t))
      (deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ t)) 0 *
          (1 + (π θ / (1 - π θ)) * statBayesFactor υ f_T π θ t) +
        cq * ((π θ - q θ / cq) / (1 - π θ)) * (1 - statBayesFactor υ f_T π θ t)) 0 := by
  have hp_d := hasDerivAt_linContamPriorDensity_zero π q cq θ
  have hrb_d := hasDerivAt_linContamRB_zero υ f_T π q cq θ t hπ_int hq_int hm_pos
  have hp0 : linContamPriorDensity π q cq 0 θ = π θ := linContamPriorDensity_zero π q cq θ
  have hrb0 : linContamRB υ f_T π q cq 0 θ t = statRelativeBelief υ f_T π θ t :=
    linContamRB_zero υ f_T π q cq θ t
  have hrb_pos : 0 < linContamRB υ f_T π q cq 0 θ t := by
    rw [hrb0]
    exact div_pos hf_pos hm_pos
  have hp_lt' : linContamPriorDensity π q cq 0 θ < 1 := by rwa [hp0]
  have hprb_lt' : linContamPriorDensity π q cq 0 θ * linContamRB υ f_T π q cq 0 θ t < 1 := by
    rwa [hp0, hrb0]
  have hgen := hasDerivAt_log_perturbedBF_zero hp_d hrb_d hp_lt' hrb_pos hprb_lt'
  have hlog_rb := deriv_log_linContamRB_zero υ f_T π q cq θ t hπ_int hq_int hf_pos hm_pos
  simp only [linContamBF_apply]
  convert hgen using 1
  rw [hp0, hrb0, hlog_rb, ← statBayesFactor_apply]
  have hrb_ne : statRelativeBelief υ f_T π θ t ≠ 0 := (div_pos hf_pos hm_pos).ne'
  have h1p_ne : 1 - π θ ≠ 0 := (sub_pos.mpr hπ_lt).ne'
  field_simp [hrb_ne, h1p_ne]
  ring

/-- Logarithmic derivative (`deriv` form) at $\varepsilon = 0$ of the discrete Bayes factor under
linear contamination of the prior:
$\left.\frac{\partial \log BF_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}
= \left.\frac{\partial \log RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}\left(1 + \frac{\pi(\theta)}{1 - \pi(\theta)} BF(\theta \mid t)\right) +
c_q \frac{\pi(\theta) - q_*(\theta)}{1 - \pi(\theta)}(1 - BF(\theta \mid t))$. -/
theorem deriv_log_linContamBF_zero (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_lt : π θ < 1)
    (hf_pos : 0 < f_T θ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ * statRelativeBelief υ f_T π θ t < 1) :
    deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ t)) 0 =
      deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ t)) 0 *
          (1 + (π θ / (1 - π θ)) * statBayesFactor υ f_T π θ t) +
        cq * ((π θ - q θ / cq) / (1 - π θ)) * (1 - statBayesFactor υ f_T π θ t) :=
  (hasDerivAt_log_linContamBF_zero υ f_T π q cq θ t hπ_int hq_int hπ_lt hf_pos hm_pos
    hprb_lt).deriv

/-- Equal-prior-odds specialization ($\pi(\theta_0) = q_*(\theta_0) = 1/2$) of the logarithmic
derivative of the discrete Bayes factor under linear contamination:
$\left.\frac{\partial \log BF_\varepsilon(\theta_0 \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0} = \left.\frac{\partial \log RB_\varepsilon(\theta_0 \mid t)}
{\partial \varepsilon}\right|_{\varepsilon=0}(1 + BF(\theta_0 \mid t))$. -/
theorem deriv_log_linContamBF_zero_of_half (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ₀ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_half : π θ₀ = 1 / 2)
    (hq_half : q θ₀ / cq = 1 / 2)
    (hf_pos : 0 < f_T θ₀ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1) :
    deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ₀ t)) 0 =
      deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ₀ t)) 0 *
        (1 + statBayesFactor υ f_T π θ₀ t) := by
  have hπ_lt : π θ₀ < 1 := by linarith
  rw [deriv_log_linContamBF_zero υ f_T π q cq θ₀ t hπ_int hq_int hπ_lt hf_pos hm_pos hprb_lt,
    hπ_half, hq_half]
  ring

/-- Under $\pi(\theta_0) = q_*(\theta_0) = 1/2$, the magnitude of the logarithmic derivative of the
Bayes factor at $\varepsilon = 0$ is at least that of the relative belief ratio. -/
theorem abs_deriv_log_linContamRB_le_linContamBF_of_half
    (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (cq : ℝ) (θ₀ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_half : π θ₀ = 1 / 2)
    (hq_half : q θ₀ / cq = 1 / 2)
    (hf_pos : 0 < f_T θ₀ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1) :
    |deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ₀ t)) 0| ≤
      |deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ₀ t)) 0| := by
  rw [deriv_log_linContamBF_zero_of_half υ f_T π q cq θ₀ t hπ_int hq_int hπ_half hq_half hf_pos
    hm_pos hprb_lt, abs_mul]
  have hπ_lt : π θ₀ < 1 := by linarith
  have hbf_pos : 0 < statBayesFactor υ f_T π θ₀ t :=
    perturbedBF_pos hπ_lt (div_pos hf_pos hm_pos) hprb_lt
  have h1bf : 1 ≤ |1 + statBayesFactor υ f_T π θ₀ t| := by
    rw [abs_of_pos (by linarith)]
    linarith
  exact le_mul_of_one_le_right (abs_nonneg _) h1bf

/-- Strict sensitivity inequality under $\pi(\theta_0) = q_*(\theta_0) = 1/2$: whenever the
logarithmic derivative of the relative belief ratio at $\varepsilon = 0$ is nonzero, the Bayes
factor has strictly larger absolute logarithmic derivative. -/
theorem abs_deriv_log_linContamRB_lt_linContamBF_of_half
    (υ : Measure Θ) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ) (cq : ℝ) (θ₀ : Θ) (t : 𝒯)
    (hπ_int : Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_half : π θ₀ = 1 / 2)
    (hq_half : q θ₀ / cq = 1 / 2)
    (hf_pos : 0 < f_T θ₀ t)
    (hm_pos : 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1)
    (hderiv_ne : deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ₀ t)) 0 ≠ 0) :
    |deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ₀ t)) 0| <
      |deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ₀ t)) 0| := by
  rw [deriv_log_linContamBF_zero_of_half υ f_T π q cq θ₀ t hπ_int hq_int hπ_half hq_half hf_pos
    hm_pos hprb_lt, abs_mul]
  have hπ_lt : π θ₀ < 1 := by linarith
  have hbf_pos : 0 < statBayesFactor υ f_T π θ₀ t :=
    perturbedBF_pos hπ_lt (div_pos hf_pos hm_pos) hprb_lt
  have h1bf : 1 < |1 + statBayesFactor υ f_T π θ₀ t| := by
    rw [abs_of_pos (by linarith)]
    linarith
  exact lt_mul_of_one_lt_right (abs_pos.mpr hderiv_ne) h1bf

end LinearContamMeasure

section LinearContamExpectation

variable {Θ 𝒯 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒯]

/-- Under linear contamination of the prior, the prior-predictive expectation of the logarithmic
derivative of the relative belief ratio at $\varepsilon = 0$ vanishes identically:
$E_{m_T}\left[\left.\frac{\partial \log RB_\varepsilon(\theta \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}\right] = 0$. -/
theorem integral_predictive_mul_deriv_log_linContamRB_zero
    (υ : Measure Θ) (μ_T : Measure 𝒯) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ : Θ)
    (hπ_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hf_pos : ∀ t, 0 < f_T θ t)
    (hm_pos : ∀ t, 0 < statPriorPredictive υ f_T π t)
    (hm_one : ∫ t, statPriorPredictive υ f_T π t ∂μ_T = 1)
    (hmq_one : ∫ t, statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t ∂μ_T = 1) :
    ∫ t, statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ t)) 0 ∂μ_T = 0 := by
  have hm_int : Integrable (statPriorPredictive υ f_T π) μ_T :=
    integrable_of_integral_eq_one_real hm_one
  have hmq_int : Integrable (statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq)) μ_T :=
    integrable_of_integral_eq_one_real hmq_one
  have hpoint : (fun t ↦ statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (linContamRB υ f_T π q cq ε θ t)) 0) =
      fun t ↦ cq * (statPriorPredictive υ f_T π t -
        statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t) := by
    ext t
    rw [deriv_log_linContamRB_zero υ f_T π q cq θ t (hπ_int t) (hq_int t) (hf_pos t) (hm_pos t)]
    have hm_ne : statPriorPredictive υ f_T π t ≠ 0 := (hm_pos t).ne'
    field_simp [hm_ne]
  rw [hpoint, integral_const_mul, integral_sub hm_int hmq_int, hm_one, hmq_one, sub_self, mul_zero]

/-- Concrete counterexample on $\Theta = \mathrm{Fin}\,3$ and $\mathcal{T} = \mathrm{Bool}$
refuting the printed formula
$E_{m_T}[\partial \log BF_\varepsilon(\theta_0 \mid t) / \partial \varepsilon|_{\varepsilon=0}]
= c_q (E_{m_T^{(q_*)}}[RB(\theta_0 \mid t)] - 1)$ (as well as its sign-reversed counterpart) when
$\pi(\theta_0) = q_*(\theta_0) = 1/2$: the true expectation is $-1/16$, whereas
$c_q (E_{m_T^{(q_*)}}[RB(\theta_0 \mid t)] - 1) = 1/30$. -/
theorem linContamBF_expectation_erratum_counterexample :
    ∃ (π q : Fin 3 → ℝ) (f_T : Fin 3 → Bool → ℝ),
      (∀ θ, 0 < π θ) ∧
      (∫ θ, π θ ∂Measure.count = 1) ∧
      (∀ θ, 0 < q θ) ∧
      (∫ θ, q θ ∂Measure.count = 1) ∧
      π 0 = 1 / 2 ∧
      q 0 / 1 = 1 / 2 ∧
      (∀ θ t, 0 < f_T θ t) ∧
      (∀ θ, ∫ t, f_T θ t ∂Measure.count = 1) ∧
      (∀ t, π 0 * statRelativeBelief Measure.count f_T π 0 t < 1) ∧
      (∫ t, statPriorPredictive Measure.count f_T π t *
        deriv (fun ε ↦ Real.log (linContamBF Measure.count f_T π q 1 ε 0 t)) 0
          ∂Measure.count = -1 / 16) ∧
      (1 * ((∫ t, statPriorPredictive Measure.count f_T (fun θ ↦ q θ / 1) t *
        statRelativeBelief Measure.count f_T π 0 t ∂Measure.count) - 1) = 1 / 30) ∧
      (∫ t, statPriorPredictive Measure.count f_T π t *
        deriv (fun ε ↦ Real.log (linContamBF Measure.count f_T π q 1 ε 0 t)) 0
          ∂Measure.count ≠
        1 * ((∫ t, statPriorPredictive Measure.count f_T (fun θ ↦ q θ / 1) t *
          statRelativeBelief Measure.count f_T π 0 t ∂Measure.count) - 1)) ∧
      (∫ t, statPriorPredictive Measure.count f_T π t *
        deriv (fun ε ↦ Real.log (linContamBF Measure.count f_T π q 1 ε 0 t)) 0
          ∂Measure.count ≠
        1 * (1 - (∫ t, statPriorPredictive Measure.count f_T (fun θ ↦ q θ / 1) t *
          statRelativeBelief Measure.count f_T π 0 t ∂Measure.count))) := by
  let π : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let q : Fin 3 → ℝ := ![1 / 2, 3 / 8, 1 / 8]
  let f_T : Fin 3 → Bool → ℝ := fun θ b ↦
    match θ, b with
    | 0, true => 3 / 4
    | 0, false => 1 / 4
    | 1, true => 3 / 4
    | 1, false => 1 / 4
    | 2, true => 1 / 4
    | 2, false => 3 / 4
  have hm_true : statPriorPredictive Measure.count f_T π true = 5 / 8 := by
    simp [statPriorPredictive, Fin.sum_univ_three, π, f_T]
    norm_num
  have hm_false : statPriorPredictive Measure.count f_T π false = 3 / 8 := by
    simp [statPriorPredictive, Fin.sum_univ_three, π, f_T]
    norm_num
  have hmq_true : statPriorPredictive Measure.count f_T (fun θ ↦ q θ / 1) true = 11 / 16 := by
    simp [statPriorPredictive, Fin.sum_univ_three, q, f_T]
    norm_num
  have hmq_false : statPriorPredictive Measure.count f_T (fun θ ↦ q θ / 1) false = 5 / 16 := by
    simp [statPriorPredictive, Fin.sum_univ_three, q, f_T]
    norm_num
  have hrb_true : statRelativeBelief Measure.count f_T π 0 true = 6 / 5 := by
    rw [statRelativeBelief_apply, hm_true]
    change (3 / 4 : ℝ) / (5 / 8) = 6 / 5
    norm_num
  have hrb_false : statRelativeBelief Measure.count f_T π 0 false = 2 / 3 := by
    rw [statRelativeBelief_apply, hm_false]
    change (1 / 4 : ℝ) / (3 / 8) = 2 / 3
    norm_num
  have hbf_true : statBayesFactor Measure.count f_T π 0 true = 3 / 2 := by
    rw [statBayesFactor_apply, hrb_true]
    simp only [Matrix.cons_val_zero, π]
    norm_num
  have hbf_false : statBayesFactor Measure.count f_T π 0 false = 1 / 2 := by
    rw [statBayesFactor_apply, hrb_false]
    simp only [Matrix.cons_val_zero, π]
    norm_num
  have hd_true : deriv (fun ε ↦ Real.log (linContamBF Measure.count f_T π q 1 ε 0 true)) 0 =
      -1 / 4 := by
    rw [deriv_log_linContamBF_zero_of_half Measure.count f_T π q 1 0 true
      (Integrable.of_finite) (Integrable.of_finite)
      (by simp [π]) (by simp [q]) (by simp [f_T]) (by rw [hm_true]; norm_num)
      (by rw [hrb_true]; simp [π]; norm_num),
      deriv_log_linContamRB_zero Measure.count f_T π q 1 0 true
        (Integrable.of_finite) (Integrable.of_finite)
        (by simp [f_T]) (by rw [hm_true]; norm_num),
      hm_true, hmq_true, hbf_true]
    norm_num
  have hd_false : deriv (fun ε ↦ Real.log (linContamBF Measure.count f_T π q 1 ε 0 false)) 0 =
      1 / 4 := by
    rw [deriv_log_linContamBF_zero_of_half Measure.count f_T π q 1 0 false
      (Integrable.of_finite) (Integrable.of_finite)
      (by simp [π]) (by simp [q]) (by simp [f_T]) (by rw [hm_false]; norm_num)
      (by rw [hrb_false]; simp [π]; norm_num),
      deriv_log_linContamRB_zero Measure.count f_T π q 1 0 false
        (Integrable.of_finite) (Integrable.of_finite)
        (by simp [f_T]) (by rw [hm_false]; norm_num),
      hm_false, hmq_false, hbf_false]
    norm_num
  have hlhs : ∫ t, statPriorPredictive Measure.count f_T π t *
      deriv (fun ε ↦ Real.log (linContamBF Measure.count f_T π q 1 ε 0 t)) 0
        ∂Measure.count = -1 / 16 := by
    rw [integral_count]
    simp only [Fintype.sum_bool, hm_true, hm_false, hd_true, hd_false]
    norm_num
  have hrhs : 1 * ((∫ t, statPriorPredictive Measure.count f_T (fun θ ↦ q θ / 1) t *
      statRelativeBelief Measure.count f_T π 0 t ∂Measure.count) - 1) = 1 / 30 := by
    rw [integral_count]
    simp only [Fintype.sum_bool, hmq_true, hmq_false, hrb_true, hrb_false]
    norm_num
  refine ⟨π, q, f_T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlhs, hrhs, ?_, ?_⟩
  · intro θ
    fin_cases θ <;> simp [π]
  · simp [Fin.sum_univ_three, π]
    norm_num
  · intro θ
    fin_cases θ <;> simp [q]
  · simp [Fin.sum_univ_three, q]
    norm_num
  · simp [π]
  · simp [q]
  · intro θ t
    fin_cases θ <;> cases t <;> simp [f_T]
  · intro θ
    fin_cases θ <;> (simp [f_T]; norm_num)
  · intro t
    cases t
    · rw [hrb_false]; simp [π]; norm_num
    · rw [hrb_true]; simp [π]; norm_num
  · rw [hlhs, hrhs]; norm_num
  · rw [hlhs, integral_count]
    simp only [Fintype.sum_bool, hmq_true, hmq_false, hrb_true, hrb_false]
    norm_num

/-- Repaired prior-predictive expectation of the logarithmic derivative of the discrete Bayes
factor at $\varepsilon = 0$ under linear contamination when $\pi(\theta_0) = q_*(\theta_0) = 1/2$:
$E_{m_T}\left[\left.\frac{\partial \log BF_\varepsilon(\theta_0 \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}\right] = c_q \left(E_{m_T}[BF(\theta_0 \mid t)] -
E_{m_T^{(q_*)}}[BF(\theta_0 \mid t)]\right)$. -/
theorem integral_predictive_mul_deriv_log_linContamBF_zero_of_half
    (υ : Measure Θ) (μ_T : Measure 𝒯) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ₀ : Θ)
    (hπ_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_half : π θ₀ = 1 / 2)
    (hq_half : q θ₀ / cq = 1 / 2)
    (hf_pos : ∀ t, 0 < f_T θ₀ t)
    (hm_pos : ∀ t, 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : ∀ t, π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1)
    (hm_one : ∫ t, statPriorPredictive υ f_T π t ∂μ_T = 1)
    (hmq_one : ∫ t, statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t ∂μ_T = 1)
    (hbf_m_int : Integrable (fun t ↦ statPriorPredictive υ f_T π t *
      statBayesFactor υ f_T π θ₀ t) μ_T)
    (hbf_mq_int : Integrable (fun t ↦ statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
      statBayesFactor υ f_T π θ₀ t) μ_T) :
    ∫ t, statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ₀ t)) 0 ∂μ_T =
      cq * ((∫ t, statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t ∂μ_T) -
        (∫ t, statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
          statBayesFactor υ f_T π θ₀ t ∂μ_T)) := by
  have hm_int : Integrable (statPriorPredictive υ f_T π) μ_T :=
    integrable_of_integral_eq_one_real hm_one
  have hmq_int : Integrable (statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq)) μ_T :=
    integrable_of_integral_eq_one_real hmq_one
  have hpoint : (fun t ↦ statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ₀ t)) 0) =
      fun t ↦ cq * ((statPriorPredictive υ f_T π t -
          statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t) +
        (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t -
          statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
            statBayesFactor υ f_T π θ₀ t)) := by
    ext t
    rw [deriv_log_linContamBF_zero_of_half υ f_T π q cq θ₀ t (hπ_int t) (hq_int t) hπ_half
      hq_half (hf_pos t) (hm_pos t) (hprb_lt t),
      deriv_log_linContamRB_zero υ f_T π q cq θ₀ t (hπ_int t) (hq_int t) (hf_pos t) (hm_pos t)]
    have hm_ne : statPriorPredictive υ f_T π t ≠ 0 := (hm_pos t).ne'
    field_simp [hm_ne]
  have hint1 : ∫ t, (statPriorPredictive υ f_T π t -
      statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t) ∂μ_T = 0 := by
    rw [integral_sub hm_int hmq_int, hm_one, hmq_one, sub_self]
  have hint2 : ∫ t, (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t -
      statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
        statBayesFactor υ f_T π θ₀ t) ∂μ_T =
      (∫ t, statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t ∂μ_T) -
        (∫ t, statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
          statBayesFactor υ f_T π θ₀ t ∂μ_T) :=
    integral_sub hbf_m_int hbf_mq_int
  have hint_add : ∫ t, ((statPriorPredictive υ f_T π t -
      statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t) +
      (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t -
        statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
          statBayesFactor υ f_T π θ₀ t)) ∂μ_T =
      (∫ t, (statPriorPredictive υ f_T π t -
        statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t) ∂μ_T) +
      (∫ t, (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t -
        statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
          statBayesFactor υ f_T π θ₀ t) ∂μ_T) :=
    integral_add (hm_int.sub hmq_int) (hbf_m_int.sub hbf_mq_int)
  rw [hpoint, integral_const_mul, hint_add, hint1, hint2, zero_add]

/-- Alternative-hypothesis predictive density representation of the repaired prior-predictive
expectation under $\pi(\theta_0) = q_*(\theta_0) = 1/2$: writing
$m_{T,c}^{(q_*)}(t) = 2 m_T^{(q_*)}(t) - f_{\theta_0,T}(t)$,
$E_{m_T}\left[\left.\frac{\partial \log BF_\varepsilon(\theta_0 \mid t)}{\partial \varepsilon}
\right|_{\varepsilon=0}\right] = \frac{c_q}{2}\left(1 -
\int_{\mathcal{T}} (2 m_T^{(q_*)}(t) - f_{\theta_0,T}(t))\,BF(\theta_0 \mid t)
\,d\mu_T(t)\right)$. -/
theorem integral_predictive_mul_deriv_log_linContamBF_zero_alt_of_half
    (υ : Measure Θ) (μ_T : Measure 𝒯) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ₀ : Θ)
    (hπ_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_half : π θ₀ = 1 / 2)
    (hq_half : q θ₀ / cq = 1 / 2)
    (hf_pos : ∀ t, 0 < f_T θ₀ t)
    (hm_pos : ∀ t, 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : ∀ t, π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1)
    (hm_one : ∫ t, statPriorPredictive υ f_T π t ∂μ_T = 1)
    (hmq_one : ∫ t, statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t ∂μ_T = 1)
    (hf_one : ∫ t, f_T θ₀ t ∂μ_T = 1)
    (hbf_m_int : Integrable (fun t ↦ statPriorPredictive υ f_T π t *
      statBayesFactor υ f_T π θ₀ t) μ_T)
    (hbf_mq_int : Integrable (fun t ↦ statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
      statBayesFactor υ f_T π θ₀ t) μ_T) :
    ∫ t, statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ₀ t)) 0 ∂μ_T =
      (cq / 2) * (1 - ∫ t, (2 * statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t - f_T θ₀ t) *
        statBayesFactor υ f_T π θ₀ t ∂μ_T) := by
  rw [integral_predictive_mul_deriv_log_linContamBF_zero_of_half υ μ_T f_T π q cq θ₀
    hπ_int hq_int hπ_half hq_half hf_pos hm_pos hprb_lt hm_one hmq_one hbf_m_int hbf_mq_int]
  have hf_int : Integrable (f_T θ₀) μ_T := integrable_of_integral_eq_one_real hf_one
  have hrel : ∀ t, f_T θ₀ t * statBayesFactor υ f_T π θ₀ t =
      2 * (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t) - f_T θ₀ t := by
    intro t
    have hm_ne : statPriorPredictive υ f_T π t ≠ 0 := (hm_pos t).ne'
    have h1prb_ne : 1 - π θ₀ * statRelativeBelief υ f_T π θ₀ t ≠ 0 :=
      (sub_pos.mpr (hprb_lt t)).ne'
    have h2m_ne : 2 * statPriorPredictive υ f_T π t - f_T θ₀ t ≠ 0 := by
      have hlt := hprb_lt t
      rw [hπ_half, statRelativeBelief_apply] at hlt
      have hmul : (1 / 2) * f_T θ₀ t < statPriorPredictive υ f_T π t := by
        have := (mul_lt_mul_of_pos_right hlt (hm_pos t))
        linarith [(div_mul_cancel₀ (f_T θ₀ t) hm_ne)]
      linarith
    rw [statBayesFactor_apply, statRelativeBelief_apply, hπ_half]
    field_simp [hm_ne, h2m_ne]
    ring
  have hf_bf_int : Integrable (fun t ↦ f_T θ₀ t * statBayesFactor υ f_T π θ₀ t) μ_T := by
    have h_eq : (fun t ↦ f_T θ₀ t * statBayesFactor υ f_T π θ₀ t) =
        fun t ↦ 2 * (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t) - f_T θ₀ t :=
      funext hrel
    rw [h_eq]
    exact (hbf_m_int.const_mul 2).sub hf_int
  have halt_eq : (fun t ↦ (2 * statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t - f_T θ₀ t) *
      statBayesFactor υ f_T π θ₀ t) =
      fun t ↦ 2 * (statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
        statBayesFactor υ f_T π θ₀ t) -
        (2 * (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t) - f_T θ₀ t) := by
    ext t
    rw [sub_mul, hrel t]
    ring
  have hint_sub1 : ∫ t, (2 * (statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
      statBayesFactor υ f_T π θ₀ t) -
      (2 * (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t) - f_T θ₀ t)) ∂μ_T =
      (∫ t, 2 * (statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
        statBayesFactor υ f_T π θ₀ t) ∂μ_T) -
      (∫ t, (2 * (statPriorPredictive υ f_T π t * statBayesFactor υ f_T π θ₀ t) -
        f_T θ₀ t) ∂μ_T) :=
    integral_sub (hbf_mq_int.const_mul 2) ((hbf_m_int.const_mul 2).sub hf_int)
  have hint_sub2 : ∫ t, (2 * (statPriorPredictive υ f_T π t *
      statBayesFactor υ f_T π θ₀ t) - f_T θ₀ t) ∂μ_T =
      (∫ t, 2 * (statPriorPredictive υ f_T π t *
        statBayesFactor υ f_T π θ₀ t) ∂μ_T) - (∫ t, f_T θ₀ t ∂μ_T) :=
    integral_sub (hbf_m_int.const_mul 2) hf_int
  rw [halt_eq, hint_sub1, hint_sub2, integral_const_mul, integral_const_mul, hf_one]
  ring

/-- When $q_* = \pi$ (no prior contamination direction change), the prior-predictive expectation of
the logarithmic derivative of the Bayes factor at $\varepsilon = 0$ vanishes. -/
theorem integral_predictive_mul_deriv_log_linContamBF_zero_eq_zero_of_eq
    (υ : Measure Θ) (μ_T : Measure 𝒯) (f_T : Θ → 𝒯 → ℝ) (π q : Θ → ℝ)
    (cq : ℝ) (θ₀ : Θ)
    (hπ_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * π ϑ) υ)
    (hq_int : ∀ t, Integrable (fun ϑ ↦ f_T ϑ t * q ϑ) υ)
    (hπ_half : π θ₀ = 1 / 2)
    (hf_pos : ∀ t, 0 < f_T θ₀ t)
    (hm_pos : ∀ t, 0 < statPriorPredictive υ f_T π t)
    (hprb_lt : ∀ t, π θ₀ * statRelativeBelief υ f_T π θ₀ t < 1)
    (hm_one : ∫ t, statPriorPredictive υ f_T π t ∂μ_T = 1)
    (hbf_m_int : Integrable (fun t ↦ statPriorPredictive υ f_T π t *
      statBayesFactor υ f_T π θ₀ t) μ_T)
    (hq_eq : ∀ ϑ, q ϑ / cq = π ϑ) :
    ∫ t, statPriorPredictive υ f_T π t *
      deriv (fun ε ↦ Real.log (linContamBF υ f_T π q cq ε θ₀ t)) 0 ∂μ_T = 0 := by
  have hfun_eq : (fun ϑ ↦ q ϑ / cq) = π := funext hq_eq
  have hmq_one : ∫ t, statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t ∂μ_T = 1 := by
    rwa [hfun_eq]
  have hbf_mq_int : Integrable (fun t ↦ statPriorPredictive υ f_T (fun ϑ ↦ q ϑ / cq) t *
      statBayesFactor υ f_T π θ₀ t) μ_T := by
    rwa [hfun_eq]
  rw [integral_predictive_mul_deriv_log_linContamBF_zero_of_half υ μ_T f_T π q cq θ₀
    hπ_int hq_int hπ_half (by rw [hq_eq θ₀, hπ_half]) hf_pos hm_pos hprb_lt hm_one hmq_one
    hbf_m_int hbf_mq_int, hfun_eq, sub_self, mul_zero]

end LinearContamExpectation

end Papers.arxiv_2301_08994
