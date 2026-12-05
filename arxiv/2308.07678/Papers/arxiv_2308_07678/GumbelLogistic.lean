module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Peng Lu, Qian-Qian Zhou,
   Xing-Wang Zhou, "The infimum values of the probability functions for some infinitely
   divisible distributions motivated by Chv\'{a}tal's theorem", arXiv:2308.07678,
   https://arxiv.org/abs/2308.07678. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Gumbel.Moments
import TauCeti.Probability.Distributions.Logistic.Moments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Infimum Probability Values for Gumbel and Logistic Distributions

This module formalizes under standard Lean axioms the analysis of
$\inf_{\mu, \beta} \mathbb{P}(X_{\mu,\beta} \le \kappa \mathbb{E}[X_{\mu,\beta}])$ for the Gumbel
and logistic families, where $\mu \in \mathbb{R}$, $\beta > 0$, and $\kappa \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2308_07678.gumbelProbFn`: reduced Gumbel tail function
  $g_\kappa(x) = \exp(-\exp(-[(\kappa - 1)x + \kappa \gamma]))$ for $x = \mu / \beta$.
* `Papers.arxiv_2308_07678.gumbel_prob_le_mul_expectation` and
  `Papers.arxiv_2308_07678.hasLaw_gumbel_prob_le_mul_expectation`: measure and random-variable
  bridges expressing $\mathbb{P}(X_{\mu,\beta} \le \kappa \mathbb{E}[X_{\mu,\beta}])$ as
  `gumbelProbFn κ (μ / β)`.
* `Papers.arxiv_2308_07678.sInf_gumbel_prob_of_lt_one`,
  `Papers.arxiv_2308_07678.sInf_gumbel_prob_of_gt_one`,
  `Papers.arxiv_2308_07678.sInf_gumbelProbFn_one`, and
  `Papers.arxiv_2308_07678.sInf_gumbel_prob_one`: infimum values for the Gumbel family across
  $\kappa < 1$, $\kappa > 1$, and $\kappa = 1$, together with the lower bound
  `Papers.arxiv_2308_07678.gumbelProbFn_one_gt_half` ($\exp(-\exp(-\gamma)) > 1/2$).
* `Papers.arxiv_2308_07678.gumbelProbFn_tendsto_atBot_one_of_lt_one`,
  `Papers.arxiv_2308_07678.gumbelProbFn_not_tendsto_atBot_zero`, and
  `Papers.arxiv_2308_07678.gumbelProbFn_half_not_tendsto_atBot_zero`: limit at $-\infty$ and
  counterexample for the $\kappa < 1$ proof limit typo.
* `Papers.arxiv_2308_07678.logisticProbFn`: reduced logistic tail function
  $g_\kappa(y) = (1 + \exp(-(\kappa - 1)y))^{-1}$ for $y = \mu / \beta$.
* `Papers.arxiv_2308_07678.logistic_prob_le_mul_expectation` and
  `Papers.arxiv_2308_07678.hasLaw_logistic_prob_le_mul_expectation`: measure and random-variable
  bridges expressing $\mathbb{P}(X_{\mu,\beta} \le \kappa \mathbb{E}[X_{\mu,\beta}])$ as
  `logisticProbFn κ (μ / β)`.
* `Papers.arxiv_2308_07678.sInf_logistic_prob_of_lt_one`,
  `Papers.arxiv_2308_07678.sInf_logistic_prob_of_gt_one`, and
  `Papers.arxiv_2308_07678.sInf_logistic_prob_one`: infimum values for the logistic family across
  $\kappa < 1$, $\kappa > 1$, and $\kappa = 1$.

## Source correspondence

Formalizes Section 3.2 (equation `\eqref{4.1-a}` and Proposition 3.2) and
Section 3.3 (equation `\eqref{b2}` and Proposition 3.3) of
`main.tex` (lines 290–397).

## Formalization Notes

In `main.tex` (arXiv:2308.07678, Section 3.2, proof of
Proposition 3.2(i), line 341), for $\kappa < 1$ the function $g_\kappa(x)$ is strictly decreasing,
so $\inf_{x \in \mathbb{R}} g_\kappa(x) = \lim_{x \to +\infty} g_\kappa(x) = 0$ (matching the
statement of Proposition 3.2(i)), whereas the proof text writes
$\inf_{x \in \mathbb{R}} g_\kappa(x) = \lim_{x \to -\infty} g_\kappa(x) = 0$. In fact,
$\lim_{x \to -\infty} g_\kappa(x) = 1$ for every $\kappa < 1$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal

namespace Papers.arxiv_2308_07678

private lemma csInf_range_eq_zero_of_nonneg_of_tendsto {f : ℝ → ℝ} {l : Filter ℝ}
    [l.NeBot] (hf : ∀ x, 0 ≤ f x) (hlim : Tendsto f l (nhds 0)) :
    sInf (Set.range f) = 0 := by
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨x, hx⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    rw [zero_add]
    exact (csInf_le ⟨0, Set.forall_mem_range.2 hf⟩ ⟨x, rfl⟩).trans_lt hx
  · exact le_csInf (Set.range_nonempty f) (Set.forall_mem_range.2 hf)

/-! ### Gumbel distribution -/

/-- Reduced probability function for a Gumbel variable exceeding at most `κ` times its mean,
parametrized by `x = μ / β`. -/
noncomputable def gumbelProbFn (κ x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-((κ - 1) * x + κ * Real.eulerMascheroniConstant)))

/-- Definitional unfolding lemma for `gumbelProbFn`. -/
theorem gumbelProbFn_def (κ x : ℝ) :
    gumbelProbFn κ x =
      Real.exp (-Real.exp (-((κ - 1) * x + κ * Real.eulerMascheroniConstant))) :=
  rfl

/-- For a positive-scale Gumbel measure `gumbelMeasure μ β`, the cumulative distribution function
at `κ` times its mean equals `gumbelProbFn κ (μ / β)`. -/
theorem gumbel_prob_le_mul_expectation (μ β : ℝ) (hβ : 0 < β) (κ : ℝ) :
    cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β) = gumbelProbFn κ (μ / β) := by
  rw [integral_id_gumbelMeasure hβ μ, cdf_gumbelMeasure_eq hβ μ, gumbelProbFn_def]
  congr 2
  have hexp :
      -((κ * (μ + β * Real.eulerMascheroniConstant) - μ) / β) =
        -((κ - 1) * (μ / β) + κ * Real.eulerMascheroniConstant) := by
    field_simp [hβ.ne']
    ring
  rw [hexp]

/-- For any random variable `X` having law `gumbelMeasure μ β` with `0 < β`, the probability
`P {ω | X ω ≤ κ * ∫ ω', X ω' ∂P}` equals `gumbelProbFn κ (μ / β)`. -/
theorem hasLaw_gumbel_prob_le_mul_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ β κ : ℝ} (hβ : 0 < β)
    (hX : HasLaw X (gumbelMeasure μ β) P) :
    P.real {ω | X ω ≤ κ * ∫ ω', X ω' ∂P} = gumbelProbFn κ (μ / β) := by
  have := isProbabilityMeasure_gumbelMeasure hβ μ
  rw [hX.integral_eq, hX.measureReal_eq (p := fun y => y ≤ _) measurableSet_Iic]
  change (gumbelMeasure μ β).real (Iic _) = _
  rw [← cdf_eq_real]
  exact gumbel_prob_le_mul_expectation μ β hβ κ

/-- The infimum over all location parameters `μ : ℝ` and positive scales `β > 0` of
`cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β)` coincides with the infimum of
`gumbelProbFn κ` over `ℝ`. -/
theorem sInf_gumbel_prob_eq_sInf_gumbelProbFn (κ : ℝ) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β)} =
      sInf (Set.range (gumbelProbFn κ)) := by
  have hset :
      {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
        p = cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β)} =
        Set.range (gumbelProbFn κ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨μ, β, hβ, rfl⟩
      exact ⟨μ / β, (gumbel_prob_le_mul_expectation μ β hβ κ).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x, 1, zero_lt_one, ?_⟩
      rw [gumbel_prob_le_mul_expectation x 1 zero_lt_one κ, div_one]
  rw [hset]

private lemma gumbelProbFn_inner_tendsto_atBot_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    Tendsto (fun x : ℝ => (κ - 1) * x + κ * Real.eulerMascheroniConstant) atTop atBot :=
  tendsto_atBot_add_const_right atTop (κ * Real.eulerMascheroniConstant)
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hκ))

private lemma gumbelProbFn_inner_tendsto_atTop_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    Tendsto (fun x : ℝ => (κ - 1) * x + κ * Real.eulerMascheroniConstant) atBot atTop :=
  tendsto_atTop_add_const_right atBot (κ * Real.eulerMascheroniConstant)
    (tendsto_id.const_mul_atBot_of_neg (sub_neg.mpr hκ))

private lemma gumbelProbFn_inner_tendsto_atBot_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    Tendsto (fun x : ℝ => (κ - 1) * x + κ * Real.eulerMascheroniConstant) atBot atBot :=
  tendsto_atBot_add_const_right atBot (κ * Real.eulerMascheroniConstant)
    (tendsto_id.const_mul_atBot (sub_pos.mpr hκ))

/-- For `κ < 1`, `gumbelProbFn κ` is strictly decreasing on `ℝ`. -/
theorem gumbelProbFn_strictAnti_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    StrictAnti (gumbelProbFn κ) := by
  intro x y hxy
  rw [gumbelProbFn_def, gumbelProbFn_def]
  have h1 : (κ - 1) * y < (κ - 1) * x := mul_lt_mul_of_neg_left hxy (sub_neg.mpr hκ)
  have h2 : -((κ - 1) * x + κ * Real.eulerMascheroniConstant) <
      -((κ - 1) * y + κ * Real.eulerMascheroniConstant) := by linarith
  exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr h2))

/-- For `κ < 1`, `gumbelProbFn κ x` tends to `0` as `x → +∞`. -/
theorem gumbelProbFn_tendsto_atTop_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    Filter.Tendsto (gumbelProbFn κ) Filter.atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-((κ - 1) * x + κ * Real.eulerMascheroniConstant)))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (gumbelProbFn_inner_tendsto_atBot_of_lt_one hκ))
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)

/-- For `κ < 1`, the infimum of `gumbelProbFn κ` over `ℝ` is `0`. -/
theorem sInf_gumbelProbFn_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    sInf (Set.range (gumbelProbFn κ)) = 0 :=
  csInf_range_eq_zero_of_nonneg_of_tendsto (fun _ => Real.exp_nonneg _)
    (gumbelProbFn_tendsto_atTop_of_lt_one hκ)

/-- For `κ < 1`, the infimum of `cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β)`
over `μ : ℝ` and `β > 0` is `0`. -/
theorem sInf_gumbel_prob_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β)} = 0 := by
  rw [sInf_gumbel_prob_eq_sInf_gumbelProbFn, sInf_gumbelProbFn_of_lt_one hκ]

/-- For `1 < κ`, `gumbelProbFn κ` is strictly increasing on `ℝ`. -/
theorem gumbelProbFn_strictMono_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    StrictMono (gumbelProbFn κ) := by
  intro x y hxy
  rw [gumbelProbFn_def, gumbelProbFn_def]
  have h1 : (κ - 1) * x < (κ - 1) * y := mul_lt_mul_of_pos_left hxy (sub_pos.mpr hκ)
  have h2 : -((κ - 1) * y + κ * Real.eulerMascheroniConstant) <
      -((κ - 1) * x + κ * Real.eulerMascheroniConstant) := by linarith
  exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr h2))

/-- For `1 < κ`, `gumbelProbFn κ x` tends to `0` as `x → -∞`. -/
theorem gumbelProbFn_tendsto_atBot_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    Filter.Tendsto (gumbelProbFn κ) Filter.atBot (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-((κ - 1) * x + κ * Real.eulerMascheroniConstant)))
      atBot atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (gumbelProbFn_inner_tendsto_atBot_of_gt_one hκ))
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)

/-- For `1 < κ`, the infimum of `gumbelProbFn κ` over `ℝ` is `0`. -/
theorem sInf_gumbelProbFn_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    sInf (Set.range (gumbelProbFn κ)) = 0 :=
  csInf_range_eq_zero_of_nonneg_of_tendsto (fun _ => Real.exp_nonneg _)
    (gumbelProbFn_tendsto_atBot_of_gt_one hκ)

/-- For `1 < κ`, the infimum of `cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β)`
over `μ : ℝ` and `β > 0` is `0`. -/
theorem sInf_gumbel_prob_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (gumbelMeasure μ β) (κ * ∫ y, y ∂gumbelMeasure μ β)} = 0 := by
  rw [sInf_gumbel_prob_eq_sInf_gumbelProbFn, sInf_gumbelProbFn_of_gt_one hκ]

/-- At `κ = 1`, `gumbelProbFn 1 x` is constant and equals `exp (-exp (-γ))`. -/
theorem gumbelProbFn_one (x : ℝ) :
    gumbelProbFn 1 x = Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) := by
  rw [gumbelProbFn_def]
  simp

/-- The critical constant `exp (-exp (-γ))` strictly exceeds `1 / 2`. -/
theorem gumbelProbFn_one_gt_half :
    1 / 2 < Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) := by
  have hγ : Real.exp (-Real.eulerMascheroniConstant) < Real.exp (-(1 / 2 : ℝ)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg Real.one_half_lt_eulerMascheroniConstant)
  have hsq : Real.exp (-(1 / 2 : ℝ)) ^ 2 < Real.log 2 ^ 2 := by
    have hexp_sq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul]
      norm_num [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) Real.exp_one_gt_d9
    have hlog_sq : (0.6931471803 : ℝ) ^ 2 < Real.log 2 ^ 2 := by
      nlinarith [Real.log_two_gt_d9]
    rw [hexp_sq]
    linarith
  have hhalf_log : Real.exp (-(1 / 2 : ℝ)) < Real.log 2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.log_nonneg (by norm_num)) hsq
  have hexp_log : Real.exp (-Real.eulerMascheroniConstant) < Real.log 2 :=
    hγ.trans hhalf_log
  have hlog_half : Real.log (1 / 2) < -Real.exp (-Real.eulerMascheroniConstant) := by
    rw [one_div, Real.log_inv]
    exact neg_lt_neg hexp_log
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mp hlog_half

/-- At `κ = 1`, the infimum of `gumbelProbFn 1` over `ℝ` equals `exp (-exp (-γ))`. -/
theorem sInf_gumbelProbFn_one :
    sInf (Set.range (gumbelProbFn 1)) =
      Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) := by
  have hfun : gumbelProbFn 1 = fun _ => Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) :=
    funext gumbelProbFn_one
  rw [hfun, Set.range_const, csInf_singleton]

/-- At `κ = 1`, the infimum of `cdf (gumbelMeasure μ β) (1 * ∫ y, y ∂gumbelMeasure μ β)`
over `μ : ℝ` and `β > 0` equals `exp (-exp (-γ))`. -/
theorem sInf_gumbel_prob_one :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (gumbelMeasure μ β) (1 * ∫ y, y ∂gumbelMeasure μ β)} =
      Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) := by
  rw [sInf_gumbel_prob_eq_sInf_gumbelProbFn, sInf_gumbelProbFn_one]

/-- For `κ < 1`, `gumbelProbFn κ x` converges to `1` (rather than `0`) as `x → -∞`. -/
theorem gumbelProbFn_tendsto_atBot_one_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    Filter.Tendsto (gumbelProbFn κ) Filter.atBot (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-((κ - 1) * x + κ * Real.eulerMascheroniConstant)))
      atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (gumbelProbFn_inner_tendsto_atTop_of_lt_one hκ))
  have h2 : Tendsto (fun x : ℝ => -Real.exp (-((κ - 1) * x + κ * Real.eulerMascheroniConstant)))
      atBot (nhds 0) := by
    simpa only [neg_zero] using h1.neg
  have h3 := Real.continuous_exp.continuousAt.tendsto.comp h2
  rw [Real.exp_zero] at h3
  exact h3

/-- For `κ < 1`, `gumbelProbFn κ` does not converge to `0` as `x → -∞`. -/
theorem gumbelProbFn_not_tendsto_atBot_zero {κ : ℝ} (hκ : κ < 1) :
    ¬ Filter.Tendsto (gumbelProbFn κ) Filter.atBot (nhds 0) := by
  intro h0
  exact one_ne_zero (tendsto_nhds_unique (gumbelProbFn_tendsto_atBot_one_of_lt_one hκ) h0)

/-- Concrete counterexample at `κ = 1 / 2`: `0 < 1 / 2` and `1 / 2 < 1`, yet `gumbelProbFn (1 / 2)`
does not converge to `0` as `x → -∞`. -/
theorem gumbelProbFn_half_not_tendsto_atBot_zero :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      ¬ Filter.Tendsto (gumbelProbFn (1 / 2)) Filter.atBot (nhds 0) :=
  ⟨by norm_num, by norm_num, gumbelProbFn_not_tendsto_atBot_zero (by norm_num)⟩

/-! ### Logistic distribution -/

/-- Reduced probability function for a logistic variable exceeding at most `κ` times its mean,
parametrized by `y = μ / β`. -/
noncomputable def logisticProbFn (κ y : ℝ) : ℝ :=
  (1 + Real.exp (-((κ - 1) * y)))⁻¹

/-- Definitional unfolding lemma for `logisticProbFn`. -/
theorem logisticProbFn_def (κ y : ℝ) :
    logisticProbFn κ y = (1 + Real.exp (-((κ - 1) * y)))⁻¹ :=
  rfl

/-- For a positive-scale logistic measure `logisticMeasure μ β`, the cumulative distribution
function at `κ` times its mean equals `logisticProbFn κ (μ / β)`. -/
theorem logistic_prob_le_mul_expectation (μ β : ℝ) (hβ : 0 < β) (κ : ℝ) :
    cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β) = logisticProbFn κ (μ / β) := by
  rw [integral_id_logisticMeasure hβ μ, cdf_logisticMeasure_eq hβ μ,
    Real.sigmoid_def, logisticProbFn_def]
  congr 3
  field_simp [hβ.ne']

/-- For any random variable `X` having law `logisticMeasure μ β` with `0 < β`, the probability
`P {ω | X ω ≤ κ * ∫ ω', X ω' ∂P}` equals `logisticProbFn κ (μ / β)`. -/
theorem hasLaw_logistic_prob_le_mul_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ β κ : ℝ} (hβ : 0 < β)
    (hX : HasLaw X (logisticMeasure μ β) P) :
    P.real {ω | X ω ≤ κ * ∫ ω', X ω' ∂P} = logisticProbFn κ (μ / β) := by
  have := isProbabilityMeasure_logisticMeasure hβ μ
  rw [hX.integral_eq, hX.measureReal_eq (p := fun y => y ≤ _) measurableSet_Iic]
  change (logisticMeasure μ β).real (Iic _) = _
  rw [← cdf_eq_real]
  exact logistic_prob_le_mul_expectation μ β hβ κ

/-- The infimum over all location parameters `μ : ℝ` and positive scales `β > 0` of
`cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β)` coincides with the infimum of
`logisticProbFn κ` over `ℝ`. -/
theorem sInf_logistic_prob_eq_sInf_logisticProbFn (κ : ℝ) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β)} =
      sInf (Set.range (logisticProbFn κ)) := by
  have hset :
      {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
        p = cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β)} =
        Set.range (logisticProbFn κ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨μ, β, hβ, rfl⟩
      exact ⟨μ / β, (logistic_prob_le_mul_expectation μ β hβ κ).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨y, 1, zero_lt_one, ?_⟩
      rw [logistic_prob_le_mul_expectation y 1 zero_lt_one κ, div_one]
  rw [hset]

/-- For `κ < 1`, `logisticProbFn κ` is strictly decreasing on `ℝ`. -/
theorem logisticProbFn_strictAnti_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    StrictAnti (logisticProbFn κ) := by
  intro x y hxy
  rw [logisticProbFn_def, logisticProbFn_def]
  refine inv_strictAnti₀ (by positivity) ?_
  have h1 : (κ - 1) * y < (κ - 1) * x := mul_lt_mul_of_neg_left hxy (sub_neg.mpr hκ)
  have h2 : Real.exp (-((κ - 1) * x)) < Real.exp (-((κ - 1) * y)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- For `κ < 1`, `logisticProbFn κ y` tends to `0` as `y → +∞`. -/
theorem logisticProbFn_tendsto_atTop_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    Filter.Tendsto (logisticProbFn κ) Filter.atTop (nhds 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (-((κ - 1) * y))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hκ)))
  exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop h1)

/-- For `κ < 1`, the infimum of `logisticProbFn κ` over `ℝ` is `0`. -/
theorem sInf_logisticProbFn_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    sInf (Set.range (logisticProbFn κ)) = 0 :=
  csInf_range_eq_zero_of_nonneg_of_tendsto (fun y => by rw [logisticProbFn_def]; positivity)
    (logisticProbFn_tendsto_atTop_of_lt_one hκ)

/-- For `κ < 1`, the infimum of `cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β)`
over `μ : ℝ` and `β > 0` is `0`. -/
theorem sInf_logistic_prob_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β)} = 0 := by
  rw [sInf_logistic_prob_eq_sInf_logisticProbFn, sInf_logisticProbFn_of_lt_one hκ]

/-- For `1 < κ`, `logisticProbFn κ` is strictly increasing on `ℝ`. -/
theorem logisticProbFn_strictMono_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    StrictMono (logisticProbFn κ) := by
  intro x y hxy
  rw [logisticProbFn_def, logisticProbFn_def]
  refine inv_strictAnti₀ (by positivity) ?_
  have h1 : (κ - 1) * x < (κ - 1) * y := mul_lt_mul_of_pos_left hxy (sub_pos.mpr hκ)
  have h2 : Real.exp (-((κ - 1) * y)) < Real.exp (-((κ - 1) * x)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- For `1 < κ`, `logisticProbFn κ y` tends to `0` as `y → -∞`. -/
theorem logisticProbFn_tendsto_atBot_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    Filter.Tendsto (logisticProbFn κ) Filter.atBot (nhds 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (-((κ - 1) * y))) atBot atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot (sub_pos.mpr hκ)))
  exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop h1)

/-- For `1 < κ`, the infimum of `logisticProbFn κ` over `ℝ` is `0`. -/
theorem sInf_logisticProbFn_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    sInf (Set.range (logisticProbFn κ)) = 0 :=
  csInf_range_eq_zero_of_nonneg_of_tendsto (fun y => by rw [logisticProbFn_def]; positivity)
    (logisticProbFn_tendsto_atBot_of_gt_one hκ)

/-- For `1 < κ`, the infimum of `cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β)`
over `μ : ℝ` and `β > 0` is `0`. -/
theorem sInf_logistic_prob_of_gt_one {κ : ℝ} (hκ : 1 < κ) :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (logisticMeasure μ β) (κ * ∫ y, y ∂logisticMeasure μ β)} = 0 := by
  rw [sInf_logistic_prob_eq_sInf_logisticProbFn, sInf_logisticProbFn_of_gt_one hκ]

/-- At `κ = 1`, `logisticProbFn 1 y` is constant and equals `1 / 2`. -/
theorem logisticProbFn_one (y : ℝ) : logisticProbFn 1 y = 1 / 2 := by
  rw [logisticProbFn_def]
  norm_num

/-- At `κ = 1`, the infimum of `logisticProbFn 1` over `ℝ` equals `1 / 2`. -/
theorem sInf_logisticProbFn_one : sInf (Set.range (logisticProbFn 1)) = 1 / 2 := by
  have hfun : logisticProbFn 1 = fun _ => 1 / 2 := funext logisticProbFn_one
  rw [hfun, Set.range_const, csInf_singleton]

/-- At `κ = 1`, the infimum of `cdf (logisticMeasure μ β) (1 * ∫ y, y ∂logisticMeasure μ β)`
over `μ : ℝ` and `β > 0` equals `1 / 2`. -/
theorem sInf_logistic_prob_one :
    sInf {p : ℝ | ∃ μ : ℝ, ∃ β > 0,
      p = cdf (logisticMeasure μ β) (1 * ∫ y, y ∂logisticMeasure μ β)} = 1 / 2 := by
  rw [sInf_logistic_prob_eq_sInf_logisticProbFn, sInf_logisticProbFn_one]

end Papers.arxiv_2308_07678
