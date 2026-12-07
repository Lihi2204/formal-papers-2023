module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Stochastic Resource Allocation via Dual Tail Waterfilling", arXiv:2312.01251 (v2),
   https://arxiv.org/abs/2312.01251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.ShortfallSensitivity
public import PaperLib.Probability.Decision.DisutilityRisk
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Problem Formulation for Risk-Aware Stochastic Resource Allocation

This module formalizes the core definitions, CV@R risk theory, and primal-dual formulation of
Section II of Gokberk Yaylali and Dionysios S. Kalogerias, *Stochastic Resource Allocation via
Dual Tail Waterfilling* (`arXiv:2312.01251v2`), together with the policy carriers needed by
Section III:

1. **Instantaneous link transmission rate** (`instRate`, `instRateVec`) for a parallel
   $N_U$-terminal point-to-point fading channel with noise variance $\sigma_i^2$, including
   concavity `concaveOn_instRate` and convex-combination integrability bounds.
2. **Conditional Value-at-Risk (CV@R)** in both the upper-tail cost variational form
   (`cvarCostAux`, `cvarCost`) and the lower-tail reward variational form (`cvarRewardAux`,
   `cvarReward`), bridged directly to `ProbabilityTheory.rockafellarUryasevObj`,
   `ProbabilityTheory.rvExpectedShortfall`, `ProbabilityTheory.rvTailCVaR`, and
   `ProbabilityTheory.IsCoherentRiskMeasure` across $\alpha \in (0, 1]$, including the
   $\alpha \to 0^+$ essential supremum limit (Eq. (4)) and reward monotonicity/limits.
3. **Joint risk-aware stochastic resource allocation primal and dual formulations**
   (`IsPrimalFeasibleCVaR`, `IsPrimalFeasibleExplicit`, `lagrangian`, `dualFunction`, `dualDomain`,
   `dualOptimalValue`, `separableDualObjective`) over a joint fading law `μH : Measure (Fin n → ℝ)`
   with exact $\ell_1$ average-power norm constraint
   $\|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1 \le P_0$, primal equivalence, pointwise weak
   duality, and separable decomposition.
4. **Core policy and Heaviside step carriers** (`IsHeavisideStep`, `waterfillingPower`,
   `quantileCapPower`, `optimalPolicyFormula`, `optimalPolicy`).

## Main declarations

* `Papers.«arxiv-2312.01251».instRate`, `Papers.«arxiv-2312.01251».instRateVec`,
  `Papers.«arxiv-2312.01251».concaveOn_instRate`: instantaneous rate $r_i(p_i, h_i)$ and
  concavity on $[0, \infty)$.
* `Papers.«arxiv-2312.01251».cvarCost`, `Papers.«arxiv-2312.01251».cvarReward`,
  `Papers.«arxiv-2312.01251».isCoherentRiskMeasure_l1CvarCost`,
  `Papers.«arxiv-2312.01251».tendsto_cvarCost_nhdsGT_zero`: upper-tail cost and lower-tail reward
  CV@R theory across $\alpha \in (0, 1]$ and $\alpha \to 0^+$ limits.
* `Papers.«arxiv-2312.01251».IsPrimalFeasibleCVaR`,
  `Papers.«arxiv-2312.01251».IsPrimalFeasibleExplicit`,
  `Papers.«arxiv-2312.01251».isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit`,
  `Papers.«arxiv-2312.01251».lagrangian`, `Papers.«arxiv-2312.01251».dualFunction`,
  `Papers.«arxiv-2312.01251».dualOptimalValue`,
  `Papers.«arxiv-2312.01251».lagrangian_eq_separable`: joint primal-dual formulation and algebraic
  separation.

## Source correspondence

* `\label{eqn:rate_function}` (`main.tex:83-86`):
  `instRate`, `instRateVec`, `instRate_nonneg`, `monotoneOn_instRate`, `strictMonoOn_instRate`,
  `concaveOn_instRate`.
* `\label{eqn:cvar_inf}` and Eq. (4) (`main.tex:107-117`):
  `cvarCostAux`, `cvarCost`, `cvarCost_eq_rvExpectedShortfall`, `cvarCost_eq_rvTailCVaR`,
  `isLeast_range_cvarCostAux`, `cvarCost_one_eq_integral`, `integral_le_cvarCost`,
  `antitoneOn_cvarCost`, `tendsto_cvarCost_nhdsGT_zero`, `isCoherentRiskMeasure_l1CvarCost`,
  `isConvexRiskMeasure_l1CvarCost`.
* `\label{eqn:cvar_sup}` (`main.tex:119-122`):
  `cvarRewardAux`, `cvarReward`, `cvarReward_eq_neg_cvarCost`, `isGreatest_range_cvarRewardAux`,
  `cvarReward_one_eq_integral`, `cvarReward_le_integral`, `monotoneOn_cvarReward`,
  `tendsto_cvarReward_nhdsGT_zero`.
* `\label{eqn:prob_formulation_cvar}` and `\label{eqn:prob_formulation_cvar_explicit}`
  (`main.tex:98-131`):
  `IsPrimalFeasibleCVaR`, `IsPrimalFeasibleExplicit`,
  `l1Norm_expectation_eq_sum_integral_of_nonneg`,
  `isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit`, `primalOptimalValueCVaR`,
  `primalOptimalValueExplicit`, `primalOptimalValueCVaR_eq_primalOptimalValueExplicit`.
* `\label{eqn:dual_prob_formulation}` and `\label{eqn:dual_prob_explicit}`
  (`main.tex:139-168`):
  `lagrangian`, `dualFunction`, `dualDomain`, `dualOptimalValue`, `primal_le_lagrangian`,
  `policySubproblemObj`, `lagrangian_eq_separable`, `separableDualObjective`
  (interchangeability is proved in `Interchangeability.lean`; convexity and Slater strong duality
  are proved in `Duality.lean`).

## Formalization notes

None in Section II.
-/

@[expose] public section

namespace Papers.arxiv_2312_01251

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Pointwise

/-! ### 1. Instantaneous link transmission rate -/

/-- Instantaneous transmission rate $r(p, h) = \log(1 + p h^2 / \sigma^2)$ of a point-to-point link
with noise parameter $\sigma$, fading realization $h$, and allocated power $p$. -/
noncomputable def instRate (σ h p : ℝ) : ℝ :=
  Real.log (1 + p * h ^ 2 / σ ^ 2)

lemma instRate_def (σ h p : ℝ) :
    instRate σ h p = Real.log (1 + p * h ^ 2 / σ ^ 2) := rfl

@[simp, grind =]
lemma instRate_apply (σ h p : ℝ) :
    instRate σ h p = Real.log (1 + p * h ^ 2 / σ ^ 2) := rfl

/-- Vector of instantaneous transmission rates across $n$ parallel links. -/
noncomputable def instRateVec {n : ℕ} (σ h p : Fin n → ℝ) (i : Fin n) : ℝ :=
  instRate (σ i) (h i) (p i)

lemma instRateVec_def {n : ℕ} (σ h p : Fin n → ℝ) :
    instRateVec σ h p = fun i ↦ instRate (σ i) (h i) (p i) := rfl

@[simp, grind =]
lemma instRateVec_apply {n : ℕ} (σ h p : Fin n → ℝ) (i : Fin n) :
    instRateVec σ h p i = instRate (σ i) (h i) (p i) := rfl

lemma instRate_zero_power (σ h : ℝ) : instRate σ h 0 = 0 := by
  simp [instRate]

lemma instRate_zero_fading (σ p : ℝ) : instRate σ 0 p = 0 := by
  simp [instRate]

/-- For nonnegative power $p \ge 0$, the instantaneous transmission rate is nonnegative. -/
theorem instRate_nonneg (σ h : ℝ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ instRate σ h p := by
  rw [instRate_apply]
  apply Real.log_nonneg
  have hdiv : 0 ≤ p * h ^ 2 / σ ^ 2 := div_nonneg (mul_nonneg hp (sq_nonneg h)) (sq_nonneg σ)
  linarith

/-- The instantaneous rate $p \mapsto r(p, h)$ is monotone on $[0, \infty)$. -/
theorem monotoneOn_instRate (σ h : ℝ) : MonotoneOn (instRate σ h) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ _ hp
  rw [instRate_apply, instRate_apply]
  have h1 : 0 < 1 + p₁ * h ^ 2 / σ ^ 2 := by
    have : 0 ≤ p₁ * h ^ 2 / σ ^ 2 := div_nonneg (mul_nonneg hp₁ (sq_nonneg h)) (sq_nonneg σ)
    linarith
  apply Real.log_le_log h1
  have hmul : p₁ * h ^ 2 ≤ p₂ * h ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg h)
  have hdiv : p₁ * h ^ 2 / σ ^ 2 ≤ p₂ * h ^ 2 / σ ^ 2 :=
    div_le_div_of_nonneg_right hmul (sq_nonneg σ)
  linarith

/-- When $\sigma \ne 0$ and $h \ne 0$, the instantaneous rate $p \mapsto r(p, h)$ is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_instRate {σ h : ℝ} (hσ : σ ≠ 0) (hh : h ≠ 0) :
    StrictMonoOn (instRate σ h) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ _ hp
  rw [instRate_apply, instRate_apply]
  have h1 : 0 < 1 + p₁ * h ^ 2 / σ ^ 2 := by
    have : 0 ≤ p₁ * h ^ 2 / σ ^ 2 := div_nonneg (mul_nonneg hp₁ (sq_nonneg h)) (sq_nonneg σ)
    linarith
  apply Real.log_lt_log h1
  have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hdiv : p₁ * h ^ 2 / σ ^ 2 < p₂ * h ^ 2 / σ ^ 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hp hsq_h) hsq_σ
  linarith

/-- The instantaneous transmission rate $p \mapsto r(p, h)$ is concave on $[0, \infty)$. -/
theorem concaveOn_instRate (σ h : ℝ) : ConcaveOn ℝ (Set.Ici 0) (instRate σ h) := by
  refine ⟨convex_Ici 0, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have h1 : 0 < 1 + p₁ * h ^ 2 / σ ^ 2 := by
    have : 0 ≤ p₁ * h ^ 2 / σ ^ 2 := div_nonneg (mul_nonneg hp₁ (sq_nonneg h)) (sq_nonneg σ)
    linarith
  have h2 : 0 < 1 + p₂ * h ^ 2 / σ ^ 2 := by
    have : 0 ≤ p₂ * h ^ 2 / σ ^ 2 := div_nonneg (mul_nonneg hp₂ (sq_nonneg h)) (sq_nonneg σ)
    linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb h1.le h2.le hab
  have harith : a * (1 + p₁ * h ^ 2 / σ ^ 2) + b * (1 + p₂ * h ^ 2 / σ ^ 2) =
      1 + (a * p₁ + b * p₂) * h ^ 2 / σ ^ 2 := by
    calc a * (1 + p₁ * h ^ 2 / σ ^ 2) + b * (1 + p₂ * h ^ 2 / σ ^ 2)
        = (a + b) + (a * p₁ + b * p₂) * h ^ 2 / σ ^ 2 := by ring
      _ = 1 + (a * p₁ + b * p₂) * h ^ 2 / σ ^ 2 := by rw [hab]
  rw [harith] at hgm
  have hpow_pos : 0 < (1 + p₁ * h ^ 2 / σ ^ 2) ^ a * (1 + p₂ * h ^ 2 / σ ^ 2) ^ b :=
    mul_pos (Real.rpow_pos_of_pos h1 a) (Real.rpow_pos_of_pos h2 b)
  have hlog := Real.log_le_log hpow_pos hgm
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 a).ne' (Real.rpow_pos_of_pos h2 b).ne',
    Real.log_rpow h1, Real.log_rpow h2] at hlog
  simpa only [smul_eq_mul, instRate_apply] using hlog

/-- Subadditive upper bound for convex combinations of instantaneous rates:
for $p_1, p_2 \ge 0$ and $a, b \ge 0$ with $a + b = 1$,
$r(a p_1 + b p_2, h) \le r(p_1, h) + r(p_2, h)$. -/
theorem instRate_convex_comb_le_add (σ h : ℝ) {p₁ p₂ a b : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    instRate σ h (a * p₁ + b * p₂) ≤ instRate σ h p₁ + instRate σ h p₂ := by
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hle : a * p₁ + b * p₂ ≤ p₁ + p₂ :=
    add_le_add (mul_le_of_le_one_left hp₁ ha1) (mul_le_of_le_one_left hp₂ hb1)
  have hrate1 : instRate σ h (a * p₁ + b * p₂) ≤ instRate σ h (p₁ + p₂) :=
    monotoneOn_instRate σ h (add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂))
      (add_nonneg hp₁ hp₂) hle
  have h1 : 0 < 1 + p₁ * h ^ 2 / σ ^ 2 := by
    have : 0 ≤ p₁ * h ^ 2 / σ ^ 2 := div_nonneg (mul_nonneg hp₁ (sq_nonneg h)) (sq_nonneg σ)
    linarith
  have h2 : 0 < 1 + p₂ * h ^ 2 / σ ^ 2 := by
    have : 0 ≤ p₂ * h ^ 2 / σ ^ 2 := div_nonneg (mul_nonneg hp₂ (sq_nonneg h)) (sq_nonneg σ)
    linarith
  have hsum_pos : 0 < 1 + (p₁ + p₂) * h ^ 2 / σ ^ 2 := by
    have : 0 ≤ (p₁ + p₂) * h ^ 2 / σ ^ 2 :=
      div_nonneg (mul_nonneg (add_nonneg hp₁ hp₂) (sq_nonneg h)) (sq_nonneg σ)
    linarith
  have hprod_ge : 1 + (p₁ + p₂) * h ^ 2 / σ ^ 2 ≤
      (1 + p₁ * h ^ 2 / σ ^ 2) * (1 + p₂ * h ^ 2 / σ ^ 2) := by
    have hnonneg : 0 ≤ (p₁ * h ^ 2 / σ ^ 2) * (p₂ * h ^ 2 / σ ^ 2) :=
      mul_nonneg (div_nonneg (mul_nonneg hp₁ (sq_nonneg h)) (sq_nonneg σ))
        (div_nonneg (mul_nonneg hp₂ (sq_nonneg h)) (sq_nonneg σ))
    linarith [show (1 + p₁ * h ^ 2 / σ ^ 2) * (1 + p₂ * h ^ 2 / σ ^ 2) =
      1 + (p₁ + p₂) * h ^ 2 / σ ^ 2 + (p₁ * h ^ 2 / σ ^ 2) * (p₂ * h ^ 2 / σ ^ 2) by ring]
  have hrate2 : instRate σ h (p₁ + p₂) ≤ instRate σ h p₁ + instRate σ h p₂ := by
    rw [instRate_apply, instRate_apply, instRate_apply, ← Real.log_mul h1.ne' h2.ne']
    exact Real.log_le_log hsum_pos hprod_ge
  exact hrate1.trans hrate2

/-- Exact inversion of the instantaneous rate at power $p = \sigma^2 (e^u - 1) / h^2$. -/
theorem instRate_of_exp_sub_one {σ h : ℝ} (hσ : σ ≠ 0) (hh : h ≠ 0) (u : ℝ) :
    instRate σ h (σ ^ 2 * (Real.exp u - 1) / h ^ 2) = u := by
  have hsq_h : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hsq_σ : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [instRate_apply]
  have hcancel : 1 + (σ ^ 2 * (Real.exp u - 1) / h ^ 2) * h ^ 2 / σ ^ 2 = Real.exp u := by
    field_simp
    ring
  rw [hcancel, Real.log_exp]

/-- For measurable fading $h$ and policy $p$, the composition
$\omega \mapsto r(p(\omega), h(\omega))$ is measurable. -/
theorem measurable_instRate_comp {Ω : Type*} [MeasurableSpace Ω] (σ : ℝ)
    {h p : Ω → ℝ} (hh : Measurable h) (hp : Measurable p) :
    Measurable fun ω ↦ instRate σ (h ω) (p ω) := by
  unfold instRate
  fun_prop

/-! ### 2. Conditional Value-at-Risk (CV@R): Upper-Tail Cost and Lower-Tail Reward -/

section CVaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Auxiliary Rockafellar–Uryasev upper-tail cost objective
$t + \frac{1}{\alpha} \mathbb{E}[(z - t)_+]$ at tail probability level $\alpha$. -/
noncomputable def cvarCostAux (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) : ℝ :=
  t + α⁻¹ * ∫ ω, max (z ω - t) 0 ∂P

lemma cvarCostAux_def (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvarCostAux P α z = fun t ↦ t + α⁻¹ * ∫ ω, max (z ω - t) 0 ∂P := rfl

@[simp, grind =]
lemma cvarCostAux_apply (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    cvarCostAux P α z t = t + α⁻¹ * ∫ ω, max (z ω - t) 0 ∂P := rfl

/-- Bridge connecting `cvarCostAux P α z t` to `ProbabilityTheory.rockafellarUryasevObj` at
quantile parameter $\beta = 1 - \alpha$. -/
theorem cvarCostAux_eq_rockafellarUryasevObj {P : Measure Ω} {z : Ω → ℝ}
    (hz : AEMeasurable z P) (α t : ℝ) :
    cvarCostAux P α z t = ProbabilityTheory.rockafellarUryasevObj (P.map z) (1 - α) t := by
  rw [cvarCostAux_apply, ProbabilityTheory.rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hz (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Upper-tail Conditional Value-at-Risk
$\mathrm{CV@R}^\alpha[z] = \inf_{t \in \mathbb{R}} (t + \frac{1}{\alpha} \mathbb{E}[(z - t)_+])$. -/
noncomputable def cvarCost (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) : ℝ :=
  sInf (Set.range (cvarCostAux P α z))

lemma cvarCost_def (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvarCost P α z = sInf (Set.range (cvarCostAux P α z)) := rfl

@[simp, grind =]
lemma cvarCost_apply (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvarCost P α z = sInf (Set.range (cvarCostAux P α z)) := rfl

private lemma isProbabilityMeasure_map_of_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → ℝ} (hz : Integrable z P) : IsProbabilityMeasure (P.map z) :=
  (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr ‹_›

private lemma integrable_id_map_of_integrable {P : Measure Ω} {z : Ω → ℝ}
    (hz : Integrable z P) : Integrable id (P.map z) :=
  (integrable_map_measure aestronglyMeasurable_id hz.aemeasurable).mpr hz

private lemma integrable_max_const_sub_zero {P : Measure Ω} [IsFiniteMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) (t : ℝ) : Integrable (fun ω ↦ max (t - z ω) 0) P :=
  ((integrable_const t).sub hz).sup (integrable_zero Ω ℝ P)

/-- For $\alpha \in (0, 1)$, `cvarCost P α z` is the least element of
`Set.range (cvarCostAux P α z)`, attained at `ProbabilityTheory.rvValueAtRisk P (1 - α) z`. -/
theorem isLeast_range_cvarCostAux {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast (Set.range (cvarCostAux P α z))
      (ProbabilityTheory.rvExpectedShortfall P (1 - α) z) := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let _ := isProbabilityMeasure_map_of_integrable hz
  have hid : Integrable id (P.map z) := integrable_id_map_of_integrable hz
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1α
  have hrange : Set.range (cvarCostAux P α z) =
      Set.range (ProbabilityTheory.rockafellarUryasevObj (P.map z) (1 - α)) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, (cvarCostAux_eq_rockafellarUryasevObj hz.aemeasurable α t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, cvarCostAux_eq_rockafellarUryasevObj hz.aemeasurable α t⟩
  rw [hrange]
  simpa [ProbabilityTheory.rvExpectedShortfall_apply] using hleast

/-- For $\alpha \in (0, 1)$, `cvarCost P α z` coincides with canonical Expected Shortfall
`ProbabilityTheory.rvExpectedShortfall P (1 - α) z`. -/
theorem cvarCost_eq_rvExpectedShortfall_of_mem_Ioo {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → ℝ} (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    cvarCost P α z = ProbabilityTheory.rvExpectedShortfall P (1 - α) z :=
  (isLeast_range_cvarCostAux hz hα).csInf_eq

/-- Attainment of `cvarCost P α z` at the Value-at-Risk threshold
`ProbabilityTheory.rvValueAtRisk P (1 - α) z` for $\alpha \in (0, 1)$. -/
theorem cvarCostAux_rvValueAtRisk {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    cvarCostAux P α z (ProbabilityTheory.rvValueAtRisk P (1 - α) z) = cvarCost P α z := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let _ := isProbabilityMeasure_map_of_integrable hz
  have hid : Integrable id (P.map z) := integrable_id_map_of_integrable hz
  rw [cvarCostAux_eq_rockafellarUryasevObj hz.aemeasurable,
    ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid h1α,
    cvarCost_eq_rvExpectedShortfall_of_mem_Ioo hz hα,
    ProbabilityTheory.rvExpectedShortfall_apply]

/-- At confidence level $\alpha = 1$, the auxiliary objective satisfies
$\mathrm{cvarCostAux}(P, 1, z, t) = \mathbb{E}[z] + \mathbb{E}[(t - z)_+]$. -/
theorem cvarCostAux_one_eq_integral_add {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) (t : ℝ) :
    cvarCostAux P 1 z t = (∫ ω, z ω ∂P) + ∫ ω, max (t - z ω) 0 ∂P := by
  rw [cvarCostAux_apply, inv_one, one_mul]
  have hpt : ∀ ω, z ω - t + max (t - z ω) 0 = max (z ω - t) 0 := fun ω ↦ by
    by_cases h : t ≤ z ω
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), add_zero]
    · push Not at h
      rw [max_eq_left (sub_pos.mpr h).le, max_eq_right (sub_neg.mpr h).le]
      ring
  have hint_sub : Integrable (fun ω ↦ z ω - t) P := hz.sub (integrable_const t)
  have hint_max : Integrable (fun ω ↦ max (t - z ω) 0) P := integrable_max_const_sub_zero hz t
  have hsum : ∫ ω, max (z ω - t) 0 ∂P =
      (∫ ω, (z ω - t) ∂P) + ∫ ω, max (t - z ω) 0 ∂P := by
    rw [← integral_add hint_sub hint_max]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (hpt ω).symm)
  have hconst : ∫ ω, (z ω - t) ∂P = (∫ ω, z ω ∂P) - t := by
    rw [integral_sub hz (integrable_const t), integral_const, probReal_univ, one_smul]
  linarith

/-- At $\alpha = 1$, $\mathrm{CV@R}^1[z] = \mathbb{E}[z]$. -/
theorem cvarCost_one_eq_integral {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) :
    cvarCost P 1 z = ∫ ω, z ω ∂P := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    set ε := cvarCost P 1 z - ∫ ω, z ω ∂P
    have hε : 0 < ε := sub_pos.mpr hlt
    have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, max (-(n : ℝ) - z ω) 0 ∂P) atTop
        (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ ‖z ω‖)
        (fun n ↦ (integrable_max_const_sub_zero hz (-(n : ℝ))).aestronglyMeasurable) hz.norm
        (fun n ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          refine max_le ?_ (norm_nonneg _)
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h1 : -z ω ≤ |z ω| := neg_le_abs (z ω)
          rw [Real.norm_eq_abs]
          linarith)
        (ae_of_all _ fun ω ↦ by
          rw [tendsto_atTop_nhds]
          intro U hU _
          refine ⟨Nat.floor (max (-z ω) 0) + 1, fun n hn ↦ ?_⟩
          have hle : -(n : ℝ) - z ω ≤ 0 := by
            have h1 : max (-z ω) 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_floor_lt hn
            have h2 : -z ω ≤ max (-z ω) 0 := le_max_left _ _
            linarith
          simpa [max_eq_right hle] using hU)
    rw [integral_zero] at hlim
    rcases Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε) with ⟨n, hn⟩
    have hn' := hn n le_rfl
    have hle : cvarCost P 1 z ≤ cvarCostAux P 1 z (-(n : ℝ)) := by
      rw [cvarCost_apply]
      apply csInf_le
      · refine ⟨∫ ω, z ω ∂P, ?_⟩
        rintro _ ⟨t, rfl⟩
        rw [cvarCostAux_one_eq_integral_add hz t]
        have : 0 ≤ ∫ ω, max (t - z ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
        linarith
      · exact ⟨-(n : ℝ), rfl⟩
    rw [cvarCostAux_one_eq_integral_add hz (-(n : ℝ))] at hle
    linarith
  · rw [cvarCost_apply]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    rw [cvarCostAux_one_eq_integral_add hz t]
    have : 0 ≤ ∫ ω, max (t - z ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
    linarith

/-- For every $\alpha \in (0, 1]$, `cvarCost P α z` coincides with canonical Expected Shortfall
`ProbabilityTheory.rvExpectedShortfall P (1 - α) z`. -/
theorem cvarCost_eq_rvExpectedShortfall {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    cvarCost P α z = ProbabilityTheory.rvExpectedShortfall P (1 - α) z := by
  rcases hα.2.eq_or_lt with rfl | hlt
  · let _ := isProbabilityMeasure_map_of_integrable hz
    rw [cvarCost_one_eq_integral hz, sub_self, ProbabilityTheory.rvExpectedShortfall_apply,
      ProbabilityTheory.expectedShortfall_zero]
    exact (integral_map hz.aemeasurable aestronglyMeasurable_id).symm
  · exact cvarCost_eq_rvExpectedShortfall_of_mem_Ioo hz ⟨hα.1, hlt⟩

/-- Bridge identifying `cvarCost P α z` with `ProbabilityTheory.rvTailCVaR P α z` for
$\alpha \in (0, 1]$. -/
theorem cvarCost_eq_rvTailCVaR {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    cvarCost P α z = ProbabilityTheory.rvTailCVaR P α z := by
  rw [cvarCost_eq_rvExpectedShortfall hz hα, ProbabilityTheory.rvTailCVaR_apply,
    ProbabilityTheory.tailCVaR_apply, ProbabilityTheory.rvExpectedShortfall_apply]

/-- For every $\alpha \in (0, 1]$ and $t \in \mathbb{R}$,
$\mathrm{CV@R}^\alpha[z] \le t + \frac{1}{\alpha} \mathbb{E}[(z - t)_+]$. -/
theorem cvarCost_le_cvarCostAux {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ) :
    cvarCost P α z ≤ cvarCostAux P α z t := by
  rcases hα.2.eq_or_lt with rfl | hlt
  · rw [cvarCost_one_eq_integral hz, cvarCostAux_one_eq_integral_add hz t]
    have : 0 ≤ ∫ ω, max (t - z ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
    linarith
  · rw [cvarCost_eq_rvExpectedShortfall_of_mem_Ioo hz ⟨hα.1, hlt⟩]
    exact (isLeast_range_cvarCostAux hz ⟨hα.1, hlt⟩).2 ⟨t, rfl⟩

/-- Expectation lower bound $\mathrm{CV@R}^1[z] = \mathbb{E}[z] \le \mathrm{CV@R}^\alpha[z]$ for all
$\alpha \in (0, 1]$. -/
theorem integral_le_cvarCost {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∫ ω, z ω ∂P) ≤ cvarCost P α z := by
  let _ := isProbabilityMeasure_map_of_integrable hz
  have hid : Integrable id (P.map z) := integrable_id_map_of_integrable hz
  have h1α : 1 - α ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [cvarCost_eq_rvExpectedShortfall hz hα, ProbabilityTheory.rvExpectedShortfall_apply]
  have hint : (∫ ω, z ω ∂P) = ∫ x, x ∂(P.map z) :=
    (integral_map hz.aemeasurable aestronglyMeasurable_id).symm
  rw [hint]
  exact ProbabilityTheory.integral_le_expectedShortfall hid h1α

/-- Monotonicity of $\mathrm{CV@R}^\alpha[z]$ with respect to $\alpha \in (0, 1]$: smaller tail
probabilities $\alpha$ yield larger or equal risk values. -/
theorem antitoneOn_cvarCost {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) :
    AntitoneOn (fun α ↦ cvarCost P α z) (Set.Ioc (0 : ℝ) 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  dsimp only
  let _ := isProbabilityMeasure_map_of_integrable hz
  have hid : Integrable id (P.map z) := integrable_id_map_of_integrable hz
  rw [cvarCost_eq_rvExpectedShortfall hz hα₁, cvarCost_eq_rvExpectedShortfall hz hα₂,
    ProbabilityTheory.rvExpectedShortfall_apply, ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.monotoneOn_expectedShortfall hid
    ⟨sub_nonneg.mpr hα₂.2, sub_lt_self 1 hα₂.1⟩
    ⟨sub_nonneg.mpr hα₁.2, sub_lt_self 1 hα₁.1⟩
    (sub_le_sub_left hle 1)

/-- Whenever $z$ is essentially bounded above, $\mathrm{CV@R}^\alpha[z] \le \mathrm{ess\,sup}\,z$
for every $\alpha \in (0, 1]$. -/
theorem cvarCost_le_essSup {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) (hbdd : ∃ M : ℝ, ∀ᵐ ω ∂P, z ω ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    cvarCost P α z ≤ essSup z P := by
  have hae : ∀ᵐ ω ∂P, z ω ≤ essSup z P := ae_le_essSup hbdd
  have hzero : (fun ω ↦ max (z ω - essSup z P) 0) =ᵐ[P] fun _ ↦ 0 :=
    hae.mono fun ω hω ↦ max_eq_right (sub_nonpos.mpr hω)
  calc cvarCost P α z
      ≤ cvarCostAux P α z (essSup z P) := cvarCost_le_cvarCostAux hz hα (essSup z P)
    _ = essSup z P + α⁻¹ * ∫ ω, (0 : ℝ) ∂P := by
          rw [cvarCostAux_apply, integral_congr_ae hzero]
    _ = essSup z P := by simp

/-- **Eq. (4) lower-endpoint limit**: for any integrable random variable $z$ that is essentially
bounded above, $\lim_{\alpha \to 0^+} \mathrm{CV@R}^\alpha[z] = \mathrm{ess\,sup}\,z$. -/
theorem tendsto_cvarCost_nhdsGT_zero {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) (hbdd : ∃ M : ℝ, ∀ᵐ ω ∂P, z ω ≤ M) :
    Tendsto (fun α ↦ cvarCost P α z) (𝓝[>] (0 : ℝ)) (𝓝 (essSup z P)) := by
  let _ := isProbabilityMeasure_map_of_integrable hz
  have hid : Integrable id (P.map z) := integrable_id_map_of_integrable hz
  have hae : ∀ᵐ ω ∂P, z ω ≤ essSup z P := ae_le_essSup hbdd
  have hmap_le : ∀ᵐ x ∂(P.map z), x ≤ essSup z P :=
    (ae_map_iff hz.aemeasurable measurableSet_Iic).mpr hae
  have hcdf_lt : ∀ x < essSup z P, cdf (P.map z) x < 1 := by
    intro x hx
    by_contra hnot
    rw [not_lt] at hnot
    have hcdf_eq : cdf (P.map z) x = 1 := le_antisymm (cdf_le_one (P.map z) x) hnot
    have hreal : (P.map z).real (Set.Ioi x) = 0 := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_eq, sub_self]
    have hnull : (P.map z) (Set.Ioi x) = 0 :=
      (MeasureTheory.measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
    rw [Measure.map_apply_of_aemeasurable hz.aemeasurable measurableSet_Ioi] at hnull
    have hae_x : ∀ᵐ ω ∂P, z ω ≤ x := by
      rw [ae_iff]
      simpa only [not_le, Set.preimage, Set.mem_Ioi] using hnull
    have hcob : IsCoboundedUnder (· ≤ ·) (ae P) z := ⟨∫ ω, z ω ∂P, fun a ha ↦ by
      have hle_int := integral_mono_ae hz (integrable_const a) (Filter.eventually_map.mp ha)
      simpa using hle_int⟩
    have hess : essSup z P ≤ x := essSup_le_of_ae_le x hae_x hcob
    exact hx.not_ge hess
  have hlim_es : Tendsto (ProbabilityTheory.expectedShortfall (P.map z)) (𝓝[<] (1 : ℝ))
      (𝓝 (essSup z P)) :=
    ProbabilityTheory.tendsto_expectedShortfall_nhdsLT_one_of_ae_le_of_cdf_lt_one
      hid hmap_le hcdf_lt
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ sub_lt_self 1 hα⟩
    have hcont : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero, id_eq] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    exact hcont.mono_left nhdsWithin_le_nhds
  refine (hlim_es.comp hsub).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  dsimp only [Function.comp_apply]
  rw [cvarCost_eq_rvExpectedShortfall hz ⟨hα.1, hα.2.le⟩,
    ProbabilityTheory.rvExpectedShortfall_apply]

/-- Bundled $L^1(P)$ upper-tail $\mathrm{CV@R}^\alpha$ functional. -/
noncomputable def l1CvarCost (P : Measure Ω) (α : ℝ) (f : Lp ℝ 1 P) : ℝ :=
  ProbabilityTheory.l1ExpectedShortfall P (1 - α) f

lemma l1CvarCost_def (P : Measure Ω) (α : ℝ) :
    l1CvarCost P α = ProbabilityTheory.l1ExpectedShortfall P (1 - α) := rfl

@[simp, grind =]
lemma l1CvarCost_apply (P : Measure Ω) (α : ℝ) (f : Lp ℝ 1 P) :
    l1CvarCost P α f = ProbabilityTheory.l1ExpectedShortfall P (1 - α) f := rfl

private lemma l1CvarCost_one_eq_integral {P : Measure Ω} [IsProbabilityMeasure P]
    (f : Lp ℝ 1 P) : l1CvarCost P 1 f = ∫ ω, f ω ∂P := by
  have hf := L1.integrable_coeFn f
  let _ := isProbabilityMeasure_map_of_integrable hf
  rw [l1CvarCost_apply, ProbabilityTheory.l1ExpectedShortfall_apply, sub_self,
    ProbabilityTheory.rvExpectedShortfall_apply, ProbabilityTheory.expectedShortfall_zero]
  exact integral_map hf.aemeasurable aestronglyMeasurable_id

/-- Upper-tail $\mathrm{CV@R}^\alpha$ on $L^1(P)$ is a coherent risk measure for all
$\alpha \in (0, 1]$. -/
theorem isCoherentRiskMeasure_l1CvarCost {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1CvarCost P α) := by
  rcases hα.2.eq_or_lt with rfl | hlt
  · rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
    refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c _ f ↦ ?_, fun f g ↦ ?_⟩
    · rw [l1CvarCost_one_eq_integral, l1CvarCost_one_eq_integral]
      exact integral_mono_ae (L1.integrable_coeFn f) (L1.integrable_coeFn g)
        ((Lp.coeFn_le f g).mpr hfg)
    · have hae : ((f + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ f ω + c := by
        filter_upwards [Lp.coeFn_add f (c • Lp.const 1 P (1 : ℝ)),
          Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)), Lp.coeFn_const 1 P (1 : ℝ)]
          with ω hadd hsmul hconst
        simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
          smul_eq_mul, mul_one]
      rw [l1CvarCost_one_eq_integral, l1CvarCost_one_eq_integral, integral_congr_ae hae,
        integral_add (L1.integrable_coeFn f) (integrable_const c), integral_const,
        probReal_univ, one_smul]
    · rw [l1CvarCost_one_eq_integral, l1CvarCost_one_eq_integral,
        integral_congr_ae (Lp.coeFn_smul c f)]
      simp_rw [Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul c (fun ω ↦ f ω)
    · rw [l1CvarCost_one_eq_integral, l1CvarCost_one_eq_integral, l1CvarCost_one_eq_integral,
        integral_congr_ae (Lp.coeFn_add f g)]
      simp_rw [Pi.add_apply]
      exact le_of_eq (integral_add (L1.integrable_coeFn f) (L1.integrable_coeFn g))
  · exact ProbabilityTheory.isCoherentRiskMeasure_l1ExpectedShortfall
      ⟨sub_pos.mpr hlt, sub_lt_self 1 hα.1⟩

/-- Upper-tail $\mathrm{CV@R}^\alpha$ on $L^1(P)$ is a convex risk measure for all
$\alpha \in (0, 1]$. -/
theorem isConvexRiskMeasure_l1CvarCost {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ProbabilityTheory.IsConvexRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1CvarCost P α) :=
  (isCoherentRiskMeasure_l1CvarCost hα).isConvexRiskMeasure

/-- Auxiliary lower-tail reward CV@R objective
$t - \frac{1}{\alpha} \mathbb{E}[(t - z)_+]$ at tail probability level $\alpha$. -/
noncomputable def cvarRewardAux (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) : ℝ :=
  t - α⁻¹ * ∫ ω, max (t - z ω) 0 ∂P

lemma cvarRewardAux_def (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvarRewardAux P α z = fun t ↦ t - α⁻¹ * ∫ ω, max (t - z ω) 0 ∂P := rfl

@[simp, grind =]
lemma cvarRewardAux_apply (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    cvarRewardAux P α z t = t - α⁻¹ * ∫ ω, max (t - z ω) 0 ∂P := rfl

/-- Lower-tail reward Conditional Value-at-Risk
$\sup_{t \in \mathbb{R}} (t - \frac{1}{\alpha} \mathbb{E}[(t - z)_+])$. -/
noncomputable def cvarReward (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) : ℝ :=
  sSup (Set.range (cvarRewardAux P α z))

lemma cvarReward_def (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvarReward P α z = sSup (Set.range (cvarRewardAux P α z)) := rfl

@[simp, grind =]
lemma cvarReward_apply (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvarReward P α z = sSup (Set.range (cvarRewardAux P α z)) := rfl

/-- Exact duality between the lower-tail reward auxiliary objective at threshold $t$ and the
upper-tail cost auxiliary objective of $-z$ at threshold $-t$. -/
theorem cvarRewardAux_eq_neg_cvarCostAux (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    cvarRewardAux P α z t = -cvarCostAux P α (fun ω ↦ -z ω) (-t) := by
  rw [cvarRewardAux_apply, cvarCostAux_apply]
  have hcongr : (fun ω ↦ max (-z ω - -t) 0) = fun ω ↦ max (t - z ω) 0 := by
    ext ω
    congr 1
    ring
  rw [hcongr]
  ring

/-- **Lower-tail reward CV@R variational identity**:
$\sup_{t \in \mathbb{R}} (t - \frac{1}{\alpha} \mathbb{E}[(t - z)_+]) =
-\mathrm{CV@R}^\alpha[-z]$. -/
theorem cvarReward_eq_neg_cvarCost (P : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvarReward P α z = -cvarCost P α (fun ω ↦ -z ω) := by
  rw [cvarReward_apply, cvarCost_apply]
  have hset : Set.range (cvarCostAux P α (fun ω ↦ -z ω)) =
      -Set.range (cvarRewardAux P α z) := by
    ext y
    simp only [Set.mem_range, Set.mem_neg]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨-t, by rw [cvarRewardAux_eq_neg_cvarCostAux, neg_neg]⟩
    · rintro ⟨t, hy⟩; refine ⟨-t, ?_⟩; rw [cvarRewardAux_eq_neg_cvarCostAux] at hy; linarith
  rw [hset, Real.sInf_neg, neg_neg]

/-- For $\alpha \in (0, 1)$, `cvarReward P α z` is the greatest element of
`Set.range (cvarRewardAux P α z)`, attained at
$- \mathrm{VaR}_{1 - \alpha}(-z)$. -/
theorem isGreatest_range_cvarRewardAux {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsGreatest (Set.range (cvarRewardAux P α z)) (cvarReward P α z) := by
  have hneg : Integrable (fun ω ↦ -z ω) P := hz.neg
  have hleast := isLeast_range_cvarCostAux hneg hα
  rw [cvarReward_eq_neg_cvarCost, cvarCost_eq_rvExpectedShortfall_of_mem_Ioo hneg hα]
  refine ⟨?_, ?_⟩
  · rcases hleast.1 with ⟨t, ht⟩
    exact ⟨-t, by rw [cvarRewardAux_eq_neg_cvarCostAux, neg_neg, ht]⟩
  · rintro _ ⟨t, rfl⟩
    rw [cvarRewardAux_eq_neg_cvarCostAux, neg_le_neg_iff]
    exact hleast.2 ⟨-t, rfl⟩

/-- Upper bound $t - \frac{1}{\alpha} \mathbb{E}[(t - z)_+] \le \mathrm{cvarReward}(P, \alpha, z)$
for all $\alpha \in (0, 1]$ and $t \in \mathbb{R}$. -/
theorem cvarRewardAux_le_cvarReward {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ) :
    cvarRewardAux P α z t ≤ cvarReward P α z := by
  rw [cvarRewardAux_eq_neg_cvarCostAux, cvarReward_eq_neg_cvarCost, neg_le_neg_iff]
  exact cvarCost_le_cvarCostAux hz.neg hα (-t)

/-- At $\alpha = 1$, lower-tail reward CV@R recovers the expectation $\mathbb{E}[z]$. -/
theorem cvarReward_one_eq_integral {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) :
    cvarReward P 1 z = ∫ ω, z ω ∂P := by
  have hneg : Integrable (fun ω ↦ -z ω) P := hz.neg
  rw [cvarReward_eq_neg_cvarCost, cvarCost_one_eq_integral hneg, integral_neg, neg_neg]

/-- For every $\alpha \in (0, 1]$, lower-tail reward CV@R never exceeds the expectation
$\mathbb{E}[z]$. -/
theorem cvarReward_le_integral {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    cvarReward P α z ≤ ∫ ω, z ω ∂P := by
  have hneg : Integrable (fun ω ↦ -z ω) P := hz.neg
  rw [cvarReward_eq_neg_cvarCost, ← cvarReward_one_eq_integral hz, cvarReward_eq_neg_cvarCost,
    cvarCost_one_eq_integral hneg, neg_le_neg_iff]
  exact integral_le_cvarCost hneg hα

/-- Lower-tail reward CV@R is monotone in $\alpha \in (0, 1]$. -/
theorem monotoneOn_cvarReward {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) :
    MonotoneOn (fun α ↦ cvarReward P α z) (Set.Ioc (0 : ℝ) 1) := by
  have hneg : Integrable (fun ω ↦ -z ω) P := hz.neg
  intro α₁ hα₁ α₂ hα₂ hle
  dsimp only
  rw [cvarReward_eq_neg_cvarCost, cvarReward_eq_neg_cvarCost, neg_le_neg_iff]
  exact antitoneOn_cvarCost hneg hα₁ hα₂ hle

/-- As $\alpha \to 0^+$, the lower-tail reward CV@R converges to $-\mathrm{ess\,sup}(-z)$, i.e.,
the essential infimum of $z$. -/
theorem tendsto_cvarReward_nhdsGT_zero {P : Measure Ω} [IsProbabilityMeasure P] {z : Ω → ℝ}
    (hz : Integrable z P) (hbdd : ∃ m : ℝ, ∀ᵐ ω ∂P, m ≤ z ω) :
    Tendsto (fun α ↦ cvarReward P α z) (𝓝[>] (0 : ℝ)) (𝓝 (-essSup (fun ω ↦ -z ω) P)) := by
  have hneg : Integrable (fun ω ↦ -z ω) P := hz.neg
  have hneg_bdd : ∃ M : ℝ, ∀ᵐ ω ∂P, -z ω ≤ M :=
    let ⟨m, hm⟩ := hbdd; ⟨-m, hm.mono fun _ hω ↦ neg_le_neg hω⟩
  simpa only [cvarReward_eq_neg_cvarCost] using (tendsto_cvarCost_nhdsGT_zero hneg hneg_bdd).neg

end CVaR

/-! ### 3. Primal and Dual Formulations of Risk-Aware Stochastic Resource Allocation -/

section ResourceAllocationProblem

variable {n : ℕ}

/-- Primal feasibility for the implicit CV@R risk-aware resource allocation problem (Eq. (2)):
$\boldsymbol{x} \in \mathcal{X}$, $\boldsymbol{p}(\boldsymbol{h}) \succeq \boldsymbol{0}$,
$x_i \le -\mathrm{CV@R}^{\alpha_i}[-r_i(p_i(\boldsymbol{h}), h_i)]$ for all $i$, and
$\|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1 \le P_0$. -/
def IsPrimalFeasibleCVaR (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  x ∈ X ∧
  (∀ h i, 0 ≤ p h i) ∧
  (∀ i, Integrable (fun h ↦ p h i) μH) ∧
  (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
  (∀ i, x i ≤ -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (p h i))) ∧
  (∑ i : Fin n, |∫ h, p h i ∂μH|) ≤ P0

lemma isPrimalFeasibleCVaR_def (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsPrimalFeasibleCVaR μH X σ α P0 x p ↔
      x ∈ X ∧
      (∀ h i, 0 ≤ p h i) ∧
      (∀ i, Integrable (fun h ↦ p h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
      (∀ i, x i ≤ -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (p h i))) ∧
      (∑ i : Fin n, |∫ h, p h i ∂μH|) ≤ P0 := Iff.rfl

@[simp, grind =]
lemma isPrimalFeasibleCVaR_iff {μH : Measure (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    {σ α : Fin n → ℝ} {P0 : ℝ} {x : Fin n → ℝ} {p : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsPrimalFeasibleCVaR μH X σ α P0 x p ↔
      x ∈ X ∧
      (∀ h i, 0 ≤ p h i) ∧
      (∀ i, Integrable (fun h ↦ p h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
      (∀ i, x i ≤ -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (p h i))) ∧
      (∑ i : Fin n, |∫ h, p h i ∂μH|) ≤ P0 := Iff.rfl

/-- For any nonnegative policy $\boldsymbol{p}(\boldsymbol{h}) \succeq \boldsymbol{0}$, the $\ell_1$
norm $\|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1$ simplifies to
$\sum_{i=1}^n \mathbb{E}[p_i(\boldsymbol{h})]$. -/
theorem l1Norm_expectation_eq_sum_integral_of_nonneg (μH : Measure (Fin n → ℝ))
    {p : (Fin n → ℝ) → (Fin n → ℝ)} (hp : ∀ h i, 0 ≤ p h i) :
    (∑ i : Fin n, |∫ h, p h i ∂μH|) = ∑ i : Fin n, ∫ h, p h i ∂μH := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact abs_of_nonneg (integral_nonneg fun h ↦ hp h i)

/-- Primal feasibility for the explicit auxiliary-threshold reformulation (Eq. (6)) with
threshold vector $\boldsymbol{t} \in \mathbb{R}^n$:
$x_i \le t_i - \frac{1}{\alpha_i} \mathbb{E}[(t_i - r_i(p_i(\boldsymbol{h}), h_i))_+]$ for all
$i$ and $\|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1 \le P_0$. -/
def IsPrimalFeasibleExplicit (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ))
    (t : Fin n → ℝ) : Prop :=
  x ∈ X ∧
  (∀ h i, 0 ≤ p h i) ∧
  (∀ i, Integrable (fun h ↦ p h i) μH) ∧
  (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
  (∀ i, x i ≤ cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i)) ∧
  (∑ i : Fin n, |∫ h, p h i ∂μH|) ≤ P0

lemma isPrimalFeasibleExplicit_def (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ))
    (t : Fin n → ℝ) :
    IsPrimalFeasibleExplicit μH X σ α P0 x p t ↔
      x ∈ X ∧
      (∀ h i, 0 ≤ p h i) ∧
      (∀ i, Integrable (fun h ↦ p h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
      (∀ i, x i ≤ cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i)) ∧
      (∑ i : Fin n, |∫ h, p h i ∂μH|) ≤ P0 := Iff.rfl

@[simp, grind =]
lemma isPrimalFeasibleExplicit_iff {μH : Measure (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    {σ α : Fin n → ℝ} {P0 : ℝ} {x : Fin n → ℝ} {p : (Fin n → ℝ) → (Fin n → ℝ)}
    {t : Fin n → ℝ} :
    IsPrimalFeasibleExplicit μH X σ α P0 x p t ↔
      x ∈ X ∧
      (∀ h i, 0 ≤ p h i) ∧
      (∀ i, Integrable (fun h ↦ p h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
      (∀ i, x i ≤ cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i)) ∧
      (∑ i : Fin n, |∫ h, p h i ∂μH|) ≤ P0 := Iff.rfl

/-- **Equivalence of implicit CV@R feasibility and explicit auxiliary-threshold feasibility**:
when the fading law `μH` is a probability measure and $\alpha_i \in (0, 1)$, $(x, p)$ is feasible
for the CV@R problem if and only if there exists a quantile threshold vector
$t \in \mathbb{R}^n$ such that $(x, p, t)$ is feasible for the explicit problem. -/
theorem isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit
    (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
    (X : Set (Fin n → ℝ)) (σ : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) (P0 : ℝ) (x : Fin n → ℝ)
    (p : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsPrimalFeasibleCVaR μH X σ α P0 x p ↔
      ∃ t : Fin n → ℝ, IsPrimalFeasibleExplicit μH X σ α P0 x p t := by
  constructor
  · rintro ⟨hx, hp_nonneg, hp_int, hr_int, hrate, hpow⟩
    have hex : ∀ i, ∃ ti : ℝ,
        cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) ti =
          -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (p h i)) := by
      intro i
      have hgreat := isGreatest_range_cvarRewardAux (hr_int i) (hα i)
      rw [cvarReward_eq_neg_cvarCost] at hgreat
      exact hgreat.1
    choose t ht using hex
    refine ⟨t, hx, hp_nonneg, hp_int, hr_int, fun i ↦ ?_, hpow⟩
    rw [ht i]
    exact hrate i
  · rintro ⟨t, hx, hp_nonneg, hp_int, hr_int, hrate, hpow⟩
    refine ⟨hx, hp_nonneg, hp_int, hr_int, fun i ↦ ?_, hpow⟩
    rw [← cvarReward_eq_neg_cvarCost]
    exact (hrate i).trans
      (cvarRewardAux_le_cvarReward (hr_int i) ⟨(hα i).1, (hα i).2.le⟩ (t i))

/-- Optimal primal value $P^*$ of the implicit CV@R resource allocation problem (Eq. (2)). -/
noncomputable def primalOptimalValueCVaR (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)),
    IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x}

lemma primalOptimalValueCVaR_def (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    primalOptimalValueCVaR μH X f0 σ α P0 =
      sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)),
        IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x} := rfl

@[simp, grind =]
lemma primalOptimalValueCVaR_apply (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    primalOptimalValueCVaR μH X f0 σ α P0 =
      sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)),
        IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x} := rfl

/-- Optimal primal value $P^*$ of the explicit auxiliary-threshold problem (Eq. (6)). -/
noncomputable def primalOptimalValueExplicit (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
    IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x}

lemma primalOptimalValueExplicit_def (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    primalOptimalValueExplicit μH X f0 σ α P0 =
      sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
        IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x} := rfl

@[simp, grind =]
lemma primalOptimalValueExplicit_apply (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    primalOptimalValueExplicit μH X f0 σ α P0 =
      sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
        IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x} := rfl

/-- Equality of the implicit CV@R primal optimal value and the explicit auxiliary-threshold
primal optimal value. -/
theorem primalOptimalValueCVaR_eq_primalOptimalValueExplicit
    (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
    (X : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ) (σ : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) (P0 : ℝ) :
    primalOptimalValueCVaR μH X f0 σ α P0 =
      primalOptimalValueExplicit μH X f0 σ α P0 := by
  rw [primalOptimalValueCVaR_apply, primalOptimalValueExplicit_apply]
  congr 1
  ext v
  simp only [Set.mem_ofPred,
    isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit μH X σ hα P0]
  aesop

/-- Lagrangian $\mathcal{L}(\boldsymbol{x}, \boldsymbol{p}, \boldsymbol{t}, \boldsymbol{\lambda},
\mu)$ of the explicit risk-aware resource allocation problem (Eq. (7)). -/
noncomputable def lagrangian (μH : Measure (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam : Fin n → ℝ) (μ : ℝ) : ℝ :=
  f0 x + μ * (P0 - ∑ i : Fin n, |∫ h, p h i ∂μH|) +
    ∑ i : Fin n, lam i *
      (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i) - x i)

lemma lagrangian_def (μH : Measure (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam : Fin n → ℝ) (μ : ℝ) :
    lagrangian μH f0 σ α P0 x p t lam μ =
      f0 x + μ * (P0 - ∑ i : Fin n, |∫ h, p h i ∂μH|) +
        ∑ i : Fin n, lam i *
          (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i) - x i) := rfl

@[simp, grind =]
lemma lagrangian_apply (μH : Measure (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ))
    (t lam : Fin n → ℝ) (μ : ℝ) :
    lagrangian μH f0 σ α P0 x p t lam μ =
      f0 x + μ * (P0 - ∑ i : Fin n, |∫ h, p h i ∂μH|) +
        ∑ i : Fin n, lam i *
          (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i) - x i) := rfl

/-- Dual function $q(\boldsymbol{\lambda}, \mu)$ obtained by maximizing the Lagrangian over
primal triplets $(\boldsymbol{x}, \boldsymbol{p}, \boldsymbol{t})$. -/
noncomputable def dualFunction (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) (lam : Fin n → ℝ) (μ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
    x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
    (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
    v = lagrangian μH f0 σ α P0 x p t lam μ}

lemma dualFunction_def (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) (lam : Fin n → ℝ) (μ : ℝ) :
    dualFunction μH X f0 σ α P0 lam μ =
      sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
        x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
        (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
        v = lagrangian μH f0 σ α P0 x p t lam μ} := rfl

@[simp, grind =]
lemma dualFunction_apply (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) (lam : Fin n → ℝ) (μ : ℝ) :
    dualFunction μH X f0 σ α P0 lam μ =
      sSup {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
        x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
        (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
        v = lagrangian μH f0 σ α P0 x p t lam μ} := rfl

/-- Effective nonnegative dual domain of pairs $(\boldsymbol{\lambda}, \mu) \succeq 0$ for
which the Lagrangian is bounded above over the primal domain. -/
def dualDomain (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {Λ | (∀ i, 0 ≤ Λ.1 i) ∧ 0 ≤ Λ.2 ∧
    BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
      x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
      v = lagrangian μH f0 σ α P0 x p t Λ.1 Λ.2}}

lemma dualDomain_def (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    dualDomain μH X f0 σ α P0 =
      {Λ | (∀ i, 0 ≤ Λ.1 i) ∧ 0 ≤ Λ.2 ∧
        BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
          x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
          (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
          v = lagrangian μH f0 σ α P0 x p t Λ.1 Λ.2}} := rfl

@[simp, grind =]
lemma mem_dualDomain_iff {μH : Measure (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    {f0 : (Fin n → ℝ) → ℝ} {σ α : Fin n → ℝ} {P0 : ℝ} {Λ : (Fin n → ℝ) × ℝ} :
    Λ ∈ dualDomain μH X f0 σ α P0 ↔
      (∀ i, 0 ≤ Λ.1 i) ∧ 0 ≤ Λ.2 ∧
        BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
          x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
          (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
          v = lagrangian μH f0 σ α P0 x p t Λ.1 Λ.2} := Iff.rfl

/-- Optimal dual value
$D^* = \inf_{\boldsymbol{\lambda} \succeq 0,\, \mu \ge 0} q(\boldsymbol{\lambda}, \mu)$
over the effective dual domain (Eq. (9)). -/
noncomputable def dualOptimalValue (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ Λ ∈ dualDomain μH X f0 σ α P0, v = dualFunction μH X f0 σ α P0 Λ.1 Λ.2}

lemma dualOptimalValue_def (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    dualOptimalValue μH X f0 σ α P0 =
      sInf {v : ℝ | ∃ Λ ∈ dualDomain μH X f0 σ α P0,
        v = dualFunction μH X f0 σ α P0 Λ.1 Λ.2} := rfl

@[simp, grind =]
lemma dualOptimalValue_apply (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    dualOptimalValue μH X f0 σ α P0 =
      sInf {v : ℝ | ∃ Λ ∈ dualDomain μH X f0 σ α P0,
        v = dualFunction μH X f0 σ α P0 Λ.1 Λ.2} := rfl

/-- **Pointwise weak duality**: for any primal-feasible $(x, p, t)$ and nonnegative dual multipliers
$(\lambda, \mu) \succeq 0$, $f_0(x) \le \mathcal{L}(x, p, t, \lambda, \mu)$. -/
theorem primal_le_lagrangian {μH : Measure (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    {f0 : (Fin n → ℝ) → ℝ} {σ α : Fin n → ℝ} {P0 : ℝ} {x : Fin n → ℝ}
    {p : (Fin n → ℝ) → (Fin n → ℝ)} {t : Fin n → ℝ}
    (hfeas : IsPrimalFeasibleExplicit μH X σ α P0 x p t)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) {μ : ℝ} (hμ : 0 ≤ μ) :
    f0 x ≤ lagrangian μH f0 σ α P0 x p t lam μ := by
  rw [lagrangian_apply]
  have h1 : 0 ≤ μ * (P0 - ∑ i : Fin n, |∫ h, p h i ∂μH|) :=
    mul_nonneg hμ (sub_nonneg.mpr hfeas.2.2.2.2.2)
  have h2 : 0 ≤ ∑ i : Fin n, lam i *
      (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i) - x i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sub_nonneg.mpr (hfeas.2.2.2.2.1 i))
  linarith

/-- Per-terminal policy subproblem objective
$-\frac{\lambda_i}{\alpha_i} (t_i - r_i(p_i, h_i))_+ - \mu p_i$. -/
noncomputable def policySubproblemObj (σ h α lam μ t p : ℝ) : ℝ :=
  -(lam / α * max (t - instRate σ h p) 0) - μ * p

lemma policySubproblemObj_def (σ h α lam μ t p : ℝ) :
    policySubproblemObj σ h α lam μ t p =
      -(lam / α * max (t - instRate σ h p) 0) - μ * p := rfl

@[simp, grind =]
lemma policySubproblemObj_apply (σ h α lam μ t p : ℝ) :
    policySubproblemObj σ h α lam μ t p =
      -(lam / α * max (t - instRate σ h p) 0) - μ * p := rfl

/-- Separable algebraic decomposition of the Lagrangian into the constant budget term $\mu P_0$,
the risk-ergodic rate subproblem $f_0(\boldsymbol{x}) - \boldsymbol{\lambda}^T \boldsymbol{x}$,
and the per-terminal threshold and power-allocation subproblems. -/
theorem lagrangian_eq_separable (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) (x : Fin n → ℝ)
    {p : (Fin n → ℝ) → (Fin n → ℝ)} (hp_nonneg : ∀ h i, 0 ≤ p h i)
    (hp_int : ∀ i, Integrable (fun h ↦ p h i) μH)
    (hr_int : ∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH)
    (t lam : Fin n → ℝ) (μ : ℝ) :
    lagrangian μH f0 σ α P0 x p t lam μ =
      μ * P0 + (f0 x - ∑ i : Fin n, lam i * x i) +
        ∑ i : Fin n, (lam i * t i +
          ∫ h, policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) (p h i) ∂μH) := by
  rw [lagrangian_apply, l1Norm_expectation_eq_sum_integral_of_nonneg μH hp_nonneg]
  have hint_term : ∀ i : Fin n,
      ∫ h, policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) (p h i) ∂μH =
        -(lam i * ((α i)⁻¹ * ∫ h, max (t i - instRate (σ i) (h i) (p h i)) 0 ∂μH)) -
          μ * ∫ h, p h i ∂μH := by
    intro i
    have hmax_int : Integrable (fun h ↦ max (t i - instRate (σ i) (h i) (p h i)) 0) μH :=
      ((integrable_const (t i)).sub (hr_int i)).sup (integrable_zero _ ℝ μH)
    have h1 : Integrable
        (fun h ↦ -(lam i / α i * max (t i - instRate (σ i) (h i) (p h i)) 0)) μH :=
      (hmax_int.const_mul (lam i / α i)).neg
    have h2 : Integrable (fun h ↦ μ * p h i) μH := (hp_int i).const_mul μ
    simp_rw [policySubproblemObj_apply]
    rw [integral_sub h1 h2, integral_neg, integral_const_mul, integral_const_mul]
    ring
  have hsum :
      (∑ i : Fin n, lam i *
        (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i) - x i)) -
        μ * (∑ i : Fin n, ∫ h, p h i ∂μH) =
      -(∑ i : Fin n, lam i * x i) +
        ∑ i : Fin n, (lam i * t i +
          ∫ h, policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) (p h i) ∂μH) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cvarRewardAux_apply, hint_term i]
    ring
  linarith

/-- Separable dual objective at fixed $(x, t)$ after replacing $p_i(\boldsymbol{h})$ by the
pointwise supremum
$\sup_{p_i \ge 0} \mathrm{policySubproblemObj}(\sigma_i, h_i, \alpha_i, \lambda_i, \mu, t_i,
p_i)$. -/
noncomputable def separableDualObjective (μH : Measure (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (σ α : Fin n → ℝ) (P0 : ℝ) (x t lam : Fin n → ℝ) (μ : ℝ) : ℝ :=
  μ * P0 + (f0 x - ∑ i : Fin n, lam i * x i) +
    ∑ i : Fin n, (lam i * t i +
      ∫ h, sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0) ∂μH)

lemma separableDualObjective_def (μH : Measure (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (σ α : Fin n → ℝ) (P0 : ℝ) (x t lam : Fin n → ℝ) (μ : ℝ) :
    separableDualObjective μH f0 σ α P0 x t lam μ =
      μ * P0 + (f0 x - ∑ i : Fin n, lam i * x i) +
        ∑ i : Fin n, (lam i * t i +
          ∫ h, sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0)
            ∂μH) := rfl

@[simp, grind =]
lemma separableDualObjective_apply (μH : Measure (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ)
    (σ α : Fin n → ℝ) (P0 : ℝ) (x t lam : Fin n → ℝ) (μ : ℝ) :
    separableDualObjective μH f0 σ α P0 x t lam μ =
      μ * P0 + (f0 x - ∑ i : Fin n, lam i * x i) +
        ∑ i : Fin n, (lam i * t i +
          ∫ h, sSup (policySubproblemObj (σ i) (h i) (α i) (lam i) μ (t i) '' Set.Ici 0)
            ∂μH) := rfl

end ResourceAllocationProblem

/-! ### 4. Core Policy and Step-Multifunction Carriers for Section III -/

/-- Selection predicate for the Heaviside step multifunction $H[\cdot]$:
$H(u) = 0$ for $u < 0$, $H(0) \in [0, 1]$, and $H(u) = 1$ for $u > 0$. -/
def IsHeavisideStep (H : ℝ → ℝ) : Prop :=
  (∀ u < 0, H u = 0) ∧ H 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ u > 0, H u = 1)

lemma isHeavisideStep_def (H : ℝ → ℝ) :
    IsHeavisideStep H ↔
      (∀ u < 0, H u = 0) ∧ H 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ u > 0, H u = 1) := Iff.rfl

@[simp, grind =]
lemma isHeavisideStep_iff {H : ℝ → ℝ} :
    IsHeavisideStep H ↔
      (∀ u < 0, H u = 0) ∧ H 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ u > 0, H u = 1) := Iff.rfl

/-- Uncapped tail-scaled waterfilling power allocation
$\left(\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2}\right)_+$. -/
noncomputable def waterfillingPower (σ h α lam μ : ℝ) : ℝ :=
  max (lam / (μ * α) - σ ^ 2 / h ^ 2) 0

lemma waterfillingPower_def (σ h α lam μ : ℝ) :
    waterfillingPower σ h α lam μ = max (lam / (μ * α) - σ ^ 2 / h ^ 2) 0 := rfl

@[simp, grind =]
lemma waterfillingPower_apply (σ h α lam μ : ℝ) :
    waterfillingPower σ h α lam μ = max (lam / (μ * α) - σ ^ 2 / h ^ 2) 0 := rfl

/-- Quantile-threshold power cap
$\frac{\sigma^2 (e^{(t)_+} - 1)}{h^2}$. -/
noncomputable def quantileCapPower (σ h t : ℝ) : ℝ :=
  σ ^ 2 * (Real.exp (max t 0) - 1) / h ^ 2

lemma quantileCapPower_def (σ h t : ℝ) :
    quantileCapPower σ h t = σ ^ 2 * (Real.exp (max t 0) - 1) / h ^ 2 := rfl

@[simp, grind =]
lemma quantileCapPower_apply (σ h t : ℝ) :
    quantileCapPower σ h t = σ ^ 2 * (Real.exp (max t 0) - 1) / h ^ 2 := rfl

/-- Closed-form minimum expression for the CV@R-optimal risk-aware resource allocation policy:
$\min\left\{\left(\frac{\lambda}{\mu \alpha} - \frac{\sigma^2}{h^2}\right)_+,
\frac{\sigma^2 (e^{(t)_+} - 1)}{h^2}\right\}$. -/
noncomputable def optimalPolicyFormula (σ h α lam μ t : ℝ) : ℝ :=
  min (waterfillingPower σ h α lam μ) (quantileCapPower σ h t)

lemma optimalPolicyFormula_def (σ h α lam μ t : ℝ) :
    optimalPolicyFormula σ h α lam μ t =
      min (waterfillingPower σ h α lam μ) (quantileCapPower σ h t) := rfl

@[simp, grind =]
lemma optimalPolicyFormula_apply (σ h α lam μ t : ℝ) :
    optimalPolicyFormula σ h α lam μ t =
      min (waterfillingPower σ h α lam μ) (quantileCapPower σ h t) := rfl

/-- Total CV@R-optimal risk-aware resource allocation policy $p^*(h, \cdot)$ across all dual
multiplier regimes $(\lambda, \mu) \succeq 0$, handling the boundary regimes $(\lambda, \mu) = 0$
and $(\lambda > 0, \mu = 0)$ explicitly alongside the interior formula `optimalPolicyFormula`. -/
noncomputable def optimalPolicy (σ h α lam μ t : ℝ) : ℝ :=
  if lam = 0 ∧ μ = 0 then 0
  else if μ = 0 then quantileCapPower σ h t
  else optimalPolicyFormula σ h α lam μ t

lemma optimalPolicy_def (σ h α lam μ t : ℝ) :
    optimalPolicy σ h α lam μ t =
      if lam = 0 ∧ μ = 0 then 0
      else if μ = 0 then quantileCapPower σ h t
      else optimalPolicyFormula σ h α lam μ t := rfl

@[simp, grind =]
lemma optimalPolicy_apply (σ h α lam μ t : ℝ) :
    optimalPolicy σ h α lam μ t =
      if lam = 0 ∧ μ = 0 then 0
      else if μ = 0 then quantileCapPower σ h t
      else optimalPolicyFormula σ h α lam μ t := rfl

end Papers.arxiv_2312_01251
