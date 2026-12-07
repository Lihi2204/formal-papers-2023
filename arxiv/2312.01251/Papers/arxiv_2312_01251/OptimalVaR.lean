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

public import Papers.arxiv_2312_01251.Duality
public import PaperLib.Probability.Distributions.Rayleigh

import TauCeti.Probability.Distributions.Weibull.Quantile

/-!
# Optimal Value-at-Risk, Outage CDF, and Fixed-Policy Threshold Optimality

This module formalizes the first part of Section III-B of Gokberk Yaylali and Dionysios S.
Kalogerias, *Stochastic Resource Allocation via Dual Tail Waterfilling* (`arXiv:2312.01251v2`):

1. **Optimal Value-at-Risk closed form** (`optimalVaRFromQuantile`, `optimalVaR`,
   `optimalVaR_eq_waterfillingRate_at_quantile`) and Rayleigh quantile specialization on canonical
   `ProbabilityTheory.rayleighMeasure` (`quantile_rayleighMeasure_eq`,
   `sq_quantile_rayleighMeasure_eq`, `optimalVaR_rayleighMeasure_eq`).
2. **Instantaneous rate outage CDF (`\label{eqn:t_cdf_R}`)**:
   - Exact pushforward agreement away from $(t)_+$ (`rateOutageCdfFormula`,
     `cdf_map_instRate_optimalPolicyFormula_eq_of_ne`,
     `cdf_map_instRate_optimalPolicyFormula_max_eq_one`).
   - Boundary discrepancy at $r = (t)_+$ (`rateOutageCdfFormula_ne_cdf_at_max_rayleigh`) and the
     repaired all-$r$ formula (`rateOutageCdfFormulaRepaired`,
     `cdf_map_instRate_optimalPolicyFormula_eq_repaired`).
3. **Theorem 2 (`\label{thr:optimal_var}`) — Fixed-Policy Waterfilling Subproblem**:
   - For the fixed uncapped waterfilling policy (`fixedWaterfillingSubproblemObj`),
     `varSubgradient` zeroes at `optimalVaR` (`exists_varSubgradient_cdf_eq_zero_optimalVaR`),
     yielding global concavity-supergradient optimality
     (`isMaxOn_cvarRewardAux_waterfilling_optimalVaR`,
     `isMaxOn_fixedWaterfillingSubproblemObj_optimalVaR`).
   - See `Papers.arxiv_2312_01251.CoupledVaRSubproblem` for the universal refutation of
     Theorem 2 on the re-optimized coupled objective `coupledVarSubproblemObj` and its repaired
     envelope supergradient `coupledVarSubgradient`.

## Formalization notes

See `Papers/arxiv-2312.01251/README.md` (`## Formalization Notes`, Item 1) for Eq. (25)
(`main.tex:311-313`) boundary indicator at $r = (t)_+$ (`rateOutageCdfFormula` vs.
`rateOutageCdfFormulaRepaired`).
-/

public section

namespace Papers.arxiv_2312_01251

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Closed-Form Optimal Value-at-Risk and Canonical Rayleigh Quantiles -/

/-- Closed-form optimal Value-at-Risk threshold
$t^*(\lambda, \mu) = \left(\log\left(\frac{\lambda}{\mu \alpha \sigma^2} q^2\right)\right)_+$
as a function of the fading quantile $q = F_h^{-1}(\alpha)$. -/
@[expose] noncomputable def optimalVaRFromQuantile (σ α lam μ q : ℝ) : ℝ :=
  max (Real.log (lam / (μ * α * σ ^ 2) * q ^ 2)) 0

lemma optimalVaRFromQuantile_def (σ α lam μ q : ℝ) :
    optimalVaRFromQuantile σ α lam μ q =
      max (Real.log (lam / (μ * α * σ ^ 2) * q ^ 2)) 0 := rfl

@[simp, grind =]
lemma optimalVaRFromQuantile_apply (σ α lam μ q : ℝ) :
    optimalVaRFromQuantile σ α lam μ q =
      max (Real.log (lam / (μ * α * σ ^ 2) * q ^ 2)) 0 := rfl

/-- The closed-form optimal Value-at-Risk threshold is always nonnegative. -/
theorem optimalVaRFromQuantile_nonneg (σ α lam μ q : ℝ) :
    0 ≤ optimalVaRFromQuantile σ α lam μ q :=
  le_max_right _ _

/-- Closed-form optimal Value-at-Risk threshold on a fading law `μFading : Measure ℝ`, evaluated
at the generalized inverse CDF `μFading.quantile α`. -/
@[expose] noncomputable def optimalVaR (μFading : Measure ℝ) (σ α lam μ : ℝ) : ℝ :=
  optimalVaRFromQuantile σ α lam μ (μFading.quantile α)

lemma optimalVaR_def (μFading : Measure ℝ) (σ α lam μ : ℝ) :
    optimalVaR μFading σ α lam μ =
      optimalVaRFromQuantile σ α lam μ (μFading.quantile α) := rfl

@[simp, grind =]
lemma optimalVaR_apply (μFading : Measure ℝ) (σ α lam μ : ℝ) :
    optimalVaR μFading σ α lam μ =
      optimalVaRFromQuantile σ α lam μ (μFading.quantile α) := rfl

/-- The measure-theoretic optimal Value-at-Risk threshold is always nonnegative. -/
theorem optimalVaR_nonneg (μFading : Measure ℝ) (σ α lam μ : ℝ) :
    0 ≤ optimalVaR μFading σ α lam μ :=
  optimalVaRFromQuantile_nonneg σ α lam μ (μFading.quantile α)

/-- Exact $\alpha$-quantile of canonical `ProbabilityTheory.rayleighMeasure ρ` for $\rho > 0$ and
$\alpha \in (0, 1)$. -/
theorem quantile_rayleighMeasure_eq {ρ α : ℝ} (hρ : 0 < ρ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (ProbabilityTheory.rayleighMeasure ρ).quantile α =
      Real.sqrt 2 * ρ * (-Real.log (1 - α)) ^ (1 / 2 : ℝ) := by
  rw [ProbabilityTheory.rayleighMeasure_eq_weibullMeasure]
  exact TauCeti.Probability.quantile_weibullMeasure two_pos
    (mul_pos (Real.sqrt_pos.mpr two_pos) hρ) hα

/-- Squared $\alpha$-quantile of canonical `ProbabilityTheory.rayleighMeasure ρ` for $\rho > 0$
and $\alpha \in (0, 1)$: $(F_h^{-1}(\alpha))^2 = -2 \rho^2 \log(1 - \alpha)$. -/
theorem sq_quantile_rayleighMeasure_eq {ρ α : ℝ} (hρ : 0 < ρ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ((ProbabilityTheory.rayleighMeasure ρ).quantile α) ^ 2 = -2 * ρ ^ 2 * Real.log (1 - α) := by
  rw [quantile_rayleighMeasure_eq hρ hα]
  have hlog_pos : 0 < -Real.log (1 - α) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hα.2) (by linarith [hα.1]))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    ← Real.rpow_natCast ((-Real.log (1 - α)) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
  norm_num

/-- **Closed-form optimal Value-at-Risk under canonical Rayleigh fading**:
for $\rho > 0$ and $\alpha \in (0, 1)$,
$t^*(\lambda, \mu) = \left(\log\left(-2 \rho^2 \frac{\lambda}{\mu \alpha \sigma^2}
\log(1 - \alpha)\right)\right)_+$. -/
theorem optimalVaR_rayleighMeasure_eq {ρ σ α lam μ : ℝ} (hρ : 0 < ρ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    optimalVaR (ProbabilityTheory.rayleighMeasure ρ) σ α lam μ =
      max (Real.log (-2 * ρ ^ 2 * (lam / (μ * α * σ ^ 2)) * Real.log (1 - α))) 0 := by
  rw [optimalVaR_apply, optimalVaRFromQuantile_apply, sq_quantile_rayleighMeasure_eq hρ hα]
  ring_nf

/-- The instantaneous rate under `optimalPolicyFormula` never exceeds $(t)_+$. -/
theorem instRate_optimalPolicyFormula_le_max {σ : ℝ} (hσ : σ ≠ 0) (h α lam μ t : ℝ) :
    instRate σ h (optimalPolicyFormula σ h α lam μ t) ≤ max t 0 := by
  by_cases hh : h = 0
  · subst hh; simp [instRate_apply]
  · rw [← instRate_quantileCapPower hσ hh t]
    exact monotoneOn_instRate σ h (optimalPolicyFormula_nonneg σ h α lam μ t)
      (quantileCapPower_nonneg σ h t) (min_le_right _ _)

/-- Instantaneous rate achieved by the uncapped waterfilling policy equals
`optimalVaRFromQuantile σ α lam μ h`. -/
theorem instRate_waterfillingPower_eq_optimalVaRFromQuantile {σ α lam μ : ℝ} (hσ : σ ≠ 0)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (h : ℝ) :
    instRate σ h (waterfillingPower σ h α lam μ) = optimalVaRFromQuantile σ α lam μ h := by
  by_cases hh : h = 0
  · subst hh; simp [instRate_apply, optimalVaRFromQuantile_apply]
  · have hsq_h : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    have hsq_σ : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have h1 : 1 + (lam / (μ * α) - σ ^ 2 / h ^ 2) * h ^ 2 / σ ^ 2 =
        lam / (μ * α * σ ^ 2) * h ^ 2 := by
      have : σ ^ 2 ≠ 0 := hsq_σ.ne'
      have : h ^ 2 ≠ 0 := hsq_h.ne'
      field_simp; ring
    rw [instRate_apply, waterfillingPower_apply, optimalVaRFromQuantile_apply]
    by_cases hpos : 0 ≤ lam / (μ * α) - σ ^ 2 / h ^ 2
    · rw [max_eq_left hpos, h1]
      have hge1 : 1 ≤ lam / (μ * α * σ ^ 2) * h ^ 2 := by
        rw [← h1]
        have : 0 ≤ (lam / (μ * α) - σ ^ 2 / h ^ 2) * h ^ 2 / σ ^ 2 :=
          div_nonneg (mul_nonneg hpos hsq_h.le) hsq_σ.le
        linarith
      rw [max_eq_left (Real.log_nonneg hge1)]
    · push Not at hpos
      rw [max_eq_right hpos.le]
      have hle1 : lam / (μ * α * σ ^ 2) * h ^ 2 ≤ 1 := by
        have hneg : (lam / (μ * α) - σ ^ 2 / h ^ 2) * h ^ 2 / σ ^ 2 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpos hsq_h) hsq_σ
        linarith
      have hlog_le : Real.log (lam / (μ * α * σ ^ 2) * h ^ 2) ≤ 0 :=
        Real.log_nonpos (by positivity) hle1
      simp [max_eq_right hlog_le]

/-- `optimalVaR` is the instantaneous rate of the uncapped waterfilling policy evaluated at the
$\alpha$-quantile of the fading distribution. -/
theorem optimalVaR_eq_waterfillingRate_at_quantile (μFading : Measure ℝ) {σ α lam μ : ℝ}
    (hσ : σ ≠ 0) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    optimalVaR μFading σ α lam μ =
      instRate σ (μFading.quantile α)
        (waterfillingPower σ (μFading.quantile α) α lam μ) :=
  (instRate_waterfillingPower_eq_optimalVaRFromQuantile hσ hα hlam hμ (μFading.quantile α)).symm

/-- Pointwise rate representation under `optimalPolicyFormula`:
$r(p^*(t, h), h) = \min\left\{\left(\log\left(\frac{\lambda}{\mu \alpha \sigma^2}
h^2\right)\right)_+, (t)_+\right\}$. -/
theorem instRate_optimalPolicyFormula_eq_min_optimalVaRFromQuantile {σ α lam μ : ℝ} (hσ : σ ≠ 0)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (h t : ℝ) :
    instRate σ h (optimalPolicyFormula σ h α lam μ t) =
      min (optimalVaRFromQuantile σ α lam μ h) (max t 0) := by
  by_cases hh : h = 0
  · subst hh; simp [instRate_apply, optimalVaRFromQuantile_apply]
  · rw [optimalPolicyFormula_apply]
    rcases le_total (waterfillingPower σ h α lam μ) (quantileCapPower σ h t) with hle | hle
    · have hmono := monotoneOn_instRate σ h (waterfillingPower_nonneg σ h α lam μ)
        (quantileCapPower_nonneg σ h t) hle
      rw [min_eq_left hle,
        ← instRate_waterfillingPower_eq_optimalVaRFromQuantile hσ hα hlam hμ h,
        ← instRate_quantileCapPower hσ hh t, min_eq_left hmono]
    · have hmono := monotoneOn_instRate σ h (quantileCapPower_nonneg σ h t)
        (waterfillingPower_nonneg σ h α lam μ) hle
      rw [min_eq_right hle,
        ← instRate_waterfillingPower_eq_optimalVaRFromQuantile hσ hα hlam hμ h,
        ← instRate_quantileCapPower hσ hh t, min_eq_right hmono]

/-! ### 2. Instantaneous Rate Outage CDF (`\label{eqn:t_cdf_R}`) and Endpoint Repair -/

/-- Closed-form outage CDF formula as printed in `\eqref{eqn:t_cdf_R}` (`main.tex:311-313`):
$\mathbb{1}\{(t)_+ < r\} + F_h\left(\sqrt{\frac{\mu \alpha \sigma^2}{\lambda} e^r}\right)
\mathbb{1}\{0 \le r \le (t)_+\}$. -/
@[expose] noncomputable def rateOutageCdfFormula (Fh : ℝ → ℝ) (σ α lam μ t r : ℝ) : ℝ :=
  (if max t 0 < r then 1 else 0) +
    (if 0 ≤ r ∧ r ≤ max t 0 then Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) else 0)

lemma rateOutageCdfFormula_def (Fh : ℝ → ℝ) (σ α lam μ t r : ℝ) :
    rateOutageCdfFormula Fh σ α lam μ t r =
      (if max t 0 < r then 1 else 0) +
        (if 0 ≤ r ∧ r ≤ max t 0 then
          Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) else 0) := rfl

@[simp, grind =]
lemma rateOutageCdfFormula_apply (Fh : ℝ → ℝ) (σ α lam μ t r : ℝ) :
    rateOutageCdfFormula Fh σ α lam μ t r =
      (if max t 0 < r then 1 else 0) +
        (if 0 ≤ r ∧ r ≤ max t 0 then
          Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) else 0) := rfl

/-- Below $r = 0$, the rate outage CDF formula vanishes. -/
theorem rateOutageCdfFormula_of_neg (Fh : ℝ → ℝ) (σ α lam μ t : ℝ) {r : ℝ} (hr : r < 0) :
    rateOutageCdfFormula Fh σ α lam μ t r = 0 := by
  have h1 : ¬ max t 0 < r := not_lt.mpr (hr.le.trans (le_max_right t 0))
  have h2 : ¬ (0 ≤ r ∧ r ≤ max t 0) := fun h ↦ not_lt.mpr h.1 hr
  rw [rateOutageCdfFormula_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, add_zero]

/-- Above $(t)_+$, the rate outage CDF formula equals $1$. -/
theorem rateOutageCdfFormula_of_gt (Fh : ℝ → ℝ) (σ α lam μ t : ℝ) {r : ℝ} (hr : max t 0 < r) :
    rateOutageCdfFormula Fh σ α lam μ t r = 1 := by
  have h2 : ¬ (0 ≤ r ∧ r ≤ max t 0) := fun h ↦ not_lt.mpr h.2 hr
  rw [rateOutageCdfFormula_apply, ite_eq_left_iff.mpr fun h ↦ (h hr).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, add_zero]

/-- On $[0, (t)_+]$, the printed rate outage CDF formula equals
$F_h\left(\sqrt{\frac{\mu \alpha \sigma^2}{\lambda} e^r}\right)$. -/
theorem rateOutageCdfFormula_of_mem_Icc (Fh : ℝ → ℝ) (σ α lam μ t : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (max t 0)) :
    rateOutageCdfFormula Fh σ α lam μ t r =
      Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) := by
  have h1 : ¬ max t 0 < r := not_lt.mpr hr.2
  have h2 : 0 ≤ r ∧ r ≤ max t 0 := hr
  rw [rateOutageCdfFormula_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h h2).elim, zero_add]

/-- Repaired outage CDF formula moving the endpoint $r = (t)_+$ into the upper unit indicator:
$\mathbb{1}\{(t)_+ \le r\} + F_h\left(\sqrt{\frac{\mu \alpha \sigma^2}{\lambda} e^r}\right)
\mathbb{1}\{0 \le r < (t)_+\}$. -/
@[expose] noncomputable def rateOutageCdfFormulaRepaired (Fh : ℝ → ℝ) (σ α lam μ t r : ℝ) : ℝ :=
  (if max t 0 ≤ r then 1 else 0) +
    (if 0 ≤ r ∧ r < max t 0 then Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) else 0)

lemma rateOutageCdfFormulaRepaired_def (Fh : ℝ → ℝ) (σ α lam μ t r : ℝ) :
    rateOutageCdfFormulaRepaired Fh σ α lam μ t r =
      (if max t 0 ≤ r then 1 else 0) +
        (if 0 ≤ r ∧ r < max t 0 then
          Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) else 0) := rfl

@[simp, grind =]
lemma rateOutageCdfFormulaRepaired_apply (Fh : ℝ → ℝ) (σ α lam μ t r : ℝ) :
    rateOutageCdfFormulaRepaired Fh σ α lam μ t r =
      (if max t 0 ≤ r then 1 else 0) +
        (if 0 ≤ r ∧ r < max t 0 then
          Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) else 0) := rfl

/-- For $0 \le r < (t)_+$ and nonnegative fading $h \ge 0$, the outage event
$r(p^*(t, h), h) \le r$ is equivalent to
$h \le \sqrt{\frac{\mu \alpha \sigma^2}{\lambda} e^r}$. -/
theorem instRate_optimalPolicyFormula_le_iff {σ h α lam μ t r : ℝ}
    (hσ : 0 < σ) (hh : 0 ≤ h) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ)
    (hr0 : 0 ≤ r) (hrt : r < max t 0) :
    instRate σ h (optimalPolicyFormula σ h α lam μ t) ≤ r ↔
      h ≤ Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r) := by
  rw [instRate_optimalPolicyFormula_eq_min_optimalVaRFromQuantile hσ.ne' hα.le hlam.le hμ.le,
    min_le_iff]
  have hnot : ¬ max t 0 ≤ r := not_le.mpr hrt
  simp only [hnot, or_false, optimalVaRFromQuantile_apply, max_le_iff, hr0, and_true]
  have hpos_coeff : 0 < lam / (μ * α * σ ^ 2) := by positivity
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.log_zero,
      hr0, true_iff]
    exact Real.sqrt_nonneg _
  · have harg_pos : 0 < lam / (μ * α * σ ^ 2) * h ^ 2 :=
      mul_pos hpos_coeff (sq_pos_of_pos hh_pos)
    rw [Real.log_le_iff_le_exp harg_pos, ← le_div_iff₀' hpos_coeff]
    have hdiv_eq : Real.exp r / (lam / (μ * α * σ ^ 2)) =
        μ * α * σ ^ 2 / lam * Real.exp r := by
      rw [div_div_eq_mul_div]
      ring
    rw [hdiv_eq, ← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq hh]

/-- The cumulative distribution function of the instantaneous rate under `optimalPolicyFormula`
agrees with `rateOutageCdfFormula (cdf μFading)` at every $r \ne (t)_+$. -/
theorem cdf_map_instRate_optimalPolicyFormula_eq_of_ne (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    {σ α lam μ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ)
    (t : ℝ) {r : ℝ} (hr : r ≠ max t 0) :
    cdf (μFading.map (fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t))) r =
      rateOutageCdfFormula (cdf μFading) σ α lam μ t r := by
  set R : ℝ → ℝ := fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t)
  have hR_meas : Measurable R := by
    dsimp only [R]
    simp_rw [instRate_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
      quantileCapPower_apply]
    fun_prop
  rw [Measure.cdf_map μFading R hR_meas.aemeasurable]
  rcases lt_or_ge r 0 with hr_neg | hr0
  · rw [rateOutageCdfFormula_of_neg _ _ _ _ _ _ hr_neg]
    have hempty : R ⁻¹' Set.Iic r = ∅ := by
      ext h
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hr_neg.trans_le (instRate_nonneg σ h (optimalPolicyFormula_nonneg σ h α lam μ t))
    simp [hempty]
  · rcases lt_or_gt_of_ne hr with hrt | hrt
    · rw [rateOutageCdfFormula_of_mem_Icc _ _ _ _ _ _ ⟨hr0, hrt.le⟩, cdf_eq_real]
      have hae : ∀ᵐ h ∂μFading, 0 ≤ h := by
        rw [ae_iff]
        have hset : {h : ℝ | ¬ 0 ≤ h} = Set.Iio 0 := by ext h; simp
        rw [hset, hsupp]
      have hcongr : (R ⁻¹' Set.Iic r : Set ℝ) =ᵐ[μFading]
          Set.Iic (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r)) := by
        filter_upwards [hae] with h hh
        exact instRate_optimalPolicyFormula_le_iff hσ hh hα hlam hμ hr0 hrt
      exact measureReal_congr hcongr
    · rw [rateOutageCdfFormula_of_gt _ _ _ _ _ _ hrt]
      have huniv : R ⁻¹' Set.Iic r = Set.univ := Set.eq_univ_of_forall fun h ↦
        (instRate_optimalPolicyFormula_le_max hσ.ne' h α lam μ t).trans hrt.le
      simp [huniv]

/-- At the threshold $r = (t)_+$, the pushforward CDF of the instantaneous rate equals $1$. -/
theorem cdf_map_instRate_optimalPolicyFormula_max_eq_one (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] {σ : ℝ} (hσ : σ ≠ 0) (α lam μ t : ℝ) :
    cdf (μFading.map (fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t)))
      (max t 0) = 1 := by
  set R : ℝ → ℝ := fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t)
  have hR_meas : Measurable R := by
    dsimp only [R]
    simp_rw [instRate_apply, optimalPolicyFormula_apply, waterfillingPower_apply,
      quantileCapPower_apply]
    fun_prop
  rw [Measure.cdf_map μFading R hR_meas.aemeasurable]
  have huniv : R ⁻¹' Set.Iic (max t 0) = Set.univ :=
    Set.eq_univ_of_forall fun h ↦ instRate_optimalPolicyFormula_le_max hσ h α lam μ t
  simp [huniv]

/-- **Repaired Eq. (25) outage CDF identity for all $r \in \mathbb{R}$** (including $r = (t)_+$):
the pushforward CDF of $r(p^*(t, h), h)$ under `μFading` equals `rateOutageCdfFormulaRepaired`. -/
theorem cdf_map_instRate_optimalPolicyFormula_eq_repaired (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    {σ α lam μ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ)
    (t r : ℝ) :
    cdf (μFading.map (fun h ↦ instRate σ h (optimalPolicyFormula σ h α lam μ t))) r =
      rateOutageCdfFormulaRepaired (cdf μFading) σ α lam μ t r := by
  rcases eq_or_ne r (max t 0) with rfl | hr
  · rw [cdf_map_instRate_optimalPolicyFormula_max_eq_one μFading hσ.ne' α lam μ t,
      rateOutageCdfFormulaRepaired_apply]
    simp
  · rw [cdf_map_instRate_optimalPolicyFormula_eq_of_ne μFading hsupp hσ hα hlam hμ t hr,
      rateOutageCdfFormula_apply, rateOutageCdfFormulaRepaired_apply]
    have hlt1 : (max t 0 < r) ↔ (max t 0 ≤ r) := ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hr.symm⟩
    have hlt2 : (0 ≤ r ∧ r ≤ max t 0) ↔ (0 ≤ r ∧ r < max t 0) :=
      ⟨fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 hr⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩
    simp only [hlt1, hlt2]

/-- **Counterexample to `\eqref{eqn:t_cdf_R}` (`main.tex:311-313`)**:
under `ProbabilityTheory.rayleighMeasure 1`, at $r = (t)_+$, the printed `rateOutageCdfFormula` is
strictly less than $1$ while the true pushforward CDF equals $1$. -/
theorem rateOutageCdfFormula_ne_cdf_at_max_rayleigh :
    let μR := ProbabilityTheory.rayleighMeasure 1
    let R : ℝ → ℝ := fun h ↦ instRate 1 h (optimalPolicyFormula 1 h (1 / 2) 1 1 1)
    rateOutageCdfFormula (cdf μR) 1 (1 / 2) 1 1 1 (max (1 : ℝ) 0) < cdf (μR.map R) (max (1 : ℝ) 0) ∧
      rateOutageCdfFormula (cdf μR) 1 (1 / 2) 1 1 1 (max (1 : ℝ) 0) ≠
        cdf (μR.map R) (max (1 : ℝ) 0) := by
  dsimp only
  set μR := ProbabilityTheory.rayleighMeasure 1
  let _ : IsProbabilityMeasure μR := ProbabilityTheory.isProbabilityMeasure_rayleighMeasure one_pos
  have h1 : rateOutageCdfFormula (cdf μR) 1 (1 / 2) 1 1 1 (max (1 : ℝ) 0) < 1 := by
    rw [rateOutageCdfFormula_of_mem_Icc _ _ _ _ _ _ ⟨le_max_right 1 0, le_rfl⟩]
    exact ProbabilityTheory.cdf_rayleighMeasure_lt_one one_pos _
  have h2 :
      cdf (μR.map (fun h ↦ instRate 1 h (optimalPolicyFormula 1 h (1 / 2) 1 1 1))) (max (1 : ℝ) 0) =
        1 :=
    cdf_map_instRate_optimalPolicyFormula_max_eq_one μR one_ne_zero (1 / 2) 1 1 1
  rw [h2]
  exact ⟨h1, h1.ne⟩

/-! ### 3. Theorem 2: Fixed-Policy Waterfilling Subgradient Theory -/

/-- Subgradient selection formula for the Value-at-Risk subproblem (`\label{eqn:t_F_R_alpha}`) with
Heaviside parameter $C \in [0, 1]$ at $t = 0$. -/
@[expose] noncomputable def varSubgradient (Fh : ℝ → ℝ) (σ α lam μ C t : ℝ) : ℝ :=
  if t < 0 then 1
  else if t = 0 then 1 - α⁻¹ * C * Fh (Real.sqrt (μ * α * σ ^ 2 / lam))
  else 1 - α⁻¹ * Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t))

lemma varSubgradient_def (Fh : ℝ → ℝ) (σ α lam μ C t : ℝ) :
    varSubgradient Fh σ α lam μ C t =
      if t < 0 then 1
      else if t = 0 then 1 - α⁻¹ * C * Fh (Real.sqrt (μ * α * σ ^ 2 / lam))
      else 1 - α⁻¹ * Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t)) := rfl

@[simp, grind =]
lemma varSubgradient_apply (Fh : ℝ → ℝ) (σ α lam μ C t : ℝ) :
    varSubgradient Fh σ α lam μ C t =
      if t < 0 then 1
      else if t = 0 then 1 - α⁻¹ * C * Fh (Real.sqrt (μ * α * σ ^ 2 / lam))
      else 1 - α⁻¹ * Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t)) := rfl

theorem varSubgradient_of_neg (Fh : ℝ → ℝ) (σ α lam μ C : ℝ) {t : ℝ} (ht : t < 0) :
    varSubgradient Fh σ α lam μ C t = 1 := by simp [varSubgradient_apply, ht]

theorem varSubgradient_zero (Fh : ℝ → ℝ) (σ α lam μ C : ℝ) :
    varSubgradient Fh σ α lam μ C 0 =
      1 - α⁻¹ * C * Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) := by simp [varSubgradient_apply]

theorem varSubgradient_of_pos (Fh : ℝ → ℝ) (σ α lam μ C : ℝ) {t : ℝ} (ht : 0 < t) :
    varSubgradient Fh σ α lam μ C t =
      1 - α⁻¹ * Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t)) := by
  have h1 : ¬ t < 0 := not_lt.mpr ht.le
  have h2 : ¬ t = 0 := ht.ne'
  rw [varSubgradient_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]

/-- For any monotone nonnegative CDF `Fh`, $\alpha > 0$, $\lambda \ge 0$, $\mu \ge 0$, and
$C \in [0, 1]$, `varSubgradient Fh σ α lam μ C` is antitone on $\mathbb{R}$. -/
theorem antitone_varSubgradient {Fh : ℝ → ℝ} (hFh_mono : Monotone Fh)
    (hFh_nonneg : ∀ x, 0 ≤ Fh x) {σ α lam μ C : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hμ : 0 ≤ μ) (hC : C ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (varSubgradient Fh σ α lam μ C) := by
  intro t₁ t₂ hle
  have hα_inv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  have hcoeff : 0 ≤ μ * α * σ ^ 2 / lam :=
    div_nonneg (mul_nonneg (mul_nonneg hμ hα.le) (sq_nonneg σ)) hlam
  rcases lt_trichotomy t₁ 0 with ht₁_neg | rfl | ht₁_pos
  · rw [varSubgradient_of_neg _ _ _ _ _ _ ht₁_neg, varSubgradient_apply]
    split_ifs
    · exact le_rfl
    · linarith [mul_nonneg (mul_nonneg hα_inv hC.1) (hFh_nonneg (Real.sqrt (μ * α * σ ^ 2 / lam)))]
    · linarith [mul_nonneg hα_inv (hFh_nonneg (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t₂)))]
  · rcases hle.eq_or_lt with h0 | ht₂_pos
    · rw [← h0]
    · rw [varSubgradient_zero, varSubgradient_of_pos _ _ _ _ _ _ ht₂_pos]
      have h1 : C * Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) ≤
          1 * Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) :=
        mul_le_mul_of_nonneg_right hC.2 (hFh_nonneg _)
      have h2 : Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) ≤
          Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t₂)) :=
        hFh_mono (Real.sqrt_le_sqrt (le_mul_of_one_le_right hcoeff (Real.one_le_exp ht₂_pos.le)))
      have h3 : α⁻¹ * C * Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) ≤
          α⁻¹ * Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t₂)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hα_inv
      linarith
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le hle
    rw [varSubgradient_of_pos _ _ _ _ _ _ ht₁_pos, varSubgradient_of_pos _ _ _ _ _ _ ht₂_pos]
    have hFh_le : Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t₁)) ≤
        Fh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t₂)) :=
      hFh_mono (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hcoeff))
    linarith [mul_le_mul_of_nonneg_left hFh_le hα_inv]

/-- For any CDF `Fh` taking values in $[0, 1]$, $C \in [0, 1]$, and $\alpha > 0$,
`varSubgradient Fh σ α lam μ C t` lies in $[1 - \alpha^{-1}, 1]$. -/
theorem varSubgradient_mem_Icc {Fh : ℝ → ℝ} (hFh : ∀ x, Fh x ∈ Set.Icc (0 : ℝ) 1)
    {C : ℝ} (hC : C ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) (σ lam μ t : ℝ) :
    varSubgradient Fh σ α lam μ C t ∈ Set.Icc (1 - α⁻¹) 1 := by
  have hα_inv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  rw [varSubgradient_apply]
  split_ifs
  · exact ⟨by linarith, le_rfl⟩
  · have hF := hFh (Real.sqrt (μ * α * σ ^ 2 / lam))
    have hCF1 : C * Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) ≤ 1 := by
      nlinarith [hC.1, hC.2, hF.1, hF.2]
    have hmul0 := mul_nonneg hα_inv (mul_nonneg hC.1 hF.1)
    have hmul1 := mul_le_mul_of_nonneg_left hCF1 hα_inv
    rw [mul_assoc]; exact ⟨by linarith, by linarith⟩
  · have hF := hFh (Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t))
    have hmul0 := mul_nonneg hα_inv hF.1
    have hmul1 := mul_le_mul_of_nonneg_left hF.2 hα_inv
    exact ⟨by linarith, by linarith⟩

/-- Zero-subgradient optimality characterization for `optimalVaRFromQuantile`: when $F_h$ is
monotone with $F_h(q) = \alpha$ at $q > 0$, some $C \in [0, 1]$ makes `varSubgradient` vanish at
`optimalVaRFromQuantile σ α lam μ q`. -/
theorem exists_varSubgradient_eq_zero_optimalVaRFromQuantile {Fh : ℝ → ℝ}
    (hFh_mono : Monotone Fh) {σ α lam μ q : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hlam : 0 < lam) (hμ : 0 < μ) (hq : 0 < q) (hFh_q : Fh q = α) :
    ∃ C ∈ Set.Icc (0 : ℝ) 1,
      varSubgradient Fh σ α lam μ C (optimalVaRFromQuantile σ α lam μ q) = 0 := by
  set A : ℝ := lam / (μ * α * σ ^ 2) * q ^ 2
  have hA_pos : 0 < A := by positivity
  have hA_cancel : μ * α * σ ^ 2 / lam * A = q ^ 2 := by
    dsimp [A]; have : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'; field_simp
  rcases lt_or_ge 0 (Real.log A) with hlog_pos | hlog_le
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have ht : optimalVaRFromQuantile σ α lam μ q = Real.log A := max_eq_left hlog_pos.le
    rw [ht, varSubgradient_of_pos _ _ _ _ _ _ hlog_pos, Real.exp_log hA_pos, hA_cancel,
      Real.sqrt_sq hq.le, hFh_q, inv_mul_cancel₀ hα.ne', sub_self]
  · have hA_le : A ≤ 1 := by
      have := (Real.log_le_iff_le_exp hA_pos).mp hlog_le
      rwa [Real.exp_zero] at this
    have hq_sq_le : q ^ 2 ≤ μ * α * σ ^ 2 / lam := by
      calc q ^ 2 = μ * α * σ ^ 2 / lam * A := hA_cancel.symm
      _ ≤ μ * α * σ ^ 2 / lam * 1 := mul_le_mul_of_nonneg_left hA_le (by positivity)
      _ = μ * α * σ ^ 2 / lam := mul_one _
    have hq_le : q ≤ Real.sqrt (μ * α * σ ^ 2 / lam) := by
      calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq.le).symm
      _ ≤ Real.sqrt (μ * α * σ ^ 2 / lam) := Real.sqrt_le_sqrt hq_sq_le
    have hF_ge : α ≤ Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) := by
      calc α = Fh q := hFh_q.symm
        _ ≤ Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) := hFh_mono hq_le
    have hF_pos : 0 < Fh (Real.sqrt (μ * α * σ ^ 2 / lam)) := hα.trans_le hF_ge
    refine ⟨α / Fh (Real.sqrt (μ * α * σ ^ 2 / lam)),
      ⟨div_nonneg hα.le hF_pos.le, div_le_one_of_le₀ hF_ge hF_pos.le⟩, ?_⟩
    have ht : optimalVaRFromQuantile σ α lam μ q = 0 := max_eq_right hlog_le
    rw [ht, varSubgradient_zero, mul_assoc, div_mul_cancel₀ _ hF_pos.ne',
      inv_mul_cancel₀ hα.ne', sub_self]

/-- Measure-theoretic zero-subgradient optimality on canonical `Measure ℝ`:
when `cdf μFading` is continuous, $\alpha \in (0, 1)$, and `0 < μFading.quantile α`, there exists
$C \in [0, 1]$ such that `varSubgradient (cdf μFading)` vanishes at `optimalVaR μFading σ α lam μ`.
-/
theorem exists_varSubgradient_cdf_eq_zero_optimalVaR (μFading : Measure ℝ)
    (hcont : Continuous (cdf μFading)) {σ α lam μ : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hμ : 0 < μ)
    (hq : 0 < μFading.quantile α) :
    ∃ C ∈ Set.Icc (0 : ℝ) 1,
      varSubgradient (cdf μFading) σ α lam μ C (optimalVaR μFading σ α lam μ) = 0 :=
  exists_varSubgradient_eq_zero_optimalVaRFromQuantile (monotone_cdf μFading) hσ hα.1 hlam hμ hq
    (Measure.cdf_quantile μFading hcont hα.1 hα.2)

/-- Uncapped fixed-policy $t$-subproblem objective
$t - \frac{1}{\alpha} \mathbb{E}[(t - r(p^{\mathrm{wf}}(h), h))_+] -
\frac{\mu}{\lambda} \mathbb{E}[p^{\mathrm{wf}}(h)]$. -/
@[expose] noncomputable def fixedWaterfillingSubproblemObj
    (μFading : Measure ℝ) (σ α lam μ t : ℝ) : ℝ :=
  cvarRewardAux μFading α (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)) t -
    (μ / lam) * ∫ h, waterfillingPower σ h α lam μ ∂μFading

lemma fixedWaterfillingSubproblemObj_def (μFading : Measure ℝ) (σ α lam μ t : ℝ) :
    fixedWaterfillingSubproblemObj μFading σ α lam μ t =
      cvarRewardAux μFading α (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)) t -
        (μ / lam) * ∫ h, waterfillingPower σ h α lam μ ∂μFading := rfl

@[simp, grind =]
lemma fixedWaterfillingSubproblemObj_apply (μFading : Measure ℝ) (σ α lam μ t : ℝ) :
    fixedWaterfillingSubproblemObj μFading σ α lam μ t =
      cvarRewardAux μFading α (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)) t -
        (μ / lam) * ∫ h, waterfillingPower σ h α lam μ ∂μFading := rfl

/-- For $r \ge 0$ and nonnegative fading $h \ge 0$, the uncapped waterfilling rate satisfies
$r(p^{\mathrm{wf}}(h), h) \le r \iff h \le \sqrt{\frac{\mu \alpha \sigma^2}{\lambda} e^r}$. -/
theorem instRate_waterfillingPower_le_iff {σ h α lam μ r : ℝ}
    (hσ : 0 < σ) (hh : 0 ≤ h) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ) (hr0 : 0 ≤ r) :
    instRate σ h (waterfillingPower σ h α lam μ) ≤ r ↔
      h ≤ Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp r) := by
  have hrt : r < max (r + 1) 0 := lt_of_lt_of_le (lt_add_one r) (le_max_left _ _)
  rw [← instRate_optimalPolicyFormula_le_iff hσ hh hα hlam hμ hr0 hrt,
    instRate_optimalPolicyFormula_eq_min_optimalVaRFromQuantile hσ.ne' hα.le hlam.le hμ.le,
    instRate_waterfillingPower_eq_optimalVaRFromQuantile hσ.ne' hα.le hlam.le hμ.le,
    min_le_iff, or_iff_left (not_le.mpr hrt)]

private lemma integrable_max_sub_instRate_waterfillingPower (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (σ α lam μ t : ℝ) :
    Integrable (fun h ↦ max (t - instRate σ h (waterfillingPower σ h α lam μ)) 0) μFading := by
  have hmeas : AEMeasurable
      (fun h ↦ max (t - instRate σ h (waterfillingPower σ h α lam μ)) 0) μFading := by
    refine Measurable.aemeasurable ?_; simp_rw [instRate_apply, waterfillingPower_apply]; fun_prop
  refine Integrable.of_mem_Icc 0 (max t 0) hmeas (ae_of_all _ fun h ↦ ⟨le_max_right _ _, ?_⟩)
  have hrate_nn := instRate_nonneg σ h (waterfillingPower_nonneg σ h α lam μ)
  exact max_le ((sub_le_self t hrate_nn).trans (le_max_left t 0)) (le_max_right t 0)

/-- **Concave supergradient inequality for the uncapped waterfilling CV@R threshold objective**:
`varSubgradient (cdf μFading) σ α lam μ C t` is a concave supergradient of
$t \mapsto t - \frac{1}{\alpha} \mathbb{E}[(t - r(p^{\mathrm{wf}}(h), h))_+]$ at
$t \in \mathbb{R}$. -/
theorem cvarRewardAux_waterfilling_le_add_varSubgradient_mul (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    {σ α lam μ C : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ)
    (hC : C ∈ Set.Icc (0 : ℝ) 1) (t t' : ℝ) :
    cvarRewardAux μFading α (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)) t' ≤
      cvarRewardAux μFading α (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)) t +
        varSubgradient (cdf μFading) σ α lam μ C t * (t' - t) := by
  set R : ℝ → ℝ := fun h ↦ instRate σ h (waterfillingPower σ h α lam μ)
  have hR_nn : ∀ h, 0 ≤ R h := fun h ↦ instRate_nonneg σ h (waterfillingPower_nonneg σ h α lam μ)
  have hα_inv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  have hae : ∀ᵐ h ∂μFading, 0 ≤ h := by
    rw [ae_iff]; have hset : {h : ℝ | ¬ 0 ≤ h} = Set.Iio 0 := by ext h; simp
    rw [hset, hsupp]
  have hint_t := integrable_max_sub_instRate_waterfillingPower μFading σ α lam μ t
  have hint_t' := integrable_max_sub_instRate_waterfillingPower μFading σ α lam μ t'
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [varSubgradient_of_neg _ _ _ _ _ _ ht_neg, cvarRewardAux_apply, cvarRewardAux_apply]
    have hzero : (fun h ↦ max (t - R h) 0) = fun _ ↦ 0 := by
      ext h; exact max_eq_right (by linarith [hR_nn h])
    rw [hzero, integral_zero, mul_zero, sub_zero]
    have hmul_nn : 0 ≤ α⁻¹ * ∫ h, max (t' - R h) 0 ∂μFading :=
      mul_nonneg hα_inv (integral_nonneg fun _ ↦ le_max_right _ _)
    linarith
  · rw [varSubgradient_zero, cvarRewardAux_apply, cvarRewardAux_apply, sub_zero]
    have hzero : (fun h ↦ max (0 - R h) 0) = fun _ ↦ 0 := by
      ext h; exact max_eq_right (by linarith [hR_nn h])
    rw [hzero, integral_zero, mul_zero, sub_zero, zero_add]
    set b0 : ℝ := Real.sqrt (μ * α * σ ^ 2 / lam)
    have hind_int : Integrable ((Set.Iic b0).indicator fun _ ↦ C * t') μFading :=
      (integrable_const (C * t')).indicator measurableSet_Iic
    have hmono : ((Set.Iic b0).indicator fun _ ↦ C * t') ≤ᵐ[μFading]
        fun h ↦ max (t' - R h) 0 := by
      filter_upwards [hae] with h hh
      by_cases hmem : h ∈ Set.Iic b0
      · rw [Set.indicator_of_mem hmem]
        have hiff := instRate_waterfillingPower_le_iff hσ hh hα hlam hμ le_rfl
        rw [Real.exp_zero, mul_one] at hiff
        have hR0 : R h = 0 := le_antisymm (hiff.mpr hmem) (hR_nn h)
        rw [hR0, sub_zero]
        rcases le_or_gt 0 t' with ht' | ht'
        · exact (mul_le_of_le_one_left ht' hC.2).trans (le_max_left t' 0)
        · exact (mul_nonpos_of_nonneg_of_nonpos hC.1 ht'.le).trans (le_max_right t' 0)
      · rw [Set.indicator_of_notMem hmem]; exact le_max_right _ _
    have hint_le := integral_mono_ae hind_int hint_t' hmono
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, ← cdf_eq_real] at hint_le
    linarith [mul_le_mul_of_nonneg_left hint_le hα_inv]
  · rw [varSubgradient_of_pos _ _ _ _ _ _ ht_pos, cvarRewardAux_apply, cvarRewardAux_apply]
    set bt : ℝ := Real.sqrt (μ * α * σ ^ 2 / lam * Real.exp t)
    have hind_int : Integrable ((Set.Iic bt).indicator fun _ ↦ t' - t) μFading :=
      (integrable_const (t' - t)).indicator measurableSet_Iic
    have hmono :
        (fun h ↦ max (t - R h) 0 + (Set.Iic bt).indicator (fun _ ↦ t' - t) h) ≤ᵐ[μFading]
          fun h ↦ max (t' - R h) 0 := by
      filter_upwards [hae] with h hh
      have hiff := instRate_waterfillingPower_le_iff hσ hh hα hlam hμ ht_pos.le
      by_cases hmem : h ∈ Set.Iic bt
      · rw [Set.indicator_of_mem hmem, max_eq_left (sub_nonneg.mpr (hiff.mpr hmem))]
        have : t - R h + (t' - t) = t' - R h := by ring
        rw [this]; exact le_max_left _ _
      · rw [Set.indicator_of_notMem hmem, add_zero]
        have hgt_t : t < R h := not_le.mp fun hle ↦ hmem (hiff.mp hle)
        rw [max_eq_right (sub_nonpos.mpr hgt_t.le)]; exact le_max_right _ _
    have hint_le : ∫ h, (max (t - R h) 0 + (Set.Iic bt).indicator (fun _ ↦ t' - t) h) ∂μFading ≤
        ∫ h, max (t' - R h) 0 ∂μFading := integral_mono_ae (hint_t.add hind_int) hint_t' hmono
    rw [integral_add hint_t hind_int, integral_indicator_const _ measurableSet_Iic,
      smul_eq_mul, ← cdf_eq_real] at hint_le
    linarith [mul_le_mul_of_nonneg_left hint_le hα_inv]

/-- **Concave supergradient inequality for `fixedWaterfillingSubproblemObj`**:
`varSubgradient (cdf μFading) σ α lam μ C t` is a concave supergradient of
`fixedWaterfillingSubproblemObj μFading σ α lam μ` at $t \in \mathbb{R}$. -/
theorem fixedWaterfillingSubproblemObj_le_add_varSubgradient_mul (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    {σ α lam μ C : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ)
    (hC : C ∈ Set.Icc (0 : ℝ) 1) (t t' : ℝ) :
    fixedWaterfillingSubproblemObj μFading σ α lam μ t' ≤
      fixedWaterfillingSubproblemObj μFading σ α lam μ t +
        varSubgradient (cdf μFading) σ α lam μ C t * (t' - t) := by
  rw [fixedWaterfillingSubproblemObj_apply, fixedWaterfillingSubproblemObj_apply]
  linarith [cvarRewardAux_waterfilling_le_add_varSubgradient_mul μFading hsupp
    hσ hα hlam hμ hC t t']

/-- Any threshold $t \in \mathbb{R}$ at which `varSubgradient (cdf μFading) σ α lam μ C t = 0`
for some $C \in [0, 1]$ globally maximizes the uncapped waterfilling CV@R threshold objective on
$\mathbb{R}$. -/
theorem isMaxOn_cvarRewardAux_waterfilling_of_varSubgradient_eq_zero (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    {σ α lam μ C t : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ)
    (hC : C ∈ Set.Icc (0 : ℝ) 1)
    (hzero : varSubgradient (cdf μFading) σ α lam μ C t = 0) :
    IsMaxOn (cvarRewardAux μFading α
      (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ))) Set.univ t := by
  intro t' _
  have hle := cvarRewardAux_waterfilling_le_add_varSubgradient_mul μFading hsupp
    hσ hα hlam hμ hC t t'
  rw [hzero, zero_mul, add_zero] at hle
  exact hle

/-- Any threshold $t \in \mathbb{R}$ at which `varSubgradient (cdf μFading) σ α lam μ C t = 0`
for some $C \in [0, 1]$ globally maximizes `fixedWaterfillingSubproblemObj μFading σ α lam μ`
on $\mathbb{R}$. -/
theorem isMaxOn_fixedWaterfillingSubproblemObj_of_varSubgradient_eq_zero (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    {σ α lam μ C t : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hlam : 0 < lam) (hμ : 0 < μ)
    (hC : C ∈ Set.Icc (0 : ℝ) 1)
    (hzero : varSubgradient (cdf μFading) σ α lam μ C t = 0) :
    IsMaxOn (fixedWaterfillingSubproblemObj μFading σ α lam μ) Set.univ t := by
  intro t' _
  have hle := fixedWaterfillingSubproblemObj_le_add_varSubgradient_mul μFading hsupp
    hσ hα hlam hμ hC t t'
  rw [hzero, zero_mul, add_zero] at hle
  exact hle

/-- **Global optimality of `optimalVaR` for the uncapped waterfilling CV@R objective**:
under `[IsProbabilityMeasure μFading]`, `μFading (Set.Iio 0) = 0`, continuous CDF,
$\alpha \in (0, 1)$, and `0 < μFading.quantile α`, `optimalVaR μFading σ α lam μ` globally maximizes
$t \mapsto t - \frac{1}{\alpha}\mathbb{E}[(t - r(p^{\mathrm{wf}}(h), h))_+]$ on $\mathbb{R}$. -/
theorem isMaxOn_cvarRewardAux_waterfilling_optimalVaR (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    (hcont : Continuous (cdf μFading)) {σ α lam μ : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hμ : 0 < μ)
    (hq : 0 < μFading.quantile α) :
    IsMaxOn (cvarRewardAux μFading α
      (fun h ↦ instRate σ h (waterfillingPower σ h α lam μ))) Set.univ
      (optimalVaR μFading σ α lam μ) := by
  rcases exists_varSubgradient_cdf_eq_zero_optimalVaR μFading hcont hσ hα hlam hμ hq with
    ⟨C, hC, hzero⟩
  exact isMaxOn_cvarRewardAux_waterfilling_of_varSubgradient_eq_zero μFading hsupp
    hσ hα.1 hlam hμ hC hzero

/-- **Global optimality of `optimalVaR` for the fixed-policy objective
`fixedWaterfillingSubproblemObj`**: under the same hypotheses, `optimalVaR μFading σ α lam μ`
globally maximizes `fixedWaterfillingSubproblemObj μFading σ α lam μ` over $\mathbb{R}$. -/
theorem isMaxOn_fixedWaterfillingSubproblemObj_optimalVaR (μFading : Measure ℝ)
    [IsProbabilityMeasure μFading] (hsupp : μFading (Set.Iio 0) = 0)
    (hcont : Continuous (cdf μFading)) {σ α lam μ : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hμ : 0 < μ)
    (hq : 0 < μFading.quantile α) :
    IsMaxOn (fixedWaterfillingSubproblemObj μFading σ α lam μ) Set.univ
      (optimalVaR μFading σ α lam μ) := by
  rcases exists_varSubgradient_cdf_eq_zero_optimalVaR μFading hcont hσ hα hlam hμ hq with
    ⟨C, hC, hzero⟩
  exact isMaxOn_fixedWaterfillingSubproblemObj_of_varSubgradient_eq_zero μFading hsupp
    hσ hα.1 hlam hμ hC hzero

end Papers.arxiv_2312_01251
