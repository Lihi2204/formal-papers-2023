module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13461.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.Compact

/-!
# Optimal Allocation and Risk-Volatility Phase Diagram for the Two-Armed Bandit

This module formalizes Section 4 (`BAND_MR.tex:900-1114`) of Max-Olivier Hongler and Renaud Rivier,
*An exact bandit model for the risk-volatility tradeoff* (`arXiv:2311.13461v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We compare a pure Gaussian Brownian arm $\mathrm{d}X_t^{(1)} = \sigma_1\,\mathrm{d}W_t^{(1)}$
against a non-Gaussian dynamic mean-preserving spread (DMPS) arm
$\mathrm{d}X_t^{(2)} = \sigma_2 \sqrt{2\Gamma}\tanh\left(\frac{\sqrt{2\Gamma}}{\sigma_2}
X_t^{(2)}\right)\mathrm{d}t + \sigma_2\,\mathrm{d}W_t^{(2)}$, establishing the state-dependent
allocation thresholds in the mixed regime together with global dominance outside the mixed regime
and risk-volatility reversals across the phase diagram.

## Main declarations

* `gittinsIndexDiff`, `bmRateB0`, `dmpsWeightRatioY`, `regimeRatioK`,
  `SatisfiesMixedAllocationRegime`: index difference $\Delta(x) = M^{(2)}(x) - M^{(1)}(x)$,
  wave-numbers, DMPS weight ratio $y(x)$, parameter $K$, and mixed-allocation regime predicate.
* `satisfiesMixedAllocationRegime_iff_rates`, `dmps_rate_sq_reciprocal`,
  `dmpsRhoMinus_eq_div_one_add_weightRatio`, `dmpsRhoPlus_eq_weightRatio_mul_rhoMinus`,
  `dmpsRhoMinus_add_dmpsRhoPlus`, `gittinsIndexDiff_eq_quad_diff`: wave-number equivalence,
  reciprocal rate identity, DMPS weight identities, and quadrature difference formula.
* `laplace_quad_eq_mul_integral`, `laplace_quad_eq_add_deriv_integral`,
  `dmpsQuadPlus_eq_add_deriv_integral`, `dmpsQuadMinus_eq_add_deriv_integral`,
  `mul_bmGittinsFormula_eq_add_deriv_integral`, `mul_gittinsIndexDiff_eq_deriv_integral`,
  `deriv_reward_integral_pos`: change of variables, integration by parts, exponential kernel
  representation of $\alpha \Delta(x)$, and strict positivity of weighted derivative integrals.
* `kernel_ratio_eq_mvt`, `kernel_ratio_lt_one_add_regimeRatioK`,
  `one_add_regimeRatioK_mul_exp_le_kernel_ratio`, `upperAllocationThreshold`,
  `bmGittinsFormula_lt_dmps_of_ge_upperThreshold`, `exists_lowerAllocationThreshold`,
  `optimal_allocation_thresholds`: Mean Value Theorem kernel bounds, explicit upper threshold
  $x_+$, existence of lower threshold $x_-$, and main two-threshold optimal allocation theorem.
* `bm_dominates_below_mixed_regime`, `dmps_dominates_above_mixed_regime`,
  `bmGittinsFormula_strictMono_sigma`, `dmpsGittinsFormula_zero_spread`, `twoArmGittinsIndex`,
  `mixed_regime_subregion_b1_nonempty`, `mixed_regime_subregion_b2_nonempty`,
  `risk_volatility_reversal_b1`, `risk_volatility_reversal_b2`,
  `mul_gittinsIndexDiff_le_regimeRatioK_integral`: complete phase-diagram regimes, Gaussian
  volatility monotonicity, risk-volatility reversals, and upper bound on $\alpha \Delta(x)$.

## Source correspondence

* `BAND_MR.tex:905-940` (`\label{OPTALOC}`, `\label{DIAGRA}`): `SatisfiesMixedAllocationRegime`,
  `optimal_allocation_thresholds`.
* `BAND_MR.tex:943-954` (`\label{FIGURE1}`): `bm_dominates_below_mixed_regime`,
  `dmps_dominates_above_mixed_regime`, `bmGittinsFormula_strictMono_sigma`,
  `dmpsGittinsFormula_zero_spread`, `mixed_regime_subregion_b1_nonempty`,
  `mixed_regime_subregion_b2_nonempty`, `risk_volatility_reversal_b1`,
  `risk_volatility_reversal_b2`.
* `BAND_MR.tex:958-1005` (`\label{DELTAbis}`): `gittinsIndexDiff`, `bmRateB0`, `dmpsWeightRatioY`,
  `satisfiesMixedAllocationRegime_iff_rates`, `dmps_rate_sq_reciprocal`,
  `dmpsRhoMinus_eq_div_one_add_weightRatio`, `dmpsRhoPlus_eq_weightRatio_mul_rhoMinus`,
  `dmpsRhoMinus_add_dmpsRhoPlus`, `gittinsIndexDiff_eq_quad_diff`.
* `BAND_MR.tex:1006-1036` (`\label{RELSET}`, `\label{DELTA1}`): `laplace_quad_eq_mul_integral`,
  `laplace_quad_eq_add_deriv_integral`, `dmpsQuadPlus_eq_add_deriv_integral`,
  `dmpsQuadMinus_eq_add_deriv_integral`, `mul_bmGittinsFormula_eq_add_deriv_integral`,
  `mul_gittinsIndexDiff_eq_deriv_integral`.
* `BAND_MR.tex:1041-1076, 1093-1102` (`\label{paramK}`, `\label{MEANVALUETHM}`): `regimeRatioK`,
  `kernel_ratio_eq_mvt`, `kernel_ratio_lt_one_add_regimeRatioK`,
  `one_add_regimeRatioK_mul_exp_le_kernel_ratio`, `upperAllocationThreshold`,
  `bmGittinsFormula_lt_dmps_of_ge_upperThreshold`, `exists_lowerAllocationThreshold`,
  `mul_gittinsIndexDiff_le_regimeRatioK_integral`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Two-armed bandit index difference and parameter regime -/

/-- Difference $\Delta(x) = M^{(2)}(x) - M^{(1)}(x)$ between the non-Gaussian DMPS Gittins index
with volatility $\sigma_2$ and spread $\Gamma$ and the pure Brownian Gittins index with volatility
$\sigma_1$. -/
noncomputable def gittinsIndexDiff (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  dmpsGittinsFormula σ₂ α Γ h x - bmGittinsFormula σ₁ α h x

theorem gittinsIndexDiff_def (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) :
    gittinsIndexDiff σ₁ σ₂ α Γ h =
      fun x ↦ dmpsGittinsFormula σ₂ α Γ h x - bmGittinsFormula σ₁ α h x := rfl

@[simp, grind =]
theorem gittinsIndexDiff_apply (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    gittinsIndexDiff σ₁ σ₂ α Γ h x =
      dmpsGittinsFormula σ₂ α Γ h x - bmGittinsFormula σ₁ α h x := rfl

/-- Spatial decay wave-number $B_0 = \frac{\sqrt{2\alpha}}{\sigma_1}$ of the pure Brownian motion
bandit arm. -/
noncomputable def bmRateB0 (σ₁ α : ℝ) : ℝ :=
  Real.sqrt (2 * α) / σ₁

@[simp, grind =]
theorem bmRateB0_apply (σ₁ α : ℝ) : bmRateB0 σ₁ α = Real.sqrt (2 * α) / σ₁ := rfl

/-- State-dependent DMPS weight ratio
$y(x) = \frac{\sigma_2^2 (B - A)^2}{2\alpha} e^{-2 A x}$. -/
noncomputable def dmpsWeightRatioY (σ₂ α Γ x : ℝ) : ℝ :=
  (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 / (2 * α)) *
    Real.exp (-2 * dmpsRateA σ₂ Γ * x)

theorem dmpsWeightRatioY_def (σ₂ α Γ : ℝ) :
    dmpsWeightRatioY σ₂ α Γ = fun x ↦
      (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 / (2 * α)) *
        Real.exp (-2 * dmpsRateA σ₂ Γ * x) := rfl

@[simp, grind =]
theorem dmpsWeightRatioY_apply (σ₂ α Γ x : ℝ) :
    dmpsWeightRatioY σ₂ α Γ x =
      (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 / (2 * α)) *
        Real.exp (-2 * dmpsRateA σ₂ Γ * x) := rfl

/-- Dimensionless transition ratio $K = \frac{(B + A) - B_0}{B_0 - (B - A)}$ governing the
mixed-allocation phase boundaries. -/
noncomputable def regimeRatioK (σ₁ σ₂ α Γ : ℝ) : ℝ :=
  (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ - bmRateB0 σ₁ α) /
    (bmRateB0 σ₁ α - (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ))

@[simp, grind =]
theorem regimeRatioK_apply (σ₁ σ₂ α Γ : ℝ) :
    regimeRatioK σ₁ σ₂ α Γ =
      (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ - bmRateB0 σ₁ α) /
        (bmRateB0 σ₁ α - (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ)) := rfl

/-- Parameter regime
$\sqrt{1 + \frac{\Gamma}{\alpha}} - \sqrt{\frac{\Gamma}{\alpha}} < \frac{\sigma_2}{\sigma_1} <
\sqrt{1 + \frac{\Gamma}{\alpha}} + \sqrt{\frac{\Gamma}{\alpha}}$ under which optimal allocation
between the Brownian arm and the DMPS arm switches across state thresholds. -/
def SatisfiesMixedAllocationRegime (σ₁ σ₂ α Γ : ℝ) : Prop :=
  Real.sqrt (1 + Γ / α) - Real.sqrt (Γ / α) < σ₂ / σ₁ ∧
    σ₂ / σ₁ < Real.sqrt (1 + Γ / α) + Real.sqrt (Γ / α)

theorem satisfiesMixedAllocationRegime_def (σ₁ σ₂ α Γ : ℝ) :
    SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ =
      (Real.sqrt (1 + Γ / α) - Real.sqrt (Γ / α) < σ₂ / σ₁ ∧
        σ₂ / σ₁ < Real.sqrt (1 + Γ / α) + Real.sqrt (Γ / α)) := rfl

@[simp, grind =]
theorem satisfiesMixedAllocationRegime_iff {σ₁ σ₂ α Γ : ℝ} :
    SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ ↔
      Real.sqrt (1 + Γ / α) - Real.sqrt (Γ / α) < σ₂ / σ₁ ∧
        σ₂ / σ₁ < Real.sqrt (1 + Γ / α) + Real.sqrt (Γ / α) := Iff.rfl

private lemma dmps_rate_mul_diff_sum {σ₂ α Γ : ℝ} (hσ₂ : σ₂ ≠ 0) (hα : 0 ≤ α) (hΓ : 0 ≤ Γ) :
    σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) =
      2 * α := by
  rw [dmpsRateB_apply, dmpsRateA_apply]
  have h1 : (Real.sqrt (2 * (α + Γ))) ^ 2 = 2 * (α + Γ) := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (2 * Γ)) ^ 2 = 2 * Γ := Real.sq_sqrt (by positivity)
  field_simp [hσ₂]
  linarith

private lemma dmpsRateA_pos {σ₂ Γ : ℝ} (hσ₂ : 0 < σ₂) (hΓ : 0 < Γ) : 0 < dmpsRateA σ₂ Γ := by
  rw [dmpsRateA_apply]; positivity

private lemma dmpsRateB_add_pos {σ₂ α Γ : ℝ} (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    0 < dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ := by
  rw [dmpsRateB_apply, dmpsRateA_apply]
  have hB : 0 < Real.sqrt (2 * (α + Γ)) / σ₂ := by positivity
  have hA : 0 ≤ Real.sqrt (2 * Γ) / σ₂ := by positivity
  linarith

private lemma dmpsRateB_sub_pos {σ₂ α Γ : ℝ} (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    0 < dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ := by
  have hprod := dmps_rate_mul_diff_sum hσ₂.ne' hα.le hΓ
  have hadd := dmpsRateB_add_pos hσ₂ hα hΓ
  have hpos : 0 < σ₂ ^ 2 * (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) := by positivity
  nlinarith

private lemma bmRateB0_pos {σ₁ α : ℝ} (hσ₁ : 0 < σ₁) (hα : 0 < α) : 0 < bmRateB0 σ₁ α := by
  rw [bmRateB0_apply]; positivity

private lemma sqrt_one_add_div_mul_sub {α Γ : ℝ} (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    (Real.sqrt (1 + Γ / α) + Real.sqrt (Γ / α)) *
        (Real.sqrt (1 + Γ / α) - Real.sqrt (Γ / α)) = 1 := by
  have h1 : (Real.sqrt (1 + Γ / α)) ^ 2 = 1 + Γ / α := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (Γ / α)) ^ 2 = Γ / α := Real.sq_sqrt (by positivity)
  nlinarith

private lemma dmpsRateB_eq_bmRateB0_mul {σ₂ α Γ : ℝ} (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    dmpsRateB σ₂ α Γ = (Real.sqrt (2 * α) / σ₂) * Real.sqrt (1 + Γ / α) := by
  have harg : 2 * (α + Γ) = (1 + Γ / α) * (2 * α) := by field_simp [hα.ne']
  rw [dmpsRateB_apply, harg, Real.sqrt_mul (by positivity : 0 ≤ 1 + Γ / α),
    mul_comm (Real.sqrt (1 + Γ / α)), ← div_mul_eq_mul_div]

private lemma dmpsRateA_eq_bmRateB0_mul {σ₂ α Γ : ℝ} (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    dmpsRateA σ₂ Γ = (Real.sqrt (2 * α) / σ₂) * Real.sqrt (Γ / α) := by
  have harg : 2 * Γ = (Γ / α) * (2 * α) := by field_simp [hα.ne']
  rw [dmpsRateA_apply, harg, Real.sqrt_mul (div_nonneg hΓ hα.le),
    mul_comm (Real.sqrt (Γ / α)), ← div_mul_eq_mul_div]

private lemma ratio_lt_iff_rate_sub_lt {σ₁ σ₂ α Γ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    Real.sqrt (1 + Γ / α) - Real.sqrt (Γ / α) < σ₂ / σ₁ ↔
      dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ < bmRateB0 σ₁ α := by
  rw [dmpsRateB_eq_bmRateB0_mul hα hΓ, dmpsRateA_eq_bmRateB0_mul hα hΓ, bmRateB0_apply]
  have hs : 0 < Real.sqrt (2 * α) := by positivity
  rw [← mul_sub, lt_div_iff₀ hσ₁, div_mul_eq_mul_div, div_lt_div_iff₀ hσ₂ hσ₁, mul_assoc]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hs, fun h ↦ lt_of_mul_lt_mul_left h hs.le⟩

private lemma ratio_gt_iff_lt_rate_add {σ₁ σ₂ α Γ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    σ₂ / σ₁ < Real.sqrt (1 + Γ / α) + Real.sqrt (Γ / α) ↔
      bmRateB0 σ₁ α < dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ := by
  rw [dmpsRateB_eq_bmRateB0_mul hα hΓ, dmpsRateA_eq_bmRateB0_mul hα hΓ, bmRateB0_apply]
  have hs : 0 < Real.sqrt (2 * α) := by positivity
  rw [← mul_add, div_lt_iff₀ hσ₁, div_mul_eq_mul_div, div_lt_div_iff₀ hσ₁ hσ₂, mul_assoc]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hs, fun h ↦ lt_of_mul_lt_mul_left h hs.le⟩

/-- Equivalence between the dimensionless volatility-ratio inequality defining
`SatisfiesMixedAllocationRegime` and the ordering $B - A < B_0 < B + A$ of the spatial exponential
decay rates. -/
theorem satisfiesMixedAllocationRegime_iff_rates {σ₁ σ₂ α Γ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 < Γ) :
    SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ ↔
      dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ < bmRateB0 σ₁ α ∧
        bmRateB0 σ₁ α < dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ := by
  rw [satisfiesMixedAllocationRegime_iff, ratio_lt_iff_rate_sub_lt hσ₁ hσ₂ hα hΓ.le,
    ratio_gt_iff_lt_rate_add hσ₁ hσ₂ hα hΓ.le]

/-- Reciprocal identity
$\frac{\sigma_2^2 (B - A)^2}{2\alpha} = \frac{2\alpha}{\sigma_2^2 (B + A)^2}$ relating the
negative-branch and positive-branch DMPS decay rates. -/
theorem dmps_rate_sq_reciprocal {σ₂ α Γ : ℝ} (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) :
    σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 / (2 * α) =
      (2 * α) / (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) ^ 2) := by
  have hprod := dmps_rate_mul_diff_sum hσ₂.ne' hα.le hΓ
  have hadd : dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ ≠ 0 := (dmpsRateB_add_pos hσ₂ hα hΓ).ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc
    σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 *
        (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) ^ 2)
      = (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) *
          (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ)) ^ 2 := by ring
    _ = 2 * α * (2 * α) := by rw [hprod]; ring

private lemma dmpsWeightRatioY_pos {σ₂ α Γ : ℝ} (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ)
    (x : ℝ) : 0 < dmpsWeightRatioY σ₂ α Γ x := by
  rw [dmpsWeightRatioY_apply]
  have hsub := dmpsRateB_sub_pos hσ₂ hα hΓ
  positivity

/-- Representation $\rho_-(x) = \frac{1/\alpha}{1 + y(x)}$ of the negative-branch DMPS weight in
terms of the state weight ratio $y(x)$. -/
theorem dmpsRhoMinus_eq_div_one_add_weightRatio {σ₂ α Γ : ℝ} (hα : α ≠ 0) (x : ℝ) :
    dmpsRhoMinus σ₂ α Γ x = (1 / α) / (1 + dmpsWeightRatioY σ₂ α Γ x) := by
  rw [dmpsRhoMinus_apply, dmpsWeightRatioY_apply]
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  field_simp [hα, h2α]

/-- Representation $\rho_+(x) = y(x)\,\rho_-(x)$ of the positive-branch DMPS weight in terms of
$y(x)$ and $\rho_-(x)$. -/
theorem dmpsRhoPlus_eq_weightRatio_mul_rhoMinus {σ₂ α Γ : ℝ}
    (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) (x : ℝ) :
    dmpsRhoPlus σ₂ α Γ x = dmpsWeightRatioY σ₂ α Γ x * dmpsRhoMinus σ₂ α Γ x := by
  rw [dmpsRhoMinus_eq_div_one_add_weightRatio hα.ne' x, dmpsRhoPlus_apply, dmpsWeightRatioY_apply,
    dmps_rate_sq_reciprocal hσ₂ hα hΓ,
    show -2 * dmpsRateA σ₂ Γ * x = -(2 * dmpsRateA σ₂ Γ * x) by ring, Real.exp_neg]
  have hadd_pos := dmpsRateB_add_pos hσ₂ hα hΓ
  have hden1 : σ₂ ^ 2 * (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) ^ 2 ≠ 0 := by positivity
  field_simp [hα.ne', hden1, (Real.exp_pos (2 * dmpsRateA σ₂ Γ * x)).ne']; ring

/-- Total weight normalization $\rho_-(x) + \rho_+(x) = \frac{1}{\alpha}$ for the DMPS Gittins
index weights. -/
theorem dmpsRhoMinus_add_dmpsRhoPlus {σ₂ α Γ : ℝ}
    (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) (x : ℝ) :
    dmpsRhoMinus σ₂ α Γ x + dmpsRhoPlus σ₂ α Γ x = 1 / α := by
  have hy_pos : 0 < dmpsWeightRatioY σ₂ α Γ x := dmpsWeightRatioY_pos hσ₂ hα hΓ x
  rw [dmpsRhoPlus_eq_weightRatio_mul_rhoMinus hσ₂ hα hΓ x,
    dmpsRhoMinus_eq_div_one_add_weightRatio hα.ne' x]
  field_simp [show 1 + dmpsWeightRatioY σ₂ α Γ x ≠ 0 by linarith]

/-- Quadrature difference decomposition
$\Delta(x) = \frac{1}{\alpha}\left[(S_-(x) - \alpha M^{(1)}(x)) - \frac{y(x)}{1 + y(x)}(S_-(x) -
S_+(x))\right]$ of the two-arm Gittins index difference. -/
theorem gittinsIndexDiff_eq_quad_diff {σ₁ σ₂ α Γ : ℝ}
    (hσ₂ : 0 < σ₂) (hα : 0 < α) (hΓ : 0 ≤ Γ) (h : ℝ → ℝ) (x : ℝ) :
    gittinsIndexDiff σ₁ σ₂ α Γ h x =
      (1 / α) * ((dmpsQuadMinus σ₂ α Γ h x - α * bmGittinsFormula σ₁ α h x) -
        (dmpsWeightRatioY σ₂ α Γ x / (1 + dmpsWeightRatioY σ₂ α Γ x)) *
          (dmpsQuadMinus σ₂ α Γ h x - dmpsQuadPlus σ₂ α Γ h x)) := by
  have hy_pos : 0 < dmpsWeightRatioY σ₂ α Γ x := dmpsWeightRatioY_pos hσ₂ hα hΓ x
  rw [gittinsIndexDiff_apply, dmpsGittinsFormula_apply,
    dmpsRhoPlus_eq_weightRatio_mul_rhoMinus hσ₂ hα hΓ x,
    dmpsRhoMinus_eq_div_one_add_weightRatio hα.ne' x]
  field_simp [hα.ne', show 1 + dmpsWeightRatioY σ₂ α Γ x ≠ 0 by linarith]
  ring

/-! ### 2. Integration by parts and exponential kernel representation -/

private lemma hasDerivAt_shift {h : ℝ → ℝ} (hdiff : Differentiable ℝ h) (x u : ℝ) :
    HasDerivAt (fun v ↦ h (x + v)) (deriv h (x + u)) u := by
  have h1 : HasDerivAt (fun v ↦ x + v) 1 u := (hasDerivAt_id u).const_add x
  have h2 := (hdiff (x + u)).hasDerivAt.comp u h1
  rwa [mul_one] at h2

private lemma setIntegral_Ioc_deriv_shift {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (x : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Ioc a b, deriv h (x + u) = h (x + b) - h (x + a) := by
  have hdiff : Differentiable ℝ h := (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.1
  have hcont_dh : Continuous (deriv h) :=
    (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.2.1.continuous
  have hdh_int : IntegrableOn (fun u ↦ deriv h (x + u)) (Ioc a b) volume :=
    (hcont_dh.comp (continuous_const.add continuous_id)).integrableOn_Ioc
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_shift hdiff x u)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hdh_int)

private lemma integrableOn_sub_pt {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    IntegrableOn (fun u ↦ f u - g u) s volume :=
  Integrable.congr (hf.sub hg) (Eventually.of_forall fun u ↦ Pi.sub_apply f g u)

private lemma integrableOn_reward_mul_exp {h : ℝ → ℝ} {α k K lam : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hlam : 0 < lam) (x : ℝ) :
    IntegrableOn (fun u ↦ h (x + u) * Real.exp (-lam * u)) (Ioi 0) volume := by
  set C := max |α * k| |α * K|
  refine ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).const_mul C).mono' ?_ ?_
  · exact ((hadm.continuous.comp (continuous_const.add continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hadm.abs_le (x + u)) (Real.exp_pos _).le

private lemma deriv_reward_abs_le {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) :
    ∃ M ≥ 0, ∀ y, |deriv h y| ≤ M := by
  have hbdd := (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.2.2.1
  rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
  rcases hbdd with ⟨R, hR⟩
  refine ⟨max R 0, le_max_right R 0, fun y ↦ ?_⟩
  have hy := hR ⟨y, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
  exact hy.trans (le_max_left R 0)

private lemma integrableOn_deriv_reward_mul_exp {h : ℝ → ℝ} {α k K lam : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hlam : 0 < lam) (x : ℝ) :
    IntegrableOn (fun u ↦ deriv h (x + u) * Real.exp (-lam * u)) (Ioi 0) volume := by
  rcases deriv_reward_abs_le hadm with ⟨M, _, hM⟩
  have hcont_deriv : Continuous (deriv h) :=
    (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.2.1.continuous
  refine ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).const_mul M).mono' ?_ ?_
  · exact ((hcont_deriv.comp (continuous_const.add continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM (x + u)) (Real.exp_pos _).le

private lemma integrableOn_deriv_dmps_kernel {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ)
    (x c₁ c₂ c₃ : ℝ) :
    IntegrableOn (fun u ↦ deriv h (x + u) *
      (c₁ * Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) +
        c₂ * Real.exp (-bmRateB0 σ₁ α * u) +
        c₃ * Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u))) (Ioi 0) volume := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  have h1 := (integrableOn_deriv_reward_mul_exp hadm
    (dmpsRateB_sub_pos hσ₂ hα hΓ) x).const_mul c₁
  have h2 := (integrableOn_deriv_reward_mul_exp hadm (bmRateB0_pos hσ₁ hα) x).const_mul c₂
  have h3 := (integrableOn_deriv_reward_mul_exp hadm
    (dmpsRateB_add_pos hσ₂ hα hΓ) x).const_mul c₃
  exact IntegrableOn.congr_fun ((h1.add h2).add h3)
    (fun u _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma tendsto_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ ↦ Real.exp (-r * u)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun u : ℝ ↦ -r * u) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop' hr)
  exact Real.tendsto_exp_atBot.comp hlin

/-- Linear rescaling identity
$\int_0^\infty h(x + z/\lambda) e^{-z}\,\mathrm{d}z = \lambda \int_0^\infty h(x + u)
e^{-\lambda u}\,\mathrm{d}u$ for any rate $\lambda > 0$. -/
theorem laplace_quad_eq_mul_integral (h : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ∫ z in Ioi (0 : ℝ), h (x + z / lam) * Real.exp (-z) =
      lam * ∫ u in Ioi (0 : ℝ), h (x + u) * Real.exp (-lam * u) := by
  let g : ℝ → ℝ := fun z ↦ h (x + z / lam) * Real.exp (-z)
  have hcov := integral_comp_mul_left_Ioi' g 0 hlam
  rw [mul_zero, smul_eq_mul] at hcov
  rw [← hcov]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  dsimp [g]
  rw [mul_div_cancel_left₀ u hlam.ne', neg_mul]

/-- Integration-by-parts identity
$\lambda \int_0^\infty h(x + u) e^{-\lambda u}\,\mathrm{d}u = h(x) + \int_0^\infty h'(x + u)
e^{-\lambda u}\,\mathrm{d}u$ for an admissible reward structure and any $\lambda > 0$. -/
theorem laplace_quad_eq_add_deriv_integral {h : ℝ → ℝ} {α k K lam : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hlam : 0 < lam) (x : ℝ) :
    lam * ∫ u in Ioi (0 : ℝ), h (x + u) * Real.exp (-lam * u) =
      h x + ∫ u in Ioi (0 : ℝ), deriv h (x + u) * Real.exp (-lam * u) := by
  have hdiff_h : Differentiable ℝ h := (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.1
  let F : ℝ → ℝ := fun u ↦ -h (x + u) * Real.exp (-lam * u)
  let F' : ℝ → ℝ := fun u ↦
    lam * (h (x + u) * Real.exp (-lam * u)) - deriv h (x + u) * Real.exp (-lam * u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (F' u) u := by
    intro u _
    have hh := (hasDerivAt_shift hdiff_h x u).neg
    have he : HasDerivAt (fun v ↦ Real.exp (-lam * v)) (-lam * Real.exp (-lam * u)) u := by
      convert ((hasDerivAt_id' u).const_mul (-lam)).exp using 1; ring
    convert hh.mul he using 1
    simp only [F', Pi.neg_apply]; ring
  have hint1 := (integrableOn_reward_mul_exp hadm hlam x).const_mul lam
  have hint2 := integrableOn_deriv_reward_mul_exp hadm hlam x
  have htend : Tendsto F atTop (𝓝 0) := by
    set C := max |α * k| |α * K|
    have hexp0 : Tendsto (fun u : ℝ ↦ C * Real.exp (-lam * u)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hlam).const_mul C
    refine squeeze_zero_norm (fun u ↦ ?_) hexp0
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hadm.abs_le (x + u)) (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_sub_pt hint1 hint2) htend
  have hF0 : (0 : ℝ) - F 0 = h x := by simp [F]
  rw [hF0] at hftc
  have hsub : ∫ u in Ioi (0 : ℝ), F' u =
      lam * (∫ u in Ioi (0 : ℝ), h (x + u) * Real.exp (-lam * u)) -
        ∫ u in Ioi (0 : ℝ), deriv h (x + u) * Real.exp (-lam * u) := by
    dsimp only [F']; rw [integral_sub hint1 hint2, integral_const_mul]
  linarith

/-- Integration-by-parts representation
$S_+(x) = (B + A)\int_0^\infty h(x + u) e^{-(B + A)u}\,\mathrm{d}u = h(x) + \int_0^\infty
h'(x + u) e^{-(B + A)u}\,\mathrm{d}u$ of the positive-branch DMPS quadrature. -/
theorem dmpsQuadPlus_eq_add_deriv_integral {h : ℝ → ℝ} {σ₂ α Γ k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ) (x : ℝ) :
    dmpsQuadPlus σ₂ α Γ h x =
      (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) *
        (∫ u in Ioi (0 : ℝ), h (x + u) *
          Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u)) ∧
      dmpsQuadPlus σ₂ α Γ h x =
        h x + ∫ u in Ioi (0 : ℝ), deriv h (x + u) *
          Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u) := by
  have hadd := dmpsRateB_add_pos hσ₂ (isAdmissibleRewardStructure_iff.mp hadm).1 hΓ
  have h1 : dmpsQuadPlus σ₂ α Γ h x =
      (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) *
        ∫ u in Ioi (0 : ℝ), h (x + u) *
          Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u) := by
    rw [dmpsQuadPlus_apply, laplace_quad_eq_mul_integral h hadd x]
  exact ⟨h1, h1.trans (laplace_quad_eq_add_deriv_integral hadm hadd x)⟩

/-- Integration-by-parts representation
$S_-(x) = (B - A)\int_0^\infty h(x + u) e^{-(B - A)u}\,\mathrm{d}u = h(x) + \int_0^\infty
h'(x + u) e^{-(B - A)u}\,\mathrm{d}u$ of the negative-branch DMPS quadrature. -/
theorem dmpsQuadMinus_eq_add_deriv_integral {h : ℝ → ℝ} {σ₂ α Γ k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ) (x : ℝ) :
    dmpsQuadMinus σ₂ α Γ h x =
      (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) *
        (∫ u in Ioi (0 : ℝ), h (x + u) *
          Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u)) ∧
      dmpsQuadMinus σ₂ α Γ h x =
        h x + ∫ u in Ioi (0 : ℝ), deriv h (x + u) *
          Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) := by
  have hsub := dmpsRateB_sub_pos hσ₂ (isAdmissibleRewardStructure_iff.mp hadm).1 hΓ
  have h1 : dmpsQuadMinus σ₂ α Γ h x =
      (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) *
        ∫ u in Ioi (0 : ℝ), h (x + u) *
          Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) := by
    rw [dmpsQuadMinus_apply, laplace_quad_eq_mul_integral h hsub x]
  exact ⟨h1, h1.trans (laplace_quad_eq_add_deriv_integral hadm hsub x)⟩

/-- Integration-by-parts representation
$\alpha M^{(1)}(x) = B_0 \int_0^\infty h(x + u) e^{-B_0 u}\,\mathrm{d}u = h(x) + \int_0^\infty
h'(x + u) e^{-B_0 u}\,\mathrm{d}u$ of the scaled Brownian Gittins index. -/
theorem mul_bmGittinsFormula_eq_add_deriv_integral {h : ℝ → ℝ} {σ₁ α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hσ₁ : 0 < σ₁) (x : ℝ) :
    α * bmGittinsFormula σ₁ α h x =
      bmRateB0 σ₁ α *
        (∫ u in Ioi (0 : ℝ), h (x + u) * Real.exp (-bmRateB0 σ₁ α * u)) ∧
      α * bmGittinsFormula σ₁ α h x =
        h x + ∫ u in Ioi (0 : ℝ), deriv h (x + u) * Real.exp (-bmRateB0 σ₁ α * u) := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  have hB0 := bmRateB0_pos hσ₁ hα
  have hbm : α * bmGittinsFormula σ₁ α h x =
      ∫ z in Ioi (0 : ℝ), h (x + z / bmRateB0 σ₁ α) * Real.exp (-z) := by
    rw [bmGittinsFormula_apply, bmRateB0_apply]
    have hmul : α * ((1 / α) *
        ∫ z in Ioi (0 : ℝ), h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z)) =
        ∫ z in Ioi (0 : ℝ), h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z) := by
      field_simp [hα.ne']
    rw [hmul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [div_div_eq_mul_div, mul_comm z σ₁]
  have h1 := hbm.trans (laplace_quad_eq_mul_integral h hB0 x)
  exact ⟨h1, h1.trans (laplace_quad_eq_add_deriv_integral hadm hB0 x)⟩

/-- Integral kernel representation
$\alpha \Delta(x) = \int_0^\infty h'(x + u)\left\{e^{-(B - A)u} - e^{-B_0 u} - \frac{y(x)}{1 +
y(x)}\left(e^{-(B - A)u} - e^{-(B + A)u}\right)\right\}\mathrm{d}u$ of the scaled Gittins index
difference. -/
theorem mul_gittinsIndexDiff_eq_deriv_integral {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ)
    (x : ℝ) :
    α * gittinsIndexDiff σ₁ σ₂ α Γ h x =
      ∫ u in Ioi (0 : ℝ), deriv h (x + u) *
        (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u) -
          (dmpsWeightRatioY σ₂ α Γ x / (1 + dmpsWeightRatioY σ₂ α Γ x)) *
            (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
              Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u))) := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  rw [gittinsIndexDiff_eq_quad_diff hσ₂ hα hΓ h x]
  have hmul : α * ((1 / α) * ((dmpsQuadMinus σ₂ α Γ h x - α * bmGittinsFormula σ₁ α h x) -
      (dmpsWeightRatioY σ₂ α Γ x / (1 + dmpsWeightRatioY σ₂ α Γ x)) *
        (dmpsQuadMinus σ₂ α Γ h x - dmpsQuadPlus σ₂ α Γ h x))) =
      (dmpsQuadMinus σ₂ α Γ h x - α * bmGittinsFormula σ₁ α h x) -
        (dmpsWeightRatioY σ₂ α Γ x / (1 + dmpsWeightRatioY σ₂ α Γ x)) *
          (dmpsQuadMinus σ₂ α Γ h x - dmpsQuadPlus σ₂ α Γ h x) := by
    field_simp [hα.ne']
  rw [hmul, (dmpsQuadMinus_eq_add_deriv_integral hadm hσ₂ hΓ x).2,
    (dmpsQuadPlus_eq_add_deriv_integral hadm hσ₂ hΓ x).2,
    (mul_bmGittinsFormula_eq_add_deriv_integral hadm hσ₁ x).2]
  set r := dmpsWeightRatioY σ₂ α Γ x / (1 + dmpsWeightRatioY σ₂ α Γ x)
  have hint_m := integrableOn_deriv_reward_mul_exp hadm (dmpsRateB_sub_pos hσ₂ hα hΓ) x
  have hint_p := integrableOn_deriv_reward_mul_exp hadm (dmpsRateB_add_pos hσ₂ hα hΓ) x
  have hint_0 := integrableOn_deriv_reward_mul_exp hadm (bmRateB0_pos hσ₁ hα) x
  rw [show ∀ Im Ip I0 : ℝ, (h x + Im - (h x + I0)) - r * (h x + Im - (h x + Ip)) =
    (Im - I0) - r * (Im - Ip) from fun _ _ _ ↦ by ring]
  rw [← integral_sub hint_m hint_0, ← integral_sub hint_m hint_p, ← integral_const_mul,
    ← integral_sub (integrableOn_sub_pt hint_m hint_0)
      ((integrableOn_sub_pt hint_m hint_p).const_mul r)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

/-- Strict positivity $\int_0^\infty h'(x + u) g(u)\,\mathrm{d}u > 0$ for any admissible reward
structure and any integrable weighting kernel $g$ that is continuous and strictly positive on
$(0, \infty)$. -/
theorem deriv_reward_integral_pos {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_pos : ∀ u > 0, 0 < g u) {x : ℝ}
    (hint : IntegrableOn (fun u ↦ deriv h (x + u) * g u) (Ioi 0) volume) :
    0 < ∫ u in Ioi (0 : ℝ), deriv h (x + u) * g u := by
  have hmono : StrictMono h := (isAdmissibleRewardStructure_iff.mp hadm).2.2.1
  have hcont_dh : Continuous (deriv h) :=
    (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.2.1.continuous
  have hsub_Icc : Icc (1 / 2 : ℝ) 1 ⊆ Ioi 0 := fun _ ⟨hu, _⟩ ↦ lt_of_lt_of_le (by norm_num) hu
  have hsub_Ioc : Ioc (1 / 2 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Icc_self.trans hsub_Icc
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, by norm_num⟩ (hg_cont.mono hsub_Icc)
  have hgu₀_pos : 0 < g u₀ := hg_pos u₀ (hsub_Icc hu₀_mem)
  have hdh_int : IntegrableOn (fun u ↦ deriv h (x + u)) (Ioc (1 / 2) 1) volume :=
    (hcont_dh.comp (continuous_const.add continuous_id)).integrableOn_Ioc
  have hlow : g u₀ * (h (x + 1) - h (x + 1 / 2)) ≤
      ∫ u in Ioc (1 / 2 : ℝ) 1, deriv h (x + u) * g u := by
    rw [← setIntegral_Ioc_deriv_shift hadm x (by norm_num : (1 / 2 : ℝ) ≤ 1), ← integral_const_mul]
    refine setIntegral_mono_on (hdh_int.const_mul (g u₀)) (hint.mono_set hsub_Ioc)
      measurableSet_Ioc fun u hu ↦ ?_
    have hge : g u₀ ≤ g u := hu₀_min (Ioc_subset_Icc_self hu)
    nlinarith [hadm.deriv_nonneg (x + u)]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u ↦ deriv h (x + u) * g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (hadm.deriv_nonneg (x + u)) (hg_pos u hu).le
  have hmono_set := setIntegral_mono_set hint hnn hsub_Ioc.eventuallySubset
  have hdiff_pos : 0 < h (x + 1) - h (x + 1 / 2) := sub_pos.mpr (hmono (by linarith))
  exact lt_of_lt_of_le (mul_pos hgu₀_pos hdiff_pos) (hlow.trans hmono_set)

/-! ### 3. Mean Value Theorem bounds and optimal allocation thresholds -/

private lemma factored_kernel_identity {e_m e_0 e_p r : ℝ} (hne : e_m - e_0 ≠ 0) :
    e_m - e_0 - r * (e_m - e_p) = (e_m - e_0) * (1 - r * (1 + (e_0 - e_p) / (e_m - e_0))) := by
  field_simp [hne]; ring

/-- Factored exponential-kernel representation of $\alpha \Delta(x)$ separating the positive base
difference $e^{-(B - A)u} - e^{-B_0 u}$ from the ratio kernel
$1 + \frac{e^{-B_0 u} - e^{-(B + A)u}}{e^{-(B - A)u} - e^{-B_0 u}}$. -/
theorem mul_gittinsIndexDiff_eq_factored_integral {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hΓ : 0 ≤ Γ)
    (hB0 : dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ ≠ bmRateB0 σ₁ α) (x : ℝ) :
    α * gittinsIndexDiff σ₁ σ₂ α Γ h x =
      ∫ u in Ioi (0 : ℝ), deriv h (x + u) *
        (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u)) *
        (1 - (dmpsWeightRatioY σ₂ α Γ x / (1 + dmpsWeightRatioY σ₂ α Γ x)) *
          (1 + (Real.exp (-bmRateB0 σ₁ α * u) -
              Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u)) /
            (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
              Real.exp (-bmRateB0 σ₁ α * u)))) := by
  rw [mul_gittinsIndexDiff_eq_deriv_integral hadm hσ₁ hσ₂ hΓ x]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hne : Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
      Real.exp (-bmRateB0 σ₁ α * u) ≠ 0 := by
    rw [sub_ne_zero, ne_eq, Real.exp_injective.eq_iff]
    exact fun heq ↦ hB0 (by linarith [mul_right_cancel₀ hu.ne' heq])
  rw [factored_kernel_identity hne, mul_assoc]

/-- Mean Value Theorem identity
$1 + \frac{e^{-B_0 u} - e^{-(B + A)u}}{e^{-(B - A)u} - e^{-B_0 u}} = 1 + K
\frac{e^{-\zeta_1 u}}{e^{-\zeta_2 u}}$ for intermediate rates
$B - A < \zeta_2 < B_0 < \zeta_1 < B + A$. -/
theorem kernel_ratio_eq_mvt {σ₁ σ₂ α Γ u : ℝ}
    (hsub : dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ < bmRateB0 σ₁ α)
    (hadd : bmRateB0 σ₁ α < dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) (hu : 0 < u) :
    ∃ ζ₁ ∈ Ioo (bmRateB0 σ₁ α) (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ),
      ∃ ζ₂ ∈ Ioo (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) (bmRateB0 σ₁ α),
        1 + (Real.exp (-bmRateB0 σ₁ α * u) -
            Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u)) /
          (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
            Real.exp (-bmRateB0 σ₁ α * u)) =
          1 + regimeRatioK σ₁ σ₂ α Γ * (Real.exp (-ζ₁ * u) / Real.exp (-ζ₂ * u)) := by
  let g : ℝ → ℝ := fun ζ ↦ Real.exp (-ζ * u)
  let g' : ℝ → ℝ := fun ζ ↦ -u * Real.exp (-ζ * u)
  have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
  have hg_deriv : ∀ ζ : ℝ, HasDerivAt g (g' ζ) ζ := fun ζ ↦ by
    have h1 : HasDerivAt (fun z ↦ -z * u) (-1 * u) ζ := (hasDerivAt_id ζ).neg.mul_const u
    convert h1.exp using 1; dsimp only [g']; ring
  obtain ⟨ζ₁, hζ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hadd hg_cont.continuousOn
    (fun ζ _ ↦ hg_deriv ζ)
  obtain ⟨ζ₂, hζ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hsub hg_cont.continuousOn
    (fun ζ _ ↦ hg_deriv ζ)
  refine ⟨ζ₁, hζ₁, ζ₂, hζ₂, ?_⟩
  have hden₁ : dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ - bmRateB0 σ₁ α ≠ 0 := by linarith
  have hden₂ : bmRateB0 σ₁ α - (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ≠ 0 := by linarith
  have hnum₁ : Real.exp (-bmRateB0 σ₁ α * u) -
      Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u) =
      (dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ - bmRateB0 σ₁ α) * u * Real.exp (-ζ₁ * u) := by
    dsimp only [g, g'] at hslope₁; rw [eq_div_iff hden₁] at hslope₁; linarith
  have hnum₂ : Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
      Real.exp (-bmRateB0 σ₁ α * u) =
      (bmRateB0 σ₁ α - (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ)) * u * Real.exp (-ζ₂ * u) := by
    dsimp only [g, g'] at hslope₂; rw [eq_div_iff hden₂] at hslope₂; linarith
  rw [hnum₁, hnum₂, regimeRatioK_apply]
  field_simp [hden₂, hu.ne', (Real.exp_pos (-ζ₂ * u)).ne']

/-- Strict Mean Value Theorem upper bound
$1 + \frac{e^{-B_0 u} - e^{-(B + A)u}}{e^{-(B - A)u} - e^{-B_0 u}} < 1 + K$ for all $u > 0$ in the
mixed-allocation rate regime $B - A < B_0 < B + A$. -/
theorem kernel_ratio_lt_one_add_regimeRatioK {σ₁ σ₂ α Γ u : ℝ}
    (hsub : dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ < bmRateB0 σ₁ α)
    (hadd : bmRateB0 σ₁ α < dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) (hu : 0 < u) :
    1 + (Real.exp (-bmRateB0 σ₁ α * u) -
        Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u)) /
      (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
        Real.exp (-bmRateB0 σ₁ α * u)) < 1 + regimeRatioK σ₁ σ₂ α Γ := by
  rcases kernel_ratio_eq_mvt hsub hadd hu with ⟨ζ₁, hζ₁, ζ₂, hζ₂, heq⟩
  rw [heq]
  have hK_pos : 0 < regimeRatioK σ₁ σ₂ α Γ := by
    rw [regimeRatioK_apply]; exact div_pos (by linarith) (by linarith)
  have hlt : Real.exp (-ζ₁ * u) / Real.exp (-ζ₂ * u) < 1 := by
    rw [div_lt_one (Real.exp_pos _), Real.exp_lt_exp]
    have hζ : ζ₂ < ζ₁ := hζ₂.2.trans hζ₁.1
    nlinarith
  nlinarith

/-- Mean Value Theorem lower bound
$1 + K e^{-2 A u} \le 1 + \frac{e^{-B_0 u} - e^{-(B + A)u}}{e^{-(B - A)u} - e^{-B_0 u}}$ for all
$u > 0$ in the mixed-allocation rate regime $B - A < B_0 < B + A$. -/
theorem one_add_regimeRatioK_mul_exp_le_kernel_ratio {σ₁ σ₂ α Γ u : ℝ}
    (hsub : dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ < bmRateB0 σ₁ α)
    (hadd : bmRateB0 σ₁ α < dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) (hu : 0 < u) :
    1 + regimeRatioK σ₁ σ₂ α Γ * Real.exp (-2 * dmpsRateA σ₂ Γ * u) ≤
      1 + (Real.exp (-bmRateB0 σ₁ α * u) -
          Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u)) /
        (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
          Real.exp (-bmRateB0 σ₁ α * u)) := by
  rcases kernel_ratio_eq_mvt hsub hadd hu with ⟨ζ₁, hζ₁, ζ₂, hζ₂, heq⟩
  rw [heq, ← Real.exp_sub]
  have hK_pos : 0 < regimeRatioK σ₁ σ₂ α Γ := by
    rw [regimeRatioK_apply]; exact div_pos (by linarith) (by linarith)
  have hexp_le : Real.exp (-2 * dmpsRateA σ₂ Γ * u) ≤ Real.exp (-ζ₁ * u - -ζ₂ * u) := by
    rw [Real.exp_le_exp]
    have hdiff : ζ₁ - ζ₂ < 2 * dmpsRateA σ₂ Γ := by linarith [hζ₁.2, hζ₂.1]
    nlinarith
  nlinarith

/-- Explicit upper wealth threshold
$x_+ = \frac{1}{2A}\log\left(\frac{\sigma_2^2 (B - A)^2 K}{2\alpha}\right)$ above which the
non-Gaussian DMPS arm strictly dominates the pure Brownian arm. -/
noncomputable def upperAllocationThreshold (σ₁ σ₂ α Γ : ℝ) : ℝ :=
  (1 / (2 * dmpsRateA σ₂ Γ)) *
    Real.log (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 * regimeRatioK σ₁ σ₂ α Γ / (2 * α))

@[simp, grind =]
theorem upperAllocationThreshold_apply (σ₁ σ₂ α Γ : ℝ) :
    upperAllocationThreshold σ₁ σ₂ α Γ =
      (1 / (2 * dmpsRateA σ₂ Γ)) *
        Real.log (σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 *
          regimeRatioK σ₁ σ₂ α Γ / (2 * α)) := rfl

/-- Above (and at) the explicit threshold `upperAllocationThreshold`, the DMPS Gittins index
strictly exceeds the pure Brownian Gittins index. -/
theorem bmGittinsFormula_lt_dmps_of_ge_upperThreshold {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ)
    {x : ℝ} (hx : upperAllocationThreshold σ₁ σ₂ α Γ ≤ x) :
    bmGittinsFormula σ₁ α h x < dmpsGittinsFormula σ₂ α Γ h x := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  rcases (satisfiesMixedAllocationRegime_iff_rates hσ₁ hσ₂ hα hΓ).mp hreg with ⟨hsub, hadd⟩
  have hA : 0 < dmpsRateA σ₂ Γ := dmpsRateA_pos hσ₂ hΓ
  have hBmA : 0 < dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ := dmpsRateB_sub_pos hσ₂ hα hΓ.le
  set κ := regimeRatioK σ₁ σ₂ α Γ
  have hκ_pos : 0 < κ := div_pos (by linarith) (by linarith)
  set c := σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 / (2 * α)
  have hc_pos : 0 < c := by positivity
  have hlog_le : Real.log (c * κ) ≤ 2 * dmpsRateA σ₂ Γ * x := by
    rw [upperAllocationThreshold_apply] at hx
    have hmul : σ₂ ^ 2 * (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) ^ 2 * κ / (2 * α) = c * κ := by
      dsimp [c]; ring
    rw [hmul] at hx
    have h2A : 0 < 2 * dmpsRateA σ₂ Γ := by positivity
    have hx' := mul_le_mul_of_nonneg_left hx h2A.le
    field_simp [h2A.ne'] at hx'
    linarith
  have hκy_le : κ * dmpsWeightRatioY σ₂ α Γ x ≤ 1 := by
    have hexp_le : Real.exp (-2 * dmpsRateA σ₂ Γ * x) ≤ Real.exp (-Real.log (c * κ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (mul_pos hc_pos hκ_pos)] at hexp_le
    have hcy : κ * dmpsWeightRatioY σ₂ α Γ x =
        (c * κ) * Real.exp (-2 * dmpsRateA σ₂ Γ * x) := by
      rw [dmpsWeightRatioY_apply]; dsimp [c]; ring
    rw [hcy]
    calc
      (c * κ) * Real.exp (-2 * dmpsRateA σ₂ Γ * x) ≤ (c * κ) * (c * κ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_le (mul_pos hc_pos hκ_pos).le
      _ = 1 := mul_inv_cancel₀ (mul_pos hc_pos hκ_pos).ne'
  let y := dmpsWeightRatioY σ₂ α Γ x
  have hy_pos : 0 < y := dmpsWeightRatioY_pos hσ₂ hα hΓ.le x
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u) -
      (y / (1 + y)) * (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
        Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u))
  have hg_pos : ∀ u > 0, 0 < g u := by
    intro u hu
    have hmvt := kernel_ratio_lt_one_add_regimeRatioK hsub hadd hu
    have hdiff_pos : 0 < Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
        Real.exp (-bmRateB0 σ₁ α * u) := by
      rw [sub_pos, Real.exp_lt_exp]; nlinarith
    have hr_pos : 0 < y / (1 + y) := div_pos hy_pos (by linarith)
    have h1y_pos : 0 < 1 + y := by linarith
    dsimp only [g]
    rw [factored_kernel_identity hdiff_pos.ne']
    refine mul_pos hdiff_pos ?_
    have hlt2 := mul_lt_mul_of_pos_left hmvt hr_pos
    have hge : 0 ≤ 1 - (y / (1 + y)) * (1 + κ) := by
      rw [show 1 - (y / (1 + y)) * (1 + κ) = (1 - κ * y) / (1 + y) by
        field_simp [h1y_pos.ne']; ring]
      exact div_nonneg (by linarith) h1y_pos.le
    linarith
  have hg_cont : ContinuousOn g (Ioi 0) := by dsimp [g]; fun_prop
  have hint : IntegrableOn (fun u ↦ deriv h (x + u) * g u) (Ioi 0) volume :=
    (integrableOn_deriv_dmps_kernel hadm hσ₁ hσ₂ hΓ.le x
      (1 - y / (1 + y)) (-1) (y / (1 + y))).congr_fun
      (fun u _ ↦ by dsimp [g]; ring) measurableSet_Ioi
  have hpos_int := deriv_reward_integral_pos hadm hg_cont hg_pos hint
  have hαΔ : 0 < α * gittinsIndexDiff σ₁ σ₂ α Γ h x := by
    rw [mul_gittinsIndexDiff_eq_deriv_integral hadm hσ₁ hσ₂ hΓ.le x]; exact hpos_int
  have hΔ : 0 < gittinsIndexDiff σ₁ σ₂ α Γ h x := pos_of_mul_pos_right hαΔ hα.le
  rw [gittinsIndexDiff_apply, sub_pos] at hΔ
  exact hΔ

private lemma lower_bound_exp_diff_integral {h : ℝ → ℝ} {α k K B₀ B₁ : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hB₀ : 0 < B₀) (hB₁ : B₀ < B₁)
    {L : ℝ} (hL : 1 ≤ L) :
    ((h 1 - h 0) * Real.exp (-B₀) * (1 - Real.exp (-(B₁ - B₀)))) * Real.exp (-B₀ * L) ≤
      ∫ u in Ioi (0 : ℝ), deriv h (-L + u) * (Real.exp (-B₀ * u) - Real.exp (-B₁ * u)) := by
  set δ := 1 - Real.exp (-(B₁ - B₀))
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hB₁_pos : 0 < B₁ := hB₀.trans hB₁
  have hint_all : IntegrableOn
      (fun u ↦ deriv h (-L + u) * (Real.exp (-B₀ * u) - Real.exp (-B₁ * u))) (Ioi 0) volume :=
    (integrableOn_sub_pt (integrableOn_deriv_reward_mul_exp hadm hB₀ (-L))
      (integrableOn_deriv_reward_mul_exp hadm hB₁_pos (-L))).congr_fun
      (fun u _ ↦ by ring) measurableSet_Ioi
  have hsub_set : Ioc L (L + 1) ⊆ Ioi (0 : ℝ) :=
    fun u hu ↦ lt_of_lt_of_le zero_lt_one (hL.trans hu.1.le)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun u ↦ deriv h (-L + u) * (Real.exp (-B₀ * u) - Real.exp (-B₁ * u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (hadm.deriv_nonneg (-L + u))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hdh_Ioc : IntegrableOn (fun u ↦ deriv h (-L + u)) (Ioc L (L + 1)) volume :=
    ((isAdmissibleRewardStructure_iff.mp hadm).2.2.2.2.1.continuous.comp
      (continuous_const.add continuous_id)).integrableOn_Ioc
  have hlow_le : (Real.exp (-B₀) * δ * Real.exp (-B₀ * L)) * (h 1 - h 0) ≤
      ∫ u in Ioc L (L + 1), deriv h (-L + u) * (Real.exp (-B₀ * u) - Real.exp (-B₁ * u)) := by
    have hftc := setIntegral_Ioc_deriv_shift hadm (-L) (by linarith : L ≤ L + 1)
    rw [show -L + (L + 1) = 1 by ring, show -L + L = 0 by ring] at hftc
    rw [← hftc, ← integral_const_mul]
    refine setIntegral_mono_on (hdh_Ioc.const_mul _) (hint_all.mono_set hsub_set)
      measurableSet_Ioc fun u ⟨hu1, hu2⟩ ↦ ?_
    have hfac : Real.exp (-B₀ * u) - Real.exp (-B₁ * u) =
        Real.exp (-B₀ * u) * (1 - Real.exp (-(B₁ - B₀) * u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have he1 : Real.exp (-B₀) * Real.exp (-B₀ * L) ≤ Real.exp (-B₀ * u) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    have he2 : δ ≤ 1 - Real.exp (-(B₁ - B₀) * u) := by
      dsimp only [δ]
      have hexp : Real.exp (-(B₁ - B₀) * u) ≤ Real.exp (-(B₁ - B₀)) :=
        Real.exp_le_exp.mpr (by nlinarith [hL.trans hu1.le])
      linarith
    have hprod : Real.exp (-B₀) * δ * Real.exp (-B₀ * L) ≤
        Real.exp (-B₀ * u) - Real.exp (-B₁ * u) := by
      rw [hfac, show Real.exp (-B₀) * δ * Real.exp (-B₀ * L) =
        (Real.exp (-B₀) * Real.exp (-B₀ * L)) * δ by ring]
      exact mul_le_mul he1 he2 hδ_pos.le (Real.exp_pos _).le
    nlinarith [hadm.deriv_nonneg (-L + u)]
  have hmono_set := setIntegral_mono_set hint_all hnn hsub_set.eventuallySubset
  linarith [show ((h 1 - h 0) * Real.exp (-B₀) * δ) * Real.exp (-B₀ * L) =
    (Real.exp (-B₀) * δ * Real.exp (-B₀ * L)) * (h 1 - h 0) by ring]

private lemma kernel_sub_le_max_mul_on_Ioc {σ₁ σ₂ α Γ U u : ℝ}
    (hsub : dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ < bmRateB0 σ₁ α)
    (hadd : bmRateB0 σ₁ α < dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) (hu : u ∈ Ioc 0 U) :
    Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u) ≤
      max (Real.exp (2 * dmpsRateA σ₂ Γ) / regimeRatioK σ₁ σ₂ α Γ)
        ((1 - Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ - bmRateB0 σ₁ α)))⁻¹ *
          Real.exp ((bmRateB0 σ₁ α - (dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ)) * U)) *
        (Real.exp (-bmRateB0 σ₁ α * u) -
          Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u)) := by
  rcases hu with ⟨hu0, huU⟩
  have hmvt := one_add_regimeRatioK_mul_exp_le_kernel_ratio hsub hadd hu0
  set Bm := dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ
  set B₀ := bmRateB0 σ₁ α
  set Bp := dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ
  set A := dmpsRateA σ₂ Γ
  set κ := regimeRatioK σ₁ σ₂ α Γ
  set δ := 1 - Real.exp (-(Bp - B₀))
  have hκ_pos : 0 < κ := by
    dsimp only [κ]; rw [regimeRatioK_apply]; exact div_pos (by linarith) (by linarith)
  have hk₁_pos : 0 < Real.exp (-B₀ * u) - Real.exp (-Bp * u) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  rcases le_or_gt u 1 with hu1 | hu1
  · have hk₂_pos : 0 < Real.exp (-Bm * u) - Real.exp (-B₀ * u) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
    have hexp : Real.exp (-2 * A) ≤ Real.exp (-2 * A * u) := Real.exp_le_exp.mpr (by nlinarith)
    have hrat : κ * Real.exp (-2 * A) ≤
        (Real.exp (-B₀ * u) - Real.exp (-Bp * u)) /
          (Real.exp (-Bm * u) - Real.exp (-B₀ * u)) := by
      linarith [mul_le_mul_of_nonneg_left hexp hκ_pos.le]
    rw [le_div_iff₀ hk₂_pos] at hrat
    have hinv : Real.exp (-2 * A) * Real.exp (2 * A) = 1 := by rw [← Real.exp_add]; norm_num
    have hk₂_le : Real.exp (-Bm * u) - Real.exp (-B₀ * u) ≤
        (Real.exp (2 * A) / κ) * (Real.exp (-B₀ * u) - Real.exp (-Bp * u)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ_pos]
      have h1 := mul_le_mul_of_nonneg_right hrat (Real.exp_pos (2 * A)).le
      linear_combination h1 - (Real.exp (-Bm * u) - Real.exp (-B₀ * u)) * κ * hinv
    exact hk₂_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk₁_pos.le)
  · have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, Real.exp_lt_one_iff]; linarith
    have hk1_ge : Real.exp (-B₀ * u) * δ ≤ Real.exp (-B₀ * u) - Real.exp (-Bp * u) := by
      rw [show Real.exp (-B₀ * u) - Real.exp (-Bp * u) =
        Real.exp (-B₀ * u) * (1 - Real.exp (-(Bp - B₀) * u)) by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      dsimp only [δ]
      linarith [Real.exp_le_exp.mpr (by nlinarith : -(Bp - B₀) * u ≤ -(Bp - B₀))]
    have h4 : Real.exp (-B₀ * u) ≤ δ⁻¹ * (Real.exp (-B₀ * u) - Real.exp (-Bp * u)) := by
      rw [inv_mul_eq_div, le_div_iff₀ hδ_pos]; linarith
    have h3 : Real.exp ((B₀ - Bm) * u) ≤ Real.exp ((B₀ - Bm) * U) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hk2_le : Real.exp (-Bm * u) - Real.exp (-B₀ * u) ≤
        (δ⁻¹ * Real.exp ((B₀ - Bm) * U)) * (Real.exp (-B₀ * u) - Real.exp (-Bp * u)) := by
      have heq : Real.exp (-Bm * u) = Real.exp ((B₀ - Bm) * u) * Real.exp (-B₀ * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul h3 h4 (Real.exp_pos _).le (Real.exp_pos _).le
      linarith [Real.exp_pos (-B₀ * u), show Real.exp ((B₀ - Bm) * U) *
        (δ⁻¹ * (Real.exp (-B₀ * u) - Real.exp (-Bp * u))) =
        (δ⁻¹ * Real.exp ((B₀ - Bm) * U)) * (Real.exp (-B₀ * u) - Real.exp (-Bp * u)) by ring]
    exact hk2_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk₁_pos.le)

private lemma tail_deriv_exp_integral_le {h : ℝ → ℝ} {α k K Bm B₀ L U : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (hBm : 0 < Bm) (hB₀ : 0 < B₀) (hU : 0 < U) :
    ∫ u in Ioi U, deriv h (-L + u) * (Real.exp (-Bm * u) - Real.exp (-B₀ * u)) ≤
      Real.exp (-Bm * U) * (α * (K - k)) := by
  have hdiff : Differentiable ℝ h := (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.1
  have hhtop : Tendsto h atTop (𝓝 (α * K)) :=
    (isAdmissibleRewardStructure_iff.mp hadm).2.2.2.2.2.2.2.2.1
  have hhmem : ∀ y, h y ∈ Icc (α * k) (α * K) := (isAdmissibleRewardStructure_iff.mp hadm).2.1
  have hdh_deriv : ∀ u ∈ Ici U, HasDerivAt (fun v ↦ h (-L + v)) (deriv h (-L + u)) u :=
    fun u _ ↦ hasDerivAt_shift hdiff (-L) u
  have hdh_tend : Tendsto (fun v ↦ h (-L + v)) atTop (𝓝 (α * K)) :=
    hhtop.comp (tendsto_atTop_add_const_left _ (-L) tendsto_id)
  have hdh_int : IntegrableOn (fun u ↦ deriv h (-L + u)) (Ioi U) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hdh_deriv (fun u _ ↦ hadm.deriv_nonneg (-L + u)) hdh_tend
  have hdh_eq : ∫ u in Ioi U, deriv h (-L + u) = α * K - h (-L + U) :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hdh_deriv (fun u _ ↦ hadm.deriv_nonneg (-L + u)) hdh_tend
  have hint_lhs : IntegrableOn
      (fun u ↦ deriv h (-L + u) * (Real.exp (-Bm * u) - Real.exp (-B₀ * u))) (Ioi U) volume :=
    ((integrableOn_sub_pt (integrableOn_deriv_reward_mul_exp hadm hBm (-L))
      (integrableOn_deriv_reward_mul_exp hadm hB₀ (-L))).congr_fun
      (fun u _ ↦ by ring) measurableSet_Ioi).mono_set fun _ hu ↦ hU.trans hu
  have h1 := setIntegral_mono_on hint_lhs (hdh_int.const_mul (Real.exp (-Bm * U)))
    measurableSet_Ioi fun u (hu : U < u) ↦ by
      have he : Real.exp (-Bm * u) ≤ Real.exp (-Bm * U) := Real.exp_le_exp.mpr (by nlinarith)
      nlinarith [hadm.deriv_nonneg (-L + u), Real.exp_pos (-B₀ * u)]
  rw [integral_const_mul, hdh_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [(hhmem (-L + U)).1]) (Real.exp_pos _).le)

/-- Existence of a lower wealth threshold $x_- \in \mathbb{R}$ below which the pure Brownian
Gittins index strictly exceeds the non-Gaussian DMPS Gittins index in the mixed-allocation
regime. -/
theorem exists_lowerAllocationThreshold {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) :
    ∃ x_minus : ℝ, ∀ x < x_minus,
      dmpsGittinsFormula σ₂ α Γ h x < bmGittinsFormula σ₁ α h x := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  have hmono : StrictMono h := (isAdmissibleRewardStructure_iff.mp hadm).2.2.1
  rcases (satisfiesMixedAllocationRegime_iff_rates hσ₁ hσ₂ hα hΓ).mp hreg with ⟨hsub, hadd⟩
  set A := dmpsRateA σ₂ Γ
  set B := dmpsRateB σ₂ α Γ
  set B₀ := bmRateB0 σ₁ α
  set κ := regimeRatioK σ₁ σ₂ α Γ
  have hA : 0 < A := dmpsRateA_pos hσ₂ hΓ
  have hBmA : 0 < B - A := dmpsRateB_sub_pos hσ₂ hα hΓ.le
  have hBpA : 0 < B + A := dmpsRateB_add_pos hσ₂ hα hΓ.le
  have hB0 : 0 < B₀ := bmRateB0_pos hσ₁ hα
  have hκ_pos : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ_eq : (B₀ - (B - A)) * κ = B + A - B₀ := by
    dsimp only [κ]; rw [regimeRatioK_apply]; exact mul_div_cancel₀ _ (by linarith)
  set c₀ := σ₂ ^ 2 * (B + A) ^ 2 / (2 * α)
  have hc₀_pos : 0 < c₀ := by positivity
  set δ := 1 - Real.exp (-(B + A - B₀))
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, Real.exp_lt_one_iff]; linarith
  set c₁ := (h 1 - h 0) * Real.exp (-B₀) * δ
  have hc₁_pos : 0 < c₁ := by
    have hh01 : 0 < h 1 - h 0 := sub_pos.mpr (hmono zero_lt_one); positivity
  let k₁ : ℝ → ℝ := fun u ↦ Real.exp (-B₀ * u) - Real.exp (-(B + A) * u)
  let k₂ : ℝ → ℝ := fun u ↦ Real.exp (-(B - A) * u) - Real.exp (-B₀ * u)
  let I₁ : ℝ → ℝ := fun x ↦ ∫ u in Ioi (0 : ℝ), deriv h (x + u) * k₁ u
  let I₂ : ℝ → ℝ := fun x ↦ ∫ u in Ioi (0 : ℝ), deriv h (x + u) * k₂ u
  let z : ℝ → ℝ := fun x ↦ c₀ * Real.exp (2 * A * x)
  let U : ℝ → ℝ := fun L ↦ (1 + κ / 2) * L
  let M : ℝ → ℝ := fun L ↦ max (Real.exp (2 * A) / κ) (δ⁻¹ * Real.exp ((B₀ - (B - A)) * U L))
  have hint_k₁ : ∀ x, IntegrableOn (fun u ↦ deriv h (x + u) * k₁ u) (Ioi 0) volume := fun x ↦
    (integrableOn_sub_pt (integrableOn_deriv_reward_mul_exp hadm hB0 x)
      (integrableOn_deriv_reward_mul_exp hadm hBpA x)).congr_fun
      (fun u _ ↦ by dsimp only [k₁]; ring) measurableSet_Ioi
  have hint_k₂ : ∀ x, IntegrableOn (fun u ↦ deriv h (x + u) * k₂ u) (Ioi 0) volume := fun x ↦
    (integrableOn_sub_pt (integrableOn_deriv_reward_mul_exp hadm hBmA x)
      (integrableOn_deriv_reward_mul_exp hadm hB0 x)).congr_fun
      (fun u _ ↦ by dsimp only [k₂]; ring) measurableSet_Ioi
  have hΔ_eq : ∀ x, α * gittinsIndexDiff σ₁ σ₂ α Γ h x =
      (1 / (1 + z x)) * (z x * I₂ x - I₁ x) := by
    intro x
    have hz_pos : 0 < z x := by dsimp only [z]; positivity
    have hz_inv : dmpsWeightRatioY σ₂ α Γ x = (z x)⁻¹ := by
      dsimp only [z, c₀, A, B]
      rw [dmpsWeightRatioY_apply, dmps_rate_sq_reciprocal hσ₂ hα hΓ.le,
        show -2 * dmpsRateA σ₂ Γ * x = -(2 * dmpsRateA σ₂ Γ * x) by ring, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne', hBpA.ne', hσ₂.ne', hα.ne']
    rw [mul_gittinsIndexDiff_eq_deriv_integral hadm hσ₁ hσ₂ hΓ.le x]
    have hcongr : (∫ u in Ioi (0 : ℝ), deriv h (x + u) *
        (Real.exp (-(B - A) * u) - Real.exp (-B₀ * u) -
          (dmpsWeightRatioY σ₂ α Γ x / (1 + dmpsWeightRatioY σ₂ α Γ x)) *
            (Real.exp (-(B - A) * u) - Real.exp (-(B + A) * u)))) =
        ∫ u in Ioi (0 : ℝ),
          (1 / (1 + z x)) * (z x * (deriv h (x + u) * k₂ u) - deriv h (x + u) * k₁ u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [hz_inv]; dsimp only [k₁, k₂]
        field_simp [hz_pos.ne', (by linarith : 1 + z x ≠ 0), (by linarith : z x + 1 ≠ 0)]; ring
    rw [hcongr, integral_const_mul, integral_sub ((hint_k₂ x).const_mul (z x)) (hint_k₁ x),
      integral_const_mul]
  have htend_piece1 : Tendsto (fun L : ℝ ↦ z (-L) * M L) atTop (𝓝 0) := by
    have heq : (fun L : ℝ ↦ z (-L) * M L) = fun L ↦
        max ((c₀ * Real.exp (2 * A) / κ) * Real.exp (-(2 * A) * L))
          ((c₀ * δ⁻¹) * Real.exp (-((B + A - B₀) / 2) * L)) := by
      ext L
      have hzpos : 0 ≤ z (-L) := by dsimp only [z]; positivity
      dsimp only [M]; rw [mul_max_of_nonneg _ _ hzpos]; congr 1
      · dsimp only [z]; rw [show 2 * A * -L = -(2 * A) * L by ring]; ring
      · dsimp only [z, U]
        have hexp : Real.exp (2 * A * -L) * Real.exp ((B₀ - (B - A)) * ((1 + κ / 2) * L)) =
            Real.exp (-((B + A - B₀) / 2) * L) := by
          rw [← Real.exp_add]; congr 1
          linear_combination L * hκ_eq / 2
        linear_combination (c₀ * δ⁻¹) * hexp
    rw [heq]
    have ht1 : Tendsto (fun L : ℝ ↦ (c₀ * Real.exp (2 * A) / κ) * Real.exp (-(2 * A) * L))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * A)).const_mul _
    have ht2 : Tendsto (fun L : ℝ ↦ (c₀ * δ⁻¹) * Real.exp (-((B + A - B₀) / 2) * L))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop (by linarith : 0 < (B + A - B₀) / 2)).const_mul _
    simpa using ht1.max ht2
  have htend_piece2 : Tendsto (fun L : ℝ ↦
      (c₀ * (α * (K - k)) / c₁) * Real.exp (-((B + A - B₀) + (B - A) * κ / 2) * L))
      atTop (𝓝 0) := by
    have hr : 0 < (B + A - B₀) + (B - A) * κ / 2 := by
      linarith [show 0 < (B - A) * κ / 2 by positivity]
    simpa using (tendsto_exp_neg_mul_atTop hr).const_mul (c₀ * (α * (K - k)) / c₁)
  have hev := (eventually_ge_atTop (1 : ℝ)).and
    ((htend_piece1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (htend_piece2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  rcases eventually_atTop.mp hev with ⟨L₀, hL₀⟩
  refine ⟨-L₀, fun x hx ↦ ?_⟩
  set L := -x
  rcases hL₀ L (by dsimp only [L]; linarith) with ⟨hL1, hM_lt, htail_lt⟩
  have hUL_pos : 0 < U L := by dsimp only [U]; positivity
  have hunion : Ioc (0 : ℝ) (U L) ∪ Ioi (U L) = Ioi 0 := by
    ext u; simp only [mem_union, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (hUL_pos.trans ·),
      fun hu ↦ (le_or_gt u (U L)).imp (⟨hu, ·⟩) id⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) (U L)) (Ioi (U L)) :=
    disjoint_left.mpr fun _ hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
  have hI₂_split : I₂ (-L) =
      (∫ u in Ioc 0 (U L), deriv h (-L + u) * k₂ u) +
        (∫ u in Ioi (U L), deriv h (-L + u) * k₂ u) := by
    dsimp only [I₂]; rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      ((hint_k₂ (-L)).mono_set (by rw [← hunion]; exact subset_union_left))
      ((hint_k₂ (-L)).mono_set (by rw [← hunion]; exact subset_union_right))
  have hsub_Ioc : Ioc (0 : ℝ) (U L) ⊆ Ioi 0 := fun _ hu ↦ hu.1
  have hnn_k₁ : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun u ↦ deriv h (-L + u) * k₁ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (hadm.deriv_nonneg (-L + u))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hM_nonneg : 0 ≤ M L := le_trans (by positivity) (le_max_left _ _)
  have hint_part1 : ∫ u in Ioc 0 (U L), deriv h (-L + u) * k₂ u ≤ M L * I₁ (-L) := by
    have h1 := setIntegral_mono_on ((hint_k₂ (-L)).mono_set hsub_Ioc)
      (((hint_k₁ (-L)).mono_set hsub_Ioc).const_mul (M L)) measurableSet_Ioc fun u hu ↦ by
        nlinarith [kernel_sub_le_max_mul_on_Ioc hsub hadd hu, hadm.deriv_nonneg (-L + u)]
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hint_k₁ (-L)) hnn_k₁ hsub_Ioc.eventuallySubset) hM_nonneg)
  have hint_part2 : ∫ u in Ioi (U L), deriv h (-L + u) * k₂ u ≤
      Real.exp (-(B - A) * U L) * (α * (K - k)) :=
    tail_deriv_exp_integral_le hadm hBmA hB0 hUL_pos
  have hI₁_low : c₁ * Real.exp (-B₀ * L) ≤ I₁ (-L) :=
    lower_bound_exp_diff_integral hadm hB0 hadd hL1
  have hI₁_pos : 0 < I₁ (-L) := lt_of_lt_of_le (by positivity) hI₁_low
  have hz_pos : 0 < z (-L) := by dsimp only [z]; positivity
  have hp1 : z (-L) * (∫ u in Ioc 0 (U L), deriv h (-L + u) * k₂ u) < (1 / 2) * I₁ (-L) := by
    have hle := mul_le_mul_of_nonneg_left hint_part1 hz_pos.le
    have hlt := mul_lt_mul_of_pos_right hM_lt hI₁_pos
    linarith [show z (-L) * (M L * I₁ (-L)) = (z (-L) * M L) * I₁ (-L) by ring]
  have hp2 : z (-L) * (∫ u in Ioi (U L), deriv h (-L + u) * k₂ u) < (1 / 2) * I₁ (-L) := by
    have hexp_id : z (-L) * (Real.exp (-(B - A) * U L) * (α * (K - k))) =
        ((c₀ * (α * (K - k)) / c₁) *
          Real.exp (-((B + A - B₀) + (B - A) * κ / 2) * L)) * (c₁ * Real.exp (-B₀ * L)) := by
      dsimp only [z, U]
      have hexp_eq : Real.exp (2 * A * -L) * Real.exp (-(B - A) * ((1 + κ / 2) * L)) =
          Real.exp (-((B + A - B₀) + (B - A) * κ / 2) * L) * Real.exp (-B₀ * L) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hc1_inv : (c₀ * (α * (K - k)) / c₁) * c₁ = c₀ * (α * (K - k)) :=
        div_mul_cancel₀ _ hc₁_pos.ne'
      linear_combination c₀ * (α * (K - k)) * hexp_eq -
        Real.exp (-((B + A - B₀) + (B - A) * κ / 2) * L) * Real.exp (-B₀ * L) * hc1_inv
    have hle := mul_le_mul_of_nonneg_left hint_part2 hz_pos.le
    have hlt := mul_lt_mul_of_pos_right htail_lt (by positivity : 0 < c₁ * Real.exp (-B₀ * L))
    linarith
  have htot : z (-L) * I₂ (-L) < I₁ (-L) := by rw [hI₂_split, mul_add]; linarith
  have hαΔ_neg : α * gittinsIndexDiff σ₁ σ₂ α Γ h (-L) < 0 := by
    rw [hΔ_eq (-L)]
    nlinarith [div_pos one_pos (by linarith : 0 < 1 + z (-L))]
  rw [show x = -L by dsimp only [L]; ring]
  have hΔ_neg : gittinsIndexDiff σ₁ σ₂ α Γ h (-L) < 0 := by
    by_contra hge; push Not at hge; nlinarith [mul_nonneg hα.le hge]
  rwa [gittinsIndexDiff_apply, sub_lt_zero] at hΔ_neg

/-- Main two-threshold optimal allocation theorem: when $\Gamma, \sigma_1, \sigma_2 > 0$,
$(h, \alpha, k, K)$ is an admissible reward structure, and `SatisfiesMixedAllocationRegime` holds,
there exist thresholds $x_+, x_- \in \mathbb{R}$ such that $M^{(1)}(x) < M^{(2)}(x)$ for all
$x > x_+$ and $M^{(2)}(x) < M^{(1)}(x)$ for all $x < x_-$. -/
theorem optimal_allocation_thresholds {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) :
    ∃ x_plus x_minus : ℝ,
      (∀ x > x_plus, bmGittinsFormula σ₁ α h x < dmpsGittinsFormula σ₂ α Γ h x) ∧
        (∀ x < x_minus, dmpsGittinsFormula σ₂ α Γ h x < bmGittinsFormula σ₁ α h x) := by
  obtain ⟨x_minus, hx_minus⟩ := exists_lowerAllocationThreshold hΓ hσ₁ hσ₂ hadm hreg
  exact ⟨upperAllocationThreshold σ₁ σ₂ α Γ, x_minus,
    fun x hx ↦ bmGittinsFormula_lt_dmps_of_ge_upperThreshold hΓ hσ₁ hσ₂ hadm hreg hx.le,
    hx_minus⟩

/-! ### 4. Complete phase diagram regimes and concluding bounds -/

/-- Phase-diagram Region (a): when $\frac{\sigma_2}{\sigma_1} \le \sqrt{1 + \frac{\Gamma}{\alpha}}
- \sqrt{\frac{\Gamma}{\alpha}}$, the pure Brownian arm strictly dominates the non-Gaussian DMPS arm
at every state $x \in \mathbb{R}$. -/
theorem bm_dominates_below_mixed_regime {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hbelow : σ₂ / σ₁ ≤ Real.sqrt (1 + Γ / α) - Real.sqrt (Γ / α)) (x : ℝ) :
    dmpsGittinsFormula σ₂ α Γ h x < bmGittinsFormula σ₁ α h x := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  have hrate : bmRateB0 σ₁ α ≤ dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ := by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge hbelow ((ratio_lt_iff_rate_sub_lt hσ₁ hσ₂ hα hΓ.le).mpr hlt)
  have hA : 0 < dmpsRateA σ₂ Γ := dmpsRateA_pos hσ₂ hΓ
  let y := dmpsWeightRatioY σ₂ α Γ x
  have hy_pos : 0 < y := dmpsWeightRatioY_pos hσ₂ hα hΓ.le x
  let g : ℝ → ℝ := fun u ↦
    (Real.exp (-bmRateB0 σ₁ α * u) - Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u)) +
      (y / (1 + y)) * (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
        Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u))
  have hg_cont : ContinuousOn g (Ioi 0) := by dsimp [g]; fun_prop
  have hg_pos : ∀ u > 0, 0 < g u := by
    intro u hu
    have h1 : 0 ≤ Real.exp (-bmRateB0 σ₁ α * u) -
        Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) := by
      rw [sub_nonneg, Real.exp_le_exp]; nlinarith
    have h2 : 0 < Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
        Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u) := by
      rw [sub_pos, Real.exp_lt_exp]; nlinarith
    exact add_pos_of_nonneg_of_pos h1 (mul_pos (div_pos hy_pos (by linarith)) h2)
  have hint : IntegrableOn (fun u ↦ deriv h (x + u) * g u) (Ioi 0) volume :=
    (integrableOn_deriv_dmps_kernel hadm hσ₁ hσ₂ hΓ.le x
      (y / (1 + y) - 1) 1 (-(y / (1 + y)))).congr_fun
      (fun u _ ↦ by dsimp [g]; ring) measurableSet_Ioi
  have hpos_int := deriv_reward_integral_pos hadm hg_cont hg_pos hint
  have hneg : -(α * gittinsIndexDiff σ₁ σ₂ α Γ h x) =
      ∫ u in Ioi (0 : ℝ), deriv h (x + u) * g u := by
    rw [mul_gittinsIndexDiff_eq_deriv_integral hadm hσ₁ hσ₂ hΓ.le x, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [g, y]; ring
  have hΔ_neg : gittinsIndexDiff σ₁ σ₂ α Γ h x < 0 := by
    by_contra hge; push Not at hge
    linarith [hpos_int, hneg, mul_nonneg hα.le hge]
  rw [gittinsIndexDiff_apply, sub_lt_zero] at hΔ_neg
  exact hΔ_neg

/-- Phase-diagram Region (c): when $\sqrt{1 + \frac{\Gamma}{\alpha}} + \sqrt{\frac{\Gamma}{\alpha}}
\le \frac{\sigma_2}{\sigma_1}$, the non-Gaussian DMPS arm strictly dominates the pure Brownian arm
at every state $x \in \mathbb{R}$. -/
theorem dmps_dominates_above_mixed_regime {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (habove : Real.sqrt (1 + Γ / α) + Real.sqrt (Γ / α) ≤ σ₂ / σ₁) (x : ℝ) :
    bmGittinsFormula σ₁ α h x < dmpsGittinsFormula σ₂ α Γ h x := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  have hrate : dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ ≤ bmRateB0 σ₁ α := by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge habove ((ratio_gt_iff_lt_rate_add hσ₁ hσ₂ hα hΓ.le).mpr hlt)
  have hA : 0 < dmpsRateA σ₂ Γ := dmpsRateA_pos hσ₂ hΓ
  let y := dmpsWeightRatioY σ₂ α Γ x
  have hy_pos : 0 < y := dmpsWeightRatioY_pos hσ₂ hα hΓ.le x
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u) -
      (y / (1 + y)) * (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
        Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u))
  have hg_cont : ContinuousOn g (Ioi 0) := by dsimp [g]; fun_prop
  have hg_pos : ∀ u > 0, 0 < g u := by
    intro u hu
    have h1y : 0 < 1 + y := by linarith
    have hsplit : ∀ e_m e_0 e_p : ℝ,
        e_m - e_0 - (y / (1 + y)) * (e_m - e_p) =
          (1 / (1 + y)) * (e_m - e_0) + (y / (1 + y)) * (e_p - e_0) := fun _ _ _ ↦ by
      field_simp [h1y.ne']; ring
    dsimp only [g]; rw [hsplit]
    have h1 : 0 < Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
        Real.exp (-bmRateB0 σ₁ α * u) := by rw [sub_pos, Real.exp_lt_exp]; nlinarith
    have h2 : 0 ≤ Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u) -
        Real.exp (-bmRateB0 σ₁ α * u) := by rw [sub_nonneg, Real.exp_le_exp]; nlinarith
    exact add_pos_of_pos_of_nonneg (mul_pos (div_pos one_pos h1y) h1)
      (mul_nonneg (div_pos hy_pos h1y).le h2)
  have hint : IntegrableOn (fun u ↦ deriv h (x + u) * g u) (Ioi 0) volume :=
    (integrableOn_deriv_dmps_kernel hadm hσ₁ hσ₂ hΓ.le x
      (1 - y / (1 + y)) (-1) (y / (1 + y))).congr_fun
      (fun u _ ↦ by dsimp [g]; ring) measurableSet_Ioi
  have hpos_int := deriv_reward_integral_pos hadm hg_cont hg_pos hint
  have hαΔ : 0 < α * gittinsIndexDiff σ₁ σ₂ α Γ h x := by
    rw [mul_gittinsIndexDiff_eq_deriv_integral hadm hσ₁ hσ₂ hΓ.le x]; exact hpos_int
  have hΔ : 0 < gittinsIndexDiff σ₁ σ₂ α Γ h x := pos_of_mul_pos_right hαΔ hα.le
  rw [gittinsIndexDiff_apply, sub_pos] at hΔ; exact hΔ

/-- Pure-Gaussian volatility monotonicity: for any admissible reward structure and fixed state
$x \in \mathbb{R}$, the Brownian Gittins index $\sigma \mapsto M_\alpha(x; \sigma)$ is strictly
increasing in the volatility parameter $\sigma$. -/
theorem bmGittinsFormula_strictMono_sigma {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) (x : ℝ) :
    StrictMono (fun σ ↦ bmGittinsFormula σ α h x) := by
  intro σ₁ σ₂ hσ
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  have hmono : StrictMono h := (isAdmissibleRewardStructure_iff.mp hadm).2.2.1
  have hs : 0 < Real.sqrt (2 * α) := by positivity
  set C := max |α * k| |α * K|
  have hint_f : ∀ σ : ℝ, IntegrableOn
      (fun z ↦ h (x + σ * z / Real.sqrt (2 * α)) * Real.exp (-z)) (Ioi 0) volume := fun σ ↦ by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul C).mono' ?_ ?_
    · exact ((hadm.continuous.comp (continuous_const.add
        ((continuous_const.mul continuous_id).div_const _))).mul
        (Real.continuous_exp.comp continuous_id.neg)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hadm.abs_le _) (Real.exp_pos _).le
  dsimp only
  rw [bmGittinsFormula_apply, bmGittinsFormula_apply]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [← sub_pos, ← integral_sub (hint_f σ₂) (hint_f σ₁)]
  let d : ℝ → ℝ := fun z ↦
    h (x + σ₂ * z / Real.sqrt (2 * α)) * Real.exp (-z) -
      h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z)
  have hd_pos : ∀ z > 0, 0 < d z := by
    intro z hz; dsimp only [d]; rw [← sub_mul]
    have hlt_arg : x + σ₁ * z / Real.sqrt (2 * α) < x + σ₂ * z / Real.sqrt (2 * α) := by
      linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hσ hz) hs]
    exact mul_pos (sub_pos.mpr (hmono hlt_arg)) (Real.exp_pos _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using (hd_pos z hz).le
  have hsupp : Function.support d ∩ Ioi 0 = Ioi (0 : ℝ) := by
    ext z; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨(hd_pos z hz).ne', hz⟩⟩
  have hpos_meas : 0 < volume (Function.support d ∩ Ioi (0 : ℝ)) := by
    rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  exact (setIntegral_pos_iff_support_of_nonneg_ae hnn
    (integrableOn_sub_pt (hint_f σ₂) (hint_f σ₁))).mpr hpos_meas

/-- Zero-spread Gaussian limit: at $\Gamma = 0$, the DMPS Gittins index formula reduces identically
to the pure Brownian Gittins index formula with volatility $\sigma_2$. -/
theorem dmpsGittinsFormula_zero_spread {σ₂ α : ℝ} (hσ₂ : 0 < σ₂) (hα : 0 < α)
    (h : ℝ → ℝ) (x : ℝ) :
    dmpsGittinsFormula σ₂ α 0 h x = bmGittinsFormula σ₂ α h x := by
  have hA0 : dmpsRateA σ₂ 0 = 0 := by simp [dmpsRateA_apply]
  have hB0 : dmpsRateB σ₂ α 0 = Real.sqrt (2 * α) / σ₂ := by simp [dmpsRateB_apply]
  have hqm : dmpsQuadMinus σ₂ α 0 h x =
      ∫ s in Ioi (0 : ℝ), h (x + σ₂ * s / Real.sqrt (2 * α)) * Real.exp (-s) := by
    rw [dmpsQuadMinus_apply, hA0, hB0, sub_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [div_div_eq_mul_div, mul_comm s σ₂]
  have hqp : dmpsQuadPlus σ₂ α 0 h x =
      ∫ s in Ioi (0 : ℝ), h (x + σ₂ * s / Real.sqrt (2 * α)) * Real.exp (-s) := by
    rw [dmpsQuadPlus_apply, hA0, hB0, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [div_div_eq_mul_div, mul_comm s σ₂]
  rw [dmpsGittinsFormula_apply, hqm, hqp, ← add_mul,
    dmpsRhoMinus_add_dmpsRhoPlus hσ₂ hα le_rfl x, bmGittinsFormula_apply]

/-- Two-arm Gittins index family assigning `bmGittinsFormula σ₁ α h` to arm `0` ($X^{(1)}$) and
`dmpsGittinsFormula σ₂ α Γ h` to arm `1` ($X^{(2)}$). -/
noncomputable def twoArmGittinsIndex (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then bmGittinsFormula σ₁ α h x else dmpsGittinsFormula σ₂ α Γ h x

@[simp, grind =]
theorem twoArmGittinsIndex_zero (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    twoArmGittinsIndex σ₁ σ₂ α Γ h 0 x = bmGittinsFormula σ₁ α h x := rfl

@[simp, grind =]
theorem twoArmGittinsIndex_one (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    twoArmGittinsIndex σ₁ σ₂ α Γ h 1 x = dmpsGittinsFormula σ₂ α Γ h x := rfl

private lemma greedy_arm_zero_of_dmps_lt_bm {σ₁ σ₂ α Γ : ℝ} {h : ℝ → ℝ} {x : ℝ}
    (hlt : dmpsGittinsFormula σ₂ α Γ h x < bmGittinsFormula σ₁ α h x) :
    IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 0 ∧
      ¬ IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 1 := by
  refine ⟨?_, ?_⟩
  · rw [isGittinsGreedySelection_iff]; intro i; fin_cases i
    · simp
    · simpa using hlt.le
  · rw [isGittinsGreedySelection_iff]; intro h1
    have h0 := h1 0; simp only [twoArmGittinsIndex_zero, twoArmGittinsIndex_one] at h0; linarith

private lemma greedy_arm_one_of_bm_lt_dmps {σ₁ σ₂ α Γ : ℝ} {h : ℝ → ℝ} {x : ℝ}
    (hlt : bmGittinsFormula σ₁ α h x < dmpsGittinsFormula σ₂ α Γ h x) :
    IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 1 ∧
      ¬ IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 0 := by
  refine ⟨?_, ?_⟩
  · rw [isGittinsGreedySelection_iff]; intro i; fin_cases i
    · simpa using hlt.le
    · simp
  · rw [isGittinsGreedySelection_iff]; intro h0
    have h1 := h0 1; simp only [twoArmGittinsIndex_zero, twoArmGittinsIndex_one] at h1; linarith

/-- Nonemptiness of phase-diagram sub-region ($\mathrm{b}_1$): for every $\alpha, \Gamma,
\sigma_1 > 0$, there exists a strictly less volatile DMPS parameter $0 < \sigma_2 < \sigma_1$
satisfying `SatisfiesMixedAllocationRegime`. -/
theorem mixed_regime_subregion_b1_nonempty {σ₁ α Γ : ℝ}
    (hσ₁ : 0 < σ₁) (hα : 0 < α) (hΓ : 0 < Γ) :
    ∃ σ₂ > 0, σ₂ < σ₁ ∧ SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ := by
  set u := Real.sqrt (1 + Γ / α)
  set v := Real.sqrt (Γ / α)
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hu_gt_one : 1 < u := by
    dsimp only [u]; conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (div_pos hΓ hα))
  have hprod : (u + v) * (u - v) = 1 := sqrt_one_add_div_mul_sub hα hΓ.le
  have humv_pos : 0 < u - v := by nlinarith
  have humv_lt_one : u - v < 1 := by nlinarith
  refine ⟨σ₁ * ((u - v + 1) / 2), by positivity, by nlinarith, ?_⟩
  rw [satisfiesMixedAllocationRegime_iff, mul_div_cancel_left₀ _ hσ₁.ne']
  exact ⟨by linarith, by linarith⟩

/-- Nonemptiness of phase-diagram sub-region ($\mathrm{b}_2$): for every $\alpha, \Gamma,
\sigma_1 > 0$, there exists a strictly more volatile DMPS parameter $\sigma_2 > \sigma_1$
satisfying `SatisfiesMixedAllocationRegime`. -/
theorem mixed_regime_subregion_b2_nonempty {σ₁ α Γ : ℝ}
    (hσ₁ : 0 < σ₁) (hα : 0 < α) (hΓ : 0 < Γ) :
    ∃ σ₂ > 0, σ₁ < σ₂ ∧ SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ := by
  set u := Real.sqrt (1 + Γ / α)
  set v := Real.sqrt (Γ / α)
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hu_gt_one : 1 < u := by
    dsimp only [u]; conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (div_pos hΓ hα))
  have hprod : (u + v) * (u - v) = 1 := sqrt_one_add_div_mul_sub hα hΓ.le
  have humv_lt_one : u - v < 1 := by nlinarith
  refine ⟨σ₁ * ((1 + u + v) / 2), by positivity, by nlinarith, ?_⟩
  rw [satisfiesMixedAllocationRegime_iff, mul_div_cancel_left₀ _ hσ₁.ne']
  exact ⟨by linarith, by linarith⟩

/-- Risk-volatility reversal in sub-region ($\mathrm{b}_1$) ($\sigma_2 < \sigma_1$): although a
zero-spread Gaussian arm with volatility $\sigma_2 < \sigma_1$ is strictly dominated at every
state, the DMPS arm with $\Gamma > 0$ strictly dominates the higher-volatility Brownian arm at all
states $x \ge x_+$, making arm `1` the unique greedy Gittins selection at equal-wealth states
$(x, x)$. -/
theorem risk_volatility_reversal_b1 {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hvol : σ₂ < σ₁)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) :
    (∀ x : ℝ, dmpsGittinsFormula σ₂ α 0 h x < bmGittinsFormula σ₁ α h x) ∧
      (∀ x ≥ upperAllocationThreshold σ₁ σ₂ α Γ,
        bmGittinsFormula σ₁ α h x < dmpsGittinsFormula σ₂ α Γ h x ∧
          IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 1 ∧
          ¬ IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 0) := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [dmpsGittinsFormula_zero_spread hσ₂ hα h x]
    exact bmGittinsFormula_strictMono_sigma hadm x hvol
  · have hlt := bmGittinsFormula_lt_dmps_of_ge_upperThreshold hΓ hσ₁ hσ₂ hadm hreg hx
    exact ⟨hlt, greedy_arm_one_of_bm_lt_dmps hlt⟩

/-- Risk-volatility reversal in sub-region ($\mathrm{b}_2$) ($\sigma_1 < \sigma_2$): although a
zero-spread Gaussian arm with volatility $\sigma_2 > \sigma_1$ strictly dominates at every state,
there exists a lower wealth threshold $x_-$ below which the lower-volatility Brownian arm strictly
dominates the DMPS arm, making arm `0` the unique greedy Gittins selection at equal-wealth states
$(x, x)$. -/
theorem risk_volatility_reversal_b2 {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hvol : σ₁ < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) :
    (∀ x : ℝ, bmGittinsFormula σ₁ α h x < dmpsGittinsFormula σ₂ α 0 h x) ∧
      ∃ x_minus : ℝ, ∀ x < x_minus,
        dmpsGittinsFormula σ₂ α Γ h x < bmGittinsFormula σ₁ α h x ∧
          IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 0 ∧
          ¬ IsGittinsGreedySelection (twoArmGittinsIndex σ₁ σ₂ α Γ h) (fun _ ↦ x) 1 := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [dmpsGittinsFormula_zero_spread hσ₂ hα h x]
    exact bmGittinsFormula_strictMono_sigma hadm x hvol
  · obtain ⟨x_minus, hx_minus⟩ := exists_lowerAllocationThreshold hΓ hσ₁ hσ₂ hadm hreg
    exact ⟨x_minus, fun x hx ↦ ⟨hx_minus x hx, greedy_arm_zero_of_dmps_lt_bm (hx_minus x hx)⟩⟩

/-- Upper integral bound
$\alpha \Delta(x) \le \int_0^\infty h'(x + u)\left(e^{-(B - A)u} - e^{-B_0 u}\right)
\frac{1 - K y(x) e^{-2 A u}}{1 + y(x)}\,\mathrm{d}u$ governing the boundary behavior of the upper
threshold $x_+$ in the mixed-allocation regime. -/
theorem mul_gittinsIndexDiff_le_regimeRatioK_integral {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hΓ : 0 < Γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) (x : ℝ) :
    α * gittinsIndexDiff σ₁ σ₂ α Γ h x ≤
      ∫ u in Ioi (0 : ℝ), deriv h (x + u) *
        (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u)) *
        ((1 - regimeRatioK σ₁ σ₂ α Γ * dmpsWeightRatioY σ₂ α Γ x *
          Real.exp (-2 * dmpsRateA σ₂ Γ * u)) / (1 + dmpsWeightRatioY σ₂ α Γ x)) := by
  have hα : 0 < α := (isAdmissibleRewardStructure_iff.mp hadm).1
  rcases (satisfiesMixedAllocationRegime_iff_rates hσ₁ hσ₂ hα hΓ).mp hreg with ⟨hsub, hadd⟩
  let y := dmpsWeightRatioY σ₂ α Γ x
  have hy_pos : 0 < y := dmpsWeightRatioY_pos hσ₂ hα hΓ.le x
  have h1y_pos : 0 < 1 + y := by linarith
  let κ := regimeRatioK σ₁ σ₂ α Γ
  rw [mul_gittinsIndexDiff_eq_deriv_integral hadm hσ₁ hσ₂ hΓ.le x]
  have hint_lhs : IntegrableOn (fun u ↦ deriv h (x + u) *
      (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u) -
        (y / (1 + y)) * (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
          Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u)))) (Ioi 0) volume :=
    (integrableOn_deriv_dmps_kernel hadm hσ₁ hσ₂ hΓ.le x
      (1 - y / (1 + y)) (-1) (y / (1 + y))).congr_fun
      (fun u _ ↦ by ring) measurableSet_Ioi
  have hint_base := integrableOn_deriv_dmps_kernel hadm hσ₁ hσ₂ hΓ.le x
    (1 / (1 + y)) (-1 / (1 + y)) (-((κ * y) / (1 + y)))
  have hB0_2A : 0 < bmRateB0 σ₁ α + 2 * dmpsRateA σ₂ Γ := by
    have h1 := bmRateB0_pos hσ₁ hα; have h2 := dmpsRateA_pos hσ₂ hΓ; positivity
  have hint_b02A := (integrableOn_deriv_reward_mul_exp hadm hB0_2A x).const_mul ((κ * y) / (1 + y))
  have hint_rhs : IntegrableOn (fun u ↦ deriv h (x + u) *
      (Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) - Real.exp (-bmRateB0 σ₁ α * u)) *
      ((1 - κ * y * Real.exp (-2 * dmpsRateA σ₂ Γ * u)) / (1 + y))) (Ioi 0) volume := by
    refine (hint_base.add hint_b02A).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    have he1 : Real.exp (-(dmpsRateB σ₂ α Γ + dmpsRateA σ₂ Γ) * u) =
        Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) *
          Real.exp (-2 * dmpsRateA σ₂ Γ * u) := by rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(bmRateB0 σ₁ α + 2 * dmpsRateA σ₂ Γ) * u) =
        Real.exp (-bmRateB0 σ₁ α * u) * Real.exp (-2 * dmpsRateA σ₂ Γ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1, he2]; ring
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hmvt := one_add_regimeRatioK_mul_exp_le_kernel_ratio hsub hadd hu
  have hdiff_pos : 0 < Real.exp (-(dmpsRateB σ₂ α Γ - dmpsRateA σ₂ Γ) * u) -
      Real.exp (-bmRateB0 σ₁ α * u) := by rw [sub_pos, Real.exp_lt_exp]; nlinarith
  rw [factored_kernel_identity hdiff_pos.ne', ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hadm.deriv_nonneg (x + u)) hdiff_pos.le)
  have h1 := mul_le_mul_of_nonneg_left hmvt (div_pos hy_pos h1y_pos).le
  have h2 : 1 - (y / (1 + y)) * (1 + κ * Real.exp (-2 * dmpsRateA σ₂ Γ * u)) =
      (1 - κ * y * Real.exp (-2 * dmpsRateA σ₂ Γ * u)) / (1 + y) := by
    field_simp [h1y_pos.ne']; ring
  linarith

/-- Concrete non-vacuity witness: the hyperbolic-tangent admissible reward structure
`tanhReward 1 0 1` at equal volatilities $\sigma_1 = \sigma_2 = 1$ and spread $\Gamma = 1$
inhabits `SatisfiesMixedAllocationRegime` and exhibits both state allocation thresholds. -/
theorem tanhReward_exhibits_mixed_allocation_thresholds :
    IsAdmissibleRewardStructure (tanhReward 1 0 1) 1 0 1 ∧
      SatisfiesMixedAllocationRegime 1 1 1 1 ∧
      ∃ x_plus x_minus : ℝ,
        (∀ x > x_plus,
          bmGittinsFormula 1 1 (tanhReward 1 0 1) x <
            dmpsGittinsFormula 1 1 1 (tanhReward 1 0 1) x) ∧
        (∀ x < x_minus,
          dmpsGittinsFormula 1 1 1 (tanhReward 1 0 1) x <
            bmGittinsFormula 1 1 (tanhReward 1 0 1) x) := by
  have hadm := isAdmissibleRewardStructure_tanhReward zero_lt_one zero_lt_one
  have hreg : SatisfiesMixedAllocationRegime 1 1 1 1 := by
    rw [satisfiesMixedAllocationRegime_iff]
    have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hs2_lt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : Real.sqrt (1 + (1 : ℝ) / 1) = Real.sqrt 2 := by norm_num
    have h2 : Real.sqrt ((1 : ℝ) / 1) = 1 := by norm_num
    rw [h1, h2, div_one]
    exact ⟨by linarith, by linarith⟩
  exact ⟨hadm, hreg,
    optimal_allocation_thresholds zero_lt_one zero_lt_one zero_lt_one hadm hreg⟩

end Papers.arxiv_2311_13461
