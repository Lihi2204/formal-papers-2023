module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sapna Thapar, Deepak Mishra, Derrick Wing
   Kwan Ng, Ravikant Saini, "Secrecy Outage Probability Analysis for Downlink Untrusted NOMA
   Under Practical SIC Error", arXiv:2308.08804 (v1), https://arxiv.org/abs/2308.08804. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08804.WeightedVsExactSOP

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# High-SNR Asymptotic Secrecy Outage Probabilities, Upper Bounds, and Convergence

Formalizes high-SNR asymptotic SOP approximations (`\label{SOP_asy_1}`, `\label{sop1_asy_i}`,
`\label{SOP_asy_2}`, `\label{sop2_asy_i}`), strict finite-SNR upper bounds, Lebesgue dominated
convergence to `exactSOP1Limit` / `exactSOP2Limit`, and high-SNR error-floor and SNR-gap collapse
theorems from `arXiv:2308.08804v1`.

## Main declarations

* Asymptotic SOP definitions: `imperfectAsySOP1`, `imperfectAsySOP2`, `perfectAsySOP1`,
  `perfectAsySOP2`, `sop1WeightedAsy`, `sop2WeightedAsy`, `exactSOP1Asy`, `exactSOP2Asy`,
  `exactSOP1Limit`, `exactSOP2Limit`.
* Strict finite-SNR dominance: `imperfectIntegralSOP1_lt_imperfectAsySOP1`,
  `perfectSOP1_lt_perfectAsySOP1`, `sop1Weighted_lt_sop1WeightedAsy`, `exactSOP1_lt_exactSOP1Asy`,
  `exactSOP1_lt_imperfectAsySOP1_of_Z1_nonpos`, and $U_2$ counterparts.
* Dominated convergence & Section `\label{section7}` limits: `tendsto_exactSOP1_atTop`,
  `tendsto_exactSOP1_sub_weightedAsy`, `tendsto_exactSOP1_sub_asy`,
  `exactSOP1Limit_eq_zero_of_le`, `exactSOP1Limit_pos_of_gt`, `exactSOP1Limit_strictMono_zeta`,
  `tendsto_exactSOP1_sub_two_snrs`, and $U_2$ / branch counterparts.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Sections `\label{section5}` and `\label{section7}`):
Equations `\label{SOP_asy_1}`, `\label{sop1_asy_i}`, `\label{SOP_asy_2}`, `\label{sop2_asy_i}`,
`[globecom]` perfect-SIC asymptotics, and Section `\label{section7}` high-SNR floor analysis.

## Formalization notes

Equations `\label{SOP_asy_1}` and `\label{SOP_asy_2}` retain the marginal factorization of
`\label{SOP_1}` and `\label{SOP_2}`, whereas `exactSOP1Asy` and `exactSOP2Asy` incorporate the
proposed piecewise threshold; both converge to `exactSOP1Limit` and `exactSOP2Limit` as
$\rho_t \to \infty$ (`tendsto_exactSOP1_sub_weightedAsy`, `tendsto_exactSOP2_sub_weightedAsy`).
-/

public section

namespace Papers.arxiv_2308_08804

open MeasureTheory ProbabilityTheory Set Filter Topology

section AsymptoticSOPDefinitions

/-- Equation `\label{sop1_asy_i}`: asymptotic imperfect-SIC SOP $\widehat{S}_1^i$ for $U_1$. -/
noncomputable def imperfectAsySOP1 (α ρ_t γ_th ζ Rth1 lam₁ : ℝ) : ℝ :=
  1 - Real.exp (-quadW1Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) / lam₁)
theorem imperfectAsySOP1_def (α ρ_t γ_th ζ Rth1 lam₁ : ℝ) :
    imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁ =
      1 - Real.exp (-quadW1Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) / lam₁) := by rfl

/-- Equation `\label{sop2_asy_i}`: asymptotic imperfect-SIC SOP $\widehat{S}_2^i$ for $U_2$. -/
noncomputable def imperfectAsySOP2 (α ρ_t γ_th ζ Rth2 lam₂ : ℝ) : ℝ :=
  1 - Real.exp (-quadW2Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2) / lam₂)
theorem imperfectAsySOP2_def (α ρ_t γ_th ζ Rth2 lam₂ : ℝ) :
    imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂ =
      1 - Real.exp (-quadW2Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2) / lam₂) := by rfl

/-- High-SNR asymptotic perfect-SIC SOP $\widehat{S}_1^p$ for strong user $U_1$. -/
noncomputable def perfectAsySOP1 (α ρ_t Rth1 lam₁ : ℝ) : ℝ :=
  1 - Real.exp (-perfectW1Asy α ρ_t ((2 : ℝ) ^ Rth1) / lam₁)
theorem perfectAsySOP1_def (α ρ_t Rth1 lam₁ : ℝ) :
    perfectAsySOP1 α ρ_t Rth1 lam₁ =
      1 - Real.exp (-perfectW1Asy α ρ_t ((2 : ℝ) ^ Rth1) / lam₁) := by rfl

/-- Closed-form `[globecom]` expression for `perfectAsySOP1`. -/
theorem perfectAsySOP1_eq_globecom (α ρ_t Rth1 lam₁ : ℝ) :
    perfectAsySOP1 α ρ_t Rth1 lam₁ =
      1 - Real.exp (((2 : ℝ) ^ Rth1 + α - 1) / (α * (α - 1) * ρ_t * lam₁)) := by
  rw [perfectAsySOP1_def, perfectW1Asy_def, ← div_neg, div_div]; congr 2; congr 1 <;> ring

/-- High-SNR asymptotic perfect-SIC SOP $\widehat{S}_2^p$ for weak user $U_2$. -/
noncomputable def perfectAsySOP2 (α ρ_t Rth2 lam₂ : ℝ) : ℝ :=
  1 - Real.exp (-perfectW2Asy α ρ_t ((2 : ℝ) ^ Rth2) / lam₂)
theorem perfectAsySOP2_def (α ρ_t Rth2 lam₂ : ℝ) :
    perfectAsySOP2 α ρ_t Rth2 lam₂ =
      1 - Real.exp (-perfectW2Asy α ρ_t ((2 : ℝ) ^ Rth2) / lam₂) := by rfl

/-- Exchange symmetry `imperfectAsySOP2 α = imperfectAsySOP1 (1 - α)`. -/
theorem imperfectAsySOP2_eq_imperfectAsySOP1 (α ρ_t γ_th ζ Rth2 lam₂ : ℝ) :
    imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂ =
      imperfectAsySOP1 (1 - α) ρ_t γ_th ζ Rth2 lam₂ := by
  rw [imperfectAsySOP2_def, imperfectAsySOP1_def, quadW2Asy_eq_quadW1Asy]

/-- Exchange symmetry `perfectAsySOP2 α = perfectAsySOP1 (1 - α)`. -/
theorem perfectAsySOP2_eq_perfectAsySOP1 (α ρ_t Rth2 lam₂ : ℝ) :
    perfectAsySOP2 α ρ_t Rth2 lam₂ = perfectAsySOP1 (1 - α) ρ_t Rth2 lam₂ := by
  rw [perfectAsySOP2_def, perfectAsySOP1_def, perfectW2Asy_eq_perfectW1Asy]

/-- Closed-form `[globecom]` expression for `perfectAsySOP2`. -/
theorem perfectAsySOP2_eq_globecom (α ρ_t Rth2 lam₂ : ℝ) :
    perfectAsySOP2 α ρ_t Rth2 lam₂ =
      1 - Real.exp (((2 : ℝ) ^ Rth2 - α) / (α * (α - 1) * ρ_t * lam₂)) := by
  rw [perfectAsySOP2_eq_perfectAsySOP1, perfectAsySOP1_eq_globecom]; congr 2; congr 1 <;> ring

/-- Equation `\label{SOP_asy_1}`: marginal-weighted high-SNR asymptotic SOP $\widehat{S}_1$. -/
noncomputable def sop1WeightedAsy (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) : ℝ :=
  sicFailProb1 α ρ_t γ_th lam₁ lam₂ * imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁ +
    (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) * perfectAsySOP1 α ρ_t Rth1 lam₁
theorem sop1WeightedAsy_def (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    sop1WeightedAsy α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      sicFailProb1 α ρ_t γ_th lam₁ lam₂ * imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁ +
        (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) * perfectAsySOP1 α ρ_t Rth1 lam₁ := by rfl

/-- Equation `\label{SOP_asy_2}`: marginal-weighted high-SNR asymptotic SOP $\widehat{S}_2$. -/
noncomputable def sop2WeightedAsy (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) : ℝ :=
  sicFailProb2 α ρ_t γ_th lam₁ lam₂ * imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂ +
    (1 - sicFailProb2 α ρ_t γ_th lam₁ lam₂) * perfectAsySOP2 α ρ_t Rth2 lam₂
theorem sop2WeightedAsy_def (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    sop2WeightedAsy α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      sicFailProb2 α ρ_t γ_th lam₁ lam₂ * imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂ +
        (1 - sicFailProb2 α ρ_t γ_th lam₁ lam₂) * perfectAsySOP2 α ρ_t Rth2 lam₂ := by rfl

/-- Exchange symmetry `sop2WeightedAsy α = sop1WeightedAsy (1 - α)`. -/
theorem sop2WeightedAsy_eq_sop1WeightedAsy {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2WeightedAsy α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      sop1WeightedAsy (1 - α) ρ_t γ_th ζ Rth2 lam₂ lam₁ := by
  rw [sop2WeightedAsy_def, sop1WeightedAsy_def, sicFailProb2_eq_sicFailProb1 h₁ h₂,
    imperfectAsySOP2_eq_imperfectAsySOP1, perfectAsySOP2_eq_perfectAsySOP1]

/-- Proposed-threshold high-SNR upper envelope for `exactSOP1`. -/
noncomputable def exactSOP1Asy (α ρ_t γ_th ζ Rth1 lam₁ : ℝ) : ℝ :=
  1 - Real.exp (-max (quadW1Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (perfectW1Asy α ρ_t ((2 : ℝ) ^ Rth1)) / lam₁)
theorem exactSOP1Asy_def (α ρ_t γ_th ζ Rth1 lam₁ : ℝ) :
    exactSOP1Asy α ρ_t γ_th ζ Rth1 lam₁ =
      1 - Real.exp (-max (quadW1Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
        (perfectW1Asy α ρ_t ((2 : ℝ) ^ Rth1)) / lam₁) := by rfl

/-- Proposed-threshold high-SNR upper envelope for `exactSOP2`. -/
noncomputable def exactSOP2Asy (α ρ_t γ_th ζ Rth2 lam₂ : ℝ) : ℝ :=
  1 - Real.exp (-max (quadW2Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2))
    (perfectW2Asy α ρ_t ((2 : ℝ) ^ Rth2)) / lam₂)
theorem exactSOP2Asy_def (α ρ_t γ_th ζ Rth2 lam₂ : ℝ) :
    exactSOP2Asy α ρ_t γ_th ζ Rth2 lam₂ =
      1 - Real.exp (-max (quadW2Asy α ρ_t γ_th ζ ((2 : ℝ) ^ Rth2))
        (perfectW2Asy α ρ_t ((2 : ℝ) ^ Rth2)) / lam₂) := by rfl

/-- Exchange symmetry `exactSOP2Asy α = exactSOP1Asy (1 - α)`. -/
theorem exactSOP2Asy_eq_exactSOP1Asy (α ρ_t γ_th ζ Rth2 lam₂ : ℝ) :
    exactSOP2Asy α ρ_t γ_th ζ Rth2 lam₂ = exactSOP1Asy (1 - α) ρ_t γ_th ζ Rth2 lam₂ := by
  rw [exactSOP2Asy_def, exactSOP1Asy_def, quadW2Asy_eq_quadW1Asy, perfectW2Asy_eq_perfectW1Asy]

/-- Infinite-SNR limit $1 - \exp(-W_{1,\infty} / \lambda_1)$ of `exactSOP1`. -/
noncomputable def exactSOP1Limit (α γ_th ζ Rth1 lam₁ : ℝ) : ℝ :=
  1 - Real.exp (-quadW1Limit α γ_th ζ ((2 : ℝ) ^ Rth1) / lam₁)
theorem exactSOP1Limit_def (α γ_th ζ Rth1 lam₁ : ℝ) :
    exactSOP1Limit α γ_th ζ Rth1 lam₁ =
      1 - Real.exp (-quadW1Limit α γ_th ζ ((2 : ℝ) ^ Rth1) / lam₁) := by rfl

/-- Infinite-SNR limit $1 - \exp(-W_{2,\infty} / \lambda_2)$ of `exactSOP2`. -/
noncomputable def exactSOP2Limit (α γ_th ζ Rth2 lam₂ : ℝ) : ℝ :=
  1 - Real.exp (-quadW2Limit α γ_th ζ ((2 : ℝ) ^ Rth2) / lam₂)
theorem exactSOP2Limit_def (α γ_th ζ Rth2 lam₂ : ℝ) :
    exactSOP2Limit α γ_th ζ Rth2 lam₂ =
      1 - Real.exp (-quadW2Limit α γ_th ζ ((2 : ℝ) ^ Rth2) / lam₂) := by rfl

/-- Exchange symmetry `exactSOP2Limit α = exactSOP1Limit (1 - α)`. -/
theorem exactSOP2Limit_eq_exactSOP1Limit (α γ_th ζ Rth2 lam₂ : ℝ) :
    exactSOP2Limit α γ_th ζ Rth2 lam₂ = exactSOP1Limit (1 - α) γ_th ζ Rth2 lam₂ := by
  rw [exactSOP2Limit_def, exactSOP1Limit_def, quadW2Limit_eq_quadW1Limit]

end AsymptoticSOPDefinitions

section FiniteSNRUpperBounds

private lemma ite_eq_posOutageIntegrand (lam₁ : ℝ) (f : ℝ → ℝ) :
    (fun y ↦ if 0 < y then 1 - Real.exp (-f y / lam₁) else 0) = posOutageIntegrand lam₁ f :=
  funext fun y ↦ (posOutageIntegrand_def lam₁ f y).symm

private lemma integral_posOutageIntegrand_lt_const {lam₁ lam₂ c : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_nn : ∀ y, 0 < y → 0 ≤ f y) (hfc : ∀ y, 0 < y → f y < c) :
    ∫ y, posOutageIntegrand lam₁ f y ∂expMeasure lam₂⁻¹ < 1 - Real.exp (-c / lam₁) := by
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  let b : ℝ := 1 - Real.exp (-c / lam₁)
  let g : ℝ → ℝ := fun y ↦ b - posOutageIntegrand lam₁ f y
  have hc_pos : 0 < c := (hf_nn 1 zero_lt_one).trans_lt (hfc 1 zero_lt_one)
  have hb_nn : 0 ≤ b := by
    have harg : -c / lam₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le) h₁.le
    linarith [Real.exp_le_one_iff.mpr harg]
  have hint_f := integrable_posOutageIntegrand h₁ h₂ hf hf_nn
  have hg_pos_Ioi : ∀ y ∈ Ioi (0 : ℝ), 0 < g y := by
    intro y hy
    have hexp : Real.exp (-c / lam₁) < Real.exp (-f y / lam₁) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg (hfc y hy)) h₁)
    dsimp only [g, b]; simp only [posOutageIntegrand_def, mem_Ioi.mp hy, ↓reduceIte]; linarith
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    by_cases hy : 0 < y
    · exact (hg_pos_Ioi y hy).le
    · dsimp only [g]; simp only [posOutageIntegrand_def, hy, ↓reduceIte, sub_zero]; exact hb_nn
  have hIoi_pos : 0 < (expMeasure lam₂⁻¹) (Ioi 0) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure (inv_pos.mpr h₂) 0]; simp
  have hpos : 0 < ∫ y, g y ∂expMeasure lam₂⁻¹ :=
    (integral_pos_iff_support_of_nonneg hg_nn ((integrable_const b).sub hint_f)).2
      (hIoi_pos.trans_le (measure_mono fun y hy ↦ (hg_pos_Ioi y hy).ne'))
  have hsub : ∫ y, g y ∂expMeasure lam₂⁻¹ =
      b - ∫ y, posOutageIntegrand lam₁ f y ∂expMeasure lam₂⁻¹ := by
    rw [integral_sub (integrable_const b) hint_f, integral_const]; simp
  linarith

private lemma convex_comb_lt {p a₁ b₁ a₂ b₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    p * a₁ + (1 - p) * a₂ < p * b₁ + (1 - p) * b₂ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [h₂]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hp_pos)
      (mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hp1))

/-- Strict finite-SNR dominance $S_1^i < \widehat{S}_1^i$ for strong user $U_1$. -/
theorem imperfectIntegralSOP1_lt_imperfectAsySOP1 {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ <
      imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [imperfectIntegralSOP1_def, ← integral_posOutageIntegrand_eq_Ioi h₂, imperfectAsySOP1_def]
  exact integral_posOutageIntegrand_lt_const h₁ h₂
    (measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁.le hρ hγ hζ hPi hy).le)
    (fun y hy ↦ quadW1_lt_quadW1Asy hα₀ hα₁ hρ hγ hζ hPi hy)

/-- Strict finite-SNR dominance $S_2^i < \widehat{S}_2^i$ for weak user $U_2$. -/
theorem imperfectIntegralSOP2_lt_imperfectAsySOP2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ <
      imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂ := by
  rw [imperfectIntegralSOP2_eq_imperfectIntegralSOP1, imperfectAsySOP2_eq_imperfectAsySOP1]
  exact imperfectIntegralSOP1_lt_imperfectAsySOP1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    hρ hγ hζ hR h₂ h₁

/-- Strict finite-SNR dominance $S_1^p < \widehat{S}_1^p$ for strong user $U_1$. -/
theorem perfectSOP1_lt_perfectAsySOP1 {α ρ_t Rth1 lam₁ lam₂ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hρ : 0 < ρ_t) (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP1 α ρ_t Rth1 lam₁ lam₂ < perfectAsySOP1 α ρ_t Rth1 lam₁ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [perfectSOP1_eq_integral_expMeasure hα₀ hα₁.le hρ hR h₁ h₂, ite_eq_posOutageIntegrand,
    perfectAsySOP1_def]
  exact integral_posOutageIntegrand_lt_const h₁ h₂ (measurable_perfectW1 α ρ_t ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le)
    (fun y hy ↦ perfectW1_lt_perfectW1Asy hα₀ hα₁ hρ hPi hy.le)

/-- Strict finite-SNR dominance $S_2^p < \widehat{S}_2^p$ for weak user $U_2$. -/
theorem perfectSOP2_lt_perfectAsySOP2 {α ρ_t Rth2 lam₁ lam₂ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hρ : 0 < ρ_t) (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP2 α ρ_t Rth2 lam₁ lam₂ < perfectAsySOP2 α ρ_t Rth2 lam₂ := by
  rw [perfectSOP2_eq_perfectSOP1 h₁ h₂, perfectAsySOP2_eq_perfectAsySOP1]
  exact perfectSOP1_lt_perfectAsySOP1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hR h₂ h₁

/-- Strict finite-SNR dominance `sop1Weighted < sop1WeightedAsy`. -/
theorem sop1Weighted_lt_sop1WeightedAsy {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ < sop1WeightedAsy α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  rw [sop1Weighted_def, sop1WeightedAsy_def]
  exact convex_comb_lt (sicFailProb1_nonneg _ _ _ _ _) (sicFailProb1_le_one _ _ _ _ _)
    (imperfectIntegralSOP1_lt_imperfectAsySOP1 hα₀ hα₁ hρ hγ hζ hR h₁ h₂)
    (perfectSOP1_lt_perfectAsySOP1 hα₀ hα₁ hρ hR h₁ h₂)

/-- Strict finite-SNR dominance `sop2Weighted < sop2WeightedAsy`. -/
theorem sop2Weighted_lt_sop2WeightedAsy {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ < sop2WeightedAsy α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [sop2Weighted_eq_sop1Weighted h₁ h₂, sop2WeightedAsy_eq_sop1WeightedAsy h₁ h₂]
  exact sop1Weighted_lt_sop1WeightedAsy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁

/-- Strict finite-SNR dominance `exactSOP1 < exactSOP1Asy`. -/
theorem exactSOP1_lt_exactSOP1Asy {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ < exactSOP1Asy α ρ_t γ_th ζ Rth1 lam₁ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [exactSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hγ hζ hR h₁ h₂, ite_eq_posOutageIntegrand,
    exactSOP1Asy_def]
  refine integral_posOutageIntegrand_lt_const h₁ h₂
    (measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _))
    fun y hy ↦ max_lt
      ((quadW1_lt_quadW1Asy hα₀ hα₁ hρ hγ.le hζ hPi hy).trans_le (le_max_left _ _))
      ((perfectW1_lt_perfectW1Asy hα₀ hα₁ hρ hPi hy.le).trans_le (le_max_right _ _))

/-- Strict finite-SNR dominance `exactSOP2 < exactSOP2Asy`. -/
theorem exactSOP2_lt_exactSOP2Asy {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ < exactSOP2Asy α ρ_t γ_th ζ Rth2 lam₂ := by
  rw [exactSOP2_eq_exactSOP1 h₁ h₂, exactSOP2Asy_eq_exactSOP1Asy]
  exact exactSOP1_lt_exactSOP1Asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁

/-- When $Z_1 \le 0$, `sop1WeightedAsy` equals `imperfectAsySOP1`. -/
theorem sop1WeightedAsy_eq_imperfectAsySOP1_of_Z1_nonpos {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hZ : Z1 α γ_th ρ_t ≤ 0)
    (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂) :
    sop1WeightedAsy α ρ_t γ_th ζ Rth1 lam₁ lam₂ = imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁ := by
  have hnot : ¬ α < 1 / (1 + γ_th) := not_lt.mpr ((Z1_nonpos_iff hρ hγ).1 hZ)
  have hfail : sicFailProb1 α ρ_t γ_th lam₁ lam₂ = 1 := by
    rw [sicFailProb1_eq hα₀ hρ hγ h₁ h₂]; simp only [hnot, ↓reduceIte]
  rw [sop1WeightedAsy_def, hfail, one_mul, sub_self, zero_mul, add_zero]

/-- When $Z_2 \le 0$, `sop2WeightedAsy` equals `imperfectAsySOP2`. -/
theorem sop2WeightedAsy_eq_imperfectAsySOP2_of_Z2_nonpos {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hZ : Z2 α γ_th ρ_t ≤ 0)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2WeightedAsy α ρ_t γ_th ζ Rth2 lam₁ lam₂ = imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂ := by
  rw [sop2WeightedAsy_eq_sop1WeightedAsy h₁ h₂, imperfectAsySOP2_eq_imperfectAsySOP1]
  rw [Z2_eq_Z1] at hZ
  exact sop1WeightedAsy_eq_imperfectAsySOP1_of_Z1_nonpos (sub_nonneg.mpr hα₁) hρ hγ hZ h₂ h₁.le

/-- When $Z_1 \le 0$, `exactSOP1 < imperfectAsySOP1`. -/
theorem exactSOP1_lt_imperfectAsySOP1_of_Z1_nonpos {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (hZ : Z1 α γ_th ρ_t ≤ 0) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ < imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁ := by
  rw [← sop1Weighted_eq_exactSOP1_of_Z1_nonpos hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂,
    ← sop1WeightedAsy_eq_imperfectAsySOP1_of_Z1_nonpos hα₀.le hρ hγ hZ h₁ h₂.le]
  exact sop1Weighted_lt_sop1WeightedAsy hα₀ hα₁ hρ hγ.le hζ hR h₁ h₂

/-- When $Z_2 \le 0$, `exactSOP2 < imperfectAsySOP2`. -/
theorem exactSOP2_lt_imperfectAsySOP2_of_Z2_nonpos {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (hZ : Z2 α γ_th ρ_t ≤ 0) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ < imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂ := by
  rw [exactSOP2_eq_exactSOP1 h₁ h₂, imperfectAsySOP2_eq_imperfectAsySOP1]
  rw [Z2_eq_Z1] at hZ
  exact exactSOP1_lt_imperfectAsySOP1_of_Z1_nonpos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    hρ hγ hζ hR hZ h₂ h₁

end FiniteSNRUpperBounds

section HighSNRDominatedConvergence

private lemma tendsto_one_sub_exp_div {ι : Type*} {l : Filter ι} {g : ι → ℝ} {L lam₁ : ℝ}
    (hg : Tendsto g l (nhds L)) :
    Tendsto (fun t ↦ 1 - Real.exp (-g t / lam₁)) l (nhds (1 - Real.exp (-L / lam₁))) :=
  tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp (hg.neg.div_const lam₁))

private lemma tendsto_integral_posOutageIntegrand_atTop {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) {W : ℝ → ℝ → ℝ} {W_lim : ℝ}
    (hW_meas : ∀ ρ_t, Measurable (W ρ_t))
    (hW_nn : ∀ᶠ ρ_t in atTop, ∀ y, 0 < y → 0 ≤ W ρ_t y)
    (hW_lim : ∀ y, 0 < y → Tendsto (fun ρ_t ↦ W ρ_t y) atTop (nhds W_lim)) :
    Tendsto (fun ρ_t ↦ ∫ y, posOutageIntegrand lam₁ (W ρ_t) y ∂expMeasure lam₂⁻¹)
      atTop (nhds (1 - Real.exp (-W_lim / lam₁))) := by
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  let f : ℝ → ℝ := fun y ↦ if 0 < y then 1 - Real.exp (-W_lim / lam₁) else 0
  have hf_int : ∫ y, f y ∂expMeasure lam₂⁻¹ = 1 - Real.exp (-W_lim / lam₁) := by
    have hae : f =ᵐ[expMeasure lam₂⁻¹] fun _ ↦ 1 - Real.exp (-W_lim / lam₁) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₂⁻¹] with y hy; simp [f, hy]
    rw [integral_congr_ae hae, integral_const]; simp
  rw [← hf_int]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (Eventually.of_forall fun ρ_t ↦
      (measurable_posOutageIntegrand (hW_meas ρ_t)).aestronglyMeasurable)
    ?_ (integrable_const 1) ?_
  · filter_upwards [hW_nn] with ρ_t hnn
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_of_nonneg (posOutageIntegrand_nonneg h₁ hnn y)]
    exact posOutageIntegrand_le_one y
  · filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₂⁻¹] with y hy
    have heq : (fun ρ_t ↦ posOutageIntegrand lam₁ (W ρ_t) y) =
        fun ρ_t ↦ 1 - Real.exp (-W ρ_t y / lam₁) := by
      funext ρ_t; simp only [posOutageIntegrand_def, hy, ↓reduceIte]
    rw [heq]; dsimp only [f]; simp only [hy, ↓reduceIte]
    exact tendsto_one_sub_exp_div (hW_lim y hy)

/-- High-SNR convergence of `imperfectAsySOP1` to `exactSOP1Limit`. -/
theorem tendsto_imperfectAsySOP1_atTop {α γ_th ζ Rth1 lam₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun ρ_t ↦ imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁) atTop
      (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)) :=
  tendsto_one_sub_exp_div (tendsto_quadW1Asy_atTop hα₀ hα₁)

/-- High-SNR convergence of `imperfectAsySOP2` to `exactSOP2Limit`. -/
theorem tendsto_imperfectAsySOP2_atTop {α γ_th ζ Rth2 lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun ρ_t ↦ imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂) atTop
      (nhds (exactSOP2Limit α γ_th ζ Rth2 lam₂)) := by
  simp_rw [imperfectAsySOP2_eq_imperfectAsySOP1, exactSOP2Limit_eq_exactSOP1Limit]
  exact tendsto_imperfectAsySOP1_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)

/-- High-SNR convergence of `perfectAsySOP1` to $0$. -/
theorem tendsto_perfectAsySOP1_atTop (α Rth1 lam₁ : ℝ) :
    Tendsto (fun ρ_t ↦ perfectAsySOP1 α ρ_t Rth1 lam₁) atTop (nhds 0) := by
  simpa [perfectAsySOP1_def] using
    tendsto_one_sub_exp_div (lam₁ := lam₁) (tendsto_perfectW1Asy_atTop α ((2 : ℝ) ^ Rth1))

/-- High-SNR convergence of `perfectAsySOP2` to $0$. -/
theorem tendsto_perfectAsySOP2_atTop (α Rth2 lam₂ : ℝ) :
    Tendsto (fun ρ_t ↦ perfectAsySOP2 α ρ_t Rth2 lam₂) atTop (nhds 0) := by
  simp_rw [perfectAsySOP2_eq_perfectAsySOP1]; exact tendsto_perfectAsySOP1_atTop (1 - α) Rth2 lam₂

/-- High-SNR convergence of `imperfectIntegralSOP1` to `exactSOP1Limit`. -/
theorem tendsto_imperfectIntegralSOP1_atTop {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂) atTop
      (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)) := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  simp_rw [imperfectIntegralSOP1_def, ← integral_posOutageIntegrand_eq_Ioi h₂]
  exact tendsto_integral_posOutageIntegrand_atTop h₁ h₂
    (fun ρ_t ↦ measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hρ _ hy ↦
      (quadW1_pos hα₀ hα₁.le hρ hγ hζ hPi hy).le)
    (fun _ hy ↦ tendsto_quadW1_atTop hα₀ hα₁ hy)

/-- High-SNR convergence of `imperfectIntegralSOP2` to `exactSOP2Limit`. -/
theorem tendsto_imperfectIntegralSOP2_atTop {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂) atTop
      (nhds (exactSOP2Limit α γ_th ζ Rth2 lam₂)) := by
  simp_rw [imperfectIntegralSOP2_eq_imperfectIntegralSOP1, exactSOP2Limit_eq_exactSOP1Limit]
  exact tendsto_imperfectIntegralSOP1_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hγ hζ hR h₂ h₁

/-- High-SNR convergence of `perfectSOP1` to $0$. -/
theorem tendsto_perfectSOP1_atTop {α Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ perfectSOP1 α ρ_t Rth1 lam₁ lam₂) atTop (nhds 0) := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have hlim : Tendsto (fun ρ_t ↦ ∫ y, posOutageIntegrand lam₁
        (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1)) y ∂expMeasure lam₂⁻¹) atTop (nhds 0) := by
    have h0 := tendsto_integral_posOutageIntegrand_atTop h₁ h₂
      (fun ρ_t ↦ measurable_perfectW1 α ρ_t ((2 : ℝ) ^ Rth1))
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hρ _ hy ↦
        perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le)
      (fun _ hy ↦ tendsto_perfectW1_atTop hα₀ hα₁ hPi hy.le)
    simpa using h0
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ρ_t hρ ↦ ?_); dsimp only
  rw [perfectSOP1_eq_integral_expMeasure hα₀ hα₁.le hρ hR h₁ h₂, ite_eq_posOutageIntegrand]

/-- High-SNR convergence of `perfectSOP2` to $0$. -/
theorem tendsto_perfectSOP2_atTop {α Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ perfectSOP2 α ρ_t Rth2 lam₁ lam₂) atTop (nhds 0) := by
  simp_rw [perfectSOP2_eq_perfectSOP1 h₁ h₂]
  exact tendsto_perfectSOP1_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hR h₂ h₁

/-- High-SNR limit of `sicFailProb1`: $0$ when $\alpha < 1/(1 + \gamma_{\mathrm{th}})$,
and $1$ otherwise. -/
theorem tendsto_sicFailProb1_atTop {α γ_th lam₁ lam₂ : ℝ} (hα₀ : 0 ≤ α) (hγ : 0 < γ_th)
    (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂) :
    Tendsto (fun ρ_t ↦ sicFailProb1 α ρ_t γ_th lam₁ lam₂) atTop
      (nhds (if α < 1 / (1 + γ_th) then 0 else 1)) := by
  by_cases hlt : α < 1 / (1 + γ_th)
  · have hcoeff : 0 < (1 - α) - α * γ_th := by rw [lt_div_iff₀ (by linarith)] at hlt; linarith
    have hZ : Tendsto (fun ρ_t ↦ Z1 α γ_th ρ_t * lam₁) atTop atTop := by
      simpa [Z1_def] using (tendsto_id.const_mul_atTop hcoeff).atTop_mul_const h₁
    have hexp : Tendsto (fun ρ_t ↦ -γ_th / (Z1 α γ_th ρ_t * lam₁)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := -γ_th)).mul (tendsto_inv_atTop_zero.comp hZ)
    have hlim : Tendsto (fun ρ_t ↦ 1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.continuous_exp.continuousAt.tendsto.comp hexp)
    simp only [hlt, ↓reduceIte]
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ρ_t hρ ↦ ?_)
    simp only [sicFailProb1_eq hα₀ hρ hγ h₁ h₂, hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ρ_t hρ ↦ ?_)
    simp only [sicFailProb1_eq hα₀ hρ hγ h₁ h₂, hlt, ↓reduceIte]

/-- High-SNR limit of `sicFailProb2`: $0$ when $\gamma_{\mathrm{th}}/(1 + \gamma_{\mathrm{th}})
< \alpha$, else $1$. -/
theorem tendsto_sicFailProb2_atTop {α γ_th lam₁ lam₂ : ℝ} (hα₁ : α ≤ 1) (hγ : 0 < γ_th)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ sicFailProb2 α ρ_t γ_th lam₁ lam₂) atTop
      (nhds (if γ_th / (1 + γ_th) < α then 0 else 1)) := by
  have hiff : 1 - α < 1 / (1 + γ_th) ↔ γ_th / (1 + γ_th) < α := by
    have h1 : 1 - 1 / (1 + γ_th) = γ_th / (1 + γ_th) := by
      field_simp [(by linarith : 1 + γ_th ≠ 0)]; ring
    constructor <;> intro h <;> linarith
  simp_rw [sicFailProb2_eq_sicFailProb1 h₁ h₂, ← hiff]
  exact tendsto_sicFailProb1_atTop (sub_nonneg.mpr hα₁) hγ h₂ h₁.le

/-- When $\alpha \gamma_{\mathrm{th}} \le 1 - \alpha$ or $\zeta = 0$, `exactSOP1Limit = 0`. -/
theorem exactSOP1Limit_eq_zero_of_le {α γ_th ζ Rth1 lam₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth1) (hfloor : α * γ_th ≤ 1 - α ∨ ζ = 0) :
    exactSOP1Limit α γ_th ζ Rth1 lam₁ = 0 := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have hW : quadW1Limit α γ_th ζ ((2 : ℝ) ^ Rth1) = 0 := by
    rcases hfloor with h | rfl
    · exact quadW1Limit_eq_zero_of_le hα₀ hα₁ hζ hPi h
    · simp [quadW1Limit_def]
  simp [exactSOP1Limit_def, hW]

/-- When $(1 - \alpha) \gamma_{\mathrm{th}} \le \alpha$ or $\zeta = 0$, `exactSOP2Limit = 0`. -/
theorem exactSOP2Limit_eq_zero_of_le {α γ_th ζ Rth2 lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth2) (hfloor : (1 - α) * γ_th ≤ α ∨ ζ = 0) :
    exactSOP2Limit α γ_th ζ Rth2 lam₂ = 0 := by
  rw [exactSOP2Limit_eq_exactSOP1Limit]
  exact exactSOP1Limit_eq_zero_of_le (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hζ hR
    (by simpa [sub_sub_cancel] using hfloor)

private lemma tendsto_weighted_sop_atTop {α γ_th ζ Rth1 lam₁ : ℝ} {p I P : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth1)
    (hp : Tendsto p atTop (nhds (if α < 1 / (1 + γ_th) then 0 else 1)))
    (hI : Tendsto I atTop (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)))
    (hP : Tendsto P atTop (nhds 0)) :
    Tendsto (fun ρ_t ↦ p ρ_t * I ρ_t + (1 - p ρ_t) * P ρ_t) atTop
      (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)) := by
  have hcomb := (hp.mul hI).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul hP)
  by_cases hlt : α < 1 / (1 + γ_th)
  · have hlim0 : exactSOP1Limit α γ_th ζ Rth1 lam₁ = 0 := by
      refine exactSOP1Limit_eq_zero_of_le hα₀ hα₁ hζ hR (Or.inl ?_)
      rw [lt_div_iff₀ (by linarith)] at hlt; linarith
    simp only [hlt, ↓reduceIte, zero_mul, sub_zero, one_mul, add_zero] at hcomb; rwa [hlim0]
  · simp only [hlt, ↓reduceIte, one_mul, sub_self, zero_mul, add_zero] at hcomb; exact hcomb

/-- High-SNR convergence of `sop1WeightedAsy` to `exactSOP1Limit`. -/
theorem tendsto_sop1WeightedAsy_atTop {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂) :
    Tendsto (fun ρ_t ↦ sop1WeightedAsy α ρ_t γ_th ζ Rth1 lam₁ lam₂) atTop
      (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)) := by
  simp_rw [sop1WeightedAsy_def]
  exact tendsto_weighted_sop_atTop hα₀ hα₁ hγ hζ hR
    (tendsto_sicFailProb1_atTop hα₀.le hγ h₁ h₂)
    (tendsto_imperfectAsySOP1_atTop hα₀ hα₁) (tendsto_perfectAsySOP1_atTop α Rth1 lam₁)

/-- High-SNR convergence of `sop2WeightedAsy` to `exactSOP2Limit`. -/
theorem tendsto_sop2WeightedAsy_atTop {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ sop2WeightedAsy α ρ_t γ_th ζ Rth2 lam₁ lam₂) atTop
      (nhds (exactSOP2Limit α γ_th ζ Rth2 lam₂)) := by
  simp_rw [sop2WeightedAsy_eq_sop1WeightedAsy h₁ h₂, exactSOP2Limit_eq_exactSOP1Limit]
  exact tendsto_sop1WeightedAsy_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hγ hζ hR h₂ h₁.le

/-- High-SNR convergence of `sop1Weighted` to `exactSOP1Limit`. -/
theorem tendsto_sop1Weighted_atTop {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂) atTop
      (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)) := by
  simp_rw [sop1Weighted_def]
  exact tendsto_weighted_sop_atTop hα₀ hα₁ hγ hζ hR
    (tendsto_sicFailProb1_atTop hα₀.le hγ h₁ h₂.le)
    (tendsto_imperfectIntegralSOP1_atTop hα₀ hα₁ hγ.le hζ hR h₁ h₂)
    (tendsto_perfectSOP1_atTop hα₀ hα₁ hR h₁ h₂)

/-- High-SNR convergence of `sop2Weighted` to `exactSOP2Limit`. -/
theorem tendsto_sop2Weighted_atTop {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂) atTop
      (nhds (exactSOP2Limit α γ_th ζ Rth2 lam₂)) := by
  simp_rw [sop2Weighted_eq_sop1Weighted h₁ h₂, exactSOP2Limit_eq_exactSOP1Limit]
  exact tendsto_sop1Weighted_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hγ hζ hR h₂ h₁

/-- High-SNR convergence of `exactSOP1Asy` to `exactSOP1Limit`. -/
theorem tendsto_exactSOP1Asy_atTop {α γ_th ζ Rth1 lam₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun ρ_t ↦ exactSOP1Asy α ρ_t γ_th ζ Rth1 lam₁) atTop
      (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)) := by
  have h := (tendsto_quadW1Asy_atTop (γ_th := γ_th) (ζ := ζ) (Pi₁ := (2 : ℝ) ^ Rth1)
    hα₀ hα₁).max (tendsto_perfectW1Asy_atTop α ((2 : ℝ) ^ Rth1))
  rw [max_eq_left (quadW1Limit_nonneg _ _ _ _)] at h
  exact tendsto_one_sub_exp_div h

/-- High-SNR convergence of `exactSOP2Asy` to `exactSOP2Limit`. -/
theorem tendsto_exactSOP2Asy_atTop {α γ_th ζ Rth2 lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun ρ_t ↦ exactSOP2Asy α ρ_t γ_th ζ Rth2 lam₂) atTop
      (nhds (exactSOP2Limit α γ_th ζ Rth2 lam₂)) := by
  simp_rw [exactSOP2Asy_eq_exactSOP1Asy, exactSOP2Limit_eq_exactSOP1Limit]
  exact tendsto_exactSOP1Asy_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)

/-- High-SNR convergence of `exactSOP1` to `exactSOP1Limit`. -/
theorem tendsto_exactSOP1_atTop {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂) atTop
      (nhds (exactSOP1Limit α γ_th ζ Rth1 lam₁)) := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have hlim := tendsto_integral_posOutageIntegrand_atTop h₁ h₂
    (fun ρ_t ↦ measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hρ _ hy ↦
      (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _))
    (fun _ hy ↦ by
      have h := (tendsto_quadW1_atTop hα₀ hα₁ hy (γ_th := γ_th) (ζ := ζ)
        (Pi₁ := (2 : ℝ) ^ Rth1)).max (tendsto_perfectW1_atTop hα₀ hα₁ hPi hy.le)
      rwa [max_eq_left (quadW1Limit_nonneg _ _ _ _)] at h)
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ρ_t hρ ↦ ?_); dsimp only
  rw [exactSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hγ hζ hR h₁ h₂, ite_eq_posOutageIntegrand]

/-- High-SNR convergence of `exactSOP2` to `exactSOP2Limit`. -/
theorem tendsto_exactSOP2_atTop {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂) atTop
      (nhds (exactSOP2Limit α γ_th ζ Rth2 lam₂)) := by
  simp_rw [exactSOP2_eq_exactSOP1 h₁ h₂, exactSOP2Limit_eq_exactSOP1Limit]
  exact tendsto_exactSOP1_atTop (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hγ hζ hR h₂ h₁

/-- Vanishing high-SNR error `imperfectIntegralSOP1 - imperfectAsySOP1 → 0`. -/
theorem tendsto_imperfectIntegralSOP1_sub_asy {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
        imperfectAsySOP1 α ρ_t γ_th ζ Rth1 lam₁) atTop (nhds 0) := by
  simpa using (tendsto_imperfectIntegralSOP1_atTop hα₀ hα₁ hγ hζ hR h₁ h₂).sub
    (tendsto_imperfectAsySOP1_atTop (γ_th := γ_th) (ζ := ζ) (Rth1 := Rth1) (lam₁ := lam₁)
      hα₀ hα₁)

/-- Vanishing high-SNR error `imperfectIntegralSOP2 - imperfectAsySOP2 → 0`. -/
theorem tendsto_imperfectIntegralSOP2_sub_asy {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ -
        imperfectAsySOP2 α ρ_t γ_th ζ Rth2 lam₂) atTop (nhds 0) := by
  simp_rw [imperfectIntegralSOP2_eq_imperfectIntegralSOP1, imperfectAsySOP2_eq_imperfectAsySOP1]
  exact tendsto_imperfectIntegralSOP1_sub_asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    hγ hζ hR h₂ h₁

/-- Vanishing high-SNR error `perfectSOP1 - perfectAsySOP1 → 0`. -/
theorem tendsto_perfectSOP1_sub_asy {α Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ perfectSOP1 α ρ_t Rth1 lam₁ lam₂ - perfectAsySOP1 α ρ_t Rth1 lam₁)
      atTop (nhds 0) := by
  simpa using (tendsto_perfectSOP1_atTop hα₀ hα₁ hR h₁ h₂).sub
    (tendsto_perfectAsySOP1_atTop α Rth1 lam₁)

/-- Vanishing high-SNR error `perfectSOP2 - perfectAsySOP2 → 0`. -/
theorem tendsto_perfectSOP2_sub_asy {α Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ perfectSOP2 α ρ_t Rth2 lam₁ lam₂ - perfectAsySOP2 α ρ_t Rth2 lam₂)
      atTop (nhds 0) := by
  simp_rw [perfectSOP2_eq_perfectSOP1 h₁ h₂, perfectAsySOP2_eq_perfectAsySOP1]
  exact tendsto_perfectSOP1_sub_asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hR h₂ h₁

/-- Vanishing high-SNR error `sop1Weighted - sop1WeightedAsy → 0`. -/
theorem tendsto_sop1Weighted_sub_asy {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
        sop1WeightedAsy α ρ_t γ_th ζ Rth1 lam₁ lam₂) atTop (nhds 0) := by
  simpa using (tendsto_sop1Weighted_atTop hα₀ hα₁ hγ hζ hR h₁ h₂).sub
    (tendsto_sop1WeightedAsy_atTop hα₀ hα₁ hγ hζ hR h₁ h₂.le)

/-- Vanishing high-SNR error `sop2Weighted - sop2WeightedAsy → 0`. -/
theorem tendsto_sop2Weighted_sub_asy {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ -
        sop2WeightedAsy α ρ_t γ_th ζ Rth2 lam₁ lam₂) atTop (nhds 0) := by
  simp_rw [sop2Weighted_eq_sop1Weighted h₁ h₂, sop2WeightedAsy_eq_sop1WeightedAsy h₁ h₂]
  exact tendsto_sop1Weighted_sub_asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hγ hζ hR h₂ h₁

/-- Asymptotic validation of Equation `\label{SOP_asy_1}`: `exactSOP1 - sop1WeightedAsy → 0`. -/
theorem tendsto_exactSOP1_sub_weightedAsy {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
        sop1WeightedAsy α ρ_t γ_th ζ Rth1 lam₁ lam₂) atTop (nhds 0) := by
  simpa using (tendsto_exactSOP1_atTop hα₀ hα₁ hγ hζ hR h₁ h₂).sub
    (tendsto_sop1WeightedAsy_atTop hα₀ hα₁ hγ hζ hR h₁ h₂.le)

/-- Asymptotic validation of Equation `\label{SOP_asy_2}`: `exactSOP2 - sop2WeightedAsy → 0`. -/
theorem tendsto_exactSOP2_sub_weightedAsy {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ -
        sop2WeightedAsy α ρ_t γ_th ζ Rth2 lam₁ lam₂) atTop (nhds 0) := by
  simp_rw [exactSOP2_eq_exactSOP1 h₁ h₂, sop2WeightedAsy_eq_sop1WeightedAsy h₁ h₂]
  exact tendsto_exactSOP1_sub_weightedAsy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hγ hζ hR h₂ h₁

/-- Vanishing high-SNR error `exactSOP1 - exactSOP1Asy → 0`. -/
theorem tendsto_exactSOP1_sub_asy {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ -
        exactSOP1Asy α ρ_t γ_th ζ Rth1 lam₁) atTop (nhds 0) := by
  simpa using (tendsto_exactSOP1_atTop hα₀ hα₁ hγ hζ hR h₁ h₂).sub
    (tendsto_exactSOP1Asy_atTop (γ_th := γ_th) (ζ := ζ) (Rth1 := Rth1) (lam₁ := lam₁) hα₀ hα₁)

/-- Vanishing high-SNR error `exactSOP2 - exactSOP2Asy → 0`. -/
theorem tendsto_exactSOP2_sub_asy {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Tendsto (fun ρ_t ↦ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ -
        exactSOP2Asy α ρ_t γ_th ζ Rth2 lam₂) atTop (nhds 0) := by
  simp_rw [exactSOP2_eq_exactSOP1 h₁ h₂, exactSOP2Asy_eq_exactSOP1Asy]
  exact tendsto_exactSOP1_sub_asy (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hγ hζ hR h₂ h₁

/-- Strict positivity of `exactSOP1Limit` when $1 - \alpha < \alpha \gamma_{\mathrm{th}}$
and $\zeta > 0$. -/
theorem exactSOP1Limit_pos_of_gt {α γ_th ζ Rth1 lam₁ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hfloor : 1 - α < α * γ_th) (hζ : 0 < ζ) (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) :
    0 < exactSOP1Limit α γ_th ζ Rth1 lam₁ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have hW : 0 < quadW1Limit α γ_th ζ ((2 : ℝ) ^ Rth1) := by
    rw [quadW1Limit_def]
    refine lt_max_of_lt_right (div_pos ?_ (mul_pos (sub_pos.mpr hα₁) (sq_pos_of_pos hα₀)))
    exact mul_pos (mul_pos (by linarith) (sub_pos.mpr hfloor)) hζ
  rw [exactSOP1Limit_def]
  linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hW) h₁)]

/-- Strict positivity of `exactSOP2Limit` when $\alpha < (1 - \alpha) \gamma_{\mathrm{th}}$
and $\zeta > 0$. -/
theorem exactSOP2Limit_pos_of_gt {α γ_th ζ Rth2 lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hfloor : α < (1 - α) * γ_th) (hζ : 0 < ζ) (hR : 0 ≤ Rth2) (h₂ : 0 < lam₂) :
    0 < exactSOP2Limit α γ_th ζ Rth2 lam₂ := by
  rw [exactSOP2Limit_eq_exactSOP1Limit]
  exact exactSOP1Limit_pos_of_gt (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    (by simpa [sub_sub_cancel] using hfloor) hζ hR h₂

/-- Strict monotonicity of `exactSOP1Limit` in $\zeta \ge 0$ when
$1 - \alpha < \alpha \gamma_{\mathrm{th}}$. -/
theorem exactSOP1Limit_strictMono_zeta {α γ_th ζ₁ ζ₂ Rth1 lam₁ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hfloor : 1 - α < α * γ_th) (hR : 0 ≤ Rth1)
    (h₁ : 0 < lam₁) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ < ζ₂) :
    exactSOP1Limit α γ_th ζ₁ Rth1 lam₁ < exactSOP1Limit α γ_th ζ₂ Rth1 lam₁ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  set c := ((2 : ℝ) ^ Rth1 - 1 + α) * (α * γ_th - (1 - α)) / ((1 - α) * α ^ 2)
  have hc : 0 < c := div_pos (mul_pos (by linarith) (sub_pos.mpr hfloor))
    (mul_pos (sub_pos.mpr hα₁) (sq_pos_of_pos hα₀))
  have hW_eq : ∀ ζ, 0 ≤ ζ → quadW1Limit α γ_th ζ ((2 : ℝ) ^ Rth1) = c * ζ := fun ζ hζ ↦ by
    have hmul : ((2 : ℝ) ^ Rth1 - 1 + α) * (α * γ_th - (1 - α)) * ζ / ((1 - α) * α ^ 2) =
        c * ζ := by dsimp [c]; ring
    rw [quadW1Limit_def, hmul, max_eq_right (mul_nonneg hc.le hζ)]
  have hW_lt : quadW1Limit α γ_th ζ₁ ((2 : ℝ) ^ Rth1) <
      quadW1Limit α γ_th ζ₂ ((2 : ℝ) ^ Rth1) := by
    rw [hW_eq ζ₁ hζ₁, hW_eq ζ₂ (hζ₁.trans hζ.le)]; exact mul_lt_mul_of_pos_left hζ hc
  rw [exactSOP1Limit_def, exactSOP1Limit_def]
  linarith [Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hW_lt) h₁)]

/-- Strict monotonicity of `exactSOP2Limit` in $\zeta \ge 0$ when
$\alpha < (1 - \alpha) \gamma_{\mathrm{th}}$. -/
theorem exactSOP2Limit_strictMono_zeta {α γ_th ζ₁ ζ₂ Rth2 lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hfloor : α < (1 - α) * γ_th) (hR : 0 ≤ Rth2)
    (h₂ : 0 < lam₂) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ < ζ₂) :
    exactSOP2Limit α γ_th ζ₁ Rth2 lam₂ < exactSOP2Limit α γ_th ζ₂ Rth2 lam₂ := by
  rw [exactSOP2Limit_eq_exactSOP1Limit, exactSOP2Limit_eq_exactSOP1Limit]
  exact exactSOP1Limit_strictMono_zeta (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    (by simpa [sub_sub_cancel] using hfloor) hR h₂ hζ₁ hζ

/-- Asymptotic SNR-gap collapse for $U_1$ (Section `\label{section7}`): for any two diverging
SNR sequences, the difference in `exactSOP1` converges to $0$. -/
theorem tendsto_exactSOP1_sub_two_snrs {α γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun k ↦ exactSOP1 α (f k) γ_th ζ Rth1 lam₁ lam₂ -
        exactSOP1 α (g k) γ_th ζ Rth1 lam₁ lam₂) atTop (nhds 0) := by
  have hlim := tendsto_exactSOP1_atTop (γ_th := γ_th) (ζ := ζ) (Rth1 := Rth1)
    (lam₁ := lam₁) (lam₂ := lam₂) hα₀ hα₁ hγ hζ hR h₁ h₂
  simpa using (hlim.comp hf).sub (hlim.comp hg)

/-- Asymptotic SNR-gap collapse for $U_2$: for any two diverging SNR sequences, the difference
in `exactSOP2` converges to $0$. -/
theorem tendsto_exactSOP2_sub_two_snrs {α γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun k ↦ exactSOP2 α (f k) γ_th ζ Rth2 lam₁ lam₂ -
        exactSOP2 α (g k) γ_th ζ Rth2 lam₁ lam₂) atTop (nhds 0) := by
  simp_rw [exactSOP2_eq_exactSOP1 h₁ h₂]
  exact tendsto_exactSOP1_sub_two_snrs (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    hγ hζ hR h₂ h₁ hf hg

end HighSNRDominatedConvergence

end Papers.arxiv_2308_08804

end
