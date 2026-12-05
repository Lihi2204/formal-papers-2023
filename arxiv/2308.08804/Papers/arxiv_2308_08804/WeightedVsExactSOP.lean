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

public import Papers.arxiv_2308_08804.ExactSOP

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Perfect-SIC, Marginal-Weighted SOP Comparison, and Remarks 1 and 2

Formalizes the `[globecom]` perfect-SIC secrecy outage probabilities $S_1^p, S_2^p$, the
marginal-weighted decompositions of Equations `\label{SOP_1}` and `\label{SOP_2}`, the exact
comparison showing strict underestimation (`sop1Weighted < exactSOP1` and
`sop2Weighted < exactSOP2`) whenever $Z_n > 0$ and $\zeta > 0$ (versus equality when $Z_n \le 0$),
and Remarks `\label{remark2}` and `\label{remark1}` of `arXiv:2308.08804v1`.

## Main declarations

* `Papers.«arxiv-2308.08804».perfectSOP1`, `Papers.«arxiv-2308.08804».perfectSOP2`: perfect-SIC
  secrecy outage probabilities $S_1^p, S_2^p$ and `[globecom]` integral representations
  (`perfectSOP1_eq_integral`, `perfectSOP1_eq_one_sub_integral`, `perfectSOP2_eq_integral`).
* `Papers.«arxiv-2308.08804».sop1Weighted`, `Papers.«arxiv-2308.08804».sop2Weighted`,
  `Papers.«arxiv-2308.08804».sop1RatioWeighted`,
  `Papers.«arxiv-2308.08804».sop2RatioWeighted`: marginal-weighted combinations from Equations
  `\label{SOP_1}` and `\label{SOP_2}`.
* `Papers.«arxiv-2308.08804».sop1Weighted_le_exactSOP1`,
  `Papers.«arxiv-2308.08804».sop1Weighted_eq_exactSOP1_of_Z1_nonpos`,
  `Papers.«arxiv-2308.08804».sop1Weighted_lt_exactSOP1`,
  `Papers.«arxiv-2308.08804».sop1RatioWeighted_lt_exactSOP1`, and $U_2$ counterparts: comparison
  with the exact proposed-model SOP.
* `Papers.«arxiv-2308.08804».exactSOP1_mono_gammaTh`,
  `Papers.«arxiv-2308.08804».exactSOP2_mono_gammaTh`,
  `Papers.«arxiv-2308.08804».imperfectIntegralSOP1_mono_gammaTh`,
  `Papers.«arxiv-2308.08804».imperfectIntegralSOP2_mono_gammaTh`,
  `Papers.«arxiv-2308.08804».exactSOP1_mono_Rth`,
  `Papers.«arxiv-2308.08804».exactSOP2_mono_Rth`,
  `Papers.«arxiv-2308.08804».imperfectIntegralSOP1_mono_Rth`,
  `Papers.«arxiv-2308.08804».imperfectIntegralSOP2_mono_Rth`,
  `Papers.«arxiv-2308.08804».perfectSOP1_mono_Rth`,
  `Papers.«arxiv-2308.08804».perfectSOP2_mono_Rth`: Remarks `\label{remark2}` and
  `\label{remark1}`.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Section `\label{section5}`):

* Perfect-SIC `[globecom]` expressions: `perfectSOP1`, `perfectSOP2`.
* Equations `\label{SOP_1}`, `\label{SOP_2}`: `sop1Weighted`, `sop2Weighted`,
  `sop1RatioWeighted`, `sop2RatioWeighted`.
* Remarks `\label{remark2}`, `\label{remark1}`: target-rate and SIC-threshold monotonicity.

## Formalization notes

Equations `\label{SOP_1}` and `\label{SOP_2}` factor the joint SOP as marginal weights times
unconditional imperfect/perfect SOPs instead of conditioning on
$\gamma_{mn} < \gamma_{\mathrm{th}}$ versus $\gamma_{mn} \ge \gamma_{\mathrm{th}}$, strictly
underestimating `exactSOP1`/`exactSOP2` whenever $Z_n > 0$ and $\zeta > 0$
(`sop1Weighted_lt_exactSOP1`, `sop2Weighted_lt_exactSOP2`).
-/

public section

namespace Papers.arxiv_2308_08804

open MeasureTheory ProbabilityTheory Set

section PerfectAndWeightedSOP

/-- Perfect-SIC secrecy outage probability $S_1^p = \mathbb{P}\{R_{s1}^p < R_{s1}^{\mathrm{th}}\}$
for strong user $U_1$. -/
noncomputable def perfectSOP1 (α ρ_t Rth1 lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real
    {z : Fin 2 → ℂ |
      secrecyRate (sinr11Perfect α ρ_t (‖z 0‖ ^ 2)) (sinr12 α ρ_t (‖z 1‖ ^ 2)) < Rth1}

theorem perfectSOP1_def (α ρ_t Rth1 lam₁ lam₂ : ℝ) :
    perfectSOP1 α ρ_t Rth1 lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real
        {z : Fin 2 → ℂ |
          secrecyRate (sinr11Perfect α ρ_t (‖z 0‖ ^ 2)) (sinr12 α ρ_t (‖z 1‖ ^ 2)) < Rth1} := by
  rfl

/-- Perfect-SIC secrecy outage probability $S_2^p = \mathbb{P}\{R_{s2}^p < R_{s2}^{\mathrm{th}}\}$
for weak user $U_2$. -/
noncomputable def perfectSOP2 (α ρ_t Rth2 lam₁ lam₂ : ℝ) : ℝ :=
  (rayleighChannelLaw lam₁ lam₂).real
    {z : Fin 2 → ℂ |
      secrecyRate (sinr22Perfect α ρ_t (‖z 1‖ ^ 2)) (sinr21 α ρ_t (‖z 0‖ ^ 2)) < Rth2}

theorem perfectSOP2_def (α ρ_t Rth2 lam₁ lam₂ : ℝ) :
    perfectSOP2 α ρ_t Rth2 lam₁ lam₂ =
      (rayleighChannelLaw lam₁ lam₂).real
        {z : Fin 2 → ℂ |
          secrecyRate (sinr22Perfect α ρ_t (‖z 1‖ ^ 2)) (sinr21 α ρ_t (‖z 0‖ ^ 2)) < Rth2} := by
  rfl

/-- Equation `\label{SOP_1}` marginal-weighted combination
$\mathbb{P}\{\gamma_{21} < \gamma_{\mathrm{th}}\} S_1^i +
\mathbb{P}\{\gamma_{21} \ge \gamma_{\mathrm{th}}\} S_1^p$ using the integral formula
`imperfectIntegralSOP1` for $S_1^i$. -/
noncomputable def sop1Weighted (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) : ℝ :=
  sicFailProb1 α ρ_t γ_th lam₁ lam₂ * imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ +
    (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) * perfectSOP1 α ρ_t Rth1 lam₁ lam₂

theorem sop1Weighted_def (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      sicFailProb1 α ρ_t γ_th lam₁ lam₂ * imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ +
        (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) * perfectSOP1 α ρ_t Rth1 lam₁ lam₂ := by rfl

/-- Equation `\label{SOP_2}` marginal-weighted combination for weak user $U_2$ using
`imperfectIntegralSOP2`. -/
noncomputable def sop2Weighted (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) : ℝ :=
  sicFailProb2 α ρ_t γ_th lam₁ lam₂ * imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ +
    (1 - sicFailProb2 α ρ_t γ_th lam₁ lam₂) * perfectSOP2 α ρ_t Rth2 lam₁ lam₂

theorem sop2Weighted_def (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      sicFailProb2 α ρ_t γ_th lam₁ lam₂ * imperfectIntegralSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ +
        (1 - sicFailProb2 α ρ_t γ_th lam₁ lam₂) * perfectSOP2 α ρ_t Rth2 lam₁ lam₂ := by rfl

/-- Equation `\label{SOP_1}` marginal-weighted combination using the unclipped ratio probability
`imperfectRatioSOP1` for $S_1^i$. -/
noncomputable def sop1RatioWeighted (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) : ℝ :=
  sicFailProb1 α ρ_t γ_th lam₁ lam₂ * imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ +
    (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) * perfectSOP1 α ρ_t Rth1 lam₁ lam₂

theorem sop1RatioWeighted_def (α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ) :
    sop1RatioWeighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      sicFailProb1 α ρ_t γ_th lam₁ lam₂ * imperfectRatioSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ +
        (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) * perfectSOP1 α ρ_t Rth1 lam₁ lam₂ := by rfl

/-- Equation `\label{SOP_2}` marginal-weighted combination using the unclipped ratio probability
`imperfectRatioSOP2` for $S_2^i$. -/
noncomputable def sop2RatioWeighted (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) : ℝ :=
  sicFailProb2 α ρ_t γ_th lam₁ lam₂ * imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ +
    (1 - sicFailProb2 α ρ_t γ_th lam₁ lam₂) * perfectSOP2 α ρ_t Rth2 lam₁ lam₂

theorem sop2RatioWeighted_def (α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ) :
    sop2RatioWeighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      sicFailProb2 α ρ_t γ_th lam₁ lam₂ * imperfectRatioSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ +
        (1 - sicFailProb2 α ρ_t γ_th lam₁ lam₂) * perfectSOP2 α ρ_t Rth2 lam₁ lam₂ := by rfl

/-- Exchange symmetry `perfectSOP2 α = perfectSOP1 (1 - α)` with swapped channel means. -/
theorem perfectSOP2_eq_perfectSOP1 {α ρ_t Rth2 lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP2 α ρ_t Rth2 lam₁ lam₂ = perfectSOP1 (1 - α) ρ_t Rth2 lam₂ lam₁ := by
  rw [perfectSOP2_def, perfectSOP1_def]
  have hp : MeasurableSet {q : ℝ × ℝ |
      secrecyRate (sinr22Perfect α ρ_t q.1) (sinr21 α ρ_t q.2) < Rth2} :=
    measurableSet_lt (measurable_secrecyRate.comp
      ((measurable_sinr22Perfect α ρ_t).prodMap (measurable_sinr21 α ρ_t))) measurable_const
  rw [rayleigh_real_swap h₁ h₂ hp]
  simp only [sinr22Perfect_eq_sinr11Perfect, sinr21_eq_sinr12]

/-- Exchange symmetry `sop2Weighted α = sop1Weighted (1 - α)` with swapped channel means. -/
theorem sop2Weighted_eq_sop1Weighted {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      sop1Weighted (1 - α) ρ_t γ_th ζ Rth2 lam₂ lam₁ := by
  rw [sop2Weighted_def, sop1Weighted_def, sicFailProb2_eq_sicFailProb1 h₁ h₂,
    imperfectIntegralSOP2_eq_imperfectIntegralSOP1, perfectSOP2_eq_perfectSOP1 h₁ h₂]

/-- Exchange symmetry `sop2RatioWeighted α = sop1RatioWeighted (1 - α)`. -/
theorem sop2RatioWeighted_eq_sop1RatioWeighted {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2RatioWeighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ =
      sop1RatioWeighted (1 - α) ρ_t γ_th ζ Rth2 lam₂ lam₁ := by
  rw [sop2RatioWeighted_def, sop1RatioWeighted_def, sicFailProb2_eq_sicFailProb1 h₁ h₂,
    imperfectRatioSOP2_eq_imperfectRatioSOP1 h₁ h₂, perfectSOP2_eq_perfectSOP1 h₁ h₂]

/-- Exact `expMeasure` integral representation of `perfectSOP1`. -/
theorem perfectSOP1_eq_integral_expMeasure {α ρ_t Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hR : 0 ≤ Rth1)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP1 α ρ_t Rth1 lam₁ lam₂ =
      ∫ y, (if 0 < y then
        1 - Real.exp (-perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y / lam₁) else 0) ∂expMeasure lam₂⁻¹ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [perfectSOP1_def]
  have h : (rayleighChannelLaw lam₁ lam₂).real {z |
        secrecyRate (sinr11Perfect α ρ_t (‖z 0‖ ^ 2)) (sinr12 α ρ_t (‖z 1‖ ^ 2)) < Rth1} =
      ∫ y, posOutageIntegrand lam₁ (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1)) y ∂expMeasure lam₂⁻¹ := by
    refine rayleigh_real_eq_integral_of_ae_lt h₁ h₂
      (measurableSet_lt (measurable_secrecyRate.comp
        ((measurable_sinr11Perfect α ρ_t).prodMap (measurable_sinr12 α ρ_t))) measurable_const)
      (measurable_perfectW1 α ρ_t ((2 : ℝ) ^ Rth1))
      (fun y hy ↦ perfectW1_nonneg hα₀ hα₁ hρ hPi hy.le)
      fun x y hx hy ↦ ?_
    have hnn1 : -1 < sinr11Perfect α ρ_t x := by
      linarith [sinr11Perfect_nonneg hα₀.le hρ.le hx.le]
    have hnm1 : -1 < sinr12 α ρ_t y := by
      linarith [sinr12_nonneg hα₀.le hα₁ hρ.le hy.le]
    dsimp only [Function.comp_apply, Prod.map_apply]
    rw [secrecyRate_lt_iff_ratio_lt hnm1 hnn1,
      ratio11Perfect_lt_iff_lt_perfectW1 hα₀ hα₁ hρ hy.le]
  rw [h]
  congr 1; ext y; rw [posOutageIntegrand_def]

/-- `[globecom]` integral formula for the strong-user perfect-SIC SOP $S_1^p$. -/
theorem perfectSOP1_eq_integral {α ρ_t Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hR : 0 ≤ Rth1)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP1 α ρ_t Rth1 lam₁ lam₂ =
      lam₂⁻¹ * ∫ y in Ioi 0,
        (1 - Real.exp (-perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y / lam₁)) * Real.exp (-y / lam₂) := by
  rw [perfectSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hR h₁ h₂,
    ← integral_posOutageIntegrand_eq_Ioi h₂]
  congr 1; ext y; rw [posOutageIntegrand_def]

/-- Explicit `[globecom]` expanded form
$S_1^p = 1 - \frac{1}{\lambda_2} \int_0^\infty
\exp\!\left(-\frac{\Pi_1 y}{((1 - \alpha)\rho_t y + 1)\lambda_1} - \frac{y}{\lambda_2} -
\frac{\Pi_1 - 1}{\alpha \rho_t \lambda_1}\right) dy$. -/
theorem perfectSOP1_eq_one_sub_integral {α ρ_t Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hR : 0 ≤ Rth1)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    let Pi₁ := (2 : ℝ) ^ Rth1
    perfectSOP1 α ρ_t Rth1 lam₁ lam₂ =
      1 - lam₂⁻¹ * ∫ y in Ioi 0,
        Real.exp (-Pi₁ * y / (((1 - α) * ρ_t * y + 1) * lam₁) - y / lam₂ -
          (Pi₁ - 1) / (α * ρ_t * lam₁)) := by
  intro Pi₁
  rw [perfectSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hR h₁ h₂]
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  have hPi : 1 ≤ Pi₁ := Real.one_le_rpow (by norm_num) hR
  have hint_pos : Integrable (posOutageIntegrand lam₁ (perfectW1 α ρ_t Pi₁))
      (expMeasure lam₂⁻¹) :=
    integrable_posOutageIntegrand h₁ h₂ (measurable_perfectW1 α ρ_t Pi₁)
      (fun y hy ↦ perfectW1_nonneg hα₀ hα₁ hρ hPi hy.le)
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (expMeasure lam₂⁻¹) := integrable_const 1
  have hsub : ∫ y, (if 0 < y then
        1 - Real.exp (-perfectW1 α ρ_t Pi₁ y / lam₁) else 0) ∂expMeasure lam₂⁻¹ =
      1 - ∫ y, (if 0 < y then Real.exp (-perfectW1 α ρ_t Pi₁ y / lam₁) else 0)
        ∂expMeasure lam₂⁻¹ := by
    have hsplit : ∫ y, (if 0 < y then (1 : ℝ) else 0) ∂expMeasure lam₂⁻¹ = 1 := by
      have hae : (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) =ᵐ[expMeasure lam₂⁻¹] fun _ ↦ 1 := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₂⁻¹] with y hy
        simp [hy]
      rw [integral_congr_ae hae, integral_const]
      simp
    have hsum : (fun y ↦ if 0 < y then
          1 - Real.exp (-perfectW1 α ρ_t Pi₁ y / lam₁) else 0) =
        fun y ↦ (if 0 < y then (1 : ℝ) else 0) -
          (if 0 < y then Real.exp (-perfectW1 α ρ_t Pi₁ y / lam₁) else 0) := by
      funext y
      split_ifs <;> ring
    have hint1 : Integrable (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) (expMeasure lam₂⁻¹) :=
      hint_one.congr (by filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam₂⁻¹] with y hy
                         simp [hy])
    have hint2 : Integrable (fun y : ℝ ↦ if 0 < y then Real.exp (-perfectW1 α ρ_t Pi₁ y / lam₁)
        else 0) (expMeasure lam₂⁻¹) := by
      have h : (fun y ↦ if 0 < y then Real.exp (-perfectW1 α ρ_t Pi₁ y / lam₁) else 0) =
          (fun y ↦ if 0 < y then (1 : ℝ) else 0) -
            posOutageIntegrand lam₁ (perfectW1 α ρ_t Pi₁) := by
        funext y; simp only [Pi.sub_apply, posOutageIntegrand_def]; split_ifs <;> ring
      rw [h]
      exact hint1.sub hint_pos
    rw [hsum, integral_sub hint1 hint2, hsplit]
  rw [hsub, expMeasure_integral_eq_Ioi h₂]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  simp only [mem_Ioi.mp hy, ↓reduceIte]
  rw [perfectW1_eq_add hα₀ hα₁ hρ hy.le, ← Real.exp_add]
  congr 1
  field_simp [h₁.ne', h₂.ne', hα₀.ne', hρ.ne',
    (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) hρ.le) hy.le)
      zero_lt_one).ne']
  ring

/-- Exact `expMeasure` integral representation of `perfectSOP2`. -/
theorem perfectSOP2_eq_integral_expMeasure {α ρ_t Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hR : 0 ≤ Rth2)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP2 α ρ_t Rth2 lam₁ lam₂ =
      ∫ y, (if 0 < y then
        1 - Real.exp (-perfectW2 α ρ_t ((2 : ℝ) ^ Rth2) y / lam₂) else 0) ∂expMeasure lam₁⁻¹ := by
  rw [perfectSOP2_eq_perfectSOP1 h₁ h₂,
    perfectSOP1_eq_integral_expMeasure (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hR h₂ h₁]
  simp only [perfectW2_eq_perfectW1]

/-- `[globecom]` integral formula for the weak-user perfect-SIC SOP $S_2^p$. -/
theorem perfectSOP2_eq_integral {α ρ_t Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hR : 0 ≤ Rth2)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP2 α ρ_t Rth2 lam₁ lam₂ =
      lam₁⁻¹ * ∫ y in Ioi 0,
        (1 - Real.exp (-perfectW2 α ρ_t ((2 : ℝ) ^ Rth2) y / lam₂)) * Real.exp (-y / lam₁) := by
  rw [perfectSOP2_eq_perfectSOP1 h₁ h₂,
    perfectSOP1_eq_integral (sub_pos.mpr hα₁) (sub_le_self 1 hα₀) hρ hR h₂ h₁]
  simp only [perfectW2_eq_perfectW1]

end PerfectAndWeightedSOP

section WeightedVsExactAndRemarks

private lemma perfectW1_strictMono_y {α ρ_t Pi₁ y₁ y₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hPi : 1 ≤ Pi₁) (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    perfectW1 α ρ_t Pi₁ y₁ < perfectW1 α ρ_t Pi₁ y₂ := by
  rw [perfectW1_def, perfectW1_def]
  have h12 := sinr12_strictMono hα₀ hα₁.le hρ hy₁ hy
  exact div_lt_div_of_pos_right (by nlinarith) (mul_pos hα₀ hρ)

private noncomputable def weightedDiff (α ρ_t γ_th ζ Rth1 lam₁ lam₂ y : ℝ) : ℝ :=
  posOutageIntegrand lam₁
      (fun t ↦ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t)
        (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t)) y -
    (sicFailProb1 α ρ_t γ_th lam₁ lam₂ *
        posOutageIntegrand lam₁ (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1)) y +
      (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) *
        posOutageIntegrand lam₁ (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1)) y)

private lemma integrable_weighted_diff {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    Integrable (weightedDiff α ρ_t γ_th ζ Rth1 lam₁ lam₂) (expMeasure lam₂⁻¹) := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have hintW := integrable_posOutageIntegrand h₁ h₂
    (measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁.le hρ hγ hζ hPi hy).le)
  have hintP := integrable_posOutageIntegrand h₁ h₂
    (measurable_perfectW1 α ρ_t ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le)
  have hintM := integrable_posOutageIntegrand h₁ h₂
    (measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _))
  exact hintM.sub ((hintW.const_mul _).add (hintP.const_mul _))

private lemma weighted_sub_exact_eq_integral {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ - sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      ∫ y, weightedDiff α ρ_t γ_th ζ Rth1 lam₁ lam₂ y ∂expMeasure lam₂⁻¹ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  set fM := posOutageIntegrand lam₁
    (fun y ↦ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
      (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y))
  set fW := posOutageIntegrand lam₁ (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
  set fP := posOutageIntegrand lam₁ (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1))
  have hM_eq : exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ = ∫ y, fM y ∂expMeasure lam₂⁻¹ := by
    rw [exactSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
    congr 1; ext y; dsimp only [fM]; rw [posOutageIntegrand_def]
  have hI_eq : imperfectIntegralSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      ∫ y, fW y ∂expMeasure lam₂⁻¹ := by
    rw [imperfectIntegralSOP1_def, integral_posOutageIntegrand_eq_Ioi h₂]
  have hP_eq : perfectSOP1 α ρ_t Rth1 lam₁ lam₂ = ∫ y, fP y ∂expMeasure lam₂⁻¹ := by
    rw [perfectSOP1_eq_integral_expMeasure hα₀ hα₁.le hρ hR h₁ h₂]
    congr 1; ext y; dsimp only [fP]; rw [posOutageIntegrand_def]
  have hintW := integrable_posOutageIntegrand h₁ h₂
    (measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁.le hρ hγ.le hζ hPi hy).le)
  have hintP := integrable_posOutageIntegrand h₁ h₂
    (measurable_perfectW1 α ρ_t ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le)
  have hintM := integrable_posOutageIntegrand h₁ h₂
    (measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _))
  rw [sop1Weighted_def, hM_eq, hI_eq, hP_eq,
    ← integral_const_mul (sicFailProb1 α ρ_t γ_th lam₁ lam₂) fW,
    ← integral_const_mul (1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) fP,
    ← integral_add (hintW.const_mul _) (hintP.const_mul _)]
  exact (integral_sub hintM ((hintW.const_mul _).add (hintP.const_mul _))).symm

private lemma weighted_diff_nonneg {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁)
    (hp0 : 0 ≤ sicFailProb1 α ρ_t γ_th lam₁ lam₂)
    (hp1 : 0 ≤ 1 - sicFailProb1 α ρ_t γ_th lam₁ lam₂) (y : ℝ) :
    0 ≤ weightedDiff α ρ_t γ_th ζ Rth1 lam₁ lam₂ y := by
  dsimp only [weightedDiff]
  simp only [posOutageIntegrand_def]
  split_ifs with hy
  · have hWle : 1 - Real.exp (-quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y / lam₁) ≤
        1 - Real.exp (-max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
          (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) / lam₁) := by
      gcongr
      exact le_max_left _ _
    have hPle : 1 - Real.exp (-perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y / lam₁) ≤
        1 - Real.exp (-max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
          (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) / lam₁) := by
      gcongr
      exact le_max_right _ _
    nlinarith
  · simp

/-- The marginal-weighted formula `sop1Weighted` never exceeds `exactSOP1`. -/
theorem sop1Weighted_le_exactSOP1 {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ ≤ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  let p := sicFailProb1 α ρ_t γ_th lam₁ lam₂
  have hp0 : 0 ≤ p := sicFailProb1_nonneg α ρ_t γ_th lam₁ lam₂
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (sicFailProb1_le_one α ρ_t γ_th lam₁ lam₂)
  rw [← sub_nonneg, weighted_sub_exact_eq_integral hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
  exact integral_nonneg_of_ae (ae_of_all _ fun y ↦ weighted_diff_nonneg h₁ hp0 hp1 y)

/-- When $Z_1 \le 0$ ($\alpha \ge \frac{1}{1 + \gamma_{\mathrm{th}}}$), Equation `\label{SOP_1}`
coincides with `exactSOP1`. -/
theorem sop1Weighted_eq_exactSOP1_of_Z1_nonpos {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (hZ : Z1 α γ_th ρ_t ≤ 0) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ = exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have hfail : sicFailProb1 α ρ_t γ_th lam₁ lam₂ = 1 := by
    rw [sicFailProb1_eq hα₀.le hρ hγ h₁ h₂.le]
    have hnot : ¬ α < 1 / (1 + γ_th) := not_lt.mpr ((Z1_nonpos_iff hρ hγ).1 hZ)
    simp only [hnot, ↓reduceIte]
  rw [sop1Weighted_def, hfail, one_mul, sub_self, zero_mul, add_zero,
    imperfectIntegralSOP1_def, exactSOP1_eq_integral hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [max_quadW1_perfectW1_of_Z1_nonpos hα₀ hα₁ hρ hγ hζ hPi hy hZ]

/-- Strict underestimation `sop1Weighted < exactSOP1` whenever $Z_1 > 0$ ($\alpha <
\frac{1}{1 + \gamma_{\mathrm{th}}}$) and $\zeta > 0$. -/
theorem sop1Weighted_lt_exactSOP1 {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 < ζ)
    (hR : 0 ≤ Rth1) (hZ : 0 < Z1 α γ_th ρ_t) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop1Weighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ < exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  let p := sicFailProb1 α ρ_t γ_th lam₁ lam₂
  have hp_eq : p = 1 - Real.exp (-γ_th / (Z1 α γ_th ρ_t * lam₁)) := by
    dsimp only [p]
    rw [sicFailProb1_eq hα₀.le hρ hγ h₁ h₂.le]
    simp only [(Z1_pos_iff hρ hγ).1 hZ, ↓reduceIte]
  have hp_pos : 0 < p := by
    rw [hp_eq]
    have hneg : -γ_th / (Z1 α γ_th ρ_t * lam₁) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos hγ) (mul_pos hZ h₁)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  have hp1_pos : 0 < 1 - p := by
    rw [hp_eq]
    linarith [Real.exp_pos (-γ_th / (Z1 α γ_th ρ_t * lam₁))]
  have hint_diff := integrable_weighted_diff hα₀ hα₁ hρ hγ.le hζ.le hR h₁ h₂
  have hdiff_nn : ∀ y, 0 ≤ weightedDiff α ρ_t γ_th ζ Rth1 lam₁ lam₂ y :=
    weighted_diff_nonneg h₁ hp_pos.le hp1_pos.le
  rw [← sub_pos, weighted_sub_exact_eq_integral hα₀ hα₁ hρ hγ hζ.le hR h₁ h₂,
    integral_pos_iff_support_of_nonneg hdiff_nn hint_diff]
  let bad : Set ℝ := {y ∈ Ioi 0 | sinr21 α ρ_t (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) = γ_th}
  have hbad_sub : bad.Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := perfectW1_strictMono_y hα₀ hα₁ hρ hPi hy₁.1.le hlt
      have h2 := sinr21_strictMono hα₀.le hα₁ hρ
        (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy₁.1.le) h1
      linarith [hy₁.2, hy₂.2]
    · have h1 := perfectW1_strictMono_y hα₀ hα₁ hρ hPi hy₂.1.le hgt
      have h2 := sinr21_strictMono hα₀.le hα₁ hρ
        (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy₂.1.le) h1
      linarith [hy₁.2, hy₂.2]
  have hbad_zero : expMeasure lam₂⁻¹ bad = 0 := by
    rcases hbad_sub.eq_empty_or_singleton with h | ⟨y₀, h⟩
    · simp [h]
    · rw [h, measure_singleton]
  have hgood_sub : Ioi 0 \ bad ⊆
      Function.support (weightedDiff α ρ_t γ_th ζ Rth1 lam₁ lam₂) := by
    intro y ⟨hy0, hnbad⟩
    have hne : sinr21 α ρ_t (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) ≠ γ_th := fun h ↦
      hnbad ⟨hy0, h⟩
    refine ne_of_gt ?_
    dsimp only [weightedDiff]
    simp only [posOutageIntegrand_def, mem_Ioi.mp hy0, ↓reduceIte]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hwlt := perfectW1_lt_quadW1_of_lt hα₀ hα₁ hρ hγ.le hζ hPi hy0 hlt
      rw [max_eq_left hwlt.le]
      have hexp : Real.exp (-quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y / lam₁) <
          Real.exp (-perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y / lam₁) := by
        apply Real.exp_lt_exp.mpr
        exact div_lt_div_of_pos_right (neg_lt_neg hwlt) h₁
      nlinarith
    · have hwlt := quadW1_lt_perfectW1_of_lt hα₀ hα₁ hρ hγ.le hζ hPi hy0 hgt
      rw [max_eq_right hwlt.le]
      have hexp : Real.exp (-perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y / lam₁) <
          Real.exp (-quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y / lam₁) := by
        apply Real.exp_lt_exp.mpr
        exact div_lt_div_of_pos_right (neg_lt_neg hwlt) h₁
      nlinarith
  have hgood_pos : 0 < expMeasure lam₂⁻¹ (Ioi 0 \ bad) := by
    have hIoi_pos : 0 < expMeasure lam₂⁻¹ (Ioi 0) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure (inv_pos.mpr h₂) 0]
      simp
    have hle : expMeasure lam₂⁻¹ (Ioi 0) ≤ expMeasure lam₂⁻¹ (Ioi 0 \ bad) +
        expMeasure lam₂⁻¹ bad := by
      calc expMeasure lam₂⁻¹ (Ioi 0)
          ≤ expMeasure lam₂⁻¹ ((Ioi 0 \ bad) ∪ bad) :=
            measure_mono fun x hx ↦ by by_cases hx' : x ∈ bad <;> simp [hx, hx']
        _ ≤ expMeasure lam₂⁻¹ (Ioi 0 \ bad) + expMeasure lam₂⁻¹ bad := measure_union_le _ _
    rw [hbad_zero, add_zero] at hle
    exact lt_of_lt_of_le hIoi_pos hle
  exact lt_of_lt_of_le hgood_pos (measure_mono hgood_sub)

/-- Strict underestimation `sop1RatioWeighted < exactSOP1` when $Z_1 > 0$, $\zeta > 0$, and
$Z_1 \zeta \le \alpha$. -/
theorem sop1RatioWeighted_lt_exactSOP1 {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 < ζ)
    (hR : 0 ≤ Rth1) (hZ : 0 < Z1 α γ_th ρ_t) (hZle : Z1 α γ_th ρ_t * ζ ≤ α)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop1RatioWeighted α ρ_t γ_th ζ Rth1 lam₁ lam₂ < exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  rw [sop1RatioWeighted_def, imperfectRatioSOP1_eq_integral hα₀ hα₁ hρ hγ hζ.le hR hZle h₁ h₂,
    ← sop1Weighted_def]
  exact sop1Weighted_lt_exactSOP1 hα₀ hα₁ hρ hγ hζ hR hZ h₁ h₂

/-- The marginal-weighted formula `sop2Weighted` never exceeds `exactSOP2`. -/
theorem sop2Weighted_le_exactSOP2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ ≤ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [sop2Weighted_eq_sop1Weighted h₁ h₂, exactSOP2_eq_exactSOP1 h₁ h₂]
  exact sop1Weighted_le_exactSOP1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁

/-- When $Z_2 \le 0$ ($\alpha \le \frac{\gamma_{\mathrm{th}}}{1 + \gamma_{\mathrm{th}}}$),
Equation `\label{SOP_2}` coincides with `exactSOP2`. -/
theorem sop2Weighted_eq_exactSOP2_of_Z2_nonpos {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (hZ : Z2 α γ_th ρ_t ≤ 0) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ = exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [sop2Weighted_eq_sop1Weighted h₁ h₂, exactSOP2_eq_exactSOP1 h₁ h₂]
  rw [Z2_eq_Z1] at hZ
  exact sop1Weighted_eq_exactSOP1_of_Z1_nonpos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    hρ hγ hζ hR hZ h₂ h₁

/-- Strict underestimation `sop2Weighted < exactSOP2` whenever $Z_2 > 0$ and $\zeta > 0$. -/
theorem sop2Weighted_lt_exactSOP2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 < ζ)
    (hR : 0 ≤ Rth2) (hZ : 0 < Z2 α γ_th ρ_t) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2Weighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ < exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [sop2Weighted_eq_sop1Weighted h₁ h₂, exactSOP2_eq_exactSOP1 h₁ h₂]
  rw [Z2_eq_Z1] at hZ
  exact sop1Weighted_lt_exactSOP1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR hZ h₂ h₁

/-- Strict underestimation `sop2RatioWeighted < exactSOP2` when $Z_2 > 0$, $\zeta > 0$, and
$Z_2 \zeta \le 1 - \alpha$. -/
theorem sop2RatioWeighted_lt_exactSOP2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 < ζ)
    (hR : 0 ≤ Rth2) (hZ : 0 < Z2 α γ_th ρ_t) (hZle : Z2 α γ_th ρ_t * ζ ≤ 1 - α)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    sop2RatioWeighted α ρ_t γ_th ζ Rth2 lam₁ lam₂ < exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [sop2RatioWeighted_eq_sop1RatioWeighted h₁ h₂, exactSOP2_eq_exactSOP1 h₁ h₂]
  rw [Z2_eq_Z1] at hZ hZle
  exact sop1RatioWeighted_lt_exactSOP1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
    hρ hγ hζ hR hZ hZle h₂ h₁

/-- Remark `\label{remark2}`: monotonicity of `exactSOP1` in the SIC threshold SINR
$\gamma_{\mathrm{th}}$. -/
theorem exactSOP1_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hγ : γ₁ ≤ γ₂) :
    exactSOP1 α ρ_t γ₁ ζ Rth1 lam₁ lam₂ ≤ exactSOP1 α ρ_t γ₂ ζ Rth1 lam₁ lam₂ := by
  rw [exactSOP1_def, exactSOP1_def]
  refine measureReal_mono ?_
  intro z hz
  have hsinr := sinr11Proposed_antitone_gammaTh hα₀ hρ hζ (sq_nonneg ‖z 0‖) hγ
  have h1 : -1 < sinr11Proposed α ρ_t γ₂ ζ (‖z 0‖ ^ 2) := by
    linarith [sinr11Proposed_nonneg hα₀ hρ.le hζ (sq_nonneg ‖z 0‖) (γ_th := γ₂)]
  have hrate : achievableRate (sinr11Proposed α ρ_t γ₂ ζ (‖z 0‖ ^ 2)) ≤
      achievableRate (sinr11Proposed α ρ_t γ₁ ζ (‖z 0‖ ^ 2)) :=
    achievableRate_mono h1 hsinr
  dsimp only [mem_ofPred_eq] at hz ⊢
  rw [secrecyRate_def] at hz ⊢
  linarith

/-- Remark `\label{remark2}`: monotonicity of `exactSOP2` in the SIC threshold SINR
$\gamma_{\mathrm{th}}$. -/
theorem exactSOP2_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hγ : γ₁ ≤ γ₂) :
    exactSOP2 α ρ_t γ₁ ζ Rth2 lam₁ lam₂ ≤ exactSOP2 α ρ_t γ₂ ζ Rth2 lam₁ lam₂ := by
  rw [exactSOP2_def, exactSOP2_def]
  refine measureReal_mono ?_
  intro z hz
  have hsinr := sinr22Proposed_antitone_gammaTh hα₁ hρ hζ (sq_nonneg ‖z 1‖) hγ
  have h2 : -1 < sinr22Proposed α ρ_t γ₂ ζ (‖z 1‖ ^ 2) := by
    linarith [sinr22Proposed_nonneg hα₁ hρ.le hζ (sq_nonneg ‖z 1‖) (γ_th := γ₂)]
  have hrate : achievableRate (sinr22Proposed α ρ_t γ₂ ζ (‖z 1‖ ^ 2)) ≤
      achievableRate (sinr22Proposed α ρ_t γ₁ ζ (‖z 1‖ ^ 2)) :=
    achievableRate_mono h2 hsinr
  dsimp only [mem_ofPred_eq] at hz ⊢
  rw [secrecyRate_def] at hz ⊢
  linarith

/-- Remark `\label{remark2}` (imperfect-SIC integral): monotonicity of `imperfectIntegralSOP1`
in $\gamma_{\mathrm{th}} \ge 0$. -/
theorem imperfectIntegralSOP1_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth1)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP1 α ρ_t γ₁ ζ Rth1 lam₁ lam₂ ≤
      imperfectIntegralSOP1 α ρ_t γ₂ ζ Rth1 lam₁ lam₂ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [imperfectIntegralSOP1_def, imperfectIntegralSOP1_def,
    ← integral_posOutageIntegrand_eq_Ioi h₂, ← integral_posOutageIntegrand_eq_Ioi h₂]
  have hi1 := integrable_posOutageIntegrand h₁ h₂ (measurable_quadW1 α ρ_t γ₁ ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁ hρ hγ₁ hζ hPi hy).le)
  have hi2 := integrable_posOutageIntegrand h₁ h₂ (measurable_quadW1 α ρ_t γ₂ ζ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁ hρ (hγ₁.trans hγ) hζ hPi hy).le)
  refine integral_mono hi1 hi2 fun y ↦ ?_
  rw [posOutageIntegrand_def, posOutageIntegrand_def]
  split_ifs with hy
  · gcongr
    exact quadW1_mono_gammaTh hα₀ hα₁ hρ hζ hPi hy hγ₁ hγ
  · exact le_rfl

/-- Remark `\label{remark2}` (imperfect-SIC integral): monotonicity of `imperfectIntegralSOP2`
in $\gamma_{\mathrm{th}} \ge 0$. -/
theorem imperfectIntegralSOP2_mono_gammaTh {α ρ_t γ₁ γ₂ ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth2)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP2 α ρ_t γ₁ ζ Rth2 lam₁ lam₂ ≤
      imperfectIntegralSOP2 α ρ_t γ₂ ζ Rth2 lam₁ lam₂ := by
  rw [imperfectIntegralSOP2_eq_imperfectIntegralSOP1,
    imperfectIntegralSOP2_eq_imperfectIntegralSOP1]
  exact imperfectIntegralSOP1_mono_gammaTh (sub_pos.mpr hα₁) (sub_le_self 1 hα₀)
    hρ hζ hR hγ₁ hγ h₂ h₁

/-- Remark `\label{remark1}`: monotonicity of `exactSOP1` in target secrecy rate
$R_{s1}^{\mathrm{th}}$. -/
theorem exactSOP1_mono_Rth {α ρ_t γ_th ζ R₁ R₂ lam₁ lam₂ : ℝ} (hR : R₁ ≤ R₂) :
    exactSOP1 α ρ_t γ_th ζ R₁ lam₁ lam₂ ≤ exactSOP1 α ρ_t γ_th ζ R₂ lam₁ lam₂ := by
  rw [exactSOP1_def, exactSOP1_def]
  exact measureReal_mono fun _ hz ↦ lt_of_lt_of_le hz hR

/-- Remark `\label{remark1}`: monotonicity of `exactSOP2` in target secrecy rate
$R_{s2}^{\mathrm{th}}$. -/
theorem exactSOP2_mono_Rth {α ρ_t γ_th ζ R₁ R₂ lam₁ lam₂ : ℝ} (hR : R₁ ≤ R₂) :
    exactSOP2 α ρ_t γ_th ζ R₁ lam₁ lam₂ ≤ exactSOP2 α ρ_t γ_th ζ R₂ lam₁ lam₂ := by
  rw [exactSOP2_def, exactSOP2_def]
  exact measureReal_mono fun _ hz ↦ lt_of_lt_of_le hz hR

/-- Remark `\label{remark1}`: monotonicity of `imperfectIntegralSOP1` in target secrecy rate
$R_{s1}^{\mathrm{th}} \ge 0$. -/
theorem imperfectIntegralSOP1_mono_Rth {α ρ_t γ_th ζ R₁ R₂ lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP1 α ρ_t γ_th ζ R₁ lam₁ lam₂ ≤
      imperfectIntegralSOP1 α ρ_t γ_th ζ R₂ lam₁ lam₂ := by
  have hPi₁ : 1 ≤ (2 : ℝ) ^ R₁ := Real.one_le_rpow (by norm_num) hR₁
  have hPi : (2 : ℝ) ^ R₁ ≤ (2 : ℝ) ^ R₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
  rw [imperfectIntegralSOP1_def, imperfectIntegralSOP1_def,
    ← integral_posOutageIntegrand_eq_Ioi h₂, ← integral_posOutageIntegrand_eq_Ioi h₂]
  have hi1 := integrable_posOutageIntegrand h₁ h₂ (measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ R₁))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁ hρ hγ hζ hPi₁ hy).le)
  have hi2 := integrable_posOutageIntegrand h₁ h₂ (measurable_quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ R₂))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁ hρ hγ hζ (hPi₁.trans hPi) hy).le)
  refine integral_mono hi1 hi2 fun y ↦ ?_
  rw [posOutageIntegrand_def, posOutageIntegrand_def]
  split_ifs with hy
  · gcongr
    exact quadW1_mono_Pi hα₀ hα₁ hρ hγ hζ hPi₁ hPi hy
  · exact le_rfl

/-- Remark `\label{remark1}`: monotonicity of `imperfectIntegralSOP2` in target secrecy rate
$R_{s2}^{\mathrm{th}} \ge 0$. -/
theorem imperfectIntegralSOP2_mono_Rth {α ρ_t γ_th ζ R₁ R₂ lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hζ : 0 ≤ ζ)
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP2 α ρ_t γ_th ζ R₁ lam₁ lam₂ ≤
      imperfectIntegralSOP2 α ρ_t γ_th ζ R₂ lam₁ lam₂ := by
  rw [imperfectIntegralSOP2_eq_imperfectIntegralSOP1,
    imperfectIntegralSOP2_eq_imperfectIntegralSOP1]
  exact imperfectIntegralSOP1_mono_Rth (sub_pos.mpr hα₁) (sub_le_self 1 hα₀)
    hρ hγ hζ hR₁ hR h₂ h₁

/-- Remark `\label{remark1}`: monotonicity of `perfectSOP1` in target secrecy rate
$R_{s1}^{\mathrm{th}}$. -/
theorem perfectSOP1_mono_Rth {α ρ_t R₁ R₂ lam₁ lam₂ : ℝ} (hR : R₁ ≤ R₂) :
    perfectSOP1 α ρ_t R₁ lam₁ lam₂ ≤ perfectSOP1 α ρ_t R₂ lam₁ lam₂ := by
  rw [perfectSOP1_def, perfectSOP1_def]
  exact measureReal_mono fun _ hz ↦ lt_of_lt_of_le hz hR

/-- Remark `\label{remark1}`: monotonicity of `perfectSOP2` in target secrecy rate
$R_{s2}^{\mathrm{th}}$. -/
theorem perfectSOP2_mono_Rth {α ρ_t R₁ R₂ lam₁ lam₂ : ℝ} (hR : R₁ ≤ R₂) :
    perfectSOP2 α ρ_t R₁ lam₁ lam₂ ≤ perfectSOP2 α ρ_t R₂ lam₁ lam₂ := by
  rw [perfectSOP2_def, perfectSOP2_def]
  exact measureReal_mono fun _ hz ↦ lt_of_lt_of_le hz hR

end WeightedVsExactAndRemarks

end Papers.arxiv_2308_08804

end
