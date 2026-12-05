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
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Section 5 Comparative Statics, Optimal Power Allocation, and Benchmark Check

Formalizes Section 5 (`\label{section7}`) of `arXiv:2308.08804v1` under standard Lean axioms:
monotonicity of exact and imperfect-SIC secrecy outage probabilities in the SIC sensitivity
parameter $\zeta$, zero-RI reduction to perfect SIC, SNR monotonicity in the noise-limited
regime, channel-gain scaling and distance/gain-contrast comparative statics, continuity of
`exactSOP1` and `exactSOP2` in $\alpha \in (0, 1)$, existence of optimal power allocations on
compact and interior intervals, and non-vacuity on the Section 5 benchmark parameters.

## Main declarations

* `exactSOP1_zero_zeta`, `exactSOP2_zero_zeta`, `exactSOP1_mono_zeta`, `exactSOP2_mono_zeta`,
  `perfectSOP1_le_exactSOP1`, `perfectSOP2_le_exactSOP2`,
  `imperfectIntegralSOP1_mono_zeta_of_Z1_nonpos`, `imperfectIntegralSOP2_mono_zeta_of_Z2_nonpos`:
  sensitivity parameter $\zeta$ monotonicity and reduction to perfect SIC.
* `perfectW1_strictAnti_rho`, `perfectSOP1_strictAnti_rho`, `perfectSOP1_antitone_rho`,
  `perfectSOP2_strictAnti_rho`, `perfectSOP2_antitone_rho`, `sicFailProb1_antitone_rho`,
  `sicFailProb2_antitone_rho`: SNR monotonicity in the noise-limited regime and first-stage SIC.
* `exactSOP1_eq_integral_expMeasure_one`, `exactSOP1_strictAnti_lam1`, `exactSOP1_antitone_lam1`,
  `exactSOP1_mono_lam2`, `exactSOP2_mono_lam1`, `exactSOP2_strictAnti_lam2`,
  `exactSOP2_antitone_lam2`, `exactSOP1_anti_exactSOP2_mono_of_gainContrast`,
  `exactSOP1_antitone_dist2`, `exactSOP2_mono_dist2`: channel power gain, distance $d_2$, and
  $\lambda_1/\lambda_2$ contrast comparative statics.
* `continuousOn_exactSOP1_Ioo`, `continuousOn_exactSOP2_Ioo`, `exists_isMinOn_exactSOP1_Icc`,
  `exists_isMinOn_exactSOP2_Icc`, `exists_isMinOn_exactSOP1_Ioo_of_lt_endpoints`,
  `exists_isMinOn_exactSOP2_Ioo_of_lt_endpoints`: continuity in $\alpha$ and optimal PA existence.
* `exactSOP1_pos`, `exactSOP1_lt_one`, `exactSOP2_pos`, `exactSOP2_lt_one`,
  `section5_benchmark_nonvacuous`: strict $(0, 1)$ bounds and Section 5 benchmark non-vacuity.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Section `\label{section7}`):

* Section 5.1 (`\label{validation_sim_ana}`, `\label{validation_ana_asy}`): SNR monotonicity and
  benchmark non-vacuity.
* Section 5.2 (`\label{validation_optimal_PA}`): relative distance $d_2$ comparative statics and
  optimal power allocation existence.
* Section 5.3 (`\label{senstivity_parameter}`): sensitivity parameter $\zeta$ monotonicity and
  $\zeta = 0$ reduction.
* Section 5.4 (`\label{performance}`): channel power gain $(\lambda_1, \lambda_2)$ and
  $\lambda_1/\lambda_2$ contrast comparative statics.

-/

public section

namespace Papers.arxiv_2308_08804

open MeasureTheory ProbabilityTheory Set Filter Topology

section SensitivityMonotonicity

private lemma secrecyOutage_mono_of_sinr_le {μ : Measure (Fin 2 → ℂ)} [IsFiniteMeasure μ]
    {f₁ f₂ g : (Fin 2 → ℂ) → ℝ} (Rth : ℝ)
    (hf₂ : ∀ z, -1 < f₂ z) (hle : ∀ z, f₂ z ≤ f₁ z) :
    μ.real {z | secrecyRate (f₁ z) (g z) < Rth} ≤
      μ.real {z | secrecyRate (f₂ z) (g z) < Rth} := by
  refine measureReal_mono fun z hz ↦ ?_
  have hr := achievableRate_mono (hf₂ z) (hle z)
  dsimp only [mem_ofPred_eq] at hz ⊢
  rw [secrecyRate_def] at hz ⊢
  linarith

private lemma sinr21_le_of_Z1_nonpos {α ρ_t γ_th x : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ_t)
    (hγ : 0 ≤ γ_th) (hx : 0 ≤ x) (hZ : Z1 α γ_th ρ_t ≤ 0) :
    sinr21 α ρ_t x ≤ γ_th := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [Z1_def] at hZ
    have h1α : 1 - α ≤ 0 := by nlinarith
    rw [sinr21_def]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1α hx)
      (add_nonneg (mul_nonneg hα hx) (inv_nonneg.mpr hρ.le))
  · exact (sinr21_lt_of_Z1_nonpos hα hρ hγ_pos hx hZ).le

private lemma integral_posOutageIntegrand_mono {lam₁ lam₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nn : ∀ y, 0 < y → 0 ≤ f₁ y) (hf₂_nn : ∀ y, 0 < y → 0 ≤ f₂ y)
    (hle : ∀ y, 0 < y → f₁ y ≤ f₂ y) :
    ∫ y, posOutageIntegrand lam₁ f₁ y ∂expMeasure lam₂⁻¹ ≤
      ∫ y, posOutageIntegrand lam₁ f₂ y ∂expMeasure lam₂⁻¹ := by
  refine integral_mono
    (integrable_posOutageIntegrand h₁ h₂ hf₁ hf₁_nn)
    (integrable_posOutageIntegrand h₁ h₂ hf₂ hf₂_nn) fun y ↦ ?_
  rw [posOutageIntegrand_def, posOutageIntegrand_def]
  split_ifs with hy
  · gcongr
    exact hle y hy
  · exact le_rfl

/-- At zero SIC sensitivity $\zeta = 0$, the exact proposed-model SOP $S_1$ collapses to the
perfect-SIC SOP $S_1^p$. -/
theorem exactSOP1_zero_zeta (α ρ_t γ_th Rth1 lam₁ lam₂ : ℝ) :
    exactSOP1 α ρ_t γ_th 0 Rth1 lam₁ lam₂ = perfectSOP1 α ρ_t Rth1 lam₁ lam₂ := by
  rw [exactSOP1_def, perfectSOP1_def]
  simp only [sinr11Proposed_zero_zeta]

/-- At zero SIC sensitivity $\zeta = 0$, the exact proposed-model SOP $S_2$ collapses to the
perfect-SIC SOP $S_2^p$. -/
theorem exactSOP2_zero_zeta (α ρ_t γ_th Rth2 lam₁ lam₂ : ℝ) :
    exactSOP2 α ρ_t γ_th 0 Rth2 lam₁ lam₂ = perfectSOP2 α ρ_t Rth2 lam₁ lam₂ := by
  rw [exactSOP2_def, perfectSOP2_def]
  simp only [sinr22Proposed_zero_zeta]

/-- Monotonicity of $S_1$ in SIC sensitivity $\zeta \ge 0$ (`\label{senstivity_parameter}`). -/
theorem exactSOP1_mono_zeta {α ρ_t γ_th ζ₁ ζ₂ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hρ : 0 < ρ_t) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    exactSOP1 α ρ_t γ_th ζ₁ Rth1 lam₁ lam₂ ≤ exactSOP1 α ρ_t γ_th ζ₂ Rth1 lam₁ lam₂ := by
  rw [exactSOP1_def, exactSOP1_def]
  exact secrecyOutage_mono_of_sinr_le Rth1 (fun z ↦ by
    linarith [sinr11Proposed_nonneg hα₀ hρ.le (hζ₁.trans hζ) (sq_nonneg ‖z 0‖) (γ_th := γ_th)])
    (fun z ↦ sinr11Proposed_antitone_zeta hα₀ hρ (sq_nonneg ‖z 0‖) hζ₁ hζ)

/-- Monotonicity of $S_2$ in SIC sensitivity $\zeta \ge 0$ (`\label{senstivity_parameter}`). -/
theorem exactSOP2_mono_zeta {α ρ_t γ_th ζ₁ ζ₂ Rth2 lam₁ lam₂ : ℝ}
    (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    exactSOP2 α ρ_t γ_th ζ₁ Rth2 lam₁ lam₂ ≤ exactSOP2 α ρ_t γ_th ζ₂ Rth2 lam₁ lam₂ := by
  rw [exactSOP2_def, exactSOP2_def]
  exact secrecyOutage_mono_of_sinr_le Rth2 (fun z ↦ by
    linarith [sinr22Proposed_nonneg hα₁ hρ.le (hζ₁.trans hζ) (sq_nonneg ‖z 1‖) (γ_th := γ_th)])
    (fun z ↦ sinr22Proposed_antitone_zeta hα₁ hρ (sq_nonneg ‖z 1‖) hζ₁ hζ)

/-- Residual interference never improves strong-user secrecy outage: $S_1^p \le S_1$. -/
theorem perfectSOP1_le_exactSOP1 {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) :
    perfectSOP1 α ρ_t Rth1 lam₁ lam₂ ≤ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  rw [← exactSOP1_zero_zeta α ρ_t γ_th Rth1 lam₁ lam₂]
  exact exactSOP1_mono_zeta hα₀ hρ le_rfl hζ

/-- Residual interference never improves weak-user secrecy outage: $S_2^p \le S_2$. -/
theorem perfectSOP2_le_exactSOP2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hζ : 0 ≤ ζ) :
    perfectSOP2 α ρ_t Rth2 lam₁ lam₂ ≤ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [← exactSOP2_zero_zeta α ρ_t γ_th Rth2 lam₁ lam₂]
  exact exactSOP2_mono_zeta hα₁ hρ le_rfl hζ

/-- When $Z_1 \le 0$, `imperfectIntegralSOP1` is monotone nondecreasing in $\zeta \ge 0$. -/
theorem imperfectIntegralSOP1_mono_zeta_of_Z1_nonpos {α ρ_t γ_th ζ₁ ζ₂ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hR : 0 ≤ Rth1)
    (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) (hZ : Z1 α γ_th ρ_t ≤ 0)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP1 α ρ_t γ_th ζ₁ Rth1 lam₁ lam₂ ≤
      imperfectIntegralSOP1 α ρ_t γ_th ζ₂ Rth1 lam₁ lam₂ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  rw [imperfectIntegralSOP1_def, imperfectIntegralSOP1_def,
    ← integral_posOutageIntegrand_eq_Ioi h₂, ← integral_posOutageIntegrand_eq_Ioi h₂]
  refine integral_posOutageIntegrand_mono h₁ h₂
    (measurable_quadW1 α ρ_t γ_th ζ₁ ((2 : ℝ) ^ Rth1))
    (measurable_quadW1 α ρ_t γ_th ζ₂ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ (quadW1_pos hα₀ hα₁ hρ hγ hζ₁ hPi hy).le)
    (fun y hy ↦ (quadW1_pos hα₀ hα₁ hρ hγ (hζ₁.trans hζ) hPi hy).le) fun y hy ↦ ?_
  exact quadW1_mono_zeta hα₀ hα₁ hρ hγ hPi hy hζ₁ hζ
    (sinr21_le_of_Z1_nonpos hα₀.le hρ hγ (quadW1_pos hα₀ hα₁ hρ hγ hζ₁ hPi hy).le hZ)

/-- When $Z_2 \le 0$, `imperfectIntegralSOP2` is monotone nondecreasing in $\zeta \ge 0$. -/
theorem imperfectIntegralSOP2_mono_zeta_of_Z2_nonpos {α ρ_t γ_th ζ₁ ζ₂ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 ≤ γ_th) (hR : 0 ≤ Rth2)
    (hζ₁ : 0 ≤ ζ₁) (hζ : ζ₁ ≤ ζ₂) (hZ : Z2 α γ_th ρ_t ≤ 0)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    imperfectIntegralSOP2 α ρ_t γ_th ζ₁ Rth2 lam₁ lam₂ ≤
      imperfectIntegralSOP2 α ρ_t γ_th ζ₂ Rth2 lam₁ lam₂ := by
  rw [imperfectIntegralSOP2_eq_imperfectIntegralSOP1,
    imperfectIntegralSOP2_eq_imperfectIntegralSOP1]
  rw [Z2_eq_Z1] at hZ
  exact imperfectIntegralSOP1_mono_zeta_of_Z1_nonpos (sub_pos.mpr hα₁) (sub_le_self 1 hα₀)
    hρ hγ hR hζ₁ hζ hZ h₂ h₁

end SensitivityMonotonicity

section SNRMonotonicity

/-- In the noise-limited regime ($\zeta = 0$), $W_1^p$ is strictly decreasing in SNR
$\rho_t > 0$ for $\alpha \in (0, 1)$, $\Pi_1 \ge 1$, and $y > 0$. -/
theorem perfectW1_strictAnti_rho {α ρ_t₁ ρ_t₂ Pi₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hPi : 1 ≤ Pi₁) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ < ρ_t₂)
    (hy : 0 < y) :
    perfectW1 α ρ_t₂ Pi₁ y < perfectW1 α ρ_t₁ Pi₁ y := by
  have hρ₂ : 0 < ρ_t₂ := hρ₁.trans hρ
  rw [perfectW1_eq_add hα₀ hα₁.le hρ₂ hy.le, perfectW1_eq_add hα₀ hα₁.le hρ₁ hy.le]
  have hden₁ : 0 < (1 - α) * ρ_t₁ * y + 1 := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hlt1 : Pi₁ * y / ((1 - α) * ρ_t₂ * y + 1) < Pi₁ * y / ((1 - α) * ρ_t₁ * y + 1) := by
    refine div_lt_div_of_pos_left (mul_pos (by linarith) hy) hden₁ ?_
    nlinarith [mul_pos (sub_pos.mpr hα₁) hy]
  have hle2 : (Pi₁ - 1) / (α * ρ_t₂) ≤ (Pi₁ - 1) / (α * ρ_t₁) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hPi) (mul_pos hα₀ hρ₁)
      (mul_le_mul_of_nonneg_left hρ.le hα₀.le)
  linarith

private lemma perfectW1_antitone_rho {α ρ_t₁ ρ_t₂ Pi₁ y : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hPi : 1 ≤ Pi₁) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ ≤ ρ_t₂)
    (hy : 0 ≤ y) :
    perfectW1 α ρ_t₂ Pi₁ y ≤ perfectW1 α ρ_t₁ Pi₁ y := by
  have hρ₂ : 0 < ρ_t₂ := hρ₁.trans_le hρ
  rcases eq_or_lt_of_le hα₁ with rfl | hα₁_lt
  · rw [perfectW1_eq_add hα₀ le_rfl hρ₂ hy, perfectW1_eq_add hα₀ le_rfl hρ₁ hy]
    simp only [sub_self, zero_mul, zero_add, div_one, one_mul, add_le_add_iff_left]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hPi) hρ₁ hρ
  · rcases eq_or_lt_of_le hρ with rfl | hρ_lt
    · exact le_rfl
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · rw [perfectW1_eq_add hα₀ hα₁ hρ₂ le_rfl, perfectW1_eq_add hα₀ hα₁ hρ₁ le_rfl]
        simp only [mul_zero, zero_div, zero_add]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hPi) (mul_pos hα₀ hρ₁)
          (mul_le_mul_of_nonneg_left hρ_lt.le hα₀.le)
      · exact (perfectW1_strictAnti_rho hα₀ hα₁_lt hPi hρ₁ hρ_lt hy_pos).le

private lemma integral_pos_of_nonneg_of_Ioi_subset_support {lam₂ : ℝ} (h₂ : 0 < lam₂)
    {g : ℝ → ℝ} (hg_int : Integrable g (expMeasure lam₂⁻¹)) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_pos : ∀ y, 0 < y → 0 < g y) :
    0 < ∫ y, g y ∂expMeasure lam₂⁻¹ := by
  rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
  have hIoi : 0 < expMeasure lam₂⁻¹ (Ioi 0) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure (inv_pos.mpr h₂) 0]
    simp
  exact lt_of_lt_of_le hIoi (measure_mono fun y hy ↦ (hg_pos y hy).ne')

private lemma integral_posOutageIntegrand_strictMono_of_lt {lam₁ lam₁' lam₂ : ℝ}
    {f f' : ℝ → ℝ} (h₁ : 0 < lam₁) (h₁' : 0 < lam₁') (h₂ : 0 < lam₂)
    (hf : Measurable f) (hf' : Measurable f')
    (hf_nn : ∀ y, 0 < y → 0 ≤ f y) (hf'_nn : ∀ y, 0 < y → 0 ≤ f' y)
    (hlt : ∀ y, 0 < y → f y / lam₁ < f' y / lam₁') :
    ∫ y, posOutageIntegrand lam₁ f y ∂expMeasure lam₂⁻¹ <
      ∫ y, posOutageIntegrand lam₁' f' y ∂expMeasure lam₂⁻¹ := by
  have hint := integrable_posOutageIntegrand h₁ h₂ hf hf_nn
  have hint' := integrable_posOutageIntegrand h₁' h₂ hf' hf'_nn
  rw [← sub_pos, ← integral_sub hint' hint]
  have hexp : ∀ y, 0 < y → Real.exp (-f' y / lam₁') < Real.exp (-f y / lam₁) := fun y hy ↦ by
    apply Real.exp_lt_exp.mpr
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact hlt y hy
  refine integral_pos_of_nonneg_of_Ioi_subset_support h₂ (hint'.sub hint) (fun y ↦ ?_)
    fun y hy ↦ ?_
  · rw [posOutageIntegrand_def, posOutageIntegrand_def]
    split_ifs with hy0
    · linarith [hexp y hy0]
    · simp
  · rw [posOutageIntegrand_def, posOutageIntegrand_def]
    simp only [hy, ↓reduceIte]
    linarith [hexp y hy]

/-- Strict antitonicity of the perfect-SIC strong-user SOP $S_1^p$ in transmit SNR $\rho_t > 0$
for $\alpha \in (0, 1)$, $R_{s1}^{\mathrm{th}} \ge 0$, and $\lambda_1, \lambda_2 > 0$. -/
theorem perfectSOP1_strictAnti_rho {α ρ_t₁ ρ_t₂ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ < ρ_t₂)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP1 α ρ_t₂ Rth1 lam₁ lam₂ < perfectSOP1 α ρ_t₁ Rth1 lam₁ lam₂ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have hρ₂ : 0 < ρ_t₂ := hρ₁.trans hρ
  rw [perfectSOP1_eq_integral_expMeasure hα₀ hα₁.le hρ₂ hR h₁ h₂,
    perfectSOP1_eq_integral_expMeasure hα₀ hα₁.le hρ₁ hR h₁ h₂]
  simp only [← posOutageIntegrand_def]
  refine integral_posOutageIntegrand_strictMono_of_lt h₁ h₁ h₂
    (measurable_perfectW1 α ρ_t₂ ((2 : ℝ) ^ Rth1))
    (measurable_perfectW1 α ρ_t₁ ((2 : ℝ) ^ Rth1))
    (fun y hy ↦ perfectW1_nonneg hα₀ hα₁.le hρ₂ hPi hy.le)
    (fun y hy ↦ perfectW1_nonneg hα₀ hα₁.le hρ₁ hPi hy.le) fun y hy ↦ ?_
  exact div_lt_div_of_pos_right (perfectW1_strictAnti_rho hα₀ hα₁ hPi hρ₁ hρ hy) h₁

private lemma perfectOutage_antitone_rho {α ρ_t₁ ρ_t₂ Rth : ℝ}
    {μ : Measure (Fin 2 → ℂ)} [IsFiniteMeasure μ] {X Y : (Fin 2 → ℂ) → ℝ}
    (hX : ∀ z, 0 ≤ X z) (hY : ∀ z, 0 ≤ Y z)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ ≤ ρ_t₂) (hR : 0 ≤ Rth) :
    μ.real {z | secrecyRate (sinr11Perfect α ρ_t₂ (X z)) (sinr12 α ρ_t₂ (Y z)) < Rth} ≤
      μ.real {z | secrecyRate (sinr11Perfect α ρ_t₁ (X z)) (sinr12 α ρ_t₁ (Y z)) < Rth} := by
  rcases eq_or_lt_of_le hα₀ with rfl | hα₀_pos
  · simp only [sinr11Perfect_def, sinr12_def, zero_mul, zero_div]
    exact le_rfl
  · have hPi : 1 ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hR
    have hρ₂ : 0 < ρ_t₂ := hρ₁.trans_le hρ
    refine measureReal_mono fun z hz ↦ ?_
    dsimp only [mem_ofPred_eq] at hz ⊢
    have h11 : ∀ ρ, 0 < ρ → -1 < sinr11Perfect α ρ (X z) := fun ρ hρ ↦ by
      linarith [sinr11Perfect_nonneg hα₀_pos.le hρ.le (hX z)]
    have h12 : ∀ ρ, 0 < ρ → -1 < sinr12 α ρ (Y z) := fun ρ hρ ↦ by
      linarith [sinr12_nonneg hα₀_pos.le hα₁ hρ.le (hY z)]
    rw [secrecyRate_lt_iff_ratio_lt (h12 ρ_t₂ hρ₂) (h11 ρ_t₂ hρ₂),
      ratio11Perfect_lt_iff_lt_perfectW1 hα₀_pos hα₁ hρ₂ (hY z)] at hz
    rw [secrecyRate_lt_iff_ratio_lt (h12 ρ_t₁ hρ₁) (h11 ρ_t₁ hρ₁),
      ratio11Perfect_lt_iff_lt_perfectW1 hα₀_pos hα₁ hρ₁ (hY z)]
    exact hz.trans_le (perfectW1_antitone_rho hα₀_pos hα₁ hPi hρ₁ hρ (hY z))

/-- Antitonicity of the perfect-SIC strong-user SOP $S_1^p$ in transmit SNR $\rho_t > 0$. -/
theorem perfectSOP1_antitone_rho {α ρ_t₁ ρ_t₂ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ ≤ ρ_t₂) (hR : 0 ≤ Rth1) :
    perfectSOP1 α ρ_t₂ Rth1 lam₁ lam₂ ≤ perfectSOP1 α ρ_t₁ Rth1 lam₁ lam₂ := by
  rw [perfectSOP1_def, perfectSOP1_def]
  exact perfectOutage_antitone_rho (fun z ↦ sq_nonneg ‖z 0‖) (fun z ↦ sq_nonneg ‖z 1‖)
    hα₀ hα₁ hρ₁ hρ hR

/-- Strict antitonicity of the perfect-SIC weak-user SOP $S_2^p$ in transmit SNR $\rho_t > 0$
for $\alpha \in (0, 1)$, $R_{s2}^{\mathrm{th}} \ge 0$, and $\lambda_1, \lambda_2 > 0$. -/
theorem perfectSOP2_strictAnti_rho {α ρ_t₁ ρ_t₂ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ < ρ_t₂)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    perfectSOP2 α ρ_t₂ Rth2 lam₁ lam₂ < perfectSOP2 α ρ_t₁ Rth2 lam₁ lam₂ := by
  rw [perfectSOP2_eq_perfectSOP1 h₁ h₂, perfectSOP2_eq_perfectSOP1 h₁ h₂]
  exact perfectSOP1_strictAnti_rho (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ₁ hρ hR h₂ h₁

/-- Antitonicity of the perfect-SIC weak-user SOP $S_2^p$ in transmit SNR $\rho_t > 0$. -/
theorem perfectSOP2_antitone_rho {α ρ_t₁ ρ_t₂ Rth2 lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ ≤ ρ_t₂) (hR : 0 ≤ Rth2) :
    perfectSOP2 α ρ_t₂ Rth2 lam₁ lam₂ ≤ perfectSOP2 α ρ_t₁ Rth2 lam₁ lam₂ := by
  rw [perfectSOP2_def, perfectSOP2_def]
  simp only [sinr22Perfect_eq_sinr11Perfect, sinr21_eq_sinr12]
  exact perfectOutage_antitone_rho (fun z ↦ sq_nonneg ‖z 1‖) (fun z ↦ sq_nonneg ‖z 0‖)
    (sub_nonneg.mpr hα₁) (sub_le_self 1 hα₀) hρ₁ hρ hR

private lemma sinr21_mono_rho {α ρ_t₁ ρ_t₂ x : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ ≤ ρ_t₂) (hx : 0 ≤ x) :
    sinr21 α ρ_t₁ x ≤ sinr21 α ρ_t₂ x := by
  rw [sinr21_def, sinr21_def]
  have hρ₂ : 0 < ρ_t₂ := hρ₁.trans_le hρ
  have hden₂ : 0 < α * x + ρ_t₂⁻¹ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hα₀ hx) (inv_pos.mpr hρ₂)
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hα₁) hx) hden₂
    (add_le_add_right (inv_anti₀ hρ₁ hρ) (α * x))

/-- First-stage SIC failure probability $\mathbb{P}\{\gamma_{21} < \gamma_{\mathrm{th}}\}$ is
antitone in transmit SNR $\rho_t > 0$. -/
theorem sicFailProb1_antitone_rho {α ρ_t₁ ρ_t₂ γ_th lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ ≤ ρ_t₂) :
    sicFailProb1 α ρ_t₂ γ_th lam₁ lam₂ ≤ sicFailProb1 α ρ_t₁ γ_th lam₁ lam₂ := by
  rw [sicFailProb1_def, sicFailProb1_def]
  exact measureReal_mono fun z hz ↦
    (sinr21_mono_rho hα₀ hα₁ hρ₁ hρ (sq_nonneg ‖z 0‖)).trans_lt hz

/-- First-stage SIC failure probability $\mathbb{P}\{\gamma_{12} < \gamma_{\mathrm{th}}\}$ is
antitone in transmit SNR $\rho_t > 0$. -/
theorem sicFailProb2_antitone_rho {α ρ_t₁ ρ_t₂ γ_th lam₁ lam₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ₁ : 0 < ρ_t₁) (hρ : ρ_t₁ ≤ ρ_t₂) :
    sicFailProb2 α ρ_t₂ γ_th lam₁ lam₂ ≤ sicFailProb2 α ρ_t₁ γ_th lam₁ lam₂ := by
  rw [sicFailProb2_def, sicFailProb2_def]
  simp only [sinr12_eq_sinr21]
  exact measureReal_mono fun z hz ↦
    (sinr21_mono_rho (sub_nonneg.mpr hα₁) (sub_le_self 1 hα₀)
      hρ₁ hρ (sq_nonneg ‖z 1‖)).trans_lt hz

end SNRMonotonicity

section ChannelGainAndDistanceStatics

private lemma exactSOP1_eq_integral_posOutageIntegrand {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      ∫ y, posOutageIntegrand lam₁
        (fun t ↦ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t)
          (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t)) y ∂expMeasure lam₂⁻¹ := by
  rw [exactSOP1_eq_integral_expMeasure hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
  congr 1
  funext y
  exact (posOutageIntegrand_def lam₁ (fun t ↦
    max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t)
      (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t)) y).symm

/-- Unit-rate exponential integral representation of `exactSOP1`, pulling the weak-user mean gain
$\lambda_2$ inside the threshold integrand via `expMeasure_map_const_mul`. -/
theorem exactSOP1_eq_integral_expMeasure_one {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ =
      ∫ u, posOutageIntegrand lam₁
        (fun t ↦ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t)
          (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t)) (lam₂ * u) ∂expMeasure 1 := by
  rw [exactSOP1_eq_integral_posOutageIntegrand hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
  have hmap : expMeasure lam₂⁻¹ = (expMeasure 1).map (lam₂ * ·) := by
    rw [TauCeti.Probability.expMeasure_map_const_mul h₂, one_div]
  have hm : Measurable (posOutageIntegrand lam₁
      (fun t ↦ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t)
        (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t))) :=
    measurable_posOutageIntegrand (measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))
  rw [hmap]
  exact integral_map (by fun_prop) hm.aestronglyMeasurable

/-- Strong-user SOP $S_1$ is strictly decreasing in strong-user mean channel gain $\lambda_1 > 0$.
-/
theorem exactSOP1_strictAnti_lam1 {α ρ_t γ_th ζ Rth1 lam₁ lam₁' lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (hlam₁ : lam₁ < lam₁') (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁' lam₂ < exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have h₁' : 0 < lam₁' := h₁.trans hlam₁
  rw [exactSOP1_eq_integral_posOutageIntegrand hα₀ hα₁ hρ hγ hζ hR h₁' h₂,
    exactSOP1_eq_integral_posOutageIntegrand hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
  have hm := measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1)
  have hnn : ∀ y, 0 < y →
      0 ≤ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y) (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) :=
    fun y hy ↦ (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _)
  refine integral_posOutageIntegrand_strictMono_of_lt h₁' h₁ h₂ hm hm hnn hnn fun y hy ↦ ?_
  have hpos : 0 < max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
      (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) :=
    (perfectW1_pos hα₀ hα₁.le hρ hPi hy).trans_le (le_max_right _ _)
  exact div_lt_div_of_pos_left hpos h₁ hlam₁

/-- Strong-user SOP $S_1$ is antitone in strong-user mean channel gain $\lambda_1 > 0$. -/
theorem exactSOP1_antitone_lam1 {α ρ_t γ_th ζ Rth1 lam₁ lam₁' lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (hlam₁ : lam₁ ≤ lam₁') (h₂ : 0 < lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁' lam₂ ≤ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ := by
  rcases eq_or_lt_of_le hlam₁ with rfl | hlt
  · exact le_rfl
  · exact (exactSOP1_strictAnti_lam1 hα₀ hα₁ hρ hγ hζ hR h₁ hlt h₂).le

/-- Strong-user SOP $S_1$ is monotone nondecreasing in weak-user mean channel gain
$\lambda_2 > 0$. -/
theorem exactSOP1_mono_lam2 {α ρ_t γ_th ζ Rth1 lam₁ lam₂ lam₂' : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hlam₂ : lam₂ ≤ lam₂') :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ≤ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂' := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have h₂' : 0 < lam₂' := h₂.trans_le hlam₂
  rw [exactSOP1_eq_integral_expMeasure_one hα₀ hα₁ hρ hγ hζ hR h₁ h₂,
    exactSOP1_eq_integral_expMeasure_one hα₀ hα₁ hρ hγ hζ hR h₁ h₂']
  let g : ℝ → ℝ := fun t ↦
    max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t) (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t)
  have heq : ∀ {lam : ℝ}, 0 < lam →
      (fun u ↦ posOutageIntegrand lam₁ g (lam * u)) =
        posOutageIntegrand lam₁ (fun u ↦ g (lam * u)) := by
    intro lam hlam
    funext u
    simp only [posOutageIntegrand_def, mul_pos_iff_of_pos_left hlam]
  rw [heq h₂, heq h₂', ← inv_one]
  have hm : ∀ lam : ℝ, Measurable fun u ↦ g (lam * u) := fun lam ↦
    (measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1)).comp
      (measurable_const_mul lam)
  refine integral_posOutageIntegrand_mono h₁ one_pos (hm lam₂) (hm lam₂')
    (fun u hu ↦ (perfectW1_nonneg hα₀ hα₁.le hρ hPi (mul_pos h₂ hu).le).trans (le_max_right _ _))
    (fun u hu ↦ (perfectW1_nonneg hα₀ hα₁.le hρ hPi (mul_pos h₂' hu).le).trans (le_max_right _ _))
    fun u hu ↦ ?_
  exact max_quadW1_perfectW1_mono_y hα₀ hα₁.le hρ hγ.le hζ hPi (mul_pos h₂ hu)
    (mul_le_mul_of_nonneg_right hlam₂ hu.le)

/-- Weak-user SOP $S_2$ is monotone nondecreasing in strong-user mean channel gain
$\lambda_1 > 0$. -/
theorem exactSOP2_mono_lam1 {α ρ_t γ_th ζ Rth2 lam₁ lam₁' lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (hlam₁ : lam₁ ≤ lam₁') (h₂ : 0 < lam₂) :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ ≤ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁' lam₂ := by
  rw [exactSOP2_eq_exactSOP1 h₁ h₂, exactSOP2_eq_exactSOP1 (h₁.trans_le hlam₁) h₂]
  exact exactSOP1_mono_lam2 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁ hlam₁

/-- Weak-user SOP $S_2$ is strictly decreasing in weak-user mean channel gain $\lambda_2 > 0$. -/
theorem exactSOP2_strictAnti_lam2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ lam₂' : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hlam₂ : lam₂ < lam₂') :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂' < exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [exactSOP2_eq_exactSOP1 h₁ (h₂.trans hlam₂), exactSOP2_eq_exactSOP1 h₁ h₂]
  exact exactSOP1_strictAnti_lam1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ hlam₂ h₁

/-- Weak-user SOP $S_2$ is antitone in weak-user mean channel gain $\lambda_2 > 0$. -/
theorem exactSOP2_antitone_lam2 {α ρ_t γ_th ζ Rth2 lam₁ lam₂ lam₂' : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hlam₂ : lam₂ ≤ lam₂') :
    exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂' ≤ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [exactSOP2_eq_exactSOP1 h₁ (h₂.trans_le hlam₂), exactSOP2_eq_exactSOP1 h₁ h₂]
  exact exactSOP1_antitone_lam1 (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ hlam₂ h₁

/-- Contradictory gain-contrast effect (`\label{performance}`): increasing channel gain contrast
($\lambda_1' \ge \lambda_1$ and $\lambda_2' \le \lambda_2$) simultaneously decreases $S_1$ and
increases $S_2$. -/
theorem exactSOP1_anti_exactSOP2_mono_of_gainContrast
    {α ρ_t γ_th ζ Rth1 Rth2 lam₁ lam₁' lam₂ lam₂' : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR₁ : 0 ≤ Rth1) (hR₂ : 0 ≤ Rth2)
    (h₁ : 0 < lam₁) (hlam₁ : lam₁ ≤ lam₁') (h₂' : 0 < lam₂') (hlam₂ : lam₂' ≤ lam₂) :
    exactSOP1 α ρ_t γ_th ζ Rth1 lam₁' lam₂' ≤ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ ≤ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁' lam₂' := by
  have h₁' : 0 < lam₁' := h₁.trans_le hlam₁
  have h₂ : 0 < lam₂ := h₂'.trans_le hlam₂
  refine ⟨?_, ?_⟩
  · exact (exactSOP1_antitone_lam1 hα₀ hα₁ hρ hγ hζ hR₁ h₁ hlam₁ h₂').trans
      (exactSOP1_mono_lam2 hα₀ hα₁ hρ hγ hζ hR₁ h₁ h₂' hlam₂)
  · exact (exactSOP2_mono_lam1 hα₀ hα₁ hρ hγ hζ hR₂ h₁ hlam₁ h₂).trans
      (exactSOP2_antitone_lam2 hα₀ hα₁ hρ hγ hζ hR₂ h₁' h₂' hlam₂)

/-- Increasing the weak-user link distance $d_2$ decreases the strong-user SOP $S_1$
(`\label{validation_optimal_PA}`). -/
theorem exactSOP1_antitone_dist2 {α ρ_t γ_th ζ Rth1 Lc e d₁ d₂ d₂' : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (hLc : 0 < Lc) (he : 0 ≤ e)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd : d₂ ≤ d₂') :
    exactSOP1 α ρ_t γ_th ζ Rth1 (pathLossMean Lc e d₁) (pathLossMean Lc e d₂') ≤
      exactSOP1 α ρ_t γ_th ζ Rth1 (pathLossMean Lc e d₁) (pathLossMean Lc e d₂) :=
  exactSOP1_mono_lam2 hα₀ hα₁ hρ hγ hζ hR (pathLossMean_pos hLc hd₁)
    (pathLossMean_pos hLc (hd₂.trans_le hd)) (pathLossMean_antitone_dist hLc he hd₂ hd)

/-- Increasing the weak-user link distance $d_2$ increases the weak-user SOP $S_2$
(`\label{validation_optimal_PA}`). -/
theorem exactSOP2_mono_dist2 {α ρ_t γ_th ζ Rth2 Lc e d₁ d₂ d₂' : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (hLc : 0 < Lc) (he : 0 ≤ e)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd : d₂ ≤ d₂') :
    exactSOP2 α ρ_t γ_th ζ Rth2 (pathLossMean Lc e d₁) (pathLossMean Lc e d₂) ≤
      exactSOP2 α ρ_t γ_th ζ Rth2 (pathLossMean Lc e d₁) (pathLossMean Lc e d₂') :=
  exactSOP2_antitone_lam2 hα₀ hα₁ hρ hγ hζ hR (pathLossMean_pos hLc hd₁)
    (pathLossMean_pos hLc (hd₂.trans_le hd)) (pathLossMean_antitone_dist hLc he hd₂ hd)

end ChannelGainAndDistanceStatics

section ContinuityAndOptimalPA

private lemma continuousAt_quadW1_alpha {α₀ ρ_t γ_th ζ Pi₁ y : ℝ}
    (hα₀ : α₀ ∈ Ioo 0 1) (hρ : 0 < ρ_t) (hy : 0 ≤ y) :
    ContinuousAt (fun α ↦ quadW1 α ρ_t γ_th ζ Pi₁ y) α₀ := by
  have hK : Continuous fun α ↦ K1 α ρ_t y := by rw [funext fun α ↦ K1_def α ρ_t y]; fun_prop
  have hA : Continuous fun α ↦ quadA1 α ρ_t y := by
    rw [funext fun α ↦ quadA1_def α ρ_t y]; fun_prop
  have hB : Continuous fun α ↦ quadB1 α ρ_t γ_th ζ Pi₁ y := by
    rw [funext fun α ↦ quadB1_def α ρ_t γ_th ζ Pi₁ y]; fun_prop
  have hC : Continuous fun α ↦ quadC1 α ρ_t γ_th ζ Pi₁ y := by
    rw [funext fun α ↦ quadC1_def α ρ_t γ_th ζ Pi₁ y]; fun_prop
  have hnum : Continuous fun α ↦ -quadB1 α ρ_t γ_th ζ Pi₁ y +
      Real.sqrt (quadB1 α ρ_t γ_th ζ Pi₁ y ^ 2 -
        4 * quadA1 α ρ_t y * quadC1 α ρ_t γ_th ζ Pi₁ y) := by fun_prop
  rw [funext fun α ↦ quadW1_def α ρ_t γ_th ζ Pi₁ y]
  exact hnum.continuousAt.div (continuous_const.mul hA).continuousAt
    (mul_ne_zero two_ne_zero (quadA1_pos hα₀.1 hα₀.2.le hρ hy).ne')

private lemma continuousAt_perfectW1_alpha {α₀ ρ_t Pi₁ y : ℝ}
    (hα₀ : α₀ ∈ Ioo 0 1) (hρ : 0 < ρ_t) (hy : 0 ≤ y) :
    ContinuousAt (fun α ↦ perfectW1 α ρ_t Pi₁ y) α₀ := by
  have h12_den : (1 - α₀) * y + ρ_t⁻¹ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hα₀.2.le) hy) (inv_pos.mpr hρ)).ne'
  have h12 : ContinuousAt (fun α ↦ sinr12 α ρ_t y) α₀ := by
    rw [funext fun α ↦ sinr12_def α ρ_t y]
    refine (continuous_id.mul continuous_const).continuousAt.div ?_ h12_den
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      continuous_const).continuousAt
  have hnum : ContinuousAt (fun α ↦ Pi₁ * (1 + sinr12 α ρ_t y) - 1) α₀ :=
    (continuousAt_const.mul (continuousAt_const.add h12)).sub continuousAt_const
  rw [funext fun α ↦ perfectW1_def α ρ_t Pi₁ y]
  exact hnum.div (continuousAt_id.mul continuousAt_const) (mul_ne_zero hα₀.1.ne' hρ.ne')

/-- Continuity of $S_1(\alpha)$ on $(0, 1)$ via dominated convergence
(`\label{validation_optimal_PA}`). -/
theorem continuousOn_exactSOP1_Ioo {ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth1)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    ContinuousOn (fun α ↦ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂) (Ioo 0 1) := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  intro α₀ hα₀
  refine ContinuousAt.continuousWithinAt ?_
  let F : ℝ → ℝ → ℝ := fun α y ↦ posOutageIntegrand lam₁
    (fun t ↦ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t)
      (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t)) y
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 α₀ := isOpen_Ioo.mem_nhds hα₀
  have hev : ∀ᶠ α in 𝓝 α₀,
      exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ = ∫ y, F α y ∂expMeasure lam₂⁻¹ := by
    filter_upwards [hmem] with α hα
    exact exactSOP1_eq_integral_posOutageIntegrand hα.1 hα.2 hρ hγ hζ hR h₁ h₂
  rw [ContinuousAt, exactSOP1_eq_integral_posOutageIntegrand hα₀.1 hα₀.2 hρ hγ hζ hR h₁ h₂]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
    (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_)
  · exact Eventually.of_forall fun α ↦ (measurable_posOutageIntegrand
      (measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1))).aestronglyMeasurable
  · filter_upwards [hmem] with α hα
    refine ae_of_all _ fun y ↦ ?_
    have hnn := posOutageIntegrand_nonneg h₁ (f := fun t ↦
      max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t) (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t))
      (fun t ht ↦ (perfectW1_nonneg hα.1 hα.2.le hρ hPi ht.le).trans (le_max_right _ _)) y
    rw [Real.norm_of_nonneg hnn]
    exact posOutageIntegrand_le_one y
  · refine ae_of_all _ fun y ↦ ?_
    by_cases hy : 0 < y
    · have hmax : ContinuousAt (fun α ↦ max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
          (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y)) α₀ :=
        (continuousAt_quadW1_alpha hα₀ hρ hy.le).max (continuousAt_perfectW1_alpha hα₀ hρ hy.le)
      have hcont : ContinuousAt
          (fun α ↦ 1 - Real.exp (-max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) y)
            (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) y) / lam₁)) α₀ :=
        continuousAt_const.sub (Real.continuous_exp.continuousAt.comp (hmax.neg.div_const lam₁))
      simpa only [F, posOutageIntegrand_def, hy, ↓reduceIte] using hcont.tendsto
    · simp only [F, posOutageIntegrand_def, hy, ↓reduceIte]
      exact tendsto_const_nhds

/-- Continuity of $S_2(\alpha)$ on $(0, 1)$ by exchange symmetry from
`continuousOn_exactSOP1_Ioo`. -/
theorem continuousOn_exactSOP2_Ioo {ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth2)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    ContinuousOn (fun α ↦ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂) (Ioo 0 1) := by
  have hcomp : ContinuousOn
      (fun α ↦ exactSOP1 (1 - α) ρ_t γ_th ζ Rth2 lam₂ lam₁) (Ioo 0 1) :=
    (continuousOn_exactSOP1_Ioo hρ hγ hζ hR h₂ h₁).comp
      (continuous_const.sub continuous_id).continuousOn
      fun α hα ↦ ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  exact hcomp.congr fun α _ ↦ exactSOP2_eq_exactSOP1 h₁ h₂

private lemma exists_isMinOn_Icc_of_continuousOn_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hf : ContinuousOn f (Ioo 0 1)) :
    ∃ αStar ∈ Icc a b, IsMinOn f (Icc a b) αStar :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (hf.mono fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩)

private lemma exists_isMinOn_Ioo_of_continuousOn_Ioo {f : ℝ → ℝ} {a b z : ℝ}
    (ha : 0 < a) (hb : b < 1) (hf : ContinuousOn f (Ioo 0 1))
    (hz : z ∈ Ioo a b) (hza : f z < f a) (hzb : f z < f b) :
    ∃ αStar ∈ Ioo a b, IsMinOn f (Icc a b) αStar := by
  refine isCompact_Icc.exists_isMinOn_mem_subset
    (hf.mono fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩) (Ioo_subset_Icc_self hz) ?_
  intro z' ⟨hz'Icc, hz'nIoo⟩
  rcases eq_or_lt_of_le hz'Icc.1 with rfl | hlt
  · exact hza
  · exact (le_antisymm hz'Icc.2 (not_lt.mp fun h ↦ hz'nIoo ⟨hlt, h⟩)) ▸ hzb

/-- Existence of an optimal PA $\alpha^* \in [a, b] \subset (0, 1)$ minimizing $S_1$
(`\label{validation_optimal_PA}`). -/
theorem exists_isMinOn_exactSOP1_Icc {a b ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    ∃ αStar ∈ Icc a b,
      IsMinOn (fun α ↦ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂) (Icc a b) αStar :=
  exists_isMinOn_Icc_of_continuousOn_Ioo ha hab hb (continuousOn_exactSOP1_Ioo hρ hγ hζ hR h₁ h₂)

/-- Existence of an optimal PA $\alpha^* \in [a, b] \subset (0, 1)$ minimizing $S_2$
(`\label{validation_optimal_PA}`). -/
theorem exists_isMinOn_exactSOP2_Icc {a b ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    ∃ αStar ∈ Icc a b,
      IsMinOn (fun α ↦ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂) (Icc a b) αStar :=
  exists_isMinOn_Icc_of_continuousOn_Ioo ha hab hb (continuousOn_exactSOP2_Ioo hρ hγ hζ hR h₁ h₂)

/-- Existence of an interior optimal PA $\alpha^* \in (a, b)$ minimizing $S_1$. -/
theorem exists_isMinOn_exactSOP1_Ioo_of_lt_endpoints
    {a b z ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ} (ha : 0 < a) (hb : b < 1)
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth1)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hz : z ∈ Ioo a b)
    (hza : exactSOP1 z ρ_t γ_th ζ Rth1 lam₁ lam₂ < exactSOP1 a ρ_t γ_th ζ Rth1 lam₁ lam₂)
    (hzb : exactSOP1 z ρ_t γ_th ζ Rth1 lam₁ lam₂ < exactSOP1 b ρ_t γ_th ζ Rth1 lam₁ lam₂) :
    ∃ αStar ∈ Ioo a b,
      IsMinOn (fun α ↦ exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂) (Icc a b) αStar :=
  exists_isMinOn_Ioo_of_continuousOn_Ioo ha hb (continuousOn_exactSOP1_Ioo hρ hγ hζ hR h₁ h₂)
    hz hza hzb

/-- Existence of an interior optimal PA $\alpha^* \in (a, b)$ minimizing $S_2$. -/
theorem exists_isMinOn_exactSOP2_Ioo_of_lt_endpoints
    {a b z ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ} (ha : 0 < a) (hb : b < 1)
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth2)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hz : z ∈ Ioo a b)
    (hza : exactSOP2 z ρ_t γ_th ζ Rth2 lam₁ lam₂ < exactSOP2 a ρ_t γ_th ζ Rth2 lam₁ lam₂)
    (hzb : exactSOP2 z ρ_t γ_th ζ Rth2 lam₁ lam₂ < exactSOP2 b ρ_t γ_th ζ Rth2 lam₁ lam₂) :
    ∃ αStar ∈ Ioo a b,
      IsMinOn (fun α ↦ exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂) (Icc a b) αStar :=
  exists_isMinOn_Ioo_of_continuousOn_Ioo ha hb (continuousOn_exactSOP2_Ioo hρ hγ hζ hR h₁ h₂)
    hz hza hzb

end ContinuityAndOptimalPA

section BoundsAndBenchmark

private lemma exactSOP1_pos_and_lt_one {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ)
    (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    0 < exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ < 1 := by
  have hPi : 1 ≤ (2 : ℝ) ^ Rth1 := Real.one_le_rpow (by norm_num) hR
  have : IsProbabilityMeasure (expMeasure lam₂⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr h₂)
  rw [exactSOP1_eq_integral_posOutageIntegrand hα₀ hα₁ hρ hγ hζ hR h₁ h₂]
  let g : ℝ → ℝ := fun t ↦
    max (quadW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1) t) (perfectW1 α ρ_t ((2 : ℝ) ^ Rth1) t)
  have hgm : Measurable g := measurable_max_quadW1_perfectW1 α ρ_t γ_th ζ ((2 : ℝ) ^ Rth1)
  have hg_nn : ∀ y, 0 < y → 0 ≤ g y := fun y hy ↦
    (perfectW1_nonneg hα₀ hα₁.le hρ hPi hy.le).trans (le_max_right _ _)
  have hint := integrable_posOutageIntegrand h₁ h₂ hgm hg_nn
  refine ⟨?_, ?_⟩
  · have hzero : ∫ y, posOutageIntegrand lam₁ (fun _ ↦ (0 : ℝ)) y ∂expMeasure lam₂⁻¹ = 0 := by
      have hz : ∀ y, posOutageIntegrand lam₁ (fun _ ↦ (0 : ℝ)) y = 0 := fun y ↦ by
        simp [posOutageIntegrand_def]
      simp [hz]
    rw [← hzero]
    refine integral_posOutageIntegrand_strictMono_of_lt h₁ h₁ h₂ measurable_const hgm
      (fun _ _ ↦ le_rfl) hg_nn fun y hy ↦ ?_
    rw [zero_div]
    exact div_pos ((perfectW1_pos hα₀ hα₁.le hρ hPi hy).trans_le (le_max_right _ _)) h₁
  · have h1 : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂expMeasure lam₂⁻¹ := by simp
    rw [← sub_pos, h1, ← integral_sub (integrable_const 1) hint]
    refine integral_pos_of_nonneg_of_Ioi_subset_support h₂ ((integrable_const 1).sub hint)
      (fun y ↦ sub_nonneg.mpr (posOutageIntegrand_le_one y)) fun y hy ↦ ?_
    simp [posOutageIntegrand_def, hy, Real.exp_pos]

/-- Strict positivity $S_1 > 0$ under nondegenerate system parameters. -/
theorem exactSOP1_pos {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂) : 0 < exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ :=
  (exactSOP1_pos_and_lt_one hα₀ hα₁ hρ hγ hζ hR h₁ h₂).1

/-- Strict upper bound $S_1 < 1$ under nondegenerate system parameters. -/
theorem exactSOP1_lt_one {α ρ_t γ_th ζ Rth1 lam₁ lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth1) (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂) : exactSOP1 α ρ_t γ_th ζ Rth1 lam₁ lam₂ < 1 :=
  (exactSOP1_pos_and_lt_one hα₀ hα₁ hρ hγ hζ hR h₁ h₂).2

/-- Strict positivity $S_2 > 0$ under nondegenerate system parameters. -/
theorem exactSOP2_pos {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂) : 0 < exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ := by
  rw [exactSOP2_eq_exactSOP1 h₁ h₂]
  exact exactSOP1_pos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁

/-- Strict upper bound $S_2 < 1$ under nondegenerate system parameters. -/
theorem exactSOP2_lt_one {α ρ_t γ_th ζ Rth2 lam₁ lam₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ : 0 < ρ_t) (hγ : 0 < γ_th) (hζ : 0 ≤ ζ) (hR : 0 ≤ Rth2) (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂) : exactSOP2 α ρ_t γ_th ζ Rth2 lam₁ lam₂ < 1 := by
  rw [exactSOP2_eq_exactSOP1 h₁ h₂]
  exact exactSOP1_lt_one (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀) hρ hγ hζ hR h₂ h₁

/-- Non-vacuity check on the `\label{section7}` numerical benchmark parameters
($d_1 = 50$, $d_2 = 100$, $L_c = 1$, $e = 3$, $\zeta = 10^{-10}$, $\gamma_{\mathrm{th}} = 1$,
$\rho_t = 10^7$, $R_{s1}^{\mathrm{th}} = R_{s2}^{\mathrm{th}} = 0.1$) for both
$\alpha = 0.33$ (`\label{validation_sim_ana}`, `\label{validation_ana_asy}`) and
$\alpha = 0.5$, verifying $0 < \lambda_2 < \lambda_1$ and $0 < S_1, S_2 < 1$. -/
theorem section5_benchmark_nonvacuous :
    let d₁ : ℝ := 50
    let d₂ : ℝ := 100
    let Lc : ℝ := 1
    let e : ℝ := 3
    let ζ : ℝ := (10 : ℝ)⁻¹ ^ 10
    let γ_th : ℝ := 1
    let ρ_t : ℝ := (10 : ℝ) ^ 7
    let Rth1 : ℝ := 1 / 10
    let Rth2 : ℝ := 1 / 10
    let lam₁ := pathLossMean Lc e d₁
    let lam₂ := pathLossMean Lc e d₂
    0 < lam₂ ∧ lam₂ < lam₁ ∧
      0 < exactSOP1 (33 / 100) ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      exactSOP1 (33 / 100) ρ_t γ_th ζ Rth1 lam₁ lam₂ < 1 ∧
      0 < exactSOP2 (33 / 100) ρ_t γ_th ζ Rth2 lam₁ lam₂ ∧
      exactSOP2 (33 / 100) ρ_t γ_th ζ Rth2 lam₁ lam₂ < 1 ∧
      0 < exactSOP1 (1 / 2) ρ_t γ_th ζ Rth1 lam₁ lam₂ ∧
      exactSOP1 (1 / 2) ρ_t γ_th ζ Rth1 lam₁ lam₂ < 1 ∧
      0 < exactSOP2 (1 / 2) ρ_t γ_th ζ Rth2 lam₁ lam₂ ∧
      exactSOP2 (1 / 2) ρ_t γ_th ζ Rth2 lam₁ lam₂ < 1 := by
  intro d₁ d₂ Lc e ζ γ_th ρ_t Rth1 Rth2 lam₁ lam₂
  have h₁ : 0 < lam₁ := pathLossMean_pos (by norm_num) (by norm_num)
  have h₂ : 0 < lam₂ := pathLossMean_pos (by norm_num) (by norm_num)
  have hρ : 0 < ρ_t := by positivity
  have hγ : 0 < γ_th := by norm_num
  have hζ : 0 ≤ ζ := by positivity
  have hR₁ : 0 ≤ Rth1 := by norm_num
  have hR₂ : 0 ≤ Rth2 := by norm_num
  refine ⟨h₂,
    pathLossMean_strictAnti_dist (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    exactSOP1_pos (by norm_num) (by norm_num) hρ hγ hζ hR₁ h₁ h₂,
    exactSOP1_lt_one (by norm_num) (by norm_num) hρ hγ hζ hR₁ h₁ h₂,
    exactSOP2_pos (by norm_num) (by norm_num) hρ hγ hζ hR₂ h₁ h₂,
    exactSOP2_lt_one (by norm_num) (by norm_num) hρ hγ hζ hR₂ h₁ h₂,
    exactSOP1_pos (by norm_num) (by norm_num) hρ hγ hζ hR₁ h₁ h₂,
    exactSOP1_lt_one (by norm_num) (by norm_num) hρ hγ hζ hR₁ h₁ h₂,
    exactSOP2_pos (by norm_num) (by norm_num) hρ hγ hζ hR₂ h₁ h₂,
    exactSOP2_lt_one (by norm_num) (by norm_num) hρ hγ hζ hR₂ h₁ h₂⟩

end BoundsAndBenchmark

end Papers.arxiv_2308_08804

end
