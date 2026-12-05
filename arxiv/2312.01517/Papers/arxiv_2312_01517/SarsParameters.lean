module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Vasilis Tsilidis, "A novel comparison framework for epidemiological strategies applied to
   age-based restrictions versus horizontal lockdowns", arXiv:2312.01517,
   https://arxiv.org/abs/2312.01517. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01517.Strategy
public import Papers.arxiv_2312_01517.SveairModel
public import Papers.arxiv_2312_01517.SveairAnalysis

import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# SARS-CoV-2 Epidemiological Parameters and Reference Epidemic

Formalization of the SARS-CoV-2 parameter values, Appendix B derivations, piecewise age-dependent
incubation and latent rates, and the intended-domain reference epidemic (both untruncated and
lifespan-truncated) from Bitsouni, Gialelis, and Tsilidis (`arXiv:2312.01517`) under standard Lean
axioms.

## Main declarations

* Scalar parameters (`sarsN₀`, `sarsN₀_def`, `sarsN₀_pos`, `sarsMu`, `sarsVaccRate`,
  `sarsVaccEff`, `sarsImmunityRate`, `sarsAsympRecovProp`, `sarsGammaA`, `sarsGammaI`,
  `sarsProbEtoA`, `sarsProbEtoI`), transmission rates (`sarsTransmissionA`, `sarsTransmissionI`),
  and Appendix B identities (`sarsMu_approx_world_birth_rate`, `sarsVaccRate_eq_usa_delta`,
  `sarsTransmissionI_eq_mul_sarsTransmissionA`).
* Piecewise rates `sarsChi`, `sarsK`, `sarsK_eq_chi_div_one_sub_chi`,
  `one_div_sarsK_eq_one_div_sarsChi_sub_one`, bounds, measurability, and hazard integrability.
* Reference epidemic family `sarsSveairEpidemic` and truncated reference `sarsCutoffEpidemic` on
  `[0, 90 * 360)`, with admissibility, support/positivity, integrability, and `sveairR0 > 0`.

## Source correspondence

* Table 1 and Appendix B (`\label{sec:paramestim}`, `IDM_BGT_Age_based_restrictions.tex` lines
  712–733, 1335–1410): scalar parameters, `\eqref{eq:valuek}`, `\eqref{eq:valuechi}`, Fig. 4.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2312_01517

/-! ### 1. Exact Scalar Parameters and Appendix B Identifications -/

/-- Total population size `N₀ = 80 · 10⁶` individuals. -/
def sarsN₀ : ℝ := 80 * 10 ^ 6
/-- Definitional characterization of `sarsN₀`. -/
theorem sarsN₀_def : sarsN₀ = 80 * 10 ^ 6 := by rfl
/-- Positivity of `sarsN₀`. -/
theorem sarsN₀_pos : 0 < sarsN₀ := by rw [sarsN₀_def]; norm_num

/-- Natural birth and death rate `μ = 4.38356 · 10⁻⁵` per day. -/
def sarsMu : ℝ := 438356 / 10 ^ 10
/-- Definitional characterization of `sarsMu`. -/
theorem sarsMu_def : sarsMu = 438356 / 10 ^ 10 := by rfl
/-- Positivity of `sarsMu`. -/
theorem sarsMu_pos : 0 < sarsMu := by rw [sarsMu_def]; norm_num
/-- Numerical approximation identifying `sarsMu` with `16 · 10⁻³ / 365` per day to within `10⁻⁹`. -/
theorem sarsMu_approx_world_birth_rate :
    |16 * (10 : ℝ) ^ (-3 : ℤ) / 365 - sarsMu| < (10 : ℝ) ^ (-9 : ℤ) := by
  rw [sarsMu_def]; norm_num

/-- Vaccination rate `p = 10⁻³` per day. -/
def sarsVaccRate : ℝ := 1 / 1000
/-- Definitional characterization of `sarsVaccRate`. -/
theorem sarsVaccRate_def : sarsVaccRate = 1 / 1000 := by rfl
/-- Positivity of `sarsVaccRate`. -/
theorem sarsVaccRate_pos : 0 < sarsVaccRate := by rw [sarsVaccRate_def]; norm_num
/-- Exact identification of `sarsVaccRate` with the 90-day increase from 45% to 54%. -/
theorem sarsVaccRate_eq_usa_delta : sarsVaccRate = (54 / 100 - 45 / 100) / 90 := by
  rw [sarsVaccRate_def]; norm_num

/-- Vaccine effectiveness `ε = 0.7`. -/
def sarsVaccEff : ℝ := 7 / 10
/-- Definitional characterization of `sarsVaccEff`. -/
theorem sarsVaccEff_def : sarsVaccEff = 7 / 10 := by rfl
/-- Nonnegativity of `sarsVaccEff`. -/
theorem sarsVaccEff_nonneg : 0 ≤ sarsVaccEff := by rw [sarsVaccEff_def]; norm_num
/-- Unit upper bound on `sarsVaccEff`. -/
theorem sarsVaccEff_le_one : sarsVaccEff ≤ 1 := by rw [sarsVaccEff_def]; norm_num

/-- Vaccine-induced immunity rate `ζ = 1 / 14` per day. -/
def sarsImmunityRate : ℝ := 1 / 14
/-- Definitional characterization of `sarsImmunityRate`. -/
theorem sarsImmunityRate_def : sarsImmunityRate = 1 / 14 := by rfl
/-- Positivity of `sarsImmunityRate`. -/
theorem sarsImmunityRate_pos : 0 < sarsImmunityRate := by rw [sarsImmunityRate_def]; norm_num

/-- Proportion `ξ = 0.5` of asymptomatic infectious individuals recovering without symptoms. -/
def sarsAsympRecovProp : ℝ := 1 / 2
/-- Definitional characterization of `sarsAsympRecovProp`. -/
theorem sarsAsympRecovProp_def : sarsAsympRecovProp = 1 / 2 := by rfl
/-- Nonnegativity of `sarsAsympRecovProp`. -/
theorem sarsAsympRecovProp_nonneg : 0 ≤ sarsAsympRecovProp := by
  rw [sarsAsympRecovProp_def]; norm_num
/-- Unit upper bound on `sarsAsympRecovProp`. -/
theorem sarsAsympRecovProp_le_one : sarsAsympRecovProp ≤ 1 := by
  rw [sarsAsympRecovProp_def]; norm_num

/-- Recovery rate `γ_A = 1 / 8` per day for asymptomatic infectious individuals. -/
def sarsGammaA : ℝ := 1 / 8
/-- Definitional characterization of `sarsGammaA`. -/
theorem sarsGammaA_def : sarsGammaA = 1 / 8 := by rfl
/-- Positivity of `sarsGammaA`. -/
theorem sarsGammaA_pos : 0 < sarsGammaA := by rw [sarsGammaA_def]; norm_num

/-- Recovery rate `γ_I = 1 / 14` per day for symptomatic infectious individuals. -/
def sarsGammaI : ℝ := 1 / 14
/-- Definitional characterization of `sarsGammaI`. -/
theorem sarsGammaI_def : sarsGammaI = 1 / 14 := by rfl
/-- Positivity of `sarsGammaI`. -/
theorem sarsGammaI_pos : 0 < sarsGammaI := by rw [sarsGammaI_def]; norm_num

/-- Effective transmission probability `ϖ_{E → A} = 1 / 8` per asymptomatic contact. -/
def sarsProbEtoA : ℝ := 1 / 8
/-- Definitional characterization of `sarsProbEtoA`. -/
theorem sarsProbEtoA_def : sarsProbEtoA = 1 / 8 := by rfl
/-- Positivity of `sarsProbEtoA`. -/
theorem sarsProbEtoA_pos : 0 < sarsProbEtoA := by rw [sarsProbEtoA_def]; norm_num

/-- Effective transmission probability `ϖ_{E → I} = 1 / 3` per symptomatic contact. -/
def sarsProbEtoI : ℝ := 1 / 3
/-- Definitional characterization of `sarsProbEtoI`. -/
theorem sarsProbEtoI_def : sarsProbEtoI = 1 / 3 := by rfl
/-- Positivity of `sarsProbEtoI`. -/
theorem sarsProbEtoI_pos : 0 < sarsProbEtoI := by rw [sarsProbEtoI_def]; norm_num

/-- Asymptomatic transmission rate `β_A(θ) = c(θ) · ϖ_{E → A} / N₀`. -/
def sarsTransmissionA (c : ℝ → ℝ) (θ : ℝ) : ℝ := transmissionRate (c θ) sarsProbEtoA sarsN₀
/-- Definitional characterization of `sarsTransmissionA`. -/
theorem sarsTransmissionA_def (c : ℝ → ℝ) (θ : ℝ) :
    sarsTransmissionA c θ = transmissionRate (c θ) sarsProbEtoA sarsN₀ := by rfl
/-- Nonnegativity of `sarsTransmissionA` when `c θ ≥ 0`. -/
theorem sarsTransmissionA_nonneg {c : ℝ → ℝ} {θ : ℝ} (hc : 0 ≤ c θ) :
    0 ≤ sarsTransmissionA c θ := by
  rw [sarsTransmissionA_def]; exact transmissionRate_nonneg hc sarsProbEtoA_pos.le sarsN₀_pos.le
/-- Positivity of `sarsTransmissionA` when `c θ > 0`. -/
theorem sarsTransmissionA_pos {c : ℝ → ℝ} {θ : ℝ} (hc : 0 < c θ) : 0 < sarsTransmissionA c θ := by
  rw [sarsTransmissionA_def, transmissionRate_def]
  exact div_pos (mul_pos hc sarsProbEtoA_pos) sarsN₀_pos

/-- Symptomatic transmission rate `β_I(θ) = c(θ) · ϖ_{E → I} / N₀`. -/
def sarsTransmissionI (c : ℝ → ℝ) (θ : ℝ) : ℝ := transmissionRate (c θ) sarsProbEtoI sarsN₀
/-- Definitional characterization of `sarsTransmissionI`. -/
theorem sarsTransmissionI_def (c : ℝ → ℝ) (θ : ℝ) :
    sarsTransmissionI c θ = transmissionRate (c θ) sarsProbEtoI sarsN₀ := by rfl
/-- Constant proportionality `β_I = (8 / 3) · β_A`. -/
theorem sarsTransmissionI_eq_mul_sarsTransmissionA (c : ℝ → ℝ) (θ : ℝ) :
    sarsTransmissionI c θ = (8 / 3) * sarsTransmissionA c θ := by
  rw [sarsTransmissionI_def, sarsTransmissionA_def, transmissionRate_def, transmissionRate_def,
    sarsProbEtoI_def, sarsProbEtoA_def]; ring
/-- Nonnegativity of `sarsTransmissionI` when `c θ ≥ 0`. -/
theorem sarsTransmissionI_nonneg {c : ℝ → ℝ} {θ : ℝ} (hc : 0 ≤ c θ) :
    0 ≤ sarsTransmissionI c θ := by
  rw [sarsTransmissionI_def]; exact transmissionRate_nonneg hc sarsProbEtoI_pos.le sarsN₀_pos.le
/-- Positivity of `sarsTransmissionI` when `c θ > 0`. -/
theorem sarsTransmissionI_pos {c : ℝ → ℝ} {θ : ℝ} (hc : 0 < c θ) : 0 < sarsTransmissionI c θ := by
  rw [sarsTransmissionI_def, transmissionRate_def]
  exact div_pos (mul_pos hc sarsProbEtoI_pos) sarsN₀_pos

/-! ### 2. Piecewise Age-Dependent Incubation Rate `χ` and Latent Rate `k` -/

/-- Piecewise age-dependent incubation rate `χ(θ)` (per day, breakpoints at `30..70` years of
`360` days). -/
def sarsChi (θ : ℝ) : ℝ :=
  if θ < 30 * 360 then 1 / 5 else if θ < 40 * 360 then 1 / (58 / 10)
  else if θ < 50 * 360 then 1 / (58 / 10) else if θ < 60 * 360 then 1 / (65 / 10)
  else if θ < 70 * 360 then 1 / (41 / 10) else 1 / 7
/-- Definitional characterization of `sarsChi`. -/
theorem sarsChi_def (θ : ℝ) :
    sarsChi θ = if θ < 30 * 360 then 1 / 5 else if θ < 40 * 360 then 1 / (58 / 10)
      else if θ < 50 * 360 then 1 / (58 / 10) else if θ < 60 * 360 then 1 / (65 / 10)
      else if θ < 70 * 360 then 1 / (41 / 10) else 1 / 7 := by rfl
/-- Value of `sarsChi` on `(-∞, 30 · 360)`. -/
theorem sarsChi_lt_30 {θ : ℝ} (h : θ < 30 * 360) : sarsChi θ = 1 / 5 := by
  rw [sarsChi_def]; simp [h]
/-- Value of `sarsChi` on `[30 · 360, 40 · 360)`. -/
theorem sarsChi_Ico_30_40 {θ : ℝ} (h₁ : 30 * 360 ≤ θ) (h₂ : θ < 40 * 360) :
    sarsChi θ = 5 / 29 := by rw [sarsChi_def]; split_ifs <;> linarith
/-- Value of `sarsChi` on `[40 · 360, 50 · 360)`. -/
theorem sarsChi_Ico_40_50 {θ : ℝ} (h₁ : 40 * 360 ≤ θ) (h₂ : θ < 50 * 360) :
    sarsChi θ = 5 / 29 := by rw [sarsChi_def]; split_ifs <;> linarith
/-- Value of `sarsChi` on `[50 · 360, 60 · 360)`. -/
theorem sarsChi_Ico_50_60 {θ : ℝ} (h₁ : 50 * 360 ≤ θ) (h₂ : θ < 60 * 360) :
    sarsChi θ = 2 / 13 := by rw [sarsChi_def]; split_ifs <;> linarith
/-- Value of `sarsChi` on `[60 · 360, 70 · 360)`. -/
theorem sarsChi_Ico_60_70 {θ : ℝ} (h₁ : 60 * 360 ≤ θ) (h₂ : θ < 70 * 360) :
    sarsChi θ = 10 / 41 := by rw [sarsChi_def]; split_ifs <;> linarith
/-- Value of `sarsChi` on `[70 · 360, ∞)`. -/
theorem sarsChi_ge_70 {θ : ℝ} (h : 70 * 360 ≤ θ) : sarsChi θ = 1 / 7 := by
  rw [sarsChi_def]; split_ifs <;> linarith

/-- Piecewise age-dependent latent rate `k(θ)` (per day), with 1-day period difference from `χ`. -/
def sarsK (θ : ℝ) : ℝ :=
  if θ < 30 * 360 then 1 / 4 else if θ < 40 * 360 then 1 / (48 / 10)
  else if θ < 50 * 360 then 1 / (48 / 10) else if θ < 60 * 360 then 1 / (55 / 10)
  else if θ < 70 * 360 then 1 / (31 / 10) else 1 / 6
/-- Definitional characterization of `sarsK`. -/
theorem sarsK_def (θ : ℝ) :
    sarsK θ = if θ < 30 * 360 then 1 / 4 else if θ < 40 * 360 then 1 / (48 / 10)
      else if θ < 50 * 360 then 1 / (48 / 10) else if θ < 60 * 360 then 1 / (55 / 10)
      else if θ < 70 * 360 then 1 / (31 / 10) else 1 / 6 := by rfl
/-- Value of `sarsK` on `(-∞, 30 · 360)`. -/
theorem sarsK_lt_30 {θ : ℝ} (h : θ < 30 * 360) : sarsK θ = 1 / 4 := by rw [sarsK_def]; simp [h]
/-- Value of `sarsK` on `[30 · 360, 40 · 360)`. -/
theorem sarsK_Ico_30_40 {θ : ℝ} (h₁ : 30 * 360 ≤ θ) (h₂ : θ < 40 * 360) :
    sarsK θ = 5 / 24 := by rw [sarsK_def]; split_ifs <;> linarith
/-- Value of `sarsK` on `[40 · 360, 50 · 360)`. -/
theorem sarsK_Ico_40_50 {θ : ℝ} (h₁ : 40 * 360 ≤ θ) (h₂ : θ < 50 * 360) :
    sarsK θ = 5 / 24 := by rw [sarsK_def]; split_ifs <;> linarith
/-- Value of `sarsK` on `[50 · 360, 60 · 360)`. -/
theorem sarsK_Ico_50_60 {θ : ℝ} (h₁ : 50 * 360 ≤ θ) (h₂ : θ < 60 * 360) :
    sarsK θ = 2 / 11 := by rw [sarsK_def]; split_ifs <;> linarith
/-- Value of `sarsK` on `[60 · 360, 70 · 360)`. -/
theorem sarsK_Ico_60_70 {θ : ℝ} (h₁ : 60 * 360 ≤ θ) (h₂ : θ < 70 * 360) :
    sarsK θ = 10 / 31 := by rw [sarsK_def]; split_ifs <;> linarith
/-- Value of `sarsK` on `[70 · 360, ∞)`. -/
theorem sarsK_ge_70 {θ : ℝ} (h : 70 * 360 ≤ θ) : sarsK θ = 1 / 6 := by
  rw [sarsK_def]; split_ifs <;> linarith

/-- Exact algebraic relation `k(θ) = χ(θ) / (1 - χ(θ))` for all ages `θ`. -/
theorem sarsK_eq_chi_div_one_sub_chi (θ : ℝ) : sarsK θ = sarsChi θ / (1 - sarsChi θ) := by
  rw [sarsK_def, sarsChi_def]; split_ifs <;> norm_num
/-- Uniform lower bound `1 / 7 ≤ sarsChi θ`. -/
theorem sarsChi_ge (θ : ℝ) : 1 / 7 ≤ sarsChi θ := by rw [sarsChi_def]; split_ifs <;> norm_num
/-- Uniform upper bound `sarsChi θ ≤ 10 / 41`. -/
theorem sarsChi_le (θ : ℝ) : sarsChi θ ≤ 10 / 41 := by rw [sarsChi_def]; split_ifs <;> norm_num
/-- Strict positivity of `sarsChi` everywhere. -/
theorem sarsChi_pos (θ : ℝ) : 0 < sarsChi θ := by linarith [sarsChi_ge θ]
/-- Strict unit upper bound `sarsChi θ < 1` everywhere. -/
theorem sarsChi_lt_one (θ : ℝ) : sarsChi θ < 1 := by linarith [sarsChi_le θ]
/-- One-day difference between the incubation period `1 / χ(θ)` and latent period `1 / k(θ)`. -/
theorem one_div_sarsK_eq_one_div_sarsChi_sub_one (θ : ℝ) :
    1 / sarsK θ = 1 / sarsChi θ - 1 := by
  rw [sarsK_eq_chi_div_one_sub_chi]
  have h0 : sarsChi θ ≠ 0 := (sarsChi_pos θ).ne'
  have h1 : 1 - sarsChi θ ≠ 0 := sub_ne_zero.mpr (sarsChi_lt_one θ).ne.symm
  field_simp
/-- Uniform lower bound `1 / 6 ≤ sarsK θ`. -/
theorem sarsK_ge (θ : ℝ) : 1 / 6 ≤ sarsK θ := by rw [sarsK_def]; split_ifs <;> norm_num
/-- Uniform upper bound `sarsK θ ≤ 10 / 31`. -/
theorem sarsK_le (θ : ℝ) : sarsK θ ≤ 10 / 31 := by rw [sarsK_def]; split_ifs <;> norm_num
/-- Strict positivity of `sarsK` everywhere. -/
theorem sarsK_pos (θ : ℝ) : 0 < sarsK θ := by linarith [sarsK_ge θ]

/-- Measurability of `sarsChi`. -/
theorem measurable_sarsChi : Measurable sarsChi := by
  rw [show sarsChi = fun θ ↦ if θ < 30 * 360 then 1 / 5 else if θ < 40 * 360 then 1 / (58 / 10)
      else if θ < 50 * 360 then 1 / (58 / 10) else if θ < 60 * 360 then 1 / (65 / 10)
      else if θ < 70 * 360 then 1 / (41 / 10) else 1 / 7 from funext sarsChi_def]
  repeat' refine Measurable.ite measurableSet_Iio measurable_const ?_
  exact measurable_const

/-- Measurability of `sarsK`. -/
theorem measurable_sarsK : Measurable sarsK := by
  rw [show sarsK = fun θ ↦ sarsChi θ / (1 - sarsChi θ) from funext sarsK_eq_chi_div_one_sub_chi]
  exact measurable_sarsChi.div (measurable_const.sub measurable_sarsChi)

private theorem intervalIntegrable_of_bd {f : ℝ → ℝ} (hm : Measurable f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (hC x).trans (le_abs_self C))

/-- Interval-integrability of `sarsChi` on every compact interval. -/
theorem intervalIntegrable_sarsChi (a b : ℝ) : IntervalIntegrable sarsChi volume a b :=
  intervalIntegrable_of_bd measurable_sarsChi (10 / 41)
    (fun θ ↦ by rw [Real.norm_eq_abs, abs_of_pos (sarsChi_pos θ)]; exact sarsChi_le θ) a b
/-- Interval-integrability of `sarsK` on every compact interval. -/
theorem intervalIntegrable_sarsK (a b : ℝ) : IntervalIntegrable sarsK volume a b :=
  intervalIntegrable_of_bd measurable_sarsK (10 / 31)
    (fun θ ↦ by rw [Real.norm_eq_abs, abs_of_pos (sarsK_pos θ)]; exact sarsK_le θ) a b
/-- Interval-integrability of the SARS-CoV-2 exposed exit hazard `k + μ` on `[0, T]`. -/
theorem intervalIntegrable_sarsE_hazard (T : ℝ) :
    IntervalIntegrable (fun τ ↦ sarsK τ + sarsMu) volume 0 T :=
  (intervalIntegrable_sarsK 0 T).add intervalIntegrable_const
/-- Interval-integrability of the SARS-CoV-2 asymptomatic exit hazard on `[0, T]`. -/
theorem intervalIntegrable_sarsA_hazard (T : ℝ) :
    IntervalIntegrable
      (fun τ ↦ sarsGammaA * sarsAsympRecovProp + sarsChi τ * (1 - sarsAsympRecovProp) + sarsMu)
      volume 0 T :=
  (intervalIntegrable_const.add ((intervalIntegrable_sarsChi 0 T).mul_const _)).add
    intervalIntegrable_const
/-- Interval-integrability of the SARS-CoV-2 symptomatic exit hazard `γ_I + μ` on `[0, T]`. -/
theorem intervalIntegrable_sarsI_hazard (T : ℝ) :
    IntervalIntegrable (fun _ ↦ sarsGammaI + sarsMu) volume 0 T := intervalIntegrable_const

/-! ### 3. SARS-CoV-2 SVEAIR Epidemic Family and Cutoff Reference Witness -/

/-- Parameterized SARS-CoV-2 SVEAIR epidemic with contact density `c` and asymptomatic proportion
`q`. -/
def sarsSveairEpidemic (c q : ℝ → ℝ) : SveairEpidemic :=
  SveairEpidemic.ofScalarRates sarsN₀ sarsMu sarsVaccRate sarsVaccEff sarsImmunityRate
    sarsAsympRecovProp sarsGammaA sarsGammaI sarsK q sarsChi
    (sarsTransmissionA c) (sarsTransmissionI c)
/-- Definitional characterization of `sarsSveairEpidemic`. -/
theorem sarsSveairEpidemic_def (c q : ℝ → ℝ) :
    sarsSveairEpidemic c q = SveairEpidemic.ofScalarRates sarsN₀ sarsMu sarsVaccRate sarsVaccEff
      sarsImmunityRate sarsAsympRecovProp sarsGammaA sarsGammaI sarsK q sarsChi
      (sarsTransmissionA c) (sarsTransmissionI c) := by rfl
/-- Total population `N₀` of `sarsSveairEpidemic`. -/
@[simp] theorem sarsSveairEpidemic_N₀ (c q : ℝ → ℝ) :
    (sarsSveairEpidemic c q).N₀ = sarsN₀ := by rw [sarsSveairEpidemic_def]; simp
/-- Natural birth/death rate `μ` of `sarsSveairEpidemic`. -/
@[simp] theorem sarsSveairEpidemic_μ (c q : ℝ → ℝ) :
    (sarsSveairEpidemic c q).μ = sarsMu := by rw [sarsSveairEpidemic_def]; simp
/-- Vaccination rate `p` of `sarsSveairEpidemic`. -/
@[simp] theorem sarsSveairEpidemic_p (c q : ℝ → ℝ) :
    (sarsSveairEpidemic c q).p = sarsVaccRate := by rw [sarsSveairEpidemic_def]; simp
/-- Vaccine effectiveness `ε` of `sarsSveairEpidemic`. -/
@[simp] theorem sarsSveairEpidemic_ε (c q : ℝ → ℝ) :
    (sarsSveairEpidemic c q).ε = sarsVaccEff := by rw [sarsSveairEpidemic_def]; simp
/-- Vaccine-induced immunity rate `ζ` of `sarsSveairEpidemic`. -/
@[simp] theorem sarsSveairEpidemic_ζ (c q : ℝ → ℝ) :
    (sarsSveairEpidemic c q).ζ = sarsImmunityRate := by rw [sarsSveairEpidemic_def]; simp
/-- Latent rate `k` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_k_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).k θ = sarsK θ := by rw [sarsSveairEpidemic_def]; simp
/-- Asymptomatic proportion `q` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_q_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).q θ = q θ := by rw [sarsSveairEpidemic_def]; simp
/-- Incubation rate `χ` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_χ_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).χ θ = sarsChi θ := by rw [sarsSveairEpidemic_def]; simp
/-- Asymptomatic transmission rate `β_A` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_βA_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).βA θ = sarsTransmissionA c θ := by rw [sarsSveairEpidemic_def]; simp
/-- Symptomatic transmission rate `β_I` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_βI_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).βI θ = sarsTransmissionI c θ := by rw [sarsSveairEpidemic_def]; simp
/-- Asymptomatic recovery rate `γ_A` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_γA_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).γA θ = sarsGammaA := by rw [sarsSveairEpidemic_def]; simp
/-- Symptomatic recovery rate `γ_I` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_γI_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).γI θ = sarsGammaI := by rw [sarsSveairEpidemic_def]; simp
/-- Asymptomatic symptom-free recovery proportion `ξ` of `sarsSveairEpidemic` at `θ`. -/
@[simp] theorem sarsSveairEpidemic_ξ_apply (c q : ℝ → ℝ) (θ : ℝ) :
    (sarsSveairEpidemic c q).ξ θ = sarsAsympRecovProp := by rw [sarsSveairEpidemic_def]; simp

/-- Epidemiological admissibility of `sarsSveairEpidemic c q`. -/
theorem isNonnegSveairEpidemic_sarsSveairEpidemic {c q : ℝ → ℝ}
    (hc : ∀ s, 0 ≤ c s) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) :
    IsNonnegSveairEpidemic (sarsSveairEpidemic c q) := by
  simp only [isNonnegSveairEpidemic_iff, sarsSveairEpidemic_N₀, sarsSveairEpidemic_μ,
    sarsSveairEpidemic_p, sarsSveairEpidemic_ε, sarsSveairEpidemic_ζ,
    sarsSveairEpidemic_k_apply, sarsSveairEpidemic_q_apply, sarsSveairEpidemic_χ_apply,
    sarsSveairEpidemic_ξ_apply, sarsSveairEpidemic_γA_apply, sarsSveairEpidemic_γI_apply,
    sarsSveairEpidemic_βA_apply, sarsSveairEpidemic_βI_apply]
  exact ⟨sarsN₀_pos.le, sarsMu_pos, sarsVaccRate_pos.le, sarsVaccEff_nonneg, sarsVaccEff_le_one,
    sarsImmunityRate_pos.le, fun s ↦ (sarsK_pos s).le, hq, fun s ↦ (sarsChi_pos s).le,
    fun _ ↦ ⟨sarsAsympRecovProp_nonneg, sarsAsympRecovProp_le_one⟩, fun _ ↦ sarsGammaA_pos.le,
    fun _ ↦ sarsGammaI_pos.le, fun s ↦ sarsTransmissionA_nonneg (hc s),
    fun s ↦ sarsTransmissionI_nonneg (hc s)⟩

/-- Positivity of the effective disease-free susceptible population for `sarsSveairEpidemic`. -/
theorem dfe_effectiveSusceptible_sars_pos (c q : ℝ → ℝ) :
    0 < dfeS (sarsSveairEpidemic c q) + (1 - sarsVaccEff) * dfeV (sarsSveairEpidemic c q) := by
  rw [← sarsSveairEpidemic_ε c q, dfe_effectiveSusceptible]
  simp only [sarsSveairEpidemic_N₀, sarsSveairEpidemic_μ, sarsSveairEpidemic_p,
    sarsSveairEpidemic_ε, sarsSveairEpidemic_ζ, sarsN₀_def, sarsMu_def, sarsVaccRate_def,
    sarsVaccEff_def, sarsImmunityRate_def]; norm_num

/-- Scaled maximum human lifespan `T_life = 90 · 360` days. -/
def sarsLifespanDays : ℝ := 90 * 360
/-- Definitional characterization of `sarsLifespanDays`. -/
theorem sarsLifespanDays_def : sarsLifespanDays = 90 * 360 := by rfl
/-- Positivity of `sarsLifespanDays`. -/
theorem sarsLifespanDays_pos : 0 < sarsLifespanDays := by rw [sarsLifespanDays_def]; norm_num

/-- Reference contact density equal to `10` daily contacts on `[0, 90 · 360)` and `0` outside. -/
def sarsReferenceContact (θ : ℝ) : ℝ := if θ ∈ Set.Ico 0 sarsLifespanDays then 10 else 0
/-- Definitional characterization of `sarsReferenceContact`. -/
theorem sarsReferenceContact_def (θ : ℝ) :
    sarsReferenceContact θ = if θ ∈ Set.Ico 0 sarsLifespanDays then 10 else 0 := by rfl
/-- Evaluation of `sarsReferenceContact` inside `[0, sarsLifespanDays)`. -/
@[simp] theorem sarsReferenceContact_of_mem {θ : ℝ} (hθ : θ ∈ Set.Ico 0 sarsLifespanDays) :
    sarsReferenceContact θ = 10 := by rw [sarsReferenceContact_def]; simp [hθ]
/-- Evaluation of `sarsReferenceContact` outside `[0, sarsLifespanDays)`. -/
@[simp] theorem sarsReferenceContact_of_not_mem {θ : ℝ} (hθ : θ ∉ Set.Ico 0 sarsLifespanDays) :
    sarsReferenceContact θ = 0 := by rw [sarsReferenceContact_def]; simp [hθ]
/-- Nonnegativity of `sarsReferenceContact`. -/
theorem sarsReferenceContact_nonneg (θ : ℝ) : 0 ≤ sarsReferenceContact θ := by
  rw [sarsReferenceContact_def]; split_ifs <;> norm_num
/-- Measurability of `sarsReferenceContact`. -/
theorem measurable_sarsReferenceContact : Measurable sarsReferenceContact :=
  (show sarsReferenceContact = fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then (10 : ℝ) else 0
    from funext sarsReferenceContact_def) ▸
    Measurable.ite measurableSet_Ico measurable_const measurable_const

/-- Reference asymptomatic progression proportion `1 / 3` on `[0, 90 · 360)` and `0` outside. -/
def sarsReferenceAsympProp (θ : ℝ) : ℝ := if θ ∈ Set.Ico 0 sarsLifespanDays then 1 / 3 else 0
/-- Definitional characterization of `sarsReferenceAsympProp`. -/
theorem sarsReferenceAsympProp_def (θ : ℝ) :
    sarsReferenceAsympProp θ = if θ ∈ Set.Ico 0 sarsLifespanDays then 1 / 3 else 0 := by rfl
/-- Evaluation of `sarsReferenceAsympProp` inside `[0, sarsLifespanDays)`. -/
@[simp] theorem sarsReferenceAsympProp_of_mem {θ : ℝ} (hθ : θ ∈ Set.Ico 0 sarsLifespanDays) :
    sarsReferenceAsympProp θ = 1 / 3 := by rw [sarsReferenceAsympProp_def]; simp [hθ]
/-- Evaluation of `sarsReferenceAsympProp` outside `[0, sarsLifespanDays)`. -/
@[simp] theorem sarsReferenceAsympProp_of_not_mem {θ : ℝ} (hθ : θ ∉ Set.Ico 0 sarsLifespanDays) :
    sarsReferenceAsympProp θ = 0 := by rw [sarsReferenceAsympProp_def]; simp [hθ]
/-- Unit-interval bounds for `sarsReferenceAsympProp`. -/
theorem sarsReferenceAsympProp_bounds (θ : ℝ) :
    0 ≤ sarsReferenceAsympProp θ ∧ sarsReferenceAsympProp θ ≤ 1 := by
  rw [sarsReferenceAsympProp_def]; split_ifs <;> constructor <;> norm_num
/-- Measurability of `sarsReferenceAsympProp`. -/
theorem measurable_sarsReferenceAsympProp : Measurable sarsReferenceAsympProp :=
  (show sarsReferenceAsympProp = fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then (1 / 3 : ℝ) else 0
    from funext sarsReferenceAsympProp_def) ▸
    Measurable.ite measurableSet_Ico measurable_const measurable_const

/-- Lifespan-truncated SARS-CoV-2 SVEAIR epidemic supported on `[0, sarsLifespanDays)`. -/
def sarsCutoffEpidemic : SveairEpidemic :=
  { N₀ := sarsN₀, μ := sarsMu, p := sarsVaccRate, ε := sarsVaccEff, ζ := sarsImmunityRate
    k := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsK θ else 0
    q := sarsReferenceAsympProp
    χ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsChi θ else 0
    βA := sarsTransmissionA sarsReferenceContact
    βI := sarsTransmissionI sarsReferenceContact
    γA := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaA else 0
    γI := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaI else 0
    ξ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsAsympRecovProp else 0 }
/-- Definitional characterization of `sarsCutoffEpidemic`. -/
theorem sarsCutoffEpidemic_def :
    sarsCutoffEpidemic =
      { N₀ := sarsN₀, μ := sarsMu, p := sarsVaccRate, ε := sarsVaccEff, ζ := sarsImmunityRate
        k := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsK θ else 0
        q := sarsReferenceAsympProp
        χ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsChi θ else 0
        βA := sarsTransmissionA sarsReferenceContact
        βI := sarsTransmissionI sarsReferenceContact
        γA := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaA else 0
        γI := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaI else 0
        ξ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsAsympRecovProp else 0 } := by rfl
/-- Total population `N₀` of `sarsCutoffEpidemic`. -/
@[simp] theorem sarsCutoffEpidemic_N₀ : sarsCutoffEpidemic.N₀ = sarsN₀ := by rfl
/-- Natural birth/death rate `μ` of `sarsCutoffEpidemic`. -/
@[simp] theorem sarsCutoffEpidemic_μ : sarsCutoffEpidemic.μ = sarsMu := by rfl
/-- Vaccination rate `p` of `sarsCutoffEpidemic`. -/
@[simp] theorem sarsCutoffEpidemic_p : sarsCutoffEpidemic.p = sarsVaccRate := by rfl
/-- Vaccine effectiveness `ε` of `sarsCutoffEpidemic`. -/
@[simp] theorem sarsCutoffEpidemic_ε : sarsCutoffEpidemic.ε = sarsVaccEff := by rfl
/-- Vaccine-induced immunity rate `ζ` of `sarsCutoffEpidemic`. -/
@[simp] theorem sarsCutoffEpidemic_ζ : sarsCutoffEpidemic.ζ = sarsImmunityRate := by rfl
/-- Latent rate `k` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_k_apply (θ : ℝ) :
    sarsCutoffEpidemic.k θ = if θ ∈ Set.Ico 0 sarsLifespanDays then sarsK θ else 0 := by
  rw [sarsCutoffEpidemic_def]
/-- Asymptomatic proportion `q` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_q_apply (θ : ℝ) :
    sarsCutoffEpidemic.q θ = sarsReferenceAsympProp θ := by rw [sarsCutoffEpidemic_def]
/-- Incubation rate `χ` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_χ_apply (θ : ℝ) :
    sarsCutoffEpidemic.χ θ = if θ ∈ Set.Ico 0 sarsLifespanDays then sarsChi θ else 0 := by
  rw [sarsCutoffEpidemic_def]
/-- Asymptomatic transmission rate `β_A` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_βA_apply (θ : ℝ) :
    sarsCutoffEpidemic.βA θ = sarsTransmissionA sarsReferenceContact θ := by
  rw [sarsCutoffEpidemic_def]
/-- Symptomatic transmission rate `β_I` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_βI_apply (θ : ℝ) :
    sarsCutoffEpidemic.βI θ = sarsTransmissionI sarsReferenceContact θ := by
  rw [sarsCutoffEpidemic_def]
/-- Asymptomatic recovery rate `γ_A` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_γA_apply (θ : ℝ) :
    sarsCutoffEpidemic.γA θ = if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaA else 0 := by
  rw [sarsCutoffEpidemic_def]
/-- Symptomatic recovery rate `γ_I` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_γI_apply (θ : ℝ) :
    sarsCutoffEpidemic.γI θ = if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaI else 0 := by
  rw [sarsCutoffEpidemic_def]
/-- Asymptomatic symptom-free recovery proportion `ξ` of `sarsCutoffEpidemic` at `θ`. -/
@[simp] theorem sarsCutoffEpidemic_ξ_apply (θ : ℝ) :
    sarsCutoffEpidemic.ξ θ = if θ ∈ Set.Ico 0 sarsLifespanDays then sarsAsympRecovProp else 0 := by
  rw [sarsCutoffEpidemic_def]

/-- Epidemiological admissibility of `sarsCutoffEpidemic`. -/
theorem isNonnegSveairEpidemic_sarsCutoffEpidemic : IsNonnegSveairEpidemic sarsCutoffEpidemic := by
  simp only [isNonnegSveairEpidemic_iff, sarsCutoffEpidemic_N₀, sarsCutoffEpidemic_μ,
    sarsCutoffEpidemic_p, sarsCutoffEpidemic_ε, sarsCutoffEpidemic_ζ, sarsCutoffEpidemic_k_apply,
    sarsCutoffEpidemic_q_apply, sarsCutoffEpidemic_χ_apply, sarsCutoffEpidemic_ξ_apply,
    sarsCutoffEpidemic_γA_apply, sarsCutoffEpidemic_γI_apply, sarsCutoffEpidemic_βA_apply,
    sarsCutoffEpidemic_βI_apply]
  refine ⟨sarsN₀_pos.le, sarsMu_pos, sarsVaccRate_pos.le, sarsVaccEff_nonneg, sarsVaccEff_le_one,
    sarsImmunityRate_pos.le, fun s ↦ ?_, sarsReferenceAsympProp_bounds, fun s ↦ ?_, fun s ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ sarsTransmissionA_nonneg (sarsReferenceContact_nonneg s),
    fun s ↦ sarsTransmissionI_nonneg (sarsReferenceContact_nonneg s)⟩
  · split_ifs; exacts [(sarsK_pos s).le, le_rfl]
  · split_ifs; exacts [(sarsChi_pos s).le, le_rfl]
  · split_ifs
    · exact ⟨sarsAsympRecovProp_nonneg, sarsAsympRecovProp_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · split_ifs; exacts [sarsGammaA_pos.le, le_rfl]
  · split_ifs; exacts [sarsGammaI_pos.le, le_rfl]

/-- Strict positivity of `(β_A, β_I, γ_I)` on `[0, sarsLifespanDays)` for `sarsCutoffEpidemic`. -/
theorem sarsCutoffEpidemic_rates_pos_on_lifespan {θ : ℝ} (hθ : θ ∈ Set.Ico 0 sarsLifespanDays) :
    0 < sarsCutoffEpidemic.βA θ ∧ 0 < sarsCutoffEpidemic.βI θ ∧
      0 < sarsCutoffEpidemic.γI θ := by
  have hc : 0 < sarsReferenceContact θ := by rw [sarsReferenceContact_of_mem hθ]; norm_num
  simp only [sarsCutoffEpidemic_βA_apply, sarsCutoffEpidemic_βI_apply, sarsCutoffEpidemic_γI_apply,
    hθ, ↓reduceIte]
  exact ⟨sarsTransmissionA_pos hc, sarsTransmissionI_pos hc, sarsGammaI_pos⟩

/-- Vanishing of all eight age-dependent fields of `sarsCutoffEpidemic` outside
`[0, sarsLifespanDays)`. -/
theorem sarsCutoffEpidemic_zero_outside_lifespan {θ : ℝ} (hθ : θ ∉ Set.Ico 0 sarsLifespanDays) :
    sarsCutoffEpidemic.k θ = 0 ∧ sarsCutoffEpidemic.q θ = 0 ∧
      sarsCutoffEpidemic.χ θ = 0 ∧ sarsCutoffEpidemic.βA θ = 0 ∧
      sarsCutoffEpidemic.βI θ = 0 ∧ sarsCutoffEpidemic.γA θ = 0 ∧
      sarsCutoffEpidemic.γI θ = 0 ∧ sarsCutoffEpidemic.ξ θ = 0 := by
  simp [hθ, sarsTransmissionA_def, sarsTransmissionI_def, transmissionRate_def]

private theorem measurable_sarsTrans_ref :
    Measurable (sarsTransmissionA sarsReferenceContact) ∧
      Measurable (sarsTransmissionI sarsReferenceContact) :=
  ⟨(show sarsTransmissionA sarsReferenceContact =
        fun θ ↦ sarsReferenceContact θ * sarsProbEtoA / sarsN₀ from
      funext fun θ ↦ by rw [sarsTransmissionA_def, transmissionRate_def]) ▸
      (measurable_sarsReferenceContact.mul measurable_const).div measurable_const,
    (show sarsTransmissionI sarsReferenceContact =
        fun θ ↦ sarsReferenceContact θ * sarsProbEtoI / sarsN₀ from
      funext fun θ ↦ by rw [sarsTransmissionI_def, transmissionRate_def]) ▸
      (measurable_sarsReferenceContact.mul measurable_const).div measurable_const⟩

private theorem measurable_sarsCutoff_k : Measurable sarsCutoffEpidemic.k :=
  (show sarsCutoffEpidemic.k = fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsK θ else 0
    from funext sarsCutoffEpidemic_k_apply) ▸
    Measurable.ite measurableSet_Ico measurable_sarsK measurable_const

/-- Interval-integrability of `sarsCutoffEpidemic`'s exposed exit hazard on `[0, T]`. -/
theorem intervalIntegrable_sarsCutoff_E_hazard (T : ℝ) :
    IntervalIntegrable (fun τ ↦ sarsCutoffEpidemic.k τ + sarsCutoffEpidemic.μ) volume 0 T := by
  have hm : Measurable fun τ ↦ sarsCutoffEpidemic.k τ + sarsCutoffEpidemic.μ :=
    measurable_sarsCutoff_k.add measurable_const
  refine intervalIntegrable_of_bd hm (10 / 31 + sarsMu) (fun τ ↦ ?_) 0 T
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
    (isNonnegSveairEpidemic_sarsCutoffEpidemic.k_nonneg τ)
    isNonnegSveairEpidemic_sarsCutoffEpidemic.μ_nonneg)]
  simp only [sarsCutoffEpidemic_k_apply, sarsCutoffEpidemic_μ]; split_ifs <;> linarith [sarsK_le τ]

/-- Interval-integrability of `sarsCutoffEpidemic`'s asymptomatic exit hazard on `[0, T]`. -/
theorem intervalIntegrable_sarsCutoff_A_hazard (T : ℝ) :
    IntervalIntegrable
      (fun τ ↦ sarsCutoffEpidemic.γA τ * sarsCutoffEpidemic.ξ τ +
        sarsCutoffEpidemic.χ τ * (1 - sarsCutoffEpidemic.ξ τ) + sarsCutoffEpidemic.μ)
      volume 0 T := by
  have hm : Measurable fun τ ↦ sarsCutoffEpidemic.γA τ * sarsCutoffEpidemic.ξ τ +
      sarsCutoffEpidemic.χ τ * (1 - sarsCutoffEpidemic.ξ τ) + sarsCutoffEpidemic.μ :=
    ((((show sarsCutoffEpidemic.γA =
          fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaA else 0
        from funext sarsCutoffEpidemic_γA_apply) ▸
        Measurable.ite measurableSet_Ico measurable_const measurable_const).mul
      ((show sarsCutoffEpidemic.ξ =
          fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsAsympRecovProp else 0
        from funext sarsCutoffEpidemic_ξ_apply) ▸
        Measurable.ite measurableSet_Ico measurable_const measurable_const)).add
      (((show sarsCutoffEpidemic.χ = fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsChi θ else 0
        from funext sarsCutoffEpidemic_χ_apply) ▸
        Measurable.ite measurableSet_Ico measurable_sarsChi measurable_const).mul
        (measurable_const.sub ((show sarsCutoffEpidemic.ξ =
          fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsAsympRecovProp else 0
          from funext sarsCutoffEpidemic_ξ_apply) ▸
          Measurable.ite measurableSet_Ico measurable_const measurable_const)))).add
      measurable_const
  refine intervalIntegrable_of_bd hm (sarsGammaA + 10 / 41 + sarsMu) (fun τ ↦ ?_) 0 T
  have hP := isNonnegSveairEpidemic_sarsCutoffEpidemic
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (add_nonneg (mul_nonneg (hP.γA_nonneg τ)
    (hP.ξ_nonneg τ)) (mul_nonneg (hP.χ_nonneg τ) (hP.one_sub_ξ_nonneg τ))) hP.μ_nonneg)]
  simp only [sarsCutoffEpidemic_γA_apply, sarsCutoffEpidemic_ξ_apply, sarsCutoffEpidemic_χ_apply,
    sarsCutoffEpidemic_μ]
  split_ifs
  · have h1 := mul_le_of_le_one_right sarsGammaA_pos.le sarsAsympRecovProp_le_one
    have h2 := (mul_le_of_le_one_right (sarsChi_pos τ).le
      (sub_le_self 1 sarsAsympRecovProp_nonneg)).trans (sarsChi_le τ)
    linarith
  · linarith [sarsGammaA_pos]

/-- Interval-integrability of `sarsCutoffEpidemic`'s symptomatic exit hazard on `[0, T]`. -/
theorem intervalIntegrable_sarsCutoff_I_hazard (T : ℝ) :
    IntervalIntegrable (fun τ ↦ sarsCutoffEpidemic.γI τ + sarsCutoffEpidemic.μ) volume 0 T := by
  have hm : Measurable fun τ ↦ sarsCutoffEpidemic.γI τ + sarsCutoffEpidemic.μ :=
    ((show (fun τ ↦ sarsCutoffEpidemic.γI τ + sarsCutoffEpidemic.μ) =
        fun τ ↦ (if τ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaI else 0) + sarsMu
      from funext fun _ ↦ by simp) ▸
      (Measurable.ite measurableSet_Ico measurable_const measurable_const).add measurable_const)
  refine intervalIntegrable_of_bd hm (sarsGammaI + sarsMu) (fun τ ↦ ?_) 0 T
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
    (isNonnegSveairEpidemic_sarsCutoffEpidemic.γI_nonneg τ)
    isNonnegSveairEpidemic_sarsCutoffEpidemic.μ_nonneg)]
  simp only [sarsCutoffEpidemic_γI_apply, sarsCutoffEpidemic_μ]
  split_ifs <;> linarith [sarsGammaI_pos]

private theorem integrableOn_Ioi_of_supported_Ico {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ x ∈ Set.Ico 0 sarsLifespanDays, ‖f x‖ ≤ C)
    (hzero : ∀ x ∉ Set.Ico 0 sarsLifespanDays, f x = 0) :
    IntegrableOn f (Set.Ioi 0) := by
  have : Fact (volume (Set.Ico (0 : ℝ) sarsLifespanDays) < ⊤) := ⟨measure_Ico_lt_top⟩
  have hIco : IntegrableOn f (Set.Ico 0 sarsLifespanDays) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ hC))
  have hind : Integrable ((Set.Ico 0 sarsLifespanDays).indicator f) :=
    (integrable_indicator_iff measurableSet_Ico).mpr hIco
  have heq : (Set.Ico 0 sarsLifespanDays).indicator f = f := by
    ext x; by_cases hx : x ∈ Set.Ico 0 sarsLifespanDays <;> simp [hx, hzero]
  rw [heq] at hind; exact hind.integrableOn

private theorem measurable_survival_of_int {h : ℝ → ℝ}
    (hi : ∀ T : ℝ, IntervalIntegrable h volume 0 T) :
    Measurable fun s ↦ Real.exp (- ∫ τ in (0 : ℝ)..s, h τ) :=
  (Real.continuous_exp.comp (intervalIntegral.continuous_primitive
    (fun a b ↦ (hi a).symm.trans (hi b)) 0).neg).measurable

/-- Integrability of `sarsCutoffEpidemic.βA` on `(0, ∞)`. -/
theorem integrableOn_sarsCutoff_βA : IntegrableOn sarsCutoffEpidemic.βA (Set.Ioi 0) := by
  rw [show sarsCutoffEpidemic.βA = sarsTransmissionA sarsReferenceContact
    from funext sarsCutoffEpidemic_βA_apply]
  refine integrableOn_Ioi_of_supported_Ico measurable_sarsTrans_ref.1
    (sarsTransmissionA (fun _ ↦ 10) 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sarsTransmissionA_nonneg (sarsReferenceContact_nonneg x)),
      sarsTransmissionA_def, sarsTransmissionA_def, sarsReferenceContact_of_mem hx]
  · rw [sarsTransmissionA_def, sarsReferenceContact_of_not_mem hx, transmissionRate_def]; ring

/-- Integrability of `sarsCutoffEpidemic.βI` on `(0, ∞)`. -/
theorem integrableOn_sarsCutoff_βI : IntegrableOn sarsCutoffEpidemic.βI (Set.Ioi 0) := by
  rw [show sarsCutoffEpidemic.βI = sarsTransmissionI sarsReferenceContact
    from funext sarsCutoffEpidemic_βI_apply]
  refine integrableOn_Ioi_of_supported_Ico measurable_sarsTrans_ref.2
    (sarsTransmissionI (fun _ ↦ 10) 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sarsTransmissionI_nonneg (sarsReferenceContact_nonneg x)),
      sarsTransmissionI_def, sarsTransmissionI_def, sarsReferenceContact_of_mem hx]
  · rw [sarsTransmissionI_def, sarsReferenceContact_of_not_mem hx, transmissionRate_def]; ring

/-- Integrability of the weighted asymptomatic transmission integrand of `sarsCutoffEpidemic`. -/
theorem integrableOn_sarsCutoff_βA_mul_survivalA :
    IntegrableOn (fun s ↦ sarsCutoffEpidemic.βA s * survivalA sarsCutoffEpidemic s)
      (Set.Ioi 0) := by
  have hmS : Measurable (survivalA sarsCutoffEpidemic) :=
    (show survivalA sarsCutoffEpidemic = _ from funext (survivalA_def _)) ▸
      measurable_survival_of_int intervalIntegrable_sarsCutoff_A_hazard
  have hm : Measurable (fun s ↦ sarsCutoffEpidemic.βA s * survivalA sarsCutoffEpidemic s) :=
    ((show sarsCutoffEpidemic.βA = sarsTransmissionA sarsReferenceContact
      from funext sarsCutoffEpidemic_βA_apply) ▸ measurable_sarsTrans_ref.1).mul hmS
  refine integrableOn_sarsCutoff_βA.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (survivalA_pos _ s),
    abs_of_nonneg (isNonnegSveairEpidemic_sarsCutoffEpidemic.βA_nonneg s)]
  exact mul_le_of_le_one_right (isNonnegSveairEpidemic_sarsCutoffEpidemic.βA_nonneg s)
    (survivalA_le_one _ isNonnegSveairEpidemic_sarsCutoffEpidemic hs.out.le
      (intervalIntegrable_sarsCutoff_A_hazard s))

/-- Integrability of the weighted symptomatic transmission integrand of `sarsCutoffEpidemic`. -/
theorem integrableOn_sarsCutoff_βI_mul_survivalI :
    IntegrableOn (fun s ↦ sarsCutoffEpidemic.βI s * survivalI sarsCutoffEpidemic s)
      (Set.Ioi 0) := by
  have hmS : Measurable (survivalI sarsCutoffEpidemic) :=
    (show survivalI sarsCutoffEpidemic = _ from funext (survivalI_def _)) ▸
      measurable_survival_of_int intervalIntegrable_sarsCutoff_I_hazard
  have hm : Measurable (fun s ↦ sarsCutoffEpidemic.βI s * survivalI sarsCutoffEpidemic s) :=
    ((show sarsCutoffEpidemic.βI = sarsTransmissionI sarsReferenceContact
      from funext sarsCutoffEpidemic_βI_apply) ▸ measurable_sarsTrans_ref.2).mul hmS
  refine integrableOn_sarsCutoff_βI.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (survivalI_pos _ s),
    abs_of_nonneg (isNonnegSveairEpidemic_sarsCutoffEpidemic.βI_nonneg s)]
  exact mul_le_of_le_one_right (isNonnegSveairEpidemic_sarsCutoffEpidemic.βI_nonneg s)
    (survivalI_le_one _ isNonnegSveairEpidemic_sarsCutoffEpidemic hs.out.le
      (intervalIntegrable_sarsCutoff_I_hazard s))

private theorem setIntegral_Ioi_pos_of_Ioo {f : ℝ → ℝ} (hfi : IntegrableOn f (Set.Ioi 0))
    (hfnn : ∀ s ∈ Set.Ioi 0, 0 ≤ f s) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c ≤ f s) : 0 < ∫ s in Set.Ioi 0, f s := by
  have h1 : c ≤ ∫ s in Set.Ioo (0 : ℝ) 1, f s := by
    simpa [Real.volume_Ioo] using setIntegral_mono_on
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hfi.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hbd
  have h2 : ∫ s in Set.Ioo (0 : ℝ) 1, f s ≤ ∫ s in Set.Ioi 0, f s :=
    setIntegral_mono_set hfi (ae_restrict_of_forall_mem measurableSet_Ioi hfnn)
      (Filter.Eventually.of_forall Ioo_subset_Ioi_self)
  linarith

private theorem frac_transA_pos_of_Ioo_bounds {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P)
    (hE_int : IntegrableOn (fun s ↦ P.k s * P.q s * survivalE P s) (Set.Ioi 0))
    (hA_int : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0))
    (hiE : ∀ T : ℝ, IntervalIntegrable (fun τ ↦ P.k τ + P.μ) volume 0 T)
    (hiA : ∀ T : ℝ,
      IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 T)
    (hE_bd : ∀ τ, P.k τ + P.μ ≤ 1)
    (hA_bd : ∀ τ, P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ ≤ 1)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hkq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c₁ ≤ P.k s * P.q s)
    (hβ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c₂ ≤ P.βA s) :
    0 < fracEtoA P ∧ 0 < transA P := by
  have hsurvE : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-1) ≤ survivalE P s := fun s hs ↦ by
    rw [survivalE_def]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hint : ∫ τ in (0 : ℝ)..s, (P.k τ + P.μ) ≤ s := by
      simpa using intervalIntegral.integral_mono_on hs.1.le (hiE s) intervalIntegrable_const
        fun τ _ ↦ hE_bd τ
    exact hint.trans hs.2.le
  have hsurvA : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-1) ≤ survivalA P s := fun s hs ↦ by
    rw [survivalA_def]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hint : ∫ τ in (0 : ℝ)..s, (P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) ≤ s := by
      simpa using intervalIntegral.integral_mono_on hs.1.le (hiA s) intervalIntegrable_const
        fun τ _ ↦ hA_bd τ
    exact hint.trans hs.2.le
  refine ⟨?_, ?_⟩
  · rw [fracEtoA_def]
    exact setIntegral_Ioi_pos_of_Ioo hE_int
      (fun s _ ↦ mul_nonneg (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s)) (survivalE_pos P s).le)
      (mul_pos hc₁ (Real.exp_pos (-1)))
      (fun s hs ↦ mul_le_mul (hkq s hs) (hsurvE s hs) (Real.exp_pos (-1)).le
        (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s)))
  · rw [transA_def]
    exact setIntegral_Ioi_pos_of_Ioo hA_int
      (fun s _ ↦ mul_nonneg (hP.βA_nonneg s) (survivalA_pos P s).le)
      (mul_pos hc₂ (Real.exp_pos (-1)))
      (fun s hs ↦ mul_le_mul (hβ s hs) (hsurvA s hs) (Real.exp_pos (-1)).le (hP.βA_nonneg s))

private theorem sarsCutoff_fracEtoA_and_transA_pos :
    0 < fracEtoA sarsCutoffEpidemic ∧ 0 < transA sarsCutoffEpidemic := by
  have hP := isNonnegSveairEpidemic_sarsCutoffEpidemic
  have hE_int : IntegrableOn
      (fun s ↦ sarsCutoffEpidemic.k s * sarsCutoffEpidemic.q s * survivalE sarsCutoffEpidemic s)
      (Set.Ioi 0) := by
    have hmS : Measurable (survivalE sarsCutoffEpidemic) :=
      (show survivalE sarsCutoffEpidemic = _ from funext (survivalE_def _)) ▸
        measurable_survival_of_int intervalIntegrable_sarsCutoff_E_hazard
    have hm : Measurable (fun s ↦
        sarsCutoffEpidemic.k s * sarsCutoffEpidemic.q s * survivalE sarsCutoffEpidemic s) :=
      (measurable_sarsCutoff_k.mul ((show sarsCutoffEpidemic.q = sarsReferenceAsympProp
        from funext sarsCutoffEpidemic_q_apply) ▸ measurable_sarsReferenceAsympProp)).mul hmS
    refine integrableOn_Ioi_of_supported_Ico hm (10 / 31) (fun s hs ↦ ?_) (fun s hs ↦ by simp [hs])
    have h1 := (mul_le_of_le_one_right (hP.k_nonneg s) (hP.q_le_one s)).trans
      (by simp [hs, sarsK_le s] : sarsCutoffEpidemic.k s ≤ 10 / 31)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s))
      (survivalE_pos _ s).le)]
    exact (mul_le_of_le_one_right (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s))
      (survivalE_le_one _ hP hs.1 (intervalIntegrable_sarsCutoff_E_hazard s))).trans h1
  refine frac_transA_pos_of_Ioo_bounds hP hE_int integrableOn_sarsCutoff_βA_mul_survivalA
    intervalIntegrable_sarsCutoff_E_hazard intervalIntegrable_sarsCutoff_A_hazard ?_ ?_
    (by norm_num : (0 : ℝ) < 1 / 4 * (1 / 3))
    (sarsTransmissionA_pos (c := fun _ ↦ 10) (θ := 0) (by norm_num)) ?_ ?_
  · intro τ; simp only [sarsCutoffEpidemic_k_apply, sarsCutoffEpidemic_μ]
    split_ifs <;> linarith [sarsK_le τ, show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]
  · intro τ; simp only [sarsCutoffEpidemic_γA_apply, sarsCutoffEpidemic_ξ_apply,
      sarsCutoffEpidemic_χ_apply, sarsCutoffEpidemic_μ, sarsGammaA_def, sarsAsympRecovProp_def]
    split_ifs <;> linarith [sarsChi_le τ, show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]
  · intro s hs; have hl : s ∈ Set.Ico 0 sarsLifespanDays :=
      ⟨hs.1.le, hs.2.trans (by rw [sarsLifespanDays_def]; norm_num)⟩
    simp [hl, sarsK_lt_30 (hs.2.trans (by norm_num))]
  · intro s hs; have hl : s ∈ Set.Ico 0 sarsLifespanDays :=
      ⟨hs.1.le, hs.2.trans (by rw [sarsLifespanDays_def]; norm_num)⟩
    simp [hl, sarsTransmissionA_def]

/-- Strict positivity of `fracEtoA sarsCutoffEpidemic`. -/
theorem fracEtoA_sarsCutoff_pos : 0 < fracEtoA sarsCutoffEpidemic :=
  sarsCutoff_fracEtoA_and_transA_pos.1

/-- Strict positivity of `transA sarsCutoffEpidemic`. -/
theorem transA_sarsCutoff_pos : 0 < transA sarsCutoffEpidemic :=
  sarsCutoff_fracEtoA_and_transA_pos.2

/-- Strict positivity of `transI sarsCutoffEpidemic`. -/
theorem transI_sarsCutoff_pos : 0 < transI sarsCutoffEpidemic := by
  rw [transI_def]
  have hP := isNonnegSveairEpidemic_sarsCutoffEpidemic
  refine setIntegral_Ioi_pos_of_Ioo integrableOn_sarsCutoff_βI_mul_survivalI
    (fun s _ ↦ mul_nonneg (hP.βI_nonneg s) (survivalI_pos _ s).le)
    (mul_pos (sarsTransmissionI_pos (c := fun _ ↦ 10) (θ := 0) (by norm_num))
      (Real.exp_pos (-1))) (fun s hs ↦ ?_)
  have hl : s ∈ Set.Ico 0 sarsLifespanDays :=
    ⟨hs.1.le, hs.2.trans (by rw [sarsLifespanDays_def]; norm_num)⟩
  have hsurv : Real.exp (-1) ≤ survivalI sarsCutoffEpidemic s := by
    rw [survivalI_def]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hint : ∫ τ in (0 : ℝ)..s, (sarsCutoffEpidemic.γI τ + sarsCutoffEpidemic.μ) ≤
        ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hs.1.le
        (intervalIntegrable_sarsCutoff_I_hazard s) intervalIntegrable_const fun τ _ ↦ ?_
      simp only [sarsCutoffEpidemic_γI_apply, sarsCutoffEpidemic_μ, sarsGammaI_def]
      split_ifs <;> linarith [show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]
    exact (by simpa using hint : ∫ τ in (0 : ℝ)..s,
      (sarsCutoffEpidemic.γI τ + sarsCutoffEpidemic.μ) ≤ s).trans hs.2.le
  simp only [sarsCutoffEpidemic_βI_apply, sarsTransmissionI_def, sarsReferenceContact_of_mem hl]
  exact mul_le_mul_of_nonneg_left hsurv
    (transmissionRate_nonneg (by norm_num) sarsProbEtoI_pos.le sarsN₀_pos.le)

/-- Strict positivity of `sveairR0` for the truncated SARS-CoV-2 reference epidemic
`sarsCutoffEpidemic`. -/
theorem sveairR0_sarsCutoffEpidemic_pos : 0 < sveairR0 sarsCutoffEpidemic :=
  sveairR0_pos isNonnegSveairEpidemic_sarsCutoffEpidemic
    (by rw [sarsCutoffEpidemic_N₀]; exact sarsN₀_pos)
    (Or.inl (by rw [sveairRA_def]; exact mul_pos fracEtoA_sarsCutoff_pos transA_sarsCutoff_pos))

/-- Strict positivity of `sveairR0` for the untruncated SARS-CoV-2 reference epidemic
`sarsSveairEpidemic sarsReferenceContact (fun _ ↦ 1 / 3)`. -/
theorem sveairR0_sarsSveairEpidemic_pos :
    0 < sveairR0 (sarsSveairEpidemic sarsReferenceContact (fun _ ↦ 1 / 3)) := by
  let P := sarsSveairEpidemic sarsReferenceContact (fun _ ↦ 1 / 3)
  have hP := isNonnegSveairEpidemic_sarsSveairEpidemic sarsReferenceContact_nonneg
    (fun _ ↦ ⟨by norm_num, by norm_num⟩ : ∀ s, 0 ≤ (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ 1)
  have hiE : ∀ T : ℝ, IntervalIntegrable (fun τ ↦ P.k τ + P.μ) volume 0 T := fun T ↦ by
    simpa [P] using intervalIntegrable_sarsE_hazard T
  have hiA : ∀ T : ℝ, IntervalIntegrable
      (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 T := fun T ↦ by
    simpa [P] using intervalIntegrable_sarsA_hazard T
  have hE_int : IntegrableOn (fun s ↦ P.k s * P.q s * survivalE P s) (Set.Ioi 0) := by
    have hm := (((show P.k = sarsK from funext fun _ ↦ by simp [P]) ▸ measurable_sarsK).mul
      ((show P.q = fun _ ↦ 1 / 3 from funext fun _ ↦ by simp [P]) ▸ measurable_const)).mul
      ((show survivalE P = _ from funext (survivalE_def P)) ▸ measurable_survival_of_int hiE)
    refine ((exp_neg_integrableOn_Ioi 0 sarsMu_pos).const_mul ((10 / 31) * (1 / 3 : ℝ))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsurv : survivalE P s ≤ Real.exp (-sarsMu * s) := by
      rw [survivalE_def]; refine Real.exp_le_exp.mpr ?_
      have h1 := intervalIntegral.integral_mono_on hs.out.le intervalIntegrable_const (hiE s)
        fun τ _ ↦ by
          simp only [P, sarsSveairEpidemic_k_apply, sarsSveairEpidemic_μ]; linarith [sarsK_pos τ]
      linarith [show sarsMu * s ≤ ∫ τ in (0 : ℝ)..s, (P.k τ + P.μ) by simpa [mul_comm] using h1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s))
      (survivalE_pos P s).le)]
    simp only [P, sarsSveairEpidemic_k_apply, sarsSveairEpidemic_q_apply]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (sarsK_le s) (by norm_num)) hsurv
      (survivalE_pos _ s).le (by norm_num)
  have hA_int : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0) := by
    have hm := ((show P.βA = sarsTransmissionA sarsReferenceContact
        from funext fun _ ↦ by simp [P]) ▸ measurable_sarsTrans_ref.1).mul
      ((show survivalA P = _ from funext (survivalA_def P)) ▸ measurable_survival_of_int hiA)
    refine integrableOn_Ioi_of_supported_Ico hm (sarsTransmissionA (fun _ ↦ 10) 0)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP.βA_nonneg s) (survivalA_pos P s).le)]
      simp only [P, sarsSveairEpidemic_βA_apply, sarsTransmissionA_def,
        sarsReferenceContact_of_mem hs]
      exact mul_le_of_le_one_right (transmissionRate_nonneg (by norm_num) sarsProbEtoA_pos.le
        sarsN₀_pos.le) (survivalA_le_one P hP hs.1 (hiA s))
    · simp [P, sarsTransmissionA_def, sarsReferenceContact_of_not_mem hs, transmissionRate_def]
  have h_pos : 0 < fracEtoA P ∧ 0 < transA P := by
    refine frac_transA_pos_of_Ioo_bounds hP hE_int hA_int hiE hiA ?_ ?_
      (by norm_num : (0 : ℝ) < 1 / 4 * (1 / 3))
      (sarsTransmissionA_pos (c := fun _ ↦ 10) (θ := 0) (by norm_num)) ?_ ?_
    · intro τ; simp only [P, sarsSveairEpidemic_k_apply, sarsSveairEpidemic_μ]
      linarith [sarsK_le τ, show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]
    · intro τ; simp only [P, sarsSveairEpidemic_γA_apply, sarsSveairEpidemic_ξ_apply,
        sarsSveairEpidemic_χ_apply, sarsSveairEpidemic_μ, sarsGammaA_def, sarsAsympRecovProp_def]
      linarith [sarsChi_le τ, show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]
    · intro s hs; simp [P, sarsK_lt_30 (hs.2.trans (by norm_num))]
    · intro s hs; have hl : s ∈ Set.Ico 0 sarsLifespanDays :=
        ⟨hs.1.le, hs.2.trans (by rw [sarsLifespanDays_def]; norm_num)⟩
      simp [P, hl, sarsTransmissionA_def]
  exact sveairR0_pos hP (by rw [sarsSveairEpidemic_N₀]; exact sarsN₀_pos)
    (Or.inl (by rw [sveairRA_def]; exact mul_pos h_pos.1 h_pos.2))

end Papers.arxiv_2312_01517
