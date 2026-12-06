module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Derumigny, Johannes Schmidt-Hieber,
   "Lower bounds for the trade-off between bias and mean absolute deviation", arXiv:2303.11706,
   https://arxiv.org/abs/2303.11706, DOI: https://doi.org/10.1016/j.spl.2024.110182. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Papers.arxiv_2303_11706.BiasMadTradeoff

/-!
# Likelihood-Ratio $L^\infty$ Lower Bounds for Mean Absolute Deviation (`arXiv:2303.11706`)

Formalization of the first part of the likelihood-ratio lemma in Section 3 (lines 488–494 and
503–535) of Alexis Derumigny and Johannes Schmidt-Hieber,
*Lower bounds for the trade-off between bias and mean absolute deviation*
(`main_StatsAndProbLetters.tex`), establishing the $L^\infty$
relative-density lower bound on mean absolute deviation in both `ℝ≥0∞` and `ℝ`.

## Main declarations

* `densityAbsRatioDivMin`, `densityAbsRatioDivMin_def`, `densityAbsRatioDivMin_comm`: pointwise
  extended-real relative density difference `|p ω - q ω| / min (p ω) (q ω)` with `0 / 0 = 0`.
* `mad_lower_bound_of_density_essSup_ennreal`, `mad_lower_bound_of_density_essSup`: likelihood-ratio
  $L^\infty$ MAD lower bounds in `ℝ≥0∞` and `ℝ`.

## Source correspondence

* `main_StatsAndProbLetters.tex` (Section 3, lines 488–494 &
  503–535): `densityAbsRatioDivMin`, `mad_lower_bound_of_density_essSup_ennreal`,
  `mad_lower_bound_of_density_essSup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11706

open InformationTheory MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Likelihood-ratio $L^\infty$ refinement -/

section LikelihoodRatioBound

/-- Pointwise relative density difference `|p ω - q ω| / min (p ω) (q ω)` in `ℝ≥0∞`, following
the convention `0 / 0 = 0` and `a / 0 = ⊤` for `a > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def densityAbsRatioDivMin {Ω : Type*} (p q : Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal |p ω - q ω| / ENNReal.ofReal (min (p ω) (q ω))

/-- Definitional unfolding of `densityAbsRatioDivMin`. -/
theorem densityAbsRatioDivMin_def {Ω : Type*} (p q : Ω → ℝ) (ω : Ω) :
    densityAbsRatioDivMin p q ω =
      ENNReal.ofReal |p ω - q ω| / ENNReal.ofReal (min (p ω) (q ω)) := by rfl

/-- Symmetry of `densityAbsRatioDivMin` in its two density arguments. -/
theorem densityAbsRatioDivMin_comm {Ω : Type*} (p q : Ω → ℝ) (ω : Ω) :
    densityAbsRatioDivMin p q ω = densityAbsRatioDivMin q p ω := by
  simp only [densityAbsRatioDivMin_def, abs_sub_comm, min_comm]

private lemma two_mul_abs_sub_sqrt_mul_le {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (h : |a - b| ≤ m * min a b) :
    2 * |a - Real.sqrt (a * b)| ≤ m * a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  have h_sum_pos : 0 < a + Real.sqrt (a * b) := by positivity
  have h_diff_sq : (a - Real.sqrt (a * b)) * (a + Real.sqrt (a * b)) = a * (a - b) := by
    have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
    nlinarith
  have h_min_le_sqrt : min a b ≤ Real.sqrt (a * b) := by
    rw [← Real.sqrt_sq (le_min ha hb)]
    exact Real.sqrt_le_sqrt
      (by nlinarith [min_le_left a b, min_le_right a b, le_min ha hb])
  have h_two_min : 2 * min a b ≤ a + Real.sqrt (a * b) := by
    linarith [min_le_left a b]
  have h_mul_le :
      (2 * |a - Real.sqrt (a * b)|) * (a + Real.sqrt (a * b)) ≤
        (m * a) * (a + Real.sqrt (a * b)) := by
    calc
      (2 * |a - Real.sqrt (a * b)|) * (a + Real.sqrt (a * b)) =
          2 * (|a - Real.sqrt (a * b)| * |a + Real.sqrt (a * b)|) := by
        rw [abs_of_pos h_sum_pos]; ring
      _ = 2 * |a * (a - b)| := by rw [← abs_mul, h_diff_sq]
      _ = 2 * (a * |a - b|) := by rw [abs_mul, abs_of_nonneg ha]
      _ ≤ 2 * (a * (m * min a b)) := by gcongr
      _ = (m * a) * (2 * min a b) := by ring
      _ ≤ (m * a) * (a + Real.sqrt (a * b)) := by gcongr
  exact le_of_mul_le_mul_right h_mul_le h_sum_pos

private lemma integrable_mul_density_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {p : Ω → ℝ} (hp : Measurable p) (hp_nn : ∀ ω, 0 ≤ p ω)
    {g : Ω → ℝ} (hg : Integrable g (ν.withDensity (ENNReal.ofReal ∘ p))) :
    Integrable (fun ω ↦ g ω * p ω) ν := by
  have h_top : ∀ᵐ ω ∂ν, (fun ω ↦ ENNReal.ofReal (p ω)) ω < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  change Integrable g (ν.withDensity fun ω ↦ ENNReal.ofReal (p ω)) at hg
  rw [integrable_withDensity_iff hp.ennreal_ofReal h_top] at hg
  refine hg.congr (ae_of_all _ fun ω ↦ ?_)
  simp [ENNReal.toReal_ofReal (hp_nn ω)]

private lemma integral_mul_density_eq
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {p : Ω → ℝ} (hp : Measurable p) (hp_nn : ∀ ω, 0 ≤ p ω) (g : Ω → ℝ) :
    ∫ ω, g ω * p ω ∂ν = ∫ ω, g ω ∂(ν.withDensity (ENNReal.ofReal ∘ p)) := by
  have h_top : ∀ᵐ ω ∂ν, (fun ω ↦ ENNReal.ofReal (p ω)) ω < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  change _ = ∫ ω, g ω ∂(ν.withDensity fun ω ↦ ENNReal.ofReal (p ω))
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal h_top]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [ENNReal.toReal_ofReal (hp_nn ω), smul_eq_mul, mul_comm]

private lemma integrable_probDensity_real
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {p : Ω → ℝ} (hp : Measurable p) (hp_nn : ∀ ω, 0 ≤ p ω)
    {P : Measure Ω} (hP : P = ν.withDensity (ENNReal.ofReal ∘ p))
    [IsProbabilityMeasure P] :
    Integrable p ν := by
  refine (lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
    (ae_of_all _ hp_nn)).1 ?_
  have h_univ : ∫⁻ ω, ENNReal.ofReal (p ω) ∂ν = P univ := by
    rw [hP, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rfl
  rw [h_univ, measure_univ]
  exact ENNReal.one_lt_top.ne

private lemma mad_essSup_real_core
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]
    {p q : Ω → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hq_nn : ∀ ω, 0 ≤ q ω)
    {P Q : Measure Ω}
    (hP : P = ν.withDensity (ENNReal.ofReal ∘ p))
    (hQ : Q = ν.withDensity (ENNReal.ofReal ∘ q))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : Integrable X P) (hXQ : Integrable X Q)
    (hM_top : eLpNormEssSup (densityAbsRatioDivMin p q) ν ≠ ⊤) :
    (1 - sqHellingerDist P Q) * |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| ≤
      (eLpNormEssSup (densityAbsRatioDivMin p q) ν).toReal *
        max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) := by
  let M := eLpNormEssSup (densityAbsRatioDivMin p q) ν
  have hm_nn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hM_ae : ∀ᵐ ω ∂ν, densityAbsRatioDivMin p q ω ≤ M := by
    simpa [M] using eNorm_ae_le_eLpNormEssSup (densityAbsRatioDivMin p q) ν
  have h_ratio_ae : ∀ᵐ ω ∂ν, |p ω - q ω| ≤ M.toReal * min (p ω) (q ω) := by
    filter_upwards [hM_ae] with ω hω
    have hmin_nn : 0 ≤ min (p ω) (q ω) := le_min (hp_nn ω) (hq_nn ω)
    rcases hmin_nn.eq_or_lt with hmin0 | hmin_pos
    · rw [← hmin0, mul_zero]
      by_contra hnot
      push Not at hnot
      have h_pos : (0 : ℝ≥0∞) < ENNReal.ofReal |p ω - q ω| := ENNReal.ofReal_pos.2 hnot
      have h_top : densityAbsRatioDivMin p q ω = ⊤ := by
        rw [densityAbsRatioDivMin_def, ← hmin0, ENNReal.ofReal_zero,
          ENNReal.div_zero h_pos.ne']
      exact hM_top (top_unique (h_top ▸ hω))
    · have h_fin :
          ENNReal.ofReal |p ω - q ω| ≤ M * ENNReal.ofReal (min (p ω) (q ω)) :=
        (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hmin_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).1 hω
      have h_mul_top : M * ENNReal.ofReal (min (p ω) (q ω)) ≠ ⊤ :=
        ENNReal.mul_ne_top hM_top ENNReal.ofReal_ne_top
      have hr := ENNReal.toReal_mono h_mul_top h_fin
      rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hmin_pos.le] at hr
  have hp_int : Integrable p ν := integrable_probDensity_real hp hp_nn hP
  have hq_int : Integrable q ν := integrable_probDensity_real hq hq_nn hQ
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (p ω * q ω)) ν := by
    refine ((hp_int.add hq_int).div_const 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with ω
    rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : 0 ≤ (Real.sqrt (p ω) - Real.sqrt (q ω)) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (hp_nn ω), Real.sq_sqrt (hq_nn ω),
      Real.sqrt_mul (hp_nn ω) (q ω)]
  have h_aff_eq :
      1 - sqHellingerDist P Q = ∫ ω, Real.sqrt (p ω * q ω) ∂ν := by
    obtain ⟨_, _, h1H_toReal, _⟩ := one_sub_ehellingerSq_toReal_eq P Q
    have h_aff_real :
        (ehellingerAffinity P Q).toReal = hellingerAffinity P Q := by
      rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
        ENNReal.toReal_ofReal (hellingerAffinity_nonneg P Q)]
    have hP_ac : P ≪ ν := hP ▸ withDensity_absolutelyContinuous _ _
    have hQ_ac : Q ≪ ν := hQ ▸ withDensity_absolutelyContinuous _ _
    have hrn_P : P.rnDeriv ν =ᵐ[ν] ENNReal.ofReal ∘ p := by
      have : SigmaFinite (ν.withDensity (ENNReal.ofReal ∘ p)) :=
        hP ▸ inferInstance
      rw [hP]
      exact Measure.rnDeriv_withDensity ν hp.ennreal_ofReal
    have hrn_Q : Q.rnDeriv ν =ᵐ[ν] ENNReal.ofReal ∘ q := by
      have : SigmaFinite (ν.withDensity (ENNReal.ofReal ∘ q)) :=
        hQ ▸ inferInstance
      rw [hQ]
      exact Measure.rnDeriv_withDensity ν hq.ennreal_ofReal
    rw [← h1H_toReal, ← ehellingerAffinity_eq_one_sub_ehellingerSq P Q, h_aff_real,
      hellingerAffinity_eq_integral_of_ac hP_ac hQ_ac]
    refine integral_congr_ae ?_
    filter_upwards [hrn_P, hrn_Q] with ω hωP hωQ
    rw [hωP, hωQ, Function.comp_apply, Function.comp_apply,
      ENNReal.toReal_ofReal (hp_nn ω), ENNReal.toReal_ofReal (hq_nn ω)]
  let μP := ∫ ω, X ω ∂P
  let μQ := ∫ ω, X ω ∂Q
  have hcP : Integrable (fun ω ↦ X ω - μP) (ν.withDensity (ENNReal.ofReal ∘ p)) :=
    hP ▸ (hXP.sub (integrable_const μP))
  have hcQ : Integrable (fun ω ↦ X ω - μQ) (ν.withDensity (ENNReal.ofReal ∘ q)) :=
    hQ ▸ (hXQ.sub (integrable_const μQ))
  have hXp_int : Integrable (fun ω ↦ (X ω - μP) * p ω) ν :=
    integrable_mul_density_of_integrable hp hp_nn hcP
  have hXq_int : Integrable (fun ω ↦ (X ω - μQ) * q ω) ν :=
    integrable_mul_density_of_integrable hq hq_nn hcQ
  have hXp_zero : ∫ ω, (X ω - μP) * p ω ∂ν = 0 := by
    rw [integral_mul_density_eq hp hp_nn, ← hP, integral_sub hXP (integrable_const μP),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hXq_zero : ∫ ω, (X ω - μQ) * q ω ∂ν = 0 := by
    rw [integral_mul_density_eq hq hq_nn, ← hQ, integral_sub hXQ (integrable_const μQ),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have h_factor_P :
      ∀ᵐ ω ∂ν, (X ω - μP) * Real.sqrt (p ω * q ω) =
        Real.sqrt (q ω / p ω) * ((X ω - μP) * p ω) := by
    filter_upwards [h_ratio_ae] with ω hω
    rcases (hp_nn ω).eq_or_lt with hp0 | hp_pos
    · have hq0 : q ω = 0 := by
        rw [← hp0, min_eq_left (hq_nn ω), mul_zero, zero_sub, abs_neg] at hω
        exact abs_nonpos_iff.1 hω
      simp [← hp0, hq0]
    · have hsq : Real.sqrt (q ω / p ω) * p ω = Real.sqrt (p ω * q ω) := by
        nth_rw 2 [← Real.sqrt_sq hp_pos.le]
        rw [← Real.sqrt_mul (div_nonneg (hq_nn ω) hp_pos.le)]
        congr 1; field_simp [hp_pos.ne']
      calc
        (X ω - μP) * Real.sqrt (p ω * q ω) =
            (X ω - μP) * (Real.sqrt (q ω / p ω) * p ω) := by rw [hsq]
        _ = Real.sqrt (q ω / p ω) * ((X ω - μP) * p ω) := by ring
  have h_factor_Q :
      ∀ᵐ ω ∂ν, (X ω - μQ) * Real.sqrt (p ω * q ω) =
        Real.sqrt (p ω / q ω) * ((X ω - μQ) * q ω) := by
    filter_upwards [h_ratio_ae] with ω hω
    rcases (hq_nn ω).eq_or_lt with hq0 | hq_pos
    · have hp0 : p ω = 0 := by
        rw [← hq0, min_eq_right (hp_nn ω), mul_zero, sub_zero] at hω
        exact abs_nonpos_iff.1 hω
      simp [← hq0, hp0]
    · have hsq : Real.sqrt (p ω / q ω) * q ω = Real.sqrt (p ω * q ω) := by
        nth_rw 2 [← Real.sqrt_sq hq_pos.le]
        rw [← Real.sqrt_mul (div_nonneg (hp_nn ω) hq_pos.le)]
        congr 1; field_simp [hq_pos.ne']
      calc
        (X ω - μQ) * Real.sqrt (p ω * q ω) =
            (X ω - μQ) * (Real.sqrt (p ω / q ω) * q ω) := by rw [hsq]
        _ = Real.sqrt (p ω / q ω) * ((X ω - μQ) * q ω) := by ring
  have hXsqrtP_int : Integrable (fun ω ↦ (X ω - μP) * Real.sqrt (p ω * q ω)) ν := by
    have h_meas : AEStronglyMeasurable (fun ω ↦ (X ω - μP) * Real.sqrt (p ω * q ω)) ν := by
      refine AEStronglyMeasurable.congr ?_ (h_factor_P.mono fun _ h ↦ h.symm)
      exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hXp_int.aestronglyMeasurable
    refine (hXp_int.norm.const_mul (1 + M.toReal)).mono' h_meas ?_
    filter_upwards [h_ratio_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (hp_nn ω)]
    have h_sub := two_mul_abs_sub_sqrt_mul_le (hp_nn ω) (hq_nn ω) hm_nn hω
    have h_sq_le : Real.sqrt (p ω * q ω) ≤ (1 + M.toReal) * p ω := by
      have h1 : Real.sqrt (p ω * q ω) - p ω ≤ |p ω - Real.sqrt (p ω * q ω)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      nlinarith [mul_nonneg hm_nn (hp_nn ω)]
    calc
      |X ω - μP| * Real.sqrt (p ω * q ω) ≤ |X ω - μP| * ((1 + M.toReal) * p ω) := by
        gcongr
      _ = (1 + M.toReal) * (|X ω - μP| * p ω) := by ring
  have hXsqrtQ_int : Integrable (fun ω ↦ (X ω - μQ) * Real.sqrt (p ω * q ω)) ν := by
    have h_meas : AEStronglyMeasurable (fun ω ↦ (X ω - μQ) * Real.sqrt (p ω * q ω)) ν := by
      refine AEStronglyMeasurable.congr ?_ (h_factor_Q.mono fun _ h ↦ h.symm)
      exact (Measurable.aestronglyMeasurable (by fun_prop)).mul hXq_int.aestronglyMeasurable
    refine (hXq_int.norm.const_mul (1 + M.toReal)).mono' h_meas ?_
    filter_upwards [h_ratio_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (hq_nn ω)]
    have hω' : |q ω - p ω| ≤ M.toReal * min (q ω) (p ω) := by
      simpa only [abs_sub_comm, min_comm] using hω
    have h_sub := two_mul_abs_sub_sqrt_mul_le (hq_nn ω) (hp_nn ω) hm_nn hω'
    rw [mul_comm (q ω) (p ω)] at h_sub
    have h_sq_le : Real.sqrt (p ω * q ω) ≤ (1 + M.toReal) * q ω := by
      have h1 : Real.sqrt (p ω * q ω) - q ω ≤ |q ω - Real.sqrt (p ω * q ω)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      nlinarith [mul_nonneg hm_nn (hq_nn ω)]
    calc
      |X ω - μQ| * Real.sqrt (p ω * q ω) ≤ |X ω - μQ| * ((1 + M.toReal) * q ω) := by
        gcongr
      _ = (1 + M.toReal) * (|X ω - μQ| * q ω) := by ring
  let termP : Ω → ℝ := fun ω ↦ (X ω - μP) * (p ω - Real.sqrt (p ω * q ω))
  let termQ : Ω → ℝ := fun ω ↦ (X ω - μQ) * (Real.sqrt (p ω * q ω) - q ω)
  have h_termP_eq : termP = fun ω ↦ (X ω - μP) * p ω - (X ω - μP) * Real.sqrt (p ω * q ω) := by
    ext ω; dsimp [termP]; ring
  have h_termQ_eq : termQ = fun ω ↦ (X ω - μQ) * Real.sqrt (p ω * q ω) - (X ω - μQ) * q ω := by
    ext ω; dsimp [termQ]; ring
  have h_termP_int : Integrable termP ν := h_termP_eq ▸ hXp_int.sub hXsqrtP_int
  have h_termQ_int : Integrable termQ ν := h_termQ_eq ▸ hXsqrtQ_int.sub hXq_int
  have h_id : (μP - μQ) * ∫ ω, Real.sqrt (p ω * q ω) ∂ν = ∫ ω, termP ω ∂ν + ∫ ω, termQ ω ∂ν := by
    rw [h_termP_eq, h_termQ_eq, integral_sub hXp_int hXsqrtP_int, integral_sub hXsqrtQ_int hXq_int,
      hXp_zero, hXq_zero, zero_sub, sub_zero, add_comm, ← sub_eq_add_neg,
      ← integral_sub hXsqrtQ_int hXsqrtP_int]
    have h_sub_eq :
        (fun ω ↦ (X ω - μQ) * Real.sqrt (p ω * q ω) - (X ω - μP) * Real.sqrt (p ω * q ω)) =
          fun ω ↦ (μP - μQ) * Real.sqrt (p ω * q ω) := by
      ext ω; ring
    rw [h_sub_eq, integral_const_mul]
  have h_abs_id :
      (1 - sqHellingerDist P Q) * |μP - μQ| =
        |∫ ω, termP ω ∂ν + ∫ ω, termQ ω ∂ν| := by
    rw [← h_id, abs_mul, mul_comm, h_aff_eq,
      abs_of_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
  have h_bound_P : ∫ ω, |termP ω| ∂ν ≤ (M.toReal / 2) * ∫ ω, |X ω - μP| ∂P := by
    have h_rhs_eq :
        (M.toReal / 2) * ∫ ω, |X ω - μP| ∂P = ∫ ω, (M.toReal / 2) * (|X ω - μP| * p ω) ∂ν := by
      rw [integral_const_mul, hP, ← integral_mul_density_eq hp hp_nn (fun ω ↦ |X ω - μP|)]
    rw [h_rhs_eq]
    refine integral_mono_ae h_termP_int.abs (hXp_int.abs.congr (ae_of_all _ fun ω ↦ by
      simp [abs_mul, abs_of_nonneg (hp_nn ω)]) |>.const_mul _) ?_
    filter_upwards [h_ratio_ae] with ω hω
    dsimp [termP]
    rw [abs_mul]
    have h_sub := two_mul_abs_sub_sqrt_mul_le (hp_nn ω) (hq_nn ω) hm_nn hω
    have h_sub' : |p ω - Real.sqrt (p ω * q ω)| ≤ (M.toReal / 2) * p ω := by linarith
    calc
      |X ω - μP| * |p ω - Real.sqrt (p ω * q ω)| ≤ |X ω - μP| * ((M.toReal / 2) * p ω) :=
        mul_le_mul_of_nonneg_left h_sub' (abs_nonneg _)
      _ = (M.toReal / 2) * (|X ω - μP| * p ω) := by ring
  have h_bound_Q : ∫ ω, |termQ ω| ∂ν ≤ (M.toReal / 2) * ∫ ω, |X ω - μQ| ∂Q := by
    have h_rhs_eq :
        (M.toReal / 2) * ∫ ω, |X ω - μQ| ∂Q = ∫ ω, (M.toReal / 2) * (|X ω - μQ| * q ω) ∂ν := by
      rw [integral_const_mul, hQ, ← integral_mul_density_eq hq hq_nn (fun ω ↦ |X ω - μQ|)]
    rw [h_rhs_eq]
    refine integral_mono_ae h_termQ_int.abs (hXq_int.abs.congr (ae_of_all _ fun ω ↦ by
      simp [abs_mul, abs_of_nonneg (hq_nn ω)]) |>.const_mul _) ?_
    filter_upwards [h_ratio_ae] with ω hω
    dsimp [termQ]
    rw [abs_mul, abs_sub_comm (Real.sqrt (p ω * q ω)) (q ω)]
    have hω' : |q ω - p ω| ≤ M.toReal * min (q ω) (p ω) := by
      simpa only [abs_sub_comm, min_comm] using hω
    have h_sub := two_mul_abs_sub_sqrt_mul_le (hq_nn ω) (hp_nn ω) hm_nn hω'
    have h_sub' : |q ω - Real.sqrt (p ω * q ω)| ≤ (M.toReal / 2) * q ω := by
      rw [mul_comm (p ω) (q ω)]; linarith
    calc
      |X ω - μQ| * |q ω - Real.sqrt (p ω * q ω)| ≤ |X ω - μQ| * ((M.toReal / 2) * q ω) :=
        mul_le_mul_of_nonneg_left h_sub' (abs_nonneg _)
      _ = (M.toReal / 2) * (|X ω - μQ| * q ω) := by ring
  calc
    (1 - sqHellingerDist P Q) * |μP - μQ| =
        |∫ ω, termP ω ∂ν + ∫ ω, termQ ω ∂ν| := h_abs_id
    _ ≤ |∫ ω, termP ω ∂ν| + |∫ ω, termQ ω ∂ν| := abs_add_le _ _
    _ ≤ (∫ ω, |termP ω| ∂ν) + (∫ ω, |termQ ω| ∂ν) :=
        add_le_add (abs_integral_le_integral_abs) (abs_integral_le_integral_abs)
    _ ≤ (M.toReal / 2) * (∫ ω, |X ω - μP| ∂P) + (M.toReal / 2) * (∫ ω, |X ω - μQ| ∂Q) :=
        add_le_add h_bound_P h_bound_Q
    _ ≤ (M.toReal / 2) * max (∫ ω, |X ω - μP| ∂P) (∫ ω, |X ω - μQ| ∂Q) +
          (M.toReal / 2) * max (∫ ω, |X ω - μP| ∂P) (∫ ω, |X ω - μQ| ∂Q) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = M.toReal * max (∫ ω, |X ω - μP| ∂P) (∫ ω, |X ω - μQ| ∂Q) := by ring

/-- **Likelihood-ratio $L^\infty$ MAD lower bound in `ℝ≥0∞`**: for probability measures `P, Q`
with `ν`-densities `p, q ≥ 0`,
`(ehellingerAffinity P Q / eLpNormEssSup (densityAbsRatioDivMin p q) ν) *
  ENNReal.ofReal |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| ≤
  max (ENNReal.ofReal (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P))
    (ENNReal.ofReal (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q))`. -/
theorem mad_lower_bound_of_density_essSup_ennreal
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]
    {p q : Ω → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hq_nn : ∀ ω, 0 ≤ q ω)
    {P Q : Measure Ω}
    (hP : P = ν.withDensity (ENNReal.ofReal ∘ p))
    (hQ : Q = ν.withDensity (ENNReal.ofReal ∘ q))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : Integrable X P) (hXQ : Integrable X Q) :
    (ehellingerAffinity P Q /
        eLpNormEssSup (densityAbsRatioDivMin p q) ν) *
        ENNReal.ofReal |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| ≤
      max (ENNReal.ofReal (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P))
        (ENNReal.ofReal (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q)) := by
  let M := eLpNormEssSup (densityAbsRatioDivMin p q) ν
  by_cases hM_top : M = ⊤
  · simp [M, hM_top, ENNReal.div_top]
  by_cases hM_zero : M = 0
  · have hM_ae : ∀ᵐ ω ∂ν, densityAbsRatioDivMin p q ω ≤ 0 := by
      simpa [M, hM_zero] using eNorm_ae_le_eLpNormEssSup (densityAbsRatioDivMin p q) ν
    have hpq_ae : p =ᵐ[ν] q := by
      filter_upwards [hM_ae] with ω hω
      have h0 : densityAbsRatioDivMin p q ω = 0 := le_antisymm hω zero_le
      rw [densityAbsRatioDivMin_def, ENNReal.div_eq_zero_iff] at h0
      rcases h0 with h_abs | h_min_top
      · exact sub_eq_zero.1 (abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 h_abs))
      · exact absurd h_min_top ENNReal.ofReal_ne_top
    have hPQ_eq : P = Q := by
      rw [hP, hQ]
      exact withDensity_congr_ae (hpq_ae.mono fun _ hω ↦ by simp [hω])
    subst hPQ_eq
    simp [sub_self]
  have hm_pos : 0 < M.toReal := ENNReal.toReal_pos hM_zero hM_top
  have h_real := mad_essSup_real_core hp hq hp_nn hq_nn hP hQ hXP hXQ hM_top
  have h_div :
      ((1 - sqHellingerDist P Q) / M.toReal) *
          |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| ≤
        max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
    linarith
  obtain ⟨_, h1H_top, h1H_toReal, h1H_nn⟩ := one_sub_ehellingerSq_toReal_eq P Q
  have h_aff_eq :
      ehellingerAffinity P Q = ENNReal.ofReal (1 - sqHellingerDist P Q) := by
    rw [ehellingerAffinity_eq_one_sub_ehellingerSq P Q, ← ENNReal.ofReal_toReal h1H_top, h1H_toReal]
  have h_enn := ENNReal.ofReal_le_ofReal h_div
  rw [ENNReal.ofReal_max] at h_enn
  refine le_trans (le_of_eq ?_) h_enn
  calc
    (ehellingerAffinity P Q / M) *
        ENNReal.ofReal |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| =
        (ENNReal.ofReal (1 - sqHellingerDist P Q) /
            ENNReal.ofReal M.toReal) *
          ENNReal.ofReal |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| := by
      rw [h_aff_eq, ENNReal.ofReal_toReal hM_top]
    _ = ENNReal.ofReal (((1 - sqHellingerDist P Q) / M.toReal) *
          |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q|) := by
      rw [← ENNReal.ofReal_div_of_pos hm_pos,
        ← ENNReal.ofReal_mul (div_nonneg h1H_nn hm_pos.le)]

/-- **Likelihood-ratio $L^\infty$ MAD lower bound in `ℝ`**: real-valued version of
`mad_lower_bound_of_density_essSup_ennreal` under `0 < M` and `M ≠ ⊤` where
`M = eLpNormEssSup (densityAbsRatioDivMin p q) ν`. -/
theorem mad_lower_bound_of_density_essSup
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SigmaFinite ν]
    {p q : Ω → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hq_nn : ∀ ω, 0 ≤ q ω)
    {P Q : Measure Ω}
    (hP : P = ν.withDensity (ENNReal.ofReal ∘ p))
    (hQ : Q = ν.withDensity (ENNReal.ofReal ∘ q))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : Integrable X P) (hXQ : Integrable X Q)
    (hM_pos : 0 < eLpNormEssSup (densityAbsRatioDivMin p q) ν)
    (hM_top : eLpNormEssSup (densityAbsRatioDivMin p q) ν ≠ ⊤) :
    ((1 - sqHellingerDist P Q) /
        (eLpNormEssSup (densityAbsRatioDivMin p q) ν).toReal) *
        |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| ≤
      max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) := by
  have hm_pos : 0 < (eLpNormEssSup (densityAbsRatioDivMin p q) ν).toReal :=
    ENNReal.toReal_pos hM_pos.ne' hM_top
  have h_real := mad_essSup_real_core hp hq hp_nn hq_nn hP hQ hXP hXQ hM_top
  rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
  linarith

end LikelihoodRatioBound

end Papers.arxiv_2303_11706
