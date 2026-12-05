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
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Abstract Hellinger Lower Bounds for Mean Absolute Deviation (`arXiv:2303.11706`)

Formalization of the first part of Section 3 (lines 444–485) of Alexis Derumigny and Johannes
Schmidt-Hieber, *Lower bounds for the trade-off between bias and mean absolute deviation*
(`main_StatsAndProbLetters.tex`), establishing the universal
Hellinger–Cauchy–Schwarz change-of-measure lower bounds for mean absolute deviation (MAD) on
canonical `InformationTheory.ehellingerSq` and `InformationTheory.sqHellingerDist` carriers,
attainment up to a constant multiple at constant observables, and the mean-centered specialization.

## Main declarations

* `sqHellingerDist_eq_toReal_ehellingerSq`, `sqHellingerDist_eq_one_sub_hellingerAffinity`,
  `ehellingerAffinity_eq_one_sub_ehellingerSq`: bridges between canonical
  `InformationTheory.sqHellingerDist`, `InformationTheory.ehellingerSq`, and
  `InformationTheory.hellingerAffinity`.
* `ehellingerAffinity_mul_ofReal_abs_sub_le_lintegral`, `abs_sub_intermediate_bound`: intermediate
  Hellinger–Cauchy–Schwarz MAD bounds in `ℝ≥0∞` (without integrability) and in `ℝ`.
* `lintegral_abs_sub_mad_lower_bound`, `lintegral_abs_sub_mad_lower_bound_of_measurable`,
  `abs_sub_mad_lower_bound`: universal Hellinger MAD lower bounds in `ℝ≥0∞` and `ℝ`.
* `abs_sub_mad_lower_bound_attainment`: attainment up to constant multiple when
  `InformationTheory.sqHellingerDist P Q < 1` and `X = v` almost surely under both measures.
* `mean_centered_mad_lower_bound`: mean-centered specialization bounding `|E_P[X] - E_Q[X]|` by
  the maximum of the two mean-centered MADs.

## Source correspondence

Coverage of Section 3 (lines 444–485) of
`main_StatsAndProbLetters.tex` (`arXiv:2303.11706`):
* Lines 457–470:
  `ehellingerAffinity_mul_ofReal_abs_sub_le_lintegral`, `abs_sub_intermediate_bound`.
* Lines 444–453 & 471–472:
  `lintegral_abs_sub_mad_lower_bound`, `lintegral_abs_sub_mad_lower_bound_of_measurable`,
  `abs_sub_mad_lower_bound`.
* Line 477 (attainment remark): `abs_sub_mad_lower_bound_attainment`.
* Lines 479–485: `mean_centered_mad_lower_bound`.

## Formalization Notes

None in lines 444–485 (see `FiniteSpaceMad.lean` and `README.md#formalization-notes` for eq. (7) in
lines 495–500).
-/

public section

namespace Papers.arxiv_2303_11706

open InformationTheory MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Bridges between canonical real and extended Hellinger quantities -/

section HellingerBridges

/-- For finite measures `P` and `Q`, the canonical real squared Hellinger distance
`InformationTheory.sqHellingerDist P Q` coincides with
`(InformationTheory.ehellingerSq P Q).toReal`. -/
theorem sqHellingerDist_eq_toReal_ehellingerSq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    sqHellingerDist P Q = (ehellingerSq P Q).toReal := by
  have h2 := two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := P) (ν := Q)
  have htoReal : 2 * (ehellingerSq P Q).toReal = hellingerSq P Q := by
    rw [← ENNReal.toReal_ofNat (n := 2), ← ENNReal.toReal_mul, h2,
      ENNReal.toReal_ofReal (hellingerSq_nonneg P Q)]
  rw [sqHellingerDist_def, ← hellingerSq_def]
  linarith

/-- For probability measures `P` and `Q`, `sqHellingerDist P Q = 1 - hellingerAffinity P Q`. -/
theorem sqHellingerDist_eq_one_sub_hellingerAffinity {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sqHellingerDist P Q = 1 - hellingerAffinity P Q := by
  rw [sqHellingerDist_def, ← hellingerSq_def, hellingerSq_eq_two_mul_one_sub_hellingerAffinity P Q]
  ring

/-- For probability measures `P` and `Q`, `ehellingerAffinity P Q = 1 - ehellingerSq P Q`. -/
theorem ehellingerAffinity_eq_one_sub_ehellingerSq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ehellingerAffinity P Q = 1 - ehellingerSq P Q := by
  have hsum := ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
  have hsq_le : ehellingerSq P Q ≤ 1 :=
    (le_self_add (a := ehellingerSq P Q) (b := ehellingerAffinity P Q)).trans_eq hsum
  exact ENNReal.eq_sub_of_add_eq (hsq_le.trans_lt ENNReal.one_lt_top).ne
    ((add_comm (ehellingerAffinity P Q) _).trans hsum)

/-- Properties relating `1 - ehellingerSq P Q` in `ℝ≥0∞` to `1 - sqHellingerDist P Q` in `ℝ`. -/
theorem one_sub_ehellingerSq_toReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ehellingerSq P Q ≤ 1 ∧
      1 - ehellingerSq P Q ≠ ⊤ ∧
      (1 - ehellingerSq P Q).toReal = 1 - sqHellingerDist P Q ∧
      0 ≤ 1 - sqHellingerDist P Q := by
  have hsum := ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
  have hsq_le : ehellingerSq P Q ≤ 1 :=
    (le_self_add (a := ehellingerSq P Q) (b := ehellingerAffinity P Q)).trans_eq hsum
  have h1H_top : 1 - ehellingerSq P Q ≠ ⊤ :=
    (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have h1H_toReal : (1 - ehellingerSq P Q).toReal = 1 - sqHellingerDist P Q := by
    rw [ENNReal.toReal_sub_of_le hsq_le ENNReal.one_ne_top, ENNReal.toReal_one,
      sqHellingerDist_eq_toReal_ehellingerSq]
  have h1H_nn : 0 ≤ 1 - sqHellingerDist P Q :=
    sub_nonneg.2 (sqHellingerDist_le_one P Q)
  exact ⟨hsq_le, h1H_top, h1H_toReal, h1H_nn⟩

end HellingerBridges

/-! ### Abstract Hellinger lower bounds for mean absolute deviation -/

section AbstractMADBounds

private lemma lintegral_mad_cauchy_schwarz_branch
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ≥0∞} (hf_meas : Measurable f)
    {S : Set Ω} (hS : MeasurableSet S)
    {g : Ω → ℝ≥0∞} (hf_ae_P : ∀ᵐ ω ∂P.restrict S, f ω = g ω)
    (hf_ae_Q : ∀ᵐ ω ∂Q.restrict S, f ω = g ω)
    (hf_top : ∀ᵐ ω ∂(P + Q).restrict S, f ω ≠ ⊤) :
    ∫⁻ ω in S, f ω * (P.rnDeriv (P + Q) ω ^ (1 / 2 : ℝ) *
        Q.rnDeriv (P + Q) ω ^ (1 / 2 : ℝ)) ∂(P + Q) ≤
      ((∫⁻ ω, g ω ∂P) * (∫⁻ ω, g ω ∂Q)) ^ (1 / 2 : ℝ) := by
  let ρ := P + Q
  let p := P.rnDeriv ρ
  let q := Q.rnDeriv ρ
  have hp_meas : Measurable p := Measure.measurable_rnDeriv P ρ
  have hq_meas : Measurable q := Measure.measurable_rnDeriv Q ρ
  have hP_ac : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_ac : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hP_wd : ρ.withDensity p = P := Measure.withDensity_rnDeriv_eq P ρ hP_ac
  have hQ_wd : ρ.withDensity q = Q := Measure.withDensity_rnDeriv_eq Q ρ hQ_ac
  have h_rewrite :
      ∫⁻ ω in S, f ω * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ =
        ∫⁻ ω in S, (f ω * p ω) ^ (1 / 2 : ℝ) * (f ω * q ω) ^ (1 / 2 : ℝ) ∂ρ := by
    refine setLIntegral_congr_fun_ae hS ?_
    filter_upwards [(ae_restrict_iff' hS).1 hf_top] with ω hω_top hωS
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    rcases eq_or_ne (f ω) 0 with hf0 | hf0
    · simp [hf0]
    · have hhalf : f ω ^ (1 / 2 : ℝ) * f ω ^ (1 / 2 : ℝ) = f ω := by
        rw [← ENNReal.rpow_add _ _ hf0 (hω_top hωS)]
        norm_num
      calc
        f ω * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) =
            (f ω ^ (1 / 2 : ℝ) * f ω ^ (1 / 2 : ℝ)) *
              (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) := by
          rw [hhalf]
        _ = (f ω ^ (1 / 2 : ℝ) * p ω ^ (1 / 2 : ℝ)) *
              (f ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) := by ring
  have hCS := ENNReal.lintegral_mul_norm_pow_le (μ := ρ.restrict S)
    (hf_meas.mul hp_meas).aemeasurable (hf_meas.mul hq_meas).aemeasurable
    (p := 1 / 2) (q := 1 / 2) (by positivity) (by positivity) (by norm_num)
  have hP_int : ∫⁻ ω in S, f ω * p ω ∂ρ ≤ ∫⁻ ω, g ω ∂P := by
    calc
      ∫⁻ ω in S, f ω * p ω ∂ρ = ∫⁻ ω in S, (p * f) ω ∂ρ := by
        refine setLIntegral_congr_fun hS fun ω _ ↦ mul_comm _ _
      _ = ∫⁻ ω in S, f ω ∂P := by
        rw [← hP_wd, setLIntegral_withDensity_eq_setLIntegral_mul _ hp_meas hf_meas hS]
      _ = ∫⁻ ω in S, g ω ∂P := lintegral_congr_ae hf_ae_P
      _ ≤ ∫⁻ ω, g ω ∂P := setLIntegral_le_lintegral _ _
  have hQ_int : ∫⁻ ω in S, f ω * q ω ∂ρ ≤ ∫⁻ ω, g ω ∂Q := by
    calc
      ∫⁻ ω in S, f ω * q ω ∂ρ = ∫⁻ ω in S, (q * f) ω ∂ρ := by
        refine setLIntegral_congr_fun hS fun ω _ ↦ mul_comm _ _
      _ = ∫⁻ ω in S, f ω ∂Q := by
        rw [← hQ_wd, setLIntegral_withDensity_eq_setLIntegral_mul _ hq_meas hf_meas hS]
      _ = ∫⁻ ω in S, g ω ∂Q := lintegral_congr_ae hf_ae_Q
      _ ≤ ∫⁻ ω, g ω ∂Q := setLIntegral_le_lintegral _ _
  have h_prod_le :
      (∫⁻ ω in S, f ω * p ω ∂ρ) ^ (1 / 2 : ℝ) * (∫⁻ ω in S, f ω * q ω ∂ρ) ^ (1 / 2 : ℝ) ≤
        ((∫⁻ ω, g ω ∂P) * (∫⁻ ω, g ω ∂Q)) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (mul_le_mul' hP_int hQ_int) (by positivity)
  exact h_rewrite.trans_le (hCS.trans h_prod_le)

private lemma mad_quadratic_elementary {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hdb : d * b ≤ 2 * Real.sqrt (a ^ 2 + a * b)) :
    (1 / 5 : ℝ) * d ^ 2 * b ≤ a := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · linarith
  have hsq : (d * b) ^ 2 ≤ (2 * Real.sqrt (a ^ 2 + a * b)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hd0 hb) hdb 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have h_quad : d ^ 2 * b ^ 2 ≤ 4 * (a ^ 2 + a * b) := by linarith
  have ha_sq : a ^ 2 ≤ ((1 / 5 : ℝ) * d ^ 2 * b) ^ 2 :=
    pow_le_pow_left₀ ha hlt.le 2
  have hab : a * b < ((1 / 5 : ℝ) * d ^ 2 * b) * b :=
    mul_lt_mul_of_pos_right hlt hb_pos
  have hd_sq : d ^ 2 ≤ 1 := by nlinarith
  have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith [sq_nonneg d]
  have h_bound : 4 * (a ^ 2 + a * b) < d ^ 2 * b ^ 2 := by nlinarith [sq_nonneg b]
  linarith

/-- **Intermediate Hellinger–Cauchy–Schwarz MAD bound in `ℝ≥0∞`**: for probability measures
`P, Q`, any function `X : Ω → ℝ`, and `u, v : ℝ` such that `ω ↦ |X ω - u|` is `P`-a.e.
strongly measurable and `ω ↦ |X ω - v|` is `Q`-a.e. strongly measurable (with no integrability
hypotheses), `(1 - ehellingerSq P Q) * ENNReal.ofReal |u - v|` is bounded above by the sum of the
geometric means of the `P`- and `Q`-Lebesgue deviations at `u` and at `v`. -/
theorem ehellingerAffinity_mul_ofReal_abs_sub_le_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {u v : ℝ}
    (hXu : AEStronglyMeasurable (fun ω ↦ |X ω - u|) P)
    (hXv : AEStronglyMeasurable (fun ω ↦ |X ω - v|) Q) :
    (1 - ehellingerSq P Q) * ENNReal.ofReal |u - v| ≤
      ((∫⁻ ω, ENNReal.ofReal |X ω - u| ∂P) *
          (∫⁻ ω, ENNReal.ofReal |X ω - u| ∂Q)) ^ (1 / 2 : ℝ) +
        ((∫⁻ ω, ENNReal.ofReal |X ω - v| ∂P) *
          (∫⁻ ω, ENNReal.ofReal |X ω - v| ∂Q)) ^ (1 / 2 : ℝ) := by
  let ρ := P + Q
  let p := P.rnDeriv ρ
  let q := Q.rnDeriv ρ
  have hp_meas : Measurable p := Measure.measurable_rnDeriv P ρ
  have hq_meas : Measurable q := Measure.measurable_rnDeriv Q ρ
  have hP_ac : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_ac : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hP_wd : ρ.withDensity p = P := Measure.withDensity_rnDeriv_eq P ρ hP_ac
  have hQ_wd : ρ.withDensity q = Q := Measure.withDensity_rnDeriv_eq Q ρ hQ_ac
  have h_aff_eq_one_sub := ehellingerAffinity_eq_one_sub_ehellingerSq P Q
  have h_aff_int :
      ehellingerAffinity P Q = ∫⁻ ω, p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ) ∂ρ := by
    rw [ehellingerAffinity_def,
      hellingerIntegral_eq_lintegral_rnDeriv_mul hQ_ac (by norm_num) (by norm_num)]
    congr 1; ext ω; dsimp [p, q, ρ]; norm_num
  let S : Set Ω := {ω | 0 < p ω} ∩ {ω | 0 < q ω}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hp_meas).inter (measurableSet_lt measurable_const hq_meas)
  let fu : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |X ω - u|
  let fv : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |X ω - v|
  have hfu_ae : AEMeasurable fu P := hXu.aemeasurable.ennreal_ofReal
  have hfv_ae : AEMeasurable fv Q := hXv.aemeasurable.ennreal_ofReal
  let gu : Ω → ℝ≥0∞ := hfu_ae.mk fu
  let gv : Ω → ℝ≥0∞ := hfv_ae.mk fv
  have hgu_meas : Measurable gu := hfu_ae.measurable_mk
  have hgv_meas : Measurable gv := hfv_ae.measurable_mk
  have hgu_ae_P : fu =ᵐ[P] gu := hfu_ae.ae_eq_mk
  have hgv_ae_Q : fv =ᵐ[Q] gv := hfv_ae.ae_eq_mk
  have hgu_ae_ρ : ∀ᵐ ω ∂ρ, p ω ≠ 0 → fu ω = gu ω := by
    rw [← ae_withDensity_iff hp_meas, hP_wd]; exact hgu_ae_P
  have hgv_ae_ρ : ∀ᵐ ω ∂ρ, q ω ≠ 0 → fv ω = gv ω := by
    rw [← ae_withDensity_iff hq_meas, hQ_wd]; exact hgv_ae_Q
  have hgu_ae_ρS : ∀ᵐ ω ∂ρ.restrict S, fu ω = gu ω := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [hgu_ae_ρ] with ω hω hωS
    exact hω hωS.1.ne'
  have hgv_ae_ρS : ∀ᵐ ω ∂ρ.restrict S, fv ω = gv ω := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [hgv_ae_ρ] with ω hω hωS
    exact hω hωS.2.ne'
  have hgu_ae_PS : ∀ᵐ ω ∂P.restrict S, gu ω = fu ω :=
    (ae_restrict_of_ae hgu_ae_P).mono fun _ h ↦ h.symm
  have hgu_ae_QS : ∀ᵐ ω ∂Q.restrict S, gu ω = fu ω := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [hQ_ac.ae_le hgu_ae_ρ] with ω hω hωS
    exact (hω hωS.1.ne').symm
  have hgv_ae_QS : ∀ᵐ ω ∂Q.restrict S, gv ω = fv ω :=
    (ae_restrict_of_ae hgv_ae_Q).mono fun _ h ↦ h.symm
  have hgv_ae_PS : ∀ᵐ ω ∂P.restrict S, gv ω = fv ω := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [hP_ac.ae_le hgv_ae_ρ] with ω hω hωS
    exact (hω hωS.2.ne').symm
  have hgu_top : ∀ᵐ ω ∂ρ.restrict S, gu ω ≠ ⊤ := by
    filter_upwards [hgu_ae_ρS] with ω hω
    rw [← hω]
    exact ENNReal.ofReal_ne_top
  have hgv_top : ∀ᵐ ω ∂ρ.restrict S, gv ω ≠ ⊤ := by
    filter_upwards [hgv_ae_ρS] with ω hω
    rw [← hω]
    exact ENNReal.ofReal_ne_top
  have h_lhs_eq :
      (1 - ehellingerSq P Q) * ENNReal.ofReal |u - v| =
        ∫⁻ ω in S, ENNReal.ofReal |u - v| * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ := by
    rw [← h_aff_eq_one_sub, h_aff_int, mul_comm,
      ← lintegral_const_mul (ENNReal.ofReal |u - v|)
        (f := fun ω ↦ p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ))
        ((hp_meas.pow_const _).mul (hq_meas.pow_const _))]
    have h_off :
        ∫⁻ ω in Sᶜ, ENNReal.ofReal |u - v| * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ = 0 := by
      rw [setLIntegral_eq_zero_iff hS.compl
        (f := fun ω ↦ ENNReal.ofReal |u - v| * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)))
        (by fun_prop)]
      refine Filter.Eventually.of_forall fun ω hωSc ↦ ?_
      have h0 : p ω = 0 ∨ q ω = 0 := by
        by_contra hnot
        push Not at hnot
        exact hωSc ⟨pos_iff_ne_zero.2 hnot.1, pos_iff_ne_zero.2 hnot.2⟩
      rcases h0 with hp0 | hq0
      · simp [hp0]
      · simp [hq0]
    rw [← lintegral_add_compl (fun ω ↦ ENNReal.ofReal |u - v| *
        (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ))) hS, h_off, add_zero]
  have h_mono_tri :
      ∫⁻ ω in S, ENNReal.ofReal |u - v| * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ ≤
        ∫⁻ ω in S, (gu ω + gv ω) * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hgu_ae_ρS, hgv_ae_ρS] with ω hωu hωv
    gcongr
    rw [← hωu, ← hωv, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      |u - v| = |(X ω - v) - (X ω - u)| := by rw [show (X ω - v) - (X ω - u) = u - v by ring]
      _ ≤ |X ω - v| + |X ω - u| := abs_sub _ _
      _ = |X ω - u| + |X ω - v| := add_comm _ _
  have h_split :
      ∫⁻ ω in S, (gu ω + gv ω) * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ =
        (∫⁻ ω in S, gu ω * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ) +
          ∫⁻ ω in S, gv ω * (p ω ^ (1 / 2 : ℝ) * q ω ^ (1 / 2 : ℝ)) ∂ρ := by
    simp_rw [add_mul]
    exact lintegral_add_left
      (hgu_meas.mul ((hp_meas.pow_const _).mul (hq_meas.pow_const _))) _
  have h_branch_u := lintegral_mad_cauchy_schwarz_branch hgu_meas hS
    hgu_ae_PS hgu_ae_QS hgu_top
  have h_branch_v := lintegral_mad_cauchy_schwarz_branch hgv_meas hS
    hgv_ae_PS hgv_ae_QS hgv_top
  exact h_lhs_eq.trans_le (h_mono_tri.trans (h_split.trans_le (add_le_add h_branch_u h_branch_v)))

/-- **Hellinger MAD lower bound in `ℝ≥0∞`**: for probability measures `P, Q`, any function
`X : Ω → ℝ`, and `u, v : ℝ` such that `ω ↦ |X ω - u|` is `P`-a.e. strongly measurable and
`ω ↦ |X ω - v|` is `Q`-a.e. strongly measurable (with no integrability hypotheses),
`ENNReal.ofReal (1 / 5) * (1 - ehellingerSq P Q) ^ 2 * ENNReal.ofReal |u - v| ≤
  max (∫⁻ ω, ENNReal.ofReal |X ω - u| ∂P) (∫⁻ ω, ENNReal.ofReal |X ω - v| ∂Q)`. -/
theorem lintegral_abs_sub_mad_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {u v : ℝ}
    (hXu : AEStronglyMeasurable (fun ω ↦ |X ω - u|) P)
    (hXv : AEStronglyMeasurable (fun ω ↦ |X ω - v|) Q) :
    ENNReal.ofReal (1 / 5 : ℝ) * (1 - ehellingerSq P Q) ^ 2 * ENNReal.ofReal |u - v| ≤
      max (∫⁻ ω, ENNReal.ofReal |X ω - u| ∂P) (∫⁻ ω, ENNReal.ofReal |X ω - v| ∂Q) := by
  let EPu := ∫⁻ ω, ENNReal.ofReal |X ω - u| ∂P
  let EQv := ∫⁻ ω, ENNReal.ofReal |X ω - v| ∂Q
  by_cases htop : EPu = ⊤ ∨ EQv = ⊤
  · rcases htop with h | h
    · exact le_trans le_top (h ▸ le_max_left EPu EQv)
    · exact le_trans le_top (h ▸ le_max_right EPu EQv)
  push Not at htop
  have hEPu_top : EPu ≠ ⊤ := htop.1
  have hEQv_top : EQv ≠ ⊤ := htop.2
  have hQ_u_le : ∫⁻ ω, ENNReal.ofReal |X ω - u| ∂Q ≤ EQv + ENNReal.ofReal |u - v| := by
    calc
      ∫⁻ ω, ENNReal.ofReal |X ω - u| ∂Q ≤
          ∫⁻ ω, (ENNReal.ofReal |X ω - v| + ENNReal.ofReal |u - v|) ∂Q := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show X ω - u = (X ω - v) + (v - u) by ring, abs_sub_comm u v]
        exact abs_add_le _ _
      _ = EQv + ENNReal.ofReal |u - v| := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hP_v_le : ∫⁻ ω, ENNReal.ofReal |X ω - v| ∂P ≤ EPu + ENNReal.ofReal |u - v| := by
    calc
      ∫⁻ ω, ENNReal.ofReal |X ω - v| ∂P ≤
          ∫⁻ ω, (ENNReal.ofReal |X ω - u| + ENNReal.ofReal |u - v|) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show X ω - v = (X ω - u) + (u - v) by ring]
        exact abs_add_le _ _
      _ = EPu + ENNReal.ofReal |u - v| := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h_inter := ehellingerAffinity_mul_ofReal_abs_sub_le_lintegral hXu hXv
  let a := max EPu.toReal EQv.toReal
  have ha_nn : 0 ≤ a := le_max_of_le_left ENNReal.toReal_nonneg
  have h_max_top : max EPu EQv ≠ ⊤ := max_ne_top hEPu_top hEQv_top
  have h_max_toReal : (max EPu EQv).toReal = a := by
    rw [ENNReal.toReal_max hEPu_top hEQv_top]
  have h_branch_u_le :
      (EPu * ∫⁻ ω, ENNReal.ofReal |X ω - u| ∂Q) ^ (1 / 2 : ℝ) ≤
        (max EPu EQv * (max EPu EQv + ENNReal.ofReal |u - v|)) ^ (1 / 2 : ℝ) := by
    refine ENNReal.rpow_le_rpow (mul_le_mul' (le_max_left EPu EQv) ?_) (by positivity)
    refine hQ_u_le.trans ?_
    gcongr
    exact le_max_right EPu EQv
  have h_branch_v_le :
      ((∫⁻ ω, ENNReal.ofReal |X ω - v| ∂P) * EQv) ^ (1 / 2 : ℝ) ≤
        ((max EPu EQv + ENNReal.ofReal |u - v|) * max EPu EQv) ^ (1 / 2 : ℝ) := by
    refine ENNReal.rpow_le_rpow (mul_le_mul' ?_ (le_max_right EPu EQv)) (by positivity)
    refine hP_v_le.trans ?_
    gcongr
    exact le_max_left EPu EQv
  have h_rhs_le :
      (EPu * ∫⁻ ω, ENNReal.ofReal |X ω - u| ∂Q) ^ (1 / 2 : ℝ) +
          ((∫⁻ ω, ENNReal.ofReal |X ω - v| ∂P) * EQv) ^ (1 / 2 : ℝ) ≤
        2 * (max EPu EQv * (max EPu EQv + ENNReal.ofReal |u - v|)) ^ (1 / 2 : ℝ) := by
    calc
      (EPu * ∫⁻ ω, ENNReal.ofReal |X ω - u| ∂Q) ^ (1 / 2 : ℝ) +
          ((∫⁻ ω, ENNReal.ofReal |X ω - v| ∂P) * EQv) ^ (1 / 2 : ℝ) ≤
          (max EPu EQv * (max EPu EQv + ENNReal.ofReal |u - v|)) ^ (1 / 2 : ℝ) +
            ((max EPu EQv + ENNReal.ofReal |u - v|) * max EPu EQv) ^ (1 / 2 : ℝ) :=
        add_le_add h_branch_u_le h_branch_v_le
      _ = 2 * (max EPu EQv * (max EPu EQv + ENNReal.ofReal |u - v|)) ^ (1 / 2 : ℝ) := by
        rw [mul_comm (max EPu EQv + ENNReal.ofReal |u - v|) (max EPu EQv), two_mul]
  have h_comb :
      (1 - ehellingerSq P Q) * ENNReal.ofReal |u - v| ≤
        2 * (max EPu EQv * (max EPu EQv + ENNReal.ofReal |u - v|)) ^ (1 / 2 : ℝ) :=
    h_inter.trans h_rhs_le
  have h_prod_top :
      2 * (max EPu EQv * (max EPu EQv + ENNReal.ofReal |u - v|)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top h_max_top (ENNReal.add_ne_top.2 ⟨h_max_top, ENNReal.ofReal_ne_top⟩)))
  have h_real := ENNReal.toReal_mono h_prod_top h_comb
  obtain ⟨_, h1H_top, h1H_toReal, h1H_nn⟩ := one_sub_ehellingerSq_toReal_eq P Q
  rw [ENNReal.toReal_mul, h1H_toReal, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
    ENNReal.toReal_mul, ENNReal.toReal_add h_max_top ENNReal.ofReal_ne_top,
    h_max_toReal, ENNReal.toReal_ofReal (abs_nonneg _), ← Real.sqrt_eq_rpow] at h_real
  have h_real_ineq : (1 / 5 : ℝ) * (1 - sqHellingerDist P Q) ^ 2 * |u - v| ≤ a := by
    rw [show a * (a + |u - v|) = a ^ 2 + a * |u - v| by ring] at h_real
    exact mad_quadratic_elementary ha_nn (abs_nonneg _) h1H_nn
      (by linarith [sqHellingerDist_nonneg P Q]) h_real
  have h_enn :
      ENNReal.ofReal ((1 / 5 : ℝ) * (1 - sqHellingerDist P Q) ^ 2 * |u - v|) ≤ max EPu EQv := by
    rw [← ENNReal.ofReal_toReal h_max_top, h_max_toReal]
    exact ENNReal.ofReal_le_ofReal h_real_ineq
  refine le_trans (le_of_eq ?_) h_enn
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow h1H_nn, ← h1H_toReal, ENNReal.ofReal_toReal h1H_top]

/-- **Hellinger MAD lower bound in `ℝ≥0∞` for measurable functions**: specialization of
`lintegral_abs_sub_mad_lower_bound` requiring only `Measurable X` (no integrability). -/
theorem lintegral_abs_sub_mad_lower_bound_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hX : Measurable X) (u v : ℝ) :
    ENNReal.ofReal (1 / 5 : ℝ) * (1 - ehellingerSq P Q) ^ 2 * ENNReal.ofReal |u - v| ≤
      max (∫⁻ ω, ENNReal.ofReal |X ω - u| ∂P) (∫⁻ ω, ENNReal.ofReal |X ω - v| ∂Q) :=
  lintegral_abs_sub_mad_lower_bound
    (Measurable.aestronglyMeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))

/-- **Intermediate Hellinger–Cauchy–Schwarz MAD bound in `ℝ`**: for probability measures `P, Q`,
an integrable random variable `X` under both `P` and `Q`, and `u, v : ℝ`,
`(1 - sqHellingerDist P Q) * |u - v| ≤
  Real.sqrt ((∫ ω, |X ω - u| ∂P) * (∫ ω, |X ω - u| ∂Q)) +
    Real.sqrt ((∫ ω, |X ω - v| ∂P) * (∫ ω, |X ω - v| ∂Q))`. -/
theorem abs_sub_intermediate_bound
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : Integrable X P) (hXQ : Integrable X Q) (u v : ℝ) :
    (1 - sqHellingerDist P Q) * |u - v| ≤
      Real.sqrt ((∫ ω, |X ω - u| ∂P) * (∫ ω, |X ω - u| ∂Q)) +
        Real.sqrt ((∫ ω, |X ω - v| ∂P) * (∫ ω, |X ω - v| ∂Q)) := by
  have hXuP : Integrable (fun ω ↦ |X ω - u|) P := (hXP.sub (integrable_const u)).abs
  have hXuQ : Integrable (fun ω ↦ |X ω - u|) Q := (hXQ.sub (integrable_const u)).abs
  have hXvP : Integrable (fun ω ↦ |X ω - v|) P := (hXP.sub (integrable_const v)).abs
  have hXvQ : Integrable (fun ω ↦ |X ω - v|) Q := (hXQ.sub (integrable_const v)).abs
  have h_enn := ehellingerAffinity_mul_ofReal_abs_sub_le_lintegral
    hXuP.aestronglyMeasurable hXvQ.aestronglyMeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hXuP (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hXuQ (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hXvP (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hXvQ (ae_of_all _ fun _ ↦ abs_nonneg _)] at h_enn
  have hI1_nn : 0 ≤ ∫ ω, |X ω - u| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hI2_nn : 0 ≤ ∫ ω, |X ω - u| ∂Q := integral_nonneg fun _ ↦ abs_nonneg _
  have hI3_nn : 0 ≤ ∫ ω, |X ω - v| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hI4_nn : 0 ≤ ∫ ω, |X ω - v| ∂Q := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← ENNReal.ofReal_mul hI1_nn, ← ENNReal.ofReal_mul hI3_nn,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hI1_nn hI2_nn) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hI3_nn hI4_nn) (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h_enn
  obtain ⟨_, h1H_top, h1H_toReal, h1H_nn⟩ := one_sub_ehellingerSq_toReal_eq P Q
  rw [← ENNReal.ofReal_toReal h1H_top, h1H_toReal, ← ENNReal.ofReal_mul h1H_nn] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
    h_enn

/-- **Hellinger MAD lower bound in `ℝ`**: for probability measures `P, Q`, an integrable random
variable `X` under both `P` and `Q`, and any `u, v : ℝ`,
`(1 / 5 : ℝ) * (1 - sqHellingerDist P Q) ^ 2 * |u - v| ≤
  max (∫ ω, |X ω - u| ∂P) (∫ ω, |X ω - v| ∂Q)`. -/
theorem abs_sub_mad_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : Integrable X P) (hXQ : Integrable X Q) (u v : ℝ) :
    (1 / 5 : ℝ) * (1 - sqHellingerDist P Q) ^ 2 * |u - v| ≤
      max (∫ ω, |X ω - u| ∂P) (∫ ω, |X ω - v| ∂Q) := by
  have hXu : Integrable (fun ω ↦ |X ω - u|) P := (hXP.sub (integrable_const u)).abs
  have hXv : Integrable (fun ω ↦ |X ω - v|) Q := (hXQ.sub (integrable_const v)).abs
  have h_enn := lintegral_abs_sub_mad_lower_bound hXu.aestronglyMeasurable hXv.aestronglyMeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hXu (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hXv (ae_of_all _ fun _ ↦ abs_nonneg _)] at h_enn
  obtain ⟨_, h1H_top, h1H_toReal, h1H_nn⟩ := one_sub_ehellingerSq_toReal_eq P Q
  have h_lhs_eq :
      ENNReal.ofReal (1 / 5 : ℝ) * (1 - ehellingerSq P Q) ^ 2 * ENNReal.ofReal |u - v| =
        ENNReal.ofReal ((1 / 5 : ℝ) * (1 - sqHellingerDist P Q) ^ 2 * |u - v|) := by
    rw [← ENNReal.ofReal_toReal h1H_top, h1H_toReal, ← ENNReal.ofReal_pow h1H_nn,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have h_max_nn : 0 ≤ max (∫ ω, |X ω - u| ∂P) (∫ ω, |X ω - v| ∂Q) :=
    le_max_of_le_left (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [h_lhs_eq, ← ENNReal.ofReal_max] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff h_max_nn).1 h_enn

/-- **Attainment of the Hellinger MAD lower bound up to constant multiple**: when
`sqHellingerDist P Q < 1` and `X = v` almost surely under both `P` and `Q`, the maximum MAD equals
`|u - v|` while the prefactor `(1 / 5) * (1 - sqHellingerDist P Q) ^ 2` is strictly positive. -/
theorem abs_sub_mad_lower_bound_attainment
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hH : sqHellingerDist P Q < 1)
    {X : Ω → ℝ} {u v : ℝ}
    (hXP : X =ᵐ[P] fun _ ↦ v) (hXQ : X =ᵐ[Q] fun _ ↦ v) :
    max (∫ ω, |X ω - u| ∂P) (∫ ω, |X ω - v| ∂Q) = |u - v| ∧
      0 < (1 / 5 : ℝ) * (1 - sqHellingerDist P Q) ^ 2 := by
  have hP_int : ∫ ω, |X ω - u| ∂P = |u - v| := by
    have h_ae : (fun ω ↦ |X ω - u|) =ᵐ[P] fun _ ↦ |u - v| :=
      hXP.mono fun _ hω ↦ by simp [hω, abs_sub_comm]
    rw [integral_congr_ae h_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hQ_int : ∫ ω, |X ω - v| ∂Q = 0 := by
    have h_ae : (fun ω ↦ |X ω - v|) =ᵐ[Q] fun _ ↦ (0 : ℝ) :=
      hXQ.mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae h_ae, integral_const, probReal_univ, smul_eq_mul, mul_zero]
  have hpos_sub : 0 < 1 - sqHellingerDist P Q := sub_pos.mpr hH
  refine ⟨?_, by positivity⟩
  rw [hP_int, hQ_int, max_eq_left (abs_nonneg _)]

/-- **Mean-centered Hellinger MAD lower bound**: specialization of `abs_sub_mad_lower_bound` to
`u = ∫ ω, X ω ∂P` and `v = ∫ ω, X ω ∂Q`. -/
theorem mean_centered_mad_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hXP : Integrable X P) (hXQ : Integrable X Q) :
    (1 / 5 : ℝ) * (1 - sqHellingerDist P Q) ^ 2 * |∫ ω, X ω ∂P - ∫ ω, X ω ∂Q| ≤
      max (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) (∫ ω, |X ω - ∫ ω', X ω' ∂Q| ∂Q) :=
  abs_sub_mad_lower_bound hXP hXQ (∫ ω, X ω ∂P) (∫ ω, X ω ∂Q)

end AbstractMADBounds

end Papers.arxiv_2303_11706
