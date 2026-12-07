module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v3), https://arxiv.org/abs/2304.13754v3, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.LogisticErgodic
public import PaperLib.Dynamics.Interval.UnimodalMap
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Papers.arxiv_2304_13754.DoobEffectiveMap
public import Papers.arxiv_2304_13754.TentDoublingExamples
public import TauCeti.Probability.Distributions.Arcsine.PDF

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full Logistic Map: Unstable Period-2 Orbit and Arcsine Doob Conjugacy

Formalizes the period-2 orbit and Ulam–von Neumann / Doob coordinate conjugacy of the full
logistic map (`Dynamics.fullLogisticMap`) from Ricardo Gutiérrez, Adrián Canella-Ortiz, and
Carlos Pérez-Espigares, *Finding the effective dynamics to make rare events typical in chaotic
maps* (`arXiv:2304.13754v3`), under standard Lean axioms on canonical shared `TauCeti` and
`PaperLib` carriers:

1. **Unstable period-2 orbit (Fig. 2)**: $x_\pm^* = (5 \pm \sqrt{5}) / 8 \in (0, 1)$ with minimal
   period $2$ and two-step stability multiplier $(f^2)'(x_\pm^*) = -4$.
2. **Arcsine invariant density, ergodicity, and Ulam–von Neumann Doob conjugacy**: Identification
   of `densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal` with
   `TauCeti.Probability.arcsineMeasure` and `Dynamics.arcsineMeasure`, CDF `Dynamics.ulamInvMap`,
   Doob conjugacy `Dynamics.ulamVonNeumannMap` from `Dynamics.tentMap` to
   `Dynamics.fullLogisticMap`, measure preservation and ergodicity, period-2 stability
   preservation under smooth Doob effective maps (instantiated concretely on
   `doublingRightEigen (-1)`), and exact window-indicator expectation `logisticPeriodTwoIndicator`.

## Main declarations

* `Papers.arxiv_2304_13754.logisticPeriodTwoMinus`,
  `Papers.arxiv_2304_13754.logisticPeriodTwoPlus`,
  `Papers.arxiv_2304_13754.minimalPeriod_fullLogisticMap_periodTwoMinus`,
  `Papers.arxiv_2304_13754.minimalPeriod_fullLogisticMap_periodTwoPlus`,
  `Papers.arxiv_2304_13754.hasDerivAt_fullLogisticMap`,
  `Papers.arxiv_2304_13754.hasDerivAt_iterate_two_fullLogisticMap_periodTwoMinus`,
  `Papers.arxiv_2304_13754.hasDerivAt_iterate_two_fullLogisticMap_periodTwoPlus`
* `Papers.arxiv_2304_13754.isIntervalProbDensity_arcsinePDFReal`,
  `Papers.arxiv_2304_13754.densityMeasure_arcsinePDFReal_eq_arcsineMeasure`,
  `Papers.arxiv_2304_13754.cdf_arcsinePDFReal_eq`,
  `Papers.arxiv_2304_13754.cdf_arcsineMeasure_eq_ulamInvMap`,
  `Papers.arxiv_2304_13754.cdfConjugacy_tent_arcsine_eq_ulamVonNeumann`,
  `Papers.arxiv_2304_13754.arcsineMeasure_eq_dynamicsArcsineMeasure`,
  `Papers.arxiv_2304_13754.doobEffectiveMap_tent_arcsine_eq_fullLogistic`,
  `Papers.arxiv_2304_13754.measurePreserving_fullLogisticMap_arcsineMeasure`,
  `Papers.arxiv_2304_13754.ergodic_fullLogisticMap_tauCeti_arcsineMeasure`,
  `Papers.arxiv_2304_13754.ergodic_tentMap_unitInterval`,
  `Papers.arxiv_2304_13754.doobEffectiveMap_fullLogisticMap_periodTwo`,
  `Papers.arxiv_2304_13754.doobEffectiveMap_fullLogisticMap_periodTwo_doublingRightEigen`,
  `Papers.arxiv_2304_13754.logisticPeriodTwoIndicator`,
  `Papers.arxiv_2304_13754.integral_logisticPeriodTwoIndicator_arcsineMeasure`

## Source correspondence

* Main text lines 80, 107–110 and Fig. 2 in
  `LDs_chaotic_arXiv_vdef.tex` (`arXiv:2304.13754v3`).

## Formalization Notes

None in this module; see `Papers.arxiv_2304_13754.LogisticLyapunovDPT` for the Lyapunov
cut-off analysis at $s \ge 1$.
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Full logistic map unstable period-2 orbit -/

section LogisticPeriodTwo

/-- Lower point $x_-^* = (5 - \sqrt{5})/8$ of the period-$2$ orbit of `Dynamics.fullLogisticMap`. -/
noncomputable def logisticPeriodTwoMinus : ℝ := (5 - Real.sqrt 5) / 8

/-- Definitional value of `logisticPeriodTwoMinus`. -/
theorem logisticPeriodTwoMinus_def : logisticPeriodTwoMinus = (5 - Real.sqrt 5) / 8 := by rfl

/-- Upper point $x_+^* = (5 + \sqrt{5})/8$ of the period-$2$ orbit of `Dynamics.fullLogisticMap`. -/
noncomputable def logisticPeriodTwoPlus : ℝ := (5 + Real.sqrt 5) / 8

/-- Definitional value of `logisticPeriodTwoPlus`. -/
theorem logisticPeriodTwoPlus_def : logisticPeriodTwoPlus = (5 + Real.sqrt 5) / 8 := by rfl

private lemma sqrt_five_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 5 / 2 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Both points of the period-$2$ orbit lie strictly inside $(0, 1)$, with $x_-^* < x_+^*$. -/
theorem logisticPeriodTwo_mem_Ioo :
    logisticPeriodTwoMinus ∈ Set.Ioo (0 : ℝ) 1 ∧ logisticPeriodTwoPlus ∈ Set.Ioo (0 : ℝ) 1 ∧
      logisticPeriodTwoMinus < logisticPeriodTwoPlus := by
  obtain ⟨h1, h2⟩ := sqrt_five_bounds; rw [logisticPeriodTwoMinus_def, logisticPeriodTwoPlus_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

/-- `Dynamics.fullLogisticMap` maps $x_-^*$ to $x_+^*$. -/
theorem fullLogisticMap_periodTwoMinus_eq :
    Dynamics.fullLogisticMap logisticPeriodTwoMinus = logisticPeriodTwoPlus := by
  rw [Dynamics.fullLogisticMap_apply, logisticPeriodTwoMinus_def, logisticPeriodTwoPlus_def]
  linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 16

/-- `Dynamics.fullLogisticMap` maps $x_+^*$ to $x_-^*$. -/
theorem fullLogisticMap_periodTwoPlus_eq :
    Dynamics.fullLogisticMap logisticPeriodTwoPlus = logisticPeriodTwoMinus := by
  rw [Dynamics.fullLogisticMap_apply, logisticPeriodTwoMinus_def, logisticPeriodTwoPlus_def]
  linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 16

private lemma minimalPeriod_two_of_swap {f : ℝ → ℝ} {x y : ℝ}
    (hxy : f x = y) (hyx : f y = x) (hne : x ≠ y) : Function.minimalPeriod f x = 2 := by
  have hp : Function.IsPeriodicPt f 2 x := by change f (f x) = x; rw [hxy, hyx]
  have hne1 : Function.minimalPeriod f x ≠ 1 := by
    rw [Ne, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt, hxy]; exact hne.symm
  have := hp.minimalPeriod_pos (by decide); have := hp.minimalPeriod_le (by decide); omega

/-- $x_-^* = (5 - \sqrt{5})/8$ has minimal period $2$ under `Dynamics.fullLogisticMap`. -/
theorem minimalPeriod_fullLogisticMap_periodTwoMinus :
    Function.minimalPeriod Dynamics.fullLogisticMap logisticPeriodTwoMinus = 2 :=
  minimalPeriod_two_of_swap fullLogisticMap_periodTwoMinus_eq fullLogisticMap_periodTwoPlus_eq
    logisticPeriodTwo_mem_Ioo.2.2.ne

/-- $x_+^* = (5 + \sqrt{5})/8$ has minimal period $2$ under `Dynamics.fullLogisticMap`. -/
theorem minimalPeriod_fullLogisticMap_periodTwoPlus :
    Function.minimalPeriod Dynamics.fullLogisticMap logisticPeriodTwoPlus = 2 :=
  minimalPeriod_two_of_swap fullLogisticMap_periodTwoPlus_eq fullLogisticMap_periodTwoMinus_eq
    logisticPeriodTwo_mem_Ioo.2.2.ne'

/-- Pointwise derivative $f'(x) = 4(1 - 2x)$ of `Dynamics.fullLogisticMap`. -/
theorem hasDerivAt_fullLogisticMap (x : ℝ) :
    HasDerivAt Dynamics.fullLogisticMap (4 * (1 - 2 * x)) x := by
  rw [Dynamics.fullLogisticMap_def, Dynamics.logisticMap_def]
  exact (((hasDerivAt_id x).const_mul 4).mul
    ((hasDerivAt_id x).const_sub 1)).congr_deriv (by simp; ring)

private lemma hasDerivAt_iter2_logistic {x y : ℝ} (hxy : Dynamics.fullLogisticMap x = y) :
    HasDerivAt (Dynamics.fullLogisticMap^[2]) ((4 * (1 - 2 * y)) * (4 * (1 - 2 * x))) x :=
  (hxy ▸ hasDerivAt_fullLogisticMap y : HasDerivAt _ _ (Dynamics.fullLogisticMap x)).comp x
    (hasDerivAt_fullLogisticMap x)

/-- Two-step stability multiplier $(f^2)'(x_-^*) = -4$ at $x_-^*$. -/
theorem hasDerivAt_iterate_two_fullLogisticMap_periodTwoMinus :
    HasDerivAt (Dynamics.fullLogisticMap^[2]) (-4) logisticPeriodTwoMinus :=
  (hasDerivAt_iter2_logistic fullLogisticMap_periodTwoMinus_eq).congr_deriv (by
    rw [logisticPeriodTwoMinus_def, logisticPeriodTwoPlus_def]
    linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)))

/-- Two-step stability multiplier $(f^2)'(x_+^*) = -4$ at $x_+^*$. -/
theorem hasDerivAt_iterate_two_fullLogisticMap_periodTwoPlus :
    HasDerivAt (Dynamics.fullLogisticMap^[2]) (-4) logisticPeriodTwoPlus :=
  (hasDerivAt_iter2_logistic fullLogisticMap_periodTwoPlus_eq).congr_deriv (by
    rw [logisticPeriodTwoMinus_def, logisticPeriodTwoPlus_def]
    linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)))

end LogisticPeriodTwo

/-! ### Section 2: Canonical arcsine density, Ulam–von Neumann conjugacy, and period-2 stability -/

section ArcsineAndUlamVonNeumann

/-- `TauCeti.Probability.arcsinePDFReal` satisfies `IsIntervalProbDensity 0 1`. -/
theorem isIntervalProbDensity_arcsinePDFReal :
    IsIntervalProbDensity 0 1 TauCeti.Probability.arcsinePDFReal := by
  let g : ℝ → ℝ := fun x ↦ Real.pi⁻¹ * (1 / Real.sqrt ((x - 0) * (1 - x)))
  have hae : ∀ x ∈ Set.Ioo (0 : ℝ) 1, TauCeti.Probability.arcsinePDFReal x = g x := fun x hx ↦ by
    rw [TauCeti.Probability.arcsinePDFReal_of_mem hx]; simp [g, mul_comm]
  refine isIntervalProbDensity_iff.mpr ⟨zero_lt_one,
    fun x hx ↦ (TauCeti.Probability.arcsinePDFReal_pos_iff x).mpr hx,
    ((integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mp ((TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub
      (a := 0) (b := 1)).const_mul _))).congr_fun_ae (by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact .symm ((ae_restrict_mem measurableSet_Ioo).mono hae)), by
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [g, intervalIntegral.integral_const_mul,
      TauCeti.integral_one_div_sqrt_mul_sub_mul_sub zero_lt_one, inv_mul_cancel₀ Real.pi_ne_zero]⟩

/-- `densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal` equals
`TauCeti.Probability.arcsineMeasure`. -/
theorem densityMeasure_arcsinePDFReal_eq_arcsineMeasure :
    densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal = TauCeti.Probability.arcsineMeasure := by
  rw [densityMeasure_def, TauCeti.Probability.arcsineMeasure_eq_withDensity]
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    show (fun x ↦ ENNReal.ofReal (TauCeti.Probability.arcsinePDFReal x)) =
      TauCeti.Probability.arcsinePDF from funext fun x ↦
      (TauCeti.Probability.arcsinePDF_eq_ofReal x).symm]
  conv_rhs => rw [← inter_union_sdiff s (Set.Icc (0 : ℝ) 1),
    lintegral_union (hs.diff measurableSet_Icc) disjoint_sdiff_inter.symm,
    setLIntegral_eq_zero (hs.diff measurableSet_Icc) (fun x hx ↦ by
      change TauCeti.Probability.arcsinePDF x = 0
      rw [TauCeti.Probability.arcsinePDF_eq_ofReal, TauCeti.Probability.arcsinePDFReal_of_notMem
        fun hm ↦ hx.2 (Ioo_subset_Icc_self hm), ENNReal.ofReal_zero]), add_zero]

/-- On $[0, 1]$, the CDF of `densityMeasure 0 1 arcsinePDFReal` equals `Dynamics.ulamInvMap`. -/
theorem cdf_arcsinePDFReal_eq {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf (densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal) y =
      Dynamics.ulamInvMap y := by
  rw [isIntervalProbDensity_arcsinePDFReal.cdf_eq_intervalIntegral hy,
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      (F := Dynamics.ulamInvMap) hy.1 (by rw [Dynamics.ulamInvMap_def]; fun_prop)
      (fun x hx ↦ by
        have hx1 : x < 1 := hx.2.trans_le hy.2
        have hd := ((Real.hasDerivAt_arcsin (by linarith [Real.sqrt_nonneg x])
          ((Real.sqrt_lt_sqrt hx.1.le hx1).trans_eq Real.sqrt_one).ne).comp x
          (Real.hasDerivAt_sqrt hx.1.ne')).const_mul (2 / Real.pi)
        rw [Dynamics.ulamInvMap_def]; refine hd.congr_deriv ?_
        rw [Real.sq_sqrt hx.1.le, TauCeti.Probability.arcsinePDFReal_of_mem ⟨hx.1, hx1⟩]
        have hden := (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx1))).ne'
        field_simp [Real.pi_ne_zero, hden]
        rw [Real.sqrt_mul hx.1.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hx.1).ne'])
      fun x _ ↦ TauCeti.Probability.arcsinePDFReal_nonneg x]
  simp [Dynamics.ulamInvMap_apply]

/-- On $[0, 1]$, the CDF of `TauCeti.Probability.arcsineMeasure` equals `Dynamics.ulamInvMap`. -/
theorem cdf_arcsineMeasure_eq_ulamInvMap {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf TauCeti.Probability.arcsineMeasure y = Dynamics.ulamInvMap y := by
  rw [← densityMeasure_arcsinePDFReal_eq_arcsineMeasure, cdf_arcsinePDFReal_eq hy]

/-- On $[0, 1]$, the Doob conjugacy from uniform to arcsine density equals
`Dynamics.ulamVonNeumannMap`. -/
theorem cdfConjugacy_tent_arcsine_eq_ulamVonNeumann {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cdfConjugacy 0 1 0 1 (fun _ ↦ 1) TauCeti.Probability.arcsinePDFReal u =
      Dynamics.ulamVonNeumannMap u := by
  have h₁ := isIntervalProbDensity_tentUniform; have h₂ := isIntervalProbDensity_arcsinePDFReal
  have humem := Dynamics.mapsTo_ulamVonNeumannMap_unitInterval hu
  apply h₂.strictMonoOn_cdf.injOn (cdfConjugacy_mem_Icc h₁ h₂ u) humem
  rw [cdf_cdfConjugacy h₁ h₂ u hu, cdf_tentUniform_eq hu, cdf_arcsinePDFReal_eq humem,
    Dynamics.ulamInvMap_ulamVonNeumannMap hu]

/-- On $[0, 1]$, the inverse Doob conjugacy from arcsine to uniform density equals
`Dynamics.ulamInvMap`. -/
theorem cdfConjugacy_arcsine_tent_eq_ulamInvMap {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    cdfConjugacy 0 1 0 1 TauCeti.Probability.arcsinePDFReal (fun _ ↦ 1) y =
      Dynamics.ulamInvMap y := by
  have h₁ := isIntervalProbDensity_tentUniform; have h₂ := isIntervalProbDensity_arcsinePDFReal
  rw [← cdf_tentUniform_eq (cdfConjugacy_mem_Icc h₂ h₁ y), cdf_cdfConjugacy h₂ h₁ y hy,
    cdf_arcsinePDFReal_eq hy]

/-- `TauCeti.Probability.arcsineMeasure` coincides with `Dynamics.arcsineMeasure`. -/
theorem arcsineMeasure_eq_dynamicsArcsineMeasure :
    TauCeti.Probability.arcsineMeasure = Dynamics.arcsineMeasure :=
  Dynamics.arcsineMeasure_eq_tauCeti.symm

/-- `densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal` equals `Dynamics.arcsineMeasure`. -/
theorem densityMeasure_arcsinePDFReal_eq_dynamicsArcsineMeasure :
    densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal = Dynamics.arcsineMeasure :=
  densityMeasure_arcsinePDFReal_eq_arcsineMeasure.trans arcsineMeasure_eq_dynamicsArcsineMeasure

/-- On $[0, 1]$, the Doob effective map of `Dynamics.tentMap` with arcsine target is
`Dynamics.fullLogisticMap`. -/
theorem doobEffectiveMap_tent_arcsine_eq_fullLogistic {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    doobEffectiveMap Dynamics.tentMap 0 1 0 1 (fun _ ↦ 1)
        TauCeti.Probability.arcsinePDFReal y = Dynamics.fullLogisticMap y := by
  have h₁ := isIntervalProbDensity_tentUniform; have h₂ := isIntervalProbDensity_arcsinePDFReal
  have hu := cdfConjugacy_mem_Icc h₂ h₁ y
  have hy_eq : Dynamics.ulamVonNeumannMap
      (cdfConjugacy 0 1 0 1 TauCeti.Probability.arcsinePDFReal (fun _ ↦ 1) y) = y := by
    rw [← cdfConjugacy_tent_arcsine_eq_ulamVonNeumann hu]; exact cdfConjugacy_right_inv h₁ h₂ y hy
  rw [doobEffectiveMap_apply, cdfConjugacy_tent_arcsine_eq_ulamVonNeumann
    (Dynamics.mapsTo_tentMap_Icc hu), Dynamics.ulamVonNeumannMap_tentMap, hy_eq]

/-- `Dynamics.fullLogisticMap` preserves `TauCeti.Probability.arcsineMeasure`. -/
theorem measurePreserving_fullLogisticMap_arcsineMeasure :
    MeasureTheory.MeasurePreserving Dynamics.fullLogisticMap
      TauCeti.Probability.arcsineMeasure TauCeti.Probability.arcsineMeasure := by
  rw [← densityMeasure_arcsinePDFReal_eq_arcsineMeasure]
  refine (measurePreserving_doobEffectiveMap isIntervalProbDensity_tentUniform
    isIntervalProbDensity_arcsinePDFReal measurePreserving_tentMap_unitInterval).congr
    Dynamics.continuous_fullLogisticMap.measurable ?_
  filter_upwards [ae_mem_Icc_densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal] with y hy
  exact doobEffectiveMap_tent_arcsine_eq_fullLogistic hy

/-- `Dynamics.fullLogisticMap` is ergodic with respect to `TauCeti.Probability.arcsineMeasure`. -/
theorem ergodic_fullLogisticMap_tauCeti_arcsineMeasure :
    Ergodic Dynamics.fullLogisticMap TauCeti.Probability.arcsineMeasure := by
  rw [arcsineMeasure_eq_dynamicsArcsineMeasure]
  exact Dynamics.ergodic_fullLogisticMap_arcsineMeasure

/-- `Dynamics.tentMap` is ergodic with respect to `densityMeasure 0 1 (fun _ ↦ 1)` via
`ergodic_doobEffectiveMap_iff`. -/
theorem ergodic_tentMap_unitInterval :
    Ergodic Dynamics.tentMap (densityMeasure 0 1 (fun _ ↦ 1)) := by
  refine (ergodic_doobEffectiveMap_iff isIntervalProbDensity_tentUniform
    isIntervalProbDensity_arcsinePDFReal Dynamics.mapsTo_tentMap_Icc
    Dynamics.continuous_tentMap.measurable).mp ?_
  have hae : Dynamics.fullLogisticMap =ᵐ[densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal]
      doobEffectiveMap Dynamics.tentMap 0 1 0 1 (fun _ ↦ 1)
        TauCeti.Probability.arcsinePDFReal :=
    (ae_mem_Icc_densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal).mono fun _ hy ↦
      (doobEffectiveMap_tent_arcsine_eq_fullLogistic hy).symm
  have hmp : MeasurePreserving
      (doobEffectiveMap Dynamics.tentMap 0 1 0 1 (fun _ ↦ 1) TauCeti.Probability.arcsinePDFReal)
      (densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal)
      (densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal) :=
    measurePreserving_doobEffectiveMap isIntervalProbDensity_tentUniform
      isIntervalProbDensity_arcsinePDFReal measurePreserving_tentMap_unitInterval
  have herg : Ergodic Dynamics.fullLogisticMap
      (densityMeasure 0 1 TauCeti.Probability.arcsinePDFReal) := by
    rw [densityMeasure_arcsinePDFReal_eq_dynamicsArcsineMeasure]
    exact Dynamics.ergodic_fullLogisticMap_arcsineMeasure
  exact Ergodic.of_preimage_eq hmp fun s hs hsinv ↦ herg.aeconst_set hs.nullMeasurableSet
    (by
      filter_upwards [hae] with y hy
      change Dynamics.fullLogisticMap y ∈ s ↔ y ∈ s
      rw [hy]
      exact Set.ext_iff.mp hsinv y)

/-- Any smooth target Doob density preserves minimal period $2$ and multiplier $-4$ of
$\{x_-^*, x_+^*\}$. -/
theorem doobEffectiveMap_fullLogisticMap_periodTwo {aD bD : ℝ} {ρD : ℝ → ℝ}
    (hρD : IsIntervalProbDensity aD bD ρD)
    (hcontMinus : ContinuousAt ρD
      (cdfConjugacy 0 1 aD bD TauCeti.Probability.arcsinePDFReal ρD logisticPeriodTwoMinus))
    (hcontPlus : ContinuousAt ρD
      (cdfConjugacy 0 1 aD bD TauCeti.Probability.arcsinePDFReal ρD logisticPeriodTwoPlus)) :
    let γ := cdfConjugacy 0 1 aD bD TauCeti.Probability.arcsinePDFReal ρD
    let fD := doobEffectiveMap Dynamics.fullLogisticMap 0 1 aD bD
      TauCeti.Probability.arcsinePDFReal ρD
    Function.minimalPeriod fD (γ logisticPeriodTwoMinus) = 2 ∧
      Function.minimalPeriod fD (γ logisticPeriodTwoPlus) = 2 ∧
      HasDerivAt (fD^[2]) (-4) (γ logisticPeriodTwoMinus) ∧
      HasDerivAt (fD^[2]) (-4) (γ logisticPeriodTwoPlus) := by
  have hρ := isIntervalProbDensity_arcsinePDFReal
  have hf := Dynamics.mapsTo_fullLogisticMap_unitInterval
  obtain ⟨hxM, hxP, _⟩ := logisticPeriodTwo_mem_Ioo
  let γ := cdfConjugacy 0 1 aD bD TauCeti.Probability.arcsinePDFReal ρD
  let fD := doobEffectiveMap Dynamics.fullLogisticMap 0 1 aD bD
    TauCeti.Probability.arcsinePDFReal ρD
  have hpt : ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → Dynamics.fullLogisticMap x = y →
      Dynamics.fullLogisticMap y = x → Function.minimalPeriod Dynamics.fullLogisticMap x = 2 →
      HasDerivAt (Dynamics.fullLogisticMap^[2]) (-4) x → ContinuousAt ρD (γ x) →
      Function.minimalPeriod fD (γ x) = 2 ∧ HasDerivAt (fD^[2]) (-4) (γ x) :=
    fun {x _} hx hxy hyx hm hdx hcx ↦ by
      have hca : ContinuousAt TauCeti.Probability.arcsinePDFReal x :=
        ((by fun_prop (disch := exact (mul_pos Real.pi_pos
          (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2)))).ne') :
            ContinuousAt (fun z : ℝ ↦ 1 / (Real.pi * Real.sqrt (z * (1 - z)))) x).congr
          (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun _ hz ↦
            (TauCeti.Probability.arcsinePDFReal_of_mem hz).symm))
      refine ⟨minimalPeriod_doobEffectiveMap hρ hρD hf ⟨hx.1.le, hx.2.le⟩ ▸ hm,
        hasDerivAt_iterate_doobEffectiveMap_of_isPeriodicPt hρ hρD hx
          (by change Dynamics.fullLogisticMap (Dynamics.fullLogisticMap _) = _; rw [hxy, hyx])
          hf hdx (hasDerivAt_cdfConjugacy hρ hρD hx hca hcx)
          (div_ne_zero (hρ.pos hx).ne' (hρD.pos (cdfConjugacy_mem_Ioo hρ hρD hx)).ne')⟩
  have hM := hpt hxM fullLogisticMap_periodTwoMinus_eq fullLogisticMap_periodTwoPlus_eq
    minimalPeriod_fullLogisticMap_periodTwoMinus
    hasDerivAt_iterate_two_fullLogisticMap_periodTwoMinus hcontMinus
  have hP := hpt hxP fullLogisticMap_periodTwoPlus_eq fullLogisticMap_periodTwoMinus_eq
    minimalPeriod_fullLogisticMap_periodTwoPlus
    hasDerivAt_iterate_two_fullLogisticMap_periodTwoPlus hcontPlus
  exact ⟨hM.1, hP.1, hM.2, hP.2⟩

/-- Non-vacuous smooth-density instantiation of `doobEffectiveMap_fullLogisticMap_periodTwo` on
the tilted doubling right eigenfunction `doublingRightEigen (-1)`: the transformed points
$\gamma(x_\pm^*) \in (0, 1)$ retain minimal period $2$ and two-step derivative $-4$ under the
Doob effective logistic map. -/
theorem doobEffectiveMap_fullLogisticMap_periodTwo_doublingRightEigen :
    let γ := cdfConjugacy 0 1 0 1 TauCeti.Probability.arcsinePDFReal (doublingRightEigen (-1))
    let fD := doobEffectiveMap Dynamics.fullLogisticMap 0 1 0 1
      TauCeti.Probability.arcsinePDFReal (doublingRightEigen (-1))
    γ logisticPeriodTwoMinus ∈ Set.Ioo (0 : ℝ) 1 ∧
      γ logisticPeriodTwoPlus ∈ Set.Ioo (0 : ℝ) 1 ∧
      Function.minimalPeriod fD (γ logisticPeriodTwoMinus) = 2 ∧
      Function.minimalPeriod fD (γ logisticPeriodTwoPlus) = 2 ∧
      HasDerivAt (fD^[2]) (-4) (γ logisticPeriodTwoMinus) ∧
      HasDerivAt (fD^[2]) (-4) (γ logisticPeriodTwoPlus) := by
  have hρ := isIntervalProbDensity_arcsinePDFReal
  have hρD := isIntervalProbDensity_doublingRightEigen (-1)
  obtain ⟨hM_mem, hP_mem, _⟩ := logisticPeriodTwo_mem_Ioo
  exact ⟨cdfConjugacy_mem_Ioo hρ hρD hM_mem, cdfConjugacy_mem_Ioo hρ hρD hP_mem,
    doobEffectiveMap_fullLogisticMap_periodTwo hρD (continuous_doublingRightEigen (-1)).continuousAt
      (continuous_doublingRightEigen (-1)).continuousAt⟩

/-- Symmetric width-$0.05$ window indicator around $\{x_-^*, x_+^*\}$. -/
noncomputable def logisticPeriodTwoIndicator (x : ℝ) : ℝ :=
  (Set.Icc (logisticPeriodTwoMinus - 1 / 40) (logisticPeriodTwoMinus + 1 / 40)).indicator
      (fun _ ↦ (1 : ℝ)) x +
    (Set.Icc (logisticPeriodTwoPlus - 1 / 40) (logisticPeriodTwoPlus + 1 / 40)).indicator
      (fun _ ↦ (1 : ℝ)) x

/-- Unapplied definitional equation for `logisticPeriodTwoIndicator`. -/
theorem logisticPeriodTwoIndicator_def :
    logisticPeriodTwoIndicator = fun x ↦
      (Set.Icc (logisticPeriodTwoMinus - 1 / 40) (logisticPeriodTwoMinus + 1 / 40)).indicator
          (fun _ ↦ (1 : ℝ)) x +
        (Set.Icc (logisticPeriodTwoPlus - 1 / 40) (logisticPeriodTwoPlus + 1 / 40)).indicator
          (fun _ ↦ (1 : ℝ)) x := by rfl

/-- Pointwise evaluation of `logisticPeriodTwoIndicator`. -/
@[simp] theorem logisticPeriodTwoIndicator_apply (x : ℝ) :
    logisticPeriodTwoIndicator x =
      (Set.Icc (logisticPeriodTwoMinus - 1 / 40) (logisticPeriodTwoMinus + 1 / 40)).indicator
          (fun _ ↦ (1 : ℝ)) x +
        (Set.Icc (logisticPeriodTwoPlus - 1 / 40) (logisticPeriodTwoPlus + 1 / 40)).indicator
          (fun _ ↦ (1 : ℝ)) x := by rfl

/-- Exact arcsine expectation of `logisticPeriodTwoIndicator` in terms of `Dynamics.ulamInvMap`. -/
theorem integral_logisticPeriodTwoIndicator_arcsineMeasure :
    ∫ x, logisticPeriodTwoIndicator x ∂TauCeti.Probability.arcsineMeasure =
      (Dynamics.ulamInvMap (logisticPeriodTwoMinus + 1 / 40) -
          Dynamics.ulamInvMap (logisticPeriodTwoMinus - 1 / 40)) +
        (Dynamics.ulamInvMap (logisticPeriodTwoPlus + 1 / 40) -
          Dynamics.ulamInvMap (logisticPeriodTwoPlus - 1 / 40)) := by
  have hind : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      ∫ x, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) x ∂TauCeti.Probability.arcsineMeasure =
        Dynamics.ulamInvMap b - Dynamics.ulamInvMap a := fun {a b} ha hb hab ↦ by
    let μ := TauCeti.Probability.arcsineMeasure
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    change μ.real (Set.Icc a b) = _
    rw [show μ.real (Set.Icc a b) = μ.real (Set.Ioc a b) by
        simp only [Measure.real_def, measure_congr (Ioc_ae_eq_Icc (μ := μ))],
      show Set.Ioc a b = Set.Iic b \ Set.Iic a by ext x; simp,
      measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real,
      ← ProbabilityTheory.cdf_eq_real, cdf_arcsineMeasure_eq_ulamInvMap hb,
      cdf_arcsineMeasure_eq_ulamInvMap ha]
  obtain ⟨h1, h2⟩ := sqrt_five_bounds
  rw [logisticPeriodTwoIndicator_def,
    integral_add ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Icc),
    hind (by rw [logisticPeriodTwoMinus_def]; exact ⟨by linarith, by linarith⟩)
      (by rw [logisticPeriodTwoMinus_def]; exact ⟨by linarith, by linarith⟩) (by linarith),
    hind (by rw [logisticPeriodTwoPlus_def]; exact ⟨by linarith, by linarith⟩)
      (by rw [logisticPeriodTwoPlus_def]; exact ⟨by linarith, by linarith⟩) (by linarith)]

end ArcsineAndUlamVonNeumann

end Papers.arxiv_2304_13754
