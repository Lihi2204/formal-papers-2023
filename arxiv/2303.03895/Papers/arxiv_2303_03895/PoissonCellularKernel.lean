module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2303_03895.StochasticTools
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Cellular Link-Distance Measures, Conditional Kernel, and Marked PPP Reductions

This module formalizes the spatial distance laws and marked Poisson point process (PPP) intensity
measure for uplink Poisson cellular networks under Frame Slotted ALOHA, together with general
radial-mark and power-control variable-substitution reductions, proved under standard Lean axioms.

## Main declarations

- `voronoiSensorPDF`, `voronoiSensorMeasure`, `isProbabilityMeasure_voronoiSensorMeasure`,
  `lintegral_voronoiSensorMeasure_eq_exp_lintegral`, `integrable_voronoiSensorMeasure_iff`,
  `integral_voronoiSensorMeasure_eq_exp_integral`: approximate Voronoi cell serving-distance law.
- `condSensorPDF`, `condSensorKernel`, `isMarkovKernel_condSensorKernel`,
  `cellularMarkedIntensity`, `sigmaFinite_cellularMarkedIntensity`,
  `cellularMarkedIntensity_compl_pos_eq_zero`, `ae_cellularMarkedIntensity_pos`: conditional
  serving-distance Markov kernel and marked PPP intensity measure.
- `lintegral_cellular_radial_reduction`, `integrable_cellular_radial_iff`,
  `integral_cellular_radial_reduction`, `lintegral_cellular_cond_reduction`,
  `integrable_cellular_cond_iff`, `integral_cellular_cond_reduction`: general two-dimensional
  polar-and-mark substitution identities mapping `Plane × ℝ` to `(0, ∞) × (0, 1)`.

## Source correspondence

- Voronoi serving-distance density, conditional kernel, and substitution in Section V-A–V-B and
  Appendix F of `arXiv:2303.03895v1`.

## Formalization Notes

None in this module (note that in Appendix F the printed prose states `s = u / κ` whereas the
displayed formula uses `s = (u / κ)^2`, proved in `lintegral_cellular_radial_reduction`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Cellular Distance Measures and Marked PPP Intensity -/

/-- Approximate Voronoi cell link-distance probability density `f_r(u)` of a generic sensor to
its serving data-fusing center. -/
def voronoiSensorPDF (lam_d u : ℝ) : ℝ :=
  if 0 < u then
    (5 / 2) * lam_d * Real.pi * u * Real.exp (-(5 / 4) * lam_d * Real.pi * u ^ 2)
  else 0

/-- Defining equation for `voronoiSensorPDF`. -/
theorem voronoiSensorPDF_def (lam_d u : ℝ) :
    voronoiSensorPDF lam_d u =
      if 0 < u then
        (5 / 2) * lam_d * Real.pi * u * Real.exp (-(5 / 4) * lam_d * Real.pi * u ^ 2)
      else 0 := by rfl

/-- Nonnegativity of `voronoiSensorPDF` when `0 ≤ lam_d`. -/
theorem voronoiSensorPDF_nonneg {lam_d : ℝ} (hld : 0 ≤ lam_d) (u : ℝ) :
    0 ≤ voronoiSensorPDF lam_d u := by
  rw [voronoiSensorPDF_def]
  split_ifs with hu
  · exact mul_nonneg (by positivity) (Real.exp_nonneg _)
  · exact le_rfl

/-- Evaluation of `voronoiSensorPDF` at `0 < u`. -/
theorem voronoiSensorPDF_of_pos {lam_d u : ℝ} (hu : 0 < u) :
    voronoiSensorPDF lam_d u =
      (5 / 2) * lam_d * Real.pi * u * Real.exp (-(5 / 4) * lam_d * Real.pi * u ^ 2) := by
  rw [voronoiSensorPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]

/-- Vanishing of `voronoiSensorPDF` for `u ≤ 0`. -/
theorem voronoiSensorPDF_of_nonpos {lam_d u : ℝ} (hu : u ≤ 0) :
    voronoiSensorPDF lam_d u = 0 := by
  rw [voronoiSensorPDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hu))]

/-- Measurability of `voronoiSensorPDF lam_d`. -/
@[fun_prop]
theorem measurable_voronoiSensorPDF (lam_d : ℝ) : Measurable (voronoiSensorPDF lam_d) := by
  rw [funext (voronoiSensorPDF_def lam_d)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

/-- Approximate Voronoi cell link-distance measure on `ℝ` with density `voronoiSensorPDF`. -/
def voronoiSensorMeasure (lam_d : ℝ) : Measure ℝ :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (voronoiSensorPDF lam_d u))

/-- Defining equation for `voronoiSensorMeasure`. -/
theorem voronoiSensorMeasure_def (lam_d : ℝ) :
    voronoiSensorMeasure lam_d =
      volume.withDensity (fun u ↦ ENNReal.ofReal (voronoiSensorPDF lam_d u)) := by rfl

/-- Scoped sigma-finiteness instance for `voronoiSensorMeasure`. -/
scoped instance instSigmaFiniteVoronoiSensorMeasure (lam_d : ℝ) :
    SigmaFinite (voronoiSensorMeasure lam_d) := by
  rw [voronoiSensorMeasure_def]
  infer_instance

private lemma voronoi_sub_eq {lam_d r : ℝ} (hld : 0 < lam_d) (hr : 0 < r) :
    Real.sqrt (4 * ((5 / 4) * lam_d * Real.pi * r ^ 2) / (5 * lam_d * Real.pi)) = r := by
  rw [show 4 * ((5 / 4) * lam_d * Real.pi * r ^ 2) / (5 * lam_d * Real.pi) = r ^ 2 by
    field_simp [hld.ne', Real.pi_pos.ne'], Real.sqrt_sq hr.le]

private lemma voronoi_sub_inv_eq {lam_d z : ℝ} (hld : 0 < lam_d) (hz : 0 < z) :
    (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z := by
  rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']

private lemma voronoi_sub_image {lam_d : ℝ} (hld : 0 < lam_d) :
    (fun r : ℝ ↦ (5 / 4) * lam_d * Real.pi * r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext z
  refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ mul_pos (by positivity) (sq_pos_of_pos hr), fun hz ↦ ?_⟩
  have hz0 : 0 < z := hz
  exact ⟨Real.sqrt (4 * z / (5 * lam_d * Real.pi)),
    Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)), voronoi_sub_inv_eq hld hz0⟩

private lemma voronoi_sub_injOn {lam_d : ℝ} (hld : 0 < lam_d) :
    Set.InjOn (fun r : ℝ ↦ (5 / 4) * lam_d * Real.pi * r ^ 2) (Set.Ioi (0 : ℝ)) :=
  fun r₁ hr₁ r₂ hr₂ h ↦ by
    have hsq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀ (by positivity) h
    nlinarith [hr₁.out, hr₂.out]

private lemma voronoi_sub_hasDeriv {lam_d r : ℝ} :
    HasDerivWithinAt (fun u : ℝ ↦ (5 / 4) * lam_d * Real.pi * u ^ 2)
      ((5 / 2) * lam_d * Real.pi * r) (Set.Ioi 0) r :=
  (((hasDerivAt_pow 2 r).const_mul ((5 / 4) * lam_d * Real.pi)).congr_deriv
    (by ring)).hasDerivWithinAt

/-- Lebesgue integration against `voronoiSensorMeasure lam_d` via `z = (5/4) * lam_d * π * r^2`. -/
theorem lintegral_voronoiSensorMeasure_eq_exp_lintegral {lam_d : ℝ} (hld : 0 < lam_d)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ r, g r ∂voronoiSensorMeasure lam_d =
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-z)) * g (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) := by
  rw [voronoiSensorMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_voronoiSensorPDF lam_d).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  have hcongr : (fun r : ℝ ↦ ENNReal.ofReal (voronoiSensorPDF lam_d r) * g r) =
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (voronoiSensorPDF lam_d r) * g r) := by
    ext r; by_cases hr : 0 < r
    · rw [Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr, voronoiSensorPDF_of_nonpos (not_lt.mp hr),
        ENNReal.ofReal_zero, zero_mul]
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := fun r : ℝ ↦ (5 / 4) * lam_d * Real.pi * r ^ 2)
    (f' := fun r : ℝ ↦ (5 / 2) * lam_d * Real.pi * r)
    (fun (r : ℝ) _ ↦ voronoi_sub_hasDeriv) (voronoi_sub_injOn hld)
    (fun z ↦ ENNReal.ofReal (Real.exp (-z)) * g (Real.sqrt (4 * z / (5 * lam_d * Real.pi))))
  rw [voronoi_sub_image hld] at hsub
  rw [hcongr, lintegral_indicator (measurableSet_Ioi (a := (0 : ℝ))), hsub]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hexp : Real.exp (-(5 / 4) * lam_d * Real.pi * r ^ 2) =
      Real.exp (-((5 / 4) * lam_d * Real.pi * r ^ 2)) := by congr 1; ring
  rw [abs_of_pos (by positivity), voronoi_sub_eq hld hr0, voronoiSensorPDF_of_pos hr0, hexp,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- `voronoiSensorMeasure lam_d` is a probability measure for `0 < lam_d`. -/
theorem isProbabilityMeasure_voronoiSensorMeasure {lam_d : ℝ} (hld : 0 < lam_d) :
    IsProbabilityMeasure (voronoiSensorMeasure lam_d) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_voronoiSensorMeasure_eq_exp_lintegral hld]
  simp only [mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ ↦ (Real.exp_pos _).le)),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- Integrability equivalence under `voronoiSensorMeasure lam_d` via `z = (5/4) * lam_d * π * r^2`.
-/
theorem integrable_voronoiSensorMeasure_iff {lam_d : ℝ} (hld : 0 < lam_d) (h : ℝ → ℝ) :
    Integrable h (voronoiSensorMeasure lam_d) ↔
      IntegrableOn (fun z ↦ Real.exp (-z) * h (Real.sqrt (4 * z / (5 * lam_d * Real.pi))))
        (Set.Ioi 0) := by
  rw [voronoiSensorMeasure_def, integrable_withDensity_iff
    (measurable_voronoiSensorPDF lam_d).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun u : ℝ ↦ h u * (ENNReal.ofReal (voronoiSensorPDF lam_d u)).toReal) =
      (Set.Ioi (0 : ℝ)).indicator (fun u ↦ voronoiSensorPDF lam_d u * h u) := by
    ext u; rw [ENNReal.toReal_ofReal (voronoiSensorPDF_nonneg hld.le u)]
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu, mul_comm]
    · rw [Set.indicator_of_notMem hu, voronoiSensorPDF_of_nonpos (not_lt.mp hu), mul_zero]
  have hsub := integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := fun u : ℝ ↦ (5 / 4) * lam_d * Real.pi * u ^ 2)
    (f' := fun u : ℝ ↦ (5 / 2) * lam_d * Real.pi * u)
    (fun (u : ℝ) _ ↦ voronoi_sub_hasDeriv) (voronoi_sub_injOn hld)
    (g := fun z ↦ Real.exp (-z) * h (Real.sqrt (4 * z / (5 * lam_d * Real.pi))))
  rw [voronoi_sub_image hld] at hsub
  rw [hcongr, integrable_indicator_iff (measurableSet_Ioi (a := (0 : ℝ))), hsub]
  refine integrable_congr ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun r hr ↦ ?_))
  have hr0 : 0 < r := hr
  have hexp : Real.exp (-(5 / 4) * lam_d * Real.pi * r ^ 2) =
      Real.exp (-((5 / 4) * lam_d * Real.pi * r ^ 2)) := by congr 1; ring
  dsimp only
  rw [smul_eq_mul, abs_of_pos (by positivity), voronoi_sub_eq hld hr0,
    voronoiSensorPDF_of_pos hr0, hexp]; ring

/-- Bochner integration against `voronoiSensorMeasure lam_d` via `z = (5/4) * lam_d * π * r^2`. -/
theorem integral_voronoiSensorMeasure_eq_exp_integral {lam_d : ℝ} (hld : 0 < lam_d) (h : ℝ → ℝ) :
    ∫ r, h r ∂voronoiSensorMeasure lam_d =
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * h (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) := by
  rw [voronoiSensorMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_voronoiSensorPDF lam_d).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun u : ℝ ↦ (ENNReal.ofReal (voronoiSensorPDF lam_d u)).toReal • h u) =
      (Set.Ioi (0 : ℝ)).indicator (fun u ↦ voronoiSensorPDF lam_d u * h u) := by
    ext u; rw [smul_eq_mul, ENNReal.toReal_ofReal (voronoiSensorPDF_nonneg hld.le u)]
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, voronoiSensorPDF_of_nonpos (not_lt.mp hu), zero_mul]
  have hsub := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := fun u : ℝ ↦ (5 / 4) * lam_d * Real.pi * u ^ 2)
    (f' := fun u : ℝ ↦ (5 / 2) * lam_d * Real.pi * u)
    (fun (u : ℝ) _ ↦ voronoi_sub_hasDeriv) (voronoi_sub_injOn hld)
    (fun z ↦ Real.exp (-z) * h (Real.sqrt (4 * z / (5 * lam_d * Real.pi))))
  rw [voronoi_sub_image hld] at hsub
  rw [hcongr, integral_indicator (measurableSet_Ioi (a := (0 : ℝ))), hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hexp : Real.exp (-(5 / 4) * lam_d * Real.pi * r ^ 2) =
      Real.exp (-((5 / 4) * lam_d * Real.pi * r ^ 2)) := by congr 1; ring
  rw [smul_eq_mul, abs_of_pos (by positivity), voronoi_sub_eq hld hr0,
    voronoiSensorPDF_of_pos hr0, hexp]; ring

/-- Conditional PDF `f_r(u | D)` of a sensor's serving distance `u` given distance `D` to the
typical data-fusing center. -/
def condSensorPDF (lam_d D u : ℝ) : ℝ :=
  if 0 < u ∧ u < D then
    voronoiSensorPDF lam_d u / (1 - Real.exp (-(5 / 4) * lam_d * Real.pi * D ^ 2))
  else 0

/-- Defining equation for `condSensorPDF`. -/
theorem condSensorPDF_def (lam_d D u : ℝ) :
    condSensorPDF lam_d D u =
      if 0 < u ∧ u < D then
        voronoiSensorPDF lam_d u / (1 - Real.exp (-(5 / 4) * lam_d * Real.pi * D ^ 2))
      else 0 := by rfl

private lemma condSensor_denom_pos {lam_d D : ℝ} (hld : 0 < lam_d) (hD : 0 < D) :
    0 < 1 - Real.exp (-(5 / 4) * lam_d * Real.pi * D ^ 2) := by
  have hpos : 0 < (5 / 4) * lam_d * Real.pi * D ^ 2 := by positivity
  linarith [Real.exp_lt_one_iff.mpr (show -(5 / 4) * lam_d * Real.pi * D ^ 2 < 0 by linarith)]

/-- Nonnegativity of `condSensorPDF` when `0 < lam_d`. -/
theorem condSensorPDF_nonneg {lam_d : ℝ} (hld : 0 < lam_d) (D u : ℝ) :
    0 ≤ condSensorPDF lam_d D u := by
  rw [condSensorPDF_def]; split_ifs with h
  · exact div_nonneg (voronoiSensorPDF_nonneg hld.le u)
      (condSensor_denom_pos hld (lt_trans h.1 h.2)).le
  · exact le_rfl

/-- Joint measurability of `p ↦ condSensorPDF lam_d ‖p.1‖ p.2`. -/
@[fun_prop]
theorem measurable_condSensorPDF (lam_d : ℝ) :
    Measurable (fun p : Plane × ℝ ↦ condSensorPDF lam_d ‖p.1‖ p.2) := by
  simp_rw [condSensorPDF_def]
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (continuous_norm.measurable.comp measurable_fst)))
    (by fun_prop) measurable_const

private lemma voronoi_sub_image_Ioo {lam_d D : ℝ} (hld : 0 < lam_d) (hD : 0 < D) :
    (fun r : ℝ ↦ (5 / 4) * lam_d * Real.pi * r ^ 2) '' Set.Ioo (0 : ℝ) D =
      Set.Ioo (0 : ℝ) ((5 / 4) * lam_d * Real.pi * D ^ 2) := by
  have hc : 0 < (5 / 4 : ℝ) * lam_d * Real.pi := by positivity
  ext z; constructor
  · rintro ⟨r, ⟨hr0, hrD⟩, rfl⟩
    exact ⟨mul_pos hc (sq_pos_of_pos hr0), mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hrD) hc⟩
  · rintro ⟨hz0, hzD⟩
    let r := Real.sqrt (4 * z / (5 * lam_d * Real.pi))
    have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
    have hval : (5 / 4) * lam_d * Real.pi * r ^ 2 = z := voronoi_sub_inv_eq hld hz0
    refine ⟨r, ⟨hr0, ?_⟩, hval⟩
    by_contra hge
    have : (5 / 4) * lam_d * Real.pi * D ^ 2 ≤ (5 / 4) * lam_d * Real.pi * r ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [not_lt.mp hge]) hc.le
    linarith

private lemma setLIntegral_condSensorPDF_eq_one {lam_d D : ℝ} (hld : 0 < lam_d) (hD : 0 < D) :
    ∫⁻ u, ENNReal.ofReal (condSensorPDF lam_d D u) = 1 := by
  have hden := condSensor_denom_pos hld hD
  have hcD : 0 < (5 / 4) * lam_d * Real.pi * D ^ 2 := by positivity
  have hind : (fun u : ℝ ↦ ENNReal.ofReal (condSensorPDF lam_d D u)) =
      (Set.Ioo (0 : ℝ) D).indicator (fun u ↦
        ENNReal.ofReal (1 - Real.exp (-(5 / 4) * lam_d * Real.pi * D ^ 2))⁻¹ *
          (ENNReal.ofReal (|(5 / 2) * lam_d * Real.pi * u|) *
            ENNReal.ofReal (Real.exp (-((5 / 4) * lam_d * Real.pi * u ^ 2))))) := by
    ext u; by_cases hu : u ∈ Set.Ioo (0 : ℝ) D
    · have hu0 : 0 < u := hu.1
      have hc : 0 ≤ (5 / 2) * lam_d * Real.pi * u := by positivity
      rw [Set.indicator_of_mem hu, condSensorPDF_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd (show 0 < u ∧ u < D from hu) h),
        voronoiSensorPDF_of_pos hu0, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hden.le),
        ENNReal.ofReal_mul hc, abs_of_nonneg hc]
      congr 3; ring_nf
    · rw [Set.indicator_of_notMem hu, condSensorPDF_def,
        ite_eq_right_iff.mpr (fun (h : 0 < u ∧ u < D) ↦ absurd h hu), ENNReal.ofReal_zero]
  rw [hind, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop)]
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul
    (measurableSet_Ioo (a := (0 : ℝ)) (b := D))
    (f := fun u : ℝ ↦ (5 / 4) * lam_d * Real.pi * u ^ 2)
    (f' := fun u : ℝ ↦ (5 / 2) * lam_d * Real.pi * u)
    (fun (u : ℝ) _ ↦ voronoi_sub_hasDeriv.mono (Set.Ioo_subset_Ioi_self (a := D)))
    ((voronoi_sub_injOn hld).mono (Set.Ioo_subset_Ioi_self (a := D)))
    (fun z ↦ ENNReal.ofReal (Real.exp (-z)))
  rw [voronoi_sub_image_Ioo hld hD] at hsub
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-x))
      (Set.Ioo 0 ((5 / 4) * lam_d * Real.pi * D ^ 2)) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have heq : ∫⁻ u in Set.Ioo (0 : ℝ) D, ENNReal.ofReal (|(5 / 2) * lam_d * Real.pi * u|) *
        ENNReal.ofReal (Real.exp (-((5 / 4) * lam_d * Real.pi * u ^ 2))) =
      ENNReal.ofReal (1 - Real.exp (-(5 / 4) * lam_d * Real.pi * D ^ 2)) := by
    rw [← hsub, ← ofReal_integral_eq_lintegral_ofReal hint_exp
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcD.le,
      intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp]
    congr 1; simp only [neg_zero, Real.exp_zero]; congr 1; congr 1; ring
  rw [heq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden.le), inv_mul_cancel₀ hden.ne',
    ENNReal.ofReal_one]

private lemma condSensorKernel_measurable (lam_d : ℝ) :
    Measurable (fun x : Plane ↦ if x = 0 then Measure.dirac (1 : ℝ) else
      volume.withDensity (fun u ↦ ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u))) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
  let F : Plane × ℝ → ℝ≥0∞ := (Set.univ ×ˢ s).indicator
    (fun p : Plane × ℝ ↦ ENNReal.ofReal (condSensorPDF lam_d ‖p.1‖ p.2))
  have hF : Measurable F :=
    (measurable_condSensorPDF lam_d).ennreal_ofReal.indicator (MeasurableSet.univ.prod hs)
  have heq : (fun x : Plane ↦
        (volume.withDensity (fun u ↦ ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u))) s) =
      fun x : Plane ↦ ∫⁻ u, F (x, u) := by
    ext x; rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    exact lintegral_congr fun u ↦ by by_cases hu : u ∈ s <;> simp [F, hu]
  rw [heq]; exact hF.lintegral_prod_right'

/-- Conditional Markov kernel for a sensor's serving-link distance given its location `x`
(assigned `Measure.dirac 1` on the null singleton `x = 0`). -/
def condSensorKernel (lam_d : ℝ) (_hld : 0 < lam_d) : ProbabilityTheory.Kernel Plane ℝ where
  toFun x := if x = 0 then Measure.dirac 1 else
    volume.withDensity (fun u ↦ ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u))
  measurable' := condSensorKernel_measurable lam_d

/-- Value of `condSensorKernel` at `x = 0`. -/
theorem condSensorKernel_apply_zero (lam_d : ℝ) (hld : 0 < lam_d) :
    condSensorKernel lam_d hld 0 = Measure.dirac 1 :=
  ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)

/-- Value of `condSensorKernel` at `x ≠ 0`. -/
theorem condSensorKernel_apply_ne_zero (lam_d : ℝ) (hld : 0 < lam_d) {x : Plane} (hx : x ≠ 0) :
    condSensorKernel lam_d hld x =
      volume.withDensity (fun u ↦ ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u)) :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h hx)

/-- `condSensorKernel lam_d hld` is a Markov kernel for `0 < lam_d`. -/
theorem isMarkovKernel_condSensorKernel (lam_d : ℝ) (hld : 0 < lam_d) :
    ProbabilityTheory.IsMarkovKernel (condSensorKernel lam_d hld) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : x = 0
  · subst hx; rw [condSensorKernel_apply_zero, measure_univ]
  · rw [condSensorKernel_apply_ne_zero lam_d hld hx, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact setLIntegral_condSensorPDF_eq_one hld (norm_pos_iff.mpr hx)

/-- Scoped `IsMarkovKernel` instance for `condSensorKernel`. -/
scoped instance instIsMarkovKernelCondSensorKernel (lam_d : ℝ) (hld : 0 < lam_d) :
    ProbabilityTheory.IsMarkovKernel (condSensorKernel lam_d hld) :=
  isMarkovKernel_condSensorKernel lam_d hld

/-- Marked PPP intensity measure on `Plane × ℝ` combining homogeneous spatial intensity
`planeLebesgue lam_s` with the conditional serving-distance kernel `condSensorKernel`. -/
def cellularMarkedIntensity (lam_s lam_d : ℝ) (hld : 0 < lam_d) : Measure (Plane × ℝ) :=
  (planeLebesgue lam_s).compProd (condSensorKernel lam_d hld)

/-- Defining equation for `cellularMarkedIntensity`. -/
theorem cellularMarkedIntensity_def (lam_s lam_d : ℝ) (hld : 0 < lam_d) :
    cellularMarkedIntensity lam_s lam_d hld =
      (planeLebesgue lam_s).compProd (condSensorKernel lam_d hld) := by rfl

/-- `cellularMarkedIntensity lam_s lam_d hld` is sigma-finite. -/
theorem sigmaFinite_cellularMarkedIntensity (lam_s lam_d : ℝ) (hld : 0 < lam_d) :
    SigmaFinite (cellularMarkedIntensity lam_s lam_d hld) := by
  have : SigmaFinite (planeLebesgue lam_s) := sigmaFinite_planeLebesgue lam_s
  have : IsMarkovKernel (condSensorKernel lam_d hld) := isMarkovKernel_condSensorKernel lam_d hld
  rw [cellularMarkedIntensity_def]
  refine ⟨⟨fun n ↦ spanningSets (planeLebesgue lam_s) n ×ˢ Set.univ, fun _ ↦ Set.mem_univ _,
    fun n ↦ ?_, ?_⟩⟩
  · rw [Measure.compProd_apply_prod (measurableSet_spanningSets (planeLebesgue lam_s) n)
      MeasurableSet.univ]
    simp only [measure_univ, setLIntegral_one]
    exact measure_spanningSets_lt_top (planeLebesgue lam_s) n
  · ext ⟨x, _⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
    have hx : x ∈ ⋃ n, spanningSets (planeLebesgue lam_s) n := by
      rw [iUnion_spanningSets]; exact Set.mem_univ x
    simpa only [Set.mem_iUnion] using hx

/-- Scoped `SigmaFinite` instance for `cellularMarkedIntensity`. -/
scoped instance instSigmaFiniteCellularMarkedIntensity (lam_s lam_d : ℝ) (hld : 0 < lam_d) :
    SigmaFinite (cellularMarkedIntensity lam_s lam_d hld) :=
  sigmaFinite_cellularMarkedIntensity lam_s lam_d hld

/-- The complement of `{p : Plane × ℝ | p.1 ≠ 0 ∧ 0 < p.2}` has zero measure under
`cellularMarkedIntensity`. -/
theorem cellularMarkedIntensity_compl_pos_eq_zero (lam_s lam_d : ℝ) (hld : 0 < lam_d) :
    cellularMarkedIntensity lam_s lam_d hld {p : Plane × ℝ | p.1 ≠ 0 ∧ 0 < p.2}ᶜ = 0 := by
  have : SigmaFinite (planeLebesgue lam_s) := sigmaFinite_planeLebesgue lam_s
  have : IsMarkovKernel (condSensorKernel lam_d hld) := isMarkovKernel_condSensorKernel lam_d hld
  let S : Set (Plane × ℝ) := {p : Plane × ℝ | p.1 ≠ 0 ∧ 0 < p.2}
  have hS : MeasurableSet S := ((measurableSet_singleton (0 : Plane)).compl.preimage
    measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  rw [cellularMarkedIntensity_def, Measure.compProd_apply hS.compl]
  have h0 : planeLebesgue lam_s ({0} : Set Plane) = 0 := by
    rw [planeLebesgue_def, smul_apply, smul_eq_mul, measure_singleton, mul_zero]
  have hae : ∀ᵐ x ∂planeLebesgue lam_s, condSensorKernel lam_d hld x (Prod.mk x ⁻¹' Sᶜ) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    have hpre : Prod.mk x ⁻¹' Sᶜ = Set.Iic (0 : ℝ) := by ext u; simp [S, hxne]
    rw [hpre, condSensorKernel_apply_ne_zero lam_d hld hxne, withDensity_apply _ measurableSet_Iic]
    refine (setLIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_).trans lintegral_zero
    rw [condSensorPDF_def, ite_eq_right_iff.mpr (fun (h : 0 < u ∧ u < ‖x‖) ↦
      absurd h.1 (not_lt.mpr hu)), ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Almost surely under a Poisson random measure with intensity `cellularMarkedIntensity`, every
realized marked point `(x, u)` satisfies `x ≠ 0` and `0 < u`. -/
theorem ae_cellularMarkedIntensity_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d : ℝ} (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (cellularMarkedIntensity lam_s lam_d hld)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂(M ω), p.1 ≠ 0 ∧ 0 < p.2 := by
  let S : Set (Plane × ℝ) := {p : Plane × ℝ | p.1 ≠ 0 ∧ 0 < p.2}
  have hSc : MeasurableSet Sᶜ :=
    (((measurableSet_singleton (0 : Plane)).compl.preimage measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)).compl
  have hnull : cellularMarkedIntensity lam_s lam_d hld Sᶜ = 0 :=
    cellularMarkedIntensity_compl_pos_eq_zero lam_s lam_d hld
  have hlaw := hM.hasLaw hSc (by rw [hnull]; exact ENNReal.zero_lt_top)
  rw [hnull, ENNReal.toNNReal_zero, poissonMeasure_zero,
    Measure.map_dirac' Measurable.of_discrete] at hlaw
  have hP0 : P {ω | M ω Sᶜ ≠ 0} = 0 := by
    have hm : Measurable (fun ω ↦ M ω Sᶜ) := (Measure.measurable_coe hSc).comp hM.measurable
    rw [show {ω | M ω Sᶜ ≠ 0} = (fun ω ↦ M ω Sᶜ) ⁻¹' {(0 : ℝ≥0∞)}ᶜ by ext ω; simp,
      ← Measure.map_apply hm (measurableSet_singleton (0 : ℝ≥0∞)).compl, hlaw.map_eq,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0∞)).compl]
    simp
  filter_upwards [ae_iff.mpr hP0] with ω hω
  exact ae_iff.mpr hω

/-! ### Section 2: General Radial-Mark Variable Substitutions -/

private lemma sqrt_div_hasDeriv {c x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (fun t : ℝ ↦ c * Real.sqrt t) (c / (2 * Real.sqrt x)) (Set.Ioi 0) x :=
  ((Real.hasDerivAt_sqrt hx.ne').const_mul c |>.congr_deriv (by ring)).hasDerivWithinAt

private lemma mul_sqrt_image_Ioo {κ : ℝ} (hκ : 0 < κ) :
    (fun s : ℝ ↦ κ * Real.sqrt s) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) κ := by
  ext u; constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨mul_pos hκ (Real.sqrt_pos.mpr hs0),
      by nlinarith [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1) |>.mpr (by simpa using hs1)]⟩
  · rintro ⟨hu0, huκ⟩
    refine ⟨(u / κ) ^ 2, ⟨sq_pos_of_pos (div_pos hu0 hκ),
      by nlinarith [div_pos hu0 hκ, (div_lt_one hκ).mpr huκ]⟩, ?_⟩
    dsimp only; rw [Real.sqrt_sq (div_nonneg hu0.le hκ.le)]; field_simp [hκ.ne']

private lemma mul_sqrt_injOn_Ioo {κ : ℝ} (hκ : 0 < κ) :
    Set.InjOn (fun s : ℝ ↦ κ * Real.sqrt s) (Set.Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h ↦ by
  have h1 := congrArg (· ^ 2) (mul_left_cancel₀ hκ.ne' h)
  rwa [Real.sq_sqrt hs₁.1.le, Real.sq_sqrt hs₂.1.le] at h1

private lemma mul_sqrt_image_Ioi {r : ℝ} (hr : 0 < r) :
    (fun q : ℝ ↦ r * Real.sqrt q) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext κ
  refine ⟨fun ⟨q, hq, h⟩ ↦ h ▸ mul_pos hr (Real.sqrt_pos.mpr hq.out), fun hκ ↦
    ⟨(κ / r) ^ 2, sq_pos_of_pos (div_pos hκ.out hr), ?_⟩⟩
  dsimp only; rw [Real.sqrt_sq (div_nonneg hκ.out.le hr.le)]; field_simp [hr.ne']

private lemma mul_sqrt_injOn_Ioi {r : ℝ} (hr : 0 < r) :
    Set.InjOn (fun q : ℝ ↦ r * Real.sqrt q) (Set.Ioi (0 : ℝ)) := fun q₁ hq₁ q₂ hq₂ h ↦ by
  have h1 := congrArg (· ^ 2) (mul_left_cancel₀ hr.ne' h)
  rwa [Real.sq_sqrt hq₁.out.le, Real.sq_sqrt hq₂.out.le] at h1

private lemma cellular_ratio_subst {r θ α ε q s : ℝ} (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    (r * Real.sqrt q) ^ α / (θ * (r * Real.sqrt q * Real.sqrt s) ^ (α * ε) * r ^ (α * (1 - ε))) =
      q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  rw [Real.mul_rpow hr.le hsq.le, Real.mul_rpow (mul_pos hr hsq).le hss.le,
    Real.mul_rpow hr.le hsq.le, Real.sqrt_eq_rpow q, Real.sqrt_eq_rpow s,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul hs.le,
    show r ^ α = r ^ (α * (1 - ε)) * r ^ (α * ε) by rw [← Real.rpow_add hr]; congr 1; ring,
    show q ^ ((1 / 2 : ℝ) * α) = q ^ (α * (1 - ε) / 2) * q ^ ((1 / 2 : ℝ) * (α * ε)) by
      rw [← Real.rpow_add hq]; congr 1; ring,
    show (1 / 2 : ℝ) * (α * ε) = α * ε / 2 by ring]
  field_simp [(Real.rpow_pos_of_pos hr (α * (1 - ε))).ne',
    (Real.rpow_pos_of_pos hr (α * ε)).ne', (Real.rpow_pos_of_pos hq (α * ε / 2)).ne']

/-- General radial-mark Lebesgue substitution for `cellularMarkedIntensity`: changes variables
from `(x, u) ∈ Plane × ℝ` to `(q, s) ∈ (0, ∞) × (0, 1)` via `‖x‖ = r √q` and `u = r √q √s`. -/
theorem lintegral_cellular_radial_reduction {lam_s lam_d r : ℝ}
    (hlams : 0 ≤ lam_s) (hld : 0 < lam_d) (hr : 0 < r)
    {ψ : ℝ × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p : Plane × ℝ, ψ (‖p.1‖, p.2) ∂cellularMarkedIntensity lam_s lam_d hld =
      ENNReal.ofReal ((lam_s / lam_d) * ((4 / 5) * ((5 / 4) * lam_d * Real.pi * r ^ 2) ^ 2)) *
        ∫⁻ q in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((q * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q * s))) /
            (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q)))) *
            ψ (r * Real.sqrt q, r * Real.sqrt q * Real.sqrt s) := by
  have : SigmaFinite (planeLebesgue lam_s) := sigmaFinite_planeLebesgue lam_s
  have : IsMarkovKernel (condSensorKernel lam_d hld) := isMarkovKernel_condSensorKernel lam_d hld
  let z := (5 / 4) * lam_d * Real.pi * r ^ 2
  have hmeas_F : Measurable (fun p : Plane × ℝ ↦ ψ (‖p.1‖, p.2)) := by fun_prop
  rw [cellularMarkedIntensity_def, Measure.lintegral_compProd hmeas_F,
    planeLebesgue_def, lintegral_smul_measure, smul_eq_mul]
  let G : ℝ → ℝ≥0∞ := fun κ ↦
    ∫⁻ u in Set.Ioo (0 : ℝ) κ, ENNReal.ofReal (condSensorPDF lam_d κ u) * ψ (κ, u)
  have hG_meas : Measurable G := by
    let H : ℝ × ℝ → ℝ≥0∞ :=
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator (fun q ↦
        ENNReal.ofReal (condSensorPDF lam_d q.1 q.2) * ψ q)
    have hH_pdf : Measurable (fun q : ℝ × ℝ ↦ condSensorPDF lam_d q.1 q.2) := by
      simp_rw [condSensorPDF_def]
      exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)) (by fun_prop) measurable_const
    have hH : Measurable H :=
      ((ENNReal.measurable_ofReal.comp hH_pdf).mul hψ).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    have hG_eq : G = fun κ ↦ ∫⁻ u, H (κ, u) := by
      ext κ; dsimp only [G]; rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun u ↦ by by_cases hu : 0 < u ∧ u < κ <;> simp [H, hu]
    rw [hG_eq]; exact hH.lintegral_prod_right'
  have hae : ∀ᵐ x : Plane ∂volume,
      (∫⁻ u, ψ (‖x‖, u) ∂condSensorKernel lam_d hld x) = G ‖x‖ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : Plane))] with x hx
    have hxne : x ≠ 0 := by simpa using hx
    have hm_pdf : Measurable (fun u ↦ ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u)) := by
      simp_rw [condSensorPDF_def]
      exact (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)) (by fun_prop)
        measurable_const).ennreal_ofReal
    rw [condSensorKernel_apply_ne_zero lam_d hld hxne,
      lintegral_withDensity_eq_lintegral_mul _ hm_pdf (by fun_prop)]
    have hind : (fun u : ℝ ↦ ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u) * ψ (‖x‖, u)) =
        (Set.Ioo (0 : ℝ) ‖x‖).indicator
          (fun u ↦ ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u) * ψ (‖x‖, u)) := by
      ext u; by_cases hu : u ∈ Set.Ioo (0 : ℝ) ‖x‖
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, condSensorPDF_def,
          ite_eq_right_iff.mpr (fun (h : 0 < u ∧ u < ‖x‖) ↦ absurd h hu),
          ENNReal.ofReal_zero, zero_mul]
    change (∫⁻ u, ENNReal.ofReal (condSensorPDF lam_d ‖x‖ u) * ψ (‖x‖, u)) = G ‖x‖
    rw [hind, lintegral_indicator measurableSet_Ioo]
  rw [lintegral_congr_ae hae, lintegral_radial_plane hG_meas]
  have hinner : ∀ κ ∈ Set.Ioi (0 : ℝ),
      G κ = ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((5 / 4) * lam_d * Real.pi * κ ^ 2 *
          Real.exp (-((5 / 4) * lam_d * Real.pi * κ ^ 2 * s)) /
          (1 - Real.exp (-((5 / 4) * lam_d * Real.pi * κ ^ 2)))) *
          ψ (κ, κ * Real.sqrt s) := by
    intro κ hκ
    have hκ0 : 0 < κ := hκ
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (f := fun s : ℝ ↦ κ * Real.sqrt s) (f' := fun s : ℝ ↦ κ / (2 * Real.sqrt s))
      (fun s hs ↦ (sqrt_div_hasDeriv hs.1).mono Set.Ioo_subset_Ioi_self)
      (mul_sqrt_injOn_Ioo hκ0)
      (fun u ↦ ENNReal.ofReal (condSensorPDF lam_d κ u) * ψ (κ, u))
    rw [mul_sqrt_image_Ioo hκ0] at hsub; dsimp only [G]; rw [hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
    have hu0 : 0 < κ * Real.sqrt s := mul_pos hκ0 hss
    have huκ : κ * Real.sqrt s < κ := by
      have : Real.sqrt s < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hs.2)
      nlinarith
    have hden := condSensor_denom_pos hld hκ0
    have hjac : 0 ≤ κ / (2 * Real.sqrt s) := by positivity
    rw [abs_of_nonneg hjac, condSensorPDF_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu0, huκ⟩ h), voronoiSensorPDF_of_pos hu0,
      ← mul_assoc, ← ENNReal.ofReal_mul hjac]
    congr 2
    rw [show (κ * Real.sqrt s) ^ 2 = κ ^ 2 * s by rw [mul_pow, Real.sq_sqrt hs.1.le]]
    field_simp [hss.ne', hden.ne']; ring_nf
  have hm_int_q : Measurable (fun q : ℝ ↦ ∫⁻ s in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (q * Real.exp (-(z * q * s)) / (1 - Real.exp (-(z * q)))) *
        ψ (r * Real.sqrt q, r * Real.sqrt q * Real.sqrt s)) := by
    let J : ℝ × ℝ → ℝ≥0∞ := (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1).indicator (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1)))) *
        ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2))
    have hJ : Measurable J :=
      Measurable.indicator (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ioo)
    have hJ_eq : (fun q : ℝ ↦ ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (q * Real.exp (-(z * q * s)) / (1 - Real.exp (-(z * q)))) *
            ψ (r * Real.sqrt q, r * Real.sqrt q * Real.sqrt s)) =
        fun q ↦ ∫⁻ s, J (q, s) := by
      ext q; rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun s ↦ by by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1 <;> simp [J, hs]
    rw [hJ_eq]; exact hJ.lintegral_prod_right'
  have houter :
      ∫⁻ κ in Set.Ioi (0 : ℝ), ENNReal.ofReal κ * G κ =
        ENNReal.ofReal ((r ^ 2 / 2) * ((5 / 4) * lam_d * Real.pi * r ^ 2)) *
          ∫⁻ q in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (q * Real.exp (-(z * q * s)) / (1 - Real.exp (-(z * q)))) *
              ψ (r * Real.sqrt q, r * Real.sqrt q * Real.sqrt s) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun κ hκ ↦ by rw [hinner κ hκ]]
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (f := fun q : ℝ ↦ r * Real.sqrt q) (f' := fun q : ℝ ↦ r / (2 * Real.sqrt q))
      (fun q hq ↦ sqrt_div_hasDeriv hq) (mul_sqrt_injOn_Ioi hr)
      (fun κ ↦ ENNReal.ofReal κ * ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((5 / 4) * lam_d * Real.pi * κ ^ 2 *
          Real.exp (-((5 / 4) * lam_d * Real.pi * κ ^ 2 * s)) /
          (1 - Real.exp (-((5 / 4) * lam_d * Real.pi * κ ^ 2)))) *
          ψ (κ, κ * Real.sqrt s))
    rw [mul_sqrt_image_Ioi hr] at hsub
    rw [hsub, ← lintegral_const_mul _ hm_int_q]
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    have hq0 : 0 < q := hq
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hjac : 0 ≤ r / (2 * Real.sqrt q) := by positivity
    rw [abs_of_nonneg hjac, ← mul_assoc, ← ENNReal.ofReal_mul hjac,
      ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hκsq : (r * Real.sqrt q) ^ 2 = r ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq0.le]
    have hc1 : 0 ≤ (r / (2 * Real.sqrt q)) * (r * Real.sqrt q) := by positivity
    have hc2 : 0 ≤ (r ^ 2 / 2) * ((5 / 4) * lam_d * Real.pi * r ^ 2) := by positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc1,
      ← mul_assoc (ENNReal.ofReal ((r ^ 2 / 2) * _)), ← ENNReal.ofReal_mul hc2, hκsq]
    congr 2
    have hden : 1 - Real.exp (-((5 / 4) * lam_d * Real.pi * (r ^ 2 * q))) =
        1 - Real.exp (-(z * q)) := by congr 2; dsimp only [z]; ring
    have hexp : Real.exp (-((5 / 4) * lam_d * Real.pi * (r ^ 2 * q) * s)) =
        Real.exp (-(z * q * s)) := by congr 2; dsimp only [z]; ring
    rw [hden, hexp]
    field_simp [hsq.ne']
  rw [houter, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hlams,
    ← ENNReal.ofReal_mul (mul_nonneg hlams Real.two_pi_pos.le)]
  congr 1; field_simp [hld.ne']

private lemma setLIntegral_prod_radial {z r : ℝ}
    {ψ : ℝ × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ q in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (q * Real.exp (-(z * q * s)) / (1 - Real.exp (-(z * q)))) *
          ψ (r * Real.sqrt q, r * Real.sqrt q * Real.sqrt s) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1)))) *
          ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2) := by
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1)))) *
        ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)).aemeasurable]

/-- Integrability equivalence for radial-mark test functions under `cellularMarkedIntensity`. -/
theorem integrable_cellular_radial_iff {lam_s lam_d r : ℝ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d) (hr : 0 < r)
    {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ) :
    Integrable (fun p : Plane × ℝ ↦ ψ (‖p.1‖, p.2)) (cellularMarkedIntensity lam_s lam_d hld) ↔
      IntegrableOn (fun p : ℝ × ℝ ↦
        (p.1 * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1 * p.2)) *
          ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
          (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1))))
        (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
  let z := (5 / 4) * lam_d * Real.pi * r ^ 2
  have hz : 0 < z := by positivity
  have hc : 0 < (lam_s / lam_d) * ((4 / 5) * z ^ 2) := by positivity
  have hm1 : AEStronglyMeasurable (fun p : Plane × ℝ ↦ ψ (‖p.1‖, p.2))
      (cellularMarkedIntensity lam_s lam_d hld) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-(z * p.1 * p.2)) *
        ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
        (1 - Real.exp (-(z * p.1))))
      (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  have hlin := lintegral_cellular_radial_reduction hlams.le hld hr
    (ψ := fun p ↦ ‖ψ p‖ₑ) hψ.eNorm
  rw [setLIntegral_prod_radial hψ.eNorm] at hlin
  have hrhs :
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1)))) *
          ‖ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)‖ₑ =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ‖(p.1 * Real.exp (-(z * p.1 * p.2)) *
          ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
          (1 - Real.exp (-(z * p.1)))‖ₑ := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hden : 0 < 1 - Real.exp (-(z * p.1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hp.1.out]))
    have hk : 0 ≤ p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1))) :=
      div_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _)) hden.le
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      show (p.1 * Real.exp (-(z * p.1 * p.2)) *
          ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
          (1 - Real.exp (-(z * p.1))) =
        (p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1)))) *
          ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2) by ring,
      abs_mul, abs_of_nonneg hk, ENNReal.ofReal_mul hk]
  change _ = ENNReal.ofReal ((lam_s / lam_d) * ((4 / 5) * z ^ 2)) *
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1)))) *
          ‖ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)‖ₑ at hlin
  rw [hrhs] at hlin
  constructor
  · intro h
    refine ⟨hm2, ?_⟩
    have hlt : ∫⁻ p : Plane × ℝ, ‖ψ (‖p.1‖, p.2)‖ₑ
        ∂cellularMarkedIntensity lam_s lam_d hld < ⊤ := h.hasFiniteIntegral
    rw [hlin] at hlt
    exact (ENNReal.mul_lt_top_iff.mp hlt).elim (fun h' ↦ h'.2) fun h' ↦
      h'.elim (fun h0 ↦ absurd h0 (ENNReal.ofReal_pos.mpr hc).ne')
        (fun h0 ↦ by rw [HasFiniteIntegral, h0]; exact ENNReal.zero_lt_top)
  · intro h
    refine ⟨hm1, ?_⟩
    rw [HasFiniteIntegral, hlin]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.hasFiniteIntegral

/-- Bochner substitution lemma for radial-mark integrals under `cellularMarkedIntensity`. -/
theorem integral_cellular_radial_reduction {lam_s lam_d r : ℝ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d) (hr : 0 < r)
    {ψ : ℝ × ℝ → ℝ} (hψ : Measurable ψ)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1 * p.2)) *
        ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
        (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1))))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) :
    ∫ p : Plane × ℝ, ψ (‖p.1‖, p.2) ∂cellularMarkedIntensity lam_s lam_d hld =
      (lam_s / lam_d) * ((4 / 5) * ((5 / 4) * lam_d * Real.pi * r ^ 2) ^ 2 *
        ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
          (q * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q * s)) *
            ψ (r * Real.sqrt q, r * Real.sqrt q * Real.sqrt s)) /
            (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q)))) := by
  let z := (5 / 4) * lam_d * Real.pi * r ^ 2
  have hz : 0 < z := by positivity
  have hc : 0 ≤ (lam_s / lam_d) * ((4 / 5) * z ^ 2) := by positivity
  have hint_plane := (integrable_cellular_radial_iff hlams hld hr hψ).mpr hint
  have hpos := lintegral_cellular_radial_reduction hlams.le hld hr
    (ψ := fun p ↦ ENNReal.ofReal (ψ p)) hψ.ennreal_ofReal
  have hneg := lintegral_cellular_radial_reduction hlams.le hld hr
    (ψ := fun p ↦ ENNReal.ofReal (-ψ p)) hψ.neg.ennreal_ofReal
  have hpos_prod := setLIntegral_prod_radial (z := z) (r := r)
    (ψ := fun p ↦ ENNReal.ofReal (ψ p)) hψ.ennreal_ofReal
  have hneg_prod := setLIntegral_prod_radial (z := z) (r := r)
    (ψ := fun p ↦ ENNReal.ofReal (-ψ p)) hψ.neg.ennreal_ofReal
  have hcongr (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1)))) *
          ENNReal.ofReal (sgn * ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (sgn * ((p.1 * Real.exp (-(z * p.1 * p.2)) *
          ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
          (1 - Real.exp (-(z * p.1))))) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hden : 0 < 1 - Real.exp (-(z * p.1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hp.1.out]))
    have hk : 0 ≤ p.1 * Real.exp (-(z * p.1 * p.2)) / (1 - Real.exp (-(z * p.1))) :=
      div_nonneg (mul_nonneg hp.1.out.le (Real.exp_nonneg _)) hden.le
    rw [← ENNReal.ofReal_mul hk]
    congr 1; rcases hsgn with rfl | rfl <;> ring
  have hpos_step := hcongr 1 (Or.inl rfl)
  simp only [one_mul] at hpos_step
  have hneg_step := hcongr (-1) (Or.inr rfl)
  simp only [neg_one_mul] at hneg_step
  have hpos' := hpos.trans (congrArg _ (hpos_prod.trans hpos_step))
  have hneg' := hneg.trans (congrArg _ (hneg_prod.trans hneg_step))
  have hprod_eq :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        (p.1 * Real.exp (-(z * p.1 * p.2)) *
          ψ (r * Real.sqrt p.1, r * Real.sqrt p.1 * Real.sqrt p.2)) /
          (1 - Real.exp (-(z * p.1))) =
      ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        (q * Real.exp (-(z * q * s)) *
          ψ (r * Real.sqrt q, r * Real.sqrt q * Real.sqrt s)) /
          (1 - Real.exp (-(z * q))) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
      ← setIntegral_prod _ hint, Measure.prod_restrict]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_plane,
    hpos', hneg', ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ← mul_sub, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hprod_eq]
  dsimp only [z]; ring

/-- General extended-nonnegative substitution lemma for fractional power-control cellular PPP
integrals. -/
theorem lintegral_cellular_cond_reduction {lam_s lam_d r : ℝ} (θ α ε : ℝ)
    (hlams : 0 ≤ lam_s) (hld : 0 < lam_d) (hr : 0 < r)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p : Plane × ℝ, φ (‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))))
        ∂cellularMarkedIntensity lam_s lam_d hld =
      ENNReal.ofReal ((lam_s / lam_d) * ((4 / 5) * ((5 / 4) * lam_d * Real.pi * r ^ 2) ^ 2)) *
        ∫⁻ q in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((q * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q * s))) /
            (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q)))) *
            φ (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) := by
  have hrad := lintegral_cellular_radial_reduction hlams hld hr
    (ψ := fun p : ℝ × ℝ ↦ φ (p.1 ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))))
    (by fun_prop)
  dsimp only at hrad
  rw [hrad]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun q hq ↦
    setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [cellular_ratio_subst hr hq hs.1]

/-- Integrability equivalence for fractional power-control test functions under
`cellularMarkedIntensity`. -/
theorem integrable_cellular_cond_iff {lam_s lam_d r : ℝ} (θ α ε : ℝ)
    (hlams : 0 < lam_s) (hld : 0 < lam_d) (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable
        (fun p : Plane × ℝ ↦ φ (‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))))
        (cellularMarkedIntensity lam_s lam_d hld) ↔
      IntegrableOn (fun p : ℝ × ℝ ↦
        (p.1 * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1 * p.2)) *
          φ (p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2)))) /
          (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1))))
        (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
  have hrad := integrable_cellular_radial_iff hlams hld hr
    (ψ := fun p : ℝ × ℝ ↦ φ (p.1 ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))))
    (by fun_prop)
  dsimp only at hrad
  rw [hrad]
  exact integrableOn_congr_fun (fun p hp ↦ by rw [cellular_ratio_subst hr hp.1 hp.2.1])
    (measurableSet_Ioi.prod measurableSet_Ioo)

/-- Bochner substitution lemma for fractional power-control cellular marked PPP integrals. -/
theorem integral_cellular_cond_reduction {lam_s lam_d r : ℝ} (θ α ε : ℝ)
    (hlams : 0 < lam_s) (hld : 0 < lam_d) (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1 * p.2)) *
        φ (p.1 ^ (α * (1 - ε) / 2) / (θ * p.2 ^ (α * ε / 2)))) /
        (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1))))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) :
    ∫ p : Plane × ℝ, φ (‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))))
        ∂cellularMarkedIntensity lam_s lam_d hld =
      (lam_s / lam_d) * ((4 / 5) * ((5 / 4) * lam_d * Real.pi * r ^ 2) ^ 2 *
        ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
          (q * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q * s)) *
            φ (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)))) /
            (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * q)))) := by
  have hint_rad : IntegrableOn (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1 * p.2)) *
        φ ((r * Real.sqrt p.1) ^ α /
          (θ * (r * Real.sqrt p.1 * Real.sqrt p.2) ^ (α * ε) * r ^ (α * (1 - ε))))) /
        (1 - Real.exp (-(((5 / 4) * lam_d * Real.pi * r ^ 2) * p.1))))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1) :=
    hint.congr_fun (fun p hp ↦ by rw [cellular_ratio_subst hr hp.1 hp.2.1])
      (measurableSet_Ioi.prod measurableSet_Ioo)
  have hrad := integral_cellular_radial_reduction hlams hld hr
    (ψ := fun p : ℝ × ℝ ↦ φ (p.1 ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))))
    (by fun_prop) hint_rad
  dsimp only at hrad
  rw [hrad]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [cellular_ratio_subst hr hq hs.1]

end Papers.arxiv_2303_03895
