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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2303_03895.ConditionalAoI
public import Papers.arxiv_2303_03895.RayleighSIR
public import Papers.arxiv_2303_03895.StochasticTools
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Poisson Cellular Network Approximation and Special Cases

This module formalizes the independent marked Poisson point process (PPP) approximation of
the uplink Poisson cellular network with fractional power control under Frame Slotted ALOHA:

- `nearestBSPDF`, `nearestBSMeasure`, `isProbabilityMeasure_nearestBSMeasure`,
  `lintegral_nearestBSMeasure_eq_exp_lintegral`, `integrable_nearestBSMeasure_iff`,
  `integral_nearestBSMeasure_eq_exp_integral`, `integral_rpow_nearestBSMeasure`,
  `indepMarkedIntensity`: nearest base-station distance law and independent marked PPP
  intensity measure.
- `omegaDelta`, `cellularApproxC1`, `cellularApproxC2`, `cellularApproxC2Printed`,
  `hasSum_integral_exp_neg_add_mul_rpow`, `integral_exp_neg_add_mul_eq_inv`,
  `hasSum_integral_exp_neg_add_mul_zero`: Weibull exponential-integral series identities.
- `cellular_marked_ppp_mean_mu_given_r`, `cellular_marked_ppp_mean_inv_mu_given_r`,
  `cellular_marked_ppp_avg_aoi`, `cellular_cor2_source_erratum_counterexample`: repaired
  average AoI approximation under an independent marked PPP and counterexamples for the
  printed formula and divergent `ε = 0` series.
- `cellular_no_power_control_avg_aoi_lt_one`, `cellular_no_power_control_inv_mu_eq_top`,
  `cellular_marked_ppp_full_inv_avg_aoi`,
  `cellular_full_inv_approx_source_erratum_counterexample`: exact no-power-control average AoI
  in both finite and infinite regimes, full-path-inversion specialization, and printed
  exponent counterexample.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### Independent nearest base-station distance measure and marked PPP intensity -/

/-- Probability density function of the nearest base-station distance in a homogeneous Poisson
point process of intensity `lam_d`. -/
def nearestBSPDF (lam_d u : ℝ) : ℝ :=
  if 0 < u then 2 * Real.pi * lam_d * u * Real.exp (-lam_d * Real.pi * u ^ 2) else 0

/-- Definitional equation for `nearestBSPDF`. -/
theorem nearestBSPDF_def (lam_d u : ℝ) :
    nearestBSPDF lam_d u =
      if 0 < u then 2 * Real.pi * lam_d * u * Real.exp (-lam_d * Real.pi * u ^ 2) else 0 := by
  rfl

private lemma measurable_nearestBSPDF (lam_d : ℝ) : Measurable (nearestBSPDF lam_d) := by
  have h : nearestBSPDF lam_d =
      fun u ↦ if 0 < u then 2 * Real.pi * lam_d * u * Real.exp (-lam_d * Real.pi * u ^ 2)
        else 0 := funext (nearestBSPDF_def lam_d)
  rw [h]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  fun_prop

private lemma nearestBSPDF_nonneg {lam_d : ℝ} (hld : 0 < lam_d) (u : ℝ) :
    0 ≤ nearestBSPDF lam_d u := by
  rw [nearestBSPDF_def]
  split_ifs with hu
  · positivity
  · exact le_rfl

/-- Probability measure of the nearest base-station distance for intensity `lam_d`. -/
def nearestBSMeasure (lam_d : ℝ) : Measure ℝ :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (nearestBSPDF lam_d u))

/-- Definitional equation for `nearestBSMeasure`. -/
theorem nearestBSMeasure_def (lam_d : ℝ) :
    nearestBSMeasure lam_d =
      volume.withDensity (fun u ↦ ENNReal.ofReal (nearestBSPDF lam_d u)) := by rfl

/-- Scoped sigma-finiteness instance for `nearestBSMeasure`. -/
scoped instance instSigmaFiniteNearestBSMeasure (lam_d : ℝ) :
    SigmaFinite (nearestBSMeasure lam_d) := by
  rw [nearestBSMeasure_def]
  infer_instance

private lemma nearestBS_change_image {lam_d : ℝ} (hld : 0 < lam_d) :
    (fun u : ℝ ↦ lam_d * Real.pi * u ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext z
  refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ mul_pos (mul_pos hld Real.pi_pos) (sq_pos_of_pos hu), ?_⟩
  intro hz
  have hz0 : 0 < z := hz
  refine ⟨Real.sqrt (z / (lam_d * Real.pi)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  dsimp only
  rw [Real.sq_sqrt (by positivity)]
  exact mul_div_cancel₀ z (mul_pos hld Real.pi_pos).ne'

private lemma nearestBS_change_injOn {lam_d : ℝ} (hld : 0 < lam_d) :
    Set.InjOn (fun u : ℝ ↦ lam_d * Real.pi * u ^ 2) (Set.Ioi (0 : ℝ)) :=
  fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hsq : u₁ ^ 2 = u₂ ^ 2 := mul_left_cancel₀ (mul_pos hld Real.pi_pos).ne' heq
    nlinarith [Set.mem_Ioi.mp hu₁, Set.mem_Ioi.mp hu₂]

private lemma nearestBS_change_deriv (lam_d u : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ lam_d * Real.pi * x ^ 2)
      (2 * Real.pi * lam_d * u) (Set.Ioi 0) u :=
  (((hasDerivAt_pow 2 u).const_mul (lam_d * Real.pi)).congr_deriv
    (by push_cast; ring)).hasDerivWithinAt

/-- Change-of-variables `z = lam_d * π * u ^ 2` for extended nonnegative integrals against
`nearestBSMeasure lam_d`. -/
theorem lintegral_nearestBSMeasure_eq_exp_lintegral {lam_d : ℝ} (hld : 0 < lam_d)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ u, g u ∂nearestBSMeasure lam_d =
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-z)) * g (Real.sqrt (z / (lam_d * Real.pi))) := by
  rw [nearestBSMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_nearestBSPDF lam_d).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  have hcongr :
      (fun u : ℝ ↦ ENNReal.ofReal (nearestBSPDF lam_d u) * g u) =
        (Set.Ioi (0 : ℝ)).indicator (fun u ↦ ENNReal.ofReal (nearestBSPDF lam_d u) * g u) := by
    ext u
    by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hu]
    · have hu' : ¬ 0 < u := hu
      rw [Set.indicator_of_notMem hu, nearestBSPDF_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu'), ENNReal.ofReal_zero, zero_mul]
  rw [hcongr, lintegral_indicator measurableSet_Ioi]
  conv_rhs =>
    rw [← nearestBS_change_image hld,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
        (fun u _ ↦ nearestBS_change_deriv lam_d u) (nearestBS_change_injOn hld)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := hu
  have hsqrt : Real.sqrt (lam_d * Real.pi * u ^ 2 / (lam_d * Real.pi)) = u := by
    rw [mul_div_cancel_left₀ _ (mul_pos hld Real.pi_pos).ne', Real.sqrt_sq hu0.le]
  rw [abs_of_pos (by positivity), hsqrt, nearestBSPDF_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hu0 h),
    show -(lam_d * Real.pi * u ^ 2) = -lam_d * Real.pi * u ^ 2 by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * lam_d * u), mul_assoc]

/-- For `lam_d > 0`, `nearestBSMeasure lam_d` is a probability measure. -/
theorem isProbabilityMeasure_nearestBSMeasure {lam_d : ℝ} (hld : 0 < lam_d) :
    IsProbabilityMeasure (nearestBSMeasure lam_d) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_nearestBSMeasure_eq_exp_lintegral hld]
  simp only [mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ ↦ (Real.exp_pos _).le)),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- Integrability equivalence under `nearestBSMeasure lam_d` via `z = lam_d * π * u ^ 2`. -/
theorem integrable_nearestBSMeasure_iff {lam_d : ℝ} (hld : 0 < lam_d) (h : ℝ → ℝ) :
    Integrable h (nearestBSMeasure lam_d) ↔
      IntegrableOn (fun z : ℝ ↦ Real.exp (-z) * h (Real.sqrt (z / (lam_d * Real.pi))))
        (Set.Ioi 0) := by
  rw [nearestBSMeasure_def, integrable_withDensity_iff
    (measurable_nearestBSPDF lam_d).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun u : ℝ ↦ h u * (ENNReal.ofReal (nearestBSPDF lam_d u)).toReal) =
        (Set.Ioi (0 : ℝ)).indicator (fun u ↦ nearestBSPDF lam_d u * h u) := by
    ext u
    rw [ENNReal.toReal_ofReal (nearestBSPDF_nonneg hld u)]
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu, mul_comm]
    · rw [Set.indicator_of_notMem hu, nearestBSPDF_def,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hu), mul_zero]
  rw [hcongr, integrable_indicator_iff measurableSet_Ioi]
  conv_rhs =>
    rw [← nearestBS_change_image hld,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ nearestBS_change_deriv lam_d u) (nearestBS_change_injOn hld)]
  refine integrable_congr ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun u hu ↦ ?_))
  have hu0 : 0 < u := hu
  have hsqrt : Real.sqrt (lam_d * Real.pi * u ^ 2 / (lam_d * Real.pi)) = u := by
    rw [mul_div_cancel_left₀ _ (mul_pos hld Real.pi_pos).ne', Real.sqrt_sq hu0.le]
  dsimp only
  rw [smul_eq_mul, abs_of_pos (by positivity), hsqrt, nearestBSPDF_def,
    ite_eq_left_iff.mpr (fun h' ↦ absurd hu0 h'),
    show -(lam_d * Real.pi * u ^ 2) = -lam_d * Real.pi * u ^ 2 by ring]
  ring

/-- Change-of-variables `z = lam_d * π * u ^ 2` for Bochner integrals against
`nearestBSMeasure lam_d`. -/
theorem integral_nearestBSMeasure_eq_exp_integral {lam_d : ℝ} (hld : 0 < lam_d) (h : ℝ → ℝ) :
    ∫ u, h u ∂nearestBSMeasure lam_d =
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * h (Real.sqrt (z / (lam_d * Real.pi))) := by
  rw [nearestBSMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_nearestBSPDF lam_d).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun u : ℝ ↦ (ENNReal.ofReal (nearestBSPDF lam_d u)).toReal • h u) =
        (Set.Ioi (0 : ℝ)).indicator (fun u ↦ nearestBSPDF lam_d u * h u) := by
    ext u
    rw [smul_eq_mul, ENNReal.toReal_ofReal (nearestBSPDF_nonneg hld u)]
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, nearestBSPDF_def,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hu), zero_mul]
  rw [hcongr, integral_indicator measurableSet_Ioi]
  conv_rhs =>
    rw [← nearestBS_change_image hld,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ nearestBS_change_deriv lam_d u) (nearestBS_change_injOn hld)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := hu
  have hsqrt : Real.sqrt (lam_d * Real.pi * u ^ 2 / (lam_d * Real.pi)) = u := by
    rw [mul_div_cancel_left₀ _ (mul_pos hld Real.pi_pos).ne', Real.sqrt_sq hu0.le]
  rw [smul_eq_mul, abs_of_pos (by positivity), hsqrt, nearestBSPDF_def,
    ite_eq_left_iff.mpr (fun h' ↦ absurd hu0 h'),
    show -(lam_d * Real.pi * u ^ 2) = -lam_d * Real.pi * u ^ 2 by ring]
  ring

private lemma ae_pos_nearestBSMeasure (lam_d : ℝ) :
    ∀ᵐ u ∂nearestBSMeasure lam_d, 0 < u := by
  rw [ae_iff, nearestBSMeasure_def]
  change (volume.withDensity (fun u ↦ ENNReal.ofReal (nearestBSPDF lam_d u))) (Set.Ioi 0)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioi.compl]
  refine lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' measurableSet_Ioi.compl).mpr
    (Eventually.of_forall fun u hu ↦ ?_))
  simp only [Pi.zero_apply]
  rw [nearestBSPDF_def, ite_eq_right_iff.mpr (fun (h : 0 < u) ↦ absurd h hu), ENNReal.ofReal_zero]

/-- Integrability of `u ↦ u ^ (2 * ε)` under `nearestBSMeasure lam_d` for `-1 < ε`. -/
theorem integrable_rpow_nearestBSMeasure {lam_d ε : ℝ} (hld : 0 < lam_d) (hε : -1 < ε) :
    Integrable (fun u : ℝ ↦ u ^ (2 * ε)) (nearestBSMeasure lam_d) := by
  rw [integrable_nearestBSMeasure_iff hld]
  have hgam := (Real.GammaIntegral_convergent (show 0 < ε + 1 by linarith)).div_const
    ((lam_d * Real.pi) ^ ε)
  refine hgam.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun z hz ↦ ?_))
  have hzp : 0 < z := hz
  have hlp : 0 < lam_d * Real.pi := mul_pos hld Real.pi_pos
  dsimp only
  rw [add_sub_cancel_right, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hzp.le hlp.le),
    show (1 / 2 : ℝ) * (2 * ε) = ε by ring, Real.div_rpow hzp.le hlp.le]
  ring

/-- Fractional moment `E[R ^ (2 * ε)] = Γ(ε + 1) / (lam_d * π) ^ ε` under
`nearestBSMeasure lam_d` for `-1 < ε`. -/
theorem integral_rpow_nearestBSMeasure {lam_d ε : ℝ} (hld : 0 < lam_d) (hε : -1 < ε) :
    ∫ u, u ^ (2 * ε) ∂nearestBSMeasure lam_d = Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε := by
  rw [integral_nearestBSMeasure_eq_exp_integral hld]
  have hlp : 0 < lam_d * Real.pi := mul_pos hld Real.pi_pos
  have hcongr :
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * Real.sqrt (z / (lam_d * Real.pi)) ^ (2 * ε) =
        ∫ z in Set.Ioi (0 : ℝ), (Real.exp (-z) * z ^ ((ε + 1) - 1)) / (lam_d * Real.pi) ^ ε := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hzp : 0 < z := hz
    rw [add_sub_cancel_right, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hzp.le hlp.le),
      show (1 / 2 : ℝ) * (2 * ε) = ε by ring, Real.div_rpow hzp.le hlp.le]
    ring
  rw [hcongr, integral_div, ← Real.Gamma_eq_integral (by linarith)]

/-- Independent marked PPP intensity measure `(planeLebesgue lam_s).prod (nearestBSMeasure lam_d)`
on `Plane × ℝ`. -/
def indepMarkedIntensity (lam_s lam_d : ℝ) : Measure (Plane × ℝ) :=
  (planeLebesgue lam_s).prod (nearestBSMeasure lam_d)

/-- Definitional equation for `indepMarkedIntensity`. -/
theorem indepMarkedIntensity_def (lam_s lam_d : ℝ) :
    indepMarkedIntensity lam_s lam_d = (planeLebesgue lam_s).prod (nearestBSMeasure lam_d) := by rfl

/-- Sigma-finiteness of `indepMarkedIntensity`. -/
theorem sigmaFinite_indepMarkedIntensity (lam_s lam_d : ℝ) :
    SigmaFinite (indepMarkedIntensity lam_s lam_d) := by
  rw [indepMarkedIntensity_def]
  infer_instance

/-- Scoped sigma-finiteness instance for `indepMarkedIntensity`. -/
scoped instance instSigmaFiniteIndepMarkedIntensity (lam_s lam_d : ℝ) :
    SigmaFinite (indepMarkedIntensity lam_s lam_d) :=
  sigmaFinite_indepMarkedIntensity lam_s lam_d

/-! ### Constants and Weibull exponential-integral series identities -/

/-- Spatial interference constant `θ ^ (2 / α) * Γ(1 - 2 / α) * Γ(1 + 2 / α)`. -/
def omegaDelta (θ α : ℝ) : ℝ :=
  θ ^ (2 / α) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + 2 / α)

/-- Definitional equation for `omegaDelta`. -/
theorem omegaDelta_def (θ α : ℝ) :
    omegaDelta θ α = θ ^ (2 / α) * Real.Gamma (1 - 2 / α) * Real.Gamma (1 + 2 / α) := by rfl

/-- Strict positivity of `omegaDelta θ α` for `0 < θ` and `2 < α`. -/
theorem omegaDelta_pos {θ α : ℝ} (hθ : 0 < θ) (hα : 2 < α) : 0 < omegaDelta θ α := by
  rw [omegaDelta_def]
  have hδα : 2 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have hδpos : 0 < 2 / α := div_pos zero_lt_two (by linarith)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hθ _) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Constant `C₁` in the independent marked-PPP cellular AoI approximation. -/
def cellularApproxC1 (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  (lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α * Real.Gamma (1 + ε)

/-- Definitional equation for `cellularApproxC1`. -/
theorem cellularApproxC1_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularApproxC1 lam_s lam_d θ α ε η F =
      (lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α * Real.Gamma (1 + ε) := by rfl

/-- Repaired constant `C₂` in the independent marked-PPP cellular AoI approximation, carrying
the exponent `2 / α - 1` on `1 - η / F`. -/
def cellularApproxC2 (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  (lam_s / lam_d) * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) *
    omegaDelta θ α * Real.Gamma (1 + ε)

/-- Definitional equation for `cellularApproxC2`. -/
theorem cellularApproxC2_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularApproxC2 lam_s lam_d θ α ε η F =
      (lam_s / lam_d) * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) *
        omegaDelta θ α * Real.Gamma (1 + ε) := by rfl

/-- Printed variant of `C₂` with unit exponent on `1 - η / F`. -/
def cellularApproxC2Printed (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  (lam_s / lam_d) * (η / (F : ℝ)) * (1 - η / (F : ℝ)) * omegaDelta θ α * Real.Gamma (1 + ε)

/-- Definitional equation for `cellularApproxC2Printed`. -/
theorem cellularApproxC2Printed_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularApproxC2Printed lam_s lam_d θ α ε η F =
      (lam_s / lam_d) * (η / (F : ℝ)) * (1 - η / (F : ℝ)) * omegaDelta θ α *
        Real.Gamma (1 + ε) := by rfl

private lemma integrableOn_exp_neg_add_mul_rpow {c ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + c * z ^ (1 - ε))) (Set.Ioi 0) := by
  let R : ℝ := max 1 ((2 * |c|) ^ ε⁻¹)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hmaj : IntegrableOn (fun z : ℝ ↦ Real.exp (|c| * R ^ (1 - ε)) * Real.exp (-(1 / 2) * z))
      (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
  refine hmaj.mono'
    (by fun_prop : Measurable (fun z : ℝ ↦ Real.exp (-z + c * z ^ (1 - ε)))).aestronglyMeasurable
    ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ ?_)
  have hzp : 0 < z := hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hbound : |c| * z ^ (1 - ε) ≤ |c| * R ^ (1 - ε) + 1 / 2 * z := by
    by_cases hzR : z ≤ R
    · have hpow : z ^ (1 - ε) ≤ R ^ (1 - ε) :=
        Real.rpow_le_rpow hzp.le hzR (sub_nonneg.mpr hε1)
      have h1 : |c| * z ^ (1 - ε) ≤ |c| * R ^ (1 - ε) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg c)
      linarith
    · have hRz : (2 * |c|) ^ ε⁻¹ ≤ z := (le_max_right _ _).trans (lt_of_not_ge hzR).le
      have hpow : ((2 * |c|) ^ ε⁻¹) ^ ε ≤ z ^ ε :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hRz hε0.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε0.ne', Real.rpow_one] at hpow
      have hcz : |c| * z ^ (1 - ε) ≤ 1 / 2 * z := by
        calc |c| * z ^ (1 - ε) ≤ (1 / 2 * z ^ ε) * z ^ (1 - ε) := by
              gcongr; linarith
          _ = 1 / 2 * (z ^ ε * z ^ (1 - ε)) := by ring
          _ = 1 / 2 * z := by rw [← Real.rpow_add hzp, add_sub_cancel, Real.rpow_one]
      have hnn : 0 ≤ |c| * R ^ (1 - ε) :=
        mul_nonneg (abs_nonneg c) (Real.rpow_nonneg hR0.le _)
      linarith
  have hle : c * z ^ (1 - ε) ≤ |c| * z ^ (1 - ε) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg hzp.le _)
  linarith

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable x).hasSum

/-- Weibull exponential-integral power-series identity on `(0, ∞)` for `0 < ε ≤ 1`. -/
theorem hasSum_integral_exp_neg_add_mul_rpow {c ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + c * z ^ (1 - ε))) (Set.Ioi 0) ∧
      HasSum (fun n : ℕ ↦ Real.Gamma (1 + (1 - ε) * n) / (n.factorial : ℝ) * c ^ n)
        (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c * z ^ (1 - ε))) := by
  refine ⟨integrableOn_exp_neg_add_mul_rpow hε0 hε1, ?_⟩
  let F : ℕ → ℝ → ℝ := fun n z ↦ Real.exp (-z) * ((c * z ^ (1 - ε)) ^ n / (n.factorial : ℝ))
  let bound : ℕ → ℝ → ℝ := fun n z ↦ Real.exp (-z) * ((|c| * z ^ (1 - ε)) ^ n / (n.factorial : ℝ))
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := by
    dsimp only [F]; fun_prop
  have h_bound (n : ℕ) :
      ∀ᵐ z ∂volume.restrict (Set.Ioi 0), ‖F n z‖ ≤ bound n z :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ by
      have hzp : 0 < z := hz
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < n.factorial), abs_pow, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hzp.le _)])
  have hbound_sum :
      ∀ᵐ z ∂volume.restrict (Set.Ioi 0), Summable fun n ↦ bound n z :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z _ ↦
      ((hasSum_pow_div_factorial (|c| * z ^ (1 - ε))).mul_left (Real.exp (-z))).summable)
  have hbound_int :
      Integrable (fun z ↦ ∑' n, bound n z) (volume.restrict (Set.Ioi 0)) := by
    refine (integrableOn_exp_neg_add_mul_rpow (c := |c|) hε0 hε1).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z _ ↦ ?_))
    dsimp only [bound]
    rw [Real.exp_add]
    exact ((hasSum_pow_div_factorial (|c| * z ^ (1 - ε))).mul_left (Real.exp (-z))).tsum_eq.symm
  have h_lim :
      ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
        HasSum (fun n ↦ F n z) (Real.exp (-z + c * z ^ (1 - ε))) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z _ ↦ by
      rw [Real.exp_add]
      exact (hasSum_pow_div_factorial (c * z ^ (1 - ε))).mul_left (Real.exp (-z)))
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas h_bound hbound_sum
    hbound_int h_lim
  refine hdom.congr_fun fun n ↦ ?_
  have hterm : (fun z : ℝ ↦ F n z) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun z ↦ (c ^ n / (n.factorial : ℝ)) * (Real.exp (-z) * z ^ ((1 + (1 - ε) * n) - 1)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun z hz ↦ by
      have hzp : 0 < z := hz
      dsimp only [F]
      rw [mul_pow, ← Real.rpow_natCast (z ^ (1 - ε)) n, ← Real.rpow_mul hzp.le, add_sub_cancel_left]
      ring)
  rw [integral_congr_ae hterm, integral_const_mul,
    ← Real.Gamma_eq_integral (by positivity : 0 < 1 + (1 - ε) * n)]
  ring

/-- Integrability of `z ↦ exp(-z + c * z)` on `(0, ∞)` when `c < 1`. -/
theorem integrableOn_exp_neg_add_mul {c : ℝ} (hc : c < 1) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + c * z)) (Set.Ioi 0) := by
  have heq : (fun z : ℝ ↦ Real.exp (-z + c * z)) = fun z ↦ Real.exp (-(1 - c) * z) := by
    ext z; congr 1; ring
  rw [heq]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

/-- Exact evaluation `∫_{(0, ∞)} exp(-z + c * z) dz = (1 - c)⁻¹` when `c < 1`. -/
theorem integral_exp_neg_add_mul_eq_inv {c : ℝ} (hc : c < 1) :
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c * z) = (1 - c)⁻¹ := by
  have heq : (fun z : ℝ ↦ Real.exp (-z + c * z)) = fun z ↦ Real.exp (-(1 - c) * z) := by
    ext z; congr 1; ring
  rw [heq, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
  field_simp [show (1 - c : ℝ) ≠ 0 by linarith]

/-- Geometric series identity for the `ε = 0` Weibull integral when `|c| < 1`. -/
theorem hasSum_integral_exp_neg_add_mul_zero {c : ℝ} (hc : |c| < 1) :
    HasSum (fun n : ℕ ↦ Real.Gamma (1 + (n : ℝ)) / (n.factorial : ℝ) * c ^ n)
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c * z)) := by
  have hc1 : c < 1 := (abs_lt.mp hc).2
  rw [integral_exp_neg_add_mul_eq_inv hc1]
  refine (hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hc)).congr_fun
    fun n ↦ ?_
  rw [add_comm 1 (n : ℝ), Real.Gamma_nat_eq_factorial,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-! ### Conditional and deconditioned moments for the independent marked PPP -/

private def markedKernel (c m r α ε θ : ℝ) (p : Plane × ℝ) : ℝ :=
  if 0 < p.2 then c / (m + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) else 0

private lemma measurable_markedKernel (c m r α ε θ : ℝ) :
    Measurable (markedKernel c m r α ε θ) := by
  unfold markedKernel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  have h1 : Measurable fun p : Plane × ℝ ↦ ‖p.1‖ ^ α :=
    (continuous_norm.comp continuous_fst).measurable.pow_const α
  have h2 : Measurable fun p : Plane × ℝ ↦ θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)) :=
    (measurable_const.mul (measurable_snd.pow_const _)).mul measurable_const
  exact measurable_const.div (measurable_const.add (h1.div h2))

private lemma markedKernel_nonneg {c m r α ε θ : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hθ : 0 < θ) (hr : 0 < r) (p : Plane × ℝ) :
    0 ≤ markedKernel c m r α ε θ p := by
  dsimp only [markedKernel]
  split_ifs with hp
  · have hW : 0 < θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)) :=
      mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hr _)
    have hden : 0 < m + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) := by
      have : 0 ≤ ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) :=
        div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hW.le
      linarith
    exact div_nonneg hc hden.le
  · exact le_rfl

private lemma inv_alpha_change_image {α : ℝ} (hα : 0 < α) :
    (fun t : ℝ ↦ t ^ α⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext ρ
  refine ⟨fun ⟨t, ht, heq⟩ ↦ heq ▸ Real.rpow_pos_of_pos ht _, fun hρ ↦ ?_⟩
  refine ⟨ρ ^ α, Real.rpow_pos_of_pos hρ _, ?_⟩
  dsimp only
  rw [← Real.rpow_mul (le_of_lt hρ), mul_inv_cancel₀ hα.ne', Real.rpow_one]

private lemma inv_alpha_change_injOn {α : ℝ} (hα : 0 < α) :
    Set.InjOn (fun t : ℝ ↦ t ^ α⁻¹) (Set.Ioi (0 : ℝ)) :=
  fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h := congrArg (fun ρ : ℝ ↦ ρ ^ α) heq
    dsimp only at h
    rwa [← Real.rpow_mul (Set.mem_Ioi.mp ht₁).le, ← Real.rpow_mul (Set.mem_Ioi.mp ht₂).le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one, Real.rpow_one] at h

private lemma inv_alpha_change_deriv {α t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ α⁻¹) (α⁻¹ * t ^ (α⁻¹ - 1)) (Set.Ioi 0) t :=
  (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).hasDerivWithinAt

private lemma slice_integrable_and_integral_markedKernel
    {lam_s c m r α ε θ u : ℝ} (hls : 0 < lam_s) (hm : 0 < m)
    (hθ : 0 < θ) (hα : 2 < α) (hr : 0 < r) (hu : 0 < u) :
    Integrable (fun x : Plane ↦ markedKernel c m r α ε θ (x, u)) (planeLebesgue lam_s) ∧
      ∫ x : Plane, markedKernel c m r α ε θ (x, u) ∂planeLebesgue lam_s =
        (lam_s * c * m ^ (2 / α - 1) * Real.pi * omegaDelta θ α * r ^ (2 * (1 - ε))) *
          u ^ (2 * ε) := by
  let W : ℝ := θ * u ^ (α * ε) * r ^ (α * (1 - ε))
  have hW : 0 < W := mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hu _)) (Real.rpow_pos_of_pos hr _)
  have hα0 : 0 < α := by linarith
  have hδ0 : 0 < 2 / α := div_pos zero_lt_two hα0
  have hδ1 : 2 / α < 1 := (div_lt_one hα0).mpr hα
  let g : ℝ → ℝ := fun ρ ↦ (c * W) / (m * W + ρ ^ α)
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  have hslice_eq : (fun x : Plane ↦ markedKernel c m r α ε θ (x, u)) = fun x ↦ g ‖x‖ := by
    ext x
    dsimp only [markedKernel, g]
    split_ifs
    change c / (m + ‖x‖ ^ α / W) = c * W / (m * W + ‖x‖ ^ α)
    field_simp [hW.ne']
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      |α⁻¹ * t ^ (α⁻¹ - 1)| • (t ^ α⁻¹ * g (t ^ α⁻¹)) =
        (c * W / α) * (t ^ (2 / α - 1) / (t + m * W)) := by
    intro t ht
    have htp : 0 < t := ht
    have hpow : (t ^ α⁻¹) ^ α = t := by
      rw [← Real.rpow_mul htp.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    have hpow2 : t ^ (α⁻¹ - 1) * t ^ α⁻¹ = t ^ (2 / α - 1) := by
      rw [← Real.rpow_add htp]
      congr 1; ring
    rw [smul_eq_mul, abs_of_pos (mul_pos (inv_pos.mpr hα0) (Real.rpow_pos_of_pos htp _))]
    dsimp only [g]
    rw [hpow]
    calc α⁻¹ * t ^ (α⁻¹ - 1) * (t ^ α⁻¹ * (c * W / (m * W + t)))
        = (c * W / α) * ((t ^ (α⁻¹ - 1) * t ^ α⁻¹) / (t + m * W)) := by
          rw [add_comm t (m * W)]; ring
      _ = (c * W / α) * (t ^ (2 / α - 1) / (t + m * W)) := by rw [hpow2]
  have hbeta_int :
      IntegrableOn (fun t : ℝ ↦ (c * W / α) * (t ^ (2 / α - 1) / (t + m * W))) (Set.Ioi 0) :=
    (integrableOn_rpow_div_add hδ0 hδ1 (mul_pos hm hW)).const_mul (c * W / α)
  have hrad_int : IntegrableOn (fun ρ : ℝ ↦ ρ * g ρ) (Set.Ioi 0) := by
    rw [← inv_alpha_change_image hα0, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun t ht ↦ inv_alpha_change_deriv ht) (inv_alpha_change_injOn hα0)]
    exact hbeta_int.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht ↦ (hpt t ht).symm))
  have hint_vol : Integrable (fun x : Plane ↦ g ‖x‖) volume :=
    (integrable_radial_plane_iff hg_meas).mpr hrad_int
  refine ⟨?_, ?_⟩
  · rw [hslice_eq, planeLebesgue_def]
    exact hint_vol.smul_measure ENNReal.ofReal_ne_top
  · rw [hslice_eq, planeLebesgue_def, integral_smul_measure, ENNReal.toReal_ofReal hls.le,
      smul_eq_mul, integral_radial_plane hg_meas hrad_int, ← inv_alpha_change_image hα0,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t ht ↦ inv_alpha_change_deriv ht) (inv_alpha_change_injOn hα0)]
    have hcongr :
        ∫ t in Set.Ioi (0 : ℝ), |α⁻¹ * t ^ (α⁻¹ - 1)| • (t ^ α⁻¹ * g (t ^ α⁻¹)) =
          ∫ t in Set.Ioi (0 : ℝ), (c * W / α) * (t ^ (2 / α - 1) / (t + m * W)) :=
      setIntegral_congr_fun measurableSet_Ioi hpt
    rw [hcongr, integral_const_mul, integral_rpow_div_add_gamma hδ0 hδ1 (mul_pos hm hW),
      Real.mul_rpow hm.le hW.le]
    have hW_pow : W * W ^ (2 / α - 1) = θ ^ (2 / α) * u ^ (2 * ε) * r ^ (2 * (1 - ε)) := by
      have h1 : W * W ^ (2 / α - 1) = W ^ (2 / α) := by
        calc W * W ^ (2 / α - 1) = W ^ (1 : ℝ) * W ^ (2 / α - 1) := by rw [Real.rpow_one]
          _ = W ^ (1 + (2 / α - 1)) := (Real.rpow_add hW 1 (2 / α - 1)).symm
          _ = W ^ (2 / α) := by ring_nf
      rw [h1]
      dsimp only [W]
      rw [Real.mul_rpow (mul_nonneg hθ.le (Real.rpow_nonneg hu.le _)) (Real.rpow_nonneg hr.le _),
        Real.mul_rpow hθ.le (Real.rpow_nonneg hu.le _),
        ← Real.rpow_mul hu.le, ← Real.rpow_mul hr.le,
        show α * ε * (2 / α) = 2 * ε by field_simp [hα0.ne'],
        show α * (1 - ε) * (2 / α) = 2 * (1 - ε) by field_simp [hα0.ne']]
    have hgam : (2 / α) * Real.Gamma (2 / α) = Real.Gamma (1 + 2 / α) := by
      rw [add_comm 1 (2 / α), Real.Gamma_add_one hδ0.ne']
    calc lam_s * (2 * Real.pi * (c * W / α *
          (m ^ (2 / α - 1) * W ^ (2 / α - 1) * (Real.Gamma (2 / α) * Real.Gamma (1 - 2 / α)))))
        = lam_s * c * m ^ (2 / α - 1) * Real.pi *
            (W * W ^ (2 / α - 1)) * Real.Gamma (1 - 2 / α) * ((2 / α) * Real.Gamma (2 / α)) := by
          ring
      _ = lam_s * c * m ^ (2 / α - 1) * Real.pi *
            (θ ^ (2 / α) * u ^ (2 * ε) * r ^ (2 * (1 - ε))) *
            Real.Gamma (1 - 2 / α) * Real.Gamma (1 + 2 / α) := by
          rw [hW_pow, hgam]
      _ = (lam_s * c * m ^ (2 / α - 1) * Real.pi * omegaDelta θ α * r ^ (2 * (1 - ε))) *
            u ^ (2 * ε) := by
          rw [omegaDelta_def]; ring

private lemma indepMarkedIntensity_integrable_and_integral_markedKernel
    {lam_s lam_d c m r α ε θ : ℝ} (hls : 0 < lam_s) (hld : 0 < lam_d) (hc : 0 ≤ c)
    (hm : 0 < m) (hθ : 0 < θ) (hα : 2 < α) (hε : -1 < ε) (hr : 0 < r) :
    Integrable (markedKernel c m r α ε θ) (indepMarkedIntensity lam_s lam_d) ∧
      ∫ p, markedKernel c m r α ε θ p ∂indepMarkedIntensity lam_s lam_d =
        lam_s * c * m ^ (2 / α - 1) * Real.pi * omegaDelta θ α *
          (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε)) := by
  let K : ℝ := lam_s * c * m ^ (2 / α - 1) * Real.pi * omegaDelta θ α * r ^ (2 * (1 - ε))
  have hint_u : Integrable (fun u : ℝ ↦ K * u ^ (2 * ε)) (nearestBSMeasure lam_d) :=
    (integrable_rpow_nearestBSMeasure hld hε).const_mul K
  have hslice_ae :
      ∀ᵐ u ∂nearestBSMeasure lam_d,
        Integrable (fun x : Plane ↦ markedKernel c m r α ε θ (x, u)) (planeLebesgue lam_s) ∧
          ∫ x : Plane, markedKernel c m r α ε θ (x, u) ∂planeLebesgue lam_s = K * u ^ (2 * ε) :=
    (ae_pos_nearestBSMeasure lam_d).mono fun u hu ↦
      slice_integrable_and_integral_markedKernel hls hm hθ hα hr hu
  have hint : Integrable (markedKernel c m r α ε θ) (indepMarkedIntensity lam_s lam_d) := by
    rw [indepMarkedIntensity_def, integrable_prod_iff'
      (measurable_markedKernel c m r α ε θ).aestronglyMeasurable]
    refine ⟨hslice_ae.mono fun u hu ↦ hu.1, hint_u.congr (hslice_ae.mono fun u hu ↦ ?_)⟩
    have hnorm :
        (fun x : Plane ↦ ‖markedKernel c m r α ε θ (x, u)‖) =
          fun x ↦ markedKernel c m r α ε θ (x, u) := by
      ext x; exact Real.norm_of_nonneg (markedKernel_nonneg hc hm hθ hr (x, u))
    dsimp only
    rw [hnorm, hu.2]
  refine ⟨hint, ?_⟩
  rw [indepMarkedIntensity_def, integral_prod_symm _ (by rwa [← indepMarkedIntensity_def])]
  calc ∫ u, (∫ x, markedKernel c m r α ε θ (x, u) ∂planeLebesgue lam_s) ∂nearestBSMeasure lam_d
      = ∫ u, K * u ^ (2 * ε) ∂nearestBSMeasure lam_d :=
        integral_congr_ae (hslice_ae.mono fun u hu ↦ hu.2)
    _ = K * ∫ u, u ^ (2 * ε) ∂nearestBSMeasure lam_d := integral_const_mul _ _
    _ = lam_s * c * m ^ (2 / α - 1) * Real.pi * omegaDelta θ α *
          (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε)) := by
        rw [integral_rpow_nearestBSMeasure hld hε]; dsimp only [K]; ring

private lemma ae_pos_snd_markedPPP
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂(M ω), 0 < p.2 := by
  let Sc : Set (Plane × ℝ) := Set.univ ×ˢ (Set.Ioi (0 : ℝ))ᶜ
  have hSc : MeasurableSet Sc := MeasurableSet.univ.prod measurableSet_Ioi.compl
  have hNBS0 : nearestBSMeasure lam_d (Set.Ioi 0)ᶜ = 0 :=
    ae_iff.mp (ae_pos_nearestBSMeasure lam_d)
  have hnull : indepMarkedIntensity lam_s lam_d Sc = 0 := by
    rw [indepMarkedIntensity_def, Measure.prod_prod, hNBS0, mul_zero]
  have hlaw := hM.hasLaw hSc (by rw [hnull]; exact ENNReal.zero_lt_top)
  rw [hnull, ENNReal.toNNReal_zero, poissonMeasure_zero,
    Measure.map_dirac' Measurable.of_discrete] at hlaw
  have hP0 : P {ω | M ω Sc ≠ 0} = 0 := by
    have hm : Measurable (fun ω ↦ M ω Sc) := (Measure.measurable_coe hSc).comp hM.measurable
    rw [show {ω | M ω Sc ≠ 0} = (fun ω ↦ M ω Sc) ⁻¹' {(0 : ℝ≥0∞)}ᶜ by ext ω; simp,
      ← Measure.map_apply hm (measurableSet_singleton (0 : ℝ≥0∞)).compl, hlaw.map_eq,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0∞)).compl]
    simp
  have hae0 : ∀ᵐ ω ∂P, M ω Sc = 0 := ae_iff.mpr hP0
  filter_upwards [hae0] with ω hω
  rw [ae_iff]
  change (M ω) {p : Plane × ℝ | ¬ (0 < p.2)} = 0
  rwa [show {p : Plane × ℝ | ¬ (0 < p.2)} = Sc by ext p; simp [Sc]]

private def cellularFactorClean (F : ℕ) (η r α ε θ : ℝ) (p : Plane × ℝ) : ℝ :=
  if 0 < p.2 then cellularFactor F η r α ε θ p else 1

private lemma measurable_cellularFactorClean (F : ℕ) (η r α ε θ : ℝ) :
    Measurable (cellularFactorClean F η r α ε θ) := by
  have hcf : Measurable (cellularFactor F η r α ε θ) := by
    have heq : cellularFactor F η r α ε θ =
        fun p : Plane × ℝ ↦
          1 - (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) :=
      funext (cellularFactor_def F η r α ε θ)
    rw [heq]
    have h1 : Measurable fun p : Plane × ℝ ↦ ‖p.1‖ ^ α :=
      (continuous_norm.comp continuous_fst).measurable.pow_const α
    have h2 : Measurable fun p : Plane × ℝ ↦ θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)) :=
      (measurable_const.mul (measurable_snd.pow_const _)).mul measurable_const
    exact measurable_const.sub (measurable_const.div (measurable_const.add (h1.div h2)))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) hcf measurable_const

private lemma cellularFactorClean_bounds {F : ℕ} (hF : 1 ≤ F) {η r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η < F) (hr : 0 < r) (hθ : 0 < θ) (p : Plane × ℝ) :
    0 < cellularFactorClean F η r α ε θ p ∧ cellularFactorClean F η r α ε θ p ≤ 1 := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have hβ1 : η / (F : ℝ) < 1 := (div_lt_one hFpos).mpr hηF
  have hβ0 : 0 ≤ η / (F : ℝ) := div_nonneg hη0 hFpos.le
  dsimp only [cellularFactorClean]
  split_ifs with hp
  · rw [cellularFactor_def]
    have hW : 0 < θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)) :=
      mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hr _)
    have hq : 0 ≤ ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hW.le
    have hden : 1 ≤ 1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) := by linarith
    have hdiv_lt : (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) <
        1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hdiv_nn :
        0 ≤ (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) :=
      div_nonneg hβ0 (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma one_sub_cellularFactorClean_eq (F : ℕ) (η r α ε θ : ℝ) (p : Plane × ℝ) :
    1 - cellularFactorClean F η r α ε θ p = markedKernel (η / (F : ℝ)) 1 r α ε θ p := by
  dsimp only [cellularFactorClean, markedKernel]
  split_ifs with hp
  · rw [cellularFactor_def]; ring
  · ring

private lemma inv_cellularFactorClean_sub_one_eq {F : ℕ} (hF : 1 ≤ F) {η r α ε θ : ℝ}
    (hηF : η < F) (hr : 0 < r) (hθ : 0 < θ) (p : Plane × ℝ) :
    (cellularFactorClean F η r α ε θ p)⁻¹ - 1 =
      markedKernel (η / (F : ℝ)) (1 - η / (F : ℝ)) r α ε θ p := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  dsimp only [cellularFactorClean, markedKernel]
  split_ifs with hp
  · rw [cellularFactor_def]
    have hW : 0 < θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)) :=
      mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hr _)
    set β : ℝ := η / (F : ℝ)
    set Q : ℝ := ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))
    have hQ : 0 ≤ Q := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hW.le
    have h1Q : 1 + Q ≠ 0 := by linarith
    have hden : 1 - β + Q ≠ 0 := by linarith [(div_lt_one hFpos).mpr hηF]
    have hsub : 1 - β / (1 + Q) = (1 - β + Q) / (1 + Q) := by
      calc 1 - β / (1 + Q) = (1 + Q) / (1 + Q) - β / (1 + Q) := by rw [div_self h1Q]
        _ = (1 - β + Q) / (1 + Q) := by rw [← sub_div]; congr 1; ring
    rw [hsub, inv_div]
    calc (1 + Q) / (1 - β + Q) - 1
        = (1 + Q) / (1 - β + Q) - (1 - β + Q) / (1 - β + Q) := by rw [div_self hden]
      _ = β / (1 - β + Q) := by rw [← sub_div]; congr 1; ring
  · norm_num

private lemma ae_cellularMuOfMeasure_eq_clean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (F : ℕ) (η r α ε θ : ℝ) :
    (fun ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)) =ᵐ[P]
      fun ω ↦ Real.exp (∫ p, Real.log (cellularFactorClean F η r α ε θ p) ∂M ω) := by
  filter_upwards [ae_pos_snd_markedPPP hM] with ω hω
  rw [cellularMuOfMeasure_def]
  congr 1
  refine integral_congr_ae (hω.mono fun p hp ↦ ?_)
  dsimp only [cellularFactorClean]
  split_ifs
  rfl

private lemma ae_inv_cellularMuOfMeasure_eq_clean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (F : ℕ) (η r α ε θ : ℝ) :
    (fun ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) =ᵐ[P]
      fun ω ↦ Real.exp (∫ p, Real.log (cellularFactorClean F η r α ε θ p)⁻¹ ∂M ω) := by
  filter_upwards [ae_pos_snd_markedPPP hM] with ω hω
  rw [cellularMuOfMeasure_def, ← Real.exp_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (hω.mono fun p hp ↦ ?_)
  dsimp only [cellularFactorClean]
  split_ifs
  rw [Real.log_inv]

private lemma cellular_marked_ppp_mu_pgfl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)) P ∧
      ∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P =
        Real.exp (-lam_s * (η / (F : ℝ)) * Real.pi * omegaDelta θ α *
          (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε))) := by
  have hker := indepMarkedIntensity_integrable_and_integral_markedKernel
    hls hld (div_nonneg hη0.le (by positivity : (0 : ℝ) ≤ (F : ℝ))) zero_lt_one hθ hα hε hr
  have hint_v : Integrable (fun p ↦ 1 - cellularFactorClean F η r α ε θ p)
      (indepMarkedIntensity lam_s lam_d) := by
    simpa only [one_sub_cellularFactorClean_eq] using hker.1
  have hpgfl := poisson_pgfl_le_one hM (measurable_cellularFactorClean F η r α ε θ)
    (fun p ↦ (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).1)
    (fun p ↦ (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).2) hint_v
  have hae := ae_cellularMuOfMeasure_eq_clean hM F η r α ε θ
  refine ⟨hpgfl.2.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hpgfl.2.2]
  simp_rw [one_sub_cellularFactorClean_eq]
  rw [hker.2, Real.one_rpow, mul_one]
  congr 1; ring

/-- Integrability of `ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)` under an independent
marked PPP. -/
theorem integrable_cellular_marked_ppp_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ cellularMuOfMeasure F η r α ε θ (M ω)) P :=
  (cellular_marked_ppp_mu_pgfl hM hls hld hθ hα hε hF hη0 hηF hr).1

/-- Conditional first moment `E[μ₀^Φ | r]` under an independent marked PPP. -/
theorem cellular_marked_ppp_mean_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, cellularMuOfMeasure F η r α ε θ (M ω) ∂P =
      Real.exp (-lam_s * (η / (F : ℝ)) * Real.pi * omegaDelta θ α *
        (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε))) :=
  (cellular_marked_ppp_mu_pgfl hM hls hld hθ hα hε hF hη0 hηF hr).2

private lemma cellular_marked_ppp_inv_mu_pgfl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) P ∧
      ∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P =
        Real.exp (lam_s * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * Real.pi *
          omegaDelta θ α * (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε))) := by
  have h1β : 0 < 1 - η / (F : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hηF)
  let vInv : Plane × ℝ → ℝ := fun p ↦ (cellularFactorClean F η r α ε θ p)⁻¹
  have hv_meas : Measurable vInv := (measurable_cellularFactorClean F η r α ε θ).inv
  have hker := indepMarkedIntensity_integrable_and_integral_markedKernel
    hls hld (div_nonneg hη0.le (by positivity : (0 : ℝ) ≤ (F : ℝ))) h1β hθ hα hε hr
  have hint_v : Integrable (fun p ↦ vInv p - 1) (indepMarkedIntensity lam_s lam_d) := by
    simpa only [vInv, inv_cellularFactorClean_sub_one_eq hF hηF hr hθ] using hker.1
  have hpgfl := poisson_pgfl_ge_one hM hv_meas
    (fun p ↦ (one_le_inv₀ (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).1).mpr
      (cellularFactorClean_bounds hF hη0.le hηF hr hθ p).2) hint_v
  have hae := ae_inv_cellularMuOfMeasure_eq_clean hM F η r α ε θ
  refine ⟨hpgfl.2.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hpgfl.2.2]
  simp_rw [vInv, inv_cellularFactorClean_sub_one_eq hF hηF hr hθ]
  rw [hker.2]

/-- Integrability of `ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹` under an independent
marked PPP. -/
theorem integrable_cellular_marked_ppp_inv_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) P :=
  (cellular_marked_ppp_inv_mu_pgfl hM hls hld hθ hα hε hF hη0 hηF hr).1

/-- Conditional inverse moment `E[(μ₀^Φ)⁻¹ | r]` under an independent marked PPP. -/
theorem cellular_marked_ppp_mean_inv_mu_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ ∂P =
      Real.exp (lam_s * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * Real.pi *
        omegaDelta θ α * (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε))) :=
  (cellular_marked_ppp_inv_mu_pgfl hM hls hld hθ hα hε hF hη0 hηF hr).2

private lemma cellular_marked_ppp_cond_avg_aoi_given_r
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P =
      ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
        Real.exp (-lam_s * (η / (F : ℝ)) * Real.pi * omegaDelta θ α *
          (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε))) +
        ((F : ℝ) / η) *
        Real.exp (lam_s * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * Real.pi *
          omegaDelta θ α * (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) * r ^ (2 * (1 - ε))) +
        (1 - (F : ℝ)) / 2 := by
  let := hM.isProbabilityMeasure
  have hint1 := integrable_cellular_marked_ppp_mu_given_r hM hls hld hθ hα hε hF hη0 hηF hr
  have hint2 := integrable_cellular_marked_ppp_inv_mu_given_r hM hls hld hθ hα hε hF hη0 hηF hr
  let a : ℝ := ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η
  let b : ℝ := (F : ℝ) / η
  let c : ℝ := (1 - (F : ℝ)) / 2
  have hrew : (fun ω ↦ conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω))) =
      fun ω ↦ (a * cellularMuOfMeasure F η r α ε θ (M ω) +
        b * (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) + c := by
    ext ω; rw [conditionalAvgAoI_def]; dsimp only [a, b, c]; ring
  rw [hrew, integral_add (f := fun ω ↦ a * cellularMuOfMeasure F η r α ε θ (M ω) +
      b * (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹) (g := fun _ ↦ c)
      ((hint1.const_mul a).add (hint2.const_mul b)) (integrable_const c),
    integral_add (f := fun ω ↦ a * cellularMuOfMeasure F η r α ε θ (M ω))
      (g := fun ω ↦ b * (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹)
      (hint1.const_mul a) (hint2.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    cellular_marked_ppp_mean_mu_given_r hM hls hld hθ hα hε hF hη0 hηF hr,
    cellular_marked_ppp_mean_inv_mu_given_r hM hls hld hθ hα hε hF hη0 hηF hr]

private lemma exponent_change_sqrt {lam_s lam_d c ωΔ ε z : ℝ}
    (hld : 0 < lam_d) (hz : 0 < z) :
    lam_s * c * Real.pi * ωΔ * (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) *
        (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 - ε)) =
      (lam_s / lam_d) * c * ωΔ * Real.Gamma (1 + ε) * z ^ (1 - ε) := by
  have hlp : 0 < lam_d * Real.pi := mul_pos hld Real.pi_pos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hz.le hlp.le),
    show (1 / 2 : ℝ) * (2 * (1 - ε)) = 1 - ε by ring, Real.div_rpow hz.le hlp.le,
    Real.rpow_sub hlp, Real.rpow_one, add_comm 1 ε]
  field_simp [hld.ne', Real.pi_pos.ne', (Real.rpow_pos_of_pos hlp ε).ne']

private lemma integral_Ioi_linear_exp_combo {f₁ f₂ : ℝ → ℝ} {a b c : ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Ioi 0)) (hf₂ : IntegrableOn f₂ (Set.Ioi 0)) :
    ∫ z in Set.Ioi (0 : ℝ), (a * f₁ z + b * f₂ z + c * Real.exp (-z)) =
      a * (∫ z in Set.Ioi (0 : ℝ), f₁ z) + b * (∫ z in Set.Ioi (0 : ℝ), f₂ z) + c := by
  have hf₃ : IntegrableOn (fun z : ℝ ↦ c * Real.exp (-z)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul c
  rw [integral_add (f := fun z ↦ a * f₁ z + b * f₂ z) (g := fun z ↦ c * Real.exp (-z))
      ((hf₁.const_mul a).add (hf₂.const_mul b)) hf₃,
    integral_add (f := fun z ↦ a * f₁ z) (g := fun z ↦ b * f₂ z)
      (hf₁.const_mul a) (hf₂.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

private lemma cond_avg_aoi_at_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε : -1 < ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) {z : ℝ} (hz : z ∈ Set.Ioi (0 : ℝ)) :
    Real.exp (-z) * (∫ ω, conditionalAvgAoI F η
        (cellularMuOfMeasure F η (Real.sqrt (z / (lam_d * Real.pi))) α ε θ (M ω)) ∂P) =
      (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) *
          Real.exp (-z - cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε)) +
        ((F : ℝ) / η) *
          Real.exp (-z + cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε)) +
        ((1 - (F : ℝ)) / 2) * Real.exp (-z) := by
  have hzp : 0 < z := hz
  have hrz : 0 < Real.sqrt (z / (lam_d * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos hzp (mul_pos hld Real.pi_pos))
  rw [cellular_marked_ppp_cond_avg_aoi_given_r hM hls hld hθ hα hε hF hη0 hηF hrz]
  have h1 : -lam_s * (η / (F : ℝ)) * Real.pi * omegaDelta θ α *
        (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) *
        (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 - ε)) =
      -cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε) := by
    have h := exponent_change_sqrt (lam_s := lam_s) (lam_d := lam_d)
      (c := η / (F : ℝ)) (ωΔ := omegaDelta θ α) (ε := ε) hld hzp
    rw [cellularApproxC1_def]; linarith
  have h2 : lam_s * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * Real.pi *
        omegaDelta θ α * (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) *
        (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 - ε)) =
      cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε) := by
    have h := exponent_change_sqrt (lam_s := lam_s) (lam_d := lam_d)
      (c := (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1))
      (ωΔ := omegaDelta θ α) (ε := ε) hld hzp
    rw [cellularApproxC2_def]
    rw [show lam_s * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * Real.pi *
        omegaDelta θ α * (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) *
        (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 - ε)) =
        lam_s * ((η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1)) * Real.pi *
        omegaDelta θ α * (Real.Gamma (ε + 1) / (lam_d * Real.pi) ^ ε) *
        (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 - ε)) by ring, h]
    ring
  rw [h1, h2]
  have hexp1 : Real.exp (-z) * Real.exp (-cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε)) =
      Real.exp (-z - cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-z) * Real.exp (cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε)) =
      Real.exp (-z + cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε)) := by
    rw [← Real.exp_add]
  calc Real.exp (-z) *
        (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
            Real.exp (-cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε)) +
          (F : ℝ) / η * Real.exp (cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε)) +
          (1 - (F : ℝ)) / 2)
      = (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) *
          (Real.exp (-z) * Real.exp (-cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
        ((F : ℝ) / η) *
          (Real.exp (-z) * Real.exp (cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
        ((1 - (F : ℝ)) / 2) * Real.exp (-z) := by ring
    _ = (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) *
          Real.exp (-z - cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε)) +
        ((F : ℝ) / η) * Real.exp (-z + cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε)) +
        ((1 - (F : ℝ)) / 2) * Real.exp (-z) := by rw [hexp1, hexp2]

/-- Repaired independent marked-PPP average AoI approximation (both integral and Weibull
power-series representations) for `0 < ε ≤ 1`. -/
theorem cellular_marked_ppp_avg_aoi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α ε η : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    (∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        ∂nearestBSMeasure lam_d =
      ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
        (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z - cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
        ((F : ℝ) / η) *
        (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z + cellularApproxC2 lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
        (1 - (F : ℝ)) / 2) ∧
    (∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        ∂nearestBSMeasure lam_d =
      (1 - (F : ℝ)) / 2 +
        ∑' n : ℕ, (Real.Gamma (1 + (1 - ε) * n) / (n.factorial : ℝ)) *
          (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
              (-cellularApproxC1 lam_s lam_d θ α ε η F) ^ n +
            ((F : ℝ) / η) * (cellularApproxC2 lam_s lam_d θ α ε η F) ^ n)) := by
  let C₁ : ℝ := cellularApproxC1 lam_s lam_d θ α ε η F
  let C₂ : ℝ := cellularApproxC2 lam_s lam_d θ α ε η F
  have hε_gt : -1 < ε := by linarith
  have hcongr :
      ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z) *
            (∫ ω, conditionalAvgAoI F η
              (cellularMuOfMeasure F η (Real.sqrt (z / (lam_d * Real.pi))) α ε θ (M ω)) ∂P) =
        ∫ z in Set.Ioi (0 : ℝ),
          (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) * Real.exp (-z - C₁ * z ^ (1 - ε)) +
            ((F : ℝ) / η) * Real.exp (-z + C₂ * z ^ (1 - ε)) +
            ((1 - (F : ℝ)) / 2) * Real.exp (-z) :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
      cond_avg_aoi_at_sqrt hM hls hld hθ hα hε_gt hF hη0 hηF hz
  have hs1 := hasSum_integral_exp_neg_add_mul_rpow (c := -C₁) hε0 hε1
  have hs2 := hasSum_integral_exp_neg_add_mul_rpow (c := C₂) hε0 hε1
  have hsub_rew :
      (fun z : ℝ ↦ Real.exp (-z - C₁ * z ^ (1 - ε))) =
        fun z : ℝ ↦ Real.exp (-z + (-C₁) * z ^ (1 - ε)) := by
    ext z; congr 1; ring
  have hint1 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z - C₁ * z ^ (1 - ε))) (Set.Ioi 0) := by
    rw [hsub_rew]; exact hs1.1
  have hint_eq :
      ∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
          ∂nearestBSMeasure lam_d =
        ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
            (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z - C₁ * z ^ (1 - ε))) +
          ((F : ℝ) / η) * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + C₂ * z ^ (1 - ε))) +
          (1 - (F : ℝ)) / 2 := by
    rw [integral_nearestBSMeasure_eq_exp_integral hld, hcongr]
    exact integral_Ioi_linear_exp_combo hint1 hs2.1
  refine ⟨hint_eq, ?_⟩
  have hs1' :
      HasSum (fun n : ℕ ↦
          (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) *
            (Real.Gamma (1 + (1 - ε) * n) / (n.factorial : ℝ) * (-C₁) ^ n))
        ((((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) *
          (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z - C₁ * z ^ (1 - ε)))) := by
    rw [hsub_rew]
    exact hs1.2.mul_left _
  have hs2' := hs2.2.mul_left ((F : ℝ) / η)
  have hsum' :
      HasSum (fun n : ℕ ↦ (Real.Gamma (1 + (1 - ε) * n) / (n.factorial : ℝ)) *
          (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η * (-C₁) ^ n + ((F : ℝ) / η) * C₂ ^ n))
        (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
            (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z - C₁ * z ^ (1 - ε))) +
          ((F : ℝ) / η) * (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + C₂ * z ^ (1 - ε)))) :=
    (hs1'.add hs2').congr_fun fun n ↦ by ring
  rw [hint_eq, ← hsum'.tsum_eq]
  ring

/-- Printed expression of the independent marked-PPP average AoI approximation using
`cellularApproxC2Printed`. -/
def cellularCor2Printed (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
      (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z - cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
    ((F : ℝ) / η) *
      (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z + cellularApproxC2Printed lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
    (1 - (F : ℝ)) / 2

/-- Definitional equation for `cellularCor2Printed`. -/
theorem cellularCor2Printed_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularCor2Printed lam_s lam_d θ α ε η F =
      ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
          (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z - cellularApproxC1 lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
        ((F : ℝ) / η) *
          (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z + cellularApproxC2Printed lam_s lam_d θ α ε η F * z ^ (1 - ε))) +
        (1 - (F : ℝ)) / 2 := by rfl

private lemma isPoissonRandomMeasure_indepMarkedPoissonLaw (lam_s lam_d : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (indepMarkedIntensity lam_s lam_d).poissonLaw id (indepMarkedIntensity lam_s lam_d) :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw _ hf

private lemma omegaDelta_one_four : omegaDelta 1 4 = Real.pi / 2 := by
  rw [omegaDelta_def, show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.one_rpow, one_mul,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show 1 + (1 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one] at hrefl
  calc Real.Gamma (1 / 2) * ((1 / 2 : ℝ) * Real.Gamma (1 / 2))
      = (1 / 2 : ℝ) * (Real.Gamma (1 / 2) * Real.Gamma (1 / 2)) := by ring
    _ = (1 / 2 : ℝ) * Real.pi := by rw [hrefl]
    _ = Real.pi / 2 := by ring

private lemma one_half_rpow_neg_half : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]

private lemma one_le_c2_witness :
    1 ≤ cellularApproxC2 1 1 1 4 0 (1 / 2) 1 := by
  rw [cellularApproxC2_def, omegaDelta_one_four]
  norm_num
  rw [one_half_rpow_neg_half]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsq : (4 : ℝ) ^ 2 < (Real.sqrt 2 * Real.pi) ^ 2 := by
    calc (4 : ℝ) ^ 2 < 2 * 3 ^ 2 := by norm_num
      _ < 2 * Real.pi ^ 2 := by nlinarith
      _ = (Real.sqrt 2 * Real.pi) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hlt : 4 < Real.sqrt 2 * Real.pi := by
    by_contra h
    push Not at h
    have hle : (Real.sqrt 2 * Real.pi) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    linarith
  linarith

private lemma not_tendsto_zero_lincomb_pow {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hx : 1 ≤ x) (hy : |y| < x) :
    ¬ Tendsto (fun n : ℕ ↦ A * x ^ n + B * y ^ n) atTop (𝓝 0) := by
  intro htend
  have hratio : Tendsto (fun n : ℕ ↦ B * (|y| / x) ^ n) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (abs_nonneg y) (by linarith))
      ((div_lt_one (by linarith)).mpr hy)
    simpa using h0.const_mul B
  have hbound : ∀ᶠ n in atTop, A / 2 ≤ ‖A * x ^ n + B * y ^ n‖ := by
    filter_upwards [hratio.eventually (gt_mem_nhds (half_pos hA))] with n hn
    have hxn : 1 ≤ x ^ n := one_le_pow₀ hx
    have h1 : ‖A * x ^ n‖ = A * x ^ n :=
      Real.norm_of_nonneg (mul_nonneg hA.le (pow_nonneg (by linarith) n))
    have h2 : ‖B * y ^ n‖ = B * |y| ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB, abs_pow]
    have htri : ‖A * x ^ n‖ - ‖B * y ^ n‖ ≤ ‖A * x ^ n + B * y ^ n‖ := by
      have h := norm_add_le (A * x ^ n + B * y ^ n) (-(B * y ^ n))
      rw [add_neg_cancel_right, norm_neg] at h
      linarith
    have hBy : B * |y| ^ n ≤ (A / 2) * x ^ n := by
      calc B * |y| ^ n = (B * (|y| / x) ^ n) * x ^ n := by
            rw [div_pow]; field_simp [(pow_pos (by linarith : 0 < x) n).ne']
        _ ≤ (A / 2) * x ^ n := by gcongr
    rw [h1, h2] at htri
    have hlow : (A / 2) * x ^ n ≤ A * x ^ n - B * |y| ^ n := by linarith
    calc A / 2 = (A / 2) * 1 := (mul_one _).symm
      _ ≤ (A / 2) * x ^ n := by gcongr
      _ ≤ A * x ^ n - B * |y| ^ n := hlow
      _ ≤ ‖A * x ^ n + B * y ^ n‖ := htri
  have hzero : Tendsto (fun n : ℕ ↦ ‖A * x ^ n + B * y ^ n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using htend.norm
  linarith [ge_of_tendsto hzero hbound]

/-- Non-summability of the `ε = 0` Corollary-2 series when `1 ≤ C₂` and `F = 1` (or `C₁ < C₂`). -/
theorem not_summable_cellular_cor2_series_at_zero {C₁ C₂ η : ℝ} {F : ℕ}
    (hF : 1 ≤ F) (hη : 0 < η) (hC2 : 1 ≤ C₂) (hsep : C₁ < C₂ ∨ F = 1) :
    ¬ Summable (fun n : ℕ ↦ (Real.Gamma (1 + (1 - (0 : ℝ)) * n) / (n.factorial : ℝ)) *
      (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η * (-C₁) ^ n + ((F : ℝ) / η) * C₂ ^ n)) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hsimp :
      (fun n : ℕ ↦ (Real.Gamma (1 + (1 - (0 : ℝ)) * n) / (n.factorial : ℝ)) *
        (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η * (-C₁) ^ n + ((F : ℝ) / η) * C₂ ^ n)) =
      fun n : ℕ ↦
        (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η * (-C₁) ^ n + ((F : ℝ) / η) * C₂ ^ n) := by
    ext n
    rw [sub_zero, one_mul, add_comm 1 (n : ℝ), Real.Gamma_nat_eq_factorial,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  rw [hsimp] at htend
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  have hB : 0 < (F : ℝ) / η := div_pos hFpos hη
  by_cases hF1 : F = 1
  · subst hF1
    simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, zero_add] at htend
    exact not_tendsto_zero_lincomb_pow (A := 1 / η) (B := 0) (x := C₂) (y := 0)
      (by simpa using hB) le_rfl hC2 (by simpa using (by linarith : (0 : ℝ) < C₂))
      (by simpa using htend)
  · have hlt : C₁ < C₂ := hsep.resolve_right hF1
    have hFgt : (1 : ℝ) < (F : ℝ) := by exact_mod_cast lt_of_le_of_ne hF (Ne.symm hF1)
    have hA : 0 < ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η :=
      mul_pos (div_pos (by nlinarith) (by positivity)) hη
    by_cases hC1_lt : |C₁| < C₂
    · exact not_tendsto_zero_lincomb_pow hB hA.le hC2 (by simpa using hC1_lt)
        (htend.congr fun n ↦ add_comm _ _)
    · have hC1_nonpos : C₁ ≤ 0 := by
        by_contra h
        exact hC1_lt (by rw [abs_of_pos (not_le.mp h)]; exact hlt)
      have hC2_le : C₂ ≤ -C₁ := by
        have h1 := le_of_not_gt hC1_lt
        rwa [abs_of_nonpos hC1_nonpos] at h1
      rcases eq_or_lt_of_le hC2_le with heq | hgt
      · exact not_tendsto_zero_lincomb_pow (y := 0) (add_pos hA hB) le_rfl hC2
          (by simpa using (by linarith : (0 : ℝ) < C₂))
          (htend.congr fun n ↦ by rw [← heq]; ring)
      · exact not_tendsto_zero_lincomb_pow hA hB.le (by linarith)
          (by rw [abs_of_pos (by linarith)]; exact hgt) htend

/-- Erratum counterexample for the printed Corollary-2 approximation: on the canonical
independent marked PPP at `(lam_s, lam_d, θ, α, η, F) = (1, 1, 1, 4, 1/2, 1)`, the exact
marked-PPP average AoI at `ε = 1` strictly exceeds the printed formula using
`cellularApproxC2Printed`, and at `ε = 0` we have `1 ≤ C₂` with a non-summable series. -/
theorem cellular_cor2_source_erratum_counterexample :
    TauCeti.Probability.IsPoissonRandomMeasure
      (indepMarkedIntensity 1 1).poissonLaw id (indepMarkedIntensity 1 1) ∧
    cellularCor2Printed 1 1 1 4 1 (1 / 2) 1 <
      ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2) (cellularMuOfMeasure 1 (1 / 2) r 4 1 1 ω)
          ∂(indepMarkedIntensity 1 1).poissonLaw) ∂nearestBSMeasure 1 ∧
    (1 ≤ cellularApproxC2 1 1 1 4 0 (1 / 2) 1 ∧
      ¬ Summable (fun n : ℕ ↦ (Real.Gamma (1 + (1 - (0 : ℝ)) * n) / (n.factorial : ℝ)) *
        (((1 : ℝ) ^ 2 - 1) / (12 * (1 : ℝ)) * (1 / 2) *
            (-cellularApproxC1 1 1 1 4 0 (1 / 2) 1) ^ n +
          ((1 : ℝ) / (1 / 2)) * (cellularApproxC2 1 1 1 4 0 (1 / 2) 1) ^ n))) := by
  have hM := isPoissonRandomMeasure_indepMarkedPoissonLaw 1 1
  have hns := not_summable_cellular_cor2_series_at_zero
    (C₁ := cellularApproxC1 1 1 1 4 0 (1 / 2) 1)
    (C₂ := cellularApproxC2 1 1 1 4 0 (1 / 2) 1)
    (η := 1 / 2) (F := 1) le_rfl (by norm_num) one_le_c2_witness (Or.inr rfl)
  simp only [Nat.cast_one] at hns
  refine ⟨hM, ?_, one_le_c2_witness, hns⟩
  have havg := (cellular_marked_ppp_avg_aoi (θ := 1) (α := 4) (ε := 1) (η := 1 / 2) (F := 1)
    hM zero_lt_one zero_lt_one zero_lt_one (by norm_num) zero_lt_one le_rfl le_rfl
    (by norm_num) (by norm_num)).1
  simp only [id_eq] at havg
  rw [havg, cellularCor2Printed_def]
  simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, zero_add, add_zero,
    Real.rpow_zero, mul_one]
  have heval (c : ℝ) : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c) = Real.exp c := by
    have h : (fun z : ℝ ↦ Real.exp (-z + c)) = fun z ↦ Real.exp c * Real.exp (-z) := by
      ext z; rw [add_comm, Real.exp_add]
    rw [h, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [heval, heval]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  rw [cellularApproxC2Printed_def, cellularApproxC2_def]
  simp only [Nat.cast_one]
  have hpow : (1 - (1 / 2 : ℝ) / (1 : ℝ)) < (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) := by
    norm_num
    rw [one_half_rpow_neg_half]
    have hgt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hω : 0 < omegaDelta 1 4 := omegaDelta_pos zero_lt_one (by norm_num)
  have hG : 0 < Real.Gamma (1 + (1 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  have hpos1 : (0 : ℝ) < (1 / 1 : ℝ) * ((1 / 2 : ℝ) / (1 : ℝ)) := by norm_num
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hpos1) hω) hG

/-! ### No Power Control (`ε = 0`) and Full Path Inversion (`ε = 1`) -/

/-- Exact no-power-control (`ε = 0`) average AoI in the finite regime under an independent
marked PPP. -/
theorem cellular_no_power_control_avg_aoi_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α η : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hlt : (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1) < 1) :
    ∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α 0 θ (M ω)) ∂P)
        ∂nearestBSMeasure lam_d =
      ((F : ℝ) / η) /
          (1 - (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
            (1 - η / (F : ℝ)) ^ (2 / α - 1)) +
        (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) /
          (1 + (lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α) +
        (1 - (F : ℝ)) / 2 := by
  let c₁ : ℝ := (lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α
  let c₂ : ℝ := (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1)
  have hc₁ : 0 < c₁ :=
    mul_pos (mul_pos (div_pos hls hld) (div_pos hη0 (by positivity))) (omegaDelta_pos hθ hα)
  have hcongr :
      ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z) *
            (∫ ω, conditionalAvgAoI F η
              (cellularMuOfMeasure F η (Real.sqrt (z / (lam_d * Real.pi))) α 0 θ (M ω)) ∂P) =
        ∫ z in Set.Ioi (0 : ℝ),
          (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η) * Real.exp (-z + (-c₁) * z) +
            ((F : ℝ) / η) * Real.exp (-z + c₂ * z) +
            ((1 - (F : ℝ)) / 2) * Real.exp (-z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [cond_avg_aoi_at_sqrt hM hls hld hθ hα (by norm_num) hF hη0 hηF hz,
      cellularApproxC1_def, cellularApproxC2_def, add_zero, Real.Gamma_one, mul_one, mul_one,
      sub_zero, Real.rpow_one]
    have h1 : -z - (lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α * z = -z + (-c₁) * z := by
      dsimp only [c₁]; ring
    have h2 : -z + (lam_s / lam_d) * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) *
        omegaDelta θ α * z = -z + c₂ * z := by
      dsimp only [c₂]; ring
    rw [h1, h2]
  have hint1 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z + (-c₁) * z)) (Set.Ioi 0) :=
    integrableOn_exp_neg_add_mul (by linarith)
  have hint2 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z + c₂ * z)) (Set.Ioi 0) :=
    integrableOn_exp_neg_add_mul hlt
  rw [integral_nearestBSMeasure_eq_exp_integral hld, hcongr,
    integral_Ioi_linear_exp_combo hint1 hint2,
    integral_exp_neg_add_mul_eq_inv (by linarith),
    integral_exp_neg_add_mul_eq_inv hlt,
    show 1 - (-c₁) = 1 + c₁ by ring, ← div_eq_mul_inv, ← div_eq_mul_inv]
  dsimp only [c₁, c₂]
  ring

/-- Divergence of the unconditional expected inverse success probability in the no-power-control
(`ε = 0`) regime when the spatial contention threshold is at least `1`. -/
theorem cellular_no_power_control_inv_mu_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α η : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F)
    (hge : 1 ≤ (lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
      (1 - η / (F : ℝ)) ^ (2 / α - 1)) :
    ∫⁻ r, (∫⁻ ω, ENNReal.ofReal (cellularMuOfMeasure F η r α 0 θ (M ω))⁻¹ ∂P)
        ∂nearestBSMeasure lam_d = ⊤ := by
  rw [lintegral_nearestBSMeasure_eq_exp_lintegral hld]
  have hcongr :
      ∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-z)) *
            (∫⁻ ω, ENNReal.ofReal
              (cellularMuOfMeasure F η (Real.sqrt (z / (lam_d * Real.pi))) α 0 θ (M ω))⁻¹ ∂P) =
        ∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-z + ((lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
            (1 - η / (F : ℝ)) ^ (2 / α - 1)) * z)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hzp : 0 < z := hz
    have hrz : 0 < Real.sqrt (z / (lam_d * Real.pi)) :=
      Real.sqrt_pos.mpr (div_pos hzp (mul_pos hld Real.pi_pos))
    have hint := integrable_cellular_marked_ppp_inv_mu_given_r hM hls hld hθ hα
      (by norm_num : (-1 : ℝ) < 0) hF hη0 hηF hrz
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (cellularMuOfMeasure F η
        (Real.sqrt (z / (lam_d * Real.pi))) α 0 θ (M ω))⁻¹ :=
      Eventually.of_forall fun ω ↦ by dsimp only; rw [cellularMuOfMeasure_def]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      cellular_marked_ppp_mean_inv_mu_given_r hM hls hld hθ hα (by norm_num : (-1 : ℝ) < 0)
        hF hη0 hηF hrz]
    have h := exponent_change_sqrt (lam_s := lam_s) (lam_d := lam_d)
      (c := (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1))
      (ωΔ := omegaDelta θ α) (ε := 0) hld hzp
    rw [add_zero, Real.Gamma_one, sub_zero, Real.rpow_one] at h
    have hexp :
        lam_s * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * Real.pi * omegaDelta θ α *
            (Real.Gamma (0 + 1) / (lam_d * Real.pi) ^ (0 : ℝ)) *
            (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 - (0 : ℝ))) =
          ((lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
            (1 - η / (F : ℝ)) ^ (2 / α - 1)) * z := by
      rw [sub_zero, show lam_s * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) * Real.pi *
          omegaDelta θ α * (Real.Gamma (0 + 1) / (lam_d * Real.pi) ^ (0 : ℝ)) *
          (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 : ℝ)) =
          lam_s * ((η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1)) * Real.pi * omegaDelta θ α *
          (Real.Gamma (0 + 1) / (lam_d * Real.pi) ^ (0 : ℝ)) *
          (Real.sqrt (z / (lam_d * Real.pi))) ^ (2 * (1 : ℝ)) by ring, h]
      ring
    rw [hexp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rw [hcongr]
  refine top_unique ?_
  have h1_le : ∫⁻ _ : ℝ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) ≤
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-z + ((lam_s / lam_d) * omegaDelta θ α * (η / (F : ℝ)) *
          (1 - η / (F : ℝ)) ^ (2 / α - 1)) * z)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun z hz ↦ ?_
    have hzp : 0 < z := hz
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    nlinarith
  have hvol : ∫⁻ _ : ℝ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) = ⊤ := by
    rw [setLIntegral_one, Real.volume_Ioi]
  exact hvol ▸ h1_le

/-- Full-path-inversion (`ε = 1`) specialization of the independent marked-PPP average AoI
approximation, using `Γ(1 + 1) = 1`. -/
theorem cellular_marked_ppp_full_inv_avg_aoi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}
    {lam_s lam_d θ α η : ℝ} {F : ℕ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (indepMarkedIntensity lam_s lam_d))
    (hls : 0 < lam_s) (hld : 0 < lam_d) (hθ : 0 < θ) (hα : 2 < α)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α 1 θ (M ω)) ∂P)
        ∂nearestBSMeasure lam_d =
      ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
          Real.exp (-(η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α) +
        ((F : ℝ) / η) *
          Real.exp ((η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α *
            (1 - η / (F : ℝ)) ^ (2 / α - 1)) +
        (1 - (F : ℝ)) / 2 := by
  have havg := (cellular_marked_ppp_avg_aoi hM hls hld hθ hα zero_lt_one le_rfl hF hη0 hηF).1
  rw [havg]
  have heval (c : ℝ) :
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c * z ^ (1 - (1 : ℝ))) = Real.exp c := by
    have hcongr :
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c * z ^ (1 - (1 : ℝ))) =
          ∫ z in Set.Ioi (0 : ℝ), Real.exp c * Real.exp (-z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [sub_self, Real.rpow_zero, mul_one, add_comm, Real.exp_add]
    rw [hcongr, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have heval' (c : ℝ) :
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z - c * z ^ (1 - (1 : ℝ))) = Real.exp (-c) := by
    have hcongr :
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z - c * z ^ (1 - (1 : ℝ))) =
          ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + (-c) * z ^ (1 - (1 : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      ring_nf
    rw [hcongr, heval (-c)]
  rw [heval', heval, cellularApproxC1_def, cellularApproxC2_def,
    show (1 + (1 : ℝ)) = 2 by norm_num, show Real.Gamma 2 = 1 by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, mul_one], mul_one, mul_one]
  have hc1 : -((lam_s / lam_d) * (η / (F : ℝ)) * omegaDelta θ α) =
      -(η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α := by ring
  have hc2 : (lam_s / lam_d) * (η / (F : ℝ)) * (1 - η / (F : ℝ)) ^ (2 / α - 1) *
        omegaDelta θ α =
      (η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α * (1 - η / (F : ℝ)) ^ (2 / α - 1) := by
    ring
  rw [hc1, hc2]

/-- Printed full-path-inversion approximation carrying the spurious factor `2` in the
exponential arguments. -/
def cellularFullInvApproxPrinted (lam_s lam_d θ α η : ℝ) (F : ℕ) : ℝ :=
  ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
      Real.exp (-(2 * η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α) +
    ((F : ℝ) / η) *
      Real.exp ((2 * η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α *
        (1 - η / (F : ℝ)) ^ (2 / α - 1)) +
    (1 - (F : ℝ)) / 2

/-- Definitional equation for `cellularFullInvApproxPrinted`. -/
theorem cellularFullInvApproxPrinted_def (lam_s lam_d θ α η : ℝ) (F : ℕ) :
    cellularFullInvApproxPrinted lam_s lam_d θ α η F =
      ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * η *
          Real.exp (-(2 * η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α) +
        ((F : ℝ) / η) *
          Real.exp ((2 * η * lam_s / ((F : ℝ) * lam_d)) * omegaDelta θ α *
            (1 - η / (F : ℝ)) ^ (2 / α - 1)) +
        (1 - (F : ℝ)) / 2 := by rfl

/-- Erratum counterexample for the printed full-path-inversion (`ε = 1`) approximation: on the
canonical independent marked PPP at `(lam_s, lam_d, θ, α, η, F) = (1, 1, 1, 4, 1/2, 1)`,
the actual `ε = 1` evaluation is strictly smaller than the printed expression carrying a
spurious factor of `2` in the exponents. -/
theorem cellular_full_inv_approx_source_erratum_counterexample :
    TauCeti.Probability.IsPoissonRandomMeasure
      (indepMarkedIntensity 1 1).poissonLaw id (indepMarkedIntensity 1 1) ∧
    ∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2) (cellularMuOfMeasure 1 (1 / 2) r 4 1 1 ω)
        ∂(indepMarkedIntensity 1 1).poissonLaw) ∂nearestBSMeasure 1 <
      cellularFullInvApproxPrinted 1 1 1 4 (1 / 2) 1 := by
  have hM := isPoissonRandomMeasure_indepMarkedPoissonLaw 1 1
  refine ⟨hM, ?_⟩
  have havg := cellular_marked_ppp_full_inv_avg_aoi (θ := 1) (α := 4) (η := 1 / 2) (F := 1)
    hM zero_lt_one zero_lt_one zero_lt_one (by norm_num) le_rfl (by norm_num) (by norm_num)
  simp only [id_eq] at havg
  rw [havg, cellularFullInvApproxPrinted_def]
  simp only [Nat.cast_one, one_pow, sub_self, zero_div, zero_mul, zero_add, add_zero]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  have hω : 0 < omegaDelta 1 4 := omegaDelta_pos zero_lt_one (by norm_num)
  have hrp : 0 < (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hpos : 0 < ((1 / 2 : ℝ) * 1 / ((1 : ℝ) * 1)) * omegaDelta 1 4 *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) := by positivity
  linarith [show 2 * (1 / 2 : ℝ) * 1 / ((1 : ℝ) * 1) * omegaDelta 1 4 *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) =
    2 * (((1 / 2 : ℝ) * 1 / ((1 : ℝ) * 1)) * omegaDelta 1 4 *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1)) by ring,
    show (1 / 2 : ℝ) * 1 / ((1 : ℝ) * 1) * omegaDelta 1 4 *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) =
    ((1 / 2 : ℝ) * 1 / ((1 : ℝ) * 1)) * omegaDelta 1 4 *
      (1 - (1 / 2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 4 - 1) by ring]

end Papers.arxiv_2303_03895
