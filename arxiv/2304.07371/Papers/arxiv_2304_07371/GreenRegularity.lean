module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.KernelAndGreen

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# $C^2$ Regularity and Polynomial Growth Bounds for the Green's Function

Formalizes the integrability of the ergodic spectral weight in Eq. (12) and proves $C^2$
regularity and polynomial growth bounds for $G(t)$, $\dot{G}(t)$, and $\ddot{G}(t)$ from
Alex V. Plyukhin, *"Nonergodic Brownian oscillator: High-frequency response"*, `arXiv:2304.07371v1`
(Phys. Rev. E 107, 044107, 2023), Section 2.

## Main declarations

- `Papers.arxiv_2304_07371.ergodicDenom_pos`
- `Papers.arxiv_2304_07371.integrableOn_ergodicIntegrand`
- `Papers.arxiv_2304_07371.continuous_ergodicGreen`
- `Papers.arxiv_2304_07371.abs_ergodicGreen_le`
- `Papers.arxiv_2304_07371.greenFn_contDiff_and_bounds`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2304_07371

/-- Positivity of the ergodic spectral denominator on $[0, 1]$ away from the critical frequency
$\omega = \omega_c$. -/
theorem ergodicDenom_pos {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (hcrit : ω ≠ criticalFreq ω₀) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 := by
  have hl_ne : 2 * (ω / ω₀) ^ 2 ≠ 1 := by
    intro heq
    apply hcrit
    have h2 : (ω / ω₀) ^ 2 = 1 / 2 := by linarith
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]
    have hl_pos : 0 < ω / ω₀ := div_pos hω hω₀
    have hpos_s : 0 < 1 / Real.sqrt 2 := by positivity
    have hl_eq : ω / ω₀ = 1 / Real.sqrt 2 := by nlinarith [sq_nonneg (ω / ω₀ - 1 / Real.sqrt 2)]
    rw [criticalFreq_def]
    field_simp [hω₀.ne'] at hl_eq ⊢
    linarith
  have hid : (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 =
      (2 * (ω / ω₀) ^ 2 - x ^ 2) ^ 2 + x ^ 2 * (1 - x ^ 2) := by ring
  rw [hid]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · norm_num; positivity
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · norm_num; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hl_ne)
    · have h1x : 0 < 1 - x ^ 2 := by nlinarith
      have hx_sq : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * (ω / ω₀) ^ 2 - x ^ 2)]

/-- Integrability of the ergodic spectral weight in $G_e(t)$ on $(0, 1)$ for all $\omega_0 > 0$
and $\omega > 0$, including the critical frequency $\omega = \omega_c$. -/
theorem integrableOn_ergodicIntegrand {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    IntegrableOn
      (fun x : ℝ ↦
        x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4))
      (Ioo 0 1) := by
  by_cases hcrit : ω = criticalFreq ω₀
  · subst hcrit
    have hl2 : (criticalFreq ω₀ / ω₀) ^ 2 = 1 / 2 := by
      rw [criticalFreq_def, show ω₀ / Real.sqrt 2 / ω₀ = 1 / Real.sqrt 2 by field_simp [hω₀.ne'],
        div_pow, one_pow, Real.sq_sqrt two_pos.le]
    have hl4 : (criticalFreq ω₀ / ω₀) ^ 4 = 1 / 4 := by
      calc (criticalFreq ω₀ / ω₀) ^ 4 = ((criticalFreq ω₀ / ω₀) ^ 2) ^ 2 := by ring
        _ = 1 / 4 := by rw [hl2]; norm_num
    have hw01 : IntegrableOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) := by
      rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by ring]
      exact (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 1 / 2) (by norm_num)).mono_set
        (Ioo_subset_Ioo (by norm_num) le_rfl)
    refine hw01.mono' ((ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hden : (1 - 4 * (criticalFreq ω₀ / ω₀) ^ 2) * x ^ 2 +
          4 * (criticalFreq ω₀ / ω₀) ^ 4 = 1 - x ^ 2 := by rw [hl2, hl4]; ring
      rw [hden]; nlinarith [hx.1, hx.2]).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden : (1 - 4 * (criticalFreq ω₀ / ω₀) ^ 2) * x ^ 2 +
        4 * (criticalFreq ω₀ / ω₀) ^ 4 = 1 - x ^ 2 := by rw [hl2, hl4]; ring
    have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
    have hsqrt_sq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
    have hinv_eq : (Real.sqrt (1 - x ^ 2))⁻¹ * (1 - x ^ 2) = Real.sqrt (1 - x ^ 2) :=
      calc (Real.sqrt (1 - x ^ 2))⁻¹ * (1 - x ^ 2)
          = (Real.sqrt (1 - x ^ 2))⁻¹ * (Real.sqrt (1 - x ^ 2) ^ 2) := by rw [hsqrt_sq]
        _ = Real.sqrt (1 - x ^ 2) := by
          rw [sq (Real.sqrt _), ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    rw [hden, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hx.1.le, abs_of_nonneg hsqrt_pos.le,
      abs_of_pos h1x, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow, div_le_iff₀ h1x]
    exact (mul_le_mul_of_nonneg_right hx.2.le hsqrt_pos.le).trans_eq
      ((one_mul _).trans hinv_eq.symm)
  · exact ((ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      (ergodicDenom_pos hω₀ hω hcrit hx).ne').intervalIntegrable_of_Icc zero_le_one).1.mono_set
      Ioo_subset_Ioc_self

private def ergodicWeightReg (ω₀ ω x : ℝ) : ℝ :=
  x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)

private lemma integrableOn_ergodicWeightReg {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    IntegrableOn (ergodicWeightReg ω₀ ω) (Ioo 0 1) :=
  integrableOn_ergodicIntegrand hω₀ hω

private lemma hasDerivAt_ergodicIntegralReg {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    {F F' : ℝ → ℝ → ℝ} (hFc : ∀ v, Continuous (F v)) (hF'c : ∀ v, Continuous (F' v))
    (hF_bd : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ v, |F v x| ≤ 1)
    (hF'_bd : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ v, |F' v x| ≤ ω₀)
    (hd : ∀ x v, HasDerivAt (fun s ↦ F s x) (F' v x) v) (u : ℝ) :
    HasDerivAt (fun v ↦ ∫ x in (0 : ℝ)..1, F v x * ergodicWeightReg ω₀ ω x)
      (∫ x in (0 : ℝ)..1, F' u x * ergodicWeightReg ω₀ ω x) u := by
  have hw := (integrableOn_ergodicWeightReg hω₀ hω).congr_set_ae Ioo_ae_eq_Ioc.symm
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 1))
    (F := fun v x ↦ F v x * ergodicWeightReg ω₀ ω x)
    (F' := fun v x ↦ F' v x * ergodicWeightReg ω₀ ω x)
    univ_mem (Eventually.of_forall fun v ↦ (hFc v).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (hw.bdd_mul (c := 1) (hFc u).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hF_bd x hx u))
    ((hF'c u).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx v _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hF'_bd x hx v) (abs_nonneg _))
    (hw.norm.const_mul ω₀)
    (Eventually.of_forall fun x v _ ↦ (hd x v).mul_const _)).2
  simpa only [intervalIntegral.integral_of_le zero_le_one] using h1

private def ergodicGreenDerivReg (ω₀ ω u : ℝ) : ℝ :=
  4 / Real.pi * ∫ x in (0 : ℝ)..1, Real.cos (x * ω₀ * u) * x * ergodicWeightReg ω₀ ω x

private def ergodicGreenDeriv2Reg (ω₀ ω u : ℝ) : ℝ :=
  -(4 * ω₀ / Real.pi) *
    ∫ x in (0 : ℝ)..1, Real.sin (x * ω₀ * u) * x ^ 2 * ergodicWeightReg ω₀ ω x

private def greenFnDerivReg (ω₀ ω u : ℝ) : ℝ :=
  if ω ≤ criticalFreq ω₀ then ergodicGreenDerivReg ω₀ ω u
  else ergodicGreenDerivReg ω₀ ω u +
    locModeAmp ω₀ ω * locModeFreq ω₀ ω * Real.cos (locModeFreq ω₀ ω * u)

private def greenFnDeriv2Reg (ω₀ ω u : ℝ) : ℝ :=
  if ω ≤ criticalFreq ω₀ then ergodicGreenDeriv2Reg ω₀ ω u
  else ergodicGreenDeriv2Reg ω₀ ω u -
    locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2 * Real.sin (locModeFreq ω₀ ω * u)

private lemma hasDerivAt_ergodicGreenReg {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) (u : ℝ) :
    HasDerivAt (ergodicGreen ω₀ ω) (ergodicGreenDerivReg ω₀ ω u) u := by
  have hd := (hasDerivAt_ergodicIntegralReg hω₀ hω (F := fun v x ↦ Real.sin (x * ω₀ * v))
    (F' := fun v x ↦ Real.cos (x * ω₀ * v) * (x * ω₀)) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (fun _ _ _ ↦ Real.abs_sin_le_one _)
    (fun x hx v ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1.le, abs_of_pos hω₀]
      exact (mul_le_of_le_one_left (mul_nonneg hx.1.le hω₀.le) (Real.abs_cos_le_one _)).trans
        (mul_le_of_le_one_left hω₀.le hx.2))
    (fun x v ↦ by
      simpa using (((hasDerivAt_id' v).const_mul (x * ω₀)).sin).congr_deriv (by ring))
    u).const_mul (4 / (Real.pi * ω₀))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_deriv ?_
  · rw [ergodicGreen_def]; congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [ergodicWeightReg]; ring
  · rw [ergodicGreenDerivReg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by field_simp [hω₀.ne']

/-- Continuity of the ergodic component $G_e(u)$ on $\mathbb{R}$ for $\omega_0 > 0, \omega > 0$. -/
theorem continuous_ergodicGreen {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    Continuous (ergodicGreen ω₀ ω) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_ergodicGreenReg hω₀ hω u).continuousAt

/-- Uniform global bound on $|G_e(u)|$ for $\omega_0 > 0$ and $\omega > 0$. -/
theorem abs_ergodicGreen_le {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |ergodicGreen ω₀ ω u| ≤ M := by
  have hw := (integrableOn_ergodicWeightReg hω₀ hω).congr_set_ae Ioo_ae_eq_Ioc.symm
  refine ⟨4 / (Real.pi * ω₀) * ∫ x in Ioc (0 : ℝ) 1, |ergodicWeightReg ω₀ ω x|,
    by positivity, fun u ↦ ?_⟩
  rw [ergodicGreen_def, abs_mul, abs_of_pos (by positivity : 0 < 4 / (Real.pi * ω₀)),
    intervalIntegral.integral_of_le zero_le_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  have hsin_w : IntegrableOn (fun x : ℝ ↦ Real.sin (x * ω₀ * u) * x * Real.sqrt (1 - x ^ 2) /
      ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)) (Ioc 0 1) := by
    refine hw.norm.mono'
      (((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (x * ω₀ * u)).aestronglyMeasurable.mul
        hw.aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ by dsimp [ergodicWeightReg]; ring)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    rw [Real.norm_eq_abs, show Real.sin (x * ω₀ * u) * x * Real.sqrt (1 - x ^ 2) /
      ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) =
      Real.sin (x * ω₀ * u) * ergodicWeightReg ω₀ ω x by dsimp [ergodicWeightReg]; ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hsin_w.norm hw.norm ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
  rw [Real.norm_eq_abs, show Real.sin (x * ω₀ * u) * x * Real.sqrt (1 - x ^ 2) /
    ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) =
    Real.sin (x * ω₀ * u) * ergodicWeightReg ω₀ ω x by dsimp [ergodicWeightReg]; ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma hasDerivAt_ergodicGreenDerivReg {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) (u : ℝ) :
    HasDerivAt (ergodicGreenDerivReg ω₀ ω) (ergodicGreenDeriv2Reg ω₀ ω u) u := by
  have hd := (hasDerivAt_ergodicIntegralReg hω₀ hω (F := fun v x ↦ Real.cos (x * ω₀ * v) * x)
    (F' := fun v x ↦ -(Real.sin (x * ω₀ * v) * (x * ω₀)) * x)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (fun x hx v ↦ by
      rw [abs_mul, abs_of_nonneg hx.1.le]
      exact (mul_le_of_le_one_left hx.1.le (Real.abs_cos_le_one _)).trans hx.2)
    (fun x hx v ↦ by
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hx.1.le, abs_of_pos hω₀]
      have h1 : |Real.sin (x * ω₀ * v)| * (x * ω₀) * x ≤ x * ω₀ * x :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (mul_nonneg hx.1.le hω₀.le) (Real.abs_sin_le_one _)) hx.1.le
      have h2 : x * x ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith)
    (fun x v ↦ by
      simpa using ((((hasDerivAt_id' v).const_mul (x * ω₀)).cos).mul_const x).congr_deriv (by ring))
    u).const_mul (4 / Real.pi)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [ergodicGreenDeriv2Reg, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma contDiff_greenFn_and_bound {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    ContDiff ℝ 2 (greenFn ω₀ ω) ∧ deriv (greenFn ω₀ ω) = greenFnDerivReg ω₀ ω ∧
      deriv (greenFnDerivReg ω₀ ω) = greenFnDeriv2Reg ω₀ ω ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |greenFnDeriv2Reg ω₀ ω u| ≤ M := by
  have hdG : ∀ u, HasDerivAt (greenFn ω₀ ω) (greenFnDerivReg ω₀ ω u) u := by
    intro u; by_cases hle : ω ≤ criticalFreq ω₀
    · rw [show greenFn ω₀ ω = ergodicGreen ω₀ ω from funext (greenFn_eq_ergodicGreen hle),
        greenFnDerivReg, ite_eq_left hle]
      exact hasDerivAt_ergodicGreenReg hω₀ hω u
    · push Not at hle
      rw [show greenFn ω₀ ω = fun v ↦
          ergodicGreen ω₀ ω v + locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * v) from
        funext (greenFn_eq_ergodicGreen_add hle), greenFnDerivReg, ite_eq_right (not_le.mpr hle)]
      exact (hasDerivAt_ergodicGreenReg hω₀ hω u).add (by
        simpa using ((((hasDerivAt_id' u).const_mul (locModeFreq ω₀ ω)).sin).const_mul
          (locModeAmp ω₀ ω)).congr_deriv (by ring))
  have hdG' : ∀ u, HasDerivAt (greenFnDerivReg ω₀ ω) (greenFnDeriv2Reg ω₀ ω u) u := by
    intro u; by_cases hle : ω ≤ criticalFreq ω₀
    · rw [show greenFnDerivReg ω₀ ω = ergodicGreenDerivReg ω₀ ω by
          ext v; simp [greenFnDerivReg, hle],
        greenFnDeriv2Reg, ite_eq_left hle]
      exact hasDerivAt_ergodicGreenDerivReg hω₀ hω u
    · push Not at hle
      rw [show greenFnDerivReg ω₀ ω = fun v ↦ ergodicGreenDerivReg ω₀ ω v +
          locModeAmp ω₀ ω * locModeFreq ω₀ ω * Real.cos (locModeFreq ω₀ ω * v) by
        ext v; simp [greenFnDerivReg, not_le.mpr hle],
        greenFnDeriv2Reg, ite_eq_right (not_le.mpr hle)]
      exact ((hasDerivAt_ergodicGreenDerivReg hω₀ hω u).add
        ((((hasDerivAt_id' u).const_mul (locModeFreq ω₀ ω)).cos).const_mul
          (locModeAmp ω₀ ω * locModeFreq ω₀ ω))).congr_deriv (by ring)
  have hcont2 : Continuous (greenFnDeriv2Reg ω₀ ω) := by
    have hc_erg : Continuous (ergodicGreenDeriv2Reg ω₀ ω) := by
      have hw := (integrableOn_ergodicWeightReg hω₀ hω).congr_set_ae Ioo_ae_eq_Ioc.symm
      have hc_int : Continuous fun u : ℝ ↦
          ∫ x in Ioc (0 : ℝ) 1, Real.sin (x * ω₀ * u) * x ^ 2 * ergodicWeightReg ω₀ ω x :=
        MeasureTheory.continuous_of_dominated (bound := fun x ↦ |ergodicWeightReg ω₀ ω x|)
          (fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hw.aestronglyMeasurable)
          (fun u ↦ by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hx.1.le]
            exact mul_le_of_le_one_left (abs_nonneg _)
              ((mul_le_of_le_one_left (sq_nonneg x) (Real.abs_sin_le_one _)).trans
                (by nlinarith [hx.1, hx.2])))
          hw.norm (Eventually.of_forall fun _ ↦ by fun_prop)
      rw [show ergodicGreenDeriv2Reg ω₀ ω = fun u ↦ -(4 * ω₀ / Real.pi) *
          ∫ x in Ioc (0 : ℝ) 1, Real.sin (x * ω₀ * u) * x ^ 2 * ergodicWeightReg ω₀ ω x by
        ext u; rw [ergodicGreenDeriv2Reg, intervalIntegral.integral_of_le zero_le_one]]
      exact continuous_const.mul hc_int
    by_cases hle : ω ≤ criticalFreq ω₀
    · rw [show greenFnDeriv2Reg ω₀ ω = ergodicGreenDeriv2Reg ω₀ ω by
          ext v; simp [greenFnDeriv2Reg, hle]]
      exact hc_erg
    · rw [show greenFnDeriv2Reg ω₀ ω = fun v ↦ ergodicGreenDeriv2Reg ω₀ ω v -
          locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2 * Real.sin (locModeFreq ω₀ ω * v) by
        ext v; simp [greenFnDeriv2Reg, hle]]
      exact hc_erg.sub (by fun_prop)
  have hd1 : deriv (greenFn ω₀ ω) = greenFnDerivReg ω₀ ω := funext fun u ↦ (hdG u).deriv
  have hd2 : deriv (greenFnDerivReg ω₀ ω) = greenFnDeriv2Reg ω₀ ω := funext fun u ↦ (hdG' u).deriv
  have hcd : ContDiff ℝ 2 (greenFn ω₀ ω) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hdG u).differentiableAt, by simp, ?_⟩
    rw [hd1]
    exact contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hdG' u).differentiableAt, by rw [hd2]; exact hcont2⟩
  have hw := (integrableOn_ergodicWeightReg hω₀ hω).congr_set_ae Ioo_ae_eq_Ioc.symm
  let M₀ : ℝ := 4 * ω₀ / Real.pi * ∫ x in Ioc (0 : ℝ) 1, |ergodicWeightReg ω₀ ω x|
  refine ⟨hcd, hd1, hd2, M₀ + |locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2|, by positivity, fun u ↦ ?_⟩
  have hM₀ : |ergodicGreenDeriv2Reg ω₀ ω u| ≤ M₀ := by
    rw [ergodicGreenDeriv2Reg, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 * ω₀ / Real.pi),
      intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
    have hsin_w : IntegrableOn (fun x : ℝ ↦
        Real.sin (x * ω₀ * u) * x ^ 2 * ergodicWeightReg ω₀ ω x) (Ioc 0 1) := by
      refine hw.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hw.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hx.1.le]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (sq_nonneg x) (Real.abs_sin_le_one _)).trans
          (by nlinarith [hx.1, hx.2]))
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_mono_ae hsin_w.norm hw.norm ?_)) (by positivity)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hx.1.le]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (sq_nonneg x) (Real.abs_sin_le_one _)).trans
        (by nlinarith [hx.1, hx.2]))
  by_cases hle : ω ≤ criticalFreq ω₀
  · simp only [greenFnDeriv2Reg, hle, ↓reduceIte]
    linarith [hM₀, abs_nonneg (locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2)]
  · simp only [greenFnDeriv2Reg, hle, ↓reduceIte]
    calc |ergodicGreenDeriv2Reg ω₀ ω u -
          locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2 * Real.sin (locModeFreq ω₀ ω * u)|
        ≤ |ergodicGreenDeriv2Reg ω₀ ω u| +
            |locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2 * Real.sin (locModeFreq ω₀ ω * u)| :=
          abs_sub _ _
      _ ≤ M₀ + |locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2| * 1 := by
          rw [abs_mul]; gcongr; exact Real.abs_sin_le_one _
      _ = M₀ + |locModeAmp ω₀ ω * (locModeFreq ω₀ ω) ^ 2| := by ring

private lemma greenFn_bounds_of_contDiff {ω₀ ω M₂ : ℝ} (_hM₂_nn : 0 ≤ M₂)
    (hcd : ContDiff ℝ 2 (greenFn ω₀ ω))
    (hd1 : deriv (greenFn ω₀ ω) = greenFnDerivReg ω₀ ω)
    (hd2 : deriv (greenFnDerivReg ω₀ ω) = greenFnDeriv2Reg ω₀ ω)
    (hM₂ : ∀ u : ℝ, |greenFnDeriv2Reg ω₀ ω u| ≤ M₂) :
    (∀ u : ℝ, |deriv (greenFn ω₀ ω) u| ≤ |deriv (greenFn ω₀ ω) 0| + M₂ * |u|) ∧
      (∀ u : ℝ, |greenFn ω₀ ω u| ≤ |deriv (greenFn ω₀ ω) 0| * |u| + M₂ * |u| ^ 2) := by
  let G := greenFn ω₀ ω; let G' := greenFnDerivReg ω₀ ω; let G'' := greenFnDeriv2Reg ω₀ ω
  have hdG : ∀ u, HasDerivAt G (G' u) u :=
    fun u ↦ ((hcd.differentiable (by norm_num) u).hasDerivAt).congr_deriv (congrFun hd1 u)
  have hdG' : ∀ u, HasDerivAt G' (G'' u) u := by
    intro u
    have hcd1 : ContDiff ℝ 1 G' := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv] at hcd
      have h := hcd.2.2; rwa [hd1] at h
    exact ((hcd1.differentiable one_ne_zero u).hasDerivAt).congr_deriv (congrFun hd2 u)
  have hG'_bdd : ∀ u : ℝ, |G' u| ≤ |G' 0| + M₂ * |u| := by
    intro u
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G') (f' := G'') (s := univ) (fun x _ ↦ (hdG' x).hasDerivWithinAt)
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hM₂ x)
      convex_univ trivial trivial (x := 0) (y := u)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hlip
    linarith [abs_sub_abs_le_abs_sub (G' u) (G' 0)]
  have hG_bdd : ∀ u : ℝ, |G u| ≤ |G' 0| * |u| + M₂ * |u| ^ 2 := by
    intro u
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := G') (s := uIcc 0 u) (fun x _ ↦ (hdG x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hx_le : |x| ≤ |u| := by
          rcases le_total 0 u with hu | hu
          · rw [uIcc_of_le hu] at hx; rw [abs_of_nonneg hx.1, abs_of_nonneg hu]; exact hx.2
          · rw [uIcc_of_ge hu] at hx; rw [abs_of_nonpos hx.2, abs_of_nonpos hu]; linarith [hx.1]
        calc |G' x| ≤ |G' 0| + M₂ * |x| := hG'_bdd x
          _ ≤ |G' 0| + M₂ * |u| := by gcongr)
      (convex_uIcc 0 u) left_mem_uIcc right_mem_uIcc (x := 0) (y := u)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, show G 0 = 0 from greenFn_zero ω₀ ω,
      sub_zero] at hlip
    calc |G u| ≤ (|G' 0| + M₂ * |u|) * |u| := hlip
      _ = |G' 0| * |u| + M₂ * |u| ^ 2 := by ring
  exact ⟨fun u ↦ by rw [hd1]; exact hG'_bdd u, fun u ↦ by rw [hd1]; exact hG_bdd u⟩

/-- $C^2$ regularity and polynomial growth bounds for the Green's function $G(u)$ and its first
two derivatives when $\omega_0 > 0$ and $\omega > 0$. -/
theorem greenFn_contDiff_and_bounds {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    ContDiff ℝ 2 (greenFn ω₀ ω) ∧
      ∃ M₂ : ℝ, 0 ≤ M₂ ∧
        (∀ u : ℝ, |deriv (deriv (greenFn ω₀ ω)) u| ≤ M₂) ∧
        (∀ u : ℝ, |deriv (greenFn ω₀ ω) u| ≤ |deriv (greenFn ω₀ ω) 0| + M₂ * |u|) ∧
        (∀ u : ℝ, |greenFn ω₀ ω u| ≤ |deriv (greenFn ω₀ ω) 0| * |u| + M₂ * |u| ^ 2) := by
  obtain ⟨hcd, hd1, hd2, M₂, hM₂_nn, hM₂⟩ := contDiff_greenFn_and_bound hω₀ hω
  obtain ⟨hG'_bdd, hG_bdd⟩ := greenFn_bounds_of_contDiff hM₂_nn hcd hd1 hd2 hM₂
  exact ⟨hcd, M₂, hM₂_nn, fun u ↦ by rw [hd1, hd2]; exact hM₂ u, hG'_bdd, hG_bdd⟩

end Papers.arxiv_2304_07371

end
end
