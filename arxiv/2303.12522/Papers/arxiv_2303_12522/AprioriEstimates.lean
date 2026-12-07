module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.FisherIdentity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Nonlinear A Priori Estimates and Gronwall Closure (`arXiv:2303.12522`)

This module formalizes the nonlinear interpolation estimates and Gronwall exponential closure from
Section 3 of Bies and Cieślak (`arXiv:2303.12522`):

* `Papers.«arxiv-2303.12522».agmon_linfty_sq_le_of_left_zero`: 1D Agmon / Gagliardo--Nirenberg
  $L^\infty$ interpolation bound $w(x)^2 \le 2 \|w\|_{L^2} \|w_x\|_{L^2}$ for $w(a) = 0$.
* `Papers.«arxiv-2303.12522».sqrt_grad_fourth_bound`: Proposition 3.3,
  $(\int_a^b (\theta^{1/2})_x^2\,dx)^2 \le c \int_a^b \theta [(\log\theta)_{xx}]^2\,dx$.
* `Papers.«arxiv-2303.12522».fisher_rhs_bound`,
  `Papers.«arxiv-2303.12522».fisher_rhs_bound_global`: Proposition 3.2,
  $\epsilon, \epsilon_1$ nonlinear coupling bound on
  $\frac{\mu}{2}\int_a^b \frac{\theta_x^2}{\theta} u_{tx}\,dx$.
* `Papers.«arxiv-2303.12522».apriori_fisher_exponential_bound`,
  `Papers.«arxiv-2303.12522».apriori_fisher_exponential_bound_global`: Theorem 3.4,
  Gronwall exponential bound on $\int_a^b (\theta^{1/2})_x^2 + u_{tx}^2 + u_{xx}^2\,dx$.

## Source correspondence

* `main.tex`:
  * Proposition 3.2: `fisher_rhs_bound`, `fisher_rhs_bound_global`.
  * Proposition 3.3: `sqrt_grad_fourth_bound`.
  * Theorem 3.4: `apriori_fisher_exponential_bound`, `apriori_fisher_exponential_bound_global`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Private Helpers -/

section Helpers

private lemma nhds_mem_Icc_of_Ioo_ae {a b x : ℝ} (hx : x ∈ Ioo a b) : Icc a b ∈ 𝓝 x :=
  Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self

private lemma memLp_two_Ioo_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound ((hf.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma memLp_two_Ioo_of_continuousOn_ae {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma two_mul_abs_le_young {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    2 * |x * y| ≤ η * x ^ 2 + y ^ 2 / η := by
  have hsq : 0 ≤ (Real.sqrt η * |x| - |y| / Real.sqrt η) ^ 2 := sq_nonneg _
  have hs_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hs_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  rw [abs_mul]
  have hcalc : (Real.sqrt η * |x| - |y| / Real.sqrt η) ^ 2 =
      η * x ^ 2 + y ^ 2 / η - 2 * (|x| * |y|) := by
    have h1 : (Real.sqrt η * |x|) ^ 2 = η * x ^ 2 := by
      rw [mul_pow, hs_sq, sq_abs]
    have h2 : (|y| / Real.sqrt η) ^ 2 = y ^ 2 / η := by
      rw [div_pow, hs_sq, sq_abs]
    have h3 : 2 * (Real.sqrt η * |x|) * (|y| / Real.sqrt η) = 2 * (|x| * |y|) := by
      field_simp
    linarith [show (Real.sqrt η * |x| - |y| / Real.sqrt η) ^ 2 =
      (Real.sqrt η * |x|) ^ 2 + (|y| / Real.sqrt η) ^ 2 -
        2 * (Real.sqrt η * |x|) * (|y| / Real.sqrt η) by ring]
  linarith

private lemma ibp_zero_boundary_Ioo_ae {a b : ℝ} (hab : a ≤ b) {f g f' g' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hf'_cont : ContinuousOn f' (Icc a b)) (hg'_cont : ContinuousOn g' (Icc a b))
    (hbc : f b * g b = f a * g a) :
    (∫ x in a..b, f x * g' x) = -∫ x in a..b, f' x * g x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (uIcc_of_le hab ▸ hf_cont) (uIcc_of_le hab ▸ hg_cont)
      (fun x hx ↦ hf x (by rwa [min_eq_left hab, max_eq_right hab] at hx))
      (fun x hx ↦ hg x (by rwa [min_eq_left hab, max_eq_right hab] at hx))
      (hf'_cont.intervalIntegrable_of_Icc hab) (hg'_cont.intervalIntegrable_of_Icc hab)
    linarith

private lemma agmon_linfty_sq_le_of_left_zero_on {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwa : w a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    w x ^ 2 ≤ 2 * (∫ y in a..b, w y ^ 2) ^ (1 / 2 : ℝ) *
      (∫ y in a..b, derivWithin w (Icc a b) y ^ 2) ^ (1 / 2 : ℝ) := by
  have hu := uniqueDiffOn_Icc hab
  let w' : ℝ → ℝ := fun y ↦ derivWithin w (Icc a b) y
  have hw'_cont : ContinuousOn w' (Icc a b) := by
    have hfd : ContinuousOn (fun y ↦ fderivWithin ℝ w (Icc a b) y 1) (Icc a b) :=
      ((hw.fderivWithin (m := (0 : ℕ∞ω)) hu (by norm_num)).continuousOn).clm_apply
        continuousOn_const
    refine hfd.congr fun y hy ↦ ?_
    have hd := (hw.differentiableOn one_ne_zero y hy).hasFDerivWithinAt.hasDerivWithinAt
    exact (hd.derivWithin (hu y hy)).symm
  have hftc : (∫ y in a..x, 2 * w y * w' y) = w x ^ 2 - w a ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hw.continuousOn.pow 2 |>.mono (Icc_subset_Icc_right hx.2))
      (fun y hy ↦ ?_)
      (((continuousOn_const.mul hw.continuousOn).mul hw'_cont).mono
        (Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1)
    have hy_ioo : y ∈ Ioo a b := ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩
    have hy_icc : y ∈ Icc a b := Ioo_subset_Icc_self hy_ioo
    have hd_within : HasDerivWithinAt w (w' y) (Icc a b) y := by
      have h0 := (hw.differentiableOn one_ne_zero y hy_icc).hasFDerivWithinAt.hasDerivWithinAt
      rwa [← h0.derivWithin (hu y hy_icc)] at h0
    convert (hd_within.hasDerivAt (nhds_mem_Icc_of_Ioo_ae hy_ioo)).pow 2 using 1
    ring
  have hsq_eq : w x ^ 2 = 2 * ∫ y in a..x, w y * w' y := by
    rw [hwa, zero_pow two_ne_zero, sub_zero] at hftc
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ by ring
  have hprod_cont : ContinuousOn (fun y ↦ w y * w' y) (Icc a b) := hw.continuousOn.mul hw'_cont
  have hle_abs : (∫ y in a..x, w y * w' y) ≤ ∫ y in a..b, |w y| * |w' y| := by
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    calc (∫ y in a..x, w y * w' y)
        ≤ ∫ y in a..x, |w y * w' y| :=
          intervalIntegral.integral_mono_on hx.1
            ((hprod_cont.mono hsub).intervalIntegrable_of_Icc hx.1)
            ((hprod_cont.abs.mono hsub).intervalIntegrable_of_Icc hx.1) (fun y _ ↦ le_abs_self _)
      _ ≤ ∫ y in a..b, |w y * w' y| := by
          rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hab.le]
          exact setIntegral_mono_set
            (hprod_cont.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hy ↦ Ioc_subset_Ioc_right hx.2 hy)
      _ = ∫ y in a..b, |w y| * |w' y| :=
          intervalIntegral.integral_congr fun y _ ↦ abs_mul _ _
  have hw_lp : MemLp (fun y ↦ |w y|) 2 (volume.restrict (Ioo a b)) :=
    memLp_two_Ioo_of_continuousOn_ae hw.continuousOn.abs
  have hdw_lp : MemLp (fun y ↦ |w' y|) 2 (volume.restrict (Ioo a b)) :=
    memLp_two_Ioo_of_continuousOn_ae hw'_cont.abs
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hw_lp hdw_lp
  have heq1 : (∫ y in Ioo a b, |w y| * |w' y|) = ∫ y in a..b, |w y| * |w' y| := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have heq2 : (∫ y in Ioo a b, |w y| ^ 2) = ∫ y in a..b, w y ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ sq_abs (w y)
  have heq3 : (∫ y in Ioo a b, |w' y| ^ 2) = ∫ y in a..b, w' y ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ sq_abs (w' y)
  rw [heq1, heq2, heq3] at hcs
  have hI_nn : 0 ≤ ∫ y in a..b, |w y| * |w' y| :=
    intervalIntegral.integral_nonneg hab.le fun y _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hw2_nn : 0 ≤ ∫ y in a..b, w y ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun y _ ↦ sq_nonneg _
  have hcs_sqrt : (∫ y in a..b, |w y| * |w' y|) ≤
      (∫ y in a..b, w y ^ 2) ^ (1 / 2 : ℝ) * (∫ y in a..b, w' y ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hw2_nn, ← Real.sqrt_sq hI_nn]
    exact Real.sqrt_le_sqrt hcs
  linarith

end Helpers

/-! ### Section 3: 1D Agmon Interpolation & Propositions 3.2--3.3 -/

/-- **1D Agmon / Gagliardo--Nirenberg $L^\infty$ interpolation on `[a, b]`:**
If `w ∈ C¹([a, b])` vanishes at `a`, then for every `x ∈ [a, b]`,
`w(x)^2 ≤ 2 (∫_a^b w(y)^2 dy)^{1/2} (∫_a^b w'(y)^2 dy)^{1/2}`. -/
theorem agmon_linfty_sq_le_of_left_zero {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hwa : w a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    w x ^ 2 ≤ 2 * (∫ y in a..b, w y ^ 2) ^ (1 / 2 : ℝ) *
      (∫ y in a..b, deriv w y ^ 2) ^ (1 / 2 : ℝ) := by
  have hftc : (∫ y in a..x, 2 * w y * deriv w y) = w x ^ 2 - w a ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ w y ^ 2) (f' := fun y ↦ 2 * w y * deriv w y)
      (fun y _ ↦ ?_)
      (((continuous_const.mul hw.continuous).mul
        (hw.continuous_deriv le_rfl)).intervalIntegrable a x)
    have hd := ((hw.differentiable (by norm_num) y).hasDerivAt).pow 2
    convert hd using 1
    ring
  have hsq_eq : w x ^ 2 = 2 * ∫ y in a..x, w y * deriv w y := by
    rw [hwa, zero_pow two_ne_zero, sub_zero] at hftc
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ by ring
  have hprod_cont : Continuous (fun y ↦ w y * deriv w y) :=
    hw.continuous.mul (hw.continuous_deriv le_rfl)
  have hle_abs : (∫ y in a..x, w y * deriv w y) ≤ ∫ y in a..b, |w y| * |deriv w y| := by
    calc (∫ y in a..x, w y * deriv w y)
        ≤ ∫ y in a..x, |w y * deriv w y| :=
          intervalIntegral.integral_mono_on hx.1 (hprod_cont.intervalIntegrable a x)
            (hprod_cont.abs.intervalIntegrable a x) (fun y _ ↦ le_abs_self _)
      _ ≤ ∫ y in a..b, |w y * deriv w y| := by
          rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hab]
          exact setIntegral_mono_set hprod_cont.abs.integrableOn_Ioc
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hy ↦ Ioc_subset_Ioc_right hx.2 hy)
      _ = ∫ y in a..b, |w y| * |deriv w y| :=
          intervalIntegral.integral_congr fun y _ ↦ abs_mul _ _
  have hw_lp : MemLp (fun y ↦ |w y|) 2 (volume.restrict (Ioo a b)) :=
    memLp_two_Ioo_of_continuous hw.continuous.abs
  have hdw_lp : MemLp (fun y ↦ |deriv w y|) 2 (volume.restrict (Ioo a b)) :=
    memLp_two_Ioo_of_continuous (hw.continuous_deriv le_rfl).abs
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hw_lp hdw_lp
  have heq1 : (∫ y in Ioo a b, |w y| * |deriv w y|) = ∫ y in a..b, |w y| * |deriv w y| := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have heq2 : (∫ y in Ioo a b, |w y| ^ 2) = ∫ y in a..b, w y ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ sq_abs (w y)
  have heq3 : (∫ y in Ioo a b, |deriv w y| ^ 2) = ∫ y in a..b, deriv w y ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ sq_abs (deriv w y)
  rw [heq1, heq2, heq3] at hcs
  have hI_nn : 0 ≤ ∫ y in a..b, |w y| * |deriv w y| :=
    intervalIntegral.integral_nonneg hab fun y _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hw2_nn : 0 ≤ ∫ y in a..b, w y ^ 2 :=
    intervalIntegral.integral_nonneg hab fun y _ ↦ sq_nonneg _
  have hcs_sqrt : (∫ y in a..b, |w y| * |deriv w y|) ≤
      (∫ y in a..b, w y ^ 2) ^ (1 / 2 : ℝ) * (∫ y in a..b, deriv w y ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hw2_nn, ← Real.sqrt_sq hI_nn]
    exact Real.sqrt_le_sqrt hcs
  linarith

/-- **Proposition 3.3:** Quartic gradient bound for `θ^{1/2}`:
`(∫_a^b (θ^{1/2})_x^2 dx)^2 ≤ c ∫_a^b θ [(log θ)_{xx}]^2 dx` where `c = (13/8) E(0)`. -/
theorem sqrt_grad_fourth_bound {a b T μ : ℝ} (hab : a < b) (hT : 0 < T) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 ≤
      ((13 / 8 : ℝ) * totalEnergy1D a b
        (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
        (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x)) *
      ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by
  have hθ_slice : ContDiffOn ℝ 2 (fun y ↦ θ t y) (Icc a b) :=
    hsol.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨ht, hy⟩
  have hpos_slice : ∀ x ∈ Icc a b, 0 < θ t x := hsol.2.2.1 t ht
  have ha_slice : derivWithin (fun y ↦ θ t y) (Icc a b) a = 0 := (hsol.2.2.2.2.2.2 t ht).1
  have hb_slice : derivWithin (fun y ↦ θ t y) (Icc a b) b = 0 := (hsol.2.2.2.2.2.2 t ht).2
  have h1 := MeasureTheory.sq_integral_deriv_sqrt_sq_le_Icc hab hθ_slice
    hpos_slice ha_slice hb_slice
  have h2 := MeasureTheory.logHessian_cfhs_ineq_Icc hab hθ_slice
    hpos_slice ha_slice hb_slice
  have hE := energy_conservation hab hT hsol ht
  have hut_nn : 0 ≤ (1 / 2 : ℝ) *
      ∫ x in a..b, derivWithin (fun s ↦ u s x) (Icc 0 T) t ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  have hux_nn : 0 ≤ (1 / 2 : ℝ) *
      ∫ x in a..b, derivWithin (fun y ↦ u t y) (Icc a b) x ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  have hθ_le_E : (∫ x in a..b, θ t x) ≤
      totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
        (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) := by
    rw [← hE, totalEnergy1D_def]
    linarith
  have hθ_nn : 0 ≤ ∫ x in a..b, θ t x :=
    intervalIntegral.integral_nonneg hab.le fun x hx ↦ (hpos_slice x hx).le
  have hsqrt_nn : 0 ≤ ∫ x in a..b, iteratedDeriv 2 (fun y ↦ Real.sqrt (θ t y)) x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  calc (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2
      ≤ (∫ x in a..b, θ t x) *
          ∫ x in a..b, iteratedDeriv 2 (fun y ↦ Real.sqrt (θ t y)) x ^ 2 := h1
    _ ≤ (totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
          (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x)) *
        ((13 / 8 : ℝ) *
          ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) :=
        mul_le_mul hθ_le_E h2 hsqrt_nn (le_trans hθ_nn hθ_le_E)
    _ = ((13 / 8 : ℝ) * totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
          (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x)) *
        ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by ring

private lemma fisher_rhs_bound_at {a b T μ ε ε₁ E_bd : ℝ} (hab : a < b) (hT : 0 < T)
    (hε : 0 < ε) (hε₁ : 0 < ε₁) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ)
    (hE_le : totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
      (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) ≤ E_bd) :
    let K₀ : ℝ := (13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E_bd))
    ∀ t ∈ Icc 0 T,
      (μ / 2 : ℝ) * (∫ x in a..b,
        (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
          derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x) ≤
      ε * (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
        (K₀ ^ 2 / (4 * ε₁)) * (∫ x in a..b,
          derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
        ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 +
        K₀ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) := by
  intro K₀ t ht
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hab)
  have hu_ab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hu_0T : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hθ_slice : ContDiffOn ℝ 2 (fun y ↦ θ t y) (Icc a b) :=
    hsol.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨ht, hy⟩
  have hpos_slice : ∀ x ∈ Icc a b, 0 < θ t x := hsol.2.2.1 t ht
  let w : ℝ → ℝ := fun y ↦ Real.sqrt (θ t y)
  let w' : ℝ → ℝ := fun y ↦ derivWithin w (Icc a b) y
  let w'' : ℝ → ℝ := fun y ↦ derivWithin w' (Icc a b) y
  let v : ℝ → ℝ := fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t
  let v' : ℝ → ℝ := fun y ↦ derivWithin v (Icc a b) y
  have hcfhs := cfhs_ineq_1d hab hθ_slice hpos_slice
    (hsol.2.2.2.2.2.2 t ht).1 (hsol.2.2.2.2.2.2 t ht).2
  -- Regularity of `w`, `w'`, `w''` on `[a, b]` and identification with `deriv` on `(a, b)`
  have hw_c2 : ContDiffOn ℝ 2 w (Icc a b) := fun y hy ↦
    (Real.contDiffAt_sqrt (hpos_slice y hy).ne').comp_contDiffWithinAt
      y (hθ_slice y hy)
  have hw'_c1 : ContDiffOn ℝ 1 w' (Icc a b) := by
    have hfd : ContDiffOn ℝ 1 (fun y ↦ fderivWithin ℝ w (Icc a b) y 1) (Icc a b) :=
      (hw_c2.fderivWithin hu_ab (by norm_num)).clm_apply contDiffOn_const
    refine hfd.congr fun y hy ↦ ?_
    exact (((hw_c2.differentiableOn (by norm_num) y hy).hasFDerivWithinAt).hasDerivWithinAt
      |>.derivWithin (hu_ab y hy)).symm
  have hw''_c0 : ContDiffOn ℝ 0 w'' (Icc a b) := by
    have hfd : ContDiffOn ℝ 0 (fun y ↦ fderivWithin ℝ w' (Icc a b) y 1) (Icc a b) :=
      (hw'_c1.fderivWithin hu_ab (by norm_num)).clm_apply contDiffOn_const
    refine hfd.congr fun y hy ↦ ?_
    exact ((hw'_c1.differentiableOn one_ne_zero y hy).hasFDerivWithinAt.hasDerivWithinAt.derivWithin
      (hu_ab y hy)).symm
  have hw'_contOn : ContinuousOn w' (Icc a b) := hw'_c1.continuousOn
  have hw''_contOn : ContinuousOn w'' (Icc a b) := hw''_c0.continuousOn
  have hw_ioo_eq : ∀ x ∈ Ioo a b,
      w' x = deriv w x ∧ w'' x = iteratedDeriv 2 w x ∧
        HasDerivAt w' (w'' x) x := fun x hx ↦ by
    have hnhds := nhds_mem_Icc_of_Ioo_ae hx
    have hx_icc := Ioo_subset_Icc_self hx
    have h1 : w' x = deriv w x := by
      dsimp only [w']
      exact derivWithin_of_mem_nhds hnhds
    have hd_w' : HasDerivAt w' (w'' x) x := by
      have hd0 := (hw'_c1.differentiableOn one_ne_zero x hx_icc).hasFDerivWithinAt.hasDerivWithinAt
      rw [← hd0.derivWithin (hu_ab x hx_icc)] at hd0
      exact hd0.hasDerivAt hnhds
    have h2 : w'' x = iteratedDeriv 2 w x := by
      have hev : w' =ᶠ[𝓝 x] deriv w := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        dsimp only [w']
        exact derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo_ae hy)
      rw [iteratedDeriv_succ, iteratedDeriv_one, ← hev.deriv_eq]
      exact hd_w'.deriv.symm
    exact ⟨h1, h2, hd_w'⟩
  -- Regularity of `v` and boundary vanishing `v a = 0`, `v b = 0`
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  have hu3 : ContDiffOn ℝ 3 U S := hsol.1
  let ut : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s ↦ U (s, p.2)) (Icc 0 T) p.1
  have hut_c2 : ContDiffOn ℝ 2 ut S := by
    have hfd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ fderivWithin ℝ U S p (1, 0)) S :=
      (hu3.fderivWithin hS (by norm_num)).clm_apply contDiffOn_const
    refine hfd.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_
    have hdiff := (hu3.differentiableOn (by norm_num) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) (Icc 0 T) t :=
      (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) x)
    have hcomp := hdiff.comp t hline.hasFDerivWithinAt
      (fun s hs ↦ show (s, x) ∈ S from ⟨hs, hx⟩)
    have hd := hcomp.hasDerivWithinAt.derivWithin (hu_0T t ht)
    dsimp only [ut]
    simpa [Function.comp_def] using hd
  have hv_c2 : ContDiffOn ℝ 2 v (Icc a b) :=
    hut_c2.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨ht, hy⟩
  have hv'_c1 : ContDiffOn ℝ 1 v' (Icc a b) := by
    have hfd : ContDiffOn ℝ 1 (fun y ↦ fderivWithin ℝ v (Icc a b) y 1) (Icc a b) :=
      (hv_c2.fderivWithin hu_ab (by norm_num)).clm_apply contDiffOn_const
    refine hfd.congr fun y hy ↦ ?_
    exact (((hv_c2.differentiableOn (by norm_num) y hy).hasFDerivWithinAt).hasDerivWithinAt
      |>.derivWithin (hu_ab y hy)).symm
  have hva : v a = 0 := by
    have hc : ContinuousOn (fun s ↦ ut (s, a)) (Icc 0 T) :=
      hut_c2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, left_mem_Icc.mpr hab.le⟩
    have hcl : closure (Ioo 0 T) ⊆ {s | s ∈ Icc 0 T ∧ ut (s, a) = 0} :=
      (hc.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ)))).closure_subset_iff.mpr fun s hs ↦ by
        refine ⟨Ioo_subset_Icc_self hs, ?_⟩
        have hev : (fun r ↦ U (r, a)) =ᶠ[𝓝 s] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact (hsol.2.2.2.2.2.1 r (Ioo_subset_Icc_self hr)).1
        change derivWithin (fun r ↦ U (r, a)) (Icc 0 T) s = 0
        rw [derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo_ae hs), hev.deriv_eq, deriv_const]
    rw [closure_Ioo hT.ne] at hcl
    exact (hcl ht).2
  have hvb : v b = 0 := by
    have hc : ContinuousOn (fun s ↦ ut (s, b)) (Icc 0 T) :=
      hut_c2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, right_mem_Icc.mpr hab.le⟩
    have hcl : closure (Ioo 0 T) ⊆ {s | s ∈ Icc 0 T ∧ ut (s, b) = 0} :=
      (hc.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ)))).closure_subset_iff.mpr fun s hs ↦ by
        refine ⟨Ioo_subset_Icc_self hs, ?_⟩
        have hev : (fun r ↦ U (r, b)) =ᶠ[𝓝 s] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact (hsol.2.2.2.2.2.1 r (Ioo_subset_Icc_self hr)).2
        change derivWithin (fun r ↦ U (r, b)) (Icc 0 T) s = 0
        rw [derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo_ae hs), hev.deriv_eq, deriv_const]
    rw [closure_Ioo hT.ne] at hcl
    exact (hcl ht).2
  -- Integration by parts: `∫ (w')^2 v' = -∫ (2 w' w'') v`
  have hibp_w : (∫ x in a..b, w' x ^ 2 * v' x) =
      -∫ x in a..b, (2 * w' x * w'' x) * v x := by
    refine ibp_zero_boundary_Ioo_ae hab.le
      (hw'_contOn.pow 2) hv_c2.continuousOn
      (fun x hx ↦ ((hw_ioo_eq x hx).2.2.pow 2).congr_deriv (by ring))
      (fun x hx ↦ by
        have hx_icc := Ioo_subset_Icc_self hx
        have hd0 :=
          (hv_c2.differentiableOn (by norm_num) x hx_icc).hasFDerivWithinAt.hasDerivWithinAt
        rw [← hd0.derivWithin (hu_ab x hx_icc)] at hd0
        exact hd0.hasDerivAt (nhds_mem_Icc_of_Ioo_ae hx))
      ((continuousOn_const.mul hw'_contOn).mul hw''_contOn)
      hv'_c1.continuousOn
      (by simp [hva, hvb])
  -- Rewrite LHS using `deriv_sqrt_sq_eq` and `hibp_w`
  have hlhs_eq : (μ / 2 : ℝ) * ∫ x in a..b,
        (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) * v' x =
      ∫ x in a..b, (-4 * μ * v x * w' x * w'' x) := by
    have hcongr : ∀ᵐ x ∂volume, x ∈ Ι a b →
        (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) * v' x = 4 * (w' x ^ 2 * v' x) := by
      filter_upwards [volume.ae_ne b] with x hxb hxI
      rw [uIoc_of_le hab.le] at hxI
      have hx_ioo : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
      have hx_icc := Ioo_subset_Icc_self hx_ioo
      have hθ_at : DifferentiableAt ℝ (fun y ↦ θ t y) x :=
        ((hθ_slice.differentiableOn (by norm_num) x hx_icc).differentiableAt
          (nhds_mem_Icc_of_Ioo_ae hx_ioo))
      rw [(hw_ioo_eq x hx_ioo).1]
      dsimp only [w]
      rw [deriv_sqrt_sq_eq hθ_at (hpos_slice x hx_icc)]
      have hne : θ t x ≠ 0 := (hpos_slice x hx_icc).ne'
      field_simp
    rw [intervalIntegral.integral_congr_ae hcongr,
      intervalIntegral.integral_const_mul, ← mul_assoc, hibp_w, mul_neg,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  -- Pointwise Young inequality + Agmon bound on `v x ^ 2`
  have hE_cons := energy_conservation hab hT hsol ht
  have hv_l2_sq : (∫ y in a..b, v y ^ 2) ≤ 2 * E_bd := by
    have hux_nn : 0 ≤ (1 / 2 : ℝ) *
        ∫ y in a..b, derivWithin (fun z ↦ u t z) (Icc a b) y ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
    have hθ_nn : 0 ≤ ∫ y in a..b, θ t y :=
      intervalIntegral.integral_nonneg hab.le fun y hy ↦ (hpos_slice y hy).le
    have hE_eq : totalEnergy1D a b v (fun y ↦ derivWithin (fun z ↦ u t z) (Icc a b) y)
        (fun y ↦ θ t y) ≤ E_bd := hE_cons.le.trans hE_le
    rw [totalEnergy1D_def] at hE_eq
    linarith
  have hv_l2_nn : 0 ≤ ∫ y in a..b, v y ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hdv_l2_nn : 0 ≤ ∫ y in a..b, v' y ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hAgmon_const : ∀ x ∈ Icc a b,
      v x ^ 2 ≤ 2 * Real.sqrt (2 * E_bd) * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ) := by
    intro x hx
    have hag := agmon_linfty_sq_le_of_left_zero_on hab (hv_c2.of_le (by norm_num)) hva hx
    have hsqrt_le : (∫ y in a..b, v y ^ 2) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * E_bd) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hv_l2_sq
    calc v x ^ 2
        ≤ 2 * (∫ y in a..b, v y ^ 2) ^ (1 / 2 : ℝ) *
            (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ) := hag
      _ ≤ 2 * Real.sqrt (2 * E_bd) * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
  let η : ℝ := 8 * ε / 13
  have hη : 0 < η := by positivity
  have hpt_bd : ∀ x ∈ Icc a b,
      (-4 * μ * v x * w' x * w'' x) ≤
        η * w'' x ^ 2 +
          ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E_bd) *
            (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ))) * w' x ^ 2 := by
    intro x hx
    have hy := two_mul_abs_le_young hη (w'' x) (2 * μ * v x * w' x)
    have habs_eq : 2 * |w'' x * (2 * μ * v x * w' x)| =
        |-4 * μ * v x * w' x * w'' x| := by
      have h1 : |-4 * μ * v x * w' x * w'' x| =
          |(-2) * (w'' x * (2 * μ * v x * w' x))| := by
        congr 1; ring
      rw [h1, abs_mul]
      norm_num
    have hsq_eq : (2 * μ * v x * w' x) ^ 2 / η =
        (13 * μ ^ 2 / (2 * ε)) * v x ^ 2 * w' x ^ 2 := by
      dsimp only [η]
      field_simp
      ring
    have hv_bd := hAgmon_const x hx
    have hmul_bd : (13 * μ ^ 2 / (2 * ε)) * v x ^ 2 * w' x ^ 2 ≤
        ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E_bd) *
          (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ))) * w' x ^ 2 := by
      have hc_nn : 0 ≤ (13 * μ ^ 2 / (2 * ε)) * w' x ^ 2 := by positivity
      calc (13 * μ ^ 2 / (2 * ε)) * v x ^ 2 * w' x ^ 2
          = v x ^ 2 * ((13 * μ ^ 2 / (2 * ε)) * w' x ^ 2) := by ring
        _ ≤ (2 * Real.sqrt (2 * E_bd) * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) *
              ((13 * μ ^ 2 / (2 * ε)) * w' x ^ 2) :=
            mul_le_mul_of_nonneg_right hv_bd hc_nn
        _ = ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E_bd) *
              (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ))) * w' x ^ 2 := by ring
    linarith [le_abs_self (-4 * μ * v x * w' x * w'' x)]
  -- Integrate the pointwise bound over `[a, b]`
  have hi_lhs : IntervalIntegrable (fun x ↦ -4 * μ * v x * w' x * w'' x) volume a b :=
    ((((continuousOn_const.mul hv_c2.continuousOn).mul hw'_contOn).mul
      hw''_contOn).intervalIntegrable_of_Icc hab.le)
  have hi_r1 : IntervalIntegrable (fun x ↦ η * w'' x ^ 2) volume a b :=
    ((continuousOn_const.mul (hw''_contOn.pow 2)).intervalIntegrable_of_Icc hab.le)
  have hi_r2 : IntervalIntegrable (fun x ↦
      ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E_bd) *
        (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ))) * w' x ^ 2) volume a b :=
    ((continuousOn_const.mul (hw'_contOn.pow 2)).intervalIntegrable_of_Icc hab.le)
  have hw'_int_eq : (∫ x in a..b, w' x ^ 2) = ∫ x in a..b, deriv w x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne b] with x hxb hxI
    rw [uIoc_of_le hab.le] at hxI
    rw [(hw_ioo_eq x ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩).1]
  have hw''_int_eq : (∫ x in a..b, w'' x ^ 2) = ∫ x in a..b, iteratedDeriv 2 w x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne b] with x hxb hxI
    rw [uIoc_of_le hab.le] at hxI
    rw [(hw_ioo_eq x ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩).2.1]
  have hint_le : (∫ x in a..b, -4 * μ * v x * w' x * w'' x) ≤
      η * (∫ x in a..b, iteratedDeriv 2 w x ^ 2) +
        (K₀ * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) * (∫ x in a..b, deriv w x ^ 2) := by
    have hm := intervalIntegral.integral_mono_on hab.le hi_lhs (hi_r1.add hi_r2) hpt_bd
    rw [intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hw'_int_eq, hw''_int_eq] at hm
    exact hm.trans_eq (by dsimp only [K₀]; ring)
  -- Apply CFHS inequality to `η * ∫ (w'')^2` and Young's inequality to `K₀ ‖v_x‖ ∫ (w')^2`
  have hcfhs_mul : η * (∫ x in a..b, iteratedDeriv 2 w x ^ 2) ≤
      ε * ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by
    calc η * (∫ x in a..b, iteratedDeriv 2 w x ^ 2)
        ≤ η * ((13 / 8 : ℝ) *
            ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) :=
          mul_le_mul_of_nonneg_left hcfhs hη.le
      _ = ε * ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by
          dsimp only [η]; ring
  have hw'_int_nn : 0 ≤ ∫ x in a..b, deriv w x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hyoung2 : (K₀ * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) * (∫ x in a..b, deriv w x ^ 2) ≤
      (K₀ ^ 2 / (4 * ε₁)) * (∫ y in a..b, v' y ^ 2) +
        ε₁ * (∫ x in a..b, deriv w x ^ 2) ^ 2 := by
    have hy := two_mul_abs_le_young (by positivity : 0 < 2 * ε₁)
      (∫ x in a..b, deriv w x ^ 2) (K₀ * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ))
    have hprod_nn : 0 ≤ (∫ x in a..b, deriv w x ^ 2) *
        (K₀ * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) := by positivity
    rw [abs_of_nonneg hprod_nn] at hy
    have hsq_dv : ((∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
        ∫ y in a..b, v' y ^ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hdv_l2_nn]
    have hcalc1 : (K₀ * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 / (2 * ε₁) =
        2 * ((K₀ ^ 2 / (4 * ε₁)) * ∫ y in a..b, v' y ^ 2) := by
      calc (K₀ * (∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 / (2 * ε₁)
          = K₀ ^ 2 * ((∫ y in a..b, v' y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 / (2 * ε₁) := by ring
        _ = K₀ ^ 2 * (∫ y in a..b, v' y ^ 2) / (2 * ε₁) := by rw [hsq_dv]
        _ = 2 * ((K₀ ^ 2 / (4 * ε₁)) * ∫ y in a..b, v' y ^ 2) := by field_simp; ring
    linarith
  have hlast_nn : 0 ≤ K₀ * ∫ x in a..b, deriv w x ^ 2 := by positivity
  rw [hlhs_eq]
  dsimp only [v', v, w] at hint_le hcfhs_mul hyoung2 hlast_nn
  linarith

/-- **Proposition 3.2 (initial-data-dependent constants):** Nonlinear coupling estimate on
`(μ / 2) ∫_a^b (θ_x^2 / θ) u_{tx} dx` with constants `c₁, c₂ ≥ 0` depending only on `a, b, μ, ε,
ε₁` and initial data `(u₀, v₀, θ₀)`, uniformly across all `T > 0` and regular solutions `(u, θ)`.
-/
theorem fisher_rhs_bound_global {a b μ ε ε₁ : ℝ} (hab : a < b) (hε : 0 < ε) (hε₁ : 0 < ε₁)
    (u₀ v₀ θ₀ : ℝ → ℝ) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∀ {T : ℝ}, 0 < T → ∀ {u θ : ℝ → ℝ → ℝ},
      IsClassicalSolution1D a b T μ u θ →
      (∀ x ∈ Icc a b, u 0 x = u₀ x) →
      (∀ x ∈ Icc a b, derivWithin (fun s ↦ u s x) (Icc 0 T) 0 = v₀ x) →
      (∀ x ∈ Icc a b, θ 0 x = θ₀ x) →
      ∀ t ∈ Icc 0 T,
        (μ / 2 : ℝ) * (∫ x in a..b,
          (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x) ≤
        ε * (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
          c₁ * (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
          ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 +
          c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) := by
  let E_bd : ℝ := max 0 (totalEnergy1D a b v₀ (fun x ↦ derivWithin u₀ (Icc a b) x) θ₀)
  let K₀ : ℝ := (13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E_bd))
  refine ⟨K₀ ^ 2 / (4 * ε₁), by positivity, K₀, by positivity,
    fun {T} hT {u θ} hsol hu0 hv0 hθ0 t ht ↦ ?_⟩
  have hE_eq : totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
      (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) =
      totalEnergy1D a b v₀ (fun x ↦ derivWithin u₀ (Icc a b) x) θ₀ := by
    simp only [totalEnergy1D_def]
    have hI1 : (∫ x in a..b, derivWithin (fun s ↦ u s x) (Icc 0 T) 0 ^ 2) =
        ∫ x in a..b, v₀ x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [hv0 x hx]
    have hI2 : (∫ x in a..b, derivWithin (fun y ↦ u 0 y) (Icc a b) x ^ 2) =
        ∫ x in a..b, derivWithin u₀ (Icc a b) x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [derivWithin_congr (fun y hy ↦ hu0 y hy) (hu0 x hx)]
    have hI3 : (∫ x in a..b, θ 0 x) = ∫ x in a..b, θ₀ x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      exact hθ0 x hx
    rw [hI1, hI2, hI3]
  have hE_le : totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
      (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) ≤ E_bd :=
    hE_eq.le.trans (le_max_right _ _)
  exact fisher_rhs_bound_at hab hT hε hε₁ hsol hE_le t ht

/-- **Proposition 3.2:** Nonlinear coupling estimate on
`(μ / 2) ∫_a^b (θ_x^2 / θ) u_{tx} dx` in terms of Fisher dissipation, `‖u_{tx}‖_{L²}^2`,
`(∫_a^b (θ^{1/2})_x^2 dx)^2`, and `∫_a^b (θ^{1/2})_x^2 dx`. -/
theorem fisher_rhs_bound {a b T μ ε ε₁ : ℝ} (hab : a < b) (hT : 0 < T)
    (hε : 0 < ε) (hε₁ : 0 < ε₁) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∀ t ∈ Icc 0 T,
      (μ / 2 : ℝ) * (∫ x in a..b,
        (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
          derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x) ≤
      ε * (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
        c₁ * (∫ x in a..b,
          derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
        ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 +
        c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hglob⟩ := fisher_rhs_bound_global hab hε hε₁ (fun x ↦ u 0 x)
    (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0) (fun x ↦ θ 0 x)
  exact ⟨c₁, hc₁, c₂, hc₂, hglob hT hsol (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

/-! ### Section 3: Exponential Gronwall Closure (Theorem 3.4) -/

private lemma apriori_fisher_exponential_bound_at {a b μ E_bd : ℝ} (hab : a < b)
    (hE_bd_nn : 0 ≤ E_bd) :
    ∃ C₂ ≥ 0, ∀ {T : ℝ}, 0 < T → ∀ {u θ : ℝ → ℝ → ℝ},
      IsClassicalSolution1D a b T μ u θ →
      totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
        (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) ≤ E_bd →
      ∀ t ∈ Icc 0 T,
        (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
          (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
          (∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x ^ 2) ≤
          fisherEnergy1D a b (fun x ↦ θ 0 x)
            (fun x ↦ derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) 0) (Icc a b) x)
            (fun x ↦ iteratedDerivWithin 2 (fun y ↦ u 0 y) (Icc a b) x) * Real.exp (C₂ * t) := by
  let c₃ : ℝ := (13 / 8 : ℝ) * E_bd
  let ε : ℝ := 1 / 4
  let ε₁ : ℝ := 1 / (4 * (c₃ + 1))
  let K₀ : ℝ := (13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E_bd))
  let c₁ : ℝ := K₀ ^ 2 / (4 * ε₁)
  let c₂ : ℝ := K₀
  let C₂ : ℝ := max (2 * c₁) (c₂ / 2)
  have hC₂_nn : 0 ≤ C₂ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C₂, hC₂_nn, fun {T} hT {u θ} hsol hE_le ↦ ?_⟩
  have hrhs := fisher_rhs_bound_at hab hT (by positivity : 0 < ε) (by positivity : 0 < ε₁)
    hsol hE_le
  let F : ℝ → ℝ := fun s ↦ fisherEnergy1D a b (fun x ↦ θ s x)
    (fun x ↦ derivWithin (fun y ↦ derivWithin (fun r ↦ u r y) (Icc 0 T) s) (Icc a b) x)
    (fun x ↦ iteratedDerivWithin 2 (fun y ↦ u s y) (Icc a b) x)
  have hF_deriv : ∀ t ∈ Icc 0 T,
      ∃ F't : ℝ, HasDerivWithinAt F F't (Icc 0 T) t ∧ F't ≤ C₂ * F t := by
    intro t ht
    refine ⟨_, fisher_energy_identity hab hT hsol ht, ?_⟩
    have hq := sqrt_grad_fourth_bound hab hT hsol ht
    have hr := hrhs t ht
    have hθ_slice : ContDiffOn ℝ 1 (fun y ↦ θ t y) (Icc a b) :=
      (hsol.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun y hy ↦ ⟨ht, hy⟩
    have h4sqrt := integral_deriv_sq_div_eq_four_mul_integral_deriv_sqrt_sq hab.le hθ_slice
      (hsol.2.2.1 t ht)
    have hlog_nn : 0 ≤ ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun x hx ↦
        mul_nonneg (hsol.2.2.1 t ht x hx).le (sq_nonneg _)
    have hq_bd : (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 ≤
        c₃ * ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 :=
      hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le (by norm_num)) hlog_nn)
    have hε₁_q : ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 ≤
        (1 / 4 : ℝ) * ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hq_bd (by positivity : 0 ≤ ε₁)
      have hc_le : ε₁ * c₃ ≤ 1 / 4 := by
        dsimp only [ε₁]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hmul.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc_le hlog_nn)
    have hd_le : 2 * (-(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
        (μ / 2 : ℝ) * (∫ x in a..b,
          (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x)) ≤
        2 * (c₁ * (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
          c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hr' : (μ / 2 : ℝ) * (∫ x in a..b,
            (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
              derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x) ≤
          (1 / 4 : ℝ) * (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
            c₁ * (∫ x in a..b,
              derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
            ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 +
            c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) := hr
      have hsub_log : -(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
          ((1 / 4 : ℝ) * (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
            (1 / 4 : ℝ) *
              (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2)) ≤ 0 := by
        have hring : ∀ L : ℝ, -L + ((1 / 4 : ℝ) * L + (1 / 4 : ℝ) * L) = -(1 / 2 : ℝ) * L :=
          fun L ↦ by ring
        rw [hring]
        nlinarith
      have hcomb_lin : ∀ L C U S Q : ℝ,
          -L + ((1 / 4 : ℝ) * L + U + Q + S) = (-L + ((1 / 4 : ℝ) * L + (1 / 4 : ℝ) * L)) +
            (Q - (1 / 4 : ℝ) * L) + (U + S) := fun L C U S Q ↦ by ring
      calc -(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
            (μ / 2 : ℝ) * (∫ x in a..b,
              (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
                derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x)
          ≤ -(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
              ((1 / 4 : ℝ) *
                  (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
                c₁ * (∫ x in a..b,
                  derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
                ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 +
                c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) :=
            add_le_add_right hr' _
        _ = (-(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
              ((1 / 4 : ℝ) *
                  (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
                (1 / 4 : ℝ) *
                  (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2))) +
              (ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 -
                (1 / 4 : ℝ) *
                  (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2)) +
              (c₁ * (∫ x in a..b,
                  derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
                c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) :=
            hcomb_lin _ c₁ _ _ _
        _ ≤ 0 + 0 + (c₁ * (∫ x in a..b,
                  derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
              c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) :=
            add_le_add (add_le_add hsub_log (sub_nonpos.mpr hε₁_q)) le_rfl
        _ = c₁ * (∫ x in a..b,
                derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
              c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) := by abel
    have hutx_nn : 0 ≤ ∫ x in a..b,
        derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have huxx_nn : 0 ≤ ∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hsqrt_nn : 0 ≤ ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hF_expand : F t =
        4 * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
          (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
          (∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x ^ 2) := by
      dsimp only [F]
      rw [fisherEnergy1D_def]
      rw [h4sqrt]
    have hlin : 2 * (c₁ * (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
          c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) ≤ C₂ * F t := by
      rw [hF_expand]
      have h1 : 2 * c₁ ≤ C₂ := le_max_left _ _
      have h2 : c₂ / 2 ≤ C₂ := le_max_right _ _
      have ha1 : (2 * c₁) * (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) ≤
          C₂ * (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hutx_nn
      have ha2 : (c₂ / 2) * (4 * ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ≤
          C₂ * (4 * ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have ha3 : 0 ≤ C₂ * ∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x ^ 2 := by
        positivity
      have hrew_l : ∀ A B : ℝ, 2 * (c₁ * A + c₂ * B) = (2 * c₁) * A + (c₂ / 2) * (4 * B) :=
        fun A B ↦ by ring
      have hrew_r : ∀ A B D : ℝ,
          C₂ * (4 * B + A + D) = (C₂ * A + C₂ * (4 * B)) + C₂ * D := fun A B D ↦ by ring
      rw [hrew_l, hrew_r]
      exact le_add_of_le_of_nonneg (add_le_add ha1 ha2) ha3
    exact hd_le.trans hlin
  have hF_cont : ContinuousOn F (Icc 0 T) := fun t ht ↦
    (hF_deriv t ht).choose_spec.1.continuousWithinAt
  have hgron : ∀ t ∈ Icc 0 T, F t ≤ gronwallBound (F 0) C₂ 0 (t - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le (f' := fun t ↦ C₂ * F t) hF_cont
      (fun t ht ↦ by
        obtain ⟨F't, hder, hle⟩ := hF_deriv t (Ico_subset_Icc_self ht)
        have hwithin : HasDerivWithinAt F F't (Ioi t) t :=
          (hder.mono fun s (hs : s ∈ Ioo t T) ↦
            ⟨ht.1.trans hs.1.le, hs.2.le⟩).mono_of_mem_nhdsWithin
            (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
        have htend : Tendsto (slope F t) (𝓝[>] t) (𝓝 F't) :=
          (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hwithin
        intro r hr_lt
        exact ((htend.eventually (gt_mem_nhds (hle.trans_lt hr_lt))).mono fun z hz ↦ by
          simpa only [slope_def_module, smul_eq_mul] using hz).frequently)
      le_rfl (fun t _ ↦ (add_zero (C₂ * F t)).ge)
  intro t ht
  have hθ_slice : ContDiffOn ℝ 1 (fun y ↦ θ t y) (Icc a b) :=
    (hsol.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun y hy ↦ ⟨ht, hy⟩
  have h4sqrt := integral_deriv_sq_div_eq_four_mul_integral_deriv_sqrt_sq hab.le hθ_slice
    (hsol.2.2.1 t ht)
  have hsqrt_nn : 0 ≤ ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hFt_le : F t ≤ F 0 * Real.exp (C₂ * t) := by
    have hg := hgron t ht
    rw [gronwallBound_ε0, sub_zero] at hg
    exact hg
  have hlhs_le_F : (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
      (∫ x in a..b,
        derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
      (∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x ^ 2) ≤ F t := by
    dsimp only [F]
    rw [fisherEnergy1D_def]
    rw [h4sqrt]
    linarith
  exact hlhs_le_F.trans hFt_le

/-- **Theorem 3.4 (initial-data-dependent constants):** Exponential Gronwall a priori bound for
regular solutions of system (1) with constants `C₁, C₂ ≥ 0` depending only on `a, b, μ` and
initial data `(u₀, v₀, θ₀)`, uniformly across all `T > 0` and regular solutions `(u, θ)`. -/
theorem apriori_fisher_exponential_bound_global {a b μ : ℝ} (hab : a < b)
    (u₀ v₀ θ₀ : ℝ → ℝ) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ {T : ℝ}, 0 < T → ∀ {u θ : ℝ → ℝ → ℝ},
      IsClassicalSolution1D a b T μ u θ →
      (∀ x ∈ Icc a b, u 0 x = u₀ x) →
      (∀ x ∈ Icc a b, derivWithin (fun s ↦ u s x) (Icc 0 T) 0 = v₀ x) →
      (∀ x ∈ Icc a b, θ 0 x = θ₀ x) →
      ∀ t ∈ Icc 0 T,
        (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
          (∫ x in a..b,
            derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
          (∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x ^ 2) ≤
          C₁ * Real.exp (C₂ * t) := by
  let E_bd : ℝ := max 0 (totalEnergy1D a b v₀ (fun x ↦ derivWithin u₀ (Icc a b) x) θ₀)
  obtain ⟨C₂, hC₂_nn, hbound⟩ :=
    apriori_fisher_exponential_bound_at (μ := μ) hab (le_max_left _ _)
  let C₁ : ℝ :=
    4 * (∫ x in a..b, derivWithin (fun y ↦ Real.sqrt (θ₀ y)) (Icc a b) x ^ 2) +
      (∫ x in a..b, derivWithin v₀ (Icc a b) x ^ 2) +
      (∫ x in a..b, iteratedDerivWithin 2 u₀ (Icc a b) x ^ 2)
  have hC₁_nn : 0 ≤ C₁ := by
    have h1 : 0 ≤ ∫ x in a..b, derivWithin (fun y ↦ Real.sqrt (θ₀ y)) (Icc a b) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in a..b, derivWithin v₀ (Icc a b) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ x in a..b, iteratedDerivWithin 2 u₀ (Icc a b) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    linarith
  refine ⟨C₁, hC₁_nn, C₂, hC₂_nn, fun {T} hT {u θ} hsol hu0 hv0 hθ0 t ht ↦ ?_⟩
  have hE_eq : totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
      (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) =
      totalEnergy1D a b v₀ (fun x ↦ derivWithin u₀ (Icc a b) x) θ₀ := by
    simp only [totalEnergy1D_def]
    have hI1 : (∫ x in a..b, derivWithin (fun s ↦ u s x) (Icc 0 T) 0 ^ 2) =
        ∫ x in a..b, v₀ x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [hv0 x hx]
    have hI2 : (∫ x in a..b, derivWithin (fun y ↦ u 0 y) (Icc a b) x ^ 2) =
        ∫ x in a..b, derivWithin u₀ (Icc a b) x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [derivWithin_congr (fun y hy ↦ hu0 y hy) (hu0 x hx)]
    have hI3 : (∫ x in a..b, θ 0 x) = ∫ x in a..b, θ₀ x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      exact hθ0 x hx
    rw [hI1, hI2, hI3]
  have hE_le : totalEnergy1D a b (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0)
      (fun x ↦ derivWithin (fun y ↦ u 0 y) (Icc a b) x) (fun x ↦ θ 0 x) ≤ E_bd :=
    hE_eq.le.trans (le_max_right _ _)
  have h0_icc : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hθ₀_slice : ContDiffOn ℝ 1 (fun y ↦ θ 0 y) (Icc a b) :=
    (hsol.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun y hy ↦ ⟨h0_icc, hy⟩
  have h4sqrt0 := integral_deriv_sq_div_eq_four_mul_integral_deriv_sqrt_sq hab.le hθ₀_slice
    (hsol.2.2.1 0 h0_icc)
  have hF0_eq : fisherEnergy1D a b (fun x ↦ θ 0 x)
      (fun x ↦ derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) 0) (Icc a b) x)
      (fun x ↦ iteratedDerivWithin 2 (fun y ↦ u 0 y) (Icc a b) x) = C₁ := by
    rw [fisherEnergy1D_def, h4sqrt0]
    have hJ1 : (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ 0 y)) x ^ 2) =
        ∫ x in a..b, derivWithin (fun y ↦ Real.sqrt (θ₀ y)) (Icc a b) x ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne b] with x hxb hxI
      rw [uIoc_of_le hab.le] at hxI
      have hx_ioo : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
      have hev : (fun y ↦ Real.sqrt (θ 0 y)) =ᶠ[𝓝 x] (fun y ↦ Real.sqrt (θ₀ y)) := by
        filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
        rw [hθ0 y (Ioo_subset_Icc_self hy)]
      rw [hev.deriv_eq, derivWithin_of_mem_nhds (nhds_mem_Icc_of_Ioo_ae hx_ioo)]
    have hJ2 : (∫ x in a..b,
          derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) 0) (Icc a b) x ^ 2) =
        ∫ x in a..b, derivWithin v₀ (Icc a b) x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [derivWithin_congr (fun y hy ↦ hv0 y hy) (hv0 x hx)]
    have hJ3 : (∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u 0 y) (Icc a b) x ^ 2) =
        ∫ x in a..b, iteratedDerivWithin 2 u₀ (Icc a b) x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [iteratedDerivWithin_congr (fun y hy ↦ hu0 y hy) hx]
    rw [hJ1, hJ2, hJ3]
  exact (hbound hT hsol hE_le t ht).trans_eq (by rw [hF0_eq])

/-- **Theorem 3.4:** Exponential Gronwall a priori bound for regular
solutions of system (1):
`∫_a^b (θ^{1/2})_x^2 dx + ∫_a^b u_{tx}^2 dx + ∫_a^b u_{xx}^2 dx ≤ C₁ exp(C₂ t)` for all
`t ∈ [0, T]`. -/
theorem apriori_fisher_exponential_bound {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u θ : ℝ → ℝ → ℝ} (hsol : IsClassicalSolution1D a b T μ u θ) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ t ∈ Icc 0 T,
      (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
        (∫ x in a..b,
          derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x ^ 2) +
        (∫ x in a..b, iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x ^ 2) ≤
        C₁ * Real.exp (C₂ * t) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hglob⟩ := apriori_fisher_exponential_bound_global hab (fun x ↦ u 0 x)
    (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) 0) (fun x ↦ θ 0 x)
  exact ⟨C₁, hC₁, C₂, hC₂, hglob hT hsol (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

end Papers.arxiv_2303_12522
