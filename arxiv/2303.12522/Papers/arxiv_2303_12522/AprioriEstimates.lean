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

This module formalizes the nonlinear interpolation estimates, Gronwall exponential closure, and
higher-dimensional formal Fisher-information identity from Sections 3 and 6 of Bies and Cieślak
(`arXiv:2303.12522`):

* `Papers.«arxiv-2303.12522».agmon_linfty_sq_le_of_left_zero`: 1D Agmon / Gagliardo--Nirenberg
  $L^\infty$ interpolation bound $w(x)^2 \le 2 \|w\|_{L^2} \|w_x\|_{L^2}$ for $w(a) = 0$.
* `Papers.«arxiv-2303.12522».sqrt_grad_fourth_bound`: Proposition 3.3 (`\label{estprop2}`),
  $(\int_a^b (\theta^{1/2})_x^2\,dx)^2 \le c \int_a^b \theta [(\log\theta)_{xx}]^2\,dx$.
* `Papers.«arxiv-2303.12522».fisher_rhs_bound`: Proposition 3.2 (`\label{estprop1}`),
  $\epsilon, \epsilon_1$ nonlinear coupling bound on
  $\frac{\mu}{2}\int_a^b \frac{\theta_x^2}{\theta} u_{tx}\,dx$.
* `Papers.«arxiv-2303.12522».apriori_fisher_exponential_bound`: Theorem 3.4 (`\label{aprioritw}`),
  Gronwall exponential bound on $\int_a^b (\theta^{1/2})_x^2 + u_{tx}^2 + u_{xx}^2\,dx$.

## Source correspondence

* `main.tex`:
  * Proposition `\label{estprop1}`: `fisher_rhs_bound`.
  * Proposition `\label{estprop2}`: `sqrt_grad_fourth_bound`.
  * Theorem `\label{aprioritw}`: `apriori_fisher_exponential_bound`.
  * Section 6 Proposition (`\label{eq_dim}`): `higher_dim_fisher_identity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Private Helpers -/

section Helpers

private lemma memLp_two_Ioo_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound ((hf.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set
    Ioo_subset_Icc_self) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma derivWithin_Icc_endpoints_zero {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (ha : deriv ψ a = 0) (hb : deriv ψ b = 0) :
    derivWithin ψ (Icc a b) a = 0 ∧ derivWithin ψ (Icc a b) b = 0 := by
  have hu := uniqueDiffOn_Icc hab
  refine ⟨((hψ.differentiable (by norm_num) a).hasDerivAt.hasDerivWithinAt.derivWithin
    (hu a (left_mem_Icc.mpr hab.le))).trans ha,
    ((hψ.differentiable (by norm_num) b).hasDerivAt.hasDerivWithinAt.derivWithin
    (hu b (right_mem_Icc.mpr hab.le))).trans hb⟩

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

private lemma ibp_zero_boundary_on' {a b : ℝ} (hab : a ≤ b) {f g f' g' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hf'_cont : ContinuousOn f' (Icc a b)) (hg'_cont : ContinuousOn g' (Icc a b))
    (hbc : f b * g b = f a * g a) :
    (∫ x in a..b, f x * g' x) = -∫ x in a..b, f' x * g x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (uIcc_of_le hab ▸ hf_cont) (uIcc_of_le hab ▸ hg_cont)
    (fun x hx ↦ hf x (Ioo_subset_Icc_self (uIoo_of_le hab ▸ hx)))
    (fun x hx ↦ hg x (Ioo_subset_Icc_self (uIoo_of_le hab ▸ hx)))
    (hf'_cont.intervalIntegrable_of_Icc hab) (hg'_cont.intervalIntegrable_of_Icc hab)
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

/-- **Proposition 3.3 (`\label{estprop2}`):** Quartic gradient bound for `θ^{1/2}`:
`(∫_a^b (θ^{1/2})_x^2 dx)^2 ≤ c ∫_a^b θ [(log θ)_{xx}]^2 dx` where `c = (13/8) E(0)`. -/
theorem sqrt_grad_fourth_bound {a b T μ : ℝ} (hab : a < b) (hT : 0 < T) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 ≤
      ((13 / 8 : ℝ) * totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) 0)
        (fun x ↦ deriv (fun y ↦ u 0 y) x) (fun x ↦ θ 0 x)) *
      ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by
  have hθ_slice : ContDiff ℝ 2 (fun y ↦ θ t y) :=
    hsol.2.1.comp (contDiff_const.prodMk contDiff_id)
  have hpos_slice : ∀ x ∈ Icc a b, 0 < θ t x := hsol.2.2.1 t ht
  obtain ⟨ha_slice, hb_slice⟩ := derivWithin_Icc_endpoints_zero hab
    (hθ_slice.of_le (by norm_num)) (hsol.2.2.2.2.2.2 t ht).1 (hsol.2.2.2.2.2.2 t ht).2
  have h1 := MeasureTheory.sq_integral_deriv_sqrt_sq_le_Icc hab hθ_slice.contDiffOn
    hpos_slice ha_slice hb_slice
  have h2 := MeasureTheory.logHessian_cfhs_ineq_Icc hab hθ_slice.contDiffOn
    hpos_slice ha_slice hb_slice
  have hE := energy_conservation hab hT hsol ht
  have hut_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x in a..b, deriv (fun s ↦ u s x) t ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  have hux_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x in a..b, deriv (fun y ↦ u t y) x ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  have hθ_le_E : (∫ x in a..b, θ t x) ≤
      totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) 0)
        (fun x ↦ deriv (fun y ↦ u 0 y) x) (fun x ↦ θ 0 x) := by
    rw [← hE, totalEnergy1D_def]
    linarith
  have hθ_nn : 0 ≤ ∫ x in a..b, θ t x :=
    intervalIntegral.integral_nonneg hab.le fun x hx ↦ (hpos_slice x hx).le
  have hsqrt_nn : 0 ≤ ∫ x in a..b, iteratedDeriv 2 (fun y ↦ Real.sqrt (θ t y)) x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  calc (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2
      ≤ (∫ x in a..b, θ t x) *
          ∫ x in a..b, iteratedDeriv 2 (fun y ↦ Real.sqrt (θ t y)) x ^ 2 := h1
    _ ≤ (totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) 0)
          (fun x ↦ deriv (fun y ↦ u 0 y) x) (fun x ↦ θ 0 x)) *
        ((13 / 8 : ℝ) *
          ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) :=
        mul_le_mul hθ_le_E h2 hsqrt_nn (le_trans hθ_nn hθ_le_E)
    _ = ((13 / 8 : ℝ) * totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) 0)
          (fun x ↦ deriv (fun y ↦ u 0 y) x) (fun x ↦ θ 0 x)) *
        ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by ring

/-- **Proposition 3.2 (`\label{estprop1}`):** Nonlinear coupling estimate on
`(μ / 2) ∫_a^b (θ_x^2 / θ) u_{tx} dx` in terms of Fisher dissipation, `‖u_{tx}‖_{L²}^2`,
`(∫_a^b (θ^{1/2})_x^2 dx)^2`, and `∫_a^b (θ^{1/2})_x^2 dx`. -/
theorem fisher_rhs_bound {a b T μ ε ε₁ : ℝ} (hab : a < b) (hT : 0 < T)
    (hε : 0 < ε) (hε₁ : 0 < ε₁) {u θ : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution1D a b T μ u θ) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∀ t ∈ Icc 0 T,
      (μ / 2 : ℝ) * (∫ x in a..b,
        (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
          deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) ≤
      ε * (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
        c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
        ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 +
        c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) := by
  let E₀ : ℝ := totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) 0)
    (fun x ↦ deriv (fun y ↦ u 0 y) x) (fun x ↦ θ 0 x)
  have hE₀_nn : 0 ≤ E₀ := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    dsimp only [E₀]
    rw [totalEnergy1D_def]
    have h1 : 0 ≤ ∫ x in a..b, deriv (fun s ↦ u s x) 0 ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in a..b, deriv (fun y ↦ u 0 y) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ x in a..b, θ 0 x :=
      intervalIntegral.integral_nonneg hab.le fun x hx ↦ (hsol.2.2.1 0 h0 x hx).le
    linarith
  let K₀ : ℝ := (13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E₀))
  refine ⟨K₀ ^ 2 / (4 * ε₁), by positivity, K₀, by positivity, fun t ht ↦ ?_⟩
  have hθ_slice : ContDiff ℝ 2 (fun y ↦ θ t y) :=
    hsol.2.1.comp (contDiff_const.prodMk contDiff_id)
  have hpos_slice : ∀ x ∈ Icc a b, 0 < θ t x := hsol.2.2.1 t ht
  let w : ℝ → ℝ := fun y ↦ Real.sqrt (θ t y)
  let v : ℝ → ℝ := fun y ↦ deriv (fun s ↦ u s y) t
  have hderiv_w_ev : ∀ x ∈ Icc a b, deriv w =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ θ t z) y / (2 * Real.sqrt (θ t y)) := by
    intro x hx
    have hθ_at : ContDiffAt ℝ 2 (fun y ↦ θ t y) x := hθ_slice.contDiffAt
    have hev_diff : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z ↦ θ t z) y := hθ_at.eventually (by simp)
    have hev_pos : ∀ᶠ y in 𝓝 x, 0 < θ t y :=
      hθ_slice.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos_slice x hx))
    filter_upwards [hev_diff, hev_pos] with y hy hyp
    exact (((Real.hasDerivAt_sqrt hyp.ne').comp y
      (hy.differentiableAt (by norm_num)).hasDerivAt).congr_deriv (by ring)).deriv
  obtain ⟨ha_slice, hb_slice⟩ := derivWithin_Icc_endpoints_zero hab
    (hθ_slice.of_le (by norm_num)) (hsol.2.2.2.2.2.2 t ht).1 (hsol.2.2.2.2.2.2 t ht).2
  have hcfhs := cfhs_ineq_1d hab hθ_slice.contDiffOn hpos_slice ha_slice hb_slice
  -- Regularity of `v` and boundary vanishing `v a = 0`, `v b = 0`
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  have hu3 : ContDiff ℝ 3 U := hsol.1
  have hv_c2 : ContDiff ℝ 2 v := by
    have hut_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ U p (1, 0)) :=
      (hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have heq : v = fun y ↦ fderiv ℝ U (t, y) (1, 0) := by
      ext y
      have h1 := ((hu3.differentiable (by norm_num) (t, y)).hasFDerivAt.comp t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).hasDerivAt
      have h2 : (fderiv ℝ U (t, y) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
          (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = fderiv ℝ U (t, y) (1, 0) := by simp
      rw [← h2]; exact h1.deriv
    rw [heq]
    exact hut_c2.comp (contDiff_const.prodMk contDiff_id)
  have hva : v a = 0 := by
    have hc : Continuous (fun s ↦ deriv (fun r ↦ u r a) s) := by
      have heq : (fun s ↦ deriv (fun r ↦ u r a) s) = fun s ↦ fderiv ℝ U (s, a) (1, 0) := by
        ext s
        have h1 := ((hu3.differentiable (by norm_num) (s, a)).hasFDerivAt.comp s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s a))).hasDerivAt
        have h2 : (fderiv ℝ U (s, a) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
            (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = fderiv ℝ U (s, a) (1, 0) := by simp
        rw [← h2]; exact h1.deriv
      rw [heq]
      exact ((hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcl : closure (Ioo 0 T) ⊆ {s | deriv (fun r ↦ u r a) s = 0} :=
      (isClosed_eq hc continuous_const).closure_subset_iff.mpr fun s hs ↦ by
        simp only [mem_ofPred_eq]
        have hev : (fun r ↦ u r a) =ᶠ[𝓝 s] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact (hsol.2.2.2.2.2.1 r (Ioo_subset_Icc_self hr)).1
        rw [hev.deriv_eq]; simp
    rw [closure_Ioo hT.ne] at hcl
    exact hcl ht
  have hvb : v b = 0 := by
    have hc : Continuous (fun s ↦ deriv (fun r ↦ u r b) s) := by
      have heq : (fun s ↦ deriv (fun r ↦ u r b) s) = fun s ↦ fderiv ℝ U (s, b) (1, 0) := by
        ext s
        have h1 := ((hu3.differentiable (by norm_num) (s, b)).hasFDerivAt.comp s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s b))).hasDerivAt
        have h2 : (fderiv ℝ U (s, b) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
            (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = fderiv ℝ U (s, b) (1, 0) := by simp
        rw [← h2]; exact h1.deriv
      rw [heq]
      exact ((hu3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hcl : closure (Ioo 0 T) ⊆ {s | deriv (fun r ↦ u r b) s = 0} :=
      (isClosed_eq hc continuous_const).closure_subset_iff.mpr fun s hs ↦ by
        simp only [mem_ofPred_eq]
        have hev : (fun r ↦ u r b) =ᶠ[𝓝 s] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact (hsol.2.2.2.2.2.1 r (Ioo_subset_Icc_self hr)).2
        rw [hev.deriv_eq]; simp
    rw [closure_Ioo hT.ne] at hcl
    exact hcl ht
  -- Continuity and derivatives of `w`, `deriv w`, `iteratedDeriv 2 w` on `Icc a b`
  have hw'_contOn : ContinuousOn (deriv w) (Icc a b) := by
    intro x hx
    have hθ'_c : Continuous (deriv (fun z ↦ θ t z)) :=
      (hθ_slice.deriv' (n := 1)).continuous
    have hne : 2 * Real.sqrt (θ t x) ≠ 0 := by positivity [Real.sqrt_pos.mpr (hpos_slice x hx)]
    have hc_rhs : ContinuousAt (fun y ↦ deriv (fun z ↦ θ t z) y / (2 * Real.sqrt (θ t y))) x :=
      hθ'_c.continuousAt.div
        ((continuous_const.mul (Real.continuous_sqrt.comp hθ_slice.continuous)).continuousAt) hne
    exact (hc_rhs.congr_of_eventuallyEq (hderiv_w_ev x hx)).continuousWithinAt
  have hw''_contOn : ContinuousOn (iteratedDeriv 2 w) (Icc a b) := by
    intro x hx
    have h2at := MeasureTheory.iteratedDeriv_two_sqrt_of_contDiffAt
      (hθ_slice.contDiffAt : ContDiffAt ℝ 2 (fun y ↦ θ t y) x) (hpos_slice x hx)
    have hev : ∀ᶠ y in 𝓝 x, iteratedDeriv 2 w y =
        iteratedDeriv 2 (fun z ↦ θ t z) y / (2 * Real.sqrt (θ t y)) -
          deriv (fun z ↦ θ t z) y ^ 2 / (4 * θ t y * Real.sqrt (θ t y)) := by
      have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < θ t y :=
        (hθ_slice.continuous.continuousAt).eventually (isOpen_Ioi.mem_nhds (hpos_slice x hx))
      filter_upwards [hpos_ev] with y hy
      exact MeasureTheory.iteratedDeriv_two_sqrt_of_contDiffAt
        (hθ_slice.contDiffAt : ContDiffAt ℝ 2 (fun z ↦ θ t z) y) hy
    have hcont_rhs : ContinuousAt (fun y ↦
        iteratedDeriv 2 (fun z ↦ θ t z) y / (2 * Real.sqrt (θ t y)) -
          deriv (fun z ↦ θ t z) y ^ 2 / (4 * θ t y * Real.sqrt (θ t y))) x := by
      have hθ'_cd : ContDiff ℝ 1 (deriv (fun z ↦ θ t z)) :=
        hθ_slice.deriv' (n := 1)
      have hθ''_c : Continuous (iteratedDeriv 2 (fun z ↦ θ t z)) := by
        have heq2 : iteratedDeriv 2 (fun z ↦ θ t z) = deriv (deriv (fun z ↦ θ t z)) := by
          ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [heq2]
        exact hθ'_cd.continuous_deriv le_rfl
      have hθ'_c : Continuous (deriv (fun z ↦ θ t z)) := hθ'_cd.continuous
      have hne1 : 2 * Real.sqrt (θ t x) ≠ 0 := by positivity [Real.sqrt_pos.mpr (hpos_slice x hx)]
      have hne2 : 4 * θ t x * Real.sqrt (θ t x) ≠ 0 := by
        have := hpos_slice x hx; have := Real.sqrt_pos.mpr (hpos_slice x hx); positivity
      exact (hθ''_c.continuousAt.div
          ((continuous_const.mul (Real.continuous_sqrt.comp hθ_slice.continuous)).continuousAt)
          hne1).sub
        ((hθ'_c.pow 2).continuousAt.div
          (((continuous_const.mul hθ_slice.continuous).mul
            (Real.continuous_sqrt.comp hθ_slice.continuous)).continuousAt) hne2)
    exact (hcont_rhs.congr_of_eventuallyEq hev).continuousWithinAt
  -- Integration by parts: `∫ (w')^2 v' = -∫ (2 w' w'') v`
  have hibp_w : (∫ x in a..b, deriv w x ^ 2 * deriv v x) =
      -∫ x in a..b, (2 * deriv w x * iteratedDeriv 2 w x) * v x := by
    refine ibp_zero_boundary_on' hab.le
      (hw'_contOn.pow 2) hv_c2.continuous.continuousOn
      (fun x hx ↦ ?_)
      (fun x _ ↦ (hv_c2.differentiable (by norm_num) x).hasDerivAt)
      ((continuousOn_const.mul hw'_contOn).mul hw''_contOn)
      (hv_c2.continuous_deriv (by norm_num)).continuousOn
      (by simp [hva, hvb])
    have hθ_at : ContDiffAt ℝ 2 (fun y ↦ θ t y) x := hθ_slice.contDiffAt
    have hθ_diff : DifferentiableAt ℝ (fun z ↦ θ t z) x := hθ_at.differentiableAt (by norm_num)
    have hθ'_diff : DifferentiableAt ℝ (deriv fun z ↦ θ t z) x :=
      ((hθ_slice.deriv' (n := 1)).differentiable one_ne_zero x)
    have hden : HasDerivAt (fun z ↦ 2 * Real.sqrt (θ t z))
        (deriv (fun z ↦ θ t z) x / Real.sqrt (θ t x)) x := by
      have h1 := ((Real.hasDerivAt_sqrt (hpos_slice x hx).ne').comp x
        hθ_diff.hasDerivAt).const_mul 2
      exact h1.congr_deriv (by ring)
    have hq := (hθ'_diff.hasDerivAt.fun_div hden
      (mul_pos two_pos (Real.sqrt_pos.mpr (hpos_slice x hx))).ne').congr_of_eventuallyEq
      (hderiv_w_ev x hx)
    have hd1' : HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hq.differentiableAt.hasDerivAt
    convert hd1'.pow 2 using 1
    ring
  -- Rewrite LHS using `deriv_sqrt_sq_eq` and `hibp_w`
  have hlhs_eq : (μ / 2 : ℝ) * ∫ x in a..b,
        (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) * deriv v x =
      ∫ x in a..b, (-4 * μ * v x * deriv w x * iteratedDeriv 2 w x) := by
    have hcongr : EqOn (fun x ↦ (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) * deriv v x)
        (fun x ↦ 4 * (deriv w x ^ 2 * deriv v x)) (Icc a b) := by
      intro x hx
      dsimp only [w]
      rw [deriv_sqrt_sq_eq (hθ_slice.differentiable (by norm_num) x) (hpos_slice x hx)]
      ring
    rw [intervalIntegral.integral_congr (uIcc_of_le hab.le ▸ hcongr),
      intervalIntegral.integral_const_mul, ← mul_assoc, hibp_w, mul_neg,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  -- Pointwise Young inequality + Agmon bound on `v x ^ 2`
  have hE_cons := energy_conservation hab hT hsol ht
  have hv_l2_sq : (∫ y in a..b, v y ^ 2) ≤ 2 * E₀ := by
    have hut_nn : 0 ≤ (1 / 2 : ℝ) * ∫ y in a..b, deriv (fun y ↦ u t y) y ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
    have hθ_nn : 0 ≤ ∫ y in a..b, θ t y :=
      intervalIntegral.integral_nonneg hab.le fun y hy ↦ (hpos_slice y hy).le
    have hE_eq : totalEnergy1D a b v (fun y ↦ deriv (fun z ↦ u t z) y) (fun y ↦ θ t y) = E₀ :=
      hE_cons
    rw [totalEnergy1D_def] at hE_eq
    linarith
  have hv_l2_nn : 0 ≤ ∫ y in a..b, v y ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hdv_l2_nn : 0 ≤ ∫ y in a..b, deriv v y ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hAgmon_const : ∀ x ∈ Icc a b,
      v x ^ 2 ≤ 2 * Real.sqrt (2 * E₀) * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ) := by
    intro x hx
    have hag := agmon_linfty_sq_le_of_left_zero hab.le (hv_c2.of_le (by norm_num)) hva hx
    have hsqrt_le : (∫ y in a..b, v y ^ 2) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * E₀) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hv_l2_sq
    calc v x ^ 2
        ≤ 2 * (∫ y in a..b, v y ^ 2) ^ (1 / 2 : ℝ) *
            (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ) := hag
      _ ≤ 2 * Real.sqrt (2 * E₀) * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
  let η : ℝ := 8 * ε / 13
  have hη : 0 < η := by positivity
  have hpt_bd : ∀ x ∈ Icc a b,
      (-4 * μ * v x * deriv w x * iteratedDeriv 2 w x) ≤
        η * iteratedDeriv 2 w x ^ 2 +
          ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E₀) *
            (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ))) * deriv w x ^ 2 := by
    intro x hx
    have hy := two_mul_abs_le_young hη (iteratedDeriv 2 w x) (2 * μ * v x * deriv w x)
    have habs_eq : 2 * |iteratedDeriv 2 w x * (2 * μ * v x * deriv w x)| =
        |-4 * μ * v x * deriv w x * iteratedDeriv 2 w x| := by
      have h1 : |-4 * μ * v x * deriv w x * iteratedDeriv 2 w x| =
          |(-2) * (iteratedDeriv 2 w x * (2 * μ * v x * deriv w x))| := by
        congr 1; ring
      rw [h1, abs_mul]
      norm_num
    have hsq_eq : (2 * μ * v x * deriv w x) ^ 2 / η =
        (13 * μ ^ 2 / (2 * ε)) * v x ^ 2 * deriv w x ^ 2 := by
      dsimp only [η]
      field_simp
      ring
    have hv_bd := hAgmon_const x hx
    have hmul_bd : (13 * μ ^ 2 / (2 * ε)) * v x ^ 2 * deriv w x ^ 2 ≤
        ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E₀) *
          (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ))) * deriv w x ^ 2 := by
      have hc_nn : 0 ≤ (13 * μ ^ 2 / (2 * ε)) * deriv w x ^ 2 := by positivity
      calc (13 * μ ^ 2 / (2 * ε)) * v x ^ 2 * deriv w x ^ 2
          = v x ^ 2 * ((13 * μ ^ 2 / (2 * ε)) * deriv w x ^ 2) := by ring
        _ ≤ (2 * Real.sqrt (2 * E₀) * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) *
              ((13 * μ ^ 2 / (2 * ε)) * deriv w x ^ 2) :=
            mul_le_mul_of_nonneg_right hv_bd hc_nn
        _ = ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E₀) *
              (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ))) * deriv w x ^ 2 := by ring
    linarith [le_abs_self (-4 * μ * v x * deriv w x * iteratedDeriv 2 w x)]
  -- Integrate the pointwise bound over `[a, b]`
  have hi_lhs : IntervalIntegrable (fun x ↦ -4 * μ * v x * deriv w x * iteratedDeriv 2 w x)
      volume a b :=
    ((((continuousOn_const.mul hv_c2.continuous.continuousOn).mul hw'_contOn).mul
      hw''_contOn).intervalIntegrable_of_Icc hab.le)
  have hi_r1 : IntervalIntegrable (fun x ↦ η * iteratedDeriv 2 w x ^ 2) volume a b :=
    ((continuousOn_const.mul (hw''_contOn.pow 2)).intervalIntegrable_of_Icc hab.le)
  have hi_r2 : IntervalIntegrable (fun x ↦
      ((13 * μ ^ 2 / (2 * ε)) * (2 * Real.sqrt (2 * E₀) *
        (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ))) * deriv w x ^ 2) volume a b :=
    ((continuousOn_const.mul (hw'_contOn.pow 2)).intervalIntegrable_of_Icc hab.le)
  have hint_le : (∫ x in a..b, -4 * μ * v x * deriv w x * iteratedDeriv 2 w x) ≤
      η * (∫ x in a..b, iteratedDeriv 2 w x ^ 2) +
        (K₀ * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) * (∫ x in a..b, deriv w x ^ 2) := by
    have hm := intervalIntegral.integral_mono_on hab.le hi_lhs (hi_r1.add hi_r2) hpt_bd
    rw [intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    convert hm using 2
    dsimp only [K₀]; ring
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
  have hyoung2 : (K₀ * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) * (∫ x in a..b, deriv w x ^ 2) ≤
      (K₀ ^ 2 / (4 * ε₁)) * (∫ y in a..b, deriv v y ^ 2) +
        ε₁ * (∫ x in a..b, deriv w x ^ 2) ^ 2 := by
    have hy := two_mul_abs_le_young (by positivity : 0 < 2 * ε₁)
      (∫ x in a..b, deriv w x ^ 2) (K₀ * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ))
    have hprod_nn : 0 ≤ (∫ x in a..b, deriv w x ^ 2) *
        (K₀ * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) := by positivity
    rw [abs_of_nonneg hprod_nn] at hy
    have hsq_dv : ((∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
        ∫ y in a..b, deriv v y ^ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hdv_l2_nn]
    have hcalc1 : (K₀ * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 / (2 * ε₁) =
        2 * ((K₀ ^ 2 / (4 * ε₁)) * ∫ y in a..b, deriv v y ^ 2) := by
      calc (K₀ * (∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 / (2 * ε₁)
          = K₀ ^ 2 * ((∫ y in a..b, deriv v y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 / (2 * ε₁) := by ring
        _ = K₀ ^ 2 * (∫ y in a..b, deriv v y ^ 2) / (2 * ε₁) := by rw [hsq_dv]
        _ = 2 * ((K₀ ^ 2 / (4 * ε₁)) * ∫ y in a..b, deriv v y ^ 2) := by field_simp; ring
    linarith
  have hlast_nn : 0 ≤ K₀ * ∫ x in a..b, deriv w x ^ 2 := by positivity
  rw [hlhs_eq]
  dsimp only [v, w] at hint_le hcfhs_mul hyoung2 hlast_nn
  linarith

/-! ### Section 3: Exponential Gronwall Closure (Theorem 3.4) -/

/-- **Theorem 3.4 (`\label{aprioritw}`):** Exponential Gronwall a priori bound for regular
solutions of system (1):
`∫_a^b (θ^{1/2})_x^2 dx + ∫_a^b u_{tx}^2 dx + ∫_a^b u_{xx}^2 dx ≤ C₁ exp(C₂ t)` for all
`t ∈ [0, T]`. -/
theorem apriori_fisher_exponential_bound {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u θ : ℝ → ℝ → ℝ} (hsol : IsClassicalSolution1D a b T μ u θ) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ t ∈ Icc 0 T,
      (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
        (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
        (∫ x in a..b, iteratedDeriv 2 (fun y ↦ u t y) x ^ 2) ≤
        C₁ * Real.exp (C₂ * t) := by
  let E₀ : ℝ := totalEnergy1D a b (fun x ↦ deriv (fun s ↦ u s x) 0)
    (fun x ↦ deriv (fun y ↦ u 0 y) x) (fun x ↦ θ 0 x)
  have h0_icc : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hE₀_nn : 0 ≤ E₀ := by
    dsimp only [E₀]
    rw [totalEnergy1D_def]
    have h1 : 0 ≤ ∫ x in a..b, deriv (fun s ↦ u s x) 0 ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in a..b, deriv (fun y ↦ u 0 y) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ x in a..b, θ 0 x :=
      intervalIntegral.integral_nonneg hab.le fun x hx ↦ (hsol.2.2.1 0 h0_icc x hx).le
    linarith
  let c₃ : ℝ := (13 / 8 : ℝ) * E₀
  have hc₃_nn : 0 ≤ c₃ := by positivity
  let ε : ℝ := 1 / 4
  let ε₁ : ℝ := 1 / (4 * (c₃ + 1))
  obtain ⟨c₁, hc₁, c₂, hc₂, hrhs⟩ :=
    fisher_rhs_bound hab hT (by positivity : 0 < ε) (by positivity : 0 < ε₁) hsol
  let F : ℝ → ℝ := fun s ↦ fisherEnergy1D a b (fun x ↦ θ s x)
    (fun x ↦ deriv (fun y ↦ deriv (fun r ↦ u r y) s) x)
    (fun x ↦ iteratedDeriv 2 (fun y ↦ u s y) x)
  let C₂ : ℝ := max (2 * c₁) (c₂ / 2)
  have hC₂_nn : 0 ≤ C₂ := le_trans (by positivity) (le_max_left _ _)
  have hF_deriv : ∀ t ∈ Icc 0 T,
      ∃ F't : ℝ, HasDerivAt F F't t ∧ F't ≤ C₂ * F t := by
    intro t ht
    refine ⟨_, fisher_energy_identity hab hT hsol ht, ?_⟩
    have hq := sqrt_grad_fourth_bound hab hT hsol ht
    have hr := hrhs t ht
    have hθ_slice : ContDiff ℝ 1 (fun y ↦ θ t y) :=
      (hsol.2.1.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have h4sqrt := integral_deriv_sq_div_eq_four_mul_integral_deriv_sqrt_sq hab.le hθ_slice
      (hsol.2.2.1 t ht)
    have hlog_nn : 0 ≤ ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun x hx ↦
        mul_nonneg (hsol.2.2.1 t ht x hx).le (sq_nonneg _)
    have hε₁_q : ε₁ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ^ 2 ≤
        (1 / 4 : ℝ) * ∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ε₁)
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
            deriv (fun y ↦ deriv (fun s ↦ u s y) t) x)) ≤
        2 * (c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
          c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hr' : (μ / 2 : ℝ) * (∫ x in a..b,
            (deriv (fun y ↦ θ t y) x ^ 2 / θ t x) *
              deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) ≤
          (1 / 4 : ℝ) * (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
            c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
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
                deriv (fun y ↦ deriv (fun s ↦ u s y) t) x)
          ≤ -(∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
              ((1 / 4 : ℝ) *
                  (∫ x in a..b, θ t x * iteratedDeriv 2 (fun y ↦ Real.log (θ t y)) x ^ 2) +
                c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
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
              (c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
                c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) :=
            hcomb_lin _ c₁ _ _ _
        _ ≤ 0 + 0 + (c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
              c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) :=
            add_le_add (add_le_add hsub_log (sub_nonpos.mpr hε₁_q)) le_rfl
        _ = c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
              c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) := by abel
    have hutx_nn : 0 ≤ ∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have huxx_nn : 0 ≤ ∫ x in a..b, iteratedDeriv 2 (fun y ↦ u t y) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hsqrt_nn : 0 ≤ ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hF_expand : F t =
        4 * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
          (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
          (∫ x in a..b, iteratedDeriv 2 (fun y ↦ u t y) x ^ 2) := by
      dsimp only [F]
      rw [fisherEnergy1D_def]
      rw [h4sqrt]
    have hlin : 2 * (c₁ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
          c₂ * (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2)) ≤ C₂ * F t := by
      rw [hF_expand]
      have h1 : 2 * c₁ ≤ C₂ := le_max_left _ _
      have h2 : c₂ / 2 ≤ C₂ := le_max_right _ _
      have ha1 : (2 * c₁) * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) ≤
          C₂ * (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hutx_nn
      have ha2 : (c₂ / 2) * (4 * ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) ≤
          C₂ * (4 * ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have ha3 : 0 ≤ C₂ * ∫ x in a..b, iteratedDeriv 2 (fun y ↦ u t y) x ^ 2 := by positivity
      have hrew_l : ∀ A B : ℝ, 2 * (c₁ * A + c₂ * B) = (2 * c₁) * A + (c₂ / 2) * (4 * B) :=
        fun A B ↦ by ring
      have hrew_r : ∀ A B D : ℝ,
          C₂ * (4 * B + A + D) = (C₂ * A + C₂ * (4 * B)) + C₂ * D := fun A B D ↦ by ring
      rw [hrew_l, hrew_r]
      exact le_add_of_le_of_nonneg (add_le_add ha1 ha2) ha3
    exact hd_le.trans hlin
  have hF_cont : ContinuousOn F (Icc 0 T) := fun t ht ↦
    (hF_deriv t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hgron : ∀ t ∈ Icc 0 T, F t ≤ gronwallBound (F 0) C₂ 0 (t - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le (f' := fun t ↦ C₂ * F t) hF_cont
      (fun t ht ↦ by
        obtain ⟨F't, hder, hle⟩ := hF_deriv t (Ico_subset_Icc_self ht)
        have hwithin : HasDerivWithinAt F F't (Ioi t) t := hder.hasDerivWithinAt
        have htend : Tendsto (slope F t) (𝓝[>] t) (𝓝 F't) :=
          (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hwithin
        intro r hr_lt
        exact (htend.eventually (gt_mem_nhds (hle.trans_lt hr_lt))).frequently)
      le_rfl (fun t _ ↦ (add_zero (C₂ * F t)).ge)
  have hF0_nn : 0 ≤ F 0 := by
    dsimp only [F]
    rw [fisherEnergy1D_def]
    have h1 : 0 ≤ ∫ x in a..b, deriv (fun y ↦ θ 0 y) x ^ 2 / θ 0 x :=
      intervalIntegral.integral_nonneg hab.le fun x hx ↦
        div_nonneg (sq_nonneg _) (hsol.2.2.1 0 h0_icc x hx).le
    have h2 : 0 ≤ ∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) 0) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ x in a..b, iteratedDeriv 2 (fun y ↦ u 0 y) x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    linarith
  refine ⟨F 0, hF0_nn, C₂, hC₂_nn, fun t ht ↦ ?_⟩
  have hθ_slice : ContDiff ℝ 1 (fun y ↦ θ t y) :=
    (hsol.2.1.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have h4sqrt := integral_deriv_sq_div_eq_four_mul_integral_deriv_sqrt_sq hab.le hθ_slice
    (hsol.2.2.1 t ht)
  have hsqrt_nn : 0 ≤ ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hFt_le : F t ≤ F 0 * Real.exp (C₂ * t) := by
    have hg := hgron t ht
    rw [gronwallBound_ε0, sub_zero] at hg
    exact hg
  have hlhs_le_F : (∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ t y)) x ^ 2) +
      (∫ x in a..b, deriv (fun y ↦ deriv (fun s ↦ u s y) t) x ^ 2) +
      (∫ x in a..b, iteratedDeriv 2 (fun y ↦ u t y) x ^ 2) ≤ F t := by
    dsimp only [F]
    rw [fisherEnergy1D_def]
    rw [h4sqrt]
    linarith
  exact hlhs_le_F.trans hFt_le

end Papers.arxiv_2303_12522
