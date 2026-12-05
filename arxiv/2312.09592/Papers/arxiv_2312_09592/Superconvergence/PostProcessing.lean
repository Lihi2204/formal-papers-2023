module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v1), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_09592.BSplineKernel
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.Spaces
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.SpatialRK
public import Papers.arxiv_2312_09592.Superconvergence.Projection
public import Papers.arxiv_2312_09592.Superconvergence.NegativeNorm

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spatial $O(h^{2p+1})$ Superconvergence of SIAC Post-Processed Discontinuous Galerkin Solutions

This module proves unconditionally under standard Lean axioms the Cockburn–Luskin–Shu–Süli
spatial $O(h^{2p+1})$ $L^2([a, b])$ superconvergence theorem (`\label{thm:pp}`) for SIAC
post-processed semi-discrete discontinuous Galerkin approximations of periodic one-dimensional
linear advection, together with its concrete specialization to the Section 3.1 / 5.1 benchmark
equation (`\label{eq:ex1}`, `\label{eq:linear}`), from Xiaozhou Li, *Efficient Time Discretization
for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`).

## Main declarations

- `continuous_postProcess_of_bdd`, `intervalIntegral_postProcess_eq_of_periodic`,
  `intervalIntegral_postProcess_mul_symm`.
- `exists_periodic_zeroMean_iteratedDeriv_eq`, `intervalIntegral_iterate_backwardStepDiff_sq_le`.
- `siacKernelMoment`, `dgPostProcessDualConst`, `dgPostProcessSmoothConst`,
  `dgPostProcessErrorConst`, `dgPostProcessErrorConst_nonneg`.
- `linearAdvection_postProcessed_dg_error_sq_le`, `linearAdvection_postProcessed_l2_sq_error_le`,
  `linearAdvection_postProcessed_l2_error_le`, `sinAdvection_postProcessed_l2_error_le`.

## Source correspondence

- `TimeDG_PP2023.tex` (`arXiv:2312.09592v1`, Section 3):
  - Equations `(eq:ustar)`–`(eq:kerner)` and Cockburn–Luskin–Shu–Süli SIAC superconvergence
    (`\label{thm:pp}`, lines 180–185): `linearAdvection_postProcessed_l2_sq_error_le`,
    `linearAdvection_postProcessed_l2_error_le`.
  - Section 3.1 benchmark (`\label{eq:ex1}`, lines 192–199):
    `sinAdvection_postProcessed_l2_error_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Filter Set
open scoped Topology ContDiff Function Interval

namespace Papers.arxiv_2312_09592

/-! ### 1. Continuity, Conservation, and Periodic Adjoint Symmetry of `postProcess` -/

private lemma intervalIntegrable_of_bdd {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w volume)
    {M : ℝ} (hM : ∀ y : ℝ, |w y| ≤ M) (u v : ℝ) : IntervalIntegrable w volume u v :=
  (intervalIntegrable_const (c := M)).mono_fun' hw_meas.restrict
    (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hM y)

private lemma continuous_intervalIntegral_of_bdd {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y : ℝ, |w y| ≤ M) :
    Continuous fun z : ℝ ↦ ∫ y in (0 : ℝ)..z, w y := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun z' hz' ↦ ?_⟩
  rw [Real.dist_eq] at hz' ⊢
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_bdd hw_meas hM 0 z')
    (intervalIntegrable_of_bdd hw_meas hM 0 z)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := w) (a := z) (b := z')
    (C := M) fun y _ ↦ by rw [Real.norm_eq_abs]; exact hM y
  rw [Real.norm_eq_abs] at hle
  calc |∫ y in z..z', w y| ≤ M * |z' - z| := hle
    _ ≤ (M + 1) * |z' - z| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hz' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma quasiMeasurePreserving_affine_sub {h : ℝ} (hh : h ≠ 0) (x s : ℝ) :
    QuasiMeasurePreserving (fun y : ℝ ↦ (x - y) / h - s) volume volume := by
  have h1 : QuasiMeasurePreserving (fun y : ℝ ↦ (-1 : ℝ) • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have h2 : QuasiMeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
    convert (measurePreserving_add_left volume x).quasiMeasurePreserving.comp h1 using 1
    ext y; simp [sub_eq_add_neg]
  have h30 : QuasiMeasurePreserving (fun z : ℝ ↦ h⁻¹ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hh)
  have h3 : QuasiMeasurePreserving (fun z : ℝ ↦ z / h) volume volume := by
    simpa only [smul_eq_mul, inv_mul_eq_div] using h30
  have h4 : QuasiMeasurePreserving (fun z : ℝ ↦ z - s) volume volume := by
    simpa [sub_eq_add_neg] using (measurePreserving_add_right volume (-s)).quasiMeasurePreserving
  exact h4.comp (h3.comp h2)

private lemma continuous_scaledBSpline_conv (m : ℕ) {h : ℝ} (hh : 0 < h) (s : ℝ)
    {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hM : ∀ y : ℝ, |w y| ≤ M) :
    Continuous fun x : ℝ ↦ ∫ y : ℝ, (1 / |h|) * centralBSpline (m + 1) ((x - y) / h - s) * w y := by
  have hM0 : 0 ≤ M := (abs_nonneg (w 0)).trans (hM 0)
  have hae_eq : ∀ x : ℝ,
      (∫ y : ℝ, (1 / |h|) * centralBSpline (m + 1) ((x - y) / h - s) * w y) =
      ∫ y : ℝ, (1 / h) * iterConvBSpline (m + 1) ((x - y) / h - s) * w y := fun x ↦ by
    rw [abs_of_pos hh]
    refine integral_congr_ae ?_
    filter_upwards [(quasiMeasurePreserving_affine_sub hh.ne' x s).ae_eq_comp
      (centralBSpline_ae_eq_iterConvBSpline m)] with y hy
    change centralBSpline (m + 1) ((x - y) / h - s) =
      iterConvBSpline (m + 1) ((x - y) / h - s) at hy
    rw [hy]
  simp_rw [hae_eq]
  rcases m with _ | k
  · have h_ind : ∀ x : ℝ,
        (∫ y : ℝ, (1 / h) * iterConvBSpline 1 ((x - y) / h - s) * w y) =
        (1 / h) * ((∫ y in (0 : ℝ)..(x - s * h + h / 2), w y) -
          ∫ y in (0 : ℝ)..(x - s * h - h / 2), w y) := fun x ↦ by
      let a₁ : ℝ := x - s * h - h / 2
      let b₁ : ℝ := x - s * h + h / 2
      have hab₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
      have hiff : ∀ y : ℝ, (x - y) / h - s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ↔ y ∈ Set.Icc a₁ b₁ := by
        intro y; simp only [Set.mem_Icc, a₁, b₁]
        constructor <;> intro ⟨h1, h2⟩
        · have h1' := mul_le_mul_of_nonneg_right h1 hh.le
          have h2' := mul_le_mul_of_nonneg_right h2 hh.le
          have hmul : ((x - y) / h - s) * h = x - y - s * h := by field_simp [hh.ne']
          rw [hmul] at h1' h2'; constructor <;> linarith
        · refine ⟨?_, ?_⟩
          · rw [le_sub_iff_add_le, le_div_iff₀ hh]; linarith
          · rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith
      have hfn : (fun y : ℝ ↦ (1 / h) * iterConvBSpline 1 ((x - y) / h - s) * w y) =
          fun y ↦ (1 / h) * Set.indicator (Set.Icc a₁ b₁) w y := funext fun y ↦ by
        rw [iterConvBSpline_one_apply]
        by_cases hy : (x - y) / h - s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hiff y).mp hy)]; ring
        · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (mt (hiff y).mpr hy)]; ring
      rw [hfn, integral_const_mul, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab₁,
        ← intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_of_bdd hw_meas hM 0 b₁) (intervalIntegrable_of_bdd hw_meas hM 0 a₁)]
    simp_rw [h_ind]
    have hF := continuous_intervalIntegral_of_bdd hw_meas hM0 hM
    exact continuous_const.mul ((hF.comp ((continuous_id.sub continuous_const).add
      continuous_const)).sub (hF.comp ((continuous_id.sub continuous_const).sub continuous_const)))
  · rw [continuous_iff_continuousAt]
    intro x₀
    let R : ℝ := 1 + |s| * h + h * (((k + 2 : ℕ) : ℝ) / 2) + 1
    let bound : ℝ → ℝ := Set.indicator (Set.Icc (x₀ - R) (x₀ + R)) fun _ ↦ (1 / h) * M
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      exact ((continuous_const.mul ((continuous_iterConvBSpline k).comp
        (((continuous_const.sub continuous_id).div_const h).sub
          continuous_const))).measurable.aestronglyMeasurable).mul hw_meas
    · filter_upwards [Ioo_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)]
        with x hx
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ Set.Icc (x₀ - R) (x₀ + R)
      · dsimp only [bound]
        rw [Set.indicator_of_mem hy, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hh),
          abs_of_nonneg (iterConvBSpline_nonneg (k + 1) _)]
        calc (1 / h) * iterConvBSpline (k + 2) ((x - y) / h - s) * |w y|
            ≤ (1 / h) * 1 * M := by
              gcongr
              · exact iterConvBSpline_le_one (k + 1) _
              · exact hM y
          _ = (1 / h) * M := by ring
      · have hgt : ((k + 2 : ℕ) : ℝ) / 2 < |(x - y) / h - s| := by
          have hy_out : R < |y - x₀| := by
            by_contra hle; rw [not_lt, abs_le] at hle
            exact hy ⟨by linarith [hle.1], by linarith [hle.2]⟩
          have hx_abs : |x - x₀| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have htri1 := abs_sub_abs_le_abs_sub (y - x₀) (x - x₀)
          rw [show (y - x₀) - (x - x₀) = y - x by ring, abs_sub_comm y x] at htri1
          have hmul : ((x - y) / h - s) * h = (x - y) - s * h := by field_simp [hh.ne']
          have htri2 := abs_sub_abs_le_abs_sub (x - y) (s * h)
          rw [← hmul, abs_mul, abs_of_pos hh, abs_mul, abs_of_pos hh] at htri2
          by_contra hle; push Not at hle
          have hle' := mul_le_mul_of_nonneg_right hle hh.le
          dsimp [R] at hy_out; linarith
        dsimp only [bound]
        rw [iterConvBSpline_eq_zero_of_abs_gt (k + 1) hgt, Set.indicator_of_notMem hy]
        simp
    · exact (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    · refine ae_of_all _ fun y ↦ ?_
      exact ((continuous_const.mul ((continuous_iterConvBSpline k).comp
        (((continuous_id.sub continuous_const).div_const h).sub continuous_const))).mul
          continuous_const).continuousAt

/-- Continuity of `postProcess r (m + 1) h w` on `ℝ` for any bounded measurable `w` and `0 < h`. -/
theorem continuous_postProcess_of_bdd (r m : ℕ) {h : ℝ} (hh : 0 < h)
    {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hM : ∀ y : ℝ, |w y| ≤ M) :
    Continuous (postProcess r (m + 1) h w) := by
  have hsum : postProcess r (m + 1) h w = fun x ↦ ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
      ∫ y : ℝ, (1 / |h|) * centralBSpline (m + 1) ((x - y) / h - siacShift r γ) * w y := by
    ext x; rw [postProcess_apply]
    have hpt : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y) * w y) = fun y ↦
        ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
          ((1 / |h|) * centralBSpline (m + 1) ((x - y) / h - siacShift r γ) * w y) := by
      ext y; rw [scaledSIACKernel_apply, siacKernel_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring
    have hint_γ : ∀ γ : Fin (r + 1), Integrable fun y : ℝ ↦ siacCoeff r (m + 1) γ *
        ((1 / |h|) * centralBSpline (m + 1) ((x - y) / h - siacShift r γ) * w y) := fun γ ↦ by
      have hb : Integrable fun y : ℝ ↦
          |(1 / |h|) * centralBSpline (m + 1) ((x - y) / h - siacShift r γ)| * M := by
        have h1 : Integrable fun z : ℝ ↦ |centralBSpline (m + 1) z| :=
          (integrable_centralBSpline m).abs
        have h2 := ((h1.comp_sub_right (siacShift r γ)).comp_div hh.ne').comp_sub_left x
        have heq : (fun y : ℝ ↦ |(1 / |h|) *
              centralBSpline (m + 1) ((x - y) / h - siacShift r γ)| * M) =
            fun y ↦ (1 / |h|) * |centralBSpline (m + 1) ((x - y) / h - siacShift r γ)| * M := by
          ext y; rw [abs_mul, abs_of_pos (one_div_pos.mpr (abs_pos.mpr hh.ne'))]
        rw [heq]; exact (h2.const_mul (1 / |h|)).mul_const M
      refine (hb.const_mul |siacCoeff r (m + 1) γ|).mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · exact (((measurable_const.mul ((measurable_centralBSpline (m + 1)).comp
          (((measurable_const.sub measurable_id).div_const h).sub
            measurable_const))).aestronglyMeasurable.mul hw_meas).const_mul _)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _))
          (abs_nonneg _)
    rw [hpt, integral_finsetSum _ fun γ _ ↦ hint_γ γ]
    exact Finset.sum_congr rfl fun γ _ ↦ integral_const_mul _ _
  rw [hsum]
  have hterm : ∀ γ : Fin (r + 1), Continuous fun x : ℝ ↦ siacCoeff r (m + 1) γ *
      ∫ y : ℝ, (1 / |h|) * centralBSpline (m + 1) ((x - y) / h - siacShift r γ) * w y :=
    fun γ ↦ continuous_const.mul (continuous_scaledBSpline_conv m hh (siacShift r γ) hw_meas hM)
  refine Finset.induction_on (Finset.univ : Finset (Fin (r + 1)))
    (by simp [continuous_const]) fun γ s hγ ih ↦ ?_
  simp_rw [Finset.sum_insert hγ]
  exact (hterm γ).add ih

/-- Integral conservation of `postProcess r (m + 1) h` over any period `[a, b]` (`a < b`,
`h ≠ 0`) for bounded measurable `(b - a)`-periodic functions. -/
theorem intervalIntegral_postProcess_eq_of_periodic (r m : ℕ) {a b h : ℝ} (hab : a < b)
    (hh : h ≠ 0) {w : ℝ → ℝ} (hw_per : Function.Periodic w (b - a))
    (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hM : ∀ x : ℝ, |w x| ≤ M) :
    ∫ x in a..b, postProcess r (m + 1) h w x = ∫ x in a..b, w x := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hp_per : Function.Periodic (postProcess r (m + 1) h w) L :=
    periodic_postProcess r (m + 1) h hw_per
  have hsh1 : ∫ x in a..b, postProcess r (m + 1) h w x =
      ∫ x in (0 : ℝ)..L, postProcess r (m + 1) h w x := by
    simpa [show a + L = b by dsimp [L]; ring] using hp_per.intervalIntegral_add_eq a 0
  have hsh2 : ∫ x in a..b, w x = ∫ x in (0 : ℝ)..L, w x := by
    simpa [show a + L = b by dsimp [L]; ring] using hw_per.intervalIntegral_add_eq a 0
  rw [hsh1, hsh2]
  have hmul := intervalIntegral_postProcess_mul_eq (v := fun _ : ℝ ↦ 1) r m hh hL hw_meas
    measurable_const.aestronglyMeasurable ⟨M, ae_of_all _ hM⟩ ⟨1, fun _ _ ↦ by norm_num⟩
  simp only [mul_one] at hmul
  rw [hmul]
  have hshift_w : ∀ z : ℝ, (∫ x in (0 : ℝ)..L, w (x - z)) = ∫ x in (0 : ℝ)..L, w x := fun z ↦ by
    have hw_L : Function.Periodic w (L - 0) := by simpa [L] using hw_per
    simpa [sub_eq_add_neg] using intervalIntegral_periodic_shift_eq (a := 0) (b := L) hw_L (-z)
  simp_rw [hshift_w, integral_mul_const]
  have hunit : ∫ z : ℝ, scaledSIACKernel r (m + 1) h z = 1 := by
    have hpoly := postProcess_poly_eq r m hh (1 : ℝ[X]) (by simp) 0
    simp only [postProcess_apply, Polynomial.eval_one, mul_one, zero_sub] at hpoly
    have hev : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (-y)) =
        fun y ↦ scaledSIACKernel r (m + 1) h y :=
      funext fun y ↦ scaledSIACKernel_neg r (Nat.succ_pos m) h y
    rwa [hev] at hpoly
  rw [hunit, one_mul]

/-- Self-adjointness of `postProcess r (m + 1) h` on `[a, b]` (`a < b`, `h ≠ 0`) for bounded
measurable `(b - a)`-periodic functions `u` and `v`. -/
theorem intervalIntegral_postProcess_mul_symm (r m : ℕ) {a b h : ℝ} (hab : a < b) (hh : h ≠ 0)
    {u v : ℝ → ℝ} (hu_per : Function.Periodic u (b - a)) (hv_per : Function.Periodic v (b - a))
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    {Mu Mv : ℝ} (hMu : ∀ x : ℝ, |u x| ≤ Mu) (hMv : ∀ x : ℝ, |v x| ≤ Mv) :
    ∫ x in a..b, postProcess r (m + 1) h u x * v x =
      ∫ x in a..b, u x * postProcess r (m + 1) h v x := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hper1 : Function.Periodic (fun x ↦ postProcess r (m + 1) h u x * v x) L :=
    fun x ↦ by dsimp only; rw [periodic_postProcess r (m + 1) h hu_per x, hv_per x]
  have hper2 : Function.Periodic (fun x ↦ u x * postProcess r (m + 1) h v x) L :=
    fun x ↦ by dsimp only; rw [hu_per x, periodic_postProcess r (m + 1) h hv_per x]
  have hs1 : ∫ x in a..b, postProcess r (m + 1) h u x * v x =
      ∫ x in (0 : ℝ)..L, postProcess r (m + 1) h u x * v x := by
    simpa [show a + L = b by dsimp [L]; ring] using hper1.intervalIntegral_add_eq a 0
  have hs2 : ∫ x in a..b, u x * postProcess r (m + 1) h v x =
      ∫ x in (0 : ℝ)..L, postProcess r (m + 1) h v x * u x := by
    have h2 := hper2.intervalIntegral_add_eq a 0
    rw [show a + L = b by dsimp [L]; ring, zero_add] at h2
    rw [h2]; exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hs1, hs2,
    intervalIntegral_postProcess_mul_eq r m hh hL hu_meas hv_meas
      ⟨Mu, ae_of_all _ hMu⟩ ⟨Mv, fun x _ ↦ hMv x⟩,
    intervalIntegral_postProcess_mul_eq r m hh hL hv_meas hu_meas
      ⟨Mv, ae_of_all _ hMv⟩ ⟨Mu, fun x _ ↦ hMu x⟩]
  have hneg : (∫ z : ℝ, scaledSIACKernel r (m + 1) h (-z) *
        ∫ x in (0 : ℝ)..L, v (x - (-z)) * u x) =
      ∫ z : ℝ, scaledSIACKernel r (m + 1) h z * ∫ x in (0 : ℝ)..L, v (x - z) * u x := by
    simpa using Measure.integral_comp_mul_left
      (fun z : ℝ ↦ scaledSIACKernel r (m + 1) h z * ∫ x in (0 : ℝ)..L, v (x - z) * u x) (-1)
  rw [← hneg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [scaledSIACKernel_neg r (Nat.succ_pos m) h z]
  congr 1
  have hp_z : Function.Periodic (fun y ↦ v y * u (y - z)) (L - 0) := fun y ↦ by
    dsimp only; rw [sub_zero, hv_per y, show y + L - z = (y - z) + L by ring, hu_per (y - z)]
  have hsh := intervalIntegral_periodic_shift_eq (a := 0) (b := L) hp_z z
  simpa [sub_neg_eq_add, mul_comm] using hsh.symm

/-! ### 2. Periodic Zero-Mean Iterated Antiderivatives -/

private lemma exists_periodic_zeroMean_hasDerivAt {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_per : Function.Periodic ψ (b - a))
    (hψ_mean : ∫ x in a..b, ψ x = 0) :
    ∃ F : ℝ → ℝ, (∀ x : ℝ, HasDerivAt F (ψ x) x) ∧
      Function.Periodic F (b - a) ∧ ∫ x in a..b, F x = 0 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let F₀ : ℝ → ℝ := fun x ↦ ∫ t in a..x, ψ t
  have hF₀_deriv : ∀ x : ℝ, HasDerivAt F₀ (ψ x) x :=
    fun x ↦ (hψ_cont.integral_hasStrictDerivAt a x).hasDerivAt
  have hF₀_c : Continuous F₀ :=
    (show Differentiable ℝ F₀ from fun x ↦ (hF₀_deriv x).differentiableAt).continuous
  let m₀ : ℝ := (1 / (b - a)) * ∫ y in a..b, F₀ y
  refine ⟨fun x ↦ F₀ x - m₀, fun x ↦ (hF₀_deriv x).sub_const m₀, fun x ↦ ?_, ?_⟩
  · dsimp only [F₀]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) a x)
      (hψ_cont.intervalIntegrable (μ := volume) x (x + (b - a)))
    have hper_int : ∫ t in x..(x + (b - a)), ψ t = 0 := by
      have h1 := hψ_per.intervalIntegral_add_eq x a
      rwa [show a + (b - a) = b by ring, hψ_mean] at h1
    linarith
  · rw [intervalIntegral.integral_sub (hF₀_c.intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [m₀]; field_simp [hba]; ring

/-- Every continuous `(b - a)`-periodic zero-mean function `ψ` admits a `C^n` `(b - a)`-periodic
zero-mean `n`-th antiderivative `Φ` satisfying `iteratedDeriv n Φ = ψ`. -/
theorem exists_periodic_zeroMean_iteratedDeriv_eq {a b : ℝ} (hab : a < b) :
    ∀ (n : ℕ) {ψ : ℝ → ℝ}, Continuous ψ → Function.Periodic ψ (b - a) →
      (∫ x in a..b, ψ x = 0) →
      ∃ Φ : ℝ → ℝ, ContDiff ℝ (n : ℕ) Φ ∧ Function.Periodic Φ (b - a) ∧
        (∫ x in a..b, Φ x = 0) ∧ iteratedDeriv n Φ = ψ
  | 0, ψ, hψ_c, hψ_p, hψ_m => ⟨ψ, contDiff_zero.mpr hψ_c, hψ_p, hψ_m, rfl⟩
  | n + 1, ψ, hψ_c, hψ_p, hψ_m => by
    obtain ⟨Φ_n, hΦn_cd, hΦn_per, hΦn_mean, hΦn_it⟩ :=
      exists_periodic_zeroMean_iteratedDeriv_eq hab n hψ_c hψ_p hψ_m
    obtain ⟨Φ, hΦ_deriv, hΦ_per, hΦ_mean⟩ :=
      exists_periodic_zeroMean_hasDerivAt hab hΦn_cd.continuous hΦn_per hΦn_mean
    have hderiv_eq : deriv Φ = Φ_n := funext fun x ↦ (hΦ_deriv x).deriv
    have hΦ_cd : ContDiff ℝ ((n + 1 : ℕ)) Φ := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun x ↦ (hΦ_deriv x).differentiableAt, by simp, hderiv_eq ▸ hΦn_cd⟩
    refine ⟨Φ, hΦ_cd, hΦ_per, hΦ_mean, ?_⟩
    rw [iteratedDeriv_succ', hderiv_eq, hΦn_it]

/-! ### 3. Periodic Summation by Parts and Divided-Difference $L^2$ Stability -/

private lemma aestronglyMeasurable_and_bdd_backwardStepDiff (h : ℝ) {e : ℝ → ℝ}
    (he_meas : AEStronglyMeasurable e volume) {M : ℝ} (hM : ∀ x : ℝ, |e x| ≤ M) :
    AEStronglyMeasurable (backwardStepDiff h e) volume ∧
      ∃ M' : ℝ, ∀ x : ℝ, |backwardStepDiff h e x| ≤ M' := by
  have heq : backwardStepDiff h e = fun x ↦ (e x - e (x - h)) * h⁻¹ :=
    funext fun x ↦ by rw [backwardStepDiff_apply, div_eq_mul_inv]
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ x - h) volume volume := by
    simpa [sub_eq_add_neg] using (measurePreserving_add_right volume (-h)).quasiMeasurePreserving
  refine ⟨heq ▸ (he_meas.sub (he_meas.comp_quasiMeasurePreserving hqmp)).mul_const h⁻¹,
    (M + M) / |h|, fun x ↦ ?_⟩
  rw [backwardStepDiff_apply, abs_div]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hM x) (hM (x - h))))
    (abs_nonneg h)

private lemma abs_intervalIntegral_mul_iterate_backwardStepDiff {a b h : ℝ} :
    ∀ (k : ℕ) {e Φ : ℝ → ℝ},
      Function.Periodic e (b - a) → AEStronglyMeasurable e volume →
      (∃ M : ℝ, ∀ x : ℝ, |e x| ≤ M) →
      Function.Periodic Φ (b - a) → Continuous Φ → ∀ (τ : ℝ),
      |∫ x in a..b, e x * (backwardStepDiff h)^[k] Φ (x + τ)| =
        |∫ x in a..b, (backwardStepDiff h)^[k] e x * Φ (x + (τ - (k : ℝ) * h))|
  | 0, _, _, _, _, _, _, _, τ => by simp
  | k + 1, e, Φ, he_per, he_meas, ⟨M, hM⟩, hΦ_per, hΦ_cont, τ => by
    let G : ℝ → ℝ := (backwardStepDiff h)^[k] Φ
    have hG_per : Function.Periodic G (b - a) := periodic_iterate_backwardStepDiff k h hΦ_per
    have hG_cont : Continuous G :=
      (contDiff_iterate_backwardStepDiff k h (contDiff_zero.mpr hΦ_cont)).continuous
    have he_int : IntervalIntegrable e volume a b := intervalIntegrable_of_bdd he_meas hM a b
    have hes_meas : AEStronglyMeasurable (fun x : ℝ ↦ e (x - h)) volume := by
      have hq : QuasiMeasurePreserving (fun x : ℝ ↦ x - h) volume volume := by
        simpa [sub_eq_add_neg] using
          (measurePreserving_add_right volume (-h)).quasiMeasurePreserving
      exact he_meas.comp_quasiMeasurePreserving hq
    have hes_int : IntervalIntegrable (fun x ↦ e (x - h)) volume a b :=
      intervalIntegrable_of_bdd hes_meas (fun x ↦ hM (x - h)) a b
    have hstep : ∫ x in a..b, e x * (backwardStepDiff h)^[k + 1] Φ (x + τ) =
        -(∫ x in a..b, backwardStepDiff h e x * G (x + (τ - h))) := by
      have hi1 : IntervalIntegrable (fun x ↦ e x * G (x + τ)) volume a b :=
        he_int.mul_continuousOn (hG_cont.comp (continuous_id.add continuous_const)).continuousOn
      have hi2 : IntervalIntegrable (fun x ↦ e x * G (x + (τ - h))) volume a b :=
        he_int.mul_continuousOn (hG_cont.comp (continuous_id.add continuous_const)).continuousOn
      have hi3 : IntervalIntegrable (fun x ↦ e (x - h) * G (x + (τ - h))) volume a b :=
        hes_int.mul_continuousOn (hG_cont.comp (continuous_id.add continuous_const)).continuousOn
      have hfn : (fun x ↦ e x * (backwardStepDiff h)^[k + 1] Φ (x + τ)) =
          fun x ↦ (1 / h) * (e x * G (x + τ) - e x * G (x + (τ - h))) := funext fun x ↦ by
        rw [Function.iterate_succ_apply']; dsimp only [G]
        rw [backwardStepDiff_apply, show x + τ - h = x + (τ - h) by ring]; ring
      have hper_prod : Function.Periodic (fun y ↦ e y * G (y + τ)) (b - a) := fun y ↦ by
        dsimp only; rw [he_per y, show y + (b - a) + τ = (y + τ) + (b - a) by ring, hG_per (y + τ)]
      have hsh : (∫ x in a..b, e x * G (x + τ)) = ∫ x in a..b, e (x - h) * G (x + (τ - h)) := by
        have h1 := (intervalIntegral_periodic_shift_eq (a := a) (b := b) hper_prod (-h)).symm
        exact h1.trans (intervalIntegral.integral_congr fun x _ ↦ by
          rw [sub_eq_add_neg, show x + -h + τ = x + (τ - h) by ring])
      have hfn2 : (fun x ↦ backwardStepDiff h e x * G (x + (τ - h))) =
          fun x ↦ -((1 / h) * (e (x - h) * G (x + (τ - h)) - e x * G (x + (τ - h)))) :=
        funext fun x ↦ by rw [backwardStepDiff_apply]; ring
      rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2, hsh,
        ← intervalIntegral.integral_sub hi3 hi2, ← intervalIntegral.integral_const_mul,
        hfn2, intervalIntegral.integral_neg, neg_neg]
    rw [hstep, abs_neg]
    obtain ⟨hb_meas, hb_bdd⟩ := aestronglyMeasurable_and_bdd_backwardStepDiff h he_meas hM
    have hb_per : Function.Periodic (backwardStepDiff h e) (b - a) :=
      periodic_iterate_backwardStepDiff 1 h he_per
    have ih := abs_intervalIntegral_mul_iterate_backwardStepDiff (h := h) k hb_per hb_meas hb_bdd
      hΦ_per hΦ_cont (τ - h)
    dsimp only [G]
    rw [ih]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Function.iterate_succ_apply (backwardStepDiff h) k e]
    congr 2
    push_cast; ring

private lemma intervalIntegral_backwardStepDiff_sq_le {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    {g : ℝ → ℝ} (hg_per : Function.Periodic g (b - a)) (hg : ContDiff ℝ 1 g) :
    ∫ x in a..b, (backwardStepDiff h g x) ^ 2 ≤ ∫ x in a..b, (deriv g x) ^ 2 := by
  have hdg_c : Continuous (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp (by simpa using hg)).2.2.continuous
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have h_pt : ∀ x : ℝ, (backwardStepDiff h g x) ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, (deriv g (x - h * θ)) ^ 2 := fun x ↦ by
    let q : ℝ → ℝ := fun θ ↦ deriv g (x - h * θ)
    have hq_c : Continuous q :=
      hdg_c.comp (continuous_const.sub (continuous_const.mul continuous_id))
    have hftc : backwardStepDiff h g x = ∫ θ in (0 : ℝ)..1, q θ := by
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -(g (x - h * t) / h)) (q θ) θ := fun θ _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ x - h * t) (-h) θ :=
          ((hasDerivAt_const θ x).sub ((hasDerivAt_id' θ).const_mul h)).congr_deriv (by ring)
        have hcomp : HasDerivAt (fun t : ℝ ↦ g (x - h * t)) (deriv g (x - h * θ) * (-h)) θ := by
          simpa [Function.comp_def] using (hg_diff (x - h * θ)).hasDerivAt.comp θ hlin
        exact ((hcomp.div_const h).neg).congr_deriv (by dsimp [q]; field_simp [hh.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hq_c.intervalIntegrable 0 1),
        backwardStepDiff_apply]
      ring_nf
    have hcs := intervalIntegral_mul_sq_le (f := fun _ ↦ 1) (g := q) zero_le_one
      ((hq_c.intervalIntegrable 0 1).congr fun θ _ ↦ (one_mul (q θ)).symm)
      intervalIntegrable_const ((hq_c.pow 2).intervalIntegrable 0 1)
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcs
    rwa [← hftc] at hcs
  have hbsd_c : Continuous (fun x ↦ (backwardStepDiff h g x) ^ 2) := by
    have heq : backwardStepDiff h g = fun x ↦ (g x - g (x - h)) / h :=
      funext fun x ↦ backwardStepDiff_apply h g x
    rw [heq]; exact (((hg.continuous.sub
      (hg.continuous.comp (continuous_id.sub continuous_const))).div_const h).pow 2)
  let F : ℝ → ℝ → ℝ := fun x θ ↦ (deriv g (x - h * θ)) ^ 2
  have hF_cont : Continuous (Function.uncurry F) :=
    (hdg_c.comp (continuous_fst.sub (continuous_const.mul continuous_snd))).pow 2
  have hF_int_on : IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc 0 1) :=
    (hF_cont.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hinner_c : Continuous fun x : ℝ ↦ ∫ θ in (0 : ℝ)..1, F x θ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let R₀ : ℝ := |x₀| + 1 + h + 1
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).bddAbove_image
      (hdg_c.pow 2).abs.continuousOn
    have h_eq : (fun x ↦ ∫ θ in (0 : ℝ)..1, F x θ) =
        fun x ↦ ∫ θ : ℝ, Set.indicator (Set.Ioc (0 : ℝ) 1) (F x) θ := funext fun x ↦ by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Ioc]
    rw [h_eq]
    refine continuousAt_of_dominated
      (bound := Set.indicator (Set.Ioc (0 : ℝ) 1) fun _ ↦ max B 0) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦
        (((hdg_c.comp (continuous_const.sub
          (continuous_const.mul continuous_id))).pow 2).measurable.indicator
            measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)]
        with x hx
      refine ae_of_all _ fun θ ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hθ : θ ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ]
        have hmem : x - h * θ ∈ Set.Icc (-R₀) R₀ := by
          have hx1 : |x| < |x₀| + 1 := abs_lt.mpr
            ⟨by linarith [neg_abs_le x₀, hx.1], by linarith [le_abs_self x₀, hx.2]⟩
          have hθ1 : 0 ≤ h * θ ∧ h * θ ≤ h :=
            ⟨mul_nonneg hh.le hθ.1.le, mul_le_of_le_one_right hh.le hθ.2⟩
          have habs : |x - h * θ| ≤ R₀ := by
            dsimp [R₀]
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg hθ1.1]; linarith)
          exact abs_le.mp habs
        exact (hB ⟨x - h * θ, hmem, rfl⟩).trans (le_max_left B 0)
      · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, abs_zero]
    · exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc
    · refine ae_of_all _ fun θ ↦ ?_
      by_cases hθ : θ ∈ Set.Ioc (0 : ℝ) 1
      · have heq_ind : (fun x ↦ Set.indicator (Set.Ioc (0 : ℝ) 1) (F x) θ) =
            fun x ↦ F x θ := funext fun x ↦ Set.indicator_of_mem hθ _
        rw [heq_ind]
        exact ((hdg_c.comp (continuous_id.sub continuous_const)).pow 2).continuousAt
      · have heq_ind : (fun x ↦ Set.indicator (Set.Ioc (0 : ℝ) 1) (F x) θ) =
            fun _ ↦ 0 := funext fun x ↦ Set.indicator_of_notMem hθ _
        rw [heq_ind]; exact continuousAt_const
  have hmono := intervalIntegral.integral_mono_on hab.le
    (hbsd_c.intervalIntegrable (μ := volume) a b)
    (hinner_c.intervalIntegrable (μ := volume) a b) fun x _ ↦ h_pt x
  rw [intervalIntegral_intervalIntegral_swap hF_int_on] at hmono
  have hdg_per : Function.Periodic (fun z ↦ (deriv g z) ^ 2) (b - a) := fun z ↦ by
    have hp1 := periodic_iteratedDeriv 1 hg_per z
    simp only [iteratedDeriv_one] at hp1
    dsimp only; rw [hp1]
  have hconst : ∀ θ : ℝ, (∫ x in a..b, F x θ) = ∫ x in a..b, (deriv g x) ^ 2 := fun θ ↦ by
    simpa [F, sub_eq_add_neg] using intervalIntegral_periodic_shift_eq hdg_per (-(h * θ))
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul] at hmono
  exact hmono

/-- Periodic $L^2$ stability of iterated backward divided differences: for `a < b`, `0 < h`, and
any `(b - a)`-periodic `g ∈ C^k(ℝ)`,
$\int_a^b ((\partial_h^-)^k g(x))^2\,dx \le \int_a^b (g^{(k)}(x))^2\,dx$. -/
theorem intervalIntegral_iterate_backwardStepDiff_sq_le {a b h : ℝ} (hab : a < b) (hh : 0 < h) :
    ∀ (k : ℕ) {g : ℝ → ℝ}, Function.Periodic g (b - a) → ContDiff ℝ (k : ℕ) g →
      ∫ x in a..b, ((backwardStepDiff h)^[k] g x) ^ 2 ≤ ∫ x in a..b, (iteratedDeriv k g x) ^ 2
  | 0, _, _, _ => le_rfl
  | k + 1, g, hg_per, hg => by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    have hdg_cd : ContDiff ℝ (k : ℕ) (deriv g) :=
      ((contDiff_succ_iff_deriv (n := k)).mp (by simpa using hg)).2.2
    have hdg_per : Function.Periodic (deriv g) (b - a) := by
      simpa only [iteratedDeriv_one] using periodic_iteratedDeriv 1 hg_per
    have h1 := intervalIntegral_backwardStepDiff_sq_le hab hh
      (periodic_iterate_backwardStepDiff k h hg_per) (contDiff_iterate_backwardStepDiff k h hg1)
    rw [← Function.iterate_succ_apply' (backwardStepDiff h) k g] at h1
    have hderiv_gk : deriv ((backwardStepDiff h)^[k] g) = (backwardStepDiff h)^[k] (deriv g) := by
      simpa only [iteratedDeriv_one] using iteratedDeriv_iterate_backwardStepDiff k h 1 hg1
    rw [hderiv_gk] at h1
    have h2 := intervalIntegral_iterate_backwardStepDiff_sq_le hab hh k hdg_per hdg_cd
    exact h1.trans (h2.trans_eq (by simp_rw [← iteratedDeriv_succ']))

/-! ### 4. SIAC Divided-Difference Duality and Post-Processed DG Error Bound -/

private lemma postProcess_iteratedDeriv_eq_sum_backwardStepDiff (r m : ℕ) {h : ℝ} (hh : h ≠ 0)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ((m + 1 : ℕ)) Φ) (x : ℝ) :
    postProcess r (m + 1) h (iteratedDeriv (m + 1) Φ) x =
      ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
        (backwardStepDiff h)^[m + 1] Φ
          (x - siacShift r γ * h + ((m + 1 : ℕ) : ℝ) * h / 2) := by
  rw [postProcess_apply]
  have hcd_m1 : Continuous (iteratedDeriv (m + 1) Φ) :=
    hΦ.continuous_iteratedDeriv (m + 1) (by exact_mod_cast le_rfl)
  have harg : ∀ (γ : Fin (r + 1)) (y : ℝ),
      (x - y) / h - siacShift r γ = ((x - siacShift r γ * h) - y) / h := fun γ y ↦ by
    field_simp [hh]; ring
  have hpt : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y) * iteratedDeriv (m + 1) Φ y) =
      fun y ↦ ∑ γ : Fin (r + 1), siacCoeff r (m + 1) γ *
        ((1 / |h|) * centralBSpline (m + 1) (((x - siacShift r γ * h) - y) / h) *
          iteratedDeriv (m + 1) Φ y) := funext fun y ↦ by
    rw [scaledSIACKernel_apply, siacKernel_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [harg γ y]; ring
  have hint_γ : ∀ γ : Fin (r + 1), Integrable fun y : ℝ ↦ siacCoeff r (m + 1) γ *
      ((1 / |h|) * centralBSpline (m + 1) (((x - siacShift r γ * h) - y) / h) *
        iteratedDeriv (m + 1) Φ y) := fun γ ↦ by
    let x' : ℝ := x - siacShift r γ * h
    let R : ℝ := |h| * (((m + 1 : ℕ) : ℝ) / 2) + 1
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := x' - R) (b := x' + R)).bddAbove_image
      hcd_m1.abs.continuousOn
    have hsupp : ∀ y ∉ Set.Icc (x' - R) (x' + R), siacCoeff r (m + 1) γ *
        ((1 / |h|) * centralBSpline (m + 1) ((x' - y) / h) * iteratedDeriv (m + 1) Φ y) = 0 := by
      intro y hy
      have hgt : ((m + 1 : ℕ) : ℝ) / 2 < |(x' - y) / h| := by
        have hy_out : R < |y - x'| := by
          by_contra hle; rw [not_lt, abs_le] at hle
          exact hy ⟨by linarith [hle.1], by linarith [hle.2]⟩
        rw [abs_div, lt_div_iff₀ (abs_pos.mpr hh), abs_sub_comm]
        dsimp [R] at hy_out; linarith
      rw [centralBSpline_eq_zero_of_abs_gt m hgt]; ring
    have h_kern : Integrable fun y : ℝ ↦
        |siacCoeff r (m + 1) γ| * ((1 / |h|) * |centralBSpline (m + 1) ((x' - y) / h)| *
          max B 0) := by
      have h1 := (((integrable_centralBSpline m).abs).comp_div hh).comp_sub_left x'
      exact ((h1.const_mul (1 / |h|)).mul_const (max B 0)).const_mul |siacCoeff r (m + 1) γ|
    have h_on : IntegrableOn (fun y : ℝ ↦ siacCoeff r (m + 1) γ *
        ((1 / |h|) * centralBSpline (m + 1) ((x' - y) / h) * iteratedDeriv (m + 1) Φ y))
        (Set.Icc (x' - R) (x' + R)) volume := by
      refine h_kern.integrableOn.mono' ?_ ?_
      · exact (((measurable_const.mul ((measurable_centralBSpline (m + 1)).comp
          ((measurable_const.sub measurable_id).div_const h))).mul
            hcd_m1.measurable).const_mul _).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine ae_of_all _ fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (one_div_pos.mpr (abs_pos.mpr hh))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((hB ⟨y, hy, rfl⟩).trans (le_max_left B 0)) (by positivity)) (abs_nonneg _)
    exact h_on.integrable_of_forall_notMem_eq_zero hsupp
  rw [hpt, integral_finsetSum _ fun γ _ ↦ hint_γ γ]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [integral_const_mul, integral_scaledCentralBSpline_mul_iteratedDeriv_eq_backwardStepDiff
    (Nat.succ_pos m) hΦ hh (x - siacShift r γ * h)]

private lemma iterate_backwardStepDiff_sub (k : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    (backwardStepDiff h)^[k] (fun x ↦ f x - g x) =
      fun x ↦ (backwardStepDiff h)^[k] f x - (backwardStepDiff h)^[k] g x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, backwardStepDiff_apply, backwardStepDiff_apply, backwardStepDiff_apply]
    ring

private lemma measurable_and_bdd_periodicDGSpace {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {w : ℝ → ℝ} (hw : w ∈ periodicDGSpace a b N p) :
    AEStronglyMeasurable w volume ∧ ∃ M : ℝ, ∀ x : ℝ, |w x| ≤ M := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let w₀ : ℝ → ℝ := fun y ↦
    ∑ j : Fin N, (meshCellIco a b N j).indicator (fun z ↦ (cellPoly hw.2 j).eval z) y
  have hw_eq : w = fun x ↦ w₀ (a + Int.fract ((x - a) / L) * L) := funext fun x ↦ by
    let k : ℤ := ⌊(x - a) / L⌋
    let x₀ : ℝ := a + Int.fract ((x - a) / L) * L
    have hx_shift : x = x₀ + k • L := by
      have hmul : Int.fract ((x - a) / L) * L + (k : ℝ) * L = x - a := by
        rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hL.ne']
      rw [zsmul_eq_mul]; linarith
    have hw_x : w x = w x₀ := by rw [hx_shift]; simpa [zsmul_eq_mul, L] using hw.1.int_mul k x₀
    have hm := Int.fract_div_mul_self_mem_Ico L (x - a) hL
    have hx₀_mem : x₀ ∈ Set.Ico a b :=
      ⟨by dsimp [x₀]; linarith [hm.1], by dsimp [x₀]; linarith [hm.2]⟩
    rw [← iUnion_meshCellIco hab hN] at hx₀_mem
    rcases Set.mem_iUnion.mp hx₀_mem with ⟨j, hj⟩
    rw [hw_x, eqOn_cellPoly_meshCellIco hw.2 j hj]
    dsimp only [w₀]; rw [Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem hj]
    · intro i _ hij
      have hdisj := pairwiseDisjoint_meshCellIco hab hN (Set.mem_univ i) (Set.mem_univ j) hij
      rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hj)]
    · intro hjm; exact absurd (Finset.mem_univ j) hjm
  have hw₀_meas : Measurable w₀ := Finset.measurable_sum _ fun j _ ↦ by
    rw [meshCellIco_def]
    exact (cellPoly hw.2 j).continuous.measurable.indicator measurableSet_Ico
  have hmeas : Measurable w := hw_eq ▸ hw₀_meas.comp (measurable_const.add
    ((measurable_fract.comp ((measurable_id.sub_const a).div_const L)).mul_const L))
  have hcell_bdd : ∀ j : Fin N, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Set.Icc a b,
      |(cellPoly hw.2 j).eval y| ≤ B := fun j ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (cellPoly hw.2 j).continuous.abs.continuousOn
    exact ⟨max B 0, le_max_right B 0, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_left B 0)⟩
  choose B hB_nn hB using hcell_bdd
  refine ⟨hmeas.aestronglyMeasurable, ∑ j : Fin N, B j, fun x ↦ ?_⟩
  let x₀ : ℝ := a + Int.fract ((x - a) / L) * L
  have hm := Int.fract_div_mul_self_mem_Ico L (x - a) hL
  have hx₀_icc : x₀ ∈ Set.Icc a b :=
    ⟨by dsimp [x₀]; linarith [hm.1], by dsimp [x₀, L] at *; linarith [hm.2]⟩
  rw [congrFun hw_eq x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : x₀ ∈ meshCellIco a b N j
  · rw [Set.indicator_of_mem hj]; exact hB j x₀ hx₀_icc
  · rw [Set.indicator_of_notMem hj, abs_zero]; exact hB_nn j

private lemma bdd_of_continuous_periodic {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (b - a)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hg_cont.abs.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun x ↦ ?_⟩
  let k : ℤ := ⌊(x - a) / L⌋
  let x₀ : ℝ := a + Int.fract ((x - a) / L) * L
  have hx_shift : x = x₀ + k • L := by
    have hmul : Int.fract ((x - a) / L) * L + (k : ℝ) * L = x - a := by
      rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hL.ne']
    rw [zsmul_eq_mul]; linarith
  have hgx : g x = g x₀ := by rw [hx_shift]; simpa [zsmul_eq_mul, L] using hg_per.int_mul k x₀
  have hm := Int.fract_div_mul_self_mem_Ico L (x - a) hL
  have hx₀_icc : x₀ ∈ Set.Icc a b :=
    ⟨by dsimp [x₀]; linarith [hm.1], by dsimp [x₀, L] at *; linarith [hm.2]⟩
  rw [hgx]; exact (hB ⟨x₀, hx₀_icc, rfl⟩).trans (le_max_left B 0)

/-- Absolute moment $\int_{\mathbb{R}} |K^{(2p, p+1)}(z)|\,|z|^{2p+1}\,dz$ of the SIAC kernel. -/
def siacKernelMoment (p : ℕ) : ℝ :=
  ∫ z : ℝ, |siacKernel (2 * p) (p + 1) z| * |z| ^ (2 * p + 1)

lemma siacKernelMoment_def (p : ℕ) :
    siacKernelMoment p = ∫ z : ℝ, |siacKernel (2 * p) (p + 1) z| * |z| ^ (2 * p + 1) := by rfl

lemma siacKernelMoment_nonneg (p : ℕ) : 0 ≤ siacKernelMoment p :=
  integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)

/-- Explicit degree-dependent constant for the post-processed DG negative-order error component. -/
def dgPostProcessDualConst (p : ℕ) : ℝ :=
  (∑ γ : Fin (2 * p + 1), |siacCoeff (2 * p) (p + 1) γ|) * dgDualErrorConst p

lemma dgPostProcessDualConst_def (p : ℕ) :
    dgPostProcessDualConst p =
      (∑ γ : Fin (2 * p + 1), |siacCoeff (2 * p) (p + 1) γ|) * dgDualErrorConst p := by rfl

lemma dgPostProcessDualConst_nonneg (p : ℕ) : 0 ≤ dgPostProcessDualConst p :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (dgDualErrorConst_nonneg p)

/-- Explicit degree-dependent constant for the smooth SIAC kernel Taylor remainder. -/
def dgPostProcessSmoothConst (p : ℕ) : ℝ :=
  siacKernelMoment p / ((2 * p + 1).factorial : ℝ)

lemma dgPostProcessSmoothConst_def (p : ℕ) :
    dgPostProcessSmoothConst p = siacKernelMoment p / ((2 * p + 1).factorial : ℝ) := by rfl

lemma dgPostProcessSmoothConst_nonneg (p : ℕ) : 0 ≤ dgPostProcessSmoothConst p := by
  have := siacKernelMoment_nonneg p
  rw [dgPostProcessSmoothConst_def]; positivity

/-- Combined explicit constant for squared $L^2([a, b])$ SIAC post-processing superconvergence. -/
def dgPostProcessErrorConst (p : ℕ) (L c T : ℝ) : ℝ :=
  2 * L ^ 2 * (dgPostProcessSmoothConst p) ^ 2 +
    2 * (dgPostProcessDualConst p * (L + |c| * T)) ^ 2

lemma dgPostProcessErrorConst_def (p : ℕ) (L c T : ℝ) :
    dgPostProcessErrorConst p L c T =
      2 * L ^ 2 * (dgPostProcessSmoothConst p) ^ 2 +
        2 * (dgPostProcessDualConst p * (L + |c| * T)) ^ 2 := by rfl

lemma dgPostProcessErrorConst_nonneg (p : ℕ) (L c T : ℝ) :
    0 ≤ dgPostProcessErrorConst p L c T := by
  rw [dgPostProcessErrorConst_def]; positivity

private lemma iteratedDeriv_comp_iteratedDeriv (m k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  ext x
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

private lemma contDiff_iteratedDeriv_nat (m : ℕ) :
    ∀ (k : ℕ) {f : ℝ → ℝ}, ContDiff ℝ ((m + k : ℕ)) f → ContDiff ℝ (m : ℕ) (iteratedDeriv k f)
  | 0, _, hf => by simpa using hf
  | k + 1, f, hf => by
    have hf_succ : ContDiff ℝ ((m + k : ℕ) + 1) f := by
      have : m + (k + 1) = (m + k) + 1 := by omega
      exact_mod_cast (this ▸ hf)
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_nat m k ((contDiff_succ_iff_deriv (n := m + k)).mp hf_succ).2.2

/-- $O(h^{2p+1})$ $L^2([a, b])$ bound on the SIAC post-processed DG discretization error
$K_h^{(2p+1, p+1)} * (u(\cdot, T) - u_h(\cdot, T))$ via periodic divided-difference duality. -/
theorem linearAdvection_postProcessed_dg_error_sq_le (c : ℝ) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (p : ℕ) {T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_per : Function.Periodic u₀ (b - a)) (hu₀ : ContDiff ℝ ((2 * p + 3 : ℕ)) u₀)
    {u_h : ℝ → ℝ → ℝ} (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    ∫ x in a..b, (postProcess (2 * p) (p + 1) (meshWidth a b N)
        (fun y ↦ linearAdvectionSol c u₀ y T - u_h y T) x) ^ 2 ≤
      (dgPostProcessDualConst p * (b - a + |c| * T)) ^ 2 *
        (meshWidth a b N) ^ (2 * (2 * p + 1)) *
        ((∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
          c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2) := by
  let h : ℝ := meshWidth a b N
  have hh : 0 < h := meshWidth_pos hab hN
  have hT : 0 ≤ T := hsol.1
  obtain ⟨cm, _, hu_h_eq, _⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  let u_T : ℝ → ℝ := fun x ↦ linearAdvectionSol c u₀ x T
  let uh_T : ℝ → ℝ := fun x ↦ u_h x T
  let e_T : ℝ → ℝ := fun x ↦ u_T x - uh_T x
  have hu_T_cont : Continuous u_T := by
    have : u_T = fun x ↦ u₀ (x - c * T) := funext fun x ↦ linearAdvectionSol_apply c u₀ x T
    rw [this]; exact hu₀.continuous.comp (continuous_id.sub continuous_const)
  have hu_T_per : Function.Periodic u_T (b - a) := periodic_linearAdvectionSol hu₀_per T
  have huh_T_eq : uh_T = (dgModalEquiv hab hN p (cm T) : ℝ → ℝ) :=
    funext fun x ↦ hu_h_eq T ⟨hT, le_rfl⟩ x
  have huh_T_mem : uh_T ∈ periodicDGSpace a b N p := huh_T_eq ▸ (dgModalEquiv hab hN p (cm T)).2
  obtain ⟨Mu, _, hMu⟩ := bdd_of_continuous_periodic hab hu_T_cont hu_T_per
  obtain ⟨hm_uh, Muh, hMuh⟩ := measurable_and_bdd_periodicDGSpace hab hN huh_T_mem
  have he_per : Function.Periodic e_T (b - a) := hu_T_per.sub huh_T_mem.1
  have he_meas : AEStronglyMeasurable e_T volume :=
    hu_T_cont.measurable.aestronglyMeasurable.sub hm_uh
  have he_bdd : ∀ x : ℝ, |e_T x| ≤ Mu + Muh :=
    fun x ↦ (abs_sub _ _).trans (add_le_add (hMu x) (hMuh x))
  have he_mean : ∫ x in a..b, e_T x = 0 := by
    have hi_u : IntervalIntegrable u_T volume a b := hu_T_cont.intervalIntegrable a b
    have hi_uh : IntervalIntegrable uh_T volume a b :=
      intervalIntegrable_dgSpace hab hN huh_T_mem.2
    have h1 : ∫ x in a..b, u_T x = ∫ x in a..b, u₀ x := by
      have : u_T = fun x ↦ u₀ (x + -(c * T)) := funext fun x ↦ by
        dsimp only [u_T]; rw [linearAdvectionSol_apply, sub_eq_add_neg]
      rw [this]; exact intervalIntegral_periodic_shift_eq hu₀_per (-(c * T))
    have h2 : ∫ x in a..b, uh_T x = ∫ x in a..b, u₀ x :=
      integral_isSemiDiscreteLinearDGSolution_eq (hu₀.continuous.intervalIntegrable a b)
        hsol ⟨hT, le_rfl⟩
    rw [show e_T = fun x ↦ u_T x - uh_T x from rfl, intervalIntegral.integral_sub hi_u hi_uh,
      h1, h2, sub_self]
  let ψ : ℝ → ℝ := postProcess (2 * p) (p + 1) h e_T
  have hψ_cont : Continuous ψ := continuous_postProcess_of_bdd (2 * p) p hh he_meas he_bdd
  have hψ_per : Function.Periodic ψ (b - a) := periodic_postProcess (2 * p) (p + 1) h he_per
  have hψ_mean : ∫ x in a..b, ψ x = 0 := by
    rw [intervalIntegral_postProcess_eq_of_periodic (2 * p) p hab hh.ne' he_per he_meas he_bdd,
      he_mean]
  obtain ⟨Mψ, _, hMψ⟩ := bdd_of_continuous_periodic hab hψ_cont hψ_per
  obtain ⟨Φ, hΦ_cd, hΦ_per, _, hΦ_it⟩ :=
    exists_periodic_zeroMean_iteratedDeriv_eq hab (p + 1) hψ_cont hψ_per hψ_mean
  let I : ℝ := ∫ x in a..b, (ψ x) ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  let E_u : ℝ := (∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
    c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2
  have hEu_nn : 0 ≤ E_u := add_nonneg
    (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _))
  have hI_symm : I = ∫ x in a..b, e_T x *
      postProcess (2 * p) (p + 1) h (iteratedDeriv (p + 1) Φ) x := by
    have hsq : I = ∫ x in a..b, ψ x * iteratedDeriv (p + 1) Φ x := by
      dsimp only [I]; rw [hΦ_it]; exact intervalIntegral.integral_congr fun _ _ ↦ sq _
    rw [hsq, hΦ_it]
    exact intervalIntegral_postProcess_mul_symm (2 * p) p hab hh.ne' he_per hψ_per he_meas
      hψ_cont.measurable.aestronglyMeasurable he_bdd hMψ
  have hI_sum : I = ∑ γ : Fin (2 * p + 1), siacCoeff (2 * p) (p + 1) γ *
      ∫ x in a..b, e_T x * (backwardStepDiff h)^[p + 1] Φ
        (x + (-siacShift (2 * p) γ * h + ((p + 1 : ℕ) : ℝ) * h / 2)) := by
    rw [hI_symm]
    have hfn : (fun x ↦ e_T x * postProcess (2 * p) (p + 1) h (iteratedDeriv (p + 1) Φ) x) =
        fun x ↦ ∑ γ : Fin (2 * p + 1), siacCoeff (2 * p) (p + 1) γ *
          (e_T x * (backwardStepDiff h)^[p + 1] Φ
            (x + (-siacShift (2 * p) γ * h + ((p + 1 : ℕ) : ℝ) * h / 2))) := funext fun x ↦ by
      rw [postProcess_iteratedDeriv_eq_sum_backwardStepDiff (2 * p) p hh.ne' hΦ_cd x,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [show x - siacShift (2 * p) γ * h + ((p + 1 : ℕ) : ℝ) * h / 2 =
        x + (-siacShift (2 * p) γ * h + ((p + 1 : ℕ) : ℝ) * h / 2) by ring]; ring
    have he_int := intervalIntegrable_of_bdd he_meas he_bdd a b
    have hG_c : Continuous ((backwardStepDiff h)^[p + 1] Φ) :=
      (contDiff_iterate_backwardStepDiff (p + 1) h (contDiff_zero.mpr hΦ_cd.continuous)).continuous
    rw [hfn, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun γ _ ↦ intervalIntegral.integral_const_mul _ _
    · intro γ _
      exact (he_int.mul_continuousOn
        (hG_c.comp (continuous_id.add continuous_const)).continuousOn).const_mul _
  let w₀ : ℝ → ℝ := (backwardStepDiff h)^[p + 1] u₀
  let w_h : ℝ → ℝ → ℝ := fun x t ↦ (backwardStepDiff h)^[p + 1] (fun y ↦ u_h y t) x
  have hw₀_per : Function.Periodic w₀ (b - a) :=
    periodic_iterate_backwardStepDiff (p + 1) h hu₀_per
  have hw₀_cd : ContDiff ℝ ((p + 2 : ℕ)) w₀ :=
    contDiff_iterate_backwardStepDiff (p + 1) h
      (hu₀.of_le (by exact_mod_cast (show p + 2 ≤ 2 * p + 3 by omega)))
  have hw_sol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T w₀ w_h :=
    isSemiDiscreteLinearDGSolution_iterate_backwardStepDiff (p + 1) hu₀_per hu₀.continuous hsol
  have he_iter : (backwardStepDiff h)^[p + 1] e_T =
      fun x ↦ linearAdvectionSol c w₀ x T - w_h x T := by
    rw [show e_T = fun x ↦ linearAdvectionSol c u₀ x T - u_h x T from rfl,
      iterate_backwardStepDiff_sub, linearAdvectionSol_iterate_backwardStepDiff]
  have hw₀_E : (∫ x in a..b, (iteratedDeriv (p + 1) w₀ x) ^ 2) +
      c ^ 2 * T ^ 2 * (∫ x in a..b, (iteratedDeriv (p + 2) w₀ x) ^ 2) ≤ E_u := by
    have h1_cd : ContDiff ℝ ((p + 1 : ℕ)) u₀ :=
      hu₀.of_le (by exact_mod_cast (show p + 1 ≤ 2 * p + 3 by omega))
    have h2_cd : ContDiff ℝ ((p + 2 : ℕ)) u₀ :=
      hu₀.of_le (by exact_mod_cast (show p + 2 ≤ 2 * p + 3 by omega))
    have h1_eq : iteratedDeriv (p + 1) w₀ =
        (backwardStepDiff h)^[p + 1] (iteratedDeriv (p + 1) u₀) :=
      iteratedDeriv_iterate_backwardStepDiff (p + 1) h (p + 1) h1_cd
    have h2_eq : iteratedDeriv (p + 2) w₀ =
        (backwardStepDiff h)^[p + 1] (iteratedDeriv (p + 2) u₀) :=
      iteratedDeriv_iterate_backwardStepDiff (p + 1) h (p + 2) h2_cd
    have hd1_cd : ContDiff ℝ ((p + 1 : ℕ)) (iteratedDeriv (p + 1) u₀) :=
      contDiff_iteratedDeriv_nat (p + 1) (p + 1)
        (hu₀.of_le (by exact_mod_cast (show (p + 1) + (p + 1) ≤ 2 * p + 3 by omega)))
    have hd2_cd : ContDiff ℝ ((p + 1 : ℕ)) (iteratedDeriv (p + 2) u₀) :=
      contDiff_iteratedDeriv_nat (p + 1) (p + 2)
        (hu₀.of_le (by exact_mod_cast (show (p + 1) + (p + 2) ≤ 2 * p + 3 by omega)))
    have hb1 := intervalIntegral_iterate_backwardStepDiff_sq_le hab hh (p + 1)
      (periodic_iteratedDeriv (p + 1) hu₀_per) hd1_cd
    have hb2 := intervalIntegral_iterate_backwardStepDiff_sq_le hab hh (p + 1)
      (periodic_iteratedDeriv (p + 2) hu₀_per) hd2_cd
    rw [← h1_eq, iteratedDeriv_comp_iteratedDeriv, show p + 1 + (p + 1) = 2 * p + 2 by omega] at hb1
    rw [← h2_eq, iteratedDeriv_comp_iteratedDeriv, show p + 1 + (p + 2) = 2 * p + 3 by omega] at hb2
    exact add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 (by positivity))
  let K_bnd : ℝ := dgPostProcessDualConst p * (b - a + |c| * T) * h ^ (2 * p + 1) * Real.sqrt E_u
  have hK_nn : 0 ≤ K_bnd := by
    have := dgPostProcessDualConst_nonneg p
    have : 0 ≤ b - a := (sub_pos.mpr hab).le
    dsimp only [K_bnd]; positivity
  have h_term : ∀ γ : Fin (2 * p + 1),
      |∫ x in a..b, e_T x * (backwardStepDiff h)^[p + 1] Φ
        (x + (-siacShift (2 * p) γ * h + ((p + 1 : ℕ) : ℝ) * h / 2))| ≤
      dgDualErrorConst p * (b - a + |c| * T) * h ^ (2 * p + 1) * Real.sqrt E_u * Real.sqrt I := by
    intro γ
    let τ_γ : ℝ := -siacShift (2 * p) γ * h + ((p + 1 : ℕ) : ℝ) * h / 2
    let σ_γ : ℝ := τ_γ - ((p + 1 : ℕ) : ℝ) * h
    rw [abs_intervalIntegral_mul_iterate_backwardStepDiff (p + 1) he_per he_meas
      ⟨Mu + Muh, he_bdd⟩ hΦ_per hΦ_cd.continuous τ_γ, he_iter]
    let φ_γ : ℝ → ℝ := fun x ↦ Φ (x + σ_γ)
    have hφ_per : Function.Periodic φ_γ (b - a) := fun x ↦ by
      dsimp only [φ_γ]; rw [show x + (b - a) + σ_γ = (x + σ_γ) + (b - a) by ring, hΦ_per]
    have hφ_cd : ContDiff ℝ ((p + 1 : ℕ)) φ_γ := hΦ_cd.comp (contDiff_id.add contDiff_const)
    have hdual := abs_integral_linearAdvection_dg_error_mul_le c hab hN p hw₀_per hw₀_cd
      hw_sol hφ_per hφ_cd
    have hφ_E : (∫ x in a..b, (iteratedDeriv (p + 1) φ_γ x) ^ 2) = I := by
      have hfn : (fun x ↦ (iteratedDeriv (p + 1) φ_γ x) ^ 2) =
          fun x ↦ (iteratedDeriv (p + 1) Φ (x + σ_γ)) ^ 2 := funext fun x ↦ by
        dsimp only [φ_γ]; rw [iteratedDeriv_comp_add_right_eq]
      have hp_it : Function.Periodic (fun z ↦ (iteratedDeriv (p + 1) Φ z) ^ 2) (b - a) :=
        fun z ↦ congrArg (· ^ 2) (periodic_iteratedDeriv (p + 1) hΦ_per z)
      rw [hfn, intervalIntegral_periodic_shift_eq hp_it σ_γ, hΦ_it]
    rw [hφ_E] at hdual
    refine hdual.trans ?_
    have hC_nn : 0 ≤ dgDualErrorConst p * (b - a + |c| * T) * h ^ (2 * p + 1) := by
      have := dgDualErrorConst_nonneg p
      have : 0 ≤ b - a := (sub_pos.mpr hab).le
      positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw₀_E) hC_nn) (Real.sqrt_nonneg I)
  have hI_le : I ≤ K_bnd * Real.sqrt I := by
    calc I ≤ |I| := le_abs_self I
      _ ≤ ∑ γ : Fin (2 * p + 1), |siacCoeff (2 * p) (p + 1) γ| *
            |∫ x in a..b, e_T x * (backwardStepDiff h)^[p + 1] Φ
              (x + (-siacShift (2 * p) γ * h + ((p + 1 : ℕ) : ℝ) * h / 2))| := by
          rw [hI_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun γ _ ↦ (abs_mul _ _).le)
      _ ≤ ∑ γ : Fin (2 * p + 1), |siacCoeff (2 * p) (p + 1) γ| *
            (dgDualErrorConst p * (b - a + |c| * T) * h ^ (2 * p + 1) *
              Real.sqrt E_u * Real.sqrt I) :=
          Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (h_term γ) (abs_nonneg _)
      _ = K_bnd * Real.sqrt I := by
          dsimp only [K_bnd]; rw [← Finset.sum_mul, dgPostProcessDualConst_def]; ring
  have hsqrt_le : Real.sqrt I ≤ K_bnd := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg I) with h0 | hpos
    · rw [← h0]; exact hK_nn
    · refine le_of_mul_le_mul_right ?_ hpos
      rwa [← sq, Real.sq_sqrt hI_nn]
  have hI_sq : I ≤ K_bnd ^ 2 := by
    rw [← Real.sq_sqrt hI_nn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg I) hsqrt_le 2
  refine hI_sq.trans_eq ?_
  dsimp only [K_bnd]
  rw [mul_pow, mul_pow, Real.sq_sqrt hEu_nn, ← pow_mul, mul_comm (2 * p + 1) 2]

/-! ### 5. Theorem 3.1 (`\label{thm:pp}`): $O(h^{2p+1})$ SIAC Superconvergence and Benchmark -/

private lemma abs_le_sqrt_periodic_deriv_sq {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (b - a)) (hg : ContDiff ℝ 1 g)
    (hg_mean : ∫ x in a..b, g x = 0) (y : ℝ) :
    |g y| ≤ Real.sqrt (b - a) * Real.sqrt (∫ s in a..b, (deriv g s) ^ 2) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hdg_c : Continuous (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp (by simpa using hg)).2.2.continuous
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  let k : ℤ := ⌊(y - a) / L⌋
  let y₁ : ℝ := a + Int.fract ((y - a) / L) * L
  have hy_shift : y = y₁ + k • L := by
    have hmul : Int.fract ((y - a) / L) * L + (k : ℝ) * L = y - a := by
      rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hL.ne']
    rw [zsmul_eq_mul]; linarith
  have hgy : g y = g y₁ := by rw [hy_shift]; simpa [zsmul_eq_mul, L] using hg_per.int_mul k y₁
  have hm := Int.fract_div_mul_self_mem_Ico L (y - a) hL
  have hy₁_icc : y₁ ∈ Set.Icc a b :=
    ⟨by dsimp [y₁]; linarith [hm.1], by dsimp [y₁, L] at *; linarith [hm.2]⟩
  rw [hgy]
  have h_sub_le : ∀ x ∈ Set.Icc a b, |g y₁ - g x| ≤ ∫ s in a..b, |deriv g s| := fun x hx ↦ by
    have hftc : g y₁ - g x = ∫ s in x..y₁, deriv g s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hg_diff s).hasDerivAt)
        (hdg_c.intervalIntegrable x y₁)).symm
    rw [hftc]
    have hsub_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
        |∫ s in u..v, deriv g s| ≤ ∫ s in a..b, |deriv g s| := fun {u v} hau huv hvb ↦ by
      have ha_int : ∀ p q : ℝ, IntervalIntegrable (fun s ↦ |deriv g s|) volume p q :=
        fun p q ↦ hdg_c.abs.intervalIntegrable p q
      have h1 : |∫ s in u..v, deriv g s| ≤ ∫ s in u..v, |deriv g s| :=
        intervalIntegral.abs_integral_le_integral_abs huv
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (ha_int a u) (ha_int u b)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (ha_int u v) (ha_int v b)
      have hnn1 : 0 ≤ ∫ s in a..u, |deriv g s| :=
        intervalIntegral.integral_nonneg hau fun _ _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∫ s in v..b, |deriv g s| :=
        intervalIntegral.integral_nonneg hvb fun _ _ ↦ abs_nonneg _
      linarith
    rcases le_total x y₁ with hxy | hyx
    · exact hsub_int hx.1 hxy hy₁_icc.2
    · rw [intervalIntegral.integral_symm, abs_neg]
      exact hsub_int hy₁_icc.1 hyx hx.2
  have h_avg : L * g y₁ = ∫ x in a..b, (g y₁ - g x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hg.continuous.intervalIntegrable a b),
      intervalIntegral.integral_const, hg_mean, sub_zero, smul_eq_mul]
  have hL_gy : L * |g y₁| ≤ L * ∫ s in a..b, |deriv g s| := by
    have h1 : |L * g y₁| ≤ ∫ x in a..b, |g y₁ - g x| := by
      rw [h_avg]; exact intervalIntegral.abs_integral_le_integral_abs hab.le
    have h2 : ∫ x in a..b, |g y₁ - g x| ≤ ∫ _ in a..b, (∫ s in a..b, |deriv g s|) :=
      intervalIntegral.integral_mono_on hab.le
        ((continuous_const.sub hg.continuous).abs.intervalIntegrable a b)
        intervalIntegrable_const fun x hx ↦ h_sub_le x hx
    rw [abs_mul, abs_of_pos hL] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact h1.trans h2
  have hgy_l1 : |g y₁| ≤ ∫ s in a..b, |deriv g s| := le_of_mul_le_mul_left hL_gy hL
  let da : ℝ → ℝ := fun s ↦ |deriv g s|
  have hda_c : Continuous da := hdg_c.abs
  have hcs := intervalIntegral_mul_sq_le (f := fun _ ↦ 1) (g := da) hab.le
    ((hda_c.intervalIntegrable a b).congr fun s _ ↦ (one_mul (da s)).symm)
    intervalIntegrable_const ((hda_c.pow 2).intervalIntegrable a b)
  simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul] at hcs
  have h_abs_sq : (∫ s in a..b, |deriv g s|) ^ 2 ≤ L * ∫ s in a..b, (deriv g s) ^ 2 := by
    simpa [da, sq_abs] using hcs
  have h_l1_nn : 0 ≤ ∫ s in a..b, |deriv g s| :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _
  refine hgy_l1.trans ?_
  rw [← Real.sqrt_sq h_l1_nn, ← Real.sqrt_mul hL.le]
  exact Real.sqrt_le_sqrt h_abs_sq

/-- **Cockburn–Luskin–Shu–Süli squared $L^2([a, b])$ SIAC superconvergence**:
for any $(b - a)$-periodic initial profile $u_0 \in C^{2p+3}(\mathbb{R})$ and semi-discrete DG
solution $u_h$ of the linear advection equation $u_t + (c u)_x = 0$ on a uniform grid of $N > 0$
cells (`h = meshWidth a b N`), the SIAC post-processed approximation satisfies
$\int_a^b \bigl(u(x, T) - (K_h^{(2p+1, p+1)} * u_h(\cdot, T))(x)\bigr)^2\,dx \le
  C_{\mathrm{pp}}(p, b - a, c, T)\, h^{2(2p+1)}
  \bigl(\|u_0^{(2p+2)}\|_{L^2}^2 + c^2 T^2 \|u_0^{(2p+3)}\|_{L^2}^2\bigr)$. -/
theorem linearAdvection_postProcessed_l2_sq_error_le (c : ℝ) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (p : ℕ) {T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_per : Function.Periodic u₀ (b - a)) (hu₀ : ContDiff ℝ ((2 * p + 3 : ℕ)) u₀)
    {u_h : ℝ → ℝ → ℝ} (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    ∫ x in a..b, (linearAdvectionSol c u₀ x T -
        postProcess (2 * p) (p + 1) (meshWidth a b N) (fun y ↦ u_h y T) x) ^ 2 ≤
      dgPostProcessErrorConst p (b - a) c T * (meshWidth a b N) ^ (2 * (2 * p + 1)) *
        ((∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
          c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2) := by
  let h : ℝ := meshWidth a b N
  let L : ℝ := b - a
  have hh : 0 < h := meshWidth_pos hab hN
  have hL : 0 < L := sub_pos.mpr hab
  have hT : 0 ≤ T := hsol.1
  obtain ⟨cm, _, hu_h_eq, _⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  let u_T : ℝ → ℝ := fun x ↦ linearAdvectionSol c u₀ x T
  let uh_T : ℝ → ℝ := fun x ↦ u_h x T
  let e_T : ℝ → ℝ := fun x ↦ u_T x - uh_T x
  have hu_T_cd : ContDiff ℝ ((2 * p + 1 : ℕ)) u_T := by
    have : u_T = fun x ↦ u₀ (x - c * T) := funext fun x ↦ linearAdvectionSol_apply c u₀ x T
    rw [this]
    exact (hu₀.of_le (by exact_mod_cast (show 2 * p + 1 ≤ 2 * p + 3 by omega))).comp
      (contDiff_id.sub contDiff_const)
  have hu_T_per : Function.Periodic u_T L := periodic_linearAdvectionSol hu₀_per T
  have huh_T_mem : uh_T ∈ periodicDGSpace a b N p := by
    have : uh_T = (dgModalEquiv hab hN p (cm T) : ℝ → ℝ) :=
      funext fun x ↦ hu_h_eq T ⟨hT, le_rfl⟩ x
    exact this ▸ (dgModalEquiv hab hN p (cm T)).2
  obtain ⟨Mu, _, hMu⟩ := bdd_of_continuous_periodic hab hu_T_cd.continuous hu_T_per
  obtain ⟨hm_uh, Muh, hMuh⟩ := measurable_and_bdd_periodicDGSpace hab hN huh_T_mem
  have hint_ker : ∀ {w : ℝ → ℝ}, AEStronglyMeasurable w volume →
      (∃ M : ℝ, ∀ y : ℝ, |w y| ≤ M) → ∀ x : ℝ,
      Integrable fun y : ℝ ↦ scaledSIACKernel (2 * p) (p + 1) h (x - y) * w y := by
    intro w hw_m ⟨M, hMw⟩ x
    have h1 := ((integrable_scaledSIACKernel (2 * p) p hh.ne').abs.comp_sub_right x).mul_const M
    have hev : (fun y : ℝ ↦ |scaledSIACKernel (2 * p) (p + 1) h (y - x)| * M) =
        fun y ↦ |scaledSIACKernel (2 * p) (p + 1) h (x - y)| * M := funext fun y ↦ by
      rw [show x - y = -(y - x) by ring, scaledSIACKernel_neg (2 * p) (Nat.succ_pos p)]
    rw [hev] at h1
    refine h1.mono' ((((measurable_siacKernel (2 * p) (p + 1)).comp
      ((measurable_const.sub measurable_id).div_const h)).const_mul
        (1 / |h|)).aestronglyMeasurable.mul hw_m) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMw y) (abs_nonneg _)
  have hdecomp : ∀ x : ℝ, u_T x - postProcess (2 * p) (p + 1) h uh_T x =
      (u_T x - postProcess (2 * p) (p + 1) h u_T x) +
        postProcess (2 * p) (p + 1) h e_T x := fun x ↦ by
    have hsub : postProcess (2 * p) (p + 1) h e_T x =
        postProcess (2 * p) (p + 1) h u_T x - postProcess (2 * p) (p + 1) h uh_T x := by
      rw [postProcess_apply, postProcess_apply, postProcess_apply,
        ← integral_sub (hint_ker hu_T_cd.continuous.measurable.aestronglyMeasurable ⟨Mu, hMu⟩ x)
          (hint_ker hm_uh ⟨Muh, hMuh⟩ x)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [e_T]; ring)
    linarith
  let A : ℝ → ℝ := fun x ↦ u_T x - postProcess (2 * p) (p + 1) h u_T x
  let B : ℝ → ℝ := postProcess (2 * p) (p + 1) h e_T
  have hA_cont : Continuous A := hu_T_cd.continuous.sub
    (continuous_postProcess_of_bdd (2 * p) p hh
      hu_T_cd.continuous.measurable.aestronglyMeasurable hMu)
  have hB_cont : Continuous B := continuous_postProcess_of_bdd (2 * p) p hh
    (hu_T_cd.continuous.measurable.aestronglyMeasurable.sub hm_uh)
    (fun y ↦ (abs_sub _ _).trans (add_le_add (hMu y) (hMuh y)))
  have hpointwise : ∀ x : ℝ, (u_T x - postProcess (2 * p) (p + 1) h uh_T x) ^ 2 ≤
      2 * (A x) ^ 2 + 2 * (B x) ^ 2 := fun x ↦ by
    rw [hdecomp x]; linarith [sq_nonneg (A x - B x)]
  have hlhs_c : Continuous fun x ↦ (u_T x - postProcess (2 * p) (p + 1) h uh_T x) ^ 2 :=
    (hu_T_cd.continuous.sub (continuous_postProcess_of_bdd (2 * p) p hh hm_uh hMuh)).pow 2
  have hsplit_int : ∫ x in a..b, (u_T x - postProcess (2 * p) (p + 1) h uh_T x) ^ 2 ≤
      2 * (∫ x in a..b, (A x) ^ 2) + 2 * ∫ x in a..b, (B x) ^ 2 := by
    have hiA : IntervalIntegrable (fun x ↦ 2 * (A x) ^ 2) volume a b :=
      ((hA_cont.pow 2).intervalIntegrable (μ := volume) a b).const_mul 2
    have hiB : IntervalIntegrable (fun x ↦ 2 * (B x) ^ 2) volume a b :=
      ((hB_cont.pow 2).intervalIntegrable (μ := volume) a b).const_mul 2
    have hm := intervalIntegral.integral_mono_on hab.le
      (hlhs_c.intervalIntegrable (μ := volume) a b)
      (hiA.add hiB) fun x _ ↦ hpointwise x
    rwa [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hm
  -- Smooth Taylor remainder bound on ∫ A^2
  let E₂ : ℝ := ∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2
  let E_u : ℝ := E₂ + c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2
  have hE₂_nn : 0 ≤ E₂ := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hE₂_le : E₂ ≤ E_u := le_add_of_nonneg_right (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _))
  let M_u : ℝ := Real.sqrt L * Real.sqrt E₂
  have hMu_bound : ∀ y : ℝ, |iteratedDeriv (2 * p + 1) u_T y| ≤ M_u := fun y ↦ by
    let g : ℝ → ℝ := iteratedDeriv (2 * p + 1) u₀
    have hg_per : Function.Periodic g L := periodic_iteratedDeriv (2 * p + 1) hu₀_per
    have hg_c1 : ContDiff ℝ 1 g :=
      contDiff_iteratedDeriv_nat 1 (2 * p + 1)
        (hu₀.of_le (by exact_mod_cast (show 1 + (2 * p + 1) ≤ 2 * p + 3 by omega)))
    have hg_mean : ∫ x in a..b, g x = 0 := by
      let G₀ : ℝ → ℝ := iteratedDeriv (2 * p) u₀
      have hG₀_per : Function.Periodic G₀ L := periodic_iteratedDeriv (2 * p) hu₀_per
      have hG₀_c1 : ContDiff ℝ 1 G₀ :=
        contDiff_iteratedDeriv_nat 1 (2 * p)
          (hu₀.of_le (by exact_mod_cast (show 1 + 2 * p ≤ 2 * p + 3 by omega)))
      have hg_eq : g = deriv G₀ := iteratedDeriv_succ (n := 2 * p) (f := u₀)
      rw [hg_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hG₀_c1.differentiable (by norm_num) x).hasDerivAt)
        (hg_eq ▸ hg_c1.continuous.intervalIntegrable a b)]
      have hb_eq : G₀ b = G₀ a := by simpa [show a + L = b by dsimp [L]; ring] using hG₀_per a
      rw [hb_eq, sub_self]
    have hdg_eq : deriv g = iteratedDeriv (2 * p + 2) u₀ :=
      (iteratedDeriv_succ (n := 2 * p + 1) (f := u₀)).symm
    have hut_it : iteratedDeriv (2 * p + 1) u_T y = g (y - c * T) := by
      have : u_T = fun z ↦ u₀ (z + -(c * T)) := funext fun z ↦ by
        dsimp only [u_T]; rw [linearAdvectionSol_apply, sub_eq_add_neg]
      rw [this, iteratedDeriv_comp_add_right_eq, ← sub_eq_add_neg]
    rw [hut_it]
    simpa [M_u, E₂, hdg_eq] using abs_le_sqrt_periodic_deriv_sq hab hg_per hg_c1 hg_mean (y - c * T)
  have hA_sq_le : ∫ x in a..b, (A x) ^ 2 ≤
      L ^ 2 * (dgPostProcessSmoothConst p) ^ 2 * h ^ (2 * (2 * p + 1)) * E_u := by
    have hA_per : Function.Periodic (fun x ↦ (A x) ^ 2) L := fun x ↦ by
      dsimp only [A]; rw [hu_T_per x, periodic_postProcess (2 * p) (p + 1) h hu_T_per x]
    have hsh : ∫ x in a..b, (A x) ^ 2 = ∫ x in (0 : ℝ)..L, (A x) ^ 2 := by
      simpa [show a + L = b by dsimp [L]; ring] using hA_per.intervalIntegral_add_eq a 0
    rw [hsh]
    have htay := intervalIntegral_sub_postProcess_sq_le_of_contDiff (2 * p) p hh hu_T_cd hL.le
      hMu_bound
    refine htay.trans ?_
    have h_eq : L * ((M_u * siacKernelMoment p) / ((2 * p + 1).factorial : ℝ) *
          h ^ (2 * p + 1)) ^ 2 =
        L ^ 2 * (dgPostProcessSmoothConst p) ^ 2 * h ^ (2 * (2 * p + 1)) * E₂ := by
      dsimp only [M_u, dgPostProcessSmoothConst]
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hE₂_nn,
        ← pow_mul, mul_comm (2 * p + 1) 2]
      ring
    rw [siacKernelMoment_def] at h_eq
    rw [h_eq]
    exact mul_le_mul_of_nonneg_left hE₂_le (by positivity)
  have hB_sq_le := linearAdvection_postProcessed_dg_error_sq_le c hab hN p hu₀_per hu₀ hsol
  calc ∫ x in a..b, (u_T x - postProcess (2 * p) (p + 1) h uh_T x) ^ 2
      ≤ 2 * (∫ x in a..b, (A x) ^ 2) + 2 * ∫ x in a..b, (B x) ^ 2 := hsplit_int
    _ ≤ 2 * (L ^ 2 * (dgPostProcessSmoothConst p) ^ 2 * h ^ (2 * (2 * p + 1)) * E_u) +
        2 * ((dgPostProcessDualConst p * (L + |c| * T)) ^ 2 *
          h ^ (2 * (2 * p + 1)) * E_u) :=
        add_le_add (mul_le_mul_of_nonneg_left hA_sq_le zero_le_two)
          (mul_le_mul_of_nonneg_left hB_sq_le zero_le_two)
    _ = dgPostProcessErrorConst p L c T * h ^ (2 * (2 * p + 1)) * E_u := by
        rw [dgPostProcessErrorConst_def]; ring

/-- **Cockburn–Luskin–Shu–Süli $O(h^{2p+1})$ SIAC post-processing superconvergence**:
for any $(b - a)$-periodic initial profile $u_0 \in C^{2p+3}(\mathbb{R})$ and semi-discrete DG
solution $u_h$ of $u_t + (c u)_x = 0$ on a uniform grid of $N > 0$ cells (`h = meshWidth a b N`),
$\|u(\cdot, T) - K_h^{(2p+1, p+1)} * u_h(\cdot, T)\|_{L^2([a, b])} \le C\, h^{2p+1}$. -/
theorem linearAdvection_postProcessed_l2_error_le (c : ℝ) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (p : ℕ) {T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_per : Function.Periodic u₀ (b - a)) (hu₀ : ContDiff ℝ ((2 * p + 3 : ℕ)) u₀)
    {u_h : ℝ → ℝ → ℝ} (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    Real.sqrt (∫ x in a..b, (linearAdvectionSol c u₀ x T -
        postProcess (2 * p) (p + 1) (meshWidth a b N) (fun y ↦ u_h y T) x) ^ 2) ≤
      Real.sqrt (dgPostProcessErrorConst p (b - a) c T) *
        Real.sqrt ((∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
          c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2) *
        (meshWidth a b N) ^ (2 * p + 1) := by
  have hsq := linearAdvection_postProcessed_l2_sq_error_le c hab hN p hu₀_per hu₀ hsol
  have hh_nn : 0 ≤ (meshWidth a b N) ^ (2 * p + 1) := pow_nonneg (meshWidth_pos hab hN).le _
  have hE_nn : 0 ≤ (∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
      c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2 := add_nonneg
    (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _))
  have hC_nn := dgPostProcessErrorConst_nonneg p (b - a) c T
  let R : ℝ := Real.sqrt (dgPostProcessErrorConst p (b - a) c T) *
    Real.sqrt ((∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
      c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2) *
    (meshWidth a b N) ^ (2 * p + 1)
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  change Real.sqrt _ ≤ R
  rw [← Real.sqrt_sq hR_nn]
  refine Real.sqrt_le_sqrt (hsq.trans_eq ?_)
  dsimp only [R]
  rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn, Real.sq_sqrt hE_nn, ← pow_mul,
    mul_comm (2 * p + 1) 2]
  ring

/-- Unit-interval sinusoidal linear advection SIAC superconvergence: for $u_t + u_x = 0$ on
$[0, 1] \times [0, T]$ ($T \ge 0$) with initial profile $u(x, 0) = \sin(2\pi x)$
($\int_0^1 \sin^2(2\pi x)\,dx = 1/2$), there exists a unique semi-discrete DG solution $u_h$ on
$[0, T]$, and its SIAC post-processed solution satisfies the $O(h^{2p+1})$ $L^2([0, 1])$ error
bound. -/
theorem sinAdvection_postProcessed_l2_error_le {N : ℕ} (hN : 0 < N) (p : ℕ) {T : ℝ}
    (hT : 0 ≤ T) :
    IsConservationLawSolution id 0 1 T (linearAdvectionSol 1 sinAdvectionInit) ∧
    (∫ x in (0 : ℝ)..1, (sinAdvectionInit x) ^ 2) = 1 / 2 ∧
    ∃ u_h : ℝ → ℝ → ℝ,
      IsSemiDiscreteLinearDGSolution 1 0 1 zero_lt_one N hN p T sinAdvectionInit u_h ∧
      Real.sqrt (∫ x in (0 : ℝ)..1, (linearAdvectionSol 1 sinAdvectionInit x T -
          postProcess (2 * p) (p + 1) (meshWidth 0 1 N) (fun y ↦ u_h y T) x) ^ 2) ≤
        Real.sqrt (dgPostProcessErrorConst p 1 1 T) *
          Real.sqrt ((∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * p + 2) sinAdvectionInit x) ^ 2) +
            T ^ 2 * ∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * p + 3) sinAdvectionInit x) ^ 2) *
          (meshWidth 0 1 N) ^ (2 * p + 1) := by
  refine ⟨(isConservationLawSolution_sinAdvection hT).1, integral_sinAdvectionInit_sq, ?_⟩
  obtain ⟨u_h, hsol⟩ :=
    exists_isSemiDiscreteLinearDGSolution 1 zero_lt_one hN p hT sinAdvectionInit
  have hcd : ContDiff ℝ ((2 * p + 3 : ℕ)) sinAdvectionInit :=
    contDiff_sinAdvectionInit.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * p + 3 : ℕ) : ℕ∞) ≤ ⊤))
  refine ⟨u_h, hsol, ?_⟩
  simpa using linearAdvection_postProcessed_l2_error_le 1 zero_lt_one hN p
    periodic_sinAdvectionInit hcd hsol

end Papers.arxiv_2312_09592
