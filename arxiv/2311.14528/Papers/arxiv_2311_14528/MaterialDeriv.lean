module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.CharPushforward

import Papers.arxiv_2311_14528.SmoothTruncKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Characteristic Convolution Representation and Material Derivative (`\eqref{e:ewgen}`)

This module establishes three core analytic results for the global Lagrangian solutions of
`arXiv:2311.14528v1` (`JEDP20.tex`):

* `wStar_eq_integral_nonlocalKernel_charLine`: global characteristic representation
  `w t x = ∫ y, nonlocalKernel ε η (x - charLine V w t y 0) * u₀ y` for all `t ≥ 0` and `x : ℝ`,
  proved via `smoothTruncKernel` approximation and `integral_mul_eq_integral_comp_charLine`.
* `IsRegularKernel.deriv_nonneg_of_neg`, `IsRegularKernel.monotoneOn_deriv_of_convex`,
  `IsRegularKernel.deriv_le_bound_of_neg`, `IsRegularKernel.integrableOn_deriv_Iio`: pointwise
  sign, monotonicity, boundedness, and `L¹((-∞, 0))` integrability of `deriv η` under
  `\eqref{e:eta}`, `\eqref{eqn:convex}`, and `\eqref{e:hpkernel}`.
* `hasDerivAt_w_comp_charLine`: rigorous material derivative identity `\eqref{e:ewgen}` along
  characteristics `t ↦ w t (charLine V w t x₀ t₀)` at any `t₀ > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

section Helpers

/-- Joint continuity of `uncurry w` from a global space-time Lipschitz bound. -/
theorem continuous_uncurry_of_joint_lip {w : ℝ → ℝ → ℝ} {L_w M_V : ℝ}
    (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|)) :
    Continuous (uncurry w) := by
  refine Metric.continuous_iff.mpr fun (t₀, x₀) δ hδ ↦ ?_
  let C : ℝ := L_w * (1 + M_V) + 1
  have hC : 0 < C := by positivity
  refine ⟨δ / C, div_pos hδ hC, fun (t, x) hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  rw [Real.dist_eq]
  calc |w t x - w t₀ x₀| ≤ L_w * (|x - x₀| + M_V * |t - t₀|) := hw_lip t t₀ x x₀
    _ ≤ L_w * (max |t - t₀| |x - x₀| + M_V * max |t - t₀| |x - x₀|) := by
        gcongr <;> [exact le_max_right _ _; exact le_max_left _ _]
    _ = L_w * (1 + M_V) * max |t - t₀| |x - x₀| := by ring
    _ ≤ C * max |t - t₀| |x - x₀| :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (le_max_of_le_left (abs_nonneg _))
    _ < C * (δ / C) := mul_lt_mul_of_pos_left (max_lt hdist.1 hdist.2) hC
    _ = δ := mul_div_cancel₀ δ hC.ne'

private lemma charLine_lipschitzWith_of_lip {V : ℝ → ℝ} {K_V : NNReal}
    (hV_lip : LipschitzWith K_V V) {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w : ℝ} (hLw : 0 ≤ L_w)
    (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂|) (t : ℝ) :
    LipschitzWith ⟨Real.exp (((K_V : ℝ) * L_w) * |t - 0|), (Real.exp_pos _).le⟩
      (fun y ↦ charLine V w t y 0) := by
  have hbds := charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_lip t 0
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total y₁ y₂ with h12 | h21
  · rw [abs_sub_comm (charLine V w t y₁ 0),
      abs_of_nonneg (sub_nonneg.mpr (hbds.1.monotone h12)), abs_sub_comm y₁,
      abs_of_nonneg (sub_nonneg.mpr h12)]
    exact (hbds.2 y₁ y₂ h12).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (hbds.1.monotone h21)),
      abs_of_nonneg (sub_nonneg.mpr h21)]
    exact (hbds.2 y₂ y₁ h21).2

private lemma deriv_ge_of_expanding {g : ℝ → ℝ} {c : ℝ}
    (hexp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁)
    {y : ℝ} (hd : DifferentiableAt ℝ g y) :
    c ≤ deriv g y := by
  have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (y + h) - g y)) (𝓝[>] 0) (𝓝 (deriv g y)) := by
    simpa [smul_eq_mul] using
      hd.hasDerivAt.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun (h : ℝ) (hh : 0 < h) ↦ ?_)
  have h1 := hexp y (y + h) (by linarith)
  rw [add_sub_cancel_left] at h1
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hh).mpr h1

private lemma ae_zero_compl_of_strictMono {g : ℝ → ℝ} (hg : StrictMono g) (x : ℝ) :
    ∀ᵐ y : ℝ ∂volume, g y ≠ x := by
  have hsub : ({y : ℝ | g y = x} : Set ℝ).Subsingleton := fun _ hy₁ _ hy₂ ↦
    hg.injective (hy₁.trans hy₂.symm)
  simp only [ae_iff, not_not]
  exact hsub.measure_zero volume

private lemma w_bounds_of_nonlocalConv {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ut : ℝ → ℝ}
    (hut_meas : AEStronglyMeasurable ut volume)
    (hut_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ ut y ∧ ut y ≤ 1) (x : ℝ) :
    0 ≤ nonlocalConv ε η ut x ∧ nonlocalConv ε η ut x ≤ 1 := by
  have hk_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - y)) volume := by
    simpa [sub_eq_add_neg] using (hη.integrable_nonlocalKernel hε).comp_sub_left x
  have hk_one : ∫ y : ℝ, nonlocalKernel ε η (x - y) = 1 := by
    simpa [sub_eq_add_neg] using
      (MeasureTheory.integral_sub_left_eq_self (nonlocalKernel ε η) volume x).trans
        (hη.integral_nonlocalKernel hε)
  have hprod_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - y) * ut y) volume := by
    refine hk_int.mono (hk_int.aestronglyMeasurable.mul hut_meas) ?_
    filter_upwards [hut_bd] with y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hy.2
  rw [nonlocalConv_apply]
  refine ⟨integral_nonneg_of_ae (hut_bd.mono fun y hy ↦
      mul_nonneg (hη.nonlocalKernel_nonneg hε (x - y)) hy.1), ?_⟩
  rw [← hk_one]
  exact integral_mono_ae hprod_int hk_int (hut_bd.mono fun y hy ↦
    mul_le_of_le_one_right (hη.nonlocalKernel_nonneg hε (x - y)) hy.2)

end Helpers

section CharConvolutionRep

/-- **Characteristic convolution representation**: any global Lagrangian solution `(u, w)`
satisfying the pushforward mass identity along `charLine V w` and `w t = nonlocalConv ε η (u t)`
recovers `w t x = ∫ y, nonlocalKernel ε η (x - charLine V w t y 0) * u₀ y` for all `t ≥ 0`. -/
theorem wStar_eq_integral_nonlocalKernel_charLine {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {u w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w : ℝ} (hLw : 0 ≤ L_w)
    (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂|)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    w t x = ∫ y : ℝ, nonlocalKernel ε η (x - charLine V w t y 0) * u₀ y := by
  obtain ⟨hut_meas, hut_bd, hut_conv, hut_id⟩ := hu_props t ht
  let g : ℝ → ℝ := fun y ↦ charLine V w t y 0
  have hbds := charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_lip t 0
  have hg_strict : StrictMono g := hbds.1
  have hg_mono : Monotone g := hg_strict.monotone
  let c : ℝ := Real.exp (-((K_V : ℝ) * L_w) * |t - 0|)
  have hc : 0 < c := Real.exp_pos _
  have hg_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁ :=
    fun y₁ y₂ hy ↦ (hbds.2 y₁ y₂ hy).1
  have hg_lip := charLine_lipschitzWith_of_lip hV_lip hw_cont hLw hw_lip t
  let R (k : ℕ) : ℝ := (k : ℝ) + 1
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k ↦ by dsimp [R]; positivity
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  let κ (k : ℕ) : ℝ → ℝ := smoothTruncKernel ε η (R k) (δ k)
  let ψ (k : ℕ) (z : ℝ) : ℝ := κ k (x - z)
  have hψ_cont : ∀ k : ℕ, Continuous (ψ k) := fun k ↦
    (smoothTruncKernel_contDiff hε hη (R k) (hδ_pos k)).continuous.comp
      (continuous_const.sub continuous_id)
  have hψ_supp : ∀ k : ℕ, HasCompactSupport (ψ k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := x - δ k) (b := x + (R k + δ k))) fun z hz ↦ by
        by_contra hnot
        exact hz (smoothTruncKernel_eq_zero_of_notMem (hδ_pos k) ε η
          fun hm ↦ hnot ⟨by linarith [hm.2], by linarith [hm.1]⟩)
  have hpush : ∀ k : ℕ, ∫ z : ℝ, u t z * κ k (x - z) = ∫ y : ℝ, u₀ y * κ k (x - g y) :=
    fun k ↦ integral_mul_eq_integral_comp_charLine hV_lip hw_cont hLw hw_lip hu₀_meas hu₀_bd
      hut_meas hut_bd hut_id (hψ_cont k) (hψ_supp k)
  let errL1 (k : ℕ) : ℝ := ∫ z : ℝ, |κ k z - kernelMeasRep ε η z|
  obtain ⟨hkm_int, _, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  have herr_int : ∀ k : ℕ, Integrable (fun z : ℝ ↦ |κ k z - kernelMeasRep ε η z|) volume :=
    fun k ↦ ((smoothTruncKernel_contDiff hε hη (R k)
      (hδ_pos k)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_smoothTruncKernel ε η (R k) (hδ_pos k)) |>.sub hkm_int).abs
  have herr_tendsto : Tendsto errL1 atTop (𝓝 0) := by
    have hδ_lim : Tendsto (fun k : ℕ ↦ (2 * kernelBound η / ε) * δ k) atTop (𝓝 0) := by
      have h1 : Tendsto δ atTop (𝓝 0) := by
        simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (↑n + 1)) atTop (𝓝 0))
      simpa only [mul_zero] using tendsto_const_nhds.mul h1
    have hsum_lim : Tendsto (fun k : ℕ ↦ (2 * kernelBound η / ε) * δ k +
        ∫ z : ℝ, |kernelTrunc ε η (R k) z - kernelMeasRep ε η z|) atTop (𝓝 0) := by
      simpa only [add_zero] using
        hδ_lim.add (tendsto_integral_abs_kernelTrunc_sub_kernelMeasRep hε hη)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
    have hκ_int : Integrable (κ k) volume :=
      (smoothTruncKernel_contDiff hε hη (R k) (hδ_pos k)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_smoothTruncKernel ε η (R k) (hδ_pos k))
    have ht_int := integrable_kernelTrunc hε hη (R k)
    have h1 : Integrable (fun z : ℝ ↦ |κ k z - kernelTrunc ε η (R k) z|) volume :=
      (hκ_int.sub ht_int).abs
    have h2 : Integrable (fun z : ℝ ↦ |kernelTrunc ε η (R k) z - kernelMeasRep ε η z|) volume :=
      (ht_int.sub hkm_int).abs
    have hmono : errL1 k ≤ ∫ z : ℝ, (|κ k z - kernelTrunc ε η (R k) z| +
        |kernelTrunc ε η (R k) z - kernelMeasRep ε η z|) :=
      integral_mono (herr_int k) (h1.add h2) fun z ↦ abs_sub_le _ _ _
    rw [integral_add h1 h2] at hmono
    exact hmono.trans (add_le_add
      (integral_abs_smoothTruncKernel_sub_kernelTrunc_le hε hη (hR_pos k) (hδ_pos k)) le_rfl)
  have hLHS_lim : Tendsto (fun k : ℕ ↦ ∫ z : ℝ, u t z * κ k (x - z)) atTop (𝓝 (w t x)) := by
    have hw_rep : w t x = ∫ z : ℝ, u t z * kernelMeasRep ε η (x - z) := by
      rw [← hut_conv x, nonlocalConv_apply]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ z : ℝ ∂volume, x - z ≠ 0 := by
        have hsing : ({z : ℝ | ¬ x - z ≠ 0} : Set ℝ) = {x} := by
          ext z; simp [sub_eq_zero, eq_comm]
        rw [ae_iff, hsing, measure_singleton]
      filter_upwards [hne] with z hz
      rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hz, mul_comm]
    have hkm_shift : Integrable (fun z : ℝ ↦ kernelMeasRep ε η (x - z)) volume := by
      simpa [sub_eq_add_neg] using hkm_int.comp_sub_left x
    have hut_km_int : Integrable (fun z : ℝ ↦ u t z * kernelMeasRep ε η (x - z)) volume :=
      hkm_shift.mono (hut_meas.mul hkm_shift.aestronglyMeasurable) (hut_bd.mono fun z hz ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hz.2)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds herr_tendsto (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    have hκ_int : Integrable (fun z : ℝ ↦ u t z * κ k (x - z)) volume :=
      ((hψ_cont k).integrable_of_hasCompactSupport (hψ_supp k)).mono
        (hut_meas.mul (hψ_cont k).aestronglyMeasurable) (hut_bd.mono fun z hz ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hz.2)
    have herr_shift : Integrable (fun z : ℝ ↦ |κ k (x - z) - kernelMeasRep ε η (x - z)|) volume :=
      by simpa [sub_eq_add_neg] using (herr_int k).comp_sub_left x
    rw [Real.norm_eq_abs, hw_rep, ← integral_sub hκ_int hut_km_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z : ℝ, ‖u t z * κ k (x - z) - u t z * kernelMeasRep ε η (x - z)‖
        ≤ ∫ z : ℝ, |κ k (x - z) - kernelMeasRep ε η (x - z)| := by
          refine integral_mono_ae (hκ_int.sub hut_km_int).norm herr_shift ?_
          filter_upwards [hut_bd] with z hz
          rw [Real.norm_eq_abs, show u t z * κ k (x - z) - u t z * kernelMeasRep ε η (x - z) =
              u t z * (κ k (x - z) - kernelMeasRep ε η (x - z)) by ring,
            abs_mul, abs_of_nonneg hz.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hz.2
      _ = errL1 k := by
          simpa [errL1, sub_eq_add_neg] using MeasureTheory.integral_sub_left_eq_self
            (fun z ↦ |κ k z - kernelMeasRep ε η z|) volume x
  have hRHS_lim : Tendsto (fun k : ℕ ↦ ∫ y : ℝ, u₀ y * κ k (x - g y)) atTop
      (𝓝 (∫ y : ℝ, nonlocalKernel ε η (x - g y) * u₀ y)) := by
    have hcomp_one := hη.integral_nonlocalKernel_comp_bounds_of_expanding hε hc hg_lip hg_exp
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) volume)
      (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩) x
    have hcomp_u0 := hη.integral_nonlocalKernel_comp_bounds_of_expanding hε hc hg_lip hg_exp
      hu₀_meas hu₀_bd x
    have hkm_comp_int : Integrable (fun y : ℝ ↦ kernelMeasRep ε η (x - g y)) volume := by
      refine hcomp_one.1.congr ?_
      filter_upwards [ae_zero_compl_of_strictMono hg_strict x] with y hy
      rw [mul_one, hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy))]
    have hRHS_ae : (fun y : ℝ ↦ nonlocalKernel ε η (x - g y) * u₀ y) =ᵐ[volume]
        (fun y : ℝ ↦ u₀ y * kernelMeasRep ε η (x - g y)) := by
      filter_upwards [ae_zero_compl_of_strictMono hg_strict x] with y hy
      rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy)), mul_comm]
    have hu0_km_int : Integrable (fun y : ℝ ↦ u₀ y * kernelMeasRep ε η (x - g y)) volume :=
      hcomp_u0.1.congr hRHS_ae
    have hpull_err : ∀ k : ℕ,
        Integrable (fun y : ℝ ↦ |κ k (x - g y) - kernelMeasRep ε η (x - g y)|) volume ∧
        ∫ y : ℝ, |κ k (x - g y) - kernelMeasRep ε η (x - g y)| ≤ (1 / c) * errL1 k := by
      intro k
      let f : ℝ → ℝ := fun z ↦ |κ k (x - z) - kernelMeasRep ε η (x - z)|
      have hf_meas : Measurable f := continuous_abs.measurable.comp
        ((hψ_cont k).measurable.sub ((hη.measurable_kernelMeasRep ε).comp
          (measurable_const.sub measurable_id)))
      have hf_int : Integrable f volume := by
        simpa [f, sub_eq_add_neg] using (herr_int k).comp_sub_left x
      have hf_nn : ∀ z : ℝ, 0 ≤ f z := fun _ ↦ abs_nonneg _
      have hf_eq : ∫ z : ℝ, f z = errL1 k := by
        simpa [f, errL1, sub_eq_add_neg] using MeasureTheory.integral_sub_left_eq_self
          (fun z ↦ |κ k z - kernelMeasRep ε η z|) volume x
      have hcov : (⋃ n : ℕ, Ioc (-(n : ℝ)) (n : ℝ)) = univ := by
        ext y; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt |y|
        exact ⟨n, by linarith [neg_le_abs y], (le_abs_self y).trans hn.le⟩
      have hmono_s : Monotone (fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ)) := fun i j hij ↦
        Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)
      have hlint : ∫⁻ y : ℝ, ‖f (g y)‖ₑ ≤ ENNReal.ofReal ((1 / c) * errL1 k) := by
        rw [← setLIntegral_univ, ← hcov, setLIntegral_iUnion_of_directed _ hmono_s.directed_le]
        refine iSup_le fun n ↦ ?_
        have hn_le : -(n : ℝ) ≤ n := neg_le_self (Nat.cast_nonneg n)
        have hg_ac : AbsolutelyContinuousOnInterval g (-(n : ℝ)) n :=
          (hg_lip.lipschitzOnWith (s := uIcc (-(n : ℝ)) n)).absolutelyContinuousOnInterval
        have hsub := hg_ac.integral_deriv_smul_comp_of_monotoneOn hn_le (hg_mono.monotoneOn _)
          hf_int.intervalIntegrable
        have hrhs_le : ∫ z in (g (-(n : ℝ)))..(g n), f z ≤ errL1 k := by
          rw [intervalIntegral.integral_of_le (hg_mono hn_le), ← hf_eq]
          exact setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
        have hfg_deriv : IntervalIntegrable (fun y ↦ deriv g y * f (g y)) volume (-(n : ℝ)) n := by
          simpa [smul_eq_mul] using hg_ac.intervalIntegrable_deriv_smul_comp_of_monotoneOn
            hn_le (hg_mono.monotoneOn _) hf_int.intervalIntegrable
        have hfg_int : IntervalIntegrable (fun y ↦ f (g y)) volume (-(n : ℝ)) n := by
          refine (hfg_deriv.const_mul c⁻¹).mono_fun'
            (hf_meas.comp hg_lip.continuous.measurable).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_of_ae hg_lip.ae_differentiableAt_real] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn (g y))]
          calc f (g y) = c⁻¹ * (c * f (g y)) := by field_simp
            _ ≤ c⁻¹ * (deriv g y * f (g y)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (deriv_ge_of_expanding hg_exp hy) (hf_nn (g y)))
                (inv_nonneg.mpr hc.le)
        have hmul_le : c * ∫ y in (-(n : ℝ))..n, f (g y) ≤
            ∫ y in (-(n : ℝ))..n, deriv g y * f (g y) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_ae hn_le (hfg_int.const_mul c) hfg_deriv ?_
          filter_upwards [hg_lip.ae_differentiableAt_real] with y hy
          exact mul_le_mul_of_nonneg_right (deriv_ge_of_expanding hg_exp hy) (hf_nn (g y))
        have hfin_int : ∫ y in (-(n : ℝ))..n, f (g y) ≤ (1 / c) * errL1 k := by
          have h1 : c * ∫ y in (-(n : ℝ))..n, f (g y) ≤ errL1 k := by
            simpa [smul_eq_mul] using hmul_le.trans (hsub ▸ hrhs_le)
          rw [one_div_mul_eq_div, le_div_iff₀ hc]; linarith
        have hint_on : IntegrableOn (fun y ↦ f (g y)) (Ioc (-(n : ℝ)) n) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hn_le).mp hfg_int
        have hset : ∫⁻ y in Ioc (-(n : ℝ)) n, ‖f (g y)‖ₑ =
            ENNReal.ofReal (∫ y in (-(n : ℝ))..n, f (g y)) := by
          rw [intervalIntegral.integral_of_le hn_le,
            ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall fun _ ↦ hf_nn _)]
          refine setLIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn (g y))]
        rw [hset]
        exact ENNReal.ofReal_le_ofReal hfin_int
      have hfg_int_all : Integrable (fun y : ℝ ↦ f (g y)) volume :=
        ⟨(hf_meas.comp hg_lip.continuous.measurable).aestronglyMeasurable,
          lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
      refine ⟨hfg_int_all, ?_⟩
      have herr_nn : 0 ≤ (1 / c) * errL1 k :=
        mul_nonneg (one_div_nonneg.mpr hc.le) (integral_nonneg fun _ ↦ abs_nonneg _)
      rw [← ENNReal.ofReal_le_ofReal_iff herr_nn,
        ofReal_integral_eq_lintegral_ofReal hfg_int_all (Eventually.of_forall fun _ ↦ hf_nn _)]
      refine (le_of_eq (lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_))).trans hlint
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn (g y))]
    have hbound_lim : Tendsto (fun k : ℕ ↦ (1 / c) * errL1 k) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul herr_tendsto
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hbound_lim (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    obtain ⟨habs_int, habs_le⟩ := hpull_err k
    have hdiff_int : Integrable (fun y : ℝ ↦ κ k (x - g y) - kernelMeasRep ε η (x - g y))
        volume := by
      have hm : Measurable (fun y : ℝ ↦ κ k (x - g y) - kernelMeasRep ε η (x - g y)) :=
        ((hψ_cont k).measurable.comp hg_lip.continuous.measurable).sub
          ((hη.measurable_kernelMeasRep ε).comp (measurable_const.sub hg_lip.continuous.measurable))
      exact habs_int.mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
    have hu0_κ_int : Integrable (fun y : ℝ ↦ u₀ y * κ k (x - g y)) volume := by
      have hκ_comp_int : Integrable (fun y : ℝ ↦ κ k (x - g y)) volume := by
        have heq : (fun y : ℝ ↦ κ k (x - g y)) =
            fun y ↦ (κ k (x - g y) - kernelMeasRep ε η (x - g y)) +
              kernelMeasRep ε η (x - g y) := by ext y; ring
        exact heq ▸ hdiff_int.add hkm_comp_int
      exact hκ_comp_int.mono
        (hu₀_meas.mul ((hψ_cont k).comp hg_lip.continuous).aestronglyMeasurable)
        (hu₀_bd.mono fun y hy ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hy.2)
    rw [Real.norm_eq_abs, integral_congr_ae hRHS_ae, ← integral_sub hu0_κ_int hu0_km_int,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hu0_κ_int.sub hu0_km_int).norm habs_int ?_).trans habs_le
    filter_upwards [hu₀_bd] with y hy
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs,
      show u₀ y * κ k (x - g y) - u₀ y * kernelMeasRep ε η (x - g y) =
        u₀ y * (κ k (x - g y) - kernelMeasRep ε η (x - g y)) by ring,
      abs_mul, abs_of_nonneg hy.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hy.2
  exact tendsto_nhds_unique hLHS_lim (by simpa only [hpush] using hRHS_lim)

end CharConvolutionRep

section RegularKernelBounds

private lemma IsRegularKernel.differentiableAt_of_neg {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) {z : ℝ} (hz : z < 0) : DifferentiableAt ℝ η z :=
  ((hη_reg.contDiffOn.differentiableOn (by simp)) z hz).differentiableAt
    (isOpen_Iio.mem_nhds hz)

private lemma IsRegularKernel.contDiffOn_deriv_Iio {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) : ContDiffOn ℝ 1 (deriv η) (Iio 0) :=
  hη_reg.contDiffOn.deriv_of_isOpen isOpen_Iio le_rfl

private lemma IsRegularKernel.continuousOn_deriv_Iio {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) : ContinuousOn (deriv η) (Iio 0) :=
  hη_reg.contDiffOn_deriv_Iio.continuousOn

private lemma IsRegularKernel.differentiableAt_deriv_of_neg {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) {z : ℝ} (hz : z < 0) : DifferentiableAt ℝ (deriv η) z :=
  ((hη_reg.contDiffOn_deriv_Iio.differentiableOn (by simp)) z hz).differentiableAt
    (isOpen_Iio.mem_nhds hz)

/-- For an admissible regular kernel `η`, `0 ≤ deriv η z` for all `z < 0`. -/
theorem IsRegularKernel.deriv_nonneg_of_neg {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) (hη : IsAdmissibleKernel η) {z : ℝ} (hz : z < 0) :
    0 ≤ deriv η z := by
  have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ * (η (z + h) - η z)) (𝓝[>] 0) (𝓝 (deriv η z)) := by
    simpa [smul_eq_mul] using (hη_reg.differentiableAt_of_neg hz).hasDerivAt.tendsto_slope_zero
      |>.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hz)] with h hh
  have hmono := hη.monotoneOn hz (mem_Iio.mpr (show z + h < 0 by linarith [hh.2]))
    (by linarith [hh.1])
  exact mul_nonneg (inv_nonneg.mpr hh.1.le) (sub_nonneg.mpr hmono)

/-- For a convex regular kernel `η`, `deriv η` is monotone non-decreasing on `(-∞, 0)`. -/
theorem IsRegularKernel.monotoneOn_deriv_of_convex {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) (hη_conv : IsConvexKernel η) :
    MonotoneOn (deriv η) (Iio 0) :=
  hη_conv.convexOn.monotoneOn_deriv fun _ hz ↦ hη_reg.differentiableAt_of_neg hz

/-- For a regular kernel `η`, `deriv η z` is uniformly bounded above on `(-∞, 0)` by
`deriv η (-1) + ∫ s in Iio 0, |deriv (deriv η) s|`. -/
theorem IsRegularKernel.deriv_le_bound_of_neg {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) {z : ℝ} (hz : z < 0) :
    deriv η z ≤ deriv η (-1) + ∫ s in Iio (0 : ℝ), |deriv (deriv η) s| := by
  have hint_abs := hη_reg.integrableOn_second_deriv.norm
  have hnorm_le : ∀ a b : ℝ, a ≤ b → b < 0 →
      |deriv η b - deriv η a| ≤ ∫ s in Iio (0 : ℝ), |deriv (deriv η) s| := fun a b hab hb ↦ by
    have hsub : Ioc a b ⊆ Iio 0 := fun _ hs ↦ hs.2.trans_lt hb
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [uIcc_of_le hab] at hs
        exact (hη_reg.differentiableAt_deriv_of_neg (hs.2.trans_lt hb)).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hη_reg.integrableOn_second_deriv.mono_set hsub))
    have hnorm := norm_integral_le_integral_norm
      (fun s ↦ deriv (deriv η) s) (μ := volume.restrict (Ioc a b))
    simp only [Real.norm_eq_abs] at hnorm
    rw [← hFTC, intervalIntegral.integral_of_le hab]
    exact hnorm.trans (setIntegral_mono_set hint_abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset)
  rcases le_total (-1 : ℝ) z with hz1 | hz1
  · linarith [(le_abs_self _).trans (hnorm_le (-1) z hz1 hz)]
  · have h1 := hnorm_le z (-1) hz1 (by norm_num)
    linarith [neg_le_abs (deriv η (-1) - deriv η z)]

/-- For an admissible regular kernel `η`, `deriv η` belongs to `L¹((-∞, 0))`. -/
theorem IsRegularKernel.integrableOn_deriv_Iio {η : ℝ → ℝ}
    (hη_reg : IsRegularKernel η) (hη : IsAdmissibleKernel η) :
    IntegrableOn (deriv η) (Iio 0) volume := by
  let a (n : ℕ) : ℝ := -((n : ℝ) + 1)
  let b (n : ℕ) : ℝ := -(1 / ((n : ℝ) + 2))
  have hb_neg : ∀ n : ℕ, b n < 0 := fun n ↦ neg_lt_zero.mpr (by positivity)
  have ha_le_b : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp [a, b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcov : (⋃ n : ℕ, Ioc (a n) (b n)) = Iio (0 : ℝ) := by
    ext x; simp only [mem_iUnion, mem_Ioc, mem_Iio]
    refine ⟨fun ⟨n, _, hxb⟩ ↦ hxb.trans_lt (hb_neg n), fun hx ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (-x)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (-x))
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · have : (N₁ : ℝ) ≤ (max N₁ N₂ : ℕ) := by exact_mod_cast le_max_left N₁ N₂
      dsimp [a]; linarith
    · have : (N₂ : ℝ) ≤ (max N₁ N₂ : ℕ) := by exact_mod_cast le_max_right N₁ N₂
      have hlt : 1 / (-x) < ((max N₁ N₂ : ℕ) : ℝ) + 2 := by linarith
      have hmul := ((div_lt_iff₀ (neg_pos.mpr hx)).mp hlt).le.trans_eq (mul_comm _ _)
      have hdiv : 1 / (((max N₁ N₂ : ℕ) : ℝ) + 2) ≤ -x := (div_le_iff₀ (by positivity)).mpr hmul
      dsimp [b]; linarith
  have hmono_s : Monotone (fun n : ℕ ↦ Ioc (a n) (b n)) := fun m n hmn ↦ by
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact Ioc_subset_Ioc (by dsimp [a]; linarith)
      (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hlint : ∫⁻ s in Iio (0 : ℝ), ‖deriv η s‖ₑ ≤ ENNReal.ofReal (kernelBound η) := by
    rw [← hcov, setLIntegral_iUnion_of_directed _ hmono_s.directed_le]
    refine iSup_le fun n ↦ ?_
    have hsub : Ioc (a n) (b n) ⊆ Iio 0 := fun _ hs ↦ hs.2.trans_lt (hb_neg n)
    have hII : IntervalIntegrable (deriv η) volume (a n) (b n) :=
      (hη_reg.continuousOn_deriv_Iio.mono fun s hs ↦ by
        rw [uIcc_of_le (ha_le_b n)] at hs; exact hs.2.trans_lt (hb_neg n)).intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [uIcc_of_le (ha_le_b n)] at hs
        exact (hη_reg.differentiableAt_of_neg (hs.2.trans_lt (hb_neg n))).hasDerivAt) hII
    have hle_kb : ∫ s in Ioc (a n) (b n), deriv η s ≤ kernelBound η := by
      rw [← intervalIntegral.integral_of_le (ha_le_b n), hFTC]
      linarith [hη.le_kernelBound_of_neg (hb_neg n), hη.nonneg (a n)]
    calc ∫⁻ s in Ioc (a n) (b n), ‖deriv η s‖ₑ
        = ∫⁻ s in Ioc (a n) (b n), ENNReal.ofReal (deriv η s) :=
          setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hη_reg.deriv_nonneg_of_neg hη (hsub hs))]
      _ = ENNReal.ofReal (∫ s in Ioc (a n) (b n), deriv η s) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_le_b n)).mp hII)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                exact hη_reg.deriv_nonneg_of_neg hη (hsub hs))).symm
      _ ≤ ENNReal.ofReal (kernelBound η) := ENNReal.ofReal_le_ofReal hle_kb
  exact ⟨hη_reg.continuousOn_deriv_Iio.aestronglyMeasurable measurableSet_Iio,
    lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩

end RegularKernelBounds

section MaterialDerivative

private def monotoneCutoff (x₀ : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  max 0 (min 1 (min (((n : ℝ) + 2) * (z - x₀) - 1) ((x₀ + (n : ℝ) + 2) - z)))

private lemma monotoneCutoff_continuous (x₀ : ℝ) (n : ℕ) :
    Continuous (monotoneCutoff x₀ n) := by
  change Continuous (fun z : ℝ ↦
    max 0 (min 1 (min (((n : ℝ) + 2) * (z - x₀) - 1) ((x₀ + (n : ℝ) + 2) - z))))
  fun_prop

private lemma monotoneCutoff_bounds (x₀ : ℝ) (n : ℕ) (z : ℝ) :
    0 ≤ monotoneCutoff x₀ n z ∧ monotoneCutoff x₀ n z ≤ 1 := by
  dsimp [monotoneCutoff]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma monotoneCutoff_eq_zero_of_le_left {x₀ : ℝ} (n : ℕ) {z : ℝ}
    (hz : z ≤ x₀ + 1 / ((n : ℝ) + 2)) : monotoneCutoff x₀ n z = 0 := by
  dsimp [monotoneCutoff]
  have hmul : ((n : ℝ) + 2) * (z - x₀) ≤ ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [mul_one_div_cancel (by positivity)] at hmul
  exact max_eq_left ((min_le_right _ _).trans (min_le_left _ _ |>.trans (by linarith)))

private lemma monotoneCutoff_eq_zero_of_le_right {x₀ : ℝ} (n : ℕ) {z : ℝ}
    (hz : x₀ + (n : ℝ) + 2 ≤ z) : monotoneCutoff x₀ n z = 0 := by
  dsimp [monotoneCutoff]
  exact max_eq_left ((min_le_right _ _).trans (min_le_right _ _ |>.trans (by linarith)))

private lemma monotoneCutoff_eq_zero_of_le {x₀ : ℝ} (n : ℕ) {z : ℝ} (hz : z ≤ x₀) :
    monotoneCutoff x₀ n z = 0 :=
  monotoneCutoff_eq_zero_of_le_left n
    (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])

private lemma monotoneCutoff_tendsto (x₀ z : ℝ) :
    Tendsto (fun n : ℕ ↦ monotoneCutoff x₀ n z) atTop
      (𝓝 ((Ioi x₀).indicator (fun _ ↦ (1 : ℝ)) z)) := by
  by_cases hz : z ∈ Ioi x₀
  · rw [Set.indicator_of_mem hz]
    have hpos : 0 < z - x₀ := sub_pos.mpr hz
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / (z - x₀))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (z - x₀)
    refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
    have hn1 : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left N₁ N₂).trans hn
    have hn2 : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right N₁ N₂).trans hn
    have hmul := (div_le_iff₀ hpos).mp (show 2 / (z - x₀) ≤ (n : ℝ) + 2 by linarith)
    dsimp [monotoneCutoff]
    rw [min_eq_left (le_min (by linarith) (by linarith))]
    norm_num
  · rw [Set.indicator_of_notMem hz]
    simp only [monotoneCutoff_eq_zero_of_le _ (not_lt.mp hz), tendsto_const_nhds]

private lemma monotoneCutoff_hasCompactSupport (x₀ : ℝ) (n : ℕ) :
    HasCompactSupport (monotoneCutoff x₀ n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := x₀ + 1 / ((n : ℝ) + 2)) (b := x₀ + (n : ℝ) + 2)) fun z hz ↦ ?_
  by_contra hnot
  simp only [mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with h1 | h2
  · exact hz (monotoneCutoff_eq_zero_of_le_left n h1.le)
  · exact hz (monotoneCutoff_eq_zero_of_le_right n h2.le)

private lemma continuous_monotoneCutoff_mul {x₀ : ℝ} (n : ℕ) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ioi x₀)) : Continuous (fun z : ℝ ↦ monotoneCutoff x₀ n z * H z) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  rcases lt_or_ge x₀ z with hz | hz
  · exact ((monotoneCutoff_continuous x₀ n).continuousOn.mul hH).continuousAt
      (isOpen_Ioi.mem_nhds hz)
  · have ha : z < x₀ + 1 / ((n : ℝ) + 2) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ha] with z' hz'
    rw [monotoneCutoff_eq_zero_of_le_left n hz'.le, zero_mul]

/-- **Material derivative along characteristics (`\eqref{e:ewgen}` in `JEDP20.tex`)**:
for a global Lagrangian solution `(u, w)` with admissible, convex, regular kernel `η` and
Lipschitz velocity `V`, for every `t₀ > 0` and `x₀ : ℝ`:
1. `y ↦ deriv η ((x₀ - y) / ε) * (V (w t₀ x₀) - V (w t₀ y)) * u t₀ y` is integrable on `(x₀, ∞)`;
2. `t ↦ w t (charLine V w t x₀ t₀)` is differentiable at `t₀` with derivative equal to
   `(1 / ε ^ 2) * ∫ y in Ioi x₀, deriv η ((x₀ - y) / ε) * (V (w t₀ x₀) - V (w t₀ y)) * u t₀ y`.
-/
theorem hasDerivAt_w_comp_charLine {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    (hη_reg : IsRegularKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {u w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w : ℝ} (hLw : 0 ≤ L_w)
    (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂|)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦ deriv η ((x₀ - y) / ε) * (V (w t₀ x₀) - V (w t₀ y)) * u t₀ y)
      (Ioi x₀) volume ∧
    HasDerivAt (fun t : ℝ ↦ w t (charLine V w t x₀ t₀))
      ((1 / ε ^ 2) * ∫ y in Ioi x₀,
        deriv η ((x₀ - y) / ε) * (V (w t₀ x₀) - V (w t₀ y)) * u t₀ y)
      t₀ := by
  let ξ₀ : ℝ := charLine V w 0 x₀ t₀
  let s : Set ℝ := Metric.ball t₀ (t₀ / 2)
  have hs_mem : s ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ (half_pos ht₀)
  have hs_bounds : ∀ t ∈ s, 0 < t ∧ t ≤ t₀ + t₀ / 2 := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  have hX_comp : ∀ t : ℝ, charLine V w t ξ₀ 0 = charLine V w t x₀ t₀ := fun t ↦
    charLine_comp_of_lip hV_lip hw_cont hw_lip t₀ 0 t x₀
  have hX_strict : ∀ t : ℝ, StrictMono (fun y ↦ charLine V w t y 0) := fun t ↦
    (charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_lip t 0).1
  have hX_lip : ∀ t : ℝ, _ := fun t ↦ charLine_lipschitzWith_of_lip hV_lip hw_cont hLw hw_lip t
  have hX_cont : ∀ t : ℝ, Continuous (fun y ↦ charLine V w t y 0) := fun t ↦ (hX_lip t).continuous
  have hV_diff_bd : ∀ t : ℝ, 0 ≤ t → ∀ x₁ x₂ : ℝ, |V (w t x₁) - V (w t x₂)| ≤ (K_V : ℝ) := by
    intro t ht x₁ x₂
    obtain ⟨hut_meas, hut_bd, hut_conv, _⟩ := hu_props t ht
    have hb1 := hut_conv x₁ ▸ w_bounds_of_nonlocalConv hε hη hut_meas hut_bd x₁
    have hb2 := hut_conv x₂ ▸ w_bounds_of_nonlocalConv hε hη hut_meas hut_bd x₂
    have hV := hV_lip.dist_le_mul (w t x₁) (w t x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact hV.trans (mul_le_of_le_one_right K_V.coe_nonneg (abs_le.mpr ⟨by linarith, by linarith⟩))
  let F (t y : ℝ) : ℝ := (1 / ε) * η ((charLine V w t ξ₀ 0 - charLine V w t y 0) / ε) * u₀ y
  let F' (t y : ℝ) : ℝ :=
    (1 / ε ^ 2) * deriv η ((charLine V w t ξ₀ 0 - charLine V w t y 0) / ε) *
      (V (w t (charLine V w t ξ₀ 0)) - V (w t (charLine V w t y 0))) * u₀ y
  have harg_neg : ∀ t : ℝ, ∀ y ∈ Ioi ξ₀, (charLine V w t ξ₀ 0 - charLine V w t y 0) / ε < 0 :=
    fun t y hy ↦ div_neg_of_neg_of_pos (sub_neg.mpr (hX_strict t hy)) hε
  have hw_rep : ∀ t : ℝ, 0 ≤ t → w t (charLine V w t x₀ t₀) = ∫ y in Ioi ξ₀, F t y := by
    intro t ht
    rw [← hX_comp t,
      wStar_eq_integral_nonlocalKernel_charLine hε hV_lip hη hu₀_meas hu₀_bd hw_cont hLw hw_lip
        hu_props ht (charLine V w t ξ₀ 0),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ ξ₀} = 0)] with y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hnot : (charLine V w t ξ₀ 0 - charLine V w t y 0) / ε ∉ tsupport η := fun hm ↦ by
        have hle : (charLine V w t ξ₀ 0 - charLine V w t y 0) / ε ≤ 0 := hη.tsupport_subset hm
        linarith [div_pos (sub_pos.mpr (hX_strict t hlt)) hε]
      rw [Set.indicator_of_notMem (notMem_Ioi.mpr hlt.le), nonlocalKernel_apply,
        image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]
    · simp [Set.indicator_of_mem (mem_Ioi.mpr hgt), F, nonlocalKernel_apply]
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Ioi ξ₀)) :=
    Eventually.of_forall fun t ↦
      ((continuousOn_const.mul (hη_reg.contDiffOn.continuousOn.comp
        ((continuous_const.sub (hX_cont t)).div_const ε).continuousOn
        fun y hy ↦ harg_neg t y hy)).aestronglyMeasurable measurableSet_Ioi).mul hu₀_meas.restrict
  have hF_int : Integrable (F t₀) (volume.restrict (Ioi ξ₀)) := by
    have hbds := charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_lip t₀ 0
    have hc₀ : 0 < Real.exp (-((K_V : ℝ) * L_w) * |t₀ - 0|) := Real.exp_pos _
    have hfull := (hη.integral_nonlocalKernel_comp_bounds_of_expanding hε hc₀ (hX_lip t₀)
      (fun y₁ y₂ hy ↦ (hbds.2 y₁ y₂ hy).1) hu₀_meas hu₀_bd (charLine V w t₀ ξ₀ 0)).1
    simpa [F, nonlocalKernel_apply] using hfull.restrict
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ioi ξ₀)) := by
    have hw_t0 : Continuous (w t₀) := hw_cont.comp (continuous_const.prodMk continuous_id)
    have hcont1 : ContinuousOn
        (fun y ↦ (1 / ε ^ 2) * deriv η ((charLine V w t₀ ξ₀ 0 - charLine V w t₀ y 0) / ε) *
          (V (w t₀ (charLine V w t₀ ξ₀ 0)) - V (w t₀ (charLine V w t₀ y 0)))) (Ioi ξ₀) :=
      (continuousOn_const.mul (hη_reg.continuousOn_deriv_Iio.comp
        ((continuous_const.sub (hX_cont t₀)).div_const ε).continuousOn
        fun y hy ↦ harg_neg t₀ y hy)).mul
        (continuous_const.sub (hV_lip.continuous.comp (hw_t0.comp (hX_cont t₀)))).continuousOn
    exact (hcont1.aestronglyMeasurable measurableSet_Ioi).mul hu₀_meas.restrict
  let c : ℝ := Real.exp (-((K_V : ℝ) * L_w) * (t₀ + t₀ / 2))
  have hc : 0 < c := Real.exp_pos _
  let bound (y : ℝ) : ℝ := ((K_V : ℝ) / ε ^ 2) * deriv η (-c * (y - ξ₀) / ε)
  have hbound_int : Integrable bound (volume.restrict (Ioi ξ₀)) := by
    have hint_Iio : Integrable ((Iio (0 : ℝ)).indicator (deriv η)) volume :=
      (integrable_indicator_iff measurableSet_Iio).mpr (hη_reg.integrableOn_deriv_Iio hη)
    have hint_aff := (hint_Iio.comp_add_right (c * ξ₀ / ε)).comp_mul_left'
      (div_ne_zero (neg_ne_zero.mpr hc.ne') hε.ne')
    refine (hint_aff.const_mul ((K_V : ℝ) / ε ^ 2)).restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hneg : (-c / ε) * y + c * ξ₀ / ε < 0 := by
      have hmul : 0 < (c / ε) * (y - ξ₀) := mul_pos (div_pos hc hε) (sub_pos.mpr hy)
      linarith [show (-c / ε) * y + c * ξ₀ / ε = -((c / ε) * (y - ξ₀)) by ring]
    rw [Set.indicator_of_mem (mem_Iio.mpr hneg)]
    congr 1; ring_nf
  have h_bound : ∀ᵐ y ∂(volume.restrict (Ioi ξ₀)), ∀ t ∈ s, ‖F' t y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hu₀_bd] with y hy hyu t ht
    obtain ⟨ht_pos, ht_le⟩ := hs_bounds t ht
    have harg_bd : (charLine V w t ξ₀ 0 - charLine V w t y 0) / ε ≤ -c * (y - ξ₀) / ε := by
      have hbds := (charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_lip t 0).2 ξ₀ y hy.le
      have hexp_le : c ≤ Real.exp (-((K_V : ℝ) * L_w) * |t - 0|) := by
        refine Real.exp_le_exp.mpr ?_
        have htab : |t - 0| ≤ t₀ + t₀ / 2 := by rw [sub_zero, abs_of_pos ht_pos]; exact ht_le
        have hKL : 0 ≤ (K_V : ℝ) * L_w := mul_nonneg K_V.coe_nonneg hLw
        nlinarith
      have hc_le : c * (y - ξ₀) ≤ charLine V w t y 0 - charLine V w t ξ₀ 0 :=
        (mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr hy.le)).trans hbds.1
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hd_nn := hη_reg.deriv_nonneg_of_neg hη (harg_neg t y hy)
    have hd_le := (hη_reg.monotoneOn_deriv_of_convex hη_conv) (harg_neg t y hy)
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sub_pos.mpr hy)) hε)
      harg_bd
    have hV_bd := hV_diff_bd t ht_pos.le (charLine V w t ξ₀ 0) (charLine V w t y 0)
    have hu_abs : |u₀ y| ≤ 1 := by rw [abs_of_nonneg hyu.1]; exact hyu.2
    dsimp [F', bound]
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg ε)), abs_of_nonneg hd_nn, mul_assoc _ _ |u₀ y|]
    have h1 := mul_le_mul_of_nonneg_left hd_le (one_div_nonneg.mpr (sq_nonneg ε))
    have h2 := (mul_le_of_le_one_right (abs_nonneg _) hu_abs).trans hV_bd
    exact (mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (one_div_nonneg.mpr (sq_nonneg ε)) (hd_nn.trans hd_le))).trans_eq (by ring)
  have h_diff : ∀ᵐ y ∂(volume.restrict (Ioi ξ₀)), ∀ t ∈ s,
      HasDerivAt (fun τ ↦ F τ y) (F' t y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy t _
    have harg : HasDerivAt (fun τ ↦ (charLine V w τ ξ₀ 0 - charLine V w τ y 0) / ε)
        ((V (w t (charLine V w t ξ₀ 0)) - V (w t (charLine V w t y 0))) / ε) t :=
      ((charLine_hasDerivAt_of_lip hV_lip hw_cont hw_lip ξ₀ 0 t).sub
        (charLine_hasDerivAt_of_lip hV_lip hw_cont hw_lip y 0 t)).div_const ε
    have hη_at : HasDerivAt η (deriv η ((charLine V w t ξ₀ 0 - charLine V w t y 0) / ε))
        ((charLine V w t ξ₀ 0 - charLine V w t y 0) / ε) :=
      (hη_reg.differentiableAt_of_neg (harg_neg t y hy)).hasDerivAt
    refine ((hη_at.comp t harg).const_mul (1 / ε) |>.mul_const (u₀ y)).congr_deriv ?_
    dsimp [F']; ring
  obtain ⟨hF'_int, hderiv_Ioi⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hderiv_w : HasDerivAt (fun t : ℝ ↦ w t (charLine V w t x₀ t₀))
      (∫ y in Ioi ξ₀, F' t₀ y) t₀ :=
    hderiv_Ioi.congr_of_eventuallyEq
      (Filter.eventually_of_mem hs_mem fun t ht ↦ hw_rep t (hs_bounds t ht).1.le)
  let g₀ : ℝ → ℝ := fun y ↦ charLine V w t₀ y 0
  have hg₀_x₀ : g₀ ξ₀ = x₀ := charLine_inv_of_lip hV_lip hw_cont hw_lip t₀ 0 x₀
  have hiff_mem : ∀ y : ℝ, y ∈ Ioi ξ₀ ↔ g₀ y ∈ Ioi x₀ := fun y ↦ by
    rw [mem_Ioi, mem_Ioi, ← hg₀_x₀]
    exact (hX_strict t₀).lt_iff_lt.symm
  let H (z : ℝ) : ℝ := deriv η ((x₀ - z) / ε) * (V (w t₀ x₀) - V (w t₀ z))
  have hH_cont : ContinuousOn H (Ioi x₀) := by
    have hw_t0 : Continuous (w t₀) := hw_cont.comp (continuous_const.prodMk continuous_id)
    exact (hη_reg.continuousOn_deriv_Iio.comp
      ((continuous_const.sub continuous_id).div_const ε).continuousOn
      fun _ hz ↦ div_neg_of_neg_of_pos (sub_neg.mpr hz) hε).mul
      (continuous_const.sub (hV_lip.continuous.comp hw_t0)).continuousOn
  have hF'_eq_H : ∀ y : ℝ, F' t₀ y = (1 / ε ^ 2) * (H (g₀ y) * u₀ y) := fun y ↦ by
    dsimp [F', H, g₀]; rw [hX_comp t₀, charLine_self]; ring
  have hHu0_int : Integrable (fun y : ℝ ↦ H (g₀ y) * u₀ y) (volume.restrict (Ioi ξ₀)) := by
    have hmul : (fun y : ℝ ↦ H (g₀ y) * u₀ y) = fun y ↦ ε ^ 2 * F' t₀ y := by
      ext y; rw [hF'_eq_H y]; field_simp
    rw [hmul]; exact hF'_int.const_mul (ε ^ 2)
  obtain ⟨hut₀_meas, hut₀_bd, _, hut₀_id⟩ := hu_props t₀ ht₀.le
  have hcut_prod_cont : ∀ n : ℕ, Continuous (fun z : ℝ ↦ monotoneCutoff x₀ n z * H z) :=
    fun n ↦ continuous_monotoneCutoff_mul n hH_cont
  have hcut_abs_cont : ∀ n : ℕ, Continuous (fun z : ℝ ↦ monotoneCutoff x₀ n z * |H z|) :=
    fun n ↦ continuous_monotoneCutoff_mul n (continuous_abs.comp_continuousOn hH_cont)
  have hcut_prod_supp : ∀ n : ℕ, HasCompactSupport (fun z : ℝ ↦ monotoneCutoff x₀ n z * H z) :=
    fun n ↦ (monotoneCutoff_hasCompactSupport x₀ n).mul_right
  have hcut_abs_supp : ∀ n : ℕ, HasCompactSupport (fun z : ℝ ↦ monotoneCutoff x₀ n z * |H z|) :=
    fun n ↦ (monotoneCutoff_hasCompactSupport x₀ n).mul_right
  have hHut0_intOn : IntegrableOn (fun z : ℝ ↦ H z * u t₀ z) (Ioi x₀) volume := by
    have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ H z * u t₀ z) (volume.restrict (Ioi x₀)) :=
      (hH_cont.aestronglyMeasurable measurableSet_Ioi).mul hut₀_meas.restrict
    let C : ℝ := ∫ y in Ioi ξ₀, |H (g₀ y) * u₀ y|
    let G (n : ℕ) (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (monotoneCutoff x₀ n z * |H z * u t₀ z|)
    have hG_meas : ∀ n : ℕ, AEMeasurable (G n) (volume.restrict (Ioi x₀)) := fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((monotoneCutoff_continuous x₀ n).measurable.aestronglyMeasurable.mul
          hmeas.norm).aemeasurable
    have hG_lim : ∀ᵐ z ∂(volume.restrict (Ioi x₀)),
        Tendsto (fun n : ℕ ↦ G n z) atTop (𝓝 ‖H z * u t₀ z‖ₑ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hcut_lim := (monotoneCutoff_tendsto x₀ z).mul_const |H z * u t₀ z|
      rw [Set.indicator_of_mem hz, one_mul] at hcut_lim
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.tendsto_ofReal hcut_lim
    have hfatou : ∫⁻ z in Ioi x₀, ‖H z * u t₀ z‖ₑ ≤
        liminf (fun n : ℕ ↦ ∫⁻ z in Ioi x₀, G n z) atTop := by
      rw [lintegral_congr_ae (hG_lim.mono fun _ hz ↦ hz.liminf_eq.symm)]
      exact lintegral_liminf_le' hG_meas
    have hG_bound : ∀ n : ℕ, ∫⁻ z in Ioi x₀, G n z ≤ ENNReal.ofReal C := fun n ↦ by
      let φ : ℝ → ℝ := fun z ↦ monotoneCutoff x₀ n z * |H z|
      have hpush := integral_mul_eq_integral_comp_charLine hV_lip hw_cont hLw hw_lip
        hu₀_meas hu₀_bd hut₀_meas hut₀_bd hut₀_id (hcut_abs_cont n) (hcut_abs_supp n)
      have hφ_int : Integrable (fun z : ℝ ↦ u t₀ z * φ z) volume :=
        ((hcut_abs_cont n).integrable_of_hasCompactSupport (hcut_abs_supp n)).mono
          (hut₀_meas.mul (hcut_abs_cont n).aestronglyMeasurable)
          (hut₀_bd.mono fun z hz ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hz.2)
      have hL_eq : ∫⁻ z in Ioi x₀, G n z = ENNReal.ofReal (∫ z : ℝ, u t₀ z * φ z) := by
        have hLHS_on_ae : (fun z : ℝ ↦ monotoneCutoff x₀ n z * |H z * u t₀ z|)
            =ᵐ[volume.restrict (Ioi x₀)] fun z ↦ u t₀ z * φ z :=
          ae_restrict_of_ae (hut₀_bd.mono fun z hz ↦ by
            dsimp [φ]; rw [abs_mul, abs_of_nonneg hz.1]; ring)
        have hLHS_zero : (fun z : ℝ ↦ u t₀ z * φ z) =
            (Ioi x₀).indicator (fun z ↦ u t₀ z * φ z) := by
          ext z; by_cases hz : z ∈ Ioi x₀
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]; dsimp [φ]
            rw [monotoneCutoff_eq_zero_of_le n (not_lt.mp hz), zero_mul, mul_zero]
        rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int.restrict.congr hLHS_on_ae.symm)
          (Eventually.of_forall fun z ↦ mul_nonneg (monotoneCutoff_bounds x₀ n z).1 (abs_nonneg _)),
          integral_congr_ae hLHS_on_ae]
        congr 1; rw [← integral_indicator measurableSet_Ioi, ← hLHS_zero]
      have hpt_bd : ∀ y : ℝ, 0 ≤ u₀ y → u₀ y * φ (g₀ y) ≤ |H (g₀ y) * u₀ y| := fun y hy0 ↦ by
        dsimp [φ]; rw [abs_mul (H (g₀ y)) (u₀ y), abs_of_nonneg hy0]
        calc u₀ y * (monotoneCutoff x₀ n (g₀ y) * |H (g₀ y)|)
            = monotoneCutoff x₀ n (g₀ y) * (|H (g₀ y)| * u₀ y) := by ring
          _ ≤ 1 * (|H (g₀ y)| * u₀ y) := mul_le_mul_of_nonneg_right
              (monotoneCutoff_bounds x₀ n (g₀ y)).2 (mul_nonneg (abs_nonneg _) hy0)
          _ = |H (g₀ y)| * u₀ y := one_mul _
      have hR_le : ∫ y : ℝ, u₀ y * φ (g₀ y) ≤ C := by
        have hRHS_zero : (fun y : ℝ ↦ u₀ y * φ (g₀ y)) =
            (Ioi ξ₀).indicator (fun y ↦ u₀ y * φ (g₀ y)) := by
          ext y; by_cases hy : y ∈ Ioi ξ₀
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; dsimp [φ]
            rw [monotoneCutoff_eq_zero_of_le n (not_lt.mp fun hlt ↦ hy ((hiff_mem y).mpr hlt)),
              zero_mul, mul_zero]
        have hRHS_int : Integrable (fun y : ℝ ↦ u₀ y * φ (g₀ y)) (volume.restrict (Ioi ξ₀)) := by
          refine hHu0_int.abs.mono'
            ((hu₀_meas.mul ((hcut_abs_cont n).comp (hX_cont t₀)).aestronglyMeasurable).restrict) ?_
          filter_upwards [ae_restrict_of_ae hu₀_bd] with y hy
          have hnn : 0 ≤ u₀ y * φ (g₀ y) :=
            mul_nonneg hy.1 (mul_nonneg (monotoneCutoff_bounds x₀ n (g₀ y)).1 (abs_nonneg _))
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact hpt_bd y hy.1
        rw [hRHS_zero, integral_indicator measurableSet_Ioi]
        exact integral_mono_ae hRHS_int hHu0_int.abs
          ((ae_restrict_of_ae hu₀_bd).mono fun y hy ↦ hpt_bd y hy.1)
      rw [hL_eq, hpush]
      exact ENNReal.ofReal_le_ofReal hR_le
    exact ⟨hmeas, lt_of_le_of_lt
      (hfatou.trans (liminf_le_of_frequently_le (Eventually.of_forall hG_bound).frequently))
      ENNReal.ofReal_lt_top⟩
  have hpush_eq : ∫ y in Ioi ξ₀, H (g₀ y) * u₀ y = ∫ z in Ioi x₀, H z * u t₀ z := by
    have hpush_n : ∀ n : ℕ,
        ∫ z in Ioi x₀, monotoneCutoff x₀ n z * (H z * u t₀ z) =
          ∫ y in Ioi ξ₀, monotoneCutoff x₀ n (g₀ y) * (H (g₀ y) * u₀ y) := by
      intro n
      have hpush := integral_mul_eq_integral_comp_charLine hV_lip hw_cont hLw hw_lip
        hu₀_meas hu₀_bd hut₀_meas hut₀_bd hut₀_id (hcut_prod_cont n) (hcut_prod_supp n)
      have hL_zero : (fun z : ℝ ↦ u t₀ z * (monotoneCutoff x₀ n z * H z)) =
          (Ioi x₀).indicator (fun z ↦ monotoneCutoff x₀ n z * (H z * u t₀ z)) := by
        ext z; by_cases hz : z ∈ Ioi x₀
        · rw [Set.indicator_of_mem hz]; ring
        · rw [Set.indicator_of_notMem hz, monotoneCutoff_eq_zero_of_le n (not_lt.mp hz),
            zero_mul, mul_zero]
      have hR_zero : (fun y : ℝ ↦ u₀ y * (monotoneCutoff x₀ n (g₀ y) * H (g₀ y))) =
          (Ioi ξ₀).indicator (fun y ↦ monotoneCutoff x₀ n (g₀ y) * (H (g₀ y) * u₀ y)) := by
        ext y; by_cases hy : y ∈ Ioi ξ₀
        · rw [Set.indicator_of_mem hy]; ring
        · rw [Set.indicator_of_notMem hy,
            monotoneCutoff_eq_zero_of_le n (not_lt.mp fun hlt ↦ hy ((hiff_mem y).mpr hlt)),
            zero_mul, mul_zero]
      rw [hL_zero, hR_zero, integral_indicator measurableSet_Ioi,
        integral_indicator measurableSet_Ioi] at hpush
      exact hpush
    have hLHS_lim : Tendsto
        (fun n : ℕ ↦ ∫ z in Ioi x₀, monotoneCutoff x₀ n z * (H z * u t₀ z))
        atTop (𝓝 (∫ z in Ioi x₀, H z * u t₀ z)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ |H z * u t₀ z|)
        (fun n ↦ ((monotoneCutoff_continuous x₀ n).aestronglyMeasurable.restrict).mul
          hHut0_intOn.aestronglyMeasurable)
        hHut0_intOn.norm (fun n ↦ Eventually.of_forall fun z ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (monotoneCutoff_bounds x₀ n z).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (monotoneCutoff_bounds x₀ n z).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        simpa [Set.indicator_of_mem hz] using (monotoneCutoff_tendsto x₀ z).mul_const (H z * u t₀ z)
    have hRHS_lim : Tendsto
        (fun n : ℕ ↦ ∫ y in Ioi ξ₀, monotoneCutoff x₀ n (g₀ y) * (H (g₀ y) * u₀ y))
        atTop (𝓝 (∫ y in Ioi ξ₀, H (g₀ y) * u₀ y)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ |H (g₀ y) * u₀ y|)
        (fun n ↦
          (((monotoneCutoff_continuous x₀ n).comp (hX_cont t₀)).aestronglyMeasurable.restrict).mul
            hHu0_int.aestronglyMeasurable)
        hHu0_int.norm (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (monotoneCutoff_bounds x₀ n (g₀ y)).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (monotoneCutoff_bounds x₀ n (g₀ y)).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        simpa [Set.indicator_of_mem ((hiff_mem y).mp hy)] using
          (monotoneCutoff_tendsto x₀ (g₀ y)).mul_const (H (g₀ y) * u₀ y)
    exact tendsto_nhds_unique (by simpa only [hpush_n] using hRHS_lim) hLHS_lim
  have hderiv_eq : ∫ y in Ioi ξ₀, F' t₀ y =
      (1 / ε ^ 2) * ∫ y in Ioi x₀,
        deriv η ((x₀ - y) / ε) * (V (w t₀ x₀) - V (w t₀ y)) * u t₀ y := by
    rw [show (fun y : ℝ ↦ F' t₀ y) = fun y ↦ (1 / ε ^ 2) * (H (g₀ y) * u₀ y) from funext hF'_eq_H,
      integral_const_mul, hpush_eq]
  exact ⟨hHut0_intOn, hderiv_eq ▸ hderiv_w⟩

end MaterialDerivative

end Papers.arxiv_2311_14528
