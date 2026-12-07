module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2312_17705.SmallBetaPrevertices

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2312_17705.SmallBetaUniform

/-!
# Small-β First-Order Prevertex and Scale-Factor Asymptotics

This module completes the rigorous Appendix A small-`β` perturbation analysis of Starr and Wu
(2023) for the canonical normalized lower-half-plane Schwarz–Christoffel prevertices
`stripPrevertex (scaleWalk w β) l` and scale factor `stripScaleFactor (scaleWalk w β)`:

* `intervalIntegral_invSqrt_log_eq_pi_logSinKernel` proves the trigonometric change-of-variables
  identity
  `∫₀^{sin²(πu/2)} (x(1 - x))^{-1/2} log|x - sin²(πt/2)| dx = π * logSinKernelIntegral u t`.
* `tendsto_integral_stripDensity_sub_invSqrt_div_beta` proves the first-order integral
  asymptotic
  `∫₀^{z_u} (ρ_β(x) - (x(1 - x))^{-1/2}) dx / β → ∑_k Δ_k logSinKernelIntegral u (t_k)`.
* `tendsto_stripScaleFactor_sub_firstOrder_div_beta` and
  `tendsto_stripPrevertex_sub_firstOrder_div_beta` (with `𝓝[>] 0` and `Asymptotics.IsLittleO`
  corollaries) establish `π * C(β) = 1 + firstOrderScaleCorr w β + o(β)` and
  `z_l(β) = zerothPrevertex w l + firstOrderPrevertexCorr w β l + o(β)` as `β → 0`.
-/

public section

namespace Papers.arxiv_2312_17705

open Asymptotics Filter MeasureTheory Real Set Topology

/-! ## Section 1: Trigonometric Change-of-Variables Kernel Identity -/

/-- The first-order density limit `(√(x (1 - x)))⁻¹ * ∑_k (Δ_k / π) * log |x - z_k^{(0)}|`. -/
noncomputable def firstOrderDensityLimit (w : BridgeWalk) (x : ℝ) : ℝ :=
  (Real.sqrt (x * (1 - x)))⁻¹ *
    ∑ k : Fin (w.n + 1), (walkSlopeDiff w k / Real.pi) * Real.log |x - zerothPrevertex w k|

theorem firstOrderDensityLimit_def (w : BridgeWalk) (x : ℝ) :
    firstOrderDensityLimit w x =
      (Real.sqrt (x * (1 - x)))⁻¹ *
        ∑ k : Fin (w.n + 1),
          (walkSlopeDiff w k / Real.pi) * Real.log |x - zerothPrevertex w k| := by rfl

private lemma intervalIntegrable_invSqrt_mul_log (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹ * Real.log |x - z|) volume 0 1 := by
  let b0 : ℝ → ℝ := fun x => |x - 0| ^ (-2 / 3 : ℝ)
  let b1 : ℝ → ℝ := fun x => |x - 1| ^ (-2 / 3 : ℝ)
  let bz : ℝ → ℝ := fun x => 2 * |x - z| ^ (-1 / 2 : ℝ)
  have hb_nn : ∀ y : ℝ, 0 ≤ b0 y + b1 y + bz y := fun y =>
    add_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg _) _))
  have hc_nn : (0 : ℝ) ≤ 16 * Real.sqrt 2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
  have hb0 : IntervalIntegrable b0 volume 0 1 :=
    intervalIntegrable_abs_sub_rpow (by norm_num) 0 1
  have hb1 : IntervalIntegrable b1 volume 0 1 :=
    intervalIntegrable_abs_sub_rpow (by norm_num) 0 1
  have hbz : IntervalIntegrable bz volume 0 1 :=
    (intervalIntegrable_abs_sub_rpow (by norm_num) 0 1).const_mul 2
  have hdom : IntervalIntegrable (fun x => (16 * Real.sqrt 2) * (b0 x + b1 x + bz x)) volume 0 1 :=
    ((hb0.add hb1).add hbz).const_mul (16 * Real.sqrt 2)
  refine IntervalIntegrable.mono_fun hdom ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp only [sub_self, mul_zero, Real.sqrt_zero, inv_zero, zero_mul, norm_zero]
      exact norm_nonneg _
    · by_cases hxz : x = z
      · subst hxz
        simp only [sub_self, abs_zero, Real.log_zero, mul_zero, norm_zero]
        exact norm_nonneg _
      · have hpos_xz : 0 < |x - z| := abs_pos.mpr (sub_ne_zero.mpr hxz)
        have hle1_xz : |x - z| ≤ 1 :=
          abs_sub_le_iff.mpr ⟨by linarith [hx.2, hz.1], by linarith [hx.1, hz.2]⟩
        have hlog := neg_log_le_rpow hpos_xz hle1_xz
        have hlog_abs : |Real.log (|x - z|)| ≤ 16 * |x - z| ^ (-1 / 8 : ℝ) := by
          rw [← abs_neg (Real.log (|x - z|)), abs_of_nonneg hlog.1]
          refine hlog.2.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_ge hpos_xz hle1_xz (by norm_num)
        have hinv := invSqrt_mul_one_sub_le hx.1 hx1
        have hy1 := mul_le_rpow_four_thirds_add_pow_four
          (Real.rpow_nonneg hx.1.le (-1 / 2 : ℝ))
          (Real.rpow_nonneg (abs_nonneg (x - z)) (-1 / 8 : ℝ))
        have hy2 := mul_le_rpow_four_thirds_add_pow_four
          (Real.rpow_nonneg (sub_pos.mpr hx1).le (-1 / 2 : ℝ))
          (Real.rpow_nonneg (abs_nonneg (x - z)) (-1 / 8 : ℝ))
        rw [← Real.rpow_mul hx.1.le] at hy1
        rw [← Real.rpow_mul (sub_pos.mpr hx1).le] at hy2
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (x - z))] at hy1 hy2
        norm_num at hy1 hy2
        have hmul_sum : (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) * |x - z| ^ (-1 / 8 : ℝ) ≤
            b0 x + b1 x + bz x := by
          dsimp only [b0, b1, bz]
          rw [sub_zero, abs_of_pos hx.1, abs_sub_comm x 1, abs_of_pos (sub_pos.mpr hx1), add_mul]
          simpa only [neg_div] using (add_le_add hy1 hy2).trans_eq (by ring)
        have hnonneg_dom : 0 ≤ (16 * Real.sqrt 2) * (b0 x + b1 x + bz x) :=
          mul_nonneg hc_nn (hb_nn x)
        have hinv_bd_nn : 0 ≤ Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) :=
          mul_nonneg (Real.sqrt_nonneg 2)
            (add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx1).le _))
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg hnonneg_dom,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        calc (Real.sqrt (x * (1 - x)))⁻¹ * |Real.log (|x - z|)|
            ≤ (Real.sqrt 2 * (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ))) *
                (16 * |x - z| ^ (-1 / 8 : ℝ)) :=
              mul_le_mul hinv hlog_abs (abs_nonneg _) hinv_bd_nn
          _ = (16 * Real.sqrt 2) *
                ((x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) * |x - z| ^ (-1 / 8 : ℝ)) := by ring
          _ ≤ (16 * Real.sqrt 2) * (b0 x + b1 x + bz x) :=
              mul_le_mul_of_nonneg_left hmul_sum hc_nn

private lemma intervalIntegrable_firstOrderDensityLimit (w : BridgeWalk) :
    IntervalIntegrable (firstOrderDensityLimit w) volume 0 1 := by
  have heq : firstOrderDensityLimit w = fun x =>
      ∑ k : Fin (w.n + 1), (walkSlopeDiff w k / Real.pi) *
        ((Real.sqrt (x * (1 - x)))⁻¹ * Real.log |x - zerothPrevertex w k|) := by
    ext x
    rw [firstOrderDensityLimit_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  have heq2 : (fun x => ∑ k : Fin (w.n + 1), (walkSlopeDiff w k / Real.pi) *
      ((Real.sqrt (x * (1 - x)))⁻¹ * Real.log |x - zerothPrevertex w k|)) =
      ∑ k : Fin (w.n + 1), fun x => (walkSlopeDiff w k / Real.pi) *
        ((Real.sqrt (x * (1 - x)))⁻¹ * Real.log |x - zerothPrevertex w k|) := by
    ext x; simp
  rw [heq2]
  exact IntervalIntegrable.sum _ fun k _ =>
    (intervalIntegrable_invSqrt_mul_log (zerothPrevertex w k)
      (zerothPrevertex_mem_Icc w k)).const_mul _

/-- Trigonometric substitution `x = sin²(π s / 2)` for the logarithmic arcsine kernel. -/
theorem intervalIntegral_invSqrt_log_eq_pi_logSinKernel (u t : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (_ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2),
      (Real.sqrt (x * (1 - x)))⁻¹ *
        Real.log |x - Real.sin (Real.pi * t / 2) ^ 2| =
      Real.pi * logSinKernelIntegral u t := by
  let f : ℝ → ℝ := fun s => Real.sin (Real.pi * s / 2) ^ 2
  let f' : ℝ → ℝ := fun s => Real.pi * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2)
  let g : ℝ → ℝ := fun x => (Real.sqrt (x * (1 - x)))⁻¹ * Real.log |x - f t|
  have hf_cont : ContinuousOn f (Set.uIcc 0 u) := by fun_prop
  have hff' : ∀ s ∈ Ioo (min (0 : ℝ) u) (max (0 : ℝ) u), HasDerivAt f (f' s) s := fun s _ => by
    have harg : HasDerivAt (fun x : ℝ => Real.pi * x / 2) (Real.pi / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const 2
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x / 2))
        (Real.cos (Real.pi * s / 2) * (Real.pi / 2)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * s / 2)).comp s harg
    have hsq := hsin.pow 2
    convert hsq using 1
    dsimp only [f']
    ring
  have hf'_nonneg : ∀ s ∈ Ioo (min (0 : ℝ) u) (max (0 : ℝ) u), 0 ≤ f' s := fun s hs => by
    rw [min_eq_left hu.1, max_eq_right hu.1] at hs
    have h0 : 0 ≤ Real.pi * s / 2 := by nlinarith [hs.1, Real.pi_pos]
    have hpi2 : Real.pi * s / 2 ≤ Real.pi / 2 := by nlinarith [hs.2, hu.2, Real.pi_pos]
    have hsin : 0 ≤ Real.sin (Real.pi * s / 2) :=
      Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩
    have hcos : 0 ≤ Real.cos (Real.pi * s / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi2⟩
    dsimp only [f']
    exact mul_nonneg (mul_nonneg Real.pi_pos.le hsin) hcos
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hf_cont hff'
    hf'_nonneg
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hcomp
  rw [← hcomp, logSinKernelIntegral_def, ← intervalIntegral.integral_const_mul]
  have hne_u : ∀ᵐ s ∂volume, s ≠ u := by
    rw [MeasureTheory.ae_iff]
    simp
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 u →
      (g ∘ f) s * f' s = Real.pi * Real.log |f s - f t| := by
    filter_upwards [hne_u] with s hsu hs
    rw [uIoc_of_le hu.1] at hs
    have hs_lt : s < u := lt_of_le_of_ne hs.2 hsu
    have hs1 : s < 1 := hs_lt.trans_le hu.2
    have hθ_lo : 0 < Real.pi * s / 2 := by nlinarith [hs.1, Real.pi_pos]
    have hθ_hi : Real.pi * s / 2 < Real.pi / 2 := by nlinarith [hs1, Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi * s / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_lo (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos (Real.pi * s / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_hi⟩
    have hsc_pos : 0 < Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2) :=
      mul_pos hsin_pos hcos_pos
    have hprod : f s * (1 - f s) =
        (Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2)) ^ 2 := by
      dsimp only [f]
      have hid := Real.sin_sq_add_cos_sq (Real.pi * s / 2)
      have hcos2 : 1 - Real.sin (Real.pi * s / 2) ^ 2 = Real.cos (Real.pi * s / 2) ^ 2 := by
        linarith
      rw [hcos2]
      ring
    have hsqrt : Real.sqrt (f s * (1 - f s)) =
        Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2) := by
      rw [hprod, Real.sqrt_sq hsc_pos.le]
    dsimp only [Function.comp_def, g, f']
    rw [hsqrt]
    field_simp [hsc_pos.ne']
  exact intervalIntegral.integral_congr_ae hae

theorem integral_firstOrderDensityLimit_eq (w : BridgeWalk) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2), firstOrderDensityLimit w x =
      ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral u (w.t k) := by
  let z_u : ℝ := Real.sin (Real.pi * u / 2) ^ 2
  have hz0 : 0 ≤ z_u := sq_nonneg _
  have hz1 : z_u ≤ 1 := Real.sin_sq_le_one _
  have hint_eq : ∀ x, firstOrderDensityLimit w x =
      ∑ k : Fin (w.n + 1), (walkSlopeDiff w k / Real.pi) *
        ((Real.sqrt (x * (1 - x)))⁻¹ * Real.log |x - zerothPrevertex w k|) := fun x => by
    rw [firstOrderDensityLimit_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hint_eq]
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin (w.n + 1))),
      IntervalIntegrable (fun x : ℝ => (walkSlopeDiff w k / Real.pi) *
        ((Real.sqrt (x * (1 - x)))⁻¹ * Real.log |x - zerothPrevertex w k|)) volume 0 z_u := by
    intro k _
    refine ((intervalIntegrable_invSqrt_mul_log (zerothPrevertex w k)
      (zerothPrevertex_mem_Icc w k)).mono_set ?_).const_mul _
    rw [uIcc_of_le hz0, uIcc_of_le zero_le_one]
    exact fun x hx => ⟨hx.1, hx.2.trans hz1⟩
  rw [intervalIntegral_finset_sum' Finset.univ _ hint_k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  simp only [zerothPrevertex_def]
  rw [intervalIntegral_invSqrt_log_eq_pi_logSinKernel u (w.t k) hu
    ⟨w.t_nonneg k, w.t_le_one k⟩]
  field_simp [Real.pi_ne_zero]

/-! ## Section 2: Pointwise Convergence and Uniform Excision Limits -/

private lemma tendsto_sum_univ {ι : Type*} (s : Finset ι) {α : Type*} {l : Filter α}
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_mul_rpow_third_zero {α : Type*} {l : Filter α}
    (C : ℝ) {g : α → ℝ} (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x => C * (g x) ^ (1 / 3 : ℝ)) l (𝓝 0) := by
  have hcr : Continuous (fun y : ℝ => y ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by positivity : 0 ≤ (1 / 3 : ℝ))
  have h0 : C * (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := by
    rw [Real.zero_rpow (by norm_num), mul_zero]
  rw [← h0]
  exact tendsto_const_nhds.mul (hcr.continuousAt.tendsto.comp hg)

private lemma tendsto_stripPrevertex_scale (w : BridgeWalk) (k : Fin (w.n + 1)) :
    Tendsto (fun β : ℝ => stripPrevertex (scaleWalk w β) k)
      (𝓝 0) (𝓝 (zerothPrevertex w k)) := by
  obtain ⟨β₀, hβ0, M, hM, hbd⟩ := exists_smallBeta_isBigO_bound w
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min β₀ (ε / (M + 1))
  have hδ : 0 < δ := lt_min hβ0.1 (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with β hβ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hβ
  have hβ0_le : |β| ≤ β₀ := hβ.le.trans (min_le_left _ _)
  have hzk := (hbd β hβ0_le).2 k
  rw [Real.dist_eq]
  calc |stripPrevertex (scaleWalk w β) k - zerothPrevertex w k|
      ≤ M * |β| := hzk
    _ ≤ M * δ := mul_le_mul_of_nonneg_left hβ.le hM
    _ < (M + 1) * (ε / (M + 1)) := by
        have hδle : δ ≤ ε / (M + 1) := min_le_right _ _
        nlinarith [div_pos hε (by linarith : 0 < M + 1)]
    _ = ε := by field_simp [(by linarith : (0 : ℝ) < M + 1).ne']

private lemma turningExponent_scale_zero (w : BridgeWalk) (k : Fin (w.n + 1)) :
    turningExponent (scaleWalk w 0) k = zerothTurningExp w.n k := by
  have hle : |turningExponent (scaleWalk w 0) k - zerothTurningExp w.n k| ≤
      (2 / Real.pi) * walkSlopeBound w * |0| := abs_turningExponent_scale_sub_le w 0 k
  rw [abs_zero, mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private lemma tendsto_turningExponent_sub_div_beta (w : BridgeWalk) (k : Fin (w.n + 1)) :
    Tendsto (fun β : ℝ => (turningExponent (scaleWalk w β) k - zerothTurningExp w.n k) / β)
      (𝓝[≠] 0) (𝓝 (walkSlopeDiff w k / Real.pi)) := by
  have hderiv := (hasDerivAt_turningExponent_scale w k).tendsto_slope_zero
  refine hderiv.congr fun β => ?_
  rw [zero_add, turningExponent_scale_zero, smul_eq_mul, inv_mul_eq_div]

theorem tendsto_stripDensity_sub_invSqrt_div_beta (w : BridgeWalk) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_ne : ∀ k : Fin (w.n + 1), x ≠ zerothPrevertex w k) :
    Tendsto (fun β : ℝ =>
        (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹) / β)
      (𝓝[≠] 0) (𝓝 (firstOrderDensityLimit w x)) := by
  let u : ℝ → ℝ := fun β =>
    ∑ k : Fin (w.n + 1),
      (turningExponent (scaleWalk w β) k - zerothTurningExp w.n k) *
        Real.log |x - stripPrevertex (scaleWalk w β) k|
  have hu_div : Tendsto (fun β : ℝ => u β / β) (𝓝[≠] 0)
      (𝓝 (∑ k : Fin (w.n + 1), (walkSlopeDiff w k / Real.pi) *
        Real.log |x - zerothPrevertex w k|)) := by
    have hsum_eq : (fun β : ℝ => u β / β) = fun β =>
        ∑ k : Fin (w.n + 1),
          ((turningExponent (scaleWalk w β) k - zerothTurningExp w.n k) / β) *
            Real.log |x - stripPrevertex (scaleWalk w β) k| := by
      ext β
      dsimp only [u]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]
    refine tendsto_sum_univ Finset.univ _ _ fun k _ => ?_
    have h1 := tendsto_turningExponent_sub_div_beta w k
    have h2_lim : ContinuousAt (fun z : ℝ => Real.log |x - z|) (zerothPrevertex w k) := by
      refine ContinuousAt.log ?_ ?_
      · exact (continuous_const.sub continuous_id).abs.continuousAt
      · exact abs_ne_zero.mpr (sub_ne_zero.mpr (hx_ne k))
    have h2 : Tendsto (fun β : ℝ => Real.log |x - stripPrevertex (scaleWalk w β) k|)
        (𝓝[≠] 0) (𝓝 (Real.log |x - zerothPrevertex w k|)) :=
      (h2_lim.tendsto.comp (tendsto_stripPrevertex_scale w k)).mono_left nhdsWithin_le_nhds
    exact h1.mul h2
  have hu_zero : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
    have hmul : (fun β : ℝ => (u β / β) * β) =ᶠ[𝓝[≠] 0] u := by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      exact div_mul_cancel₀ _ hβ
    have ht := hu_div.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at ht
    exact ht.congr' hmul
  have hdslope : Tendsto (fun β : ℝ => dslope Real.exp 0 (u β)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (dslope Real.exp 0) 0 :=
      continuousAt_dslope_same.mpr Real.differentiableAt_exp
    have hval : dslope Real.exp 0 0 = 1 := by simp [dslope_same]
    rw [← hval]
    exact hcont.tendsto.comp hu_zero
  have hne_ev : ∀ᶠ β in 𝓝[≠] 0, ∀ k : Fin (w.n + 1), x ≠ stripPrevertex (scaleWalk w β) k := by
    rw [eventually_all]
    intro k
    have hdist : 0 < |x - zerothPrevertex w k| := abs_pos.mpr (sub_ne_zero.mpr (hx_ne k))
    have hconv : Tendsto (fun β : ℝ => stripPrevertex (scaleWalk w β) k) (𝓝[≠] 0)
        (𝓝 (zerothPrevertex w k)) :=
      (tendsto_stripPrevertex_scale w k).mono_left nhdsWithin_le_nhds
    rw [Metric.tendsto_nhds] at hconv
    filter_upwards [hconv |x - zerothPrevertex w k| hdist] with β hβ heq
    rw [heq, Real.dist_eq, abs_sub_comm] at hβ
    exact lt_irrefl _ hβ
  have hev_eq : (fun β : ℝ =>
      (Real.sqrt (x * (1 - x)))⁻¹ * dslope Real.exp 0 (u β) * (u β / β)) =ᶠ[𝓝[≠] 0]
      fun β : ℝ => (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹) / β := by
    filter_upwards [hne_ev] with β hβ
    rw [stripDensity_eq_invSqrt_mul_exp w β hx hβ]
    have hds := sub_smul_dslope Real.exp (0 : ℝ) (u β)
    rw [sub_zero, Real.exp_zero, smul_eq_mul] at hds
    calc (Real.sqrt (x * (1 - x)))⁻¹ * dslope Real.exp 0 (u β) * (u β / β)
        = (Real.sqrt (x * (1 - x)))⁻¹ * (u β * dslope Real.exp 0 (u β)) / β := by ring
      _ = (Real.sqrt (x * (1 - x)))⁻¹ * (Real.exp (u β) - 1) / β := by rw [hds]
      _ = ((Real.sqrt (x * (1 - x)))⁻¹ * Real.exp (u β) - (Real.sqrt (x * (1 - x)))⁻¹) / β := by
          ring
  have hlim : Tendsto (fun β : ℝ =>
      (Real.sqrt (x * (1 - x)))⁻¹ * dslope Real.exp 0 (u β) * (u β / β))
      (𝓝[≠] 0) (𝓝 (firstOrderDensityLimit w x)) := by
    rw [firstOrderDensityLimit_def]
    simpa only [mul_one] using ((tendsto_const_nhds.mul hdslope).mul hu_div)
  exact hlim.congr' hev_eq

private def goodSet (w : BridgeWalk) (u r : ℝ) : Set ℝ :=
  {x ∈ Ioc (0 : ℝ) (Real.sin (Real.pi * u / 2) ^ 2) |
    r ≤ x ∧ r ≤ 1 - x ∧ ∀ k : Fin (w.n + 1), r ≤ |x - zerothPrevertex w k|}

private lemma measurableSet_goodSet (w : BridgeWalk) (u r : ℝ) :
    MeasurableSet (goodSet w u r) := by
  have heq : goodSet w u r =
      Ioc (0 : ℝ) (Real.sin (Real.pi * u / 2) ^ 2) ∩
        (Ici r ∩ {x : ℝ | r ≤ 1 - x} ∩
          ⋂ k : Fin (w.n + 1), {x : ℝ | r ≤ |x - zerothPrevertex w k|}) := by
    ext x
    simp [goodSet, and_assoc]
  rw [heq]
  refine measurableSet_Ioc.inter ((measurableSet_Ici.inter ?_).inter ?_)
  · exact measurableSet_le measurable_const (measurable_const.sub measurable_id)
  · refine MeasurableSet.iInter fun k => ?_
    exact measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable

private lemma indicator_intervalIntegrable {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
  exact hf.indicator hs

private lemma integral_goodSet_limit_tendsto (w : BridgeWalk) {u : ℝ} (_hu : u ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun r : ℝ =>
        ∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2),
          (goodSet w u r).indicator (firstOrderDensityLimit w) x)
      (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2), firstOrderDensityLimit w x)) := by
  let z_u : ℝ := Real.sin (Real.pi * u / 2) ^ 2
  have hz0 : 0 ≤ z_u := sq_nonneg _
  have hz1 : z_u ≤ 1 := Real.sin_sq_le_one _
  have hL_int : IntervalIntegrable (firstOrderDensityLimit w) volume 0 z_u := by
    refine (intervalIntegrable_firstOrderDensityLimit w).mono_set ?_
    rw [uIcc_of_le hz0, uIcc_of_le zero_le_one]
    exact fun x hx => ⟨hx.1, hx.2.trans hz1⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => |firstOrderDensityLimit w x|) ?_ ?_ hL_int.abs ?_
  · refine Eventually.of_forall fun r => ?_
    change AEStronglyMeasurable ((goodSet w u r).indicator (firstOrderDensityLimit w))
      (volume.restrict (uIoc 0 z_u))
    rw [uIoc_of_le hz0]
    exact (indicator_intervalIntegrable hz0 hL_int
      (measurableSet_goodSet w u r)).1.aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x _ => ?_
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ goodSet w u r
    · simp [hx]
    · simp [hx, abs_nonneg]
  · let bad : Set ℝ := {0, 1, z_u} ∪ range (zerothPrevertex w)
    have hbad_fin : bad.Finite :=
      ((Set.finite_singleton 0).union ((Set.finite_singleton 1).union
        (Set.finite_singleton z_u))).union (Set.finite_range _)
    have hbad_ae : ∀ᵐ x ∂volume, x ∉ bad := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact hbad_fin.measure_zero volume
    filter_upwards [hbad_ae] with x hnx hxI
    rw [uIoc_of_le hz0] at hxI
    have hx_ne1 : x ≠ 1 := fun h => hnx (by simp [bad, h])
    have hx_nek : ∀ k : Fin (w.n + 1), x ≠ zerothPrevertex w k :=
      fun k h => hnx (Or.inr ⟨k, h.symm⟩)
    have hx1 : x < 1 := lt_of_le_of_ne (hxI.2.trans hz1) hx_ne1
    let d_k : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin (w.n + 1) => |x - zerothPrevertex w k|)
    have hd_k_pos : 0 < d_k := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact abs_pos.mpr (sub_ne_zero.mpr (hx_nek k))
    let r₀ : ℝ := min x (min (1 - x) d_k)
    have hr₀_pos : 0 < r₀ := lt_min hxI.1 (lt_min (sub_pos.mpr hx1) hd_k_pos)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (goodSet w u r).indicator (firstOrderDensityLimit w) x =
          firstOrderDensityLimit w x := by
      have hmem : Ioo (0 : ℝ) r₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr₀_pos
      filter_upwards [hmem] with r hr
      have hx_good : x ∈ goodSet w u r := by
        refine ⟨hxI, ?_, ?_, fun k => ?_⟩
        · exact hr.2.le.trans (min_le_left _ _)
        · exact hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        · calc r ≤ r₀ := hr.2.le
            _ ≤ d_k := (min_le_right _ _).trans (min_le_right _ _)
            _ ≤ |x - zerothPrevertex w k| := Finset.inf'_le _ (Finset.mem_univ k)
      simp [hx_good]
    exact tendsto_const_nhds.congr' (hev.mono fun r h => h.symm)

private lemma integral_indicator_Ioc_le {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (_hc0 : 0 ≤ c) (hcd : c ≤ d) (_hd1 : d ≤ 1) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume 0 1) (hsub : Ioc c d ⊆ Ioc 0 1)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∫ x in a..b, (Ioc c d).indicator f x ≤ ∫ x in c..d, f x := by
  have hind_int : IntervalIntegrable ((Ioc c d).indicator f) volume 0 1 :=
    indicator_intervalIntegrable zero_le_one hf_int measurableSet_Ioc
  have hle1 : ∫ x in a..b, (Ioc c d).indicator f x ≤
      ∫ x in (0 : ℝ)..1, (Ioc c d).indicator f x := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_mono_set hind_int.1 ?_ ?_
    · exact Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => hf_nonneg _) x
    · exact Eventually.of_forall fun x hx => by
        rw [Set.mem_Ioc] at hx ⊢
        exact ⟨ha0.trans_lt hx.1, hx.2.trans hb1⟩
  have heq : ∫ x in (0 : ℝ)..1, (Ioc c d).indicator f x = ∫ x in c..d, f x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hcd]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  exact hle1.trans_eq heq

private lemma integral_Ioc_sub_invSqrt_le {w : BridgeWalk} {z_u β M₁ r c d : ℝ}
    (hz0 : 0 ≤ z_u) (hz1 : z_u ≤ 1) (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1)
    (hsub : Ioc c d ⊆ Ioc 0 1) (hlen : d - c ≤ min (2 * r) 1) (hM1_nn : 0 ≤ M₁)
    (hI : ∫ x in c..d, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| ≤
      M₁ * |β| * (d - c) ^ (1 / 3 : ℝ))
    (hg_int01 : IntervalIntegrable
      (fun y => |stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹|) volume 0 1) :
    ∫ x in (0 : ℝ)..z_u,
      (Ioc c d).indicator
        (fun y => |stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹|) x ≤
      M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) := by
  have hle := integral_indicator_Ioc_le hz0 hc0 hcd hd1 (fun _ => abs_nonneg _)
    hg_int01 hsub le_rfl hz1
  calc ∫ x in (0 : ℝ)..z_u, (Ioc c d).indicator _ x
      ≤ ∫ x in c..d, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| := hle
    _ ≤ M₁ * |β| * (d - c) ^ (1 / 3 : ℝ) := hI
    _ ≤ M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM1_nn (abs_nonneg β))
        exact Real.rpow_le_rpow (sub_nonneg.mpr hcd) hlen (by norm_num)

private lemma integral_badSet_bound (w : BridgeWalk) {u : ℝ} (_hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ M_bad : ℝ, 0 ≤ M_bad ∧ ∀ {r β : ℝ}, 0 < r → |β| ≤ smallBetaRadius w → β ≠ 0 →
      |∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2),
          (goodSet w u r)ᶜ.indicator (fun y =>
            (stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹) / β) x| ≤
        M_bad * (min (2 * r) 1) ^ (1 / 3 : ℝ) := by
  obtain ⟨M₁, _, hM1_nonneg, _, hI⟩ := integral_stripDensity_sub_invSqrt_le w
  refine ⟨((w.n : ℝ) + 3) * M₁, by positivity, ?_⟩
  intro r β hr0 hβ_rad hβ_ne
  let z_u : ℝ := Real.sin (Real.pi * u / 2) ^ 2
  have hz0 : 0 ≤ z_u := sq_nonneg _
  have hz1 : z_u ≤ 1 := Real.sin_sq_le_one _
  let g_abs : ℝ → ℝ := fun y =>
    |stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹|
  have hg_int01 : IntervalIntegrable g_abs volume 0 1 :=
    ((intervalIntegrable_stripDensity (scaleWalk w β) 0 1).sub intervalIntegrable_invSqrt_01).abs
  let g_div : ℝ → ℝ := fun y =>
    (stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹) / β
  have hnorm_le : |∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_div x| ≤
      (∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_abs x) / |β| := by
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := (goodSet w u r)ᶜ.indicator g_div) (a := 0) (b := z_u) hz0
    have hind_abs : (fun x => |(goodSet w u r)ᶜ.indicator g_div x|) =
        fun x => |β|⁻¹ * (goodSet w u r)ᶜ.indicator g_abs x := by
      ext x
      by_cases hx : x ∈ (goodSet w u r)ᶜ
      · simp [hx, g_div, g_abs, div_eq_inv_mul]
      · simp [hx]
    rw [hind_abs, intervalIntegral.integral_const_mul, inv_mul_eq_div] at habs
    exact habs
  let c0 : ℝ := 0
  let d0 : ℝ := min r 1
  let c1 : ℝ := max 0 (1 - r)
  let d1 : ℝ := 1
  let ck : Fin (w.n + 1) → ℝ := fun k => max 0 (zerothPrevertex w k - r)
  let dk : Fin (w.n + 1) → ℝ := fun k => min 1 (zerothPrevertex w k + r)
  have hcov : ∀ x ∈ Ioc (0 : ℝ) z_u,
      (goodSet w u r)ᶜ.indicator g_abs x ≤
        (Ioc c0 d0).indicator g_abs x + (Ioc c1 d1).indicator g_abs x +
          ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x := by
    intro x hx
    by_cases hgood : x ∈ goodSet w u r
    · have hnot : x ∉ (goodSet w u r)ᶜ := fun h => h hgood
      rw [Set.indicator_of_notMem hnot]
      refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun k _ => ?_)
      all_goals exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    · rw [Set.indicator_of_mem hgood]
      have hx_le1 : x ≤ 1 := hx.2.trans hz1
      have hor : x < r ∨ 1 - x < r ∨ ∃ k : Fin (w.n + 1), |x - zerothPrevertex w k| < r := by
        by_contra hcon
        push Not at hcon
        exact hgood ⟨hx, hcon.1, hcon.2.1, hcon.2.2⟩
      have hterm0 : 0 ≤ (Ioc c0 d0).indicator g_abs x :=
        Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
      have hterm1 : 0 ≤ (Ioc c1 d1).indicator g_abs x :=
        Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
      have htermk : ∀ k : Fin (w.n + 1), 0 ≤ (Ioc (ck k) (dk k)).indicator g_abs x :=
        fun k => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
      have hsum_nn : 0 ≤ ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x :=
        Finset.sum_nonneg fun k _ => htermk k
      rcases hor with hxr | h1xr | ⟨k, hkr⟩
      · have hmem : x ∈ Ioc c0 d0 := ⟨hx.1, le_min hxr.le hx_le1⟩
        rw [Set.indicator_of_mem hmem]
        linarith
      · have hmem : x ∈ Ioc c1 d1 := ⟨max_lt hx.1 (by linarith), hx_le1⟩
        rw [Set.indicator_of_mem hmem]
        linarith
      · have hlt : |x - zerothPrevertex w k| < r := hkr
        rw [abs_sub_lt_iff] at hlt
        have hmem : x ∈ Ioc (ck k) (dk k) :=
          ⟨max_lt hx.1 (by linarith [hlt.2]), le_min hx_le1 (by linarith [hlt.1])⟩
        have hsingle : g_abs x ≤
            ∑ j : Fin (w.n + 1), (Ioc (ck j) (dk j)).indicator g_abs x := by
          calc g_abs x = (Ioc (ck k) (dk k)).indicator g_abs x :=
                (Set.indicator_of_mem hmem _).symm
            _ ≤ _ := Finset.single_le_sum (fun j _ => htermk j) (Finset.mem_univ k)
        linarith
  have hcomp_abs : IntervalIntegrable ((goodSet w u r)ᶜ.indicator g_abs) volume 0 z_u := by
    have h01 : IntervalIntegrable g_abs volume 0 z_u := by
      refine hg_int01.mono_set ?_
      rw [uIcc_of_le hz0, uIcc_of_le zero_le_one]
      exact fun x hx => ⟨hx.1, hx.2.trans hz1⟩
    exact indicator_intervalIntegrable hz0 h01 (measurableSet_goodSet w u r).compl
  have hind_int_sub : ∀ {c d : ℝ},
      IntervalIntegrable ((Ioc c d).indicator g_abs) volume 0 z_u := by
    intro c d
    refine (indicator_intervalIntegrable zero_le_one hg_int01 measurableSet_Ioc).mono_set ?_
    rw [uIcc_of_le hz0, uIcc_of_le zero_le_one]
    exact fun x hx => ⟨hx.1, hx.2.trans hz1⟩
  have hindk_int : ∀ k ∈ (Finset.univ : Finset (Fin (w.n + 1))),
      IntervalIntegrable ((Ioc (ck k) (dk k)).indicator g_abs) volume 0 z_u := fun k _ =>
    hind_int_sub
  have hrhs_int : IntervalIntegrable (fun x =>
      (Ioc c0 d0).indicator g_abs x + (Ioc c1 d1).indicator g_abs x +
        ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x) volume 0 z_u := by
    refine (hind_int_sub.add hind_int_sub).add ?_
    have heq : (fun x => ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x) =
        ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs := by
      ext x; simp
    rw [heq]
    exact IntervalIntegrable.sum _ hindk_int
  have hmono : ∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_abs x ≤
      ∫ x in (0 : ℝ)..z_u,
        ((Ioc c0 d0).indicator g_abs x + (Ioc c1 d1).indicator g_abs x +
          ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x) := by
    rw [intervalIntegral.integral_of_le hz0, intervalIntegral.integral_of_le hz0]
    exact MeasureTheory.setIntegral_mono_on hcomp_abs.1 hrhs_int.1 measurableSet_Ioc hcov
  have hsum_split : ∫ x in (0 : ℝ)..z_u,
        ((Ioc c0 d0).indicator g_abs x + (Ioc c1 d1).indicator g_abs x +
          ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x) =
      (∫ x in (0 : ℝ)..z_u, (Ioc c0 d0).indicator g_abs x) +
      (∫ x in (0 : ℝ)..z_u, (Ioc c1 d1).indicator g_abs x) +
      ∑ k : Fin (w.n + 1), ∫ x in (0 : ℝ)..z_u, (Ioc (ck k) (dk k)).indicator g_abs x := by
    have hsum_f : IntervalIntegrable (fun x =>
        ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x) volume 0 z_u := by
      have heq : (fun x => ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x) =
          ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs := by
        ext x; simp
      rw [heq]
      exact IntervalIntegrable.sum _ hindk_int
    rw [intervalIntegral.integral_add (hind_int_sub.add hind_int_sub) hsum_f,
      intervalIntegral.integral_add hind_int_sub hind_int_sub,
      intervalIntegral_finset_sum' Finset.univ _ hindk_int]
  have hb0 : ∫ x in (0 : ℝ)..z_u, (Ioc c0 d0).indicator g_abs x ≤
      M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) := by
    have hc0d0 : c0 ≤ d0 := le_min hr0.le zero_le_one
    have hd01 : d0 ≤ 1 := min_le_right _ _
    exact integral_Ioc_sub_invSqrt_le hz0 hz1 le_rfl hc0d0 hd01
      (fun x hx => ⟨hx.1, hx.2.trans hd01⟩)
      (by dsimp [c0, d0]; rw [sub_zero]; exact le_min ((min_le_left _ _).trans (by linarith)) hd01)
      hM1_nonneg (hI β hβ_rad c0 d0 le_rfl hc0d0 hd01).1 hg_int01
  have hb1 : ∫ x in (0 : ℝ)..z_u, (Ioc c1 d1).indicator g_abs x ≤
      M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) := by
    have hc10 : 0 ≤ c1 := le_max_left _ _
    have hc1d1 : c1 ≤ d1 := max_le zero_le_one (by linarith)
    have hlen1 : d1 - c1 ≤ min (2 * r) 1 := by
      dsimp only [c1, d1]
      have h1 : 1 - max (0 : ℝ) (1 - r) ≤ 2 * r := by linarith [le_max_right (0 : ℝ) (1 - r)]
      have h2 : 1 - max (0 : ℝ) (1 - r) ≤ 1 := by linarith [le_max_left (0 : ℝ) (1 - r)]
      exact le_min h1 h2
    exact integral_Ioc_sub_invSqrt_le hz0 hz1 hc10 hc1d1 le_rfl
      (fun x hx => ⟨hc10.trans_lt hx.1, hx.2⟩) hlen1
      hM1_nonneg (hI β hβ_rad c1 d1 hc10 hc1d1 le_rfl).1 hg_int01
  have hbk : ∀ k : Fin (w.n + 1),
      ∫ x in (0 : ℝ)..z_u, (Ioc (ck k) (dk k)).indicator g_abs x ≤
        M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) := fun k => by
    have hzk := zerothPrevertex_mem_Icc w k
    have hck0 : 0 ≤ ck k := le_max_left _ _
    have hdk1 : dk k ≤ 1 := min_le_left _ _
    have hckdk : ck k ≤ dk k :=
      max_le (le_min zero_le_one (by linarith [hzk.1]))
        (le_min (by linarith [hzk.2]) (by linarith))
    have hlen : dk k - ck k ≤ min (2 * r) 1 := by
      dsimp only [ck, dk]
      have ha1 : min (1 : ℝ) (zerothPrevertex w k + r) ≤ zerothPrevertex w k + r :=
        min_le_right _ _
      have ha2 : zerothPrevertex w k - r ≤ max (0 : ℝ) (zerothPrevertex w k - r) :=
        le_max_right _ _
      exact le_min (by linarith) (by linarith [hdk1, hck0])
    exact integral_Ioc_sub_invSqrt_le hz0 hz1 hck0 hckdk hdk1
      (fun x hx => ⟨hck0.trans_lt hx.1, hx.2.trans hdk1⟩) hlen hM1_nonneg
      (hI β hβ_rad (ck k) (dk k) hck0 hckdk hdk1).1 hg_int01
  have htot : ∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_abs x ≤
      (((w.n : ℝ) + 3) * M₁ * (min (2 * r) 1) ^ (1 / 3 : ℝ)) * |β| := by
    have hsum_k : ∑ k : Fin (w.n + 1),
        ∫ x in (0 : ℝ)..z_u, (Ioc (ck k) (dk k)).indicator g_abs x ≤
        ((w.n : ℝ) + 1) * (M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ)) := by
      calc ∑ k : Fin (w.n + 1),
            ∫ x in (0 : ℝ)..z_u, (Ioc (ck k) (dk k)).indicator g_abs x
          ≤ ∑ _k : Fin (w.n + 1), M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) :=
            Finset.sum_le_sum fun k _ => hbk k
        _ = ((w.n : ℝ) + 1) * (M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ)) := by
            simp [Finset.sum_const, Finset.card_univ]
    calc ∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_abs x
        ≤ ∫ x in (0 : ℝ)..z_u,
            ((Ioc c0 d0).indicator g_abs x + (Ioc c1 d1).indicator g_abs x +
              ∑ k : Fin (w.n + 1), (Ioc (ck k) (dk k)).indicator g_abs x) := hmono
      _ = (∫ x in (0 : ℝ)..z_u, (Ioc c0 d0).indicator g_abs x) +
            (∫ x in (0 : ℝ)..z_u, (Ioc c1 d1).indicator g_abs x) +
            ∑ k : Fin (w.n + 1), ∫ x in (0 : ℝ)..z_u, (Ioc (ck k) (dk k)).indicator g_abs x :=
          hsum_split
      _ ≤ M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) + M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ) +
            ((w.n : ℝ) + 1) * (M₁ * |β| * (min (2 * r) 1) ^ (1 / 3 : ℝ)) :=
          add_le_add (add_le_add hb0 hb1) hsum_k
      _ = (((w.n : ℝ) + 3) * M₁ * (min (2 * r) 1) ^ (1 / 3 : ℝ)) * |β| := by ring
  calc |∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_div x|
      ≤ (∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_abs x) / |β| := hnorm_le
    _ ≤ ((((w.n : ℝ) + 3) * M₁ * (min (2 * r) 1) ^ (1 / 3 : ℝ)) * |β|) / |β| :=
        div_le_div_of_nonneg_right htot (abs_nonneg β)
    _ = ((w.n : ℝ) + 3) * M₁ * (min (2 * r) 1) ^ (1 / 3 : ℝ) := by
        rw [mul_div_cancel_right₀ _ (abs_ne_zero.mpr hβ_ne)]

private lemma integral_goodSet_beta_tendsto (w : BridgeWalk) {u r : ℝ}
    (_hu : u ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    Tendsto (fun β : ℝ =>
        ∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2),
          (goodSet w u r).indicator (fun y =>
            (stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹) / β) x)
      (𝓝[≠] 0)
      (𝓝 (∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2),
        (goodSet w u r).indicator (firstOrderDensityLimit w) x)) := by
  let z_u : ℝ := Real.sin (Real.pi * u / 2) ^ 2
  have hz0 : 0 ≤ z_u := sq_nonneg _
  have hz1 : z_u ≤ 1 := Real.sin_sq_le_one _
  obtain ⟨β₀, hβ0, M, hM, hbd⟩ := exists_smallBeta_isBigO_bound w
  let δ : ℝ := min β₀ (r / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min hβ0.1 (div_pos hr (by linarith))
  let L_log : ℝ := -Real.log (min (r / 2) 1)
  have hr2_pos : 0 < min (r / 2) 1 := lt_min (half_pos hr) zero_lt_one
  have hL_nonneg : 0 ≤ L_log :=
    neg_nonneg.mpr (Real.log_nonpos hr2_pos.le (min_le_right _ _))
  let C₁ : ℝ := ((w.n : ℝ) + 1) * ((2 / Real.pi) * walkSlopeBound w) * L_log
  have hC1_nonneg : 0 ≤ C₁ := by
    have hS := walkSlopeBound_nonneg w
    have hpi := Real.pi_pos.le
    positivity
  let B_r : ℝ := r⁻¹ * C₁ * Real.exp (C₁ * δ)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B_r)
    ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun β => ?_
    have h01 : IntervalIntegrable (fun y =>
        (stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹) / β) volume 0 1 :=
      ((intervalIntegrable_stripDensity (scaleWalk w β) 0 1).sub
        intervalIntegrable_invSqrt_01).div_const β
    have h0z : IntervalIntegrable (fun y =>
        (stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹) / β) volume 0 z_u := by
      refine h01.mono_set ?_
      rw [uIcc_of_le hz0, uIcc_of_le zero_le_one]
      exact fun x hx => ⟨hx.1, hx.2.trans hz1⟩
    change AEStronglyMeasurable ((goodSet w u r).indicator _) (volume.restrict (uIoc 0 z_u))
    rw [uIoc_of_le hz0]
    exact (indicator_intervalIntegrable hz0 h0z
      (measurableSet_goodSet w u r)).1.aestronglyMeasurable
  · have hmem : (Metric.ball (0 : ℝ) δ ∩ ({(0 : ℝ)}ᶜ)) ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) self_mem_nhdsWithin
    filter_upwards [hmem] with β hβ
    rcases hβ with ⟨hβ_ball, hβ_ne⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hβ_ball
    have hβ_lt : |β| < δ := hβ_ball
    have hβ0_le : |β| ≤ β₀ := hβ_lt.le.trans (min_le_left _ _)
    have hMβ : M * |β| ≤ r / 2 := by
      have h1 : |β| ≤ r / (2 * (M + 1)) := hβ_lt.le.trans (min_le_right _ _)
      calc M * |β| ≤ (M + 1) * (r / (2 * (M + 1))) :=
            mul_le_mul (by linarith) h1 (abs_nonneg β) (by positivity)
        _ = r / 2 := by field_simp [(by linarith : (0 : ℝ) < M + 1).ne']
    refine Eventually.of_forall fun x _ => ?_
    by_cases hx : x ∈ goodSet w u r
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      have hx0 : 0 < x := lt_of_lt_of_le hr hx.2.1
      have hx1 : x < 1 := by linarith [hx.2.2.1]
      have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hdist_k : ∀ k : Fin (w.n + 1), r / 2 ≤ |x - stripPrevertex (scaleWalk w β) k| :=
        fun k => by
          have hzk := (hbd β hβ0_le).2 k
          have htri := abs_sub_abs_le_abs_sub (x - zerothPrevertex w k)
            (x - stripPrevertex (scaleWalk w β) k)
          have heq : (x - zerothPrevertex w k) - (x - stripPrevertex (scaleWalk w β) k) =
              stripPrevertex (scaleWalk w β) k - zerothPrevertex w k := by ring
          rw [heq] at htri
          linarith [hx.2.2.2 k]
      have hx_ne : ∀ k : Fin (w.n + 1), x ≠ stripPrevertex (scaleWalk w β) k := fun k heq => by
        have hd := hdist_k k
        rw [heq, sub_self, abs_zero] at hd
        linarith
      rw [stripDensity_eq_invSqrt_mul_exp w β hx_Ioo hx_ne]
      let u_sum : ℝ := ∑ k : Fin (w.n + 1),
        (turningExponent (scaleWalk w β) k - zerothTurningExp w.n k) *
          Real.log |x - stripPrevertex (scaleWalk w β) k|
      have hu_bound : |u_sum| ≤ C₁ * |β| := by
        have hterm : ∀ k : Fin (w.n + 1),
            |(turningExponent (scaleWalk w β) k - zerothTurningExp w.n k) *
              Real.log (|x - stripPrevertex (scaleWalk w β) k|)| ≤
              ((2 / Real.pi) * walkSlopeBound w) * L_log * |β| := fun k => by
          have hdist := hdist_k k
          have hzk_mem := stripPrevertex_mem_Icc (scaleWalk w β) k
          have hle1 : |x - stripPrevertex (scaleWalk w β) k| ≤ 1 :=
            abs_sub_le_iff.mpr ⟨by linarith [hx1, hzk_mem.1], by linarith [hx0, hzk_mem.2]⟩
          have hmin_le : min (r / 2) 1 ≤ |x - stripPrevertex (scaleWalk w β) k| :=
            (min_le_left _ _).trans hdist
          have hlog_le : |Real.log (|x - stripPrevertex (scaleWalk w β) k|)| ≤ L_log := by
            rw [← abs_neg (Real.log (|x - stripPrevertex (scaleWalk w β) k|)),
              abs_of_nonneg (neg_nonneg.mpr
                (Real.log_nonpos (lt_of_lt_of_le (half_pos hr) hdist).le hle1))]
            exact neg_le_neg (Real.log_le_log hr2_pos hmin_le)
          rw [abs_mul]
          calc |turningExponent (scaleWalk w β) k - zerothTurningExp w.n k| *
                |Real.log (|x - stripPrevertex (scaleWalk w β) k|)|
              ≤ ((2 / Real.pi) * walkSlopeBound w * |β|) * L_log :=
                mul_le_mul (abs_turningExponent_scale_sub_le w β k) hlog_le (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
                    (walkSlopeBound_nonneg w)) (abs_nonneg β))
            _ = ((2 / Real.pi) * walkSlopeBound w) * L_log * |β| := by ring
        calc |u_sum|
            ≤ ∑ k : Fin (w.n + 1),
                |(turningExponent (scaleWalk w β) k - zerothTurningExp w.n k) *
                  Real.log (|x - stripPrevertex (scaleWalk w β) k|)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin (w.n + 1), ((2 / Real.pi) * walkSlopeBound w) * L_log * |β| :=
              Finset.sum_le_sum fun k _ => hterm k
          _ = C₁ * |β| := by simp [Finset.sum_const, Finset.card_univ, C₁]; ring
      have hsqrt_ge : r ≤ Real.sqrt (x * (1 - x)) := by
        rw [← Real.sqrt_sq hr.le]
        exact Real.sqrt_le_sqrt (by nlinarith [hx.2.1, hx.2.2.1])
      have hinv_le : (Real.sqrt (x * (1 - x)))⁻¹ ≤ r⁻¹ := inv_anti₀ hr hsqrt_ge
      have hexp_le : |Real.exp u_sum - 1| ≤ C₁ * |β| * Real.exp (C₁ * δ) := by
        have h1 : |Real.exp u_sum - 1| ≤ |u_sum| * Real.exp |u_sum| := by
          have hmv : ∃ c ∈ Set.Icc (min 0 u_sum) (max 0 u_sum),
              Real.exp u_sum - 1 = Real.exp c * (u_sum - 0) := by
            rcases le_total 0 u_sum with h0u | hu0
            · rw [min_eq_left h0u, max_eq_right h0u]
              rcases eq_or_lt_of_le h0u with h0eq | h0u'
              · rw [← h0eq]; exact ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩
              · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp h0u'
                  Real.continuous_exp.continuousOn (fun y _ => Real.hasDerivAt_exp y)
                rw [Real.exp_zero, sub_zero, eq_div_iff h0u'.ne'] at hce
                exact ⟨c, ⟨hc.1.le, hc.2.le⟩, by simpa [mul_comm] using hce.symm⟩
            · rw [min_eq_right hu0, max_eq_left hu0]
              rcases eq_or_lt_of_le hu0 with hu0eq | hu0'
              · rw [hu0eq]; exact ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩
              · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu0'
                  Real.continuous_exp.continuousOn (fun y _ => Real.hasDerivAt_exp y)
                rw [Real.exp_zero, zero_sub, eq_div_iff (neg_ne_zero.mpr hu0'.ne)] at hce
                refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
                linarith [hce]
          obtain ⟨c, hc, hce⟩ := hmv
          have hca : c ≤ |u_sum| := hc.2.trans (max_le (abs_nonneg _) (le_abs_self _))
          rw [hce, sub_zero, abs_mul, abs_of_pos (Real.exp_pos c), mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hca) (abs_nonneg _)
        have h2 : |u_sum| ≤ C₁ * δ := hu_bound.trans (mul_le_mul_of_nonneg_left hβ_lt.le hC1_nonneg)
        exact h1.trans (mul_le_mul hu_bound (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
          (mul_nonneg hC1_nonneg (abs_nonneg _)))
      have hdiff_eq : ((Real.sqrt (x * (1 - x)))⁻¹ * Real.exp u_sum -
          (Real.sqrt (x * (1 - x)))⁻¹) / β =
          ((Real.sqrt (x * (1 - x)))⁻¹ * (Real.exp u_sum - 1)) / β := by ring
      rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      calc (Real.sqrt (x * (1 - x)))⁻¹ * |Real.exp u_sum - 1| / |β|
          ≤ (r⁻¹ * (C₁ * |β| * Real.exp (C₁ * δ))) / |β| :=
            div_le_div_of_nonneg_right
              (mul_le_mul hinv_le hexp_le (abs_nonneg _) (inv_nonneg.mpr hr.le)) (abs_nonneg β)
        _ = B_r := by
            dsimp only [B_r]
            field_simp [abs_ne_zero.mpr hβ_ne]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      dsimp only [B_r]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) hC1_nonneg) (Real.exp_pos _).le
  · refine Eventually.of_forall fun x _ => ?_
    by_cases hx_good : x ∈ goodSet w u r
    · simp_rw [Set.indicator_of_mem hx_good]
      have hx0 : 0 < x := lt_of_lt_of_le hr hx_good.2.1
      have hx1 : x < 1 := by linarith [hx_good.2.2.1]
      have hx_ne : ∀ k : Fin (w.n + 1), x ≠ zerothPrevertex w k := fun k h => by
        have hk := hx_good.2.2.2 k
        rw [h, sub_self, abs_zero] at hk
        linarith
      exact tendsto_stripDensity_sub_invSqrt_div_beta w ⟨hx0, hx1⟩ hx_ne
    · simp_rw [Set.indicator_of_notMem hx_good]
      exact tendsto_const_nhds

/-- First-order small-`β` integral expansion on `[0, sin²(π u / 2)]`. -/
theorem tendsto_integral_stripDensity_sub_invSqrt_div_beta (w : BridgeWalk) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun β : ℝ =>
        (∫ x in (0 : ℝ)..(Real.sin (Real.pi * u / 2) ^ 2),
          (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)) / β)
      (𝓝[≠] 0)
      (𝓝 (∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral u (w.t k))) := by
  let z_u : ℝ := Real.sin (Real.pi * u / 2) ^ 2
  have hz0 : 0 ≤ z_u := sq_nonneg _
  have hz1 : z_u ≤ 1 := Real.sin_sq_le_one _
  rw [← integral_firstOrderDensityLimit_eq w hu, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M_bad, hM_bad_nn, hbad_bd⟩ := integral_badSet_bound w hu
  have hlim_r := integral_goodSet_limit_tendsto w hu
  rw [Metric.tendsto_nhds] at hlim_r
  have h_rpow : Tendsto (fun r : ℝ => M_bad * (min (2 * r) 1) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h2r : Tendsto (fun r : ℝ => min (2 * r) 1) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => min (2 * r) 1) :=
        (continuous_const.mul continuous_id).min continuous_const
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      norm_num
    exact tendsto_mul_rpow_third_zero M_bad h2r
  rw [Metric.tendsto_nhds] at h_rpow
  have hcomb : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧
      dist (∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator (firstOrderDensityLimit w) x)
        (∫ x in (0 : ℝ)..z_u, firstOrderDensityLimit w x) < ε / 3 ∧
      M_bad * (min (2 * r) 1) ^ (1 / 3 : ℝ) < ε / 3 := by
    filter_upwards [hlim_r (ε / 3) (by positivity), h_rpow (ε / 3) (by positivity),
      Ioo_mem_nhdsGT (smallBetaRadius_pos w)] with r hr1 hr2 hrI
    refine ⟨hrI.1, hr1, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_bad_nn
      (Real.rpow_nonneg (le_min (mul_nonneg zero_le_two hrI.1.le) zero_le_one) _))] at hr2
    exact hr2
  have hex_r : ∃ r > (0 : ℝ),
      dist (∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator (firstOrderDensityLimit w) x)
        (∫ x in (0 : ℝ)..z_u, firstOrderDensityLimit w x) < ε / 3 ∧
      M_bad * (min (2 * r) 1) ^ (1 / 3 : ℝ) < ε / 3 :=
    hcomb.exists
  obtain ⟨r, hr0, hr_lim, hr_bad⟩ := hex_r
  have hbeta_good := integral_goodSet_beta_tendsto w hu hr0
  rw [Metric.tendsto_nhds] at hbeta_good
  have hball : Metric.ball (0 : ℝ) (smallBetaRadius w) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (smallBetaRadius_pos w))
  filter_upwards [hbeta_good (ε / 3) (by positivity), hball, self_mem_nhdsWithin]
    with β hβ_good hβ_rad hβ_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hβ_rad
  let g_div : ℝ → ℝ := fun y =>
    (stripDensity (scaleWalk w β) y - (Real.sqrt (y * (1 - y)))⁻¹) / β
  have hg_div_int : IntervalIntegrable g_div volume 0 z_u := by
    have h01 : IntervalIntegrable g_div volume 0 1 :=
      ((intervalIntegrable_stripDensity (scaleWalk w β) 0 1).sub
        intervalIntegrable_invSqrt_01).div_const β
    refine h01.mono_set ?_
    rw [uIcc_of_le hz0, uIcc_of_le zero_le_one]
    exact fun x hx => ⟨hx.1, hx.2.trans hz1⟩
  have hsplit : (∫ x in (0 : ℝ)..z_u,
      (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)) / β =
      (∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator g_div x) +
      (∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_div x) := by
    have h1 : (∫ x in (0 : ℝ)..z_u,
        (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)) / β =
        ∫ x in (0 : ℝ)..z_u, g_div x := by
      dsimp only [g_div]
      rw [← intervalIntegral.integral_div]
    rw [h1]
    calc ∫ x in (0 : ℝ)..z_u, g_div x
        = ∫ x in (0 : ℝ)..z_u,
            ((goodSet w u r).indicator g_div x + (goodSet w u r)ᶜ.indicator g_div x) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          exact congrFun (Set.indicator_self_add_compl (goodSet w u r) g_div).symm x
      _ = (∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator g_div x) +
            (∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_div x) :=
          intervalIntegral.integral_add
            (indicator_intervalIntegrable hz0 hg_div_int (measurableSet_goodSet w u r))
            (indicator_intervalIntegrable hz0 hg_div_int (measurableSet_goodSet w u r).compl)
  rw [Real.dist_eq, hsplit]
  have hbad := (hbad_bd hr0 hβ_rad.le hβ_ne).trans_lt hr_bad
  rw [Real.dist_eq] at hβ_good hr_lim
  change |(∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator g_div x) -
      ∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator (firstOrderDensityLimit w) x| <
    ε / 3 at hβ_good
  set A := ∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator g_div x
  set B := ∫ x in (0 : ℝ)..z_u, (goodSet w u r).indicator (firstOrderDensityLimit w) x
  set C := ∫ x in (0 : ℝ)..z_u, firstOrderDensityLimit w x
  set D := ∫ x in (0 : ℝ)..z_u, (goodSet w u r)ᶜ.indicator g_div x
  calc |(A + D) - C| = |((A - B) + (B - C)) + D| := by ring_nf
    _ ≤ |(A - B) + (B - C)| + |D| := abs_add_le _ _
    _ ≤ (|A - B| + |B - C|) + |D| := add_le_add (abs_add_le _ _) le_rfl
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hβ_good hr_lim) hbad
    _ = ε := by ring

/-! ## Section 3: Main First-Order Scale and Prevertex Asymptotics -/

private lemma sum_t_prefix_eq (w : BridgeWalk) (k : Fin (w.n + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k.val),
      (w.t j.succ - w.t j.castSucc) = w.t k := by
  have hrec : ∀ m : ℕ, (hm : m ≤ w.n) →
      ∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < m),
        (w.t j.succ - w.t j.castSucc) = w.t ⟨m, Nat.lt_succ_of_le hm⟩ - w.t 0 := by
    intro m; induction m with
    | zero => simp [Fin.zero_eta]
    | succ m ih =>
      intro hm
      have hm_lt : m < w.n := hm
      have hm_le : m ≤ w.n := hm_lt.le
      let j₀ : Fin w.n := ⟨m, hm_lt⟩
      have hsplit : Finset.univ.filter (fun j : Fin w.n => j.val < m + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin w.n => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]
        omega
      have hj₀ : j₀ ∉ Finset.univ.filter (fun j : Fin w.n => j.val < m) := by simp [j₀]
      rw [hsplit, Finset.sum_insert hj₀, ih hm_le]
      have hcast : j₀.castSucc = ⟨m, Nat.lt_succ_of_le hm_le⟩ := by ext; rfl
      have hsucc : j₀.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := by ext; rfl
      rw [hcast, hsucc]; ring
  rw [hrec k.val (Nat.lt_succ_iff.mp k.isLt), w.ht0, sub_zero]

private lemma abs_arcLength_prefix_sub_t_le (w : BridgeWalk) (k : Fin (w.n + 1)) (β : ℝ) :
    |((∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k.val),
        (w.t j.succ - w.t j.castSucc) *
          Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)) - w.t k)| ≤
      ((walkSlopeBound w ^ 2) / 2) * |β| ^ 2 := by
  let s : Finset (Fin w.n) := Finset.univ.filter (fun j : Fin w.n => j.val < k.val)
  have hsum_t := sum_t_prefix_eq w k
  have hid :
      ((∑ j ∈ s, (w.t j.succ - w.t j.castSucc) *
          Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)) - w.t k) =
        ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) *
          (Real.sqrt (1 + (β * walkSlope w j) ^ 2) - 1) := by
    rw [← hsum_t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (w.t j.succ - w.t j.castSucc) *
        Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2) - (w.t j.succ - w.t j.castSucc) = _
    rw [walkSlope_scaleWalk]
    ring
  rw [hid, abs_of_nonneg]
  · calc ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) *
            (Real.sqrt (1 + (β * walkSlope w j) ^ 2) - 1)
        ≤ ∑ j ∈ s, (w.t j.succ - w.t j.castSucc) *
            (((walkSlopeBound w ^ 2) / 2) * |β| ^ 2) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
            (sub_nonneg.mpr (w.t_castSucc_lt_succ j).le)
          have h1ge : 1 ≤ Real.sqrt (1 + (β * walkSlope w j) ^ 2) :=
            Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (β * walkSlope w j)])
          have hrat : (Real.sqrt (1 + (β * walkSlope w j) ^ 2) - 1) *
              (Real.sqrt (1 + (β * walkSlope w j) ^ 2) + 1) = (β * walkSlope w j) ^ 2 := by
            have hs : Real.sqrt (1 + (β * walkSlope w j) ^ 2) ^ 2 =
                1 + (β * walkSlope w j) ^ 2 := Real.sq_sqrt (by positivity)
            linarith
          have hle2 : Real.sqrt (1 + (β * walkSlope w j) ^ 2) - 1 ≤
              (β * walkSlope w j) ^ 2 / 2 := by nlinarith
          have hbw : (β * walkSlope w j) ^ 2 ≤ (walkSlopeBound w ^ 2) * |β| ^ 2 := by
            rw [mul_pow, ← sq_abs β, ← sq_abs (walkSlope w j), mul_comm (|β| ^ 2) _]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (abs_walkSlope_le w j) 2) (sq_nonneg _)
          linarith
      _ = w.t k * (((walkSlopeBound w ^ 2) / 2) * |β| ^ 2) := by
          rw [← Finset.sum_mul, hsum_t]
      _ ≤ ((walkSlopeBound w ^ 2) / 2) * |β| ^ 2 :=
          mul_le_of_le_one_left (by positivity) (w.t_le_one k)
  · refine Finset.sum_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (w.t_castSucc_lt_succ j).le)
        (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (β * walkSlope w j)])))

private lemma sum_arcLength_prefix_sub_t_o_beta (w : BridgeWalk) (k : Fin (w.n + 1)) :
    Tendsto (fun β : ℝ =>
        ((∑ j ∈ Finset.univ.filter (fun j : Fin w.n => j.val < k.val),
          (w.t j.succ - w.t j.castSucc) *
            Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)) - w.t k) / β)
      (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := (walkSlopeBound w ^ 2) / 2 + 1
  have hC : 0 < C := by positivity
  have hball : Metric.ball (0 : ℝ) (ε / C) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (div_pos hε hC))
  filter_upwards [hball, self_mem_nhdsWithin] with β hβ hβ_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hβ
  rw [Real.dist_eq, sub_zero, abs_div]
  calc |_| / |β| ≤ (((walkSlopeBound w ^ 2) / 2) * |β| ^ 2) / |β| :=
        div_le_div_of_nonneg_right (abs_arcLength_prefix_sub_t_le w k β) (abs_nonneg β)
    _ = ((walkSlopeBound w ^ 2) / 2) * |β| := by field_simp [abs_ne_zero.mpr hβ_ne]
    _ < C * (ε / C) := by
        have hlt : (walkSlopeBound w ^ 2) / 2 < C := by dsimp [C]; linarith
        nlinarith [div_pos hε hC, abs_nonneg β]
    _ = ε := by field_simp [hC.ne']

/-- **Main Appendix A Scale-Factor Asymptotic (`β → 0`)**:
`π * C(β) = 1 + firstOrderScaleCorr w β + o(β)` as `β → 0`. -/
theorem tendsto_stripScaleFactor_sub_firstOrder_div_beta (w : BridgeWalk) :
    Tendsto (fun β : ℝ =>
        (Real.pi * stripScaleFactor (scaleWalk w β) - 1 - firstOrderScaleCorr w β) / β)
      (𝓝[≠] 0) (𝓝 0) := by
  let S₁ : ℝ := ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral 1 (w.t k)
  let I : ℝ → ℝ := fun β => ∫ x in (0 : ℝ)..1, stripDensity (scaleWalk w β) x
  let L : ℝ → ℝ := fun β => ∑ j : Fin w.n,
    (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)
  have hinv_pi : ∫ x in (0 : ℝ)..1, (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi := by
    have hf1 : flatStripMap 1 = 1 := by
      rw [flatStripMap_def, Real.sqrt_one, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
    rw [intervalIntegral_invSqrt_eq_pi_flatStripMap ⟨zero_le_one, le_rfl⟩, hf1, mul_one]
  have hI_diff_lim : Tendsto (fun β : ℝ => (I β - Real.pi) / β) (𝓝[≠] 0) (𝓝 S₁) := by
    have hu1 := tendsto_integral_stripDensity_sub_invSqrt_div_beta w (u := 1) ⟨zero_le_one, le_rfl⟩
    have hsin1 : Real.sin (Real.pi * 1 / 2) ^ 2 = 1 := by simp [Real.sin_pi_div_two]
    rw [hsin1] at hu1
    refine hu1.congr fun β => ?_
    rw [intervalIntegral.integral_sub (intervalIntegrable_stripDensity _ 0 1)
      intervalIntegrable_invSqrt_01, hinv_pi]
  have hI_lim : Tendsto I (𝓝[≠] 0) (𝓝 Real.pi) := by
    have hmul := hI_diff_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hmul
    have hadd := hmul.add (tendsto_const_nhds (x := Real.pi))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    dsimp only [Function.id_def]
    rw [div_mul_cancel₀ _ hβ, sub_add_cancel]
  have hL_lim : Tendsto (fun β : ℝ => (L β - 1) / β) (𝓝[≠] 0) (𝓝 0) := by
    have hlast := sum_arcLength_prefix_sub_t_o_beta w (Fin.last w.n)
    have huniv : Finset.univ.filter (fun j : Fin w.n => j.val < (Fin.last w.n).val) =
        Finset.univ := by
      ext j; simp
    have htn : w.t (Fin.last w.n) = 1 := w.htn
    simpa only [huniv, htn] using hlast
  have hL_eq : ∀ β : ℝ, L β = stripScaleFactor (scaleWalk w β) * I β := fun β => by
    calc L β = ∑ j : Fin w.n, stripScaleFactor (scaleWalk w β) *
          ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
              (stripPrevertex (scaleWalk w β) j.succ),
            stripDensity (scaleWalk w β) x :=
          Finset.sum_congr rfl fun j _ => stripPrevertex_integral_scale_eq w β j
      _ = stripScaleFactor (scaleWalk w β) * ∑ j : Fin w.n,
            ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                (stripPrevertex (scaleWalk w β) j.succ),
              stripDensity (scaleWalk w β) x := (Finset.mul_sum _ _ _).symm
      _ = stripScaleFactor (scaleWalk w β) * I β := by rw [sum_univ_integral_stripDensity w β]
  have hI_pos : ∀ᶠ β in 𝓝[≠] 0, 0 < I β :=
    hI_lim.eventually (Ioi_mem_nhds Real.pi_pos)
  have heq : (fun β : ℝ =>
      Real.pi * ((L β - 1) / β) / I β - ((I β - Real.pi) / β) / I β + S₁ / Real.pi) =ᶠ[𝓝[≠] 0]
      fun β : ℝ => (Real.pi * stripScaleFactor (scaleWalk w β) - 1 - firstOrderScaleCorr w β) /
        β := by
    filter_upwards [hI_pos, self_mem_nhdsWithin] with β hIβ hβ
    have hβ0 : β ≠ 0 := hβ
    rw [hL_eq β, firstOrderScaleCorr_def]
    dsimp only [S₁]
    field_simp [hIβ.ne', hβ0, Real.pi_ne_zero]
    ring
  have htarget : Tendsto (fun β : ℝ =>
      Real.pi * ((L β - 1) / β) / I β - ((I β - Real.pi) / β) / I β + S₁ / Real.pi)
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => Real.pi * ((L β - 1) / β) / I β) (𝓝[≠] 0) (𝓝 0) := by
      have ht : Tendsto (fun β : ℝ => Real.pi * ((L β - 1) / β) / I β) (𝓝[≠] 0)
          (𝓝 (Real.pi * 0 / Real.pi)) :=
        ((tendsto_const_nhds (x := Real.pi)).mul hL_lim).div hI_lim Real.pi_ne_zero
      simpa only [mul_zero, zero_div] using ht
    have h2 : Tendsto (fun β : ℝ => ((I β - Real.pi) / β) / I β) (𝓝[≠] 0) (𝓝 (S₁ / Real.pi)) :=
      hI_diff_lim.div hI_lim Real.pi_ne_zero
    simpa using (h1.sub h2).add (tendsto_const_nhds (x := S₁ / Real.pi))
  exact htarget.congr' heq

/-- Right-hand (`β → 0⁺`) version of `tendsto_stripScaleFactor_sub_firstOrder_div_beta`. -/
theorem tendsto_stripScaleFactor_sub_firstOrder_div_beta_withinGT (w : BridgeWalk) :
    Tendsto (fun β : ℝ =>
        (Real.pi * stripScaleFactor (scaleWalk w β) - 1 - firstOrderScaleCorr w β) / β)
      (𝓝[>] 0) (𝓝 0) :=
  (tendsto_stripScaleFactor_sub_firstOrder_div_beta w).mono_left
    (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)

/-- Little-`o` formulation `π * C(β) - 1 - firstOrderScaleCorr w β = o(β)` as `β → 0`. -/
theorem isLittleO_stripScaleFactor_sub_firstOrder (w : BridgeWalk) :
    (fun β : ℝ => Real.pi * stripScaleFactor (scaleWalk w β) - 1 - firstOrderScaleCorr w β)
      =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlim := tendsto_stripScaleFactor_sub_firstOrder_div_beta w
  rw [Metric.tendsto_nhds] at hlim
  have hev := hlim c hc
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with β hβ
  by_cases h0 : β = 0
  · subst h0
    simp [stripScaleFactor_scale_zero, firstOrderScaleCorr_def, Real.pi_ne_zero]
  · have hbd := hβ h0
    rw [Real.dist_eq, sub_zero, abs_div] at hbd
    simp only [Real.norm_eq_abs, id_eq]
    calc |Real.pi * stripScaleFactor (scaleWalk w β) - 1 - firstOrderScaleCorr w β|
        = (|Real.pi * stripScaleFactor (scaleWalk w β) - 1 - firstOrderScaleCorr w β| / |β|) *
            |β| := (div_mul_cancel₀ _ (abs_ne_zero.mpr h0)).symm
      _ ≤ c * |β| := mul_le_mul_of_nonneg_right hbd.le (abs_nonneg β)

private lemma flatStripMap_mem_Icc' {z : ℝ} (_hz : z ∈ Icc (0 : ℝ) 1) :
    flatStripMap z ∈ Icc (0 : ℝ) 1 := by
  rw [flatStripMap_def]
  have ha0 : 0 ≤ Real.arcsin (Real.sqrt z) := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg z)
  have ha1 : Real.arcsin (Real.sqrt z) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  refine ⟨mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) ha0, ?_⟩
  calc (2 / Real.pi) * Real.arcsin (Real.sqrt z)
      ≤ (2 / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left ha1 (div_nonneg zero_le_two Real.pi_pos.le)
    _ = 1 := by field_simp [Real.pi_ne_zero]

private lemma sin_sq_pi_half_flatStripMap {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Real.sin (Real.pi * flatStripMap z / 2) ^ 2 = z := by
  rw [flatStripMap_def]
  have harg : Real.pi * ((2 / Real.pi) * Real.arcsin (Real.sqrt z)) / 2 =
      Real.arcsin (Real.sqrt z) := by
    field_simp [Real.pi_ne_zero]
  have hsq_ge : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
  have hsq_le : Real.sqrt z ≤ 1 := Real.sqrt_le_one.mpr hz.2
  rw [harg, Real.sin_arcsin (by linarith) hsq_le, Real.sq_sqrt hz.1]

private lemma abs_integral_diff_between_le (w : BridgeWalk) {β M₁ : ℝ}
    (hI_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| ≤
        M₁ * |β| * (b - a) ^ (1 / 3 : ℝ))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |∫ x in u..v, (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)| ≤
      M₁ * |β| * |v - u| ^ (1 / 3 : ℝ) := by
  let a : ℝ := min u v
  let b : ℝ := max u v
  have ha0 : 0 ≤ a := le_min hu.1 hv.1
  have hab : a ≤ b := min_le_max
  have hb1 : b ≤ 1 := max_le hu.2 hv.2
  have h1 : |∫ x in u..v, (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)| ≤
      ∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| := by
    rcases le_total u v with hle | hle
    · rw [show a = u from min_eq_left hle, show b = v from max_eq_right hle]
      exact intervalIntegral.abs_integral_le_integral_abs hle
    · rw [show a = v from min_eq_right hle, show b = u from max_eq_left hle,
        intervalIntegral.integral_symm v u, abs_neg]
      exact intervalIntegral.abs_integral_le_integral_abs hle
  have hba : b - a = |v - u| := by
    dsimp only [a, b]
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  calc |∫ x in u..v, (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)|
      ≤ ∫ x in a..b, |stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹| := h1
    _ ≤ M₁ * |β| * (b - a) ^ (1 / 3 : ℝ) := hI_sub a b ha0 hab hb1
    _ = M₁ * |β| * |v - u| ^ (1 / 3 : ℝ) := by rw [hba]

/-- **Main Appendix A Prevertex Asymptotic (`β → 0`)**:
`z_l(β) = zerothPrevertex w l + firstOrderPrevertexCorr w β l + o(β)` as `β → 0` for any `l`. -/
theorem tendsto_stripPrevertex_sub_firstOrder_div_beta (w : BridgeWalk) (l : Fin (w.n + 1)) :
    Tendsto (fun β : ℝ =>
        (stripPrevertex (scaleWalk w β) l - zerothPrevertex w l - firstOrderPrevertexCorr w β l) /
          β)
      (𝓝[≠] 0) (𝓝 0) := by
  let z_l : ℝ → ℝ := fun β => stripPrevertex (scaleWalk w β) l
  let z_0 : ℝ := zerothPrevertex w l
  let F_l : ℝ → ℝ := fun β => flatStripMap (z_l β)
  let c : ℝ → ℝ := fun β => Real.pi * stripScaleFactor (scaleWalk w β) - 1
  let s : Finset (Fin w.n) := Finset.univ.filter (fun j : Fin w.n => j.val < l.val)
  let L_l : ℝ → ℝ := fun β => ∑ j ∈ s,
    (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w β) j ^ 2)
  let I_l : ℝ → ℝ := fun β =>
    ∫ x in (0 : ℝ)..z_0, (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)
  let T_l : ℝ → ℝ := fun β =>
    ∫ x in z_0..(z_l β), (stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)
  let S_tl : ℝ := ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral (w.t l) (w.t k)
  let S_1 : ℝ := ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral 1 (w.t k)
  have hL_eq : ∀ β : ℝ,
      L_l β = (1 + c β) * F_l β + stripScaleFactor (scaleWalk w β) * (I_l β + T_l β) :=
    fun β => by
      have hzk_mem : z_l β ∈ Icc (0 : ℝ) 1 := stripPrevertex_mem_Icc (scaleWalk w β) l
      have hz0_mem : z_0 ∈ Icc (0 : ℝ) 1 := zerothPrevertex_mem_Icc w l
      have hinv_z : ∫ x in (0 : ℝ)..(z_l β), (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi * F_l β :=
        intervalIntegral_invSqrt_eq_pi_flatStripMap hzk_mem
      have hinv_int_zk :
          IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume 0 (z_l β) := by
        refine intervalIntegrable_invSqrt_01.mono_set ?_
        rw [uIcc_of_le hzk_mem.1, uIcc_of_le zero_le_one]
        exact fun x hx => ⟨hx.1, hx.2.trans hzk_mem.2⟩
      have hinv_int_z0 :
          IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume 0 z_0 := by
        refine intervalIntegrable_invSqrt_01.mono_set ?_
        rw [uIcc_of_le hz0_mem.1, uIcc_of_le zero_le_one]
        exact fun x hx => ⟨hx.1, hx.2.trans hz0_mem.2⟩
      have hinv_int_mid :
          IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume z_0 (z_l β) :=
        hinv_int_z0.symm.trans hinv_int_zk
      have hdiff_0z0 : IntervalIntegrable
          (fun x => stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)
          volume 0 z_0 :=
        (intervalIntegrable_stripDensity _ 0 z_0).sub hinv_int_z0
      have hdiff_z0zk : IntervalIntegrable
          (fun x => stripDensity (scaleWalk w β) x - (Real.sqrt (x * (1 - x)))⁻¹)
          volume z_0 (z_l β) :=
        (intervalIntegrable_stripDensity _ z_0 (z_l β)).sub hinv_int_mid
      have hsplit_diff :
          I_l β + T_l β =
            (∫ x in (0 : ℝ)..(z_l β), stripDensity (scaleWalk w β) x) - Real.pi * F_l β := by
        dsimp only [I_l, T_l]
        rw [intervalIntegral.integral_add_adjacent_intervals hdiff_0z0 hdiff_z0zk,
          intervalIntegral.integral_sub (intervalIntegrable_stripDensity _ 0 (z_l β)) hinv_int_zk,
          hinv_z]
      have hL_int :
          L_l β = stripScaleFactor (scaleWalk w β) *
            ∫ x in (0 : ℝ)..(z_l β), stripDensity (scaleWalk w β) x := by
        calc L_l β = ∑ j ∈ s, stripScaleFactor (scaleWalk w β) *
              ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                  (stripPrevertex (scaleWalk w β) j.succ),
                stripDensity (scaleWalk w β) x :=
              Finset.sum_congr rfl fun j _ => stripPrevertex_integral_scale_eq w β j
          _ = stripScaleFactor (scaleWalk w β) * ∑ j ∈ s,
                ∫ x in (stripPrevertex (scaleWalk w β) j.castSucc)..
                    (stripPrevertex (scaleWalk w β) j.succ),
                  stripDensity (scaleWalk w β) x := (Finset.mul_sum _ _ _).symm
          _ = stripScaleFactor (scaleWalk w β) *
                ∫ x in (0 : ℝ)..(z_l β), stripDensity (scaleWalk w β) x := by
              rw [sum_subinterval_integral_stripDensity β l]
      rw [hL_int, hsplit_diff]
      dsimp only [c]
      ring
  have hI_lim : Tendsto (fun β : ℝ => I_l β / β) (𝓝[≠] 0) (𝓝 S_tl) := by
    have h := tendsto_integral_stripDensity_sub_invSqrt_div_beta w ⟨w.t_nonneg l, w.t_le_one l⟩
    simpa only [I_l, z_0, zerothPrevertex_def, S_tl] using h
  have hT_lim : Tendsto (fun β : ℝ => T_l β / β) (𝓝[≠] 0) (𝓝 0) := by
    obtain ⟨M₁, _, hM1_nn, _, hI_sub⟩ := integral_stripDensity_sub_invSqrt_le w
    obtain ⟨β₀, hβ0, M, hM_nn, hbd⟩ := exists_smallBeta_isBigO_bound w
    let δ : ℝ := min β₀ (smallBetaRadius w)
    have hδ_pos : 0 < δ := lt_min hβ0.1 (smallBetaRadius_pos w)
    have hpow_zero : Tendsto (fun β : ℝ => M₁ * (M * |β|) ^ (1 / 3 : ℝ)) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_mul_rpow_third_zero M₁ (by
        have hc : Continuous (fun β : ℝ => M * |β|) := continuous_const.mul continuous_abs
        convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simp)
    rw [Metric.tendsto_nhds] at hpow_zero ⊢
    intro ε hε
    have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)
    filter_upwards [hpow_zero ε hε, hball, self_mem_nhdsWithin] with β hpow_lt hβ_ball hβ_ne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hβ_ball
    have hβ_rad : |β| ≤ smallBetaRadius w := hβ_ball.le.trans (min_le_right _ _)
    have hβ0_le : |β| ≤ β₀ := hβ_ball.le.trans (min_le_left _ _)
    have hT_bd := abs_integral_diff_between_le w (hI_sub β hβ_rad · · · · · |>.1)
      (zerothPrevertex_mem_Icc w l) (stripPrevertex_mem_Icc (scaleWalk w β) l)
    have hbd_sub : |T_l β| ≤ M₁ * |β| * (M * |β|) ^ (1 / 3 : ℝ) := by
      refine hT_bd.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM1_nn (abs_nonneg β)))
      exact Real.rpow_le_rpow (abs_nonneg _) ((hbd β hβ0_le).2 l) (by norm_num)
    rw [Real.dist_eq, sub_zero, abs_div]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM1_nn (Real.rpow_nonneg
      (mul_nonneg hM_nn (abs_nonneg β)) _))] at hpow_lt
    calc |T_l β| / |β| ≤ (M₁ * |β| * (M * |β|) ^ (1 / 3 : ℝ)) / |β| :=
          div_le_div_of_nonneg_right hbd_sub (abs_nonneg β)
      _ = M₁ * (M * |β|) ^ (1 / 3 : ℝ) := by field_simp [abs_ne_zero.mpr hβ_ne]
      _ < ε := hpow_lt
  have hc_div : Tendsto (fun β : ℝ => c β / β) (𝓝[≠] 0) (𝓝 (-(S_1 / Real.pi))) := by
    have hs := tendsto_stripScaleFactor_sub_firstOrder_div_beta w
    have hconst : Tendsto (fun β : ℝ => firstOrderScaleCorr w β / β) (𝓝[≠] 0)
        (𝓝 (-(S_1 / Real.pi))) := by
      have heq : (fun _ : ℝ => -(S_1 / Real.pi)) =ᶠ[𝓝[≠] 0]
          fun β : ℝ => firstOrderScaleCorr w β / β := by
        filter_upwards [self_mem_nhdsWithin] with β hβ
        have hβ0 : β ≠ 0 := hβ
        rw [firstOrderScaleCorr_def]
        dsimp only [S_1]
        field_simp [hβ0, Real.pi_ne_zero]
      exact tendsto_const_nhds.congr' heq
    have hadd := hs.add hconst
    rw [zero_add] at hadd
    refine hadd.congr fun β => ?_
    dsimp only [c]
    ring
  have hc0 : Tendsto c (𝓝[≠] 0) (𝓝 0) := by
    have hmul := hc_div.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact div_mul_cancel₀ _ hβ
  have hpiC_lim : Tendsto (fun β : ℝ => Real.pi * stripScaleFactor (scaleWalk w β))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa [c] using hc0.add (tendsto_const_nhds (x := 1))
  have hC_lim : Tendsto (fun β : ℝ => stripScaleFactor (scaleWalk w β)) (𝓝[≠] 0) (𝓝 Real.pi⁻¹) := by
    have h := (tendsto_const_nhds (x := Real.pi⁻¹)).mul hpiC_lim
    simp only [mul_one] at h
    refine h.congr fun β => ?_
    field_simp [Real.pi_ne_zero]
  have hL_lim := sum_arcLength_prefix_sub_t_o_beta w l
  have hF_diff_id (β : ℝ) :
      F_l β - w.t l =
        (L_l β - w.t l) - c β * F_l β - stripScaleFactor (scaleWalk w β) * (I_l β + T_l β) := by
    linarith [hL_eq β]
  have hF_lim : Tendsto F_l (𝓝[≠] 0) (𝓝 (w.t l)) := by
    have hL0 : Tendsto (fun β : ℝ => L_l β - w.t l) (𝓝[≠] 0) (𝓝 0) := by
      have hm := hL_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [zero_mul] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β hβ
      exact div_mul_cancel₀ _ hβ
    have hIT0 : Tendsto (fun β : ℝ => I_l β + T_l β) (𝓝[≠] 0) (𝓝 0) := by
      have hm := (hI_lim.add hT_lim).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β hβ
      dsimp only [Function.id_def]
      rw [← add_div, div_mul_cancel₀ _ hβ]
    have hcF0 : Tendsto (fun β : ℝ => c β * F_l β) (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hc_abs : Tendsto (fun β : ℝ => |c β|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hc0.abs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc_abs
        (fun _ => norm_nonneg _) (fun β => ?_)
      have hF_mem : F_l β ∈ Icc (0 : ℝ) 1 :=
        flatStripMap_mem_Icc' (stripPrevertex_mem_Icc (scaleWalk w β) l)
      have hF_abs : |F_l β| ≤ 1 := abs_le.mpr ⟨by linarith [hF_mem.1], hF_mem.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hF_abs
    have hdiff0 : Tendsto (fun β : ℝ => F_l β - w.t l) (𝓝[≠] 0) (𝓝 0) := by
      have h := (hL0.sub hcF0).sub (hC_lim.mul hIT0)
      rw [sub_zero, mul_zero, sub_zero] at h
      exact h.congr fun β => (hF_diff_id β).symm
    simpa using hdiff0.add (tendsto_const_nhds (x := w.t l))
  have hF_div : Tendsto (fun β : ℝ => (F_l β - w.t l) / β) (𝓝[≠] 0)
      (𝓝 (-((-(S_1 / Real.pi)) * w.t l + Real.pi⁻¹ * (S_tl + 0)))) := by
    have heq : (fun β : ℝ =>
        (L_l β - w.t l) / β - (c β / β) * F_l β -
          stripScaleFactor (scaleWalk w β) * (I_l β / β + T_l β / β)) =ᶠ[𝓝[≠] 0]
        fun β : ℝ => (F_l β - w.t l) / β := by
      filter_upwards [self_mem_nhdsWithin] with β _
      rw [hF_diff_id β]
      ring
    have hlim := ((hL_lim.sub (hc_div.mul hF_lim)).sub (hC_lim.mul (hI_lim.add hT_lim)))
    convert hlim.congr' heq using 2
    ring
  let g : ℝ → ℝ := fun s => Real.sin (Real.pi * s / 2) ^ 2
  have hg_deriv : HasDerivAt g ((Real.pi / 2) * Real.sin (Real.pi * w.t l)) (w.t l) := by
    have harg : HasDerivAt (fun x : ℝ => Real.pi * x / 2) (Real.pi / 2) (w.t l) := by
      simpa using ((hasDerivAt_id (w.t l)).const_mul Real.pi).div_const 2
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x / 2))
        (Real.cos (Real.pi * w.t l / 2) * (Real.pi / 2)) (w.t l) := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * w.t l / 2)).comp (w.t l) harg
    have hsq := hsin.pow 2
    convert hsq using 1
    have h2 : Real.pi * w.t l = 2 * (Real.pi * w.t l / 2) := by ring
    rw [h2, Real.sin_two_mul]
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hdslope_g : Tendsto (fun β : ℝ => dslope g (w.t l) (F_l β)) (𝓝[≠] 0)
      (𝓝 ((Real.pi / 2) * Real.sin (Real.pi * w.t l))) := by
    have hcont : ContinuousAt (dslope g (w.t l)) (w.t l) :=
      continuousAt_dslope_same.mpr hg_deriv.differentiableAt
    have hval : dslope g (w.t l) (w.t l) = (Real.pi / 2) * Real.sin (Real.pi * w.t l) := by
      rw [dslope_same, hg_deriv.deriv]
    rw [← hval]
    exact hcont.tendsto.comp hF_lim
  have heq_z : (fun β : ℝ =>
      dslope g (w.t l) (F_l β) * ((F_l β - w.t l) / β) -
        firstOrderPrevertexCorr w 1 l) =ᶠ[𝓝[≠] 0]
      fun β : ℝ =>
        (stripPrevertex (scaleWalk w β) l - zerothPrevertex w l - firstOrderPrevertexCorr w β l) /
          β := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ0 : β ≠ 0 := hβ
    have hds := sub_smul_dslope g (w.t l) (F_l β)
    rw [smul_eq_mul] at hds
    have hg_F : g (F_l β) = z_l β :=
      sin_sq_pi_half_flatStripMap (stripPrevertex_mem_Icc (scaleWalk w β) l)
    have hg_t : g (w.t l) = z_0 := by
      dsimp only [g, z_0]
      rw [zerothPrevertex_def]
    rw [hg_F, hg_t] at hds
    have hcorr_scale : firstOrderPrevertexCorr w β l / β = firstOrderPrevertexCorr w 1 l := by
      rw [firstOrderPrevertexCorr_def, firstOrderPrevertexCorr_def,
        firstOrderScaleCorr_def, firstOrderScaleCorr_def]
      field_simp [hβ0, Real.pi_ne_zero]
    calc dslope g (w.t l) (F_l β) * ((F_l β - w.t l) / β) - firstOrderPrevertexCorr w 1 l
        = ((F_l β - w.t l) * dslope g (w.t l) (F_l β)) / β -
            firstOrderPrevertexCorr w β l / β := by
          rw [hcorr_scale]; ring
      _ = (z_l β - z_0) / β - firstOrderPrevertexCorr w β l / β := by rw [hds]
      _ = (stripPrevertex (scaleWalk w β) l - zerothPrevertex w l - firstOrderPrevertexCorr w β l) /
            β := by ring
  have hfinal :=
    (hdslope_g.mul hF_div).sub (tendsto_const_nhds (x := firstOrderPrevertexCorr w 1 l))
  have hlimit_zero :
      ((Real.pi / 2) * Real.sin (Real.pi * w.t l)) *
          (-((-(S_1 / Real.pi)) * w.t l + Real.pi⁻¹ * (S_tl + 0))) -
        firstOrderPrevertexCorr w 1 l = 0 := by
    rw [firstOrderPrevertexCorr_def, firstOrderScaleCorr_def]
    dsimp only [S_1, S_tl]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hlimit_zero] at hfinal
  exact hfinal.congr' heq_z

/-- Right-hand (`β → 0⁺`) version of `tendsto_stripPrevertex_sub_firstOrder_div_beta`. -/
theorem tendsto_stripPrevertex_sub_firstOrder_div_beta_withinGT (w : BridgeWalk)
    (l : Fin (w.n + 1)) :
    Tendsto (fun β : ℝ =>
        (stripPrevertex (scaleWalk w β) l - zerothPrevertex w l - firstOrderPrevertexCorr w β l) /
          β)
      (𝓝[>] 0) (𝓝 0) :=
  (tendsto_stripPrevertex_sub_firstOrder_div_beta w l).mono_left
    (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)

/-- Little-`o` formulation `z_l(β) - zerothPrevertex w l - firstOrderPrevertexCorr w β l = o(β)`
as `β → 0`. -/
theorem isLittleO_stripPrevertex_sub_firstOrder (w : BridgeWalk) (l : Fin (w.n + 1)) :
    (fun β : ℝ =>
        stripPrevertex (scaleWalk w β) l - zerothPrevertex w l - firstOrderPrevertexCorr w β l)
      =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlim := tendsto_stripPrevertex_sub_firstOrder_div_beta w l
  rw [Metric.tendsto_nhds] at hlim
  have hev := hlim c hc
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with β hβ
  by_cases h0 : β = 0
  · subst h0
    simp [stripPrevertex_scale_zero, firstOrderPrevertexCorr_def, firstOrderScaleCorr_def]
  · have hbd := hβ h0
    rw [Real.dist_eq, sub_zero, abs_div] at hbd
    simp only [Real.norm_eq_abs, id_eq]
    calc |stripPrevertex (scaleWalk w β) l - zerothPrevertex w l - firstOrderPrevertexCorr w β l|
        = (|stripPrevertex (scaleWalk w β) l - zerothPrevertex w l -
            firstOrderPrevertexCorr w β l| / |β|) * |β| :=
          (div_mul_cancel₀ _ (abs_ne_zero.mpr h0)).symm
      _ ≤ c * |β| := mul_le_mul_of_nonneg_right hbd.le (abs_nonneg β)

end Papers.arxiv_2312_17705
