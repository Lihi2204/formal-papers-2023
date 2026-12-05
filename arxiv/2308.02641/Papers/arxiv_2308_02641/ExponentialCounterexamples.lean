module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02641.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Erratum Counterexamples for Scale-Exponential Shrinkage (Example 3 & Corollary 3.5)

This module formalizes the compiling `Fin 2` erratum counterexamples for Example 3 and
Corollary 3.5 (`main.tex:419–465`) in S. B. Kologrivova and E. A. Pchelintsev, *Improved
parameter estimation for a family of exponential distributions* (`arXiv:2308.02641`, `v1`).
(See `Papers.arxiv_2308_02641.Exponential` for the repaired box dominance theorems and the
logarithmic radial risk bound.)

## Main declarations

- **Counterexamples (`Papers.arxiv_2308_02641`)**:
  `corollary_3_5_counterexample`, `example_3_norm_vs_coord_counterexample`,
  `corollary_3_5_minimax_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 443–465):
  - `Corollary 3.5` (a)–(b) and `\eqref{risk3}`: `corollary_3_5_counterexample`.
  - `\theta^* = \inf \|\theta\|` (`main.tex:445, 451, 456`):
    `example_3_norm_vs_coord_counterexample`.
  - `Corollary 3.5` (b) bounded-box minimaxity: `corollary_3_5_minimax_counterexample`.

## Formalization Notes

- `corollary_3_5_counterexample`: at `d = 2`, `\theta = (1, 1)`, `c = 1 < \sqrt{2}`, dropping
  `X_i / \|X\|` makes the radial estimator `\delta_3(1)` have strictly larger quadratic risk than
  the MLE (`1 + \sqrt{2}\ln(1 + \sqrt{2}) > 2`), and refutes Corollary 3.5(a)'s literal formula
  `\|\theta\|^2 + c^2 - 2c \sum_i \theta_i \mathbf{E}[X_i g_i'(X)]` (`main.tex:461`).
- `example_3_norm_vs_coord_counterexample`: `\theta = (1/10, 1)` satisfies `1 < \|\theta\|_2` while
  `\theta_0 = 1/10 < 1`.
- `corollary_3_5_minimax_counterexample`: on `[1, 2]^2`, `\delta_{\mathrm{half}}(x) = \tfrac{1}{2}x`
  has worst-case risk `\le 4`, whereas at `\theta = (2, 2)` both `mleEstimator` (risk `8`) and
  `expRadialShrinkageEstimator c` (risk `> 4` for every `c : ℝ`) fail minimaxity.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_02641

private lemma integral_Ioi_eq_sub_of_tendsto_nhdsGT_atTop {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t) (hf' : IntegrableOn f' (Ioi 0))
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    ∫ t in Ioi (0 : ℝ), f' t = b - a := by
  classical
  let f₀ : ℝ → ℝ := fun t ↦ if t = 0 then a else f t
  have hcont0 : ContinuousWithinAt f₀ (Ici 0) 0 := by
    rw [ContinuousWithinAt, show f₀ 0 = a by simp [f₀], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp ha ε hε
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simpa [f₀] using hε
    · simpa [f₀, ht_pos.ne'] using hδ (mem_Ioi.mpr ht_pos) hdist
  simpa [f₀] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0
    (fun t ht ↦ (hderiv t ht).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [f₀, (mem_Ioi.mp hs).ne']))
    hf' (hb.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [f₀, ht.ne']))

private lemma tendsto_mul_bounded_exp_neg_atTop {r : ℝ} (hr : 0 < r) (φ : ℝ → ℝ)
    (hφ : ∀ t > 0, |φ t| ≤ 1) :
    Tendsto (fun t : ℝ ↦ t * φ t * Real.exp (-r * t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t * Real.exp (-r * t)) atTop (𝓝 0) := by
    have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hr)).const_mul r⁻¹
    rw [mul_zero] at hmul; refine hmul.congr fun t ↦ ?_
    dsimp [Function.comp_def]; rw [pow_one, neg_mul]; field_simp [hr.ne']
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
  calc t * |φ t| * Real.exp (-r * t) ≤ t * 1 * Real.exp (-r * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ t ht) ht.le) (Real.exp_pos _).le
    _ = t * Real.exp (-r * t) := by ring

private lemma integral_scaleExpRadialWeight_fin2_one :
    ∫ x : Fin 2 → ℝ, scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ)) x
        ∂(Measure.pi fun _ : Fin 2 ↦ expMeasure 1) =
      1 - Real.log (1 + Real.sqrt 2) / Real.sqrt 2 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ2 := Measure.pi fun _ : Fin 2 ↦ expMeasure (1 : ℝ)
  have : IsProbabilityMeasure μ2 := Measure.pi.instIsProbabilityMeasure (fun _ ↦ expMeasure (1 : ℝ))
  let w : ℝ → ℝ → ℝ := fun t y ↦ t * y * (t + y) / Real.sqrt (t ^ 2 + y ^ 2) ^ 3
  have h0_xy {t y : ℝ} (h0 : t ^ 2 + y ^ 2 = 0) : t = 0 ∧ y = 0 :=
    ⟨by nlinarith [sq_nonneg t, sq_nonneg y], by nlinarith [sq_nonneg t, sq_nonneg y]⟩
  have hw_eq (t y : ℝ) : scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ)) ![t, y] = w t y := by
    rw [scaleExpRadialWeight_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    by_cases h0 : t ^ 2 + y ^ 2 = 0
    · obtain ⟨rfl, rfl⟩ := h0_xy h0; simp [w]
    · have hpos : 0 < t ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hs : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (t ^ 2 + y ^ 2) ^ 2 = t ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
      dsimp only [w]; field_simp [hs.ne', hpos.ne']; rw [hsq]; ring
  have hw_bound (t y : ℝ) : |w t y| ≤ 2 := by
    by_cases h0 : t ^ 2 + y ^ 2 = 0
    · obtain ⟨rfl, rfl⟩ := h0_xy h0; simp [w]
    · have hpos : 0 < t ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hs : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
      have ht_le : |t| ≤ Real.sqrt (t ^ 2 + y ^ 2) :=
        (Real.sqrt_sq_eq_abs t).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg y]))
      have hy_le : |y| ≤ Real.sqrt (t ^ 2 + y ^ 2) :=
        (Real.sqrt_sq_eq_abs y).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
      dsimp only [w]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hs 3), div_le_iff₀ (pow_pos hs 3)]
      calc |t| * |y| * |t + y|
          ≤ Real.sqrt (t ^ 2 + y ^ 2) * Real.sqrt (t ^ 2 + y ^ 2) *
              (2 * Real.sqrt (t ^ 2 + y ^ 2)) :=
            mul_le_mul (mul_le_mul ht_le hy_le (abs_nonneg _) hs.le)
              ((abs_add_le t y).trans (by linarith)) (abs_nonneg _) (mul_nonneg hs.le hs.le)
        _ = 2 * Real.sqrt (t ^ 2 + y ^ 2) ^ 3 := by ring
  have hm_sc : Measurable (scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ))) := by
    rw [scaleExpRadialWeight_def]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hcoord (j : Fin 2) : Measurable fun x : Fin 2 → ℝ ↦ x j := measurable_pi_apply j
    have hsum : Measurable fun x : Fin 2 → ℝ ↦ ∑ j : Fin 2, x j ^ 2 :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (hcoord j).pow_const 2
    exact (measurable_const.mul ((hcoord i).div hsum.sqrt)).mul
      (measurable_const.sub (((hcoord i).pow_const 2).div hsum))
  have hint_sc : Integrable (scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ))) μ2 :=
    Integrable.of_bound hm_sc.aestronglyMeasurable 2
      (ae_of_all _ fun x ↦ by
        have hx_eq : scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ)) x = w (x 0) (x 1) := by
          conv_lhs => rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> simp]
          exact hw_eq (x 0) (x 1)
        rw [Real.norm_eq_abs, hx_eq]; exact hw_bound (x 0) (x 1))
  have h2d : ∫ x, scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ)) x ∂μ2 =
      ∫ y in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-t) * w t y) := by
    have hupd := (TauCeti.integral_integral_update_pi (fun _ : Fin 2 ↦ expMeasure (1 : ℝ)) 0
      hint_sc).symm
    have hfn : (fun x : Fin 2 → ℝ ↦ ∫ t : ℝ, scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ))
        (Function.update x 0 t) ∂(expMeasure (1 : ℝ))) =
        fun x ↦ ∫ t : ℝ, w t (x 1) ∂(expMeasure (1 : ℝ)) := by
      funext x; congr 1; funext t
      conv_lhs => rw [show Function.update x 0 t = ![t, x 1] by ext i; fin_cases i <;> simp]
      exact hw_eq t (x 1)
    have hm_prod : Measurable (Function.uncurry fun y t : ℝ ↦ w t y) := by
      rw [Function.uncurry_def]; dsimp only [w]
      exact ((measurable_snd.mul measurable_fst).mul (measurable_snd.add measurable_fst)).div
        (((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2)).sqrt.pow_const 3)
    have hm_t (y : ℝ) : Measurable (fun t : ℝ ↦ w t y) :=
      hm_prod.comp (measurable_const.prodMk measurable_id)
    have hint_eval : Integrable (fun y : ℝ ↦ ∫ t : ℝ, w t y ∂(expMeasure 1)) (expMeasure 1) :=
      Integrable.of_bound
        (hm_prod.stronglyMeasurable.integral_prod_right' (ν := expMeasure 1)).aestronglyMeasurable
        2 (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs.trans ((integral_mono_ae
            (Integrable.of_bound (hm_t y).aestronglyMeasurable 2
              (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hw_bound t y)).abs
            (integrable_const 2) (ae_of_all _ fun t ↦ hw_bound t y)).trans_eq (by simp)))
    have heval_map : (Measure.pi fun _ : Fin 2 ↦ expMeasure (1 : ℝ)).map
        (fun x : Fin 2 → ℝ ↦ x 1) = expMeasure (1 : ℝ) := by
      simpa using Measure.pi_map_eval (fun _ : Fin 2 ↦ expMeasure (1 : ℝ)) 1
    have heval : ∫ x : Fin 2 → ℝ, (∫ t : ℝ, w t (x 1) ∂(expMeasure 1)) ∂μ2 =
        ∫ y : ℝ, (∫ t : ℝ, w t y ∂(expMeasure 1)) ∂(expMeasure 1) := by
      let q : ℝ → ℝ := fun y ↦ ∫ t : ℝ, w t y ∂(expMeasure 1)
      have hq_meas : AEStronglyMeasurable q (μ2.map (fun x : Fin 2 → ℝ ↦ x 1)) := by
        rw [heval_map]; exact hint_eval.aestronglyMeasurable
      calc ∫ x : Fin 2 → ℝ, q (x 1) ∂μ2
          = ∫ y : ℝ, q y ∂(μ2.map (fun x : Fin 2 → ℝ ↦ x 1)) :=
            (integral_map (measurable_pi_apply 1).aemeasurable hq_meas).symm
        _ = ∫ y : ℝ, q y ∂(expMeasure (1 : ℝ)) := by rw [heval_map]
    change ∫ x, scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ)) x ∂μ2 = _
    rw [hupd, hfn, heval, integral_expMeasure_eq_integral_Ioi zero_lt_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [integral_expMeasure_eq_integral_Ioi zero_lt_one, smul_eq_mul,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; simp only [one_mul, smul_eq_mul]
  let K : ℝ → ℝ → ℝ := fun y s ↦
    (y * Real.exp (-y * (1 + s))) * (s * (1 + s) / Real.sqrt (s ^ 2 + 1) ^ 3)
  have hscale_y : ∀ y ∈ Ioi (0 : ℝ),
      (∫ t in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-t) * w t y)) =
        ∫ s in Ioi (0 : ℝ), K y s := by
    intro y hy; have hy_pos : 0 < y := mem_Ioi.mp hy
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Real.exp (-y) * (Real.exp (-t) * w t y)) 0 hy_pos
    rw [mul_zero] at hcomp
    have hmul : ∫ t in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-t) * w t y) =
        y * ∫ s in Ioi (0 : ℝ), Real.exp (-y) * (Real.exp (-(y * s)) * w (y * s) y) := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
    rw [hmul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsqrt_y : Real.sqrt ((y * s) ^ 2 + y ^ 2) = y * Real.sqrt (s ^ 2 + 1) := by
      rw [show (y * s) ^ 2 + y ^ 2 = y ^ 2 * (s ^ 2 + 1) by ring,
        Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy_pos.le]
    have hexp_y : Real.exp (-y) * Real.exp (-(y * s)) = Real.exp (-y * (1 + s)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [w, K]; rw [hsqrt_y]
    calc y * (Real.exp (-y) * (Real.exp (-(y * s)) *
          ((y * s) * y * (y * s + y) / (y * Real.sqrt (s ^ 2 + 1)) ^ 3)))
        = (Real.exp (-y) * Real.exp (-(y * s))) *
            (y ^ 4 * (s * (1 + s)) / (y ^ 3 * Real.sqrt (s ^ 2 + 1) ^ 3)) := by ring
      _ = (y * Real.exp (-y * (1 + s))) * (s * (1 + s) / Real.sqrt (s ^ 2 + 1) ^ 3) := by
          rw [hexp_y]; field_simp [hy_pos.ne']
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hFy_int : ∀ s ∈ Ioi (0 : ℝ),
      IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y * (1 + s))) (Ioi 0) := by
    intro s hs; have hs_pos : 0 < s := mem_Ioi.mp hs
    let a : ℝ := 1 + s; have ha : 0 < a := by positivity
    have hy1 : Integrable (fun y : ℝ ↦ y) (expMeasure a) := by
      simpa using integrable_pow_expMeasure ha 1
    have hy2 : IntegrableOn (fun y : ℝ ↦ a⁻¹ * ((a * Real.exp (-(a * y))) • y)) (Ioi 0) :=
      Integrable.const_mul ((integrable_expMeasure_iff_integrableOn_Ioi ha fun y ↦ y).mp hy1) a⁻¹
    refine hy2.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp [a]; rw [show -(a * y) = -y * (1 + s) by dsimp [a]; ring]; field_simp [ha.ne']
  have hinner_y : ∀ s ∈ Ioi (0 : ℝ),
      (∫ y in Ioi (0 : ℝ), y * Real.exp (-y * (1 + s))) = (1 + s)⁻¹ ^ 2 := by
    intro s hs; have hs_pos : 0 < s := mem_Ioi.mp hs
    let a : ℝ := 1 + s; have ha : 0 < a := by positivity
    let Fy : ℝ → ℝ := fun y ↦ -(y * a + 1) * Real.exp (-a * y) / a ^ 2
    have hFy_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt Fy (y * Real.exp (-y * (1 + s))) y :=
      fun y _ ↦ by
      refine (((((hasDerivAt_id y).mul_const a).add_const 1).neg.mul
        (((hasDerivAt_id y).const_mul (-a)).exp)).div_const (a ^ 2)).congr_deriv ?_
      dsimp [a]; rw [show -a * y = -y * (1 + s) by dsimp [a]; ring]; field_simp [ha.ne']; ring
    have hFy_0 : Tendsto Fy (𝓝[>] 0) (𝓝 (-(1 + s)⁻¹ ^ 2)) := by
      have hv0 : Fy 0 = -(1 + s)⁻¹ ^ 2 := by
        dsimp [Fy, a]; rw [mul_zero, Real.exp_zero]; field_simp [ha.ne']; ring
      rw [← hv0]; exact tendsto_nhdsWithin_of_tendsto_nhds
        (by unfold Fy; fun_prop : ContinuousAt Fy 0).tendsto
    have hFy_top : Tendsto Fy atTop (𝓝 0) := by
      rw [show Fy = fun y : ℝ ↦ (-a⁻¹) * (y * 1 * Real.exp (-a * y)) +
          (-a⁻¹ ^ 2) * Real.exp (-a * y) by funext y; dsimp [Fy]; field_simp [ha.ne']; ring]
      have h1 := (tendsto_mul_bounded_exp_neg_atTop ha (fun _ ↦ 1) (fun _ _ ↦ by
        norm_num)).const_mul (-a⁻¹)
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop ha)).const_mul (-a⁻¹ ^ 2)
      rw [mul_zero] at h1 h2; simpa [add_zero] using h1.add h2
    rw [integral_Ioi_eq_sub_of_tendsto_nhdsGT_atTop hFy_deriv (hFy_int s hs) hFy_0 hFy_top]; ring
  let r2 : ℝ := Real.sqrt 2
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let G : ℝ → ℝ := fun s ↦ (s - 1) / (2 * Real.sqrt (s ^ 2 + 1)) -
      (1 / (2 * r2)) * Real.log ((r2 * Real.sqrt (s ^ 2 + 1) + s - 1) / (s + 1))
  have hnum_pos : ∀ s ≥ (0 : ℝ), 0 < r2 * Real.sqrt (s ^ 2 + 1) + s - 1 := fun s hs ↦ by
    have hR1 : 1 ≤ Real.sqrt (s ^ 2 + 1) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg s])
    have hr2_gt1 : 1 < r2 := by
      have : (1 : ℝ) ^ 2 < r2 ^ 2 := by rw [hr2_sq]; norm_num
      nlinarith
    nlinarith
  have hG_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt G (s / ((1 + s) * Real.sqrt (s ^ 2 + 1) ^ 3)) s := by
    intro s hs; have hs_pos : 0 < s := mem_Ioi.mp hs
    let R : ℝ := Real.sqrt (s ^ 2 + 1)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hd_R : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1)) (s / R) s := by
      have hs1_ne : s ^ 2 + 1 ≠ 0 := by positivity
      refine (HasDerivAt.sqrt (((hasDerivAt_id s).pow 2).add_const 1) hs1_ne).congr_deriv ?_
      dsimp [R]; field_simp [hR_pos.ne']
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - 1) / (2 * Real.sqrt (t ^ 2 + 1)))
        ((1 + s) / (2 * R ^ 3)) s := by
      have h2R_ne : 2 * Real.sqrt (s ^ 2 + 1) ≠ 0 := by
        have : 0 < 2 * Real.sqrt (s ^ 2 + 1) := by positivity
        exact this.ne'
      refine (((hasDerivAt_id s).sub_const 1).div (hd_R.const_mul 2) h2R_ne).congr_deriv ?_
      dsimp [R]; field_simp [hR_pos.ne']; rw [hR_sq]; ring
    let u : ℝ := r2 * R + s - 1
    have hu_pos : 0 < u := hnum_pos s hs_pos.le
    have hd2 : HasDerivAt (fun t : ℝ ↦
        (1 / (2 * r2)) * Real.log ((r2 * Real.sqrt (t ^ 2 + 1) + t - 1) / (t + 1)))
        (1 / (2 * R * (s + 1))) s := by
      have hd_quo : HasDerivAt (fun t : ℝ ↦ (r2 * Real.sqrt (t ^ 2 + 1) + t - 1) / (t + 1))
          (((r2 * (s / R) + 1) * (s + 1) - u * 1) / (s + 1) ^ 2) s :=
        (((hd_R.const_mul r2).fun_add (hasDerivAt_id s)).sub_const 1).div
          ((hasDerivAt_id s).add_const 1) (by linarith)
      refine ((hd_quo.log (div_ne_zero hu_pos.ne' (by linarith))).const_mul
        (1 / (2 * r2))).congr_deriv ?_
      have hu_ne : -1 + r2 * Real.sqrt (s ^ 2 + 1) + s ≠ 0 := by
        change -1 + r2 * R + s ≠ 0; linarith
      dsimp [u, R] at hR_sq ⊢; rw [div_div_eq_mul_div]
      rw [show r2 * Real.sqrt (s ^ 2 + 1) + s - 1 = -1 + r2 * Real.sqrt (s ^ 2 + 1) + s by ring]
      field_simp [hr2_pos.ne', hR_pos.ne', hu_ne, (by linarith : s + 1 ≠ 0)]
      linear_combination -r2 * hR_sq - Real.sqrt (s ^ 2 + 1) * hr2_sq
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [R] at hR_sq ⊢
    field_simp [hR_pos.ne', (by linarith : 1 + s ≠ 0), (by linarith : s + 1 ≠ 0)]
    rw [hR_sq]; ring
  have hG_int : IntegrableOn (fun s : ℝ ↦ s / ((1 + s) * Real.sqrt (s ^ 2 + 1) ^ 3)) (Ioi 0) := by
    have hm_G : Measurable (fun s : ℝ ↦ s / ((1 + s) * Real.sqrt (s ^ 2 + 1) ^ 3)) :=
      measurable_id.div ((measurable_const.add measurable_id).mul
        (((measurable_id.pow_const 2).add measurable_const).sqrt.pow_const 3))
    refine (integrable_inv_one_add_sq.integrableOn).mono' hm_G.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hR3 : s ^ 2 + 1 ≤ Real.sqrt (s ^ 2 + 1) ^ 3 := by
      have h1 : 1 ≤ Real.sqrt (s ^ 2 + 1) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg s])
      calc s ^ 2 + 1 = Real.sqrt (s ^ 2 + 1) ^ 2 * 1 := by
            rw [Real.sq_sqrt (by positivity), mul_one]
        _ ≤ Real.sqrt (s ^ 2 + 1) ^ 2 * Real.sqrt (s ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = Real.sqrt (s ^ 2 + 1) ^ 3 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hR3 (by linarith : 0 ≤ 1 + s), sq_nonneg s]
  have hG_0 : Tendsto G (𝓝[>] 0) (𝓝 (-1 / 2 + Real.log (1 + r2) / (2 * r2))) := by
    have hcont0 : ContinuousAt G 0 := by
      have h1 : ContinuousAt (fun s : ℝ ↦ (s - 1) / (2 * Real.sqrt (s ^ 2 + 1))) 0 :=
        (continuousAt_id.sub continuousAt_const).div
          (continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).sqrt))
          (by norm_num)
      have h2 : ContinuousAt (fun s : ℝ ↦ (r2 * Real.sqrt (s ^ 2 + 1) + s - 1) / (s + 1)) 0 :=
        ((((continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).sqrt)).add
          continuousAt_id).sub continuousAt_const).div
          (continuousAt_id.add continuousAt_const) (by norm_num))
      have hpos0 : (r2 * Real.sqrt ((0 : ℝ) ^ 2 + 1) + 0 - 1) / ((0 : ℝ) + 1) ≠ 0 := by
        have h0 := hnum_pos 0 le_rfl; norm_num at h0 ⊢; linarith
      exact h1.sub (continuousAt_const.mul (h2.log hpos0))
    have hG0_val : G 0 = -1 / 2 + Real.log (1 + r2) / (2 * r2) := by
      dsimp [G]; simp only [sq, mul_zero, zero_add, Real.sqrt_one, mul_one, add_zero, div_one]
      rw [eq_inv_of_mul_eq_one_left (by linear_combination (1 : ℝ) * hr2_sq :
        (r2 - 1) * (1 + r2) = 1), Real.log_inv]; ring
    rw [← hG0_val]; exact tendsto_nhdsWithin_of_tendsto_nhds hcont0.tendsto
  have hG_top : Tendsto G atTop (𝓝 (1 / 2 - Real.log (1 + r2) / (2 * r2))) := by
    have hinv_s : Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsqrt_div : Tendsto (fun s : ℝ ↦ Real.sqrt (1 + s⁻¹ ^ 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).add (hinv_s.pow 2)).sqrt
    have hR_asy : ∀ᶠ s : ℝ in atTop, Real.sqrt (s ^ 2 + 1) = s * Real.sqrt (1 + s⁻¹ ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [show s ^ 2 + 1 = s ^ 2 * (1 + s⁻¹ ^ 2) by field_simp [hs.ne'],
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    have hterm1 : Tendsto (fun s : ℝ ↦ (s - 1) / (2 * Real.sqrt (s ^ 2 + 1)))
        atTop (𝓝 (1 / 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv_s).div (hsqrt_div.const_mul 2)
        (by norm_num)
      rw [show (1 - (0 : ℝ)) / (2 * 1) = 1 / 2 by norm_num] at h1
      exact h1.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hR_asy] with s hs hR
        dsimp only [Pi.div_apply]; rw [hR]; field_simp [hs.ne'])
    have harg : Tendsto (fun s : ℝ ↦ (r2 * Real.sqrt (s ^ 2 + 1) + s - 1) / (s + 1))
        atTop (𝓝 (1 + r2)) := by
      have h1 := (((hsqrt_div.const_mul r2).add (tendsto_const_nhds (x := (1 : ℝ)))).sub
        hinv_s).div (tendsto_const_nhds (x := (1 : ℝ)).add hinv_s) (by norm_num)
      rw [show (r2 * 1 + 1 - 0) / (1 + 0) = 1 + r2 by ring] at h1
      exact h1.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hR_asy] with s hs hR
        dsimp only [Pi.div_apply]; rw [hR]; field_simp [hs.ne'])
    have hsub := hterm1.sub (((Real.continuousAt_log (by positivity)).tendsto.comp harg).const_mul
      (1 / (2 * r2)))
    rwa [show 1 / 2 - 1 / (2 * r2) * Real.log (1 + r2) = 1 / 2 - Real.log (1 + r2) / (2 * r2)
      by ring] at hsub
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun p : ℝ × ℝ ↦ K p.1 p.2; dsimp only [K]
    exact (measurable_fst.mul
        ((measurable_fst.neg.mul (measurable_const.add measurable_snd)).exp)).mul
      ((measurable_snd.mul (measurable_const.add measurable_snd)).div
        (((measurable_snd.pow_const 2).add measurable_const).sqrt.pow_const 3))
  have hK_int : Integrable (Function.uncurry K) (ν.prod ν) := by
    rw [MeasureTheory.integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simpa [K, mul_comm, mul_left_comm, mul_assoc] using
        (hFy_int s hs).mul_const (s * (1 + s) / Real.sqrt (s ^ 2 + 1) ^ 3)
    · refine hG_int.mono' (StronglyMeasurable.integral_prod_left' (μ := ν)
        hK_meas.stronglyMeasurable.norm).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := mem_Ioi.mp hs
      have hK_nn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ K y s := fun y hy ↦ by
        have hy_pos : 0 < y := mem_Ioi.mp hy; dsimp [K]
        exact mul_nonneg (mul_nonneg hy_pos.le (Real.exp_nonneg _))
          (div_nonneg (mul_nonneg hs_pos.le (by linarith)) (pow_nonneg (Real.sqrt_nonneg _) 3))
      have h_eq : (∫ y : ℝ, ‖Function.uncurry K (y, s)‖ ∂ν) = ∫ y in Ioi (0 : ℝ), K y s :=
        integral_congr_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun y hy ↦ by
          dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn y hy)])
      rw [Real.norm_eq_abs, h_eq, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi hK_nn)]
      dsimp [K]; rw [MeasureTheory.integral_mul_const, hinner_y s hs]
      have hR_ne : Real.sqrt (s ^ 2 + 1) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
      exact le_of_eq (by field_simp [(by linarith : 1 + s ≠ 0), hR_ne])
  change ∫ x, scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ)) x ∂μ2 = _
  rw [h2d, setIntegral_congr_fun measurableSet_Ioi hscale_y,
    MeasureTheory.integral_integral_swap hK_int,
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      have hs_pos : 0 < s := mem_Ioi.mp hs
      change (∫ y in Ioi (0 : ℝ), (y * Real.exp (-y * (1 + s))) *
          (s * (1 + s) / Real.sqrt (s ^ 2 + 1) ^ 3)) = s / ((1 + s) * Real.sqrt (s ^ 2 + 1) ^ 3)
      rw [MeasureTheory.integral_mul_const, hinner_y s hs]; field_simp [(by linarith : 1 + s ≠ 0)],
    integral_Ioi_eq_sub_of_tendsto_nhdsGT_atTop hG_deriv hG_int hG_0 hG_top]
  dsimp [r2]; ring

/-- **Erratum counterexample for `\eqref{risk3}` and Corollary 3.5 (`main.tex:443, 461–462`)**:
for `d = 2`, `\theta = (1, 1)` (so `\theta^* = \theta^{**} = \sqrt{2}` and
`a^* = \theta^* / (\sqrt{2}\theta^{**}) = 1 / \sqrt{2}`), `c = 1` satisfies
`0 < c < 2 (d - 1) a^* = \sqrt{2}`, yet:
1. `expRadialShrinkageEstimator 1` has strictly *larger* quadratic risk than `mleEstimator`
   (`\mathcal{R}((1,1), \delta_3) > 2`), refuting `\eqref{risk3}` and Corollary 3.5(b); and
2. `quadRisk P θ (expRadialShrinkageEstimator 1)` is strictly less than the literal expression
   `∑ θ_i^2 + c^2 - 2 c ∑ θ_i E[X_i g_i'(X)]` written in Corollary 3.5(a) (`main.tex:461`). -/
theorem corollary_3_5_counterexample :
    let θ : Fin 2 → ℝ := fun _ ↦ 1
    let P := Measure.pi fun i : Fin 2 ↦ expMeasure (θ i)⁻¹
    let a_paper : ℝ := Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2)
    (0 < (1 : ℝ) ∧ (1 : ℝ) < 2 * ((Fintype.card (Fin 2) : ℝ) - 1) * a_paper) ∧
    quadRisk P θ mleEstimator < quadRisk P θ (expRadialShrinkageEstimator 1) ∧
    (∑ i : Fin 2, θ i ^ 2) + 1 ^ 2 -
        2 * 1 * (((Fintype.card (Fin 2) : ℝ) - 1) * Real.sqrt 2) *
          ∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P <
      quadRisk P θ (expRadialShrinkageEstimator 1) ∧
    quadRisk P θ (expRadialShrinkageEstimator 1) <
      (∑ i : Fin 2, θ i ^ 2) + 1 ^ 2 - 2 * 1 * ∑ i : Fin 2,
        θ i * ∫ x : Fin 2 → ℝ,
          x i * fderiv ℝ (fun z : Fin 2 → ℝ ↦ -1 * z i / Real.sqrt (∑ j : Fin 2, z j ^ 2))
            x (Pi.single i 1) ∂P := by
  dsimp only
  let P1 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure 1
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure P1 := Measure.pi.instIsProbabilityMeasure (fun _ ↦ expMeasure (1 : ℝ))
  have hmle : quadRisk (Measure.pi fun _ : Fin 2 ↦ expMeasure (1 : ℝ)⁻¹)
      (fun _ : Fin 2 ↦ (1 : ℝ)) mleEstimator = ∑ _ : Fin 2, (1 : ℝ) ^ 2 :=
    example_3_mle_risk fun _ ↦ zero_lt_one
  have hrisk_shr : quadRisk P1 (fun _ : Fin 2 ↦ (1 : ℝ)) (expRadialShrinkageEstimator 1) =
      1 + Real.sqrt 2 * Real.log (1 + Real.sqrt 2) := by
    have hcor := corollary_3_5_a (by simp : 2 ≤ Fintype.card (Fin 2))
      (fun _ : Fin 2 ↦ zero_lt_one) 1
    rw [inv_one, integral_scaleExpRadialWeight_fin2_one, Fin.sum_univ_two] at hcor
    have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hcor]; field_simp [hsne]; ring_nf; rw [hr2_sq]; ring
  have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    have : (1414 / 1000 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hr2_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hr2_lt : Real.sqrt 2 < 3 / 2 := by
    have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [hr2_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hexp_lt : Real.exp (3 / 4 : ℝ) < 1 + Real.sqrt 2 := by
    have he1 : Real.exp 1 < 27182818286 / 10000000000 := by have := Real.exp_one_lt_d9; linarith
    have he34_4 : Real.exp (3 / 4 : ℝ) ^ 4 < (1 + Real.sqrt 2) ^ 4 := by
      rw [show Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 3 by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num]
      linarith [pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0),
        pow_lt_pow_left₀ (by linarith : (1 + 1414 / 1000 : ℝ) < 1 + Real.sqrt 2)
          (by norm_num) (by norm_num : 4 ≠ 0),
        show (27182818286 / 10000000000 : ℝ) ^ 3 < (1 + 1414 / 1000 : ℝ) ^ 4 by norm_num]
    by_contra! hle
    exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle 4) he34_4
  have hlog_gt : (3 / 4 : ℝ) < Real.log (1 + Real.sqrt 2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
  have hlog_lt : Real.log (1 + Real.sqrt 2) < 1 := by
    have he1 : 27182818283 / 10000000000 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)
  have hgt : (∑ _ : Fin 2, (1 : ℝ) ^ 2) <
      quadRisk (Measure.pi fun _ : Fin 2 ↦ expMeasure (1 : ℝ)⁻¹)
        (fun _ : Fin 2 ↦ (1 : ℝ)) (expRadialShrinkageEstimator 1) := by
    simp only [inv_one] at *; rw [hrisk_shr, Fin.sum_univ_two]; nlinarith
  have hinv := example_3_inv_norm_lower_bound (by simp : 2 ≤ Fintype.card (Fin 2))
    (fun _ : Fin 2 ↦ zero_lt_one)
  have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hlit :
      (∑ i : Fin 2, (1 : ℝ) * ∫ x : Fin 2 → ℝ,
          x i * fderiv ℝ (fun z : Fin 2 → ℝ ↦ -1 * z i / Real.sqrt (∑ j : Fin 2, z j ^ 2))
            x (Pi.single i 1) ∂P1) =
        -(1 - Real.log (1 + Real.sqrt 2) / Real.sqrt 2) := by
    have hae_pos : ∀ᵐ x : Fin 2 → ℝ ∂P1, ∀ i : Fin 2, 0 < x i := by
      rw [Filter.eventually_all]; intro i
      have heq : P1.map (Function.eval i) = expMeasure (1 : ℝ) := by
        simpa [P1] using Measure.pi_map_eval (fun _ : Fin 2 ↦ expMeasure (1 : ℝ)) i
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
        (by rw [heq]; exact ae_pos_expMeasure 1)
    have hfderiv_eq (i : Fin 2) : ∀ᵐ x : Fin 2 → ℝ ∂P1,
        x i * fderiv ℝ (fun z : Fin 2 → ℝ ↦ -1 * z i / Real.sqrt (∑ j : Fin 2, z j ^ 2))
            x (Pi.single i 1) =
          -((x i / Real.sqrt (∑ j : Fin 2, x j ^ 2)) *
            (1 - x i ^ 2 / ∑ j : Fin 2, x j ^ 2)) := by
      filter_upwards [hae_pos] with x hx
      let g : (Fin 2 → ℝ) → ℝ := fun z ↦ -1 * z i / Real.sqrt (∑ j : Fin 2, z j ^ 2)
      have hS_pos : 0 < ∑ j : Fin 2, x j ^ 2 :=
        Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hx j)) Finset.univ_nonempty
      have hcoord (j : Fin 2) : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z j) x :=
        (differentiableAt_pi.mp differentiableAt_id) j
      have hsum : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ ∑ j : Fin 2, z j ^ 2) x :=
        DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).fun_pow 2
      have hg_diff : DifferentiableAt ℝ g x := by
        simpa only [g, div_eq_mul_inv] using
          ((hcoord i).const_mul (-1)).fun_mul
            ((hsum.sqrt hS_pos.ne').fun_inv (Real.sqrt_pos.mpr hS_pos).ne')
      have hupd_eq : Function.update x i =
          fun t : ℝ ↦ Function.update x i 0 + t • Pi.single i (1 : ℝ) := by
        funext t j; by_cases hji : j = i <;> simp [hji]
      have hcomp : HasDerivAt (g ∘ Function.update x i) (fderiv ℝ g x (Pi.single i 1)) (x i) :=
        (by simpa [Function.update_self] using hg_diff.hasFDerivAt :
          HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i))).comp_hasDerivAt (x i) (by
            rw [hupd_eq]; simpa using
              ((hasDerivAt_id (x i)).smul_const (Pi.single i (1 : ℝ))).const_add
                (Function.update x i 0))
      let C : ℝ := ∑ j ∈ Finset.univ.erase i, x j ^ 2
      have hS_eq : ∑ j : Fin 2, x j ^ 2 = x i ^ 2 + C := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hfun_eq : g ∘ Function.update x i = fun t : ℝ ↦ (-1 * t) / Real.sqrt (t ^ 2 + C) := by
        funext t; dsimp [g, C]
        rw [Function.update_self, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          Function.update_self]
        exact congrArg (fun S ↦ -1 * t / Real.sqrt (t ^ 2 + S))
          (Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      have hR_pos : 0 < Real.sqrt (x i ^ 2 + C) := Real.sqrt_pos.mpr (by linarith [hS_eq])
      have hsq_R : Real.sqrt (x i ^ 2 + C) ^ 2 = x i ^ 2 + C := Real.sq_sqrt (by linarith [hS_eq])
      have hd_R : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + C))
          (x i / Real.sqrt (x i ^ 2 + C)) (x i) := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + C) (2 * x i) (x i) := by
          simpa using ((hasDerivAt_id (x i)).pow 2).add_const C
        refine (HasDerivAt.sqrt hsq (by linarith [hS_eq])).congr_deriv ?_
        field_simp [hR_pos.ne']
      have h1d : HasDerivAt (fun t : ℝ ↦ (-1 * t) / Real.sqrt (t ^ 2 + C))
          (-(1 / Real.sqrt (x i ^ 2 + C)) * (1 - x i ^ 2 / (x i ^ 2 + C))) (x i) := by
        have hnum : HasDerivAt (fun t : ℝ ↦ -1 * t) (-1) (x i) := by
          simpa using (hasDerivAt_id (x i)).const_mul (-1)
        refine (hnum.div hd_R hR_pos.ne').congr_deriv ?_
        field_simp [hR_pos.ne', (by linarith [hS_eq] : x i ^ 2 + C ≠ 0)]; rw [hsq_R]; ring
      rw [hfun_eq] at hcomp; rw [hcomp.unique h1d, ← hS_eq]; ring
    have hint_i (i : Fin 2) : Integrable (fun x : Fin 2 → ℝ ↦
        x i * fderiv ℝ (fun z : Fin 2 → ℝ ↦ -1 * z i / Real.sqrt (∑ j : Fin 2, z j ^ 2))
          x (Pi.single i 1)) P1 := by
      refine (integrable_const (1 : ℝ)).mono' ((measurable_pi_apply i).mul
        (measurable_fderiv_apply_const ℝ _ (Pi.single i 1))).aestronglyMeasurable ?_
      filter_upwards [hae_pos, hfderiv_eq i] with x hx hfx
      rw [hfx, Real.norm_eq_abs, abs_neg, abs_mul]
      have hS_pos : 0 < ∑ j : Fin 2, x j ^ 2 :=
        Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (hx j)) Finset.univ_nonempty
      have h1 : |x i / Real.sqrt (∑ j : Fin 2, x j ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hS_pos), div_le_one (Real.sqrt_pos.mpr hS_pos)]
        calc |x i| = Real.sqrt (x i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (∑ j : Fin 2, x j ^ 2) := Real.sqrt_le_sqrt
              (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
      have h2 : |1 - x i ^ 2 / ∑ j : Fin 2, x j ^ 2| ≤ 1 := by
        have hle1 : x i ^ 2 / ∑ j : Fin 2, x j ^ 2 ≤ 1 := div_le_one_of_le₀
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)) hS_pos.le
        rw [abs_of_nonneg (by linarith)]; linarith [div_nonneg (sq_nonneg (x i)) hS_pos.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2
    simp only [one_mul, ← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    have hcongr : (∫ x : Fin 2 → ℝ, ∑ i : Fin 2,
          x i * fderiv ℝ (fun z : Fin 2 → ℝ ↦ -1 * z i / Real.sqrt (∑ j : Fin 2, z j ^ 2))
            x (Pi.single i 1) ∂P1) =
        ∫ x : Fin 2 → ℝ, -(scaleExpRadialWeight (fun _ : Fin 2 ↦ (1 : ℝ)) x) ∂P1 := by
      refine integral_congr_ae ?_
      filter_upwards [hae_pos, hfderiv_eq 0, hfderiv_eq 1] with x _ h0 h1
      rw [scaleExpRadialWeight_apply, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
      simp only [one_mul]; ring
    rw [hcongr, integral_neg, integral_scaleExpRadialWeight_fin2_one]
  refine ⟨⟨zero_lt_one, ?_⟩, hmle.trans_lt hgt, ?_, ?_⟩
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hsimp : 2 * (2 - 1) * (Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2)) = Real.sqrt 2 := by
      field_simp [hsne]; rw [hr2_sq]; norm_num
    linarith
  · simp only [Fin.sum_univ_two, one_pow, Fintype.card_fin, Nat.cast_ofNat] at hgt hinv ⊢
    have hinv_ge : 1 / 2 ≤ ∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun _ : Fin 2 ↦ expMeasure (1 : ℝ)⁻¹) := by
      have hsq : Real.sqrt (1 + 1) = Real.sqrt 2 := by norm_num
      rw [hsq] at hinv
      have heq : (Real.sqrt 2 * Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← sq, hr2_sq]; norm_num
      linarith
    have hmul : 2 * 1 * ((2 - 1) * Real.sqrt 2) * (1 / 2 : ℝ) ≤
        2 * 1 * ((2 - 1) * Real.sqrt 2) *
          ∫ x : Fin 2 → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
            ∂(Measure.pi fun _ : Fin 2 ↦ expMeasure (1 : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hinv_ge (by positivity)
    linarith
  · simp only [inv_one] at *
    change quadRisk P1 (fun _ : Fin 2 ↦ (1 : ℝ)) (expRadialShrinkageEstimator 1) <
      (∑ _ : Fin 2, (1 : ℝ) ^ 2) + 1 ^ 2 - 2 * 1 * ∑ i : Fin 2, (1 : ℝ) * ∫ x : Fin 2 → ℝ,
        x i * fderiv ℝ (fun z : Fin 2 → ℝ ↦ -1 * z i / Real.sqrt (∑ j : Fin 2, z j ^ 2))
          x (Pi.single i 1) ∂P1
    rw [hrisk_shr, hlit, Fin.sum_univ_two]
    have hdiv : 2 * 1 * -(1 - Real.log (1 + Real.sqrt 2) / Real.sqrt 2) =
        -(2 - Real.sqrt 2 * Real.log (1 + Real.sqrt 2)) := by
      field_simp [hsne]; ring_nf; rw [hr2_sq]; ring
    rw [hdiv]
    nlinarith [mul_lt_mul' hr2_lt.le hlog_lt (Real.log_pos (by linarith : 1 < 1 + Real.sqrt 2)).le
      (by norm_num)]

/-- **Erratum counterexample for `\theta^* = \inf \|\theta\|` (`main.tex:445, 451, 456`)**:
on `Fin 2`, `\theta = ![1 / 10, 1]` satisfies `1 < \sqrt{\sum_i \theta_i^2}`, yet its first
coordinate satisfies `\theta 0 = 1 / 10 < 1`, refuting `\theta_i \ge \inf_{\theta \in \Theta}
\|\theta\|_2` and forcing `\theta_{\min}` in `corollary_3_5_b_repaired` to be a coordinatewise
lower bound. -/
theorem example_3_norm_vs_coord_counterexample :
    let θ : Fin 2 → ℝ := ![1 / 10, 1]
    (∀ i : Fin 2, 0 < θ i) ∧
    1 < Real.sqrt (∑ i : Fin 2, θ i ^ 2) ∧
    θ 0 < 1 := by
  dsimp only
  refine ⟨fun i ↦ ?_, ?_, by norm_num⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- **Erratum counterexample to bounded-set minimaxity in Corollary 3.5(b) (`main.tex:462`)**:
on the box `\Theta = [1, 2]^2 \subset \mathbb{R}^2`, the linear shrinkage estimator
`\delta_{\mathrm{half}}(x) = \tfrac{1}{2} x` has quadratic risk `\tfrac{1}{2} \sum \theta_i^2 \le 4`
for every `\theta \in [1, 2]^2`, whereas at `\theta = (2, 2) \in [1, 2]^2` the MLE `X` has risk `8`
and `expRadialShrinkageEstimator c` has risk `8 + c^2 - 2 c E[W((2,2), X)]` with
`0 ≤ W((2,2), X) ≤ 3/2`, so
`quadRisk ... (2,2) (expRadialShrinkageEstimator c) ≥ 23/4 > 4` for every `c : ℝ`, refuting
minimaxity on `[1, 2]^2`. -/
theorem corollary_3_5_minimax_counterexample :
    let Θ : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ∀ i, θ i ∈ Icc 1 2}
    let P : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun θ ↦ Measure.pi fun i ↦ expMeasure (θ i)⁻¹
    let δ_half : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ (1 / 2 : ℝ) * x i
    (∀ θ ∈ Θ, quadRisk (P θ) θ δ_half ≤ 4) ∧
    (∃ θ₀ ∈ Θ, 4 < quadRisk (P θ₀) θ₀ mleEstimator ∧
      ∀ c : ℝ, 4 < quadRisk (P θ₀) θ₀ (expRadialShrinkageEstimator c)) := by
  dsimp only
  refine ⟨fun θ hθ_box ↦ ?_, fun _ ↦ (2 : ℝ), fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_, fun c ↦ ?_⟩
  · have hθ : ∀ i : Fin 2, 0 < θ i := fun i ↦ zero_lt_one.trans_le (hθ_box i).1
    have : ∀ i : Fin 2, IsProbabilityMeasure (expMeasure (θ i)⁻¹) :=
      fun i ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hθ i))
    have hint_u (i : Fin 2) :
        Integrable (fun u : ℝ ↦ ((1 / 2 : ℝ) * u - θ i) ^ 2) (expMeasure (θ i)⁻¹) := by
      have hrate : 0 < (θ i)⁻¹ := inv_pos.mpr (hθ i)
      have h2 := integrable_pow_expMeasure hrate 2
      have h1 : Integrable (fun u : ℝ ↦ u) (expMeasure (θ i)⁻¹) := by
        simpa [pow_one] using integrable_pow_expMeasure hrate 1
      have hrew : (fun u : ℝ ↦ ((1 / 2 : ℝ) * u - θ i) ^ 2) =
          fun u ↦ (1 / 4 : ℝ) * u ^ 2 - θ i * u + θ i ^ 2 := by ext u; ring
      rw [hrew]; exact ((h2.const_mul _).sub (h1.const_mul _)).add (integrable_const _)
    have hcoord (i : Fin 2) :
        ∫ x : Fin 2 → ℝ, ((1 / 2 : ℝ) * x i - θ i) ^ 2
          ∂(Measure.pi fun j ↦ expMeasure (θ j)⁻¹) = (1 / 2 : ℝ) * θ i ^ 2 := by
      have hmap : Measure.map (fun x : Fin 2 → ℝ ↦ x i)
          (Measure.pi fun j ↦ expMeasure (θ j)⁻¹) = expMeasure (θ i)⁻¹ :=
        (measurePreserving_eval (fun j ↦ expMeasure (θ j)⁻¹) i).map_eq
      have hrate : 0 < (θ i)⁻¹ := inv_pos.mpr (hθ i)
      have h2 := integrable_pow_expMeasure hrate 2
      have h1 : Integrable (fun u : ℝ ↦ u) (expMeasure (θ i)⁻¹) := by
        simpa [pow_one] using integrable_pow_expMeasure hrate 1
      have hpi : ∫ x : Fin 2 → ℝ, ((1 / 2 : ℝ) * x i - θ i) ^ 2
            ∂(Measure.pi fun j ↦ expMeasure (θ j)⁻¹) =
          ∫ u : ℝ, ((1 / 2 : ℝ) * u - θ i) ^ 2 ∂(expMeasure (θ i)⁻¹) := by
        rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
          (hmap ▸ (hint_u i).aestronglyMeasurable)]
      rw [hpi]
      have hrew : (fun u : ℝ ↦ ((1 / 2 : ℝ) * u - θ i) ^ 2) =
          fun u ↦ (1 / 4 : ℝ) * u ^ 2 - (θ i * u - θ i ^ 2) := by ext u; ring
      have hsub1 : (∫ u : ℝ, ((1 / 4 : ℝ) * u ^ 2 - (θ i * u - θ i ^ 2)) ∂(expMeasure (θ i)⁻¹)) =
          (∫ u : ℝ, (1 / 4 : ℝ) * u ^ 2 ∂(expMeasure (θ i)⁻¹)) -
            ∫ u : ℝ, (θ i * u - θ i ^ 2) ∂(expMeasure (θ i)⁻¹) :=
        integral_sub (h2.const_mul _) ((h1.const_mul _).sub (integrable_const _))
      have hsub2 : (∫ u : ℝ, (θ i * u - θ i ^ 2) ∂(expMeasure (θ i)⁻¹)) =
          (∫ u : ℝ, θ i * u ∂(expMeasure (θ i)⁻¹)) -
            ∫ _ : ℝ, θ i ^ 2 ∂(expMeasure (θ i)⁻¹) :=
        integral_sub (h1.const_mul _) (integrable_const _)
      rw [hrew, hsub1, hsub2, integral_const_mul, integral_const_mul, integral_const,
        integral_sq_expMeasure hrate, integral_id_expMeasure hrate]
      simp only [probReal_univ, one_smul]
      field_simp [(hθ i).ne']; ring
    have hint_i (i : Fin 2) : Integrable (fun x : Fin 2 → ℝ ↦ ((1 / 2 : ℝ) * x i - θ i) ^ 2)
        (Measure.pi fun j ↦ expMeasure (θ j)⁻¹) :=
      (measurePreserving_eval (fun j ↦ expMeasure (θ j)⁻¹) i).integrable_comp_of_integrable
        (hint_u i)
    rw [quadRisk_def, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    simp_rw [hcoord, Fin.sum_univ_two]
    nlinarith [(hθ_box 0).2, (hθ_box 1).2, (hθ_box 0).1, (hθ_box 1).1]
  · rw [example_3_mle_risk fun _ ↦ (by norm_num : (0 : ℝ) < 2)]
    rw [Fin.sum_univ_two]; norm_num
  · rw [corollary_3_5_a (by simp) (fun _ ↦ (by norm_num : (0 : ℝ) < 2)) c,
      Fin.sum_univ_two]
    set P2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure (2 : ℝ)⁻¹
    have : IsProbabilityMeasure (expMeasure (2 : ℝ)⁻¹) :=
      isProbabilityMeasure_expMeasure (by norm_num)
    have : IsProbabilityMeasure P2 := inferInstance
    have hpos_ae : ∀ᵐ x : Fin 2 → ℝ ∂P2, ∀ i : Fin 2, 0 < x i :=
      Filter.eventually_all.mpr fun i ↦
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 ↦ expMeasure (2 : ℝ)⁻¹)).eventually
          (ae_pos_expMeasure _)
    have hbound_w :
        ∀ᵐ x : Fin 2 → ℝ ∂P2, |scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x| ≤ 3 / 2 := by
      filter_upwards [hpos_ae] with x hx
      have h0 := hx 0; have h1 := hx 1
      have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := by positivity
      have hsq : 0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_pos.mpr hs
      have hw_eq : scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x =
          2 * x 0 * x 1 * (x 0 + x 1) /
            (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) := by
        simp only [scaleExpRadialWeight_apply, Fin.sum_univ_two]
        field_simp [hs.ne', hsq.ne']; ring
      have hw_nn : 0 ≤ scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x := by
        rw [hw_eq]; positivity
      have ham : 2 * x 0 * x 1 ≤ x 0 ^ 2 + x 1 ^ 2 := by nlinarith [sq_nonneg (x 0 - x 1)]
      have hsum_sq : (x 0 + x 1) ^ 2 ≤ (3 / 2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs.le]; nlinarith [sq_nonneg (x 0 - x 1), hs]
      have hsum_le : x 0 + x 1 ≤ 3 / 2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
        nlinarith [sq_nonneg (x 0 + x 1 - 3 / 2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)), h0, h1, hsq]
      have hw_le : scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x ≤ 3 / 2 := by
        rw [hw_eq, div_le_iff₀ (mul_pos hsq hs)]
        calc 2 * x 0 * x 1 * (x 0 + x 1)
            ≤ (x 0 ^ 2 + x 1 ^ 2) * (3 / 2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) :=
              mul_le_mul ham hsum_le (by linarith) hs.le
          _ = 3 / 2 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) := by ring
      rw [abs_of_nonneg hw_nn]; exact hw_le
    have hmeas_w : Measurable (scaleExpRadialWeight (fun _ : Fin 2 ↦ (2 : ℝ))) := by
      change Measurable (fun x : Fin 2 → ℝ ↦
        ∑ i : Fin 2, (2 : ℝ) * (x i / Real.sqrt (∑ j : Fin 2, x j ^ 2)) *
          (1 - x i ^ 2 / ∑ j : Fin 2, x j ^ 2))
      fun_prop
    have hint_w : Integrable (scaleExpRadialWeight (fun _ : Fin 2 ↦ (2 : ℝ))) P2 :=
      Integrable.of_bound hmeas_w.aestronglyMeasurable (3 / 2)
        (by simpa [Real.norm_eq_abs] using hbound_w)
    have hupper : |∫ x : Fin 2 → ℝ, scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x ∂P2| ≤ 3 / 2 := by
      calc |∫ x : Fin 2 → ℝ, scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x ∂P2|
          ≤ ∫ x : Fin 2 → ℝ, |scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x| ∂P2 :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin 2 → ℝ, (3 / 2 : ℝ) ∂P2 :=
            integral_mono_ae hint_w.abs (integrable_const (3 / 2)) hbound_w
        _ = 3 / 2 := by simp
    obtain ⟨w_lo, w_hi⟩ := abs_le.mp hupper
    nlinarith [sq_nonneg (c - ∫ x : Fin 2 → ℝ, scaleExpRadialWeight (fun _ ↦ (2 : ℝ)) x ∂P2)]

end Papers.arxiv_2308_02641
