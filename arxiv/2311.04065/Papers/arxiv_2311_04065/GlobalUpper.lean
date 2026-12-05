module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_04065.Comparison
public import Papers.arxiv_2311_04065.ExactSolutions
public import Papers.arxiv_2311_04065.ShootingSolutions
public import Papers.arxiv_2311_04065.UpperEnvelope

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2311_04065.DeformedODE
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Global Upper Envelope, Shooting Error, and Boundary Layer

Formalization of Section 3 of Halic (`arXiv:2311.04065`), re-exporting the global upper envelope
and derivative estimates from `Papers.arxiv_2311_04065.UpperEnvelope` (Sections 3.1–3.3) and
proving:

4. Backward Runge–Kutta shooting bounds `yRKMinus ≤ yHeat, yRK ≤ yRKPlus`, monotonicity of
   `yRKPlus - yRKMinus`, and an explicit large-`B` counterexample to the `O(e^{-3B})` decay
   claim in Corollary 3.3.
5. Boundary-layer condition `HasBoundaryLayer b t` and the short-interval
   variation ratio lower bound `> 1/2` (Corollary 3.5).

## Source correspondence

- `heat-arxiv.tex`, Sections 3.4–3.5 (lines 763–930).
-/

public section

namespace Papers.arxiv_2311_04065

open Filter MeasureTheory Set Topology

/-! ### 4. Backward Runge–Kutta Shooting Envelopes & Erratum (Sec 3.4, Corollary 3.3) -/

/-- Upper backward Runge–Kutta envelope `y_{RK+}` (`δ = 0`). -/
@[expose] noncomputable def yRKPlus (B t x : ℝ) : ℝ := heatShootZero B t⁻¹ x

/-- Definitional unfolding of `yRKPlus`. -/
theorem yRKPlus_def (B t x : ℝ) : yRKPlus B t x = heatShootZero B t⁻¹ x := rfl

/-- Lower backward Runge–Kutta envelope `y_{RK-}` (`δ = deltaUpperBound B t`). -/
@[expose] noncomputable def yRKMinus (B t x : ℝ) : ℝ :=
  heatShootPos B t⁻¹ (deltaUpperBound B t) x

/-- Definitional unfolding of `yRKMinus`. -/
theorem yRKMinus_def (B t x : ℝ) :
    yRKMinus B t x = heatShootPos B t⁻¹ (deltaUpperBound B t) x := rfl

/-- Midpoint shift `d = ((ỹ_+(1/4) - ỹ_+(0)) / ((1/4) √2 B))²` in `\label{ssct:shoot}`. -/
@[expose] noncomputable def deltaMid (B t : ℝ) : ℝ :=
  ((yTildePlus B t (1 / 4) - yTildePlus B t 0) / ((1 / 4) * Real.sqrt 2 * B)) ^ 2

/-- Definitional unfolding of `deltaMid`. -/
theorem deltaMid_def (B t : ℝ) :
    deltaMid B t =
      ((yTildePlus B t (1 / 4) - yTildePlus B t 0) / ((1 / 4) * Real.sqrt 2 * B)) ^ 2 := rfl

/-- Backward Runge–Kutta approximation `y_{RK}` with shift `deltaMid B t`. -/
@[expose] noncomputable def yRK (B t x : ℝ) : ℝ := heatShootPos B t⁻¹ (deltaMid B t) x

/-- Definitional unfolding of `yRK`. -/
theorem yRK_def (B t x : ℝ) : yRK B t x = heatShootPos B t⁻¹ (deltaMid B t) x := rfl

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma yTildePlus_at_zero_gt_one {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    1 < yTildePlus B t 0 := by
  have hq := tildeQPlus_mem_Ioo ht0 ht1
  have hq0 : 0 < tildeQPlus t := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hq.1
  have htB : 0 < tildeBPlus B t := div_pos hB hq0
  have hs0 : 0 < t ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hs1 : t ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
  have hart : 0 < Real.artanh (t ^ ((3 : ℝ) / 2)) :=
    lt_of_lt_of_le hs0 (Real.self_le_artanh hs0.le hs1)
  have hu : 0 < 2 * Real.artanh (t ^ ((3 : ℝ) / 2)) + 3 * Real.sqrt 2 * tildeBPlus B t := by
    positivity
  have he : 0 < Real.exp (2 * Real.artanh (t ^ ((3 : ℝ) / 2)) +
      3 * Real.sqrt 2 * tildeBPlus B t) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hbase : 1 < 1 + 2 / (Real.exp (2 * Real.artanh (t ^ ((3 : ℝ) / 2)) +
      3 * Real.sqrt 2 * tildeBPlus B t) - 1) := by
    linarith [div_pos zero_lt_two he]
  rw [yTildePlus_at_zero_eq hB ht0 ht1]
  simpa using Real.one_lt_rpow hbase (by norm_num : (0 : ℝ) < 2 / 3)

/-- `deltaMid B t ∈ (0, deltaUpperBound B t)` for `0 < B` and `0 < t < 1`. -/
theorem deltaMid_mem_Ioo {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1) :
    deltaMid B t ∈ Set.Ioo 0 (deltaUpperBound B t) := by
  have hq := tildeQPlus_mem_Ioo ht0 ht1
  have hq0 : 0 < tildeQPlus t := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hq.1
  have htB : 0 < tildeBPlus B t := div_pos hB hq0
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hεC : (1 : ℝ) * 1 < (t⁻¹) ^ ((3 : ℝ) / 2) := by
    simpa using Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 3 / 2)
  have hy0_gt1 := yTildePlus_at_zero_gt_one hB ht0 ht1
  have hlt : yTildePlus B t 0 < yTildePlus B t (1 / 4) := by
    rw [yTildePlus_eq_yDeformed hB ht0 ht1 zero_le_one,
      yTildePlus_eq_yDeformed hB ht0 ht1 (by norm_num)]
    exact strictMonoOn_yDeformed htB zero_lt_one zero_lt_one hεC
      (by norm_num) (by norm_num) (by norm_num)
  have hnum_pos : 0 < yTildePlus B t (1 / 4) - yTildePlus B t 0 := sub_pos.mpr hlt
  have hnum_lt : yTildePlus B t (1 / 4) - yTildePlus B t 0 < yTildePlus B t (1 / 4) - 1 := by
    linarith
  rw [deltaMid_def, deltaUpperBound_def]
  refine ⟨sq_pos_of_pos (div_pos hnum_pos (by positivity)), ?_⟩
  exact sq_lt_sq.mpr (by
    rw [abs_of_pos (div_pos hnum_pos (by positivity)),
      abs_of_pos (div_pos (by linarith) (by positivity))]
    exact div_lt_div_of_pos_right hnum_lt (by positivity))

private lemma shoot_integral_ge_of_le {B T δ₁ δ₂ : ℝ} (hB : 0 < B) (hT : 1 < T)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) :
    ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ₂))⁻¹ ≤
      ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ₁))⁻¹ := by
  have hc : ∀ {δ}, 0 < δ →
      ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) (Icc (-1) T) :=
    fun hδ ↦
      (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn).inv₀
        fun z hz ↦ (mul_pos (by positivity) (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) hδ))).ne'
  refine intervalIntegral.integral_mono_on (by linarith)
    ((hc (lt_of_lt_of_le hδ₁ hδ₁₂)).intervalIntegrable_of_Icc (by linarith))
    ((hc hδ₁).intervalIntegrable_of_Icc (by linarith)) fun z hz ↦ ?_
  have hp1 : 0 < heatPoly z + δ₁ :=
    add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) hδ₁
  exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hp1))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))

private lemma heatShootPos_mem_Icc {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹)
    {x : ℝ} (hx : x ∈ Icc 0 1) : heatShootPos B T δ x ∈ Icc (-1) T := by
  let ψ : ℝ → ℝ := fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly (max (-1) z) + δ))⁻¹
  have hψ_pos : ∀ z, 0 < ψ z := fun z ↦ inv_pos.mpr (mul_pos (by positivity)
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
      (heatPoly_nonneg_of_neg_one_le (le_max_left (-1) z)) hδ)))
  have hψ_ne : ∀ z, Real.sqrt 2 * B * Real.sqrt (heatPoly (max (-1) z) + δ) ≠ 0 :=
    fun z ↦ (inv_pos.mp (hψ_pos z)).ne'
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul ((continuous_heatPoly.comp
      (continuous_const.max continuous_id)).add continuous_const).sqrt).inv₀ hψ_ne
  let Φ : ℝ → ℝ := fun y ↦ ∫ z in (-1 : ℝ)..y, ψ z
  have hΦ_deriv : ∀ z, HasDerivAt Φ (ψ z) z := fun z ↦
    (hψ_cont.integral_hasStrictDerivAt (-1) z).hasDerivAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun z ↦ (hΦ_deriv z).continuousAt
  have hΦ_neg1 : Φ (-1) = 0 := intervalIntegral.integral_same
  have hΦ_T : Φ T = ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹ := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (by linarith)]; intro z hz; dsimp [ψ]; rw [max_eq_right hz.1]
  have hmem : (∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) - (1 - x) ∈
      Icc (Φ (-1)) (Φ T) := by
    rw [hΦ_neg1, hΦ_T]; exact ⟨by linarith [hx.1, hx.2, hI], by linarith [hx.1, hx.2]⟩
  exact (Function.invFunOn_pos (isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    hΦ_cont.continuousOn hmem)).1

private lemma heatShootPos_monotoneOn {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) :
    MonotoneOn (heatShootPos B T δ) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun _ hx ↦ (heatShootPos_hasDerivWithinAt hB hT hδ hI hx).continuousWithinAt)
    (by rw [interior_Icc]
        exact fun _ hx ↦
          (heatShootPos_hasDerivAt hB hT hδ hI hx).differentiableAt.differentiableWithinAt)
    ?_
  rw [interior_Icc]; intro x hx
  rw [(heatShootPos_hasDerivAt hB hT hδ hI hx).deriv]; positivity

private lemma heatShootZero_monotoneOn {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    MonotoneOn (heatShootZero B T) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun _ hx ↦ (heatShootZero_hasDerivWithinAt hB hT hx).continuousWithinAt)
    (by rw [interior_Icc]
        exact fun _ hx ↦
          (heatShootZero_hasDerivAt hB hT hx).differentiableAt.differentiableWithinAt)
    ?_
  rw [interior_Icc]; intro x hx
  rw [(heatShootZero_hasDerivAt hB hT hx).deriv]; positivity

private lemma heatShootPos_le_of_le {B T δ₁ δ₂ : ℝ} (hB : 0 < B) (hT : 1 < T)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hI₂ : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ₂))⁻¹) :
    ∀ x ∈ Icc 0 1, heatShootPos B T δ₂ x ≤ heatShootPos B T δ₁ x := by
  have hI₁ : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ₁))⁻¹ :=
    hI₂.trans (shoot_integral_ge_of_le hB hT hδ₁ hδ₁₂)
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
  refine fun x hx ↦ firstOrderIVP_backward_comparison_le (r := -1) (T := T)
    (F := fun z ↦ B * Real.sqrt (heatPoly z + δ₁))
    (G := fun z ↦ B * Real.sqrt (heatPoly z + δ₂)) (by linarith)
    (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn)
    (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn)
    (fun _ hz ↦ mul_pos hB (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) hδ₁)))
    (fun _ hz ↦ mul_pos hB (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) hδ₂)))
    (fun _ hw ↦ (heatShootPos_hasDerivWithinAt hB hT hδ₁ hI₁ hw).continuousWithinAt)
    (fun _ hw ↦ (heatShootPos_hasDerivWithinAt hB hT hδ₂ hI₂ hw).continuousWithinAt)
    (heatShootPos_monotoneOn hB hT hδ₁ hI₁) (heatShootPos_monotoneOn hB hT hδ₂ hI₂)
    (heatShootPos_at_one hB hT hδ₁ hI₁) (heatShootPos_at_one hB hT hδ₂ hI₂)
    (fun w hw _ ↦ by simpa [mul_assoc] using heatShootPos_hasDerivAt hB hT hδ₁ hI₁ hw)
    (fun w hw _ ↦ by simpa [mul_assoc] using heatShootPos_hasDerivAt hB hT hδ₂ hI₂ hw)
    (fun z _ ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hB.le)
    x hx (heatShootPos_mem_Icc hB hT hδ₂ hI₂ hx)

private lemma heatShootPos_le_heatShootZero {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T) (hδ : 0 < δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) :
    ∀ x ∈ Icc 0 1, heatShootPos B T δ x ≤ heatShootZero B T x := by
  intro x hx
  by_cases hy1 : heatShootPos B T δ x ≤ 1
  · exact hy1.trans (heatShootZero_mem_Ioc hB hT hx).1.le
  · push Not at hy1
    have hyT : heatShootPos B T δ x ≤ T := (heatShootPos_mem_Icc hB hT hδ hI hx).2
    refine firstOrderIVP_backward_comparison_le (r := heatShootPos B T δ x) (T := T)
      (F := fun z ↦ B * Real.sqrt (heatPoly z))
      (G := fun z ↦ B * Real.sqrt (heatPoly z + δ)) hyT
      (continuousOn_const.mul continuous_heatPoly.sqrt.continuousOn)
      (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn)
      (fun z hz ↦ mul_pos hB (Real.sqrt_pos.mpr
        (heatPoly_pos_of_one_lt (lt_of_lt_of_le hy1 hz.1))))
      (fun z hz ↦ mul_pos hB (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos
          (heatPoly_nonneg_of_neg_one_le (by linarith [hy1, hz.1])) hδ)))
      (fun _ hw ↦ (heatShootZero_hasDerivWithinAt hB hT hw).continuousWithinAt)
      (fun _ hw ↦ (heatShootPos_hasDerivWithinAt hB hT hδ hI hw).continuousWithinAt)
      (heatShootZero_monotoneOn hB hT) (heatShootPos_monotoneOn hB hT hδ hI)
      (heatShootZero_at_one hB hT) (heatShootPos_at_one hB hT hδ hI)
      (fun w hw _ ↦ by simpa [mul_assoc] using heatShootZero_hasDerivAt hB hT hw)
      (fun w hw _ ↦ by simpa [mul_assoc] using heatShootPos_hasDerivAt hB hT hδ hI hw)
      (fun z _ ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hB.le)
      x hx ⟨le_rfl, hyT⟩

private lemma yHeat_le_heatShootZero {B T : ℝ} (hB : 0 < B) (hT : 1 < T) :
    ∀ x ∈ Icc 0 1, yHeat B T x ≤ heatShootZero B T x := by
  intro x hx
  by_cases hy1 : yHeat B T x ≤ 1
  · exact hy1.trans (heatShootZero_mem_Ioc hB hT hx).1.le
  · push Not at hy1
    have hyT : yHeat B T x ≤ T := ((yHeat_isHeatBVP hB hT).2.1 x hx).2
    refine firstOrderIVP_backward_comparison_le (r := yHeat B T x) (T := T)
      (F := fun z ↦ B * Real.sqrt (heatPoly z))
      (G := fun z ↦ B * Real.sqrt (heatPoly z + heatDelta B T)) hyT
      (continuousOn_const.mul continuous_heatPoly.sqrt.continuousOn)
      (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn)
      (fun z hz ↦ mul_pos hB (Real.sqrt_pos.mpr
        (heatPoly_pos_of_one_lt (lt_of_lt_of_le hy1 hz.1))))
      (fun z hz ↦ mul_pos hB (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos
          (heatPoly_nonneg_of_neg_one_le (by linarith [hy1, hz.1])) (heatDelta_pos hB hT))))
      (fun _ hw ↦ (heatShootZero_hasDerivWithinAt hB hT hw).continuousWithinAt)
      (yHeat_isHeatBVP hB hT).1
      (heatShootZero_monotoneOn hB hT) (yHeat_strictMonoOn hB hT).monotoneOn
      (heatShootZero_at_one hB hT) (yHeat_one hB hT)
      (fun w hw _ ↦ by simpa [mul_assoc] using heatShootZero_hasDerivAt hB hT hw)
      (fun w hw _ ↦ by simpa [mul_assoc] using yHeat_hasDerivAt hB hT hw)
      (fun z _ ↦ mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith [heatDelta_pos hB hT])) hB.le)
      x hx ⟨le_rfl, hyT⟩

private lemma heatShootPos_le_yHeat {B T δ : ℝ} (hB : 0 < B) (hT : 1 < T)
    (hδ_le : heatDelta B T ≤ δ)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..T, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + δ))⁻¹) :
    ∀ x ∈ Icc 0 1, heatShootPos B T δ x ≤ yHeat B T x := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (heatDelta_pos hB hT) hδ_le
  refine fun x hx ↦ firstOrderIVP_backward_comparison_le (r := -1) (T := T)
    (F := fun z ↦ B * Real.sqrt (heatPoly z + heatDelta B T))
    (G := fun z ↦ B * Real.sqrt (heatPoly z + δ)) (by linarith)
    (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn)
    (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn)
    (fun _ hz ↦ mul_pos hB (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) (heatDelta_pos hB hT))))
    (fun _ hz ↦ mul_pos hB (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) hδ_pos)))
    (yHeat_isHeatBVP hB hT).1
    (fun _ hw ↦ (heatShootPos_hasDerivWithinAt hB hT hδ_pos hI hw).continuousWithinAt)
    (yHeat_strictMonoOn hB hT).monotoneOn (heatShootPos_monotoneOn hB hT hδ_pos hI)
    (yHeat_one hB hT) (heatShootPos_at_one hB hT hδ_pos hI)
    (fun w hw _ ↦ by simpa [mul_assoc] using yHeat_hasDerivAt hB hT hw)
    (fun w hw _ ↦ by simpa [mul_assoc] using heatShootPos_hasDerivAt hB hT hδ_pos hI hw)
    (fun z _ ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hB.le)
    x hx (heatShootPos_mem_Icc hB hT hδ_pos hI hx)

/-- **Two-sided shooting enclosure**: `yRKMinus ≤ yHeat, yRK ≤ yRKPlus` on
`[0, 1]`, bounding `|yHeat B t⁻¹ x - yRK B t x|` by `yRKPlus B t x - yRKMinus B t x`. -/
theorem yRKMinus_le_yHeat_le_yRKPlus {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..t⁻¹,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z + deltaUpperBound B t))⁻¹) :
    ∀ x ∈ Set.Icc 0 1,
      yRKMinus B t x ≤ yHeat B t⁻¹ x ∧ yHeat B t⁻¹ x ≤ yRKPlus B t x ∧
      yRKMinus B t x ≤ yRK B t x ∧ yRK B t x ≤ yRKPlus B t x ∧
      |yHeat B t⁻¹ x - yRK B t x| ≤ yRKPlus B t x - yRKMinus B t x := by
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hmid := deltaMid_mem_Ioo hB ht0 ht1
  have hI_mid : 1 ≤ ∫ z in (-1 : ℝ)..t⁻¹,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z + deltaMid B t))⁻¹ :=
    hI.trans (shoot_integral_ge_of_le hB hT hmid.1 hmid.2.le)
  intro x hx
  have h1 : yRKMinus B t x ≤ yHeat B t⁻¹ x :=
    heatShootPos_le_yHeat hB hT (heatDelta_le_deltaUpperBound hB ht0 ht1) hI x hx
  have h2 : yHeat B t⁻¹ x ≤ yRKPlus B t x := yHeat_le_heatShootZero hB hT x hx
  have h3 : yRKMinus B t x ≤ yRK B t x :=
    heatShootPos_le_of_le hB hT hmid.1 hmid.2.le hI x hx
  have h4 : yRK B t x ≤ yRKPlus B t x :=
    heatShootPos_le_heatShootZero hB hT hmid.1 hI_mid x hx
  refine ⟨h1, h2, h3, h4, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Physical-temperature shooting error bound for `uHeat b t (1 - x) ≈ t * yRK` on `[0, 1]`. -/
theorem abs_uHeat_sub_rk_le {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..t⁻¹,
      (Real.sqrt 2 * scaledParam b t *
        Real.sqrt (heatPoly z + deltaUpperBound (scaledParam b t) t))⁻¹)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |uHeat b t (1 - x) - t * yRK (scaledParam b t) t x| ≤
      t * (yRKPlus (scaledParam b t) t x - yRKMinus (scaledParam b t) t x) := by
  have herr := (yRKMinus_le_yHeat_le_yRKPlus (scaledParam_pos hb ht0) ht0 ht1 hI x hx).2.2.2.2
  rw [uHeat_def, sub_sub_cancel, ← mul_sub, abs_mul, abs_of_pos ht0]
  exact mul_le_mul_of_nonneg_left herr ht0.le

private lemma convex_sub_zero_le_at_zero {g : ℝ → ℝ} (hg : ConvexOn ℝ (Icc 0 1) g)
    (hg1 : g 1 = 0) (hg0 : 0 ≤ g 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    g x ≤ g 0 := by
  have hcomb := hg.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simp only [smul_eq_mul, hg1, mul_zero, add_zero, zero_add, mul_one] at hcomb
  nlinarith [hx.1]

/-- **Maximum shooting error at `x = 0`**: `yRKPlus B t x - yRKMinus B t x`
attains its maximum on `[0, 1]` at `x = 0`. -/
theorem rkError_max_at_zero {B t : ℝ} (hB : 0 < B) (ht0 : 0 < t) (ht1 : t < 1)
    (hI : 1 ≤ ∫ z in (-1 : ℝ)..t⁻¹,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z + deltaUpperBound B t))⁻¹) :
    ∀ x ∈ Set.Icc 0 1, yRKPlus B t x - yRKMinus B t x ≤ yRKPlus B t 0 - yRKMinus B t 0 := by
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hΔ : 0 < deltaUpperBound B t :=
    lt_trans (deltaMid_mem_Ioo hB ht0 ht1).1 (deltaMid_mem_Ioo hB ht0 ht1).2
  have hbvp := yHeat_isHeatBVP hB hT
  have henc := yRKMinus_le_yHeat_le_yRKPlus hB ht0 ht1 hI
  have hcont_p : ContinuousOn (yRKPlus B t) (Icc 0 1) :=
    fun _ hx ↦ (heatShootZero_hasDerivWithinAt hB hT hx).continuousWithinAt
  have hcont_m : ContinuousOn (yRKMinus B t) (Icc 0 1) :=
    fun _ hx ↦ (heatShootPos_hasDerivWithinAt hB hT hΔ hI hx).continuousWithinAt
  have hconv1 : ConvexOn ℝ (Icc 0 1) (fun x ↦ yRKPlus B t x - yHeat B t⁻¹ x) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun x ↦ deriv (yRKPlus B t) x - deriv (yHeat B t⁻¹) x)
      (f'' := fun x ↦ 5 * B ^ 2 * (yRKPlus B t x ^ 4 - 1) - 5 * B ^ 2 * (yHeat B t⁻¹ x ^ 4 - 1))
      (hcont_p.sub hbvp.1)
      (by rw [interior_Icc]; intro x hx
          exact ((heatShootZero_hasDerivAt hB hT hx).deriv ▸
            heatShootZero_hasDerivAt hB hT hx |>.sub (hbvp.2.2.1 x hx).1).hasDerivWithinAt)
      (by rw [interior_Icc]; intro x hx
          exact ((heatShootZero_hasDerivAt_second hB hT hx).sub
            (hbvp.2.2.1 x hx).2).hasDerivWithinAt) ?_
    rw [interior_Icc]; intro x hx
    have hy_ge1 : 1 ≤ yHeat B t⁻¹ x := (hbvp.2.1 x (Ioo_subset_Icc_self hx)).1
    have hy_le : yHeat B t⁻¹ x ≤ yRKPlus B t x := (henc x (Ioo_subset_Icc_self hx)).2.1
    have hpow4 : yHeat B t⁻¹ x ^ 4 ≤ yRKPlus B t x ^ 4 :=
      pow_le_pow_left₀ (by linarith) hy_le 4
    nlinarith [sq_nonneg B]
  have hconv2 : ConvexOn ℝ (Icc 0 1) (fun x ↦ yHeat B t⁻¹ x - yRKMinus B t x) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun x ↦ deriv (yHeat B t⁻¹) x - deriv (yRKMinus B t) x)
      (f'' := fun x ↦ 5 * B ^ 2 * (yHeat B t⁻¹ x ^ 4 - 1) - 5 * B ^ 2 * (yRKMinus B t x ^ 4 - 1))
      (hbvp.1.sub hcont_m)
      (by rw [interior_Icc]; intro x hx
          exact ((hbvp.2.2.1 x hx).1.sub ((heatShootPos_hasDerivAt hB hT hΔ hI hx).deriv ▸
            heatShootPos_hasDerivAt hB hT hΔ hI hx)).hasDerivWithinAt)
      (by rw [interior_Icc]; intro x hx
          exact ((hbvp.2.2.1 x hx).2.sub
            (heatShootPos_hasDerivAt_second hB hT hΔ hI hx)).hasDerivWithinAt) ?_
    rw [interior_Icc]; intro x hx
    have hx_c := Ioo_subset_Icc_self hx
    have hy_ge1 : 1 ≤ yHeat B t⁻¹ x := (hbvp.2.1 x hx_c).1
    have hrm_ge : -1 ≤ yRKMinus B t x := (heatShootPos_mem_Icc hB hT hΔ hI hx_c).1
    have hrm_le : yRKMinus B t x ≤ yHeat B t⁻¹ x := (henc x hx_c).1
    have habs : |yRKMinus B t x| ≤ |yHeat B t⁻¹ x| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ yHeat B t⁻¹ x), abs_le]; exact ⟨by linarith, hrm_le⟩
    have hsq : yRKMinus B t x ^ 2 ≤ yHeat B t⁻¹ x ^ 2 := sq_le_sq.mpr habs
    have hpow4 : yRKMinus B t x ^ 4 ≤ yHeat B t⁻¹ x ^ 4 := by
      have : (yRKMinus B t x ^ 2) ^ 2 ≤ (yHeat B t⁻¹ x ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      linarith [show (yRKMinus B t x ^ 2) ^ 2 = yRKMinus B t x ^ 4 by ring,
        show (yHeat B t⁻¹ x ^ 2) ^ 2 = yHeat B t⁻¹ x ^ 4 by ring]
    nlinarith [sq_nonneg B]
  have hz1 : (yRKPlus B t 1 - yHeat B t⁻¹ 1) = 0 := by
    dsimp [yRKPlus]; rw [heatShootZero_at_one hB hT, yHeat_one hB hT, sub_self]
  have hz2 : (yHeat B t⁻¹ 1 - yRKMinus B t 1) = 0 := by
    dsimp [yRKMinus]; rw [yHeat_one hB hT, heatShootPos_at_one hB hT hΔ hI, sub_self]
  intro x hx
  have hle1 := convex_sub_zero_le_at_zero hconv1 hz1
    (sub_nonneg.mpr (henc 0 ⟨le_rfl, zero_le_one⟩).2.1) hx
  have hle2 := convex_sub_zero_le_at_zero hconv2 hz2
    (sub_nonneg.mpr (henc 0 ⟨le_rfl, zero_le_one⟩).1) hx
  linarith

private lemma inv_sqrt_quad_add_integral_bounds {a b B c Δ : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hΔ : 0 < Δ) (hs : a + Real.sqrt Δ ≤ b) :
    (Real.sqrt 2 * B * Real.sqrt (c + 1))⁻¹ * Real.log ((b - a) / Real.sqrt Δ) ≤
      ∫ z in a..b, (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹ ∧
    ∫ z in a..b, (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹ ≤
      1 / (Real.sqrt 2 * B) +
        (Real.sqrt 2 * B * Real.sqrt c)⁻¹ * Real.log ((b - a) / Real.sqrt Δ) := by
  have hrtΔ : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hle_split : a ≤ a + Real.sqrt Δ := by linarith
  have hcont : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹)
      (Icc a b) :=
    (continuousOn_const.mul ((continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).pow 2)).add continuousOn_const).sqrt).inv₀
      fun z _ ↦ by
        have hp : 0 < c * (z - a) ^ 2 + Δ := by positivity
        exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc le_rfl hs)).intervalIntegrable_of_Icc (μ := volume) hle_split)
    ((hcont.mono (Icc_subset_Icc hle_split le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs)
  have hlog_eval : ∀ {d : ℝ}, 0 < d →
      ∫ z in (a + Real.sqrt Δ)..b, (Real.sqrt 2 * B * Real.sqrt (d * (z - a) ^ 2))⁻¹ =
        (Real.sqrt 2 * B * Real.sqrt d)⁻¹ * Real.log ((b - a) / Real.sqrt Δ) := by
    intro d hd_pos
    let K := Real.sqrt 2 * B * Real.sqrt d
    have hK : 0 < K := by positivity
    have hd : ∀ z ∈ Icc (a + Real.sqrt Δ) b, HasDerivAt (fun u ↦ K⁻¹ * Real.log (u - a))
        ((Real.sqrt 2 * B * Real.sqrt (d * (z - a) ^ 2))⁻¹) z := by
      intro z hz; have hza : 0 < z - a := by linarith [hz.1]
      refine ((((hasDerivAt_id z).sub_const a).log hza.ne').const_mul K⁻¹).congr_deriv ?_
      rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hza.le]; dsimp [K]; field_simp [hza.ne', hK.ne']
    have hc2 : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (d * (z - a) ^ 2))⁻¹)
        (Icc (a + Real.sqrt Δ) b) := by
      refine (continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2)).sqrt)).inv₀ fun z hz ↦ ?_
      have hza : 0 < z - a := by linarith [hz.1]
      have hp : 0 < d * (z - a) ^ 2 := by positivity
      exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (Ioo_subset_Icc_self hz)) (hc2.intervalIntegrable_of_Icc hs),
      add_sub_cancel_left, ← mul_sub, Real.log_div (by linarith) hrtΔ.ne']
  have hleft_nn : 0 ≤ ∫ z in a..(a + Real.sqrt Δ),
      (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹ :=
    intervalIntegral.integral_nonneg hle_split fun _ _ ↦ inv_nonneg.mpr (by positivity)
  have hleft_ub : ∫ z in a..(a + Real.sqrt Δ),
      (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹ ≤ 1 / (Real.sqrt 2 * B) := by
    have hm : ∫ z in a..(a + Real.sqrt Δ),
        (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹ ≤
        ∫ _ in a..(a + Real.sqrt Δ), (Real.sqrt 2 * B * Real.sqrt Δ)⁻¹ :=
      intervalIntegral.integral_mono_on hle_split
        ((hcont.mono (Icc_subset_Icc le_rfl hs)).intervalIntegrable_of_Icc (μ := volume) hle_split)
        intervalIntegrable_const fun z _ ↦ inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z - a)]))
            (by positivity))
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm
    have hcv : Real.sqrt Δ * (Real.sqrt 2 * B * Real.sqrt Δ)⁻¹ = 1 / (Real.sqrt 2 * B) := by
      field_simp [hB.ne', hrtΔ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    linarith
  have hright_lb : ∫ z in (a + Real.sqrt Δ)..b,
      (Real.sqrt 2 * B * Real.sqrt ((c + 1) * (z - a) ^ 2))⁻¹ ≤
      ∫ z in (a + Real.sqrt Δ)..b,
      (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹ := by
    have hc2 : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt ((c + 1) * (z - a) ^ 2))⁻¹)
        (Icc (a + Real.sqrt Δ) b) := by
      refine (continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2)).sqrt)).inv₀ fun z hz ↦ ?_
      have hza : 0 < z - a := by linarith [hz.1]
      have hp : 0 < (c + 1) * (z - a) ^ 2 := by positivity
      exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne'
    refine intervalIntegral.integral_mono_on hs (hc2.intervalIntegrable_of_Icc hs)
      ((hcont.mono (Icc_subset_Icc hle_split le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs)
      fun z hz ↦ ?_
    have hza : 0 < z - a := by linarith [hz.1]
    have hp : 0 < c * (z - a) ^ 2 + Δ := by positivity
    have hΔ_le : Δ ≤ (z - a) ^ 2 := by
      rw [← Real.sq_sqrt hΔ.le]; exact pow_le_pow_left₀ hrtΔ.le (by linarith [hz.1]) 2
    exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hp))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by positivity))
  have hright_ub : ∫ z in (a + Real.sqrt Δ)..b,
      (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2 + Δ))⁻¹ ≤
      ∫ z in (a + Real.sqrt Δ)..b,
      (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2))⁻¹ := by
    have hc2 : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (c * (z - a) ^ 2))⁻¹)
        (Icc (a + Real.sqrt Δ) b) := by
      refine (continuousOn_const.mul ((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2)).sqrt)).inv₀ fun z hz ↦ ?_
      have hza : 0 < z - a := by linarith [hz.1]
      have hp : 0 < c * (z - a) ^ 2 := by positivity
      exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne'
    refine intervalIntegral.integral_mono_on hs
      ((hcont.mono (Icc_subset_Icc hle_split le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs)
      (hc2.intervalIntegrable_of_Icc hs) fun z hz ↦ ?_
    have hza : 0 < z - a := by linarith [hz.1]
    have hp : 0 < c * (z - a) ^ 2 := by positivity
    exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hp))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
  rw [hlog_eval (by linarith : 0 < c + 1)] at hright_lb
  rw [hlog_eval hc] at hright_ub
  exact ⟨by linarith, by linarith⟩

private lemma inv_sqrt_quad_sub_integral_le {a B c Δ : ℝ} (hB : 0 < B) (hc : 0 < c) (hΔ : 0 < Δ)
    (hs : a ≤ 1 - Real.sqrt Δ) :
    ∫ z in a..1, (Real.sqrt 2 * B * Real.sqrt (c * (1 - z) ^ 2 + Δ))⁻¹ ≤
      1 / (Real.sqrt 2 * B) +
        (Real.sqrt 2 * B * Real.sqrt c)⁻¹ * Real.log ((1 - a) / Real.sqrt Δ) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u ↦ (Real.sqrt 2 * B * Real.sqrt (c * u ^ 2 + Δ))⁻¹) (1 : ℝ) (a := a) (b := 1)
  simp only [sub_self] at hcomp
  have hub := (inv_sqrt_quad_add_integral_bounds (a := 0) (b := 1 - a) hB hc hΔ
    (by linarith)).2
  simp only [sub_zero] at hub
  exact hcomp.trans_le hub

private lemma deltaUpperBound_99_100_sqrt_bounds {B : ℝ} (hB50 : 50 ≤ B) :
    let Δ := deltaUpperBound B (99 / 100)
    0 < Real.sqrt Δ ∧
    Real.sqrt Δ ≤ 10 * B⁻¹ * Real.exp (-3 * B) ∧
    Real.sqrt Δ < Real.exp (-(28 / 10) * B) ∧
    Real.sqrt Δ ≤ 1 / 99 := by
  intro Δ
  have hB_pos : 0 < B := by linarith
  have ht0 : (0 : ℝ) < 99 / 100 := by norm_num
  have ht1 : (99 : ℝ) / 100 < 1 := by norm_num
  have hΔ_pos : 0 < Δ := lt_trans (deltaMid_mem_Ioo hB_pos ht0 ht1).1
    (deltaMid_mem_Ioo hB_pos ht0 ht1).2
  have hrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hΔ_ub : Δ ≤ 100 * B ^ (-2 : ℝ) * Real.exp (-6 * B) :=
    deltaUpperBound_le_hundred_mul_exp (by linarith) ht0 ht1
  have hB2 : B ^ (-2 : ℝ) = (B ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hB_pos.le, Real.rpow_ofNat]
  have he6 : Real.exp (-6 * B) = Real.exp (-3 * B) ^ 2 := by
    rw [show -6 * B = -3 * B + -3 * B by ring, Real.exp_add, sq]
  rw [hB2, he6] at hΔ_ub
  have hsq : Real.sqrt Δ ^ 2 ≤ (10 * B⁻¹ * Real.exp (-3 * B)) ^ 2 := by
    rw [Real.sq_sqrt hΔ_pos.le]
    linarith [show (10 * B⁻¹ * Real.exp (-3 * B)) ^ 2 = 100 * (B ^ 2)⁻¹ * Real.exp (-3 * B) ^ 2
      by ring]
  have hdiff_nn : 0 ≤ (10 * B⁻¹ * Real.exp (-3 * B) - Real.sqrt Δ) *
      (10 * B⁻¹ * Real.exp (-3 * B) + Real.sqrt Δ) := by linarith
  have hsum_pos : 0 < 10 * B⁻¹ * Real.exp (-3 * B) + Real.sqrt Δ := by positivity
  have hrtΔ_ub : Real.sqrt Δ ≤ 10 * B⁻¹ * Real.exp (-3 * B) := by nlinarith
  have hrtΔ_lt_e28 : Real.sqrt Δ < Real.exp (-(28 / 10) * B) := by
    calc Real.sqrt Δ
        ≤ 10 * B⁻¹ * Real.exp (-3 * B) := hrtΔ_ub
      _ < Real.exp ((2 / 10) * B) * Real.exp (-3 * B) := by
          have : 10 * B⁻¹ < Real.exp ((2 / 10) * B) := by
            have : 10 * B⁻¹ ≤ 10 * 50⁻¹ := by gcongr
            linarith [Real.add_one_le_exp ((2 / 10) * B)]
          exact mul_lt_mul_of_pos_right this (Real.exp_pos _)
      _ = Real.exp (-(28 / 10) * B) := by rw [← Real.exp_add]; congr 1; ring
  have hrtΔ_lt99 : Real.sqrt Δ ≤ 1 / 99 := by
    have he28 : (28 / 10) * B + 1 ≤ Real.exp ((28 / 10) * B) :=
      Real.add_one_le_exp ((28 / 10) * B)
    have hinv : Real.exp (-(28 / 10) * B) ≤ (1 + (28 / 10) * B)⁻¹ := by
      rw [show -(28 / 10) * B = -((28 / 10) * B) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith)
    have hinv99 : (1 + (28 / 10) * B)⁻¹ ≤ 1 / 99 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact ⟨hrtΔ_pos, hrtΔ_ub, hrtΔ_lt_e28, hrtΔ_lt99⟩

private lemma shoot_integral_99_100_ge_one {B : ℝ} (hB50 : 50 ≤ B) :
    1 ≤ ∫ z in (-1 : ℝ)..((99 : ℝ) / 100)⁻¹,
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z + deltaUpperBound B (99 / 100)))⁻¹ := by
  have hB_pos : 0 < B := by linarith
  set Δ := deltaUpperBound B (99 / 100)
  obtain ⟨hrtΔ_pos, hrtΔ_ub, _, hrtΔ_lt99⟩ := deltaUpperBound_99_100_sqrt_bounds hB50
  have hΔ_pos : 0 < Δ := by
    have : 0 < Real.sqrt Δ ^ 2 := sq_pos_of_pos hrtΔ_pos
    rwa [Real.sq_sqrt (by
      have := deltaMid_mem_Ioo hB_pos (by norm_num : (0 : ℝ) < 99 / 100) (by norm_num)
      linarith [this.1, this.2])] at this
  have hT_eq : ((99 : ℝ) / 100)⁻¹ = 100 / 99 := by norm_num
  rw [hT_eq]
  have hcont : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹)
      (Icc (-1) (100 / 99)) :=
    (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn).inv₀
      fun z hz ↦ (mul_pos (by positivity) (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) hΔ_pos))).ne'
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc le_rfl
      (by norm_num : (1 : ℝ) ≤ 100 / 99))).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    ((hcont.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc le_rfl
      (by norm_num : (0 : ℝ) ≤ 100 / 99))).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    ((hcont.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0)
      (by norm_num : (1 : ℝ) ≤ 100 / 99))).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
  have hnn : 0 ≤ ∫ z in (-1 : ℝ)..0, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ inv_nonneg.mpr (by positivity)
  have hlog_ge0 : 3 * B ≤ Real.log ((1 - 0) / Real.sqrt Δ) := by
    rw [Real.le_log_iff_exp_le (div_pos (by norm_num) hrtΔ_pos), le_div_iff₀ hrtΔ_pos]
    calc Real.exp (3 * B) * Real.sqrt Δ
        ≤ Real.exp (3 * B) * (10 * B⁻¹ * Real.exp (-3 * B)) := by gcongr
      _ = 10 * B⁻¹ * (Real.exp (3 * B) * Real.exp (-3 * B)) := by ring
      _ = 10 * B⁻¹ := by
          rw [← Real.exp_add, show 3 * B + -3 * B = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ 10 * 50⁻¹ := by gcongr
      _ ≤ 1 - 0 := by norm_num
  have hlog_ge : 2 * B ≤ Real.log ((100 / 99 - 1) / Real.sqrt Δ) := by
    rw [Real.le_log_iff_exp_le (div_pos (by norm_num) hrtΔ_pos), le_div_iff₀ hrtΔ_pos]
    have he40 : (841 : ℝ) ≤ Real.exp ((8 / 10) * B) := by
      have hq := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (8 / 10) * B) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hq
      norm_num at hq
      have hB40 : (40 : ℝ) ≤ (8 / 10) * B := by linarith
      have hsq40 : (40 : ℝ) ^ 2 ≤ ((8 / 10) * B) ^ 2 := pow_le_pow_left₀ (by norm_num) hB40 2
      linarith
    calc Real.exp (2 * B) * Real.sqrt Δ
        ≤ Real.exp (2 * B) * (10 * B⁻¹ * Real.exp (-3 * B)) := by gcongr
      _ = (10 * B⁻¹) * (Real.exp (2 * B) * Real.exp (-3 * B)) := by ring
      _ = (10 * B⁻¹) * Real.exp (-((8 / 10) * B) + -((2 / 10) * B)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ 1 * (Real.exp (-((8 / 10) * B)) * 1) := by
          rw [Real.exp_add]
          have h1 : 10 * B⁻¹ ≤ 1 := by
            have : 10 * B⁻¹ ≤ 10 * 50⁻¹ := by gcongr
            linarith
          have h2 : Real.exp (-((2 / 10) * B)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          gcongr
      _ = (Real.exp ((8 / 10) * B))⁻¹ := by rw [Real.exp_neg]; ring
      _ ≤ 841⁻¹ := inv_anti₀ (by norm_num) he40
      _ ≤ 100 / 99 - 1 := by norm_num
  have h_int_01 : 3 / 5 ≤ ∫ z in (0 : ℝ)..1, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ := by
    have hm : ∫ z in (0 : ℝ)..1, (Real.sqrt 2 * B * Real.sqrt (10 * (1 - z) ^ 2 + Δ))⁻¹ ≤
        ∫ z in (0 : ℝ)..1, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ :=
      intervalIntegral.integral_mono_on zero_le_one
        (((continuousOn_const.mul ((continuousOn_const.mul
          ((continuousOn_const.sub continuousOn_id).pow 2)).add continuousOn_const).sqrt).inv₀
          fun z _ ↦ by
            have hp : 0 < 10 * (1 - z) ^ 2 + Δ := by positivity
            exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne').intervalIntegrable_of_Icc
          zero_le_one)
        ((hcont.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0)
          (by norm_num : (1 : ℝ) ≤ 100 / 99))).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        fun z hz ↦ by
          have hpoly_le : heatPoly z ≤ 10 * (1 - z) ^ 2 := by
            rw [heatPoly_eq_mul]
            have h3 := pow_le_pow_left₀ hz.1 hz.2 3
            have h2 := pow_le_pow_left₀ hz.1 hz.2 2
            nlinarith [sq_nonneg (1 - z), hz.1]
          exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr
            (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith [hz.1])) hΔ_pos)))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (Real.sqrt 2 * B * Real.sqrt (10 * u ^ 2 + Δ))⁻¹) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    have hge := (inv_sqrt_quad_add_integral_bounds (a := 0) (b := 1) (c := 10)
      hB_pos (by norm_num) hΔ_pos (by linarith)).1
    simp only [sub_zero] at hge
    rw [hcomp] at hm
    have hrt22 : Real.sqrt 2 * Real.sqrt (10 + 1) ≤ 5 := by
      have : (Real.sqrt 2 * Real.sqrt (10 + 1)) ^ 2 ≤ 5 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (10 + 1)]
    have hq : 3 / 5 ≤ (Real.sqrt 2 * B * Real.sqrt (10 + 1))⁻¹ * (3 * B) := by
      have : (Real.sqrt 2 * B * Real.sqrt (10 + 1))⁻¹ * (3 * B) =
          3 / (Real.sqrt 2 * Real.sqrt (10 + 1)) := by
        field_simp [hB_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10 + 1)).ne']
      rw [this, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    simp only [sub_zero] at hlog_ge0
    exact hq.trans ((mul_le_mul_of_nonneg_left hlog_ge0 (by positivity)).trans (hge.trans hm))
  have h_int_1T : 2 / 5 ≤ ∫ z in (1 : ℝ)..(100 / 99),
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ := by
    have hm : ∫ z in (1 : ℝ)..(100 / 99),
        (Real.sqrt 2 * B * Real.sqrt (11 * (z - 1) ^ 2 + Δ))⁻¹ ≤
        ∫ z in (1 : ℝ)..(100 / 99), (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ :=
      intervalIntegral.integral_mono_on (by norm_num)
        (((continuousOn_const.mul ((continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).pow 2)).add continuousOn_const).sqrt).inv₀
          fun z _ ↦ by
            have hp : 0 < 11 * (z - 1) ^ 2 + Δ := by positivity
            exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne').intervalIntegrable_of_Icc
          (by norm_num))
        ((hcont.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
        fun z hz ↦ by
          have hpoly_le : heatPoly z ≤ 11 * (z - 1) ^ 2 := by
            rw [heatPoly_eq_mul]
            have h3 := pow_le_pow_left₀ (by linarith [hz.1]) hz.2 3
            have h2 := pow_le_pow_left₀ (by linarith [hz.1]) hz.2 2
            nlinarith [sq_nonneg (z - 1), hz.2]
          exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr
            (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le (by linarith [hz.1])) hΔ_pos)))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
    have hge := (inv_sqrt_quad_add_integral_bounds (a := 1) (b := 100 / 99) (c := 11)
      hB_pos (by norm_num) hΔ_pos (by linarith)).1
    have hrt24 : Real.sqrt 2 * Real.sqrt (11 + 1) ≤ 5 := by
      have : (Real.sqrt 2 * Real.sqrt (11 + 1)) ^ 2 ≤ 5 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (11 + 1)]
    have hq : 2 / 5 ≤ (Real.sqrt 2 * B * Real.sqrt (11 + 1))⁻¹ * (2 * B) := by
      have : (Real.sqrt 2 * B * Real.sqrt (11 + 1))⁻¹ * (2 * B) =
          2 / (Real.sqrt 2 * Real.sqrt (11 + 1)) := by
        field_simp [hB_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 11 + 1)).ne']
      rw [this, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact hq.trans ((mul_le_mul_of_nonneg_left hlog_ge (by positivity)).trans (hge.trans hm))
  linarith

private lemma log_inv_sqrt_deltaUpperBound_99_100_le {B : ℝ} (hB50 : 50 ≤ B) :
    Real.log (1 / Real.sqrt (deltaUpperBound B (99 / 100))) ≤
      2 * Real.artanh (((99 : ℝ) / 100) ^ ((3 : ℝ) / 2)) + (35 / 10) * B := by
  have hB_pos : 0 < B := by linarith
  have ht0 : (0 : ℝ) < 99 / 100 := by norm_num
  have ht1 : (99 : ℝ) / 100 < 1 := by norm_num
  have hT : (1 : ℝ) < ((99 : ℝ) / 100)⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hεC : (1 : ℝ) * 1 < (((99 : ℝ) / 100)⁻¹) ^ ((3 : ℝ) / 2) := by
    simpa using Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 3 / 2)
  have hq_lo : Real.sqrt (9 / 10) < tildeQPlus (99 / 100) := (tildeQPlus_mem_Ioo ht0 ht1).1
  have hq_pos : 0 < tildeQPlus (99 / 100) := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hq_lo
  have hq_tilde_pos : 0 < tildeBPlus B (99 / 100) := div_pos hB_pos hq_pos
  set C₀ := 2 * Real.artanh (((99 : ℝ) / 100) ^ ((3 : ℝ) / 2))
  set u := Real.artanh (((99 : ℝ) / 100) ^ ((3 : ℝ) / 2)) +
    (3 / 2) * Real.sqrt 2 * tildeBPlus B (99 / 100) * (1 - 1 / 4)
  have hu_ub : 2 * u ≤ C₀ + (34 / 10) * B := by
    have hq_inv : (tildeQPlus (99 / 100))⁻¹ < Real.sqrt (10 / 9) := by
      rw [inv_lt_comm₀ hq_pos (Real.sqrt_pos.mpr (by norm_num))]
      calc (Real.sqrt (10 / 9))⁻¹ = Real.sqrt ((10 / 9)⁻¹) := (Real.sqrt_inv (10 / 9)).symm
        _ = Real.sqrt (9 / 10) := by norm_num
        _ < tildeQPlus (99 / 100) := hq_lo
    have htB_sharp : tildeBPlus B (99 / 100) < B * Real.sqrt (10 / 9) := by
      rw [tildeBPlus_def, div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hq_inv hB_pos
    have hc34 : (9 / 4 : ℝ) * Real.sqrt 2 * Real.sqrt (10 / 9) ≤ 34 / 10 := by
      have : ((9 / 4 : ℝ) * Real.sqrt 2 * Real.sqrt (10 / 9)) ^ 2 ≤ (34 / 10 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (10 / 9)]
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hprod_lt : (9 / 4 : ℝ) * Real.sqrt 2 * tildeBPlus B (99 / 100) < (34 / 10) * B := by
      calc (9 / 4 : ℝ) * Real.sqrt 2 * tildeBPlus B (99 / 100)
          < (9 / 4 : ℝ) * Real.sqrt 2 * (B * Real.sqrt (10 / 9)) := by gcongr
        _ = ((9 / 4 : ℝ) * Real.sqrt 2 * Real.sqrt (10 / 9)) * B := by ring
        _ ≤ (34 / 10) * B := mul_le_mul_of_nonneg_right hc34 hB_pos.le
    change 2 * (Real.artanh (((99 : ℝ) / 100) ^ ((3 : ℝ) / 2)) +
      (3 / 2) * Real.sqrt 2 * tildeBPlus B (99 / 100) * (1 - 1 / 4)) ≤
      2 * Real.artanh (((99 : ℝ) / 100) ^ ((3 : ℝ) / 2)) + (34 / 10) * B
    linarith [show 2 * ((3 / 2 : ℝ) * Real.sqrt 2 * tildeBPlus B (99 / 100) * (1 - 1 / 4)) =
      (9 / 4 : ℝ) * Real.sqrt 2 * tildeBPlus B (99 / 100) by ring]
  have hu_pos : 0 < u := by
    have hs0 : (0 : ℝ) < ((99 : ℝ) / 100) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    have hs1 : ((99 : ℝ) / 100) ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
    have hart : 0 < Real.artanh (((99 : ℝ) / 100) ^ ((3 : ℝ) / 2)) :=
      lt_of_lt_of_le hs0 (Real.self_le_artanh hs0.le hs1)
    have ht2 : 0 < (3 / 2) * Real.sqrt 2 * tildeBPlus B (99 / 100) * (1 - 1 / 4) := by positivity
    exact add_pos hart ht2
  set Y := yTildePlus B (99 / 100) (1 / 4)
  have hY_gt1 : 1 < Y := by
    have h0 := yTildePlus_at_zero_gt_one hB_pos ht0 ht1
    have hm : yTildePlus B (99 / 100) 0 ≤ yTildePlus B (99 / 100) (1 / 4) := by
      rw [yTildePlus_eq_yDeformed hB_pos ht0 ht1 zero_le_one,
        yTildePlus_eq_yDeformed hB_pos ht0 ht1 (by norm_num : (1 / 4 : ℝ) ≤ 1)]
      exact (strictMonoOn_yDeformed hq_tilde_pos zero_lt_one zero_lt_one
        hεC).monotoneOn zero_le_one (by norm_num) (by norm_num)
    exact lt_of_lt_of_le h0 hm
  have hY_le2 : Y ≤ 2 := by
    have hm : yTildePlus B (99 / 100) (1 / 4) ≤ ((99 : ℝ) / 100)⁻¹ := by
      rw [yTildePlus_eq_yDeformed hB_pos ht0 ht1 (by norm_num : (1 / 4 : ℝ) ≤ 1)]
      exact yDeformed_le hq_tilde_pos zero_lt_one zero_lt_one hεC
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
    linarith [show ((99 : ℝ) / 100)⁻¹ ≤ 2 by norm_num]
  have hY_pos : 0 < Y := zero_lt_one.trans hY_gt1
  have hZ_eq : Y ^ ((3 : ℝ) / 2) = 1 + 2 / (Real.exp (2 * u) - 1) := by
    have hth_pos : 0 < Real.tanh u := tanh_pos_of_pos hu_pos
    have hth_eq : Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
      have he2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
      rw [Real.tanh_eq, Real.exp_neg, he2]; field_simp [(Real.exp_pos u).ne']
    have hpow : Y ^ ((3 : ℝ) / 2) = (Real.tanh u)⁻¹ := by
      change ((Real.tanh u) ^ (-(2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = _
      rw [← Real.rpow_mul hth_pos.le, show (-(2 : ℝ) / 3) * ((3 : ℝ) / 2) = -1 by ring,
        Real.rpow_neg_one]
    rw [hpow, hth_eq, inv_div]
    have hden : Real.exp (2 * u) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
    field_simp [hden]; ring
  have hZ_sub : 2 / Real.exp (C₀ + (34 / 10) * B) ≤ Y ^ ((3 : ℝ) / 2) - 1 := by
    rw [hZ_eq, add_sub_cancel_left]
    exact div_le_div_of_nonneg_left zero_le_two
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
      (by linarith [Real.exp_le_exp.mpr hu_ub])
  have hY_sub : 4 / (7 * Real.exp (C₀ + (34 / 10) * B)) ≤ Y - 1 := by
    have hZ_sq : (Y ^ ((3 : ℝ) / 2)) ^ 2 = Y ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; norm_num
    have hZ_gt1 : 1 < Y ^ ((3 : ℝ) / 2) := by
      rw [hZ_eq]
      have hpos : 0 < 2 / (Real.exp (2 * u) - 1) :=
        div_pos zero_lt_two (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
      linarith
    have hZ2 : 2 * (Y ^ ((3 : ℝ) / 2) - 1) ≤ Y ^ 3 - 1 := by
      rw [← hZ_sq]; nlinarith
    have hquad_lt : Y ^ 2 + Y + 1 ≤ 7 := by nlinarith
    have hY3_le : Y ^ 3 - 1 ≤ (Y - 1) * 7 := by
      have : Y ^ 3 - 1 = (Y - 1) * (Y ^ 2 + Y + 1) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hquad_lt (by linarith)
    have hchain : 4 / Real.exp (C₀ + (34 / 10) * B) ≤ (Y - 1) * 7 := by
      linarith [show 2 * (2 / Real.exp (C₀ + (34 / 10) * B)) =
        4 / Real.exp (C₀ + (34 / 10) * B) by ring]
    have hE_pos : 0 < Real.exp (C₀ + (34 / 10) * B) := Real.exp_pos _
    have hchain' : 4 ≤ ((Y - 1) * 7) * Real.exp (C₀ + (34 / 10) * B) := by
      rwa [div_le_iff₀ hE_pos] at hchain
    rw [div_le_iff₀ (by positivity)]
    linarith [show (Y - 1) * (7 * Real.exp (C₀ + (34 / 10) * B)) =
      ((Y - 1) * 7) * Real.exp (C₀ + (34 / 10) * B) by ring]
  have hrtΔ_pos : 0 < Real.sqrt (deltaUpperBound B (99 / 100)) :=
    (deltaUpperBound_99_100_sqrt_bounds hB50).1
  have hrtΔ_eq :
      Real.sqrt (deltaUpperBound B (99 / 100)) = (Y - 1) / ((1 / 4) * Real.sqrt 2 * B) := by
    rw [deltaUpperBound_def, Real.sqrt_sq (div_nonneg (by linarith) (by positivity))]
  rw [Real.log_le_iff_le_exp (div_pos zero_lt_one hrtΔ_pos), div_le_iff₀ hrtΔ_pos, hrtΔ_eq]
  have hexp_ge : (7 / 4) * ((1 / 4) * Real.sqrt 2 * B) ≤ Real.exp ((1 / 10) * B) := by
    have hq := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (1 / 10) * B) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hq
    norm_num at hq
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have hB2 : 50 ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB50 2
    have hB3 : 2500 * B ≤ B ^ 3 := by
      calc 2500 * B = 50 ^ 2 * B := by norm_num
        _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_right hB2 hB_pos.le
        _ = B ^ 3 := by ring
    have hB4 : 125000 * B ≤ B ^ 4 := by
      calc 125000 * B = 50 * (2500 * B) := by ring
        _ ≤ B * B ^ 3 := mul_le_mul hB50 hB3 (by positivity) hB_pos.le
        _ = B ^ 4 := by ring
    have hsq2 : (1 / 4) * B ≤ (1 / 10 * B) ^ 2 / 2 := by
      have : 50 * B ≤ B * B := mul_le_mul_of_nonneg_right hB50 hB_pos.le
      linarith [show (1 / 10 * B) ^ 2 / 2 = (B * B) / 200 by ring]
    have hcube3 : (5 / 12) * B ≤ (1 / 10 * B) ^ 3 / 6 := by
      linarith [show (1 / 10 * B) ^ 3 / 6 = B ^ 3 / 6000 by ring]
    have hquart4 : (25 / 48) * B ≤ (1 / 10 * B) ^ 4 / 24 := by
      linarith [show (1 / 10 * B) ^ 4 / 24 = B ^ 4 / 240000 by ring]
    have hlin : (7 / 4) * ((1 / 4) * Real.sqrt 2 * B) ≤ (7 / 8) * B := by
      have : (1 / 4) * Real.sqrt 2 * B ≤ (1 / 2) * B := by
        calc (1 / 4) * Real.sqrt 2 * B ≤ (1 / 4) * 2 * B := by gcongr
          _ = (1 / 2) * B := by ring
      linarith
    linarith
  calc (1 : ℝ)
      = ((7 / 4) * ((1 / 4) * Real.sqrt 2 * B) * Real.exp (C₀ + (34 / 10) * B)) *
          ((4 / (7 * Real.exp (C₀ + (34 / 10) * B))) / ((1 / 4) * Real.sqrt 2 * B)) := by
        field_simp [hB_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
          (Real.exp_pos (C₀ + (34 / 10) * B)).ne']
    _ ≤ (Real.exp ((1 / 10) * B) * Real.exp (C₀ + (34 / 10) * B)) *
          ((Y - 1) / ((1 / 4) * Real.sqrt 2 * B)) := by gcongr
    _ = Real.exp (C₀ + (35 / 10) * B) * ((Y - 1) / ((1 / 4) * Real.sqrt 2 * B)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **Corollary 3.3 erratum**: at `t = 99/100`, the shooting error
`yRKPlus B (99/100) 0 - yRKMinus B (99/100) 0` decays slower than `exp(-2.8 B)` and is not
`O(exp(-3 B))` as `B → ∞`. -/
theorem rkError_at_zero_not_O_exp_neg_three :
    ∀ M > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      1 ≤ ∫ z in (-1 : ℝ)..((99 : ℝ) / 100)⁻¹,
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z + deltaUpperBound B (99 / 100)))⁻¹ ∧
      M * Real.exp (-3 * B) < yRKPlus B (99 / 100) 0 - yRKMinus B (99 / 100) 0 := by
  intro M hM
  let t : ℝ := 99 / 100
  have ht0 : 0 < t := by norm_num
  have ht1 : t < 1 := by norm_num
  have hT_eq : t⁻¹ = 100 / 99 := by dsimp [t]; norm_num
  let C₀ : ℝ := 2 * Real.artanh (t ^ ((3 : ℝ) / 2))
  let B : ℝ := max 100 (20 * (|Real.log M| + C₀ + 10))
  have hB100 : 100 ≤ B := le_max_left _ _
  have hB50 : 50 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  let Δ := deltaUpperBound B t
  have hΔ_pos : 0 < Δ := lt_trans (deltaMid_mem_Ioo hB_pos ht0 ht1).1
    (deltaMid_mem_Ioo hB_pos ht0 ht1).2
  obtain ⟨hrtΔ_pos, hrtΔ_ub, _, _⟩ := deltaUpperBound_99_100_sqrt_bounds hB50
  have hrtΔ_le_e295 : Real.sqrt Δ ≤ Real.exp (-(295 / 100) * B) := by
    calc Real.sqrt Δ
        ≤ 10 * B⁻¹ * Real.exp (-3 * B) := hrtΔ_ub
      _ ≤ 1 * Real.exp (-3 * B) := by
          have : 10 * B⁻¹ ≤ 1 := by
            have : 10 * B⁻¹ ≤ 10 * 50⁻¹ := by gcongr
            linarith
          gcongr
      _ ≤ Real.exp ((5 / 100) * B) * Real.exp (-3 * B) := by
          have : (1 : ℝ) ≤ Real.exp ((5 / 100) * B) := Real.one_le_exp (by positivity)
          gcongr
      _ = Real.exp (-(295 / 100) * B) := by rw [← Real.exp_add]; congr 1; ring
  have hI : 1 ≤ ∫ z in (-1 : ℝ)..t⁻¹, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ :=
    shoot_integral_99_100_ge_one hB50
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀]; have hs0 : 0 < t ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    have hs1 : t ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
    linarith [Real.self_le_artanh hs0.le hs1]
  have hlog_inv_ub : Real.log (1 / Real.sqrt Δ) ≤ C₀ + (35 / 10) * B :=
    log_inv_sqrt_deltaUpperBound_99_100_le hB50
  let a₀ : ℝ := 1 - Real.exp (-(295 / 100) * B)
  have ha₀_gt : 1 / 2 < a₀ := by
    dsimp [a₀]
    have : Real.exp (-(295 / 100) * B) < 1 / 2 := by
      rw [show -(295 / 100) * B = -((295 / 100) * B) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp ((295 / 100) * B)]
    linarith
  have ha₀_lt1 : a₀ < 1 := sub_lt_self _ (Real.exp_pos _)
  have hint_eq : ∫ z in (yRKMinus B t 0)..(100 / 99),
      (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ = 1 := by
    have h0 := heatShootPos_integral_eq hB_pos (by rw [hT_eq]; norm_num) hΔ_pos hI
      ⟨le_rfl, zero_le_one⟩
    rw [sub_zero] at h0
    dsimp [yRKMinus]; rw [← hT_eq]; exact h0
  have hy_lt_a₀ : yRKMinus B t 0 < a₀ := by
    by_contra hge; push Not at hge
    have hcont : ContinuousOn (fun z ↦ (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹)
        (Icc (-1) (100 / 99)) :=
      (continuousOn_const.mul (continuous_heatPoly.add continuous_const).sqrt.continuousOn).inv₀
        fun z hz ↦ (mul_pos (by positivity) (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (heatPoly_nonneg_of_neg_one_le hz.1) hΔ_pos))).ne'
    have hsub_int : ∫ z in (yRKMinus B t 0)..(100 / 99),
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ ≤
        ∫ z in a₀..(100 / 99),
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ := by
      have hmem0 : yRKMinus B t 0 ∈ Icc (-1) (100 / 99) := by
        have hm : heatShootPos B t⁻¹ (deltaUpperBound B t) 0 ∈ Icc (-1) t⁻¹ :=
          heatShootPos_mem_Icc hB_pos (by rw [hT_eq]; norm_num) hΔ_pos hI ⟨le_rfl, zero_le_one⟩
        dsimp [yRKMinus]; rw [← hT_eq]; exact hm
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Icc_subset_Icc (by linarith) hmem0.2)).intervalIntegrable_of_Icc
          (μ := volume) hge)
        ((hcont.mono (Icc_subset_Icc hmem0.1 le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) hmem0.2)
      have hnn : 0 ≤ ∫ z in a₀..(yRKMinus B t 0),
          (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ :=
        intervalIntegral.integral_nonneg hge fun _ _ ↦ inv_nonneg.mpr (by positivity)
      calc ∫ z in (yRKMinus B t 0)..(100 / 99),
            (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹
          ≤ (∫ z in a₀..(yRKMinus B t 0),
                (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹) +
              ∫ z in (yRKMinus B t 0)..(100 / 99),
                (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ :=
            le_add_of_nonneg_left hnn
        _ = ∫ z in a₀..(100 / 99), (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ := hsp
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Icc_subset_Icc (by linarith)
        (by norm_num : (1 : ℝ) ≤ 100 / 99))).intervalIntegrable_of_Icc (μ := volume) ha₀_lt1.le)
      ((hcont.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    have h1 : ∫ z in (1 : ℝ)..(100 / 99),
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ ≤
        1 / (Real.sqrt 2 * B) +
          (Real.sqrt 2 * B * Real.sqrt 10)⁻¹ * Real.log ((100 / 99 - 1) / Real.sqrt Δ) := by
      have hm : ∫ z in (1 : ℝ)..(100 / 99),
          (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ ≤
          ∫ z in (1 : ℝ)..(100 / 99),
          (Real.sqrt 2 * B * Real.sqrt (10 * (z - 1) ^ 2 + Δ))⁻¹ :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((hcont.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 1)
            le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
          (((continuousOn_const.mul ((continuousOn_const.mul
            ((continuousOn_id.sub continuousOn_const).pow 2)).add continuousOn_const).sqrt).inv₀
            fun z _ ↦ by
              have hp : 0 < 10 * (z - 1) ^ 2 + Δ := by positivity
              exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne').intervalIntegrable_of_Icc
            (by norm_num))
          fun z hz ↦ by
            have hpoly_ge : 10 * (z - 1) ^ 2 ≤ heatPoly z := by
              rw [heatPoly_eq_mul]
              have h3 := pow_le_pow_left₀ zero_le_one hz.1 3
              have h2 := pow_le_pow_left₀ zero_le_one hz.1 2
              nlinarith [sq_nonneg (z - 1), hz.1]
            have hp : 0 < 10 * (z - 1) ^ 2 + Δ := by positivity
            exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hp))
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
      exact hm.trans (inv_sqrt_quad_add_integral_bounds (a := 1) (b := 100 / 99) (c := 10)
        hB_pos (by norm_num) hΔ_pos (by linarith)).2
    have h2 : ∫ z in a₀..1,
        (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ ≤
        1 / (Real.sqrt 2 * B) +
          (Real.sqrt 2 * B * Real.sqrt 6)⁻¹ * Real.log ((1 - a₀) / Real.sqrt Δ) := by
      have hm : ∫ z in a₀..1,
          (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ ≤
          ∫ z in a₀..1,
          (Real.sqrt 2 * B * Real.sqrt (6 * (1 - z) ^ 2 + Δ))⁻¹ :=
        intervalIntegral.integral_mono_on ha₀_lt1.le
          ((hcont.mono (Icc_subset_Icc (by linarith)
            (by norm_num : (1 : ℝ) ≤ 100 / 99))).intervalIntegrable_of_Icc
            (μ := volume) ha₀_lt1.le)
          (((continuousOn_const.mul ((continuousOn_const.mul
            ((continuousOn_const.sub continuousOn_id).pow 2)).add continuousOn_const).sqrt).inv₀
            fun z _ ↦ by
              have hp : 0 < 6 * (1 - z) ^ 2 + Δ := by positivity
              exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hp)).ne').intervalIntegrable_of_Icc
            ha₀_lt1.le)
          fun z hz ↦ by
            have hpoly_ge : 6 * (1 - z) ^ 2 ≤ heatPoly z := by
              rw [heatPoly_eq_mul]
              have hz_gt : 1 / 2 < z := lt_of_lt_of_le ha₀_gt hz.1
              have h3 := pow_le_pow_left₀ (by norm_num) hz_gt.le 3
              have h2 := pow_le_pow_left₀ (by norm_num) hz_gt.le 2
              nlinarith [sq_nonneg (z - 1)]
            have hp : 0 < 6 * (1 - z) ^ 2 + Δ := by positivity
            exact inv_anti₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hp))
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
      exact hm.trans (inv_sqrt_quad_sub_integral_le (a := a₀) (c := 6)
        hB_pos (by norm_num) hΔ_pos (by dsimp [a₀]; linarith))
    have hlog1 : Real.log ((100 / 99 - 1) / Real.sqrt Δ) ≤ C₀ + (35 / 10) * B :=
      (Real.log_le_log (div_pos (by norm_num) hrtΔ_pos)
        (div_le_div_of_nonneg_right (by norm_num) hrtΔ_pos.le)).trans hlog_inv_ub
    have hlog2 : Real.log ((1 - a₀) / Real.sqrt Δ) ≤ C₀ + (55 / 100) * B := by
      have h1a : 1 - a₀ = Real.exp (-(295 / 100) * B) := by dsimp [a₀]; ring
      rw [h1a, div_eq_mul_inv, Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero hrtΔ_pos.ne'),
        Real.log_exp, ← one_div]
      linarith
    have hrt10 : 316 / 100 ≤ Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316 / 100)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrt6 : 244 / 100 ≤ Real.sqrt 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 244 / 100)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrt2' : 141 / 100 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 100)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hC₀_lt : C₀ ≤ (1 / 20) * B := by
      have : 20 * (|Real.log M| + C₀ + 10) ≤ B := le_max_right _ _
      have : 0 ≤ |Real.log M| := abs_nonneg _
      linarith [show 20 * ((1 / 20) * B) = B by ring]
    have h_small : 1 / (Real.sqrt 2 * B) ≤ 1 / 141 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have hterm1' : (Real.sqrt 2 * B * Real.sqrt 10)⁻¹ * Real.log ((100 / 99 - 1) / Real.sqrt Δ) ≤
        (71 / 20) / ((141 / 100) * (316 / 100)) := by
      have h1_le : (141 / 100) * (316 / 100) ≤ Real.sqrt 2 * Real.sqrt 10 := by nlinarith
      calc (Real.sqrt 2 * B * Real.sqrt 10)⁻¹ * Real.log ((100 / 99 - 1) / Real.sqrt Δ)
          ≤ (Real.sqrt 2 * B * Real.sqrt 10)⁻¹ * ((71 / 20) * B) := by gcongr; linarith
        _ = (71 / 20) / (Real.sqrt 2 * Real.sqrt 10) := by
            field_simp [hB_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
              (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1_le
    have hterm2' : (Real.sqrt 2 * B * Real.sqrt 6)⁻¹ * Real.log ((1 - a₀) / Real.sqrt Δ) ≤
        (3 / 5) / ((141 / 100) * (244 / 100)) := by
      have h1_le : (141 / 100) * (244 / 100) ≤ Real.sqrt 2 * Real.sqrt 6 := by nlinarith
      calc (Real.sqrt 2 * B * Real.sqrt 6)⁻¹ * Real.log ((1 - a₀) / Real.sqrt Δ)
          ≤ (Real.sqrt 2 * B * Real.sqrt 6)⁻¹ * ((3 / 5) * B) := by gcongr; linarith
        _ = (3 / 5) / (Real.sqrt 2 * Real.sqrt 6) := by
            field_simp [hB_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
              (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1_le
    have hsum_le : ∫ z in a₀..(100 / 99), (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ ≤
        (1 / 141 + (3 / 5) / ((141 / 100) * (244 / 100))) +
        (1 / 141 + (71 / 20) / ((141 / 100) * (316 / 100))) := by
      calc ∫ z in a₀..(100 / 99), (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹
          = (∫ z in a₀..1, (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹) +
              ∫ z in (1 : ℝ)..(100 / 99), (Real.sqrt 2 * B * Real.sqrt (heatPoly z + Δ))⁻¹ :=
            hsp2.symm
        _ ≤ (1 / 141 + (3 / 5) / ((141 / 100) * (244 / 100))) +
              (1 / 141 + (71 / 20) / ((141 / 100) * (316 / 100))) := by linarith
    have h1_le_num : (1 : ℝ) ≤
        (1 / 141 + (3 / 5) / ((141 / 100) * (244 / 100))) +
        (1 / 141 + (71 / 20) / ((141 / 100) * (316 / 100))) := by
      linarith [hint_eq.symm.trans_le (hsub_int.trans hsum_le)]
    norm_num at h1_le_num
  have hy_plus_gt1 : 1 < yRKPlus B t 0 :=
    (heatShootZero_mem_Ioc hB_pos (by rw [hT_eq]; norm_num) ⟨le_rfl, zero_le_one⟩).1
  have hM_lt : M * Real.exp (-3 * B) ≤ Real.exp (-(295 / 100) * B) := by
    have hlogM : Real.log M ≤ (1 / 20) * B := by
      have : 20 * (|Real.log M| + C₀ + 10) ≤ B := le_max_right _ _
      linarith [le_abs_self (Real.log M), show 20 * ((1 / 20) * B) = B by ring]
    calc M * Real.exp (-3 * B)
        = Real.exp (Real.log M) * Real.exp (-3 * B) := by rw [Real.exp_log hM]
      _ = Real.exp (Real.log M + -3 * B) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(295 / 100) * B) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨B, hB1, hI, ?_⟩
  have hgap : Real.exp (-(295 / 100) * B) < yRKPlus B t 0 - yRKMinus B t 0 := by
    dsimp [a₀] at hy_lt_a₀; linarith
  exact hM_lt.trans_lt hgap

/-! ### 5. Boundary Layer Condition & Variation Ratio (Sec 3.5, Corollary 3.5) -/

/-- Boundary-layer predicate (`\label{def:bl}`, Definition 3.4): `B * t⁻¹^{5/4} ≥ 50` or
`b * t^{1/4} > 110`. -/
@[expose] def HasBoundaryLayer (b t : ℝ) : Prop :=
  50 ≤ scaledParam b t * t⁻¹ ^ ((5 : ℝ) / 4) ∨ 110 < b * t ^ ((1 : ℝ) / 4)

/-- Definitional equivalence for `HasBoundaryLayer`. -/
theorem hasBoundaryLayer_def (b t : ℝ) :
    HasBoundaryLayer b t ↔
      50 ≤ scaledParam b t * t⁻¹ ^ ((5 : ℝ) / 4) ∨ 110 < b * t ^ ((1 : ℝ) / 4) := Iff.rfl

/-- Algebraic identity `scaledParam b t * t⁻¹ ^ (5/4) = b * t ^ (1/4) / √5` for `0 < t`. -/
theorem scaledParam_mul_inv_rpow_eq {b t : ℝ} (ht : 0 < t) :
    scaledParam b t * t⁻¹ ^ ((5 : ℝ) / 4) = b * t ^ ((1 : ℝ) / 4) / Real.sqrt 5 := by
  rw [scaledParam_def, Real.inv_rpow ht.le, show ((5 : ℝ) / 4) = -(-(5 : ℝ) / 4) by ring,
    Real.rpow_neg ht.le, inv_inv]
  calc b * t ^ ((3 : ℝ) / 2) / Real.sqrt 5 * t ^ (-(5 : ℝ) / 4)
      = b * (t ^ ((3 : ℝ) / 2) * t ^ (-(5 : ℝ) / 4)) / Real.sqrt 5 := by ring
    _ = b * t ^ ((3 : ℝ) / 2 + -(5 : ℝ) / 4) / Real.sqrt 5 := by rw [← Real.rpow_add ht]
    _ = b * t ^ ((1 : ℝ) / 4) / Real.sqrt 5 := by norm_num

private lemma boundaryLayer_unified_bound {b t : ℝ} (ht : 0 < t) (hbl : HasBoundaryLayer b t) :
    49 < scaledParam b t * t⁻¹ ^ ((5 : ℝ) / 4) := by
  rcases hbl with h1 | h2
  · linarith
  · rw [scaledParam_mul_inv_rpow_eq ht, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hrt5 : 49 * Real.sqrt 5 < 110 := by
      have : (49 * Real.sqrt 5) ^ 2 < 110 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    linarith

/-- Under `HasBoundaryLayer b t`, the boundary-layer width `ξ = √5 / b` satisfies `0 < ξ < 1/49`
(and `ξ ≤ 1/50` when `50 ≤ B T^{5/4}`). -/
theorem boundaryLayer_short_interval {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1)
    (hbl : HasBoundaryLayer b t) :
    let ξ := Real.sqrt 5 / b
    0 < ξ ∧ ξ < 1 / 49 := by
  intro ξ
  have h49 := boundaryLayer_unified_bound ht0 hbl
  rw [scaledParam_mul_inv_rpow_eq ht0, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at h49
  have ht14 : t ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one ht0.le ht1.le (by norm_num)
  have hbt : b * t ^ ((1 : ℝ) / 4) ≤ b := by nlinarith
  have hb_gt : 49 * Real.sqrt 5 < b := h49.trans_le hbt
  refine ⟨div_pos (Real.sqrt_pos.mpr (by norm_num)) hb, ?_⟩
  rw [div_lt_iff₀ hb]
  calc Real.sqrt 5
      = (49 * Real.sqrt 5) / 49 := by ring
    _ < b / 49 := div_lt_div_of_pos_right hb_gt (by norm_num)
    _ = 1 / 49 * b := by ring

/-- **Corollary 3.5**: under `HasBoundaryLayer b t`, the variation of `yHeat` over `[1 - √5/b, 1]`
exceeds half of its total variation `t⁻¹ - 1` on `[0, 1]`. -/
theorem boundaryLayer_variation_ratio_gt_half {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1)
    (hbl : HasBoundaryLayer b t) :
    let ξ := Real.sqrt 5 / b
    1 / 2 < (t⁻¹ - yHeat (scaledParam b t) t⁻¹ (1 - ξ)) / (t⁻¹ - 1) := by
  intro ξ
  obtain ⟨hξ0, hξ49⟩ := boundaryLayer_short_interval hb ht0 ht1 hbl
  have hB : 0 < scaledParam b t := scaledParam_pos hb ht0
  have hT : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
  have hy_ub : yHeat (scaledParam b t) t⁻¹ (1 - ξ) ≤ yTildePlus (scaledParam b t) t (1 - ξ) :=
    yHeat_le_yTildePlus hB ht0 ht1 (1 - ξ) ⟨by linarith, by linarith⟩
  have hBξ : scaledParam b t * ξ = t ^ ((3 : ℝ) / 2) := by
    dsimp [ξ]; rw [scaledParam_def]
    field_simp [hb.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
  have htB_gt : t ^ ((3 : ℝ) / 2) < tildeBPlus (scaledParam b t) t * ξ := by
    rw [← hBξ]; exact mul_lt_mul_of_pos_right (lt_tildeBPlus hB ht0 ht1) hξ0
  set s := t ^ ((3 : ℝ) / 2)
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hs1 : s < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
  have hart_pos : 0 < Real.artanh s := lt_of_lt_of_le hs0 (Real.self_le_artanh hs0.le hs1)
  have harg_lt : Real.artanh s + (3 / 2) * Real.sqrt 2 * s <
      Real.artanh s + (3 / 2) * Real.sqrt 2 * (tildeBPlus (scaledParam b t) t * ξ) := by
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have hth_lt : Real.tanh (Real.artanh s + (3 / 2) * Real.sqrt 2 * s) <
      Real.tanh (Real.artanh s + (3 / 2) * Real.sqrt 2 * (tildeBPlus (scaledParam b t) t * ξ)) :=
    Real.tanh_strictMono harg_lt
  have hth1_pos : 0 < Real.tanh (Real.artanh s + (3 / 2) * Real.sqrt 2 * s) :=
    tanh_pos_of_pos (by positivity)
  have hyT_lt : yTildePlus (scaledParam b t) t (1 - ξ) <
      (Real.tanh (Real.artanh s + (3 / 2) * Real.sqrt 2 * s)) ^ (-(2 : ℝ) / 3) := by
    rw [yTildePlus_def, sub_sub_cancel, mul_assoc ((3 / 2) * Real.sqrt 2),
      show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
      Real.rpow_neg (hth1_pos.trans hth_lt).le, Real.rpow_neg hth1_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hth1_pos _)
      (Real.rpow_lt_rpow hth1_pos.le hth_lt (by norm_num))
  have h2s_lt : 2 * s < (3 / 2) * Real.sqrt 2 * s := by
    have : 2 < (3 / 2 : ℝ) * Real.sqrt 2 := by
      have : (2 : ℝ) ^ 2 < ((3 / 2 : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  have hth2_lt : Real.tanh (Real.artanh s + 2 * s) <
      Real.tanh (Real.artanh s + (3 / 2) * Real.sqrt 2 * s) :=
    Real.tanh_strictMono (by linarith)
  have hth2_pos : 0 < Real.tanh (Real.artanh s + 2 * s) := tanh_pos_of_pos (by positivity)
  have hth2_eq : Real.tanh (Real.artanh s + 2 * s) =
      (s + Real.tanh (2 * s)) / (1 + s * Real.tanh (2 * s)) := by
    rw [Real.tanh_add, Real.tanh_artanh ⟨by linarith, hs1⟩]
  have hw_le : (2 * s + 4 * s ^ 2) / (1 + 2 * s + 4 * s ^ 2) ≤ Real.tanh (2 * s) := by
    have he4 : 1 + 4 * s + 8 * s ^ 2 ≤ Real.exp (4 * s) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 4 * s) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      linarith [show (4 * s) ^ 2 / 2 = 8 * s ^ 2 by ring]
    have hth4 : Real.tanh (2 * s) = (Real.exp (4 * s) - 1) / (Real.exp (4 * s) + 1) := by
      have : Real.exp (4 * s) = Real.exp (2 * s) * Real.exp (2 * s) := by
        rw [← Real.exp_add]; ring_nf
      rw [Real.tanh_eq, Real.exp_neg, this]; field_simp [(Real.exp_pos (2 * s)).ne']
    rw [hth4, div_le_div_iff₀ (by positivity) (by linarith [Real.exp_pos (4 * s)])]
    nlinarith
  set u := t ^ ((1 : ℝ) / 2)
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht0 _
  have hu1 : u < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
  have hu2_eq : u ^ 2 = t := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hu3_eq : u ^ 3 = s := by
    dsimp [u, s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hpoly_strict :
      (s * (1 + s * Real.tanh (2 * s)) / (s + Real.tanh (2 * s))) ^ 2 <
        ((1 + t) / 2) ^ 3 := by
    set w := (2 * s + 4 * s ^ 2) / (1 + 2 * s + 4 * s ^ 2)
    have hw_pos : 0 < w := by dsimp [w]; positivity
    have hth2s_pos : 0 < Real.tanh (2 * s) := tanh_pos_of_pos (by positivity)
    have hmob : s * (1 + s * Real.tanh (2 * s)) / (s + Real.tanh (2 * s)) ≤
        s * (1 + s * w) / (s + w) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hdiff : s * (1 + s * w) * (s + Real.tanh (2 * s)) -
          s * (1 + s * Real.tanh (2 * s)) * (s + w) =
          s * (1 - s ^ 2) * (Real.tanh (2 * s) - w) := by ring
      have hs2 : 0 < 1 - s ^ 2 := by nlinarith
      have hpos_prod : 0 ≤ s * (1 - s ^ 2) * (Real.tanh (2 * s) - w) :=
        mul_nonneg (mul_nonneg hs0.le hs2.le) (sub_nonneg.mpr hw_le)
      linarith
    have hmob_pos : 0 < s * (1 + s * Real.tanh (2 * s)) / (s + Real.tanh (2 * s)) :=
      div_pos (mul_pos hs0 (by positivity)) (by linarith)
    have hsq_le := pow_le_pow_left₀ hmob_pos.le hmob 2
    have hrat_eq : s * (1 + s * w) / (s + w) =
        (1 + 2 * u ^ 3 + 6 * u ^ 6 + 4 * u ^ 9) / (3 + 6 * u ^ 3 + 4 * u ^ 6) := by
      dsimp [w]; rw [← hu3_eq]
      field_simp [hu0.ne', (by positivity : 0 < 1 + 2 * u ^ 3 + 4 * u ^ 6).ne',
        (by positivity : 0 < 3 + 6 * u ^ 3 + 4 * u ^ 6).ne']
      ring
    refine hsq_le.trans_lt ?_
    rw [hrat_eq, ← hu2_eq, div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hfac : (1 + u ^ 2) ^ 3 * (3 + 6 * u ^ 3 + 4 * u ^ 6) ^ 2 -
        (1 + 2 * u ^ 3 + 6 * u ^ 6 + 4 * u ^ 9) ^ 2 * 2 ^ 3 =
        (1 - u) * (1 + u + 28 * u ^ 2 + 32 * u ^ 3 + 59 * u ^ 4 + 167 * u ^ 5 +
          108 * u ^ 6 + 216 * u ^ 7 + 396 * u ^ 8 + 224 * u ^ 9 + 404 * u ^ 10 +
          548 * u ^ 11 + 208 * u ^ 12 + 352 * u ^ 13 + 400 * u ^ 14 +
          64 * u ^ 15 + 112 * u ^ 16 + 112 * u ^ 17) := by ring
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hpos : 0 < (1 - u) * (1 + u + 28 * u ^ 2 + 32 * u ^ 3 + 59 * u ^ 4 + 167 * u ^ 5 +
        108 * u ^ 6 + 216 * u ^ 7 + 396 * u ^ 8 + 224 * u ^ 9 + 404 * u ^ 10 +
        548 * u ^ 11 + 208 * u ^ 12 + 352 * u ^ 13 + 400 * u ^ 14 +
        64 * u ^ 15 + 112 * u ^ 16 + 112 * u ^ 17) := by positivity
    linarith
  have hprod_lt : t * (Real.tanh (Real.artanh s + (3 / 2) * Real.sqrt 2 * s)) ^ (-(2 : ℝ) / 3) <
      (1 + t) / 2 := by
    have ht_eq_s : t = s ^ ((2 : ℝ) / 3) := by
      dsimp [s]; rw [← Real.rpow_mul ht0.le]; norm_num
    have h1 : t * (Real.tanh (Real.artanh s + (3 / 2) * Real.sqrt 2 * s)) ^ (-(2 : ℝ) / 3) <
        t * (Real.tanh (Real.artanh s + 2 * s)) ^ (-(2 : ℝ) / 3) := by
      refine mul_lt_mul_of_pos_left ?_ ht0
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hth1_pos.le,
        Real.rpow_neg hth2_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hth2_pos _)
        (Real.rpow_lt_rpow hth2_pos.le hth2_lt (by norm_num))
    have h2 : t * (Real.tanh (Real.artanh s + 2 * s)) ^ (-(2 : ℝ) / 3) =
        (s * (1 + s * Real.tanh (2 * s)) / (s + Real.tanh (2 * s))) ^ ((2 : ℝ) / 3) := by
      have hth2s_pos : 0 < Real.tanh (2 * s) := tanh_pos_of_pos (by positivity)
      have hden_pos : 0 < s + Real.tanh (2 * s) := by linarith
      have hnum_pos : 0 < 1 + s * Real.tanh (2 * s) := by positivity
      rw [ht_eq_s, hth2_eq, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
        Real.rpow_neg (div_pos hden_pos hnum_pos).le,
        ← Real.inv_rpow (div_pos hden_pos hnum_pos).le,
        ← Real.mul_rpow hs0.le (inv_nonneg.mpr (div_pos hden_pos hnum_pos).le), inv_div]
      congr 1; ring
    refine h1.trans_le ?_
    rw [h2]
    have hbase : 0 ≤ s * (1 + s * Real.tanh (2 * s)) / (s + Real.tanh (2 * s)) := by
      have : 0 < Real.tanh (2 * s) := tanh_pos_of_pos (by positivity)
      positivity
    have h3 := Real.rpow_lt_rpow (sq_nonneg _) hpoly_strict (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3; exact h3.le
  rw [lt_div_iff₀ (by linarith)]
  have hscale : t * (t⁻¹ - yHeat (scaledParam b t) t⁻¹ (1 - ξ)) =
      1 - t * yHeat (scaledParam b t) t⁻¹ (1 - ξ) := by
    rw [mul_sub, mul_inv_cancel₀ ht0.ne']
  have h1 : 1 / 2 * (1 - t) < 1 - t * yHeat (scaledParam b t) t⁻¹ (1 - ξ) := by
    nlinarith [mul_lt_mul_of_pos_left (hy_ub.trans_lt hyT_lt) ht0]
  have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ht0)
  rw [inv_mul_eq_div, div_lt_iff₀ ht0, ← hscale] at hmul
  nlinarith [mul_inv_cancel₀ ht0.ne']

end Papers.arxiv_2311_04065
