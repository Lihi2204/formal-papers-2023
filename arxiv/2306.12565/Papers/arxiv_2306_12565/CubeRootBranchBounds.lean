module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.ComplexDigamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complex Branch-Cut Bounds for Example 20 and Example 6 (`arXiv:2306.12565`)

Establishes the complex exponential evaluation on `0 < a.re`, the principal-branch `|Im| < π`
bound on `1 / 2 < a.re`, and the strip asymptotic `y * (Im(LHS_20(1/4 + y * I)) - π) → 1 / 2`
needed for Examples 6 and 20 in `Papers/arxiv_2306_12565/LogGammaEvaluations.lean`.

## Main declarations

- `Papers.arxiv_2306_12565.exp_deriv_cube_root_log_gamma`: exponential evaluation across
  `0 < a.re` for Example 20.
- `Papers.arxiv_2306_12565.abs_im_deriv_cube_root_log_gamma_lt_pi`: `|Im| < π` branch bound
  across `1 / 2 < a.re` for Example 20 (and `2 < a.re` for Example 6).
- `Papers.arxiv_2306_12565.tendsto_ex20_im_sub_pi_mul_y`: asymptotic branch-cut crossing on
  `0 < a.re < 1 / 2`.
-/

public section

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_12565

private noncomputable def zetaD (u : ℂ) : ℂ :=
  deriv (fun s ↦ Complex.hurwitzZetaCont s u) 0

private lemma zetaD_conj {u : ℂ} (hu : 0 < u.re) :
    zetaD (starRingEnd ℂ u) = starRingEnd ℂ (zetaD u) :=
  deriv_hurwitzZetaCont_zero_conj hu

private lemma hasDerivAt_zetaD {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt zetaD (Complex.digamma u) u :=
  hasDerivAt_deriv_hurwitzZetaCont_zero hu

private lemma zetaD_eq_binet {u : ℂ} (hu : 0 < u.re) :
    zetaD u = (u - 1 / 2) * Complex.log u - u + (1 / 2) * emRem u :=
  deriv_hurwitzZetaCont_zero_eq_binet hu

private noncomputable def ex20Lhs (a : ℂ) : ℂ :=
  (-1 : ℂ) ^ (2 / 3 : ℂ) *
      deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
    (-1 : ℂ) ^ (1 / 3 : ℂ) *
      deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0

private lemma ex20Lhs_eq {a : ℂ} (ha : 0 < a.re) :
    ex20Lhs a = (Real.log (12 * Real.sqrt 3) : ℂ) + (zetaD ((a + 1) / 2) - zetaD (a / 2)) +
      3 * (zetaD ((a + 4) / 6) - zetaD ((a + 1) / 6)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hη_norm, hη1, hω_norm, hω1⟩ := eta_cube_props
  have ha_ne : ∀ r : ℕ, (r : ℂ) + a ≠ 0 := natCast_add_ne_zero_of_re_pos ha
  have ha13_pos : 0 < ((a + 1) / 3).re := by simp; linarith
  have ha13_ne : ∀ r : ℕ, (r : ℂ) + (a + 1) / 3 ≠ 0 := natCast_add_ne_zero_of_re_pos ha13_pos
  have hfe : ∀ s : ℂ,
      (-1 : ℂ) ^ (2 / 3 : ℂ) * Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a -
        (-1 : ℂ) ^ (1 / 3 : ℂ) *
          Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a =
      -Complex.hurwitzLerchCont (-1) s a -
        (3 : ℂ) ^ (1 - s) * Complex.hurwitzLerchCont (-1) s ((a + 1) / 3) := fun s ↦ by
    have hc := hurwitzLerchCont_cubic_fe (z := -1) (s := s) (a := a)
      (by norm_num) (by norm_num) ha_ne
    rw [show ((-1 : ℂ) ^ 3) = -1 by norm_num, mul_neg_one,
      show -(-1 : ℂ) ^ (1 / 3 : ℂ) * (-1 : ℂ) = (-1 : ℂ) ^ (1 / 3 : ℂ) by ring,
      show (-1 : ℂ) ^ (2 / 3 : ℂ) * (-1 : ℂ) = -(-1 : ℂ) ^ (2 / 3 : ℂ) by ring] at hc
    linear_combination hc
  have hd_pow3 : HasDerivAt (fun s : ℂ ↦ (3 : ℂ) ^ (1 - s)) (-3 * (Real.log 3 : ℂ)) 0 := by
    simpa only [Complex.ofReal_ofNat] using
      hasDerivAt_pos_cpow_one_sub (by norm_num : (0 : ℝ) < 3)
  have hd_lhs := (((Complex.differentiable_hurwitzLerchCont (Or.inr ⟨hη_norm.le, hη1⟩)
      ha_ne 0).hasDerivAt.const_mul ((-1 : ℂ) ^ (2 / 3 : ℂ))).fun_sub
    ((Complex.differentiable_hurwitzLerchCont (Or.inr ⟨hω_norm.le, hω1⟩)
      ha_ne 0).hasDerivAt.const_mul ((-1 : ℂ) ^ (1 / 3 : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hfe s).symm)
  have heq := hd_lhs.unique ((Complex.differentiable_hurwitzLerchCont (z := -1)
    (Or.inr ⟨by norm_num, by norm_num⟩) ha_ne 0).hasDerivAt.fun_neg.fun_sub
    (hd_pow3.fun_mul (Complex.differentiable_hurwitzLerchCont (z := -1)
      (Or.inr ⟨by norm_num, by norm_num⟩) ha13_ne 0).hasDerivAt))
  rw [deriv_hurwitzLerchCont_neg_one_zero ha,
    deriv_hurwitzLerchCont_neg_one_zero ha13_pos,
    Complex.hurwitzLerchCont_zero_weight (Or.inr ⟨by norm_num, by norm_num⟩) ha13_ne,
    show (1 - (0 : ℂ)) = 1 by norm_num, Complex.cpow_one, show (1 : ℂ) - (-1 : ℂ) = 2 by norm_num,
    show (a + 1) / 3 / 2 = (a + 1) / 6 by ring,
    show ((a + 1) / 3 + 1) / 2 = (a + 4) / 6 by ring] at heq
  have h12 : Real.log (12 * Real.sqrt 3) = 2 * Real.log 2 + (3 / 2 : ℝ) * Real.log 3 := by
    rw [Real.log_mul (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)),
      show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
  dsimp [ex20Lhs, zetaD]
  rw [heq, h12]; push_cast; ring

private lemma ex20Lhs_conj {a : ℂ} (ha : 0 < a.re) :
    ex20Lhs (starRingEnd ℂ a) = starRingEnd ℂ (ex20Lhs a) := by
  rw [ex20Lhs_eq (by simpa only [Complex.conj_re] using ha), ex20Lhs_eq ha]
  have h12 : starRingEnd ℂ (Real.log (12 * Real.sqrt 3) : ℂ) =
      (Real.log (12 * Real.sqrt 3) : ℂ) := Complex.conj_ofReal _
  have hc1 : (starRingEnd ℂ a + 1) / 2 = starRingEnd ℂ ((a + 1) / 2) := by
    simp only [map_div₀, map_add, map_one, map_ofNat]
  have hc2 : starRingEnd ℂ a / 2 = starRingEnd ℂ (a / 2) := by
    simp only [map_div₀, map_ofNat]
  have hc3 : (starRingEnd ℂ a + 4) / 6 = starRingEnd ℂ ((a + 4) / 6) := by
    simp only [map_div₀, map_add, map_ofNat]
  have hc4 : (starRingEnd ℂ a + 1) / 6 = starRingEnd ℂ ((a + 1) / 6) := by
    simp only [map_div₀, map_add, map_one, map_ofNat]
  simp only [map_add, map_sub, map_mul, map_ofNat, h12]
  rw [hc1, hc2, hc3, hc4, zetaD_conj (by simp; linarith), zetaD_conj (by simp; linarith),
    zetaD_conj (by simp; linarith), zetaD_conj (by simp; linarith)]

/-- **Example 20 Exponential Form (`main.tex:510-520`)**: holds across `{a : ℂ | 0 < a.re}`. -/
theorem exp_deriv_cube_root_log_gamma {a : ℂ} (ha : 0 < a.re) :
    Complex.exp ((-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0) =
      12 * (Real.sqrt 3 : ℂ) * Complex.Gamma ((a + 1) / 2) * Complex.Gamma ((a + 4) / 6) ^ 3 /
        (Complex.Gamma (a / 2) * Complex.Gamma ((a + 1) / 6) ^ 3) := by
  change Complex.exp (ex20Lhs a) = _
  rw [ex20Lhs_eq ha, Complex.exp_add, Complex.exp_add, Complex.exp_sub,
    show Complex.exp (3 * (zetaD ((a + 4) / 6) - zetaD ((a + 1) / 6))) =
      (Complex.exp (zetaD ((a + 4) / 6)) / Complex.exp (zetaD ((a + 1) / 6))) ^ 3 by
      rw [← Complex.exp_sub, ← Complex.exp_nat_mul]; congr 1]
  dsimp [zetaD]
  rw [exp_deriv_hurwitzZetaCont_zero (by simp; linarith),
    exp_deriv_hurwitzZetaCont_zero (by simp; linarith),
    exp_deriv_hurwitzZetaCont_zero (by simp; linarith),
    exp_deriv_hurwitzZetaCont_zero (by simp; linarith),
    ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have hsq_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hg1_ne : Complex.Gamma (a / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hg2_ne : Complex.Gamma ((a + 1) / 6) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  field_simp [hsq_ne, hg1_ne, hg2_ne]
  push_cast; ring

private lemma arg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg z, Real.arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2]

private lemma tendsto_im_zetaD_diff_atTop {c : ℝ} (hc : 0 < c) (w₀ : ℂ) :
    Tendsto (fun x : ℝ ↦
      (zetaD (((c * x : ℝ) : ℂ) + w₀ + 1 / 2) - zetaD (((c * x : ℝ) : ℂ) + w₀)).im)
      atTop (𝓝 0) := by
  let w : ℝ → ℂ := fun x ↦ ((c * x : ℝ) : ℂ) + w₀
  have hw_re_atTop : Tendsto (fun x : ℝ ↦ (w x).re) atTop atTop := by
    have heq : (fun x : ℝ ↦ (w x).re) = fun x : ℝ ↦ c * x + w₀.re := funext fun x ↦ by simp [w]
    rw [heq]; exact (Tendsto.const_mul_atTop hc tendsto_id).atTop_add tendsto_const_nhds
  have hev : (fun x : ℝ ↦ (zetaD (w x + 1 / 2) - zetaD (w x)).im) =ᶠ[atTop] fun x : ℝ ↦
      ((w x * Complex.log (1 + 1 / (2 * w x)) - 1 / 2) + (1 / 2 : ℂ) * Complex.log (w x) +
        (1 / 2 : ℂ) * (emRem (w x + 1 / 2) - emRem (w x))).im := by
    filter_upwards [hw_re_atTop.eventually_gt_atTop 1] with x (hx : 1 < (w x).re)
    have hw0 : w x ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hx; linarith
    rw [zetaD_eq_binet (by simp; linarith), zetaD_eq_binet (by linarith)]
    have hlog : Complex.log (w x + 1 / 2) - Complex.log (w x) =
        Complex.log (1 + 1 / (2 * w x)) := by
      rw [← log_div_of_re_pos (by simp; linarith) (by linarith)]
      congr 1; field_simp [hw0]
    congr 1; linear_combination w x * hlog
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun x : ℝ ↦ w x * Complex.log (1 + 1 / (2 * w x)) - 1 / 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (1 : ℝ) / 4)).div_atTop hw_re_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hw_re_atTop.eventually_gt_atTop 1] with x (hx : 1 < (w x).re)
    have hw_norm : 1 < ‖w x‖ := hx.trans_le (Complex.re_le_norm _)
    have hw0 : w x ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hx; linarith
    have h12 : ‖1 / (2 * w x)‖ = 1 / (2 * ‖w x‖) := by
      rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hz_le : ‖1 / (2 * w x)‖ ≤ 1 / 2 := by
      rw [h12, one_div]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hlog := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz_le (by norm_num))
    have hinv2 : (1 - ‖1 / (2 * w x)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hinv2' : (1 - 1 / (2 * ‖w x‖))⁻¹ ≤ 2 := h12 ▸ hinv2
    have hid : w x * (1 / (2 * w x)) = 1 / 2 := by field_simp [hw0]
    rw [show w x * Complex.log (1 + 1 / (2 * w x)) - 1 / 2 =
        w x * (Complex.log (1 + 1 / (2 * w x)) - 1 / (2 * w x)) by linear_combination hid,
      norm_mul]
    have hsq : ‖1 / (2 * w x)‖ ^ 2 * (1 - ‖1 / (2 * w x)‖)⁻¹ / 2 ≤
        (1 / (2 * ‖w x‖)) ^ 2 * 2 / 2 := by
      rw [h12]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv2' (by positivity)) zero_le_two
    calc ‖w x‖ * ‖Complex.log (1 + 1 / (2 * w x)) - 1 / (2 * w x)‖
        ≤ ‖w x‖ * (‖1 / (2 * w x)‖ ^ 2 * (1 - ‖1 / (2 * w x)‖)⁻¹ / 2) :=
          mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
      _ ≤ ‖w x‖ * ((1 / (2 * ‖w x‖)) ^ 2 * 2 / 2) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = (1 / 4 : ℝ) / ‖w x‖ := by field_simp [(by linarith : ‖w x‖ ≠ 0)]; ring
      _ ≤ (1 / 4 : ℝ) / (w x).re :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (Complex.re_le_norm _)
  have h2 : Tendsto (fun x : ℝ ↦ ((1 / 2 : ℂ) * Complex.log (w x)).im) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ ((1 / 2 : ℂ) * Complex.log (w x)).im) =ᶠ[atTop]
        fun x : ℝ ↦ (1 / 2 : ℝ) * Real.arctan (w₀.im / (w x).re) := by
      filter_upwards [hw_re_atTop.eventually_gt_atTop 1] with x (hx : 1 < (w x).re)
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.log_im, arg_of_re_pos (by linarith),
        show (w x).im = w₀.im by simp [w]]
    rw [tendsto_congr' heq]
    have hq : Tendsto (fun x : ℝ ↦ w₀.im / (w x).re) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hw_re_atTop
    simpa [Real.arctan_zero] using (Real.continuous_arctan.continuousAt.tendsto.comp hq).const_mul
      (1 / 2 : ℝ)
  have h3 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℂ) * (emRem (w x + 1 / 2) - emRem (w x)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (hw_re_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hw_re_atTop.eventually_gt_atTop 1] with x (hx : 1 < (w x).re)
    have hx2 : 1 < (w x + 1 / 2).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith
    have hb1 := norm_emRem_le hx
    have hb2 : ‖emRem (w x + 1 / 2)‖ ≤ 1 / ((w x).re - 1) :=
      (norm_emRem_le hx2).trans (one_div_le_one_div_of_le (by linarith)
        (by simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) * ‖emRem (w x + 1 / 2) - emRem (w x)‖
        ≤ (1 / 2 : ℝ) * (‖emRem (w x + 1 / 2)‖ + ‖emRem (w x)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (1 / ((w x).re - 1) + 1 / ((w x).re - 1)) := by gcongr
      _ = 1 / ((w x).re - 1) := by ring
  simpa using (((Complex.continuous_im.continuousAt.tendsto.comp h1).add h2).add
    (Complex.continuous_im.continuousAt.tendsto.comp h3))

private lemma im_ex20Lhs_atTop (y : ℝ) :
    Tendsto (fun x : ℝ ↦ (ex20Lhs ((x : ℂ) + (y : ℂ) * Complex.I)).im) atTop (𝓝 0) := by
  have hev : (fun x : ℝ ↦ (ex20Lhs ((x : ℂ) + (y : ℂ) * Complex.I)).im) =ᶠ[atTop] fun x : ℝ ↦
      (zetaD (((1 / 2 * x : ℝ) : ℂ) + ((1 / 2 * y : ℝ) : ℂ) * Complex.I + 1 / 2) -
        zetaD (((1 / 2 * x : ℝ) : ℂ) + ((1 / 2 * y : ℝ) : ℂ) * Complex.I)).im +
      3 * (zetaD (((1 / 6 * x : ℝ) : ℂ) + ((1 / 6 : ℂ) + ((1 / 6 * y : ℝ) : ℂ) * Complex.I) +
          1 / 2) -
        zetaD (((1 / 6 * x : ℝ) : ℂ) + ((1 / 6 : ℂ) + ((1 / 6 * y : ℝ) : ℂ) * Complex.I))).im := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [ex20Lhs_eq (by simp [hx])]
    have hlog_im : ((Real.log (12 * Real.sqrt 3) : ℂ)).im = 0 := by simp
    have h3_im : ∀ z : ℂ, (3 * z).im = 3 * z.im := fun z ↦ by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    rw [Complex.add_im, Complex.add_im, hlog_im, zero_add, h3_im]
    congr 2
    · congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    · congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
  rw [tendsto_congr' hev]
  have ht1 := tendsto_im_zetaD_diff_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    (((1 / 2 * y : ℝ) : ℂ) * Complex.I)
  have ht2 := tendsto_im_zetaD_diff_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    ((1 / 6 : ℂ) + ((1 / 6 * y : ℝ) : ℂ) * Complex.I)
  simpa using ht1.add ((tendsto_const_nhds (x := (3 : ℝ))).mul ht2)

private lemma strictAntiOn_im_ex20Lhs {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (fun x : ℝ ↦ (ex20Lhs ((x : ℂ) + (y : ℂ) * Complex.I)).im) (Set.Ioi 0) := by
  let f : ℝ → ℂ := fun t ↦ ex20Lhs ((t : ℂ) + (y : ℂ) * Complex.I)
  have hd_f : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f
      ((1 / 2 : ℂ) * (Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 1) / 2) -
          Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I) / 2)) +
        (1 / 2 : ℂ) * (Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 4) / 6) -
          Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 1) / 6))) t := fun t (ht : 0 < t) ↦ by
    have hev : f =ᶠ[𝓝 t] fun s : ℝ ↦ (Real.log (12 * Real.sqrt 3) : ℂ) +
        (zetaD (((s : ℂ) + (y : ℂ) * Complex.I + 1) / 2) -
          zetaD (((s : ℂ) + (y : ℂ) * Complex.I) / 2)) +
        3 * (zetaD (((s : ℂ) + (y : ℂ) * Complex.I + 4) / 6) -
          zetaD (((s : ℂ) + (y : ℂ) * Complex.I + 1) / 6)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      exact ex20Lhs_eq (by simp [hs])
    have hw : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) t :=
      Complex.ofRealCLM.hasDerivAt.add_const _
    have h1 := (hasDerivAt_zetaD (by simp; linarith)).scomp t ((hw.add_const 1).div_const (2 : ℂ))
    have h2 := (hasDerivAt_zetaD (by simp; linarith)).scomp t (hw.div_const (2 : ℂ))
    have h3 := (hasDerivAt_zetaD (by simp; linarith)).scomp t ((hw.add_const 4).div_const (6 : ℂ))
    have h4 := (hasDerivAt_zetaD (by simp; linarith)).scomp t ((hw.add_const 1).div_const (6 : ℂ))
    have htot : HasDerivAt (fun s : ℝ ↦ (Real.log (12 * Real.sqrt 3) : ℂ) +
        (zetaD (((s : ℂ) + (y : ℂ) * Complex.I + 1) / 2) -
          zetaD (((s : ℂ) + (y : ℂ) * Complex.I) / 2)) +
        3 * (zetaD (((s : ℂ) + (y : ℂ) * Complex.I + 4) / 6) -
          zetaD (((s : ℂ) + (y : ℂ) * Complex.I + 1) / 6)))
        ((1 / 2 : ℂ) * (Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 1) / 2) -
            Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I) / 2)) +
          (1 / 2 : ℂ) * (Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 4) / 6) -
            Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 1) / 6))) t := by
      refine (((hasDerivAt_const t (Real.log (12 * Real.sqrt 3) : ℂ)).add
        (h1.sub h2)).add ((h3.sub h4).const_mul (3 : ℂ))).congr_deriv ?_
      simp only [smul_eq_mul]; ring
    exact htot.congr_of_eventuallyEq hev
  have hd_im : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (f s).im)
        (((1 / 2 : ℂ) * (Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 1) / 2) -
            Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I) / 2)) +
          (1 / 2 : ℂ) * (Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 4) / 6) -
            Complex.digamma (((t : ℂ) + (y : ℂ) * Complex.I + 1) / 6))).im) t := fun t ht ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd_f t ht)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (hd_im t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  have ht0 : t ∈ Set.Ioi (0 : ℝ) := interior_subset ht
  rw [(hd_im t ht0).deriv]
  set w₁ : ℂ := ((t : ℂ) + (y : ℂ) * Complex.I) / 2
  set w₂ : ℂ := ((t : ℂ) + (y : ℂ) * Complex.I + 1) / 6
  have hw₁_re : 0 < w₁.re := by simp [w₁, Set.mem_Ioi.mp ht0]
  have hw₁_im : 0 < w₁.im := by simp [w₁]; linarith
  have hw₂_re : 0 < w₂.re := by simp [w₂]; linarith [Set.mem_Ioi.mp ht0]
  have hw₂_im : 0 < w₂.im := by simp [w₂]; linarith
  have hn1 := im_digamma_add_half_sub_digamma_neg hw₁_re hw₁_im
  have hn2 := im_digamma_add_half_sub_digamma_neg hw₂_re hw₂_im
  have hhalf_im : ∀ z : ℂ, ((1 / 2 : ℂ) * z).im = (1 / 2 : ℝ) * z.im := fun z ↦ by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  rw [show ((t : ℂ) + (y : ℂ) * Complex.I + 1) / 2 = w₁ + 1 / 2 by dsimp [w₁]; ring,
    show ((t : ℂ) + (y : ℂ) * Complex.I + 4) / 6 = w₂ + 1 / 2 by dsimp [w₂]; ring,
    Complex.add_im, hhalf_im, hhalf_im]
  linarith

private lemma gammaRatioHalf_octant {t : ℝ} (ht : 0 < t) :
    let q : ℂ := Complex.Gamma (3 / 4 + (t : ℂ) * Complex.I) /
      Complex.Gamma (1 / 4 + (t : ℂ) * Complex.I)
    0 < q.im ∧ q.im < q.re := by
  intro q
  set z₁ : ℂ := 1 / 4 + (t : ℂ) * Complex.I
  set z₂ : ℂ := 3 / 4 + (t : ℂ) * Complex.I
  have hg₁_ne : Complex.Gamma z₁ ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [z₁, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, add_zero]
      norm_num)
  have hg₂_ne : Complex.Gamma z₂ ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [z₂, Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero]
      norm_num)
  have hone_sub : 1 - z₁ = starRingEnd ℂ z₂ := by
    apply Complex.ext
    · simp only [z₁, z₂, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.div_ofNat_re,
        Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.conj_re]
      norm_num
    · simp only [z₁, z₂, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.div_ofNat_im,
        Complex.im_ofNat, zero_div, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.conj_im]
      ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z₁
  rw [hone_sub, Complex.Gamma_conj] at hrefl
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * z₁) =
      ((Real.sqrt 2 / 2 * Real.cosh (Real.pi * t) : ℝ) : ℂ) +
        ((Real.sqrt 2 / 2 * Real.sinh (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * z₁ = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * Complex.I
        by dsimp [z₁]; push_cast; ring,
      Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.sin_pi_div_four, Real.cos_pi_div_four]
    push_cast; ring
  have hq_eq : q = ((‖Complex.Gamma z₂‖ ^ 2 / Real.pi : ℝ) : ℂ) *
      Complex.sin ((Real.pi : ℂ) * z₁) := by
    have hconj_mul : Complex.Gamma z₂ * starRingEnd ℂ (Complex.Gamma z₂) =
        ((‖Complex.Gamma z₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj_ne : starRingEnd ℂ (Complex.Gamma z₂) ≠ 0 :=
      fun h ↦ hg₂_ne (by simpa using congrArg (starRingEnd ℂ) h)
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z₁) ≠ 0 := by
      intro h; rw [h, div_zero] at hrefl
      exact mul_ne_zero hg₁_ne hconj_ne hrefl
    calc q = (Complex.Gamma z₂ * starRingEnd ℂ (Complex.Gamma z₂)) /
          (Complex.Gamma z₁ * starRingEnd ℂ (Complex.Gamma z₂)) := by
          dsimp [q]; rw [mul_div_mul_right _ _ hconj_ne]
      _ = ((‖Complex.Gamma z₂‖ ^ 2 : ℝ) : ℂ) /
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z₁)) := by rw [hconj_mul, hrefl]
      _ = ((‖Complex.Gamma z₂‖ ^ 2 / Real.pi : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * z₁) := by
          push_cast; field_simp [hpi_ne, hsin_ne]
  have hscale : 0 < ‖Complex.Gamma z₂‖ ^ 2 / Real.pi :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hg₂_ne)) Real.pi_pos
  have hsh_pos : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hsh_lt : Real.sinh (Real.pi * t) < Real.cosh (Real.pi * t) := Real.sinh_lt_cosh (Real.pi * t)
  rw [hq_eq, hsin_eq]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero, mul_one, zero_add]
  exact ⟨mul_pos hscale (mul_pos (by positivity) hsh_pos),
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsh_lt (by positivity)) hscale⟩

private lemma im_ex20Lhs_half_mem_Ioo {y : ℝ} (hy : 0 < y) :
    (ex20Lhs ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)).im ∈ Set.Ioo 0 Real.pi := by
  let φ : ℝ → ℝ := fun u ↦ (ex20Lhs ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)).im
  have hsin_pos : ∀ {u : ℝ}, 0 < u → 0 < Real.sin (φ u) := fun {u} hu ↦ by
    have ha : 0 < ((1 / 2 : ℂ) + (u : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, add_zero]
      norm_num
    have hexp := exp_deriv_cube_root_log_gamma ha
    have hq1 := gammaRatioHalf_octant (show 0 < u / 2 by positivity)
    have hq2 := gammaRatioHalf_octant (show 0 < u / 6 by positivity)
    set w₁ : ℂ := Complex.Gamma (3 / 4 + ((u / 2 : ℝ) : ℂ) * Complex.I) /
      Complex.Gamma (1 / 4 + ((u / 2 : ℝ) : ℂ) * Complex.I)
    set w₂ : ℂ := Complex.Gamma (3 / 4 + ((u / 6 : ℝ) : ℂ) * Complex.I) /
      Complex.Gamma (1 / 4 + ((u / 6 : ℝ) : ℂ) * Complex.I)
    have heq_w : 12 * (Real.sqrt 3 : ℂ) *
        Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 2) *
        Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 4) / 6) ^ 3 /
        (Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2) *
          Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 6) ^ 3) =
        ((12 * Real.sqrt 3 : ℝ) : ℂ) * ((w₁ * w₂) * w₂ ^ 2) := by
      have hw₁ : Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 2) /
          Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2) = w₁ := by
        dsimp [w₁]; congr 2 <;> push_cast <;> ring
      have hw₂ : Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 4) / 6) /
          Complex.Gamma (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 6) = w₂ := by
        dsimp [w₂]; congr 2 <;> push_cast <;> ring
      rw [← hw₁, ← hw₂]; push_cast; ring
    change 0 < Real.sin (ex20Lhs ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)).im
    have him_pos : 0 < (Complex.exp (ex20Lhs ((1 / 2 : ℂ) + (u : ℂ) * Complex.I))).im := by
      have him_eq := congrArg Complex.im hexp
      change (Complex.exp (ex20Lhs ((1 / 2 : ℂ) + (u : ℂ) * Complex.I))).im = _ at him_eq
      rw [him_eq, heq_w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have h12 : 0 < 12 * Real.sqrt 3 := by positivity
      have hw12_re : 0 < (w₁ * w₂).re := by
        rw [Complex.mul_re]; nlinarith [hq1.1, hq1.2, hq2.1, hq2.2]
      have hw12_im : 0 < (w₁ * w₂).im := by
        rw [Complex.mul_im]; nlinarith [hq1.1, hq1.2, hq2.1, hq2.2]
      have hw22_re : 0 < (w₂ ^ 2).re := by
        rw [sq, Complex.mul_re]; nlinarith [hq2.1, hq2.2]
      have hw22_im : 0 < (w₂ ^ 2).im := by
        rw [sq, Complex.mul_im]; nlinarith [hq2.1, hq2.2]
      have hprod_im : 0 < ((w₁ * w₂) * w₂ ^ 2).im := by rw [Complex.mul_im]; nlinarith
      exact mul_pos h12 hprod_im
    rw [Complex.exp_im] at him_pos
    exact pos_of_mul_pos_right him_pos (Real.exp_pos _).le
  have h0 : φ 0 = 0 := by
    have hconj := ex20Lhs_conj (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
    have hconj_eq : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
      apply Complex.ext <;> simp
    rw [hconj_eq] at hconj
    have him := congrArg Complex.im hconj; rw [Complex.conj_im] at him
    simp only [φ, Complex.ofReal_zero, zero_mul, add_zero]
    linarith
  have hcont : ContinuousOn φ (Set.Icc 0 y) := fun u _ ↦ by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : (fun t : ℝ ↦ ex20Lhs ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (Real.log (12 * Real.sqrt 3) : ℂ) +
          (zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 2) -
            zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)) +
          3 * (zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 4) / 6) -
            zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 6)) :=
      Eventually.of_forall fun t ↦ ex20Lhs_eq (by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, add_zero]
        norm_num)
    have hc_z : ContinuousAt (fun t : ℝ ↦ (Real.log (12 * Real.sqrt 3) : ℂ) +
        (zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 2) -
          zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)) +
        3 * (zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 4) / 6) -
          zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 6))) u := by
      have c_w : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I) u :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hre_w : ((1 / 2 : ℂ) + (u : ℂ) * Complex.I).re = 1 / 2 := by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero]
      have hU1 : ((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 2 ∈ {z : ℂ | 0 < z.re} := by
        change 0 < (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 2).re
        rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hre_w]; norm_num
      have hU2 : ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2 ∈ {z : ℂ | 0 < z.re} := by
        change 0 < (((1 / 2 : ℂ) + (u : ℂ) * Complex.I) / 2).re
        rw [Complex.div_ofNat_re, hre_w]; norm_num
      have hU3 : ((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 4) / 6 ∈ {z : ℂ | 0 < z.re} := by
        change 0 < (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 4) / 6).re
        rw [Complex.div_ofNat_re, Complex.add_re, Complex.re_ofNat, hre_w]; norm_num
      have hU4 : ((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 6 ∈ {z : ℂ | 0 < z.re} := by
        change 0 < (((1 / 2 : ℂ) + (u : ℂ) * Complex.I + 1) / 6).re
        rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hre_w]; norm_num
      have hdz : ∀ z : ℂ, z ∈ {w : ℂ | 0 < w.re} → ContinuousAt zetaD z := fun z hz ↦
        (differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
          (hU.mem_nhds hz)).continuousAt
      have d1 : ContinuousAt (fun t : ℝ ↦
          zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 2)) u :=
        (hdz _ hU1).comp (f := fun t : ℝ ↦ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 2)
          ((c_w.fun_add continuousAt_const).div_const 2)
      have d2 : ContinuousAt (fun t : ℝ ↦ zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)) u :=
        (hdz _ hU2).comp (f := fun t : ℝ ↦ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2)
          (c_w.div_const 2)
      have d3 : ContinuousAt (fun t : ℝ ↦
          zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 4) / 6)) u :=
        (hdz _ hU3).comp (f := fun t : ℝ ↦ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 4) / 6)
          ((c_w.fun_add continuousAt_const).div_const 6)
      have d4 : ContinuousAt (fun t : ℝ ↦
          zetaD (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 6)) u :=
        (hdz _ hU4).comp (f := fun t : ℝ ↦ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) / 6)
          ((c_w.fun_add continuousAt_const).div_const 6)
      exact ((continuousAt_const (y := (Real.log (12 * Real.sqrt 3) : ℂ))).add
        (d1.sub d2)).add ((continuousAt_const (y := (3 : ℂ))).mul (d3.sub d4))
    exact (Complex.continuous_im.continuousAt.comp (hc_z.congr hev.symm)).continuousWithinAt
  change φ y ∈ Set.Ioo 0 Real.pi
  constructor
  · by_contra hle; push Not at hle
    rcases le_or_gt (-Real.pi) (φ y) with hge | hlt
    · have hs0 : Real.sin (-φ y) ≥ 0 := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [Real.sin_neg] at hs0; linarith [hsin_pos hy]
    · obtain ⟨u₀, hu₀, hfu₀⟩ := intermediate_value_Icc' hy.le hcont
        (show -Real.pi ∈ Set.Icc (φ y) (φ 0) by rw [h0]; exact ⟨hlt.le, by linarith [Real.pi_pos]⟩)
      have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 fun h ↦ by
        rw [← h, h0] at hfu₀; linarith [Real.pi_pos]
      have hs := hsin_pos hu₀_pos
      rw [hfu₀, Real.sin_neg, Real.sin_pi, neg_zero] at hs
      exact lt_irrefl 0 hs
  · by_contra hle; push Not at hle
    obtain ⟨u₀, hu₀, hfu₀⟩ := intermediate_value_Icc hy.le hcont
      (show Real.pi ∈ Set.Icc (φ 0) (φ y) by rw [h0]; exact ⟨Real.pi_pos.le, hle⟩)
    have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 fun h ↦ by
      rw [← h, h0] at hfu₀; linarith [Real.pi_pos]
    have hs := hsin_pos hu₀_pos
    rw [hfu₀, Real.sin_pi] at hs
    exact lt_irrefl 0 hs

/-- **Example 20 Principal-Branch Bound (`main.tex:510-520`)**: `|Im(LHS_20 a)| < π` on
`1 / 2 < a.re`. -/
theorem abs_im_deriv_cube_root_log_gamma_lt_pi {a : ℂ} (ha : 1 / 2 < a.re) :
    |((-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s a) 0 -
      (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s a) 0).im| <
      Real.pi := by
  change |(ex20Lhs a).im| < Real.pi
  have him_pos : ∀ {z : ℂ}, 1 / 2 < z.re → 0 < z.im →
      0 < (ex20Lhs z).im ∧ (ex20Lhs z).im < Real.pi := fun {z} hz_re hz_im ↦ by
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hanti := strictAntiOn_im_ex20Lhs hz_im
    have hlt_pi : (ex20Lhs z).im < Real.pi := by
      have h1 := hanti (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0)
        (by change 0 < z.re; linarith) hz_re
      dsimp only at h1
      rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at h1
      rw [hz_eq]
      exact h1.trans (im_ex20Lhs_half_mem_Ioo hz_im).2
    have hpos : 0 < (ex20Lhs z).im := by
      by_contra hle; push Not at hle
      have hnext := hanti (by change 0 < z.re; linarith) (by change 0 < z.re + 1; linarith)
        (by linarith)
      dsimp only at hnext
      set ε := -(ex20Lhs (((z.re + 1 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)).im
      have hε : 0 < ε := by
        dsimp [ε]
        have hlt0 : (ex20Lhs (((z.re + 1 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)).im < 0 := by
          rw [hz_eq] at hle; linarith
        linarith
      have hle_lim : ∀ x : ℝ, z.re + 1 ≤ x →
          (ex20Lhs ((x : ℂ) + (z.im : ℂ) * Complex.I)).im ≤ -ε := fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hlt
        · dsimp [ε]; rw [neg_neg]
        · have hlt' := hanti (by change 0 < z.re + 1; linarith) (by change 0 < x; linarith) hlt
          dsimp only [ε] at hlt' ⊢
          linarith
      have hlim_le : (0 : ℝ) ≤ -ε := le_of_tendsto (im_ex20Lhs_atTop z.im)
        (eventually_atTop.mpr ⟨z.re + 1, hle_lim⟩)
      linarith
    exact ⟨hpos, hlt_pi⟩
  rcases lt_trichotomy a.im 0 with him | him | him
  · have hpos := him_pos (z := starRingEnd ℂ a) (by simpa using ha) (by simp [him])
    rw [ex20Lhs_conj (by linarith), Complex.conj_im] at hpos
    rw [abs_lt]; constructor <;> linarith
  · have ha_eq : starRingEnd ℂ a = a := Complex.ext rfl (by simp [him])
    have hconj := ex20Lhs_conj (by linarith : 0 < a.re)
    rw [ha_eq] at hconj
    have him0 : (ex20Lhs a).im = 0 := by
      have h := congrArg Complex.im hconj; rw [Complex.conj_im] at h; linarith
    rw [him0, abs_zero]; exact Real.pi_pos
  · have hpos := him_pos ha him
    rw [abs_of_pos hpos.1]; exact hpos.2

private lemma tendsto_y_mul_zetaD_diff_im {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦
      y * ((zetaD ((x₀ : ℂ) + ((c * y : ℝ) : ℂ) * Complex.I + 1 / 2) -
        zetaD ((x₀ : ℂ) + ((c * y : ℝ) : ℂ) * Complex.I)).im - Real.pi / 4))
      atTop (𝓝 (1 / (8 * c) - x₀ / (2 * c))) := by
  let w : ℝ → ℂ := fun y ↦ (x₀ : ℂ) + ((c * y : ℝ) : ℂ) * Complex.I
  have hlogTaylor3 (z : ℂ) : Complex.logTaylor 3 z = z - z ^ 2 / 2 := by
    rw [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    simp; ring
  have hw_re : ∀ y : ℝ, (w y).re = x₀ := fun y ↦ by simp [w]
  have hw_im : ∀ y : ℝ, (w y).im = c * y := fun y ↦ by simp [w]
  have hw_ne : ∀ y : ℝ, w y ≠ 0 := fun y h ↦ by
    have := hw_re y; rw [h, Complex.zero_re] at this; linarith
  have hev : (fun y : ℝ ↦ y * ((zetaD (w y + 1 / 2) - zetaD (w y)).im - Real.pi / 4)) =ᶠ[atTop]
      fun y : ℝ ↦
        y * ((w y * Complex.log (1 + 1 / (2 * w y)) - 1 / 2 + 1 / (8 * w y)).im) +
          y * (-1 / (8 * w y)).im +
          y * (((1 / 2 : ℂ) * Complex.log (w y)).im - Real.pi / 4) +
          y * ((1 / 2 : ℂ) * (emRem (w y + 1 / 2) - emRem (w y))).im := by
    filter_upwards with y
    rw [zetaD_eq_binet (by simp [w]; linarith), zetaD_eq_binet (by rw [hw_re]; exact hx₀)]
    have hlog : Complex.log (w y + 1 / 2) - Complex.log (w y) =
        Complex.log (1 + 1 / (2 * w y)) := by
      rw [← log_div_of_re_pos (by simp [w]; linarith) (by rw [hw_re]; exact hx₀)]
      congr 1; field_simp [hw_ne y]
    have hsplit : ((w y + 1 / 2 - 1 / 2) * Complex.log (w y + 1 / 2) - (w y + 1 / 2) +
          1 / 2 * emRem (w y + 1 / 2)) -
          ((w y - 1 / 2) * Complex.log (w y) - w y + 1 / 2 * emRem (w y)) =
        (w y * Complex.log (1 + 1 / (2 * w y)) - 1 / 2 + 1 / (8 * w y)) + (-1 / (8 * w y)) +
          (1 / 2 : ℂ) * Complex.log (w y) +
          (1 / 2 : ℂ) * (emRem (w y + 1 / 2) - emRem (w y)) := by
      linear_combination w y * hlog
    rw [hsplit]; simp only [Complex.add_im]; ring
  rw [tendsto_congr' hev]
  have ht1 : Tendsto (fun y : ℝ ↦
      y * (w y * Complex.log (1 + 1 / (2 * w y)) - 1 / 2 + 1 / (8 * w y)).im) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      ((tendsto_const_nhds (x := (1 : ℝ) / (12 * c ^ 2))).div_atTop tendsto_id)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 / c)] with y hy
    have hcy : 1 ≤ c * y := (div_le_iff₀' hc).mp hy
    have hy_pos : 0 < y := lt_of_lt_of_le (div_pos one_pos hc) hy
    have hw_norm : c * y ≤ ‖w y‖ := by rw [← hw_im y]; exact Complex.im_le_norm (w y)
    have h12 : ‖1 / (2 * w y)‖ = 1 / (2 * ‖w y‖) := by
      rw [norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hz_le : ‖1 / (2 * w y)‖ ≤ 1 / 2 := by
      rw [h12, one_div]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hinv2 : (1 - ‖1 / (2 * w y)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hlt := Complex.norm_log_sub_logTaylor_le 2 (lt_of_le_of_lt hz_le (by norm_num))
    rw [hlogTaylor3] at hlt
    have hcube : ‖1 / (2 * w y)‖ ^ (2 + 1) * (1 - ‖1 / (2 * w y)‖)⁻¹ / ((2 : ℕ) + 1) ≤
        (1 / (2 * ‖w y‖)) ^ 3 * 2 / 3 := by
      rw [h12, show (2 + 1 : ℕ) = 3 by decide, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
      gcongr; rw [← h12]; exact hinv2
    have heq_w : w y * Complex.log (1 + 1 / (2 * w y)) - 1 / 2 + 1 / (8 * w y) =
        w y * (Complex.log (1 + 1 / (2 * w y)) -
          (1 / (2 * w y) - (1 / (2 * w y)) ^ 2 / 2)) := by
      field_simp [hw_ne y]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy_pos]
    calc y * |(w y * Complex.log (1 + 1 / (2 * w y)) - 1 / 2 + 1 / (8 * w y)).im|
        ≤ y * ‖w y * Complex.log (1 + 1 / (2 * w y)) - 1 / 2 + 1 / (8 * w y)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hy_pos.le
      _ = y * (‖w y‖ * ‖Complex.log (1 + 1 / (2 * w y)) -
            (1 / (2 * w y) - (1 / (2 * w y)) ^ 2 / 2)‖) := by rw [heq_w, norm_mul]
      _ ≤ y * (‖w y‖ * (‖1 / (2 * w y)‖ ^ (2 + 1) * (1 - ‖1 / (2 * w y)‖)⁻¹ / ((2 : ℕ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt (norm_nonneg _)) hy_pos.le
      _ ≤ y * (‖w y‖ * ((1 / (2 * ‖w y‖)) ^ 3 * 2 / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube (norm_nonneg _)) hy_pos.le
      _ = 1 / (12 * ‖w y‖ ^ 2) * y := by field_simp [(by linarith : ‖w y‖ ≠ 0)]; ring
      _ ≤ 1 / (12 * (c * y) ^ 2) * y := by gcongr
      _ = 1 / (12 * c ^ 2) / y := by field_simp [hc.ne', hy_pos.ne']
  have ht2 : Tendsto (fun y : ℝ ↦ y * (-1 / (8 * w y)).im) atTop (𝓝 (1 / (8 * c))) := by
    have heq : (fun y : ℝ ↦ y * (-1 / (8 * w y)).im) =ᶠ[atTop]
        fun y : ℝ ↦ (c / 8) / ((x₀ / y) ^ 2 + c ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [show -1 / (8 * w y) = ((-1 / 8 : ℝ) : ℂ) * (w y)⁻¹ by
          push_cast; field_simp [hw_ne y],
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im,
        Complex.normSq_apply, hw_re, hw_im]
      field_simp [hy.ne', (show x₀ * x₀ + c * y * (c * y) ≠ 0 by positivity)]
    rw [tendsto_congr' heq, show 1 / (8 * c) = (c / 8) / c ^ 2 by field_simp [hc.ne']]
    have hq : Tendsto (fun y : ℝ ↦ (x₀ / y) ^ 2 + c ^ 2) atTop (𝓝 (c ^ 2)) := by
      simpa using (((tendsto_const_nhds (x := x₀)).div_atTop tendsto_id).pow 2).add
        (tendsto_const_nhds (x := c ^ 2))
    exact (tendsto_const_nhds (x := c / 8)).div hq (pow_ne_zero 2 hc.ne')
  have ht3 : Tendsto (fun y : ℝ ↦ y * (((1 / 2 : ℂ) * Complex.log (w y)).im - Real.pi / 4))
      atTop (𝓝 (-x₀ / (2 * c))) := by
    have heq : (fun y : ℝ ↦ y * (((1 / 2 : ℂ) * Complex.log (w y)).im - Real.pi / 4)) =ᶠ[atTop]
        fun y : ℝ ↦ -(x₀ / (2 * c)) * (Real.arctan (x₀ / (c * y)) / (x₀ / (c * y))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have him_pos : 0 < c * y := mul_pos hc hy
      have harg : (w y).arg = Real.pi / 2 - Real.arctan (x₀ / (c * y)) := by
        rw [arg_of_re_pos (by rw [hw_re]; exact hx₀), hw_im, hw_re,
          show c * y / x₀ = (x₀ / (c * y))⁻¹ by field_simp [hx₀.ne', him_pos.ne'],
          Real.arctan_inv_of_pos (div_pos hx₀ him_pos)]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.log_im, harg]
      field_simp [hc.ne', hx₀.ne', hy.ne']; ring
    rw [tendsto_congr' heq]
    have hslope : Tendsto (fun t : ℝ ↦ (Real.arctan t - Real.arctan 0) / (t - 0)) (𝓝[≠] 0)
        (𝓝 (1 / (1 + 0 ^ 2))) :=
      (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)).congr
        fun t ↦ by simp [slope_def_field]
    simp only [Real.arctan_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, div_one] at hslope
    have hcomp : Tendsto (fun y : ℝ ↦ x₀ / (c * y)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc tendsto_id),
         eventually_gt_atTop 0 |>.mono fun y hy ↦ (div_pos hx₀ (mul_pos hc hy)).ne'⟩
    have hlim := ((tendsto_const_nhds (x := -(x₀ / (2 * c)))).mul (hslope.comp hcomp))
    simpa [div_eq_mul_inv, neg_div] using hlim
  have ht4 : Tendsto (fun y : ℝ ↦
      y * ((1 / 2 : ℂ) * (emRem (w y + 1 / 2) - emRem (w y))).im) atTop (𝓝 0) := by
    let C : ℝ := 1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      (by simpa using ((tendsto_const_nhds (x := C / (2 * c ^ (3 / 2 : ℝ)))).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 / c)] with y hy
    have hcy : 1 ≤ c * y := (div_le_iff₀' hc).mp hy
    have hy_pos : 0 < y := lt_of_lt_of_le (div_pos one_pos hc) hy
    have hbd := norm_emRem_sub_add_half_le (z := w y) (by rw [hw_re]; exact hx₀)
      (by rw [hw_im, abs_of_nonneg (by positivity)]; exact hcy)
    rw [hw_im, abs_of_nonneg (by positivity)] at hbd
    have hhalf_im : ∀ z : ℂ, ((1 / 2 : ℂ) * z).im = (1 / 2 : ℝ) * z.im := fun z ↦ by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy_pos, hhalf_im, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc y * ((1 / 2 : ℝ) * |(emRem (w y + 1 / 2) - emRem (w y)).im|)
        ≤ y * ((1 / 2 : ℝ) * ‖emRem (w y + 1 / 2) - emRem (w y)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)) hy_pos.le
      _ ≤ y * ((1 / 2 : ℝ) * (C / (c * y) ^ (3 / 2 : ℝ))) := by gcongr
      _ = (C / (2 * c ^ (3 / 2 : ℝ))) * y ^ (-2⁻¹ : ℝ) := by
          rw [Real.mul_rpow hc.le hy_pos.le, show (-2⁻¹ : ℝ) = -(1 / 2 : ℝ) by norm_num,
            Real.rpow_neg hy_pos.le, show y ^ (3 / 2 : ℝ) = y * y ^ (1 / 2 : ℝ) by
              rw [← Real.rpow_one_add' hy_pos.le (by norm_num)]; congr 1; norm_num]
          field_simp [hc.ne', hy_pos.ne', (Real.rpow_pos_of_pos hc (3 / 2)).ne',
            (Real.rpow_pos_of_pos hy_pos (1 / 2)).ne']
  have hlim_eq : (0 : ℝ) + 1 / (8 * c) + (-x₀ / (2 * c)) + 0 = 1 / (8 * c) - x₀ / (2 * c) := by
    ring
  rw [← hlim_eq]
  exact ((ht1.add ht2).add ht3).add ht4

/-- **Example 20 Strip Branch-Cut Asymptotic (`main.tex:510-520`)**: along `a = 1 / 4 + y * I`,
`y * (Im(LHS_20 a) - π) → 1 / 2` as `y → +∞`, so `π < Im(LHS_20 a)` for large `y`. -/
theorem tendsto_ex20_im_sub_pi_mul_y :
    Tendsto (fun y : ℝ ↦ y * (((-1 : ℂ) ^ (2 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 3 : ℂ)) s
          ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) 0 -
      (-1 : ℂ) ^ (1 / 3 : ℂ) *
        deriv (fun s ↦ Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 3 : ℂ)) s
          ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) 0).im - Real.pi)) atTop (𝓝 (1 / 2)) := by
  have heq : (fun y : ℝ ↦ y * ((ex20Lhs ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)).im - Real.pi)) =
      fun y : ℝ ↦
        y * ((zetaD (((1 / 8 : ℝ) : ℂ) + ((1 / 2 * y : ℝ) : ℂ) * Complex.I + 1 / 2) -
            zetaD (((1 / 8 : ℝ) : ℂ) + ((1 / 2 * y : ℝ) : ℂ) * Complex.I)).im - Real.pi / 4) +
          3 * (y * ((zetaD (((5 / 24 : ℝ) : ℂ) + ((1 / 6 * y : ℝ) : ℂ) * Complex.I + 1 / 2) -
            zetaD (((5 / 24 : ℝ) : ℂ) + ((1 / 6 * y : ℝ) : ℂ) * Complex.I)).im -
              Real.pi / 4)) := by
    ext y
    rw [ex20Lhs_eq (by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, add_zero]
        norm_num),
      Complex.add_im, Complex.add_im,
      show ((Real.log (12 * Real.sqrt 3) : ℂ)).im = 0 by simp, zero_add,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I + 1) / 2 =
          ((1 / 8 : ℝ) : ℂ) + ((1 / 2 * y : ℝ) : ℂ) * Complex.I + 1 / 2 by push_cast; ring,
      show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I) / 2 =
          ((1 / 8 : ℝ) : ℂ) + ((1 / 2 * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I + 4) / 6 =
          ((5 / 24 : ℝ) : ℂ) + ((1 / 6 * y : ℝ) : ℂ) * Complex.I + 1 / 2 by push_cast; ring,
      show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I + 1) / 6 =
          ((5 / 24 : ℝ) : ℂ) + ((1 / 6 * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    ring
  change Tendsto (fun y : ℝ ↦ y * ((ex20Lhs ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)).im - Real.pi))
    atTop (𝓝 (1 / 2))
  rw [heq]
  have ht1 := tendsto_y_mul_zetaD_diff_im (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ht2 := tendsto_y_mul_zetaD_diff_im (by norm_num : (0 : ℝ) < 5 / 24)
    (by norm_num : (0 : ℝ) < 1 / 6)
  have hlim_val : (1 / (8 * (1 / 2 : ℝ)) - (1 / 8 : ℝ) / (2 * (1 / 2 : ℝ))) +
      3 * (1 / (8 * (1 / 6 : ℝ)) - (5 / 24 : ℝ) / (2 * (1 / 6 : ℝ))) = 1 / 2 := by norm_num
  have hres := ht1.add ((tendsto_const_nhds (x := (3 : ℝ))).mul ht2)
  rw [hlim_val] at hres
  exact hres

end Papers.arxiv_2306_12565
