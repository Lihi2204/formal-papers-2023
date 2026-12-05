module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SincStrip
public import Papers.arxiv_2306_15175.SEStripBounds

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Single-Exponential Sinc Approximation Convergence

This module establishes the holomorphy and denominator lower bounds of the Single-Exponential
(SE) conformal map `seTransformC`, the infinite SE-Sinc discretization error bound, and full
proofs of the SE-Sinc convergence theorems with and without boundary treatment from Okayama,
Hara, and Goto (`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`) under standard Lean axioms:

* Holomorphy of `seTransformC` on `stripDomain d` for `d ≤ Real.pi`
  (`differentiableOn_seTransformC`), lower bound `min 1 (Real.sin b) ≤ ‖1 + seTransformC ζ‖`
  (`norm_one_add_seTransformC_ge`), and uniform boundary-ratio bound
  (`norm_seTransformC_div_one_add_le`).
* Infinite SE-Sinc discretization error (`se_discretization_error`) via
  `Approximation.norm_sub_deSincInf_le_of_strip` and boundary limit `b → d⁻`.
* SE-Sinc approximation convergence (`\label{thm:SE-Sinc}`, `thm_seSinc` and `thm_seSinc_sSup`),
  SE-Sinc convergence with boundary treatment (`\label{thm:SE-Sinc-boundary}`,
  `thm_seSinc_boundary` and `thm_seSinc_boundary_sSup`), and the Hölder-boundary specialization
  (`thm_seSinc_boundary_hoelder` and `thm_seSinc_boundary_hoelder_sSup`).
* Non-vacuity witness `seSincApprox_witness` for $f(z) = (z / (1 + z)) e^{-z}$.

## Source correspondence

* `sinc-coll-initval.tex` (Section 2.2):
  - `\label{thm:SE-Sinc}` (Okayama et al. 2020, Theorem 2.2): `thm_seSinc`, `thm_seSinc_sSup`.
  - `\label{thm:SE-Sinc-boundary}` (Okayama & Hamada 2019, Theorem 3):
    `thm_seSinc_boundary`, `thm_seSinc_boundary_sSup`.
  - Combined with `\label{lem:hoelder-SE}`: `thm_seSinc_boundary_hoelder`,
    `thm_seSinc_boundary_hoelder_sSup`.

-/

public section

open Complex Real Set Filter Topology MeasureTheory

namespace Papers.arxiv_2306_15175

/-! ### 1. Holomorphy and Lower Bounds for `seTransformC` -/

private lemma one_add_exp_mem_slitPlane {ζ : ℂ} (hζ : |ζ.im| < Real.pi) :
    1 + Complex.exp ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : ζ.im = 0
  · left
    have hζ_eq : ζ = (ζ.re : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im ζ, him]
      simp
    rw [hζ_eq, Complex.add_re, Complex.one_re, ← Complex.ofReal_exp, Complex.ofReal_re]
    linarith [Real.exp_pos ζ.re]
  · right
    have him_eq : (1 + Complex.exp ζ).im = Real.exp ζ.re * Real.sin ζ.im := by
      rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im]
    rw [him_eq]
    have hsin_ne : Real.sin ζ.im ≠ 0 := by
      rcases lt_or_gt_of_ne him with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [abs_lt.mp hζ])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.mp hζ])).ne'
    exact mul_ne_zero (Real.exp_pos ζ.re).ne' hsin_ne

/-- Complex differentiability of `seTransformC` on `stripDomain d` whenever `d ≤ Real.pi`. -/
theorem differentiableOn_seTransformC {d : ℝ} (hd : d ≤ Real.pi) :
    DifferentiableOn ℂ seTransformC (stripDomain d) := by
  intro ζ hζ
  rw [mem_stripDomain_iff] at hζ
  have hinner : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + Complex.exp w) ζ :=
    (differentiableAt_const (1 : ℂ)).add Complex.differentiableAt_exp
  have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 + Complex.exp w)) ζ :=
    hinner.clog (one_add_exp_mem_slitPlane (hζ.trans_le hd))
  have hfun : seTransformC = fun w : ℂ ↦ Complex.log (1 + Complex.exp w) := by
    ext w
    exact seTransformC_def w
  rw [hfun]
  exact hlog.differentiableWithinAt

private lemma real_exp_sub_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r - 1 ≤ (Real.exp 1 - 1) * r := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hr1) hr0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

private lemma norm_exp_sub_one_le_sharp {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ (Real.exp 1 - 1) * ‖w‖ := by
  have h1 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  exact h1.trans (real_exp_sub_one_le (norm_nonneg w) hw)

/-- Lower bound `min 1 (Real.sin b) ≤ ‖1 + seTransformC ζ‖` on the closed strip `|ζ.im| ≤ b`
for `0 < b < Real.pi`. -/
theorem norm_one_add_seTransformC_ge {b : ℝ} (hb0 : 0 < b) (hb : b < Real.pi)
    {ζ : ℂ} (hζ : |ζ.im| ≤ b) :
    min 1 (Real.sin b) ≤ ‖1 + seTransformC ζ‖ := by
  by_cases h1 : 1 ≤ ‖1 + seTransformC ζ‖
  · exact (min_le_left 1 (Real.sin b)).trans h1
  · push Not at h1
    have hsp : 1 + Complex.exp ζ ∈ Complex.slitPlane :=
      one_add_exp_mem_slitPlane (hζ.trans_lt hb)
    have hne : 1 + Complex.exp ζ ≠ 0 := Complex.slitPlane_ne_zero hsp
    have hexp_1pz : Complex.exp (1 + seTransformC ζ) - 1 =
        (Real.exp 1 : ℂ) * (((1 - Real.exp (-1) : ℝ) : ℂ) + Complex.exp ζ) := by
      have hexp1 : Complex.exp (1 : ℂ) = (Real.exp 1 : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
      rw [Complex.exp_add, seTransformC_def, Complex.exp_log hne, hexp1, Real.exp_neg]
      have hexp1_ne : (Real.exp 1 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 1).ne'
      push_cast
      field_simp [hexp1_ne]
      ring
    have hexp1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    set a : ℝ := 1 - Real.exp (-1)
    have ha_pos : 0 < a := by
      dsimp [a]
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have ha_mul : Real.exp 1 * a = Real.exp 1 - 1 := by
      dsimp [a]
      rw [mul_sub, mul_one, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos 1).ne']
    have hcos_le : Real.cos b ≤ Real.cos ζ.im := by
      rw [← Real.cos_abs ζ.im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hb.le hζ
    have hsq_lb : (a * Real.sin b) ^ 2 ≤ ‖(a : ℂ) + Complex.exp ζ‖ ^ 2 := by
      have hre_im : (a : ℂ) + Complex.exp ζ =
          ((a + Real.exp ζ.re * Real.cos ζ.im : ℝ) : ℂ) +
            ((Real.exp ζ.re * Real.sin ζ.im : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im ζ, Complex.exp_add, ← Complex.ofReal_exp,
          Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast
        ring
      rw [hre_im, Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      have hcs_y : Real.cos ζ.im ^ 2 + Real.sin ζ.im ^ 2 = 1 := Real.cos_sq_add_sin_sq ζ.im
      have hcs_b : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
      have hcross : 2 * a * Real.exp ζ.re * Real.cos b ≤
          2 * a * Real.exp ζ.re * Real.cos ζ.im :=
        mul_le_mul_of_nonneg_left hcos_le (by positivity)
      have hsq_id : (a + Real.exp ζ.re * Real.cos ζ.im) ^ 2 +
          (Real.exp ζ.re * Real.sin ζ.im) ^ 2 =
          a ^ 2 + 2 * a * Real.exp ζ.re * Real.cos ζ.im + Real.exp ζ.re ^ 2 := by
        linear_combination (Real.exp ζ.re ^ 2) * hcs_y
      have hsq_rhs : a ^ 2 + 2 * a * Real.exp ζ.re * Real.cos b + Real.exp ζ.re ^ 2 =
          (a * Real.cos b + Real.exp ζ.re) ^ 2 + (a * Real.sin b) ^ 2 := by
        linear_combination -(a ^ 2) * hcs_b
      nlinarith [sq_nonneg (a * Real.cos b + Real.exp ζ.re)]
    have hsin_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hb
    have hnorm_lb : a * Real.sin b ≤ ‖(a : ℂ) + Complex.exp ζ‖ := by
      nlinarith [hsq_lb, norm_nonneg ((a : ℂ) + Complex.exp ζ), mul_pos ha_pos hsin_pos]
    have hprod_lb : (Real.exp 1 - 1) * Real.sin b ≤ ‖Complex.exp (1 + seTransformC ζ) - 1‖ := by
      rw [hexp_1pz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
      calc (Real.exp 1 - 1) * Real.sin b
          = Real.exp 1 * (a * Real.sin b) := by rw [← ha_mul]; ring
        _ ≤ Real.exp 1 * ‖(a : ℂ) + Complex.exp ζ‖ :=
            mul_le_mul_of_nonneg_left hnorm_lb (Real.exp_pos 1).le
    have hupper := norm_exp_sub_one_le_sharp h1.le
    have hsin_le : Real.sin b ≤ ‖1 + seTransformC ζ‖ := by
      have hm : (Real.exp 1 - 1) * Real.sin b ≤ (Real.exp 1 - 1) * ‖1 + seTransformC ζ‖ :=
        hprod_lb.trans hupper
      exact le_of_mul_le_mul_left hm (sub_pos.mpr hexp1_gt1)
    exact (min_le_right 1 (Real.sin b)).trans hsin_le

/-- Uniform bound on `‖seTransformC ζ / (1 + seTransformC ζ)‖` on closed horizontal strips
`|ζ.im| ≤ b` with `0 < b < Real.pi`. -/
theorem norm_seTransformC_div_one_add_le {b : ℝ} (hb0 : 0 < b) (hb : b < Real.pi)
    {ζ : ℂ} (hζ : |ζ.im| ≤ b) :
    ‖seTransformC ζ / (1 + seTransformC ζ)‖ ≤
      (1 + (min 1 (Real.sin b))⁻¹) * (1 + Real.exp 1) / (1 + Real.exp (-ζ.re)) := by
  set m : ℝ := min 1 (Real.sin b)
  have hm_pos : 0 < m := lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi hb0 hb)
  have h1z_lb : m ≤ ‖1 + seTransformC ζ‖ := norm_one_add_seTransformC_ge hb0 hb hζ
  have h1z_ne : 1 + seTransformC ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm_pos h1z_lb)
  have hinv_le : ‖(1 + seTransformC ζ)⁻¹‖ ≤ m⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hm_pos h1z_lb
  have hden_pos : 0 < 1 + Real.exp (-ζ.re) := by positivity
  rcases le_total (-1 : ℝ) ζ.re with hre | hre
  · have hsplit : seTransformC ζ / (1 + seTransformC ζ) = 1 - (1 + seTransformC ζ)⁻¹ := by
      field_simp [h1z_ne]
      ring
    have hnorm1 : ‖seTransformC ζ / (1 + seTransformC ζ)‖ ≤ 1 + m⁻¹ := by
      rw [hsplit]
      calc ‖1 - (1 + seTransformC ζ)⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖(1 + seTransformC ζ)⁻¹‖ := norm_sub_le _ _
        _ ≤ 1 + m⁻¹ := by rw [norm_one]; linarith
    have hexp_le : 1 + Real.exp (-ζ.re) ≤ 1 + Real.exp 1 := by
      linarith [Real.exp_le_exp.mpr (by linarith : -ζ.re ≤ 1)]
    have h1_le : 1 ≤ (1 + Real.exp 1) / (1 + Real.exp (-ζ.re)) :=
      (one_le_div hden_pos).mpr hexp_le
    calc ‖seTransformC ζ / (1 + seTransformC ζ)‖
        ≤ 1 + m⁻¹ := hnorm1
      _ ≤ (1 + m⁻¹) * ((1 + Real.exp 1) / (1 + Real.exp (-ζ.re))) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (1 + m⁻¹) * (1 + Real.exp 1) / (1 + Real.exp (-ζ.re)) := by ring
  · have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hnorm_exp : ‖Complex.exp ζ‖ ≤ 1 / 2 := by
      rw [Complex.norm_exp]
      calc Real.exp ζ.re ≤ Real.exp (-1) := Real.exp_le_exp.mpr hre
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 2⁻¹ := inv_anti₀ zero_lt_two hexp_ge2
        _ = 1 / 2 := by ring
    have hlog_le : ‖seTransformC ζ‖ ≤ (3 / 2) * Real.exp ζ.re := by
      rw [seTransformC_def, ← Complex.norm_exp ζ]
      exact Complex.norm_log_one_add_half_le_self hnorm_exp
    have hexp_mul : Real.exp ζ.re * Real.exp (-ζ.re) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_le1 : Real.exp ζ.re ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_frac : Real.exp ζ.re ≤ 2 / (1 + Real.exp (-ζ.re)) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [hexp_mul, hexp_le1]
    have hconst : (3 : ℝ) * m⁻¹ ≤ (1 + m⁻¹) * (1 + Real.exp 1) := by
      nlinarith [inv_pos.mpr hm_pos, hexp_ge2]
    calc ‖seTransformC ζ / (1 + seTransformC ζ)‖
        = ‖seTransformC ζ‖ * ‖(1 + seTransformC ζ)⁻¹‖ := by rw [div_eq_mul_inv, norm_mul]
      _ ≤ ((3 / 2) * Real.exp ζ.re) * m⁻¹ :=
          mul_le_mul hlog_le hinv_le (norm_nonneg _) (by positivity)
      _ ≤ ((3 / 2) * (2 / (1 + Real.exp (-ζ.re)))) * m⁻¹ := by
          gcongr
      _ = (3 * m⁻¹) / (1 + Real.exp (-ζ.re)) := by ring
      _ ≤ (1 + m⁻¹) * (1 + Real.exp 1) / (1 + Real.exp (-ζ.re)) :=
          div_le_div_of_nonneg_right hconst hden_pos.le

/-! ### 2. Real-Line Decay, Strip Integrability, and SE Discretization Error -/

private lemma ofReal_mem_seDomain {d t : ℝ} (hd0 : 0 < d) (ht : 0 < t) :
    (t : ℂ) ∈ seDomain d := by
  refine ⟨(seInv t : ℂ), ?_, ?_⟩
  · rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]
    exact hd0
  · rw [seTransformC_ofReal, seTransform_seInv ht]

private lemma seTransform_mem_seDomain {d x : ℝ} (hd0 : 0 < d) :
    (seTransform x : ℂ) ∈ seDomain d := by
  refine ⟨(x : ℂ), ?_, seTransformC_ofReal x⟩
  rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]
  exact hd0

private lemma norm_seTransform_le_exp_left {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β)
    (x : ℝ) :
    ‖f (seTransform x : ℂ)‖ ≤ cDagger * Real.exp (α * x) := by
  have ht_pos : 0 < seTransform x := seTransform_pos x
  have h1t_pos : 0 < 1 + seTransform x := by linarith
  have hratio : ‖(seTransform x : ℂ) / (1 + (seTransform x : ℂ))‖ ≤ Real.exp x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ht_pos.le h1t_pos.le)]
    have hdiv : seTransform x / (1 + seTransform x) ≤ seTransform x :=
      div_le_self ht_pos.le (by linarith)
    have hlog : seTransform x ≤ Real.exp x := by
      rw [seTransform_def]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp x)]
    exact hdiv.trans hlog
  have hexp_le : ‖Complex.exp (-(seTransform x : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, seTransform_def,
      Real.exp_log (by positivity : 0 < 1 + Real.exp x)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos x])
  have h1 := hf_bound (seTransform x : ℂ) (seTransform_mem_seDomain hd0)
  have ha : ‖(seTransform x : ℂ) / (1 + (seTransform x : ℂ))‖ ^ α ≤ Real.exp (α * x) := by
    calc ‖(seTransform x : ℂ) / (1 + (seTransform x : ℂ))‖ ^ α
        ≤ Real.exp x ^ α := Real.rpow_le_rpow (norm_nonneg _) hratio hα.le
      _ = Real.exp (α * x) := by rw [← Real.exp_mul, mul_comm]
  have hb : ‖Complex.exp (-(seTransform x : ℂ))‖ ^ β ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) hexp_le hβ.le
  calc ‖f (seTransform x : ℂ)‖
      ≤ cDagger * ‖(seTransform x : ℂ) / (1 + (seTransform x : ℂ))‖ ^ α *
          ‖Complex.exp (-(seTransform x : ℂ))‖ ^ β := h1
    _ ≤ cDagger * Real.exp (α * x) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha hc.le) hb (by positivity) (by positivity)
    _ = cDagger * Real.exp (α * x) := mul_one _

private lemma norm_seTransform_le_exp_right {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β)
    (x : ℝ) :
    ‖f (seTransform x : ℂ)‖ ≤ cDagger * Real.exp (-β * x) := by
  have ht_pos : 0 < seTransform x := seTransform_pos x
  have h1t_pos : 0 < 1 + seTransform x := by linarith
  have hratio : ‖(seTransform x : ℂ) / (1 + (seTransform x : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ht_pos.le h1t_pos.le)]
    exact (div_le_one h1t_pos).mpr (by linarith)
  have hexp_le : ‖Complex.exp (-(seTransform x : ℂ))‖ ≤ Real.exp (-x) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, seTransform_def,
      Real.exp_log (by positivity : 0 < 1 + Real.exp x), Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos x) (by linarith)
  have h1 := hf_bound (seTransform x : ℂ) (seTransform_mem_seDomain hd0)
  have ha : ‖(seTransform x : ℂ) / (1 + (seTransform x : ℂ))‖ ^ α ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) hratio hα.le
  have hb : ‖Complex.exp (-(seTransform x : ℂ))‖ ^ β ≤ Real.exp (-β * x) := by
    calc ‖Complex.exp (-(seTransform x : ℂ))‖ ^ β
        ≤ Real.exp (-x) ^ β := Real.rpow_le_rpow (norm_nonneg _) hexp_le hβ.le
      _ = Real.exp (-β * x) := by rw [← Real.exp_mul]; ring_nf
  calc ‖f (seTransform x : ℂ)‖
      ≤ cDagger * ‖(seTransform x : ℂ) / (1 + (seTransform x : ℂ))‖ ^ α *
          ‖Complex.exp (-(seTransform x : ℂ))‖ ^ β := h1
    _ ≤ cDagger * 1 * Real.exp (-β * x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha hc.le) hb (by positivity) (by positivity)
    _ = cDagger * Real.exp (-β * x) := by ring

private lemma summable_exp_neg_mul_nat_se {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun n ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring

private lemma summable_norm_f_seTransformC {f : ℂ → ℂ} {d cDagger α β h : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h)
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β) :
    Summable (fun k : ℤ ↦ ‖f (seTransformC ((k * h : ℝ) : ℂ))‖) := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul_nat_se (mul_pos hβ hh)).mul_left cDagger)
    simp only [Int.cast_natCast, seTransformC_ofReal]
    refine (norm_seTransform_le_exp_right hd0 hc hα hβ hf_bound ((n : ℝ) * h)).trans_eq ?_
    ring_nf
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_exp_neg_mul_nat_se (mul_pos hα hh)).mul_left (cDagger * Real.exp (-(α * h))))
    rw [show (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -(((n : ℝ) + 1) * h) by push_cast; ring,
      seTransformC_ofReal]
    refine (norm_seTransform_le_exp_left hd0 hc hα hβ hf_bound
      (-(((n : ℝ) + 1) * h))).trans_eq ?_
    rw [mul_assoc cDagger, ← Real.exp_add]
    congr 2
    ring

private lemma integrable_exp_neg_rpow_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  let g : ℝ → ℝ := fun t ↦ -(1 / a) * Real.exp (-a * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-a * t)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 / a) * Real.exp (-a * x))
        (-(1 / a) * (Real.exp (-a * t) * (-a))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-a)).exp).const_mul (-(1 / a))
    have hval : -(1 / a) * (Real.exp (-a * t) * -a) = Real.exp (-a * t) := by
      field_simp [ha.ne']
    rw [hval] at hd1
    exact hd1
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -a * t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)).congr
        fun t ↦ by dsimp; ring
    simpa [g] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(1 / a))
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos _).le) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [g, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  exact ⟨hint, hval⟩

private lemma integrable_se_strip_weight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β) ∧
      ∫ t : ℝ, (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β ≤ 1 / α + 1 / β := by
  obtain ⟨hint_a, hval_a⟩ := integrable_exp_neg_rpow_Ioi hα
  obtain ⟨hint_b, hval_b⟩ := integrable_exp_neg_rpow_Ioi hβ
  let H1 : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-β * t))
  let H2 : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-α * t))
  have hH1 : Integrable H1 :=
    (integrable_indicator_iff measurableSet_Ici).mpr (hint_b.congr_set_ae Ioi_ae_eq_Ici.symm)
  have hH2 : Integrable H2 :=
    (integrable_indicator_iff measurableSet_Ici).mpr (hint_a.congr_set_ae Ioi_ae_eq_Ici.symm)
  have hH1_val : ∫ t : ℝ, H1 t = 1 / β := by
    rw [integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm, hval_b]
  have hH2_val : ∫ t : ℝ, H2 t = 1 / α := by
    rw [integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm, hval_a]
  have hdom : ∀ t : ℝ,
      (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β ≤ H1 t + H2 (-t) := by
    intro t
    have h1 : (1 + Real.exp (-t))⁻¹ ^ α ≤ 1 :=
      Real.rpow_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-t)])) hα.le
    have h2 : (1 + Real.exp t)⁻¹ ^ β ≤ 1 :=
      Real.rpow_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos t])) hβ.le
    rcases le_total 0 t with ht | ht
    · have hpow_b : (1 + Real.exp t)⁻¹ ^ β ≤ Real.exp (-β * t) := by
        calc (1 + Real.exp t)⁻¹ ^ β
            ≤ (Real.exp t)⁻¹ ^ β :=
              Real.rpow_le_rpow (by positivity)
                (inv_anti₀ (Real.exp_pos t) (by linarith)) hβ.le
          _ = Real.exp (-β * t) := by rw [← Real.exp_neg, ← Real.exp_mul]; ring_nf
      have hprod : (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β ≤ Real.exp (-β * t) :=
        (mul_le_of_le_one_left (by positivity) h1).trans hpow_b
      rw [show H1 t = Real.exp (-β * t) from Set.indicator_of_mem (ht : t ∈ Set.Ici 0) _]
      linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
        (fun s _ ↦ (Real.exp_pos (-α * s)).le) (-t)]
    · have hpow_a : (1 + Real.exp (-t))⁻¹ ^ α ≤ Real.exp (α * t) := by
        calc (1 + Real.exp (-t))⁻¹ ^ α
            ≤ (Real.exp (-t))⁻¹ ^ α :=
              Real.rpow_le_rpow (by positivity)
                (inv_anti₀ (Real.exp_pos (-t)) (by linarith)) hα.le
          _ = Real.exp (α * t) := by rw [← Real.exp_neg, neg_neg, ← Real.exp_mul, mul_comm]
      have hprod : (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β ≤ Real.exp (α * t) :=
        (mul_le_of_le_one_right (by positivity) h2).trans hpow_a
      rw [show H2 (-t) = Real.exp (-α * (-t)) from
        Set.indicator_of_mem (neg_nonneg.mpr ht : -t ∈ Set.Ici 0) _,
        show -α * (-t) = α * t by ring]
      linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
        (fun s _ ↦ (Real.exp_pos (-β * s)).le) t]
  have hcont : Continuous (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β) := by
    refine Continuous.mul ?_ ?_
    · exact ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
        (fun _ ↦ by dsimp; positivity)).rpow_const (fun _ ↦ Or.inl (by dsimp; positivity))
    · exact ((continuous_const.add Real.continuous_exp).inv₀
        (fun _ ↦ by dsimp; positivity)).rpow_const (fun _ ↦ Or.inl (by dsimp; positivity))
  have hint : Integrable (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β) :=
    (hH1.add hH2.comp_neg).mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hdom t)
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, (1 + Real.exp (-t))⁻¹ ^ α * (1 + Real.exp t)⁻¹ ^ β
      ≤ ∫ t : ℝ, (H1 t + H2 (-t)) := integral_mono hint (hH1.add hH2.comp_neg) hdom
    _ = (∫ t : ℝ, H1 t) + ∫ t : ℝ, H2 (-t) := integral_add hH1 hH2.comp_neg
    _ = 1 / β + 1 / α := by rw [integral_neg_eq_self H2, hH1_val, hH2_val]
    _ = 1 / α + 1 / β := add_comm _ _

private lemma se_strip_pointwise_bound {f : ℂ → ℂ} {d cDagger α β b : ℝ}
    (hb0 : 0 < b) (hbd : b < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β)
    {ζ : ℂ} (hζ : |ζ.im| ≤ b) :
    let K := (1 + (min 1 (Real.sin b))⁻¹) * (1 + Real.exp 1)
    let C := cDagger * K ^ α * (Real.cos (b / 2))⁻¹ ^ β
    ‖f (seTransformC ζ)‖ ≤ C * ((1 + Real.exp (-ζ.re))⁻¹ ^ α * (1 + Real.exp ζ.re)⁻¹ ^ β) := by
  intro K C
  have hb_pi : b < Real.pi := hbd.trans hd
  have hζ_d : ζ ∈ stripDomain d := by rw [mem_stripDomain_iff]; exact hζ.trans_lt hbd
  have hf := hf_bound (seTransformC ζ) ⟨ζ, hζ_d, rfl⟩
  have hdiv := norm_seTransformC_div_one_add_le hb0 hb_pi hζ
  have hK_pos : 0 < K := by
    have hm : 0 < min 1 (Real.sin b) :=
      lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi hb0 hb_pi)
    positivity
  have ha : ‖seTransformC ζ / (1 + seTransformC ζ)‖ ^ α ≤
      K ^ α * (1 + Real.exp (-ζ.re))⁻¹ ^ α := by
    calc ‖seTransformC ζ / (1 + seTransformC ζ)‖ ^ α
        ≤ (K * (1 + Real.exp (-ζ.re))⁻¹) ^ α := by
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le
          simpa [K, div_eq_mul_inv] using hdiv
      _ = K ^ α * (1 + Real.exp (-ζ.re))⁻¹ ^ α := Real.mul_rpow hK_pos.le (by positivity)
  have hcos_pos : 0 < Real.cos (b / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_le : Real.cos (b / 2) ≤ Real.cos (ζ.im / 2) := by
    rw [← Real.cos_abs (ζ.im / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    simp only [abs_div, Nat.abs_ofNat]
    linarith
  have hexp_ne : 1 + Complex.exp ζ ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_exp_mem_slitPlane (hζ.trans_lt hb_pi))
  have hexp_eq : Complex.exp (-seTransformC ζ) = (1 + Complex.exp ζ)⁻¹ := by
    rw [Complex.exp_neg, seTransformC_def, Complex.exp_log hexp_ne]
  have hexp_bd : ‖Complex.exp (-seTransformC ζ)‖ ≤
      (Real.cos (b / 2))⁻¹ * (1 + Real.exp ζ.re)⁻¹ := by
    conv_lhs => rw [hexp_eq, ← Complex.re_add_im ζ]
    have h421 := norm_inv_one_add_exp_le (x := ζ.re) (y := ζ.im) (hζ.trans_lt hb_pi)
    refine h421.trans ?_
    rw [one_div, mul_inv, mul_comm (1 + Real.exp ζ.re)⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hcos_pos hcos_le) (by positivity)
  have hb : ‖Complex.exp (-seTransformC ζ)‖ ^ β ≤
      (Real.cos (b / 2))⁻¹ ^ β * (1 + Real.exp ζ.re)⁻¹ ^ β := by
    calc ‖Complex.exp (-seTransformC ζ)‖ ^ β
        ≤ ((Real.cos (b / 2))⁻¹ * (1 + Real.exp ζ.re)⁻¹) ^ β :=
          Real.rpow_le_rpow (norm_nonneg _) hexp_bd hβ.le
      _ = (Real.cos (b / 2))⁻¹ ^ β * (1 + Real.exp ζ.re)⁻¹ ^ β :=
          Real.mul_rpow (inv_nonneg.mpr hcos_pos.le) (by positivity)
  calc ‖f (seTransformC ζ)‖
      ≤ cDagger * ‖seTransformC ζ / (1 + seTransformC ζ)‖ ^ α *
          ‖Complex.exp (-seTransformC ζ)‖ ^ β := hf
    _ ≤ cDagger * (K ^ α * (1 + Real.exp (-ζ.re))⁻¹ ^ α) *
          ((Real.cos (b / 2))⁻¹ ^ β * (1 + Real.exp ζ.re)⁻¹ ^ β) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha hc.le) hb (by positivity) (by positivity)
    _ = C * ((1 + Real.exp (-ζ.re))⁻¹ ^ α * (1 + Real.exp ζ.re)⁻¹ ^ β) := by
        dsimp [C]; ring

/-- Infinite SE-Sinc discretization error bound: for $f$ analytic and satisfying
`\eqref{eq:f-bound}` on `seDomain d` with `0 < d < Real.pi` and `α, β > 0`, there exists
`C₁ > 0` such that
`‖f t - deSincInf (fun ζ ↦ f (seTransformC ζ)) h (seInv t)‖ ≤`
`(C₁ / (1 - exp(-2πd/h))) * exp(-πd/h)` for all `h > 0` and `t > 0`. -/
theorem se_discretization_error {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C₁ > 0, ∀ h : ℝ, 0 < h → ∀ t : ℝ, 0 < t →
      ‖f (t : ℂ) -
          Approximation.deSincInf (fun ζ ↦ f (seTransformC ζ)) h (seInv t)‖ ≤
        (C₁ / (1 - Real.exp (-2 * Real.pi * d / h))) * Real.exp (-Real.pi * d / h) := by
  let F : ℂ → ℂ := fun ζ ↦ f (seTransformC ζ)
  let Kfn : ℝ → ℝ := fun b ↦ (1 + (min 1 (Real.sin b))⁻¹) * (1 + Real.exp 1)
  let Cfn : ℝ → ℝ := fun b ↦ cDagger * Kfn b ^ α * (Real.cos (b / 2))⁻¹ ^ β
  let C₁ : ℝ := 2 * Cfn d * (1 / α + 1 / β) / (Real.pi * d)
  have hKd_pos : 0 < Kfn d := by
    have hm : 0 < min 1 (Real.sin d) := lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi hd0 hd)
    dsimp [Kfn]
    positivity
  have hcosd_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hCd_pos : 0 < Cfn d := by dsimp [Cfn]; positivity
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁_pos, fun h hh t ht ↦ ?_⟩
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} :=
    hf_diff.comp (differentiableOn_seTransformC hd.le)
      (Set.mapsTo_image seTransformC (stripDomain d))
  have hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖) :=
    summable_norm_f_seTransformC hd0 hc hα hβ hh hf_bound
  obtain ⟨hg_int, hg_val⟩ := integrable_se_strip_weight hα hβ
  have hFt : F ((seInv t : ℝ) : ℂ) = f (t : ℂ) := by
    dsimp [F]
    rw [seTransformC_ofReal, seTransform_seInv ht]
  have hb_bound : ∀ b ∈ Set.Ioo 0 d,
      ‖f (t : ℂ) - Approximation.deSincInf F h (seInv t)‖ ≤
        (Real.exp (-Real.pi * b / h) /
            (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
          (2 * Cfn b * (1 / α + 1 / β)) := by
    intro b hb
    have hb0 : 0 < b := hb.1
    have hbd : b < d := hb.2
    have hb_pi : b < Real.pi := hbd.trans hd
    have hKb_pos : 0 < Kfn b := by
      have hm : 0 < min 1 (Real.sin b) :=
        lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi hb0 hb_pi)
      dsimp [Kfn]
      positivity
    have hcosb_pos : 0 < Real.cos (b / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hCb_pos : 0 < Cfn b := by dsimp [Cfn]; positivity
    have hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M := by
      refine ⟨Cfn b, fun ζ hζ ↦ ?_⟩
      have hpt := se_strip_pointwise_bound hb0 hbd hd hc hα hβ hf_bound hζ
      have ha1 : (1 + Real.exp (-ζ.re))⁻¹ ^ α ≤ 1 :=
        Real.rpow_le_one (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-ζ.re)])) hα.le
      have hb1 : (1 + Real.exp ζ.re)⁻¹ ^ β ≤ 1 :=
        Real.rpow_le_one (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos ζ.re])) hβ.le
      exact hpt.trans (mul_le_of_le_one_right hCb_pos.le
        ((mul_le_of_le_one_left (by positivity) ha1).trans hb1))
    have hpt_bot : ∀ s : ℝ, ‖F ((s : ℂ) - (b : ℂ) * Complex.I)‖ ≤
        Cfn b * ((1 + Real.exp (-s))⁻¹ ^ α * (1 + Real.exp s)⁻¹ ^ β) := fun s ↦ by
      have him : |((s : ℂ) - (b : ℂ) * Complex.I).im| ≤ b := by
        simp [abs_of_pos hb0]
      simpa [F, Kfn, Cfn] using se_strip_pointwise_bound hb0 hbd hd hc hα hβ hf_bound him
    have hpt_top : ∀ s : ℝ, ‖F ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        Cfn b * ((1 + Real.exp (-s))⁻¹ ^ α * (1 + Real.exp s)⁻¹ ^ β) := fun s ↦ by
      have him : |((s : ℂ) + (b : ℂ) * Complex.I).im| ≤ b := by
        simp [abs_of_pos hb0]
      simpa [F, Kfn, Cfn] using se_strip_pointwise_bound hb0 hbd hd hc hα hβ hf_bound him
    have hcont_bot : Continuous (fun s : ℝ ↦ F ((s : ℂ) - (b : ℂ) * Complex.I)) :=
      hF_diff.continuousOn.comp_continuous (by fun_prop) fun s ↦ by
        simpa [abs_of_pos hb0] using hbd
    have hcont_top : Continuous (fun s : ℝ ↦ F ((s : ℂ) + (b : ℂ) * Complex.I)) :=
      hF_diff.continuousOn.comp_continuous (by fun_prop) fun s ↦ by
        simpa [abs_of_pos hb0] using hbd
    have hF_bot : Integrable (fun s : ℝ ↦ F ((s : ℂ) - (b : ℂ) * Complex.I)) :=
      (hg_int.const_mul (Cfn b)).mono' hcont_bot.aestronglyMeasurable (ae_of_all _ hpt_bot)
    have hF_top : Integrable (fun s : ℝ ↦ F ((s : ℂ) + (b : ℂ) * Complex.I)) :=
      (hg_int.const_mul (Cfn b)).mono' hcont_top.aestronglyMeasurable (ae_of_all _ hpt_top)
    have hL1_bot : ∫ s : ℝ, ‖F ((s : ℂ) - (b : ℂ) * Complex.I)‖ ≤ Cfn b * (1 / α + 1 / β) := by
      have h1 := integral_mono hF_bot.norm (hg_int.const_mul (Cfn b)) hpt_bot
      rw [MeasureTheory.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hg_val hCb_pos.le)
    have hL1_top : ∫ s : ℝ, ‖F ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤ Cfn b * (1 / α + 1 / β) := by
      have h1 := integral_mono hF_top.norm (hg_int.const_mul (Cfn b)) hpt_top
      rw [MeasureTheory.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hg_val hCb_pos.le)
    have hstrip := Approximation.norm_sub_deSincInf_le_of_strip hh hb hF_diff hF_sum hF_bdd
      hF_bot hF_top (seInv t)
    rw [hFt] at hstrip
    have hden_b_pos : 0 < 1 - Real.exp (-2 * Real.pi * b / h) := by
      have hlt : Real.exp (-2 * Real.pi * b / h) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hb0]) hh)
      linarith
    have hpref_nn : 0 ≤ Real.exp (-Real.pi * b / h) /
        (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h))) :=
      div_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) hden_b_pos.le)
    refine hstrip.trans (mul_le_mul_of_nonneg_left ?_ hpref_nn)
    linarith
  let B : ℝ → ℝ := fun b ↦
    (Real.exp (-Real.pi * b / h) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
      (2 * Cfn b * (1 / α + 1 / β))
  have hmin_pos : min 1 (Real.sin d) ≠ 0 :=
    (lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi hd0 hd)).ne'
  have hexp_pos : 0 < 1 - Real.exp (-2 * Real.pi * d / h) := by
    have hlt : Real.exp (-2 * Real.pi * d / h) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hh)
    linarith
  have hcont_K : ContinuousAt Kfn d := by
    have hmin : ContinuousAt (fun b ↦ min (1 : ℝ) (Real.sin b)) d :=
      continuousAt_const.min Real.continuous_sin.continuousAt
    exact (continuousAt_const.add (hmin.inv₀ hmin_pos)).mul continuousAt_const
  have hcont_C : ContinuousAt Cfn d :=
    (continuousAt_const.mul (hcont_K.rpow continuousAt_const (Or.inl hKd_pos.ne'))).mul
      (((Real.continuous_cos.continuousAt.comp (continuousAt_id.div_const 2)).inv₀
        hcosd_pos.ne').rpow continuousAt_const (Or.inl (inv_pos.mpr hcosd_pos).ne'))
  have hcont_B : ContinuousAt B d := by
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) ?_ (by positivity))
      ((continuousAt_const.mul hcont_C).mul continuousAt_const)
    exact (continuousAt_const.mul continuousAt_id).mul
      (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp (by fun_prop)))
  have hlim := ge_of_tendsto hcont_B.continuousWithinAt
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hd0) hb_bound)
  refine hlim.trans_eq ?_
  dsimp [B, C₁]
  field_simp [Real.pi_ne_zero, hd0.ne', hexp_pos.ne']

/-! ### 3. SE-Sinc Convergence Theorems (`\label{thm:SE-Sinc}`, `\label{thm:SE-Sinc-boundary}`) -/

private noncomputable def complIccEquivSum (M N : ℕ) :
    ℕ ⊕ ℕ ≃ ↥((Finset.Icc (-(M : ℤ)) (N : ℤ) : Set ℤ)ᶜ) where
  toFun
    | Sum.inl k =>
        ⟨-(M : ℤ) - 1 - (k : ℤ), by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]
          omega⟩
    | Sum.inr k =>
        ⟨(N : ℤ) + 1 + (k : ℤ), by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]
          omega⟩
  invFun j :=
    if hj : (j : ℤ) ≤ -(M : ℤ) - 1 then Sum.inl ((-(M : ℤ) - 1 - (j : ℤ)).toNat)
    else Sum.inr (((j : ℤ) - ((N : ℤ) + 1)).toNat)
  left_inv
    | Sum.inl k => by simp; omega
    | Sum.inr k => by simp [show ¬ ((N : ℤ) + 1 + (k : ℤ) ≤ -(M : ℤ) - 1) by omega]
  right_inv j := by
    have hj := j.2
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc] at hj
    by_cases h : (j : ℤ) ≤ -(M : ℤ) - 1
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (by dsimp only; omega)

private lemma seSinc_tail_split {f : ℂ → ℂ} {d cDagger α β h : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h)
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β)
    (M N : ℕ) (t : ℝ) :
    let F : ℂ → ℂ := fun ζ ↦ f (seTransformC ζ)
    let a : ℤ → ℂ := fun j ↦
      F ((j * h : ℝ) : ℂ) * (Approximation.normSinc ((seInv t - j * h) / h) : ℂ)
    Approximation.deSincInf F h (seInv t) - seSincApprox f M N h t =
      (∑' k : ℕ, a (-(M : ℤ) - 1 - (k : ℤ))) + ∑' k : ℕ, a ((N : ℤ) + 1 + (k : ℤ)) := by
  intro F a
  have hsum_norm : Summable (fun j : ℤ ↦ ‖F ((j * h : ℝ) : ℂ)‖) :=
    summable_norm_f_seTransformC hd0 hc hα hβ hh hf_bound
  have ha_sum : Summable a :=
    Approximation.summable_deSincInf_of_summable_norm hsum_norm (seInv t)
  have happrox_eq : seSincApprox f M N h t = ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [a, F]
    rw [seTransformC_ofReal, sincBasis_def, Approximation.normSinc_def, mul_div_assoc]
  rw [Approximation.deSincInf_def, happrox_eq]
  change (∑' j : ℤ, a j) - ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a j = _
  rw [← ha_sum.sum_add_tsum_compl (s := Finset.Icc (-(M : ℤ)) (N : ℤ)), add_sub_cancel_left]
  have ha_compl : Summable (fun x : ↥((Finset.Icc (-(M : ℤ)) (N : ℤ) : Set ℤ)ᶜ) ↦ a x) :=
    ha_sum.subtype _
  have hsum_comp : Summable (fun x : ℕ ⊕ ℕ ↦ a (complIccEquivSum M N x)) :=
    (complIccEquivSum M N).summable_iff.mpr ha_compl
  rw [← (complIccEquivSum M N).tsum_eq (fun x ↦ a x),
    Summable.tsum_sum (hsum_comp.comp_injective Sum.inl_injective)
      (hsum_comp.comp_injective Sum.inr_injective)]
  dsimp [complIccEquivSum]

private lemma seSinc_tail_bound_left {f : ℂ → ℂ} {d cDagger α β h : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h)
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β)
    (M : ℕ) (t : ℝ) :
    ‖∑' k : ℕ, f (seTransformC (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
        (Approximation.normSinc
          ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ ≤
      (cDagger / (α * h)) * Real.exp (-α * (M : ℝ) * h) := by
  let b : ℕ → ℝ := fun k ↦ cDagger * Real.exp (-α * ((M : ℝ) + 1) * h) * (Real.exp (-α * h)) ^ k
  have hdom : ∀ k : ℕ,
      ‖f (seTransformC (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
          (Approximation.normSinc
            ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ ≤ b k := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖f (seTransformC (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ))‖ *
        |Approximation.normSinc
          ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h)| ≤
        ‖f (seTransformC (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ))‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (Approximation.abs_normSinc_le_one _)
    rw [seTransformC_ofReal] at h1 ⊢
    refine h1.trans ((norm_seTransform_le_exp_left hd0 hc hα hβ hf_bound _).trans_eq ?_)
    dsimp [b]
    rw [← Real.exp_nat_mul, mul_assoc cDagger, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hr_nn : 0 ≤ Real.exp (-α * h) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-α * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hα, hh])
  have hb_sum : Summable b := (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hterm_sum : Summable (fun k : ℕ ↦
      ‖f (seTransformC (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
        (Approximation.normSinc
          ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖) :=
    hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have htsum_eq : ∑' k : ℕ, b k =
      cDagger * Real.exp (-α * (M : ℝ) * h) * (Real.exp (-α * h) / (1 - Real.exp (-α * h))) := by
    dsimp [b]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt,
      show -α * ((M : ℝ) + 1) * h = (-α * (M : ℝ) * h) + (-α * h) by ring, Real.exp_add]
    ring
  have hfrac : Real.exp (-α * h) / (1 - Real.exp (-α * h)) ≤ (α * h)⁻¹ := by
    have hmul : Real.exp (α * h) * Real.exp (-α * h) = 1 := by
      rw [← Real.exp_add, show α * h + -α * h = 0 by ring, Real.exp_zero]
    have hden_pos : 0 < 1 - Real.exp (-α * h) := sub_pos.mpr hr_lt
    have hexp_ge : α * h ≤ Real.exp (α * h) - 1 := by linarith [Real.add_one_le_exp (α * h)]
    have hid : Real.exp (-α * h) / (1 - Real.exp (-α * h)) = (Real.exp (α * h) - 1)⁻¹ := by
      rw [div_eq_iff hden_pos.ne', eq_inv_mul_iff_mul_eq₀ (by linarith [mul_pos hα hh])]
      nlinarith [hmul]
    rw [hid]
    exact inv_anti₀ (mul_pos hα hh) hexp_ge
  calc ‖∑' k : ℕ, f (seTransformC (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
          (Approximation.normSinc
            ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖
      ≤ ∑' k : ℕ, ‖f (seTransformC (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
          (Approximation.normSinc
            ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hterm_sum
    _ ≤ ∑' k : ℕ, b k := hterm_sum.tsum_le_tsum hdom hb_sum
    _ ≤ cDagger * Real.exp (-α * (M : ℝ) * h) * (α * h)⁻¹ := by
        rw [htsum_eq]
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (cDagger / (α * h)) * Real.exp (-α * (M : ℝ) * h) := by ring

private lemma seSinc_tail_bound_right {f : ℂ → ℂ} {d cDagger α β h : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h)
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β)
    (N : ℕ) (t : ℝ) :
    ‖∑' k : ℕ, f (seTransformC ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
        (Approximation.normSinc
          ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ ≤
      (cDagger / (β * h)) * Real.exp (-β * (N : ℝ) * h) := by
  let b : ℕ → ℝ := fun k ↦ cDagger * Real.exp (-β * ((N : ℝ) + 1) * h) * (Real.exp (-β * h)) ^ k
  have hdom : ∀ k : ℕ,
      ‖f (seTransformC ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
          (Approximation.normSinc
            ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ ≤ b k := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖f (seTransformC ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ))‖ *
        |Approximation.normSinc
          ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h)| ≤
        ‖f (seTransformC ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ))‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (Approximation.abs_normSinc_le_one _)
    rw [seTransformC_ofReal] at h1 ⊢
    refine h1.trans ((norm_seTransform_le_exp_right hd0 hc hα hβ hf_bound _).trans_eq ?_)
    dsimp [b]
    rw [← Real.exp_nat_mul, mul_assoc cDagger, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hr_nn : 0 ≤ Real.exp (-β * h) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-β * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hβ, hh])
  have hb_sum : Summable b := (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hterm_sum : Summable (fun k : ℕ ↦
      ‖f (seTransformC ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
        (Approximation.normSinc
          ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖) :=
    hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have htsum_eq : ∑' k : ℕ, b k =
      cDagger * Real.exp (-β * (N : ℝ) * h) * (Real.exp (-β * h) / (1 - Real.exp (-β * h))) := by
    dsimp [b]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt,
      show -β * ((N : ℝ) + 1) * h = (-β * (N : ℝ) * h) + (-β * h) by ring, Real.exp_add]
    ring
  have hfrac : Real.exp (-β * h) / (1 - Real.exp (-β * h)) ≤ (β * h)⁻¹ := by
    have hmul : Real.exp (β * h) * Real.exp (-β * h) = 1 := by
      rw [← Real.exp_add, show β * h + -β * h = 0 by ring, Real.exp_zero]
    have hden_pos : 0 < 1 - Real.exp (-β * h) := sub_pos.mpr hr_lt
    have hexp_ge : β * h ≤ Real.exp (β * h) - 1 := by linarith [Real.add_one_le_exp (β * h)]
    have hid : Real.exp (-β * h) / (1 - Real.exp (-β * h)) = (Real.exp (β * h) - 1)⁻¹ := by
      rw [div_eq_iff hden_pos.ne', eq_inv_mul_iff_mul_eq₀ (by linarith [mul_pos hβ hh])]
      nlinarith [hmul]
    rw [hid]
    exact inv_anti₀ (mul_pos hβ hh) hexp_ge
  calc ‖∑' k : ℕ, f (seTransformC ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
          (Approximation.normSinc
            ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖
      ≤ ∑' k : ℕ, ‖f (seTransformC ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ)) *
          (Approximation.normSinc
            ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hterm_sum
    _ ≤ ∑' k : ℕ, b k := hterm_sum.tsum_le_tsum hdom hb_sum
    _ ≤ cDagger * Real.exp (-β * (N : ℝ) * h) * (β * h)⁻¹ := by
        rw [htsum_eq]
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (cDagger / (β * h)) * Real.exp (-β * (N : ℝ) * h) := by ring

private lemma seTruncM_eq (α β : ℝ) (n : ℕ) :
    seTruncM α β n = if min α β = α then n else Nat.ceil ((β / α) * (n : ℝ)) :=
  rfl

private lemma seTruncN_eq (α β : ℝ) (n : ℕ) :
    seTruncN α β n = if min α β = α then Nat.ceil ((α / β) * (n : ℝ)) else n :=
  rfl

private lemma min_mul_le_seTruncM {α β : ℝ} (hα : 0 < α) (_hβ : 0 < β) (n : ℕ) :
    min α β * (n : ℝ) ≤ α * (seTruncM α β n : ℝ) := by
  rw [seTruncM_eq]
  split_ifs with h
  · rw [h]
  · have hlt : β < α := lt_of_not_ge fun hle ↦ h (min_eq_left hle)
    rw [min_eq_right hlt.le]
    have hceil : (β / α) * (n : ℝ) ≤ (Nat.ceil ((β / α) * (n : ℝ)) : ℝ) := Nat.le_ceil _
    calc β * (n : ℝ) = α * ((β / α) * (n : ℝ)) := by field_simp [hα.ne']
      _ ≤ α * (Nat.ceil ((β / α) * (n : ℝ)) : ℝ) := mul_le_mul_of_nonneg_left hceil hα.le

private lemma min_mul_le_seTruncN {α β : ℝ} (_hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    min α β * (n : ℝ) ≤ β * (seTruncN α β n : ℝ) := by
  rw [seTruncN_eq]
  split_ifs with h
  · rw [h]
    have hceil : (α / β) * (n : ℝ) ≤ (Nat.ceil ((α / β) * (n : ℝ)) : ℝ) := Nat.le_ceil _
    calc α * (n : ℝ) = β * ((α / β) * (n : ℝ)) := by field_simp [hβ.ne']
      _ ≤ β * (Nat.ceil ((α / β) * (n : ℝ)) : ℝ) := mul_le_mul_of_nonneg_left hceil hβ.le
  · have hlt : β < α := lt_of_not_ge fun hle ↦ h (min_eq_left hle)
    rw [min_eq_right hlt.le]

/-- **SE-Sinc convergence theorem** (`\label{thm:SE-Sinc}`, Okayama et al. 2020, Theorem 2.2):
for $f$ analytic and satisfying `\eqref{eq:f-bound}` on `seDomain d` with $0 < d < \pi$ and
$\alpha, \beta > 0$, setting $\mu = \min\{\alpha, \beta\}$, $M, N$ by `\eqref{eq:def-MN}`, and
$h = \sqrt{\pi d / (\mu n)}$, there exists `C > 0` independent of `n` and `t` such that
`‖f t - seSincApprox f M N h t‖ ≤ C * √n * exp(-√(π d μ n))` for all `n ≥ 1` and `t > 0`. -/
theorem thm_seSinc {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖f (t : ℂ) - seSincApprox f (seTruncM α β n) (seTruncN α β n)
          (seStep d (min α β) n) t‖ ≤
        C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hdisc⟩ := se_discretization_error hd0 hd hc hα hβ hf_diff hf_bound
  set μ : ℝ := min α β
  have hμ_pos : 0 < μ := lt_min hα hβ
  have h1_pos : 0 < seStep d μ 1 := by rw [seStep_def]; positivity
  have hden1_pos : 0 < 1 - Real.exp (-2 * Real.pi * d / seStep d μ 1) := by
    have hlt : Real.exp (-2 * Real.pi * d / seStep d μ 1) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) h1_pos)
    linarith
  let C : ℝ :=
    C₁ / (1 - Real.exp (-2 * Real.pi * d / seStep d μ 1)) +
      (cDagger / α + cDagger / β) * Real.sqrt (μ / (Real.pi * d))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set h : ℝ := seStep d μ n
  have hh_pos : 0 < h := by dsimp [h]; rw [seStep_def]; positivity
  have hpi_d_h : Real.pi * d / h = Real.sqrt (Real.pi * d * μ * (n : ℝ)) := by
    rw [← Real.sqrt_sq (div_nonneg (by positivity) hh_pos.le)]
    congr 1
    dsimp [h]
    rw [seStep_def, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hμn_h : μ * (n : ℝ) * h = Real.sqrt (Real.pi * d * μ * (n : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ μ * (n : ℝ) * h)]
    congr 1
    dsimp [h]
    rw [seStep_def, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hinv_h : h⁻¹ = Real.sqrt (μ / (Real.pi * d)) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (inv_nonneg.mpr hh_pos.le)]
    congr 1
    dsimp [h]
    rw [seStep_def, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hh_le_h1 : h ≤ seStep d μ 1 := by
    dsimp [h]
    rw [seStep_def, seStep_def]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    simp only [Nat.cast_one, mul_one]
    exact le_mul_of_one_le_right hμ_pos.le hn_ge1
  have hden_ge : 1 - Real.exp (-2 * Real.pi * d / seStep d μ 1) ≤
      1 - Real.exp (-2 * Real.pi * d / h) := by
    have hdiv : 2 * Real.pi * d / seStep d μ 1 ≤ 2 * Real.pi * d / h :=
      div_le_div_of_nonneg_left (by positivity) hh_pos hh_le_h1
    have hexp : Real.exp (-2 * Real.pi * d / h) ≤ Real.exp (-2 * Real.pi * d / seStep d μ 1) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring,
        show -2 * Real.pi * d / seStep d μ 1 = -(2 * Real.pi * d / seStep d μ 1) by ring]
      exact neg_le_neg hdiv
    linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn_ge1
  let F : ℂ → ℂ := fun ζ ↦ f (seTransformC ζ)
  let M : ℕ := seTruncM α β n
  let N : ℕ := seTruncN α β n
  have hsplit := seSinc_tail_split hd0 hc hα hβ hh_pos hf_bound M N t
  dsimp only at hsplit
  have herr_tri : ‖f (t : ℂ) - seSincApprox f M N h t‖ ≤
      ‖f (t : ℂ) - Approximation.deSincInf F h (seInv t)‖ +
        ‖∑' k : ℕ, F (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
            (Approximation.normSinc
              ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ +
        ‖∑' k : ℕ, F ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
            (Approximation.normSinc
              ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ := by
    have hid : f (t : ℂ) - seSincApprox f M N h t =
        (f (t : ℂ) - Approximation.deSincInf F h (seInv t)) +
          ((∑' k : ℕ, F (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
              (Approximation.normSinc
                ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)) +
            (∑' k : ℕ, F ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
              (Approximation.normSinc
                ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ))) := by
      rw [← hsplit]; ring
    rw [hid]
    have htri1 := norm_add_le (f (t : ℂ) - Approximation.deSincInf F h (seInv t))
      ((∑' k : ℕ, F (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
          (Approximation.normSinc
            ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)) +
        (∑' k : ℕ, F ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
          (Approximation.normSinc
            ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)))
    have htri2 := norm_add_le
      (∑' k : ℕ, F (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
        (Approximation.normSinc
          ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ))
      (∑' k : ℕ, F ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
        (Approximation.normSinc
          ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ))
    linarith [htri1, htri2]
  have hdisc_bd : ‖f (t : ℂ) - Approximation.deSincInf F h (seInv t)‖ ≤
      (C₁ / (1 - Real.exp (-2 * Real.pi * d / seStep d μ 1))) * Real.sqrt (n : ℝ) *
        Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
    have h1 := hdisc h hh_pos t ht
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hpi_d_h] at h1
    have h2 : C₁ / (1 - Real.exp (-2 * Real.pi * d / h)) ≤
        C₁ / (1 - Real.exp (-2 * Real.pi * d / seStep d μ 1)) :=
      div_le_div_of_nonneg_left hC₁_pos.le hden1_pos hden_ge
    have h3 : (C₁ / (1 - Real.exp (-2 * Real.pi * d / h))) *
          Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) ≤
        (C₁ / (1 - Real.exp (-2 * Real.pi * d / seStep d μ 1))) * Real.sqrt (n : ℝ) *
          Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact h2.trans (le_mul_of_one_le_right (by positivity) hsqrt_ge1)
    exact h1.trans h3
  have hleft_bd :
      ‖∑' k : ℕ, F (((-(M : ℤ) - 1 - (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
          (Approximation.normSinc
            ((seInv t - ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ ≤
        (cDagger / α * Real.sqrt (μ / (Real.pi * d))) * Real.sqrt (n : ℝ) *
          Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
    have h1 := seSinc_tail_bound_left hd0 hc hα hβ hh_pos hf_bound M t
    have hexp_le : Real.exp (-α * (M : ℝ) * h) ≤
        Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
      rw [← hμn_h]
      refine Real.exp_le_exp.mpr ?_
      have hm := min_mul_le_seTruncM hα hβ n
      nlinarith [hm, hh_pos]
    calc _ ≤ (cDagger / (α * h)) * Real.exp (-α * (M : ℝ) * h) := h1
      _ = (cDagger / α * h⁻¹) * Real.exp (-α * (M : ℝ) * h) := by ring
      _ ≤ (cDagger / α * (Real.sqrt (μ / (Real.pi * d)) * Real.sqrt (n : ℝ))) *
            Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
          rw [← hinv_h]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = _ := by ring
  have hright_bd :
      ‖∑' k : ℕ, F ((((N : ℤ) + 1 + (k : ℤ) : ℤ) * h : ℝ) : ℂ) *
          (Approximation.normSinc
            ((seInv t - (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h) / h) : ℂ)‖ ≤
        (cDagger / β * Real.sqrt (μ / (Real.pi * d))) * Real.sqrt (n : ℝ) *
          Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
    have h1 := seSinc_tail_bound_right hd0 hc hα hβ hh_pos hf_bound N t
    have hexp_le : Real.exp (-β * (N : ℝ) * h) ≤
        Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
      rw [← hμn_h]
      refine Real.exp_le_exp.mpr ?_
      have hm := min_mul_le_seTruncN hα hβ n
      nlinarith [hm, hh_pos]
    calc _ ≤ (cDagger / (β * h)) * Real.exp (-β * (N : ℝ) * h) := h1
      _ = (cDagger / β * h⁻¹) * Real.exp (-β * (N : ℝ) * h) := by ring
      _ ≤ (cDagger / β * (Real.sqrt (μ / (Real.pi * d)) * Real.sqrt (n : ℝ))) *
            Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
          rw [← hinv_h]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = _ := by ring
  calc ‖f (t : ℂ) - seSincApprox f M N h t‖
      ≤ _ := herr_tri
    _ ≤ _ := add_le_add (add_le_add hdisc_bd hleft_bd) hright_bd
    _ = C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * μ * (n : ℝ))) := by
        dsimp [C]
        ring

/-- Uniform supremum form of the SE-Sinc convergence theorem (`\label{thm:SE-Sinc}`) over
$t \in (0, \infty)$. -/
theorem thm_seSinc_sSup {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_diff : DifferentiableOn ℂ f (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖f ((t : ℝ) : ℂ) - seSincApprox f (seTruncM α β n) (seTruncN α β n)
            (seStep d (min α β) n) (t : ℝ)‖) ≤
        C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C, hC_pos, hpt⟩ := thm_seSinc hd0 hd hc hα hβ hf_diff hf_bound
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun t ↦ hpt n hn t.1 t.2)

/-- **SE-Sinc convergence theorem with boundary treatment** (`\label{thm:SE-Sinc-boundary}`,
Okayama & Hamada 2019, Theorem 3): if `boundarySub tildeF p q` is analytic and satisfies
`\eqref{eq:f-bound}` on `seDomain d` with $0 < d < \pi$ and $\alpha, \beta > 0$, then there exists
`C > 0` independent of `n` and `t` such that
`‖tildeF t - seSincBoundaryApprox tildeF p q M N h t‖ ≤ C * √n * exp(-√(π d μ n))` for all
`n ≥ 1` and `t > 0`. -/
theorem thm_seSinc_boundary {tildeF : ℂ → ℂ} {p q : ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖boundarySub tildeF p q z‖ ≤
        cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖tildeF (t : ℂ) - seSincBoundaryApprox tildeF p q (seTruncM α β n) (seTruncN α β n)
          (seStep d (min α β) n) t‖ ≤
        C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C, hC_pos, hpt⟩ := thm_seSinc hd0 hd hc hα hβ hf_diff hf_bound
  refine ⟨C, hC_pos, fun n hn t ht ↦ ?_⟩
  have heq : tildeF (t : ℂ) - seSincBoundaryApprox tildeF p q (seTruncM α β n)
      (seTruncN α β n) (seStep d (min α β) n) t =
      boundarySub tildeF p q (t : ℂ) - seSincApprox (boundarySub tildeF p q)
        (seTruncM α β n) (seTruncN α β n) (seStep d (min α β) n) t := by
    rw [seSincBoundaryApprox_eq_add_seSincApprox, boundarySub_def]
    ring
  rw [heq]
  exact hpt n hn t ht

/-- Uniform supremum form of `thm_seSinc_boundary` (`\label{thm:SE-Sinc-boundary}`) over
$t \in (0, \infty)$. -/
theorem thm_seSinc_boundary_sSup {tildeF : ℂ → ℂ} {p q : ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hc : 0 < cDagger) (hα : 0 < α) (hβ : 0 < β)
    (hf_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (seDomain d))
    (hf_bound : ∀ z ∈ seDomain d,
      ‖boundarySub tildeF p q z‖ ≤
        cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖tildeF ((t : ℝ) : ℂ) - seSincBoundaryApprox tildeF p q
            (seTruncM α β n) (seTruncN α β n) (seStep d (min α β) n) (t : ℝ)‖) ≤
        C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C, hC_pos, hpt⟩ := thm_seSinc_boundary hd0 hd hc hα hβ hf_diff hf_bound
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun t ↦ hpt n hn t.1 t.2)

/-- Hölder-boundary specialization combining `\label{lem:hoelder-SE}`
(`boundarySub_bound_of_mem_seDomain`) with `thm_seSinc_boundary` (`\label{thm:SE-Sinc-boundary}`):
for `0 < d < Real.pi`, `0 < H`, `0 < α ≤ 1`, `0 < β ≤ 1`, if `tildeF` is analytic on
`seDomain d` and satisfies the Hölder boundary decay conditions toward `q` at `0` and `p` at `∞`,
then `seSincBoundaryApprox tildeF p q` converges at the rate `O(√n exp(-√(π d min(α, β) n)))`. -/
theorem thm_seSinc_boundary_hoelder {tildeF : ℂ → ℂ} {p q : ℂ} {d H α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hH : 0 < H) (hα0 : 0 < α) (hα : α ≤ 1)
    (hβ0 : 0 < β) (hβ : β ≤ 1)
    (hf_diff : DifferentiableOn ℂ tildeF (seDomain d))
    (hq : ∀ z ∈ seDomain d, ‖tildeF z - q‖ ≤ H * ‖z / (1 + z)‖ ^ α)
    (hp : ∀ z ∈ seDomain d, ‖tildeF z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖tildeF (t : ℂ) - seSincBoundaryApprox tildeF p q (seTruncM α β n) (seTruncN α β n)
          (seStep d (min α β) n) t‖ ≤
        C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  have hsub_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (seDomain d) := by
    have hfun : boundarySub tildeF p q =
        fun z ↦ tildeF z - (q + p * (Complex.exp z - 1)) / Complex.exp z := by
      ext z; rw [boundarySub_def, boundaryInterp_def]
    rw [hfun]
    refine hf_diff.sub ?_
    exact (Differentiable.div
      ((differentiable_const q).add
        ((differentiable_const p).mul (Complex.differentiable_exp.sub (differentiable_const 1))))
      Complex.differentiable_exp Complex.exp_ne_zero).differentiableOn
  have hcos_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_lt1 : Real.cos (d / 2) < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have htilde_gt2 : 2 < tildeCD d := by
    rw [tildeCD_def]
    linarith [one_lt_one_div hcos_pos hcos_lt1]
  have hlog_pos : 0 < Real.log (1 + tildeCD d) := Real.log_pos (by linarith)
  let cDagger : ℝ :=
    H * (((((1 + Real.log (1 + tildeCD d)) / Real.log (1 + tildeCD d)) * tildeCD d) ^ α) /
        Real.cos (d / 2) ^ (1 - α) +
      1 / Real.cos (d / 2) ^ (1 - β))
  have hc_pos : 0 < cDagger := by dsimp [cDagger]; positivity
  have hf_bound : ∀ z ∈ seDomain d,
      ‖boundarySub tildeF p q z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β :=
    fun z hz ↦ boundarySub_bound_of_mem_seDomain hd0 hd hH hα0 hα hβ0 hβ hq hp hz
  exact thm_seSinc_boundary hd0 hd hc_pos hα0 hβ0 hsub_diff hf_bound

/-- Uniform supremum form of `thm_seSinc_boundary_hoelder` over $t \in (0, \infty)$. -/
theorem thm_seSinc_boundary_hoelder_sSup {tildeF : ℂ → ℂ} {p q : ℂ} {d H α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hH : 0 < H) (hα0 : 0 < α) (hα : α ≤ 1)
    (hβ0 : 0 < β) (hβ : β ≤ 1)
    (hf_diff : DifferentiableOn ℂ tildeF (seDomain d))
    (hq : ∀ z ∈ seDomain d, ‖tildeF z - q‖ ≤ H * ‖z / (1 + z)‖ ^ α)
    (hp : ∀ z ∈ seDomain d, ‖tildeF z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖tildeF ((t : ℝ) : ℂ) - seSincBoundaryApprox tildeF p q
            (seTruncM α β n) (seTruncN α β n) (seStep d (min α β) n) (t : ℝ)‖) ≤
        C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C, hC_pos, hpt⟩ := thm_seSinc_boundary_hoelder hd0 hd hH hα0 hα hβ0 hβ hf_diff hq hp
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun t ↦ hpt n hn t.1 t.2)

/-! ### 4. Positive Non-Vacuity Witness -/

/-- Positive non-vacuity witness: $f(z) = (z / (1 + z)) e^{-z}$ is analytic and satisfies
`\eqref{eq:f-bound}` on `seDomain 1` with `α = 1`, `β = 1`, `cDagger = 1`, yielding explicit
exponential convergence of `seSincApprox`. -/
theorem seSincApprox_witness :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖((t : ℂ) / (1 + (t : ℂ))) * Complex.exp (-(t : ℂ)) -
          seSincApprox (fun z : ℂ ↦ (z / (1 + z)) * Complex.exp (-z)) n n
            (seStep 1 1 n) t‖ ≤
        C * Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := by
  let f : ℂ → ℂ := fun z ↦ (z / (1 + z)) * Complex.exp (-z)
  have hd_lt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hf_diff : DifferentiableOn ℂ f (seDomain 1) := by
    intro z hz
    rcases hz with ⟨ζ, hζ, rfl⟩
    rw [mem_stripDomain_iff] at hζ
    have hm : 0 < min 1 (Real.sin 1) :=
      lt_min zero_lt_one (Real.sin_pos_of_pos_of_lt_pi zero_lt_one hd_lt)
    have hne : 1 + seTransformC ζ ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hm (norm_one_add_seTransformC_ge zero_lt_one hd_lt hζ.le))
    have hrat : DifferentiableAt ℂ (fun w : ℂ ↦ w / (1 + w)) (seTransformC ζ) :=
      differentiableAt_id.div ((differentiableAt_const (1 : ℂ)).add differentiableAt_id) hne
    have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) (seTransformC ζ) :=
      Complex.differentiableAt_exp.comp _ differentiableAt_id.neg
    exact (hrat.mul hexp).differentiableWithinAt
  have hf_bound : ∀ z ∈ seDomain 1,
      ‖f z‖ ≤ 1 * ‖z / (1 + z)‖ ^ (1 : ℝ) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) := by
    intro z _
    simp [f]
  obtain ⟨C, hC_pos, hmain⟩ := thm_seSinc zero_lt_one hd_lt zero_lt_one zero_lt_one zero_lt_one
    hf_diff hf_bound
  refine ⟨C, hC_pos, fun n hn t ht ↦ ?_⟩
  have hM : seTruncM 1 1 n = n := by simp [seTruncM_eq]
  have hN : seTruncN 1 1 n = n := by simp [seTruncN_eq]
  have hmin : min (1 : ℝ) 1 = 1 := min_self 1
  simpa [f, hM, hN, hmin, mul_one] using hmain n hn t ht

end Papers.arxiv_2306_15175
