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

public import Papers.arxiv_2306_15175.DEStripBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Single-Exponential Strip and Boundary-Treatment Bounds

This module establishes the complex strip and boundary-treatment estimates for the
Single-Exponential (SE) transformation used in the error analysis of Okayama, Hara, and Goto
(`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`) under standard Lean axioms:

* Single-Exponential strip kernel bounds (`norm_inv_one_add_exp_le`,
  `norm_inv_one_add_exp_neg_le`, `\label{lem:Lemma421}`, Okayama et al. 2013, Lemma 4.21),
  and their transformed forms on `seDomain d` (`norm_exp_neg_le_of_mem_seDomain`,
  `norm_one_sub_exp_neg_le_of_mem_seDomain`, `\label{lem:rewrite-Lemma421}`).
* SE boundary-weight bounds (`norm_one_add_log_div_log_mul_inv_one_add_exp_neg_le`,
  `\label{lem:Machida}`, Okayama & Machida 2017, Lemma 7, and
  `norm_one_sub_exp_neg_le_of_mem_seDomain_machida`, `\label{lem:rewrite-Machida}`).
* SE Hölder decay bound (`boundarySub_bound_of_mem_seDomain`, `\label{lem:hoelder-SE}`).
-/

public section

open Complex Real Set

namespace Papers.arxiv_2306_15175

/-! ### 1. Single-Exponential Strip Kernel Bounds (`\label{lem:Lemma421}`) -/

/-- First strip-kernel bound for the Single-Exponential transformation
(`\label{lem:Lemma421}`, Okayama et al. 2013, Lemma 4.21). -/
theorem norm_inv_one_add_exp_le {x y : ℝ} (hy : |y| < Real.pi) :
    ‖(1 + Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ ≤
      1 / ((1 + Real.exp x) * Real.cos (y / 2)) := by
  have hy2 : |y / 2| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hcos : 0 < Real.cos (y / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [abs_lt.mp hy2], by linarith [abs_lt.mp hy2]⟩
  have hdenom : 0 < (1 + Real.exp x) * Real.cos (y / 2) := by positivity
  rw [Complex.exp_add, ← Complex.ofReal_exp, norm_inv, one_div]
  refine inv_anti₀ hdenom ?_
  have hsq : ((1 + Real.exp x) * Real.cos (y / 2)) ^ 2 ≤
      ‖(1 : ℂ) + (Real.exp x : ℂ) * Complex.exp ((y : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sq_one_add_real_mul_exp_mul_I]
    have hcos_sin : Real.cos (y / 2) ^ 2 = 1 - Real.sin (y / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (y / 2)]
    have h4A : 4 * Real.exp x ≤ (1 + Real.exp x) ^ 2 := by
      nlinarith only [sq_nonneg (1 - Real.exp x)]
    nlinarith only [hcos_sin, h4A, sq_nonneg (Real.sin (y / 2))]
  nlinarith only [hsq, hdenom,
    norm_nonneg ((1 : ℂ) + (Real.exp x : ℂ) * Complex.exp ((y : ℂ) * Complex.I))]

/-- Second strip-kernel bound for the Single-Exponential transformation
(`\label{lem:Lemma421}`, Okayama et al. 2013, Lemma 4.21). -/
theorem norm_inv_one_add_exp_neg_le {x y : ℝ} (hy : |y| < Real.pi) :
    ‖(1 + Complex.exp (-((x : ℂ) + (y : ℂ) * Complex.I)))⁻¹‖ ≤
      1 / ((1 + Real.exp (-x)) * Real.cos (y / 2)) := by
  have h := norm_inv_one_add_exp_le (x := -x) (y := -y) (by simpa [abs_neg] using hy)
  have harg : ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
      -((x : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
  have hcos : Real.cos (-y / 2) = Real.cos (y / 2) := by
    rw [show -y / 2 = -(y / 2) by ring, Real.cos_neg]
  rwa [harg, hcos] at h

private theorem one_add_exp_ne_zero {x y : ℝ} (hy : |y| < Real.pi) :
    (1 : ℂ) + Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hexp_eq : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) = -1 :=
    eq_neg_of_add_eq_zero_right hzero
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I] at hexp_eq
  have him := congrArg Complex.im hexp_eq
  simp only [mul_im, ofReal_re, ofReal_im, add_im, cos_ofReal_im, sin_ofReal_re,
    sin_ofReal_im, I_re, I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add, neg_im, one_im,
    neg_zero] at him
  have hsin0 : Real.sin y = 0 := (mul_eq_zero.mp him).resolve_left (Real.exp_pos x).ne'
  have hy0 : y = 0 := by
    rcases lt_trichotomy y 0 with hn | rfl | hp
    · exact False.elim ((Real.sin_neg_of_neg_of_neg_pi_lt hn
        (by linarith [abs_lt.mp hy])).ne hsin0)
    · rfl
    · exact False.elim ((Real.sin_pos_of_pos_of_lt_pi hp
        (by linarith [abs_lt.mp hy])).ne' hsin0)
  have hre := congrArg Complex.re hexp_eq
  rw [hy0] at hre
  simp only [Complex.ofReal_zero, Complex.cos_zero, Complex.sin_zero, zero_mul, add_zero,
    mul_one, ofReal_re, neg_re, one_re] at hre
  linarith [Real.exp_pos x]

private theorem seTransformC_ne_zero {d : ℝ} (hd : d < Real.pi) {ζ : ℂ}
    (hζ : ζ ∈ stripDomain d) : seTransformC ζ ≠ 0 := by
  rw [mem_stripDomain_iff] at hζ
  have hw_ne : (1 : ℂ) + Complex.exp ζ ≠ 0 := by
    rw [← Complex.re_add_im ζ]; exact one_add_exp_ne_zero (hζ.trans hd)
  intro h0
  have hexp := Complex.exp_log hw_ne
  change Complex.exp (seTransformC ζ) = _ at hexp
  rw [h0, Complex.exp_zero] at hexp
  exact Complex.exp_ne_zero _ (by linear_combination -hexp)

private theorem cos_half_pos_and_le {d y : ℝ} (hd0 : 0 < d) (hd : d < Real.pi) (hy : |y| ≤ d) :
    0 < Real.cos (d / 2) ∧ Real.cos (d / 2) ≤ Real.cos (y / 2) := by
  have hcos_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨hcos_pos, ?_⟩
  rw [← Real.cos_abs (y / 2)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

/-- Uniform bound on `|exp(-z)|` for `z ∈ seDomain d` (`\label{lem:rewrite-Lemma421}`). -/
theorem norm_exp_neg_le_of_mem_seDomain {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi)
    {z : ℂ} (hz : z ∈ seDomain d) :
    ‖Complex.exp (-z)‖ ≤ 1 / Real.cos (d / 2) := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  rw [mem_stripDomain_iff] at hζ
  have hζ_eq : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have hy : |ζ.im| < Real.pi := hζ.trans hd
  have hw_ne : (1 : ℂ) + Complex.exp ζ ≠ 0 := by rw [hζ_eq]; exact one_add_exp_ne_zero hy
  rw [Complex.exp_neg, seTransformC_def, Complex.exp_log hw_ne, hζ_eq]
  obtain ⟨hcos_pos, hcos_le⟩ := cos_half_pos_and_le hd0 hd hζ.le
  have hexp_pos : 0 < Real.exp ζ.re := Real.exp_pos _
  exact (norm_inv_one_add_exp_le hy).trans (one_div_le_one_div_of_le hcos_pos
    (by nlinarith only [hcos_pos, hcos_le, hexp_pos]))

/-- Uniform bound on `|1 - exp(-z)|` for `z ∈ seDomain d` (`\label{lem:rewrite-Lemma421}`). -/
theorem norm_one_sub_exp_neg_le_of_mem_seDomain {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi)
    {z : ℂ} (hz : z ∈ seDomain d) :
    ‖1 - Complex.exp (-z)‖ ≤ 1 / Real.cos (d / 2) := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  rw [mem_stripDomain_iff] at hζ
  have hζ_eq : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have hy : |ζ.im| < Real.pi := hζ.trans hd
  have hw_ne : (1 : ℂ) + Complex.exp ζ ≠ 0 := by rw [hζ_eq]; exact one_add_exp_ne_zero hy
  rw [Complex.exp_neg, seTransformC_def, Complex.exp_log hw_ne,
    one_sub_inv_one_add_exp _ hw_ne, hζ_eq]
  obtain ⟨hcos_pos, hcos_le⟩ := cos_half_pos_and_le hd0 hd hζ.le
  have hexp_pos : 0 < Real.exp (-ζ.re) := Real.exp_pos _
  exact (norm_inv_one_add_exp_neg_le hy).trans (one_div_le_one_div_of_le hcos_pos
    (by nlinarith only [hcos_pos, hcos_le, hexp_pos]))

/-! ### 2. Boundary-Treatment Bounds on `seDomain` (`\label{lem:Machida}`,
`\label{lem:hoelder-SE}`) -/

/-- Boundary-weight estimate on `stripDomain d` for the SE transformation
(`\label{lem:Machida}`, Okayama & Machida 2017, Lemma 7). -/
theorem norm_one_add_log_div_log_mul_inv_one_add_exp_neg_le {d : ℝ} (hd0 : 0 < d)
    (hd : d < Real.pi) {ζ : ℂ} (hζ : ζ ∈ stripDomain d) :
    ‖((1 + Complex.log (1 + Complex.exp ζ)) / Complex.log (1 + Complex.exp ζ)) *
        (1 / (1 + Complex.exp (-ζ)))‖ ≤
      ((1 + Real.log (1 + tildeCD d)) / Real.log (1 + tildeCD d)) * tildeCD d := by
  let z := seTransformC ζ
  have hz_mem : z ∈ seDomain d := ⟨ζ, hζ, rfl⟩
  have hz_ne : z ≠ 0 := seTransformC_ne_zero hd hζ
  rw [mem_stripDomain_iff] at hζ
  have hw_ne : (1 : ℂ) + Complex.exp ζ ≠ 0 := by
    rw [← Complex.re_add_im ζ]; exact one_add_exp_ne_zero (hζ.trans hd)
  have hid : ((1 + Complex.log (1 + Complex.exp ζ)) / Complex.log (1 + Complex.exp ζ)) *
      (1 / (1 + Complex.exp (-ζ))) = ((1 + z) / z) * (1 - Complex.exp (-z)) := by
    have hexp : Complex.exp (-z) = (1 + Complex.exp ζ)⁻¹ := by
      rw [Complex.exp_neg]; exact congrArg Inv.inv (Complex.exp_log hw_ne)
    rw [hexp, one_sub_inv_one_add_exp _ hw_ne]; dsimp [z]; rw [seTransformC_def]; ring
  obtain ⟨hcos_pos, _⟩ := cos_half_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)
  have hcos_lt1 : Real.cos (d / 2) < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  let γ := -Real.log (Real.cos (d / 2))
  have hγ_pos : 0 < γ := neg_pos.mpr (Real.log_neg hcos_pos hcos_lt1)
  have hexp_γ : Real.exp γ = 1 / Real.cos (d / 2) := by
    dsimp [γ]; rw [Real.exp_neg, Real.exp_log hcos_pos, one_div]
  have htilde : 1 + Real.exp γ = tildeCD d := by rw [hexp_γ, tildeCD_def]
  let R := Real.log (1 + tildeCD d)
  have htilde_gt2 : 2 < tildeCD d := by
    rw [tildeCD_def]; linarith [one_lt_one_div hcos_pos hcos_lt1]
  have hR_pos : 0 < R := Real.log_pos (by linarith)
  have hrhs_eq : ((1 + Real.log (1 + tildeCD d)) / Real.log (1 + tildeCD d)) * tildeCD d =
      tildeCD d / R + tildeCD d := by
    change ((1 + R) / R) * tildeCD d = tildeCD d / R + tildeCD d; field_simp [hR_pos.ne']
  rw [hid, hrhs_eq]
  have h1mexp := norm_one_sub_exp_neg_le_of_mem_seDomain hd0 hd hz_mem
  rw [← hexp_γ] at h1mexp
  by_cases hzR : ‖z‖ ≤ R
  · have hsplit : ((1 + z) / z) * (1 - Complex.exp (-z)) =
        (1 - Complex.exp (-z)) / z + (1 - Complex.exp (-z)) := by field_simp [hz_ne]
    have hre : -γ ≤ z.re := by
      have h1 := norm_exp_neg_le_of_mem_seDomain hd0 hd hz_mem
      rw [Complex.norm_exp, neg_re, ← hexp_γ, Real.exp_le_exp] at h1; linarith
    have hdiv := norm_one_sub_exp_neg_div_le hγ_pos hz_ne hre
    rw [htilde, show 2 + Real.exp γ = 1 + tildeCD d by linarith] at hdiv
    rw [hsplit]
    calc ‖(1 - Complex.exp (-z)) / z + (1 - Complex.exp (-z))‖
        ≤ ‖(1 - Complex.exp (-z)) / z‖ + ‖1 - Complex.exp (-z)‖ := norm_add_le _ _
      _ ≤ tildeCD d / R + Real.exp γ := add_le_add hdiv h1mexp
      _ ≤ tildeCD d / R + tildeCD d := by linarith
  · push Not at hzR
    rw [norm_mul, norm_div]
    have h1 : ‖1 + z‖ / ‖z‖ ≤ 1 / R + 1 := by
      have htri : ‖1 + z‖ ≤ 1 + ‖z‖ := by simpa using norm_add_le (1 : ℂ) z
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      calc ‖1 + z‖ / ‖z‖ ≤ (1 + ‖z‖) / ‖z‖ := div_le_div_of_nonneg_right htri hz_pos.le
        _ = 1 / ‖z‖ + 1 := by field_simp [hz_pos.ne']
        _ ≤ 1 / R + 1 := by linarith [one_div_le_one_div_of_le hR_pos hzR.le]
    calc (‖1 + z‖ / ‖z‖) * ‖1 - Complex.exp (-z)‖
        ≤ (1 / R + 1) * Real.exp γ := mul_le_mul h1 h1mexp (norm_nonneg _) (by positivity)
      _ ≤ (1 / R + 1) * tildeCD d := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = tildeCD d / R + tildeCD d := by ring

private theorem one_add_seTransformC_ne_zero {d : ℝ} (hd : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ stripDomain d) :
    1 + seTransformC ζ ≠ 0 := by
  rw [mem_stripDomain_iff] at hζ
  intro h0
  have hz : seTransformC ζ = -1 := by linear_combination h0
  have hζ_eq : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have hw_ne : (1 : ℂ) + Complex.exp ζ ≠ 0 := by
    rw [hζ_eq]; exact one_add_exp_ne_zero (hζ.trans hd)
  have hexp : (1 : ℂ) + Complex.exp ζ = ((Real.exp (-1) : ℝ) : ℂ) := by
    have h := Complex.exp_log hw_ne
    change Complex.exp (seTransformC ζ) = _ at h
    rw [hz, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at h
    exact h.symm
  have him := congrArg Complex.im hexp
  have hw_im : (1 + Complex.exp ζ).im = Real.exp ζ.re * Real.sin ζ.im := by
    conv_lhs => rw [hζ_eq]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp only [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, cos_ofReal_im,
      sin_ofReal_re, sin_ofReal_im, I_re, I_im, mul_one, mul_zero, zero_mul, add_zero]
  rw [hw_im, Complex.ofReal_im] at him
  rcases lt_trichotomy ζ.im 0 with hneg | hzero | hpos
  · have hsin : Real.sin ζ.im < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [abs_lt.mp hζ])
    nlinarith only [him, hsin, Real.exp_pos ζ.re]
  · have hre := congrArg Complex.re hexp
    rw [hζ_eq, hzero] at hre
    simp only [ofReal_zero, zero_mul, add_zero, add_re, one_re, exp_ofReal_re, ofReal_re] at hre
    have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith [Real.exp_pos ζ.re]
  · have hsin : 0 < Real.sin ζ.im :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.mp hζ])
    nlinarith only [him, hsin, Real.exp_pos ζ.re]

/-- Rewritten boundary-weight bound on `seDomain d` (`\label{lem:rewrite-Machida}`). -/
theorem norm_one_sub_exp_neg_le_of_mem_seDomain_machida {d : ℝ} (hd0 : 0 < d)
    (hd : d < Real.pi) {z : ℂ} (hz : z ∈ seDomain d) :
    ‖1 - Complex.exp (-z)‖ ≤
      ((1 + Real.log (1 + tildeCD d)) / Real.log (1 + tildeCD d)) * tildeCD d *
        ‖z / (1 + z)‖ := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  have hz_ne : seTransformC ζ ≠ 0 := seTransformC_ne_zero hd hζ
  have h1z_ne : 1 + seTransformC ζ ≠ 0 := one_add_seTransformC_ne_zero hd hζ
  have h := norm_one_add_log_div_log_mul_inv_one_add_exp_neg_le hd0 hd hζ
  rw [mem_stripDomain_iff] at hζ
  have hw_ne : (1 : ℂ) + Complex.exp ζ ≠ 0 := by
    rw [← Complex.re_add_im ζ]; exact one_add_exp_ne_zero (hζ.trans hd)
  have hid : 1 - Complex.exp (-seTransformC ζ) =
      (((1 + Complex.log (1 + Complex.exp ζ)) / Complex.log (1 + Complex.exp ζ)) *
        (1 / (1 + Complex.exp (-ζ)))) * (seTransformC ζ / (1 + seTransformC ζ)) := by
    have hexp : Complex.exp (-seTransformC ζ) = (1 + Complex.exp ζ)⁻¹ := by
      rw [Complex.exp_neg]; exact congrArg Inv.inv (Complex.exp_log hw_ne)
    rw [hexp, one_sub_inv_one_add_exp _ hw_ne]
    rw [seTransformC_def] at hz_ne h1z_ne ⊢; field_simp [hz_ne, h1z_ne]
  rw [hid, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- Hölder decay of the boundary-subtracted function on `seDomain d` (`\label{lem:hoelder-SE}`). -/
theorem boundarySub_bound_of_mem_seDomain {d H α β : ℝ} (hd0 : 0 < d) (hd : d < Real.pi)
    (hH : 0 < H) (hα0 : 0 < α) (hα : α ≤ 1) (hβ0 : 0 < β) (hβ : β ≤ 1)
    {f : ℂ → ℂ} {p q : ℂ}
    (hq : ∀ z ∈ seDomain d, ‖f z - q‖ ≤ H * ‖z / (1 + z)‖ ^ α)
    (hp : ∀ z ∈ seDomain d, ‖f z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ β)
    {z : ℂ} (hz : z ∈ seDomain d) :
    ‖boundarySub f p q z‖ ≤
      H * (((((1 + Real.log (1 + tildeCD d)) / Real.log (1 + tildeCD d)) * tildeCD d) ^ α) /
            Real.cos (d / 2) ^ (1 - α) +
          1 / Real.cos (d / 2) ^ (1 - β)) *
        ‖z / (1 + z)‖ ^ α * ‖Complex.exp (-z)‖ ^ β := by
  have _ := hβ0
  obtain ⟨hcos_pos, _⟩ := cos_half_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)
  have hcos_lt1 : Real.cos (d / 2) < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hc : 2 < tildeCD d := by rw [tildeCD_def]; linarith [one_lt_one_div hcos_pos hcos_lt1]
  have hM_pos : 0 < ((1 + Real.log (1 + tildeCD d)) / Real.log (1 + tildeCD d)) * tildeCD d := by
    have hlog : 0 < Real.log (1 + tildeCD d) := Real.log_pos (by linarith)
    positivity
  refine (boundarySub_bound_general hH hα0 hα hβ hcos_pos hM_pos
    (norm_nonneg _) (hq z hz) (hp z hz)
    (norm_one_sub_exp_neg_le_of_mem_seDomain hd0 hd hz)
    (norm_exp_neg_le_of_mem_seDomain hd0 hd hz)
    (norm_one_sub_exp_neg_le_of_mem_seDomain_machida hd0 hd hz)).trans_eq ?_
  ring

end Papers.arxiv_2306_15175
