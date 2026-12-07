/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.Asymptotics1DConvective
public import Papers.arxiv_2305_12038.Asymptotics1DDiffusive
public import Papers.arxiv_2305_12038.Galerkin1D
public import Papers.arxiv_2305_12038.MultiDimStabilized

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Appendix D: Composite Algebraic Fit and Exponential Series of $\hat{\omega}$

This module completes the formalization of Appendix D of Esmaily and Jia
(`arXiv:2305.12038v4`), building on `Papers.arxiv_2305_12038.Asymptotics1DConvective`
(–) and `Papers.arxiv_2305_12038.Asymptotics1DDiffusive`
(–): the composite algebraic fit (–), its
identification with the 1D stabilization parameter `tauMD`, and the exponential power series.

## Main declarations

* Composite algebraic fit and exponential series (`C7`–`C10`): `asympOmegaHatFitC7`,
  `asympOmegaHatFitC7_def`, `asympOmegaHatFitC7_asymptotic_nhdsWithin_zero`,
  `asympOmegaHatFitC7_asymptotic_atTop`, `asympOmegaHatQuadC8`, `asympOmegaHatQuadC8_def`,
  `asympOmegaHatQuadC9`, `asympOmegaHatQuadC9_def`, `asymp_three_mul_beta_a_div_alpha_h`,
  `asympOmegaHatQuadC8_eq_asympOmegaHatQuadC9`, `asympOmegaHatFitC7_linear_term_eq_tauMD`,
  `asympOmegaHat_series_eq_omegaHat`, `asympOmegaHat_witness`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`, Appendix D):
  * –: `asympOmegaHatFitC7`, `asympOmegaHatQuadC8`, `asympOmegaHatQuadC9`,
    `asymp_three_mul_beta_a_div_alpha_h`, `asympOmegaHatQuadC8_eq_asympOmegaHatQuadC9`,
    `asympOmegaHatFitC7_linear_term_eq_tauMD`, `asympOmegaHat_series_eq_omegaHat`.

## Formalization Notes

* Equation `C7` (`main.tex` line 1310) uses
  $2\alpha\sqrt{1 + 9\alpha^{-2}}$ in the denominator, assuming $\alpha > 0$ so that
  $\alpha\sqrt{1 + 9\alpha^{-2}} = \sqrt{\alpha^2 + 9} \to 3$ as $\alpha \to 0^+$ (`𝓝[>] 0`); along
  $\alpha \to 0^-$ the denominator changes sign.
-/

public section

noncomputable section

open Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Composite Algebraic Fit and Exponential Series (`C7`–`C10`) -/

section AppendixDFit

/-- Composite algebraic approximation of $\hat{\omega}$ (`C7`):
$$\hat{\omega}_{\rm fit}(\omega, \alpha, \beta) =
\left(1 + \frac{3i\beta}{2\alpha\sqrt{1 + 9\alpha^{-2}}} +
\frac{3(i\beta)^2}{2\alpha^2(1 + 15\alpha^{-2})}\right)\omega.$$ -/
def asympOmegaHatFitC7 (ω α β : ℝ) : ℂ :=
  (1 + 3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) +
    3 * (Complex.I * (β : ℂ)) ^ 2 /
      (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ))) * (ω : ℂ)

/-- Definitional unfolding of `asympOmegaHatFitC7`. -/
theorem asympOmegaHatFitC7_def (ω α β : ℝ) :
    asympOmegaHatFitC7 ω α β =
      (1 + 3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) +
        3 * (Complex.I * (β : ℂ)) ^ 2 /
          (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ))) * (ω : ℂ) := by rfl

/-- Diffusive limit `α → 0⁺` (`𝓝[>] 0`) of `asympOmegaHatFitC7` matching
`(1 + i β / 2 - β² / 10) ω + O(α²)` (`C7`). -/
theorem asympOmegaHatFitC7_asymptotic_nhdsWithin_zero (ω β : ℝ) :
    (fun α : ℝ ↦ asympOmegaHatFitC7 ω α β -
      (1 + Complex.I * (β : ℂ) / 2 - ((β ^ 2 / 10 : ℝ) : ℂ)) * (ω : ℂ)) =O[𝓝[>] (0 : ℝ)]
      (fun α : ℝ ↦ α ^ 2) := by
  refine IsBigO.of_bound ((|β| / 36 + β ^ 2 / 150) * |ω|) ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_pos : 0 < α := hα
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have h_sqrt_eq : α * Real.sqrt (1 + 9 * α⁻¹ ^ 2) = Real.sqrt (α ^ 2 + 9) := by
    nth_rw 1 [← Real.sqrt_sq hα_pos.le]; rw [← Real.sqrt_mul (sq_nonneg α)]
    congr 1; field_simp [hα_ne]
  have h_den1_ge : 3 ≤ Real.sqrt (α ^ 2 + 9) := by
    calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (α ^ 2 + 9) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])
  have h_den1_pos : 0 < Real.sqrt (α ^ 2 + 9) := lt_of_lt_of_le (by norm_num) h_den1_ge
  have h_den2_eq : α ^ 2 * (1 + 15 * α⁻¹ ^ 2) = α ^ 2 + 15 := by field_simp [hα_ne]
  have h_t1 : ‖3 * Complex.I * (β : ℂ) /
      (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) -
      Complex.I * (β : ℂ) / 2‖ ≤ (|β| / 36) * α ^ 2 := by
    rw [show 2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ) =
        2 * ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ) by rw [mul_assoc, ← Complex.ofReal_mul, h_sqrt_eq]]
    have hne1 : ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_den1_pos.ne'
    have hne2 : (3 + ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hsq_c : ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ) ^ 2 = (α : ℂ) ^ 2 + 9 := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + 9)
    have hid : 3 * Complex.I * (β : ℂ) / (2 * ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ)) -
        Complex.I * (β : ℂ) / 2 = (Complex.I * (β : ℂ) / 2) * (-((α : ℂ) ^ 2) /
          (((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ) * (3 + ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ)))) := by
      field_simp [hne1, hne2]
      calc (β : ℂ) * (3 - ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ)) *
            (3 + ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ))
          = (β : ℂ) * (9 - ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ) ^ 2) := by ring
        _ = (β : ℂ) * (9 - ((α : ℂ) ^ 2 + 9)) := by rw [hsq_c]
        _ = -((β : ℂ) * (α : ℂ) ^ 2) := by ring
    rw [hid, show (3 + ((Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ)) =
        ((3 + Real.sqrt (α ^ 2 + 9) : ℝ) : ℂ) by push_cast; rfl]
    simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real, Complex.norm_I,
      Complex.norm_ofNat, Real.norm_eq_abs, one_mul, sq_abs, abs_of_pos h_den1_pos,
      abs_of_pos (show 0 < 3 + Real.sqrt (α ^ 2 + 9) by linarith)]
    have hden_ge : 18 ≤ Real.sqrt (α ^ 2 + 9) * (3 + Real.sqrt (α ^ 2 + 9)) := by nlinarith
    calc (|β| / 2) * (α ^ 2 / (Real.sqrt (α ^ 2 + 9) * (3 + Real.sqrt (α ^ 2 + 9))))
        ≤ (|β| / 2) * (α ^ 2 / 18) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg α) (by norm_num) hden_ge)
            (by positivity)
      _ = (|β| / 36) * α ^ 2 := by ring
  have h_t2 : ‖3 * (Complex.I * (β : ℂ)) ^ 2 /
      (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ)) - (-((β ^ 2 / 10 : ℝ) : ℂ))‖ ≤
      (β ^ 2 / 150) * α ^ 2 := by
    rw [show 2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ) = 2 * ((α ^ 2 + 15 : ℝ) : ℂ) by
      rw [mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, h_den2_eq]]
    have hne : ((α ^ 2 + 15 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hid : 3 * (Complex.I * (β : ℂ)) ^ 2 / (2 * ((α ^ 2 + 15 : ℝ) : ℂ)) -
        (-((β ^ 2 / 10 : ℝ) : ℂ)) = (((β ^ 2 * α ^ 2) / (10 * (α ^ 2 + 15)) : ℝ) : ℂ) := by
      push_cast at hne ⊢; rw [mul_pow, Complex.I_sq]; field_simp [hne]; ring
    rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hden_ge : 150 ≤ 10 * (α ^ 2 + 15) := by nlinarith [sq_nonneg α]
    calc (β ^ 2 * α ^ 2) / (10 * (α ^ 2 + 15)) ≤ (β ^ 2 * α ^ 2) / 150 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = (β ^ 2 / 150) * α ^ 2 := by ring
  rw [asympOmegaHatFitC7_def, Real.norm_of_nonneg (sq_nonneg α)]
  have hfac : (1 + 3 * Complex.I * (β : ℂ) /
        (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) +
        3 * (Complex.I * (β : ℂ)) ^ 2 /
          (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ))) * (ω : ℂ) -
        (1 + Complex.I * (β : ℂ) / 2 - ((β ^ 2 / 10 : ℝ) : ℂ)) * (ω : ℂ) =
      ((3 * Complex.I * (β : ℂ) /
          (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) - Complex.I * (β : ℂ) / 2) +
        (3 * (Complex.I * (β : ℂ)) ^ 2 /
          (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ)) - (-((β ^ 2 / 10 : ℝ) : ℂ)))) *
        (ω : ℂ) := by ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have htri := norm_add_le
    (3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) -
      Complex.I * (β : ℂ) / 2)
    (3 * (Complex.I * (β : ℂ)) ^ 2 / (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ)) -
      (-((β ^ 2 / 10 : ℝ) : ℂ)))
  nlinarith [abs_nonneg ω]

/-- Convective limit `α → +∞` of `asympOmegaHatFitC7` matching
`(1 + 3 i β / (2 α) - 3 β² / (2 α²)) ω + O(α⁻³)` (`C7`). -/
theorem asympOmegaHatFitC7_asymptotic_atTop (ω β : ℝ) :
    (fun α : ℝ ↦ asympOmegaHatFitC7 ω α β -
      (1 + 3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ) -
        ((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ)) * (ω : ℂ)) =O[Filter.atTop]
      (fun α : ℝ ↦ α ^ (-3 : ℤ)) := by
  refine IsBigO.of_bound ((27 * |β| / 4 + 45 * β ^ 2 / 2) * |ω|) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_ne
  set s : ℝ := Real.sqrt (1 + 9 * α⁻¹ ^ 2)
  have hs_ge : 1 ≤ s :=
    (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)) : 1 ≤ s)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
  have hs_sq_c : (s : ℂ) ^ 2 = 1 + 9 * (α : ℂ)⁻¹ ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 1 + 9 * α⁻¹ ^ 2)
  have ht1 : ‖3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * (s : ℂ)) -
      3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ)‖ ≤ (27 * |β| / 4) * α ^ (-3 : ℤ) := by
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hs1_c : 1 + (s : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hdiff : (1 - (s : ℂ)) * (1 + (s : ℂ)) = -9 * (α : ℂ)⁻¹ ^ 2 := by
      rw [show (1 - (s : ℂ)) * (1 + (s : ℂ)) = 1 - (s : ℂ) ^ 2 by ring, hs_sq_c]; ring
    have hid : 3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * (s : ℂ)) -
        3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ) =
        (3 * Complex.I * (β : ℂ) / (2 * (α : ℂ))) *
          (((-(9 * α⁻¹ ^ 2) / (s * (1 + s))) : ℝ) : ℂ) := by
      push_cast; field_simp [hα_c, hs_c, hs1_c]
      calc (β : ℂ) * (α : ℂ) ^ 2 * (1 - (s : ℂ)) * (1 + (s : ℂ))
          = (β : ℂ) * (α : ℂ) ^ 2 * (-9 * (α : ℂ)⁻¹ ^ 2) := by
              rw [mul_assoc ((β : ℂ) * (α : ℂ) ^ 2), hdiff]
        _ = -((β : ℂ) * 9) := by field_simp [hα_c]
    rw [hid]
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Real.norm_eq_abs, mul_one, abs_of_pos hα_pos, abs_of_pos hs_pos,
      abs_of_pos (show 0 < 1 + s by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 9),
      abs_of_nonneg (sq_nonneg α⁻¹)]
    have hden_ge : 2 ≤ s * (1 + s) := by nlinarith
    have hz3 : α ^ (-3 : ℤ) = (α ^ 3)⁻¹ := by rw [zpow_neg]; norm_cast
    calc (3 * |β| / (2 * α)) * ((9 * α⁻¹ ^ 2) / (s * (1 + s)))
        ≤ (3 * |β| / (2 * α)) * ((9 * α⁻¹ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge)
            (by positivity)
      _ = (27 * |β| / 4) * α ^ (-3 : ℤ) := by rw [hz3]; field_simp [hα_ne]; ring
  have ht2 : ‖3 * (Complex.I * (β : ℂ)) ^ 2 / (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ)) -
      (-((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ))‖ ≤ (45 * β ^ 2 / 2) * α ^ (-3 : ℤ) := by
    have hden_ne2 : (α : ℂ) ^ 2 + 15 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hden_ne1 : 1 + 15 * (α : ℂ)⁻¹ ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hden_eq : 2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ) = 2 * ((α : ℂ) ^ 2 + 15) := by
      push_cast; field_simp [hα_c]
    have hid : 3 * (Complex.I * (β : ℂ)) ^ 2 / (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ)) -
        (-((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ)) =
        (((45 * β ^ 2 * α⁻¹ ^ 4) / (2 * (1 + 15 * α⁻¹ ^ 2)) : ℝ) : ℂ) := by
      rw [hden_eq]; push_cast; rw [mul_pow, Complex.I_sq]
      field_simp [hα_c, hden_ne2, hden_ne1]; ring
    rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hden_ge : 2 ≤ 2 * (1 + 15 * α⁻¹ ^ 2) := by linarith [show 0 ≤ 15 * α⁻¹ ^ 2 by positivity]
    have hinv4 : α⁻¹ ^ 4 ≤ α ^ (-3 : ℤ) := by
      rw [show α⁻¹ ^ 4 = α ^ (-4 : ℤ) by rw [zpow_neg]; norm_cast; rw [inv_pow]]
      exact zpow_le_zpow_right₀ hα (by norm_num)
    calc (45 * β ^ 2 * α⁻¹ ^ 4) / (2 * (1 + 15 * α⁻¹ ^ 2))
        ≤ (45 * β ^ 2 * α⁻¹ ^ 4) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ ≤ (45 * β ^ 2 * α ^ (-3 : ℤ)) / 2 := by gcongr
      _ = (45 * β ^ 2 / 2) * α ^ (-3 : ℤ) := by ring
  rw [asympOmegaHatFitC7_def, Real.norm_of_nonneg (by positivity)]
  have hfac : (1 + 3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * (s : ℂ)) +
        3 * (Complex.I * (β : ℂ)) ^ 2 /
          (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ))) * (ω : ℂ) -
        (1 + 3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ) -
          ((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ)) * (ω : ℂ) =
      ((3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * (s : ℂ)) -
          3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ)) +
        (3 * (Complex.I * (β : ℂ)) ^ 2 /
          (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ)) -
          (-((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ)))) * (ω : ℂ) := by ring
  rw [show Real.sqrt (1 + 9 * α⁻¹ ^ 2) = s from rfl, hfac, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have htri := norm_add_le
    (3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * (s : ℂ)) - 3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ))
    (3 * (Complex.I * (β : ℂ)) ^ 2 / (2 * (α : ℂ) ^ 2 * ((1 + 15 * α⁻¹ ^ 2 : ℝ) : ℂ)) -
      (-((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ)))
  nlinarith [abs_nonneg ω]

/-- Quadratic `τ`-form of $\hat{\omega}$ (`C8`) in terms of $(\alpha, \beta, a, h, \tau)$. -/
def asympOmegaHatQuadC8 (ω α β a h τ : ℝ) : ℂ :=
  (1 + 3 * Complex.I * ((β * a * τ / (α * h) : ℝ) : ℂ) +
    (1 / 2 : ℂ) * (3 * Complex.I * ((β * a * τ / (α * h) : ℝ) : ℂ)) ^ 2) * (ω : ℂ)

/-- Definitional unfolding of `asympOmegaHatQuadC8`. -/
theorem asympOmegaHatQuadC8_def (ω α β a h τ : ℝ) :
    asympOmegaHatQuadC8 ω α β a h τ =
      (1 + 3 * Complex.I * ((β * a * τ / (α * h) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (3 * Complex.I * ((β * a * τ / (α * h) : ℝ) : ℂ)) ^ 2) * (ω : ℂ) := by rfl

/-- Quadratic truncation of $\omega \exp(i\omega\tau)$ (`C9`). -/
def asympOmegaHatQuadC9 (ω τ : ℝ) : ℂ :=
  (1 + Complex.I * ((ω * τ : ℝ) : ℂ) +
    (1 / 2 : ℂ) * (Complex.I * ((ω * τ : ℝ) : ℂ)) ^ 2) * (ω : ℂ)

/-- Definitional unfolding of `asympOmegaHatQuadC9`. -/
theorem asympOmegaHatQuadC9_def (ω τ : ℝ) :
    asympOmegaHatQuadC9 ω τ =
      (1 + Complex.I * ((ω * τ : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (Complex.I * ((ω * τ : ℝ) : ℂ)) ^ 2) * (ω : ℂ) := by rfl

/-- Exact dimensionless identity `(3 β a) / (α h) = ω` connecting `elemWomersley` and
`elemPeclet` (line 1319). -/
theorem asymp_three_mul_beta_a_div_alpha_h {a ω h κ : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) (hκ : κ ≠ 0) :
    (3 * elemWomersley (ω : ℂ) (h : ℂ) (κ : ℂ) * (a : ℂ)) /
      (elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ) * (h : ℂ)) = (ω : ℂ) := by
  rw [elemWomersley_def, elemPeclet_def]
  field_simp [Complex.ofReal_ne_zero.mpr ha, Complex.ofReal_ne_zero.mpr hh,
    Complex.ofReal_ne_zero.mpr hκ]; ring

/-- Exact equivalence of `asympOmegaHatQuadC8` (`C8`) and `asympOmegaHatQuadC9` (`C9`) when
`α = a h / (2 κ)` and `β = ω h² / (6 κ)`. -/
theorem asympOmegaHatQuadC8_eq_asympOmegaHatQuadC9 {a ω h κ : ℝ}
    (ha : a ≠ 0) (hh : h ≠ 0) (hκ : κ ≠ 0) (τ : ℝ) :
    asympOmegaHatQuadC8 ω (a * h / (2 * κ)) (ω * h ^ 2 / (6 * κ)) a h τ =
      asympOmegaHatQuadC9 ω τ := by
  rw [asympOmegaHatQuadC8_def, asympOmegaHatQuadC9_def]
  have h3 : 3 * ((ω * h ^ 2 / (6 * κ)) * a * τ / ((a * h / (2 * κ)) * h)) = ω * τ := by
    field_simp [ha, hh, hκ]; ring
  rw [show 3 * Complex.I * (((ω * h ^ 2 / (6 * κ)) * a * τ / ((a * h / (2 * κ)) * h) : ℝ) : ℂ) =
      Complex.I * ((ω * τ : ℝ) : ℂ) by rw [← h3]; push_cast; ring]

/-- Exact 1D identification of the linear `i ω τ` term in `asympOmegaHatFitC7` (`C7`) with `tauMD`
when `a > 0`, `h > 0`, and `κ > 0` (line 1313). -/
theorem asympOmegaHatFitC7_linear_term_eq_tauMD {a ω h κ : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hκ : 0 < κ) :
    let α : ℝ := a * h / (2 * κ)
    let β : ℝ := ω * h ^ 2 / (6 * κ)
    let τ : ℝ := tauMD (EuclideanSpace.single 0 a) κ
      (metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h)))
    3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) =
      Complex.I * ((ω * τ : ℝ) : ℂ) := by
  intro α β τ
  have hτ : τ = (Real.sqrt ((2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2))⁻¹ := by
    dsimp [τ]; rw [tauMD_oneD]; simp
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have h_mul_sqrt : 2 * α * Real.sqrt (1 + 9 * α⁻¹ ^ 2) =
      (h ^ 2 / (2 * κ)) * Real.sqrt ((2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2) := by
    have h_inner : (2 * α) ^ 2 * (1 + 9 * α⁻¹ ^ 2) =
        (h ^ 2 / (2 * κ)) ^ 2 * ((2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2) := by
      dsimp [α]; field_simp [ha.ne', hh.ne', hκ.ne']; ring
    rw [← Real.sqrt_sq (show 0 ≤ 2 * α by positivity), ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_sq (show 0 ≤ h ^ 2 / (2 * κ) by positivity), ← Real.sqrt_mul (sq_nonneg _),
      h_inner]
  have h_real_eq : 3 * β / (2 * α * Real.sqrt (1 + 9 * α⁻¹ ^ 2)) = ω * τ := by
    rw [hτ, h_mul_sqrt]
    have hsq_pos : 0 < Real.sqrt ((2 * a / h) ^ 2 + (12 * κ / h ^ 2) ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by positivity)) (sq_nonneg _))
    dsimp [β]; field_simp [hh.ne', hκ.ne', hsq_pos.ne']; ring
  have h_c : (3 * (β : ℂ) / (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ))) =
      ((ω * τ : ℝ) : ℂ) := by rw [← h_real_eq]; push_cast; rfl
  rw [show 3 * Complex.I * (β : ℂ) / (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ)) =
    Complex.I * (3 * (β : ℂ) / (2 * (α : ℂ) * ((Real.sqrt (1 + 9 * α⁻¹ ^ 2) : ℝ) : ℂ))) by ring,
    h_c]

/-- Exponential series representation $\hat{\omega} = \left(\sum_{n=0}^\infty \frac{1}{n!}
(i\omega\tau)^n\right)\omega$ (`C10`). -/
theorem asympOmegaHat_series_eq_omegaHat (ω τ : ℝ) :
    (∑' n : ℕ, (1 / (n.factorial : ℂ)) * (Complex.I * (ω : ℂ) * (τ : ℂ)) ^ n) * (ω : ℂ) =
      omegaHat ω τ := by
  have hexp : Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ)) =
      ∑' n : ℕ, (1 / (n.factorial : ℂ)) * (Complex.I * (ω : ℂ) * (τ : ℂ)) ^ n := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun n ↦ by push_cast; ring
  rw [omegaHat_def, hexp, mul_comm]

/-- Concrete non-vacuity witness exercising the Appendix D Peclet-Womersley ratio identity,
`C8` = `C9` composite fit equivalence, `C7` linear term agreement with `tauMD`, and `C10`
exponential series at `a = 2`, `ω = 1`, `h = 1`, `κ = 1` (`α = 1 > 0`, `β = 1/6 ≠ 0`). -/
theorem asympOmegaHat_witness :
    let J := Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℝ) / 1)
    let G := metricTensor J
    let τ := tauMD (EuclideanSpace.single 0 2) 1 G
    (3 * elemWomersley (1 : ℂ) (1 : ℂ) (1 : ℂ) * (2 : ℂ)) /
        (elemPeclet (2 : ℂ) (1 : ℂ) (1 : ℂ) * (1 : ℂ)) = (1 : ℂ) ∧
      asympOmegaHatQuadC8 1 1 (1 / 6) 2 1 τ = asympOmegaHatQuadC9 1 τ ∧
      3 * Complex.I * ((1 * 1 ^ 2 / (6 * 1) : ℝ) : ℂ) /
          (2 * ((2 * 1 / (2 * 1) : ℝ) : ℂ) *
            ((Real.sqrt (1 + 9 * (2 * 1 / (2 * 1) : ℝ)⁻¹ ^ 2) : ℝ) : ℂ)) =
        Complex.I * ((1 * τ : ℝ) : ℂ) ∧
      (∑' n : ℕ, (1 / (n.factorial : ℂ)) * (Complex.I * (1 : ℂ) * (τ : ℂ)) ^ n) * (1 : ℂ) =
        omegaHat 1 τ := by
  intro J G τ
  refine ⟨asymp_three_mul_beta_a_div_alpha_h (by norm_num) one_ne_zero one_ne_zero, ?_,
    asympOmegaHatFitC7_linear_term_eq_tauMD (ω := 1) (by norm_num) zero_lt_one zero_lt_one,
    asympOmegaHat_series_eq_omegaHat 1 τ⟩
  simpa [show (2 * 1 / (2 * 1) : ℝ) = 1 by norm_num,
    show (1 * 1 ^ 2 / (6 * 1) : ℝ) = 1 / 6 by norm_num] using
    asympOmegaHatQuadC8_eq_asympOmegaHatQuadC9 (a := 2) (ω := 1) (h := 1) (κ := 1)
      (by norm_num) one_ne_zero one_ne_zero τ

end AppendixDFit

end Papers.arxiv_2305_12038

end
