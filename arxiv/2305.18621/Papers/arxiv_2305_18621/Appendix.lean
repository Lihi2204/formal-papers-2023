/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Yang, Xiao Zhang, "Geodesics on
   metrics of Eguchi-Hanson type", arXiv:2305.18621 (v1), https://arxiv.org/abs/2305.18621v1, DOI:
   https://doi.org/10.1140/epjc/s10052-023-11762-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_18621/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.EllipticIntegralReduction
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Incomplete Elliptic Integral Formulas and Cubic Reductions (Appendix)

This module bridges the paper's Appendix (`\ref{5}`) conventions for Legendre's incomplete
elliptic integrals of the first, second, and third kinds to `TauCeti.Real.legendreF`,
`TauCeti.Real.legendreE`, and `TauCeti.Real.legendrePi`, and formalizes the four incomplete cubic
elliptic integral reductions of Appendix Propositions 5.1–5.4 (together with the intermediate
single-pole reduction and parameter-domain bounds `k ∈ (0, 1)` and `α ∈ (0, π / 2)`).

## Main declarations

* `Papers.arxiv_2305_18621.legendreF_eq_integral_inv_sqrt`,
  `Papers.arxiv_2305_18621.legendreE_eq_integral_sqrt`,
  `Papers.arxiv_2305_18621.legendrePi_eq_integral_inv_mul_inv_sqrt`: exact match between
  `TauCeti.Real` Legendre integrals and the Appendix integral definitions.
* `Papers.arxiv_2305_18621.ellipticModulus_mem_Ioo` and
  `Papers.arxiv_2305_18621.ellipticAmplitude_mem_Ioo`: open interval bounds `k ∈ (0, 1)` and
  `α ∈ (0, π / 2)` for `x > a > b > c`.
* `Papers.arxiv_2305_18621.prop_5_1_inv_sqrt_cubic`,
  `Papers.arxiv_2305_18621.prop_5_2_self_div_sqrt_cubic`,
  `Papers.arxiv_2305_18621.prop_5_single_pole_inv_sub_mul_sqrt_cubic`,
  `Papers.arxiv_2305_18621.prop_5_3_inv_sq_sub_mul_sqrt_cubic`,
  `Papers.arxiv_2305_18621.prop_5_4_sq_div_linear_mul_sqrt_cubic`: incomplete cubic integral
  reductions matching `main.tex:768-832` with explicit pole-exclusion hypotheses.

## Source correspondence

* Appendix (`\ref{5}`, `main.tex:756-832`) of `arXiv:2305.18621v1`: definitions of `F(α, k²)`,
  `E(α, k²)`, `Π(h, α, k²)`, and the four cubic integral propositions.

## Formalization Notes

* Appendix Proposition 5.3 (`main.tex:799-814`) states only `x > a > b > c` and `a > d`, omitting
  the pole exclusions `d ≠ 0`, `-a < d`, `d ≠ b`, and `d ≠ -b` required for the denominators and
  `Π` parameters.
* Appendix Proposition 5.4 (`main.tex:816-832`) states `a₁ > a₄ ≥ a₅` and prints lower limit
  `\int_a^x` (`main.tex:823`), omitting the pole exclusions `a₅ < a₄`, `a₄ ≠ a₂`, and `a₅ ≠ a₂`.
-/

public section

noncomputable section

open Real Set TauCeti.Real

namespace Papers.arxiv_2305_18621

/-! ### Legendre Integral Conventions and Parameter Bounds -/

/-- The incomplete elliptic integral of the first kind `TauCeti.Real.legendreF α k` equals
`∫ ϱ in (0 : ℝ)..α, 1 / √(1 - k ^ 2 * sin ϱ ^ 2)`. -/
theorem legendreF_eq_integral_inv_sqrt (α k : ℝ) :
    TauCeti.Real.legendreF α k = ∫ ϱ in (0 : ℝ)..α, 1 / √(1 - k ^ 2 * sin ϱ ^ 2) := by
  rw [legendreF_def]
  simp_rw [legendreF_integrand_eq_inv_sqrt, ← one_div]

/-- The incomplete elliptic integral of the second kind `TauCeti.Real.legendreE α k` equals
`∫ ϱ in (0 : ℝ)..α, √(1 - k ^ 2 * sin ϱ ^ 2)`. -/
theorem legendreE_eq_integral_sqrt (α k : ℝ) :
    TauCeti.Real.legendreE α k = ∫ ϱ in (0 : ℝ)..α, √(1 - k ^ 2 * sin ϱ ^ 2) := by
  rw [legendreE_def]
  simp_rw [← sqrt_eq_rpow]

/-- The incomplete elliptic integral of the third kind `TauCeti.Real.legendrePi α k h` (with
characteristic `h`, amplitude `α`, and modulus `k`) equals
`∫ ϱ in (0 : ℝ)..α, 1 / ((1 - h * sin ϱ ^ 2) * √(1 - k ^ 2 * sin ϱ ^ 2))`. -/
theorem legendrePi_eq_integral_inv_mul_inv_sqrt (h α k : ℝ) :
    TauCeti.Real.legendrePi α k h =
      ∫ ϱ in (0 : ℝ)..α, 1 / ((1 - h * sin ϱ ^ 2) * √(1 - k ^ 2 * sin ϱ ^ 2)) := by
  rw [legendrePi_def]
  simp_rw [legendreF_integrand_eq_inv_sqrt, ← mul_inv, ← one_div]

/-- For strictly ordered real roots `c < b < a`, the elliptic modulus `Real.ellipticModulus a b c`
lies strictly in `(0, 1)`. -/
theorem ellipticModulus_mem_Ioo {a b c : ℝ} (hab : b < a) (hbc : c < b) :
    Real.ellipticModulus a b c ∈ Ioo 0 1 := by
  have hpos : 0 < Real.ellipticModulus a b c := Real.ellipticModulus_pos hab hbc
  have hsq : Real.ellipticModulus a b c ^ 2 < 1 := Real.ellipticModulus_sq_lt_one hab hbc
  exact ⟨hpos, by nlinarith⟩

/-- For `b < a < x`, the elliptic amplitude `Real.ellipticAmplitude x a b` lies strictly in
`(0, π / 2)`. -/
theorem ellipticAmplitude_mem_Ioo {x a b : ℝ} (hax : a < x) (hba : b < a) :
    Real.ellipticAmplitude x a b ∈ Ioo 0 (π / 2) := by
  rw [Real.ellipticAmplitude_def]
  have hzb : 0 < x - b := by linarith
  have hnum : 0 < (x - a) / (x - b) := div_pos (sub_pos.mpr hax) hzb
  have hlt1 : (x - a) / (x - b) < 1 := (div_lt_one hzb).mpr (by linarith)
  have hs_pos : 0 < √((x - a) / (x - b)) := sqrt_pos.mpr hnum
  have hs_lt1 : √((x - a) / (x - b)) < 1 := (sqrt_lt' zero_lt_one).mpr (by norm_num; exact hlt1)
  exact ⟨arcsin_pos.mpr hs_pos, arcsin_lt_pi_div_two.mpr hs_lt1⟩

/-! ### Incomplete Cubic Elliptic Integral Reductions -/

/-- First incomplete cubic elliptic integral reduction: for `x > a > b > c` and
`k ^ 2 = (b - c) / (a - c)`, `∫ z in a..x, 1 / √((z - a) * (z - b) * (z - c))` equals
`(2 / √(a - c)) * TauCeti.Real.legendreF (arcsin √((x - a) / (x - b))) k`. -/
theorem prop_5_1_inv_sqrt_cubic {a b c k x : ℝ} (hax : a < x) (hba : b < a) (hcb : c < b)
    (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, 1 / √((z - a) * (z - b) * (z - c)) =
      (2 / √(a - c)) * TauCeti.Real.legendreF (arcsin √((x - a) / (x - b))) k := by
  simpa only [ellipticAmplitude_def] using intervalIntegral_inv_sqrt_cubic hax hba hcb hk

/-- Second incomplete cubic elliptic integral reduction: for `x > a > b > c` and
`k ^ 2 = (b - c) / (a - c)`, `∫ z in a..x, z / √((z - a) * (z - b) * (z - c))` equals
`2 * √((x - a) * (x - c)) / √(x - b) - 2 * √(a - c) * legendreE α k +
(2 * a / √(a - c)) * legendreF α k`, where `α = arcsin √((x - a) / (x - b))`. -/
theorem prop_5_2_self_div_sqrt_cubic {a b c k x : ℝ} (hax : a < x) (hba : b < a) (hcb : c < b)
    (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, z / √((z - a) * (z - b) * (z - c)) =
      2 * √((x - a) * (x - c)) / √(x - b) -
        2 * √(a - c) * TauCeti.Real.legendreE (arcsin √((x - a) / (x - b))) k +
        (2 * a / √(a - c)) * TauCeti.Real.legendreF (arcsin √((x - a) / (x - b))) k := by
  simpa only [ellipticAmplitude_def] using intervalIntegral_self_div_sqrt_cubic hax hba hcb hk

/-- Single-pole incomplete cubic elliptic integral reduction: for `x > a > b > c`, `p < a`,
`p ≠ b`, and `k ^ 2 = (b - c) / (a - c)`,
`∫ z in a..x, 1 / ((z - p) * √((z - a) * (z - b) * (z - c)))` reduces to `legendreF` and
`legendrePi` with amplitude `α = arcsin √((x - a) / (x - b))` and characteristic
`(b - p) / (a - p)`. -/
theorem prop_5_single_pole_inv_sub_mul_sqrt_cubic {a b c p k x : ℝ} (hax : a < x) (hba : b < a)
    (hcb : c < b) (hpa : p < a) (hpb : p ≠ b) (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, 1 / ((z - p) * √((z - a) * (z - b) * (z - c))) =
      (2 / ((b - p) * √(a - c))) * TauCeti.Real.legendreF (arcsin √((x - a) / (x - b))) k -
        (2 * (a - b) / ((a - p) * (b - p) * √(a - c))) *
          TauCeti.Real.legendrePi (arcsin √((x - a) / (x - b))) k ((b - p) / (a - p)) := by
  simpa only [ellipticAmplitude_def] using
    intervalIntegral_inv_sub_mul_sqrt_cubic hax hba hcb hpa hpb hk

/-- Repaired quadratic-denominator incomplete cubic elliptic integral reduction: for
`x > a > b > c` and `d ≠ 0`, `-a < d < a`, `d ≠ b`, `d ≠ -b`, with `k ^ 2 = (b - c) / (a - c)`,
`∫ z in a..x, 1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c)))` equals
`2 * legendreF α k / ((b ^ 2 - d ^ 2) * √(a - c)) -
(a - b) * legendrePi α k ((b - d) / (a - d)) / (d * (b - d) * (a - d) * √(a - c)) +
(a - b) * legendrePi α k ((b + d) / (a + d)) / (d * (b + d) * (a + d) * √(a - c))`
where `α = arcsin √((x - a) / (x - b))`. -/
theorem prop_5_3_inv_sq_sub_mul_sqrt_cubic {a b c d k x : ℝ} (hax : a < x) (hba : b < a)
    (hcb : c < b) (hd : d ≠ 0) (hna : -a < d) (hda : d < a) (hdb : d ≠ b) (hdnb : d ≠ -b)
    (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, 1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c))) =
      2 * TauCeti.Real.legendreF (arcsin √((x - a) / (x - b))) k /
          ((b ^ 2 - d ^ 2) * √(a - c)) -
        (a - b) * TauCeti.Real.legendrePi (arcsin √((x - a) / (x - b))) k ((b - d) / (a - d)) /
          (d * (b - d) * (a - d) * √(a - c)) +
        (a - b) * TauCeti.Real.legendrePi (arcsin √((x - a) / (x - b))) k ((b + d) / (a + d)) /
          (d * (b + d) * (a + d) * √(a - c)) := by
  simpa only [ellipticAmplitude_def] using
    intervalIntegral_inv_sq_sub_mul_sqrt_cubic hax hba hcb hd hna hda hdb hdnb hk

/-- Repaired quadratic-numerator and bilinear-denominator incomplete cubic elliptic integral
reduction: for `x > a₁ > a₂ > a₃` and `a₁ > a₄ > a₅`, `a₄ ≠ a₂`, `a₅ ≠ a₂`, with
`k ^ 2 = (a₂ - a₃) / (a₁ - a₃)`,
`∫ z in a₁..x, z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃)))` equals
`2 * a₂ ^ 2 / ((a₂ - a₄) * (a₂ - a₅) * √(a₁ - a₃)) * legendreF α k -
2 * a₄ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₄) * (a₂ - a₄) * √(a₁ - a₃)) * legendrePi α k h₁ +
2 * a₅ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₅) * (a₂ - a₅) * √(a₁ - a₃)) * legendrePi α k h₂`
where `α = arcsin √((x - a₁) / (x - a₂))`, `h₁ = (a₂ - a₄) / (a₁ - a₄)`, and
`h₂ = (a₂ - a₅) / (a₁ - a₅)`. -/
theorem prop_5_4_sq_div_linear_mul_sqrt_cubic {a₁ a₂ a₃ a₄ a₅ k x : ℝ}
    (hax : a₁ < x) (ha₂₁ : a₂ < a₁) (ha₃₂ : a₃ < a₂) (ha₄₁ : a₄ < a₁) (ha₅₄ : a₅ < a₄)
    (ha₄₂ : a₄ ≠ a₂) (ha₅₂ : a₅ ≠ a₂) (hk : k ^ 2 = (a₂ - a₃) / (a₁ - a₃)) :
    ∫ z in a₁..x, z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃))) =
      2 * a₂ ^ 2 / ((a₂ - a₄) * (a₂ - a₅) * √(a₁ - a₃)) *
          TauCeti.Real.legendreF (arcsin √((x - a₁) / (x - a₂))) k -
        2 * a₄ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₄) * (a₂ - a₄) * √(a₁ - a₃)) *
          TauCeti.Real.legendrePi (arcsin √((x - a₁) / (x - a₂))) k ((a₂ - a₄) / (a₁ - a₄)) +
        2 * a₅ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₅) * (a₂ - a₅) * √(a₁ - a₃)) *
          TauCeti.Real.legendrePi (arcsin √((x - a₁) / (x - a₂))) k ((a₂ - a₅) / (a₁ - a₅)) := by
  simpa only [ellipticAmplitude_def] using
    intervalIntegral_sq_div_linear_mul_sqrt_cubic hax ha₂₁ ha₃₂ ha₄₁ ha₅₄ ha₄₂ ha₅₂ hk

end Papers.arxiv_2305_18621
