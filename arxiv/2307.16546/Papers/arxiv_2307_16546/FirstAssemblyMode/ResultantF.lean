module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Helpers
import Mathlib.Tactic.FieldSimp

/-!
# First Assembly Mode: Resultant Factor and Rational Joint Parameterizations

This module defines the resultant factor `firstModeF` and rational joint parameterizations
`mode2V3Num`, `mode2V3Den`, `mode2V3`, and `mode2V4` from Section 4.1 of Johannes Siegele and
Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.firstModeF`, `Papers.arxiv_2307_16546.firstModeF_def`,
  `Papers.arxiv_2307_16546.firstModeF_eq_sub_mul`,
  `Papers.arxiv_2307_16546.firstModeF_eq_zero_iff_eq_mode2V3`
* `Papers.arxiv_2307_16546.mode2V3Num`, `Papers.arxiv_2307_16546.mode2V3Den`,
  `Papers.arxiv_2307_16546.mode2V3`, `Papers.arxiv_2307_16546.mode2V4`
-/

public section

namespace Papers.arxiv_2307_16546

/-! ### 2a. Resultant factor and rational parameterizations -/

/-- Resultant factor polynomial in `(v₁, v₃)` governing non-Darboux branches of the first
assembly mode. -/
def firstModeF (b c q₁ q₂ v₁ v₃ : ℝ) : ℝ :=
  8 * b * c * q₁ ^ 2 * v₁ ^ 3 * v₃ + 8 * b * c * q₂ ^ 2 * v₁ ^ 3 * v₃ + b ^ 4 * v₁ ^ 3 -
    b ^ 4 * v₁ ^ 2 * v₃ + 2 * b ^ 2 * c ^ 2 * v₁ ^ 3 - 2 * b ^ 2 * c ^ 2 * v₁ ^ 2 * v₃ +
    4 * b ^ 2 * q₁ ^ 2 * v₁ ^ 3 + 12 * b ^ 2 * q₁ ^ 2 * v₁ ^ 2 * v₃ +
    4 * b ^ 2 * q₂ ^ 2 * v₁ ^ 3 + 12 * b ^ 2 * q₂ ^ 2 * v₁ ^ 2 * v₃ + c ^ 4 * v₁ ^ 3 -
    c ^ 4 * v₁ ^ 2 * v₃ - 4 * c ^ 2 * q₁ ^ 2 * v₁ ^ 3 - 12 * c ^ 2 * q₁ ^ 2 * v₁ ^ 2 * v₃ -
    4 * c ^ 2 * q₂ ^ 2 * v₁ ^ 3 - 12 * c ^ 2 * q₂ ^ 2 * v₁ ^ 2 * v₃ -
    24 * b * c * q₁ ^ 2 * v₁ ^ 2 - 24 * b * c * q₁ ^ 2 * v₁ * v₃ -
    24 * b * c * q₂ ^ 2 * v₁ ^ 2 - 24 * b * c * q₂ ^ 2 * v₁ * v₃ + v₁ * b ^ 4 - b ^ 4 * v₃ +
    2 * v₁ * c ^ 2 * b ^ 2 - 2 * b ^ 2 * c ^ 2 * v₃ - 12 * b ^ 2 * q₁ ^ 2 * v₁ -
    4 * b ^ 2 * q₁ ^ 2 * v₃ - 12 * b ^ 2 * q₂ ^ 2 * v₁ - 4 * b ^ 2 * q₂ ^ 2 * v₃ +
    v₁ * c ^ 4 - c ^ 4 * v₃ + 12 * c ^ 2 * q₁ ^ 2 * v₁ + 4 * c ^ 2 * q₁ ^ 2 * v₃ +
    12 * c ^ 2 * q₂ ^ 2 * v₁ + 4 * c ^ 2 * q₂ ^ 2 * v₃ + 8 * b * c * q₁ ^ 2 + 8 * b * c * q₂ ^ 2

/-- Explicit definition of `firstModeF`. -/
theorem firstModeF_def (b c q₁ q₂ v₁ v₃ : ℝ) :
    firstModeF b c q₁ q₂ v₁ v₃ =
      8 * b * c * q₁ ^ 2 * v₁ ^ 3 * v₃ + 8 * b * c * q₂ ^ 2 * v₁ ^ 3 * v₃ + b ^ 4 * v₁ ^ 3 -
        b ^ 4 * v₁ ^ 2 * v₃ + 2 * b ^ 2 * c ^ 2 * v₁ ^ 3 - 2 * b ^ 2 * c ^ 2 * v₁ ^ 2 * v₃ +
        4 * b ^ 2 * q₁ ^ 2 * v₁ ^ 3 + 12 * b ^ 2 * q₁ ^ 2 * v₁ ^ 2 * v₃ +
        4 * b ^ 2 * q₂ ^ 2 * v₁ ^ 3 + 12 * b ^ 2 * q₂ ^ 2 * v₁ ^ 2 * v₃ + c ^ 4 * v₁ ^ 3 -
        c ^ 4 * v₁ ^ 2 * v₃ - 4 * c ^ 2 * q₁ ^ 2 * v₁ ^ 3 - 12 * c ^ 2 * q₁ ^ 2 * v₁ ^ 2 * v₃ -
        4 * c ^ 2 * q₂ ^ 2 * v₁ ^ 3 - 12 * c ^ 2 * q₂ ^ 2 * v₁ ^ 2 * v₃ -
        24 * b * c * q₁ ^ 2 * v₁ ^ 2 - 24 * b * c * q₁ ^ 2 * v₁ * v₃ -
        24 * b * c * q₂ ^ 2 * v₁ ^ 2 - 24 * b * c * q₂ ^ 2 * v₁ * v₃ + v₁ * b ^ 4 - b ^ 4 * v₃ +
        2 * v₁ * c ^ 2 * b ^ 2 - 2 * b ^ 2 * c ^ 2 * v₃ - 12 * b ^ 2 * q₁ ^ 2 * v₁ -
        4 * b ^ 2 * q₁ ^ 2 * v₃ - 12 * b ^ 2 * q₂ ^ 2 * v₁ - 4 * b ^ 2 * q₂ ^ 2 * v₃ +
        v₁ * c ^ 4 - c ^ 4 * v₃ + 12 * c ^ 2 * q₁ ^ 2 * v₁ + 4 * c ^ 2 * q₁ ^ 2 * v₃ +
        12 * c ^ 2 * q₂ ^ 2 * v₁ + 4 * c ^ 2 * q₂ ^ 2 * v₃ + 8 * b * c * q₁ ^ 2 +
        8 * b * c * q₂ ^ 2 := by
  simp only [firstModeF]

/-- Numerator of the rational expression for `v₃` in the second operation mode. -/
def mode2V3Num (b c q₁ q₂ v₁ : ℝ) : ℝ :=
  v₁ * (v₁ ^ 2 + 1) * (b ^ 2 + c ^ 2) ^ 2 +
    ((b ^ 2 - c ^ 2) * (v₁ ^ 3 - 3 * v₁) - 6 * b * c * v₁ ^ 2 + 2 * b * c) *
      (4 * q₁ ^ 2 + 4 * q₂ ^ 2)

/-- Explicit definition of `mode2V3Num`. -/
theorem mode2V3Num_def (b c q₁ q₂ v₁ : ℝ) :
    mode2V3Num b c q₁ q₂ v₁ =
      v₁ * (v₁ ^ 2 + 1) * (b ^ 2 + c ^ 2) ^ 2 +
        ((b ^ 2 - c ^ 2) * (v₁ ^ 3 - 3 * v₁) - 6 * b * c * v₁ ^ 2 + 2 * b * c) *
          (4 * q₁ ^ 2 + 4 * q₂ ^ 2) := by
  simp only [mode2V3Num]

/-- Denominator of the rational expression for `v₃` in the second operation mode. -/
def mode2V3Den (b c q₁ q₂ v₁ : ℝ) : ℝ :=
  (v₁ ^ 2 + 1) * (b ^ 2 + c ^ 2) ^ 2 -
    ((b ^ 2 - c ^ 2) * (3 * v₁ ^ 2 - 1) + 2 * b * c * v₁ ^ 3 - 6 * b * c * v₁) *
      (4 * q₁ ^ 2 + 4 * q₂ ^ 2)

/-- Explicit definition of `mode2V3Den`. -/
theorem mode2V3Den_def (b c q₁ q₂ v₁ : ℝ) :
    mode2V3Den b c q₁ q₂ v₁ =
      (v₁ ^ 2 + 1) * (b ^ 2 + c ^ 2) ^ 2 -
        ((b ^ 2 - c ^ 2) * (3 * v₁ ^ 2 - 1) + 2 * b * c * v₁ ^ 3 - 6 * b * c * v₁) *
          (4 * q₁ ^ 2 + 4 * q₂ ^ 2) := by
  simp only [mode2V3Den]

/-- Joint parameter `v₃` as a rational function of `v₁` in the second operation mode. -/
noncomputable def mode2V3 (b c q₁ q₂ v₁ : ℝ) : ℝ :=
  mode2V3Num b c q₁ q₂ v₁ / mode2V3Den b c q₁ q₂ v₁

/-- Explicit definition of `mode2V3`. -/
theorem mode2V3_def (b c q₁ q₂ v₁ : ℝ) :
    mode2V3 b c q₁ q₂ v₁ = mode2V3Num b c q₁ q₂ v₁ / mode2V3Den b c q₁ q₂ v₁ := by
  simp only [mode2V3]

/-- Joint parameter `v₄` as a rational function of `v₁` in the second operation mode. -/
noncomputable def mode2V4 (b c v₁ : ℝ) : ℝ :=
  -((b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c)) /
    (2 * (c * v₁ + b) * (b * v₁ - c))

/-- Explicit definition of `mode2V4`. -/
theorem mode2V4_def (b c v₁ : ℝ) :
    mode2V4 b c v₁ =
      -((b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c)) /
        (2 * (c * v₁ + b) * (b * v₁ - c)) := by
  simp only [mode2V4]

/-- Affine-linear decomposition of `firstModeF` in `v₃`. -/
theorem firstModeF_eq_sub_mul (b c q₁ q₂ v₁ v₃ : ℝ) :
    firstModeF b c q₁ q₂ v₁ v₃ =
      mode2V3Num b c q₁ q₂ v₁ - v₃ * mode2V3Den b c q₁ q₂ v₁ := by
  rw [firstModeF_def, mode2V3Num_def, mode2V3Den_def]; ring

/-- When `mode2V3Den b c q₁ q₂ v₁ ≠ 0`, `firstModeF` vanishes precisely at `v₃ = mode2V3`. -/
theorem firstModeF_eq_zero_iff_eq_mode2V3 {b c q₁ q₂ v₁ v₃ : ℝ}
    (hden : mode2V3Den b c q₁ q₂ v₁ ≠ 0) :
    firstModeF b c q₁ q₂ v₁ v₃ = 0 ↔ v₃ = mode2V3 b c q₁ q₂ v₁ := by
  rw [firstModeF_eq_sub_mul, mode2V3_def, sub_eq_zero, eq_div_iff hden, eq_comm]

end Papers.arxiv_2307_16546
