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

public import Papers.arxiv_2307_16546.SecondAssemblyMode.Mode12Coords

/-!
# Second Assembly Mode: Circular Coupler Trajectories in Operation Modes 1 and 2

This module formalizes the horizontal circular point trajectories for operation modes 1 and 2
(`v₄ = c / b`) in Section 4.2 of Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical
Darboux Mechanism* (`arXiv:2307.16546v1`).

## Main declarations

* `Papers.arxiv_2307_16546.couplerEval_mode12_circular_trajectory`
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber SecondModeHelpers

/-- In operation modes 1 and 2 (`v₄ = c / b`), the coupler motion moves every point
`x : EuclideanSpace ℝ (Fin 3)` in a horizontal circle centered on the third coordinate axis:
its third coordinate is the constant `-x 2 + 2 * secondModeS b c z v₁`, its horizontal squared
distance to the third coordinate axis equals `x 0 ^ 2 + x 1 ^ 2` for all `t : ℝ`, and every
point on the third coordinate axis is stationary in `t`. -/
theorem couplerEval_mode12_circular_trajectory (b c q₁ q₂ z z₃ v₁ : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hb : b ≠ 0)
    (hv₁ : v₁ ≠ 0)
    (hquad : (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0) :
    (∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      let y := studyActAffine
        (couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) t (c / b)) x
      y 2 = -x 2 + 2 * secondModeS b c z v₁ ∧
        y 0 ^ 2 + y 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2) ∧
    (∀ (z₀ t : ℝ),
      studyActAffine
        (couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) t (c / b)) !₂[0, 0, z₀] =
        !₂[0, 0, -z₀ + 2 * secondModeS b c z v₁]) := by
  constructor
  · intro x t
    rcases special_circle_unit hq hbcq with ⟨_, hS_pos, hu⟩
    rcases mode12_hcoords b c q₁ q₂ z z₃ v₁ hq hbcq hb hv₁ hquad x t with ⟨hy0, hy1, hy2⟩
    dsimp only at hu hy0 hy1 hy2 ⊢
    refine ⟨hy2, ?_⟩
    rw [hy0, hy1]
    have hD : (b ^ 2 + c ^ 2) * (t ^ 2 + 1) ≠ 0 := mul_ne_zero (ne_of_gt hS_pos) (by positivity)
    exact mode12_circle_norm _ _ (b * t - c) (b + c * t) (x 0) (x 1) _ hu (by ring) hD
  · intro z₀ t
    rcases mode12_hcoords b c q₁ q₂ z z₃ v₁ hq hbcq hb hv₁ hquad !₂[0, 0, z₀] t with
      ⟨hy0, hy1, hy2⟩
    dsimp only at hy0 hy1 hy2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      mul_zero, sub_zero, add_zero, zero_div] at hy0 hy1 hy2
    refine PiLp.ext fun i => ?_
    match i with
    | ⟨0, _⟩ => exact hy0
    | ⟨1, _⟩ => exact hy1
    | ⟨2, _⟩ => exact hy2

end Papers.arxiv_2307_16546
