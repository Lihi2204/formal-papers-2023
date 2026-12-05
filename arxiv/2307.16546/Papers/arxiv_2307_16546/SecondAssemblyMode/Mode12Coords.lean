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

public import Papers.arxiv_2307_16546.SecondAssemblyMode.Mode12Factorization
public import Papers.arxiv_2307_16546.SecondAssemblyMode.Mode12Parts

/-!
# Second Assembly Mode: Explicit Coupler Coordinate Formulas for Modes 1 and 2

This module derives the explicit Euclidean coordinate formulas (`SecondModeHelpers.mode12_hcoords`)
for operation modes 1 and 2 (`v₄ = c / b`) in Section 4.2 of Johannes Siegele and Martin Pfurner,
*An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`).
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber SecondModeHelpers

namespace SecondModeHelpers

theorem mode12_hcoords (b c q₁ q₂ z z₃ v₁ : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hb : b ≠ 0) (hv₁ : v₁ ≠ 0)
    (hquad : (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let S := b ^ 2 + c ^ 2
    let u₁ := 2 * (b * q₁ - c * q₂) / S
    let u₂ := 2 * (b * q₂ + c * q₁) / S
    let H := couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
      (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
      (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ (-1 / v₁) t (c / b)
    let A := b * t - c
    let B := b + c * t
    let rx := ((A ^ 2 - B ^ 2) * x 0 - 2 * A * B * x 1) / (S * (t ^ 2 + 1))
    let ry := (2 * A * B * x 0 + (A ^ 2 - B ^ 2) * x 1) / (S * (t ^ 2 + 1))
    (studyActAffine H x) 0 = (u₂ ^ 2 - u₁ ^ 2) * rx - 2 * u₁ * u₂ * ry ∧
      (studyActAffine H x) 1 = -2 * u₁ * u₂ * rx + (u₁ ^ 2 - u₂ ^ 2) * ry ∧
      (studyActAffine H x) 2 = -x 2 + 2 * secondModeS b c z v₁ := by
  rcases special_circle_unit hq hbcq with ⟨_, hS_pos, hu⟩
  have hS_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt hS_pos
  have hsc_ne : (v₁ ^ 2 + 1) / (b * v₁) ≠ 0 := div_ne_zero (by positivity) (mul_ne_zero hb hv₁)
  have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
  have hD_ne : (b ^ 2 + c ^ 2) * (t ^ 2 + 1) ≠ 0 := mul_ne_zero hS_ne ht2
  have hfac := couplerEval_mode12_factorization b c q₁ q₂ z z₃ v₁ t hq hbcq hb hv₁ hquad
  dsimp only at hfac
  rcases mode12_parts b c
    (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2)) (2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2))
    ((v₁ ^ 2 + 1) / (b * v₁)) (secondModeS b c z v₁) t _ hfac with ⟨hp_eq, hd_eq⟩
  have hAB : (b * t - c) ^ 2 + (b + c * t) ^ 2 = (b ^ 2 + c ^ 2) * (t ^ 2 + 1) := by ring
  rcases mode12_rot_coords
    (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2)) (2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2))
    (b * t - c) (b + c * t) (x 0) (x 1) ((b ^ 2 + c ^ 2) * (t ^ 2 + 1)) hu hAB hD_ne with
    ⟨hp_norm, hr0, hr1⟩
  have hp2 : (-((2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2))) * (b * t - c) +
      2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2) * (b + c * t)) ^ 2 +
      (2 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2) * (b * t - c) +
      2 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2) * (b + c * t)) ^ 2 ≠ 0 := by
    rw [hp_norm]; exact hD_ne
  rcases mode12_act_dq _ _ _ _ hsc_ne hp2 x _ hp_eq hd_eq with ⟨h0, h1, h2⟩
  dsimp only
  exact ⟨h0.trans hr0, h1.trans hr1, h2⟩

end SecondModeHelpers

end Papers.arxiv_2307_16546
