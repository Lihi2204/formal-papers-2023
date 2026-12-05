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

public import Papers.arxiv_2307_16546.SecondAssemblyMode.SpecialElimination

/-!
# Second Assembly Mode: Coupler Action and Algebraic Helpers for Modes 1 and 2

This module provides internal dual-quaternion evaluation and Euclidean coordinate helpers
(`SecondModeHelpers`) used in Section 4.2 of Johannes Siegele and Martin Pfurner, *An
Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`).
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber

namespace SecondModeHelpers

theorem mode12_parts (b c u₁ u₂ sc s₀ t : ℝ) (H : ℍ[ℝ[ε]])
    (hH : H = dqMk 0 (-sc * u₂) (sc * u₁) 0 0 0 0 0 * dqMk 1 0 0 0 0 0 0 s₀ *
      dqMk b 0 0 c 0 0 0 0 * dqMk t 0 0 1 0 0 0 0) :
    let p₁ := -u₂ * (b * t - c) + u₁ * (b + c * t)
    let p₂ := u₁ * (b * t - c) + u₂ * (b + c * t)
    (Quaternion.dualNumberEquiv H).fst = ⟨0, sc * p₁, sc * p₂, 0⟩ ∧
      (Quaternion.dualNumberEquiv H).snd = ⟨0, sc * s₀ * p₂, -sc * s₀ * p₁, 0⟩ := by
  dsimp only
  subst hH
  set A := b * t - c
  set B := b + c * t
  refine ⟨?_, ?_⟩
  · simp only [equiv_fst_mul, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp only [A, B, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
  · simp only [equiv_fst_mul, equiv_snd_mul, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp only [A, B, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imK_add] <;> ring

theorem mode12_act_dq (p₁ p₂ sc s₀ : ℝ) (hsc : sc ≠ 0) (hp2 : p₁ ^ 2 + p₂ ^ 2 ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (H : ℍ[ℝ[ε]])
    (hp : (Quaternion.dualNumberEquiv H).fst = ⟨0, sc * p₁, sc * p₂, 0⟩)
    (hd : (Quaternion.dualNumberEquiv H).snd = ⟨0, sc * s₀ * p₂, -sc * s₀ * p₁, 0⟩) :
    (studyActAffine H x) 0 =
        ((p₁ ^ 2 - p₂ ^ 2) * x 0 + 2 * p₁ * p₂ * x 1) / (p₁ ^ 2 + p₂ ^ 2) ∧
      (studyActAffine H x) 1 =
        (2 * p₁ * p₂ * x 0 + (p₂ ^ 2 - p₁ ^ 2) * x 1) / (p₁ ^ 2 + p₂ ^ 2) ∧
      (studyActAffine H x) 2 = -x 2 + 2 * s₀ := by
  have hnorm : normSq (Quaternion.dualNumberEquiv H).fst = sc ^ 2 * (p₁ ^ 2 + p₂ ^ 2) := by
    rw [hp, normSq_def']; simp only; ring
  rw [studyActAffine_def, hnorm, hp, hd]
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rotateVec_def, vecPart_def,
      ofVec_def, mkVec_def, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.imI_sub, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hsc, hp2]; ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rotateVec_def, vecPart_def,
      ofVec_def, mkVec_def, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.imJ_sub, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsc, hp2]; ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rotateVec_def, vecPart_def,
      ofVec_def, mkVec_def, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.imK_sub, Fin.isValue, Matrix.cons_val]
    field_simp [hsc, hp2]; ring

theorem mode12_rot_coords (u₁ u₂ A B x₀ x₁ D : ℝ) (hu : u₁ ^ 2 + u₂ ^ 2 = 1)
    (hAB : A ^ 2 + B ^ 2 = D) (hD : D ≠ 0) :
    let p₁ := -u₂ * A + u₁ * B
    let p₂ := u₁ * A + u₂ * B
    let rx := ((A ^ 2 - B ^ 2) * x₀ - 2 * A * B * x₁) / D
    let ry := (2 * A * B * x₀ + (A ^ 2 - B ^ 2) * x₁) / D
    p₁ ^ 2 + p₂ ^ 2 = D ∧
      ((p₁ ^ 2 - p₂ ^ 2) * x₀ + 2 * p₁ * p₂ * x₁) / (p₁ ^ 2 + p₂ ^ 2) =
        (u₂ ^ 2 - u₁ ^ 2) * rx - 2 * u₁ * u₂ * ry ∧
      (2 * p₁ * p₂ * x₀ + (p₂ ^ 2 - p₁ ^ 2) * x₁) / (p₁ ^ 2 + p₂ ^ 2) =
        -2 * u₁ * u₂ * rx + (u₁ ^ 2 - u₂ ^ 2) * ry := by
  dsimp only
  have hp_norm : (-u₂ * A + u₁ * B) ^ 2 + (u₁ * A + u₂ * B) ^ 2 = D := by
    linear_combination (A ^ 2 + B ^ 2) * hu + hAB
  refine ⟨hp_norm, ?_, ?_⟩
  · rw [hp_norm]; field_simp [hD]; ring
  · rw [hp_norm]; field_simp [hD]; ring

theorem mode12_circle_norm (u₁ u₂ A B x₀ x₁ D : ℝ) (hu : u₁ ^ 2 + u₂ ^ 2 = 1)
    (hAB : A ^ 2 + B ^ 2 = D) (hD : D ≠ 0) :
    let rx := ((A ^ 2 - B ^ 2) * x₀ - 2 * A * B * x₁) / D
    let ry := (2 * A * B * x₀ + (A ^ 2 - B ^ 2) * x₁) / D
    ((u₂ ^ 2 - u₁ ^ 2) * rx - 2 * u₁ * u₂ * ry) ^ 2 +
      (-2 * u₁ * u₂ * rx + (u₁ ^ 2 - u₂ ^ 2) * ry) ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
  dsimp only
  have hrefl : ∀ rx ry : ℝ,
      ((u₂ ^ 2 - u₁ ^ 2) * rx - 2 * u₁ * u₂ * ry) ^ 2 +
        (-2 * u₁ * u₂ * rx + (u₁ ^ 2 - u₂ ^ 2) * ry) ^ 2 =
        (u₁ ^ 2 + u₂ ^ 2) ^ 2 * (rx ^ 2 + ry ^ 2) := fun _ _ => by ring
  rw [hrefl, hu, one_pow, one_mul]
  field_simp [hD]
  linear_combination (x₀ ^ 2 + x₁ ^ 2) * (A ^ 2 + B ^ 2 + D) * hAB

end SecondModeHelpers

end Papers.arxiv_2307_16546
