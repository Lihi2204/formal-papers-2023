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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2CJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Mode 2 Closure Realization Theorems

This module formalizes the Mode 2 closure realization theorems (`firstMode_secondSolution_generic`,
`firstMode_secondSolution_special`) from Section 4.1 of Johannes Siegele and Martin Pfurner, *An
Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.firstMode_secondSolution_generic`
* `Papers.arxiv_2307_16546.firstMode_secondSolution_special`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion FirstModeHelpers

private lemma clear_frac_coupU {v₁ n₃ d₃ n₄ d₄ A B C E : ℝ} (h3 : d₃ ≠ 0) (h4 : d₄ ≠ 0) :
    d₃ * d₄ * (((v₁ - n₃ / d₃) * A + B * (n₃ / d₃)) * (n₄ / d₄) -
        ((v₁ - n₃ / d₃) * C - B) - E * (n₃ / d₃)) =
      ((d₃ * v₁ - n₃) * A + B * n₃) * n₄ - ((d₃ * v₁ - n₃) * C - d₃ * B) * d₄ - E * n₃ * d₄ := by
  calc d₃ * d₄ * (((v₁ - n₃ / d₃) * A + B * (n₃ / d₃)) * (n₄ / d₄) -
          ((v₁ - n₃ / d₃) * C - B) - E * (n₃ / d₃))
      = ((d₃ * v₁ - d₃ * (n₃ / d₃)) * A + B * (d₃ * (n₃ / d₃))) * (d₄ * (n₄ / d₄)) -
          ((d₃ * v₁ - d₃ * (n₃ / d₃)) * C - d₃ * B) * d₄ - E * (d₃ * (n₃ / d₃)) * d₄ := by ring
    _ = ((d₃ * v₁ - n₃) * A + B * n₃) * n₄ - ((d₃ * v₁ - n₃) * C - d₃ * B) * d₄ -
          E * n₃ * d₄ := by rw [mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h4]

private lemma clear_frac_coupV {v₁ n₃ d₃ n₄ d₄ A B C E : ℝ} (h3 : d₃ ≠ 0) (h4 : d₄ ≠ 0) :
    d₃ * d₄ * (((v₁ - n₃ / d₃) * C - B) * (n₄ / d₄) +
        ((v₁ - n₃ / d₃) * A + B * (n₃ / d₃)) - E) =
      ((d₃ * v₁ - n₃) * C - d₃ * B) * n₄ + ((d₃ * v₁ - n₃) * A + B * n₃) * d₄ - E * d₃ * d₄ := by
  calc d₃ * d₄ * (((v₁ - n₃ / d₃) * C - B) * (n₄ / d₄) +
          ((v₁ - n₃ / d₃) * A + B * (n₃ / d₃)) - E)
      = ((d₃ * v₁ - d₃ * (n₃ / d₃)) * C - d₃ * B) * (d₄ * (n₄ / d₄)) +
          ((d₃ * v₁ - d₃ * (n₃ / d₃)) * A + B * (d₃ * (n₃ / d₃))) * d₄ - E * d₃ * d₄ := by ring
    _ = ((d₃ * v₁ - n₃) * C - d₃ * B) * n₄ + ((d₃ * v₁ - n₃) * A + B * n₃) * d₄ -
          E * d₃ * d₄ := by rw [mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h4]

private lemma mode2_coupler_and_closure_of_T {b c q₁ q₂ v₁ : ℝ} {P₁ P₂ : Polynomial ℍ[ℝ[ε]]}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hden : mode2V3Den b c q₁ q₂ v₁ ≠ 0)
    (hcv : c * v₁ + b ≠ 0) (hbv : b * v₁ - c ≠ 0) (hne : mode2V3 b c q₁ q₂ v₁ ≠ mode2V4 b c v₁)
    (hprod : evalPoly P₁ v₁ * evalPoly P₂ v₁ = evalPoly (TPoly b c q₁ q₂) v₁) :
    mode2V3Den b c q₁ q₂ v₁ * 2 * (c * v₁ + b) * (b * v₁ - c) /
        ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1)) ≠ 0 ∧
      FirstClosureCondition
        (chainEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
          v₁ v₁ (mode2V3 b c q₁ q₂ v₁) (mode2V4 b c v₁)
          (-(mode2V3 b c q₁ q₂ v₁ * mode2V4 b c v₁ + 1) /
            (mode2V3 b c q₁ q₂ v₁ - mode2V4 b c v₁))
          (-(b * v₁ - c) / (v₁ ^ 2 + 1))) ∧
      star (evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁) =
        (mode2V3Den b c q₁ q₂ v₁ * 2 * (c * v₁ + b) * (b * v₁ - c) /
          ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1))) •
          couplerEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
            v₁ v₁ (mode2V3 b c q₁ q₂ v₁) (mode2V4 b c v₁) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        studyActAffine
          (couplerEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
            v₁ v₁ (mode2V3 b c q₁ q₂ v₁) (mode2V4 b c v₁)) x =
          studyActAffine
            (star (evalPoly (mode2DarbouxPoly b c) v₁ *
              evalPoly (mode2RotPoly b c q₁ q₂) v₁)) x := by
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_or_ne_zero hbc)
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0 := by positivity
  have hv1_ne : v₁ ^ 2 + 1 ≠ 0 := by positivity
  set D₃ := mode2V3Den b c q₁ q₂ v₁
  set D₄ := 2 * (c * v₁ + b) * (b * v₁ - c)
  have hD4_ne : D₄ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hcv) hbv
  set κ := D₃ * D₄ / ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1))
  have hκ_eq : mode2V3Den b c q₁ q₂ v₁ * 2 * (c * v₁ + b) * (b * v₁ - c) /
      ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1)) = κ := by simp only [κ, D₃, D₄]; ring
  rw [hκ_eq]
  have hκ_ne : κ ≠ 0 := div_ne_zero (mul_ne_zero hden hD4_ne) (mul_ne_zero hbc_ne hv1_ne)
  set DR := evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁
  have hcoup : star DR = κ • couplerEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
      v₁ v₁ (mode2V3 b c q₁ q₂ v₁) (mode2V4 b c v₁) := by
    set v₃ := mode2V3 b c q₁ q₂ v₁
    set v₄ := mode2V4 b c v₁
    set N₃ := mode2V3Num b c q₁ q₂ v₁
    set N₄ := -((b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c))
    set di := coupDualI b c q₁ q₂ v₁ v₃ v₄
    set dj := coupDualJ b c q₁ q₂ v₁ v₃ v₄
    have hv3_eq : v₃ = N₃ / D₃ := mode2V3_def b c q₁ q₂ v₁
    have hv4_eq : v₄ = N₄ / D₄ := mode2V4_def b c v₁
    have hD34_ne : D₃ * D₄ ≠ 0 := mul_ne_zero hden hD4_ne
    have hU0 : 4 * (q₁ * di + q₂ * dj) = 0 := by
      refine (mul_eq_zero.mp (show D₃ * D₄ * (4 * (q₁ * di + q₂ * dj)) = 0 from ?_)).resolve_left
        hD34_ne
      dsimp only [di, dj]
      rw [coupDual_rot_U h4q, hv3_eq, hv4_eq,
        show 8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * (N₃ / D₃) =
          (8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * (N₃ / D₃) by ring,
        clear_frac_coupU hden hD4_ne]
      simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
    have hV0 : 4 * (-q₂ * di + q₁ * dj) = 0 := by
      refine (mul_eq_zero.mp (show D₃ * D₄ * (4 * (-q₂ * di + q₁ * dj)) = 0 from ?_)).resolve_left
        hD34_ne
      dsimp only [di, dj]
      rw [coupDual_rot_V h4q, hv3_eq, hv4_eq,
        show 8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * (N₃ / D₃) =
          (8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * (N₃ / D₃) by ring,
        clear_frac_coupV hden hD4_ne]
      simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
    have hdi0 : di = 0 := (mul_eq_zero.mp
      (show 4 * (q₁ ^ 2 + q₂ ^ 2) * di = 0 by linear_combination q₁ * hU0 - q₂ * hV0)).resolve_left
      h4q
    have hdj0 : dj = 0 := (mul_eq_zero.mp
      (show 4 * (q₁ ^ 2 + q₂ ^ 2) * dj = 0 by linear_combination q₂ * hU0 + q₁ * hV0)).resolve_left
      h4q
    apply smul_right_injective _ (mul_ne_zero hbc_ne hv1_ne)
    dsimp only
    rw [smul_smul, show ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1)) * κ = D₃ * D₄ from
      mul_div_cancel₀ (D₃ * D₄) (mul_ne_zero hbc_ne hv1_ne),
      couplerEval_def, hprod, eval_TPoly_mul_P3_mul_P4,
      show coupDualI b c q₁ q₂ v₁ v₃ v₄ = 0 from hdi0,
      show coupDualJ b c q₁ q₂ v₁ v₃ v₄ = 0 from hdj0]
    have hA : D₃ * D₄ * (v₃ * v₄ + 1) = N₃ * N₄ + D₃ * D₄ := by
      rw [hv3_eq, hv4_eq]
      exact clear_frac_add hden hD4_ne
    have hB : D₃ * D₄ * (v₃ - v₄) = N₃ * D₄ - N₄ * D₃ := by
      rw [hv3_eq, hv4_eq]
      exact clear_frac_sub hden hD4_ne
    simp only [DR, evalPoly_mode2DarbouxPoly, evalPoly_mode2RotPoly, dqMk_mul, dqMk_star,
      dqMk_smul, dqMk_eq_iff]
    refine ⟨?_, by ring, by ring, ?_, ?_, by ring, by ring, ?_⟩
    · rw [show D₃ * D₄ * ((v₁ ^ 2 + 1) * (v₃ * v₄ + 1)) =
        (v₁ ^ 2 + 1) * (D₃ * D₄ * (v₃ * v₄ + 1)) by ring, hA]
      simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
    · rw [show D₃ * D₄ * ((v₁ ^ 2 + 1) * (v₄ - v₃)) =
        -(v₁ ^ 2 + 1) * (D₃ * D₄ * (v₃ - v₄)) by ring, hB]
      simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
    · rw [show D₃ * D₄ * ((-b * v₁ + c) * (v₃ - v₄)) =
        (-b * v₁ + c) * (D₃ * D₄ * (v₃ - v₄)) by ring, hB]
      simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
    · rw [show D₃ * D₄ * ((-b * v₁ + c) * (v₃ * v₄ + 1)) =
        (-b * v₁ + c) * (D₃ * D₄ * (v₃ * v₄ + 1)) by ring, hA]
      simp only [N₃, D₃, N₄, D₄, mode2V3Num_def, mode2V3Den_def]; ring
  obtain ⟨hμ_ne, hcj⟩ := mode2_cJoint_eq_darboux_mul_rot hbc hden hcv hbv hne
  have hC : FirstClosureCondition (chainEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
      v₁ v₁ (mode2V3 b c q₁ q₂ v₁) (mode2V4 b c v₁)
      (-(mode2V3 b c q₁ q₂ v₁ * mode2V4 b c v₁ + 1) /
        (mode2V3 b c q₁ q₂ v₁ - mode2V4 b c v₁))
      (-(b * v₁ - c) / (v₁ ^ 2 + 1))) := by
    have hcoup_inv : couplerEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
        v₁ v₁ (mode2V3 b c q₁ q₂ v₁) (mode2V4 b c v₁) = κ⁻¹ • star DR := by
      rw [hcoup, inv_smul_smul₀ hκ_ne]
    set μ := -(mode2V3 b c q₁ q₂ v₁ - mode2V4 b c v₁) * mode2V3Den b c q₁ q₂ v₁ * 2 *
      (c * v₁ + b) * (b * v₁ - c) / (b ^ 2 + c ^ 2)
    have hcj_inv : cJointElem (-(mode2V3 b c q₁ q₂ v₁ * mode2V4 b c v₁ + 1) /
        (mode2V3 b c q₁ q₂ v₁ - mode2V4 b c v₁)) (-(b * v₁ - c) / (v₁ ^ 2 + 1)) = μ⁻¹ • DR := by
      have hcj' : DR = μ • _ := hcj
      rw [hcj', inv_smul_smul₀ hμ_ne]
    set rDR := (((v₁ ^ 2 + 1) * (b * v₁ - c)) ^ 2 + ((v₁ ^ 2 + 1) * (c * v₁ + b)) ^ 2) *
      ((-(b * v₁ ^ 2 - 2 * c * v₁ - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2 +
        ((c * v₁ ^ 2 + 2 * b * v₁ - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2)
    have hDR_norm : star DR * DR = algebraMap ℝ ℍ[ℝ[ε]] rDR := by
      simp only [DR, rDR, evalPoly_mode2DarbouxPoly, evalPoly_mode2RotPoly,
        algebraMap_real_eq_dqMk, dqMk_mul, dqMk_star, dqMk_eq_iff]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    rw [chainEval_def, hcoup_inv, hcj_inv, dq_smul_mul_smul, hDR_norm,
      firstClosureCondition_iff_exists_algebraMap]
    exact ⟨(κ⁻¹ * μ⁻¹) * rDR, smul_algebraMap_real (κ⁻¹ * μ⁻¹) rDR⟩
  exact ⟨hκ_ne, hC, hcoup, fun x => by
    rw [hcoup]; exact (studyActAffine_smul_of_ne_zero hκ_ne _ x).symm⟩

/-- Second operation mode in the generic case `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0`: setting
`v₂ = v₁`, `v₃ = mode2V3 b c q₁ q₂ v₁`, `v₄ = mode2V4 b c v₁`, `τ = -(v₃ v₄ + 1) / (v₃ - v₄)`,
and `s = -(b v₁ - c) / (v₁^2 + 1)` closes the 4RC chain and decomposes the coupler motion into
`star (evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁)`. -/
theorem firstMode_secondSolution_generic {b c q₁ q₂ z₁ z₂ v₁ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0)
    (hden : mode2V3Den b c q₁ q₂ v₁ ≠ 0) (hcv : c * v₁ + b ≠ 0) (hbv : b * v₁ - c ≠ 0)
    (hne : mode2V3 b c q₁ q₂ v₁ ≠ mode2V4 b c v₁) :
    let v₃ := mode2V3 b c q₁ q₂ v₁; let v₄ := mode2V4 b c v₁
    let τ := -(v₃ * v₄ + 1) / (v₃ - v₄); let s := -(b * v₁ - c) / (v₁ ^ 2 + 1)
    let κ := mode2V3Den b c q₁ q₂ v₁ * 2 * (c * v₁ + b) * (b * v₁ - c) /
      ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1))
    κ ≠ 0 ∧
      FirstClosureCondition (chainEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
        (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ τ s) ∧
      star (evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁) =
        κ • couplerEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
          (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        studyActAffine (couplerEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
          (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄) x =
          studyActAffine
            (star (evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁)) x :=
  mode2_coupler_and_closure_of_T hbc hq hden hcv hbv hne
    (eval_P1Generic_mul_P2Generic hq hgen v₁)

/-- Second operation mode in the special case `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`: away from
denominator zeros, the same rational formulas close the 4RC chain and decompose the coupler
motion via `mode2DarbouxPoly` and `mode2RotPoly`. -/
theorem firstMode_secondSolution_special {b c q₁ q₂ z z₃ v₁ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0)
    (hden : mode2V3Den b c q₁ q₂ v₁ ≠ 0) (hcv : c * v₁ + b ≠ 0) (hbv : b * v₁ - c ≠ 0)
    (hne : mode2V3 b c q₁ q₂ v₁ ≠ mode2V4 b c v₁) :
    let v₃ := mode2V3 b c q₁ q₂ v₁; let v₄ := mode2V4 b c v₁
    let τ := -(v₃ * v₄ + 1) / (v₃ - v₄); let s := -(b * v₁ - c) / (v₁ ^ 2 + 1)
    let κ := mode2V3Den b c q₁ q₂ v₁ * 2 * (c * v₁ + b) * (b * v₁ - c) /
      ((b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1))
    κ ≠ 0 ∧
      FirstClosureCondition (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ τ s) ∧
      star (evalPoly (mode2DarbouxPoly b c) v₁ * evalPoly (mode2RotPoly b c q₁ q₂) v₁) =
        κ • couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        studyActAffine (couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₃ v₄) x =
          studyActAffine
            (star (evalPoly (mode2DarbouxPoly b c) v₁ *
              evalPoly (mode2RotPoly b c q₁ q₂) v₁)) x := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hq : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; linarith
  exact mode2_coupler_and_closure_of_T hbc hq hden hcv hbv hne
    (eval_P1Special_mul_P2Special hbc hspec v₁)

end Papers.arxiv_2307_16546
