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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2DarbouxDef
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Polynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Mode 2 Motion Polynomial Properties

This module formalizes motion-polynomial and geometric properties of `mode2DarbouxPoly` and
`mode2RotPoly` from Section 4.1 of Johannes Siegele and Martin Pfurner, *An Overconstrained
Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.mode2DarbouxPoly_eq_verticalDarbouxPoly_mul`,
  `Papers.arxiv_2307_16546.conjPoly_mode2DarbouxPoly_eq`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_mode2DarbouxPoly`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_mode2RotPoly`,
  `Papers.arxiv_2307_16546.mode2RotPoly_fixes_third_axis_and_z`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion FirstModeHelpers

private lemma verticalDarbouxPoly_neg_dqMk (b c : ℝ) :
    verticalDarbouxPoly (-b) (-c) =
      (X ^ 2 + 1 + C (dqMk 0 0 0 0 0 0 0 b) * X + C (dqMk 0 0 0 0 0 0 0 (-c))) *
        (X - C (dqMk 0 0 0 1 0 0 0 0)) := by
  have h1 : (⟨0, 0, 0, (⟨0, -(-b)⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]) = dqMk 0 0 0 0 0 0 0 b := by
    apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp
  have h2 : (⟨0, 0, 0, (⟨0, -c⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]) = dqMk 0 0 0 0 0 0 0 (-c) := by
    apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp
  have h3 : (⟨0, 0, 0, 1⟩ : ℍ[ℝ[ε]]) = dqMk 0 0 0 1 0 0 0 0 := by
    apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp
  rw [verticalDarbouxPoly_def, h1, h2, h3]

/-- `mode2DarbouxPoly b c` differs from `verticalDarbouxPoly (-b) (-c)` on the right by the
constant rotation quaternion `b - c k` around the third coordinate axis. -/
theorem mode2DarbouxPoly_eq_verticalDarbouxPoly_mul (b c : ℝ) :
    mode2DarbouxPoly b c =
      verticalDarbouxPoly (-b) (-c) * Polynomial.C (dqMk b 0 0 (-c) 0 0 0 0) := by
  rw [mode2DarbouxPoly_def, verticalDarbouxPoly_neg_dqMk]
  apply poly_dualQuat_ext <;> apply poly_quat_ext <;>
  · simp only [sq, primalPoly_add, primalPoly_sub, primalPoly_mul, primalPoly_X, primalPoly_one,
      primalPoly_C, dualPoly_add, dualPoly_sub, dualPoly_mul, dualPoly_X, dualPoly_one,
      dualPoly_C, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk, rePoly_add, rePoly_sub,
      rePoly_mul, rePoly_X, rePoly_one, rePoly_C, rePoly_zero, imIPoly_add, imIPoly_sub,
      imIPoly_mul, imIPoly_X, imIPoly_one, imIPoly_C, imIPoly_zero, imJPoly_add, imJPoly_sub,
      imJPoly_mul, imJPoly_X, imJPoly_one, imJPoly_C, imJPoly_zero, imKPoly_add, imKPoly_sub,
      imKPoly_mul, imKPoly_X, imKPoly_one, imKPoly_C, imKPoly_zero, Polynomial.C_0,
      Polynomial.C_1, Polynomial.C_neg]
    ring

/-- The conjugate polynomial `conjPoly (mode2DarbouxPoly b c)` is related to
`verticalDarbouxPoly (-b) (-c)` by constant left and right rotations `-b i - c j` and `i`. -/
theorem conjPoly_mode2DarbouxPoly_eq (b c : ℝ) :
    conjPoly (mode2DarbouxPoly b c) =
      Polynomial.C (dqMk 0 (-b) (-c) 0 0 0 0 0) * verticalDarbouxPoly (-b) (-c) *
        Polynomial.C (dqMk 0 1 0 0 0 0 0 0) := by
  rw [mode2DarbouxPoly_def, verticalDarbouxPoly_neg_dqMk]
  simp only [sq, conjPoly_add, conjPoly_sub, conjPoly_mul, conjPoly_X, conjPoly_one, conjPoly_C,
    dqMk_star]
  apply poly_dualQuat_ext <;> apply poly_quat_ext <;>
    simp only [primalPoly_add, primalPoly_sub, primalPoly_mul, primalPoly_X, primalPoly_one,
      primalPoly_C, dualPoly_add, dualPoly_sub, dualPoly_mul, dualPoly_X, dualPoly_one,
      dualPoly_C, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk, rePoly_add, rePoly_sub,
      rePoly_neg, rePoly_mul, rePoly_X, rePoly_one, rePoly_C, imIPoly_add, imIPoly_sub,
      imIPoly_neg, imIPoly_mul, imIPoly_X, imIPoly_one, imIPoly_C, imJPoly_add, imJPoly_sub,
      imJPoly_neg, imJPoly_mul, imJPoly_X, imJPoly_one, imJPoly_C, imKPoly_add, imKPoly_sub,
      imKPoly_neg, imKPoly_mul, imKPoly_X, imKPoly_one, imKPoly_C, Polynomial.C_0,
      Polynomial.C_1, Polynomial.C_neg, zero_mul, mul_zero, mul_one, zero_add, add_zero,
      neg_zero, sub_zero, zero_sub]
  all_goals ring

/-- `mode2DarbouxPoly b c` is a motion polynomial for all `b, c : ℝ`. -/
theorem isMotionPolynomial_mode2DarbouxPoly (b c : ℝ) :
    IsMotionPolynomial (mode2DarbouxPoly b c) := by
  rw [mode2DarbouxPoly_eq_verticalDarbouxPoly_mul]
  refine (isMotionPolynomial_verticalDarbouxPoly (-b) (-c)).mul ?_
  rw [isMotionPolynomial_C_iff, dqMk_star, dqMk_mul, dqMk_def]; simp

/-- `mode2RotPoly b c q₁ q₂` is a motion polynomial for all `b, c, q₁, q₂ : ℝ`. -/
theorem isMotionPolynomial_mode2RotPoly (b c q₁ q₂ : ℝ) :
    IsMotionPolynomial (mode2RotPoly b c q₁ q₂) := by
  rw [isMotionPolynomial_iff_dualPoly_re_eq_zero]
  have hd : dualPoly (mode2RotPoly b c q₁ q₂) = 0 := by
    rw [mode2RotPoly_def]; apply poly_quat_ext <;> (ext n; simp [sq])
  have hdc : dualPoly (conjPoly (mode2RotPoly b c q₁ q₂)) = 0 := by
    rw [mode2RotPoly_def]
    simp only [sq, conjPoly_add, conjPoly_sub, conjPoly_neg, conjPoly_mul, conjPoly_X,
      conjPoly_C, dqMk_star]
    apply poly_quat_ext <;> (ext n; simp)
  rw [normPoly_def, dualPoly_mul, hd, hdc]; simp

private lemma studyActAffine_pureZRot {A₀ A₃ : ℝ} (hnsq_ne : A₀ ^ 2 + A₃ ^ 2 ≠ 0) :
    (∀ z : ℝ, studyActAffine (dqMk A₀ 0 0 A₃ 0 0 0 0) !₂[0, 0, z] = !₂[0, 0, z]) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        (studyActAffine (dqMk A₀ 0 0 A₃ 0 0 0 0) x) 2 = x 2) := by
  have hnsq : normSq (Quaternion.dualNumberEquiv (dqMk A₀ 0 0 A₃ 0 0 0 0)).fst =
      A₀ ^ 2 + A₃ ^ 2 := by rw [fst_dualNumberEquiv_dqMk, normSq_def']; simp
  refine ⟨fun z => ?_, fun x => ?_⟩
  · rw [studyActAffine_def, hnsq, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
    ext i; fin_cases i
    · simp [rotateVec_def, vecPart_def, ofVec_def, mkVec_def]
    · simp [rotateVec_def, vecPart_def, ofVec_def, mkVec_def]
    · simp [rotateVec_def, vecPart_def, ofVec_def, mkVec_def]; field_simp [hnsq_ne]; ring
  · rw [studyActAffine_def, hnsq, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
    simp [rotateVec_def, vecPart_def, ofVec_def, mkVec_def]; field_simp [hnsq_ne]; ring

namespace FirstModeHelpers

theorem mode2Rot_normSq_pos {b c q₁ q₂ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (t : ℝ) :
    0 < (-(b * t ^ 2 - 2 * c * t - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2 +
      ((c * t ^ 2 + 2 * b * t - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2 := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hsum_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by positivity
  set A₀ := -(b * t ^ 2 - 2 * c * t - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)
  set A₃ := (c * t ^ 2 + 2 * b * t - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)
  by_contra! hle
  have hA0 : A₀ = 0 := by nlinarith [sq_nonneg A₀, sq_nonneg A₃]
  have hA3 : A₃ = 0 := by nlinarith [sq_nonneg A₀, sq_nonneg A₃]
  have hf1 : b * t ^ 2 - 2 * c * t - b = 0 :=
    neg_eq_zero.mp ((mul_eq_zero.mp hA0).resolve_right (ne_of_gt hsum_pos))
  have hf2 : c * t ^ 2 + 2 * b * t - c = 0 := (mul_eq_zero.mp hA3).resolve_right hgen
  have ht0 : (b ^ 2 + c ^ 2) * (2 * t) = 0 := by linear_combination -c * hf1 + b * hf2
  have ht_eq : t = 0 := by nlinarith
  have ht1 : (b ^ 2 + c ^ 2) * (t ^ 2 - 1) = 0 := by linear_combination b * hf1 + c * hf2
  rw [ht_eq] at ht1; linarith

end FirstModeHelpers

/-- In the generic case, `mode2RotPoly b c q₁ q₂` fixes every point on the third coordinate
axis and preserves the `z`-coordinate of every point in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mode2RotPoly_fixes_third_axis_and_z {b c q₁ q₂ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (t : ℝ) :
    (∀ z : ℝ, studyActAffine (evalPoly (mode2RotPoly b c q₁ q₂) t) !₂[0, 0, z] = !₂[0, 0, z]) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        (studyActAffine (evalPoly (mode2RotPoly b c q₁ q₂) t) x) 2 = x 2) := by
  simp only [evalPoly_mode2RotPoly]
  exact studyActAffine_pureZRot (mode2Rot_normSq_pos hbc hgen t).ne'

end Papers.arxiv_2307_16546
