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

public import Papers.arxiv_2307_16546.Factorization.DarbouxDecomp

/-!
# Third Revolute Factor `P₃` and Circular Translation Quotient `T`

This module formalizes the motion-polynomial properties and Plücker-axis invariance of `P3Poly`,
the right-division identity `QPoly = TPoly * P3Poly`, and the motion-polynomial norm of `TPoly`
from Section 3.1 of Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux
Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.normPoly_P3Poly`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_P3Poly`,
  `Papers.arxiv_2307_16546.P3Poly_rotation_fixes_plucker_axis`
* `Papers.arxiv_2307_16546.QPoly_eq_TPoly_mul_P3Poly`,
  `Papers.arxiv_2307_16546.normPoly_TPoly`, `Papers.arxiv_2307_16546.isMotionPolynomial_TPoly`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion FacHelpers

/-! ### 4a. Third revolute factor `P₃` and division `Q = T * P₃` -/

/-- Norm polynomial of `P3Poly b c q₁ q₂` when `q₁ ≠ 0 ∨ q₂ ≠ 0`. -/
@[simp, grind =] theorem normPoly_P3Poly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    normPoly (P3Poly b c q₁ q₂) = (Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]]) := by
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := (sq_sum_pos_of_ne_zero hq).ne'
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [normPoly_def, evalPoly_mul, evalPoly_conjPoly, evalPoly_P3Poly, evalPoly_map_algebraMap]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    algebraMap_real_eq_dqMk, dqMk_star, dqMk_mul, dqMk_eq_iff, y1Coeff_def, y2Coeff_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hS]; ring

/-- `P3Poly b c q₁ q₂` is a motion polynomial when `q₁ ≠ 0 ∨ q₂ ≠ 0`. -/
theorem isMotionPolynomial_P3Poly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    IsMotionPolynomial (P3Poly b c q₁ q₂) :=
  ⟨Polynomial.X ^ 2 + 1, normPoly_P3Poly hq⟩

/-- Every point `x : EuclideanSpace ℝ (Fin 3)` on the Plücker axis `[0, 0, 1, -y₁, -y₂, 0]`
(`x 0 = y2Coeff b c q₁ q₂ ∧ x 1 = -y1Coeff b c q₁ q₂`) is fixed by `P3Poly b c q₁ q₂` for all
`t : ℝ` when `q₁ ≠ 0 ∨ q₂ ≠ 0`. -/
theorem P3Poly_rotation_fixes_plucker_axis {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 = y2Coeff b c q₁ q₂ ∧ x 1 = -y1Coeff b c q₁ q₂) (t : ℝ) :
    studyActAffine (evalPoly (P3Poly b c q₁ q₂) t) x = x := by
  have hm : IsMotionPolynomial
      (Polynomial.X -
        Polynomial.C (dqMk 0 0 0 (-1) 0 (-y1Coeff b c q₁ q₂) (-y2Coeff b c q₁ q₂) 0)) := by
    rw [← P3Poly_eq_X_sub_C]
    exact isMotionPolynomial_P3Poly hq
  rw [P3Poly_eq_X_sub_C]
  apply linearMotionPoly_rotation_fixes_plucker_axis hm
  · simp
  · simp [hx.2]
  · simp [hx.1]
  · simp

/-- Exact right-division identity `QPoly b c q₁ q₂ = TPoly b c q₁ q₂ * P3Poly b c q₁ q₂` when
`q₁ ≠ 0 ∨ q₂ ≠ 0`. -/
theorem QPoly_eq_TPoly_mul_P3Poly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    QPoly b c q₁ q₂ = TPoly b c q₁ q₂ * P3Poly b c q₁ q₂ := by
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := (sq_sum_pos_of_ne_zero hq).ne'
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [evalPoly_mul, evalPoly_QPoly, evalPoly_TPoly, evalPoly_P3Poly, y1Coeff_def, y2Coeff_def,
    dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hS]; ring

/-- Norm polynomial of `TPoly b c q₁ q₂` when `q₁ ≠ 0 ∨ q₂ ≠ 0`. -/
@[simp, grind =] theorem normPoly_TPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    normPoly (TPoly b c q₁ q₂) =
      ((Polynomial.X ^ 2 + 1) ^ 2).map (algebraMap ℝ ℍ[ℝ[ε]]) := by
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := (sq_sum_pos_of_ne_zero hq).ne'
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [normPoly_def, evalPoly_mul, evalPoly_conjPoly, evalPoly_TPoly, evalPoly_map_algebraMap]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    algebraMap_real_eq_dqMk, dqMk_star, dqMk_mul, dqMk_eq_iff, y1Coeff_def, y2Coeff_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hS]; ring

/-- `TPoly b c q₁ q₂` is a motion polynomial when `q₁ ≠ 0 ∨ q₂ ≠ 0`. -/
theorem isMotionPolynomial_TPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    IsMotionPolynomial (TPoly b c q₁ q₂) :=
  ⟨(Polynomial.X ^ 2 + 1) ^ 2, normPoly_TPoly hq⟩

end Papers.arxiv_2307_16546
