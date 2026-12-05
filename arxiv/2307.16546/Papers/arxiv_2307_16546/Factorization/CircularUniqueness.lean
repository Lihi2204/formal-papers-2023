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
import Mathlib.Tactic.LinearCombination

/-!
# Circular Translation Geometry and Uniqueness of `(y₁, y₂)`

This module formalizes the circular translation orthogonality, equal-norm, cross-product, and
uniqueness theorems (`TPoly_circular_translation_conditions`,
`y1_y2_unique_of_circular_translation`) from Section 3.1 of Johannes Siegele and Martin Pfurner,
*An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.TPoly_circular_translation_conditions`
* `Papers.arxiv_2307_16546.y1_y2_unique_of_circular_translation`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion FacHelpers
open scoped Matrix RealInnerProductSpace

/-! ### 4b. Circular translation conditions and uniqueness of `(y₁, y₂)` -/

/-- Circular translation geometry of `TPoly b c q₁ q₂` when `q₁ ≠ 0 ∨ q₂ ≠ 0`: its linear and
constant dual vector coefficients `A₁ = (2 q₁ - y₁, 2 q₂ - y₂, -b)` and `A₀ = (y₂, -y₁, c)` are
orthogonal, have equal positive squared Euclidean norm, and satisfy
`A₁ × A₀ = -((b^2 + c^2 + 4(q₁^2 + q₂^2)) / (16(q₁^2 + q₂^2))) •
  [4(b q₁ - c q₂), 4(b q₂ + c q₁), -(b^2 + c^2 - 4 q₁^2 - 4 q₂^2)]`
along the circle axis direction. -/
theorem TPoly_circular_translation_conditions {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    let y₁ := y1Coeff b c q₁ q₂
    let y₂ := y2Coeff b c q₁ q₂
    let A₁ : EuclideanSpace ℝ (Fin 3) := !₂[2 * q₁ - y₁, 2 * q₂ - y₂, -b]
    let A₀ : EuclideanSpace ℝ (Fin 3) := !₂[y₂, -y₁, c]
    let κ : ℝ := -((b ^ 2 + c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) / (16 * (q₁ ^ 2 + q₂ ^ 2)))
    ⟪A₁, A₀⟫ = 0 ∧
    ‖A₁‖ ^ 2 = ‖A₀‖ ^ 2 ∧
    κ ≠ 0 ∧
    WithLp.toLp 2 (WithLp.ofLp A₁ ⨯₃ WithLp.ofLp A₀) =
      κ • !₂[4 * (b * q₁ - c * q₂), 4 * (b * q₂ + c * q₁),
        -(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)] := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := hS_pos.ne'
  have hden_pos : 0 < b ^ 2 + c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2) := by positivity
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, y1Coeff_def, y2Coeff_def]
    field_simp [hS]
    ring
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, y1Coeff_def, y2Coeff_def]
    field_simp [hS]
    ring
  · exact neg_ne_zero.mpr (div_ne_zero hden_pos.ne' (by positivity))
  · ext i
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul,
        cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        y1Coeff_def, y2Coeff_def]
      field_simp [hS]
      ring

/-- Uniqueness of `(y₁, y₂)` from circularity of `T`: when `q₁ ≠ 0 ∨ q₂ ≠ 0`, if
`QPoly b c q₁ q₂ = T' * (X + C (k + ε(y₁' i + y₂' j)))` for a quadratic pure-translation
polynomial `T' = (X^2 + 1) + ε(a₁ X + a₀)` (with `a₁, a₀ : ℍ[ℝ]` pure imaginary) satisfying the
circularity conditions `⟪a₁.vecPart, a₀.vecPart⟫ = 0` and `‖a₁.vecPart‖^2 = ‖a₀.vecPart‖^2`, then
`y₁' = y1Coeff b c q₁ q₂` and `y₂' = y2Coeff b c q₁ q₂`. -/
theorem y1_y2_unique_of_circular_translation {b c q₁ q₂ y₁' y₂' : ℝ}
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) {a₁ a₀ : ℍ[ℝ]} (ha1 : a₁.re = 0) (ha0 : a₀.re = 0)
    (hdiv : QPoly b c q₁ q₂ =
      ((Polynomial.X ^ 2 + 1) +
        Polynomial.C (dqMk 0 0 0 0 a₀.re a₀.imI a₀.imJ a₀.imK) +
        Polynomial.C (dqMk 0 0 0 0 a₁.re a₁.imI a₁.imJ a₁.imK) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (dqMk 0 0 0 1 0 y₁' y₂' 0)))
    (horth : ⟪a₁.vecPart, a₀.vecPart⟫ = 0)
    (hnorm : ‖a₁.vecPart‖ ^ 2 = ‖a₀.vecPart‖ ^ 2) :
    y₁' = y1Coeff b c q₁ q₂ ∧ y₂' = y2Coeff b c q₁ q₂ := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := hS_pos.ne'
  rw [ha1, ha0] at hdiv
  have he0 := congrArg (fun P ↦ evalPoly P 0) hdiv
  have he1 := congrArg (fun P ↦ evalPoly P 1) hdiv
  simp only [evalPoly_QPoly, evalPoly_mul, evalPoly_add, evalPoly_X, evalPoly_one, evalPoly_C,
    algebraMap_real_eq_dqMk, sq, dqMk_one, dqMk_add, dqMk_mul, dqMk_eq_iff] at he0 he1
  have ha0_k : a₀.imK = c := by linarith [he0.2.2.2.2.1]
  have ha0_j : a₀.imJ = -y₁' := by linarith [he0.2.2.2.2.2.1]
  have ha0_i : a₀.imI = y₂' := by linarith [he0.2.2.2.2.2.2.1]
  have ha1_i : a₁.imI = 2 * q₁ - y₁' := by
    linarith [he1.2.2.2.2.2.1, he1.2.2.2.2.2.2.1, ha0_i, ha0_j]
  have ha1_j : a₁.imJ = 2 * q₂ - y₂' := by
    linarith [he1.2.2.2.2.2.1, he1.2.2.2.2.2.2.1, ha0_i, ha0_j]
  have ha1_k : a₁.imK = -b := by linarith [he1.2.2.2.2.1, ha0_k]
  have heq1 : 2 * q₁ * y₂' - 2 * q₂ * y₁' - b * c = 0 := by
    rw [vecPart_def, vecPart_def, PiLp.inner_apply, Fin.sum_univ_three] at horth
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, starRingEnd_apply, star_trivial,
      ha0_i, ha0_j, ha0_k, ha1_i, ha1_j, ha1_k] at horth
    linarith
  have heq2 : 4 * (q₁ * y₁' + q₂ * y₂') = b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vecPart_def, vecPart_def,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hnorm
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, starRingEnd_apply, star_trivial,
      ha0_i, ha0_j, ha0_k, ha1_i, ha1_j, ha1_k] at hnorm
    linarith
  constructor
  · rw [y1Coeff_def, eq_div_iff (mul_ne_zero (by norm_num) hS)]
    linear_combination -2 * q₂ * heq1 + q₁ * heq2
  · rw [y2Coeff_def, eq_div_iff (mul_ne_zero (by norm_num) hS)]
    linear_combination 2 * q₁ * heq1 + q₂ * heq2

end Papers.arxiv_2307_16546
