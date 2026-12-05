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

public import Papers.arxiv_2307_16546.Factorization.QuotientQ
public import Papers.arxiv_2307_16546.Factorization.FactorTP3

/-!
# Generic Five-Factor Decomposition Splitting `T`

This module formalizes the generic splitting `P₁ * P₂ = T` and full five-factor decomposition
`(X^2 + 1) * verticalDarbouxPoly b c = P₁ * P₂ * P₃ * P₄^2` when
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0` from Section 3.1 of Johannes Siegele and Martin Pfurner, *An
Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.normSq_vec_P2GenericPoly_eq_one`,
  `Papers.arxiv_2307_16546.normSq_vec_P1GenericPoly_eq_one`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_P2GenericPoly_iff`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_P2GenericPoly`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_P1GenericPoly`,
  `Papers.arxiv_2307_16546.P1GenericPoly_mul_P2GenericPoly`,
  `Papers.arxiv_2307_16546.verticalDarbouxPoly_five_factor_generic`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion FacHelpers

/-! ### 5a. Generic revolute factorization `(P₁, P₂)` splitting `T` -/

/-- Unit primal direction of `P2GenericPoly` when `q₁ ≠ 0 ∨ q₂ ≠ 0`, confirming that
`P2GenericPoly` parametrizes a revolute joint. -/
theorem normSq_vec_P2GenericPoly_eq_one {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (z₁ z₂ z₃ : ℝ) :
    let p := (Quaternion.dualNumberEquiv (evalPoly (P2GenericPoly b c q₁ q₂ z₁ z₂ z₃) 0)).fst
    p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hden_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by nlinarith
  have hden : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := hden_pos.ne'
  dsimp only
  simp only [evalPoly_P2GenericPoly, fst_dualNumberEquiv_dqMk]
  field_simp [hden]
  ring

/-- Unit primal direction and Plücker orthogonality of `P1GenericPoly` when `q₁ ≠ 0 ∨ q₂ ≠ 0` and
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0`, confirming that `P1GenericPoly` parametrizes a revolute
joint. -/
theorem normSq_vec_P1GenericPoly_eq_one {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (z₁ z₂ : ℝ) :
    let e := evalPoly (P1GenericPoly b c q₁ q₂ z₁ z₂) 0
    let p := (Quaternion.dualNumberEquiv e).fst
    let d := (Quaternion.dualNumberEquiv e).snd
    p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 ∧
      p.imI * d.imI + p.imJ * d.imJ + p.imK * d.imK = 0 := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have h4S : 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := by nlinarith
  have hden_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by nlinarith
  have hden : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := hden_pos.ne'
  dsimp only
  simp only [evalPoly_P1GenericPoly, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk]
  refine ⟨?_, ?_⟩
  · field_simp [hden]
    ring
  · field_simp [hden, h4S, hgen]
    ring

/-- In the generic case `q₁ ≠ 0 ∨ q₂ ≠ 0` and `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0`,
`P2GenericPoly b c q₁ q₂ z₁ z₂ z₃` satisfies Study's motion polynomial condition if and only if
`z₃ = z3Generic b c q₁ q₂ z₁ z₂`. -/
theorem isMotionPolynomial_P2GenericPoly_iff {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (z₁ z₂ z₃ : ℝ) :
    IsMotionPolynomial (P2GenericPoly b c q₁ q₂ z₁ z₂ z₃) ↔
      z₃ = z3Generic b c q₁ q₂ z₁ z₂ := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hden_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by nlinarith
  have hden : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := hden_pos.ne'
  rw [P2GenericPoly_eq_X_sub_C, isMotionPolynomial_X_sub_C_dqMk_zero_iff, z3Generic_def,
    eq_div_iff hgen]
  constructor
  · intro h
    field_simp [hden] at h
    linarith
  · intro h
    field_simp [hden]
    linarith

/-- `P2GenericPoly` with `z₃ = z3Generic b c q₁ q₂ z₁ z₂` is a motion polynomial in the generic
case. -/
theorem isMotionPolynomial_P2GenericPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (z₁ z₂ : ℝ) :
    IsMotionPolynomial (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂)) :=
  (isMotionPolynomial_P2GenericPoly_iff hq hgen z₁ z₂ _).mpr rfl

/-- `P1GenericPoly b c q₁ q₂ z₁ z₂` is a motion polynomial in the generic case. -/
theorem isMotionPolynomial_P1GenericPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (z₁ z₂ : ℝ) :
    IsMotionPolynomial (P1GenericPoly b c q₁ q₂ z₁ z₂) := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have h4S : 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := by nlinarith
  have hden_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by nlinarith
  have hden : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := hden_pos.ne'
  rw [P1GenericPoly_eq_X_sub_C, isMotionPolynomial_X_sub_C_dqMk_zero_iff]
  field_simp [hden, h4S, hgen]
  ring

/-- Generic splitting `P1GenericPoly * P2GenericPoly = TPoly` of the circular translation `T` into
two revolute factors. -/
theorem P1GenericPoly_mul_P2GenericPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (z₁ z₂ : ℝ) :
    P1GenericPoly b c q₁ q₂ z₁ z₂ *
      P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂) = TPoly b c q₁ q₂ := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := hS_pos.ne'
  have h4S : 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := by nlinarith
  have hden_pos : 0 < b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 := by nlinarith
  have hden : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := hden_pos.ne'
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [evalPoly_mul, evalPoly_P1GenericPoly, evalPoly_P2GenericPoly, evalPoly_TPoly,
    z3Generic_def, y1Coeff_def, y2Coeff_def, dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hS, h4S, hden, hgen]; ring

/-- Full five-factor decomposition `(X^2 + 1) * M = P₁ P₂ P₃ P₄^2` in the generic case
`q₁ ≠ 0 ∨ q₂ ≠ 0` and `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0`. -/
theorem verticalDarbouxPoly_five_factor_generic {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (z₁ z₂ : ℝ) :
    ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly b c =
      P1GenericPoly b c q₁ q₂ z₁ z₂ *
        P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂) *
        P3Poly b c q₁ q₂ * P4Poly q₁ q₂ ^ 2 := by
  rw [mul_P4Poly_sq_eq b c q₁ q₂, QPoly_eq_TPoly_mul_P3Poly hq,
    ← P1GenericPoly_mul_P2GenericPoly hq hgen z₁ z₂]

end Papers.arxiv_2307_16546
