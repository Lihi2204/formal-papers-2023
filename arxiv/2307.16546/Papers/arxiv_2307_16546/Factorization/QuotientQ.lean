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
# Degree-3 Darboux Quotient `Q` and Printed Sign Discrepancy

This module formalizes the exact division identity `(X^2 + 1) * M = Q * P₄^2` (`mul_P4Poly_sq_eq`),
the motion-polynomial property of `QPoly`, and the printed expression discrepancy witness
(`QPaperPoly_mul_P4Poly_sq_iff`, `QPaperPoly_erratum_counterexample`) from Section 3.1 of Johannes
Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.mul_P4Poly_sq_eq`, `Papers.arxiv_2307_16546.normPoly_QPoly`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_QPoly`,
  `Papers.arxiv_2307_16546.QPaperPoly_mul_P4Poly_sq_iff`,
  `Papers.arxiv_2307_16546.QPaperPoly_erratum_counterexample`

## Formalization notes

* `4rc.tex:274`: `QPaperPoly` prints `- 2 t (q₂ t + q₁) j` in the dual `j`-component, which agrees
  with `(t^2 + 1) M / P₄^2` if and only if `q₂ = 0` (`QPaperPoly_mul_P4Poly_sq_iff`,
  `QPaperPoly_erratum_counterexample`); `QPoly` uses `+ 2 t (q₂ t - q₁) j` (`mul_P4Poly_sq_eq`).
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion FacHelpers

/-! ### 3. Degree-3 Darboux quotient `Q` and sign discrepancy on `QPaperPoly` -/

/-- Exact division identity
`(X^2 + 1) * verticalDarbouxPoly b c = QPoly b c q₁ q₂ * P4Poly q₁ q₂ ^ 2`
for all `b, c, q₁, q₂ : ℝ`. -/
theorem mul_P4Poly_sq_eq (b c q₁ q₂ : ℝ) :
    ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly b c =
      QPoly b c q₁ q₂ * P4Poly q₁ q₂ ^ 2 := by
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [evalPoly_mul, evalPoly_mul, evalPoly_pow, evalPoly_map_algebraMap,
    evalPoly_verticalDarbouxPoly, evalPoly_QPoly, evalPoly_P4Poly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    algebraMap_real_eq_dqMk, sq, dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Norm polynomial of `QPoly b c q₁ q₂`. -/
@[simp, grind =] theorem normPoly_QPoly (b c q₁ q₂ : ℝ) :
    normPoly (QPoly b c q₁ q₂) =
      ((Polynomial.X ^ 2 + 1) ^ 3).map (algebraMap ℝ ℍ[ℝ[ε]]) := by
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [normPoly_def, evalPoly_mul, evalPoly_conjPoly, evalPoly_QPoly, evalPoly_map_algebraMap]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    algebraMap_real_eq_dqMk, dqMk_star, dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `QPoly b c q₁ q₂` is a motion polynomial for all `b, c, q₁, q₂ : ℝ`. -/
theorem isMotionPolynomial_QPoly (b c q₁ q₂ : ℝ) : IsMotionPolynomial (QPoly b c q₁ q₂) :=
  ⟨(Polynomial.X ^ 2 + 1) ^ 3, normPoly_QPoly b c q₁ q₂⟩

/-- Characterization of the printed expression `QPaperPoly`: the identity
`(X^2 + 1) * verticalDarbouxPoly b c = QPaperPoly b c q₁ q₂ * P4Poly q₁ q₂ ^ 2` holds if and only
if `q₂ = 0`. -/
theorem QPaperPoly_mul_P4Poly_sq_iff (b c q₁ q₂ : ℝ) :
    ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly b c =
      QPaperPoly b c q₁ q₂ * P4Poly q₁ q₂ ^ 2 ↔ q₂ = 0 := by
  constructor
  · intro h
    rw [mul_P4Poly_sq_eq b c q₁ q₂] at h
    have he := congrArg (fun P ↦ evalPoly P 1) h
    simp only [evalPoly_mul, evalPoly_QPoly, evalPoly_QPaperPoly, evalPoly_P4Poly,
      sq, dqMk_mul, dqMk_eq_iff] at he
    linarith [he.2.2.2.2.2.1]
  · rintro rfl
    have hEq : QPaperPoly b c q₁ 0 = QPoly b c q₁ 0 := by
      apply poly_dualQuat_eq_of_evalPoly_eq
      intro t
      rw [evalPoly_QPaperPoly, evalPoly_QPoly, dqMk_eq_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    rw [hEq, mul_P4Poly_sq_eq]

/-- Concrete counterexample on non-degenerate vertical Darboux parameters
`(b, c, q₁, q₂) = (1, 2, 0, 1)` showing that `QPaperPoly` fails the division identity when
`q₂ ≠ 0`. -/
theorem QPaperPoly_erratum_counterexample :
    ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly 1 2 ≠
      QPaperPoly 1 2 0 1 * P4Poly 0 1 ^ 2 := by
  rw [ne_eq, QPaperPoly_mul_P4Poly_sq_iff]
  exact one_ne_zero

end Papers.arxiv_2307_16546
