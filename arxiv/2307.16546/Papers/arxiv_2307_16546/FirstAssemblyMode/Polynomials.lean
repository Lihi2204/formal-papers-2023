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

public import Papers.arxiv_2307_16546.Defs

/-!
# First Assembly Mode: Mode 2 Rotation Polynomials

This module defines `mode2RotPoly` and `mode2RotPaperPoly` and proves their pointwise evaluation
identities from Section 4.1 of Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical
Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.mode2RotPoly`, `Papers.arxiv_2307_16546.mode2RotPaperPoly`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion

private lemma alg_mul_k (u v : ℝ) :
    algebraMap ℝ ℍ[ℝ[ε]] u * dqMk 0 0 0 v 0 0 0 0 = dqMk 0 0 0 (u * v) 0 0 0 0 := by
  rw [algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

private lemma alg_add_k (u v : ℝ) :
    algebraMap ℝ ℍ[ℝ[ε]] u + dqMk 0 0 0 v 0 0 0 0 = dqMk u 0 0 v 0 0 0 0 := by
  rw [algebraMap_real_eq_dqMk]
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp

private lemma evalPoly_alg_quad (a b c t : ℝ) :
    evalPoly (C (dqMk a 0 0 0 0 0 0 0) * X ^ 2 + C (dqMk b 0 0 0 0 0 0 0) * X -
      C (dqMk c 0 0 0 0 0 0 0)) t = algebraMap ℝ ℍ[ℝ[ε]] (a * t ^ 2 + b * t - c) := by
  rw [← algebraMap_real_eq_dqMk a, ← algebraMap_real_eq_dqMk b, ← algebraMap_real_eq_dqMk c,
    evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_mul, evalPoly_pow, evalPoly_X, evalPoly_C,
    evalPoly_C, evalPoly_C, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_sub]

private lemma evalPoly_alg_quad_sub (a b c t : ℝ) :
    evalPoly (C (dqMk a 0 0 0 0 0 0 0) * X ^ 2 - C (dqMk b 0 0 0 0 0 0 0) * X -
      C (dqMk c 0 0 0 0 0 0 0)) t = algebraMap ℝ ℍ[ℝ[ε]] (a * t ^ 2 - b * t - c) := by
  rw [← algebraMap_real_eq_dqMk a, ← algebraMap_real_eq_dqMk b, ← algebraMap_real_eq_dqMk c,
    evalPoly_sub, evalPoly_sub, evalPoly_mul, evalPoly_mul, evalPoly_pow, evalPoly_X, evalPoly_C,
    evalPoly_C, evalPoly_C, ← map_pow, ← map_mul, ← map_mul, ← map_sub, ← map_sub]

private lemma evalPoly_alg_lin_sub (a b c t : ℝ) :
    evalPoly (C (dqMk a 0 0 0 0 0 0 0) * X - C (dqMk b 0 0 0 0 0 0 0) * X -
      C (dqMk c 0 0 0 0 0 0 0)) t = algebraMap ℝ ℍ[ℝ[ε]] (a * t - b * t - c) := by
  rw [← algebraMap_real_eq_dqMk a, ← algebraMap_real_eq_dqMk b, ← algebraMap_real_eq_dqMk c,
    evalPoly_sub, evalPoly_sub, evalPoly_mul, evalPoly_mul, evalPoly_X, evalPoly_C,
    evalPoly_C, evalPoly_C, ← map_mul, ← map_mul, ← map_sub, ← map_sub]

/-- Quadratically parametrized rotation polynomial
`-(b t^2 - 2 c t - b)(b^2 + c^2 + 4 q₁^2 + 4 q₂^2) +
  (c t^2 + 2 b t - c)(b^2 + c^2 - 4 q₁^2 - 4 q₂^2) k`
around the third coordinate axis in the second operation mode. -/
noncomputable def mode2RotPoly (b c q₁ q₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  -(C (dqMk b 0 0 0 0 0 0 0) * X ^ 2 - C (dqMk (2 * c) 0 0 0 0 0 0 0) * X -
      C (dqMk b 0 0 0 0 0 0 0)) * C (dqMk (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) 0 0 0 0 0 0 0) +
    (C (dqMk c 0 0 0 0 0 0 0) * X ^ 2 + C (dqMk (2 * b) 0 0 0 0 0 0 0) * X -
      C (dqMk c 0 0 0 0 0 0 0)) * C (dqMk 0 0 0 (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) 0 0 0 0)

/-- Explicit definition of `mode2RotPoly`. -/
theorem mode2RotPoly_def (b c q₁ q₂ : ℝ) :
    mode2RotPoly b c q₁ q₂ =
      -(C (dqMk b 0 0 0 0 0 0 0) * X ^ 2 - C (dqMk (2 * c) 0 0 0 0 0 0 0) * X -
          C (dqMk b 0 0 0 0 0 0 0)) *
        C (dqMk (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) 0 0 0 0 0 0 0) +
        (C (dqMk c 0 0 0 0 0 0 0) * X ^ 2 + C (dqMk (2 * b) 0 0 0 0 0 0 0) * X -
          C (dqMk c 0 0 0 0 0 0 0)) *
          C (dqMk 0 0 0 (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) 0 0 0 0) := by
  simp only [mode2RotPoly]

@[simp, grind =] theorem evalPoly_mode2RotPoly (b c q₁ q₂ t : ℝ) :
    evalPoly (mode2RotPoly b c q₁ q₂) t =
      dqMk (-(b * t ^ 2 - 2 * c * t - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) 0 0
        ((c * t ^ 2 + 2 * b * t - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) 0 0 0 0 := by
  rw [mode2RotPoly_def, evalPoly_add, evalPoly_mul, evalPoly_mul, evalPoly_neg,
    evalPoly_alg_quad_sub, evalPoly_alg_quad, evalPoly_C, evalPoly_C,
    ← algebraMap_real_eq_dqMk (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2),
    ← map_neg, ← map_mul, alg_mul_k, alg_add_k]

/-- Literal printed rotation polynomial with `b t` in place of `b t^2`, retained to witness the
missing-exponent discrepancy. -/
noncomputable def mode2RotPaperPoly (b c q₁ q₂ : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  -(C (dqMk b 0 0 0 0 0 0 0) * X - C (dqMk (2 * c) 0 0 0 0 0 0 0) * X -
      C (dqMk b 0 0 0 0 0 0 0)) * C (dqMk (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) 0 0 0 0 0 0 0) +
    (C (dqMk c 0 0 0 0 0 0 0) * X ^ 2 + C (dqMk (2 * b) 0 0 0 0 0 0 0) * X -
      C (dqMk c 0 0 0 0 0 0 0)) * C (dqMk 0 0 0 (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) 0 0 0 0)

/-- Explicit definition of `mode2RotPaperPoly`. -/
theorem mode2RotPaperPoly_def (b c q₁ q₂ : ℝ) :
    mode2RotPaperPoly b c q₁ q₂ =
      -(C (dqMk b 0 0 0 0 0 0 0) * X - C (dqMk (2 * c) 0 0 0 0 0 0 0) * X -
          C (dqMk b 0 0 0 0 0 0 0)) *
        C (dqMk (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2) 0 0 0 0 0 0 0) +
        (C (dqMk c 0 0 0 0 0 0 0) * X ^ 2 + C (dqMk (2 * b) 0 0 0 0 0 0 0) * X -
          C (dqMk c 0 0 0 0 0 0 0)) *
          C (dqMk 0 0 0 (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) 0 0 0 0) := by
  simp only [mode2RotPaperPoly]

@[simp, grind =] theorem evalPoly_mode2RotPaperPoly (b c q₁ q₂ t : ℝ) :
    evalPoly (mode2RotPaperPoly b c q₁ q₂) t =
      dqMk (-(b * t - 2 * c * t - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) 0 0
        ((c * t ^ 2 + 2 * b * t - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) 0 0 0 0 := by
  rw [mode2RotPaperPoly_def, evalPoly_add, evalPoly_mul, evalPoly_mul, evalPoly_neg,
    evalPoly_alg_lin_sub, evalPoly_alg_quad, evalPoly_C, evalPoly_C,
    ← algebraMap_real_eq_dqMk (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2),
    ← map_neg, ← map_mul, alg_mul_k, alg_add_k]

end Papers.arxiv_2307_16546
