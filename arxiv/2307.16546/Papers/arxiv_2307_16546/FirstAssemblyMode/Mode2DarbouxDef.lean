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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.ResultantF

/-!
# First Assembly Mode: Mode 2 Vertical Darboux Factor Polynomial

This module defines `mode2DarbouxPoly` and proves its pointwise evaluation identity from Section
4.1 of Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*
(`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.mode2DarbouxPoly`,
  `Papers.arxiv_2307_16546.mode2DarbouxPoly_def`,
  `Papers.arxiv_2307_16546.evalPoly_mode2DarbouxPoly`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion FirstModeHelpers

namespace FirstModeHelpers

theorem evalPoly_X_dq (t : ℝ) : evalPoly (Polynomial.X : Polynomial ℍ[ℝ[ε]]) t =
    dqMk t 0 0 0 0 0 0 0 := by
  rw [evalPoly_X, algebraMap_real_eq_dqMk]

theorem evalPoly_X_sq_dq (t : ℝ) : evalPoly ((Polynomial.X : Polynomial ℍ[ℝ[ε]]) ^ 2) t =
    dqMk (t ^ 2) 0 0 0 0 0 0 0 := by
  rw [sq, evalPoly_mul, evalPoly_X_dq, dqMk_mul, dqMk_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end FirstModeHelpers

/-- Vertical Darboux factor `(t^2 + 1)(b t - c - (c t + b) k) + ε(b t - c)(c t + b + (b t - c) k)`
appearing in the degree-six coupler motion of the second operation mode. -/
noncomputable def mode2DarbouxPoly (b c : ℝ) : Polynomial ℍ[ℝ[ε]] :=
  (X ^ 2 + 1) * (C (dqMk b 0 0 (-c) 0 0 0 0) * X + C (dqMk (-c) 0 0 (-b) 0 0 0 0)) +
    (C (dqMk b 0 0 0 0 0 0 0) * X - C (dqMk c 0 0 0 0 0 0 0)) *
      (C (dqMk 0 0 0 0 c 0 0 b) * X + C (dqMk 0 0 0 0 b 0 0 (-c)))

/-- Explicit definition of `mode2DarbouxPoly`. -/
theorem mode2DarbouxPoly_def (b c : ℝ) :
    mode2DarbouxPoly b c =
      (X ^ 2 + 1) * (C (dqMk b 0 0 (-c) 0 0 0 0) * X + C (dqMk (-c) 0 0 (-b) 0 0 0 0)) +
        (C (dqMk b 0 0 0 0 0 0 0) * X - C (dqMk c 0 0 0 0 0 0 0)) *
          (C (dqMk 0 0 0 0 c 0 0 b) * X + C (dqMk 0 0 0 0 b 0 0 (-c))) := by
  simp only [mode2DarbouxPoly]

@[simp, grind =] theorem evalPoly_mode2DarbouxPoly (b c t : ℝ) :
    evalPoly (mode2DarbouxPoly b c) t =
      dqMk ((t ^ 2 + 1) * (b * t - c)) 0 0 (-(t ^ 2 + 1) * (c * t + b))
        ((b * t - c) * (c * t + b)) 0 0 ((b * t - c) ^ 2) := by
  have h1 : (1 : ℍ[ℝ[ε]]) = dqMk 1 0 0 0 0 0 0 0 := by
    rw [← map_one (algebraMap ℝ ℍ[ℝ[ε]]), algebraMap_real_eq_dqMk]
  have hL1 : evalPoly ((Polynomial.X : Polynomial ℍ[ℝ[ε]]) ^ 2 + 1) t =
      dqMk (t ^ 2 + 1) 0 0 0 0 0 0 0 := by
    rw [evalPoly_add, evalPoly_X_sq_dq, evalPoly_one, h1, dqMk_add, dqMk_eq_iff]
    exact ⟨rfl, add_zero 0, add_zero 0, add_zero 0, add_zero 0, add_zero 0, add_zero 0, add_zero 0⟩
  have hL2 : evalPoly (C (dqMk b 0 0 (-c) 0 0 0 0) * X + C (dqMk (-c) 0 0 (-b) 0 0 0 0)) t =
      dqMk (b * t - c) 0 0 (-(c * t + b)) 0 0 0 0 := by
    rw [evalPoly_add, evalPoly_mul, evalPoly_C, evalPoly_C, evalPoly_X_dq, dqMk_mul, dqMk_add,
      dqMk_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hR1 : evalPoly (C (dqMk b 0 0 0 0 0 0 0) * X - C (dqMk c 0 0 0 0 0 0 0)) t =
      dqMk (b * t - c) 0 0 0 0 0 0 0 := by
    rw [evalPoly_sub, evalPoly_mul, evalPoly_C, evalPoly_C, evalPoly_X_dq, dqMk_mul, dqMk_sub,
      dqMk_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hR2 : evalPoly (C (dqMk 0 0 0 0 c 0 0 b) * X + C (dqMk 0 0 0 0 b 0 0 (-c))) t =
      dqMk 0 0 0 0 (c * t + b) 0 0 (b * t - c) := by
    rw [evalPoly_add, evalPoly_mul, evalPoly_C, evalPoly_C, evalPoly_X_dq, dqMk_mul, dqMk_add,
      dqMk_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  rw [mode2DarbouxPoly_def, evalPoly_add, evalPoly_mul, evalPoly_mul, hL1, hL2, hR1, hR2,
    dqMk_mul, dqMk_mul, dqMk_add, dqMk_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end Papers.arxiv_2307_16546
