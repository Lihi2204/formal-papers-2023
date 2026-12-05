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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Elimination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Mode 1 (Initial Vertical Darboux Motion)

This module formalizes Mode 1 (`v₃ = v₁`) necessity and realization theorems in Section 4.1 of
Johannes Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*
(`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.firstClosure_mode1_v4_generic`,
  `Papers.arxiv_2307_16546.firstClosure_mode1_v4_special`
* `Papers.arxiv_2307_16546.firstMode_darboux_generic`,
  `Papers.arxiv_2307_16546.firstMode_darboux_special`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion FirstModeHelpers

/-! ### 5. First operation mode: initial vertical Darboux motion -/

private lemma mode1_v4_of_T {b c q₁ q₂ v₁ v₄ τ s : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hC : FirstClosureCondition
      (evalPoly (TPoly b c q₁ q₂) v₁ * evalPoly (P3Poly b c q₁ q₂) v₁ *
        evalPoly (P4Poly q₁ q₂) v₄ * cJointElem τ s)) :
    v₁ ≠ 0 ∧ v₄ = (v₁ ^ 2 - 1) / (2 * v₁) := by
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0 := by positivity
  obtain ⟨-, hV⟩ := coupDual_UV_eq_zero_of_T hq hC
  have hlin : 2 * v₁ * v₄ - (v₁ ^ 2 - 1) = 0 :=
    (mul_eq_zero.mp (show 4 * (q₁ ^ 2 + q₂ ^ 2) * (2 * v₁ * v₄ - (v₁ ^ 2 - 1)) = 0 by
      linear_combination hV)).resolve_left h4q
  have hv₁ : v₁ ≠ 0 := by intro hv0; rw [hv0] at hlin; norm_num at hlin
  exact ⟨hv₁, by rw [eq_div_iff (mul_ne_zero two_ne_zero hv₁)]; linarith⟩

/-- On the `v₃ = v₁` branch of the generic mechanism, closure forces `v₁ ≠ 0` and
`v₄ = (v₁ ^ 2 - 1) / (2 * v₁)`. -/
theorem firstClosure_mode1_v4_generic {b c q₁ q₂ z₁ z₂ v₁ v₂ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0)
    (hC : FirstClosureCondition
      (chainEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
        (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₁ v₄ τ s)) :
    v₁ ≠ 0 ∧ v₄ = (v₁ ^ 2 - 1) / (2 * v₁) := by
  obtain ⟨rfl, -, -, -, -⟩ := firstClosure_elimination_generic hbc hq hgen hC
  rw [chainEval_def, couplerEval_def, eval_P1Generic_mul_P2Generic hq hgen v₁] at hC
  exact mode1_v4_of_T hq hC

/-- On the `v₃ = v₁` branch of the special mechanism, closure forces `v₁ ≠ 0` and
`v₄ = (v₁ ^ 2 - 1) / (2 * v₁)`. -/
theorem firstClosure_mode1_v4_special {b c q₁ q₂ z z₃ v₁ v₂ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0)
    (hC : FirstClosureCondition
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂
          (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₁ v₄ τ s)) :
    v₁ ≠ 0 ∧ v₄ = (v₁ ^ 2 - 1) / (2 * v₁) := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hq : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; linarith
  obtain ⟨rfl, -, -, -, -⟩ := firstClosure_elimination_special hbc hspec hC
  rw [chainEval_def, couplerEval_def, eval_P1Special_mul_P2Special hbc hspec v₁] at hC
  exact mode1_v4_of_T hq hC

private lemma mode1_darboux_of_T {b c q₁ q₂ v₁ : ℝ} {P₁ P₂ : Polynomial ℍ[ℝ[ε]]}
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hprod : evalPoly P₁ v₁ * evalPoly P₂ v₁ = evalPoly (TPoly b c q₁ q₂) v₁) :
    v₁ ≠ (v₁ ^ 2 - 1) / (2 * v₁) ∧
      FirstClosureCondition
        (chainEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁
          ((v₁ ^ 2 - 1) / (2 * v₁))
          (-(v₁ * ((v₁ ^ 2 - 1) / (2 * v₁)) + 1) / (v₁ - (v₁ ^ 2 - 1) / (2 * v₁)))
          (-(b * v₁ - c) / (v₁ ^ 2 + 1))) ∧
      couplerEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ ((v₁ ^ 2 - 1) / (2 * v₁)) =
        ((v₁ ^ 2 + 1) / (2 * v₁)) • evalPoly (verticalDarbouxPoly b c) v₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        studyActAffine
          (couplerEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
            v₁ v₁ v₁ ((v₁ ^ 2 - 1) / (2 * v₁))) x =
          studyActAffine (evalPoly (verticalDarbouxPoly b c) v₁) x := by
  set v₄ := (v₁ ^ 2 - 1) / (2 * v₁)
  set τ := -(v₁ * v₄ + 1) / (v₁ - v₄)
  set s := -(b * v₁ - c) / (v₁ ^ 2 + 1)
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0 := by positivity
  have hv1_ne : v₁ ^ 2 + 1 ≠ 0 := by positivity
  have h2v1 : 2 * v₁ ≠ 0 := mul_ne_zero two_ne_zero hv₁
  have hdiff : v₁ - v₄ = (v₁ ^ 2 + 1) / (2 * v₁) := by simp only [v₄]; field_simp [h2v1]; ring
  have hv14 : v₁ ≠ v₄ := sub_ne_zero.mp (by rw [hdiff]; exact div_ne_zero hv1_ne h2v1)
  have hcoup : couplerEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄ =
      ((v₁ ^ 2 + 1) / (2 * v₁)) • evalPoly (verticalDarbouxPoly b c) v₁ := by
    rw [couplerEval_def, hprod, eval_TPoly_mul_P3_mul_P4, evalPoly_verticalDarbouxPoly,
      dqMk_smul, dqMk_eq_iff]
    simp only [coupDualI_def, coupDualJ_def, y1Coeff_def, y2Coeff_def, v₄]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [h4q, h2v1] <;> ring
  have hC : FirstClosureCondition
      (chainEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄ τ s) := by
    rw [chainEval_def, hcoup, evalPoly_verticalDarbouxPoly, cJointElem_eq_dqMk, dqMk_smul,
      dqMk_mul, firstClosureCondition_iff_exists_algebraMap]
    refine ⟨-((v₁ ^ 2 + 1) ^ 3) / (2 * v₁), ?_⟩
    rw [algebraMap_real_eq_dqMk, dqMk_eq_iff]
    simp only [τ, s, hdiff, v₄]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [h2v1, hv1_ne] <;> ring
  exact ⟨hv14, hC, hcoup, fun x => by
    rw [hcoup]; exact studyActAffine_smul_of_ne_zero (div_ne_zero hv1_ne h2v1) _ x⟩

/-- First operation mode in the generic case `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0`: setting
`v₂ = v₁`, `v₃ = v₁`, `v₄ = (v₁^2 - 1) / (2 v₁)`, `τ = -(v₁ v₄ + 1) / (v₁ - v₄)`, and
`s = -(b v₁ - c) / (v₁^2 + 1)` closes the 4RC chain and realizes `verticalDarbouxPoly b c`. -/
theorem firstMode_darboux_generic {b c q₁ q₂ z₁ z₂ v₁ : ℝ}
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (hv₁ : v₁ ≠ 0) :
    let v₄ := (v₁ ^ 2 - 1) / (2 * v₁)
    let τ := -(v₁ * v₄ + 1) / (v₁ - v₄); let s := -(b * v₁ - c) / (v₁ ^ 2 + 1)
    v₁ ≠ v₄ ∧
      FirstClosureCondition
        (chainEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
          (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄ τ s) ∧
      couplerEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
          (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄ =
        ((v₁ ^ 2 + 1) / (2 * v₁)) • evalPoly (verticalDarbouxPoly b c) v₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        studyActAffine
          (couplerEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
            (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄) x =
          studyActAffine (evalPoly (verticalDarbouxPoly b c) v₁) x :=
  mode1_darboux_of_T hq hv₁ (eval_P1Generic_mul_P2Generic hq hgen v₁)

/-- First operation mode in the special case `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`: setting
`v₂ = v₁`, `v₃ = v₁`, `v₄ = (v₁^2 - 1) / (2 v₁)`, `τ = -(v₁ v₄ + 1) / (v₁ - v₄)`, and
`s = -(b v₁ - c) / (v₁^2 + 1)` closes the 4RC chain and realizes `verticalDarbouxPoly b c`. -/
theorem firstMode_darboux_special {b c q₁ q₂ z z₃ v₁ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (hv₁ : v₁ ≠ 0) :
    let v₄ := (v₁ ^ 2 - 1) / (2 * v₁)
    let τ := -(v₁ * v₄ + 1) / (v₁ - v₄); let s := -(b * v₁ - c) / (v₁ ^ 2 + 1)
    v₁ ≠ v₄ ∧
      FirstClosureCondition
        (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂
            (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄ τ s) ∧
      couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
          (P2SpecialPoly b c q₁ q₂
            (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
          (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄ =
        ((v₁ ^ 2 + 1) / (2 * v₁)) • evalPoly (verticalDarbouxPoly b c) v₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        studyActAffine
          (couplerEval (P1SpecialPoly b c q₁ q₂ z z₃)
            (P2SpecialPoly b c q₁ q₂
              (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
            (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₁ v₁ v₄) x =
          studyActAffine (evalPoly (verticalDarbouxPoly b c) v₁) x := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hq : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; linarith
  exact mode1_darboux_of_T hq hv₁ (eval_P1Special_mul_P2Special hbc hspec v₁)

end Papers.arxiv_2307_16546
