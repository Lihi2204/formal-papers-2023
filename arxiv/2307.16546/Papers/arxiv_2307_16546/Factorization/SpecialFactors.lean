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

public import Papers.arxiv_2307_16546.Factorization.GenericFactors
import Mathlib.Tactic.LinearCombination

/-!
# Special Five-Factor Decomposition and Infinitely Many Three-Factor Decompositions

This module formalizes the special-case splitting `P₁ * P₂ = T` and five-factor decomposition
`(X^2 + 1) * verticalDarbouxPoly b c = P₁ * P₂ * P₃ * P₄^2` when
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`, the `z1SpecialPaper`/`z2SpecialPaper` discrepancy witness, and
the infinitely many three-factor motion factorizations of `QPoly` from Section 3.1 of Johannes
Siegele and Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.normSq_vec_P2SpecialPoly_eq_one`,
  `Papers.arxiv_2307_16546.normSq_vec_P1SpecialPoly_eq_one`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_P2SpecialPoly_iff`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_P2SpecialPoly`,
  `Papers.arxiv_2307_16546.isMotionPolynomial_P1SpecialPoly`,
  `Papers.arxiv_2307_16546.P1SpecialPoly_mul_P2SpecialPoly`,
  `Papers.arxiv_2307_16546.verticalDarbouxPoly_five_factor_special`,
  `Papers.arxiv_2307_16546.P1SpecialPoly_erratum_counterexample`,
  `Papers.arxiv_2307_16546.QPoly_non_vertical_three_factors`

## Formalization notes

* `4rc.tex:313,317`: `z1SpecialPaper` and `z2SpecialPaper` (`[z₁, z₂] = z [b q₂ + c q₁,
  -b q₁ + c q₂]`) have the opposite sign in `z` relative to `P1SpecialPoly` (`4rc.tex:317`),
  witnessed by `P1SpecialPoly_erratum_counterexample`; `z1Special` and `z2Special` negate `z` so
  that `P1SpecialPoly * P2SpecialPoly = TPoly` holds (`P1SpecialPoly_mul_P2SpecialPoly`).
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion PaperLib.Quaternion FacHelpers

/-! ### 5b. Special revolute factorization `(P₁, P₂)` splitting `T` and 3-factor family -/

/-- Unit primal direction of `P2SpecialPoly` in the special case `q₁ ≠ 0 ∨ q₂ ≠ 0` and
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`, confirming that `P2SpecialPoly` parametrizes a revolute
joint. -/
theorem normSq_vec_P2SpecialPoly_eq_one {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (z₁ z₂ z₃ : ℝ) :
    let p := (Quaternion.dualNumberEquiv (evalPoly (P2SpecialPoly b c q₁ q₂ z₁ z₂ z₃) 0)).fst
    p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := by linarith
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := hbc_pos.ne'
  dsimp only
  simp only [evalPoly_P2SpecialPoly, fst_dualNumberEquiv_dqMk]
  field_simp [hbc_ne]
  linear_combination -(b ^ 2 + c ^ 2) * hspec

/-- Unit primal direction of `P1SpecialPoly` in the special case `q₁ ≠ 0 ∨ q₂ ≠ 0` and
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`, confirming that `P1SpecialPoly` parametrizes a revolute
joint. -/
theorem normSq_vec_P1SpecialPoly_eq_one {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (z z₃ : ℝ) :
    let p := (Quaternion.dualNumberEquiv (evalPoly (P1SpecialPoly b c q₁ q₂ z z₃) 0)).fst
    p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := by linarith
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := hbc_pos.ne'
  dsimp only
  simp only [evalPoly_P1SpecialPoly, fst_dualNumberEquiv_dqMk]
  field_simp [hbc_ne]
  linear_combination -(b ^ 2 + c ^ 2) * hspec

/-- In the special case `q₁ ≠ 0 ∨ q₂ ≠ 0` and `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`,
`P2SpecialPoly b c q₁ q₂ z₁ z₂ z₃` is a motion polynomial (for arbitrary `z₃ : ℝ`) if and only if
`[z₁, z₂] = [z1Special b c q₁ q₂ z, z2Special b c q₁ q₂ z]` for some `z : ℝ`. -/
theorem isMotionPolynomial_P2SpecialPoly_iff {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (z₁ z₂ z₃ : ℝ) :
    IsMotionPolynomial (P2SpecialPoly b c q₁ q₂ z₁ z₂ z₃) ↔
      ∃ z : ℝ, z₁ = z1Special b c q₁ q₂ z ∧ z₂ = z2Special b c q₁ q₂ z := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := hS_pos.ne'
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := by linarith
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := hbc_pos.ne'
  rw [P2SpecialPoly_eq_X_sub_C, isMotionPolynomial_X_sub_C_dqMk_zero_iff, zero_mul, add_zero]
  constructor
  · intro horth
    have hlin : (b * q₁ - c * q₂) * z₁ + (b * q₂ + c * q₁) * z₂ = 0 := by
      field_simp [hbc_ne] at horth
      linarith
    refine ⟨-((b * q₂ + c * q₁) * z₁ + (-b * q₁ + c * q₂) * z₂) /
        ((b ^ 2 + c ^ 2) * (q₁ ^ 2 + q₂ ^ 2)), ?_, ?_⟩
    · rw [z1Special_def]
      field_simp [hbc_ne, hS]
      linear_combination (b * q₁ - c * q₂) * hlin
    · rw [z2Special_def]
      field_simp [hbc_ne, hS]
      linear_combination (b * q₂ + c * q₁) * hlin
  · rintro ⟨z, rfl, rfl⟩
    rw [z1Special_def, z2Special_def]
    field_simp [hbc_ne]
    ring

/-- `P2SpecialPoly` with `z₁ = z1Special b c q₁ q₂ z` and `z₂ = z2Special b c q₁ q₂ z` is a motion
polynomial in the special case `q₁ ≠ 0 ∨ q₂ ≠ 0` and `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`. -/
theorem isMotionPolynomial_P2SpecialPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (z z₃ : ℝ) :
    IsMotionPolynomial
      (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃) :=
  (isMotionPolynomial_P2SpecialPoly_iff hq hspec _ _ z₃).mpr ⟨z, rfl, rfl⟩

/-- `P1SpecialPoly b c q₁ q₂ z z₃` is a motion polynomial in the special case `q₁ ≠ 0 ∨ q₂ ≠ 0`
and `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`. -/
theorem isMotionPolynomial_P1SpecialPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (z z₃ : ℝ) :
    IsMotionPolynomial (P1SpecialPoly b c q₁ q₂ z z₃) := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := by linarith [sq_sum_pos_of_ne_zero hq]
  rw [P1SpecialPoly_eq_X_sub_C, isMotionPolynomial_X_sub_C_dqMk_zero_iff, zero_mul, add_zero]
  field_simp [hbc_pos.ne']
  ring

/-- Special-case splitting `P1SpecialPoly * P2SpecialPoly = TPoly` when `q₁ ≠ 0 ∨ q₂ ≠ 0` and
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`. -/
theorem P1SpecialPoly_mul_P2SpecialPoly {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (z z₃ : ℝ) :
    P1SpecialPoly b c q₁ q₂ z z₃ *
      P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃ =
      TPoly b c q₁ q₂ := by
  have hS_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_sum_pos_of_ne_zero hq
  have hS : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := hS_pos.ne'
  have hbc_eq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2) := by linarith
  apply poly_dualQuat_eq_of_evalPoly_eq
  intro t
  rw [evalPoly_mul, evalPoly_P1SpecialPoly, evalPoly_P2SpecialPoly, evalPoly_TPoly,
    z1Special_def, z2Special_def, y1Coeff_def, y2Coeff_def, hbc_eq, dqMk_mul, dqMk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc _ = (t ^ 2 + 1) + (1 / (4 * (q₁ ^ 2 + q₂ ^ 2))) *
            (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) := by
          field_simp [hS]; ring
      _ = t ^ 2 + 1 := by rw [hspec, mul_zero, add_zero]
  · ring
  · ring
  · ring
  · field_simp [hS]; ring
  · calc _ = ((2 * q₁ - (b ^ 2 * q₁ - 2 * b * c * q₂ - c ^ 2 * q₁ + 4 * q₁ ^ 3 +
              4 * q₁ * q₂ ^ 2) / (4 * (q₁ ^ 2 + q₂ ^ 2))) * t +
            (b ^ 2 * q₂ + 2 * b * c * q₁ - c ^ 2 * q₂ + 4 * q₁ ^ 2 * q₂ +
              4 * q₂ ^ 3) / (4 * (q₁ ^ 2 + q₂ ^ 2))) +
            ((q₁ * t + q₂) / (4 * (q₁ ^ 2 + q₂ ^ 2))) *
              (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) := by
          field_simp [hS]; ring
      _ = _ := by rw [hspec, mul_zero, add_zero]
  · calc _ = ((2 * q₂ - (b ^ 2 * q₂ + 2 * b * c * q₁ - c ^ 2 * q₂ + 4 * q₁ ^ 2 * q₂ +
              4 * q₂ ^ 3) / (4 * (q₁ ^ 2 + q₂ ^ 2))) * t -
            (b ^ 2 * q₁ - 2 * b * c * q₂ - c ^ 2 * q₁ + 4 * q₁ ^ 3 +
              4 * q₁ * q₂ ^ 2) / (4 * (q₁ ^ 2 + q₂ ^ 2))) +
            ((q₂ * t - q₁) / (4 * (q₁ ^ 2 + q₂ ^ 2))) *
              (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) := by
          field_simp [hS]; ring
      _ = _ := by rw [hspec, mul_zero, add_zero]
  · calc _ = (-b * t + c) + (c / (4 * (q₁ ^ 2 + q₂ ^ 2))) *
            (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) := by
          field_simp [hS]; ring
      _ = -b * t + c := by rw [hspec, mul_zero, add_zero]

/-- Full five-factor decomposition `(X^2 + 1) * M = P₁ P₂ P₃ P₄^2` in the special case
`q₁ ≠ 0 ∨ q₂ ≠ 0` and `b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`. -/
theorem verticalDarbouxPoly_five_factor_special {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (z z₃ : ℝ) :
    ((Polynomial.X ^ 2 + 1).map (algebraMap ℝ ℍ[ℝ[ε]])) * verticalDarbouxPoly b c =
      P1SpecialPoly b c q₁ q₂ z z₃ *
        P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃ *
        P3Poly b c q₁ q₂ * P4Poly q₁ q₂ ^ 2 := by
  rw [mul_P4Poly_sq_eq b c q₁ q₂, QPoly_eq_TPoly_mul_P3Poly hq,
    ← P1SpecialPoly_mul_P2SpecialPoly hq hspec z z₃]

/-- Discrepancy witness for `z1SpecialPaper` and `z2SpecialPaper`: at the valid special-case
parameters `b = 3, c = 4, q₁ = 3 / 2, q₂ = 2, z = 1, z₃ = 5` (satisfying
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`), combining `z1SpecialPaper`/`z2SpecialPaper` with
`P1SpecialPoly` fails `P₁ * P₂ = TPoly`. -/
theorem P1SpecialPoly_erratum_counterexample :
    (3 : ℝ) ^ 2 + 4 ^ 2 - 4 * (3 / 2 : ℝ) ^ 2 - 4 * 2 ^ 2 = 0 ∧
    P1SpecialPoly 3 4 (3 / 2) 2 1 5 *
      P2SpecialPoly 3 4 (3 / 2) 2
        (z1SpecialPaper 3 4 (3 / 2) 2 1) (z2SpecialPaper 3 4 (3 / 2) 2 1) 5 ≠
      TPoly 3 4 (3 / 2) 2 := by
  refine ⟨by norm_num, ?_⟩
  intro hEq
  have he := congrArg (fun P ↦ evalPoly P 1) hEq
  simp only [evalPoly_mul, evalPoly_P1SpecialPoly, evalPoly_P2SpecialPoly, evalPoly_TPoly,
    z1SpecialPaper_def, z2SpecialPaper_def, y1Coeff_def, y2Coeff_def, dqMk_mul, dqMk_eq_iff] at he
  norm_num at he

/-- Whenever `q₁ ≠ 0 ∨ q₂ ≠ 0`, the degree-3 Darboux quotient `QPoly b c q₁ q₂` admits infinitely
many factorizations into three linear motion polynomials (`P₁(u) * P₂(u) * P3Poly b c q₁ q₂` with
an injective `ℝ`-indexed family `u ↦ (P₁(u), P₂(u))`). -/
theorem QPoly_non_vertical_three_factors {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    ∃ f : ℝ → Polynomial ℍ[ℝ[ε]] × Polynomial ℍ[ℝ[ε]],
      Function.Injective f ∧
      ∀ u : ℝ,
        IsMotionPolynomial (f u).1 ∧
        IsMotionPolynomial (f u).2 ∧
        IsMotionPolynomial (P3Poly b c q₁ q₂) ∧
        (f u).1.degree ≤ 1 ∧
        (f u).2.degree ≤ 1 ∧
        (P3Poly b c q₁ q₂).degree ≤ 1 ∧
        QPoly b c q₁ q₂ = (f u).1 * (f u).2 * P3Poly b c q₁ q₂ := by
  by_cases hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0
  · refine ⟨fun u ↦
      (P1SpecialPoly b c q₁ q₂ 0 u,
        P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ 0) (z2Special b c q₁ q₂ 0) u), ?_, ?_⟩
    · intro u₁ u₂ hu
      have he := congrArg
        (fun p : Polynomial ℍ[ℝ[ε]] × Polynomial ℍ[ℝ[ε]] ↦
          (Quaternion.dualNumberEquiv (evalPoly p.2 0)).snd.imK) hu
      simp only [evalPoly_P2SpecialPoly, snd_dualNumberEquiv_dqMk] at he
      linarith
    · intro u
      refine ⟨isMotionPolynomial_P1SpecialPoly hq hgen 0 u,
        isMotionPolynomial_P2SpecialPoly hq hgen 0 u,
        isMotionPolynomial_P3Poly hq,
        degree_P1SpecialPoly_le b c q₁ q₂ 0 u,
        degree_P2SpecialPoly_le b c q₁ q₂ _ _ u,
        degree_P3Poly_le b c q₁ q₂, ?_⟩
      rw [QPoly_eq_TPoly_mul_P3Poly hq, P1SpecialPoly_mul_P2SpecialPoly hq hgen 0 u]
  · refine ⟨fun u ↦
      (P1GenericPoly b c q₁ q₂ u 0,
        P2GenericPoly b c q₁ q₂ u 0 (z3Generic b c q₁ q₂ u 0)), ?_, ?_⟩
    · intro u₁ u₂ hu
      have he := congrArg
        (fun p : Polynomial ℍ[ℝ[ε]] × Polynomial ℍ[ℝ[ε]] ↦
          (Quaternion.dualNumberEquiv (evalPoly p.2 0)).snd.imI) hu
      simp only [evalPoly_P2GenericPoly, snd_dualNumberEquiv_dqMk] at he
      linarith
    · intro u
      refine ⟨isMotionPolynomial_P1GenericPoly hq hgen u 0,
        isMotionPolynomial_P2GenericPoly hq hgen u 0,
        isMotionPolynomial_P3Poly hq,
        degree_P1GenericPoly_le b c q₁ q₂ u 0,
        degree_P2GenericPoly_le b c q₁ q₂ u 0 _,
        degree_P3Poly_le b c q₁ q₂, ?_⟩
      rw [QPoly_eq_TPoly_mul_P3Poly hq, P1GenericPoly_mul_P2GenericPoly hq hgen u 0]

end Papers.arxiv_2307_16546
