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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Helpers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Shared `P₁ P₂ = T` and Coupler Dual Elimination Helpers

This module provides internal `P₁ * P₂ = T` evaluation and coupler dual elimination helpers
(`FirstModeHelpers`) used across Section 4.1 of Johannes Siegele and Martin Pfurner, *An
Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`).
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion

namespace FirstModeHelpers

theorem eval_P1Generic_mul_P2Generic {b c q₁ q₂ z₁ z₂ : ℝ}
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (t : ℝ) :
    evalPoly (P1GenericPoly b c q₁ q₂ z₁ z₂) t *
        evalPoly (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂)) t =
      evalPoly (TPoly b c q₁ q₂) t := by
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  have hq_ne : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := ne_of_gt hq_pos
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0 := by positivity
  have h4q' : 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := by linarith
  have hden : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := by
    have : 0 ≤ b ^ 2 + c ^ 2 := by positivity
    linarith
  rw [evalPoly_P1GenericPoly, evalPoly_P2GenericPoly, evalPoly_TPoly, z3Generic_def,
    y1Coeff_def, y2Coeff_def, dqMk_mul, dqMk_eq_iff]
  refine ⟨by field_simp [hden]; ring, by ring, by ring, by ring,
    by field_simp [hq_ne, h4q, h4q', hden, hgen]; ring,
    by field_simp [hq_ne, h4q, h4q', hden, hgen]; ring,
    by field_simp [hq_ne, h4q, h4q', hden, hgen]; ring,
    by field_simp [hq_ne, h4q, h4q', hden, hgen]; ring⟩

theorem y1Coeff_special {b c q₁ q₂ : ℝ} (hbc_ne : b ^ 2 + c ^ 2 ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) :
    y1Coeff b c q₁ q₂ = 2 * b * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2) := by
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) = b ^ 2 + c ^ 2 := by linarith
  rw [y1Coeff_def, h4q]; field_simp [hbc_ne]; linear_combination -q₁ * hspec

theorem y2Coeff_special {b c q₁ q₂ : ℝ} (hbc_ne : b ^ 2 + c ^ 2 ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) :
    y2Coeff b c q₁ q₂ = 2 * b * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2) := by
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) = b ^ 2 + c ^ 2 := by linarith
  rw [y2Coeff_def, h4q]; field_simp [hbc_ne]; linear_combination -q₂ * hspec

theorem eval_P1Special_mul_P2Special {b c q₁ q₂ z z₃ : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0) (t : ℝ) :
    evalPoly (P1SpecialPoly b c q₁ q₂ z z₃) t *
        evalPoly (P2SpecialPoly b c q₁ q₂
          (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃) t =
      evalPoly (TPoly b c q₁ q₂) t := by
  have hbc_ne : b ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos_of_or_ne_zero hbc)
  rw [evalPoly_P1SpecialPoly, evalPoly_P2SpecialPoly, evalPoly_TPoly, z1Special_def,
    z2Special_def, y1Coeff_special hbc_ne hspec, y2Coeff_special hbc_ne hspec,
    dqMk_mul, dqMk_eq_iff]
  refine ⟨by field_simp [hbc_ne]; linear_combination -(b ^ 2 + c ^ 2) * hspec,
    by field_simp [hbc_ne]; ring, by field_simp [hbc_ne]; ring,
    by field_simp [hbc_ne]; ring, by field_simp [hbc_ne]; ring,
    by field_simp [hbc_ne]; ring, by field_simp [hbc_ne]; ring,
    by field_simp [hbc_ne]; linear_combination -c * (b ^ 2 + c ^ 2) * hspec⟩

/-- Dual `ε i` coordinate of the unclosed coupler product
`evalPoly (TPoly b c q₁ q₂) v₁ * evalPoly (P3Poly b c q₁ q₂) v₃ * evalPoly (P4Poly q₁ q₂) v₄`. -/
noncomputable def coupDualI (b c q₁ q₂ v₁ v₃ v₄ : ℝ) : ℝ :=
  let y₁ := y1Coeff b c q₁ q₂
  let y₂ := y2Coeff b c q₁ q₂
  let t₁ := (2 * q₁ - y₁) * v₁ + y₂
  let t₂ := (2 * q₂ - y₂) * v₁ - y₁
  (t₁ * v₃ + t₂ + (v₁ ^ 2 + 1) * y₁) * v₄ +
    (t₁ - t₂ * v₃ - (v₁ ^ 2 + 1) * y₂) - (v₁ ^ 2 + 1) * (v₃ * q₁ - q₂)

theorem coupDualI_def (b c q₁ q₂ v₁ v₃ v₄ : ℝ) :
    coupDualI b c q₁ q₂ v₁ v₃ v₄ =
      let y₁ := y1Coeff b c q₁ q₂
      let y₂ := y2Coeff b c q₁ q₂
      let t₁ := (2 * q₁ - y₁) * v₁ + y₂
      let t₂ := (2 * q₂ - y₂) * v₁ - y₁
      (t₁ * v₃ + t₂ + (v₁ ^ 2 + 1) * y₁) * v₄ +
        (t₁ - t₂ * v₃ - (v₁ ^ 2 + 1) * y₂) - (v₁ ^ 2 + 1) * (v₃ * q₁ - q₂) := by
  simp only [coupDualI]

/-- Dual `ε j` coordinate of the unclosed coupler product
`evalPoly (TPoly b c q₁ q₂) v₁ * evalPoly (P3Poly b c q₁ q₂) v₃ * evalPoly (P4Poly q₁ q₂) v₄`. -/
noncomputable def coupDualJ (b c q₁ q₂ v₁ v₃ v₄ : ℝ) : ℝ :=
  let y₁ := y1Coeff b c q₁ q₂
  let y₂ := y2Coeff b c q₁ q₂
  let t₁ := (2 * q₁ - y₁) * v₁ + y₂
  let t₂ := (2 * q₂ - y₂) * v₁ - y₁
  (t₂ * v₃ - t₁ + (v₁ ^ 2 + 1) * y₂) * v₄ +
    (t₂ + t₁ * v₃ + (v₁ ^ 2 + 1) * y₁) - (v₁ ^ 2 + 1) * (v₃ * q₂ + q₁)

theorem coupDualJ_def (b c q₁ q₂ v₁ v₃ v₄ : ℝ) :
    coupDualJ b c q₁ q₂ v₁ v₃ v₄ =
      let y₁ := y1Coeff b c q₁ q₂
      let y₂ := y2Coeff b c q₁ q₂
      let t₁ := (2 * q₁ - y₁) * v₁ + y₂
      let t₂ := (2 * q₂ - y₂) * v₁ - y₁
      (t₂ * v₃ - t₁ + (v₁ ^ 2 + 1) * y₂) * v₄ +
        (t₂ + t₁ * v₃ + (v₁ ^ 2 + 1) * y₁) - (v₁ ^ 2 + 1) * (v₃ * q₂ + q₁) := by
  simp only [coupDualJ]

theorem eval_TPoly_mul_P3_mul_P4 (b c q₁ q₂ v₁ v₃ v₄ : ℝ) :
    evalPoly (TPoly b c q₁ q₂) v₁ * evalPoly (P3Poly b c q₁ q₂) v₃ *
        evalPoly (P4Poly q₁ q₂) v₄ =
      dqMk ((v₁ ^ 2 + 1) * (v₃ * v₄ + 1)) 0 0 ((v₁ ^ 2 + 1) * (v₄ - v₃))
        ((-b * v₁ + c) * (v₃ - v₄))
        (coupDualI b c q₁ q₂ v₁ v₃ v₄) (coupDualJ b c q₁ q₂ v₁ v₃ v₄)
        ((-b * v₁ + c) * (v₃ * v₄ + 1)) := by
  rw [evalPoly_TPoly, evalPoly_P3Poly, evalPoly_P4Poly, dqMk_mul, dqMk_mul, dqMk_eq_iff]
  simp only [coupDualI_def, coupDualJ_def]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem coupDual_rot_U {b c q₁ q₂ v₁ v₃ v₄ : ℝ} (h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0) :
    4 * (q₁ * coupDualI b c q₁ q₂ v₁ v₃ v₄ + q₂ * coupDualJ b c q₁ q₂ v₁ v₃ v₄) =
      ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) * v₄ -
        ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1) * v₃ := by
  have hq1 : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := fun h => h4q (by rw [h]; ring)
  have hq2 : q₂ ^ 2 + q₁ ^ 2 ≠ 0 := fun h => hq1 (by linarith)
  simp only [coupDualI_def, coupDualJ_def, y1Coeff_def, y2Coeff_def]
  field_simp [hq1, hq2]; ring

theorem coupDual_rot_V {b c q₁ q₂ v₁ v₃ v₄ : ℝ} (h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0) :
    4 * (-q₂ * coupDualI b c q₁ q₂ v₁ v₃ v₄ + q₁ * coupDualJ b c q₁ q₂ v₁ v₃ v₄) =
      ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * v₄ +
        ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1) := by
  have hq1 : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := fun h => h4q (by rw [h]; ring)
  have hq2 : q₂ ^ 2 + q₁ ^ 2 ≠ 0 := fun h => hq1 (by linarith)
  simp only [coupDualI_def, coupDualJ_def, y1Coeff_def, y2Coeff_def]
  field_simp [hq1, hq2]; ring

theorem dual_ij_eq_zero_of_rot {di dj τ : ℝ}
    (h1 : di * τ - dj = 0) (h2 : dj * τ + di = 0) : di = 0 ∧ dj = 0 := by
  have hdi0 : di = 0 := by
    have hsq_ij : (di ^ 2 + dj ^ 2) * (τ ^ 2 + 1) = 0 := by
      calc (di ^ 2 + dj ^ 2) * (τ ^ 2 + 1) = (di * τ - dj) ^ 2 + (dj * τ + di) ^ 2 := by ring
        _ = 0 := by rw [h1, h2]; ring
    have : (0 : ℝ) < τ ^ 2 + 1 := by positivity
    nlinarith [sq_nonneg di, sq_nonneg dj]
  exact ⟨hdi0, by linear_combination -h1 + τ * hdi0⟩

theorem coupDual_UV_eq_zero_of_T {b c q₁ q₂ v₁ v₃ v₄ τ s : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hC : FirstClosureCondition
      (evalPoly (TPoly b c q₁ q₂) v₁ * evalPoly (P3Poly b c q₁ q₂) v₃ *
        evalPoly (P4Poly q₁ q₂) v₄ * cJointElem τ s)) :
    (0 = ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) * v₄ -
        ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1) * v₃) ∧
      (0 = ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * v₄ +
        ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1)) := by
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0 := by positivity
  rw [eval_TPoly_mul_P3_mul_P4, cJointElem_eq_dqMk, dqMk_mul, firstClosureCondition_iff,
    fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk] at hC
  rcases hC with ⟨-, -, -, -, hdi, hdj, -⟩
  dsimp only at hdi hdj
  obtain ⟨hdi0, hdj0⟩ := dual_ij_eq_zero_of_rot
    (show coupDualI b c q₁ q₂ v₁ v₃ v₄ * τ - coupDualJ b c q₁ q₂ v₁ v₃ v₄ = 0 by
      linear_combination hdi)
    (show coupDualJ b c q₁ q₂ v₁ v₃ v₄ * τ + coupDualI b c q₁ q₂ v₁ v₃ v₄ = 0 by
      linear_combination hdj)
  have hU := coupDual_rot_U (b := b) (c := c) (v₁ := v₁) (v₃ := v₃) (v₄ := v₄) h4q
  have hV := coupDual_rot_V (b := b) (c := c) (v₁ := v₁) (v₃ := v₃) (v₄ := v₄) h4q
  rw [hdi0, hdj0] at hU hV
  simp only [mul_zero, add_zero] at hU hV
  exact ⟨hU, hV⟩

end FirstModeHelpers

end Papers.arxiv_2307_16546
