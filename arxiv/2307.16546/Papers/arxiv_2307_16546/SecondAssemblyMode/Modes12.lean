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


public import Papers.arxiv_2307_16546.SecondAssemblyMode.SpecialElimination

/-!
# Second Assembly Mode: Quadratic Analysis of Operation Modes 1 and 2

This module formalizes the quadratic characterization, radical root formulas, and complex-root
obstruction for operation modes 1 and 2 (`v₄ = c / b`) in Section 4.2 of Johannes Siegele and
Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`).

## Main declarations

* `Papers.arxiv_2307_16546.secondClosure_mode12_iff`,
  `Papers.arxiv_2307_16546.secondClosure_mode12_quadratic_roots`,
  `Papers.arxiv_2307_16546.secondClosure_mode12_of_sqrt`,
  `Papers.arxiv_2307_16546.secondClosure_mode12_no_real_of_disc_neg`
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber

/-! ### 5. Operation modes 1 and 2 (`v₄ = c / b`) and vertical-axis circular coupler motion -/

theorem specialDualRePoly_mode12 {b : ℝ} (hb : b ≠ 0) (c z₃ v₁ v₃ : ℝ) :
    specialDualRePoly b c z₃ v₁ v₃ (c / b) =
      ((b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1) / (2 * b ^ 2)) *
        ((b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃)) := by
  simp only [specialDualRePoly_def]
  field_simp [hb]
  ring

/-- Quadratic characterization of operation modes 1 and 2 (`v₄ = c / b`): closure holds if and
only if `(b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0`. -/
theorem secondClosure_mode12_iff (b c q₁ q₂ z z₃ v₁ v₃ : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hb : b ≠ 0)
    (hv₁ : v₁ ≠ 0)
    (hv₃₄ : v₃ * (c / b) + 1 ≠ 0) :
    SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
        v₁ (-1 / v₁) v₃ (c / b) (secondModeTau v₃ (c / b)) (secondModeS b c z v₁)) ↔
      (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0 := by
  rcases special_circle_unit hq hbcq with ⟨_, hS_pos, _⟩
  rw [special_chain_iff_core z z₃ v₁ (-1 / v₁) v₃ (c / b) (secondModeTau v₃ (c / b))
    (secondModeS b c z v₁) hq hbcq, specialDualRePoly_mode12 hb]
  have heq2 : (b * (c / b) - c) * (v₃ ^ 2 - 2 * v₃ * (c / b) - 1) = 0 := by
    have : b * (c / b) - c = 0 := by field_simp [hb]; ring
    rw [this, zero_mul]
  have hpref : (b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1) / (2 * b ^ 2) ≠ 0 := by positivity
  constructor
  · rintro ⟨_, _, _, _, _, _, hq0⟩
    exact (mul_eq_zero.mp hq0).resolve_left hpref
  · intro hq0
    exact ⟨hv₁, rfl, hv₃₄, rfl, rfl, heq2, mul_eq_zero_of_right _ hq0⟩

/-- Equivalence between the quadratic equation `(b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ +
(3 * b - 2 * z₃) = 0` (when `b - 2 * z₃ ≠ 0`) and the radical root formula involving
`Real.sqrt (secondModeDisc b c z₃)`. -/
theorem secondClosure_mode12_quadratic_roots (b c z₃ v₁ : ℝ) (hbz : b - 2 * z₃ ≠ 0) :
    (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0 ↔
      0 ≤ secondModeDisc b c z₃ ∧
        (v₁ = (-c + Real.sqrt (secondModeDisc b c z₃)) / (b - 2 * z₃) ∨
          v₁ = (-c - Real.sqrt (secondModeDisc b c z₃)) / (b - 2 * z₃)) := by
  have hcomp : ((b - 2 * z₃) * v₁ + c) ^ 2 - secondModeDisc b c z₃ =
      (b - 2 * z₃) * ((b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃)) := by
    rw [secondModeDisc_def]; ring
  constructor
  · intro hq
    have hsq : ((b - 2 * z₃) * v₁ + c) ^ 2 = secondModeDisc b c z₃ := by
      linear_combination hcomp + (b - 2 * z₃) * hq
    have hdisc : 0 ≤ secondModeDisc b c z₃ := by rw [← hsq]; positivity
    refine ⟨hdisc, ?_⟩
    have hsq_rt : ((b - 2 * z₃) * v₁ + c) ^ 2 = (Real.sqrt (secondModeDisc b c z₃)) ^ 2 := by
      rw [Real.sq_sqrt hdisc, hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_rt with hpos | hneg
    · left; field_simp [hbz]; linarith
    · right; field_simp [hbz]; linarith
  · rintro ⟨hdisc, hpos | hneg⟩
    · have h1 : (b - 2 * z₃) * v₁ + c = Real.sqrt (secondModeDisc b c z₃) := by
        rw [hpos]; field_simp [hbz]; ring
      have hsq : ((b - 2 * z₃) * v₁ + c) ^ 2 - secondModeDisc b c z₃ = 0 := by
        rw [h1, Real.sq_sqrt hdisc, sub_self]
      rw [hcomp] at hsq
      exact (mul_eq_zero.mp hsq).resolve_left hbz
    · have h1 : (b - 2 * z₃) * v₁ + c = -Real.sqrt (secondModeDisc b c z₃) := by
        rw [hneg]; field_simp [hbz]; ring
      have hsq : ((b - 2 * z₃) * v₁ + c) ^ 2 - secondModeDisc b c z₃ = 0 := by
        rw [h1, neg_sq, Real.sq_sqrt hdisc, sub_self]
      rw [hcomp] at hsq
      exact (mul_eq_zero.mp hsq).resolve_left hbz

/-- Radical-root closure theorem for operation modes 1 and 2: for any square root `r` satisfying
`r ^ 2 = secondModeDisc b c z₃` (`r = ±Real.sqrt (secondModeDisc b c z₃)`), setting
`v₁ = (-c + r) / (b - 2 * z₃)`, `v₂ = -1 / v₁`, `v₄ = c / b`, `τ = secondModeTau v₃ (c / b)`,
and `s = secondModeS b c z v₁` satisfies `SecondClosureCondition`. -/
theorem secondClosure_mode12_of_sqrt (b c q₁ q₂ z z₃ r v₃ : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hb : b ≠ 0)
    (hbz : b - 2 * z₃ ≠ 0)
    (hr : r ^ 2 = secondModeDisc b c z₃)
    (hv₁ : (-c + r) / (b - 2 * z₃) ≠ 0)
    (hv₃₄ : v₃ * (c / b) + 1 ≠ 0) :
    let v₁ := (-c + r) / (b - 2 * z₃)
    SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
        v₁ (-1 / v₁) v₃ (c / b) (secondModeTau v₃ (c / b)) (secondModeS b c z v₁)) := by
  dsimp only
  rw [secondClosure_mode12_iff b c q₁ q₂ z z₃ ((-c + r) / (b - 2 * z₃)) v₃ hq hbcq hb hv₁ hv₃₄]
  have hr' : r ^ 2 = -3 * b ^ 2 + 8 * b * z₃ + c ^ 2 - 4 * z₃ ^ 2 := by
    rwa [secondModeDisc_def] at hr
  field_simp [hbz]
  linear_combination hr'

/-- When `secondModeDisc b c z₃ < 0` and `b ≠ 0`, operation modes 1 and 2 (`v₄ = c / b`) admit
no real solutions `(v₁, v₂, v₃, τ, s)` to `SecondClosureCondition`. -/
theorem secondClosure_mode12_no_real_of_disc_neg (b c q₁ q₂ z z₃ v₁ v₂ v₃ τ s : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hbcq : b ^ 2 + c ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2))
    (hb : b ≠ 0)
    (hdisc : secondModeDisc b c z₃ < 0) :
    ¬ SecondClosureCondition b c q₁ q₂
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂ (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂)
        v₁ v₂ v₃ (c / b) τ s) := by
  intro hC
  rcases special_circle_unit hq hbcq with ⟨_, hS_pos, _⟩
  rcases (special_chain_iff_core z z₃ v₁ v₂ v₃ (c / b) τ s hq hbcq).mp hC with
    ⟨_, _, _, _, _, _, hd0⟩
  rw [specialDualRePoly_mode12 hb] at hd0
  have hpref : (b ^ 2 + c ^ 2) * (v₃ ^ 2 + 1) / (2 * b ^ 2) ≠ 0 := by positivity
  have hq0 : (b - 2 * z₃) * v₁ ^ 2 + 2 * c * v₁ + (3 * b - 2 * z₃) = 0 :=
    (mul_eq_zero.mp hd0).resolve_left hpref
  have hbz : b - 2 * z₃ ≠ 0 := by
    intro hbz0
    have hdisc_eq : secondModeDisc b c z₃ = c ^ 2 - (b - 2 * z₃) * (3 * b - 2 * z₃) := by
      rw [secondModeDisc_def]; ring
    rw [hdisc_eq, hbz0, zero_mul, sub_zero] at hdisc
    linarith [sq_nonneg c]
  have hdisc_nonneg := (secondClosure_mode12_quadratic_roots b c z₃ v₁ hbz).mp hq0 |>.1
  linarith

end Papers.arxiv_2307_16546
