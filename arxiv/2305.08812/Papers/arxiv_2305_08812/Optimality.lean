module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Strauss, Stefan Mitsch, "Slow Down,
   Move Over: A Case Study in Formal Verification, Refinement, and Testing of the
   Responsibility-Sensitive Safety Model for Self-Driving Cars", arXiv:2305.08812,
   https://arxiv.org/abs/2305.08812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08812.RSSModels

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Longitudinal Optimality of the Responsibility-Sensitive Safety (RSS) Safe Distances

This module formalizes Theorems 3 and 4 of Megan Strauss and Stefan Mitsch (`arXiv:2305.08812`,
Section 3.3, Model 2 `model:minDistSame`):

- **Model 2 precondition consistency (`minDist_literal_init_unsatisfiable`)**: literally
  conjoining Model 1's initial safe-distance inequality with Model 2's `ε > 0 ∧ safeDist - ε =
  x₂ - x₁` is unsatisfiable.
- **Theorem 3 (Same Longitudinal Optimality)**:
  - Compiling counterexamples to literal Eq. (1) (`same_longitudinal_optimality_literal_eq1_false`),
    literal Eq. (3) (`same_longitudinal_optimality_literal_eq3_false`), and Model 2's single-ODE
    `worst case` phase when `0 < v₂ < ρ · a_maxBrake`
    (`same_longitudinal_optimality_single_ode_false`).
  - Sharp repaired Theorem 3 for Model 2 under `v₂ = 0 ∨ ρ · a_maxBrake ≤ v₂`
    (`same_longitudinal_optimality`).
  - Unconditional physical minimality of `safeDist_s` for all `v₁ ≥ 0, v₂ ≥ 0` when the
    worst-case phase allows car 2 to stop and switch to `a₂ = 0` within `[0, ρ]`
    (`same_longitudinal_optimality_unconditional`).
- **Theorem 4 (Opposite Longitudinal Optimality)**:
  - Unconditional optimality for repaired `safeDist_o` (`opp_longitudinal_optimality`) and
    also for literal Eq. (5) (`opp_longitudinal_optimality_literal_eq5`).

## Main results

- `Papers.arxiv_2305_08812.minDist_literal_init_unsatisfiable`
- `Papers.arxiv_2305_08812.same_longitudinal_optimality`
- `Papers.arxiv_2305_08812.same_longitudinal_optimality_unconditional`
- `Papers.arxiv_2305_08812.same_longitudinal_optimality_literal_eq1_false`
- `Papers.arxiv_2305_08812.same_longitudinal_optimality_literal_eq3_false`
- `Papers.arxiv_2305_08812.same_longitudinal_optimality_single_ode_false`
- `Papers.arxiv_2305_08812.opp_longitudinal_optimality`
- `Papers.arxiv_2305_08812.opp_longitudinal_optimality_literal_eq5`
-/

public section

namespace Papers.arxiv_2305_08812

section Model2Precondition

/-- Literally conjoining Model 1's initial safe-distance inequality (`safeDist ≤ x₂ - x₁`, or
literal Model 1's `x₁ ≤ x₂ ∧ safeDist ≤ x₁ - x₂` when `0 ≤ safeDist`) with Model 2's
`ε > 0 ∧ safeDist - ε = x₂ - x₁` is unsatisfiable. -/
theorem minDist_literal_init_unsatisfiable (safeDist : Term RSSVar) (edc : Formula RSSVar)
    (ω : State RSSVar) :
    (¬ evalFormula (.and (safetyInit safeDist edc) (minDistInit safeDist edc)) ω) ∧
    (0 ≤ evalTerm ω safeDist →
      ¬ evalFormula (.and (safetyInitLiteral safeDist edc) (minDistInit safeDist edc)) ω) := by
  constructor
  · intro h
    rw [evalFormula_and, evalFormula_safetyInit, evalFormula_minDistInit] at h
    linarith [h.1.2.1, h.2.2.2.1, h.2.2.2.2]
  · intro hsd_nn h
    rw [evalFormula_and, evalFormula_safetyInitLiteral, evalFormula_minDistInit] at h
    linarith [h.1.1, h.1.2.1, h.2.2.2.1, h.2.2.2.2]

end Model2Precondition

section TrajectoryHelpers

private def setAccels (ω : State RSSVar) (a1 a2 : ℝ) : State RSSVar :=
  Function.update (Function.update ω .a1 a1) .a2 a2

private theorem setAccels_a1 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .a1 = a1 := by
  simp [setAccels]

private theorem setAccels_a2 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .a2 = a2 := by
  simp [setAccels]

private theorem setAccels_of_ne (ω : State RSSVar) (a1 a2 : ℝ) {v : RSSVar}
    (h1 : v ≠ .a1) (h2 : v ≠ .a2) : setAccels ω a1 a2 v = ω v := by
  simp [setAccels, Function.update_of_ne h1, Function.update_of_ne h2]

private theorem setAccels_x1 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .x1 = ω .x1 := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_x2 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .x2 = ω .x2 := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_v1 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .v1 = ω .v1 := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_v2 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .v2 = ω .v2 := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_t (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .t = ω .t := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_aMinBrake (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .aMinBrake = ω .aMinBrake := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_aMaxBrake (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .aMaxBrake = ω .aMaxBrake := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_aMaxAccel (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .aMaxAccel = ω .aMaxAccel := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private theorem setAccels_rho (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccels ω a1 a2 .rho = ω .rho := setAccels_of_ne ω a1 a2 (by decide) (by decide)

private def setAccelsResetT (ω : State RSSVar) (a1 a2 : ℝ) : State RSSVar :=
  Function.update (setAccels ω a1 a2) .t 0

private theorem setAccelsResetT_t (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .t = 0 := by simp [setAccelsResetT]

private theorem setAccelsResetT_a1 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .a1 = a1 := by simp [setAccelsResetT, setAccels_a1]

private theorem setAccelsResetT_a2 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .a2 = a2 := by simp [setAccelsResetT, setAccels_a2]

private theorem setAccelsResetT_x1 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .x1 = ω .x1 := by simp [setAccelsResetT, setAccels_x1]

private theorem setAccelsResetT_x2 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .x2 = ω .x2 := by simp [setAccelsResetT, setAccels_x2]

private theorem setAccelsResetT_v1 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .v1 = ω .v1 := by simp [setAccelsResetT, setAccels_v1]

private theorem setAccelsResetT_v2 (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .v2 = ω .v2 := by simp [setAccelsResetT, setAccels_v2]

private theorem setAccelsResetT_aMinBrake (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .aMinBrake = ω .aMinBrake := by
  simp [setAccelsResetT, setAccels_aMinBrake]

private theorem setAccelsResetT_aMaxBrake (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .aMaxBrake = ω .aMaxBrake := by
  simp [setAccelsResetT, setAccels_aMaxBrake]

private theorem setAccelsResetT_rho (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .rho = ω .rho := by simp [setAccelsResetT, setAccels_rho]

private theorem evalHP_kinematics_setAccelsResetT (ω : State RSSVar) (a1 a2 : ℝ) :
    setAccelsResetT ω a1 a2 .t = 0 ∧
      ∀ y : RSSVar, y ≠ .t → setAccelsResetT ω a1 a2 y = setAccels ω a1 a2 y :=
  ⟨setAccelsResetT_t ω a1 a2, fun y hy ↦ by simp [setAccelsResetT, Function.update_of_ne hy]⟩

private theorem evalHP_same_proper_step {ω : State RSSVar} {a1 a2 r : ℝ}
    (ha1 : a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ a1 = 0))
    (ha2 : -ω .aMaxBrake ≤ a2 ∨ (ω .v2 = 0 ∧ a2 = 0))
    (hr : 0 ≤ r)
    (hv1 : ∀ τ ∈ Set.Icc 0 r, 0 ≤ ω .v1 + a1 * τ)
    (hv2 : ∀ τ ∈ Set.Icc 0 r, 0 ≤ ω .v2 + a2 * τ) :
    evalHP (.seq properResponseSame (kinematicsODE edcSame)) ω
      (kinematicsTrajectory (setAccels ω a1 a2) r) := by
  rw [evalHP_seq]
  refine ⟨setAccels ω a1 a2, ?_, ?_⟩
  · rw [evalHP_properResponseSame_iff]
    refine ⟨?_, ?_, fun v h1 h2 ↦ setAccels_of_ne ω a1 a2 h1 h2⟩
    · simpa [setAccels_a1] using ha1
    · simpa [setAccels_a2] using ha2
  · rw [evalHP_kinematicsODE_iff]
    refine ⟨r, hr, ?_, rfl⟩
    intro τ hτ
    rw [evalFormula_edcSame]
    simp only [kinematicsTrajectory_v1, kinematicsTrajectory_v2,
      setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
      setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
      setAccels_a1, setAccels_a2]
    exact ⟨hv1 τ hτ, hv2 τ hτ⟩

/-- Two iterations of `properResponseSame ; kinematicsODE edcSame` bring both cars to a complete
stop at `x₁ + v₁²/(2 a_minBrake)` and `x₂ + v₂²/(2 a_maxBrake)`. -/
private theorem evalHP_same_two_car_stop {ω : State RSSVar}
    (hamin : 0 < ω .aMinBrake) (hamaxb : 0 < ω .aMaxBrake)
    (hv1 : 0 ≤ ω .v1) (hv2 : 0 ≤ ω .v2) :
    ∃ ν : State RSSVar,
      evalHP (.star (.seq properResponseSame (kinematicsODE edcSame))) ω ν ∧
      ν .x1 = ω .x1 + ω .v1 ^ 2 / (2 * ω .aMinBrake) ∧
      ν .x2 = ω .x2 + ω .v2 ^ 2 / (2 * ω .aMaxBrake) := by
  let τ₁ : ℝ := ω .v1 / ω .aMinBrake
  let τ₂ : ℝ := ω .v2 / ω .aMaxBrake
  have hτ₁_nn : 0 ≤ τ₁ := div_nonneg hv1 hamin.le
  have hτ₂_nn : 0 ≤ τ₂ := div_nonneg hv2 hamaxb.le
  rcases le_total τ₁ τ₂ with hle | hle
  · -- Car 1 stops first at τ₁, then stays at a₁ = 0 while car 2 stops over τ₂ - τ₁
    let ω₁ : State RSSVar := kinematicsTrajectory (setAccels ω (-ω .aMinBrake) (-ω .aMaxBrake)) τ₁
    have hstep1 : evalHP (.seq properResponseSame (kinematicsODE edcSame)) ω ω₁ := by
      apply evalHP_same_proper_step (Or.inl le_rfl) (Or.inl le_rfl) hτ₁_nn
      · intro τ hτ
        have h1 : ω .aMinBrake * τ ≤ ω .v1 := by
          have := mul_le_mul_of_nonneg_left hτ.2 hamin.le
          have hmul : ω .aMinBrake * τ₁ = ω .v1 := mul_div_cancel₀ _ hamin.ne'
          linarith
        linarith
      · intro τ hτ
        have h2 : ω .aMaxBrake * τ ≤ ω .v2 := by
          have := mul_le_mul_of_nonneg_left (hτ.2.trans hle) hamaxb.le
          have hmul : ω .aMaxBrake * τ₂ = ω .v2 := mul_div_cancel₀ _ hamaxb.ne'
          linarith
        linarith
    have hω₁_v1 : ω₁ .v1 = 0 := by
      simp only [ω₁, kinematicsTrajectory_v1,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_a1, τ₁]
      field_simp
      ring
    have hω₁_v2 : ω₁ .v2 = ω .v2 - ω .aMaxBrake * τ₁ := by
      simp only [ω₁, kinematicsTrajectory_v2,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_a2]
      ring
    have hω₁_amaxb : ω₁ .aMaxBrake = ω .aMaxBrake := by
      simp only [ω₁, kinematicsTrajectory_aMaxBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMaxBrake ≠ .a1)
          (by decide : RSSVar.aMaxBrake ≠ .a2)]
    let ω₂ : State RSSVar :=
      kinematicsTrajectory (setAccels ω₁ 0 (-ω₁ .aMaxBrake)) (τ₂ - τ₁)
    have hstep2 : evalHP (.seq properResponseSame (kinematicsODE edcSame)) ω₁ ω₂ := by
      apply evalHP_same_proper_step (Or.inr ⟨hω₁_v1, rfl⟩) (Or.inl le_rfl) (by linarith)
      · intro τ _; rw [hω₁_v1]; norm_num
      · intro τ hτ
        rw [hω₁_v2, hω₁_amaxb]
        have hmul : ω .aMaxBrake * τ₂ = ω .v2 := mul_div_cancel₀ _ hamaxb.ne'
        have := mul_le_mul_of_nonneg_left hτ.2 hamaxb.le
        linarith
    refine ⟨ω₂, evalHP_star_tail (evalHP_star_single hstep1) hstep2, ?_, ?_⟩
    · simp only [ω₂, ω₁, kinematicsTrajectory_x1, kinematicsTrajectory_v1,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x1 ≠ .a1) (by decide : RSSVar.x1 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_a1, τ₁]
      field_simp
      ring
    · simp only [ω₂, ω₁, kinematicsTrajectory_x2, kinematicsTrajectory_v2,
        kinematicsTrajectory_aMaxBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x2 ≠ .a1) (by decide : RSSVar.x2 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMaxBrake ≠ .a1)
          (by decide : RSSVar.aMaxBrake ≠ .a2),
        setAccels_a2, τ₁, τ₂]
      field_simp
      ring
  · -- Car 2 stops first at τ₂, then stays at a₂ = 0 while car 1 stops over τ₁ - τ₂
    let ω₁ : State RSSVar := kinematicsTrajectory (setAccels ω (-ω .aMinBrake) (-ω .aMaxBrake)) τ₂
    have hstep1 : evalHP (.seq properResponseSame (kinematicsODE edcSame)) ω ω₁ := by
      apply evalHP_same_proper_step (Or.inl le_rfl) (Or.inl le_rfl) hτ₂_nn
      · intro τ hτ
        have h1 : ω .aMinBrake * τ ≤ ω .v1 := by
          have := mul_le_mul_of_nonneg_left (hτ.2.trans hle) hamin.le
          have hmul : ω .aMinBrake * τ₁ = ω .v1 := mul_div_cancel₀ _ hamin.ne'
          linarith
        linarith
      · intro τ hτ
        have h2 : ω .aMaxBrake * τ ≤ ω .v2 := by
          have := mul_le_mul_of_nonneg_left hτ.2 hamaxb.le
          have hmul : ω .aMaxBrake * τ₂ = ω .v2 := mul_div_cancel₀ _ hamaxb.ne'
          linarith
        linarith
    have hω₁_v2 : ω₁ .v2 = 0 := by
      simp only [ω₁, kinematicsTrajectory_v2,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_a2, τ₂]
      field_simp
      ring
    have hω₁_v1 : ω₁ .v1 = ω .v1 - ω .aMinBrake * τ₂ := by
      simp only [ω₁, kinematicsTrajectory_v1,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_a1]
      ring
    have hω₁_amin : ω₁ .aMinBrake = ω .aMinBrake := by
      simp only [ω₁, kinematicsTrajectory_aMinBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMinBrake ≠ .a1)
          (by decide : RSSVar.aMinBrake ≠ .a2)]
    let ω₂ : State RSSVar :=
      kinematicsTrajectory (setAccels ω₁ (-ω₁ .aMinBrake) 0) (τ₁ - τ₂)
    have hstep2 : evalHP (.seq properResponseSame (kinematicsODE edcSame)) ω₁ ω₂ := by
      apply evalHP_same_proper_step (Or.inl le_rfl) (Or.inr ⟨hω₁_v2, rfl⟩) (by linarith)
      · intro τ hτ
        rw [hω₁_v1, hω₁_amin]
        have hmul : ω .aMinBrake * τ₁ = ω .v1 := mul_div_cancel₀ _ hamin.ne'
        have := mul_le_mul_of_nonneg_left hτ.2 hamin.le
        linarith
      · intro τ _; rw [hω₁_v2]; norm_num
    refine ⟨ω₂, evalHP_star_tail (evalHP_star_single hstep1) hstep2, ?_, ?_⟩
    · simp only [ω₂, ω₁, kinematicsTrajectory_x1, kinematicsTrajectory_v1,
        kinematicsTrajectory_aMinBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x1 ≠ .a1) (by decide : RSSVar.x1 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMinBrake ≠ .a1)
          (by decide : RSSVar.aMinBrake ≠ .a2),
        setAccels_a1, τ₁, τ₂]
      field_simp
      ring
    · simp only [ω₂, ω₁, kinematicsTrajectory_x2, kinematicsTrajectory_v2,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x2 ≠ .a1) (by decide : RSSVar.x2 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_a2, τ₂]
      field_simp
      ring

private theorem evalHP_opp_proper_step {ω : State RSSVar} {a1 a2 r : ℝ}
    (ha1 : a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ a1 = 0))
    (ha2 : ω .aMinBrake ≤ a2 ∨ (ω .v2 = 0 ∧ a2 = 0))
    (hr : 0 ≤ r)
    (hv1 : ∀ τ ∈ Set.Icc 0 r, 0 ≤ ω .v1 + a1 * τ)
    (hv2 : ∀ τ ∈ Set.Icc 0 r, ω .v2 + a2 * τ ≤ 0) :
    evalHP (.seq properResponseOpp (kinematicsODE edcOpp)) ω
      (kinematicsTrajectory (setAccels ω a1 a2) r) := by
  rw [evalHP_seq]
  refine ⟨setAccels ω a1 a2, ?_, ?_⟩
  · rw [evalHP_properResponseOpp_iff]
    refine ⟨?_, ?_, fun v h1 h2 ↦ setAccels_of_ne ω a1 a2 h1 h2⟩
    · simpa [setAccels_a1] using ha1
    · simpa [setAccels_a2] using ha2
  · rw [evalHP_kinematicsODE_iff]
    refine ⟨r, hr, ?_, rfl⟩
    intro τ hτ
    rw [evalFormula_edcOpp]
    simp only [kinematicsTrajectory_v1, kinematicsTrajectory_v2,
      setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
      setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
      setAccels_a1, setAccels_a2]
    exact ⟨hv1 τ hτ, hv2 τ hτ⟩

/-- Two iterations of `properResponseOpp ; kinematicsODE edcOpp` bring both opposing cars to a
complete stop at `x₁ + v₁²/(2 a_minBrake)` and `x₂ - v₂²/(2 a_minBrake)`. -/
private theorem evalHP_opp_two_car_stop {ω : State RSSVar}
    (hamin : 0 < ω .aMinBrake) (hv1 : 0 ≤ ω .v1) (hv2 : ω .v2 ≤ 0) :
    ∃ ν : State RSSVar,
      evalHP (.star (.seq properResponseOpp (kinematicsODE edcOpp))) ω ν ∧
      ν .x1 = ω .x1 + ω .v1 ^ 2 / (2 * ω .aMinBrake) ∧
      ν .x2 = ω .x2 - ω .v2 ^ 2 / (2 * ω .aMinBrake) := by
  let τ₁ : ℝ := ω .v1 / ω .aMinBrake
  let τ₂ : ℝ := (-ω .v2) / ω .aMinBrake
  have hτ₁_nn : 0 ≤ τ₁ := div_nonneg hv1 hamin.le
  have hτ₂_nn : 0 ≤ τ₂ := div_nonneg (by linarith) hamin.le
  rcases le_total τ₁ τ₂ with hle | hle
  · let ω₁ : State RSSVar := kinematicsTrajectory (setAccels ω (-ω .aMinBrake) (ω .aMinBrake)) τ₁
    have hstep1 : evalHP (.seq properResponseOpp (kinematicsODE edcOpp)) ω ω₁ := by
      apply evalHP_opp_proper_step (Or.inl le_rfl) (Or.inl le_rfl) hτ₁_nn
      · intro τ hτ
        have := mul_le_mul_of_nonneg_left hτ.2 hamin.le
        have hmul : ω .aMinBrake * τ₁ = ω .v1 := mul_div_cancel₀ _ hamin.ne'
        linarith
      · intro τ hτ
        have := mul_le_mul_of_nonneg_left (hτ.2.trans hle) hamin.le
        have hmul : ω .aMinBrake * τ₂ = -ω .v2 := mul_div_cancel₀ _ hamin.ne'
        linarith
    have hω₁_v1 : ω₁ .v1 = 0 := by
      simp only [ω₁, kinematicsTrajectory_v1,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_a1, τ₁]
      field_simp
      ring
    have hω₁_v2 : ω₁ .v2 = ω .v2 + ω .aMinBrake * τ₁ := by
      simp only [ω₁, kinematicsTrajectory_v2,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_a2]
    have hω₁_amin : ω₁ .aMinBrake = ω .aMinBrake := by
      simp only [ω₁, kinematicsTrajectory_aMinBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMinBrake ≠ .a1)
          (by decide : RSSVar.aMinBrake ≠ .a2)]
    let ω₂ : State RSSVar := kinematicsTrajectory (setAccels ω₁ 0 (ω₁ .aMinBrake)) (τ₂ - τ₁)
    have hstep2 : evalHP (.seq properResponseOpp (kinematicsODE edcOpp)) ω₁ ω₂ := by
      apply evalHP_opp_proper_step (Or.inr ⟨hω₁_v1, rfl⟩) (Or.inl le_rfl) (by linarith)
      · intro _ _; rw [hω₁_v1]; norm_num
      · intro τ hτ
        rw [hω₁_v2, hω₁_amin]
        have hmul : ω .aMinBrake * τ₂ = -ω .v2 := mul_div_cancel₀ _ hamin.ne'
        have := mul_le_mul_of_nonneg_left hτ.2 hamin.le
        linarith
    refine ⟨ω₂, evalHP_star_tail (evalHP_star_single hstep1) hstep2, ?_, ?_⟩
    · simp only [ω₂, ω₁, kinematicsTrajectory_x1, kinematicsTrajectory_v1,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x1 ≠ .a1) (by decide : RSSVar.x1 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_a1, τ₁]
      field_simp
      ring
    · simp only [ω₂, ω₁, kinematicsTrajectory_x2, kinematicsTrajectory_v2,
        kinematicsTrajectory_aMinBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x2 ≠ .a1) (by decide : RSSVar.x2 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMinBrake ≠ .a1)
          (by decide : RSSVar.aMinBrake ≠ .a2),
        setAccels_a2, τ₁, τ₂]
      field_simp
      ring
  · let ω₁ : State RSSVar := kinematicsTrajectory (setAccels ω (-ω .aMinBrake) (ω .aMinBrake)) τ₂
    have hstep1 : evalHP (.seq properResponseOpp (kinematicsODE edcOpp)) ω ω₁ := by
      apply evalHP_opp_proper_step (Or.inl le_rfl) (Or.inl le_rfl) hτ₂_nn
      · intro τ hτ
        have := mul_le_mul_of_nonneg_left (hτ.2.trans hle) hamin.le
        have hmul : ω .aMinBrake * τ₁ = ω .v1 := mul_div_cancel₀ _ hamin.ne'
        linarith
      · intro τ hτ
        have := mul_le_mul_of_nonneg_left hτ.2 hamin.le
        have hmul : ω .aMinBrake * τ₂ = -ω .v2 := mul_div_cancel₀ _ hamin.ne'
        linarith
    have hω₁_v2 : ω₁ .v2 = 0 := by
      simp only [ω₁, kinematicsTrajectory_v2,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_a2, τ₂]
      field_simp
      ring
    have hω₁_v1 : ω₁ .v1 = ω .v1 - ω .aMinBrake * τ₂ := by
      simp only [ω₁, kinematicsTrajectory_v1,
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_a1]
      ring
    have hω₁_amin : ω₁ .aMinBrake = ω .aMinBrake := by
      simp only [ω₁, kinematicsTrajectory_aMinBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMinBrake ≠ .a1)
          (by decide : RSSVar.aMinBrake ≠ .a2)]
    let ω₂ : State RSSVar := kinematicsTrajectory (setAccels ω₁ (-ω₁ .aMinBrake) 0) (τ₁ - τ₂)
    have hstep2 : evalHP (.seq properResponseOpp (kinematicsODE edcOpp)) ω₁ ω₂ := by
      apply evalHP_opp_proper_step (Or.inl le_rfl) (Or.inr ⟨hω₁_v2, rfl⟩) (by linarith)
      · intro τ hτ
        rw [hω₁_v1, hω₁_amin]
        have hmul : ω .aMinBrake * τ₁ = ω .v1 := mul_div_cancel₀ _ hamin.ne'
        have := mul_le_mul_of_nonneg_left hτ.2 hamin.le
        linarith
      · intro _ _; rw [hω₁_v2]; norm_num
    refine ⟨ω₂, evalHP_star_tail (evalHP_star_single hstep1) hstep2, ?_, ?_⟩
    · simp only [ω₂, ω₁, kinematicsTrajectory_x1, kinematicsTrajectory_v1,
        kinematicsTrajectory_aMinBrake,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x1 ≠ .a1) (by decide : RSSVar.x1 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.aMinBrake ≠ .a1)
          (by decide : RSSVar.aMinBrake ≠ .a2),
        setAccels_a1, τ₁, τ₂]
      field_simp
      ring
    · simp only [ω₂, ω₁, kinematicsTrajectory_x2, kinematicsTrajectory_v2,
        setAccels_of_ne _ _ _ (by decide : RSSVar.x2 ≠ .a1) (by decide : RSSVar.x2 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
        setAccels_a2, τ₂]
      field_simp
      ring

end TrajectoryHelpers

section SameLongitudinalOptimality

/-- **Theorem 3 (Same Longitudinal Optimality)** (`main.tex:444--457`, sharp repair for Model 2):
under repaired `safeDist_s` (with `ρ²`), repaired `properResponse_s` (`a₂ ≥ -a_maxBrake`), and
the sharp single-ODE condition `v₂ = 0 ∨ ρ · a_maxBrake ≤ v₂`, starting at separation
`safeDist_s - ε` reaches a collision `x₁ > x₂`. -/
theorem same_longitudinal_optimality :
    Formula.Valid
      (.imp
        (.and (minDistInit safeDistSameTerm edcSame)
          (.or (.cmp .eq (.var .v2) (.lit 0))
            (.cmp .le (.mul (.var .rho) (.var .aMaxBrake)) (.var .v2))))
        (.dia (minDistProgram edcSame freeDrivingSame properResponseSame)
          (.cmp .gt (.var .x1) (.var .x2)))) := by
  rw [Formula.valid_iff]
  intro ω
  simp only [evalFormula_imp, evalFormula_and, evalFormula_minDistInit, evalTerm_safeDistSameTerm,
    safeDistSameVal_eq, evalFormula_edcSame, evalFormula_or, evalFormula_cmp, CmpOp.eval_eq,
    CmpOp.eval_le, CmpOp.eval_gt, evalTerm_var, evalTerm_lit, evalTerm_mul, evalFormula_dia,
    gt_iff_lt]
  rintro ⟨⟨⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩, heps, hsep⟩, hv2_guard⟩
  have hamaxb : 0 < ω .aMaxBrake := lt_trans hamin hlt
  let inner : ℝ :=
    ω .v1 * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 +
      (ω .v1 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) -
      ω .v2 ^ 2 / (2 * ω .aMaxBrake)
  rcases le_or_gt inner 0 with hinner | hinner
  · -- Case `safeDist_s = 0`: cars already satisfy `x₁ > x₂`; take duration 0 and 0 loop steps.
    have hmax : max inner 0 = 0 := max_eq_right hinner
    have hx_gt : ω .x2 < ω .x1 := by linarith
    let μ₁ : State RSSVar := setAccels ω 0 0
    let μ₂ : State RSSVar := Function.update μ₁ .t 0
    refine ⟨μ₂, ?_, ?_⟩
    · rw [evalHP_minDistProgram_iff]
      refine ⟨μ₁, μ₂, μ₂, μ₂, ?_, ?_, ?_, evalHP_star_refl _ _, rfl⟩
      · rw [evalHP_freeDrivingSame_iff]
        refine ⟨⟨by simp [μ₁, setAccels_a1]; linarith, by simp [μ₁, setAccels_a1]; linarith⟩,
          ⟨by simp [μ₁, setAccels_a2]; linarith, by simp [μ₁, setAccels_a2]; linarith⟩,
          fun v h1 h2 ↦ setAccels_of_ne ω 0 0 h1 h2⟩
      · exact ⟨by simp [μ₂], fun y hy ↦ by simp [μ₂, Function.update_of_ne hy]⟩
      · rw [evalHP_kinematicsODE_iff]
        refine ⟨0, le_rfl, ?_, by simp⟩
        intro τ hτ
        have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
        subst hτ0
        simp only [kinematicsTrajectory_zero, evalFormula_and, evalFormula_cmp, CmpOp.eval_le,
          evalTerm_var, evalFormula_edcSame]
        refine ⟨?_, ?_, ?_⟩
        · simp [μ₂, μ₁, setAccels_of_ne _ _ _ (by decide : RSSVar.rho ≠ .a1)
            (by decide : RSSVar.rho ≠ .a2), hrho.le]
        · simp [μ₂, μ₁, setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1)
            (by decide : RSSVar.v1 ≠ .a2), hv1]
        · simp [μ₂, μ₁, setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1)
            (by decide : RSSVar.v2 ≠ .a2), hv2]
    · simp only [μ₂, μ₁, Function.update_of_ne (by decide : RSSVar.x1 ≠ .t),
        Function.update_of_ne (by decide : RSSVar.x2 ≠ .t),
        setAccels_of_ne _ _ _ (by decide : RSSVar.x1 ≠ .a1) (by decide : RSSVar.x1 ≠ .a2),
        setAccels_of_ne _ _ _ (by decide : RSSVar.x2 ≠ .a1) (by decide : RSSVar.x2 ≠ .a2), hx_gt]
  · -- Case `safeDist_s = inner > 0`
    have hmax : max inner 0 = inner := max_eq_left hinner.le
    rcases hv2_guard with hv2_zero | hv2_big
    · -- Subcase `v₂ = 0`: car 1 takes `aMaxAccel`, car 2 takes `0` for full duration `ρ`
      let μ₁ : State RSSVar := setAccels ω (ω .aMaxAccel) 0
      let μ₂ : State RSSVar := setAccelsResetT ω (ω .aMaxAccel) 0
      let μ₃ : State RSSVar := kinematicsTrajectory μ₂ (ω .rho)
      have hμ₃_amin : 0 < μ₃ .aMinBrake := by
        simpa [μ₃, μ₂, setAccelsResetT_aMinBrake] using hamin
      have hμ₃_amaxb : 0 < μ₃ .aMaxBrake := by
        simpa [μ₃, μ₂, setAccelsResetT_aMaxBrake] using hamaxb
      have hμ₃_v1 : 0 ≤ μ₃ .v1 := by
        simp only [μ₃, μ₂, kinematicsTrajectory_v1, setAccelsResetT_v1, setAccelsResetT_a1]
        positivity
      have hμ₃_v2 : 0 ≤ μ₃ .v2 := by
        simp only [μ₃, μ₂, kinematicsTrajectory_v2, setAccelsResetT_v2, setAccelsResetT_a2,
          hv2_zero]
        norm_num
      obtain ⟨ν, hpr, hνx1, hνx2⟩ := evalHP_same_two_car_stop hμ₃_amin hμ₃_amaxb hμ₃_v1 hμ₃_v2
      refine ⟨ν, ?_, ?_⟩
      · rw [evalHP_minDistProgram_iff]
        refine ⟨μ₁, μ₂, μ₃, ν, ?_, evalHP_kinematics_setAccelsResetT ω _ _, ?_, hpr, rfl⟩
        · rw [evalHP_freeDrivingSame_iff]
          refine ⟨⟨by simp [μ₁, setAccels_a1]; linarith, by simp [μ₁, setAccels_a1]⟩,
            ⟨by simp [μ₁, setAccels_a2]; linarith, by simp [μ₁, setAccels_a2]; linarith⟩,
            fun v h1 h2 ↦ setAccels_of_ne ω _ _ h1 h2⟩
        · rw [evalHP_kinematicsODE_iff]
          refine ⟨ω .rho, hrho.le, ?_, rfl⟩
          intro τ hτ
          simp only [evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var,
            evalFormula_edcSame, kinematicsTrajectory_t, kinematicsTrajectory_rho,
            kinematicsTrajectory_v1, kinematicsTrajectory_v2, μ₂, setAccelsResetT_t,
            setAccelsResetT_rho, setAccelsResetT_v1, setAccelsResetT_v2, setAccelsResetT_a1,
            setAccelsResetT_a2, zero_add, hv2_zero, zero_mul, add_zero]
          exact ⟨hτ.2, by nlinarith [hτ.1], le_rfl⟩
      · simp only [μ₃, μ₂, kinematicsTrajectory_x1, kinematicsTrajectory_x2,
          kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_aMinBrake,
          kinematicsTrajectory_aMaxBrake, setAccelsResetT_x1, setAccelsResetT_x2,
          setAccelsResetT_v1, setAccelsResetT_v2, setAccelsResetT_a1, setAccelsResetT_a2,
          setAccelsResetT_aMinBrake, setAccelsResetT_aMaxBrake, hv2_zero] at hνx1 hνx2
        have hinner_eq : ω .x2 - ω .x1 = inner - ω .eps := by linarith
        have hdiff : ν .x1 - ν .x2 = ω .eps := by
          rw [hνx1, hνx2, mul_comm (ω .aMaxAccel) (ω .rho)]
          dsimp only [inner] at hinner_eq
          rw [hv2_zero] at hinner_eq
          norm_num at hinner_eq ⊢
          linarith
        linarith
    · -- Subcase `ρ · a_maxBrake ≤ v₂`: car 1 takes `aMaxAccel`, car 2 takes `-aMaxBrake` for `ρ`
      let μ₁ : State RSSVar := setAccels ω (ω .aMaxAccel) (-ω .aMaxBrake)
      let μ₂ : State RSSVar := setAccelsResetT ω (ω .aMaxAccel) (-ω .aMaxBrake)
      let μ₃ : State RSSVar := kinematicsTrajectory μ₂ (ω .rho)
      have hμ₃_amin : 0 < μ₃ .aMinBrake := by
        simpa [μ₃, μ₂, setAccelsResetT_aMinBrake] using hamin
      have hμ₃_amaxb : 0 < μ₃ .aMaxBrake := by
        simpa [μ₃, μ₂, setAccelsResetT_aMaxBrake] using hamaxb
      have hμ₃_v1 : 0 ≤ μ₃ .v1 := by
        simp only [μ₃, μ₂, kinematicsTrajectory_v1, setAccelsResetT_v1, setAccelsResetT_a1]
        positivity
      have hμ₃_v2 : 0 ≤ μ₃ .v2 := by
        simp only [μ₃, μ₂, kinematicsTrajectory_v2, setAccelsResetT_v2, setAccelsResetT_a2]
        nlinarith
      obtain ⟨ν, hpr, hνx1, hνx2⟩ := evalHP_same_two_car_stop hμ₃_amin hμ₃_amaxb hμ₃_v1 hμ₃_v2
      refine ⟨ν, ?_, ?_⟩
      · rw [evalHP_minDistProgram_iff]
        refine ⟨μ₁, μ₂, μ₃, ν, ?_, evalHP_kinematics_setAccelsResetT ω _ _, ?_, hpr, rfl⟩
        · rw [evalHP_freeDrivingSame_iff]
          refine ⟨⟨by simp [μ₁, setAccels_a1]; linarith, by simp [μ₁, setAccels_a1]⟩,
            ⟨by simp [μ₁, setAccels_a2], by simp [μ₁, setAccels_a2]; linarith⟩,
            fun v h1 h2 ↦ setAccels_of_ne ω _ _ h1 h2⟩
        · rw [evalHP_kinematicsODE_iff]
          refine ⟨ω .rho, hrho.le, ?_, rfl⟩
          intro τ hτ
          simp only [evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var,
            evalFormula_edcSame, kinematicsTrajectory_t, kinematicsTrajectory_rho,
            kinematicsTrajectory_v1, kinematicsTrajectory_v2, μ₂, setAccelsResetT_t,
            setAccelsResetT_rho, setAccelsResetT_v1, setAccelsResetT_v2, setAccelsResetT_a1,
            setAccelsResetT_a2, zero_add]
          exact ⟨hτ.2, by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      · simp only [μ₃, μ₂, kinematicsTrajectory_x1, kinematicsTrajectory_x2,
          kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_aMinBrake,
          kinematicsTrajectory_aMaxBrake, setAccelsResetT_x1, setAccelsResetT_x2,
          setAccelsResetT_v1, setAccelsResetT_v2, setAccelsResetT_a1, setAccelsResetT_a2,
          setAccelsResetT_aMinBrake, setAccelsResetT_aMaxBrake] at hνx1 hνx2
        have hcar2_stop :
            ω .x2 + ω .v2 * ω .rho + (1 / 2) * -ω .aMaxBrake * ω .rho ^ 2 +
              (ω .v2 + -ω .aMaxBrake * ω .rho) ^ 2 / (2 * ω .aMaxBrake) =
            ω .x2 + ω .v2 ^ 2 / (2 * ω .aMaxBrake) := by
          field_simp
          ring
        have hinner_eq : ω .x2 - ω .x1 = inner - ω .eps := by linarith
        have hdiff : ν .x1 - ν .x2 = ω .eps := by
          rw [hνx1, hνx2, hcar2_stop, mul_comm (ω .aMaxAccel) (ω .rho)]
          dsimp only [inner] at hinner_eq
          linarith
        linarith

/-- Full unconditional physical minimality of `safeDist_s` for all `v₁ ≥ 0, v₂ ≥ 0, ε > 0`:
when the worst-case reaction horizon allows car 2 to switch from `-a_maxBrake` to `0` upon
stopping within `[0, ρ]`, a collision `x₁ > x₂` is always reachable from `safeDist_s - ε`. -/
theorem same_longitudinal_optimality_unconditional :
    Formula.Valid
      (minDistTemplateHorizonLoop safeDistSameTerm edcSame freeDrivingSame properResponseSame) := by
  rw [Formula.valid_iff]
  intro ω
  rw [evalFormula_minDistTemplateHorizonLoop, evalFormula_minDistInit, evalTerm_safeDistSameTerm,
    safeDistSameVal_eq, evalFormula_edcSame]
  rintro ⟨⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩, heps, hsep⟩
  have hamaxb : 0 < ω .aMaxBrake := lt_trans hamin hlt
  let inner : ℝ :=
    ω .v1 * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 +
      (ω .v1 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) -
      ω .v2 ^ 2 / (2 * ω .aMaxBrake)
  rcases le_or_gt inner 0 with hinner | hinner
  · have hmax : max inner 0 = 0 := max_eq_right hinner
    let μ₀ : State RSSVar := Function.update ω .t 0
    refine ⟨μ₀, ?_, ?_⟩
    · rw [evalHP_minDistProgramHorizonLoop_iff]
      exact ⟨μ₀, μ₀, ⟨by simp [μ₀], fun y hy ↦ by simp [μ₀, Function.update_of_ne hy]⟩,
        evalHP_star_refl _ _, evalHP_star_refl _ _⟩
    · simp only [μ₀, Function.update_of_ne (by decide : RSSVar.x1 ≠ .t),
        Function.update_of_ne (by decide : RSSVar.x2 ≠ .t)]
      linarith
  · have hmax : max inner 0 = inner := max_eq_left hinner.le
    rcases le_or_gt (ω .rho * ω .aMaxBrake) (ω .v2) with hv2_big | hv2_small
    · -- Reuse single-step horizon run from `same_longitudinal_optimality`
      have hsingle := same_longitudinal_optimality.eval ω
      simp only [evalFormula_imp, evalFormula_and, evalFormula_minDistInit,
        evalTerm_safeDistSameTerm, safeDistSameVal_eq, evalFormula_edcSame, evalFormula_or,
        evalFormula_cmp, CmpOp.eval_eq, CmpOp.eval_le, CmpOp.eval_gt, evalTerm_var, evalTerm_lit,
        evalTerm_mul, evalFormula_dia, gt_iff_lt] at hsingle
      obtain ⟨ν, hprog, hcoll⟩ := hsingle
        ⟨⟨⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩, heps, hsep⟩, Or.inr hv2_big⟩
      rw [evalHP_minDistProgram_iff] at hprog
      rcases hprog with ⟨μ₁, μ₂, μ₃, μ₄, hfd, ht0, hode, hpr, hνeq⟩
      rw [hνeq] at hpr
      let μ₀ : State RSSVar := Function.update ω .t 0
      refine ⟨ν, ?_, hcoll⟩
      rw [evalHP_minDistProgramHorizonLoop_iff]
      refine ⟨μ₀, μ₃, ⟨by simp [μ₀], fun y hy ↦ by simp [μ₀, Function.update_of_ne hy]⟩,
        evalHP_star_single ?_, hpr⟩
      rw [evalHP_seq]
      refine ⟨μ₂, ?_, hode⟩
      rw [evalHP_freeDrivingSame_iff] at hfd ⊢
      rcases hfd with ⟨ha1, ha2, hframe⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [μ₀, ht0.2 .a1 (by decide)] using ha1
      · simpa [μ₀, ht0.2 .a2 (by decide)] using ha2
      · intro v h1 h2
        by_cases hvt : v = .t
        · subst hvt; simp [μ₀, ht0.1]
        · rw [ht0.2 v hvt, hframe v h1 h2]
          simp [μ₀, Function.update_of_ne hvt]
    · -- Case `0 ≤ v₂ < ρ · a_maxBrake`: brake car 2 to `0` at `r₁ = v₂ / a_maxBrake`, then hold `0`
      let r₁ : ℝ := ω .v2 / ω .aMaxBrake
      have hr₁_nn : 0 ≤ r₁ := div_nonneg hv2 hamaxb.le
      have hr₁_lt : r₁ < ω .rho := by
        rw [div_lt_iff₀ hamaxb]
        linarith
      let μ₀ : State RSSVar := Function.update ω .t 0
      let ξ₁ : State RSSVar := setAccels μ₀ (ω .aMaxAccel) (-ω .aMaxBrake)
      let ω₁ : State RSSVar := kinematicsTrajectory ξ₁ r₁
      let ξ₂ : State RSSVar := setAccels ω₁ (ω .aMaxAccel) 0
      let ω₂ : State RSSVar := kinematicsTrajectory ξ₂ (ω .rho - r₁)
      have hstep1 : evalHP (.seq freeDrivingSame
          (kinematicsODE (.and (.cmp .le (.var .t) (.var .rho)) edcSame))) μ₀ ω₁ := by
        rw [evalHP_seq]
        refine ⟨ξ₁, ?_, ?_⟩
        · rw [evalHP_freeDrivingSame_iff]
          refine ⟨⟨by simp [ξ₁, μ₀, setAccels_a1]; linarith, by simp [ξ₁, μ₀, setAccels_a1]⟩,
            ⟨by simp [ξ₁, μ₀, setAccels_a2], by simp [ξ₁, μ₀, setAccels_a2]; linarith⟩,
            fun v h1 h2 ↦ setAccels_of_ne μ₀ _ _ h1 h2⟩
        · rw [evalHP_kinematicsODE_iff]
          refine ⟨r₁, hr₁_nn, ?_, rfl⟩
          intro τ hτ
          simp only [evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var,
            evalFormula_edcSame, kinematicsTrajectory_t, kinematicsTrajectory_rho,
            kinematicsTrajectory_v1, kinematicsTrajectory_v2, ξ₁, μ₀,
            setAccels_of_ne _ _ _ (by decide : RSSVar.t ≠ .a1) (by decide : RSSVar.t ≠ .a2),
            setAccels_of_ne _ _ _ (by decide : RSSVar.rho ≠ .a1) (by decide : RSSVar.rho ≠ .a2),
            setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
            setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
            Function.update_self, Function.update_of_ne (by decide : RSSVar.rho ≠ .t),
            Function.update_of_ne (by decide : RSSVar.v1 ≠ .t),
            Function.update_of_ne (by decide : RSSVar.v2 ≠ .t),
            setAccels_a1, setAccels_a2, zero_add]
          have hmul : ω .aMaxBrake * r₁ = ω .v2 := mul_div_cancel₀ _ hamaxb.ne'
          exact ⟨hτ.2.trans hr₁_lt.le, by nlinarith [hτ.1],
            by nlinarith [mul_le_mul_of_nonneg_left hτ.2 hamaxb.le]⟩
      have hω₁_v2 : ω₁ .v2 = 0 := by
        simp only [ω₁, ξ₁, μ₀, kinematicsTrajectory_v2,
          setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
          Function.update_of_ne (by decide : RSSVar.v2 ≠ .t), setAccels_a2, r₁]
        field_simp
        ring
      have hω₁_t : ω₁ .t = r₁ := by
        simp only [ω₁, ξ₁, μ₀, kinematicsTrajectory_t,
          setAccels_of_ne _ _ _ (by decide : RSSVar.t ≠ .a1) (by decide : RSSVar.t ≠ .a2),
          Function.update_self, zero_add]
      have hω₁_rho : ω₁ .rho = ω .rho := by
        simp only [ω₁, ξ₁, μ₀, kinematicsTrajectory_rho,
          setAccels_of_ne _ _ _ (by decide : RSSVar.rho ≠ .a1) (by decide : RSSVar.rho ≠ .a2),
          Function.update_of_ne (by decide : RSSVar.rho ≠ .t)]
      have hω₁_amaxb : ω₁ .aMaxBrake = ω .aMaxBrake := by
        simp only [ω₁, ξ₁, μ₀, kinematicsTrajectory_aMaxBrake,
          setAccels_of_ne _ _ _ (by decide : RSSVar.aMaxBrake ≠ .a1)
            (by decide : RSSVar.aMaxBrake ≠ .a2),
          Function.update_of_ne (by decide : RSSVar.aMaxBrake ≠ .t)]
      have hω₁_amax : ω₁ .aMaxAccel = ω .aMaxAccel := by
        simp only [ω₁, ξ₁, μ₀, kinematicsTrajectory_aMaxAccel,
          setAccels_of_ne _ _ _ (by decide : RSSVar.aMaxAccel ≠ .a1)
            (by decide : RSSVar.aMaxAccel ≠ .a2),
          Function.update_of_ne (by decide : RSSVar.aMaxAccel ≠ .t)]
      have hω₁_v1_nn : 0 ≤ ω₁ .v1 := by
        simp only [ω₁, ξ₁, μ₀, kinematicsTrajectory_v1,
          setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
          Function.update_of_ne (by decide : RSSVar.v1 ≠ .t), setAccels_a1]
        positivity
      have hstep2 : evalHP (.seq freeDrivingSame
          (kinematicsODE (.and (.cmp .le (.var .t) (.var .rho)) edcSame))) ω₁ ω₂ := by
        rw [evalHP_seq]
        refine ⟨ξ₂, ?_, ?_⟩
        · rw [evalHP_freeDrivingSame_iff]
          refine ⟨⟨by simp [ξ₂, setAccels_a1, hω₁_amaxb]; linarith,
              by simp [ξ₂, setAccels_a1, hω₁_amax]⟩,
            ⟨by simp [ξ₂, setAccels_a2, hω₁_amaxb]; linarith,
              by simp [ξ₂, setAccels_a2, hω₁_amax]; linarith⟩,
            fun v h1 h2 ↦ setAccels_of_ne ω₁ _ _ h1 h2⟩
        · rw [evalHP_kinematicsODE_iff]
          refine ⟨ω .rho - r₁, by linarith, ?_, rfl⟩
          intro τ hτ
          simp only [evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var,
            evalFormula_edcSame, kinematicsTrajectory_t, kinematicsTrajectory_rho,
            kinematicsTrajectory_v1, kinematicsTrajectory_v2, ξ₂,
            setAccels_of_ne _ _ _ (by decide : RSSVar.t ≠ .a1) (by decide : RSSVar.t ≠ .a2),
            setAccels_of_ne _ _ _ (by decide : RSSVar.rho ≠ .a1) (by decide : RSSVar.rho ≠ .a2),
            setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
            setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
            setAccels_a1, setAccels_a2, hω₁_t, hω₁_rho, hω₁_v2, zero_mul, add_zero]
          exact ⟨by linarith [hτ.2], by nlinarith [hτ.1], le_rfl⟩
      have hω₂_amin : 0 < ω₂ .aMinBrake := by
        simp [ω₂, ξ₂, ω₁, ξ₁, μ₀,
          setAccels_of_ne _ _ _ (by decide : RSSVar.aMinBrake ≠ .a1)
            (by decide : RSSVar.aMinBrake ≠ .a2), hamin]
      have hω₂_amaxb : 0 < ω₂ .aMaxBrake := by
        simp [ω₂, ξ₂, hω₁_amaxb,
          setAccels_of_ne _ _ _ (by decide : RSSVar.aMaxBrake ≠ .a1)
            (by decide : RSSVar.aMaxBrake ≠ .a2), hamaxb]
      have hω₂_v1 : 0 ≤ ω₂ .v1 := by
        simp only [ω₂, ξ₂, kinematicsTrajectory_v1,
          setAccels_of_ne _ _ _ (by decide : RSSVar.v1 ≠ .a1) (by decide : RSSVar.v1 ≠ .a2),
          setAccels_a1]
        nlinarith
      have hω₂_v2 : 0 ≤ ω₂ .v2 := by
        simp only [ω₂, ξ₂, kinematicsTrajectory_v2,
          setAccels_of_ne _ _ _ (by decide : RSSVar.v2 ≠ .a1) (by decide : RSSVar.v2 ≠ .a2),
          setAccels_a2, hω₁_v2]
        norm_num
      obtain ⟨ν, hpr, hνx1, hνx2⟩ := evalHP_same_two_car_stop hω₂_amin hω₂_amaxb hω₂_v1 hω₂_v2
      refine ⟨ν, ?_, ?_⟩
      · rw [evalHP_minDistProgramHorizonLoop_iff]
        exact ⟨μ₀, ω₂, ⟨by simp [μ₀], fun y hy ↦ by simp [μ₀, Function.update_of_ne hy]⟩,
          evalHP_star_tail (evalHP_star_single hstep1) hstep2, hpr⟩
      · simp only [ω₂, ξ₂, ω₁, ξ₁, μ₀, kinematicsTrajectory_x1, kinematicsTrajectory_x2,
          kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_aMinBrake,
          kinematicsTrajectory_aMaxBrake, setAccels_x1, setAccels_x2, setAccels_v1, setAccels_v2,
          setAccels_aMinBrake, setAccels_aMaxBrake, setAccels_a1, setAccels_a2,
          Function.update_of_ne (by decide : RSSVar.x1 ≠ .t),
          Function.update_of_ne (by decide : RSSVar.x2 ≠ .t),
          Function.update_of_ne (by decide : RSSVar.v1 ≠ .t),
          Function.update_of_ne (by decide : RSSVar.v2 ≠ .t),
          Function.update_of_ne (by decide : RSSVar.aMinBrake ≠ .t),
          Function.update_of_ne (by decide : RSSVar.aMaxBrake ≠ .t), r₁] at hνx1 hνx2
        have hx1_eq : ν .x1 = ω .x1 + ω .v1 * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 +
            (ω .v1 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake) := by
          rw [hνx1]
          field_simp
          ring
        have hx2_eq : ν .x2 = ω .x2 + ω .v2 ^ 2 / (2 * ω .aMaxBrake) := by
          rw [hνx2]
          field_simp
          ring
        have hinner_eq : ω .x2 - ω .x1 = inner - ω .eps := by linarith
        dsimp only [inner] at hinner_eq
        linarith

/-- Helper: across any `(properResponseSame ; kinematicsODE edcSame)*` run, `x₁ + v₁²/(2 a_min)`
is non-increasing and `x₂` is non-decreasing. -/
private theorem properResponseSame_star_bounds {ω ν : State RSSVar}
    (hamin : 0 < ω .aMinBrake) (hv1 : 0 ≤ ω .v1) (hv2 : 0 ≤ ω .v2)
    (hstar : evalHP (.star (.seq properResponseSame (kinematicsODE edcSame))) ω ν) :
    ν .x1 + ν .v1 ^ 2 / (2 * ν .aMinBrake) ≤ ω .x1 + ω .v1 ^ 2 / (2 * ω .aMinBrake) ∧
      ω .x2 ≤ ν .x2 ∧ ν .aMinBrake = ω .aMinBrake ∧ 0 ≤ ν .v1 ∧ 0 ≤ ν .v2 := by
  rw [evalHP_star] at hstar
  induction hstar with
  | refl => exact ⟨le_rfl, le_rfl, rfl, hv1, hv2⟩
  | @tail ξ ζ _ hstep ih =>
    rcases ih with ⟨hstop, hx2, hamin_eq, hξv1, hξv2⟩
    rw [evalHP_seq] at hstep
    rcases hstep with ⟨μ, hpr, hode⟩
    rw [evalHP_properResponseSame_iff] at hpr
    rcases hpr with ⟨ha1, _, hframe⟩
    rw [evalHP_kinematicsODE_iff] at hode
    rcases hode with ⟨r, hr, hdom, rfl⟩
    have hdom_r := hdom r ⟨hr, le_rfl⟩
    rw [evalFormula_edcSame] at hdom_r
    simp only [kinematicsTrajectory_v1, kinematicsTrajectory_v2,
      hframe .v1 (by decide) (by decide), hframe .v2 (by decide) (by decide)] at hdom_r
    have hμamin : μ .aMinBrake = ω .aMinBrake := by
      rw [hframe .aMinBrake (by decide) (by decide), hamin_eq]
    have hc1 : ξ .v1 * r + (1 / 2) * μ .a1 * r ^ 2 +
        (ξ .v1 + μ .a1 * r) ^ 2 / (2 * ω .aMinBrake) ≤ ξ .v1 ^ 2 / (2 * ω .aMinBrake) := by
      rcases ha1 with hbrake | ⟨hv10, ha10⟩
      · rw [hamin_eq] at hbrake
        have hdisp : 0 ≤ ξ .v1 * r + (1 / 2) * μ .a1 * r ^ 2 := by nlinarith [hdom_r.1]
        have hfac : 1 + μ .a1 / ω .aMinBrake ≤ 0 := by
          have : μ .a1 / ω .aMinBrake ≤ -1 := by rw [div_le_iff₀ hamin]; linarith
          linarith
        have hid : (ξ .v1 * r + (1 / 2) * μ .a1 * r ^ 2 +
            (ξ .v1 + μ .a1 * r) ^ 2 / (2 * ω .aMinBrake)) - ξ .v1 ^ 2 / (2 * ω .aMinBrake) =
            (ξ .v1 * r + (1 / 2) * μ .a1 * r ^ 2) * (1 + μ .a1 / ω .aMinBrake) := by
          field_simp; ring
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hdisp hfac]
      · simp [hv10, ha10]
    have hx2_step : 0 ≤ ξ .v2 * r + (1 / 2) * μ .a2 * r ^ 2 := by nlinarith [hdom_r.2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [kinematicsTrajectory_x1, kinematicsTrajectory_v1, kinematicsTrajectory_aMinBrake,
        hframe .x1 (by decide) (by decide), hframe .v1 (by decide) (by decide), hμamin]
      rw [hamin_eq] at hstop
      linarith
    · simp only [kinematicsTrajectory_x2, hframe .x2 (by decide) (by decide),
        hframe .v2 (by decide) (by decide)]
      linarith
    · simp only [kinematicsTrajectory_aMinBrake, hμamin]
    · simp only [kinematicsTrajectory_v1, hframe .v1 (by decide) (by decide)]
      exact hdom_r.1
    · simp only [kinematicsTrajectory_v2, hframe .v2 (by decide) (by decide)]
      exact hdom_r.2

/-- Helper: unpack a `minDistProgram edcSame freeDrivingSame pr` run into the post-control
state `μ₂`, worst-case duration `r`, and subsequent `pr` loop transition. -/
private theorem unpack_same_minDist_run {pr : HP RSSVar} {ω₀ ν : State RSSVar}
    (hprog : evalHP (minDistProgram edcSame freeDrivingSame pr) ω₀ ν) :
    ∃ (μ₂ : State RSSVar) (r : ℝ),
      0 ≤ r ∧
      (r ≤ ω₀ .rho ∧ 0 ≤ ω₀ .v1 + μ₂ .a1 * r ∧ 0 ≤ ω₀ .v2 + μ₂ .a2 * r) ∧
      (-ω₀ .aMaxBrake ≤ μ₂ .a1 ∧ μ₂ .a1 ≤ ω₀ .aMaxAccel) ∧
      (-ω₀ .aMaxBrake ≤ μ₂ .a2 ∧ μ₂ .a2 ≤ ω₀ .aMaxAccel) ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → v ≠ .t → μ₂ v = ω₀ v) ∧
      evalHP (.star (.seq pr (kinematicsODE edcSame))) (kinematicsTrajectory μ₂ r) ν := by
  rw [evalHP_minDistProgram_iff] at hprog
  rcases hprog with ⟨μ₁, μ₂, μ₃, μ₄, hfd, ht0, hode, hpr, hνeq⟩
  rw [hνeq] at hpr
  rw [evalHP_freeDrivingSame_iff] at hfd
  rcases hfd with ⟨ha1, ha2, hframe⟩
  rw [evalHP_kinematicsODE_iff] at hode
  rcases hode with ⟨r, hr, hdom, rfl⟩
  have hdom_r := hdom r ⟨hr, le_rfl⟩
  simp only [evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var, evalFormula_edcSame,
    kinematicsTrajectory_t, kinematicsTrajectory_rho, kinematicsTrajectory_v1,
    kinematicsTrajectory_v2, ht0.1, zero_add] at hdom_r
  have hμ₂_eq : ∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → v ≠ .t → μ₂ v = ω₀ v := fun v h1 h2 h3 ↦ by
    rw [ht0.2 v h3, hframe v h1 h2]
  rw [hμ₂_eq .rho (by decide) (by decide) (by decide),
    hμ₂_eq .v1 (by decide) (by decide) (by decide),
    hμ₂_eq .v2 (by decide) (by decide) (by decide)] at hdom_r
  refine ⟨μ₂, r, hr, hdom_r, ?_, ?_, hμ₂_eq, hpr⟩
  · rwa [ht0.2 .a1 (by decide)]
  · rwa [ht0.2 .a2 (by decide)]

/-- Counterexample to Model 2 Same Longitudinal Optimality with literal Eq. (1) (`main.tex:351`,
missing `ρ²`): for `ρ = 1/2 < 1`, `safeDist_s^{lit} > safeDist_s`, so starting at
`safeDist_s^{lit} - 1/2` cannot reach a collision. -/
theorem same_longitudinal_optimality_literal_eq1_false :
    ¬ Formula.Valid
      (minDistTemplate safeDistSameLiteralTerm edcSame freeDrivingSame properResponseSame) := by
  intro hval
  let ω₀ : State RSSVar := mkRSSState 0 (7 / 2) 0 0 0 0 0 1 2 4 (1 / 2) (1 / 2)
  have h0 := (evalFormula_minDistTemplate _ _ _ _ ω₀).mp (hval.eval ω₀)
  have hinit : evalFormula (minDistInit safeDistSameLiteralTerm edcSame) ω₀ := by
    rw [evalFormula_minDistInit, evalTerm_safeDistSameLiteralTerm, safeDistSameLiteralVal_eq,
      evalFormula_edcSame]
    simp only [ω₀, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
      mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho,
      mkRSSState_eps]
    norm_num
  obtain ⟨ν, hprog, hcoll⟩ := h0 hinit
  obtain ⟨μ₂, r, hr, ⟨hr_le, hv1_r, hv2_r⟩, ⟨_, hμ₂a1⟩, _, hμ₂_eq, hpr⟩ :=
    unpack_same_minDist_run hprog
  simp only [ω₀, mkRSSState_rho, mkRSSState_v1, mkRSSState_v2, mkRSSState_aMaxAccel,
    zero_add] at hr_le hv1_r hv2_r hμ₂a1
  have hbounds := properResponseSame_star_bounds
    (by simp [hμ₂_eq .aMinBrake (by decide) (by decide) (by decide), ω₀])
    (by simp [kinematicsTrajectory_v1, hμ₂_eq .v1 (by decide) (by decide) (by decide), ω₀, hv1_r])
    (by simp [kinematicsTrajectory_v2, hμ₂_eq .v2 (by decide) (by decide) (by decide), ω₀, hv2_r])
    hpr
  have hstop_le : (kinematicsTrajectory μ₂ r) .x1 +
      (kinematicsTrajectory μ₂ r) .v1 ^ 2 / (2 * (kinematicsTrajectory μ₂ r) .aMinBrake) ≤
      5 / 2 := by
    simp only [kinematicsTrajectory_x1, kinematicsTrajectory_v1, kinematicsTrajectory_aMinBrake,
      hμ₂_eq .x1 (by decide) (by decide) (by decide),
      hμ₂_eq .v1 (by decide) (by decide) (by decide),
      hμ₂_eq .aMinBrake (by decide) (by decide) (by decide), ω₀, mkRSSState_x1, mkRSSState_v1,
      mkRSSState_aMinBrake]
    have ha1r : μ₂ .a1 * r ≤ 2 := by nlinarith
    have ha1r2 : μ₂ .a1 * r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg (μ₂ .a1 * r - 2)]
  have hx2_ge : (7 : ℝ) / 2 ≤ (kinematicsTrajectory μ₂ r) .x2 := by
    simp only [kinematicsTrajectory_x2, hμ₂_eq .x2 (by decide) (by decide) (by decide),
      hμ₂_eq .v2 (by decide) (by decide) (by decide), ω₀, mkRSSState_x2, mkRSSState_v2]
    nlinarith
  have hν_sq_nn : 0 ≤ ν .v1 ^ 2 / (2 * ν .aMinBrake) := by
    have hpos : 0 < ν .aMinBrake := by
      rw [hbounds.2.2.1]
      simp [hμ₂_eq .aMinBrake (by decide) (by decide) (by decide), ω₀]
    positivity
  linarith [hbounds.1, hbounds.2.1]

/-- Algebraic monotonicity of the relative-motion Lyapunov potential
`(x₁ - x₂) + (max (v₁ - v₂) 0)² / 6` under `a₁ - a₂ ≤ -3` (or `v₁ = 0 ∧ a₁ = 0` with `v₂ > 0`). -/
private theorem rel_inv_quad_step {u d s : ℝ} (hs : 0 ≤ s)
    (hcase : d ≤ -3 ∨ (u < 0 ∧ d ≤ -2)) :
    (u * s + (1 / 2) * d * s ^ 2) + (max (u + d * s) 0) ^ 2 / 6 ≤
      (max u 0) ^ 2 / 6 := by
  rcases hcase with hd | ⟨hu_neg, hd_neg⟩
  · rcases le_or_gt u 0 with hu_le | hu_pos
    · have hu'_le : u + d * s ≤ 0 := by nlinarith
      rw [max_eq_right hu_le, max_eq_right hu'_le]
      nlinarith
    · rw [max_eq_left hu_pos.le]
      rcases le_or_gt 0 (u + d * s) with hu'_nn | hu'_neg
      · rw [max_eq_left hu'_nn]
        have hdisp : 0 ≤ u * s + (1 / 2) * d * s ^ 2 := by nlinarith
        have hid : (u * s + (1 / 2) * d * s ^ 2) + ((u + d * s) ^ 2 - u ^ 2) / 6 =
            (u * s + (1 / 2) * d * s ^ 2) * (1 + d / 3) := by ring
        have hprod : (u * s + (1 / 2) * d * s ^ 2) * (1 + d / 3) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hdisp (by linarith)
        linarith
      · rw [max_eq_right hu'_neg.le]
        have hquad : 6 * (u * s + (1 / 2) * d * s ^ 2) - u ^ 2 =
            -(3 * s - u) ^ 2 + 3 * (d + 3) * s ^ 2 := by ring
        have hsq1 : 0 ≤ (3 * s - u) ^ 2 := sq_nonneg _
        have hsq2 : 3 * (d + 3) * s ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg s)
        linarith
  · have hu'_neg : u + d * s < 0 := by nlinarith
    rw [max_eq_right hu_neg.le, max_eq_right hu'_neg.le]
    nlinarith

/-- Counterexample to Model 2 Same Longitudinal Optimality with repaired `safeDist_s` and
literal printed Eq. (3) (`main.tex:361`, `a₂ ≥ a_maxBrake`): car 2 accelerates away in proper
response when `v₂ > 0`, making `x₁ > x₂` unreachable. -/
theorem same_longitudinal_optimality_literal_eq3_false :
    ¬ Formula.Valid
      (minDistTemplate safeDistSameTerm edcSame freeDrivingSame properResponseSameLiteral) := by
  intro hval
  let ω₀ : State RSSVar := mkRSSState 0 (11 / 2) 0 4 0 0 0 1 2 4 1 (1 / 2)
  have h0 := (evalFormula_minDistTemplate _ _ _ _ ω₀).mp (hval.eval ω₀)
  have hinit : evalFormula (minDistInit safeDistSameTerm edcSame) ω₀ := by
    rw [evalFormula_minDistInit, evalTerm_safeDistSameTerm, safeDistSameVal_eq,
      evalFormula_edcSame]
    simp [ω₀]
    norm_num
  obtain ⟨ν, hprog, hcoll⟩ := h0 hinit
  obtain ⟨μ₂, r, hr, ⟨hr_le, _, _⟩, ⟨_, hμ₂a1⟩, ⟨hμ₂a2, _⟩, hμ₂_eq, hpr⟩ :=
    unpack_same_minDist_run hprog
  simp only [ω₀, mkRSSState_rho, mkRSSState_aMaxAccel, mkRSSState_aMaxBrake] at hr_le hμ₂a1 hμ₂a2
  let Φ : State RSSVar → ℝ := fun s ↦ (s .x1 - s .x2) + (max (s .v1 - s .v2) 0) ^ 2 / 6
  have hΦ_start : Φ (kinematicsTrajectory μ₂ r) < 0 ∧
      0 < (kinematicsTrajectory μ₂ r) .v2 ∧
      (kinematicsTrajectory μ₂ r) .aMinBrake = 1 ∧
      (kinematicsTrajectory μ₂ r) .aMaxBrake = 2 := by
    simp only [Φ, kinematicsTrajectory_x1, kinematicsTrajectory_x2, kinematicsTrajectory_v1,
      kinematicsTrajectory_v2, kinematicsTrajectory_aMinBrake, kinematicsTrajectory_aMaxBrake,
      hμ₂_eq .x1 (by decide) (by decide) (by decide),
      hμ₂_eq .x2 (by decide) (by decide) (by decide),
      hμ₂_eq .v1 (by decide) (by decide) (by decide),
      hμ₂_eq .v2 (by decide) (by decide) (by decide),
      hμ₂_eq .aMinBrake (by decide) (by decide) (by decide),
      hμ₂_eq .aMaxBrake (by decide) (by decide) (by decide), ω₀, mkRSSState_x1, mkRSSState_x2,
      mkRSSState_v1, mkRSSState_v2, mkRSSState_aMinBrake, mkRSSState_aMaxBrake]
    refine ⟨?_, by nlinarith, trivial, trivial⟩
    have hgap : (0 + 0 * r + (1 / 2) * μ₂ .a1 * r ^ 2) -
        (11 / 2 + 4 * r + (1 / 2) * μ₂ .a2 * r ^ 2) ≤ -11 / 2 := by nlinarith
    have hrel_le : max ((0 + μ₂ .a1 * r) - (4 + μ₂ .a2 * r)) 0 ≤ 2 := by
      apply max_le _ (by norm_num)
      nlinarith
    have hrel_nn : 0 ≤ max ((0 + μ₂ .a1 * r) - (4 + μ₂ .a2 * r)) 0 := le_max_right _ _
    have hsq_le : (max ((0 + μ₂ .a1 * r) - (4 + μ₂ .a2 * r)) 0) ^ 2 / 6 ≤ 4 / 6 := by nlinarith
    linarith
  have hΦ_inv : Φ ν < 0 := by
    clear hcoll hprog
    rw [evalHP_star] at hpr
    have hres : Φ ν < 0 ∧ 0 < ν .v2 ∧ ν .aMinBrake = 1 ∧ ν .aMaxBrake = 2 := by
      induction hpr with
      | refl => exact hΦ_start
      | @tail ξ ζ _ hstep ih =>
        rcases ih with ⟨hΦξ, hξv2, hξamin, hξamaxb⟩
        rw [evalHP_seq] at hstep
        rcases hstep with ⟨μ, hpr1, hode1⟩
        rw [evalHP_properResponseSameLiteral_iff] at hpr1
        rcases hpr1 with ⟨ha1, ha2, hfr⟩
        rw [evalHP_kinematicsODE_iff] at hode1
        rcases hode1 with ⟨s, hs, _, rfl⟩
        have hμa2 : 2 ≤ μ .a2 := by
          rcases ha2 with hge | ⟨hv20, _⟩ <;> linarith
        have hζv2 : 0 < (kinematicsTrajectory μ s) .v2 := by
          simp only [kinematicsTrajectory_v2, hfr .v2 (by decide) (by decide)]
          nlinarith
        have hΦ_le : Φ (kinematicsTrajectory μ s) ≤ Φ ξ := by
          simp only [Φ, kinematicsTrajectory_x1, kinematicsTrajectory_x2, kinematicsTrajectory_v1,
            kinematicsTrajectory_v2, hfr .x1 (by decide) (by decide),
            hfr .x2 (by decide) (by decide), hfr .v1 (by decide) (by decide),
            hfr .v2 (by decide) (by decide)]
          have hcase : μ .a1 - μ .a2 ≤ -3 ∨ (ξ .v1 - ξ .v2 < 0 ∧ μ .a1 - μ .a2 ≤ -2) := by
            rcases ha1 with hbrake | ⟨hv10, ha10⟩
            · exact Or.inl (by linarith)
            · exact Or.inr ⟨by linarith, by linarith⟩
          have hstep_ineq := rel_inv_quad_step hs hcase
          have hgap_eq : (ξ .x1 + ξ .v1 * s + (1 / 2) * μ .a1 * s ^ 2) -
              (ξ .x2 + ξ .v2 * s + (1 / 2) * μ .a2 * s ^ 2) =
              (ξ .x1 - ξ .x2) + ((ξ .v1 - ξ .v2) * s + (1 / 2) * (μ .a1 - μ .a2) * s ^ 2) := by
            ring
          have hv_eq : (ξ .v1 + μ .a1 * s) - (ξ .v2 + μ .a2 * s) =
              (ξ .v1 - ξ .v2) + (μ .a1 - μ .a2) * s := by ring
          rw [hgap_eq, hv_eq]
          linarith
        refine ⟨lt_of_le_of_lt hΦ_le hΦξ, hζv2, ?_, ?_⟩
        · simp only [kinematicsTrajectory_aMinBrake,
            hfr .aMinBrake (by decide) (by decide), hξamin]
        · simp only [kinematicsTrajectory_aMaxBrake,
            hfr .aMaxBrake (by decide) (by decide), hξamaxb]
    exact hres.1
  have hsq_nn : 0 ≤ (max (ν .v1 - ν .v2) 0) ^ 2 / 6 := by positivity
  dsimp only [Φ] at hΦ_inv
  linarith

/-- Counterexample showing that Model 2's single-ODE `worst case` phase STILL fails for
`0 < v₂ < ρ · a_maxBrake` even with BOTH repaired `safeDist_s` and repaired `properResponse_s`:
with `a_minBrake = 1, a_maxBrake = 2, a_maxAccel = 1, ρ = 2, v₁ = 0, v₂ = 1, ε = 1/2`,
`x₁ = 0, x₂ = 13/4`, every execution of `minDistProgram` keeps `x₁ < x₂`. -/
theorem same_longitudinal_optimality_single_ode_false :
    ¬ Formula.Valid
      (minDistTemplate safeDistSameTerm edcSame freeDrivingSame properResponseSame) := by
  intro hval
  let ω₀ : State RSSVar := mkRSSState 0 (13 / 4) 0 1 0 0 0 1 2 1 2 (1 / 2)
  have h0 := (evalFormula_minDistTemplate _ _ _ _ ω₀).mp (hval.eval ω₀)
  have hinit : evalFormula (minDistInit safeDistSameTerm edcSame) ω₀ := by
    rw [evalFormula_minDistInit, evalTerm_safeDistSameTerm, safeDistSameVal_eq,
      evalFormula_edcSame]
    simp [ω₀]
    norm_num
  obtain ⟨ν, hprog, hcoll⟩ := h0 hinit
  obtain ⟨μ₂, r, hr, ⟨hr_le, hv1_r, hv2_r⟩, ⟨_, hμ₂a1⟩, _, hμ₂_eq, hpr⟩ :=
    unpack_same_minDist_run hprog
  simp only [ω₀, mkRSSState_rho, mkRSSState_v1, mkRSSState_v2, mkRSSState_aMaxAccel,
    zero_add] at hr_le hv1_r hv2_r hμ₂a1
  have hbounds := properResponseSame_star_bounds
    (by simp [hμ₂_eq .aMinBrake (by decide) (by decide) (by decide), ω₀])
    (by simp [kinematicsTrajectory_v1, hμ₂_eq .v1 (by decide) (by decide) (by decide), ω₀, hv1_r])
    (by simp [kinematicsTrajectory_v2, hμ₂_eq .v2 (by decide) (by decide) (by decide), ω₀, hv2_r])
    hpr
  have hstop_le : (kinematicsTrajectory μ₂ r) .x1 +
      (kinematicsTrajectory μ₂ r) .v1 ^ 2 / (2 * (kinematicsTrajectory μ₂ r) .aMinBrake) ≤
      r ^ 2 := by
    simp only [kinematicsTrajectory_x1, kinematicsTrajectory_v1, kinematicsTrajectory_aMinBrake,
      hμ₂_eq .x1 (by decide) (by decide) (by decide),
      hμ₂_eq .v1 (by decide) (by decide) (by decide),
      hμ₂_eq .aMinBrake (by decide) (by decide) (by decide), ω₀, mkRSSState_x1, mkRSSState_v1,
      mkRSSState_aMinBrake]
    have ha1r : μ₂ .a1 * r ≤ r := by nlinarith
    have ha1r2 : μ₂ .a1 * r ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg (μ₂ .a1 * r - r)]
  have hx2_ge : (13 : ℝ) / 4 + r / 2 ≤ (kinematicsTrajectory μ₂ r) .x2 := by
    simp only [kinematicsTrajectory_x2, hμ₂_eq .x2 (by decide) (by decide) (by decide),
      hμ₂_eq .v2 (by decide) (by decide) (by decide), ω₀, mkRSSState_x2, mkRSSState_v2]
    nlinarith
  have hquad_gap : r ^ 2 < 13 / 4 + r / 2 := by nlinarith
  have hν_sq_nn : 0 ≤ ν .v1 ^ 2 / (2 * ν .aMinBrake) := by
    have hpos : 0 < ν .aMinBrake := by
      rw [hbounds.2.2.1]
      simp [hμ₂_eq .aMinBrake (by decide) (by decide) (by decide), ω₀]
    positivity
  linarith [hbounds.1, hbounds.2.1]

/-- Non-degenerate intended-domain joint-hypothesis witness for `same_longitudinal_optimality`
(`x₁ < x₂`, `v₁ > 0`, `v₂ ≥ ρ · a_maxBrake > 0`, `ε > 0`). -/
theorem same_longitudinal_optimality_init_nonvacuous :
    ∃ ω : State RSSVar,
      evalFormula (minDistInit safeDistSameTerm edcSame) ω ∧
      ω .x1 < ω .x2 ∧ 0 < ω .v1 ∧ ω .rho * ω .aMaxBrake ≤ ω .v2 ∧ 0 < ω .v2 := by
  refine ⟨mkRSSState 0 26 6 4 0 0 0 1 2 1 1 1, ?_, by simp, by simp, by simp; norm_num, by simp⟩
  rw [evalFormula_minDistInit, evalTerm_safeDistSameTerm, safeDistSameVal_eq, evalFormula_edcSame]
  simp only [mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
    mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho,
    mkRSSState_eps]
  norm_num

end SameLongitudinalOptimality

section OppositeLongitudinalOptimality

private theorem opp_optimality_of_sep_le {ω : State RSSVar}
    (hamin : 0 < ω .aMinBrake) (hlt : ω .aMinBrake < ω .aMaxBrake)
    (hamax : 0 < ω .aMaxAccel) (hrho : 0 < ω .rho)
    (hv1 : 0 ≤ ω .v1) (hv2 : ω .v2 ≤ 0)
    (hsep_lt : ω .x2 - ω .x1 < safeDistOppVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxAccel)
      (ω .rho)) :
    ∃ ν, evalHP (minDistProgram edcOpp freeDrivingOpp properResponseOpp) ω ν ∧ ν .x2 < ν .x1 := by
  let μ₁ : State RSSVar := setAccels ω (ω .aMaxAccel) (-ω .aMaxAccel)
  let μ₂ : State RSSVar := setAccelsResetT ω (ω .aMaxAccel) (-ω .aMaxAccel)
  let μ₃ : State RSSVar := kinematicsTrajectory μ₂ (ω .rho)
  have hamaxb : 0 < ω .aMaxBrake := lt_trans hamin hlt
  have hμ₃_amin : 0 < μ₃ .aMinBrake := by
    simpa [μ₃, μ₂, setAccelsResetT_aMinBrake] using hamin
  have hμ₃_v1 : 0 ≤ μ₃ .v1 := by
    simp only [μ₃, μ₂, kinematicsTrajectory_v1, setAccelsResetT_v1, setAccelsResetT_a1]
    positivity
  have hμ₃_v2 : μ₃ .v2 ≤ 0 := by
    simp only [μ₃, μ₂, kinematicsTrajectory_v2, setAccelsResetT_v2, setAccelsResetT_a2]
    nlinarith
  obtain ⟨ν, hpr, hνx1, hνx2⟩ := evalHP_opp_two_car_stop hμ₃_amin hμ₃_v1 hμ₃_v2
  refine ⟨ν, ?_, ?_⟩
  · rw [evalHP_minDistProgram_iff]
    refine ⟨μ₁, μ₂, μ₃, ν, ?_, evalHP_kinematics_setAccelsResetT ω _ _, ?_, hpr, rfl⟩
    · rw [evalHP_freeDrivingOpp_iff]
      refine ⟨⟨by simp [μ₁, setAccels_a1]; linarith, by simp [μ₁, setAccels_a1]⟩,
        ⟨by simp [μ₁, setAccels_a2], by simp [μ₁, setAccels_a2]; linarith⟩,
        fun v h1 h2 ↦ setAccels_of_ne ω _ _ h1 h2⟩
    · rw [evalHP_kinematicsODE_iff]
      refine ⟨ω .rho, hrho.le, ?_, rfl⟩
      intro τ hτ
      simp only [evalFormula_and, evalFormula_cmp, CmpOp.eval_le, evalTerm_var,
        evalFormula_edcOpp, kinematicsTrajectory_t, kinematicsTrajectory_rho,
        kinematicsTrajectory_v1, kinematicsTrajectory_v2, μ₂, setAccelsResetT_t,
        setAccelsResetT_rho, setAccelsResetT_v1, setAccelsResetT_v2, setAccelsResetT_a1,
        setAccelsResetT_a2, zero_add]
      exact ⟨hτ.2, by nlinarith [hτ.1], by nlinarith [hτ.1]⟩
  · simp only [μ₃, μ₂, kinematicsTrajectory_x1, kinematicsTrajectory_x2,
      kinematicsTrajectory_v1, kinematicsTrajectory_v2, kinematicsTrajectory_aMinBrake,
      setAccelsResetT_x1, setAccelsResetT_x2, setAccelsResetT_v1, setAccelsResetT_v2,
      setAccelsResetT_a1, setAccelsResetT_a2, setAccelsResetT_aMinBrake] at hνx1 hνx2
    rw [safeDistOppVal_of_nonpos hv2] at hsep_lt
    have hdiff_eq : ν .x1 - ν .x2 =
        (ω .x1 - ω .x2) +
          ((ω .v1 * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 +
            (ω .v1 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake)) +
          ((-ω .v2) * ω .rho + (1 / 2) * ω .aMaxAccel * ω .rho ^ 2 +
            (-ω .v2 + ω .rho * ω .aMaxAccel) ^ 2 / (2 * ω .aMinBrake))) := by
      rw [hνx1, hνx2]
      field_simp
      ring
    linarith

/-- **Theorem 4 (Opposite Longitudinal Optimality)** (`main.tex:459--465`, repaired `safeDist_o`):
unconditionally for all `v₁ ≥ 0, v₂ ≤ 0, ε > 0`, starting at separation `safeDist_o - ε` reaches
a collision `x₁ > x₂` in Model 2. -/
theorem opp_longitudinal_optimality :
    Formula.Valid
      (minDistTemplate safeDistOppTerm edcOpp freeDrivingOpp properResponseOpp) := by
  rw [Formula.valid_iff]
  intro ω
  rw [evalFormula_minDistTemplate, evalFormula_minDistInit, evalTerm_safeDistOppTerm,
    evalFormula_edcOpp]
  rintro ⟨⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩, heps, hsep⟩
  exact opp_optimality_of_sep_le hamin hlt hamax hrho hv1 hv2 (by linarith)

/-- Opposite Longitudinal Optimality also holds for the literal printed Eq. (5)
(`safeDistOppLiteralTerm`), because `safeDist_o^{lit} ≤ safeDist_o` whenever `v₂ ≤ 0`. -/
theorem opp_longitudinal_optimality_literal_eq5 :
    Formula.Valid
      (minDistTemplate safeDistOppLiteralTerm edcOpp freeDrivingOpp properResponseOpp) := by
  rw [Formula.valid_iff]
  intro ω
  rw [evalFormula_minDistTemplate, evalFormula_minDistInit, evalTerm_safeDistOppLiteralTerm,
    evalFormula_edcOpp]
  rintro ⟨⟨hamin, hlt, hamax, hrho⟩, ⟨hv1, hv2⟩, heps, hsep⟩
  have hle : safeDistOppLiteralVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxAccel) (ω .rho) ≤
      safeDistOppVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxAccel) (ω .rho) := by
    rw [safeDistOppLiteralVal_of_nonpos hv2, safeDistOppVal_of_nonpos hv2]
    nlinarith
  exact opp_optimality_of_sep_le hamin hlt hamax hrho hv1 hv2 (by linarith)

/-- Non-degenerate intended-domain joint-hypothesis witness for `opp_longitudinal_optimality`
(`x₁ < x₂`, `v₁ > 0`, `v₂ < 0`, `ε > 0`). -/
theorem opp_longitudinal_optimality_init_nonvacuous :
    ∃ ω : State RSSVar,
      evalFormula (minDistInit safeDistOppTerm edcOpp) ω ∧
      ω .x1 < ω .x2 ∧ 0 < ω .v1 ∧ ω .v2 < 0 := by
  refine ⟨mkRSSState 0 13 2 (-2) 0 0 0 1 2 1 1 1, ?_, by simp, by simp, by simp⟩
  rw [evalFormula_minDistInit, evalTerm_safeDistOppTerm,
    safeDistOppVal_of_nonpos (by norm_num), evalFormula_edcOpp]
  simp only [mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
    mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho,
    mkRSSState_eps]
  norm_num

end OppositeLongitudinalOptimality

end Papers.arxiv_2305_08812
