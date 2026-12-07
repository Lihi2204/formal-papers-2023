module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vipul K. Sharma, S. Sivaranjani, "Safe
   Control Design through Risk-Tunable Control Barrier Functions", arXiv:2309.10251 (v1),
   https://arxiv.org/abs/2309.10251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10251.ScenarioDesign
public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quadrotor Obstacle-Avoidance Case Study (`Section 4`)

Formalization of the quadrotor obstacle-avoidance case study in Section 4 of *Safe Control Design
through Risk-Tunable Control Barrier Functions* (`arXiv:2309.10251v1`), built on
`Papers.arxiv_2309_10251.ScenarioDesign`, `PaperLib.Dynamics.RigidBody.EulerAngles`, and
`Mathlib.LinearAlgebra.Matrix.PosDef`:

1. **Z-X-Y quadrotor rotation matrix**: `quadRotationMatrix`, explicit
   entry-by-entry identity `quadRotationMatrix_entries`, and `SO(3)` membership
   `quadRotationMatrix_mem_specialOrthogonalGroup`.
2. **Double-integrator dynamics and small-angle acceleration**: `quadDynamicsA`,
   `quadDynamicsBRepaired`, `quadDynamicsBLiteral`, `quadDynamics_repaired_eq`,
   `quadDynamics_literal_errata`, `quadDesiredAccel`, `quadAttitudeFromAccel`, and
   `quadDesiredAccel_attitude_inversion`.
3. **Super-ellipsoidal CBF, ECBF, and Proposition IV.1**: `quadSuperEllipsoidCbf`,
   `quadEcbfP`, `quadEcbfTildeQ`, exact first and second time derivatives
   (`hasDerivAt_quadSuperEllipsoidCbf`, `hasDerivAt_deriv_quadSuperEllipsoidCbf`),
   `quadEcbfLossLiteral` vs. `quadEcbfLossRepaired`, `prop_ecbf_repaired_iff`,
   `prop_ecbf_repaired_traj_iff`, `prop_ecbf_literal_counterexample`,
   `continuous_quadEcbfLossRepaired`, and `convexOn_quadEcbfLossRepaired`.
4. **Quadrotor scenario program `(RCP^t_N)_q`**: `quadRcpCost`,
   `convexOn_quadRcpCost`, `strictConvexOn_quadRcpCost`, and `quadRcp_isConvexControlDesign`.
5. **Table I exact sample-complexity ceiling values**: exact `Nat.ceil`
   identities for `ε ∈ {0.1, 0.05, 0.01, 0.001}` with `β = 0.01`, `m = 2`, and the discrepancy
   proof `table_sample_complexity_literal_discrepancy`.

## Source correspondence

Anchored to `Draft-Safe-RL-Scenario.tex`:
- Rotation matrix (Eq. (9), `Draft-Safe-RL-Scenario.tex:517–525`):
  `quadRotationMatrix`, `quadRotationMatrix_entries`,
  `quadRotationMatrix_mem_specialOrthogonalGroup`.
- Double-integrator dynamics (Eq. (10),
  `Draft-Safe-RL-Scenario.tex:538–553`): `quadDynamicsA`, `quadDynamicsBRepaired`,
  `quadDynamicsBLiteral`, `quadDynamics_repaired_eq`, `quadDynamics_literal_errata`.
- Small-angle acceleration (Eq. (11),
  `Draft-Safe-RL-Scenario.tex:560–570`): `quadDesiredAccel`, `quadAttitudeFromAccel`,
  `quadDesiredAccel_attitude_inversion`.
- Super-ellipsoidal CBF and ECBF (Eq. (12)–(13), Proposition IV.1,
  `Draft-Safe-RL-Scenario.tex:695–729`):
  `quadSuperEllipsoidCbf`, `quadEcbfP`, `quadEcbfTildeQ`, `hasDerivAt_quadSuperEllipsoidCbf`,
  `hasDerivAt_deriv_quadSuperEllipsoidCbf`, `quadEcbfLossLiteral`, `quadEcbfLossRepaired`,
  `prop_ecbf_repaired_iff`, `prop_ecbf_repaired_traj_iff`, `prop_ecbf_literal_counterexample`,
  `continuous_quadEcbfLossRepaired`, `convexOn_quadEcbfLossRepaired`.
- Quadrotor scenario program (Eq. (14),
  `Draft-Safe-RL-Scenario.tex:735–746`): `quadRcpCost`, `convexOn_quadRcpCost`,
  `strictConvexOn_quadRcpCost`, `quadRcp_isConvexControlDesign`.
- Sample-complexity Table I (`Draft-Safe-RL-Scenario.tex:787–801`):
  `table_sample_complexity_eps_01`, `table_sample_complexity_eps_005`,
  `table_sample_complexity_eps_001`, `table_sample_complexity_eps_0001`,
  `table_sample_complexity_literal_discrepancy`.

## Formalization Notes

- `Draft-Safe-RL-Scenario.tex:538–553` (Eq. (10)) writes
  `x = [ṙ; r̈]` instead of `[r; ṙ]` and writes the bottom block of `B` as the all-ones matrix
  `1_{3×3}` instead of the identity `I_3` (`quadDynamics_literal_errata`).
- `Draft-Safe-RL-Scenario.tex:712` (Proposition IV.1) writes
  `Q = K_2 P ṙ - K_1 h̄(r) + ṙ^T Q̃ ṙ` with a minus sign before `K_1 h̄(r)`, contradicting
  Eq. (13) (`ḧ + K_1 h̄ + K_2 ḣ ≥ 0`), which requires `+ K_1 h̄(r)`
  (`prop_ecbf_literal_counterexample`, `prop_ecbf_repaired_iff`).
- `Draft-Safe-RL-Scenario.tex:746` writes `F, G ∈ ℝ^3` where `3 × 3` matrices
  `F, G ∈ ℝ^{3×3}` are intended.
- `Draft-Safe-RL-Scenario.tex:795–798` (Table I) matches
  `Nat.ceil (sampleComplexityBoundRepaired ε (1/100) 2)` and contradicts
  `sampleComplexityBoundLiteral` (`table_sample_complexity_literal_discrepancy`).
-/

public section

namespace Papers.arxiv_2309_10251

open Matrix Set

/-! ### 1. Z-X-Y Quadrotor Rotation Matrix -/

section QuadrotorRotation

/-- Body-to-world Z-X-Y Euler-angle rotation matrix `\mathcal{R}_{wb}`
for roll `φ`, pitch `θ`, and yaw `ψ`. -/
noncomputable def quadRotationMatrix (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ ψ * Dynamics.rotMatX φ * Dynamics.rotMatY θ

/-- Definitional unfolding of `quadRotationMatrix`. -/
theorem quadRotationMatrix_def (φ θ ψ : ℝ) :
    quadRotationMatrix φ θ ψ =
      Dynamics.rotMatZ ψ * Dynamics.rotMatX φ * Dynamics.rotMatY θ := by
  rfl

/-- Entrywise evaluation of `quadRotationMatrix`. -/
@[simp, grind =]
theorem quadRotationMatrix_apply (φ θ ψ : ℝ) (i j : Fin 3) :
    quadRotationMatrix φ θ ψ i j =
      (Dynamics.rotMatZ ψ * Dynamics.rotMatX φ * Dynamics.rotMatY θ) i j := by
  rfl

/-- Explicit entry-by-entry formula for `\mathcal{R}_{wb}` matching Eq. (9). -/
theorem quadRotationMatrix_entries (φ θ ψ : ℝ) :
    quadRotationMatrix φ θ ψ =
      Matrix.of
        ![![Real.cos ψ * Real.cos θ - Real.sin φ * Real.sin ψ * Real.sin θ,
            -Real.cos φ * Real.sin ψ,
            Real.cos ψ * Real.sin θ + Real.cos θ * Real.sin φ * Real.sin ψ],
          ![Real.cos θ * Real.sin ψ + Real.cos ψ * Real.sin φ * Real.sin θ,
            Real.cos φ * Real.cos ψ,
            Real.sin ψ * Real.sin θ - Real.cos ψ * Real.cos θ * Real.sin φ],
          ![-Real.cos φ * Real.sin θ,
            Real.sin φ,
            Real.cos φ * Real.cos θ]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quadRotationMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Dynamics.rotMatZ_apply, Dynamics.rotMatX_apply, Dynamics.rotMatY_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    ring

/-- Every Z-X-Y quadrotor rotation matrix lies in `SO(3)`. -/
theorem quadRotationMatrix_mem_specialOrthogonalGroup (φ θ ψ : ℝ) :
    quadRotationMatrix φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [quadRotationMatrix_def]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup ψ)
      (Dynamics.rotMatX_mem_specialOrthogonalGroup φ))
    (Dynamics.rotMatY_mem_specialOrthogonalGroup θ)

end QuadrotorRotation

/-! ### 2. Double-Integrator Dynamics and Small-Angle Acceleration -/

section QuadrotorDynamics

/-- State transition matrix `A = [0, I_3; 0, 0]` of the 3D double-integrator quadrotor model. -/
def quadDynamicsA : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 3 = (j : ℕ) then 1 else 0

/-- Definitional unfolding of `quadDynamicsA`. -/
theorem quadDynamicsA_def :
    quadDynamicsA = Matrix.of fun (i j : Fin 6) ↦ if (i : ℕ) + 3 = (j : ℕ) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `quadDynamicsA`. -/
@[simp, grind =]
theorem quadDynamicsA_apply (i j : Fin 6) :
    quadDynamicsA i j = if (i : ℕ) + 3 = (j : ℕ) then 1 else 0 := by
  rfl

/-- Repaired input matrix `B = [0; I_3]` for the 3D double-integrator quadrotor dynamics. -/
def quadDynamicsBRepaired : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 3 then 1 else 0

/-- Definitional unfolding of `quadDynamicsBRepaired`. -/
theorem quadDynamicsBRepaired_def :
    quadDynamicsBRepaired =
      Matrix.of fun (i : Fin 6) (j : Fin 3) ↦ if (i : ℕ) = (j : ℕ) + 3 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `quadDynamicsBRepaired`. -/
@[simp, grind =]
theorem quadDynamicsBRepaired_apply (i : Fin 6) (j : Fin 3) :
    quadDynamicsBRepaired i j = if (i : ℕ) = (j : ℕ) + 3 then 1 else 0 := by
  rfl

/-- Literally printed input matrix `B = [0; 1_{3×3}]` in Eq. (10) with an
all-ones bottom block. -/
def quadDynamicsBLiteral : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i _ ↦ if 3 ≤ (i : ℕ) then 1 else 0

/-- Definitional unfolding of `quadDynamicsBLiteral`. -/
theorem quadDynamicsBLiteral_def :
    quadDynamicsBLiteral =
      Matrix.of fun (i : Fin 6) (_ : Fin 3) ↦ if 3 ≤ (i : ℕ) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `quadDynamicsBLiteral`. -/
@[simp, grind =]
theorem quadDynamicsBLiteral_apply (i : Fin 6) (j : Fin 3) :
    quadDynamicsBLiteral i j = if 3 ≤ (i : ℕ) then 1 else 0 := by
  rfl

/-- Repaired double-integrator identity: `A [r; v] + B_repaired u = [v; u]`. -/
theorem quadDynamics_repaired_eq (r v u : Fin 3 → ℝ) :
    quadDynamicsA *ᵥ Fin.append r v + quadDynamicsBRepaired *ᵥ u = Fin.append v u := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, Fin.append,
      Fin.addCases]

/-- The literally printed input matrix `B = [0; 1_{3×3}]` couples all three acceleration channels
to the sum `u 0 + u 1 + u 2`. -/
theorem quadDynamicsBLiteral_mulVec (u : Fin 3 → ℝ) :
    quadDynamicsBLiteral *ᵥ u =
      Fin.append (0 : Fin 3 → ℝ) (fun _ : Fin 3 ↦ u 0 + u 1 + u 2) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.append, Fin.addCases, add_assoc]

/-- Counterexample witnessing the printed mismatch in Eq. (10)
(`Draft-Safe-RL-Scenario.tex:538–553`): the literally printed all-ones block `B = [0; 1_{3×3}]`
fails to reproduce `[0; u]` on `u = ![1, 0, 0]`, and applying `A` to the literally printed state
`x = [ṙ; r̈]` fails to yield the double-integrator derivative `[ṙ; u]`. -/
theorem quadDynamics_literal_errata :
    quadDynamicsBLiteral *ᵥ ![1, 0, 0] ≠ Fin.append (0 : Fin 3 → ℝ) ![1, 0, 0] ∧
      ∃ rDot rDDot u : Fin 3 → ℝ,
        quadDynamicsA *ᵥ Fin.append rDot rDDot + quadDynamicsBRepaired *ᵥ u ≠
          Fin.append rDot u := by
  refine ⟨fun h ↦ ?_, 0, ![1, 0, 0], 0, fun h ↦ ?_⟩
  · have h4 := congrFun h 4
    rw [quadDynamicsBLiteral_mulVec] at h4
    simp [Fin.append, Fin.addCases] at h4
  · rw [quadDynamics_repaired_eq] at h
    have h0 := congrFun h 0
    simp [Fin.append, Fin.addCases] at h0

/-- Small-angle desired translational acceleration map (Eq. (11),
`Draft-Safe-RL-Scenario.tex:560–570`) from desired roll `φd`, pitch `θd`, yaw `ψd`, and four
rotor thrusts `F` with gravity `g` and mass `m_q`. -/
noncomputable def quadDesiredAccel (g m_q φd θd ψd : ℝ) (F : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![g * (θd * Real.cos ψd + φd * Real.sin ψd),
    g * (θd * Real.sin ψd - φd * Real.cos ψd),
    (∑ i : Fin 4, F i) / m_q - g]

/-- Definitional unfolding of `quadDesiredAccel`. -/
theorem quadDesiredAccel_def (g m_q φd θd ψd : ℝ) (F : Fin 4 → ℝ) :
    quadDesiredAccel g m_q φd θd ψd F =
      ![g * (θd * Real.cos ψd + φd * Real.sin ψd),
        g * (θd * Real.sin ψd - φd * Real.cos ψd),
        (∑ i : Fin 4, F i) / m_q - g] := by
  rfl

/-- Componentwise evaluation of `quadDesiredAccel`. -/
@[simp, grind =]
theorem quadDesiredAccel_apply (g m_q φd θd ψd : ℝ) (F : Fin 4 → ℝ) (i : Fin 3) :
    quadDesiredAccel g m_q φd θd ψd F i =
      (![g * (θd * Real.cos ψd + φd * Real.sin ψd),
         g * (θd * Real.sin ψd - φd * Real.cos ψd),
         (∑ j : Fin 4, F j) / m_q - g] : Fin 3 → ℝ) i := by
  rfl

/-- Algebraic inversion of compiled Eq. (11)
(`Draft-Safe-RL-Scenario.tex:560–570`): desired roll `φd`, pitch `θd`, and total thrust `F_tot`
recovered from desired acceleration `u` and yaw `ψd`. -/
noncomputable def quadAttitudeFromAccel (g m_q ψd : ℝ) (u : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  ((u 0 * Real.sin ψd - u 1 * Real.cos ψd) / g,
   (u 0 * Real.cos ψd + u 1 * Real.sin ψd) / g,
   m_q * (u 2 + g))

/-- Definitional unfolding of `quadAttitudeFromAccel`. -/
theorem quadAttitudeFromAccel_def (g m_q ψd : ℝ) (u : Fin 3 → ℝ) :
    quadAttitudeFromAccel g m_q ψd u =
      ((u 0 * Real.sin ψd - u 1 * Real.cos ψd) / g,
       (u 0 * Real.cos ψd + u 1 * Real.sin ψd) / g,
       m_q * (u 2 + g)) := by
  rfl

/-- Pointwise evaluation of `quadAttitudeFromAccel`. -/
@[simp, grind =]
theorem quadAttitudeFromAccel_apply (g m_q ψd : ℝ) (u : Fin 3 → ℝ) :
    quadAttitudeFromAccel g m_q ψd u =
      ((u 0 * Real.sin ψd - u 1 * Real.cos ψd) / g,
       (u 0 * Real.cos ψd + u 1 * Real.sin ψd) / g,
       m_q * (u 2 + g)) := by
  rfl

/-- Exact invertibility of compiled Eq. (11)
(`Draft-Safe-RL-Scenario.tex:560–570`): for nonzero gravity `g` and mass `m_q`, substituting the
roll and pitch angles from `quadAttitudeFromAccel` together with total rotor thrust
`∑ i, F i = m_q * (u 2 + g)` into `quadDesiredAccel` recovers `u`. -/
theorem quadDesiredAccel_attitude_inversion {g m_q ψd : ℝ} (hg : g ≠ 0) (hm : m_q ≠ 0)
    (u : Fin 3 → ℝ) (F : Fin 4 → ℝ)
    (hF : ∑ i : Fin 4, F i = (quadAttitudeFromAccel g m_q ψd u).2.2) :
    quadDesiredAccel g m_q
      (quadAttitudeFromAccel g m_q ψd u).1
      (quadAttitudeFromAccel g m_q ψd u).2.1
      ψd F = u := by
  ext i
  fin_cases i
  · simp only [quadDesiredAccel_apply, quadAttitudeFromAccel_apply, Matrix.cons_val_zero,
      Fin.zero_eta, Fin.isValue]
    have htrig := Real.cos_sq_add_sin_sq ψd
    field_simp [hg]
    linear_combination u 0 * htrig
  · simp only [quadDesiredAccel_apply, quadAttitudeFromAccel_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.mk_one, Fin.isValue]
    have htrig := Real.cos_sq_add_sin_sq ψd
    field_simp [hg]
    linear_combination u 1 * htrig
  · simp only [quadDesiredAccel_apply, quadAttitudeFromAccel_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk, Fin.isValue] at hF ⊢
    rw [hF]
    field_simp [hm]
    ring

end QuadrotorDynamics

/-! ### 3. Super-Ellipsoidal CBF, ECBF, and Proposition IV.1 -/

section SuperEllipsoidEcbf

/-- Super-ellipsoidal obstacle-avoidance CBF `\bar h(r)`. -/
noncomputable def quadSuperEllipsoidCbf
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((r 0 - r_obs 0 - d) / a) ^ 4 + ((r 1 - r_obs 1 - d) / b) ^ 4 +
    ((r 2 - r_obs 2 - d) / c) ^ 4 - r_s

/-- Definitional unfolding of `quadSuperEllipsoidCbf`. -/
theorem quadSuperEllipsoidCbf_def
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s d : ℝ) :
    quadSuperEllipsoidCbf r_obs a b c r_s d = fun r ↦
      ((r 0 - r_obs 0 - d) / a) ^ 4 + ((r 1 - r_obs 1 - d) / b) ^ 4 +
        ((r 2 - r_obs 2 - d) / c) ^ 4 - r_s := by
  rfl

/-- Pointwise evaluation of `quadSuperEllipsoidCbf`. -/
@[simp, grind =]
theorem quadSuperEllipsoidCbf_apply
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    quadSuperEllipsoidCbf r_obs a b c r_s d r =
      ((r 0 - r_obs 0 - d) / a) ^ 4 + ((r 1 - r_obs 1 - d) / b) ^ 4 +
        ((r 2 - r_obs 2 - d) / c) ^ 4 - r_s := by
  rfl

/-- Gradient vector `P` of `quadSuperEllipsoidCbf`. -/
noncomputable def quadEcbfP
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![4 * (r 0 - r_obs 0 - d) ^ 3 / a ^ 4,
      4 * (r 1 - r_obs 1 - d) ^ 3 / b ^ 4,
      4 * (r 2 - r_obs 2 - d) ^ 3 / c ^ 4]

/-- Definitional unfolding of `quadEcbfP`. -/
theorem quadEcbfP_def
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    quadEcbfP r_obs a b c d r =
      WithLp.toLp 2
        ![4 * (r 0 - r_obs 0 - d) ^ 3 / a ^ 4,
          4 * (r 1 - r_obs 1 - d) ^ 3 / b ^ 4,
          4 * (r 2 - r_obs 2 - d) ^ 3 / c ^ 4] := by
  rfl

/-- Componentwise evaluation of `quadEcbfP`. -/
@[simp, grind =]
theorem quadEcbfP_apply
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    quadEcbfP r_obs a b c d r i =
      (![4 * (r 0 - r_obs 0 - d) ^ 3 / a ^ 4,
         4 * (r 1 - r_obs 1 - d) ^ 3 / b ^ 4,
         4 * (r 2 - r_obs 2 - d) ^ 3 / c ^ 4] : Fin 3 → ℝ) i := by
  rfl

/-- Diagonal Hessian matrix `\tilde Q` of `quadSuperEllipsoidCbf`. -/
noncomputable def quadEcbfTildeQ
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![12 * (r 0 - r_obs 0 - d) ^ 2 / a ^ 4,
      12 * (r 1 - r_obs 1 - d) ^ 2 / b ^ 4,
      12 * (r 2 - r_obs 2 - d) ^ 2 / c ^ 4]

/-- Definitional unfolding of `quadEcbfTildeQ`. -/
theorem quadEcbfTildeQ_def
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    quadEcbfTildeQ r_obs a b c d r =
      Matrix.diagonal
        ![12 * (r 0 - r_obs 0 - d) ^ 2 / a ^ 4,
          12 * (r 1 - r_obs 1 - d) ^ 2 / b ^ 4,
          12 * (r 2 - r_obs 2 - d) ^ 2 / c ^ 4] := by
  rfl

/-- Entrywise evaluation of `quadEcbfTildeQ`. -/
@[simp, grind =]
theorem quadEcbfTildeQ_apply
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    quadEcbfTildeQ r_obs a b c d r i j =
      Matrix.diagonal
        ![12 * (r 0 - r_obs 0 - d) ^ 2 / a ^ 4,
          12 * (r 1 - r_obs 1 - d) ^ 2 / b ^ 4,
          12 * (r 2 - r_obs 2 - d) ^ 2 / c ^ 4] i j := by
  rfl

private lemma hasDerivAt_quartic_coord {f : ℝ → ℝ} {f' c₀ d₀ α t : ℝ}
    (hα : α ≠ 0) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ((f s - c₀ - d₀) / α) ^ 4)
      (4 * (f t - c₀ - d₀) ^ 3 / α ^ 4 * f') t := by
  have h1 : HasDerivAt (fun s ↦ (f s - c₀ - d₀) / α) (f' / α) t :=
    ((hf.sub_const c₀).sub_const d₀).div_const α
  refine (h1.pow 4).congr_deriv ?_
  have hpow : ((f t - c₀ - d₀) / α) ^ 3 = (f t - c₀ - d₀) ^ 3 / α ^ 3 := div_pow _ _ 3
  rw [hpow]
  field_simp [hα]
  ring

private lemma hasDerivAt_cubic_mul_vel {f g : ℝ → ℝ} {f' g' c₀ d₀ α t : ℝ}
    (hα : α ≠ 0) (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ 4 * (f s - c₀ - d₀) ^ 3 / α ^ 4 * g s)
      (12 * (f t - c₀ - d₀) ^ 2 / α ^ 4 * f' * g t +
        4 * (f t - c₀ - d₀) ^ 3 / α ^ 4 * g') t := by
  have hsub : HasDerivAt (fun s ↦ f s - c₀ - d₀) f' t :=
    (hf.sub_const c₀).sub_const d₀
  have hcub : HasDerivAt (fun s ↦ (f s - c₀ - d₀) ^ 3)
      (3 * (f t - c₀ - d₀) ^ 2 * f') t := by
    simpa [Nat.cast_ofNat] using hsub.fun_pow 3
  have hcoeff : HasDerivAt (fun s ↦ 4 * (f s - c₀ - d₀) ^ 3 / α ^ 4)
      (4 * (3 * (f t - c₀ - d₀) ^ 2 * f') / α ^ 4) t :=
    (hcub.const_mul 4).div_const (α ^ 4)
  refine (hcoeff.mul hg).congr_deriv ?_
  field_simp [hα]
  ring

/-- First time derivative of `quadSuperEllipsoidCbf`: along any trajectory `r` with velocity
`ṙ(t) = v(t)`, `d/dt h̄(r(t)) = ⟪P(r(t)), v(t)⟫`. -/
theorem hasDerivAt_quadSuperEllipsoidCbf
    (r_obs : EuclideanSpace ℝ (Fin 3)) {a b c r_s d t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : ∀ i : Fin 3, HasDerivAt (fun s ↦ r s i) (v t i) t) :
    HasDerivAt (fun s ↦ quadSuperEllipsoidCbf r_obs a b c r_s d (r s))
      (inner ℝ (quadEcbfP r_obs a b c d (r t)) (v t)) t := by
  have h0 := hasDerivAt_quartic_coord (c₀ := r_obs 0) (d₀ := d) ha (hr 0)
  have h1 := hasDerivAt_quartic_coord (c₀ := r_obs 1) (d₀ := d) hb (hr 1)
  have h2 := hasDerivAt_quartic_coord (c₀ := r_obs 2) (d₀ := d) hc (hr 2)
  have hsum := ((h0.add h1).add h2).sub_const r_s
  refine hsum.congr_deriv ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, quadEcbfP_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Second time derivative of `quadSuperEllipsoidCbf`: along any trajectory with `ṙ(t) = v(t)`
and `v̇(t) = u(t)`, `d/dt ⟪P(r(t)), v(t)⟫ = v(t)^T Q̃(r(t)) v(t) + ⟪P(r(t)), u(t)⟫`. -/
theorem hasDerivAt_deriv_quadSuperEllipsoidCbf
    (r_obs : EuclideanSpace ℝ (Fin 3)) {a b c d t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {r v u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : ∀ i : Fin 3, HasDerivAt (fun s ↦ r s i) (v t i) t)
    (hv : ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i) (u t i) t) :
    HasDerivAt (fun s ↦ inner ℝ (quadEcbfP r_obs a b c d (r s)) (v s))
      (dotProduct (v t).ofLp (quadEcbfTildeQ r_obs a b c d (r t) *ᵥ (v t).ofLp) +
        inner ℝ (quadEcbfP r_obs a b c d (r t)) (u t)) t := by
  have hfun : (fun s ↦ inner ℝ (quadEcbfP r_obs a b c d (r s)) (v s)) =
      fun s ↦
        4 * (r s 0 - r_obs 0 - d) ^ 3 / a ^ 4 * v s 0 +
          4 * (r s 1 - r_obs 1 - d) ^ 3 / b ^ 4 * v s 1 +
          4 * (r s 2 - r_obs 2 - d) ^ 3 / c ^ 4 * v s 2 := by
    ext s
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, quadEcbfP_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    ring
  rw [hfun]
  have h0 := hasDerivAt_cubic_mul_vel (c₀ := r_obs 0) (d₀ := d) ha (hr 0) (hv 0)
  have h1 := hasDerivAt_cubic_mul_vel (c₀ := r_obs 1) (d₀ := d) hb (hr 1) (hv 1)
  have h2 := hasDerivAt_cubic_mul_vel (c₀ := r_obs 2) (d₀ := d) hc (hr 2) (hv 2)
  refine ((h0.add h1).add h2).congr_deriv ?_
  rw [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, quadEcbfP_apply, quadEcbfTildeQ_def,
    Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Literally printed ECBF loss function in Proposition IV.1
(`Draft-Safe-RL-Scenario.tex:706–716`), containing `- K₁ * h̄(r)` inside `Q`. -/
noncomputable def quadEcbfLossLiteral
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) : ℝ :=
  -inner ℝ (quadEcbfP r_obs a b c d r) u -
    (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
      K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v -
      K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r)

/-- Definitional unfolding of `quadEcbfLossLiteral`. -/
theorem quadEcbfLossLiteral_def
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    quadEcbfLossLiteral r_obs a b c r_s K₁ K₂ r v = fun u d ↦
      -inner ℝ (quadEcbfP r_obs a b c d r) u -
        (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
          K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v -
          K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r) := by
  rfl

/-- Pointwise evaluation of `quadEcbfLossLiteral`. -/
@[simp, grind =]
theorem quadEcbfLossLiteral_apply
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) :
    quadEcbfLossLiteral r_obs a b c r_s K₁ K₂ r v u d =
      -inner ℝ (quadEcbfP r_obs a b c d r) u -
        (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
          K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v -
          K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r) := by
  rfl

/-- Repaired ECBF loss function matching Eq. (13) (`ḧ + K₁ h̄ + K₂ ḣ ≥ 0`,
`Draft-Safe-RL-Scenario.tex:701–703`), with `+ K₁ * h̄(r)` inside `Q`. -/
noncomputable def quadEcbfLossRepaired
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) : ℝ :=
  -inner ℝ (quadEcbfP r_obs a b c d r) u -
    (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
      K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v +
      K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r)

/-- Definitional unfolding of `quadEcbfLossRepaired`. -/
theorem quadEcbfLossRepaired_def
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v = fun u d ↦
      -inner ℝ (quadEcbfP r_obs a b c d r) u -
        (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
          K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v +
          K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r) := by
  rfl

/-- Pointwise evaluation of `quadEcbfLossRepaired`. -/
@[simp, grind =]
theorem quadEcbfLossRepaired_apply
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) :
    quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v u d =
      -inner ℝ (quadEcbfP r_obs a b c d r) u -
        (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
          K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v +
          K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r) := by
  rfl

/-- **Repaired Proposition IV.1**: the ECBF inequality
`ḧ + K₁ h̄ + K₂ ḣ ≥ 0` is equivalent to `quadEcbfLossRepaired ... ≤ 0`. -/
theorem prop_ecbf_repaired_iff
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v u : EuclideanSpace ℝ (Fin 3)) (d : ℝ) :
    (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
        inner ℝ (quadEcbfP r_obs a b c d r) u) +
      K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r +
      K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v ≥ 0 ↔
      quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v u d ≤ 0 := by
  rw [quadEcbfLossRepaired_apply]
  constructor <;> intro h <;> linarith

/-- **Repaired Proposition IV.1 (trajectory-derivative form)**: along any twice-differentiable
trajectory `r` with `ṙ(s) = v(s)` and `v̇(t) = u(t)` (with `a, b, c ≠ 0`), the time-derivative
ECBF condition `ḧ(t) + K₁ h̄(r(t)) + K₂ ḣ(t) ≥ 0` (Eq. (13)) is equivalent to
`quadEcbfLossRepaired ... (r t) (v t) (u t) d ≤ 0`. -/
theorem prop_ecbf_repaired_traj_iff
    (r_obs : EuclideanSpace ℝ (Fin 3)) {a b c r_s K₁ K₂ d t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {r v u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : ∀ s : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ ↦ r τ i) (v s i) s)
    (hv : ∀ i : Fin 3, HasDerivAt (fun τ ↦ v τ i) (u t i) t) :
    deriv (deriv (fun s ↦ quadSuperEllipsoidCbf r_obs a b c r_s d (r s))) t +
        K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d (r t) +
        K₂ * deriv (fun s ↦ quadSuperEllipsoidCbf r_obs a b c r_s d (r s)) t ≥ 0 ↔
      quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ (r t) (v t) (u t) d ≤ 0 := by
  have hderiv1 : (deriv fun s ↦ quadSuperEllipsoidCbf r_obs a b c r_s d (r s)) =
      fun s ↦ inner ℝ (quadEcbfP r_obs a b c d (r s)) (v s) := by
    ext s
    exact (hasDerivAt_quadSuperEllipsoidCbf r_obs ha hb hc (hr s)).deriv
  have hd1_t : deriv (fun s ↦ quadSuperEllipsoidCbf r_obs a b c r_s d (r s)) t =
      inner ℝ (quadEcbfP r_obs a b c d (r t)) (v t) :=
    congrFun hderiv1 t
  have hd2_t : deriv (deriv (fun s ↦ quadSuperEllipsoidCbf r_obs a b c r_s d (r s))) t =
      dotProduct (v t).ofLp (quadEcbfTildeQ r_obs a b c d (r t) *ᵥ (v t).ofLp) +
        inner ℝ (quadEcbfP r_obs a b c d (r t)) (u t) := by
    rw [hderiv1]
    exact (hasDerivAt_deriv_quadSuperEllipsoidCbf r_obs ha hb hc (hr t) hv).deriv
  rw [hd1_t, hd2_t]
  exact prop_ecbf_repaired_iff r_obs a b c r_s K₁ K₂ (r t) (v t) (u t) d

/-- **Counterexample to the literal sign in Proposition IV.1**: for
`r_obs = 0`, `a = b = c = r_s = K₁ = K₂ = 1`, `d = 0`, and `r = v = u = 0`, the ECBF condition
`ḧ + K₁ h̄ + K₂ ḣ = -1 < 0` fails and `quadEcbfLossRepaired = 1 > 0`, whereas
`quadEcbfLossLiteral = -1 ≤ 0` holds. -/
theorem prop_ecbf_literal_counterexample :
    let r_obs : EuclideanSpace ℝ (Fin 3) := 0
    let r : EuclideanSpace ℝ (Fin 3) := 0
    let v : EuclideanSpace ℝ (Fin 3) := 0
    let u : EuclideanSpace ℝ (Fin 3) := 0
    (dotProduct v.ofLp (quadEcbfTildeQ r_obs 1 1 1 0 r *ᵥ v.ofLp) +
        inner ℝ (quadEcbfP r_obs 1 1 1 0 r) u) +
      1 * quadSuperEllipsoidCbf r_obs 1 1 1 1 0 r +
      1 * inner ℝ (quadEcbfP r_obs 1 1 1 0 r) v < 0 ∧
      quadEcbfLossLiteral r_obs 1 1 1 1 1 1 r v u 0 ≤ 0 ∧
      0 < quadEcbfLossRepaired r_obs 1 1 1 1 1 1 r v u 0 := by
  dsimp only
  simp only [quadEcbfLossLiteral_apply, quadEcbfLossRepaired_apply, quadSuperEllipsoidCbf_apply,
    inner_zero_right, WithLp.ofLp_zero, zero_dotProduct, PiLp.zero_apply]
  norm_num

/-- Continuity of `u ↦ quadEcbfLossRepaired ... u d` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_quadEcbfLossRepaired
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) (d : ℝ) :
    Continuous (fun u ↦ quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v u d) := by
  have heq : (fun u ↦ quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v u d) =
      fun u ↦ -((innerSL ℝ (quadEcbfP r_obs a b c d r)) u) -
        (dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
          K₂ * inner ℝ (quadEcbfP r_obs a b c d r) v +
          K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r) := by
    ext u
    simp [quadEcbfLossRepaired_apply]
  rw [heq]
  exact ((innerSL ℝ (quadEcbfP r_obs a b c d r)).continuous.neg).sub continuous_const

/-- Convexity (affineness) of `u ↦ quadEcbfLossRepaired ... u d` on any convex set `U`. -/
theorem convexOn_quadEcbfLossRepaired
    (r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) (d : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : Convex ℝ U) :
    ConvexOn ℝ U (fun u ↦ quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v u d) := by
  refine ⟨hU, fun u₁ _ u₂ _ α β _ _ hαβ ↦ le_of_eq ?_⟩
  set P := quadEcbfP r_obs a b c d r
  set Q := dotProduct v.ofLp (quadEcbfTildeQ r_obs a b c d r *ᵥ v.ofLp) +
    K₂ * inner ℝ P v + K₁ * quadSuperEllipsoidCbf r_obs a b c r_s d r
  simp only [quadEcbfLossRepaired_apply, inner_add_right, real_inner_smul_right, smul_eq_mul]
  calc
    -(α * inner ℝ P u₁ + β * inner ℝ P u₂) - Q
      = -(α * inner ℝ P u₁ + β * inner ℝ P u₂) - (α + β) * Q := by rw [hαβ, one_mul]
    _ = α * (-inner ℝ P u₁ - Q) + β * (-inner ℝ P u₂ - Q) := by ring

end SuperEllipsoidEcbf

/-! ### 4. Quadrotor Scenario Program `(RCP^t_N)_q` -/

section QuadrotorRcp

/-- Quadratic objective `(r - r_goal)^T F (r - r_goal) + u^T G u` of the quadrotor scenario
program `(RCP^t_N)_q`. -/
def quadRcpCost (r r_goal : EuclideanSpace ℝ (Fin 3))
    (F G : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dotProduct (r - r_goal).ofLp (F *ᵥ (r - r_goal).ofLp) + dotProduct u.ofLp (G *ᵥ u.ofLp)

/-- Definitional unfolding of `quadRcpCost`. -/
theorem quadRcpCost_def (r r_goal : EuclideanSpace ℝ (Fin 3))
    (F G : Matrix (Fin 3) (Fin 3) ℝ) :
    quadRcpCost r r_goal F G = fun u ↦
      dotProduct (r - r_goal).ofLp (F *ᵥ (r - r_goal).ofLp) +
        dotProduct u.ofLp (G *ᵥ u.ofLp) := by
  rfl

/-- Pointwise evaluation of `quadRcpCost`. -/
@[simp, grind =]
theorem quadRcpCost_apply (r r_goal : EuclideanSpace ℝ (Fin 3))
    (F G : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    quadRcpCost r r_goal F G u =
      dotProduct (r - r_goal).ofLp (F *ᵥ (r - r_goal).ofLp) +
        dotProduct u.ofLp (G *ᵥ u.ofLp) := by
  rfl

private lemma symmetric_dotProduct_mulVec_comm {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.IsHermitian) (x y : Fin 3 → ℝ) :
    dotProduct y (G *ᵥ x) = dotProduct x (G *ᵥ y) := by
  have hGt : Gᵀ = G := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hG.eq
  calc
    dotProduct y (G *ᵥ x) = dotProduct (y ᵥ* G) x := Matrix.dotProduct_mulVec y G x
    _ = dotProduct (Gᵀ *ᵥ y) x := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (G *ᵥ y) x := by rw [hGt]
    _ = dotProduct x (G *ᵥ y) := dotProduct_comm _ _

private lemma quadratic_convex_comb_identity {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.IsHermitian) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) {α β : ℝ}
    (hαβ : α + β = 1) :
    α * dotProduct u₁.ofLp (G *ᵥ u₁.ofLp) + β * dotProduct u₂.ofLp (G *ᵥ u₂.ofLp) -
        dotProduct (α • u₁ + β • u₂).ofLp (G *ᵥ (α • u₁ + β • u₂).ofLp) =
      α * β * dotProduct (u₁ - u₂).ofLp (G *ᵥ (u₁ - u₂).ofLp) := by
  have hβ : β = 1 - α := eq_sub_of_add_eq' hαβ
  have hcomm := symmetric_dotProduct_mulVec_comm hG u₁.ofLp u₂.ofLp
  have hcomb :
      dotProduct (α • u₁ + β • u₂).ofLp (G *ᵥ (α • u₁ + β • u₂).ofLp) =
        α ^ 2 * dotProduct u₁.ofLp (G *ᵥ u₁.ofLp) +
          2 * α * β * dotProduct u₁.ofLp (G *ᵥ u₂.ofLp) +
          β ^ 2 * dotProduct u₂.ofLp (G *ᵥ u₂.ofLp) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm]
    ring
  have hdiff :
      dotProduct (u₁ - u₂).ofLp (G *ᵥ (u₁ - u₂).ofLp) =
        dotProduct u₁.ofLp (G *ᵥ u₁.ofLp) - 2 * dotProduct u₁.ofLp (G *ᵥ u₂.ofLp) +
          dotProduct u₂.ofLp (G *ᵥ u₂.ofLp) := by
    simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
    ring
  rw [hcomb, hdiff, hβ]
  ring

/-- Convexity of `quadRcpCost r r_goal F G` on any convex set `U` when `G.PosSemidef`. -/
theorem convexOn_quadRcpCost (r r_goal : EuclideanSpace ℝ (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosSemidef)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : Convex ℝ U) :
    ConvexOn ℝ U (quadRcpCost r r_goal F G) := by
  refine ⟨hU, fun u₁ _ u₂ _ α β hα hβ hαβ ↦ ?_⟩
  have hquad : 0 ≤ dotProduct (u₁ - u₂).ofLp (G *ᵥ (u₁ - u₂).ofLp) := by
    simpa using hG.dotProduct_mulVec_nonneg (u₁ - u₂).ofLp
  have hdiff_nonneg : 0 ≤ α * β * dotProduct (u₁ - u₂).ofLp (G *ᵥ (u₁ - u₂).ofLp) :=
    mul_nonneg (mul_nonneg hα hβ) hquad
  have hid := quadratic_convex_comb_identity hG.isHermitian u₁ u₂ hαβ
  set c := dotProduct (r - r_goal).ofLp (F *ᵥ (r - r_goal).ofLp)
  simp only [quadRcpCost_apply, smul_eq_mul]
  have hc : c = α * c + β * c := by
    calc
      c = (α + β) * c := by rw [hαβ, one_mul]
      _ = α * c + β * c := by ring
  linarith

/-- Strict convexity of `quadRcpCost r r_goal F G` on any convex set `U` when `G.PosDef`. -/
theorem strictConvexOn_quadRcpCost (r r_goal : EuclideanSpace ℝ (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : Convex ℝ U) :
    StrictConvexOn ℝ U (quadRcpCost r r_goal F G) := by
  refine ⟨hU, fun u₁ _ u₂ _ hne α β hα hβ hαβ ↦ ?_⟩
  have hsub_ne : (u₁ - u₂).ofLp ≠ 0 := by
    intro h0
    apply hne
    exact sub_eq_zero.mp ((WithLp.ofLp_injective 2) (by simpa using h0))
  have hquad : 0 < dotProduct (u₁ - u₂).ofLp (G *ᵥ (u₁ - u₂).ofLp) := by
    simpa using hG.dotProduct_mulVec_pos hsub_ne
  have hdiff_pos : 0 < α * β * dotProduct (u₁ - u₂).ofLp (G *ᵥ (u₁ - u₂).ofLp) :=
    mul_pos (mul_pos hα hβ) hquad
  have hid := quadratic_convex_comb_identity hG.isHermitian u₁ u₂ hαβ
  set c := dotProduct (r - r_goal).ofLp (F *ᵥ (r - r_goal).ofLp)
  simp only [quadRcpCost_apply, smul_eq_mul]
  have hc : c = α * c + β * c := by
    calc
      c = (α + β) * c := by rw [hαβ, one_mul]
      _ = α * c + β * c := by ring
  linarith

/-- The quadrotor scenario program `(RCP^t_N)_q` satisfies
`IsConvexControlDesign` and has a convex scenario feasible set whenever `U` is convex and closed
and `G.PosSemidef`. -/
theorem quadRcp_isConvexControlDesign {N : ℕ}
    (r r_goal r_obs : EuclideanSpace ℝ (Fin 3)) (a b c r_s K₁ K₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3))
    (F : Matrix (Fin 3) (Fin 3) ℝ) {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosSemidef)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU_conv : Convex ℝ U) (hU_closed : IsClosed U)
    (D : Set ℝ) (samples : Fin N → ℝ) :
    let L := fun u d ↦ quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v u d
    IsConvexControlDesign U D (quadRcpCost r r_goal F G) L ∧
      Convex ℝ (scenarioFeasibleSet U L samples) := by
  intro L
  have hDesign : IsConvexControlDesign U D (quadRcpCost r r_goal F G) L :=
    (isConvexControlDesign_iff U D (quadRcpCost r r_goal F G) L).mpr
      ⟨hU_conv, hU_closed, convexOn_quadRcpCost r r_goal F hG hU_conv,
        fun d _ ↦
          ⟨(continuous_quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v d).continuousOn,
           convexOn_quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v d hU_conv⟩⟩
  refine ⟨hDesign, convex_scenarioFeasibleSet hU_conv fun i ↦
    convexOn_quadEcbfLossRepaired r_obs a b c r_s K₁ K₂ r v (samples i) hU_conv⟩

end QuadrotorRcp

/-! ### 5. Table I Exact `Nat.ceil` Sample-Complexity Proofs -/

section SampleComplexityTable

private lemma log_two_pow_mul_five_pow (j k : ℕ) :
    Real.log ((2 : ℝ) ^ j * (5 : ℝ) ^ k) = (j : ℝ) * Real.log 2 + (k : ℝ) * Real.log 5 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

private lemma sampleComplexityBoundRepaired_inv_eq {k : ℝ} {j l : ℕ}
    (h2k : 2 * k = (2 : ℝ) ^ j * (5 : ℝ) ^ l) :
    sampleComplexityBoundRepaired (1 / k) (1 / 100) 2 =
      (4 * k + 4 * k * (j : ℝ)) * Real.log 2 + (4 * k + 4 * k * (l : ℝ)) * Real.log 5 + 4 := by
  have h100 : Real.log (100 : ℝ) = 2 * Real.log 2 + 2 * Real.log 5 := by
    have h : (100 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) ^ 2 := by norm_num
    rw [h, log_two_pow_mul_five_pow]
    norm_num
  have hlog2k : Real.log (2 * k) = (j : ℝ) * Real.log 2 + (l : ℝ) * Real.log 5 := by
    rw [h2k, log_two_pow_mul_five_pow]
  rw [sampleComplexityBoundRepaired_apply]
  have hdiv1 : (2 : ℝ) / (1 / k) = 2 * k := by simp [div_eq_mul_inv]
  have hdiv2 : (2 : ℝ) * (2 : ℕ) / (1 / k) = 4 * k := by
    simp only [Nat.cast_ofNat, div_eq_mul_inv, one_mul, inv_inv]
    ring
  have hdiv3 : (1 : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
  rw [hdiv1, hdiv2, hdiv3, h100, hlog2k]
  norm_num
  ring

private lemma nat_ceil_linear_log2_log5 {a b c : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : (n : ℝ) - 1 < a * 0.6931471803 + b * 1.6094379123 + c)
    (hhi : a * 0.6931471808 + b * 1.6094379126 + c ≤ (n : ℝ)) :
    Nat.ceil (a * Real.log 2 + b * Real.log 5 + c) = n := by
  have h2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h5lo : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
  have h5hi : Real.log 5 < (1.6094379126 : ℝ) := Real.log_five_lt_d9
  have hxlo : (n : ℝ) - 1 < a * Real.log 2 + b * Real.log 5 + c := by nlinarith
  have hxhi : a * Real.log 2 + b * Real.log 5 + c ≤ (n : ℝ) := by nlinarith
  apply le_antisymm (Nat.ceil_le.mpr hxhi)
  by_contra hlt
  have hle : Nat.ceil (a * Real.log 2 + b * Real.log 5 + c) + 1 ≤ n := by omega
  have hx := Nat.le_ceil (a * Real.log 2 + b * Real.log 5 + c)
  have hcast : (Nat.ceil (a * Real.log 2 + b * Real.log 5 + c) : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Table I, row 1 (`ε = 0.1`, `β = 0.01`, `m = 2`):
`⌈N_repaired⌉ = 216`. -/
theorem table_sample_complexity_eps_01 :
    Nat.ceil (sampleComplexityBoundRepaired (1 / 10) (1 / 100) 2) = 216 := by
  rw [sampleComplexityBoundRepaired_inv_eq (j := 2) (l := 1) (by norm_num)]
  exact nat_ceil_linear_log2_log5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table I, row 2 (`ε = 0.05`, `β = 0.01`, `m = 2`):
`⌈N_repaired⌉ = 484`. -/
theorem table_sample_complexity_eps_005 :
    Nat.ceil (sampleComplexityBoundRepaired (1 / 20) (1 / 100) 2) = 484 := by
  rw [sampleComplexityBoundRepaired_inv_eq (j := 3) (l := 1) (by norm_num)]
  exact nat_ceil_linear_log2_log5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table I, row 3 (`ε = 0.01`, `β = 0.01`, `m = 2`):
`⌈N_repaired⌉ = 3045`. -/
theorem table_sample_complexity_eps_001 :
    Nat.ceil (sampleComplexityBoundRepaired (1 / 100) (1 / 100) 2) = 3045 := by
  rw [sampleComplexityBoundRepaired_inv_eq (j := 3) (l := 2) (by norm_num)]
  exact nat_ceil_linear_log2_log5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table I, row 4 (`ε = 0.001`, `β = 0.01`, `m = 2`):
`⌈N_repaired⌉ = 39618`. -/
theorem table_sample_complexity_eps_0001 :
    Nat.ceil (sampleComplexityBoundRepaired (1 / 1000) (1 / 100) 2) = 39618 := by
  rw [sampleComplexityBoundRepaired_inv_eq (j := 4) (l := 3) (by norm_num)]
  exact nat_ceil_linear_log2_log5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Discrepancy proof confirming that Table I (`N = 216` at `ε = 0.1`, `β = 0.01`, `m = 2`)
used the repaired Calafiore–Campi bound `sampleComplexityBoundRepaired`, whereas the literally
printed `sampleComplexityBoundLiteral` exceeds `280`. -/
theorem table_sample_complexity_literal_discrepancy :
    280 < sampleComplexityBoundLiteral (1 / 10) (1 / 100) 2 := by
  have h100 : (100 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) ^ 2 := by norm_num
  have hval : sampleComplexityBoundLiteral (1 / 10) (1 / 100) 2 =
      60 * Real.log 100 + 4 := by
    rw [sampleComplexityBoundLiteral_apply]
    norm_num
    ring
  rw [hval, h100, log_two_pow_mul_five_pow]
  have h2lo := Real.log_two_gt_d9
  have h5lo := Real.log_five_gt_d9
  norm_num
  linarith

end SampleComplexityTable

end Papers.arxiv_2309_10251
