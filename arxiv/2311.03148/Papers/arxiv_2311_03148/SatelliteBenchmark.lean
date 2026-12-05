module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rebecca Richter, Alberto De Marchi, Matthias Gerdts, "Collision Avoidance using Iterative Dynamic
and Nonlinear Programming with Adaptive Grid Refinements", arXiv:2311.03148,
https://arxiv.org/abs/2311.03148 (DOI: 10.23919/ECC64448.2024.10591064). Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical problem formulations, operators, and structural properties translated
and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2311_03148/README.md. -/

public import Papers.arxiv_2311_03148.AdaptiveGrid
public import Papers.arxiv_2311_03148.DiscreteDP
public import Papers.arxiv_2311_03148.TrajectoryNLP

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Satellite-Manipulator Benchmark Parameters, Kinematics, and Joint Non-Vacuity

Formalization of the 6-DOF free-floating satellite with a 3-DOF two-link robotic arm benchmark
from Section 5 (`Text/numerical_tests.tex`, lines 14–97, and Figure
`Pictures/SatelliteRobot.tex`) of Rebecca Richter, Alberto De Marchi, and Matthias Gerdts,
*Collision Avoidance using Iterative Dynamic and Nonlinear Programming with Adaptive Grid
Refinements* (`arXiv:2311.03148`).

## Main declarations

- **Benchmark parameters & Table 1 boxes**:
  `Papers.arxiv_2311_03148.satelliteDPMaxSteps`, `Papers.arxiv_2311_03148.satelliteNLPMaxSteps`,
  `Papers.arxiv_2311_03148.satellitePenaltyRho`, `Papers.arxiv_2311_03148.satelliteSpaceMapW1`,
  `Papers.arxiv_2311_03148.satelliteSpaceMapW2`, `Papers.arxiv_2311_03148.satelliteSafetyEps`,
  `Papers.arxiv_2311_03148.satelliteTimeMin`, `Papers.arxiv_2311_03148.satelliteTimeMax`,
  `Papers.arxiv_2311_03148.satelliteGoalAlpha`, `Papers.arxiv_2311_03148.satelliteGoalRadius`,
  `Papers.arxiv_2311_03148.satelliteGoalRef`,
  `Papers.arxiv_2311_03148.satelliteStateBox`, `Papers.arxiv_2311_03148.satelliteCtrlBox`,
  `Papers.arxiv_2311_03148.satelliteLowStateBox`, `Papers.arxiv_2311_03148.satelliteLowCtrlBox`,
  `Papers.arxiv_2311_03148.satelliteLowStateBox_eq_section5StateBox`,
  and nonemptiness theorems `satelliteStateBox_nonempty`, `satelliteCtrlBox_nonempty`,
  `satelliteLowStateBox_nonempty`, `satelliteLowCtrlBox_nonempty`.
- **Terminal condition, dynamics, kinematics & box obstacle**:
  `Papers.arxiv_2311_03148.satelliteTerminalCond`,
  `Papers.arxiv_2311_03148.satelliteTerminalCond_eq_zero_iff`,
  `Papers.arxiv_2311_03148.satelliteLowDynamics`,
  `Papers.arxiv_2311_03148.satelliteDiagMassMatrix`,
  `Papers.arxiv_2311_03148.isUnit_satelliteDiagMassMatrix`,
  `Papers.arxiv_2311_03148.satelliteDiagMassMatrix_mul_inv`,
  `Papers.arxiv_2311_03148.satelliteDynamics`,
  `Papers.arxiv_2311_03148.satelliteTCP`, `Papers.arxiv_2311_03148.continuous_satelliteTCP`,
  `Papers.arxiv_2311_03148.satelliteTCPZeroAnglesDeriv`,
  `Papers.arxiv_2311_03148.hasFDerivAt_satelliteTCP_at_zero_angles`,
  `Papers.arxiv_2311_03148.satelliteBoxObstacle`,
  `Papers.arxiv_2311_03148.satelliteBoxObstacle_nonpos_iff`.
- **End-to-end joint feasibility witness & NLP grid embedding**:
  `Papers.arxiv_2311_03148.exists_satelliteBenchmark_joint_feasible_witness`,
  `Papers.arxiv_2311_03148.satelliteNLP_grid_embeds_dp_waypoints`: simultaneous concrete non-
  vacuity
  witness across `IsOverallFeasible`, `IsLDPFeasible`, `IsDiscDPFeasible`, `IsHDPFeasible`, and
  `IsSpaceMappingFeasible`, together with exact embedding of the `M = 20` DP waypoints into the
  `N = 200` equidistant NLP time grid.

## Source correspondence

- `Text/numerical_tests.tex` (lines 14–97)
  and `Pictures/SatelliteRobot.tex`: all Table 1 bounds, scalar
  parameters, terminal conditions, Lagrangian 18D/low-dimensional 3D dynamics, forward
  kinematics, obstacle clearance, and the joint benchmark feasibility theorem.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03148

open scoped Matrix

/-! ### Benchmark constants and Table 1 state/control bounds -/

section ParametersAndBoxes

/-- Number of discrete DP time intervals `M = 20` (`Text/numerical_tests.tex`, line 87). -/
def satelliteDPMaxSteps : ℕ := 20

/-- Number of equidistant NLP time intervals `N = 200` (`Text/numerical_tests.tex`, line 89). -/
def satelliteNLPMaxSteps : ℕ := 200

/-- Collision-penalty weighting factor `ρ = 40` (`Text/numerical_tests.tex`, line 87). -/
def satellitePenaltyRho : ℝ := 40

/-- First inverse space-mapping objective weight `ϱ₁ = 1` (`Text/numerical_tests.tex`,
line 88). -/
def satelliteSpaceMapW1 : ℝ := 1

/-- Second inverse space-mapping objective weight `ϱ₂ = 1` (`Text/numerical_tests.tex`,
line 88). -/
def satelliteSpaceMapW2 : ℝ := 1

/-- Minimum obstacle-clearance safety distance `ε = 0.01 m` (`Text/numerical_tests.tex`,
line 74). -/
noncomputable def satelliteSafetyEps : ℝ := 1 / 100

/-- Lower bound on final maneuver time `T_min = 0 s` (`Text/numerical_tests.tex`, line 38). -/
def satelliteTimeMin : ℝ := 0

/-- Upper bound on final maneuver time `T_max = 500 s` (`Text/numerical_tests.tex`, line 38). -/
def satelliteTimeMax : ℝ := 500

/-- Terminal goal distance scaling factor `α = 1000` (`Text/numerical_tests.tex`, line 80). -/
def satelliteGoalAlpha : ℝ := 1000

/-- Terminal goal ball radius `r = 1 m` (`Text/numerical_tests.tex`, line 80). -/
def satelliteGoalRadius : ℝ := 1

/-- Target TCP position `w_ref = (12, 0, 1)` (`Text/numerical_tests.tex`, line 80). -/
def satelliteGoalRef : EuclideanSpace ℝ (Fin 3) := !₂[12, 0, 1]

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteGoalRef`. -/
lemma satelliteGoalRef_def :
    satelliteGoalRef = !₂[12, 0, 1] :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2311_03148.satelliteGoalRef`. -/
@[simp, grind =]
lemma satelliteGoalRef_apply (i : Fin 3) :
    satelliteGoalRef i = (!₂[12, 0, 1] : EuclideanSpace ℝ (Fin 3)) i :=
  rfl

/-- Table 1 admissible 18D state box `X ⊆ ℝ^18` for
`x = (q₀..q₅, θ₀..θ₂, q̇₀..q̇₅, θ̇₀..θ₂)`. Coordinates `q₃` (`x 3`) and `q₅` (`x 5`) are
unbounded (`(-∞, ∞)`). -/
def satelliteStateBox : Set (EuclideanSpace ℝ (Fin 18)) :=
  {x | x 0 ∈ Set.Icc (-1) 15 ∧ x 1 ∈ Set.Icc (-5) 5 ∧ x 2 ∈ Set.Icc (-1) 15 ∧
    x 4 ∈ Set.Icc (-(147 / 100)) (147 / 100) ∧
    x 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
    x 7 ∈ Set.Icc (-Real.pi) 0 ∧
    x 8 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
    x 9 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
    x 10 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
    x 11 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
    x 12 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
    x 13 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
    x 14 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
    x 15 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10) ∧
    x 16 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10) ∧
    x 17 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10)}

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteStateBox`. -/
lemma satelliteStateBox_def :
    satelliteStateBox =
      {x : EuclideanSpace ℝ (Fin 18) |
        x 0 ∈ Set.Icc (-1) 15 ∧ x 1 ∈ Set.Icc (-5) 5 ∧ x 2 ∈ Set.Icc (-1) 15 ∧
        x 4 ∈ Set.Icc (-(147 / 100)) (147 / 100) ∧
        x 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        x 7 ∈ Set.Icc (-Real.pi) 0 ∧
        x 8 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        x 9 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
        x 10 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
        x 11 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
        x 12 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
        x 13 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
        x 14 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
        x 15 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10) ∧
        x 16 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10) ∧
        x 17 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2311_03148.satelliteStateBox`. -/
@[simp, grind =]
lemma mem_satelliteStateBox_iff {x : EuclideanSpace ℝ (Fin 18)} :
    x ∈ satelliteStateBox ↔
      x 0 ∈ Set.Icc (-1) 15 ∧ x 1 ∈ Set.Icc (-5) 5 ∧ x 2 ∈ Set.Icc (-1) 15 ∧
        x 4 ∈ Set.Icc (-(147 / 100)) (147 / 100) ∧
        x 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        x 7 ∈ Set.Icc (-Real.pi) 0 ∧
        x 8 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        x 9 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
        x 10 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
        x 11 ∈ Set.Icc (-(1 / 2)) (1 / 2) ∧
        x 12 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
        x 13 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
        x 14 ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) ∧
        x 15 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10) ∧
        x 16 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10) ∧
        x 17 ∈ Set.Icc (-(Real.pi / 10)) (Real.pi / 10) :=
  Iff.rfl

/-- The Table 1 18D state box `satelliteStateBox` is nonempty (containing `0`). -/
theorem satelliteStateBox_nonempty : satelliteStateBox.Nonempty := by
  refine ⟨0, ?_⟩
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  simp only [mem_satelliteStateBox_iff, PiLp.zero_apply, Set.mem_Icc]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩,
    ⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Table 1 admissible 9D control box `U ⊆ ℝ^9`:
`u₀..u₂ ∈ [-1.2, 1.2]`, `u₃..u₅ ∈ [-1.5, 1.5]`, `u₆..u₈ ∈ [-1, 1]`. -/
def satelliteCtrlBox : Set (EuclideanSpace ℝ (Fin 9)) :=
  {u | u 0 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧ u 1 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧
    u 2 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧
    u 3 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧ u 4 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧
    u 5 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧
    u 6 ∈ Set.Icc (-1) 1 ∧ u 7 ∈ Set.Icc (-1) 1 ∧ u 8 ∈ Set.Icc (-1) 1}

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteCtrlBox`. -/
lemma satelliteCtrlBox_def :
    satelliteCtrlBox =
      {u : EuclideanSpace ℝ (Fin 9) |
        u 0 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧ u 1 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧
        u 2 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧
        u 3 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧ u 4 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧
        u 5 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧
        u 6 ∈ Set.Icc (-1) 1 ∧ u 7 ∈ Set.Icc (-1) 1 ∧ u 8 ∈ Set.Icc (-1) 1} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2311_03148.satelliteCtrlBox`. -/
@[simp, grind =]
lemma mem_satelliteCtrlBox_iff {u : EuclideanSpace ℝ (Fin 9)} :
    u ∈ satelliteCtrlBox ↔
      u 0 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧ u 1 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧
        u 2 ∈ Set.Icc (-(6 / 5)) (6 / 5) ∧
        u 3 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧ u 4 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧
        u 5 ∈ Set.Icc (-(3 / 2)) (3 / 2) ∧
        u 6 ∈ Set.Icc (-1) 1 ∧ u 7 ∈ Set.Icc (-1) 1 ∧ u 8 ∈ Set.Icc (-1) 1 :=
  Iff.rfl

/-- The Table 1 9D control box `satelliteCtrlBox` is nonempty (containing `0`). -/
theorem satelliteCtrlBox_nonempty : satelliteCtrlBox.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_satelliteCtrlBox_iff, PiLp.zero_apply, Set.mem_Icc]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Table 1 low-dimensional DP state box
`W = [-1, 15] × [-5, 5] × [-1, 15]`. -/
def satelliteLowStateBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w 0 ∈ Set.Icc (-1) 15 ∧ w 1 ∈ Set.Icc (-5) 5 ∧ w 2 ∈ Set.Icc (-1) 15}

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteLowStateBox`. -/
lemma satelliteLowStateBox_def :
    satelliteLowStateBox =
      {w : EuclideanSpace ℝ (Fin 3) |
        w 0 ∈ Set.Icc (-1) 15 ∧ w 1 ∈ Set.Icc (-5) 5 ∧ w 2 ∈ Set.Icc (-1) 15} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2311_03148.satelliteLowStateBox`. -/
@[simp, grind =]
lemma mem_satelliteLowStateBox_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ satelliteLowStateBox ↔
      w 0 ∈ Set.Icc (-1) 15 ∧ w 1 ∈ Set.Icc (-5) 5 ∧ w 2 ∈ Set.Icc (-1) 15 :=
  Iff.rfl

private lemma section5StateBox_lower_val (i : Fin 3) :
    section5StateBox.lower i = (!₂[-1, -5, -1] : EuclideanSpace ℝ (Fin 3)) i := by
  fin_cases i <;> rfl

private lemma section5StateBox_upper_val (i : Fin 3) :
    section5StateBox.upper i = (!₂[15, 5, 15] : EuclideanSpace ℝ (Fin 3)) i := by
  fin_cases i <;> rfl

/-- `satelliteLowStateBox` coincides exactly with `section5StateBox.toSet` from `AdaptiveGrid`. -/
theorem satelliteLowStateBox_eq_section5StateBox :
    satelliteLowStateBox = section5StateBox.toSet := by
  ext w
  rw [mem_satelliteLowStateBox_iff, CubeCell.mem_toSet_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · rw [section5StateBox_lower_val, section5StateBox_upper_val]; exact h0
    · rw [section5StateBox_lower_val, section5StateBox_upper_val]; exact h1
    · rw [section5StateBox_lower_val, section5StateBox_upper_val]; exact h2
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h 0; rw [section5StateBox_lower_val, section5StateBox_upper_val] at h0; exact h0
    · have h1 := h 1; rw [section5StateBox_lower_val, section5StateBox_upper_val] at h1; exact h1
    · have h2 := h 2; rw [section5StateBox_lower_val, section5StateBox_upper_val] at h2; exact h2

/-- The Table 1 3D DP state box `satelliteLowStateBox` is nonempty (containing `0`). -/
theorem satelliteLowStateBox_nonempty : satelliteLowStateBox.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_satelliteLowStateBox_iff, PiLp.zero_apply, Set.mem_Icc]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Table 1 low-dimensional DP control box `V = [-0.04, 0.04]^3`. -/
def satelliteLowCtrlBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∀ i : Fin 3, v i ∈ Set.Icc (-(1 / 25)) (1 / 25)}

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteLowCtrlBox`. -/
lemma satelliteLowCtrlBox_def :
    satelliteLowCtrlBox =
      {v : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, v i ∈ Set.Icc (-(1 / 25)) (1 / 25)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2311_03148.satelliteLowCtrlBox`. -/
@[simp, grind =]
lemma mem_satelliteLowCtrlBox_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ satelliteLowCtrlBox ↔ ∀ i : Fin 3, v i ∈ Set.Icc (-(1 / 25)) (1 / 25) :=
  Iff.rfl

/-- The Table 1 3D DP control box `satelliteLowCtrlBox` is nonempty (containing `0`). -/
theorem satelliteLowCtrlBox_nonempty : satelliteLowCtrlBox.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [mem_satelliteLowCtrlBox_iff, PiLp.zero_apply, Set.mem_Icc]
  intro _
  constructor <;> norm_num

end ParametersAndBoxes

/-! ### Terminal conditions, dynamics, forward kinematics, and box obstacle -/

section DynamicsAndKinematics

/-- Terminal condition `b : ℝ^18 → ℝ^10` (`Text/numerical_tests.tex`, lines 76–81):
`b₀(x) = α * max(‖Ω(x) - w_ref‖ - r, 0)` penalizes distance outside the goal ball of radius `r`
centered at `w_ref`, and `b_{k+1}(x) = x_{k+9}` (`k : Fin 9`) enforces zero final velocities. -/
noncomputable def satelliteTerminalCond (α r : ℝ) (w_ref : EuclideanSpace ℝ (Fin 3))
    (Ω : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 18)) : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 (Fin.cases (α * max (‖Ω x - w_ref‖ - r) 0)
    (fun k : Fin 9 ↦ x ⟨k.1 + 9, by omega⟩))

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteTerminalCond`. -/
lemma satelliteTerminalCond_def (α r : ℝ) (w_ref : EuclideanSpace ℝ (Fin 3))
    (Ω : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 18)) :
    satelliteTerminalCond α r w_ref Ω x =
      WithLp.toLp 2 (Fin.cases (α * max (‖Ω x - w_ref‖ - r) 0)
        (fun k : Fin 9 ↦ x ⟨k.1 + 9, by omega⟩)) :=
  rfl

/-- Component `0` of `Papers.arxiv_2311_03148.satelliteTerminalCond`. -/
@[simp, grind =]
lemma satelliteTerminalCond_zero (α r : ℝ) (w_ref : EuclideanSpace ℝ (Fin 3))
    (Ω : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 18)) :
    satelliteTerminalCond α r w_ref Ω x 0 = α * max (‖Ω x - w_ref‖ - r) 0 :=
  rfl

/-- Velocity component `k.succ` (`k : Fin 9`) of
`Papers.arxiv_2311_03148.satelliteTerminalCond`. -/
@[simp, grind =]
lemma satelliteTerminalCond_succ (α r : ℝ) (w_ref : EuclideanSpace ℝ (Fin 3))
    (Ω : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 18)) (k : Fin 9) :
    satelliteTerminalCond α r w_ref Ω x k.succ = x ⟨k.1 + 9, by omega⟩ := by
  simp [satelliteTerminalCond_def]

/-- When `0 < α`, `satelliteTerminalCond α r w_ref Ω x = 0` holds iff `Ω x` lies inside the
closed ball of radius `r` around `w_ref` and all `9` velocity components vanish. -/
theorem satelliteTerminalCond_eq_zero_iff {α : ℝ} (hα : 0 < α) (r : ℝ)
    (w_ref : EuclideanSpace ℝ (Fin 3))
    (Ω : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 18)) :
    satelliteTerminalCond α r w_ref Ω x = 0 ↔
      ‖Ω x - w_ref‖ ≤ r ∧ ∀ k : Fin 9, x ⟨k.1 + 9, by omega⟩ = 0 := by
  rw [PiLp.ext_iff, Fin.forall_fin_succ]
  simp only [PiLp.zero_apply, satelliteTerminalCond_zero, satelliteTerminalCond_succ,
    mul_eq_zero, hα.ne', false_or, max_eq_right_iff, sub_nonpos]

/-- Low-dimensional single-integrator DP dynamics `f_bar(w, v) = v`
(`Text/numerical_tests.tex`, line 87). -/
def satelliteLowDynamics :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun _ v ↦ v

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteLowDynamics`. -/
lemma satelliteLowDynamics_def (w v : EuclideanSpace ℝ (Fin 3)) :
    satelliteLowDynamics w v = v :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2311_03148.satelliteLowDynamics`. -/
@[simp, grind =]
lemma satelliteLowDynamics_apply (w v : EuclideanSpace ℝ (Fin 3)) :
    satelliteLowDynamics w v = v :=
  rfl

/-- Diagonal satellite body mass/inertia matrix `M = diag(50, 50, 50, 1.71, 1.71, 2.08)`
(`Text/numerical_tests.tex`, line 36). -/
noncomputable def satelliteDiagMassMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![50, 50, 50, 171 / 100, 171 / 100, 208 / 100]

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteDiagMassMatrix`. -/
lemma satelliteDiagMassMatrix_def :
    satelliteDiagMassMatrix = Matrix.diagonal ![50, 50, 50, 171 / 100, 171 / 100, 208 / 100] :=
  rfl

/-- `satelliteDiagMassMatrix` has an invertible determinant in `ℝ`. -/
theorem isUnit_satelliteDiagMassMatrix : IsUnit satelliteDiagMassMatrix.det := by
  rw [satelliteDiagMassMatrix_def, Matrix.det_diagonal, Fin.prod_univ_six]
  refine Ne.isUnit ?_
  norm_num

/-- Right invertibility `satelliteDiagMassMatrix * satelliteDiagMassMatrix⁻¹ = 1`. -/
theorem satelliteDiagMassMatrix_mul_inv :
    satelliteDiagMassMatrix * satelliteDiagMassMatrix⁻¹ = 1 :=
  Matrix.mul_nonsing_inv satelliteDiagMassMatrix isUnit_satelliteDiagMassMatrix

/-- Left invertibility `satelliteDiagMassMatrix⁻¹ * satelliteDiagMassMatrix = 1`. -/
theorem satelliteDiagMassMatrix_inv_mul :
    satelliteDiagMassMatrix⁻¹ * satelliteDiagMassMatrix = 1 :=
  Matrix.nonsing_inv_mul satelliteDiagMassMatrix isUnit_satelliteDiagMassMatrix

/-- Explicit diagonal inverse of `satelliteDiagMassMatrix`. -/
theorem satelliteDiagMassMatrix_inv_eq :
    satelliteDiagMassMatrix⁻¹ =
      Matrix.diagonal ![1 / 50, 1 / 50, 1 / 50, 100 / 171, 100 / 171, 100 / 208] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [satelliteDiagMassMatrix_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin 6 ↦
      (![50, 50, 50, 171 / 100, 171 / 100, 208 / 100] : Fin 6 → ℝ) i *
        (![1 / 50, 1 / 50, 1 / 50, 100 / 171, 100 / 171, 100 / 208] : Fin 6 → ℝ) i) =
      fun _ ↦ 1 := by
    funext i
    fin_cases i <;> norm_num
  rw [hdiag, Matrix.diagonal_one]

/-- Second-order 18D satellite-manipulator dynamics (`Text/numerical_tests.tex`, lines 32–34):
`f_i(x, u) = x_{i+9}` for `i < 9`, `(massInv *ᵥ fTilde x u_q)_{i-9}` for `9 ≤ i < 15`, and
`u_{i-9}` for `15 ≤ i < 18`. -/
def satelliteDynamics (massInv : Matrix (Fin 6) (Fin 6) ℝ)
    (fTilde : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin 18)) (u : EuclideanSpace ℝ (Fin 9)) :
    EuclideanSpace ℝ (Fin 18) :=
  let uq : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun k : Fin 6 ↦ u ⟨k.1, by omega⟩
  WithLp.toLp 2 fun i : Fin 18 ↦
    if _ : i.1 < 9 then x ⟨i.1 + 9, by omega⟩
    else if _ : i.1 < 15 then (massInv *ᵥ (fTilde x uq).ofLp) ⟨i.1 - 9, by omega⟩
    else u ⟨i.1 - 9, by omega⟩

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteDynamics`. -/
lemma satelliteDynamics_def (massInv : Matrix (Fin 6) (Fin 6) ℝ)
    (fTilde : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin 18)) (u : EuclideanSpace ℝ (Fin 9)) :
    satelliteDynamics massInv fTilde x u =
      WithLp.toLp 2 fun i : Fin 18 ↦
        if _ : i.1 < 9 then x ⟨i.1 + 9, by omega⟩
        else if _ : i.1 < 15 then
          (massInv *ᵥ (fTilde x (WithLp.toLp 2 fun k : Fin 6 ↦ u ⟨k.1, by omega⟩)).ofLp)
            ⟨i.1 - 9, by omega⟩
        else u ⟨i.1 - 9, by omega⟩ :=
  rfl

/-- Evaluation of `satelliteDynamics` on configuration derivatives (`i < 9`). -/
lemma satelliteDynamics_apply_pos (massInv : Matrix (Fin 6) (Fin 6) ℝ)
    (fTilde : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin 18)) (u : EuclideanSpace ℝ (Fin 9))
    {i : Fin 18} (hi : i.1 < 9) :
    satelliteDynamics massInv fTilde x u i = x ⟨i.1 + 9, by omega⟩ := by
  rw [satelliteDynamics_def, PiLp.toLp_apply]
  split_ifs
  rfl

/-- Evaluation of `satelliteDynamics` on body accelerations (`9 ≤ i < 15`). -/
lemma satelliteDynamics_apply_body (massInv : Matrix (Fin 6) (Fin 6) ℝ)
    (fTilde : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin 18)) (u : EuclideanSpace ℝ (Fin 9))
    {i : Fin 18} (hi9 : 9 ≤ i.1) (hi15 : i.1 < 15) :
    satelliteDynamics massInv fTilde x u i =
      (massInv *ᵥ (fTilde x (WithLp.toLp 2 fun k : Fin 6 ↦ u ⟨k.1, by omega⟩)).ofLp)
        ⟨i.1 - 9, by omega⟩ := by
  rw [satelliteDynamics_def, PiLp.toLp_apply]
  split_ifs <;> first | omega | rfl

/-- Evaluation of `satelliteDynamics` on robotic-arm joint accelerations (`15 ≤ i < 18`). -/
lemma satelliteDynamics_apply_arm (massInv : Matrix (Fin 6) (Fin 6) ℝ)
    (fTilde : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin 18)) (u : EuclideanSpace ℝ (Fin 9))
    {i : Fin 18} (hi15 : 15 ≤ i.1) :
    satelliteDynamics massInv fTilde x u i = u ⟨i.1 - 9, by omega⟩ := by
  rw [satelliteDynamics_def, PiLp.toLp_apply]
  split_ifs <;> first | omega | rfl

/-- 3D forward-kinematics map `satelliteTCP : ℝ^18 → ℝ^3` computing the tool center point (TCP)
position of the 2-link robotic arm (mounted at body offset `(0.23, 0, 0)` with link lengths
`0.5 m` and `0.5 m`, rotated by satellite attitude `(x 3, x 4, x 5)` and translated by
`(x 0, x 1, x 2)`). -/
noncomputable def satelliteTCP (x : EuclideanSpace ℝ (Fin 18)) : EuclideanSpace ℝ (Fin 3) :=
  let px := 23 / 100 + (1 / 2) * Real.cos (x 6) * Real.cos (x 7) +
    (1 / 2) * Real.cos (x 6) * Real.cos (x 7 + x 8)
  let py := (1 / 2) * Real.sin (x 6) * Real.cos (x 7) +
    (1 / 2) * Real.sin (x 6) * Real.cos (x 7 + x 8)
  let pz := (1 / 2) * Real.sin (x 7) + (1 / 2) * Real.sin (x 7 + x 8)
  let rx1 := Real.cos (x 3) * py - Real.sin (x 3) * pz
  let rx2 := Real.sin (x 3) * py + Real.cos (x 3) * pz
  let ry0 := Real.cos (x 4) * px + Real.sin (x 4) * rx2
  let ry2 := -Real.sin (x 4) * px + Real.cos (x 4) * rx2
  let rz0 := Real.cos (x 5) * ry0 - Real.sin (x 5) * rx1
  let rz1 := Real.sin (x 5) * ry0 + Real.cos (x 5) * rx1
  WithLp.toLp 2 ![x 0 + rz0, x 1 + rz1, x 2 + ry2]

private noncomputable def satelliteArmOffset (x : EuclideanSpace ℝ (Fin 18)) : Fin 3 → ℝ :=
  ![23 / 100 + (1 / 2) * Real.cos (x 6) * Real.cos (x 7) +
      (1 / 2) * Real.cos (x 6) * Real.cos (x 7 + x 8),
    (1 / 2) * Real.sin (x 6) * Real.cos (x 7) +
      (1 / 2) * Real.sin (x 6) * Real.cos (x 7 + x 8),
    (1 / 2) * Real.sin (x 7) + (1 / 2) * Real.sin (x 7 + x 8)]

private noncomputable def rotXVec (a : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, Real.cos a * v 1 - Real.sin a * v 2, Real.sin a * v 1 + Real.cos a * v 2]

private noncomputable def rotYVec (b : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos b * v 0 + Real.sin b * v 2, v 1, -Real.sin b * v 0 + Real.cos b * v 2]

private noncomputable def rotZVec (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos c * v 0 - Real.sin c * v 1, Real.sin c * v 0 + Real.cos c * v 1, v 2]

private lemma satelliteTCP_eq_rot (x : EuclideanSpace ℝ (Fin 18)) :
    let r := rotZVec (x 5) (rotYVec (x 4) (rotXVec (x 3) (satelliteArmOffset x)))
    satelliteTCP x = WithLp.toLp 2 ![x 0 + r 0, x 1 + r 1, x 2 + r 2] :=
  rfl

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteTCP` on zero satellite body
attitude
`(x 3 = 0, x 4 = 0, x 5 = 0)`. -/
theorem satelliteTCP_at_zero_body_angles {x : EuclideanSpace ℝ (Fin 18)}
    (hx3 : x 3 = 0) (hx4 : x 4 = 0) (hx5 : x 5 = 0) :
    satelliteTCP x = !₂[
      x 0 + 23 / 100 + (1 / 2) * Real.cos (x 6) * Real.cos (x 7) +
        (1 / 2) * Real.cos (x 6) * Real.cos (x 7 + x 8),
      x 1 + (1 / 2) * Real.sin (x 6) * Real.cos (x 7) +
        (1 / 2) * Real.sin (x 6) * Real.cos (x 7 + x 8),
      x 2 + (1 / 2) * Real.sin (x 7) + (1 / 2) * Real.sin (x 7 + x 8)] := by
  ext i
  fin_cases i
  · dsimp [satelliteTCP]; simp [hx3, hx4, hx5, add_assoc]
  · dsimp [satelliteTCP]; simp [hx3, hx4, hx5, add_assoc]
  · dsimp [satelliteTCP]; simp [hx3, hx4, add_assoc]

/-- Evaluation of `Papers.arxiv_2311_03148.satelliteTCP` when both satellite body attitude
`(x 3, x 4, x 5)` and arm joint angles `(x 6, x 7, x 8)` vanish:
`satelliteTCP x = !₂[x 0 + 123 / 100, x 1, x 2]`. -/
theorem satelliteTCP_at_zero_angles {x : EuclideanSpace ℝ (Fin 18)}
    (hx3 : x 3 = 0) (hx4 : x 4 = 0) (hx5 : x 5 = 0)
    (hx6 : x 6 = 0) (hx7 : x 7 = 0) (hx8 : x 8 = 0) :
    satelliteTCP x = !₂[x 0 + 123 / 100, x 1, x 2] := by
  rw [satelliteTCP_at_zero_body_angles hx3 hx4 hx5]
  ext i
  fin_cases i <;> simp [hx6, hx7, hx8]
  ring

private lemma continuous_coord (k : Fin 18) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 18) ↦ x k) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ).continuous

private lemma continuous_satelliteArmOffset (i : Fin 3) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 18) ↦ satelliteArmOffset x i) := by
  fin_cases i
  · change Continuous fun x : EuclideanSpace ℝ (Fin 18) ↦
      23 / 100 + 1 / 2 * Real.cos (x 6) * Real.cos (x 7) +
        1 / 2 * Real.cos (x 6) * Real.cos (x 7 + x 8)
    exact ((continuous_const.add ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_coord 6))).mul (Real.continuous_cos.comp (continuous_coord 7)))).add
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_coord 6))).mul
        (Real.continuous_cos.comp ((continuous_coord 7).add (continuous_coord 8)))))
  · change Continuous fun x : EuclideanSpace ℝ (Fin 18) ↦
      1 / 2 * Real.sin (x 6) * Real.cos (x 7) +
        1 / 2 * Real.sin (x 6) * Real.cos (x 7 + x 8)
    exact (((continuous_const.mul (Real.continuous_sin.comp (continuous_coord 6))).mul
      (Real.continuous_cos.comp (continuous_coord 7))).add
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_coord 6))).mul
        (Real.continuous_cos.comp ((continuous_coord 7).add (continuous_coord 8)))))
  · change Continuous fun x : EuclideanSpace ℝ (Fin 18) ↦
      1 / 2 * Real.sin (x 7) + 1 / 2 * Real.sin (x 7 + x 8)
    exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_coord 7))).add
      (continuous_const.mul (Real.continuous_sin.comp
        ((continuous_coord 7).add (continuous_coord 8)))))

private lemma continuous_rotXVec {a : EuclideanSpace ℝ (Fin 18) → ℝ}
    {v : EuclideanSpace ℝ (Fin 18) → Fin 3 → ℝ}
    (ha : Continuous a) (hv : ∀ i : Fin 3, Continuous (fun x ↦ v x i)) (i : Fin 3) :
    Continuous (fun x ↦ rotXVec (a x) (v x) i) := by
  fin_cases i
  · exact hv 0
  · change Continuous fun x ↦ Real.cos (a x) * v x 1 - Real.sin (a x) * v x 2
    exact ((Real.continuous_cos.comp ha).mul (hv 1)).sub ((Real.continuous_sin.comp ha).mul (hv 2))
  · change Continuous fun x ↦ Real.sin (a x) * v x 1 + Real.cos (a x) * v x 2
    exact ((Real.continuous_sin.comp ha).mul (hv 1)).add ((Real.continuous_cos.comp ha).mul (hv 2))

private lemma continuous_rotYVec {b : EuclideanSpace ℝ (Fin 18) → ℝ}
    {v : EuclideanSpace ℝ (Fin 18) → Fin 3 → ℝ}
    (hb : Continuous b) (hv : ∀ i : Fin 3, Continuous (fun x ↦ v x i)) (i : Fin 3) :
    Continuous (fun x ↦ rotYVec (b x) (v x) i) := by
  fin_cases i
  · change Continuous fun x ↦ Real.cos (b x) * v x 0 + Real.sin (b x) * v x 2
    exact ((Real.continuous_cos.comp hb).mul (hv 0)).add ((Real.continuous_sin.comp hb).mul (hv 2))
  · exact hv 1
  · change Continuous fun x ↦ -Real.sin (b x) * v x 0 + Real.cos (b x) * v x 2
    exact (((Real.continuous_sin.comp hb).neg).mul (hv 0)).add
      ((Real.continuous_cos.comp hb).mul (hv 2))

private lemma continuous_rotZVec {c : EuclideanSpace ℝ (Fin 18) → ℝ}
    {v : EuclideanSpace ℝ (Fin 18) → Fin 3 → ℝ}
    (hc : Continuous c) (hv : ∀ i : Fin 3, Continuous (fun x ↦ v x i)) (i : Fin 3) :
    Continuous (fun x ↦ rotZVec (c x) (v x) i) := by
  fin_cases i
  · change Continuous fun x ↦ Real.cos (c x) * v x 0 - Real.sin (c x) * v x 1
    exact ((Real.continuous_cos.comp hc).mul (hv 0)).sub ((Real.continuous_sin.comp hc).mul (hv 1))
  · change Continuous fun x ↦ Real.sin (c x) * v x 0 + Real.cos (c x) * v x 1
    exact ((Real.continuous_sin.comp hc).mul (hv 0)).add ((Real.continuous_cos.comp hc).mul (hv 1))
  · exact hv 2

/-- The forward-kinematics map `Papers.arxiv_2311_03148.satelliteTCP` is continuous everywhere on
`EuclideanSpace ℝ (Fin 18)`. -/
theorem continuous_satelliteTCP : Continuous satelliteTCP := by
  have hdecomp : satelliteTCP = fun x ↦
      (satelliteTCP x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (satelliteTCP x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (satelliteTCP x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext x i
    fin_cases i <;> simp
  rw [hdecomp]
  have hr : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 18) ↦
      rotZVec (x 5) (rotYVec (x 4) (rotXVec (x 3) (satelliteArmOffset x))) i) :=
    continuous_rotZVec (continuous_coord 5)
      (continuous_rotYVec (continuous_coord 4)
        (continuous_rotXVec (continuous_coord 3) continuous_satelliteArmOffset))
  have hc0 : Continuous (fun x ↦ satelliteTCP x 0) := by
    have h : Continuous (fun x ↦ x 0 + rotZVec (x 5)
        (rotYVec (x 4) (rotXVec (x 3) (satelliteArmOffset x))) 0) :=
      (continuous_coord 0).add (hr 0)
    simpa [satelliteTCP_eq_rot] using h
  have hc1 : Continuous (fun x ↦ satelliteTCP x 1) := by
    have h : Continuous (fun x ↦ x 1 + rotZVec (x 5)
        (rotYVec (x 4) (rotXVec (x 3) (satelliteArmOffset x))) 1) :=
      (continuous_coord 1).add (hr 1)
    simpa [satelliteTCP_eq_rot] using h
  have hc2 : Continuous (fun x ↦ satelliteTCP x 2) := by
    have h : Continuous (fun x ↦ x 2 + rotZVec (x 5)
        (rotYVec (x 4) (rotXVec (x 3) (satelliteArmOffset x))) 2) :=
      (continuous_coord 2).add (hr 2)
    simpa [satelliteTCP_eq_rot] using h
  exact ((hc0.smul continuous_const).add (hc1.smul continuous_const)).add
    (hc2.smul continuous_const)

/-- Exact Fréchet differential of `satelliteTCP` at zero body and arm angles
`(x 3 = x 4 = x 5 = x 6 = x 7 = x 8 = 0)`:
`v ↦ !₂[v 0, v 1 + (123 / 100) * v 5 + v 6, v 2 - (123 / 100) * v 4 + v 7 + (1 / 2) * v 8]`. -/
noncomputable def satelliteTCPZeroAnglesDeriv :
    EuclideanSpace ℝ (Fin 18) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p : Fin 18 → EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ :=
    fun k ↦ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ)
  (p 0).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (p 1 + (123 / 100 : ℝ) • p 5 + p 6).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (p 2 - (123 / 100 : ℝ) • p 4 + p 7 + (1 / 2 : ℝ) • p 8).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- Coordinate evaluation of `Papers.arxiv_2311_03148.satelliteTCPZeroAnglesDeriv`. -/
@[simp, grind =]
theorem satelliteTCPZeroAnglesDeriv_apply (v : EuclideanSpace ℝ (Fin 18)) :
    satelliteTCPZeroAnglesDeriv v =
      !₂[v 0, v 1 + (123 / 100) * v 5 + v 6,
        v 2 - (123 / 100) * v 4 + v 7 + (1 / 2) * v 8] := by
  ext i
  fin_cases i
  · simp [satelliteTCPZeroAnglesDeriv, ContinuousLinearMap.smulRight_apply]
  · simp [satelliteTCPZeroAnglesDeriv, ContinuousLinearMap.smulRight_apply]
  · simp [satelliteTCPZeroAnglesDeriv, ContinuousLinearMap.smulRight_apply]

private lemma hasFDerivAt_proj (k : Fin 18) (x : EuclideanSpace ℝ (Fin 18)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_cos_coord (k : Fin 18) {x : EuclideanSpace ℝ (Fin 18)} (hx : x k = 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ Real.cos (y k))
      (0 : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ) x := by
  have hc := (hasFDerivAt_proj k x).cos
  rw [hx, Real.sin_zero, neg_zero, zero_smul] at hc
  exact hc

private lemma hasFDerivAt_sin_coord (k : Fin 18) {x : EuclideanSpace ℝ (Fin 18)} (hx : x k = 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ Real.sin (y k))
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ) x := by
  have hs := (hasFDerivAt_proj k x).sin
  rw [hx, Real.cos_zero, one_smul] at hs
  exact hs

private lemma fderiv_add {f g : EuclideanSpace ℝ (Fin 18) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 18)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y + g y) (f' + g') x :=
  hf.add hg

private lemma fderiv_sub {f g : EuclideanSpace ℝ (Fin 18) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 18)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y - g y) (f' - g') x :=
  hf.sub hg

private lemma fderiv_mul {f g : EuclideanSpace ℝ (Fin 18) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 18)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y) (f x • g' + g x • f') x :=
  hf.mul hg

private lemma fderiv_const_mul {f : EuclideanSpace ℝ (Fin 18) → ℝ}
    {f' : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 18)}
    (b : ℝ) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ b * f y) (b • f') x :=
  hf.const_mul b

private lemma hasFDerivAt_armOffset_at_zero {x : EuclideanSpace ℝ (Fin 18)}
    (hx6 : x 6 = 0) (hx7 : x 7 = 0) (hx8 : x 8 = 0) :
    let p : Fin 18 → EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ :=
      fun k ↦ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ)
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ satelliteArmOffset y 0)
        (0 : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ) x ∧
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ satelliteArmOffset y 1) (p 6) x ∧
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ satelliteArmOffset y 2)
        (p 7 + (1 / 2 : ℝ) • p 8) x := by
  intro p
  have hc6 := hasFDerivAt_cos_coord 6 hx6
  have hc7 := hasFDerivAt_cos_coord 7 hx7
  have hs6 := hasFDerivAt_sin_coord 6 hx6
  have hs7 := hasFDerivAt_sin_coord 7 hx7
  have hsum78 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ y 7 + y 8) (p 7 + p 8) x :=
    (hasFDerivAt_proj 7 x).add (hasFDerivAt_proj 8 x)
  have hc78 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ Real.cos (y 7 + y 8))
      (0 : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ) x := by
    have h := hsum78.cos
    rw [hx7, hx8, add_zero, Real.sin_zero, neg_zero, zero_smul] at h
    exact h
  have hs78 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 18) ↦ Real.sin (y 7 + y 8))
      (p 7 + p 8) x := by
    have h := hsum78.sin
    rw [hx7, hx8, add_zero, Real.cos_zero, one_smul] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · have h1 := fderiv_mul (fderiv_const_mul (1 / 2 : ℝ) hc6) hc7
    have h2 := fderiv_mul (fderiv_const_mul (1 / 2 : ℝ) hc6) hc78
    exact (fderiv_add (fderiv_add (hasFDerivAt_const (23 / 100 : ℝ) x) h1) h2).congr_fderiv
      (by simp)
  · have h1 := fderiv_mul (fderiv_const_mul (1 / 2 : ℝ) hs6) hc7
    have h2 := fderiv_mul (fderiv_const_mul (1 / 2 : ℝ) hs6) hc78
    refine (fderiv_add h1 h2).congr_fderiv ?_
    ext v; simp [p, hx6, hx7, hx8]; ring
  · have h1 := fderiv_const_mul (1 / 2 : ℝ) hs7
    have h2 := fderiv_const_mul (1 / 2 : ℝ) hs78
    refine (fderiv_add h1 h2).congr_fderiv ?_
    ext v; simp [p]; ring

/-- `satelliteTCP` has exact Fréchet derivative `satelliteTCPZeroAnglesDeriv` whenever both
satellite body angles and arm angles vanish (`x 3 = x 4 = x 5 = x 6 = x 7 = x 8 = 0`).
In particular, on purely translational increments (`v 4 = v 5 = v 6 = v 7 = v 8 = 0`), the
differential acts as `(v 0, v 1, v 2)`. -/
theorem hasFDerivAt_satelliteTCP_at_zero_angles {x : EuclideanSpace ℝ (Fin 18)}
    (hx3 : x 3 = 0) (hx4 : x 4 = 0) (hx5 : x 5 = 0)
    (hx6 : x 6 = 0) (hx7 : x 7 = 0) (hx8 : x 8 = 0) :
    HasFDerivAt satelliteTCP satelliteTCPZeroAnglesDeriv x := by
  let p : Fin 18 → EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ :=
    fun k ↦ (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 18) →L[ℝ] ℝ)
  obtain ⟨ha0, ha1, ha2⟩ := hasFDerivAt_armOffset_at_zero hx6 hx7 hx8
  have hva0 : satelliteArmOffset x 0 = 123 / 100 := by
    simp [satelliteArmOffset, hx6, hx7, hx8]; norm_num
  have hva1 : satelliteArmOffset x 1 = 0 := by simp [satelliteArmOffset, hx6]
  have hva2 : satelliteArmOffset x 2 = 0 := by simp [satelliteArmOffset, hx7, hx8]
  have hc3 := hasFDerivAt_cos_coord 3 hx3
  have hs3 := hasFDerivAt_sin_coord 3 hx3
  have hc4 := hasFDerivAt_cos_coord 4 hx4
  have hs4 := hasFDerivAt_sin_coord 4 hx4
  have hc5 := hasFDerivAt_cos_coord 5 hx5
  have hs5 := hasFDerivAt_sin_coord 5 hx5
  let rx := fun y ↦ rotXVec (y 3) (satelliteArmOffset y)
  have hrx0 : HasFDerivAt (fun y ↦ rx y 0) 0 x := ha0
  have hrx1 : HasFDerivAt (fun y ↦ rx y 1) (p 6) x :=
    (fderiv_sub (fderiv_mul hc3 ha1) (fderiv_mul hs3 ha2)).congr_fderiv
      (by simp [p, hx3, hva1, hva2])
  have hrx2 : HasFDerivAt (fun y ↦ rx y 2) (p 7 + (1 / 2 : ℝ) • p 8) x :=
    (fderiv_add (fderiv_mul hs3 ha1) (fderiv_mul hc3 ha2)).congr_fderiv
      (by simp [p, hx3, hva1, hva2])
  have hvrx0 : rx x 0 = 123 / 100 := by simp [rx, rotXVec, hva0]
  have hvrx1 : rx x 1 = 0 := by simp [rx, rotXVec, hx3, hva1, hva2]
  have hvrx2 : rx x 2 = 0 := by simp [rx, rotXVec, hx3, hva1, hva2]
  let ry := fun y ↦ rotYVec (y 4) (rx y)
  have hry0 : HasFDerivAt (fun y ↦ ry y 0) 0 x :=
    (fderiv_add (fderiv_mul hc4 hrx0) (fderiv_mul hs4 hrx2)).congr_fderiv
      (by simp [hx4, hvrx0, hvrx2])
  have hry1 : HasFDerivAt (fun y ↦ ry y 1) (p 6) x := hrx1
  have hry2 : HasFDerivAt (fun y ↦ ry y 2)
      (-((123 / 100 : ℝ) • p 4) + (p 7 + (1 / 2 : ℝ) • p 8)) x :=
    (fderiv_add (fderiv_mul (hs4.neg) hrx0) (fderiv_mul hc4 hrx2)).congr_fderiv
      (by simp [p, hx4, hvrx0, hvrx2])
  have hvry0 : ry x 0 = 123 / 100 := by simp [ry, rotYVec, hx4, hvrx0, hvrx2]
  have hvry1 : ry x 1 = 0 := hvrx1
  let rz := fun y ↦ rotZVec (y 5) (ry y)
  have hrz0 : HasFDerivAt (fun y ↦ rz y 0) 0 x :=
    (fderiv_sub (fderiv_mul hc5 hry0) (fderiv_mul hs5 hry1)).congr_fderiv
      (by simp [hx5, hvry0, hvry1])
  have hrz1 : HasFDerivAt (fun y ↦ rz y 1) ((123 / 100 : ℝ) • p 5 + p 6) x :=
    (fderiv_add (fderiv_mul hs5 hry0) (fderiv_mul hc5 hry1)).congr_fderiv
      (by simp [p, hx5, hvry0, hvry1])
  have hrz2 : HasFDerivAt (fun y ↦ rz y 2)
      (-((123 / 100 : ℝ) • p 4) + (p 7 + (1 / 2 : ℝ) • p 8)) x := hry2
  have hc0 : HasFDerivAt (fun y ↦ satelliteTCP y 0) (p 0) x :=
    (fderiv_add (hasFDerivAt_proj 0 x) hrz0).congr_fderiv (by simp [p])
  have hc1 : HasFDerivAt (fun y ↦ satelliteTCP y 1)
      (p 1 + (123 / 100 : ℝ) • p 5 + p 6) x :=
    (fderiv_add (hasFDerivAt_proj 1 x) hrz1).congr_fderiv (by ext v; simp [p]; ring)
  have hc2 : HasFDerivAt (fun y ↦ satelliteTCP y 2)
      (p 2 - (123 / 100 : ℝ) • p 4 + p 7 + (1 / 2 : ℝ) • p 8) x :=
    (fderiv_add (hasFDerivAt_proj 2 x) hrz2).congr_fderiv (by ext v; simp [p]; ring)
  have hdecomp : satelliteTCP = fun y ↦
      (satelliteTCP y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (satelliteTCP y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (satelliteTCP y 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext y i
    fin_cases i <;> simp
  rw [hdecomp]
  exact ((hc0.smul_const _).add (hc1.smul_const _)).add (hc2.smul_const _)

/-- Squared Euclidean clearance obstacle constraint relative to axis-aligned rectangular box
`[lo, hi] ⊆ ℝ^3` with safety margin `ε`:
`g(w) = ε^2 - ∑ i, max(0, max(lo i - w i, w i - hi i))^2`.
Nonpositivity `g(w) ≤ 0` holds iff `w` maintains Euclidean distance at least `ε` from `[lo, hi]`.
-/
def satelliteBoxObstacle (lo hi : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε ^ 2 - ∑ i : Fin 3, (max 0 (max (lo i - w i) (w i - hi i))) ^ 2

/-- Definitional expansion of `Papers.arxiv_2311_03148.satelliteBoxObstacle`. -/
lemma satelliteBoxObstacle_def (lo hi : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    satelliteBoxObstacle lo hi ε w =
      ε ^ 2 - ∑ i : Fin 3, (max 0 (max (lo i - w i) (w i - hi i))) ^ 2 :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2311_03148.satelliteBoxObstacle`. -/
@[simp, grind =]
lemma satelliteBoxObstacle_apply (lo hi : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    satelliteBoxObstacle lo hi ε w =
      ε ^ 2 - ∑ i : Fin 3, (max 0 (max (lo i - w i) (w i - hi i))) ^ 2 :=
  rfl

/-- When `0 ≤ ε`, `satelliteBoxObstacle lo hi ε w ≤ 0` iff the Euclidean distance from `w` to the
box `[lo, hi]` is at least `ε`. -/
theorem satelliteBoxObstacle_nonpos_iff {lo hi : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hε : 0 ≤ ε) (w : EuclideanSpace ℝ (Fin 3)) :
    satelliteBoxObstacle lo hi ε w ≤ 0 ↔
      ε ≤ Real.sqrt (∑ i : Fin 3, (max 0 (max (lo i - w i) (w i - hi i))) ^ 2) := by
  rw [satelliteBoxObstacle_apply, sub_nonpos]
  have hS : 0 ≤ ∑ i : Fin 3, (max 0 (max (lo i - w i) (w i - hi i))) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  constructor
  · intro hsq
    exact Real.le_sqrt_of_sq_le hsq
  · intro hsqrt
    have hsq := pow_le_pow_left₀ hε hsqrt 2
    rwa [Real.sq_sqrt hS] at hsq

end DynamicsAndKinematics

/-! ### End-to-end joint benchmark non-vacuity and NLP grid embedding -/

section JointBenchmarkWitness

private noncomputable def cubicBlend (t : ℝ) : ℝ :=
  3 * (t / 450) ^ 2 - 2 * (t / 450) ^ 3

private noncomputable def cubicBlendDeriv (t : ℝ) : ℝ :=
  6 * (t / 450) * (1 - t / 450) / 450

private noncomputable def cubicBlendDeriv2 (t : ℝ) : ℝ :=
  6 * (1 - 2 * (t / 450)) / 450 ^ 2

private lemma cubicBlend_zero : cubicBlend 0 = 0 := by
  simp [cubicBlend]

private lemma cubicBlend_end : cubicBlend 450 = 1 := by
  simp [cubicBlend]
  norm_num

private lemma cubicBlendDeriv_zero : cubicBlendDeriv 0 = 0 := by
  simp [cubicBlendDeriv]

private lemma cubicBlendDeriv_end : cubicBlendDeriv 450 = 0 := by
  simp [cubicBlendDeriv]

private lemma hasDerivAt_cubicBlend (t : ℝ) :
    HasDerivAt cubicBlend (cubicBlendDeriv t) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ s / 450) (1 / 450) t := (hasDerivAt_id t).div_const 450
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * (s / 450) ^ 2)
      (3 * ((2 : ℕ) * (t / 450) ^ (2 - 1) * (1 / 450))) t :=
    (hu.pow 2).const_mul 3
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 * (s / 450) ^ 3)
      (2 * ((3 : ℕ) * (t / 450) ^ (3 - 1) * (1 / 450))) t :=
    (hu.pow 3).const_mul 2
  refine (h2.sub h3).congr_deriv ?_
  dsimp only [cubicBlendDeriv]
  ring

private lemma hasDerivAt_cubicBlendDeriv (t : ℝ) :
    HasDerivAt cubicBlendDeriv (cubicBlendDeriv2 t) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ s / 450) (1 / 450) t := (hasDerivAt_id t).div_const 450
  have hmul := ((hu.const_mul 6).mul ((hasDerivAt_const t (1 : ℝ)).sub hu)).div_const 450
  refine hmul.congr_deriv ?_
  simp only [Pi.sub_apply, cubicBlendDeriv2]
  ring

private lemma cubicBlend_bounds {t : ℝ} (ht : t ∈ Set.Icc 0 450) :
    0 ≤ cubicBlend t ∧ cubicBlend t ≤ 1 := by
  have hu0 : 0 ≤ t / 450 := div_nonneg ht.1 (by norm_num)
  have hu1 : t / 450 ≤ 1 := (div_le_one (by norm_num)).mpr ht.2
  have hlo : cubicBlend t = (t / 450) ^ 2 * (3 - 2 * (t / 450)) := by
    simp only [cubicBlend]; ring
  have hhi : 1 - cubicBlend t = (1 - t / 450) ^ 2 * (1 + 2 * (t / 450)) := by
    simp only [cubicBlend]; ring
  constructor
  · rw [hlo]; exact mul_nonneg (sq_nonneg _) (by linarith)
  · have : 0 ≤ 1 - cubicBlend t := by
      rw [hhi]; exact mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private lemma cubicBlendDeriv_bounds {t : ℝ} (ht : t ∈ Set.Icc 0 450) :
    0 ≤ cubicBlendDeriv t ∧ cubicBlendDeriv t ≤ 1 / 300 := by
  have hu0 : 0 ≤ t / 450 := div_nonneg ht.1 (by norm_num)
  have hu1 : t / 450 ≤ 1 := (div_le_one (by norm_num)).mpr ht.2
  constructor
  · simp only [cubicBlendDeriv]
    have hmul : 0 ≤ 6 * (t / 450) * (1 - t / 450) := by nlinarith
    linarith
  · have hsq : 0 ≤ (t / 450 - 1 / 2) ^ 2 := sq_nonneg _
    simp only [cubicBlendDeriv]
    nlinarith

private lemma cubicBlendDeriv2_bounds {t : ℝ} (ht : t ∈ Set.Icc 0 450) :
    -(1 / 33750) ≤ cubicBlendDeriv2 t ∧ cubicBlendDeriv2 t ≤ 1 / 33750 := by
  have hu0 : 0 ≤ t / 450 := div_nonneg ht.1 (by norm_num)
  have hu1 : t / 450 ≤ 1 := (div_le_one (by norm_num)).mpr ht.2
  simp only [cubicBlendDeriv2]
  constructor <;> linarith

private lemma cubicBlend_disc_step_bounds (j : Fin 20) :
    0 ≤ (cubicBlend (450 * ((j.1 : ℝ) + 1) / 20) - cubicBlend (450 * (j.1 : ℝ) / 20)) /
        (450 / 20) ∧
      (cubicBlend (450 * ((j.1 : ℝ) + 1) / 20) - cubicBlend (450 * (j.1 : ℝ) / 20)) /
        (450 / 20) ≤ 1 / 300 := by
  set τ : ℝ := (j.1 : ℝ) / 20
  have hj_lt : (j.1 : ℝ) ≤ 19 := by exact_mod_cast Nat.le_pred_of_lt j.isLt
  have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 19 / 20 := by dsimp [τ]; linarith
  have h1 : 450 * ((j.1 : ℝ) + 1) / 20 / 450 = τ + 1 / 20 := by dsimp [τ]; ring
  have h0 : 450 * (j.1 : ℝ) / 20 / 450 = τ := by dsimp [τ]; ring
  have halg : (cubicBlend (450 * ((j.1 : ℝ) + 1) / 20) -
      cubicBlend (450 * (j.1 : ℝ) / 20)) / (450 / 20) =
      (1 / 450) * (3 / 2 - 1 / 800 - 6 * (τ - 19 / 40) ^ 2) := by
    simp only [cubicBlend, h1, h0]
    ring
  rw [halg]
  have hsq_nonneg : 0 ≤ (τ - 19 / 40) ^ 2 := sq_nonneg _
  have hsq_le : (τ - 19 / 40) ^ 2 ≤ (19 / 40) ^ 2 := by nlinarith
  constructor <;> nlinarith

private noncomputable def satWitnessState (t : ℝ) : EuclideanSpace ℝ (Fin 18) :=
  WithLp.toLp 2 (fun i : Fin 18 ↦
    if i.1 = 0 then -(23 / 100) + 11 * cubicBlend t
    else if i.1 = 2 then cubicBlend t
    else if i.1 = 9 then 11 * cubicBlendDeriv t
    else if i.1 = 11 then cubicBlendDeriv t
    else 0)

private noncomputable def satWitnessCtrl (t : ℝ) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 (fun i : Fin 9 ↦
    if i.1 = 0 then 50 * (11 * cubicBlendDeriv2 t)
    else if i.1 = 2 then 50 * cubicBlendDeriv2 t
    else 0)

private lemma satWitnessState_mem_box {t : ℝ} (ht : t ∈ Set.Icc 0 450) :
    satWitnessState t ∈ satelliteStateBox := by
  have hs := cubicBlend_bounds ht
  have hsv := cubicBlendDeriv_bounds ht
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [mem_satelliteStateBox_iff]
  have hzero : ∀ k : Fin 18, k.1 ≠ 0 → k.1 ≠ 2 → k.1 ≠ 9 → k.1 ≠ 11 →
      satWitnessState t k = 0 := by
    intro k h0 h2 h9 h11
    dsimp only [satWitnessState, PiLp.toLp_apply]
    split_ifs <;> first | omega | rfl
  have h0 : satWitnessState t 0 = -(23 / 100) + 11 * cubicBlend t := by simp [satWitnessState]
  have h2 : satWitnessState t 2 = cubicBlend t := by simp [satWitnessState]
  have h9 : satWitnessState t 9 = 11 * cubicBlendDeriv t := by simp [satWitnessState]
  have h11 : satWitnessState t 11 = cubicBlendDeriv t := by simp [satWitnessState]
  rw [h0, h2, h9, h11]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_,
    ⟨by linarith, by linarith⟩, ?_, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hzero _ (by decide) (by decide) (by decide) (by decide)] <;>
    simp only [Set.mem_Icc] <;>
    constructor <;> linarith

private lemma satWitnessCtrl_mem_box {t : ℝ} (ht : t ∈ Set.Icc 0 450) :
    satWitnessCtrl t ∈ satelliteCtrlBox := by
  have hsa := cubicBlendDeriv2_bounds ht
  rw [mem_satelliteCtrlBox_iff]
  simp only [satWitnessCtrl, PiLp.toLp_apply, Fin.val_zero, ↓reduceIte, Fin.val_one,
    OfNat.one_ne_ofNat, Fin.val_two, OfNat.ofNat_ne_zero, Set.mem_Icc]
  have hz : ∀ k : Fin 9, k.1 ≠ 0 → k.1 ≠ 2 →
      (if k.1 = 0 then 50 * (11 * cubicBlendDeriv2 t)
      else if k.1 = 2 then 50 * cubicBlendDeriv2 t else 0) = 0 := by
    intro k h0 h2
    simp [h0, h2]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hz _ (by decide) (by decide)] <;>
    exact ⟨by norm_num, by norm_num⟩

private lemma satWitnessState_tcp (t : ℝ) :
    satelliteTCP (satWitnessState t) = !₂[1 + 11 * cubicBlend t, 0, cubicBlend t] := by
  have h3 : satWitnessState t 3 = 0 := by simp [satWitnessState]
  have h4 : satWitnessState t 4 = 0 := by simp [satWitnessState]
  have h5 : satWitnessState t 5 = 0 := by simp [satWitnessState]
  have h6 : satWitnessState t 6 = 0 := by simp [satWitnessState]
  have h7 : satWitnessState t 7 = 0 := by simp [satWitnessState]
  have h8 : satWitnessState t 8 = 0 := by simp [satWitnessState]
  rw [satelliteTCP_at_zero_angles h3 h4 h5 h6 h7 h8]
  ext i
  fin_cases i
  · simp [satWitnessState]; ring
  · simp [satWitnessState]
  · simp [satWitnessState]

private lemma satWitnessState_hasDerivAt (t : ℝ) :
    HasDerivAt satWitnessState
      (satelliteDynamics satelliteDiagMassMatrix⁻¹ (fun _ uq ↦ uq)
        (satWitnessState t) (satWitnessCtrl t)) t := by
  have hd0 : HasDerivAt (fun s : ℝ ↦ -(23 / 100) + 11 * cubicBlend s)
      (11 * cubicBlendDeriv t) t :=
    ((hasDerivAt_cubicBlend t).const_mul 11).const_add (-(23 / 100 : ℝ))
  have hd2 := hasDerivAt_cubicBlend t
  have hd9 := (hasDerivAt_cubicBlendDeriv t).const_mul 11
  have hd11 := hasDerivAt_cubicBlendDeriv t
  have hd := (((hd0.smul_const (EuclideanSpace.single (0 : Fin 18) (1 : ℝ))).add
    (hd2.smul_const (EuclideanSpace.single (2 : Fin 18) (1 : ℝ)))).add
    (hd9.smul_const (EuclideanSpace.single (9 : Fin 18) (1 : ℝ)))).add
    (hd11.smul_const (EuclideanSpace.single (11 : Fin 18) (1 : ℝ)))
  have hfun : ((((fun y ↦ (-(23 / 100) + 11 * cubicBlend y) •
      EuclideanSpace.single (0 : Fin 18) (1 : ℝ)) +
      fun y ↦ cubicBlend y • EuclideanSpace.single (2 : Fin 18) (1 : ℝ)) +
      fun y ↦ (11 * cubicBlendDeriv y) • EuclideanSpace.single (9 : Fin 18) (1 : ℝ)) +
      fun y ↦ cubicBlendDeriv y • EuclideanSpace.single (11 : Fin 18) (1 : ℝ)) =
      satWitnessState := by
    ext s i
    fin_cases i <;> simp [satWitnessState]
  rw [hfun] at hd
  have hval : (11 * cubicBlendDeriv t) • EuclideanSpace.single (0 : Fin 18) (1 : ℝ) +
      (cubicBlendDeriv t) • EuclideanSpace.single (2 : Fin 18) (1 : ℝ) +
      (11 * cubicBlendDeriv2 t) • EuclideanSpace.single (9 : Fin 18) (1 : ℝ) +
      (cubicBlendDeriv2 t) • EuclideanSpace.single (11 : Fin 18) (1 : ℝ) =
      satelliteDynamics satelliteDiagMassMatrix⁻¹ (fun _ uq ↦ uq)
        (satWitnessState t) (satWitnessCtrl t) := by
    ext i
    fin_cases i <;>
      first
      | (rw [satelliteDynamics_apply_pos _ _ _ _ (by decide)]; simp [satWitnessState])
      | (rw [satelliteDynamics_apply_body _ _ _ _ (by decide) (by decide)]
         simp [satelliteDiagMassMatrix_inv_eq, Matrix.mulVec_diagonal, satWitnessCtrl])
      | (rw [satelliteDynamics_apply_arm _ _ _ _ (by decide)]; simp [satWitnessCtrl])
  rwa [hval] at hd

private lemma cumTimeGrid_const_step {M : ℕ} (c : ℝ) (j : Fin (M + 1)) :
    cumTimeGrid (fun _ : Fin M ↦ c) j = (j.1 : ℝ) * c := by
  have hnat : ∀ k : ℕ, (hk : k < M + 1) →
      cumTimeGrid (fun _ : Fin M ↦ c) ⟨k, hk⟩ = (k : ℝ) * c := by
    intro k
    induction k with
    | zero =>
      intro _
      change cumTimeGrid (fun _ : Fin M ↦ c) 0 = _
      rw [cumTimeGrid_zero]
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < M := by omega
      let i : Fin M := ⟨k, hk_lt⟩
      have hsucc : (⟨k + 1, hk⟩ : Fin (M + 1)) = i.succ := rfl
      have hcast : (⟨k, Nat.lt_succ_of_lt hk_lt⟩ : Fin (M + 1)) = i.castSucc := rfl
      rw [hsucc, cumTimeGrid_succ, ← hcast, ih (Nat.lt_succ_of_lt hk_lt), Nat.cast_add,
        Nat.cast_one]
      ring
  exact hnat j.1 j.isLt

private lemma satWitness_obstacle_nonpos (t : ℝ) :
    satelliteBoxObstacle (!₂[4, 2, 0]) (!₂[6, 4, 3]) satelliteSafetyEps
      (satelliteTCP (satWitnessState t)) ≤ 0 := by
  rw [satelliteBoxObstacle_apply, satWitnessState_tcp, Fin.sum_univ_three]
  have h1 : (max 0 (max ((!₂[4, 2, 0] : EuclideanSpace ℝ (Fin 3)) 1 -
      (!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 1)
      ((!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 1 -
      (!₂[6, 4, 3] : EuclideanSpace ℝ (Fin 3)) 1))) ^ 2 = 4 := by
    simp only [Matrix.cons_val_one]
    norm_num
  have h0_nonneg : 0 ≤ (max 0 (max ((!₂[4, 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 -
      (!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 0)
      ((!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 0 -
      (!₂[6, 4, 3] : EuclideanSpace ℝ (Fin 3)) 0))) ^ 2 := sq_nonneg _
  have h2_nonneg : 0 ≤ (max 0 (max ((!₂[4, 2, 0] : EuclideanSpace ℝ (Fin 3)) 2 -
      (!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 2)
      ((!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 2 -
      (!₂[6, 4, 3] : EuclideanSpace ℝ (Fin 3)) 2))) ^ 2 := sq_nonneg _
  have heps : satelliteSafetyEps ^ 2 = 1 / 10000 := by
    simp [satelliteSafetyEps]
    norm_num
  linarith

private lemma satWitness_tcp_mem_low {t : ℝ} (ht : t ∈ Set.Icc 0 450) :
    satelliteTCP (satWitnessState t) ∈ satelliteLowStateBox := by
  have hs := cubicBlend_bounds ht
  rw [satWitnessState_tcp, mem_satelliteLowStateBox_iff]
  have hc0 : (!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 0 =
      1 + 11 * cubicBlend t := rfl
  have hc1 : (!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 1 =
      0 := rfl
  have hc2 : (!₂[1 + 11 * cubicBlend t, 0, cubicBlend t] : EuclideanSpace ℝ (Fin 3)) 2 =
      cubicBlend t := rfl
  rw [hc0, hc1, hc2]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩

private lemma satWitness_vCont_valid {t : ℝ} (ht : t ∈ Set.Icc 0 450) :
    let vCont : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ !₂[11 * cubicBlendDeriv s, 0, cubicBlendDeriv s]
    vCont t ∈ satelliteLowCtrlBox ∧
      HasDerivWithinAt (satelliteTCP ∘ satWitnessState)
        (satelliteLowDynamics (satelliteTCP (satWitnessState t)) (vCont t))
        (Set.Icc 0 450) t := by
  intro vCont
  have hsv := cubicBlendDeriv_bounds ht
  refine ⟨?_, ?_⟩
  · rw [mem_satelliteLowCtrlBox_iff]
    intro i
    fin_cases i
    · change 11 * cubicBlendDeriv t ∈ Set.Icc (-(1 / 25)) (1 / 25)
      exact ⟨by linarith, by linarith⟩
    · change (0 : ℝ) ∈ Set.Icc (-(1 / 25)) (1 / 25)
      exact ⟨by norm_num, by norm_num⟩
    · change cubicBlendDeriv t ∈ Set.Icc (-(1 / 25)) (1 / 25)
      exact ⟨by linarith, by linarith⟩
  · have h3 : satWitnessState t 3 = 0 := by simp [satWitnessState]
    have h4 : satWitnessState t 4 = 0 := by simp [satWitnessState]
    have h5 : satWitnessState t 5 = 0 := by simp [satWitnessState]
    have h6 : satWitnessState t 6 = 0 := by simp [satWitnessState]
    have h7 : satWitnessState t 7 = 0 := by simp [satWitnessState]
    have h8 : satWitnessState t 8 = 0 := by simp [satWitnessState]
    have hcomp : HasDerivWithinAt (satelliteTCP ∘ satWitnessState)
        (satelliteTCPZeroAnglesDeriv (satelliteDynamics satelliteDiagMassMatrix⁻¹
          (fun _ uq ↦ uq) (satWitnessState t) (satWitnessCtrl t)))
        (Set.Icc 0 450) t :=
      (hasFDerivAt_satelliteTCP_at_zero_angles h3 h4 h5 h6 h7 h8).comp_hasDerivWithinAt t
        (satWitnessState_hasDerivAt t).hasDerivWithinAt
    have hproj : satelliteTCPZeroAnglesDeriv (satelliteDynamics satelliteDiagMassMatrix⁻¹
        (fun _ uq ↦ uq) (satWitnessState t) (satWitnessCtrl t)) =
        satelliteLowDynamics (satelliteTCP (satWitnessState t)) (vCont t) := by
      rw [satelliteTCPZeroAnglesDeriv_apply, satelliteLowDynamics_apply]
      have hfpos : ∀ k : Fin 18, (hk : k.1 < 9) →
          satelliteDynamics satelliteDiagMassMatrix⁻¹ (fun _ uq ↦ uq)
            (satWitnessState t) (satWitnessCtrl t) k =
          satWitnessState t ⟨k.1 + 9, by omega⟩ :=
        fun k hk ↦ satelliteDynamics_apply_pos _ _ _ _ hk
      rw [hfpos 0 (by omega), hfpos 1 (by omega), hfpos 2 (by omega), hfpos 4 (by omega),
        hfpos 5 (by omega), hfpos 6 (by omega), hfpos 7 (by omega), hfpos 8 (by omega)]
      ext i
      fin_cases i <;> simp [vCont, satWitnessState]
    rwa [hproj] at hcomp

private lemma satWitness_vDisc_mem_box (i : Fin satelliteDPMaxSteps) :
    let wDisc : Fin (satelliteDPMaxSteps + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ satelliteTCP (satWitnessState (450 * (j.1 : ℝ) / (satelliteDPMaxSteps : ℝ)))
    ((20 / 450 : ℝ) • (wDisc i.succ - wDisc i.castSucc)) ∈ satelliteLowCtrlBox := by
  intro wDisc
  rw [mem_satelliteLowCtrlBox_iff]
  have hstep := cubicBlend_disc_step_bounds i
  intro r
  have hsucc : 450 * ((i.succ : ℕ) : ℝ) / (satelliteDPMaxSteps : ℝ) =
      450 * ((i.1 : ℝ) + 1) / 20 := by
    rw [Fin.val_succ i, Nat.cast_add, Nat.cast_one]
    simp [satelliteDPMaxSteps]
  have hcast : 450 * ((i.castSucc : ℕ) : ℝ) / (satelliteDPMaxSteps : ℝ) =
      450 * (i.1 : ℝ) / 20 := by
    rw [Fin.val_castSucc i]
    simp [satelliteDPMaxSteps]
  change (20 / 450 : ℝ) * (wDisc i.succ r - wDisc i.castSucc r) ∈ Set.Icc (-(1 / 25)) (1 / 25)
  dsimp only [wDisc]
  rw [hsucc, hcast, satWitnessState_tcp, satWitnessState_tcp]
  fin_cases r
  · change (20 / 450 : ℝ) *
        (1 + 11 * cubicBlend (450 * ((i.1 : ℝ) + 1) / 20) -
          (1 + 11 * cubicBlend (450 * (i.1 : ℝ) / 20))) ∈ Set.Icc (-(1 / 25)) (1 / 25)
    have h11 : (20 / 450 : ℝ) *
        (1 + 11 * cubicBlend (450 * ((i.1 : ℝ) + 1) / 20) -
          (1 + 11 * cubicBlend (450 * (i.1 : ℝ) / 20))) =
        11 * ((cubicBlend (450 * ((i.1 : ℝ) + 1) / 20) -
          cubicBlend (450 * (i.1 : ℝ) / 20)) / (450 / 20)) := by ring
    rw [h11]
    exact ⟨by linarith, by linarith⟩
  · change (20 / 450 : ℝ) * ((0 : ℝ) - 0) ∈ Set.Icc (-(1 / 25)) (1 / 25)
    norm_num
  · change (20 / 450 : ℝ) *
        (cubicBlend (450 * ((i.1 : ℝ) + 1) / 20) -
          cubicBlend (450 * (i.1 : ℝ) / 20)) ∈ Set.Icc (-(1 / 25)) (1 / 25)
    have h1 : (20 / 450 : ℝ) *
        (cubicBlend (450 * ((i.1 : ℝ) + 1) / 20) -
          cubicBlend (450 * (i.1 : ℝ) / 20)) =
        (cubicBlend (450 * ((i.1 : ℝ) + 1) / 20) -
          cubicBlend (450 * (i.1 : ℝ) / 20)) / (450 / 20) := by ring
    rw [h1]
    exact ⟨by linarith, by linarith⟩

/-- **End-to-end satellite benchmark joint non-vacuity theorem**: for the concrete Section 5
parameters (`T ∈ [0, 500]`, `M = 20`, `ρ = 40`, `ϱ₁ = ϱ₂ = 1`, `ε = 0.01`, `α = 1000`, `r = 1`,
`w_ref = (12, 0, 1)`), Table 1 boxes `satelliteStateBox`, `satelliteCtrlBox`,
`satelliteLowStateBox`, `satelliteLowCtrlBox`, 18D dynamics
`satelliteDynamics satelliteDiagMassMatrix⁻¹ (fun _ uq ↦ uq)`, 3D kinematics `satelliteTCP`,
terminal condition `satelliteTerminalCond`, and the rectangular obstacle
`[4, 6] × [2, 4] × [0, 3]`, there exists an explicit cubic rest-to-rest trajectory at
`T = 450` that is simultaneously:
1. `IsOverallFeasible` (18D ODE, Table 1 bounds, obstacle clearance `g ≤ 0`, exact `b (x T) = 0`),
2. `IsLDPFeasible` with `ldpCost = 0`,
3. `IsDiscDPFeasible` for `M = 20` with uniform step `h_i = 450 / 20`, `w_i ∈ satelliteLowStateBox`,
   `v_i ∈ satelliteLowCtrlBox`, and `discDPCost = 0`,
4. `IsHDPFeasible` for `p_j(z) = satelliteTCP z - w_j`, and
5. `IsSpaceMappingFeasible` and slack-optimal (`IsMinOn`) at all `21` waypoints `w_j`. -/
theorem exists_satelliteBenchmark_joint_feasible_witness :
    let f := satelliteDynamics satelliteDiagMassMatrix⁻¹ (fun _ uq ↦ uq)
    let g : EuclideanSpace ℝ (Fin 18) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ !₂[satelliteBoxObstacle (!₂[4, 2, 0]) (!₂[6, 4, 3]) satelliteSafetyEps
        (satelliteTCP z)]
    let b := satelliteTerminalCond satelliteGoalAlpha satelliteGoalRadius satelliteGoalRef
      satelliteTCP
    let x₀ : EuclideanSpace ℝ (Fin 18) :=
      WithLp.toLp 2 (fun i : Fin 18 ↦ if i.1 = 0 then -(23 / 100) else 0)
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 18)) (u : ℝ → EuclideanSpace ℝ (Fin 9)) (T : ℝ)
      (vCont : ℝ → EuclideanSpace ℝ (Fin 3))
      (wDisc : Fin (satelliteDPMaxSteps + 1) → EuclideanSpace ℝ (Fin 3))
      (vDisc : Fin satelliteDPMaxSteps → EuclideanSpace ℝ (Fin 3))
      (hDisc : Fin satelliteDPMaxSteps → ℝ),
      T = 450 ∧
      (∀ i : Fin satelliteDPMaxSteps, hDisc i = 450 / 20) ∧
      IsOverallFeasible satelliteStateBox satelliteCtrlBox f g b x₀
        satelliteTimeMin satelliteTimeMax x u T ∧
      IsLDPFeasible satelliteLowStateBox satelliteLowCtrlBox satelliteTCP
        satelliteLowDynamics x₀ satelliteTimeMin satelliteTimeMax
        (satelliteTCP ∘ x) vCont T ∧
      ldpCost satelliteStateBox satelliteTCP g b satellitePenaltyRho
        (satelliteTCP ∘ x) T = 0 ∧
      IsDiscDPFeasible satelliteLowStateBox satelliteLowCtrlBox satelliteTCP
        satelliteLowDynamics x₀ satelliteTimeMin satelliteTimeMax wDisc vDisc hDisc ∧
      discDPCost satelliteStateBox satelliteTCP g b satellitePenaltyRho wDisc hDisc = 0 ∧
      IsHDPFeasible satelliteStateBox satelliteCtrlBox f
        (fun j z ↦ satelliteTCP z - wDisc j) (cumTimeGrid hDisc) x₀
        satelliteTimeMin satelliteTimeMax x u T ∧
      ∀ j : Fin (satelliteDPMaxSteps + 1),
        let xj := x (T * (j.1 : ℝ) / (satelliteDPMaxSteps : ℝ))
        IsSpaceMappingFeasible satelliteStateBox satelliteTCP g (wDisc j) xj (g xj) ∧
          IsMinOn (spaceMappingObj satelliteSpaceMapW1 satelliteSpaceMapW2 x₀ xj)
            {σ | IsSpaceMappingFeasible satelliteStateBox satelliteTCP g (wDisc j) xj σ}
            (g xj) := by
  intro f g b x₀
  let T : ℝ := 450
  let vCont : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ !₂[11 * cubicBlendDeriv t, 0, cubicBlendDeriv t]
  let wDisc : Fin (satelliteDPMaxSteps + 1) → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ satelliteTCP (satWitnessState (T * (j.1 : ℝ) / (satelliteDPMaxSteps : ℝ)))
  let vDisc : Fin satelliteDPMaxSteps → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ (20 / 450 : ℝ) • (wDisc i.succ - wDisc i.castSucc)
  let hDisc : Fin satelliteDPMaxSteps → ℝ := fun _ ↦ 450 / 20
  have hx0_eq : satWitnessState 0 = x₀ := by
    ext i
    by_cases hi0 : i.1 = 0
    · have hi : i = 0 := Fin.ext hi0; subst hi; simp [satWitnessState, x₀, cubicBlend_zero]
    · simp only [satWitnessState, x₀, PiLp.toLp_apply, hi0, ↓reduceIte]
      split_ifs
      · exact cubicBlend_zero
      · exact mul_eq_zero_of_right 11 cubicBlendDeriv_zero
      · exact cubicBlendDeriv_zero
      · rfl
  have hb_eq : b (satWitnessState T) = 0 := by
    refine (satelliteTerminalCond_eq_zero_iff (by norm_num [satelliteGoalAlpha])
      satelliteGoalRadius satelliteGoalRef satelliteTCP (satWitnessState T)).mpr ⟨?_, ?_⟩
    · have htcpT : satelliteTCP (satWitnessState T) = satelliteGoalRef := by
        rw [satWitnessState_tcp]
        ext i; fin_cases i <;> simp [T, cubicBlend_end, satelliteGoalRef]; norm_num
      rw [htcpT, sub_self, norm_zero]
      norm_num [satelliteGoalRadius]
    · intro k
      simp [satWitnessState, T, cubicBlendDeriv_end, show k.1 + 9 ≠ 2 by omega]
  have hg_nonpos : ∀ t ∈ Set.Icc 0 T, IsCompNonpos (g (satWitnessState t)) := fun t _ ↦
    isCompNonpos_iff.mpr fun r ↦ by fin_cases r; exact satWitness_obstacle_nonpos t
  have h_ov : IsOverallFeasible satelliteStateBox satelliteCtrlBox f g b x₀
      satelliteTimeMin satelliteTimeMax satWitnessState satWitnessCtrl T := by
    refine isOverallFeasible_iff.mpr ⟨by norm_num [T],
      ⟨by norm_num [satelliteTimeMin, T], by norm_num [satelliteTimeMax, T]⟩,
      hx0_eq, hb_eq, fun t ht ↦ ⟨satWitnessState_mem_box ht, satWitnessCtrl_mem_box ht,
        hg_nonpos t ht, (satWitnessState_hasDerivAt t).hasDerivWithinAt⟩⟩
  let X' : Set (EuclideanSpace ℝ (Fin 18)) :=
    {y ∈ satelliteStateBox | satelliteTCP y ∈ satelliteLowStateBox}
  have h_ov' : IsOverallFeasible X' satelliteCtrlBox f g b x₀
      satelliteTimeMin satelliteTimeMax satWitnessState satWitnessCtrl T := by
    refine isOverallFeasible_iff.mpr ⟨by norm_num [T],
      ⟨by norm_num [satelliteTimeMin, T], by norm_num [satelliteTimeMax, T]⟩,
      hx0_eq, hb_eq, fun t ht ↦ ⟨⟨satWitnessState_mem_box ht, satWitness_tcp_mem_low ht⟩,
        satWitnessCtrl_mem_box ht, hg_nonpos t ht, (satWitnessState_hasDerivAt t).hasDerivWithinAt⟩⟩
  have h_ldp : IsLDPFeasible satelliteLowStateBox satelliteLowCtrlBox satelliteTCP
      satelliteLowDynamics x₀ satelliteTimeMin satelliteTimeMax
      (satelliteTCP ∘ satWitnessState) vCont T :=
    (isLDPFeasible_comp_and_ldpCost_eq_zero_of_overallFeasible satelliteLowDynamics h_ov'
      (fun _ hy ↦ hy.2) vCont (fun _ ht ↦ satWitness_vCont_valid ht) satellitePenaltyRho).1
  have h_ldp_cost : ldpCost satelliteStateBox satelliteTCP g b satellitePenaltyRho
      (satelliteTCP ∘ satWitnessState) T = 0 := by
    rw [ldpCost_apply]
    have hm : mayerCost satelliteStateBox satelliteTCP b
        ((satelliteTCP ∘ satWitnessState) T) = 0 :=
      mayerCost_eq_zero_of_feasible (satWitnessState_mem_box ⟨by norm_num [T], le_rfl⟩) rfl hb_eq
    have hint : ∫ τ in (0 : ℝ)..T,
        penaltyFun satelliteStateBox satelliteTCP g ((satelliteTCP ∘ satWitnessState) τ) = 0 := by
      have hcongr : Set.EqOn
          (fun τ ↦ penaltyFun satelliteStateBox satelliteTCP g ((satelliteTCP ∘ satWitnessState) τ))
          (fun _ ↦ 0) (Set.uIcc 0 T) := fun τ hτ ↦ by
        rw [Set.uIcc_of_le (by norm_num [T])] at hτ
        exact penaltyFun_eq_zero_of_feasible (satWitnessState_mem_box hτ) rfl (hg_nonpos τ hτ)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [hm, hint, mul_zero, add_zero]
  have htj_mem : ∀ j : Fin (satelliteDPMaxSteps + 1),
      T * (j.1 : ℝ) / (satelliteDPMaxSteps : ℝ) ∈ Set.Icc 0 T := fun j ↦ by
    have hj_le : (j.1 : ℝ) ≤ satelliteDPMaxSteps := by
      exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hpos : (0 : ℝ) < satelliteDPMaxSteps := by norm_num [satelliteDPMaxSteps]
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by norm_num [T]) ((div_le_one hpos).mpr hj_le)
  have h_disc_feas : IsDiscDPFeasible satelliteLowStateBox satelliteLowCtrlBox satelliteTCP
      satelliteLowDynamics x₀ satelliteTimeMin satelliteTimeMax wDisc vDisc hDisc := by
    refine isDiscDPFeasible_iff.mpr ⟨?_, ?_, fun j ↦ satWitness_tcp_mem_low (htj_mem j),
      fun i ↦ ⟨satWitness_vDisc_mem_box i, ?_⟩⟩
    · exact mem_stepSeqSet_of_box_bounds (by norm_num [satelliteDPMaxSteps])
        (by norm_num [satelliteTimeMin]) fun i ↦ by
        simp only [hDisc, satelliteTimeMin, satelliteTimeMax, satelliteDPMaxSteps]
        norm_num
    · have hw0 : T * ((0 : Fin (satelliteDPMaxSteps + 1)).1 : ℝ) /
          (satelliteDPMaxSteps : ℝ) = 0 := by simp
      dsimp only [wDisc]; rw [hw0, hx0_eq]
    · ext r
      rw [eulerStep_apply, satelliteLowDynamics_apply]
      have hh : hDisc i = 450 / 20 := rfl
      have hv : vDisc i r = (20 / 450 : ℝ) * (wDisc i.succ r - wDisc i.castSucc r) := rfl
      rw [hh, hv]
      ring
  have h_disc_cost : discDPCost satelliteStateBox satelliteTCP g b satellitePenaltyRho
      wDisc hDisc = 0 := by
    rw [discDPCost_def]
    have hm : mayerCost satelliteStateBox satelliteTCP b
        (wDisc (Fin.last satelliteDPMaxSteps)) = 0 := by
      have hlast_t : T * ((Fin.last satelliteDPMaxSteps).1 : ℝ) /
          (satelliteDPMaxSteps : ℝ) = T := by simp [satelliteDPMaxSteps]
      have hw_last : satelliteTCP (satWitnessState T) =
          wDisc (Fin.last satelliteDPMaxSteps) := by dsimp only [wDisc]; rw [hlast_t]
      exact mayerCost_eq_zero_of_feasible
        (satWitnessState_mem_box ⟨by norm_num [T], le_rfl⟩) hw_last hb_eq
    have hsum : ∑ i : Fin satelliteDPMaxSteps,
        hDisc i * penaltyFun satelliteStateBox satelliteTCP g (wDisc i.castSucc) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hpen : penaltyFun satelliteStateBox satelliteTCP g (wDisc i.castSucc) = 0 :=
        penaltyFun_eq_zero_of_feasible (satWitnessState_mem_box (htj_mem i.castSucc)) rfl
          (hg_nonpos _ (htj_mem i.castSucc))
      rw [hpen, mul_zero]
    rw [hm, hsum, mul_zero, add_zero]
  have h_tau_eq : ∀ j : Fin (satelliteDPMaxSteps + 1),
      cumTimeGrid hDisc j = T * (j.1 : ℝ) / (satelliteDPMaxSteps : ℝ) := fun j ↦ by
    have hdisc_eq : hDisc = fun _ : Fin satelliteDPMaxSteps ↦ (450 / 20 : ℝ) := rfl
    rw [hdisc_eq, cumTimeGrid_const_step]; simp only [T, satelliteDPMaxSteps]; ring
  have h_tau_last : cumTimeGrid hDisc (Fin.last satelliteDPMaxSteps) = T := by
    simpa [satelliteDPMaxSteps] using h_tau_eq (Fin.last satelliteDPMaxSteps)
  have h_scaled_eq : ∀ j : Fin (satelliteDPMaxSteps + 1),
      scaledWaypointTime T (cumTimeGrid hDisc) j =
        T * (j.1 : ℝ) / (satelliteDPMaxSteps : ℝ) := fun j ↦ by
    have hne : cumTimeGrid hDisc (Fin.last satelliteDPMaxSteps) ≠ 0 := by
      rw [h_tau_last]; norm_num [T]
    rw [scaledWaypointTime_eq_self_of_eq_last h_tau_last.symm hne j, h_tau_eq j]
  have h_hdp : IsHDPFeasible satelliteStateBox satelliteCtrlBox f
      (fun j z ↦ satelliteTCP z - wDisc j) (cumTimeGrid hDisc) x₀
      satelliteTimeMin satelliteTimeMax satWitnessState satWitnessCtrl T := by
    refine isHDPFeasible_iff.mpr ⟨by norm_num [T],
      ⟨by norm_num [satelliteTimeMin, T], by norm_num [satelliteTimeMax, T]⟩,
      hx0_eq, fun j ↦ ?_, fun t ht ↦ ⟨satWitnessState_mem_box ht, satWitnessCtrl_mem_box ht,
        (satWitnessState_hasDerivAt t).hasDerivWithinAt⟩⟩
    rw [h_scaled_eq j]
    exact sub_self _
  have h_sm : ∀ j : Fin (satelliteDPMaxSteps + 1),
      let xj := satWitnessState (T * (j.1 : ℝ) / (satelliteDPMaxSteps : ℝ))
      IsSpaceMappingFeasible satelliteStateBox satelliteTCP g (wDisc j) xj (g xj) ∧
        IsMinOn (spaceMappingObj satelliteSpaceMapW1 satelliteSpaceMapW2 x₀ xj)
          {σ | IsSpaceMappingFeasible satelliteStateBox satelliteTCP g (wDisc j) xj σ}
          (g xj) := by
    intro j xj
    exact isMinOn_spaceMapping_slack (ϱ₁ := satelliteSpaceMapW1) (x_prev := x₀)
      (satWitnessState_mem_box (htj_mem j)) rfl
      (hg_nonpos _ (htj_mem j)) (by norm_num [satelliteSpaceMapW2])
  exact ⟨satWitnessState, satWitnessCtrl, T, vCont, wDisc, vDisc, hDisc, rfl, fun _ ↦ rfl,
    h_ov, h_ldp, h_ldp_cost, h_disc_feas, h_disc_cost, h_hdp, h_sm⟩

/-- Embedding of the `M = 20` DP waypoint grid (`satelliteDPMaxSteps`) into the `N = 200`
equidistant NLP time discretization grid (`satelliteNLPMaxSteps`, `Text/numerical_tests.tex`,
line 89): each DP waypoint index `j : Fin 21` maps to `10 * j : Fin 201`, aligning exact
waypoint timestamps `tGrid (emb j) = scaledWaypointTime T (cumTimeGrid h) j`. -/
theorem satelliteNLP_grid_embeds_dp_waypoints (T : ℝ) (hT : 0 ≤ T) :
    let h : Fin satelliteDPMaxSteps → ℝ := fun _ ↦ T / satelliteDPMaxSteps
    let tGrid : Fin (satelliteNLPMaxSteps + 1) → ℝ :=
      fun i ↦ T * (i.1 : ℝ) / satelliteNLPMaxSteps
    let emb : Fin (satelliteDPMaxSteps + 1) → Fin (satelliteNLPMaxSteps + 1) :=
      fun j ↦ ⟨10 * j.1, by
        have hj := j.isLt
        simp only [satelliteDPMaxSteps, satelliteNLPMaxSteps] at hj ⊢
        omega⟩
    tGrid 0 = 0 ∧
      tGrid (Fin.last satelliteNLPMaxSteps) = T ∧
      Monotone tGrid ∧
      (0 < T → ∀ j : Fin (satelliteDPMaxSteps + 1),
        tGrid (emb j) = scaledWaypointTime T (cumTimeGrid h) j) := by
  intro h tGrid emb
  have htau : ∀ j : Fin (satelliteDPMaxSteps + 1),
      cumTimeGrid h j = T * (j.1 : ℝ) / satelliteDPMaxSteps := fun j ↦ by
    have hh : h = fun _ : Fin satelliteDPMaxSteps ↦ T / satelliteDPMaxSteps := rfl
    rw [hh, cumTimeGrid_const_step]
    ring
  refine ⟨by simp [tGrid], by simp [tGrid, satelliteNLPMaxSteps], fun a b hab ↦ ?_,
    fun hT_pos j ↦ ?_⟩
  · dsimp only [tGrid]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hT) (Nat.cast_nonneg _)
  · have hlast : cumTimeGrid h (Fin.last satelliteDPMaxSteps) = T := by
      simpa [satelliteDPMaxSteps] using htau (Fin.last satelliteDPMaxSteps)
    have hne : cumTimeGrid h (Fin.last satelliteDPMaxSteps) ≠ 0 := by
      rw [hlast]; exact hT_pos.ne'
    rw [scaledWaypointTime_eq_self_of_eq_last hlast.symm hne j, htau j]
    dsimp only [tGrid, emb]
    simp only [Nat.cast_mul, Nat.cast_ofNat, satelliteDPMaxSteps, satelliteNLPMaxSteps]
    ring

end JointBenchmarkWitness

end Papers.arxiv_2311_03148
