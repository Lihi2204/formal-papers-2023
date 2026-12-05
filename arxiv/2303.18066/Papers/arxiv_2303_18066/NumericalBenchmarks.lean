module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Nurkanović, Jonathan Frey, Anton
   Pozharskiy, Moritz Diehl, "Finite Elements with Switch Detection for Direct Optimal Control
   of Nonsmooth Systems with Set-Valued Step Functions", arXiv:2303.18066,
   https://arxiv.org/abs/2303.18066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2303_18066.FESDDiscretization

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Numerical Examples: Switched Oscillator and Planar Hopper with State Jumps

This module formalizes Section IV (`Numerical examples`, Subsections IV.A and IV.B, Eqs. 23–24) of
Armin Nurkanović, Jonathan Frey, Anton Pozharskiy, and Moritz Diehl, *"Finite Elements with
Switch Detection for Direct Optimal Control of Nonsmooth Systems with Set-Valued Step Functions"*
(`arXiv:2303.18066v2`), under standard Lean axioms:

1. **Switched oscillator integration-order benchmark (`\label{eq:ode_oscilator}`, Eq. 23)**:
   system matrices `oscillatorA1` and `oscillatorA2` with frequency `ω = 2π`, circular switching
   surface `oscillatorSwitch x = x₀² + x₁² - 1`, exact piecewise-smooth spiral trajectory
   `oscillatorExactSol` on `[0, π / 2]` crossing `c(x) = 0` transversally at `t_s = 1` with
   derivative `2`, right-hand side jump `![0, 4π]` causing `O(h)` local switch-miss error on
   irrational-horizon uniform grids (`not_exists_uniform_grid_hit_one`), and `O(h⁴)` single-step
   local accuracy (`oscillator_radauIIA2_local_order_four`, global order `2 n_s - 1 = 3`) for
   2-stage Radau IIA (`ButcherTableau.radauIIA2`) on switch-aligned subintervals via
   `ButcherTableau.norm_radauIIA2_stageOut_sub_exact_le`.
2. **Planar hopper with state jumps and friction (`\label{eq:robot_no_slip}`, Eq. 24)**:
   diagonal inertia matrix `hopperMassMatrix`, gap function `hopperGap`, normal and tangential
   contact Jacobians `hopperNormal` and `hopperTangent`, 9-state time-freezing vector
   `x = (q, v, t)`, complete 4-row sign-tree matrix `hopperSignMatrix` decomposing `R₁ ∪ R₂ ∪ R₃`,
   normal contact force multiplier identity
   `stepMultiplier hopperSignMatrix α 2 + stepMultiplier hopperSignMatrix α 3 = (1 - α₀)(1 - α₁)`,
   free-flight and impact dynamics `hopperDynamics` with clock rate `1` in `R₁` and `0` in
   `R₂, R₃`, and the no-slip complementarity path constraint `HopperNoSlipConstraint`.

## Main declarations

- **Section IV.A (switched oscillator, `\label{eq:ode_oscilator}`)**: `oscillatorOmega`,
  `oscillatorA1`, `oscillatorA2`, `oscillatorSwitch`, `oscillatorInit`, `oscillatorHorizon`,
  `oscillatorSignMatrix`, `isCompleteSignPartition_oscillatorSignMatrix`, `oscillatorPreBranch`,
  `oscillatorPostBranch`, `oscillatorExactSol`, `oscillatorExactSol_zero`, `oscillatorExactSol_one`,
  `continuous_oscillatorExactSol`, `oscillatorSwitch_exactSol_of_lt_one`,
  `oscillatorSwitch_exactSol_one`, `oscillatorSwitch_exactSol_of_gt_one`,
  `hasDerivAt_oscillatorExactSol_of_lt_one`, `hasDerivAt_oscillatorExactSol_of_gt_one`,
  `hasDerivAt_oscillatorSwitch_exactSol_one`, `oscillator_vectorField_jump_at_one`,
  `not_exists_uniform_grid_hit_one`, `oscillator_radauIIA2_local_order_four`.
- **Section IV.B (planar hopper, `\label{eq:robot_no_slip}`)**: `hopperMassDiag`,
  `hopperMassMatrix`, `hopperMassDiag_pos`, `isUnit_hopperMassMatrix_det`, `hopperGap`,
  `hopperNormal`, `hopperTangent`, `hopperPos`, `hopperVel`, `hopperClock`, `hopperSwitch`,
  `hopperSignMatrix`, `isCompleteSignPartition_hopperSignMatrix`, `hopperR1_eq_union`,
  `hopperR2_eq`, `hopperR3_eq`, `hopper_normal_force_multiplier`, `hopperDynamics`,
  `hopperDynamics_clock_R1`, `hopperDynamics_clock_R23`, `hopper_convex_clock_rate`,
  `HopperNoSlipConstraint`, `hopperNoSlip_imp_tangential_zero`,
  `hopperNoSlip_imp_tangential_zero_of_contact`.

## Source correspondence

- `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`):
  - Section IV.A, `\label{eq:ode_oscilator}` (Eq. 23, lines 752–789): `oscillatorOmega`,
    `oscillatorA1`, `oscillatorA2`, `oscillatorSwitch`, `oscillatorInit`, `oscillatorHorizon`,
    `oscillatorExactSol`, `oscillatorExactSol_zero`, `oscillatorExactSol_one`,
    `continuous_oscillatorExactSol`, `oscillatorSwitch_exactSol_of_lt_one`,
    `oscillatorSwitch_exactSol_one`, `oscillatorSwitch_exactSol_of_gt_one`,
    `hasDerivAt_oscillatorExactSol_of_lt_one`, `hasDerivAt_oscillatorExactSol_of_gt_one`,
    `hasDerivAt_oscillatorSwitch_exactSol_one`, `oscillator_vectorField_jump_at_one`,
    `not_exists_uniform_grid_hit_one`, `oscillator_radauIIA2_local_order_four`.
  - Section IV.B, `\label{eq:robot_no_slip}` (Eq. 24, lines 790–866): `hopperMassDiag`,
    `hopperMassMatrix`, `hopperMassDiag_pos`, `isUnit_hopperMassMatrix_det`, `hopperGap`,
    `hopperNormal`, `hopperTangent`, `hopperPos`, `hopperVel`, `hopperClock`, `hopperSwitch`,
    `hopperSignMatrix`, `isCompleteSignPartition_hopperSignMatrix`, `hopperR1_eq_union`,
    `hopperR2_eq`, `hopperR3_eq`, `hopper_normal_force_multiplier`, `hopperDynamics`,
    `hopperDynamics_clock_R1`, `hopperDynamics_clock_R23`, `hopper_convex_clock_rate`,
    `HopperNoSlipConstraint`, `hopperNoSlip_imp_tangential_zero`,
    `hopperNoSlip_imp_tangential_zero_of_contact`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2303_18066

private lemma signBool_true : signBool true = 1 := rfl

private lemma signBool_false : signBool false = -1 := rfl

private lemma mem_pssRegion_iff {E : Type*} {n_f n_c : ℕ}
    {S : Matrix (Fin n_f) (Fin n_c) ℝ} {c : E → (Fin n_c → ℝ)} {i : Fin n_f} {x : E} :
    x ∈ pssRegion S c i ↔ ∀ j ∈ activeSwitchIndices S i, 0 < S i j * c x j :=
  Iff.rfl

/-! ### Section IV.A: Switched Oscillator Benchmark (`\label{eq:ode_oscilator}`, Eq. 23) -/

section SwitchedOscillator

/-- Angular frequency `ω = 2π` of the planar switched spiral oscillator
(`\label{eq:ode_oscilator}`, Eq. 23). -/
noncomputable def oscillatorOmega : ℝ := 2 * Real.pi

/-- Inner-region linear system matrix `A₁ = [[1, ω], [-ω, 1]]` on `R₁ = {x | ‖x‖₂² - 1 < 0}`
(`\label{eq:ode_oscilator}`, Eq. 23). -/
noncomputable def oscillatorA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, oscillatorOmega], ![-oscillatorOmega, 1]]

/-- Outer-region linear system matrix `A₂ = [[1, -ω], [ω, 1]]` on `R₂ = {x | ‖x‖₂² - 1 > 0}`
(`\label{eq:ode_oscilator}`, Eq. 23). -/
noncomputable def oscillatorA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -oscillatorOmega], ![oscillatorOmega, 1]]

/-- Circular switching function `c(x) = ‖x‖₂² - 1 = x₀² + x₁² - 1` (`\label{eq:ode_oscilator}`,
Eq. 23). -/
def oscillatorSwitch (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 - 1

/-- Initial state `x(0) = (e⁻¹, 0)` of the switched oscillator (`\label{eq:ode_oscilator}`,
Eq. 23). -/
noncomputable def oscillatorInit : Fin 2 → ℝ :=
  ![Real.exp (-1), 0]

/-- Simulation time horizon `T = π / 2` (`\label{eq:ode_oscilator}`, Eq. 23). -/
noncomputable def oscillatorHorizon : ℝ :=
  Real.pi / 2

/-- Sign matrix `S = [[-1], [1]]` partitioning `ℝ²` into `R₁ = {c(x) < 0}` and `R₂ = {c(x) > 0}`
(`\label{eq:ode_oscilator}`, Eq. 23). -/
def oscillatorSignMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![-1], ![1]]

/-- `oscillatorSignMatrix` defines a complete binary sign-tree partition. -/
theorem isCompleteSignPartition_oscillatorSignMatrix :
    IsCompleteSignPartition oscillatorSignMatrix := by
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun σ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [oscillatorSignMatrix]
  · fin_cases i <;> exact ⟨0, by simp [oscillatorSignMatrix]⟩
  · cases h0 : σ 0
    · refine ⟨0, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j; simp [oscillatorSignMatrix, signBool_false, h0]
      · fin_cases i
        · rfl
        · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, oscillatorSignMatrix])
          norm_num [oscillatorSignMatrix, signBool_false, h0] at h
    · refine ⟨1, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j; simp [oscillatorSignMatrix, signBool_true, h0]
      · fin_cases i
        · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, oscillatorSignMatrix])
          norm_num [oscillatorSignMatrix, signBool_true, h0] at h
        · rfl

/-- Smooth pre-switch spiral branch `t ↦ (exp(t - 1) cos(ωt), -exp(t - 1) sin(ωt))` solving
`\dot{x} = A₁ x` across `ℝ`. -/
noncomputable def oscillatorPreBranch (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (t - 1) * Real.cos (oscillatorOmega * t),
    -Real.exp (t - 1) * Real.sin (oscillatorOmega * t)]

/-- Smooth post-switch spiral branch `t ↦ (exp(t - 1) cos(ω(t - 1)), exp(t - 1) sin(ω(t - 1)))`
solving `\dot{x} = A₂ x` across `ℝ`. -/
noncomputable def oscillatorPostBranch (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (t - 1) * Real.cos (oscillatorOmega * (t - 1)),
    Real.exp (t - 1) * Real.sin (oscillatorOmega * (t - 1))]

/-- Exact piecewise-smooth trajectory of the switched oscillator (`\label{eq:ode_oscilator}`,
Eq. 23) with switching instant `t_s = 1`. -/
noncomputable def oscillatorExactSol (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 1 then
    ![Real.exp (t - 1) * Real.cos (oscillatorOmega * t),
      -Real.exp (t - 1) * Real.sin (oscillatorOmega * t)]
  else
    ![Real.exp (t - 1) * Real.cos (oscillatorOmega * (t - 1)),
      Real.exp (t - 1) * Real.sin (oscillatorOmega * (t - 1))]

private lemma oscillatorExactSol_eq_ite (t : ℝ) :
    oscillatorExactSol t = if t ≤ 1 then oscillatorPreBranch t else oscillatorPostBranch t :=
  rfl

private lemma oscillatorExactSol_of_le_one {t : ℝ} (ht : t ≤ 1) :
    oscillatorExactSol t = oscillatorPreBranch t := by
  rw [oscillatorExactSol_eq_ite]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot

private lemma oscillatorExactSol_of_gt_one {t : ℝ} (ht : 1 < t) :
    oscillatorExactSol t = oscillatorPostBranch t := by
  rw [oscillatorExactSol_eq_ite]
  exact ite_eq_right_iff.mpr fun hle ↦ absurd ht (not_lt.mpr hle)

/-- `oscillatorExactSol` satisfies the initial condition `x(0) = (e⁻¹, 0)`. -/
theorem oscillatorExactSol_zero : oscillatorExactSol 0 = oscillatorInit := by
  rw [oscillatorExactSol_of_le_one zero_le_one]
  ext i
  fin_cases i <;> simp [oscillatorPreBranch, oscillatorInit]

private lemma oscillatorPreBranch_one : oscillatorPreBranch 1 = ![1, 0] := by
  ext i
  fin_cases i <;> simp [oscillatorPreBranch, oscillatorOmega]

private lemma oscillatorPostBranch_one : oscillatorPostBranch 1 = ![1, 0] := by
  ext i
  fin_cases i <;> simp [oscillatorPostBranch]

/-- `oscillatorExactSol` crosses the unit circle at `t_s = 1` with `x(1) = (1, 0)`. -/
theorem oscillatorExactSol_one : oscillatorExactSol 1 = ![1, 0] := by
  rw [oscillatorExactSol_of_le_one le_rfl, oscillatorPreBranch_one]

private lemma contDiff_oscillatorPreBranch : ContDiff ℝ ⊤ oscillatorPreBranch := by
  rw [contDiff_pi]
  intro i
  have hsub : ContDiff ℝ ⊤ (fun t : ℝ ↦ t - 1) := contDiff_id.sub contDiff_const
  have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (t - 1)) := Real.contDiff_exp.comp hsub
  have harg : ContDiff ℝ ⊤ (fun t : ℝ ↦ oscillatorOmega * t) := contDiff_const.mul contDiff_id
  fin_cases i
  · exact hexp.mul (Real.contDiff_cos.comp harg)
  · exact hexp.neg.mul (Real.contDiff_sin.comp harg)

private lemma contDiff_oscillatorPostBranch : ContDiff ℝ ⊤ oscillatorPostBranch := by
  rw [contDiff_pi]
  intro i
  have hsub : ContDiff ℝ ⊤ (fun t : ℝ ↦ t - 1) := contDiff_id.sub contDiff_const
  have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (t - 1)) := Real.contDiff_exp.comp hsub
  have harg : ContDiff ℝ ⊤ (fun t : ℝ ↦ oscillatorOmega * (t - 1)) := contDiff_const.mul hsub
  fin_cases i
  · exact hexp.mul (Real.contDiff_cos.comp harg)
  · exact hexp.mul (Real.contDiff_sin.comp harg)

/-- `oscillatorExactSol` is globally continuous across the switching instant `t_s = 1`. -/
theorem continuous_oscillatorExactSol : Continuous oscillatorExactSol := by
  rw [show oscillatorExactSol = fun t ↦
      if t ≤ 1 then oscillatorPreBranch t else oscillatorPostBranch t from
    funext oscillatorExactSol_eq_ite]
  refine Continuous.if_le contDiff_oscillatorPreBranch.continuous
    contDiff_oscillatorPostBranch.continuous continuous_id continuous_const fun t ht ↦ ?_
  rw [ht, oscillatorPreBranch_one, oscillatorPostBranch_one]

private lemma oscillatorSwitch_exactSol_eq (t : ℝ) :
    oscillatorSwitch (oscillatorExactSol t) = Real.exp (t - 1) ^ 2 - 1 := by
  by_cases ht : t ≤ 1
  · rw [oscillatorExactSol_of_le_one ht]
    simp only [oscillatorSwitch, oscillatorPreBranch, Matrix.cons_val_zero, Matrix.cons_val_one]
    have htrig :
        (Real.exp (t - 1) * Real.cos (oscillatorOmega * t)) ^ 2 +
          (-Real.exp (t - 1) * Real.sin (oscillatorOmega * t)) ^ 2 =
        Real.exp (t - 1) ^ 2 *
          (Real.sin (oscillatorOmega * t) ^ 2 + Real.cos (oscillatorOmega * t) ^ 2) := by ring
    rw [htrig, Real.sin_sq_add_cos_sq, mul_one]
  · rw [oscillatorExactSol_of_gt_one (not_le.mp ht)]
    simp only [oscillatorSwitch, oscillatorPostBranch, Matrix.cons_val_zero, Matrix.cons_val_one]
    have htrig :
        (Real.exp (t - 1) * Real.cos (oscillatorOmega * (t - 1))) ^ 2 +
          (Real.exp (t - 1) * Real.sin (oscillatorOmega * (t - 1))) ^ 2 =
        Real.exp (t - 1) ^ 2 *
          (Real.sin (oscillatorOmega * (t - 1)) ^ 2 +
            Real.cos (oscillatorOmega * (t - 1)) ^ 2) := by ring
    rw [htrig, Real.sin_sq_add_cos_sq, mul_one]

/-- For `t < 1`, `oscillatorExactSol t` remains strictly in the inner region `R₁ = {c(x) < 0}`. -/
theorem oscillatorSwitch_exactSol_of_lt_one {t : ℝ} (ht : t < 1) :
    oscillatorSwitch (oscillatorExactSol t) < 0 := by
  rw [oscillatorSwitch_exactSol_eq]
  have hexp_pos : 0 < Real.exp (t - 1) := Real.exp_pos _
  have hexp_lt : Real.exp (t - 1) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr ht)
  nlinarith

/-- At `t_s = 1`, `oscillatorExactSol 1` lies on the switching manifold `c(x) = 0`. -/
theorem oscillatorSwitch_exactSol_one :
    oscillatorSwitch (oscillatorExactSol 1) = 0 := by
  rw [oscillatorSwitch_exactSol_eq]
  simp

/-- For `1 < t`, `oscillatorExactSol t` lies strictly in the outer region `R₂ = {c(x) > 0}`. -/
theorem oscillatorSwitch_exactSol_of_gt_one {t : ℝ} (ht : 1 < t) :
    0 < oscillatorSwitch (oscillatorExactSol t) := by
  rw [oscillatorSwitch_exactSol_eq]
  have hexp_gt : 1 < Real.exp (t - 1) := Real.one_lt_exp_iff.mpr (sub_pos.mpr ht)
  nlinarith

private lemma hasDerivAt_oscillatorPreBranch (t : ℝ) :
    HasDerivAt oscillatorPreBranch (oscillatorA1 *ᵥ oscillatorPreBranch t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 1)) (Real.exp (t - 1)) t := by
    simpa using hsub.exp
  have harg : HasDerivAt (fun s : ℝ ↦ oscillatorOmega * s) oscillatorOmega t := by
    simpa using (hasDerivAt_id t).const_mul oscillatorOmega
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (oscillatorOmega * s))
      (-Real.sin (oscillatorOmega * t) * oscillatorOmega) t := harg.cos
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (oscillatorOmega * s))
      (Real.cos (oscillatorOmega * t) * oscillatorOmega) t := harg.sin
  fin_cases i
  · refine (hexp.mul hcos).congr_deriv ?_
    simp [oscillatorA1, oscillatorPreBranch, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · refine (hexp.neg.mul hsin).congr_deriv ?_
    simp [oscillatorA1, oscillatorPreBranch, mulVec, dotProduct, Fin.sum_univ_two]
    ring

private lemma hasDerivAt_oscillatorPostBranch (t : ℝ) :
    HasDerivAt oscillatorPostBranch (oscillatorA2 *ᵥ oscillatorPostBranch t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 1)) (Real.exp (t - 1)) t := by
    simpa using hsub.exp
  have harg : HasDerivAt (fun s : ℝ ↦ oscillatorOmega * (s - 1)) oscillatorOmega t := by
    simpa using hsub.const_mul oscillatorOmega
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (oscillatorOmega * (s - 1)))
      (-Real.sin (oscillatorOmega * (t - 1)) * oscillatorOmega) t := harg.cos
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (oscillatorOmega * (s - 1)))
      (Real.cos (oscillatorOmega * (t - 1)) * oscillatorOmega) t := harg.sin
  fin_cases i
  · refine (hexp.mul hcos).congr_deriv ?_
    simp [oscillatorA2, oscillatorPostBranch, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · refine (hexp.mul hsin).congr_deriv ?_
    simp [oscillatorA2, oscillatorPostBranch, mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- On `(-∞, 1)`, `oscillatorExactSol` solves the inner-region ODE `\dot{x} = A₁ x`. -/
theorem hasDerivAt_oscillatorExactSol_of_lt_one {t : ℝ} (ht : t < 1) :
    HasDerivAt oscillatorExactSol (oscillatorA1 *ᵥ oscillatorExactSol t) t := by
  rw [oscillatorExactSol_of_le_one ht.le]
  refine (hasDerivAt_oscillatorPreBranch t).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact oscillatorExactSol_of_le_one (le_of_lt hs)

/-- On `(1, ∞)`, `oscillatorExactSol` solves the outer-region ODE `\dot{x} = A₂ x`. -/
theorem hasDerivAt_oscillatorExactSol_of_gt_one {t : ℝ} (ht : 1 < t) :
    HasDerivAt oscillatorExactSol (oscillatorA2 *ᵥ oscillatorExactSol t) t := by
  rw [oscillatorExactSol_of_gt_one ht]
  refine (hasDerivAt_oscillatorPostBranch t).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact oscillatorExactSol_of_gt_one hs

/-- Transversal crossing condition at `t_s = 1`: `(d/dt)(c(x(t)))|_{t=1} = 2 > 0`
(`\label{eq:ode_oscilator}`, Eq. 23). -/
theorem hasDerivAt_oscillatorSwitch_exactSol_one :
    HasDerivAt (fun t ↦ oscillatorSwitch (oscillatorExactSol t)) 2 1 := by
  rw [show (fun t ↦ oscillatorSwitch (oscillatorExactSol t)) = fun t ↦ Real.exp (t - 1) ^ 2 - 1 from
    funext oscillatorSwitch_exactSol_eq]
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t - 1)) 1 1 := by
    simpa using hsub.exp
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.exp (t - 1) ^ 2) 2 1 := by
    rw [show (fun t : ℝ ↦ Real.exp (t - 1) ^ 2) =
        (fun t : ℝ ↦ Real.exp (t - 1)) * (fun t : ℝ ↦ Real.exp (t - 1)) from
      funext fun _ ↦ sq _]
    exact (hexp.mul hexp).congr_deriv (by norm_num)
  simpa using hsq.sub_const (1 : ℝ)

/-- Right-hand side vector-field jump `A₂ x(1) - A₁ x(1) = (0, 4π)` at the switching point
`x(1) = (1, 0)` (`\label{eq:ode_oscilator}`, Eq. 23), explaining the `O(h)` local switch-miss
defect of standard fixed-step Runge–Kutta methods when a step straddles `t_s = 1`. -/
theorem oscillator_vectorField_jump_at_one :
    oscillatorA2 *ᵥ oscillatorExactSol 1 - oscillatorA1 *ᵥ oscillatorExactSol 1 =
      ![0, 4 * Real.pi] := by
  rw [oscillatorExactSol_one]
  ext i
  fin_cases i <;> simp [oscillatorA1, oscillatorA2, oscillatorOmega]
  ring

/-- Because `π` is irrational, no uniform time grid `t_k = k · (T / N)` on `[0, π / 2]` can ever
land exactly on the switching instant `t_s = 1` (`cdc2023_fesd_step.tex`, Section IV.A). -/
theorem not_exists_uniform_grid_hit_one :
    ¬ ∃ (N k : ℕ), 0 < N ∧ (k : ℝ) * ((Real.pi / 2) / (N : ℝ)) = 1 := by
  rintro ⟨N, k, hN, hgrid⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hk_ne : (k : ℝ) ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at hgrid
    exact zero_ne_one hgrid
  have hmul : (k : ℝ) * Real.pi = 2 * (N : ℝ) := by
    field_simp [hN_ne] at hgrid
    linarith
  have hpi_rat : Real.pi = (((2 * N : ℕ) : ℚ) / (k : ℚ) : ℚ) := by
    push_cast
    rw [eq_div_iff hk_ne, mul_comm]
    exact hmul
  exact irrational_pi.ne_rat (((2 * N : ℕ) : ℚ) / (k : ℚ)) hpi_rat

private lemma oscillatorA1_00 : oscillatorA1 0 0 = 1 := rfl
private lemma oscillatorA1_01 : oscillatorA1 0 1 = oscillatorOmega := rfl
private lemma oscillatorA1_10 : oscillatorA1 1 0 = -oscillatorOmega := rfl
private lemma oscillatorA1_11 : oscillatorA1 1 1 = 1 := rfl

private lemma oscillatorA2_00 : oscillatorA2 0 0 = 1 := rfl
private lemma oscillatorA2_01 : oscillatorA2 0 1 = -oscillatorOmega := rfl
private lemma oscillatorA2_10 : oscillatorA2 1 0 = oscillatorOmega := rfl
private lemma oscillatorA2_11 : oscillatorA2 1 1 = 1 := rfl

private lemma oscillatorA1_row_abs_sum :
    ∀ i : Fin 2, |oscillatorA1 i 0| + |oscillatorA1 i 1| = 1 + oscillatorOmega
  | 0 => by
    have hpi : 0 < oscillatorOmega := by dsimp [oscillatorOmega]; linarith [Real.pi_pos]
    rw [oscillatorA1_00, oscillatorA1_01, abs_of_pos zero_lt_one, abs_of_pos hpi]
  | 1 => by
    have hpi : 0 < oscillatorOmega := by dsimp [oscillatorOmega]; linarith [Real.pi_pos]
    rw [oscillatorA1_10, oscillatorA1_11, abs_neg, abs_of_pos hpi, abs_of_pos zero_lt_one]
    ring

private lemma oscillatorA2_row_abs_sum :
    ∀ i : Fin 2, |oscillatorA2 i 0| + |oscillatorA2 i 1| = 1 + oscillatorOmega
  | 0 => by
    have hpi : 0 < oscillatorOmega := by dsimp [oscillatorOmega]; linarith [Real.pi_pos]
    rw [oscillatorA2_00, oscillatorA2_01, abs_of_pos zero_lt_one, abs_neg, abs_of_pos hpi]
  | 1 => by
    have hpi : 0 < oscillatorOmega := by dsimp [oscillatorOmega]; linarith [Real.pi_pos]
    rw [oscillatorA2_10, oscillatorA2_11, abs_of_pos hpi, abs_of_pos zero_lt_one]
    ring

private lemma norm_oscillatorMulVec_sub_le (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA_row : ∀ i : Fin 2, |A i 0| + |A i 1| = 1 + oscillatorOmega) (u v : Fin 2 → ℝ) :
    ‖A *ᵥ u - A *ᵥ v‖ ≤ (1 + oscillatorOmega) * ‖u - v‖ := by
  have hL_nonneg : 0 ≤ 1 + oscillatorOmega := by
    dsimp [oscillatorOmega]
    linarith [Real.pi_pos]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nonneg (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, mulVec, mulVec, dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hu0 : |u 0 - v 0| ≤ ‖u - v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 0
  have hu1 : |u 1 - v 1| ≤ ‖u - v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 1
  have htri :
      |(A i 0 * u 0 + A i 1 * u 1) - (A i 0 * v 0 + A i 1 * v 1)| ≤
        |A i 0| * |u 0 - v 0| + |A i 1| * |u 1 - v 1| := by
    calc
      |(A i 0 * u 0 + A i 1 * u 1) - (A i 0 * v 0 + A i 1 * v 1)| =
          |A i 0 * (u 0 - v 0) + A i 1 * (u 1 - v 1)| := by ring_nf
      _ ≤ |A i 0 * (u 0 - v 0)| + |A i 1 * (u 1 - v 1)| := abs_add_le _ _
      _ = |A i 0| * |u 0 - v 0| + |A i 1| * |u 1 - v 1| := by rw [abs_mul, abs_mul]
  calc
    |(A i 0 * u 0 + A i 1 * u 1) - (A i 0 * v 0 + A i 1 * v 1)| ≤
        |A i 0| * |u 0 - v 0| + |A i 1| * |u 1 - v 1| := htri
    _ ≤ |A i 0| * ‖u - v‖ + |A i 1| * ‖u - v‖ := by gcongr
    _ = (|A i 0| + |A i 1|) * ‖u - v‖ := by ring
    _ = (1 + oscillatorOmega) * ‖u - v‖ := by rw [hA_row i]

private lemma branch_radauIIA2_local_order_four
    (y : ℝ → Fin 2 → ℝ) (hy_smooth : ContDiff ℝ ⊤ y)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA_row : ∀ i : Fin 2, |A i 0| + |A i 1| = 1 + oscillatorOmega)
    (hy_ode : ∀ t : ℝ, HasDerivAt y (A *ᵥ y t) t) (t₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ} {Y : Fin 2 → Fin 2 → ℝ},
      0 < h → h ≤ 1 → h * (1 + oscillatorOmega) ≤ 1 / 2 →
      ButcherTableau.radauIIA2.IsStageSolution (fun x ↦ A *ᵥ x) h (y t₀) Y →
      ‖ButcherTableau.radauIIA2.stageOut (fun x ↦ A *ᵥ x) h (y t₀) Y - y (t₀ + h)‖ ≤
        C * h ^ 4 := by
  obtain ⟨B_stage, hB_stage⟩ := (isCompact_Icc (a := t₀) (b := t₀ + 1)).exists_bound_of_continuousOn
    (hy_smooth.continuous_iteratedDeriv 3 le_top).continuousOn
  obtain ⟨B_quad, hB_quad⟩ := (isCompact_Icc (a := t₀) (b := t₀ + 1)).exists_bound_of_continuousOn
    (hy_smooth.continuous_iteratedDeriv 4 le_top).continuousOn
  let B3 := max B_stage 0
  let B4 := max B_quad 0
  let L := 1 + oscillatorOmega
  have hL_nonneg : 0 ≤ L := by dsimp [L, oscillatorOmega]; linarith [Real.pi_pos]
  refine ⟨B4 / 3 + L * (1 - (1 / 2 : ℝ))⁻¹ * (B3 / 2), ?_, ?_⟩
  · have hB3 : 0 ≤ B3 := le_max_right _ _
    have hB4 : 0 ≤ B4 := le_max_right _ _
    positivity
  · intro h Y hh hh1 hstep hY
    have hsub : Set.Icc t₀ (t₀ + h) ⊆ Set.Icc t₀ (t₀ + 1) :=
      Set.Icc_subset_Icc_right (by linarith)
    have h3 : ∀ s ∈ Set.Icc t₀ (t₀ + h),
        ‖iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h)) s‖ ≤ B3 := by
      intro s hs
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hy_smooth.contDiffAt.of_le le_top) hs]
      exact (hB_stage s (hsub hs)).trans (le_max_left _ _)
    have h4 : ∀ s ∈ Set.Icc t₀ (t₀ + h),
        ‖iteratedDerivWithin 4 y (Set.Icc t₀ (t₀ + h)) s‖ ≤ B4 := by
      intro s hs
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hy_smooth.contDiffAt.of_le le_top) hs]
      exact (hB_quad s (hsub hs)).trans (le_max_left _ _)
    have hsup := ButcherTableau.norm_radauIIA2_stageOut_sub_exact_le
      (f := fun _ x ↦ A *ᵥ x) (y := y) (t₀ := t₀) (h := h)
      (B_stage := B3) (B_quad := B4) (L := L) (θ := 1 / 2)
      hh hh1
      (hy_smooth.contDiffOn.of_le le_top)
      (hy_smooth.contDiffOn.of_le le_top)
      (fun t _ ↦ hy_ode t) h3 h4
      (fun _ u v ↦ norm_oscillatorMulVec_sub_le A hA_row u v)
      hL_nonneg (by norm_num) hstep hY
    simpa [ButcherTableau.stageOutNonauto_const] using hsup

private lemma oscillatorExactSol_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    oscillatorExactSol t = oscillatorPostBranch t := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rw [oscillatorExactSol_one, oscillatorPostBranch_one]
  · exact oscillatorExactSol_of_gt_one hgt

/-- **Fourth-order local truncation error (`O(h⁴)`, global order `2 n_s - 1 = 3`) of 2-stage
Radau IIA on switch-aligned subintervals** (`\label{eq:ode_oscilator}`, Section IV.A): on any
switch-free subinterval `[t₀, t₀ + h]` (`0 < h ≤ 1`) lying entirely in `(-∞, 1]` (`t₀ + h ≤ 1`,
active matrix `A₁`) or in `[1, ∞)` (`1 ≤ t₀`, active matrix `A₂`), any `ButcherTableau.radauIIA2`
stage solution achieves single-step error `≤ C * h ^ 4`. -/
theorem oscillator_radauIIA2_local_order_four (t₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ} {Y : Fin 2 → Fin 2 → ℝ},
      0 < h → h ≤ 1 → (t₀ + h ≤ 1 ∨ 1 ≤ t₀) → h * (1 + oscillatorOmega) ≤ 1 / 2 →
      ButcherTableau.radauIIA2.IsStageSolution
        (fun x ↦ (if t₀ + h ≤ 1 then oscillatorA1 else oscillatorA2) *ᵥ x)
        h (oscillatorExactSol t₀) Y →
      ‖ButcherTableau.radauIIA2.stageOut
        (fun x ↦ (if t₀ + h ≤ 1 then oscillatorA1 else oscillatorA2) *ᵥ x)
        h (oscillatorExactSol t₀) Y - oscillatorExactSol (t₀ + h)‖ ≤ C * h ^ 4 := by
  obtain ⟨C₁, hC₁, hpre⟩ := branch_radauIIA2_local_order_four oscillatorPreBranch
    contDiff_oscillatorPreBranch oscillatorA1 oscillatorA1_row_abs_sum
    hasDerivAt_oscillatorPreBranch t₀
  obtain ⟨C₂, hC₂, hpost⟩ := branch_radauIIA2_local_order_four oscillatorPostBranch
    contDiff_oscillatorPostBranch oscillatorA2 oscillatorA2_row_abs_sum
    hasDerivAt_oscillatorPostBranch t₀
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  intro h Y hh hh1 hside hstep hY
  rcases hside with hleft | hright
  · have hA : (if t₀ + h ≤ 1 then oscillatorA1 else oscillatorA2) = oscillatorA1 :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hleft hnot
    have ht₀_eq : oscillatorExactSol t₀ = oscillatorPreBranch t₀ :=
      oscillatorExactSol_of_le_one (by linarith)
    rw [hA, ht₀_eq] at hY ⊢
    rw [oscillatorExactSol_of_le_one hleft]
    exact (hpre hh hh1 hstep hY).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg hh.le 4))
  · by_cases hleft : t₀ + h ≤ 1
    · exact absurd hleft (not_le.mpr (by linarith))
    · have hA : (if t₀ + h ≤ 1 then oscillatorA1 else oscillatorA2) = oscillatorA2 :=
        ite_eq_right_iff.mpr fun hle ↦ absurd hle hleft
      have ht₀_eq : oscillatorExactSol t₀ = oscillatorPostBranch t₀ :=
        oscillatorExactSol_of_one_le hright
      rw [hA, ht₀_eq] at hY ⊢
      rw [oscillatorExactSol_of_one_le (by linarith)]
      exact (hpost hh hh1 hstep hY).trans
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hh.le 4))

end SwitchedOscillator

/-! ### Section IV.B: Planar Hopper with State Jumps & Friction (`\label{eq:robot_no_slip}`) -/

section PlanarHopper

/-- Diagonal entries of the planar hopper inertia matrix
`M = diag(m_b + m_l, m_b + m_l, I_b + I_l, m_l) = diag(1.25, 1.25, 0.275, 0.25)`
(`cdc2023_fesd_step.tex`, Section IV.B). -/
def hopperMassDiag : Fin 4 → ℝ :=
  ![1.25, 1.25, 0.275, 0.25]

/-- Constant diagonal inertia matrix `M` of the planar hopper (`cdc2023_fesd_step.tex`,
Section IV.B). -/
noncomputable def hopperMassMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal hopperMassDiag

/-- Every diagonal inertia entry of `hopperMassDiag` is strictly positive. -/
theorem hopperMassDiag_pos (i : Fin 4) : 0 < hopperMassDiag i := by
  fin_cases i <;> norm_num [hopperMassDiag]

/-- The planar hopper inertia matrix `M` is invertible (`IsUnit M.det`). -/
theorem isUnit_hopperMassMatrix_det : IsUnit hopperMassMatrix.det := by
  rw [hopperMassMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
  refine IsUnit.mk0 _ ?_
  norm_num [hopperMassDiag]

/-- Ground-contact gap function `f_c(q) = q₂ - l cos(ψ)` for configuration `q = (q₁, q₂, ψ, l)`
(`cdc2023_fesd_step.tex`, Section IV.B). -/
noncomputable def hopperGap (q : Fin 4 → ℝ) : ℝ :=
  q 1 - q 3 * Real.cos (q 2)

/-- Contact normal Jacobian `J_n(q) = (0, 1, l sin(ψ), -cos(ψ))` (`cdc2023_fesd_step.tex`,
Section IV.B). -/
noncomputable def hopperNormal (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 1, q 3 * Real.sin (q 2), -Real.cos (q 2)]

/-- Contact tangent Jacobian `J_t(q) = (0, 1, l cos(ψ), sin(ψ))` (`cdc2023_fesd_step.tex`,
Section IV.B). -/
noncomputable def hopperTangent (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 1, q 3 * Real.cos (q 2), Real.sin (q 2)]

/-- Generalized position projection `q = (x₀, x₁, x₂, x₃)` from `x = (q, v, t) ∈ ℝ⁹`. -/
def hopperPos (x : Fin 9 → ℝ) : Fin 4 → ℝ :=
  ![x 0, x 1, x 2, x 3]

/-- Generalized velocity projection `v = (x₄, x₅, x₆, x₇)` from `x = (q, v, t) ∈ ℝ⁹`. -/
def hopperVel (x : Fin 9 → ℝ) : Fin 4 → ℝ :=
  ![x 4, x 5, x 6, x 7]

/-- Time-freezing physical clock coordinate `t = x₈` from `x = (q, v, t) ∈ ℝ⁹`. -/
def hopperClock (x : Fin 9 → ℝ) : ℝ :=
  x 8

/-- Three-component switching function `c(x) = (f_c(q), J_n(q)ᵀ v, J_t(q)ᵀ v)` of the
time-freezing planar hopper (`cdc2023_fesd_step.tex`, Section IV.B). -/
noncomputable def hopperSwitch (x : Fin 9 → ℝ) : Fin 3 → ℝ :=
  ![hopperGap (hopperPos x),
    hopperNormal (hopperPos x) ⬝ᵥ hopperVel x,
    hopperTangent (hopperPos x) ⬝ᵥ hopperVel x]

/-- Four-row sign matrix `S = [[1, 0, 0], [-1, 1, 0], [-1, -1, 1], [-1, -1, -1]]` encoding the
time-freezing regions `R₁ = R_{1,a} ∪ R_{1,b}` (rows `0, 1`), `R₂` (row `2`), and `R₃` (row `3`)
(`cdc2023_fesd_step.tex`, Section IV.B). -/
def hopperSignMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![-1, -1, 1], ![-1, -1, -1]]

/-- `hopperSignMatrix` defines a complete binary sign-tree partition on `ℝ³`. -/
theorem isCompleteSignPartition_hopperSignMatrix :
    IsCompleteSignPartition hopperSignMatrix := by
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun σ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hopperSignMatrix]
  · fin_cases i <;> exact ⟨0, by simp [hopperSignMatrix]⟩
  · cases h0 : σ 0
    · cases h1 : σ 1
      · cases h2 : σ 2
        · refine ⟨3, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases j <;> simp [hopperSignMatrix, signBool_false, h0, h1, h2]
          · fin_cases i <;> dsimp only at hi ⊢
            · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
              norm_num [hopperSignMatrix, signBool_false, h0] at h
            · have h := hi 1 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
              norm_num [hopperSignMatrix, signBool_false, h1] at h
            · have h := hi 2 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
              norm_num [hopperSignMatrix, signBool_false, h2] at h
            · rfl
        · refine ⟨2, fun j _ ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases j <;> simp [hopperSignMatrix, signBool_false, signBool_true, h0, h1, h2]
          · fin_cases i <;> dsimp only at hi ⊢
            · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
              norm_num [hopperSignMatrix, signBool_false, h0] at h
            · have h := hi 1 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
              norm_num [hopperSignMatrix, signBool_false, h1] at h
            · rfl
            · have h := hi 2 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
              norm_num [hopperSignMatrix, signBool_true, h2] at h
      · refine ⟨1, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases j
          · simp [hopperSignMatrix, signBool_false, h0]
          · simp [hopperSignMatrix, signBool_true, h1]
          · simp [mem_activeSwitchIndices_iff, hopperSignMatrix] at hj
        · fin_cases i <;> dsimp only at hi ⊢
          · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
            norm_num [hopperSignMatrix, signBool_false, h0] at h
          · rfl
          · have h := hi 1 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
            norm_num [hopperSignMatrix, signBool_true, h1] at h
          · have h := hi 1 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
            norm_num [hopperSignMatrix, signBool_true, h1] at h
    · refine ⟨0, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j
        · simp [hopperSignMatrix, signBool_true, h0]
        · simp [mem_activeSwitchIndices_iff, hopperSignMatrix] at hj
        · simp [mem_activeSwitchIndices_iff, hopperSignMatrix] at hj
      · fin_cases i <;> dsimp only at hi ⊢
        · rfl
        · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
          norm_num [hopperSignMatrix, signBool_true, h0] at h
        · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
          norm_num [hopperSignMatrix, signBool_true, h0] at h
        · have h := hi 0 (by simp [mem_activeSwitchIndices_iff, hopperSignMatrix])
          norm_num [hopperSignMatrix, signBool_true, h0] at h

/-- Free-flight region `R₁ = {x | f_c(q) > 0} ∪ {x | f_c(q) < 0, J_n(q)ᵀ v > 0}` equals the
union of the first two sign-tree regions of `hopperSignMatrix` (`cdc2023_fesd_step.tex`,
Section IV.B). -/
theorem hopperR1_eq_union :
    pssRegion hopperSignMatrix hopperSwitch 0 ∪ pssRegion hopperSignMatrix hopperSwitch 1 =
      {x | 0 < hopperGap (hopperPos x)} ∪
        {x | hopperGap (hopperPos x) < 0 ∧ 0 < hopperNormal (hopperPos x) ⬝ᵥ hopperVel x} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_pssRegion_iff, mem_activeSwitchIndices_iff,
    hopperSignMatrix, hopperSwitch, Fin.forall_fin_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]
  norm_num

/-- Positive-slip impact region `R₂ = {x | f_c(q) < 0, J_n(q)ᵀ v < 0, J_t(q)ᵀ v > 0}` equals
row `2` of `hopperSignMatrix` (`cdc2023_fesd_step.tex`, Section IV.B). -/
theorem hopperR2_eq :
    pssRegion hopperSignMatrix hopperSwitch 2 =
      {x | hopperGap (hopperPos x) < 0 ∧
        hopperNormal (hopperPos x) ⬝ᵥ hopperVel x < 0 ∧
        0 < hopperTangent (hopperPos x) ⬝ᵥ hopperVel x} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_pssRegion_iff, mem_activeSwitchIndices_iff, hopperSignMatrix,
    hopperSwitch, Fin.forall_fin_succ, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, ne_eq]
  norm_num

/-- Negative-slip impact region `R₃ = {x | f_c(q) < 0, J_n(q)ᵀ v < 0, J_t(q)ᵀ v < 0}` equals
row `3` of `hopperSignMatrix` (`cdc2023_fesd_step.tex`, Section IV.B). -/
theorem hopperR3_eq :
    pssRegion hopperSignMatrix hopperSwitch 3 =
      {x | hopperGap (hopperPos x) < 0 ∧
        hopperNormal (hopperPos x) ⬝ᵥ hopperVel x < 0 ∧
        hopperTangent (hopperPos x) ⬝ᵥ hopperVel x < 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_pssRegion_iff, mem_activeSwitchIndices_iff, hopperSignMatrix,
    hopperSwitch, Fin.forall_fin_succ, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, ne_eq]
  norm_num

private lemma hopperSignMatrix_00 : hopperSignMatrix 0 0 = 1 := rfl
private lemma hopperSignMatrix_10 : hopperSignMatrix 1 0 = -1 := rfl
private lemma hopperSignMatrix_11 : hopperSignMatrix 1 1 = 1 := rfl
private lemma hopperSignMatrix_20 : hopperSignMatrix 2 0 = -1 := rfl
private lemma hopperSignMatrix_21 : hopperSignMatrix 2 1 = -1 := rfl
private lemma hopperSignMatrix_22 : hopperSignMatrix 2 2 = 1 := rfl
private lemma hopperSignMatrix_30 : hopperSignMatrix 3 0 = -1 := rfl
private lemma hopperSignMatrix_31 : hopperSignMatrix 3 1 = -1 := rfl
private lemma hopperSignMatrix_32 : hopperSignMatrix 3 2 = -1 := rfl

@[simp]
private lemma stepMultiplier_hopper_zero (α : Fin 3 → ℝ) :
    stepMultiplier hopperSignMatrix α 0 = α 0 := by
  have hact : activeSwitchIndices hopperSignMatrix 0 = {0} := by
    ext j; fin_cases j <;> simp [mem_activeSwitchIndices_iff, hopperSignMatrix]
  rw [stepMultiplier_def, hact, Finset.prod_singleton, hopperSignMatrix_00]
  ring

@[simp]
private lemma stepMultiplier_hopper_one (α : Fin 3 → ℝ) :
    stepMultiplier hopperSignMatrix α 1 = (1 - α 0) * α 1 := by
  have hact : activeSwitchIndices hopperSignMatrix 1 = {0, 1} := by
    ext j; fin_cases j <;> simp [mem_activeSwitchIndices_iff, hopperSignMatrix]
  rw [stepMultiplier_def, hact, Finset.prod_pair (by decide), hopperSignMatrix_10,
    hopperSignMatrix_11]
  ring

@[simp]
private lemma stepMultiplier_hopper_two (α : Fin 3 → ℝ) :
    stepMultiplier hopperSignMatrix α 2 = (1 - α 0) * (1 - α 1) * α 2 := by
  have hact : activeSwitchIndices hopperSignMatrix 2 = Finset.univ := by
    ext j; fin_cases j <;> simp [mem_activeSwitchIndices_iff, hopperSignMatrix]
  rw [stepMultiplier_def, hact, Fin.prod_univ_three, hopperSignMatrix_20,
    hopperSignMatrix_21, hopperSignMatrix_22]
  ring

@[simp]
private lemma stepMultiplier_hopper_three (α : Fin 3 → ℝ) :
    stepMultiplier hopperSignMatrix α 3 = (1 - α 0) * (1 - α 1) * (1 - α 2) := by
  have hact : activeSwitchIndices hopperSignMatrix 3 = Finset.univ := by
    ext j; fin_cases j <;> simp [mem_activeSwitchIndices_iff, hopperSignMatrix]
  rw [stepMultiplier_def, hact, Fin.prod_univ_three, hopperSignMatrix_30,
    hopperSignMatrix_31, hopperSignMatrix_32]
  ring

/-- Normal contact force multiplier identity (`cdc2023_fesd_step.tex`, line 855): the total
contact-mode multiplier `\theta_2 + \theta_3` across the two impact branches `R₂` and `R₃`
equals `(1 - \alpha_0)(1 - \alpha_1)`. -/
theorem hopper_normal_force_multiplier (α : Fin 3 → ℝ) :
    stepMultiplier hopperSignMatrix α 2 + stepMultiplier hopperSignMatrix α 3 =
      (1 - α 0) * (1 - α 1) := by
  rw [stepMultiplier_hopper_two, stepMultiplier_hopper_three]
  ring

/-- Assemble a 9-dimensional planar hopper state derivative `(dq, dv, dt)` from generalized
velocity `dq : Fin 4 → ℝ`, acceleration `dv : Fin 4 → ℝ`, and clock rate `dt : ℝ`. -/
def hopperAssemble (dq dv : Fin 4 → ℝ) (dt : ℝ) : Fin 9 → ℝ :=
  ![dq 0, dq 1, dq 2, dq 3, dv 0, dv 1, dv 2, dv 3, dt]

/-- Generalized free-flight force vector `f_v(q, u)` with `m_b + m_l = 1.25` and `g = 9.81`
(`cdc2023_fesd_step.tex`, line 832). -/
noncomputable def hopperForce (q : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![-Real.sin (q 2) * u 1,
    (1.25 : ℝ) * 9.81 + Real.cos (q 2) * u 1,
    u 0,
    u 1]

/-- Piecewise-smooth dynamics `f₁, f₂, f₃` of the time-freezing planar hopper
(`cdc2023_fesd_step.tex`, lines 828–833): rows `0, 1` share the free-flight vector field
`f₁(x, u) = (v, M⁻¹ f_v(q, u), 1)` on `R₁`, row `2` is the positive-slip impact field
`f₂(x) = (0, M⁻¹ (J_n(q) - μ J_t(q)) a_n, 0)` on `R₂` (`μ = 0.45`, `a_n = 100`), and row `3` is
the negative-slip impact field `f₃(x) = (0, M⁻¹ (J_n(q) + μ J_t(q)) a_n, 0)` on `R₃`. -/
noncomputable def hopperDynamics :
    Fin 4 → (Fin 9 → ℝ) → (Fin 2 → ℝ) → (Fin 9 → ℝ)
  | 0, x, u =>
      hopperAssemble (hopperVel x) (hopperMassMatrix⁻¹ *ᵥ hopperForce (hopperPos x) u) 1
  | 1, x, u =>
      hopperAssemble (hopperVel x) (hopperMassMatrix⁻¹ *ᵥ hopperForce (hopperPos x) u) 1
  | 2, x, _ =>
      hopperAssemble 0
        (hopperMassMatrix⁻¹ *ᵥ
          ((100 : ℝ) • (hopperNormal (hopperPos x) - (0.45 : ℝ) • hopperTangent (hopperPos x)))) 0
  | 3, x, _ =>
      hopperAssemble 0
        (hopperMassMatrix⁻¹ *ᵥ
          ((100 : ℝ) • (hopperNormal (hopperPos x) + (0.45 : ℝ) • hopperTangent (hopperPos x)))) 0

/-- The physical clock advances at unit rate `dt/dτ = 1` in both leaves of region `R₁`. -/
theorem hopperDynamics_clock_R1 (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) :
    hopperDynamics 0 x u 8 = 1 ∧ hopperDynamics 1 x u 8 = 1 :=
  ⟨by simp [hopperDynamics, hopperAssemble], by simp [hopperDynamics, hopperAssemble]⟩

/-- The physical clock is frozen (`dt/dτ = 0`) in the impact regions `R₂` and `R₃`. -/
theorem hopperDynamics_clock_R23 (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) :
    hopperDynamics 2 x u 8 = 0 ∧ hopperDynamics 3 x u 8 = 0 :=
  ⟨by simp [hopperDynamics, hopperAssemble], by simp [hopperDynamics, hopperAssemble]⟩

/-- Along any convexified step-function velocity `\sum_{i=0}^3 \theta_i f_i(x, u)`, the clock
rate equals `1 - (1 - \alpha_0)(1 - \alpha_1)`, vanishing precisely during contact
(`\theta_2 + \theta_3 = 1`). -/
theorem hopper_convex_clock_rate (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) (α : Fin 3 → ℝ) :
    (∑ i : Fin 4, stepMultiplier hopperSignMatrix α i • hopperDynamics i x u) 8 =
      1 - (1 - α 0) * (1 - α 1) := by
  rw [Fin.sum_univ_four]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stepMultiplier_hopper_zero,
    stepMultiplier_hopper_one, stepMultiplier_hopper_two, stepMultiplier_hopper_three,
    (hopperDynamics_clock_R1 x u).1, (hopperDynamics_clock_R1 x u).2,
    (hopperDynamics_clock_R23 x u).1, (hopperDynamics_clock_R23 x u).2]
  ring

/-- No-slip complementarity path constraint (`\label{eq:robot_no_slip}`, Eq. 24):
`(J_t(q)ᵀ v) (1 - \alpha_0)(1 - \alpha_1) = 0`. -/
def HopperNoSlipConstraint (x : Fin 9 → ℝ) (α : Fin 3 → ℝ) : Prop :=
  (hopperTangent (hopperPos x) ⬝ᵥ hopperVel x) * (1 - α 0) * (1 - α 1) = 0

/-- Definitional expansion of `HopperNoSlipConstraint`. -/
lemma hopperNoSlipConstraint_def (x : Fin 9 → ℝ) (α : Fin 3 → ℝ) :
    HopperNoSlipConstraint x α ↔
      (hopperTangent (hopperPos x) ⬝ᵥ hopperVel x) * (1 - α 0) * (1 - α 1) = 0 :=
  Iff.rfl

/-- Whenever the normal contact force multiplier `(1 - \alpha_0)(1 - \alpha_1)` is strictly
positive, the no-slip constraint `\label{eq:robot_no_slip}` forces the tangential contact
velocity `J_t(q)ᵀ v` to vanish. -/
theorem hopperNoSlip_imp_tangential_zero {x : Fin 9 → ℝ} {α : Fin 3 → ℝ}
    (hns : HopperNoSlipConstraint x α) (hpos : 0 < (1 - α 0) * (1 - α 1)) :
    hopperTangent (hopperPos x) ⬝ᵥ hopperVel x = 0 := by
  rw [hopperNoSlipConstraint_def, mul_assoc] at hns
  exact (mul_eq_zero.mp hns).resolve_right hpos.ne'

/-- In any ground-contact state where `f_c(q) < 0` and `J_n(q)ᵀ v < 0` (`c₀(x) < 0` and
`c₁(x) < 0`), any step selector `α ∈ vecStepFun (hopperSwitch x)` satisfying
`HopperNoSlipConstraint x α` forces zero tangential contact velocity `J_t(q)ᵀ v = 0`. -/
theorem hopperNoSlip_imp_tangential_zero_of_contact {x : Fin 9 → ℝ} {α : Fin 3 → ℝ}
    (hns : HopperNoSlipConstraint x α) (hα : α ∈ vecStepFun (hopperSwitch x))
    (hc0 : hopperSwitch x 0 < 0) (hc1 : hopperSwitch x 1 < 0) :
    hopperTangent (hopperPos x) ⬝ᵥ hopperVel x = 0 := by
  have hα0 : α 0 = 0 := (mem_stepFun_of_neg hc0).mp (hα 0)
  have hα1 : α 1 = 0 := (mem_stepFun_of_neg hc1).mp (hα 1)
  refine hopperNoSlip_imp_tangential_zero hns ?_
  rw [hα0, hα1]
  norm_num

end PlanarHopper

end Papers.arxiv_2303_18066
