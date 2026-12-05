module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janine Matschek, Johanna Bethge, Rolf
   Findeisen, "Safe Machine-Learning-supported Model Predictive Force and Motion Control in
   Robotics", arXiv:2303.04569 (v1), https://arxiv.org/abs/2303.04569. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04569.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.ProjIcc
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Robotic Calligraphic Force and Motion Control Application, Parameters, and Joint Witness

Robotic contact force models, Lagrangian manipulator and virtual double-integrator dynamics,
controller quadratic weights and box constraints, Pontryagin force-interval tightening, and a
non-degenerate 3-DOF (`nx = 6`, `nu = 3`, `ny = 3`, `nz = 2`, `nD = 2`) Gaussian-process-supported
path-following model predictive control witness (`arXiv:2303.04569v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_04569.robotJointPos`, `Papers.arxiv_2303_04569.robotJointVel`,
  `Papers.arxiv_2303_04569.penetrationDepth`, `Papers.arxiv_2303_04569.whiteboardContactPos`,
  `Papers.arxiv_2303_04569.xAxisPenetrationDepth`.
- `Papers.arxiv_2303_04569.hookeContactForce`, `Papers.arxiv_2303_04569.hookeForceOutput`,
  `Papers.arxiv_2303_04569.hertzContactForce`, `Papers.arxiv_2303_04569.hertzForceOutput`,
  `Papers.arxiv_2303_04569.contDiff_hertzContactForce_of_gt_one`,
  `Papers.arxiv_2303_04569.hybridHookeGPForce`,
  `Papers.arxiv_2303_04569.robotMotionForceOutput`,
  `Papers.arxiv_2303_04569.robotMotionForceOutput_hybrid_eq_hybridOutput`.
- `Papers.arxiv_2303_04569.robotNonlinearTorque`,
  `Papers.arxiv_2303_04569.robotLagrangianDynamics`,
  `Papers.arxiv_2303_04569.robotCompensatedDynamics`,
  `Papers.arxiv_2303_04569.isRegularStateDynamics_robotCompensatedDynamics_const`,
  `Papers.arxiv_2303_04569.virtualDoubleIntegrator`,
  `Papers.arxiv_2303_04569.virtualPathOutput`,
  `Papers.arxiv_2303_04569.ae_nonneg_deriv_virtualPathOutput`.
- `Papers.arxiv_2303_04569.exampleHorizon`, `Papers.arxiv_2303_04569.exampleSamplingTime`,
  `Papers.arxiv_2303_04569.exampleNoiseStd`,
  `Papers.arxiv_2303_04569.exampleQuadraticStageCost`,
  `Papers.arxiv_2303_04569.exampleQuadraticTerminalCost`,
  `Papers.arxiv_2303_04569.exampleQuadraticStageCost_coercive`,
  `Papers.arxiv_2303_04569.exampleStateBox`, `Papers.arxiv_2303_04569.exampleVirtualBox`,
  `Papers.arxiv_2303_04569.exampleInputBox`, `Papers.arxiv_2303_04569.exampleVirtualInputBox`,
  `Papers.arxiv_2303_04569.exampleForceInterval`,
  `Papers.arxiv_2303_04569.exampleForceInterval_pontryaginDiff`,
  `Papers.arxiv_2303_04569.exists_joint_robot_gpmpc_witness`.

## Source correspondence

Compiled source in `arXiv:2303.04569v1`:
- `Section_Example.tex:22-90` and
  `penetration_depth.tex:1-37`: `robotJointPos`, `robotJointVel`, `penetrationDepth`,
  `whiteboardContactPos`, `xAxisPenetrationDepth`, `hookeContactForce`, `hookeForceOutput`,
  `hertzContactForce`, `hertzForceOutput`, `hybridHookeGPForce`, `robotMotionForceOutput`,
  `robotMotionForceOutput_hybrid_eq_hybridOutput`.
- `Section_appendix.tex:39-72`: `robotNonlinearTorque`,
  `robotLagrangianDynamics`, `robotCompensatedDynamics`, `robotLagrangianDynamics_compensated`,
  `isRegularStateDynamics_robotCompensatedDynamics_const`, `virtualDoubleIntegrator`,
  `virtualPathOutput`, `ae_nonneg_deriv_virtualPathOutput`, `exampleNoiseStd`.
- `Section_appendix.tex:75-98` and `Section_Example.tex:187`:
  `exampleHorizon`, `exampleSamplingTime`, `exampleStateOutputWeight`, `exampleInputWeight`,
  `exampleTerminalWeight`, `exampleQuadraticStageCost`, `exampleQuadraticTerminalCost`,
  `isClassKInf_six_sq`, `exampleQuadraticStageCost_coercive`, `exampleStateBox`,
  `exampleVirtualBox`, `exampleInputBox`, `exampleVirtualInputBox`, `exampleForceInterval`,
  `exampleForceInterval_pontryaginDiff`, `exists_joint_robot_gpmpc_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04569

open Filter MeasureTheory Metric PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped Matrix

/-! ### 1. Contact penetration depth and elastic / hybrid force models -/

section ContactForceModels

/-- Joint angle vector `q ∈ ℝ^{nq}` extracted from the first `nq` coordinates of a `2 * nq`-state
manipulator configuration `x : EuclideanSpace ℝ (Fin (nq + nq))`. -/
def robotJointPos {nq : ℕ} (x : EuclideanSpace ℝ (Fin (nq + nq))) : EuclideanSpace ℝ (Fin nq) :=
  WithLp.toLp 2 fun i ↦ x (Fin.castAdd nq i)
theorem robotJointPos_def {nq : ℕ} :
    robotJointPos (nq := nq) = fun x ↦ WithLp.toLp 2 fun i ↦ x (Fin.castAdd nq i) := by rfl
@[simp, grind =] theorem robotJointPos_apply {nq : ℕ} (x : EuclideanSpace ℝ (Fin (nq + nq)))
    (i : Fin nq) : robotJointPos x i = x (Fin.castAdd nq i) := by rfl

/-- Smoothness of the joint-position projection `robotJointPos`. -/
theorem contDiff_robotJointPos {nq : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (robotJointPos (nq := nq)) :=
  contDiff_piLp' (𝕜 := ℝ) 2 fun i ↦ contDiff_piLp_apply 2 (i := Fin.castAdd nq i)

/-- Joint velocity vector `q̇ ∈ ℝ^{nq}` extracted from the last `nq` coordinates of a `2 * nq`-state
manipulator configuration `x : EuclideanSpace ℝ (Fin (nq + nq))`. -/
def robotJointVel {nq : ℕ} (x : EuclideanSpace ℝ (Fin (nq + nq))) : EuclideanSpace ℝ (Fin nq) :=
  WithLp.toLp 2 fun i ↦ x (Fin.natAdd nq i)
theorem robotJointVel_def {nq : ℕ} :
    robotJointVel (nq := nq) = fun x ↦ WithLp.toLp 2 fun i ↦ x (Fin.natAdd nq i) := by rfl
@[simp, grind =] theorem robotJointVel_apply {nq : ℕ} (x : EuclideanSpace ℝ (Fin (nq + nq)))
    (i : Fin nq) : robotJointVel x i = x (Fin.natAdd nq i) := by rfl

/-- Smoothness of the joint-velocity projection `robotJointVel`. -/
theorem contDiff_robotJointVel {nq : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (robotJointVel (nq := nq)) :=
  contDiff_piLp' (𝕜 := ℝ) 2 fun i ↦ contDiff_piLp_apply 2 (i := Fin.natAdd nq i)

/-- Normal penetration depth `⟪n_surf, h_fk q - p₀⟫_ℝ` of the Cartesian end-effector position
`h_fk q` past an initial surface contact point `p₀` along surface normal `n_surf`. -/
noncomputable def penetrationDepth {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (p₀ n_surf : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin nq)) : ℝ :=
  inner ℝ n_surf (h_fk q - p₀)
theorem penetrationDepth_def {nq : ℕ} (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (p₀ n_surf : EuclideanSpace ℝ (Fin 3)) :
    penetrationDepth h_fk p₀ n_surf = fun q ↦ inner ℝ n_surf (h_fk q - p₀) := by rfl
@[simp, grind =] theorem penetrationDepth_apply {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (p₀ n_surf : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin nq)) :
    penetrationDepth h_fk p₀ n_surf q = inner ℝ n_surf (h_fk q - p₀) := by rfl

/-- Whiteboard surface initial contact position `-49 / 100` along the base-frame `x`-axis. -/
noncomputable def whiteboardContactPos : ℝ := -49 / 100
theorem whiteboardContactPos_def : whiteboardContactPos = -49 / 100 := by rfl
@[simp, grind =] theorem whiteboardContactPos_eq : whiteboardContactPos = -49 / 100 := by rfl

/-- Penetration depth along the base-frame `x`-axis (`0 : Fin 3`) relative to
`whiteboardContactPos`. -/
noncomputable def xAxisPenetrationDepth {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin nq)) : ℝ :=
  h_fk q 0 - whiteboardContactPos
theorem xAxisPenetrationDepth_def {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3)) :
    xAxisPenetrationDepth h_fk = fun q ↦ h_fk q 0 - whiteboardContactPos := by rfl
@[simp, grind =] theorem xAxisPenetrationDepth_apply {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin nq)) :
    xAxisPenetrationDepth h_fk q = h_fk q 0 - whiteboardContactPos := by rfl

/-- Specialization of `penetrationDepth` to the unit `x`-axis normal `EuclideanSpace.single 0 1`
and surface point `(whiteboardContactPos, y₀, z₀)`. -/
theorem penetrationDepth_xAxis_eq {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (y₀ z₀ : ℝ) (q : EuclideanSpace ℝ (Fin nq)) :
    penetrationDepth h_fk (WithLp.toLp 2 ![whiteboardContactPos, y₀, z₀])
      (EuclideanSpace.single 0 1) q = xAxisPenetrationDepth h_fk q := by
  simp [penetrationDepth_apply, xAxisPenetrationDepth_apply, EuclideanSpace.inner_single_left]

/-- Linear Hooke elastic contact force `K_e * δ`. -/
def hookeContactForce (K_e δ : ℝ) : ℝ := K_e * δ
theorem hookeContactForce_def (K_e : ℝ) : hookeContactForce K_e = fun δ ↦ K_e * δ := by rfl
@[simp, grind =] theorem hookeContactForce_apply (K_e δ : ℝ) :
    hookeContactForce K_e δ = K_e * δ := by rfl

/-- State-space Hooke contact force output `x ↦ K_e * h_δ (robotJointPos x)`. -/
def hookeForceOutput {nq : ℕ} (K_e : ℝ) (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) : ℝ :=
  K_e * h_δ (robotJointPos x)
theorem hookeForceOutput_def {nq : ℕ} (K_e : ℝ) (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ) :
    hookeForceOutput K_e h_δ = fun x ↦ K_e * h_δ (robotJointPos x) := by rfl
@[simp, grind =] theorem hookeForceOutput_apply {nq : ℕ} (K_e : ℝ)
    (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ) (x : EuclideanSpace ℝ (Fin (nq + nq))) :
    hookeForceOutput K_e h_δ x = K_e * h_δ (robotJointPos x) := by rfl

/-- Nonlinear Hertz elastic contact force `K_e * δ ^ α` for nonnegative penetration `0 ≤ δ`, and
`0` upon loss of contact (`δ < 0`). -/
noncomputable def hertzContactForce (K_e α δ : ℝ) : ℝ :=
  if 0 ≤ δ then K_e * δ ^ α else 0
theorem hertzContactForce_def (K_e α : ℝ) :
    hertzContactForce K_e α = fun δ ↦ if 0 ≤ δ then K_e * δ ^ α else 0 := by rfl
@[simp, grind =] theorem hertzContactForce_of_nonneg {K_e α δ : ℝ} (hδ : 0 ≤ δ) :
    hertzContactForce K_e α δ = K_e * δ ^ α := by
  rw [hertzContactForce_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hδ h
@[simp, grind =] theorem hertzContactForce_of_neg {K_e α δ : ℝ} (hδ : δ < 0) :
    hertzContactForce K_e α δ = 0 := by
  rw [hertzContactForce_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hδ)

/-- For positive exponent `0 < α`, `hertzContactForce` coincides globally with
`K_e * max δ 0 ^ α`. -/
theorem hertzContactForce_eq_max_rpow {K_e α δ : ℝ} (hα : 0 < α) :
    hertzContactForce K_e α δ = K_e * max δ 0 ^ α := by
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [hertzContactForce_of_nonneg hδ, max_eq_left hδ]
  · rw [hertzContactForce_of_neg hδ, max_eq_right hδ.le, Real.zero_rpow hα.ne', mul_zero]

/-- At unit exponent `α = 1`, `hertzContactForce` reduces on `0 ≤ δ` to `hookeContactForce`. -/
theorem hertzContactForce_one {K_e δ : ℝ} (hδ : 0 ≤ δ) :
    hertzContactForce K_e 1 δ = hookeContactForce K_e δ := by
  rw [hertzContactForce_of_nonneg hδ, Real.rpow_one, hookeContactForce_apply]

/-- State-space Hertz contact force output `x ↦ hertzContactForce K_e α (h_δ (robotJointPos x))`. -/
noncomputable def hertzForceOutput {nq : ℕ} (K_e α : ℝ) (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) : ℝ :=
  hertzContactForce K_e α (h_δ (robotJointPos x))
theorem hertzForceOutput_def {nq : ℕ} (K_e α : ℝ) (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ) :
    hertzForceOutput K_e α h_δ = fun x ↦ hertzContactForce K_e α (h_δ (robotJointPos x)) := by rfl
@[simp, grind =] theorem hertzForceOutput_apply {nq : ℕ} (K_e α : ℝ)
    (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ) (x : EuclideanSpace ℝ (Fin (nq + nq))) :
    hertzForceOutput K_e α h_δ x = hertzContactForce K_e α (h_δ (robotJointPos x)) := by rfl

private lemma hasDerivAt_hertzContactForce_of_gt_one (K_e : ℝ) {α : ℝ} (hα : 1 < α) (δ : ℝ) :
    HasDerivAt (hertzContactForce K_e α) (K_e * (α * max δ 0 ^ (α - 1))) δ := by
  rcases lt_trichotomy δ 0 with hlt | rfl | hgt
  · have hev : hertzContactForce K_e α =ᶠ[𝓝 δ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx using hertzContactForce_of_neg hx
    have h0 : K_e * (α * max δ 0 ^ (α - 1)) = 0 := by
      rw [max_eq_right hlt.le, Real.zero_rpow (by linarith), mul_zero, mul_zero]
    rw [h0]; exact (hasDerivAt_const δ (0 : ℝ)).congr_of_eventuallyEq hev
  · have hα0 : α ≠ 0 := by linarith
    have hα1 : α - 1 ≠ 0 := by linarith
    have hval : K_e * (α * max (0 : ℝ) 0 ^ (α - 1)) = 0 := by
      rw [max_self, Real.zero_rpow hα1, mul_zero, mul_zero]
    rw [hval]
    have hleft : HasDerivWithinAt (hertzContactForce K_e α) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun x hx ↦ ?_)
        (by simp [Real.zero_rpow hα0])
      rcases eq_or_lt_of_le hx with rfl | hxlt
      · simp [Real.zero_rpow hα0]
      · exact hertzContactForce_of_neg hxlt
    have hright : HasDerivWithinAt (hertzContactForce K_e α) 0 (Ici 0) 0 := by
      have hd := ((Real.hasDerivAt_rpow_const (x := 0) (p := α) (Or.inr hα.le)).const_mul
        K_e).hasDerivWithinAt (s := Ici 0)
      rw [Real.zero_rpow hα1, mul_zero, mul_zero] at hd
      exact hd.congr (fun x hx ↦ hertzContactForce_of_nonneg hx)
        (hertzContactForce_of_nonneg le_rfl)
    exact hasDerivWithinAt_univ.mp ((Iic_union_Ici : Iic (0 : ℝ) ∪ Ici 0 = univ) ▸
      hleft.union hright)
  · have hev : hertzContactForce K_e α =ᶠ[𝓝 δ] fun x ↦ K_e * x ^ α := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx using hertzContactForce_of_nonneg hx.le
    rw [max_eq_left hgt.le]
    exact ((Real.hasDerivAt_rpow_const (Or.inr hα.le)).const_mul K_e).congr_of_eventuallyEq hev

/-- Global `C¹` regularity on `ℝ` of the guarded Hertz contact force model whenever `1 < α`
(including classical Hertzian contact `α = 3 / 2`). -/
theorem contDiff_hertzContactForce_of_gt_one (K_e : ℝ) {α : ℝ} (hα : 1 < α) :
    ContDiff ℝ 1 (hertzContactForce K_e α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun δ ↦ (hasDerivAt_hertzContactForce_of_gt_one K_e hα δ).differentiableAt, ?_⟩
  have hder : deriv (hertzContactForce K_e α) = fun δ ↦ K_e * (α * max δ 0 ^ (α - 1)) := by
    funext δ; exact (hasDerivAt_hertzContactForce_of_gt_one K_e hα δ).deriv
  rw [hder]
  exact continuous_const.mul (continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)))

/-- Hybrid Hooke-plus-machine-learning normal contact force `x ↦ K_e * h_δ (robotJointPos x) +
h_ml x`. -/
def hybridHookeGPForce {nq : ℕ} (K_e : ℝ) (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ)
    (h_ml : EuclideanSpace ℝ (Fin (nq + nq)) → ℝ) (x : EuclideanSpace ℝ (Fin (nq + nq))) : ℝ :=
  K_e * h_δ (robotJointPos x) + h_ml x
theorem hybridHookeGPForce_def {nq : ℕ} (K_e : ℝ) (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ)
    (h_ml : EuclideanSpace ℝ (Fin (nq + nq)) → ℝ) :
    hybridHookeGPForce K_e h_δ h_ml = fun x ↦ K_e * h_δ (robotJointPos x) + h_ml x := by rfl
@[simp, grind =] theorem hybridHookeGPForce_apply {nq : ℕ} (K_e : ℝ)
    (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ) (h_ml : EuclideanSpace ℝ (Fin (nq + nq)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) :
    hybridHookeGPForce K_e h_δ h_ml x = K_e * h_δ (robotJointPos x) + h_ml x := by rfl

/-- Three-dimensional Cartesian motion-and-force output `(p_{e,y}, p_{e,z}, F_n)` combining the
`y`- and `z`-components (`1, 2 : Fin 3`) of direct kinematics `h_fk (robotJointPos x)` with normal
contact force `F_n x`. -/
def robotMotionForceOutput {nq : ℕ} (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (F_n : EuclideanSpace ℝ (Fin (nq + nq)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![h_fk (robotJointPos x) 1, h_fk (robotJointPos x) 2, F_n x]
theorem robotMotionForceOutput_def {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (F_n : EuclideanSpace ℝ (Fin (nq + nq)) → ℝ) :
    robotMotionForceOutput h_fk F_n =
      fun x ↦ WithLp.toLp 2 ![h_fk (robotJointPos x) 1, h_fk (robotJointPos x) 2, F_n x] := by rfl
@[simp, grind =] theorem robotMotionForceOutput_apply {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3))
    (F_n : EuclideanSpace ℝ (Fin (nq + nq)) → ℝ) (x : EuclideanSpace ℝ (Fin (nq + nq))) :
    robotMotionForceOutput h_fk F_n x =
      WithLp.toLp 2 ![h_fk (robotJointPos x) 1, h_fk (robotJointPos x) 2, F_n x] := by rfl

/-- Decomposition of `robotMotionForceOutput` under `hybridHookeGPForce` into `hybridOutput` of the
first-principles Hooke motion-force model and the learned force residual `(0, 0, h_ml x)`. -/
theorem robotMotionForceOutput_hybrid_eq_hybridOutput {nq : ℕ}
    (h_fk : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin 3)) (K_e : ℝ)
    (h_δ : EuclideanSpace ℝ (Fin nq) → ℝ) (h_ml : EuclideanSpace ℝ (Fin (nq + nq)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) :
    robotMotionForceOutput h_fk (hybridHookeGPForce K_e h_δ h_ml) x =
      hybridOutput (robotMotionForceOutput h_fk (hookeForceOutput K_e h_δ))
        (fun x' ↦ WithLp.toLp 2 ![0, 0, h_ml x']) x := by
  ext i; fin_cases i <;> simp

end ContactForceModels

/-! ### 2. Lagrangian lightweight robot and virtual double-integrator dynamics -/

section RobotAndVirtualDynamics

/-- Nonlinear Coriolis/centrifugal, friction, and gravitational joint torque vector
`N(q, q̇) = C(q, q̇) q̇ + τ_f(q̇) + τ_g(q)`. -/
noncomputable def robotNonlinearTorque {nq : ℕ}
    (C : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (τ_f τ_g : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
    (q dq : EuclideanSpace ℝ (Fin nq)) : EuclideanSpace ℝ (Fin nq) :=
  WithLp.toLp 2 (C q dq *ᵥ dq.ofLp) + τ_f dq + τ_g q
theorem robotNonlinearTorque_def {nq : ℕ}
    (C : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (τ_f τ_g : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq)) :
    robotNonlinearTorque C τ_f τ_g =
      fun q dq ↦ WithLp.toLp 2 (C q dq *ᵥ dq.ofLp) + τ_f dq + τ_g q := by rfl
@[simp, grind =] theorem robotNonlinearTorque_apply {nq : ℕ}
    (C : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (τ_f τ_g : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
    (q dq : EuclideanSpace ℝ (Fin nq)) :
    robotNonlinearTorque C τ_f τ_g q dq =
      WithLp.toLp 2 (C q dq *ᵥ dq.ofLp) + τ_f dq + τ_g q := by rfl

/-- Full `2 * nq`-state Lagrangian rigid-link manipulator vector field mapping `(x, u)` with
`x = (q, q̇)` to `(q̇, B(q)⁻¹ (u - J(q)ᵀ F_ext(x) - N(q, q̇)))`. -/
noncomputable def robotLagrangianDynamics {nq : ℕ}
    (B : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (C : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (τ_f τ_g : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
    (J : EuclideanSpace ℝ (Fin nq) → Matrix (Fin 6) (Fin nq) ℝ)
    (F_ext : EuclideanSpace ℝ (Fin (nq + nq)) → EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin (nq + nq))) (u : EuclideanSpace ℝ (Fin nq)) :
    EuclideanSpace ℝ (Fin (nq + nq)) :=
  let q := robotJointPos x; let dq := robotJointVel x
  WithLp.toLp 2 (Fin.addCases dq.ofLp ((B q)⁻¹ *ᵥ
    (u.ofLp - (J q)ᵀ *ᵥ (F_ext x).ofLp - (robotNonlinearTorque C τ_f τ_g q dq).ofLp)))
theorem robotLagrangianDynamics_def {nq : ℕ}
    (B : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (C : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (τ_f τ_g : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
    (J : EuclideanSpace ℝ (Fin nq) → Matrix (Fin 6) (Fin nq) ℝ)
    (F_ext : EuclideanSpace ℝ (Fin (nq + nq)) → EuclideanSpace ℝ (Fin 6)) :
    robotLagrangianDynamics B C τ_f τ_g J F_ext = fun x u ↦
      WithLp.toLp 2 (Fin.addCases (robotJointVel x).ofLp
        ((B (robotJointPos x))⁻¹ *ᵥ (u.ofLp - (J (robotJointPos x))ᵀ *ᵥ (F_ext x).ofLp -
          (robotNonlinearTorque C τ_f τ_g (robotJointPos x) (robotJointVel x)).ofLp))) := by rfl
@[simp, grind =] theorem robotLagrangianDynamics_apply {nq : ℕ}
    (B : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (C : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (τ_f τ_g : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nq))
    (J : EuclideanSpace ℝ (Fin nq) → Matrix (Fin 6) (Fin nq) ℝ)
    (F_ext : EuclideanSpace ℝ (Fin (nq + nq)) → EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin (nq + nq))) (u : EuclideanSpace ℝ (Fin nq)) :
    robotLagrangianDynamics B C τ_f τ_g J F_ext x u =
      WithLp.toLp 2 (Fin.addCases (robotJointVel x).ofLp
        ((B (robotJointPos x))⁻¹ *ᵥ (u.ofLp - (J (robotJointPos x))ᵀ *ᵥ (F_ext x).ofLp -
          (robotNonlinearTorque C τ_f τ_g (robotJointPos x) (robotJointVel x)).ofLp))) := by rfl

/-- Gravity- and external-wrench-compensated manipulator prediction dynamics `(x, u) ↦ (q̇, B(q)⁻¹
u)`. -/
noncomputable def robotCompensatedDynamics {nq : ℕ}
    (B : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) (u : EuclideanSpace ℝ (Fin nq)) :
    EuclideanSpace ℝ (Fin (nq + nq)) :=
  WithLp.toLp 2 (Fin.addCases (robotJointVel x).ofLp ((B (robotJointPos x))⁻¹ *ᵥ u.ofLp))
theorem robotCompensatedDynamics_def {nq : ℕ}
    (B : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ) :
    robotCompensatedDynamics B = fun x u ↦
      WithLp.toLp 2 (Fin.addCases (robotJointVel x).ofLp
        ((B (robotJointPos x))⁻¹ *ᵥ u.ofLp)) := by rfl
@[simp, grind =] theorem robotCompensatedDynamics_apply {nq : ℕ}
    (B : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) (u : EuclideanSpace ℝ (Fin nq)) :
    robotCompensatedDynamics B x u =
      WithLp.toLp 2 (Fin.addCases (robotJointVel x).ofLp
        ((B (robotJointPos x))⁻¹ *ᵥ u.ofLp)) := by rfl

private lemma addCases_addNat {α : Type*} {n : ℕ} (u v : Fin n → α) (i : Fin n) :
    Fin.addCases u v (i.addNat n) = v i := by
  have h : i.addNat n = Fin.natAdd n i := by ext; exact Nat.add_comm _ _
  rw [h, Fin.addCases_right]

/-- Under zero nonlinear torque (`C = 0, τ_f = 0, τ_g = 0`) and compensated external contact wrench
(`F_ext = 0`), `robotLagrangianDynamics` reduces to `robotCompensatedDynamics`. -/
theorem robotLagrangianDynamics_compensated {nq : ℕ}
    (B : EuclideanSpace ℝ (Fin nq) → Matrix (Fin nq) (Fin nq) ℝ)
    (J : EuclideanSpace ℝ (Fin nq) → Matrix (Fin 6) (Fin nq) ℝ)
    (x : EuclideanSpace ℝ (Fin (nq + nq))) (u : EuclideanSpace ℝ (Fin nq)) :
    robotLagrangianDynamics B 0 0 0 J 0 x u = robotCompensatedDynamics B x u := by
  ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp [addCases_addNat]) k

private noncomputable def robotCompensatedCLM {nq : ℕ} (B₀ : Matrix (Fin nq) (Fin nq) ℝ) :
    (EuclideanSpace ℝ (Fin (nq + nq)) × EuclideanSpace ℝ (Fin nq)) →L[ℝ]
      EuclideanSpace ℝ (Fin (nq + nq)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xu ↦ robotCompensatedDynamics (fun _ ↦ B₀) xu.1 xu.2
      map_add' := fun a b ↦ by
        ext k; refine Fin.addCases (fun _ ↦ by simp)
          (fun _ ↦ by simp [addCases_addNat, Matrix.mulVec_add]) k
      map_smul' := fun r a ↦ by
        ext k; refine Fin.addCases (fun _ ↦ by simp)
          (fun _ ↦ by simp [addCases_addNat, Matrix.mulVec_smul]) k }

private lemma acTrajectory_coord_eq_add_integral {n nu : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin n)}
    {b : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} (hx : Dynamics.IsACTrajectoryOn f 0 b x₀ x u)
    {t : ℝ} (ht : t ∈ Icc 0 b) (k : Fin n) :
    x t k = x₀ k + ∫ τ in (0 : ℝ)..t, f (x τ) (u τ) k := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hsub := (hx.mono_Icc le_rfl ht.1 ht.2).integral_fderiv_apply_eq_sub L.contDiff
  simp only [ContinuousLinearMap.fderiv] at hsub; rw [hx.init] at hsub
  change ∫ τ in (0 : ℝ)..t, f (x τ) (u τ) k = x t k - x₀ k at hsub; linarith

/-- Global `IsRegularStateDynamics` well-posedness (`C¹`, local Lipschitzness, and unique
absolutely continuous trajectory existence on `[0, b]`) for `robotCompensatedDynamics` with any
constant inertia matrix `B₀`. -/
theorem isRegularStateDynamics_robotCompensatedDynamics_const {nq : ℕ}
    (B₀ : Matrix (Fin nq) (Fin nq) ℝ) (X_set : Set (EuclideanSpace ℝ (Fin (nq + nq))))
    (U_set : Set (EuclideanSpace ℝ (Fin nq))) :
    IsRegularStateDynamics (robotCompensatedDynamics (fun _ ↦ B₀)) X_set U_set := by
  rw [isRegularStateDynamics_iff]
  have hclm : Function.uncurry (robotCompensatedDynamics (fun _ ↦ B₀)) =
      robotCompensatedCLM B₀ := rfl
  have hcd : ContDiff ℝ 1 (Function.uncurry (robotCompensatedDynamics (fun _ ↦ B₀))) :=
    hclm ▸ (robotCompensatedCLM B₀).contDiff
  refine ⟨hcd.contDiffOn, (hcd.contDiffOn.locallyLipschitzOn convex_univ).mono (subset_univ _),
    fun b hb x₀ _ u hu _ ↦ ⟨?_, fun x₁ x₂ hx₁ hx₂ t ht ↦ ?_⟩⟩
  · let u_ext : ℝ → EuclideanSpace ℝ (Fin nq) := fun τ ↦ u (projIcc 0 b hb τ)
    have hu_ext : Continuous u_ext :=
      hu.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun τ ↦ (projIcc 0 b hb τ).2
    let acc : Fin nq → ℝ → ℝ := fun i τ ↦ (B₀⁻¹ *ᵥ (u_ext τ).ofLp) i
    have hacc_cont : ∀ i, Continuous (acc i) := fun i ↦
      (LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp ((Matrix.mulVecLin B₀⁻¹).comp
        (WithLp.linearEquiv 2 ℝ (Fin nq → ℝ)).toLinearMap))).continuous.comp hu_ext
    let dq_fn : Fin nq → ℝ → ℝ := fun i t ↦ x₀ (Fin.natAdd nq i) + ∫ τ in (0 : ℝ)..t, acc i τ
    have hdq_deriv : ∀ i t, HasDerivAt (dq_fn i) (acc i t) t := fun i t ↦
      ((hasDerivAt_const t (x₀ (Fin.natAdd nq i))).add
        (intervalIntegral.integral_hasStrictDerivAt_right ((hacc_cont i).intervalIntegrable 0 t)
          ((hacc_cont i).stronglyMeasurableAtFilter volume (𝓝 t))
          (hacc_cont i).continuousAt).hasDerivAt).congr_deriv (zero_add _)
    have hdq_cont : ∀ i, Continuous (dq_fn i) := fun i ↦
      Differentiable.continuous fun t ↦ (hdq_deriv i t).differentiableAt
    let q_fn : Fin nq → ℝ → ℝ := fun i t ↦ x₀ (Fin.castAdd nq i) + ∫ τ in (0 : ℝ)..t, dq_fn i τ
    have hq_deriv : ∀ i t, HasDerivAt (q_fn i) (dq_fn i t) t := fun i t ↦
      ((hasDerivAt_const t (x₀ (Fin.castAdd nq i))).add
        (intervalIntegral.integral_hasStrictDerivAt_right ((hdq_cont i).intervalIntegrable 0 t)
          ((hdq_cont i).stronglyMeasurableAtFilter volume (𝓝 t))
          (hdq_cont i).continuousAt).hasDerivAt).congr_deriv (zero_add _)
    have hq_cont : ∀ i, Continuous (q_fn i) := fun i ↦
      Differentiable.continuous fun t ↦ (hq_deriv i t).differentiableAt
    let x : ℝ → EuclideanSpace ℝ (Fin (nq + nq)) := fun t ↦
      WithLp.toLp 2 (Fin.addCases (fun i ↦ q_fn i t) (fun i ↦ dq_fn i t))
    have hx_cont : Continuous x :=
      (WithLp.linearEquiv 2 ℝ (Fin (nq + nq) → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun k ↦ Fin.addCases (fun i ↦ by simpa using hq_cont i)
          (fun i ↦ by simpa [addCases_addNat] using hdq_cont i) k)
    have hx_init : x 0 = x₀ := by
      ext k; refine Fin.addCases (fun _ ↦ by simp [x, q_fn]) (fun _ ↦ by simp [x, dq_fn]) k
    have h_rhs_cont : ContinuousOn
        (fun τ ↦ robotCompensatedDynamics (fun _ ↦ B₀) (x τ) (u τ)) (uIcc 0 b) := by
      rw [uIcc_of_le hb]
      exact (robotCompensatedCLM B₀).continuous.comp_continuousOn (hx_cont.continuousOn.prodMk hu)
    refine ⟨x, Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) hx_init
      hx_cont.continuousOn countable_empty (fun τ hτ ↦ ?_) h_rhs_cont.intervalIntegrable⟩
    have hτ_mem : τ ∈ Icc 0 b := by
      rw [min_eq_left hb, max_eq_right hb] at hτ; exact ⟨hτ.1.1.le, hτ.1.2.le⟩
    have hu_eq : u_ext τ = u τ := by simp [u_ext, projIcc_of_mem hb hτ_mem]
    have hpi : HasDerivAt (fun s ↦ (x s).ofLp)
        (robotCompensatedDynamics (fun _ ↦ B₀) (x τ) (u τ)).ofLp τ := by
      rw [hasDerivAt_pi]; intro k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simpa [x, addCases_addNat] using hq_deriv i τ
      · simpa [x, acc, hu_eq, addCases_addNat] using hdq_deriv i τ
    exact (WithLp.linearEquiv 2 ℝ
      (Fin (nq + nq) → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt τ hpi
  · have hdq_eq : ∀ s ∈ Icc 0 b, ∀ i : Fin nq,
        x₁ s (Fin.natAdd nq i) = x₂ s (Fin.natAdd nq i) := fun s hs i ↦ by
      rw [acTrajectory_coord_eq_add_integral hx₁ hs (Fin.natAdd nq i),
        acTrajectory_coord_eq_add_integral hx₂ hs (Fin.natAdd nq i)]
      simp only [robotCompensatedDynamics_apply, WithLp.ofLp_toLp, Fin.addCases_right]
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · rw [acTrajectory_coord_eq_add_integral hx₁ ht (Fin.castAdd nq i),
        acTrajectory_coord_eq_add_integral hx₂ ht (Fin.castAdd nq i)]
      congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ
      simp only [robotCompensatedDynamics_apply, WithLp.ofLp_toLp, Fin.addCases_left,
        robotJointVel_apply]
      exact hdq_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩ i
    · have h : i.addNat nq = Fin.natAdd nq i := by ext; exact Nat.add_comm _ _
      exact h ▸ hdq_eq t ht i

/-- Virtual path-timing double-integrator vector field `(z, v) ↦ (z_1, v)` on `ℝ²`. -/
def virtualDoubleIntegrator (z : EuclideanSpace ℝ (Fin 2)) (v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 1, v]
theorem virtualDoubleIntegrator_def :
    virtualDoubleIntegrator = fun z v ↦ WithLp.toLp 2 ![z 1, v] := by rfl
@[simp, grind =] theorem virtualDoubleIntegrator_apply (z : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    virtualDoubleIntegrator z v = WithLp.toLp 2 ![z 1, v] := by rfl

/-- Smoothness of `Function.uncurry virtualDoubleIntegrator`. -/
theorem contDiff_virtualDoubleIntegrator {k : WithTop ℕ∞} :
    ContDiff ℝ k (Function.uncurry virtualDoubleIntegrator) :=
  contDiff_piLp' (𝕜 := ℝ) 2 fun i ↦ by
    fin_cases i
    · exact (contDiff_piLp_apply 2 (i := (1 : Fin 2))).comp contDiff_fst
    · exact contDiff_snd

/-- Virtual path-parameter output `l(z) = z_0` extracting `θ = z_0` from `z ∈ ℝ²`. -/
def virtualPathOutput (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 0
theorem virtualPathOutput_def : virtualPathOutput = fun z ↦ z 0 := by rfl
@[simp, grind =] theorem virtualPathOutput_apply (z : EuclideanSpace ℝ (Fin 2)) :
    virtualPathOutput z = z 0 := by rfl

/-- Smoothness of `virtualPathOutput`. -/
theorem contDiff_virtualPathOutput {k : WithTop ℕ∞} : ContDiff ℝ k virtualPathOutput :=
  contDiff_piLp_apply 2 (i := (0 : Fin 2))

/-- Forward-motion property on `[0, b]`: along any `Dynamics.IsACTrajectoryOn` of
`virtualDoubleIntegrator` remaining in `Z_set` where `0 ≤ w 1` for all `w ∈ Z_set`, the path
parameter `s ↦ virtualPathOutput (z s)` has nonnegative derivative almost everywhere on `Ioc 0 b`.
-/
theorem ae_nonneg_deriv_virtualPathOutput {b : ℝ} {z₀ : EuclideanSpace ℝ (Fin 2)}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {v : ℝ → ℝ} {Z_set : Set (EuclideanSpace ℝ (Fin 2))}
    (hz : Dynamics.IsACTrajectoryOn virtualDoubleIntegrator 0 b z₀ z v)
    (hZ_mem : ∀ τ ∈ Icc 0 b, z τ ∈ Z_set) (hZ_vel : ∀ w ∈ Z_set, 0 ≤ w 1) :
    ∀ᵐ τ, τ ∈ Ioc 0 b → 0 ≤ deriv (fun s ↦ virtualPathOutput (z s)) τ := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  filter_upwards [hz.ae_hasDerivAt] with τ hd hτ
  have hu : τ ∈ uIoc 0 b := by rwa [uIoc_of_le (hτ.1.trans_le hτ.2).le]
  have hd0 : HasDerivAt (fun s ↦ virtualPathOutput (z s)) (z τ 1) τ :=
    L0.hasFDerivAt.comp_hasDerivAt τ (hd hu)
  rw [hd0.deriv]; exact hZ_vel (z τ) (hZ_mem τ ⟨hτ.1.le, hτ.2⟩)

/-- Global forward-motion property on `(0, ∞)` along any global forward trajectory of
`virtualDoubleIntegrator` remaining in a nonnegative-speed constraint set `Z_set`. -/
theorem ae_nonneg_deriv_virtualPathOutput_global {z₀ : EuclideanSpace ℝ (Fin 2)}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {v : ℝ → ℝ} {Z_set : Set (EuclideanSpace ℝ (Fin 2))}
    (hz : ∀ b ≥ (0 : ℝ), Dynamics.IsACTrajectoryOn virtualDoubleIntegrator 0 b z₀ z v)
    (hZ_mem : ∀ t ≥ 0, z t ∈ Z_set) (hZ_vel : ∀ w ∈ Z_set, 0 ≤ w 1) :
    ∀ᵐ t, 0 < t → 0 ≤ deriv (fun s ↦ virtualPathOutput (z s)) t := by
  have hall : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioc 0 ((n : ℝ) + 1) →
      0 ≤ deriv (fun s ↦ virtualPathOutput (z s)) t := fun n ↦
    ae_nonneg_deriv_virtualPathOutput (hz ((n : ℝ) + 1) (by positivity))
      (fun τ hτ ↦ hZ_mem τ hτ.1) hZ_vel
  filter_upwards [ae_all_iff.mpr hall] with t ht hpos
  obtain ⟨n, hn⟩ := exists_nat_ge t; exact ht n ⟨hpos, hn.trans (by linarith)⟩

end RobotAndVirtualDynamics

/-! ### 3. Controller parameters, quadratic cost coercivity, box constraints, and tightening -/

section ControllerParameters

/-- Receding-horizon prediction horizon `T = 3 / 20` s (`150` ms). -/
noncomputable def exampleHorizon : ℝ := 3 / 20
theorem exampleHorizon_def : exampleHorizon = 3 / 20 := by rfl
@[simp, grind =] theorem exampleHorizon_eq : exampleHorizon = 3 / 20 := by rfl

/-- Sampled-data controller period `Ts = 1 / 100` s (`10` ms). -/
noncomputable def exampleSamplingTime : ℝ := 1 / 100
theorem exampleSamplingTime_def : exampleSamplingTime = 1 / 100 := by rfl
@[simp, grind =] theorem exampleSamplingTime_eq : exampleSamplingTime = 1 / 100 := by rfl

/-- Strict positivity of `exampleSamplingTime`. -/
theorem exampleSamplingTime_pos : 0 < exampleSamplingTime := by norm_num

/-- Horizon dominance `exampleSamplingTime ≤ exampleHorizon` (`10` ms `≤ 150` ms). -/
theorem exampleSamplingTime_le_exampleHorizon : exampleSamplingTime ≤ exampleHorizon := by norm_num

/-- Force-sensor measurement noise standard deviation `σ = 388 / 10000` N (`0.0388` N). -/
noncomputable def exampleNoiseStd : ℝ := 388 / 10000
theorem exampleNoiseStd_def : exampleNoiseStd = 388 / 10000 := by rfl
@[simp, grind =] theorem exampleNoiseStd_eq : exampleNoiseStd = 388 / 10000 := by rfl

/-- Strict positivity of `exampleNoiseStd`. -/
theorem exampleNoiseStd_pos : 0 < exampleNoiseStd := by norm_num

/-- Diagonal output-and-path stage weight matrix `Q = diag(9 · 10^6, 9 · 10^6, 6, 100)`. -/
def exampleStateOutputWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![9 * 10 ^ 6, 9 * 10 ^ 6, 6, 100]
theorem exampleStateOutputWeight_def :
    exampleStateOutputWeight = Matrix.diagonal ![9 * 10 ^ 6, 9 * 10 ^ 6, 6, 100] := by rfl
@[simp, grind =] theorem exampleStateOutputWeight_apply (i j : Fin 4) :
    exampleStateOutputWeight i j =
      Matrix.diagonal ![9 * 10 ^ 6, 9 * 10 ^ 6, 6, 100] i j := by rfl

/-- Diagonal control-and-virtual-input stage weight matrix `R = diag(6, 6, 6, 6)`. -/
def exampleInputWeight : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![6, 6, 6, 6]
theorem exampleInputWeight_def : exampleInputWeight = Matrix.diagonal ![6, 6, 6, 6] := by rfl
@[simp, grind =] theorem exampleInputWeight_apply (i j : Fin 4) :
    exampleInputWeight i j = Matrix.diagonal ![6, 6, 6, 6] i j := by rfl

/-- Diagonal augmented terminal weight matrix `Q_E = diag(0, 0, 0, 0, 0, 0, 100, 0)`. -/
def exampleTerminalWeight : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal ![0, 0, 0, 0, 0, 0, 100, 0]
theorem exampleTerminalWeight_def :
    exampleTerminalWeight = Matrix.diagonal ![0, 0, 0, 0, 0, 0, 100, 0] := by rfl
@[simp, grind =] theorem exampleTerminalWeight_apply (i j : Fin 8) :
    exampleTerminalWeight i j = Matrix.diagonal ![0, 0, 0, 0, 0, 0, 100, 0] i j := by rfl

/-- Quadratic path-following stage cost `(e, θ) Q (e, θ)ᵀ + (u, v) R (u, v)ᵀ` for the 3-DOF
calligraphic writing setup. -/
def exampleQuadraticStageCost (e : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (v : ℝ) : ℝ :=
  9 * 10 ^ 6 * (e 0) ^ 2 + 9 * 10 ^ 6 * (e 1) ^ 2 + 6 * (e 2) ^ 2 + 100 * θ ^ 2 +
    6 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + v ^ 2)
theorem exampleQuadraticStageCost_def :
    exampleQuadraticStageCost = fun e θ u v ↦
      9 * 10 ^ 6 * (e 0) ^ 2 + 9 * 10 ^ 6 * (e 1) ^ 2 + 6 * (e 2) ^ 2 + 100 * θ ^ 2 +
        6 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + v ^ 2) := by rfl
@[simp, grind =] theorem exampleQuadraticStageCost_apply (e : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (v : ℝ) :
    exampleQuadraticStageCost e θ u v =
      9 * 10 ^ 6 * (e 0) ^ 2 + 9 * 10 ^ 6 * (e 1) ^ 2 + 6 * (e 2) ^ 2 + 100 * θ ^ 2 +
        6 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + v ^ 2) := by rfl

/-- Equivalence between `exampleQuadraticStageCost` and `Matrix.toQuadraticForm'` with
`exampleStateOutputWeight` and `exampleInputWeight`. -/
theorem exampleQuadraticStageCost_eq_quadForm (e : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (v : ℝ) :
    exampleQuadraticStageCost e θ u v =
      exampleStateOutputWeight.toQuadraticForm' ![e 0, e 1, e 2, θ] +
        exampleInputWeight.toQuadraticForm' ![u 0, u 1, u 2, v] := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, exampleStateOutputWeight_def,
    exampleInputWeight_def, exampleQuadraticStageCost_apply]
  simp [dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]; ring

/-- Quadratic terminal penalty `100 * (z 0) ^ 2` corresponding to `Q_E = diag(0,…,0,100,0)`. -/
def exampleQuadraticTerminalCost (_x : EuclideanSpace ℝ (Fin 6))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ := 100 * (z 0) ^ 2
theorem exampleQuadraticTerminalCost_def :
    exampleQuadraticTerminalCost = fun _x z ↦ 100 * (z 0) ^ 2 := by rfl
@[simp, grind =] theorem exampleQuadraticTerminalCost_apply (x : EuclideanSpace ℝ (Fin 6))
    (z : EuclideanSpace ℝ (Fin 2)) : exampleQuadraticTerminalCost x z = 100 * (z 0) ^ 2 := by rfl

/-- Equivalence between `exampleQuadraticTerminalCost` and
`exampleTerminalWeight.toQuadraticForm'` on the concatenated 8-dimensional state `(x, z)`. -/
theorem exampleQuadraticTerminalCost_eq_quadForm (x : EuclideanSpace ℝ (Fin 6))
    (z : EuclideanSpace ℝ (Fin 2)) :
    exampleQuadraticTerminalCost x z =
      exampleTerminalWeight.toQuadraticForm' (Fin.addCases (m := 6) (n := 2) x.ofLp z.ofLp) := by
  rw [Matrix.toQuadraticForm'_apply, exampleTerminalWeight_def, exampleQuadraticTerminalCost_apply]
  simp only [dotProduct, Fin.sum_univ_eight, Matrix.mulVec_diagonal]; dsimp
  have h6 : (6 : Fin 8) = Fin.natAdd 6 (0 : Fin 2) := rfl
  rw [h6, Fin.addCases_right]; ring

/-- The quadratic lower-bounding comparison function `r ↦ 6 * r ^ 2` belongs to class
`ODE.IsClassKInf`. -/
theorem isClassKInf_six_sq : ODE.IsClassKInf (fun r : ℝ ↦ 6 * r ^ 2) :=
  (ODE.isClassKInf_pow (by decide : 2 ≠ 0)).const_mul (by norm_num)

/-- Global class-`K_∞` coercivity of `exampleQuadraticStageCost` in `(e, θ - pathEndParam)`. -/
theorem exampleQuadraticStageCost_coercive (e : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (v : ℝ) :
    6 * ‖WithLp.toLp 2 (e, θ - pathEndParam)‖ ^ 2 ≤ exampleQuadraticStageCost e θ u v := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change 6 * (‖e‖ ^ 2 + ‖θ - pathEndParam‖ ^ 2) ≤ exampleQuadraticStageCost e θ u v
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, pathEndParam_eq, sub_zero, Real.norm_eq_abs, sq_abs,
    exampleQuadraticStageCost_apply]
  nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg θ,
    sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg v]

private lemma isCompact_euclideanBox {n : ℕ} (lb ub : Fin n → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (lb i) (ub i)} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (lb i) (ub i)} =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv ''
        (Set.pi univ fun i ↦ Icc (lb i) (ub i)) := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨y, hy, hyx⟩ i ↦ hyx ▸ hy i trivial⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous

private lemma convex_euclideanBox {n : ℕ} (lb ub : Fin n → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (lb i) (ub i)} :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (lb i) (ub i) (hx i) (hy i) ha hb hab

/-- Six-dimensional robot joint-angle and joint-velocity box constraint set
`[-170°, 170°] × [-120°, 120°] × [-120°, 120°] × [-0.04, 0.04] × [-1, 1] × [-0.05, 0.03]`. -/
noncomputable def exampleStateBox : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | x 0 ∈ Icc (-170 * (Real.pi / 180)) (170 * (Real.pi / 180)) ∧
    x 1 ∈ Icc (-120 * (Real.pi / 180)) (120 * (Real.pi / 180)) ∧
    x 2 ∈ Icc (-120 * (Real.pi / 180)) (120 * (Real.pi / 180)) ∧
    x 3 ∈ Icc (-4 / 100) (4 / 100) ∧ x 4 ∈ Icc (-1) 1 ∧ x 5 ∈ Icc (-5 / 100) (3 / 100)}
theorem exampleStateBox_def :
    exampleStateBox = {x | x 0 ∈ Icc (-170 * (Real.pi / 180)) (170 * (Real.pi / 180)) ∧
      x 1 ∈ Icc (-120 * (Real.pi / 180)) (120 * (Real.pi / 180)) ∧
      x 2 ∈ Icc (-120 * (Real.pi / 180)) (120 * (Real.pi / 180)) ∧
      x 3 ∈ Icc (-4 / 100) (4 / 100) ∧ x 4 ∈ Icc (-1) 1 ∧
      x 5 ∈ Icc (-5 / 100) (3 / 100)} := by rfl
@[simp, grind =] theorem mem_exampleStateBox_iff {x : EuclideanSpace ℝ (Fin 6)} :
    x ∈ exampleStateBox ↔ x 0 ∈ Icc (-170 * (Real.pi / 180)) (170 * (Real.pi / 180)) ∧
      x 1 ∈ Icc (-120 * (Real.pi / 180)) (120 * (Real.pi / 180)) ∧
      x 2 ∈ Icc (-120 * (Real.pi / 180)) (120 * (Real.pi / 180)) ∧
      x 3 ∈ Icc (-4 / 100) (4 / 100) ∧ x 4 ∈ Icc (-1) 1 ∧
      x 5 ∈ Icc (-5 / 100) (3 / 100) := by rfl

private lemma exampleStateBox_eq_box :
    exampleStateBox = {x : EuclideanSpace ℝ (Fin 6) | ∀ i, x i ∈ Icc
      (![-170 * (Real.pi / 180), -120 * (Real.pi / 180), -120 * (Real.pi / 180),
        -4 / 100, -1, -5 / 100] i)
      (![170 * (Real.pi / 180), 120 * (Real.pi / 180), 120 * (Real.pi / 180),
        4 / 100, 1, 3 / 100] i)} := by
  ext x; rw [mem_exampleStateBox_iff]
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ⟨hx 0, hx 1, hx 2, hx 3, hx 4, hx 5⟩⟩
  fin_cases i <;>
    [exact hx.1; exact hx.2.1; exact hx.2.2.1; exact hx.2.2.2.1; exact hx.2.2.2.2.1;
      exact hx.2.2.2.2.2]

/-- Compactness of `exampleStateBox`. -/
theorem isCompact_exampleStateBox : IsCompact exampleStateBox :=
  exampleStateBox_eq_box ▸ isCompact_euclideanBox _ _

/-- Convexity of `exampleStateBox`. -/
theorem convex_exampleStateBox : Convex ℝ exampleStateBox :=
  exampleStateBox_eq_box ▸ convex_euclideanBox _ _

/-- Virtual double-integrator box constraint set `[-1, 0] × [0, 1]`. -/
def exampleVirtualBox : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Icc (-1) 0 ∧ z 1 ∈ Icc 0 1}
theorem exampleVirtualBox_def :
    exampleVirtualBox = {z | z 0 ∈ Icc (-1) 0 ∧ z 1 ∈ Icc 0 1} := by rfl
@[simp, grind =] theorem mem_exampleVirtualBox_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ exampleVirtualBox ↔ z 0 ∈ Icc (-1) 0 ∧ z 1 ∈ Icc 0 1 := by rfl

private lemma exampleVirtualBox_eq_box :
    exampleVirtualBox =
      {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Icc (![-1, 0] i) (![0, 1] i)} := by
  ext z; rw [mem_exampleVirtualBox_iff]
  refine ⟨fun hz i ↦ ?_, fun hz ↦ ⟨hz 0, hz 1⟩⟩
  fin_cases i <;> [exact hz.1; exact hz.2]

/-- Compactness of `exampleVirtualBox`. -/
theorem isCompact_exampleVirtualBox : IsCompact exampleVirtualBox :=
  exampleVirtualBox_eq_box ▸ isCompact_euclideanBox _ _

/-- Convexity of `exampleVirtualBox`. -/
theorem convex_exampleVirtualBox : Convex ℝ exampleVirtualBox :=
  exampleVirtualBox_eq_box ▸ convex_euclideanBox _ _

/-- Three-joint actuation torque box constraint set `[-13, 10] × [-5, 5] × [-5, 5]`. -/
def exampleInputBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u 0 ∈ Icc (-13) 10 ∧ u 1 ∈ Icc (-5) 5 ∧ u 2 ∈ Icc (-5) 5}
theorem exampleInputBox_def :
    exampleInputBox = {u | u 0 ∈ Icc (-13) 10 ∧ u 1 ∈ Icc (-5) 5 ∧ u 2 ∈ Icc (-5) 5} := by rfl
@[simp, grind =] theorem mem_exampleInputBox_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ exampleInputBox ↔ u 0 ∈ Icc (-13) 10 ∧ u 1 ∈ Icc (-5) 5 ∧ u 2 ∈ Icc (-5) 5 := by rfl

private lemma exampleInputBox_eq_box :
    exampleInputBox =
      {u : EuclideanSpace ℝ (Fin 3) | ∀ i, u i ∈ Icc (![-13, -5, -5] i) (![10, 5, 5] i)} := by
  ext u; rw [mem_exampleInputBox_iff]
  refine ⟨fun hu i ↦ ?_, fun hu ↦ ⟨hu 0, hu 1, hu 2⟩⟩
  fin_cases i <;> [exact hu.1; exact hu.2.1; exact hu.2.2]

/-- Compactness of `exampleInputBox`. -/
theorem isCompact_exampleInputBox : IsCompact exampleInputBox :=
  exampleInputBox_eq_box ▸ isCompact_euclideanBox _ _

/-- Convexity of `exampleInputBox`. -/
theorem convex_exampleInputBox : Convex ℝ exampleInputBox :=
  exampleInputBox_eq_box ▸ convex_euclideanBox _ _

/-- Virtual path-acceleration input interval `[-10, 1 / 2]`. -/
noncomputable def exampleVirtualInputBox : Set ℝ := Icc (-10) (1 / 2)
theorem exampleVirtualInputBox_def : exampleVirtualInputBox = Icc (-10) (1 / 2) := by rfl
@[simp, grind =] theorem mem_exampleVirtualInputBox_iff {v : ℝ} :
    v ∈ exampleVirtualInputBox ↔ -10 ≤ v ∧ v ≤ 1 / 2 := by rfl

/-- Compactness of `exampleVirtualInputBox`. -/
theorem isCompact_exampleVirtualInputBox : IsCompact exampleVirtualInputBox := by
  rw [exampleVirtualInputBox_def]; exact isCompact_Icc

/-- Convexity of `exampleVirtualInputBox`. -/
theorem convex_exampleVirtualInputBox : Convex ℝ exampleVirtualInputBox := by
  rw [exampleVirtualInputBox_def]; exact convex_Icc (-10) (1 / 2)

/-- Admissible normal contact force interval `[0, 6]` N. -/
def exampleForceInterval : Set ℝ := Icc 0 6
theorem exampleForceInterval_def : exampleForceInterval = Icc 0 6 := by rfl
@[simp, grind =] theorem mem_exampleForceInterval_iff {F : ℝ} :
    F ∈ exampleForceInterval ↔ 0 ≤ F ∧ F ≤ 6 := by rfl

/-- Compactness of `exampleForceInterval`. -/
theorem isCompact_exampleForceInterval : IsCompact exampleForceInterval := by
  rw [exampleForceInterval_def]; exact isCompact_Icc

/-- Convexity of `exampleForceInterval`. -/
theorem convex_exampleForceInterval : Convex ℝ exampleForceInterval := by
  rw [exampleForceInterval_def]; exact convex_Icc 0 6

/-- Exact Pontryagin difference `[0, 6] ⊖ [-0.7, 0.7] = [0.7, 5.3]` shrinking the normal contact
force interval `[0, 6]` by the symmetric `±0.7` N uncertainty margin. -/
theorem Icc_zero_six_pontryaginDiff_margin :
    (Icc (0 : ℝ) 6).pontryaginDiff (Icc (-7 / 10) (7 / 10)) = Icc (7 / 10) (53 / 10) := by
  ext x; rw [Set.mem_pontryaginDiff_iff]
  refine ⟨fun h ↦ ?_, fun hx y hy ↦ ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩⟩
  exact ⟨by linarith [(h (-7 / 10) (by norm_num)).1], by linarith [(h (7 / 10) (by norm_num)).2]⟩

/-- Pontryagin tightening identity on `exampleForceInterval`. -/
theorem exampleForceInterval_pontryaginDiff :
    exampleForceInterval.pontryaginDiff (Icc (-7 / 10) (7 / 10)) = Icc (7 / 10) (53 / 10) := by
  rw [exampleForceInterval_def, Icc_zero_six_pontryaginDiff_margin]

end ControllerParameters

/-! ### 4. Non-degenerate 3-DOF robot Gaussian-process MPC joint witness -/

section JointWitness

private lemma mem_exampleStateBox_of_small {x : EuclideanSpace ℝ (Fin 6)}
    (h0 : x 0 ∈ Icc (-1) 1) (h1 : x 1 ∈ Icc (-1) 1) (h2 : x 2 ∈ Icc (-1) 1)
    (h3 : x 3 ∈ Icc (-4 / 100) (4 / 100)) (h4 : x 4 ∈ Icc (-1) 1)
    (h5 : x 5 ∈ Icc (-5 / 100) (3 / 100)) : x ∈ exampleStateBox := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rw [mem_exampleStateBox_iff]
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h2.1], by linarith [h2.2]⟩, h3, h4, h5⟩

private noncomputable def witnessFK (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![whiteboardContactPos + 1 / 100 + q 0, q 1, q 2]

private noncomputable def witnessHfp : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) :=
  robotMotionForceOutput witnessFK (hookeForceOutput 250 (xAxisPenetrationDepth witnessFK))

private noncomputable def witnessInputs : Fin 2 → EuclideanSpace ℝ (Fin 6) :=
  ![0, EuclideanSpace.single 0 1]

private noncomputable def witnessKernel :
    Fin 3 → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) → ℝ :=
  fun _ ↦ squaredExpKernel 1 1

private noncomputable def witnessNoise : Fin 3 → ℝ := fun _ ↦ exampleNoiseStd

private noncomputable def witnessFhat : Fin 3 → Fin 2 → ℝ := fun j k ↦
  if j = 2 then witnessHfp (witnessInputs k) 2 + ![1 / 10, -1 / 10] k
  else witnessHfp (witnessInputs k) j

private noncomputable def witnessHtilde : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) :=
  hybridGPMean witnessHfp (fun _ _ ↦ 0) witnessKernel witnessInputs witnessNoise witnessFhat

private lemma witnessGP_force_bound :
    let gp2 := gpPosteriorMean (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ))
      (squaredExpKernel 1 1) witnessInputs exampleNoiseStd (![1 / 10, -1 / 10])
    (∀ x, |gp2 x| ≤ 3 / 10) ∧ 0 < gp2 0 := by
  intro gp2
  set M := nuggetMatrix (gpGramMatrix (squaredExpKernel 1 1) witnessInputs) (exampleNoiseStd ^ 2)
  set a : ℝ := 1 + exampleNoiseStd ^ 2
  set b : ℝ := Real.exp (-1 / 2)
  have hb_le : b ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp : b = (Real.exp (1 / 2))⁻¹ := by simp only [b, neg_div]; exact Real.exp_neg (1 / 2)
    exact hexp ▸ (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hab : 1 / 3 ≤ a - b := by
    have ha : 1 ≤ a := by dsimp [a]; linarith [sq_nonneg exampleNoiseStd]
    linarith
  have hab_pos : 0 < a - b := by linarith
  have hnorm01 : ‖witnessInputs 0 - witnessInputs 1‖ = 1 := by simp [witnessInputs]
  have hnorm10 : ‖witnessInputs 1 - witnessInputs 0‖ = 1 := by rw [norm_sub_rev]; exact hnorm01
  have hM00 : M 0 0 = a := by
    simp [M, nuggetMatrix_apply, gpGramMatrix_def, squaredExpKernel_self, a]
  have hM11 : M 1 1 = a := by
    simp [M, nuggetMatrix_apply, gpGramMatrix_def, squaredExpKernel_self, a]
  have hM01 : M 0 1 = b := by
    simp [M, nuggetMatrix_apply, gpGramMatrix_def, squaredExpKernel_apply, hnorm01, b, neg_div]
  have hM10 : M 1 0 = b := by
    simp [M, nuggetMatrix_apply, gpGramMatrix_def, squaredExpKernel_apply, hnorm10, b, neg_div]
  have hM_eig : M *ᵥ ((a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10]) = ![(1 / 10 : ℝ), -1 / 10] := by
    ext i; fin_cases i
    · change (M *ᵥ ((a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10])) 0 = 1 / 10
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hM00, hM01]
      field_simp [hab_pos.ne']; ring
    · change (M *ᵥ ((a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10])) 1 = -1 / 10
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hM10, hM11]
      field_simp [hab_pos.ne']; ring
  have hM_unit : IsUnit M := isUnit_nuggetMatrix_gpGramMatrix
    (isCovarianceKernel_squaredExpKernel zero_le_one one_ne_zero) witnessInputs
    exampleNoiseStd_pos.ne'
  have hMinv : M⁻¹ *ᵥ ![(1 / 10 : ℝ), -1 / 10] = (a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10] := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
    calc M⁻¹ *ᵥ ![(1 / 10 : ℝ), -1 / 10]
      _ = M⁻¹ *ᵥ (M *ᵥ ((a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10])) := by rw [hM_eig]
      _ = (M⁻¹ * M) *ᵥ ((a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10]) :=
          Matrix.mulVec_mulVec ((a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10]) M⁻¹ M
      _ = (a - b)⁻¹ • ![(1 / 10 : ℝ), -1 / 10] := by
          rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hgp_eq : ∀ x, gp2 x = (a - b)⁻¹ * (1 / 10) *
      (squaredExpKernel 1 1 (witnessInputs 0) x - squaredExpKernel 1 1 (witnessInputs 1) x) := by
    intro x
    have hsub0 : (![(1 / 10 : ℝ), -1 / 10] - fun _ : Fin 2 ↦ (0 : ℝ)) =
        ![(1 / 10 : ℝ), -1 / 10] := sub_zero _
    change gpPosteriorMean _ _ _ _ _ x = _
    rw [gpPosteriorMean_apply, hsub0]
    change 0 + gpCrossCov (squaredExpKernel 1 1) witnessInputs x ⬝ᵥ
      (M⁻¹ *ᵥ ![(1 / 10 : ℝ), -1 / 10]) = _
    rw [hMinv]
    simp only [gpCrossCov_def, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [hgp_eq x, abs_mul]
    have hc_le : |(a - b)⁻¹ * (1 / 10)| ≤ 3 / 10 := by
      rw [abs_of_pos (by positivity)]
      have hinv : (a - b)⁻¹ ≤ 3 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hab
      linarith
    have hdiff : |squaredExpKernel 1 1 (witnessInputs 0) x -
        squaredExpKernel 1 1 (witnessInputs 1) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [squaredExpKernel_nonneg zero_le_one 1 (witnessInputs 0) x,
          squaredExpKernel_le zero_le_one 1 (witnessInputs 1) x],
        by linarith [squaredExpKernel_le zero_le_one 1 (witnessInputs 0) x,
          squaredExpKernel_nonneg zero_le_one 1 (witnessInputs 1) x]⟩
    nlinarith [abs_nonneg (squaredExpKernel 1 1 (witnessInputs 0) x -
      squaredExpKernel 1 1 (witnessInputs 1) x)]
  · rw [hgp_eq 0]
    have hk0 : squaredExpKernel 1 1 (witnessInputs 0) 0 = 1 := by
      simp [witnessInputs, squaredExpKernel_self]
    have hk1 : squaredExpKernel 1 1 (witnessInputs 1) 0 = b := by
      have hn1 : ‖witnessInputs 1 - (0 : EuclideanSpace ℝ (Fin 6))‖ = 1 := by simp [witnessInputs]
      rw [squaredExpKernel_apply, hn1]; norm_num [b, neg_div]
    rw [hk0, hk1]
    have hpos_diff : 0 < 1 - b := by linarith
    positivity

private lemma witnessHfp_two (x : EuclideanSpace ℝ (Fin 6)) :
    witnessHfp x 2 = 250 * (1 / 100 + x 0) := by
  rw [witnessHfp, robotMotionForceOutput_apply]; dsimp
  rw [hookeForceOutput_apply, xAxisPenetrationDepth_apply]
  dsimp [witnessFK]; rw [robotJointPos_apply]; dsimp; ring

private lemma witnessHtilde_coords (x : EuclideanSpace ℝ (Fin 6)) :
    witnessHtilde x 0 = x 1 ∧ witnessHtilde x 1 = x 2 ∧
      witnessHtilde x 2 = 250 * (1 / 100 + x 0) +
        gpPosteriorMean (fun _ : EuclideanSpace ℝ (Fin 6) ↦ (0 : ℝ))
          (squaredExpKernel 1 1) witnessInputs exampleNoiseStd (![1 / 10, -1 / 10]) x := by
  have hres0 : gpResidualTargets (fun x' ↦ witnessHfp x' 0) witnessInputs (witnessFhat 0) = 0 := by
    ext k; simp [gpResidualTargets_apply, witnessFhat]
  have hres1 : gpResidualTargets (fun x' ↦ witnessHfp x' 1) witnessInputs (witnessFhat 1) = 0 := by
    ext k; simp [gpResidualTargets_apply, witnessFhat]
  have hres2 : gpResidualTargets (fun x' ↦ witnessHfp x' 2) witnessInputs (witnessFhat 2) =
      ![1 / 10, -1 / 10] := by ext k; simp [gpResidualTargets_apply, witnessFhat]
  have hzero : (0 : Fin 2 → ℝ) - (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [witnessHtilde, hybridGPMean_apply, hres0, gpPosteriorMean_apply, hzero]
    simp [witnessHfp, witnessFK]
  · rw [witnessHtilde, hybridGPMean_apply, hres1, gpPosteriorMean_apply, hzero]
    simp [witnessHfp, witnessFK]
  · rw [witnessHtilde, hybridGPMean_apply, hres2, witnessHfp_two x]; rfl

/-- **Non-degenerate 3-DOF robot Gaussian-process path-following MPC joint witness**:
for `nq = 3`, `nx = 6`, `nu = 3`, `ny = 3`, `nz = 2`, `nD = 2` with unit inertia `B = 1`,
Hooke-plus-squared-exponential-GP hybrid output `h_tilde` (`σ = exampleNoiseStd`, nonzero GP force
correction), Appendix B quadratic costs (`exampleQuadraticStageCost`,
`exampleQuadraticTerminalCost`), timing (`Ts = 0.01`, `T = 0.15`), box constraints
(`exampleStateBox`, `exampleInputBox`, `exampleVirtualBox`, `exampleVirtualInputBox`), Pontryagin
tightened output box `Y_tilde = Y_set.pontryaginDiff R_set` (`[0, 6] ⊖ [-0.7, 0.7] = [0.7, 5.3]`
in the normal force channel), and genuine non-equilibrium initial state `(x₀, z₀) ∉ F_pf` with
nonzero path-following error, all standing regularity, GP positive-definiteness, terminal CLF,
receding-horizon feasibility, and asymptotic path-following task specifications hold jointly. -/
theorem exists_joint_robot_gpmpc_witness :
    let f := robotCompensatedDynamics
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let h_fk : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun q ↦ WithLp.toLp 2 ![whiteboardContactPos + 1 / 100 + q 0, q 1, q 2]
    let h_fp : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) :=
      robotMotionForceOutput h_fk (hookeForceOutput 250 (xAxisPenetrationDepth h_fk))
    let xs : Fin 2 → EuclideanSpace ℝ (Fin 6) := ![0, EuclideanSpace.single 0 1]
    let κ : Fin 3 → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) → ℝ :=
      fun _ ↦ squaredExpKernel 1 1
    let σ : Fin 3 → ℝ := fun _ ↦ exampleNoiseStd
    let F_hat : Fin 3 → Fin 2 → ℝ := fun j k ↦
      if j = 2 then h_fp (xs k) 2 + ![1 / 10, -1 / 10] k else h_fp (xs k) j
    let h_tilde := hybridGPMean h_fp (fun _ _ ↦ 0) κ xs σ F_hat
    let Y_set : Set (EuclideanSpace ℝ (Fin 3)) :=
      {y | y 0 ∈ Icc (-1) 1 ∧ y 1 ∈ Icc (-1) 1 ∧ y 2 ∈ exampleForceInterval}
    let R_set : Set (EuclideanSpace ℝ (Fin 3)) :=
      {r | r 0 = 0 ∧ r 1 = 0 ∧ r 2 ∈ Icc (-7 / 10) (7 / 10)}
    let Y_tilde := Y_set.pontryaginDiff R_set
    let r_pf : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun θ ↦ h_tilde (WithLp.toLp 2 ![0, (1 / 10) * θ, 0, 0, 0, 0])
    let F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 2))) :=
      {WithLp.toLp 2 (0, 0)}
    (IsClosedOutputCompactInput exampleStateBox Y_set exampleInputBox ∧
      IsClosedOutputCompactInput exampleStateBox Y_tilde exampleInputBox ∧
      IsCompact exampleStateBox ∧ Convex ℝ exampleStateBox) ∧
    IsRegularSystemDynamics f h_tilde exampleStateBox exampleInputBox ∧
    (Function.Injective xs ∧ (∀ k, xs k ∈ exampleStateBox) ∧
      (∀ j, (gpGramMatrix (κ j) xs).PosDef ∧
        (nuggetMatrix (gpGramMatrix (κ j) xs) ((σ j) ^ 2)).PosDef) ∧
      ContDiff ℝ (⊤ : ℕ∞) h_tilde ∧ h_tilde 0 2 ≠ h_fp 0 2) ∧
    (IsClosed Y_tilde ∧ Convex ℝ Y_tilde ∧ Y_tilde.Nonempty ∧ Y_tilde ⊆ Y_set ∧
      referencePathSet r_pf ⊆ Y_tilde ∧
      ∀ θ ∈ pathParamInterval, ∃ x ∈ exampleStateBox, h_tilde x ∈ Y_tilde ∧ r_pf θ = h_tilde x) ∧
    Dynamics.IsTerminalCLFPair (augmentedDynamics f virtualDoubleIntegrator)
      (augmentedStageCost r_pf virtualPathOutput h_tilde exampleQuadraticStageCost)
      (augmentedTerminalCost exampleQuadraticTerminalCost)
      (augmentedConstraintSet exampleStateBox Y_tilde exampleVirtualBox pathParamInterval
        h_tilde virtualPathOutput)
      (exampleInputBox ×ˢ exampleVirtualInputBox) F_pf exampleSamplingTime ∧
    ∃ (x₀ : EuclideanSpace ℝ (Fin 6)) (z₀ : EuclideanSpace ℝ (Fin 2))
      (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 6)) (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2))
      (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)) (v_seq : ℕ → ℝ → ℝ),
      x₀ ∈ exampleStateBox ∧ z₀ ∈ exampleVirtualBox ∧ WithLp.toLp 2 (x₀, z₀) ∉ F_pf ∧
        pathFollowingError r_pf virtualPathOutput h_tilde x₀ z₀ ≠ 0 ∧
        IsPathFollowingMPCLoop f virtualDoubleIntegrator r_pf virtualPathOutput h_tilde
          exampleQuadraticStageCost exampleQuadraticTerminalCost exampleStateBox exampleInputBox
          Y_tilde exampleVirtualBox exampleVirtualInputBox pathParamInterval F_pf
          exampleSamplingTime exampleHorizon x₀ z₀ x_seq z_seq u_seq v_seq ∧
        IsGlobalSystemTrajectory f x₀
          (Dynamics.sampledDataState exampleSamplingTime x_seq)
          (Dynamics.sampledDataControl exampleSamplingTime u_seq) ∧
        SatisfiesPathFollowingTask h_tilde r_pf exampleStateBox exampleInputBox Y_tilde
          (Dynamics.sampledDataState exampleSamplingTime x_seq)
          (Dynamics.sampledDataControl exampleSamplingTime u_seq)
          (fun t ↦ virtualPathOutput (Dynamics.sampledDataState exampleSamplingTime z_seq t)) ∧
        SatisfiesPathFollowingTask h_tilde r_pf exampleStateBox exampleInputBox Y_set
          (Dynamics.sampledDataState exampleSamplingTime x_seq)
          (Dynamics.sampledDataControl exampleSamplingTime u_seq)
          (fun t ↦ virtualPathOutput (Dynamics.sampledDataState exampleSamplingTime z_seq t)) := by
  intro f h_fk h_fp xs κ σ F_hat h_tilde Y_set R_set Y_tilde r_pf F_pf
  have hY_eq_box : Y_set =
      {y : EuclideanSpace ℝ (Fin 3) | ∀ i, y i ∈ Icc (![-1, -1, 0] i) (![1, 1, 6] i)} := by
    ext y; refine ⟨fun hy i ↦ ?_, fun hy ↦ ⟨hy 0, hy 1, hy 2⟩⟩
    fin_cases i <;> [exact hy.1; exact hy.2.1; exact hy.2.2]
  have hY_closed : IsClosed Y_set := (hY_eq_box ▸ isCompact_euclideanBox _ _).isClosed
  have hY_conv : Convex ℝ Y_set := hY_eq_box ▸ convex_euclideanBox _ _
  have hYtilde_eq : Y_tilde =
      {y : EuclideanSpace ℝ (Fin 3) | y 0 ∈ Icc (-1) 1 ∧ y 1 ∈ Icc (-1) 1 ∧
        y 2 ∈ Icc (7 / 10) (53 / 10)} := by
    ext y; simp only [Y_tilde, Set.mem_pontryaginDiff_iff, Y_set, R_set]
    refine ⟨fun hy ↦ ⟨?_, ?_, ?_⟩, fun ⟨hy0, hy1, hy2⟩ r ⟨hr0, hr1, hr2⟩ ↦ ?_⟩
    · simpa using (hy 0 ⟨rfl, rfl, by norm_num⟩).1
    · simpa using (hy 0 ⟨rfl, rfl, by norm_num⟩).2.1
    · rw [← exampleForceInterval_pontryaginDiff, Set.mem_pontryaginDiff_iff]
      intro w hw; simpa using (hy (WithLp.toLp 2 ![0, 0, w]) ⟨rfl, rfl, hw⟩).2.2
    · refine ⟨by simpa [hr0] using hy0, by simpa [hr1] using hy1, ?_⟩
      have hmem : y 2 ∈ exampleForceInterval.pontryaginDiff (Icc (-7 / 10) (7 / 10)) := by
        rwa [exampleForceInterval_pontryaginDiff]
      simpa using Set.mem_pontryaginDiff_iff.mp hmem (r 2) hr2
  have hYtilde_closed : IsClosed Y_tilde := Set.isClosed_pontryaginDiff R_set hY_closed
  have hYtilde_conv : Convex ℝ Y_tilde := fun a ha b hb u v hu hv huv r hr ↦ by
    have heq : u • a + v • b + r = u • (a + r) + v • (b + r) := by
      calc u • a + v • b + r = u • a + v • b + (u + v) • r := by rw [huv, one_smul]
        _ = u • (a + r) + v • (b + r) := by rw [add_smul, smul_add, smul_add]; abel
    rw [heq]; exact hY_conv (ha r hr) (hb r hr) hu hv huv
  have hYtilde_sub : Y_tilde ⊆ Y_set :=
    Set.pontryaginDiff_subset_self_of_zero_mem ⟨rfl, rfl, by norm_num⟩
  have hX_closed : IsClosed exampleStateBox := isCompact_exampleStateBox.isClosed
  have hcoci : IsClosedOutputCompactInput exampleStateBox Y_set exampleInputBox :=
    isClosedOutputCompactInput_iff.mpr ⟨hX_closed, hY_closed, isCompact_exampleInputBox⟩
  have hxs_inj : Function.Injective xs := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 0) hij; simp [xs] at h0
    · have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 0) hij; simp [xs] at h0
    · rfl
  have hxs_mem : ∀ k, xs k ∈ exampleStateBox := fun k ↦ by
    fin_cases k <;> refine mem_exampleStateBox_of_small ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [xs] <;> norm_num
  have hgp_posDef : ∀ j, (gpGramMatrix (κ j) xs).PosDef ∧
      (nuggetMatrix (gpGramMatrix (κ j) xs) ((σ j) ^ 2)).PosDef := fun j ↦ by
    have hκj : κ j = squaredExpKernel 1 1 := rfl
    have hσj : σ j = exampleNoiseStd := rfl
    rw [hκj, hσj]
    refine ⟨?_, posDef_nuggetMatrix_gpGramMatrix
      (isCovarianceKernel_squaredExpKernel zero_le_one one_ne_zero) xs exampleNoiseStd_pos.ne'⟩
    rw [gpGramMatrix_squaredExpKernel]
    exact posDef_squaredExpGramMatrix hxs_inj zero_lt_one one_ne_zero
  have hhfp_eq : h_fp = witnessHfp := rfl
  have hh_fp_smooth : ∀ k : WithTop ℕ∞, ContDiff ℝ k h_fp := fun k ↦ by
    refine contDiff_piLp' (𝕜 := ℝ) 2 fun i ↦ ?_
    fin_cases i
    · change ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 1)
      exact contDiff_piLp_apply 2 (i := (1 : Fin 6))
    · change ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 2)
      exact contDiff_piLp_apply 2 (i := (2 : Fin 6))
    · change ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 6) ↦ h_fp x 2)
      have heq : (fun x : EuclideanSpace ℝ (Fin 6) ↦ h_fp x 2) =
          fun x ↦ 250 * (1 / 100 + x 0) := funext fun x ↦ hhfp_eq ▸ witnessHfp_two x
      rw [heq]; exact contDiff_const.mul (contDiff_const.add
        (contDiff_piLp_apply 2 (i := (0 : Fin 6))))
  have hh_tilde_smooth : ∀ k : WithTop ℕ∞, ContDiff ℝ k h_tilde := fun k ↦ by
    change ContDiff ℝ k (hybridGPMean h_fp (fun _ _ ↦ 0) κ xs σ F_hat); rw [hybridGPMean_def]
    exact contDiff_piLp' (𝕜 := ℝ) 2 fun j ↦
      ((contDiff_piLp_apply 2 (i := j)).comp (hh_fp_smooth k)).add
        (contDiff_gpPosteriorMean_of_uncurry (σ j) _ contDiff_const
          (contDiff_squaredExpKernel 1 1 k))
  have hsys_reg : IsRegularSystemDynamics f h_tilde exampleStateBox exampleInputBox :=
    isRegularSystemDynamics_iff.mpr
      ⟨isRegularStateDynamics_robotCompensatedDynamics_const 1 exampleStateBox exampleInputBox,
        isRegularOutputMap_of_contDiff exampleStateBox (hh_tilde_smooth 1)⟩
  have hgp_bound := witnessGP_force_bound
  have hht_eq : h_tilde = witnessHtilde := rfl
  have hh_tilde_ne : h_tilde 0 2 ≠ h_fp 0 2 := by
    have hc := (witnessHtilde_coords 0).2.2; simp only [PiLp.zero_apply] at hc
    have hfp0 := witnessHfp_two 0; simp only [PiLp.zero_apply] at hfp0
    rw [hht_eq, hhfp_eq]; linarith [hc, hfp0, hgp_bound.2]
  have hh_tilde_mem_Ytilde : ∀ x : EuclideanSpace ℝ (Fin 6),
      x 0 ∈ Icc (-1 / 500) (1 / 500) → x 1 ∈ Icc (-1) 1 → x 2 ∈ Icc (-1) 1 →
      h_tilde x ∈ Y_tilde := fun x hx0 hx1 hx2 ↦ by
    rw [hYtilde_eq, hht_eq]
    obtain ⟨hc0, hc1, hc2⟩ := witnessHtilde_coords x
    have hb := abs_le.mp (hgp_bound.1 x)
    exact ⟨hc0 ▸ hx1, hc1 ▸ hx2, hc2 ▸ ⟨by linarith [hx0.1, hb.1], by linarith [hx0.2, hb.2]⟩⟩
  have h0_Ytilde : h_tilde 0 ∈ Y_tilde :=
    hh_tilde_mem_Ytilde 0 (by simp; norm_num) (by simp) (by simp)
  have href_realized : ∀ θ ∈ pathParamInterval,
      ∃ x ∈ exampleStateBox, h_tilde x ∈ Y_tilde ∧ r_pf θ = h_tilde x := fun θ hθ ↦ by
    rw [mem_pathParamInterval_iff] at hθ
    let xref : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, (1 / 10) * θ, 0, 0, 0, 0]
    exact ⟨xref, mem_exampleStateBox_of_small (by simp [xref])
      (by simp [xref]; constructor <;> linarith) (by simp [xref])
      (by simp [xref]; norm_num) (by simp [xref]) (by simp [xref]; norm_num),
      hh_tilde_mem_Ytilde xref (by simp [xref]; norm_num)
        (by simp [xref]; constructor <;> linarith) (by simp [xref]), rfl⟩
  have href_sub : referencePathSet r_pf ⊆ Y_tilde := fun _ hy ↦ by
    obtain ⟨θ, hθ, rfl⟩ := mem_referencePathSet_iff.mp hy
    obtain ⟨_, _, hxY, hreq⟩ := href_realized θ hθ; exact hreq ▸ hxY
  set X_aug := augmentedConstraintSet exampleStateBox Y_tilde exampleVirtualBox pathParamInterval
    h_tilde virtualPathOutput
  set U_aug := exampleInputBox ×ˢ exampleVirtualInputBox
  set f_aug := augmentedDynamics f virtualDoubleIntegrator
  set L_aug := augmentedStageCost r_pf virtualPathOutput h_tilde exampleQuadraticStageCost
  set E_aug := augmentedTerminalCost exampleQuadraticTerminalCost
  have h0_Xaug : WithLp.toLp 2 (0, 0) ∈ X_aug :=
    mem_augmentedConstraintSet_iff.mpr
      ⟨mem_exampleStateBox_of_small (by simp) (by simp) (by simp) (by simp; norm_num)
        (by simp) (by simp; norm_num),
        h0_Ytilde, by simp [mem_exampleVirtualBox_iff], by simp [mem_pathParamInterval_iff]⟩
  have h0_Uaug : ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) ∈ U_aug := by
    simp [U_aug, mem_exampleInputBox_iff, mem_exampleVirtualInputBox_iff]
  have hf_aug_zero : f_aug (WithLp.toLp 2 (0, 0)) (0, 0) = 0 := by
    apply WithLp.ofLp_injective; ext i
    · refine Fin.addCases (fun _ ↦ by simp [f_aug, f])
        (fun _ ↦ by simp [f_aug, f, addCases_addNat]) i
    · fin_cases i <;> simp [f_aug]
  have hL_aug_zero : L_aug (WithLp.toLp 2 (0, 0)) (0, 0) = 0 := by
    have hr0 : r_pf 0 = h_tilde 0 := by dsimp [r_pf]; congr 1; ext i; fin_cases i <;> simp
    simp [L_aug, hr0]
  have hE_aug_diff : ContDiff ℝ 1 E_aug := by
    have heq : E_aug = fun xz : WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
        EuclideanSpace ℝ (Fin 2)) ↦ 100 * (xz.ofLp.2 0) ^ 2 := by funext xz; simp [E_aug]
    rw [heq]
    exact contDiff_const.mul (((contDiff_piLp_apply 2 (i := (0 : Fin 2))).comp
      (contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 2))).contDiff)).pow 2)
  have hE_aug_nn : ∀ xz ∈ F_pf, 0 ≤ E_aug xz := fun _ _ ↦ by
    simp only [E_aug, augmentedTerminalCost_apply, exampleQuadraticTerminalCost_apply]; positivity
  have hclf : Dynamics.IsTerminalCLFPair f_aug L_aug E_aug X_aug U_aug F_pf
      exampleSamplingTime := by
    rw [Dynamics.isTerminalCLFPair_iff]
    refine ⟨hE_aug_diff, hE_aug_nn, Set.singleton_subset_iff.mpr h0_Xaug, fun xz hxz ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hxz; subst hxz
    refine ⟨fun _ ↦ WithLp.toLp 2 (0, 0), fun _ ↦ (0, 0), ?_,
      fun _ _ ↦ ⟨Set.mem_singleton _, h0_Uaug⟩, ?_, ?_⟩
    · refine Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) rfl
        continuousOn_const countable_empty (fun τ _ ↦ ?_) continuousOn_const.intervalIntegrable
      rw [hf_aug_zero]; exact hasDerivAt_const τ (WithLp.toLp 2 (0, 0))
    · simp only [hL_aug_zero]; exact intervalIntegrable_const
    · filter_upwards with τ _; rw [hf_aug_zero, map_zero, hL_aug_zero, add_zero]
  set T := exampleHorizon
  set Ts := exampleSamplingTime
  have hT_pos : 0 < T := by norm_num [T]
  let x_init : ℝ → EuclideanSpace ℝ (Fin 6) := fun τ ↦
    WithLp.toLp 2 ![-(1 / 20) * (T - τ) ^ 2, -(1 / 2) * (T - τ) ^ 2, -(1 / 20) * (T - τ) ^ 2,
      (1 / 10) * (T - τ), T - τ, (1 / 10) * (T - τ)]
  let z_init : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
    WithLp.toLp 2 ![-(1 / 2) * (T - τ) ^ 2, T - τ]
  let u_init : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![-1 / 10, -1, -1 / 10]
  let v_init : ℝ → ℝ := fun _ ↦ -1
  let x₀ := x_init 0; let z₀ := z_init 0
  have hx₀_ne : WithLp.toLp 2 (x₀, z₀) ∉ F_pf := by
    intro hmem
    have hz00 := congr_arg (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 2)) ↦
      w.ofLp.2 1) (Set.mem_singleton_iff.mp hmem)
    simp [z₀, z_init, T] at hz00
  have herr₀_ne : pathFollowingError r_pf virtualPathOutput h_tilde x₀ z₀ ≠ 0 := by
    intro herr
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) herr
    have hr1 : r_pf (virtualPathOutput z₀) 1 = 0 := by
      simpa [r_pf, hht_eq] using (witnessHtilde_coords (WithLp.toLp 2
        ![0, (1 / 10) * virtualPathOutput z₀, 0, 0, 0, 0])).2.1
    have hx01 : h_tilde x₀ 1 = -(1 / 20) * T ^ 2 := by
      simpa [hht_eq, x₀, x_init] using (witnessHtilde_coords x₀).2.1
    rw [pathFollowingError_apply, PiLp.sub_apply, PiLp.zero_apply, hr1, hx01] at h1
    norm_num [T] at h1
  have hTsub_cont : Continuous (fun s : ℝ ↦ T - s) := continuous_const.sub continuous_id
  have hd1 : ∀ τ, HasDerivAt (fun s ↦ T - s) (-1) τ := fun τ ↦ by
    simpa using (hasDerivAt_id τ).const_sub T
  have hd2 : ∀ τ, HasDerivAt (fun s ↦ (T - s) ^ 2) (-2 * (T - τ)) τ := fun τ ↦
    ((hd1 τ).pow 2).congr_deriv (by ring)
  have hf_init : ∀ τ, f (x_init τ) (u_init τ) = WithLp.toLp 2
      ![(1 / 10) * (T - τ), T - τ, (1 / 10) * (T - τ), -1 / 10, -1, -1 / 10] := fun τ ↦ by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp only [f, robotCompensatedDynamics_apply, WithLp.ofLp_toLp, Fin.addCases_left,
        robotJointVel_apply]; fin_cases i <;> dsimp [x_init]
    · simp only [f, robotCompensatedDynamics_apply, WithLp.ofLp_toLp, Fin.addCases_right, inv_one,
        Matrix.one_mulVec]; fin_cases i <;> dsimp [u_init]
  have hx_cont : Continuous x_init :=
    (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i <;> dsimp [x_init] <;>
          first | exact continuous_const.mul (hTsub_cont.pow 2) |
            exact continuous_const.mul hTsub_cont | exact hTsub_cont)
  have hx_ac : Dynamics.IsACTrajectoryOn f 0 T x₀ x_init u_init := by
    refine Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) rfl
      hx_cont.continuousOn countable_empty (fun τ _ ↦ ?_) ?_
    · have hpi : HasDerivAt (fun s ↦ (x_init s).ofLp) (f (x_init τ) (u_init τ)).ofLp τ := by
        rw [hf_init τ, hasDerivAt_pi]; intro k; fin_cases k <;> dsimp [x_init]
        · exact ((hd2 τ).const_mul (-(1 / 20 : ℝ))).congr_deriv (by ring)
        · exact ((hd2 τ).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
        · exact ((hd2 τ).const_mul (-(1 / 20 : ℝ))).congr_deriv (by ring)
        · exact ((hd1 τ).const_mul (1 / 10 : ℝ)).congr_deriv (by ring)
        · exact hd1 τ
        · exact ((hd1 τ).const_mul (1 / 10 : ℝ)).congr_deriv (by ring)
      exact (WithLp.linearEquiv 2 ℝ
        (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt τ hpi
    · have hclm : Function.uncurry f = robotCompensatedCLM 1 := rfl
      exact ((hclm ▸ (robotCompensatedCLM 1).continuous).comp
        (hx_cont.prodMk continuous_const)).continuousOn.intervalIntegrable
  have hz_cont : Continuous z_init :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i <;> dsimp [z_init]
        · exact continuous_const.mul (hTsub_cont.pow 2)
        · exact hTsub_cont)
  have hz_ac : Dynamics.IsACTrajectoryOn virtualDoubleIntegrator 0 T z₀ z_init v_init := by
    refine Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) rfl
      hz_cont.continuousOn countable_empty (fun τ _ ↦ ?_) ?_
    · have hpi : HasDerivAt (fun s ↦ (z_init s).ofLp)
          (virtualDoubleIntegrator (z_init τ) (v_init τ)).ofLp τ := by
        rw [virtualDoubleIntegrator_apply, hasDerivAt_pi]; intro k; fin_cases k <;>
          dsimp [z_init, v_init]
        · exact ((hd2 τ).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
        · exact hd1 τ
      exact (WithLp.linearEquiv 2 ℝ
        (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt τ hpi
    · exact ((contDiff_virtualDoubleIntegrator (k := 1)).continuous.comp
        (hz_cont.prodMk continuous_const)).continuousOn.intervalIntegrable
  have hfeas_pf : IsFeasiblePathFollowingOCP f virtualDoubleIntegrator h_tilde virtualPathOutput
      exampleStateBox exampleInputBox Y_tilde exampleVirtualBox exampleVirtualInputBox
      pathParamInterval F_pf T x₀ z₀ x_init z_init u_init v_init := by
    rw [isFeasiblePathFollowingOCP_iff]
    have hbd : ∀ τ ∈ Icc 0 T,
        0 ≤ T - τ ∧ T - τ ≤ 3 / 20 ∧ (T - τ) ^ 2 ≤ 9 / 400 ∧ 0 ≤ (T - τ) ^ 2 := fun τ hτ ↦ by
      have h1 : 0 ≤ T - τ := sub_nonneg.mpr hτ.2
      have h2 : T - τ ≤ 3 / 20 := by simp only [T, exampleHorizon_eq]; linarith [hτ.1]
      exact ⟨h1, h2, by nlinarith, sq_nonneg _⟩
    refine ⟨hx_ac, hz_ac, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, ?_⟩
    · obtain ⟨hτ0, hτT, hsq_le, hsq_nn⟩ := hbd τ hτ
      refine ⟨mem_exampleStateBox_of_small
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩),
        by simp [u_init, mem_exampleInputBox_iff]; norm_num,
        hh_tilde_mem_Ytilde (x_init τ) (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)
          (by dsimp [x_init]; exact ⟨by linarith, by linarith⟩)⟩
    · obtain ⟨hτ0, hτT, hsq_le, hsq_nn⟩ := hbd τ hτ
      exact ⟨by simp only [mem_exampleVirtualBox_iff, z_init, Matrix.cons_val_zero,
                  Matrix.cons_val_one]; exact ⟨⟨by linarith, by linarith⟩, ⟨hτ0, by linarith⟩⟩,
        by simp [v_init, mem_exampleVirtualInputBox_iff]; norm_num,
        by simp only [virtualPathOutput_apply, mem_pathParamInterval_iff, z_init,
             Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩⟩
    · have hxT : x_init T = 0 := by ext i; fin_cases i <;> simp [x_init]
      have hzT : z_init T = 0 := by ext i; fin_cases i <;> simp [z_init]
      rw [hxT, hzT]; exact Set.mem_singleton _
  have hr_cont : Continuous r_pf := (hh_tilde_smooth 1).continuous.comp
    ((WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i <;> dsimp <;>
          first | exact continuous_const | exact continuous_const.mul continuous_id))
  have hl_xz1 : Continuous (fun xz : WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
      EuclideanSpace ℝ (Fin 2)) ↦ xz.ofLp.1) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 2))).continuous
  have hl_xz2 : Continuous (fun xz : WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
      EuclideanSpace ℝ (Fin 2)) ↦ xz.ofLp.2) :=
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 2))).continuous
  have herr_xz_cont : Continuous (fun xz : WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
      EuclideanSpace ℝ (Fin 2)) ↦
      pathFollowingError r_pf virtualPathOutput h_tilde xz.ofLp.1 xz.ofLp.2) := by
    simp only [pathFollowingError_apply]
    exact (hr_cont.comp ((contDiff_virtualPathOutput (k := 1)).continuous.comp hl_xz2)).sub
      ((hh_tilde_smooth 1).continuous.comp hl_xz1)
  have hL_aug_cont : Continuous (Function.uncurry L_aug) := by
    have hec : ∀ i : Fin 3, Continuous (fun p : (WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
        EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        pathFollowingError r_pf virtualPathOutput h_tilde p.1.ofLp.1 p.1.ofLp.2 i) := fun i ↦
      (EuclideanSpace.proj i).continuous.comp (herr_xz_cont.comp continuous_fst)
    have hθc : Continuous (fun p : (WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
        EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        virtualPathOutput p.1.ofLp.2) :=
      (contDiff_virtualPathOutput (k := 1)).continuous.comp (hl_xz2.comp continuous_fst)
    have huc : ∀ i : Fin 3, Continuous (fun p : (WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
        EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ p.2.1 i) := fun i ↦
      (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_snd)
    have hvc : Continuous (fun p : (WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
        EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ p.2.2) :=
      continuous_snd.comp continuous_snd
    have hL_eq : Function.uncurry L_aug = fun p : (WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
        EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        let err := pathFollowingError r_pf virtualPathOutput h_tilde p.1.ofLp.1 p.1.ofLp.2
        9 * 10 ^ 6 * (err 0) ^ 2 + 9 * 10 ^ 6 * (err 1) ^ 2 + 6 * (err 2) ^ 2 +
          100 * (virtualPathOutput p.1.ofLp.2) ^ 2 +
          6 * ((p.2.1 0) ^ 2 + (p.2.1 1) ^ 2 + (p.2.1 2) ^ 2 + p.2.2 ^ 2) := by
      funext ⟨xz, uv⟩; simp [L_aug]
    rw [hL_eq]
    exact (((((continuous_const.mul ((hec 0).pow 2)).add
      (continuous_const.mul ((hec 1).pow 2))).add
      (continuous_const.mul ((hec 2).pow 2))).add
      (continuous_const.mul (hθc.pow 2))).add
      (continuous_const.mul (((((huc 0).pow 2).add ((huc 1).pow 2)).add ((huc 2).pow 2)).add
        (hvc.pow 2))))
  have hfeas_aug : Dynamics.IsFeasibleOCP f_aug X_aug U_aug F_pf T
      (WithLp.toLp 2 (x₀, z₀)) (augmentedTraj x_init z_init) (augmentedInput u_init v_init) :=
    (isFeasiblePathFollowingOCP_iff_augmented f virtualDoubleIntegrator h_tilde virtualPathOutput
      exampleStateBox exampleInputBox Y_tilde exampleVirtualBox exampleVirtualInputBox
      pathParamInterval F_pf T x₀ z₀ x_init z_init u_init v_init).mp hfeas_pf
  have hL₀ : IntervalIntegrable
      (fun τ ↦ L_aug (augmentedTraj x_init z_init τ) (augmentedInput u_init v_init τ))
      volume 0 T := by
    have hac_aug := (isACTrajectoryOn_augmentedDynamics_iff f virtualDoubleIntegrator 0 T x₀ z₀
      x_init z_init u_init v_init).mpr ⟨hx_ac, hz_ac⟩
    have huv_cont : ContinuousOn (augmentedInput u_init v_init) (uIcc 0 T) := by
      rw [augmentedInput_def]; dsimp [u_init, v_init]; exact continuousOn_const
    exact (hL_aug_cont.comp_continuousOn (hac_aug.continuousOn.prodMk huv_cont)).intervalIntegrable
  obtain ⟨xz_seq, uv_seq, _, _, hseq⟩ := Dynamics.exists_isSampledDataMPCSequence_of_feasible
    exampleSamplingTime_pos.le exampleSamplingTime_le_exampleHorizon hclf hfeas_aug hL₀
  let x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 6) := fun k τ ↦ (xz_seq k τ).ofLp.1
  let z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun k τ ↦ (xz_seq k τ).ofLp.2
  let u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun k τ ↦ (uv_seq k τ).1
  let v_seq : ℕ → ℝ → ℝ := fun k τ ↦ (uv_seq k τ).2
  have hxz_eq : (fun k ↦ augmentedTraj (x_seq k) (z_seq k)) = xz_seq := by
    funext k τ; apply WithLp.ofLp_injective; ext <;> simp [x_seq, z_seq]
  have huv_eq : (fun k ↦ augmentedInput (u_seq k) (v_seq k)) = uv_seq := by
    funext k τ; simp [u_seq, v_seq]
  have hloop : IsPathFollowingMPCLoop f virtualDoubleIntegrator r_pf virtualPathOutput h_tilde
      exampleQuadraticStageCost exampleQuadraticTerminalCost exampleStateBox exampleInputBox
      Y_tilde exampleVirtualBox exampleVirtualInputBox pathParamInterval F_pf
      Ts T x₀ z₀ x_seq z_seq u_seq v_seq :=
    (isPathFollowingMPCLoop_iff_augmented f virtualDoubleIntegrator r_pf virtualPathOutput h_tilde
      exampleQuadraticStageCost exampleQuadraticTerminalCost exampleStateBox exampleInputBox
      Y_tilde exampleVirtualBox exampleVirtualInputBox pathParamInterval F_pf Ts T x₀ z₀
      x_seq z_seq u_seq v_seq).mpr (by rwa [hxz_eq, huv_eq])
  have hXaug_comp : IsCompact X_aug := by
    have hprod_comp : IsCompact ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 2))).symm ''
        (exampleStateBox ×ˢ exampleVirtualBox)) :=
      (isCompact_exampleStateBox.prod isCompact_exampleVirtualBox).image
        (WithLp.prodContinuousLinearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 2))).symm.continuous
    have hXaug_closed : IsClosed X_aug := isClosed_augmentedConstraintSet hX_closed hYtilde_closed
      isCompact_exampleVirtualBox.isClosed isClosed_pathParamInterval
      (hh_tilde_smooth 1).continuous.continuousOn
      (contDiff_virtualPathOutput (k := 1)).continuous.continuousOn
    refine hprod_comp.of_isClosed_subset hXaug_closed fun xz hxz ↦ ?_
    rw [mem_augmentedConstraintSet_iff] at hxz
    exact ⟨xz.ofLp, ⟨hxz.1, hxz.2.2.1⟩, rfl⟩
  have hf_aug_cont : Continuous (Function.uncurry f_aug) := by
    have hclm : Function.uncurry f = robotCompensatedCLM 1 := rfl
    have hf_eq : Function.uncurry f_aug = fun p : (WithLp 2 (EuclideanSpace ℝ (Fin 6) ×
        EuclideanSpace ℝ (Fin 2))) × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        WithLp.toLp 2 (f p.1.ofLp.1 p.2.1, virtualDoubleIntegrator p.1.ofLp.2 p.2.2) := by
      funext ⟨xz, uv⟩; simp [f_aug]
    rw [hf_eq]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
      (((hclm ▸ (robotCompensatedCLM 1).continuous).comp
        ((hl_xz1.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((contDiff_virtualDoubleIntegrator (k := 1)).continuous.comp
        ((hl_xz2.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
  let φ_out : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 2)) →
      WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ) := fun xz ↦
    WithLp.toLp 2 (pathFollowingError r_pf virtualPathOutput h_tilde xz.ofLp.1 xz.ofLp.2,
      virtualPathOutput xz.ofLp.2 - pathEndParam)
  have hφ_cont : Continuous φ_out :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).symm.continuous.comp
      (herr_xz_cont.prodMk
        (((contDiff_virtualPathOutput (k := 1)).continuous.comp hl_xz2).sub continuous_const))
  have hφ_lim : Tendsto (fun t ↦ φ_out (Dynamics.sampledDataState Ts xz_seq t)) atTop (𝓝 0) :=
    Dynamics.sampledDataMPC_tendsto_output_zero_of_isCompact exampleSamplingTime_pos
      exampleSamplingTime_le_exampleHorizon hseq hE_aug_nn
      hXaug_comp (isCompact_exampleInputBox.prod isCompact_exampleVirtualInputBox)
      hf_aug_cont.continuousOn hφ_cont.continuousOn isClassKInf_six_sq
      (fun (xz : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 2))) _
          (uv : EuclideanSpace ℝ (Fin 3) × ℝ) _ ↦ by
        simpa [L_aug, φ_out] using exampleQuadraticStageCost_coercive
          (pathFollowingError r_pf virtualPathOutput h_tilde xz.ofLp.1 xz.ofLp.2)
          (virtualPathOutput xz.ofLp.2) uv.1 uv.2)
  have hstate_eq : Dynamics.sampledDataState Ts xz_seq =
      augmentedTraj (Dynamics.sampledDataState Ts x_seq)
        (Dynamics.sampledDataState Ts z_seq) := by
    rw [← hxz_eq, sampledDataState_augmentedTraj]
  have hctrl_eq : Dynamics.sampledDataControl Ts uv_seq =
      augmentedInput (Dynamics.sampledDataControl Ts u_seq)
        (Dynamics.sampledDataControl Ts v_seq) := by
    rw [← huv_eq, sampledDataControl_augmentedInput]
  have htraj_all : ∀ b ≥ (0 : ℝ),
      Dynamics.IsACTrajectoryOn f 0 b x₀ (Dynamics.sampledDataState Ts x_seq)
        (Dynamics.sampledDataControl Ts u_seq) ∧
      Dynamics.IsACTrajectoryOn virtualDoubleIntegrator 0 b z₀
        (Dynamics.sampledDataState Ts z_seq) (Dynamics.sampledDataControl Ts v_seq) := fun b hb ↦ by
    have hac := Dynamics.sampledDataMPC_isACTrajectoryOn exampleSamplingTime_pos
      exampleSamplingTime_le_exampleHorizon hseq hb
    rw [hstate_eq, hctrl_eq] at hac
    exact (isACTrajectoryOn_augmentedDynamics_iff f virtualDoubleIntegrator 0 b x₀ z₀
      (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataState Ts z_seq)
      (Dynamics.sampledDataControl Ts u_seq) (Dynamics.sampledDataControl Ts v_seq)).mp hac
  have hmem_cl : ∀ t ≥ 0,
      Dynamics.sampledDataState Ts xz_seq t ∈ X_aug ∧
        Dynamics.sampledDataControl Ts uv_seq t ∈ U_aug := fun t ht ↦
    Dynamics.sampledDataMPC_mem_constraints exampleSamplingTime_pos
      exampleSamplingTime_le_exampleHorizon hseq ht
  have hφ_lim' : Tendsto (fun t ↦ φ_out (augmentedTraj (Dynamics.sampledDataState Ts x_seq)
      (Dynamics.sampledDataState Ts z_seq) t)) atTop (𝓝 0) := hstate_eq ▸ hφ_lim
  have herr_lim : Tendsto (fun t ↦ h_tilde (Dynamics.sampledDataState Ts x_seq t) -
      r_pf (virtualPathOutput (Dynamics.sampledDataState Ts z_seq t))) atTop (𝓝 0) := by
    rw [← tendsto_pathFollowingError_zero_iff]
    have hfst : Continuous (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ w.ofLp.1) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 3)) ℝ).continuous
    have hcomp := (hfst.tendsto 0).comp hφ_lim'
    simpa only [Function.comp_def, φ_out, augmentedTraj_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_zero, Prod.fst_zero] using hcomp
  have hθ_lim : Tendsto (fun t ↦ virtualPathOutput (Dynamics.sampledDataState Ts z_seq t))
      atTop (𝓝 pathEndParam) := by
    have hsnd : Continuous (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ w.ofLp.2) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 3)) ℝ).continuous
    have hcomp := (hsnd.tendsto 0).comp hφ_lim'
    have hsub : Tendsto (fun t ↦ virtualPathOutput (Dynamics.sampledDataState Ts z_seq t) -
        pathEndParam) atTop (𝓝 0) := by
      simpa only [Function.comp_def, φ_out, augmentedTraj_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Prod.snd_zero] using hcomp
    simpa using hsub.add_const pathEndParam
  have hθ_fwd : ∀ᵐ t, 0 < t →
      0 ≤ deriv (fun s ↦ virtualPathOutput (Dynamics.sampledDataState Ts z_seq s)) t :=
    ae_nonneg_deriv_virtualPathOutput_global (Z_set := exampleVirtualBox)
      (fun b hb ↦ (htraj_all b hb).2)
      (fun t ht ↦ by
        have hm := (hmem_cl t ht).1
        rw [hstate_eq, mem_augmentedConstraintSet_iff, augmentedTraj_apply] at hm
        exact hm.2.2.1)
      (fun _ hw ↦ (mem_exampleVirtualBox_iff.mp hw).2.1)
  have htask_tilde : SatisfiesPathFollowingTask h_tilde r_pf exampleStateBox exampleInputBox
      Y_tilde (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataControl Ts u_seq)
      (fun t ↦ virtualPathOutput (Dynamics.sampledDataState Ts z_seq t)) := by
    rw [satisfiesPathFollowingTask_iff]
    refine ⟨herr_lim, ⟨fun t ht ↦ ?_, hθ_fwd, hθ_lim⟩, fun t ht ↦ ?_⟩
    · have hm := (hmem_cl t ht).1
      rw [hstate_eq, mem_augmentedConstraintSet_iff, augmentedTraj_apply] at hm
      exact hm.2.2.2
    · obtain ⟨hX_m, hU_m⟩ := hmem_cl t ht
      rw [hstate_eq, mem_augmentedConstraintSet_iff, augmentedTraj_apply] at hX_m
      rw [hctrl_eq, augmentedInput_apply, mem_prod] at hU_m
      exact ⟨hX_m.1, hU_m.1, hX_m.2.1⟩
  have htask_orig : SatisfiesPathFollowingTask h_tilde r_pf exampleStateBox exampleInputBox
      Y_set (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataControl Ts u_seq)
      (fun t ↦ virtualPathOutput (Dynamics.sampledDataState Ts z_seq t)) := by
    rw [satisfiesPathFollowingTask_iff] at htask_tilde ⊢
    exact ⟨htask_tilde.1, htask_tilde.2.1, fun t ht ↦
      ⟨(htask_tilde.2.2 t ht).1, (htask_tilde.2.2 t ht).2.1,
        hYtilde_sub (htask_tilde.2.2 t ht).2.2⟩⟩
  have hx₀_mem : x₀ ∈ exampleStateBox :=
    ((isFeasiblePathFollowingOCP_iff.mp hfeas_pf).2.2.1 0 ⟨le_rfl, hT_pos.le⟩).1
  have hz₀_mem : z₀ ∈ exampleVirtualBox :=
    ((isFeasiblePathFollowingOCP_iff.mp hfeas_pf).2.2.2.1 0 ⟨le_rfl, hT_pos.le⟩).1
  exact ⟨⟨hcoci, hcoci.replace_output hYtilde_closed, isCompact_exampleStateBox,
      convex_exampleStateBox⟩,
    hsys_reg,
    ⟨hxs_inj, hxs_mem, hgp_posDef, hh_tilde_smooth (⊤ : ℕ∞), hh_tilde_ne⟩,
    ⟨hYtilde_closed, hYtilde_conv, ⟨h_tilde 0, h0_Ytilde⟩, hYtilde_sub, href_sub, href_realized⟩,
    hclf,
    x₀, z₀, x_seq, z_seq, u_seq, v_seq, hx₀_mem, hz₀_mem, hx₀_ne, herr₀_ne, hloop,
    isGlobalSystemTrajectory_iff.mpr (fun b hb ↦ (htraj_all b hb).1), htask_tilde, htask_orig⟩

end JointWitness

end Papers.arxiv_2303_04569
