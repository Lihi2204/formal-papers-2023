module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear
   Systems in Uncertain Environments via Motion Primitives", arXiv:2303.01631 (v2),
   https://arxiv.org/abs/2303.01631. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Polynomial

/-!
# Discrete-Time Stochastic Dynamics, Motion Primitives, and Trajectory Fitting

This module formalizes the discrete-time stochastic nonlinear control dynamics, closed- and
open-loop motion primitives, least-squares polynomial trajectory fitting, risk-bounded motion
planning objective, and concrete vehicle models (underwater robot and ground vehicle with
feedback-linearizing tracking control) from Han, Jasour, and Williams (`arXiv:2303.01631v2`):

1. **Polynomial nominal trajectories**: `PolyTrajectory`, evaluation `evalPolyTraj`, linearity
   identities, and continuity `continuous_evalPolyTraj`.
2. **Stochastic nonlinear dynamics & motion primitives**: `MotionPrimitive`, open-loop
   specialization `openLoopPrimitive`, finite-horizon rollout `stochasticRollout`, strict
   causality `stochasticRollout_congr`, and direct equivalence `stochasticRollout_eq_stateRollout`
   with `Dynamics.stateRollout`.
3. **Least-squares trajectory fitting & planning objective**: `trajectoryFitLoss`, linearly
   parameterized trajectories `linearParamTraj`, linear evaluation map `trajEvalLinearMap`,
   global minimizer existence `exists_minimizer_trajectoryFitLoss` via orthogonal projection
   `Submodule.starProjection` onto the finite-dimensional evaluation subspace in
   `EuclideanSpace ℝ (Fin T × Fin n)`, the expected cost objective `planningObjective`, and
   chance-constrained plan feasibility `IsRiskBoundedPlan`.
4. **Concrete vehicle models and analytical expectation formulas**:
   - **Underwater robot**: `underwaterStep`, quadratic nominal trajectory `quadNominalTraj`,
     one-step expectations `integral_underwaterStep_zero` and `integral_underwaterStep_one` via
     `IndepFun` multiplication factorization and trigonometric addition formulas, and the
     `Uniform[-0.1, 0.1]` instantiation `integral_underwaterStep_uniform`.
   - **Ground vehicle**: `groundVehicleStep`, feedback-linearizing tracking controller
     `groundVehicleTrackingControl`, closed-loop velocity/heading reduction
     `groundVehicleStep_tracking_closedLoop`, one-step and multi-step expectation theorems, and
     the Gaussian/Beta instantiation `integral_groundVehicleStep_tracking_example2`.

## Main declarations

- `PolyTrajectory`, `evalPolyTraj`, `evalPolyTraj_def`, `evalPolyTraj_apply`,
  `continuous_evalPolyTraj`.
- `MotionPrimitive`, `openLoopPrimitive`, `openLoopPrimitive_def`, `openLoopPrimitive_apply`,
  `stochasticRollout`, `stochasticRollout_def`, `stochasticRollout_zero`,
  `stochasticRollout_succ`, `stochasticRollout_congr`, `stochasticRollout_eq_stateRollout`,
  `stochasticRollout_openLoop_eq_stateRollout`.
- `trajectoryFitLoss`, `trajectoryFitLoss_def`, `trajectoryFitLoss_nonneg`,
  `trajectoryFitLoss_eq_zero_iff`, `linearParamTraj`, `linearParamTraj_def`,
  `linearParamTraj_apply`, `evalPolyTraj_linearParamTraj`, `trajEvalLinearMap`,
  `trajEvalLinearMap_def`, `trajEvalLinearMap_apply`,
  `trajectoryFitLoss_linearParamTraj_eq_norm_sq`, `exists_minimizer_trajectoryFitLoss`.
- `planningObjective`, `planningObjective_def`, `planningObjective_openLoop`,
  `planningObjective_eq_add`, `IsRiskBoundedPlan`, `isRiskBoundedPlan_def`,
  `isRiskBoundedPlan_iff`.
- `underwaterStep`, `underwaterStep_def`, `underwaterStep_zero`, `underwaterStep_one`,
  `quadNominalTraj`, `quadNominalTraj_def`, `quadNominalTraj_zero`, `quadNominalTraj_one`,
  `evalPolyTraj_quadNominalTraj_zero`, `evalPolyTraj_quadNominalTraj_one`,
  `quadNominalTraj_eq_linearParamTraj`, `integral_underwaterStep_zero`,
  `integral_underwaterStep_one`, `integral_underwaterStep_uniform`.
- `groundVehicleStep`, `groundVehicleStep_def`, `groundVehicleStep_zero`,
  `groundVehicleStep_one`, `groundVehicleStep_two`, `groundVehicleStep_three`,
  `groundVehicleTrackingControl`, `groundVehicleTrackingControl_def`,
  `groundVehicleTrackingControl_zero`, `groundVehicleTrackingControl_one`,
  `groundVehicleTrackingPrimitive`, `groundVehicleTrackingPrimitive_def`,
  `groundVehicleTrackingPrimitive_apply`, `groundVehicleStep_tracking_closedLoop`,
  `integral_groundVehicleStep_tracking_closedLoop`, `stochasticRollout_groundVehicle_tracking`,
  `integral_stochasticRollout_groundVehicle_pos`, `integral_groundVehicleStep_tracking_example2`.

## Source correspondence

In `arXiv:2303.01631v2`:
- Section 2 (`sec/problem_definition.tex`), discrete-time stochastic dynamics (Eq. (1), line 3),
  polynomial obstacles (Eq. (2), line 9), and Risk Bounded Motion Planning Problem (Eq. (3),
  lines 21--29): `stochasticRollout`, `planningObjective`, `IsRiskBoundedPlan`.
- Section 3.3 (`sec/method/method_3_motion_prim.tex`), motion primitives and least-squares
  polynomial trajectory fitting: `MotionPrimitive`, `openLoopPrimitive`, `trajectoryFitLoss`,
  `linearParamTraj`, `trajEvalLinearMap`, `exists_minimizer_trajectoryFitLoss`.
- Section 3.4, Example 1 (`sec/method/method_4_tube_construction.tex`, Eq. (15), lines 45--50,
  and Eq. (16), lines 53--59): `underwaterStep`, `quadNominalTraj`, `integral_underwaterStep_zero`,
  `integral_underwaterStep_one`, `integral_underwaterStep_uniform`.
- Section 3.4, Example 2 (`sec/method/method_4_tube_construction.tex`, Eq. (17), lines 67--74):
  `groundVehicleStep`, `groundVehicleTrackingControl`, `groundVehicleTrackingPrimitive`,
  `groundVehicleStep_tracking_closedLoop`, `integral_groundVehicleStep_tracking_closedLoop`,
  `stochasticRollout_groundVehicle_tracking`, `integral_stochasticRollout_groundVehicle_pos`,
  `integral_groundVehicleStep_tracking_example2`.
-/

public section

namespace Papers.arxiv_2303_01631

open MeasureTheory PaperLib ProbabilityTheory Real
open scoped BigOperators

/-! ### 1. Polynomial Nominal Trajectories -/

section PolyTrajectories

/-- An `n`-dimensional polynomial nominal trajectory `t ↦ (p₀(t), ..., p_{n-1}(t))` represented
by `n` univariate real polynomials. -/
@[nolint defsWithUnderscore]
abbrev PolyTrajectory (n : ℕ) : Type := Fin n → Polynomial ℝ

/-- Evaluate an `n`-dimensional polynomial nominal trajectory `traj : PolyTrajectory n` at time
`t : ℝ`, producing a point in `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def evalPolyTraj {n : ℕ} (traj : PolyTrajectory n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (traj i).eval t

/-- Definitional characterization of `evalPolyTraj`. -/
theorem evalPolyTraj_def {n : ℕ} (traj : PolyTrajectory n) (t : ℝ) :
    evalPolyTraj traj t = WithLp.toLp 2 fun i ↦ (traj i).eval t := by rfl

/-- Coordinate evaluation of `evalPolyTraj`. -/
@[simp, grind =]
lemma evalPolyTraj_apply {n : ℕ} (traj : PolyTrajectory n) (t : ℝ) (i : Fin n) :
    evalPolyTraj traj t i = (traj i).eval t := by rfl

/-- Evaluation of the zero polynomial trajectory vanishes identically. -/
@[simp, grind =]
lemma evalPolyTraj_zero {n : ℕ} (t : ℝ) :
    evalPolyTraj (0 : PolyTrajectory n) t = 0 := by
  ext i
  simp

/-- Additivity of `evalPolyTraj` with respect to trajectory addition. -/
@[simp, grind =]
lemma evalPolyTraj_add {n : ℕ} (traj₁ traj₂ : PolyTrajectory n) (t : ℝ) :
    evalPolyTraj (traj₁ + traj₂) t = evalPolyTraj traj₁ t + evalPolyTraj traj₂ t := by
  ext i
  simp

/-- Homogeneity of `evalPolyTraj` with respect to real scalar multiplication. -/
@[simp, grind =]
lemma evalPolyTraj_smul {n : ℕ} (c : ℝ) (traj : PolyTrajectory n) (t : ℝ) :
    evalPolyTraj (c • traj) t = c • evalPolyTraj traj t := by
  ext i
  simp

/-- Continuity of `t ↦ evalPolyTraj traj t` for any polynomial nominal trajectory `traj`. -/
theorem continuous_evalPolyTraj {n : ℕ} (traj : PolyTrajectory n) :
    Continuous (evalPolyTraj traj) := by
  change Continuous fun t ↦ WithLp.toLp 2 fun i ↦ (traj i).eval t
  exact (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp
    (continuous_pi fun i ↦ (traj i).continuous)

end PolyTrajectories

/-! ### 2. Discrete-Time Stochastic Nonlinear Dynamics and Motion Primitives -/

section StochasticDynamics

/-- Discrete-time closed-loop motion primitive of horizon `T` with state dimension `n` and control
dimension `m`: at each time step `k : Fin T`, maps the current state
`x : EuclideanSpace ℝ (Fin n)` to a control input `mp k x : EuclideanSpace ℝ (Fin m)`. -/
@[nolint defsWithUnderscore]
abbrev MotionPrimitive (n m T : ℕ) : Type :=
  Fin T → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)

/-- Open-loop (state-independent) motion primitive determined by a pre-computed control sequence
`u : Fin T → EuclideanSpace ℝ (Fin m)`. -/
@[nolint defsWithUnderscore]
def openLoopPrimitive {n m T : ℕ} (u : Fin T → EuclideanSpace ℝ (Fin m)) :
    MotionPrimitive n m T :=
  fun k _ ↦ u k

/-- Definitional characterization of `openLoopPrimitive`. -/
theorem openLoopPrimitive_def {n m T : ℕ} (u : Fin T → EuclideanSpace ℝ (Fin m)) :
    (openLoopPrimitive u : MotionPrimitive n m T) = fun k _ ↦ u k := by rfl

/-- Pointwise evaluation of `openLoopPrimitive`. -/
@[simp, grind =]
lemma openLoopPrimitive_apply {n m T : ℕ} (u : Fin T → EuclideanSpace ℝ (Fin m))
    (k : Fin T) (x : EuclideanSpace ℝ (Fin n)) :
    openLoopPrimitive u k x = u k := by rfl

/-- Finite-horizon trajectory `k ↦ stochasticRollout f x₀ mp w k` of the discrete-time stochastic
nonlinear system
$$\mathbf{x}_{t+1} = f(\mathbf{x}_t, \mathbf{u}_t(\mathbf{x}_t), \omega_t)$$
starting from initial state `x₀` under motion primitive `mp` and noise realization `w`. -/
@[nolint defsWithUnderscore]
def stochasticRollout {n m T : ℕ} {Ω_w : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T) (w : Fin T → Ω_w) :
    Fin (T + 1) → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ Dynamics.stateRollout
    (fun j x _ ↦ if hj : j < T then f x (mp ⟨j, hj⟩ x) (w ⟨j, hj⟩) else x)
    x₀ (fun _ ↦ ()) k.1

/-- Definitional characterization of `stochasticRollout` via `Dynamics.stateRollout`. -/
theorem stochasticRollout_def {n m T : ℕ} {Ω_w : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T) (w : Fin T → Ω_w) :
    stochasticRollout f x₀ mp w = fun k ↦ Dynamics.stateRollout
      (fun j x _ ↦ if hj : j < T then f x (mp ⟨j, hj⟩ x) (w ⟨j, hj⟩) else x)
      x₀ (fun _ ↦ ()) k.1 := by rfl

/-- At initial step `0`, `stochasticRollout f x₀ mp w 0` equals `x₀`. -/
@[simp, grind =]
lemma stochasticRollout_zero {n m T : ℕ} {Ω_w : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T) (w : Fin T → Ω_w) :
    stochasticRollout f x₀ mp w 0 = x₀ := by rfl

/-- One-step stochastic transition equation for `stochasticRollout`: for `k : Fin T`,
`stochasticRollout f x₀ mp w k.succ = f x_k (mp k x_k) (w k)` where `x_k` is the state at
`k.castSucc`. -/
@[simp, grind =]
lemma stochasticRollout_succ {n m T : ℕ} {Ω_w : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T) (w : Fin T → Ω_w)
    (k : Fin T) :
    stochasticRollout f x₀ mp w k.succ =
      f (stochasticRollout f x₀ mp w k.castSucc)
        (mp k (stochasticRollout f x₀ mp w k.castSucc)) (w k) := by
  change Dynamics.stateRollout
    (fun j x _ ↦ if hj : j < T then f x (mp ⟨j, hj⟩ x) (w ⟨j, hj⟩) else x)
    x₀ (fun _ ↦ ()) (k.1 + 1) = _
  rw [Dynamics.stateRollout_succ]
  split_ifs with h
  · rfl
  · exact False.elim (h k.2)

/-- **Strict causality** of `stochasticRollout`: the rolled-out state at step `k : Fin (T + 1)`
depends only on the motion primitive maps `mp t` and noise realizations `w t` at strictly
earlier steps `t.1 < k.1`. -/
theorem stochasticRollout_congr {n m T : ℕ} {Ω_w : Type*}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {mp₁ mp₂ : MotionPrimitive n m T} {w₁ w₂ : Fin T → Ω_w}
    {k : Fin (T + 1)} (hmp : ∀ t : Fin T, t.1 < k.1 → mp₁ t = mp₂ t)
    (hw : ∀ t : Fin T, t.1 < k.1 → w₁ t = w₂ t) :
    stochasticRollout f x₀ mp₁ w₁ k = stochasticRollout f x₀ mp₂ w₂ k := by
  rw [stochasticRollout_def, stochasticRollout_def]
  refine Dynamics.stateRollout_congr (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  ext x _
  by_cases hjT : j < T
  · simp [hjT, hmp ⟨j, hjT⟩ hj, hw ⟨j, hjT⟩ hj]
  · simp [hjT]

/-- **Equivalence with general discrete-time state rollout**: for any transition law
`F : ℕ → EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)` and input sequence `u : ℕ → U`
matching `fun x ↦ f x (mp k x) (w k)` on `k : Fin T`, `stochasticRollout f x₀ mp w k` coincides
with `Dynamics.stateRollout F x₀ u k.1` for all `k : Fin (T + 1)`. -/
theorem stochasticRollout_eq_stateRollout {n m T : ℕ} {Ω_w U : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T) (w : Fin T → Ω_w)
    (F : ℕ → EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)) (u : ℕ → U)
    (hF : ∀ (k : Fin T) x, F k.1 x (u k.1) = f x (mp k x) (w k))
    (k : Fin (T + 1)) :
    stochasticRollout f x₀ mp w k = Dynamics.stateRollout F x₀ u k.1 := by
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j < T + 1 then stochasticRollout f x₀ mp w ⟨j, hj⟩ else x₀
  have hx0 : xSeq 0 = x₀ := by
    simp [xSeq]
  have hstep : ∀ j < T, xSeq (j + 1) = F j (xSeq j) (u j) := by
    intro j hj
    let jFin : Fin T := ⟨j, hj⟩
    have hj1 : j + 1 < T + 1 := Nat.succ_lt_succ hj
    have hj0 : j < T + 1 := Nat.lt_succ_of_lt hj
    simp only [xSeq, hj1, hj0, ↓reduceDIte]
    change stochasticRollout f x₀ mp w jFin.succ =
      F j (stochasticRollout f x₀ mp w jFin.castSucc) (u j)
    rw [stochasticRollout_succ, ← hF jFin]
  have hle : k.1 ≤ T := Nat.lt_succ_iff.mp k.2
  have heq := Dynamics.eq_stateRollout_of_lt hx0 hstep hle
  have hkLt : k.1 < T + 1 := k.2
  simp only [xSeq, hkLt, ↓reduceDIte] at heq
  exact heq

/-- **Open-loop state rollout equivalence**: under an open-loop control sequence
`u : Fin T → EuclideanSpace ℝ (Fin m)`, `stochasticRollout f x₀ (openLoopPrimitive u) w k`
equals `Dynamics.stateRollout` driven by the paired control-and-noise sequence. -/
theorem stochasticRollout_openLoop_eq_stateRollout {n m T : ℕ} {Ω_w : Type*}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : Fin T → EuclideanSpace ℝ (Fin m)) (w : Fin T → Ω_w)
    (k : Fin (T + 1)) :
    stochasticRollout f x₀ (openLoopPrimitive u) w k =
      Dynamics.stateRollout
        (fun _ x (p : Option (EuclideanSpace ℝ (Fin m) × Ω_w)) ↦
          Option.elim p x fun uw ↦ f x uw.1 uw.2)
        x₀
        (fun j ↦ if hj : j < T then some (u ⟨j, hj⟩, w ⟨j, hj⟩) else none)
        k.1 := by
  refine stochasticRollout_eq_stateRollout f x₀ (openLoopPrimitive u) w _ _ (fun j x ↦ ?_) k
  simp [j.2]

end StochasticDynamics

/-! ### 3. Trajectory Fitting Least-Squares Loss and Planning Objective -/

section TrajectoryFittingAndObjective

/-- Least-squares trajectory fitting loss between the expected rolled-out states
$\mathbb{E}[\mathbf{x}_k]$ and a polynomial nominal trajectory $\bar{\mathbf{x}}(t)$ at
normalized time nodes $t_k = k / T$ for $k = 1, \ldots, T$:
$$\mathcal{L}(\bar{\mathbf{x}}) = \sum_{k=1}^{T}
  \left\|\mathbb{E}[\mathbf{x}_k] - \bar{\mathbf{x}}(k / T)\right\|^2.$$ -/
@[nolint defsWithUnderscore]
noncomputable def trajectoryFitLoss {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (traj : PolyTrajectory n) : ℝ :=
  ∑ k : Fin T,
    ‖(∫ ω, stochasticRollout f (x₀ ω) mp (w ω) k.succ ∂μ) -
      evalPolyTraj traj ((k.1 + 1 : ℝ) / T)‖ ^ 2

/-- Definitional characterization of `trajectoryFitLoss`. -/
theorem trajectoryFitLoss_def {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (traj : PolyTrajectory n) :
    trajectoryFitLoss μ f x₀ mp w traj =
      ∑ k : Fin T,
        ‖(∫ ω, stochasticRollout f (x₀ ω) mp (w ω) k.succ ∂μ) -
          evalPolyTraj traj ((k.1 + 1 : ℝ) / T)‖ ^ 2 := by rfl

/-- Nonnegativity of `trajectoryFitLoss`. -/
theorem trajectoryFitLoss_nonneg {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (traj : PolyTrajectory n) :
    0 ≤ trajectoryFitLoss μ f x₀ mp w traj :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-loss characterization of `trajectoryFitLoss`: the fitting loss vanishes if and only if
the polynomial nominal trajectory interpolates the expected rolled-out state at every node
`(k.1 + 1 : ℝ) / T`. -/
theorem trajectoryFitLoss_eq_zero_iff {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (traj : PolyTrajectory n) :
    trajectoryFitLoss μ f x₀ mp w traj = 0 ↔
      ∀ k : Fin T,
        (∫ ω, stochasticRollout f (x₀ ω) mp (w ω) k.succ ∂μ) =
          evalPolyTraj traj ((k.1 + 1 : ℝ) / T) := by
  rw [trajectoryFitLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := h k (Finset.mem_univ k)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hk
    exact hk
  · rw [h k, sub_self, norm_zero, sq_eq_zero_iff]

/-- Linearly parameterized polynomial nominal trajectory
$$\bar{\mathbf{x}}_\theta(t) = \sum_{j=0}^{p-1} \theta_j \, \phi_j(t)$$
spanned by `p` basis polynomial trajectories `basis : Fin p → PolyTrajectory n` with parameter
vector `θ : EuclideanSpace ℝ (Fin p)`. -/
@[nolint defsWithUnderscore]
noncomputable def linearParamTraj {n p : ℕ} (basis : Fin p → PolyTrajectory n)
    (θ : EuclideanSpace ℝ (Fin p)) : PolyTrajectory n :=
  ∑ j : Fin p, θ j • basis j

/-- Definitional characterization of `linearParamTraj`. -/
theorem linearParamTraj_def {n p : ℕ} (basis : Fin p → PolyTrajectory n)
    (θ : EuclideanSpace ℝ (Fin p)) :
    linearParamTraj basis θ = ∑ j : Fin p, θ j • basis j := by rfl

/-- Coordinate polynomial of `linearParamTraj`. -/
@[simp, grind =]
lemma linearParamTraj_apply {n p : ℕ} (basis : Fin p → PolyTrajectory n)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    linearParamTraj basis θ i = ∑ j : Fin p, θ j • basis j i := by
  simp [linearParamTraj_def]

/-- Zero parameter vector produces the zero polynomial trajectory. -/
@[simp, grind =]
lemma linearParamTraj_zero {n p : ℕ} (basis : Fin p → PolyTrajectory n) :
    linearParamTraj basis 0 = 0 := by
  simp [linearParamTraj_def]

/-- Additivity of `linearParamTraj` in the parameter vector `θ`. -/
@[simp, grind =]
lemma linearParamTraj_add {n p : ℕ} (basis : Fin p → PolyTrajectory n)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) :
    linearParamTraj basis (θ₁ + θ₂) =
      linearParamTraj basis θ₁ + linearParamTraj basis θ₂ := by
  ext i
  simp [add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `linearParamTraj` in the parameter vector `θ`. -/
@[simp, grind =]
lemma linearParamTraj_smul {n p : ℕ} (basis : Fin p → PolyTrajectory n)
    (c : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    linearParamTraj basis (c • θ) = c • linearParamTraj basis θ := by
  ext i
  simp [smul_smul, Finset.smul_sum]

/-- Evaluation of a linearly parameterized polynomial trajectory `linearParamTraj basis θ` at
time `t : ℝ`. -/
theorem evalPolyTraj_linearParamTraj {n p : ℕ} (basis : Fin p → PolyTrajectory n)
    (θ : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    evalPolyTraj (linearParamTraj basis θ) t =
      ∑ j : Fin p, θ j • evalPolyTraj (basis j) t := by
  ext i
  simp [Polynomial.eval_finsetSum]

/-- Linear evaluation operator mapping a parameter vector `θ : EuclideanSpace ℝ (Fin p)` to
the stacked trajectory values `(evalPolyTraj (linearParamTraj basis θ) ((k + 1) / T))_{k, i}`
in `EuclideanSpace ℝ (Fin T × Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def trajEvalLinearMap {n p T : ℕ} (basis : Fin p → PolyTrajectory n) :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin T × Fin n) where
  toFun θ := WithLp.toLp 2 fun kn : Fin T × Fin n ↦
    evalPolyTraj (linearParamTraj basis θ) ((kn.1.1 + 1 : ℝ) / T) kn.2
  map_add' θ₁ θ₂ := by
    ext kn
    simp
  map_smul' c θ := by
    ext kn
    simp

/-- Definitional characterization of `trajEvalLinearMap`. -/
theorem trajEvalLinearMap_def {n p T : ℕ} (basis : Fin p → PolyTrajectory n)
    (θ : EuclideanSpace ℝ (Fin p)) :
    trajEvalLinearMap (T := T) basis θ = WithLp.toLp 2 fun kn : Fin T × Fin n ↦
      evalPolyTraj (linearParamTraj basis θ) ((kn.1.1 + 1 : ℝ) / T) kn.2 := by rfl

/-- Coordinate evaluation of `trajEvalLinearMap`. -/
@[simp, grind =]
lemma trajEvalLinearMap_apply {n p T : ℕ} (basis : Fin p → PolyTrajectory n)
    (θ : EuclideanSpace ℝ (Fin p)) (kn : Fin T × Fin n) :
    trajEvalLinearMap (T := T) basis θ kn =
      evalPolyTraj (linearParamTraj basis θ) ((kn.1.1 + 1 : ℝ) / T) kn.2 := by rfl

private lemma euclideanSpace_norm_sq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = ∑ i : ι, (v i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ) v]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma exists_norm_sq_sub_linearMap_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (A : E₁ →ₗ[ℝ] E₂) (y : E₂) :
    ∃ xStar : E₁, ∀ x : E₁, ‖y - A xStar‖ ^ 2 ≤ ‖y - A x‖ ^ 2 := by
  let K : Submodule ℝ E₂ := LinearMap.range A
  have hFinK : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range A
  have hCompK : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hmem : K.starProjection y ∈ K := Submodule.starProjection_apply_mem K y
  obtain ⟨xStar, hxStar⟩ := (LinearMap.mem_range).mp hmem
  refine ⟨xStar, fun x ↦ ?_⟩
  rw [hxStar]
  have hmin : ‖y - K.starProjection y‖ ≤ ‖y - A x‖ := by
    rw [K.starProjection_minimal y]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      (⟨A x, LinearMap.mem_range_self A x⟩ : K)
  exact sq_le_sq' (by linarith [norm_nonneg (y - K.starProjection y)]) hmin

/-- Euclidean norm-squared identity identifying
`trajectoryFitLoss μ f x₀ mp w (linearParamTraj basis θ)` with the squared distance
`‖y - trajEvalLinearMap basis θ‖ ^ 2` in `EuclideanSpace ℝ (Fin T × Fin n)`. -/
theorem trajectoryFitLoss_linearParamTraj_eq_norm_sq {Ω Ω_w : Type*} [MeasurableSpace Ω]
    {n m p T : ℕ} (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (basis : Fin p → PolyTrajectory n)
    (θ : EuclideanSpace ℝ (Fin p)) :
    trajectoryFitLoss μ f x₀ mp w (linearParamTraj basis θ) =
      ‖(WithLp.toLp 2 fun kn : Fin T × Fin n ↦
          (∫ ω, stochasticRollout f (x₀ ω) mp (w ω) kn.1.succ ∂μ) kn.2) -
        trajEvalLinearMap (T := T) basis θ‖ ^ 2 := by
  rw [euclideanSpace_norm_sq, Fintype.sum_prod_type, trajectoryFitLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [euclideanSpace_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, trajEvalLinearMap_apply]

/-- **Least-squares polynomial trajectory fitting existence**: for any finite basis
`basis : Fin p → PolyTrajectory n`, the trajectory fitting loss
`θ ↦ trajectoryFitLoss μ f x₀ mp w (linearParamTraj basis θ)` attains a global minimum on
`EuclideanSpace ℝ (Fin p)`. -/
theorem exists_minimizer_trajectoryFitLoss {Ω Ω_w : Type*} [MeasurableSpace Ω]
    {n m p T : ℕ} (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w) (basis : Fin p → PolyTrajectory n) :
    ∃ θStar : EuclideanSpace ℝ (Fin p), ∀ θ : EuclideanSpace ℝ (Fin p),
      trajectoryFitLoss μ f x₀ mp w (linearParamTraj basis θStar) ≤
        trajectoryFitLoss μ f x₀ mp w (linearParamTraj basis θ) := by
  let y : EuclideanSpace ℝ (Fin T × Fin n) := WithLp.toLp 2 fun kn : Fin T × Fin n ↦
    (∫ ω, stochasticRollout f (x₀ ω) mp (w ω) kn.1.succ ∂μ) kn.2
  obtain ⟨θStar, hmin⟩ := exists_norm_sq_sub_linearMap_le (trajEvalLinearMap (T := T) basis) y
  refine ⟨θStar, fun θ ↦ ?_⟩
  rw [trajectoryFitLoss_linearParamTraj_eq_norm_sq,
    trajectoryFitLoss_linearParamTraj_eq_norm_sq]
  exact hmin θ

/-- Expected cumulative stage and terminal cost objective in the Risk-Bounded Motion Planning
Problem:
$$J(\mathbf{u}) = \mathbb{E}\left[l_f(\mathbf{x}_T) +
  \sum_{t=0}^{T-1} l(\mathbf{x}_t, \mathbf{u}_t(\mathbf{x}_t), \omega_t)\right].$$ -/
@[nolint defsWithUnderscore]
noncomputable def planningObjective {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w)
    (lf : EuclideanSpace ℝ (Fin n) → ℝ)
    (l : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → ℝ) : ℝ :=
  ∫ ω,
    lf (stochasticRollout f (x₀ ω) mp (w ω) (Fin.last T)) +
      ∑ t : Fin T,
        l (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)
          (mp t (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc))
          (w ω t) ∂μ

/-- Definitional characterization of `planningObjective`. -/
theorem planningObjective_def {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w)
    (lf : EuclideanSpace ℝ (Fin n) → ℝ)
    (l : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → ℝ) :
    planningObjective μ f x₀ mp w lf l =
      ∫ ω,
        lf (stochasticRollout f (x₀ ω) mp (w ω) (Fin.last T)) +
          ∑ t : Fin T,
            l (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)
              (mp t (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc))
              (w ω t) ∂μ := by rfl

/-- Specialization of `planningObjective` to an open-loop control sequence
`u : Fin T → EuclideanSpace ℝ (Fin m)`. -/
theorem planningObjective_openLoop {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (u : Fin T → EuclideanSpace ℝ (Fin m))
    (w : Ω → Fin T → Ω_w)
    (lf : EuclideanSpace ℝ (Fin n) → ℝ)
    (l : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → ℝ) :
    planningObjective μ f x₀ (openLoopPrimitive u) w lf l =
      ∫ ω,
        lf (stochasticRollout f (x₀ ω) (openLoopPrimitive u) (w ω) (Fin.last T)) +
          ∑ t : Fin T,
            l (stochasticRollout f (x₀ ω) (openLoopPrimitive u) (w ω) t.castSucc)
              (u t) (w ω t) ∂μ := by
  simp [planningObjective_def]

/-- Additive decomposition of `planningObjective` into expected terminal cost plus the sum of
expected stage costs under integrability. -/
theorem planningObjective_eq_add {Ω Ω_w : Type*} [MeasurableSpace Ω] {n m T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w)
    (lf : EuclideanSpace ℝ (Fin n) → ℝ)
    (l : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → ℝ)
    (hlf : Integrable (fun ω ↦ lf (stochasticRollout f (x₀ ω) mp (w ω) (Fin.last T))) μ)
    (hl : ∀ t : Fin T, Integrable (fun ω ↦
      l (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)
        (mp t (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)) (w ω t)) μ) :
    planningObjective μ f x₀ mp w lf l =
      (∫ ω, lf (stochasticRollout f (x₀ ω) mp (w ω) (Fin.last T)) ∂μ) +
        ∑ t : Fin T, ∫ ω,
          l (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)
            (mp t (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)) (w ω t) ∂μ := by
  have hSumInt : Integrable (fun ω ↦ ∑ t : Fin T,
      l (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)
        (mp t (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc)) (w ω t)) μ :=
    integrable_finsetSum Finset.univ fun t _ ↦ hl t
  rw [planningObjective_def, integral_add hlf hSumInt,
    integral_finsetSum Finset.univ fun t _ ↦ hl t]

/-- Joint chance-constrained feasibility condition for the Risk-Bounded Motion Planning Problem:
at every step `t : Fin T` and for every uncertain obstacle `i : Fin M` defined by
`obs i (wObs ω t i) t x ≤ 0`, the collision probability is at most `deltaObs`, and the terminal
goal-violation probability `x_T ∉ goal` is at most `deltaGoal`. -/
@[nolint defsWithUnderscore]
def IsRiskBoundedPlan {Ω Ω_w Ω_o : Type*} [MeasurableSpace Ω] {n m M T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w)
    (obs : Fin M → Ω_o → Fin T → EuclideanSpace ℝ (Fin n) → ℝ)
    (wObs : Ω → Fin T → Fin M → Ω_o)
    (goal : Set (EuclideanSpace ℝ (Fin n)))
    (deltaObs deltaGoal : ℝ) : Prop :=
  (∀ (t : Fin T) (i : Fin M),
    μ.real {ω | obs i (wObs ω t i) t (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc) ≤ 0} ≤
      deltaObs) ∧
  μ.real {ω | stochasticRollout f (x₀ ω) mp (w ω) (Fin.last T) ∉ goal} ≤ deltaGoal

/-- Definitional characterization of `IsRiskBoundedPlan`. -/
theorem isRiskBoundedPlan_def {Ω Ω_w Ω_o : Type*} [MeasurableSpace Ω] {n m M T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w)
    (obs : Fin M → Ω_o → Fin T → EuclideanSpace ℝ (Fin n) → ℝ)
    (wObs : Ω → Fin T → Fin M → Ω_o)
    (goal : Set (EuclideanSpace ℝ (Fin n)))
    (deltaObs deltaGoal : ℝ) :
    IsRiskBoundedPlan μ f x₀ mp w obs wObs goal deltaObs deltaGoal =
      ((∀ (t : Fin T) (i : Fin M),
        μ.real {ω | obs i (wObs ω t i) t
          (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc) ≤ 0} ≤ deltaObs) ∧
      μ.real {ω | stochasticRollout f (x₀ ω) mp (w ω) (Fin.last T) ∉ goal} ≤ deltaGoal) := by rfl

/-- Equivalence characterization of `IsRiskBoundedPlan`. -/
@[simp, grind =]
lemma isRiskBoundedPlan_iff {Ω Ω_w Ω_o : Type*} [MeasurableSpace Ω] {n m M T : ℕ}
    (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω_w → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (mp : MotionPrimitive n m T)
    (w : Ω → Fin T → Ω_w)
    (obs : Fin M → Ω_o → Fin T → EuclideanSpace ℝ (Fin n) → ℝ)
    (wObs : Ω → Fin T → Fin M → Ω_o)
    (goal : Set (EuclideanSpace ℝ (Fin n)))
    (deltaObs deltaGoal : ℝ) :
    IsRiskBoundedPlan μ f x₀ mp w obs wObs goal deltaObs deltaGoal ↔
      (∀ (t : Fin T) (i : Fin M),
        μ.real {ω | obs i (wObs ω t i) t
          (stochasticRollout f (x₀ ω) mp (w ω) t.castSucc) ≤ 0} ≤ deltaObs) ∧
      μ.real {ω | stochasticRollout f (x₀ ω) mp (w ω) (Fin.last T) ∉ goal} ≤ deltaGoal :=
  by rfl

end TrajectoryFittingAndObjective

/-! ### 4. Example 1: Underwater Robot Model and Quadratic Nominal Trajectory -/

section UnderwaterRobot

private lemma integral_add_mul_of_indepFun_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[μ] Y)
    (hX : Integrable X μ) (hY : AEStronglyMeasurable Y μ)
    {g : ℝ → ℝ} (hgCont : Continuous g) (hgBound : ∀ z, |g z| ≤ 1) (a : ℝ) :
    Integrable (fun ω ↦ (a + X ω) * g (Y ω)) μ ∧
      (∫ ω, (a + X ω) * g (Y ω) ∂μ) = (a + ∫ ω, X ω ∂μ) * (∫ ω, g (Y ω) ∂μ) := by
  have haX : Integrable (fun ω ↦ a + X ω) μ := (integrable_const a).add hX
  have hgYMeas : AEStronglyMeasurable (fun ω ↦ g (Y ω)) μ :=
    hgCont.comp_aestronglyMeasurable hY
  have hgYInt : Integrable (fun ω ↦ g (Y ω)) μ :=
    Integrable.of_bound hgYMeas 1 (ae_of_all μ fun ω ↦ hgBound (Y ω))
  have hInd : (fun ω ↦ a + X ω) ⟂ᵢ[μ] (fun ω ↦ g (Y ω)) :=
    hXY.comp (measurable_const_add a) hgCont.measurable
  refine ⟨hInd.integrable_mul haX hgYInt, ?_⟩
  rw [hInd.integral_fun_mul_eq_mul_integral haX.aestronglyMeasurable hgYMeas]
  simp [integral_add (integrable_const a) hX]

private lemma integral_add_affine_trig_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X W₁ W₂ : Ω → ℝ} (hInd : W₁ ⟂ᵢ[μ] W₂)
    (hX : Integrable X μ) (hW₁ : Integrable W₁ μ) (hW₂ : AEStronglyMeasurable W₂ μ)
    (a c₁ c₂ : ℝ) :
    (∫ ω, X ω + c₁ * ((a + W₁ ω) * Real.cos (W₂ ω)) +
        c₂ * ((a + W₁ ω) * Real.sin (W₂ ω)) ∂μ) =
      (∫ ω, X ω ∂μ) + (a + ∫ ω, W₁ ω ∂μ) *
        (c₁ * (∫ ω, Real.cos (W₂ ω) ∂μ) + c₂ * (∫ ω, Real.sin (W₂ ω) ∂μ)) := by
  have hCos := integral_add_mul_of_indepFun_of_abs_le μ hInd hW₁ hW₂
    Real.continuous_cos Real.abs_cos_le_one a
  have hSin := integral_add_mul_of_indepFun_of_abs_le μ hInd hW₁ hW₂
    Real.continuous_sin Real.abs_sin_le_one a
  have hAdd : Integrable (fun ω ↦ X ω + c₁ * ((a + W₁ ω) * Real.cos (W₂ ω))) μ :=
    hX.add (hCos.1.const_mul c₁)
  rw [integral_add hAdd (hSin.1.const_mul c₂), integral_add hX (hCos.1.const_mul c₁),
    integral_const_mul, integral_const_mul, hCos.2, hSin.2]
  ring

/-- One-step discrete-time stochastic transition of the 2D underwater robot model:
$$x_{t+1} = x_t + \Delta T (v_t + \omega_{v,t}) \cos(\theta_t + \omega_{\theta,t}), \qquad
  y_{t+1} = y_t + \Delta T (v_t + \omega_{v,t}) \sin(\theta_t + \omega_{\theta,t}),$$
where `(x 0, x 1) = (x_t, y_t)` is the 2D position, `(u 0, u 1) = (v_t, θ_t)` is the velocity
and heading command, and `(w 0, w 1) = (ω_{v,t}, ω_{\theta,t})` is the velocity and angle noise. -/
@[nolint defsWithUnderscore]
noncomputable def underwaterStep (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    x 0 + dt * (u 0 + w 0) * Real.cos (u 1 + w 1),
    x 1 + dt * (u 0 + w 0) * Real.sin (u 1 + w 1)
  ]

/-- Definitional characterization of `underwaterStep`. -/
theorem underwaterStep_def (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    underwaterStep dt x u w = WithLp.toLp 2 ![
      x 0 + dt * (u 0 + w 0) * Real.cos (u 1 + w 1),
      x 1 + dt * (u 0 + w 0) * Real.sin (u 1 + w 1)
    ] := by rfl

/-- First coordinate (`x`) update of `underwaterStep`. -/
@[simp, grind =]
lemma underwaterStep_zero (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    underwaterStep dt x u w 0 = x 0 + dt * (u 0 + w 0) * Real.cos (u 1 + w 1) := by rfl

/-- Second coordinate (`y`) update of `underwaterStep`. -/
@[simp, grind =]
lemma underwaterStep_one (dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    underwaterStep dt x u w 1 = x 1 + dt * (u 0 + w 0) * Real.sin (u 1 + w 1) := by rfl

/-- Quadratic nominal trajectory family in 2D:
$$x(t) = \theta_1 t, \qquad y(t) = \theta_2 x(t)^2 = \theta_2 (\theta_1 t)^2.$$ -/
@[nolint defsWithUnderscore]
noncomputable def quadNominalTraj (θ₁ θ₂ : ℝ) : PolyTrajectory 2 :=
  ![Polynomial.C θ₁ * Polynomial.X, Polynomial.C θ₂ * (Polynomial.C θ₁ * Polynomial.X) ^ 2]

/-- Definitional characterization of `quadNominalTraj`. -/
theorem quadNominalTraj_def (θ₁ θ₂ : ℝ) :
    quadNominalTraj θ₁ θ₂ =
      ![Polynomial.C θ₁ * Polynomial.X, Polynomial.C θ₂ * (Polynomial.C θ₁ * Polynomial.X) ^ 2] :=
  by rfl

/-- First coordinate polynomial of `quadNominalTraj`. -/
@[simp, grind =]
lemma quadNominalTraj_zero (θ₁ θ₂ : ℝ) :
    quadNominalTraj θ₁ θ₂ 0 = Polynomial.C θ₁ * Polynomial.X := by rfl

/-- Second coordinate polynomial of `quadNominalTraj`. -/
@[simp, grind =]
lemma quadNominalTraj_one (θ₁ θ₂ : ℝ) :
    quadNominalTraj θ₁ θ₂ 1 = Polynomial.C θ₂ * (Polynomial.C θ₁ * Polynomial.X) ^ 2 := by rfl

/-- First coordinate evaluation `x(t) = θ₁ * t` of `quadNominalTraj`. -/
theorem evalPolyTraj_quadNominalTraj_zero (θ₁ θ₂ t : ℝ) :
    evalPolyTraj (quadNominalTraj θ₁ θ₂) t 0 = θ₁ * t := by
  simp

/-- Second coordinate evaluation `y(t) = θ₂ * (θ₁ * t) ^ 2` of `quadNominalTraj`. -/
theorem evalPolyTraj_quadNominalTraj_one (θ₁ θ₂ t : ℝ) :
    evalPolyTraj (quadNominalTraj θ₁ θ₂) t 1 = θ₂ * (θ₁ * t) ^ 2 := by
  simp

/-- Representation of `quadNominalTraj θ₁ θ₂` as a linear combination of the two canonical
monomial trajectories `t ↦ (t, 0)` and `t ↦ (0, t^2)`. -/
theorem quadNominalTraj_eq_linearParamTraj (θ₁ θ₂ : ℝ) :
    quadNominalTraj θ₁ θ₂ =
      linearParamTraj ![![Polynomial.X, 0], ![0, Polynomial.X ^ 2]] !₂[θ₁, θ₂ * θ₁ ^ 2] := by
  funext i
  fin_cases i <;> dsimp
  · simp [Fin.sum_univ_two, Polynomial.smul_eq_C_mul]
  · simp only [quadNominalTraj_one, linearParamTraj_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.smul_eq_C_mul, map_mul, map_pow]
    ring

/-- **Exact one-step `x`-position expectation** for `underwaterStep` under independent noise
components `w 0` (`ω_v`) and `w 1` (`ω_θ`), obtained via trigonometric addition expansion of
`cos(u 1 + w 1)` and factorization of independent expectations. -/
theorem integral_underwaterStep_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (dt : ℝ) (x u : EuclideanSpace ℝ (Fin 2))
    (w : Ω → EuclideanSpace ℝ (Fin 2))
    (hwIndep : IndepFun (fun ω ↦ w ω 0) (fun ω ↦ w ω 1) μ)
    (hw0 : Integrable (fun ω ↦ w ω 0) μ)
    (hw1 : AEStronglyMeasurable (fun ω ↦ w ω 1) μ) :
    (∫ ω, underwaterStep dt x u (w ω) 0 ∂μ) =
      x 0 + dt * (u 0 + ∫ ω, w ω 0 ∂μ) *
        (Real.cos (u 1) * (∫ ω, Real.cos (w ω 1) ∂μ) -
          Real.sin (u 1) * (∫ ω, Real.sin (w ω 1) ∂μ)) := by
  have hDecomp : (fun ω ↦ underwaterStep dt x u (w ω) 0) = fun ω ↦
      x 0 + (dt * Real.cos (u 1)) * ((u 0 + w ω 0) * Real.cos (w ω 1)) +
        (-(dt * Real.sin (u 1))) * ((u 0 + w ω 0) * Real.sin (w ω 1)) := by
    ext ω
    rw [underwaterStep_zero, Real.cos_add]
    ring
  rw [hDecomp, integral_add_affine_trig_of_indepFun μ hwIndep (integrable_const (x 0)) hw0 hw1
    (u 0) (dt * Real.cos (u 1)) (-(dt * Real.sin (u 1))),
    integral_const, probReal_univ, one_smul]
  ring

/-- **Exact one-step `y`-position expectation** for `underwaterStep` under independent noise
components `w 0` (`ω_v`) and `w 1` (`ω_θ`), obtained via trigonometric addition expansion of
`sin(u 1 + w 1)` and factorization of independent expectations. -/
theorem integral_underwaterStep_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (dt : ℝ) (x u : EuclideanSpace ℝ (Fin 2))
    (w : Ω → EuclideanSpace ℝ (Fin 2))
    (hwIndep : IndepFun (fun ω ↦ w ω 0) (fun ω ↦ w ω 1) μ)
    (hw0 : Integrable (fun ω ↦ w ω 0) μ)
    (hw1 : AEStronglyMeasurable (fun ω ↦ w ω 1) μ) :
    (∫ ω, underwaterStep dt x u (w ω) 1 ∂μ) =
      x 1 + dt * (u 0 + ∫ ω, w ω 0 ∂μ) *
        (Real.sin (u 1) * (∫ ω, Real.cos (w ω 1) ∂μ) +
          Real.cos (u 1) * (∫ ω, Real.sin (w ω 1) ∂μ)) := by
  have hDecomp : (fun ω ↦ underwaterStep dt x u (w ω) 1) = fun ω ↦
      x 1 + (dt * Real.sin (u 1)) * ((u 0 + w ω 0) * Real.cos (w ω 1)) +
        (dt * Real.cos (u 1)) * ((u 0 + w ω 0) * Real.sin (w ω 1)) := by
    ext ω
    rw [underwaterStep_one, Real.sin_add]
    ring
  rw [hDecomp, integral_add_affine_trig_of_indepFun μ hwIndep (integrable_const (x 1)) hw0 hw1
    (u 0) (dt * Real.sin (u 1)) (dt * Real.cos (u 1)),
    integral_const, probReal_univ, one_smul]
  ring

private lemma integral_comp_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Z : Ω → ℝ} {a b : ℝ} (hab : a < b) (hu : pdf.IsUniform Z (Set.Icc a b) μ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ ω, g (Z ω) ∂μ) = (b - a)⁻¹ * ∫ z in a..b, g z := by
  have hMap : μ.map Z = ProbabilityTheory.cond volume (Set.Icc a b) := hu.map_eq
  rw [← integral_map hu.aemeasurable hg.aestronglyMeasurable, hMap,
    ProbabilityTheory.cond, integral_smul_measure]
  simp only [smul_eq_mul, Real.volume_Icc]
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab.le]

/-- **Underwater robot Example 1 analytical expectation**: with discrete step `dt = 0.1` and
independent noise components `w 0, w 1` uniformly distributed on `[-0.1, 0.1]`, the one-step
expected position updates reduce in closed form to
$$\mathbb{E}[x_{t+1}] = x_t + 0.1\, v_t \cos(\theta_t) \frac{\sin(0.1)}{0.1}, \qquad
  \mathbb{E}[y_{t+1}] = y_t + 0.1\, v_t \sin(\theta_t) \frac{\sin(0.1)}{0.1}.$$ -/
theorem integral_underwaterStep_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x u : EuclideanSpace ℝ (Fin 2))
    (w : Ω → EuclideanSpace ℝ (Fin 2))
    (hwIndep : IndepFun (fun ω ↦ w ω 0) (fun ω ↦ w ω 1) μ)
    (hw0Unif : pdf.IsUniform (fun ω ↦ w ω 0) (Set.Icc (-1 / 10 : ℝ) (1 / 10)) μ)
    (hw1Unif : pdf.IsUniform (fun ω ↦ w ω 1) (Set.Icc (-1 / 10 : ℝ) (1 / 10)) μ) :
    (∫ ω, underwaterStep (1 / 10) x u (w ω) 0 ∂μ) =
      x 0 + (1 / 10 : ℝ) * u 0 * Real.cos (u 1) * (Real.sin (1 / 10) / (1 / 10)) ∧
    (∫ ω, underwaterStep (1 / 10) x u (w ω) 1 ∂μ) =
      x 1 + (1 / 10 : ℝ) * u 0 * Real.sin (u 1) * (Real.sin (1 / 10) / (1 / 10)) := by
  have hab : (-1 / 10 : ℝ) < 1 / 10 := by norm_num
  have hw0Int : Integrable (fun ω ↦ w ω 0) μ := by
    have hVolPos : (0 : ℝ) < 1 / 10 - (-1 / 10) := by norm_num
    have hVolNe : volume (Set.Icc (-1 / 10 : ℝ) (1 / 10)) ≠ 0 := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_zero_iff.mpr hVolPos
    have hMapInt : Integrable (fun z : ℝ ↦ z) (μ.map (fun ω ↦ w ω 0)) := by
      rw [hw0Unif.map_eq, ProbabilityTheory.cond]
      exact (continuousOn_id.integrableOn_Icc).smul_measure (ENNReal.inv_ne_top.mpr hVolNe)
    exact hMapInt.comp_aemeasurable hw0Unif.aemeasurable
  have hw1Meas : AEStronglyMeasurable (fun ω ↦ w ω 1) μ :=
    hw1Unif.aemeasurable.aestronglyMeasurable
  have hEw0 : (∫ ω, w ω 0 ∂μ) = 0 := by
    have hId := integral_comp_isUniform_Icc μ hab hw0Unif continuous_id
    simp only [id_eq, integral_id] at hId
    rw [hId]
    norm_num
  have hESin : (∫ ω, Real.sin (w ω 1) ∂μ) = 0 := by
    rw [integral_comp_isUniform_Icc μ hab hw1Unif Real.continuous_sin, integral_sin]
    have hNeg : (-1 / 10 : ℝ) = -(1 / 10) := by ring
    rw [hNeg, Real.cos_neg]
    ring
  have hECos : (∫ ω, Real.cos (w ω 1) ∂μ) = Real.sin (1 / 10) / (1 / 10) := by
    rw [integral_comp_isUniform_Icc μ hab hw1Unif Real.continuous_cos, integral_cos]
    have hNeg : (-1 / 10 : ℝ) = -(1 / 10) := by ring
    rw [hNeg, Real.sin_neg]
    ring
  refine ⟨?_, ?_⟩
  · rw [integral_underwaterStep_zero μ (1 / 10) x u w hwIndep hw0Int hw1Meas,
      hEw0, hESin, hECos]
    ring
  · rw [integral_underwaterStep_one μ (1 / 10) x u w hwIndep hw0Int hw1Meas,
      hEw0, hESin, hECos]
    ring

end UnderwaterRobot

/-! ### 5. Example 2: Ground Vehicle Model and Tracking Controller -/

section GroundVehicle

/-- One-step discrete-time stochastic transition of the 4-state ground vehicle model:
$$\begin{aligned}
  x_{t+1} &= x_t + \Delta T v_t \cos(\theta_t), &
  y_{t+1} &= y_t + \Delta T v_t \sin(\theta_t), \\
  v_{t+1} &= v_t + \Delta T (a_t + \omega_{v,t}), &
  \theta_{t+1} &= \theta_t + \Delta T (u_t + \omega_{\theta,t}),
\end{aligned}$$
where `(x 0, x 1, x 2, x 3) = (x_t, y_t, v_t, θ_t)` is the 4D state, `(u 0, u 1) = (a_t, u_t)` is
the acceleration and steering-rate command, and `(w 0, w 1) = (ω_{v,t}, ω_{\theta,t})` is the
velocity and heading noise. -/
@[nolint defsWithUnderscore]
noncomputable def groundVehicleStep (dt : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    x 0 + dt * x 2 * Real.cos (x 3),
    x 1 + dt * x 2 * Real.sin (x 3),
    x 2 + dt * (u 0 + w 0),
    x 3 + dt * (u 1 + w 1)
  ]

/-- Definitional characterization of `groundVehicleStep`. -/
theorem groundVehicleStep_def (dt : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    groundVehicleStep dt x u w = WithLp.toLp 2 ![
      x 0 + dt * x 2 * Real.cos (x 3),
      x 1 + dt * x 2 * Real.sin (x 3),
      x 2 + dt * (u 0 + w 0),
      x 3 + dt * (u 1 + w 1)
    ] := by rfl

/-- First coordinate (`x`) update of `groundVehicleStep`. -/
@[simp, grind =]
lemma groundVehicleStep_zero (dt : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    groundVehicleStep dt x u w 0 = x 0 + dt * x 2 * Real.cos (x 3) := by rfl

/-- Second coordinate (`y`) update of `groundVehicleStep`. -/
@[simp, grind =]
lemma groundVehicleStep_one (dt : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    groundVehicleStep dt x u w 1 = x 1 + dt * x 2 * Real.sin (x 3) := by rfl

/-- Third coordinate (`v`) update of `groundVehicleStep`. -/
@[simp, grind =]
lemma groundVehicleStep_two (dt : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    groundVehicleStep dt x u w 2 = x 2 + dt * (u 0 + w 0) := by rfl

/-- Fourth coordinate (`θ`) update of `groundVehicleStep`. -/
@[simp, grind =]
lemma groundVehicleStep_three (dt : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    groundVehicleStep dt x u w 3 = x 3 + dt * (u 1 + w 1) := by rfl

/-- State-dependent feedback-linearizing tracking controller for the ground vehicle model:
$$a_t = \frac{\bar{v} - v_t}{\Delta T}, \qquad u_t = \frac{\bar{\theta} - \theta_t}{\Delta T},$$
tracking target nominal velocity `vNom` and target nominal heading `θNom` over step `dt`. -/
@[nolint defsWithUnderscore]
noncomputable def groundVehicleTrackingControl (dt vNom θNom : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(vNom - x 2) / dt, (θNom - x 3) / dt]

/-- Definitional characterization of `groundVehicleTrackingControl`. -/
theorem groundVehicleTrackingControl_def (dt vNom θNom : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    groundVehicleTrackingControl dt vNom θNom x =
      WithLp.toLp 2 ![(vNom - x 2) / dt, (θNom - x 3) / dt] := by rfl

/-- First coordinate (`a`) of `groundVehicleTrackingControl`. -/
@[simp, grind =]
lemma groundVehicleTrackingControl_zero (dt vNom θNom : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    groundVehicleTrackingControl dt vNom θNom x 0 = (vNom - x 2) / dt := by rfl

/-- Second coordinate (`u`) of `groundVehicleTrackingControl`. -/
@[simp, grind =]
lemma groundVehicleTrackingControl_one (dt vNom θNom : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    groundVehicleTrackingControl dt vNom θNom x 1 = (θNom - x 3) / dt := by rfl

/-- Closed-loop motion primitive on `EuclideanSpace ℝ (Fin 4)` tracking nominal velocity and
heading sequences `vNom θNom : Fin T → ℝ` over step size `dt`. -/
@[nolint defsWithUnderscore]
noncomputable def groundVehicleTrackingPrimitive {T : ℕ} (dt : ℝ)
    (vNom θNom : Fin T → ℝ) : MotionPrimitive 4 2 T :=
  fun k x ↦ groundVehicleTrackingControl dt (vNom k) (θNom k) x

/-- Definitional characterization of `groundVehicleTrackingPrimitive`. -/
theorem groundVehicleTrackingPrimitive_def {T : ℕ} (dt : ℝ) (vNom θNom : Fin T → ℝ) :
    groundVehicleTrackingPrimitive dt vNom θNom =
      fun k x ↦ groundVehicleTrackingControl dt (vNom k) (θNom k) x := by rfl

/-- Pointwise evaluation of `groundVehicleTrackingPrimitive`. -/
@[simp, grind =]
lemma groundVehicleTrackingPrimitive_apply {T : ℕ} (dt : ℝ) (vNom θNom : Fin T → ℝ)
    (k : Fin T) (x : EuclideanSpace ℝ (Fin 4)) :
    groundVehicleTrackingPrimitive dt vNom θNom k x =
      groundVehicleTrackingControl dt (vNom k) (θNom k) x := by rfl

/-- **Closed-loop tracking reduction** for the ground vehicle model: when `dt ≠ 0`, applying
`groundVehicleTrackingControl dt vNom θNom x` cancels `x 2` (`v_t`) and `x 3` (`θ_t`),
reducing the velocity and heading updates to
$$v_{t+1} = \bar{v} + \Delta T \omega_v, \qquad
  \theta_{t+1} = \bar{\theta} + \Delta T \omega_\theta.$$ -/
theorem groundVehicleStep_tracking_closedLoop {dt : ℝ} (hdt : dt ≠ 0)
    (vNom θNom : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 2)) :
    groundVehicleStep dt x (groundVehicleTrackingControl dt vNom θNom x) w =
      WithLp.toLp 2 ![
        x 0 + dt * x 2 * Real.cos (x 3),
        x 1 + dt * x 2 * Real.sin (x 3),
        vNom + dt * w 0,
        θNom + dt * w 1
      ] := by
  ext i
  fin_cases i
  · simp
  · simp
  · change groundVehicleStep dt x (groundVehicleTrackingControl dt vNom θNom x) w 2 =
      vNom + dt * w 0
    rw [groundVehicleStep_two, groundVehicleTrackingControl_zero, mul_add,
      mul_div_cancel₀ _ hdt]
    ring
  · change groundVehicleStep dt x (groundVehicleTrackingControl dt vNom θNom x) w 3 =
      θNom + dt * w 1
    rw [groundVehicleStep_three, groundVehicleTrackingControl_one, mul_add,
      mul_div_cancel₀ _ hdt]
    ring

/-- **One-step closed-loop tracking expectation**: for `dt ≠ 0` and integrable noise components
`w 0, w 1`, the expected next velocity and heading under `groundVehicleTrackingControl` are
$$\mathbb{E}[v_{t+1}] = \bar{v} + \Delta T \mathbb{E}[\omega_v], \qquad
  \mathbb{E}[\theta_{t+1}] = \bar{\theta} + \Delta T \mathbb{E}[\omega_\theta].$$ -/
theorem integral_groundVehicleStep_tracking_closedLoop {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {dt : ℝ} (hdt : dt ≠ 0)
    (vNom θNom : ℝ) (x : Ω → EuclideanSpace ℝ (Fin 4))
    (w : Ω → EuclideanSpace ℝ (Fin 2))
    (hw0 : Integrable (fun ω ↦ w ω 0) μ) (hw1 : Integrable (fun ω ↦ w ω 1) μ) :
    (∫ ω, groundVehicleStep dt (x ω)
        (groundVehicleTrackingControl dt vNom θNom (x ω)) (w ω) 2 ∂μ) =
      vNom + dt * (∫ ω, w ω 0 ∂μ) ∧
    (∫ ω, groundVehicleStep dt (x ω)
        (groundVehicleTrackingControl dt vNom θNom (x ω)) (w ω) 3 ∂μ) =
      θNom + dt * (∫ ω, w ω 1 ∂μ) := by
  have hvEq : (fun ω ↦ groundVehicleStep dt (x ω)
      (groundVehicleTrackingControl dt vNom θNom (x ω)) (w ω) 2) =
      fun ω ↦ vNom + dt * w ω 0 := by
    ext ω
    rw [groundVehicleStep_tracking_closedLoop hdt]
    rfl
  have hθEq : (fun ω ↦ groundVehicleStep dt (x ω)
      (groundVehicleTrackingControl dt vNom θNom (x ω)) (w ω) 3) =
      fun ω ↦ θNom + dt * w ω 1 := by
    ext ω
    rw [groundVehicleStep_tracking_closedLoop hdt]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hvEq, integral_add (integrable_const vNom) (hw0.const_mul dt),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  · rw [hθEq, integral_add (integrable_const θNom) (hw1.const_mul dt),
      integral_const, probReal_univ, one_smul, integral_const_mul]

/-- **Multi-step closed-loop velocity and heading decoupling**: along `stochasticRollout` of
`groundVehicleStep dt` (`dt ≠ 0`) under `groundVehicleTrackingPrimitive dt vNom θNom`, the
velocity and heading at every step `k.succ` depend only on `(vNom k, θNom k)` and the step
noise `w k`:
$$v_{k+1} = \bar{v}_k + \Delta T \omega_{v,k}, \qquad
  \theta_{k+1} = \bar{\theta}_k + \Delta T \omega_{\theta,k}.$$ -/
theorem stochasticRollout_groundVehicle_tracking {T : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (vNom θNom : Fin T → ℝ)
    (w : Fin T → EuclideanSpace ℝ (Fin 2)) (k : Fin T) :
    stochasticRollout (groundVehicleStep dt) x₀
        (groundVehicleTrackingPrimitive dt vNom θNom) w k.succ 2 =
      vNom k + dt * w k 0 ∧
    stochasticRollout (groundVehicleStep dt) x₀
        (groundVehicleTrackingPrimitive dt vNom θNom) w k.succ 3 =
      θNom k + dt * w k 1 := by
  rw [stochasticRollout_succ, groundVehicleTrackingPrimitive_apply,
    groundVehicleStep_tracking_closedLoop hdt]
  exact ⟨rfl, rfl⟩

/-- **Multi-step analytical position expectation** for the closed-loop ground vehicle model:
for `dt ≠ 0`, `j + 1 < T`, integrable `x_{j+1}` position, and independent noise components
`w · j 0` and `w · j 1`, the expected position at step `j + 2` factors analytically in terms of
`vNom j`, `θNom j`, `E[w · j 0]`, `E[cos(dt * w · j 1)]`, and `E[sin(dt * w · j 1)]`. -/
theorem integral_stochasticRollout_groundVehicle_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    (x₀ : Ω → EuclideanSpace ℝ (Fin 4)) (vNom θNom : Fin T → ℝ)
    (w : Ω → Fin T → EuclideanSpace ℝ (Fin 2)) (j : ℕ) (hj : j + 1 < T)
    (hxInt : Integrable (fun ω ↦ stochasticRollout (groundVehicleStep dt) (x₀ ω)
      (groundVehicleTrackingPrimitive dt vNom θNom) (w ω)
      ⟨j + 1, Nat.lt_succ_of_lt hj⟩ 0) μ)
    (hyInt : Integrable (fun ω ↦ stochasticRollout (groundVehicleStep dt) (x₀ ω)
      (groundVehicleTrackingPrimitive dt vNom θNom) (w ω)
      ⟨j + 1, Nat.lt_succ_of_lt hj⟩ 1) μ)
    (hwIndep : IndepFun (fun ω ↦ w ω ⟨j, Nat.lt_of_succ_lt hj⟩ 0)
      (fun ω ↦ w ω ⟨j, Nat.lt_of_succ_lt hj⟩ 1) μ)
    (hw0 : Integrable (fun ω ↦ w ω ⟨j, Nat.lt_of_succ_lt hj⟩ 0) μ)
    (hw1 : AEStronglyMeasurable (fun ω ↦ w ω ⟨j, Nat.lt_of_succ_lt hj⟩ 1) μ) :
    let j0 : Fin T := ⟨j, Nat.lt_of_succ_lt hj⟩
    let j1 : Fin T := ⟨j + 1, hj⟩
    (∫ ω, stochasticRollout (groundVehicleStep dt) (x₀ ω)
        (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.succ 0 ∂μ) =
      (∫ ω, stochasticRollout (groundVehicleStep dt) (x₀ ω)
        (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.castSucc 0 ∂μ) +
        dt * (vNom j0 + dt * ∫ ω, w ω j0 0 ∂μ) *
          (Real.cos (θNom j0) * (∫ ω, Real.cos (dt * w ω j0 1) ∂μ) -
            Real.sin (θNom j0) * (∫ ω, Real.sin (dt * w ω j0 1) ∂μ)) ∧
    (∫ ω, stochasticRollout (groundVehicleStep dt) (x₀ ω)
        (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.succ 1 ∂μ) =
      (∫ ω, stochasticRollout (groundVehicleStep dt) (x₀ ω)
        (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.castSucc 1 ∂μ) +
        dt * (vNom j0 + dt * ∫ ω, w ω j0 0 ∂μ) *
          (Real.sin (θNom j0) * (∫ ω, Real.cos (dt * w ω j0 1) ∂μ) +
            Real.cos (θNom j0) * (∫ ω, Real.sin (dt * w ω j0 1) ∂μ)) := by
  intro j0 j1
  have hj1Cast : j1.castSucc = j0.succ := rfl
  have hxInt' : Integrable (fun ω ↦ stochasticRollout (groundVehicleStep dt) (x₀ ω)
      (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.castSucc 0) μ := hxInt
  have hyInt' : Integrable (fun ω ↦ stochasticRollout (groundVehicleStep dt) (x₀ ω)
      (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.castSucc 1) μ := hyInt
  have hIndScaled : (fun ω ↦ dt * w ω j0 0) ⟂ᵢ[μ] (fun ω ↦ dt * w ω j0 1) :=
    hwIndep.comp (measurable_const_mul dt) (measurable_const_mul dt)
  have hxDecomp : (fun ω ↦ stochasticRollout (groundVehicleStep dt) (x₀ ω)
      (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.succ 0) = fun ω ↦
      stochasticRollout (groundVehicleStep dt) (x₀ ω)
        (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.castSucc 0 +
        (dt * Real.cos (θNom j0)) * ((vNom j0 + dt * w ω j0 0) * Real.cos (dt * w ω j0 1)) +
        (-(dt * Real.sin (θNom j0))) *
          ((vNom j0 + dt * w ω j0 0) * Real.sin (dt * w ω j0 1)) := by
    ext ω
    rw [stochasticRollout_succ, groundVehicleStep_zero, hj1Cast]
    obtain ⟨hv, hθ⟩ := stochasticRollout_groundVehicle_tracking hdt (x₀ ω) vNom θNom (w ω) j0
    rw [hv, hθ, Real.cos_add]
    ring
  have hyDecomp : (fun ω ↦ stochasticRollout (groundVehicleStep dt) (x₀ ω)
      (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.succ 1) = fun ω ↦
      stochasticRollout (groundVehicleStep dt) (x₀ ω)
        (groundVehicleTrackingPrimitive dt vNom θNom) (w ω) j1.castSucc 1 +
        (dt * Real.sin (θNom j0)) * ((vNom j0 + dt * w ω j0 0) * Real.cos (dt * w ω j0 1)) +
        (dt * Real.cos (θNom j0)) * ((vNom j0 + dt * w ω j0 0) * Real.sin (dt * w ω j0 1)) := by
    ext ω
    rw [stochasticRollout_succ, groundVehicleStep_one, hj1Cast]
    obtain ⟨hv, hθ⟩ := stochasticRollout_groundVehicle_tracking hdt (x₀ ω) vNom θNom (w ω) j0
    rw [hv, hθ, Real.sin_add]
    ring
  refine ⟨?_, ?_⟩
  · rw [hxDecomp, integral_add_affine_trig_of_indepFun μ hIndScaled hxInt' (hw0.const_mul dt)
      (hw1.const_mul dt) (vNom j0) (dt * Real.cos (θNom j0)) (-(dt * Real.sin (θNom j0))),
      integral_const_mul]
    ring
  · rw [hyDecomp, integral_add_affine_trig_of_indepFun μ hIndScaled hyInt' (hw0.const_mul dt)
      (hw1.const_mul dt) (vNom j0) (dt * Real.sin (θNom j0)) (dt * Real.cos (θNom j0)),
      integral_const_mul]
    ring

private lemma betaPDF_one_three_toReal_mul :
    (fun z : ℝ ↦ (betaPDF 1 3 z).toReal • z) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun z ↦ 3 * z - 6 * z ^ 2 + 3 * z ^ 3) := by
  have hbeta : beta 1 3 = 1 / 3 := by
    rw [beta, Real.Gamma_one]
    have hG3 : Real.Gamma 3 = 2 := by
      have h21 : (3 : ℝ) = ↑(2 : ℕ) + 1 := by norm_num
      rw [h21, Real.Gamma_nat_eq_factorial 2]
      norm_num
    have hG4 : Real.Gamma (1 + 3) = 6 := by
      have h13 : (1 + 3 : ℝ) = ↑(3 : ℕ) + 1 := by norm_num
      rw [h13, Real.Gamma_nat_eq_factorial 3]
      norm_num
    rw [hG3, hG4]
    norm_num
  ext z
  have hNonneg : 0 ≤ betaPDFReal 1 3 z := by
    by_cases hz : 0 < z ∧ z < 1
    · exact (betaPDFReal_pos hz.1 hz.2 zero_lt_one (by norm_num)).le
    · simp [betaPDFReal, hz]
  rw [betaPDF, ENNReal.toReal_ofReal hNonneg]
  simp only [betaPDFReal, Set.indicator_apply, Set.mem_Ioo]
  split_ifs with hz
  · have h1 : (1 - z) ^ ((3 : ℝ) - 1) = (1 - z) ^ 2 := by
      have h31 : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
      rw [h31, Real.rpow_natCast]
    rw [hbeta]
    simp only [sub_self, Real.rpow_zero, mul_one, one_div_one_div, h1, smul_eq_mul]
    ring
  · simp

private lemma integral_id_beta_one_three :
    (∫ z : ℝ, z ∂betaMeasure 1 3) = 1 / 4 := by
  have hlt : ∀ᵐ z ∂volume, betaPDF 1 3 z < ⊤ :=
    ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top
  have hBetaDef : betaPDF 1 3 = fun x ↦ ENNReal.ofReal (betaPDFReal 1 3 x) := rfl
  rw [betaMeasure, hBetaDef, integral_withDensity_eq_integral_toReal_smul
    (measurable_betaPDFReal 1 3).ennreal_ofReal hlt]
  change (∫ z : ℝ, (betaPDF 1 3 z).toReal • z ∂volume) = 1 / 4
  rw [betaPDF_one_three_toReal_mul, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun z ↦ (3 / 2) * z ^ 2 - 2 * z ^ 3 + (3 / 4) * z ^ 4
  have hDeriv : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (3 * z - 6 * z ^ 2 + 3 * z ^ 3) z := fun z _ ↦ by
    convert (((hasDerivAt_pow 2 z).const_mul (3 / 2 : ℝ)).sub
      ((hasDerivAt_pow 3 z).const_mul (2 : ℝ))).add
      ((hasDerivAt_pow 4 z).const_mul (3 / 4 : ℝ)) using 1
    ring
  have hInt : IntervalIntegrable (fun z : ℝ ↦ 3 * z - 6 * z ^ 2 + 3 * z ^ 3) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  norm_num [F]

/-- **Ground vehicle Example 2 analytical expectation**: with `dt = 0.1`, velocity noise
`w 0 ~ N(0, 0.09)`, and heading noise `w 1 = 3 * B` with `B ~ Beta(1, 3)`, the closed-loop
expected velocity and heading satisfy
$$\mathbb{E}[v_{t+1}] = \bar{v}, \qquad
  \mathbb{E}[\theta_{t+1}] = \bar{\theta} + 0.1 \cdot \frac{3}{4}
    = \bar{\theta} + \frac{3}{40}.$$ -/
theorem integral_groundVehicleStep_tracking_example2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (vNom θNom : ℝ)
    (x : Ω → EuclideanSpace ℝ (Fin 4)) (w : Ω → EuclideanSpace ℝ (Fin 2))
    (B : Ω → ℝ)
    (hw0Law : HasLaw (fun ω ↦ w ω 0) (gaussianReal 0 (9 / 100)) μ)
    (hw1Eq : (fun ω ↦ w ω 1) = fun ω ↦ 3 * B ω)
    (hBLaw : HasLaw B (betaMeasure 1 3) μ) :
    (∫ ω, groundVehicleStep (1 / 10) (x ω)
        (groundVehicleTrackingControl (1 / 10) vNom θNom (x ω)) (w ω) 2 ∂μ) = vNom ∧
    (∫ ω, groundVehicleStep (1 / 10) (x ω)
        (groundVehicleTrackingControl (1 / 10) vNom θNom (x ω)) (w ω) 3 ∂μ) =
      θNom + 3 / 40 := by
  have hdt : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hw0Int : Integrable (fun ω ↦ w ω 0) μ := by
    have hMapInt : Integrable id (μ.map (fun ω ↦ w ω 0)) := by
      rw [hw0Law.map_eq]
      exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact hMapInt.comp_aemeasurable hw0Law.aemeasurable
  have hBInt : Integrable B μ := by
    have hMapInt : Integrable id (μ.map B) := by
      have hBetaDef : betaPDF 1 3 = fun z ↦ ENNReal.ofReal (betaPDFReal 1 3 z) := rfl
      rw [hBLaw.map_eq, betaMeasure, hBetaDef, integrable_withDensity_iff_integrable_smul'
        (measurable_betaPDFReal 1 3).ennreal_ofReal
        (ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top)]
      change Integrable (fun z : ℝ ↦ (betaPDF 1 3 z).toReal • z) volume
      rw [betaPDF_one_three_toReal_mul, integrable_indicator_iff measurableSet_Ioo]
      exact ((continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 2))
        |>.add (continuous_const.mul (continuous_pow 3))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    exact hMapInt.comp_aemeasurable hBLaw.aemeasurable
  have hw1Int : Integrable (fun ω ↦ w ω 1) μ := by
    rw [hw1Eq]
    exact hBInt.const_mul 3
  obtain ⟨hv, hθ⟩ := integral_groundVehicleStep_tracking_closedLoop
    μ hdt vNom θNom x w hw0Int hw1Int
  have hEw0 : (∫ ω, w ω 0 ∂μ) = 0 := by
    rw [← integral_map (φ := fun ω ↦ w ω 0) (f := fun z : ℝ ↦ z)
      hw0Law.aemeasurable aestronglyMeasurable_id,
      hw0Law.map_eq, integral_id_gaussianReal]
  have hEw1 : (∫ ω, w ω 1 ∂μ) = 3 / 4 := by
    rw [hw1Eq, integral_const_mul,
      ← integral_map (φ := B) (f := fun z : ℝ ↦ z)
      hBLaw.aemeasurable aestronglyMeasurable_id,
      hBLaw.map_eq, integral_id_beta_one_three]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hv, hEw0]
    ring
  · rw [hθ, hEw1]
    norm_num

end GroundVehicle

end Papers.arxiv_2303_01631
