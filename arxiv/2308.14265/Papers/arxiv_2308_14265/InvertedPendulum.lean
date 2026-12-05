module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14265.SafeSetConstraints
public import Papers.arxiv_2308_14265.ChanceConstraintEquiv

import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Inverted Pendulum Numerical Example and Risk-Aware CBF Comparison

This module formalizes under standard Lean axioms Section VI (`\label{sec:ex}`, lines 647–728)
of Masako Kishida, *"A Risk-Aware Control: Integrating Worst-Case CVaR with Control Barrier
Function"* (`arXiv:2308.14265v1`).

## Main declarations

- **Inverted pendulum dynamics and nominal feedback-linearizing controller**:
  `pendulumDt`, `pendulumEps`, `pendulumAlpha`, `pendulumPenalty`, `pendulumHorizonSteps`,
  `pendulumDrift`, `pendulumInputMat`, `pendulumStep`, `pendulumSigmaW`,
  `pendulumNominalCtrl`, `pendulumInitState`, `pendulumNominalMat`,
  `pendulumStep_nominal_zero`, `pendulumLyap`, `pendulumNominalRollout`,
  `tendsto_pendulumNominalRollout_zero`.
- **Half-space safe set**: `pendulumHalfspaceQ`, `pendulumHalfspaceR`,
  `pendulumInitState_mem_halfspaceSafeSet`, `wcCVaR_pendulumHalfspace_eq`,
  `isRiskAwareCBF_pendulumHalfspace`.
- **Polytopic safe set**: `pendulumPolytopeQ`, `pendulumPolytopeR`,
  `pendulumInitState_mem_polytopeSafeSet`, `vecWcCVaR_pendulumPolytope_eq`,
  `forall_exists_isPolyRiskCBFAdmissible_pendulumPolytope`.
- **Ellipsoidal safe set**: `pendulumEllipsoidE`, `pendulumEllipsoidR`,
  `pendulumInitState_mem_ellipsoidSafeSet`, `exists_ellipsoidQCQP_feasible_at_init`,
  `not_exists_ellipsoidQCQP_feasible_at_large_state`,
  `forall_exists_ellipsoidRevisedQCQP_feasible`.
- **Safety margin and standard-CBF comparison**:
  `pendulumHalfspace_proposed_zero_disturbance_margin`,
  `pendulumPolytope_proposed_zero_disturbance_margin`,
  `pendulumPolytope_standard_boundary_unsafe_prob`.

## Source correspondence

In `2023arxiv.tex`:
- Section VI (`\label{sec:ex}`, lines 647–669): discrete-time inverted pendulum model
  `\eqref{eq:pendulum}`, covariance $\Sigma_w = \mathrm{diag}(0.001^2, 0.003^2)$,
  $\Delta t = 0.01$, $\varepsilon = 0.3$, $\alpha = 0.8$, $\rho = 500$, horizon $800$ steps,
  initial state $[0.3, 0.2]^\top$, and nominal controller `\eqref{eq:nominal_controller}`.
- Section VI (lines 670–677): half-space, polytopic, and ellipsoidal safe sets, global
  feasibility of `\eqref{eq:poly_c}`, and local feasibility vs. global infeasibility of
  `\eqref{eq:ell_c}`.
- Section VI (lines 689–722): disturbance-free boundary safety margins and comparison between the
  risk-aware controller and the standard certainty-equivalent CBF controller on the polytopic
  safe set.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2308_14265

/-! ### Inverted pendulum parameters, dynamics, and nominal controller -/

section PendulumDynamics

/-- Sampling time $\Delta t = 0.01$. -/
noncomputable def pendulumDt : ℝ := 1 / 100

/-- Definitional value of `pendulumDt`. -/
theorem pendulumDt_eq : pendulumDt = 1 / 100 := rfl

/-- Positivity of `pendulumDt`. -/
theorem pendulumDt_pos : 0 < pendulumDt := by rw [pendulumDt_eq]; norm_num

/-- Worst-case $\mathrm{CVaR}$ risk level $\varepsilon = 0.3$. -/
noncomputable def pendulumEps : ℝ := 3 / 10

/-- Definitional value of `pendulumEps`. -/
theorem pendulumEps_eq : pendulumEps = 3 / 10 := rfl

/-- `pendulumEps` lies in `(0, 1)`. -/
theorem pendulumEps_mem_Ioo : pendulumEps ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [pendulumEps_eq]; constructor <;> norm_num

/-- Control barrier decay parameter $\alpha = 0.8$. -/
noncomputable def pendulumAlpha : ℝ := 4 / 5

/-- Definitional value of `pendulumAlpha`. -/
theorem pendulumAlpha_eq : pendulumAlpha = 4 / 5 := rfl

/-- `pendulumAlpha` lies in `[0, 1]`. -/
theorem pendulumAlpha_mem_Icc : pendulumAlpha ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pendulumAlpha_eq]; constructor <;> norm_num

/-- Slack penalty weight $\rho = 500$ in the revised controllers. -/
noncomputable def pendulumPenalty : ℝ := 500

/-- Definitional value of `pendulumPenalty`. -/
theorem pendulumPenalty_eq : pendulumPenalty = 500 := rfl

/-- Positivity of `pendulumPenalty`. -/
theorem pendulumPenalty_pos : 0 < pendulumPenalty := by rw [pendulumPenalty_eq]; norm_num

/-- Simulation step count $T / \Delta t = 8 / 0.01 = 800$. -/
def pendulumHorizonSteps : ℕ := 800

/-- Definitional value of `pendulumHorizonSteps`. -/
theorem pendulumHorizonSteps_eq : pendulumHorizonSteps = 800 := rfl

/-- Total simulation duration `(pendulumHorizonSteps : ℝ) * pendulumDt = 8`. -/
theorem pendulumHorizonSteps_mul_dt : (pendulumHorizonSteps : ℝ) * pendulumDt = 8 := by
  rw [pendulumHorizonSteps_eq, pendulumDt_eq]; norm_num

/-- Drift vector field $f(x, y) = [x + y \Delta t,\, y + \sin(x) \Delta t]^\top$ of
`\eqref{eq:pendulum}`. -/
noncomputable def pendulumDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then x.ofLp 0 + x.ofLp 1 * pendulumDt
    else x.ofLp 1 + Real.sin (x.ofLp 0) * pendulumDt

/-- Definitional identity for `pendulumDrift`. -/
theorem pendulumDrift_def :
    pendulumDrift = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then x.ofLp 0 + x.ofLp 1 * pendulumDt
        else x.ofLp 1 + Real.sin (x.ofLp 0) * pendulumDt := rfl

/-- First coordinate of `pendulumDrift`. -/
@[simp, grind =]
lemma pendulumDrift_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (pendulumDrift x).ofLp 0 = x.ofLp 0 + x.ofLp 1 * pendulumDt := rfl

/-- Second coordinate of `pendulumDrift`. -/
@[simp, grind =]
lemma pendulumDrift_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (pendulumDrift x).ofLp 1 = x.ofLp 1 + Real.sin (x.ofLp 0) * pendulumDt := rfl

/-- Constant input matrix $g(x) = [0,\, \Delta t]^\top$ of `\eqref{eq:pendulum}`. -/
noncomputable def pendulumInputMat (_x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 0 else pendulumDt

/-- Definitional identity for `pendulumInputMat`. -/
theorem pendulumInputMat_def :
    pendulumInputMat = fun _x : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 0 else pendulumDt := rfl

/-- Top entry of `pendulumInputMat`. -/
@[simp, grind =]
lemma pendulumInputMat_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    pendulumInputMat x 0 j = 0 := rfl

/-- Bottom entry of `pendulumInputMat`. -/
@[simp, grind =]
lemma pendulumInputMat_apply_one (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    pendulumInputMat x 1 j = pendulumDt := rfl

/-- One-step inverted pendulum transition `\eqref{eq:pendulum}` under input `u` and disturbance
`w`. -/
noncomputable def pendulumStep (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  controlAffineStep pendulumDrift pendulumInputMat x u w

/-- Definitional identity for `pendulumStep`. -/
theorem pendulumStep_def :
    pendulumStep = controlAffineStep pendulumDrift pendulumInputMat := rfl

/-- Pointwise evaluation of `pendulumStep`. -/
@[simp, grind =]
lemma pendulumStep_apply (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    pendulumStep x u w = controlAffineStep pendulumDrift pendulumInputMat x u w := rfl

/-- First coordinate of `pendulumStep`. -/
theorem pendulumStep_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    (pendulumStep x u w).ofLp 0 = x.ofLp 0 + x.ofLp 1 * pendulumDt + w.ofLp 0 := by
  simp [pendulumStep_apply, controlAffineStep_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

/-- Second coordinate of `pendulumStep`. -/
theorem pendulumStep_apply_one (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    (pendulumStep x u w).ofLp 1 =
      x.ofLp 1 + Real.sin (x.ofLp 0) * pendulumDt + pendulumDt * u.ofLp 0 + w.ofLp 1 := by
  simp [pendulumStep_apply, controlAffineStep_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

/-- Disturbance covariance matrix $\Sigma_w = \mathrm{diag}(0.001^2, 0.003^2)$. -/
noncomputable def pendulumSigmaW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 / 1000000 else 9 / 1000000

/-- Definitional identity for `pendulumSigmaW`. -/
theorem pendulumSigmaW_def :
    pendulumSigmaW =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 / 1000000 else 9 / 1000000 := rfl

/-- `(0, 0)` entry of `pendulumSigmaW`. -/
@[simp, grind =]
lemma pendulumSigmaW_apply_zero_zero : pendulumSigmaW 0 0 = 1 / 1000000 := rfl

/-- `(1, 1)` entry of `pendulumSigmaW`. -/
@[simp, grind =]
lemma pendulumSigmaW_apply_one_one : pendulumSigmaW 1 1 = 9 / 1000000 := rfl

/-- `(0, 1)` entry of `pendulumSigmaW`. -/
@[simp, grind =]
lemma pendulumSigmaW_apply_zero_one : pendulumSigmaW 0 1 = 0 := rfl

/-- `(1, 0)` entry of `pendulumSigmaW`. -/
@[simp, grind =]
lemma pendulumSigmaW_apply_one_zero : pendulumSigmaW 1 0 = 0 := rfl

/-- Symmetry of `pendulumSigmaW`. -/
theorem isSymm_pendulumSigmaW : pendulumSigmaW.IsSymm := by
  rw [pendulumSigmaW_def]
  exact Matrix.isSymm_diagonal _

/-- Positive definiteness of `pendulumSigmaW`. -/
theorem posDef_pendulumSigmaW : pendulumSigmaW.PosDef := by
  rw [pendulumSigmaW_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Positive semidefiniteness of `pendulumSigmaW`. -/
theorem posSemidef_pendulumSigmaW : pendulumSigmaW.PosSemidef :=
  posDef_pendulumSigmaW.posSemidef

/-- Nominal feedback-linearizing controller $u_{\mathrm{nom}}(x, y) = -x - \sin(x) - y$ from
`\eqref{eq:nominal_controller}`. -/
noncomputable def pendulumNominalCtrl (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ -x.ofLp 0 - Real.sin (x.ofLp 0) - x.ofLp 1

/-- Definitional identity for `pendulumNominalCtrl`. -/
theorem pendulumNominalCtrl_def :
    pendulumNominalCtrl = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ -x.ofLp 0 - Real.sin (x.ofLp 0) - x.ofLp 1 := rfl

/-- Scalar value of `pendulumNominalCtrl`. -/
@[simp, grind =]
lemma pendulumNominalCtrl_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    (pendulumNominalCtrl x).ofLp j = -x.ofLp 0 - Real.sin (x.ofLp 0) - x.ofLp 1 := rfl

/-- Initial state $x_0 = [0.3, 0.2]^\top$ used throughout Section VI. -/
noncomputable def pendulumInitState : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 3 / 10 else 2 / 10

/-- Definitional identity for `pendulumInitState`. -/
theorem pendulumInitState_def :
    pendulumInitState =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 3 / 10 else 2 / 10 := rfl

/-- First coordinate of `pendulumInitState`. -/
@[simp, grind =]
lemma pendulumInitState_apply_zero : pendulumInitState.ofLp 0 = 3 / 10 := rfl

/-- Second coordinate of `pendulumInitState`. -/
@[simp, grind =]
lemma pendulumInitState_apply_one : pendulumInitState.ofLp 1 = 2 / 10 := rfl

end PendulumDynamics

/-! ### Disturbance-free nominal closed-loop linearization and exponential stability -/

section NominalStability

/-- Closed-loop transition matrix $A_{\mathrm{nom}} = \begin{bmatrix} 1 & 0.01 \\ -0.01 & 0.99
\end{bmatrix}$ obtained under `pendulumNominalCtrl` when $w = 0$. -/
noncomputable def pendulumNominalMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 1 / 100)
    else (if j = 0 then -1 / 100 else 99 / 100)

/-- Definitional identity for `pendulumNominalMat`. -/
theorem pendulumNominalMat_def :
    pendulumNominalMat =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 1 / 100)
        else (if j = 0 then -1 / 100 else 99 / 100) := rfl

/-- Under `pendulumNominalCtrl` with zero disturbance (`w = 0`), `pendulumStep` cancels the
nonlinear $\sin(x_0)$ term and reduces to the linear map `pendulumNominalMat.toEuclideanLin`. -/
theorem pendulumStep_nominal_zero (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumStep x (pendulumNominalCtrl x) 0 = pendulumNominalMat.toEuclideanLin x := by
  ext i
  fin_cases i <;>
    simp [pendulumNominalMat_def, pendulumDt_eq, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Quadratic Lyapunov function $V(x_0, x_1) = 3 x_0^2 + 2 x_0 x_1 + 2 x_1^2$ certifying
exponential stability of the disturbance-free nominal closed loop. -/
noncomputable def pendulumLyap (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * (x.ofLp 0) ^ 2 + 2 * x.ofLp 0 * x.ofLp 1 + 2 * (x.ofLp 1) ^ 2

/-- Definitional identity for `pendulumLyap`. -/
theorem pendulumLyap_def :
    pendulumLyap = fun x : EuclideanSpace ℝ (Fin 2) ↦
      3 * (x.ofLp 0) ^ 2 + 2 * x.ofLp 0 * x.ofLp 1 + 2 * (x.ofLp 1) ^ 2 := rfl

/-- Pointwise evaluation of `pendulumLyap`. -/
@[simp, grind =]
lemma pendulumLyap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumLyap x = 3 * (x.ofLp 0) ^ 2 + 2 * x.ofLp 0 * x.ofLp 1 + 2 * (x.ofLp 1) ^ 2 := rfl

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Lower norm bound `‖x‖ ^ 2 ≤ pendulumLyap x`. -/
theorem norm_sq_le_pendulumLyap (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 ≤ pendulumLyap x := by
  rw [norm_sq_fin2, pendulumLyap_apply]
  nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

/-- Upper norm bound `pendulumLyap x ≤ 4 * ‖x‖ ^ 2`. -/
theorem pendulumLyap_le_four_mul_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumLyap x ≤ 4 * ‖x‖ ^ 2 := by
  rw [norm_sq_fin2, pendulumLyap_apply]
  nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1), sq_nonneg (x.ofLp 1)]

/-- Nonnegativity of `pendulumLyap`. -/
theorem pendulumLyap_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ pendulumLyap x :=
  (sq_nonneg ‖x‖).trans (norm_sq_le_pendulumLyap x)

/-- Strict one-step Lyapunov contraction `V(f(x) + g(x) u_nom(x)) ≤ (9951 / 10000) V(x)`. -/
theorem pendulumLyap_nominal_step_le (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumLyap (pendulumStep x (pendulumNominalCtrl x) 0) ≤
      (9951 / 10000) * pendulumLyap x := by
  rw [pendulumLyap_apply, pendulumLyap_apply, pendulumStep_apply_zero, pendulumStep_apply_one,
    pendulumNominalCtrl_apply, pendulumDt_eq]
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1), sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

/-- Disturbance-free nominal closed-loop rollout (`Nominal w=0`) via `Dynamics.stateRollout`. -/
noncomputable def pendulumNominalRollout (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2) :=
  Dynamics.stateRollout
    (fun _ z (_ : Unit) ↦ pendulumStep z (pendulumNominalCtrl z) 0) x₀ (fun _ ↦ ())

/-- Definitional identity for `pendulumNominalRollout`. -/
theorem pendulumNominalRollout_def (x₀ : EuclideanSpace ℝ (Fin 2)) :
    pendulumNominalRollout x₀ =
      Dynamics.stateRollout
        (fun _ z (_ : Unit) ↦ pendulumStep z (pendulumNominalCtrl z) 0) x₀ (fun _ ↦ ()) := rfl

/-- Initial value of `pendulumNominalRollout`. -/
@[simp, grind =]
lemma pendulumNominalRollout_zero (x₀ : EuclideanSpace ℝ (Fin 2)) :
    pendulumNominalRollout x₀ 0 = x₀ :=
  Dynamics.stateRollout_zero _ x₀ _

/-- Step recurrence of `pendulumNominalRollout`. -/
@[simp, grind =]
lemma pendulumNominalRollout_succ (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    pendulumNominalRollout x₀ (k + 1) =
      pendulumStep (pendulumNominalRollout x₀ k)
        (pendulumNominalCtrl (pendulumNominalRollout x₀ k)) 0 :=
  Dynamics.stateRollout_succ _ x₀ _ k

/-- Geometric decay of `pendulumLyap` along `pendulumNominalRollout`. -/
theorem pendulumLyap_nominalRollout_le (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    pendulumLyap (pendulumNominalRollout x₀ k) ≤ (9951 / 10000) ^ k * pendulumLyap x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pendulumNominalRollout_succ, pow_succ']
    calc pendulumLyap (pendulumStep (pendulumNominalRollout x₀ k)
            (pendulumNominalCtrl (pendulumNominalRollout x₀ k)) 0)
      _ ≤ (9951 / 10000) * pendulumLyap (pendulumNominalRollout x₀ k) :=
          pendulumLyap_nominal_step_le _
      _ ≤ (9951 / 10000) * ((9951 / 10000) ^ k * pendulumLyap x₀) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (9951 / 10000 * (9951 / 10000) ^ k) * pendulumLyap x₀ := by ring

/-- Global exponential convergence of the disturbance-free nominal rollout to the upright
equilibrium `0`. -/
theorem tendsto_pendulumNominalRollout_zero (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (pendulumNominalRollout x₀) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ (9951 / 10000 : ℝ) ^ k * pendulumLyap x₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (pendulumLyap x₀)
  have hsq : Tendsto (fun k : ℕ ↦ ‖pendulumNominalRollout x₀ k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ sq_nonneg _)
      (fun k ↦ (norm_sq_le_pendulumLyap _).trans (pendulumLyap_nominalRollout_le x₀ k))
  have hsqrt : Tendsto (fun k : ℕ ↦ √(‖pendulumNominalRollout x₀ k‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Continuous.continuousAt (Continuous.sqrt continuous_id)).tendsto.comp hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end NominalStability

/-! ### Half-space safe set, exact safety margin, and global feasibility -/

section PendulumHalfspace

/-- Normal vector $q = [1.125,\, 1]^\top = [9/8,\, 1]^\top$ of the half-space safe set. -/
noncomputable def pendulumHalfspaceQ : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 9 / 8 else 1

/-- Definitional identity for `pendulumHalfspaceQ`. -/
theorem pendulumHalfspaceQ_def :
    pendulumHalfspaceQ =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 9 / 8 else 1 := rfl

/-- First coordinate of `pendulumHalfspaceQ`. -/
@[simp, grind =]
lemma pendulumHalfspaceQ_apply_zero : pendulumHalfspaceQ.ofLp 0 = 9 / 8 := rfl

/-- Second coordinate of `pendulumHalfspaceQ`. -/
@[simp, grind =]
lemma pendulumHalfspaceQ_apply_one : pendulumHalfspaceQ.ofLp 1 = 1 := rfl

/-- Offset $r = 0.075 = 3/40$ of the half-space safe set. -/
noncomputable def pendulumHalfspaceR : ℝ := 3 / 40

/-- Definitional value of `pendulumHalfspaceR`. -/
theorem pendulumHalfspaceR_eq : pendulumHalfspaceR = 3 / 40 := rfl

/-- The initial state $[0.3, 0.2]^\top$ lies strictly inside the half-space safe set
($h(x_0) = 0.6125 \ge 0$). -/
theorem pendulumInitState_mem_halfspaceSafeSet :
    pendulumInitState ∈ halfspaceSafeSet pendulumHalfspaceQ pendulumHalfspaceR := by
  rw [mem_halfspaceSafeSet_iff, PiLp.inner_apply, Fin.sum_univ_two, pendulumHalfspaceR_eq]
  simp only [RCLike.inner_apply, conj_trivial, pendulumHalfspaceQ_apply_zero,
    pendulumHalfspaceQ_apply_one, pendulumInitState_apply_zero, pendulumInitState_apply_one]
  norm_num

/-- Exact worst-case $\mathrm{CVaR}$ safety margin for the half-space safe set:
$\sup_{\mathbb{P} \in \mathcal{P}} \mathbb{P}\text{-}\mathrm{CVaR}_{0.3}[q^\top w] =
\sqrt{7/3} \sqrt{657 / 64000000} > 0$. -/
theorem wcCVaR_pendulumHalfspace_eq :
    wcCVaR 0 pendulumSigmaW pendulumEps (fun w ↦ ⟪pendulumHalfspaceQ, w⟫) =
        Real.sqrt (7 / 3) * Real.sqrt (657 / 64000000) ∧
      0 < wcCVaR 0 pendulumSigmaW pendulumEps (fun w ↦ ⟪pendulumHalfspaceQ, w⟫) := by
  have hκ : ChanceConstrained.cantelliReliabilityIndex pendulumEps = Real.sqrt (7 / 3) := by
    rw [ChanceConstrained.cantelliReliabilityIndex_def, pendulumEps_eq]
    norm_num
  have hnorm : ‖(CFC.sqrt pendulumSigmaW).toEuclideanLin pendulumHalfspaceQ‖ =
      Real.sqrt (657 / 64000000) := by
    rw [ChanceConstrained.norm_sqrt_toEuclideanLin_eq_sqrt_inner posSemidef_pendulumSigmaW]
    congr 1
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    norm_num
  have heq : wcCVaR 0 pendulumSigmaW pendulumEps (fun w ↦ ⟪pendulumHalfspaceQ, w⟫) =
      Real.sqrt (7 / 3) * Real.sqrt (657 / 64000000) := by
    rw [wcCVaR_inner_zero_eq posSemidef_pendulumSigmaW pendulumEps_mem_Ioo pendulumHalfspaceQ,
      hκ, hnorm]
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

/-- Global feasibility (`IsRiskAwareCBF`) of the half-space risk-aware barrier constraint
`\eqref{eq:hs_c}` across all states $x \in \mathbb{R}^2$ with $\alpha = 0.8$. -/
theorem isRiskAwareCBF_pendulumHalfspace :
    IsRiskAwareCBF pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
      (halfspaceBarrier pendulumHalfspaceQ pendulumHalfspaceR) := by
  refine ⟨pendulumAlpha, pendulumAlpha_mem_Icc, fun x ↦ ?_⟩
  let φ : ℝ := halfspacePhi pendulumDrift pendulumSigmaW pendulumEps pendulumAlpha
    pendulumHalfspaceQ pendulumHalfspaceR x
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ -φ / pendulumDt
  refine ⟨u, (isRiskCBFAdmissible_halfspace_iff posSemidef_pendulumSigmaW pendulumEps_mem_Ioo
    pendulumAlpha pendulumHalfspaceQ pendulumHalfspaceR x u).mpr ?_⟩
  have hact : -⟪pendulumHalfspaceQ, (pendulumInputMat x).toEuclideanLin u⟫ = φ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      pendulumHalfspaceQ_apply_zero, pendulumHalfspaceQ_apply_one, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, pendulumInputMat_apply_zero,
      pendulumInputMat_apply_one, zero_mul, zero_add, u]
    have hdt : pendulumDt ≠ 0 := pendulumDt_pos.ne'
    field_simp [hdt]
  exact hact.le

end PendulumHalfspace

/-! ### Polytopic safe set, componentwise margins, and global feasibility -/

section PendulumPolytope

/-- Facet normal matrix $Q = \begin{bmatrix} 9/8 & 1/2 \\ 1 & 1 \end{bmatrix}$ so that
$Q^\top x + r = \begin{bmatrix} 1.125 x_0 + x_1 + 0.075 \\ 0.5 x_0 + x_1 + 0.1 \end{bmatrix}$. -/
noncomputable def pendulumPolytopeQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 9 / 8 else 1 / 2) else 1

/-- Definitional identity for `pendulumPolytopeQ`. -/
theorem pendulumPolytopeQ_def :
    pendulumPolytopeQ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 9 / 8 else 1 / 2) else 1 := rfl

/-- `(0, 0)` entry of `pendulumPolytopeQ`. -/
@[simp, grind =]
lemma pendulumPolytopeQ_apply_zero_zero : pendulumPolytopeQ 0 0 = 9 / 8 := rfl

/-- `(0, 1)` entry of `pendulumPolytopeQ`. -/
@[simp, grind =]
lemma pendulumPolytopeQ_apply_zero_one : pendulumPolytopeQ 0 1 = 1 / 2 := rfl

/-- `(1, 0)` entry of `pendulumPolytopeQ`. -/
@[simp, grind =]
lemma pendulumPolytopeQ_apply_one_zero : pendulumPolytopeQ 1 0 = 1 := rfl

/-- `(1, 1)` entry of `pendulumPolytopeQ`. -/
@[simp, grind =]
lemma pendulumPolytopeQ_apply_one_one : pendulumPolytopeQ 1 1 = 1 := rfl

/-- Offset vector $r = [0.075,\, 0.1]^\top = [3/40,\, 1/10]^\top$ of the polytopic safe set. -/
noncomputable def pendulumPolytopeR : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 3 / 40 else 1 / 10

/-- Definitional identity for `pendulumPolytopeR`. -/
theorem pendulumPolytopeR_def :
    pendulumPolytopeR =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 3 / 40 else 1 / 10 := rfl

/-- First coordinate of `pendulumPolytopeR`. -/
@[simp, grind =]
lemma pendulumPolytopeR_apply_zero : pendulumPolytopeR.ofLp 0 = 3 / 40 := rfl

/-- Second coordinate of `pendulumPolytopeR`. -/
@[simp, grind =]
lemma pendulumPolytopeR_apply_one : pendulumPolytopeR.ofLp 1 = 1 / 10 := rfl

/-- The initial state $[0.3, 0.2]^\top$ lies strictly inside the polytopic safe set. -/
theorem pendulumInitState_mem_polytopeSafeSet :
    pendulumInitState ∈ polytopeSafeSet pendulumPolytopeQ pendulumPolytopeR := by
  rw [mem_polytopeSafeSet_iff, vecLe_iff]
  intro i
  fin_cases i <;>
    simp [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- Exact componentwise worst-case $\mathrm{CVaR}$ safety margins for the two facets of the
polytopic safe set:
- facet 0: $\sqrt{7/3}\sqrt{657 / 64000000} > 0$,
- facet 1: $\sqrt{7/3}\sqrt{37 / 4000000} > 0$. -/
theorem vecWcCVaR_pendulumPolytope_eq :
    (vecWcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ pendulumPolytopeQᵀ.toEuclideanLin w)).ofLp 0 =
        Real.sqrt (7 / 3) * Real.sqrt (657 / 64000000) ∧
      0 < (vecWcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ pendulumPolytopeQᵀ.toEuclideanLin w)).ofLp 0 ∧
      (vecWcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ pendulumPolytopeQᵀ.toEuclideanLin w)).ofLp 1 =
        Real.sqrt (7 / 3) * Real.sqrt (37 / 4000000) ∧
      0 < (vecWcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ pendulumPolytopeQᵀ.toEuclideanLin w)).ofLp 1 := by
  have hκ : ChanceConstrained.cantelliReliabilityIndex pendulumEps = Real.sqrt (7 / 3) := by
    rw [ChanceConstrained.cantelliReliabilityIndex_def, pendulumEps_eq]
    norm_num
  have hcoord : ∀ i : Fin 2,
      (vecWcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ pendulumPolytopeQᵀ.toEuclideanLin w)).ofLp i =
      wcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ ⟪WithLp.toLp 2 fun j ↦ pendulumPolytopeQ j i, w⟫) := fun i ↦ by
    rw [vecWcCVaR_apply]
    congr 1
    ext w
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_two,
      mul_comm]
  have heq0 : (vecWcCVaR 0 pendulumSigmaW pendulumEps
      (fun w ↦ pendulumPolytopeQᵀ.toEuclideanLin w)).ofLp 0 =
      Real.sqrt (7 / 3) * Real.sqrt (657 / 64000000) := by
    rw [hcoord 0, wcCVaR_inner_zero_eq posSemidef_pendulumSigmaW pendulumEps_mem_Ioo, hκ,
      ChanceConstrained.norm_sqrt_toEuclideanLin_eq_sqrt_inner posSemidef_pendulumSigmaW]
    congr 1
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    norm_num
  have heq1 : (vecWcCVaR 0 pendulumSigmaW pendulumEps
      (fun w ↦ pendulumPolytopeQᵀ.toEuclideanLin w)).ofLp 1 =
      Real.sqrt (7 / 3) * Real.sqrt (37 / 4000000) := by
    rw [hcoord 1, wcCVaR_inner_zero_eq posSemidef_pendulumSigmaW pendulumEps_mem_Ioo, hκ,
      ChanceConstrained.norm_sqrt_toEuclideanLin_eq_sqrt_inner posSemidef_pendulumSigmaW]
    congr 1
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨heq0, ?_, heq1, ?_⟩
  · rw [heq0]; positivity
  · rw [heq1]; positivity

/-- **Global feasibility of the unrelaxed polytopic QP `\eqref{eq:poly_c}` (line 676)**: for
every state $x \in \mathbb{R}^2$, both facet risk-aware CBF constraints are simultaneously
satisfied by `u₀ = max (-φ₀ / Δt) (-φ₁ / Δt)`. -/
theorem forall_exists_isPolyRiskCBFAdmissible_pendulumPolytope :
    ∀ x : EuclideanSpace ℝ (Fin 2), ∃ u : EuclideanSpace ℝ (Fin 1),
      IsPolyRiskCBFAdmissible pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
        pendulumAlpha (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR) x u := by
  intro x
  let φ : EuclideanSpace ℝ (Fin 2) :=
    polytopePhi pendulumDrift pendulumSigmaW pendulumEps pendulumAlpha
      pendulumPolytopeQ pendulumPolytopeR x
  let u : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ max (-φ.ofLp 0 / pendulumDt) (-φ.ofLp 1 / pendulumDt)
  refine ⟨u, (isPolyRiskCBFAdmissible_polytope_iff posSemidef_pendulumSigmaW
    pendulumEps_mem_Ioo pendulumAlpha pendulumPolytopeQ pendulumPolytopeR x u).mpr ?_⟩
  rw [vecLe_iff]
  intro i
  have hact :
      (-(pendulumPolytopeQᵀ.toEuclideanLin ((pendulumInputMat x).toEuclideanLin u))).ofLp i =
        -pendulumDt * u.ofLp 0 := by
    simp only [PiLp.neg_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one]
    fin_cases i <;> simp
  rw [hact]
  have hdt_pos : 0 < pendulumDt := pendulumDt_pos
  have hdt_ne : pendulumDt ≠ 0 := hdt_pos.ne'
  fin_cases i
  · dsimp only
    have hle : -φ.ofLp 0 / pendulumDt ≤ u.ofLp 0 := le_max_left _ _
    have hmul : -φ.ofLp 0 ≤ pendulumDt * u.ofLp 0 := by
      have := mul_le_mul_of_nonneg_left hle hdt_pos.le
      rwa [mul_div_cancel₀ _ hdt_ne] at this
    change -pendulumDt * u.ofLp 0 ≤ φ.ofLp 0
    linarith
  · dsimp only
    have hle : -φ.ofLp 1 / pendulumDt ≤ u.ofLp 0 := le_max_right _ _
    have hmul : -φ.ofLp 1 ≤ pendulumDt * u.ofLp 0 := by
      have := mul_le_mul_of_nonneg_left hle hdt_pos.le
      rwa [mul_div_cancel₀ _ hdt_ne] at this
    change -pendulumDt * u.ofLp 0 ≤ φ.ofLp 1
    linarith

end PendulumPolytope

/-! ### Ellipsoidal safe set: local feasibility vs. global infeasibility of `\eqref{eq:ell_c}` -/

section PendulumEllipsoid

/-- Shape matrix $E = \begin{bmatrix} 6 & -5 \\ -5 & 6 \end{bmatrix}$ of the ellipsoidal safe
set. -/
noncomputable def pendulumEllipsoidE : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 6 else -5

/-- Definitional identity for `pendulumEllipsoidE`. -/
theorem pendulumEllipsoidE_def :
    pendulumEllipsoidE =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 6 else -5 := rfl

/-- `(0, 0)` entry of `pendulumEllipsoidE`. -/
@[simp, grind =]
lemma pendulumEllipsoidE_apply_zero_zero : pendulumEllipsoidE 0 0 = 6 := rfl

/-- `(0, 1)` entry of `pendulumEllipsoidE`. -/
@[simp, grind =]
lemma pendulumEllipsoidE_apply_zero_one : pendulumEllipsoidE 0 1 = -5 := rfl

/-- `(1, 0)` entry of `pendulumEllipsoidE`. -/
@[simp, grind =]
lemma pendulumEllipsoidE_apply_one_zero : pendulumEllipsoidE 1 0 = -5 := rfl

/-- `(1, 1)` entry of `pendulumEllipsoidE`. -/
@[simp, grind =]
lemma pendulumEllipsoidE_apply_one_one : pendulumEllipsoidE 1 1 = 6 := rfl

/-- Radius parameter $r = 1$ of the ellipsoidal safe set. -/
noncomputable def pendulumEllipsoidR : ℝ := 1

/-- Definitional value of `pendulumEllipsoidR`. -/
theorem pendulumEllipsoidR_eq : pendulumEllipsoidR = 1 := rfl

/-- Symmetry of `pendulumEllipsoidE`. -/
theorem isSymm_pendulumEllipsoidE : pendulumEllipsoidE.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Positive definiteness of `pendulumEllipsoidE`. -/
theorem posDef_pendulumEllipsoidE : pendulumEllipsoidE.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_pendulumEllipsoidE) fun z hz ↦ ?_
  have hquad : star z ⬝ᵥ (pendulumEllipsoidE *ᵥ z) =
      (z 0) ^ 2 + 5 * (z 0 - z 1) ^ 2 + (z 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hquad]
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hz
    ext i
    fin_cases i <;> simp [hboth.1, hboth.2]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (z 0 - z 1), sq_nonneg (z 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (z 0 - z 1), sq_nonneg (z 0)]

/-- The initial state $[0.3, 0.2]^\top$ lies strictly inside the ellipsoidal safe set
($x_0^\top E x_0 = 9 / 50 \le 1$). -/
theorem pendulumInitState_mem_ellipsoidSafeSet :
    pendulumInitState ∈ ellipsoidSafeSet pendulumEllipsoidE pendulumEllipsoidR := by
  rw [mem_ellipsoidSafeSet_iff, pendulumEllipsoidR_eq]
  simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  norm_num

/-- Large state $[10, 10]^\top \in \mathbb{R}^2$ witnessing infeasibility of `\eqref{eq:ell_c}`
away from the ellipsoid. -/
noncomputable def pendulumLargeState : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ : Fin 2 ↦ (10 : ℝ)

/-- Definitional identity for `pendulumLargeState`. -/
theorem pendulumLargeState_def :
    pendulumLargeState = WithLp.toLp 2 fun _ : Fin 2 ↦ (10 : ℝ) := rfl

/-- Coordinatewise evaluation of `pendulumLargeState`. -/
@[simp, grind =]
lemma pendulumLargeState_apply (i : Fin 2) : pendulumLargeState.ofLp i = 10 := rfl

private noncomputable def initEllipsoidSDPMat :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  Matrix.diagonal fun a : Fin 2 ⊕ Unit ↦
    match a with
    | .inl _ => 111
    | .inr _ => 0

private lemma isQuadCVaRSDPFeasible_initEllipsoid :
    IsQuadCVaRSDPFeasible pendulumEllipsoidE
      (pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)) 0 (1 / 50)
      initEllipsoidSDPMat := by
  let q₀ : EuclideanSpace ℝ (Fin 2) :=
    pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)
  have hsin_nn : 0 ≤ Real.sin (3 / 10) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin (3 / 10) ≤ 3 / 10 := Real.sin_le (by norm_num)
  have hq0_abs : |q₀.ofLp 0| ≤ 1 := by
    have hval : q₀.ofLp 0 = 6 * (3 / 10 + 2 / 10 * (1 / 100)) +
        (-5) * (2 / 10 + Real.sin (3 / 10) * (1 / 100)) := by
      simp [q₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pendulumDt_eq]
    rw [abs_le]
    constructor <;> linarith
  have hq1_abs : |q₀.ofLp 1| ≤ 1 := by
    have hval : q₀.ofLp 1 = (-5) * (3 / 10 + 2 / 10 * (1 / 100)) +
        6 * (2 / 10 + Real.sin (3 / 10) * (1 / 100)) := by
      simp [q₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pendulumDt_eq]
    rw [abs_le]
    constructor <;> linarith
  rw [isQuadCVaRSDPFeasible_iff]
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun a ↦ ?_
    rcases a with i | ⟨⟩ <;> norm_num
  · let Hβ : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
      Matrix.homogQuadMatrix pendulumEllipsoidE q₀.ofLp (0 - 1 / 50)
    have hsymm : (initEllipsoidSDPMat - Hβ).IsSymm :=
      (Matrix.isSymm_diagonal _).sub (isSymm_pendulumEllipsoidE.homogQuadMatrix q₀.ofLp _)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun z ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    let z₀ : ℝ := z (.inl 0)
    let z₁ : ℝ := z (.inl 1)
    let z₂ : ℝ := z (.inr ())
    have hN : z ⬝ᵥ (initEllipsoidSDPMat *ᵥ z) = 111 * z₀ ^ 2 + 111 * z₁ ^ 2 := by
      simp [initEllipsoidSDPMat, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_two, z₀, z₁]
      ring
    have hH : z ⬝ᵥ (Hβ *ᵥ z) =
        6 * z₀ ^ 2 - 10 * z₀ * z₁ + 6 * z₁ ^ 2 +
          2 * q₀.ofLp 0 * z₀ * z₂ + 2 * q₀.ofLp 1 * z₁ * z₂ - (1 / 50) * z₂ ^ 2 := by
      simp [Hβ, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, z₀, z₁, z₂]
      ring
    have hb0 : 2 * q₀.ofLp 0 * z₀ * z₂ ≤ 100 * z₀ ^ 2 + (1 / 100) * z₂ ^ 2 := by
      have habs : 2 * q₀.ofLp 0 * z₀ * z₂ ≤ 2 * |z₀| * |z₂| := by
        calc 2 * q₀.ofLp 0 * z₀ * z₂ ≤ |2 * q₀.ofLp 0 * z₀ * z₂| := le_abs_self _
          _ = 2 * |q₀.ofLp 0| * |z₀| * |z₂| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * 1 * |z₀| * |z₂| := by gcongr
          _ = 2 * |z₀| * |z₂| := by ring
      nlinarith [sq_nonneg (10 * |z₀| - (1 / 10) * |z₂|), sq_abs z₀, sq_abs z₂]
    have hb1 : 2 * q₀.ofLp 1 * z₁ * z₂ ≤ 100 * z₁ ^ 2 + (1 / 100) * z₂ ^ 2 := by
      have habs : 2 * q₀.ofLp 1 * z₁ * z₂ ≤ 2 * |z₁| * |z₂| := by
        calc 2 * q₀.ofLp 1 * z₁ * z₂ ≤ |2 * q₀.ofLp 1 * z₁ * z₂| := le_abs_self _
          _ = 2 * |q₀.ofLp 1| * |z₁| * |z₂| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * 1 * |z₁| * |z₂| := by gcongr
          _ = 2 * |z₁| * |z₂| := by ring
      nlinarith [sq_nonneg (10 * |z₁| - (1 / 10) * |z₂|), sq_abs z₁, sq_abs z₂]
    rw [hN, hH]
    nlinarith [sq_nonneg (z₀ + z₁)]

/-- **Local feasibility of the unrelaxed ellipsoidal QCQP `\eqref{eq:ell_c}` at
`pendulumInitState`**: at $x_0 = [0.3, 0.2]^\top$, the pair $(u = 0, v = 0)$ satisfies both the
quadratic QCQP inequality and the linear epigraph inequality $\bar{A}(x_0) \bar{u} \le 0$,
certifying `IsRiskCBFAdmissible` at $x_0$. -/
theorem exists_ellipsoidQCQP_feasible_at_init :
    ∃ (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      (⟪ellipsoidAugControl u v,
          (ellipsoidHBar pendulumInputMat pendulumEllipsoidE pendulumInitState).toEuclideanLin
            (ellipsoidAugControl u v)⟫ +
        ⟪ellipsoidQBar pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
            pendulumEllipsoidE pendulumInitState, ellipsoidAugControl u v⟫ +
        ellipsoidRBar pendulumDrift pendulumSigmaW pendulumEps pendulumAlpha
          pendulumEllipsoidE pendulumEllipsoidR pendulumInitState ≤ 0) ∧
      (∀ k : Fin 2 ⊕ Fin 2,
        (ellipsoidABar pendulumInputMat pendulumEllipsoidE pendulumInitState *ᵥ
          (ellipsoidAugControl u v).ofLp) k ≤ 0) ∧
      IsRiskCBFAdmissible pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
        pendulumAlpha (ellipsoidBarrier pendulumEllipsoidE pendulumEllipsoidR)
        pendulumInitState u := by
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · have haug0 : ellipsoidAugControl (0 : EuclideanSpace ℝ (Fin 1))
        (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext (i | j) <;> simp
    rw [haug0, map_zero, inner_zero_left, inner_zero_right, zero_add, zero_add,
      ellipsoidRBar_apply]
    let q₀ : EuclideanSpace ℝ (Fin 2) :=
      pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ⟪w, pendulumEllipsoidE.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫) =
        quadLoss pendulumEllipsoidE q₀ 0 := by
      ext w; rw [quadLoss_apply, add_zero]
    have hw_le : wcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ ⟪w, pendulumEllipsoidE.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫) ≤
        237 / 10000 := by
      rw [hfun]
      refine (wcCVaR_quadLoss_le_of_sdpFeasible posSemidef_pendulumSigmaW pendulumEps_mem_Ioo
        isQuadCVaRSDPFeasible_initEllipsoid).trans_eq ?_
      simp [initEllipsoidSDPMat, secondMomentMatrix_def, Matrix.trace, Matrix.diag,
        Fintype.sum_sum_type, Fin.sum_univ_two, pendulumEps_eq]
      norm_num
    have hsin_nn : 0 ≤ Real.sin (3 / 10) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hsin_le : Real.sin (3 / 10) ≤ 3 / 10 := Real.sin_le (by norm_num)
    have hfx : ⟪pendulumDrift pendulumInitState,
        pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)⟫ ≤ 2 / 10 := by
      have hexp : ⟪pendulumDrift pendulumInitState,
          pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)⟫ =
          6 * (302 / 1000) ^ 2 - 10 * (302 / 1000) * (2 / 10 + Real.sin (3 / 10) / 100) +
            6 * (2 / 10 + Real.sin (3 / 10) / 100) ^ 2 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          pendulumDt_eq]
        ring
      rw [hexp]
      nlinarith
    have hx0 : ⟪pendulumInitState,
        pendulumEllipsoidE.toEuclideanLin pendulumInitState⟫ = 9 / 50 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      norm_num
    rw [hx0, pendulumAlpha_eq, pendulumEllipsoidR_eq]
    linarith
  · intro k
    have haug0 : (ellipsoidAugControl (0 : EuclideanSpace ℝ (Fin 1))
        (0 : EuclideanSpace ℝ (Fin 2))).ofLp = 0 := by
      ext (i | j) <;> simp
    rw [haug0, Matrix.mulVec_zero, Pi.zero_apply]
  · refine isRiskCBFAdmissible_ellipsoid_of_qcqp_of_posDef posSemidef_pendulumSigmaW
      pendulumEps_mem_Ioo pendulumAlpha posDef_pendulumEllipsoidE pendulumEllipsoidR
      pendulumInitState 0 0 ?_ ?_
    · have haug0 : ellipsoidAugControl (0 : EuclideanSpace ℝ (Fin 1))
          (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext (i | j) <;> simp
      rw [haug0, map_zero, inner_zero_left, inner_zero_right, zero_add, zero_add,
        ellipsoidRBar_apply]
      let q₀ : EuclideanSpace ℝ (Fin 2) :=
        pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)
      have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          ⟪w, pendulumEllipsoidE.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫) =
          quadLoss pendulumEllipsoidE q₀ 0 := by
        ext w; rw [quadLoss_apply, add_zero]
      have hw_le : wcCVaR 0 pendulumSigmaW pendulumEps
          (fun w ↦ ⟪w, pendulumEllipsoidE.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫) ≤
          237 / 10000 := by
        rw [hfun]
        refine (wcCVaR_quadLoss_le_of_sdpFeasible posSemidef_pendulumSigmaW pendulumEps_mem_Ioo
          isQuadCVaRSDPFeasible_initEllipsoid).trans_eq ?_
        simp [initEllipsoidSDPMat, secondMomentMatrix_def, Matrix.trace, Matrix.diag,
          Fintype.sum_sum_type, Fin.sum_univ_two, pendulumEps_eq]
        norm_num
      have hsin_nn : 0 ≤ Real.sin (3 / 10) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
      have hsin_le : Real.sin (3 / 10) ≤ 3 / 10 := Real.sin_le (by norm_num)
      have hfx : ⟪pendulumDrift pendulumInitState,
          pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)⟫ ≤ 2 / 10 := by
        have hexp : ⟪pendulumDrift pendulumInitState,
            pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumInitState)⟫ =
            6 * (302 / 1000) ^ 2 - 10 * (302 / 1000) * (2 / 10 + Real.sin (3 / 10) / 100) +
              6 * (2 / 10 + Real.sin (3 / 10) / 100) ^ 2 := by
          simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, pendulumDt_eq]
          ring
        rw [hexp]
        nlinarith
      have hx0 : ⟪pendulumInitState,
          pendulumEllipsoidE.toEuclideanLin pendulumInitState⟫ = 9 / 50 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        norm_num
      rw [hx0, pendulumAlpha_eq, pendulumEllipsoidR_eq]
      linarith
    · intro k
      have haug0 : (ellipsoidAugControl (0 : EuclideanSpace ℝ (Fin 1))
          (0 : EuclideanSpace ℝ (Fin 2))).ofLp = 0 := by
        ext (i | j) <;> simp
      rw [haug0, Matrix.mulVec_zero, Pi.zero_apply]

/-- **Global infeasibility of the unrelaxed ellipsoidal QCQP `\eqref{eq:ell_c}` (line 677)**: at
`pendulumLargeState` ($x = [10, 10]^\top$), because $g(x) = [0, \Delta t]^\top$ cannot actuate
the first coordinate $x_0^+ = 10.1$, every $(u, v)$ satisfying $\bar{A}(x)\bar{u} \le 0$ has
strictly positive quadratic constraint value ($\ge 16091 / 600 > 0$). -/
theorem not_exists_ellipsoidQCQP_feasible_at_large_state :
    ¬ ∃ (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      (⟪ellipsoidAugControl u v,
          (ellipsoidHBar pendulumInputMat pendulumEllipsoidE pendulumLargeState).toEuclideanLin
            (ellipsoidAugControl u v)⟫ +
        ⟪ellipsoidQBar pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
            pendulumEllipsoidE pendulumLargeState, ellipsoidAugControl u v⟫ +
        ellipsoidRBar pendulumDrift pendulumSigmaW pendulumEps pendulumAlpha
          pendulumEllipsoidE pendulumEllipsoidR pendulumLargeState ≤ 0) ∧
      (∀ k : Fin 2 ⊕ Fin 2,
        (ellipsoidABar pendulumInputMat pendulumEllipsoidE pendulumLargeState *ᵥ
          (ellipsoidAugControl u v).ofLp) k ≤ 0) := by
  rintro ⟨u, v, hqcqp, hlin⟩
  rw [ellipsoidQCQPLhs_eq pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps pendulumAlpha
    isSymm_pendulumEllipsoidE pendulumEllipsoidR pendulumLargeState u v] at hqcqp
  let q_fx : EuclideanSpace ℝ (Fin 2) :=
    pendulumEllipsoidE.toEuclideanLin (pendulumDrift pendulumLargeState)
  let L₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w ↦ ⟪w, pendulumEllipsoidE.toEuclideanLin w⟫ + 2 * ⟪q_fx, w⟫
  let L₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ 2 * ⟪q_fx, w⟫
  have hL₀_hg : HasQuadGrowth L₀ := (hasQuadGrowth_inner q_fx).const_mul 2
  have hL₁_hg : HasQuadGrowth L₁ := by
    simpa only [L₁, add_zero] using hasQuadGrowth_quadForm pendulumEllipsoidE q_fx 0
  have hL₀_le_L₁ : ∀ w : EuclideanSpace ℝ (Fin 2), L₀ w ≤ L₁ w := fun w ↦ by
    have hquad_nn : 0 ≤ ⟪w, pendulumEllipsoidE.toEuclideanLin w⟫ := by
      have hq : ⟪w, pendulumEllipsoidE.toEuclideanLin w⟫ =
          (w.ofLp 0) ^ 2 + 5 * (w.ofLp 0 - w.ofLp 1) ^ 2 + (w.ofLp 1) ^ 2 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        ring
      rw [hq]
      nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 0 - w.ofLp 1), sq_nonneg (w.ofLp 1)]
    dsimp [L₀, L₁]
    linarith
  have hw_nn : 0 ≤ wcCVaR 0 pendulumSigmaW pendulumEps L₁ := by
    have h0 : 0 ≤ wcCVaR 0 pendulumSigmaW pendulumEps L₀ := by
      rw [show L₀ = fun w ↦ 2 * ⟪q_fx, w⟫ from rfl,
        wcCVaR_const_mul_of_nonneg posSemidef_pendulumSigmaW pendulumEps_mem_Ioo
          (hasQuadGrowth_inner q_fx) (by norm_num)]
      exact mul_nonneg (by norm_num)
        (wcCVaR_inner_zero_nonneg posSemidef_pendulumSigmaW pendulumEps_mem_Ioo q_fx)
    exact h0.trans (wcCVaR_mono posSemidef_pendulumSigmaW pendulumEps_mem_Ioo
      hL₀_hg hL₁_hg hL₀_le_L₁)
  obtain ⟨hv_lo, hv_hi⟩ := (forall_ellipsoidABar_mulVec_nonpos_iff pendulumInputMat
    pendulumEllipsoidE pendulumLargeState u v).mp hlin
  rw [vecLe_iff] at hv_lo hv_hi
  have hv_nn : ∀ j : Fin 2, 0 ≤ v.ofLp j := fun j ↦ by
    have h1 := hv_lo j
    simp only [PiLp.neg_apply] at h1
    linarith [hv_hi j]
  have hcv_nn := vecLe_iff.mp (vecWcCVaR_zero_id_nonneg posSemidef_pendulumSigmaW
    pendulumEps_mem_Ioo)
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at hcv_nn
  have hv_inner_nn : 0 ≤ 2 * ⟪vecWcCVaR 0 pendulumSigmaW pendulumEps id, v⟫ := by
    have hsum : 0 ≤ ⟪vecWcCVaR 0 pendulumSigmaW pendulumEps id, v⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv_nn j) (hcv_nn j)
    linarith
  let y : EuclideanSpace ℝ (Fin 2) :=
    pendulumDrift pendulumLargeState + (pendulumInputMat pendulumLargeState).toEuclideanLin u
  have hy0 : y.ofLp 0 = 101 / 10 := by
    simp [y, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, pendulumDt_eq]
    norm_num
  have hy_quad : 112211 / 600 ≤ ⟪y, pendulumEllipsoidE.toEuclideanLin y⟫ := by
    have hexp : ⟪y, pendulumEllipsoidE.toEuclideanLin y⟫ =
        6 * (y.ofLp 0) ^ 2 - 10 * y.ofLp 0 * y.ofLp 1 + 6 * (y.ofLp 1) ^ 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      ring
    rw [hexp, hy0]
    nlinarith [sq_nonneg (y.ofLp 1 - (5 / 6) * (101 / 10))]
  have hx_large : ⟪pendulumLargeState,
      pendulumEllipsoidE.toEuclideanLin pendulumLargeState⟫ = 200 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    norm_num
  rw [hx_large, pendulumAlpha_eq, pendulumEllipsoidR_eq] at hqcqp
  linarith

/-- **Global feasibility of the revised ellipsoidal relaxation `\eqref{eq:ell_c_rev}`** with
penalty weight $\rho = 500 > 0$ (`pendulumPenalty`). -/
theorem forall_exists_ellipsoidRevisedQCQP_feasible :
    ∀ x : EuclideanSpace ℝ (Fin 2),
      ∃ (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)) (δ : ℝ),
        0 ≤ δ ∧
        (⟪ellipsoidAugControl u v,
            (ellipsoidHBar pendulumInputMat pendulumEllipsoidE x).toEuclideanLin
              (ellipsoidAugControl u v)⟫ +
          ⟪ellipsoidQBar pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
              pendulumEllipsoidE x, ellipsoidAugControl u v⟫ +
          ellipsoidRBar pendulumDrift pendulumSigmaW pendulumEps pendulumAlpha
            pendulumEllipsoidE pendulumEllipsoidR x ≤ δ) ∧
        (∀ k : Fin 2 ⊕ Fin 2,
          (ellipsoidABar pendulumInputMat pendulumEllipsoidE x *ᵥ
            (ellipsoidAugControl u v).ofLp) k ≤ 0) ∧
        0 < pendulumPenalty := by
  intro x
  let u : EuclideanSpace ℝ (Fin 1) := pendulumNominalCtrl x
  let v : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun j : Fin 2 ↦
      |((pendulumEllipsoidE * pendulumInputMat x).toEuclideanLin u).ofLp j|
  let lhs : ℝ :=
    ⟪ellipsoidAugControl u v,
        (ellipsoidHBar pendulumInputMat pendulumEllipsoidE x).toEuclideanLin
          (ellipsoidAugControl u v)⟫ +
      ⟪ellipsoidQBar pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
          pendulumEllipsoidE x, ellipsoidAugControl u v⟫ +
      ellipsoidRBar pendulumDrift pendulumSigmaW pendulumEps pendulumAlpha
        pendulumEllipsoidE pendulumEllipsoidR x
  refine ⟨u, v, max 0 lhs, le_max_left 0 lhs, le_max_right 0 lhs, ?_, pendulumPenalty_pos⟩
  rw [forall_ellipsoidABar_mulVec_nonpos_iff, vecLe_iff, vecLe_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [PiLp.neg_apply, v]
    linarith [neg_abs_le (((pendulumEllipsoidE * pendulumInputMat x).toEuclideanLin u).ofLp j)]
  · simp only [v]
    exact le_abs_self _

end PendulumEllipsoid

/-! ### Boundary safety margins (`Proposed w=0`) and standard-CBF comparison -/

section SafetyMarginComparison

/-- **Half-space boundary safety buffer (`Proposed w=0`, line 691)**: whenever $x$ lies on the
half-space boundary $h(x) = 0$ and $u$ is risk-aware CBF admissible, the disturbance-free next
state satisfies
$h(x^+_{w=0}) \ge \sup_{\mathbb{P} \in \mathcal{P}}
\mathbb{P}\text{-}\mathrm{CVaR}_{0.3}[q^\top w] > 0$. -/
theorem pendulumHalfspace_proposed_zero_disturbance_margin
    {x : EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 1)}
    (hadm : IsRiskCBFAdmissible pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
      pendulumAlpha (halfspaceBarrier pendulumHalfspaceQ pendulumHalfspaceR) x u)
    (hb : halfspaceBarrier pendulumHalfspaceQ pendulumHalfspaceR x = 0) :
    wcCVaR 0 pendulumSigmaW pendulumEps (fun w ↦ ⟪pendulumHalfspaceQ, w⟫) ≤
        halfspaceBarrier pendulumHalfspaceQ pendulumHalfspaceR (pendulumStep x u 0) ∧
      0 < halfspaceBarrier pendulumHalfspaceQ pendulumHalfspaceR (pendulumStep x u 0) := by
  have hlin := (isRiskCBFAdmissible_halfspace_iff posSemidef_pendulumSigmaW pendulumEps_mem_Ioo
    pendulumAlpha pendulumHalfspaceQ pendulumHalfspaceR x u).mp hadm
  rw [halfspacePhi_apply, inner_sub_right, inner_smul_right] at hlin
  rw [halfspaceBarrier_apply] at hb
  have hnext : halfspaceBarrier pendulumHalfspaceQ pendulumHalfspaceR (pendulumStep x u 0) =
      ⟪pendulumHalfspaceQ, pendulumDrift x⟫ +
        ⟪pendulumHalfspaceQ, (pendulumInputMat x).toEuclideanLin u⟫ + pendulumHalfspaceR := by
    rw [halfspaceBarrier_apply, pendulumStep_apply, controlAffineStep_apply, add_zero,
      inner_add_right]
  have hα : -pendulumAlpha * ⟪pendulumHalfspaceQ, x⟫ +
      (1 - pendulumAlpha) * pendulumHalfspaceR = pendulumHalfspaceR := by
    calc -pendulumAlpha * ⟪pendulumHalfspaceQ, x⟫ + (1 - pendulumAlpha) * pendulumHalfspaceR
      _ = -pendulumAlpha * (⟪pendulumHalfspaceQ, x⟫ + pendulumHalfspaceR) +
            pendulumHalfspaceR := by ring
      _ = pendulumHalfspaceR := by rw [hb, mul_zero, zero_add]
  have hmargin : wcCVaR 0 pendulumSigmaW pendulumEps (fun w ↦ ⟪pendulumHalfspaceQ, w⟫) ≤
      halfspaceBarrier pendulumHalfspaceQ pendulumHalfspaceR (pendulumStep x u 0) := by
    rw [hnext]
    linarith
  exact ⟨hmargin, lt_of_lt_of_le wcCVaR_pendulumHalfspace_eq.2 hmargin⟩

/-- **Polytopic boundary safety buffer (`Proposed w=0`, line 691)**: whenever $x$ lies on facet
$i \in \{0, 1\}$ ($h_i(x) = 0$) and $u$ is polytopic risk-aware CBF admissible, the
disturbance-free next state satisfies
$h_i(x^+_{w=0}) \ge \sup_{\mathbb{P} \in \mathcal{P}}
\mathbb{P}\text{-}\mathrm{CVaR}_{0.3}[(Q^\top w)_i] > 0$. -/
theorem pendulumPolytope_proposed_zero_disturbance_margin
    {x : EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 1)}
    (hadm : IsPolyRiskCBFAdmissible pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
      pendulumAlpha (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR) x u)
    (i : Fin 2)
    (hb : (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR x).ofLp i = 0) :
    wcCVaR 0 pendulumSigmaW pendulumEps
        (fun w ↦ (pendulumPolytopeQᵀ.toEuclideanLin w).ofLp i) ≤
        (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR (pendulumStep x u 0)).ofLp i ∧
      0 < (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR (pendulumStep x u 0)).ofLp i := by
  have hvec := (isPolyRiskCBFAdmissible_polytope_iff posSemidef_pendulumSigmaW pendulumEps_mem_Ioo
    pendulumAlpha pendulumPolytopeQ pendulumPolytopeR x u).mp hadm
  have hi := (vecLe_iff.mp hvec) i
  rw [PiLp.neg_apply, polytopePhi_apply] at hi
  rw [polytopeBarrier_apply] at hb
  let q_i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ pendulumPolytopeQ j i
  have hq_step :
      (pendulumPolytopeQᵀ.toEuclideanLin ((pendulumInputMat x).toEuclideanLin u)).ofLp i =
        ⟪q_i, (pendulumInputMat x).toEuclideanLin u⟫ := by
    simp only [q_i, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  have hq_w : (fun w : EuclideanSpace ℝ (Fin 2) ↦ (pendulumPolytopeQᵀ.toEuclideanLin w).ofLp i) =
      fun w ↦ ⟪q_i, w⟫ := by
    ext w
    simp [q_i, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_two,
      mul_comm]
  have hnext : (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR (pendulumStep x u 0)).ofLp i =
      ⟪q_i, pendulumDrift x⟫ + ⟪q_i, (pendulumInputMat x).toEuclideanLin u⟫ +
        pendulumPolytopeR.ofLp i := by
    rw [polytopeBarrier_apply, pendulumStep_apply, controlAffineStep_apply, add_zero,
      inner_add_right]
  rw [hq_step, inner_sub_right, inner_smul_right] at hi
  rw [hq_w, hnext]
  have hα : -pendulumAlpha * ⟪q_i, x⟫ +
      (1 - pendulumAlpha) * pendulumPolytopeR.ofLp i = pendulumPolytopeR.ofLp i := by
    calc -pendulumAlpha * ⟪q_i, x⟫ + (1 - pendulumAlpha) * pendulumPolytopeR.ofLp i
      _ = -pendulumAlpha * (⟪q_i, x⟫ + pendulumPolytopeR.ofLp i) +
            pendulumPolytopeR.ofLp i := by ring
      _ = pendulumPolytopeR.ofLp i := by rw [hb, mul_zero, zero_add]
  have hmargin : wcCVaR 0 pendulumSigmaW pendulumEps (fun w ↦ ⟪q_i, w⟫) ≤
      ⟪q_i, pendulumDrift x⟫ + ⟪q_i, (pendulumInputMat x).toEuclideanLin u⟫ +
        pendulumPolytopeR.ofLp i := by
    dsimp only [q_i] at hi hα ⊢
    linarith
  have hpos : 0 < wcCVaR 0 pendulumSigmaW pendulumEps (fun w ↦ ⟪q_i, w⟫) := by
    rw [← hq_w, ← vecWcCVaR_apply]
    fin_cases i
    · exact vecWcCVaR_pendulumPolytope_eq.2.1
    · exact vecWcCVaR_pendulumPolytope_eq.2.2.2
  exact ⟨hmargin, lt_of_lt_of_le hpos hmargin⟩

/-- **Standard vs. proposed CBF comparison on the polytopic boundary (lines 718–722)**: at a
boundary state $h_i(x) = 0$, a risk-neutral standard CBF control `u_std` achieving equality in
the zero-margin barrier constraint incurs one-step violation probability exactly $1 / 2$ under the
centered Gaussian disturbance $\mathcal{N}(0, \Sigma_w)$, whereas every risk-aware admissible
control `u_prop` guarantees one-step safety probability at least $1 - \varepsilon = 7 / 10$
across all distributions $P \in \mathcal{P}(0, \Sigma_w)$. -/
theorem pendulumPolytope_standard_boundary_unsafe_prob
    {x : EuclideanSpace ℝ (Fin 2)} (i : Fin 2)
    (hb : (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR x).ofLp i = 0)
    {u_std u_prop : EuclideanSpace ℝ (Fin 1)}
    (hstd : -⟪WithLp.toLp 2 fun j ↦ pendulumPolytopeQ j i,
        (pendulumInputMat x).toEuclideanLin u_std⟫ =
      ⟪WithLp.toLp 2 fun j ↦ pendulumPolytopeQ j i, pendulumDrift x - pendulumAlpha • x⟫ +
        (1 - pendulumAlpha) * pendulumPolytopeR.ofLp i)
    (hadm : IsPolyRiskCBFAdmissible pendulumDrift pendulumInputMat pendulumSigmaW pendulumEps
      pendulumAlpha (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR) x u_prop) :
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) pendulumSigmaW).real
        {w | (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR
          (pendulumStep x u_std w)).ofLp i < 0} = 1 / 2 ∧
      ∀ P ∈ ChanceConstrained.meanCovAmbiguitySet 0 pendulumSigmaW,
        (7 : ℝ) / 10 ≤ P.real
          {w | 0 ≤ (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR
            (pendulumStep x u_prop w)).ofLp i} := by
  let q_i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ pendulumPolytopeQ j i
  rw [polytopeBarrier_apply] at hb
  have hstep_std : ∀ w : EuclideanSpace ℝ (Fin 2),
      (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR (pendulumStep x u_std w)).ofLp i =
        ⟪q_i, w⟫ := fun w ↦ by
    rw [polytopeBarrier_apply, pendulumStep_apply, controlAffineStep_apply, inner_add_right,
      inner_add_right]
    have hlin_eq : -⟪q_i, (pendulumInputMat x).toEuclideanLin u_std⟫ =
        ⟪q_i, pendulumDrift x⟫ - pendulumAlpha * ⟪q_i, x⟫ +
          (1 - pendulumAlpha) * pendulumPolytopeR.ofLp i := by
      simpa only [inner_sub_right, inner_smul_right, smul_eq_mul] using hstd
    have h0 : pendulumAlpha * ⟪q_i, x⟫ + pendulumAlpha * pendulumPolytopeR.ofLp i = 0 := by
      rw [← mul_add, hb, mul_zero]
    dsimp only [q_i] at hlin_eq h0 ⊢
    linarith
  let P_G : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) pendulumSigmaW
  have h12_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hle_half : (1 / 2 : ℝ) ≤ P_G.real {w | ⟪q_i, w⟫ ≤ 0} := by
    have h := (ChanceConstrained.multivariateGaussian_halfspace_ge_iff
      (0 : EuclideanSpace ℝ (Fin 2)) q_i 0 posSemidef_pendulumSigmaW h12_mem).mpr (by
        rw [ChanceConstrained.gaussianReliabilityIndex_one_half]
        simp)
    dsimp only [P_G]
    norm_num at h
    exact h
  have hge_half : (1 / 2 : ℝ) ≤ P_G.real {w | 0 ≤ ⟪q_i, w⟫} := by
    have h := (ChanceConstrained.multivariateGaussian_halfspace_ge_iff
      (0 : EuclideanSpace ℝ (Fin 2)) (-q_i) 0 posSemidef_pendulumSigmaW h12_mem).mpr (by
        rw [ChanceConstrained.gaussianReliabilityIndex_one_half]
        simp)
    have hset : {w : EuclideanSpace ℝ (Fin 2) | 0 + ⟪-q_i, w⟫ ≤ 0} = {w | 0 ≤ ⟪q_i, w⟫} := by
      ext w
      simp only [mem_ofPred_eq, zero_add, inner_neg_left, neg_nonpos]
    rw [hset] at h
    dsimp only [P_G]
    linarith
  have hvar_pos : 0 < ⟪q_i, pendulumSigmaW.toEuclideanLin q_i⟫ := by
    fin_cases i <;>
      simp [q_i, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct] <;>
      norm_num
  have hmap : P_G.map (fun w ↦ ⟪q_i, w⟫) =
      gaussianReal 0 (⟪q_i, pendulumSigmaW.toEuclideanLin q_i⟫.toNNReal) := by
    simpa only [inner_zero_right] using
      TauCeti.Probability.map_inner_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) q_i posSemidef_pendulumSigmaW
  have hv_ne : (⟪q_i, pendulumSigmaW.toEuclideanLin q_i⟫.toNNReal) ≠ 0 := by
    intro hzero
    have hle0 : ⟪q_i, pendulumSigmaW.toEuclideanLin q_i⟫ ≤ 0 :=
      Real.toNNReal_eq_zero.mp hzero
    linarith
  have hzero_eq : P_G.real {w | ⟪q_i, w⟫ = 0} = 0 := by
    have hmeas_q : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪q_i, w⟫) := by fun_prop
    have hset0 : {w : EuclideanSpace ℝ (Fin 2) | ⟪q_i, w⟫ = 0} =
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪q_i, w⟫) ⁻¹' ({0} : Set ℝ) := rfl
    rw [hset0, Measure.real, ← Measure.map_apply hmeas_q (measurableSet_singleton 0), hmap]
    have : NullSingletonClass
        (gaussianReal 0 (⟪q_i, pendulumSigmaW.toEuclideanLin q_i⟫.toNNReal)) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
    rw [measure_singleton 0, ENNReal.toReal_zero]
  have hlt_eq : P_G.real {w | ⟪q_i, w⟫ < 0} = 1 / 2 := by
    have hmeas_eq : MeasurableSet {w : EuclideanSpace ℝ (Fin 2) | ⟪q_i, w⟫ = 0} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hmeas_ge : MeasurableSet {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪q_i, w⟫} :=
      measurableSet_le measurable_const (by fun_prop)
    have hunion_le : {w : EuclideanSpace ℝ (Fin 2) | ⟪q_i, w⟫ ≤ 0} =
        {w | ⟪q_i, w⟫ < 0} ∪ {w | ⟪q_i, w⟫ = 0} := by
      ext w; simp [le_iff_lt_or_eq]
    have hdisj_le : Disjoint {w : EuclideanSpace ℝ (Fin 2) | ⟪q_i, w⟫ < 0}
        {w | ⟪q_i, w⟫ = 0} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [mem_ofPred_eq] at h1 h2
        exact ne_of_lt h1 h2
    have hle_sum : P_G.real {w | ⟪q_i, w⟫ ≤ 0} =
        P_G.real {w | ⟪q_i, w⟫ < 0} + P_G.real {w | ⟪q_i, w⟫ = 0} := by
      rw [hunion_le]
      exact measureReal_union hdisj_le hmeas_eq
    have hunion_univ : {w : EuclideanSpace ℝ (Fin 2) | ⟪q_i, w⟫ < 0} ∪
        {w | 0 ≤ ⟪q_i, w⟫} = Set.univ := by
      ext w; simp [lt_or_ge]
    have hdisj_univ : Disjoint {w : EuclideanSpace ℝ (Fin 2) | ⟪q_i, w⟫ < 0}
        {w | 0 ≤ ⟪q_i, w⟫} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [mem_ofPred_eq] at h1 h2
        exact not_lt_of_ge h2 h1
    have huniv_sum : P_G.real {w | ⟪q_i, w⟫ < 0} + P_G.real {w | 0 ≤ ⟪q_i, w⟫} = 1 := by
      rw [← measureReal_union hdisj_univ hmeas_ge, hunion_univ, probReal_univ]
    linarith
  refine ⟨?_, fun P hP ↦ ?_⟩
  · have hev : {w : EuclideanSpace ℝ (Fin 2) |
        (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR
          (pendulumStep x u_std w)).ofLp i < 0} = {w | ⟪q_i, w⟫ < 0} := by
      ext w; simp only [mem_ofPred_eq, hstep_std]
    rw [hev]
    exact hlt_eq
  · have hadm_i := (isPolyRiskCBFAdmissible_iff.mp hadm) i
    have hmeas_i : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR z).ofLp i) := by
      simp_rw [polytopeBarrier_apply]
      exact (continuous_const.inner continuous_id).measurable.add measurable_const
    have hprob := isRiskCBFAdmissible_imp_probReal_ge pendulumEps_mem_Ioo hmeas_i hadm_i P hP
    simp_rw [← pendulumStep_apply] at hprob
    have hev_prop : {w : EuclideanSpace ℝ (Fin 2) |
        pendulumAlpha * (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR x).ofLp i -
          (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR
            (pendulumStep x u_prop w)).ofLp i ≤ 0} =
        {w | 0 ≤ (polytopeBarrier pendulumPolytopeQ pendulumPolytopeR
          (pendulumStep x u_prop w)).ofLp i} := by
      ext w
      rw [polytopeBarrier_apply, hb]
      simp only [mem_ofPred_eq, mul_zero, zero_sub, neg_nonpos]
    rw [hev_prop, pendulumEps_eq] at hprob
    linarith

end SafetyMarginComparison

end Papers.arxiv_2308_14265
