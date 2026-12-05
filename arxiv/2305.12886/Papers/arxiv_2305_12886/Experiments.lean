module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionis Totsila, Konstantinos
   Chatzilygeroudis, Denis Hadjivelichkov, Valerio Modugno, Ioannis Hatzilygeroudis, Dimitrios
   Kanoulas, "End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies",
   arXiv:2305.12886 (v1), https://arxiv.org/abs/2305.12886. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2305_12886.NeuralParameterization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Experimental Instantiations: Multi-Task Image-Conditioned ANDP and 6-DOF Robot Pouring

This module instantiates the Autonomous Neural Dynamic Policy (ANDP) framework on concrete,
non-degenerate models of the discrete-time rollout formulation (Section 3) and the two experimental
setups of Section 5 in Totsila et al.,
*"End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies"*
(`arXiv:2305.12886v1`):

1. **Multi-Task Learning with `64 × 64` Grayscale Image Inputs (Section 5.1, Figs. 2–4)**:
   * Controllable end-effector position `x_c ∈ ℝ³` (as plotted in Figs. 2–4, converging to target
     `(0.4, 0.4, 0.52)`, alongside the planar `x_c ∈ ℝ²` formulation `{I, x, y}`) and
     non-controllable `64 × 64` grayscale image observation `x_nc ∈ ℝ^{4096}`.
   * `N = 3` elementary linear dynamical systems with non-diagonal Cholesky factors and nonzero
     skew-symmetric coupling matrices, combined via both a depth-2 `Real.tanh`-activated neural
     network (`multiTaskNet`) and a 2-stage LeNet-style 2D convolutional backbone + MLP head
     (`multiTaskCnnBackbone`, `multiTaskCnnHead`, `cnnMlpLogits`) with softmax output layer learned
     from `K = 3` demonstrations (sinusoidal, linear, and curvilinear).
   * Global `C^∞` smoothness and global forward trajectory existence
     (`multiTaskAndp_exists_trajectory`, `multiTaskCnnAndp_exists_trajectory`), global exponential
     and asymptotic stability to the demonstration mean attractor, mid-trajectory image-switching
     reactiveness at `t = 1s` (`imageSwitchStream`, Fig. 3), piecewise stability across external
     force perturbations at `t = 0s` and `t = 5s` (`forcePerturbSchedule`, Fig. 4), and an explicit
     two-impulse jump-and-recovery witness (`multiTaskAndp_forcePerturb_impulsive_witness`).
2. **Physical Robot 6-DOF End-Effector Pouring Task (Section 5.2, Figs. 5–7)**:
   * Full 6-DOF end-effector pose `x_c = {x, y, z, r_x, r_y, r_z} ∈ ℝ⁶` (`d_c = 6, d_nc = 0`)
     combining translation and Euler XYZ orientation, with `N = 4` non-diagonal elementary systems,
     a depth-2 `Real.tanh` weight network (`pouringNet`), and concrete `K = 3` kinesthetic
     demonstrations (`pouringDemos` terminating at `pouringTarget`), establishing `C^∞` vector-field
     regularity, global forward trajectory existence, and global exponential/asymptotic stability.
3. **Discrete-Time Closed-Loop Rollout Witness (Section 3, Eq. (1))**:
   * Concrete Euler-discretized ANDP closed-loop rollout (`discreteClosedLoopTraj`) instantiating
     `closedLoopTraj` and `stochasticRollout_residual_eq` in `ℝ²`.

## Main declarations

* `Papers.«arxiv-2305.12886».multiTaskNet`, `Papers.«arxiv-2305.12886».multiTaskTarget`,
  `Papers.«arxiv-2305.12886».multiTaskAndpParams`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_contDiff_field`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_matrix_nonSymmetric`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_exponentially_stable`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_asymptotically_stable`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_exists_trajectory`,
  `Papers.«arxiv-2305.12886».imageSwitchStream`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_imageSwitch_stable`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_imageSwitch_exists_trajectory`,
  `Papers.«arxiv-2305.12886».forcePerturbSchedule`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_forcePerturb_stable`,
  `Papers.«arxiv-2305.12886».multiTaskAndp_forcePerturb_impulsive_witness`,
  `Papers.«arxiv-2305.12886».planarMultiTaskAndp_asymptotically_stable`.
* `Papers.«arxiv-2305.12886».multiTaskCnnConv1`, `Papers.«arxiv-2305.12886».multiTaskCnnConv2`,
  `Papers.«arxiv-2305.12886».multiTaskCnnBackbone`, `Papers.«arxiv-2305.12886».cnnMlpLogits`,
  `Papers.«arxiv-2305.12886».contDiff_cnnMlpLogits`,
  `Papers.«arxiv-2305.12886».multiTaskCnnHiddenLayer`,
  `Papers.«arxiv-2305.12886».multiTaskCnnOutLayer`,
  `Papers.«arxiv-2305.12886».multiTaskCnnHead`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndpParams`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_attractor_eq`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_contDiff_field`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_exponentially_stable`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_asymptotically_stable`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_exists_trajectory`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_imageSwitch_stable`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_imageSwitch_exists_trajectory`,
  `Papers.«arxiv-2305.12886».multiTaskCnnAndp_forcePerturb_stable`,
  `Papers.«arxiv-2305.12886».planarMultiTaskCnnAndp_asymptotically_stable`.
* `Papers.«arxiv-2305.12886».pouringNet`, `Papers.«arxiv-2305.12886».pouringAndpParams`,
  `Papers.«arxiv-2305.12886».pouringAndp_contDiff_field`,
  `Papers.«arxiv-2305.12886».pouringAndp_exponentially_stable`,
  `Papers.«arxiv-2305.12886».pouringAndp_asymptotically_stable`,
  `Papers.«arxiv-2305.12886».pouringAndp_exists_trajectory`,
  `Papers.«arxiv-2305.12886».pouringTarget`, `Papers.«arxiv-2305.12886».pouringDemos`,
  `Papers.«arxiv-2305.12886».concretePouringAndpParams`,
  `Papers.«arxiv-2305.12886».concretePouringAndp_attractor_eq`,
  `Papers.«arxiv-2305.12886».concretePouringAndp_asymptotically_stable`,
  `Papers.«arxiv-2305.12886».concretePouringAndp_exists_trajectory`.
* `Papers.«arxiv-2305.12886».discreteClosedLoopTraj`,
  `Papers.«arxiv-2305.12886».discreteClosedLoopTraj_residual_eq`.

## Source correspondence

* Section 3 (`\label{sec:problem_formulation}`): `discreteClosedLoopTraj`,
  `discreteClosedLoopTraj_residual_eq`.
* Section 5.1 (`Multi-Task Learning`, lines 256–274, Figs. 2–4): `multiTaskNet`,
  `multiTaskAndpParams`, `multiTaskAndp_contDiff_field`, `multiTaskAndp_matrix_nonSymmetric`,
  `multiTaskAndp_exponentially_stable`, `multiTaskAndp_asymptotically_stable`,
  `multiTaskAndp_exists_trajectory`, `imageSwitchStream`, `multiTaskAndp_imageSwitch_stable`,
  `multiTaskAndp_imageSwitch_exists_trajectory`, `forcePerturbSchedule`,
  `multiTaskAndp_forcePerturb_stable`, `multiTaskAndp_forcePerturb_impulsive_witness`,
  `planarMultiTaskAndp_asymptotically_stable`, `multiTaskCnnConv1`, `multiTaskCnnConv2`,
  `multiTaskCnnBackbone`, `cnnMlpLogits`, `contDiff_cnnMlpLogits`, `multiTaskCnnHiddenLayer`,
  `multiTaskCnnOutLayer`, `multiTaskCnnHead`, `multiTaskCnnAndpParams`,
  `multiTaskCnnAndp_attractor_eq`, `multiTaskCnnAndp_contDiff_field`,
  `multiTaskCnnAndp_exponentially_stable`, `multiTaskCnnAndp_asymptotically_stable`,
  `multiTaskCnnAndp_exists_trajectory`, `multiTaskCnnAndp_imageSwitch_stable`,
  `multiTaskCnnAndp_imageSwitch_exists_trajectory`, `multiTaskCnnAndp_forcePerturb_stable`,
  `planarMultiTaskCnnAndp_asymptotically_stable`.
* Section 5.2 (`Physical Robot Experiment`, lines 276–328, Figs. 5–7): `pouringNet`,
  `pouringAndpParams`, `pouringAndp_contDiff_field`, `pouringAndp_exponentially_stable`,
  `pouringAndp_asymptotically_stable`, `pouringAndp_exists_trajectory`, `pouringTarget`,
  `pouringDemos`, `concretePouringAndpParams`, `concretePouringAndp_attractor_eq`,
  `concretePouringAndp_asymptotically_stable`, `concretePouringAndp_exists_trajectory`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_12886

open Filter Topology
open scoped ContDiff Matrix

/-! ### 1. Section 5.1: Multi-Task Image-Conditioned ANDP (`d_nc = 64 × 64`, `N = 3`, `K = 3`) -/

section MultiTaskImageExperiment

/-- Unconstrained Cholesky coordinates for the `N = 3` elementary 3D dynamical systems
(sinusoidal, linear, and curvilinear modes), including nonzero off-diagonal lower-triangular
couplings. -/
noncomputable def multiTaskCholeskyCoords (i : Fin 3) (ij : TauCeti.lowerTriangle 3) : ℝ :=
  if ij.1.1 = ij.1.2 then
    match i with
    | 0 => 0
    | 1 => 1 / 5
    | 2 => -(1 / 10)
  else
    match i with
    | 0 => 1 / 4
    | 1 => -(3 / 10)
    | 2 => 2 / 5

/-- Unconstrained skew-generating matrices `C_i` for the `N = 3` elementary 3D systems,
introducing rotational couplings in the `(x, z)` and `(x, y)` planes for the sinusoidal and
curvilinear modes. -/
noncomputable def multiTaskSkewMatrices : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of fun r c ↦
      if r = 0 ∧ c = 1 then 1 / 2
      else if r = 0 ∧ c = 2 then -(2 / 5)
      else if r = 1 ∧ c = 2 then 3 / 10
      else 0
  | 1 => Matrix.of fun r c ↦
      if r = 0 ∧ c = 1 then 1 / 10
      else if r = 1 ∧ c = 2 then 1 / 10
      else 0
  | 2 => Matrix.of fun r c ↦
      if r = 0 ∧ c = 1 then -(3 / 5)
      else if r = 0 ∧ c = 2 then 1 / 4
      else if r = 1 ∧ c = 2 then -(7 / 20)
      else 0

/-- Hidden affine layer `ℝ^{3 + 4096} → ℝ⁸` of `multiTaskNet`. -/
noncomputable def multiTaskHiddenLayer : NeuralNetwork.AffineLayer (3 + 64 * 64) 8 where
  weight := Matrix.of fun h k ↦
    if k.1 < 3 then ((h.1 + 1 : ℕ) : ℝ) / 10
    else if k.1 % 64 = h.1 then 1 / 64 else 0
  bias := fun h ↦ ((h.1 : ℝ) - 3) / 10

/-- Output affine layer `ℝ⁸ → ℝ³` of `multiTaskNet`. -/
noncomputable def multiTaskOutLayer : NeuralNetwork.AffineLayer 8 3 where
  weight := Matrix.of fun i h ↦
    if i.1 = h.1 % 3 then 1 / 2 else -(1 / 8)
  bias := ![1 / 10, 0, -(1 / 10)]

/-- Concrete 2-layer feedforward neural network `Ψ : ℝ^{3 + 4096} → ℝ⁸ → ℝ³` computing task
mixing logits from the 3D end-effector position and `64 × 64` grayscale camera image. -/
noncomputable def multiTaskNet : NeuralNetwork.ANN where
  inDim := 3 + 64 * 64
  outDim := 3
  chain := NeuralNetwork.ANNChain.cons multiTaskHiddenLayer
    (NeuralNetwork.ANNChain.single multiTaskOutLayer)

theorem multiTaskNet_hasPosDims : multiTaskNet.HasPosDims := by
  simp [multiTaskNet]

theorem multiTaskNet_paramCount :
    multiTaskNet.paramCount = 8 * (3 + 64 * 64 + 1) + 3 * (8 + 1) := by
  simp [multiTaskNet, multiTaskHiddenLayer, multiTaskOutLayer]

/-- Target end-effector attractor `(0.4, 0.4, 0.52)` in `ℝ³` matching Fig. 2 of
`arXiv:2305.12886v1`. -/
noncomputable def multiTaskTarget : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 / 5, 2 / 5, 13 / 25]

/-- Three demonstrated trajectories (`K = 3`: sinusoidal, linear, curvilinear) of length `M`
paired with `64 × 64` grayscale sign images, all terminating at `multiTaskTarget`. -/
noncomputable def multiTaskDemos {M : ℕ} :
    Fin 3 → Fin M → StateSplit 3 (64 * 64) :=
  fun k t ↦
    let α : ℝ :=
      if t.1 = M - 1 then 0
      else ((M - 1 - t.1 : ℕ) : ℝ) / (M : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 3) := match k with
      | 0 => WithLp.toLp 2 ![11 / 20, 0, 13 / 25]
      | 1 => WithLp.toLp 2 ![11 / 20, 0, 1 / 2]
      | 2 => WithLp.toLp 2 ![3 / 5, -(1 / 10), 11 / 20]
    let img : EuclideanSpace ℝ (Fin (64 * 64)) :=
      WithLp.toLp 2 fun p ↦ if p.1 % 3 = k.1 then 1 else 0
    ((1 - α) • multiTaskTarget + α • x₀, img)

/-- Concrete unconstrained `NeuralAndpParams` for the Section 5.1 multi-task image-conditioned
experiment (`N = 3`, `d_c = 3`, `d_nc = 64 * 64 = 4096`) with `Real.tanh` activation and
softmax output layer. -/
noncomputable def multiTaskAndpParams {M : ℕ} (hM : 0 < M) :
    NeuralAndpParams 3 3 (64 * 64) :=
  NeuralAndpParams.ofDemos multiTaskCholeskyCoords multiTaskSkewMatrices
    (annLogits multiTaskNet Real.tanh rfl rfl) multiTaskDemos hM

/-- The demonstration-derived attractor of `multiTaskAndpParams` equals `multiTaskTarget`. -/
theorem multiTaskAndp_attractor_eq {M : ℕ} (hM : 0 < M) :
    (multiTaskAndpParams hM).attractor = multiTaskTarget := by
  dsimp only [multiTaskAndpParams]
  rw [NeuralAndpParams.ofDemos_attractor]
  refine demoMeanAttractor_eq_of_terminal_eq (by decide : 0 < 3) multiTaskDemos hM
    multiTaskTarget fun k ↦ ?_
  simp [multiTaskDemos]

/-- The elementary matrix `A₀` of `multiTaskAndpParams` is genuinely non-symmetric (`A₀ ≠ A₀ᵀ`),
confirming non-trivial skew-symmetric rotational dynamics. -/
theorem multiTaskAndp_matrix_nonSymmetric {M : ℕ} (hM : 0 < M) :
    (multiTaskAndpParams hM).toAndpPolicy.matrices 0 ≠
      ((multiTaskAndpParams hM).toAndpPolicy.matrices 0)ᵀ := by
  intro h
  have h01 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 0 1) h
  dsimp only [multiTaskAndpParams] at h01
  rw [NeuralAndpParams.toAndpPolicy_matrices, NeuralAndpParams.ofDemos_cholParams,
    NeuralAndpParams.ofDemos_skewParams, unconstrainedAndpMatrix_def, choleskyAndpMatrix_def,
    expDiagLowerTriangular_coe] at h01
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Fin.sum_univ_three] at h01
  have h00 : (0 : Fin 3) ≤ 0 := le_rfl
  have h10 : (0 : Fin 3) ≤ 1 := by decide
  have h01' : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h11 : (1 : Fin 3) ≤ 1 := le_rfl
  have h12 : (1 : Fin 3) < 2 := by decide
  rw [TauCeti.lowerTriangleMatrix_apply_of_le _ h00,
    TauCeti.lowerTriangleMatrix_apply_of_lt _ h01',
    TauCeti.lowerTriangleMatrix_apply_of_lt _ h02,
    TauCeti.lowerTriangleMatrix_apply_of_le _ h10,
    TauCeti.lowerTriangleMatrix_apply_of_le _ h11,
    TauCeti.lowerTriangleMatrix_apply_of_lt _ h12] at h01
  simp only [expDiagLowerCoordinates_def] at h01
  dsimp only [multiTaskCholeskyCoords, multiTaskSkewMatrices] at h01
  norm_num at h01

/-- The velocity field of `multiTaskAndpParams` is `C^∞` smooth (`ContDiff ℝ ⊤`). -/
theorem multiTaskAndp_contDiff_field {M : ℕ} (hM : 0 < M) :
    ContDiff ℝ ⊤ (multiTaskAndpParams hM).toAndpPolicy.field := by
  refine (multiTaskAndpParams hM).toAndpPolicy.contDiff_field fun i ↦ ?_
  exact contDiff_annSoftmaxWeights multiTaskNet NeuralNetwork.contDiff_tanh rfl rfl i

/-- **Global Exponential Stability of the Multi-Task Image-Conditioned ANDP**:
there exists `rate > 0` such that for **every** `64 × 64` grayscale image stream
`xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64))`, all trajectories converge exponentially at rate
`rate` to `multiTaskTarget`. -/
theorem multiTaskAndp_exponentially_stable {M : ℕ} (hM : 0 < M) :
    ∃ rate > 0, ∀ xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64)),
      IsExponentiallyStable multiTaskTarget rate
        (IsAndpTrajectory (multiTaskAndpParams hM).toAndpPolicy · xnc) := by
  simpa [multiTaskAndp_attractor_eq hM] using
    neuralAndp_exponentially_stable (by decide : 0 < 3) (multiTaskAndpParams hM)

/-- **Global Asymptotic Stability of the Multi-Task Image-Conditioned ANDP** for any image
trajectory `xnc`. -/
theorem multiTaskAndp_asymptotically_stable {M : ℕ} (hM : 0 < M)
    (xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64))) :
    IsAsymptoticallyStable multiTaskTarget
      (IsAndpTrajectory (multiTaskAndpParams hM).toAndpPolicy · xnc) := by
  obtain ⟨_, _, hrate⟩ := multiTaskAndp_exponentially_stable hM
  exact (hrate xnc).isAsymptoticallyStable

/-- Image stream switching abruptly from the linear-task sign image `imgLine` to the
sinusoidal-task sign image `imgSine` at `t = 1s` (Section 5.1, Fig. 3). -/
noncomputable def imageSwitchStream
    (imgLine imgSine : EuclideanSpace ℝ (Fin (64 * 64))) :
    ℝ → EuclideanSpace ℝ (Fin (64 * 64)) :=
  fun t ↦ if t < 1 then imgLine else imgSine

/-- Integer-second switching schedule `k ↦ k` (`t₀ = 0`, `t₁ = 1`, ...). -/
noncomputable def unitSwitchSchedule : ℕ → ℝ := fun k ↦ (k : ℝ)

/-- **Mid-Trajectory Image-Switching Reactiveness and Stability (`t = 1s`, Fig. 3)**:
when the displayed task image switches instantaneously at `t = 1s` from `imgLine` to `imgSine`,
every continuous piecewise-smooth ANDP trajectory decays exponentially to `multiTaskTarget` with
no overshoot outside the initial ball. -/
theorem multiTaskAndp_imageSwitch_stable {M : ℕ} (hM : 0 < M) :
    ∃ rate > 0, ∀ (imgLine imgSine : EuclideanSpace ℝ (Fin (64 * 64)))
      (xc : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAndpPiecewiseTrajectory (multiTaskAndpParams hM).toAndpPolicy
        unitSwitchSchedule xc (imageSwitchStream imgLine imgSine) →
      (∀ t ≥ 0,
          ‖xc t - multiTaskTarget‖ ≤ Real.exp (-rate * t) * ‖xc 0 - multiTaskTarget‖) ∧
        Tendsto xc atTop (𝓝 multiTaskTarget) := by
  have hN : 0 < 3 := by decide
  obtain ⟨rate, hrate, hpiece⟩ := andp_piecewise_exponentially_stable hN
    (multiTaskAndpParams hM).toAndpPolicy
    (multiTaskAndpParams hM).posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
    zero_lt_one
    (fun x ↦ (sum_softmaxWeights hN _ x).ge)
  rw [NeuralAndpParams.toAndpPolicy_attractor, multiTaskAndp_attractor_eq hM] at hpiece
  refine ⟨rate, hrate, fun imgLine imgSine xc hxc ↦ hpiece unitSwitchSchedule ?_ ?_ Nat.cast_zero
    (imageSwitchStream imgLine imgSine) xc hxc⟩
  · intro a b hab
    exact Nat.cast_le.mpr hab
  · exact tendsto_natCast_atTop_atTop

/-- **Image-Switching Trajectory Witness (`t = 1s`, Fig. 3)**: for any two `64 × 64` grayscale
images `imgLine, imgSine` and any initial position `xc₀ ∈ ℝ³`, there exists a continuous
piecewise-smooth trajectory `xc` starting at `xc₀` under `imageSwitchStream imgLine imgSine` that
converges exponentially to `multiTaskTarget`. -/
theorem multiTaskAndp_imageSwitch_exists_trajectory {M : ℕ} (hM : 0 < M)
    (imgLine imgSine : EuclideanSpace ℝ (Fin (64 * 64)))
    (xc₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ rate > 0, ∃ xc : ℝ → EuclideanSpace ℝ (Fin 3),
      xc 0 = xc₀ ∧
      IsAndpPiecewiseTrajectory (multiTaskAndpParams hM).toAndpPolicy
        unitSwitchSchedule xc (imageSwitchStream imgLine imgSine) ∧
      (∀ t ≥ 0,
        ‖xc t - multiTaskTarget‖ ≤ Real.exp (-rate * t) * ‖xc 0 - multiTaskTarget‖) ∧
      Tendsto xc atTop (𝓝 multiTaskTarget) := by
  have hN : 0 < 3 := by decide
  obtain ⟨xc, hx0, htraj⟩ := exists_andpPiecewiseTrajectory_of_two_modes
    (multiTaskAndpParams hM).toAndpPolicy
    (multiTaskAndpParams hM).posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
    (contDiff_softmaxWeights _
      (contDiff_annLogits multiTaskNet NeuralNetwork.contDiff_tanh rfl rfl))
    zero_lt_one imgLine imgSine unitSwitchSchedule
    (fun _ _ h ↦ Nat.cast_le.mpr h) Nat.cast_zero Nat.cast_one xc₀
  obtain ⟨rate, hrate, hstab⟩ := multiTaskAndp_imageSwitch_stable hM
  obtain ⟨hbound, htend⟩ := hstab imgLine imgSine xc htraj
  exact ⟨rate, hrate, xc, hx0, htraj, hbound, htend⟩

/-- Force-perturbation schedule `k ↦ 5 * k` (`t₀ = 0s`, `t₁ = 5s`, `t₂ = 10s`, ...) matching the
impulsive external force perturbations applied at `t = 0s` and `t = 5s` in Fig. 4. -/
noncomputable def forcePerturbSchedule : ℕ → ℝ := fun k ↦ 5 * (k : ℝ)

/-- **Resilience Under Impulsive External Force Perturbations (`t = 0s` and `t = 5s`, Fig. 4)**:
across external perturbations at `t = 0s` and `t = 5s`, every continuous piecewise
right-differentiable ANDP trajectory decays exponentially to `multiTaskTarget`. -/
theorem multiTaskAndp_forcePerturb_stable {M : ℕ} (hM : 0 < M) :
    ∃ rate > 0, ∀ (xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64)))
      (xc : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAndpPiecewiseTrajectory (multiTaskAndpParams hM).toAndpPolicy
        forcePerturbSchedule xc xnc →
      (∀ t ≥ 0,
          ‖xc t - multiTaskTarget‖ ≤ Real.exp (-rate * t) * ‖xc 0 - multiTaskTarget‖) ∧
        Tendsto xc atTop (𝓝 multiTaskTarget) := by
  have hN : 0 < 3 := by decide
  obtain ⟨rate, hrate, hpiece⟩ := andp_piecewise_exponentially_stable hN
    (multiTaskAndpParams hM).toAndpPolicy
    (multiTaskAndpParams hM).posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
    zero_lt_one
    (fun x ↦ (sum_softmaxWeights hN _ x).ge)
  rw [NeuralAndpParams.toAndpPolicy_attractor, multiTaskAndp_attractor_eq hM] at hpiece
  refine ⟨rate, hrate, fun xnc xc hxc ↦ hpiece forcePerturbSchedule ?_ ?_
    (by simp [forcePerturbSchedule]) xnc xc hxc⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (by norm_num)
  · exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)

/-- Planar `d_c = 2` (`x = {I, x, y}`) multi-task image-conditioned ANDP asymptotic stability,
matching the inline 2D state notation in Section 5.1. -/
theorem planarMultiTaskAndp_asymptotically_stable {K M : ℕ} (hM : 0 < M)
    (cholParams : Fin 3 → TauCeti.lowerTriangle 2 → ℝ)
    (skewParams : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (net : NeuralNetwork.ANN) (hin : net.inDim = 2 + 64 * 64) (hout : net.outDim = 3)
    (demos : Fin K → Fin M → StateSplit 2 (64 * 64))
    (xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64))) :
    IsAsymptoticallyStable (demoMeanAttractor demos hM)
      (IsAndpTrajectory
        (NeuralAndpParams.ofDemos cholParams skewParams
          (annLogits net Real.tanh hin hout) demos hM).toAndpPolicy · xnc) :=
  neuralAndp_ofDemos_asymptotically_stable (by decide : 0 < 3) cholParams skewParams
    (annLogits net Real.tanh hin hout) demos hM xnc

/-- **Global Forward Trajectory Existence for the Multi-Task Image-Conditioned ANDP**:
for any constant `64 × 64` grayscale image `img` and initial end-effector position `xc₀ ∈ ℝ³`,
there exists a global forward trajectory `xc` starting at `xc₀`, classically differentiable
(`HasDerivAt`) for `t > 0`, solving the multi-task ANDP ODE, and converging to
`multiTaskTarget`. -/
theorem multiTaskAndp_exists_trajectory {M : ℕ} (hM : 0 < M)
    (img : EuclideanSpace ℝ (Fin (64 * 64)))
    (xc₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin 3),
      xc 0 = xc₀ ∧
      (∀ t > 0, HasDerivAt xc ((multiTaskAndpParams hM).toAndpPolicy.field (xc t, img)) t) ∧
      IsAndpTrajectory (multiTaskAndpParams hM).toAndpPolicy xc (fun _ ↦ img) ∧
      Tendsto xc atTop (𝓝 multiTaskTarget) := by
  obtain ⟨xc, hx0, hderiv, htraj⟩ :=
    neuralAndp_exists_trajectory (by decide : 0 < 3) (multiTaskAndpParams hM)
      (contDiff_annLogits multiTaskNet NeuralNetwork.contDiff_tanh rfl rfl) img xc₀
  exact ⟨xc, hx0, hderiv, htraj,
    (multiTaskAndp_asymptotically_stable hM (fun _ ↦ img)).2 xc htraj⟩

/-- **Discontinuous Two-Impulse Force-Perturbation Witness (`t = 0s` and `t = 5s`, Fig. 4)**:
for any nonzero external force impulse `Δx ≠ 0` applied at `t = 5s` (`impulses := ![0, 5]`), there
exist a decay rate `rate > 0`, an impulsive trajectory `xc`, and an unperturbed trajectory `x₁`
starting at `xc₀` such that `xc` coincides with `x₁` on `[0, 5)`, jumps discontinuously at
`t = 5` (`xc 5 = x₁ 5 + Δx` and `xc 5 ≠ x₁ 5`), and decays exponentially to `multiTaskTarget` for
all `t ≥ 5`. -/
theorem multiTaskAndp_forcePerturb_impulsive_witness {M : ℕ} (hM : 0 < M)
    (img : EuclideanSpace ℝ (Fin (64 * 64)))
    (xc₀ Δx : EuclideanSpace ℝ (Fin 3)) (hΔ : Δx ≠ 0) :
    ∃ rate > 0, ∃ xc x₁ : ℝ → EuclideanSpace ℝ (Fin 3),
      xc 0 = xc₀ ∧
      x₁ 0 = xc₀ ∧
      IsImpulsiveAndpTrajectory (multiTaskAndpParams hM).toAndpPolicy
        ![0, 5] xc (fun _ ↦ img) ∧
      IsAndpTrajectory (multiTaskAndpParams hM).toAndpPolicy x₁ (fun _ ↦ img) ∧
      Set.EqOn xc x₁ (Set.Ico 0 5) ∧
      xc 5 = x₁ 5 + Δx ∧
      xc 5 ≠ x₁ 5 ∧
      (∀ t ≥ 5,
        ‖xc t - multiTaskTarget‖ ≤
          Real.exp (-rate * (t - 5)) * ‖xc 5 - multiTaskTarget‖) ∧
      Tendsto xc atTop (𝓝 multiTaskTarget) := by
  have hN : 0 < 3 := by decide
  obtain ⟨rate, hrate, himp⟩ := andp_impulsive_exponentially_stable hN
    (multiTaskAndpParams hM).toAndpPolicy
    (multiTaskAndpParams hM).posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
    zero_lt_one
    (fun x ↦ (sum_softmaxWeights hN _ x).ge)
  rw [NeuralAndpParams.toAndpPolicy_attractor, multiTaskAndp_attractor_eq hM] at himp
  obtain ⟨xc, hxc_0, hxc_imp, x₁, hx₁_0, hx₁_traj, heqOn, hjump⟩ :=
    exists_andpImpulsiveTrajectory_of_two_impulses
      (multiTaskAndpParams hM).toAndpPolicy
      (multiTaskAndpParams hM).posDef_matrices_add_transpose
      (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
      (contDiff_softmaxWeights _
        (contDiff_annLogits multiTaskNet NeuralNetwork.contDiff_tanh rfl rfl))
      (by norm_num : (0 : ℝ) < 5) img xc₀ Δx
  obtain ⟨hdecay, htend⟩ := himp 1 ![0, 5] (fun _ ↦ img) xc hxc_imp
  have h5 : (![0, 5] : Fin 2 → ℝ) (Fin.last 1) = 5 := rfl
  rw [h5] at hdecay
  have hne : xc 5 ≠ x₁ 5 := by
    intro h
    rw [hjump, add_eq_left] at h
    exact hΔ h
  exact ⟨rate, hrate, xc, x₁, hxc_0, hx₁_0, hxc_imp, hx₁_traj, heqOn, hjump, hne, hdecay, htend⟩

/-! #### LeNet-Style 2D Convolutional Weight Architecture (Section 5.1) -/

/-- Index equivalence flattening 3D `(channel, height, width)` tensor coordinates into `Fin (ch
* h * w)`. -/
def feature2DIndexEquiv (ch h w : ℕ) : (Fin ch × Fin h) × Fin w ≃ Fin (ch * h * w) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin w))).trans finProdFinEquiv

/-- Vector equivalence flattening 3D `(channel, height, width)` feature maps into flat `Fin (ch
* h * w) → ℝ` vectors. -/
def feature2DVectorEquiv (ch h w : ℕ) :
    (Fin ch → Fin h → Fin w → ℝ) ≃ (Fin (ch * h * w) → ℝ) where
  toFun f idx :=
    let p := (feature2DIndexEquiv ch h w).symm idx
    f p.1.1 p.1.2 p.2
  invFun v c r col := v (feature2DIndexEquiv ch h w ((c, r), col))
  left_inv f := by
    ext c r col
    simp [feature2DIndexEquiv]
  right_inv v := by
    ext idx
    exact congrArg v ((feature2DIndexEquiv ch h w).apply_symm_apply idx)

/-- 2D convolutional filter bank with `inCh` input channels, `outCh` output channels, and `kH ×
kW` kernels. -/
structure Conv2DLayer (inCh outCh kH kW : ℕ) where
  /-- Convolutional kernel weights `(outCh, kH, kW, inCh)`. -/
  kernel : Fin outCh → Fin kH → Fin kW → Fin inCh → ℝ
  /-- Per-channel bias terms. -/
  bias : Fin outCh → ℝ

/-- Lower a strided 2D convolutional layer with padding `(padH, padW)` and stride `(strideH,
strideW)`
to an equivalent affine layer on flattened feature maps. -/
def Conv2DLayer.toAffineLayer {inCh outCh kH kW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW)
    (inH inW padH padW strideH strideW outH outW : ℕ) :
    NeuralNetwork.AffineLayer (inCh * inH * inW) (outCh * outH * outW) where
  weight := Matrix.of fun outIdx inIdx ↦
    let ((o, oh), ow) := (feature2DIndexEquiv outCh outH outW).symm outIdx
    let ((c, ih), iw) := (feature2DIndexEquiv inCh inH inW).symm inIdx
    if h1 : oh.1 * strideH ≤ ih.1 + padH ∧ ih.1 + padH < oh.1 * strideH + kH then
      if h2 : ow.1 * strideW ≤ iw.1 + padW ∧ iw.1 + padW < ow.1 * strideW + kW then
        L.kernel o ⟨ih.1 + padH - oh.1 * strideH, by omega⟩
          ⟨iw.1 + padW - ow.1 * strideW, by omega⟩ c
      else 0
    else 0
  bias outIdx :=
    let ((o, _), _) := (feature2DIndexEquiv outCh outH outW).symm outIdx
    L.bias o

/-- Chain of strided 2D convolutional layers represented via their flattened affine realizations. -/
inductive Conv2DChain : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type where
  | single {inCh inH inW outCh outH outW : ℕ} :
      NeuralNetwork.AffineLayer (inCh * inH * inW) (outCh * outH * outW) →
      Conv2DChain inCh inH inW outCh outH outW
  | cons {inCh inH inW midCh midH midW outCh outH outW : ℕ} :
      NeuralNetwork.AffineLayer (inCh * inH * inW) (midCh * midH * midW) →
      Conv2DChain midCh midH midW outCh outH outW →
      Conv2DChain inCh inH inW outCh outH outW

/-- 2D convolutional neural network backbone mapping `(inCh, inH, inW)` tensors to `(outCh,
outH, outW)` tensors. -/
structure Conv2DNet (inCh inH inW outCh outH outW : ℕ) where
  /-- Sequence of convolutional layers. -/
  chain : Conv2DChain inCh inH inW outCh outH outW

/-- Convert a `Conv2DChain` into a `NeuralNetwork.ANNChain`. -/
def Conv2DChain.toANNChain :
    {inCh inH inW outCh outH outW : ℕ} →
    Conv2DChain inCh inH inW outCh outH outW →
    NeuralNetwork.ANNChain (inCh * inH * inW) (outCh * outH * outW)
  | _, _, _, _, _, _, Conv2DChain.single L => NeuralNetwork.ANNChain.single L
  | _, _, _, _, _, _, Conv2DChain.cons L rest => NeuralNetwork.ANNChain.cons L rest.toANNChain

/-- Lower a `Conv2DNet` to an equivalent `NeuralNetwork.ANN` on flattened feature vectors. -/
def Conv2DNet.toANN {inCh inH inW outCh outH outW : ℕ}
    (cnn : Conv2DNet inCh inH inW outCh outH outW) : NeuralNetwork.ANN where
  inDim := inCh * inH * inW
  outDim := outCh * outH * outW
  chain := cnn.chain.toANNChain

/-- Evaluate a `Conv2DNet` with scalar activation `act` on a 3D input tensor. -/
def Conv2DNet.realize {inCh inH inW outCh outH outW : ℕ}
    (cnn : Conv2DNet inCh inH inW outCh outH outW) (act : ℝ → ℝ)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) :
    Fin outCh → Fin outH → Fin outW → ℝ :=
  (feature2DVectorEquiv outCh outH outW).symm
    (cnn.toANN.realize act (feature2DVectorEquiv inCh inH inW x))

lemma Conv2DNet.realize_toANN {inCh inH inW outCh outH outW : ℕ}
    (cnn : Conv2DNet inCh inH inW outCh outH outW) (act : ℝ → ℝ)
    (x : Fin inCh → Fin inH → Fin inW → ℝ) :
    feature2DVectorEquiv outCh outH outW (cnn.realize act x) =
      cnn.toANN.realize act (feature2DVectorEquiv inCh inH inW x) := by
  dsimp only [Conv2DNet.realize]
  exact (feature2DVectorEquiv outCh outH outW).apply_symm_apply _

/-- First `4 × 4` convolutional filter bank (`1 → 2` channels) of the Section 5.1 LeNet-style
image encoder on `64 × 64` grayscale images. -/
noncomputable def multiTaskCnnConv1 : Conv2DLayer 1 2 4 4 where
  kernel o kh kw _ :=
    if o.1 = 0 then
      if kh.1 < 2 then 1 / 4 else -(1 / 4)
    else
      if kw.1 < 2 then 1 / 4 else -(1 / 4)
  bias := ![0, 1 / 10]

/-- Second `4 × 4` convolutional filter bank (`2 → 4` channels) of the Section 5.1 LeNet-style
image encoder. -/
noncomputable def multiTaskCnnConv2 : Conv2DLayer 2 4 4 4 where
  kernel o kh kw c :=
    if o.1 % 2 = c.1 then
      ((kh.1 + 1 : ℕ) : ℝ) / 16 - ((kw.1 : ℕ) : ℝ) / 32
    else
      -(1 / 16)
  bias := ![1 / 10, 0, -(1 / 10), 1 / 20]

/-- Two-stage strided 2D convolutional backbone mapping `1 × 64 × 64` grayscale images through
`(64 - 4) / 4 + 1 = 16` and `(16 - 4) / 4 + 1 = 4` spatial stages to `4 × 4 × 4 = 64` spatial
features. -/
noncomputable def multiTaskCnnBackbone : Conv2DNet 1 64 64 4 4 4 where
  chain := Conv2DChain.cons
    (multiTaskCnnConv1.toAffineLayer 64 64 0 0 4 4 16 16)
    (Conv2DChain.single
      (multiTaskCnnConv2.toAffineLayer 16 16 0 0 4 4 4 4))

/-- Logit vector `Ψ(x_c, x_nc) ∈ ℝ^N` produced by evaluating a 2D convolutional backbone
`cnn : Conv2DNet 1 64 64 outCh outH outW` on a `64 × 64` grayscale image `x_nc`,
flattening via `feature2DVectorEquiv`, concatenating with `x_c` via `Fin.append`, and applying a
fully-connected `NeuralNetwork.ANN` head. -/
def cnnMlpLogits {N d_c outCh outH outW : ℕ}
    (cnn : Conv2DNet 1 64 64 outCh outH outW)
    (head : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : head.inDim = d_c + outCh * outH * outW) (hout : head.outDim = N)
    (x : StateSplit d_c (64 * 64)) : Fin N → ℝ :=
  head.realizeAt act hin hout
    (Fin.append x.1.ofLp
      (feature2DVectorEquiv outCh outH outW
        (cnn.realize act ((feature2DVectorEquiv 1 64 64).symm x.2.ofLp))))

/-- Whenever the scalar activation `act : ℝ → ℝ` is `ContDiff ℝ r`, every coordinate of
`cnnMlpLogits cnn head act hin hout` is `ContDiff ℝ r` on `StateSplit d_c (64 * 64)`. -/
theorem contDiff_cnnMlpLogits {N d_c outCh outH outW : ℕ}
    (cnn : Conv2DNet 1 64 64 outCh outH outW)
    (head : NeuralNetwork.ANN) {r : WithTop ℕ∞} {act : ℝ → ℝ} (hact : ContDiff ℝ r act)
    (hin : head.inDim = d_c + outCh * outH * outW) (hout : head.outDim = N) (j : Fin N) :
    ContDiff ℝ r (fun x ↦ cnnMlpLogits cnn head act hin hout x j) := by
  have hfun : (fun x : StateSplit d_c (64 * 64) ↦ cnnMlpLogits cnn head act hin hout x j) =
      fun x : StateSplit d_c (64 * 64) ↦
        head.realizeAt act hin hout
          (Fin.append x.1.ofLp (cnn.toANN.realize act x.2.ofLp)) j := by
    ext x
    dsimp only [cnnMlpLogits]
    rw [cnn.realize_toANN act ((feature2DVectorEquiv 1 64 64).symm x.2.ofLp),
      (feature2DVectorEquiv 1 64 64).apply_symm_apply x.2.ofLp]
  rw [hfun]
  let appendLM : (Fin d_c → ℝ) × (Fin (outCh * outH * outW) → ℝ) →ₗ[ℝ]
      (Fin (d_c + outCh * outH * outW) → ℝ) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      map_add' := fun p q ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;>
          simp [Fin.append_left, Fin.append_right]
      map_smul' := fun c p ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;>
          simp [Fin.append_left, Fin.append_right] }
  have hofLp₁ : ContDiff ℝ r (fun y : EuclideanSpace ℝ (Fin d_c) ↦ y.ofLp) :=
    PiLp.contDiff_ofLp (p := 2)
  have hofLp₂ : ContDiff ℝ r (fun y : EuclideanSpace ℝ (Fin (64 * 64)) ↦ y.ofLp) :=
    PiLp.contDiff_ofLp (p := 2)
  have hx1 : ContDiff ℝ r (fun x : StateSplit d_c (64 * 64) ↦ x.1.ofLp) :=
    hofLp₁.comp contDiff_fst
  have hx2 : ContDiff ℝ r (fun x : StateSplit d_c (64 * 64) ↦ cnn.toANN.realize act x.2.ofLp) :=
    (cnn.toANN.contDiff_realize hact).comp (hofLp₂.comp contDiff_snd)
  have happend : ContDiff ℝ r (fun x : StateSplit d_c (64 * 64) ↦
      Fin.append x.1.ofLp (cnn.toANN.realize act x.2.ofLp)) :=
    appendLM.toContinuousLinearMap.contDiff.comp (hx1.prodMk hx2)
  have hhead : ContDiff ℝ r (fun x : StateSplit d_c (64 * 64) ↦
      head.realizeAt act hin hout
        (Fin.append x.1.ofLp (cnn.toANN.realize act x.2.ofLp))) :=
    (head.contDiff_realizeAt hact hin hout).comp happend
  exact (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).comp hhead

/-- Hidden fully-connected affine layer `ℝ^{3 + 64} → ℝ⁸` fusing the 3D end-effector state with
the `4 × 4 × 4 = 64` spatial features from `multiTaskCnnBackbone`. -/
noncomputable def multiTaskCnnHiddenLayer :
    NeuralNetwork.AffineLayer (3 + 4 * 4 * 4) 8 where
  weight := Matrix.of fun h k ↦
    if k.1 < 3 then ((h.1 + 1 : ℕ) : ℝ) / 10
    else if k.1 % 8 = h.1 then 1 / 16 else 0
  bias := fun h ↦ ((h.1 : ℝ) - 3) / 10

/-- Output fully-connected affine layer `ℝ⁸ → ℝ³` of `multiTaskCnnHead`. -/
noncomputable def multiTaskCnnOutLayer : NeuralNetwork.AffineLayer 8 3 where
  weight := Matrix.of fun i h ↦
    if i.1 = h.1 % 3 then 1 / 2 else -(1 / 8)
  bias := ![1 / 10, 0, -(1 / 10)]

/-- Fully-connected classification/weighting head `ℝ^{3 + 64} → ℝ⁸ → ℝ³` paired with
`multiTaskCnnBackbone`. -/
noncomputable def multiTaskCnnHead : NeuralNetwork.ANN where
  inDim := 3 + 4 * 4 * 4
  outDim := 3
  chain := NeuralNetwork.ANNChain.cons multiTaskCnnHiddenLayer
    (NeuralNetwork.ANNChain.single multiTaskCnnOutLayer)

theorem multiTaskCnnHead_hasPosDims : multiTaskCnnHead.HasPosDims := by
  simp [multiTaskCnnHead]

/-- Concrete unconstrained `NeuralAndpParams` for the Section 5.1 LeNet-style CNN + MLP
multi-task policy (`N = 3`, `d_c = 3`, `d_nc = 64 * 64 = 4096`) with `Real.tanh` activation and
softmax output layer. -/
noncomputable def multiTaskCnnAndpParams {M : ℕ} (hM : 0 < M) :
    NeuralAndpParams 3 3 (64 * 64) :=
  NeuralAndpParams.ofDemos multiTaskCholeskyCoords multiTaskSkewMatrices
    (cnnMlpLogits multiTaskCnnBackbone multiTaskCnnHead Real.tanh rfl rfl) multiTaskDemos hM

/-- The demonstration-derived attractor of `multiTaskCnnAndpParams` equals `multiTaskTarget`. -/
theorem multiTaskCnnAndp_attractor_eq {M : ℕ} (hM : 0 < M) :
    (multiTaskCnnAndpParams hM).attractor = multiTaskTarget := by
  dsimp only [multiTaskCnnAndpParams]
  rw [NeuralAndpParams.ofDemos_attractor]
  refine demoMeanAttractor_eq_of_terminal_eq (by decide : 0 < 3) multiTaskDemos hM
    multiTaskTarget fun k ↦ ?_
  simp [multiTaskDemos]

/-- The velocity field of `multiTaskCnnAndpParams` is `C^∞` smooth (`ContDiff ℝ ⊤`). -/
theorem multiTaskCnnAndp_contDiff_field {M : ℕ} (hM : 0 < M) :
    ContDiff ℝ ⊤ (multiTaskCnnAndpParams hM).toAndpPolicy.field := by
  refine (multiTaskCnnAndpParams hM).toAndpPolicy.contDiff_field fun i ↦ ?_
  exact contDiff_softmaxWeights _
    (contDiff_cnnMlpLogits multiTaskCnnBackbone multiTaskCnnHead
      NeuralNetwork.contDiff_tanh rfl rfl) i

/-- **Global Exponential Stability of the LeNet-Style CNN Multi-Task ANDP**:
there exists `rate > 0` such that for **every** `64 × 64` grayscale image stream `xnc`, all
trajectories converge exponentially at rate `rate` to `multiTaskTarget`. -/
theorem multiTaskCnnAndp_exponentially_stable {M : ℕ} (hM : 0 < M) :
    ∃ rate > 0, ∀ xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64)),
      IsExponentiallyStable multiTaskTarget rate
        (IsAndpTrajectory (multiTaskCnnAndpParams hM).toAndpPolicy · xnc) := by
  simpa [multiTaskCnnAndp_attractor_eq hM] using
    neuralAndp_exponentially_stable (by decide : 0 < 3) (multiTaskCnnAndpParams hM)

/-- **Global Asymptotic Stability of the LeNet-Style CNN Multi-Task ANDP** for any image
trajectory `xnc`. -/
theorem multiTaskCnnAndp_asymptotically_stable {M : ℕ} (hM : 0 < M)
    (xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64))) :
    IsAsymptoticallyStable multiTaskTarget
      (IsAndpTrajectory (multiTaskCnnAndpParams hM).toAndpPolicy · xnc) := by
  obtain ⟨_, _, hrate⟩ := multiTaskCnnAndp_exponentially_stable hM
  exact (hrate xnc).isAsymptoticallyStable

/-- **Global Forward Trajectory Existence for the LeNet-Style CNN Multi-Task ANDP**:
for any constant `64 × 64` grayscale image `img` and initial end-effector position `xc₀ ∈ ℝ³`,
there exists a global forward trajectory `xc` starting at `xc₀`, classically differentiable
(`HasDerivAt`) for `t > 0`, solving the CNN-ANDP ODE, and converging to `multiTaskTarget`. -/
theorem multiTaskCnnAndp_exists_trajectory {M : ℕ} (hM : 0 < M)
    (img : EuclideanSpace ℝ (Fin (64 * 64)))
    (xc₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin 3),
      xc 0 = xc₀ ∧
      (∀ t > 0, HasDerivAt xc ((multiTaskCnnAndpParams hM).toAndpPolicy.field (xc t, img)) t) ∧
      IsAndpTrajectory (multiTaskCnnAndpParams hM).toAndpPolicy xc (fun _ ↦ img) ∧
      Tendsto xc atTop (𝓝 multiTaskTarget) := by
  obtain ⟨xc, hx0, hderiv, htraj⟩ :=
    neuralAndp_exists_trajectory (by decide : 0 < 3) (multiTaskCnnAndpParams hM)
      (contDiff_cnnMlpLogits multiTaskCnnBackbone multiTaskCnnHead
        NeuralNetwork.contDiff_tanh rfl rfl) img xc₀
  exact ⟨xc, hx0, hderiv, htraj,
    (multiTaskCnnAndp_asymptotically_stable hM (fun _ ↦ img)).2 xc htraj⟩

/-- **Mid-Trajectory Image-Switching Reactiveness and Stability for the CNN Multi-Task ANDP**
(`t = 1s`, Fig. 3). -/
theorem multiTaskCnnAndp_imageSwitch_stable {M : ℕ} (hM : 0 < M) :
    ∃ rate > 0, ∀ (imgLine imgSine : EuclideanSpace ℝ (Fin (64 * 64)))
      (xc : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAndpPiecewiseTrajectory (multiTaskCnnAndpParams hM).toAndpPolicy
        unitSwitchSchedule xc (imageSwitchStream imgLine imgSine) →
      (∀ t ≥ 0,
          ‖xc t - multiTaskTarget‖ ≤ Real.exp (-rate * t) * ‖xc 0 - multiTaskTarget‖) ∧
        Tendsto xc atTop (𝓝 multiTaskTarget) := by
  have hN : 0 < 3 := by decide
  obtain ⟨rate, hrate, hpiece⟩ := andp_piecewise_exponentially_stable hN
    (multiTaskCnnAndpParams hM).toAndpPolicy
    (multiTaskCnnAndpParams hM).posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
    zero_lt_one
    (fun x ↦ (sum_softmaxWeights hN _ x).ge)
  rw [NeuralAndpParams.toAndpPolicy_attractor, multiTaskCnnAndp_attractor_eq hM] at hpiece
  refine ⟨rate, hrate, fun imgLine imgSine xc hxc ↦ hpiece unitSwitchSchedule ?_ ?_ Nat.cast_zero
    (imageSwitchStream imgLine imgSine) xc hxc⟩
  · intro a b hab
    exact Nat.cast_le.mpr hab
  · exact tendsto_natCast_atTop_atTop

/-- **Image-Switching Trajectory Witness for the CNN Multi-Task ANDP (`t = 1s`, Fig. 3)**:
for any two `64 × 64` grayscale images `imgLine, imgSine` and any initial position `xc₀ ∈ ℝ³`,
there exists a continuous piecewise-smooth trajectory `xc` starting at `xc₀` under
`imageSwitchStream imgLine imgSine` that converges exponentially to `multiTaskTarget`. -/
theorem multiTaskCnnAndp_imageSwitch_exists_trajectory {M : ℕ} (hM : 0 < M)
    (imgLine imgSine : EuclideanSpace ℝ (Fin (64 * 64)))
    (xc₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ rate > 0, ∃ xc : ℝ → EuclideanSpace ℝ (Fin 3),
      xc 0 = xc₀ ∧
      IsAndpPiecewiseTrajectory (multiTaskCnnAndpParams hM).toAndpPolicy
        unitSwitchSchedule xc (imageSwitchStream imgLine imgSine) ∧
      (∀ t ≥ 0,
        ‖xc t - multiTaskTarget‖ ≤ Real.exp (-rate * t) * ‖xc 0 - multiTaskTarget‖) ∧
      Tendsto xc atTop (𝓝 multiTaskTarget) := by
  have hN : 0 < 3 := by decide
  obtain ⟨xc, hx0, htraj⟩ := exists_andpPiecewiseTrajectory_of_two_modes
    (multiTaskCnnAndpParams hM).toAndpPolicy
    (multiTaskCnnAndpParams hM).posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
    (contDiff_softmaxWeights _
      (contDiff_cnnMlpLogits multiTaskCnnBackbone multiTaskCnnHead
        NeuralNetwork.contDiff_tanh rfl rfl))
    zero_lt_one imgLine imgSine unitSwitchSchedule
    (fun _ _ h ↦ Nat.cast_le.mpr h) Nat.cast_zero Nat.cast_one xc₀
  obtain ⟨rate, hrate, hstab⟩ := multiTaskCnnAndp_imageSwitch_stable hM
  obtain ⟨hbound, htend⟩ := hstab imgLine imgSine xc htraj
  exact ⟨rate, hrate, xc, hx0, htraj, hbound, htend⟩

/-- **Resilience Under Impulsive External Force Perturbations for the CNN Multi-Task ANDP**
(`t = 0s` and `t = 5s`, Fig. 4). -/
theorem multiTaskCnnAndp_forcePerturb_stable {M : ℕ} (hM : 0 < M) :
    ∃ rate > 0, ∀ (xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64)))
      (xc : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAndpPiecewiseTrajectory (multiTaskCnnAndpParams hM).toAndpPolicy
        forcePerturbSchedule xc xnc →
      (∀ t ≥ 0,
          ‖xc t - multiTaskTarget‖ ≤ Real.exp (-rate * t) * ‖xc 0 - multiTaskTarget‖) ∧
        Tendsto xc atTop (𝓝 multiTaskTarget) := by
  have hN : 0 < 3 := by decide
  obtain ⟨rate, hrate, hpiece⟩ := andp_piecewise_exponentially_stable hN
    (multiTaskCnnAndpParams hM).toAndpPolicy
    (multiTaskCnnAndpParams hM).posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN _ i x).le)
    zero_lt_one
    (fun x ↦ (sum_softmaxWeights hN _ x).ge)
  rw [NeuralAndpParams.toAndpPolicy_attractor, multiTaskCnnAndp_attractor_eq hM] at hpiece
  refine ⟨rate, hrate, fun xnc xc hxc ↦ hpiece forcePerturbSchedule ?_ ?_
    (by simp [forcePerturbSchedule]) xnc xc hxc⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (by norm_num)
  · exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)

/-- Planar `d_c = 2` (`x = {I, x, y}`) multi-task CNN-conditioned ANDP asymptotic stability,
matching the inline 2D state notation and LeNet backbone in Section 5.1. -/
theorem planarMultiTaskCnnAndp_asymptotically_stable {K M outCh outH outW : ℕ} (hM : 0 < M)
    (cholParams : Fin 3 → TauCeti.lowerTriangle 2 → ℝ)
    (skewParams : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (cnn : Conv2DNet 1 64 64 outCh outH outW)
    (head : NeuralNetwork.ANN) (hin : head.inDim = 2 + outCh * outH * outW)
    (hout : head.outDim = 3)
    (demos : Fin K → Fin M → StateSplit 2 (64 * 64))
    (xnc : ℝ → EuclideanSpace ℝ (Fin (64 * 64))) :
    IsAsymptoticallyStable (demoMeanAttractor demos hM)
      (IsAndpTrajectory
        (NeuralAndpParams.ofDemos cholParams skewParams
          (cnnMlpLogits cnn head Real.tanh hin hout) demos hM).toAndpPolicy · xnc) :=
  neuralAndp_ofDemos_asymptotically_stable (by decide : 0 < 3) cholParams skewParams
    (cnnMlpLogits cnn head Real.tanh hin hout) demos hM xnc

end MultiTaskImageExperiment

/-! ### 2. Section 5.2: Physical Robot 6-DOF End-Effector Pouring Task (`d_c = 6`, `d_nc = 0`) -/

section PouringRobotExperiment

/-- Unconstrained Cholesky coordinates for `N = 4` elementary 6-DOF dynamical systems on
end-effector pose `{x, y, z, r_x, r_y, r_z} ∈ ℝ⁶`, including off-diagonal translation-orientation
couplings. -/
noncomputable def pouringCholeskyCoords (i : Fin 4) (ij : TauCeti.lowerTriangle 6) : ℝ :=
  if ij.1.1 = ij.1.2 then
    ((i.1 : ℝ) - 1) / 8
  else if ij.1.1.1 = ij.1.2.1 + 3 then
    1 / 4
  else
    0

/-- Unconstrained skew-generating matrices `C_i ∈ ℝ^{6 × 6}` inducing rotational coupling between
vertical end-effector height `z` and pouring Euler orientation angles `{r_x, r_y, r_z}`. -/
noncomputable def pouringSkewMatrices (i : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 2 ∧ c.1 = 4 then ((i.1 + 1 : ℕ) : ℝ) / 5
    else if r.1 = 0 ∧ c.1 = 3 then -(1 / 5)
    else 0

/-- Hidden affine layer `ℝ⁶ → ℝ¹²` of `pouringNet`. -/
noncomputable def pouringHiddenLayer : NeuralNetwork.AffineLayer (6 + 0) 12 where
  weight := Matrix.of fun h k ↦
    if k.1 = h.1 % 6 then 1 / 2 else -(1 / 10)
  bias := fun h ↦ ((h.1 : ℝ) - 5) / 12

/-- Output affine layer `ℝ¹² → ℝ⁴` of `pouringNet`. -/
noncomputable def pouringOutLayer : NeuralNetwork.AffineLayer 12 4 where
  weight := Matrix.of fun i h ↦
    if i.1 = h.1 % 4 then 3 / 5 else -(1 / 8)
  bias := ![1 / 5, 0, -(1 / 10), 1 / 10]

/-- Concrete 2-layer feedforward neural network `Ψ : ℝ⁶ → ℝ¹² → ℝ⁴` for the 6-DOF end-effector
pouring policy (`d_c = 6`, `d_nc = 0`, `N = 4`). -/
noncomputable def pouringNet : NeuralNetwork.ANN where
  inDim := 6 + 0
  outDim := 4
  chain := NeuralNetwork.ANNChain.cons pouringHiddenLayer
    (NeuralNetwork.ANNChain.single pouringOutLayer)

theorem pouringNet_hasPosDims : pouringNet.HasPosDims := by
  simp [pouringNet]

/-- Unconstrained `NeuralAndpParams` for the Section 5.2 physical robot pouring task (`N = 4`,
`d_c = 6`, `d_nc = 0`) learned from `K = 3` kinesthetic demonstrations of length `M`. -/
noncomputable def pouringAndpParams {M : ℕ}
    (demos : Fin 3 → Fin M → StateSplit 6 0) (hM : 0 < M) :
    NeuralAndpParams 4 6 0 :=
  NeuralAndpParams.ofDemos pouringCholeskyCoords pouringSkewMatrices
    (annLogits pouringNet Real.tanh rfl rfl) demos hM

/-- The 6-DOF pouring ANDP velocity field is `C^∞` smooth (`ContDiff ℝ ⊤`). -/
theorem pouringAndp_contDiff_field {M : ℕ}
    (demos : Fin 3 → Fin M → StateSplit 6 0) (hM : 0 < M) :
    ContDiff ℝ ⊤ (pouringAndpParams demos hM).toAndpPolicy.field := by
  refine (pouringAndpParams demos hM).toAndpPolicy.contDiff_field fun i ↦ ?_
  exact contDiff_annSoftmaxWeights pouringNet NeuralNetwork.contDiff_tanh rfl rfl i

/-- **Global Exponential Stability of the 6-DOF Robot Pouring Policy**:
for any `K = 3` kinesthetic pouring demonstrations `demos` of length `M > 0`, there exists
`rate > 0` such that every 6-DOF pose trajectory `xc : ℝ → EuclideanSpace ℝ (Fin 6)` decays
exponentially at rate `rate` to the empirical mean terminal pouring pose
`demoMeanAttractor demos hM`. -/
theorem pouringAndp_exponentially_stable {M : ℕ}
    (demos : Fin 3 → Fin M → StateSplit 6 0) (hM : 0 < M) :
    ∃ rate > 0, IsExponentiallyStable (demoMeanAttractor demos hM) rate
      (IsAndpTrajectory (pouringAndpParams demos hM).toAndpPolicy · 0) := by
  obtain ⟨rate, hrate, hspec⟩ :=
    neuralAndp_exponentially_stable (by decide : 0 < 4) (pouringAndpParams demos hM)
  dsimp only [pouringAndpParams] at hspec
  rw [NeuralAndpParams.ofDemos_attractor] at hspec
  exact ⟨rate, hrate, hspec 0⟩

/-- **Global Asymptotic Stability of the 6-DOF Robot Pouring Policy** (`d_nc = 0`). -/
theorem pouringAndp_asymptotically_stable {M : ℕ}
    (demos : Fin 3 → Fin M → StateSplit 6 0) (hM : 0 < M) :
    IsAsymptoticallyStable (demoMeanAttractor demos hM)
      (IsAndpTrajectory (pouringAndpParams demos hM).toAndpPolicy · 0) := by
  obtain ⟨_, _, hexp⟩ := pouringAndp_exponentially_stable demos hM
  exact hexp.isAsymptoticallyStable

/-- **Global Forward Trajectory Existence for the 6-DOF Pouring Policy** (`d_nc = 0`):
for any `K = 3` demonstrations `demos` of length `M > 0` and any initial 6-DOF pose
`xc₀ : EuclideanSpace ℝ (Fin 6)`, there exists a global forward trajectory `xc` starting at
`xc₀`, classically differentiable (`HasDerivAt`) for `t > 0`, solving the pouring ANDP ODE,
and converging to `demoMeanAttractor demos hM`. -/
theorem pouringAndp_exists_trajectory {M : ℕ}
    (demos : Fin 3 → Fin M → StateSplit 6 0) (hM : 0 < M)
    (xc₀ : EuclideanSpace ℝ (Fin 6)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin 6),
      xc 0 = xc₀ ∧
      (∀ t > 0, HasDerivAt xc ((pouringAndpParams demos hM).toAndpPolicy.field (xc t, 0)) t) ∧
      IsAndpTrajectory (pouringAndpParams demos hM).toAndpPolicy xc 0 ∧
      Tendsto xc atTop (𝓝 (demoMeanAttractor demos hM)) := by
  obtain ⟨xc, hx0, hderiv, htraj⟩ :=
    neuralAndp_exists_trajectory (by decide : 0 < 4) (pouringAndpParams demos hM)
      (contDiff_annLogits pouringNet NeuralNetwork.contDiff_tanh rfl rfl) 0 xc₀
  exact ⟨xc, hx0, hderiv, htraj,
    (pouringAndp_asymptotically_stable demos hM).2 xc htraj⟩

/-- Concrete 6-DOF target end-effector pouring pose `{x, y, z, r_x, r_y, r_z} ∈ ℝ⁶` above the
bowl for the Section 5.2 physical robot pouring experiment. -/
noncomputable def pouringTarget : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1 / 2, 0, 3 / 10, 0, 2 / 3, 0]

/-- Concrete `K = 3` kinesthetic pouring demonstrations of length `M` in 6-DOF end-effector pose
space (`d_c = 6`, `d_nc = 0`), starting from three distinct initial robot configurations and
terminating at `pouringTarget`. -/
noncomputable def pouringDemos {M : ℕ} : Fin 3 → Fin M → StateSplit 6 0 :=
  fun k t ↦
    let α : ℝ :=
      if t.1 = M - 1 then 0
      else ((M - 1 - t.1 : ℕ) : ℝ) / (M : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 6) := match k with
      | 0 => WithLp.toLp 2 ![3 / 10, -(1 / 5), 9 / 20, 0, 0, 0]
      | 1 => WithLp.toLp 2 ![7 / 20, 1 / 5, 1 / 2, 1 / 10, 0, -(1 / 10)]
      | 2 => WithLp.toLp 2 ![1 / 4, 0, 11 / 20, -(1 / 10), 1 / 10, 0]
    ((1 - α) • pouringTarget + α • x₀, 0)

/-- For any trajectory length `M ≥ 2`, the three kinesthetic demonstrations in `pouringDemos`
start from pairwise distinct initial 6-DOF configurations. -/
theorem pouringDemos_initial_pairwise_ne {M : ℕ} (hM : 2 ≤ M) :
    Pairwise fun j k : Fin 3 ↦
      (pouringDemos (M := M) j ⟨0, by omega⟩).1 ≠
        (pouringDemos (M := M) k ⟨0, by omega⟩).1 := by
  intro j k hjk hEq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) hEq
  have hM0 : (0 : ℕ) ≠ M - 1 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hMpos.ne'
  fin_cases j <;> fin_cases k <;> simp_all [pouringDemos, pouringTarget]

/-- Concrete unconstrained `NeuralAndpParams` for the Section 5.2 6-DOF pouring task instantiated
on `pouringDemos`. -/
noncomputable def concretePouringAndpParams {M : ℕ} (hM : 0 < M) :
    NeuralAndpParams 4 6 0 :=
  pouringAndpParams pouringDemos hM

/-- The demonstration-derived attractor of `concretePouringAndpParams` equals `pouringTarget`. -/
theorem concretePouringAndp_attractor_eq {M : ℕ} (hM : 0 < M) :
    (concretePouringAndpParams hM).attractor = pouringTarget := by
  dsimp only [concretePouringAndpParams, pouringAndpParams]
  rw [NeuralAndpParams.ofDemos_attractor]
  refine demoMeanAttractor_eq_of_terminal_eq (by decide : 0 < 3) pouringDemos hM
    pouringTarget fun k ↦ ?_
  simp [pouringDemos]

/-- **Global Asymptotic Stability of the Concrete 6-DOF Pouring Policy** (`d_nc = 0`) to
`pouringTarget`. -/
theorem concretePouringAndp_asymptotically_stable {M : ℕ} (hM : 0 < M) :
    IsAsymptoticallyStable pouringTarget
      (IsAndpTrajectory (concretePouringAndpParams hM).toAndpPolicy · 0) := by
  have hattr : demoMeanAttractor pouringDemos hM = pouringTarget := by
    simpa [concretePouringAndpParams, pouringAndpParams] using
      concretePouringAndp_attractor_eq hM
  simpa [concretePouringAndpParams, pouringAndpParams, hattr] using
    pouringAndp_asymptotically_stable pouringDemos hM

/-- **Global Forward Trajectory Existence for the Concrete 6-DOF Pouring Policy**:
from any initial 6-DOF end-effector pose `xc₀ : EuclideanSpace ℝ (Fin 6)`, there exists a
global forward trajectory `xc` starting at `xc₀`, classically differentiable (`HasDerivAt`) for
`t > 0`, solving the concrete pouring ANDP ODE, and converging to `pouringTarget`. -/
theorem concretePouringAndp_exists_trajectory {M : ℕ} (hM : 0 < M)
    (xc₀ : EuclideanSpace ℝ (Fin 6)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin 6),
      xc 0 = xc₀ ∧
      (∀ t > 0,
        HasDerivAt xc ((concretePouringAndpParams hM).toAndpPolicy.field (xc t, 0)) t) ∧
      IsAndpTrajectory (concretePouringAndpParams hM).toAndpPolicy xc 0 ∧
      Tendsto xc atTop (𝓝 pouringTarget) := by
  obtain ⟨xc, hx0, hderiv, htraj, htend⟩ := pouringAndp_exists_trajectory pouringDemos hM xc₀
  have hattr : demoMeanAttractor pouringDemos hM = pouringTarget := by
    simpa [concretePouringAndpParams, pouringAndpParams] using
      concretePouringAndp_attractor_eq hM
  exact ⟨xc, hx0, hderiv, htraj, hattr ▸ htend⟩

end PouringRobotExperiment

/-! ### 3. Section 3: Discrete-Time Closed-Loop Rollout Witness (`E = 2`, `U = 2`) -/

section DiscreteRolloutWitness

/-- Discrete-time Euler transition dynamics `f(x, u) = x + dt • u` on `ℝ²` (`E = 2`, `U = 2`),
instantiating Eq. `\label{eq:dyn}` of Section 3. -/
noncomputable def eulerTransitionStep (dt : ℝ)
    (x u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + dt • u

/-- Closed-loop discrete-time policy `π : ℝ² → ℝ²` induced by an autonomous 2D ANDP
`P : AndpPolicy N 2 0`. -/
noncomputable def autonomousAndpFeedback {N : ℕ} (P : AndpPolicy N 2 0)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  P.field (x, 0)

/-- Finite-horizon state-action trajectory generated by `autonomousAndpFeedback P` under
Euler transition step `dt` and additive noise sequence `w`. -/
noncomputable def discreteClosedLoopTraj {N : ℕ} (P : AndpPolicy N 2 0) (dt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (w : ℕ → EuclideanSpace ℝ (Fin 2)) (M : ℕ) :
    StateActionTraj 2 2 M :=
  closedLoopTraj (eulerTransitionStep dt) (autonomousAndpFeedback P) x₀ w M

/-- Along any stochastic closed-loop ANDP rollout
`discreteClosedLoopTraj P dt x₀ (fun s ↦ W s pt) M`, the one-step transition residual recovers
the additive disturbance `W t pt`. -/
theorem discreteClosedLoopTraj_residual_eq {Ω : Type*} {N : ℕ} (P : AndpPolicy N 2 0) (dt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (W : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (pt : Ω) :
    stochasticRollout (eulerTransitionStep dt) (autonomousAndpFeedback P) x₀ (fun s ↦ W s pt)
        (t + 1) -
      eulerTransitionStep dt
        (stochasticRollout (eulerTransitionStep dt) (autonomousAndpFeedback P) x₀
          (fun s ↦ W s pt) t)
        (autonomousAndpFeedback P
          (stochasticRollout (eulerTransitionStep dt) (autonomousAndpFeedback P) x₀
            (fun s ↦ W s pt) t)) =
      W t pt :=
  stochasticRollout_residual_eq (eulerTransitionStep dt) (autonomousAndpFeedback P) x₀ W t pt

end DiscreteRolloutWitness

end Papers.arxiv_2305_12886
