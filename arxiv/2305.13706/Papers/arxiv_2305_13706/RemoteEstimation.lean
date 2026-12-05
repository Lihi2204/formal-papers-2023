module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazheng Chen, Wanchun Liu, Daniel Quevedo,
   Yonghui Li, Branka Vucetic, "Semantic-aware Transmission Scheduling: a Monotonicity-driven
   Deep Reinforcement Learning Approach", arXiv:2305.13706 (v1),
   https://arxiv.org/abs/2305.13706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_13706.ChannelScheduling

import Mathlib.Analysis.Matrix.PosDef

/-!
# Remote State Estimation Example (LTI Kalman Error Covariance)

Formalizes Example 1 (`\label{eg:1}`, Eqs. 5–7) of Chen, Liu, Quevedo, Li, and Vucetic
(`arXiv:2305.13706v1`) on top of `PaperLib.Probability.Filtering.KalmanRecursion`:
- Discrete-time linear time-invariant (LTI) sensor dynamics and measurement equations
  (`\label{eq:LTI}`, using `\mathbf{z}_{n,t} = \mathbf{C}_n \mathbf{e}_{n,t} + \mathbf{v}_{n,t}`),
  multi-step state trajectories `ltiStateTrajectory`, multi-step measurement trajectories
  `ltiMeasurementSeq`, local Kalman filter state pre-processing `localKalmanFilteredState`, and
  open-loop remote MMSE estimates `remoteMMSEEstimate`.
- Lyapunov one-step prediction covariance operator `lyapunovStep` instantiated via
  `ProbabilityTheory.kalmanTimeUpdateCov`, Loewner monotonicity in `MatrixOrder`, discrete-time
  algebraic Riccati update `dareUpdate` instantiated via `ProbabilityTheory.kalmanMeasUpdateCov`,
  and equivalence with `ProbabilityTheory.kalmanCovarianceStep`.
- Steady-state invariance of `ProbabilityTheory.filteredCov` and `ProbabilityTheory.predictedCov`
  at a DARE fixed point `Pbar`, sufficient positive-definiteness criterion
  `LinearGaussianSensor.IsDAREValid.of_posDef`, Loewner monotonicity
  `Pbar ≤ lyapunovStep A W Pbar`, and heterogeneous-dimension `SemanticCost N` construction
  `toSemanticCost` (with uniform-dimension specialization `toSemanticCostUniform`).
- Explicit $L^2$ derivation of the open-loop MMSE error mean, covariance matrix
  `ProbabilityTheory.vecCov`, trace MSE, and orthogonal-projection MMSE optimality
  (`remoteMMSEEstimate_mmse_optimality` and `remoteMMSEEstimate_mmse_optimality_of_indep`) over a
  probability space `(Ω, μ)` for uncorrelated and independent disturbances.

## Main declarations

- `Papers.«arxiv-2305.13706».lyapunovStep`,
  `Papers.«arxiv-2305.13706».dareUpdate`,
  `Papers.«arxiv-2305.13706».lyapunovStep_dareUpdate_eq_kalmanCovarianceStep`,
  `Papers.«arxiv-2305.13706».LinearGaussianSensor`,
  `Papers.«arxiv-2305.13706».LinearGaussianSensor.IsDAREValid.of_posDef`.
- `Papers.«arxiv-2305.13706».lyapunovStep_mono`,
  `Papers.«arxiv-2305.13706».LinearGaussianSensor.filteredCov_steadyState`,
  `Papers.«arxiv-2305.13706».LinearGaussianSensor.predictedCov_steadyState`,
  `Papers.«arxiv-2305.13706».LinearGaussianSensor.le_lyapunovStep_pbar`,
  `Papers.«arxiv-2305.13706».LinearGaussianSensor.estMse_mono`,
  `Papers.«arxiv-2305.13706».LinearGaussianSensor.estMse_pos`,
  `Papers.«arxiv-2305.13706».toSemanticCost`,
  `Papers.«arxiv-2305.13706».toSemanticCostUniform`,
  `Papers.«arxiv-2305.13706».localKalmanFilteredState`,
  `Papers.«arxiv-2305.13706».localKalmanFilteredState_succ_steadyState`.
- `Papers.«arxiv-2305.13706».ltiStateTrajectory`,
  `Papers.«arxiv-2305.13706».ltiMeasurementSeq`,
  `Papers.«arxiv-2305.13706».ltiMeasurementSeq_eq_ltiMeasurement`,
  `Papers.«arxiv-2305.13706».remoteMMSEEstimate`,
  `Papers.«arxiv-2305.13706».ltiStateTrajectory_sub_remoteMMSEEstimate`,
  `Papers.«arxiv-2305.13706».openLoopError`,
  `Papers.«arxiv-2305.13706».openLoopError_vecMean_zero`,
  `Papers.«arxiv-2305.13706».vecCov_mulVec_sub`,
  `Papers.«arxiv-2305.13706».openLoopError_cov_eq_iterate_lyapunovStep`,
  `Papers.«arxiv-2305.13706».openLoopError_cov_eq_iterate_lyapunovStep_of_indep`,
  `Papers.«arxiv-2305.13706».openLoopError_sqNorm_integral_eq_trace`,
  `Papers.«arxiv-2305.13706».remoteMMSEEstimate_mmse_optimality`,
  `Papers.«arxiv-2305.13706».remoteMMSEEstimate_mmse_optimality_of_indep`,
  `Papers.«arxiv-2305.13706».remoteMMSEEstimate_mmse_optimality_le`,
  `Papers.«arxiv-2305.13706».remoteMMSEEstimate_mmse_optimality_le_of_indep`,
  `Papers.«arxiv-2305.13706».remoteMMSEEstimate_mse_le`.

## Source correspondence

`main.tex` (`arXiv:2305.13706v1`), Example 1 (`\label{eg:1}`):
- `\label{eq:LTI}` — `ltiNextState`, `ltiMeasurement`, `ltiStateTrajectory`, `ltiMeasurementSeq`,
  `ltiMeasurementSeq_eq_ltiMeasurement`, `localKalmanFilteredState`, `remoteMMSEEstimate`,
  `openLoopError`, `ltiStateTrajectory_sub_remoteMMSEEstimate`.
- Eq. (6) — `openLoopError_cov_eq_iterate_lyapunovStep`,
  `openLoopError_cov_eq_iterate_lyapunovStep_of_indep`, `remoteMMSEEstimate_mmse_optimality`,
  `remoteMMSEEstimate_mmse_optimality_of_indep`.
- Eq. (7) — `LinearGaussianSensor.IsDAREValid.of_posDef`, `LinearGaussianSensor.estMse`,
  `LinearGaussianSensor.estMse_mono`, `LinearGaussianSensor.estMse_pos`, `toSemanticCost`,
  `toSemanticCostUniform`.
-/

namespace Papers.arxiv_2305_13706

open Matrix MeasureTheory
open scoped BigOperators

/-! ### 1. Lyapunov prediction operator, DARE, and trace monotonicity -/

@[expose] public section

section CovariancePropagation

open scoped MatrixOrder

variable {l c : ℕ}

/-- One-step open-loop error covariance operator `f(X) = A X Aᵀ + W`, realized via
`ProbabilityTheory.kalmanTimeUpdateCov`. -/
def lyapunovStep (A W X : Matrix (Fin l) (Fin l) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  ProbabilityTheory.kalmanTimeUpdateCov A (1 : Matrix (Fin l) (Fin l) ℝ) W X

lemma lyapunovStep_def (A W X : Matrix (Fin l) (Fin l) ℝ) :
    lyapunovStep A W X = A * X * Aᵀ + W := by
  rw [lyapunovStep, ProbabilityTheory.kalmanTimeUpdateCov_def, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one]

lemma lyapunovStep_posSemidef {A W X : Matrix (Fin l) (Fin l) ℝ}
    (hW : W.PosSemidef) (hX : X.PosSemidef) : (lyapunovStep A W X).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanTimeUpdateCov A 1 hX hW

/-- The Lyapunov operator `X ↦ A X Aᵀ + W` is monotone in the Loewner positive-semidefinite order.
-/
theorem lyapunovStep_mono (A W : Matrix (Fin l) (Fin l) ℝ) :
    Monotone (lyapunovStep A W) := by
  intro X Y hXY
  change (lyapunovStep A W Y - lyapunovStep A W X).PosSemidef
  have hdiff : lyapunovStep A W Y - lyapunovStep A W X = A * (Y - X) * Aᵀ := by
    simp only [lyapunovStep_def, mul_sub, sub_mul]
    abel
  rw [hdiff]
  have hYX : (Y - X).PosSemidef := hXY
  simpa only [conjTranspose_eq_transpose_of_trivial] using hYX.mul_mul_conjTranspose_same A

theorem iterate_lyapunovStep_posSemidef {A W X : Matrix (Fin l) (Fin l) ℝ}
    (hW : W.PosSemidef) (hX : X.PosSemidef) (k : ℕ) :
    ((lyapunovStep A W)^[k] X).PosSemidef := by
  induction k generalizing X with
  | zero => exact hX
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (lyapunovStep_posSemidef hW hX)

theorem iterate_lyapunovStep_mono_of_le {A W X : Matrix (Fin l) (Fin l) ℝ}
    (hstep : X ≤ lyapunovStep A W X) :
    Monotone (fun k : ℕ ↦ (lyapunovStep A W)^[k] X) := by
  intro j k hjk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    dsimp only
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    refine (ih (by omega)).trans ?_
    have hmono : ∀ m : ℕ, (lyapunovStep A W)^[m] X ≤ (lyapunovStep A W)^[m + 1] X := by
      intro m
      induction m with
      | zero => exact hstep
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact lyapunovStep_mono A W ihm
    simpa only [Function.iterate_succ_apply'] using hmono (j + d)

/-- Trace is monotone with respect to the Loewner positive-semidefinite order. -/
theorem trace_mono_loewner {X Y : Matrix (Fin l) (Fin l) ℝ} (hXY : X ≤ Y) :
    X.trace ≤ Y.trace := by
  have hpos : (Y - X).PosSemidef := hXY
  have htr : 0 ≤ (Y - X).trace := hpos.trace_nonneg
  rw [trace_sub] at htr
  linarith

/-- Discrete-time algebraic Riccati (DARE) posterior covariance update operator for
a local Kalman filter, realized via `ProbabilityTheory.kalmanMeasUpdateCov`. -/
noncomputable def dareUpdate (A W : Matrix (Fin l) (Fin l) ℝ) (C : Matrix (Fin c) (Fin l) ℝ)
    (V : Matrix (Fin c) (Fin c) ℝ) (P : Matrix (Fin l) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov C V (lyapunovStep A W P)

lemma dareUpdate_def (A W : Matrix (Fin l) (Fin l) ℝ) (C : Matrix (Fin c) (Fin l) ℝ)
    (V : Matrix (Fin c) (Fin c) ℝ) (P : Matrix (Fin l) (Fin l) ℝ) :
    dareUpdate A W C V P =
      lyapunovStep A W P -
        lyapunovStep A W P * Cᵀ * (C * lyapunovStep A W P * Cᵀ + V)⁻¹ * C *
          lyapunovStep A W P := by
  rw [dareUpdate, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
    ProbabilityTheory.kalmanFilterGain_def]

/-- Composition of `lyapunovStep` and `dareUpdate` equals one forward Riccati step
`ProbabilityTheory.kalmanCovarianceStep`. -/
theorem lyapunovStep_dareUpdate_eq_kalmanCovarianceStep
    (A W : Matrix (Fin l) (Fin l) ℝ) (C : Matrix (Fin c) (Fin l) ℝ)
    (V : Matrix (Fin c) (Fin c) ℝ) (P : Matrix (Fin l) (Fin l) ℝ) :
    lyapunovStep A W (dareUpdate A W C V P) =
      ProbabilityTheory.kalmanCovarianceStep A C W V (lyapunovStep A W P) := by
  rw [lyapunovStep, dareUpdate, ← ProbabilityTheory.kalmanCovarianceStep_eq_timeUpdate_measUpdate,
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

/-- Any positive-semidefinite DARE fixed point `P` satisfies `P ≤ f(P)` in the Loewner order. -/
theorem le_lyapunovStep_of_dare {A W P : Matrix (Fin l) (Fin l) ℝ}
    {C : Matrix (Fin c) (Fin l) ℝ} {V : Matrix (Fin c) (Fin c) ℝ}
    (hW : W.PosSemidef) (hV : V.PosSemidef) (hP : P.PosSemidef)
    (hdare : P = dareUpdate A W C V P) :
    P ≤ lyapunovStep A W P := by
  change (lyapunovStep A W P - P).PosSemidef
  set Pplus := lyapunovStep A W P
  have hPplus : Pplus.PosSemidef := lyapunovStep_posSemidef hW hP
  have hCPC : (C * Pplus * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hPplus.mul_mul_conjTranspose_same C
  have hS : (C * Pplus * Cᵀ + V).PosSemidef := hCPC.add hV
  have hSinv : (C * Pplus * Cᵀ + V)⁻¹.PosSemidef := hS.inv
  have hdiff : Pplus - P = (C * Pplus)ᴴ * (C * Pplus * Cᵀ + V)⁻¹ * (C * Pplus) := by
    have hPplus_symm : Pplusᵀ = Pplus := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hPplus.isHermitian.eq
    calc
      Pplus - P = Pplus - dareUpdate A W C V P := by rw [← hdare]
      _ = Pplus * Cᵀ * (C * Pplus * Cᵀ + V)⁻¹ * C * Pplus := by
        rw [dareUpdate_def]
        dsimp only [Pplus]
        rw [sub_sub_cancel]
      _ = (C * Pplus)ᴴ * (C * Pplus * Cᵀ + V)⁻¹ * (C * Pplus) := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hPplus_symm]
        simp only [Matrix.mul_assoc]
  rw [hdiff]
  exact hSinv.conjTranspose_mul_mul_same (C * Pplus)

end CovariancePropagation

/-! ### 2. Remote state estimation sensor specification and SemanticCost instance -/

section SensorModel

/-- LTI remote state estimation sensor (`\label{eg:1}`), parameterized by system matrix `A`,
measurement matrix `C`, noise covariances `W, V`, and steady-state Kalman posterior covariance
`Pbar`. -/
@[ext]
structure LinearGaussianSensor (l c : ℕ) where
  /-- State transition matrix `\mathbf{A}_n`. -/
  A : Matrix (Fin l) (Fin l) ℝ
  /-- Measurement matrix `\mathbf{C}_n`. -/
  C : Matrix (Fin c) (Fin l) ℝ
  /-- Process disturbance covariance `\mathbf{W}_n`. -/
  W : Matrix (Fin l) (Fin l) ℝ
  /-- Measurement noise covariance `\mathbf{V}_n`. -/
  V : Matrix (Fin c) (Fin c) ℝ
  /-- Steady-state local Kalman posterior covariance `\bar{\mathbf{P}}_n`. -/
  Pbar : Matrix (Fin l) (Fin l) ℝ

namespace LinearGaussianSensor

open scoped MatrixOrder

variable {l c : ℕ} (s : LinearGaussianSensor l c)

/-- Steady-state Kalman DARE validity and positive-semidefiniteness conditions on a sensor
`s : LinearGaussianSensor l c` (`\label{eg:1}`). -/
def IsDAREValid : Prop :=
  s.W.PosSemidef ∧ s.V.PosSemidef ∧ s.Pbar.PosSemidef ∧
    s.Pbar = dareUpdate s.A s.W s.C s.V s.Pbar ∧ 0 < (lyapunovStep s.A s.W s.Pbar).trace

/-- Construct `s.IsDAREValid` when the state dimension is positive, `s.W` is positive definite,
`s.V` and `s.Pbar` are positive semidefinite, and `s.Pbar` solves the DARE. -/
theorem IsDAREValid.of_posDef (hl : 0 < l) (hW : s.W.PosDef) (hV : s.V.PosSemidef)
    (hP : s.Pbar.PosSemidef) (hdare : s.Pbar = dareUpdate s.A s.W s.C s.V s.Pbar) :
    s.IsDAREValid := by
  let _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hAPA : (s.A * s.Pbar * s.Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same s.A
  have htr1 : 0 ≤ (s.A * s.Pbar * s.Aᵀ).trace := hAPA.trace_nonneg
  have htr2 : 0 < s.W.trace := hW.trace_pos
  have htrace : 0 < (lyapunovStep s.A s.W s.Pbar).trace := by
    rw [lyapunovStep_def, trace_add]
    linarith
  exact ⟨hW.posSemidef, hV, hP, hdare, htrace⟩

/-- When `s.IsDAREValid` holds, the sequential Kalman filtered covariance initialized at `s.Pbar`
remains at steady state `s.Pbar` for all `t`. -/
theorem filteredCov_steadyState (hs : s.IsDAREValid) (t : ℕ) :
    ProbabilityTheory.filteredCov s.Pbar (fun _ ↦ s.A) (fun _ ↦ 1) (fun _ ↦ s.W)
      (fun _ ↦ s.C) (fun _ ↦ s.V) t = s.Pbar := by
  induction t with
  | zero => exact ProbabilityTheory.filteredCov_zero _ _ _ _ _ _
  | succ t ih =>
    rw [ProbabilityTheory.filteredCov_succ, ProbabilityTheory.predictedCov_apply, ih]
    exact hs.2.2.2.1.symm

/-- When `s.IsDAREValid` holds, the sequential Kalman predicted covariance initialized at `s.Pbar`
remains at `lyapunovStep s.A s.W s.Pbar` for all `t`. -/
theorem predictedCov_steadyState (hs : s.IsDAREValid) (t : ℕ) :
    ProbabilityTheory.predictedCov s.Pbar (fun _ ↦ s.A) (fun _ ↦ 1) (fun _ ↦ s.W)
      (fun _ ↦ s.C) (fun _ ↦ s.V) t = lyapunovStep s.A s.W s.Pbar := by
  rw [ProbabilityTheory.predictedCov_apply, s.filteredCov_steadyState hs t]
  rfl

/-- One-step prediction covariance operator `f_n(X) = A_n X A_nᵀ + W_n` of sensor `s`. -/
def stepCov (X : Matrix (Fin l) (Fin l) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  lyapunovStep s.A s.W X

lemma stepCov_def (X : Matrix (Fin l) (Fin l) ℝ) :
    s.stepCov X = lyapunovStep s.A s.W X := rfl

/-- Estimation error covariance matrix `P_{n,t} = f_n^{\tau}(Pbar_n)` at AoI `τ` (Eq. 6). -/
def errCov (τ : ℕ+) : Matrix (Fin l) (Fin l) ℝ :=
  s.stepCov^[τ.1] s.Pbar

lemma errCov_def (τ : ℕ+) : s.errCov τ = s.stepCov^[τ.1] s.Pbar := rfl

lemma errCov_one : s.errCov 1 = lyapunovStep s.A s.W s.Pbar := rfl

lemma errCov_succ (τ : ℕ+) : s.errCov (τ + 1) = s.stepCov (s.errCov τ) := by
  change s.stepCov^[τ.1 + 1] s.Pbar = s.stepCov (s.stepCov^[τ.1] s.Pbar)
  exact Function.iterate_succ_apply' s.stepCov τ.1 s.Pbar

/-- Estimation MSE cost `g_n(τ) = Tr(f_n^τ(Pbar_n))` (Eq. 7, `\label{eg:1}`). -/
def estMse (τ : ℕ+) : ℝ :=
  (s.errCov τ).trace

lemma estMse_def (τ : ℕ+) : s.estMse τ = (s.errCov τ).trace := rfl

theorem le_lyapunovStep_pbar (hs : s.IsDAREValid) : s.Pbar ≤ lyapunovStep s.A s.W s.Pbar :=
  le_lyapunovStep_of_dare hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1

theorem errCov_mono (hs : s.IsDAREValid) : Monotone s.errCov :=
  fun _ _ hτ ↦ iterate_lyapunovStep_mono_of_le (s.le_lyapunovStep_pbar hs) hτ

/-- The estimation MSE `g_n(\tau)` is monotonically non-decreasing in the AoI `\tau`. -/
theorem estMse_mono (hs : s.IsDAREValid) : Monotone s.estMse :=
  fun _ _ hτ ↦ trace_mono_loewner (s.errCov_mono hs hτ)

/-- The estimation MSE `g_n(\tau)` is strictly positive for all `\tau \ge 1`. -/
theorem estMse_pos (hs : s.IsDAREValid) (τ : ℕ+) : 0 < s.estMse τ := by
  have h1 : (1 : ℕ+) ≤ τ := τ.2
  have hle : s.estMse 1 ≤ s.estMse τ := s.estMse_mono hs h1
  have hpos1 : 0 < s.estMse 1 := by simpa [estMse_def, errCov_one] using hs.2.2.2.2
  exact lt_of_lt_of_le hpos1 hle

end LinearGaussianSensor

/-- Construct a `SemanticCost N` from `N` heterogeneous LTI remote-estimation sensors
(`\label{eg:1}`). -/
def toSemanticCost {N : ℕ} {l c : Fin N → ℕ}
    (sensors : ∀ n : Fin N, LinearGaussianSensor (l n) (c n))
    (hsensors : ∀ n, (sensors n).IsDAREValid) : SemanticCost N where
  cost n := (sensors n).estMse
  cost_pos n := (sensors n).estMse_pos (hsensors n)
  cost_mono n := (sensors n).estMse_mono (hsensors n)

@[simp, grind =]
lemma toSemanticCost_apply {N : ℕ} {l c : Fin N → ℕ}
    (sensors : ∀ n : Fin N, LinearGaussianSensor (l n) (c n))
    (hsensors : ∀ n, (sensors n).IsDAREValid) (n : Fin N) (τ : ℕ+) :
    (toSemanticCost sensors hsensors).cost n τ = (sensors n).estMse τ := rfl

/-- Uniform-dimension specialization of `toSemanticCost`. -/
abbrev toSemanticCostUniform {N l c : ℕ} (sensors : Fin N → LinearGaussianSensor l c)
    (hsensors : ∀ n, (sensors n).IsDAREValid) : SemanticCost N :=
  toSemanticCost sensors hsensors

/-- Local Kalman filter state estimate sequence `\hat{\mathbf{e}}_{k|k}(\mathbf{z})` for
sensor `s` pre-processing raw measurements `z` (`\label{eg:1}`), realized via
`ProbabilityTheory.filteredState`. -/
noncomputable def localKalmanFilteredState {l c : ℕ} (s : LinearGaussianSensor l c)
    (m₀ : Fin l → ℝ) (z : ℕ → Fin c → ℝ) : ℕ → Fin l → ℝ :=
  ProbabilityTheory.filteredState m₀ s.Pbar (fun _ ↦ s.A)
    (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ)) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ s.W) (fun _ ↦ s.C) (fun _ ↦ s.V) z

@[simp, grind =]
lemma localKalmanFilteredState_zero {l c : ℕ} (s : LinearGaussianSensor l c)
    (m₀ : Fin l → ℝ) (z : ℕ → Fin c → ℝ) :
    localKalmanFilteredState s m₀ z 0 = m₀ := rfl

@[simp, grind =]
lemma localKalmanFilteredState_succ {l c : ℕ} (s : LinearGaussianSensor l c)
    (m₀ : Fin l → ℝ) (z : ℕ → Fin c → ℝ) (k : ℕ) :
    localKalmanFilteredState s m₀ z (k + 1) =
      s.A *ᵥ localKalmanFilteredState s m₀ z k +
        ProbabilityTheory.seqKalmanGain s.Pbar (fun _ ↦ s.A) (fun _ ↦ 1) (fun _ ↦ s.W)
          (fun _ ↦ s.C) (fun _ ↦ s.V) k *ᵥ
          (z k - s.C *ᵥ (s.A *ᵥ localKalmanFilteredState s m₀ z k)) := by
  simp only [localKalmanFilteredState, ProbabilityTheory.filteredState_succ,
    ProbabilityTheory.predictedState_apply, ProbabilityTheory.seqInnovation_apply,
    Matrix.zero_mulVec, add_zero]

/-- At a DARE fixed point, `localKalmanFilteredState` updates with the steady-state Kalman gain. -/
theorem localKalmanFilteredState_succ_steadyState {l c : ℕ} (s : LinearGaussianSensor l c)
    (hs : s.IsDAREValid) (m₀ : Fin l → ℝ) (z : ℕ → Fin c → ℝ) (k : ℕ) :
    localKalmanFilteredState s m₀ z (k + 1) =
      s.A *ᵥ localKalmanFilteredState s m₀ z k +
        ProbabilityTheory.kalmanFilterGain s.C s.V (lyapunovStep s.A s.W s.Pbar) *ᵥ
          (z k - s.C *ᵥ (s.A *ᵥ localKalmanFilteredState s m₀ z k)) := by
  rw [localKalmanFilteredState_succ, ProbabilityTheory.seqKalmanGain_def]
  dsimp only
  rw [s.predictedCov_steadyState hs k]

end SensorModel

/-! ### 3. Probabilistic L² derivation of open-loop MMSE covariance (Eqs. 5–6) -/

section ProbabilisticDerivation

variable {Ω : Type*} {l c : ℕ}

/-- Next state under LTI dynamics `\mathbf{e}_{t+1} = \mathbf{A}\mathbf{e}_t + \mathbf{w}_t`
(`\label{eq:LTI}`). -/
def ltiNextState (A : Matrix (Fin l) (Fin l) ℝ) (e w : Fin l → ℝ) : Fin l → ℝ :=
  A *ᵥ e + w

lemma ltiNextState_def (A : Matrix (Fin l) (Fin l) ℝ) (e w : Fin l → ℝ) :
    ltiNextState A e w = A *ᵥ e + w := rfl

/-- Linear measurement `\mathbf{z}_t = \mathbf{C}\mathbf{e}_t + \mathbf{v}_t`
(`\label{eq:LTI}`). -/
def ltiMeasurement (C : Matrix (Fin c) (Fin l) ℝ) (e : Fin l → ℝ) (v : Fin c → ℝ) : Fin c → ℝ :=
  C *ᵥ e + v

lemma ltiMeasurement_def (C : Matrix (Fin c) (Fin l) ℝ) (e : Fin l → ℝ) (v : Fin c → ℝ) :
    ltiMeasurement C e v = C *ᵥ e + v := rfl

/-- Multi-step LTI state trajectory `\mathbf{e}_{t+1} = \mathbf{A}\mathbf{e}_t + \mathbf{w}_t`
(`\label{eq:LTI}`, Eq. 5), realized via `ProbabilityTheory.stateTrajectory`. -/
def ltiStateTrajectory (A : Matrix (Fin l) (Fin l) ℝ) (e₀ : Ω → Fin l → ℝ)
    (w : ℕ → Ω → Fin l → ℝ) : ℕ → Ω → Fin l → ℝ :=
  ProbabilityTheory.stateTrajectory (fun _ ↦ A) (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ))
    (fun _ ↦ 0) (fun _ ↦ 1) e₀ w

@[simp, grind =]
lemma ltiStateTrajectory_zero (A : Matrix (Fin l) (Fin l) ℝ) (e₀ : Ω → Fin l → ℝ)
    (w : ℕ → Ω → Fin l → ℝ) :
    ltiStateTrajectory A e₀ w 0 = e₀ := rfl

@[simp, grind =]
lemma ltiStateTrajectory_succ (A : Matrix (Fin l) (Fin l) ℝ) (e₀ : Ω → Fin l → ℝ)
    (w : ℕ → Ω → Fin l → ℝ) (k : ℕ) (ω : Ω) :
    ltiStateTrajectory A e₀ w (k + 1) ω = A *ᵥ ltiStateTrajectory A e₀ w k ω + w k ω := by
  simp [ltiStateTrajectory]

/-- Multi-step LTI measurement trajectory `\mathbf{z}_t = \mathbf{C}\mathbf{e}_t + \mathbf{v}_t`
(`\label{eq:LTI}`, Eq. 5), realized directly via `ProbabilityTheory.measurementSeq`. -/
def ltiMeasurementSeq (A : Matrix (Fin l) (Fin l) ℝ) (C : Matrix (Fin c) (Fin l) ℝ)
    (e₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ) (v : ℕ → Ω → Fin c → ℝ) :
    ℕ → Ω → Fin c → ℝ :=
  ProbabilityTheory.measurementSeq
    (fun | 0 => (1 : Matrix (Fin l) (Fin l) ℝ) | _ + 1 => A)
    (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ))
    (fun _ ↦ 0)
    (fun _ ↦ 1)
    (fun _ ↦ C)
    e₀
    (fun | 0 => 0 | k + 1 => w k)
    v

/-- Pointwise agreement between `ltiMeasurementSeq` and `ltiMeasurement` along
`ltiStateTrajectory` (Eq. 5). -/
@[simp, grind =]
theorem ltiMeasurementSeq_eq_ltiMeasurement (A : Matrix (Fin l) (Fin l) ℝ)
    (C : Matrix (Fin c) (Fin l) ℝ) (e₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (v : ℕ → Ω → Fin c → ℝ) (k : ℕ) (ω : Ω) :
    ltiMeasurementSeq A C e₀ w v k ω =
      ltiMeasurement C (ltiStateTrajectory A e₀ w k ω) (v k ω) := by
  have htraj : ∀ m, ProbabilityTheory.stateTrajectory
      (fun | 0 => (1 : Matrix (Fin l) (Fin l) ℝ) | _ + 1 => A)
      (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ))
      (fun _ ↦ 0) (fun _ ↦ 1) e₀ (fun | 0 => 0 | n + 1 => w n) (m + 1) ω =
      ltiStateTrajectory A e₀ w m ω := by
    intro m
    induction m with
    | zero =>
      simp [ProbabilityTheory.stateTrajectory_succ, ProbabilityTheory.stateTrajectory_zero,
        ltiStateTrajectory_zero]
    | succ m ih =>
      rw [ProbabilityTheory.stateTrajectory_succ, ih, ltiStateTrajectory_succ]
      simp
  rw [ltiMeasurementSeq, ProbabilityTheory.measurementSeq_apply, htraj k, ltiMeasurement_def]

/-- Open-loop remote MMSE state estimate `\hat{\mathbf{e}}_{t+1} = \mathbf{A}\hat{\mathbf{e}}_t`
between packet receptions (Eq. 6), realized via `ProbabilityTheory.stateTrajectory`. -/
def remoteMMSEEstimate (A : Matrix (Fin l) (Fin l) ℝ) (eHat₀ : Ω → Fin l → ℝ) :
    ℕ → Ω → Fin l → ℝ :=
  ProbabilityTheory.stateTrajectory (fun _ ↦ A) (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ))
    (fun _ ↦ 0) (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ)) eHat₀ (fun _ _ ↦ 0)

@[simp, grind =]
lemma remoteMMSEEstimate_zero (A : Matrix (Fin l) (Fin l) ℝ) (eHat₀ : Ω → Fin l → ℝ) :
    remoteMMSEEstimate A eHat₀ 0 = eHat₀ := rfl

@[simp, grind =]
lemma remoteMMSEEstimate_succ (A : Matrix (Fin l) (Fin l) ℝ) (eHat₀ : Ω → Fin l → ℝ)
    (k : ℕ) (ω : Ω) :
    remoteMMSEEstimate A eHat₀ (k + 1) ω = A *ᵥ remoteMMSEEstimate A eHat₀ k ω := by
  simp [remoteMMSEEstimate]

/-- Open-loop prediction error recursion: if `e_{k+1} = A e_k + w_k` and `eHat_{k+1} = A eHat_k`,
then `err_{k+1} = A err_k - w_k` (starting from local Kalman estimation error `err₀`). -/
def openLoopError (A : Matrix (Fin l) (Fin l) ℝ) (err₀ : Ω → Fin l → ℝ)
    (w : ℕ → Ω → Fin l → ℝ) : ℕ → Ω → Fin l → ℝ
  | 0 => err₀
  | k + 1 => fun ω ↦ A *ᵥ openLoopError A err₀ w k ω - w k ω

@[simp, grind =]
lemma openLoopError_zero (A : Matrix (Fin l) (Fin l) ℝ) (err₀ : Ω → Fin l → ℝ)
    (w : ℕ → Ω → Fin l → ℝ) : openLoopError A err₀ w 0 = err₀ := rfl

@[simp, grind =]
lemma openLoopError_succ (A : Matrix (Fin l) (Fin l) ℝ) (err₀ : Ω → Fin l → ℝ)
    (w : ℕ → Ω → Fin l → ℝ) (k : ℕ) (ω : Ω) :
    openLoopError A err₀ w (k + 1) ω = A *ᵥ openLoopError A err₀ w k ω - w k ω := rfl

/-- Exact trajectory-level error identity connecting Eq. (5) (`ltiStateTrajectory`) and Eq. (6)
(`remoteMMSEEstimate` and `openLoopError`). -/
theorem ltiStateTrajectory_sub_remoteMMSEEstimate (A : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ) (k : ℕ) (ω : Ω) :
    ltiStateTrajectory A e₀ w k ω - remoteMMSEEstimate A eHat₀ k ω =
      -openLoopError A (fun ω' ↦ eHat₀ ω' - e₀ ω') w k ω := by
  induction k with
  | zero => simp [neg_sub]
  | succ k ih =>
    rw [ltiStateTrajectory_succ, remoteMMSEEstimate_succ, openLoopError_succ]
    calc
      A *ᵥ ltiStateTrajectory A e₀ w k ω + w k ω - A *ᵥ remoteMMSEEstimate A eHat₀ k ω
        = A *ᵥ (ltiStateTrajectory A e₀ w k ω - remoteMMSEEstimate A eHat₀ k ω) + w k ω := by
            rw [Matrix.mulVec_sub]; abel
      _ = A *ᵥ (-openLoopError A (fun ω' ↦ eHat₀ ω' - e₀ ω') w k ω) + w k ω := by rw [ih]
      _ = -(A *ᵥ openLoopError A (fun ω' ↦ eHat₀ ω' - e₀ ω') w k ω - w k ω) := by
            rw [Matrix.mulVec_neg]; abel

/-- Estimation error `remoteMMSEEstimate - ltiStateTrajectory` equals `openLoopError` (Eq. 6). -/
theorem remoteMMSEEstimate_sub_ltiStateTrajectory (A : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ) (k : ℕ) (ω : Ω) :
    remoteMMSEEstimate A eHat₀ k ω - ltiStateTrajectory A e₀ w k ω =
      openLoopError A (fun ω' ↦ eHat₀ ω' - e₀ ω') w k ω := by
  rw [← neg_sub (ltiStateTrajectory A e₀ w k ω),
    ltiStateTrajectory_sub_remoteMMSEEstimate, neg_neg]

section SecondOrderMoments

variable [MeasurableSpace Ω] {μ : Measure Ω}

private lemma vecCov_neg (μ : Measure Ω) (x : Ω → Fin l → ℝ) :
    ProbabilityTheory.vecCov μ (fun ω ↦ -x ω) = ProbabilityTheory.vecCov μ x := by
  ext i j
  simp only [ProbabilityTheory.vecCov_apply, Pi.neg_apply,
    ProbabilityTheory.covariance_fun_neg_left, ProbabilityTheory.covariance_fun_neg_right,
    neg_neg]

private lemma integrable_openLoopError (A : Matrix (Fin l) (Fin l) ℝ)
    (err₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀ : ∀ i, Integrable (fun ω ↦ err₀ ω i) μ)
    (hw : ∀ k i, Integrable (fun ω ↦ w k ω i) μ) (k : ℕ) (i : Fin l) :
    Integrable (fun ω ↦ openLoopError A err₀ w k ω i) μ := by
  induction k generalizing i with
  | zero => exact herr₀ i
  | succ k ih =>
    exact (integrable_finsetSum Finset.univ fun j _ ↦ (ih j).const_mul (A i j)).sub (hw k i)

/-- Zero-mean preservation for `openLoopError` under zero-mean initial error and disturbances. -/
theorem openLoopError_vecMean_zero (A : Matrix (Fin l) (Fin l) ℝ)
    (err₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀_int : ∀ i, Integrable (fun ω ↦ err₀ ω i) μ)
    (hw_int : ∀ k i, Integrable (fun ω ↦ w k ω i) μ)
    (herr₀_mean : ProbabilityTheory.vecMean μ err₀ = 0)
    (hw_mean : ∀ k, ProbabilityTheory.vecMean μ (w k) = 0) (k : ℕ) :
    ProbabilityTheory.vecMean μ (openLoopError A err₀ w k) = 0 := by
  have hint := integrable_openLoopError (μ := μ) A err₀ w herr₀_int hw_int
  induction k with
  | zero => exact herr₀_mean
  | succ k ih =>
    have hstep : openLoopError A err₀ w (k + 1) =
        fun ω ↦ A *ᵥ openLoopError A err₀ w k ω - w k ω := rfl
    have hmul_int : ∀ i, Integrable (fun ω ↦ (A *ᵥ openLoopError A err₀ w k ω) i) μ :=
      fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hint k j).const_mul (A i j)
    rw [hstep, ProbabilityTheory.vecMean_sub hmul_int (hw_int k),
      ProbabilityTheory.vecMean_mulVec A (hint k), ih, hw_mean k, Matrix.mulVec_zero, sub_zero]

/-- One-step covariance identity: if `x` and `y` are `L²` and uncorrelated, then
`Cov(A x - y) = A Cov(x) Aᵀ + Cov(y)`. -/
theorem vecCov_mulVec_sub (μ : Measure Ω) [IsFiniteMeasure μ] (A : Matrix (Fin l) (Fin l) ℝ)
    {x y : Ω → Fin l → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 μ)
    (hy : ∀ i, MemLp (fun ω ↦ y ω i) 2 μ)
    (horth : ProbabilityTheory.IsVecUncorrelated μ x y) :
    ProbabilityTheory.vecCov μ (fun ω ↦ A *ᵥ x ω - y ω) =
      lyapunovStep A (ProbabilityTheory.vecCov μ y) (ProbabilityTheory.vecCov μ x) := by
  have hAx : ∀ i, MemLp (fun ω ↦ (A *ᵥ x ω) i) 2 μ := ProbabilityTheory.memLp_mulVec A hx
  have hny : ∀ i, MemLp (fun ω ↦ (-y ω) i) 2 μ := fun i ↦ (hy i).neg
  have hunc : ProbabilityTheory.IsVecUncorrelated μ (fun ω ↦ A *ᵥ x ω) (fun ω ↦ -y ω) :=
    ProbabilityTheory.isVecUncorrelated_neg_right
      (ProbabilityTheory.isVecUncorrelated_mulVec_left hx hy horth A)
  have hsub : (fun ω ↦ A *ᵥ x ω - y ω) = fun ω ↦ A *ᵥ x ω + -y ω :=
    funext fun ω ↦ sub_eq_add_neg _ _
  rw [hsub, ProbabilityTheory.vecCov_add_of_isVecUncorrelated hAx hny hunc,
    ProbabilityTheory.vecCov_mulVec A hx, vecCov_neg, lyapunovStep_def]

private lemma memLp_openLoopError (A : Matrix (Fin l) (Fin l) ℝ)
    (err₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀ : ∀ i, MemLp (fun ω ↦ err₀ ω i) 2 μ)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ) (k : ℕ) (i : Fin l) :
    MemLp (fun ω ↦ openLoopError A err₀ w k ω i) 2 μ := by
  induction k generalizing i with
  | zero => exact herr₀ i
  | succ k ih => exact (ProbabilityTheory.memLp_mulVec A ih i).sub (hw k i)

private lemma isVecUncorrelated_openLoopError [IsFiniteMeasure μ]
    (A : Matrix (Fin l) (Fin l) ℝ) (err₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀ : ∀ i, MemLp (fun ω ↦ err₀ ω i) 2 μ)
    (hw : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IsVecUncorrelated μ err₀ (w k))
    (hw_cross : ∀ m k, m < k → ProbabilityTheory.IsVecUncorrelated μ (w m) (w k)) :
    ∀ k m : ℕ, k ≤ m → ProbabilityTheory.IsVecUncorrelated μ (openLoopError A err₀ w k) (w m) := by
  intro k
  induction k with
  | zero => exact fun m _ ↦ herr₀_w m
  | succ k ih =>
    intro m hm
    have hk_mem := memLp_openLoopError (μ := μ) A err₀ w herr₀ hw k
    exact ProbabilityTheory.isVecUncorrelated_sub_left
      (ProbabilityTheory.memLp_mulVec A hk_mem) (hw k) (hw m)
      (ProbabilityTheory.isVecUncorrelated_mulVec_left hk_mem (hw m)
        (ih m (Nat.le_of_succ_le hm)) A)
      (hw_cross k m (Nat.lt_of_succ_le hm))

/-- Exact covariance propagation (Eq. 6 of `\label{eg:1}`): if `Cov(err₀) = Pbar`, each
disturbance `w k` has `Cov(w k) = W`, and `err₀` and `(w k)` are `L²` and uncorrelated, then
`Cov(openLoopError A err₀ w τ) = (lyapunovStep A W)^[τ] Pbar`. -/
theorem openLoopError_cov_eq_iterate_lyapunovStep [IsFiniteMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (err₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (hPbar : ProbabilityTheory.vecCov μ err₀ = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ err₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IsVecUncorrelated μ err₀ (w k))
    (hw_cross : ∀ m k, m < k → ProbabilityTheory.IsVecUncorrelated μ (w m) (w k))
    (τ : ℕ) :
    ProbabilityTheory.vecCov μ (openLoopError A err₀ w τ) = (lyapunovStep A W)^[τ] Pbar := by
  have hmem := memLp_openLoopError (μ := μ) A err₀ w herr₀_mem hw_mem
  have horth := isVecUncorrelated_openLoopError (μ := μ) A err₀ w herr₀_mem hw_mem
    herr₀_w hw_cross
  induction τ with
  | zero => exact hPbar
  | succ τ ih =>
    rw [Function.iterate_succ_apply']
    have hstep : openLoopError A err₀ w (τ + 1) =
        fun ω ↦ A *ᵥ openLoopError A err₀ w τ ω - w τ ω := rfl
    rw [hstep, vecCov_mulVec_sub μ A (hmem τ) (hw_mem τ) (horth τ τ le_rfl), ih, hW τ]

/-- Covariance propagation (Eq. 6 of `\label{eg:1}`) for independent `L²` disturbances via
`ProbabilityTheory.IndepFun.isVecUncorrelated`. -/
theorem openLoopError_cov_eq_iterate_lyapunovStep_of_indep [IsFiniteMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (err₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (hPbar : ProbabilityTheory.vecCov μ err₀ = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ err₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IndepFun err₀ (w k) μ)
    (hw_indep : ∀ m k, m < k → ProbabilityTheory.IndepFun (w m) (w k) μ)
    (τ : ℕ) :
    ProbabilityTheory.vecCov μ (openLoopError A err₀ w τ) = (lyapunovStep A W)^[τ] Pbar :=
  openLoopError_cov_eq_iterate_lyapunovStep A W Pbar err₀ w hPbar hW herr₀_mem hw_mem
    (fun k ↦ (herr₀_w k).isVecUncorrelated herr₀_mem (hw_mem k))
    (fun m k hmk ↦ (hw_indep m k hmk).isVecUncorrelated (hw_mem m) (hw_mem k)) τ

/-- Trajectory-level covariance propagation (Eq. 6 of `\label{eg:1}`) for
`remoteMMSEEstimate - ltiStateTrajectory`. -/
theorem remoteMMSEEstimate_sub_ltiStateTrajectory_cov [IsFiniteMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (hPbar : ProbabilityTheory.vecCov μ (fun ω ↦ eHat₀ ω - e₀ ω) = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i - e₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IsVecUncorrelated μ (fun ω ↦ eHat₀ ω - e₀ ω) (w k))
    (hw_cross : ∀ m k, m < k → ProbabilityTheory.IsVecUncorrelated μ (w m) (w k))
    (τ : ℕ) :
    ProbabilityTheory.vecCov μ
        (fun ω ↦ remoteMMSEEstimate A eHat₀ τ ω - ltiStateTrajectory A e₀ w τ ω) =
      (lyapunovStep A W)^[τ] Pbar := by
  have hdiff : (fun ω ↦ remoteMMSEEstimate A eHat₀ τ ω - ltiStateTrajectory A e₀ w τ ω) =
      openLoopError A (fun ω ↦ eHat₀ ω - e₀ ω) w τ :=
    funext fun ω ↦ remoteMMSEEstimate_sub_ltiStateTrajectory A e₀ eHat₀ w τ ω
  rw [hdiff]
  exact openLoopError_cov_eq_iterate_lyapunovStep A W Pbar (fun ω ↦ eHat₀ ω - e₀ ω) w
    hPbar hW herr₀_mem hw_mem herr₀_w hw_cross τ

/-- Expected squared Euclidean estimation error equals the trace of the iterated Lyapunov
covariance matrix (Eqs. 6–7 of `\label{eg:1}`). -/
theorem openLoopError_sqNorm_integral_eq_trace [IsProbabilityMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (err₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀_mean : ProbabilityTheory.vecMean μ err₀ = 0)
    (hw_mean : ∀ k, ProbabilityTheory.vecMean μ (w k) = 0)
    (hPbar : ProbabilityTheory.vecCov μ err₀ = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ err₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IsVecUncorrelated μ err₀ (w k))
    (hw_cross : ∀ m k, m < k → ProbabilityTheory.IsVecUncorrelated μ (w m) (w k))
    (τ : ℕ) :
    (∫ ω, ∑ i : Fin l, (openLoopError A err₀ w τ ω i) ^ 2 ∂μ) =
      ((lyapunovStep A W)^[τ] Pbar).trace := by
  have hmem := memLp_openLoopError (μ := μ) A err₀ w herr₀_mem hw_mem τ
  have hmean := openLoopError_vecMean_zero A err₀ w
    (fun i ↦ (herr₀_mem i).integrable one_le_two)
    (fun k i ↦ (hw_mem k i).integrable one_le_two)
    herr₀_mean hw_mean τ
  have hcov := openLoopError_cov_eq_iterate_lyapunovStep A W Pbar err₀ w
    hPbar hW herr₀_mem hw_mem herr₀_w hw_cross τ
  have hdot : (fun ω ↦ ∑ i : Fin l, (openLoopError A err₀ w τ ω i) ^ 2) =
      fun ω ↦ openLoopError A err₀ w τ ω ⬝ᵥ openLoopError A err₀ w τ ω :=
    funext fun ω ↦ by simp [dotProduct, sq]
  rw [hdot, ProbabilityTheory.integral_dotProduct_self_eq_vecMean_add_trace_vecCov hmem,
    hmean, dotProduct_zero, zero_add, hcov]

/-- Orthogonal-projection MSE decomposition (Example 1, `\label{eg:1}`): any `L²` estimator `est`
whose discrepancy from `remoteMMSEEstimate A eHat₀ τ` is uncorrelated with `openLoopError` incurs
mean-squared error equal to the excess variance `𝔼[‖est - eHat_τ‖²]` plus
`Tr((lyapunovStep A W)^[τ] Pbar)`. -/
theorem remoteMMSEEstimate_mmse_optimality [IsProbabilityMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀_mean : ProbabilityTheory.vecMean μ (fun ω ↦ eHat₀ ω - e₀ ω) = 0)
    (hw_mean : ∀ k, ProbabilityTheory.vecMean μ (w k) = 0)
    (hPbar : ProbabilityTheory.vecCov μ (fun ω ↦ eHat₀ ω - e₀ ω) = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (heHat₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i) 2 μ)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i - e₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IsVecUncorrelated μ (fun ω ↦ eHat₀ ω - e₀ ω) (w k))
    (hw_cross : ∀ m k, m < k → ProbabilityTheory.IsVecUncorrelated μ (w m) (w k))
    (τ : ℕ) (est : Ω → Fin l → ℝ)
    (hest_mem : ∀ i, MemLp (fun ω ↦ est ω i) 2 μ)
    (horth : ProbabilityTheory.IsVecUncorrelated μ
      (fun ω ↦ est ω - remoteMMSEEstimate A eHat₀ τ ω)
      (openLoopError A (fun ω ↦ eHat₀ ω - e₀ ω) w τ)) :
    (∫ ω, ∑ i : Fin l, (est ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ) =
      (∫ ω, ∑ i : Fin l, (est ω i - remoteMMSEEstimate A eHat₀ τ ω i) ^ 2 ∂μ) +
        ((lyapunovStep A W)^[τ] Pbar).trace := by
  let err₀ : Ω → Fin l → ℝ := fun ω ↦ eHat₀ ω - e₀ ω
  let eHatτ : Ω → Fin l → ℝ := remoteMMSEEstimate A eHat₀ τ
  let eτ : Ω → Fin l → ℝ := ltiStateTrajectory A e₀ w τ
  let errτ : Ω → Fin l → ℝ := openLoopError A err₀ w τ
  let δ : Ω → Fin l → ℝ := fun ω ↦ est ω - eHatτ ω
  have heHatτ_mem : ∀ i, MemLp (fun ω ↦ eHatτ ω i) 2 μ :=
    ProbabilityTheory.memLp_stateTrajectory (fun _ ↦ A)
      (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ)) (fun _ ↦ 0)
      (fun _ ↦ (0 : Matrix (Fin l) (Fin 0) ℝ)) heHat₀_mem (fun _ i ↦ Fin.elim0 i) τ
  have herrτ_mem : ∀ i, MemLp (fun ω ↦ errτ ω i) 2 μ :=
    memLp_openLoopError (μ := μ) A err₀ w herr₀_mem hw_mem τ
  have hδ_mem : ∀ i, MemLp (fun ω ↦ δ ω i) 2 μ :=
    fun i ↦ (hest_mem i).sub (heHatτ_mem i)
  have herrτ_mean : ProbabilityTheory.vecMean μ errτ = 0 :=
    openLoopError_vecMean_zero A err₀ w
      (fun i ↦ (herr₀_mem i).integrable one_le_two)
      (fun k i ↦ (hw_mem k i).integrable one_le_two)
      herr₀_mean hw_mean τ
  have hcross_zero : ∀ i : Fin l, ∫ ω, δ ω i * errτ ω i ∂μ = 0 := by
    intro i
    have hcov_eq := ProbabilityTheory.covariance_eq_sub (hδ_mem i) (herrτ_mem i)
    have hcov0 : ProbabilityTheory.covariance (fun ω ↦ δ ω i) (fun ω ↦ errτ ω i) μ = 0 :=
      horth i i
    have hmean0 : ∫ ω, errτ ω i ∂μ = 0 := by
      simpa only [ProbabilityTheory.vecMean_apply, Pi.zero_apply] using congr_fun herrτ_mean i
    rw [hcov0, hmean0, mul_zero, sub_zero] at hcov_eq
    exact hcov_eq.symm
  have hδ_sq_int : ∀ i : Fin l, Integrable (fun ω ↦ δ ω i ^ 2) μ := fun i ↦
    ((hδ_mem i).integrable_mul (hδ_mem i)).congr
      (Filter.Eventually.of_forall fun ω ↦ (sq (δ ω i)).symm)
  have herrτ_sq_int : ∀ i : Fin l, Integrable (fun ω ↦ errτ ω i ^ 2) μ := fun i ↦
    ((herrτ_mem i).integrable_mul (herrτ_mem i)).congr
      (Filter.Eventually.of_forall fun ω ↦ (sq (errτ ω i)).symm)
  have hcross_int : ∀ i : Fin l, Integrable (fun ω ↦ 2 * (δ ω i * errτ ω i)) μ :=
    fun i ↦ ((hδ_mem i).integrable_mul (herrτ_mem i)).const_mul 2
  have hpt : (fun ω ↦ ∑ i : Fin l, (est ω i - eτ ω i) ^ 2) =
      fun ω ↦ ∑ i : Fin l, (δ ω i ^ 2 + (errτ ω i ^ 2 + 2 * (δ ω i * errτ ω i))) := by
    ext ω
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub := congr_fun (remoteMMSEEstimate_sub_ltiStateTrajectory A e₀ eHat₀ w τ ω) i
    have hsplit : est ω i - eτ ω i = δ ω i + errτ ω i := by
      dsimp only [δ, errτ, eHatτ, eτ, err₀, Pi.sub_apply] at hsub ⊢
      linarith
    rw [hsplit]
    ring
  rw [show (∫ ω, ∑ i : Fin l, (est ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ) =
      ∫ ω, ∑ i : Fin l, (est ω i - eτ ω i) ^ 2 ∂μ from rfl,
    hpt, integral_finsetSum Finset.univ
      (f := fun i ω ↦ δ ω i ^ 2 + (errτ ω i ^ 2 + 2 * (δ ω i * errτ ω i)))
      fun i _ ↦ (hδ_sq_int i).add ((herrτ_sq_int i).add (hcross_int i))]
  have hterm : ∀ i : Fin l,
      (∫ ω, (δ ω i ^ 2 + (errτ ω i ^ 2 + 2 * (δ ω i * errτ ω i))) ∂μ) =
        (∫ ω, δ ω i ^ 2 ∂μ) + ∫ ω, errτ ω i ^ 2 ∂μ := by
    intro i
    rw [integral_add (f := fun ω ↦ δ ω i ^ 2)
        (g := fun ω ↦ errτ ω i ^ 2 + 2 * (δ ω i * errτ ω i))
        (hδ_sq_int i) ((herrτ_sq_int i).add (hcross_int i)),
      integral_add (f := fun ω ↦ errτ ω i ^ 2) (g := fun ω ↦ 2 * (δ ω i * errτ ω i))
        (herrτ_sq_int i) (hcross_int i),
      integral_const_mul, hcross_zero i, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib,
    ← integral_finsetSum Finset.univ (f := fun i ω ↦ δ ω i ^ 2) fun i _ ↦ hδ_sq_int i,
    ← integral_finsetSum Finset.univ (f := fun i ω ↦ errτ ω i ^ 2) fun i _ ↦ herrτ_sq_int i,
    openLoopError_sqNorm_integral_eq_trace A W Pbar err₀ w herr₀_mean hw_mean
      hPbar hW herr₀_mem hw_mem herr₀_w hw_cross τ]
  dsimp only [δ, eHatτ, Pi.sub_apply]

/-- Orthogonal-projection MSE decomposition (Example 1, `\label{eg:1}`) for independent `L²`
disturbances via `ProbabilityTheory.IndepFun.isVecUncorrelated`. -/
theorem remoteMMSEEstimate_mmse_optimality_of_indep [IsProbabilityMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀_mean : ProbabilityTheory.vecMean μ (fun ω ↦ eHat₀ ω - e₀ ω) = 0)
    (hw_mean : ∀ k, ProbabilityTheory.vecMean μ (w k) = 0)
    (hPbar : ProbabilityTheory.vecCov μ (fun ω ↦ eHat₀ ω - e₀ ω) = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (heHat₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i) 2 μ)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i - e₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IndepFun (fun ω ↦ eHat₀ ω - e₀ ω) (w k) μ)
    (hw_indep : ∀ m k, m < k → ProbabilityTheory.IndepFun (w m) (w k) μ)
    (τ : ℕ) (est : Ω → Fin l → ℝ)
    (hest_mem : ∀ i, MemLp (fun ω ↦ est ω i) 2 μ)
    (horth : ProbabilityTheory.IsVecUncorrelated μ
      (fun ω ↦ est ω - remoteMMSEEstimate A eHat₀ τ ω)
      (openLoopError A (fun ω ↦ eHat₀ ω - e₀ ω) w τ)) :
    (∫ ω, ∑ i : Fin l, (est ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ) =
      (∫ ω, ∑ i : Fin l, (est ω i - remoteMMSEEstimate A eHat₀ τ ω i) ^ 2 ∂μ) +
        ((lyapunovStep A W)^[τ] Pbar).trace :=
  remoteMMSEEstimate_mmse_optimality A W Pbar e₀ eHat₀ w herr₀_mean hw_mean hPbar hW
    heHat₀_mem herr₀_mem hw_mem
    (fun k ↦ (herr₀_w k).isVecUncorrelated herr₀_mem (hw_mem k))
    (fun m k hmk ↦ (hw_indep m k hmk).isVecUncorrelated (hw_mem m) (hw_mem k))
    τ est hest_mem horth

/-- MMSE lower bound (Example 1, `\label{eg:1}`): `Tr((lyapunovStep A W)^[τ] Pbar)` lower-bounds
the mean-squared error of any `L²` estimator `est` whose discrepancy from `remoteMMSEEstimate` is
uncorrelated with `openLoopError`. -/
theorem remoteMMSEEstimate_mmse_optimality_le [IsProbabilityMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀_mean : ProbabilityTheory.vecMean μ (fun ω ↦ eHat₀ ω - e₀ ω) = 0)
    (hw_mean : ∀ k, ProbabilityTheory.vecMean μ (w k) = 0)
    (hPbar : ProbabilityTheory.vecCov μ (fun ω ↦ eHat₀ ω - e₀ ω) = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (heHat₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i) 2 μ)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i - e₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IsVecUncorrelated μ (fun ω ↦ eHat₀ ω - e₀ ω) (w k))
    (hw_cross : ∀ m k, m < k → ProbabilityTheory.IsVecUncorrelated μ (w m) (w k))
    (τ : ℕ) (est : Ω → Fin l → ℝ)
    (hest_mem : ∀ i, MemLp (fun ω ↦ est ω i) 2 μ)
    (horth : ProbabilityTheory.IsVecUncorrelated μ
      (fun ω ↦ est ω - remoteMMSEEstimate A eHat₀ τ ω)
      (openLoopError A (fun ω ↦ eHat₀ ω - e₀ ω) w τ)) :
    ((lyapunovStep A W)^[τ] Pbar).trace ≤
      ∫ ω, ∑ i : Fin l, (est ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ := by
  have heq := remoteMMSEEstimate_mmse_optimality A W Pbar e₀ eHat₀ w herr₀_mean hw_mean
    hPbar hW heHat₀_mem herr₀_mem hw_mem herr₀_w hw_cross τ est hest_mem horth
  have hnonneg : 0 ≤
      ∫ ω, ∑ i : Fin l, (est ω i - remoteMMSEEstimate A eHat₀ τ ω i) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

/-- MMSE lower bound (Example 1, `\label{eg:1}`) for independent `L²` disturbances. -/
theorem remoteMMSEEstimate_mmse_optimality_le_of_indep [IsProbabilityMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀_mean : ProbabilityTheory.vecMean μ (fun ω ↦ eHat₀ ω - e₀ ω) = 0)
    (hw_mean : ∀ k, ProbabilityTheory.vecMean μ (w k) = 0)
    (hPbar : ProbabilityTheory.vecCov μ (fun ω ↦ eHat₀ ω - e₀ ω) = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (heHat₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i) 2 μ)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i - e₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IndepFun (fun ω ↦ eHat₀ ω - e₀ ω) (w k) μ)
    (hw_indep : ∀ m k, m < k → ProbabilityTheory.IndepFun (w m) (w k) μ)
    (τ : ℕ) (est : Ω → Fin l → ℝ)
    (hest_mem : ∀ i, MemLp (fun ω ↦ est ω i) 2 μ)
    (horth : ProbabilityTheory.IsVecUncorrelated μ
      (fun ω ↦ est ω - remoteMMSEEstimate A eHat₀ τ ω)
      (openLoopError A (fun ω ↦ eHat₀ ω - e₀ ω) w τ)) :
    ((lyapunovStep A W)^[τ] Pbar).trace ≤
      ∫ ω, ∑ i : Fin l, (est ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ :=
  remoteMMSEEstimate_mmse_optimality_le A W Pbar e₀ eHat₀ w herr₀_mean hw_mean hPbar hW
    heHat₀_mem herr₀_mem hw_mem
    (fun k ↦ (herr₀_w k).isVecUncorrelated herr₀_mem (hw_mem k))
    (fun m k hmk ↦ (hw_indep m k hmk).isVecUncorrelated (hw_mem m) (hw_mem k))
    τ est hest_mem horth

/-- Direct MSE comparison showing `remoteMMSEEstimate A eHat₀ τ` achieves minimal mean-squared
error among all `L²` estimators `est` whose discrepancy is uncorrelated with `openLoopError`. -/
theorem remoteMMSEEstimate_mse_le [IsProbabilityMeasure μ]
    (A W Pbar : Matrix (Fin l) (Fin l) ℝ)
    (e₀ eHat₀ : Ω → Fin l → ℝ) (w : ℕ → Ω → Fin l → ℝ)
    (herr₀_mean : ProbabilityTheory.vecMean μ (fun ω ↦ eHat₀ ω - e₀ ω) = 0)
    (hw_mean : ∀ k, ProbabilityTheory.vecMean μ (w k) = 0)
    (hPbar : ProbabilityTheory.vecCov μ (fun ω ↦ eHat₀ ω - e₀ ω) = Pbar)
    (hW : ∀ k, ProbabilityTheory.vecCov μ (w k) = W)
    (heHat₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i) 2 μ)
    (herr₀_mem : ∀ i, MemLp (fun ω ↦ eHat₀ ω i - e₀ ω i) 2 μ)
    (hw_mem : ∀ k i, MemLp (fun ω ↦ w k ω i) 2 μ)
    (herr₀_w : ∀ k, ProbabilityTheory.IsVecUncorrelated μ (fun ω ↦ eHat₀ ω - e₀ ω) (w k))
    (hw_cross : ∀ m k, m < k → ProbabilityTheory.IsVecUncorrelated μ (w m) (w k))
    (τ : ℕ) (est : Ω → Fin l → ℝ)
    (hest_mem : ∀ i, MemLp (fun ω ↦ est ω i) 2 μ)
    (horth : ProbabilityTheory.IsVecUncorrelated μ
      (fun ω ↦ est ω - remoteMMSEEstimate A eHat₀ τ ω)
      (openLoopError A (fun ω ↦ eHat₀ ω - e₀ ω) w τ)) :
    (∫ ω, ∑ i : Fin l, (remoteMMSEEstimate A eHat₀ τ ω i -
      ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ) ≤
      ∫ ω, ∑ i : Fin l, (est ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ := by
  have hle := remoteMMSEEstimate_mmse_optimality_le A W Pbar e₀ eHat₀ w herr₀_mean hw_mean
    hPbar hW heHat₀_mem herr₀_mem hw_mem herr₀_w hw_cross τ est hest_mem horth
  have htr : (∫ ω, ∑ i : Fin l,
      (remoteMMSEEstimate A eHat₀ τ ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2 ∂μ) =
      ((lyapunovStep A W)^[τ] Pbar).trace := by
    have hpt : (fun ω ↦ ∑ i : Fin l,
        (remoteMMSEEstimate A eHat₀ τ ω i - ltiStateTrajectory A e₀ w τ ω i) ^ 2) =
        fun ω ↦ ∑ i : Fin l, (openLoopError A (fun ω' ↦ eHat₀ ω' - e₀ ω') w τ ω i) ^ 2 := by
      ext ω
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Pi.sub_apply, remoteMMSEEstimate_sub_ltiStateTrajectory]
    rw [hpt]
    exact openLoopError_sqNorm_integral_eq_trace A W Pbar (fun ω ↦ eHat₀ ω - e₀ ω) w
      herr₀_mean hw_mean hPbar hW herr₀_mem hw_mem herr₀_w hw_cross τ
  linarith

end SecondOrderMoments

end ProbabilisticDerivation

end

end Papers.arxiv_2305_13706
