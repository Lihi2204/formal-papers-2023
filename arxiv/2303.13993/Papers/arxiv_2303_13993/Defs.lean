module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Types and Core Definitions for `arXiv:2303.13993v1`

Core system setup, MHPE objectives, nominal feedback assumptions, and augmented state/window
structures from Flayac, Nair, and Shames (`arXiv:2303.13993v1`).
-/

public section

namespace Papers.arxiv_2303_13993

open Filter Metric PaperLib Set Topology

/-- Parametrized discrete-time nonlinear dynamical system `x_{t+1} = f(x_t, u_t, p)` with
observations `y_t = h(x_t, p) + v_t`, `C^3` maps, compact control set, and closed convex
parameter set (`eq:gen_dyn_sys`, `as:regularity+compact_control_set`). -/
@[ext]
structure ParamDynamics (nx nu np ny : ℕ) where
  /-- State transition map `f(x, u, p)`. -/
  f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
    EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx)
  /-- Observation map `h(x, p)`. -/
  h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin ny)
  /-- Admissible control set `\mathcal{U}`. -/
  ctrlSet : Set (EuclideanSpace ℝ (Fin nu))
  /-- Known parameter domain `\mathcal{P}`. -/
  paramSet : Set (EuclideanSpace ℝ (Fin np))
  /-- True unknown parameter `\bar{p} \in \mathcal{P}`. -/
  trueParam : EuclideanSpace ℝ (Fin np)
  trueParam_mem : trueParam ∈ paramSet
  f_zero : f 0 0 trueParam = 0
  f_contDiff : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin nx) ×
    EuclideanSpace ℝ (Fin nu) × EuclideanSpace ℝ (Fin np) ↦ f z.1 z.2.1 z.2.2)
  h_contDiff : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin nx) ×
    EuclideanSpace ℝ (Fin np) ↦ h z.1 z.2)
  ctrlSet_compact : IsCompact ctrlSet
  paramSet_closed : IsClosed paramSet
  paramSet_convex : Convex ℝ paramSet

/-- Smooth non-negative convex penalty function `\theta : \mathbb{R}^{n_p} \to \mathbb{R}`
vanishing on `\mathcal{P}` (`as:penalisation`). -/
@[ext]
structure PenaltyFunction (np : ℕ) (paramSet : Set (EuclideanSpace ℝ (Fin np))) where
  /-- Underlying scalar penalty map `\theta`. -/
  toFun : EuclideanSpace ℝ (Fin np) → ℝ
  nonneg : ∀ p, 0 ≤ toFun p
  contDiff : ContDiff ℝ ⊤ toFun
  convexOn : ConvexOn ℝ Set.univ toFun
  eq_zero_on_paramSet : ∀ p ∈ paramSet, toFun p = 0

instance instCoeFunPenaltyFunction {np : ℕ} {paramSet : Set (EuclideanSpace ℝ (Fin np))} :
    CoeFun (PenaltyFunction np paramSet) fun _ ↦ EuclideanSpace ℝ (Fin np) → ℝ where
  coe θ := θ.toFun

/-- Uniform bound `0 < \nu` on disturbance sequences `(v_t, v_t^0)` (`as:bounded_noise`). -/
@[expose] def IsBoundedNoise {nx ny : ℕ} (ν : ℝ) (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  0 < ν ∧ ∀ t : ℕ, ‖v t‖ ≤ ν ∧ ‖v0 t‖ ≤ ν

@[simp, grind =]
theorem isBoundedNoise_iff {nx ny : ℕ} (ν : ℝ) (v : ℕ → EuclideanSpace ℝ (Fin ny))
    (v0 : ℕ → EuclideanSpace ℝ (Fin nx)) :
    IsBoundedNoise ν v v0 ↔ 0 < ν ∧ ∀ t : ℕ, ‖v t‖ ≤ ν ∧ ‖v0 t‖ ≤ ν := Iff.rfl

/-- Finite-horizon state rollout `x_k` from `xInit` under control sequence `uSeq` and parameter
`p`, built on canonical `Dynamics.stateRollout`. -/
@[expose] def horizonState {nx nu np ny : ℕ} (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin L) : EuclideanSpace ℝ (Fin nx) :=
  Dynamics.stateRollout (fun _ x u ↦ dyn.f x u p) xInit
    (fun j ↦ if hj : j < L then uSeq ⟨j, hj⟩ else 0) k.1

/-- Predicted observation `h(x_k, p)` along `horizonState`. -/
@[expose] def horizonPredOutput {nx nu np ny : ℕ} (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin L) : EuclideanSpace ℝ (Fin ny) :=
  dyn.h (horizonState dyn xInit uSeq p k) p

@[simp, grind =]
theorem horizonPredOutput_apply {nx nu np ny : ℕ} (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) (k : Fin L) :
    horizonPredOutput dyn xInit uSeq p k = dyn.h (horizonState dyn xInit uSeq p k) p := rfl

/-- Noisy MHPE cumulative output error `C` (`eq:noisy_MHE`). -/
@[expose] noncomputable def cumulativeError {nx nu np ny : ℕ} (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
    (p : EuclideanSpace ℝ (Fin np)) : ℝ :=
  ∑ k : Fin L, ‖(horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k) -
    horizonPredOutput dyn xInit uSeq p k‖ ^ 2 + θ p

/-- Noise-free MHPE cumulative output error `\widebar{C}` (`eq:noise_free_MHE`). -/
@[expose] noncomputable def noiseFreeError {nx nu np ny : ℕ} (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np)) : ℝ :=
  cumulativeError dyn θ xInit uSeq 0 p

/-- Nominal globally ISS state feedback `\kappa` and global ISS-Lyapunov function `V`
(`as:ISS_nominal_state_feedback`). -/
structure NominalISSFeedbackAssump {nx nu np ny : ℕ} (dyn : ParamDynamics nx nu np ny)
    (κ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nu))
    (Lκ : NNReal) (V : EuclideanSpace ℝ (Fin nx) → ℝ)
    (αLow αHigh α σ : ℝ → ℝ) : Prop where
  mem_ctrlSet : ∀ x p, κ x p ∈ dyn.ctrlSet
  lipschitz : LipschitzWith Lκ
    (fun z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np) ↦ κ z.1 z.2)
  map_zero : κ 0 dyn.trueParam = 0
  isClassKInf_αLow : ODE.IsClassKInf αLow
  isClassKInf_αHigh : ODE.IsClassKInf αHigh
  isClassKInf_α : ODE.IsClassKInf α
  isClassK_σ : ODE.IsClassK σ
  lyap_bounds : ∀ x, αLow ‖x‖ ≤ V x ∧ V x ≤ αHigh ‖x‖
  lyap_step : ∀ x d,
    V (dyn.f x (κ x dyn.trueParam + d) dyn.trueParam) - V x ≤ -α ‖x‖ + σ ‖d‖

/-- `s`-homogeneous class-`\mathcal{K}_\infty` function (`as:homogeneous`). -/
@[expose] def IsHomogeneousClassKInf (σ : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ODE.IsClassKInf σ ∧
    ∀ {lam r : ℝ}, 0 < lam → 0 ≤ r → σ (lam * r) = lam ^ s * σ r

/-- Augmented closed-loop state `\chi_t = (x_t, e_t)` (`eq:gen_aug_sys`). -/
abbrev AugState (nx np : ℕ) :=
  EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin np)

/-- Augmented disturbance `w_t` (`eq:gen_aug_sys`). -/
abbrev AugDisturbance (np nx : ℕ) :=
  EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx)

/-- Sliding window state `(winX, winU, pHat)` for closed-loop MHE-MPC evolution. -/
structure ClosedLoopWindow (nx nu np L' : ℕ) where
  /-- Window of `L' + 2` past and current plant states. -/
  winX : Fin (L' + 2) → EuclideanSpace ℝ (Fin nx)
  /-- Window of `L' + 1` past applied controls. -/
  winU : Fin (L' + 1) → EuclideanSpace ℝ (Fin nu)
  /-- Current online parameter estimate `\hat{p}_t`. -/
  pHat : EuclideanSpace ℝ (Fin np)

end Papers.arxiv_2303_13993
