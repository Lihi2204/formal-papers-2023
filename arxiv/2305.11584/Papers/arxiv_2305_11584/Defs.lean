module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Shixiang Chen, Liang
   Ding, Dacheng Tao, "Dynamic Regularized Sharpness Aware Minimization in Federated Learning:
   Approaching Global Consistency and Smooth Landscape", arXiv:2305.11584 (v2),
   https://arxiv.org/abs/2305.11584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Federated Dynamic Regularized Sharpness-Aware Minimization: Objectives, Lagrangians, and Updates

This module formalizes the optimization objectives, first-order inner-maximization closed forms,
augmented Lagrangian decompositions, algorithmic update operators, and smoothness / stochastic
gradient assumptions of `arXiv:2305.11584v2` under standard Lean axioms:

1. **Federated learning and sharpness-aware minimization objectives**: `fedObjective`,
   `localExpectedLoss`, `samObjective`, closed-form ball maximizer `ballRayMax`, and the
   first-order Taylor SAM gradient approximation `samApproxGrad`.
2. **`FedSAM` vs. global consensus SAM (`FedSMOO`)**: `fedSAMObjective`, `fedSAMApproxGrad`,
   `globalSAMObjective`, the exact consensus-constraint reformulation equivalence, the general
   subadditivity inequality `globalSAMObjective ≤ fedSAMObjective`, and a concrete two-client
   heterogeneity gap witness.
3. **Perturbation and parameter augmented Lagrangians**: `localPerturbAugLagrangian`,
   `localPerturbDirection`, `perturbDualUpdate`, `globalPerturbDirection`, completing-the-square
   identities and exact closed-form ball maximizers for both local and global perturbations,
   `globalParamAugLagrangian`, `localRegObjective`, and exact global parameter minimization.
4. **`FedSMOO` local/server update operators and standing assumptions**: `fedSMOOLocalStep`,
   `fedSMOOLocalDualUpdate`, `fedSMOOServerDualUpdate`, `fedSMOOServerAvg`,
   `fedSMOOServerParamUpdate`, the deterministic global-local dual average invariant, and
   standing smoothness (`AllClientsLSmooth`) and unbiased bounded-variance gradient
   (`IsUnbiasedBoundedVarEstimator`) predicates.

## Main declarations

* `Papers.«arxiv-2305.11584».fedObjective`, `Papers.«arxiv-2305.11584».samObjective`,
  `Papers.«arxiv-2305.11584».ballRayMax`, `Papers.«arxiv-2305.11584».inner_le_inner_ballRayMax`
* `Papers.«arxiv-2305.11584».fedSAMObjective`, `Papers.«arxiv-2305.11584».globalSAMObjective`,
  `Papers.«arxiv-2305.11584».globalSAMObjective_eq_consensus_sSup`,
  `Papers.«arxiv-2305.11584».globalSAMObjective_le_fedSAMObjective`,
  `Papers.«arxiv-2305.11584».exists_two_client_globalSAM_lt_fedSAM`
* `Papers.«arxiv-2305.11584».localPerturbAugLagrangian`,
  `Papers.«arxiv-2305.11584».localPerturbAugLagrangian_le_at_ballRayMax`,
  `Papers.«arxiv-2305.11584».globalPerturbObj_le_at_ballRayMax`
* `Papers.«arxiv-2305.11584».globalParamAugLagrangian`,
  `Papers.«arxiv-2305.11584».localRegObjective`,
  `Papers.«arxiv-2305.11584».fedSMOOServerDualUpdate_eq_avg`
* `Papers.«arxiv-2305.11584».AllClientsLSmooth`,
  `Papers.«arxiv-2305.11584».IsUnbiasedBoundedVarEstimator`

## Source correspondence

* `text/methodology.tex`:
  - `\label{FL}` (lines 29–38): `fedObjective`, `localExpectedLoss`.
  - `\label{SAM}` & `\label{SAM_g_approx}` (lines 42–65): `samObjective`, `ballRayMax`,
    `inner_le_inner_ballRayMax`, `samApproxGrad`.
  - `\label{FedSAM}` & `\label{toy}` (lines 69–98): `fedSAMObjective`, `fedSAMApproxGrad`,
    `globalSAMObjective_le_fedSAMObjective`, `exists_two_client_globalSAM_lt_fedSAM`.
  - `\label{globalSAM}` & `\label{our}` (lines 107–129): `globalSAMObjective`,
    `globalSAMObjective_eq_consensus_sSup`.
  - `\label{AL4SAM}`, `\label{update_s_i}`, `\label{update_s}` (lines 133–157):
    `localPerturbAugLagrangian`, `localPerturbDirection`, `perturbDualUpdate`,
    `globalPerturbDirection`, `localPerturbAugLagrangian_le_at_ballRayMax`,
    `globalPerturbObj_le_at_ballRayMax`.
  - `\label{AL4Min}`, `\label{localupdate}`, `\label{algorithm}` (lines 161–205):
    `globalParamAugLagrangian`, `localRegObjective`, `globalParamAugLagrangian_ge_at_serverUpdate`,
    `fedSMOOLocalStep`, `fedSMOOLocalDualUpdate`, `fedSMOOServerDualUpdate`, `fedSMOOServerAvg`,
    `fedSMOOServerParamUpdate`, `fedSMOOServerDualUpdate_eq_avg`.
* `text/theoretical_analysis.tex`:
  - `\label{Lsmooth}` (lines 6–9): `AllClientsLSmooth`.
  - `\label{bounded_stochastic_gradient}` (lines 10–13): `IsUnbiasedBoundedVarEstimator`.

## Formalization notes

None in the definitions and closed-form subproblem identities of this module. Note that in
`\label{globalSAM}` (`text/methodology.tex:110-115`) the prose specifies a single global
perturbation `s` shared across all clients, made explicit by the consensus constraint `s_i = s` in
`\label{our}` (`text/methodology.tex:119-129`); `globalSAMObjective` and
`globalSAMObjective_eq_consensus_sSup` formalize this shared-perturbation objective directly, while
`localPerturbAugLagrangian_le_at_ballRayMax` and `globalPerturbObj_le_at_ballRayMax` make explicit
the tacit nonzero-direction condition in the denominators of `\label{update_s_i}` and
`\label{update_s}`.
-/

public section

namespace Papers.arxiv_2305_11584

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

/-! ### 1. Federated Objective and Smoothness Preservation -/

section FederatedObjective

/-- Empirical global federated objective `f(w) = (1 / m) * ∑ i, f_i(w)` over `m` clients. -/
noncomputable def fedObjective {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) (w : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f i w

theorem fedObjective_def {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) :
    fedObjective f = fun w ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f i w := by rfl

@[simp, grind =]
theorem fedObjective_apply {m : ℕ} {E : Type*} (f : Fin m → E → ℝ) (w : E) :
    fedObjective f w = (m : ℝ)⁻¹ * ∑ i : Fin m, f i w := by rfl

/-- Local client population/empirical risk `f_i(w) = ∫ ε, F_i(w, ε) ∂𝒟_i`. -/
noncomputable def localExpectedLoss {Ω E : Type*} [MeasurableSpace Ω]
    (𝒟 : Measure Ω) (F : E → Ω → ℝ) (w : E) : ℝ :=
  ∫ ε, F w ε ∂𝒟

theorem localExpectedLoss_def {Ω E : Type*} [MeasurableSpace Ω]
    (𝒟 : Measure Ω) (F : E → Ω → ℝ) :
    localExpectedLoss 𝒟 F = fun w ↦ ∫ ε, F w ε ∂𝒟 := by rfl

@[simp, grind =]
theorem localExpectedLoss_apply {Ω E : Type*} [MeasurableSpace Ω]
    (𝒟 : Measure Ω) (F : E → Ω → ℝ) (w : E) :
    localExpectedLoss 𝒟 F w = ∫ ε, F w ε ∂𝒟 := by rfl

/-- Global averaged gradient `(1 / m) • ∑ i, grad_f_i(w)` across `m` clients. -/
noncomputable def fedGrad {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (grad_f : Fin m → E → E) (w : E) : E :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, grad_f i w

theorem fedGrad_def {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (grad_f : Fin m → E → E) :
    fedGrad grad_f = fun w ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, grad_f i w := by rfl

@[simp, grind =]
theorem fedGrad_apply {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (grad_f : Fin m → E → E) (w : E) :
    fedGrad grad_f w = (m : ℝ)⁻¹ • ∑ i : Fin m, grad_f i w := by rfl

/-- Standing `L`-smoothness assumption across all `m` client loss functions. -/
def AllClientsLSmooth {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : Fin m → E → ℝ) (grad_f : Fin m → E → E) : Prop :=
  ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (grad_f i)

theorem allClientsLSmooth_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : Fin m → E → ℝ) (grad_f : Fin m → E → E) :
    AllClientsLSmooth L f grad_f = ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (grad_f i) := by
  rfl

@[simp, grind =]
theorem allClientsLSmooth_iff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {grad_f : Fin m → E → E} :
    AllClientsLSmooth L f grad_f ↔ ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (grad_f i) := by
  rfl

/-- If every client objective `f i` is `L`-smooth with gradient `grad_f i` and `0 < m`, then the
global federated objective `fedObjective f` is `L`-smooth with gradient `fedGrad grad_f`. -/
theorem AllClientsLSmooth.hasLipschitzGrad_fedObjective {m : ℕ} (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {grad_f : Fin m → E → E}
    (hL : AllClientsLSmooth L f grad_f) :
    TauCeti.HasLipschitzGrad L (fedObjective f) (fedGrad grad_f) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hL_nn : 0 ≤ L := (hL i₀).nonneg
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL_nn, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin m, f i w)
        (∑ i : Fin m, innerSL ℝ (grad_f i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hL i).hasFDerivAt x
    have hsmul : HasFDerivAt (fun w ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f i w)
        ((m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (grad_f i x)) x :=
      hsum.const_smul (m : ℝ)⁻¹
    have hlin : (m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (grad_f i x) =
        innerSL ℝ (fedGrad grad_f x) := by
      ext v
      simp [fedGrad_apply]
    rw [fedObjective_def, ← hlin]
    exact hsmul
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [fedGrad_apply, fedGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (grad_f i x - grad_f i y)‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖grad_f i x - grad_f i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hL i).lipschitz x y)
            (inv_nonneg.mpr hm_pos.le)
      _ = L * ‖x - y‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne']

/-- Unbiased stochastic gradient estimator with variance bounded by `σ_l ^ 2`. -/
def IsUnbiasedBoundedVarEstimator {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (target : E) (σ_l : ℝ) (g : Ω → E) : Prop :=
  0 ≤ σ_l ∧ Integrable g μ ∧ MemLp (fun ω ↦ g ω - target) 2 μ ∧
    (∫ ω, g ω ∂μ = target) ∧ ∫ ω, ‖g ω - target‖ ^ 2 ∂μ ≤ σ_l ^ 2

theorem isUnbiasedBoundedVarEstimator_def {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (target : E) (σ_l : ℝ) (g : Ω → E) :
    IsUnbiasedBoundedVarEstimator μ target σ_l g =
      (0 ≤ σ_l ∧ Integrable g μ ∧ MemLp (fun ω ↦ g ω - target) 2 μ ∧
        (∫ ω, g ω ∂μ = target) ∧ ∫ ω, ‖g ω - target‖ ^ 2 ∂μ ≤ σ_l ^ 2) := by rfl

@[simp, grind =]
theorem isUnbiasedBoundedVarEstimator_iff {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {target : E} {σ_l : ℝ} {g : Ω → E} :
    IsUnbiasedBoundedVarEstimator μ target σ_l g ↔
      0 ≤ σ_l ∧ Integrable g μ ∧ MemLp (fun ω ↦ g ω - target) 2 μ ∧
        (∫ ω, g ω ∂μ = target) ∧ ∫ ω, ‖g ω - target‖ ^ 2 ∂μ ≤ σ_l ^ 2 := by rfl

end FederatedObjective

/-! ### 2. Sharpness-Aware Minimization and Closed-Form Ball Ray Maximizers -/

section SAMAndBallMax

/-- Sharpness-aware minimization objective `sup_{‖s‖ ≤ r} g(w + s)`. -/
noncomputable def samObjective {E : Type*} [SeminormedAddCommGroup E]
    (g : E → ℝ) (r : ℝ) (w : E) : ℝ :=
  sSup ((fun s : E ↦ g (w + s)) '' closedBall (0 : E) r)

theorem samObjective_def {E : Type*} [SeminormedAddCommGroup E]
    (g : E → ℝ) (r : ℝ) :
    samObjective g r = fun w ↦ sSup ((fun s : E ↦ g (w + s)) '' closedBall (0 : E) r) := by rfl

@[simp, grind =]
theorem samObjective_apply {E : Type*} [SeminormedAddCommGroup E]
    (g : E → ℝ) (r : ℝ) (w : E) :
    samObjective g r w = sSup ((fun s : E ↦ g (w + s)) '' closedBall (0 : E) r) := by rfl

theorem samObjective_zero_radius {E : Type*} [NormedAddCommGroup E] (g : E → ℝ) (w : E) :
    samObjective g 0 w = g w := by
  simp [samObjective_apply]

/-- For `‖s‖ ≤ r`, `g(w + s) ≤ samObjective g r w` whenever the ball image is bounded above. -/
theorem le_samObjective_of_mem_closedBall {E : Type*} [SeminormedAddCommGroup E]
    {g : E → ℝ} {r : ℝ} {w s : E} (hs : s ∈ closedBall (0 : E) r)
    (hbdd : BddAbove ((fun u : E ↦ g (w + u)) '' closedBall (0 : E) r)) :
    g (w + s) ≤ samObjective g r w :=
  le_csSup hbdd ⟨s, hs, rfl⟩

/-- Closed-form Euclidean ball ray perturbation `(r / ‖v‖) • v` (vanishing when `v = 0`). -/
noncomputable def ballRayMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v : E) : E :=
  (r / ‖v‖) • v

theorem ballRayMax_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v : E) :
    ballRayMax r v = (r / ‖v‖) • v := by rfl

@[simp, grind =]
theorem ballRayMax_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    ballRayMax r (0 : E) = 0 := by
  simp [ballRayMax_def]

@[simp, grind =]
theorem ballRayMax_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ballRayMax 0 v = 0 := by
  simp [ballRayMax_def]

@[simp]
theorem norm_ballRayMax_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {v : E} (hv : v ≠ 0) :
    ‖ballRayMax r v‖ = r := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [ballRayMax_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hr,
    abs_of_pos hnv, div_mul_cancel₀ r hnv.ne']

/-- The ray perturbation `ballRayMax r v` always has norm at most `r` when `0 ≤ r`. -/
theorem norm_ballRayMax_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ‖ballRayMax r v‖ ≤ r := by
  by_cases hv : v = 0
  · simp [hv, hr]
  · exact (norm_ballRayMax_of_ne_zero hr hv).le

theorem mem_closedBall_ballRayMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ballRayMax r v ∈ closedBall (0 : E) r := by
  simpa [mem_closedBall_zero_iff] using norm_ballRayMax_le hr v

@[simp]
theorem inner_ballRayMax_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (v : E) :
    ⟪ballRayMax r v, v⟫ = r * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [ballRayMax_def, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp [hnv]

@[simp]
theorem inner_ballRayMax_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (v : E) :
    ⟪v, ballRayMax r v⟫ = r * ‖v‖ := by
  rw [real_inner_comm, inner_ballRayMax_left]

/-- **First-order Taylor ball maximization**: for `0 ≤ r`, `ballRayMax r v` maximizes the linear
model `c + ⟪s, v⟫` over all `s ∈ closedBall 0 r`. -/
theorem inner_le_inner_ballRayMax {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} {s v : E} (hs : s ∈ closedBall (0 : E) r) :
    ⟪s, v⟫ ≤ ⟪ballRayMax r v, v⟫ := by
  rw [mem_closedBall_zero_iff] at hs
  rw [inner_ballRayMax_left]
  exact (real_inner_le_norm s v).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg v))

/-- Norm-squared maximization on `closedBall 0 r`: for `0 ≤ r` and nonzero direction `v ≠ 0`,
`ballRayMax r v` maximizes `‖s + v‖ ^ 2` over all `s ∈ closedBall 0 r`. -/
theorem norm_add_sq_le_norm_ballRayMax_add_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {s v : E} (hv : v ≠ 0) (hs : s ∈ closedBall (0 : E) r) :
    ‖s + v‖ ^ 2 ≤ ‖ballRayMax r v + v‖ ^ 2 := by
  rw [mem_closedBall_zero_iff] at hs
  have hmax_norm : ‖ballRayMax r v + v‖ = r + ‖v‖ := by
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hcoef : 0 ≤ r / ‖v‖ + 1 := by positivity
    have heq : ballRayMax r v + v = (r / ‖v‖ + 1) • v := by
      rw [ballRayMax_def, add_smul, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg hcoef, add_mul, div_mul_cancel₀ r hnv.ne', one_mul]
  have htri : ‖s + v‖ ≤ r + ‖v‖ := by linarith [norm_add_le s v]
  rw [hmax_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- First-order SAM gradient approximation `∇g(w + r • ∇g(w) / ‖∇g(w)‖)`. -/
noncomputable def samApproxGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad_g : E → E) (r : ℝ) (w : E) : E :=
  grad_g (w + ballRayMax r (grad_g w))

theorem samApproxGrad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad_g : E → E) (r : ℝ) :
    samApproxGrad grad_g r = fun w ↦ grad_g (w + ballRayMax r (grad_g w)) := by rfl

@[simp, grind =]
theorem samApproxGrad_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad_g : E → E) (r : ℝ) (w : E) :
    samApproxGrad grad_g r w = grad_g (w + ballRayMax r (grad_g w)) := by rfl

end SAMAndBallMax

/-! ### 3. `FedSAM` Objective vs. Global Consensus SAM (`FedSMOO`) -/

section FedSAMVsGlobalSAM

/-- `FedSAM` objective `(1 / m) * ∑ i, sup_{‖s_i‖ ≤ r} f_i(w + s_i)` with independent local
perturbations `s_i` per client. -/
noncomputable def fedSAMObjective {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) (r : ℝ) (w : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, samObjective (f i) r w

theorem fedSAMObjective_def {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) (r : ℝ) :
    fedSAMObjective f r = fun w ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, samObjective (f i) r w := by rfl

@[simp, grind =]
theorem fedSAMObjective_apply {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) (r : ℝ) (w : E) :
    fedSAMObjective f r w = (m : ℝ)⁻¹ * ∑ i : Fin m, samObjective (f i) r w := by rfl

/-- `FedSAM` averaged gradient approximation `(1 / m) • ∑ i, ∇f_i(w + r • ∇f_i(w)/‖∇f_i(w)‖)`. -/
noncomputable def fedSAMApproxGrad {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad_f : Fin m → E → E) (r : ℝ) (w : E) : E :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, samApproxGrad (grad_f i) r w

theorem fedSAMApproxGrad_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad_f : Fin m → E → E) (r : ℝ) :
    fedSAMApproxGrad grad_f r = fun w ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, samApproxGrad (grad_f i) r w := by
  rfl

@[simp, grind =]
theorem fedSAMApproxGrad_apply {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grad_f : Fin m → E → E) (r : ℝ) (w : E) :
    fedSAMApproxGrad grad_f r w = (m : ℝ)⁻¹ • ∑ i : Fin m, samApproxGrad (grad_f i) r w := by rfl

/-- Global SAM objective `sup_{‖s‖ ≤ r} ((1 / m) * ∑ i, f_i(w + s))` with a single global
perturbation `s` shared across all clients. -/
noncomputable def globalSAMObjective {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) (r : ℝ) (w : E) : ℝ :=
  samObjective (fedObjective f) r w

theorem globalSAMObjective_def {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) (r : ℝ) :
    globalSAMObjective f r = fun w ↦ samObjective (fedObjective f) r w := by rfl

@[simp, grind =]
theorem globalSAMObjective_apply {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) (r : ℝ) (w : E) :
    globalSAMObjective f r w = samObjective (fedObjective f) r w := by rfl

/-- **Consensus constraint equivalence**: imposing `wLocal i = w`, `sLocal i = s`, and
`‖sLocal i‖ ≤ r` across all clients `i : Fin m` (`0 < m`) yields the exact same feasible objective
values and supremum as `globalSAMObjective f r w`. -/
theorem globalSAMObjective_eq_consensus_sSup {m : ℕ} (hm : 0 < m)
    {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) (r : ℝ) (w : E) :
    globalSAMObjective f r w =
      sSup {val : ℝ | ∃ (wLocal sLocal : Fin m → E) (s : E),
        (∀ i, wLocal i = w) ∧ (∀ i, sLocal i ∈ closedBall (0 : E) r) ∧
        (∀ i, sLocal i = s) ∧ val = (m : ℝ)⁻¹ * ∑ i : Fin m, f i (wLocal i + sLocal i)} := by
  rw [globalSAMObjective_apply, samObjective_apply]
  congr 1
  ext val
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun _ ↦ w, fun _ ↦ s, s, fun _ ↦ rfl, fun _ ↦ hs, fun _ ↦ rfl, rfl⟩
  · rintro ⟨wLocal, sLocal, s, hw, hs_ball, hs_eq, rfl⟩
    let i₀ : Fin m := ⟨0, hm⟩
    have hs : s ∈ closedBall (0 : E) r := hs_eq i₀ ▸ hs_ball i₀
    refine ⟨s, hs, ?_⟩
    simp [fedObjective_apply, hw, hs_eq]

/-- **Global SAM vs. `FedSAM` subadditivity**: for `0 ≤ r`, the shared-perturbation global SAM
objective never exceeds the split local-perturbation `FedSAM` objective whenever each local ball
image is bounded above. -/
theorem globalSAMObjective_le_fedSAMObjective {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (f : Fin m → E → ℝ) {r : ℝ} (hr : 0 ≤ r) (w : E)
    (hbdd : ∀ i : Fin m, BddAbove ((fun s : E ↦ f i (w + s)) '' closedBall (0 : E) r)) :
    globalSAMObjective f r w ≤ fedSAMObjective f r w := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : (fun s : E ↦ fedObjective f (w + s)) '' closedBall (0 : E) r = {0} := by
      ext y
      simp only [mem_image, fedObjective_apply, Nat.cast_zero, inv_zero, zero_mul,
        mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, mem_closedBall_self hr, hy.symm⟩⟩
    rw [globalSAMObjective_apply, samObjective_apply, hzero, csSup_singleton,
      fedSAMObjective_apply]
    simp
  · have hne : ((fun s : E ↦ fedObjective f (w + s)) '' closedBall (0 : E) r).Nonempty :=
      ⟨fedObjective f (w + 0), 0, mem_closedBall_self hr, rfl⟩
    rw [globalSAMObjective_apply, samObjective_apply, fedSAMObjective_apply]
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [fedObjective_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun i _ ↦ le_samObjective_of_mem_closedBall hs (hbdd i)

/-- **Two-client heterogeneity gap**: on `ℝ` (`m = 2`, `r = 1`), the `2`-smooth quadratic local
objectives `f₀(w) = (w - 1)^2` and `f₁(w) = (w + 1)^2` have distinct local minima `+1` and `-1`,
and at `w = 0` satisfy `globalSAMObjective f 1 0 = 2 < 4 = fedSAMObjective f 1 0`. -/
theorem exists_two_client_globalSAM_lt_fedSAM :
    let f : Fin 2 → ℝ → ℝ := ![fun w ↦ (w - 1) ^ 2, fun w ↦ (w + 1) ^ 2]
    globalSAMObjective f 1 0 = 2 ∧ fedSAMObjective f 1 0 = 4 ∧
      globalSAMObjective f 1 0 < fedSAMObjective f 1 0 := by
  intro f
  have hglob_eq : ∀ s : ℝ, fedObjective f (0 + s) = s ^ 2 + 1 := by
    intro s
    simp [fedObjective_apply, Fin.sum_univ_two, f]
    ring
  have hglob : globalSAMObjective f 1 0 = 2 := by
    rw [globalSAMObjective_apply, samObjective_apply]
    apply le_antisymm
    · refine csSup_le ⟨fedObjective f (0 + 0), 0, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hs
      rw [hglob_eq]
      nlinarith [hs.1, hs.2]
    · refine le_csSup ⟨2, ?_⟩ ⟨1, by simp, by dsimp only; rw [hglob_eq]; ring⟩
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hs
      rw [hglob_eq]
      nlinarith [hs.1, hs.2]
  have hs0 : samObjective (f 0) 1 0 = 4 := by
    rw [samObjective_apply]
    apply le_antisymm
    · refine csSup_le ⟨f 0 (0 + 0), 0, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hs
      simp only [f, Matrix.cons_val_zero, zero_add]
      nlinarith [hs.1, hs.2]
    · refine le_csSup ⟨4, ?_⟩ ⟨-1, by simp, by simp [f]; norm_num⟩
      rintro _ ⟨s, hs, rfl⟩
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hs
      simp only [f, Matrix.cons_val_zero, zero_add]
      nlinarith [hs.1, hs.2]
  have hs1 : samObjective (f 1) 1 0 = 4 := by
    rw [samObjective_apply]
    apply le_antisymm
    · refine csSup_le ⟨f 1 (0 + 0), 0, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hs
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      nlinarith [hs.1, hs.2]
    · refine le_csSup ⟨4, ?_⟩ ⟨1, by simp, by simp [f]; norm_num⟩
      rintro _ ⟨s, hs, rfl⟩
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hs
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      nlinarith [hs.1, hs.2]
  have hfed : fedSAMObjective f 1 0 = 4 := by
    rw [fedSAMObjective_apply, Fin.sum_univ_two, hs0, hs1]
    norm_num
  exact ⟨hglob, hfed, by linarith⟩

end FedSAMVsGlobalSAM

/-! ### 4. Perturbation and Parameter Augmented Lagrangians -/

section AugmentedLagrangians

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local perturbation augmented Lagrangian
`f_i(w_i) + ⟪s_i, ∇f_i(w_i)⟫ + ⟪μ_i, s - s_i⟫ + (1 / (2α)) * ‖s - s_i‖ ^ 2`. -/
noncomputable def localPerturbAugLagrangian (f_i : E → ℝ) (grad_f_i : E → E) (α : ℝ)
    (w_i s_i s μ_i : E) : ℝ :=
  f_i w_i + ⟪s_i, grad_f_i w_i⟫ + ⟪μ_i, s - s_i⟫ + (2 * α)⁻¹ * ‖s - s_i‖ ^ 2

theorem localPerturbAugLagrangian_def (f_i : E → ℝ) (grad_f_i : E → E) (α : ℝ)
    (w_i s_i s μ_i : E) :
    localPerturbAugLagrangian f_i grad_f_i α w_i s_i s μ_i =
      f_i w_i + ⟪s_i, grad_f_i w_i⟫ + ⟪μ_i, s - s_i⟫ + (2 * α)⁻¹ * ‖s - s_i‖ ^ 2 := by rfl

/-- Corrected local perturbation direction `𝓈_i = α • (∇f_i(w_i) - μ_i) - s`. -/
def localPerturbDirection (α : ℝ) (g_i μ_i s : E) : E :=
  α • (g_i - μ_i) - s

theorem localPerturbDirection_def (α : ℝ) (g_i μ_i s : E) :
    localPerturbDirection α g_i μ_i s = α • (g_i - μ_i) - s := by rfl

@[simp, grind =]
theorem localPerturbDirection_one (g_i μ_i s : E) :
    localPerturbDirection 1 g_i μ_i s = (g_i - μ_i) - s := by
  simp [localPerturbDirection_def]

/-- Completing-the-square identity for the local perturbation augmented Lagrangian. -/
theorem localPerturbAugLagrangian_eq_sq (f_i : E → ℝ) (grad_f_i : E → E) {α : ℝ} (hα : α ≠ 0)
    (w_i s_i s μ_i : E) :
    localPerturbAugLagrangian f_i grad_f_i α w_i s_i s μ_i =
      f_i w_i + ⟪μ_i, s⟫ +
        (2 * α)⁻¹ * ‖s_i + localPerturbDirection α (grad_f_i w_i) μ_i s‖ ^ 2 +
        (2 * α)⁻¹ * (‖s‖ ^ 2 - ‖localPerturbDirection α (grad_f_i w_i) μ_i s‖ ^ 2) := by
  set d := localPerturbDirection α (grad_f_i w_i) μ_i s
  have h1 : ‖s - s_i‖ ^ 2 = ‖s_i‖ ^ 2 - 2 * ⟪s_i, s⟫ + ‖s‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq_real]
  have h2 : ‖s_i + d‖ ^ 2 = ‖s_i‖ ^ 2 + 2 * ⟪s_i, d⟫ + ‖d‖ ^ 2 :=
    norm_add_sq_real s_i d
  have h3 : ⟪s_i, d⟫ = α * ⟪s_i, grad_f_i w_i⟫ - α * ⟪s_i, μ_i⟫ - ⟪s_i, s⟫ := by
    simp [d, localPerturbDirection_def, inner_sub_right, inner_smul_right]
    ring
  have h4 : ⟪μ_i, s - s_i⟫ = ⟪μ_i, s⟫ - ⟪s_i, μ_i⟫ := by
    rw [inner_sub_right, real_inner_comm μ_i s_i]
  rw [localPerturbAugLagrangian_def, h1, h2, h3, h4]
  field_simp [hα]
  ring

/-- **Closed-form local perturbation maximizer**: for `0 < α`, `0 ≤ r`, and nonzero perturbation
direction `localPerturbDirection α (grad_f_i w_i) μ_i s ≠ 0`,
`ballRayMax r (localPerturbDirection α (grad_f_i w_i) μ_i s)` maximizes
`s_i ↦ localPerturbAugLagrangian f_i grad_f_i α w_i s_i s μ_i` over `s_i ∈ closedBall 0 r`. -/
theorem localPerturbAugLagrangian_le_at_ballRayMax (f_i : E → ℝ) (grad_f_i : E → E)
    {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (w_i s μ_i : E)
    (hd : localPerturbDirection α (grad_f_i w_i) μ_i s ≠ 0)
    {s_i : E} (hs_i : s_i ∈ closedBall (0 : E) r) :
    localPerturbAugLagrangian f_i grad_f_i α w_i s_i s μ_i ≤
      localPerturbAugLagrangian f_i grad_f_i α w_i
        (ballRayMax r (localPerturbDirection α (grad_f_i w_i) μ_i s)) s μ_i := by
  rw [localPerturbAugLagrangian_eq_sq f_i grad_f_i hα.ne',
    localPerturbAugLagrangian_eq_sq f_i grad_f_i hα.ne']
  have hsq := norm_add_sq_le_norm_ballRayMax_add_sq hr hd hs_i
  have hcoef : 0 ≤ (2 * α)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left hsq hcoef]

/-- Dual variable update `μ_i + α⁻¹ • (sHat_i - s)` for the perturbation consensus constraint. -/
noncomputable def perturbDualUpdate (α : ℝ) (μ_i sHat_i s : E) : E :=
  μ_i + α⁻¹ • (sHat_i - s)

theorem perturbDualUpdate_def (α : ℝ) (μ_i sHat_i s : E) :
    perturbDualUpdate α μ_i sHat_i s = μ_i + α⁻¹ • (sHat_i - s) := by rfl

@[simp, grind =]
theorem perturbDualUpdate_one (μ_i sHat_i s : E) :
    perturbDualUpdate 1 μ_i sHat_i s = μ_i + (sHat_i - s) := by
  simp [perturbDualUpdate_def]

/-- Global perturbation subproblem objective
`(1 / m) * ∑ i, (⟪s, μ_i⟫ + (1 / (2α)) * ‖s - sHat_i‖ ^ 2)`. -/
noncomputable def globalPerturbObj {m : ℕ} (α : ℝ) (μ sHat : Fin m → E) (s : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (⟪s, μ i⟫ + (2 * α)⁻¹ * ‖s - sHat i‖ ^ 2)

theorem globalPerturbObj_def {m : ℕ} (α : ℝ) (μ sHat : Fin m → E) (s : E) :
    globalPerturbObj α μ sHat s =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (⟪s, μ i⟫ + (2 * α)⁻¹ * ‖s - sHat i‖ ^ 2) := by rfl

/-- Aggregated global perturbation direction `𝓈 = (1 / m) • ∑ i, (α • μ_i - sHat_i)`. -/
noncomputable def globalPerturbDirection {m : ℕ} (α : ℝ) (μ sHat : Fin m → E) : E :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, (α • μ i - sHat i)

theorem globalPerturbDirection_def {m : ℕ} (α : ℝ) (μ sHat : Fin m → E) :
    globalPerturbDirection α μ sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, (α • μ i - sHat i) := by rfl

/-- Completing-the-square identity reducing `globalPerturbObj` to a single squared norm
`(2 * α)⁻¹ * ‖s + globalPerturbDirection α μ sHat‖ ^ 2` plus an `s`-independent constant. -/
theorem globalPerturbObj_eq_sq {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : α ≠ 0)
    (μ sHat : Fin m → E) (s : E) :
    globalPerturbObj α μ sHat s =
      (2 * α)⁻¹ * ‖s + globalPerturbDirection α μ sHat‖ ^ 2 +
        (2 * α)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖sHat i‖ ^ 2 -
          ‖globalPerturbDirection α μ sHat‖ ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set d := globalPerturbDirection α μ sHat
  have hsum_norm : ∑ i : Fin m, ‖s - sHat i‖ ^ 2 =
      (m : ℝ) * ‖s‖ ^ 2 - 2 * ∑ i : Fin m, ⟪s, sHat i⟫ + ∑ i : Fin m, ‖sHat i‖ ^ 2 := by
    have hpt : ∀ i : Fin m, ‖s - sHat i‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪s, sHat i⟫ + ‖sHat i‖ ^ 2 :=
      fun i ↦ norm_sub_sq_real s (sHat i)
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hd_inner : ⟪s, d⟫ =
      (m : ℝ)⁻¹ * (α * ∑ i : Fin m, ⟪s, μ i⟫ - ∑ i : Fin m, ⟪s, sHat i⟫) := by
    simp only [d, globalPerturbDirection_def, inner_smul_right, inner_sum, inner_sub_right,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hd_sq : ‖s + d‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, d⟫ + ‖d‖ ^ 2 :=
    norm_add_sq_real s d
  rw [globalPerturbObj_def, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_norm, hd_sq, hd_inner]
  field_simp [hα, hm_ne]
  ring

/-- **Closed-form global perturbation maximizer**: for `0 < m`, `0 < α`, `0 ≤ r`, and nonzero
aggregated direction `globalPerturbDirection α μ sHat ≠ 0`,
`ballRayMax r (globalPerturbDirection α μ sHat)` maximizes `globalPerturbObj α μ sHat` over
`closedBall 0 r`. -/
theorem globalPerturbObj_le_at_ballRayMax {m : ℕ} (hm : 0 < m) {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (μ sHat : Fin m → E) (hd : globalPerturbDirection α μ sHat ≠ 0)
    {s : E} (hs : s ∈ closedBall (0 : E) r) :
    globalPerturbObj α μ sHat s ≤
      globalPerturbObj α μ sHat (ballRayMax r (globalPerturbDirection α μ sHat)) := by
  rw [globalPerturbObj_eq_sq hm hα.ne', globalPerturbObj_eq_sq hm hα.ne']
  have hsq := norm_add_sq_le_norm_ballRayMax_add_sq hr hd hs
  have hcoef : 0 ≤ (2 * α)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left hsq hcoef]

/-- Global parameter augmented Lagrangian
`(1 / m) * ∑ i, (ℱ_i(w_i) + ⟪λ_i, w - w_i⟫ + (1 / (2β)) * ‖w - w_i‖ ^ 2)`. -/
noncomputable def globalParamAugLagrangian {m : ℕ} (ℱ : Fin m → E → ℝ) (β : ℝ)
    (w : E) (wLocal lamLocal : Fin m → E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    (ℱ i (wLocal i) + ⟪lamLocal i, w - wLocal i⟫ + (2 * β)⁻¹ * ‖w - wLocal i‖ ^ 2)

theorem globalParamAugLagrangian_def {m : ℕ} (ℱ : Fin m → E → ℝ) (β : ℝ)
    (w : E) (wLocal lamLocal : Fin m → E) :
    globalParamAugLagrangian ℱ β w wLocal lamLocal =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        (ℱ i (wLocal i) + ⟪lamLocal i, w - wLocal i⟫ + (2 * β)⁻¹ * ‖w - wLocal i‖ ^ 2) := by rfl

/-- Local dynamically regularized subproblem objective
`ℱ_i(w_i) - ⟪λ_i, w_i⟫ + (1 / (2β)) * ‖wGlobal - w_i‖ ^ 2`. -/
noncomputable def localRegObjective (ℱ_i : E → ℝ) (β : ℝ) (wGlobal lam_i w_i : E) : ℝ :=
  ℱ_i w_i - ⟪lam_i, w_i⟫ + (2 * β)⁻¹ * ‖wGlobal - w_i‖ ^ 2

theorem localRegObjective_def (ℱ_i : E → ℝ) (β : ℝ) (wGlobal lam_i w_i : E) :
    localRegObjective ℱ_i β wGlobal lam_i w_i =
      ℱ_i w_i - ⟪lam_i, w_i⟫ + (2 * β)⁻¹ * ‖wGlobal - w_i‖ ^ 2 := by rfl

/-- Exact global minimizer `(1 / m) • ∑ i, w_i - β • ((1 / m) • ∑ i, λ_i)` of
`w ↦ globalParamAugLagrangian ℱ β w wLocal lamLocal` when `0 < m` and `0 < β`. -/
theorem globalParamAugLagrangian_ge_at_serverUpdate {m : ℕ} (hm : 0 < m)
    (ℱ : Fin m → E → ℝ) {β : ℝ} (hβ : 0 < β) (wLocal lamLocal : Fin m → E) (w : E) :
    let wOpt := (m : ℝ)⁻¹ • ∑ i : Fin m, wLocal i - β • ((m : ℝ)⁻¹ • ∑ i : Fin m, lamLocal i)
    globalParamAugLagrangian ℱ β wOpt wLocal lamLocal + (2 * β)⁻¹ * ‖w - wOpt‖ ^ 2 =
      globalParamAugLagrangian ℱ β w wLocal lamLocal := by
  intro wOpt
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set u := w - wOpt
  have hw_eq : w = wOpt + u := (add_sub_cancel wOpt w).symm
  have hdiff : ∀ i : Fin m,
      (⟪lamLocal i, (wOpt + u) - wLocal i⟫ + (2 * β)⁻¹ * ‖(wOpt + u) - wLocal i‖ ^ 2) -
        (⟪lamLocal i, wOpt - wLocal i⟫ + (2 * β)⁻¹ * ‖wOpt - wLocal i‖ ^ 2) =
      ⟪lamLocal i + β⁻¹ • (wOpt - wLocal i), u⟫ + (2 * β)⁻¹ * ‖u‖ ^ 2 := by
    intro i
    have hnorm : ‖(wOpt + u) - wLocal i‖ ^ 2 - ‖wOpt - wLocal i‖ ^ 2 =
        2 * ⟪wOpt - wLocal i, u⟫ + ‖u‖ ^ 2 := by
      have hrew : (wOpt + u) - wLocal i = (wOpt - wLocal i) + u := by abel
      rw [hrew, norm_add_sq_real]
      ring
    have hlin : ⟪lamLocal i, (wOpt + u) - wLocal i⟫ - ⟪lamLocal i, wOpt - wLocal i⟫ =
        ⟪lamLocal i, u⟫ := by
      rw [← inner_sub_right]
      congr 1
      abel
    have hcomb : ⟪lamLocal i + β⁻¹ • (wOpt - wLocal i), u⟫ =
        ⟪lamLocal i, u⟫ + β⁻¹ * ⟪wOpt - wLocal i, u⟫ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    calc (⟪lamLocal i, (wOpt + u) - wLocal i⟫ + (2 * β)⁻¹ * ‖(wOpt + u) - wLocal i‖ ^ 2) -
          (⟪lamLocal i, wOpt - wLocal i⟫ + (2 * β)⁻¹ * ‖wOpt - wLocal i‖ ^ 2)
        = (⟪lamLocal i, (wOpt + u) - wLocal i⟫ - ⟪lamLocal i, wOpt - wLocal i⟫) +
            (2 * β)⁻¹ * (‖(wOpt + u) - wLocal i‖ ^ 2 - ‖wOpt - wLocal i‖ ^ 2) := by ring
      _ = ⟪lamLocal i, u⟫ + (2 * β)⁻¹ * (2 * ⟪wOpt - wLocal i, u⟫ + ‖u‖ ^ 2) := by
            rw [hlin, hnorm]
      _ = ⟪lamLocal i + β⁻¹ • (wOpt - wLocal i), u⟫ + (2 * β)⁻¹ * ‖u‖ ^ 2 := by
            rw [hcomb]; field_simp [hβ.ne']; ring
  have hsum_zero : ∑ i : Fin m, (lamLocal i + β⁻¹ • (wOpt - wLocal i)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m wOpt]
    have hwOpt_mul : (m : ℝ) • wOpt = ∑ i : Fin m, wLocal i - β • ∑ i : Fin m, lamLocal i := by
      simp only [wOpt, smul_sub, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
      congr 2
      field_simp [hm_ne]
    have hsub : (m : ℝ) • wOpt - ∑ i : Fin m, wLocal i = -(β • ∑ i : Fin m, lamLocal i) := by
      rw [hwOpt_mul, sub_sub_cancel_left]
    rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, add_neg_cancel]
  rw [hw_eq, globalParamAugLagrangian_def, globalParamAugLagrangian_def]
  set S_opt := ∑ i : Fin m,
    (ℱ i (wLocal i) + ⟪lamLocal i, wOpt - wLocal i⟫ + (2 * β)⁻¹ * ‖wOpt - wLocal i‖ ^ 2)
  set S_u := ∑ i : Fin m,
    (ℱ i (wLocal i) + ⟪lamLocal i, wOpt + u - wLocal i⟫ + (2 * β)⁻¹ * ‖wOpt + u - wLocal i‖ ^ 2)
  have htel : S_u - S_opt = (m : ℝ) * ((2 * β)⁻¹ * ‖u‖ ^ 2) := by
    dsimp only [S_u, S_opt]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ i : Fin m,
        (ℱ i (wLocal i) + ⟪lamLocal i, wOpt + u - wLocal i⟫ +
            (2 * β)⁻¹ * ‖wOpt + u - wLocal i‖ ^ 2) -
          (ℱ i (wLocal i) + ⟪lamLocal i, wOpt - wLocal i⟫ +
            (2 * β)⁻¹ * ‖wOpt - wLocal i‖ ^ 2) =
        ⟪lamLocal i + β⁻¹ • (wOpt - wLocal i), u⟫ + (2 * β)⁻¹ * ‖u‖ ^ 2 := by
      intro i
      linarith [hdiff i]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← sum_inner, hsum_zero, inner_zero_left, zero_add,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc (m : ℝ)⁻¹ * S_opt + (2 * β)⁻¹ * ‖u‖ ^ 2
      = (m : ℝ)⁻¹ * (S_opt + (m : ℝ) * ((2 * β)⁻¹ * ‖u‖ ^ 2)) := by
        field_simp [hm_ne]
    _ = (m : ℝ)⁻¹ * S_u := by
        rw [← htel, add_sub_cancel]

end AugmentedLagrangians

/-! ### 5. `FedSMOO` Local/Server Update Operators and Dual-Average Invariant -/

section FedSMOOUpdates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One local inner-loop step of `FedSMOO` (`α = 1`, step size `η`, penalty `β`, radius `r`):
given `(w_ik, μ_i)`, global reference `(wGlobal, sGlobal)`, local dual `lam_i`, base gradient
`g_ik`, and perturbed gradient oracle `gHatOfPerturb`, returns `(w_{i,k+1}, μ_i', sHat_{i,k})`. -/
noncomputable def fedSMOOLocalStep (r η β : ℝ) (wGlobal sGlobal lam_i : E)
    (w_ik μ_i g_ik : E) (gHatOfPerturb : E → E) : E × E × E :=
  let sHat := ballRayMax r ((g_ik - μ_i) - sGlobal)
  let μNext := μ_i + (sHat - sGlobal)
  let gHat := gHatOfPerturb sHat
  let wNext := w_ik - η • (gHat - lam_i + β⁻¹ • (w_ik - wGlobal))
  (wNext, μNext, sHat)

theorem fedSMOOLocalStep_def (r η β : ℝ) (wGlobal sGlobal lam_i : E)
    (w_ik μ_i g_ik : E) (gHatOfPerturb : E → E) :
    fedSMOOLocalStep r η β wGlobal sGlobal lam_i w_ik μ_i g_ik gHatOfPerturb =
      let sHat := ballRayMax r ((g_ik - μ_i) - sGlobal)
      let μNext := μ_i + (sHat - sGlobal)
      let gHat := gHatOfPerturb sHat
      (w_ik - η • (gHat - lam_i + β⁻¹ • (w_ik - wGlobal)), μNext, sHat) := by rfl

/-- Local parameter dual update `λ_i' = λ_i - β⁻¹ • (w_i - wGlobal)` for an active client. -/
noncomputable def fedSMOOLocalDualUpdate (β : ℝ) (lam_i w_i wGlobal : E) : E :=
  lam_i - β⁻¹ • (w_i - wGlobal)

theorem fedSMOOLocalDualUpdate_def (β : ℝ) (lam_i w_i wGlobal : E) :
    fedSMOOLocalDualUpdate β lam_i w_i wGlobal = lam_i - β⁻¹ • (w_i - wGlobal) := by rfl

@[simp, grind =]
theorem fedSMOOLocalDualUpdate_apply (β : ℝ) (lam_i w_i wGlobal : E) :
    fedSMOOLocalDualUpdate β lam_i w_i wGlobal = lam_i - β⁻¹ • (w_i - wGlobal) := by rfl

/-- Server global dual update `λ^{t+1} = λ^t - (β * m)⁻¹ • ∑ i ∈ S, (w_i^t - w^t)`. -/
noncomputable def fedSMOOServerDualUpdate {m : ℕ} (β : ℝ) (S : Finset (Fin m))
    (lamGlobal wGlobal : E) (wClient : Fin m → E) : E :=
  lamGlobal - (β * (m : ℝ))⁻¹ • ∑ i ∈ S, (wClient i - wGlobal)

theorem fedSMOOServerDualUpdate_def {m : ℕ} (β : ℝ) (S : Finset (Fin m))
    (lamGlobal wGlobal : E) (wClient : Fin m → E) :
    fedSMOOServerDualUpdate β S lamGlobal wGlobal wClient =
      lamGlobal - (β * (m : ℝ))⁻¹ • ∑ i ∈ S, (wClient i - wGlobal) := by rfl

/-- Averaged active-client parameter `w̄^{t+1} = (1 / |S|) • ∑ i ∈ S, w_i^t`. -/
noncomputable def fedSMOOServerAvg {m : ℕ} (S : Finset (Fin m)) (wClient : Fin m → E) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, wClient i

theorem fedSMOOServerAvg_def {m : ℕ} (S : Finset (Fin m)) (wClient : Fin m → E) :
    fedSMOOServerAvg S wClient = (S.card : ℝ)⁻¹ • ∑ i ∈ S, wClient i := by rfl

@[simp, grind =]
theorem fedSMOOServerAvg_apply {m : ℕ} (S : Finset (Fin m)) (wClient : Fin m → E) :
    fedSMOOServerAvg S wClient = (S.card : ℝ)⁻¹ • ∑ i ∈ S, wClient i := by rfl

/-- Server global parameter update `w^{t+1} = w̄^{t+1} - β • λ^{t+1}`. -/
noncomputable def fedSMOOServerParamUpdate {m : ℕ} (β : ℝ) (S : Finset (Fin m))
    (wClient : Fin m → E) (lamNext : E) : E :=
  fedSMOOServerAvg S wClient - β • lamNext

theorem fedSMOOServerParamUpdate_def {m : ℕ} (β : ℝ) (S : Finset (Fin m))
    (wClient : Fin m → E) (lamNext : E) :
    fedSMOOServerParamUpdate β S wClient lamNext = fedSMOOServerAvg S wClient - β • lamNext := by
  rfl

@[simp, grind =]
theorem fedSMOOServerParamUpdate_add_smul {m : ℕ} (β : ℝ) (S : Finset (Fin m))
    (wClient : Fin m → E) (lamNext : E) :
    fedSMOOServerParamUpdate β S wClient lamNext + β • lamNext = fedSMOOServerAvg S wClient :=
  sub_add_cancel _ _

/-- **Deterministic global-local dual average invariant**: if `λ^t = (1 / m) • ∑ i, λ_i^t` and
active clients `i ∈ S` update `λ_i^{t+1} = λ_i^t - β⁻¹ • (w_i^t - w^t)` while inactive clients
`i ∉ S` keep `λ_i^{t+1} = λ_i^t`, then `λ^{t+1} = (1 / m) • ∑ i, λ_i^{t+1}` holds identically for
every active subset `S` and every client iterate vector `wClient`. -/
theorem fedSMOOServerDualUpdate_eq_avg {m : ℕ} (β : ℝ) (S : Finset (Fin m))
    (lamGlobal wGlobal : E) (lamLocal wClient : Fin m → E)
    (hinv : lamGlobal = (m : ℝ)⁻¹ • ∑ i : Fin m, lamLocal i) :
    let lamLocalNext : Fin m → E := fun i ↦
      if i ∈ S then fedSMOOLocalDualUpdate β (lamLocal i) (wClient i) wGlobal else lamLocal i
    fedSMOOServerDualUpdate β S lamGlobal wGlobal wClient =
      (m : ℝ)⁻¹ • ∑ i : Fin m, lamLocalNext i := by
  intro lamLocalNext
  have hdiff : ∑ i : Fin m, (lamLocalNext i - lamLocal i) =
      -(β⁻¹ • ∑ i ∈ S, (wClient i - wGlobal)) := by
    have hpt : ∀ i : Fin m, lamLocalNext i - lamLocal i =
        if i ∈ S then -(β⁻¹ • (wClient i - wGlobal)) else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp [lamLocalNext, hi, fedSMOOLocalDualUpdate_apply]
      · simp [lamLocalNext, hi]
    simp_rw [hpt]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have hsum_next : ∑ i : Fin m, lamLocalNext i =
      ∑ i : Fin m, lamLocal i - β⁻¹ • ∑ i ∈ S, (wClient i - wGlobal) := by
    calc ∑ i : Fin m, lamLocalNext i
        = ∑ i : Fin m, lamLocal i + ∑ i : Fin m, (lamLocalNext i - lamLocal i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (add_sub_cancel (lamLocal i) (lamLocalNext i)).symm
      _ = ∑ i : Fin m, lamLocal i - β⁻¹ • ∑ i ∈ S, (wClient i - wGlobal) := by
          rw [hdiff, sub_eq_add_neg]
  rw [fedSMOOServerDualUpdate_def, hinv, hsum_next, smul_sub, smul_smul, mul_comm (m : ℝ)⁻¹ β⁻¹,
    ← mul_inv]

end FedSMOOUpdates

end Papers.arxiv_2305_11584
