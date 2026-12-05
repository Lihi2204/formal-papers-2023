module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jongrae Kim, "Dynamic System Stability Verification Using Numerical Simulator", arXiv:2311.11372
(v1), https://arxiv.org/abs/2311.11372. Original paper copyright (c) 2023 Jongrae Kim, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2311_11372.MultiStepBounds

/-!
# Exponential Stability, Square-Root Bounds, and Energy Estimates

Formalization of Section 3 (exponential stability, square-root multi-step bounds, quadratic
Lyapunov energy and energy-integral bounds, and energy-difference bounds) of Jongrae Kim,
*"Dynamic System Stability Verification Using Numerical Simulator"* (`arXiv:2311.11372v1`).

## Main declarations

- **Exponential stability and standing assumption (`Definition 2`, `Assumption 3`)**:
  - `Papers.arxiv_2311_11372.IsIntegralEquilibrium`
  - `Papers.arxiv_2311_11372.IsExpStableFlowOn`, `Papers.arxiv_2311_11372.IsExpStableAtZero`
  - `Papers.arxiv_2311_11372.IsExpStableSimulatorOn`,
    `Papers.arxiv_2311_11372.IsExpStableSimulatorUpTo`
  - `Papers.arxiv_2311_11372.AssumesExpStableSystem`
- **Exponential and square-root propagation bounds (`Theorem 4`, `Theorem 5`, `Example 4`,
  `Remark 2`)**:
  - `Papers.arxiv_2311_11372.norm_flow_sub_le_exp`
  - `Papers.arxiv_2311_11372.norm_simIterate_sub_le_exp`,
    `Papers.arxiv_2311_11372.norm_simTransition_sub_le_exp`,
    `Papers.arxiv_2311_11372.norm_simIterate_sub_le_exp_of_approx`
  - `Papers.arxiv_2311_11372.sqrt_mul_bound_of_le`
  - `Papers.arxiv_2311_11372.norm_simIterate_rk4Step_sub_le_sqrt_along`,
    `Papers.arxiv_2311_11372.norm_simIterate_rk4Step_sub_le_sqrt`,
    `Papers.arxiv_2311_11372.norm_simTransition_rk4Step_sub_le_sqrt`,
    `Papers.arxiv_2311_11372.norm_simIterate_rk4Step_sub_le_sqrt_of_approx_along`,
    `Papers.arxiv_2311_11372.norm_simIterate_rk4Step_sub_le_sqrt_of_approx`
  - `Papers.arxiv_2311_11372.sgnCubicField_isAffinelyBoundedOn_closedBall`,
    `Papers.arxiv_2311_11372.expBound_sgnCubic_500_lt`,
    `Papers.arxiv_2311_11372.expAmpB_sgnCubic_500_lt`,
    `Papers.arxiv_2311_11372.exp_decay_factor_anti`
- **Quadratic energy, energy integral, and energy-slope bounds (`Definition 3`, `Theorem 6`,
  `Example 5`, `Theorem 7`, `Example 6`)**:
  - `Papers.arxiv_2311_11372.quadraticEnergy`, `Papers.arxiv_2311_11372.maxEigenvalue`,
    `Papers.arxiv_2311_11372.energyIntegral`, `Papers.arxiv_2311_11372.simTrajectory`
  - `Papers.arxiv_2311_11372.quadraticEnergy_le_half_maxEigenvalue_mul_norm_sq`
  - `Papers.arxiv_2311_11372.energyIntegral_le_exp_bound`,
    `Papers.arxiv_2311_11372.energyIntegral_le_mul_horizon`,
    `Papers.arxiv_2311_11372.energyIntegral_simTrajectory_le_mul_horizon`
  - `Papers.arxiv_2311_11372.abs_quadraticEnergy_sub_le`,
    `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_le_scaled_along`,
    `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_le_scaled`,
    `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_le_along`,
    `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_le`
  - `Papers.arxiv_2311_11372.multiStepAmpA_sgnCubic_300_bounds`,
    `Papers.arxiv_2311_11372.multiStepAmpB_sgnCubic_300_bounds`,
    `Papers.arxiv_2311_11372.expScaledAmpA_sgnCubic_300_bounds`,
    `Papers.arxiv_2311_11372.expScaledAmpB_sgnCubic_300_bounds`

## Source correspondence

Anchored to `conv_Lyp_archiev.tex` (`arXiv:2311.11372v1`):
- Definition 2 (lines 471–487): `IsIntegralEquilibrium`, `IsExpStableFlowOn`,
  `IsExpStableAtZero`
- Assumption 3 (lines 494–498): `AssumesExpStableSystem`
- Theorem 4 (`\label{eq:exponential_bound}`, Eq. `(26)`, lines 502–527): `norm_flow_sub_le_exp`,
  `norm_simIterate_sub_le_exp`, `norm_simIterate_sub_le_exp_of_approx`
- Theorem 5 (`\label{theorem:square_root_bound}`, `\label{eq:multiplied_bound}`, Eq. `(29)`,
  lines 530–539): `norm_simIterate_rk4Step_sub_le_sqrt_along`,
  `norm_simIterate_rk4Step_sub_le_sqrt`, `norm_simIterate_rk4Step_sub_le_sqrt_of_approx_along`,
  `norm_simIterate_rk4Step_sub_le_sqrt_of_approx`
- Example 4 (`\label{example:exponential_const}`, lines 542–550):
  `expBound_sgnCubic_500_lt`, `expAmpB_sgnCubic_500_lt`
- Remark 2 (lines 565–567): `exp_decay_factor_anti`
- Definition 3 (lines 570–582): `quadraticEnergy`, `energyIntegral`, `simTrajectory`
- Theorem 6 (Eqs. `(32)`–`(33)`, lines 586–599):
  `quadraticEnergy_le_half_maxEigenvalue_mul_norm_sq`, `energyIntegral_le_exp_bound`,
  `energyIntegral_le_mul_horizon`
- Example 5 (`\label{example:energy_bound}`, lines 603–614):
  `quadraticEnergy_one_eq_half_norm_sq`
- Theorem 7 (`\label{eq:energy_slope_bound}`, Eq. `(34)`, lines 618–648):
  `abs_quadraticEnergy_sub_le`, `abs_quadraticEnergy_simIterate_sub_le_scaled_along`,
  `abs_quadraticEnergy_simIterate_sub_le_scaled`, `abs_quadraticEnergy_simIterate_sub_le_along`,
  `abs_quadraticEnergy_simIterate_sub_le`
- Example 6 (`\label{example:energy_diff_bound}`, lines 651–661):
  `multiStepAmpA_sgnCubic_300_bounds`, `multiStepAmpB_sgnCubic_300_bounds`,
  `expScaledAmpA_sgnCubic_300_bounds`, `expScaledAmpB_sgnCubic_300_bounds`

## Formalization Notes

In `arXiv:2311.11372v1`:
1. Theorems 4–6 apply the continuous-time exponential stability bound (Definition 2) directly to
   the discrete numerical simulator `φ_N` without accounting for the discretization error `ε` of
   Assumption 2. We prove both the simulator-level theorems (under `IsExpStableSimulatorOn`) and
   the discretization-aware bounds (under `IsExpStableFlowOn` + `IsSimulatorApproximation`).
2. Theorem 6 (Eq. `(33)`, lines 594–597) leaves the integration variable `τ` free on the
   right-hand side of the energy-integral bound
   `V[t, x(t)] ≤ T (k_E / 2) k^2 e^{-2λ(τ - t)} ‖x(t)‖^2`. We prove the sharp integrated bound
   `(k_E k^2 / (4λ)) (1 - e^{-2λT}) ‖x‖^2` and its upper bound `T (k_E / 2) k^2 ‖x‖^2`.
3. Theorem 7 (`\label{eq:energy_slope_bound}`, Eq. `(34)`, lines 620–626) bounds `|E(u) - E(v)|`
   by `k_E ‖u - v‖` rather than `k_E (k r_0 e^{-λT}) ‖u - v‖` (omitting the state-norm factor
   `k r_0 e^{-λT}` from the gradient `P z` of `E(z) = (1 / 2) z^T P z`). We prove the general
   bound with factor `k r_0 e^{-λT}`, and deduce the unscaled bound when `k r_0 e^{-λT} ≤ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2311_11372

/-! ### Definition 2 & Assumption 3: Exponential Stability -/

section ExpStabilityDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Integral-equation equilibrium condition `x_eq = x_eq + ∫_t^{t+Δt} f(x_eq) dτ` for all
`t ≥ 0` (`Definition 2`). -/
def IsIntegralEquilibrium [NormedSpace ℝ E] (f : E → E) (x_eq : E) : Prop :=
  ∀ t Δt : ℝ, 0 ≤ t → x_eq = x_eq + ∫ _ in t..(t + Δt), f x_eq

/-- Definitional unfolding of `IsIntegralEquilibrium`. -/
lemma isIntegralEquilibrium_def [NormedSpace ℝ E] (f : E → E) (x_eq : E) :
    IsIntegralEquilibrium f x_eq =
      ∀ t Δt : ℝ, 0 ≤ t → x_eq = x_eq + ∫ _ in t..(t + Δt), f x_eq := rfl

/-- Characterization of `IsIntegralEquilibrium`. -/
@[simp, grind =] lemma isIntegralEquilibrium_iff [NormedSpace ℝ E] {f : E → E} {x_eq : E} :
    IsIntegralEquilibrium f x_eq ↔
      ∀ t Δt : ℝ, 0 ≤ t → x_eq = x_eq + ∫ _ in t..(t + Δt), f x_eq := Iff.rfl

/-- Any zero `f x_eq = 0` of the vector field is an integral equilibrium. -/
theorem isIntegralEquilibrium_of_apply_eq_zero [NormedSpace ℝ E] {f : E → E} {x_eq : E}
    (hf : f x_eq = 0) :
    IsIntegralEquilibrium f x_eq := by
  intro t Δt _
  simp [hf]

/-- Conversely, any integral equilibrium satisfies `f x_eq = 0`. -/
theorem apply_eq_zero_of_isIntegralEquilibrium [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {x_eq : E} (heq : IsIntegralEquilibrium f x_eq) :
    f x_eq = 0 := by
  have h1 := heq 0 1 le_rfl
  rw [zero_add, intervalIntegral.integral_const, sub_zero, one_smul] at h1
  simpa using h1.symm

/-- Exponential asymptotic stability of a continuous-time flow `φ` on
`𝔻₀ = Metric.closedBall 0 r₀` with constants `r₀ > 0`, `k ≥ 1`, `λ > 0` (`Definition 2`). -/
def IsExpStableFlowOn (φ : ℝ → ℝ → E → E) (r₀ k lam : ℝ) : Prop :=
  0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
    ∀ x₀ ∈ Metric.closedBall (0 : E) r₀, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      ‖φ t t₀ x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * (t - t₀))

/-- Definitional unfolding of `IsExpStableFlowOn`. -/
lemma isExpStableFlowOn_def (φ : ℝ → ℝ → E → E) (r₀ k lam : ℝ) :
    IsExpStableFlowOn φ r₀ k lam =
      (0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
        ∀ x₀ ∈ Metric.closedBall (0 : E) r₀, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
          ‖φ t t₀ x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * (t - t₀))) := rfl

/-- Characterization of `IsExpStableFlowOn`. -/
@[simp, grind =] lemma isExpStableFlowOn_iff {φ : ℝ → ℝ → E → E} {r₀ k lam : ℝ} :
    IsExpStableFlowOn φ r₀ k lam ↔
      (0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
        ∀ x₀ ∈ Metric.closedBall (0 : E) r₀, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
          ‖φ t t₀ x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * (t - t₀))) := Iff.rfl

/-- Existential exponential stability at the origin (`Definition 2`). -/
def IsExpStableAtZero (φ : ℝ → ℝ → E → E) : Prop :=
  ∃ r₀ k lam : ℝ, IsExpStableFlowOn φ r₀ k lam

/-- Definitional unfolding of `IsExpStableAtZero`. -/
lemma isExpStableAtZero_def (φ : ℝ → ℝ → E → E) :
    IsExpStableAtZero φ = ∃ r₀ k lam : ℝ, IsExpStableFlowOn φ r₀ k lam := rfl

/-- Characterization of `IsExpStableAtZero`. -/
@[simp, grind =] lemma isExpStableAtZero_iff {φ : ℝ → ℝ → E → E} :
    IsExpStableAtZero φ ↔ ∃ r₀ k lam : ℝ, IsExpStableFlowOn φ r₀ k lam := Iff.rfl

/-- `N`-step exponential decay of a numerical simulator `Φ` on `Metric.closedBall 0 r₀`. -/
def IsExpStableSimulatorOn (Φ : ℝ → E → E) (Δt r₀ k lam : ℝ) (N : ℕ) : Prop :=
  0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
    ∀ x₀ ∈ Metric.closedBall (0 : E) r₀,
      ‖simIterate Φ N Δt x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * ((N : ℝ) * Δt))

/-- Definitional unfolding of `IsExpStableSimulatorOn`. -/
lemma isExpStableSimulatorOn_def (Φ : ℝ → E → E) (Δt r₀ k lam : ℝ) (N : ℕ) :
    IsExpStableSimulatorOn Φ Δt r₀ k lam N =
      (0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
        ∀ x₀ ∈ Metric.closedBall (0 : E) r₀,
          ‖simIterate Φ N Δt x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * ((N : ℝ) * Δt))) := rfl

/-- Characterization of `IsExpStableSimulatorOn`. -/
@[simp, grind =] lemma isExpStableSimulatorOn_iff {Φ : ℝ → E → E} {Δt r₀ k lam : ℝ} {N : ℕ} :
    IsExpStableSimulatorOn Φ Δt r₀ k lam N ↔
      (0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
        ∀ x₀ ∈ Metric.closedBall (0 : E) r₀,
          ‖simIterate Φ N Δt x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * ((N : ℝ) * Δt))) := Iff.rfl

/-- Step-by-step exponential decay of a numerical simulator `Φ` for all steps `m ≤ N` on
`Metric.closedBall 0 r₀`. -/
def IsExpStableSimulatorUpTo (Φ : ℝ → E → E) (Δt r₀ k lam : ℝ) (N : ℕ) : Prop :=
  0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
    ∀ m ≤ N, ∀ x₀ ∈ Metric.closedBall (0 : E) r₀,
      ‖simIterate Φ m Δt x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * ((m : ℝ) * Δt))

/-- Definitional unfolding of `IsExpStableSimulatorUpTo`. -/
lemma isExpStableSimulatorUpTo_def (Φ : ℝ → E → E) (Δt r₀ k lam : ℝ) (N : ℕ) :
    IsExpStableSimulatorUpTo Φ Δt r₀ k lam N =
      (0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
        ∀ m ≤ N, ∀ x₀ ∈ Metric.closedBall (0 : E) r₀,
          ‖simIterate Φ m Δt x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * ((m : ℝ) * Δt))) := rfl

/-- Characterization of `IsExpStableSimulatorUpTo`. -/
@[simp, grind =] lemma isExpStableSimulatorUpTo_iff {Φ : ℝ → E → E} {Δt r₀ k lam : ℝ} {N : ℕ} :
    IsExpStableSimulatorUpTo Φ Δt r₀ k lam N ↔
      (0 < r₀ ∧ 1 ≤ k ∧ 0 < lam ∧
        ∀ m ≤ N, ∀ x₀ ∈ Metric.closedBall (0 : E) r₀,
          ‖simIterate Φ m Δt x₀‖ ≤ k * ‖x₀‖ * Real.exp (-lam * ((m : ℝ) * Δt))) := Iff.rfl

/-- `IsExpStableSimulatorUpTo` implies `IsExpStableSimulatorOn` at step `N`. -/
theorem IsExpStableSimulatorUpTo.toOn {Φ : ℝ → E → E} {Δt r₀ k lam : ℝ} {N : ℕ}
    (h : IsExpStableSimulatorUpTo Φ Δt r₀ k lam N) :
    IsExpStableSimulatorOn Φ Δt r₀ k lam N :=
  ⟨h.1, h.2.1, h.2.2.1, fun x₀ hx₀ ↦ h.2.2.2 N le_rfl x₀ hx₀⟩

/-- Standing system assumptions of Section 3 (`Assumption 3`): `0` is an integral equilibrium,
`f` satisfies the affine discontinuity bound on `Metric.closedBall 0 r₀`, `φ` is the unique
integral solution on `Metric.closedBall 0 r₀`, and `φ` is exponentially stable on
`Metric.closedBall 0 r₀`. -/
def AssumesExpStableSystem [NormedSpace ℝ E] (f : E → E) (φ : ℝ → ℝ → E → E)
    (L M r₀ k lam : ℝ) : Prop :=
  IsIntegralEquilibrium f 0 ∧
    IsAffinelyBoundedOn f (Metric.closedBall (0 : E) r₀) L M ∧
    HasUniqueIntegralSolutionOn f (Metric.closedBall (0 : E) r₀) φ ∧
    IsExpStableFlowOn φ r₀ k lam

/-- Definitional unfolding of `AssumesExpStableSystem`. -/
lemma assumesExpStableSystem_def [NormedSpace ℝ E] (f : E → E) (φ : ℝ → ℝ → E → E)
    (L M r₀ k lam : ℝ) :
    AssumesExpStableSystem f φ L M r₀ k lam =
      (IsIntegralEquilibrium f 0 ∧
        IsAffinelyBoundedOn f (Metric.closedBall (0 : E) r₀) L M ∧
        HasUniqueIntegralSolutionOn f (Metric.closedBall (0 : E) r₀) φ ∧
        IsExpStableFlowOn φ r₀ k lam) := rfl

/-- Characterization of `AssumesExpStableSystem`. -/
@[simp, grind =] lemma assumesExpStableSystem_iff [NormedSpace ℝ E] {f : E → E}
    {φ : ℝ → ℝ → E → E} {L M r₀ k lam : ℝ} :
    AssumesExpStableSystem f φ L M r₀ k lam ↔
      (IsIntegralEquilibrium f 0 ∧
        IsAffinelyBoundedOn f (Metric.closedBall (0 : E) r₀) L M ∧
        HasUniqueIntegralSolutionOn f (Metric.closedBall (0 : E) r₀) φ ∧
        IsExpStableFlowOn φ r₀ k lam) := Iff.rfl

end ExpStabilityDefs

/-! ### Theorems 4 & 5: Exponential and Square-Root Bounds -/

section ExpAndSqrtBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- **Theorem 4 (Continuous-time flow exponential bound, `eq:exponential_bound`)**:
for an exponentially stable flow `φ` on `Metric.closedBall 0 r₀`, `0 ≤ t`, `0 ≤ T`, and
`x, y ∈ Metric.closedBall 0 r₀`, `‖φ (t + T) t x - φ (t + T) t y‖ ≤ 2 * k * r₀ * exp(-λ * T)`. -/
theorem norm_flow_sub_le_exp {φ : ℝ → ℝ → E → E} {r₀ k lam t T : ℝ} {x y : E}
    (hφ : IsExpStableFlowOn φ r₀ k lam) (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖φ (t + T) t x - φ (t + T) t y‖ ≤ 2 * k * r₀ * Real.exp (-lam * T) := by
  obtain ⟨_, hk, _, hdecay⟩ := hφ
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hx_norm : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖y‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hfx := hdecay x hx t (t + T) ht (by linarith)
  have hfy := hdecay y hy t (t + T) ht (by linarith)
  rw [add_sub_cancel_left] at hfx hfy
  calc
    ‖φ (t + T) t x - φ (t + T) t y‖
        ≤ ‖φ (t + T) t x‖ + ‖φ (t + T) t y‖ := norm_sub_le _ _
    _ ≤ k * ‖x‖ * Real.exp (-lam * T) + k * ‖y‖ * Real.exp (-lam * T) := add_le_add hfx hfy
    _ = k * (‖x‖ + ‖y‖) * Real.exp (-lam * T) := by ring
    _ ≤ k * (r₀ + r₀) * Real.exp (-lam * T) := by gcongr
    _ = 2 * k * r₀ * Real.exp (-lam * T) := by ring

/-- **Theorem 4 (Simulator exponential bound, `eq:exponential_bound`)**:
for an exponentially stable simulator `Φ` on `Metric.closedBall 0 r₀`,
`‖φ_N(N * Δt, x) - φ_N(N * Δt, y)‖ ≤ 2 * k * r₀ * exp(-λ * (N * Δt))`. -/
theorem norm_simIterate_sub_le_exp {Φ : ℝ → E → E} {Δt r₀ k lam : ℝ} {N : ℕ} {x y : E}
    (hΦ : IsExpStableSimulatorOn Φ Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simIterate Φ N Δt x - simIterate Φ N Δt y‖ ≤
      2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by
  obtain ⟨_, hk, _, hdecay⟩ := hΦ
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hx_norm : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖y‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hfx := hdecay x hx
  have hfy := hdecay y hy
  calc
    ‖simIterate Φ N Δt x - simIterate Φ N Δt y‖
        ≤ ‖simIterate Φ N Δt x‖ + ‖simIterate Φ N Δt y‖ := norm_sub_le _ _
    _ ≤ k * ‖x‖ * Real.exp (-lam * ((N : ℝ) * Δt)) +
          k * ‖y‖ * Real.exp (-lam * ((N : ℝ) * Δt)) := add_le_add hfx hfy
    _ = k * (‖x‖ + ‖y‖) * Real.exp (-lam * ((N : ℝ) * Δt)) := by ring
    _ ≤ k * (r₀ + r₀) * Real.exp (-lam * ((N : ℝ) * Δt)) := by gcongr
    _ = 2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by ring

/-- **Theorem 4 (`simTransition` form)**: time-indexed exponential bound over `[t, t + N * Δt]`. -/
theorem norm_simTransition_sub_le_exp {Φ : ℝ → E → E} {Δt r₀ k lam : ℝ} {N : ℕ} (t : ℝ) {x y : E}
    (hΦ : IsExpStableSimulatorOn Φ Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simTransition Φ N (t + (N : ℝ) * Δt) t x - simTransition Φ N (t + (N : ℝ) * Δt) t y‖ ≤
      2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by
  simpa only [simTransition_add_nsmul] using norm_simIterate_sub_le_exp hΦ hx hy

/-- **Theorem 4 (Discretization-aware simulator exponential bound)**: combining continuous-time
exponential stability `IsExpStableFlowOn` (`Assumption 3`) with simulator accuracy
`IsSimulatorApproximation` (`Assumption 2`) yields
`‖φ_N(N * Δt, x) - φ_N(N * Δt, y)‖ ≤ 2 * k * r₀ * exp(-λ * (N * Δt)) + 2 * ε`. -/
theorem norm_simIterate_sub_le_exp_of_approx {Φ : ℝ → E → E} {φ : ℝ → ℝ → E → E}
    {Δt ε r₀ k lam t₀ : ℝ} {N : ℕ} {x y : E}
    (hφ : IsExpStableFlowOn φ r₀ k lam)
    (happrox : IsSimulatorApproximation Φ φ (Metric.closedBall (0 : E) r₀) Δt ε N)
    (ht₀ : 0 ≤ t₀) (hNΔt : 0 ≤ (N : ℝ) * Δt)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simIterate Φ N Δt x - simIterate Φ N Δt y‖ ≤
      2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε := by
  have hx_err := happrox x hx t₀
  have hy_err : ‖φ (t₀ + (N : ℝ) * Δt) t₀ y - simIterate Φ N Δt y‖ ≤ ε := by
    rw [norm_sub_rev]
    exact happrox y hy t₀
  have hflow := norm_flow_sub_le_exp hφ ht₀ hNΔt hx hy
  have hsplit : simIterate Φ N Δt x - simIterate Φ N Δt y =
      (simIterate Φ N Δt x - φ (t₀ + (N : ℝ) * Δt) t₀ x) +
        (φ (t₀ + (N : ℝ) * Δt) t₀ x - φ (t₀ + (N : ℝ) * Δt) t₀ y) +
        (φ (t₀ + (N : ℝ) * Δt) t₀ y - simIterate Φ N Δt y) := by
    abel
  rw [hsplit]
  have htri1 := norm_add_le
    ((simIterate Φ N Δt x - φ (t₀ + (N : ℝ) * Δt) t₀ x) +
      (φ (t₀ + (N : ℝ) * Δt) t₀ x - φ (t₀ + (N : ℝ) * Δt) t₀ y))
    (φ (t₀ + (N : ℝ) * Δt) t₀ y - simIterate Φ N Δt y)
  have htri2 := norm_add_le
    (simIterate Φ N Δt x - φ (t₀ + (N : ℝ) * Δt) t₀ x)
    (φ (t₀ + (N : ℝ) * Δt) t₀ x - φ (t₀ + (N : ℝ) * Δt) t₀ y)
  linarith

/-- Geometric-mean helper: if `0 ≤ d ≤ A` and `0 ≤ d ≤ B`, then `d ≤ √(B * A)`. -/
theorem sqrt_mul_bound_of_le {d A B : ℝ} (hd0 : 0 ≤ d) (hB0 : 0 ≤ B) (hdA : d ≤ A) (hdB : d ≤ B) :
    d ≤ Real.sqrt (B * A) := by
  calc
    d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd0).symm
    _ ≤ Real.sqrt (B * A) := by
      apply Real.sqrt_le_sqrt
      rw [sq]
      exact mul_le_mul hdB hdA hd0 hB0

section NormedSpace

variable [NormedSpace ℝ E]

/-- **Theorem 5 (`\label{theorem:square_root_bound}`, trajectory-wise RK4 square-root bound,
`eq:multiplied_bound`)**: combining the multi-step RK4 bound (`Theorem 3`) and the exponential
bound (`Theorem 4`) yields
`‖φ_N(N * Δt, x) - φ_N(N * Δt, y)‖ ≤ √(2 k r₀ e^{-λ(NΔt)} a ‖x - y‖ + 2 k r₀ e^{-λ(NΔt)} b)`. -/
theorem norm_simIterate_rk4Step_sub_le_sqrt_along {f : E → E} {D : Set E}
    {L M Δt r₀ k lam : ℝ} {N : ℕ} {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hx_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hy_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt y))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ ≤
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) := by
  have hr₀ : 0 < r₀ := hΦ.1
  have hk : 1 ≤ k := hΦ.2.1
  have hB0 : 0 ≤ 2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by positivity
  have hA := norm_simIterate_rk4Step_sub_le_along hL hΔt hf hx_st hy_st
  have hB := norm_simIterate_sub_le_exp hΦ hx hy
  have hsqrt := sqrt_mul_bound_of_le (norm_nonneg _) hB0 hA hB
  have hrew : (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
      (multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
        multiStepAmpB L (rk4Amplification L Δt) M N) =
      2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
          multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
        2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
          multiStepAmpB L (rk4Amplification L Δt) M N := by ring
  rwa [hrew] at hsqrt

/-- **Theorem 5 (`\label{theorem:square_root_bound}`, global RK4 square-root bound)**:
global version of `norm_simIterate_rk4Step_sub_le_sqrt_along`. -/
theorem norm_simIterate_rk4Step_sub_le_sqrt {f : E → E}
    {L M Δt r₀ k lam : ℝ} {N : ℕ} {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ ≤
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) :=
  norm_simIterate_rk4Step_sub_le_sqrt_along hL hΔt hf
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hx hy

/-- **Theorem 5 (`simTransition` form)**: time-indexed RK4 square-root bound over
`[t, t + N * Δt]`. -/
theorem norm_simTransition_rk4Step_sub_le_sqrt {f : E → E}
    {L M Δt r₀ k lam : ℝ} {N : ℕ} (t : ℝ) {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simTransition (rk4Step f) N (t + (N : ℝ) * Δt) t x -
        simTransition (rk4Step f) N (t + (N : ℝ) * Δt) t y‖ ≤
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) := by
  simpa only [simTransition_add_nsmul] using
    norm_simIterate_rk4Step_sub_le_sqrt hL hΔt hf hΦ hx hy

/-- **Theorem 5 (Trajectory-wise discretization-aware RK4 square-root bound)**: combining
`Theorem 3` (`norm_simIterate_rk4Step_sub_le_along`) on a local domain `D` with continuous-time
exponential stability (`Assumption 3`) and accuracy `ε` (`Assumption 2`). -/
theorem norm_simIterate_rk4Step_sub_le_sqrt_of_approx_along {f : E → E} {D : Set E}
    {φ : ℝ → ℝ → E → E}
    {L M Δt ε r₀ k lam t₀ : ℝ} {N : ℕ} {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hε : 0 ≤ ε) (ht₀ : 0 ≤ t₀)
    (hf : IsAffinelyBoundedOn f D L M)
    (hx_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hy_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt y))
    (hφ : IsExpStableFlowOn φ r₀ k lam)
    (happrox : IsSimulatorApproximation (rk4Step f) φ (Metric.closedBall (0 : E) r₀) Δt ε N)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ ≤
      Real.sqrt
        ((2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε) *
            multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε) *
            multiStepAmpB L (rk4Amplification L Δt) M N) := by
  have hr₀ : 0 < r₀ := hφ.1
  have hk : 1 ≤ k := hφ.2.1
  have hNΔt : 0 ≤ (N : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg N) hΔt
  have hB0 : 0 ≤ 2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε := by positivity
  have hA := norm_simIterate_rk4Step_sub_le_along hL hΔt hf hx_st hy_st
  have hB := norm_simIterate_sub_le_exp_of_approx hφ happrox ht₀ hNΔt hx hy
  have hsqrt := sqrt_mul_bound_of_le (norm_nonneg _) hB0 hA hB
  have hrew : (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε) *
      (multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
        multiStepAmpB L (rk4Amplification L Δt) M N) =
      (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε) *
          multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε) *
          multiStepAmpB L (rk4Amplification L Δt) M N := by ring
  rwa [hrew] at hsqrt

/-- **Theorem 5 (Global discretization-aware RK4 square-root bound)**: global version of
`norm_simIterate_rk4Step_sub_le_sqrt_of_approx_along`. -/
theorem norm_simIterate_rk4Step_sub_le_sqrt_of_approx {f : E → E} {φ : ℝ → ℝ → E → E}
    {L M Δt ε r₀ k lam t₀ : ℝ} {N : ℕ} {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hε : 0 ≤ ε) (ht₀ : 0 ≤ t₀)
    (hf : IsAffinelyBounded f L M)
    (hφ : IsExpStableFlowOn φ r₀ k lam)
    (happrox : IsSimulatorApproximation (rk4Step f) φ (Metric.closedBall (0 : E) r₀) Δt ε N)
    (hx : x ∈ Metric.closedBall (0 : E) r₀) (hy : y ∈ Metric.closedBall (0 : E) r₀) :
    ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ ≤
      Real.sqrt
        ((2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε) *
            multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) + 2 * ε) *
            multiStepAmpB L (rk4Amplification L Δt) M N) :=
  norm_simIterate_rk4Step_sub_le_sqrt_of_approx_along hL hΔt hε ht₀ hf
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hφ happrox hx hy

end NormedSpace

end ExpAndSqrtBounds

/-! ### Example 4 & Remark 2: Discontinuous Cubic Exponential Constants and Horizon Trade-off -/

section Example4AndRemark2

private lemma cube_bounds_of_pos_le {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 3 / 2) :
    0 < z ^ 3 ∧ z ^ 3 ≤ 27 / 8 := by
  have hz2 : z ^ 2 ≤ 9 / 4 := by nlinarith
  exact ⟨by positivity, by nlinarith⟩

private lemma cube_bounds_of_neg_ge {z : ℝ} (hz0 : z < 0) (hz : -(3 / 2) ≤ z) :
    -(27 / 8) ≤ z ^ 3 ∧ z ^ 3 < 0 := by
  have hpos := cube_bounds_of_pos_le (neg_pos.mpr hz0) (by linarith)
  have hneg : (-z) ^ 3 = -z ^ 3 := by ring
  rw [hneg] at hpos
  exact ⟨by linarith, by linarith⟩

/-- On the closed domain `𝔻₀ = Metric.closedBall (0 : ℝ) (3 / 2)`, `sgnCubicField` satisfies
`IsAffinelyBoundedOn sgnCubicField (Metric.closedBall (0 : ℝ) (3 / 2)) (3 / 4) 4`. -/
theorem sgnCubicField_isAffinelyBoundedOn_closedBall :
    IsAffinelyBoundedOn sgnCubicField (Metric.closedBall (0 : ℝ) (3 / 2)) (3 / 4) 4 := by
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
  have hx_le : -(3 / 2) ≤ x ∧ x ≤ 3 / 2 := abs_le.mp hx
  have hy_le : -(3 / 2) ≤ y ∧ y ≤ 3 / 2 := abs_le.mp hy
  have h0_val : sgnCubicField 0 = 0 := by simp [sgnCubicField_def]
  have habs_le : ∀ z : ℝ, |z| ≤ 3 / 2 → |sgnCubicField z| ≤ 25 / 8 := by
    intro z hz
    have hsgn : |realSgn z| ≤ 1 := by
      simp only [realSgn_def]
      split_ifs <;> norm_num
    have hpow : |z| ^ 3 ≤ 27 / 8 := by
      have h0 : 0 ≤ |z| := abs_nonneg z
      have h2 : |z| ^ 2 ≤ 9 / 4 := by nlinarith
      nlinarith
    rw [sgnCubicField_def]
    calc
      |-2 * realSgn z + z ^ 3 / 3|
          ≤ |-2 * realSgn z| + |z ^ 3 / 3| := abs_add_le _ _
      _ = 2 * |realSgn z| + |z| ^ 3 / 3 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 2 * 1 + (27 / 8) / 3 := by gcongr
      _ = 25 / 8 := by norm_num
  have hdiff4 : |sgnCubicField x - sgnCubicField y| ≤ 4 := by
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos <;>
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hx3 := cube_bounds_of_neg_ge hx_neg hx_le.1
      have hy3 := cube_bounds_of_neg_ge hy_neg hy_le.1
      rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_neg hx_neg,
        realSgn_of_neg hy_neg, abs_le]
      constructor <;> linarith
    · rw [h0_val, sub_zero]
      exact (habs_le x hx).trans (by norm_num)
    · have hx3 := cube_bounds_of_neg_ge hx_neg hx_le.1
      have hy3 := cube_bounds_of_pos_le hy_pos hy_le.2
      rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_neg hx_neg,
        realSgn_of_pos hy_pos, abs_le]
      constructor <;> linarith
    · rw [h0_val, zero_sub, abs_neg]
      exact (habs_le y hy).trans (by norm_num)
    · simp
    · rw [h0_val, zero_sub, abs_neg]
      exact (habs_le y hy).trans (by norm_num)
    · have hx3 := cube_bounds_of_pos_le hx_pos hx_le.2
      have hy3 := cube_bounds_of_neg_ge hy_neg hy_le.1
      rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_pos hx_pos,
        realSgn_of_neg hy_neg, abs_le]
      constructor <;> linarith
    · rw [h0_val, sub_zero]
      exact (habs_le x hx).trans (by norm_num)
    · have hx3 := cube_bounds_of_pos_le hx_pos hx_le.2
      have hy3 := cube_bounds_of_pos_le hy_pos hy_le.2
      rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_pos hx_pos,
        realSgn_of_pos hy_pos, abs_le]
      constructor <;> linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [hdiff4, abs_nonneg (x - y)]

private lemma sgnCubic_step_le_exp :
    1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) ≤ Real.exp (3 / 400) := by
  have heq : 1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) =
      ∑ m ∈ Finset.range 5, ((3 / 400 : ℝ) ^ m / m.factorial) := by
    rw [rk4Amplification_def]
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [heq]
  exact Real.sum_le_exp_of_nonneg (by positivity) 5

/-- **Example 4 (`\label{example:exponential_const}`, linear term at `T = 5`, `N = 500`)**:
with `k = 8 / 3`, `r₀ = 3 / 2`, `λ = 3`, `L = 3 / 4`, `Δt = 0.01`, `N = 500`,
`2 k r₀ e^{-λ T} a < 0.001`. -/
theorem expBound_sgnCubic_500_lt :
    2 * (8 / 3) * (3 / 2) * Real.exp (-3 * 5) *
      multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 500 < 1 / 1000 := by
  have hq_bounds := one_add_mul_rk4Amplification_sgnCubic_bounds
  have hq_le_exp := sgnCubic_step_le_exp
  rw [multiStepAmpA_def]
  generalize hq : 1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) = q
  rw [hq] at hq_bounds hq_le_exp
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 10075 / 10000).trans hq_bounds.1.le
  have ha_le : q ^ 500 ≤ Real.exp (15 / 4) := by
    calc
      q ^ 500 ≤ Real.exp (3 / 400) ^ 500 := pow_le_pow_left₀ hq0 hq_le_exp 500
      _ = Real.exp (15 / 4) := by
        rw [← Real.exp_nat_mul]
        norm_num
  have hexp_prod : Real.exp (-3 * 5) * Real.exp (15 / 4) = (Real.exp (45 / 4))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    norm_num
  have hexp_ge : (27 / 10 : ℝ) ^ 11 < Real.exp (45 / 4) := by
    calc
      (27 / 10 : ℝ) ^ 11 < Real.exp 1 ^ 11 := by
        gcongr
        exact (by norm_num : (27 / 10 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
      _ = Real.exp 11 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ Real.exp (45 / 4) := Real.exp_le_exp.mpr (by norm_num)
  have hcoeff0 : 0 ≤ 2 * (8 / 3 : ℝ) * (3 / 2) * Real.exp (-3 * 5) := by positivity
  calc
    2 * (8 / 3) * (3 / 2) * Real.exp (-3 * 5) * q ^ 500
        ≤ (2 * (8 / 3) * (3 / 2) * Real.exp (-3 * 5)) * Real.exp (15 / 4) :=
          mul_le_mul_of_nonneg_left ha_le hcoeff0
    _ = 8 * (Real.exp (-3 * 5) * Real.exp (15 / 4)) := by ring
    _ = 8 * (Real.exp (45 / 4))⁻¹ := by rw [hexp_prod]
    _ ≤ 8 * ((27 / 10 : ℝ) ^ 11)⁻¹ := by gcongr
    _ < 1 / 1000 := by norm_num

/-- **Example 4 (`\label{example:exponential_const}`, discontinuity term at `T = 5`, `N = 500`)**:
with `k = 8 / 3`, `r₀ = 3 / 2`, `λ = 3`, `L = 3 / 4`, `M = 4`, `Δt = 0.01`, `N = 500`,
`2 k r₀ e^{-λ T} b < 0.001`. -/
theorem expAmpB_sgnCubic_500_lt :
    2 * (8 / 3) * (3 / 2) * Real.exp (-3 * 5) *
      multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 500 < 1 / 1000 := by
  have hα_pos : 0 < rk4Amplification (3 / 4) (1 / 100) := by
    rw [rk4Amplification_sgnCubic_dt001]
    norm_num
  have hLα : (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) ≠ 0 :=
    mul_ne_zero (by norm_num) hα_pos.ne'
  have hdiv : ∀ x : ℝ,
      (x - 1) / ((3 / 4) * rk4Amplification (3 / 4) (1 / 100)) *
          (rk4Amplification (3 / 4) (1 / 100) * 4) =
        (16 / 3) * (x - 1) := by
    intro x
    have hα0 : rk4Amplification (3 / 4) (1 / 100) ≠ 0 := hα_pos.ne'
    field_simp
    ring
  have hb_le : multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 500 ≤
      (16 / 3 : ℝ) * multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 500 := by
    rw [multiStepAmpB_eq_div hLα 500, hdiv, multiStepAmpA_def]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by norm_num)
  have hq_bounds := one_add_mul_rk4Amplification_sgnCubic_bounds
  have hq_le_exp := sgnCubic_step_le_exp
  rw [multiStepAmpA_def] at hb_le
  generalize hq : 1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) = q at hb_le
  rw [hq] at hq_bounds hq_le_exp
  generalize hB : multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 500 = B
  rw [hB] at hb_le
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 10075 / 10000).trans hq_bounds.1.le
  have ha_le : q ^ 500 ≤ Real.exp (15 / 4) := by
    calc
      q ^ 500 ≤ Real.exp (3 / 400) ^ 500 := pow_le_pow_left₀ hq0 hq_le_exp 500
      _ = Real.exp (15 / 4) := by
        rw [← Real.exp_nat_mul]
        norm_num
  have hexp_prod : Real.exp (-3 * 5) * Real.exp (15 / 4) = (Real.exp (45 / 4))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    norm_num
  have hexp_ge : (27 / 10 : ℝ) ^ 11 < Real.exp (45 / 4) := by
    calc
      (27 / 10 : ℝ) ^ 11 < Real.exp 1 ^ 11 := by
        gcongr
        exact (by norm_num : (27 / 10 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
      _ = Real.exp 11 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ Real.exp (45 / 4) := Real.exp_le_exp.mpr (by norm_num)
  have hb_exp : B ≤ (16 / 3 : ℝ) * Real.exp (15 / 4) :=
    hb_le.trans (mul_le_mul_of_nonneg_left ha_le (by norm_num))
  have hcoeff0 : 0 ≤ 2 * (8 / 3 : ℝ) * (3 / 2) * Real.exp (-3 * 5) := by positivity
  calc
    2 * (8 / 3) * (3 / 2) * Real.exp (-3 * 5) * B
        ≤ (2 * (8 / 3) * (3 / 2) * Real.exp (-3 * 5)) * ((16 / 3) * Real.exp (15 / 4)) :=
          mul_le_mul_of_nonneg_left hb_exp hcoeff0
    _ = (128 / 3) * (Real.exp (-3 * 5) * Real.exp (15 / 4)) := by ring
    _ = (128 / 3) * (Real.exp (45 / 4))⁻¹ := by rw [hexp_prod]
    _ ≤ (128 / 3) * ((27 / 10 : ℝ) ^ 11)⁻¹ := by gcongr
    _ < 1 / 1000 := by norm_num

/-- **Remark 2 (Horizon monotonicity of exponential factor)**: for `0 < λ`, `0 ≤ k`, `0 ≤ r₀`,
and `T₁ ≤ T₂`, the exponential factor `2 k r₀ e^{-λ T}` is non-increasing in `T`. -/
theorem exp_decay_factor_anti {k r₀ lam T₁ T₂ : ℝ}
    (hk : 0 ≤ k) (hr₀ : 0 ≤ r₀) (hlam : 0 < lam) (hT : T₁ ≤ T₂) :
    2 * k * r₀ * Real.exp (-lam * T₂) ≤ 2 * k * r₀ * Real.exp (-lam * T₁) := by
  have hexp : Real.exp (-lam * T₂) ≤ Real.exp (-lam * T₁) :=
    Real.exp_le_exp.mpr (by nlinarith)
  gcongr

end Example4AndRemark2

/-! ### Definition 3, Theorems 6–7, and Examples 5–6: Energy and Energy-Slope Bounds -/

section EnergyBounds

open Matrix

/-- Quadratic Lyapunov energy `E(z) = (1 / 2) z^T P z` on `EuclideanSpace ℝ (Fin n)`
(`Definition 3`). -/
noncomputable def quadraticEnergy {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z.ofLp (P *ᵥ z.ofLp)

/-- Definitional unfolding of `quadraticEnergy`. -/
lemma quadraticEnergy_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    quadraticEnergy P z = (1 / 2 : ℝ) * dotProduct z.ofLp (P *ᵥ z.ofLp) := rfl

/-- At the origin `0`, `quadraticEnergy P 0 = 0`. -/
@[simp, grind =] lemma quadraticEnergy_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadraticEnergy P 0 = 0 := by
  simp [quadraticEnergy]

/-- For the identity matrix `P = 1`, `quadraticEnergy 1 z = (1 / 2) * ‖z‖ ^ 2` (`Example 5`). -/
theorem quadraticEnergy_one_eq_half_norm_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    quadraticEnergy (1 : Matrix (Fin n) (Fin n) ℝ) z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  rw [quadraticEnergy_def, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]

/-- Non-negativity of `quadraticEnergy P z` when `P` is positive semidefinite. -/
theorem quadraticEnergy_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadraticEnergy P z := by
  rw [quadraticEnergy_def]
  have h := hP.dotProduct_mulVec_nonneg z.ofLp
  rw [star_trivial] at h
  positivity

/-- Strict positivity of `quadraticEnergy P z` for `z ≠ 0` when `P` is positive definite. -/
theorem quadraticEnergy_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    0 < quadraticEnergy P z := by
  rw [quadraticEnergy_def]
  have hne : z.ofLp ≠ 0 := fun h ↦ hz (by ext j; exact congrFun h j)
  have h := hP.dotProduct_mulVec_pos hne
  rw [star_trivial] at h
  positivity

/-- Maximum eigenvalue `k_E` of a real symmetric (Hermitian) `n × n` matrix (`n ≥ 1`). -/
noncomputable def maxEigenvalue {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hP.eigenvalues

/-- Definitional unfolding of `maxEigenvalue`. -/
lemma maxEigenvalue_def {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) :
    maxEigenvalue hP = Finset.univ.sup' Finset.univ_nonempty hP.eigenvalues := rfl

/-- Every eigenvalue of `P` is bounded above by `maxEigenvalue hP`. -/
theorem le_maxEigenvalue {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (i : Fin n) :
    hP.eigenvalues i ≤ maxEigenvalue hP :=
  Finset.le_sup' hP.eigenvalues (Finset.mem_univ i)

/-- Characterization of upper bounds on `maxEigenvalue`. -/
@[simp, grind =] lemma maxEigenvalue_le_iff {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} {hP : P.IsHermitian} {c : ℝ} :
    maxEigenvalue hP ≤ c ↔ ∀ i : Fin n, hP.eigenvalues i ≤ c :=
  ⟨fun h i ↦ (le_maxEigenvalue hP i).trans h, fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- Every eigenvalue of a positive-definite real matrix is strictly positive. -/
theorem eigenvalue_pos_of_posDef {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (i : Fin n) :
    0 < hP.isHermitian.eigenvalues i := by
  rw [hP.isHermitian.eigenvalues_eq i]
  have hne : (⇑(hP.isHermitian.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
    intro h
    apply hP.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h j
  simpa using hP.dotProduct_mulVec_pos hne

/-- The maximum eigenvalue `k_E` of a positive-definite real matrix (`n ≥ 1`) is strictly
positive. -/
theorem maxEigenvalue_pos_of_posDef {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    0 < maxEigenvalue hP.isHermitian := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  exact (eigenvalue_pos_of_posDef hP i).trans_le (le_maxEigenvalue hP.isHermitian i)

private lemma dotProduct_self_eq_norm_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    dotProduct z.ofLp z.ofLp = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]

private lemma spectral_quad_and_mulVec_eq {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (z : EuclideanSpace ℝ (Fin n)) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let v : Fin n → ℝ := Uᵀ *ᵥ z.ofLp
    ‖z‖ ^ 2 = ∑ i, (v i) ^ 2 ∧
      dotProduct z.ofLp (P *ᵥ z.ofLp) = ∑ i, hP.eigenvalues i * (v i) ^ 2 ∧
      dotProduct (P *ᵥ z.ofLp) (P *ᵥ z.ofLp) = ∑ i, (hP.eigenvalues i) ^ 2 * (v i) ^ 2 := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hP.eigenvalues
  let v : Fin n → ℝ := Uᵀ *ᵥ z.ofLp
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hspec : P = U * Matrix.diagonal μ * Uᵀ := by
    have hs := hP.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, mul_assoc] using hs
  have hv_norm : ‖z‖ ^ 2 = ∑ i, (v i) ^ 2 := by
    rw [← dotProduct_self_eq_norm_sq]
    have hvdot : dotProduct v v = dotProduct z.ofLp z.ofLp := by
      dsimp only [v]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
        Matrix.one_mulVec]
    rw [← hvdot]
    simp [dotProduct, sq]
  have hquad : dotProduct z.ofLp (P *ᵥ z.ofLp) = ∑ i, μ i * (v i) ^ 2 := by
    have hmul : P *ᵥ z.ofLp = U *ᵥ (Matrix.diagonal μ *ᵥ v) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change dotProduct v (Matrix.diagonal μ *ᵥ v) = ∑ i, μ i * (v i) ^ 2
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsq : dotProduct (P *ᵥ z.ofLp) (P *ᵥ z.ofLp) = ∑ i, (μ i) ^ 2 * (v i) ^ 2 := by
    have hmul : P *ᵥ z.ofLp = U *ᵥ (Matrix.diagonal μ *ᵥ v) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
      Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  exact ⟨hv_norm, hquad, hsq⟩

/-- **Quadratic energy upper bound (`Theorem 6`, `eq:energy_bound`)**: for `P` positive definite
with maximum eigenvalue `k_E = maxEigenvalue hP.isHermitian`,
`quadraticEnergy P z ≤ (k_E / 2) * ‖z‖ ^ 2`. -/
theorem quadraticEnergy_le_half_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    quadraticEnergy P z ≤ (maxEigenvalue hP.isHermitian / 2) * ‖z‖ ^ 2 := by
  obtain ⟨hv_norm, hquad, _⟩ := spectral_quad_and_mulVec_eq hP.isHermitian z
  set k_E := maxEigenvalue hP.isHermitian
  have hsum : ∑ i, hP.isHermitian.eigenvalues i * ((hP.isHermitian.eigenvectorUnitary :
      Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ z.ofLp) i ^ 2 ≤
      k_E * ∑ i, ((hP.isHermitian.eigenvectorUnitary :
      Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ z.ofLp) i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (le_maxEigenvalue hP.isHermitian i) (sq_nonneg _)
  rw [quadraticEnergy_def, hquad, hv_norm]
  linarith

/-- **Theorem 6 (Pointwise energy bound along exponentially decaying trajectory)**:
if `‖ψ τ‖ ≤ k * ‖x‖ * exp(-λ * (τ - t))` and `P` is positive definite with maximum eigenvalue
`k_E = maxEigenvalue hP.isHermitian`, then
`E[ψ(τ)] ≤ (k_E / 2) * k ^ 2 * exp(-2 * λ * (τ - t)) * ‖x‖ ^ 2`. -/
theorem quadraticEnergy_le_of_norm_le_exp {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {z x : EuclideanSpace ℝ (Fin n)} {k lam dt : ℝ}
    (hz : ‖z‖ ≤ k * ‖x‖ * Real.exp (-lam * dt)) :
    quadraticEnergy P z ≤
      (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * Real.exp (-2 * lam * dt) * ‖x‖ ^ 2 := by
  have hkE : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
  have hsq : ‖z‖ ^ 2 ≤ k ^ 2 * Real.exp (-2 * lam * dt) * ‖x‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have hexp : Real.exp (-lam * dt) ^ 2 = Real.exp (-2 * lam * dt) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    calc
      ‖z‖ ^ 2 ≤ (k * ‖x‖ * Real.exp (-lam * dt)) ^ 2 := hpow
      _ = k ^ 2 * (Real.exp (-lam * dt) ^ 2) * ‖x‖ ^ 2 := by ring
      _ = k ^ 2 * Real.exp (-2 * lam * dt) * ‖x‖ ^ 2 := by rw [hexp]
  calc
    quadraticEnergy P z ≤ (maxEigenvalue hP.isHermitian / 2) * ‖z‖ ^ 2 :=
      quadraticEnergy_le_half_maxEigenvalue_mul_norm_sq hP z
    _ ≤ (maxEigenvalue hP.isHermitian / 2) * (k ^ 2 * Real.exp (-2 * lam * dt) * ‖x‖ ^ 2) := by
      gcongr
    _ = (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * Real.exp (-2 * lam * dt) * ‖x‖ ^ 2 := by
      ring

/-- Energy integral `V[t, x] = ∫_t^{t+T} E[ψ(τ)] dτ` along a trajectory `ψ : ℝ → ℝⁿ`
(`Definition 3`). -/
noncomputable def energyIntegral {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n)) (t T : ℝ) : ℝ :=
  ∫ τ in t..(t + T), quadraticEnergy P (ψ τ)

/-- Definitional unfolding of `energyIntegral`. -/
lemma energyIntegral_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n)) (t T : ℝ) :
    energyIntegral P ψ t T = ∫ τ in t..(t + T), quadraticEnergy P (ψ τ) := rfl

/-- Zero-order hold simulator trajectory `τ ↦ φ_N(⌊(τ - t) / Δt⌋ * Δt, x)` over `[t, t + T]`. -/
noncomputable def simTrajectory {E : Type*} (Φ : ℝ → E → E) (Δt t : ℝ) (x : E) (τ : ℝ) : E :=
  simIterate Φ (Nat.floor ((τ - t) / Δt)) Δt x

/-- Definitional unfolding of `simTrajectory`. -/
lemma simTrajectory_def {E : Type*} (Φ : ℝ → E → E) (Δt t : ℝ) (x : E) (τ : ℝ) :
    simTrajectory Φ Δt t x τ = simIterate Φ (Nat.floor ((τ - t) / Δt)) Δt x := rfl

private lemma integral_exp_decay_shifted (t T lam : ℝ) (hlam : lam ≠ 0) :
    ∫ τ in t..(t + T), Real.exp (-2 * lam * (τ - t)) =
      (1 - Real.exp (-2 * lam * T)) / (2 * lam) := by
  let g : ℝ → ℝ := fun τ ↦ -(1 / (2 * lam)) * Real.exp (-2 * lam * (τ - t))
  have hderiv : ∀ τ ∈ Set.uIcc t (t + T),
      HasDerivAt g (Real.exp (-2 * lam * (τ - t))) τ := by
    intro τ _
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * lam * (s - t)) (-2 * lam) τ := by
      simpa using ((hasDerivAt_id τ).sub_const t).const_mul (-2 * lam)
    have hexp := hlin.exp
    have hmul := hexp.const_mul (-(1 / (2 * lam)))
    convert hmul using 1
    field_simp
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (-2 * lam * (τ - t)))
      MeasureTheory.volume t (t + T) := by
    refine Continuous.intervalIntegrable ?_ t (t + T)
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [g]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_sub_cancel_left]
  ring

/-- **Theorem 6 (Integrated exponential bound on `V[t, x]`)**: if `0 ≤ T`, `0 < λ`, `P.PosDef`,
`τ ↦ E[ψ(τ)]` is interval-integrable on `[t, t + T]`, and
`‖ψ τ‖ ≤ k * ‖x‖ * exp(-λ * (τ - t))` for all `τ ∈ [t, t + T]`, then
`V[t, x] ≤ (k_E * k ^ 2 / (4 * λ)) * (1 - exp(-2 * λ * T)) * ‖x‖ ^ 2`. -/
theorem energyIntegral_le_exp_bound {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} {t T k lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hlam : 0 < lam)
    (hint : IntervalIntegrable (fun τ ↦ quadraticEnergy P (ψ τ)) MeasureTheory.volume t (t + T))
    (hψ : ∀ τ ∈ Set.Icc t (t + T), ‖ψ τ‖ ≤ k * ‖x‖ * Real.exp (-lam * (τ - t))) :
    energyIntegral P ψ t T ≤
      (maxEigenvalue hP.isHermitian * k ^ 2 / (4 * lam)) *
        (1 - Real.exp (-2 * lam * T)) * ‖x‖ ^ 2 := by
  set C : ℝ := (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2
  have hint_rhs : IntervalIntegrable (fun τ ↦ C * Real.exp (-2 * lam * (τ - t)))
      MeasureTheory.volume t (t + T) := by
    refine Continuous.intervalIntegrable ?_ t (t + T)
    exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hle : t ≤ t + T := by linarith
  have hmono := intervalIntegral.integral_mono_on hle hint hint_rhs fun τ hτ ↦ by
    have hE := quadraticEnergy_le_of_norm_le_exp hP (hψ τ hτ)
    dsimp only [C]
    linarith
  rw [energyIntegral_def]
  calc
    ∫ τ in t..(t + T), quadraticEnergy P (ψ τ)
        ≤ ∫ τ in t..(t + T), C * Real.exp (-2 * lam * (τ - t)) := hmono
    _ = C * ∫ τ in t..(t + T), Real.exp (-2 * lam * (τ - t)) :=
      intervalIntegral.integral_const_mul C _
    _ = C * ((1 - Real.exp (-2 * lam * T)) / (2 * lam)) := by
      rw [integral_exp_decay_shifted t T lam hlam.ne']
    _ = (maxEigenvalue hP.isHermitian * k ^ 2 / (4 * lam)) *
          (1 - Real.exp (-2 * lam * T)) * ‖x‖ ^ 2 := by
      dsimp only [C]
      ring

/-- **Theorem 6 (Horizon-proportional bound on `V[t, x]`)**: under the hypotheses of
`energyIntegral_le_exp_bound`, `V[t, x] ≤ T * (k_E / 2) * k ^ 2 * ‖x‖ ^ 2`. -/
theorem energyIntegral_le_mul_horizon {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} {t T k lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hlam : 0 < lam)
    (hint : IntervalIntegrable (fun τ ↦ quadraticEnergy P (ψ τ)) MeasureTheory.volume t (t + T))
    (hψ : ∀ τ ∈ Set.Icc t (t + T), ‖ψ τ‖ ≤ k * ‖x‖ * Real.exp (-lam * (τ - t))) :
    energyIntegral P ψ t T ≤ T * (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2 := by
  have hexp := energyIntegral_le_exp_bound hP hT hlam hint hψ
  have h1 : 1 - Real.exp (-2 * lam * T) ≤ 2 * lam * T := by
    linarith [Real.add_one_le_exp (-2 * lam * T)]
  have hkE : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
  have hcoeff : 0 ≤ (maxEigenvalue hP.isHermitian * k ^ 2 / (4 * lam)) * ‖x‖ ^ 2 := by positivity
  calc
    energyIntegral P ψ t T
        ≤ (maxEigenvalue hP.isHermitian * k ^ 2 / (4 * lam)) *
            (1 - Real.exp (-2 * lam * T)) * ‖x‖ ^ 2 := hexp
    _ = ((maxEigenvalue hP.isHermitian * k ^ 2 / (4 * lam)) * ‖x‖ ^ 2) *
          (1 - Real.exp (-2 * lam * T)) := by ring
    _ ≤ ((maxEigenvalue hP.isHermitian * k ^ 2 / (4 * lam)) * ‖x‖ ^ 2) * (2 * lam * T) :=
      mul_le_mul_of_nonneg_left h1 hcoeff
    _ = T * (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2 := by
      have hne : lam ≠ 0 := hlam.ne'
      field_simp
      ring

/-- **Theorem 6 (Discrete simulator energy-integral bound)**: along the zero-order hold
trajectory `simTrajectory Φ Δt t x` over `[t, t + N * Δt]`, under `IsExpStableSimulatorUpTo`,
`V[t, x] ≤ (N * Δt) * (k_E / 2) * k ^ 2 * ‖x‖ ^ 2` (assuming interval integrability). -/
theorem energyIntegral_simTrajectory_le_mul_horizon {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Δt r₀ k lam : ℝ} {N : ℕ} (t : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hΔt : 0 < Δt) (hΦ : IsExpStableSimulatorUpTo Φ Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hint : IntervalIntegrable (fun τ ↦ quadraticEnergy P (simTrajectory Φ Δt t x τ))
      MeasureTheory.volume t (t + (N : ℝ) * Δt)) :
    energyIntegral P (simTrajectory Φ Δt t x) t ((N : ℝ) * Δt) ≤
      ((N : ℝ) * Δt) * (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨_, hk, hlam, hdecay⟩ := hΦ
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hT : 0 ≤ (N : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg N) hΔt.le
  have hkE : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
  have hbound : ∀ τ ∈ Set.Icc t (t + (N : ℝ) * Δt),
      quadraticEnergy P (simTrajectory Φ Δt t x τ) ≤
        (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2 := by
    intro τ hτ
    have hq_nn : 0 ≤ (τ - t) / Δt := div_nonneg (by linarith [hτ.1]) hΔt.le
    have hq_le : (τ - t) / Δt ≤ (N : ℝ) := by
      rw [div_le_iff₀ hΔt]
      linarith [hτ.2]
    have hm_le : Nat.floor ((τ - t) / Δt) ≤ N := Nat.floor_le_of_le hq_le
    have hnorm := hdecay (Nat.floor ((τ - t) / Δt)) hm_le x hx
    have hexp_le : Real.exp (-lam * ((Nat.floor ((τ - t) / Δt) : ℝ) * Δt)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ lam * ((Nat.floor ((τ - t) / Δt) : ℝ) * Δt) := by positivity
      linarith
    have hnorm_le : ‖simTrajectory Φ Δt t x τ‖ ≤ k * ‖x‖ := by
      rw [simTrajectory_def]
      calc
        ‖simIterate Φ (Nat.floor ((τ - t) / Δt)) Δt x‖
            ≤ k * ‖x‖ * Real.exp (-lam * ((Nat.floor ((τ - t) / Δt) : ℝ) * Δt)) := hnorm
        _ ≤ k * ‖x‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = k * ‖x‖ := mul_one _
    calc
      quadraticEnergy P (simTrajectory Φ Δt t x τ)
          ≤ (maxEigenvalue hP.isHermitian / 2) * ‖simTrajectory Φ Δt t x τ‖ ^ 2 :=
        quadraticEnergy_le_half_maxEigenvalue_mul_norm_sq hP _
      _ ≤ (maxEigenvalue hP.isHermitian / 2) * (k * ‖x‖) ^ 2 := by
        gcongr
      _ = (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2 := by ring
  have hle : t ≤ t + (N : ℝ) * Δt := by linarith
  have hint_const : IntervalIntegrable
      (fun _ : ℝ ↦ (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2)
      MeasureTheory.volume t (t + (N : ℝ) * Δt) :=
    intervalIntegrable_const
  rw [energyIntegral_def]
  calc
    ∫ τ in t..(t + (N : ℝ) * Δt), quadraticEnergy P (simTrajectory Φ Δt t x τ)
        ≤ ∫ _ in t..(t + (N : ℝ) * Δt),
            (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2 :=
      intervalIntegral.integral_mono_on hle hint hint_const hbound
    _ = ((N : ℝ) * Δt) * ((maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2) := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    _ = ((N : ℝ) * Δt) * (maxEigenvalue hP.isHermitian / 2) * k ^ 2 * ‖x‖ ^ 2 := by ring

/-- **Theorem 7 (Pointwise quadratic energy Lipschitz bound, `eq:energy_slope_bound`)**:
for a positive-definite matrix `P` with maximum eigenvalue `k_E = maxEigenvalue hP.isHermitian`,
`|E(u) - E(v)| ≤ (1 / 2) * k_E * (‖u‖ + ‖v‖) * ‖u - v‖` for all `u, v ∈ ℝⁿ`. -/
theorem abs_quadraticEnergy_sub_le {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |quadraticEnergy P u - quadraticEnergy P v| ≤
      (1 / 2 : ℝ) * maxEigenvalue hP.isHermitian * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hsymm : dotProduct u.ofLp (P *ᵥ v.ofLp) = dotProduct v.ofLp (P *ᵥ u.ofLp) := by
    have hT : Pᵀ = P := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  have hdiff : quadraticEnergy P u - quadraticEnergy P v =
      (1 / 2 : ℝ) * dotProduct (u + v).ofLp (P *ᵥ (u - v).ofLp) := by
    rw [quadraticEnergy_def, quadraticEnergy_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_sub, add_dotProduct, dotProduct_sub]
    linarith [hsymm]
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (P *ᵥ (u - v).ofLp)
  have hinner : dotProduct (u + v).ofLp (P *ᵥ (u - v).ofLp) = inner ℝ (u + v) w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hw_norm : ‖w‖ ≤ maxEigenvalue hP.isHermitian * ‖u - v‖ := by
    have hkE0 : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
    rw [← sq_le_sq₀ (norm_nonneg w) (mul_nonneg hkE0 (norm_nonneg (u - v)))]
    obtain ⟨hv_norm, _, hsq⟩ := spectral_quad_and_mulVec_eq hP.isHermitian (u - v)
    have hw_sq : ‖w‖ ^ 2 = dotProduct (P *ᵥ (u - v).ofLp) (P *ᵥ (u - v).ofLp) := by
      rw [← dotProduct_self_eq_norm_sq]
    rw [hw_sq, hsq, mul_pow, hv_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hei0 : 0 ≤ hP.isHermitian.eigenvalues i := (eigenvalue_pos_of_posDef hP i).le
    have hei_le := le_maxEigenvalue hP.isHermitian i
    have hsq_le : (hP.isHermitian.eigenvalues i) ^ 2 ≤ (maxEigenvalue hP.isHermitian) ^ 2 :=
      pow_le_pow_left₀ hei0 hei_le 2
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hcs : |inner ℝ (u + v) w| ≤ ‖u + v‖ * ‖w‖ := abs_real_inner_le_norm (u + v) w
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hinner]
  calc
    (1 / 2 : ℝ) * |inner ℝ (u + v) w|
        ≤ (1 / 2 : ℝ) * (‖u + v‖ * ‖w‖) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((‖u‖ + ‖v‖) * (maxEigenvalue hP.isHermitian * ‖u - v‖)) := by
      gcongr
    _ = (1 / 2 : ℝ) * maxEigenvalue hP.isHermitian * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-- **Theorem 7 (Trajectory-wise scaled simulator energy-difference bound)**: combining
`abs_quadraticEnergy_sub_le` with `Theorem 4` and `Theorem 5`
(`norm_simIterate_rk4Step_sub_le_sqrt_along`) on a local domain `D` yields
`|E[φ_N(NΔt, x)] - E[φ_N(NΔt, y)]| ≤ k_E * (k r₀ e^{-λ(NΔt)}) * √(...)`. -/
theorem abs_quadraticEnergy_simIterate_sub_le_scaled_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam : ℝ} {N : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hx_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hy_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt y))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt y)| ≤
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) := by
  have hr₀ : 0 < r₀ := hΦ.1
  have hk : 1 ≤ k := hΦ.2.1
  have hdecay := hΦ.2.2.2
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hkE0 : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
  have hx_norm : ‖x‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖y‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hux : ‖simIterate (rk4Step f) N Δt x‖ ≤ k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by
    calc
      ‖simIterate (rk4Step f) N Δt x‖
          ≤ k * ‖x‖ * Real.exp (-lam * ((N : ℝ) * Δt)) := hdecay x hx
      _ ≤ k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by gcongr
  have huy : ‖simIterate (rk4Step f) N Δt y‖ ≤ k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by
    calc
      ‖simIterate (rk4Step f) N Δt y‖
          ≤ k * ‖y‖ * Real.exp (-lam * ((N : ℝ) * Δt)) := hdecay y hy
      _ ≤ k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by gcongr
  have hsum : (1 / 2 : ℝ) * (‖simIterate (rk4Step f) N Δt x‖ +
      ‖simIterate (rk4Step f) N Δt y‖) ≤ k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) := by
    linarith
  have hsqrt := norm_simIterate_rk4Step_sub_le_sqrt_along hL hΔt hf hx_st hy_st hΦ hx hy
  have hE := abs_quadraticEnergy_sub_le hP
    (simIterate (rk4Step f) N Δt x) (simIterate (rk4Step f) N Δt y)
  have hsum_nn : 0 ≤ ‖simIterate (rk4Step f) N Δt x‖ + ‖simIterate (rk4Step f) N Δt y‖ := by
    positivity
  calc
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt y)|
        ≤ (1 / 2 : ℝ) * maxEigenvalue hP.isHermitian *
            (‖simIterate (rk4Step f) N Δt x‖ + ‖simIterate (rk4Step f) N Δt y‖) *
            ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ := hE
    _ = maxEigenvalue hP.isHermitian *
          ((1 / 2 : ℝ) * (‖simIterate (rk4Step f) N Δt x‖ + ‖simIterate (rk4Step f) N Δt y‖)) *
          ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ := by ring
    _ ≤ maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
          Real.sqrt
            (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
              2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpB L (rk4Amplification L Δt) M N) := by
      gcongr

/-- **Theorem 7 (Global scaled simulator energy-difference bound)**: global version of
`abs_quadraticEnergy_simIterate_sub_le_scaled_along`. -/
theorem abs_quadraticEnergy_simIterate_sub_le_scaled {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L M Δt r₀ k lam : ℝ} {N : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt y)| ≤
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) :=
  abs_quadraticEnergy_simIterate_sub_le_scaled_along hP hL hΔt hf
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hx hy

/-- **Theorem 7 (`\label{eq:energy_slope_bound}`, trajectory-wise unscaled regime
`k r₀ e^{-λ(NΔt)} ≤ 1`)**: local-domain version of `abs_quadraticEnergy_simIterate_sub_le`. -/
theorem abs_quadraticEnergy_simIterate_sub_le_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam : ℝ} {N : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hx_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hy_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt y))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt y)| ≤
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) := by
  have hkE0 : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
  have hscaled :=
    abs_quadraticEnergy_simIterate_sub_le_scaled_along hP hL hΔt hf hx_st hy_st hΦ hx hy
  calc
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt y)|
        ≤ maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
            Real.sqrt _ := hscaled
    _ ≤ maxEigenvalue hP.isHermitian * 1 * Real.sqrt _ := by
      gcongr
    _ = maxEigenvalue hP.isHermitian * Real.sqrt _ := by ring

/-- **Theorem 7 (`\label{eq:energy_slope_bound}`, unscaled regime `k r₀ e^{-λ(NΔt)} ≤ 1`)**:
when `k * r₀ * exp(-λ * (N * Δt)) ≤ 1`, the paper's bound
`|E[φ_N(NΔt, x)] - E[φ_N(NΔt, y)]| ≤ k_E * √(2 k r₀ e^{-λ(NΔt)} a ‖x - y‖ + 2 k r₀ e^{-λ(NΔt)} b)`
holds directly. -/
theorem abs_quadraticEnergy_simIterate_sub_le {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L M Δt r₀ k lam : ℝ} {N : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt y)| ≤
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) :=
  abs_quadraticEnergy_simIterate_sub_le_along hP hL hΔt hf
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hsmall hx hy

private lemma exp_nine_bounds : 8095 < Real.exp 9 ∧ Real.exp 9 < 8123 := by
  have hexp9 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp9]
  constructor
  · calc
      (8095 : ℝ) < (2718 / 1000 : ℝ) ^ 9 := by norm_num
      _ < Real.exp 1 ^ 9 := by
        gcongr
        exact (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  · calc
      Real.exp 1 ^ 9 < (2719 / 1000 : ℝ) ^ 9 := by
        gcongr
        exact Real.exp_one_lt_d9.trans (by norm_num)
      _ < 8123 := by norm_num

private lemma exp_nine_quarters_bounds :
    948 / 100 < Real.exp (9 / 4) ∧ Real.exp (9 / 4) < 950 / 100 := by
  have hpow : Real.exp (9 / 4) ^ 4 = Real.exp 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  obtain ⟨hlow, hhigh⟩ := exp_nine_bounds
  constructor
  · have h1 : (948 / 100 : ℝ) ^ 4 < Real.exp (9 / 4) ^ 4 := by
      rw [hpow]
      linarith [show (948 / 100 : ℝ) ^ 4 < 8095 by norm_num]
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_nonneg _) (by norm_num)).mp h1
  · have h1 : Real.exp (9 / 4) ^ 4 < (950 / 100 : ℝ) ^ 4 := by
      rw [hpow]
      linarith [show (8123 : ℝ) < (950 / 100 : ℝ) ^ 4 by norm_num]
    exact (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by norm_num)).mp h1

/-- **Example 6 (`\label{example:energy_diff_bound}`, `a` at `N = 300`, `T = 3`)**:
`9.47 < a < 9.50` (printed as `9.49` in the paper). -/
theorem multiStepAmpA_sgnCubic_300_bounds :
    947 / 100 < multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 300 ∧
      multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 300 < 950 / 100 := by
  have hq_bounds := one_add_mul_rk4Amplification_sgnCubic_bounds
  have hq_le_exp := sgnCubic_step_le_exp
  have herr_raw : Real.exp (3 / 400) ≤
      (1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100)) + 1 / 10 ^ 12 := by
    have hb := Real.exp_bound' (x := (3 / 400 : ℝ)) (by positivity) (by norm_num)
      (n := 5) (by omega)
    have heq : 1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) =
        ∑ m ∈ Finset.range 5, ((3 / 400 : ℝ) ^ m / m.factorial) := by
      rw [rk4Amplification_def]
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [← heq] at hb
    have hrem : (3 / 400 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((Nat.factorial 5 : ℝ) * (5 : ℕ)) ≤
        1 / 10 ^ 12 := by
      norm_num [Nat.factorial]
    linarith
  rw [multiStepAmpA_def]
  generalize hq : 1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) = q
  rw [hq] at hq_bounds hq_le_exp herr_raw
  have hq_ge1 : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 10075 / 10000).trans hq_bounds.1.le
  have hq0 : 0 ≤ q := zero_le_one.trans hq_ge1
  have hexp_eq : Real.exp (3 / 400) ^ 300 = Real.exp (9 / 4) := by
    rw [← Real.exp_nat_mul]
    norm_num
  obtain ⟨he_low, he_high⟩ := exp_nine_quarters_bounds
  have hupper : q ^ 300 < 950 / 100 := by
    calc
      q ^ 300 ≤ Real.exp (3 / 400) ^ 300 := pow_le_pow_left₀ hq0 hq_le_exp 300
      _ = Real.exp (9 / 4) := hexp_eq
      _ < 950 / 100 := he_high
  have hlower : 947 / 100 < q ^ 300 := by
    have hq_ge : Real.exp (3 / 400) / (1 + 1 / 10 ^ 12) ≤ q := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / (10 : ℝ) ^ 12 ≤ q * (1 / 10 ^ 12) := by nlinarith
      linarith
    have hden_le : (1 + 1 / (10 : ℝ) ^ 12) ^ 300 ≤ 1000001 / 1000000 := by
      have hbase : 1 + 1 / (10 : ℝ) ^ 12 ≤ Real.exp (1 / 10 ^ 12) := by
        linarith [Real.add_one_le_exp (1 / (10 : ℝ) ^ 12)]
      have h1 : (1 + 1 / (10 : ℝ) ^ 12) ^ 300 ≤ Real.exp (300 * (1 / 10 ^ 12)) := by
        calc
          (1 + 1 / (10 : ℝ) ^ 12) ^ 300 ≤ Real.exp (1 / 10 ^ 12) ^ 300 :=
            pow_le_pow_left₀ (by norm_num) hbase 300
          _ = Real.exp (300 * (1 / 10 ^ 12)) := by
            rw [← Real.exp_nat_mul]
            norm_num
      have h2 := Real.exp_bound' (x := (300 * (1 / (10 : ℝ) ^ 12))) (by positivity) (by norm_num)
        (n := 2) (by omega)
      refine h1.trans (h2.trans ?_)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc
      (947 / 100 : ℝ) < (948 / 100) / (1000001 / 1000000) := by norm_num
      _ < Real.exp (9 / 4) / (1000001 / 1000000) :=
        div_lt_div_of_pos_right he_low (by positivity)
      _ ≤ Real.exp (3 / 400) ^ 300 / (1 + 1 / 10 ^ 12) ^ 300 := by
        rw [← hexp_eq]
        exact div_le_div_of_nonneg_left (pow_nonneg (Real.exp_nonneg _) _) (by positivity) hden_le
      _ = (Real.exp (3 / 400) / (1 + 1 / 10 ^ 12)) ^ 300 := by rw [div_pow]
      _ ≤ q ^ 300 := pow_le_pow_left₀ (by positivity) hq_ge 300
  exact ⟨hlower, hupper⟩

/-- **Example 6 (`\label{example:energy_diff_bound}`, `b` at `N = 300`, `T = 3`)**:
`45.1 < b < 45.4` (printed as `45.27` in the paper). -/
theorem multiStepAmpB_sgnCubic_300_bounds :
    451 / 10 < multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 ∧
      multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 < 454 / 10 := by
  have hα_pos : 0 < rk4Amplification (3 / 4) (1 / 100) := by
    rw [rk4Amplification_sgnCubic_dt001]
    norm_num
  have hLα : (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) ≠ 0 :=
    mul_ne_zero (by norm_num) hα_pos.ne'
  have hdiv : ∀ x : ℝ,
      (x - 1) / ((3 / 4) * rk4Amplification (3 / 4) (1 / 100)) *
          (rk4Amplification (3 / 4) (1 / 100) * 4) =
        (16 / 3) * (x - 1) := by
    intro x
    have hα0 : rk4Amplification (3 / 4) (1 / 100) ≠ 0 := hα_pos.ne'
    field_simp
    ring
  have hb_eq : multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 =
      (16 / 3 : ℝ) *
        (multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 300 - 1) := by
    rw [multiStepAmpB_eq_div hLα 300, multiStepAmpA_def]
    exact hdiv _
  rw [hb_eq]
  obtain ⟨hlow, hhigh⟩ := multiStepAmpA_sgnCubic_300_bounds
  generalize multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 300 = A at hlow hhigh ⊢
  constructor <;> linarith

/-- **Example 6 (`\label{example:energy_diff_bound}`, `8 e^{-9} a` at `N = 300`, `T = 3`)**:
`0.0093 < 8 e^{-9} a < 0.0095` (printed as `0.0094` in the paper). -/
theorem expScaledAmpA_sgnCubic_300_bounds :
    93 / 10000 < 8 * Real.exp (-9) *
        multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 300 ∧
      8 * Real.exp (-9) *
        multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 300 < 95 / 10000 := by
  obtain ⟨ha_low, ha_high⟩ := multiStepAmpA_sgnCubic_300_bounds
  obtain ⟨he_low, he_high⟩ := exp_nine_bounds
  have hexp_inv : Real.exp (-9) = (Real.exp 9)⁻¹ := Real.exp_neg 9
  rw [hexp_inv]
  generalize multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 300 = A at ha_low ha_high ⊢
  constructor
  · calc
      (93 / 10000 : ℝ) < 8 * (947 / 100) / 8123 := by norm_num
      _ < 8 * (947 / 100) / Real.exp 9 :=
        div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 9) he_high
      _ < 8 * A / Real.exp 9 :=
        div_lt_div_of_pos_right (by linarith) (Real.exp_pos 9)
      _ = 8 * (Real.exp 9)⁻¹ * A := by ring
  · calc
      8 * (Real.exp 9)⁻¹ * A = 8 * A / Real.exp 9 := by ring
      _ < 8 * (950 / 100) / Real.exp 9 :=
        div_lt_div_of_pos_right (by linarith) (Real.exp_pos 9)
      _ < 8 * (950 / 100) / 8095 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) he_low
      _ < 95 / 10000 := by norm_num

/-- **Example 6 (`\label{example:energy_diff_bound}`, `8 e^{-9} b` at `N = 300`, `T = 3`)**:
`0.0444 < 8 e^{-9} b < 0.0449` (printed as `0.0447` in the paper). -/
theorem expScaledAmpB_sgnCubic_300_bounds :
    444 / 10000 < 8 * Real.exp (-9) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 ∧
      8 * Real.exp (-9) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 < 449 / 10000 := by
  obtain ⟨hb_low, hb_high⟩ := multiStepAmpB_sgnCubic_300_bounds
  obtain ⟨he_low, he_high⟩ := exp_nine_bounds
  have hexp_inv : Real.exp (-9) = (Real.exp 9)⁻¹ := Real.exp_neg 9
  rw [hexp_inv]
  generalize multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 = B
    at hb_low hb_high ⊢
  constructor
  · calc
      (444 / 10000 : ℝ) < 8 * (451 / 10) / 8123 := by norm_num
      _ < 8 * (451 / 10) / Real.exp 9 :=
        div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 9) he_high
      _ < 8 * B / Real.exp 9 :=
        div_lt_div_of_pos_right (by linarith) (Real.exp_pos 9)
      _ = 8 * (Real.exp 9)⁻¹ * B := by ring
  · calc
      8 * (Real.exp 9)⁻¹ * B = 8 * B / Real.exp 9 := by ring
      _ < 8 * (454 / 10) / Real.exp 9 :=
        div_lt_div_of_pos_right (by linarith) (Real.exp_pos 9)
      _ < 8 * (454 / 10) / 8095 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) he_low
      _ < 449 / 10000 := by norm_num

end EnergyBounds

end Papers.arxiv_2311_11372
