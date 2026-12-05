module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import Papers.arxiv_2302_06406.TerminalCostEigenvalues
public import Papers.arxiv_2302_06406.TrackingRoots

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Parallel-Scaling Analysis of ParaDiag Preconditioner Eigenvalues

This module formalizes Section 4 (*Parallel-scaling analysis for self-adjoint problems*) of
Bouillon, Samaey, and Meerbergen (`arXiv:2302.06406`), establishing the asymptotic weak-scaling
limits of the preconditioned eigenvalues `θ = 1 + ω` for implicit-Euler self-adjoint dissipative
parabolic optimal control problems (`0 < σ`, `0 < γ`, `0 < T`) under standard Lean axioms:

1. **Horizon scaling (`L → ∞`, fixed step `τ > 0`, `T = τ L → ∞`)**:
   - Tracking (`α = ±1`, `0 < φ < 1`): `1 + ω_{1,2}` converges to
     `((z₁ - φ) ± ψ i) / (z₁ - z₂)` with strictly positive real part, hence nonzero.
   - Terminal cost (`α → 0`, `0 < φ < 1`, `0 < ψ`): `ω₁` converges to `ψ / (1 - φ²)` and
     `θ₁ = 1 + ω₁` converges to `1 + ψ / (1 - φ²) > 1`.
2. **Time-step scaling (`L → ∞`, fixed horizon `T > 0`, `τ(L) = T / L → 0`)**:
   - Tracking (`α = ±1`): `1 + ω_{1,2}` converges to
     `1 / 2 + tanh(T √(γ σ² + 1) / (2 √γ))^(-α) (√γ σ ± i) / (2 √(γ σ² + 1))`, whose real part
     is strictly greater than `1 / 2`, hence nonzero.
   - Terminal cost (`α → 0`): `θ₁ = 1 + ω₁` converges to
     `1 + (1 - exp(-2 σ T)) / (2 γ σ) > 1`.

## Main declarations

- `trackModePhi`, `trackModePsi`, `tcModePsi`, `tcOmega1Zero`,
  `tcMred_zero_zero_eq_tcOmega1Zero`, `tendsto_tcEig₁_zero_tcOmega1Zero`,
  `tendsto_one_add_tcEig₁_zero_tcOmega1Zero`: spatial-mode scalar parameters `(φ, ψ)` for tracking
  and terminal-cost discretizations and the `α → 0` terminal-cost eigenvalue limit `ω₁`.
- `tendsto_one_add_trackOmegaPlus_horizon_nat`, `tendsto_one_add_trackOmegaMinus_horizon_nat`,
  `tendsto_one_add_trackOmegaPlus_horizon`, `tendsto_one_add_trackOmegaMinus_horizon`,
  `tendsto_one_add_trackOmegaPlus_mode_horizon`, `tendsto_one_add_trackOmegaMinus_mode_horizon`,
  `trackHorizonLimitPlus_re_pos`, `trackHorizonLimitPlus_ne_zero`,
  `trackHorizonLimitMinus_re_pos`, `trackHorizonLimitMinus_ne_zero`: horizon-scaling limits and
  nonvanishing for tracking preconditioners.
- `tendsto_tcOmega1Zero_horizon`, `tendsto_one_add_tcOmega1Zero_horizon`,
  `tendsto_tcOmega1Zero_mode_horizon`, `tendsto_one_add_tcOmega1Zero_mode_horizon`,
  `one_lt_one_add_tcHorizonLimit`, `one_add_tcHorizonLimit_ne_zero`,
  `tcTheta1_horizon_limit_errata_counterexample`: horizon-scaling limits, strict lower bound `> 1`,
  and statement-discrepancy witness for terminal-cost preconditioners.
- `tendsto_one_add_trackOmegaPlus_stepSize`, `tendsto_one_add_trackOmegaMinus_stepSize`,
  `half_lt_re_trackStepSizeLimitPlus`, `trackStepSizeLimitPlus_ne_zero`,
  `half_lt_re_trackStepSizeLimitMinus`, `trackStepSizeLimitMinus_ne_zero`: time-step-scaling
  limits and `> 1 / 2` real-part lower bounds for tracking preconditioners.
- `tendsto_tcOmega1Zero_stepSize`, `tendsto_one_add_tcOmega1Zero_stepSize`,
  `one_lt_tcStepSizeLimit`, `tcStepSizeLimit_ne_zero`,
  `tcTheta1_stepSize_limit_errata_counterexample`: time-step-scaling limits, strict lower bound
  `> 1`, and statement-discrepancy witness for terminal-cost preconditioners.

## Source correspondence

Corresponds to `arXiv:2302.06406`:
- `src/scale/intro.tex` (`\label{sec:scale}`, line 7), `src/pd-track/anal.tex`,
  `src/pd-tc/anal.tex`:
  `trackModePhi`, `trackModePsi`, `tcModePsi`, `tcOmega1Zero`.
- `src/scale/hor.tex` (lines 38–50):
  `tendsto_one_add_trackOmegaPlus_horizon`, `tendsto_one_add_trackOmegaMinus_horizon`,
  `trackHorizonLimitPlus_ne_zero`, `trackHorizonLimitMinus_ne_zero`,
  `tendsto_tcOmega1Zero_horizon`, `tendsto_one_add_tcOmega1Zero_horizon`,
  `one_add_tcHorizonLimit_ne_zero`.
- `src/scale/tau.tex` (lines 38–51):
  `tendsto_one_add_trackOmegaPlus_stepSize`, `tendsto_one_add_trackOmegaMinus_stepSize`,
  `trackStepSizeLimitPlus_ne_zero`, `trackStepSizeLimitMinus_ne_zero`,
  `tendsto_one_add_tcOmega1Zero_stepSize`, `tcStepSizeLimit_ne_zero`.

## Formalization Notes

Two display formulas for the terminal-cost preconditioned eigenvalue `θ₁ = 1 + ω₁` in Section 4 of
`arXiv:2302.06406` contain statement discrepancies:
1. In `src/scale/hor.tex` (line 48), the horizon-scaling display writes `ψ / (1 - φ²)` for the
   limit of `θ₁`, omitting the additive `1 +` from `θ₁ = 1 + ω₁` (`src/pd-tc/anal.tex`, line 59):
   `lim_{α → 0} ω₁ = tcOmega1Zero L φ ψ` converges to `ψ / (1 - φ²)`, whereas `1 + tcOmega1Zero`
   converges to `1 + ψ / (1 - φ²)` (witnessed at `τ = 1`, `σ = 1`, `γ = 1` by
   `tcTheta1_horizon_limit_errata_counterexample`).
2. In `src/scale/tau.tex` (line 49), the time-step-scaling display writes
   `1 + (1 - exp(-2 σ T)) / (γ σ)` for the limit of `θ₁`, omitting the factor `2` in the
   denominator `2 γ σ` arising from `1 - φ² = 1 - (1 + τ σ)⁻² ~ 2 τ σ` as `τ = T / L → 0`: the
   exact limit is `1 + (1 - exp(-2 σ T)) / (2 γ σ)` (witnessed at `σ = 1`, `γ = 1`, `T = 1` by
   `tcTheta1_stepSize_limit_errata_counterexample`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2302_06406

/-! ### Section 1: Spatial-mode parameters and small-`α` terminal-cost eigenvalue -/

/-- Implicit-Euler spatial-mode time-stepping factor `φ = (1 + τ σ)⁻¹` associated with step size
`τ` and spatial eigenvalue `σ`. -/
noncomputable def trackModePhi (τ σ : ℝ) : ℝ :=
  (1 + τ * σ)⁻¹

/-- Definitional unfolding lemma for `trackModePhi`. -/
theorem trackModePhi_def (τ σ : ℝ) :
    trackModePhi τ σ = (1 + τ * σ)⁻¹ := by rfl

/-- For `0 < τ` and `0 < σ`, `0 < trackModePhi τ σ`. -/
theorem trackModePhi_pos {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    0 < trackModePhi τ σ := by
  rw [trackModePhi_def]
  exact inv_pos.mpr (by positivity)

/-- For `0 < τ` and `0 < σ`, `trackModePhi τ σ < 1`. -/
theorem trackModePhi_lt_one {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    trackModePhi τ σ < 1 := by
  rw [trackModePhi_def]
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-- For `0 < τ` and `0 < σ`, `trackModePhi τ σ ∈ Set.Ioo 0 1`. -/
theorem trackModePhi_mem_Ioo {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    trackModePhi τ σ ∈ Set.Ioo 0 1 :=
  ⟨trackModePhi_pos hτ hσ, trackModePhi_lt_one hτ hσ⟩

/-- Implicit-Euler tracking-objective spatial-mode coupling parameter
`ψ = (τ / √γ) * (1 + τ σ)⁻¹`. -/
noncomputable def trackModePsi (τ γ σ : ℝ) : ℝ :=
  (τ / Real.sqrt γ) * (1 + τ * σ)⁻¹

/-- Definitional unfolding lemma for `trackModePsi`. -/
theorem trackModePsi_def (τ γ σ : ℝ) :
    trackModePsi τ γ σ = (τ / Real.sqrt γ) * (1 + τ * σ)⁻¹ := by rfl

/-- Factorization `trackModePsi τ γ σ = (τ / √γ) * trackModePhi τ σ`. -/
theorem trackModePsi_eq_mul_trackModePhi (τ γ σ : ℝ) :
    trackModePsi τ γ σ = (τ / Real.sqrt γ) * trackModePhi τ σ := by rfl

/-- Positivity of `trackModePsi τ γ σ` for `0 < τ`, `0 < γ`, and `0 < σ`. -/
theorem trackModePsi_pos {τ γ σ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hσ : 0 < σ) :
    0 < trackModePsi τ γ σ := by
  rw [trackModePsi_eq_mul_trackModePhi]
  exact mul_pos (div_pos hτ (Real.sqrt_pos.mpr hγ)) (trackModePhi_pos hτ hσ)

/-- Implicit-Euler terminal-cost spatial-mode coupling parameter `ψ = (τ / γ) * (1 + τ σ)⁻¹`. -/
noncomputable def tcModePsi (τ γ σ : ℝ) : ℝ :=
  (τ / γ) * (1 + τ * σ)⁻¹

/-- Definitional unfolding lemma for `tcModePsi`. -/
theorem tcModePsi_def (τ γ σ : ℝ) :
    tcModePsi τ γ σ = (τ / γ) * (1 + τ * σ)⁻¹ := by rfl

/-- Factorization `tcModePsi τ γ σ = (τ / γ) * trackModePhi τ σ`. -/
theorem tcModePsi_eq_mul_trackModePhi (τ γ σ : ℝ) :
    tcModePsi τ γ σ = (τ / γ) * trackModePhi τ σ := by rfl

/-- Positivity of `tcModePsi τ γ σ` for `0 < τ`, `0 < γ`, and `0 < σ`. -/
theorem tcModePsi_pos {τ γ σ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hσ : 0 < σ) :
    0 < tcModePsi τ γ σ := by
  rw [tcModePsi_eq_mul_trackModePhi]
  exact mul_pos (div_pos hτ hγ) (trackModePhi_pos hτ hσ)

/-- Small-`α` limit `lim_{α → 0} ω₁ = ψ * (1 - φ ^ (2 * L)) / (1 - φ ^ 2)` of the active
perturbation eigenvalue in the terminal-cost ParaDiag preconditioner. -/
noncomputable def tcOmega1Zero (L : ℕ) (φ ψ : ℝ) : ℝ :=
  ψ * (1 - φ ^ (2 * L)) / (1 - φ ^ 2)

/-- Definitional unfolding lemma for `tcOmega1Zero`. -/
theorem tcOmega1Zero_def (L : ℕ) (φ ψ : ℝ) :
    tcOmega1Zero L φ ψ = ψ * (1 - φ ^ (2 * L)) / (1 - φ ^ 2) := by rfl

/-- At `α = 0`, the top-left entry of the reduced `2 × 2` terminal-cost perturbation block `tcMred`
equals `tcOmega1Zero L φ ψ`. -/
theorem tcMred_zero_zero_eq_tcOmega1Zero (L : ℕ) (φ ψ : ℝ) :
    tcMred L 0 φ ψ 0 0 = tcOmega1Zero L φ ψ := by
  rw [tcMred_zero_zero, tcOmega1Zero_def]
  ring

/-- As `α → 0`, the closed-form eigenvalue branch `tcEig₁ L α φ ψ` of `tcMred L α φ ψ` converges
to `tcOmega1Zero L φ ψ`. -/
theorem tendsto_tcEig₁_zero_tcOmega1Zero (L : ℕ) (φ ψ : ℝ) :
    Filter.Tendsto (fun α ↦ tcEig₁ L α φ ψ) (𝓝 0) (𝓝 ((tcOmega1Zero L φ ψ : ℝ) : ℂ)) := by
  rw [tcOmega1Zero_def]
  exact tendsto_tcEig₁_zero L φ ψ

/-- As `α → 0`, the preconditioned eigenvalue branch `1 + tcEig₁ L α φ ψ` converges to
`1 + tcOmega1Zero L φ ψ`. -/
theorem tendsto_one_add_tcEig₁_zero_tcOmega1Zero (L : ℕ) (φ ψ : ℝ) :
    Filter.Tendsto (fun α ↦ 1 + tcEig₁ L α φ ψ) (𝓝 0)
      (𝓝 (((1 + tcOmega1Zero L φ ψ : ℝ) : ℂ))) := by
  simpa only [Complex.ofReal_add, Complex.ofReal_one] using
    tendsto_const_nhds.add (tendsto_tcEig₁_zero_tcOmega1Zero L φ ψ)

/-! ### Section 2: Horizon scaling (`L → ∞`, fixed `τ > 0`, `T = τ L → ∞`) -/

private lemma tendsto_sub_one_atTop :
    Filter.Tendsto (fun L : ℕ ↦ L - 1) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun b ↦
    Filter.eventually_atTop.mpr ⟨b + 1, fun _ hL ↦ by omega⟩

private lemma tendsto_inv_one_sub_mul_pow_gt_one {α z : ℝ} (hα : α = 1 ∨ α = -1) (hz : 1 < z) :
    Filter.Tendsto (fun n : ℕ ↦ ((1 : ℂ) - (α : ℂ) * (z : ℂ) ^ n)⁻¹) Filter.atTop (𝓝 0) := by
  have hz_pos : 0 < z := by linarith
  have hinv_pos : 0 ≤ z⁻¹ := inv_nonneg.mpr hz_pos.le
  have hinv_lt : z⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (z⁻¹) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos hinv_lt
  have hα_ne : -α ≠ 0 := by rcases hα with rfl | rfl <;> norm_num
  have hden : Filter.Tendsto (fun n : ℕ ↦ (z⁻¹) ^ n - α) Filter.atTop (𝓝 (-α)) := by
    simpa only [zero_sub] using hpow.sub tendsto_const_nhds
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (1 - α * z ^ n)⁻¹) Filter.atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (1 - α * z ^ n)⁻¹) =
        fun n : ℕ ↦ (z⁻¹) ^ n / ((z⁻¹) ^ n - α) := by
      ext n
      have hfac : (z⁻¹) ^ n - α = (z⁻¹) ^ n * (1 - α * z ^ n) := by
        calc
          (z⁻¹) ^ n - α = (z⁻¹) ^ n - α * (z⁻¹ * z) ^ n := by
            rw [inv_mul_cancel₀ hz_pos.ne', one_pow, mul_one]
          _ = (z⁻¹) ^ n * (1 - α * z ^ n) := by rw [mul_pow]; ring
      rw [hfac, div_mul_eq_div_div, div_self (pow_ne_zero n (inv_ne_zero hz_pos.ne')), one_div]
    rw [heq, show (0 : ℝ) = 0 / (-α) by simp]
    exact hpow.div hden hα_ne
  have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
  rw [Complex.ofReal_zero] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast
  rfl

private lemma tendsto_inv_one_sub_mul_pow_lt_one (α : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((1 : ℂ) - (α : ℂ) * (z : ℂ) ^ n)⁻¹) Filter.atTop (𝓝 1) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ z ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1
  have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - α * z ^ n) Filter.atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (1 - α * z ^ n)⁻¹) Filter.atTop (𝓝 1) := by
    simpa only [inv_one] using hden.inv₀ one_ne_zero
  have hcomp := (Complex.continuous_ofReal.tendsto 1).comp hreal
  rw [Complex.ofReal_one] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast
  rfl

/-- As the matrix block size `Lhat → ∞` with fixed `(φ, ψ)` (`0 < φ < 1`) and `α ∈ {1, -1}`, the
first tracking perturbation eigenvalue `trackOmegaPlus Lhat α φ ψ` converges to
`((z₂ - φ) + ψ i) / (z₁ - z₂)`. -/
theorem tendsto_trackOmegaPlus_horizon_nat {α φ : ℝ} (hα : α = 1 ∨ α = -1)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun Lhat : ℕ ↦ trackOmegaPlus Lhat α φ ψ) Filter.atTop
      (𝓝 (((trackZ₂ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) := by
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hzdiff : (z₁ : ℂ) - (z₂ : ℂ) ≠ 0 := by
    exact_mod_cast (show z₁ - z₂ ≠ 0 by linarith)
  have hzdiff' : (z₂ : ℂ) - (z₁ : ℂ) ≠ 0 := by
    exact_mod_cast (show z₂ - z₁ ≠ 0 by linarith)
  have h1 := tendsto_inv_one_sub_mul_pow_gt_one hα hz1_gt_1
  have h2 := tendsto_inv_one_sub_mul_pow_lt_one α hz2_pos.le hz2_lt_1
  have hlim_eq :
      (1 / ((z₂ : ℂ) - z₁)) *
          (((z₁ : ℂ) - φ + ψ * Complex.I) * 0 - ((z₂ : ℂ) - φ + ψ * Complex.I) * 1) =
        ((z₂ : ℂ) - φ + ψ * Complex.I) / ((z₁ : ℂ) - z₂) := by
    field_simp [hzdiff, hzdiff']
    ring
  rw [← hlim_eq]
  simp only [trackOmegaPlus_def, div_eq_mul_inv]
  exact tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.mul h2))

/-- As the matrix block size `Lhat → ∞` with fixed `(φ, ψ)` (`0 < φ < 1`) and `α ∈ {1, -1}`, the
second tracking perturbation eigenvalue `trackOmegaMinus Lhat α φ ψ` converges to
`((z₂ - φ) - ψ i) / (z₁ - z₂)`. -/
theorem tendsto_trackOmegaMinus_horizon_nat {α φ : ℝ} (hα : α = 1 ∨ α = -1)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun Lhat : ℕ ↦ trackOmegaMinus Lhat α φ ψ) Filter.atTop
      (𝓝 (((trackZ₂ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) := by
  obtain ⟨hz2_pos, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set z₁ := trackZ₁ φ ψ
  set z₂ := trackZ₂ φ ψ
  have hzdiff : (z₁ : ℂ) - (z₂ : ℂ) ≠ 0 := by
    exact_mod_cast (show z₁ - z₂ ≠ 0 by linarith)
  have hzdiff' : (z₂ : ℂ) - (z₁ : ℂ) ≠ 0 := by
    exact_mod_cast (show z₂ - z₁ ≠ 0 by linarith)
  have h1 := tendsto_inv_one_sub_mul_pow_gt_one hα hz1_gt_1
  have h2 := tendsto_inv_one_sub_mul_pow_lt_one α hz2_pos.le hz2_lt_1
  have hlim_eq :
      (1 / ((z₂ : ℂ) - z₁)) *
          (((z₁ : ℂ) - φ - ψ * Complex.I) * 0 - ((z₂ : ℂ) - φ - ψ * Complex.I) * 1) =
        ((z₂ : ℂ) - φ - ψ * Complex.I) / ((z₁ : ℂ) - z₂) := by
    field_simp [hzdiff, hzdiff']
    ring
  rw [← hlim_eq]
  simp only [trackOmegaMinus_def, div_eq_mul_inv]
  exact tendsto_const_nhds.mul
    ((tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.mul h2))

/-- Horizon-scaling limit (indexed directly by `Lhat : ℕ`) of the first preconditioned tracking
eigenvalue `1 + trackOmegaPlus Lhat α φ ψ` for `α ∈ {1, -1}` and `0 < φ < 1`. -/
theorem tendsto_one_add_trackOmegaPlus_horizon_nat {α φ : ℝ} (hα : α = 1 ∨ α = -1)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun Lhat : ℕ ↦ 1 + trackOmegaPlus Lhat α φ ψ) Filter.atTop
      (𝓝 (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) := by
  obtain ⟨_, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  have hzdiff : (trackZ₁ φ ψ : ℂ) - (trackZ₂ φ ψ : ℂ) ≠ 0 := by
    exact_mod_cast (show trackZ₁ φ ψ - trackZ₂ φ ψ ≠ 0 by linarith)
  have hadd :
      (1 : ℂ) + ((trackZ₂ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) =
        ((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) := by
    field_simp [hzdiff]
    ring
  rw [← hadd]
  exact tendsto_const_nhds.add (tendsto_trackOmegaPlus_horizon_nat hα hφ0 hφ1 ψ)

/-- Horizon-scaling limit (indexed directly by `Lhat : ℕ`) of the second preconditioned tracking
eigenvalue `1 + trackOmegaMinus Lhat α φ ψ` for `α ∈ {1, -1}` and `0 < φ < 1`. -/
theorem tendsto_one_add_trackOmegaMinus_horizon_nat {α φ : ℝ} (hα : α = 1 ∨ α = -1)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun Lhat : ℕ ↦ 1 + trackOmegaMinus Lhat α φ ψ) Filter.atTop
      (𝓝 (((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) := by
  obtain ⟨_, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  have hzdiff : (trackZ₁ φ ψ : ℂ) - (trackZ₂ φ ψ : ℂ) ≠ 0 := by
    exact_mod_cast (show trackZ₁ φ ψ - trackZ₂ φ ψ ≠ 0 by linarith)
  have hadd :
      (1 : ℂ) + ((trackZ₂ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) =
        ((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) := by
    field_simp [hzdiff]
    ring
  rw [← hadd]
  exact tendsto_const_nhds.add (tendsto_trackOmegaMinus_horizon_nat hα hφ0 hφ1 ψ)

/-- Horizon-scaling limit as `L → ∞` (`Lhat = L - 1`) of the first preconditioned tracking
eigenvalue `1 + trackOmegaPlus (L - 1) α φ ψ` for `α ∈ {1, -1}` and `0 < φ < 1`. -/
theorem tendsto_one_add_trackOmegaPlus_horizon {α φ : ℝ} (hα : α = 1 ∨ α = -1)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ 1 + trackOmegaPlus (L - 1) α φ ψ) Filter.atTop
      (𝓝 (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) :=
  (tendsto_one_add_trackOmegaPlus_horizon_nat hα hφ0 hφ1 ψ).comp tendsto_sub_one_atTop

/-- Horizon-scaling limit as `L → ∞` (`Lhat = L - 1`) of the second preconditioned tracking
eigenvalue `1 + trackOmegaMinus (L - 1) α φ ψ` for `α ∈ {1, -1}` and `0 < φ < 1`. -/
theorem tendsto_one_add_trackOmegaMinus_horizon {α φ : ℝ} (hα : α = 1 ∨ α = -1)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ 1 + trackOmegaMinus (L - 1) α φ ψ) Filter.atTop
      (𝓝 (((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) :=
  (tendsto_one_add_trackOmegaMinus_horizon_nat hα hφ0 hφ1 ψ).comp tendsto_sub_one_atTop

/-- When `0 < φ < 1`, the horizon-scaling limit `((z₁ - φ) + ψ i) / (z₁ - z₂)` of the first
tracking preconditioned eigenvalue has strictly positive real part. -/
theorem trackHorizonLimitPlus_re_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    0 < (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)).re := by
  obtain ⟨_, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set d : ℝ := trackZ₁ φ ψ - trackZ₂ φ ψ
  have hd_pos : 0 < d := by linarith
  have hrew : (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)) =
      (((trackZ₁ φ ψ - φ) / d : ℝ) : ℂ) + ((ψ / d : ℝ) : ℂ) * Complex.I := by
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hsub : (trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ = (d : ℂ) := by push_cast [d]; ring
    rw [hsub]
    push_cast
    field_simp [hdC]
  rw [hrew]
  have hre : ((((trackZ₁ φ ψ - φ) / d : ℝ) : ℂ) + ((ψ / d : ℝ) : ℂ) * Complex.I).re =
      (trackZ₁ φ ψ - φ) / d := by simp
  rw [hre]
  exact div_pos (by linarith) hd_pos

/-- When `0 < φ < 1`, the horizon-scaling limit `((z₁ - φ) + ψ i) / (z₁ - z₂)` of the first
tracking preconditioned eigenvalue is nonzero. -/
theorem trackHorizonLimitPlus_ne_zero {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    ((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) ≠ 0 := by
  intro h0
  have hpos := trackHorizonLimitPlus_re_pos hφ0 hφ1 ψ
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- When `0 < φ < 1`, the horizon-scaling limit `((z₁ - φ) - ψ i) / (z₁ - z₂)` of the second
tracking preconditioned eigenvalue has strictly positive real part. -/
theorem trackHorizonLimitMinus_re_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    0 < (((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)).re := by
  have h := trackHorizonLimitPlus_re_pos hφ0 hφ1 (-ψ)
  have hz1 : trackZ₁ φ (-ψ) = trackZ₁ φ ψ := by simp [trackZ₁_def]
  have hz2 : trackZ₂ φ (-ψ) = trackZ₂ φ ψ := by simp [trackZ₂_def]
  rw [hz1, hz2] at h
  convert h using 2
  push_cast
  ring

/-- When `0 < φ < 1`, the horizon-scaling limit `((z₁ - φ) - ψ i) / (z₁ - z₂)` of the second
tracking preconditioned eigenvalue is nonzero. -/
theorem trackHorizonLimitMinus_ne_zero {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    ((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) ≠ 0 := by
  intro h0
  have hpos := trackHorizonLimitMinus_re_pos hφ0 hφ1 ψ
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Dissipative implicit-Euler specialization of `tendsto_one_add_trackOmegaPlus_horizon` for fixed
`0 < τ`, `0 < γ`, and `0 < σ` as `L → ∞` (`T = τ L → ∞`), with strictly positive imaginary part
and nonvanishing limit. -/
theorem tendsto_one_add_trackOmegaPlus_mode_horizon {τ γ σ α : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hσ : 0 < σ) (hα : α = 1 ∨ α = -1) :
    let φ := trackModePhi τ σ
    let ψ := trackModePsi τ γ σ
    Filter.Tendsto (fun L : ℕ ↦ 1 + trackOmegaPlus (L - 1) α φ ψ) Filter.atTop
      (𝓝 (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) ∧
      0 < (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)).im ∧
      ((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) ≠ 0 := by
  intro φ ψ
  have hφ0 := trackModePhi_pos hτ hσ
  have hφ1 := trackModePhi_lt_one hτ hσ
  have hψ := trackModePsi_pos hτ hγ hσ
  obtain ⟨_, hz2_lt_1, hz1_gt_1⟩ := trackZ_bounds_of_mem_Ioo hφ0 hφ1 ψ
  set d : ℝ := trackZ₁ φ ψ - trackZ₂ φ ψ
  have hd_pos : 0 < d := by linarith
  have him : (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)).im =
      ψ / d := by
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hsub : (trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ = (d : ℂ) := by push_cast [d]; ring
    have hrew : (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / (d : ℂ)) =
        (((trackZ₁ φ ψ - φ) / d : ℝ) : ℂ) + ((ψ / d : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [hdC]
    rw [hsub, hrew]
    simp
  exact ⟨tendsto_one_add_trackOmegaPlus_horizon hα hφ0 hφ1 ψ,
    him ▸ div_pos hψ hd_pos,
    trackHorizonLimitPlus_ne_zero hφ0 hφ1 ψ⟩

/-- Dissipative implicit-Euler specialization of `tendsto_one_add_trackOmegaMinus_horizon` for
fixed `0 < τ`, `0 < γ`, and `0 < σ` as `L → ∞` (`T = τ L → ∞`), with strictly negative imaginary
part and nonvanishing limit. -/
theorem tendsto_one_add_trackOmegaMinus_mode_horizon {τ γ σ α : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hσ : 0 < σ) (hα : α = 1 ∨ α = -1) :
    let φ := trackModePhi τ σ
    let ψ := trackModePsi τ γ σ
    Filter.Tendsto (fun L : ℕ ↦ 1 + trackOmegaMinus (L - 1) α φ ψ) Filter.atTop
      (𝓝 (((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ))) ∧
      (((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)).im < 0 ∧
      ((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ) ≠ 0 := by
  intro φ ψ
  have hφ0 := trackModePhi_pos hτ hσ
  have hφ1 := trackModePhi_lt_one hτ hσ
  obtain ⟨_, him_pos, _⟩ := tendsto_one_add_trackOmegaPlus_mode_horizon hτ hγ hσ hα
  have hstar :
      (((trackZ₁ φ ψ : ℂ) - φ - ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)) =
        star (((trackZ₁ φ ψ : ℂ) - φ + ψ * Complex.I) / ((trackZ₁ φ ψ : ℂ) - trackZ₂ φ ψ)) := by
    simp only [star_div₀, star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  refine ⟨tendsto_one_add_trackOmegaMinus_horizon hα hφ0 hφ1 ψ, ?_,
    trackHorizonLimitMinus_ne_zero hφ0 hφ1 ψ⟩
  rw [hstar, Complex.star_def, Complex.conj_im]
  exact neg_lt_zero.mpr him_pos

/-- Horizon-scaling limit of the small-`α` terminal-cost perturbation eigenvalue
`tcOmega1Zero L φ ψ` as `L → ∞` for `0 < φ < 1`: `tcOmega1Zero L φ ψ → ψ / (1 - φ²)`. -/
theorem tendsto_tcOmega1Zero_horizon {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ tcOmega1Zero L φ ψ) Filter.atTop (𝓝 (ψ / (1 - φ ^ 2))) := by
  have hφ2_nonneg : 0 ≤ φ ^ 2 := sq_nonneg φ
  have hφ2_lt_1 : φ ^ 2 < 1 := by nlinarith
  have hpow : Filter.Tendsto (fun L : ℕ ↦ (φ ^ 2) ^ L) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hφ2_nonneg hφ2_lt_1
  have heq : (fun L : ℕ ↦ tcOmega1Zero L φ ψ) =
      fun L : ℕ ↦ ψ * (1 - (φ ^ 2) ^ L) / (1 - φ ^ 2) := by
    ext L
    rw [tcOmega1Zero_def, pow_mul]
  rw [heq]
  have hsub : Filter.Tendsto (fun L : ℕ ↦ (1 : ℝ) - (φ ^ 2) ^ L) Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hnum : Filter.Tendsto (fun L : ℕ ↦ ψ * (1 - (φ ^ 2) ^ L)) Filter.atTop (𝓝 ψ) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := ψ)).mul hsub
  exact hnum.div_const (1 - φ ^ 2)

/-- Horizon-scaling limit of the small-`α` terminal-cost preconditioned eigenvalue
`1 + tcOmega1Zero L φ ψ` as `L → ∞` for `0 < φ < 1`:
`1 + tcOmega1Zero L φ ψ → 1 + ψ / (1 - φ²)`. -/
theorem tendsto_one_add_tcOmega1Zero_horizon {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ψ : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ 1 + tcOmega1Zero L φ ψ) Filter.atTop
      (𝓝 (1 + ψ / (1 - φ ^ 2))) :=
  tendsto_const_nhds.add (tendsto_tcOmega1Zero_horizon hφ0 hφ1 ψ)

/-- For `0 < φ < 1` and `0 < ψ`, the horizon-scaling limit `1 + ψ / (1 - φ²)` of the terminal-cost
preconditioned eigenvalue is strictly greater than `1`. -/
theorem one_lt_one_add_tcHorizonLimit {φ ψ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hψ : 0 < ψ) :
    1 < 1 + ψ / (1 - φ ^ 2) := by
  have hden : 0 < 1 - φ ^ 2 := by nlinarith
  linarith [div_pos hψ hden]

/-- For `0 < φ < 1` and `0 < ψ`, the horizon-scaling limit `1 + ψ / (1 - φ²)` of the terminal-cost
preconditioned eigenvalue is nonzero. -/
theorem one_add_tcHorizonLimit_ne_zero {φ ψ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hψ : 0 < ψ) :
    1 + ψ / (1 - φ ^ 2) ≠ 0 := by
  linarith [one_lt_one_add_tcHorizonLimit hφ0 hφ1 hψ]

/-- Dissipative implicit-Euler specialization of `tendsto_tcOmega1Zero_horizon` for fixed `0 < τ`,
`0 < γ`, and `0 < σ` as `L → ∞` (`T = τ L → ∞`). -/
theorem tendsto_tcOmega1Zero_mode_horizon {τ γ σ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hσ : 0 < σ) :
    let φ := trackModePhi τ σ
    let ψ := tcModePsi τ γ σ
    Filter.Tendsto (fun L : ℕ ↦ tcOmega1Zero L φ ψ) Filter.atTop (𝓝 (ψ / (1 - φ ^ 2))) ∧
      0 < ψ / (1 - φ ^ 2) := by
  refine ⟨tendsto_tcOmega1Zero_horizon (trackModePhi_pos hτ hσ) (trackModePhi_lt_one hτ hσ) _, ?_⟩
  have hφ0 := trackModePhi_pos hτ hσ
  have hφ1 := trackModePhi_lt_one hτ hσ
  exact div_pos (tcModePsi_pos hτ hγ hσ) (by nlinarith)

/-- Dissipative implicit-Euler specialization of `tendsto_one_add_tcOmega1Zero_horizon` for fixed
`0 < τ`, `0 < γ`, and `0 < σ` as `L → ∞` (`T = τ L → ∞`), together with `1 < 1 + ψ / (1 - φ²)` and
nonvanishing. -/
theorem tendsto_one_add_tcOmega1Zero_mode_horizon {τ γ σ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hσ : 0 < σ) :
    let φ := trackModePhi τ σ
    let ψ := tcModePsi τ γ σ
    Filter.Tendsto (fun L : ℕ ↦ 1 + tcOmega1Zero L φ ψ) Filter.atTop
      (𝓝 (1 + ψ / (1 - φ ^ 2))) ∧
      1 < 1 + ψ / (1 - φ ^ 2) ∧ 1 + ψ / (1 - φ ^ 2) ≠ 0 := by
  have hφ0 := trackModePhi_pos hτ hσ
  have hφ1 := trackModePhi_lt_one hτ hσ
  have hψ := tcModePsi_pos hτ hγ hσ
  exact ⟨tendsto_one_add_tcOmega1Zero_horizon hφ0 hφ1 _,
    one_lt_one_add_tcHorizonLimit hφ0 hφ1 hψ,
    one_add_tcHorizonLimit_ne_zero hφ0 hφ1 hψ⟩

/-- Concrete dissipative witness (`τ = 1`, `σ = 1`, `γ = 1`) showing that the small-`α`
terminal-cost preconditioned eigenvalue `θ₁ = 1 + tcOmega1Zero L φ ψ` does not converge to
`ψ / (1 - φ²)` as `L → ∞` when the additive `1 +` term is omitted. -/
theorem tcTheta1_horizon_limit_errata_counterexample :
    let τ : ℝ := 1
    let σ : ℝ := 1
    let γ : ℝ := 1
    let φ : ℝ := trackModePhi τ σ
    let ψ : ℝ := tcModePsi τ γ σ
    0 < τ ∧ 0 < σ ∧ 0 < γ ∧
      ¬ Filter.Tendsto (fun L : ℕ ↦ 1 + tcOmega1Zero L φ ψ) Filter.atTop
          (𝓝 (ψ / (1 - φ ^ 2))) := by
  dsimp only
  have hτ : (0 : ℝ) < 1 := by norm_num
  have htrue := tendsto_one_add_tcOmega1Zero_horizon (trackModePhi_pos hτ hτ)
    (trackModePhi_lt_one hτ hτ) (tcModePsi 1 1 1)
  refine ⟨hτ, hτ, hτ, fun hfalse ↦ ?_⟩
  have heq := tendsto_nhds_unique htrue hfalse
  linarith

/-! ### Section 3: Time-step scaling (`L → ∞`, fixed `T > 0`, `τ(L) = T / L → 0`) -/

private noncomputable def trackStepRate (γ σ : ℝ) : ℝ :=
  Real.sqrt (γ * σ ^ 2 + 1) / Real.sqrt γ

private lemma trackStepRate_pos {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) :
    0 < trackStepRate γ σ :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hγ)

private lemma trackStepRate_sq {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) :
    trackStepRate γ σ ^ 2 = σ ^ 2 + 1 / γ := by
  rw [trackStepRate, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ.le]
  field_simp [hγ.ne']

private noncomputable def trackStepCoeffPlus (γ σ t : ℝ) : ℝ :=
  let μ := trackStepRate γ σ
  (t * μ ^ 2 + μ * Real.sqrt (4 + 4 * t * σ + t ^ 2 * μ ^ 2)) / (2 * (1 + t * σ))

private noncomputable def trackStepCoeffMinus (γ σ t : ℝ) : ℝ :=
  let μ := trackStepRate γ σ
  (t * μ ^ 2 - μ * Real.sqrt (4 + 4 * t * σ + t ^ 2 * μ ^ 2)) / (2 * (1 + t * σ))

private lemma trackZ_step_expansion {γ σ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 < t) :
    let φ := trackModePhi t σ
    let ψ := trackModePsi t γ σ
    trackZ₁ φ ψ = 1 + t * trackStepCoeffPlus γ σ t ∧
      trackZ₂ φ ψ = 1 + t * trackStepCoeffMinus γ σ t := by
  intro φ ψ
  set μ := trackStepRate γ σ
  have hμ_pos : 0 < μ := trackStepRate_pos hγ σ
  have hμ_sq : μ ^ 2 = σ ^ 2 + 1 / γ := trackStepRate_sq hγ σ
  have hd : 0 < 1 + t * σ := by positivity
  have hφ_eq : φ = (1 + t * σ)⁻¹ := rfl
  have hψ_eq : ψ = (t / Real.sqrt γ) * (1 + t * σ)⁻¹ := rfl
  have hsum_sq : (1 + φ ^ 2 + ψ ^ 2) * (1 + t * σ) ^ 2 = 2 + 2 * t * σ + t ^ 2 * μ ^ 2 := by
    rw [hφ_eq, hψ_eq, hμ_sq]
    have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hsqrtγ_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    field_simp [hd.ne', hsqrtγ_ne, hγ.ne']
    rw [hsqγ]
    ring
  have hdisc : ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) * (1 + t * σ) ^ 4 =
      (t * μ) ^ 2 * (4 + 4 * t * σ + t ^ 2 * μ ^ 2) := by
    have h1 : ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) * (1 + t * σ) ^ 4 =
        ((1 + φ ^ 2 + ψ ^ 2) * (1 + t * σ) ^ 2) ^ 2 -
          4 * (φ * (1 + t * σ)) ^ 2 * (1 + t * σ) ^ 2 := by
      ring
    have hφd : φ * (1 + t * σ) = 1 := inv_mul_cancel₀ hd.ne'
    rw [h1, hsum_sq, hφd, one_pow, mul_one]
    ring
  have hdisc_div : (1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2 =
      ((t * μ) / (1 + t * σ) ^ 2) ^ 2 * (4 + 4 * t * σ + t ^ 2 * μ ^ 2) := by
    have hd4 : (1 + t * σ) ^ 4 ≠ 0 := pow_ne_zero 4 hd.ne'
    rw [div_pow, div_mul_eq_mul_div, ← pow_mul, show 2 * 2 = 4 by rfl, eq_div_iff hd4, hdisc]
  have hsqrt : Real.sqrt ((1 + φ ^ 2 + ψ ^ 2) ^ 2 - 4 * φ ^ 2) =
      (t * μ / (1 + t * σ) ^ 2) * Real.sqrt (4 + 4 * t * σ + t ^ 2 * μ ^ 2) := by
    rw [hdisc_div, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hA : 1 + φ ^ 2 + ψ ^ 2 = (2 + 2 * t * σ + t ^ 2 * μ ^ 2) / (1 + t * σ) ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hd.ne')).mpr hsum_sq
  constructor
  · rw [trackZ₁_def, hsqrt, hA, hφ_eq, trackStepCoeffPlus]
    field_simp [hd.ne']
    ring
  · rw [trackZ₂_def, hsqrt, hA, hφ_eq, trackStepCoeffMinus]
    field_simp [hd.ne']
    ring

private lemma continuousAt_trackStepCoeffPlus (γ σ : ℝ) :
    ContinuousAt (trackStepCoeffPlus γ σ) 0 := by
  unfold trackStepCoeffPlus
  dsimp only
  have hd : ContinuousAt (fun t : ℝ ↦ 2 * (1 + t * σ)) 0 := by fun_prop
  have hd0 : (2 * (1 + (0 : ℝ) * σ)) ≠ 0 := by norm_num
  have hnum : ContinuousAt (fun t : ℝ ↦
      t * trackStepRate γ σ ^ 2 +
        trackStepRate γ σ * Real.sqrt (4 + 4 * t * σ + t ^ 2 * trackStepRate γ σ ^ 2)) 0 := by
    fun_prop
  exact hnum.div hd hd0

private lemma continuousAt_trackStepCoeffMinus (γ σ : ℝ) :
    ContinuousAt (trackStepCoeffMinus γ σ) 0 := by
  unfold trackStepCoeffMinus
  dsimp only
  have hd : ContinuousAt (fun t : ℝ ↦ 2 * (1 + t * σ)) 0 := by fun_prop
  have hd0 : (2 * (1 + (0 : ℝ) * σ)) ≠ 0 := by norm_num
  have hnum : ContinuousAt (fun t : ℝ ↦
      t * trackStepRate γ σ ^ 2 -
        trackStepRate γ σ * Real.sqrt (4 + 4 * t * σ + t ^ 2 * trackStepRate γ σ ^ 2)) 0 := by
    fun_prop
  exact hnum.div hd hd0

private lemma trackStepCoeffPlus_zero (γ σ : ℝ) :
    trackStepCoeffPlus γ σ 0 = trackStepRate γ σ := by
  rw [trackStepCoeffPlus]
  have h4 : Real.sqrt (4 + 4 * (0 : ℝ) * σ + (0 : ℝ) ^ 2 * trackStepRate γ σ ^ 2) = 2 := by
    rw [show (4 : ℝ) + 4 * 0 * σ + 0 ^ 2 * trackStepRate γ σ ^ 2 = 2 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  rw [h4]
  ring

private lemma trackStepCoeffMinus_zero (γ σ : ℝ) :
    trackStepCoeffMinus γ σ 0 = -trackStepRate γ σ := by
  rw [trackStepCoeffMinus]
  have h4 : Real.sqrt (4 + 4 * (0 : ℝ) * σ + (0 : ℝ) ^ 2 * trackStepRate γ σ ^ 2) = 2 := by
    rw [show (4 : ℝ) + 4 * 0 * σ + 0 ^ 2 * trackStepRate γ σ ^ 2 = 2 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  rw [h4]
  ring

private lemma tendsto_log_one_add_div_self :
    Filter.Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.log 1⁻¹ 1 := Real.hasDerivAt_log one_ne_zero
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
  simpa only [Real.log_one, sub_zero, smul_eq_mul, inv_one, div_eq_inv_mul] using hsl

private lemma tendsto_sub_one_div_self_atTop :
    Filter.Tendsto (fun L : ℕ ↦ ((L - 1 : ℕ) : ℝ) / (L : ℝ)) Filter.atTop (𝓝 1) := by
  have h0 : Filter.Tendsto (fun L : ℕ ↦ (1 : ℝ) - 1 / (L : ℝ)) Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub hL, Nat.cast_one, sub_div, div_self hL_pos.ne']

private lemma tendsto_trackZ_pow_stepSize {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T) :
    let τ : ℕ → ℝ := fun L ↦ T / (L : ℝ)
    let φ : ℕ → ℝ := fun L ↦ trackModePhi (τ L) σ
    let ψ : ℕ → ℝ := fun L ↦ trackModePsi (τ L) γ σ
    let μ := trackStepRate γ σ
    Filter.Tendsto (fun L : ℕ ↦ trackZ₁ (φ L) (ψ L) ^ (L - 1)) Filter.atTop
        (𝓝 (Real.exp (T * μ))) ∧
      Filter.Tendsto (fun L : ℕ ↦ trackZ₂ (φ L) (ψ L) ^ (L - 1)) Filter.atTop
        (𝓝 (Real.exp (-(T * μ)))) := by
  intro τ φ ψ μ
  have hμ_pos : 0 < μ := trackStepRate_pos hγ σ
  have hτ_lim : Filter.Tendsto τ Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat T
  have hc_lim : Filter.Tendsto (fun L : ℕ ↦ trackStepCoeffPlus γ σ (τ L)) Filter.atTop (𝓝 μ) := by
    rw [show μ = trackStepCoeffPlus γ σ 0 from (trackStepCoeffPlus_zero γ σ).symm]
    exact (continuousAt_trackStepCoeffPlus γ σ).tendsto.comp hτ_lim
  set u : ℕ → ℝ := fun L ↦ τ L * trackStepCoeffPlus γ σ (τ L)
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using hτ_lim.mul hc_lim
  have hu_pos : ∀ {L : ℕ}, 1 ≤ L → 0 < u L := by
    intro L hL
    have ht : 0 < τ L := div_pos hT (Nat.cast_pos.mpr (by omega))
    have hc : 0 < trackStepCoeffPlus γ σ (τ L) := by
      rw [trackStepCoeffPlus]
      have hrad : 0 < Real.sqrt (4 + 4 * τ L * σ + τ L ^ 2 * μ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      exact div_pos (by positivity) (by positivity)
    exact mul_pos ht hc
  have hu_nhds : Filter.Tendsto u Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hu_lim, Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ (hu_pos hL).ne'⟩⟩
  have hlog_ratio : Filter.Tendsto (fun L : ℕ ↦ Real.log (1 + u L) / u L) Filter.atTop (𝓝 1) :=
    tendsto_log_one_add_div_self.comp hu_nhds
  have hlog_prod : Filter.Tendsto
      (fun L : ℕ ↦ (((L - 1 : ℕ) : ℝ) / (L : ℝ)) * T * trackStepCoeffPlus γ σ (τ L) *
        (Real.log (1 + u L) / u L)) Filter.atTop (𝓝 (T * μ)) := by
    have h1 : Filter.Tendsto
        (fun L : ℕ ↦ (((L - 1 : ℕ) : ℝ) / (L : ℝ)) * T * trackStepCoeffPlus γ σ (τ L))
        Filter.atTop (𝓝 (T * μ)) := by
      simpa only [one_mul] using
        (tendsto_sub_one_div_self_atTop.mul (tendsto_const_nhds (x := T))).mul hc_lim
    simpa only [mul_one] using h1.mul hlog_ratio
  have hz1_pow : Filter.Tendsto (fun L : ℕ ↦ trackZ₁ (φ L) (ψ L) ^ (L - 1)) Filter.atTop
      (𝓝 (Real.exp (T * μ))) := by
    have hexp := (Real.continuous_exp.tendsto (T * μ)).comp hlog_prod
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    dsimp only [Function.comp_apply]
    have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have ht : 0 < τ L := div_pos hT (Nat.cast_pos.mpr (by omega))
    have hu_ne : u L ≠ 0 := (hu_pos hL).ne'
    have hz1_eq : trackZ₁ (φ L) (ψ L) = 1 + u L := (trackZ_step_expansion hγ hσ ht).1
    have hz1_pos : 0 < 1 + u L := by linarith [hu_pos hL]
    have harg : (((L - 1 : ℕ) : ℝ) / (L : ℝ)) * T * trackStepCoeffPlus γ σ (τ L) *
        (Real.log (1 + u L) / u L) = ((L - 1 : ℕ) : ℝ) * Real.log (1 + u L) := by
      have hu_def : T * trackStepCoeffPlus γ σ (τ L) = (L : ℝ) * u L := by
        dsimp only [u, τ]
        field_simp [hL_ne]
      rw [mul_assoc (((L - 1 : ℕ) : ℝ) / (L : ℝ)), hu_def]
      field_simp [hL_ne, hu_ne]
    rw [harg, hz1_eq, ← Real.rpow_natCast (1 + u L) (L - 1), Real.rpow_def_of_pos hz1_pos,
      mul_comm]
  refine ⟨hz1_pow, ?_⟩
  have hz2_inv : Filter.Tendsto (fun L : ℕ ↦ (trackZ₁ (φ L) (ψ L) ^ (L - 1))⁻¹) Filter.atTop
      (𝓝 (Real.exp (-(T * μ)))) := by
    rw [Real.exp_neg]
    exact hz1_pow.inv₀ (Real.exp_ne_zero _)
  refine hz2_inv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have ht : 0 < τ L := div_pos hT (Nat.cast_pos.mpr (by omega))
  have hφ_ne : φ L ≠ 0 := (trackModePhi_pos ht hσ).ne'
  have hmul : trackZ₁ (φ L) (ψ L) ^ (L - 1) * trackZ₂ (φ L) (ψ L) ^ (L - 1) = 1 := by
    rw [← mul_pow, trackZ₁_mul_trackZ₂ hφ_ne (ψ L), one_pow]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

private lemma tanh_half_rpow_neg_alpha_eq {x α : ℝ} (hx : 0 < x) (hα : α = 1 ∨ α = -1) :
    let E := Real.exp x
    1 / (1 - α * E) + 1 / (1 - α * E⁻¹) = 1 ∧
      1 / (1 - α * E) - 1 / (1 - α * E⁻¹) = -(Real.tanh (x / 2) ^ (-α)) := by
  intro E
  have hE_gt_1 : 1 < E := Real.one_lt_exp_iff.mpr hx
  have hE_pos : 0 < E := by linarith
  have htanh : Real.tanh (x / 2) = (E - 1) / (E + 1) := by
    rw [Real.tanh_eq, Real.exp_neg]
    set e := Real.exp (x / 2)
    have he_pos : 0 < e := Real.exp_pos _
    have he2 : e ^ 2 = E := by
      dsimp only [e, E]
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [← he2]
    field_simp [he_pos.ne']
  rcases hα with rfl | rfl
  · simp only [one_mul]
    have hd1 : 1 - E ≠ 0 := by linarith
    have hd2 : 1 - E⁻¹ ≠ 0 := by
      have : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE_gt_1
      linarith
    constructor
    · field_simp [hd1, hd2, hE_pos.ne']
      ring
    · rw [htanh, Real.rpow_neg_one, inv_div]
      have hEm1 : E - 1 ≠ 0 := by linarith
      field_simp [hd1, hd2, hE_pos.ne', hEm1]
      ring
  · rw [show 1 - (-1 : ℝ) * E = 1 + E by ring, show 1 - (-1 : ℝ) * E⁻¹ = 1 + E⁻¹ by ring]
    have hd1 : 1 + E ≠ 0 := by linarith
    have hd2 : 1 + E⁻¹ ≠ 0 := by positivity
    constructor
    · field_simp [hd1, hd2, hE_pos.ne']
      ring
    · rw [neg_neg, Real.rpow_one, htanh]
      have hEp1 : E + 1 ≠ 0 := by linarith
      field_simp [hd1, hd2, hE_pos.ne', hEp1]
      ring

private lemma re_im_one_add_trackOmegaPlus_step_eq {γ σ t : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (ht : 0 < t) (n : ℕ) (α : ℝ) :
    let φ := (1 + t * σ)⁻¹
    let ψ := (t / Real.sqrt γ) * φ
    let cPlus := trackStepCoeffPlus γ σ t
    let cMinus := trackStepCoeffMinus γ σ t
    (1 + trackOmegaPlus n α φ ψ).re =
      1 + (1 / (cMinus - cPlus)) *
        ((cPlus + σ * φ) / (1 - α * trackZ₁ φ ψ ^ n) -
          (cMinus + σ * φ) / (1 - α * trackZ₂ φ ψ ^ n)) ∧
      (1 + trackOmegaPlus n α φ ψ).im =
        (1 / (cMinus - cPlus)) *
          ((φ / Real.sqrt γ) / (1 - α * trackZ₁ φ ψ ^ n) -
            (φ / Real.sqrt γ) / (1 - α * trackZ₂ φ ψ ^ n)) := by
  intro φ ψ cPlus cMinus
  obtain ⟨hz1_eq, hz2_eq⟩ := trackZ_step_expansion hγ hσ ht
  change trackZ₁ φ ψ = 1 + t * cPlus at hz1_eq
  change trackZ₂ φ ψ = 1 + t * cMinus at hz2_eq
  have hφd : φ * (1 + t * σ) = 1 := inv_mul_cancel₀ (by positivity)
  have hsub_z : trackZ₂ φ ψ - trackZ₁ φ ψ = t * (cMinus - cPlus) := by rw [hz1_eq, hz2_eq]; ring
  have hcdiff_ne : cMinus - cPlus ≠ 0 := by
    have hz_ne : trackZ₁ φ ψ ≠ trackZ₂ φ ψ :=
      trackZ₁_ne_trackZ₂ (trackModePhi_pos ht hσ).ne' (trackModePsi_pos ht hγ hσ).ne'
    intro h0
    rw [h0, mul_zero] at hsub_z
    exact hz_ne (by linarith)
  constructor
  · rw [Complex.add_re, Complex.one_re, re_trackOmegaPlus]
    have hz1_φ : trackZ₁ φ ψ - φ = t * (cPlus + σ * φ) := by rw [hz1_eq]; linear_combination -hφd
    have hz2_φ : trackZ₂ φ ψ - φ = t * (cMinus + σ * φ) := by rw [hz2_eq]; linear_combination -hφd
    rw [hsub_z, hz1_φ, hz2_φ]
    congr 1
    field_simp [ht.ne', hcdiff_ne]
  · rw [Complex.add_im, Complex.one_im, zero_add, im_trackOmegaPlus]
    have hψ_eq : ψ = t * (φ / Real.sqrt γ) := by dsimp only [ψ]; ring
    rw [hsub_z, hψ_eq]
    field_simp [ht.ne', hcdiff_ne]

/-- Time-step-scaling limit (`L → ∞`, `τ(L) = T / L → 0`, fixed `T > 0`) of the first
preconditioned tracking eigenvalue `1 + trackOmegaPlus (L - 1) α (φ L) (ψ L)` for `0 < σ`,
`0 < γ`, `0 < T`, and `α ∈ {1, -1}`. -/
theorem tendsto_one_add_trackOmegaPlus_stepSize {σ γ T α : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T) (hα : α = 1 ∨ α = -1) :
    let τ : ℕ → ℝ := fun L ↦ T / (L : ℝ)
    let φ : ℕ → ℝ := fun L ↦ (1 + τ L * σ)⁻¹
    let ψ : ℕ → ℝ := fun L ↦ (τ L / Real.sqrt γ) * φ L
    Filter.Tendsto (fun L : ℕ ↦ 1 + trackOmegaPlus (L - 1) α (φ L) (ψ L)) Filter.atTop
      (𝓝 (1 / 2 +
        (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt γ * σ : ℝ) + Complex.I) /
          (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ)))) := by
  intro τ φ ψ
  set μ := trackStepRate γ σ
  have hμ_pos : 0 < μ := trackStepRate_pos hγ σ
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsqrt_rad_pos : 0 < Real.sqrt (γ * σ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hμ_mul_sqrtγ : μ * Real.sqrt γ = Real.sqrt (γ * σ ^ 2 + 1) := by
    rw [show μ = Real.sqrt (γ * σ ^ 2 + 1) / Real.sqrt γ from rfl,
      div_mul_cancel₀ _ hsqrtγ_pos.ne']
  obtain ⟨hz1_pow, hz2_pow⟩ := tendsto_trackZ_pow_stepSize hσ hγ hT
  have hτ_lim : Filter.Tendsto τ Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat T
  have hc_plus : Filter.Tendsto (fun L : ℕ ↦ trackStepCoeffPlus γ σ (τ L)) Filter.atTop (𝓝 μ) := by
    rw [show μ = trackStepCoeffPlus γ σ 0 from (trackStepCoeffPlus_zero γ σ).symm]
    exact (continuousAt_trackStepCoeffPlus γ σ).tendsto.comp hτ_lim
  have hc_minus : Filter.Tendsto (fun L : ℕ ↦ trackStepCoeffMinus γ σ (τ L))
      Filter.atTop (𝓝 (-μ)) := by
    rw [show -μ = trackStepCoeffMinus γ σ 0 from (trackStepCoeffMinus_zero γ σ).symm]
    exact (continuousAt_trackStepCoeffMinus γ σ).tendsto.comp hτ_lim
  have hφ_lim : Filter.Tendsto φ Filter.atTop (𝓝 1) := by
    have hd : Filter.Tendsto (fun L : ℕ ↦ 1 + τ L * σ) Filter.atTop (𝓝 1) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hτ_lim.mul (tendsto_const_nhds (x := σ)))
    simpa only [inv_one] using hd.inv₀ one_ne_zero
  have hdiff_lim : Filter.Tendsto
      (fun L : ℕ ↦ trackStepCoeffMinus γ σ (τ L) - trackStepCoeffPlus γ σ (τ L))
      Filter.atTop (𝓝 (-(2 * μ))) := by
    simpa only [show -μ - μ = -(2 * μ) by ring] using hc_minus.sub hc_plus
  have ha1_lim : Filter.Tendsto
      (fun L : ℕ ↦ trackStepCoeffPlus γ σ (τ L) + σ * φ L) Filter.atTop (𝓝 (μ + σ)) := by
    simpa only [mul_one] using hc_plus.add ((tendsto_const_nhds (x := σ)).mul hφ_lim)
  have ha2_lim : Filter.Tendsto
      (fun L : ℕ ↦ trackStepCoeffMinus γ σ (τ L) + σ * φ L) Filter.atTop (𝓝 (-μ + σ)) := by
    simpa only [mul_one] using hc_minus.add ((tendsto_const_nhds (x := σ)).mul hφ_lim)
  have hb_lim : Filter.Tendsto (fun L : ℕ ↦ φ L / Real.sqrt γ) Filter.atTop
      (𝓝 (1 / Real.sqrt γ)) :=
    hφ_lim.div_const (Real.sqrt γ)
  set E := Real.exp (T * μ)
  have hTx_pos : 0 < T * μ := mul_pos hT hμ_pos
  have hE_gt_1 : 1 < E := Real.one_lt_exp_iff.mpr hTx_pos
  have hdE1 : 1 - α * E ≠ 0 := by rcases hα with rfl | rfl <;> linarith
  have hdE2 : 1 - α * E⁻¹ ≠ 0 := by
    have hEinv_lt : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE_gt_1
    have hEinv_pos : 0 < E⁻¹ := inv_pos.mpr (by linarith)
    rcases hα with rfl | rfl <;> linarith
  have hd1_lim : Filter.Tendsto (fun L : ℕ ↦ 1 - α * trackZ₁ (φ L) (ψ L) ^ (L - 1))
      Filter.atTop (𝓝 (1 - α * E)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := α)).mul hz1_pow)
  have hd2_lim : Filter.Tendsto (fun L : ℕ ↦ 1 - α * trackZ₂ (φ L) (ψ L) ^ (L - 1))
      Filter.atTop (𝓝 (1 - α * E⁻¹)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := α)).mul hz2_pow)
    rwa [Real.exp_neg] at h
  obtain ⟨hAB_sum, hAB_diff⟩ := tanh_half_rpow_neg_alpha_eq hTx_pos hα
  set K : ℝ := Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ)) ^ (-α)
  have hK_eq : Real.tanh (T * μ / 2) ^ (-α) = K := by
    dsimp only [K, μ, trackStepRate]
    congr 2
    ring
  rw [hK_eq] at hAB_diff
  have hre_val :
      1 + (1 / -(2 * μ)) * ((μ + σ) / (1 - α * E) - (-μ + σ) / (1 - α * E⁻¹)) =
        1 / 2 + K * (Real.sqrt γ * σ) / (2 * Real.sqrt (γ * σ ^ 2 + 1)) := by
    have hnum : (μ + σ) / (1 - α * E) - (-μ + σ) / (1 - α * E⁻¹) =
        μ * (1 / (1 - α * E) + 1 / (1 - α * E⁻¹)) +
          σ * (1 / (1 - α * E) - 1 / (1 - α * E⁻¹)) := by ring
    rw [hnum, hAB_sum, hAB_diff, ← hμ_mul_sqrtγ]
    field_simp [hμ_pos.ne', hsqrtγ_pos.ne']
    ring
  have him_val :
      (1 / -(2 * μ)) * ((1 / Real.sqrt γ) / (1 - α * E) - (1 / Real.sqrt γ) / (1 - α * E⁻¹)) =
        K / (2 * Real.sqrt (γ * σ ^ 2 + 1)) := by
    have hnum : (1 / Real.sqrt γ) / (1 - α * E) - (1 / Real.sqrt γ) / (1 - α * E⁻¹) =
        (1 / Real.sqrt γ) * (1 / (1 - α * E) - 1 / (1 - α * E⁻¹)) := by ring
    rw [hnum, hAB_diff, ← hμ_mul_sqrtγ]
    field_simp [hμ_pos.ne', hsqrtγ_pos.ne']
  have hre_lim : Filter.Tendsto
      (fun L : ℕ ↦ (1 + trackOmegaPlus (L - 1) α (φ L) (ψ L)).re) Filter.atTop
      (𝓝 (1 / 2 + K * (Real.sqrt γ * σ) / (2 * Real.sqrt (γ * σ ^ 2 + 1)))) := by
    rw [← hre_val]
    have hraw := (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).div hdiff_lim (by linarith)).mul
        ((ha1_lim.div hd1_lim hdE1).sub (ha2_lim.div hd2_lim hdE2)))
    refine hraw.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have ht : 0 < τ L := div_pos hT (Nat.cast_pos.mpr (by omega))
    exact (re_im_one_add_trackOmegaPlus_step_eq hγ hσ ht (L - 1) α).1.symm
  have him_lim : Filter.Tendsto
      (fun L : ℕ ↦ (1 + trackOmegaPlus (L - 1) α (φ L) (ψ L)).im) Filter.atTop
      (𝓝 (K / (2 * Real.sqrt (γ * σ ^ 2 + 1)))) := by
    rw [← him_val]
    have hraw := (((tendsto_const_nhds (x := (1 : ℝ))).div hdiff_lim (by linarith)).mul
      ((hb_lim.div hd1_lim hdE1).sub (hb_lim.div hd2_lim hdE2)))
    refine hraw.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have ht : 0 < τ L := div_pos hT (Nat.cast_pos.mpr (by omega))
    exact (re_im_one_add_trackOmegaPlus_step_eq hγ hσ ht (L - 1) α).2.symm
  have hcomb : Filter.Tendsto
      (fun L : ℕ ↦ (((1 + trackOmegaPlus (L - 1) α (φ L) (ψ L)).re : ℂ) +
        ((1 + trackOmegaPlus (L - 1) α (φ L) (ψ L)).im : ℂ) * Complex.I))
      Filter.atTop
      (𝓝 (((1 / 2 + K * (Real.sqrt γ * σ) / (2 * Real.sqrt (γ * σ ^ 2 + 1)) : ℝ) : ℂ) +
        ((K / (2 * Real.sqrt (γ * σ ^ 2 + 1)) : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre_lim).add
      (((Complex.continuous_ofReal.tendsto _).comp him_lim).mul tendsto_const_nhds)
  have htarget :
      (((1 / 2 + K * (Real.sqrt γ * σ) / (2 * Real.sqrt (γ * σ ^ 2 + 1)) : ℝ) : ℂ) +
          ((K / (2 * Real.sqrt (γ * σ ^ 2 + 1)) : ℝ) : ℂ) * Complex.I) =
        1 / 2 + (K : ℂ) * ((Real.sqrt γ * σ : ℝ) + Complex.I) /
          (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ)) := by
    have hdC : (Real.sqrt (γ * σ ^ 2 + 1) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_rad_pos.ne'
    push_cast
    field_simp [hdC]
    ring
  rw [htarget] at hcomb
  exact hcomb.congr fun L ↦ Complex.re_add_im _

/-- Time-step-scaling limit (`L → ∞`, `τ(L) = T / L → 0`, fixed `T > 0`) of the second
preconditioned tracking eigenvalue `1 + trackOmegaMinus (L - 1) α (φ L) (ψ L)` for `0 < σ`,
`0 < γ`, `0 < T`, and `α ∈ {1, -1}`. -/
theorem tendsto_one_add_trackOmegaMinus_stepSize {σ γ T α : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T) (hα : α = 1 ∨ α = -1) :
    let τ : ℕ → ℝ := fun L ↦ T / (L : ℝ)
    let φ : ℕ → ℝ := fun L ↦ (1 + τ L * σ)⁻¹
    let ψ : ℕ → ℝ := fun L ↦ (τ L / Real.sqrt γ) * φ L
    Filter.Tendsto (fun L : ℕ ↦ 1 + trackOmegaMinus (L - 1) α (φ L) (ψ L)) Filter.atTop
      (𝓝 (1 / 2 +
        (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt γ * σ : ℝ) - Complex.I) /
          (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ)))) := by
  intro τ φ ψ
  have hplus := tendsto_one_add_trackOmegaPlus_stepSize hσ hγ hT hα
  have hstar := (continuous_star.tendsto _).comp hplus
  have hlim_star :
      star (1 / 2 +
          (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt γ * σ : ℝ) + Complex.I) /
            (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ))) =
        1 / 2 +
          (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt γ * σ : ℝ) - Complex.I) /
            (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ)) := by
    simp only [star_add, star_div₀, star_mul, star_one, star_ofNat, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    ring
  rw [hlim_star] at hstar
  refine hstar.congr fun L ↦ ?_
  dsimp only [Function.comp_apply]
  rw [star_add, star_one, star_trackOmegaPlus]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  have hgt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (by linarith) (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))

/-- For `0 < σ`, `0 < γ`, `0 < T`, and any `α : ℝ`, the real part of the first tracking
time-step-scaling eigenvalue limit is strictly greater than `1 / 2`. -/
theorem half_lt_re_trackStepSizeLimitPlus {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T)
    (α : ℝ) :
    (1 / 2 : ℝ) <
      (1 / 2 +
        (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt γ * σ : ℝ) + Complex.I) /
          (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ))).re := by
  set K : ℝ := Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ)) ^ (-α)
  set D : ℝ := Real.sqrt (γ * σ ^ 2 + 1)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have harg_pos : 0 < T * D / (2 * Real.sqrt γ) := div_pos (mul_pos hT hD_pos) (by positivity)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (tanh_pos_of_pos harg_pos) (-α)
  have hrew :
      (1 / 2 : ℂ) + (K : ℂ) * ((Real.sqrt γ * σ : ℝ) + Complex.I) / (2 * (D : ℂ)) =
        (((1 / 2 + K * (Real.sqrt γ * σ) / (2 * D) : ℝ) : ℂ) +
          ((K / (2 * D) : ℝ) : ℂ) * Complex.I) := by
    have hdC : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    push_cast
    field_simp [hdC]
    ring
  rw [hrew]
  have hre : ((((1 / 2 + K * (Real.sqrt γ * σ) / (2 * D) : ℝ) : ℂ) +
      ((K / (2 * D) : ℝ) : ℂ) * Complex.I)).re =
      1 / 2 + K * (Real.sqrt γ * σ) / (2 * D) := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  rw [hre]
  have hextra : 0 < K * (Real.sqrt γ * σ) / (2 * D) := by positivity
  linarith

/-- For `0 < σ`, `0 < γ`, `0 < T`, and any `α : ℝ`, the first tracking time-step-scaling
eigenvalue limit is nonzero. -/
theorem trackStepSizeLimitPlus_ne_zero {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T)
    (α : ℝ) :
    1 / 2 +
      (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt γ * σ : ℝ) + Complex.I) /
        (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ)) ≠ 0 := by
  intro h0
  have hlt := half_lt_re_trackStepSizeLimitPlus hσ hγ hT α
  rw [h0, Complex.zero_re] at hlt
  linarith

/-- For `0 < σ`, `0 < γ`, `0 < T`, and any `α : ℝ`, the real part of the second tracking
time-step-scaling eigenvalue limit is strictly greater than `1 / 2`. -/
theorem half_lt_re_trackStepSizeLimitMinus {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T)
    (α : ℝ) :
    (1 / 2 : ℝ) <
      (1 / 2 +
        (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt γ * σ : ℝ) - Complex.I) /
          (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ))).re := by
  have h := half_lt_re_trackStepSizeLimitPlus hσ hγ hT α
  have hstar :
      (1 / 2 +
          (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt γ * σ : ℝ) - Complex.I) /
            (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ))) =
        star (1 / 2 +
          (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt γ * σ : ℝ) + Complex.I) /
            (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ))) := by
    simp only [star_add, star_div₀, star_mul, star_one, star_ofNat, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    ring
  rw [hstar, Complex.star_def, Complex.conj_re]
  exact h

/-- For `0 < σ`, `0 < γ`, `0 < T`, and any `α : ℝ`, the second tracking time-step-scaling
eigenvalue limit is nonzero. -/
theorem trackStepSizeLimitMinus_ne_zero {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T)
    (α : ℝ) :
    1 / 2 +
      (((Real.tanh (T * Real.sqrt (γ * σ ^ 2 + 1) / (2 * Real.sqrt γ))) ^ (-α : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt γ * σ : ℝ) - Complex.I) /
        (2 * (Real.sqrt (γ * σ ^ 2 + 1) : ℂ)) ≠ 0 := by
  intro h0
  have hlt := half_lt_re_trackStepSizeLimitMinus hσ hγ hT α
  rw [h0, Complex.zero_re] at hlt
  linarith

/-- Time-step-scaling limit (`L → ∞`, `τ(L) = T / L → 0`, fixed `T > 0`) of the small-`α`
terminal-cost perturbation eigenvalue `tcOmega1Zero L (φ L) (ψ L)`:
`tcOmega1Zero L (φ L) (ψ L) → (1 - exp(-2 σ T)) / (2 γ σ)`. -/
theorem tendsto_tcOmega1Zero_stepSize {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T) :
    let τ : ℕ → ℝ := fun L ↦ T / (L : ℝ)
    let φ : ℕ → ℝ := fun L ↦ (1 + τ L * σ)⁻¹
    let ψ : ℕ → ℝ := fun L ↦ (τ L / γ) * φ L
    Filter.Tendsto (fun L : ℕ ↦ tcOmega1Zero L (φ L) (ψ L)) Filter.atTop
      (𝓝 ((1 - Real.exp (-2 * σ * T)) / (2 * γ * σ))) := by
  intro τ φ ψ
  have hτ_lim : Filter.Tendsto τ Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat T
  have hnum_rat : Filter.Tendsto (fun L : ℕ ↦ 1 + τ L * σ) Filter.atTop (𝓝 1) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hτ_lim.mul (tendsto_const_nhds (x := σ)))
  have hden_rat : Filter.Tendsto (fun L : ℕ ↦ γ * σ * (2 + τ L * σ)) Filter.atTop
      (𝓝 (2 * γ * σ)) := by
    have h2 : Filter.Tendsto (fun L : ℕ ↦ 2 + τ L * σ) Filter.atTop (𝓝 2) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).add (hτ_lim.mul (tendsto_const_nhds (x := σ)))
    simpa only [show γ * σ * 2 = 2 * γ * σ by ring] using
      (tendsto_const_nhds (x := γ * σ)).mul h2
  have hrat_lim : Filter.Tendsto
      (fun L : ℕ ↦ (1 + τ L * σ) / (γ * σ * (2 + τ L * σ))) Filter.atTop
      (𝓝 (1 / (2 * γ * σ))) :=
    hnum_rat.div hden_rat (by positivity)
  have hpow_exp : Filter.Tendsto (fun L : ℕ ↦ φ L ^ (2 * L)) Filter.atTop
      (𝓝 (Real.exp (-2 * σ * T))) := by
    have hexp1 := Real.tendsto_one_add_div_pow_exp (σ * T)
    have hexp2 : Filter.Tendsto (fun L : ℕ ↦ ((1 + σ * T / (L : ℝ)) ^ L) ^ 2) Filter.atTop
        (𝓝 (Real.exp (2 * σ * T))) := by
      have hsq : Real.exp (σ * T) ^ 2 = Real.exp (2 * σ * T) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [← hsq]
      exact hexp1.pow 2
    have hexp_inv : Filter.Tendsto (fun L : ℕ ↦ (((1 + σ * T / (L : ℝ)) ^ L) ^ 2)⁻¹)
        Filter.atTop (𝓝 (Real.exp (-2 * σ * T))) := by
      rw [show -2 * σ * T = -(2 * σ * T) by ring, Real.exp_neg]
      exact hexp2.inv₀ (Real.exp_ne_zero _)
    refine hexp_inv.congr fun L ↦ ?_
    dsimp only [φ, τ]
    rw [show T / (L : ℝ) * σ = σ * T / (L : ℝ) by ring, mul_comm 2 L, pow_mul, inv_pow, inv_pow]
  have hprod : Filter.Tendsto
      (fun L : ℕ ↦ ((1 + τ L * σ) / (γ * σ * (2 + τ L * σ))) * (1 - φ L ^ (2 * L)))
      Filter.atTop (𝓝 ((1 - Real.exp (-2 * σ * T)) / (2 * γ * σ))) := by
    have h := hrat_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_exp)
    simpa only [one_div_mul_eq_div] using h
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have ht : 0 < τ L := div_pos hT (Nat.cast_pos.mpr (by omega))
  have hd1 : 0 < 1 + τ L * σ := by positivity
  have hd2 : 0 < 2 + τ L * σ := by positivity
  have h1_sub_φ2 : 1 - φ L ^ 2 = τ L * σ * (2 + τ L * σ) / (1 + τ L * σ) ^ 2 := by
    dsimp only [φ]
    field_simp [hd1.ne']
    ring
  have h1_sub_ne : 1 - φ L ^ 2 ≠ 0 := by
    rw [h1_sub_φ2]
    positivity
  rw [tcOmega1Zero_def]
  have hrat_eq : ψ L / (1 - φ L ^ 2) = (1 + τ L * σ) / (γ * σ * (2 + τ L * σ)) := by
    rw [h1_sub_φ2]
    dsimp only [ψ, φ]
    field_simp [ht.ne', hσ.ne', hγ.ne', hd1.ne', hd2.ne']
  rw [← hrat_eq, div_mul_eq_mul_div]

/-- Time-step-scaling limit (`L → ∞`, `τ(L) = T / L → 0`, fixed `T > 0`) of the small-`α`
terminal-cost preconditioned eigenvalue `1 + tcOmega1Zero L (φ L) (ψ L)`:
`1 + tcOmega1Zero L (φ L) (ψ L) → 1 + (1 - exp(-2 σ T)) / (2 γ σ)`. -/
theorem tendsto_one_add_tcOmega1Zero_stepSize {σ γ T : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T) :
    let τ : ℕ → ℝ := fun L ↦ T / (L : ℝ)
    let φ : ℕ → ℝ := fun L ↦ (1 + τ L * σ)⁻¹
    let ψ : ℕ → ℝ := fun L ↦ (τ L / γ) * φ L
    Filter.Tendsto (fun L : ℕ ↦ 1 + tcOmega1Zero L (φ L) (ψ L)) Filter.atTop
      (𝓝 (1 + (1 - Real.exp (-2 * σ * T)) / (2 * γ * σ))) :=
  tendsto_const_nhds.add (tendsto_tcOmega1Zero_stepSize hσ hγ hT)

/-- For `0 < σ`, `0 < γ`, and `0 < T`, the terminal-cost time-step-scaling limit
`1 + (1 - exp(-2 σ T)) / (2 γ σ)` is strictly greater than `1`. -/
theorem one_lt_tcStepSizeLimit {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T) :
    1 < 1 + (1 - Real.exp (-2 * σ * T)) / (2 * γ * σ) := by
  have hexp_lt : Real.exp (-2 * σ * T) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hdiv_pos : 0 < (1 - Real.exp (-2 * σ * T)) / (2 * γ * σ) :=
    div_pos (by linarith) (by positivity)
  linarith

/-- For `0 < σ`, `0 < γ`, and `0 < T`, the terminal-cost time-step-scaling limit
`1 + (1 - exp(-2 σ T)) / (2 γ σ)` is nonzero. -/
theorem tcStepSizeLimit_ne_zero {σ γ T : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hT : 0 < T) :
    1 + (1 - Real.exp (-2 * σ * T)) / (2 * γ * σ) ≠ 0 := by
  linarith [one_lt_tcStepSizeLimit hσ hγ hT]

/-- Concrete dissipative witness (`σ = 1`, `γ = 1`, `T = 1`) showing that the small-`α`
terminal-cost preconditioned eigenvalue `θ₁ = 1 + tcOmega1Zero L (φ L) (ψ L)` under
`τ(L) = T / L` does not converge to `1 + (1 - exp(-2 σ T)) / (γ σ)` as `L → ∞` when the
factor `2` in the denominator `2 γ σ` is omitted. -/
theorem tcTheta1_stepSize_limit_errata_counterexample :
    let σ : ℝ := 1
    let γ : ℝ := 1
    let T : ℝ := 1
    let τ : ℕ → ℝ := fun L ↦ T / (L : ℝ)
    let φ : ℕ → ℝ := fun L ↦ (1 + τ L * σ)⁻¹
    let ψ : ℕ → ℝ := fun L ↦ (τ L / γ) * φ L
    0 < σ ∧ 0 < γ ∧ 0 < T ∧
      ¬ Filter.Tendsto (fun L : ℕ ↦ 1 + tcOmega1Zero L (φ L) (ψ L)) Filter.atTop
          (𝓝 (1 + (1 - Real.exp (-2 * σ * T)) / (γ * σ))) := by
  dsimp only
  have h1 : (0 : ℝ) < 1 := by norm_num
  have htrue := tendsto_one_add_tcOmega1Zero_stepSize h1 h1 h1
  refine ⟨h1, h1, h1, fun hfalse ↦ ?_⟩
  have heq := tendsto_nhds_unique htrue hfalse
  norm_num at heq
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Papers.arxiv_2302_06406
