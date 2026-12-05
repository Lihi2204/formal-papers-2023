module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jongrae Kim, "Dynamic System Stability Verification Using Numerical Simulator", arXiv:2311.11372
(v1), https://arxiv.org/abs/2311.11372. Original paper copyright (c) 2023 Jongrae Kim, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_11372.ExponentialStability

/-!
# Finite Sampling, Forward Invariance, and Verification Algorithm

Formalization of Section 3 (theorems on `δ`-sampling, forward-invariant energy sublevel sets,
finite-sample stability verification, Algorithm 1, Examples 7–8, and Remark 3) of Jongrae Kim,
*"Dynamic System Stability Verification Using Numerical Simulator"* (`arXiv:2311.11372v1`).

## Main declarations

- **Finite `δ`-covers and `δ`-sampling energy bounds (`Theorem 8`)**:
  - `Papers.arxiv_2311_11372.IsDeltaCover`
  - `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_delta_le_scaled_along`,
    `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_delta_le_scaled`,
    `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_delta_le_along`,
    `Papers.arxiv_2311_11372.abs_quadraticEnergy_simIterate_sub_delta_le`,
    `Papers.arxiv_2311_11372.exists_deltaSample_energy_diff_le_scaled_along`,
    `Papers.arxiv_2311_11372.exists_deltaSample_energy_diff_le_scaled`,
    `Papers.arxiv_2311_11372.exists_deltaSample_energy_diff_le_along`,
    `Papers.arxiv_2311_11372.exists_deltaSample_energy_diff_le`
- **Energy sublevel sets, minimum eigenvalue enclosure, and forward invariance (`Definition 4`,
  `Theorem 9`)**:
  - `Papers.arxiv_2311_11372.minEigenvalue`,
    `Papers.arxiv_2311_11372.half_minEigenvalue_mul_norm_sq_le_quadraticEnergy`,
    `Papers.arxiv_2311_11372.energySublevel`,
    `Papers.arxiv_2311_11372.energySublevel_subset_closedBall_of_posDef`
  - `Papers.arxiv_2311_11372.IsForwardInvariantSet`,
    `Papers.arxiv_2311_11372.IsEnergyForwardInvariant`
  - `Papers.arxiv_2311_11372.isEnergyForwardInvariant_of_deltaCover_scaled_along`,
    `Papers.arxiv_2311_11372.isEnergyForwardInvariant_of_deltaCover_scaled`,
    `Papers.arxiv_2311_11372.isEnergyForwardInvariant_of_deltaCover_along`,
    `Papers.arxiv_2311_11372.isEnergyForwardInvariant_of_deltaCover`,
    `Papers.arxiv_2311_11372.isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one_along`,
    `Papers.arxiv_2311_11372.isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one`
- **Finite-sample verification algorithm (`Algorithm 1`)**:
  - `Papers.arxiv_2311_11372.maxSampleEnergy`, `Papers.arxiv_2311_11372.gammaMargin`
  - `Papers.arxiv_2311_11372.algorithm1_sound_along`, `Papers.arxiv_2311_11372.algorithm1_sound`,
    `Papers.arxiv_2311_11372.algorithm1_sound_unscaled_along`,
    `Papers.arxiv_2311_11372.algorithm1_sound_unscaled`
- **Benchmarks and parameter monotonicity (`Example 7`, `Remark 3`, `Example 8`)**:
  - `Papers.arxiv_2311_11372.example7_min_gamma_300_bounds`,
    `Papers.arxiv_2311_11372.example7_scaledAmpA_400_lt`,
    `Papers.arxiv_2311_11372.example7_scaledAmpB_400_bounds`
  - `Papers.arxiv_2311_11372.isExpStableFlowOn_mono`,
    `Papers.arxiv_2311_11372.isExpStableSimulatorOn_mono`
  - `Papers.arxiv_2311_11372.maxEigenvalue_one_fin1`,
    `Papers.arxiv_2311_11372.energySublevel_one_fin1_eq_closedBall`,
    `Papers.arxiv_2311_11372.example8GridPoint`, `Papers.arxiv_2311_11372.example8SampleSet`,
    `Papers.arxiv_2311_11372.example8_uniform_grid_isDeltaCover`

## Source correspondence

Anchored to `conv_Lyp_archiev.tex` (`arXiv:2311.11372v1`):
- Theorem 8 (`\label{theorem:delta_sampling}`, Eq. `(38)`, lines 665–683):
  `IsDeltaCover`, `abs_quadraticEnergy_simIterate_sub_delta_le_scaled_along`,
  `abs_quadraticEnergy_simIterate_sub_delta_le_scaled`,
  `abs_quadraticEnergy_simIterate_sub_delta_le_along`,
  `abs_quadraticEnergy_simIterate_sub_delta_le`
- Definition 4 (Eqs. `(39)`–`(40)`, lines 687–698): `energySublevel`,
  `IsForwardInvariantSet`, `IsEnergyForwardInvariant`
- Theorem 9 (Eqs. `(41)`–`(42)`, lines 708–767):
  `isEnergyForwardInvariant_of_deltaCover_scaled_along`,
  `isEnergyForwardInvariant_of_deltaCover_scaled`,
  `isEnergyForwardInvariant_of_deltaCover_along`, `isEnergyForwardInvariant_of_deltaCover`,
  `isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one_along`,
  `isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one`
- Algorithm 1 (`\label{ALG:stability_check}`, lines 770–794):
  `maxSampleEnergy`, `gammaMargin`, `algorithm1_sound_along`, `algorithm1_sound`,
  `algorithm1_sound_unscaled_along`, `algorithm1_sound_unscaled`
- Example 7 (`\label{example:gamma_bound}`, lines 795–813):
  `example7_min_gamma_300_bounds`, `example7_scaledAmpA_400_lt`,
  `example7_scaledAmpB_400_bounds`
- Remark 3 (lines 819–825): `isExpStableFlowOn_mono`, `isExpStableSimulatorOn_mono`
- Example 8 (lines 828–844): `maxEigenvalue_one_fin1`,
  `energySublevel_one_fin1_eq_closedBall`, `example8GridPoint`, `example8SampleSet`,
  `example8_uniform_grid_isDeltaCover`

## Formalization Notes

In `arXiv:2311.11372v1`:
1. Theorem 8 (Eq. `(38)`, lines 672–682) inherits the missing state-norm factor `k r_0 e^{-λT}`
   from Theorem 7. We prove both the general scaled inequality (with factor `k r_0 e^{-λT}`) and
   the unscaled inequality when `k r_0 e^{-λT} ≤ 1`.
2. Theorem 9 (lines 708–720, `\label{eq:gamma_cond_02}`, Eq. `(42)`) omits `k_E` (and in general
   `k_E (k r_0 e^{-λT})`) from the margin condition
   `√(2 k r_0 e^{-λT} a δ + 2 k r_0 e^{-λT} b) ≤ γ` despite using `k_E` in Eq. `(47)`
   (lines 754–756) of the proof, and leaves `S ⊆ 𝔻_0` and the `δ`-cover property of `S_δ`
   implicit. We state these hypotheses explicitly and prove the repaired general theorem
   alongside the `k_E ≤ 1`, `k r_0 e^{-λT} ≤ 1` specialization.
-/

@[expose] public section

namespace Papers.arxiv_2311_11372

/-! ### Theorem 8: Finite `δ`-Covers and `δ`-Sampling Energy Difference Bounds -/

section DeltaSampling

/-- Finite `δ`-cover `S_δ ⊆ S`: `S_δ` is finite, contained in `S`, and every `x ∈ S` lies
within distance `≤ δ` of some `x_δ ∈ S_δ` (`Theorem 8`). -/
def IsDeltaCover {E : Type*} [PseudoMetricSpace E] (S_delta S : Set E) (δ : ℝ) : Prop :=
  S_delta.Finite ∧ S_delta ⊆ S ∧ ∀ x ∈ S, ∃ x_delta ∈ S_delta, dist x x_delta ≤ δ

/-- Definitional unfolding of `IsDeltaCover`. -/
lemma isDeltaCover_def {E : Type*} [PseudoMetricSpace E] (S_delta S : Set E) (δ : ℝ) :
    IsDeltaCover S_delta S δ =
      (S_delta.Finite ∧ S_delta ⊆ S ∧ ∀ x ∈ S, ∃ x_delta ∈ S_delta, dist x x_delta ≤ δ) := rfl

/-- Characterization of `IsDeltaCover`. -/
@[simp, grind =] lemma isDeltaCover_iff {E : Type*} [PseudoMetricSpace E]
    {S_delta S : Set E} {δ : ℝ} :
    IsDeltaCover S_delta S δ ↔
      (S_delta.Finite ∧ S_delta ⊆ S ∧ ∀ x ∈ S, ∃ x_delta ∈ S_delta, dist x x_delta ≤ δ) := Iff.rfl

/-- **Theorem 8 (`\label{theorem:delta_sampling}`, trajectory-wise scaled `δ`-sampling bound)**:
if `‖x - x_δ‖ ≤ δ` with `x, x_δ ∈ Metric.closedBall 0 r₀` and all RK4 stages along the first
`N` iterates from `x` and `x_δ` stay in `D`, then the energy difference satisfies both the
pairwise square-root bound and its `δ`-upper bound. -/
theorem abs_quadraticEnergy_simIterate_sub_delta_le_scaled_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x x_delta : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hx_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hxδ_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x_delta))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hxδ : x_delta ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hdist : ‖x - x_delta‖ ≤ δ) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ∧
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * δ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) := by
  refine
    ⟨abs_quadraticEnergy_simIterate_sub_le_scaled_along hP hL hΔt hf hx_st hxδ_st hΦ hx hxδ, ?_⟩
  obtain ⟨hr₀, hk, _, _⟩ := hΦ
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hkE0 : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
  have hα0 : 0 ≤ rk4Amplification L Δt := rk4Amplification_nonneg hL hΔt
  have ha0 : 0 ≤ multiStepAmpA L (rk4Amplification L Δt) N :=
    multiStepAmpA_nonneg (by linarith [mul_nonneg hL hα0]) N
  have hcoeff : 0 ≤ 2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
      multiStepAmpA L (rk4Amplification L Δt) N := by positivity
  have houter : 0 ≤ maxEigenvalue hP.isHermitian *
      (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) := by positivity
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) houter
  have hmul : 2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
      multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ ≤
      2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
        multiStepAmpA L (rk4Amplification L Δt) N * δ :=
    mul_le_mul_of_nonneg_left hdist hcoeff
  linarith

/-- **Theorem 8 (`\label{theorem:delta_sampling}`, general scaled `δ`-sampling bound)**:
global version of `abs_quadraticEnergy_simIterate_sub_delta_le_scaled_along`. -/
theorem abs_quadraticEnergy_simIterate_sub_delta_le_scaled {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x x_delta : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hxδ : x_delta ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hdist : ‖x - x_delta‖ ≤ δ) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ∧
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * δ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) :=
  abs_quadraticEnergy_simIterate_sub_delta_le_scaled_along hP hL hΔt hf
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hx hxδ hdist

/-- **Theorem 8 (`\label{theorem:delta_sampling}`, trajectory-wise unscaled regime
`k r₀ e^{-λ(NΔt)} ≤ 1`)**: local-domain version of
`abs_quadraticEnergy_simIterate_sub_delta_le`. -/
theorem abs_quadraticEnergy_simIterate_sub_delta_le_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x x_delta : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hx_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hxδ_st : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x_delta))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hxδ : x_delta ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hdist : ‖x - x_delta‖ ≤ δ) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ∧
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * δ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) := by
  refine
    ⟨abs_quadraticEnergy_simIterate_sub_le_along hP hL hΔt hf hx_st hxδ_st hΦ hsmall hx hxδ, ?_⟩
  obtain ⟨hr₀, hk, _, _⟩ := hΦ
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hkE0 : 0 ≤ maxEigenvalue hP.isHermitian := (maxEigenvalue_pos_of_posDef hP).le
  have hα0 : 0 ≤ rk4Amplification L Δt := rk4Amplification_nonneg hL hΔt
  have ha0 : 0 ≤ multiStepAmpA L (rk4Amplification L Δt) N :=
    multiStepAmpA_nonneg (by linarith [mul_nonneg hL hα0]) N
  have hcoeff : 0 ≤ 2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
      multiStepAmpA L (rk4Amplification L Δt) N := by positivity
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hkE0
  have hmul : 2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
      multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ ≤
      2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
        multiStepAmpA L (rk4Amplification L Δt) N * δ :=
    mul_le_mul_of_nonneg_left hdist hcoeff
  linarith

/-- **Theorem 8 (`\label{theorem:delta_sampling}`, unscaled regime `k r₀ e^{-λ(NΔt)} ≤ 1`)**:
matches the paper's two-step inequality chain verbatim when `k * r₀ * exp(-λ * (N * Δt)) ≤ 1`. -/
theorem abs_quadraticEnergy_simIterate_sub_delta_le {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x x_delta : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hxδ : x_delta ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hdist : ‖x - x_delta‖ ≤ δ) :
    |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
        quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ∧
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * ‖x - x_delta‖ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      maxEigenvalue hP.isHermitian *
        Real.sqrt
          (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpA L (rk4Amplification L Δt) N * δ +
            2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
              multiStepAmpB L (rk4Amplification L Δt) M N) :=
  abs_quadraticEnergy_simIterate_sub_delta_le_along hP hL hΔt hf
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    (fun _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hsmall hx hxδ hdist

/-- Local-domain existence of a nearby sample `x_δ ∈ S_δ` satisfying the scaled `δ`-sampling
bound for any `x ∈ S` when `IsDeltaCover S_delta S δ` and `S ⊆ Metric.closedBall 0 r₀`. -/
theorem exists_deltaSample_energy_diff_le_scaled_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D S_delta S : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hstage : ∀ y ∈ S, ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt y))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta S δ) (hx : x ∈ S) :
    ∃ x_delta ∈ S_delta,
      |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
          quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
        maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
          Real.sqrt
            (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpA L (rk4Amplification L Δt) N * δ +
              2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpB L (rk4Amplification L Δt) M N) := by
  obtain ⟨_, hsub, hnear⟩ := hcov
  obtain ⟨x_delta, hxδ_mem, hdist⟩ := hnear x hx
  rw [dist_eq_norm] at hdist
  have hb := abs_quadraticEnergy_simIterate_sub_delta_le_scaled_along hP hL hΔt hf
    (hstage x hx) (hstage x_delta (hsub hxδ_mem)) hΦ
    (hS_sub hx) (hS_sub (hsub hxδ_mem)) hdist
  exact ⟨x_delta, hxδ_mem, hb.1.trans hb.2⟩

/-- Existence of a nearby sample `x_δ ∈ S_δ` satisfying the scaled `δ`-sampling bound for any
`x ∈ S` when `IsDeltaCover S_delta S δ` and `S ⊆ Metric.closedBall 0 r₀`. -/
theorem exists_deltaSample_energy_diff_le_scaled {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S_delta S : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta S δ) (hx : x ∈ S) :
    ∃ x_delta ∈ S_delta,
      |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
          quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
        maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
          Real.sqrt
            (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpA L (rk4Amplification L Δt) N * δ +
              2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpB L (rk4Amplification L Δt) M N) :=
  exists_deltaSample_energy_diff_le_scaled_along hP hL hΔt hf
    (fun _ _ _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hS_sub hcov hx

/-- Local-domain existence of a nearby sample `x_δ ∈ S_δ` satisfying the unscaled `δ`-sampling
bound when `k * r₀ * exp(-λ * (N * Δt)) ≤ 1`. -/
theorem exists_deltaSample_energy_diff_le_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D S_delta S : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hstage : ∀ y ∈ S, ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt y))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta S δ) (hx : x ∈ S) :
    ∃ x_delta ∈ S_delta,
      |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
          quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
        maxEigenvalue hP.isHermitian *
          Real.sqrt
            (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpA L (rk4Amplification L Δt) N * δ +
              2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpB L (rk4Amplification L Δt) M N) := by
  obtain ⟨_, hsub, hnear⟩ := hcov
  obtain ⟨x_delta, hxδ_mem, hdist⟩ := hnear x hx
  rw [dist_eq_norm] at hdist
  have hb := abs_quadraticEnergy_simIterate_sub_delta_le_along hP hL hΔt hf
    (hstage x hx) (hstage x_delta (hsub hxδ_mem)) hΦ hsmall
    (hS_sub hx) (hS_sub (hsub hxδ_mem)) hdist
  exact ⟨x_delta, hxδ_mem, hb.1.trans hb.2⟩

/-- Existence of a nearby sample `x_δ ∈ S_δ` satisfying the unscaled `δ`-sampling bound when
`k * r₀ * exp(-λ * (N * Δt)) ≤ 1`. -/
theorem exists_deltaSample_energy_diff_le {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S_delta S : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ : ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta S δ) (hx : x ∈ S) :
    ∃ x_delta ∈ S_delta,
      |quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
          quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta)| ≤
        maxEigenvalue hP.isHermitian *
          Real.sqrt
            (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpA L (rk4Amplification L Δt) N * δ +
              2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
                multiStepAmpB L (rk4Amplification L Δt) M N) :=
  exists_deltaSample_energy_diff_le_along hP hL hΔt hf
    (fun _ _ _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hsmall hS_sub hcov hx

end DeltaSampling

/-! ### Definition 4, Theorem 9, and Algorithm 1: Forward Invariance Verification -/

section ForwardInvarianceDefsAndThm9

open Matrix

/-- Minimum eigenvalue of a real symmetric (Hermitian) `n × n` matrix (`n ≥ 1`). -/
noncomputable def minEigenvalue {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hP.eigenvalues

/-- Definitional unfolding of `minEigenvalue`. -/
lemma minEigenvalue_def {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) :
    minEigenvalue hP = Finset.univ.inf' Finset.univ_nonempty hP.eigenvalues := rfl

/-- Every eigenvalue of `P` is bounded below by `minEigenvalue hP`. -/
theorem minEigenvalue_le {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (i : Fin n) :
    minEigenvalue hP ≤ hP.eigenvalues i :=
  Finset.inf'_le hP.eigenvalues (Finset.mem_univ i)

/-- Characterization of lower bounds on `minEigenvalue`. -/
@[simp, grind =] lemma le_minEigenvalue_iff {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} {hP : P.IsHermitian} {c : ℝ} :
    c ≤ minEigenvalue hP ↔ ∀ i : Fin n, c ≤ hP.eigenvalues i :=
  ⟨fun h i ↦ h.trans (minEigenvalue_le hP i), fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

/-- The minimum eigenvalue of a positive-definite real matrix (`n ≥ 1`) is strictly positive. -/
theorem minEigenvalue_pos_of_posDef {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    0 < minEigenvalue hP.isHermitian :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ eigenvalue_pos_of_posDef hP i

/-- Quadratic energy lower bound `(λ_min(P) / 2) * ‖z‖ ^ 2 ≤ quadraticEnergy P z` for
positive-definite `P`. -/
theorem half_minEigenvalue_mul_norm_sq_le_quadraticEnergy {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    (minEigenvalue hP.isHermitian / 2) * ‖z‖ ^ 2 ≤ quadraticEnergy P z := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := (hP.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hP.isHermitian.eigenvalues
  let v : Fin n → ℝ := Uᵀ *ᵥ z.ofLp
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
  have hspec : P = U * Matrix.diagonal μ * Uᵀ := by
    have hs := hP.isHermitian.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, mul_assoc] using hs
  have hv_norm : ‖z‖ ^ 2 = ∑ i, (v i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hvdot : dotProduct v v = dotProduct z.ofLp z.ofLp := by
      dsimp only [v]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
        Matrix.one_mulVec]
    have hnorm_dot : ∑ i, ‖z.ofLp i‖ ^ 2 = dotProduct z.ofLp z.ofLp := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hnorm_dot, ← hvdot]
    simp [dotProduct, sq]
  have hquad : dotProduct z.ofLp (P *ᵥ z.ofLp) = ∑ i, μ i * (v i) ^ 2 := by
    have hmul : P *ᵥ z.ofLp = U *ᵥ (Matrix.diagonal μ *ᵥ v) := by
      rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change dotProduct v (Matrix.diagonal μ *ᵥ v) = ∑ i, μ i * (v i) ^ 2
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum : minEigenvalue hP.isHermitian * ∑ i, (v i) ^ 2 ≤ ∑ i, μ i * (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (minEigenvalue_le hP.isHermitian i) (sq_nonneg _)
  rw [quadraticEnergy_def, hquad, hv_norm]
  linarith

/-- Energy sublevel set `𝕊 = {x ∈ ℝⁿ | E(x) ≤ ℓ}` (`Definition 4`). -/
def energySublevel {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (ell : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | quadraticEnergy P x ≤ ell}

/-- Definitional unfolding of `energySublevel`. -/
lemma energySublevel_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (ell : ℝ) :
    energySublevel P ell = {x | quadraticEnergy P x ≤ ell} := rfl

/-- Membership characterization for `energySublevel`. -/
@[simp, grind =] lemma mem_energySublevel_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {ell : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ energySublevel P ell ↔ quadraticEnergy P x ≤ ell := Iff.rfl

/-- Sufficient condition ensuring `𝕊 = {x | E(x) ≤ ℓ} ⊆ 𝔻₀ = Metric.closedBall 0 r₀`:
whenever `P` is positive definite, `0 ≤ r₀`, and `ℓ ≤ (λ_min(P) / 2) * r₀ ^ 2`. -/
theorem energySublevel_subset_closedBall_of_posDef {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {r₀ ell : ℝ}
    (hr₀ : 0 ≤ r₀) (hell : ell ≤ (minEigenvalue hP.isHermitian / 2) * r₀ ^ 2) :
    energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
  intro z hz
  rw [mem_energySublevel_iff] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hlow := half_minEigenvalue_mul_norm_sq_le_quadraticEnergy hP z
  have hpos : 0 < minEigenvalue hP.isHermitian / 2 := by
    linarith [minEigenvalue_pos_of_posDef hP]
  have hsq : ‖z‖ ^ 2 ≤ r₀ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg z) hr₀).mp hsq

/-- General forward invariance of a set `S` under a map `T_map : E → E` (`Definition 4`). -/
def IsForwardInvariantSet {E : Type*} (T_map : E → E) (S : Set E) : Prop :=
  ∀ x ∈ S, T_map x ∈ S

/-- Definitional unfolding of `IsForwardInvariantSet`. -/
lemma isForwardInvariantSet_def {E : Type*} (T_map : E → E) (S : Set E) :
    IsForwardInvariantSet T_map S = ∀ x ∈ S, T_map x ∈ S := rfl

/-- Characterization of `IsForwardInvariantSet`. -/
@[simp, grind =] lemma isForwardInvariantSet_iff {E : Type*} {T_map : E → E} {S : Set E} :
    IsForwardInvariantSet T_map S ↔ ∀ x ∈ S, T_map x ∈ S := Iff.rfl

/-- Forward invariance of the energy sublevel set `𝕊 = {x | E(x) ≤ ℓ}` under `N`-step
simulator propagation `φ_N(NΔt, ·)` (`Definition 4`). -/
def IsEnergyForwardInvariant {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (Δt ell : ℝ) : Prop :=
  IsForwardInvariantSet (simIterate Φ N Δt) (energySublevel P ell)

/-- Definitional unfolding of `IsEnergyForwardInvariant`. -/
lemma isEnergyForwardInvariant_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (Δt ell : ℝ) :
    IsEnergyForwardInvariant P Φ N Δt ell =
      IsForwardInvariantSet (simIterate Φ N Δt) (energySublevel P ell) := rfl

/-- Characterization of `IsEnergyForwardInvariant`. -/
@[simp, grind =] lemma isEnergyForwardInvariant_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {N : ℕ} {Δt ell : ℝ} :
    IsEnergyForwardInvariant P Φ N Δt ell ↔
      ∀ x ∈ energySublevel P ell, quadraticEnergy P (simIterate Φ N Δt x) ≤ ell := Iff.rfl

/-- **Theorem 9 (`Verification of Forward Invariant`, local-domain general repaired statement)**:
if `S_δ` is a finite `δ`-cover of `𝕊 = {x | E(x) ≤ ℓ} ⊆ 𝔻₀`, `f` is affinely bounded on `D`
containing all RK4 stages along the first `N` iterates from every `x ∈ 𝕊`, every sample
`x_δ ∈ S_δ` satisfies `E[φ_N(NΔt, x_δ)] ≤ ℓ - γ`, and
`k_E * (k r₀ e^{-λ(NΔt)}) * √(2 k r₀ e^{-λ(NΔt)} a δ + 2 k r₀ e^{-λ(NΔt)} b) ≤ γ`, then `𝕊` is
forward invariant under `φ_N(NΔt, ·)`. -/
theorem isEnergyForwardInvariant_of_deltaCover_scaled_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D S_delta : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ ell γ : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hstage : ∀ x ∈ energySublevel P ell, ∀ m < N,
      RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta (energySublevel P ell) δ)
    (hsample : ∀ x_delta ∈ S_delta,
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ ell - γ)
    (hmargin : maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤ γ) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell := by
  intro x hx
  rw [mem_energySublevel_iff]
  obtain ⟨x_delta, hxδ_mem, hdiff⟩ :=
    exists_deltaSample_energy_diff_le_scaled_along hP hL hΔt hf hstage hΦ hS_sub hcov hx
  have hs := hsample x_delta hxδ_mem
  have hle : quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ γ :=
    (le_abs_self _).trans (hdiff.trans hmargin)
  linarith

/-- **Theorem 9 (`Verification of Forward Invariant`, general repaired statement)**:
global version of `isEnergyForwardInvariant_of_deltaCover_scaled_along`. -/
theorem isEnergyForwardInvariant_of_deltaCover_scaled {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S_delta : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ ell γ : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta (energySublevel P ell) δ)
    (hsample : ∀ x_delta ∈ S_delta,
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ ell - γ)
    (hmargin : maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤ γ) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell :=
  isEnergyForwardInvariant_of_deltaCover_scaled_along hP hL hΔt hf
    (fun _ _ _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hS_sub hcov hsample hmargin

/-- **Theorem 9 (`Verification of Forward Invariant`, local-domain `k r₀ e^{-λ(NΔt)} ≤ 1`
regime)**: local-domain version of `isEnergyForwardInvariant_of_deltaCover`. -/
theorem isEnergyForwardInvariant_of_deltaCover_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D S_delta : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ ell γ : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hstage : ∀ x ∈ energySublevel P ell, ∀ m < N,
      RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta (energySublevel P ell) δ)
    (hsample : ∀ x_delta ∈ S_delta,
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ ell - γ)
    (hmargin : maxEigenvalue hP.isHermitian *
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤ γ) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell := by
  intro x hx
  rw [mem_energySublevel_iff]
  obtain ⟨x_delta, hxδ_mem, hdiff⟩ :=
    exists_deltaSample_energy_diff_le_along hP hL hΔt hf hstage hΦ hsmall hS_sub hcov hx
  have hs := hsample x_delta hxδ_mem
  have hle : quadraticEnergy P (simIterate (rk4Step f) N Δt x) -
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ γ :=
    (le_abs_self _).trans (hdiff.trans hmargin)
  linarith

/-- **Theorem 9 (`Verification of Forward Invariant`, `k r₀ e^{-λ(NΔt)} ≤ 1` regime)**:
when `k * r₀ * exp(-λ * (N * Δt)) ≤ 1`, the `k_E`-scaled margin condition
`k_E * √(2 k r₀ e^{-λ(NΔt)} a δ + 2 k r₀ e^{-λ(NΔt)} b) ≤ γ` (matching Eq. `(47)`,
lines 754–756 of the paper's proof) implies forward invariance of `𝕊`. -/
theorem isEnergyForwardInvariant_of_deltaCover {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S_delta : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ ell γ : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta (energySublevel P ell) δ)
    (hsample : ∀ x_delta ∈ S_delta,
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ ell - γ)
    (hmargin : maxEigenvalue hP.isHermitian *
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤ γ) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell :=
  isEnergyForwardInvariant_of_deltaCover_along hP hL hΔt hf
    (fun _ _ _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hsmall hS_sub hcov hsample hmargin

/-- **Theorem 9 (`Verification of Forward Invariant`, local-domain `k_E ≤ 1` specialization)**:
local-domain version of `isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one`. -/
theorem isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D S_delta : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ ell γ : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hstage : ∀ x ∈ energySublevel P ell, ∀ m < N,
      RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hkE1 : maxEigenvalue hP.isHermitian ≤ 1)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta (energySublevel P ell) δ)
    (hsample : ∀ x_delta ∈ S_delta,
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ ell - γ)
    (hmargin : Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤ γ) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell := by
  have hmargin' : maxEigenvalue hP.isHermitian *
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤ γ := by
    calc
      maxEigenvalue hP.isHermitian * Real.sqrt _
          ≤ 1 * Real.sqrt _ :=
        mul_le_mul_of_nonneg_right hkE1 (Real.sqrt_nonneg _)
      _ = Real.sqrt _ := one_mul _
      _ ≤ γ := hmargin
  exact isEnergyForwardInvariant_of_deltaCover_along hP hL hΔt hf hstage hΦ hsmall hS_sub hcov
    hsample hmargin'

/-- **Theorem 9 (`Verification of Forward Invariant`, `k_E ≤ 1` specialization)**:
when both `k * r₀ * exp(-λ * (N * Δt)) ≤ 1` and `k_E ≤ 1` (as in `Examples 5–8` where `P = I₁`
and `k_E = 1`), the paper's unscaled inequality
`√(2 k r₀ e^{-λ(NΔt)} a δ + 2 k r₀ e^{-λ(NΔt)} b) ≤ γ` (`eq:gamma_cond_02`) implies forward
invariance of `𝕊`. -/
theorem isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S_delta : Set (EuclideanSpace ℝ (Fin n))}
    {L M Δt r₀ k lam δ ell γ : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hkE1 : maxEigenvalue hP.isHermitian ≤ 1)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover S_delta (energySublevel P ell) δ)
    (hsample : ∀ x_delta ∈ S_delta,
      quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤ ell - γ)
    (hmargin : Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤ γ) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell :=
  isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one_along hP hL hΔt hf
    (fun _ _ _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hsmall hkE1 hS_sub hcov hsample hmargin

/-- Maximum terminal energy `max_{x_δ ∈ S_δ} E[φ_N(NΔt, x_δ)]` over a nonempty finite sample
set `samples` (`Algorithm 1`, line 5). -/
noncomputable def maxSampleEnergy {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (Δt : ℝ) (samples : Finset (EuclideanSpace ℝ (Fin n)))
    (hne : samples.Nonempty) : ℝ :=
  samples.sup' hne fun x ↦ quadraticEnergy P (simIterate Φ N Δt x)

/-- Definitional unfolding of `maxSampleEnergy`. -/
lemma maxSampleEnergy_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (Δt : ℝ) (samples : Finset (EuclideanSpace ℝ (Fin n)))
    (hne : samples.Nonempty) :
    maxSampleEnergy P Φ N Δt samples hne =
      samples.sup' hne fun x ↦ quadraticEnergy P (simIterate Φ N Δt x) := rfl

/-- Sample energy margin `γ = ℓ - max_{x_δ ∈ S_δ} E[φ_N(NΔt, x_δ)]` (`Algorithm 1`, line 5). -/
noncomputable def gammaMargin {n : ℕ} (ell : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (Δt : ℝ) (samples : Finset (EuclideanSpace ℝ (Fin n)))
    (hne : samples.Nonempty) : ℝ :=
  ell - maxSampleEnergy P Φ N Δt samples hne

/-- Definitional unfolding of `gammaMargin`. -/
lemma gammaMargin_def {n : ℕ} (ell : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (Δt : ℝ) (samples : Finset (EuclideanSpace ℝ (Fin n)))
    (hne : samples.Nonempty) :
    gammaMargin ell P Φ N Δt samples hne =
      ell - maxSampleEnergy P Φ N Δt samples hne := rfl

/-- **Algorithm 1 (`\label{ALG:stability_check}`, local-domain soundness of finite-sample
verification)**: when `samples` forms a `δ`-cover of `𝕊 ⊆ 𝔻₀`, `f` is affinely bounded on `D`
containing all RK4 stages along the first `N` iterates from every `x ∈ 𝕊`, and the scaled
margin inequality holds for `γ = ℓ - max_{x_δ} E[φ_N(NΔt, x_δ)]`, Algorithm 1's acceptance
branch certifies that `𝕊` is forward invariant. -/
theorem algorithm1_sound_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {samples : Finset (EuclideanSpace ℝ (Fin n))} (hne : samples.Nonempty)
    {L M Δt r₀ k lam δ ell : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hstage : ∀ x ∈ energySublevel P ell, ∀ m < N,
      RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover (samples : Set (EuclideanSpace ℝ (Fin n))) (energySublevel P ell) δ)
    (hmargin : maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      gammaMargin ell P (rk4Step f) N Δt samples hne) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell := by
  refine isEnergyForwardInvariant_of_deltaCover_scaled_along hP hL hΔt hf hstage hΦ hS_sub hcov
    (fun x_delta hxδ ↦ ?_) hmargin
  have hxδ_fin : x_delta ∈ samples := Finset.mem_coe.mp hxδ
  have hle : quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤
      maxSampleEnergy P (rk4Step f) N Δt samples hne :=
    Finset.le_sup' (fun x ↦ quadraticEnergy P (simIterate (rk4Step f) N Δt x)) hxδ_fin
  rw [gammaMargin_def]
  linarith

/-- **Algorithm 1 (`\label{ALG:stability_check}`, soundness of finite-sample verification)**:
global version of `algorithm1_sound_along`. -/
theorem algorithm1_sound {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {samples : Finset (EuclideanSpace ℝ (Fin n))} (hne : samples.Nonempty)
    {L M Δt r₀ k lam δ ell : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover (samples : Set (EuclideanSpace ℝ (Fin n))) (energySublevel P ell) δ)
    (hmargin : maxEigenvalue hP.isHermitian * (k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt))) *
      Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      gammaMargin ell P (rk4Step f) N Δt samples hne) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell :=
  algorithm1_sound_along hP hne hL hΔt hf
    (fun _ _ _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hS_sub hcov hmargin

/-- **Algorithm 1 (`\label{ALG:stability_check}`, local-domain unscaled specialization for
`k r₀ e^{-λ(NΔt)} ≤ 1`, `k_E ≤ 1`)**: local-domain version of `algorithm1_sound_unscaled`. -/
theorem algorithm1_sound_unscaled_along {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {samples : Finset (EuclideanSpace ℝ (Fin n))} (hne : samples.Nonempty)
    {L M Δt r₀ k lam δ ell : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hstage : ∀ x ∈ energySublevel P ell, ∀ m < N,
      RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hkE1 : maxEigenvalue hP.isHermitian ≤ 1)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover (samples : Set (EuclideanSpace ℝ (Fin n))) (energySublevel P ell) δ)
    (hmargin : Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      gammaMargin ell P (rk4Step f) N Δt samples hne) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell := by
  refine isEnergyForwardInvariant_of_deltaCover_of_maxEigenvalue_le_one_along hP hL hΔt hf hstage
    hΦ hsmall hkE1 hS_sub hcov (fun x_delta hxδ ↦ ?_) hmargin
  have hxδ_fin : x_delta ∈ samples := Finset.mem_coe.mp hxδ
  have hle : quadraticEnergy P (simIterate (rk4Step f) N Δt x_delta) ≤
      maxSampleEnergy P (rk4Step f) N Δt samples hne :=
    Finset.le_sup' (fun x ↦ quadraticEnergy P (simIterate (rk4Step f) N Δt x)) hxδ_fin
  rw [gammaMargin_def]
  linarith

/-- **Algorithm 1 (`\label{ALG:stability_check}`, unscaled specialization for
`k r₀ e^{-λ(NΔt)} ≤ 1`, `k_E ≤ 1`)**: soundness using the paper's unscaled inequality
`eq:gamma_cond_02`. -/
theorem algorithm1_sound_unscaled {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {samples : Finset (EuclideanSpace ℝ (Fin n))} (hne : samples.Nonempty)
    {L M Δt r₀ k lam δ ell : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M)
    (hΦ : IsExpStableSimulatorOn (rk4Step f) Δt r₀ k lam N)
    (hsmall : k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) ≤ 1)
    (hkE1 : maxEigenvalue hP.isHermitian ≤ 1)
    (hS_sub : energySublevel P ell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀)
    (hcov : IsDeltaCover (samples : Set (EuclideanSpace ℝ (Fin n))) (energySublevel P ell) δ)
    (hmargin : Real.sqrt
        (2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpA L (rk4Amplification L Δt) N * δ +
          2 * k * r₀ * Real.exp (-lam * ((N : ℝ) * Δt)) *
            multiStepAmpB L (rk4Amplification L Δt) M N) ≤
      gammaMargin ell P (rk4Step f) N Δt samples hne) :
    IsEnergyForwardInvariant P (rk4Step f) N Δt ell :=
  algorithm1_sound_unscaled_along hP hne hL hΔt hf
    (fun _ _ _ _ ↦ (rk4StagesIn_univ f Δt _).2 trivial)
    hΦ hsmall hkE1 hS_sub hcov hmargin

end ForwardInvarianceDefsAndThm9

/-! ### Examples 7–8 and Remark 3 -/

section Examples7And8Remark3

/-- **Example 7 (`\label{example:gamma_bound}`, `δ = 0` minimum `γ` bound at `N = 300`, `T = 3`)**:
`0.210 < √(8 e^{-9} b) < 0.212`. -/
theorem example7_min_gamma_300_bounds :
    210 / 1000 < Real.sqrt (8 * Real.exp (-9) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300) ∧
      Real.sqrt (8 * Real.exp (-9) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300) < 212 / 1000 := by
  obtain ⟨hb_low, hb_high⟩ := expScaledAmpB_sgnCubic_300_bounds
  constructor
  · have hsq : (210 / 1000 : ℝ) ^ 2 < 8 * Real.exp (-9) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 := by
      linarith [show (210 / 1000 : ℝ) ^ 2 < 444 / 10000 by norm_num]
    calc
      (210 / 1000 : ℝ) = Real.sqrt ((210 / 1000 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (8 * Real.exp (-9) *
            multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  · have hsq : 8 * Real.exp (-9) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300 <
        (212 / 1000 : ℝ) ^ 2 := by
      linarith [show (449 / 10000 : ℝ) < (212 / 1000 : ℝ) ^ 2 by norm_num]
    calc
      Real.sqrt (8 * Real.exp (-9) *
          multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 300)
          < Real.sqrt ((212 / 1000 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 212 / 1000 := Real.sqrt_sq (by norm_num)

private lemma exp_twelve_bounds : 162557 < Real.exp 12 ∧ Real.exp 12 < 163277 := by
  have hexp12 : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp12]
  constructor
  · calc
      (162557 : ℝ) < (27182 / 10000 : ℝ) ^ 12 := by norm_num
      _ < Real.exp 1 ^ 12 := by
        gcongr
        exact (by norm_num : (27182 / 10000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  · calc
      Real.exp 1 ^ 12 < (27183 / 10000 : ℝ) ^ 12 := by
        gcongr
        exact Real.exp_one_lt_d9.trans (by norm_num)
      _ < 163277 := by norm_num

private lemma exp_three_bounds : 2007 / 100 < Real.exp 3 ∧ Real.exp 3 < 2011 / 100 := by
  have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp3]
  constructor
  · calc
      (2007 / 100 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := by
        gcongr
        exact (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  · calc
      Real.exp 1 ^ 3 < (2719 / 1000 : ℝ) ^ 3 := by
        gcongr
        exact Real.exp_one_lt_d9.trans (by norm_num)
      _ < 2011 / 100 := by norm_num

private lemma sgnCubic_step_le_exp_400 :
    1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) ≤ Real.exp (3 / 400) := by
  have heq : 1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) =
      ∑ m ∈ Finset.range 5, ((3 / 400 : ℝ) ^ m / m.factorial) := by
    rw [rk4Amplification_def]
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [heq]
  exact Real.sum_le_exp_of_nonneg (by positivity) 5

private lemma multiStepAmpA_sgnCubic_400_bounds :
    2006 / 100 < multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 400 ∧
      multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 400 < 2011 / 100 := by
  have hq_bounds := one_add_mul_rk4Amplification_sgnCubic_bounds
  have hq_le_exp := sgnCubic_step_le_exp_400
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
  have hcast : ((400 : ℕ) : ℝ) * (3 / 400) = 3 := by norm_num
  have hexp3_eq : Real.exp (3 / 400) ^ 400 = Real.exp 3 := by
    rw [← Real.exp_nat_mul, hcast]
  obtain ⟨he_low, he_high⟩ := exp_three_bounds
  have hupper : q ^ 400 < 2011 / 100 := by
    calc
      q ^ 400 ≤ Real.exp (3 / 400) ^ 400 := pow_le_pow_left₀ hq0 hq_le_exp 400
      _ = Real.exp 3 := hexp3_eq
      _ < 2011 / 100 := he_high
  have hlower : 2006 / 100 < q ^ 400 := by
    have hq_ge : Real.exp (3 / 400) / (1 + 1 / 10 ^ 12) ≤ q := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / (10 : ℝ) ^ 12 ≤ q * (1 / 10 ^ 12) := by nlinarith
      linarith
    have hden_le : (1 + 1 / (10 : ℝ) ^ 12) ^ 400 ≤ 1000001 / 1000000 := by
      have hbase : 1 + 1 / (10 : ℝ) ^ 12 ≤ Real.exp (1 / 10 ^ 12) := by
        linarith [Real.add_one_le_exp (1 / (10 : ℝ) ^ 12)]
      have h1 : (1 + 1 / (10 : ℝ) ^ 12) ^ 400 ≤ Real.exp (400 * (1 / 10 ^ 12)) := by
        calc
          (1 + 1 / (10 : ℝ) ^ 12) ^ 400 ≤ Real.exp (1 / 10 ^ 12) ^ 400 :=
            pow_le_pow_left₀ (by norm_num) hbase 400
          _ = Real.exp (400 * (1 / 10 ^ 12)) := by rw [← Real.exp_nat_mul]; norm_num
      have h2 := Real.exp_bound' (x := (400 * (1 / (10 : ℝ) ^ 12))) (by positivity) (by norm_num)
        (n := 2) (by omega)
      refine h1.trans (h2.trans ?_)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc
      (2006 / 100 : ℝ) < (2007 / 100) / (1000001 / 1000000) := by norm_num
      _ < Real.exp 3 / (1000001 / 1000000) :=
        div_lt_div_of_pos_right he_low (by positivity)
      _ ≤ Real.exp (3 / 400) ^ 400 / (1 + 1 / 10 ^ 12) ^ 400 := by
        rw [← hexp3_eq]
        exact div_le_div_of_nonneg_left (pow_nonneg (Real.exp_nonneg _) _) (by positivity) hden_le
      _ = (Real.exp (3 / 400) / (1 + 1 / 10 ^ 12)) ^ 400 := by rw [div_pow]
      _ ≤ q ^ 400 := pow_le_pow_left₀ (by positivity) hq_ge 400
  exact ⟨hlower, hupper⟩

/-- **Example 7 (`\label{example:gamma_bound}`, `8 e^{-12} a` at `N = 400`, `T = 4`)**:
`8 e^{-12} a < 0.001` (printed as `0.0009` in the paper). -/
theorem example7_scaledAmpA_400_lt :
    8 * Real.exp (-12) *
      multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 400 < 1 / 1000 := by
  obtain ⟨_, ha_high⟩ := multiStepAmpA_sgnCubic_400_bounds
  obtain ⟨he_low, _⟩ := exp_twelve_bounds
  rw [Real.exp_neg]
  generalize multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 400 = A at ha_high ⊢
  calc
    8 * (Real.exp 12)⁻¹ * A = 8 * A / Real.exp 12 := by ring
    _ < 8 * (2011 / 100) / Real.exp 12 :=
      div_lt_div_of_pos_right (by linarith) (Real.exp_pos 12)
    _ < 8 * (2011 / 100) / 162557 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) he_low
    _ < 1 / 1000 := by norm_num

/-- **Example 7 (`\label{example:gamma_bound}`, `8 e^{-12} b` at `N = 400`, `T = 4`)**:
`0.0049 < 8 e^{-12} b < 0.0051` (printed as `0.005` in the paper). -/
theorem example7_scaledAmpB_400_bounds :
    49 / 10000 < 8 * Real.exp (-12) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 400 ∧
      8 * Real.exp (-12) *
        multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 400 < 51 / 10000 := by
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
  have hb_eq : multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 400 =
      (16 / 3 : ℝ) *
        (multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 400 - 1) := by
    rw [multiStepAmpB_eq_div hLα 400, multiStepAmpA_def]
    exact hdiv _
  obtain ⟨ha_low, ha_high⟩ := multiStepAmpA_sgnCubic_400_bounds
  generalize multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 400 = A
    at hb_eq ha_low ha_high
  generalize multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 400 = B at hb_eq ⊢
  have hb_low : 1016 / 10 < B := by rw [hb_eq]; linarith
  have hb_high : B < 1020 / 10 := by rw [hb_eq]; linarith
  obtain ⟨he_low, he_high⟩ := exp_twelve_bounds
  rw [Real.exp_neg]
  constructor
  · calc
      (49 / 10000 : ℝ) < 8 * (1016 / 10) / 163277 := by norm_num
      _ < 8 * (1016 / 10) / Real.exp 12 :=
        div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 12) he_high
      _ < 8 * B / Real.exp 12 :=
        div_lt_div_of_pos_right (by linarith) (Real.exp_pos 12)
      _ = 8 * (Real.exp 12)⁻¹ * B := by ring
  · calc
      8 * (Real.exp 12)⁻¹ * B = 8 * B / Real.exp 12 := by ring
      _ < 8 * (1020 / 10) / Real.exp 12 :=
        div_lt_div_of_pos_right (by linarith) (Real.exp_pos 12)
      _ < 8 * (1020 / 10) / 162557 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) he_low
      _ < 51 / 10000 := by norm_num

/-- **Remark 3 (Parameter conservatism for `k` and `λ`, continuous-time flow)**:
overestimating `k` (`k₁ ≤ k₂`) and underestimating `λ` (`0 < λ₂ ≤ λ₁`) preserves
`IsExpStableFlowOn`. -/
theorem isExpStableFlowOn_mono {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → ℝ → E → E} {r₀ k₁ k₂ lam₁ lam₂ : ℝ}
    (hφ : IsExpStableFlowOn φ r₀ k₁ lam₁)
    (hk : k₁ ≤ k₂) (hlam₂_pos : 0 < lam₂) (hlam : lam₂ ≤ lam₁) :
    IsExpStableFlowOn φ r₀ k₂ lam₂ := by
  obtain ⟨hr₀, hk₁, _, hdecay⟩ := hφ
  refine ⟨hr₀, hk₁.trans hk, hlam₂_pos, fun x₀ hx₀ t₀ t ht₀ htt ↦ ?_⟩
  have hdt : 0 ≤ t - t₀ := sub_nonneg.mpr htt
  have hexp : Real.exp (-lam₁ * (t - t₀)) ≤ Real.exp (-lam₂ * (t - t₀)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hk₁0 : 0 ≤ k₁ := zero_le_one.trans hk₁
  have hk₂0 : 0 ≤ k₂ := hk₁0.trans hk
  calc
    ‖φ t t₀ x₀‖ ≤ k₁ * ‖x₀‖ * Real.exp (-lam₁ * (t - t₀)) := hdecay x₀ hx₀ t₀ t ht₀ htt
    _ ≤ k₂ * ‖x₀‖ * Real.exp (-lam₂ * (t - t₀)) := by gcongr

/-- **Remark 3 (Parameter conservatism for `k` and `λ`, numerical simulator)**:
overestimating `k` (`k₁ ≤ k₂`) and underestimating `λ` (`0 < λ₂ ≤ λ₁`) with `0 ≤ N * Δt`
preserves `IsExpStableSimulatorOn`. -/
theorem isExpStableSimulatorOn_mono {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ → E → E} {Δt r₀ k₁ k₂ lam₁ lam₂ : ℝ} {N : ℕ}
    (hΦ : IsExpStableSimulatorOn Φ Δt r₀ k₁ lam₁ N)
    (hNΔt : 0 ≤ (N : ℝ) * Δt) (hk : k₁ ≤ k₂) (hlam₂_pos : 0 < lam₂) (hlam : lam₂ ≤ lam₁) :
    IsExpStableSimulatorOn Φ Δt r₀ k₂ lam₂ N := by
  obtain ⟨hr₀, hk₁, _, hdecay⟩ := hΦ
  refine ⟨hr₀, hk₁.trans hk, hlam₂_pos, fun x₀ hx₀ ↦ ?_⟩
  have hexp : Real.exp (-lam₁ * ((N : ℝ) * Δt)) ≤ Real.exp (-lam₂ * ((N : ℝ) * Δt)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hk₁0 : 0 ≤ k₁ := zero_le_one.trans hk₁
  have hk₂0 : 0 ≤ k₂ := hk₁0.trans hk
  calc
    ‖simIterate Φ N Δt x₀‖ ≤ k₁ * ‖x₀‖ * Real.exp (-lam₁ * ((N : ℝ) * Δt)) := hdecay x₀ hx₀
    _ ≤ k₂ * ‖x₀‖ * Real.exp (-lam₂ * ((N : ℝ) * Δt)) := by gcongr

/-- **Example 8 (`k_E = 1` for `P = I₁`)**: the maximum eigenvalue of the `1 × 1` identity matrix
is `1`. -/
theorem maxEigenvalue_one_fin1 :
    maxEigenvalue (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) = 1 := by
  let hH : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := Matrix.isHermitian_one
  have heig0 : hH.eigenvalues 0 = 1 := by
    rw [hH.eigenvalues_eq 0, Matrix.one_mulVec, RCLike.re_to_real, star_trivial]
    have hnorm := hH.eigenvectorBasis.orthonormal.1 0
    have hnorm_sq : ‖hH.eigenvectorBasis 0‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hnorm_sq
    refine Eq.trans ?_ hnorm_sq
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  refine le_antisymm ?_ ?_
  · rw [maxEigenvalue_le_iff]
    intro i
    fin_cases i
    exact heig0.le
  · exact heig0 ▸ le_maxEigenvalue hH 0

/-- **Example 8 (`𝕊 = {x | E(x) ≤ (k_E r₀^2) / 2} = 𝔻₀`)**: for `n = 1`, `P = I₁`, `k_E = 1`,
`r₀ = 3 / 2`, and `ℓ = (1 * (3 / 2)^2) / 2 = 9 / 8`, the energy sublevel set `𝕊` coincides
with `Metric.closedBall 0 (3 / 2)`. -/
theorem energySublevel_one_fin1_eq_closedBall :
    energySublevel (1 : Matrix (Fin 1) (Fin 1) ℝ) ((1 * (3 / 2 : ℝ) ^ 2) / 2) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (3 / 2) := by
  ext z
  rw [mem_energySublevel_iff, Metric.mem_closedBall, dist_zero_right,
    quadraticEnergy_one_eq_half_norm_sq]
  constructor
  · intro hz
    have hsq : ‖z‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg z) (by norm_num)).mp hsq
  · intro hz
    have hsq : ‖z‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    linarith

/-- Uniform `(M + 1)`-point grid on `[-3/2, 3/2]` in `EuclideanSpace ℝ (Fin 1)` (`Example 8`). -/
noncomputable def example8GridPoint (M : ℕ) (j : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ -(3 / 2 : ℝ) + 3 * (j : ℝ) / (M : ℝ))

/-- Definitional unfolding of `example8GridPoint`. -/
lemma example8GridPoint_def (M : ℕ) (j : ℕ) :
    example8GridPoint M j =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ -(3 / 2 : ℝ) + 3 * (j : ℝ) / (M : ℝ)) := rfl

/-- Finite `δ`-sample set `𝕊_δ` of `M + 1` points in `[-3/2, 3/2]` (`Example 8`). -/
noncomputable def example8SampleSet (M : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  (Finset.image (example8GridPoint M) (Finset.range (M + 1)) : Set (EuclideanSpace ℝ (Fin 1)))

/-- Definitional unfolding of `example8SampleSet`. -/
lemma example8SampleSet_def (M : ℕ) :
    example8SampleSet M =
      (Finset.image (example8GridPoint M) (Finset.range (M + 1)) :
        Set (EuclideanSpace ℝ (Fin 1))) :=
  rfl

/-- **Example 8 (Uniform `δ`-grid coverage on `[-3/2, 3/2]`)**: for any `M ≥ 1` and
`δ ≥ 3 / (2 * M)` (i.e. sample spacing `3 / M ≤ 2 * δ`), `example8SampleSet M` is a finite
`δ`-cover of `energySublevel (1 : Matrix (Fin 1) (Fin 1) ℝ) ((1 * (3 / 2)^2) / 2)`. -/
theorem example8_uniform_grid_isDeltaCover {M : ℕ} (hM : 1 ≤ M) {δ : ℝ}
    (hδ : 3 / (2 * (M : ℝ)) ≤ δ) :
    IsDeltaCover (example8SampleSet M)
      (energySublevel (1 : Matrix (Fin 1) (Fin 1) ℝ) ((1 * (3 / 2 : ℝ) ^ 2) / 2)) δ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨Finset.finite_toSet _, ?_, ?_⟩
  · intro z hz
    rw [energySublevel_one_fin1_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
    simp only [example8SampleSet, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨j, hj_lt, rfl⟩ := hz
    have hj_le : (j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj_lt)
    have hnorm : ‖example8GridPoint M j‖ = |-(3 / 2 : ℝ) + 3 * (j : ℝ) / (M : ℝ)| := by
      simp [example8GridPoint, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_le]
    have hdiv_nn : 0 ≤ 3 * (j : ℝ) / (M : ℝ) := by positivity
    have hdiv_le : 3 * (j : ℝ) / (M : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hM_pos]
      linarith
    constructor <;> linarith
  · intro x hx
    rw [energySublevel_one_fin1_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at hx
    have hx_norm : ‖x‖ = |x.ofLp 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hx_norm, abs_le] at hx
    let u : ℝ := (x.ofLp 0 + 3 / 2) * (M : ℝ) / 3
    have hu_nn : 0 ≤ u := by
      dsimp only [u]
      have : 0 ≤ x.ofLp 0 + 3 / 2 := by linarith [hx.1]
      positivity
    have hu_le : u ≤ (M : ℝ) := by
      dsimp only [u]
      rw [div_le_iff₀ (by norm_num)]
      have : x.ofLp 0 + 3 / 2 ≤ 3 := by linarith [hx.2]
      nlinarith
    let j : ℕ := min (Nat.floor (u + 1 / 2)) M
    have hj_le_M : j ≤ M := min_le_right _ _
    have hj_mem : example8GridPoint M j ∈ example8SampleSet M := by
      simp only [example8SampleSet, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      exact ⟨j, Nat.lt_succ_of_le hj_le_M, rfl⟩
    refine ⟨example8GridPoint M j, hj_mem, ?_⟩
    have hdist_eq : dist x (example8GridPoint M j) =
        |x.ofLp 0 - (-(3 / 2 : ℝ) + 3 * (j : ℝ) / (M : ℝ))| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp [example8GridPoint, Real.sqrt_sq_eq_abs]
    rw [hdist_eq]
    have hdiff_id : x.ofLp 0 - (-(3 / 2 : ℝ) + 3 * (j : ℝ) / (M : ℝ)) =
        (3 / (M : ℝ)) * (u - (j : ℝ)) := by
      dsimp only [u]
      field_simp
      ring
    have huj_abs : |u - (j : ℝ)| ≤ 1 / 2 := by
      rcases le_or_gt (Nat.floor (u + 1 / 2)) M with hfl | hfl
      · have hj_eq : (j : ℝ) = (Nat.floor (u + 1 / 2) : ℝ) := by
          simp [j, Nat.min_eq_left hfl]
        rw [hj_eq]
        have hfl_le : (Nat.floor (u + 1 / 2) : ℝ) ≤ u + 1 / 2 :=
          Nat.floor_le (by linarith)
        have hlt_fl : u + 1 / 2 < (Nat.floor (u + 1 / 2) : ℝ) + 1 :=
          Nat.lt_floor_add_one (u + 1 / 2)
        rw [abs_le]
        constructor <;> linarith
      · have hj_eq : (j : ℝ) = (M : ℝ) := by
          simp [j, Nat.min_eq_right hfl.le]
        rw [hj_eq]
        have hM_le_fl : (M : ℝ) + 1 ≤ (Nat.floor (u + 1 / 2) : ℝ) := by
          exact_mod_cast hfl
        have hfl_le : (Nat.floor (u + 1 / 2) : ℝ) ≤ u + 1 / 2 :=
          Nat.floor_le (by linarith)
        rw [abs_le]
        constructor <;> linarith
    rw [hdiff_id, abs_mul, abs_of_pos (by positivity : 0 < 3 / (M : ℝ))]
    calc
      (3 / (M : ℝ)) * |u - (j : ℝ)| ≤ (3 / (M : ℝ)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left huj_abs (by positivity)
      _ = 3 / (2 * (M : ℝ)) := by ring
      _ ≤ δ := hδ

end Examples7And8Remark3

end Papers.arxiv_2311_11372
