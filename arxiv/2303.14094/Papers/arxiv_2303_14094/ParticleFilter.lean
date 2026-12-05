module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Karim Dahia, Bruno Hérissé,
   Frédéric Jean, "Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear
   syst", arXiv:2303.14094 (v1), https://arxiv.org/abs/2303.14094v1, DOI:
   https://doi.org/10.1109/CDC.2018.8619640. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14094.System
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Particle Filtering with Adaptive Resampling

This module formalizes Section 4 and Algorithm 1 of Flayac, Dahia, Hérissé, and Jean
(`arXiv:2303.14094v1`):
normalized nonnegative particle weights, the empirical weighted Dirac mixture `μ_k^N`, the
particle empirical mean `x̂_k^N` and its identity with the Bochner expectation `∫ x, x ∂μ_k^N`,
and the prediction–correction–adaptive-resampling particle filter recursion preserving weight
normalization.

## Main declarations

* `Papers.arxiv_2303_14094.IsNormalizedWeights`: nonnegative particle weights summing to `1`.
* `Papers.arxiv_2303_14094.particleApproxMeasure`: weighted Dirac mixture
  `μ_k^N = ∑_{l=1}^N ω_k^l δ_{x_k^l}`.
* `Papers.arxiv_2303_14094.particleEmpiricalMean`: weighted particle mean `∑_{l=1}^N ω_k^l x_k^l`
  and `integral_id_particleApproxMeasure` identifying it with `∫ x, x ∂μ_k^N`.
* `Papers.arxiv_2303_14094.particleFilterStep` and
  `Papers.arxiv_2303_14094.particleFilterRun`: single step and multi-step execution of
  Algorithm 1 (`Particle filter with adaptive resampling`), with weight-normalization invariance.

## Source correspondence

* `sample.tex`: Section 4 (`\label{section_par_fil}`, lines 218–230),
  equation `(\ref{particle_filter_dirac})`, and Algorithm 1 (`\label{particle_filter}`,
  lines 249–274).

## Formalization Notes

* In `sample.tex` line 228, the empirical mean of the particle filter is displayed with an extra
  `1 / N` prefactor `(1 / N) ∑_{l=1}^N ω_k^l x_k^l`, even though the weights `(ω_k^l)_{l=1..N}` are
  already normalized (`∑_{l=1}^N ω_k^l = 1`, lines 220, 253, 267, 269) and `μ_k^N` is defined in
  `(\ref{particle_filter_dirac})` as `∑_{l=1}^N ω_k^l δ_{x_k^l}`. The true expectation of `μ_k^N`
  is `∑_{l=1}^N ω_k^l x_k^l`; see `README.md#formalization-notes` and the counterexample in
  `Papers/arxiv_2303_14094/TerrainNavigation.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2303_14094

section ParticleDistribution

variable {nx ny N : ℕ}

/-- Nonnegative particle weights `(ω^l)_{l=1..N}` normalized to sum to `1`. -/
def IsNormalizedWeights (weights : Fin N → ℝ) : Prop :=
  (∀ l : Fin N, 0 ≤ weights l) ∧ ∑ l : Fin N, weights l = 1

/-- Unfolding characterization of `IsNormalizedWeights`. -/
@[simp]
theorem isNormalizedWeights_iff (weights : Fin N → ℝ) :
    IsNormalizedWeights weights ↔
      (∀ l : Fin N, 0 ≤ weights l) ∧ ∑ l : Fin N, weights l = 1 :=
  Iff.rfl

/-- Nonnegativity of each weight under `IsNormalizedWeights`. -/
theorem IsNormalizedWeights.nonneg {weights : Fin N → ℝ}
    (hw : IsNormalizedWeights weights) (l : Fin N) : 0 ≤ weights l :=
  hw.1 l

/-- Sum-to-one property under `IsNormalizedWeights`. -/
theorem IsNormalizedWeights.sum_eq_one {weights : Fin N → ℝ}
    (hw : IsNormalizedWeights weights) : ∑ l : Fin N, weights l = 1 :=
  hw.2

/-- If `IsNormalizedWeights weights` holds, the particle count `N` is strictly positive. -/
theorem IsNormalizedWeights.pos_card {weights : Fin N → ℝ}
    (hw : IsNormalizedWeights weights) : 0 < N := by
  by_contra hN
  have h0 : N = 0 := Nat.eq_zero_of_not_pos hN
  subst h0
  have hsum := hw.sum_eq_one
  simp at hsum

/-- Empirical particle filter distribution `μ_k^N = ∑_{l=1}^N ω_k^l δ_{x_k^l}` from equation
`(\ref{particle_filter_dirac})`. -/
noncomputable def particleApproxMeasure
    (particles : Fin N → StateVec nx) (weights : Fin N → ℝ) :
    Measure (StateVec nx) :=
  Measure.sum fun l : Fin N => ENNReal.ofReal (weights l) • Measure.dirac (particles l)

/-- Unfolding characterization of `particleApproxMeasure`. -/
theorem particleApproxMeasure_def
    (particles : Fin N → StateVec nx) (weights : Fin N → ℝ) :
    particleApproxMeasure particles weights =
      Measure.sum fun l : Fin N => ENNReal.ofReal (weights l) • Measure.dirac (particles l) := by
  rw [particleApproxMeasure]

/-- Under `IsNormalizedWeights`, the empirical particle distribution `μ_k^N` is a probability
measure on `ℝ^{n_x}`. -/
theorem isProbabilityMeasure_particleApproxMeasure
    (particles : Fin N → StateVec nx) {weights : Fin N → ℝ}
    (hw : IsNormalizedWeights weights) :
    IsProbabilityMeasure (particleApproxMeasure particles weights) where
  measure_univ := by
    rw [particleApproxMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => hw.nonneg l, hw.sum_eq_one, ENNReal.ofReal_one]

/-- Conditional expectation `x̂_k` (the mean `∫ x, x ∂μ` of a state belief `μ`). -/
noncomputable def beliefMean (μ : Measure (StateVec nx)) : StateVec nx :=
  ∫ x, x ∂μ

/-- Unfolding definition of `beliefMean`. -/
theorem beliefMean_def (μ : Measure (StateVec nx)) :
    beliefMean μ = ∫ x, x ∂μ := by
  rw [beliefMean]

/-- Particle approximation `x̂_k^N = ∑_{l=1}^N ω_k^l x_k^l` of the conditional state mean under
normalized weights `ω_k`. -/
def particleEmpiricalMean
    (particles : Fin N → StateVec nx) (weights : Fin N → ℝ) : StateVec nx :=
  ∑ l : Fin N, weights l • particles l

/-- Unfolding characterization of `particleEmpiricalMean`. -/
@[simp]
theorem particleEmpiricalMean_apply
    (particles : Fin N → StateVec nx) (weights : Fin N → ℝ) :
    particleEmpiricalMean particles weights = ∑ l : Fin N, weights l • particles l := by
  rw [particleEmpiricalMean]

/-- Under nonnegative weights, the Bochner expectation `∫ x, x ∂μ_k^N` of the particle Dirac
mixture `μ_k^N` equals `∑_{l=1}^N ω_k^l x_k^l` (`particleEmpiricalMean`). -/
theorem integral_id_particleApproxMeasure
    (particles : Fin N → StateVec nx) {weights : Fin N → ℝ}
    (hNonneg : ∀ l : Fin N, 0 ≤ weights l) :
    ∫ x, x ∂particleApproxMeasure particles weights =
      particleEmpiricalMean particles weights := by
  set μ : Fin N → Measure (StateVec nx) :=
    fun l => ENNReal.ofReal (weights l) • Measure.dirac (particles l)
  have hFin : HasFiniteIntegral (fun x : StateVec nx => x) (Measure.sum μ) := by
    rw [HasFiniteIntegral, lintegral_sum_measure, tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun l _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top
  have hInt : Integrable (fun x : StateVec nx => x) (Measure.sum μ) :=
    ⟨measurable_id.aestronglyMeasurable, hFin⟩
  rw [particleApproxMeasure_def]
  change (∫ x, x ∂Measure.sum μ) = particleEmpiricalMean particles weights
  rw [integral_sum_measure hInt, tsum_fintype, particleEmpiricalMean_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp [μ]
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hNonneg l)]

/-- For normalized weights, `beliefMean (particleApproxMeasure particles weights)` coincides with
`particleEmpiricalMean particles weights`. -/
theorem beliefMean_particleApproxMeasure
    (particles : Fin N → StateVec nx) {weights : Fin N → ℝ}
    (hw : IsNormalizedWeights weights) :
    beliefMean (particleApproxMeasure particles weights) =
      particleEmpiricalMean particles weights := by
  rw [beliefMean_def]
  exact integral_id_particleApproxMeasure particles hw.nonneg

end ParticleDistribution

section AdaptiveParticleFilter

variable {nx ny N : ℕ}

/-- Uniform initial particle weights `ω_0^l = 1 / N` in Step 1 and Step 15 of Algorithm 1. -/
noncomputable def particleFilterInitWeights (N : ℕ) : Fin N → ℝ :=
  fun _ => (N : ℝ)⁻¹

/-- Evaluation of `particleFilterInitWeights`. -/
@[simp]
theorem particleFilterInitWeights_apply (N : ℕ) (l : Fin N) :
    particleFilterInitWeights N l = (N : ℝ)⁻¹ := by
  rw [particleFilterInitWeights]

/-- When `0 < N`, the uniform weights `ω^l = 1 / N` satisfy `IsNormalizedWeights`. -/
theorem isNormalizedWeights_particleFilterInitWeights {N : ℕ} (hN : 0 < N) :
    IsNormalizedWeights (particleFilterInitWeights N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun _ => by rw [particleFilterInitWeights_apply]; positivity, ?_⟩
  simp [particleFilterInitWeights_apply, mul_inv_cancel₀ hNpos.ne']

/-- Unnormalized likelihood-updated weights `ω̃_i^l = ω_i^l ρ(Y_{i+1}, x_{i+1|i}^l)` in Step 9 of
Algorithm 1. -/
def particleUnnormWeights
    (weights : Fin N → ℝ)
    (ρ : StateVec ny → StateVec nx → ℝ)
    (yNext : StateVec ny)
    (predParticles : Fin N → StateVec nx) : Fin N → ℝ :=
  fun l => weights l * ρ yNext (predParticles l)

@[simp]
theorem particleUnnormWeights_apply
    (weights : Fin N → ℝ)
    (ρ : StateVec ny → StateVec nx → ℝ)
    (yNext : StateVec ny)
    (predParticles : Fin N → StateVec nx) (l : Fin N) :
    particleUnnormWeights weights ρ yNext predParticles l =
      weights l * ρ yNext (predParticles l) := by
  rw [particleUnnormWeights]

/-- Normalized likelihood weights `ω_{i+1}^l = ω̃_i^l / ∑_{j=1}^N ω̃_i^j` in Step 17 of Algorithm 1
when resampling is not triggered. -/
noncomputable def particleNormalizeWeights (wTilde : Fin N → ℝ) : Fin N → ℝ :=
  fun l => wTilde l / ∑ j : Fin N, wTilde j

@[simp]
theorem particleNormalizeWeights_apply (wTilde : Fin N → ℝ) (l : Fin N) :
    particleNormalizeWeights wTilde l = wTilde l / ∑ j : Fin N, wTilde j := by
  rw [particleNormalizeWeights]

/-- Normalizing nonnegative unnormalized weights with strictly positive total mass yields
`IsNormalizedWeights`. -/
theorem isNormalizedWeights_particleNormalizeWeights
    {wTilde : Fin N → ℝ}
    (hNonneg : ∀ l : Fin N, 0 ≤ wTilde l)
    (hSumPos : 0 < ∑ j : Fin N, wTilde j) :
    IsNormalizedWeights (particleNormalizeWeights wTilde) := by
  refine ⟨fun l => ?_, ?_⟩
  · rw [particleNormalizeWeights_apply]
    exact div_nonneg (hNonneg l) hSumPos.le
  · simp only [particleNormalizeWeights_apply, ← Finset.sum_div]
    exact div_self hSumPos.ne'

/-- State `(particles, weights)` of the `N`-particle filter at a given discrete time step. -/
structure ParticleCloud (nx N : ℕ) where
  /-- Current particle locations `(x_k^l)_{l=1..N}` in `ℝ^{n_x}`. -/
  particles : Fin N → StateVec nx
  /-- Associated particle weights `(ω_k^l)_{l=1..N}` in `ℝ`. -/
  weights : Fin N → ℝ

/-- Initial particle cloud `(x_0^l, 1/N)` in Line 1 of Algorithm 1. -/
noncomputable def particleCloudInit (x0 : Fin N → StateVec nx) : ParticleCloud nx N where
  particles := x0
  weights := particleFilterInitWeights N

/-- One iteration of Algorithm 1 (`Particle filter with adaptive resampling`): given predicted
particles `x_{i+1|i}^l` drawn from `K(·, x_i^l, u_i)`, the new observation `Y_{i+1}`, the
adaptive resampling flag `resample`, and resampled particles (used when `resample = true`), updates
the particle cloud to `(x_{i+1}^l, ω_{i+1}^l)`. -/
noncomputable def particleFilterStep
    (ρ : StateVec ny → StateVec nx → ℝ)
    (cloud : ParticleCloud nx N)
    (predParticles : Fin N → StateVec nx)
    (yNext : StateVec ny)
    (resample : Bool)
    (resampledParticles : Fin N → StateVec nx) :
    ParticleCloud nx N :=
  let wTilde := particleUnnormWeights cloud.weights ρ yNext predParticles
  if resample then
    { particles := resampledParticles
      weights := particleFilterInitWeights N }
  else
    { particles := predParticles
      weights := particleNormalizeWeights wTilde }

/-- Weight-normalization preservation across a single step of Algorithm 1 (`particleFilterStep`). -/
theorem particleFilterStep_isNormalizedWeights
    {ρ : StateVec ny → StateVec nx → ℝ}
    {cloud : ParticleCloud nx N}
    {predParticles : Fin N → StateVec nx}
    {yNext : StateVec ny}
    {resample : Bool}
    {resampledParticles : Fin N → StateVec nx}
    (hw : IsNormalizedWeights cloud.weights)
    (hρ : ∀ x : StateVec nx, 0 ≤ ρ yNext x)
    (hMass : resample = false →
      0 < ∑ j : Fin N, particleUnnormWeights cloud.weights ρ yNext predParticles j) :
    IsNormalizedWeights
      (particleFilterStep ρ cloud predParticles yNext resample resampledParticles).weights := by
  have hN : 0 < N := hw.pos_card
  cases resample
  · have hPos := hMass rfl
    have hNonneg : ∀ l : Fin N,
        0 ≤ particleUnnormWeights cloud.weights ρ yNext predParticles l := fun l => by
      rw [particleUnnormWeights_apply]
      exact mul_nonneg (hw.nonneg l) (hρ (predParticles l))
    simpa [particleFilterStep] using isNormalizedWeights_particleNormalizeWeights hNonneg hPos
  · simpa [particleFilterStep] using isNormalizedWeights_particleFilterInitWeights hN

/-- Multi-step execution of Algorithm 1 from initial particles `x0`
with uniform weights `1 / N`. -/
noncomputable def particleFilterRun
    (ρ : StateVec ny → StateVec nx → ℝ)
    (x0 : Fin N → StateVec nx)
    (predSeq : ℕ → Fin N → StateVec nx)
    (obsSeq : ℕ → StateVec ny)
    (resampleSeq : ℕ → Bool)
    (resampledSeq : ℕ → Fin N → StateVec nx) :
    ℕ → ParticleCloud nx N
  | 0 => particleCloudInit x0
  | k + 1 =>
    particleFilterStep ρ
      (particleFilterRun ρ x0 predSeq obsSeq resampleSeq resampledSeq k)
      (predSeq k) (obsSeq (k + 1)) (resampleSeq k) (resampledSeq k)

@[simp]
theorem particleFilterRun_zero
    (ρ : StateVec ny → StateVec nx → ℝ)
    (x0 : Fin N → StateVec nx)
    (predSeq : ℕ → Fin N → StateVec nx)
    (obsSeq : ℕ → StateVec ny)
    (resampleSeq : ℕ → Bool)
    (resampledSeq : ℕ → Fin N → StateVec nx) :
    particleFilterRun ρ x0 predSeq obsSeq resampleSeq resampledSeq 0 = particleCloudInit x0 := by
  rw [particleFilterRun]

@[simp]
theorem particleFilterRun_succ
    (ρ : StateVec ny → StateVec nx → ℝ)
    (x0 : Fin N → StateVec nx)
    (predSeq : ℕ → Fin N → StateVec nx)
    (obsSeq : ℕ → StateVec ny)
    (resampleSeq : ℕ → Bool)
    (resampledSeq : ℕ → Fin N → StateVec nx) (k : ℕ) :
    particleFilterRun ρ x0 predSeq obsSeq resampleSeq resampledSeq (k + 1) =
      particleFilterStep ρ
        (particleFilterRun ρ x0 predSeq obsSeq resampleSeq resampledSeq k)
        (predSeq k) (obsSeq (k + 1)) (resampleSeq k) (resampledSeq k) := by
  rw [particleFilterRun]

/-- By induction on `k`, Algorithm 1 maintains nonnegative normalized particle weights at every
time step `k ∈ ℕ`. -/
theorem particleFilterRun_isNormalizedWeights
    {ρ : StateVec ny → StateVec nx → ℝ}
    {x0 : Fin N → StateVec nx}
    {predSeq : ℕ → Fin N → StateVec nx}
    {obsSeq : ℕ → StateVec ny}
    {resampleSeq : ℕ → Bool}
    {resampledSeq : ℕ → Fin N → StateVec nx}
    (hN : 0 < N)
    (hρ : ∀ (k : ℕ) (x : StateVec nx), 0 ≤ ρ (obsSeq (k + 1)) x)
    (hMass : ∀ k : ℕ, resampleSeq k = false →
      0 < ∑ j : Fin N,
        particleUnnormWeights
          (particleFilterRun ρ x0 predSeq obsSeq resampleSeq resampledSeq k).weights
          ρ (obsSeq (k + 1)) (predSeq k) j) :
    ∀ k : ℕ, IsNormalizedWeights
      (particleFilterRun ρ x0 predSeq obsSeq resampleSeq resampledSeq k).weights
  | 0 => by
    rw [particleFilterRun_zero]
    exact isNormalizedWeights_particleFilterInitWeights hN
  | k + 1 => by
    rw [particleFilterRun_succ]
    exact particleFilterStep_isNormalizedWeights
      (particleFilterRun_isNormalizedWeights hN hρ hMass k) (hρ k) (hMass k)

end AdaptiveParticleFilter

end Papers.arxiv_2303_14094
