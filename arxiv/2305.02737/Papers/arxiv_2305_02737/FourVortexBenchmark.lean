module

/- Source paper attribution (adapted work):
Creators: Gil Marques, Marco Martins Afonso, Sílvio Gama.
Title: Tracking Point Vortices and Circulations via Advected Passive Particles: an Estimation
Approach.
Source: arXiv:2305.02737 (v1), https://arxiv.org/abs/2305.02737v1 (arXiv math.OC, 2023-05-04).
Copyright: Copyright © 2023 Gil Marques, Marco Martins Afonso, Sílvio Gama.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
Section 5).
Modifications: Adapted in this AI-generated Lean 4 formalization; modifications were made, and
no endorsement by the authors is implied. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_02737.CirculationEstimation
public import Papers.arxiv_2305_02737.EstimationProblem
public import Papers.arxiv_2305_02737.TimePartition

/-!
# Four-Vortex Benchmark, Confinement, Partition Parameters, and Gaussian Noise

Formalization of Section 5 (, lines 235–302 of
`root.tex`) of Marques, Martins Afonso, and Gama
(`arXiv:2305.02737v1`), covering the four-vortex numerical benchmark, same-sign confinement and
collision avoidance contrasted with unbounded opposite-sign dipole escape, local trajectory
existence witness, particle-count and autocorrelation-partition parameters, and the zero-mean
Gaussian measurement noise model.

## Main declarations

* **Four-vortex benchmark configuration (`Fin 4`, line 237 & Table 1)**:
  `Papers.arxiv_2305_02737.benchmarkGamma`,
  `Papers.arxiv_2305_02737.benchmarkGamma_def`,
  `Papers.arxiv_2305_02737.benchmarkGamma_zero`..`benchmarkGamma_three`,
  `Papers.arxiv_2305_02737.benchmarkGamma_apply_eq`,
  `Papers.arxiv_2305_02737.benchmarkZ0`,
  `Papers.arxiv_2305_02737.benchmarkZ0_def`,
  `Papers.arxiv_2305_02737.benchmarkZ0_zero`..`benchmarkZ0_three`,
  `Papers.arxiv_2305_02737.benchmarkGamma_pos`,
  `Papers.arxiv_2305_02737.benchmarkZ0_pairwise_ne`,
  `Papers.arxiv_2305_02737.totalCirculation_benchmarkGamma`,
  `Papers.arxiv_2305_02737.linearImpulse_benchmark`,
  `Papers.arxiv_2305_02737.angularImpulse_benchmark`,
  `Papers.arxiv_2305_02737.pointVortexVorticityMeasure_benchmark_univ`.
* **Confinement, collision avoidance, dipole escape contrast, and existence witness (line 237)**:
  `Papers.arxiv_2305_02737.benchmark_norm_sq_le`,
  `Papers.arxiv_2305_02737.benchmark_uniform_separation`,
  `Papers.arxiv_2305_02737.tendsto_norm_twoVortexDipole_atTop`,
  `Papers.arxiv_2305_02737.benchmark_isKirchhoffVortexTrajectoryOn_eqOn`,
  `Papers.arxiv_2305_02737.exists_benchmark_kirchhoffVortexTrajectoryOn`.
* **Particle threshold, partition parameters, and Gaussian noise (lines 237–278)**:
  `Papers.arxiv_2305_02737.benchmark_particle_threshold`,
  `Papers.arxiv_2305_02737.benchmark_partition_params`,
  `Papers.arxiv_2305_02737.benchmark_iUnion_partitionInterval`,
  `Papers.arxiv_2305_02737.benchmark_trackingObjective_le_sum_subproblem`,
  `Papers.arxiv_2305_02737.benchmarkNoiseMeasure`,
  `Papers.arxiv_2305_02737.benchmarkNoiseMeasure_def`,
  `Papers.arxiv_2305_02737.isProbabilityMeasure_benchmarkNoiseMeasure`,
  `Papers.arxiv_2305_02737.integral_benchmarkNoiseMeasure`,
  `Papers.arxiv_2305_02737.variance_benchmarkNoiseMeasure`.

## Source correspondence

* Source file: `root.tex` (`arXiv:2305.02737v1`).
* Section 5 (, lines 235–302):
  - Line 237 & Table 1 (, lines 247–265):
    `Papers.arxiv_2305_02737.benchmarkGamma`,
    `Papers.arxiv_2305_02737.benchmarkZ0`,
    `Papers.arxiv_2305_02737.benchmarkGamma_pos`,
    `Papers.arxiv_2305_02737.benchmarkZ0_pairwise_ne`,
    `Papers.arxiv_2305_02737.totalCirculation_benchmarkGamma`,
    `Papers.arxiv_2305_02737.linearImpulse_benchmark`,
    `Papers.arxiv_2305_02737.angularImpulse_benchmark`,
    `Papers.arxiv_2305_02737.pointVortexVorticityMeasure_benchmark_univ`,
    `Papers.arxiv_2305_02737.benchmark_particle_threshold`.
  - Line 237 (same-sign confinement vs. opposite-sign dipole escape and trajectory existence):
    `Papers.arxiv_2305_02737.benchmark_norm_sq_le`,
    `Papers.arxiv_2305_02737.benchmark_uniform_separation`,
    `Papers.arxiv_2305_02737.tendsto_norm_twoVortexDipole_atTop`,
    `Papers.arxiv_2305_02737.benchmark_isKirchhoffVortexTrajectoryOn_eqOn`,
    `Papers.arxiv_2305_02737.exists_benchmark_kirchhoffVortexTrajectoryOn`.
  - Line 239 (Gaussian white noise $W \sim \mathcal{N}(0, 0.01^2)$):
    `Papers.arxiv_2305_02737.benchmarkNoiseMeasure`,
    `Papers.arxiv_2305_02737.isProbabilityMeasure_benchmarkNoiseMeasure`,
    `Papers.arxiv_2305_02737.integral_benchmarkNoiseMeasure`,
    `Papers.arxiv_2305_02737.variance_benchmarkNoiseMeasure`.
  - Line 277 ($\alpha = 0.2$, $\tau = 39.89$, $t_f = 10^3$, $h = 10^{-2}$):
    `Papers.arxiv_2305_02737.benchmark_partition_params`,
    `Papers.arxiv_2305_02737.benchmark_iUnion_partitionInterval`,
    `Papers.arxiv_2305_02737.benchmark_trackingObjective_le_sum_subproblem`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02737

open TauCeti.PDE
open scoped NNReal

/-! ### 1. Four-vortex benchmark configuration -/

section BenchmarkConfig

/-- Benchmark circulation vector `Γ = (1, 2, 3, 4)` on `Fin 4` for the four-vortex simulation. -/
def benchmarkGamma : Fin 4 → ℝ :=
  ![1, 2, 3, 4]

/-- Definitional unfolding of `benchmarkGamma`. -/
theorem benchmarkGamma_def : benchmarkGamma = ![1, 2, 3, 4] := by
  rw [benchmarkGamma]

/-- Circulation of vortex `0` (`v = 1` in 1-based indexing) in `benchmarkGamma`. -/
@[simp, grind =]
theorem benchmarkGamma_zero : benchmarkGamma 0 = 1 := by
  rw [benchmarkGamma_def]
  rfl

/-- Circulation of vortex `1` (`v = 2` in 1-based indexing) in `benchmarkGamma`. -/
@[simp, grind =]
theorem benchmarkGamma_one : benchmarkGamma 1 = 2 := by
  rw [benchmarkGamma_def]
  rfl

/-- Circulation of vortex `2` (`v = 3` in 1-based indexing) in `benchmarkGamma`. -/
@[simp, grind =]
theorem benchmarkGamma_two : benchmarkGamma 2 = 3 := by
  rw [benchmarkGamma_def]
  rfl

/-- Circulation of vortex `3` (`v = 4` in 1-based indexing) in `benchmarkGamma`. -/
@[simp, grind =]
theorem benchmarkGamma_three : benchmarkGamma 3 = 4 := by
  rw [benchmarkGamma_def]
  rfl

/-- Closed-form indexing formula `benchmarkGamma v = (v : ℝ) + 1` on `Fin 4`. -/
theorem benchmarkGamma_apply_eq (v : Fin 4) : benchmarkGamma v = (v : ℝ) + 1 := by
  fin_cases v <;> simp <;> norm_num

/-- Initial vortex positions `(2, -1 - i, 1/2 + i/2, -2 + 3i)` on `Fin 4` for the benchmark. -/
def benchmarkZ0 : Fin 4 → ℂ :=
  ![2, -1 - Complex.I, (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I, -2 + 3 * Complex.I]

/-- Definitional unfolding of `benchmarkZ0`. -/
theorem benchmarkZ0_def :
    benchmarkZ0 =
      ![2, -1 - Complex.I, (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I, -2 + 3 * Complex.I] := by
  rw [benchmarkZ0]

/-- Initial position of vortex `0` (`z₁(0) = 2`) in `benchmarkZ0`. -/
@[simp, grind =]
theorem benchmarkZ0_zero : benchmarkZ0 0 = 2 := by
  rw [benchmarkZ0_def]
  rfl

/-- Initial position of vortex `1` (`z₂(0) = -1 - i`) in `benchmarkZ0`. -/
@[simp, grind =]
theorem benchmarkZ0_one : benchmarkZ0 1 = -1 - Complex.I := by
  rw [benchmarkZ0_def]
  rfl

/-- Initial position of vortex `2` (`z₃(0) = 1/2 + i/2`) in `benchmarkZ0`. -/
@[simp, grind =]
theorem benchmarkZ0_two : benchmarkZ0 2 = (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I := by
  rw [benchmarkZ0_def]
  rfl

/-- Initial position of vortex `3` (`z₄(0) = -2 + 3i`) in `benchmarkZ0`. -/
@[simp, grind =]
theorem benchmarkZ0_three : benchmarkZ0 3 = -2 + 3 * Complex.I := by
  rw [benchmarkZ0_def]
  rfl

/-- All four benchmark vortex circulations are strictly positive. -/
theorem benchmarkGamma_pos : ∀ v : Fin 4, 0 < benchmarkGamma v := fun v ↦ by
  rw [benchmarkGamma_apply_eq]
  positivity

private lemma benchmarkZ0_re (j : Fin 4) :
    (benchmarkZ0 j).re = ![2, -1, (1 / 2 : ℝ), -2] j := by
  fin_cases j <;> simp

/-- The four initial benchmark vortex positions in `ℂ` are pairwise distinct. -/
theorem benchmarkZ0_pairwise_ne : Pairwise fun j k : Fin 4 ↦ benchmarkZ0 j ≠ benchmarkZ0 k := by
  intro j k hjk h
  have hre := congrArg Complex.re h
  rw [benchmarkZ0_re j, benchmarkZ0_re k] at hre
  fin_cases j <;> fin_cases k
  all_goals first
    | exact hjk rfl
    | norm_num at hre

/-- Total circulation of the four-vortex benchmark equals `1 + 2 + 3 + 4 = 10`. -/
theorem totalCirculation_benchmarkGamma : totalCirculation benchmarkGamma = 10 := by
  rw [totalCirculation_apply, Fin.sum_univ_four]
  simp only [benchmarkGamma_zero, benchmarkGamma_one, benchmarkGamma_two, benchmarkGamma_three]
  norm_num

/-- Complex linear impulse of the initial four-vortex benchmark configuration equals
`-13 / 2 + (23 / 2) * i`. -/
theorem linearImpulse_benchmark :
    linearImpulse benchmarkGamma benchmarkZ0 = (-13 / 2 : ℂ) + (23 / 2 : ℂ) * Complex.I := by
  rw [linearImpulse_apply, Fin.sum_univ_four]
  simp only [benchmarkGamma_zero, benchmarkGamma_one, benchmarkGamma_two, benchmarkGamma_three,
    benchmarkZ0_zero, benchmarkZ0_one, benchmarkZ0_two, benchmarkZ0_three, Complex.real_smul]
  push_cast
  ring

/-- Angular impulse of the initial four-vortex benchmark configuration equals `123 / 2`. -/
theorem angularImpulse_benchmark : angularImpulse benchmarkGamma benchmarkZ0 = 123 / 2 := by
  rw [angularImpulse_apply, Fin.sum_univ_four]
  simp only [benchmarkGamma_zero, benchmarkGamma_one, benchmarkGamma_two, benchmarkGamma_three,
    benchmarkZ0_zero, benchmarkZ0_one, benchmarkZ0_two, benchmarkZ0_three,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re,
    Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
    Complex.im_ofNat]
  norm_num

/-- Total signed vorticity mass over `ℂ` of the benchmark point-vortex measure equals `10`. -/
theorem pointVortexVorticityMeasure_benchmark_univ :
    pointVortexVorticityMeasure benchmarkGamma benchmarkZ0 Set.univ = 10 := by
  rw [pointVortexVorticityMeasure_univ, totalCirculation_benchmarkGamma]

end BenchmarkConfig

/-! ### 2. Confinement, collision avoidance, dipole escape contrast, and existence witness -/

section ConfinementAndDipole

/-- **Confinement of the four-vortex benchmark trajectory.** Along any Kirchhoff trajectory with
circulations `benchmarkGamma` on a convex time set `J` passing through `benchmarkZ0` at `t₀ ∈ J`,
every vortex `v : Fin 4` satisfies `‖z t v‖ ^ 2 ≤ (123 / 2) / (v + 1)` and `‖z t v‖ < 8` at all
`t ∈ J`. -/
theorem benchmark_norm_sq_le {J : Set ℝ} {t₀ : ℝ} {z : ℝ → Fin 4 → ℂ}
    (hJ : Convex ℝ J) (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn benchmarkGamma J z) (hz₀ : z t₀ = benchmarkZ0) :
    (∀ t ∈ J, ∀ v : Fin 4, ‖z t v‖ ^ 2 ≤ (123 / 2 : ℝ) / ((v : ℝ) + 1)) ∧
      (∀ t ∈ J, ∀ v : Fin 4, ‖z t v‖ < 8) := by
  have hsq : ∀ t ∈ J, ∀ v : Fin 4, ‖z t v‖ ^ 2 ≤ (123 / 2 : ℝ) / ((v : ℝ) + 1) := by
    intro t ht v
    have hbound := norm_sq_le_of_pos benchmarkGamma_pos hJ ht₀ hz t ht v
    rwa [hz₀, angularImpulse_benchmark, benchmarkGamma_apply_eq] at hbound
  refine ⟨hsq, fun t ht v ↦ ?_⟩
  have hden : (1 : ℝ) ≤ (v : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ (v : ℝ) from Nat.cast_nonneg v]
  have hle : (123 / 2 : ℝ) / ((v : ℝ) + 1) ≤ 123 / 2 :=
    div_le_self (by norm_num) hden
  have hsq_lt : ‖z t v‖ ^ 2 < 8 ^ 2 := by
    linarith [hsq t ht v, hle]
  nlinarith [norm_nonneg (z t v)]

/-- **Uniform pairwise separation for the four-vortex benchmark.** Along any Kirchhoff trajectory
with circulations `benchmarkGamma` on a convex time set `J` passing through `benchmarkZ0` at
`t₀ ∈ J`, all pairwise vortex distances remain bounded below by a uniform positive constant
`d > 0`. -/
theorem benchmark_uniform_separation {J : Set ℝ} {t₀ : ℝ} {z : ℝ → Fin 4 → ℂ}
    (hJ : Convex ℝ J) (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn benchmarkGamma J z) (_hz₀ : z t₀ = benchmarkZ0) :
    ∃ d > 0, ∀ t ∈ J, ∀ j k : Fin 4, j ≠ k → d ≤ ‖z t j - z t k‖ :=
  norm_sub_ge_pos_of_pos benchmarkGamma_pos hJ ht₀ hz

/-- **Unbounded escape of an opposite-sign vortex dipole.** For any nonzero circulation `γ ≠ 0` and
half-separation `0 < R`, `twoVortexDipole γ R` is a global Kirchhoff trajectory on `Set.univ` for
opposite circulations `![γ, -γ]`, and both vortex positions grow unboundedly in norm as
`t → +∞`. -/
theorem tendsto_norm_twoVortexDipole_atTop {γ R : ℝ} (hγ : γ ≠ 0) (hR : 0 < R) (j : Fin 2) :
    IsKirchhoffVortexTrajectoryOn ![γ, -γ] Set.univ (twoVortexDipole γ R) ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖twoVortexDipole γ R t j‖) Filter.atTop Filter.atTop := by
  refine ⟨isKirchhoffVortexTrajectoryOn_twoVortexDipole γ hR, ?_⟩
  let c : ℝ := |γ / (4 * Real.pi * R)|
  have hc_pos : 0 < c := by
    dsimp [c]
    exact abs_pos.mpr (div_ne_zero hγ (by positivity))
  have hlin : Filter.Tendsto (fun t : ℝ ↦ c * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos Filter.tendsto_id
  refine Filter.tendsto_atTop_mono (fun t ↦ ?_) hlin
  have hre : |(twoVortexDipole γ R t j).re| = |γ * t / (4 * Real.pi * R)| := by
    fin_cases j
    · change |(twoVortexDipole γ R t 0).re| = |γ * t / (4 * Real.pi * R)|
      rw [twoVortexDipole_apply_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring_nf
    · change |(twoVortexDipole γ R t 1).re| = |γ * t / (4 * Real.pi * R)|
      rw [twoVortexDipole_apply_one, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring_nf
  have hmul_abs : c * t ≤ |(twoVortexDipole γ R t j).re| := by
    rw [hre]
    calc c * t
        ≤ c * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hc_pos.le
      _ = |γ / (4 * Real.pi * R) * t| := by dsimp [c]; rw [← abs_mul]
      _ = |γ * t / (4 * Real.pi * R)| := by rw [div_mul_eq_mul_div]
  exact hmul_abs.trans (Complex.abs_re_le_norm (twoVortexDipole γ R t j))

/-- **Uniqueness of the benchmark Kirchhoff trajectory.** Any two Kirchhoff trajectories with
circulations `benchmarkGamma` on `[0, 1000]` starting at `benchmarkZ0` at `t = 0` coincide
identically on `Set.Icc 0 1000`. -/
theorem benchmark_isKirchhoffVortexTrajectoryOn_eqOn {z₁ z₂ : ℝ → Fin 4 → ℂ}
    (hz₁ : IsKirchhoffVortexTrajectoryOn benchmarkGamma (Set.Icc 0 1000) z₁)
    (hz₂ : IsKirchhoffVortexTrajectoryOn benchmarkGamma (Set.Icc 0 1000) z₂)
    (h₁ : z₁ 0 = benchmarkZ0) (h₂ : z₂ 0 = benchmarkZ0) :
    Set.EqOn z₁ z₂ (Set.Icc 0 1000) :=
  IsKirchhoffVortexTrajectoryOn.eqOn_of_eq hz₁ hz₂ (h₁.trans h₂.symm)

/-- **Non-vacuity existence witness for the four-vortex benchmark.** There exist `ε > 0` and a
Kirchhoff point-vortex trajectory `z : ℝ → Fin 4 → ℂ` on `Set.Icc (-ε) ε` with
`z 0 = benchmarkZ0` satisfying the uniform radial confinement bound `‖z t v‖ < 8`. -/
theorem exists_benchmark_kirchhoffVortexTrajectoryOn :
    ∃ ε > 0, ∃ z : ℝ → Fin 4 → ℂ,
      z 0 = benchmarkZ0 ∧
      IsKirchhoffVortexTrajectoryOn benchmarkGamma (Set.Icc (-ε) ε) z ∧
      (∀ t ∈ Set.Icc (-ε) ε, ∀ v : Fin 4, ‖z t v‖ < 8) := by
  obtain ⟨ε, hε, z, hz₀, hz⟩ :=
    exists_isKirchhoffVortexTrajectoryOn_of_pairwise_ne benchmarkGamma benchmarkZ0_pairwise_ne 0
  simp only [zero_sub, zero_add] at hz
  exact ⟨ε, hε, z, hz₀, hz,
    (benchmark_norm_sq_le (convex_Icc (-ε) ε) ⟨neg_nonpos.mpr hε.le, hε.le⟩ hz hz₀).2⟩

end ConfinementAndDipole

/-! ### 3. Particle count, partition parameters, and Gaussian noise model -/

section ParametersAndNoise

/-- **Non-underdetermined particle-count check for the four-vortex benchmark.** With `N_v = 4`
vortices and `N_p = 20` passive particles, the threshold `3 * N_v / 2 = 6 ≤ 20` (`3 * 4 ≤ 2 * 20`)
is satisfied. -/
theorem benchmark_particle_threshold :
    (3 : ℝ) * 4 / 2 ≤ 20 ∧ 3 * 4 ≤ 2 * 20 ∧ (3 : ℝ) * 4 / 2 = 6 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hiff := three_halves_particle_bound_iff 4 20
  norm_num at hiff ⊢

/-- **Benchmark trajectory partition and decorrelation-scale verification.** Over `[0, 1000]` with
step `h = 10⁻²` and decorrelation cutoff `τ = 39.89 = 3989 * 10⁻²`, the partition count is `26`,
the final subinterval is `P₂₅ = [997.25, 1000]`, and `τ⁻¹ ∈ (0.025, 0.0251)`. -/
theorem benchmark_partition_params :
    partitionCount 0 1000 (3989 / 100) = 26 ∧
      (3989 / 100 : ℝ) = (3989 : ℝ) * (1 / 100) ∧
      partitionInterval 0 1000 (3989 / 100) 26 25 = Set.Icc (99725 / 100) 1000 ∧
      (3989 / 100 : ℝ)⁻¹ ∈ Set.Ioo (0.025 : ℝ) (0.0251 : ℝ) := by
  have hcount : partitionCount 0 1000 (3989 / 100) = 26 := by
    have ht : (0 : ℝ) < 1000 := by norm_num
    have hτ : (0 : ℝ) < 3989 / 100 := by norm_num
    have h1 : 1 ≤ partitionCount 0 1000 (3989 / 100) := one_le_partitionCount ht hτ
    obtain ⟨hlo, hhi⟩ := partitionCount_bounds ht hτ
    rw [sub_zero] at hlo hhi
    have hlo_cast : ((partitionCount 0 1000 (3989 / 100) : ℝ) - 1) * (3989 / 100) < 1000 := by
      rwa [Nat.cast_sub h1, Nat.cast_one] at hlo
    have hlt27 : (partitionCount 0 1000 (3989 / 100) : ℝ) < 27 := by linarith
    have hgt25 : (25 : ℝ) < (partitionCount 0 1000 (3989 / 100) : ℝ) := by linarith
    have hlt27_nat : partitionCount 0 1000 (3989 / 100) < 27 := by exact_mod_cast hlt27
    have hgt25_nat : 25 < partitionCount 0 1000 (3989 / 100) := by exact_mod_cast hgt25
    omega
  refine ⟨hcount, by norm_num, ?_, ?_⟩
  · rw [partitionInterval_def]
    split_ifs with hj
    · exfalso; omega
    · norm_num
  · rw [Set.mem_Ioo]
    constructor <;> norm_num

/-- **Exact covering of `[0, 1000]` by the `26` benchmark partition subintervals.** -/
theorem benchmark_iUnion_partitionInterval :
    (⋃ j : Fin 26, partitionInterval 0 1000 (3989 / 100) 26 j) = Set.Icc 0 1000 := by
  have hc : partitionCount 0 1000 (3989 / 100) = 26 := benchmark_partition_params.1
  have hu := iUnion_partitionInterval_eq (t₀ := 0) (t_f := 1000) (τ := 3989 / 100)
    (by norm_num) (by norm_num)
  rw [← hu]
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.iUnion_subset fun j ↦
      Set.subset_iUnion_of_subset (Fin.cast hc.symm j) (by simp [hc])
  · exact Set.iUnion_subset fun j ↦
      Set.subset_iUnion_of_subset (Fin.cast hc j) (by simp [hc])

/-- **Subproblem domination for the benchmark grid (`N_t = 100001`, `h = 10⁻²`, `k_τ = 3989`).**
The full least-squares objective over `[0, 1000]` (`N_p = 20`) is bounded above by the sum of the
`26` partition subproblem objectives. -/
theorem benchmark_trackingObjective_le_sum_subproblem
    (z_obs : ℕ → Fin 20 → ℂ) (z_tilde : ℝ → Fin 20 → ℂ) :
    trackingObjective 0 (1 / 100) 100001 20 z_obs z_tilde ≤
      (∑ j : Fin 25,
        subproblemObjective 0 (1 / 100) ((j : ℕ) * 3989) (((j : ℕ) + 1) * 3989)
          20 z_obs z_tilde) +
        subproblemObjective 0 (1 / 100) (25 * 3989) 100000 20 z_obs z_tilde := by
  simpa using trackingObjective_le_sum_subproblemObjective 0 (1 / 100) (n := 26)
    (N_t := 100001) (k_τ := 3989) (N_p := 20) (by decide) (by decide) (by decide) z_obs z_tilde

/-- Gaussian white noise distribution `N(0, 0.01²)` used to corrupt passive-particle trajectories
in the four-vortex benchmark. -/
def benchmarkNoiseMeasure : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 ((1 / 100 : NNReal) ^ 2)

/-- Definitional unfolding of `benchmarkNoiseMeasure`. -/
theorem benchmarkNoiseMeasure_def :
    benchmarkNoiseMeasure = ProbabilityTheory.gaussianReal 0 ((1 / 100 : NNReal) ^ 2) := by
  rw [benchmarkNoiseMeasure]

/-- `benchmarkNoiseMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_benchmarkNoiseMeasure :
    MeasureTheory.IsProbabilityMeasure benchmarkNoiseMeasure := by
  rw [benchmarkNoiseMeasure_def]
  infer_instance

/-- The mean of `benchmarkNoiseMeasure` equals `0`. -/
theorem integral_benchmarkNoiseMeasure :
    ∫ x : ℝ, x ∂benchmarkNoiseMeasure = 0 := by
  rw [benchmarkNoiseMeasure_def]
  exact ProbabilityTheory.integral_id_gaussianReal

/-- The variance of `benchmarkNoiseMeasure` equals `0.01² = (1 / 100 : ℝ) ^ 2`. -/
theorem variance_benchmarkNoiseMeasure :
    ProbabilityTheory.variance id benchmarkNoiseMeasure = (1 / 100 : ℝ) ^ 2 := by
  rw [benchmarkNoiseMeasure_def, ProbabilityTheory.variance_id_gaussianReal]
  norm_num

end ParametersAndNoise

end Papers.arxiv_2305_02737

end
