module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samarth Gupta, Saurabh Amin, "Uncertainty Informed Optimal Resource Allocation with Gaussian
Process based Bayesian Inference", arXiv:2307.00032 (v1), https://arxiv.org/abs/2307.00032.
Original paper copyright (c) 2023 Samarth Gupta, Saurabh Amin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental

/-!
# Compartmental Epidemic ODEs and Nonlinear Least Squares Parameter Estimation

This module formalizes the deterministic compartmental epidemiological ordinary differential
equation dynamics and classical nonlinear least squares (NLLS) parameter calibration framework
studied in `arXiv:2307.00032v1`:

1. **Four-compartment SEIR dynamics on `EuclideanSpace ℝ (Fin 4)`**:
   - `SEIRParam`, `SEIRParam.toEuclidean`, `SEIRParam.clampNonneg`, `IsNonnegSEIRParam`, and the
     compact prior/sampling hyperrectangle `seirSamplingBox` (`[0, 2] × [0, 1] × [0, 1]`), equipped
     with the Euclidean metric induced via `SEIRParam.toEuclidean`.
   - `seirField`: the nonlinear mass-action transmission and linear progression vector field on
     states `(S, E, I, R)` indexed by `0, 1, 2, 3 : Fin 4`, together with exact mass conservation
     (`sum_seirField_eq_zero`), boundary inwardness (`seirField_inward_nonnegOrthant`), and uniform
     spatial Lipschitz regularity on `[0, N]⁴` (`lipschitzOnWith_seirField_boxCube`).
   - `existsUnique_seir_sol_on_Icc` and `seirTraj`: global existence, uniqueness, nonnegativity,
     total-population conservation `S(t) + E(t) + I(t) + R(t) = N`, Grönwall parameter-perturbation
     stability (`norm_seirTraj_sub_le`), and joint parameter continuity
     (`continuous_seirTraj_clampNonneg`) on `[0, T]`.
2. **Classical nonlinear least squares (NLLS) calibration**:
   - `seirNLLSObjective`: sum of squared residuals comparing simulated `R(t_j)` and `I(t_j)` counts
     against observed count time series `(yI, yR)` at timestamps `tObs : Fin m → ℝ`.
   - Nonnegativity (`seirNLLSObjective_nonneg`), exact zero-residual characterization
     (`seirNLLSObjective_eq_zero_iff`), zero-error consistency on noiseless trajectories generated
     by a true parameter (`seirNLLSObjective_noiseless_eq_zero`,
     `seirNLLSObjective_noiseless_min_iff`), and existence of a global NLLS minimizer on
     `seirSamplingBox` (`exists_min_seirNLLSObjective_on_seirSamplingBox`).
3. **Six-compartment SEPIHR dynamics on `EuclideanSpace ℝ (Fin 6)`**:
   - `SEPIHRParam`, `IsNonnegSEPIHRParam`, and `sepihrField` on states `(S, E, P, I, H, R)` indexed
     by `0, 1, 2, 3, 4, 5 : Fin 6` incorporating protective quarantine `P` and hospitalized
     quarantine `H`.
   - Conservation (`sum_sepihrField_eq_zero`), boundary inwardness
     (`sepihrField_inward_nonnegOrthant`), Lipschitz regularity on `[0, N]⁶`
     (`lipschitzOnWith_sepihrField_boxCube`), global well-posedness and simplex invariance
     (`existsUnique_sepihr_sol_on_Icc`), canonical trajectory extraction (`sepihrTraj`), and
     parameter-perturbation stability (`norm_sepihrTraj_sub_le`).
4. **Concrete benchmark trajectories**:
   - `trueSEIRParam` (`α = 9/10, β = 8/100, γ = 1/10`) and `trueSEPIHRParam`
     (`α = 11/10, β = 8/100, δ₁ = 1/100, δ₂ = 2/1000, δ₃ = 2/1000, γ₁ = 1/10, γ₂ = 1/10,
     γ₃ = 6/100`) on a population of size `N = 1000` with `S(0) = 990, I(0) = 10`, verifying
     strictly non-stationary epidemic evolution and NLLS minimizer inhabitation.

## Main declarations

- `SEIRParam`, `IsNonnegSEIRParam`, `seirSamplingBox`
- `seirField`, `existsUnique_seir_sol_on_Icc`, `seirTraj`, `norm_seirTraj_sub_le`
- `seirNLLSObjective`, `seirNLLSObjective_eq_zero_iff`,
  `exists_min_seirNLLSObjective_on_seirSamplingBox`
- `SEPIHRParam`, `IsNonnegSEPIHRParam`, `sepihrField`, `existsUnique_sepihr_sol_on_Icc`,
  `sepihrTraj`
- `trueSEIRParam`, `trueSEPIHRParam`, `benchmark_seirTraj_nonstationary`,
  `benchmark_sepihrTraj_nonstationary`

## Source correspondence

- Paper: Samarth Gupta and Saurabh Amin, *Uncertainty Informed Optimal Resource Allocation with
  Gaussian Process based Bayesian Inference*, `arXiv:2307.00032v1`.
- `neurips_2023.tex`, Section 2 (`sec:model`, lines 194–257) and `eq:seir` (lines
  214–221): `SEIRParam`, `seirField`, `sum_seirField_eq_zero`, `seirField_inward_nonnegOrthant`,
  `lipschitzOnWith_seirField_boxCube`, `existsUnique_seir_sol_on_Icc`, `seirTraj`,
  `norm_seirTraj_sub_le`.
- `neurips_2023.tex`, Subsection 2.1 (`sec:param_estimation_nlls`, lines 260–285):
  `seirNLLSObjective` (using `m : ℕ` for the number of observation timestamps to distinguish it from
  population size `N`), `seirNLLSObjective_nonneg`, `seirNLLSObjective_eq_zero_iff`,
  `seirNLLSObjective_noiseless_eq_zero`, `exists_min_seirNLLSObjective_on_seirSamplingBox`.
- `sampling_results.tex`, Subsection 3.2 (`sec:empirical_sampling_result`, lines 16–21) and
  `supplement_icml.tex`, Section 6 (`supp_sec:sampling_sepihr`, lines 98–118):
  `seirSamplingBox`, `trueSEIRParam`, `trueSEPIHRParam`, `benchmark_seirTraj_nonstationary`,
  `benchmark_sepihrTraj_nonstationary`.
- `supplement_icml.tex`, Section 8 (`si_sec:sepihr_modelling`, lines 243–273) and
  `eq:sepihr` (`eq:sepihr_s`–`eq:sepihr_r`, lines 248–259):
  `SEPIHRParam`, `IsNonnegSEPIHRParam`, `sepihrField`, `sum_sepihrField_eq_zero`,
  `sepihrField_inward_nonnegOrthant`, `lipschitzOnWith_sepihrField_boxCube`,
  `existsUnique_sepihr_sol_on_Icc`, `sepihrTraj`, `norm_sepihrTraj_sub_le`.
-/

@[expose] public section

open Function Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_00032

/-! ## Private Euclidean and Bilinear Box Estimates -/

section PrivateHelpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private lemma norm_piLp_le_of_abs_le {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hcard : (Fintype.card ι : ℝ) ≤ K ^ 2)
    (hv : ∀ i, |v i| ≤ B) : ‖v‖ ≤ K * B := by
  rw [← sq_le_sq₀ (norm_nonneg v) (mul_nonneg hK hB), EuclideanSpace.real_norm_sq_eq, mul_pow]
  calc ∑ i : ι, (v i) ^ 2
    _ ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i)]; exact sq_le_sq₀ (abs_nonneg _) hB |>.mpr (hv i)
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg B)

private lemma abs_coord_sub_le_norm {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) (i : ι) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i

private lemma abs_coord_le_of_mem_boxCube {ι : Type*} {N : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ ODE.boxCube ι 0 N) (i : ι) : |x i| ≤ N := by
  have hxi := (ODE.mem_boxCube_iff.mp hx) i
  rw [abs_of_nonneg hxi.1]; exact hxi.2

private lemma abs_div_mul_sub_le {ι : Type*} [Fintype ι] {N α : ℝ} (hN : 0 < N)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ ODE.boxCube ι 0 N) (hy : y ∈ ODE.boxCube ι 0 N)
    (i j : ι) :
    |(α / N) * x i * x j - (α / N) * y i * y j| ≤ 2 * |α| * ‖x - y‖ := by
  have hrew : (α / N) * x i * x j - (α / N) * y i * y j =
      (α / N) * ((x i - y i) * x j + y i * (x j - y j)) := by ring
  rw [hrew, abs_mul, abs_div, abs_of_pos hN]
  have hxj := abs_coord_le_of_mem_boxCube hx j
  have hyi := abs_coord_le_of_mem_boxCube hy i
  have hdi := abs_coord_sub_le_norm x y i
  have hdj := abs_coord_sub_le_norm x y j
  have hinner : |(x i - y i) * x j + y i * (x j - y j)| ≤ 2 * N * ‖x - y‖ := calc
    |(x i - y i) * x j + y i * (x j - y j)|
      ≤ |x i - y i| * |x j| + |y i| * |x j - y j| := by
        simpa only [abs_mul] using abs_add_le ((x i - y i) * x j) (y i * (x j - y j))
    _ ≤ ‖x - y‖ * N + N * ‖x - y‖ := add_le_add
        (mul_le_mul hdi hxj (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hyi hdj (abs_nonneg _) hN.le)
    _ = 2 * N * ‖x - y‖ := by ring
  calc |α| / N * |(x i - y i) * x j + y i * (x j - y j)|
    _ ≤ |α| / N * (2 * N * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hinner (div_nonneg (abs_nonneg α) hN.le)
    _ = 2 * |α| * ‖x - y‖ := by have := hN.ne'; field_simp

private lemma abs_div_mul_param_sub_le {ι : Type*} {N α₁ α₂ : ℝ} (hN : 0 < N)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ ODE.boxCube ι 0 N) (i j : ι) :
    |(α₁ / N) * z i * z j - (α₂ / N) * z i * z j| ≤ N * |α₁ - α₂| := by
  have hrew : (α₁ / N) * z i * z j - (α₂ / N) * z i * z j =
      ((α₁ - α₂) / N) * (z i * z j) := by ring
  rw [hrew, abs_mul, abs_div, abs_of_pos hN, abs_mul]
  have hzi := abs_coord_le_of_mem_boxCube hz i
  have hzj := abs_coord_le_of_mem_boxCube hz j
  calc |α₁ - α₂| / N * (|z i| * |z j|)
    _ ≤ |α₁ - α₂| / N * (N * N) := mul_le_mul_of_nonneg_left
        (mul_le_mul hzi hzj (abs_nonneg _) hN.le) (div_nonneg (abs_nonneg _) hN.le)
    _ = N * |α₁ - α₂| := by have := hN.ne'; field_simp

private lemma abs_lin3_le {a b c d₁ d₂ d₃ D : ℝ}
    (h₁ : |d₁| ≤ D) (h₂ : |d₂| ≤ D) (h₃ : |d₃| ≤ D) :
    |a * d₁ + b * d₂ + c * d₃| ≤ (|a| + |b| + |c|) * D := by
  calc |a * d₁ + b * d₂ + c * d₃|
    _ ≤ |a * d₁ + b * d₂| + |c * d₃| := abs_add_le _ _
    _ ≤ (|a * d₁| + |b * d₂|) + |c * d₃| := add_le_add (abs_add_le _ _) le_rfl
    _ = |a| * |d₁| + |b| * |d₂| + |c| * |d₃| := by simp only [abs_mul]
    _ ≤ |a| * D + |b| * D + |c| * D := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg a))
          (mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)))
        (mul_le_mul_of_nonneg_left h₃ (abs_nonneg c))
    _ = (|a| + |b| + |c|) * D := by ring

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {m : ℕ} {F : Fin m → α → ℝ}
    (hF : ∀ j, Continuous (F j)) : Continuous (fun a ↦ ∑ j : Fin m, F j a) := by
  fun_prop

end PrivateHelpers

/-! ## Four-Compartment SEIR Parameter Space and Sampling Hyperrectangle -/

/-- Rate-parameter triple `(α, β, γ)` for the four-compartment SEIR epidemiological ODE. -/
@[ext]
structure SEIRParam where
  /-- Transmission / contact-infection rate `α`. -/
  α : ℝ
  /-- Incubation / progression rate `β` from exposed `E` to infected `I`. -/
  β : ℝ
  /-- Removal / recovery rate `γ` from infected `I` to recovered `R`. -/
  γ : ℝ

/-- Canonical coordinate equivalence between `SEIRParam` and `EuclideanSpace ℝ (Fin 3)`. -/
def SEIRParam.toEuclidean : SEIRParam ≃ EuclideanSpace ℝ (Fin 3) where
  toFun θ := WithLp.toLp 2 ![θ.α, θ.β, θ.γ]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv θ := by ext <;> rfl
  right_inv v := by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

/-- Defining equality for `SEIRParam.toEuclidean`. -/
theorem SEIRParam.toEuclidean_def (θ : SEIRParam) :
    θ.toEuclidean = WithLp.toLp 2 ![θ.α, θ.β, θ.γ] := rfl

@[simp, grind =]
theorem SEIRParam.toEuclidean_apply_zero (θ : SEIRParam) : θ.toEuclidean 0 = θ.α := rfl

@[simp, grind =]
theorem SEIRParam.toEuclidean_apply_one (θ : SEIRParam) : θ.toEuclidean 1 = θ.β := rfl

@[simp, grind =]
theorem SEIRParam.toEuclidean_apply_two (θ : SEIRParam) : θ.toEuclidean 2 = θ.γ := rfl

@[simp, grind =]
theorem SEIRParam.toEuclidean_symm_alpha (v : EuclideanSpace ℝ (Fin 3)) :
    (SEIRParam.toEuclidean.symm v).α = v 0 := rfl

@[simp, grind =]
theorem SEIRParam.toEuclidean_symm_beta (v : EuclideanSpace ℝ (Fin 3)) :
    (SEIRParam.toEuclidean.symm v).β = v 1 := rfl

@[simp, grind =]
theorem SEIRParam.toEuclidean_symm_gamma (v : EuclideanSpace ℝ (Fin 3)) :
    (SEIRParam.toEuclidean.symm v).γ = v 2 := rfl

/-- Euclidean metric space structure on `SEIRParam` pulled back along `SEIRParam.toEuclidean`. -/
noncomputable instance instMetricSpaceSEIRParam : MetricSpace SEIRParam :=
  MetricSpace.induced SEIRParam.toEuclidean SEIRParam.toEuclidean.injective inferInstance

/-- Distance in `SEIRParam` equals the Euclidean distance of `SEIRParam.toEuclidean` images. -/
theorem SEIRParam.dist_eq (θ₁ θ₂ : SEIRParam) :
    dist θ₁ θ₂ = dist θ₁.toEuclidean θ₂.toEuclidean := rfl

/-- `SEIRParam.toEuclidean` is an isometry onto `EuclideanSpace ℝ (Fin 3)`. -/
theorem SEIRParam.isometry_toEuclidean : Isometry SEIRParam.toEuclidean := fun _ _ ↦ rfl

/-- `SEIRParam.toEuclidean.symm` is an isometry from `EuclideanSpace ℝ (Fin 3)` to `SEIRParam`. -/
theorem SEIRParam.isometry_toEuclidean_symm : Isometry SEIRParam.toEuclidean.symm := by
  rw [isometry_iff_dist_eq]; intro v₁ v₂
  rw [SEIRParam.dist_eq, SEIRParam.toEuclidean.apply_symm_apply,
    SEIRParam.toEuclidean.apply_symm_apply]

/-- Continuity of the transmission-rate projection `θ ↦ θ.α` on `SEIRParam`. -/
theorem SEIRParam.continuous_alpha : Continuous (fun θ : SEIRParam ↦ θ.α) :=
  (EuclideanSpace.proj (0 : Fin 3)).continuous.comp SEIRParam.isometry_toEuclidean.continuous

/-- Continuity of the progression-rate projection `θ ↦ θ.β` on `SEIRParam`. -/
theorem SEIRParam.continuous_beta : Continuous (fun θ : SEIRParam ↦ θ.β) :=
  (EuclideanSpace.proj (1 : Fin 3)).continuous.comp SEIRParam.isometry_toEuclidean.continuous

/-- Continuity of the recovery-rate projection `θ ↦ θ.γ` on `SEIRParam`. -/
theorem SEIRParam.continuous_gamma : Continuous (fun θ : SEIRParam ↦ θ.γ) :=
  (EuclideanSpace.proj (2 : Fin 3)).continuous.comp SEIRParam.isometry_toEuclidean.continuous

/-- Coordinatewise nonnegative clamping `θ ↦ ⟨max θ.α 0, max θ.β 0, max θ.γ 0⟩` on `SEIRParam`. -/
def SEIRParam.clampNonneg (θ : SEIRParam) : SEIRParam :=
  ⟨max θ.α 0, max θ.β 0, max θ.γ 0⟩

/-- Defining equality for `SEIRParam.clampNonneg`. -/
theorem SEIRParam.clampNonneg_def (θ : SEIRParam) :
    θ.clampNonneg = ⟨max θ.α 0, max θ.β 0, max θ.γ 0⟩ := rfl

@[simp, grind =]
theorem SEIRParam.clampNonneg_alpha (θ : SEIRParam) : θ.clampNonneg.α = max θ.α 0 := rfl

@[simp, grind =]
theorem SEIRParam.clampNonneg_beta (θ : SEIRParam) : θ.clampNonneg.β = max θ.β 0 := rfl

@[simp, grind =]
theorem SEIRParam.clampNonneg_gamma (θ : SEIRParam) : θ.clampNonneg.γ = max θ.γ 0 := rfl

/-- Epidemiological nonnegativity predicate `0 ≤ θ.α ∧ 0 ≤ θ.β ∧ 0 ≤ θ.γ` on `SEIRParam`. -/
def IsNonnegSEIRParam (θ : SEIRParam) : Prop :=
  0 ≤ θ.α ∧ 0 ≤ θ.β ∧ 0 ≤ θ.γ

/-- Defining equality for `IsNonnegSEIRParam`. -/
theorem isNonnegSEIRParam_def (θ : SEIRParam) :
    IsNonnegSEIRParam θ = (0 ≤ θ.α ∧ 0 ≤ θ.β ∧ 0 ≤ θ.γ) := rfl

@[simp, grind =]
theorem isNonnegSEIRParam_iff {θ : SEIRParam} :
    IsNonnegSEIRParam θ ↔ 0 ≤ θ.α ∧ 0 ≤ θ.β ∧ 0 ≤ θ.γ := Iff.rfl

/-- Clamping any `SEIRParam` produces a parameter satisfying `IsNonnegSEIRParam`. -/
theorem SEIRParam.isNonnegSEIRParam_clampNonneg (θ : SEIRParam) :
    IsNonnegSEIRParam θ.clampNonneg :=
  ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩

/-- `SEIRParam.clampNonneg` fixes every nonnegative SEIR parameter. -/
theorem SEIRParam.clampNonneg_eq_self {θ : SEIRParam} (hθ : IsNonnegSEIRParam θ) :
    θ.clampNonneg = θ := by
  ext; exacts [max_eq_left hθ.1, max_eq_left hθ.2.1, max_eq_left hθ.2.2]

/-- `SEIRParam.clampNonneg` is `1`-Lipschitz with respect to the Euclidean metric on `SEIRParam`. -/
theorem SEIRParam.lipschitzWith_one_clampNonneg : LipschitzWith 1 SEIRParam.clampNonneg := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, SEIRParam.dist_eq, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, SEIRParam.toEuclidean_apply_zero, SEIRParam.toEuclidean_apply_one,
    SEIRParam.toEuclidean_apply_two, SEIRParam.clampNonneg_alpha, SEIRParam.clampNonneg_beta,
    SEIRParam.clampNonneg_gamma]
  have hmax (a b : ℝ) : (max a 0 - max b 0) ^ 2 ≤ (a - b) ^ 2 := by
    have hab : |max a 0 - max b 0| ≤ |a - b| := by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;>
        exact ⟨by linarith [le_abs_self (a - b), neg_abs_le (a - b)],
          by linarith [le_abs_self (a - b), neg_abs_le (a - b)]⟩
    rw [← sq_abs (max a 0 - max b 0), ← sq_abs (a - b)]
    exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr hab
  exact add_le_add (add_le_add (hmax θ₁.α θ₂.α) (hmax θ₁.β θ₂.β)) (hmax θ₁.γ θ₂.γ)

/-- `SEIRParam.clampNonneg` is continuous on `SEIRParam`. -/
theorem SEIRParam.continuous_clampNonneg : Continuous SEIRParam.clampNonneg :=
  SEIRParam.lipschitzWith_one_clampNonneg.continuous

/-- Compact prior/sampling hyperrectangle `[0, 2] × [0, 1] × [0, 1]` for SEIR parameters. -/
def seirSamplingBox : Set SEIRParam :=
  {θ | θ.α ∈ Icc 0 2 ∧ θ.β ∈ Icc 0 1 ∧ θ.γ ∈ Icc 0 1}

/-- Defining equality for `seirSamplingBox`. -/
theorem seirSamplingBox_def :
    seirSamplingBox = {θ | θ.α ∈ Icc 0 2 ∧ θ.β ∈ Icc 0 1 ∧ θ.γ ∈ Icc 0 1} := rfl

@[simp, grind =]
theorem mem_seirSamplingBox_iff {θ : SEIRParam} :
    θ ∈ seirSamplingBox ↔ θ.α ∈ Icc 0 2 ∧ θ.β ∈ Icc 0 1 ∧ θ.γ ∈ Icc 0 1 := Iff.rfl

/-- Every parameter in `seirSamplingBox` satisfies `IsNonnegSEIRParam`. -/
theorem isNonnegSEIRParam_of_mem_seirSamplingBox {θ : SEIRParam} (hθ : θ ∈ seirSamplingBox) :
    IsNonnegSEIRParam θ := ⟨hθ.1.1, hθ.2.1.1, hθ.2.2.1⟩

/-- The sampling hyperrectangle `seirSamplingBox` is nonempty. -/
theorem nonempty_seirSamplingBox : seirSamplingBox.Nonempty :=
  ⟨⟨0, 0, 0⟩, ⟨left_mem_Icc.mpr zero_le_two, left_mem_Icc.mpr zero_le_one,
    left_mem_Icc.mpr zero_le_one⟩⟩

/-- The sampling hyperrectangle `seirSamplingBox` is closed in `SEIRParam`. -/
theorem isClosed_seirSamplingBox : IsClosed seirSamplingBox :=
  (isClosed_Icc.preimage SEIRParam.continuous_alpha).inter
    ((isClosed_Icc.preimage SEIRParam.continuous_beta).inter
      (isClosed_Icc.preimage SEIRParam.continuous_gamma))

/-- The sampling hyperrectangle `seirSamplingBox` is compact in `SEIRParam`. -/
theorem isCompact_seirSamplingBox : IsCompact seirSamplingBox := by
  let boxE : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | v 0 ∈ Icc 0 2 ∧ v 1 ∈ Icc 0 1 ∧ v 2 ∈ Icc 0 1}
  have hclosed : IsClosed boxE :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
      ((isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous))
  have hbnd : Bornology.IsBounded boxE := isBounded_iff_forall_norm_le.mpr ⟨4, fun v hv ↦ by
    have hv_abs : ∀ i : Fin 3, |v i| ≤ 2 := fun i ↦ by
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [abs_of_nonneg hv.1.1]; exact hv.1.2
      · rw [abs_of_nonneg hv.2.1.1]; exact hv.2.1.2.trans one_le_two
      · rw [abs_of_nonneg hv.2.2.1]; exact hv.2.2.2.trans one_le_two
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      norm_piLp_le_of_abs_le (K := 2) (B := 2) zero_le_two zero_le_two (by norm_num) hv_abs⟩
  have himg : SEIRParam.toEuclidean.symm '' boxE = seirSamplingBox := by
    ext θ
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨hv.1, hv.2.1, hv.2.2⟩,
      fun hθ ↦ ⟨θ.toEuclidean, ⟨hθ.1, hθ.2.1, hθ.2.2⟩, SEIRParam.toEuclidean.symm_apply_apply θ⟩⟩
  exact himg ▸ (isCompact_of_isClosed_isBounded hclosed hbnd).image
    SEIRParam.isometry_toEuclidean_symm.continuous

/-! ## Four-Compartment SEIR Vector Field, Well-Posedness, and Stability -/

/-- Right-hand side vector field of the four-compartment SEIR ODE on `EuclideanSpace ℝ (Fin 4)`
with state coordinates `(0 = S, 1 = E, 2 = I, 3 = R)` and total population `N`. -/
noncomputable def seirField (N : ℝ) (θ : SEIRParam)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![-(θ.α / N) * x 0 * x 2, (θ.α / N) * x 0 * x 2 - θ.β * x 1,
      θ.β * x 1 - θ.γ * x 2, θ.γ * x 2]

/-- Defining equality for `seirField`. -/
theorem seirField_def (N : ℝ) (θ : SEIRParam) (x : EuclideanSpace ℝ (Fin 4)) :
    seirField N θ x = WithLp.toLp 2
      ![-(θ.α / N) * x 0 * x 2, (θ.α / N) * x 0 * x 2 - θ.β * x 1,
        θ.β * x 1 - θ.γ * x 2, θ.γ * x 2] := rfl

@[simp, grind =]
theorem seirField_apply_zero (N : ℝ) (θ : SEIRParam) (x : EuclideanSpace ℝ (Fin 4)) :
    seirField N θ x 0 = -(θ.α / N) * x 0 * x 2 := rfl

@[simp, grind =]
theorem seirField_apply_one (N : ℝ) (θ : SEIRParam) (x : EuclideanSpace ℝ (Fin 4)) :
    seirField N θ x 1 = (θ.α / N) * x 0 * x 2 - θ.β * x 1 := rfl

@[simp, grind =]
theorem seirField_apply_two (N : ℝ) (θ : SEIRParam) (x : EuclideanSpace ℝ (Fin 4)) :
    seirField N θ x 2 = θ.β * x 1 - θ.γ * x 2 := rfl

@[simp, grind =]
theorem seirField_apply_three (N : ℝ) (θ : SEIRParam) (x : EuclideanSpace ℝ (Fin 4)) :
    seirField N θ x 3 = θ.γ * x 2 := rfl

/-- Total-population conservation for the SEIR vector field: the four compartment derivatives sum
identically to `0`. -/
theorem sum_seirField_eq_zero (N : ℝ) (θ : SEIRParam) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, seirField N θ x i = 0 := by
  rw [Fin.sum_univ_four]
  simp only [seirField_apply_zero, seirField_apply_one, seirField_apply_two, seirField_apply_three]
  ring

/-- Boundary inwardness of `seirField` on `ODE.nonnegOrthant (Fin 4)` for positive population `N`
and nonnegative SEIR parameters `θ`. -/
theorem seirField_inward_nonnegOrthant {N : ℝ} (hN : 0 < N) {θ : SEIRParam}
    (hθ : IsNonnegSEIRParam θ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 4)) (i : Fin 4) (hxi : x i = 0) :
    0 ≤ seirField N θ x i := by
  have hx_nn := ODE.mem_nonnegOrthant_iff.mp hx
  obtain ⟨hα, hβ, hγ⟩ := hθ
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · simp only [seirField_apply_zero, hxi, mul_zero, zero_mul, le_rfl]
  · simp only [seirField_apply_one, hxi, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hα hN.le) (hx_nn 0)) (hx_nn 2)
  · simp only [seirField_apply_two, hxi, mul_zero, sub_zero]; exact mul_nonneg hβ (hx_nn 1)
  · simp only [seirField_apply_three]; exact mul_nonneg hγ (hx_nn 2)

/-- Spatial Lipschitz constant `4 * |θ.α| + 2 * |θ.β| + 2 * |θ.γ|` for `seirField N θ` on
`ODE.boxCube (Fin 4) 0 N`. -/
noncomputable def seirLipschitzConst (θ : SEIRParam) : ℝ≥0 :=
  ⟨4 * |θ.α| + 2 * |θ.β| + 2 * |θ.γ|, by positivity⟩

/-- Defining equality for `seirLipschitzConst`. -/
theorem seirLipschitzConst_def (θ : SEIRParam) :
    seirLipschitzConst θ = ⟨4 * |θ.α| + 2 * |θ.β| + 2 * |θ.γ|, by positivity⟩ := rfl

@[simp, grind =]
theorem coe_seirLipschitzConst (θ : SEIRParam) :
    (seirLipschitzConst θ : ℝ) = 4 * |θ.α| + 2 * |θ.β| + 2 * |θ.γ| := rfl

/-- Uniform Lipschitz regularity of `seirField N θ` on `ODE.boxCube (Fin 4) 0 N` for `0 < N`. -/
theorem lipschitzOnWith_seirField_boxCube {N : ℝ} (hN : 0 < N) (θ : SEIRParam) :
    LipschitzOnWith (seirLipschitzConst θ) (seirField N θ) (ODE.boxCube (Fin 4) 0 N) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_seirLipschitzConst]
  let C : ℝ := 2 * |θ.α| + |θ.β| + |θ.γ|
  let M : ℝ := C * ‖x - y‖
  have hbil := abs_div_mul_sub_le (α := θ.α) hN hx hy 0 2
  have hd1 := abs_coord_sub_le_norm x y 1
  have hd2 := abs_coord_sub_le_norm x y 2
  have hcoord : ∀ i : Fin 4, |(seirField N θ x - seirField N θ y) i| ≤ M := fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp only [PiLp.sub_apply, seirField_apply_zero]
      rw [show -(θ.α / N) * x 0 * x 2 - -(θ.α / N) * y 0 * y 2 =
        -((θ.α / N) * x 0 * x 2 - (θ.α / N) * y 0 * y 2) by ring, abs_neg]
      exact hbil.trans (mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _))
    · simp only [PiLp.sub_apply, seirField_apply_one]
      rw [show ((θ.α / N) * x 0 * x 2 - θ.β * x 1) - ((θ.α / N) * y 0 * y 2 - θ.β * y 1) =
        ((θ.α / N) * x 0 * x 2 - (θ.α / N) * y 0 * y 2) + (-(θ.β * (x 1 - y 1))) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul]
      refine (add_le_add hbil (mul_le_mul_of_nonneg_left hd1 (abs_nonneg _))).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _)
    · simp only [PiLp.sub_apply, seirField_apply_two]
      rw [show (θ.β * x 1 - θ.γ * x 2) - (θ.β * y 1 - θ.γ * y 2) =
        θ.β * (x 1 - y 1) + (-θ.γ) * (x 2 - y 2) + 0 * (x 2 - y 2) by ring]
      refine (abs_lin3_le hd1 hd2 hd2).trans ?_
      simp only [abs_neg, abs_zero, add_zero]
      exact mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _)
    · simp only [PiLp.sub_apply, seirField_apply_three]
      rw [show θ.γ * x 2 - θ.γ * y 2 = θ.γ * (x 2 - y 2) by ring, abs_mul]
      exact (mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _))
  calc ‖seirField N θ x - seirField N θ y‖
    _ ≤ 2 * M := norm_piLp_le_of_abs_le zero_le_two (by positivity) (by norm_num) hcoord
    _ = (4 * |θ.α| + 2 * |θ.β| + 2 * |θ.γ|) * ‖x - y‖ := by dsimp only [M, C]; ring

/-- Global existence, uniqueness, simplex invariance, and population conservation on `[a, b]` for
the SEIR compartmental ODE starting in `ODE.massSimplex (Fin 4) N`. -/
theorem existsUnique_seir_sol_on_Icc {a b N : ℝ} (hab : a ≤ b) (hN : 0 < N)
    {θ : SEIRParam} (hθ : IsNonnegSEIRParam θ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      ContinuousOn x (Icc a b) ∧ x a = x₀ ∧
      (∀ t ∈ Icc a b, x t ∈ ODE.massSimplex (Fin 4) N) ∧
      (∀ t ∈ Icc a b, x t 0 + x t 1 + x t 2 + x t 3 = N) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (seirField N θ (x t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (seirField N θ (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn y (Icc a b) → y a = x₀ →
        (∀ t ∈ Ioo a b, y t ∈ ODE.boxCube (Fin 4) 0 N) →
        (∀ t ∈ Ioo a b, HasDerivAt y (seirField N θ (y t)) t) → EqOn y x (Icc a b) := by
  obtain ⟨x, hx_cont, hx_a, hx_simp, hx_dIcc, hx_dIoo, hx_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ seirField N θ) hab hN.le hx₀
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ lipschitzOnWith_seirField_boxCube hN θ)
      (fun _ _ z _ ↦ sum_seirField_eq_zero N θ z)
      (fun _ _ z hz i hzi ↦ seirField_inward_nonnegOrthant hN hθ
        (ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (ODE.mem_boxCube_iff.mp hz j).1) i hzi)
  refine ⟨x, hx_cont, hx_a, hx_simp, fun t ht ↦ ?_, hx_dIcc, hx_dIoo, hx_uniq⟩
  have hsum := (ODE.mem_massSimplex_iff.mp (hx_simp t ht)).2
  rwa [Fin.sum_univ_four] at hsum

section SEIRTrajCore

variable {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N) {θ : SEIRParam} (hθ : IsNonnegSEIRParam θ)
  {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N)

/-- Canonical SEIR trajectory on `[0, T]` extracted from `existsUnique_seir_sol_on_Icc`. -/
noncomputable def seirTraj : ℝ → EuclideanSpace ℝ (Fin 4) :=
  (existsUnique_seir_sol_on_Icc hT hN hθ hx₀).choose

/-- Defining equality for `seirTraj`. -/
theorem seirTraj_def : seirTraj hT hN hθ hx₀ = (existsUnique_seir_sol_on_Icc hT hN hθ hx₀).choose :=
  rfl

/-- Full existence, invariance, regularity, and uniqueness specification for `seirTraj`. -/
theorem seirTraj_spec :
    ContinuousOn (seirTraj hT hN hθ hx₀) (Icc 0 T) ∧
      seirTraj hT hN hθ hx₀ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, seirTraj hT hN hθ hx₀ t ∈ ODE.massSimplex (Fin 4) N) ∧
      (∀ t ∈ Icc 0 T, seirTraj hT hN hθ hx₀ t 0 + seirTraj hT hN hθ hx₀ t 1 +
        seirTraj hT hN hθ hx₀ t 2 + seirTraj hT hN hθ hx₀ t 3 = N) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (seirTraj hT hN hθ hx₀)
        (seirField N θ (seirTraj hT hN hθ hx₀ t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (seirTraj hT hN hθ hx₀)
        (seirField N θ (seirTraj hT hN hθ hx₀ t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Ioo 0 T, y t ∈ ODE.boxCube (Fin 4) 0 N) →
        (∀ t ∈ Ioo 0 T, HasDerivAt y (seirField N θ (y t)) t) →
        EqOn y (seirTraj hT hN hθ hx₀) (Icc 0 T) :=
  (existsUnique_seir_sol_on_Icc hT hN hθ hx₀).choose_spec

/-- `seirTraj` is continuous on `[0, T]`. -/
theorem continuousOn_seirTraj : ContinuousOn (seirTraj hT hN hθ hx₀) (Icc 0 T) :=
  (seirTraj_spec hT hN hθ hx₀).1

@[simp, grind =]
theorem seirTraj_zero : seirTraj hT hN hθ hx₀ 0 = x₀ := (seirTraj_spec hT hN hθ hx₀).2.1

/-- `seirTraj` remains in `ODE.massSimplex (Fin 4) N` at every `t ∈ [0, T]`. -/
theorem seirTraj_mem_massSimplex {t : ℝ} (ht : t ∈ Icc 0 T) :
    seirTraj hT hN hθ hx₀ t ∈ ODE.massSimplex (Fin 4) N :=
  (seirTraj_spec hT hN hθ hx₀).2.2.1 t ht

/-- Every compartment of `seirTraj` is nonnegative on `[0, T]`. -/
theorem seirTraj_nonneg {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 4) :
    0 ≤ seirTraj hT hN hθ hx₀ t i :=
  (ODE.mem_massSimplex_iff.mp (seirTraj_mem_massSimplex hT hN hθ hx₀ ht)).1 i

/-- Total-population conservation `S(t) + E(t) + I(t) + R(t) = N` along `seirTraj` on `[0, T]`. -/
theorem sum_seirTraj_eq {t : ℝ} (ht : t ∈ Icc 0 T) :
    seirTraj hT hN hθ hx₀ t 0 + seirTraj hT hN hθ hx₀ t 1 +
      seirTraj hT hN hθ hx₀ t 2 + seirTraj hT hN hθ hx₀ t 3 = N :=
  (seirTraj_spec hT hN hθ hx₀).2.2.2.1 t ht

/-- `seirTraj` satisfies `HasDerivWithinAt` on `[0, T]`. -/
theorem hasDerivWithinAt_seirTraj {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (seirTraj hT hN hθ hx₀)
      (seirField N θ (seirTraj hT hN hθ hx₀ t)) (Icc 0 T) t :=
  (seirTraj_spec hT hN hθ hx₀).2.2.2.2.1 t ht

/-- `seirTraj` satisfies `HasDerivAt` on the open interval `(0, T)`. -/
theorem hasDerivAt_seirTraj {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (seirTraj hT hN hθ hx₀) (seirField N θ (seirTraj hT hN hθ hx₀ t)) t :=
  (seirTraj_spec hT hN hθ hx₀).2.2.2.2.2.1 t ht

/-- Any continuous solution of the SEIR ODE on `[0, T]` starting at `x₀` and staying in
`ODE.boxCube (Fin 4) 0 N` on `(0, T)` agrees with `seirTraj` on `[0, T]`. -/
theorem eqOn_seirTraj_of_sol {y : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = x₀)
    (hy_box : ∀ t ∈ Ioo 0 T, y t ∈ ODE.boxCube (Fin 4) 0 N)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (seirField N θ (y t)) t) :
    EqOn y (seirTraj hT hN hθ hx₀) (Icc 0 T) :=
  (seirTraj_spec hT hN hθ hx₀).2.2.2.2.2.2 y hy_cont hy0 hy_box hy_deriv

end SEIRTrajCore

private lemma seirTraj_congr_param {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    {θ₁ θ₂ : SEIRParam} (h : θ₁ = θ₂) (hθ₁ : IsNonnegSEIRParam θ₁) (hθ₂ : IsNonnegSEIRParam θ₂)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N) (t : ℝ) :
    seirTraj hT hN hθ₁ hx₀ t = seirTraj hT hN hθ₂ hx₀ t := by
  subst h; rfl

/-- Evaluating `seirTraj` at `θ.clampNonneg` agrees with `seirTraj` at `θ` whenever
`IsNonnegSEIRParam θ`. -/
theorem seirTraj_clampNonneg_of_isNonneg {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    {θ : SEIRParam} (hθ : IsNonnegSEIRParam θ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N) (t : ℝ) :
    seirTraj hT hN θ.isNonnegSEIRParam_clampNonneg hx₀ t = seirTraj hT hN hθ hx₀ t :=
  seirTraj_congr_param hT hN (θ.clampNonneg_eq_self hθ) θ.isNonnegSEIRParam_clampNonneg hθ hx₀ t

/-- Pointwise parameter-perturbation bound for `seirField` on `ODE.boxCube (Fin 4) 0 N`. -/
theorem norm_seirField_sub_param_le {N : ℝ} (hN : 0 < N) (θ₁ θ₂ : SEIRParam)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ ODE.boxCube (Fin 4) 0 N) :
    ‖seirField N θ₁ z - seirField N θ₂ z‖ ≤
      2 * N * (|θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.γ - θ₂.γ|) := by
  let D : ℝ := |θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.γ - θ₂.γ|
  let B : ℝ := N * D
  have hbil := abs_div_mul_param_sub_le (α₁ := θ₁.α) (α₂ := θ₂.α) hN hz 0 2
  have hz1 := abs_coord_le_of_mem_boxCube hz 1
  have hz2 := abs_coord_le_of_mem_boxCube hz 2
  have hcoord : ∀ i : Fin 4, |(seirField N θ₁ z - seirField N θ₂ z) i| ≤ B := fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp only [PiLp.sub_apply, seirField_apply_zero]
      rw [show -(θ₁.α / N) * z 0 * z 2 - -(θ₂.α / N) * z 0 * z 2 =
        -((θ₁.α / N) * z 0 * z 2 - (θ₂.α / N) * z 0 * z 2) by ring, abs_neg]
      exact hbil.trans (mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by dsimp only [D]; ring_nf; positivity)) hN.le)
    · simp only [PiLp.sub_apply, seirField_apply_one]
      rw [show ((θ₁.α / N) * z 0 * z 2 - θ₁.β * z 1) - ((θ₂.α / N) * z 0 * z 2 - θ₂.β * z 1) =
        ((θ₁.α / N) * z 0 * z 2 - (θ₂.α / N) * z 0 * z 2) + (-((θ₁.β - θ₂.β) * z 1)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, mul_comm |θ₁.β - θ₂.β|]
      refine (add_le_add hbil (mul_le_mul_of_nonneg_right hz1 (abs_nonneg _))).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by dsimp only [D]; ring_nf; positivity)) hN.le
    · simp only [PiLp.sub_apply, seirField_apply_two]
      rw [show (θ₁.β * z 1 - θ₁.γ * z 2) - (θ₂.β * z 1 - θ₂.γ * z 2) =
        (θ₁.β - θ₂.β) * z 1 + (-(θ₁.γ - θ₂.γ)) * z 2 + 0 * z 2 by ring]
      refine (abs_lin3_le hz1 hz2 hz2).trans ?_
      simp only [abs_neg, abs_zero, add_zero, mul_comm _ N]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by dsimp only [D]; ring_nf; positivity)) hN.le
    · simp only [PiLp.sub_apply, seirField_apply_three]
      rw [show θ₁.γ * z 2 - θ₂.γ * z 2 = (θ₁.γ - θ₂.γ) * z 2 by ring, abs_mul, mul_comm _ |z 2|]
      exact (mul_le_mul_of_nonneg_right hz2 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by dsimp only [D]; ring_nf; positivity)) hN.le)
  calc ‖seirField N θ₁ z - seirField N θ₂ z‖
    _ ≤ 2 * B := norm_piLp_le_of_abs_le zero_le_two (by positivity) (by norm_num) hcoord
    _ = 2 * N * (|θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.γ - θ₂.γ|) := by dsimp only [B, D]; ring

/-- Grönwall parameter-perturbation stability bound for `seirTraj` on `[0, T]`. -/
theorem norm_seirTraj_sub_le {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    {θ₁ θ₂ : SEIRParam} (hθ₁ : IsNonnegSEIRParam θ₁) (hθ₂ : IsNonnegSEIRParam θ₂)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖seirTraj hT hN hθ₁ hx₀ t - seirTraj hT hN hθ₂ hx₀ t‖ ≤
      gronwallBound 0 (seirLipschitzConst θ₁)
        (2 * N * (|θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.γ - θ₂.γ|)) t := by
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ seirField N θ₁) (v₂ := fun _ ↦ seirField N θ₂)
    (s := fun _ ↦ ODE.boxCube (Fin 4) 0 N) (L := seirLipschitzConst θ₁)
    (δ := 2 * N * (|θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.γ - θ₂.γ|))
    (continuousOn_seirTraj hT hN hθ₁ hx₀) (fun _ hs ↦ hasDerivAt_seirTraj hT hN hθ₁ hx₀ hs)
    (fun _ hs ↦ ODE.massSimplex_subset_boxCube (Fin 4) N
      (seirTraj_mem_massSimplex hT hN hθ₁ hx₀ (Ioo_subset_Icc_self hs)))
    (continuousOn_seirTraj hT hN hθ₂ hx₀) (fun _ hs ↦ hasDerivAt_seirTraj hT hN hθ₂ hx₀ hs)
    (fun _ hs ↦ ODE.massSimplex_subset_boxCube (Fin 4) N
      (seirTraj_mem_massSimplex hT hN hθ₂ hx₀ (Ioo_subset_Icc_self hs)))
    (fun _ _ _ hu _ hw ↦ (lipschitzOnWith_seirField_boxCube hN θ₁).norm_sub_le hu hw)
    (fun _ hs ↦ norm_seirField_sub_param_le hN θ₁ θ₂ (ODE.massSimplex_subset_boxCube (Fin 4) N
      (seirTraj_mem_massSimplex hT hN hθ₂ hx₀ (Ioo_subset_Icc_self hs)))) t ht
  simpa only [seirTraj_zero, sub_self, norm_zero, sub_zero] using hgr

/-- Continuity of the clamped SEIR state map
`θ ↦ seirTraj hT hN θ.isNonnegSEIRParam_clampNonneg hx₀ t` for every `t ∈ [0, T]`. -/
theorem continuous_seirTraj_clampNonneg {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun θ : SEIRParam ↦ seirTraj hT hN θ.isNonnegSEIRParam_clampNonneg hx₀ t) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let εFun : SEIRParam → ℝ := fun θ ↦ 2 * N * (|θ₀.clampNonneg.α - θ.clampNonneg.α| +
    |θ₀.clampNonneg.β - θ.clampNonneg.β| + |θ₀.clampNonneg.γ - θ.clampNonneg.γ|)
  have hε_cont : Continuous εFun := by
    have := SEIRParam.continuous_alpha.comp SEIRParam.continuous_clampNonneg
    have := SEIRParam.continuous_beta.comp SEIRParam.continuous_clampNonneg
    have := SEIRParam.continuous_gamma.comp SEIRParam.continuous_clampNonneg
    dsimp only [εFun]; fun_prop
  have hbound_cont : Continuous (fun θ : SEIRParam ↦
      gronwallBound 0 (seirLipschitzConst θ₀.clampNonneg) (εFun θ) t) :=
    (gronwallBound_continuous_ε 0 (seirLipschitzConst θ₀.clampNonneg) t).comp hε_cont
  have hbound_zero : gronwallBound 0 (seirLipschitzConst θ₀.clampNonneg) (εFun θ₀) t = 0 := by
    simp only [εFun, sub_self, abs_zero, add_zero, mul_zero, gronwallBound_ε0_δ0]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun θ ↦ ?_)
    (hbound_zero ▸ hbound_cont.continuousAt.tendsto)
  rw [norm_sub_rev]
  exact norm_seirTraj_sub_le hT hN θ₀.isNonnegSEIRParam_clampNonneg
    θ.isNonnegSEIRParam_clampNonneg hx₀ ht

/-! ## Classical Nonlinear Least Squares (NLLS) Parameter Estimation -/

section SEIRNLLS

variable {m : ℕ} (tObs yI yR : Fin m → ℝ) {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
  {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N)

/-- Nonlinear least squares (NLLS) parameter-estimation objective for the SEIR ODE, summing the
squared residuals of recovered `R(t_j)` and infected `I(t_j)` counts across observation timestamps
`tObs : Fin m → ℝ`. -/
noncomputable def seirNLLSObjective (θ : SEIRParam) : ℝ :=
  ∑ j : Fin m,
    ((yR j - seirTraj hT hN θ.isNonnegSEIRParam_clampNonneg hx₀ (tObs j) 3) ^ 2 +
      (yI j - seirTraj hT hN θ.isNonnegSEIRParam_clampNonneg hx₀ (tObs j) 2) ^ 2)

/-- Defining equality for `seirNLLSObjective`. -/
theorem seirNLLSObjective_def (θ : SEIRParam) :
    seirNLLSObjective tObs yI yR hT hN hx₀ θ = ∑ j : Fin m,
      ((yR j - seirTraj hT hN θ.isNonnegSEIRParam_clampNonneg hx₀ (tObs j) 3) ^ 2 +
        (yI j - seirTraj hT hN θ.isNonnegSEIRParam_clampNonneg hx₀ (tObs j) 2) ^ 2) := rfl

/-- Evaluation formula for `seirNLLSObjective` on nonnegative SEIR parameters `θ` directly in terms
of `seirTraj hT hN hθ hx₀`. -/
theorem seirNLLSObjective_eq_of_isNonneg {θ : SEIRParam} (hθ : IsNonnegSEIRParam θ) :
    seirNLLSObjective tObs yI yR hT hN hx₀ θ = ∑ j : Fin m,
      ((yR j - seirTraj hT hN hθ hx₀ (tObs j) 3) ^ 2 +
        (yI j - seirTraj hT hN hθ hx₀ (tObs j) 2) ^ 2) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [seirTraj_clampNonneg_of_isNonneg hT hN hθ hx₀ (tObs j)]

/-- `seirNLLSObjective` is nonnegative for all parameter vectors `θ`. -/
theorem seirNLLSObjective_nonneg (θ : SEIRParam) : 0 ≤ seirNLLSObjective tObs yI yR hT hN hx₀ θ :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For any nonnegative SEIR parameter `θ`, `seirNLLSObjective` vanishes if and only if the
simulated recovered `R(t_j)` and infected `I(t_j)` trajectories match `(yR j, yI j)` at every
observation timestamp `j : Fin m`. -/
theorem seirNLLSObjective_eq_zero_iff {θ : SEIRParam} (hθ : IsNonnegSEIRParam θ) :
    seirNLLSObjective tObs yI yR hT hN hx₀ θ = 0 ↔
      ∀ j : Fin m, seirTraj hT hN hθ hx₀ (tObs j) 3 = yR j ∧
        seirTraj hT hN hθ hx₀ (tObs j) 2 = yI j := by
  rw [seirNLLSObjective_eq_of_isNonneg tObs yI yR hT hN hx₀ hθ,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j)
    have hR0 : yR j - seirTraj hT hN hθ hx₀ (tObs j) 3 = 0 := by
      nlinarith [sq_nonneg (yR j - seirTraj hT hN hθ hx₀ (tObs j) 3),
        sq_nonneg (yI j - seirTraj hT hN hθ hx₀ (tObs j) 2)]
    have hI0 : yI j - seirTraj hT hN hθ hx₀ (tObs j) 2 = 0 := by
      nlinarith [sq_nonneg (yR j - seirTraj hT hN hθ hx₀ (tObs j) 3),
        sq_nonneg (yI j - seirTraj hT hN hθ hx₀ (tObs j) 2)]
    exact ⟨(sub_eq_zero.mp hR0).symm, (sub_eq_zero.mp hI0).symm⟩
  · rw [(h j).1, (h j).2, sub_self, sub_self, zero_pow two_ne_zero, add_zero]

/-- Continuity of `seirNLLSObjective` on `SEIRParam` whenever all observation timestamps lie in
`[0, T]`. -/
theorem continuous_seirNLLSObjective (htObs : ∀ j : Fin m, tObs j ∈ Icc 0 T) :
    Continuous (seirNLLSObjective tObs yI yR hT hN hx₀) := by
  rw [funext (seirNLLSObjective_def tObs yI yR hT hN hx₀)]
  refine continuous_sum_fin fun j ↦ ?_
  have htraj := continuous_seirTraj_clampNonneg hT hN hx₀ (htObs j)
  have hR := (EuclideanSpace.proj (3 : Fin 4)).continuous.comp htraj
  have hI := (EuclideanSpace.proj (2 : Fin 4)).continuous.comp htraj
  exact ((continuous_const.sub hR).pow 2).add ((continuous_const.sub hI).pow 2)

/-- Existence of a global NLLS parameter minimizer over `seirSamplingBox` whenever all observation
timestamps lie in `[0, T]`. -/
theorem exists_min_seirNLLSObjective_on_seirSamplingBox (htObs : ∀ j : Fin m, tObs j ∈ Icc 0 T) :
    ∃ θStar ∈ seirSamplingBox, ∀ θ ∈ seirSamplingBox,
      seirNLLSObjective tObs yI yR hT hN hx₀ θStar ≤
        seirNLLSObjective tObs yI yR hT hN hx₀ θ := by
  obtain ⟨θStar, hθStar, hmin⟩ := isCompact_seirSamplingBox.exists_isMinOn
    nonempty_seirSamplingBox (continuous_seirNLLSObjective tObs yI yR hT hN hx₀ htObs).continuousOn
  exact ⟨θStar, hθStar, isMinOn_iff.mp hmin⟩

end SEIRNLLS

/-- On noiseless observations `(yI, yR)` simulated from `θTrue`, the NLLS objective vanishes
identically at `θTrue`. -/
theorem seirNLLSObjective_noiseless_eq_zero {m : ℕ} (tObs : Fin m → ℝ)
    {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N)
    {θTrue : SEIRParam} (hθTrue : IsNonnegSEIRParam θTrue) :
    seirNLLSObjective tObs (fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 2)
      (fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 3) hT hN hx₀ θTrue = 0 :=
  (seirNLLSObjective_eq_zero_iff tObs _ _ hT hN hx₀ hθTrue).mpr fun _ ↦ ⟨rfl, rfl⟩

/-- Exact zero-error identifiability characterization on noiseless SEIR observations: a nonnegative
parameter `θ` attains NLLS objective at most that of `θTrue` if and only if its simulated `R` and
`I` trajectories coincide with those of `θTrue` at every observation timestamp `tObs j`. -/
theorem seirNLLSObjective_noiseless_min_iff {m : ℕ} (tObs : Fin m → ℝ)
    {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 4) N)
    {θTrue θ : SEIRParam} (hθTrue : IsNonnegSEIRParam θTrue) (hθ : IsNonnegSEIRParam θ) :
    seirNLLSObjective tObs (fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 2)
        (fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 3) hT hN hx₀ θ ≤
      seirNLLSObjective tObs (fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 2)
        (fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 3) hT hN hx₀ θTrue ↔
      ∀ j : Fin m, seirTraj hT hN hθ hx₀ (tObs j) 3 = seirTraj hT hN hθTrue hx₀ (tObs j) 3 ∧
        seirTraj hT hN hθ hx₀ (tObs j) 2 = seirTraj hT hN hθTrue hx₀ (tObs j) 2 := by
  let yI : Fin m → ℝ := fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 2
  let yR : Fin m → ℝ := fun j ↦ seirTraj hT hN hθTrue hx₀ (tObs j) 3
  change seirNLLSObjective tObs yI yR hT hN hx₀ θ ≤
      seirNLLSObjective tObs yI yR hT hN hx₀ θTrue ↔
    ∀ j : Fin m, seirTraj hT hN hθ hx₀ (tObs j) 3 = yR j ∧
      seirTraj hT hN hθ hx₀ (tObs j) 2 = yI j
  have hzero : seirNLLSObjective tObs yI yR hT hN hx₀ θTrue = 0 :=
    seirNLLSObjective_noiseless_eq_zero tObs hT hN hx₀ hθTrue
  rw [hzero]
  exact ⟨fun hle ↦ (seirNLLSObjective_eq_zero_iff tObs yI yR hT hN hx₀ hθ).mp
      (le_antisymm hle (seirNLLSObjective_nonneg tObs yI yR hT hN hx₀ θ)),
    fun h ↦ ((seirNLLSObjective_eq_zero_iff tObs yI yR hT hN hx₀ hθ).mpr h).le⟩

/-! ## Six-Compartment SEPIHR Epidemiological ODE -/

/-- Rate-parameter octuple `(α, β, δ₁, δ₂, δ₃, γ₁, γ₂, γ₃)` for the six-compartment SEPIHR
epidemiological ODE with protective quarantine `P` and hospitalized quarantine `H`. -/
@[ext]
structure SEPIHRParam where
  /-- Transmission / contact-infection rate `α`. -/
  α : ℝ
  /-- Progression rate `β` from exposed `E` to infected `I`. -/
  β : ℝ
  /-- Quarantine transition rate `δ₁` from exposed `E` to protective quarantine `P`. -/
  δ₁ : ℝ
  /-- Hospitalization rate `δ₂` from protective quarantine `P` to hospitalized `H`. -/
  δ₂ : ℝ
  /-- Hospitalization rate `δ₃` from infected `I` to hospitalized `H`. -/
  δ₃ : ℝ
  /-- Recovery rate `γ₁` from infected `I` to recovered `R`. -/
  γ₁ : ℝ
  /-- Recovery rate `γ₂` from protective quarantine `P` to recovered `R`. -/
  γ₂ : ℝ
  /-- Hospital discharge / recovery rate `γ₃` from hospitalized `H` to recovered `R`. -/
  γ₃ : ℝ

/-- Epidemiological nonnegativity predicate for all eight rate parameters of `SEPIHRParam`. -/
def IsNonnegSEPIHRParam (θ : SEPIHRParam) : Prop :=
  0 ≤ θ.α ∧ 0 ≤ θ.β ∧ 0 ≤ θ.δ₁ ∧ 0 ≤ θ.δ₂ ∧ 0 ≤ θ.δ₃ ∧ 0 ≤ θ.γ₁ ∧ 0 ≤ θ.γ₂ ∧ 0 ≤ θ.γ₃

/-- Defining equality for `IsNonnegSEPIHRParam`. -/
theorem isNonnegSEPIHRParam_def (θ : SEPIHRParam) :
    IsNonnegSEPIHRParam θ = (0 ≤ θ.α ∧ 0 ≤ θ.β ∧ 0 ≤ θ.δ₁ ∧ 0 ≤ θ.δ₂ ∧ 0 ≤ θ.δ₃ ∧
      0 ≤ θ.γ₁ ∧ 0 ≤ θ.γ₂ ∧ 0 ≤ θ.γ₃) := rfl

@[simp, grind =]
theorem isNonnegSEPIHRParam_iff {θ : SEPIHRParam} :
    IsNonnegSEPIHRParam θ ↔ 0 ≤ θ.α ∧ 0 ≤ θ.β ∧ 0 ≤ θ.δ₁ ∧ 0 ≤ θ.δ₂ ∧ 0 ≤ θ.δ₃ ∧
      0 ≤ θ.γ₁ ∧ 0 ≤ θ.γ₂ ∧ 0 ≤ θ.γ₃ := Iff.rfl

/-- Right-hand side vector field of the six-compartment SEPIHR ODE on `EuclideanSpace ℝ (Fin 6)`
with state coordinates `(0 = S, 1 = E, 2 = P, 3 = I, 4 = H, 5 = R)` and total population `N`. -/
noncomputable def sepihrField (N : ℝ) (θ : SEPIHRParam)
    (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![-(θ.α / N) * x 0 * x 3, (θ.α / N) * x 0 * x 3 - (θ.β + θ.δ₁) * x 1,
      θ.δ₁ * x 1 - (θ.δ₂ + θ.γ₂) * x 2, θ.β * x 1 - (θ.γ₁ + θ.δ₃) * x 3,
      θ.δ₂ * x 2 + θ.δ₃ * x 3 - θ.γ₃ * x 4, θ.γ₁ * x 3 + θ.γ₂ * x 2 + θ.γ₃ * x 4]

/-- Defining equality for `sepihrField`. -/
theorem sepihrField_def (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    sepihrField N θ x = WithLp.toLp 2
      ![-(θ.α / N) * x 0 * x 3, (θ.α / N) * x 0 * x 3 - (θ.β + θ.δ₁) * x 1,
        θ.δ₁ * x 1 - (θ.δ₂ + θ.γ₂) * x 2, θ.β * x 1 - (θ.γ₁ + θ.δ₃) * x 3,
        θ.δ₂ * x 2 + θ.δ₃ * x 3 - θ.γ₃ * x 4, θ.γ₁ * x 3 + θ.γ₂ * x 2 + θ.γ₃ * x 4] := rfl

@[simp, grind =]
theorem sepihrField_apply_zero (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    sepihrField N θ x 0 = -(θ.α / N) * x 0 * x 3 := rfl

@[simp, grind =]
theorem sepihrField_apply_one (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    sepihrField N θ x 1 = (θ.α / N) * x 0 * x 3 - (θ.β + θ.δ₁) * x 1 := rfl

@[simp, grind =]
theorem sepihrField_apply_two (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    sepihrField N θ x 2 = θ.δ₁ * x 1 - (θ.δ₂ + θ.γ₂) * x 2 := rfl

@[simp, grind =]
theorem sepihrField_apply_three (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    sepihrField N θ x 3 = θ.β * x 1 - (θ.γ₁ + θ.δ₃) * x 3 := rfl

@[simp, grind =]
theorem sepihrField_apply_four (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    sepihrField N θ x 4 = θ.δ₂ * x 2 + θ.δ₃ * x 3 - θ.γ₃ * x 4 := rfl

@[simp, grind =]
theorem sepihrField_apply_five (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    sepihrField N θ x 5 = θ.γ₁ * x 3 + θ.γ₂ * x 2 + θ.γ₃ * x 4 := rfl

/-- Total-population conservation for the SEPIHR vector field: the six compartment derivatives sum
identically to `0`. -/
theorem sum_sepihrField_eq_zero (N : ℝ) (θ : SEPIHRParam) (x : EuclideanSpace ℝ (Fin 6)) :
    ∑ i : Fin 6, sepihrField N θ x i = 0 := by
  rw [Fin.sum_univ_six]
  simp only [sepihrField_apply_zero, sepihrField_apply_one, sepihrField_apply_two,
    sepihrField_apply_three, sepihrField_apply_four, sepihrField_apply_five]
  ring

/-- Boundary inwardness of `sepihrField` on `ODE.nonnegOrthant (Fin 6)` for positive population `N`
and nonnegative SEPIHR parameters `θ`. -/
theorem sepihrField_inward_nonnegOrthant {N : ℝ} (hN : 0 < N) {θ : SEPIHRParam}
    (hθ : IsNonnegSEPIHRParam θ) {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 6)) (i : Fin 6) (hxi : x i = 0) :
    0 ≤ sepihrField N θ x i := by
  have hx_nn := ODE.mem_nonnegOrthant_iff.mp hx
  obtain ⟨hα, hβ, hδ₁, hδ₂, hδ₃, hγ₁, hγ₂, hγ₃⟩ := hθ
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [sepihrField_apply_zero, hxi, mul_zero, zero_mul, le_rfl]
  · simp only [sepihrField_apply_one, hxi, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hα hN.le) (hx_nn 0)) (hx_nn 3)
  · simp only [sepihrField_apply_two, hxi, mul_zero, sub_zero]; exact mul_nonneg hδ₁ (hx_nn 1)
  · simp only [sepihrField_apply_three, hxi, mul_zero, sub_zero]; exact mul_nonneg hβ (hx_nn 1)
  · simp only [sepihrField_apply_four, hxi, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg hδ₂ (hx_nn 2)) (mul_nonneg hδ₃ (hx_nn 3))
  · simp only [sepihrField_apply_five]
    exact add_nonneg (add_nonneg (mul_nonneg hγ₁ (hx_nn 3)) (mul_nonneg hγ₂ (hx_nn 2)))
      (mul_nonneg hγ₃ (hx_nn 4))

/-- Spatial Lipschitz constant for `sepihrField N θ` on `ODE.boxCube (Fin 6) 0 N`. -/
noncomputable def sepihrLipschitzConst (θ : SEPIHRParam) : ℝ≥0 :=
  ⟨3 * (2 * |θ.α| + |θ.β| + |θ.δ₁| + |θ.δ₂| + |θ.δ₃| + |θ.γ₁| + |θ.γ₂| + |θ.γ₃|), by positivity⟩

/-- Defining equality for `sepihrLipschitzConst`. -/
theorem sepihrLipschitzConst_def (θ : SEPIHRParam) :
    sepihrLipschitzConst θ =
      ⟨3 * (2 * |θ.α| + |θ.β| + |θ.δ₁| + |θ.δ₂| + |θ.δ₃| + |θ.γ₁| + |θ.γ₂| + |θ.γ₃|),
        by positivity⟩ := rfl

@[simp, grind =]
theorem coe_sepihrLipschitzConst (θ : SEPIHRParam) :
    (sepihrLipschitzConst θ : ℝ) =
      3 * (2 * |θ.α| + |θ.β| + |θ.δ₁| + |θ.δ₂| + |θ.δ₃| + |θ.γ₁| + |θ.γ₂| + |θ.γ₃|) := rfl

/-- Uniform Lipschitz regularity of `sepihrField N θ` on `ODE.boxCube (Fin 6) 0 N` for `0 < N`. -/
theorem lipschitzOnWith_sepihrField_boxCube {N : ℝ} (hN : 0 < N) (θ : SEPIHRParam) :
    LipschitzOnWith (sepihrLipschitzConst θ) (sepihrField N θ) (ODE.boxCube (Fin 6) 0 N) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_sepihrLipschitzConst]
  let C : ℝ := 2 * |θ.α| + |θ.β| + |θ.δ₁| + |θ.δ₂| + |θ.δ₃| + |θ.γ₁| + |θ.γ₂| + |θ.γ₃|
  let M : ℝ := C * ‖x - y‖
  have hbil := abs_div_mul_sub_le (α := θ.α) hN hx hy 0 3
  have hd1 := abs_coord_sub_le_norm x y 1
  have hd2 := abs_coord_sub_le_norm x y 2
  have hd3 := abs_coord_sub_le_norm x y 3
  have hd4 := abs_coord_sub_le_norm x y 4
  have hcoord : ∀ i : Fin 6, |(sepihrField N θ x - sepihrField N θ y) i| ≤ M := fun i ↦ by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [PiLp.sub_apply, sepihrField_apply_zero]
      rw [show -(θ.α / N) * x 0 * x 3 - -(θ.α / N) * y 0 * y 3 =
        -((θ.α / N) * x 0 * x 3 - (θ.α / N) * y 0 * y 3) by ring, abs_neg]
      exact hbil.trans (mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _))
    · simp only [PiLp.sub_apply, sepihrField_apply_one]
      rw [show ((θ.α / N) * x 0 * x 3 - (θ.β + θ.δ₁) * x 1) -
          ((θ.α / N) * y 0 * y 3 - (θ.β + θ.δ₁) * y 1) =
        ((θ.α / N) * x 0 * x 3 - (θ.α / N) * y 0 * y 3) +
          ((-θ.β) * (x 1 - y 1) + (-θ.δ₁) * (x 1 - y 1) + 0 * (x 1 - y 1)) by ring]
      refine (abs_add_le _ _).trans ((add_le_add hbil (abs_lin3_le hd1 hd1 hd1)).trans ?_)
      simp only [abs_neg, abs_zero, add_zero, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _)
    · simp only [PiLp.sub_apply, sepihrField_apply_two]
      rw [show (θ.δ₁ * x 1 - (θ.δ₂ + θ.γ₂) * x 2) - (θ.δ₁ * y 1 - (θ.δ₂ + θ.γ₂) * y 2) =
        θ.δ₁ * (x 1 - y 1) + (-θ.δ₂) * (x 2 - y 2) + (-θ.γ₂) * (x 2 - y 2) by ring]
      refine (abs_lin3_le hd1 hd2 hd2).trans ?_; simp only [abs_neg]
      exact mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _)
    · simp only [PiLp.sub_apply, sepihrField_apply_three]
      rw [show (θ.β * x 1 - (θ.γ₁ + θ.δ₃) * x 3) - (θ.β * y 1 - (θ.γ₁ + θ.δ₃) * y 3) =
        θ.β * (x 1 - y 1) + (-θ.γ₁) * (x 3 - y 3) + (-θ.δ₃) * (x 3 - y 3) by ring]
      refine (abs_lin3_le hd1 hd3 hd3).trans ?_; simp only [abs_neg]
      exact mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _)
    · simp only [PiLp.sub_apply, sepihrField_apply_four]
      rw [show (θ.δ₂ * x 2 + θ.δ₃ * x 3 - θ.γ₃ * x 4) -
          (θ.δ₂ * y 2 + θ.δ₃ * y 3 - θ.γ₃ * y 4) =
        θ.δ₂ * (x 2 - y 2) + θ.δ₃ * (x 3 - y 3) + (-θ.γ₃) * (x 4 - y 4) by ring]
      refine (abs_lin3_le hd2 hd3 hd4).trans ?_; simp only [abs_neg]
      exact mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _)
    · simp only [PiLp.sub_apply, sepihrField_apply_five]
      rw [show (θ.γ₁ * x 3 + θ.γ₂ * x 2 + θ.γ₃ * x 4) -
          (θ.γ₁ * y 3 + θ.γ₂ * y 2 + θ.γ₃ * y 4) =
        θ.γ₁ * (x 3 - y 3) + θ.γ₂ * (x 2 - y 2) + θ.γ₃ * (x 4 - y 4) by ring]
      exact (abs_lin3_le hd3 hd2 hd4).trans (mul_le_mul_of_nonneg_right
        (sub_nonneg.mp (by dsimp only [C]; ring_nf; positivity)) (norm_nonneg _))
  calc ‖sepihrField N θ x - sepihrField N θ y‖
    _ ≤ 3 * M := norm_piLp_le_of_abs_le (by norm_num) (by positivity) (by norm_num) hcoord
    _ = 3 * C * ‖x - y‖ := by dsimp only [M]; ring

/-- Global existence, uniqueness, simplex invariance, and population conservation
`S(t) + E(t) + P(t) + I(t) + H(t) + R(t) = N` on `[a, b]` for the SEPIHR compartmental ODE starting
in `ODE.massSimplex (Fin 6) N`. -/
theorem existsUnique_sepihr_sol_on_Icc {a b N : ℝ} (hab : a ≤ b) (hN : 0 < N)
    {θ : SEPIHRParam} (hθ : IsNonnegSEPIHRParam θ)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 6) N) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      ContinuousOn x (Icc a b) ∧ x a = x₀ ∧
      (∀ t ∈ Icc a b, x t ∈ ODE.massSimplex (Fin 6) N) ∧
      (∀ t ∈ Icc a b, x t 0 + x t 1 + x t 2 + x t 3 + x t 4 + x t 5 = N) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (sepihrField N θ (x t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (sepihrField N θ (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 6), ContinuousOn y (Icc a b) → y a = x₀ →
        (∀ t ∈ Ioo a b, y t ∈ ODE.boxCube (Fin 6) 0 N) →
        (∀ t ∈ Ioo a b, HasDerivAt y (sepihrField N θ (y t)) t) → EqOn y x (Icc a b) := by
  obtain ⟨x, hx_cont, hx_a, hx_simp, hx_dIcc, hx_dIoo, hx_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ sepihrField N θ) hab hN.le hx₀
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ lipschitzOnWith_sepihrField_boxCube hN θ)
      (fun _ _ z _ ↦ sum_sepihrField_eq_zero N θ z)
      (fun _ _ z hz i hzi ↦ sepihrField_inward_nonnegOrthant hN hθ
        (ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (ODE.mem_boxCube_iff.mp hz j).1) i hzi)
  refine ⟨x, hx_cont, hx_a, hx_simp, fun t ht ↦ ?_, hx_dIcc, hx_dIoo, hx_uniq⟩
  have hsum := (ODE.mem_massSimplex_iff.mp (hx_simp t ht)).2
  rwa [Fin.sum_univ_six] at hsum

section SEPIHRTrajCore

variable {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N) {θ : SEPIHRParam} (hθ : IsNonnegSEPIHRParam θ)
  {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 6) N)

/-- Canonical SEPIHR trajectory on `[0, T]` extracted from `existsUnique_sepihr_sol_on_Icc`. -/
noncomputable def sepihrTraj : ℝ → EuclideanSpace ℝ (Fin 6) :=
  (existsUnique_sepihr_sol_on_Icc hT hN hθ hx₀).choose

/-- Defining equality for `sepihrTraj`. -/
theorem sepihrTraj_def :
    sepihrTraj hT hN hθ hx₀ = (existsUnique_sepihr_sol_on_Icc hT hN hθ hx₀).choose := rfl

/-- Full existence, invariance, regularity, and uniqueness specification for `sepihrTraj`. -/
theorem sepihrTraj_spec :
    ContinuousOn (sepihrTraj hT hN hθ hx₀) (Icc 0 T) ∧
      sepihrTraj hT hN hθ hx₀ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, sepihrTraj hT hN hθ hx₀ t ∈ ODE.massSimplex (Fin 6) N) ∧
      (∀ t ∈ Icc 0 T, sepihrTraj hT hN hθ hx₀ t 0 + sepihrTraj hT hN hθ hx₀ t 1 +
        sepihrTraj hT hN hθ hx₀ t 2 + sepihrTraj hT hN hθ hx₀ t 3 +
        sepihrTraj hT hN hθ hx₀ t 4 + sepihrTraj hT hN hθ hx₀ t 5 = N) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (sepihrTraj hT hN hθ hx₀)
        (sepihrField N θ (sepihrTraj hT hN hθ hx₀ t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (sepihrTraj hT hN hθ hx₀)
        (sepihrField N θ (sepihrTraj hT hN hθ hx₀ t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 6), ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Ioo 0 T, y t ∈ ODE.boxCube (Fin 6) 0 N) →
        (∀ t ∈ Ioo 0 T, HasDerivAt y (sepihrField N θ (y t)) t) →
        EqOn y (sepihrTraj hT hN hθ hx₀) (Icc 0 T) :=
  (existsUnique_sepihr_sol_on_Icc hT hN hθ hx₀).choose_spec

/-- `sepihrTraj` is continuous on `[0, T]`. -/
theorem continuousOn_sepihrTraj : ContinuousOn (sepihrTraj hT hN hθ hx₀) (Icc 0 T) :=
  (sepihrTraj_spec hT hN hθ hx₀).1

@[simp, grind =]
theorem sepihrTraj_zero : sepihrTraj hT hN hθ hx₀ 0 = x₀ := (sepihrTraj_spec hT hN hθ hx₀).2.1

/-- `sepihrTraj` remains in `ODE.massSimplex (Fin 6) N` at every `t ∈ [0, T]`. -/
theorem sepihrTraj_mem_massSimplex {t : ℝ} (ht : t ∈ Icc 0 T) :
    sepihrTraj hT hN hθ hx₀ t ∈ ODE.massSimplex (Fin 6) N :=
  (sepihrTraj_spec hT hN hθ hx₀).2.2.1 t ht

/-- Every compartment of `sepihrTraj` is nonnegative on `[0, T]`. -/
theorem sepihrTraj_nonneg {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 6) :
    0 ≤ sepihrTraj hT hN hθ hx₀ t i :=
  (ODE.mem_massSimplex_iff.mp (sepihrTraj_mem_massSimplex hT hN hθ hx₀ ht)).1 i

/-- Total-population conservation `S(t) + E(t) + P(t) + I(t) + H(t) + R(t) = N` along
`sepihrTraj` on `[0, T]`. -/
theorem sum_sepihrTraj_eq {t : ℝ} (ht : t ∈ Icc 0 T) :
    sepihrTraj hT hN hθ hx₀ t 0 + sepihrTraj hT hN hθ hx₀ t 1 +
      sepihrTraj hT hN hθ hx₀ t 2 + sepihrTraj hT hN hθ hx₀ t 3 +
      sepihrTraj hT hN hθ hx₀ t 4 + sepihrTraj hT hN hθ hx₀ t 5 = N :=
  (sepihrTraj_spec hT hN hθ hx₀).2.2.2.1 t ht

/-- `sepihrTraj` satisfies `HasDerivWithinAt` on `[0, T]`. -/
theorem hasDerivWithinAt_sepihrTraj {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (sepihrTraj hT hN hθ hx₀)
      (sepihrField N θ (sepihrTraj hT hN hθ hx₀ t)) (Icc 0 T) t :=
  (sepihrTraj_spec hT hN hθ hx₀).2.2.2.2.1 t ht

/-- `sepihrTraj` satisfies `HasDerivAt` on the open interval `(0, T)`. -/
theorem hasDerivAt_sepihrTraj {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (sepihrTraj hT hN hθ hx₀) (sepihrField N θ (sepihrTraj hT hN hθ hx₀ t)) t :=
  (sepihrTraj_spec hT hN hθ hx₀).2.2.2.2.2.1 t ht

/-- Any continuous solution of the SEPIHR ODE on `[0, T]` starting at `x₀` and staying in
`ODE.boxCube (Fin 6) 0 N` on `(0, T)` agrees with `sepihrTraj` on `[0, T]`. -/
theorem eqOn_sepihrTraj_of_sol {y : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = x₀)
    (hy_box : ∀ t ∈ Ioo 0 T, y t ∈ ODE.boxCube (Fin 6) 0 N)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (sepihrField N θ (y t)) t) :
    EqOn y (sepihrTraj hT hN hθ hx₀) (Icc 0 T) :=
  (sepihrTraj_spec hT hN hθ hx₀).2.2.2.2.2.2 y hy_cont hy0 hy_box hy_deriv

end SEPIHRTrajCore

/-- `L¹` parameter difference functional for `SEPIHRParam`. -/
noncomputable def sepihrParamL1Dist (θ₁ θ₂ : SEPIHRParam) : ℝ :=
  |θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.δ₁ - θ₂.δ₁| + |θ₁.δ₂ - θ₂.δ₂| +
    |θ₁.δ₃ - θ₂.δ₃| + |θ₁.γ₁ - θ₂.γ₁| + |θ₁.γ₂ - θ₂.γ₂| + |θ₁.γ₃ - θ₂.γ₃|

/-- Defining equality for `sepihrParamL1Dist`. -/
theorem sepihrParamL1Dist_def (θ₁ θ₂ : SEPIHRParam) :
    sepihrParamL1Dist θ₁ θ₂ =
      |θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.δ₁ - θ₂.δ₁| + |θ₁.δ₂ - θ₂.δ₂| +
        |θ₁.δ₃ - θ₂.δ₃| + |θ₁.γ₁ - θ₂.γ₁| + |θ₁.γ₂ - θ₂.γ₂| + |θ₁.γ₃ - θ₂.γ₃| := rfl

/-- Pointwise parameter-perturbation bound for `sepihrField` on `ODE.boxCube (Fin 6) 0 N`. -/
theorem norm_sepihrField_sub_param_le {N : ℝ} (hN : 0 < N) (θ₁ θ₂ : SEPIHRParam)
    {z : EuclideanSpace ℝ (Fin 6)} (hz : z ∈ ODE.boxCube (Fin 6) 0 N) :
    ‖sepihrField N θ₁ z - sepihrField N θ₂ z‖ ≤ 3 * N * sepihrParamL1Dist θ₁ θ₂ := by
  let D : ℝ := sepihrParamL1Dist θ₁ θ₂
  let B : ℝ := N * D
  have hD_def : D = |θ₁.α - θ₂.α| + |θ₁.β - θ₂.β| + |θ₁.δ₁ - θ₂.δ₁| + |θ₁.δ₂ - θ₂.δ₂| +
      |θ₁.δ₃ - θ₂.δ₃| + |θ₁.γ₁ - θ₂.γ₁| + |θ₁.γ₂ - θ₂.γ₂| + |θ₁.γ₃ - θ₂.γ₃| := rfl
  have hB : 0 ≤ B := mul_nonneg hN.le (by rw [hD_def]; positivity)
  have hbil := abs_div_mul_param_sub_le (α₁ := θ₁.α) (α₂ := θ₂.α) hN hz 0 3
  have hz1 := abs_coord_le_of_mem_boxCube hz 1
  have hz2 := abs_coord_le_of_mem_boxCube hz 2
  have hz3 := abs_coord_le_of_mem_boxCube hz 3
  have hz4 := abs_coord_le_of_mem_boxCube hz 4
  have hcoord : ∀ i : Fin 6, |(sepihrField N θ₁ z - sepihrField N θ₂ z) i| ≤ B := fun i ↦ by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [PiLp.sub_apply, sepihrField_apply_zero]
      rw [show -(θ₁.α / N) * z 0 * z 3 - -(θ₂.α / N) * z 0 * z 3 =
        -((θ₁.α / N) * z 0 * z 3 - (θ₂.α / N) * z 0 * z 3) by ring, abs_neg]
      exact hbil.trans (mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by rw [hD_def]; ring_nf; positivity)) hN.le)
    · simp only [PiLp.sub_apply, sepihrField_apply_one]
      rw [show ((θ₁.α / N) * z 0 * z 3 - (θ₁.β + θ₁.δ₁) * z 1) -
          ((θ₂.α / N) * z 0 * z 3 - (θ₂.β + θ₂.δ₁) * z 1) =
        ((θ₁.α / N) * z 0 * z 3 - (θ₂.α / N) * z 0 * z 3) +
          ((-(θ₁.β - θ₂.β)) * z 1 + (-(θ₁.δ₁ - θ₂.δ₁)) * z 1 + 0 * z 1) by ring]
      refine (abs_add_le _ _).trans ((add_le_add hbil (abs_lin3_le hz1 hz1 hz1)).trans ?_)
      simp only [abs_neg, abs_zero, add_zero, mul_comm _ N, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by rw [hD_def]; ring_nf; positivity)) hN.le
    · simp only [PiLp.sub_apply, sepihrField_apply_two]
      rw [show (θ₁.δ₁ * z 1 - (θ₁.δ₂ + θ₁.γ₂) * z 2) - (θ₂.δ₁ * z 1 - (θ₂.δ₂ + θ₂.γ₂) * z 2) =
        (θ₁.δ₁ - θ₂.δ₁) * z 1 + (-(θ₁.δ₂ - θ₂.δ₂)) * z 2 + (-(θ₁.γ₂ - θ₂.γ₂)) * z 2 by ring]
      refine (abs_lin3_le hz1 hz2 hz2).trans ?_; simp only [abs_neg, mul_comm _ N]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by rw [hD_def]; ring_nf; positivity)) hN.le
    · simp only [PiLp.sub_apply, sepihrField_apply_three]
      rw [show (θ₁.β * z 1 - (θ₁.γ₁ + θ₁.δ₃) * z 3) - (θ₂.β * z 1 - (θ₂.γ₁ + θ₂.δ₃) * z 3) =
        (θ₁.β - θ₂.β) * z 1 + (-(θ₁.γ₁ - θ₂.γ₁)) * z 3 + (-(θ₁.δ₃ - θ₂.δ₃)) * z 3 by ring]
      refine (abs_lin3_le hz1 hz3 hz3).trans ?_; simp only [abs_neg, mul_comm _ N]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by rw [hD_def]; ring_nf; positivity)) hN.le
    · simp only [PiLp.sub_apply, sepihrField_apply_four]
      rw [show (θ₁.δ₂ * z 2 + θ₁.δ₃ * z 3 - θ₁.γ₃ * z 4) -
          (θ₂.δ₂ * z 2 + θ₂.δ₃ * z 3 - θ₂.γ₃ * z 4) =
        (θ₁.δ₂ - θ₂.δ₂) * z 2 + (θ₁.δ₃ - θ₂.δ₃) * z 3 + (-(θ₁.γ₃ - θ₂.γ₃)) * z 4 by ring]
      refine (abs_lin3_le hz2 hz3 hz4).trans ?_; simp only [abs_neg, mul_comm _ N]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by rw [hD_def]; ring_nf; positivity)) hN.le
    · simp only [PiLp.sub_apply, sepihrField_apply_five]
      rw [show (θ₁.γ₁ * z 3 + θ₁.γ₂ * z 2 + θ₁.γ₃ * z 4) -
          (θ₂.γ₁ * z 3 + θ₂.γ₂ * z 2 + θ₂.γ₃ * z 4) =
        (θ₁.γ₁ - θ₂.γ₁) * z 3 + (θ₁.γ₂ - θ₂.γ₂) * z 2 + (θ₁.γ₃ - θ₂.γ₃) * z 4 by ring]
      refine (abs_lin3_le hz3 hz2 hz4).trans ?_; rw [mul_comm _ N]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (by rw [hD_def]; ring_nf; positivity)) hN.le
  calc ‖sepihrField N θ₁ z - sepihrField N θ₂ z‖
    _ ≤ 3 * B := norm_piLp_le_of_abs_le (by norm_num) hB (by norm_num) hcoord
    _ = 3 * N * sepihrParamL1Dist θ₁ θ₂ := by dsimp only [B, D]; ring

/-- Grönwall parameter-perturbation stability bound for `sepihrTraj` on `[0, T]`. -/
theorem norm_sepihrTraj_sub_le {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    {θ₁ θ₂ : SEPIHRParam} (hθ₁ : IsNonnegSEPIHRParam θ₁) (hθ₂ : IsNonnegSEPIHRParam θ₂)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 6) N)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖sepihrTraj hT hN hθ₁ hx₀ t - sepihrTraj hT hN hθ₂ hx₀ t‖ ≤
      gronwallBound 0 (sepihrLipschitzConst θ₁) (3 * N * sepihrParamL1Dist θ₁ θ₂) t := by
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ sepihrField N θ₁) (v₂ := fun _ ↦ sepihrField N θ₂)
    (s := fun _ ↦ ODE.boxCube (Fin 6) 0 N) (L := sepihrLipschitzConst θ₁)
    (δ := 3 * N * sepihrParamL1Dist θ₁ θ₂)
    (continuousOn_sepihrTraj hT hN hθ₁ hx₀) (fun _ hs ↦ hasDerivAt_sepihrTraj hT hN hθ₁ hx₀ hs)
    (fun _ hs ↦ ODE.massSimplex_subset_boxCube (Fin 6) N
      (sepihrTraj_mem_massSimplex hT hN hθ₁ hx₀ (Ioo_subset_Icc_self hs)))
    (continuousOn_sepihrTraj hT hN hθ₂ hx₀) (fun _ hs ↦ hasDerivAt_sepihrTraj hT hN hθ₂ hx₀ hs)
    (fun _ hs ↦ ODE.massSimplex_subset_boxCube (Fin 6) N
      (sepihrTraj_mem_massSimplex hT hN hθ₂ hx₀ (Ioo_subset_Icc_self hs)))
    (fun _ _ _ hu _ hw ↦ (lipschitzOnWith_sepihrField_boxCube hN θ₁).norm_sub_le hu hw)
    (fun _ hs ↦ norm_sepihrField_sub_param_le hN θ₁ θ₂ (ODE.massSimplex_subset_boxCube (Fin 6) N
      (sepihrTraj_mem_massSimplex hT hN hθ₂ hx₀ (Ioo_subset_Icc_self hs)))) t ht
  simpa only [sepihrTraj_zero, sub_self, norm_zero, sub_zero] using hgr

/-! ## Concrete Benchmark Witnesses at Ground-Truth Parameters -/

/-- Ground-truth SEIR rate parameter vector `(α = 9/10, β = 8/100, γ = 1/10)`. -/
noncomputable def trueSEIRParam : SEIRParam := ⟨9 / 10, 8 / 100, 1 / 10⟩

/-- Defining equality for `trueSEIRParam`. -/
theorem trueSEIRParam_def : trueSEIRParam = ⟨9 / 10, 8 / 100, 1 / 10⟩ := rfl

/-- `trueSEIRParam` belongs to the compact sampling hyperrectangle `seirSamplingBox`. -/
theorem trueSEIRParam_mem_seirSamplingBox : trueSEIRParam ∈ seirSamplingBox := by
  rw [mem_seirSamplingBox_iff, trueSEIRParam_def]; norm_num

/-- `trueSEIRParam` satisfies `IsNonnegSEIRParam`. -/
theorem isNonnegSEIRParam_trueSEIRParam : IsNonnegSEIRParam trueSEIRParam :=
  isNonnegSEIRParam_of_mem_seirSamplingBox trueSEIRParam_mem_seirSamplingBox

/-- Non-degenerate initial SEIR state `(S = 990, E = 0, I = 10, R = 0)` on population `N = 1000`. -/
def benchmarkSEIRInit : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![990, 0, 10, 0]

/-- Defining equality for `benchmarkSEIRInit`. -/
theorem benchmarkSEIRInit_def : benchmarkSEIRInit = WithLp.toLp 2 ![990, 0, 10, 0] := rfl

/-- `benchmarkSEIRInit` belongs to `ODE.massSimplex (Fin 4) 1000` with strictly positive initial
susceptible and infected counts. -/
theorem benchmarkSEIRInit_mem_massSimplex :
    benchmarkSEIRInit ∈ ODE.massSimplex (Fin 4) 1000 ∧
      0 < benchmarkSEIRInit 0 ∧ 0 < benchmarkSEIRInit 2 := by
  refine ⟨ODE.mem_massSimplex_iff.mpr ⟨fun i ↦ by
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [benchmarkSEIRInit_def],
    by rw [Fin.sum_univ_four]; simp [benchmarkSEIRInit_def]; norm_num⟩,
    by simp [benchmarkSEIRInit_def], by simp [benchmarkSEIRInit_def]⟩

private lemma exists_ne_of_deriv_zero_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {x : ℝ → E} {x₀ v₀ : E}
    (hd : HasDerivWithinAt x v₀ (Icc 0 T) 0) (hv : v₀ ≠ 0) :
    ∃ t ∈ Icc 0 T, x t ≠ x₀ := by
  by_contra! hconst
  have hd0 : HasDerivWithinAt x 0 (Icc 0 T) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) x₀).congr hconst (hconst 0 ⟨le_rfl, hT.le⟩)
  exact hv ((uniqueDiffOn_Icc hT 0 (left_mem_Icc.mpr hT.le)).eq_deriv (Icc 0 T) hd hd0)

/-- Non-vacuity witness for SEIR dynamics and NLLS calibration: at `trueSEIRParam` and
`benchmarkSEIRInit` (`N = 1000`), the canonical trajectory on `[0, 15]` is strictly non-stationary
(with initial susceptible depletion rate `-891 / 100 < 0`), conserves `S + E + I + R = 1000` on
`[0, 15]`, and admits a global NLLS minimizer on `seirSamplingBox` across `15` daily timestamps. -/
theorem benchmark_seirTraj_nonstationary :
    seirField 1000 trueSEIRParam benchmarkSEIRInit 0 = -891 / 100 ∧
      ∃ (hT : (0 : ℝ) ≤ 15) (hN : (0 : ℝ) < 1000),
        let x := seirTraj hT hN isNonnegSEIRParam_trueSEIRParam benchmarkSEIRInit_mem_massSimplex.1
        (∀ t ∈ Icc (0 : ℝ) 15, x t 0 + x t 1 + x t 2 + x t 3 = 1000) ∧
          (∃ t ∈ Icc (0 : ℝ) 15, x t ≠ benchmarkSEIRInit) ∧
          ∃ θStar ∈ seirSamplingBox, ∀ θ ∈ seirSamplingBox,
            seirNLLSObjective (fun j : Fin 15 ↦ (j : ℝ) + 1)
                (fun j ↦ x ((j : ℝ) + 1) 2) (fun j ↦ x ((j : ℝ) + 1) 3)
                hT hN benchmarkSEIRInit_mem_massSimplex.1 θStar ≤
              seirNLLSObjective (fun j : Fin 15 ↦ (j : ℝ) + 1)
                (fun j ↦ x ((j : ℝ) + 1) 2) (fun j ↦ x ((j : ℝ) + 1) 3)
                hT hN benchmarkSEIRInit_mem_massSimplex.1 θ := by
  have hfield0 : seirField 1000 trueSEIRParam benchmarkSEIRInit 0 = -891 / 100 := by
    simp only [seirField_apply_zero, trueSEIRParam_def, benchmarkSEIRInit_def]; norm_num
  have hT : (0 : ℝ) ≤ 15 := by norm_num
  have hN : (0 : ℝ) < 1000 := by norm_num
  refine ⟨hfield0, hT, hN, fun t ht ↦ sum_seirTraj_eq hT hN isNonnegSEIRParam_trueSEIRParam
    benchmarkSEIRInit_mem_massSimplex.1 ht, ?_, ?_⟩
  · have hx0 := seirTraj_zero hT hN isNonnegSEIRParam_trueSEIRParam
      benchmarkSEIRInit_mem_massSimplex.1
    have hd := hasDerivWithinAt_seirTraj hT hN isNonnegSEIRParam_trueSEIRParam
      benchmarkSEIRInit_mem_massSimplex.1 ⟨le_rfl, hT⟩
    refine exists_ne_of_deriv_zero_ne (by norm_num) hd fun h ↦ ?_
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) h
    simp only [hx0, hfield0, PiLp.zero_apply] at h0; norm_num at h0
  · exact exists_min_seirNLLSObjective_on_seirSamplingBox
      (fun j : Fin 15 ↦ (j : ℝ) + 1) _ _ hT hN benchmarkSEIRInit_mem_massSimplex.1
      fun j ↦ ⟨by positivity, by exact_mod_cast Nat.succ_le_of_lt j.isLt⟩

/-- Ground-truth SEPIHR rate parameter vector
`(α = 11/10, β = 8/100, δ₁ = 1/100, δ₂ = 2/1000, δ₃ = 2/1000, γ₁ = 1/10, γ₂ = 1/10, γ₃ = 6/100)`. -/
noncomputable def trueSEPIHRParam : SEPIHRParam :=
  ⟨11 / 10, 8 / 100, 1 / 100, 2 / 1000, 2 / 1000, 1 / 10, 1 / 10, 6 / 100⟩

/-- Defining equality for `trueSEPIHRParam`. -/
theorem trueSEPIHRParam_def :
    trueSEPIHRParam =
      ⟨11 / 10, 8 / 100, 1 / 100, 2 / 1000, 2 / 1000, 1 / 10, 1 / 10, 6 / 100⟩ := rfl

/-- `trueSEPIHRParam` satisfies `IsNonnegSEPIHRParam`. -/
theorem isNonnegSEPIHRParam_trueSEPIHRParam : IsNonnegSEPIHRParam trueSEPIHRParam := by
  rw [isNonnegSEPIHRParam_iff, trueSEPIHRParam_def]; norm_num

/-- Non-degenerate initial SEPIHR state `(S = 990, E = 0, P = 0, I = 10, H = 0, R = 0)` on
population `N = 1000`. -/
def benchmarkSEPIHRInit : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![990, 0, 0, 10, 0, 0]

/-- Defining equality for `benchmarkSEPIHRInit`. -/
theorem benchmarkSEPIHRInit_def : benchmarkSEPIHRInit = WithLp.toLp 2 ![990, 0, 0, 10, 0, 0] := rfl

/-- `benchmarkSEPIHRInit` belongs to `ODE.massSimplex (Fin 6) 1000` with strictly positive initial
susceptible and infected counts. -/
theorem benchmarkSEPIHRInit_mem_massSimplex :
    benchmarkSEPIHRInit ∈ ODE.massSimplex (Fin 6) 1000 ∧
      0 < benchmarkSEPIHRInit 0 ∧ 0 < benchmarkSEPIHRInit 3 := by
  refine ⟨ODE.mem_massSimplex_iff.mpr ⟨fun i ↦ by
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [benchmarkSEPIHRInit_def],
    by rw [Fin.sum_univ_six]; simp [benchmarkSEPIHRInit_def]; norm_num⟩,
    by simp [benchmarkSEPIHRInit_def], by simp [benchmarkSEPIHRInit_def]⟩

/-- Non-vacuity witness for SEPIHR dynamics: at `trueSEPIHRParam` and `benchmarkSEPIHRInit`
(`N = 1000`), the canonical trajectory on `[0, 150]` is strictly non-stationary (with initial
susceptible depletion rate `-1089 / 100 < 0`), remains nonnegative, and conserves
`S + E + P + I + H + R = 1000` on `[0, 150]`. -/
theorem benchmark_sepihrTraj_nonstationary :
    sepihrField 1000 trueSEPIHRParam benchmarkSEPIHRInit 0 = -1089 / 100 ∧
      ∃ (hT : (0 : ℝ) ≤ 150) (hN : (0 : ℝ) < 1000),
        let x := sepihrTraj hT hN isNonnegSEPIHRParam_trueSEPIHRParam
          benchmarkSEPIHRInit_mem_massSimplex.1
        (∀ t ∈ Icc (0 : ℝ) 150, ∀ i : Fin 6, 0 ≤ x t i) ∧
          (∀ t ∈ Icc (0 : ℝ) 150, x t 0 + x t 1 + x t 2 + x t 3 + x t 4 + x t 5 = 1000) ∧
          (∃ t ∈ Icc (0 : ℝ) 150, x t ≠ benchmarkSEPIHRInit) := by
  have hfield0 : sepihrField 1000 trueSEPIHRParam benchmarkSEPIHRInit 0 = -1089 / 100 := by
    simp only [sepihrField_apply_zero, trueSEPIHRParam_def, benchmarkSEPIHRInit_def]; norm_num
  have hT : (0 : ℝ) ≤ 150 := by norm_num
  have hN : (0 : ℝ) < 1000 := by norm_num
  refine ⟨hfield0, hT, hN,
    fun t ht i ↦ sepihrTraj_nonneg hT hN isNonnegSEPIHRParam_trueSEPIHRParam
      benchmarkSEPIHRInit_mem_massSimplex.1 ht i,
    fun t ht ↦ sum_sepihrTraj_eq hT hN isNonnegSEPIHRParam_trueSEPIHRParam
      benchmarkSEPIHRInit_mem_massSimplex.1 ht, ?_⟩
  have hx0 := sepihrTraj_zero hT hN isNonnegSEPIHRParam_trueSEPIHRParam
    benchmarkSEPIHRInit_mem_massSimplex.1
  have hd := hasDerivWithinAt_sepihrTraj hT hN isNonnegSEPIHRParam_trueSEPIHRParam
    benchmarkSEPIHRInit_mem_massSimplex.1 ⟨le_rfl, hT⟩
  refine exists_ne_of_deriv_zero_ne (by norm_num) hd fun h ↦ ?_
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 0) h
  simp only [hx0, hfield0, PiLp.zero_apply] at h0; norm_num at h0

end Papers.arxiv_2307_00032
