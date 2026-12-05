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

public import Papers.arxiv_2305_13706.RemoteEstimation
public import Papers.arxiv_2305_13706.MDP
public import Papers.arxiv_2305_13706.CriticNetwork

/-!
# Intended-Domain Benchmark and Sharpness Witnesses

Formalizes concrete intended-domain instantiations, a Section V-A output-sign counterexample, and
a divergent-cost sharpness witness for Chen, Liu, Quevedo, Li, and Vucetic (`arXiv:2305.13706v1`)
under standard Lean axioms:
- **Section VI Concrete Benchmark Environment (`N = 6, M = 3, hHat = 5`)**:
  - Packet drop probabilities `benchmarkDropProb = ![0.2, 0.15, 0.1, 0.05, 0.01]` ordered from
    worst to best channel quality, indexed via `Fin.rev` to obtain a monotone `dropProb_mono`
    `ChannelEnvironment 6 3 5` (`benchmarkEnv`) with uniform channel state distribution.
  - Stationary 2D LTI sensor `benchmarkSensor` with constant MSE `2` (`benchmarkSensorCost`), plus
    the unstable 2D LTI remote estimation sensor `unstableSensor` (`l = 2, c = 1`, Example 1
    `\label{eg:1}` and Section VI `\label{sec: simulation}`) with unstable eigenvalue `6 / 5 ∈ (1,
    1.3)`, measurement entries `1 / 2 ∈ (0, 1)`, verified DARE fixed point `Pbar`, strictly
    increasing MSE (`estMse 1 = 5 < 3835 / 512 = estMse 2`), and geometric Loewner envelope
    yielding `SubgeometricCost unstableSensorCost (1 / 2)`.
  - Concrete weight-constrained `MonotoneArchitectureCritic 6 3 4 4` instances `benchmarkCritic`
    and `nontrivialCritic` (strictly nonzero state and action weights, strictly negative sigmoid
    outputs, and strict state antitonicity), establishing joint non-vacuity
    `exists_intendedDomain_system` and nontrivial intended-domain instantiation
    `exists_nontrivial_intendedDomain_system` with `policyV env c γ (optPolicy env c γ) = optV env
    c γ`.
- **Section V-A MA-DDPG Output-Sign Counterexample**:
  - `exists_projected_maCritic_pos` exhibits a `MonotoneArchitectureCritic 6 3 4 4`, state, and
    action whose state-branch projection `c.projectWeights` satisfies the weight constraint,
    non-positive state output weights, and non-positive output bias yet produces a strictly
    positive sigmoid critic output, showing why state-branch sign projection alone does not
    guarantee negative Q-values without an action-branch and bias sign condition.
- **Divergent-Cost Sharpness Witness (`g_n(τ) = 2^τ`, `γ = 1 / 2`)**:
  - Exponential semantic cost family `exponentialCost` (`g_n(τ) = 2^τ`) violating
    `SubgeometricCost` at `γ = 1 / 2`, together with the single-device zero-channel environment
    `singleUnscheduledEnv` (`N = 1, M = 0, hHat = 1`) where `policyCostENN` grows at least
    linearly in the horizon `T` under every policy and `infOptCostENN` equals `⊤`
    (`exists_divergent_discounted_cost`), demonstrating sharply why sub-geometric cost growth is
    necessary for finite real-valued Bellman equations (Problem 1 `\label{pro1}`, Eqs. 11–13).

## Main declarations

- `Papers.«arxiv-2305.13706».benchmarkDropProb`, `Papers.«arxiv-2305.13706».benchmarkEnv`.
- `Papers.«arxiv-2305.13706».benchmarkSensor`, `Papers.«arxiv-2305.13706».benchmarkSensorCost`,
  `Papers.«arxiv-2305.13706».unstableSensor`, `Papers.«arxiv-2305.13706».unstableSensor_eigenvalue`,
  `Papers.«arxiv-2305.13706».unstableSensor_C_mem_Ioo`,
  `Papers.«arxiv-2305.13706».unstableSensor_isDAREValid`,
  `Papers.«arxiv-2305.13706».unstableSensor_estMse_one`,
  `Papers.«arxiv-2305.13706».unstableSensor_estMse_two`,
  `Papers.«arxiv-2305.13706».unstableSensor_estMse_lt`,
  `Papers.«arxiv-2305.13706».unstableSensorCost`,
  `Papers.«arxiv-2305.13706».unstableSensorCost_subgeometric`.
- `Papers.«arxiv-2305.13706».benchmarkCritic`, `Papers.«arxiv-2305.13706».nontrivialCritic`,
  `Papers.«arxiv-2305.13706».nontrivialCritic_satisfiesWeightConstraint`,
  `Papers.«arxiv-2305.13706».nontrivialCritic_eval_sigmoid_neg`,
  `Papers.«arxiv-2305.13706».nontrivialCritic_strictAnti_state`,
  `Papers.«arxiv-2305.13706».exists_intendedDomain_system`,
  `Papers.«arxiv-2305.13706».exists_nontrivial_intendedDomain_system`,
  `Papers.«arxiv-2305.13706».exists_projected_maCritic_pos`.
- `Papers.«arxiv-2305.13706».exponentialCost`, `Papers.«arxiv-2305.13706».singleUnscheduledEnv`,
  `Papers.«arxiv-2305.13706».policyCostENN_singleUnscheduled_exponential_ge`,
  `Papers.«arxiv-2305.13706».infOptCostENN_singleUnscheduled_exponential_eq_top`,
  `Papers.«arxiv-2305.13706».exists_divergent_discounted_cost`.
-/

public section

namespace Papers.arxiv_2305_13706

open Finset Filter
open scoped BigOperators ENNReal NNReal MatrixOrder

/-- Uniform probability mass function over all quantized channel matrices `ChannelState N M hHat`.
-/
@[expose] noncomputable def uniformChannelPMF (N M hHat : ℕ) [NeZero hHat] :
    PMF (ChannelState N M hHat) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (ChannelState N M hHat) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

lemma uniformChannelPMF_def (N M hHat : ℕ) [NeZero hHat] :
    ⇑(uniformChannelPMF N M hHat) =
      fun _ ↦ (Fintype.card (ChannelState N M hHat) : ℝ≥0∞)⁻¹ := rfl

@[simp, grind =]
lemma uniformChannelPMF_apply (N M hHat : ℕ) [NeZero hHat] (H : ChannelState N M hHat) :
    uniformChannelPMF N M hHat H = (Fintype.card (ChannelState N M hHat) : ℝ≥0∞)⁻¹ := rfl

/-! ### 1. Section VI concrete benchmark channel environment (`N = 6, M = 3, hHat = 5`) -/

section BenchmarkEnvironment

/-- Quantized packet drop probabilities ordered from worst to best channel quality level. -/
@[expose] def benchmarkDropProb : Fin 5 → ℝ :=
  ![0.2, 0.15, 0.1, 0.05, 0.01]

lemma benchmarkDropProb_def : benchmarkDropProb = ![0.2, 0.15, 0.1, 0.05, 0.01] := rfl

@[simp]
lemma benchmarkDropProb_zero : benchmarkDropProb 0 = 0.2 := rfl

@[simp]
lemma benchmarkDropProb_one : benchmarkDropProb 1 = 0.15 := rfl

@[simp]
lemma benchmarkDropProb_two : benchmarkDropProb 2 = 0.1 := rfl

@[simp]
lemma benchmarkDropProb_three : benchmarkDropProb 3 = 0.05 := rfl

@[simp]
lemma benchmarkDropProb_four : benchmarkDropProb 4 = 0.01 := rfl

theorem benchmarkDropProb_nonneg (h : Fin 5) : 0 ≤ benchmarkDropProb h := by
  fin_cases h <;> norm_num

theorem benchmarkDropProb_le_one (h : Fin 5) : benchmarkDropProb h ≤ 1 := by
  fin_cases h <;> norm_num

theorem benchmarkDropProb_antitone : Antitone benchmarkDropProb := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Concrete block-fading channel environment with six devices, three channels, five quantized
levels, uniform channel matrix distribution, and reversed `benchmarkDropProb` ordering so that
higher channel state indices correspond to higher packet drop probabilities. -/
@[expose] noncomputable def benchmarkEnv : ChannelEnvironment 6 3 5 where
  channelPMF := uniformChannelPMF 6 3 5
  dropProb := fun _ _ h ↦ benchmarkDropProb h.rev
  dropProb_nonneg := fun _ _ h ↦ benchmarkDropProb_nonneg h.rev
  dropProb_le_one := fun _ _ h ↦ benchmarkDropProb_le_one h.rev
  dropProb_mono := fun _ _ _ _ hle ↦ benchmarkDropProb_antitone (Fin.rev_le_rev.mpr hle)

lemma benchmarkEnv_dropProb (n : Fin 6) (m : Fin 3) (h : Fin 5) :
    benchmarkEnv.dropProb n m h = benchmarkDropProb h.rev := rfl

end BenchmarkEnvironment

/-! ### 2. Concrete 2D LTI sensor and bounded semantic cost -/

section BenchmarkSensor

/-- Concrete two-dimensional LTI remote estimation sensor with scalar measurement and identity
steady-state Kalman posterior covariance solving the discrete-time algebraic Riccati equation. -/
@[expose] def benchmarkSensor : LinearGaussianSensor 2 1 where
  A := 0
  C := 0
  W := 1
  V := 1
  Pbar := 1

theorem benchmarkSensor_isDAREValid : benchmarkSensor.IsDAREValid := by
  refine ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one, Matrix.PosSemidef.one, ?_, ?_⟩
  · simp [benchmarkSensor, dareUpdate_def, lyapunovStep_def]
  · norm_num [benchmarkSensor, lyapunovStep_def]

lemma benchmarkSensor_stepCov (X : Matrix (Fin 2) (Fin 2) ℝ) :
    benchmarkSensor.stepCov X = 1 := by
  simp [LinearGaussianSensor.stepCov_def, benchmarkSensor, lyapunovStep_def]

lemma benchmarkSensor_errCov (τ : ℕ+) : benchmarkSensor.errCov τ = 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt τ.2)
  rw [LinearGaussianSensor.errCov_def, hk, Function.iterate_succ_apply',
    benchmarkSensor_stepCov]

lemma benchmarkSensor_estMse (τ : ℕ+) : benchmarkSensor.estMse τ = 2 := by
  rw [LinearGaussianSensor.estMse_def, benchmarkSensor_errCov]
  norm_num

/-- Uniformly bounded six-device semantic cost induced by `benchmarkSensor`. -/
@[expose] def benchmarkSensorCost : SemanticCost 6 :=
  toSemanticCost (fun _ ↦ benchmarkSensor) (fun _ ↦ benchmarkSensor_isDAREValid)

lemma benchmarkSensorCost_apply (n : Fin 6) (τ : ℕ+) :
    benchmarkSensorCost.cost n τ = 2 :=
  benchmarkSensor_estMse τ

theorem benchmarkSensorCost_subgeometric {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    SubgeometricCost benchmarkSensorCost γ :=
  SubgeometricCost.of_le_const (B := 2) (fun n τ ↦ (benchmarkSensorCost_apply n τ).le) hγ₀ hγ₁

end BenchmarkSensor

/-! ### 2b. Unstable 2D LTI sensor (`l = 2, c = 1`) with verified DARE and geometric envelope
-/

section UnstableSensor

open Matrix

private lemma posSemidef_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} (h00 : 0 ≤ M 0 0) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · have hq : star x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      ring
    rw [hq]
    exact mul_nonneg h00 (sq_nonneg (x 0))

private lemma posDef_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} (h00 : 0 < M 0 0) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hq : star x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      ring
    rw [hq]
    exact mul_pos h00 (sq_pos_of_ne_zero hx0)

private lemma posSemidef_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (ha : 0 ≤ M 0 0) (hd : 0 ≤ M 1 1)
    (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 * M 0 1) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsym]
  · have hquad : star x ⬝ᵥ (M *ᵥ x) =
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]
      ring
    rw [hquad]
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hb0 : M 0 1 = 0 := by
        have hsq : M 0 1 ^ 2 ≤ 0 := by nlinarith
        nlinarith [sq_nonneg (M 0 1)]
      rw [← ha0, hb0]
      nlinarith [sq_nonneg (x 1)]
    · have hsq : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
          (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 +
            (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 := by ring
      have hnonneg : 0 ≤ M 0 0 *
          (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
        rw [hsq]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hnonneg ha_pos

private lemma posDef_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) (ha : 0 < M 0 0)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsym]
  · have hquad : star x ⬝ᵥ (M *ᵥ x) =
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]
      ring
    rw [hquad]
    have hsq : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 +
          (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 := by ring
    have hpos : 0 < M 0 0 *
        (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
      rw [hsq]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro hx0
          apply hx
          ext i
          fin_cases i <;> assumption
        have hterm : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 := by
          rw [hx1, mul_zero, add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
        nlinarith [mul_nonneg hdet.le (sq_nonneg (x 1))]
      · have hterm : 0 < (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 :=
          mul_pos hdet (sq_pos_of_ne_zero hx1)
        linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
    exact pos_of_mul_pos_right hpos ha.le

/-- Unstable two-dimensional LTI remote estimation sensor (`l = 2, c = 1`) matching Example 1
(`\label{eg:1}`) and Section VI (`\label{sec: simulation}`), with eigenvalue `6 / 5 ∈ (1, 1.3)`,
measurement entries `1 / 2 ∈ (0, 1)`, and exact rational DARE fixed point `Pbar`. -/
@[expose] noncomputable def unstableSensor : LinearGaussianSensor 2 1 where
  A := !![6 / 5, 0; 0, 1 / 2]
  C := !![1 / 2, 1 / 2]
  W := !![31 / 32, 75 / 128; 75 / 128, 795 / 512]
  V := !![1 / 4]
  Pbar := !![575 / 384, -125 / 128; -125 / 128, 165 / 128]

private noncomputable def unstableSensorPplus : Matrix (Fin 2) (Fin 2) ℝ :=
  !![25 / 8, 0; 0, 15 / 8]

private lemma unstableSensor_lyapunov_pbar :
    lyapunovStep unstableSensor.A unstableSensor.W unstableSensor.Pbar =
      unstableSensorPplus := by
  rw [lyapunovStep_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.isValue, unstableSensor, unstableSensorPplus, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma unstableSensor_W_posDef : unstableSensor.W.PosDef := by
  refine posDef_fin2 ?_ ?_ ?_ <;> simp [unstableSensor]
  norm_num

private lemma unstableSensor_V_posDef : unstableSensor.V.PosDef := by
  refine posDef_fin1 ?_
  simp [unstableSensor]

private lemma unstableSensor_Pbar_posDef : unstableSensor.Pbar.PosDef := by
  refine posDef_fin2 ?_ ?_ ?_ <;> simp [unstableSensor]
  norm_num

/-- `unstableSensor.A` has unstable eigenvalue `6 / 5 ∈ (1, 1.3)` with eigenvector `![1, 0]`.
-/
theorem unstableSensor_eigenvalue :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ unstableSensor.A *ᵥ v = (6 / 5 : ℝ) • v ∧
      (6 / 5 : ℝ) ∈ Set.Ioo (1 : ℝ) (13 / 10) := by
  refine ⟨![1, 0], ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · ext i
    fin_cases i <;> simp [unstableSensor, Matrix.mulVec, dotProduct]
  · constructor <;> norm_num

/-- Every entry of `unstableSensor.C` lies strictly in `(0, 1)`. -/
theorem unstableSensor_C_mem_Ioo :
    ∀ j : Fin 2, unstableSensor.C 0 j ∈ Set.Ioo (0 : ℝ) 1 := by
  intro j
  fin_cases j <;> simp [unstableSensor] <;> norm_num

/-- `unstableSensor` satisfies `IsDAREValid` with positive-definite covariances and exact DARE
fixed point `Pbar`. -/
theorem unstableSensor_isDAREValid : unstableSensor.IsDAREValid := by
  refine LinearGaussianSensor.IsDAREValid.of_posDef unstableSensor (by omega)
    unstableSensor_W_posDef unstableSensor_V_posDef.posSemidef
    unstableSensor_Pbar_posDef.posSemidef ?_
  have hS : unstableSensor.C * unstableSensorPplus * (unstableSensor.C)ᵀ + unstableSensor.V =
      !![3 / 2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.isValue, unstableSensor, unstableSensorPplus, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hSinv :
      (unstableSensor.C * unstableSensorPplus * (unstableSensor.C)ᵀ + unstableSensor.V)⁻¹ =
        !![2 / 3] := by
    rw [hS]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  rw [dareUpdate_def, unstableSensor_lyapunov_pbar, hSinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, unstableSensor, unstableSensorPplus, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    norm_num

/-- At AoI `τ = 1`, `unstableSensor.estMse 1 = 5`. -/
theorem unstableSensor_estMse_one : unstableSensor.estMse 1 = 5 := by
  rw [LinearGaussianSensor.estMse_def, LinearGaussianSensor.errCov_one,
    unstableSensor_lyapunov_pbar]
  simp [Matrix.trace, unstableSensorPplus, Fin.sum_univ_two]
  norm_num

/-- At AoI `τ = 2`, `unstableSensor.estMse 2 = 3835 / 512`. -/
theorem unstableSensor_estMse_two : unstableSensor.estMse 2 = 3835 / 512 := by
  change (unstableSensor.stepCov^[2] unstableSensor.Pbar).trace = 3835 / 512
  rw [Function.iterate_succ_apply, Function.iterate_one, LinearGaussianSensor.stepCov_def,
    LinearGaussianSensor.stepCov_def, unstableSensor_lyapunov_pbar, lyapunovStep_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, unstableSensor, unstableSensorPplus,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- The estimation MSE of `unstableSensor` increases strictly from `τ = 1` to `τ = 2`. -/
theorem unstableSensor_estMse_lt : unstableSensor.estMse 1 < unstableSensor.estMse 2 := by
  rw [unstableSensor_estMse_one, unstableSensor_estMse_two]
  norm_num

/-- Six-device semantic cost induced by `unstableSensor`. -/
@[expose] noncomputable def unstableSensorCost : SemanticCost 6 :=
  toSemanticCost (fun _ ↦ unstableSensor) (fun _ ↦ unstableSensor_isDAREValid)

lemma unstableSensorCost_def :
    unstableSensorCost =
      toSemanticCost (fun _ ↦ unstableSensor) (fun _ ↦ unstableSensor_isDAREValid) := rfl

@[simp, grind =]
lemma unstableSensorCost_apply (n : Fin 6) (τ : ℕ+) :
    unstableSensorCost.cost n τ = unstableSensor.estMse τ := rfl

private noncomputable def unstableEnvelopeMat : Matrix (Fin 2) (Fin 2) ℝ :=
  (20 : ℝ) • 1

private lemma unstableEnvelopeMat_eq :
    unstableEnvelopeMat = !![20, 0; 0, 20] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unstableEnvelopeMat]

private lemma unstableSensor_Pbar_le_envelope :
    unstableSensor.Pbar ≤ unstableEnvelopeMat := by
  rw [Matrix.le_iff]
  refine posSemidef_fin2 ?_ ?_ ?_ ?_ <;>
    simp [unstableEnvelopeMat, unstableSensor] <;> norm_num

private lemma unstableSensor_lyapunov_envelope :
    lyapunovStep unstableSensor.A unstableSensor.W unstableEnvelopeMat ≤
      (8 / 5 : ℝ) • unstableEnvelopeMat := by
  rw [Matrix.le_iff, lyapunovStep_def, unstableEnvelopeMat_eq]
  refine posSemidef_fin2 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, unstableSensor,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    norm_num

private lemma smul_le_smul_loewner {l : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {X Y : Matrix (Fin l) (Fin l) ℝ} (hXY : X ≤ Y) : c • X ≤ c • Y := by
  rw [Matrix.le_iff, ← smul_sub]
  exact Matrix.PosSemidef.smul hXY hc

private lemma unstableSensor_errCov_le (k : ℕ) :
    (lyapunovStep unstableSensor.A unstableSensor.W)^[k] unstableSensor.Pbar ≤
      (8 / 5 : ℝ) ^ k • unstableEnvelopeMat := by
  induction k with
  | zero =>
    simpa only [Function.iterate_zero_apply, pow_zero, one_smul] using
      unstableSensor_Pbar_le_envelope
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 := lyapunovStep_mono unstableSensor.A unstableSensor.W ih
    have h2 : lyapunovStep unstableSensor.A unstableSensor.W
        ((8 / 5 : ℝ) ^ k • unstableEnvelopeMat) ≤
        (8 / 5 : ℝ) ^ k •
          lyapunovStep unstableSensor.A unstableSensor.W unstableEnvelopeMat := by
      rw [Matrix.le_iff, lyapunovStep_def, lyapunovStep_def, smul_add,
        Matrix.mul_smul, Matrix.smul_mul]
      have hdiff :
          (8 / 5 : ℝ) ^ k •
              (unstableSensor.A * unstableEnvelopeMat * (unstableSensor.A)ᵀ) +
            (8 / 5 : ℝ) ^ k • unstableSensor.W -
            ((8 / 5 : ℝ) ^ k •
                (unstableSensor.A * unstableEnvelopeMat * (unstableSensor.A)ᵀ) +
              unstableSensor.W) =
            ((8 / 5 : ℝ) ^ k - 1) • unstableSensor.W := by
        rw [sub_smul, one_smul]
        abel
      rw [hdiff]
      have hk : 0 ≤ (8 / 5 : ℝ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      exact unstableSensor_W_posDef.posSemidef.smul hk
    have h3 : (8 / 5 : ℝ) ^ k •
          lyapunovStep unstableSensor.A unstableSensor.W unstableEnvelopeMat ≤
        (8 / 5 : ℝ) ^ (k + 1) • unstableEnvelopeMat := by
      have hsmul := smul_le_smul_loewner (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) k)
        unstableSensor_lyapunov_envelope
      rwa [smul_smul, ← pow_succ] at hsmul
    exact h1.trans (h2.trans h3)

private lemma unstableSensor_estMse_le (τ : ℕ+) :
    unstableSensor.estMse τ ≤ (8 / 5 : ℝ) ^ τ.1 * 40 := by
  have htr := trace_mono_loewner (unstableSensor_errCov_le τ.1)
  have hval : ((8 / 5 : ℝ) ^ τ.1 • unstableEnvelopeMat).trace = (8 / 5 : ℝ) ^ τ.1 * 40 := by
    simp only [unstableEnvelopeMat, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hstep : unstableSensor.stepCov = lyapunovStep unstableSensor.A unstableSensor.W :=
    funext (LinearGaussianSensor.stepCov_def unstableSensor)
  simpa only [LinearGaussianSensor.estMse_def, LinearGaussianSensor.errCov_def,
    hstep, hval] using htr

/-- The unstable 2D LTI sensor semantic cost `unstableSensorCost` satisfies `SubgeometricCost`
at discount factor `γ = 1 / 2`. -/
theorem unstableSensorCost_subgeometric :
    SubgeometricCost unstableSensorCost (1 / 2) := by
  intro n τ₀
  have hgeom : Summable (fun t : ℕ ↦ (40 * (8 / 5 : ℝ) ^ τ₀.1) * (4 / 5 : ℝ) ^ t) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_) hgeom
  · exact mul_nonneg (by positivity) (unstableSensorCost.cost_pos n _).le
  · have hle : unstableSensorCost.cost n ⟨τ₀.1 + t, Nat.add_pos_left τ₀.2 t⟩ ≤
        (8 / 5 : ℝ) ^ (τ₀.1 + t) * 40 :=
      unstableSensor_estMse_le ⟨τ₀.1 + t, Nat.add_pos_left τ₀.2 t⟩
    have hpow : (1 / 2 : ℝ) ^ t * ((8 / 5 : ℝ) ^ (τ₀.1 + t) * 40) =
        (40 * (8 / 5 : ℝ) ^ τ₀.1) * (4 / 5 : ℝ) ^ t := by
      calc
        (1 / 2 : ℝ) ^ t * ((8 / 5 : ℝ) ^ (τ₀.1 + t) * 40)
            = (40 * (8 / 5 : ℝ) ^ τ₀.1) * ((1 / 2 : ℝ) ^ t * (8 / 5 : ℝ) ^ t) := by
              rw [pow_add]
              ring
        _ = (40 * (8 / 5 : ℝ) ^ τ₀.1) * (4 / 5 : ℝ) ^ t := by
              rw [← mul_pow]
              norm_num
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hpow

end UnstableSensor

/-! ### 3. Monotone-architecture critic and joint intended-domain non-vacuity -/

section IntendedDomainWitness

/-- Concrete weight-constrained monotone-architecture critic for six devices and three channels
with four hidden units per branch. -/
@[expose] def benchmarkCritic : MonotoneArchitectureCritic 6 3 4 4 where
  stateLayer := ⟨0, 0⟩
  actionLayer := ⟨0, 0⟩
  stateOutWeight := 0
  actionOutWeight := fun _ ↦ -1
  outBias := 0

theorem benchmarkCritic_satisfiesWeightConstraint :
    benchmarkCritic.SatisfiesWeightConstraint := by
  intro i j
  simp [benchmarkCritic]

theorem benchmarkCritic_eval_sigmoid_neg
    (sVec : Fin (6 * (3 + 1)) → ℝ) (aVec : Fin 6 → ℝ) :
    benchmarkCritic.eval Real.sigmoid sVec aVec < 0 := by
  refine benchmarkCritic.maCritic_neg_of_sigmoid
    (fun _ ↦ by simp [benchmarkCritic])
    (by simp [benchmarkCritic])
    sVec aVec ?_
  have hsig : 0 < Real.sigmoid (0 : ℝ) := Real.sigmoid_pos 0
  simp only [benchmarkCritic, NeuralNetwork.AffineLayer.eval_apply, Matrix.zero_mulVec,
    Pi.zero_apply, add_zero, neg_one_mul, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

/-- Joint non-vacuity of the benchmark channel environment, LTI remote estimation semantic cost,
discount factor, finite-valued Bellman state value `optV`, and weight-constrained monotone critic.
-/
theorem exists_intendedDomain_system :
    ∃ (env : ChannelEnvironment 6 3 5) (c : SemanticCost 6) (γ : ℝ)
      (critic : MonotoneArchitectureCritic 6 3 4 4)
      (hact : Nonempty (SchedulingAction 6 3)),
      0 ≤ γ ∧ γ < 1 ∧ SubgeometricCost c γ ∧
        (∀ s : SchedulingState 6 3 5, @optV _ _ _ env c γ hact s ≤ 0) ∧
        critic.SatisfiesWeightConstraint ∧
        (∀ (sVec : Fin (6 * (3 + 1)) → ℝ) (aVec : Fin 6 → ℝ),
          critic.eval Real.sigmoid sVec aVec < 0) :=
  ⟨benchmarkEnv, benchmarkSensorCost, 1 / 2, benchmarkCritic,
    SchedulingAction.nonempty_of_le (by omega),
    by norm_num, by norm_num,
    benchmarkSensorCost_subgeometric (by norm_num) (by norm_num),
    fun s ↦ @optV_nonpos _ _ _ benchmarkEnv benchmarkSensorCost (1 / 2) (by norm_num)
      (benchmarkSensorCost_subgeometric (by norm_num) (by norm_num))
      (SchedulingAction.nonempty_of_le (by omega)) s,
    benchmarkCritic_satisfiesWeightConstraint,
    benchmarkCritic_eval_sigmoid_neg⟩

/-- Nontrivial weight-constrained monotone-architecture critic with strictly positive state input
weights, strictly negative state and action output weights, strictly nonzero action input weights,
and non-positive output bias. -/
@[expose] def nontrivialCritic : MonotoneArchitectureCritic 6 3 4 4 where
  stateLayer := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  actionLayer := ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  stateOutWeight := fun _ ↦ -1
  actionOutWeight := fun _ ↦ -1
  outBias := 0

lemma nontrivialCritic_stateLayer_weight_pos (j : Fin 4) (i : Fin (6 * (3 + 1))) :
    0 < nontrivialCritic.stateLayer.weight j i := by
  simp [nontrivialCritic]

lemma nontrivialCritic_stateOutWeight_neg (j : Fin 4) :
    nontrivialCritic.stateOutWeight j < 0 := by
  simp [nontrivialCritic]

lemma nontrivialCritic_actionLayer_weight_ne_zero (k : Fin 4) (i : Fin 6) :
    nontrivialCritic.actionLayer.weight k i ≠ 0 := by
  simp [nontrivialCritic]

lemma nontrivialCritic_actionOutWeight_neg (k : Fin 4) :
    nontrivialCritic.actionOutWeight k < 0 := by
  simp [nontrivialCritic]

lemma nontrivialCritic_outBias_nonpos : nontrivialCritic.outBias ≤ 0 := by
  simp [nontrivialCritic]

theorem nontrivialCritic_satisfiesWeightConstraint :
    nontrivialCritic.SatisfiesWeightConstraint := by
  intro i j
  simp [nontrivialCritic]

theorem nontrivialCritic_eval_sigmoid_neg
    (sVec : Fin (6 * (3 + 1)) → ℝ) (aVec : Fin 6 → ℝ) :
    nontrivialCritic.eval Real.sigmoid sVec aVec < 0 := by
  refine nontrivialCritic.maCritic_neg_of_sigmoid
    (fun j ↦ (nontrivialCritic_stateOutWeight_neg j).le)
    nontrivialCritic_outBias_nonpos
    sVec aVec ?_
  have hpos : 0 < ∑ k : Fin 4, Real.sigmoid (nontrivialCritic.actionLayer.eval aVec k) :=
    Finset.sum_pos (fun k _ ↦ Real.sigmoid_pos _) Finset.univ_nonempty
  simp only [nontrivialCritic, neg_one_mul, Finset.sum_neg_distrib] at hpos ⊢
  linarith

theorem nontrivialCritic_strictAnti_state (aVec : Fin 6 → ℝ)
    {sVec sVec' : Fin (6 * (3 + 1)) → ℝ} (hs : sVec ≤ sVec' ∧ sVec ≠ sVec') :
    nontrivialCritic.eval Real.sigmoid sVec' aVec <
      nontrivialCritic.eval Real.sigmoid sVec aVec :=
  nontrivialCritic.maCritic_strictAnti_state (by norm_num)
    nontrivialCritic_stateOutWeight_neg
    nontrivialCritic_stateLayer_weight_pos
    Real.sigmoid_strictMono aVec hs

/-- Nontrivial intended-domain instantiation combining `benchmarkEnv`, `unstableSensorCost`,
`γ = 1 / 2`, and `nontrivialCritic`, witnessing Bellman optimality `policyV ... (optPolicy ...) =
optV ...`, non-positivity of `optV`, strict state antitonicity, and strict negativity. -/
theorem exists_nontrivial_intendedDomain_system :
    ∃ (env : ChannelEnvironment 6 3 5) (c : SemanticCost 6) (γ : ℝ)
      (critic : MonotoneArchitectureCritic 6 3 4 4)
      (hact : Nonempty (SchedulingAction 6 3)),
      0 ≤ γ ∧ γ < 1 ∧ SubgeometricCost c γ ∧
        (∀ s : SchedulingState 6 3 5,
          policyV env c γ (@optPolicy _ _ _ env c γ hact) s =
            @optV _ _ _ env c γ hact s) ∧
        (∀ s : SchedulingState 6 3 5, @optV _ _ _ env c γ hact s ≤ 0) ∧
        critic.SatisfiesWeightConstraint ∧
        (∀ (aVec : Fin 6 → ℝ) {sVec sVec' : Fin (6 * (3 + 1)) → ℝ},
          sVec ≤ sVec' ∧ sVec ≠ sVec' →
            critic.eval Real.sigmoid sVec' aVec < critic.eval Real.sigmoid sVec aVec) ∧
        (∀ (sVec : Fin (6 * (3 + 1)) → ℝ) (aVec : Fin 6 → ℝ),
          critic.eval Real.sigmoid sVec aVec < 0) :=
  ⟨benchmarkEnv, unstableSensorCost, 1 / 2, nontrivialCritic,
    SchedulingAction.nonempty_of_le (by omega),
    by norm_num, by norm_num,
    unstableSensorCost_subgeometric,
    fun s ↦ @policyV_eq_optV_optPolicy _ _ _ benchmarkEnv unstableSensorCost (1 / 2)
      (by norm_num) unstableSensorCost_subgeometric
      (SchedulingAction.nonempty_of_le (by omega)) s,
    fun s ↦ @optV_nonpos _ _ _ benchmarkEnv unstableSensorCost (1 / 2)
      (by norm_num) unstableSensorCost_subgeometric
      (SchedulingAction.nonempty_of_le (by omega)) s,
    nontrivialCritic_satisfiesWeightConstraint,
    fun aVec {_ _} hs ↦ nontrivialCritic_strictAnti_state aVec hs,
    nontrivialCritic_eval_sigmoid_neg⟩

/-- Section V-A MA-DDPG output-sign counterexample: clamping only the state branch via
`projectWeights` satisfies `SatisfiesWeightConstraint`, non-positive state output weights, and
non-positive output bias, yet can still yield a strictly positive sigmoid critic output. -/
theorem exists_projected_maCritic_pos :
    ∃ (c : MonotoneArchitectureCritic 6 3 4 4) (sVec : Fin (6 * (3 + 1)) → ℝ)
      (aVec : Fin 6 → ℝ),
      c.projectWeights.SatisfiesWeightConstraint ∧
        (∀ j, c.projectWeights.stateOutWeight j ≤ 0) ∧
        c.projectWeights.outBias ≤ 0 ∧
        0 < c.projectWeights.eval Real.sigmoid sVec aVec := by
  let c : MonotoneArchitectureCritic 6 3 4 4 :=
    { stateLayer := ⟨Matrix.of fun _ _ ↦ -1, 0⟩
      actionLayer := ⟨0, 0⟩
      stateOutWeight := fun _ ↦ 1
      actionOutWeight := fun _ ↦ 1
      outBias := 0 }
  refine ⟨c, 0, 0, c.projectWeights_satisfiesWeightConstraint, ?_, ?_, ?_⟩
  · intro j
    simp [c]
  · simp [c]
  · have hsig : 0 < Real.sigmoid (0 : ℝ) := Real.sigmoid_pos 0
    simp only [MonotoneArchitectureCritic.eval_apply,
      MonotoneArchitectureCritic.projectWeights_stateOutWeight,
      MonotoneArchitectureCritic.projectWeights_actionOutWeight,
      MonotoneArchitectureCritic.projectWeights_actionLayer,
      MonotoneArchitectureCritic.projectWeights_outBias,
      c, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), zero_mul, Finset.sum_const_zero, zero_add,
      add_zero, NeuralNetwork.AffineLayer.eval_apply, Matrix.zero_mulVec, Pi.zero_apply,
      one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    linarith

end IntendedDomainWitness

/-! ### 4. Divergent-cost sharpness witness (`g_n(τ) = 2^τ`, `γ = 1 / 2`) -/

section DivergentCostWitness

/-- Exponential semantic cost family `g_n(τ) = 2^τ` growing at rate `2`. -/
@[expose] def exponentialCost (N : ℕ) : SemanticCost N where
  cost := fun _ τ ↦ (2 : ℝ) ^ τ.1
  cost_pos := fun _ τ ↦ pow_pos (by norm_num) τ.1
  cost_mono := fun _ _ _ hτ ↦ pow_le_pow_right₀ (by norm_num) hτ

lemma exponentialCost_def (N : ℕ) (n : Fin N) (τ : ℕ+) :
    (exponentialCost N).cost n τ = (2 : ℝ) ^ τ.1 := rfl

@[simp, grind =]
lemma exponentialCost_apply (N : ℕ) (n : Fin N) (τ : ℕ+) :
    (exponentialCost N).cost n τ = (2 : ℝ) ^ τ.1 := rfl

/-- At discount factor `γ = 1 / 2`, `exponentialCost 1` violates `SubgeometricCost`. -/
theorem not_subgeometricCost_exponentialCost :
    ¬ SubgeometricCost (exponentialCost 1) (1 / 2) := by
  intro hsub
  have hsum := hsub 0 1
  have hconst : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t *
      (exponentialCost 1).cost 0 ⟨(1 : ℕ+).1 + t, Nat.add_pos_left (1 : ℕ+).2 t⟩) =
      fun _ : ℕ ↦ (2 : ℝ) := by
    ext t
    change (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (1 + t) = 2
    rw [pow_add, pow_one]
    have hpow : ((1 / 2 : ℝ) * 2) ^ t = (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t :=
      mul_pow (1 / 2 : ℝ) 2 t
    have hone : ((1 / 2 : ℝ) * 2) ^ t = 1 := by norm_num
    linarith [show (1 / 2 : ℝ) ^ t * (2 * (2 : ℝ) ^ t) =
      2 * ((1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t) by ring]
  rw [hconst] at hsum
  have hlim : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  exact absurd (tendsto_nhds_unique hlim tendsto_const_nhds) (by norm_num)

/-- Single-device, zero-channel environment in which the sole device is always unscheduled and
its AoI increments deterministically by `1` at every time step. -/
@[expose] noncomputable def singleUnscheduledEnv : ChannelEnvironment 1 0 1 where
  channelPMF := uniformChannelPMF 1 0 1
  dropProb := fun _ m _ ↦ Fin.elim0 m
  dropProb_nonneg := fun _ m _ ↦ Fin.elim0 m
  dropProb_le_one := fun _ m _ ↦ Fin.elim0 m
  dropProb_mono := fun _ m ↦ Fin.elim0 m

private noncomputable def halfNNReal : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma halfNNReal_coe : (halfNNReal : ℝ) = 1 / 2 := rfl

private lemma halfNNReal_ennreal : (halfNNReal : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_coe_nnreal, halfNNReal_coe]

private lemma tsum_singleUnscheduledEnv_mul (s : SchedulingState 1 0 1)
    (a : SchedulingAction 1 0) (f : SchedulingState 1 0 1 → ℝ≥0∞) :
    (∑' s', singleUnscheduledEnv.stateTransitionPMF s a s' * f s') =
      f (fun _ ↦ s.1 0 + 1, s.2) := by
  rw [singleUnscheduledEnv.tsum_stateTransitionPMF_mul s.1 s.2 a f]
  have ha0 : a 0 = 0 := Fin.eq_zero (a 0)
  have hdrop : singleUnscheduledEnv.deviceDropProb s.2 0 (a 0) = 1 := by
    rw [ha0, ChannelEnvironment.deviceDropProb_zero]
  have hrx_true : singleUnscheduledEnv.deviceReceptionProb s.2 0 (a 0) true = 0 := by
    simp [ChannelEnvironment.deviceReceptionProb_true, hdrop]
  have hrx_false : singleUnscheduledEnv.deviceReceptionProb s.2 0 (a 0) false = 1 := by
    simp [ChannelEnvironment.deviceReceptionProb_false, hdrop]
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
    (fun b : Bool ↦ ∑ H' : ChannelState 1 0 1,
      singleUnscheduledEnv.receptionPMF s.2 a ((Equiv.funUnique (Fin 1) Bool).symm b) *
        singleUnscheduledEnv.channelPMF H' *
        f (nextAoI s.1 ((Equiv.funUnique (Fin 1) Bool).symm b), H'))
    (fun rx : Fin 1 → Bool ↦ ∑ H' : ChannelState 1 0 1,
      singleUnscheduledEnv.receptionPMF s.2 a rx *
        singleUnscheduledEnv.channelPMF H' * f (nextAoI s.1 rx, H'))
    (fun _ ↦ rfl), Fintype.sum_bool]
  have htrue_zero : (∑ H' : ChannelState 1 0 1,
      singleUnscheduledEnv.receptionPMF s.2 a ((Equiv.funUnique (Fin 1) Bool).symm true) *
        singleUnscheduledEnv.channelPMF H' *
        f (nextAoI s.1 ((Equiv.funUnique (Fin 1) Bool).symm true), H')) = 0 := by
    refine Finset.sum_eq_zero fun H' _ ↦ ?_
    rw [ChannelEnvironment.receptionPMF_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]
    change singleUnscheduledEnv.deviceReceptionProb s.2 0 (a 0) true * _ * _ = 0
    rw [hrx_true]
    simp
  rw [htrue_zero, zero_add]
  have hnext : nextAoI s.1 ((Equiv.funUnique (Fin 1) Bool).symm false) = fun _ ↦ s.1 0 + 1 := by
    ext n
    fin_cases n
    simp [nextAoI_apply]
  have hch_sum : (∑ H' : ChannelState 1 0 1, singleUnscheduledEnv.channelPMF H') = 1 := by
    simpa [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)] using
      singleUnscheduledEnv.channelPMF.tsum_coe
  have hterm : ∀ H' : ChannelState 1 0 1,
      singleUnscheduledEnv.receptionPMF s.2 a ((Equiv.funUnique (Fin 1) Bool).symm false) *
        singleUnscheduledEnv.channelPMF H' *
        f (nextAoI s.1 ((Equiv.funUnique (Fin 1) Bool).symm false), H') =
      singleUnscheduledEnv.channelPMF H' * f (fun _ ↦ s.1 0 + 1, s.2) := by
    intro H'
    have hH : H' = s.2 := Subsingleton.elim H' s.2
    rw [hnext, hH, ChannelEnvironment.receptionPMF_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]
    change singleUnscheduledEnv.deviceReceptionProb s.2 0 (a 0) false * _ * _ = _
    rw [hrx_false, one_mul]
  simp_rw [hterm, ← Finset.sum_mul, hch_sum, one_mul]

private lemma policyCostENN_singleUnscheduled_exponential_exact
    (π : SchedulingPolicy 1 0 1) (T : ℕ) (s : SchedulingState 1 0 1) :
    ENNReal.ofReal ((T : ℝ) * (2 : ℝ) ^ (s.1 0).1) ≤
      policyCostENN singleUnscheduledEnv (exponentialCost 1) halfNNReal π T s := by
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    rw [policyCostENN_succ, tsum_singleUnscheduledEnv_mul]
    have hstage : ENNReal.ofReal ((2 : ℝ) ^ (s.1 0).1) ≤
        (exponentialCost 1).totalCostENN s.1 := by
      rw [SemanticCost.totalCostENN_def]
      refine ENNReal.ofReal_le_ofReal ?_
      simp [SemanticCost.totalCost_def, Finset.univ_unique, Fin.default_eq_zero]
    have hnext_val : ((fun _ : Fin 1 ↦ s.1 0 + 1) 0).1 = (s.1 0).1 + 1 := rfl
    have hcont : ENNReal.ofReal ((T : ℝ) * (2 : ℝ) ^ (s.1 0).1) ≤
        (halfNNReal : ℝ≥0∞) *
          policyCostENN singleUnscheduledEnv (exponentialCost 1) halfNNReal π T
            (fun _ ↦ s.1 0 + 1, s.2) := by
      rw [halfNNReal_ennreal]
      have hih := ih (fun _ ↦ s.1 0 + 1, s.2)
      rw [hnext_val] at hih
      refine le_trans ?_ (mul_le_mul_right hih _)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_succ']
      linarith [show (1 / 2 : ℝ) * ((T : ℝ) * ((2 : ℝ) ^ (s.1 0).1 * 2)) =
        (T : ℝ) * (2 : ℝ) ^ (s.1 0).1 by ring]
    have hsum_real : ENNReal.ofReal (((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (s.1 0).1) =
        ENNReal.ofReal ((2 : ℝ) ^ (s.1 0).1) +
          ENNReal.ofReal ((T : ℝ) * (2 : ℝ) ^ (s.1 0).1) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring
    rw [hsum_real]
    exact add_le_add hstage hcont

/-- Under every policy `π`, the `T`-step discounted cost of `exponentialCost 1` at `γ = 1 / 2` on
`singleUnscheduledEnv` is at least `ENNReal.ofReal T`. -/
theorem policyCostENN_singleUnscheduled_exponential_ge
    (π : SchedulingPolicy 1 0 1) (T : ℕ) (s : SchedulingState 1 0 1) :
    ENNReal.ofReal (T : ℝ) ≤
      policyCostENN singleUnscheduledEnv (exponentialCost 1) ⟨1 / 2, by norm_num⟩ π T s := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (s.1 0).1 :=
    one_le_pow₀ (by norm_num)
  have hle : ENNReal.ofReal (T : ℝ) ≤
      ENNReal.ofReal ((T : ℝ) * (2 : ℝ) ^ (s.1 0).1) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (Nat.cast_nonneg T) hpow)
  exact hle.trans (policyCostENN_singleUnscheduled_exponential_exact π T s)

/-- For every policy `π` and initial state `s`, the infinite-horizon discounted cost of
`exponentialCost 1` at `γ = 1 / 2` on `singleUnscheduledEnv` diverges to `⊤`. -/
theorem infPolicyCostENN_singleUnscheduled_exponential_eq_top
    (π : SchedulingPolicy 1 0 1) (s : SchedulingState 1 0 1) :
    infPolicyCostENN singleUnscheduledEnv (exponentialCost 1) ⟨1 / 2, by norm_num⟩ π s = ⊤ := by
  rw [eq_top_iff]
  change ⊤ ≤ infPolicyCostENN singleUnscheduledEnv (exponentialCost 1) halfNNReal π s
  rw [infPolicyCostENN_apply]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨T, hT⟩ := exists_nat_gt c.toReal
  have hc_ne : c ≠ ⊤ := ne_of_lt hc
  have hle : c ≤ ENNReal.ofReal (T : ℝ) := by
    rw [← ENNReal.ofReal_toReal hc_ne]
    exact ENNReal.ofReal_le_ofReal hT.le
  have hstep : ENNReal.ofReal (T : ℝ) < ENNReal.ofReal ((T + 1 : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    push_cast
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_lt hle hstep)
    ((policyCostENN_singleUnscheduled_exponential_ge π (T + 1) s).trans
      (le_iSup (fun T' : ℕ ↦
        policyCostENN singleUnscheduledEnv (exponentialCost 1) halfNNReal π T' s) (T + 1)))

/-- The optimal infinite-horizon discounted cost of `exponentialCost 1` at `γ = 1 / 2` on
`singleUnscheduledEnv` diverges to `⊤` at every initial state. -/
theorem infOptCostENN_singleUnscheduled_exponential_eq_top
    (s : SchedulingState 1 0 1) :
    infOptCostENN singleUnscheduledEnv (exponentialCost 1) ⟨1 / 2, by norm_num⟩ s = ⊤ := by
  change infOptCostENN singleUnscheduledEnv (exponentialCost 1) halfNNReal s = ⊤
  rw [infOptCostENN_apply]
  exact iInf_eq_top.mpr fun π ↦ infPolicyCostENN_singleUnscheduled_exponential_eq_top π s

/-- Sharpness witness: there exists an environment, a valid `SemanticCost` with exponential
growth, a discount factor `γ < 1` violating `SubgeometricCost`, and an initial state at which
the optimal infinite-horizon discounted cost `infOptCostENN` diverges to `⊤`. -/
theorem exists_divergent_discounted_cost :
    ∃ (N M hHat : ℕ) (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
      (γ : ℝ≥0) (s : SchedulingState N M hHat),
      (γ : ℝ) < 1 ∧ ¬ SubgeometricCost c (γ : ℝ) ∧ infOptCostENN env c γ s = ⊤ :=
  ⟨1, 0, 1, singleUnscheduledEnv, exponentialCost 1, halfNNReal,
    (fun _ ↦ 1, fun _ m ↦ Fin.elim0 m),
    show (1 / 2 : ℝ) < 1 by norm_num,
    not_subgeometricCost_exponentialCost,
    infOptCostENN_singleUnscheduled_exponential_eq_top _⟩

end DivergentCostWitness

end Papers.arxiv_2305_13706
