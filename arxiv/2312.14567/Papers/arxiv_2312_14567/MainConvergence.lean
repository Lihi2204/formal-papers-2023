module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v1), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14567.BiasVariance
public import Papers.arxiv_2312_14567.StagewiseModes
public import Papers.arxiv_2312_14567.LoewnerQuadratics

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Accelerated Convergence of Multistage Stochastic Heavy Ball

Formalization of the main non-asymptotic convergence theorem and simplified accelerated-rate
corollary for multistage Stochastic Heavy Ball with a step-decay learning rate schedule on
strongly convex quadratic objectives under anisotropic gradient noise, together with Euclidean
quadratic-objective and sample-oracle bridges and joint non-degenerate domain witnesses.

## Main declarations

- `Papers.arxiv_2312_14567.exists_stepDecay_scheduler_for_hessian`: existence of valid
  step-decay schedule parameters `(n, K, T, C)` for any positive-definite Hessian `H` with
  `condNum hH.isHermitian ≥ 4`.
- `Papers.arxiv_2312_14567.shb_stepDecay_main_convergence`, `shb_stepDecay_theorem_main`,
  `shb_stepDecay_main_convergence_const`, `shb_stepDecay_main_convergence_euclidean`,
  `shb_stepDecay_main_convergence_sample`: main non-asymptotic excess-risk bound for multistage
  Stochastic Heavy Ball with step-decay schedule in random-init, bundled scheduler-existence,
  deterministic-init, canonical `Optimization.quadObj`, and sample-oracle `sampleShbIter` forms.
- `Papers.arxiv_2312_14567.stepDecay_bias_exponent_le_neg`, `shb_simplified_main_bound`,
  `exists_shb_accelerated_schedule`: simplified accelerated convergence bounds absorbing
  logarithmic polynomial factors into a strictly negative exponential rate `-T / (√κ * log_C(T√κ))`
  and specializing to `C ∈ [2, 4]`.
- `Papers.arxiv_2312_14567.shb_main_theorem_joint_witness`,
  `shb_main_theorem_joint_witness_sample`: concrete non-degenerate `2 × 2` anisotropic Rademacher
  witnesses instantiating all hypotheses jointly in both noise-form and sample-oracle form.

## Source correspondence

Anchored to `main.tex` and
`new_proof.tex`:
- Theorem 2 (`\label{thm:main}`, `main.tex` lines 525–555; proof in `new_proof.tex`
  lines 588–1336).
- Corollary 3 (`\label{cor:simplified_main}`, `main.tex` lines 557–565).

## Formalization Notes

See `README.md#formalization-notes` (clarification on `2 ^ 14 * T ^ 6 * κ` at
`new_proof.tex:594` vs `2 ^ 14 * T ^ 8` at `main.tex:544` and `new_proof.tex:612`).
-/

public section

namespace Papers.arxiv_2312_14567

open MeasureTheory ProbabilityTheory Optimization
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Scheduler Existence and Main Non-Asymptotic SHB Convergence Theorem -/

/-- Existence of valid step-decay schedule parameters `n, K, T` and `C ∈ [2, 4]` for any
positive-definite Hessian `H` with condition number `κ = condNum hH.isHermitian ≥ 4` and any
minimum horizon `T₀`. -/
theorem exists_stepDecay_scheduler_for_hessian {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (hκ : 4 ≤ condNum hH.isHermitian)
    (T₀ : ℕ) :
    ∃ (n K T : ℕ) (C : ℝ),
      T₀ ≤ T ∧ 1 ≤ n ∧ 1 ≤ K ∧ T = n * K ∧ n = T / K ∧ C ∈ Set.Icc (2 : ℝ) 4 ∧
      (1 < C ∧ C ≤ (T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ∧
      (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ∧
      2 * C * Real.sqrt (condNum hH.isHermitian) ≤
        (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)) := by
  have hμ : 0 < minEigenvalue hH.isHermitian := minEigenvalue_pos hH
  have hL : maxEigenvalue hH.isHermitian =
      condNum hH.isHermitian * minEigenvalue hH.isHermitian := by
    rw [condNum_def, div_mul_cancel₀ _ hμ.ne']
  obtain ⟨_, n, K, T, C, hT0, hn1, hK1, hTeq, hC_mem, hC_bounds, hKeq, hTreq⟩ :=
    exists_stepDecay_scheduler hμ hκ hL T₀
  refine ⟨n, K, T, C, hT0, hn1, hK1, hTeq, ?_, hC_mem, hC_bounds, hKeq, hTreq⟩
  rw [hTeq, Nat.mul_div_cancel n (by omega : 0 < K)]

/-- Main non-asymptotic convergence bound for multistage Stochastic Heavy Ball with step-decay
learning rate schedule `stepDecayLr (maxEigenvalue hH.isHermitian) C K`, momentum
`β = (1 - 1 / √κ) ^ 2`, minibatch size `M ≥ 1`, pairwise-independent unbiased `σ`-anisotropic
gradient noise, and independent square-integrable initialization `w₀`. -/
theorem shb_stepDecay_main_convergence {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (hκ : 4 ≤ condNum hH.isHermitian)
    {β C σ : ℝ} {n K T M : ℕ}
    (hβ : β = (1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt (condNum hH.isHermitian))
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) =
      (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))
    (hT_req : 2 * C * Real.sqrt (condNum hH.isHermitian) ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ)
    (hIndep : IsPairwiseIndepNoise μP noise) (hUnbiased : IsUnbiasedNoise μP noise)
    (hAniso : IsAnisotropicNoise μP H σ noise)
    (hw₀ : MemLp w₀ 2 μP) (hw₀_indep : ∀ s, IndepFun w₀ (noise s) μP) :
    Integrable (fun ω ↦
      quadObj H b
        (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M noise
          w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) μP ∧
    Integrable (fun ω ↦ quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) μP ∧
    (∫ ω, (quadObj H b
        (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M noise
          w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) ∂μP) ≤
      (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
        Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) +
          2 * Real.log (condNum hH.isHermitian) -
          2 * (T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
            Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))) +
      (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
        Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  let μ := minEigenvalue hH.isHermitian
  let L := maxEigenvalue hH.isHermitian
  let κ := condNum hH.isHermitian
  have hμ : 0 < μ := minEigenvalue_pos hH
  have hκ_def : κ = L / μ := condNum_def hH.isHermitian
  have hlam_mem : ∀ j : Fin d, sortedEigenvalues hH.isHermitian j ∈ Set.Icc μ L :=
    fun j ↦ sortedEigenvalues_mem_Icc hH.isHermitian j
  let c_bias : ℝ := 256 * κ * (8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K) ^ 2
  have hbias_modes : ∀ j : Fin d,
      ‖momentumProd (stepDecayLr L C K) β (sortedEigenvalues hH.isHermitian j) 0 T‖ ^ 2 ≤
        c_bias := fun j ↦
    l2_opNorm_sq_momentumProd_zero_T_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req (hlam_mem j)
  rcases shb_excess_risk_le_bias_add_var μP hH b (stepDecayLr L C K) β σ c_bias hM noise w₀ T
    hIndep hUnbiased hAniso hw₀ hw₀_indep hbias_modes with ⟨hfT_int, hf0_int, hmaster⟩
  refine ⟨hfT_int, hf0_int, ?_⟩
  have hf0_nn : 0 ≤ ∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP :=
    integral_nonneg fun ω ↦ by
      rw [quadObj_sub_opt_eq_half_hessianNormSq hH b]
      exact mul_nonneg (by norm_num) (hessianNormSq_nonneg hH.posSemidef _)
  have hbias_exp := stepDecay_bias_exp_le hκ hC1 hT_eq hK_eq hT_req
  have hbias_term : 2 * c_bias * (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) ≤
      (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
        Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ -
          2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ))) := by
    rw [mul_comm (2 * c_bias)]
    exact mul_le_mul_of_nonneg_left hbias_exp hf0_nn
  have hvar_sum := stepDecay_var_sum_bound hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam_mem
  have hvar_rhs_nn : 0 ≤ (4096 * C ^ 2 * (d : ℝ) / (T : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
      Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2 := by positivity
  have hvar_term :
      (1 / 2 : ℝ) * (σ ^ 2 / (M : ℝ)) * ∑ j : Fin d,
          sortedEigenvalues hH.isHermitian j ^ 2 *
            ∑ τ ∈ Finset.range T, stepDecayLr L C K τ ^ 2 *
              ‖momentumProd (stepDecayLr L C K) β (sortedEigenvalues hH.isHermitian j)
                (τ + 1) (T - 1 - τ)‖ ^ 2 ≤
      (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
        Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar_sum
      (show 0 ≤ (1 / 2 : ℝ) * (σ ^ 2 / (M : ℝ)) by positivity)
    have h2 : (1 / 2 : ℝ) * (σ ^ 2 / (M : ℝ)) *
        ((4096 * C ^ 2 * (d : ℝ) / (T : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
          Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2) ≤
        (σ ^ 2 / (M : ℝ)) *
          ((4096 * C ^ 2 * (d : ℝ) / (T : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
            Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2) := by
      have : 0 ≤ (σ ^ 2 / (M : ℝ)) *
          ((4096 * C ^ 2 * (d : ℝ) / (T : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
            Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2) := mul_nonneg (by positivity) hvar_rhs_nn
      linarith
    refine h1.trans (h2.trans_eq ?_)
    ring
  exact hmaster.trans (add_le_add hbias_term hvar_term)

/-- Specialization of `shb_stepDecay_main_convergence` to a deterministic initial iterate
`w₀ : Fin d → ℝ` (`fun _ ↦ w₀`). -/
theorem shb_stepDecay_main_convergence_const {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (hκ : 4 ≤ condNum hH.isHermitian)
    {β C σ : ℝ} {n K T M : ℕ}
    (hβ : β = (1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt (condNum hH.isHermitian))
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) =
      (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))
    (hT_req : 2 * C * Real.sqrt (condNum hH.isHermitian) ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (hIndep : IsPairwiseIndepNoise μP noise) (hUnbiased : IsUnbiasedNoise μP noise)
    (hAniso : IsAnisotropicNoise μP H σ noise) :
    Integrable (fun ω ↦
      quadObj H b
        (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M noise
          (fun _ ↦ w₀) (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) μP ∧
    (∫ ω, (quadObj H b
        (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M noise
          (fun _ ↦ w₀) (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) ∂μP) ≤
      (quadObj H b w₀ - quadObj H b (quadOptimum H b)) *
        Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) +
          2 * Real.log (condNum hH.isHermitian) -
          2 * (T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
            Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))) +
      (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
        Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  rcases shb_stepDecay_main_convergence μP hH b hκ hβ hC1 hCT hT_eq hK_eq hT_req hM noise
    (fun _ ↦ w₀) hIndep hUnbiased hAniso (memLp_const w₀) (fun s ↦ indepFun_const_left w₀ (noise s))
    with ⟨hfT_int, _, hbound⟩
  exact ⟨hfT_int, by simpa using hbound⟩

/-- Canonical bridge form of `shb_stepDecay_main_convergence_const` stated directly on
`Optimization.quadObj` over `EuclideanSpace ℝ (Fin d)`. -/
theorem shb_stepDecay_main_convergence_euclidean {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] (μP : Measure Ω) [IsProbabilityMeasure μP]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : EuclideanSpace ℝ (Fin d)) (hκ : 4 ≤ condNum hH.isHermitian)
    {β C σ : ℝ} {n K T M : ℕ}
    (hβ : β = (1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt (condNum hH.isHermitian))
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) =
      (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))
    (hT_req : 2 * C * Real.sqrt (condNum hH.isHermitian) ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (hIndep : IsPairwiseIndepNoise μP noise) (hUnbiased : IsUnbiasedNoise μP noise)
    (hAniso : IsAnisotropicNoise μP H σ noise) :
    (∫ ω, (Optimization.quadObj H b
        (WithLp.toLp 2 (shbIter H b.ofLp (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M
          noise (fun _ ↦ w₀.ofLp) (fun _ ↦ 0) T ω)) -
      Optimization.quadObj H b (H⁻¹.toEuclideanLin b)) ∂μP) ≤
      (Optimization.quadObj H b w₀ - Optimization.quadObj H b (H⁻¹.toEuclideanLin b)) *
        Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) +
          2 * Real.log (condNum hH.isHermitian) -
          2 * (T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
            Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))) +
      (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
        Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  have hmain := (shb_stepDecay_main_convergence_const μP hH b.ofLp hκ hβ hC1 hCT hT_eq hK_eq
    hT_req hM noise w₀.ofLp hIndep hUnbiased hAniso).2
  simpa only [quadObj_eq_optimization_quadObj, quadOptimum_toLp, WithLp.toLp_ofLp] using hmain

/-- Bundled Theorem 2 (`thm:main`, `main.tex:525–555`): existence of a valid step-decay
scheduler `(n, K, T, C)` with `n = T / K` together with the main non-asymptotic excess-risk
bound for all minibatch sizes `M ≥ 1`, anisotropic gradient noise streams, and independent `L²`
initializations. -/
theorem shb_stepDecay_theorem_main {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (hκ : 4 ≤ condNum hH.isHermitian) (T₀ : ℕ) :
    ∃ (n K T : ℕ) (C : ℝ),
      T₀ ≤ T ∧ 1 ≤ n ∧ 1 ≤ K ∧ T = n * K ∧ n = T / K ∧ C ∈ Set.Icc (2 : ℝ) 4 ∧
      (1 < C ∧ C ≤ (T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ∧
      (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ∧
      2 * C * Real.sqrt (condNum hH.isHermitian) ≤
        (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)) ∧
      ∀ {M : ℕ} (_ : 1 ≤ M) {σ : ℝ} (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ),
        IsPairwiseIndepNoise μP noise → IsUnbiasedNoise μP noise →
        IsAnisotropicNoise μP H σ noise →
        MemLp w₀ 2 μP → (∀ s, IndepFun w₀ (noise s) μP) →
        Integrable (fun ω ↦
          quadObj H b
            (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K)
              ((1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2) M noise
              w₀ (fun _ ↦ 0) T ω) -
          quadObj H b (quadOptimum H b)) μP ∧
        Integrable (fun ω ↦ quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) μP ∧
        (∫ ω, (quadObj H b
            (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K)
              ((1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2) M noise
              w₀ (fun _ ↦ 0) T ω) -
          quadObj H b (quadOptimum H b)) ∂μP) ≤
          (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
            Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) +
              2 * Real.log (condNum hH.isHermitian) -
              2 * (T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
                Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))) +
          (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
            Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
            Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  obtain ⟨n, K, T, C, hT0, hn1, hK1, hTeq, hn_div, hC_mem, ⟨hC1, hCT⟩, hKeq, hTreq⟩ :=
    exists_stepDecay_scheduler_for_hessian hH hκ T₀
  refine ⟨n, K, T, C, hT0, hn1, hK1, hTeq, hn_div, hC_mem, ⟨hC1, hCT⟩, hKeq, hTreq,
    fun {_} hM {_} noise w₀ hIndep hUnb hAniso hw₀ hw₀_ind ↦
      shb_stepDecay_main_convergence μP hH b hκ rfl hC1 hCT hTeq hKeq hTreq hM
        noise w₀ hIndep hUnb hAniso hw₀ hw₀_ind⟩

/-- Sample-oracle form of `shb_stepDecay_main_convergence`: states Theorem 2 directly on the
sample-oracle multistage SHB trajectory `sampleShbIter H_xi b_xi (stepDecayLr ...) β M`
(`alg:multistage_sgdm`, `eq:sgdm_update`) when its per-sample gradient noise
`sampleGradNoise H b H_xi b_xi M traj` (`eq:nt_def`) satisfies Assumptions 1–3 and is independent
of `w₀`. -/
theorem shb_stepDecay_main_convergence_sample {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (hκ : 4 ≤ condNum hH.isHermitian) {β C σ : ℝ} {n K T M : ℕ}
    (hβ : β = (1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt (condNum hH.isHermitian))
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) =
      (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))
    (hT_req : 2 * C * Real.sqrt (condNum hH.isHermitian) ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hM : 1 ≤ M) (w₀ : Ω → Fin d → ℝ)
    (hIndep : IsPairwiseIndepNoise μP
      (sampleGradNoise H b H_xi b_xi M
        (sampleShbIter H_xi b_xi (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M w₀
          (fun _ ↦ 0))))
    (hUnbiased : IsUnbiasedNoise μP
      (sampleGradNoise H b H_xi b_xi M
        (sampleShbIter H_xi b_xi (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M w₀
          (fun _ ↦ 0))))
    (hAniso : IsAnisotropicNoise μP H σ
      (sampleGradNoise H b H_xi b_xi M
        (sampleShbIter H_xi b_xi (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M w₀
          (fun _ ↦ 0))))
    (hw₀ : MemLp w₀ 2 μP)
    (hw₀_indep : ∀ s, IndepFun w₀
      (sampleGradNoise H b H_xi b_xi M
        (sampleShbIter H_xi b_xi (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M w₀
          (fun _ ↦ 0)) s) μP) :
    Integrable (fun ω ↦
      quadObj H b
        (sampleShbIter H_xi b_xi (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M
          w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) μP ∧
    Integrable (fun ω ↦ quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) μP ∧
    (∫ ω, (quadObj H b
        (sampleShbIter H_xi b_xi (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M
          w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) ∂μP) ≤
      (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
        Real.exp (15 * Real.log 2 + 2 * Real.log (T : ℝ) +
          2 * Real.log (condNum hH.isHermitian) -
          2 * (T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
            Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))) +
      (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
        Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  let η := stepDecayLr (maxEigenvalue hH.isHermitian) C K
  let noise := sampleGradNoise H b H_xi b_xi M (sampleShbIter H_xi b_xi η β M w₀ (fun _ ↦ 0))
  have hfun :
      (fun ω ↦ quadObj H b (sampleShbIter H_xi b_xi η β M w₀ (fun _ ↦ 0) T ω) -
        quadObj H b (quadOptimum H b)) =
      fun ω ↦ quadObj H b (shbIter H b η β M noise w₀ (fun _ ↦ 0) T ω) -
        quadObj H b (quadOptimum H b) := by
    ext ω
    rw [sampleShbIter_eq_shbIter_sampleGradNoise H b H_xi b_xi η β hM w₀ (fun _ ↦ 0) T ω]
  have hmain := shb_stepDecay_main_convergence μP hH b hκ hβ hC1 hCT hT_eq hK_eq hT_req hM
    noise w₀ hIndep hUnbiased hAniso hw₀ hw₀_indep
  rcases hmain with ⟨hintT, hint0, hle⟩
  refine ⟨?_, hint0, ?_⟩
  · simpa [η, hfun] using hintT
  · simpa [η, hfun] using hle

/-! ### 2. Simplified Accelerated Convergence Rate (Absorbing Logarithmic Factors) -/

/-- Under the step-decay horizon requirement, the polynomial logarithmic terms
`15 * log 2 + 2 * log T + 2 * log κ` in the bias exponent are absorbed by half of the negative
drift, yielding a strictly negative exponential rate `-T / (√κ * log_C(T * √κ))`. -/
theorem stepDecay_bias_exponent_le_neg {κ C : ℝ} {T : ℕ}
    (hκ : 4 ≤ κ) (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ -
        2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)) ≤
      -((T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ))) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hTr2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hκ_pos : 0 < κ := by linarith
  have hsqrt2 : 2 ≤ Real.sqrt κ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt κ := by linarith
  have hlogb_pos : 0 < Real.logb C ((T : ℝ) * Real.sqrt κ) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by nlinarith)) (Real.log_pos hC1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hL2_ge1 : 1 ≤ Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by
    have he4 : Real.exp 1 ≤ 4 := by
      have h13 := Real.add_one_le_exp (-(1 / 3 : ℝ))
      have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have hpow : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by nlinarith [Real.exp_pos (1 / 3 : ℝ)]
      have hcube : Real.exp 1 ≤ (3 / 2 : ℝ) ^ 3 := by
        rw [show Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hpow 3
      norm_num at hcube; linarith
    have harg : (4 : ℝ) ≤ 2 ^ 6 * (T : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (T : ℝ) ^ 4 := one_le_pow₀ (by linarith)
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he4.trans harg)
  have hL1_expand : Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) =
      14 * Real.log 2 + 6 * Real.log (T : ℝ) + Real.log κ := by
    rw [Real.log_mul (by positivity) hκ_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hpoly_le : 15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ ≤
      2 * C * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by
    have h1 : 15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ ≤
        2 * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) := by
      rw [hL1_expand]; linarith [Real.log_pos (by linarith : (1 : ℝ) < κ)]
    have hL1_nn : 0 ≤ Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) := by
      rw [hL1_expand]; linarith [Real.log_pos (by linarith : (1 : ℝ) < κ)]
    calc 15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ
        ≤ 2 * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) := h1
      _ = 2 * 1 * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) * 1 := by ring
      _ ≤ 2 * C * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (by linarith) hL1_nn)
            hL2_ge1 zero_le_one (mul_nonneg (by linarith) hL1_nn)
  have hmain := stepDecay_main_T_ineq hκ hC1 hCT hT_req
  have hden_pos : 0 < Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ) :=
    mul_pos hsqrt_pos hlogb_pos
  have habsorb : 15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ ≤
      (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)) := by
    rw [le_div_iff₀ hden_pos]
    calc (15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ) *
            (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ))
        ≤ (2 * C * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) * Real.log (2 ^ 6 * (T : ℝ) ^ 4)) *
            (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)) :=
          mul_le_mul_of_nonneg_right hpoly_le hden_pos.le
      _ = 2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
            Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) * Real.sqrt κ) := by ring
      _ ≤ (T : ℝ) := hmain
  rw [sub_le_iff_le_add]
  calc 15 * Real.log 2 + 2 * Real.log (T : ℝ) + 2 * Real.log κ
      ≤ (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)) := habsorb
    _ = -((T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ))) +
          2 * (T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)) := by ring

/-- Simplified accelerated convergence corollary for multistage Stochastic Heavy Ball:
the expected excess risk decays exponentially at rate `-T / (√κ * log_C(T * √κ))` in the initial
suboptimality plus the near-minimax variance term `O((d * σ^2 / (M * T)) * polylog(T, κ))`. -/
theorem shb_simplified_main_bound {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (hκ : 4 ≤ condNum hH.isHermitian)
    {β C σ : ℝ} {n K T M : ℕ}
    (hβ : β = (1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt (condNum hH.isHermitian))
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) =
      (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)))
    (hT_req : 2 * C * Real.sqrt (condNum hH.isHermitian) ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ)
    (hIndep : IsPairwiseIndepNoise μP noise) (hUnbiased : IsUnbiasedNoise μP noise)
    (hAniso : IsAnisotropicNoise μP H σ noise)
    (hw₀ : MemLp w₀ 2 μP) (hw₀_indep : ∀ s, IndepFun w₀ (noise s) μP) :
    (∫ ω, (quadObj H b
        (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K) β M noise
          w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) ∂μP) ≤
      (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
        Real.exp (-((T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
          Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian))))) +
      (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
        Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  have hmain := (shb_stepDecay_main_convergence μP hH b hκ hβ hC1 hCT hT_eq hK_eq hT_req hM noise
    w₀ hIndep hUnbiased hAniso hw₀ hw₀_indep).2.2
  have hf0_nn : 0 ≤ ∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP :=
    integral_nonneg fun ω ↦ by
      rw [quadObj_sub_opt_eq_half_hessianNormSq hH b]
      exact mul_nonneg (by norm_num) (hessianNormSq_nonneg hH.posSemidef _)
  have hexp_le := Real.exp_le_exp.mpr (stepDecay_bias_exponent_le_neg hκ hC1 hCT hT_req)
  exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hexp_le hf0_nn) le_rfl)

/-- Explicit `C`-independent accelerated schedule corollary: for any positive-definite quadratic
objective with `condNum ≥ 4` and any horizon threshold `T₀`, there exists a valid step-decay
schedule `(n, K, T, C)` with `T ≥ T₀`, `T = n * K`, and `C ∈ [2, 4]` achieving exponential bias
contraction `exp(-T / (√κ * log_2(T * √κ)))` and variance `O((d * σ^2 / (M * T)) * polylog)`. -/
theorem exists_shb_accelerated_schedule {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μP : Measure Ω) [IsProbabilityMeasure μP] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (hκ : 4 ≤ condNum hH.isHermitian) (T₀ : ℕ) :
    ∃ (n K T : ℕ) (C : ℝ),
      T₀ ≤ T ∧ 1 ≤ n ∧ 1 ≤ K ∧ T = n * K ∧ C ∈ Set.Icc (2 : ℝ) 4 ∧
      ∀ {M : ℕ} (_ : 1 ≤ M) {σ : ℝ} (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ),
        IsPairwiseIndepNoise μP noise → IsUnbiasedNoise μP noise →
        IsAnisotropicNoise μP H σ noise →
        MemLp w₀ 2 μP → (∀ s, IndepFun w₀ (noise s) μP) →
        (∫ ω, (quadObj H b
            (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K)
              ((1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2) M noise
              w₀ (fun _ ↦ 0) T ω) -
          quadObj H b (quadOptimum H b)) ∂μP) ≤
          (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
            Real.exp (-((T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
              Real.logb 2 ((T : ℝ) * Real.sqrt (condNum hH.isHermitian))))) +
          (65536 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
            Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
            Real.logb 2 ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  obtain ⟨n, K, T, C, hT0, hn1, hK1, hTeq, _, hC_mem, ⟨hC1, hCT⟩, hKeq, hTreq⟩ :=
    exists_stepDecay_scheduler_for_hessian hH hκ T₀
  refine ⟨n, K, T, C, hT0, hn1, hK1, hTeq, hC_mem,
    fun {M} hM {σ} noise w₀ hIndep hUnb hAniso hw₀ hw₀_ind ↦ ?_⟩
  let κ := condNum hH.isHermitian
  have hsimp := shb_simplified_main_bound μP hH b hκ rfl hC1 hCT hTeq hKeq hTreq hM noise w₀
    hIndep hUnb hAniso hw₀ hw₀_ind
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hTreq
  have hTr2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hsqrt2 : 2 ≤ Real.sqrt κ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt κ := by linarith
  have harg_gt1 : 1 < (T : ℝ) * Real.sqrt κ := by nlinarith
  have hlogC_ge : Real.log 2 ≤ Real.log C := Real.log_le_log zero_lt_two hC_mem.1
  have hlogb_pos : 0 < Real.logb C ((T : ℝ) * Real.sqrt κ) :=
    div_pos (Real.log_pos harg_gt1) (Real.log_pos hC1)
  have hlogb_le : Real.logb C ((T : ℝ) * Real.sqrt κ) ≤ Real.logb 2 ((T : ℝ) * Real.sqrt κ) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_left (Real.log_pos harg_gt1).le (Real.log_pos one_lt_two) hlogC_ge
  have hexp_le :
      Real.exp (-((T : ℝ) / (Real.sqrt κ * Real.logb C ((T : ℝ) * Real.sqrt κ)))) ≤
        Real.exp (-((T : ℝ) / (Real.sqrt κ * Real.logb 2 ((T : ℝ) * Real.sqrt κ)))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (by linarith)
      (mul_pos hsqrt_pos hlogb_pos) (mul_le_mul_of_nonneg_left hlogb_le hsqrt_pos.le)
  have hf0_nn : 0 ≤ ∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP :=
    integral_nonneg fun ω ↦ by
      rw [quadObj_sub_opt_eq_half_hessianNormSq hH b]
      exact mul_nonneg (by norm_num) (hessianNormSq_nonneg hH.posSemidef _)
  have hC2_le : 4096 * C ^ 2 ≤ 65536 := by
    have : C ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by linarith [hC_mem.1]) hC_mem.2 2
    linarith
  have hvar_le :
      (4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
          Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2 ≤
        (65536 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ))) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
          Real.logb 2 ((T : ℝ) * Real.sqrt κ) ^ 2 := by
    have hcoef : 4096 * C ^ 2 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ)) ≤
        65536 * (d : ℝ) * σ ^ 2 / ((M : ℝ) * (T : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC2_le (Nat.cast_nonneg d)) (sq_nonneg σ)
    have hlogb_sq : Real.logb C ((T : ℝ) * Real.sqrt κ) ^ 2 ≤
        Real.logb 2 ((T : ℝ) * Real.sqrt κ) ^ 2 :=
      pow_le_pow_left₀ hlogb_pos.le hlogb_le 2
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
      hlogb_sq (by positivity) (by positivity)
  exact hsimp.trans (add_le_add (mul_le_mul_of_nonneg_left hexp_le hf0_nn) hvar_le)

/-! ### 3. Joint Non-Degenerate Intended-Domain Witness -/

private noncomputable def rademacherCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def rademacherStreamMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherCoinMeasure)

private def rademacherSign (z : Bool) : ℝ :=
  if z then 1 else -1

private lemma rademacherSign_sq (z : Bool) : rademacherSign z * rademacherSign z = 1 := by
  cases z <;> norm_num [rademacherSign]

private lemma rademacherSign_abs_le (z : Bool) : ‖rademacherSign z‖ ≤ 1 := by
  cases z <;> simp [rademacherSign]

/-- Concrete non-degenerate `2 × 2` intended-domain witness verifying that all hypotheses of
`shb_stepDecay_main_convergence` and `shb_simplified_main_bound` hold jointly on a genuine
probability space with `H = diag(4, 1)` (`condNum = 4`), nonzero linear term `b = (4, 1)`,
genuinely random non-optimal initialization `w₀`, minibatch size `M = 2`, and non-zero pairwise
independent unbiased anisotropic Rademacher gradient noise (`noiseCov 0 0 = 4`,
`noiseCov 1 1 = 1`, `σ = √2`). -/
theorem shb_main_theorem_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μP : Measure Ω) (_ : IsProbabilityMeasure μP)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) (b : Fin 2 → ℝ)
      (n K T : ℕ) (C : ℝ) (noise : ℕ → Ω → Fin 2 → ℝ) (w₀ : Ω → Fin 2 → ℝ),
      condNum hH.isHermitian = 4 ∧ b ≠ 0 ∧
      100 ≤ T ∧ 1 ≤ n ∧ 1 ≤ K ∧ T = n * K ∧ C ∈ Set.Icc (2 : ℝ) 4 ∧
      IsPairwiseIndepNoise μP noise ∧ IsUnbiasedNoise μP noise ∧
      IsAnisotropicNoise μP H (Real.sqrt 2) noise ∧
      noiseCov μP (noise 0) 0 0 = 4 ∧ noiseCov μP (noise 0) 1 1 = 1 ∧
      MemLp w₀ 2 μP ∧ (∀ s, IndepFun w₀ (noise s) μP) ∧
      0 < (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) ∧
      (∫ ω, (quadObj H b
          (shbIter H b (stepDecayLr (maxEigenvalue hH.isHermitian) C K)
            ((1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2) 2 noise
            w₀ (fun _ ↦ 0) T ω) -
        quadObj H b (quadOptimum H b)) ∂μP) ≤
        (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
          Real.exp (-((T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
            Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian))))) +
        (4096 * C ^ 2 * 2 * (Real.sqrt 2) ^ 2 / (2 * (T : ℝ))) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
          Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  let μP : Measure (ℕ → Bool) := rademacherStreamMeasure
  have : IsProbabilityMeasure rademacherCoinMeasure := by
    dsimp [rademacherCoinMeasure]; infer_instance
  have : IsProbabilityMeasure μP := by
    dsimp [μP, rademacherStreamMeasure]; infer_instance
  let H : Matrix (Fin 2) (Fin 2) ℝ := sgdHardHessian 1 4 2
  have hH : H.PosDef := sgdHardHessian_posDef zero_lt_one (by norm_num) 2
  have hκ_eq : condNum hH.isHermitian = 4 :=
    sgdHardHessian_condNum zero_lt_one (by norm_num) (by norm_num : (4 : ℝ) = 4 * 1) (by omega)
      hH.isHermitian
  have hκ : 4 ≤ condNum hH.isHermitian := by linarith
  let b : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 4 else 1
  have hb_ne : b ≠ 0 := fun h ↦ by
    have := congr_fun h 0; norm_num [b] at this
  obtain ⟨n, K, T, C, hT100, hn1, hK1, hTeq, _, hC_mem, ⟨hC1, hCT⟩, hKeq, hTreq⟩ :=
    exists_stepDecay_scheduler_for_hessian hH hκ 100
  let scale : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 2 else 1
  let stepMap : ℕ → Bool → Fin 2 → ℝ := fun idx z ↦
    if idx = 0 then (fun j ↦ if z then 3 else (if j.val = 0 then 2 else 0))
    else (fun j ↦ rademacherSign z * scale j)
  have hmeas_step : ∀ idx : ℕ, Measurable (stepMap idx) := fun _ ↦ measurable_of_finite _
  have hiIndep : iIndepFun (fun idx (ω : ℕ → Bool) ↦ stepMap idx (ω idx)) μP :=
    iIndepFun_infinitePi hmeas_step
  let w₀ : (ℕ → Bool) → Fin 2 → ℝ := fun ω ↦ stepMap 0 (ω 0)
  let noise : ℕ → (ℕ → Bool) → Fin 2 → ℝ := fun s ω ↦ stepMap (s + 1) (ω (s + 1))
  have hIndep : IsPairwiseIndepNoise μP noise :=
    (isPairwiseIndepNoise_iff μP noise).mpr fun {s t} hst ↦
      hiIndep.indepFun (Nat.succ_injective.ne hst)
  have hw₀_indep : ∀ s : ℕ, IndepFun w₀ (noise s) μP := fun s ↦
    hiIndep.indepFun (Nat.succ_ne_zero s).symm
  have hUnbiased : IsUnbiasedNoise μP noise := by
    rw [isUnbiasedNoise_iff]
    intro s j
    have hm_coord : Measurable (fun ω : ℕ → Bool ↦ ω (s + 1)) := measurable_pi_apply (s + 1)
    let φ : Bool → ℝ := fun z ↦ rademacherSign z * scale j
    have hφ_meas : Measurable φ := measurable_of_finite φ
    have hfn : (fun ω : ℕ → Bool ↦ noise s ω j) = φ ∘ (fun ω ↦ ω (s + 1)) := by
      ext ω; simp [noise, stepMap, φ]
    have hmap : μP.map (fun ω : ℕ → Bool ↦ ω (s + 1)) = rademacherCoinMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ rademacherCoinMeasure) (s + 1)
    have hint_coin : Integrable φ rademacherCoinMeasure :=
      integrable_bernoulliMeasure true false _ φ
    refine ⟨?_, ?_⟩
    · rw [hfn]
      exact (MeasureTheory.integrable_map_measure hφ_meas.aestronglyMeasurable
        hm_coord.aemeasurable).mp (hmap ▸ hint_coin)
    · rw [hfn]
      change (∫ ω, φ (ω (s + 1)) ∂μP) = 0
      have hint_map := integral_map (μ := μP) hm_coord.aemeasurable hφ_meas.aestronglyMeasurable
      rw [hmap] at hint_map
      rw [← hint_map, rademacherCoinMeasure, integral_bernoulliMeasure]
      simp [φ, rademacherSign]; ring
  have hcov_entry : ∀ (s : ℕ) (i j : Fin 2),
      Integrable (fun ω ↦ noise s ω i * noise s ω j) μP ∧
      noiseCov μP (noise s) i j = scale i * scale j := by
    intro s i j
    have hconst : (fun ω : ℕ → Bool ↦ noise s ω i * noise s ω j) =
        fun _ ↦ scale i * scale j := by
      ext ω
      simp only [noise, stepMap, Nat.succ_ne_zero, ↓reduceIte]
      calc (rademacherSign (ω (s + 1)) * scale i) * (rademacherSign (ω (s + 1)) * scale j)
          = (rademacherSign (ω (s + 1)) * rademacherSign (ω (s + 1))) * (scale i * scale j) := by
            ring
        _ = scale i * scale j := by rw [rademacherSign_sq, one_mul]
    refine ⟨by rw [hconst]; exact integrable_const _, ?_⟩
    rw [noiseCov_apply, hconst, integral_const, probReal_univ, one_smul]
  have hAniso : IsAnisotropicNoise μP H (Real.sqrt 2) noise := by
    rw [isAnisotropicNoise_iff]
    refine ⟨fun s i j ↦ (hcov_entry s i j).1, fun s ↦ ?_⟩
    let v : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 2 else -1
    have hdiff : (Real.sqrt 2) ^ 2 • H - noiseCov μP (noise s) = Matrix.vecMulVec v (star v) := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsq2, (hcov_entry s _ _).2,
        Matrix.vecMulVec_apply, star_trivial, H, sgdHardHessian_def]
      fin_cases i <;> fin_cases j <;> simp [scale, v] <;> norm_num
    rw [hdiff]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hw₀_lp : MemLp w₀ 2 μP := by
    have hmeas : Measurable w₀ := hmeas_step 0 |>.comp (measurable_pi_apply 0)
    refine MemLp.of_bound hmeas.aestronglyMeasurable 3 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    cases h0 : ω 0 <;> fin_cases j <;> simp [w₀, stepMap, h0]; norm_num
  have hopt_eq : quadOptimum H b = fun _ ↦ 1 := by
    have hmul : H *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = b := by
      ext j; fin_cases j <;> simp [H, b, sgdHardHessian_def, Matrix.mulVec_diagonal]
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
    rw [quadOptimum_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet,
      Matrix.one_mulVec]
  have hf0_pos : 0 < ∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP := by
    have hm0 : Measurable (fun ω : ℕ → Bool ↦ ω 0) := measurable_pi_apply 0
    let ψ : Bool → ℝ := fun z ↦
      quadObj H b (stepMap 0 z) - quadObj H b (quadOptimum H b)
    have hψ_meas : Measurable ψ := measurable_of_finite ψ
    have hmap0 : μP.map (fun ω : ℕ → Bool ↦ ω 0) = rademacherCoinMeasure :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ rademacherCoinMeasure) 0
    have hint_map := integral_map (μ := μP) hm0.aemeasurable hψ_meas.aestronglyMeasurable
    rw [hmap0] at hint_map
    change 0 < ∫ ω, ψ (ω 0) ∂μP
    rw [← hint_map, rademacherCoinMeasure, integral_bernoulliMeasure]
    have hψ_eval : ∀ z, ψ z = quadObj H b (stepMap 0 z) - quadObj H b (fun _ ↦ 1) := fun z ↦ by
      simp only [ψ, hopt_eq]
    simp_rw [hψ_eval]
    simp only [quadObj_def, H, b, stepMap, ↓reduceIte, sgdHardHessian_def, dotProduct,
      Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, one_ne_zero,
      smul_eq_mul]
    norm_num
  have hconv := shb_simplified_main_bound μP hH b hκ rfl hC1 hCT hTeq hKeq hTreq
    (by omega : 1 ≤ 2) noise w₀ hIndep hUnbiased hAniso hw₀_lp hw₀_indep
  refine ⟨ℕ → Bool, inferInstance, μP, inferInstance, H, hH, b, n, K, T, C, noise, w₀,
    hκ_eq, hb_ne, hT100, hn1, hK1, hTeq, hC_mem, hIndep, hUnbiased, hAniso, ?_, ?_,
    hw₀_lp, hw₀_indep, hf0_pos, by simpa using hconv⟩
  · exact (hcov_entry 0 0 0).2.trans (by norm_num [scale])
  · exact (hcov_entry 0 1 1).2.trans (by norm_num [scale])

/-- Sample-oracle joint witness instantiating `sampleShbIter` and `sampleGradNoise` on the
concrete `2 × 2` anisotropic Rademacher model from `shb_main_theorem_joint_witness`
(`H_xi ≡ H`, `b_xi s ω = b + noise s ω`). -/
theorem shb_main_theorem_joint_witness_sample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μP : Measure Ω) (_ : IsProbabilityMeasure μP)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) (b : Fin 2 → ℝ)
      (H_xi : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ) (b_xi : ℕ → Ω → Fin 2 → ℝ)
      (n K T : ℕ) (C : ℝ) (w₀ : Ω → Fin 2 → ℝ),
      let β : ℝ := (1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2
      let η : ℕ → ℝ := stepDecayLr (maxEigenvalue hH.isHermitian) C K
      let traj : ℕ → Ω → Fin 2 → ℝ := sampleShbIter H_xi b_xi η β 2 w₀ (fun _ ↦ 0)
      let noise : ℕ → Ω → Fin 2 → ℝ := sampleGradNoise H b H_xi b_xi 2 traj
      condNum hH.isHermitian = 4 ∧ b ≠ 0 ∧
      100 ≤ T ∧ 1 ≤ n ∧ 1 ≤ K ∧ T = n * K ∧ C ∈ Set.Icc (2 : ℝ) 4 ∧
      IsPairwiseIndepNoise μP noise ∧ IsUnbiasedNoise μP noise ∧
      IsAnisotropicNoise μP H (Real.sqrt 2) noise ∧
      MemLp w₀ 2 μP ∧ (∀ s, IndepFun w₀ (noise s) μP) ∧
      0 < (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) ∧
      (∫ ω, (quadObj H b (traj T ω) - quadObj H b (quadOptimum H b)) ∂μP) ≤
        (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μP) *
          Real.exp (-((T : ℝ) / (Real.sqrt (condNum hH.isHermitian) *
            Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian))))) +
        (4096 * C ^ 2 * 2 * (Real.sqrt 2) ^ 2 / (2 * (T : ℝ))) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) ^ 2 *
          Real.logb C ((T : ℝ) * Real.sqrt (condNum hH.isHermitian)) ^ 2 := by
  obtain ⟨Ω, mΩ, μP, hμP, H, hH, b, n, K, T, C, noise, w₀,
    hκ, hb, hT100, hn1, hK1, hTeq, hC, hIndep, hUnb, hAniso, _, _, hw₀, hw₀_ind, hf0, hbound⟩ :=
    shb_main_theorem_joint_witness
  let H_xi : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ H
  let b_xi : ℕ → Ω → Fin 2 → ℝ := fun s ω ↦ b + noise s ω
  let β : ℝ := (1 - 1 / Real.sqrt (condNum hH.isHermitian)) ^ 2
  let η : ℕ → ℝ := stepDecayLr (maxEigenvalue hH.isHermitian) C K
  let traj : ℕ → Ω → Fin 2 → ℝ := sampleShbIter H_xi b_xi η β 2 w₀ (fun _ ↦ 0)
  have hnoise_eq : sampleGradNoise H b H_xi b_xi 2 traj = noise := by
    ext s ω j
    simp [sampleGradNoise_def, quadGrad_apply, sampleQuadGrad_apply, H_xi, b_xi]
  have htraj_eq : ∀ ω, traj T ω = shbIter H b η β 2 noise w₀ (fun _ ↦ 0) T ω := fun ω ↦
    sampleShbIter_additive_eq_shbIter H b η β (by omega) noise w₀ (fun _ ↦ 0) T ω
  refine ⟨Ω, mΩ, μP, hμP, H, hH, b, H_xi, b_xi, n, K, T, C, w₀,
    hκ, hb, hT100, hn1, hK1, hTeq, hC, ?_, ?_, ?_, hw₀, ?_, hf0, ?_⟩
  · rw [hnoise_eq]; exact hIndep
  · rw [hnoise_eq]; exact hUnb
  · rw [hnoise_eq]; exact hAniso
  · intro s; rw [hnoise_eq]; exact hw₀_ind s
  · dsimp only [traj, η, β] at htraj_eq
    simp_rw [htraj_eq]
    exact hbound

end Papers.arxiv_2312_14567
