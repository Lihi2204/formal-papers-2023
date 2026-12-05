module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Shuai Ma, "Global Algorithms for
   Mean-Variance Optimization in Markov Decision Processes", arXiv:2302.13710 (v1),
   https://arxiv.org/abs/2302.13710. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13710.Sensitivity
public import Papers.arxiv_2302_13710.PolicyDominance

/-!
# Pure-Variance Sensitivity, General `(β, w)` Fixed Points, and Sharpness Witnesses
(Xia–Ma, arXiv:2302.13710)

Formalization of the periodic unichain time-marginal counterexample, the `β = 0` fixed-point
sharpness witness, and the Remark 4 extension of parametric LP sensitivity, piecewise quadratic
value curves, and finite-step fixed-point convergence to general `(β, w)` weighting and pure
steady-state variance minimization (`β = 1, w = 0`) in Li Xia and Shuai Ma, *"Global Algorithms for
Mean-Variance Optimization in Markov Decision Processes"* (`arXiv:2302.13710`,
`Global_MV_MDP_v12.tex`, lines 242–251, 635–645, 944–954).

## Main declarations and source correspondence (`Global_MV_MDP_v12.tex`)

* **Periodic unichain time-marginal counterexample (`\label{section_model}`, lines 242–251):**
  `Papers.arxiv_2302_13710.periodicUnichainMDP`,
  `Papers.arxiv_2302_13710.periodicUnichainReward`,
  `Papers.arxiv_2302_13710.isMDPTransitionKernel_periodicUnichainMDP`,
  `Papers.arxiv_2302_13710.isUnichainMDP_periodicUnichainMDP`,
  `Papers.arxiv_2302_13710.not_tendsto_timeMarginal_periodicUnichainMDP`.
* **Sharpness of `0 < β` in `\label{eq_fixedpoint}` (lines 635–645):**
  `Papers.arxiv_2302_13710.posMvMDP_beta_zero_fixedPoint_sharpness`,
  `Papers.arxiv_2302_13710.eq_mvMean_of_isLocalMin_mvPseudoGenOptVal`.
* **General `(β, w)` sensitivity and fixed-point convergence (`Remark 4`, lines 944–954):**
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoGenOptVal_ereal`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoGenOptVal_Icc`,
  `Papers.arxiv_2302_13710.continuous_mvPseudoGenOptVal`,
  `Papers.arxiv_2302_13710.convexOn_mvPseudoGenOptVal_Icc_piece`,
  `Papers.arxiv_2302_13710.concaveOn_mvPseudoGenOptVal_sub_sq`,
  `Papers.arxiv_2302_13710.mvPseudoGenFixedPointStep`,
  `Papers.arxiv_2302_13710.mvPseudoGenFixedPointSeq`,
  `Papers.arxiv_2302_13710.antitone_mvGenObj_fixedPointSeq`,
  `Papers.arxiv_2302_13710.antitone_mvPseudoGenOptVal_fixedPointSeq`,
  `Papers.arxiv_2302_13710.mvPseudoGenOptVal_fixedPointSeq_succ_lt`,
  `Papers.arxiv_2302_13710.exists_mvPseudoGenFixedPointSeq_fixed_le_card_image`.
* **Pure-variance (`β = 1, w = 0`) specializations (`Remark 4`, lines 944–954):**
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvVar_Icc`,
  `Papers.arxiv_2302_13710.continuous_mvVarPseudoOptVal`,
  `Papers.arxiv_2302_13710.concaveOn_mvVarPseudoOptVal_sub_sq`,
  `Papers.arxiv_2302_13710.exists_mvVarFixedPointSeq_fixed_le_card_image`.

## Scope and hypothesis notes

* **Periodic unichain time-marginals (lines 242–251):** `periodicUnichainMDP` is a `[Nontrivial]`
  two-state unichain MDP of period `2`; from Dirac state `0`, Cesàro averages converge to
  `(1/2, 1/4)`, whereas raw time-marginal expectations oscillate (`1, 0, 1, 0, ...`) and
  time-marginal variances vanish identically.
* **Strict positivity `0 < β` at fixed points (lines 635–645):** at `β = 0`,
  `mvPseudoOptVal hU 0 posMvReward` is constant in `y`, so `0` is a global minimizer even though
  no deterministic policy has mean `0`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13710

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Matrix Topology

/-! ### 1. Periodic Unichain Time-Marginal Counterexample -/

section PeriodicUnichainCounterexample

/-- Two-state deterministic swap transition kernel on `Fin 2 × Bool` (`0 ↔ 1` under every action):
unichain with stationary distribution `(1 / 2, 1 / 2)` and period `2`. -/
def periodicUnichainMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun s _ s' ↦ if s ≠ s' then 1 else 0

lemma periodicUnichainMDP_def :
    periodicUnichainMDP = fun s _ s' ↦ if s ≠ s' then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma periodicUnichainMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    periodicUnichainMDP s a s' = if s ≠ s' then 1 else 0 := rfl

/-- State indicator reward on `Fin 2 × Bool` taking value `1` at state `0` and `0` at state `1`.
-/
def periodicUnichainReward : Fin 2 → Bool → ℝ :=
  fun s _ ↦ if s = 0 then 1 else 0

lemma periodicUnichainReward_def :
    periodicUnichainReward = fun s _ ↦ if s = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma periodicUnichainReward_apply (s : Fin 2) (a : Bool) :
    periodicUnichainReward s a = if s = 0 then 1 else 0 := rfl

/-- `periodicUnichainMDP` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_periodicUnichainMDP :
    IsMDPTransitionKernel periodicUnichainMDP := by
  rw [isMDPTransitionKernel_iff]
  exact fun a ↦
    ⟨fun s s' ↦ by fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [periodicUnichainMDP],
      fun s ↦ by
        fin_cases s <;> cases a <;> norm_num [periodicUnichainMDP, Fin.sum_univ_two]⟩

/-- `periodicUnichainMDP` is a `[Nontrivial]` unichain MDP. -/
theorem isUnichainMDP_periodicUnichainMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ IsUnichainMDP periodicUnichainMDP := by
  refine ⟨inferInstance, inferInstance, isMDPTransitionKernel_periodicUnichainMDP, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix
    isMDPTransitionKernel_periodicUnichainMDP (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun x ↦ ?_⟩
  fin_cases x
  · exact ⟨0, by simp⟩
  · exact ⟨1, by rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]; norm_num⟩

private lemma periodicUnichainMDP_stationary (d : Fin 2 → Bool) :
    let hPd := isUnichainMDP_periodicUnichainMDP.2.2.isUnichain_deterministic d
    policyStationary hPd = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  dsimp only
  let hPd := isUnichainMDP_periodicUnichainMDP.2.2.isUnichain_deterministic d
  let ν : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hprob : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure
      (mdpPolicyTransitionMatrix periodicUnichainMDP (deterministicPolicyMatrix d)) ν := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    fin_cases j <;> norm_num [ν, Fin.sum_univ_two,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  exact (eq_policyStationary hPd hprob hstat).symm

private lemma periodicUnichainMDP_det_pow_two_mul (d : Fin 2 → Bool) (k : ℕ) :
    (mdpPolicyTransitionMatrix periodicUnichainMDP (deterministicPolicyMatrix d)) ^ (2 * k) =
      1 := by
  have hsq : (mdpPolicyTransitionMatrix periodicUnichainMDP (deterministicPolicyMatrix d)) ^ 2 =
      1 := by
    rw [sq]; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  rw [pow_mul, hsq, one_pow]

/-- **Periodic unichain time-marginal counterexample (`Global_MV_MDP_v12.tex:242-251`):**
on `periodicUnichainMDP` with `periodicUnichainReward` and `d ≡ false`, the steady-state mean is
`1 / 2` and steady-state variance is `1 / 4`, yet starting from the Dirac distribution `ν₀` at
state `0`, neither the time-marginal expectation nor the time-marginal variance converges as
`t → ∞`. -/
theorem not_tendsto_timeMarginal_periodicUnichainMDP :
    let hU := isUnichainMDP_periodicUnichainMDP.2.2
    let d : Fin 2 → Bool := fun _ ↦ false
    let ν₀ : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
    IsProbDist ν₀ ∧
      mvMean hU periodicUnichainReward d = 1 / 2 ∧
      mvVar hU periodicUnichainReward d = 1 / 4 ∧
      ¬ Tendsto (fun t : ℕ ↦
          (ν₀ ᵥ* (mdpPolicyTransitionMatrix periodicUnichainMDP
            (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ
            fun j ↦ periodicUnichainReward j (d j))
        atTop (𝓝 (mvMean hU periodicUnichainReward d)) ∧
      ¬ Tendsto (fun t : ℕ ↦ ∑ j : Fin 2,
          (ν₀ ᵥ* (mdpPolicyTransitionMatrix periodicUnichainMDP
            (deterministicPolicyMatrix d)) ^ t) j *
            (periodicUnichainReward j (d j) -
              (ν₀ ᵥ* (mdpPolicyTransitionMatrix periodicUnichainMDP
                (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ
                fun j ↦ periodicUnichainReward j (d j)) ^ 2)
        atTop (𝓝 (mvVar hU periodicUnichainReward d)) := by
  dsimp only
  let hU := isUnichainMDP_periodicUnichainMDP.2.2
  let d : Fin 2 → Bool := fun _ ↦ false
  let ν₀ : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  let Pt : ℕ → Fin 2 → ℝ := fun t ↦
    ν₀ ᵥ* (mdpPolicyTransitionMatrix periodicUnichainMDP (deterministicPolicyMatrix d)) ^ t
  have hprob : IsProbDist ν₀ :=
    isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num [ν₀],
      by norm_num [ν₀, Fin.sum_univ_two]⟩
  have hmean : mvMean hU periodicUnichainReward d = 1 / 2 := by
    rw [mvMean_eq_sum, periodicUnichainMDP_stationary]; norm_num [Fin.sum_univ_two]
  have hvar : mvVar hU periodicUnichainReward d = 1 / 4 := by
    rw [mvVar_eq_sum, periodicUnichainMDP_stationary, hmean]; norm_num [Fin.sum_univ_two]
  have heven (k : ℕ) : Pt (2 * k) = ν₀ := by
    dsimp only [Pt]; rw [periodicUnichainMDP_det_pow_two_mul, Matrix.vecMul_one]
  have heven_mean (k : ℕ) :
      Pt (2 * k) ⬝ᵥ (fun j ↦ periodicUnichainReward j (d j)) = 1 := by
    rw [heven]; norm_num [dotProduct, Fin.sum_univ_two, ν₀]
  have heven_var (k : ℕ) :
      (∑ j : Fin 2, Pt (2 * k) j *
        (periodicUnichainReward j (d j) -
          Pt (2 * k) ⬝ᵥ fun j ↦ periodicUnichainReward j (d j)) ^ 2) = 0 := by
    rw [heven]; norm_num [dotProduct, Fin.sum_univ_two, ν₀]
  refine ⟨hprob, hmean, hvar, fun htend ↦ ?_, fun htend ↦ ?_⟩
  · rw [hmean] at htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend (Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)))
    have hball := hN (2 * N) (by omega)
    dsimp only at hball
    change |Pt (2 * N) ⬝ᵥ (fun j ↦ periodicUnichainReward j (d j)) - 1 / 2| < 1 / 4 at hball
    rw [heven_mean] at hball; norm_num at hball
  · rw [hvar] at htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend (Metric.ball_mem_nhds (1 / 4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)))
    have hball := hN (2 * N) (by omega)
    dsimp only at hball
    change |(∑ j : Fin 2, Pt (2 * N) j * (periodicUnichainReward j (d j) -
      Pt (2 * N) ⬝ᵥ fun j ↦ periodicUnichainReward j (d j)) ^ 2) - 1 / 4| < 1 / 8 at hball
    rw [heven_var] at hball; norm_num at hball

end PeriodicUnichainCounterexample

/-! ### 2. Sharpness of `0 < β` in Fixed-Point Equation -/

section BetaZeroFixedPointSharpness

private lemma posMvMDP_stationary (d : Fin 2 → Bool) :
    let hPd := isUnichainMDP_posMvMDP.2.2.isUnichain_deterministic d
    policyStationary hPd =
      if d 1 then (if d 0 then (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        else (fun s : Fin 2 ↦ if s = 0 then (1 / 3 : ℝ) else 2 / 3))
      else (fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0) := by
  dsimp only
  let hPd := isUnichainMDP_posMvMDP.2.2.isUnichain_deterministic d
  let ν : Fin 2 → ℝ :=
    if d 1 then (if d 0 then (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      else (fun s : Fin 2 ↦ if s = 0 then (1 / 3 : ℝ) else 2 / 3))
    else (fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0)
  have hprob : IsProbDist ν := by
    rw [isProbDist_iff]
    cases hd0 : d 0 <;> cases hd1 : d 1 <;>
      exact ⟨fun s ↦ by fin_cases s <;> norm_num [ν, hd0, hd1],
        by norm_num [ν, hd0, hd1, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure
      (mdpPolicyTransitionMatrix posMvMDP (deterministicPolicyMatrix d)) ν := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    cases hd0 : d 0 <;> cases hd1 : d 1 <;> fin_cases j <;>
      norm_num [ν, Fin.sum_univ_two, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
        posMvMDP_apply, hd0, hd1]
  exact (eq_policyStationary hPd hprob hstat).symm

/-- **Sharpness of `0 < β` in `\label{eq_fixedpoint}` (`Global_MV_MDP_v12.tex:635-645`):**
on `posMvMDP` with `posMvReward` at `β = 0`, `mvPseudoOptVal` is constant in `y`, so `0` is a
global minimizer on `Set.univ` even though no deterministic policy `d : Fin 2 → Bool` satisfies
`0 = mvMean hU posMvReward d`. -/
theorem posMvMDP_beta_zero_fixedPoint_sharpness :
    let hU := isUnichainMDP_posMvMDP.2.2
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      IsMinOn (mvPseudoOptVal hU 0 posMvReward) Set.univ 0 ∧
      ∀ d : Fin 2 → Bool, (0 : ℝ) ≠ mvMean hU posMvReward d := by
  dsimp only
  let hU := isUnichainMDP_posMvMDP.2.2
  have hconst (y : ℝ) : mvPseudoOptVal hU 0 posMvReward y = mvPseudoOptVal hU 0 posMvReward 0 := by
    simp_rw [mvPseudoOptVal_def, mvPseudoGenOptVal_def]
    congr 1; ext s a; simp
  refine ⟨inferInstance, inferInstance, fun y _ ↦ (hconst y).ge, fun d ↦ ?_⟩
  rw [mvMean_eq_sum, posMvMDP_stationary]
  cases hd0 : d 0 <;> cases hd1 : d 1 <;>
    norm_num [Fin.sum_univ_two, posMvReward_apply, hd0, hd1]

end BetaZeroFixedPointSharpness

/-! ### 3. General `(β, w)` Sensitivity Analysis and Local-Minimum Fixed-Point Condition -/

section GeneralSensitivity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

private lemma isDualFeasible_and_eq_mvPseudoGenOptVal {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {d : S → A}
    (hd : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
      (Function.uncurry (mvBaseCost β w r + y • mvSlopeCost β r))
      (unichainPotential (mvBaseCost β w r + y • mvSlopeCost β r)
        (hU.isUnichain_deterministic d))) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
        (Function.uncurry (mvAuxCost β w r y))
        (unichainPotential (mvAuxCost β w r y) (hU.isUnichain_deterministic d)) ∧
      mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y := by
  have haux : mvAuxCost β w r y =
      fun s a ↦ (mvBaseCost β w r + y • mvSlopeCost β r) s a + β * y ^ 2 :=
    funext fun s ↦ funext fun a ↦ mvAuxCost_eq_linear_add_const β w r y s a
  have hdual : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
      (Function.uncurry (mvAuxCost β w r y))
      (unichainPotential (mvAuxCost β w r y) (hU.isUnichain_deterministic d)) := by
    rw [isDualFeasible_iff_unichainReducedCost_nonpos, haux,
      unichainReducedCost_add_const hU.isMDPTransitionKernel _ (β * y ^ 2)
        (hU.isUnichain_deterministic d),
      ← isDualFeasible_iff_unichainReducedCost_nonpos]
    exact hd
  refine ⟨hdual, ?_⟩
  rw [mvPseudoGenObj_def, mvPseudoGenOptVal_def]
  exact policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
    (mvAuxCost β w r y) hdual

/-- **Global critical-point partition in `EReal` (general `(β, w)`):** there exists a finite
strictly increasing partition `⊥ = y₀ < y₁ < ... < y_K = ⊤` (`K ≥ 1`) in `EReal` and deterministic
policies `d : Fin K → (S → A)` covering `EReal` such that on each interval `[y_k, y_{k+1}]`,
`d k` has a dual-feasible shifted potential and attains `mvPseudoGenOptVal hU β w r z`. -/
theorem exists_critical_intervals_mvPseudoGenOptVal_ereal {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → EReal) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = ⊥ ∧
        y ⟨K, Nat.lt_succ_self K⟩ = ⊤ ∧
        StrictMono y ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.univ) ∧
        ∀ (k : Fin K) (z : ℝ), (z : EReal) ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (mvAuxCost β w r z))
              (unichainPotential (mvAuxCost β w r z) (hU.isUnichain_deterministic (d k))) ∧
            mvPseudoGenObj hU β w r (d k) z = mvPseudoGenOptVal hU β w r z := by
  obtain ⟨K, hK, y, d, hy0, hyK, hy_strict, hcov, hopt⟩ :=
    exists_critical_intervals_unichain_linear_ereal hU (mvBaseCost β w r) (mvSlopeCost β r)
  exact ⟨K, hK, y, d, hy0, hyK, hy_strict, hcov, fun k z hz ↦
    isDualFeasible_and_eq_mvPseudoGenOptVal hU β w r z (hopt k z hz).1⟩

/-- **Critical-point partition on `[mvMinReward r, mvMaxReward r]` (general `(β, w)`):**
`Set.Icc (mvMinReward r) (mvMaxReward r)` is covered by finitely many critical intervals
`[y k.castSucc, y k.succ]` (`K ≥ 1`) on each of which a fixed deterministic policy `d k` has a
dual-feasible shifted potential and attains `mvPseudoGenOptVal hU β w r y'`. -/
theorem exists_critical_intervals_mvPseudoGenOptVal_Icc {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → ℝ) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = mvMinReward r ∧
        y ⟨K, Nat.lt_succ_self K⟩ = mvMaxReward r ∧
        Monotone y ∧
        (mvMinReward r < mvMaxReward r → StrictMono y) ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) =
          Set.Icc (mvMinReward r) (mvMaxReward r)) ∧
        ∀ (k : Fin K) (y' : ℝ), y' ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (mvAuxCost β w r y'))
              (unichainPotential (mvAuxCost β w r y') (hU.isUnichain_deterministic (d k))) ∧
            mvPseudoGenObj hU β w r (d k) y' = mvPseudoGenOptVal hU β w r y' := by
  have : Nonempty S := hU.nonempty_state
  obtain ⟨K, hK, y, d, hy0, hyK, hy_mono, hy_strict, hcov, hopt⟩ :=
    exists_critical_intervals_unichain_linear_Icc hU (mvBaseCost β w r) (mvSlopeCost β r)
      (mvMinReward_le_mvMaxReward r)
  exact ⟨K, hK, y, d, hy0, hyK, hy_mono, hy_strict, hcov, fun k y' hy' ↦
    isDualFeasible_and_eq_mvPseudoGenOptVal hU β w r y' (hopt k y' hy').1⟩

/-- **Global continuity (general `(β, w)`):** `y ↦ mvPseudoGenOptVal hU β w r y` is continuous
on `ℝ`. -/
theorem continuous_mvPseudoGenOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) :
    Continuous (mvPseudoGenOptVal hU β w r) := by
  have hfn : mvPseudoGenOptVal hU β w r =
      fun y : ℝ ↦ optimalAverageCost hU (mvBaseCost β w r + y • mvSlopeCost β r) + β * y ^ 2 :=
    funext fun y ↦ by linarith [mvPseudoGenOptVal_sub_sq_eq_optimalAverageCost hU β w r y]
  rw [hfn]
  exact (continuous_optimalAverageCost_linear hU (mvBaseCost β w r) (mvSlopeCost β r)).add
    (by fun_prop)

/-- **Piecewise convexity on closed critical intervals (general `(β, w)`):** for `0 ≤ β`, on any
closed interval `Set.Icc a b` where a policy `d` attains `mvPseudoGenOptVal hU β w r`,
`mvPseudoGenOptVal hU β w r` is convex on `Set.Icc a b`. -/
theorem convexOn_mvPseudoGenOptVal_Icc_piece {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) {a b : ℝ} {d : S → A}
    (hd : ∀ y ∈ Set.Icc a b, mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y) :
    ConvexOn ℝ (Set.Icc a b) (mvPseudoGenOptVal hU β w r) := by
  refine ⟨convex_Icc a b, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have hz : s • x + t • y ∈ Set.Icc a b := convex_Icc a b hx hy hs ht hst
  have hpiece (u : ℝ) (hu : u ∈ Set.Icc a b) :
      mvPseudoGenOptVal hU β w r u = mvGenObj hU β w r d + β * (u - mvMean hU r d) ^ 2 := by
    rw [← hd u hu, mvPseudoGenObj_eq]
  rw [hpiece x hx, hpiece y hy, hpiece (s • x + t • y) hz]
  simp only [smul_eq_mul]
  have hsq : (s * x + t * y - mvMean hU r d) ^ 2 ≤
      s * (x - mvMean hU r d) ^ 2 + t * (y - mvMean hU r d) ^ 2 := by
    have hdiff : s * (x - mvMean hU r d) ^ 2 + t * (y - mvMean hU r d) ^ 2 -
        (s * x + t * y - mvMean hU r d) ^ 2 = s * t * (x - y) ^ 2 := by
      rw [show t = 1 - s by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))]
  have hmul := mul_le_mul_of_nonneg_left hsq hβ
  have hcomb : s * mvGenObj hU β w r d + t * mvGenObj hU β w r d = mvGenObj hU β w r d := by
    rw [← add_mul, hst, one_mul]
  linarith

/-- **Global concavity of the quadratic-subtracted envelope (general `(β, w)`):** the function
`y ↦ mvPseudoGenOptVal hU β w r y - β * y ^ 2` is globally concave on `ℝ`. -/
theorem concaveOn_mvPseudoGenOptVal_sub_sq {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) :
    ConcaveOn ℝ Set.univ (fun y : ℝ ↦ mvPseudoGenOptVal hU β w r y - β * y ^ 2) := by
  have hfn : (fun y : ℝ ↦ mvPseudoGenOptVal hU β w r y - β * y ^ 2) =
      fun y : ℝ ↦ optimalAverageCost hU (mvBaseCost β w r + y • mvSlopeCost β r) :=
    funext (mvPseudoGenOptVal_sub_sq_eq_optimalAverageCost hU β w r)
  rw [hfn]
  exact concaveOn_optimalAverageCost_linear hU (mvBaseCost β w r) (mvSlopeCost β r)

/-- **Fixed-point condition at local minima (general `(β, w)`):** for `0 < β`, if `yhat` is a
local minimum of `mvPseudoGenOptVal hU β w r` and `d` attains `mvPseudoGenOptVal hU β w r yhat`,
then `yhat = mvMean hU r d`. -/
theorem eq_mvMean_of_isLocalMin_mvPseudoGenOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (w : ℝ) (r : S → A → ℝ) {d : S → A} {yhat : ℝ}
    (hmin : IsLocalMin (mvPseudoGenOptVal hU β w r) yhat)
    (hd : mvPseudoGenObj hU β w r d yhat = mvPseudoGenOptVal hU β w r yhat) :
    yhat = mvMean hU r d := by
  have hq : IsLocalMin (fun y : ℝ ↦ mvGenObj hU β w r d + β * (y - mvMean hU r d) ^ 2) yhat := by
    filter_upwards [hmin] with y hy
    calc mvGenObj hU β w r d + β * (yhat - mvMean hU r d) ^ 2
        = mvPseudoGenObj hU β w r d yhat := (mvPseudoGenObj_eq hU β w r d yhat).symm
      _ = mvPseudoGenOptVal hU β w r yhat := hd
      _ ≤ mvPseudoGenOptVal hU β w r y := hy
      _ ≤ mvPseudoGenObj hU β w r d y := mvPseudoGenOptVal_le hU β w r d y
      _ = mvGenObj hU β w r d + β * (y - mvMean hU r d) ^ 2 := mvPseudoGenObj_eq hU β w r d y
  have h1 : HasDerivAt (fun y : ℝ ↦ y - mvMean hU r d) 1 yhat :=
    (hasDerivAt_id yhat).sub_const (mvMean hU r d)
  have h2 : HasDerivAt (fun y : ℝ ↦ (y - mvMean hU r d) ^ 2)
      (((2 : ℕ) : ℝ) * (yhat - mvMean hU r d) ^ (2 - 1) * 1) yhat := h1.pow 2
  have hderiv : HasDerivAt (fun y : ℝ ↦ mvGenObj hU β w r d + β * (y - mvMean hU r d) ^ 2)
      (2 * β * (yhat - mvMean hU r d)) yhat := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (h2.const_mul β).const_add (mvGenObj hU β w r d)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hq.hasDerivAt_eq_zero hderiv)).resolve_left (by linarith))

end GeneralSensitivity

/-! ### 4. General `(β, w)` Fixed-Point Iteration and Pure-Variance Specializations -/

section GeneralFixedPointAndPureVariance

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Single fixed-point update `y ↦ μ^{d̃*(y)}` driven by a deterministic optimal solver `solve`
for the general `(β, w)` auxiliary MDP. -/
noncomputable def mvPseudoGenFixedPointStep {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y : ℝ) : ℝ :=
  mvMean hU r (solve y).1

lemma mvPseudoGenFixedPointStep_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) :
    mvPseudoGenFixedPointStep hU β w r solve = fun y ↦ mvMean hU r (solve y).1 := rfl

@[simp, grind =]
lemma mvPseudoGenFixedPointStep_apply {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) (y : ℝ) :
    mvPseudoGenFixedPointStep hU β w r solve y = mvMean hU r (solve y).1 := rfl

/-- Fixed-point iteration sequence `y_{l+1} = μ^{d̃*(y_l)}` initialized at `y₀` for the general
`(β, w)` auxiliary MDP. -/
noncomputable def mvPseudoGenFixedPointSeq {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | l + 1 =>
    mvPseudoGenFixedPointStep hU β w r solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)

lemma mvPseudoGenFixedPointSeq_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) (y₀ : ℝ) :
    mvPseudoGenFixedPointSeq hU β w r solve y₀ = fun l ↦
      Nat.rec y₀ (fun _ y ↦ mvPseudoGenFixedPointStep hU β w r solve y) l := by
  funext l; induction l with
  | zero => rfl
  | succ l ih => simp only [mvPseudoGenFixedPointSeq, ih]

@[simp, grind =]
lemma mvPseudoGenFixedPointSeq_zero {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) (y₀ : ℝ) :
    mvPseudoGenFixedPointSeq hU β w r solve y₀ 0 = y₀ := rfl

@[simp, grind =]
lemma mvPseudoGenFixedPointSeq_succ {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y₀ : ℝ) (l : ℕ) :
    mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1) =
      mvPseudoGenFixedPointStep hU β w r solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l) := rfl

private lemma mvPseudoGenOptVal_fixedPointSeq_succ_le_mvGenObj {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y₀ : ℝ) (l : ℕ) :
    let y := mvPseudoGenFixedPointSeq hU β w r solve y₀
    mvPseudoGenOptVal hU β w r (y (l + 1)) ≤ mvGenObj hU β w r (solve (y l)).1 := by
  dsimp only
  calc mvPseudoGenOptVal hU β w r (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1))
      ≤ mvPseudoGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)).1
          (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1)) :=
        mvPseudoGenOptVal_le hU β w r _ _
    _ = mvGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)).1 := by
        rw [mvPseudoGenFixedPointSeq_succ, mvPseudoGenFixedPointStep_apply, mvPseudoGenObj_mvMean]

/-- Global antitone monotonicity of `l ↦ mvGenObj hU β w r (d_l)` along
`mvPseudoGenFixedPointSeq` for `0 ≤ β`. -/
theorem antitone_mvGenObj_fixedPointSeq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y₀ : ℝ) :
    Antitone
      (fun l ↦ mvGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)).1) := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hle : mvGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1))).1 ≤
      mvPseudoGenOptVal hU β w r (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1)) := by
    calc mvGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1))).1
        ≤ mvPseudoGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1))).1
            (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1)) := by
          rw [mvPseudoGenObj_eq]; exact le_add_of_nonneg_right (mul_nonneg hβ (sq_nonneg _))
      _ = mvPseudoGenOptVal hU β w r (mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1)) :=
          (solve _).2
  exact hle.trans (mvPseudoGenOptVal_fixedPointSeq_succ_le_mvGenObj hU β w r solve y₀ l)

/-- Global antitone monotonicity of `l ↦ mvPseudoGenOptVal hU β w r (y_l)` along
`mvPseudoGenFixedPointSeq` for `0 ≤ β`. -/
theorem antitone_mvPseudoGenOptVal_fixedPointSeq {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y₀ : ℝ) :
    Antitone
      (fun l ↦ mvPseudoGenOptVal hU β w r (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)) := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hle : mvGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)).1 ≤
      mvPseudoGenOptVal hU β w r (mvPseudoGenFixedPointSeq hU β w r solve y₀ l) := by
    calc mvGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)).1
        ≤ mvPseudoGenObj hU β w r (solve (mvPseudoGenFixedPointSeq hU β w r solve y₀ l)).1
            (mvPseudoGenFixedPointSeq hU β w r solve y₀ l) := by
          rw [mvPseudoGenObj_eq]; exact le_add_of_nonneg_right (mul_nonneg hβ (sq_nonneg _))
      _ = mvPseudoGenOptVal hU β w r (mvPseudoGenFixedPointSeq hU β w r solve y₀ l) := (solve _).2
  exact (mvPseudoGenOptVal_fixedPointSeq_succ_le_mvGenObj hU β w r solve y₀ l).trans hle

/-- **Strict auxiliary value descent (general `(β, w)`, `0 < β`):** whenever `y_{l+1} ≠ y_l`,
`mvPseudoGenOptVal hU β w r (y_{l+1}) < mvPseudoGenOptVal hU β w r (y_l)`. -/
theorem mvPseudoGenOptVal_fixedPointSeq_succ_lt {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y₀ : ℝ) {l : ℕ}
    (hne : mvPseudoGenFixedPointSeq hU β w r solve y₀ (l + 1) ≠
      mvPseudoGenFixedPointSeq hU β w r solve y₀ l) :
    let y := mvPseudoGenFixedPointSeq hU β w r solve y₀
    mvPseudoGenOptVal hU β w r (y (l + 1)) < mvPseudoGenOptVal hU β w r (y l) := by
  dsimp only
  let y := mvPseudoGenFixedPointSeq hU β w r solve y₀
  have h1 := mvPseudoGenOptVal_fixedPointSeq_succ_le_mvGenObj hU β w r solve y₀ l
  have hsq : 0 < β * (y l - y (l + 1)) ^ 2 :=
    mul_pos hβ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  have h2 : mvGenObj hU β w r (solve (y l)).1 < mvPseudoGenOptVal hU β w r (y l) := by
    have heq := (solve (y l)).2
    rw [mvPseudoGenObj_eq] at heq
    change mvGenObj hU β w r (solve (y l)).1 + β * (y l - y (l + 1)) ^ 2 =
      mvPseudoGenOptVal hU β w r (y l) at heq
    linarith
  exact h1.trans_lt h2

/-- **Finite-step fixed-point termination (general `(β, w)`, `0 < β`):**
`mvPseudoGenFixedPointSeq` hits a fixed point `y_{N+1} = y_N = μ^{solve(y_N)}` within at most
`|(mvMean hU r) '' univ|` iterations. -/
theorem exists_mvPseudoGenFixedPointSeq_fixed_le_card_image {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 < β) (w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (y₀ : ℝ) :
    let y := mvPseudoGenFixedPointSeq hU β w r solve y₀
    ∃ N : ℕ, N ≤ (Finset.image (mvMean hU r) Finset.univ).card ∧
      y (N + 1) = y N ∧ y N = mvMean hU r (solve (y N)).1 := by
  classical
  dsimp only
  let y := mvPseudoGenFixedPointSeq hU β w r solve y₀
  let M : Finset ℝ := Finset.image (mvMean hU r) Finset.univ
  have hmaps : ∀ k ∈ Finset.range (M.card + 1), y (k + 1) ∈ M := fun k _ ↦
    Finset.mem_image.mpr ⟨(solve (y k)).1, Finset.mem_univ _, rfl⟩
  have hcard : M.card < (Finset.range (M.card + 1)).card := by
    rw [Finset.card_range]; exact Nat.lt_succ_self M.card
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hanti := antitone_mvPseudoGenOptVal_fixedPointSeq hU hβ.le w r solve y₀
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hj_le : j ≤ M.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hi1_le : i + 1 ≤ M.card := (Nat.succ_le_of_lt hlt).trans hj_le
  have hfix : y (i + 1 + 1) = y (i + 1) := by
    by_contra hne
    have hlt_val := mvPseudoGenOptVal_fixedPointSeq_succ_lt hU hβ w r solve y₀ hne
    have hle_val := hanti (Nat.succ_le_succ (Nat.succ_le_of_lt hlt))
    have hval_eq : mvPseudoGenOptVal hU β w r (y (j + 1)) =
      mvPseudoGenOptVal hU β w r (y (i + 1)) := by rw [heq]
    linarith
  exact ⟨i + 1, hi1_le, hfix, hfix.symm.trans rfl⟩

/-- **Pure-variance critical-point partition (`β = 1, w = 0`, `Remark 4`):**
`Set.Icc (mvMinReward r) (mvMaxReward r)` is covered by finitely many critical intervals
`[y k.castSucc, y k.succ]` (`K ≥ 1`) on each of which a fixed deterministic policy `d k` has a
dual-feasible shifted potential and attains `mvPseudoGenOptVal hU 1 0 r y'`. -/
theorem exists_critical_intervals_mvVar_Icc {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → ℝ) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = mvMinReward r ∧
        y ⟨K, Nat.lt_succ_self K⟩ = mvMaxReward r ∧
        Monotone y ∧
        (mvMinReward r < mvMaxReward r → StrictMono y) ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) =
          Set.Icc (mvMinReward r) (mvMaxReward r)) ∧
        ∀ (k : Fin K) (y' : ℝ), y' ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (mvAuxCost 1 0 r y'))
              (unichainPotential (mvAuxCost 1 0 r y') (hU.isUnichain_deterministic (d k))) ∧
            mvPseudoGenObj hU 1 0 r (d k) y' = mvPseudoGenOptVal hU 1 0 r y' :=
  exists_critical_intervals_mvPseudoGenOptVal_Icc hU 1 0 r

/-- **Pure-variance pseudo-value continuity (`β = 1, w = 0`, `Remark 4`):**
`y ↦ mvPseudoGenOptVal hU 1 0 r y` is globally continuous on `ℝ`. -/
theorem continuous_mvVarPseudoOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) :
    Continuous (mvPseudoGenOptVal hU 1 0 r) :=
  continuous_mvPseudoGenOptVal hU 1 0 r

/-- **Pure-variance quadratic-subtracted concavity (`β = 1, w = 0`, `Remark 4`):**
`y ↦ mvPseudoGenOptVal hU 1 0 r y - y ^ 2` is globally concave on `ℝ`. -/
theorem concaveOn_mvVarPseudoOptVal_sub_sq {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) :
    ConcaveOn ℝ Set.univ (fun y : ℝ ↦ mvPseudoGenOptVal hU 1 0 r y - y ^ 2) := by
  simpa only [one_mul] using concaveOn_mvPseudoGenOptVal_sub_sq hU 1 0 r

/-- **Pure-variance finite-step fixed-point termination (`β = 1, w = 0`, `Remark 4`):**
`mvPseudoGenFixedPointSeq hU 1 0 r solve y₀` reaches a fixed point within at most
`|(mvMean hU r) '' univ|` iterations. -/
theorem exists_mvVarFixedPointSeq_fixed_le_card_image {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU 1 0 r d y = mvPseudoGenOptVal hU 1 0 r y})
    (y₀ : ℝ) :
    let y := mvPseudoGenFixedPointSeq hU 1 0 r solve y₀
    ∃ N : ℕ, N ≤ (Finset.image (mvMean hU r) Finset.univ).card ∧
      y (N + 1) = y N ∧ y N = mvMean hU r (solve (y N)).1 :=
  exists_mvPseudoGenFixedPointSeq_fixed_le_card_image hU zero_lt_one 0 r solve y₀

end GeneralFixedPointAndPureVariance

end Papers.arxiv_2302_13710
