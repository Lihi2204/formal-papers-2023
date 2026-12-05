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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainLP
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Global Mean-Variance Optimization in Markov Decision Processes (Xia–Ma, arXiv:2302.13710)

Formalization of the problem formulation, steady-state mean-variance foundations, pseudo
mean/variance decomposition, Rockafellar–Uryasev conditional-value-at-risk analogy, and bilevel
MDP equivalence (Sections 2–3 up to Lemma 1, Remarks 1 & 4) of Li Xia and Shuai Ma,
*"Global Algorithms for Mean-Variance Optimization in Markov Decision Processes"*
(`arXiv:2302.13710`, `Global_MV_MDP_v12.tex`), together with
augmented occupancy linear-programming equivalence via
`ProbabilityTheory.unichainOccupancyLPMatrix`.

## Main declarations

* **Steady-state mean, variance, and ergodic limits**:
  `Papers.arxiv_2302_13710.mvStochMean`, `Papers.arxiv_2302_13710.mvStochVar`,
  `Papers.arxiv_2302_13710.mvStochVar_nonneg`, `Papers.arxiv_2302_13710.mvMean`,
  `Papers.arxiv_2302_13710.mvVar`, `Papers.arxiv_2302_13710.mvVar_nonneg`,
  `Papers.arxiv_2302_13710.tendsto_cesaro_mvMean`,
  `Papers.arxiv_2302_13710.tendsto_cesaro_mvVar`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvMean_of_isAperiodic_on_closedClass`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvMean_of_isAperiodic`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvVar_of_isAperiodic_on_closedClass`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvVar_of_isAperiodic`.
* **Combined mean-variance objective, `(β, w)` parameterization, and Pareto efficiency**:
  `Papers.arxiv_2302_13710.mvStochGenObj`, `Papers.arxiv_2302_13710.mvStochObj`,
  `Papers.arxiv_2302_13710.mvGenObj`, `Papers.arxiv_2302_13710.mvObj`,
  `Papers.arxiv_2302_13710.mvGenOptVal`, `Papers.arxiv_2302_13710.mvOptVal`,
  `Papers.arxiv_2302_13710.isLeast_mvGenObj`, `Papers.arxiv_2302_13710.isLeast_mvObj`,
  `Papers.arxiv_2302_13710.isParetoEfficient_of_mvObj_eq_mvOptVal`,
  `Papers.arxiv_2302_13710.mvMean_sub_mul_mvVar_le_of_mvObj_eq_mvOptVal`.
* **Pseudo variance, empirical reward distribution, and Rockafellar–Uryasev correspondence**:
  `Papers.arxiv_2302_13710.mvStochPseudoVar`, `Papers.arxiv_2302_13710.mvPseudoVar`,
  `Papers.arxiv_2302_13710.mvStochPseudoVar_sub_mvStochVar`,
  `Papers.arxiv_2302_13710.mvPseudoVar_sub_mvVar`,
  `Papers.arxiv_2302_13710.isLeast_range_mvPseudoVar`,
  `Papers.arxiv_2302_13710.mvRewardMeasure`,
  `Papers.arxiv_2302_13710.isProbabilityMeasure_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.memLp_id_two_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.integrable_id_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.integral_id_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.integral_sub_sq_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.variance_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.isLeast_range_rockafellarUryasevObj_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.isMinOn_rockafellarUryasevObj_valueAtRisk_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.convexOn_rockafellarUryasevObj_mvRewardMeasure`.
* **Auxiliary MDP `M(y)`, bilevel equivalence, `[rMin, rMax]`, LP occupancy flow, and Remark 4**:
  `Papers.arxiv_2302_13710.mvAuxCost`, `Papers.arxiv_2302_13710.mvStochPseudoGenObj`,
  `Papers.arxiv_2302_13710.mvStochPseudoObj`, `Papers.arxiv_2302_13710.mvPseudoGenObj`,
  `Papers.arxiv_2302_13710.mvPseudoObj`, `Papers.arxiv_2302_13710.mvPseudoGenOptVal`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal`, `Papers.arxiv_2302_13710.mvMinReward`,
  `Papers.arxiv_2302_13710.mvMaxReward`, `Papers.arxiv_2302_13710.mvMean_mem_Icc`,
  `Papers.arxiv_2302_13710.isLeast_range_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.isLeast_image_mvPseudoOptVal_Icc`,
  `Papers.arxiv_2302_13710.isLeast_image_mvPseudoOptVal_meanRange`,
  `Papers.arxiv_2302_13710.bilevel_minimizer_spec`,
  `Papers.arxiv_2302_13710.isLeast_mvStochObj_of_nonneg`,
  `Papers.arxiv_2302_13710.isLeast_mvObj_unichainOccupancyLP`,
  `Papers.arxiv_2302_13710.mvOptVal_eq_sInf_unichainOccupancyLP`,
  `Papers.arxiv_2302_13710.mvGenOptVal_zero_right_eq_inf_pseudo`,
  `Papers.arxiv_2302_13710.isLeast_mvStochVar`.
* **Concrete `[Nontrivial]` `Fin 2 × Bool` witnesses**:
  `Papers.arxiv_2302_13710.posMvMDP`, `Papers.arxiv_2302_13710.posMvReward`,
  `Papers.arxiv_2302_13710.isUnichainMDP_posMvMDP`, `Papers.arxiv_2302_13710.posMvMDP_witness`,
  `Papers.arxiv_2302_13710.negMvMDP`, `Papers.arxiv_2302_13710.negMvReward`,
  `Papers.arxiv_2302_13710.isUnichainMDP_negMvMDP`,
  `Papers.arxiv_2302_13710.not_bddBelow_range_mvPseudoOptVal_of_neg`,
  `Papers.arxiv_2302_13710.negMvMDP_sharpness_witness`.

## Source correspondence

Corresponds to `Global_MV_MDP_v12.tex`:

* `\label{section_model}` (lines 187–252, Eqs. (1)–(2)):
  `Papers.arxiv_2302_13710.mvStochMean`, `Papers.arxiv_2302_13710.mvStochVar`,
  `Papers.arxiv_2302_13710.mvMean`, `Papers.arxiv_2302_13710.mvVar`,
  `Papers.arxiv_2302_13710.tendsto_cesaro_mvMean`,
  `Papers.arxiv_2302_13710.tendsto_cesaro_mvVar`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvMean_of_isAperiodic_on_closedClass`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvMean_of_isAperiodic`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvVar_of_isAperiodic_on_closedClass`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvVar_of_isAperiodic`.
* `\label{eq_eta}` and `\label{eq_problem_origin}` (lines 254–285):
  `Papers.arxiv_2302_13710.mvStochGenObj`, `Papers.arxiv_2302_13710.mvStochObj`,
  `Papers.arxiv_2302_13710.mvGenObj`, `Papers.arxiv_2302_13710.mvObj`,
  `Papers.arxiv_2302_13710.mvGenOptVal`, `Papers.arxiv_2302_13710.mvOptVal`,
  `Papers.arxiv_2302_13710.isParetoEfficient_of_mvObj_eq_mvOptVal`,
  `Papers.arxiv_2302_13710.mvMean_sub_mul_mvVar_le_of_mvObj_eq_mvOptVal`.
* `\label{eq_psuvar}`, `\label{eq_psuvarmin}` (lines 319–347):
  `Papers.arxiv_2302_13710.mvStochPseudoVar`, `Papers.arxiv_2302_13710.mvPseudoVar`,
  `Papers.arxiv_2302_13710.mvStochPseudoVar_sub_mvStochVar`,
  `Papers.arxiv_2302_13710.mvPseudoVar_sub_mvVar`,
  `Papers.arxiv_2302_13710.isLeast_range_mvPseudoVar`.
* `Remark 1` (lines 349–358):
  `Papers.arxiv_2302_13710.mvRewardMeasure`,
  `Papers.arxiv_2302_13710.integral_id_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.integral_sub_sq_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.variance_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.isLeast_range_rockafellarUryasevObj_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.isMinOn_rockafellarUryasevObj_valueAtRisk_mvRewardMeasure`,
  `Papers.arxiv_2302_13710.convexOn_rockafellarUryasevObj_mvRewardMeasure`.
* `\label{lemma1}`, `\label{eq_auxiMDP}`
  (lines 360–448):
  `Papers.arxiv_2302_13710.mvAuxCost`, `Papers.arxiv_2302_13710.mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.mvMinReward`, `Papers.arxiv_2302_13710.mvMaxReward`,
  `Papers.arxiv_2302_13710.mvMean_mem_Icc`,
  `Papers.arxiv_2302_13710.isLeast_range_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.isLeast_image_mvPseudoOptVal_Icc`,
  `Papers.arxiv_2302_13710.isLeast_image_mvPseudoOptVal_meanRange`,
  `Papers.arxiv_2302_13710.bilevel_minimizer_spec`,
  `Papers.arxiv_2302_13710.isLeast_mvStochObj_of_nonneg`,
  `Papers.arxiv_2302_13710.isLeast_mvObj_unichainOccupancyLP`.
* `Remark 4` (lines 944–954):
  `Papers.arxiv_2302_13710.mvGenObj_zero_right`,
  `Papers.arxiv_2302_13710.mvGenOptVal_zero_right_eq_inf_pseudo`,
  `Papers.arxiv_2302_13710.isLeast_mvStochVar`.

## Scope and hypothesis notes

* **Aperiodicity for time-marginal limits (lines 242–251):** Cesàro limits hold for every finite
  unichain Markov chain, whereas non-Cesàro time-marginal limits require aperiodicity on the
  unique closed communicating class (lines 242–251 comment out
  `%ergodic (irreducible and aperiodic)`). We formalize both unconditional Cesàro limits and
  time-marginal limits under explicit closed-class or global aperiodicity.
* **Discrete CVaR convention in Remark 1 (lines 349–358):** Naive conditional-expectation CVaR
  requires atomlessness at $F_X^{-1}(\alpha)$; using the canonical quantile-integral
  `ProbabilityTheory.expectedShortfall`, the Rockafellar–Uryasev variational formula holds
  unconditionally for the finite discrete stationary reward law `mvRewardMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13710

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ProbabilityTheory Topology

/-! ### 1. Steady-State Mean, Variance, and Ergodic Limits -/

section MeanAndVarianceDefs

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Steady-state average reward `μ^π` under a unichain stationary policy `π`. -/
noncomputable def mvStochMean {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  policyAverageCost r hPπ

lemma mvStochMean_def {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochMean r hPπ = policyAverageCost r hPπ := rfl

/-- Occupancy dot-product representation of `Papers.arxiv_2302_13710.mvStochMean`. -/
theorem mvStochMean_eq_dotProduct_occupancy {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochMean r hPπ = Function.uncurry r ⬝ᵥ policyStateActionOccupancy hPπ :=
  (dotProduct_policyStateActionOccupancy r hPπ).symm

/-- State-action occupancy sum representation of `Papers.arxiv_2302_13710.mvStochMean`. -/
theorem mvStochMean_eq_sum {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochMean r hPπ = ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) * r s a := by
  rw [mvStochMean_eq_dotProduct_occupancy, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [Function.uncurry_apply_pair, mul_comm]

/-- Steady-state variance `σ^π` of one-step rewards under a unichain stationary policy `π`. -/
noncomputable def mvStochVar {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  policyAverageCost (fun s a ↦ (r s a - mvStochMean r hPπ) ^ 2) hPπ

lemma mvStochVar_def {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochVar r hPπ = policyAverageCost (fun s a ↦ (r s a - mvStochMean r hPπ) ^ 2) hPπ := rfl

/-- Occupancy dot-product representation of `Papers.arxiv_2302_13710.mvStochVar`. -/
theorem mvStochVar_eq_dotProduct_occupancy {P : S → A → S → ℝ} (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochVar r hPπ =
      (fun sa : S × A ↦ (r sa.1 sa.2 - mvStochMean r hPπ) ^ 2) ⬝ᵥ
        policyStateActionOccupancy hPπ := by
  rw [mvStochVar_def, ← dotProduct_policyStateActionOccupancy]; rfl

/-- State-action occupancy sum representation of `Papers.arxiv_2302_13710.mvStochVar`. -/
theorem mvStochVar_eq_sum {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochVar r hPπ =
      ∑ s : S, ∑ a : A,
        policyStateActionOccupancy hPπ (s, a) * (r s a - mvStochMean r hPπ) ^ 2 := by
  rw [mvStochVar_eq_dotProduct_occupancy, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Nonnegativity of `mvStochVar r hPπ` for any row-stochastic policy `π`. -/
theorem mvStochVar_nonneg {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    0 ≤ mvStochVar r hPπ := by
  rw [mvStochVar_eq_sum]
  refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
  rw [policyStateActionOccupancy_apply]
  exact mul_nonneg (mul_nonneg ((isProbDist_policyStationary hPπ).nonneg s) (hπ.nonneg s a))
    (sq_nonneg _)

/-- Steady-state average reward `μ^d` under a deterministic stationary policy `d`. -/
noncomputable def mvMean {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) : ℝ :=
  mvStochMean r (hU.isUnichain_deterministic d)

lemma mvMean_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    mvMean hU r d = mvStochMean r (hU.isUnichain_deterministic d) := rfl

/-- Stationary state-sum formula `μ^d = ∑ s, π^d(s) * r(s, d(s))`. -/
theorem mvMean_eq_sum {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    mvMean hU r d = ∑ s : S, policyStationary (hU.isUnichain_deterministic d) s * r s (d s) :=
  policyAverageCost_deterministic r (hU.isUnichain_deterministic d)

/-- Steady-state variance `σ^d` under a deterministic stationary policy `d`. -/
noncomputable def mvVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) : ℝ :=
  mvStochVar r (hU.isUnichain_deterministic d)

lemma mvVar_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    mvVar hU r d = mvStochVar r (hU.isUnichain_deterministic d) := rfl

/-- Stationary state-sum formula `σ^d = ∑ s, π^d(s) * (r(s, d(s)) - μ^d)^2`. -/
theorem mvVar_eq_sum {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    mvVar hU r d =
      ∑ s : S, policyStationary (hU.isUnichain_deterministic d) s *
        (r s (d s) - mvMean hU r d) ^ 2 :=
  policyAverageCost_deterministic (fun s a ↦ (r s a - mvMean hU r d) ^ 2)
    (hU.isUnichain_deterministic d)

/-- Nonnegativity of deterministic-policy steady-state variance `mvVar hU r d`. -/
theorem mvVar_nonneg {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    0 ≤ mvVar hU r d :=
  mvStochVar_nonneg r (isStochasticMatrix_deterministicPolicyMatrix d)
    (hU.isUnichain_deterministic d)

/-- **Cesàro mean limit:** for any initial state `s`, the time-averaged expected reward under
deterministic policy `d` converges to `mvMean hU r d`. -/
theorem tendsto_cesaro_mvMean {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
        (((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) *ᵥ
          fun j ↦ r j (d j)) s)
      atTop (𝓝 (mvMean hU r d)) := by
  have hcost : mdpPolicyCost r (deterministicPolicyMatrix d) = fun j ↦ r j (d j) :=
    funext fun j ↦ mdpPolicyCost_deterministicPolicyMatrix r d j
  simpa only [mvMean_def, mvStochMean_def, hcost] using
    tendsto_cesaro_pow_mulVec_policyAverageCost r (hU.isUnichain_deterministic d) s

/-- **Cesàro variance limit:** for any initial state `s`, the time-averaged expected squared
reward deviation from `mvMean hU r d` under deterministic policy `d` converges to `mvVar hU r d`.
-/
theorem tendsto_cesaro_mvVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
        (((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) *ᵥ
          fun j ↦ (r j (d j) - mvMean hU r d) ^ 2) s)
      atTop (𝓝 (mvVar hU r d)) := by
  have hcost : mdpPolicyCost (fun j a ↦ (r j a - mvMean hU r d) ^ 2)
      (deterministicPolicyMatrix d) = fun j ↦ (r j (d j) - mvMean hU r d) ^ 2 :=
    funext fun j ↦ mdpPolicyCost_deterministicPolicyMatrix _ d j
  have hlim := tendsto_cesaro_pow_mulVec_policyAverageCost
    (fun j a ↦ (r j a - mvMean hU r d) ^ 2) (hU.isUnichain_deterministic d) s
  rw [hcost] at hlim; exact hlim

/-- **Time-marginal mean limit under closed-class aperiodicity:** from any initial distribution `ν`,
`𝔼_ν[r(X_t, d(X_t))] → mvMean hU r d` as `t → ∞`. -/
theorem tendsto_timeMarginal_mvMean_of_isAperiodic_on_closedClass {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A)
    (hAp : ∀ x ∈ (hU.isUnichain_deterministic d).uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        0 < ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ k) x x)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦
      (ν ᵥ* (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ
        fun j ↦ r j (d j))
      atTop (𝓝 (mvMean hU r d)) := by
  let hPd := hU.isUnichain_deterministic d
  have hlim := hPd.tendsto_vecMul_pow_dotProduct_of_isAperiodic_on_closedClass hAp hν
    (fun j ↦ r j (d j))
  rwa [show hPd.stationary ⬝ᵥ (fun j ↦ r j (d j)) = mvMean hU r d by
    rw [mvMean_eq_sum]; rfl] at hlim

/-- **Time-marginal mean limit under global aperiodicity:** from any initial distribution `ν`,
`𝔼_ν[r(X_t, d(X_t))] → mvMean hU r d` as `t → ∞`. -/
theorem tendsto_timeMarginal_mvMean_of_isAperiodic {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (d : S → A)
    (hAp : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsAperiodic)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦
      (ν ᵥ* (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ
        fun j ↦ r j (d j))
      atTop (𝓝 (mvMean hU r d)) :=
  tendsto_timeMarginal_mvMean_of_isAperiodic_on_closedClass hU r d
    (fun x _ ↦ (Matrix.isAperiodic_iff _).mp hAp x) hν

/-- **Time-marginal variance limit under closed-class aperiodicity:** from any initial
distribution `ν`, `Var_ν[r(X_t, d(X_t))] → mvVar hU r d` as `t → ∞`. -/
theorem tendsto_timeMarginal_mvVar_of_isAperiodic_on_closedClass {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A)
    (hAp : ∀ x ∈ (hU.isUnichain_deterministic d).uniqueClosedClass,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        0 < ((mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ k) x x)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦ ∑ j : S,
      (ν ᵥ* (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) j *
        (r j (d j) -
          (ν ᵥ* (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ
            fun j ↦ r j (d j)) ^ 2)
      atTop (𝓝 (mvVar hU r d)) := by
  let hPd := hU.isUnichain_deterministic d
  have hlim := hPd.tendsto_timeMarginal_variance_of_isAperiodic_on_closedClass hAp hν
    (fun j ↦ r j (d j))
  rwa [show (∑ j : S, hPd.stationary j *
      (r j (d j) - hPd.stationary ⬝ᵥ fun j ↦ r j (d j)) ^ 2) = mvVar hU r d by
    rw [mvVar_eq_sum, mvMean_eq_sum]; simp only [policyStationary_apply, dotProduct]] at hlim

/-- **Time-marginal variance limit under global aperiodicity:** from any initial distribution `ν`,
`Var_ν[r(X_t, d(X_t))] → mvVar hU r d` as `t → ∞`. -/
theorem tendsto_timeMarginal_mvVar_of_isAperiodic {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (d : S → A)
    (hAp : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsAperiodic)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦ ∑ j : S,
      (ν ᵥ* (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) j *
        (r j (d j) -
          (ν ᵥ* (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ
            fun j ↦ r j (d j)) ^ 2)
      atTop (𝓝 (mvVar hU r d)) :=
  tendsto_timeMarginal_mvVar_of_isAperiodic_on_closedClass hU r d
    (fun x _ ↦ (Matrix.isAperiodic_iff _).mp hAp x) hν

end MeanAndVarianceDefs

/-! ### 2. Combined Mean-Variance Objective, `(β, w)` Weighting, and Pareto Frontier -/

section CombinedObjective

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Generalized `(β, w)`-weighted mean-variance objective `β * σ^π - w * μ^π` for a unichain
stationary policy `π`. -/
noncomputable def mvStochGenObj {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  β * mvStochVar r hPπ - w * mvStochMean r hPπ

lemma mvStochGenObj_def {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochGenObj β w r hPπ = β * mvStochVar r hPπ - w * mvStochMean r hPπ := rfl

/-- Pure-variance specialization (`β = 1, w = 0`) of
`Papers.arxiv_2302_13710.mvStochGenObj`. -/
theorem mvStochGenObj_zero_right {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochGenObj 1 0 r hPπ = mvStochVar r hPπ := by
  simp [mvStochGenObj_def]

/-- Combined mean-variance objective `β * σ^π - μ^π` for a unichain stationary policy `π`. -/
noncomputable def mvStochObj {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  mvStochGenObj β 1 r hPπ

lemma mvStochObj_def {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochObj β r hPπ = mvStochGenObj β 1 r hPπ := rfl

@[simp, grind =]
lemma mvStochGenObj_one_right {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochGenObj β 1 r hPπ = mvStochObj β r hPπ := rfl

/-- Generalized `(β, w)`-weighted mean-variance objective `β * σ^d - w * μ^d` for a
deterministic stationary policy `d`. -/
noncomputable def mvGenObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (d : S → A) : ℝ :=
  β * mvVar hU r d - w * mvMean hU r d

lemma mvGenObj_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvGenObj hU β w r d = β * mvVar hU r d - w * mvMean hU r d := rfl

lemma mvGenObj_eq_mvStochGenObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (d : S → A) :
    mvGenObj hU β w r d = mvStochGenObj β w r (hU.isUnichain_deterministic d) := rfl

/-- Pure-variance specialization (`β = 1, w = 0`) of `Papers.arxiv_2302_13710.mvGenObj`. -/
theorem mvGenObj_zero_right {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) :
    mvGenObj hU 1 0 r d = mvVar hU r d := by
  simp [mvGenObj_def]

/-- Combined mean-variance objective `η^d = β * σ^d - μ^d` for a deterministic policy `d`. -/
noncomputable def mvObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) : ℝ :=
  mvGenObj hU β 1 r d

lemma mvObj_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) (d : S → A) :
    mvObj hU β r d = mvGenObj hU β 1 r d := rfl

@[simp, grind =]
lemma mvGenObj_one_right {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvGenObj hU β 1 r d = mvObj hU β r d := rfl

lemma mvObj_eq_sub {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvObj hU β r d = β * mvVar hU r d - mvMean hU r d := by
  simp [mvObj_def, mvGenObj_def]

section OptVal

variable [Nonempty A]

/-- Optimal deterministic `(β, w)`-weighted mean-variance value over `d : S → A`. -/
noncomputable def mvGenOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun d : S → A ↦ mvGenObj hU β w r d)

lemma mvGenOptVal_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ) :
    mvGenOptVal hU β w r =
      Finset.univ.inf' Finset.univ_nonempty (fun d : S → A ↦ mvGenObj hU β w r d) := rfl

/-- Lower-bound property `mvGenOptVal hU β w r ≤ mvGenObj hU β w r d`. -/
theorem mvGenOptVal_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvGenOptVal hU β w r ≤ mvGenObj hU β w r d :=
  Finset.inf'_le (fun d : S → A ↦ mvGenObj hU β w r d) (Finset.mem_univ d)

/-- Existence of a deterministic policy attaining `mvGenOptVal hU β w r`. -/
theorem exists_mvGenObj_eq_mvGenOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) :
    ∃ d : S → A, mvGenObj hU β w r d = mvGenOptVal hU β w r := by
  obtain ⟨d, _, hd⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun d : S → A ↦ mvGenObj hU β w r d)
  exact ⟨d, hd.symm⟩

/-- `mvGenOptVal hU β w r` is the minimum of `Set.range (mvGenObj hU β w r)`. -/
theorem isLeast_mvGenObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ) :
    IsLeast (Set.range (mvGenObj hU β w r)) (mvGenOptVal hU β w r) :=
  ⟨exists_mvGenObj_eq_mvGenOptVal hU β w r,
    by rintro _ ⟨d, rfl⟩; exact mvGenOptVal_le hU β w r d⟩

/-- Infimum representation `mvGenOptVal hU β w r = sInf (Set.range (mvGenObj hU β w r))`. -/
theorem mvGenOptVal_eq_sInf {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) :
    mvGenOptVal hU β w r = sInf (Set.range (mvGenObj hU β w r)) :=
  (isLeast_mvGenObj hU β w r).csInf_eq.symm

/-- Optimal deterministic mean-variance value `η* = min_{d} (β * σ^d - μ^d)`. -/
noncomputable def mvOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) : ℝ :=
  mvGenOptVal hU β 1 r

lemma mvOptVal_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) :
    mvOptVal hU β r = mvGenOptVal hU β 1 r := rfl

@[simp, grind =]
lemma mvGenOptVal_one_right {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) :
    mvGenOptVal hU β 1 r = mvOptVal hU β r := rfl

/-- Lower-bound property `mvOptVal hU β r ≤ mvObj hU β r d`. -/
theorem mvOptVal_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvOptVal hU β r ≤ mvObj hU β r d :=
  mvGenOptVal_le hU β 1 r d

/-- Existence of a deterministic policy attaining `mvOptVal hU β r`. -/
theorem exists_mvObj_eq_mvOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) :
    ∃ d : S → A, mvObj hU β r d = mvOptVal hU β r :=
  exists_mvGenObj_eq_mvGenOptVal hU β 1 r

/-- `mvOptVal hU β r` is the minimum of `Set.range (mvObj hU β r)`. -/
theorem isLeast_mvObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) :
    IsLeast (Set.range (mvObj hU β r)) (mvOptVal hU β r) :=
  isLeast_mvGenObj hU β 1 r

/-- Infimum representation `mvOptVal hU β r = sInf (Set.range (mvObj hU β r))`. -/
theorem mvOptVal_eq_sInf {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) :
    mvOptVal hU β r = sInf (Set.range (mvObj hU β r)) :=
  mvGenOptVal_eq_sInf hU β 1 r

/-- **Pareto efficiency of mean-variance optima:** for `0 < β`, any policy `dstar` attaining
`mvOptVal hU β r` cannot be Pareto-dominated by another deterministic policy `d`. -/
theorem isParetoEfficient_of_mvObj_eq_mvOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ) {dstar : S → A}
    (hdstar : mvObj hU β r dstar = mvOptVal hU β r) (d : S → A)
    (hvar : mvVar hU r d ≤ mvVar hU r dstar) (hmean : mvMean hU r dstar ≤ mvMean hU r d) :
    mvVar hU r d = mvVar hU r dstar ∧ mvMean hU r dstar = mvMean hU r d := by
  have hle : mvObj hU β r dstar ≤ mvObj hU β r d := hdstar ▸ mvOptVal_le hU β r d
  rw [mvObj_eq_sub, mvObj_eq_sub] at hle
  have hprod : 0 ≤ β * (mvVar hU r dstar - mvVar hU r d) := mul_nonneg hβ.le (sub_nonneg.mpr hvar)
  have hdiff_var : mvVar hU r dstar - mvVar hU r d = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hβ.ne'
  exact ⟨by linarith, by linarith⟩

/-- **Supporting tangent line of slope `β`:** any policy `dstar` attaining `mvOptVal hU β r`
maximizes `d ↦ mvMean hU r d - β * mvVar hU r d` across all deterministic policies `d`. -/
theorem mvMean_sub_mul_mvVar_le_of_mvObj_eq_mvOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (r : S → A → ℝ) {dstar : S → A} (hdstar : mvObj hU β r dstar = mvOptVal hU β r)
    (d : S → A) :
    mvMean hU r d - β * mvVar hU r d ≤ mvMean hU r dstar - β * mvVar hU r dstar := by
  have hle : mvObj hU β r dstar ≤ mvObj hU β r d := hdstar ▸ mvOptVal_le hU β r d
  rw [mvObj_eq_sub, mvObj_eq_sub] at hle; linarith

end OptVal

end CombinedObjective

/-! ### 3. Pseudo Variance, Variance Distortion, and Rockafellar–Uryasev Bridge -/

section PseudoVarianceAndRewardMeasure

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Pseudo variance `σ̃^π(y)` of a unichain policy `π` relative to pseudo mean `y : ℝ`. -/
noncomputable def mvStochPseudoVar {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : ℝ :=
  policyAverageCost (fun s a ↦ (r s a - y) ^ 2) hPπ

lemma mvStochPseudoVar_def {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoVar r hPπ y = policyAverageCost (fun s a ↦ (r s a - y) ^ 2) hPπ := rfl

/-- State-action occupancy sum representation of
`Papers.arxiv_2302_13710.mvStochPseudoVar`. -/
theorem mvStochPseudoVar_eq_sum {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoVar r hPπ y =
      ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) * (r s a - y) ^ 2 := by
  rw [mvStochPseudoVar_def, ← dotProduct_policyStateActionOccupancy, dotProduct,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- **Variance distortion identity (randomized policies):** `σ̃^π(y) - σ^π = (y - μ^π)^2`. -/
theorem mvStochPseudoVar_sub_mvStochVar {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoVar r hPπ y - mvStochVar r hPπ = (y - mvStochMean r hPπ) ^ 2 := by
  have hsum1 : ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) = 1 := by
    simpa only [Fintype.sum_prod_type] using sum_policyStateActionOccupancy hπ hPπ
  have hsumR : ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) * r s a =
      mvStochMean r hPπ := (mvStochMean_eq_sum r hPπ).symm
  rw [mvStochPseudoVar_eq_sum, mvStochVar_eq_sum, ← Finset.sum_sub_distrib]
  have hrow (s : S) :
      ∑ a : A, policyStateActionOccupancy hPπ (s, a) * (r s a - y) ^ 2 -
        ∑ a : A, policyStateActionOccupancy hPπ (s, a) * (r s a - mvStochMean r hPπ) ^ 2 =
          (y ^ 2 - mvStochMean r hPπ ^ 2) * (∑ a : A, policyStateActionOccupancy hPπ (s, a)) -
            2 * (y - mvStochMean r hPπ) *
              (∑ a : A, policyStateActionOccupancy hPπ (s, a) * r s a) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum1, hsumR]; ring

/-- Pseudo variance `σ̃^d(y)` of a deterministic policy `d` relative to pseudo mean `y : ℝ`. -/
noncomputable def mvPseudoVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) : ℝ :=
  mvStochPseudoVar r (hU.isUnichain_deterministic d) y

lemma mvPseudoVar_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A)
    (y : ℝ) :
    mvPseudoVar hU r d y = mvStochPseudoVar r (hU.isUnichain_deterministic d) y := rfl

/-- Stationary state-sum formula `σ̃^d(y) = ∑ s, π^d(s) * (r(s, d(s)) - y)^2`. -/
theorem mvPseudoVar_eq_sum {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoVar hU r d y =
      ∑ s : S, policyStationary (hU.isUnichain_deterministic d) s * (r s (d s) - y) ^ 2 :=
  policyAverageCost_deterministic (fun s a ↦ (r s a - y) ^ 2) (hU.isUnichain_deterministic d)

/-- **Variance distortion identity (deterministic policies):** `σ̃^d(y) - σ^d = (y - μ^d)^2`. -/
theorem mvPseudoVar_sub_mvVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoVar hU r d y - mvVar hU r d = (y - mvMean hU r d) ^ 2 :=
  mvStochPseudoVar_sub_mvStochVar r (isStochasticMatrix_deterministicPolicyMatrix d)
    (hU.isUnichain_deterministic d) y

/-- Nonnegativity of the variance distortion `σ̃^d(y) - σ^d ≥ 0`. -/
theorem mvPseudoVar_sub_mvVar_nonneg {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    0 ≤ mvPseudoVar hU r d y - mvVar hU r d := by
  rw [mvPseudoVar_sub_mvVar]; exact sq_nonneg _

/-- Lower bound `σ^d ≤ σ̃^d(y)` for every pseudo mean `y : ℝ`. -/
theorem mvVar_le_mvPseudoVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvVar hU r d ≤ mvPseudoVar hU r d y :=
  sub_nonneg.mp (mvPseudoVar_sub_mvVar_nonneg hU r d y)

lemma mvPseudoVar_mvMean {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) :
    mvPseudoVar hU r d (mvMean hU r d) = mvVar hU r d := rfl

/-- **Pseudo-variance variational characterization:** `mvVar hU r d` is the minimum of
`y ↦ mvPseudoVar hU r d y` over `ℝ`. -/
theorem isLeast_range_mvPseudoVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) :
    IsLeast (Set.range (mvPseudoVar hU r d)) (mvVar hU r d) :=
  ⟨⟨mvMean hU r d, mvPseudoVar_mvMean hU r d⟩,
    by rintro _ ⟨y, rfl⟩; exact mvVar_le_mvPseudoVar hU r d y⟩

/-- Stationary reward law on `ℝ` induced by pushing
`policyStationary (hU.isUnichain_deterministic d)` along `s ↦ r s (d s)`. -/
noncomputable def mvRewardMeasure {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) : Measure ℝ :=
  let _ : MeasurableSpace S := ⊤
  ((isProbDist_policyStationary (hU.isUnichain_deterministic d)).toPMF.toMeasure).map
    (fun s ↦ r s (d s))

lemma mvRewardMeasure_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    mvRewardMeasure hU r d =
      (let _ : MeasurableSpace S := ⊤
      ((isProbDist_policyStationary (hU.isUnichain_deterministic d)).toPMF.toMeasure).map
        (fun s ↦ r s (d s))) := rfl

/-- `mvRewardMeasure hU r d` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_mvRewardMeasure {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (d : S → A) :
    IsProbabilityMeasure (mvRewardMeasure hU r d) := by
  let _ : MeasurableSpace S := ⊤; rw [mvRewardMeasure_def]; infer_instance

/-- Square-integrability (`MemLp id 2`) of the coordinate reward under `mvRewardMeasure hU r d`. -/
theorem memLp_id_two_mvRewardMeasure {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) :
    MemLp id 2 (mvRewardMeasure hU r d) := by
  let _ : MeasurableSpace S := ⊤
  obtain ⟨s₀⟩ := hU.nonempty_state
  let M : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ (fun s ↦ |r s (d s)|)
  have hmem : MemLp (fun s : S ↦ r s (d s)) 2
      ((isProbDist_policyStationary (hU.isUnichain_deterministic d)).toPMF.toMeasure) :=
    memLp_of_bounded (a := -M) (b := M)
      (ae_of_all _ fun s ↦ abs_le.mp (Finset.le_sup' (fun u ↦ |r u (d u)|) (Finset.mem_univ s)))
      measurable_from_top.aestronglyMeasurable 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_from_top.aemeasurable).mpr hmem

/-- Integrability of `id` under `mvRewardMeasure hU r d`. -/
theorem integrable_id_mvRewardMeasure {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) :
    Integrable id (mvRewardMeasure hU r d) := by
  let instProb : IsProbabilityMeasure (mvRewardMeasure hU r d) :=
    isProbabilityMeasure_mvRewardMeasure hU r d
  exact (memLp_id_two_mvRewardMeasure hU r d).integrable one_le_two

private lemma integral_mvRewardMeasure_comp {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (d : S → A) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂(mvRewardMeasure hU r d) =
      ∑ s : S, policyStationary (hU.isUnichain_deterministic d) s * φ (r s (d s)) := by
  let _ : MeasurableSpace S := ⊤
  let instDisc : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [mvRewardMeasure_def,
    integral_map measurable_from_top.aemeasurable hφ.aestronglyMeasurable, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, IsProbDist.toReal_toPMF_apply]

/-- Expectation of `id` under `mvRewardMeasure hU r d` equals `mvMean hU r d`. -/
theorem integral_id_mvRewardMeasure {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) :
    ∫ x, x ∂(mvRewardMeasure hU r d) = mvMean hU r d := by
  simpa only [id_eq] using
    (integral_mvRewardMeasure_comp hU r d continuous_id).trans (mvMean_eq_sum hU r d).symm

/-- Second moment around `y` under `mvRewardMeasure hU r d` equals `mvPseudoVar hU r d y`. -/
theorem integral_sub_sq_mvRewardMeasure {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    ∫ x, (x - y) ^ 2 ∂(mvRewardMeasure hU r d) = mvPseudoVar hU r d y := by
  rw [integral_mvRewardMeasure_comp hU r d (by fun_prop), mvPseudoVar_eq_sum]

/-- Variance of `id` under `mvRewardMeasure hU r d` equals `mvVar hU r d`. -/
theorem variance_mvRewardMeasure {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (d : S → A) :
    Var[id; mvRewardMeasure hU r d] = mvVar hU r d := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simpa only [id_eq, integral_id_mvRewardMeasure, mvPseudoVar_mvMean] using
    integral_sub_sq_mvRewardMeasure hU r d (mvMean hU r d)

/-- Rockafellar–Uryasev variational formula on `mvRewardMeasure hU r d`: for `α ∈ (0, 1)`,
`expectedShortfall (mvRewardMeasure hU r d) α` is the minimum of
`rockafellarUryasevObj (mvRewardMeasure hU r d) α`. -/
theorem isLeast_range_rockafellarUryasevObj_mvRewardMeasure {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsLeast (Set.range (rockafellarUryasevObj (mvRewardMeasure hU r d) α))
      (expectedShortfall (mvRewardMeasure hU r d) α) := by
  let instProb : IsProbabilityMeasure (mvRewardMeasure hU r d) :=
    isProbabilityMeasure_mvRewardMeasure hU r d
  exact isLeast_range_rockafellarUryasevObj (integrable_id_mvRewardMeasure hU r d) hα

/-- Value-at-Risk attainment on `mvRewardMeasure hU r d`: `valueAtRisk (mvRewardMeasure hU r d) α`
globally minimizes `rockafellarUryasevObj (mvRewardMeasure hU r d) α` on `Set.univ`. -/
theorem isMinOn_rockafellarUryasevObj_valueAtRisk_mvRewardMeasure {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsMinOn (rockafellarUryasevObj (mvRewardMeasure hU r d) α) Set.univ
      (valueAtRisk (mvRewardMeasure hU r d) α) := by
  let instProb : IsProbabilityMeasure (mvRewardMeasure hU r d) :=
    isProbabilityMeasure_mvRewardMeasure hU r d
  exact isMinOn_rockafellarUryasevObj_valueAtRisk (integrable_id_mvRewardMeasure hU r d) hα

/-- Convexity of the Rockafellar–Uryasev objective for `mvRewardMeasure hU r d` on `Set.univ`
when `α ∈ (0, 1)`. -/
theorem convexOn_rockafellarUryasevObj_mvRewardMeasure {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ConvexOn ℝ Set.univ (rockafellarUryasevObj (mvRewardMeasure hU r d) α) := by
  let instProb : IsProbabilityMeasure (mvRewardMeasure hU r d) :=
    isProbabilityMeasure_mvRewardMeasure hU r d
  exact convexOn_rockafellarUryasevObj (integrable_id_mvRewardMeasure hU r d) hα

end PseudoVarianceAndRewardMeasure

/-! ### 4. Auxiliary MDP `M(y)`, Bilevel Equivalence, `[rMin, rMax]`, and Occupancy LP -/

section AuxCost

variable {S A : Type*}

/-- One-step cost function `β * (r(s, a) - y)^2 - w * r(s, a)` of the auxiliary MDP `M(y)`. -/
def mvAuxCost (β w : ℝ) (r : S → A → ℝ) (y : ℝ) (s : S) (a : A) : ℝ :=
  β * (r s a - y) ^ 2 - w * r s a

lemma mvAuxCost_def (β w : ℝ) (r : S → A → ℝ) (y : ℝ) :
    mvAuxCost β w r y = fun s a ↦ β * (r s a - y) ^ 2 - w * r s a := rfl

@[simp, grind =]
lemma mvAuxCost_apply (β w : ℝ) (r : S → A → ℝ) (y : ℝ) (s : S) (a : A) :
    mvAuxCost β w r y s a = β * (r s a - y) ^ 2 - w * r s a := rfl

end AuxCost

section AuxiliaryMDPAndBilevel

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Generalized `(β, w)`-weighted pseudo mean-variance objective for a unichain policy `π`. -/
noncomputable def mvStochPseudoGenObj {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : ℝ :=
  policyAverageCost (mvAuxCost β w r y) hPπ

lemma mvStochPseudoGenObj_def {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoGenObj β w r hPπ y = policyAverageCost (mvAuxCost β w r y) hPπ := rfl

/-- Pseudo mean-variance objective `β * σ̃^π(y) - μ^π` for a unichain stationary policy `π`. -/
noncomputable def mvStochPseudoObj {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) : ℝ :=
  mvStochPseudoGenObj β 1 r hPπ y

lemma mvStochPseudoObj_def {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoObj β r hPπ y = mvStochPseudoGenObj β 1 r hPπ y := rfl

@[simp, grind =]
lemma mvStochPseudoGenObj_one_right {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoGenObj β 1 r hPπ y = mvStochPseudoObj β r hPπ y := rfl

/-- Generalized `(β, w)`-weighted pseudo mean-variance objective for deterministic policy `d`. -/
noncomputable def mvPseudoGenObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (d : S → A) (y : ℝ) : ℝ :=
  policyAverageCost (mvAuxCost β w r y) (hU.isUnichain_deterministic d)

lemma mvPseudoGenObj_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoGenObj hU β w r d y =
      policyAverageCost (mvAuxCost β w r y) (hU.isUnichain_deterministic d) := rfl

/-- Pseudo mean-variance objective `η̃^d(y) = β * σ̃^d(y) - μ^d` for deterministic policy `d`. -/
noncomputable def mvPseudoObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (d : S → A) (y : ℝ) : ℝ :=
  mvPseudoGenObj hU β 1 r d y

lemma mvPseudoObj_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoObj hU β r d y = mvPseudoGenObj hU β 1 r d y := rfl

@[simp, grind =]
lemma mvPseudoGenObj_one_right {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoGenObj hU β 1 r d y = mvPseudoObj hU β r d y := rfl

/-- Decomposition `mvStochPseudoGenObj β w r hPπ y = β * σ̃^π(y) - w * μ^π`. -/
theorem mvStochPseudoGenObj_eq_sub {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoGenObj β w r hPπ y = β * mvStochPseudoVar r hPπ y - w * mvStochMean r hPπ := by
  rw [mvStochPseudoGenObj_def, ← dotProduct_policyStateActionOccupancy,
    mvStochPseudoVar_eq_sum, mvStochMean_eq_sum, dotProduct, Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair, mvAuxCost_apply, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine congrArg₂ (· - ·) ?_ ?_ <;>
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
      mul_comm _ _)

/-- Quadratic decomposition `mvStochPseudoGenObj β w r hPπ y = mvStochGenObj + β * (y - μ^π)^2`. -/
theorem mvStochPseudoGenObj_eq {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoGenObj β w r hPπ y =
      mvStochGenObj β w r hPπ + β * (y - mvStochMean r hPπ) ^ 2 := by
  rw [mvStochPseudoGenObj_eq_sub, mvStochGenObj_def]
  have hdiff : mvStochPseudoVar r hPπ y = mvStochVar r hPπ + (y - mvStochMean r hPπ) ^ 2 := by
    linarith [mvStochPseudoVar_sub_mvStochVar r hπ hPπ y]
  rw [hdiff]; ring

/-- Quadratic decomposition `mvStochPseudoObj β r hPπ y = mvStochObj + β * (y - μ^π)^2`. -/
theorem mvStochPseudoObj_eq {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (y : ℝ) :
    mvStochPseudoObj β r hPπ y = mvStochObj β r hPπ + β * (y - mvStochMean r hPπ) ^ 2 :=
  mvStochPseudoGenObj_eq β 1 r hπ hPπ y

/-- Quadratic decomposition `mvPseudoGenObj hU β w r d y = mvGenObj + β * (y - μ^d)^2`. -/
theorem mvPseudoGenObj_eq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoGenObj hU β w r d y = mvGenObj hU β w r d + β * (y - mvMean hU r d) ^ 2 :=
  mvStochPseudoGenObj_eq β w r (isStochasticMatrix_deterministicPolicyMatrix d)
    (hU.isUnichain_deterministic d) y

/-- Quadratic decomposition `mvPseudoObj hU β r d y = mvObj + β * (y - μ^d)^2`. -/
theorem mvPseudoObj_eq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoObj hU β r d y = mvObj hU β r d + β * (y - mvMean hU r d) ^ 2 :=
  mvPseudoGenObj_eq hU β 1 r d y

lemma mvPseudoGenObj_mvMean {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (d : S → A) :
    mvPseudoGenObj hU β w r d (mvMean hU r d) = mvGenObj hU β w r d := by
  rw [mvPseudoGenObj_eq, sub_self, sq, mul_zero, mul_zero, add_zero]

lemma mvPseudoObj_mvMean {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvPseudoObj hU β r d (mvMean hU r d) = mvObj hU β r d :=
  mvPseudoGenObj_mvMean hU β 1 r d

section BilevelAndMinMax

variable [Nonempty A]

/-- Optimal average cost of the inner auxiliary MDP `M(y)` with `(β, w)` weighting. -/
noncomputable def mvPseudoGenOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (y : ℝ) : ℝ :=
  optimalAverageCost hU (mvAuxCost β w r y)

lemma mvPseudoGenOptVal_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    mvPseudoGenOptVal hU β w r y = optimalAverageCost hU (mvAuxCost β w r y) := rfl

/-- Optimal average cost `η̃*(y)` of the inner auxiliary MDP `M(y)` with `w = 1`. -/
noncomputable def mvPseudoOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (y : ℝ) : ℝ :=
  mvPseudoGenOptVal hU β 1 r y

lemma mvPseudoOptVal_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (y : ℝ) :
    mvPseudoOptVal hU β r y = mvPseudoGenOptVal hU β 1 r y := rfl

@[simp, grind =]
lemma mvPseudoGenOptVal_one_right {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    mvPseudoGenOptVal hU β 1 r y = mvPseudoOptVal hU β r y := rfl

/-- Lower bound `mvPseudoGenOptVal hU β w r y ≤ mvPseudoGenObj hU β w r d y`. -/
theorem mvPseudoGenOptVal_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (d : S → A) (y : ℝ) :
    mvPseudoGenOptVal hU β w r y ≤ mvPseudoGenObj hU β w r d y :=
  optimalAverageCost_le_policyAverageCost hU (mvAuxCost β w r y)
    (isStochasticMatrix_deterministicPolicyMatrix d)

/-- Lower bound `mvPseudoOptVal hU β r y ≤ mvPseudoObj hU β r d y`. -/
theorem mvPseudoOptVal_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (d : S → A) (y : ℝ) :
    mvPseudoOptVal hU β r y ≤ mvPseudoObj hU β r d y :=
  mvPseudoGenOptVal_le hU β 1 r d y

/-- Lower bound over all randomized stationary policies for the auxiliary MDP `M(y)`. -/
theorem mvPseudoGenOptVal_le_stochastic {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (y : ℝ) :
    mvPseudoGenOptVal hU β w r y ≤
      mvStochPseudoGenObj β w r (hU.isUnichain_stochastic hπ) y :=
  optimalAverageCost_le_policyAverageCost hU (mvAuxCost β w r y) hπ

/-- The ACOE greedy rule attains `mvPseudoGenOptVal hU β w r y`. -/
theorem mvPseudoGenOptVal_optimalAvgGreedyRule {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (y : ℝ) :
    mvPseudoGenObj hU β w r (optimalAvgGreedyRule hU (mvAuxCost β w r y)) y =
      mvPseudoGenOptVal hU β w r y :=
  policyAverageCost_optimalAvgGreedyRule hU (mvAuxCost β w r y)

/-- The ACOE greedy rule attains `mvPseudoOptVal hU β r y`. -/
theorem mvPseudoOptVal_optimalAvgGreedyRule {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    mvPseudoObj hU β r (optimalAvgGreedyRule hU (mvAuxCost β 1 r y)) y =
      mvPseudoOptVal hU β r y :=
  mvPseudoGenOptVal_optimalAvgGreedyRule hU β 1 r y

/-- Finite minimum characterization of `mvPseudoGenOptVal` over deterministic policies. -/
theorem mvPseudoGenOptVal_eq_inf' {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    mvPseudoGenOptVal hU β w r y =
      Finset.univ.inf' Finset.univ_nonempty (fun d : S → A ↦ mvPseudoGenObj hU β w r d y) :=
  le_antisymm (Finset.le_inf' _ _ fun d _ ↦ mvPseudoGenOptVal_le hU β w r d y)
    ((mvPseudoGenOptVal_optimalAvgGreedyRule hU β w r y) ▸
      Finset.inf'_le (fun d : S → A ↦ mvPseudoGenObj hU β w r d y)
        (Finset.mem_univ (optimalAvgGreedyRule hU (mvAuxCost β w r y))))

/-- Finite minimum characterization of `mvPseudoOptVal` over deterministic policies. -/
theorem mvPseudoOptVal_eq_inf' {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    mvPseudoOptVal hU β r y =
      Finset.univ.inf' Finset.univ_nonempty (fun d : S → A ↦ mvPseudoObj hU β r d y) :=
  mvPseudoGenOptVal_eq_inf' hU β 1 r y

end BilevelAndMinMax

end AuxiliaryMDPAndBilevel

section MinMaxReward

variable {S A : Type*} [Finite S] [Finite A] [Nonempty A]

/-- Minimum one-step reward `r̲ = min_{(s, a)} r(s, a)` on nonempty finite `S × A`
(defaulting to `0` if `S` is empty). -/
noncomputable def mvMinReward (r : S → A → ℝ) : ℝ := by
  classical
  exact if hS : Nonempty S then
    let _ := Fintype.ofFinite S
    let _ := Fintype.ofFinite A
    Finset.univ.inf'
      (@Finset.univ_nonempty (S × A) _ ⟨(Classical.choice hS, Classical.arbitrary A)⟩)
      (Function.uncurry r)
  else 0

/-- Maximum one-step reward `r̄ = max_{(s, a)} r(s, a)` on nonempty finite `S × A`
(defaulting to `0` if `S` is empty). -/
noncomputable def mvMaxReward (r : S → A → ℝ) : ℝ := by
  classical
  exact if hS : Nonempty S then
    let _ := Fintype.ofFinite S
    let _ := Fintype.ofFinite A
    Finset.univ.sup'
      (@Finset.univ_nonempty (S × A) _ ⟨(Classical.choice hS, Classical.arbitrary A)⟩)
      (Function.uncurry r)
  else 0

end MinMaxReward

section MinMaxRewardFinset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

lemma mvMinReward_eq_inf' (r : S → A → ℝ) :
    mvMinReward r = Finset.univ.inf' Finset.univ_nonempty (Function.uncurry r) := by
  classical
  rw [mvMinReward]; simp only [‹Nonempty S›, ↓reduceDIte]; convert rfl

lemma mvMaxReward_eq_sup' (r : S → A → ℝ) :
    mvMaxReward r = Finset.univ.sup' Finset.univ_nonempty (Function.uncurry r) := by
  classical
  rw [mvMaxReward]; simp only [‹Nonempty S›, ↓reduceDIte]; convert rfl

end MinMaxRewardFinset

section MinMaxRewardBounds

variable {S A : Type*} [Finite S] [Finite A] [Nonempty A]

lemma mvMinReward_le (r : S → A → ℝ) (s : S) (a : A) : mvMinReward r ≤ r s a := by
  have hS : Nonempty S := ⟨s⟩; let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite A
  rw [mvMinReward_eq_inf']; exact Finset.inf'_le (Function.uncurry r) (Finset.mem_univ (s, a))

lemma le_mvMaxReward (r : S → A → ℝ) (s : S) (a : A) : r s a ≤ mvMaxReward r := by
  have hS : Nonempty S := ⟨s⟩; let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite A
  rw [mvMaxReward_eq_sup']; exact Finset.le_sup' (Function.uncurry r) (Finset.mem_univ (s, a))

/-- Ordering `mvMinReward r ≤ mvMaxReward r` on any nonempty finite state space. -/
theorem mvMinReward_le_mvMaxReward [Nonempty S] (r : S → A → ℝ) :
    mvMinReward r ≤ mvMaxReward r := by
  obtain ⟨s⟩ := ‹Nonempty S›; obtain ⟨a⟩ := ‹Nonempty A›
  exact (mvMinReward_le r s a).trans (le_mvMaxReward r s a)

end MinMaxRewardBounds

section BilevelEquivalence

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Lower bound `mvMinReward r ≤ mvStochMean r hPπ` for any unichain stochastic policy `π`. -/
theorem mvMinReward_le_mvStochMean {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvMinReward r ≤ mvStochMean r hPπ := by
  rw [mvStochMean_eq_sum]
  calc mvMinReward r
      = ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) * mvMinReward r := by
          simp_rw [← Finset.sum_mul,
            show ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) = 1 from by
              simpa only [Fintype.sum_prod_type] using sum_policyStateActionOccupancy hπ hPπ,
            one_mul]
    _ ≤ ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) * r s a :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (mvMinReward_le r s a)
            (mul_nonneg ((isProbDist_policyStationary hPπ).nonneg s) (hπ.nonneg s a))

/-- Upper bound `mvStochMean r hPπ ≤ mvMaxReward r` for any unichain stochastic policy `π`. -/
theorem mvStochMean_le_mvMaxReward {P : S → A → S → ℝ} (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochMean r hPπ ≤ mvMaxReward r := by
  rw [mvStochMean_eq_sum]
  calc ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) * r s a
      ≤ ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) * mvMaxReward r :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (le_mvMaxReward r s a)
            (mul_nonneg ((isProbDist_policyStationary hPπ).nonneg s) (hπ.nonneg s a))
    _ = mvMaxReward r := by
        simp_rw [← Finset.sum_mul,
          show ∑ s : S, ∑ a : A, policyStateActionOccupancy hPπ (s, a) = 1 from by
            simpa only [Fintype.sum_prod_type] using sum_policyStateActionOccupancy hπ hPπ,
          one_mul]

/-- Every deterministic stationary policy mean lies in `[mvMinReward r, mvMaxReward r]`. -/
theorem mvMean_mem_Icc {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (d : S → A) :
    mvMean hU r d ∈ Set.Icc (mvMinReward r) (mvMaxReward r) :=
  ⟨mvMinReward_le_mvStochMean r (isStochasticMatrix_deterministicPolicyMatrix d)
      (hU.isUnichain_deterministic d),
    mvStochMean_le_mvMaxReward r (isStochasticMatrix_deterministicPolicyMatrix d)
      (hU.isUnichain_deterministic d)⟩

/-- Lower bound `mvGenOptVal hU β w r ≤ mvPseudoGenOptVal hU β w r y` when `0 ≤ β`. -/
theorem mvGenOptVal_le_mvPseudoGenOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) (y : ℝ) :
    mvGenOptVal hU β w r ≤ mvPseudoGenOptVal hU β w r y := by
  let dy := optimalAvgGreedyRule hU (mvAuxCost β w r y)
  calc mvGenOptVal hU β w r
      ≤ mvGenObj hU β w r dy := mvGenOptVal_le hU β w r dy
    _ ≤ mvGenObj hU β w r dy + β * (y - mvMean hU r dy) ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hβ (sq_nonneg _))
    _ = mvPseudoGenObj hU β w r dy y := (mvPseudoGenObj_eq hU β w r dy y).symm
    _ = mvPseudoGenOptVal hU β w r y := mvPseudoGenOptVal_optimalAvgGreedyRule hU β w r y

/-- **Bilevel MDP equivalence over `ℝ` (general `(β, w)`):** for `0 ≤ β`, `mvGenOptVal hU β w r`
is the minimum of `y ↦ mvPseudoGenOptVal hU β w r y` over `ℝ`. -/
theorem isLeast_range_mvPseudoGenOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) :
    IsLeast (Set.range (mvPseudoGenOptVal hU β w r)) (mvGenOptVal hU β w r) := by
  obtain ⟨dstar, hdstar⟩ := exists_mvGenObj_eq_mvGenOptVal hU β w r
  refine ⟨⟨mvMean hU r dstar, le_antisymm
    ((mvPseudoGenOptVal_le hU β w r dstar _).trans_eq
      ((mvPseudoGenObj_mvMean hU β w r dstar).trans hdstar))
    (mvGenOptVal_le_mvPseudoGenOptVal hU hβ w r _)⟩,
    by rintro _ ⟨y, rfl⟩; exact mvGenOptVal_le_mvPseudoGenOptVal hU hβ w r y⟩

/-- **Bounded bilevel equivalence over `[mvMinReward r, mvMaxReward r]` (general `(β, w)`):**
for `0 ≤ β`, `mvGenOptVal hU β w r` is attained on `Set.Icc (mvMinReward r) (mvMaxReward r)`. -/
theorem isLeast_image_mvPseudoGenOptVal_Icc {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) :
    IsLeast (mvPseudoGenOptVal hU β w r '' Set.Icc (mvMinReward r) (mvMaxReward r))
      (mvGenOptVal hU β w r) := by
  obtain ⟨dstar, hdstar⟩ := exists_mvGenObj_eq_mvGenOptVal hU β w r
  refine ⟨⟨mvMean hU r dstar, mvMean_mem_Icc hU r dstar, le_antisymm
    ((mvPseudoGenOptVal_le hU β w r dstar _).trans_eq
      ((mvPseudoGenObj_mvMean hU β w r dstar).trans hdstar))
    (mvGenOptVal_le_mvPseudoGenOptVal hU hβ w r _)⟩,
    by rintro _ ⟨y, _, rfl⟩; exact mvGenOptVal_le_mvPseudoGenOptVal hU hβ w r y⟩

/-- **Bilevel MDP equivalence over `ℝ` (`w = 1`):** for `0 ≤ β`, `mvOptVal hU β r` is the global
minimum of `y ↦ mvPseudoOptVal hU β r y` over `ℝ`. -/
theorem isLeast_range_mvPseudoOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) :
    IsLeast (Set.range (mvPseudoOptVal hU β r)) (mvOptVal hU β r) :=
  isLeast_range_mvPseudoGenOptVal hU hβ 1 r

/-- **Bounded bilevel equivalence over `[mvMinReward r, mvMaxReward r]` (`w = 1`):** for
`0 ≤ β`, `mvOptVal hU β r` is the minimum of `y ↦ mvPseudoOptVal hU β r y` over
`Set.Icc (mvMinReward r) (mvMaxReward r)`. -/
theorem isLeast_image_mvPseudoOptVal_Icc {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) :
    IsLeast (mvPseudoOptVal hU β r '' Set.Icc (mvMinReward r) (mvMaxReward r))
      (mvOptVal hU β r) :=
  isLeast_image_mvPseudoGenOptVal_Icc hU hβ 1 r

/-- **Mean-range bilevel equivalence (`w = 1`):** for `0 ≤ β`, `mvOptVal hU β r` is the
minimum of `y ↦ mvPseudoOptVal hU β r y` over the policy-mean range `Set.range (mvMean hU r)`.
-/
theorem isLeast_image_mvPseudoOptVal_meanRange {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) :
    IsLeast (mvPseudoOptVal hU β r '' Set.range (mvMean hU r)) (mvOptVal hU β r) := by
  obtain ⟨dstar, hdstar⟩ := exists_mvObj_eq_mvOptVal hU β r
  refine ⟨⟨mvMean hU r dstar, ⟨dstar, rfl⟩, le_antisymm
    ((mvPseudoOptVal_le hU β r dstar _).trans_eq ((mvPseudoObj_mvMean hU β r dstar).trans hdstar))
    (mvGenOptVal_le_mvPseudoGenOptVal hU hβ 1 r _)⟩, ?_⟩
  rintro _ ⟨y, _, rfl⟩; exact mvGenOptVal_le_mvPseudoGenOptVal hU hβ 1 r y

/-- **Bilevel minimizer recovery:** for `0 ≤ β`, if `(dstar, ystar)` attains
`mvPseudoObj hU β r dstar ystar = mvOptVal hU β r`, then `dstar` is optimal for
`mvObj hU β r`, and `ystar = mvMean hU r dstar` whenever `0 < β`. -/
theorem bilevel_minimizer_spec {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) {dstar : S → A} {ystar : ℝ}
    (hopt : mvPseudoObj hU β r dstar ystar = mvOptVal hU β r) :
    mvObj hU β r dstar = mvOptVal hU β r ∧ (0 < β → ystar = mvMean hU r dstar) := by
  have hle : mvOptVal hU β r ≤ mvObj hU β r dstar := mvOptVal_le hU β r dstar
  have hdecomp : mvPseudoObj hU β r dstar ystar =
      mvObj hU β r dstar + β * (ystar - mvMean hU r dstar) ^ 2 :=
    mvPseudoObj_eq hU β r dstar ystar
  have hsq : 0 ≤ β * (ystar - mvMean hU r dstar) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have hobj : mvObj hU β r dstar = mvOptVal hU β r := by linarith
  refine ⟨hobj, fun hβpos ↦ ?_⟩
  have hprod : β * (ystar - mvMean hU r dstar) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left hβpos.ne'))

/-- **Deterministic optimality over all randomized policies (general `(β, w)`):** for `0 ≤ β`,
`mvGenOptVal hU β w r` minimizes `mvStochGenObj` across all row-stochastic policies `π`. -/
theorem isLeast_mvStochGenObj_of_nonneg {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) :
    IsLeast {v : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      v = mvStochGenObj β w r (hU.isUnichain_stochastic hπ)} (mvGenOptVal hU β w r) := by
  obtain ⟨dstar, hdstar⟩ := exists_mvGenObj_eq_mvGenOptVal hU β w r
  refine ⟨⟨deterministicPolicyMatrix dstar, isStochasticMatrix_deterministicPolicyMatrix dstar,
      hdstar.symm⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  let hPπ := hU.isUnichain_stochastic hπ
  exact (mvGenOptVal_le_mvPseudoGenOptVal hU hβ w r _).trans
    ((mvPseudoGenOptVal_le_stochastic hU β w r hπ _).trans_eq
      (by rw [mvStochPseudoGenObj_eq β w r hπ hPπ, sub_self, sq, mul_zero, mul_zero, add_zero]))

/-- **Deterministic optimality over all randomized policies (`w = 1`):** for `0 ≤ β`,
`mvOptVal hU β r` minimizes `mvStochObj` across all row-stochastic stationary policies `π`. -/
theorem isLeast_mvStochObj_of_nonneg {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) :
    IsLeast {v : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      v = mvStochObj β r (hU.isUnichain_stochastic hπ)} (mvOptVal hU β r) :=
  isLeast_mvStochGenObj_of_nonneg hU hβ 1 r

/-- **Augmented occupancy LP optimality (general `(β, w)`):** for `0 ≤ β`, `mvGenOptVal hU β w r`
minimizes the mean-variance occupancy functional over primal-feasible flows `x` of
`unichainOccupancyLPMatrix P`. -/
theorem isLeast_mvGenObj_unichainOccupancyLP {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) :
    IsLeast
      ((fun x : S × A → ℝ ↦
        β * ((fun sa : S × A ↦ (r sa.1 sa.2 - Function.uncurry r ⬝ᵥ x) ^ 2) ⬝ᵥ x) -
          w * (Function.uncurry r ⬝ᵥ x)) ''
        {x : S × A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x})
      (mvGenOptVal hU β w r) := by
  obtain ⟨⟨πstar, hπstar, hstar⟩, hmin⟩ := isLeast_mvStochGenObj_of_nonneg hU hβ w r
  let hPstar := hU.isUnichain_stochastic hπstar
  have hobj_eq {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
      β * ((fun sa : S × A ↦ (r sa.1 sa.2 -
          Function.uncurry r ⬝ᵥ policyStateActionOccupancy hPπ) ^ 2) ⬝ᵥ
          policyStateActionOccupancy hPπ) -
        w * (Function.uncurry r ⬝ᵥ policyStateActionOccupancy hPπ) =
        mvStochGenObj β w r hPπ := by
    rw [← mvStochMean_eq_dotProduct_occupancy, ← mvStochVar_eq_dotProduct_occupancy,
      mvStochGenObj_def]
  refine ⟨⟨policyStateActionOccupancy hPstar,
      isPrimalFeasible_policyStateActionOccupancy hU.isMDPTransitionKernel hπstar hPstar,
      (hobj_eq hPstar).trans hstar.symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨π, hπ, rfl⟩ := exists_isStochasticMatrix_occupancy_eq_of_isPrimalFeasible hU hx
  rw [show (fun x ↦ β * ((fun sa : S × A ↦ (r sa.1 sa.2 - Function.uncurry r ⬝ᵥ x) ^ 2) ⬝ᵥ x) -
      w * (Function.uncurry r ⬝ᵥ x)) (policyStateActionOccupancy _) =
      mvStochGenObj β w r (hU.isUnichain_stochastic hπ) from hobj_eq _]
  exact hmin ⟨π, hπ, rfl⟩

/-- **Augmented occupancy LP optimality (`w = 1`):** for `0 ≤ β`, `mvOptVal hU β r` minimizes the
mean-variance occupancy functional over primal-feasible flows `x` of `unichainOccupancyLPMatrix P`.
-/
theorem isLeast_mvObj_unichainOccupancyLP {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) :
    IsLeast
      ((fun x : S × A → ℝ ↦
        β * ((fun sa : S × A ↦ (r sa.1 sa.2 - Function.uncurry r ⬝ᵥ x) ^ 2) ⬝ᵥ x) -
          (Function.uncurry r ⬝ᵥ x)) ''
        {x : S × A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x})
      (mvOptVal hU β r) := by
  simpa only [one_mul, mvGenOptVal_one_right] using isLeast_mvGenObj_unichainOccupancyLP hU hβ 1 r

/-- Infimum formulation of `isLeast_mvObj_unichainOccupancyLP` over primal-feasible flows `x`. -/
theorem mvOptVal_eq_sInf_unichainOccupancyLP {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) :
    mvOptVal hU β r = sInf
      ((fun x : S × A → ℝ ↦
        β * ((fun sa : S × A ↦ (r sa.1 sa.2 - Function.uncurry r ⬝ᵥ x) ^ 2) ⬝ᵥ x) -
          (Function.uncurry r ⬝ᵥ x)) ''
        {x : S × A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x}) :=
  (isLeast_mvObj_unichainOccupancyLP hU hβ r).csInf_eq.symm

/-- **Pure steady-state variance minimization (bilevel equivalence):** at `β = 1, w = 0`, the
minimum deterministic variance `mvGenOptVal hU 1 0 r` equals the infimum of the pseudo-variance
MDP value over both `ℝ` and `[mvMinReward r, mvMaxReward r]`. -/
theorem mvGenOptVal_zero_right_eq_inf_pseudo {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) :
    mvGenOptVal hU 1 0 r = sInf (Set.range (mvPseudoGenOptVal hU 1 0 r)) ∧
      mvGenOptVal hU 1 0 r =
        sInf (mvPseudoGenOptVal hU 1 0 r '' Set.Icc (mvMinReward r) (mvMaxReward r)) :=
  ⟨(isLeast_range_mvPseudoGenOptVal hU zero_le_one 0 r).csInf_eq.symm,
    (isLeast_image_mvPseudoGenOptVal_Icc hU zero_le_one 0 r).csInf_eq.symm⟩

/-- **Deterministic optimality for pure variance minimization:** `mvGenOptVal hU 1 0 r` minimizes
steady-state variance `mvStochVar` across all randomized stationary policies `π`. -/
theorem isLeast_mvStochVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) :
    IsLeast {v : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      v = mvStochVar r (hU.isUnichain_stochastic hπ)} (mvGenOptVal hU 1 0 r) := by
  simpa only [mvStochGenObj_zero_right] using isLeast_mvStochGenObj_of_nonneg hU zero_le_one 0 r

end BilevelEquivalence

/-! ### 5. Concrete `[Nontrivial]` `Fin 2 × Bool` Witnesses -/

section Witnesses

/-- Two-state, two-action unichain MDP kernel on `Fin 2 × Bool`: action `true` jumps uniformly
`(1/2, 1/2)` from either state, while action `false` jumps deterministically to state `1`. -/
noncomputable def posMvMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun _ a s' ↦ if a then 1 / 2 else (if s' = 1 then 1 else 0)

lemma posMvMDP_def :
    posMvMDP = fun _ a s' ↦ if a then (1 / 2 : ℝ) else (if s' = 1 then 1 else 0) := rfl

@[simp, grind =]
lemma posMvMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    posMvMDP s a s' = if a then 1 / 2 else (if s' = 1 then 1 else 0) := rfl

/-- Reward function on `Fin 2 × Bool` separating deterministic policies in mean and variance. -/
def posMvReward : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 then 0 else (if a then 4 else 1)

lemma posMvReward_def :
    posMvReward = fun s a ↦ if s = 0 then (0 : ℝ) else (if a then 4 else 1) := rfl

@[simp, grind =]
lemma posMvReward_apply (s : Fin 2) (a : Bool) :
    posMvReward s a = if s = 0 then 0 else (if a then 4 else 1) := rfl

/-- `posMvMDP` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_posMvMDP : IsMDPTransitionKernel posMvMDP := by
  rw [isMDPTransitionKernel_iff]
  exact fun a ↦ ⟨fun s s' ↦ by fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [posMvMDP],
    fun s ↦ by fin_cases s <;> cases a <;> norm_num [posMvMDP, Fin.sum_univ_two]⟩

/-- Positive `[Nontrivial]` witness: `posMvMDP` is a unichain MDP. -/
theorem isUnichainMDP_posMvMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ IsUnichainMDP posMvMDP := by
  refine ⟨inferInstance, inferInstance, isMDPTransitionKernel_posMvMDP, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_posMvMDP
    (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨1, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  fin_cases x <;> cases hd : d _ <;> norm_num [posMvMDP, hd]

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
        posMvMDP, hd0, hd1]
  exact (eq_policyStationary hPd hprob hstat).symm

private lemma posMvMDP_mvMean_val (d : Fin 2 → Bool) :
    mvMean isUnichainMDP_posMvMDP.2.2 posMvReward d =
      if d 1 then (if d 0 then (2 : ℝ) else 8 / 3) else 1 := by
  rw [mvMean_eq_sum, posMvMDP_stationary]
  cases hd0 : d 0 <;> cases hd1 : d 1 <;>
    norm_num [Fin.sum_univ_two, posMvReward, hd0, hd1]

private lemma posMvMDP_mvVar_val (d : Fin 2 → Bool) :
    mvVar isUnichainMDP_posMvMDP.2.2 posMvReward d =
      if d 1 then (if d 0 then (4 : ℝ) else 32 / 9) else 0 := by
  rw [mvVar_eq_sum, posMvMDP_mvMean_val, posMvMDP_stationary]
  cases hd0 : d 0 <;> cases hd1 : d 1 <;>
    norm_num [Fin.sum_univ_two, posMvReward, hd0, hd1]

/-- **Positive `[Nontrivial]` `Fin 2 × Bool` witness:** `posMvMDP` has policies with distinct
means (`1`, `2`, `8/3`) and distinct variances (`0`, `4`, `32/9`), explicit variance distortion, and
interior bilevel attainment at `8/3 ∈ [mvMinReward posMvReward, mvMaxReward posMvReward] = [0, 4]`.
-/
theorem posMvMDP_witness :
    let hU := isUnichainMDP_posMvMDP.2.2
    let d₁ : Fin 2 → Bool := fun _ ↦ true
    let d₂ : Fin 2 → Bool := fun s ↦ decide (s ≠ 0)
    let d₃ : Fin 2 → Bool := fun _ ↦ false
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      mvMean hU posMvReward d₃ = 1 ∧ mvMean hU posMvReward d₁ = 2 ∧
      mvMean hU posMvReward d₂ = 8 / 3 ∧
      mvVar hU posMvReward d₃ = 0 ∧ mvVar hU posMvReward d₁ = 4 ∧
      mvVar hU posMvReward d₂ = 32 / 9 ∧
      mvPseudoVar hU posMvReward d₁ 3 - mvVar hU posMvReward d₁ = (3 - 2) ^ 2 ∧
      mvMinReward posMvReward = 0 ∧ mvMaxReward posMvReward = 4 ∧
      mvOptVal hU (1 / 4) posMvReward = -(16 / 9) ∧
      (8 / 3 : ℝ) ∈ Set.Icc (mvMinReward posMvReward) (mvMaxReward posMvReward) ∧
      mvPseudoOptVal hU (1 / 4) posMvReward (8 / 3) = mvOptVal hU (1 / 4) posMvReward := by
  dsimp only
  let hU := isUnichainMDP_posMvMDP.2.2
  let d₁ : Fin 2 → Bool := fun _ ↦ true
  let d₂ : Fin 2 → Bool := fun s ↦ decide (s ≠ 0)
  let d₃ : Fin 2 → Bool := fun _ ↦ false
  have hm1 : mvMean hU posMvReward d₁ = 2 := by rw [posMvMDP_mvMean_val]; simp [d₁]
  have hm2 : mvMean hU posMvReward d₂ = 8 / 3 := by rw [posMvMDP_mvMean_val]; simp [d₂]
  have hm3 : mvMean hU posMvReward d₃ = 1 := by rw [posMvMDP_mvMean_val]; simp [d₃]
  have hv1 : mvVar hU posMvReward d₁ = 4 := by rw [posMvMDP_mvVar_val]; simp [d₁]
  have hv2 : mvVar hU posMvReward d₂ = 32 / 9 := by rw [posMvMDP_mvVar_val]; simp [d₂]
  have hv3 : mvVar hU posMvReward d₃ = 0 := by rw [posMvMDP_mvVar_val]; simp [d₃]
  have hdist : mvPseudoVar hU posMvReward d₁ 3 - mvVar hU posMvReward d₁ = (3 - 2) ^ 2 := by
    rw [mvPseudoVar_sub_mvVar, hm1]
  have hmin : mvMinReward posMvReward = 0 := by
    refine le_antisymm (mvMinReward_le posMvReward 0 false) ?_
    rw [mvMinReward_eq_inf']; refine Finset.le_inf' _ _ fun sa _ ↦ ?_
    rcases sa with ⟨s, a⟩; fin_cases s <;> cases a <;> norm_num [posMvReward]
  have hmax : mvMaxReward posMvReward = 4 := by
    refine le_antisymm ?_ (le_mvMaxReward posMvReward 1 true)
    rw [mvMaxReward_eq_sup']; refine Finset.sup'_le _ _ fun sa _ ↦ ?_
    rcases sa with ⟨s, a⟩; fin_cases s <;> cases a <;> norm_num [posMvReward]
  have hobj (d : Fin 2 → Bool) : -(16 / 9 : ℝ) ≤ mvObj hU (1 / 4) posMvReward d := by
    rw [mvObj_eq_sub, posMvMDP_mvMean_val, posMvMDP_mvVar_val]
    cases hd0 : d 0 <;> cases hd1 : d 1 <;> norm_num [hd0, hd1]
  have hd2_obj : mvObj hU (1 / 4) posMvReward d₂ = -(16 / 9) := by
    rw [mvObj_eq_sub, hm2, hv2]; norm_num
  have hopt : mvOptVal hU (1 / 4) posMvReward = -(16 / 9) :=
    le_antisymm ((mvOptVal_le hU (1 / 4) posMvReward d₂).trans_eq hd2_obj)
      (by obtain ⟨dstar, hdstar⟩ := exists_mvObj_eq_mvOptVal hU (1 / 4) posMvReward
          exact hdstar ▸ hobj dstar)
  have hps : mvPseudoOptVal hU (1 / 4) posMvReward (8 / 3) = mvOptVal hU (1 / 4) posMvReward :=
    le_antisymm ((mvPseudoOptVal_le hU (1 / 4) posMvReward d₂ (8 / 3)).trans_eq
      (by rw [← hm2, mvPseudoObj_mvMean, hd2_obj, hopt]))
      (mvGenOptVal_le_mvPseudoGenOptVal hU (by norm_num) 1 posMvReward (8 / 3))
  refine ⟨inferInstance, inferInstance, hm3, hm1, hm2, hv3, hv1, hv2, hdist, hmin, hmax, hopt,
    ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩, hps⟩

/-- Reset-to-`0` unichain MDP kernel on `Fin 2 × Bool` for the `β = -1` sharpness witness. -/
def negMvMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun _ _ s' ↦ if s' = 0 then 1 else 0

lemma negMvMDP_def :
    negMvMDP = fun _ _ s' ↦ if s' = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma negMvMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    negMvMDP s a s' = if s' = 0 then 1 else 0 := rfl

/-- Action-dependent reward on `Fin 2 × Bool` (`4` on `(0, true)`, `0` otherwise). -/
def negMvReward : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 ∧ a = true then 4 else 0

lemma negMvReward_def :
    negMvReward = fun s a ↦ if s = 0 ∧ a = true then (4 : ℝ) else 0 := rfl

@[simp, grind =]
lemma negMvReward_apply (s : Fin 2) (a : Bool) :
    negMvReward s a = if s = 0 ∧ a = true then 4 else 0 := rfl

/-- `negMvMDP` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_negMvMDP : IsMDPTransitionKernel negMvMDP := by
  rw [isMDPTransitionKernel_iff]
  exact fun a ↦ ⟨fun s s' ↦ by fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [negMvMDP],
    fun s ↦ by fin_cases s <;> cases a <;> norm_num [negMvMDP, Fin.sum_univ_two]⟩

/-- `negMvMDP` is a `[Nontrivial]` unichain MDP. -/
theorem isUnichainMDP_negMvMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ IsUnichainMDP negMvMDP := by
  refine ⟨inferInstance, inferInstance, isMDPTransitionKernel_negMvMDP, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_negMvMDP
    (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]; norm_num [negMvMDP]

/-- For `β < 0`, `y ↦ mvPseudoOptVal hU β r y` is unbounded below on `ℝ`. -/
theorem not_bddBelow_range_mvPseudoOptVal_of_neg {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : β < 0)
    (r : S → A → ℝ) :
    ¬ BddBelow (Set.range (mvPseudoOptVal hU β r)) := by
  rintro ⟨M, hM⟩
  let d : S → A := fun _ ↦ Classical.arbitrary A
  let c : ℝ := mvObj hU β r d
  let k : ℝ := max 1 ((c - M + 1) / (-β))
  let y : ℝ := mvMean hU r d + k
  have hk1 : 1 ≤ k := le_max_left _ _
  have hβneg : 0 < -β := neg_pos.mpr hβ
  have hk2 : c - M + 1 ≤ (-β) * k := (div_le_iff₀' hβneg).mp (le_max_right _ _)
  have hsq : k ≤ k ^ 2 := by nlinarith
  have hle : M ≤ mvPseudoOptVal hU β r y := hM ⟨y, rfl⟩
  have hup : mvPseudoOptVal hU β r y ≤ mvPseudoObj hU β r d y := mvPseudoOptVal_le hU β r d y
  rw [mvPseudoObj_eq, show y - mvMean hU r d = k by simp [y]] at hup
  have hlt : c + β * k ^ 2 < M := by
    have : (-β) * k ≤ (-β) * k ^ 2 := mul_le_mul_of_nonneg_left hsq hβneg.le; linarith
  dsimp only [c] at hlt; linarith

private lemma negMvMDP_stationary {π : Matrix (Fin 2) Bool ℝ} (hπ : IsStochasticMatrix π) :
    let hPπ := isUnichainMDP_negMvMDP.2.2.isUnichain_stochastic hπ
    policyStationary hPπ = fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0 := by
  dsimp only
  let hPπ := isUnichainMDP_negMvMDP.2.2.isUnichain_stochastic hπ
  let ν : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hprob : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix negMvMDP π) ν := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    fin_cases j
    · simp only [ν, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero,
        mdpPolicyTransitionMatrix_apply, negMvMDP, one_mul, zero_mul]
      simpa [Fintype.sum_bool] using hπ.row_sum 0
    · simp [ν, mdpPolicyTransitionMatrix_apply, negMvMDP]
  exact (eq_policyStationary hPπ hprob hstat).symm

/-- **Negative sharpness witness (`β = -1 < 0`) on `Fin 2 × Bool`:** for `negMvMDP` and
`negMvReward` at `β = -1`, `Set.range (mvPseudoOptVal hU (-1) negMvReward)` is not bounded below
and `uniformPolicyMatrix` strictly outperforms every deterministic policy (`-6 < -4`). -/
theorem negMvMDP_sharpness_witness :
    let hU := isUnichainMDP_negMvMDP.2.2
    let π : Matrix (Fin 2) Bool ℝ := uniformPolicyMatrix
    let hπ : IsStochasticMatrix π := isStochasticMatrix_uniformPolicyMatrix
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      ¬ BddBelow (Set.range (mvPseudoOptVal hU (-1) negMvReward)) ∧
      mvOptVal hU (-1) negMvReward = -4 ∧
      mvStochObj (-1) negMvReward (hU.isUnichain_stochastic hπ) = -6 ∧
      mvStochObj (-1) negMvReward (hU.isUnichain_stochastic hπ) <
        mvOptVal hU (-1) negMvReward := by
  dsimp only
  let hU := isUnichainMDP_negMvMDP.2.2
  let π : Matrix (Fin 2) Bool ℝ := uniformPolicyMatrix
  let hπ : IsStochasticMatrix π := isStochasticMatrix_uniformPolicyMatrix
  let hPπ := hU.isUnichain_stochastic hπ
  have hdet (d : Fin 2 → Bool) :
      mvObj hU (-1) negMvReward d = if d 0 then (-4 : ℝ) else 0 := by
    have hm : mvMean hU negMvReward d = if d 0 then (4 : ℝ) else 0 := by
      rw [mvMean_eq_sum, negMvMDP_stationary (isStochasticMatrix_deterministicPolicyMatrix d)]
      cases hd0 : d 0 <;> norm_num [Fin.sum_univ_two, negMvReward, hd0]
    have hv : mvVar hU negMvReward d = 0 := by
      rw [mvVar_eq_sum, negMvMDP_stationary (isStochasticMatrix_deterministicPolicyMatrix d), hm]
      cases hd0 : d 0 <;> norm_num [Fin.sum_univ_two, negMvReward, hd0]
    rw [mvObj_eq_sub, hm, hv]; cases hd0 : d 0 <;> norm_num
  have hopt : mvOptVal hU (-1) negMvReward = -4 := by
    refine le_antisymm
      ((mvOptVal_le hU (-1) negMvReward (fun _ ↦ true)).trans_eq (by rw [hdet]; simp)) ?_
    obtain ⟨dstar, hdstar⟩ := exists_mvObj_eq_mvOptVal hU (-1) negMvReward
    rw [← hdstar, hdet]; cases hdstar0 : dstar 0 <;> norm_num
  have hmean_π : mvStochMean negMvReward hPπ = 2 := by
    rw [mvStochMean_eq_sum]
    simp_rw [policyStateActionOccupancy_apply, negMvMDP_stationary hπ, π, uniformPolicyMatrix_apply]
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, negMvReward]
  have hvar_π : mvStochVar negMvReward hPπ = 4 := by
    rw [mvStochVar_eq_sum]
    simp_rw [policyStateActionOccupancy_apply, negMvMDP_stationary hπ, hmean_π, π,
      uniformPolicyMatrix_apply]
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, negMvReward]
  have hobj_π : mvStochObj (-1) negMvReward hPπ = -6 := by
    rw [mvStochObj_def, mvStochGenObj_def, hmean_π, hvar_π]; norm_num
  refine ⟨inferInstance, inferInstance,
    not_bddBelow_range_mvPseudoOptVal_of_neg hU (by norm_num) negMvReward,
    hopt, hobj_π, by linarith⟩

end Witnesses

end Papers.arxiv_2302_13710
