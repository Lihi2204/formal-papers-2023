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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ParametricLP
public import Papers.arxiv_2302_13710.MeanVarianceMDP

/-!
# Parametric LP Sensitivity, Piecewise Quadratic Value Curve, and Fixed Points
(Xia–Ma, arXiv:2302.13710)

Formalization of the parametric linear programming sensitivity analysis, fundamental-matrix /
Poisson reduced-cost formulas, critical-point interval partitions, piecewise quadratic value curve,
fixed-point optimality conditions, and sharp counterexamples from Section 3 (lines 448–661) of
Li Xia and Shuai Ma, *"Global Algorithms for Mean-Variance Optimization in Markov Decision
Processes"* (`arXiv:2302.13710`, `Global_MV_MDP_v12.tex`).

## Main declarations

* **Parametric LP reformulation of `M(y)`:**
  `Papers.arxiv_2302_13710.mvBaseCost`, `Papers.arxiv_2302_13710.mvSlopeCost`,
  `Papers.arxiv_2302_13710.mvAuxCost_eq_linear_add_const`,
  `Papers.arxiv_2302_13710.mvPseudoGenOptVal_sub_sq_eq_optimalAverageCost`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_sub_sq_eq_optimalAverageCost`,
  `Papers.arxiv_2302_13710.isLeast_mvPseudoOptVal_unichainOccupancyLP`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_eq_sInf_unichainOccupancyLP`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_sub_sq_eq_paramLPVal`.
* **Basis matrix, fundamental matrix, reduced costs, and Remark 2:**
  `Papers.arxiv_2302_13710.mvPotential_base_eq_inv_transpose_basis`,
  `Papers.arxiv_2302_13710.mvPotential_base_eq_fundamental_mulVec`,
  `Papers.arxiv_2302_13710.mvPotential_slope_eq_inv_transpose_basis`,
  `Papers.arxiv_2302_13710.mvPotential_slope_eq_fundamental_mulVec`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvBaseCost_eq_basis`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvSlopeCost_eq_basis`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvAuxCost`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvAuxCost_deterministic`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvBaseCost_eq`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvSlopeCost_eq`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvBaseCost_eq_neg_advantage`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvSlopeCost_eq_neg_advantage`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvAuxCost_eq_neg_advantage`,
  `Papers.arxiv_2302_13710.unichainAdvantage_mvAuxCost_lt_zero_iff`,
  `Papers.arxiv_2302_13710.isDualFeasible_mvAuxCost_iff`,
  `Papers.arxiv_2302_13710.isDualFeasible_mvAuxCost_deterministic_iff`,
  `Papers.arxiv_2302_13710.unichainParamLower_mvCost_eq_bot_iff`,
  `Papers.arxiv_2302_13710.unichainParamUpper_mvCost_eq_top_iff`,
  `Papers.arxiv_2302_13710.unichainParamLower_mvCost_le_iff`,
  `Papers.arxiv_2302_13710.le_unichainParamUpper_mvCost_iff`,
  `Papers.arxiv_2302_13710.unichainParamLower_mvCost_eq_coe`,
  `Papers.arxiv_2302_13710.unichainParamUpper_mvCost_eq_coe`.
* **Critical-point interval partitions:**
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_ereal`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_Icc_of_le`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_Icc`.
* **Piecewise quadratic curve, continuity, and piece convexity:**
  `Papers.arxiv_2302_13710.mvPseudoOptVal_eq_inf'_quadratic`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_eq_quadratic_on_piece`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_quadratic_ereal`,
  `Papers.arxiv_2302_13710.continuous_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.convexOn_mvPseudoOptVal_of_attained`,
  `Papers.arxiv_2302_13710.convexOn_mvPseudoOptVal_Icc_piece`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_convex_quadratic_Icc`,
  `Papers.arxiv_2302_13710.concaveOn_mvPseudoOptVal_sub_sq`.
* **Fixed-point necessary condition and critical-point non-local-minima:**
  `Papers.arxiv_2302_13710.eq_mvMean_of_isLocalMin_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.eq_mvMean_of_isMinOn_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.not_isLocalMin_of_critical_left_fixedPoint`,
  `Papers.arxiv_2302_13710.not_isLocalMin_of_critical_right_fixedPoint`.
* **Concrete `[Nontrivial]` `Fin 2 × Bool` counterexamples and critical-switch witness:**
  `Papers.arxiv_2302_13710.nonConvexCurveReward`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_nonConvexCurve_eval`,
  `Papers.arxiv_2302_13710.not_convexOn_mvPseudoOptVal_nonConvexCurve`,
  `Papers.arxiv_2302_13710.invertedTriangleReward`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_invertedTriangle_eval`,
  `Papers.arxiv_2302_13710.invertedTriangle_fixedPoint_not_localMin`,
  `Papers.arxiv_2302_13710.posMvMDP_critical_switch_witness`.

## Source correspondence

Corresponds to `Global_MV_MDP_v12.tex`, Section 3 (lines 448–661):

* `\label{lemma2SA}` (lines 450–456, 510–526):
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_Icc`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_Icc_of_le`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_ereal`.
* `\label{eq_LP}` and `\label{eq_PLP}` (lines 458–486):
  `Papers.arxiv_2302_13710.mvBaseCost`, `Papers.arxiv_2302_13710.mvSlopeCost`,
  `Papers.arxiv_2302_13710.mvAuxCost_eq_linear_add_const`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_sub_sq_eq_optimalAverageCost`,
  `Papers.arxiv_2302_13710.isLeast_mvPseudoOptVal_unichainOccupancyLP`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_eq_sInf_unichainOccupancyLP`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_sub_sq_eq_paramLPVal`.
* `\label{eq_LPzeta1}`, and `Remark 2` (lines 487–586):
  `Papers.arxiv_2302_13710.mvPotential_base_eq_inv_transpose_basis`,
  `Papers.arxiv_2302_13710.mvPotential_base_eq_fundamental_mulVec`,
  `Papers.arxiv_2302_13710.mvPotential_slope_eq_inv_transpose_basis`,
  `Papers.arxiv_2302_13710.mvPotential_slope_eq_fundamental_mulVec`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvBaseCost_eq_basis`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvSlopeCost_eq_basis`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvAuxCost`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvBaseCost_eq`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvSlopeCost_eq`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvBaseCost_eq_neg_advantage`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvSlopeCost_eq_neg_advantage`,
  `Papers.arxiv_2302_13710.unichainReducedCost_mvAuxCost_eq_neg_advantage`,
  `Papers.arxiv_2302_13710.unichainAdvantage_mvAuxCost_lt_zero_iff`,
  `Papers.arxiv_2302_13710.isDualFeasible_mvAuxCost_iff`,
  `Papers.arxiv_2302_13710.unichainParamLower_mvCost_eq_bot_iff`,
  `Papers.arxiv_2302_13710.unichainParamUpper_mvCost_eq_top_iff`,
  `Papers.arxiv_2302_13710.unichainParamLower_mvCost_le_iff`,
  `Papers.arxiv_2302_13710.le_unichainParamUpper_mvCost_iff`,
  `Papers.arxiv_2302_13710.unichainParamLower_mvCost_eq_coe`,
  `Papers.arxiv_2302_13710.unichainParamUpper_mvCost_eq_coe`.
* `\label{eq_y23}` and `\label{lemma2}` (lines 588–621):
  `Papers.arxiv_2302_13710.mvPseudoOptVal_eq_inf'_quadratic`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_eq_quadratic_on_piece`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_quadratic_ereal`,
  `Papers.arxiv_2302_13710.continuous_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.convexOn_mvPseudoOptVal_Icc_piece`,
  `Papers.arxiv_2302_13710.exists_critical_intervals_mvPseudoOptVal_convex_quadratic_Icc`,
  `Papers.arxiv_2302_13710.concaveOn_mvPseudoOptVal_sub_sq`,
  `Papers.arxiv_2302_13710.not_convexOn_mvPseudoOptVal_nonConvexCurve`,
  `Papers.arxiv_2302_13710.posMvMDP_critical_switch_witness`.
* `\label{eq_fixedpoint}` (lines 632–661):
  `Papers.arxiv_2302_13710.eq_mvMean_of_isLocalMin_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.eq_mvMean_of_isMinOn_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.not_isLocalMin_of_critical_left_fixedPoint`,
  `Papers.arxiv_2302_13710.not_isLocalMin_of_critical_right_fixedPoint`,
  `Papers.arxiv_2302_13710.invertedTriangle_fixedPoint_not_localMin`.

## Formalization notes

* **Global non-convexity of `mvPseudoOptVal` in `\label{lemma2}` (lines 616–620):** Lemma 2 in
  `Global_MV_MDP_v12.tex` states that `\tilde{\eta}^*(y)` is a
  "convex piecewise quadratic function and continuous in `y`". While each critical-interval piece
  `[y^c_{k-1}, y^c_k]` is indeed a convex quadratic when `0 ≤ β`
  (`convexOn_mvPseudoOptVal_Icc_piece`,
  `exists_critical_intervals_mvPseudoOptVal_convex_quadratic_Icc`), `\tilde{\eta}^*(y)` is the
  pointwise **minimum** (not maximum) of convex quadratics (`mvPseudoOptVal_eq_inf'_quadratic`),
  so `\tilde{\eta}^*(y)` is globally non-convex in general
  (`not_convexOn_mvPseudoOptVal_nonConvexCurve` on `negMvMDP` at `β = 1`, where `f 0 = 0`,
  `f 1 = -1`, yet `f (1 / 2) = 1 / 4 > -1 / 2`). What holds globally without restriction is
  continuity (`continuous_mvPseudoOptVal`) and concavity of the quadratic-subtracted envelope
  `y ↦ mvPseudoOptVal hU β r y - β * y ^ 2` (`concaveOn_mvPseudoOptVal_sub_sq`).
* **Strict positivity `0 < β` in `\label{eq_fixedpoint}` (lines 635–645):** Differentiating
  `mvObj + β * (y - mvMean)^2` yields `2 * β * (y - mvMean) = 0`, which forces `y = mvMean` only
  when `β ≠ 0` (under `0 < β` from the standing mean-variance model). At `β = 0`,
  `mvPseudoOptVal` is constant in `y`, so every `y : ℝ` is a global minimum without satisfying
  `y = mvMean hU r d`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13710

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Matrix Topology

/-! ### 1. Parametric LP Reformulation of `M(y)` -/

section ParametricCostDefs

variable {S A : Type*}

/-- Constant-in-`y` base cost `β * r(s, a)^2 - w * r(s, a)` in the parametric LP decomposition of
`mvAuxCost β w r y`. -/
def mvBaseCost (β w : ℝ) (r : S → A → ℝ) (s : S) (a : A) : ℝ :=
  β * r s a ^ 2 - w * r s a

/-- Definitional equality for `Papers.arxiv_2302_13710.mvBaseCost`. -/
lemma mvBaseCost_def (β w : ℝ) (r : S → A → ℝ) :
    mvBaseCost β w r = fun s a ↦ β * r s a ^ 2 - w * r s a := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_13710.mvBaseCost`. -/
@[simp, grind =]
lemma mvBaseCost_apply (β w : ℝ) (r : S → A → ℝ) (s : S) (a : A) :
    mvBaseCost β w r s a = β * r s a ^ 2 - w * r s a := rfl

/-- Linear-in-`y` perturbation slope cost `-2 * β * r(s, a)` in the parametric LP decomposition of
`mvAuxCost β w r y`. -/
def mvSlopeCost (β : ℝ) (r : S → A → ℝ) (s : S) (a : A) : ℝ :=
  -2 * β * r s a

/-- Definitional equality for `Papers.arxiv_2302_13710.mvSlopeCost`. -/
lemma mvSlopeCost_def (β : ℝ) (r : S → A → ℝ) :
    mvSlopeCost β r = fun s a ↦ -2 * β * r s a := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_13710.mvSlopeCost`. -/
@[simp, grind =]
lemma mvSlopeCost_apply (β : ℝ) (r : S → A → ℝ) (s : S) (a : A) :
    mvSlopeCost β r s a = -2 * β * r s a := rfl

/-- Pointwise affine decomposition of the auxiliary cost:
`mvAuxCost β w r y s a = (mvBaseCost β w r + y • mvSlopeCost β r) s a + β * y ^ 2`. -/
theorem mvAuxCost_eq_linear_add_const (β w : ℝ) (r : S → A → ℝ) (y : ℝ) (s : S) (a : A) :
    mvAuxCost β w r y s a = (mvBaseCost β w r + y • mvSlopeCost β r) s a + β * y ^ 2 := by
  simp only [mvAuxCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mvBaseCost_apply,
    mvSlopeCost_apply]
  ring

end ParametricCostDefs

section ParametricLPReduction

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma policyAverageCost_const_of_isStochasticMatrix {P : S → A → S → ℝ} (α : ℝ)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageCost (fun _ _ ↦ α) hPπ = α := by
  rw [← dotProduct_policyStateActionOccupancy, dotProduct]
  change (∑ sa : S × A, α * policyStateActionOccupancy hPπ sa) = α
  rw [← Finset.mul_sum, sum_policyStateActionOccupancy hπ hPπ, mul_one]

private lemma policyAverageCost_add_const_deterministic {P : S → A → S → ℝ} (c : S → A → ℝ)
    (α : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    policyAverageCost (fun s a ↦ c s a + α) hPd = policyAverageCost c hPd + α := by
  have hc : (fun s a ↦ c s a + α) = c + fun _ _ ↦ α := rfl
  rw [hc, policyAverageCost_add,
    policyAverageCost_const_of_isStochasticMatrix α (isStochasticMatrix_deterministicPolicyMatrix d)
      hPd]

private lemma optimalAverageCost_add_const [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (α : ℝ) :
    optimalAverageCost hU (fun s a ↦ c s a + α) = optimalAverageCost hU c + α := by
  let d₁ := optimalAvgGreedyRule hU c
  let d₂ := optimalAvgGreedyRule hU (fun s a ↦ c s a + α)
  refine le_antisymm ?_ ?_
  · calc optimalAverageCost hU (fun s a ↦ c s a + α)
        ≤ policyAverageCost (fun s a ↦ c s a + α) (hU.isUnichain_deterministic d₁) :=
          optimalAverageCost_le_policyAverageCost hU _
            (isStochasticMatrix_deterministicPolicyMatrix d₁)
      _ = policyAverageCost c (hU.isUnichain_deterministic d₁) + α :=
          policyAverageCost_add_const_deterministic c α _
      _ = optimalAverageCost hU c + α := by rw [policyAverageCost_optimalAvgGreedyRule hU c]
  · have hle : optimalAverageCost hU c ≤ policyAverageCost c (hU.isUnichain_deterministic d₂) :=
      optimalAverageCost_le_policyAverageCost hU c (isStochasticMatrix_deterministicPolicyMatrix d₂)
    calc optimalAverageCost hU c + α
        ≤ policyAverageCost c (hU.isUnichain_deterministic d₂) + α := add_le_add_left hle α
      _ = policyAverageCost (fun s a ↦ c s a + α) (hU.isUnichain_deterministic d₂) :=
          (policyAverageCost_add_const_deterministic c α _).symm
      _ = optimalAverageCost hU (fun s a ↦ c s a + α) :=
          policyAverageCost_optimalAvgGreedyRule hU (fun s a ↦ c s a + α)

variable [Nonempty A]

/-- Parametric average-cost LP reduction (general `(β, w)`): shifting `mvPseudoGenOptVal` by
`- β * y ^ 2` yields the optimal average cost under the affine parametric cost
`mvBaseCost β w r + y • mvSlopeCost β r`. -/
theorem mvPseudoGenOptVal_sub_sq_eq_optimalAverageCost {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (y : ℝ) :
    mvPseudoGenOptVal hU β w r y - β * y ^ 2 =
      optimalAverageCost hU (mvBaseCost β w r + y • mvSlopeCost β r) := by
  have haux : mvAuxCost β w r y =
      fun s a ↦ (mvBaseCost β w r + y • mvSlopeCost β r) s a + β * y ^ 2 :=
    funext fun s ↦ funext fun a ↦ mvAuxCost_eq_linear_add_const β w r y s a
  rw [mvPseudoGenOptVal_def, haux, optimalAverageCost_add_const]
  ring

/-- Parametric average-cost LP reduction (`w = 1`): `mvPseudoOptVal hU β r y - β * y ^ 2` equals
`optimalAverageCost hU (mvBaseCost β 1 r + y • mvSlopeCost β r)`. -/
theorem mvPseudoOptVal_sub_sq_eq_optimalAverageCost {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) (r : S → A → ℝ) (y : ℝ) :
    mvPseudoOptVal hU β r y - β * y ^ 2 =
      optimalAverageCost hU (mvBaseCost β 1 r + y • mvSlopeCost β r) :=
  mvPseudoGenOptVal_sub_sq_eq_optimalAverageCost hU β 1 r y

/-- Augmented occupancy LP characterization of `mvPseudoOptVal hU β r y`:
`mvPseudoOptVal hU β r y` is the minimum of `mvAuxCost β 1 r y ⬝ᵥ x` over all primal-feasible
occupancy vectors `x` of `unichainOccupancyLPMatrix P`. -/
theorem isLeast_mvPseudoOptVal_unichainOccupancyLP {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) (r : S → A → ℝ) (y : ℝ) :
    IsLeast
      ((fun x : S × A → ℝ ↦ Function.uncurry (mvAuxCost β 1 r y) ⬝ᵥ x) ''
        {x : S × A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x})
      (mvPseudoOptVal hU β r y) := by
  rw [mvPseudoOptVal_def, mvPseudoGenOptVal_def]
  exact isLeast_dotProduct_unichainOccupancyLP hU (mvAuxCost β 1 r y)

/-- Infimum formulation of `isLeast_mvPseudoOptVal_unichainOccupancyLP`. -/
theorem mvPseudoOptVal_eq_sInf_unichainOccupancyLP {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) (r : S → A → ℝ) (y : ℝ) :
    mvPseudoOptVal hU β r y = sInf
      ((fun x : S × A → ℝ ↦ Function.uncurry (mvAuxCost β 1 r y) ⬝ᵥ x) ''
        {x : S × A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x}) :=
  (isLeast_mvPseudoOptVal_unichainOccupancyLP hU β r y).csInf_eq.symm

/-- Standard-form parametric LP reformulation:
`mvPseudoOptVal hU β r y - β * y ^ 2` equals `LinearProgramming.paramLPVal` with RHS `1`, base
cost `mvBaseCost β 1 r`, and slope cost `mvSlopeCost β r`. -/
theorem mvPseudoOptVal_sub_sq_eq_paramLPVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    mvPseudoOptVal hU β r y - β * y ^ 2 =
      LinearProgramming.paramLPVal (unichainOccupancyLPMatrix P) 1
        (Function.uncurry (mvBaseCost β 1 r)) (Function.uncurry (mvSlopeCost β r)) y := by
  rw [mvPseudoOptVal_sub_sq_eq_optimalAverageCost, optimalAverageCost_linear_eq_paramLPVal]

end ParametricLPReduction

/-! ### 2. Basis Matrix, Fundamental Matrix, and Relative Advantage Reduced Costs -/

section FundamentalMatrixAndReducedCosts

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Basis-matrix dual multiplier formula for the base cost `mvBaseCost β w r`:
`((B_d)⁻¹)ᵀ *ᵥ (fun s ↦ β * r s (d s)^2 - w * r s (d s))`. -/
theorem mvPotential_base_eq_inv_transpose_basis {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainPotential (mvBaseCost β w r) hPd =
      ((unichainPolicyBasisMatrix P d)⁻¹)ᵀ *ᵥ
        (fun s ↦ β * r s (d s) ^ 2 - w * r s (d s)) := by
  rw [unichainPotential_eq_inv_transpose_basis_mulVec]
  congr 1
  ext s
  rw [mdpPolicyCost_deterministicPolicyMatrix, mvBaseCost_apply]

/-- Generalized fundamental-matrix Poisson formula for the base cost `mvBaseCost β w r`:
`(I - P^d + 1 1ᵀ)⁻¹ *ᵥ (fun s ↦ β * r s (d s)^2 - w * r s (d s))`. -/
theorem mvPotential_base_eq_fundamental_mulVec {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainPotential (mvBaseCost β w r) hPd =
      (1 - mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) +
        Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ
        (fun s ↦ β * r s (d s) ^ 2 - w * r s (d s)) := by
  rw [mvPotential_base_eq_inv_transpose_basis, inv_transpose_unichainPolicyBasisMatrix]

/-- Basis-matrix dual multiplier formula for the slope cost `mvSlopeCost β r`:
`unichainPotential (mvSlopeCost β r) hPd = ((B_d)⁻¹)ᵀ *ᵥ (fun s ↦ -2 * β * r s (d s))`. -/
theorem mvPotential_slope_eq_inv_transpose_basis {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainPotential (mvSlopeCost β r) hPd =
      ((unichainPolicyBasisMatrix P d)⁻¹)ᵀ *ᵥ (fun s ↦ -2 * β * r s (d s)) := by
  rw [unichainPotential_eq_inv_transpose_basis_mulVec]
  congr 1
  ext s
  rw [mdpPolicyCost_deterministicPolicyMatrix, mvSlopeCost_apply]

/-- Generalized fundamental-matrix Poisson formula for the slope cost `mvSlopeCost β r`:
`unichainPotential (mvSlopeCost β r) hPd = (-2 * β) • ((I - P^d + 1 1ᵀ)⁻¹ *ᵥ (fun s ↦ r s (d s)))`.
-/
theorem mvPotential_slope_eq_fundamental_mulVec {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainPotential (mvSlopeCost β r) hPd =
      (-2 * β) • ((1 - mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) +
        Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ (fun s ↦ r s (d s))) := by
  rw [mvPotential_slope_eq_inv_transpose_basis, inv_transpose_unichainPolicyBasisMatrix,
    ← Matrix.mulVec_smul]
  rfl

/-- LP basis reduced-cost representation of the base test coefficients `ζ`:
`unichainReducedCost P (mvBaseCost β w r) (unichainPotential (mvBaseCost β w r) hPd)` in terms of
`(unichainOccupancyLPMatrix P)ᵀ` and `((unichainPolicyBasisMatrix P d)⁻¹)ᵀ`. -/
theorem unichainReducedCost_mvBaseCost_eq_basis {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainReducedCost P (mvBaseCost β w r) (unichainPotential (mvBaseCost β w r) hPd) =
      (unichainOccupancyLPMatrix P)ᵀ *ᵥ (((unichainPolicyBasisMatrix P d)⁻¹)ᵀ *ᵥ
        (fun s ↦ β * r s (d s) ^ 2 - w * r s (d s))) - Function.uncurry (mvBaseCost β w r) := by
  rw [unichainReducedCost_def, mvPotential_base_eq_inv_transpose_basis]

/-- LP basis reduced-cost representation of the slope test coefficients `ζ'`:
`unichainReducedCost P (mvSlopeCost β r) (unichainPotential (mvSlopeCost β r) hPd)` in terms of
`(unichainOccupancyLPMatrix P)ᵀ` and `((unichainPolicyBasisMatrix P d)⁻¹)ᵀ`. -/
theorem unichainReducedCost_mvSlopeCost_eq_basis {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainReducedCost P (mvSlopeCost β r) (unichainPotential (mvSlopeCost β r) hPd) =
      (unichainOccupancyLPMatrix P)ᵀ *ᵥ (((unichainPolicyBasisMatrix P d)⁻¹)ᵀ *ᵥ
        (fun s ↦ -2 * β * r s (d s))) - Function.uncurry (mvSlopeCost β r) := by
  rw [unichainReducedCost_def, mvPotential_slope_eq_inv_transpose_basis]

/-- Affine splitting of the reduced cost of `mvAuxCost β w r y` for any row-stochastic unichain
policy `π`. -/
theorem unichainReducedCost_mvAuxCost {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainReducedCost P (mvAuxCost β w r y) (unichainPotential (mvAuxCost β w r y) hPπ) =
      unichainReducedCost P (mvBaseCost β w r) (unichainPotential (mvBaseCost β w r) hPπ) +
        y • unichainReducedCost P (mvSlopeCost β r) (unichainPotential (mvSlopeCost β r) hPπ) := by
  have haux : mvAuxCost β w r y =
      fun s a ↦ (mvBaseCost β w r + y • mvSlopeCost β r) s a + β * y ^ 2 :=
    funext fun s ↦ funext fun a ↦ mvAuxCost_eq_linear_add_const β w r y s a
  rw [haux, unichainReducedCost_add_const_of_isStochasticMatrix hP _ (β * y ^ 2) hπ hPπ,
    unichainReducedCost_linear_potential]

/-- Affine splitting of the reduced cost of `mvAuxCost β w r y` for any deterministic unichain
decision rule `d`. -/
theorem unichainReducedCost_mvAuxCost_deterministic {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    unichainReducedCost P (mvAuxCost β w r y) (unichainPotential (mvAuxCost β w r y) hPd) =
      unichainReducedCost P (mvBaseCost β w r) (unichainPotential (mvBaseCost β w r) hPd) +
        y • unichainReducedCost P (mvSlopeCost β r) (unichainPotential (mvSlopeCost β r) hPd) :=
  unichainReducedCost_mvAuxCost hP β w r y (isStochasticMatrix_deterministicPolicyMatrix d) hPd

/-- Explicit Poisson-potential coordinate formula for the base reduced cost:
`ζ(s, a) = v(s) - ∑ s', P(s, a, s') * v(s') + ∑ s', v(s') + w * r(s, a) - β * r(s, a)^2`. -/
theorem unichainReducedCost_mvBaseCost_eq {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    let v := unichainPotential (mvBaseCost β w r) hPπ
    unichainReducedCost P (mvBaseCost β w r) v sa =
      v sa.1 - ∑ s' : S, P sa.1 sa.2 s' * v s' + ∑ s' : S, v s' +
        w * r sa.1 sa.2 - β * r sa.1 sa.2 ^ 2 := by
  dsimp only
  rw [unichainReducedCost_eq, mvBaseCost_apply]
  ring

/-- Explicit Poisson-potential coordinate formula for the slope reduced cost:
`ζ'(s, a) = v'(s) - ∑ s', P(s, a, s') * v'(s') + ∑ s', v'(s') + 2 * β * r(s, a)`. -/
theorem unichainReducedCost_mvSlopeCost_eq {P : S → A → S → ℝ} (β : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    let v' := unichainPotential (mvSlopeCost β r) hPπ
    unichainReducedCost P (mvSlopeCost β r) v' sa =
      v' sa.1 - ∑ s' : S, P sa.1 sa.2 s' * v' s' + ∑ s' : S, v' s' + 2 * β * r sa.1 sa.2 := by
  dsimp only
  rw [unichainReducedCost_eq, mvSlopeCost_apply]
  ring

/-- The base LP reduced cost equals the negated relative advantage
`-unichainAdvantage P (mvBaseCost β w r) hPπ sa`. -/
theorem unichainReducedCost_mvBaseCost_eq_neg_advantage {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (β w : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    unichainReducedCost P (mvBaseCost β w r) (unichainPotential (mvBaseCost β w r) hPπ) sa =
      -unichainAdvantage P (mvBaseCost β w r) hPπ sa :=
  unichainReducedCost_eq_neg_unichainAdvantage hP (mvBaseCost β w r) hPπ sa

/-- The slope LP reduced cost equals the negated relative advantage
`-unichainAdvantage P (mvSlopeCost β r) hPπ sa`. -/
theorem unichainReducedCost_mvSlopeCost_eq_neg_advantage {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (β : ℝ) (r : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    unichainReducedCost P (mvSlopeCost β r) (unichainPotential (mvSlopeCost β r) hPπ) sa =
      -unichainAdvantage P (mvSlopeCost β r) hPπ sa :=
  unichainReducedCost_eq_neg_unichainAdvantage hP (mvSlopeCost β r) hPπ sa

/-- The LP reduced cost for `mvAuxCost β w r y` equals the negated relative advantage
`-unichainAdvantage P (mvAuxCost β w r y) hPπ sa`. -/
theorem unichainReducedCost_mvAuxCost_eq_neg_advantage {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    unichainReducedCost P (mvAuxCost β w r y) (unichainPotential (mvAuxCost β w r y) hPπ) sa =
      -unichainAdvantage P (mvAuxCost β w r y) hPπ sa :=
  unichainReducedCost_eq_neg_unichainAdvantage hP (mvAuxCost β w r y) hPπ sa

/-- Entering basic variable criterion: negative advantage `A^π(s, a) < 0` for `mvAuxCost`
holds if and only if the parametric LP reduced cost `ζ(s, a) + y * ζ'(s, a)` is strictly positive.
-/
theorem unichainAdvantage_mvAuxCost_lt_zero_iff {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    unichainAdvantage P (mvAuxCost β w r y) hPπ sa < 0 ↔
      0 < unichainReducedCost P (mvBaseCost β w r)
          (unichainPotential (mvBaseCost β w r) hPπ) sa +
        y * unichainReducedCost P (mvSlopeCost β r)
          (unichainPotential (mvSlopeCost β r) hPπ) sa := by
  rw [unichainAdvantage_lt_zero_iff_unichainReducedCost_pos hP (mvAuxCost β w r y) hPπ sa,
    unichainReducedCost_mvAuxCost hP β w r y hπ hPπ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Dual feasibility interval characterization:** for any row-stochastic unichain policy `π`,
`unichainPotential (mvAuxCost β w r y) hPπ` is dual feasible for `mvAuxCost β w r y` if and only if
`ζ₀ sa ≤ 0` on every `sa` with `ζ₁ sa = 0` and `(y : EReal)` lies in
`[unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPπ,
unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPπ]`. -/
theorem isDualFeasible_mvAuxCost_iff {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
        (Function.uncurry (mvAuxCost β w r y))
        (unichainPotential (mvAuxCost β w r y) hPπ) ↔
      (∀ sa, unichainReducedCost P (mvSlopeCost β r)
          (unichainPotential (mvSlopeCost β r) hPπ) sa = 0 →
          unichainReducedCost P (mvBaseCost β w r)
            (unichainPotential (mvBaseCost β w r) hPπ) sa ≤ 0) ∧
        unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPπ ≤ (y : EReal) ∧
        (y : EReal) ≤ unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPπ := by
  have haux : mvAuxCost β w r y =
      fun s a ↦ (mvBaseCost β w r + y • mvSlopeCost β r) s a + β * y ^ 2 :=
    funext fun s ↦ funext fun a ↦ mvAuxCost_eq_linear_add_const β w r y s a
  rw [isDualFeasible_iff_unichainReducedCost_nonpos, haux,
    unichainReducedCost_add_const_of_isStochasticMatrix hP _ (β * y ^ 2) hπ hPπ,
    ← isDualFeasible_iff_unichainReducedCost_nonpos, isDualFeasible_unichainPotential_linear_iff]

/-- Deterministic specialization of `Papers.arxiv_2302_13710.isDualFeasible_mvAuxCost_iff`. -/
theorem isDualFeasible_mvAuxCost_deterministic_iff {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
        (Function.uncurry (mvAuxCost β w r y))
        (unichainPotential (mvAuxCost β w r y) hPd) ↔
      (∀ sa, unichainReducedCost P (mvSlopeCost β r)
          (unichainPotential (mvSlopeCost β r) hPd) sa = 0 →
          unichainReducedCost P (mvBaseCost β w r)
            (unichainPotential (mvBaseCost β w r) hPd) sa ≤ 0) ∧
        unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPd ≤ (y : EReal) ∧
        (y : EReal) ≤ unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPd :=
  isDualFeasible_mvAuxCost_iff hP β w r y (isStochasticMatrix_deterministicPolicyMatrix d) hPd

/-- Empty-set lower boundary: `unichainParamLower` for `(mvBaseCost, mvSlopeCost)` equals `⊥` if
and only if the slope reduced cost `ζ'` is nonnegative everywhere. -/
theorem unichainParamLower_mvCost_eq_bot_iff {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPπ = ⊥ ↔
      ∀ sa : S × A, 0 ≤ unichainReducedCost P (mvSlopeCost β r)
        (unichainPotential (mvSlopeCost β r) hPπ) sa :=
  unichainParamLower_eq_bot_iff P (mvBaseCost β w r) (mvSlopeCost β r) hPπ

/-- Empty-set upper boundary: `unichainParamUpper` for `(mvBaseCost, mvSlopeCost)` equals `⊤` if
and only if the slope reduced cost `ζ'` is nonpositive everywhere. -/
theorem unichainParamUpper_mvCost_eq_top_iff {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPπ = ⊤ ↔
      ∀ sa : S × A, unichainReducedCost P (mvSlopeCost β r)
        (unichainPotential (mvSlopeCost β r) hPπ) sa ≤ 0 :=
  unichainParamUpper_eq_top_iff P (mvBaseCost β w r) (mvSlopeCost β r) hPπ

/-- Order characterization of `unichainParamLower` for `(mvBaseCost, mvSlopeCost)`:
`unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPπ ≤ z` if and
only if `((-ζ sa / ζ' sa : ℝ) : EReal) ≤ z` for every `(s, a)` with `ζ' sa < 0`. -/
theorem unichainParamLower_mvCost_le_iff {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (z : EReal) :
    unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPπ ≤ z ↔
      ∀ sa : S × A,
        unichainReducedCost P (mvSlopeCost β r)
            (unichainPotential (mvSlopeCost β r) hPπ) sa < 0 →
          ((-unichainReducedCost P (mvBaseCost β w r)
              (unichainPotential (mvBaseCost β w r) hPπ) sa /
            unichainReducedCost P (mvSlopeCost β r)
              (unichainPotential (mvSlopeCost β r) hPπ) sa : ℝ) : EReal) ≤ z :=
  unichainParamLower_le_iff P (mvBaseCost β w r) (mvSlopeCost β r) hPπ z

/-- Order characterization of `unichainParamUpper` for `(mvBaseCost, mvSlopeCost)`: `z ≤
unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPπ` if and
only if `z ≤ ((-ζ sa / ζ' sa : ℝ) : EReal)` for every `(s, a)` with `0 < ζ' sa`. -/
theorem le_unichainParamUpper_mvCost_iff {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (z : EReal) :
    z ≤ unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPπ ↔
      ∀ sa : S × A,
        0 < unichainReducedCost P (mvSlopeCost β r)
            (unichainPotential (mvSlopeCost β r) hPπ) sa →
          z ≤ ((-unichainReducedCost P (mvBaseCost β w r)
              (unichainPotential (mvBaseCost β w r) hPπ) sa /
            unichainReducedCost P (mvSlopeCost β r)
              (unichainPotential (mvSlopeCost β r) hPπ) sa : ℝ) : EReal) :=
  le_unichainParamUpper_iff P (mvBaseCost β w r) (mvSlopeCost β r) hPπ z

/-- Finite-ratio evaluation of `unichainParamLower` for `(mvBaseCost, mvSlopeCost)`:
`unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPπ = (y : EReal)`
whenever `sa₀` attains the maximum ratio `-ζ sa / ζ' sa` over `{sa | ζ' sa < 0}`. -/
theorem unichainParamLower_mvCost_eq_coe {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {y : ℝ} {sa₀ : S × A}
    (hsa₀ : unichainReducedCost P (mvSlopeCost β r)
      (unichainPotential (mvSlopeCost β r) hPπ) sa₀ < 0)
    (heq : -unichainReducedCost P (mvBaseCost β w r)
        (unichainPotential (mvBaseCost β w r) hPπ) sa₀ /
      unichainReducedCost P (mvSlopeCost β r)
        (unichainPotential (mvSlopeCost β r) hPπ) sa₀ = y)
    (hmax : ∀ sa,
      unichainReducedCost P (mvSlopeCost β r)
          (unichainPotential (mvSlopeCost β r) hPπ) sa < 0 →
        -unichainReducedCost P (mvBaseCost β w r)
            (unichainPotential (mvBaseCost β w r) hPπ) sa /
          unichainReducedCost P (mvSlopeCost β r)
            (unichainPotential (mvSlopeCost β r) hPπ) sa ≤ y) :
    unichainParamLower P (mvBaseCost β w r) (mvSlopeCost β r) hPπ = (y : EReal) :=
  unichainParamLower_eq_coe hPπ hsa₀ heq hmax

/-- Finite-ratio evaluation of `unichainParamUpper` for `(mvBaseCost, mvSlopeCost)`:
`unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPπ = (y : EReal)`
whenever `sa₀` attains the minimum ratio `-ζ sa / ζ' sa` over `{sa | 0 < ζ' sa}`. -/
theorem unichainParamUpper_mvCost_eq_coe {P : S → A → S → ℝ} (β w : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {y : ℝ} {sa₀ : S × A}
    (hsa₀ : 0 < unichainReducedCost P (mvSlopeCost β r)
      (unichainPotential (mvSlopeCost β r) hPπ) sa₀)
    (heq : -unichainReducedCost P (mvBaseCost β w r)
        (unichainPotential (mvBaseCost β w r) hPπ) sa₀ /
      unichainReducedCost P (mvSlopeCost β r)
        (unichainPotential (mvSlopeCost β r) hPπ) sa₀ = y)
    (hmin : ∀ sa,
      0 < unichainReducedCost P (mvSlopeCost β r)
          (unichainPotential (mvSlopeCost β r) hPπ) sa →
        y ≤ -unichainReducedCost P (mvBaseCost β w r)
            (unichainPotential (mvBaseCost β w r) hPπ) sa /
          unichainReducedCost P (mvSlopeCost β r)
            (unichainPotential (mvSlopeCost β r) hPπ) sa) :
    unichainParamUpper P (mvBaseCost β w r) (mvSlopeCost β r) hPπ = (y : EReal) :=
  unichainParamUpper_eq_coe hPπ hsa₀ heq hmin

end FundamentalMatrixAndReducedCosts

/-! ### 3. Critical-Point Interval Partitions -/

section CriticalIntervals

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

omit [Nonempty A] in
private lemma isDualFeasible_mvAuxCost_of_linear {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (β w : ℝ) (r : S → A → ℝ) (y : ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hd : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
      (Function.uncurry (mvBaseCost β w r + y • mvSlopeCost β r))
      (unichainPotential (mvBaseCost β w r + y • mvSlopeCost β r) hPd)) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
      (Function.uncurry (mvAuxCost β w r y))
      (unichainPotential (mvAuxCost β w r y) hPd) := by
  have haux : mvAuxCost β w r y =
      fun s a ↦ (mvBaseCost β w r + y • mvSlopeCost β r) s a + β * y ^ 2 :=
    funext fun s ↦ funext fun a ↦ mvAuxCost_eq_linear_add_const β w r y s a
  rw [isDualFeasible_iff_unichainReducedCost_nonpos, haux,
    unichainReducedCost_add_const hP _ (β * y ^ 2) hPd,
    ← isDualFeasible_iff_unichainReducedCost_nonpos]
  exact hd

/-- **Global critical-point partition in `EReal`:** there exists a finite strictly increasing
partition `⊥ = y₀ < y₁ < ... < y_K = ⊤` (`K ≥ 1`) in `EReal` and deterministic policies
`d : Fin K → (S → A)` covering `EReal` such that on each interval `[y_k, y_{k+1}]`, `d k` has a
dual-feasible shifted potential and attains `mvPseudoOptVal hU β r z` for every finite `z : ℝ`
with `(z : EReal) ∈ Set.Icc (y k.castSucc) (y k.succ)`. -/
theorem exists_critical_intervals_mvPseudoOptVal_ereal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) (r : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → EReal) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = ⊥ ∧
        y ⟨K, Nat.lt_succ_self K⟩ = ⊤ ∧
        StrictMono y ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.univ) ∧
        ∀ (k : Fin K) (z : ℝ), (z : EReal) ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (mvAuxCost β 1 r z))
              (unichainPotential (mvAuxCost β 1 r z) (hU.isUnichain_deterministic (d k))) ∧
            mvPseudoObj hU β r (d k) z = mvPseudoOptVal hU β r z := by
  obtain ⟨K, hK, y, d, hy0, hyK, hy_strict, hcov, hopt⟩ :=
    exists_critical_intervals_unichain_linear_ereal hU (mvBaseCost β 1 r) (mvSlopeCost β r)
  refine ⟨K, hK, y, d, hy0, hyK, hy_strict, hcov, fun k z hz ↦ ?_⟩
  have hdual := isDualFeasible_mvAuxCost_of_linear hU.isMDPTransitionKernel β 1 r z
    (hU.isUnichain_deterministic (d k)) (hopt k z hz).1
  refine ⟨hdual, ?_⟩
  rw [mvPseudoObj_def, mvPseudoGenObj_def, mvPseudoOptVal_def, mvPseudoGenOptVal_def]
  exact policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
    (mvAuxCost β 1 r z) hdual

/-- **Compact-interval critical-point partition (`a ≤ b`):** on any interval `[a, b]` with
`a ≤ b`, there exists a finite partition `a = y₀ ≤ y₁ ≤ ... ≤ y_K = b` (`K ≥ 1`, strictly
increasing when `a < b`) and deterministic policies `d : Fin K → (S → A)` such that `d k` has a
dual-feasible shifted potential and attains `mvPseudoOptVal hU β r y'` for all
`y' ∈ Set.Icc (y k.castSucc) (y k.succ)`. -/
theorem exists_critical_intervals_mvPseudoOptVal_Icc_of_le {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → ℝ) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = a ∧
        y ⟨K, Nat.lt_succ_self K⟩ = b ∧
        Monotone y ∧
        (a < b → StrictMono y) ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.Icc a b) ∧
        ∀ (k : Fin K) (y' : ℝ), y' ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (mvAuxCost β 1 r y'))
              (unichainPotential (mvAuxCost β 1 r y') (hU.isUnichain_deterministic (d k))) ∧
            mvPseudoObj hU β r (d k) y' = mvPseudoOptVal hU β r y' := by
  obtain ⟨K, hK, y, d, hy0, hyK, hy_mono, hy_strict, hcov, hopt⟩ :=
    exists_critical_intervals_unichain_linear_Icc hU (mvBaseCost β 1 r) (mvSlopeCost β r) hab
  refine ⟨K, hK, y, d, hy0, hyK, hy_mono, hy_strict, hcov, fun k y' hy' ↦ ?_⟩
  have hdual := isDualFeasible_mvAuxCost_of_linear hU.isMDPTransitionKernel β 1 r y'
    (hU.isUnichain_deterministic (d k)) (hopt k y' hy').1
  refine ⟨hdual, ?_⟩
  rw [mvPseudoObj_def, mvPseudoGenObj_def, mvPseudoOptVal_def, mvPseudoGenOptVal_def]
  exact policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
    (mvAuxCost β 1 r y') hdual

/-- **Critical-point partition on `[mvMinReward r, mvMaxReward r]`:**
`Set.Icc (mvMinReward r) (mvMaxReward r)` is covered by finitely many critical intervals
`[y k.castSucc, y k.succ]` (`K ≥ 1`) on each of which a fixed deterministic policy `d k` has a
dual-feasible shifted potential and attains `mvPseudoOptVal hU β r y'`. -/
theorem exists_critical_intervals_mvPseudoOptVal_Icc {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → ℝ) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = mvMinReward r ∧
        y ⟨K, Nat.lt_succ_self K⟩ = mvMaxReward r ∧
        Monotone y ∧
        (mvMinReward r < mvMaxReward r → StrictMono y) ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) =
          Set.Icc (mvMinReward r) (mvMaxReward r)) ∧
        ∀ (k : Fin K) (y' : ℝ), y' ∈ Set.Icc (y k.castSucc) (y k.succ) →
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P)
              (Function.uncurry (mvAuxCost β 1 r y'))
              (unichainPotential (mvAuxCost β 1 r y') (hU.isUnichain_deterministic (d k))) ∧
            mvPseudoObj hU β r (d k) y' = mvPseudoOptVal hU β r y' :=
  have : Nonempty S := hU.nonempty_state
  exists_critical_intervals_mvPseudoOptVal_Icc_of_le hU β r (mvMinReward_le_mvMaxReward r)

end CriticalIntervals

/-! ### 4. Piecewise Quadratic Value Curve, Continuity, and Piece Convexity -/

section PiecewiseQuadraticAndContinuity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Quadratic minimum representation of `mvPseudoOptVal` over all deterministic policies:
`mvPseudoOptVal hU β r y = inf'_d (mvObj hU β r d + β * (y - mvMean hU r d) ^ 2)`. -/
theorem mvPseudoOptVal_eq_inf'_quadratic {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    mvPseudoOptVal hU β r y =
      Finset.univ.inf' Finset.univ_nonempty
        (fun d : S → A ↦ mvObj hU β r d + β * (y - mvMean hU r d) ^ 2) := by
  rw [mvPseudoOptVal_eq_inf']
  refine congr_arg _ (funext fun d ↦ mvPseudoObj_eq hU β r d y)

/-- Quadratic identity on any region where a deterministic policy `d` attains `mvPseudoOptVal`. -/
theorem mvPseudoOptVal_eq_quadratic_on_piece {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) {d : S → A} {I : Set ℝ}
    (hI : ∀ y ∈ I, mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y) :
    ∀ y ∈ I, mvPseudoOptVal hU β r y = mvObj hU β r d + β * (y - mvMean hU r d) ^ 2 :=
  fun y hy ↦ by rw [← hI y hy, mvPseudoObj_eq]

/-- **Piecewise quadratic critical-interval representation:** there exists a finite `EReal`
critical partition `⊥ = y₀ < y₁ < ... < y_K = ⊤` and policies `d : Fin K → (S → A)` such that
`mvPseudoOptVal` equals the quadratic `mvObj + β * (z - mvMean)^2` of `d k` on each piece
`[y_k, y_{k+1}]` and globally equals the minimum over `k : Fin K`. -/
theorem exists_critical_intervals_mvPseudoOptVal_quadratic_ereal {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → EReal) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = ⊥ ∧
        y ⟨K, Nat.lt_succ_self K⟩ = ⊤ ∧
        StrictMono y ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) = Set.univ) ∧
        (∀ (k : Fin K) (z : ℝ), (z : EReal) ∈ Set.Icc (y k.castSucc) (y k.succ) →
          mvPseudoOptVal hU β r z =
            mvObj hU β r (d k) + β * (z - mvMean hU r (d k)) ^ 2) ∧
        (∀ z : ℝ,
          IsLeast (Set.range fun k : Fin K ↦
              mvObj hU β r (d k) + β * (z - mvMean hU r (d k)) ^ 2)
            (mvPseudoOptVal hU β r z)) := by
  obtain ⟨K, hK, y, d, hy0, hyK, hy_strict, hcov, hopt⟩ :=
    exists_critical_intervals_mvPseudoOptVal_ereal hU β r
  refine ⟨K, hK, y, d, hy0, hyK, hy_strict, hcov, fun k z hz ↦ ?_, fun z ↦ ⟨?_, ?_⟩⟩
  · rw [← (hopt k z hz).2, mvPseudoObj_eq]
  · have hz_mem : (z : EReal) ∈ ⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) := by
      rw [hcov]; exact Set.mem_univ _
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz_mem
    refine ⟨k, ?_⟩
    rw [← (hopt k z hk).2, mvPseudoObj_eq]
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← mvPseudoObj_eq hU β r (d k) z]
    exact mvPseudoOptVal_le hU β r (d k) z

/-- **Global continuity:** `y ↦ mvPseudoOptVal hU β r y` is continuous on `ℝ`. -/
theorem continuous_mvPseudoOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) :
    Continuous (mvPseudoOptVal hU β r) := by
  have hfn : mvPseudoOptVal hU β r =
      fun y : ℝ ↦ optimalAverageCost hU (mvBaseCost β 1 r + y • mvSlopeCost β r) + β * y ^ 2 :=
    funext fun y ↦ by linarith [mvPseudoOptVal_sub_sq_eq_optimalAverageCost hU β r y]
  rw [hfn]
  exact (continuous_optimalAverageCost_linear hU (mvBaseCost β 1 r) (mvSlopeCost β r)).add
    (by fun_prop)

/-- **Piecewise convexity on any convex region where a fixed policy attains `mvPseudoOptVal`:**
for `0 ≤ β`, `mvPseudoOptVal hU β r` is convex on any convex set `I ⊆ ℝ` on which a single
deterministic policy `d` attains `mvPseudoOptVal hU β r`. -/
theorem convexOn_mvPseudoOptVal_of_attained {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) {I : Set ℝ} (hI_conv : Convex ℝ I) {d : S → A}
    (hd : ∀ y ∈ I, mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y) :
    ConvexOn ℝ I (mvPseudoOptVal hU β r) := by
  refine ⟨hI_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz : a • x + b • y ∈ I := hI_conv hx hy ha hb hab
  rw [mvPseudoOptVal_eq_quadratic_on_piece hU β r hd _ hx,
    mvPseudoOptVal_eq_quadratic_on_piece hU β r hd _ hy,
    mvPseudoOptVal_eq_quadratic_on_piece hU β r hd _ hz]
  simp only [smul_eq_mul]
  have hsq : (a * x + b * y - mvMean hU r d) ^ 2 ≤
      a * (x - mvMean hU r d) ^ 2 + b * (y - mvMean hU r d) ^ 2 := by
    have hdiff :
        a * (x - mvMean hU r d) ^ 2 + b * (y - mvMean hU r d) ^ 2 -
          (a * x + b * y - mvMean hU r d) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hmul : β * (a * x + b * y - mvMean hU r d) ^ 2 ≤
      β * (a * (x - mvMean hU r d) ^ 2 + b * (y - mvMean hU r d) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq hβ
  have hcomb : a * mvObj hU β r d + b * mvObj hU β r d = mvObj hU β r d := by
    calc a * mvObj hU β r d + b * mvObj hU β r d
        = (a + b) * mvObj hU β r d := by ring
      _ = mvObj hU β r d := by rw [hab, one_mul]
  linarith

/-- **Piecewise convexity on closed critical intervals:** for `0 ≤ β`, on any closed interval
`Set.Icc a b` where a policy `d` attains `mvPseudoOptVal hU β r`, `mvPseudoOptVal hU β r` is
convex on `Set.Icc a b`. -/
theorem convexOn_mvPseudoOptVal_Icc_piece {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) {a b : ℝ} {d : S → A}
    (hd : ∀ y ∈ Set.Icc a b, mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y) :
    ConvexOn ℝ (Set.Icc a b) (mvPseudoOptVal hU β r) :=
  convexOn_mvPseudoOptVal_of_attained hU hβ r (convex_Icc a b) hd

/-- **Unified piecewise-convex-quadratic representation on `[mvMinReward r, mvMaxReward r]`:**
for `0 ≤ β`, there exists a finite partition `mvMinReward r = y₀ ≤ y₁ ≤ ... ≤ y_K = mvMaxReward r`
(`K ≥ 1`, strictly increasing when `mvMinReward r < mvMaxReward r`) of
`Set.Icc (mvMinReward r) (mvMaxReward r)` and deterministic policies `d : Fin K → (S → A)` such
that on each critical interval `Set.Icc (y k.castSucc) (y k.succ)`, `d k` attains
`mvPseudoOptVal hU β r`, `mvPseudoOptVal hU β r` equals the quadratic
`mvObj hU β r (d k) + β * (y' - mvMean hU r (d k)) ^ 2`, and `mvPseudoOptVal hU β r` is convex
on `Set.Icc (y k.castSucc) (y k.succ)`. -/
theorem exists_critical_intervals_mvPseudoOptVal_convex_quadratic_Icc {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) :
    ∃ K ≥ 1, ∃ (y : Fin (K + 1) → ℝ) (d : Fin K → (S → A)),
      y ⟨0, Nat.zero_lt_succ K⟩ = mvMinReward r ∧
        y ⟨K, Nat.lt_succ_self K⟩ = mvMaxReward r ∧
        Monotone y ∧
        (mvMinReward r < mvMaxReward r → StrictMono y) ∧
        (⋃ k : Fin K, Set.Icc (y k.castSucc) (y k.succ) =
          Set.Icc (mvMinReward r) (mvMaxReward r)) ∧
        ∀ k : Fin K,
          (∀ y' ∈ Set.Icc (y k.castSucc) (y k.succ),
            mvPseudoObj hU β r (d k) y' = mvPseudoOptVal hU β r y' ∧
              mvPseudoOptVal hU β r y' =
                mvObj hU β r (d k) + β * (y' - mvMean hU r (d k)) ^ 2) ∧
          ConvexOn ℝ (Set.Icc (y k.castSucc) (y k.succ)) (mvPseudoOptVal hU β r) := by
  obtain ⟨K, hK, y, d, hy0, hyK, hy_mono, hy_strict, hcov, hopt⟩ :=
    exists_critical_intervals_mvPseudoOptVal_Icc hU β r
  refine ⟨K, hK, y, d, hy0, hyK, hy_mono, hy_strict, hcov, fun k ↦ ⟨fun y' hy' ↦ ?_, ?_⟩⟩
  · exact ⟨(hopt k y' hy').2,
      mvPseudoOptVal_eq_quadratic_on_piece hU β r (fun z hz ↦ (hopt k z hz).2) y' hy'⟩
  · exact convexOn_mvPseudoOptVal_Icc_piece hU hβ r fun z hz ↦ (hopt k z hz).2

/-- **Global concavity of the quadratic-subtracted envelope:** the function
`y ↦ mvPseudoOptVal hU β r y - β * y ^ 2` is globally concave on `ℝ` (for every `β : ℝ`). -/
theorem concaveOn_mvPseudoOptVal_sub_sq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) :
    ConcaveOn ℝ Set.univ (fun y : ℝ ↦ mvPseudoOptVal hU β r y - β * y ^ 2) := by
  have hfn : (fun y : ℝ ↦ mvPseudoOptVal hU β r y - β * y ^ 2) =
      fun y : ℝ ↦ optimalAverageCost hU (mvBaseCost β 1 r + y • mvSlopeCost β r) :=
    funext (mvPseudoOptVal_sub_sq_eq_optimalAverageCost hU β r)
  rw [hfn]
  exact concaveOn_optimalAverageCost_linear hU (mvBaseCost β 1 r) (mvSlopeCost β r)

end PiecewiseQuadraticAndContinuity

/-! ### 5. Fixed-Point Necessary Condition -/

section FixedPointCondition

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **Fixed-point condition at local minima:** for `0 < β`, if `yhat` is a local minimum of
`mvPseudoOptVal hU β r` and `d` attains `mvPseudoOptVal hU β r yhat`, then
`yhat = mvMean hU r d`. -/
theorem eq_mvMean_of_isLocalMin_mvPseudoOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ) {d : S → A} {yhat : ℝ}
    (hmin : IsLocalMin (mvPseudoOptVal hU β r) yhat)
    (hd : mvPseudoObj hU β r d yhat = mvPseudoOptVal hU β r yhat) :
    yhat = mvMean hU r d := by
  have hq : IsLocalMin (fun y : ℝ ↦ mvObj hU β r d + β * (y - mvMean hU r d) ^ 2) yhat := by
    filter_upwards [hmin] with y hy
    calc mvObj hU β r d + β * (yhat - mvMean hU r d) ^ 2
        = mvPseudoObj hU β r d yhat := (mvPseudoObj_eq hU β r d yhat).symm
      _ = mvPseudoOptVal hU β r yhat := hd
      _ ≤ mvPseudoOptVal hU β r y := hy
      _ ≤ mvPseudoObj hU β r d y := mvPseudoOptVal_le hU β r d y
      _ = mvObj hU β r d + β * (y - mvMean hU r d) ^ 2 := mvPseudoObj_eq hU β r d y
  have h1 : HasDerivAt (fun y : ℝ ↦ y - mvMean hU r d) 1 yhat :=
    (hasDerivAt_id yhat).sub_const (mvMean hU r d)
  have h2 : HasDerivAt (fun y : ℝ ↦ (y - mvMean hU r d) ^ 2)
      (((2 : ℕ) : ℝ) * (yhat - mvMean hU r d) ^ (2 - 1) * 1) yhat := h1.pow 2
  have hderiv : HasDerivAt (fun y : ℝ ↦ mvObj hU β r d + β * (y - mvMean hU r d) ^ 2)
      (2 * β * (yhat - mvMean hU r d)) yhat := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (h2.const_mul β).const_add (mvObj hU β r d)
  have hzero : 2 * β * (yhat - mvMean hU r d) = 0 := hq.hasDerivAt_eq_zero hderiv
  have hsub : yhat - mvMean hU r d = 0 := (mul_eq_zero.mp hzero).resolve_left (by linarith)
  exact sub_eq_zero.mp hsub

/-- **Fixed-point condition at global minima:** for `0 < β`, if `yhat` globally minimizes
`mvPseudoOptVal hU β r` on `Set.univ` and `d` attains `mvPseudoOptVal hU β r yhat`, then
`yhat = mvMean hU r d`. -/
theorem eq_mvMean_of_isMinOn_mvPseudoOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ) {d : S → A} {yhat : ℝ}
    (hmin : IsMinOn (mvPseudoOptVal hU β r) Set.univ yhat)
    (hd : mvPseudoObj hU β r d yhat = mvPseudoOptVal hU β r yhat) :
    yhat = mvMean hU r d :=
  eq_mvMean_of_isLocalMin_mvPseudoOptVal hU hβ r
    (Eventually.of_forall fun y ↦ hmin (Set.mem_univ y)) hd

/-- **Non-optimality of a left-branch fixed point at a critical switch:**
when `yc < b`, `d₂` attains `mvPseudoOptVal hU β r` on `[yc, b]`, and `yc = mvMean hU r d₁` with
`mvMean hU r d₁ < mvMean hU r d₂`, the right derivative of `mvPseudoOptVal hU β r` at `yc` is
`2 * β * (yc - mvMean hU r d₂) < 0` (for `0 < β`), so `yc` cannot be a local minimum. -/
theorem not_isLocalMin_of_critical_left_fixedPoint {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ) {yc b : ℝ} (hyb : yc < b) {d₁ d₂ : S → A}
    (hd₂ : ∀ y ∈ Set.Icc yc b, mvPseudoObj hU β r d₂ y = mvPseudoOptVal hU β r y)
    (hfix : yc = mvMean hU r d₁) (hlt : mvMean hU r d₁ < mvMean hU r d₂) :
    ¬ IsLocalMin (mvPseudoOptVal hU β r) yc := by
  intro hmin
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmin
  set ε := min ((b - yc) / 2) (min (mvMean hU r d₂ - yc) (δ / 2))
  set y := yc + ε
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_b : ε ≤ (b - yc) / 2 := min_le_left _ _
  have hε_m : ε ≤ mvMean hU r d₂ - yc := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_δ : ε ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hy_Icc : y ∈ Set.Icc yc b := ⟨by linarith, by linarith⟩
  have hyc_Icc : yc ∈ Set.Icc yc b := Set.left_mem_Icc.mpr (le_of_lt hyb)
  have hy_ball : y ∈ Metric.ball yc δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : y - yc = ε := by simp [y]
    rw [hsub, abs_of_pos hε_pos]
    linarith
  have hle : mvPseudoOptVal hU β r yc ≤ mvPseudoOptVal hU β r y := hball hy_ball
  have hsq : (y - mvMean hU r d₂) ^ 2 < (yc - mvMean hU r d₂) ^ 2 := by
    have hy_lt : yc < y := by linarith
    have hy_sum : y + yc < 2 * mvMean hU r d₂ := by linarith
    nlinarith
  have hlt_val : mvPseudoOptVal hU β r y < mvPseudoOptVal hU β r yc := by
    rw [← hd₂ y hy_Icc, ← hd₂ yc hyc_Icc, mvPseudoObj_eq, mvPseudoObj_eq]
    nlinarith
  exact not_lt.mpr hle hlt_val

/-- **Non-optimality of a right-branch fixed point at a critical switch:**
when `a < yc`, `d₁` attains `mvPseudoOptVal hU β r` on `[a, yc]`, and `yc = mvMean hU r d₂` with
`mvMean hU r d₁ < mvMean hU r d₂`, the left derivative of `mvPseudoOptVal hU β r` at `yc` is
`2 * β * (yc - mvMean hU r d₁) > 0` (for `0 < β`), so `yc` cannot be a local minimum. -/
theorem not_isLocalMin_of_critical_right_fixedPoint {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ) {a yc : ℝ} (hay : a < yc) {d₁ d₂ : S → A}
    (hd₁ : ∀ y ∈ Set.Icc a yc, mvPseudoObj hU β r d₁ y = mvPseudoOptVal hU β r y)
    (hfix : yc = mvMean hU r d₂) (hlt : mvMean hU r d₁ < mvMean hU r d₂) :
    ¬ IsLocalMin (mvPseudoOptVal hU β r) yc := by
  intro hmin
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmin
  set ε := min ((yc - a) / 2) (min (yc - mvMean hU r d₁) (δ / 2))
  set y := yc - ε
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_a : ε ≤ (yc - a) / 2 := min_le_left _ _
  have hε_m : ε ≤ yc - mvMean hU r d₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_δ : ε ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hy_Icc : y ∈ Set.Icc a yc := ⟨by linarith, by linarith⟩
  have hyc_Icc : yc ∈ Set.Icc a yc := Set.right_mem_Icc.mpr (le_of_lt hay)
  have hy_ball : y ∈ Metric.ball yc δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : y - yc = -ε := by simp [y]
    rw [hsub, abs_neg, abs_of_pos hε_pos]
    linarith
  have hle : mvPseudoOptVal hU β r yc ≤ mvPseudoOptVal hU β r y := hball hy_ball
  have hsq : (y - mvMean hU r d₁) ^ 2 < (yc - mvMean hU r d₁) ^ 2 := by
    have hy_lt : y < yc := by linarith
    have hy_sum : 2 * mvMean hU r d₁ < y + yc := by linarith
    nlinarith
  have hlt_val : mvPseudoOptVal hU β r y < mvPseudoOptVal hU β r yc := by
    rw [← hd₁ y hy_Icc, ← hd₁ yc hyc_Icc, mvPseudoObj_eq, mvPseudoObj_eq]
    nlinarith
  exact not_lt.mpr hle hlt_val

end FixedPointCondition

/-! ### 6. Sharp `[Nontrivial]` `Fin 2 × Bool` Counterexamples and Critical-Switch Witness -/

section Witnesses

private lemma negMvMDP_stationary_det (d : Fin 2 → Bool) :
    let hPd := isUnichainMDP_negMvMDP.2.2.isUnichain_deterministic d
    policyStationary hPd = fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0 := by
  dsimp only
  let hPd := isUnichainMDP_negMvMDP.2.2.isUnichain_deterministic d
  let ν : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hprob : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure
      (mdpPolicyTransitionMatrix negMvMDP (deterministicPolicyMatrix d)) ν := by
    rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct]
    fin_cases j <;> simp [ν, negMvMDP_apply]
  exact (eq_policyStationary hPd hprob hstat).symm

private lemma negMvMDP_det_mean_var_obj' (r : Fin 2 → Bool → ℝ) (β : ℝ) (d : Fin 2 → Bool) :
    let hU := isUnichainMDP_negMvMDP.2.2
    mvMean hU r d = r 0 (d 0) ∧ mvVar hU r d = 0 ∧ mvObj hU β r d = -r 0 (d 0) := by
  dsimp only
  let hU := isUnichainMDP_negMvMDP.2.2
  have hm : mvMean hU r d = r 0 (d 0) := by
    rw [mvMean_eq_sum, negMvMDP_stationary_det]
    norm_num [Fin.sum_univ_two]
  have hv : mvVar hU r d = 0 := by
    rw [mvVar_eq_sum, negMvMDP_stationary_det, hm]
    norm_num [Fin.sum_univ_two]
  have ho : mvObj hU β r d = -r 0 (d 0) := by rw [mvObj_eq_sub, hm, hv]; ring
  exact ⟨hm, hv, ho⟩

private lemma mvPseudoOptVal_negMvMDP_eq_min (r : Fin 2 → Bool → ℝ) (hr0 : r 0 false = 0)
    (β y : ℝ) :
    mvPseudoOptVal isUnichainMDP_negMvMDP.2.2 β r y =
      min (β * y ^ 2) (-r 0 true + β * (y - r 0 true) ^ 2) := by
  let hU := isUnichainMDP_negMvMDP.2.2
  have hdet (d : Fin 2 → Bool) :
      mvPseudoObj hU β r d y =
        if d 0 then -r 0 true + β * (y - r 0 true) ^ 2 else β * y ^ 2 := by
    have h := negMvMDP_det_mean_var_obj' r β d
    rw [mvPseudoObj_eq, h.1, h.2.2]
    cases d 0 <;> simp [hr0]
  have hfalse : mvPseudoObj hU β r (fun _ ↦ false) y = β * y ^ 2 := by rw [hdet]; simp
  have htrue : mvPseudoObj hU β r (fun _ ↦ true) y = -r 0 true + β * (y - r 0 true) ^ 2 := by
    rw [hdet]; simp
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    exact ⟨hfalse ▸ mvPseudoOptVal_le hU β r (fun _ ↦ false) y,
      htrue ▸ mvPseudoOptVal_le hU β r (fun _ ↦ true) y⟩
  · rw [mvPseudoOptVal_eq_inf']
    refine Finset.le_inf' _ _ fun d _ ↦ ?_
    rw [hdet d]
    cases d 0
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Reward function on `Fin 2 × Bool` yielding a non-convex piecewise quadratic pseudo
mean-variance curve `min (y ^ 2) (-2 + (y - 2) ^ 2)` on `negMvMDP` at `β = 1`. -/
def nonConvexCurveReward : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 ∧ a = true then 2 else 0

/-- Definitional equality for `Papers.arxiv_2302_13710.nonConvexCurveReward`. -/
lemma nonConvexCurveReward_def :
    nonConvexCurveReward = fun s a ↦ if s = 0 ∧ a = true then 2 else 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_13710.nonConvexCurveReward`. -/
@[simp, grind =]
lemma nonConvexCurveReward_apply (s : Fin 2) (a : Bool) :
    nonConvexCurveReward s a = if s = 0 ∧ a = true then 2 else 0 := rfl

/-- Exact evaluation of `mvPseudoOptVal` for `nonConvexCurveReward` on `negMvMDP` at `β = 1`:
`mvPseudoOptVal hU 1 nonConvexCurveReward y = min (y ^ 2) (-2 + (y - 2) ^ 2)`. -/
theorem mvPseudoOptVal_nonConvexCurve_eval (y : ℝ) :
    mvPseudoOptVal isUnichainMDP_negMvMDP.2.2 1 nonConvexCurveReward y =
      min (y ^ 2) (-2 + (y - 2) ^ 2) := by
  rw [mvPseudoOptVal_negMvMDP_eq_min nonConvexCurveReward (by simp) 1 y]
  simp

/-- **Global non-convexity counterexample for `mvPseudoOptVal`:** on the `[Nontrivial]` MDP
`negMvMDP` with `nonConvexCurveReward` at `β = 1`, `mvPseudoOptVal` takes values `0` at `y = 0`
and `-1` at `y = 1`, yet `1 / 4 > -1 / 2` at the midpoint `y = 1 / 2`, so `mvPseudoOptVal` is
**not** convex on `Set.univ`. -/
theorem not_convexOn_mvPseudoOptVal_nonConvexCurve :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      ¬ ConvexOn ℝ Set.univ (mvPseudoOptVal isUnichainMDP_negMvMDP.2.2 1 nonConvexCurveReward) := by
  refine ⟨inferInstance, inferInstance, fun hconv ↦ ?_⟩
  have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : mvPseudoOptVal isUnichainMDP_negMvMDP.2.2 1 nonConvexCurveReward 0 = 0 := by
    rw [mvPseudoOptVal_nonConvexCurve_eval]; norm_num
  have h1 : mvPseudoOptVal isUnichainMDP_negMvMDP.2.2 1 nonConvexCurveReward 1 = -1 := by
    rw [mvPseudoOptVal_nonConvexCurve_eval]; norm_num
  have hhalf :
      mvPseudoOptVal isUnichainMDP_negMvMDP.2.2 1 nonConvexCurveReward (1 / 2) = 1 / 4 := by
    rw [mvPseudoOptVal_nonConvexCurve_eval]; norm_num
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hmid
  rw [hhalf, h0, h1] at hmid
  linarith

/-- Reward function on `Fin 2 × Bool` producing an "inverted triangle" non-local-minimum fixed
point at `y = 0` on `negMvMDP` at `β = 1`: `r 0 true = 1` and `0` elsewhere. -/
def invertedTriangleReward : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 ∧ a = true then 1 else 0

/-- Definitional equality for `Papers.arxiv_2302_13710.invertedTriangleReward`. -/
lemma invertedTriangleReward_def :
    invertedTriangleReward = fun s a ↦ if s = 0 ∧ a = true then 1 else 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_13710.invertedTriangleReward`. -/
@[simp, grind =]
lemma invertedTriangleReward_apply (s : Fin 2) (a : Bool) :
    invertedTriangleReward s a = if s = 0 ∧ a = true then 1 else 0 := rfl

/-- Exact evaluation of `mvPseudoOptVal` for `invertedTriangleReward` on `negMvMDP` at `β = 1`:
`mvPseudoOptVal hU 1 invertedTriangleReward y = min (y ^ 2) (-1 + (y - 1) ^ 2)`. -/
theorem mvPseudoOptVal_invertedTriangle_eval (y : ℝ) :
    mvPseudoOptVal isUnichainMDP_negMvMDP.2.2 1 invertedTriangleReward y =
      min (y ^ 2) (-1 + (y - 1) ^ 2) := by
  rw [mvPseudoOptVal_negMvMDP_eq_min invertedTriangleReward (by simp) 1 y]
  simp

/-- **Non-local-minimum fixed-point witness ("inverted triangle"):** on `negMvMDP` with
`invertedTriangleReward` at `β = 1`, `d_false ≡ false` attains `mvPseudoOptVal` at `0` (`= 0`)
and satisfies the fixed-point equation `0 = mvMean hU invertedTriangleReward d_false`, yet
`mvPseudoOptVal` is strictly below `0` on `Set.Ioo 0 1`, so `0` is **not** a local minimum
(`¬ IsLocalMin`). -/
theorem invertedTriangle_fixedPoint_not_localMin :
    let hU := isUnichainMDP_negMvMDP.2.2
    let d_false : Fin 2 → Bool := fun _ ↦ false
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      mvPseudoOptVal hU 1 invertedTriangleReward 0 = 0 ∧
      mvPseudoObj hU 1 invertedTriangleReward d_false 0 =
        mvPseudoOptVal hU 1 invertedTriangleReward 0 ∧
      (0 : ℝ) = mvMean hU invertedTriangleReward d_false ∧
      (∀ y ∈ Set.Ioo (0 : ℝ) 1,
        mvPseudoOptVal hU 1 invertedTriangleReward y <
          mvPseudoOptVal hU 1 invertedTriangleReward 0) ∧
      ¬ IsLocalMin (mvPseudoOptVal hU 1 invertedTriangleReward) 0 := by
  dsimp only
  let hU := isUnichainMDP_negMvMDP.2.2
  let d_false : Fin 2 → Bool := fun _ ↦ false
  have hval0 : mvPseudoOptVal hU 1 invertedTriangleReward 0 = 0 := by
    rw [mvPseudoOptVal_invertedTriangle_eval]; norm_num
  have hd_prop := negMvMDP_det_mean_var_obj' invertedTriangleReward 1 d_false
  have hmean0 : (0 : ℝ) = mvMean hU invertedTriangleReward d_false := by
    rw [hd_prop.1]; simp [d_false]
  have hps0 : mvPseudoObj hU 1 invertedTriangleReward d_false 0 =
      mvPseudoOptVal hU 1 invertedTriangleReward 0 := by
    rw [mvPseudoObj_eq, ← hmean0, hd_prop.2.2, hval0]; simp [d_false]
  have hIoo : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      mvPseudoOptVal hU 1 invertedTriangleReward y <
        mvPseudoOptVal hU 1 invertedTriangleReward 0 := fun y hy ↦ by
    rw [mvPseudoOptVal_invertedTriangle_eval, hval0, min_lt_iff]
    right
    have hlt : -1 + (y - 1) ^ 2 = y * (y - 2) := by ring
    rw [hlt]
    nlinarith [hy.1, hy.2]
  have hnot : ¬ IsLocalMin (mvPseudoOptVal hU 1 invertedTriangleReward) 0 := fun hmin ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmin
    let y : ℝ := min (1 / 2) (δ / 2)
    have hy_pos : 0 < y := lt_min (by norm_num) (by positivity)
    have hy_lt1 : y < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hy_ball : y ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hle : mvPseudoOptVal hU 1 invertedTriangleReward 0 ≤
        mvPseudoOptVal hU 1 invertedTriangleReward y := hball hy_ball
    have hlt := hIoo y ⟨hy_pos, hy_lt1⟩
    linarith
  exact ⟨inferInstance, inferInstance, hval0, hps0, hmean0, hIoo, hnot⟩

private lemma unichainPotential_posMv_eq (c : Fin 2 → Bool → ℝ) (d : Fin 2 → Bool)
    (v0 : Fin 2 → ℝ)
    (hv0 : (1 - mdpPolicyTransitionMatrix posMvMDP (deterministicPolicyMatrix d) +
        Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) *ᵥ v0 =
      mdpPolicyCost c (deterministicPolicyMatrix d)) :
    let hU := isUnichainMDP_posMvMDP.2.2
    unichainPotential c (hU.isUnichain_deterministic d) = v0 := by
  dsimp only
  let hU := isUnichainMDP_posMvMDP.2.2
  let hPd := hU.isUnichain_deterministic d
  let B := 1 - mdpPolicyTransitionMatrix posMvMDP (deterministicPolicyMatrix d) +
    Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)
  calc unichainPotential c hPd
      = B⁻¹ *ᵥ (B *ᵥ v0) := by rw [unichainPotential_def, hv0]
    _ = (B⁻¹ * B) *ᵥ v0 := Matrix.mulVec_mulVec _ _ _
    _ = v0 := by rw [hPd.inv_mul_one_sub_add_ones, Matrix.one_mulVec]

/-- **Positive `[Nontrivial]` critical-switch witness on `posMvMDP`:** for `posMvMDP` and
`posMvReward` at `β = 1 / 4`, the reward range
`[mvMinReward posMvReward, mvMaxReward posMvReward] = [0, 4]` splits at the interior critical
point `y_c = 9 / 10 ∈ (0, 4)`:
- `d₃ ≡ false` has critical interval `[-(3 / 2), 9 / 10]` and gives
  `mvPseudoOptVal = -1 + (1 / 4) * (y - 1) ^ 2` on `[0, 9 / 10]`;
- `d₂ := fun s ↦ decide (s ≠ 0)` has critical interval `[9 / 10, ⊤]` and gives
  `mvPseudoOptVal = -(16 / 9) + (1 / 4) * (y - 8 / 3) ^ 2` on `[9 / 10, 4]`, with global minimum
  at `8 / 3 ∈ [9 / 10, 4]`. -/
theorem posMvMDP_critical_switch_witness :
    let hU := isUnichainMDP_posMvMDP.2.2
    let d₃ : Fin 2 → Bool := fun _ ↦ false
    let d₂ : Fin 2 → Bool := fun s ↦ decide (s ≠ 0)
    let hPd₃ := hU.isUnichain_deterministic d₃
    let hPd₂ := hU.isUnichain_deterministic d₂
    let c₀ := mvBaseCost (1 / 4) 1 posMvReward
    let c₁ := mvSlopeCost (1 / 4) posMvReward
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      mvMinReward posMvReward = 0 ∧ mvMaxReward posMvReward = 4 ∧
      (9 / 10 : ℝ) ∈ Set.Ioo (mvMinReward posMvReward) (mvMaxReward posMvReward) ∧
      unichainParamLower posMvMDP c₀ c₁ hPd₃ = ((-(3 / 2) : ℝ) : EReal) ∧
      unichainParamUpper posMvMDP c₀ c₁ hPd₃ = ((9 / 10 : ℝ) : EReal) ∧
      unichainParamLower posMvMDP c₀ c₁ hPd₂ = ((9 / 10 : ℝ) : EReal) ∧
      unichainParamUpper posMvMDP c₀ c₁ hPd₂ = ⊤ ∧
      (∀ y ∈ Set.Icc (0 : ℝ) (9 / 10),
        LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix posMvMDP)
            (Function.uncurry (mvAuxCost (1 / 4) 1 posMvReward y))
            (unichainPotential (mvAuxCost (1 / 4) 1 posMvReward y) hPd₃) ∧
          mvPseudoOptVal hU (1 / 4) posMvReward y = -1 + (1 / 4) * (y - 1) ^ 2) ∧
      (∀ y ∈ Set.Icc (9 / 10 : ℝ) 4,
        LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix posMvMDP)
            (Function.uncurry (mvAuxCost (1 / 4) 1 posMvReward y))
            (unichainPotential (mvAuxCost (1 / 4) 1 posMvReward y) hPd₂) ∧
          mvPseudoOptVal hU (1 / 4) posMvReward y = -(16 / 9) + (1 / 4) * (y - 8 / 3) ^ 2) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) (9 / 10)) (mvPseudoOptVal hU (1 / 4) posMvReward) ∧
      ConvexOn ℝ (Set.Icc (9 / 10 : ℝ) 4) (mvPseudoOptVal hU (1 / 4) posMvReward) := by
  dsimp only
  let hU := isUnichainMDP_posMvMDP.2.2
  let d₃ : Fin 2 → Bool := fun _ ↦ false
  let d₂ : Fin 2 → Bool := fun s ↦ decide (s ≠ 0)
  let hPd₃ := hU.isUnichain_deterministic d₃
  let hPd₂ := hU.isUnichain_deterministic d₂
  let c₀ := mvBaseCost (1 / 4) 1 posMvReward
  let c₁ := mvSlopeCost (1 / 4) posMvReward
  have hpot3_0 : unichainPotential c₀ hPd₃ = fun s : Fin 2 ↦ if s = 0 then (0 : ℝ) else -3 / 4 := by
    refine unichainPotential_posMv_eq c₀ d₃ _ ?_
    ext s
    fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, mdpPolicyCost_deterministicPolicyMatrix,
      posMvMDP_apply, c₀, mvBaseCost_apply, posMvReward_apply, d₃]
  have hpot3_1 : unichainPotential c₁ hPd₃ = fun s : Fin 2 ↦ if s = 0 then (0 : ℝ) else -1 / 2 := by
    refine unichainPotential_posMv_eq c₁ d₃ _ ?_
    ext s
    fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, mdpPolicyCost_deterministicPolicyMatrix,
      posMvMDP_apply, c₁, mvSlopeCost_apply, posMvReward_apply, d₃]
  have hpot2_0 : unichainPotential c₀ hPd₂ = fun _ : Fin 2 ↦ (0 : ℝ) := by
    refine unichainPotential_posMv_eq c₀ d₂ _ ?_
    ext s
    fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, mdpPolicyCost_deterministicPolicyMatrix,
      posMvMDP_apply, c₀, mvBaseCost_apply, posMvReward_apply, d₂]
  have hpot2_1 : unichainPotential c₁ hPd₂ = fun s : Fin 2 ↦ if s = 0 then (0 : ℝ) else -4 / 3 := by
    refine unichainPotential_posMv_eq c₁ d₂ _ ?_
    ext s
    fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, mdpPolicyCost_deterministicPolicyMatrix,
      posMvMDP_apply, c₁, mvSlopeCost_apply, posMvReward_apply, d₂]
  have hrc3_0 (sa : Fin 2 × Bool) :
      unichainReducedCost posMvMDP c₀ (unichainPotential c₀ hPd₃) sa =
        if sa = (0, true) then -3 / 8 else if sa = (1, true) then -9 / 8 else 0 := by
    rcases sa with ⟨s, a⟩
    rw [unichainReducedCost_eq, hpot3_0]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, posMvMDP_apply, c₀, mvBaseCost_apply, posMvReward_apply]
  have hrc3_1 (sa : Fin 2 × Bool) :
      unichainReducedCost posMvMDP c₁ (unichainPotential c₁ hPd₃) sa =
        if sa = (0, true) then -1 / 4 else if sa = (1, true) then 5 / 4 else 0 := by
    rcases sa with ⟨s, a⟩
    rw [unichainReducedCost_eq, hpot3_1]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, posMvMDP_apply, c₁, mvSlopeCost_apply, posMvReward_apply]
  have hrc2_0 (sa : Fin 2 × Bool) :
      unichainReducedCost posMvMDP c₀ (unichainPotential c₀ hPd₂) sa =
        if sa = (1, false) then 3 / 4 else 0 := by
    rcases sa with ⟨s, a⟩
    rw [unichainReducedCost_eq, hpot2_0]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, posMvMDP_apply, c₀, mvBaseCost_apply, posMvReward_apply]
  have hrc2_1 (sa : Fin 2 × Bool) :
      unichainReducedCost posMvMDP c₁ (unichainPotential c₁ hPd₂) sa =
        if sa = (0, true) then -2 / 3 else if sa = (1, false) then -5 / 6 else 0 := by
    rcases sa with ⟨s, a⟩
    rw [unichainReducedCost_eq, hpot2_1]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, posMvMDP_apply, c₁, mvSlopeCost_apply, posMvReward_apply]
  have hL3 : unichainParamLower posMvMDP c₀ c₁ hPd₃ = ((-(3 / 2) : ℝ) : EReal) := by
    refine unichainParamLower_eq_coe hPd₃ (sa₀ := (0, true))
      (by rw [hrc3_1]; norm_num) (by rw [hrc3_0, hrc3_1]; norm_num) fun ⟨s, a⟩ hsa ↦ ?_
    rw [hrc3_1] at hsa
    rw [hrc3_0, hrc3_1]
    fin_cases s <;> cases a <;> norm_num at hsa
    norm_num
  have hU3 : unichainParamUpper posMvMDP c₀ c₁ hPd₃ = ((9 / 10 : ℝ) : EReal) := by
    refine unichainParamUpper_eq_coe hPd₃ (sa₀ := (1, true))
      (by rw [hrc3_1]; norm_num) (by rw [hrc3_0, hrc3_1]; norm_num) fun ⟨s, a⟩ hsa ↦ ?_
    rw [hrc3_1] at hsa
    rw [hrc3_0, hrc3_1]
    fin_cases s <;> cases a <;> norm_num at hsa
    norm_num
  have hL2 : unichainParamLower posMvMDP c₀ c₁ hPd₂ = ((9 / 10 : ℝ) : EReal) := by
    refine unichainParamLower_eq_coe hPd₂ (sa₀ := (1, false))
      (by rw [hrc2_1]; norm_num) (by rw [hrc2_0, hrc2_1]; norm_num) fun ⟨s, a⟩ hsa ↦ ?_
    rw [hrc2_1] at hsa
    rw [hrc2_0, hrc2_1]
    fin_cases s <;> cases a <;> norm_num at hsa
    all_goals norm_num
  have hU2 : unichainParamUpper posMvMDP c₀ c₁ hPd₂ = ⊤ := by
    rw [unichainParamUpper_eq_top_iff]
    intro ⟨s, a⟩
    rw [hrc2_1]
    fin_cases s <;> cases a <;> norm_num
  rcases posMvMDP_witness with ⟨_, _, hm3, _, hm2, hv3, _, hv2, _, hmin, hmax, _⟩
  have ho3 : mvObj hU (1 / 4) posMvReward d₃ = -1 := by
    rw [mvObj_eq_sub, hm3, hv3]; norm_num
  have ho2 : mvObj hU (1 / 4) posMvReward d₂ = -(16 / 9) := by
    rw [mvObj_eq_sub, hm2, hv2]; norm_num
  have hpiece3 : ∀ y ∈ Set.Icc (0 : ℝ) (9 / 10),
      LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix posMvMDP)
          (Function.uncurry (mvAuxCost (1 / 4) 1 posMvReward y))
          (unichainPotential (mvAuxCost (1 / 4) 1 posMvReward y) hPd₃) ∧
        mvPseudoOptVal hU (1 / 4) posMvReward y = -1 + (1 / 4) * (y - 1) ^ 2 := by
    intro y hy
    have hdual : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix posMvMDP)
        (Function.uncurry (mvAuxCost (1 / 4) 1 posMvReward y))
        (unichainPotential (mvAuxCost (1 / 4) 1 posMvReward y) hPd₃) := by
      rw [isDualFeasible_mvAuxCost_deterministic_iff hU.isMDPTransitionKernel (1 / 4) 1
        posMvReward y hPd₃, hL3, hU3, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      refine ⟨fun ⟨s, a⟩ h0 ↦ ?_, by linarith [hy.1], hy.2⟩
      rw [hrc3_1] at h0
      rw [hrc3_0]
      fin_cases s <;> cases a <;> norm_num at h0
      all_goals norm_num
    have hopt : mvPseudoObj hU (1 / 4) posMvReward d₃ y =
        mvPseudoOptVal hU (1 / 4) posMvReward y := by
      rw [mvPseudoObj_def, mvPseudoGenObj_def, mvPseudoOptVal_def, mvPseudoGenOptVal_def]
      exact policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
        (mvAuxCost (1 / 4) 1 posMvReward y) hdual
    refine ⟨hdual, ?_⟩
    rw [← hopt, mvPseudoObj_eq, ho3, hm3]
  have hpiece2 : ∀ y ∈ Set.Icc (9 / 10 : ℝ) 4,
      LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix posMvMDP)
          (Function.uncurry (mvAuxCost (1 / 4) 1 posMvReward y))
          (unichainPotential (mvAuxCost (1 / 4) 1 posMvReward y) hPd₂) ∧
        mvPseudoOptVal hU (1 / 4) posMvReward y = -(16 / 9) + (1 / 4) * (y - 8 / 3) ^ 2 := by
    intro y hy
    have hdual : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix posMvMDP)
        (Function.uncurry (mvAuxCost (1 / 4) 1 posMvReward y))
        (unichainPotential (mvAuxCost (1 / 4) 1 posMvReward y) hPd₂) := by
      rw [isDualFeasible_mvAuxCost_deterministic_iff hU.isMDPTransitionKernel (1 / 4) 1
        posMvReward y hPd₂, hL2, hU2, EReal.coe_le_coe_iff]
      refine ⟨fun ⟨s, a⟩ h0 ↦ ?_, hy.1, le_top⟩
      rw [hrc2_1] at h0
      rw [hrc2_0]
      fin_cases s <;> cases a <;> norm_num at h0
      all_goals norm_num
    have hopt : mvPseudoObj hU (1 / 4) posMvReward d₂ y =
        mvPseudoOptVal hU (1 / 4) posMvReward y := by
      rw [mvPseudoObj_def, mvPseudoGenObj_def, mvPseudoOptVal_def, mvPseudoGenOptVal_def]
      exact policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU
        (mvAuxCost (1 / 4) 1 posMvReward y) hdual
    refine ⟨hdual, ?_⟩
    rw [← hopt, mvPseudoObj_eq, ho2, hm2]
  have hconv3 : ConvexOn ℝ (Set.Icc (0 : ℝ) (9 / 10)) (mvPseudoOptVal hU (1 / 4) posMvReward) :=
    convexOn_mvPseudoOptVal_Icc_piece hU (by norm_num) posMvReward fun y hy ↦ by
      rw [(hpiece3 y hy).2, mvPseudoObj_eq, ho3, hm3]
  have hconv2 : ConvexOn ℝ (Set.Icc (9 / 10 : ℝ) 4) (mvPseudoOptVal hU (1 / 4) posMvReward) :=
    convexOn_mvPseudoOptVal_Icc_piece hU (by norm_num) posMvReward fun y hy ↦ by
      rw [(hpiece2 y hy).2, mvPseudoObj_eq, ho2, hm2]
  exact ⟨inferInstance, inferInstance, hmin, hmax, ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩,
    hL3, hU3, hL2, hU2, hpiece3, hpiece2, hconv3, hconv2⟩

end Witnesses

end Papers.arxiv_2302_13710
