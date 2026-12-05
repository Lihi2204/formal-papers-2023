module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rebecca Richter, Alberto De Marchi, Matthias Gerdts, "Collision Avoidance using Iterative Dynamic
and Nonlinear Programming with Adaptive Grid Refinements", arXiv:2311.03148,
https://arxiv.org/abs/2311.03148 (DOI: 10.23919/ECC64448.2024.10591064). Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical problem formulations, operators, and structural properties translated
and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2311_03148/README.md. -/

public import Papers.arxiv_2311_03148.LowDimDP

/-!
# Discrete Dynamic Programming Problem, Bellman Recursion, and Horizon-Decoupling Erratum

Formalization of the time-discretized low-dimensional dynamic programming problem
`\label{eq:DiscDPProb}`, the explicit Euler step operator, the step-free penalty objective variant,
the approximate dynamic programming Bellman recursion `\label{eq:UL_approx_value_function}`,
finite-grid Bellman attainment and optimality, and a concrete counterexample documenting the
decoupled-horizon discrepancy in the literal Bellman formula from Section 2
(`Text/dynamic_programming.tex`, lines 27–78) and Section 5
(`Text/numerical_tests.tex`, line 93) of
Rebecca Richter, Alberto De Marchi, and Matthias Gerdts, *Collision Avoidance using Iterative
Dynamic and Nonlinear Programming with Adaptive Grid Refinements* (`arXiv:2311.03148`).

## Main declarations

- `Papers.arxiv_2311_03148.eulerStep`, `Papers.arxiv_2311_03148.eulerStep_def`,
  `Papers.arxiv_2311_03148.eulerStep_apply`, `Papers.arxiv_2311_03148.eulerStep_zero`: explicit
  Euler step
  $\bar{f}_h(w, v) = w + h \bar{f}(w, v)$.
- `Papers.arxiv_2311_03148.IsDiscDPFeasible`, `Papers.arxiv_2311_03148.isDiscDPFeasible_def`,
  `Papers.arxiv_2311_03148.isDiscDPFeasible_iff`, `Papers.arxiv_2311_03148.discDPCost`,
  `Papers.arxiv_2311_03148.discDPCost_def`, `Papers.arxiv_2311_03148.discDPCost_apply`,
  `Papers.arxiv_2311_03148.discDPCostNoStep`, `Papers.arxiv_2311_03148.discDPCostNoStep_def`,
  `Papers.arxiv_2311_03148.discDPCostNoStep_apply`, `Papers.arxiv_2311_03148.discDPCost_nonneg`,
  `Papers.arxiv_2311_03148.discDPCost_nonneg_of_isDiscDPFeasible`,
  `Papers.arxiv_2311_03148.discDPCostNoStep_nonneg`: feasibility and objectives for
  `\label{eq:DiscDPProb}` and its step-size-free penalty variant.
- `Papers.arxiv_2311_03148.approxDPValue`, `Papers.arxiv_2311_03148.approxDPValue_zero`,
  `Papers.arxiv_2311_03148.approxDPValue_succ`, `Papers.arxiv_2311_03148.approxDPStage`,
  `Papers.arxiv_2311_03148.approxDPStage_def`, `Papers.arxiv_2311_03148.approxDPStage_last`,
  `Papers.arxiv_2311_03148.approxDPStage_castSucc`,
  `Papers.arxiv_2311_03148.approxDPValue_nonneg`,
  `Papers.arxiv_2311_03148.approxDPStage_nonneg`,
  `Papers.arxiv_2311_03148.approxDPStage_le_rollout`,
  `Papers.arxiv_2311_03148.approxDPStage_zero_le_discDPCost_of_box`,
  `Papers.arxiv_2311_03148.exists_attaining_trajectory_of_finset`,
  `Papers.arxiv_2311_03148.exists_optimal_trajectory_of_finset`,
  `Papers.arxiv_2311_03148.approxDPValueNoStep`,
  `Papers.arxiv_2311_03148.approxDPValueNoStep_zero`,
  `Papers.arxiv_2311_03148.approxDPValueNoStep_succ`,
  `Papers.arxiv_2311_03148.approxDPStageNoStep`,
  `Papers.arxiv_2311_03148.approxDPStageNoStep_def`,
  `Papers.arxiv_2311_03148.approxDPStageNoStep_last`,
  `Papers.arxiv_2311_03148.approxDPStageNoStep_castSucc`,
  `Papers.arxiv_2311_03148.approxDPStageNoStep_le_rollout`,
  `Papers.arxiv_2311_03148.exists_optimal_trajectory_noStep_of_finset`: approximate DP Bellman
  recursions (both `h`-weighted and step-free), nonnegativity, rollout lower bounds (with uniform
  step-box feasibility), and exact attainment and optimality on finite control and step grids.
- `Papers.arxiv_2311_03148.literalApproxDPValue`,
`Papers.arxiv_2311_03148.literalApproxDPValue_zero`,
  `Papers.arxiv_2311_03148.literalApproxDPValue_succ`,
  `Papers.arxiv_2311_03148.erratum_ul_approx_value_function_decoupled_horizon`: literal stagewise
  recursion over `h ∈ stepSeqSet M T_min T_max` and concrete counterexample showing horizon
  collapse below the discrete DP minimum.

## Source correspondence

- `Text/dynamic_programming.tex` (lines 27–78):
  `Papers.arxiv_2311_03148.eulerStep`, `Papers.arxiv_2311_03148.IsDiscDPFeasible`,
  `Papers.arxiv_2311_03148.discDPCost`, `Papers.arxiv_2311_03148.discDPCostNoStep`,
  `Papers.arxiv_2311_03148.approxDPValue`, `Papers.arxiv_2311_03148.approxDPStage`,
  `Papers.arxiv_2311_03148.literalApproxDPValue`, and all Bellman bound, attainment, and erratum
  theorems.
- `Text/numerical_tests.tex` (line 93):
  `Papers.arxiv_2311_03148.discDPCostNoStep`, `Papers.arxiv_2311_03148.discDPCostNoStep_nonneg`,
  `Papers.arxiv_2311_03148.approxDPValueNoStep`, `Papers.arxiv_2311_03148.approxDPStageNoStep`,
  `Papers.arxiv_2311_03148.approxDPStageNoStep_le_rollout`,
  `Papers.arxiv_2311_03148.exists_optimal_trajectory_noStep_of_finset`.

## Formalization Notes

In `Text/dynamic_programming.tex` (line 57), the stagewise Bellman recursion minimizes
independently at
each stage $\ell$ over the full horizon step sequence $h \in \mathbb{H}$ while using only the single
entry $h_\ell$. Because choosing $h^{(\ell)} \in \mathbb{H}$ independently at each stage allows
setting $h^{(\ell)}_\ell = 0$ at every $\ell = 0, \dots, M-1$, the literal recursion collapses to
`0` on a concrete `2`-step problem where every `IsDiscDPFeasible` trajectory has `discDPCost ≥ 1`
(`Papers.arxiv_2311_03148.erratum_ul_approx_value_function_decoupled_horizon`). Using a per-step
increment set `H_step` (such as the box `[T_min / M, T_max / M]` described on line 67) yields a
valid lower bound on `discDPCost`
(`Papers.arxiv_2311_03148.approxDPStage_zero_le_discDPCost_of_box`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03148

/-! ### Explicit Euler dynamics and discrete DP problem -/

section DiscreteDPProblem

/-- Explicit Euler approximation of the low-dimensional dynamics:
$\bar{f}_h(w, v) = w + h \bar{f}(w, v)$. -/
def eulerStep {n_w n_v : ℕ}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (h : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) (v : EuclideanSpace ℝ (Fin n_v)) :
    EuclideanSpace ℝ (Fin n_w) :=
  w + h • f_bar w v

/-- Definitional unfolding of `Papers.arxiv_2311_03148.eulerStep`. -/
lemma eulerStep_def {n_w n_v : ℕ}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (h : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) (v : EuclideanSpace ℝ (Fin n_v)) :
    eulerStep f_bar h w v = w + h • f_bar w v :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2311_03148.eulerStep`. -/
@[simp, grind =]
lemma eulerStep_apply {n_w n_v : ℕ}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (h : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) (v : EuclideanSpace ℝ (Fin n_v)) (r : Fin n_w) :
    eulerStep f_bar h w v r = w r + h * f_bar w v r := by
  simp [eulerStep_def]

/-- Zero-step evaluation of `Papers.arxiv_2311_03148.eulerStep`: `eulerStep f_bar 0 w v = w`. -/
@[simp]
lemma eulerStep_zero {n_w n_v : ℕ}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (w : EuclideanSpace ℝ (Fin n_w)) (v : EuclideanSpace ℝ (Fin n_v)) :
    eulerStep f_bar 0 w v = w := by
  rw [eulerStep_def, zero_smul, add_zero]

/-- Feasibility predicate for the time-discretized low-dimensional dynamic programming problem
`\label{eq:DiscDPProb}`: `h ∈ stepSeqSet M T_min T_max`, `w 0 = Ω x₀`, `w i ∈ W` for all
`i : Fin (M + 1)`, and `v i ∈ V` with `w i.succ = eulerStep f_bar (h i) (w i.castSucc) (v i)` for
all `i : Fin M`. -/
def IsDiscDPFeasible {n_x n_w n_v M : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin n_w))) (V : Set (EuclideanSpace ℝ (Fin n_v)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
    (v : Fin M → EuclideanSpace ℝ (Fin n_v)) (h : Fin M → ℝ) : Prop :=
  h ∈ stepSeqSet M T_min T_max ∧ w 0 = Ω x₀ ∧ (∀ i : Fin (M + 1), w i ∈ W) ∧
    ∀ i : Fin M, v i ∈ V ∧ w i.succ = eulerStep f_bar (h i) (w i.castSucc) (v i)

/-- Definitional unfolding of `Papers.arxiv_2311_03148.IsDiscDPFeasible`. -/
lemma isDiscDPFeasible_def {n_x n_w n_v M : ℕ}
    (W : Set (EuclideanSpace ℝ (Fin n_w))) (V : Set (EuclideanSpace ℝ (Fin n_v)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (T_min T_max : ℝ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
    (v : Fin M → EuclideanSpace ℝ (Fin n_v)) (h : Fin M → ℝ) :
    IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max w v h =
      (h ∈ stepSeqSet M T_min T_max ∧ w 0 = Ω x₀ ∧ (∀ i : Fin (M + 1), w i ∈ W) ∧
        ∀ i : Fin M, v i ∈ V ∧ w i.succ = eulerStep f_bar (h i) (w i.castSucc) (v i)) :=
  rfl

/-- Characterization of `Papers.arxiv_2311_03148.IsDiscDPFeasible`. -/
@[simp, grind =]
lemma isDiscDPFeasible_iff {n_x n_w n_v M : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {v : Fin M → EuclideanSpace ℝ (Fin n_v)} {h : Fin M → ℝ} :
    IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max w v h ↔
      h ∈ stepSeqSet M T_min T_max ∧ w 0 = Ω x₀ ∧ (∀ i : Fin (M + 1), w i ∈ W) ∧
        ∀ i : Fin M, v i ∈ V ∧ w i.succ = eulerStep f_bar (h i) (w i.castSucc) (v i) :=
  Iff.rfl

/-- Objective functional of the discrete-time DP problem `\label{eq:DiscDPProb}`:
$\mathcal{M}(w_M) + \rho \sum_{i=0}^{M-1} h_i \mathcal{P}(w_i)$. -/
noncomputable def discDPCost {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) (h : Fin M → ℝ) : ℝ :=
  mayerCost X Ω b (w (Fin.last M)) + ρ * ∑ i : Fin M, h i * penaltyFun X Ω g (w i.castSucc)

/-- Definitional unfolding of `Papers.arxiv_2311_03148.discDPCost`. -/
lemma discDPCost_def {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) (h : Fin M → ℝ) :
    discDPCost X Ω g b ρ w h =
      mayerCost X Ω b (w (Fin.last M)) +
        ρ * ∑ i : Fin M, h i * penaltyFun X Ω g (w i.castSucc) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2311_03148.discDPCost`. -/
@[simp, grind =]
lemma discDPCost_apply {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) (h : Fin M → ℝ) :
    discDPCost X Ω g b ρ w h =
      mayerCost X Ω b (w (Fin.last M)) +
        ρ * ∑ i : Fin M, h i * penaltyFun X Ω g (w i.castSucc) :=
  rfl

/-- Step-size-free discrete-time DP objective variant without `h i` inside the running penalty
sum (`\cite[Eq. 6]{britzelmeier2023dynamic}`):
$\mathcal{M}(w_M) + \rho \sum_{i=0}^{M-1} \mathcal{P}(w_i)$. -/
noncomputable def discDPCostNoStep {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) : ℝ :=
  mayerCost X Ω b (w (Fin.last M)) + ρ * ∑ i : Fin M, penaltyFun X Ω g (w i.castSucc)

/-- Definitional unfolding of `Papers.arxiv_2311_03148.discDPCostNoStep`. -/
lemma discDPCostNoStep_def {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) :
    discDPCostNoStep X Ω g b ρ w =
      mayerCost X Ω b (w (Fin.last M)) + ρ * ∑ i : Fin M, penaltyFun X Ω g (w i.castSucc) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2311_03148.discDPCostNoStep`. -/
@[simp, grind =]
lemma discDPCostNoStep_apply {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (ρ : ℝ) (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) :
    discDPCostNoStep X Ω g b ρ w =
      mayerCost X Ω b (w (Fin.last M)) + ρ * ∑ i : Fin M, penaltyFun X Ω g (w i.castSucc) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2311_03148.discDPCost` when `0 ≤ ρ` and `∀ i, 0 ≤ h i`. -/
theorem discDPCost_nonneg {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    {w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)} {h : Fin M → ℝ}
    (hh : ∀ i : Fin M, 0 ≤ h i) :
    0 ≤ discDPCost X Ω g b ρ w h := by
  rw [discDPCost_def]
  refine add_nonneg (mayerCost_nonneg X Ω b (w (Fin.last M))) (mul_nonneg hρ ?_)
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i) (penaltyFun_nonneg X Ω g (w i.castSucc))

/-- Every `IsDiscDPFeasible` trajectory has nonnegative `discDPCost` when `0 ≤ ρ`. -/
theorem discDPCost_nonneg_of_isDiscDPFeasible {n_x n_w n_v n_g n_b M : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))}
    {W : Set (EuclideanSpace ℝ (Fin n_w))} {V : Set (EuclideanSpace ℝ (Fin n_v))}
    {Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w)}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w)}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T_min T_max : ℝ}
    {w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {v : Fin M → EuclideanSpace ℝ (Fin n_v)} {h : Fin M → ℝ}
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h_feas : IsDiscDPFeasible W V Ω f_bar x₀ T_min T_max w v h) :
    0 ≤ discDPCost X Ω g b ρ w h :=
  discDPCost_nonneg X Ω g b hρ
    (mem_stepSeqSet_iff.mp (isDiscDPFeasible_iff.mp h_feas).1).1

/-- Nonnegativity of `Papers.arxiv_2311_03148.discDPCostNoStep` when `0 ≤ ρ`. -/
theorem discDPCostNoStep_nonneg {n_x n_w n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)) :
    0 ≤ discDPCostNoStep X Ω g b ρ w := by
  rw [discDPCostNoStep_def]
  exact add_nonneg (mayerCost_nonneg X Ω b (w (Fin.last M)))
    (mul_nonneg hρ (Finset.sum_nonneg fun i _ ↦ penaltyFun_nonneg X Ω g (w i.castSucc)))

end DiscreteDPProblem

/-! ### Approximate dynamic programming Bellman recursion -/

section ApproxDP

/-- Backward approximate dynamic programming value function indexed by remaining steps `rem : ℕ`.
At `rem = 0` (terminal stage `M`), returns `mayerCost X Ω b w`. At `rem = k + 1` (stage
`M - (k + 1)` when `k + 1 ≤ M`), minimizes over `(v, h_step) ∈ G_v ×ˢ H_step` of the running
penalty `ρ * h_step * penaltyFun X Ω g w` plus the interpolated next-stage value using cell
vertices `interpVert` and weights `γ` at index `⟨M - k, _⟩`. -/
noncomputable def approxDPValue {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) : ℕ → EuclideanSpace ℝ (Fin n_w) → ℝ
  | 0, w => mayerCost X Ω b w
  | k + 1, w =>
    let idx : Fin (M + 1) := ⟨M - k, Nat.lt_succ_of_le (Nat.sub_le M k)⟩
    sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
      ρ * p.2 * penaltyFun X Ω g w +
        ∑ j : Fin (2 ^ n_w),
          γ idx j (eulerStep f_bar p.2 w p.1) *
            approxDPValue X Ω g b f_bar G_v H_step interpVert γ ρ k
              (interpVert idx j (eulerStep f_bar p.2 w p.1))) '' (G_v ×ˢ H_step))

/-- Base evaluation of `Papers.arxiv_2311_03148.approxDPValue` at `0` remaining steps. -/
@[simp]
lemma approxDPValue_zero {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPValue X Ω g b f_bar G_v H_step interpVert γ ρ 0 w = mayerCost X Ω b w :=
  rfl

/-- Recursive Bellman step of `Papers.arxiv_2311_03148.approxDPValue` at `k + 1` steps. -/
lemma approxDPValue_succ {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (k : ℕ) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPValue X Ω g b f_bar G_v H_step interpVert γ ρ (k + 1) w =
      let idx : Fin (M + 1) := ⟨M - k, Nat.lt_succ_of_le (Nat.sub_le M k)⟩
      sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
        ρ * p.2 * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ idx j (eulerStep f_bar p.2 w p.1) *
              approxDPValue X Ω g b f_bar G_v H_step interpVert γ ρ k
                (interpVert idx j (eulerStep f_bar p.2 w p.1))) '' (G_v ×ˢ H_step)) :=
  rfl

/-- Approximate DP value function indexed directly by stage `ℓ : Fin (M + 1)`, defined as
`approxDPValue ... (M - ℓ.1) w`. -/
noncomputable def approxDPStage {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (ℓ : Fin (M + 1)) (w : EuclideanSpace ℝ (Fin n_w)) : ℝ :=
  approxDPValue X Ω g b f_bar G_v H_step interpVert γ ρ (M - ℓ.1) w

/-- Definitional unfolding of `Papers.arxiv_2311_03148.approxDPStage`. -/
lemma approxDPStage_def {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (ℓ : Fin (M + 1)) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ ℓ w =
      approxDPValue X Ω g b f_bar G_v H_step interpVert γ ρ (M - ℓ.1) w :=
  rfl

/-- At the terminal stage `Fin.last M`, `approxDPStage` equals `mayerCost X Ω b w`. -/
@[simp]
theorem approxDPStage_last {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ (Fin.last M) w = mayerCost X Ω b w := by
  rw [approxDPStage_def, Fin.val_last, Nat.sub_self, approxDPValue_zero]

/-- Exact stagewise Bellman equation relating `approxDPStage ... ℓ.castSucc w` to
`approxDPStage ... ℓ.succ`. -/
theorem approxDPStage_castSucc {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (ℓ : Fin M) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.castSucc w =
      sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
        ρ * p.2 * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ ℓ.succ j (eulerStep f_bar p.2 w p.1) *
              approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.succ
                (interpVert ℓ.succ j (eulerStep f_bar p.2 w p.1))) '' (G_v ×ˢ H_step)) := by
  have hsub : M - ℓ.castSucc.1 = (M - ℓ.succ.1) + 1 := by
    rw [Fin.val_castSucc, Fin.val_succ]
    omega
  have hidx : (⟨M - (M - ℓ.succ.1), Nat.lt_succ_of_le (Nat.sub_le M _)⟩ : Fin (M + 1)) =
      ℓ.succ := by
    have hℓ : ℓ.1 < M := ℓ.isLt
    ext
    simp only [Fin.val_succ]
    omega
  rw [approxDPStage_def, hsub, approxDPValue_succ]
  dsimp only
  rw [hidx]
  rfl

/-- Nonnegativity of `Papers.arxiv_2311_03148.approxDPValue` when `0 ≤ ρ`, step sizes in `H_step`
and
interpolation weights `γ` are nonnegative, and `G_v`, `H_step` are nonempty. -/
theorem approxDPValue_nonneg {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Set (EuclideanSpace ℝ (Fin n_v))} {H_step : Set ℝ}
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hH_nonneg : ∀ h ∈ H_step, 0 ≤ h) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y)
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty)
    (rem : ℕ) (w : EuclideanSpace ℝ (Fin n_w)) :
    0 ≤ approxDPValue X Ω g b f_bar G_v H_step interpVert γ ρ rem w := by
  induction rem generalizing w with
  | zero => exact mayerCost_nonneg X Ω b w
  | succ k ih =>
    rw [approxDPValue_succ]
    refine le_csInf ((hGv.prod hH).image _) ?_
    rintro _ ⟨⟨v, h⟩, ⟨_, hh⟩, rfl⟩
    exact add_nonneg (mul_nonneg (mul_nonneg hρ (hH_nonneg h hh)) (penaltyFun_nonneg X Ω g w))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ _ j _) (ih _))

/-- Nonnegativity of `Papers.arxiv_2311_03148.approxDPStage` when `0 ≤ ρ`, step sizes in `H_step`
and
interpolation weights `γ` are nonnegative, and `G_v`, `H_step` are nonempty. -/
theorem approxDPStage_nonneg {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Set (EuclideanSpace ℝ (Fin n_v))} {H_step : Set ℝ}
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hH_nonneg : ∀ h ∈ H_step, 0 ≤ h) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y)
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty)
    (ℓ : Fin (M + 1)) (w : EuclideanSpace ℝ (Fin n_w)) :
    0 ≤ approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ ℓ w :=
  approxDPValue_nonneg X Ω g b f_bar interpVert γ hρ hH_nonneg hγ hGv hH (M - ℓ.1) w

private lemma bddBelow_approxDPStage_image {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Set (EuclideanSpace ℝ (Fin n_v))} {H_step : Set ℝ}
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hH_nonneg : ∀ h ∈ H_step, 0 ≤ h) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y)
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty)
    (ℓ : Fin M) (w : EuclideanSpace ℝ (Fin n_w)) :
    BddBelow ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
      ρ * p.2 * penaltyFun X Ω g w +
        ∑ j : Fin (2 ^ n_w),
          γ ℓ.succ j (eulerStep f_bar p.2 w p.1) *
            approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.succ
              (interpVert ℓ.succ j (eulerStep f_bar p.2 w p.1))) '' (G_v ×ˢ H_step)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨v, h⟩, ⟨_, hh⟩, rfl⟩
  exact add_nonneg (mul_nonneg (mul_nonneg hρ (hH_nonneg h hh)) (penaltyFun_nonneg X Ω g w))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ _ j _)
      (approxDPStage_nonneg X Ω g b f_bar interpVert γ hρ hH_nonneg hγ hGv hH _ _))

private lemma sum_ite_ge_sub_succ {M k : ℕ} (hk : k + 1 ≤ M) (f : Fin M → ℝ) :
    (∑ j : Fin M, if M - (k + 1) ≤ j.1 then f j else 0) =
      f ⟨M - (k + 1), by omega⟩ + ∑ j : Fin M, if M - k ≤ j.1 then f j else 0 := by
  let ℓ : Fin M := ⟨M - (k + 1), by omega⟩
  have hpt : ∀ j : Fin M,
      (if M - (k + 1) ≤ j.1 then f j else 0) =
        (if j = ℓ then f j else 0) + (if M - k ≤ j.1 then f j else 0) := by
    intro j
    by_cases hij : j = ℓ
    · subst hij
      have hnot : ¬ M - k ≤ ℓ.1 := by dsimp [ℓ]; omega
      have hle : M - (k + 1) ≤ ℓ.1 := by dsimp [ℓ]; omega
      simp [hle, hnot]
    · have hne : j.1 ≠ M - (k + 1) := fun h ↦ hij (Fin.ext h)
      by_cases hle : M - (k + 1) ≤ j.1
      · have hle' : M - k ≤ j.1 := by omega
        simp [hij, hle, hle']
      · have hnot' : ¬ M - k ≤ j.1 := by omega
        simp [hij, hle, hnot']
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private lemma sum_interp_exact {n_w M : ℕ}
    {G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w)}
    {γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ}
    (h_interp : ∀ (ℓ : Fin (M + 1)), ∀ y ∈ G_w ℓ,
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0)
    {ℓ : Fin (M + 1)} {y : EuclideanSpace ℝ (Fin n_w)} (hy : y ∈ G_w ℓ)
    (V : EuclideanSpace ℝ (Fin n_w) → ℝ) :
    (∑ j : Fin (2 ^ n_w), γ ℓ j y * V (interpVert ℓ j y)) = V y := by
  rcases h_interp ℓ y hy with ⟨j₀, hVert, hγ1, hγ0⟩
  rw [Finset.sum_eq_single j₀]
  · rw [hVert, hγ1, one_mul]
  · intro j _ hj
    rw [hγ0 j hj, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j₀))

private lemma telescope_stage_le {M : ℕ} (V : Fin (M + 1) → ℝ) (c : Fin M → ℝ) (m ρ : ℝ)
    (hlast : V (Fin.last M) ≤ m) (hstep : ∀ i : Fin M, V i.castSucc ≤ ρ * c i + V i.succ) :
    V 0 ≤ m + ρ * ∑ j : Fin M, c j := by
  have hsuff : ∀ k : ℕ, k ≤ M → V ⟨M - k, Nat.lt_succ_of_le (Nat.sub_le M k)⟩ ≤
      m + ρ * ∑ j : Fin M, if M - k ≤ j.1 then c j else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hl : (⟨M - 0, Nat.lt_succ_of_le (Nat.sub_le M 0)⟩ : Fin (M + 1)) = Fin.last M := by
        ext; simp
      have hz : (∑ j : Fin M, if M - 0 ≤ j.1 then c j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : ¬ M - 0 ≤ j.1 := by omega
        simp
      rw [hl, hz, mul_zero, add_zero]; exact hlast
    | succ k ih =>
      intro hk1
      let ℓ : Fin M := ⟨M - (k + 1), by omega⟩
      have hcast : (⟨M - (k + 1), Nat.lt_succ_of_le (Nat.sub_le M (k + 1))⟩ : Fin (M + 1)) =
          ℓ.castSucc := rfl
      have hsucc : (⟨M - k, Nat.lt_succ_of_le (Nat.sub_le M k)⟩ : Fin (M + 1)) = ℓ.succ := by
        ext; rw [Fin.val_succ]; dsimp [ℓ]; omega
      have ihk := ih (Nat.le_of_succ_le hk1)
      rw [hcast, sum_ite_ge_sub_succ hk1 c]; rw [hsucc] at ihk
      have hℓ_eq : (⟨M - (k + 1), by omega⟩ : Fin M) = ℓ := rfl
      rw [hℓ_eq, mul_add]; linarith [hstep ℓ]
  have hM := hsuff M le_rfl
  have h0 : (⟨M - M, Nat.lt_succ_of_le (Nat.sub_le M M)⟩ : Fin (M + 1)) = 0 := by ext; simp
  have hall : (∑ j : Fin M, if M - M ≤ j.1 then c j else 0) = ∑ j : Fin M, c j :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rwa [h0, hall] at hM

private lemma telescope_stage_eq {M : ℕ} (V : Fin (M + 1) → ℝ) (c : Fin M → ℝ) (m ρ : ℝ)
    (hlast : V (Fin.last M) = m) (hstep : ∀ i : Fin M, V i.castSucc = ρ * c i + V i.succ) :
    V 0 = m + ρ * ∑ j : Fin M, c j := by
  refine le_antisymm (telescope_stage_le V c m ρ hlast.le fun i ↦ (hstep i).le) ?_
  have hneg := telescope_stage_le (fun ℓ ↦ -V ℓ) c (-m) (-ρ) (by linarith)
    (fun i ↦ by linarith [hstep i])
  linarith

private lemma extract_finset_policy_rollout {n_w n_v M : ℕ}
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Finset (EuclideanSpace ℝ (Fin n_v))} {H_step : Finset ℝ}
    (G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))
    (V : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (stageCost : EuclideanSpace ℝ (Fin n_w) → ℝ → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin n_w))
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty) (hw₀ : w₀ ∈ G_w 0)
    (h_closed : ∀ (i : Fin M), ∀ w ∈ G_w i.castSucc, ∀ v ∈ G_v, ∀ h ∈ H_step,
      eulerStep f_bar h w v ∈ G_w i.succ)
    (hstep_exists : ∀ (i : Fin M) (w : EuclideanSpace ℝ (Fin n_w)), w ∈ G_w i.castSucc →
      ∃ v ∈ G_v, ∃ h ∈ H_step,
        V i.castSucc w = stageCost w h + V i.succ (eulerStep f_bar h w v)) :
    ∃ (wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
      (vSeq : Fin M → EuclideanSpace ℝ (Fin n_v)) (hSeq : Fin M → ℝ),
      wSeq 0 = w₀ ∧ (∀ ℓ : Fin (M + 1), wSeq ℓ ∈ G_w ℓ) ∧
        ∀ i : Fin M, vSeq i ∈ G_v ∧ hSeq i ∈ H_step ∧
          wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i) ∧
          V i.castSucc (wSeq i.castSucc) =
            stageCost (wSeq i.castSucc) (hSeq i) + V i.succ (wSeq i.succ) := by
  classical
  let stepChoice : Fin M → EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) × ℝ :=
    fun i w ↦
      if hw_mem : w ∈ G_w i.castSucc then
        let h_ex := hstep_exists i w hw_mem
        (Classical.choose h_ex, Classical.choose (Classical.choose_spec h_ex).2)
      else (hGv.choose, hH.choose)
  let wNat : ℕ → EuclideanSpace ℝ (Fin n_w) :=
    Nat.rec w₀ fun k prev ↦
      if hk : k < M then
        let p := stepChoice ⟨k, hk⟩ prev
        eulerStep f_bar p.2 prev p.1
      else prev
  have hwNat_mem : ∀ k : ℕ, ∀ hk : k ≤ M, wNat k ∈ G_w ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact hw₀
    | succ k ih =>
      intro hk1
      have hk : k < M := hk1
      have hprev : wNat k ∈ G_w (⟨k, hk⟩ : Fin M).castSucc := ih (Nat.le_of_lt hk)
      have hspec := Classical.choose_spec (hstep_exists ⟨k, hk⟩ (wNat k) hprev)
      have hspec2 := Classical.choose_spec hspec.2
      have hstep_eq : stepChoice ⟨k, hk⟩ (wNat k) =
          (Classical.choose (hstep_exists ⟨k, hk⟩ (wNat k) hprev),
            Classical.choose (Classical.choose_spec (hstep_exists ⟨k, hk⟩ (wNat k) hprev)).2) := by
        dsimp only [stepChoice]; split_ifs; rfl
      have hv_mem : (stepChoice ⟨k, hk⟩ (wNat k)).1 ∈ G_v := by rw [hstep_eq]; exact hspec.1
      have hh_mem : (stepChoice ⟨k, hk⟩ (wNat k)).2 ∈ H_step := by rw [hstep_eq]; exact hspec2.1
      have hsucc_eq : (⟨k + 1, Nat.lt_succ_of_le hk1⟩ : Fin (M + 1)) =
          (⟨k, hk⟩ : Fin M).succ := rfl
      rw [hsucc_eq]
      change (if hk' : k < M then
          let p := stepChoice ⟨k, hk'⟩ (wNat k)
          eulerStep f_bar p.2 (wNat k) p.1
        else wNat k) ∈ G_w (⟨k, hk⟩ : Fin M).succ
      split_ifs
      exact h_closed ⟨k, hk⟩ (wNat k) hprev _ hv_mem _ hh_mem
  let wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w) := fun ℓ ↦ wNat ℓ.1
  let vSeq : Fin M → EuclideanSpace ℝ (Fin n_v) := fun i ↦ (stepChoice i (wNat i.1)).1
  let hSeq : Fin M → ℝ := fun i ↦ (stepChoice i (wNat i.1)).2
  refine ⟨wSeq, vSeq, hSeq, rfl, fun ℓ ↦ hwNat_mem ℓ.1 (Nat.le_of_lt_succ ℓ.isLt), fun i ↦ ?_⟩
  have hprev : wNat i.1 ∈ G_w i.castSucc := hwNat_mem i.1 (Nat.le_of_lt i.isLt)
  have hspec := Classical.choose_spec (hstep_exists i (wNat i.1) hprev)
  have hspec2 := Classical.choose_spec hspec.2
  have hstep_eq : stepChoice i (wNat i.1) =
      (Classical.choose (hstep_exists i (wNat i.1) hprev),
        Classical.choose (Classical.choose_spec (hstep_exists i (wNat i.1) hprev)).2) := by
    dsimp only [stepChoice]; split_ifs; rfl
  have hv_mem : vSeq i ∈ G_v := by
    change (stepChoice i (wNat i.1)).1 ∈ G_v; rw [hstep_eq]; exact hspec.1
  have hh_mem : hSeq i ∈ H_step := by
    change (stepChoice i (wNat i.1)).2 ∈ H_step; rw [hstep_eq]; exact hspec2.1
  have hdyn_i : wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i) := by
    change (if hk' : i.1 < M then
        let p := stepChoice ⟨i.1, hk'⟩ (wNat i.1)
        eulerStep f_bar p.2 (wNat i.1) p.1
      else wNat i.1) = _
    split_ifs with h_lt
    · rfl
    · exact False.elim (h_lt i.isLt)
  have hbell_i : V i.castSucc (wSeq i.castSucc) =
      stageCost (wSeq i.castSucc) (hSeq i) + V i.succ (wSeq i.succ) := by
    rw [hdyn_i]
    change V i.castSucc (wNat i.1) = _
    dsimp only [vSeq, hSeq]; rw [hstep_eq]; exact hspec2.2
  exact ⟨hv_mem, hh_mem, hdyn_i, hbell_i⟩

/-- **Bellman lower bound along grid-admissible Euler rollouts**: if `0 ≤ ρ`, step sizes in
`H_step` and weights `γ` are nonnegative, `G_v` and `H_step` are nonempty, and interpolation is
exact on `G_w`, then for every trajectory `(wSeq, vSeq, hSeq)` staying in `(G_w, G_v, H_step)`
with explicit Euler transitions, `approxDPStage ... 0 (wSeq 0) ≤ discDPCost X Ω g b ρ wSeq hSeq`.
-/
theorem approxDPStage_le_rollout {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Set (EuclideanSpace ℝ (Fin n_v))} {H_step : Set ℝ}
    {G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w)}
    {γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hH_nonneg : ∀ h ∈ H_step, 0 ≤ h) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y)
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty)
    (h_interp : ∀ (ℓ : Fin (M + 1)), ∀ y ∈ G_w ℓ,
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0)
    {wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vSeq : Fin M → EuclideanSpace ℝ (Fin n_v)} {hSeq : Fin M → ℝ}
    (hw : ∀ ℓ : Fin (M + 1), wSeq ℓ ∈ G_w ℓ)
    (hv : ∀ i : Fin M, vSeq i ∈ G_v)
    (hh : ∀ i : Fin M, hSeq i ∈ H_step)
    (hdyn : ∀ i : Fin M, wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i)) :
    approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ 0 (wSeq 0) ≤
      discDPCost X Ω g b ρ wSeq hSeq := by
  rw [discDPCost_def]
  refine telescope_stage_le
    (fun ℓ ↦ approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ ℓ (wSeq ℓ))
    (fun i ↦ hSeq i * penaltyFun X Ω g (wSeq i.castSucc))
    (mayerCost X Ω b (wSeq (Fin.last M))) ρ
    (approxDPStage_last _ _ _ _ _ _ _ _ _ _ _).le (fun ℓ ↦ ?_)
  rw [approxDPStage_castSucc, ← mul_assoc]
  refine (csInf_le
    (bddBelow_approxDPStage_image X Ω g b f_bar interpVert γ hρ hH_nonneg hγ hGv hH ℓ
      (wSeq ℓ.castSucc))
    ⟨(vSeq ℓ, hSeq ℓ), ⟨hv ℓ, hh ℓ⟩, rfl⟩).trans_eq ?_
  dsimp only
  rw [← hdyn ℓ, sum_interp_exact h_interp (hw ℓ.succ)
    (approxDPStage X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.succ)]

/-- With the uniform time-step box `H_step = Set.Icc (T_min / M) (T_max / M)`, any rollout
`(wSeq, vSeq, hSeq)` satisfies `hSeq ∈ stepSeqSet M T_min T_max` and the Bellman lower bound
`approxDPStage ... 0 (wSeq 0) ≤ discDPCost X Ω g b ρ wSeq hSeq`. -/
theorem approxDPStage_zero_le_discDPCost_of_box {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Set (EuclideanSpace ℝ (Fin n_v))}
    {G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w)}
    {γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ}
    {T_min T_max ρ : ℝ} (hM : 0 < M) (hT : 0 ≤ T_min) (hρ : 0 ≤ ρ)
    (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y) (hGv : G_v.Nonempty)
    (h_interp : ∀ (ℓ : Fin (M + 1)), ∀ y ∈ G_w ℓ,
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0)
    {wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vSeq : Fin M → EuclideanSpace ℝ (Fin n_v)} {hSeq : Fin M → ℝ}
    (hw : ∀ ℓ : Fin (M + 1), wSeq ℓ ∈ G_w ℓ)
    (hv : ∀ i : Fin M, vSeq i ∈ G_v)
    (hh : ∀ i : Fin M, hSeq i ∈ Set.Icc (T_min / M) (T_max / M))
    (hdyn : ∀ i : Fin M, wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i)) :
    hSeq ∈ stepSeqSet M T_min T_max ∧
      approxDPStage X Ω g b f_bar G_v (Set.Icc (T_min / M) (T_max / M)) interpVert γ ρ 0
          (wSeq 0) ≤
        discDPCost X Ω g b ρ wSeq hSeq := by
  have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hH_nonneg : ∀ h ∈ Set.Icc (T_min / M) (T_max / M), 0 ≤ h := fun h hh_mem ↦
    le_trans (div_nonneg hT hM_nonneg) hh_mem.1
  have hH : (Set.Icc (T_min / M) (T_max / M)).Nonempty := ⟨hSeq ⟨0, hM⟩, hh ⟨0, hM⟩⟩
  refine ⟨mem_stepSeqSet_of_box_bounds hM hT (fun i ↦ hh i), ?_⟩
  exact approxDPStage_le_rollout X Ω g b f_bar hρ hH_nonneg hγ hGv hH h_interp hw hv hh hdyn

private lemma exists_sInf_finset_prod_attained {α β : Type*}
    {s : Finset α} {t : Finset β} (hs : s.Nonempty) (ht : t.Nonempty) (F : α × β → ℝ) :
    ∃ a ∈ s, ∃ b ∈ t, F (a, b) = sInf (F '' ((s : Set α) ×ˢ (t : Set β))) := by
  classical
  let st : Finset (α × β) := s ×ˢ t
  have hst : st.Nonempty := hs.product ht
  have himg_ne : (st.image F).Nonempty := hst.image F
  let m : ℝ := (st.image F).min' himg_ne
  obtain ⟨p, hp_mem, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (st.image F) himg_ne)
  have hcoe : (st : Set (α × β)) = (s : Set α) ×ˢ (t : Set β) := Finset.coe_product s t
  have hleast : IsLeast (F '' ((s : Set α) ×ˢ (t : Set β))) m := by
    refine ⟨⟨p, hcoe ▸ hp_mem, hp_eq⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ st := Finset.mem_product.mpr hq
    exact Finset.min'_le (st.image F) (F q) (Finset.mem_image_of_mem F hq')
  rcases Finset.mem_product.mp hp_mem with ⟨ha, hb⟩
  exact ⟨p.1, ha, p.2, hb, hp_eq.trans hleast.csInf_eq.symm⟩

/-- **Exact attainment on finite control and step grids**: when `G_v` and `H_step` are nonempty
`Finset`s, `G_w` is closed under `eulerStep` from `(G_v, H_step)`, and interpolation is exact on
`G_w`, there exists a grid-admissible Euler trajectory `(wSeq, vSeq, hSeq)` starting at `w₀` whose
`discDPCost` equals `approxDPStage ... 0 w₀`. -/
theorem exists_attaining_trajectory_of_finset {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Finset (EuclideanSpace ℝ (Fin n_v))} {H_step : Finset ℝ}
    (G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (w₀ : EuclideanSpace ℝ (Fin n_w))
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty)
    (hw₀ : w₀ ∈ G_w 0)
    (h_closed : ∀ (i : Fin M), ∀ w ∈ G_w i.castSucc, ∀ v ∈ G_v, ∀ h ∈ H_step,
      eulerStep f_bar h w v ∈ G_w i.succ)
    (h_interp : ∀ (ℓ : Fin (M + 1)), ∀ y ∈ G_w ℓ,
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0) :
    ∃ (wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
      (vSeq : Fin M → EuclideanSpace ℝ (Fin n_v)) (hSeq : Fin M → ℝ),
      wSeq 0 = w₀ ∧ (∀ ℓ : Fin (M + 1), wSeq ℓ ∈ G_w ℓ) ∧
        (∀ i : Fin M, vSeq i ∈ G_v ∧ hSeq i ∈ H_step ∧
          wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i)) ∧
        approxDPStage X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
          interpVert γ ρ 0 w₀ = discDPCost X Ω g b ρ wSeq hSeq := by
  have hstep_exists : ∀ (i : Fin M) (w : EuclideanSpace ℝ (Fin n_w)), w ∈ G_w i.castSucc →
      ∃ v ∈ G_v, ∃ h ∈ H_step,
        approxDPStage X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
            interpVert γ ρ i.castSucc w =
          ρ * h * penaltyFun X Ω g w +
            approxDPStage X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
              interpVert γ ρ i.succ (eulerStep f_bar h w v) := by
    intro i w hw_mem
    obtain ⟨v, hv_mem, h, hh_mem, hmin⟩ := exists_sInf_finset_prod_attained hGv hH
      (fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
        ρ * p.2 * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ i.succ j (eulerStep f_bar p.2 w p.1) *
              approxDPStage X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
                interpVert γ ρ i.succ (interpVert i.succ j (eulerStep f_bar p.2 w p.1)))
    refine ⟨v, hv_mem, h, hh_mem, ?_⟩
    rw [approxDPStage_castSucc, ← hmin]
    dsimp only
    rw [sum_interp_exact h_interp (h_closed i w hw_mem v hv_mem h hh_mem)
      (approxDPStage X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
        interpVert γ ρ i.succ)]
  obtain ⟨wSeq, vSeq, hSeq, hw0_eq, hw_mem, hstep_prop⟩ :=
    extract_finset_policy_rollout f_bar G_w
      (approxDPStage X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
        interpVert γ ρ)
      (fun w h ↦ ρ * h * penaltyFun X Ω g w) w₀ hGv hH hw₀ h_closed hstep_exists
  refine ⟨wSeq, vSeq, hSeq, hw0_eq, hw_mem,
    fun i ↦ ⟨(hstep_prop i).1, (hstep_prop i).2.1, (hstep_prop i).2.2.1⟩, ?_⟩
  rw [← hw0_eq, discDPCost_def]
  exact telescope_stage_eq
    (fun ℓ ↦ approxDPStage X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v)))
      (H_step : Set ℝ) interpVert γ ρ ℓ (wSeq ℓ))
    (fun i ↦ hSeq i * penaltyFun X Ω g (wSeq i.castSucc))
    (mayerCost X Ω b (wSeq (Fin.last M))) ρ
    (approxDPStage_last _ _ _ _ _ _ _ _ _ _ _)
    (fun i ↦ ((hstep_prop i).2.2.2).trans (by ring))

/-- **Bellman global optimality on finite control and step grids**: under nonnegativity of `ρ`,
step sizes in `H_step`, and weights `γ`, the attained finite-grid trajectory `(wSeq, vSeq, hSeq)`
minimizes `discDPCost X Ω g b ρ` over all grid-admissible Euler trajectories starting at `w₀`. -/
theorem exists_optimal_trajectory_of_finset {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Finset (EuclideanSpace ℝ (Fin n_v))} {H_step : Finset ℝ}
    (G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (w₀ : EuclideanSpace ℝ (Fin n_w))
    (hρ : 0 ≤ ρ) (hH_nonneg : ∀ h ∈ H_step, 0 ≤ h) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y)
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty) (hw₀ : w₀ ∈ G_w 0)
    (h_closed : ∀ (i : Fin M), ∀ w ∈ G_w i.castSucc, ∀ v ∈ G_v, ∀ h ∈ H_step,
      eulerStep f_bar h w v ∈ G_w i.succ)
    (h_interp : ∀ (ℓ : Fin (M + 1)), ∀ y ∈ G_w ℓ,
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0) :
    ∃ (wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
      (vSeq : Fin M → EuclideanSpace ℝ (Fin n_v)) (hSeq : Fin M → ℝ),
      wSeq 0 = w₀ ∧ (∀ ℓ : Fin (M + 1), wSeq ℓ ∈ G_w ℓ) ∧
        (∀ i : Fin M, vSeq i ∈ G_v ∧ hSeq i ∈ H_step ∧
          wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i)) ∧
        ∀ (w' : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
          (v' : Fin M → EuclideanSpace ℝ (Fin n_v)) (h' : Fin M → ℝ),
          w' 0 = w₀ → (∀ ℓ : Fin (M + 1), w' ℓ ∈ G_w ℓ) →
          (∀ i : Fin M, v' i ∈ G_v ∧ h' i ∈ H_step ∧
            w' i.succ = eulerStep f_bar (h' i) (w' i.castSucc) (v' i)) →
          discDPCost X Ω g b ρ wSeq hSeq ≤ discDPCost X Ω g b ρ w' h' := by
  obtain ⟨wSeq, vSeq, hSeq, hw0_eq, hw_mem, hstep, hatt⟩ :=
    exists_attaining_trajectory_of_finset X Ω g b f_bar G_w interpVert γ ρ w₀ hGv hH hw₀
      h_closed h_interp
  refine ⟨wSeq, vSeq, hSeq, hw0_eq, hw_mem, hstep, fun w' v' h' hw'0 hw'_mem h'_step ↦ ?_⟩
  rw [← hatt, ← hw'0]
  exact approxDPStage_le_rollout X Ω g b f_bar hρ (fun h hh ↦ hH_nonneg h hh) hγ
    (by exact hGv) (by exact hH) h_interp hw'_mem (fun i ↦ (h'_step i).1)
    (fun i ↦ (h'_step i).2.1) (fun i ↦ (h'_step i).2.2)

/-- Backward approximate DP value function for the step-size-free penalty variant
(`discDPCostNoStep`, `\cite[Eq. 6]{britzelmeier2023dynamic}`), where the running penalty term is
`ρ * penaltyFun X Ω g w` while the dynamics transition still uses `(v, h_step) ∈ G_v ×ˢ H_step`. -/
noncomputable def approxDPValueNoStep {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) : ℕ → EuclideanSpace ℝ (Fin n_w) → ℝ
  | 0, w => mayerCost X Ω b w
  | k + 1, w =>
    let idx : Fin (M + 1) := ⟨M - k, Nat.lt_succ_of_le (Nat.sub_le M k)⟩
    sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
      ρ * penaltyFun X Ω g w +
        ∑ j : Fin (2 ^ n_w),
          γ idx j (eulerStep f_bar p.2 w p.1) *
            approxDPValueNoStep X Ω g b f_bar G_v H_step interpVert γ ρ k
              (interpVert idx j (eulerStep f_bar p.2 w p.1))) '' (G_v ×ˢ H_step))

/-- Base evaluation of `Papers.arxiv_2311_03148.approxDPValueNoStep` at `0` remaining steps. -/
@[simp]
lemma approxDPValueNoStep_zero {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPValueNoStep X Ω g b f_bar G_v H_step interpVert γ ρ 0 w = mayerCost X Ω b w :=
  rfl

/-- Recursive Bellman step of `Papers.arxiv_2311_03148.approxDPValueNoStep` at `k + 1` steps. -/
lemma approxDPValueNoStep_succ {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (k : ℕ) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPValueNoStep X Ω g b f_bar G_v H_step interpVert γ ρ (k + 1) w =
      let idx : Fin (M + 1) := ⟨M - k, Nat.lt_succ_of_le (Nat.sub_le M k)⟩
      sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
        ρ * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ idx j (eulerStep f_bar p.2 w p.1) *
              approxDPValueNoStep X Ω g b f_bar G_v H_step interpVert γ ρ k
                (interpVert idx j (eulerStep f_bar p.2 w p.1))) '' (G_v ×ˢ H_step)) :=
  rfl

/-- Stage-indexed approximate DP value function for the step-size-free penalty variant
`discDPCostNoStep`. -/
noncomputable def approxDPStageNoStep {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (ℓ : Fin (M + 1)) (w : EuclideanSpace ℝ (Fin n_w)) : ℝ :=
  approxDPValueNoStep X Ω g b f_bar G_v H_step interpVert γ ρ (M - ℓ.1) w

/-- Definitional unfolding of `Papers.arxiv_2311_03148.approxDPStageNoStep`. -/
lemma approxDPStageNoStep_def {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (ℓ : Fin (M + 1)) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ ℓ w =
      approxDPValueNoStep X Ω g b f_bar G_v H_step interpVert γ ρ (M - ℓ.1) w :=
  rfl

/-- At `Fin.last M`, `approxDPStageNoStep` equals `mayerCost X Ω b w`. -/
@[simp]
theorem approxDPStageNoStep_last {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ (Fin.last M) w =
      mayerCost X Ω b w := by
  rw [approxDPStageNoStep_def, Fin.val_last, Nat.sub_self]
  rfl

/-- Exact stagewise Bellman equation for `Papers.arxiv_2311_03148.approxDPStageNoStep`. -/
theorem approxDPStageNoStep_castSucc {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (ℓ : Fin M) (w : EuclideanSpace ℝ (Fin n_w)) :
    approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.castSucc w =
      sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
        ρ * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ ℓ.succ j (eulerStep f_bar p.2 w p.1) *
              approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.succ
                (interpVert ℓ.succ j (eulerStep f_bar p.2 w p.1))) '' (G_v ×ˢ H_step)) := by
  have hsub : M - ℓ.castSucc.1 = (M - ℓ.succ.1) + 1 := by
    rw [Fin.val_castSucc, Fin.val_succ]
    omega
  have hidx : (⟨M - (M - ℓ.succ.1), Nat.lt_succ_of_le (Nat.sub_le M _)⟩ : Fin (M + 1)) =
      ℓ.succ := by
    have hℓ : ℓ.1 < M := ℓ.isLt
    ext
    simp only [Fin.val_succ]
    omega
  rw [approxDPStageNoStep_def, hsub, approxDPValueNoStep]
  rw [hidx]
  rfl

private lemma approxDPValueNoStep_nonneg {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Set (EuclideanSpace ℝ (Fin n_v))} {H_step : Set ℝ}
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y)
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty) (rem : ℕ) (w : EuclideanSpace ℝ (Fin n_w)) :
    0 ≤ approxDPValueNoStep X Ω g b f_bar G_v H_step interpVert γ ρ rem w := by
  induction rem generalizing w with
  | zero => exact mayerCost_nonneg X Ω b w
  | succ k ih =>
    rw [approxDPValueNoStep]
    refine le_csInf ((hGv.prod hH).image _) ?_
    rintro _ ⟨⟨v, h⟩, _, rfl⟩
    exact add_nonneg (mul_nonneg hρ (penaltyFun_nonneg X Ω g w))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ _ j _) (ih _))

/-- Bellman lower bound for the step-size-free objective `discDPCostNoStep` along any
grid-admissible Euler rollout. -/
theorem approxDPStageNoStep_le_rollout {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Set (EuclideanSpace ℝ (Fin n_v))} {H_step : Set ℝ}
    {G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w))}
    {interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w)}
    {γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y) (hGv : G_v.Nonempty) (hH : H_step.Nonempty)
    (h_interp : ∀ (ℓ : Fin (M + 1)), ∀ y ∈ G_w ℓ,
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0)
    {wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w)}
    {vSeq : Fin M → EuclideanSpace ℝ (Fin n_v)} {hSeq : Fin M → ℝ}
    (hw : ∀ ℓ : Fin (M + 1), wSeq ℓ ∈ G_w ℓ) (hv : ∀ i : Fin M, vSeq i ∈ G_v)
    (hh : ∀ i : Fin M, hSeq i ∈ H_step)
    (hdyn : ∀ i : Fin M, wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i)) :
    approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ 0 (wSeq 0) ≤
      discDPCostNoStep X Ω g b ρ wSeq := by
  rw [discDPCostNoStep_def]
  refine telescope_stage_le
    (fun ℓ ↦ approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ ℓ (wSeq ℓ))
    (fun i ↦ penaltyFun X Ω g (wSeq i.castSucc))
    (mayerCost X Ω b (wSeq (Fin.last M))) ρ
    (approxDPStageNoStep_last _ _ _ _ _ _ _ _ _ _ _).le (fun ℓ ↦ ?_)
  have hbdd : BddBelow ((fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
      ρ * penaltyFun X Ω g (wSeq ℓ.castSucc) +
        ∑ j : Fin (2 ^ n_w),
          γ ℓ.succ j (eulerStep f_bar p.2 (wSeq ℓ.castSucc) p.1) *
            approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.succ
              (interpVert ℓ.succ j (eulerStep f_bar p.2 (wSeq ℓ.castSucc) p.1))) ''
      (G_v ×ˢ H_step)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨v, h⟩, _, rfl⟩
    refine add_nonneg (mul_nonneg hρ (penaltyFun_nonneg X Ω g _))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ _ j _)
        (approxDPValueNoStep_nonneg X Ω g b f_bar interpVert γ hρ hγ hGv hH _ _))
  rw [approxDPStageNoStep_castSucc]
  refine (csInf_le hbdd ⟨(vSeq ℓ, hSeq ℓ), ⟨hv ℓ, hh ℓ⟩, rfl⟩).trans_eq ?_
  dsimp only
  rw [← hdyn ℓ, sum_interp_exact h_interp (hw ℓ.succ)
    (approxDPStageNoStep X Ω g b f_bar G_v H_step interpVert γ ρ ℓ.succ)]

/-- **Bellman attainment and global optimality for the step-size-free objective**
`discDPCostNoStep` on finite nonempty control and step grids `(G_v, H_step)` when `G_w` is closed
under `eulerStep` and interpolation is exact on `G_w`. -/
theorem exists_optimal_trajectory_noStep_of_finset {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    {G_v : Finset (EuclideanSpace ℝ (Fin n_v))} {H_step : Finset ℝ}
    (G_w : Fin (M + 1) → Set (EuclideanSpace ℝ (Fin n_w)))
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (w₀ : EuclideanSpace ℝ (Fin n_w)) (hρ : 0 ≤ ρ) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y)
    (hGv : G_v.Nonempty) (hH : H_step.Nonempty) (hw₀ : w₀ ∈ G_w 0)
    (h_closed : ∀ (i : Fin M), ∀ w ∈ G_w i.castSucc, ∀ v ∈ G_v, ∀ h ∈ H_step,
      eulerStep f_bar h w v ∈ G_w i.succ)
    (h_interp : ∀ (ℓ : Fin (M + 1)), ∀ y ∈ G_w ℓ,
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0) :
    ∃ (wSeq : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
      (vSeq : Fin M → EuclideanSpace ℝ (Fin n_v)) (hSeq : Fin M → ℝ),
      wSeq 0 = w₀ ∧ (∀ ℓ : Fin (M + 1), wSeq ℓ ∈ G_w ℓ) ∧
        (∀ i : Fin M, vSeq i ∈ G_v ∧ hSeq i ∈ H_step ∧
          wSeq i.succ = eulerStep f_bar (hSeq i) (wSeq i.castSucc) (vSeq i)) ∧
        approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v)))
          (H_step : Set ℝ) interpVert γ ρ 0 w₀ = discDPCostNoStep X Ω g b ρ wSeq ∧
        ∀ (w' : Fin (M + 1) → EuclideanSpace ℝ (Fin n_w))
          (v' : Fin M → EuclideanSpace ℝ (Fin n_v)) (h' : Fin M → ℝ),
          w' 0 = w₀ → (∀ ℓ : Fin (M + 1), w' ℓ ∈ G_w ℓ) →
          (∀ i : Fin M, v' i ∈ G_v ∧ h' i ∈ H_step ∧
            w' i.succ = eulerStep f_bar (h' i) (w' i.castSucc) (v' i)) →
          discDPCostNoStep X Ω g b ρ wSeq ≤ discDPCostNoStep X Ω g b ρ w' := by
  have hstep_exists : ∀ (i : Fin M) (w : EuclideanSpace ℝ (Fin n_w)), w ∈ G_w i.castSucc →
      ∃ v ∈ G_v, ∃ h ∈ H_step,
        approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
            interpVert γ ρ i.castSucc w =
          ρ * penaltyFun X Ω g w +
            approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v)))
              (H_step : Set ℝ) interpVert γ ρ i.succ (eulerStep f_bar h w v) := by
    intro i w hw_mem
    obtain ⟨v, hv_mem, h, hh_mem, hmin⟩ := exists_sInf_finset_prod_attained hGv hH
      (fun p : EuclideanSpace ℝ (Fin n_v) × ℝ ↦
        ρ * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ i.succ j (eulerStep f_bar p.2 w p.1) *
              approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v)))
                (H_step : Set ℝ) interpVert γ ρ i.succ
                (interpVert i.succ j (eulerStep f_bar p.2 w p.1)))
    refine ⟨v, hv_mem, h, hh_mem, ?_⟩
    rw [approxDPStageNoStep_castSucc, ← hmin]
    dsimp only
    rw [sum_interp_exact h_interp (h_closed i w hw_mem v hv_mem h hh_mem)
      (approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (H_step : Set ℝ)
        interpVert γ ρ i.succ)]
  obtain ⟨wSeq, vSeq, hSeq, hw0_eq, hw_mem, hstep_prop⟩ :=
    extract_finset_policy_rollout f_bar G_w
      (approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v)))
        (H_step : Set ℝ) interpVert γ ρ)
      (fun w _ ↦ ρ * penaltyFun X Ω g w) w₀ hGv hH hw₀ h_closed hstep_exists
  have hatt : approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v)))
      (H_step : Set ℝ) interpVert γ ρ 0 w₀ = discDPCostNoStep X Ω g b ρ wSeq := by
    rw [← hw0_eq, discDPCostNoStep_def]
    exact telescope_stage_eq
      (fun ℓ ↦ approxDPStageNoStep X Ω g b f_bar (G_v : Set (EuclideanSpace ℝ (Fin n_v)))
        (H_step : Set ℝ) interpVert γ ρ ℓ (wSeq ℓ))
      (fun i ↦ penaltyFun X Ω g (wSeq i.castSucc))
      (mayerCost X Ω b (wSeq (Fin.last M))) ρ
      (approxDPStageNoStep_last _ _ _ _ _ _ _ _ _ _ _) (fun i ↦ (hstep_prop i).2.2.2)
  refine ⟨wSeq, vSeq, hSeq, hw0_eq, hw_mem,
    fun i ↦ ⟨(hstep_prop i).1, (hstep_prop i).2.1, (hstep_prop i).2.2.1⟩, hatt,
    fun w' v' h' hw'0 hw'_mem h'_step ↦ ?_⟩
  rw [← hatt, ← hw'0]
  exact approxDPStageNoStep_le_rollout X Ω g b f_bar hρ hγ (by exact hGv) (by exact hH)
    h_interp hw'_mem (fun i ↦ (h'_step i).1) (fun i ↦ (h'_step i).2.1) (fun i ↦ (h'_step i).2.2)

end ApproxDP

/-! ### Literal Bellman recursion and decoupled-horizon erratum (`eq:UL_approx_value_function`) -/

section Erratum

/-- Literal stagewise approximate DP recursion from `\label{eq:UL_approx_value_function}`, which
minimizes independently at each stage `ℓ` over the full horizon step sequence
`h ∈ stepSeqSet M T_min T_max` while evaluating only `h ℓ`. -/
noncomputable def literalApproxDPValue {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (T_min T_max : ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) : ℕ → EuclideanSpace ℝ (Fin n_w) → ℝ
  | 0, w => mayerCost X Ω b w
  | k + 1, w =>
    if hk : k < M then
      let ℓ : Fin M := ⟨M - (k + 1), by omega⟩
      sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × (Fin M → ℝ) ↦
        ρ * p.2 ℓ * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ ℓ.succ j (eulerStep f_bar (p.2 ℓ) w p.1) *
              literalApproxDPValue X Ω g b f_bar G_v T_min T_max interpVert γ ρ k
                (interpVert ℓ.succ j (eulerStep f_bar (p.2 ℓ) w p.1))) ''
        (G_v ×ˢ stepSeqSet M T_min T_max))
    else 0

/-- Base evaluation of `Papers.arxiv_2311_03148.literalApproxDPValue` at `0` remaining steps. -/
@[simp]
lemma literalApproxDPValue_zero {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (T_min T_max : ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) :
    literalApproxDPValue X Ω g b f_bar G_v T_min T_max interpVert γ ρ 0 w = mayerCost X Ω b w :=
  rfl

/-- Recursive Bellman step of `Papers.arxiv_2311_03148.literalApproxDPValue` for `k < M`. -/
lemma literalApproxDPValue_succ {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (T_min T_max : ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    (ρ : ℝ) {k : ℕ} (hk : k < M) (w : EuclideanSpace ℝ (Fin n_w)) :
    literalApproxDPValue X Ω g b f_bar G_v T_min T_max interpVert γ ρ (k + 1) w =
      let ℓ : Fin M := ⟨M - (k + 1), by omega⟩
      sInf ((fun p : EuclideanSpace ℝ (Fin n_v) × (Fin M → ℝ) ↦
        ρ * p.2 ℓ * penaltyFun X Ω g w +
          ∑ j : Fin (2 ^ n_w),
            γ ℓ.succ j (eulerStep f_bar (p.2 ℓ) w p.1) *
              literalApproxDPValue X Ω g b f_bar G_v T_min T_max interpVert γ ρ k
                (interpVert ℓ.succ j (eulerStep f_bar (p.2 ℓ) w p.1))) ''
        (G_v ×ˢ stepSeqSet M T_min T_max)) := by
  rw [literalApproxDPValue]; split_ifs; rfl

private lemma literalApproxDPValue_nonneg {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (T_min T_max : ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y) (rem : ℕ) (w : EuclideanSpace ℝ (Fin n_w)) :
    0 ≤ literalApproxDPValue X Ω g b f_bar G_v T_min T_max interpVert γ ρ rem w := by
  induction rem generalizing w with
  | zero => exact mayerCost_nonneg X Ω b w
  | succ k ih =>
    by_cases hk : k < M
    · rw [literalApproxDPValue_succ _ _ _ _ _ _ _ _ _ _ _ hk]
      refine Real.sInf_nonneg fun _ ⟨⟨_, h⟩, ⟨_, hh⟩, hy⟩ ↦ hy ▸ ?_
      have hh0 := (mem_stepSeqSet_iff.mp hh).1 ⟨M - (k + 1), by omega⟩
      exact add_nonneg (mul_nonneg (mul_nonneg hρ hh0) (penaltyFun_nonneg X Ω g w))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ _ j _) (ih _))
    · simp [literalApproxDPValue, hk]

private lemma bddBelow_literalApproxDPValue_image {n_x n_w n_v n_g n_b M : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (Ω : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w))
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_g))
    (b : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_b))
    (f_bar : EuclideanSpace ℝ (Fin n_w) → EuclideanSpace ℝ (Fin n_v) →
      EuclideanSpace ℝ (Fin n_w))
    (G_v : Set (EuclideanSpace ℝ (Fin n_v))) (T_min T_max : ℝ)
    (interpVert : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) →
      EuclideanSpace ℝ (Fin n_w))
    (γ : Fin (M + 1) → Fin (2 ^ n_w) → EuclideanSpace ℝ (Fin n_w) → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hγ : ∀ ℓ j y, 0 ≤ γ ℓ j y) {k : ℕ} (hk : k < M)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    let ℓ : Fin M := ⟨M - (k + 1), by omega⟩
    BddBelow ((fun p : EuclideanSpace ℝ (Fin n_v) × (Fin M → ℝ) ↦
      ρ * p.2 ℓ * penaltyFun X Ω g w +
        ∑ j : Fin (2 ^ n_w),
          γ ℓ.succ j (eulerStep f_bar (p.2 ℓ) w p.1) *
            literalApproxDPValue X Ω g b f_bar G_v T_min T_max interpVert γ ρ k
              (interpVert ℓ.succ j (eulerStep f_bar (p.2 ℓ) w p.1))) ''
      (G_v ×ˢ stepSeqSet M T_min T_max)) := by
  intro ℓ
  refine ⟨0, fun _ ⟨⟨_, h⟩, ⟨_, hh⟩, hy⟩ ↦ hy ▸ ?_⟩
  exact add_nonneg (mul_nonneg (mul_nonneg hρ ((mem_stepSeqSet_iff.mp hh).1 ℓ))
      (penaltyFun_nonneg X Ω g w))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ _ j _)
      (literalApproxDPValue_nonneg X Ω g b f_bar G_v T_min T_max interpVert γ hρ hγ k _))

/-- **Erratum witness for the decoupled-horizon Bellman recursion**
(`\label{eq:UL_approx_value_function}`, `dynamic_programming.tex`, line 57):
on a concrete `2`-step problem with `T_min = 1`, `T_max = 2`, `ρ = 1`, `X = [0, 1]`, `W = ℝ`,
`V = G_v = {0}`, `Ω = b = id`, `g ≡ 1`, `f_bar ≡ 1`, `x₀ = 0`, and exact interpolation:
1. `IsDiscDPFeasible` is inhabited;
2. every `IsDiscDPFeasible` trajectory `(w, v, h)` has `1 ≤ discDPCost X Ω g b 1 w h`;
3. yet `literalApproxDPValue ... 2 0 = 0`, because stage `ℓ = 1` picks `![1, 0] ∈ stepSeqSet 2 1 2`
   and stage `ℓ = 0` picks `![0, 1] ∈ stepSeqSet 2 1 2`;
4. whereas the decoupled-step recursion `approxDPStage` with `H_step = {1 / 2}` (or the uniform
   box `Set.Icc (1 / 2) 1`) preserves the lower bound `1 ≤ approxDPStage ... 0 0`. -/
theorem erratum_ul_approx_value_function_decoupled_horizon :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc 0 1}
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let G_v : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let Ω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    let f_bar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let interpVert : Fin 3 → Fin (2 ^ 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ y ↦ y
    let γ : Fin 3 → Fin (2 ^ 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ j _ ↦ if j = 0 then 1 else 0
    (∃ (w : Fin 3 → EuclideanSpace ℝ (Fin 1)) (v : Fin 2 → EuclideanSpace ℝ (Fin 1))
        (h : Fin 2 → ℝ), IsDiscDPFeasible W V Ω f_bar x₀ 1 2 w v h) ∧
      (∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 1)) (v : Fin 2 → EuclideanSpace ℝ (Fin 1))
        (h : Fin 2 → ℝ), IsDiscDPFeasible W V Ω f_bar x₀ 1 2 w v h →
        1 ≤ discDPCost X Ω g b 1 w h) ∧
      literalApproxDPValue X Ω g b f_bar G_v 1 2 interpVert γ 1 2 0 = 0 ∧
      1 ≤ approxDPStage X Ω g b f_bar G_v ({1 / 2} : Set ℝ) interpVert γ 1 0 0 ∧
      1 ≤ approxDPStage X Ω g b f_bar G_v (Set.Icc (1 / 2 : ℝ) 1) interpVert γ 1 0 0 := by
  intro X W V G_v Ω b g f_bar x₀ interpVert γ
  have hX_ne : X.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hpen_ge_one : ∀ y : EuclideanSpace ℝ (Fin 1), 1 ≤ penaltyFun X Ω g y := fun y ↦ by
    rw [penaltyFun_def]
    refine le_csInf (hX_ne.image _) fun _ ⟨x, _, hy⟩ ↦ hy ▸ ?_
    have hsq : ‖posPartVec (g x)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, posPartVec_apply]
      have hg0 : g x 0 = 1 := rfl
      rw [hg0]; norm_num
    nlinarith [norm_nonneg (posPartVec (g x)), norm_nonneg (Ω x - y)]
  have hmayer0 : mayerCost X Ω b 0 = 0 :=
    mayerCost_eq_zero_of_feasible ⟨by norm_num, by norm_num⟩ rfl rfl
  have hγ_nonneg : ∀ (ℓ : Fin 3) (j : Fin (2 ^ 1)) (y : EuclideanSpace ℝ (Fin 1)),
      0 ≤ γ ℓ j y := fun _ j _ ↦ by dsimp [γ]; split_ifs <;> norm_num
  have hGv_ne : G_v.Nonempty := ⟨0, rfl⟩
  have hfeas_ex : ∃ (w : Fin 3 → EuclideanSpace ℝ (Fin 1)) (v : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (h : Fin 2 → ℝ), IsDiscDPFeasible W V Ω f_bar x₀ 1 2 w v h := by
    let w : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(i.1 : ℝ) / 2]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let h : Fin 2 → ℝ := fun _ ↦ 1 / 2
    refine ⟨w, v, h, isDiscDPFeasible_iff.mpr ⟨?_, ?_, fun _ ↦ trivial, fun i ↦ ⟨rfl, ?_⟩⟩⟩
    · exact mem_stepSeqSet_of_box_bounds (by norm_num) (by norm_num)
        (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    · ext r; fin_cases r; simp [w, x₀, Ω]
    · ext r; have hr0 : r = 0 := Subsingleton.elim r 0; subst hr0; rw [eulerStep_apply]
      have hf1 : f_bar (w i.castSucc) (v i) 0 = 1 := rfl
      have hhi : h i = 1 / 2 := rfl
      have hws : w i.succ 0 = ((i.1 : ℝ) + 1) / 2 := by simp [w, Fin.val_succ]
      have hwc : w i.castSucc 0 = (i.1 : ℝ) / 2 := by simp [w, Fin.val_castSucc]
      rw [hf1, hhi, hws, hwc]; ring
  have hdisc_ge_one : ∀ (w : Fin 3 → EuclideanSpace ℝ (Fin 1))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 1)) (h : Fin 2 → ℝ),
      IsDiscDPFeasible W V Ω f_bar x₀ 1 2 w v h → 1 ≤ discDPCost X Ω g b 1 w h := by
    intro w v h hfeas
    have hh_mem := (isDiscDPFeasible_iff.mp hfeas).1
    rcases mem_stepSeqSet_iff.mp hh_mem with ⟨hh_nonneg, hsum_ge, _⟩
    rw [discDPCost_def, one_mul, Fin.sum_univ_two]
    have h0 : h 0 ≤ h 0 * penaltyFun X Ω g (w 0) :=
      le_mul_of_one_le_right (hh_nonneg 0) (hpen_ge_one (w 0))
    have h1 : h 1 ≤ h 1 * penaltyFun X Ω g (w 1) :=
      le_mul_of_one_le_right (hh_nonneg 1) (hpen_ge_one (w 1))
    have hsum2 : h 0 + h 1 = ∑ i : Fin 2, h i := (Fin.sum_univ_two h).symm
    have hw0_cast : (0 : Fin 2).castSucc = 0 := rfl
    have hw1_cast : (1 : Fin 2).castSucc = 1 := rfl
    rw [hw0_cast, hw1_cast]
    linarith [mayerCost_nonneg X Ω b (w (Fin.last 2))]
  have h_interp_ex : ∀ (ℓ : Fin 3), ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      ∃ j₀, interpVert ℓ j₀ y = y ∧ γ ℓ j₀ y = 1 ∧ ∀ j ≠ j₀, γ ℓ j y = 0 :=
    fun _ _ _ ↦ ⟨0, rfl, rfl, fun j hj ↦ by dsimp [γ]; split_ifs <;> first | contradiction | rfl⟩
  have hlit_1 : literalApproxDPValue X Ω g b f_bar G_v 1 2 interpVert γ 1 1 0 = 0 := by
    refine le_antisymm ?_
      (literalApproxDPValue_nonneg X Ω g b f_bar G_v 1 2 interpVert γ zero_le_one hγ_nonneg 1 0)
    rw [literalApproxDPValue_succ _ _ _ _ _ _ _ _ _ _ _ (by norm_num : 0 < 2)]
    have h10 : (![1, 0] : Fin 2 → ℝ) ∈ stepSeqSet 2 1 2 := by
      refine mem_stepSeqSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num
      · rw [Fin.sum_univ_two]
        constructor <;> norm_num
    have hbdd := bddBelow_literalApproxDPValue_image X Ω g b f_bar G_v 1 2 interpVert γ
      zero_le_one hγ_nonneg (by norm_num : 0 < 2) 0
    have hle := csInf_le hbdd ⟨((0 : EuclideanSpace ℝ (Fin 1)), (![1, 0] : Fin 2 → ℝ)),
      ⟨rfl, h10⟩, rfl⟩
    dsimp only at hle
    have hidx1 : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
    have h10_1 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
    rw [hidx1, h10_1, mul_zero, zero_mul, zero_add, eulerStep_zero,
      sum_interp_exact h_interp_ex (ℓ := (1 : Fin 2).succ) (Set.mem_univ _),
      literalApproxDPValue_zero, hmayer0] at hle
    exact hle
  have hlit_2 : literalApproxDPValue X Ω g b f_bar G_v 1 2 interpVert γ 1 2 0 = 0 := by
    refine le_antisymm ?_
      (literalApproxDPValue_nonneg X Ω g b f_bar G_v 1 2 interpVert γ zero_le_one hγ_nonneg 2 0)
    rw [literalApproxDPValue_succ _ _ _ _ _ _ _ _ _ _ _ (by norm_num : 1 < 2)]
    have h01 : (![0, 1] : Fin 2 → ℝ) ∈ stepSeqSet 2 1 2 := by
      refine mem_stepSeqSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num
      · rw [Fin.sum_univ_two]
        constructor <;> norm_num
    have hbdd := bddBelow_literalApproxDPValue_image X Ω g b f_bar G_v 1 2 interpVert γ
      zero_le_one hγ_nonneg (by norm_num : 1 < 2) 0
    have hle := csInf_le hbdd ⟨((0 : EuclideanSpace ℝ (Fin 1)), (![0, 1] : Fin 2 → ℝ)),
      ⟨rfl, h01⟩, rfl⟩
    dsimp only at hle
    have hidx0 : (⟨2 - 2, by omega⟩ : Fin 2) = 0 := rfl
    have h01_0 : (![0, 1] : Fin 2 → ℝ) 0 = 0 := rfl
    rw [hidx0, h01_0, mul_zero, zero_mul, zero_add, eulerStep_zero,
      sum_interp_exact h_interp_ex (ℓ := (0 : Fin 2).succ) (Set.mem_univ _), hlit_1] at hle
    exact hle
  have hbox_ge : ∀ (H_step : Set ℝ), H_step.Nonempty → (∀ h ∈ H_step, (1 / 2 : ℝ) ≤ h) →
      1 ≤ approxDPStage X Ω g b f_bar G_v H_step interpVert γ 1 0 0 := by
    intro H_step hH_ne hH_lb
    have hH_nonneg : ∀ h ∈ H_step, 0 ≤ h := fun h hh ↦ le_trans (by norm_num) (hH_lb h hh)
    have hstage1 : ∀ y : EuclideanSpace ℝ (Fin 1),
        (1 / 2 : ℝ) ≤ approxDPStage X Ω g b f_bar G_v H_step interpVert γ 1 1 y := fun y ↦ by
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, approxDPStage_castSucc]
      refine le_csInf ((hGv_ne.prod hH_ne).image _) fun _ ⟨⟨v, h⟩, ⟨_, hh⟩, hy⟩ ↦ hy ▸ ?_
      have h1 : (1 / 2 : ℝ) ≤ 1 * h * penaltyFun X Ω g y := by nlinarith [hpen_ge_one y, hH_lb h hh]
      have h2 : 0 ≤ ∑ j : Fin (2 ^ 1),
          γ (1 : Fin 2).succ j (eulerStep f_bar h y v) *
            approxDPStage X Ω g b f_bar G_v H_step interpVert γ 1 (1 : Fin 2).succ
              (interpVert (1 : Fin 2).succ j (eulerStep f_bar h y v)) := by
        refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
        · exact hγ_nonneg (1 : Fin 2).succ j (eulerStep f_bar h y v)
        · exact approxDPStage_nonneg X Ω g b f_bar interpVert γ zero_le_one hH_nonneg
            hγ_nonneg hGv_ne hH_ne _ _
      linarith
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, approxDPStage_castSucc]
    refine le_csInf ((hGv_ne.prod hH_ne).image _) fun _ ⟨⟨v, h⟩, ⟨_, hh⟩, hy⟩ ↦ hy ▸ ?_
    have h1 : (1 / 2 : ℝ) ≤ 1 * h * penaltyFun X Ω g 0 := by nlinarith [hpen_ge_one 0, hH_lb h hh]
    have h2 : (1 / 2 : ℝ) ≤ ∑ j : Fin (2 ^ 1),
        γ (0 : Fin 2).succ j (eulerStep f_bar h 0 v) *
          approxDPStage X Ω g b f_bar G_v H_step interpVert γ 1 (0 : Fin 2).succ
            (interpVert (0 : Fin 2).succ j (eulerStep f_bar h 0 v)) := by
      rw [sum_interp_exact h_interp_ex (ℓ := (0 : Fin 2).succ) (Set.mem_univ _)]
      exact hstage1 _
    linarith
  exact ⟨hfeas_ex, hdisc_ge_one, hlit_2,
    hbox_ge {1 / 2} ⟨1 / 2, rfl⟩ (fun _ hh ↦ le_of_eq hh.symm),
    hbox_ge (Set.Icc (1 / 2) 1) ⟨1 / 2, ⟨le_rfl, by norm_num⟩⟩ (fun _ hh ↦ hh.1)⟩

end Erratum

end Papers.arxiv_2311_03148
