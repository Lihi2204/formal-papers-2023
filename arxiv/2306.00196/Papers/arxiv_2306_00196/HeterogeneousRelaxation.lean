module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.DiscreteOptimality

/-!
# Heterogeneous Restless Bandits: `LP-Het` Relaxation, `FTVA` Coupling, and Disagreement Rate

This module formalizes Appendix H.1 and the disagreement-rate bound in Appendix H.2 of
`arXiv:2306.00196v1`, extending the single-armed LP relaxation (`\eqref{eq:lp-single-het}`), the
`Follow-the-Virtual-Advice` (`FTVA`) coupled Markov chain, and the $O(\sqrt{N})$ disagreement-rate
bound to $N$ heterogeneous arms partitioned into $K$ types:

1. **Heterogeneous setup and `LP-Het` (`\eqref{eq:lp-single-het}`)**: `hetMaxAbsReward`,
   `typeFraction`, `IsHetSingleArmLPFeasible`, `hetSingleArmLPObj`, `IsHetSingleArmLPOptimal`,
   `IsHetNArmStationaryJointDist`, `hetNArmAverageReward`, `hetEmpiricalArmOccupancy`, and
   `hetNArmAverageReward_le_hetSingleArmLPObj_of_isHetSingleArmLPOptimal`.
2. **Heterogeneous `FTVA` coupling and disagreement-rate bound**: `hetVirtualActionDist`,
   `hetProdStateDist`, `hetProdStateActionDist`, `hetInstDisagreeRate`, `hetFTVACoupledStateStep`,
   `hetFTVAJointMatrix`, `IsHetFTVAStationaryDist`, `exists_isHetFTVAStationaryDist`,
   `hetAvgDisagreeRate`, `hetAvgDisagreeRate_sq_le_sum_var`, `hetAvgDisagreeRate_sq_le`,
   `hetAvgDisagreeRate_le_half_sqrt`, and `sum_arm_active_eq_budget_of_sum_typeFraction`.

## Main declarations

* `Papers.arxiv_2306_00196.hetMaxAbsReward`, `Papers.arxiv_2306_00196.typeFraction`,
  `Papers.arxiv_2306_00196.IsHetSingleArmLPFeasible`,
  `Papers.arxiv_2306_00196.hetSingleArmLPObj`,
  `Papers.arxiv_2306_00196.IsHetSingleArmLPOptimal`,
  `Papers.arxiv_2306_00196.IsHetNArmStationaryJointDist`,
  `Papers.arxiv_2306_00196.hetNArmAverageReward`,
  `Papers.arxiv_2306_00196.hetEmpiricalArmOccupancy`,
  `Papers.arxiv_2306_00196.hetNArmAverageReward_le_hetSingleArmLPObj_of_isHetSingleArmLPOptimal`
* `Papers.arxiv_2306_00196.hetVirtualActionDist`, `Papers.arxiv_2306_00196.hetProdStateDist`,
  `Papers.arxiv_2306_00196.hetProdStateActionDist`,
  `Papers.arxiv_2306_00196.hetInstDisagreeRate`,
  `Papers.arxiv_2306_00196.hetFTVACoupledStateStep`,
  `Papers.arxiv_2306_00196.hetFTVAJointMatrix`,
  `Papers.arxiv_2306_00196.IsHetFTVAStationaryDist`,
  `Papers.arxiv_2306_00196.exists_isHetFTVAStationaryDist`,
  `Papers.arxiv_2306_00196.hetAvgDisagreeRate`,
  `Papers.arxiv_2306_00196.hetAvgDisagreeRate_le_half_sqrt`,
  `Papers.arxiv_2306_00196.sum_arm_active_eq_budget_of_sum_typeFraction`

## Source correspondence

* `heterogeneous-proof-neurips23f.tex`: Appendix H.1
  (`\eqref{eq:lp-single-het}`, `\eqref{eq:expect-budget-constraint-het}`,
  `\eqref{eq:flow-balance-equation-het}`, `\eqref{eq:non-negative-constraint-het}`,
  `\eqref{eq:single-arm-opt-def}`) and Appendix H.2 (disagreement-rate bound).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Heterogeneous $N$-Armed Restless Bandit Problem and `LP-Het` -/

section HetMaxAbsReward
variable {S : Type*}

/-- Maximum absolute single-arm reward $r_{\max} = \sup_{k, s, a} |r_k(s, a)|$ across all $K$ arm
types. -/
noncomputable def hetMaxAbsReward {K : ℕ} (r : Fin K → S → Fin 2 → ℝ) : ℝ :=
  ⨆ (k : Fin K) (s : S) (a : Fin 2), |r k s a|
lemma hetMaxAbsReward_def {K : ℕ} (r : Fin K → S → Fin 2 → ℝ) :
    hetMaxAbsReward r = ⨆ (k : Fin K) (s : S) (a : Fin 2), |r k s a| := rfl

/-- `hetMaxAbsReward r` is always nonnegative. -/
theorem hetMaxAbsReward_nonneg {K : ℕ} (r : Fin K → S → Fin 2 → ℝ) : 0 ≤ hetMaxAbsReward r := by
  rw [hetMaxAbsReward_def]
  exact Real.iSup_nonneg fun k ↦ Real.iSup_nonneg fun s ↦ Real.iSup_nonneg fun a ↦ abs_nonneg _

variable [Finite S]

/-- Every single-arm reward $|r_k(s, a)|$ is bounded above by `hetMaxAbsReward r`. -/
theorem abs_le_hetMaxAbsReward {K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (k : Fin K) (s : S) (a : Fin 2) : |r k s a| ≤ hetMaxAbsReward r := by
  rw [hetMaxAbsReward_def]
  let f1 : Fin 2 → ℝ := fun a' ↦ |r k s a'|
  let f2 : S → ℝ := fun s' ↦ ⨆ a' : Fin 2, |r k s' a'|
  let f3 : Fin K → ℝ := fun k' ↦ ⨆ (s' : S) (a' : Fin 2), |r k' s' a'|
  exact (le_ciSup (f := f1) (Set.toFinite _).bddAbove a).trans
    ((le_ciSup (f := f2) (Set.toFinite _).bddAbove s).trans
      (le_ciSup (f := f3) (Set.toFinite _).bddAbove k))

/-- The difference between any two single-arm rewards is at most `2 * hetMaxAbsReward r`. -/
theorem sub_le_two_mul_hetMaxAbsReward {K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (k : Fin K) (s : S) (a : Fin 2) (k' : Fin K) (s' : S) (a' : Fin 2) :
    r k s a - r k' s' a' ≤ 2 * hetMaxAbsReward r := by
  calc r k s a - r k' s' a' ≤ |r k s a - r k' s' a'| := le_abs_self _
    _ ≤ |r k s a| + |r k' s' a'| := abs_sub _ _
    _ ≤ hetMaxAbsReward r + hetMaxAbsReward r :=
        add_le_add (abs_le_hetMaxAbsReward r k s a) (abs_le_hetMaxAbsReward r k' s' a')
    _ = 2 * hetMaxAbsReward r := (two_mul _).symm
end HetMaxAbsReward

section TypeFraction

/-- Empirical fraction $\beta_k = |\{i \in [N] : k(i) = k\}| / N$ of arms of type `k`. -/
noncomputable def typeFraction {N K : ℕ} (armType : Fin N → Fin K) (k : Fin K) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ) / (N : ℝ)
lemma typeFraction_def {N K : ℕ} (armType : Fin N → Fin K) : typeFraction armType =
    fun k ↦ ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ) / (N : ℝ) := rfl
@[simp, grind =] lemma typeFraction_apply {N K : ℕ} (armType : Fin N → Fin K) (k : Fin K) :
    typeFraction armType k =
      ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ) / (N : ℝ) := rfl

/-- `typeFraction armType k` is always nonnegative. -/
theorem typeFraction_nonneg {N K : ℕ} (armType : Fin N → Fin K) (k : Fin K) :
    0 ≤ typeFraction armType k := by rw [typeFraction_apply]; positivity

/-- For `0 < N`, multiplying `typeFraction armType k` by `N` recovers the count of type-`k`
arms. -/
theorem typeFraction_mul_natCast {N K : ℕ} (hN : 0 < N) (armType : Fin N → Fin K) (k : Fin K) :
    typeFraction armType k * (N : ℝ) =
      ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ) := by
  rw [typeFraction_apply]; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')

/-- Averaging a type-dependent quantity `g (armType i)` across the `N` arms equals the
`typeFraction`-weighted sum over all types. -/
theorem one_div_mul_sum_armType_eq {N K : ℕ} (armType : Fin N → Fin K) (g : Fin K → ℝ) :
    (1 / (N : ℝ)) * ∑ i : Fin N, g (armType i) = ∑ k : Fin K, typeFraction armType k * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (armType i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ armType i = k), g (armType i) =
      ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ) * g k := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2
  rw [h1, typeFraction_apply]; ring

/-- For `0 < N`, the empirical type fractions sum to `1`. -/
theorem sum_typeFraction {N K : ℕ} (hN : 0 < N) (armType : Fin N → Fin K) :
    ∑ k : Fin K, typeFraction armType k = 1 := by
  have h1 := (one_div_mul_sum_armType_eq armType (fun _ ↦ (1 : ℝ))).symm
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [h1]; exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')
end TypeFraction

section HetSingleArmLPDefs
variable {S : Type*} [Fintype S]

/-- Feasibility of a type-indexed family of state-action occupancy vectors
`y : Fin K → S × Fin 2 → ℝ` for the heterogeneous single-armed linear programming relaxation
`LP-Het` with type weights `β` and active-action budget fraction `α`. -/
def IsHetSingleArmLPFeasible {K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ) (β : Fin K → ℝ)
    (α : ℝ) (y : Fin K → S × Fin 2 → ℝ) : Prop :=
  (∑ k : Fin K, ∑ s : S, β k * y k (s, 1) = α) ∧ (∀ k : Fin K, ∀ s : S,
      ∑ s' : S, ∑ a : Fin 2, y k (s', a) * P k s' a s = ∑ a : Fin 2, y k (s, a)) ∧
    (∀ k : Fin K, ∑ p : S × Fin 2, y k p = 1) ∧ (∀ k : Fin K, ∀ p : S × Fin 2, 0 ≤ y k p)
lemma isHetSingleArmLPFeasible_def {K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ) (β : Fin K → ℝ)
    (α : ℝ) (y : Fin K → S × Fin 2 → ℝ) : IsHetSingleArmLPFeasible P β α y =
      ((∑ k : Fin K, ∑ s : S, β k * y k (s, 1) = α) ∧ (∀ k : Fin K, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, y k (s', a) * P k s' a s = ∑ a : Fin 2, y k (s, a)) ∧
        (∀ k : Fin K, ∑ p : S × Fin 2, y k p = 1) ∧
        (∀ k : Fin K, ∀ p : S × Fin 2, 0 ≤ y k p)) := rfl
@[simp, grind =]
lemma isHetSingleArmLPFeasible_iff {K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ) (β : Fin K → ℝ)
    (α : ℝ) (y : Fin K → S × Fin 2 → ℝ) : IsHetSingleArmLPFeasible P β α y ↔
      (∑ k : Fin K, ∑ s : S, β k * y k (s, 1) = α) ∧ (∀ k : Fin K, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, y k (s', a) * P k s' a s = ∑ a : Fin 2, y k (s, a)) ∧
        (∀ k : Fin K, ∑ p : S × Fin 2, y k p = 1) ∧
        (∀ k : Fin K, ∀ p : S × Fin 2, 0 ≤ y k p) := Iff.rfl
lemma IsHetSingleArmLPFeasible.budget {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {β : Fin K → ℝ} {α : ℝ} {y : Fin K → S × Fin 2 → ℝ}
    (hy : IsHetSingleArmLPFeasible P β α y) : ∑ k : Fin K, ∑ s : S, β k * y k (s, 1) = α := hy.1
lemma IsHetSingleArmLPFeasible.flow_balance {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {β : Fin K → ℝ} {α : ℝ} {y : Fin K → S × Fin 2 → ℝ}
    (hy : IsHetSingleArmLPFeasible P β α y) (k : Fin K) (s : S) :
    ∑ s' : S, ∑ a : Fin 2, y k (s', a) * P k s' a s = ∑ a : Fin 2, y k (s, a) := hy.2.1 k s
lemma IsHetSingleArmLPFeasible.sum_eq_one {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {β : Fin K → ℝ} {α : ℝ} {y : Fin K → S × Fin 2 → ℝ}
    (hy : IsHetSingleArmLPFeasible P β α y) (k : Fin K) : ∑ p : S × Fin 2, y k p = 1 := hy.2.2.1 k
lemma IsHetSingleArmLPFeasible.nonneg {K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    {β : Fin K → ℝ} {α : ℝ} {y : Fin K → S × Fin 2 → ℝ}
    (hy : IsHetSingleArmLPFeasible P β α y) (k : Fin K) (p : S × Fin 2) : 0 ≤ y k p :=
  hy.2.2.2 k p

/-- Every type-`k` component of a feasible `LP-Het` occupancy family is feasible for the
homogeneous single-armed LP of type `k` with active rate `∑ s, y k (s, 1)`. -/
theorem IsHetSingleArmLPFeasible.isSingleArmLPFeasible {K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {β : Fin K → ℝ} {α : ℝ}
    {y : Fin K → S × Fin 2 → ℝ} (hy : IsHetSingleArmLPFeasible P β α y) (k : Fin K) :
    IsSingleArmLPFeasible (P k) (∑ s : S, y k (s, 1)) (y k) :=
  (isSingleArmLPFeasible_iff (P k) _ (y k)).mpr
    ⟨rfl, hy.flow_balance k, hy.sum_eq_one k, hy.nonneg k⟩

/-- Objective value $\sum_{k \in [K]} \sum_{s, a} \beta_k r_k(s, a) y_k(s, a)$ of `LP-Het`. -/
def hetSingleArmLPObj {K : ℕ} (r : Fin K → S → Fin 2 → ℝ) (β : Fin K → ℝ)
    (y : Fin K → S × Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ p : S × Fin 2, β k * r k p.1 p.2 * y k p
lemma hetSingleArmLPObj_def {K : ℕ} (r : Fin K → S → Fin 2 → ℝ) (β : Fin K → ℝ)
    (y : Fin K → S × Fin 2 → ℝ) :
    hetSingleArmLPObj r β y = ∑ k : Fin K, ∑ p : S × Fin 2, β k * r k p.1 p.2 * y k p := rfl

/-- Decomposition of `hetSingleArmLPObj` into the `β`-weighted sum of type-wise
`singleArmLPObj (r k) (y k)`. -/
theorem hetSingleArmLPObj_eq_sum_singleArmLPObj {K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (β : Fin K → ℝ) (y : Fin K → S × Fin 2 → ℝ) :
    hetSingleArmLPObj r β y = ∑ k : Fin K, β k * singleArmLPObj (r k) (y k) := by
  rw [hetSingleArmLPObj_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [singleArmLPObj_def, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Optimality of a state-action occupancy family `yStar` for `LP-Het`. -/
def IsHetSingleArmLPOptimal {K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (r : Fin K → S → Fin 2 → ℝ) (β : Fin K → ℝ) (α : ℝ) (yStar : Fin K → S × Fin 2 → ℝ) : Prop :=
  IsHetSingleArmLPFeasible P β α yStar ∧ ∀ y : Fin K → S × Fin 2 → ℝ,
    IsHetSingleArmLPFeasible P β α y → hetSingleArmLPObj r β y ≤ hetSingleArmLPObj r β yStar
lemma isHetSingleArmLPOptimal_def {K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (r : Fin K → S → Fin 2 → ℝ) (β : Fin K → ℝ) (α : ℝ) (yStar : Fin K → S × Fin 2 → ℝ) :
    IsHetSingleArmLPOptimal P r β α yStar =
      (IsHetSingleArmLPFeasible P β α yStar ∧ ∀ y : Fin K → S × Fin 2 → ℝ,
        IsHetSingleArmLPFeasible P β α y →
          hetSingleArmLPObj r β y ≤ hetSingleArmLPObj r β yStar) := rfl
@[simp, grind =] lemma isHetSingleArmLPOptimal_iff {K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (r : Fin K → S → Fin 2 → ℝ) (β : Fin K → ℝ) (α : ℝ) (yStar : Fin K → S × Fin 2 → ℝ) :
    IsHetSingleArmLPOptimal P r β α yStar ↔
      IsHetSingleArmLPFeasible P β α yStar ∧ ∀ y : Fin K → S × Fin 2 → ℝ,
        IsHetSingleArmLPFeasible P β α y →
          hetSingleArmLPObj r β y ≤ hetSingleArmLPObj r β yStar := Iff.rfl
lemma IsHetSingleArmLPOptimal.isHetSingleArmLPFeasible {K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {r : Fin K → S → Fin 2 → ℝ}
    {β : Fin K → ℝ} {α : ℝ} {yStar : Fin K → S × Fin 2 → ℝ}
    (h : IsHetSingleArmLPOptimal P r β α yStar) : IsHetSingleArmLPFeasible P β α yStar := h.1
lemma IsHetSingleArmLPOptimal.le_obj {K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {r : Fin K → S → Fin 2 → ℝ}
    {β : Fin K → ℝ} {α : ℝ} {yStar y : Fin K → S × Fin 2 → ℝ}
    (hStar : IsHetSingleArmLPOptimal P r β α yStar) (hy : IsHetSingleArmLPFeasible P β α y) :
    hetSingleArmLPObj r β y ≤ hetSingleArmLPObj r β yStar := hStar.2 y hy
end HetSingleArmLPDefs

section HetNArmRelaxation
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Stationary joint state-action distribution of a heterogeneous $N$-armed policy with hard
per-step budget `B` and per-arm stationary flow balance under `P (armType i)`. -/
def IsHetNArmStationaryJointDist {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (armType : Fin N → Fin K) (B : ℕ) (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
    (∀ i : Fin N, ∀ s : S,
      ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * P (armType i) s' a s =
        ∑ a : Fin 2, armMarginal μ i (s, a))
lemma isHetNArmStationaryJointDist_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (armType : Fin N → Fin K) (B : ℕ) (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    IsHetNArmStationaryJointDist P armType B μ =
      ((∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ i : Fin N, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * P (armType i) s' a s =
            ∑ a : Fin 2, armMarginal μ i (s, a))) := rfl
@[simp, grind =] lemma isHetNArmStationaryJointDist_iff {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (armType : Fin N → Fin K) (B : ℕ) (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    IsHetNArmStationaryJointDist P armType B μ ↔
      (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ i : Fin N, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * P (armType i) s' a s =
            ∑ a : Fin 2, armMarginal μ i (s, a)) := Iff.rfl

/-- Long-run average reward per arm $V_N^\pi$ of a heterogeneous $N$-armed policy under joint
state-action distribution `μ`. -/
noncomputable def hetNArmAverageReward {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (armType : Fin N → Fin K) (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ p : S × Fin 2, armMarginal μ i p * r (armType i) p.1 p.2
lemma hetNArmAverageReward_def {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (armType : Fin N → Fin K) (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    hetNArmAverageReward r armType μ =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ p : S × Fin 2, armMarginal μ i p * r (armType i) p.1 p.2 :=
  rfl

/-- Type-wise empirical state-action occupancy measure induced by a heterogeneous $N$-armed joint
distribution `μ`. -/
noncomputable def hetEmpiricalArmOccupancy {N K : ℕ} (armType : Fin N → Fin K)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (k : Fin K) (p : S × Fin 2) : ℝ :=
  (1 / ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ)) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ armType i = k), armMarginal μ i p
lemma hetEmpiricalArmOccupancy_def {N K : ℕ} (armType : Fin N → Fin K)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : hetEmpiricalArmOccupancy armType μ = fun k p ↦
      (1 / ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ armType i = k), armMarginal μ i p := rfl
@[simp, grind =] lemma hetEmpiricalArmOccupancy_apply {N K : ℕ} (armType : Fin N → Fin K)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (k : Fin K) (p : S × Fin 2) :
    hetEmpiricalArmOccupancy armType μ k p =
      (1 / ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ armType i = k), armMarginal μ i p := rfl

/-- Product of `typeFraction armType k` and `hetEmpiricalArmOccupancy armType μ k p` equals the
$1/N$-scaled sum of arm marginals over type-`k` arms. -/
theorem typeFraction_mul_hetEmpiricalArmOccupancy {N K : ℕ} (armType : Fin N → Fin K)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (k : Fin K) (p : S × Fin 2) :
    typeFraction armType k * hetEmpiricalArmOccupancy armType μ k p = (1 / (N : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ armType i = k), armMarginal μ i p := by
  rw [typeFraction_apply, hetEmpiricalArmOccupancy_apply]
  by_cases hcard : (Finset.univ.filter fun i : Fin N ↦ armType i = k).card = 0
  · simp [Finset.card_eq_zero.mp hcard]
  · have hcard_ne : ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hcard
    field_simp [hcard_ne]

private lemma fin_two_val_cast_eq_ite_het (a : Fin 2) :
    ((a.val : ℕ) : ℝ) = if a = 1 then 1 else 0 := by fin_cases a <;> simp

/-- For any valid heterogeneous $N$-armed stationary joint distribution `μ` with $B = \alpha N$,
if every type has at least one arm, `hetEmpiricalArmOccupancy armType μ` is feasible for
`LP-Het`. -/
theorem isHetSingleArmLPFeasible_hetEmpiricalArmOccupancy {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {armType : Fin N → Fin K} {α : ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hN : 0 < N)
    (hType : ∀ k : Fin K, (Finset.univ.filter fun i : Fin N ↦ armType i = k).Nonempty)
    (hB : (B : ℝ) = α * (N : ℝ)) (hμ : IsHetNArmStationaryJointDist P armType B μ) :
    IsHetSingleArmLPFeasible P (typeFraction armType) α (hetEmpiricalArmOccupancy armType μ) := by
  obtain ⟨hnn, hsum1, hbud, hflow⟩ := hμ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [isHetSingleArmLPFeasible_iff]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_comm]
    have hsum_k (s : S) :
        ∑ k : Fin K, typeFraction armType k * hetEmpiricalArmOccupancy armType μ k (s, 1) =
          (1 / (N : ℝ)) * ∑ i : Fin N, armMarginal μ i (s, 1) := by
      simp_rw [typeFraction_mul_hetEmpiricalArmOccupancy, ← Finset.mul_sum]; congr 1
      exact Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (armType i)) _
    simp_rw [hsum_k, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [sum_state_armMarginal, Finset.sum_filter]; rw [Finset.sum_comm]
    have hact_sum :
        ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ i : Fin N, (if x.2 i = 1 then μ x else 0) =
          (B : ℝ) := by
      calc ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ i : Fin N, (if x.2 i = 1 then μ x else 0)
          = ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x * ∑ i : Fin N, ((x.2 i).val : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [fin_two_val_cast_eq_ite_het (x.2 i)]; split_ifs <;> ring
        _ = ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x * (B : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rcases eq_or_lt_of_le (hnn x) with hx0 | hx_pos
            · rw [← hx0, zero_mul, zero_mul]
            · rw [← Nat.cast_sum, hbud x hx_pos]
        _ = (B : ℝ) := by rw [← Finset.sum_mul, hsum1, one_mul]
    rw [hact_sum, hB]; field_simp [hN_ne]
  · intro k s; simp_rw [hetEmpiricalArmOccupancy_apply]
    have hswap : ∑ s' : S, ∑ a : Fin 2,
            ((1 / ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ)) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ armType i = k),
                armMarginal μ i (s', a)) * P k s' a s =
          (1 / ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ armType i = k),
              ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * P k s' a s := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; congr 1
      exact (Finset.sum_congr rfl fun s' _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := Fin 2))]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2, hflow i s]
  · intro k
    have hcard_ne : ((Finset.univ.filter fun i : Fin N ↦ armType i = k).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hType k)).ne'
    simp_rw [hetEmpiricalArmOccupancy_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [sum_armMarginal, hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hcard_ne
  · intro k p; rw [hetEmpiricalArmOccupancy_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [armMarginal_apply]; exact Finset.sum_nonneg fun x _ ↦ hnn x

/-- Evaluating `hetSingleArmLPObj` at `hetEmpiricalArmOccupancy armType μ` recovers
`hetNArmAverageReward r armType μ`. -/
theorem hetSingleArmLPObj_hetEmpiricalArmOccupancy {N K : ℕ} (r : Fin K → S → Fin 2 → ℝ)
    (armType : Fin N → Fin K) (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    hetSingleArmLPObj r (typeFraction armType) (hetEmpiricalArmOccupancy armType μ) =
      hetNArmAverageReward r armType μ := by
  rw [hetSingleArmLPObj_def, hetNArmAverageReward_def, Finset.sum_comm]
  have hinner (p : S × Fin 2) :
      ∑ k : Fin K, typeFraction armType k * r k p.1 p.2 * hetEmpiricalArmOccupancy armType μ k p =
        (1 / (N : ℝ)) * ∑ i : Fin N, armMarginal μ i p * r (armType i) p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (armType i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_right_comm, typeFraction_mul_hetEmpiricalArmOccupancy, mul_assoc, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hinner, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- Heterogeneous LP relaxation upper bound ($V_1^{\mathrm{rel}} \ge V_N^*$): for any valid
heterogeneous $N$-armed stationary joint distribution `μ` with $B = \alpha N$ and any optimal
`LP-Het` solution `yStar`, the per-arm average reward is bounded above by the `LP-Het` optimal
value. -/
theorem hetNArmAverageReward_le_hetSingleArmLPObj_of_isHetSingleArmLPOptimal {N K B : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {r : Fin K → S → Fin 2 → ℝ} {armType : Fin N → Fin K} {α : ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} {yStar : Fin K → S × Fin 2 → ℝ} (hN : 0 < N)
    (hType : ∀ k : Fin K, (Finset.univ.filter fun i : Fin N ↦ armType i = k).Nonempty)
    (hB : (B : ℝ) = α * (N : ℝ)) (hμ : IsHetNArmStationaryJointDist P armType B μ)
    (hyStar : IsHetSingleArmLPOptimal P r (typeFraction armType) α yStar) :
    hetNArmAverageReward r armType μ ≤ hetSingleArmLPObj r (typeFraction armType) yStar := by
  rw [← hetSingleArmLPObj_hetEmpiricalArmOccupancy r armType μ]
  exact hyStar.le_obj (isHetSingleArmLPFeasible_hetEmpiricalArmOccupancy hN hType hB hμ)
end HetNArmRelaxation

/-! ### Part 2: Heterogeneous `FTVA` Coupling and Disagreement-Rate Bound -/

section HetVirtualAndProductDist
variable {S : Type*}

/-- Conditional distribution $\prod_{i=1}^N \bar{\pi}_{k(i)}(\widehat{a}_i \mid \widehat{s}_i)$ of
the virtual action vector `aHat` given virtual states `sHat` under type-indexed policies `π`. -/
def hetVirtualActionDist {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (sHat : Fin N → S) (aHat : Fin N → Fin 2) : ℝ :=
  ∏ i : Fin N, π (armType i) (sHat i) (aHat i)
lemma hetVirtualActionDist_def {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (sHat : Fin N → S) : hetVirtualActionDist π armType sHat =
      fun aHat ↦ ∏ i : Fin N, π (armType i) (sHat i) (aHat i) := rfl
@[simp, grind =] lemma hetVirtualActionDist_apply {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    hetVirtualActionDist π armType sHat aHat = ∏ i : Fin N, π (armType i) (sHat i) (aHat i) := rfl

/-- When each `π k` is row-stochastic, `hetVirtualActionDist π armType sHat` is a probability
distribution on `Fin N → Fin 2`. -/
theorem isProbDist_hetVirtualActionDist {N K : ℕ} {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K) (sHat : Fin N → S) :
    IsProbDist (hetVirtualActionDist π armType sHat) := by
  rw [isProbDist_iff]
  refine ⟨fun aHat ↦ Finset.prod_nonneg fun i _ ↦ (hπ (armType i)).nonneg (sHat i) (aHat i), ?_⟩
  simp_rw [hetVirtualActionDist_apply, ← Fintype.prod_sum (fun i a ↦ π (armType i) (sHat i) a),
    (hπ _).row_sum, Finset.prod_const_one]

/-- Heterogeneous product virtual state distribution
$\prod_{i=1}^N \nu_{k(i)}(\widehat{s}_i)$. -/
def hetProdStateDist {N K : ℕ} (ν : Fin K → S → ℝ) (armType : Fin N → Fin K)
    (sHat : Fin N → S) : ℝ :=
  ∏ i : Fin N, ν (armType i) (sHat i)
lemma hetProdStateDist_def {N K : ℕ} (ν : Fin K → S → ℝ) (armType : Fin N → Fin K) :
    hetProdStateDist ν armType = fun sHat ↦ ∏ i : Fin N, ν (armType i) (sHat i) := rfl
@[simp, grind =] lemma hetProdStateDist_apply {N K : ℕ} (ν : Fin K → S → ℝ)
    (armType : Fin N → Fin K) (sHat : Fin N → S) :
    hetProdStateDist ν armType sHat = ∏ i : Fin N, ν (armType i) (sHat i) := rfl

/-- Heterogeneous product virtual state-action distribution
$\prod_{i=1}^N \nu_{k(i)}(\widehat{s}_i) \bar{\pi}_{k(i)}(\widehat{a}_i \mid \widehat{s}_i)$. -/
def hetProdStateActionDist {N K : ℕ} (ν : Fin K → S → ℝ) (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (saHat : (Fin N → S) × (Fin N → Fin 2)) : ℝ :=
  ∏ i : Fin N, (ν (armType i) (saHat.1 i) * π (armType i) (saHat.1 i) (saHat.2 i))
lemma hetProdStateActionDist_def {N K : ℕ} (ν : Fin K → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K) :
    hetProdStateActionDist ν π armType = fun saHat ↦
      ∏ i : Fin N, (ν (armType i) (saHat.1 i) * π (armType i) (saHat.1 i) (saHat.2 i)) := rfl
@[simp, grind =] lemma hetProdStateActionDist_apply {N K : ℕ} (ν : Fin K → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (saHat : (Fin N → S) × (Fin N → Fin 2)) : hetProdStateActionDist ν π armType saHat =
      ∏ i : Fin N, (ν (armType i) (saHat.1 i) * π (armType i) (saHat.1 i) (saHat.2 i)) := rfl

/-- Factorization of `hetProdStateActionDist` into `hetProdStateDist` and
`hetVirtualActionDist`. -/
theorem hetProdStateActionDist_eq_mul {N K : ℕ} (ν : Fin K → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) : hetProdStateActionDist ν π armType (sHat, aHat) =
      hetProdStateDist ν armType sHat * hetVirtualActionDist π armType sHat aHat := by
  rw [hetProdStateActionDist_apply, hetProdStateDist_apply, hetVirtualActionDist_apply,
    Finset.prod_mul_distrib]

/-- Instantaneous disagreement rate $d(\widehat{\mathbf{s}})$ under heterogeneous policies `π`. -/
def hetInstDisagreeRate {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (B : ℕ) (sHat : Fin N → S) : ℝ :=
  ∑ aHat : Fin N → Fin 2,
    hetVirtualActionDist π armType sHat aHat * |∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ)|
lemma hetInstDisagreeRate_def {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (B : ℕ) :
    hetInstDisagreeRate π armType B = fun sHat ↦ ∑ aHat : Fin N → Fin 2,
      hetVirtualActionDist π armType sHat aHat * |∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ)| :=
  rfl
@[simp, grind =] lemma hetInstDisagreeRate_apply {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (B : ℕ) (sHat : Fin N → S) :
    hetInstDisagreeRate π armType B sHat = ∑ aHat : Fin N → Fin 2,
      hetVirtualActionDist π armType sHat aHat * |∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ)| :=
  rfl

/-- Given virtual states `sHat`, the expected number of arms on which an `FTVA` action selector
disagrees with `aHat` equals `hetInstDisagreeRate π armType B sHat`. -/
theorem sum_card_disagree_eq_hetInstDisagreeRate {N K : ℕ} (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (B : ℕ) (sHat : Fin N → S) (sel : (Fin N → Fin 2) → (Fin N → Fin 2))
    (hsel : ∀ aHat : Fin N → Fin 2, IsFTVAActionSelection B aHat (sel aHat)) :
    ∑ aHat : Fin N → Fin 2, hetVirtualActionDist π armType sHat aHat *
        (((Finset.univ.filter fun i : Fin N ↦ sel aHat i ≠ aHat i).card : ℕ) : ℝ) =
      hetInstDisagreeRate π armType B sHat := by
  rw [hetInstDisagreeRate_apply]
  exact Finset.sum_congr rfl fun aHat _ ↦ by rw [card_disagree_eq_abs_sub (hsel aHat)]
end HetVirtualAndProductDist

section HetProdProbDist
variable {S : Type*} [Fintype S]

/-- If each `ν k` is a probability distribution, `hetProdStateDist ν armType` is a probability
distribution on `Fin N → S`. -/
theorem isProbDist_hetProdStateDist {N K : ℕ} {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) (armType : Fin N → Fin K) :
    IsProbDist (hetProdStateDist ν armType) := by
  rw [isProbDist_iff]
  refine ⟨fun sHat ↦ Finset.prod_nonneg fun i _ ↦ (hν (armType i)).nonneg (sHat i), ?_⟩
  simp_rw [hetProdStateDist_apply, ← Fintype.prod_sum, (hν _).sum_eq_one, Finset.prod_const_one]

/-- If each `ν k` is a probability distribution and each `π k` is row-stochastic,
`hetProdStateActionDist ν π armType` is a probability distribution on
`(Fin N → S) × (Fin N → Fin 2)`. -/
theorem isProbDist_hetProdStateActionDist {N K : ℕ} {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K) :
    IsProbDist (hetProdStateActionDist ν π armType) := by
  rw [isProbDist_iff]
  refine ⟨fun saHat ↦ Finset.prod_nonneg fun i _ ↦
    mul_nonneg ((hν (armType i)).nonneg (saHat.1 i))
      ((hπ (armType i)).nonneg (saHat.1 i) (saHat.2 i)), ?_⟩
  rw [Fintype.sum_prod_type]; simp_rw [hetProdStateActionDist_eq_mul, ← Finset.mul_sum,
    (isProbDist_hetVirtualActionDist hπ armType _).sum_eq_one, mul_one,
    (isProbDist_hetProdStateDist hν armType).sum_eq_one]
end HetProdProbDist

section HetCoupledStepAndJointMatrix
variable {S : Type*} [DecidableEq S]

/-- Heterogeneous $N$-arm product coupled state transition kernel under `FTVA`. -/
def hetFTVACoupledStateStep {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (armType : Fin N → Fin K) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (s' sHat' : Fin N → S) : ℝ :=
  ∏ i : Fin N, coupledArmStep (P (armType i)) (s i) (a i) (sHat i) (aHat i) (s' i) (sHat' i)
lemma hetFTVACoupledStateStep_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (armType : Fin N → Fin K) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    hetFTVACoupledStateStep P armType s a sHat aHat = fun s' sHat' ↦ ∏ i : Fin N,
        coupledArmStep (P (armType i)) (s i) (a i) (sHat i) (aHat i) (s' i) (sHat' i) := rfl
@[simp, grind =] lemma hetFTVACoupledStateStep_apply {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (armType : Fin N → Fin K) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (s' sHat' : Fin N → S) :
    hetFTVACoupledStateStep P armType s a sHat aHat s' sHat' = ∏ i : Fin N,
        coupledArmStep (P (armType i)) (s i) (a i) (sHat i) (aHat i) (s' i) (sHat' i) := rfl

/-- One-step transition matrix of the joint real-and-virtual state Markov chain
$(\mathbf{S}(t), \widehat{\mathbf{S}}(t))$ under heterogeneous `FTVA`. -/
def hetFTVAJointMatrix {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Matrix ((Fin N → S) × (Fin N → S)) ((Fin N → S) × (Fin N → S)) ℝ :=
  Matrix.of fun ssHat ssHat' ↦ ∑ aHat : Fin N → Fin 2,
      hetVirtualActionDist π armType ssHat.2 aHat *
        hetFTVACoupledStateStep P armType ssHat.1 (sel ssHat.1 ssHat.2 aHat)
          ssHat.2 aHat ssHat'.1 ssHat'.2
lemma hetFTVAJointMatrix_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    hetFTVAJointMatrix P π armType sel = Matrix.of fun ssHat ssHat' ↦ ∑ aHat : Fin N → Fin 2,
      hetVirtualActionDist π armType ssHat.2 aHat *
        hetFTVACoupledStateStep P armType ssHat.1 (sel ssHat.1 ssHat.2 aHat)
          ssHat.2 aHat ssHat'.1 ssHat'.2 := rfl
@[simp, grind =] lemma hetFTVAJointMatrix_apply {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (ssHat ssHat' : (Fin N → S) × (Fin N → S)) :
    hetFTVAJointMatrix P π armType sel ssHat ssHat' = ∑ aHat : Fin N → Fin 2,
      hetVirtualActionDist π armType ssHat.2 aHat *
        hetFTVACoupledStateStep P armType ssHat.1 (sel ssHat.1 ssHat.2 aHat)
          ssHat.2 aHat ssHat'.1 ssHat'.2 := rfl
end HetCoupledStepAndJointMatrix

section HetCoupledStepMarginals
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Marginalizing `hetFTVACoupledStateStep` over the real next state `s'` yields the product
virtual transition probability. -/
theorem sum_real_hetFTVACoupledStateStep_eq {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) (armType : Fin N → Fin K)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (sHat' : Fin N → S) :
    ∑ s' : Fin N → S, hetFTVACoupledStateStep P armType s a sHat aHat s' sHat' =
      ∏ i : Fin N, P (armType i) (sHat i) (aHat i) (sHat' i) := by
  simp_rw [hetFTVACoupledStateStep_apply, ← Fintype.prod_sum (fun i u ↦
    coupledArmStep (P (armType i)) (s i) (a i) (sHat i) (aHat i) u (sHat' i))]
  exact Finset.prod_congr rfl fun i _ ↦ sum_real_coupledArmStep_eq (hP (armType i)) _ _ _ _ _

/-- Marginalizing `hetFTVACoupledStateStep` over the virtual next state `sHat'` yields the product
real transition probability. -/
theorem sum_virtual_hetFTVACoupledStateStep_eq {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) (armType : Fin N → Fin K)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' : Fin N → S) :
    ∑ sHat' : Fin N → S, hetFTVACoupledStateStep P armType s a sHat aHat s' sHat' =
      ∏ i : Fin N, P (armType i) (s i) (a i) (s' i) := by
  simp_rw [hetFTVACoupledStateStep_apply, ← Fintype.prod_sum (fun i u ↦
    coupledArmStep (P (armType i)) (s i) (a i) (sHat i) (aHat i) (s' i) u)]
  exact Finset.prod_congr rfl fun i _ ↦ sum_virtual_coupledArmStep_eq (hP (armType i)) _ _ _ _ _

/-- Product virtual state distribution preservation after one coupled step of heterogeneous
`FTVA`. -/
theorem sum_hetProdStateDist_hetFTVACoupledStateStep_eq {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ}
    (hstat : ∀ k : Fin K, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (π k)) (ν k))
    (armType : Fin N → Fin K) (s : Fin N → S)
    (sel : (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) (sHat' : Fin N → S) :
    ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        hetProdStateDist ν armType sHat * hetVirtualActionDist π armType sHat aHat *
          ∑ s' : Fin N → S,
            hetFTVACoupledStateStep P armType s (sel sHat aHat) sHat aHat s' sHat' =
      hetProdStateDist ν armType sHat' := by
  simp_rw [sum_real_hetFTVACoupledStateStep_eq hP]
  have hinner (sHat : Fin N → S) : ∑ aHat : Fin N → Fin 2,
          hetProdStateDist ν armType sHat * hetVirtualActionDist π armType sHat aHat *
            (∏ i : Fin N, P (armType i) (sHat i) (aHat i) (sHat' i)) =
        ∏ i : Fin N, (ν (armType i) (sHat i) *
          mdpPolicyTransitionMatrix (P (armType i)) (π (armType i)) (sHat i) (sHat' i)) := by
    simp_rw [hetProdStateDist_apply, hetVirtualActionDist_apply, ← Finset.prod_mul_distrib,
      ← Fintype.prod_sum (fun i a ↦
        ν (armType i) (sHat i) * π (armType i) (sHat i) a * P (armType i) (sHat i) a (sHat' i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hinner, ← Fintype.prod_sum (fun i u ↦
    ν (armType i) u * mdpPolicyTransitionMatrix (P (armType i)) (π (armType i)) u (sHat' i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [Matrix.vecMul, dotProduct] using congrFun (hstat (armType i)) (sHat' i)

/-- Product virtual state-action distribution preservation after one coupled step of heterogeneous
`FTVA`. -/
theorem sum_hetProdStateActionDist_hetFTVACoupledStateStep_eq {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ}
    (hstat : ∀ k : Fin K, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (π k)) (ν k))
    (armType : Fin N → Fin K) (s : Fin N → S)
    (sel : (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) (sHat' : Fin N → S)
    (aHat' : Fin N → Fin 2) : (∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        hetProdStateActionDist ν π armType (sHat, aHat) * ∑ s' : Fin N → S,
            hetFTVACoupledStateStep P armType s (sel sHat aHat) sHat aHat s' sHat') *
      hetVirtualActionDist π armType sHat' aHat' =
      hetProdStateActionDist ν π armType (sHat', aHat') := by
  simp_rw [hetProdStateActionDist_eq_mul]
  rw [sum_hetProdStateDist_hetFTVACoupledStateStep_eq hP hstat armType s sel sHat']

/-- Marginalizing `hetFTVAJointMatrix` over the real next state `s'` yields the product of
single-arm policy transition probabilities. -/
theorem sum_real_hetFTVAJointMatrix_eq {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s sHat sHat' : Fin N → S) :
    ∑ s' : Fin N → S, hetFTVAJointMatrix P π armType sel (s, sHat) (s', sHat') = ∏ i : Fin N,
        mdpPolicyTransitionMatrix (P (armType i)) (π (armType i)) (sHat i) (sHat' i) := by
  simp_rw [hetFTVAJointMatrix_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_real_hetFTVACoupledStateStep_eq hP, hetVirtualActionDist_apply,
    ← Finset.prod_mul_distrib, ← Fintype.prod_sum (fun i a ↦
      π (armType i) (sHat i) a * P (armType i) (sHat i) a (sHat' i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mdpPolicyTransitionMatrix_apply]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- `hetFTVAJointMatrix P π armType sel` is row-stochastic whenever each `P k` is an MDP
transition kernel and each `π k` is a row-stochastic policy matrix. -/
theorem isStochasticMatrix_hetFTVAJointMatrix {N K : ℕ} {P : Fin K → S → Fin 2 → S → ℝ}
    (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    IsStochasticMatrix (hetFTVAJointMatrix P π armType sel) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun ssHat ssHat' ↦ ?_, fun ⟨s, sHat⟩ ↦ ?_⟩
  · rw [hetFTVAJointMatrix_apply]; refine Finset.sum_nonneg fun aHat _ ↦
      mul_nonneg ((isProbDist_hetVirtualActionDist hπ armType ssHat.2).nonneg aHat) ?_
    rw [hetFTVACoupledStateStep_apply]
    exact Finset.prod_nonneg fun i _ ↦ coupledArmStep_nonneg (hP (armType i)) _ _ _ _ _ _
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [sum_real_hetFTVAJointMatrix_eq hP, ← Fintype.prod_sum (fun i u ↦
      mdpPolicyTransitionMatrix (P (armType i)) (π (armType i)) (sHat i) u)]
    have hrow (i : Fin N) :
        ∑ u : S, mdpPolicyTransitionMatrix (P (armType i)) (π (armType i)) (sHat i) u = 1 :=
      (isStochasticMatrix_mdpPolicyTransitionMatrix (hP (armType i)) (hπ (armType i))).row_sum
        (sHat i)
    simp_rw [hrow, Finset.prod_const_one]
end HetCoupledStepMarginals

section HetFTVAStationaryDist
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Predicate characterizing a stationary joint state distribution `μ` of
`hetFTVAJointMatrix P π armType sel` whose virtual state marginal is
`hetProdStateDist ν armType`. -/
def IsHetFTVAStationaryDist {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (ν : Fin K → S → ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : Prop :=
  IsProbDist μ ∧ IsStationaryMeasure (hetFTVAJointMatrix P π armType sel) μ ∧
    ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = hetProdStateDist ν armType sHat
lemma isHetFTVAStationaryDist_def {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (ν : Fin K → S → ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : IsHetFTVAStationaryDist P π ν armType sel μ =
      (IsProbDist μ ∧ IsStationaryMeasure (hetFTVAJointMatrix P π armType sel) μ ∧
        ∀ sHat : Fin N → S,
          (∑ s : Fin N → S, μ (s, sHat)) = hetProdStateDist ν armType sHat) := rfl
@[simp, grind =] lemma isHetFTVAStationaryDist_iff {N K : ℕ} (P : Fin K → S → Fin 2 → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (ν : Fin K → S → ℝ) (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (μ : (Fin N → S) × (Fin N → S) → ℝ) : IsHetFTVAStationaryDist P π ν armType sel μ ↔
      IsProbDist μ ∧ IsStationaryMeasure (hetFTVAJointMatrix P π armType sel) μ ∧
        ∀ sHat : Fin N → S,
          (∑ s : Fin N → S, μ (s, sHat)) = hetProdStateDist ν armType sHat := Iff.rfl
lemma IsHetFTVAStationaryDist.isProbDist {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {ν : Fin K → S → ℝ} {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) : IsProbDist μ := hμ.1
lemma IsHetFTVAStationaryDist.isStationaryMeasure {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {ν : Fin K → S → ℝ} {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ} (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) :
    IsStationaryMeasure (hetFTVAJointMatrix P π armType sel) μ := hμ.2.1
lemma IsHetFTVAStationaryDist.sum_real_eq_hetProdStateDist {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} {π : Fin K → Matrix S (Fin 2) ℝ}
    {ν : Fin K → S → ℝ} {armType : Fin N → Fin K}
    {sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hμ : IsHetFTVAStationaryDist P π ν armType sel μ) (sHat : Fin N → S) :
    (∑ s : Fin N → S, μ (s, sHat)) = hetProdStateDist ν armType sHat := hμ.2.2 sHat

/-- One step of `hetFTVAJointMatrix` preserves the product virtual state marginal
`hetProdStateDist ν armType` whenever each `ν k` is stationary for
`mdpPolicyTransitionMatrix (P k) (π k)`. -/
theorem sum_real_vecMul_hetFTVAJointMatrix {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} {ν : Fin K → S → ℝ}
    (hstat : ∀ k : Fin K, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (π k)) (ν k))
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = hetProdStateDist ν armType sHat)
    (sHat' : Fin N → S) :
    (∑ s' : Fin N → S, (μ ᵥ* hetFTVAJointMatrix P π armType sel) (s', sHat')) =
      hetProdStateDist ν armType sHat' := by
  simp_rw [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
  have h1 (ssHat : (Fin N → S) × (Fin N → S)) :
      ∑ s' : Fin N → S, μ ssHat * hetFTVAJointMatrix P π armType sel ssHat (s', sHat') =
        μ ssHat * ∏ i : Fin N,
          mdpPolicyTransitionMatrix (P (armType i)) (π (armType i)) (ssHat.2 i) (sHat' i) := by
    rw [← Finset.mul_sum, sum_real_hetFTVAJointMatrix_eq hP π armType sel ssHat.1 ssHat.2 sHat']
  simp_rw [h1]; rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hvirt, hetProdStateDist_apply, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun i u ↦
      ν (armType i) u * mdpPolicyTransitionMatrix (P (armType i)) (π (armType i)) u (sHat' i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [Matrix.vecMul, dotProduct] using congrFun (hstat (armType i)) (sHat' i)

private lemma isProbDist_vecMul_of_isStochasticMatrix_het {Ω : Type*} [Fintype Ω]
    {Q : Matrix Ω Ω ℝ} (hQ : IsStochasticMatrix Q) {p : Ω → ℝ} (hp : IsProbDist p) :
    IsProbDist (p ᵥ* Q) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hQ.nonneg x y), ?_⟩
  simp_rw [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hQ.row_sum, mul_one, hp.sum_eq_one]

private lemma isProbDist_apply_le_one_het {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) (ω : Ω) : p ω ≤ 1 := by
  rw [← hp.sum_eq_one]; exact Finset.single_le_sum (fun x _ ↦ hp.nonneg x) (Finset.mem_univ ω)

/-- Unconditional existence of a stationary joint heterogeneous `FTVA` distribution with virtual
marginal `hetProdStateDist ν armType`. -/
theorem exists_isHetFTVAStationaryDist {N K : ℕ}
    {P : Fin K → S → Fin 2 → S → ℝ} (hP : ∀ k : Fin K, IsMDPTransitionKernel (P k))
    {π : Fin K → Matrix S (Fin 2) ℝ} (hπ : ∀ k : Fin K, IsStochasticMatrix (π k))
    {ν : Fin K → S → ℝ} (hν : ∀ k : Fin K, IsProbDist (ν k))
    (hstat : ∀ k : Fin K, IsStationaryMeasure (mdpPolicyTransitionMatrix (P k) (π k)) (ν k))
    (armType : Fin N → Fin K)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ∃ μ : (Fin N → S) × (Fin N → S) → ℝ, IsHetFTVAStationaryDist P π ν armType sel μ := by
  let Ω := (Fin N → S) × (Fin N → S)
  let Q : Matrix Ω Ω ℝ := hetFTVAJointMatrix P π armType sel
  have hQ : IsStochasticMatrix Q := isStochasticMatrix_hetFTVAJointMatrix hP hπ armType sel
  let μ₀ : Ω → ℝ := fun ssHat ↦
    hetProdStateDist ν armType ssHat.1 * hetProdStateDist ν armType ssHat.2
  have hprod : IsProbDist (hetProdStateDist ν armType) := isProbDist_hetProdStateDist hν armType
  have hμ₀_prob : IsProbDist μ₀ := by
    rw [isProbDist_iff]
    refine ⟨fun ssHat ↦ mul_nonneg (hprod.nonneg ssHat.1) (hprod.nonneg ssHat.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [μ₀, ← Finset.mul_sum, hprod.sum_eq_one, mul_one, hprod.sum_eq_one]
  have hμ₀_virt (sHat : Fin N → S) :
      (∑ s : Fin N → S, μ₀ (s, sHat)) = hetProdStateDist ν armType sHat := by
    simp_rw [μ₀, ← Finset.sum_mul, hprod.sum_eq_one, one_mul]
  have hiter (t : ℕ) : IsProbDist (μ₀ ᵥ* (Q ^ t)) ∧
      ∀ sHat : Fin N → S,
        (∑ s : Fin N → S, (μ₀ ᵥ* (Q ^ t)) (s, sHat)) = hetProdStateDist ν armType sHat := by
    induction t with
    | zero => simp only [pow_zero, Matrix.vecMul_one]; exact ⟨hμ₀_prob, hμ₀_virt⟩
    | succ t ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact ⟨isProbDist_vecMul_of_isStochasticMatrix_het hQ ih.1,
        sum_real_vecMul_hetFTVAJointMatrix hP hstat armType sel ih.2⟩
  let barμ : ℕ → Ω → ℝ := fun n ω ↦
    (1 / ((n : ℝ) + 1)) * ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ t)) ω
  have hbar_nn (n : ℕ) (ω : Ω) : 0 ≤ barμ n ω :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hiter t).1.nonneg ω)
  have hbar_le_one (n : ℕ) (ω : Ω) : barμ n ω ≤ 1 := by
    dsimp only [barμ]; rw [one_div_mul_eq_div]; refine (div_le_one (by positivity)).mpr ?_
    calc ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ t)) ω ≤ ∑ _t ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ isProbDist_apply_le_one_het (hiter t).1 ω
      _ = (n : ℝ) + 1 := by simp
  have hbar_sum (n : ℕ) : ∑ ω : Ω, barμ n ω = 1 := by
    dsimp only [barμ]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(hiter _).1.sum_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    exact one_div_mul_cancel (by positivity)
  have hbar_virt (n : ℕ) (sHat : Fin N → S) :
      (∑ s : Fin N → S, barμ n (s, sHat)) = hetProdStateDist ν armType sHat := by
    dsimp only [barμ]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(hiter _).2 sHat, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
  have hbar_step (n : ℕ) (ω : Ω) :
      (barμ n ᵥ* Q) ω - barμ n ω = (1 / ((n : ℝ) + 1)) * ((μ₀ ᵥ* (Q ^ (n + 1))) ω - μ₀ ω) := by
    have hvec : (barμ n ᵥ* Q) ω =
        (1 / ((n : ℝ) + 1)) * ∑ t ∈ Finset.range (n + 1), (μ₀ ᵥ* (Q ^ (t + 1))) ω := by
      rw [Matrix.vecMul, dotProduct]; dsimp only [barμ]
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
    rw [hvec]; dsimp only [barμ]; rw [← mul_sub]; congr 1
    have h1 := Finset.sum_range_succ (fun t ↦ (μ₀ ᵥ* (Q ^ t)) ω) (n + 1)
    have h2 := Finset.sum_range_succ' (fun t ↦ (μ₀ ᵥ* (Q ^ t)) ω) (n + 1)
    simp only [pow_zero, Matrix.vecMul_one] at h2; linarith
  let Kset : Set (Ω → ℝ) := Set.pi Set.univ fun _ : Ω ↦ Set.Icc (0 : ℝ) 1
  obtain ⟨μ, hμ_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact Kset).tendsto_subseq
      fun n ω _ ↦ ⟨hbar_nn n ω, hbar_le_one n ω⟩
  have hω_tendsto (ω : Ω) : Tendsto (fun k : ℕ ↦ barμ (φ k) ω) atTop (𝓝 (μ ω)) :=
    (tendsto_pi_nhds.mp hφ_tendsto) ω
  refine ⟨μ, isProbDist_iff.mpr ⟨fun ω ↦ (hμ_mem ω trivial).1, ?_⟩, ?_, fun sHat ↦ ?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun ω _ ↦ hω_tendsto ω)
      (tendsto_const_nhds.congr fun k ↦ (hbar_sum (φ k)).symm)
  · rw [isStationaryMeasure_iff]; ext ω
    have hQ_tendsto : Tendsto (fun k : ℕ ↦ (barμ (φ k) ᵥ* Q) ω - barμ (φ k) ω)
        atTop (𝓝 ((μ ᵥ* Q) ω - μ ω)) := (tendsto_finsetSum Finset.univ fun x _ ↦
        (hω_tendsto x).mul tendsto_const_nhds).sub (hω_tendsto ω)
    have hdiff_zero : Tendsto (fun k : ℕ ↦ (barμ (φ k) ᵥ* Q) ω - barμ (φ k) ω) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rw [hbar_step (φ k) ω, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((φ k : ℝ) + 1))]
      have hbd : |(μ₀ ᵥ* (Q ^ (φ k + 1))) ω - μ₀ ω| ≤ 1 := by
        rw [abs_sub_le_iff]; constructor <;> linarith [(hiter (φ k + 1)).1.nonneg ω,
          isProbDist_apply_le_one_het (hiter (φ k + 1)).1 ω, hμ₀_prob.nonneg ω,
          isProbDist_apply_le_one_het hμ₀_prob ω]
      simpa using mul_le_mul_of_nonneg_left hbd (by positivity)
    exact sub_eq_zero.mp (tendsto_nhds_unique hQ_tendsto hdiff_zero)
  · exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun s _ ↦ hω_tendsto (s, sHat))
      (tendsto_const_nhds.congr fun k ↦ (hbar_virt (φ k) sHat).symm)
end HetFTVAStationaryDist

section HetDisagreementRateBound
variable {S : Type*} [Fintype S]

/-- Long-run average disagreement rate $\mathbb{E}[d(\widehat{\mathbf{S}}(\infty))]$ under
heterogeneous policies `π` and stationary state marginals `ν`. -/
def hetAvgDisagreeRate {N K : ℕ} (ν : Fin K → S → ℝ) (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (B : ℕ) : ℝ :=
  ∑ sHat : Fin N → S, hetProdStateDist ν armType sHat * hetInstDisagreeRate π armType B sHat
lemma hetAvgDisagreeRate_def {N K : ℕ} (ν : Fin K → S → ℝ) (π : Fin K → Matrix S (Fin 2) ℝ)
    (armType : Fin N → Fin K) (B : ℕ) : hetAvgDisagreeRate ν π armType B = ∑ sHat : Fin N → S,
        hetProdStateDist ν armType sHat * hetInstDisagreeRate π armType B sHat := rfl

/-- `hetAvgDisagreeRate ν π armType B` is nonnegative whenever each `ν k` is a probability
distribution and each `π k` is row-stochastic. -/
theorem hetAvgDisagreeRate_nonneg {N K : ℕ} {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K) (B : ℕ) :
    0 ≤ hetAvgDisagreeRate ν π armType B := by
  rw [hetAvgDisagreeRate_def]; refine Finset.sum_nonneg fun sHat _ ↦
    mul_nonneg ((isProbDist_hetProdStateDist hν armType).nonneg sHat) ?_
  rw [hetInstDisagreeRate_apply]; exact Finset.sum_nonneg fun aHat _ ↦
    mul_nonneg ((isProbDist_hetVirtualActionDist hπ armType sHat).nonneg aHat) (abs_nonneg _)

/-- Representation of `hetAvgDisagreeRate` as an expectation of
$|\sum_{i=1}^N \widehat{A}_i - B|$ under `hetProdStateActionDist`. -/
theorem hetAvgDisagreeRate_eq_sum_hetProdStateActionDist {N K : ℕ} (ν : Fin K → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K) (B : ℕ) :
    hetAvgDisagreeRate ν π armType B = ∑ saHat : (Fin N → S) × (Fin N → Fin 2),
        hetProdStateActionDist ν π armType saHat *
          |∑ i : Fin N, ((saHat.2 i).val : ℝ) - (B : ℝ)| := by
  rw [hetAvgDisagreeRate_def, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  rw [hetInstDisagreeRate_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun aHat _ ↦ by rw [hetProdStateActionDist_eq_mul, mul_assoc]

private lemma sq_sum_mul_abs_le_sum_mul_sq_het {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1) (f : Ω → ℝ) :
    (∑ ω : Ω, p ω * |f ω|) ^ 2 ≤ ∑ ω : Ω, p ω * f ω ^ 2 := by
  have hrew : ∑ ω : Ω, p ω * |f ω| = ∑ ω : Ω, Real.sqrt (p ω) * (Real.sqrt (p ω) * |f ω|) :=
    Finset.sum_congr rfl fun ω _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hp_nn ω)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω : Ω ↦ Real.sqrt (p ω)) (fun ω : Ω ↦ Real.sqrt (p ω) * |f ω|)
  have h1 : ∑ ω : Ω, Real.sqrt (p ω) ^ 2 = 1 := by simp_rw [Real.sq_sqrt (hp_nn _), hp_sum]
  have h2 : ∑ ω : Ω, (Real.sqrt (p ω) * |f ω|) ^ 2 = ∑ ω : Ω, p ω * f ω ^ 2 :=
    Finset.sum_congr rfl fun ω _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn ω), sq_abs]
  rw [← hrew, h1, h2, one_mul] at hcs; exact hcs

private lemma single_arm_centered_first_moment_het {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) :
    ∑ s : S, ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - ∑ u : S, ν u * π u 1) = 0 := by
  set p := ∑ u : S, ν u * π u 1
  have hinner (s : S) :
      ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - p) = ν s * π s 1 - p * ν s := by
    rw [Fin.sum_univ_two]
    have hrow : π s 0 + π s 1 = 1 := by simpa only [Fin.sum_univ_two] using hπ.row_sum s
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    linear_combination -p * ν s * hrow
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, hν.sum_eq_one, mul_one, p, sub_self]

private lemma single_arm_centered_second_moment_het {ν : S → ℝ} (hν : IsProbDist ν)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) :
    ∑ s : S, ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - ∑ u : S, ν u * π u 1) ^ 2 =
      (∑ u : S, ν u * π u 1) * (1 - ∑ u : S, ν u * π u 1) := by
  set p := ∑ u : S, ν u * π u 1
  have hinner (s : S) : ∑ a : Fin 2, (ν s * π s a) * (((a.val : ℕ) : ℝ) - p) ^ 2 =
        (1 - 2 * p) * (ν s * π s 1) + p ^ 2 * ν s := by
    rw [Fin.sum_univ_two]
    have hrow : π s 0 + π s 1 = 1 := by simpa only [Fin.sum_univ_two] using hπ.row_sum s
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    linear_combination p ^ 2 * ν s * hrow
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, hν.sum_eq_one, mul_one, p]; ring

private lemma sum_prod_het_single_factor {N K : ℕ} (ν : Fin K → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K) (g : Fin N → S → Fin 2 → ℝ) :
    ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        (∏ m : Fin N, (ν (armType m) (sHat m) * π (armType m) (sHat m) (aHat m))) *
          (∏ m : Fin N, g m (sHat m) (aHat m)) =
      ∏ m : Fin N, ∑ s : S, ∑ a : Fin 2, (ν (armType m) s * π (armType m) s a) * g m s a := by
  simp_rw [← Finset.prod_mul_distrib]
  have h1 (sHat : Fin N → S) : ∑ aHat : Fin N → Fin 2, ∏ m : Fin N,
          (ν (armType m) (sHat m) * π (armType m) (sHat m) (aHat m) * g m (sHat m) (aHat m)) =
        ∏ m : Fin N, ∑ a : Fin 2,
          (ν (armType m) (sHat m) * π (armType m) (sHat m) a * g m (sHat m) a) :=
    (Fintype.prod_sum (fun m a ↦
      ν (armType m) (sHat m) * π (armType m) (sHat m) a * g m (sHat m) a)).symm
  simp_rw [h1]; exact (Fintype.prod_sum (fun m s ↦
    ∑ a : Fin 2, ν (armType m) s * π (armType m) s a * g m s a)).symm

private lemma het_pair_centered_action_expectation {N K : ℕ} {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K) (i j : Fin N) :
    ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
        (∏ m : Fin N, (ν (armType m) (sHat m) * π (armType m) (sHat m) (aHat m))) *
          ((((aHat i).val : ℝ) - ∑ s : S, ν (armType i) s * π (armType i) s 1) *
            (((aHat j).val : ℝ) - ∑ s : S, ν (armType j) s * π (armType j) s 1)) = if i = j then
        (∑ s : S, ν (armType i) s * π (armType i) s 1) *
          (1 - ∑ s : S, ν (armType i) s * π (armType i) s 1) else 0 := by
  let p : Fin N → ℝ := fun m ↦ ∑ s : S, ν (armType m) s * π (armType m) s 1
  let g : Fin N → S → Fin 2 → ℝ := fun m _ a ↦
    (if m = i then ((a.val : ℝ) - p i) else 1) * (if m = j then ((a.val : ℝ) - p j) else 1)
  have hprod_g (sHat : Fin N → S) (aHat : Fin N → Fin 2) : ∏ m : Fin N, g m (sHat m) (aHat m) =
        (((aHat i).val : ℝ) - p i) * (((aHat j).val : ℝ) - p j) := by
    dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hrew : ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
          (∏ m : Fin N, (ν (armType m) (sHat m) * π (armType m) (sHat m) (aHat m))) *
            ((((aHat i).val : ℝ) - p i) * (((aHat j).val : ℝ) - p j)) =
        ∏ m : Fin N, ∑ s : S, ∑ a : Fin 2, (ν (armType m) s * π (armType m) s a) * g m s a := by
    rw [← sum_prod_het_single_factor ν π armType g]; exact Finset.sum_congr rfl fun sHat _ ↦
      Finset.sum_congr rfl fun aHat _ ↦ by rw [hprod_g sHat aHat]
  change ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
      (∏ m : Fin N, (ν (armType m) (sHat m) * π (armType m) (sHat m) (aHat m))) *
        ((((aHat i).val : ℝ) - p i) * (((aHat j).val : ℝ) - p j)) =
    if i = j then p i * (1 - p i) else 0
  rw [hrew]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [Finset.prod_eq_single i]
    · simp only [g, ↓reduceIte, ← sq, p]
      exact single_arm_centered_second_moment_het (hν (armType i)) (hπ (armType i))
    · intro m _ hmi; simp only [g, hmi, ↓reduceIte, mul_one]
      simp_rw [← Finset.mul_sum, (hπ (armType m)).row_sum, mul_one, (hν (armType m)).sum_eq_one]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [g, ↓reduceIte, hij, mul_one, p]
    exact single_arm_centered_first_moment_het (hν (armType i)) (hπ (armType i))

/-- Heterogeneous Bernoulli variance bound: when
$\sum_{i=1}^N \sum_s \nu_{k(i)}(s) \bar{\pi}_{k(i)}(1 \mid s) = B$, the squared average
disagreement rate satisfies $\mathbb{E}[d(\widehat{\mathbf{S}}(\infty))]^2 \le
\sum_{i=1}^N p_i (1 - p_i)$. -/
theorem hetAvgDisagreeRate_sq_le_sum_var {N K B : ℕ} {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (hB : ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1 = (B : ℝ)) :
    hetAvgDisagreeRate ν π armType B ^ 2 ≤ ∑ i : Fin N,
        (∑ s : S, ν (armType i) s * π (armType i) s 1) *
          (1 - ∑ s : S, ν (armType i) s * π (armType i) s 1) := by
  have hprob : IsProbDist (hetProdStateActionDist ν π armType) :=
    isProbDist_hetProdStateActionDist hν hπ armType
  rw [hetAvgDisagreeRate_eq_sum_hetProdStateActionDist]
  refine (sq_sum_mul_abs_le_sum_mul_sq_het hprob.nonneg hprob.sum_eq_one _).trans_eq ?_
  let p : Fin N → ℝ := fun i ↦ ∑ s : S, ν (armType i) s * π (armType i) s 1
  have hdev (aHat : Fin N → Fin 2) :
      ∑ i : Fin N, ((aHat i).val : ℝ) - (B : ℝ) = ∑ i : Fin N, (((aHat i).val : ℝ) - p i) := by
    rw [Finset.sum_sub_distrib, ← hB]
  have hswap : ∑ saHat : (Fin N → S) × (Fin N → Fin 2), hetProdStateActionDist ν π armType saHat *
            (∑ i : Fin N, ((saHat.2 i).val : ℝ) - (B : ℝ)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ∑ sHat : Fin N → S, ∑ aHat : Fin N → Fin 2,
          (∏ m : Fin N, (ν (armType m) (sHat m) * π (armType m) (sHat m) (aHat m))) *
            ((((aHat i).val : ℝ) - p i) * (((aHat j).val : ℝ) - p j)) := by
    rw [Fintype.sum_prod_type]; simp_rw [hdev, sq, Finset.sum_mul, Finset.mul_sum]
    rw [(Finset.sum_congr rfl fun sHat _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      (Finset.sum_congr rfl fun sHat _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [p]; simp_rw [het_pair_centered_action_expectation hν hπ armType]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]

/-- Heterogeneous squared disagreement-rate bound:
$\mathbb{E}[d(\widehat{\mathbf{S}}(\infty))]^2 \le N / 4$. -/
theorem hetAvgDisagreeRate_sq_le {N K B : ℕ} {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (hB : ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1 = (B : ℝ)) :
    hetAvgDisagreeRate ν π armType B ^ 2 ≤ (N : ℝ) / 4 := by
  refine (hetAvgDisagreeRate_sq_le_sum_var hν hπ armType hB).trans ?_
  calc ∑ i : Fin N, (∑ s : S, ν (armType i) s * π (armType i) s 1) *
          (1 - ∑ s : S, ν (armType i) s * π (armType i) s 1) ≤ ∑ _i : Fin N, ((1 : ℝ) / 4) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set p := ∑ s : S, ν (armType i) s * π (armType i) s 1
        have : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg (p - 1 / 2)
        linarith
    _ = (N : ℝ) / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Heterogeneous average disagreement-rate bound:
$\mathbb{E}[d(\widehat{\mathbf{S}}(\infty))] \le \sqrt{N} / 2$. -/
theorem hetAvgDisagreeRate_le_half_sqrt {N K B : ℕ} {ν : Fin K → S → ℝ}
    (hν : ∀ k : Fin K, IsProbDist (ν k)) {π : Fin K → Matrix S (Fin 2) ℝ}
    (hπ : ∀ k : Fin K, IsStochasticMatrix (π k)) (armType : Fin N → Fin K)
    (hB : ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1 = (B : ℝ)) :
    hetAvgDisagreeRate ν π armType B ≤ Real.sqrt (N : ℝ) / 2 := by
  have hsq := hetAvgDisagreeRate_sq_le hν hπ armType hB
  have hsq_quarter : hetAvgDisagreeRate ν π armType B ^ 2 ≤ (Real.sqrt (N : ℝ) / 2) ^ 2 := by
    calc hetAvgDisagreeRate ν π armType B ^ 2 ≤ (N : ℝ) / 4 := hsq
      _ = (Real.sqrt (N : ℝ) / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  exact (abs_le_of_sq_le_sq' hsq_quarter (by positivity)).2

/-- Bridge from the type-weighted budget equality
$\sum_{k \in [K]} \beta_k \sum_s \nu_k(s) \bar{\pi}_k(1 \mid s) = \alpha$ and $B = \alpha N$
to the arm-summed budget equality
$\sum_{i=1}^N \sum_s \nu_{k(i)}(s) \bar{\pi}_{k(i)}(1 \mid s) = B$. -/
theorem sum_arm_active_eq_budget_of_sum_typeFraction {N K B : ℕ} (ν : Fin K → S → ℝ)
    (π : Fin K → Matrix S (Fin 2) ℝ) (armType : Fin N → Fin K) {α : ℝ}
    (hα : ∑ k : Fin K, typeFraction armType k * ∑ s : S, ν k s * π k s 1 = α)
    (hB : (B : ℝ) = α * (N : ℝ)) :
    ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1 = (B : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hB]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h1 := one_div_mul_sum_armType_eq armType (fun k ↦ ∑ s : S, ν k s * π k s 1)
    rw [hα] at h1
    calc ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1 = (N : ℝ) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ν (armType i) s * π (armType i) s 1) := by
          rw [← mul_assoc, mul_one_div_cancel hN_ne, one_mul]
      _ = (B : ℝ) := by rw [h1]; linarith [hB]
end HetDisagreementRateBound

end Papers.arxiv_2306_00196
