module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v2),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07224.ESGSKKT

/-!
# Early-Stopping Grid-Search (ESGS) Algorithm, Complexity, and Partial Sorting

Early-stopping grid-search algorithm (`esgsProj`), trajectory invariants, $O(n)$ step count,
necessary and sufficient KKT conditions, partial-sorting optimality certificates, and zero-budget
threshold lower bounds from Section 3.2 of Jake Roth and Ying Cui, *On $O(n)$ Algorithms for
Projection onto the Top-$k$-sum Constraint* (`arXiv:2310.07224v2`):

1. **Algorithm 3 (ESGS), invariants, early stop, late start, and $O(n)$ termination**:
   `esgsTrajectory`, `esgsLoop`, `esgsSteps`, `esgsProj`, trajectory preservation of KKT 1, 3, 4,
   repaired early-stop uniqueness with a `Fin 4` counterexample, late-start bounds, exact step count
   `(k - 1 - breakK0) + (breakK1 - k) ≤ n - 1`, `esgsProj = projTopKSumBall`, and KKT necessity and
   sufficiency (`eq_projTopKSumBall_iff_kkt`).
2. **Partial sorting and zero-budget threshold lower bounds**: recovery from a partially sorted
   permutation, partial-sorting KKT certificate, exact `breakK0 / k` and `(1 - k)` lower bounds for
   `kthSortedVal (projTopKSumBall 0 x₀)`, sharp `max` bounds with `(sortedVec x₀)_{n - 1}` when
   `breakK1 < n` (plus a `Fin 3` counterexample at `breakK1 = n`), prefix-sum analysis forcing
   `k < p` when `0 < topKSum k x₀` and `∑_{i < p} (sortedVec x₀)_i ≤ 0` (with a `Fin 3`
   counterexample to the unguarded `p / (p - k)` ratio), and the repaired `p / (p - k)` bound under
   `breakK0 ≤ p < k`.

## Main declarations

- `esgsTrajectory`, `esgsLoop`, `esgsSteps`, `esgsProj`, `esgsTrajectory_satisfies_kkt134`,
  `esgsEarlyStop_not_kkt3_of_lt`, `exists_esgsTrajectory_kkt2_and_lt_kkt2`,
  `esgsLoop_eq_breakPair`, `esgsSteps_eq`, `esgsLateStart_bounds`, `esgsProj_eq_projTopKSumBall`,
  `eq_projTopKSumBall_iff_kkt`.
- `partialSort_projTopKSumBall_recovery`, `partialSort_esgsCandidate_eq_projTopKSumBall`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_neg_breakK0_div`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_max_sortedProj`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_max_of_breakK1_lt`,
  `exists_zero_budget_last_gt_kthSortedVal_projTopKSumBall_fin3`,
  `lt_of_zero_lt_topKSum_of_prefix_nonpos`,
  `exists_zero_budget_prefix_nonpos_ratio_counterexample_fin3`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_of_breakK0_le`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v2`):
- Section 3.2.2–3.2.3:
  `esgsTrajectory`, `esgsLoop`, `esgsSteps`, `esgsProj`, `esgsTrajectory_satisfies_kkt134`,
  `esgsEarlyStop_not_kkt3_of_lt`, `exists_esgsTrajectory_kkt2_and_lt_kkt2`,
  `esgsLoop_eq_breakPair`, `esgsSteps_eq`, `esgsLateStart_bounds`, `esgsProj_eq_projTopKSumBall`,
  `eq_projTopKSumBall_iff_kkt`.
- Section 3.2.4, partial sorting (`\label{prop:partialsort}`, lines 1668–1692):
  `partialSort_projTopKSumBall_recovery`, `partialSort_esgsCandidate_eq_projTopKSumBall`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_neg_breakK0_div`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_max_sortedProj`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_max_of_breakK1_lt`,
  `exists_zero_budget_last_gt_kthSortedVal_projTopKSumBall_fin3`,
  `lt_of_zero_lt_topKSum_of_prefix_nonpos`,
  `exists_zero_budget_prefix_nonpos_ratio_counterexample_fin3`,
  `zero_budget_kthSortedVal_projTopKSumBall_ge_of_breakK0_le`.

## Formalization Notes

- Early-stop wording in Section 3.2.3 (`topksum.tex`, Lemma 5, lines
  1252–1264): asserts that if KKT 2 holds at `(k₀, k₁)` on the trajectory, no `k₀' < k₀` satisfies
  KKT 2; its proof shows at most one `k₀'` satisfies KKT 2 and KKT 3 jointly
  (`esgsEarlyStop_not_kkt3_of_lt`), whereas `k₀' < k₀` satisfies KKT 2 and fails KKT 3
  (`exists_esgsTrajectory_kkt2_and_lt_kkt2`).
- Zero-budget partial-sorting bounds in Section 3.2.4 (`topksum.tex`, lines 1690–1691):
  1. Line 1690 writes $\bar{x}_{\bar{k}_1} \ge \max\{(1 - k)(\vec{x}^0_1 - \vec{x}^0_k),
     \vec{x}^0_n\}$. While $\bar{x}_{\bar{k}_1} \ge \vec{x}^0_n$ holds whenever
     $\bar{k}_1 < n$ (`zero_budget_kthSortedVal_projTopKSumBall_ge_max_of_breakK1_lt`) and
     $\bar{x}_{\bar{k}_1} \ge \bar{x}_n$ holds unconditionally
     (`zero_budget_kthSortedVal_projTopKSumBall_ge_max_sortedProj`), at $\bar{k}_1 = n$ the tail
     block $\gamma$ is empty and $\bar{x}_{\bar{k}_1}$ can lie strictly below $\vec{x}^0_n$
     (`exists_zero_budget_last_gt_kthSortedVal_projTopKSumBall_fin3`).
  2. Line 1691 states that if $\sum_{i=1}^p \vec{x}^0_i \le 0$ for some $p > 0$, then $k_0 < p$
     and $\bar{x}_{\bar{k}_1} \ge \max\{\frac{p}{p - k}(\vec{x}^0_1 - \vec{x}^0_k),
     \vec{x}^0_n\}$. For infeasible $T_{(k)}(x^0) > 0$, nonincreasingness and
     $\sum_{i=1}^p \vec{x}^0_i \le 0$ force $k < p$ (`lt_of_zero_lt_topKSum_of_prefix_nonpos`),
     making $p / (p - k) > 0$ so the ratio bound fails even when $\bar{k}_1 < n$
     (`exists_zero_budget_prefix_nonpos_ratio_counterexample_fin3`); conversely, for any valid upper
     bound $\bar{k}_0 \le p < k$, both $\frac{p}{p - k}(\vec{x}^0_1 - \vec{x}^0_k) \le
     -\frac{p}{k}(\vec{x}^0_1 - \vec{x}^0_k) \le \bar{x}_{\bar{k}_1}$ hold
     (`zero_budget_kthSortedVal_projTopKSumBall_ge_of_breakK0_le`).
-/

public section

namespace Papers.arxiv_2310_07224

open Finset

/-! ### 1. Early-stopping grid-search algorithm, invariants, complexity, and KKT necessity -/

section ESGSAlgorithm
variable {n : ℕ}
/-- Classical decidability of `esgsKKT2` for step branching in `esgsTrajectory`. -/
noncomputable instance instDecidableEsgsKKT2 (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) (hk₀n : k₀ ≤ n) :
    Decidable (esgsKKT2 r x₀ k k₀ k₁ hk₀n) :=
  decidable_of_iff (if h : 1 ≤ k₀ then
      esgsTheta r x₀ k k₀ k₁ + esgsLambda r x₀ k k₀ k₁ < x₀.ofLp ⟨k₀ - 1, by omega⟩
    else True) (by split_ifs with h <;> simp [esgsKKT2_iff, h])
/-- Classical decidability of `esgsKKT5` for step branching in `esgsTrajectory`. -/
noncomputable instance instDecidableEsgsKKT5 (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k k₀ k₁ : ℕ) :
    Decidable (esgsKKT5 r x₀ k k₀ k₁) :=
  decidable_of_iff
    (if h : k₁ < n then x₀.ofLp ⟨k₁, h⟩ < esgsTheta r x₀ k k₀ k₁ else True)
    (by split_ifs with h <;> simp [esgsKKT5_iff, h])

private lemma lt_of_not_esgsKKT5 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {k k₀ k₁ : ℕ}
    (h5 : ¬ esgsKKT5 r x₀ k k₀ k₁) : k₁ < n := by
  by_contra h; exact h5 ((esgsKKT5_iff _ _ _ _ _).mpr fun h' ↦ absurd h' h)

private lemma one_le_of_not_esgsKKT2 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {k k₀ k₁ : ℕ}
    {hk₀n : k₀ ≤ n} (h2 : ¬ esgsKKT2 r x₀ k k₀ k₁ hk₀n) : 1 ≤ k₀ := by
  by_contra h; exact h2 ((esgsKKT2_iff _ _ _ _ _ _).mpr fun h' ↦ absurd h' h)

private noncomputable def esgsTraceAux (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ℕ → ∀ (k₀ k₁ : ℕ), k₀ < k → k ≤ k₁ → k₁ ≤ n → List (ℕ × ℕ)
  | 0, k₀, k₁, _, _, _ => [(k₀, k₁)]
  | fuel + 1, k₀, k₁, hk₀, hk₁, hk₁n =>
      if h2 : esgsKKT2 r x₀ k k₀ k₁ (by omega) then
        if h5 : esgsKKT5 r x₀ k k₀ k₁ then [(k₀, k₁)]
        else
          (k₀, k₁) :: esgsTraceAux r x₀ k fuel k₀ (k₁ + 1) hk₀ (by omega)
            (Nat.succ_le_of_lt (lt_of_not_esgsKKT5 h5))
      else
        (k₀, k₁) :: esgsTraceAux r x₀ k fuel (k₀ - 1) k₁ (by omega) hk₁ hk₁n

private lemma esgsTraceAux_ne_nil (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k fuel k₀ k₁ : ℕ)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsTraceAux r x₀ k fuel k₀ k₁ hk₀ hk₁ hk₁n ≠ [] := by
  cases fuel with
  | zero => simp [esgsTraceAux]
  | succ fuel => dsimp [esgsTraceAux]; split_ifs <;> simp

/-- Sequence of candidate index pairs `(k₀, k₁)` visited by the ESGS search starting at `(k₀, k₁)`.
-/
noncomputable def esgsTrajectory (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (k₀ k₁ : ℕ)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) : List (ℕ × ℕ) :=
  esgsTraceAux r x₀ k (k₀ + (n - k₁)) k₀ k₁ hk₀ hk₁ hk₁n

theorem esgsTrajectory_ne_nil (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (k₀ k₁ : ℕ)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsTrajectory r x₀ k₀ k₁ hk₀ hk₁ hk₁n ≠ [] :=
  esgsTraceAux_ne_nil r x₀ k _ k₀ k₁ hk₀ hk₁ hk₁n

/-- Terminal index pair `(k̄₀, k̄₁)` produced by the ESGS search loop starting from `(k₀, k₁)`. -/
noncomputable def esgsLoop (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (k₀ k₁ : ℕ)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) : ℕ × ℕ :=
  (esgsTrajectory r x₀ k₀ k₁ hk₀ hk₁ hk₁n).getLast (esgsTrajectory_ne_nil r x₀ k₀ k₁ hk₀ hk₁ hk₁n)

/-- Number of index-pair transitions performed by `esgsLoop` starting from `(k₀, k₁)`. -/
noncomputable def esgsSteps (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (k₀ k₁ : ℕ)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) : ℕ :=
  (esgsTrajectory r x₀ k₀ k₁ hk₀ hk₁ hk₁n).length - 1

/-- Unfolding equation for `esgsTrajectory` matching the ESGS pivot rules. -/
theorem esgsTrajectory_eq (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (k₀ k₁ : ℕ)
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) :
    esgsTrajectory r x₀ k₀ k₁ hk₀ hk₁ hk₁n =
      if h2 : esgsKKT2 r x₀ k k₀ k₁ (by omega) then
        if h5 : esgsKKT5 r x₀ k k₀ k₁ then [(k₀, k₁)]
        else
          (k₀, k₁) :: esgsTrajectory r x₀ k₀ (k₁ + 1) hk₀ (by omega)
            (by
              by_contra h
              exact h5 ((esgsKKT5_iff _ _ _ _ _).mpr fun h' ↦ absurd h' (by omega)))
      else
        (k₀, k₁) :: esgsTrajectory r x₀ (k₀ - 1) k₁ (by omega) hk₁ hk₁n := by
  rw [esgsTrajectory]
  rcases hmeas : k₀ + (n - k₁) with _ | fuel
  · rcases (by omega : k₀ = 0) with rfl; rcases (by omega : n = k₁) with rfl
    rw [dite_eq_left_of_eq_true (eq_true (esgsKKT2_zero r x₀ k n)),
      dite_eq_left_of_eq_true (eq_true (esgsKKT5_full r x₀ k 0))]; rfl
  · dsimp only [esgsTraceAux]; split_ifs with h2 h5
    · rfl
    · have hk₁_lt : k₁ < n := lt_of_not_esgsKKT5 h5
      rcases (by omega : fuel = k₀ + (n - (k₁ + 1))) with rfl; rfl
    · have hk₀_pos : 1 ≤ k₀ := one_le_of_not_esgsKKT2 h2
      rcases (by omega : fuel = k₀ - 1 + (n - k₁)) with rfl; rfl

/-- Full ESGS projection procedure on sorted inputs: handles feasibility (`topKSum k x₀ ≤ r`),
closed-form edge cases `k = 1` and `k = n`, and the ESGS pivot search from `(k - 1, k)`. -/
noncomputable def esgsProj {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if topKSum k x₀ ≤ r then x₀
  else if k = 1 then WithLp.toLp 2 (fun i ↦ min (x₀.ofLp i) r)
  else if k = n then x₀ - (((∑ i : Fin n, x₀.ofLp i) - r) / (n : ℝ)) • onesVec n
  else let p := esgsLoop r x₀ (k - 1) k (by omega) le_rfl hkn; esgsCandidate r x₀ k p.1 p.2
theorem esgsProj_def {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    esgsProj hk hkn r x₀ =
      if topKSum k x₀ ≤ r then x₀
      else if k = 1 then WithLp.toLp 2 (fun i ↦ min (x₀.ofLp i) r)
      else if k = n then x₀ - (((∑ i : Fin n, x₀.ofLp i) - r) / (n : ℝ)) • onesVec n
      else let p := esgsLoop r x₀ (k - 1) k (by omega) le_rfl hkn
        esgsCandidate r x₀ k p.1 p.2 := by rfl

private lemma esgsRightStep_kkt134 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k k₀ k₁ : ℕ}
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ < n)
    (hk1 : esgsKKT1 r x₀ k k₀ k₁) (hk3 : esgsKKT3 r x₀ k k₀ k₁ (by omega))
    (hnot5 : ¬ esgsKKT5 r x₀ k k₀ k₁) :
    esgsKKT1 r x₀ k k₀ (k₁ + 1) ∧ esgsKKT3 r x₀ k k₀ (k₁ + 1) (by omega) ∧
      esgsKKT4 r x₀ k k₀ (k₁ + 1) (by omega) (by omega) := by
  have hdlam := (esgsDelta_k1_lambda_nonneg_iff_not_kkt5 r x₀ hk₀ hk₁ hk₁n).mpr hnot5
  have hdtl := (esgsDelta_k1_thetaAddLambda_nonneg_iff_not_kkt5 r x₀ hk₀ hk₁ hk₁n).mpr hnot5
  rw [esgsThetaAddLambda_eq_add, esgsThetaAddLambda_eq_add] at hdtl
  exact ⟨esgsKKT1_iff _ _ _ _ _ |>.mpr (by rw [esgsKKT1_iff] at hk1; linarith),
    esgsKKT3_iff _ _ _ _ _ _ |>.mpr (by rw [esgsKKT3_iff] at hk3; linarith),
    (esgsLinking_not_kkt5_iff_kkt4_succ r x₀ hk₀ hk₁ hk₁n).mp hnot5⟩

private lemma esgsUpStep_kkt134 {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {k k₀ k₁ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n)
    (hk1 : esgsKKT1 r x₀ k k₀ k₁) (hk4 : esgsKKT4 r x₀ k k₀ k₁ (by omega) hk₁n)
    (hnot2 : ¬ esgsKKT2 r x₀ k k₀ k₁ (by omega)) :
    esgsKKT1 r x₀ k (k₀ - 1) k₁ ∧ esgsKKT3 r x₀ k (k₀ - 1) k₁ (by omega) ∧
      esgsKKT4 r x₀ k (k₀ - 1) k₁ (by omega) hk₁n := by
  have hdlam := esgsDelta_k0_lambda_nonpos_of_not_kkt2 r x₀ hk₀1 hk₀ hk₁ hk₁n hnot2
  have hdθ := (esgsDelta_k0_theta_nonneg_iff_not_kkt2 r x₀ hk₀1 hk₀ hk₁ hk₁n).mpr hnot2
  have hk3' : esgsKKT3 r x₀ k (k₀ - 1) k₁ (by omega) := by
    by_contra h3; exact hnot2 ((esgsLinking_kkt2_iff_not_kkt3_pred r x₀ hk₀1 hk₀ hk₁ hk₁n).mpr h3)
  exact ⟨esgsKKT1_iff _ _ _ _ _ |>.mpr (by rw [esgsKKT1_iff] at hk1; linarith),
    hk3', esgsKKT4_iff _ _ _ _ _ _ _ |>.mpr (by rw [esgsKKT4_iff] at hk4; linarith)⟩

/-- An ESGS decrement step from a state satisfying `¬ esgsKKT2 ∧ ¬ esgsKKT5` preserves
`¬ esgsKKT5` at `(k₀ - 1, k₁)` (so case `(iii)` never transitions directly into case `(iv)`). -/
theorem esgsUpStep_not_kkt5_of_not_kkt2_not_kkt5 (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k k₀ k₁ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n)
    (hnot2 : ¬ esgsKKT2 r x₀ k k₀ k₁ (by omega)) (hnot5 : ¬ esgsKKT5 r x₀ k k₀ k₁) :
    ¬ esgsKKT5 r x₀ k (k₀ - 1) k₁ := by
  have hdθ := (esgsDelta_k0_theta_nonneg_iff_not_kkt2 r x₀ hk₀1 hk₀ hk₁ hk₁n).mpr hnot2
  rw [esgsKKT5_iff] at hnot5 ⊢; push Not at hnot5 ⊢; rcases hnot5 with ⟨hlt, hle⟩
  exact ⟨hlt, by linarith⟩

private lemma esgsTraceAux_master {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (fuel k₀ k₁ : ℕ) (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n) (hfuel : k₀ + (n - k₁) = fuel)
    (hk1 : esgsKKT1 r x₀ k k₀ k₁) (hk3 : esgsKKT3 r x₀ k k₀ k₁ (by omega))
    (hk4 : esgsKKT4 r x₀ k k₀ k₁ (by omega) hk₁n) :
    let tr := esgsTraceAux r x₀ k fuel k₀ k₁ hk₀ hk₁ hk₁n
    let out := tr.getLast (esgsTraceAux_ne_nil r x₀ k fuel k₀ k₁ hk₀ hk₁ hk₁n)
    (∃ (ho₀ : out.1 < k) (ho₁ : k ≤ out.2) (ho₁n : out.2 ≤ n),
      esgsKKTAll r x₀ ho₀ ho₁ ho₁n ∧ out.1 ≤ k₀ ∧ k₁ ≤ out.2 ∧
        tr.length - 1 = (k₀ - out.1) + (out.2 - k₁)) ∧
    (∀ p ∈ tr, ∃ (hp₀ : p.1 < k) (hp₁ : k ≤ p.2) (hp₁n : p.2 ≤ n),
      esgsKKT1 r x₀ k p.1 p.2 ∧ esgsKKT3 r x₀ k p.1 p.2 (by omega) ∧
        esgsKKT4 r x₀ k p.1 p.2 (by omega) hp₁n ∧
        out.1 ≤ p.1 ∧ p.1 ≤ k₀ ∧ k₁ ≤ p.2 ∧ p.2 ≤ out.2) := by
  induction fuel generalizing k₀ k₁ with
  | zero =>
    rcases (by omega : k₀ = 0) with rfl; rcases (by omega : n = k₁) with rfl
    dsimp only [esgsTraceAux, List.getLast_singleton, List.length_singleton]
    refine ⟨⟨hk₀, hk₁, hk₁n, (esgsKKTAll_iff _ _ _ _ _).mpr
        ⟨hk1, esgsKKT2_zero r x₀ k n, hk3, hk4, esgsKKT5_full r x₀ k 0⟩,
      le_rfl, le_rfl, by simp⟩, fun p hp ↦ ?_⟩
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨hk₀, hk₁, hk₁n, hk1, hk3, hk4, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ fuel ih =>
    dsimp only [esgsTraceAux]; split_ifs with h2 h5
    · dsimp only [List.getLast_singleton, List.length_singleton]
      refine ⟨⟨hk₀, hk₁, hk₁n, (esgsKKTAll_iff _ _ _ _ _).mpr ⟨hk1, h2, hk3, hk4, h5⟩,
        le_rfl, le_rfl, by simp⟩, fun p hp ↦ ?_⟩
      rw [List.mem_singleton] at hp; subst hp
      exact ⟨hk₀, hk₁, hk₁n, hk1, hk3, hk4, le_rfl, le_rfl, le_rfl, le_rfl⟩
    · have hk₁_lt : k₁ < n := lt_of_not_esgsKKT5 h5
      obtain ⟨hk1', hk3', hk4'⟩ := esgsRightStep_kkt134 r x₀ hk₀ hk₁ hk₁_lt hk1 hk3 h5
      have hne := esgsTraceAux_ne_nil r x₀ k fuel k₀ (k₁ + 1) hk₀ (by omega) (by omega)
      obtain ⟨⟨ho₀, ho₁, ho₁n, hall, hle0, hle1, hlen⟩, htraj⟩ :=
        ih k₀ (k₁ + 1) hk₀ (by omega) (by omega) (by omega) hk1' hk3' hk4'
      have hpos_len := List.length_pos_of_ne_nil hne
      simp only [List.getLast_cons hne, List.length_cons]
      refine ⟨⟨ho₀, ho₁, ho₁n, hall, hle0, by omega, by omega⟩, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hk₀, hk₁, hk₁n, hk1, hk3, hk4, hle0, le_rfl, le_rfl, by omega⟩
      · obtain ⟨hp₀, hp₁, hp₁n, hp1, hp3, hp4, b1, b2, b3, b4⟩ := htraj p hp'
        exact ⟨hp₀, hp₁, hp₁n, hp1, hp3, hp4, b1, b2, by omega, b4⟩
    · have hk₀_pos : 1 ≤ k₀ := one_le_of_not_esgsKKT2 h2
      obtain ⟨hk1', hk3', hk4'⟩ := esgsUpStep_kkt134 hk₀_pos hk₀ hk₁ hk₁n hk1 hk4 h2
      have hne := esgsTraceAux_ne_nil r x₀ k fuel (k₀ - 1) k₁ (by omega) hk₁ hk₁n
      obtain ⟨⟨ho₀, ho₁, ho₁n, hall, hle0, hle1, hlen⟩, htraj⟩ :=
        ih (k₀ - 1) k₁ (by omega) hk₁ hk₁n (by omega) hk1' hk3' hk4'
      have hpos_len := List.length_pos_of_ne_nil hne
      simp only [List.getLast_cons hne, List.length_cons]
      refine ⟨⟨ho₀, ho₁, ho₁n, hall, by omega, hle1, by omega⟩, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hk₀, hk₁, hk₁n, hk1, hk3, hk4, by omega, le_rfl, le_rfl, hle1⟩
      · obtain ⟨hp₀, hp₁, hp₁n, hp1, hp3, hp4, b1, b2, b3, b4⟩ := htraj p hp'
        exact ⟨hp₀, hp₁, hp₁n, hp1, hp3, hp4, b1, by omega, b3, b4⟩

/-- Trajectory invariant for ESGS: starting from `(k - 1, k)` under `1 ≤ k`, `k ≤ n`,
`Antitone x₀.ofLp`, and `r < topKSum k x₀`, every iterate along `esgsTrajectory` lies in
`{0, ..., k - 1} × {k, ..., n}` and satisfies KKT conditions 1, 3, and 4. -/
theorem esgsTrajectory_satisfies_kkt134 {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) (hr : r < topKSum k x₀)
    {p : ℕ × ℕ} (hp : p ∈ esgsTrajectory r x₀ (k - 1) k (by omega) le_rfl hkn) :
    ∃ (hp₀ : p.1 < k) (hp₁ : k ≤ p.2) (hp₁n : p.2 ≤ n),
      esgsKKT1 r x₀ k p.1 p.2 ∧ esgsKKT3 r x₀ k p.1 p.2 (by omega) ∧
        esgsKKT4 r x₀ k p.1 p.2 (by omega) hp₁n := by
  obtain ⟨hk1, hk3, hk4⟩ := esgsInitial_kkt134 hk hkn hx₀ hr
  obtain ⟨_, htraj⟩ := esgsTraceAux_master _ (k - 1) k (by omega) le_rfl hkn rfl hk1 hk3 hk4
  obtain ⟨hp₀, hp₁, hp₁n, hp1, hp3, hp4, _⟩ := htraj p hp; exact ⟨hp₀, hp₁, hp₁n, hp1, hp3, hp4⟩

/-- Repaired early-stop uniqueness: if `esgsKKT2` holds at `(k₀, k₁)` (`k₀ < k ≤ k₁ ≤ n`) for a
nonincreasing `x₀`, then every strictly smaller index `k₀' < k₀` violates `esgsKKT3` at
`(k₀', k₁)`, and therefore cannot satisfy `esgsKKT2 ∧ esgsKKT3` or `esgsKKTAll`. -/
theorem esgsEarlyStop_not_kkt3_of_lt {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {k k₀ k₀' k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n)
    (hk2 : esgsKKT2 r x₀ k k₀ k₁ (by omega)) (hlt : k₀' < k₀) :
    ¬ esgsKKT3 r x₀ k k₀' k₁ (by omega) ∧ ¬ esgsKKTAll r x₀ (by omega : k₀' < k) hk₁ hk₁n := by
  have hnot3 := esgsContiguous_not_kkt3 (k₀ := k₀ - 1) hx₀ (by omega : k₀ - 1 < k) hk₁ hk₁n
    (by omega : k₀' ≤ k₀ - 1)
    ((esgsLinking_kkt2_iff_not_kkt3_pred r x₀ (by omega) hk₀ hk₁ hk₁n).mp hk2)
  exact ⟨hnot3, fun hall ↦ hnot3 ((esgsKKTAll_iff _ _ _ _ _).mp hall).2.2.1⟩

/-- Concrete `Fin 4` witness (`k = 3, r = 0, x₀ = (10, 9, 4, 4)`) showing that at the ESGS
trajectory point `(k₀, k₁) = (2, 3)` where `esgsKKT2` and `¬ esgsKKT5` hold, the smaller row
`k₀' = 1 < 2` still satisfies `esgsKKT2` while violating `esgsKKT3`. -/
theorem exists_esgsTrajectory_kkt2_and_lt_kkt2 :
    ∃ x₀ : EuclideanSpace ℝ (Fin 4), Antitone x₀.ofLp ∧ 0 < topKSum 3 x₀ ∧
      (2, 3) ∈ esgsTrajectory 0 x₀ 2 3 (by omega) le_rfl (by omega) ∧
      esgsKKT2 0 x₀ 3 2 3 (by omega) ∧ ¬ esgsKKT5 0 x₀ 3 2 3 ∧
      esgsKKT2 0 x₀ 3 1 3 (by omega) ∧ ¬ esgsKKT3 0 x₀ 3 1 3 (by omega) := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![10, 9, 4, 4]
  have hx₀ : Antitone x₀.ofLp := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x₀] at hij ⊢ <;> norm_num
  have hβ : ∑ i ∈ betaIdx 4 2 3, x₀.ofLp i = 4 := by
    rw [sum_betaIdx_pred_left (k₀ := 3) (k₁ := 3) (by omega) le_rfl (by omega), betaIdx_self,
      sum_empty, zero_add]; simp [x₀]
  have hk2_23 : esgsKKT2 0 x₀ 3 2 3 (by omega) := by
    rw [esgsKKT2_iff]; intro _
    rw [← esgsThetaAddLambda_eq_add, esgsThetaAddLambda_def, esgsRho_init (by omega : 1 ≤ 3), hβ]
    norm_num [x₀]
  have hnot5_23 : ¬ esgsKKT5 0 x₀ 3 2 3 := by
    rw [esgsKKT5_iff]; push Not; refine ⟨by omega, ?_⟩
    have hα : ∑ i ∈ alphaIdx 4 2, x₀.ofLp i = 19 := by
      rw [sum_alphaIdx_pred (k₀ := 2) (by omega) (by omega),
        sum_alphaIdx_pred (k₀ := 1) (by omega) (by omega), alphaIdx_zero, sum_empty]; norm_num [x₀]
    rw [esgsTheta_def, esgsRho_init (by omega : 1 ≤ 3), hβ, hα]; norm_num [x₀]
  have hmem : (2, 3) ∈ esgsTrajectory 0 x₀ 2 3 (by omega) le_rfl (by omega) := by
    rw [esgsTrajectory_eq, dite_eq_left_of_eq_true (eq_true hk2_23),
      dite_eq_right_of_eq_false (eq_false hnot5_23)]; simp
  exact ⟨x₀, hx₀, by rw [topKSum_of_antitone hx₀ 3]; norm_num [Fin.sum_univ_four, x₀],
    hmem, hk2_23, hnot5_23, esgsContiguous_kkt2 hx₀ (by omega) le_rfl (by omega) (by omega) hk2_23,
    (esgsEarlyStop_not_kkt3_of_lt hx₀ (by omega) le_rfl (by omega) hk2_23 (by omega)).1⟩

/-- Exact termination and optimal breakpoint recovery of `esgsLoop`: for `1 ≤ k`, `k ≤ n`,
`Antitone x₀.ofLp`, and `r < topKSum k x₀`, `esgsLoop` starting at `(k - 1, k)` terminates at the
unique optimal pair `(breakK0, breakK1)` satisfying `esgsKKTAll`, and `esgsCandidate` at that pair
is `projTopKSumBall hk hkn r x₀`. -/
theorem esgsLoop_eq_breakPair {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) (hr : r < topKSum k x₀) :
    let p := esgsLoop r x₀ (k - 1) k (by omega) le_rfl hkn
    let xbar := projTopKSumBall hk hkn r x₀
    p = (breakK0 k hk hkn xbar, breakK1 k hk hkn xbar) ∧
      esgsCandidate r x₀ k p.1 p.2 = xbar ∧ Antitone xbar.ofLp ∧
      ∃ (hp₀ : p.1 < k) (hp₁ : k ≤ p.2) (hp₁n : p.2 ≤ n), esgsKKTAll r x₀ hp₀ hp₁ hp₁n := by
  obtain ⟨hk1, hk3, hk4⟩ := esgsInitial_kkt134 hk hkn hx₀ hr
  obtain ⟨⟨ho₀, ho₁, ho₁n, hall, _, _, _⟩, _⟩ :=
    esgsTraceAux_master _ (k - 1) k (by omega) le_rfl hkn rfl hk1 hk3 hk4
  obtain ⟨hanti, hproj, hk₀_eq, hk₁_eq⟩ :=
    esgsCandidate_eq_projTopKSumBall_of_esgsKKTAll hk hkn hx₀ ho₀ ho₁ ho₁n hall
  exact ⟨Prod.ext hk₀_eq hk₁_eq, hproj, hproj ▸ hanti, ho₀, ho₁, ho₁n, hall⟩

/-- Exact step count and $O(n)$ bound for `esgsLoop`: under `1 ≤ k`, `k ≤ n`, `Antitone x₀.ofLp`,
and `r < topKSum k x₀`, `esgsSteps` equals `(k - 1 - breakK0) + (breakK1 - k) ≤ n - 1 ≤ n`. -/
theorem esgsSteps_eq {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) (hr : r < topKSum k x₀) :
    let xbar := projTopKSumBall hk hkn r x₀
    esgsSteps r x₀ (k - 1) k (by omega) le_rfl hkn =
        (k - 1 - breakK0 k hk hkn xbar) + (breakK1 k hk hkn xbar - k) ∧
      esgsSteps r x₀ (k - 1) k (by omega) le_rfl hkn ≤ n - 1 ∧
      esgsSteps r x₀ (k - 1) k (by omega) le_rfl hkn ≤ n := by
  obtain ⟨hk1, hk3, hk4⟩ := esgsInitial_kkt134 hk hkn hx₀ hr
  obtain ⟨⟨_, _, _, _, _, _, hsteps⟩, _⟩ :=
    esgsTraceAux_master _ (k - 1) k (by omega) le_rfl hkn rfl hk1 hk3 hk4
  obtain ⟨hp_eq, _, _, _⟩ := esgsLoop_eq_breakPair hk hkn hx₀ hr
  have hb1 := breakK1_le k hk hkn (projTopKSumBall hk hkn r x₀)
  have hsteps' : esgsSteps r x₀ (k - 1) k (by omega) le_rfl hkn =
      (k - 1 - (esgsLoop r x₀ (k - 1) k (by omega) le_rfl hkn).1) +
        ((esgsLoop r x₀ (k - 1) k (by omega) le_rfl hkn).2 - k) := hsteps
  rw [congrArg Prod.fst hp_eq, congrArg Prod.snd hp_eq] at hsteps'
  exact ⟨hsteps', by omega, by omega⟩

/-- Trajectory monotonicity and late-start bounds: every iterate `p` along `esgsTrajectory`
satisfies `breakK0 ≤ p.1 ∧ p.2 ≤ breakK1`, and every right-transition `(k₀, k₁) → (k₀, k₁ + 1)`
along `esgsTrajectory` satisfies `breakK0 ≤ k₀ ∧ k₁ + 1 ≤ breakK1` (hence `k₁ ≤ breakK1`). -/
theorem esgsLateStart_bounds {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) (hr : r < topKSum k x₀) :
    let xbar := projTopKSumBall hk hkn r x₀
    let traj := esgsTrajectory r x₀ (k - 1) k (by omega) le_rfl hkn
    (∀ p ∈ traj, breakK0 k hk hkn xbar ≤ p.1 ∧ p.2 ≤ breakK1 k hk hkn xbar) ∧
      (∀ k₀ k₁ : ℕ, (k₀, k₁) ∈ traj → (k₀, k₁ + 1) ∈ traj →
        breakK0 k hk hkn xbar ≤ k₀ ∧ k₁ + 1 ≤ breakK1 k hk hkn xbar ∧
          k₁ ≤ breakK1 k hk hkn xbar) := by
  obtain ⟨hk1, hk3, hk4⟩ := esgsInitial_kkt134 hk hkn hx₀ hr
  obtain ⟨_, htraj⟩ := esgsTraceAux_master _ (k - 1) k (by omega) le_rfl hkn rfl hk1 hk3 hk4
  obtain ⟨hp_eq, _, _, _⟩ := esgsLoop_eq_breakPair hk hkn hx₀ hr
  have hall_traj : ∀ p ∈ esgsTrajectory r x₀ (k - 1) k (by omega) le_rfl hkn,
      breakK0 k hk hkn (projTopKSumBall hk hkn r x₀) ≤ p.1 ∧
        p.2 ≤ breakK1 k hk hkn (projTopKSumBall hk hkn r x₀) := fun p hp ↦ by
    obtain ⟨_, _, _, _, _, _, b1, _, _, b4⟩ := htraj p hp
    have hb1 : (esgsLoop r x₀ (k - 1) k (by omega) le_rfl hkn).1 ≤ p.1 := b1
    have hb4 : p.2 ≤ (esgsLoop r x₀ (k - 1) k (by omega) le_rfl hkn).2 := b4
    rw [congrArg Prod.fst hp_eq] at hb1; rw [congrArg Prod.snd hp_eq] at hb4; exact ⟨hb1, hb4⟩
  exact ⟨hall_traj, fun k₀ k₁ _ hnext ↦
    ⟨(hall_traj (k₀, k₁ + 1) hnext).1, (hall_traj (k₀, k₁ + 1) hnext).2,
      Nat.le_of_succ_le (hall_traj (k₀, k₁ + 1) hnext).2⟩⟩

/-- Exactness of `esgsProj`: for all `1 ≤ k`, `k ≤ n`, `r : ℝ`, and `Antitone x₀.ofLp`, `esgsProj`
computes the Euclidean projection `projTopKSumBall hk hkn r x₀`. -/
theorem esgsProj_eq_projTopKSumBall {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp) :
    esgsProj hk hkn r x₀ = projTopKSumBall hk hkn r x₀ := by
  rw [esgsProj_def]; split_ifs with hfeas hk1 hkn_eq
  · exact (projTopKSumBall_eq_self hk hkn hfeas).symm
  · subst hk1; exact (projTopKSumBall_one hkn r x₀).symm
  · subst hkn_eq; exact (projTopKSumBall_full_of_lt hk (not_le.mp hfeas)).symm
  · exact (esgsLoop_eq_breakPair hk hkn hx₀ (not_le.mp hfeas)).2.1

/-- Necessary and sufficient KKT optimality characterization for Euclidean projection onto
`topKSumBall n k r` (valid for arbitrary, not necessarily sorted, `x₀ : EuclideanSpace ℝ (Fin n)`).
-/
theorem eq_projTopKSumBall_iff_kkt {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ}
    {x₀ xbar : EuclideanSpace ℝ (Fin n)} :
    xbar = projTopKSumBall hk hkn r x₀ ↔
      topKSum k xbar ≤ r ∧ ∃ lam ≥ 0,
        ∃ μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ (topKSum k x : EReal)) xbar,
          xbar = x₀ - lam • μ ∧ lam * (r - topKSum k xbar) = 0 := by
  refine ⟨?_, fun ⟨hfeas, lam, hlam, μ, hμ, hstat, hcomp⟩ ↦
    eq_projTopKSumBall_of_kkt hk hkn hfeas hlam hμ hstat hcomp⟩
  rintro rfl
  rcases le_or_gt (topKSum k x₀) r with hfeas | hinfeas
  · obtain ⟨μ, hφ, hinn⟩ := exists_mem_phiSet_inner_eq_topKSum hkn x₀
    rw [projTopKSumBall_eq_self hk hkn hfeas]
    exact ⟨hfeas, 0, le_rfl, μ,
      (mem_subdifferential_topKSum_iff_mem_phiSet_and_inner_eq hkn x₀ μ).mpr ⟨hφ, hinn⟩,
      by simp, by simp⟩
  · let π := Tuple.sortDesc x₀.ofLp; set s := sortedVec x₀
    have hs_anti : Antitone s.ofLp := antitone_sortedVec x₀
    obtain ⟨_, hcand_eq, _, hp₀, hp₁, hp₁n, hall⟩ :=
      esgsLoop_eq_breakPair hk hkn hs_anti (by rwa [topKSum_sortedVec])
    obtain ⟨hkkt1, hkkt2, hkkt3, hkkt4, hkkt5⟩ := (esgsKKTAll_iff _ _ _ _ _).mp hall
    set p := esgsLoop r s (k - 1) k (by omega) le_rfl hkn
    have htail : ∀ i : Fin n, p.2 ≤ i.1 → s.ofLp i < esgsTheta r s k p.1 p.2 := fun i hi ↦
      (hs_anti (Fin.le_def.mpr hi)).trans_lt
        (((esgsKKT5_iff _ _ _ _ _).mp hkkt5) (lt_of_le_of_lt hi i.isLt))
    obtain ⟨_, hμs, hstats, _⟩ := esgsCandidate_kkt_of_partial hk hkn
      (fun _ _ hij _ ↦ hs_anti (Fin.le_def.mpr hij)) hp₀ hp₁ hp₁n hkkt1 hkkt2 hkkt3 hkkt4 htail
    have hproj_un : projTopKSumBall hk hkn r x₀ = permVec π.symm (esgsCandidate r s k p.1 p.2) := by
      rw [projTopKSumBall_eq_permVec_sortedVec, ← hcand_eq]
    refine ⟨topKSum_projTopKSumBall_le hk hkn r x₀, esgsLambda r s k p.1 p.2,
      (esgsKKT1_iff r s k p.1 p.2 |>.mp hkkt1).le, permVec π.symm (esgsDualMu r s k p.1 p.2),
      by rwa [hproj_un, permVec_mem_subdifferential_topKSum_iff], ?_,
      by rw [topKSum_projTopKSumBall_eq_of_lt hk hkn hinfeas, sub_self, mul_zero]⟩
    rw [hproj_un, hstats, permVec_sub, permVec_smul]
    rw [show permVec π.symm s = x₀ by
      change permVec π.symm (sortedVec x₀) = x₀
      rw [sortedVec_eq_permVec_sortDesc, permVec_symm_permVec]]
end ESGSAlgorithm

/-! ### 2. Partial sorting and zero-budget threshold lower bounds -/

section PartialSorting
variable {n : ℕ}
private lemma card_filter_ge_permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    (univ.filter fun i : Fin n ↦ t ≤ (permVec π x).ofLp i).card =
      (univ.filter fun i : Fin n ↦ t ≤ x.ofLp i).card := by
  have hmap : (univ.filter fun i : Fin n ↦ t ≤ (permVec π x).ofLp i).map π.toEmbedding =
      univ.filter fun j : Fin n ↦ t ≤ x.ofLp j := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply, permVec_ofLp_apply]
    exact ⟨fun ⟨i, hi, hji⟩ ↦ hji ▸ (mem_filter.mp hi).2, fun hj ↦
      ⟨π.symm j, mem_filter.mpr ⟨mem_univ (π.symm j), by simpa using hj⟩, π.apply_symm_apply j⟩⟩
  rw [← hmap, card_map]

private lemma mu_eq_zero_of_lt_kthSortedVal {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x μ : EuclideanSpace ℝ (Fin n)}
    (hμ : μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (topKSum k z : EReal)) x)
    {i₀ : Fin n} (hilt : x.ofLp i₀ < kthSortedVal k hk hkn x) : μ.ofLp i₀ = 0 := by
  obtain ⟨hφ, heq⟩ := (mem_subdifferential_topKSum_iff_mem_phiSet_and_inner_eq hkn x μ).mp hμ
  rcases mem_phiSet_iff.mp hφ with ⟨hbnd, hsum⟩
  set θ := kthSortedVal k hk hkn x
  have hzero : ∑ i : Fin n, (max (x.ofLp i - θ) 0 - μ.ofLp i * (x.ofLp i - θ)) = 0 := by
    linarith [topKSum_sub_inner_eq_sum hk hkn x μ hsum]
  have hnonneg : ∀ i ∈ (univ : Finset (Fin n)),
      0 ≤ max (x.ofLp i - θ) 0 - μ.ofLp i * (x.ofLp i - θ) := fun i _ ↦ by
    rcases le_or_gt θ (x.ofLp i) with hge | hlt
    · rw [max_eq_left (sub_nonneg.mpr hge)]; nlinarith [(hbnd i).2]
    · rw [max_eq_right (sub_nonpos.mpr hlt.le)]; nlinarith [(hbnd i).1]
  have hi₀ := (sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i₀ (mem_univ i₀)
  rw [max_eq_right (sub_nonpos.mpr hilt.le)] at hi₀; nlinarith [(hbnd i₀).1]

/-- Partial-sorting recovery of `projTopKSumBall`: for any permutation `π̂ : Equiv.Perm (Fin n)`,
let `x̂ := projTopKSumBall hk hkn r (permVec π̂ x₀)`, `x̃ := projTopKSumBall hk hkn r x₀`, and
`k̂₁ := breakK1 k hk hkn x̂`. If `x̂` is nonincreasing on `{i | i.1 < k̂₁}` and every tail entry
`k̂₁ ≤ i.1` satisfies `(permVec π̂ x₀)_i < x̂_{k̂₁ - 1}`, then `(permVec π̂ x̃)` agrees with `x̂`
below `k̂₁` and leaves `(permVec π̂ x₀)` unperturbed from `k̂₁` onward. -/
theorem partialSort_projTopKSumBall_recovery {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (π : Equiv.Perm (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hhead : ∀ ⦃i j : Fin n⦄,
      i.1 ≤ j.1 → j.1 < breakK1 k hk hkn (projTopKSumBall hk hkn r (permVec π x₀)) →
        (projTopKSumBall hk hkn r (permVec π x₀)).ofLp j ≤
          (projTopKSumBall hk hkn r (permVec π x₀)).ofLp i)
    (htail : ∀ i : Fin n,
      breakK1 k hk hkn (projTopKSumBall hk hkn r (permVec π x₀)) ≤ i.1 →
        (permVec π x₀).ofLp i <
          (projTopKSumBall hk hkn r (permVec π x₀)).ofLp
            ⟨breakK1 k hk hkn (projTopKSumBall hk hkn r (permVec π x₀)) - 1,
              by have := le_breakK1 k hk hkn (projTopKSumBall hk hkn r (permVec π x₀));
                 have := breakK1_le k hk hkn (projTopKSumBall hk hkn r (permVec π x₀)); omega⟩) :
    let xhat := projTopKSumBall hk hkn r (permVec π x₀)
    let xtilde := projTopKSumBall hk hkn r x₀
    let khat₁ := breakK1 k hk hkn xhat
    (∀ i : Fin n, i.1 < khat₁ → (permVec π xtilde).ofLp i = xhat.ofLp i) ∧
      (∀ i : Fin n, khat₁ ≤ i.1 → (permVec π xtilde).ofLp i = (permVec π x₀).ofLp i) := by
  set y₀ := permVec π x₀; set xhat := projTopKSumBall hk hkn r y₀
  set xtilde := projTopKSumBall hk hkn r x₀; set khat₁ := breakK1 k hk hkn xhat
  have hperm_eq : permVec π xtilde = xhat := (projTopKSumBall_permVec hk hkn r π x₀).symm
  refine ⟨fun i _ ↦ by rw [hperm_eq], fun i₀ hi₀ ↦ ?_⟩
  rw [hperm_eq]
  obtain ⟨_, lam, hlam, μ, hμ, hstat, _⟩ := (eq_projTopKSumBall_iff_kkt hk hkn).mp (rfl : xhat = _)
  obtain ⟨hφ, _⟩ := (mem_subdifferential_topKSum_iff_mem_phiSet_and_inner_eq hkn xhat μ).mp hμ
  rcases mem_phiSet_iff.mp hφ with ⟨hbnd, _⟩
  have hxhat_le_y₀ : ∀ i : Fin n, xhat.ofLp i ≤ y₀.ofLp i := fun i ↦ by
    have h1 : xhat.ofLp i = y₀.ofLp i - lam * μ.ofLp i := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hstat
    linarith [mul_nonneg hlam (hbnd i).1]
  have hk_le_khat₁ : k ≤ khat₁ := le_breakK1 k hk hkn xhat
  have hkhat₁_le_n : khat₁ ≤ n := breakK1_le k hk hkn xhat
  let lastIdx : Fin n := ⟨khat₁ - 1, by omega⟩
  set t := xhat.ofLp lastIdx; set θ := kthSortedVal k hk hkn xhat
  let Fθ := univ.filter fun i : Fin n ↦ θ ≤ xhat.ofLp i
  have hFθ_card : Fθ.card = khat₁ := by
    rw [show khat₁ = breakK1 k hk hkn xhat from rfl, breakK1_def,
      sortedVec_eq_permVec_sortDesc xhat, card_filter_ge_permVec _ xhat θ]
  have hθ_le_t : θ ≤ t := by
    by_contra hlt; push Not at hlt
    have hsub : Fθ ⊆ (alphaIdx n khat₁).erase lastIdx := fun i hi ↦ by
      rw [mem_erase, mem_alphaIdx_iff]
      refine ⟨fun heq ↦ by subst heq; linarith [(mem_filter.mp hi).2], ?_⟩
      by_contra hge
      linarith [(mem_filter.mp hi).2, hxhat_le_y₀ i,
        htail i (show breakK1 k hk hkn xhat ≤ i.1 by omega)]
    have hcard_lt : Fθ.card ≤ khat₁ - 1 := (card_le_card hsub).trans_eq
      ((card_erase_of_mem (mem_alphaIdx_iff.mpr
        (show lastIdx.1 < khat₁ by change khat₁ - 1 < khat₁; omega))).trans
        (by rw [card_alphaIdx hkhat₁_le_n]))
    rw [hFθ_card] at hcard_lt; omega
  have hα_sub : alphaIdx n khat₁ ⊆ Fθ := fun i hi ↦ mem_filter.mpr
    ⟨mem_univ i, hθ_le_t.trans (hhead (show i.1 ≤ lastIdx.1 by
      change i.1 ≤ khat₁ - 1; have := mem_alphaIdx_iff.mp hi; omega)
      (show lastIdx.1 < breakK1 k hk hkn xhat by change khat₁ - 1 < khat₁; omega))⟩
  have hα_eq := eq_of_subset_of_card_le hα_sub (by rw [hFθ_card, card_alphaIdx hkhat₁_le_n])
  have hi₀_lt_θ : xhat.ofLp i₀ < θ := by
    have hi₀_not : i₀ ∉ Fθ := by rw [← hα_eq, mem_alphaIdx_iff]; exact not_lt.mpr hi₀
    simpa [Fθ] using hi₀_not
  have h1 : xhat.ofLp i₀ = y₀.ofLp i₀ - lam * μ.ofLp i₀ := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i₀) hstat
  rw [h1, mu_eq_zero_of_lt_kthSortedVal hk hkn hμ hi₀_lt_θ, mul_zero, sub_zero]

/-- Algorithmic partial-sorting optimality certificate: if `permVec π x₀` is sorted nonincreasingly
on its top `L` entries (`k ≤ L ≤ n`) and `(k₀, k₁)` (`k₀ < k ≤ k₁ ≤ L`) satisfies KKT 1–4 on
`permVec π x₀` together with `(permVec π x₀)_i < esgsTheta` for all `k₁ ≤ i.1`, then unsorting
`esgsCandidate r (permVec π x₀) k k₀ k₁` via `π.symm` yields `projTopKSumBall hk hkn r x₀`. -/
theorem partialSort_esgsCandidate_eq_projTopKSumBall {k k₀ k₁ L : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (π : Equiv.Perm (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁L : k₁ ≤ L) (hLn : L ≤ n)
    (hhead : ∀ ⦃i j : Fin n⦄, i.1 ≤ j.1 → j.1 < L →
      (permVec π x₀).ofLp j ≤ (permVec π x₀).ofLp i)
    (hkkt1 : esgsKKT1 r (permVec π x₀) k k₀ k₁)
    (hkkt2 : esgsKKT2 r (permVec π x₀) k k₀ k₁ (by omega))
    (hkkt3 : esgsKKT3 r (permVec π x₀) k k₀ k₁ (by omega))
    (hkkt4 : esgsKKT4 r (permVec π x₀) k k₀ k₁ (by omega) (hk₁L.trans hLn))
    (htail : ∀ i : Fin n, k₁ ≤ i.1 →
      (permVec π x₀).ofLp i < esgsTheta r (permVec π x₀) k k₀ k₁) :
    permVec π.symm (esgsCandidate r (permVec π x₀) k k₀ k₁) = projTopKSumBall hk hkn r x₀ := by
  obtain ⟨_, _, _, hproj⟩ := esgsCandidate_kkt_of_partial hk hkn
    (fun _ _ hij hj ↦ hhead hij (hj.trans_le hk₁L)) hk₀ hk₁ (hk₁L.trans hLn)
    hkkt1 hkkt2 hkkt3 hkkt4 htail
  rw [hproj, projTopKSumBall_permVec, permVec_symm_permVec]

private lemma esgsTheta_mono_k1 {r : ℝ} {s : EuclideanSpace ℝ (Fin n)} (hs : Antitone s.ofLp)
    {k k₀ k₁ : ℕ} (hk₀ : k₀ < k) (hk₁ : k ≤ k₁) (hk₁n : k₁ ≤ n)
    (hk4 : esgsKKT4 r s k k₀ k₁ (by omega) hk₁n) :
    esgsTheta r s k k₀ k ≤ esgsTheta r s k k₀ k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁
  induction d with
  | zero => simp
  | succ d ih =>
    have hnot5 := esgsBackward_not_kkt5_of_kkt4 hs hk₀ (Nat.le_add_right k d) (by omega) hk₁n hk4
    have hk4' : esgsKKT4 r s k k₀ (k + d) (by omega) (by omega) := by
      by_contra h4; exact hnot5 (esgsLinking_not_kkt4_imp_kkt5 hs (by omega) (by omega) h4)
    have hstep :=
      esgsDelta_k1_theta_nonneg_of_not_kkt5 r s hk₀ (Nat.le_add_right k d) (by omega) hnot5
    rw [← Nat.add_assoc]; linarith [ih (Nat.le_add_right k d) (by omega) hk4']


/-- Sorted tie-block endpoint identity: for `1 ≤ k ≤ n`, the `(breakK1 - 1)`-th entry of
`sortedVec x` equals `kthSortedVal k hk hkn x`. -/
theorem sortedVec_ofLp_breakK1_pred_eq_kthSortedVal {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (sortedVec x).ofLp ⟨breakK1 k hk hkn x - 1, by
      have := le_breakK1 k hk hkn x; have := breakK1_le k hk hkn x; omega⟩ =
      kthSortedVal k hk hkn x :=
  (mem_beta_break_iff k hk hkn x _).mp
    ⟨by dsimp; have := breakK0_lt k hk hkn x; have := le_breakK1 k hk hkn x; omega,
      by dsimp; have := le_breakK1 k hk hkn x; omega⟩

/-- Sharp zero-budget threshold lower bound in terms of `breakK0`: when `r = 0` and
`0 < topKSum k x₀` (`1 ≤ k ≤ n`), the `k`-th largest entry of `projTopKSumBall hk hkn 0 x₀` is at
least `-((breakK0 : ℝ) / (k : ℝ)) * ((sortedVec x₀)_0 - kthSortedVal k hk hkn x₀)`. -/
theorem zero_budget_kthSortedVal_projTopKSumBall_ge_neg_breakK0_div {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {x₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < topKSum k x₀) :
    -((breakK0 k hk hkn (projTopKSumBall hk hkn 0 x₀) : ℝ) / (k : ℝ)) *
        ((sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀) ≤
      kthSortedVal k hk hkn (projTopKSumBall hk hkn 0 x₀) := by
  set s := sortedVec x₀; have hs_anti : Antitone s.ofLp := antitone_sortedVec x₀
  rw [projTopKSumBall_eq_permVec_sortedVec, kthSortedVal_permVec, breakK0_permVec]
  obtain ⟨hp_eq, hcand_eq, hanti_xbar, hp₀, hp₁, hp₁n, hall⟩ :=
    esgsLoop_eq_breakPair hk hkn hs_anti (by rwa [topKSum_sortedVec])
  set p := esgsLoop 0 s (k - 1) k (by omega) le_rfl hkn
  have hp1_eq : p.1 = breakK0 k hk hkn (projTopKSumBall hk hkn 0 s) := congrArg Prod.fst hp_eq
  rw [← hp1_eq, kthSortedVal_def (x := projTopKSumBall hk hkn 0 s),
    sortedVec_eq_self_of_antitone hanti_xbar, ← hcand_eq,
    esgsCandidate_ofLp_of_mem_betaIdx 0 s k p.1 p.2
      (mem_betaIdx_iff.mpr ⟨show p.1 ≤ k - 1 by omega, show k - 1 < p.2 by omega⟩)]
  have hθ_mono :=
    esgsTheta_mono_k1 hs_anti hp₀ hp₁ hp₁n ((esgsKKTAll_iff _ _ _ _ _).mp hall).2.2.2.1
  have hSα_le : ∑ i ∈ alphaIdx n p.1, s.ofLp i ≤ (p.1 : ℝ) * s.ofLp ⟨0, by omega⟩ :=
    (sum_le_sum fun i _ ↦ hs_anti (Fin.le_def.mpr (Nat.zero_le i.1))).trans_eq
      (by rw [sum_const, card_alphaIdx (by omega), nsmul_eq_mul])
  have hSβ_ge : ((k : ℝ) - (p.1 : ℝ)) * s.ofLp ⟨k - 1, by omega⟩ ≤
      ∑ i ∈ betaIdx n p.1 k, s.ofLp i :=
    (by rw [sum_const, card_betaIdx hp₀.le hkn, nsmul_eq_mul, Nat.cast_sub hp₀.le] :
      _ = ∑ _i ∈ betaIdx n p.1 k, s.ofLp ⟨k - 1, by omega⟩).trans_le
      (sum_le_sum fun i hi ↦ hs_anti (Fin.le_def.mpr
        (show i.1 ≤ k - 1 by have := (mem_betaIdx_iff.mp hi).2; omega)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkp_pos : (0 : ℝ) < (k : ℝ) - (p.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hp₀)
  have hθ0_ge : -((p.1 : ℝ) / (k : ℝ)) * (s.ofLp ⟨0, by omega⟩ - s.ofLp ⟨k - 1, by omega⟩) ≤
      esgsTheta 0 s k p.1 k := by
    rw [esgsTheta_def, le_div_iff₀ (esgsRho_pos hp₀ le_rfl),
      show esgsRho k p.1 k = (k : ℝ) * ((k : ℝ) - (p.1 : ℝ)) by rw [esgsRho_def]; ring, sub_zero]
    have hnum : -((p.1 : ℝ) / (k : ℝ)) * (s.ofLp ⟨0, by omega⟩ - s.ofLp ⟨k - 1, by omega⟩) *
        ((k : ℝ) * ((k : ℝ) - (p.1 : ℝ))) =
        (p.1 : ℝ) * (((k : ℝ) - (p.1 : ℝ)) * s.ofLp ⟨k - 1, by omega⟩) -
          ((k : ℝ) - (p.1 : ℝ)) * ((p.1 : ℝ) * s.ofLp ⟨0, by omega⟩) := by
      field_simp [hk_pos.ne']; ring
    rw [hnum]; nlinarith [Nat.cast_nonneg (α := ℝ) p.1]
  rw [kthSortedVal_def]
  exact hθ0_ge.trans hθ_mono

/-- Zero-budget threshold lower bound: when `r = 0` and `0 < topKSum k x₀` (`1 ≤ k ≤ n`), the
`k`-th largest entry of `projTopKSumBall hk hkn 0 x₀` is bounded below by
`(1 - (k : ℝ)) * ((sortedVec x₀)_0 - kthSortedVal k hk hkn x₀)`. -/
theorem zero_budget_kthSortedVal_projTopKSumBall_ge {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < topKSum k x₀) :
    (1 - (k : ℝ)) * ((sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀) ≤
      kthSortedVal k hk hkn (projTopKSumBall hk hkn 0 x₀) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb0_lt := breakK0_lt k hk hkn (projTopKSumBall hk hkn 0 x₀)
  have hb0_le : (breakK0 k hk hkn (projTopKSumBall hk hkn 0 x₀) : ℝ) ≤ (k : ℝ) - 1 := by
    exact (Nat.cast_le (α := ℝ).mpr (show breakK0 k hk hkn _ ≤ k - 1 by omega)).trans_eq
      (by rw [Nat.cast_sub hk, Nat.cast_one])
  have hcoeff : 1 - (k : ℝ) ≤
      -((breakK0 k hk hkn (projTopKSumBall hk hkn 0 x₀) : ℝ) / (k : ℝ)) := by
    rw [le_neg, div_le_iff₀ hk_pos]
    nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hgap_nn : 0 ≤ (sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀ := by
    rw [kthSortedVal_def]
    exact sub_nonneg.mpr (antitone_sortedVec x₀ (Fin.le_def.mpr (Nat.zero_le (k - 1))))
  exact (mul_le_mul_of_nonneg_right hcoeff hgap_nn).trans
    (zero_budget_kthSortedVal_projTopKSumBall_ge_neg_breakK0_div hk hkn hpos)

/-- Unconditional zero-budget `max` lower bound using the smallest projected entry
`(sortedVec (projTopKSumBall hk hkn 0 x₀))_{n - 1}`. -/
theorem zero_budget_kthSortedVal_projTopKSumBall_ge_max_sortedProj {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {x₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < topKSum k x₀) :
    max ((1 - (k : ℝ)) * ((sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀))
        ((sortedVec (projTopKSumBall hk hkn 0 x₀)).ofLp ⟨n - 1, by omega⟩) ≤
      kthSortedVal k hk hkn (projTopKSumBall hk hkn 0 x₀) :=
  max_le (zero_budget_kthSortedVal_projTopKSumBall_ge hk hkn hpos) (by
    rw [kthSortedVal_def]
    exact antitone_sortedVec _ (Fin.le_def.mpr (by dsimp; omega)))

/-- Zero-budget `max` lower bound with `(sortedVec x₀)_{n - 1}` when the unperturbed tail block is
nonempty (`breakK1 < n`). -/
theorem zero_budget_kthSortedVal_projTopKSumBall_ge_max_of_breakK1_lt {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {x₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < topKSum k x₀)
    (hbrk : breakK1 k hk hkn (projTopKSumBall hk hkn 0 x₀) < n) :
    max ((1 - (k : ℝ)) * ((sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀))
        ((sortedVec x₀).ofLp ⟨n - 1, by omega⟩) ≤
      kthSortedVal k hk hkn (projTopKSumBall hk hkn 0 x₀) := by
  refine max_le (zero_budget_kthSortedVal_projTopKSumBall_ge hk hkn hpos) ?_
  set s := sortedVec x₀; have hs_anti : Antitone s.ofLp := antitone_sortedVec x₀
  rw [projTopKSumBall_eq_permVec_sortedVec, breakK1_permVec] at hbrk
  rw [projTopKSumBall_eq_permVec_sortedVec, kthSortedVal_permVec]
  obtain ⟨hp_eq, hcand_eq, hanti_xbar, hp₀, hp₁, _, hall⟩ :=
    esgsLoop_eq_breakPair hk hkn hs_anti (by rwa [topKSum_sortedVec])
  set p := esgsLoop 0 s (k - 1) k (by omega) le_rfl hkn
  have hp2_lt : p.2 < n := by rw [congrArg Prod.snd hp_eq]; exact hbrk
  have hkkt5 := ((esgsKKTAll_iff _ _ _ _ _).mp hall).2.2.2.2
  have hlt := ((esgsKKT5_iff 0 s k p.1 p.2).mp hkkt5) hp2_lt
  have hle_tail : s.ofLp ⟨n - 1, by omega⟩ ≤ s.ofLp ⟨p.2, hp2_lt⟩ :=
    hs_anti (Fin.le_def.mpr (by dsimp; omega))
  rw [kthSortedVal_def, sortedVec_eq_self_of_antitone hanti_xbar, ← hcand_eq,
    esgsCandidate_ofLp_of_mem_betaIdx 0 s k p.1 p.2
      (mem_betaIdx_iff.mpr ⟨show p.1 ≤ k - 1 by omega, show k - 1 < p.2 by omega⟩)]
  exact (hle_tail.trans_lt hlt).le

/-- Concrete `Fin 3` counterexample (`x₀ = (3, 2, 1), k = 2, r = 0`) showing that when
`breakK1 = n` (`= 3`), `projTopKSumBall _ _ 0 x₀ = 0`, so `(sortedVec x₀)_{n - 1} = 1` strictly
exceeds `kthSortedVal = 0`. -/
theorem exists_zero_budget_last_gt_kthSortedVal_projTopKSumBall_fin3 :
    ∃ x₀ : EuclideanSpace ℝ (Fin 3),
      Antitone x₀.ofLp ∧ 0 < topKSum 2 x₀ ∧
        projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 x₀ = 0 ∧
        breakK1 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
          (projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 x₀) = 3 ∧
        kthSortedVal 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
          (projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 x₀) <
          (sortedVec x₀).ofLp ⟨2, by decide⟩ := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 2, 1]
  have hx₀ : Antitone x₀.ofLp := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x₀] at hij ⊢; norm_num
  have hβ : ∑ i ∈ betaIdx 3 0 3, x₀.ofLp i = 6 := by
    rw [betaIdx_def, sum_filter, Fin.sum_univ_three]; norm_num [x₀]
  have hθ : esgsTheta 0 x₀ 2 0 3 = 0 := by
    rw [esgsTheta_def, esgsRho_def, alphaIdx_zero, sum_empty]; norm_num
  have hlam : esgsLambda 0 x₀ 2 0 3 = 3 := by
    rw [esgsLambda_def, esgsRho_def, alphaIdx_zero, sum_empty, hβ]; norm_num
  have hall : esgsKKTAll 0 x₀ (by decide : 0 < 2) (by decide : 2 ≤ 3) le_rfl := by
    rw [esgsKKTAll_iff]
    refine ⟨(esgsKKT1_iff 0 x₀ 2 0 3).mpr (by linarith), esgsKKT2_zero 0 x₀ 2 3,
      (esgsKKT3_iff 0 x₀ 2 0 3 (by decide)).mpr (by rw [hθ, hlam]; norm_num [x₀]),
      (esgsKKT4_iff 0 x₀ 2 0 3 (by decide) le_rfl).mpr (by rw [hθ]; norm_num [x₀]),
      esgsKKT5_full 0 x₀ 2 0⟩
  obtain ⟨_, hproj, _, hk₁_eq⟩ := esgsCandidate_eq_projTopKSumBall_of_esgsKKTAll
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hx₀ (by decide : 0 < 2) (by decide : 2 ≤ 3) le_rfl hall
  have hcand0 : esgsCandidate 0 x₀ 2 0 3 = 0 := by
    ext i; rw [esgsCandidate_ofLp_apply, hθ]; split_ifs with h1 h2
    · omega
    · simp
    · exact absurd i.isLt h2
  have hproj0 : projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 x₀ = 0 :=
    hproj.symm.trans hcand0
  refine ⟨x₀, hx₀, by rw [topKSum_of_antitone hx₀ 2]; norm_num [Fin.sum_univ_three, x₀],
    hproj0, hk₁_eq.symm, ?_⟩
  rw [hproj0, kthSortedVal_def, sortedVec_eq_self_of_antitone (fun _ _ _ ↦ le_rfl),
    sortedVec_eq_self_of_antitone hx₀]
  norm_num [x₀]

/-- Nonpositive prefix sum vs. positive top-$k$-sum: if `0 < topKSum k x₀` and the sum of the `p`
largest entries (`1 ≤ p ≤ n`) is nonpositive, then necessarily `k < p` (and hence `breakK0 < p`). -/
theorem lt_of_zero_lt_topKSum_of_prefix_nonpos {k p : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : 1 ≤ p) (hpn : p ≤ n) {x₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < topKSum k x₀)
    (hpref : ∑ i ∈ alphaIdx n p, (sortedVec x₀).ofLp i ≤ 0) :
    k < p ∧ breakK0 k hk hkn (projTopKSumBall hk hkn 0 x₀) < p := by
  suffices hkp : k < p from ⟨hkp, (breakK0_lt k hk hkn _).trans hkp⟩
  by_contra hge; push Not at hge
  set s := sortedVec x₀; have hs_anti : Antitone s.ofLp := antitone_sortedVec x₀
  have hp_val_nonpos : s.ofLp ⟨p - 1, by omega⟩ ≤ 0 := by
    have hlow : (p : ℝ) * s.ofLp ⟨p - 1, by omega⟩ ≤ ∑ i ∈ alphaIdx n p, s.ofLp i :=
      (by rw [sum_const, card_alphaIdx hpn, nsmul_eq_mul] :
        _ = ∑ _i ∈ alphaIdx n p, s.ofLp ⟨p - 1, by omega⟩).trans_le
        (sum_le_sum fun i hi ↦ hs_anti (Fin.le_def.mpr
          (by have := mem_alphaIdx_iff.mp hi; dsimp; omega)))
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    nlinarith
  have hsplit : alphaIdx n k = alphaIdx n p ∪ betaIdx n p k := by
    ext i; simp only [mem_alphaIdx_iff, mem_union, mem_betaIdx_iff]; omega
  have hdisj : Disjoint (alphaIdx n p) (betaIdx n p k) :=
    disjoint_left.mpr fun i h1 h2 ↦ by
      have := mem_alphaIdx_iff.mp h1; have := (mem_betaIdx_iff.mp h2).1; omega
  have htail_nonpos : ∑ i ∈ betaIdx n p k, s.ofLp i ≤ 0 :=
    sum_nonpos fun i hi ↦ (hs_anti (Fin.le_def.mpr
      (by have := (mem_betaIdx_iff.mp hi).1; dsimp; omega))).trans hp_val_nonpos
  have htop_eq : topKSum k x₀ = ∑ i ∈ alphaIdx n k, s.ofLp i := by
    rw [← topKSum_sortedVec k x₀, topKSum_of_antitone hs_anti k, alphaIdx_def, sum_filter]
  rw [htop_eq, hsplit, sum_union hdisj] at hpos
  linarith

/-- Concrete `Fin 3` counterexample (`x₀ = (2, 1, -3), k = 2, r = 0, p = 3`) showing that
`0 < topKSum 2 x₀` and `∑_{i < p} (sortedVec x₀)_i ≤ 0` allow `p > k`, where `p / (p - k) > 0`
and the ratio `(p / (p - k)) * ((sortedVec x₀)_0 - kthSortedVal)` strictly exceeds
`kthSortedVal (projTopKSumBall _ _ 0 x₀)` even with `breakK1 = 2 < 3`. -/
theorem exists_zero_budget_prefix_nonpos_ratio_counterexample_fin3 :
    ∃ x₀ : EuclideanSpace ℝ (Fin 3),
      Antitone x₀.ofLp ∧ 0 < topKSum 2 x₀ ∧
        ∑ i ∈ alphaIdx 3 3, (sortedVec x₀).ofLp i ≤ 0 ∧
        breakK1 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
          (projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 x₀) < 3 ∧
        kthSortedVal 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
          (projTopKSumBall (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 x₀) <
          ((3 : ℝ) / ((3 : ℝ) - (2 : ℝ))) *
            ((sortedVec x₀).ofLp ⟨0, by decide⟩ -
              kthSortedVal 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) x₀) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, -3]
  have hx₀ : Antitone x₀.ofLp := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x₀] at hij ⊢ <;> norm_num
  have hα : ∑ i ∈ alphaIdx 3 1, x₀.ofLp i = 2 := by
    rw [alphaIdx_def, sum_filter, Fin.sum_univ_three]; norm_num [x₀]
  have hβ : ∑ i ∈ betaIdx 3 1 2, x₀.ofLp i = 1 := by
    rw [betaIdx_def, sum_filter, Fin.sum_univ_three]; norm_num [x₀]
  have hθ : esgsTheta 0 x₀ 2 1 2 = -1 / 2 := by
    rw [esgsTheta_def, esgsRho_def, hα, hβ]; norm_num
  have hlam : esgsLambda 0 x₀ 2 1 2 = 3 / 2 := by
    rw [esgsLambda_def, esgsRho_def, hα, hβ]; norm_num
  have hall : esgsKKTAll 0 x₀ (by decide : 1 < 2) le_rfl (by decide : 2 ≤ 3) := by
    rw [esgsKKTAll_iff]
    refine ⟨(esgsKKT1_iff 0 x₀ 2 1 2).mpr (by linarith),
      (esgsKKT2_iff 0 x₀ 2 1 2 (by decide)).mpr (fun _ ↦ by rw [hθ, hlam]; norm_num [x₀]),
      (esgsKKT3_iff 0 x₀ 2 1 2 (by decide)).mpr (by rw [hθ, hlam]; norm_num [x₀]),
      (esgsKKT4_iff 0 x₀ 2 1 2 (by decide) (by decide)).mpr (by rw [hθ]; norm_num [x₀]),
      (esgsKKT5_iff 0 x₀ 2 1 2).mpr (fun _ ↦ by rw [hθ]; norm_num [x₀])⟩
  obtain ⟨hanti, hproj, _, hk₁_eq⟩ := esgsCandidate_eq_projTopKSumBall_of_esgsKKTAll
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hx₀ (by decide : 1 < 2) le_rfl (by decide : 2 ≤ 3) hall
  refine ⟨x₀, hx₀, by rw [topKSum_of_antitone hx₀ 2]; norm_num [Fin.sum_univ_three, x₀], ?_,
    by omega, ?_⟩
  · rw [sortedVec_eq_self_of_antitone hx₀, alphaIdx_def, sum_filter, Fin.sum_univ_three]
    norm_num [x₀]
  · rw [kthSortedVal_def, ← hproj, sortedVec_eq_self_of_antitone hanti,
      esgsCandidate_ofLp_of_mem_betaIdx 0 x₀ 2 1 2 (mem_betaIdx_iff.mpr ⟨by decide, by decide⟩),
      hθ, sortedVec_eq_self_of_antitone hx₀, kthSortedVal_def, sortedVec_eq_self_of_antitone hx₀]
    norm_num [x₀]

/-- Repaired improved zero-budget threshold bound: whenever `0 < topKSum k x₀`,
`breakK0 k hk hkn (projTopKSumBall hk hkn 0 x₀) ≤ p`, and `p < k`, both
`((p : ℝ) / ((p : ℝ) - (k : ℝ))) * ((sortedVec x₀)_0 - kthSortedVal k hk hkn x₀)` and the sharper
`-(p / k) * ((sortedVec x₀)_0 - kthSortedVal k hk hkn x₀)` bound
`kthSortedVal k hk hkn (projTopKSumBall hk hkn 0 x₀)` from below (and combine with
`(sortedVec x₀)_{n - 1}` whenever `breakK1 < n`). -/
theorem zero_budget_kthSortedVal_projTopKSumBall_ge_of_breakK0_le {k p : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {x₀ : EuclideanSpace ℝ (Fin n)} (hpos : 0 < topKSum k x₀)
    (hb0 : breakK0 k hk hkn (projTopKSumBall hk hkn 0 x₀) ≤ p) (hpk : p < k) :
    let gap := (sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀
    let xbar := projTopKSumBall hk hkn 0 x₀
    ((p : ℝ) / ((p : ℝ) - (k : ℝ))) * gap ≤ -((p : ℝ) / (k : ℝ)) * gap ∧
      -((p : ℝ) / (k : ℝ)) * gap ≤ kthSortedVal k hk hkn xbar ∧
      (breakK1 k hk hkn xbar < n →
        max (((p : ℝ) / ((p : ℝ) - (k : ℝ))) * gap) ((sortedVec x₀).ofLp ⟨n - 1, by omega⟩) ≤
          kthSortedVal k hk hkn xbar) := by
  dsimp only
  have hgap_nn : 0 ≤ (sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀ := by
    rw [kthSortedVal_def]
    exact sub_nonneg.mpr (antitone_sortedVec x₀ (Fin.le_def.mpr (Nat.zero_le (k - 1))))
  set gap := (sortedVec x₀).ofLp ⟨0, by omega⟩ - kthSortedVal k hk hkn x₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsub_pos : (0 : ℝ) < (k : ℝ) - (p : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hpk)
  have hcoeff1 : (p : ℝ) / ((p : ℝ) - (k : ℝ)) ≤ -((p : ℝ) / (k : ℝ)) := by
    rw [show (p : ℝ) / ((p : ℝ) - (k : ℝ)) = -((p : ℝ) / ((k : ℝ) - (p : ℝ))) by
      rw [← div_neg, neg_sub], neg_le_neg_iff, div_le_div_iff₀ hk_pos hsub_pos]
    nlinarith [sq_nonneg (p : ℝ)]
  have hcoeff2 : -((p : ℝ) / (k : ℝ)) ≤
      -((breakK0 k hk hkn (projTopKSumBall hk hkn 0 x₀) : ℝ) / (k : ℝ)) := by
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb0) hk_pos.le
  have h1 := mul_le_mul_of_nonneg_right hcoeff1 hgap_nn
  have h2 := (mul_le_mul_of_nonneg_right hcoeff2 hgap_nn).trans
    (zero_budget_kthSortedVal_projTopKSumBall_ge_neg_breakK0_div hk hkn hpos)
  refine ⟨h1, h2, fun hbrk ↦ max_le (h1.trans h2) ?_⟩
  exact (le_max_right _ _).trans
    (zero_budget_kthSortedVal_projTopKSumBall_ge_max_of_breakK1_lt hk hkn hpos hbrk)

end PartialSorting

end Papers.arxiv_2310_07224
