module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01586.StationaryOptimum

import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Counterexample to Optimal Stationary Deterministic Policies

Formalizes the three-state, three-action counterexample and non-existence proposition of
Xia–Yu–Glynn (*On the Maximization of Long-Run Reward CVaR for Markov Decision Processes*,
`arXiv:2312.01586v1`), proved under standard Lean axioms:

* Raw transition table `exam2RawP` and reward table `exam2Reward`, together with the proof that
  column `(1, 1)` (1-indexed `(2, 2)`) sums to `9999 / 10000 ≠ 1` (`exam2RawP_sum_1_1`,
  `exam2RawP_sum_1_1_ne_one`) while all remaining eight columns sum to `1`
  (`exam2RawP_sum_eq_one_of_ne`).
* Stochastic completion `exam2MDP` (raising `P(2 | 1, 1)` from `1124 / 10000` to `1125 / 10000`)
  and proof of `IsErgodicMDP exam2MDP` (`isErgodicMDP_exam2MDP`) via strict entrywise positivity,
  `Matrix.IsPrimitive`, and `Matrix.IsIrreducible.isUnichain`.
* Closed-form algebraic stationary distribution for strictly positive `3 × 3` stochastic matrices
  via cofactor minors (`cofactorVec`), avoiding matrix inversion.
* Exact evaluation of the one-randomization mixed policy `exam2MixedPolicy` at `α = 7 / 10`
  (`25276262436772 / 271090888893 > 9323 / 100`) and exhaustive evaluation/bounding over all
  `27` stationary deterministic policies (attaining maximum `1254096493 / 13533297 < 9267 / 100`
  at `exam2BestDetPolicy`), establishing `exists_ergodicMDP_no_optimal_deterministicPolicy`.

## Main declarations

* `Papers.«arxiv-2312.01586».exam2RawP`, `Papers.«arxiv-2312.01586».exam2RawP_sum_eq_one_of_ne`,
  `Papers.«arxiv-2312.01586».exam2RawP_sum_1_1`,
  `Papers.«arxiv-2312.01586».exam2RawP_sum_1_1_ne_one`,
  `Papers.«arxiv-2312.01586».not_isMDPTransitionKernel_exam2RawP`,
  `Papers.«arxiv-2312.01586».exam2Reward`.
* `Papers.«arxiv-2312.01586».exam2MDP`, `Papers.«arxiv-2312.01586».exam2MDP_P_pos`,
  `Papers.«arxiv-2312.01586».isErgodicMDP_exam2MDP`.
* `Papers.«arxiv-2312.01586».exam2MixedPolicy`,
  `Papers.«arxiv-2312.01586».numRandomizations_exam2MixedPolicy`,
  `Papers.«arxiv-2312.01586».stationaryCVaR_exam2MixedPolicy`,
  `Papers.«arxiv-2312.01586».gt_stationaryCVaR_exam2MixedPolicy`.
* `Papers.«arxiv-2312.01586».exam2BestDetPolicy`,
  `Papers.«arxiv-2312.01586».stationaryCVaR_exam2BestDetPolicy`,
  `Papers.«arxiv-2312.01586».stationaryCVaR_deterministic_le`,
  `Papers.«arxiv-2312.01586».stationaryCVaR_deterministic_lt_of_ne`,
  `Papers.«arxiv-2312.01586».stationaryCVaR_deterministic_lt_9267`,
  `Papers.«arxiv-2312.01586».stationaryCVaR_deterministic_lt_mixed`,
  `Papers.«arxiv-2312.01586».not_isMaxOn_deterministicPolicy_exam2`,
  `Papers.«arxiv-2312.01586».exists_ergodicMDP_no_optimal_deterministicPolicy`.

## Source correspondence

* Section 3 (`\label{sec:exi}`): Proposition 1 (`\label{pro:not_exist}`).
* Section 6 (`\label{sec:exp}`): Example 2 (`\label{exam:not_exist}`), Table 1
  (`\label{tab:not_exist}`).

## Formalization notes

In `arXiv:2312.01586v1` (`Max_CVaR_v17.tex`, Section 6, Table 1 `\label{tab:not_exist}`, lines
1482–1484), column `state = 2, action = 2` (0-indexed `(1, 1)`) lists transition probabilities
`0.7012`, `0.1863`, and `0.1124`, whose sum is `0.9999 ≠ 1` (`exam2RawP_sum_1_1`,
`exam2RawP_sum_1_1_ne_one`). Completing `P(3 | 2, 2)` to `0.1125` yields the ergodic MDP
`exam2MDP`; because action `2` in state `2` (`r = 4`) is unused by both `exam2MixedPolicy` and
the optimal deterministic policy `exam2BestDetPolicy`, the exact values of `exam2MixedPolicy`
(`25276262436772 / 271090888893 ≈ 93.2391 > 93.23`, reported rounded to `93.24`) and
`exam2BestDetPolicy` (`1254096493 / 13533297 ≈ 92.6675`) are unaffected, and Proposition 1 holds
rigorously.
-/

public section

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2312_01586

/-! ### Part 1: Raw Table Data, Row-Sum Discrepancy, and Stochastic Completion -/

/-- Raw transition probabilities on `Fin 3` before fixing the unit-sum discrepancy at `(1, 1)`. -/
noncomputable def exam2RawP (s a s' : Fin 3) : ℝ :=
  match s, a, s' with
  | 0, 0, 0 => 4688 / 10000 | 0, 0, 1 =>  741 / 10000 | 0, 0, 2 => 4571 / 10000
  | 0, 1, 0 => 3564 / 10000 | 0, 1, 1 =>  857 / 10000 | 0, 1, 2 => 5579 / 10000
  | 0, 2, 0 => 3991 / 10000 | 0, 2, 1 => 1457 / 10000 | 0, 2, 2 => 4552 / 10000
  | 1, 0, 0 => 1083 / 10000 | 1, 0, 1 => 1839 / 10000 | 1, 0, 2 => 7078 / 10000
  | 1, 1, 0 => 7012 / 10000 | 1, 1, 1 => 1863 / 10000 | 1, 1, 2 => 1124 / 10000
  | 1, 2, 0 => 4370 / 10000 | 1, 2, 1 => 4373 / 10000 | 1, 2, 2 => 1257 / 10000
  | 2, 0, 0 => 5457 / 10000 | 2, 0, 1 => 1834 / 10000 | 2, 0, 2 => 2709 / 10000
  | 2, 1, 0 => 4102 / 10000 | 2, 1, 1 => 4357 / 10000 | 2, 1, 2 => 1541 / 10000
  | 2, 2, 0 => 1460 / 10000 | 2, 2, 1 => 3986 / 10000 | 2, 2, 2 => 4554 / 10000

/-- Definitional equality for `exam2RawP`. -/
lemma exam2RawP_def : exam2RawP = fun s a s' ↦ match s, a, s' with
    | 0, 0, 0 => 4688 / 10000 | 0, 0, 1 =>  741 / 10000 | 0, 0, 2 => 4571 / 10000
    | 0, 1, 0 => 3564 / 10000 | 0, 1, 1 =>  857 / 10000 | 0, 1, 2 => 5579 / 10000
    | 0, 2, 0 => 3991 / 10000 | 0, 2, 1 => 1457 / 10000 | 0, 2, 2 => 4552 / 10000
    | 1, 0, 0 => 1083 / 10000 | 1, 0, 1 => 1839 / 10000 | 1, 0, 2 => 7078 / 10000
    | 1, 1, 0 => 7012 / 10000 | 1, 1, 1 => 1863 / 10000 | 1, 1, 2 => 1124 / 10000
    | 1, 2, 0 => 4370 / 10000 | 1, 2, 1 => 4373 / 10000 | 1, 2, 2 => 1257 / 10000
    | 2, 0, 0 => 5457 / 10000 | 2, 0, 1 => 1834 / 10000 | 2, 0, 2 => 2709 / 10000
    | 2, 1, 0 => 4102 / 10000 | 2, 1, 1 => 4357 / 10000 | 2, 1, 2 => 1541 / 10000
    | 2, 2, 0 => 1460 / 10000 | 2, 2, 1 => 3986 / 10000 | 2, 2, 2 => 4554 / 10000 := by rfl

/-- Pointwise evaluation of `exam2RawP`. -/
@[simp, grind =]
lemma exam2RawP_apply (s a s' : Fin 3) : exam2RawP s a s' = (match s, a, s' with
    | 0, 0, 0 => 4688 / 10000 | 0, 0, 1 =>  741 / 10000 | 0, 0, 2 => 4571 / 10000
    | 0, 1, 0 => 3564 / 10000 | 0, 1, 1 =>  857 / 10000 | 0, 1, 2 => 5579 / 10000
    | 0, 2, 0 => 3991 / 10000 | 0, 2, 1 => 1457 / 10000 | 0, 2, 2 => 4552 / 10000
    | 1, 0, 0 => 1083 / 10000 | 1, 0, 1 => 1839 / 10000 | 1, 0, 2 => 7078 / 10000
    | 1, 1, 0 => 7012 / 10000 | 1, 1, 1 => 1863 / 10000 | 1, 1, 2 => 1124 / 10000
    | 1, 2, 0 => 4370 / 10000 | 1, 2, 1 => 4373 / 10000 | 1, 2, 2 => 1257 / 10000
    | 2, 0, 0 => 5457 / 10000 | 2, 0, 1 => 1834 / 10000 | 2, 0, 2 => 2709 / 10000
    | 2, 1, 0 => 4102 / 10000 | 2, 1, 1 => 4357 / 10000 | 2, 1, 2 => 1541 / 10000
    | 2, 2, 0 => 1460 / 10000 | 2, 2, 1 => 3986 / 10000 | 2, 2, 2 => 4554 / 10000) := by rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

/-- Every column of `exam2RawP` except `(1, 1)` sums to `1`. -/
theorem exam2RawP_sum_eq_one_of_ne (s a : Fin 3) (h : (s, a) ≠ (1, 1)) :
    ∑ s' : Fin 3, exam2RawP s a s' = 1 := by
  rw [Fin.sum_univ_three]
  rcases fin3_cases s with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl
  · norm_num [exam2RawP_apply]
  · norm_num [exam2RawP_apply]
  · norm_num [exam2RawP_apply]
  · norm_num [exam2RawP_apply]
  · exact absurd rfl h
  · norm_num [exam2RawP_apply]
  · norm_num [exam2RawP_apply]
  · norm_num [exam2RawP_apply]
  · norm_num [exam2RawP_apply]

/-- Column `(1, 1)` of `exam2RawP` sums to `9999 / 10000`. -/
theorem exam2RawP_sum_1_1 : ∑ s' : Fin 3, exam2RawP 1 1 s' = 9999 / 10000 := by
  rw [Fin.sum_univ_three]; norm_num [exam2RawP_apply]

/-- Column `(1, 1)` of `exam2RawP` fails to sum to `1`. -/
theorem exam2RawP_sum_1_1_ne_one : ∑ s' : Fin 3, exam2RawP 1 1 s' ≠ 1 := by
  rw [exam2RawP_sum_1_1]; norm_num

/-- `exam2RawP` fails to satisfy `IsMDPTransitionKernel`. -/
theorem not_isMDPTransitionKernel_exam2RawP : ¬ IsMDPTransitionKernel exam2RawP :=
  fun h ↦ exam2RawP_sum_1_1_ne_one (h.sum_eq_one 1 1)

/-- Reward table for the three-state, three-action counterexample MDP. -/
def exam2Reward (s a : Fin 3) : ℝ :=
  match s, a with
  | 0, 0 =>  5 | 0, 1 => 69 | 0, 2 => 13
  | 1, 0 => 94 | 1, 1 =>  4 | 1, 2 => 71
  | 2, 0 => 77 | 2, 1 => 70 | 2, 2 => 39

/-- Definitional equality for `exam2Reward`. -/
lemma exam2Reward_def : exam2Reward = fun s a ↦ match s, a with
    | 0, 0 =>  5 | 0, 1 => 69 | 0, 2 => 13
    | 1, 0 => 94 | 1, 1 =>  4 | 1, 2 => 71
    | 2, 0 => 77 | 2, 1 => 70 | 2, 2 => 39 := by rfl

/-- Pointwise evaluation of `exam2Reward`. -/
@[simp, grind =]
lemma exam2Reward_apply (s a : Fin 3) : exam2Reward s a = (match s, a with
    | 0, 0 =>  5 | 0, 1 => 69 | 0, 2 => 13
    | 1, 0 => 94 | 1, 1 =>  4 | 1, 2 => 71
    | 2, 0 => 77 | 2, 1 => 70 | 2, 2 => 39) := by rfl

private noncomputable def exam2P (s a s' : Fin 3) : ℝ :=
  if s = 1 ∧ a = 1 ∧ s' = 2 then 1125 / 10000 else exam2RawP s a s'

private lemma exam2P_pos (s a s' : Fin 3) : 0 < exam2P s a s' := by
  rcases fin3_cases s with rfl | rfl | rfl <;>
    rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases s' with rfl | rfl | rfl <;>
    norm_num [exam2P, exam2RawP_apply]

private lemma exam2P_sum_eq_one (s a : Fin 3) : ∑ s' : Fin 3, exam2P s a s' = 1 := by
  rw [Fin.sum_univ_three]
  rcases fin3_cases s with rfl | rfl | rfl <;>
    rcases fin3_cases a with rfl | rfl | rfl <;>
    norm_num [exam2P, exam2RawP_apply]

/-- Stochastic completion of the three-state, three-action counterexample MDP on `Fin 3`,
completing `P(2 | 1, 1)` to `1125 / 10000` with all actions admissible at every state. -/
noncomputable def exam2MDP : FiniteAdmMDP (Fin 3) (Fin 3) where
  adm _ := Finset.univ
  adm_nonempty _ := ⟨0, Finset.mem_univ 0⟩
  P := exam2P
  P_nonneg s a _ s' := (exam2P_pos s a s').le
  P_sum_eq_one s a _ := exam2P_sum_eq_one s a
  r := exam2Reward

/-- Every action in `Fin 3` is admissible at every state of `exam2MDP`. -/
@[simp, grind =] lemma exam2MDP_adm (s : Fin 3) : exam2MDP.adm s = Finset.univ := by rfl

/-- Transition probability formula for `exam2MDP`. -/
@[simp, grind =]
lemma exam2MDP_P (s a s' : Fin 3) :
    exam2MDP.P s a s' = if s = 1 ∧ a = 1 ∧ s' = 2 then 1125 / 10000 else exam2RawP s a s' := by
  rfl

/-- Reward formula for `exam2MDP`. -/
@[simp, grind =] lemma exam2MDP_r (s a : Fin 3) : exam2MDP.r s a = exam2Reward s a := by rfl

/-- Extended reward formula for `exam2MDP`. -/
lemma exam2MDP_extReward (s a : Fin 3) : exam2MDP.extReward s a = exam2Reward s a := by
  rw [exam2MDP.extReward_of_mem (by simp), exam2MDP_r]

/-- Every transition probability of `exam2MDP` is strictly positive. -/
theorem exam2MDP_P_pos (s a s' : Fin 3) : 0 < exam2MDP.P s a s' := exam2P_pos s a s'

/-- Every state–action pair belongs to `exam2MDP.admPairs`. -/
@[simp, grind =]
lemma exam2MDP_admPairs : exam2MDP.admPairs = Finset.univ := by ext ⟨s, a⟩; simp

/-- Minimum reward of `exam2MDP` equals `4`. -/
lemma exam2MDP_minReward : exam2MDP.minReward = 4 := by
  rw [exam2MDP.minReward_def]
  refine le_antisymm
    ((Finset.inf'_le (Function.uncurry exam2MDP.r)
      (by simp : (1, 1) ∈ exam2MDP.admPairs)).trans_eq (by norm_num [exam2Reward_apply])) ?_
  refine Finset.le_inf' _ _ fun ⟨s, a⟩ _ ↦ ?_
  rcases fin3_cases s with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;>
    norm_num [exam2Reward_apply]

/-- Maximum reward of `exam2MDP` equals `94`. -/
lemma exam2MDP_maxReward : exam2MDP.maxReward = 94 := by
  rw [exam2MDP.maxReward_def]
  refine le_antisymm (Finset.sup'_le _ _ fun ⟨s, a⟩ _ ↦ ?_)
    (le_trans (by norm_num [exam2Reward_apply])
      (Finset.le_sup' (Function.uncurry exam2MDP.r) (by simp : (1, 0) ∈ exam2MDP.admPairs)))
  rcases fin3_cases s with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;>
    norm_num [exam2Reward_apply]

/-- Reward interval `exam2MDP.rewardInterval` equals `[4, 94]`. -/
@[simp, grind =]
lemma exam2MDP_rewardInterval : exam2MDP.rewardInterval = Set.Icc (4 : ℝ) 94 := by
  rw [exam2MDP.rewardInterval_def, exam2MDP_minReward, exam2MDP_maxReward]

/-! ### Part 2: Ergodicity and Closed-Form `3 × 3` Stationary Distribution -/

private lemma isErgodicMDP_of_pos {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hpos : ∀ s : S, ∀ a ∈ M.adm s, ∀ s' : S, 0 < M.P s a s') :
    IsErgodicMDP M := by
  rw [isErgodicMDP_def]; intro d
  have hStoch := d.isStochasticMatrix_transitionMatrix
  have hMpos (i j : S) : 0 < d.transitionMatrix i j := by
    rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply]
    have hex : ∃ a ∈ M.adm i, 0 < d.act i a := by
      by_contra! hle
      linarith [Finset.sum_eq_zero fun a ha ↦ le_antisymm (hle a ha) (d.nonneg i a),
        d.sum_eq_one i]
    obtain ⟨a₀, ha₀_adm, ha₀_pos⟩ := hex
    have hnn (a : A) : 0 ≤ M.P i a j * d.toMatrix i a := by
      by_cases ha : a ∈ M.adm i
      · exact mul_nonneg (hpos i a ha j).le (by simp [d.nonneg i a])
      · simp [d.zero_of_notMem i a ha]
    exact lt_of_lt_of_le (mul_pos (hpos i a₀ ha₀_adm j) (by simpa using ha₀_pos))
      (Finset.single_le_sum (fun a _ ↦ hnn a) (Finset.mem_univ a₀))
  have hPrim : d.transitionMatrix.IsPrimitive :=
    ⟨fun i j ↦ (hMpos i j).le, 1, zero_lt_one, fun i j ↦ by simpa using hMpos i j⟩
  have hpow : ∀ k : ℕ, 1 ≤ k → ∀ i j : S, 0 < (d.transitionMatrix ^ k) i j := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => intro i j; simpa using hMpos i j
    | succ m _ ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]; obtain ⟨m₀⟩ := ‹Nonempty S›
      exact lt_of_lt_of_le (mul_pos (ih i m₀) (hMpos m₀ j))
        (Finset.single_le_sum (fun c _ ↦ mul_nonneg (ih i c).le (hMpos c j).le)
          (Finset.mem_univ m₀))
  exact ⟨hPrim.isIrreducible.isUnichain hStoch, fun _ x _ ↦ ⟨1, fun k hk ↦ hpow k hk x x⟩⟩

/-- Every stationary randomized policy on `exam2MDP` induces an irreducible, aperiodic (and hence
unichain ergodic) Markov chain. -/
theorem isErgodicMDP_exam2MDP : IsErgodicMDP exam2MDP :=
  isErgodicMDP_of_pos exam2MDP fun s a _ s' ↦ exam2MDP_P_pos s a s'

private lemma transitionMatrix_pos_exam2 (d : StationaryPolicy exam2MDP) (i j : Fin 3) :
    0 < d.transitionMatrix i j := by
  rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply]
  have hex : ∃ a : Fin 3, 0 < d.act i a := by
    by_contra! hle
    linarith [Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) ↦ le_antisymm (hle a) (d.nonneg i a),
      d.sum_univ_eq_one i]
  obtain ⟨a₀, ha₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos (exam2MDP_P_pos i a₀ j) (by simpa using ha₀))
    (Finset.single_le_sum
      (fun a _ ↦ mul_nonneg (exam2MDP_P_pos i a j).le (by simp [d.nonneg i a]))
      (Finset.mem_univ a₀))

private def cofactorVec (M : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3) : ℝ :=
  match s with
  | 0 => M 1 0 * M 2 1 + M 2 0 * M 1 0 + M 2 0 * M 1 2
  | 1 => M 2 0 * M 0 1 + M 0 1 * M 2 1 + M 0 2 * M 2 1
  | 2 => M 0 1 * M 1 2 + M 0 2 * M 1 0 + M 0 2 * M 1 2

private lemma stationary_eq_cofactorVec {M : Matrix (Fin 3) (Fin 3) ℝ} (hU : M.IsUnichain)
    (hpos : ∀ i j : Fin 3, 0 < M i j) (s : Fin 3) :
    hU.stationary s =
      cofactorVec M s / (cofactorVec M 0 + cofactorVec M 1 + cofactorVec M 2) := by
  have hv_pos (i : Fin 3) : 0 < cofactorVec M i := by
    rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [cofactorVec] <;>
      exact add_pos (add_pos (mul_pos (hpos _ _) (hpos _ _)) (mul_pos (hpos _ _) (hpos _ _)))
        (mul_pos (hpos _ _) (hpos _ _))
  let Z := cofactorVec M 0 + cofactorVec M 1 + cofactorVec M 2
  have hsum_pos : 0 < Z := add_pos (add_pos (hv_pos 0) (hv_pos 1)) (hv_pos 2)
  let π : Fin 3 → ℝ := fun i ↦ cofactorVec M i / Z
  have hprob : IsProbDist π := isProbDist_iff.mpr
    ⟨fun i ↦ div_nonneg (hv_pos i).le hsum_pos.le, by
      rw [Fin.sum_univ_three]; dsimp only [π, Z]
      rw [← add_div, ← add_div, div_self hsum_pos.ne']⟩
  have hr (i : Fin 3) : M i 0 + M i 1 + M i 2 = 1 := by
    simpa [Fin.sum_univ_three] using hU.isStochasticMatrix.2 i
  have h00 : M 0 0 = 1 - M 0 1 - M 0 2 := by linarith [hr 0]
  have h11 : M 1 1 = 1 - M 1 0 - M 1 2 := by linarith [hr 1]
  have h22 : M 2 2 = 1 - M 2 0 - M 2 1 := by linarith [hr 2]
  have hvmul (j : Fin 3) : (cofactorVec M ᵥ* M) j = cofactorVec M j := by
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    rcases fin3_cases j with rfl | rfl | rfl <;> dsimp only [cofactorVec]
    · rw [h00]; ring
    · rw [h11]; ring
    · rw [h22]; ring
  have hstat : IsStationaryMeasure M π := by
    rw [isStationaryMeasure_iff]; ext j; have hv := hvmul j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hv ⊢
    dsimp only [π]; rw [← hv]; ring
  exact congrFun (hU.eq_stationary hprob hstat).symm s

/-! ### Part 3: Mixed Policy Evaluation -/

/-- One-randomization stationary policy on `exam2MDP` assigning action `2` at state `0`,
action `0` at state `1`, and `(255 / 10000, 0, 9745 / 10000)` at state `2`. -/
noncomputable def exam2MixedPolicy : StationaryPolicy exam2MDP where
  act s a := match s, a with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 255 / 10000 | 2, 1 => 0 | 2, 2 => 9745 / 10000
  nonneg s a := by
    rcases fin3_cases s with rfl | rfl | rfl <;>
      rcases fin3_cases a with rfl | rfl | rfl <;> norm_num
  zero_of_notMem _ _ ha := absurd (by simp) ha
  sum_eq_one s := by
    rw [exam2MDP_adm, Fin.sum_univ_three]
    rcases fin3_cases s with rfl | rfl | rfl <;> norm_num

/-- Definitional equality for `exam2MixedPolicy.act`. -/
lemma exam2MixedPolicy_act_def : exam2MixedPolicy.act = fun s a ↦ match s, a with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 255 / 10000 | 2, 1 => 0 | 2, 2 => 9745 / 10000 := by rfl

/-- Pointwise evaluation of `exam2MixedPolicy.act`. -/
@[simp, grind =]
lemma exam2MixedPolicy_act (s a : Fin 3) : exam2MixedPolicy.act s a = (match s, a with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 255 / 10000 | 2, 1 => 0 | 2, 2 => 9745 / 10000) := by rfl

/-- The mixed policy `exam2MixedPolicy` uses exactly one randomization across all states. -/
theorem numRandomizations_exam2MixedPolicy :
    numRandomizations exam2MDP exam2MixedPolicy = 1 := by
  rw [numRandomizations_def, Fin.sum_univ_three]
  have h0 : ((exam2MDP.adm 0).filter fun a ↦ 0 < exam2MixedPolicy.act 0 a).card = 1 := by
    rw [congrArg Finset.card (show (exam2MDP.adm 0).filter (0 < exam2MixedPolicy.act 0 ·) = {2} by
      ext a; rcases fin3_cases a with rfl | rfl | rfl <;> simp [exam2MixedPolicy_act])]; simp
  have h1 : ((exam2MDP.adm 1).filter fun a ↦ 0 < exam2MixedPolicy.act 1 a).card = 1 := by
    rw [congrArg Finset.card (show (exam2MDP.adm 1).filter (0 < exam2MixedPolicy.act 1 ·) = {0} by
      ext a; rcases fin3_cases a with rfl | rfl | rfl <;> simp [exam2MixedPolicy_act])]; simp
  have h2 : ((exam2MDP.adm 2).filter fun a ↦ 0 < exam2MixedPolicy.act 2 a).card = 2 := by
    rw [congrArg Finset.card
      (show (exam2MDP.adm 2).filter (0 < exam2MixedPolicy.act 2 ·) = {0, 2} by
        ext a; rcases fin3_cases a with rfl | rfl | rfl <;> simp [exam2MixedPolicy_act])]; decide
  rw [numStateRandomizations_def, numStateRandomizations_def, numStateRandomizations_def,
    h0, h1, h2]

private lemma exam2MixedPolicy_transitionMatrix_eq (i j : Fin 3) :
    exam2MixedPolicy.transitionMatrix i j = (match i, j with
      | 0, 0 => 3991 / 10000 | 0, 1 => 1457 / 10000 | 0, 2 => 4552 / 10000
      | 1, 0 => 1083 / 10000 | 1, 1 => 1839 / 10000 | 1, 2 => 7078 / 10000
      | 2, 0 => 15619235 / 100000000 | 2, 1 => 39311240 / 100000000
      | 2, 2 => 45069525 / 100000000) := by
  rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply, Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    norm_num [StationaryPolicy.toMatrix_apply, exam2MixedPolicy_act, exam2MDP_P, exam2RawP_apply]

private lemma exam2MixedPolicy_stationary_eq :
    let hU := isErgodicMDP_exam2MDP.isUnichain exam2MixedPolicy
    hU.stationary 0 = 3091684541 / 16429750842 ∧
    hU.stationary 1 = 51795693311 / 180727259262 ∧
    hU.stationary 2 = 15820506000 / 30121209877 := by
  have hs (s : Fin 3) := stationary_eq_cofactorVec
    (isErgodicMDP_exam2MDP.isUnichain exam2MixedPolicy)
    (transitionMatrix_pos_exam2 exam2MixedPolicy) s
  simp_rw [cofactorVec, exam2MixedPolicy_transitionMatrix_eq] at hs
  exact ⟨by rw [hs 0]; norm_num, by rw [hs 1]; norm_num, by rw [hs 2]; norm_num⟩

private lemma saddleObj_exam2MixedPolicy (y : ℝ) :
    saddleObj exam2MDP (7 / 10)
        (stationaryOccup exam2MDP isErgodicMDP_exam2MDP exam2MixedPolicy) y =
      y + (10 / 3) * ((3091684541 / 16429750842) * max (13 - y) 0 +
        (51795693311 / 180727259262) * max (94 - y) 0 +
        (403422903 / 30121209877) * max (77 - y) 0 +
        (15417083097 / 30121209877) * max (39 - y) 0) := by
  obtain ⟨hμ0, hμ1, hμ2⟩ := exam2MixedPolicy_stationary_eq
  have hocc := stationaryOccup_mem_occupancyPolytope exam2MDP isErgodicMDP_exam2MDP exam2MixedPolicy
  rw [saddleObj_eq_rockafellarUryasev hocc, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, stationaryOccup_apply, Function.uncurry_apply_pair,
    exam2MDP_extReward, exam2Reward_apply, exam2MixedPolicy_act, hμ0, hμ1, hμ2]
  norm_num; ring

/-- Exact steady-state reward CVaR of `exam2MixedPolicy` at `α = 7 / 10`. -/
theorem stationaryCVaR_exam2MixedPolicy :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) exam2MixedPolicy =
      25276262436772 / 271090888893 := by
  have hα : (7 : ℝ) / 10 ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hocc := stationaryOccup_mem_occupancyPolytope exam2MDP isErgodicMDP_exam2MDP exam2MixedPolicy
  rw [stationaryCVaR_eq_sInf_saddleObj exam2MDP isErgodicMDP_exam2MDP hα exam2MixedPolicy]
  obtain ⟨⟨s₀, a₀⟩, _, hmin, heq⟩ := exists_mem_admPairs_isMinOn_saddleObj exam2MDP hα hocc
  rw [← heq]; refine le_antisymm ?_ ?_
  · have h39 : (39 : ℝ) ∈ exam2MDP.rewardInterval := by rw [exam2MDP_rewardInterval]; norm_num
    exact (hmin h39).trans_eq (by rw [saddleObj_exam2MixedPolicy]; norm_num)
  · rw [saddleObj_exam2MixedPolicy]
    rcases fin3_cases s₀ with rfl | rfl | rfl <;> rcases fin3_cases a₀ with rfl | rfl | rfl <;>
      norm_num [exam2MDP_r, exam2Reward_apply]

/-- Strict lower bound `93.23 < stationaryCVaR` for `exam2MixedPolicy` at `α = 7 / 10`. -/
theorem gt_stationaryCVaR_exam2MixedPolicy :
    (9323 : ℝ) / 100 <
      stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) exam2MixedPolicy := by
  rw [stationaryCVaR_exam2MixedPolicy]; norm_num

/-! ### Part 4: Exhaustive Analysis of All 27 Deterministic Policies & Proposition 1 -/

/-- Best stationary deterministic policy on `exam2MDP`, choosing actions `(1, 0, 2)` across states
`0, 1, 2`. -/
def exam2BestDetPolicy : DeterministicPolicy exam2MDP where
  act s := match s with | 0 => 1 | 1 => 0 | 2 => 2
  mem_adm _ := by simp

/-- Action selected by `exam2BestDetPolicy` at state `s`. -/
@[simp, grind =]
lemma exam2BestDetPolicy_act (s : Fin 3) :
    exam2BestDetPolicy.act s = (match s with | 0 => 1 | 1 => 0 | 2 => 2) := by rfl

private lemma transitionMatrix_deterministic (d : DeterministicPolicy exam2MDP) (i j : Fin 3) :
    d.toStationary.transitionMatrix i j = exam2MDP.P i (d.act i) j := by
  rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply]
  refine (Finset.sum_eq_single (d.act i) (fun a _ ha ↦ ?_)
    (fun hn ↦ absurd (Finset.mem_univ _) hn)).trans (by simp [DeterministicPolicy.toStationary_act])
  simp [DeterministicPolicy.toStationary_act, Ne.symm ha]

private lemma saddleObj_deterministic (d : DeterministicPolicy exam2MDP) (y : ℝ) :
    saddleObj exam2MDP (7 / 10)
        (stationaryOccup exam2MDP isErgodicMDP_exam2MDP d.toStationary) y =
      y + (10 / 3) *
        ((isErgodicMDP_exam2MDP.isUnichain d.toStationary).stationary 0 *
          max (exam2MDP.r 0 (d.act 0) - y) 0 +
        (isErgodicMDP_exam2MDP.isUnichain d.toStationary).stationary 1 *
          max (exam2MDP.r 1 (d.act 1) - y) 0 +
        (isErgodicMDP_exam2MDP.isUnichain d.toStationary).stationary 2 *
          max (exam2MDP.r 2 (d.act 2) - y) 0) := by
  have hocc := stationaryOccup_mem_occupancyPolytope exam2MDP isErgodicMDP_exam2MDP d.toStationary
  rw [saddleObj_eq_rockafellarUryasev hocc, Fintype.sum_prod_type]
  have hterm (s : Fin 3) :
      ∑ a : Fin 3, stationaryOccup exam2MDP isErgodicMDP_exam2MDP d.toStationary (s, a) *
          max (Function.uncurry exam2MDP.extReward (s, a) - y) 0 =
        (isErgodicMDP_exam2MDP.isUnichain d.toStationary).stationary s *
          max (exam2MDP.r s (d.act s) - y) 0 := by
    rw [Finset.sum_eq_single (d.act s)]
    · simp [stationaryOccup_apply, DeterministicPolicy.toStationary_act,
        Function.uncurry_apply_pair]
    · intro a _ ha; simp [stationaryOccup_apply, DeterministicPolicy.toStationary_act, Ne.symm ha]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp_rw [hterm]; rw [Fin.sum_univ_three]; norm_num

private lemma exam2BestDetPolicy_stationary_eq :
    let hU := isErgodicMDP_exam2MDP.isUnichain exam2BestDetPolicy.toStationary
    hU.stationary 0 = 16231898 / 94733079 ∧
    hU.stationary 1 = 1281196 / 4511099 ∧
    hU.stationary 2 = 51596065 / 94733079 := by
  have hs (s : Fin 3) := stationary_eq_cofactorVec
    (isErgodicMDP_exam2MDP.isUnichain exam2BestDetPolicy.toStationary)
    (transitionMatrix_pos_exam2 exam2BestDetPolicy.toStationary) s
  simp_rw [cofactorVec, transitionMatrix_deterministic, exam2BestDetPolicy_act] at hs
  exact ⟨by rw [hs 0]; norm_num [exam2MDP_P, exam2RawP_apply],
    by rw [hs 1]; norm_num [exam2MDP_P, exam2RawP_apply],
    by rw [hs 2]; norm_num [exam2MDP_P, exam2RawP_apply]⟩

private lemma saddleObj_exam2BestDetPolicy (y : ℝ) :
    saddleObj exam2MDP (7 / 10)
        (stationaryOccup exam2MDP isErgodicMDP_exam2MDP exam2BestDetPolicy.toStationary) y =
      y + (10 / 3) * ((16231898 / 94733079) * max (69 - y) 0 +
        (1281196 / 4511099) * max (94 - y) 0 +
        (51596065 / 94733079) * max (39 - y) 0) := by
  obtain ⟨hμ0, hμ1, hμ2⟩ := exam2BestDetPolicy_stationary_eq
  rw [saddleObj_deterministic, hμ0, hμ1, hμ2]
  simp [exam2BestDetPolicy_act, exam2MDP_r, exam2Reward_apply]

/-- Exact steady-state reward CVaR of `exam2BestDetPolicy` at `α = 7 / 10`. -/
theorem stationaryCVaR_exam2BestDetPolicy :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) exam2BestDetPolicy.toStationary =
      1254096493 / 13533297 := by
  have hα : (7 : ℝ) / 10 ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hocc := stationaryOccup_mem_occupancyPolytope exam2MDP isErgodicMDP_exam2MDP
    exam2BestDetPolicy.toStationary
  rw [stationaryCVaR_eq_sInf_saddleObj exam2MDP isErgodicMDP_exam2MDP hα
    exam2BestDetPolicy.toStationary]
  obtain ⟨⟨s₀, a₀⟩, _, hmin, heq⟩ := exists_mem_admPairs_isMinOn_saddleObj exam2MDP hα hocc
  rw [← heq]; refine le_antisymm ?_ ?_
  · have h69 : (69 : ℝ) ∈ exam2MDP.rewardInterval := by rw [exam2MDP_rewardInterval]; norm_num
    exact (hmin h69).trans_eq (by rw [saddleObj_exam2BestDetPolicy]; norm_num)
  · rw [saddleObj_exam2BestDetPolicy]
    rcases fin3_cases s₀ with rfl | rfl | rfl <;> rcases fin3_cases a₀ with rfl | rfl | rfl <;>
      norm_num [exam2MDP_r, exam2Reward_apply]

private lemma saddleObj_deterministic_witness_le (d : DeterministicPolicy exam2MDP)
    {y : ℝ} (hy : y ∈ exam2MDP.rewardInterval) :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary ≤
      saddleObj exam2MDP (7 / 10)
        (stationaryOccup exam2MDP isErgodicMDP_exam2MDP d.toStationary) y := by
  have hα : (7 : ℝ) / 10 ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hocc := stationaryOccup_mem_occupancyPolytope exam2MDP isErgodicMDP_exam2MDP d.toStationary
  rw [stationaryCVaR_eq_sInf_saddleObj exam2MDP isErgodicMDP_exam2MDP hα d.toStationary]
  exact csInf_le (isLeast_saddleObj_rewardInterval exam2MDP hα hocc).bddBelow ⟨y, hy, rfl⟩

private lemma stationaryCVaR_deterministic_lt_of_act1_ne (d : DeterministicPolicy exam2MDP)
    (ha1 : d.act 1 ≠ 0) :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary <
      1254096493 / 13533297 := by
  have h77 : (77 : ℝ) ∈ exam2MDP.rewardInterval := by rw [exam2MDP_rewardInterval]; norm_num
  have hle := saddleObj_deterministic_witness_le d h77
  have hr_le (s : Fin 3) : exam2MDP.r s (d.act s) ≤ 77 := by
    rcases fin3_cases s with rfl | rfl | rfl
    · rcases fin3_cases (d.act 0) with h | h | h <;> rw [h] <;>
        norm_num [exam2MDP_r, exam2Reward_apply]
    · rcases fin3_cases (d.act 1) with h | h | h
      · exact absurd h ha1
      · rw [h]; norm_num [exam2MDP_r, exam2Reward_apply]
      · rw [h]; norm_num [exam2MDP_r, exam2Reward_apply]
    · rcases fin3_cases (d.act 2) with h | h | h <;> rw [h] <;>
        norm_num [exam2MDP_r, exam2Reward_apply]
  have h77_eq : saddleObj exam2MDP (7 / 10)
      (stationaryOccup exam2MDP isErgodicMDP_exam2MDP d.toStationary) 77 = 77 := by
    rw [saddleObj_deterministic, max_eq_right (sub_nonpos.mpr (hr_le 0)),
      max_eq_right (sub_nonpos.mpr (hr_le 1)), max_eq_right (sub_nonpos.mpr (hr_le 2))]
    ring
  linarith [hle.trans_eq h77_eq]

private noncomputable def detSaddleExpr (a0 a1 a2 : Fin 3) (y : ℝ) : ℝ :=
  let v := cofactorVec (Matrix.of fun i j ↦ exam2MDP.P i (![a0, a1, a2] i) j)
  let z := v 0 + v 1 + v 2
  y + (10 / 3) * ((v 0 / z) * max (exam2MDP.r 0 a0 - y) 0 +
    (v 1 / z) * max (exam2MDP.r 1 a1 - y) 0 + (v 2 / z) * max (exam2MDP.r 2 a2 - y) 0)

private lemma stationaryCVaR_deterministic_eval_lt (d : DeterministicPolicy exam2MDP)
    {a0 a1 a2 : Fin 3} (hd0 : d.act 0 = a0) (hd1 : d.act 1 = a1) (hd2 : d.act 2 = a2)
    {y : ℝ} (hy : y ∈ exam2MDP.rewardInterval)
    (hbound : detSaddleExpr a0 a1 a2 y < 1254096493 / 13533297) :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary <
      1254096493 / 13533297 := by
  have hmat : d.toStationary.transitionMatrix =
      Matrix.of fun i j ↦ exam2MDP.P i (![a0, a1, a2] i) j := by
    ext i j; rw [transitionMatrix_deterministic, Matrix.of_apply]
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [hd0, hd1, hd2]
  have hcof : cofactorVec d.toStationary.transitionMatrix =
      cofactorVec (Matrix.of fun i j ↦ exam2MDP.P i (![a0, a1, a2] i) j) :=
    congrArg cofactorVec hmat
  have hs (s : Fin 3) := stationary_eq_cofactorVec
    (isErgodicMDP_exam2MDP.isUnichain d.toStationary) (transitionMatrix_pos_exam2 d.toStationary) s
  refine (saddleObj_deterministic_witness_le d hy).trans_lt ?_
  rw [saddleObj_deterministic, hs 0, hs 1, hs 2, hcof, hd0, hd1, hd2]
  exact hbound

/-- Every stationary deterministic policy on `exam2MDP` other than `exam2BestDetPolicy` has
strictly smaller steady-state CVaR at `α = 7 / 10` than `1254096493 / 13533297`. -/
theorem stationaryCVaR_deterministic_lt_of_ne (d : DeterministicPolicy exam2MDP)
    (hne : d ≠ exam2BestDetPolicy) :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary <
      1254096493 / 13533297 := by
  by_cases ha1 : d.act 1 = 0
  · have h77 : (77 : ℝ) ∈ exam2MDP.rewardInterval := by rw [exam2MDP_rewardInterval]; norm_num
    have h39 : (39 : ℝ) ∈ exam2MDP.rewardInterval := by rw [exam2MDP_rewardInterval]; norm_num
    rcases fin3_cases (d.act 0) with hd0 | hd0 | hd0 <;>
      rcases fin3_cases (d.act 2) with hd2 | hd2 | hd2
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h77 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h77 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h77 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h77 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h77 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
    · exfalso; apply hne; ext s; rcases fin3_cases s with rfl | rfl | rfl <;> simp [hd0, ha1, hd2]
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h77 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h77 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
    · exact stationaryCVaR_deterministic_eval_lt d hd0 ha1 hd2 h39 (by
        norm_num [detSaddleExpr, cofactorVec, exam2MDP_P, exam2RawP_apply,
          exam2MDP_r, exam2Reward_apply])
  · exact stationaryCVaR_deterministic_lt_of_act1_ne d ha1

/-- Exhaustive upper bound over all `27` stationary deterministic policies on `exam2MDP`: every
deterministic policy achieves steady-state CVaR at most `1254096493 / 13533297` (and `< 92.67`). -/
theorem stationaryCVaR_deterministic_le (d : DeterministicPolicy exam2MDP) :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary ≤
      1254096493 / 13533297 := by
  by_cases h : d = exam2BestDetPolicy
  · subst h; exact stationaryCVaR_exam2BestDetPolicy.le
  · exact (stationaryCVaR_deterministic_lt_of_ne d h).le

/-- Strict rational upper bound `< 92.67` over all deterministic policies on `exam2MDP`. -/
theorem stationaryCVaR_deterministic_lt_9267 (d : DeterministicPolicy exam2MDP) :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary < 9267 / 100 :=
  (stationaryCVaR_deterministic_le d).trans_lt (by norm_num)

/-- Every stationary deterministic policy on `exam2MDP` is strictly outperformed at `α = 7 / 10`
by `exam2MixedPolicy`. -/
theorem stationaryCVaR_deterministic_lt_mixed (d : DeterministicPolicy exam2MDP) :
    stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary <
      stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) exam2MixedPolicy := by
  calc stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary
      ≤ 1254096493 / 13533297 := stationaryCVaR_deterministic_le d
    _ < 25276262436772 / 271090888893 := by norm_num
    _ = stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) exam2MixedPolicy :=
      stationaryCVaR_exam2MixedPolicy.symm

/-- No stationary deterministic policy maximizes steady-state CVaR or attains the optimal
long-run CVaR on `exam2MDP` at `α = 7 / 10`. -/
theorem not_isMaxOn_deterministicPolicy_exam2 (d : DeterministicPolicy exam2MDP) :
    ¬ IsMaxOn (stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10)) Set.univ d.toStationary ∧
      ∀ s : Fin 3, longRunCVaR exam2MDP (7 / 10) s d.toStationary.toHistoryPolicy <
        optCVaR exam2MDP (7 / 10) s := by
  have hα : (7 : ℝ) / 10 ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  refine ⟨fun hmax ↦ ?_, fun s ↦ ?_⟩
  · have hle : stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) exam2MixedPolicy ≤
        stationaryCVaR exam2MDP isErgodicMDP_exam2MDP (7 / 10) d.toStationary :=
      hmax (Set.mem_univ exam2MixedPolicy)
    linarith [stationaryCVaR_deterministic_lt_mixed d]
  · rw [longRunCVaR_stationary_eq exam2MDP isErgodicMDP_exam2MDP hα s d.toStationary]
    refine (stationaryCVaR_deterministic_lt_mixed d).trans_le ?_
    rw [← longRunCVaR_stationary_eq exam2MDP isErgodicMDP_exam2MDP hα s exam2MixedPolicy]
    exact longRunCVaR_le_optCVaR exam2MDP ⟨hα.1, hα.2.le⟩ s
      (hasLongRunCVaR_stationary exam2MDP isErgodicMDP_exam2MDP hα exam2MixedPolicy)

/-- Existence of a finite ergodic MDP and probability level `α ∈ (0, 1)` for which no stationary
deterministic policy is optimal for long-run CVaR maximization. -/
theorem exists_ergodicMDP_no_optimal_deterministicPolicy :
    ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nonempty S) (_ : DecidableEq S)
      (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (α : ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ d : DeterministicPolicy M,
        ¬ IsMaxOn (stationaryCVaR M hErg α) Set.univ d.toStationary ∧
        ∀ s : S, longRunCVaR M α s d.toStationary.toHistoryPolicy < optCVaR M α s :=
  ⟨Fin 3, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    exam2MDP, isErgodicMDP_exam2MDP, 7 / 10, by norm_num, not_isMaxOn_deterministicPolicy_exam2⟩

end Papers.arxiv_2312_01586
