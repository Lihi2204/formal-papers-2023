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

public import Papers.arxiv_2312_01586.FutureRewardLP

import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
import PaperLib.Probability.MarkovChain.Unichain
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# University Endowment MDP Example and Table 2 Analysis

Section 6 (`\label{exam:endow}`, Parts 3–4) of Xia–Yu–Glynn (`arXiv:2312.01586v1`), proved under
standard Lean axioms: non-ergodicity of `endowMDP`, Table 2 suboptimality (`135 / 2 < 2421 / 25`)
from `(0, 1)`, unichain completion `endowUnichainOptPolicy` (`2421 / 25` from every state), global
optimality over all `HistoryPolicy endowMDP`, and primal/dual LP2 optimality verification.

## Main declarations

* `Papers.«arxiv-2312.01586».endowMDP`, `Papers.«arxiv-2312.01586».endowReward`,
  `Papers.«arxiv-2312.01586».endowTable2Policy`,
  `Papers.«arxiv-2312.01586».not_isErgodicMDP_endowMDP`,
  `Papers.«arxiv-2312.01586».longRunFutureMeanCVaR_endowTable2_zero_one`.
* `Papers.«arxiv-2312.01586».endowUnichainOptPolicy`,
  `Papers.«arxiv-2312.01586».longRunFutureMeanCVaR_endowUnichainOptPolicy`,
  `Papers.«arxiv-2312.01586».longRunFutureMeanCVaR_endowTable2_zero_zero`,
  `Papers.«arxiv-2312.01586».futureMeanCVaRUpper_endowMDP_le`,
  `Papers.«arxiv-2312.01586».optFutureMeanCVaR_endowMDP`.
* `Papers.«arxiv-2312.01586».isFutureDualLP2Optimal_endowOptOccup`,
  `Papers.«arxiv-2312.01586».isFuturePrimalLP2Optimal_endow`.

## Formalization notes

In `arXiv:2312.01586v1` (Section 6, Table 2), `endowMDP` is not ergodic and Table 2 prescribes
`0.5` in transient states `(0, 0.5)` and `(1, 0.5)`, creating a closed class with objective
`135 / 2 = 67.5 < 96.84 = 2421 / 25` from `(0, 0.5)`. Modifying only those two states gives
`endowUnichainOptPolicy`, globally optimal (`2421 / 25`) from every initial state.
-/

public section

namespace Papers.arxiv_2312_01586

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

/-! ### Part 3: University Endowment MDP (`\label{exam:endow}`) & Table 2 Analysis -/

private lemma finCVaR_eq_of_point_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) (ω₀ : Ω)
    (hle : ∀ ω : Ω, p ω = 0 ∨ Z ω ≤ Z ω₀) (hmass : 1 - α ≤ p ω₀) : finCVaR p α Z = Z ω₀ := by
  rw [finCVaR_eq_sInf_rockafellarUryasev hp hα]; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine IsLeast.csInf_eq ⟨⟨Z ω₀, by
    dsimp only; rw [sum_eq_zero fun ω _ ↦ ?_, mul_zero, add_zero]
    rcases hle ω with h0 | hZ <;> [rw [h0, zero_mul]; rw [max_eq_right (sub_nonpos.mpr hZ),
      mul_zero]]⟩, fun _ ⟨y, hy⟩ ↦ hy ▸ ?_⟩
  by_cases hy0 : Z ω₀ ≤ y
  · linarith [mul_nonneg (inv_nonneg.mpr h1α.le)
      (Finset.sum_nonneg (s := Finset.univ) fun ω _ ↦
        mul_nonneg (hp.nonneg ω) (le_max_right (Z ω - y) 0))]
  · have hterm := (max_eq_left (by linarith : 0 ≤ Z ω₀ - y)) ▸ single_le_sum
      (f := fun ω ↦ p ω * max (Z ω - y) 0) (fun ω _ ↦ mul_nonneg (hp.nonneg ω) (le_max_right _ _))
      (mem_univ ω₀)
    have hdiv : Z ω₀ - y ≤ (1 - α)⁻¹ * ∑ ω : Ω, p ω * max (Z ω - y) 0 := by
      rw [← inv_mul_cancel_left₀ h1α.ne' (Z ω₀ - y)]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmass (by linarith)).trans hterm)
        (inv_nonneg.mpr h1α.le)
    linarith

/-- State `(x, ω)`: market `x : Fin 2` (`0` bear, `1` bull) and stock index `ω : Fin 3`. -/
abbrev EndowState := Fin 2 × Fin 3

/-- Portfolio stock allocation index `Fin 3` (`0 ↦ 0.2`, `1 ↦ 0.5`, `2 ↦ 0.8`). -/
abbrev EndowAction := Fin 3

/-- Portfolio stock proportion represented by index `a : Fin 3`. -/
noncomputable def allocVal (a : EndowAction) : ℝ := match a with | 0 => 1/5 | 1 => 1/2 | 2 => 4/5
lemma allocVal_def : allocVal = fun a ↦ match a with | 0 => 1/5 | 1 => 1/2 | 2 => 4/5 := by rfl
@[simp, grind =] lemma allocVal_apply (a : EndowAction) :
    allocVal a = (match a with | 0 => 1/5 | 1 => 1/2 | 2 => 4/5) := by rfl

/-- Economic environment transition probabilities `P(x' | x)`. -/
noncomputable def marketP (x x' : Fin 2) : ℝ := match x, x' with
  | 0, 0 => 4 / 5 | 0, 1 => 1 / 5 | 1, 0 => 3 / 10 | 1, 1 => 7 / 10
lemma marketP_def : marketP = fun x x' ↦ match x, x' with
    | 0, 0 => 4 / 5 | 0, 1 => 1 / 5 | 1, 0 => 3 / 10 | 1, 1 => 7 / 10 := by rfl
@[simp, grind =] lemma marketP_apply (x x' : Fin 2) : marketP x x' = (match x, x' with
    | 0, 0 => 4 / 5 | 0, 1 => 1 / 5 | 1, 0 => 3 / 10 | 1, 1 => 7 / 10) := by rfl

/-- Six-state university endowment MDP (`\label{exam:endow}`). -/
noncomputable def endowMDP : FiniteAdmMDP EndowState EndowAction where
  adm _ := Finset.univ
  adm_nonempty _ := ⟨0, mem_univ 0⟩
  P s a s' := if s'.2 = a then marketP s.1 s'.1 else 0
  P_nonneg s _ _ s' := by
    rcases s with ⟨x, _⟩; rcases s' with ⟨x', _⟩
    fin_cases x <;> fin_cases x' <;> split_ifs <;> norm_num [marketP_apply]
  P_sum_eq_one s a _ := by
    rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]
    rcases s with ⟨x, _⟩; fin_cases x <;> fin_cases a <;> norm_num [marketP_apply]
  r _ _ := 0
@[simp, grind =] lemma endowMDP_adm (s : EndowState) : endowMDP.adm s = Finset.univ := by rfl
@[simp, grind =] lemma endowMDP_P (s : EndowState) (a : EndowAction) (s' : EndowState) :
    endowMDP.P s a s' = if s'.2 = a then marketP s.1 s'.1 else 0 := by rfl
@[simp, grind =] lemma endowMDP_admPairs : endowMDP.admPairs = Finset.univ := by ext ⟨s, a⟩; simp
lemma endowMDP_extKernel (s : EndowState) (a : EndowAction) (s' : EndowState) :
    endowMDP.extKernel s a s' = if s'.2 = a then marketP s.1 s'.1 else 0 := by
  rw [endowMDP.extKernel_of_mem (endowMDP_adm s ▸ Finset.mem_univ a), endowMDP_P]

private lemma endowMDP_sum_P (s : EndowState) (a : EndowAction) (f : EndowState → ℝ) :
    ∑ s' : EndowState, endowMDP.P s a s' * f s' =
      marketP s.1 0 * f (0, a) + marketP s.1 1 * f (1, a) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_two, Fin.sum_univ_three, endowMDP_P]
  fin_cases a <;> simp

/-- Future-state-dependent one-step portfolio reward `\tilde r(s, a, s')` (in millions). -/
noncomputable def endowReward (s : EndowState) (a : EndowAction) (s' : EndowState) : ℝ :=
  1000 * ((1 - allocVal a) * (1 / 50) + allocVal a * (if s'.1 = 0 then -(1 / 20) else 1 / 10) -
    (1 / 200) * |allocVal a - allocVal s.2|)
lemma endowReward_def : endowReward = fun s a s' ↦ 1000 * ((1 - allocVal a) * (1 / 50) +
    allocVal a * (if s'.1 = 0 then -(1 / 20) else 1 / 10) -
    (1 / 200) * |allocVal a - allocVal s.2|) := by rfl
@[simp, grind =] lemma endowReward_apply (s : EndowState) (a : EndowAction) (s' : EndowState) :
    endowReward s a s' = 1000 * ((1 - allocVal a) * (1 / 50) +
      allocVal a * (if s'.1 = 0 then -(1 / 20) else 1 / 10) -
      (1 / 200) * |allocVal a - allocVal s.2|) := by rfl

lemma endowReward_le_84 (s : EndowState) (a : EndowAction) (s' : EndowState) :
    endowReward s a s' ≤ 84 := by
  rcases s with ⟨_, ω⟩; rcases s' with ⟨x', _⟩
  fin_cases ω <;> fin_cases a <;> fin_cases x' <;> norm_num [endowReward_apply, allocVal_apply]

/-- Policy reported in Table 2 (`\label{tab:opti_expm2}`): deterministic `(0, 1, 0, 2, 1, 2)`. -/
def endowTable2Policy : StationaryPolicy endowMDP where
  act s a := match s, a with
    | (0, 0), 0 => 1 | (0, 1), 1 => 1 | (0, 2), 0 => 1
    | (1, 0), 2 => 1 | (1, 1), 1 => 1 | (1, 2), 2 => 1 | _, _ => 0
  nonneg s a := by rcases s with ⟨x, ω⟩; fin_cases x <;> fin_cases ω <;> fin_cases a <;> norm_num
  zero_of_notMem s a ha := absurd (endowMDP_adm s ▸ Finset.mem_univ a) ha
  sum_eq_one s := by
    rw [endowMDP_adm, Fin.sum_univ_three]; rcases s with ⟨x, ω⟩
    fin_cases x <;> fin_cases ω <;> norm_num
@[simp, grind =] lemma endowTable2Policy_act (s : EndowState) (a : EndowAction) :
    endowTable2Policy.act s a = (match s, a with
      | (0, 0), 0 => 1 | (0, 1), 1 => 1 | (0, 2), 0 => 1
      | (1, 0), 2 => 1 | (1, 1), 1 => 1 | (1, 2), 2 => 1 | _, _ => 0) := by rfl

private lemma endowTable2_pow_block (n : ℕ) {s s' : EndowState} (h : (s.2 = 1) ≠ (s'.2 = 1)) :
    (endowTable2Policy.transitionMatrix ^ n) s s' = 0 := by
  have hM (u v : EndowState) (huv : (u.2 = 1) ≠ (v.2 = 1)) :
      endowTable2Policy.transitionMatrix u v = 0 := by
    rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply, Fin.sum_univ_three]
    rcases u with ⟨x, ω⟩; rcases v with ⟨_, ω'⟩
    fin_cases x <;> fin_cases ω <;> fin_cases ω' <;> simp_all [StationaryPolicy.toMatrix_apply]
  induction n generalizing s with
  | zero => by_cases heq : s = s' <;> [exact absurd (congrArg (·.2 = 1) heq) h; simp [heq]]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]; refine sum_eq_zero fun u _ ↦ ?_
    by_cases hu : (s.2 = 1) ≠ (u.2 = 1)
    · rw [hM s u hu, zero_mul]
    · rw [ih (by tauto), mul_zero]

/-- **Formalization discrepancy witness**: `endowMDP` fails `IsErgodicMDP` because
`endowTable2Policy` has two disjoint closed communicating classes `{(0, 1), (1, 1)}` and
`{s | s.2 ≠ 1}`. -/
theorem not_isErgodicMDP_endowMDP : ¬ IsErgodicMDP endowMDP := by
  rw [isErgodicMDP_def]; intro h
  obtain ⟨y, hy⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos
    endowTable2Policy.isStochasticMatrix_transitionMatrix).mp (h endowTable2Policy).1
  by_cases hy1 : y.2 = 1
  · obtain ⟨n, _⟩ := hy (0, 0)
    linarith [endowTable2_pow_block n (s := (0, 0)) (s' := y) (by simp [hy1])]
  · obtain ⟨n, _⟩ := hy (0, 1)
    linarith [endowTable2_pow_block n (s := (0, 1)) (s' := y) (by simp [hy1])]
private noncomputable def table2Prob (t : ℕ) (x : Fin 2) : ℝ :=
  if x = 0 then 3 / 5 + (2 / 5) * (1 / 2 : ℝ) ^ t else 2 / 5 - (2 / 5) * (1 / 2 : ℝ) ^ t
private lemma stepDist_endowTable2_zero_one (t : ℕ) (s : EndowState) (a : EndowAction) :
    stepDist endowMDP (0, 1) endowTable2Policy.toHistoryPolicy t (s, a) =
      if s.2 = 1 ∧ a = 1 then table2Prob t s.1 else 0 := by
  induction t generalizing s a with
  | zero =>
    rw [stepDist_zero, endowTable2Policy.toHistoryPolicy_act]; rcases s with ⟨x, ω⟩
    fin_cases x <;> fin_cases ω <;> fin_cases a <;> norm_num [table2Prob]
  | succ t ih =>
    rw [← endowTable2Policy.toMarkovPolicy_toHistoryPolicy, stepDist_succ_of_markov,
      endowTable2Policy.toMarkovPolicy_toHistoryPolicy, stepDist_fst_succ,
      endowTable2Policy.toMarkovPolicy_act]
    have hsum : ∑ p : EndowState × EndowAction, stepDist endowMDP (0, 1)
        endowTable2Policy.toHistoryPolicy t p * endowMDP.extKernel p.1 p.2 s =
        if s.2 = 1 then table2Prob (t + 1) s.1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun x ↦ ∑ b, _), ih, endowMDP_extKernel,
        Fin.sum_univ_three, Fin.sum_univ_two]
      rcases s with ⟨x, ω⟩; fin_cases x <;> fin_cases ω <;>
        simp [table2Prob, marketP_apply, pow_succ] <;> ring
    rw [hsum]; rcases s with ⟨x, ω⟩; fin_cases x <;> fin_cases ω <;> fin_cases a <;> simp
/-- Starting from `(0, 1)`, Table 2 has constant step CVaR `60`, mean `15 - 30 / 2^(t+1)`,
and limiting objective `135 / 2 = 67.5 < 2421 / 25`. -/
theorem longRunFutureMeanCVaR_endowTable2_zero_one :
    (∀ t : ℕ, futureCVaRStep endowMDP endowReward (9 / 10) (0, 1)
        endowTable2Policy.toHistoryPolicy t = 60) ∧
      (∀ t : ℕ, futureMeanStep endowMDP endowReward (0, 1)
        endowTable2Policy.toHistoryPolicy t = 15 - 30 * (1 / 2 : ℝ) ^ (t + 1)) ∧
      Tendsto (cesaroFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) (0, 1)
        endowTable2Policy.toHistoryPolicy) atTop (𝓝 (135 / 2)) ∧
      longRunFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) (0, 1)
        endowTable2Policy.toHistoryPolicy = 135 / 2 ∧
      longRunFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) (0, 1)
        endowTable2Policy.toHistoryPolicy < 2421 / 25 := by
  have hcvar (t : ℕ) : futureCVaRStep endowMDP endowReward (9 / 10) (0, 1)
      endowTable2Policy.toHistoryPolicy t = 60 := by
    rw [futureCVaRStep_def]; refine (finCVaR_eq_of_point_ge (isProbDist_stepTripleDist endowMDP
      (0, 1) endowTable2Policy.toHistoryPolicy t) (by norm_num) _ (((0, 1), 1), (1, 1))
      (fun ⟨⟨⟨_, qω⟩, qa⟩, ⟨rx, _⟩⟩ ↦ ?_) ?_).trans
        (by norm_num [endowReward_apply, allocVal_apply])
    · by_cases hq : qω = 1 ∧ qa = 1
      · right; fin_cases rx <;> norm_num [hq.1, hq.2, endowReward_apply, allocVal_apply]
      · left; simp [stepTripleDist_apply, stepDist_endowTable2_zero_one, hq]
    · rw [stepTripleDist_apply, stepDist_endowTable2_zero_one, endowMDP_extKernel]
      simp only [true_and, ↓reduceIte, marketP_apply, table2Prob]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t]
  have hmean (t : ℕ) : futureMeanStep endowMDP endowReward (0, 1)
      endowTable2Policy.toHistoryPolicy t = 15 - 30 * (1 / 2 : ℝ) ^ (t + 1) := by
    rw [futureMeanStep_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (f := fun x ↦ ∑ a, _), Fintype.sum_prod_type (f := fun s' ↦ _),
      stepTripleDist_apply, stepDist_endowTable2_zero_one, endowMDP_extKernel, Fin.sum_univ_three,
      Fin.sum_univ_two]
    norm_num [endowReward_apply, allocVal_apply, marketP_apply, table2Prob, pow_succ]; ring
  have htend : Tendsto (cesaroFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) (0, 1)
      endowTable2Policy.toHistoryPolicy) atTop (𝓝 (135 / 2)) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun t ↦ futureCVaRStep endowMDP endowReward (9 / 10) (0, 1)
        endowTable2Policy.toHistoryPolicy t + (1 / 2 : ℝ) * futureMeanStep endowMDP endowReward
          (0, 1) endowTable2Policy.toHistoryPolicy t) atTop (𝓝 (135 / 2)) := by
      simp_rw [hcvar, hmean]
      rw [show (fun t : ℕ ↦ (60 : ℝ) + 1 / 2 * (15 - 30 * (1 / 2 : ℝ) ^ (t + 1))) =
          fun t ↦ 135 / 2 - 15 * ((fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ∘ (· + 1)) t from funext fun t ↦ by
        simp only [Function.comp_apply]; ring]
      simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (135 / 2 : ℝ))).sub
        (hpow.const_mul 15)
    exact hlim.cesaro.congr fun N ↦ by rw [cesaroFutureMeanCVaR_def, one_div (N : ℝ)]
  have hlr : longRunFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) (0, 1)
      endowTable2Policy.toHistoryPolicy = 135 / 2 := by
    rw [longRunFutureMeanCVaR_def, futureMeanCVaRLower_def]; exact htend.liminf_eq
  exact ⟨hcvar, hmean, htend, hlr, by rw [hlr]; norm_num⟩
/-! ### Part 4: Unichain Completion, Global Optimality, and Dual LP2 Verification -/
/-- Unichain completion of Table 2, modifying only `(0, 1) ↦ 0` and `(1, 1) ↦ 2`
(`0` when `s.1 = 0`, `2` when `s.1 = 1`). -/
def endowUnichainOptPolicy : StationaryPolicy endowMDP where
  act s a := if s.1 = 0 then (if a = 0 then 1 else 0) else (if a = 2 then 1 else 0)
  nonneg s a := by rcases s with ⟨x, _⟩; fin_cases x <;> fin_cases a <;> norm_num
  zero_of_notMem s a ha := absurd (endowMDP_adm s ▸ Finset.mem_univ a) ha
  sum_eq_one s := by
    rw [endowMDP_adm, Fin.sum_univ_three]; rcases s with ⟨x, _⟩; fin_cases x <;> simp
@[simp, grind =] lemma endowUnichainOptPolicy_act (s : EndowState) (a : EndowAction) :
    endowUnichainOptPolicy.act s a =
      (if s.1 = 0 then (if a = 0 then 1 else 0) else (if a = 2 then 1 else 0)) := by rfl
private lemma endowUnichainOptPolicy_transitionMatrix_apply (s s' : EndowState) :
    endowUnichainOptPolicy.transitionMatrix s s' =
      if s'.2 = (if s.1 = 0 then 0 else 2) then marketP s.1 s'.1 else 0 := by
  rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply, Fin.sum_univ_three]
  rcases s with ⟨x, _⟩; rcases s' with ⟨_, ω'⟩
  fin_cases x <;> fin_cases ω' <;> simp [StationaryPolicy.toMatrix_apply]
private lemma endowUnichainOptPolicy_pow_two_pos (s s' : EndowState) (hs' : s'.2 ≠ 1) :
    0 < (endowUnichainOptPolicy.transitionMatrix ^ 2) s s' := by
  rw [pow_two, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_two, endowUnichainOptPolicy_transitionMatrix_apply]
  rcases s with ⟨x, _⟩; rcases s' with ⟨x', ω'⟩
  fin_cases x <;> fin_cases x' <;> fin_cases ω' <;> first | exact absurd rfl hs' |
    norm_num [marketP_apply]
/-- `endowUnichainOptPolicy` induces a unichain Markov chain on `EndowState`. -/
theorem isUnichain_endowUnichainOptPolicy : endowUnichainOptPolicy.transitionMatrix.IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos
    endowUnichainOptPolicy.isStochasticMatrix_transitionMatrix]
  exact ⟨(0, 0), fun s ↦ ⟨2, endowUnichainOptPolicy_pow_two_pos s (0, 0) (by decide)⟩⟩
/-- Unique stationary distribution `(12/25, 0, 3/25, 3/25, 0, 7/25)` of
`endowUnichainOptPolicy`. -/
noncomputable def endowOptStationary (s : EndowState) : ℝ := match s with
  | (0, 0) => 12 / 25 | (0, 1) => 0 | (0, 2) => 3 / 25
  | (1, 0) => 3 / 25  | (1, 1) => 0 | (1, 2) => 7 / 25
@[simp, grind =] lemma endowOptStationary_apply (s : EndowState) :
    endowOptStationary s = (match s with
      | (0, 0) => 12 / 25 | (0, 1) => 0 | (0, 2) => 3 / 25
      | (1, 0) => 3 / 25  | (1, 1) => 0 | (1, 2) => 7 / 25) := by rfl
/-- Optimal state–action occupancy vector induced by `endowUnichainOptPolicy`. -/
noncomputable def endowOptOccup (p : EndowState × EndowAction) : ℝ :=
  endowOptStationary p.1 * endowUnichainOptPolicy.act p.1 p.2
@[simp, grind =] lemma endowOptOccup_apply (p : EndowState × EndowAction) :
    endowOptOccup p = endowOptStationary p.1 * endowUnichainOptPolicy.act p.1 p.2 := by rfl
private lemma stationary_endowUnichainOptPolicy :
    isUnichain_endowUnichainOptPolicy.stationary = endowOptStationary := by
  symm; refine isUnichain_endowUnichainOptPolicy.eq_stationary (isProbDist_iff.mpr
    ⟨fun ⟨x, ω⟩ ↦ by fin_cases x <;> fin_cases ω <;> norm_num, by
      rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]; norm_num⟩) ?_
  rw [isStationaryMeasure_iff]; ext ⟨x, ω⟩; rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_three, Fin.sum_univ_two, endowUnichainOptPolicy_transitionMatrix_apply]
  fin_cases x <;> fin_cases ω <;> norm_num [marketP_apply]
private lemma aperiodic_endowUnichainOptPolicy (x : EndowState)
    (hx : x ∈ isUnichain_endowUnichainOptPolicy.uniqueClosedClass) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (endowUnichainOptPolicy.transitionMatrix ^ k) x x := by
  have hx_ne : x.2 ≠ 1 := fun h1 ↦ by
    have hpos :=
      (isUnichain_endowUnichainOptPolicy.stationary_pos_iff_mem_uniqueClosedClass x).mpr hx
    rw [stationary_endowUnichainOptPolicy] at hpos; rcases x with ⟨x₀, xω⟩
    fin_cases x₀ <;> simp_all
  refine ⟨2, fun k hk ↦ ?_⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add, Matrix.mul_apply]
  have hst := endowUnichainOptPolicy.isStochasticMatrix_transitionMatrix.pow m
  obtain ⟨u, hu⟩ : ∃ u, 0 < (endowUnichainOptPolicy.transitionMatrix ^ m) x u := by
    by_contra! hle
    have h0 : ∑ u : EndowState, (endowUnichainOptPolicy.transitionMatrix ^ m) x u = 0 :=
      sum_eq_zero fun u _ ↦ le_antisymm (hle u) (hst.nonneg x u)
    linarith [hst.row_sum x]
  exact lt_of_lt_of_le (mul_pos hu (endowUnichainOptPolicy_pow_two_pos u x hx_ne))
    (single_le_sum (fun v _ ↦ mul_nonneg (hst.nonneg x v)
      ((endowUnichainOptPolicy.isStochasticMatrix_transitionMatrix.pow 2).nonneg v x)) (mem_univ u))
private lemma tendsto_stepDist_of_isUnichain_aperiodic {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] (M : FiniteAdmMDP S A) (d : StationaryPolicy M)
    (hU : d.transitionMatrix.IsUnichain)
    (hAp : ∀ x ∈ hU.uniqueClosedClass, ∃ N, ∀ k, N ≤ k → 0 < (d.transitionMatrix ^ k) x x)
    (s i : S) (a : A) :
    Tendsto (fun t : ℕ ↦ stepDist M s d.toHistoryPolicy t (i, a)) atTop
      (𝓝 (hU.stationary i * d.act i a)) := by
  classical let ν : S → ℝ := Pi.single s 1
  have hfac (t : ℕ) (k : S) (b : A) : stepDist M s d.toHistoryPolicy t (k, b) =
      (∑ c : A, stepDist M s d.toHistoryPolicy t (k, c)) * d.act k b := by
    cases t with
    | zero => by_cases hk : k = s <;> simp [stepDist_zero, hk, d.sum_univ_eq_one]
    | succ m =>
      rw [← d.toMarkovPolicy_toHistoryPolicy]
      simpa using stepDist_succ_of_markov M s d.toMarkovPolicy m k b
  have hstate (t : ℕ) (j : S) :
      ∑ b : A, stepDist M s d.toHistoryPolicy t (j, b) = (ν ᵥ* d.transitionMatrix ^ t) j := by
    induction t generalizing j with
    | zero => by_cases hj : j = s <;> simp [stepDist_zero, ν, hj, d.sum_univ_eq_one]
    | succ t ih =>
      rw [stepDist_fst_succ, pow_succ, ← Matrix.vecMul_vecMul, Fintype.sum_prod_type]
      simp_rw [Matrix.vecMul, dotProduct]; refine sum_congr rfl fun k _ ↦ ?_
      rw [← ih k, d.transitionMatrix_eq_extKernel, mdpPolicyTransitionMatrix_apply, mul_sum]
      exact sum_congr rfl fun b _ ↦ by rw [hfac t k b, d.toMatrix_apply]; ring
  simp_rw [fun t ↦ (hfac t i a).trans (congrArg (· * d.act i a) (hstate t i))]
  exact (hU.tendsto_vecMul_pow_of_isAperiodic_on_closedClass hAp (isProbDist_pi_single s) i).mul
    tendsto_const_nhds
private lemma isProbDist_endowOptOccup : IsProbDist endowOptOccup := by
  refine isProbDist_iff.mpr ⟨fun ⟨⟨x, ω⟩, a⟩ ↦ mul_nonneg (by
    fin_cases x <;> fin_cases ω <;> norm_num) (endowUnichainOptPolicy.nonneg _ a), ?_⟩
  rw [Fintype.sum_prod_type]; simp_rw [endowOptOccup_apply, ← mul_sum,
    endowUnichainOptPolicy.sum_univ_eq_one, mul_one, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two]; norm_num
private lemma endowOptTriple_eval : IsProbDist (tripleOf endowMDP endowOptOccup) ∧
      finCVaR (tripleOf endowMDP endowOptOccup) (9 / 10)
        (fun q ↦ endowReward q.1.1 q.1.2 q.2) = 84 ∧
      (∑ q : (EndowState × EndowAction) × EndowState,
        tripleOf endowMDP endowOptOccup q * endowReward q.1.1 q.1.2 q.2) = 642 / 25 := by
  have hprob := isProbDist_triple endowMDP isProbDist_endowOptOccup
  have h84 : endowReward (1, 2) 2 (1, 2) = 84 := by norm_num [endowReward_apply, allocVal_apply]
  refine ⟨hprob, (finCVaR_eq_of_point_ge hprob (by norm_num) _ (((1, 2), 2), (1, 2))
    (fun q ↦ Or.inr (h84 ▸ endowReward_le_84 q.1.1 q.1.2 q.2)) (by
      norm_num [tripleOf_apply, endowOptOccup_apply, endowMDP_extKernel, marketP_apply])).trans
        h84, by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (f := fun x ↦ ∑ a, _), Fintype.sum_prod_type (f := fun s' ↦ _),
      tripleOf_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num [endowMDP_extKernel, endowReward_apply, allocVal_apply, marketP_apply]⟩

/-- From EVERY initial state `s`, `endowUnichainOptPolicy` converges to `2421 / 25 = 96.84`. -/
theorem longRunFutureMeanCVaR_endowUnichainOptPolicy :
    HasLongRunFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2)
      endowUnichainOptPolicy.toHistoryPolicy ∧
      ∀ s : EndowState, Tendsto (cesaroFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) s
          endowUnichainOptPolicy.toHistoryPolicy) atTop (𝓝 (2421 / 25)) ∧
        longRunFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) s
          endowUnichainOptPolicy.toHistoryPolicy = 2421 / 25 := by
  obtain ⟨hprob, hcvar, hmean⟩ := endowOptTriple_eval
  have htend_s (s : EndowState) : Tendsto (cesaroFutureMeanCVaR endowMDP endowReward (9 / 10)
      (1 / 2) s endowUnichainOptPolicy.toHistoryPolicy) atTop (𝓝 (2421 / 25)) := by
    have ht := tendsto_cesaroFutureMeanCVaR_of_stepDist endowMDP endowReward
      (by norm_num : (9 : ℝ) / 10 ∈ Set.Ico 0 1) (1 / 2) s endowUnichainOptPolicy.toHistoryPolicy
      hprob fun i a ↦ by
        have hi := tendsto_stepDist_of_isUnichain_aperiodic endowMDP endowUnichainOptPolicy
          isUnichain_endowUnichainOptPolicy aperiodic_endowUnichainOptPolicy s i a
        rw [stationary_endowUnichainOptPolicy] at hi; simpa [endowOptOccup_apply] using hi
    dsimp only at ht
    rwa [hcvar, hmean, show (84 + (1 / 2 : ℝ) * (642 / 25) : ℝ) = 2421 / 25 by norm_num] at ht
  exact ⟨(hasLongRunFutureMeanCVaR_iff _ _ _ _ _).mpr fun s ↦ by
      rw [futureMeanCVaRUpper_def, futureMeanCVaRLower_def, (htend_s s).limsup_eq,
        (htend_s s).liminf_eq],
    fun s ↦ ⟨htend_s s, by
      rw [longRunFutureMeanCVaR_def, futureMeanCVaRLower_def]; exact (htend_s s).liminf_eq⟩⟩

/-- Starting from `(0, 0)` (in `{s | s.2 ≠ 1}`), Table 2 attains `2421 / 25`. -/
theorem longRunFutureMeanCVaR_endowTable2_zero_zero :
    longRunFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) (0, 0)
      endowTable2Policy.toHistoryPolicy = 2421 / 25 := by
  have hdist (t : ℕ) (p : EndowState × EndowAction) :
      stepDist endowMDP (0, 0) endowTable2Policy.toHistoryPolicy t p =
        stepDist endowMDP (0, 0) endowUnichainOptPolicy.toHistoryPolicy t p ∧
      (p.2 = 1 → stepDist endowMDP (0, 0) endowUnichainOptPolicy.toHistoryPolicy t p = 0) := by
    induction t generalizing p with
    | zero =>
      rcases p with ⟨⟨x, ω⟩, a⟩
      rw [stepDist_zero, stepDist_zero, endowTable2Policy.toHistoryPolicy_act,
        endowUnichainOptPolicy.toHistoryPolicy_act]
      fin_cases x <;> fin_cases ω <;> fin_cases a <;> simp
    | succ t ih =>
      rcases p with ⟨⟨x, ω⟩, a⟩
      rw [← endowTable2Policy.toMarkovPolicy_toHistoryPolicy, stepDist_succ_of_markov,
        endowTable2Policy.toMarkovPolicy_toHistoryPolicy,
        ← endowUnichainOptPolicy.toMarkovPolicy_toHistoryPolicy, stepDist_succ_of_markov,
        endowUnichainOptPolicy.toMarkovPolicy_toHistoryPolicy, stepDist_fst_succ, stepDist_fst_succ,
        endowTable2Policy.toMarkovPolicy_act, endowUnichainOptPolicy.toMarkovPolicy_act,
        sum_congr rfl fun q _ ↦ by rw [(ih q).1]]
      by_cases hω : ω = 1
      · have hz : ∑ q : EndowState × EndowAction, stepDist endowMDP (0, 0)
            endowUnichainOptPolicy.toHistoryPolicy t q * endowMDP.extKernel q.1 q.2 (x, ω) = 0 :=
          sum_eq_zero fun q _ ↦ by
            by_cases hq : q.2 = 1
            · rw [(ih q).2 hq, zero_mul]
            · rw [endowMDP_extKernel]; simp [hω, Ne.symm hq]
        rw [hz, zero_mul, zero_mul]; exact ⟨rfl, fun _ ↦ rfl⟩
      · refine ⟨congrArg _ (by fin_cases x <;> fin_cases ω <;> fin_cases a <;> simp_all),
          fun ha ↦ by subst ha; fin_cases x <;> simp⟩
  have hces : cesaroFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) (0, 0)
      endowTable2Policy.toHistoryPolicy = cesaroFutureMeanCVaR endowMDP endowReward (9 / 10)
      (1 / 2) (0, 0) endowUnichainOptPolicy.toHistoryPolicy := funext fun N ↦ by
    simp_rw [cesaroFutureMeanCVaR_def, futureCVaRStep_def, futureMeanStep_def,
      show ∀ t, stepTripleDist endowMDP (0, 0) endowTable2Policy.toHistoryPolicy t =
        stepTripleDist endowMDP (0, 0) endowUnichainOptPolicy.toHistoryPolicy t from fun t ↦
          funext fun q ↦ by simp_rw [stepTripleDist_apply, (hdist t q.1).1]]
  rw [longRunFutureMeanCVaR_def, futureMeanCVaRLower_def, hces]
  exact (longRunFutureMeanCVaR_endowUnichainOptPolicy.2 (0, 0)).1.liminf_eq

/-- Explicit Bellman dual bias `hEndow` certifying global optimality without `IsErgodicMDP`. -/
noncomputable def hEndow (s : EndowState) : ℝ := match s with
  | (0, 0) => 0 | (0, 1) => -(3 / 4) | (0, 2) => -(3 / 2)
  | (1, 0) => 171 / 5 | (1, 1) => 699 / 20 | (1, 2) => 357 / 10
@[simp, grind =] lemma hEndow_apply (s : EndowState) : hEndow s = (match s with
  | (0, 0) => 0 | (0, 1) => -(3 / 4) | (0, 2) => -(3 / 2)
  | (1, 0) => 171 / 5 | (1, 1) => 699 / 20 | (1, 2) => 357 / 10) := by rfl

/-- Surrogate Bellman cost `-(84 + (1/2) E[\tilde r | s, a])` at `y* = 84`. -/
noncomputable def cEndow (s : EndowState) (a : EndowAction) : ℝ :=
  -(84 + (1 / 2 : ℝ) * ∑ s' : EndowState, endowMDP.P s a s' * endowReward s a s')
lemma cEndow_def : cEndow = fun s a ↦
    -(84 + (1 / 2 : ℝ) * ∑ s' : EndowState, endowMDP.P s a s' * endowReward s a s') := by rfl

/-- Explicit ACOE certificate `IsAvgBellmanSol endowMDP.extKernel cEndow (-2421/25) (-hEndow)`. -/
theorem isAvgBellmanSol_cEndow :
    IsAvgBellmanSol endowMDP.extKernel cEndow (-(2421 / 25)) (fun s ↦ -hEndow s) := by
  rw [isAvgBellmanSol_iff]; intro s
  have heq (a : EndowAction) :
      cEndow s a + ∑ s' : EndowState, endowMDP.extKernel s a s' * (-hEndow s') =
        -(84 + (1 / 2 : ℝ) * (marketP s.1 0 * endowReward s a (0, a) +
          marketP s.1 1 * endowReward s a (1, a)) +
          (marketP s.1 0 * hEndow (0, a) + marketP s.1 1 * hEndow (1, a))) := by
    simp_rw [cEndow_def, endowMDP.extKernel_of_mem (endowMDP_adm s ▸ Finset.mem_univ a),
      mul_neg, sum_neg_distrib, endowMDP_sum_P]; ring
  rcases s with ⟨x, ω⟩; refine le_antisymm (le_inf' _ _ fun a _ ↦ ?_)
    ((inf'_le _ (mem_univ (if x = 0 then (0 : Fin 3) else 2))).trans_eq ?_)
  · rw [heq]; fin_cases x <;> fin_cases ω <;> fin_cases a <;>
      norm_num [endowReward_apply, allocVal_apply, marketP_apply, hEndow_apply]
  · rw [heq]; fin_cases x <;> fin_cases ω <;>
      norm_num [endowReward_apply, allocVal_apply, marketP_apply, hEndow_apply]

private lemma mdpStrategyTransitionOp_abs_le {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {σ : ℕ → Matrix S A ℝ}
    (hσ : IsMarkovStrategy σ) (t : ℕ) {f : S → ℝ} {C : ℝ} (hf : ∀ s : S, |f s| ≤ C)
    (s : S) : |mdpStrategyTransitionOp P σ t f s| ≤ C := by
  induction t generalizing f s with
  | zero => rw [mdpStrategyTransitionOp_zero]; exact hf s
  | succ t ih =>
    rw [mdpStrategyTransitionOp_succ]; refine ih (fun u ↦ ?_) s
    have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ t)
    calc |∑ v : S, mdpPolicyTransitionMatrix P (σ t) u v * f v|
        ≤ ∑ v : S, |mdpPolicyTransitionMatrix P (σ t) u v * f v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : S, mdpPolicyTransitionMatrix P (σ t) u v * C := sum_le_sum fun v _ ↦ by
          rw [abs_mul, abs_of_nonneg (hM.nonneg u v)]
          exact mul_le_mul_of_nonneg_left (hf v) (hM.nonneg u v)
      _ = C := by rw [← sum_mul, hM.row_sum u, one_mul]

/-- **Global upper bound**: EVERY history-dependent randomized policy `u : HistoryPolicy endowMDP`
has `futureMeanCVaRUpper ... s u ≤ 2421 / 25` from every initial state `s : EndowState`. -/
theorem futureMeanCVaRUpper_endowMDP_le (s : EndowState) (u : HistoryPolicy endowMDP) :
    futureMeanCVaRUpper endowMDP endowReward (9 / 10) (1 / 2) s u ≤ 2421 / 25 := by
  let u' := markovPolicyOfHistory endowMDP s u (defaultStationaryPolicy endowMDP)
  rw [← futureMeanCVaRUpper_markovPolicyOfHistory endowMDP endowReward (9 / 10) (1 / 2) s u
    (defaultStationaryPolicy endowMDP)]
  refine futureMeanCVaRUpper_le_of_cesaro_div endowMDP endowReward (by norm_num) (by norm_num) s
    u'.toHistoryPolicy (L := 2421 / 25) (C := 72) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN; have hNpos : (0 : ℝ) < N := by positivity
  have hstep (t : ℕ) : futureCVaRStep endowMDP endowReward (9 / 10) s u'.toHistoryPolicy t +
      (1 / 2 : ℝ) * futureMeanStep endowMDP endowReward s u'.toHistoryPolicy t ≤
      -mdpStrategyTransitionOp endowMDP.extKernel u'.toMatrix t
        (mdpPolicyCost cEndow (u'.toMatrix t)) s := by
    have hc := finCVaR_le_rockafellarUryasev (isProbDist_stepTripleDist endowMDP s
      u'.toHistoryPolicy t) (by norm_num : (9 : ℝ) / 10 ∈ Set.Ico 0 1)
      (fun q ↦ endowReward q.1.1 q.1.2 q.2) 84
    simp_rw [show ∀ q : (EndowState × EndowAction) × EndowState,
      max (endowReward q.1.1 q.1.2 q.2 - 84) 0 = 0 from fun q ↦
        max_eq_right (sub_nonpos.mpr (endowReward_le_84 q.1.1 q.1.2 q.2)),
      mul_zero, sum_const_zero, mul_zero, add_zero, ← futureCVaRStep_def] at hc
    have hrew : 84 + (1 / 2 : ℝ) * futureMeanStep endowMDP endowReward s u'.toHistoryPolicy t =
        -mdpStrategyTransitionOp endowMDP.extKernel u'.toMatrix t
          (mdpPolicyCost cEndow (u'.toMatrix t)) s := by
      rw [← sum_stepDist_mul_eq_mdpStrategyTransitionOp endowMDP s u' cEndow t, ← sum_neg_distrib,
        futureMeanStep_def, Fintype.sum_prod_type]
      simp_rw [cEndow_def, mul_neg, neg_neg, mul_add, sum_add_distrib, ← sum_mul,
        (isProbDist_stepDist _ _ _ _).sum_eq_one, one_mul, mul_sum]
      congr 1; exact sum_congr rfl fun p _ ↦ sum_congr rfl fun s' _ ↦ by
        rw [stepTripleDist_apply, endowMDP.extKernel_of_mem (endowMDP_adm p.1 ▸ Finset.mem_univ _)]
        ring
    linarith
  have htel := sum_mdpStrategyTransitionOp_ge_of_isAvgBellmanSol
    endowMDP.isMDPTransitionKernel_extKernel isAvgBellmanSol_cEndow u'.isMarkovStrategy_toMatrix N s
  have hB : ∀ s' : EndowState, |(-hEndow s')| ≤ 36 := fun ⟨x, ω⟩ ↦ by
    fin_cases x <;> fin_cases ω <;> norm_num [hEndow_apply]
  have hsum := sum_le_sum fun t (_ : t ∈ range N) ↦ hstep t
  rw [sum_neg_distrib] at hsum; rw [cesaroFutureMeanCVaR_def]
  exact (mul_le_mul_of_nonneg_left (by
    linarith [hsum, htel, (abs_le.mp (hB s)).1, (abs_le.mp (mdpStrategyTransitionOp_abs_le
      endowMDP.isMDPTransitionKernel_extKernel u'.isMarkovStrategy_toMatrix N hB s)).2] :
    ∑ t ∈ range N, (futureCVaRStep endowMDP endowReward (9 / 10) s u'.toHistoryPolicy t +
      (1 / 2 : ℝ) * futureMeanStep endowMDP endowReward s u'.toHistoryPolicy t) ≤
      (N : ℝ) * (2421 / 25) + 72) (by positivity)).trans_eq (by field_simp [hNpos.ne'])

/-- **Global optimality on `endowMDP`**: `optFutureMeanCVaR` equals `2421 / 25 = 96.84` from every
initial state `s`, attained by `endowUnichainOptPolicy`. -/
theorem optFutureMeanCVaR_endowMDP (s : EndowState) :
    optFutureMeanCVaR endowMDP endowReward (9 / 10) (1 / 2) s = 2421 / 25 := by
  refine le_antisymm ?_ ?_
  · rw [optFutureMeanCVaR_def]
    refine csSup_le ⟨_, ⟨endowUnichainOptPolicy.toHistoryPolicy,
      longRunFutureMeanCVaR_endowUnichainOptPolicy.1, rfl⟩⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    dsimp only; rw [longRunFutureMeanCVaR_def]
    exact (futureMeanCVaRLower_le_upper endowMDP endowReward (by norm_num) (by norm_num) s u).trans
      (futureMeanCVaRUpper_endowMDP_le s u)
  · rw [← (longRunFutureMeanCVaR_endowUnichainOptPolicy.2 s).2]
    exact longRunFutureMeanCVaR_le_optFutureMeanCVaR endowMDP endowReward (by norm_num)
      (by norm_num) s longRunFutureMeanCVaR_endowUnichainOptPolicy.1

/-- `(endowOptOccup, 2421 / 25)` is an optimal solution to `\label{equ:dual LP2}` for `endowMDP`. -/
theorem isFutureDualLP2Optimal_endowOptOccup :
    IsFutureDualLP2Optimal endowMDP endowReward (9 / 10) (1 / 2) endowOptOccup (2421 / 25) := by
  have hα : (9 : ℝ) / 10 ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hocc : endowOptOccup ∈ occupancyPolytope endowMDP := by
    rw [mem_occupancyPolytope_iff]
    refine ⟨fun s a ha ↦ absurd (endowMDP_adm s ▸ Finset.mem_univ a) ha,
      isProbDist_endowOptOccup.nonneg, isProbDist_endowOptOccup.sum_eq_one, fun ⟨x, ω⟩ ↦ ?_⟩
    rw [endowMDP_adm, endowMDP_admPairs, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (f := fun i ↦ _), Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases x <;> fin_cases ω <;> norm_num [marketP_apply]
  refine (isFutureDualLP2Optimal_iff _ _ _ _ _ _).mpr
    ⟨(isFutureDualLP2Feasible_iff_forall_saddleObj endowMDP endowReward hα (1 / 2) _ _).mpr
      ⟨hocc, fun y _ ↦ ?_⟩, fun x' z₂' hD' ↦ ?_⟩
  · obtain ⟨hprob, hcvar, hmean⟩ := endowOptTriple_eval
    have hle := finCVaR_le_rockafellarUryasev hprob hα (fun q ↦ endowReward q.1.1 q.1.2 q.2) y
    rw [hcvar] at hle; rw [futureMeanCVaRSaddleObj_eq_triple hocc _ _ _ y, hmean]; linarith
  · have hx' := (isFutureDualLP2Feasible_iff_forall_saddleObj endowMDP endowReward hα (1 / 2)
      x' z₂').mp hD'
    have hz_le := hx'.2 84 ((by norm_num [endowReward_apply, allocVal_apply] :
      endowReward (1, 2) 2 (1, 2) = 84) ▸ r_tilde_mem_futureRewardInterval endowMDP endowReward
        (endowMDP_adm _ ▸ Finset.mem_univ _) (1, 2))
    rw [futureMeanCVaRSaddleObj_apply] at hz_le
    simp_rw [show ∀ p : EndowState × EndowAction, ∑ j, endowMDP.P p.1 p.2 j * (84 +
        (1 - (9 / 10 : ℝ))⁻¹ * max (endowReward p.1 p.2 j - 84) 0 + (1 / 2 : ℝ) *
          endowReward p.1 p.2 j) = -cEndow p.1 p.2 from fun p ↦ by
      simp_rw [show ∀ j, max (endowReward p.1 p.2 j - 84) 0 = 0 from fun j ↦
        max_eq_right (sub_nonpos.mpr (endowReward_le_84 p.1 p.2 j)), mul_zero, add_zero]
      rw [sum_P_lin endowMDP (endowMDP_admPairs ▸ Finset.mem_univ p), cEndow_def]
      simp_rw [mul_left_comm (endowMDP.P _ _ _), ← mul_sum]; ring] at hz_le
    rcases (mem_occupancyPolytope_iff endowMDP).mp hx'.1 with ⟨_, hx_nn, hx_sum1, hx_flow⟩
    have hbell (p : EndowState × EndowAction) : -cEndow p.1 p.2 ≤
        2421 / 25 + (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j) := by
      have hact := isAvgBellmanSol_cEndow.le_action p.1 p.2
      simp_rw [endowMDP.extKernel_of_mem (endowMDP_adm p.1 ▸ Finset.mem_univ p.2),
        mul_neg, sum_neg_distrib] at hact; linarith
    have hflow : ∑ p, x' p * (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib, mul_sum]; rw [sum_comm, Fintype.sum_prod_type]
      refine sub_eq_zero.mpr (sum_congr rfl fun j _ ↦ ?_)
      have hfl := hx_flow j; simp only [endowMDP_adm, endowMDP_admPairs] at hfl
      dsimp only; rw [← sum_mul, hfl, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    calc z₂' ≤ ∑ p ∈ endowMDP.admPairs, x' p * (-cEndow p.1 p.2) := hz_le
      _ ≤ ∑ p, x' p * (2421 / 25 + (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j)) :=
          endowMDP_admPairs ▸ sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hbell p) (hx_nn p)
      _ = (∑ p, x' p) * (2421 / 25) +
            ∑ p, x' p * (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j) := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul]
      _ = 2421 / 25 := by rw [hx_sum1, one_mul, hflow, add_zero]

private lemma sum_neg_cEndow_le_of_mem_occupancyPolytope {x : EndowState × EndowAction → ℝ}
    (hx : x ∈ occupancyPolytope endowMDP) :
    ∑ p ∈ endowMDP.admPairs, x p * (-cEndow p.1 p.2) ≤ 2421 / 25 := by
  rcases (mem_occupancyPolytope_iff endowMDP).mp hx with ⟨_, hx_nn, hx_sum1, hx_flow⟩
  have hbell (p : EndowState × EndowAction) : -cEndow p.1 p.2 ≤
      2421 / 25 + (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j) := by
    have hact := isAvgBellmanSol_cEndow.le_action p.1 p.2
    simp_rw [endowMDP.extKernel_of_mem (endowMDP_adm p.1 ▸ Finset.mem_univ p.2),
      mul_neg, sum_neg_distrib] at hact; linarith
  have hflow : ∑ p, x p * (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]; rw [sum_comm, Fintype.sum_prod_type]
    refine sub_eq_zero.mpr (sum_congr rfl fun j _ ↦ ?_)
    have hfl := hx_flow j; simp only [endowMDP_adm, endowMDP_admPairs] at hfl
    dsimp only; rw [← sum_mul, hfl, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  calc ∑ p ∈ endowMDP.admPairs, x p * (-cEndow p.1 p.2)
      ≤ ∑ p, x p * (2421 / 25 + (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j)) :=
        endowMDP_admPairs ▸ sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hbell p) (hx_nn p)
    _ = (∑ p, x p) * (2421 / 25) +
          ∑ p, x p * (hEndow p.1 - ∑ j, endowMDP.P p.1 p.2 j * hEndow j) := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]
    _ = 2421 / 25 := by rw [hx_sum1, one_mul, hflow, add_zero]

/-- `(84, 2421 / 25, 0)` is an optimal solution to the primal future-reward linear program for
`endowMDP`. -/
theorem isFuturePrimalLP2Optimal_endow :
    IsFuturePrimalLP2Optimal endowMDP endowReward (9 / 10) (1 / 2)
      84 (2421 / 25) (fun _ _ _ ↦ 0) := by
  have hα : (9 : ℝ) / 10 ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have h84_mem : (84 : ℝ) ∈ futureRewardInterval endowMDP endowReward :=
    (by norm_num [endowReward_apply, allocVal_apply] : endowReward (1, 2) 2 (1, 2) = 84) ▸
      r_tilde_mem_futureRewardInterval endowMDP endowReward
        (endowMDP_adm _ ▸ Finset.mem_univ _) (1, 2)
  refine (isFuturePrimalLP2Optimal_iff _ _ _ _ _ _ _).mpr ?_
  rw [isFuturePrimalLP2Feasible_iff]
  refine ⟨⟨h84_mem, fun _ _ _ ↦ le_rfl, fun p _ j ↦ sub_nonpos.mpr (endowReward_le_84 p.1 p.2 j),
      fun v hv ↦ ?_⟩, fun y' z₁' w' hP' ↦ ?_⟩
  · have hsum : ∑ p ∈ endowMDP.admPairs, v p * (84 + (1 - (9 / 10 : ℝ))⁻¹ *
        (∑ j : EndowState, endowMDP.P p.1 p.2 j * 0) +
        (1 / 2 : ℝ) * (∑ j : EndowState, endowMDP.P p.1 p.2 j * endowReward p.1 p.2 j)) =
        ∑ p ∈ endowMDP.admPairs, v p * (-cEndow p.1 p.2) :=
      sum_congr rfl fun p _ ↦ by
        simp only [mul_zero, sum_const_zero, add_zero, cEndow_def, neg_neg]
    exact hsum.le.trans (sum_neg_cEndow_le_of_mem_occupancyPolytope hv.1)
  · obtain ⟨y₀, z₀, w₀, hP₀⟩ := exists_isFuturePrimalLP2Optimal endowMDP endowReward hα (1 / 2)
    have ⟨_, _, hz₀, hz₂⟩ := exists_futureSaddlePoint_of_lp2_optimal endowMDP endowReward hα
      (1 / 2) hP₀ isFutureDualLP2Optimal_endowOptOccup
    exact (hz₂.trans hz₀.symm).trans_le
      (((isFuturePrimalLP2Optimal_iff _ _ _ _ _ _ _).mp hP₀).2 y' z₁' w' hP')

end Papers.arxiv_2312_01586
