module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, Tan D. Tran, Dung T. K. Ha,
   My T. Thai, "Linear Query Approximation Algorithms for Non-monotone Submodular Maximization
   under Knapsack Constraint", arXiv:2305.10292, https://arxiv.org/abs/2305.10292. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10292.DLABase
public import Papers.arxiv_2305_10292.LAR

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 4 (`RLA`): Specification, Feasibility, Query Complexity, and Lemma 5

This module formalizes Algorithm 4 (`alg:rla`, `main.tex:441-479`), Lemma 5 (`lem:rla1`,
`main.tex:488-512`), and the feasibility and `O(n log(1 / ε) / ε)` query complexity parts of
Theorem 4 (`theo:rla`, `main.tex:513-518`) of Pham, Tran, Ha, and Thai (`arXiv:2305.10292`).
The expected `(4 + ε)`-approximation claim of Theorem 4 is refuted on a valid instance in
`Papers.arxiv_2305_10292.RLARefutation`.

## Main definitions

* `Papers.arxiv_2305_10292.rlaEps'`, `Papers.arxiv_2305_10292.rlaDelta`,
  `Papers.arxiv_2305_10292.rlaTheta`, `Papers.arxiv_2305_10292.rlaNumIters`:
  Algorithm 4 precision `ε' = ε / 10`, Phase 2 bracket count, and Phase 1 threshold schedule.
* `Papers.arxiv_2305_10292.rlaCandList`, `Papers.arxiv_2305_10292.rlaPrefixSet`,
  `Papers.arxiv_2305_10292.rlaBeforeSet`, `Papers.arxiv_2305_10292.rlaStopT`:
  trace accessors for `U = {u₁, ..., u_j}`, `S_i`, `S^{<e}`, and stopping index `T`.
* `Papers.arxiv_2305_10292.rlaPhase1PMF`, `Papers.arxiv_2305_10292.rlaAlg`,
  `Papers.arxiv_2305_10292.rlaProg`: exact `PMF` semantics and randomized value-oracle query
  program (`RandValProg α (Finset α)`) for Algorithm 4 (`RLA`).
* `Papers.arxiv_2305_10292.rlaX`, `Papers.arxiv_2305_10292.rlaY`: indicator functions
  `X_e` and `Y_e` from Lemma 5 (`lem:rla1`).

## Main results

* `Papers.arxiv_2305_10292.rlaAlg_feasible`: every output in the support of `rlaAlg` is
  feasible (`S ⊆ V` and `c(S) ≤ B`).
* `Papers.arxiv_2305_10292.rla_lemma_5_a`, `Papers.arxiv_2305_10292.rla_lemma_5_b`,
  `Papers.arxiv_2305_10292.rla_lemma_5_a_stopT`, `Papers.arxiv_2305_10292.rla_lemma_5_b_stopT`:
  Lemma 5 (`lem:rla1`), exact martingale identities for fixed indices `i` and stopping time `T`.
* `Papers.arxiv_2305_10292.rlaPhase1_marginal_le_half`: every element enters `S_j` with
  probability at most `1 / 2`.
* `Papers.arxiv_2305_10292.evalRandProg_rlaProg`,
  `Papers.arxiv_2305_10292.rla_theorem_4_queries`,
  `Papers.arxiv_2305_10292.rla_theorem_4_queries_asymp`: query-tree equivalence and
  `O(n log(1 / ε) / ε)` worst-case value-oracle query complexity.
-/

public section

open Cslib.Algorithms.Lean.Submodular
open Cslib.Query
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_10292

/-! ## Algorithm 4 parameters and threshold schedule -/

/-- Fair coin probability `1 / 2 : ℝ≥0`. -/
noncomputable def fairCoin : ℝ≥0 := (1 : ℝ≥0) / 2

theorem fairCoin_le_one : fairCoin ≤ 1 := by
  change ((1 : ℝ) / 2) ≤ 1
  norm_num

theorem fairCoin_coe : (fairCoin : ℝ) = 1 / 2 := by
  change ((1 : ℝ≥0) / 2 : ℝ) = 1 / 2
  norm_num

/-- Rescaled precision parameter `ε' = ε / 10` used in Algorithm 4 (`RLA`). -/
noncomputable def rlaEps' (ε : ℝ) : ℝ := ε / 10

/-- Phase 2 threshold count `⌈log₂(1 / ε') / ε'⌉` used in Algorithm 4 (`RLA`). -/
noncomputable def rlaDelta (ε' : ℝ) : ℕ := dlaDelta ε'

/-- Initial threshold `θ₀ = 16.034 * Γ / (4 ε' B)` of Phase 1 in Algorithm 4 (`RLA`). -/
noncomputable def rlaThetaInit (Γ ε' B : ℝ) : ℝ :=
  (16.034 : ℝ) * Γ / (4 * ε' * B)

/-- Threshold `θ_k = (1 - ε')^k * θ₀` at 0-based iteration `k` of Phase 1 in Algorithm 4. -/
noncomputable def rlaTheta (Γ ε' B : ℝ) (k : ℕ) : ℝ :=
  (1 - ε') ^ k * rlaThetaInit Γ ε' B

/-- Exact number of Phase 1 threshold iterations satisfying `θ_k ≥ Γ (1 - ε') / (4 B)` for
`Γ > 0` (independent of `Γ` and `B`, ensuring clean termination even when `Γ = 0`). -/
noncomputable def rlaNumIters (ε' : ℝ) : ℕ :=
  @dite ℕ (∃ k : ℕ, (1 - ε') ^ k < ε' * (1 - ε') / 16.034) (Classical.propDecidable _)
    (fun h => @Nat.find _ (Classical.decPred _) h)
    (fun _ => 0)

theorem rlaEps'_eq (ε : ℝ) : rlaEps' ε = ε / 10 := by rfl

theorem rlaDelta_eq (ε' : ℝ) : rlaDelta ε' = dlaDelta ε' := by rfl

theorem rlaThetaInit_eq (Γ ε' B : ℝ) :
    rlaThetaInit Γ ε' B = (16.034 : ℝ) * Γ / (4 * ε' * B) := by rfl

theorem rlaTheta_eq (Γ ε' B : ℝ) (k : ℕ) :
    rlaTheta Γ ε' B k = (1 - ε') ^ k * rlaThetaInit Γ ε' B := by rfl

private theorem exists_pow_lt_rla_ratio {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    ∃ k : ℕ, k ≤ ⌈Real.log (16.034 / (ε' * (1 - ε'))) / ε'⌉₊ + 1 ∧
      (1 - ε') ^ k < ε' * (1 - ε') / 16.034 := by
  let k := ⌈Real.log (16.034 / (ε' * (1 - ε'))) / ε'⌉₊ + 1
  refine ⟨k, le_rfl, ?_⟩
  have h1m : 0 < 1 - ε' := sub_pos.mpr h1
  have hprod : 0 < ε' * (1 - ε') := mul_pos h0 h1m
  have h1_le_exp : 1 - ε' ≤ Real.exp (-ε') := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ε')
  have hpow_le : (1 - ε') ^ k ≤ Real.exp (-((k : ℝ) * ε')) := by
    calc
      (1 - ε') ^ k ≤ (Real.exp (-ε')) ^ k := pow_le_pow_left₀ (le_of_lt h1m) h1_le_exp k
      _ = Real.exp ((k : ℝ) * (-ε')) := (Real.exp_nat_mul (-ε') k).symm
      _ = Real.exp (-((k : ℝ) * ε')) := by ring_nf
  have hk_gt : Real.log (16.034 / (ε' * (1 - ε'))) / ε' < (k : ℝ) := by
    have hle : Real.log (16.034 / (ε' * (1 - ε'))) / ε' ≤
        (⌈Real.log (16.034 / (ε' * (1 - ε'))) / ε'⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (k : ℝ) = (⌈Real.log (16.034 / (ε' * (1 - ε'))) / ε'⌉₊ : ℝ) + 1 := by simp [k]
    linarith
  have hmul_gt : Real.log (16.034 / (ε' * (1 - ε'))) < (k : ℝ) * ε' := (div_lt_iff₀ h0).mp hk_gt
  have hexp_lt : Real.exp (-((k : ℝ) * ε')) < ε' * (1 - ε') / 16.034 := by
    have hlog_eq : Real.log (ε' * (1 - ε') / 16.034) = -Real.log (16.034 / (ε' * (1 - ε'))) := by
      rw [Real.log_div (ne_of_gt hprod) (by norm_num),
        Real.log_div (by norm_num) (ne_of_gt hprod)]
      ring
    calc
      Real.exp (-((k : ℝ) * ε')) < Real.exp (-Real.log (16.034 / (ε' * (1 - ε')))) :=
        Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (Real.log (ε' * (1 - ε') / 16.034)) := by rw [hlog_eq]
      _ = ε' * (1 - ε') / 16.034 := Real.exp_log (div_pos hprod (by norm_num))
  exact lt_of_le_of_lt hpow_le hexp_lt

theorem rlaNumIters_spec {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    (1 - ε') ^ rlaNumIters ε' < ε' * (1 - ε') / 16.034 := by
  obtain ⟨k, _, hk⟩ := exists_pow_lt_rla_ratio h0 h1
  have hex : ∃ k : ℕ, (1 - ε') ^ k < ε' * (1 - ε') / 16.034 := ⟨k, hk⟩
  unfold rlaNumIters
  simp only [hex, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) hex

theorem rlaNumIters_le_ceil {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    rlaNumIters ε' ≤ ⌈Real.log (16.034 / (ε' * (1 - ε'))) / ε'⌉₊ + 1 := by
  obtain ⟨k, hkle, hk⟩ := exists_pow_lt_rla_ratio h0 h1
  have hex : ∃ k : ℕ, (1 - ε') ^ k < ε' * (1 - ε') / 16.034 := ⟨k, hk⟩
  unfold rlaNumIters
  simp only [hex, ↓reduceDIte]
  exact le_trans (@Nat.find_min' _ (Classical.decPred _) hex _ hk) hkle

theorem rlaNumIters_pos {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    0 < rlaNumIters ε' := by
  have hspec := rlaNumIters_spec h0 h1
  by_contra h0'
  have hzero : rlaNumIters ε' = 0 := by omega
  rw [hzero, pow_zero, lt_div_iff₀ (by norm_num : (0 : ℝ) < 16.034)] at hspec
  nlinarith

theorem rlaTheta_pos {Γ ε' B : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ε') (h1 : ε' < 1) (hB : 0 < B)
    (k : ℕ) :
    0 < rlaTheta Γ ε' B k := by
  unfold rlaTheta rlaThetaInit
  have h1m : 0 < 1 - ε' := sub_pos.mpr h1
  positivity

theorem rlaTheta_antitone {Γ ε' B : ℝ} (hΓ : 0 ≤ Γ) (h0 : 0 < ε') (h1 : ε' < 1) (hB : 0 < B)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    rlaTheta Γ ε' B k₂ ≤ rlaTheta Γ ε' B k₁ := by
  unfold rlaTheta rlaThetaInit
  have hinit : 0 ≤ (16.034 : ℝ) * Γ / (4 * ε' * B) := by positivity
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by linarith) (by linarith) hk) hinit

/-! ## Phase 1 trace accessors (`U`, `S_i`, `S^{<e}`, and stopping time `T`) -/

/-- Candidate sequence `U = [u₁, ..., u_j]` recorded in a Phase 1 trace `tr : List (α × Bool)`. -/
def rlaCandList {α : Type*} (tr : List (α × Bool)) : List α :=
  tr.map Prod.fst

/-- Prefix solution `S_i` after the first `i` candidate steps of a Phase 1 trace `tr`. -/
def rlaPrefixSet {α : Type*} [DecidableEq α] (tr : List (α × Bool)) (i : ℕ) : Finset α :=
  (((tr.take i).filter Prod.snd).map Prod.fst).toFinset

/-- Final Phase 1 solution `S_j` of a Phase 1 trace `tr`. -/
def rlaCurSet {α : Type*} [DecidableEq α] (tr : List (α × Bool)) : Finset α :=
  rlaPrefixSet tr tr.length

/-- Prefix solution `S^{<e}` immediately before `e` entered `U` (empty if `e ∉ U`). -/
def rlaBeforeSet {α : Type*} [DecidableEq α] : List (α × Bool) → α → Finset α
  | [], _ => ∅
  | (u, b) :: rest, e =>
      if u = e then ∅
      else if b then insert u (rlaBeforeSet rest e)
      else rlaBeforeSet rest e

/-- Longest prefix index `i ≤ tr.length` with `c(S_i) ≤ limit` (`main.tex:468`). -/
noncomputable def rlaPrefixIdx {α : Type*} [DecidableEq α]
    (c : α → ℝ) (limit : ℝ) (tr : List (α × Bool)) : ℕ :=
  if h : ((Finset.range (tr.length + 1)).filter
      (fun i => modularSum c (rlaPrefixSet tr i) ≤ limit)).Nonempty then
    ((Finset.range (tr.length + 1)).filter
      (fun i => modularSum c (rlaPrefixSet tr i) ≤ limit)).max' h
  else
    0

/-- Longest prefix set `S'_{(l)}` with cost at most `limit` (`main.tex:468`). -/
noncomputable def rlaPrefixBest {α : Type*} [DecidableEq α]
    (c : α → ℝ) (limit : ℝ) (tr : List (α × Bool)) : Finset α :=
  rlaPrefixSet tr (rlaPrefixIdx c limit tr)

private noncomputable def rlaStopTAux {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (acc : Finset α) : List (α × Bool) → ℕ
  | [] => 0
  | (e, b) :: rest =>
      if B - c r < modularSum c (insert e acc) then 0
      else rlaStopTAux c B r (if b then insert e acc else acc) rest + 1

/-- Stopping index `T` from `main.tex:483-485`: the least `i < tr.length` with
`c(S_i ∪ {u_{i+1}}) > B - c(r)`, or `tr.length` if no such index exists. -/
noncomputable def rlaStopT {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (tr : List (α × Bool)) : ℕ :=
  rlaStopTAux c B r ∅ tr

theorem rlaCandList_eq {α : Type*} (tr : List (α × Bool)) :
    rlaCandList tr = tr.map Prod.fst := by rfl

theorem rlaPrefixSet_eq {α : Type*} [DecidableEq α] (tr : List (α × Bool)) (i : ℕ) :
    rlaPrefixSet tr i = (((tr.take i).filter Prod.snd).map Prod.fst).toFinset := by rfl

theorem rlaCurSet_eq {α : Type*} [DecidableEq α] (tr : List (α × Bool)) :
    rlaCurSet tr = rlaPrefixSet tr tr.length := by rfl

@[simp] theorem rlaPrefixSet_zero {α : Type*} [DecidableEq α] (tr : List (α × Bool)) :
    rlaPrefixSet tr 0 = ∅ := by simp [rlaPrefixSet]

@[simp] theorem rlaPrefixSet_nil {α : Type*} [DecidableEq α] (i : ℕ) :
    rlaPrefixSet ([] : List (α × Bool)) i = ∅ := by simp [rlaPrefixSet]

@[simp] theorem rlaCurSet_nil {α : Type*} [DecidableEq α] :
    rlaCurSet ([] : List (α × Bool)) = ∅ := by simp [rlaCurSet]

theorem rlaPrefixSet_eq_curSet_of_ge {α : Type*} [DecidableEq α]
    {tr : List (α × Bool)} {i : ℕ} (hi : tr.length ≤ i) :
    rlaPrefixSet tr i = rlaCurSet tr := by
  simp only [rlaPrefixSet, rlaCurSet, List.take_of_length_le hi, List.take_length]

theorem rlaPrefixSet_subset_curSet {α : Type*} [DecidableEq α]
    (tr : List (α × Bool)) (i : ℕ) :
    rlaPrefixSet tr i ⊆ rlaCurSet tr := by
  intro x hx
  simp only [rlaPrefixSet, rlaCurSet, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.take_length] at hx ⊢
  obtain ⟨p, ⟨hp_take, hp_snd⟩, rfl⟩ := hx
  exact ⟨p, ⟨List.mem_of_mem_take hp_take, hp_snd⟩, rfl⟩

theorem rlaPrefixSet_mono {α : Type*} [DecidableEq α]
    (tr : List (α × Bool)) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    rlaPrefixSet tr i₁ ⊆ rlaPrefixSet tr i₂ := by
  intro x hx
  simp only [rlaPrefixSet, List.mem_toFinset, List.mem_map, List.mem_filter] at hx ⊢
  obtain ⟨p, ⟨hp_take, hp_snd⟩, rfl⟩ := hx
  exact ⟨p, ⟨List.take_subset_take_left tr h hp_take, hp_snd⟩, rfl⟩

theorem rlaCurSet_subset_candList {α : Type*} [DecidableEq α] (tr : List (α × Bool)) :
    rlaCurSet tr ⊆ (rlaCandList tr).toFinset := by
  intro x hx
  simp only [rlaCurSet, rlaPrefixSet, rlaCandList, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.take_length] at hx ⊢
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx
  exact ⟨p, hp, rfl⟩

theorem rlaCurSet_append_singleton {α : Type*} [DecidableEq α]
    (tr : List (α × Bool)) (e : α) (b : Bool) :
    rlaCurSet (tr ++ [(e, b)]) = if b then insert e (rlaCurSet tr) else rlaCurSet tr := by
  simp only [rlaCurSet, rlaPrefixSet, List.take_length]
  cases b <;> ext x <;> simp

theorem rlaPrefixSet_append_of_le {α : Type*} [DecidableEq α]
    (tr : List (α × Bool)) (p : α × Bool) {i : ℕ} (hi : i ≤ tr.length) :
    rlaPrefixSet (tr ++ [p]) i = rlaPrefixSet tr i := by
  simp only [rlaPrefixSet, List.take_append_of_le_length hi]

theorem rlaPrefixSet_append_of_gt {α : Type*} [DecidableEq α]
    (tr : List (α × Bool)) (e : α) (b : Bool) {i : ℕ} (hi : tr.length < i) :
    rlaPrefixSet (tr ++ [(e, b)]) i = if b then insert e (rlaCurSet tr) else rlaCurSet tr := by
  have hle : (tr ++ [(e, b)]).length ≤ i := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [rlaPrefixSet_eq_curSet_of_ge hle, rlaCurSet_append_singleton]

theorem rlaBeforeSet_append_of_mem {α : Type*} [DecidableEq α]
    (tr : List (α × Bool)) (x : α) (bx : Bool) {e : α} (he : e ∈ rlaCandList tr) :
    rlaBeforeSet (tr ++ [(x, bx)]) e = rlaBeforeSet tr e := by
  induction tr with
  | nil => simp [rlaCandList] at he
  | cons p rest ih =>
      rcases p with ⟨u, b⟩
      simp only [List.cons_append, rlaBeforeSet]
      by_cases hue : u = e
      · simp only [hue, ↓reduceIte]
      · have he' : e ∈ rlaCandList rest := by
          simp only [rlaCandList, List.map_cons, List.mem_cons] at he
          rcases he with rfl | h'
          · exact False.elim (hue rfl)
          · exact h'
        simp only [hue, ↓reduceIte, ih he']

theorem rlaBeforeSet_append_self {α : Type*} [DecidableEq α]
    (tr : List (α × Bool)) (e : α) (b : Bool) (he : e ∉ rlaCandList tr) :
    rlaBeforeSet (tr ++ [(e, b)]) e = rlaCurSet tr := by
  induction tr with
  | nil => simp [rlaBeforeSet]
  | cons p rest ih =>
      rcases p with ⟨u, bu⟩
      have hne : u ≠ e := fun h => he (by simp [rlaCandList, h])
      have hnot : e ∉ rlaCandList rest := fun h =>
        he (by simp only [rlaCandList, List.map_cons, List.mem_cons] at h ⊢; exact Or.inr h)
      simp only [List.cons_append, rlaBeforeSet, hne, ↓reduceIte, ih hnot]
      cases bu <;> ext y <;> simp [rlaCurSet, rlaPrefixSet]

theorem rlaPrefixBest_subset_curSet {α : Type*} [DecidableEq α]
    (c : α → ℝ) (limit : ℝ) (tr : List (α × Bool)) :
    rlaPrefixBest c limit tr ⊆ rlaCurSet tr :=
  rlaPrefixSet_subset_curSet tr _

/-! ## Algorithm 4 (`RLA`): `PMF` semantics and randomized query program -/

/-- Single candidate check + fair coin flip in Phase 1 of Algorithm 4 (`main.tex:455-462`). -/
noncomputable def rlaPhase1StepPMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (e : α) (tr : List (α × Bool)) :
    PMF (List (α × Bool)) :=
  let S := rlaCurSet tr
  if e ∉ rlaCandList tr ∧ modularSum c S + c e ≤ B ∧ θ ≤ marginalGain f S e / c e then
    PMF.map (fun b => tr ++ [(e, b)]) (coinPMF fairCoin fairCoin_le_one)
  else
    PMF.pure tr

/-- One pass over `rem` at threshold `θ` in Phase 1 of Algorithm 4 (`RLA`). -/
noncomputable def rlaPhase1PassPMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) :
    List α → List (α × Bool) → PMF (List (α × Bool))
  | [], tr => PMF.pure tr
  | e :: rest, tr =>
      (rlaPhase1StepPMF f c B θ e tr).bind (rlaPhase1PassPMF f c B θ rest)

/-- Distribution over Phase 1 traces after `k` threshold iterations (`0, ..., k - 1`). -/
noncomputable def rlaPhase1LoopPMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) :
    ℕ → PMF (List (α × Bool))
  | 0 => PMF.pure []
  | k + 1 =>
      (rlaPhase1LoopPMF f c B Γ ε' u k).bind
        (rlaPhase1PassPMF f c B (rlaTheta Γ ε' B k) u)

/-- Distribution over Phase 1 traces of Algorithm 4 (`RLA`) given initial estimate `Γ`. -/
noncomputable def rlaPhase1PMF {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) :
    PMF (List (α × Bool)) :=
  rlaPhase1LoopPMF f c B Γ ε' u (rlaNumIters ε')

/-- Phase 2 bracket scan for Algorithm 4 (`RLA`, `main.tex:466-474`). -/
noncomputable def rlaPhase2Scan {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u : List α) (tr : List (α × Bool)) :
    ℕ → Finset α × ℝ → Finset α × ℝ
  | 0, best => best
  | n + 1, best =>
      let prev := rlaPhase2Scan f c B ε' u tr n best
      let (cand, v) := bestAdd f c B u (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr)
      if prev.2 < v then (cand, v) else prev

/-- Phase 2 best candidate `S = argmax {S', S_j, S_{(0)}, ..., S_{(Δ)}}` (`main.tex:466-476`). -/
noncomputable def rlaPhase2Best {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u : List α) (S' : Finset α)
    (tr : List (α × Bool)) : Finset α :=
  let Γ := f S'
  let Sj := rlaCurSet tr
  let vSj := f Sj
  let best0 := if Γ < vSj then (Sj, vSj) else (S', Γ)
  (rlaPhase2Scan f c B ε' u tr (rlaDelta ε' + 1) best0).1

/-- Exact `PMF` semantics of Algorithm 4 (`RLA`, `alg:rla`, `main.tex:441-479`). -/
noncomputable def rlaAlg {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) : PMF (Finset α) :=
  let u := xs.eraseDups
  let ε' := rlaEps' ε
  (larAlg f c B larP larP_le_one larAlpha xs).bind fun S' =>
    PMF.map (rlaPhase2Best f c B ε' u S') (rlaPhase1PMF f c B (f S') ε' u)

theorem rlaPhase1StepPMF_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (e : α) (tr : List (α × Bool)) :
    rlaPhase1StepPMF f c B θ e tr =
      let S := rlaCurSet tr
      if e ∉ rlaCandList tr ∧ modularSum c S + c e ≤ B ∧ θ ≤ marginalGain f S e / c e then
        PMF.map (fun b => tr ++ [(e, b)]) (coinPMF fairCoin fairCoin_le_one)
      else
        PMF.pure tr := by rfl

@[simp] theorem rlaPhase1PassPMF_nil {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (tr : List (α × Bool)) :
    rlaPhase1PassPMF f c B θ [] tr = PMF.pure tr := by rfl

theorem rlaPhase1PassPMF_cons {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (e : α) (rest : List α)
    (tr : List (α × Bool)) :
    rlaPhase1PassPMF f c B θ (e :: rest) tr =
      (rlaPhase1StepPMF f c B θ e tr).bind (rlaPhase1PassPMF f c B θ rest) := by rfl

theorem rlaPhase1PassPMF_append {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (xs ys : List α) (tr : List (α × Bool)) :
    rlaPhase1PassPMF f c B θ (xs ++ ys) tr =
      (rlaPhase1PassPMF f c B θ xs tr).bind (rlaPhase1PassPMF f c B θ ys) := by
  induction xs generalizing tr with
  | nil => simp [rlaPhase1PassPMF_nil]
  | cons e rest ih =>
      simp only [List.cons_append, rlaPhase1PassPMF_cons, PMF.bind_bind]
      congr 1; funext t; exact ih t

@[simp] theorem rlaPhase1LoopPMF_zero {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) :
    rlaPhase1LoopPMF f c B Γ ε' u 0 = PMF.pure [] := by rfl

theorem rlaPhase1LoopPMF_succ {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (k : ℕ) :
    rlaPhase1LoopPMF f c B Γ ε' u (k + 1) =
      (rlaPhase1LoopPMF f c B Γ ε' u k).bind
        (rlaPhase1PassPMF f c B (rlaTheta Γ ε' B k) u) := by rfl

theorem rlaPhase1PMF_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) :
    rlaPhase1PMF f c B Γ ε' u = rlaPhase1LoopPMF f c B Γ ε' u (rlaNumIters ε') := by rfl

@[simp] theorem rlaPhase2Scan_zero {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u : List α) (tr : List (α × Bool))
    (best : Finset α × ℝ) :
    rlaPhase2Scan f c B ε' u tr 0 best = best := by rfl

theorem rlaPhase2Scan_succ {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u : List α) (tr : List (α × Bool))
    (n : ℕ) (best : Finset α × ℝ) :
    rlaPhase2Scan f c B ε' u tr (n + 1) best =
      let prev := rlaPhase2Scan f c B ε' u tr n best
      let (cand, v) := bestAdd f c B u (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr)
      if prev.2 < v then (cand, v) else prev := by rfl

theorem rlaPhase2Best_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u : List α) (S' : Finset α)
    (tr : List (α × Bool)) :
    rlaPhase2Best f c B ε' u S' tr =
      let Γ := f S'
      let Sj := rlaCurSet tr
      let vSj := f Sj
      let best0 := if Γ < vSj then (Sj, vSj) else (S', Γ)
      (rlaPhase2Scan f c B ε' u tr (rlaDelta ε' + 1) best0).1 := by rfl

theorem rlaAlg_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) :
    rlaAlg f c B xs ε =
      (larAlg f c B larP larP_le_one larAlpha xs).bind fun S' =>
        PMF.map (rlaPhase2Best f c B (rlaEps' ε) xs.eraseDups S')
          (rlaPhase1PMF f c B (f S') (rlaEps' ε) xs.eraseDups) := by rfl

/-- Randomized query program for one Phase 1 pass of Algorithm 4 (`RLA`), caching `f(S_j)`. -/
noncomputable def rlaPhase1PassProg {α : Type} [DecidableEq α]
    (c : α → ℝ) (B θ : ℝ) :
    List α → List (α × Bool) × ℝ → RandValProg α (List (α × Bool) × ℝ)
  | [], st => pure st
  | e :: rest, (tr, vS) => do
      let S := rlaCurSet tr
      if e ∉ rlaCandList tr ∧ modularSum c S + c e ≤ B then
        let vS' ← askVal (insert e S)
        if θ ≤ (vS' - vS) / c e then
          let b ← flipCoin fairCoin fairCoin_le_one
          let next := if b then (tr ++ [(e, true)], vS') else (tr ++ [(e, false)], vS)
          rlaPhase1PassProg c B θ rest next
        else
          rlaPhase1PassProg c B θ rest (tr, vS)
      else
        rlaPhase1PassProg c B θ rest (tr, vS)

/-- Randomized query program for `k` Phase 1 threshold iterations of Algorithm 4 (`RLA`). -/
noncomputable def rlaPhase1LoopProg {α : Type} [DecidableEq α]
    (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) : ℕ → RandValProg α (List (α × Bool) × ℝ)
  | 0 => askVal ∅ >>= fun v0 => pure ([], v0)
  | k + 1 =>
      rlaPhase1LoopProg c B Γ ε' u k >>= fun st =>
        rlaPhase1PassProg c B (rlaTheta Γ ε' B k) u st

/-- Randomized query program for Phase 2 scan of Algorithm 4 (`RLA`). -/
noncomputable def rlaPhase2ScanProg {α : Type} [DecidableEq α]
    (c : α → ℝ) (B ε' : ℝ) (u : List α) (tr : List (α × Bool)) :
    ℕ → Finset α × ℝ → RandValProg α (Finset α × ℝ)
  | 0, best => pure best
  | n + 1, best => do
      let prev ← rlaPhase2ScanProg c B ε' u tr n best
      let (cand, v) ← bestAddM askVal c B u (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr)
      pure (if prev.2 < v then (cand, v) else prev)

/-- Randomized value-oracle query program for Algorithm 4 (`RLA`) in `RandValProg α (Finset α)`. -/
noncomputable def rlaProg {α : Type} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) : RandValProg α (Finset α) := do
  let u := xs.eraseDups
  let ε' := rlaEps' ε
  let S' ← larProg c B larP larP_le_one larAlpha xs
  let Γ ← askVal S'
  let (tr, vSj) ← rlaPhase1LoopProg c B Γ ε' u (rlaNumIters ε')
  let best0 := if Γ < vSj then (rlaCurSet tr, vSj) else (S', Γ)
  let res ← rlaPhase2ScanProg c B ε' u tr (rlaDelta ε' + 1) best0
  pure res.1

/-! ## Finite support, invariants, and feasibility of `RLA` -/

theorem rlaPhase1StepPMF_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (e : α) (tr : List (α × Bool)) :
    (rlaPhase1StepPMF f c B θ e tr).support.Finite := by
  unfold rlaPhase1StepPMF
  dsimp only
  split_ifs
  · rw [PMF.support_map]; exact (Set.toFinite _).image _
  · simp

theorem rlaPhase1PassPMF_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (rem : List α) (tr : List (α × Bool)) :
    (rlaPhase1PassPMF f c B θ rem tr).support.Finite := by
  induction rem generalizing tr with
  | nil => simp [rlaPhase1PassPMF]
  | cons e rest ih =>
      rw [rlaPhase1PassPMF_cons, PMF.support_bind]
      exact (rlaPhase1StepPMF_support_finite f c B θ e tr).biUnion fun t _ => ih t

theorem rlaPhase1LoopPMF_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (k : ℕ) :
    (rlaPhase1LoopPMF f c B Γ ε' u k).support.Finite := by
  induction k with
  | zero => simp [rlaPhase1LoopPMF]
  | succ k ih =>
      rw [rlaPhase1LoopPMF_succ, PMF.support_bind]
      exact ih.biUnion fun tr _ => rlaPhase1PassPMF_support_finite f c B _ u tr

theorem rlaPhase1PMF_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) :
    (rlaPhase1PMF f c B Γ ε' u).support.Finite :=
  rlaPhase1LoopPMF_support_finite ..

theorem rlaAlg_support_finite {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) :
    (rlaAlg f c B xs ε).support.Finite := by
  rw [rlaAlg_eq, PMF.support_bind]
  exact (larAlg_support_finite ..).biUnion fun S' _ => by
    rw [PMF.support_map]
    exact (rlaPhase1PMF_support_finite ..).image _

private theorem rlaPhase1StepPMF_support_spec {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B θ : ℝ} {u : List α} {e : α} {tr tr' : List (α × Bool)}
    (he_u : e ∈ u) (hnodup : (rlaCandList tr).Nodup)
    (hsub : (rlaCandList tr).toFinset ⊆ u.toFinset)
    (hcost : modularSum c (rlaCurSet tr) ≤ B)
    (hmem : tr' ∈ (rlaPhase1StepPMF f c B θ e tr).support) :
    (rlaCandList tr').Nodup ∧
    (rlaCandList tr').toFinset ⊆ u.toFinset ∧
    modularSum c (rlaCurSet tr') ≤ B := by
  rw [rlaPhase1StepPMF_eq] at hmem
  dsimp only at hmem
  split_ifs at hmem with hcond
  · rw [PMF.support_map, Set.mem_image] at hmem
    obtain ⟨b, _, rfl⟩ := hmem
    have hcand : rlaCandList (tr ++ [(e, b)]) = rlaCandList tr ++ [e] := by
      simp [rlaCandList]
    have hnodup' : (rlaCandList (tr ++ [(e, b)])).Nodup := by
      rw [hcand]
      exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton e,
        fun a ha x hx => by rw [List.mem_singleton.mp hx]; intro h; exact hcond.1 (h ▸ ha)⟩
    have hsub' : (rlaCandList (tr ++ [(e, b)])).toFinset ⊆ u.toFinset := by
      intro x hx
      rw [hcand, List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
      rcases hx with h1 | rfl
      · exact hsub (List.mem_toFinset.mpr h1)
      · exact List.mem_toFinset.mpr he_u
    have hcost' : modularSum c (rlaCurSet (tr ++ [(e, b)])) ≤ B := by
      rw [rlaCurSet_append_singleton]
      cases b with
      | false => simpa using hcost
      | true =>
          simp only [↓reduceIte]
          have heS : e ∉ rlaCurSet tr := fun h =>
            hcond.1 (List.mem_toFinset.mp (rlaCurSet_subset_candList tr h))
          unfold modularSum
          rw [Finset.sum_insert heS]
          have := hcond.2.1
          unfold modularSum at this
          linarith
    exact ⟨hnodup', hsub', hcost'⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨hnodup, hsub, hcost⟩

private theorem rlaPhase1PassPMF_support_spec {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B θ : ℝ} {u rem : List α} {tr tr' : List (α × Bool)}
    (hrem : ∀ e ∈ rem, e ∈ u) (hnodup : (rlaCandList tr).Nodup)
    (hsub : (rlaCandList tr).toFinset ⊆ u.toFinset)
    (hcost : modularSum c (rlaCurSet tr) ≤ B)
    (hmem : tr' ∈ (rlaPhase1PassPMF f c B θ rem tr).support) :
    (rlaCandList tr').Nodup ∧
    (rlaCandList tr').toFinset ⊆ u.toFinset ∧
    modularSum c (rlaCurSet tr') ≤ B := by
  induction rem generalizing tr with
  | nil =>
      rw [rlaPhase1PassPMF_nil, PMF.support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact ⟨hnodup, hsub, hcost⟩
  | cons e rest ih =>
      rw [rlaPhase1PassPMF_cons, PMF.support_bind, Set.mem_iUnion₂] at hmem
      obtain ⟨tr1, h1, h2⟩ := hmem
      obtain ⟨hn1, hs1, hc1⟩ :=
        rlaPhase1StepPMF_support_spec (u := u) (hrem e List.mem_cons_self) hnodup hsub hcost h1
      exact ih (fun x hx => hrem x (List.mem_cons_of_mem _ hx)) hn1 hs1 hc1 h2

/-- Support invariant of Phase 1 of Algorithm 4 (`RLA`): every supported trace has a `Nodup`
candidate list inside `u` and a feasible final set `c(S_j) ≤ B`. -/
theorem rlaPhase1_support_spec {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε' : ℝ} {u : List α} (hB : 0 ≤ B) :
    ∀ k tr, tr ∈ (rlaPhase1LoopPMF f c B Γ ε' u k).support →
      (rlaCandList tr).Nodup ∧ (rlaCandList tr).toFinset ⊆ u.toFinset ∧
        modularSum c (rlaCurSet tr) ≤ B := by
  intro k
  induction k with
  | zero =>
      intro tr hmem
      rw [rlaPhase1LoopPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      exact ⟨by simp [rlaCandList], by simp [rlaCandList], by simp [modularSum, hB]⟩
  | succ k ih =>
      intro tr hmem
      rw [rlaPhase1LoopPMF_succ, PMF.support_bind, Set.mem_iUnion₂] at hmem
      obtain ⟨tr0, h0, h1⟩ := hmem
      obtain ⟨hn0, hs0, hc0⟩ := ih tr0 h0
      exact rlaPhase1PassPMF_support_spec (u := u) (fun _ h => h) hn0 hs0 hc0 h1

private theorem rlaPhase2Scan_props {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u : List α) (tr : List (α × Bool))
    (n : ℕ) (best : Finset α)
    (hbest_sub : best ⊆ u.toFinset) (hbest_cost : modularSum c best ≤ B)
    (hS_sub : rlaCurSet tr ⊆ u.toFinset) (hS_cost : modularSum c (rlaCurSet tr) ≤ B)
    (hc_pos : ∀ e ∈ u, 0 < c e) :
    let res := rlaPhase2Scan f c B ε' u tr n (best, f best)
    res.2 = f res.1 ∧ res.1 ⊆ u.toFinset ∧ modularSum c res.1 ≤ B ∧ f best ≤ res.2 := by
  induction n with
  | zero =>
      dsimp only; rw [rlaPhase2Scan_zero]
      exact ⟨rfl, hbest_sub, hbest_cost, le_rfl⟩
  | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      dsimp only; rw [rlaPhase2Scan_succ]
      set prev := rlaPhase2Scan f c B ε' u tr n (best, f best)
      set cand := bestAdd f c B u (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr)
      have hcand_snd : cand.2 = f cand.1 := bestAdd_snd f c B u _
      have hp_sub : rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr ⊆ u.toFinset :=
        (rlaPrefixBest_subset_curSet ..).trans hS_sub
      have hp_cost : modularSum c (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr) ≤ B :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (rlaPrefixBest_subset_curSet ..)
          fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hS_sub he)))) hS_cost
      have hcand_feas := bestAdd_feasible f c B hp_sub hp_cost
      dsimp only [prev, cand]
      split_ifs with hlt
      · exact ⟨hcand_snd, hcand_feas.1, hcand_feas.2, le_trans h4 (le_of_lt hlt)⟩
      · exact ⟨h1, h2, h3, h4⟩

/-- Upper bound on the objective value of `rlaPhase2Best` from bounds on `S'`, `S_j`, and each
Phase 2 bracket candidate. -/
theorem rlaPhase2Best_le {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε' M : ℝ} {u : List α} {S' : Finset α}
    {tr : List (α × Bool)}
    (hS' : f S' ≤ M) (hSj : f (rlaCurSet tr) ≤ M)
    (hadd : ∀ n < rlaDelta ε' + 1,
      (bestAdd f c B u (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr)).2 ≤ M) :
    f (rlaPhase2Best f c B ε' u S' tr) ≤ M := by
  have hscan : ∀ n (best : Finset α × ℝ),
      best.2 = f best.1 → best.2 ≤ M →
      (∀ k < n, (bestAdd f c B u (rlaPrefixBest c (ε' * B * (1 + ε') ^ k) tr)).2 ≤ M) →
      let res := rlaPhase2Scan f c B ε' u tr n best
      res.2 = f res.1 ∧ res.2 ≤ M := by
    intro n best hb1 hb2 hlt
    induction n with
    | zero => dsimp only; rw [rlaPhase2Scan_zero]; exact ⟨hb1, hb2⟩
    | succ n ih =>
        obtain ⟨h1, h2⟩ := ih (fun k hk => hlt k (Nat.lt_succ_of_lt hk))
        dsimp only; rw [rlaPhase2Scan_succ]
        have hbn := hlt n (Nat.lt_succ_self n)
        have hsn := bestAdd_snd f c B u (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr)
        dsimp only
        split_ifs
        · exact ⟨hsn, hbn⟩
        · exact ⟨h1, h2⟩
  rw [rlaPhase2Best_eq]
  set best0 : Finset α × ℝ :=
    if f S' < f (rlaCurSet tr) then (rlaCurSet tr, f (rlaCurSet tr)) else (S', f S')
  have hb1 : best0.2 = f best0.1 := by dsimp only [best0]; split_ifs <;> rfl
  have hb2 : best0.2 ≤ M := by
    dsimp only [best0]; split_ifs
    · exact hSj
    · exact hS'
  have hres := hscan (rlaDelta ε' + 1) best0 hb1 hb2 hadd
  rw [← hres.1]; exact hres.2

/-- Feasibility of Algorithm 4 (`RLA`): every output in the support of `rlaAlg` satisfies
`S ⊆ V` and `c(S) ≤ B`. -/
theorem rlaAlg_feasible {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hB : 0 ≤ B) (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B)
    {S : Finset α} (hS : S ∈ (rlaAlg f c B xs ε).support) :
    S ⊆ xs.toFinset ∧ modularSum c S ≤ B := by
  rw [rlaAlg_eq, PMF.support_bind, Set.mem_iUnion₂] at hS
  obtain ⟨S', hS', hmap⟩ := hS
  rw [PMF.support_map, Set.mem_image] at hmap
  obtain ⟨tr, htr, rfl⟩ := hmap
  have hu_eq : xs.eraseDups.toFinset = xs.toFinset := by ext e; simp
  have hc_u : ∀ e ∈ xs.eraseDups, 0 < c e := fun e he => hc_pos e (List.mem_eraseDups.mp he)
  have hS'_feas : S' ⊆ xs.eraseDups.toFinset ∧ modularSum c S' ≤ B := by
    have h := larAlg_feasible f hB hc_pos hc_le hS'
    rwa [← hu_eq] at h
  have htr_spec := rlaPhase1_support_spec (f := f) (c := c) (B := B) (Γ := f S')
    (ε' := rlaEps' ε) (u := xs.eraseDups) hB (rlaNumIters (rlaEps' ε)) tr htr
  have hcur_sub : rlaCurSet tr ⊆ xs.eraseDups.toFinset :=
    (rlaCurSet_subset_candList tr).trans htr_spec.2.1
  set best0 : Finset α := if f S' < f (rlaCurSet tr) then rlaCurSet tr else S'
  have hb0_sub : best0 ⊆ xs.eraseDups.toFinset := by
    dsimp only [best0]; split_ifs
    · exact hcur_sub
    · exact hS'_feas.1
  have hb0_cost : modularSum c best0 ≤ B := by
    dsimp only [best0]; split_ifs
    · exact htr_spec.2.2
    · exact hS'_feas.2
  have hscan := rlaPhase2Scan_props f c B (rlaEps' ε) xs.eraseDups tr
    (rlaDelta (rlaEps' ε) + 1) best0 hb0_sub hb0_cost hcur_sub htr_spec.2.2 hc_u
  have heq : rlaPhase2Best f c B (rlaEps' ε) xs.eraseDups S' tr =
      (rlaPhase2Scan f c B (rlaEps' ε) xs.eraseDups tr
        (rlaDelta (rlaEps' ε) + 1) (best0, f best0)).1 := by
    rw [rlaPhase2Best_eq]
    dsimp only [best0]
    split_ifs <;> rfl
  rw [heq, ← hu_eq]
  exact ⟨hscan.2.1, hscan.2.2.1⟩

/-! ## Marginal inclusion bound `Pr[e ∈ S_j] ≤ 1 / 2` -/

/-- Exact martingale invariance of the marginal inclusion potential across a single Phase 1 pass. -/
theorem rlaPhase1PassPMF_marginal_martingale {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (x : α) (rem : List α) (tr : List (α × Bool)) :
    pmfExpect (rlaPhase1PassPMF f c B θ rem tr)
      (fun t => if x ∈ rlaCurSet t then (1 : ℝ) else if x ∈ rlaCandList t then 0 else 1 / 2) =
    if x ∈ rlaCurSet tr then 1 else if x ∈ rlaCandList tr then 0 else 1 / 2 := by
  let g : List (α × Bool) → ℝ := fun t =>
    if x ∈ rlaCurSet t then 1 else if x ∈ rlaCandList t then 0 else 1 / 2
  have hstep : ∀ e t, pmfExpect (rlaPhase1StepPMF f c B θ e t) g = g t := by
    intro e t
    rw [rlaPhase1StepPMF_eq]
    dsimp only
    split_ifs with hcond
    · rw [pmfExpect_map _ (Set.toFinite _), pmfExpect_coinPMF, fairCoin_coe]
      by_cases hxe : x = e
      · subst hxe
        have hxS : x ∉ rlaCurSet t := fun h =>
          hcond.1 (List.mem_toFinset.mp (rlaCurSet_subset_candList t h))
        have hgt : g (t ++ [(x, true)]) = 1 := by
          simp [g, rlaCurSet_append_singleton]
        have hgf : g (t ++ [(x, false)]) = 0 := by
          simp [g, rlaCurSet_append_singleton, rlaCandList, hxS]
        have hg0 : g t = 1 / 2 := by simp [g, hxS, hcond.1]
        rw [hgt, hgf, hg0]; ring
      · have hgt : g (t ++ [(e, true)]) = g t := by
          simp [g, rlaCurSet_append_singleton, rlaCandList, hxe]
        have hgf : g (t ++ [(e, false)]) = g t := by
          simp [g, rlaCurSet_append_singleton, rlaCandList, hxe]
        rw [hgt, hgf]; ring
    · rw [pmfExpect_pure]
  induction rem generalizing tr with
  | nil => rw [rlaPhase1PassPMF_nil, pmfExpect_pure]
  | cons e rest ih =>
      rw [rlaPhase1PassPMF_cons, pmfExpect_bind _ _ (rlaPhase1StepPMF_support_finite ..)
        (fun _ _ => rlaPhase1PassPMF_support_finite ..)]
      calc pmfExpect (rlaPhase1StepPMF f c B θ e tr)
            (fun t => pmfExpect (rlaPhase1PassPMF f c B θ rest t) g)
          = pmfExpect (rlaPhase1StepPMF f c B θ e tr) g :=
            pmfExpect_congr_on_support _ (rlaPhase1StepPMF_support_finite ..) fun t _ => ih t
        _ = g tr := hstep e tr

/-- Every element `x` enters the final Phase 1 set `S_j` with probability at most `1 / 2`. -/
theorem rlaPhase1_marginal_le_half {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (x : α) :
    ∀ k, pmfExpect (rlaPhase1LoopPMF f c B Γ ε' u k)
      (fun tr => if x ∈ rlaCurSet tr then (1 : ℝ) else 0) ≤ 1 / 2 := by
  let g : List (α × Bool) → ℝ := fun tr =>
    if x ∈ rlaCurSet tr then 1 else if x ∈ rlaCandList tr then 0 else 1 / 2
  have hloop : ∀ k, pmfExpect (rlaPhase1LoopPMF f c B Γ ε' u k) g = 1 / 2 := by
    intro k
    induction k with
    | zero => rw [rlaPhase1LoopPMF_zero, pmfExpect_pure]; simp [g, rlaCandList]
    | succ k ih =>
        rw [rlaPhase1LoopPMF_succ, pmfExpect_bind _ _ (rlaPhase1LoopPMF_support_finite ..)
          (fun _ _ => rlaPhase1PassPMF_support_finite ..)]
        calc pmfExpect _ _ = pmfExpect (rlaPhase1LoopPMF f c B Γ ε' u k) g :=
              pmfExpect_congr_on_support _ (rlaPhase1LoopPMF_support_finite ..) fun t _ =>
                rlaPhase1PassPMF_marginal_martingale f c B _ x u t
          _ = 1 / 2 := ih
  intro k
  rw [← hloop k]
  refine pmfExpect_mono_on_support _ (rlaPhase1LoopPMF_support_finite ..) fun tr _ => ?_
  dsimp only [g]
  split_ifs <;> norm_num

/-! ## Lemma 5 (`lem:rla1`, `main.tex:488-512`) -/

/-- Set `O_{≤ i} = {e ∈ O : τ(e) ≤ i}` from Lemma 5 (`main.tex:489`). -/
def rlaO_le {α : Type*} [DecidableEq α] (O : Finset α) (tr : List (α × Bool)) (i : ℕ) :
    Finset α :=
  O ∩ ((tr.take i).map Prod.fst).toFinset

/-- Indicator `X_e` from Lemma 5 (`main.tex:491-496`): `1` iff `e ∈ O_{≤ i} \ S_i` or
`e ∈ S_i \ O`. -/
def rlaX {α : Type*} [DecidableEq α] (O : Finset α) (tr : List (α × Bool)) (i : ℕ) (e : α) : ℝ :=
  if e ∈ rlaO_le O tr i \ rlaPrefixSet tr i ∨ e ∈ rlaPrefixSet tr i \ O then 1 else 0

/-- Indicator `Y_e` from Lemma 5 (`main.tex:498-503`): `1` iff `e ∈ O_{≤ i} \ (S_i ∪ {r})` or
`e ∈ S_i \ (O \ {r})`. -/
def rlaY {α : Type*} [DecidableEq α] (O : Finset α) (r : α) (tr : List (α × Bool)) (i : ℕ)
    (e : α) : ℝ :=
  if e ∈ rlaO_le O tr i \ insert r (rlaPrefixSet tr i) ∨
      e ∈ rlaPrefixSet tr i \ O.erase r then 1 else 0

theorem rlaY_eq_rlaX_erase {α : Type*} [DecidableEq α]
    (O : Finset α) (r : α) (tr : List (α × Bool)) (i : ℕ) (e : α) :
    rlaY O r tr i e = rlaX (O.erase r) tr i e := by
  unfold rlaY rlaX rlaO_le
  apply if_congr _ rfl rfl
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
  tauto

/-- Signed martingale potential `M_A(tr, i) = f(S_i) - ∑_{e ∈ V} X_e(A, tr, i) * f(e | S^{<e})`. -/
private def rlaMartingale {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (V A : Finset α) (tr : List (α × Bool)) (i : ℕ) : ℝ :=
  f (rlaPrefixSet tr i) - ∑ e ∈ V, rlaX A tr i e * marginalGain f (rlaBeforeSet tr e) e

private theorem rlaMartingale_append_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (V A : Finset α) (tr : List (α × Bool)) (e : α) (b : Bool) (i : ℕ)
    (heV : e ∈ V) (he_not : e ∉ rlaCandList tr) :
    rlaMartingale f V A (tr ++ [(e, b)]) i =
      rlaMartingale f V A tr i +
        if tr.length < i then
          if e ∈ A then
            if b then marginalGain f (rlaCurSet tr) e else -marginalGain f (rlaCurSet tr) e
          else 0
        else 0 := by
  unfold rlaMartingale
  by_cases hlt : tr.length < i
  · simp only [hlt, ↓reduceIte]
    have hcur_eq : rlaPrefixSet tr i = rlaCurSet tr :=
      rlaPrefixSet_eq_curSet_of_ge (le_of_lt hlt)
    have htake_eq : (tr ++ [(e, b)]).take i = tr ++ [(e, b)] :=
      List.take_of_length_le (by simp; omega)
    have htake_old : tr.take i = tr := List.take_of_length_le (le_of_lt hlt)
    have hnewS : rlaPrefixSet (tr ++ [(e, b)]) i =
        if b then insert e (rlaCurSet tr) else rlaCurSet tr :=
      rlaPrefixSet_append_of_gt tr e b hlt
    have hf_diff : f (rlaPrefixSet (tr ++ [(e, b)]) i) - f (rlaPrefixSet tr i) =
        if b then marginalGain f (rlaCurSet tr) e else 0 := by
      rw [hnewS, hcur_eq]
      cases b <;> simp [marginalGain]
    -- Compare every term `x ∈ V` of the sum!
    have hterm_ne : ∀ x ∈ V, x ≠ e →
        rlaX A (tr ++ [(e, b)]) i x * marginalGain f (rlaBeforeSet (tr ++ [(e, b)]) x) x =
          rlaX A tr i x * marginalGain f (rlaBeforeSet tr x) x := by
      intro x _ hxe
      have hX_eq : rlaX A (tr ++ [(e, b)]) i x = rlaX A tr i x := by
        unfold rlaX rlaO_le
        rw [htake_eq, htake_old, hnewS, hcur_eq]
        cases b <;> simp [hxe]
      by_cases hxU : x ∈ rlaCandList tr
      · rw [hX_eq, rlaBeforeSet_append_of_mem tr e b hxU]
      · have hX0 : rlaX A tr i x = 0 := by
          unfold rlaX rlaO_le
          rw [htake_old, hcur_eq]
          have hxS : x ∉ rlaCurSet tr := fun h =>
            hxU (List.mem_toFinset.mp (rlaCurSet_subset_candList tr h))
          have hxU' : x ∉ (tr.map Prod.fst).toFinset := by simpa [rlaCandList] using hxU
          simp [hxS, hxU']
        rw [hX_eq, hX0, zero_mul, zero_mul]
    have hsum_diff :
        (∑ x ∈ V, rlaX A (tr ++ [(e, b)]) i x *
          marginalGain f (rlaBeforeSet (tr ++ [(e, b)]) x) x) -
        (∑ x ∈ V, rlaX A tr i x * marginalGain f (rlaBeforeSet tr x) x) =
        rlaX A (tr ++ [(e, b)]) i e * marginalGain f (rlaCurSet tr) e := by
      rw [← Finset.add_sum_erase _ _ heV, ← Finset.add_sum_erase _ _ heV]
      have hrest :
          ∑ x ∈ V.erase e,
            rlaX A (tr ++ [(e, b)]) i x * marginalGain f (rlaBeforeSet (tr ++ [(e, b)]) x) x =
          ∑ x ∈ V.erase e,
            rlaX A tr i x * marginalGain f (rlaBeforeSet tr x) x :=
        Finset.sum_congr rfl fun x hx =>
          hterm_ne x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
      have he_old0 : rlaX A tr i e = 0 := by
        unfold rlaX rlaO_le; rw [htake_old, hcur_eq]
        have heS : e ∉ rlaCurSet tr := fun h =>
          he_not (List.mem_toFinset.mp (rlaCurSet_subset_candList tr h))
        have heU' : e ∉ (tr.map Prod.fst).toFinset := by simpa [rlaCandList] using he_not
        simp [heS, heU']
      rw [hrest, he_old0, zero_mul, rlaBeforeSet_append_self tr e b he_not]; ring
    have he_newX : rlaX A (tr ++ [(e, b)]) i e =
        if e ∈ A then (if b then 0 else 1) else (if b then 1 else 0) := by
      unfold rlaX rlaO_le; rw [htake_eq, hnewS]
      have heS : e ∉ rlaCurSet tr := fun h =>
        he_not (List.mem_toFinset.mp (rlaCurSet_subset_candList tr h))
      cases b <;> by_cases heA : e ∈ A <;> simp [heA, heS]
    rw [he_newX] at hsum_diff
    by_cases heA : e ∈ A <;> cases b <;>
      simp only [heA, ↓reduceIte, Bool.false_eq_true] at hf_diff hsum_diff ⊢ <;> linarith
  · simp only [hlt, ↓reduceIte, add_zero]
    have hle : i ≤ tr.length := Nat.le_of_not_lt hlt
    have htake : (tr ++ [(e, b)]).take i = tr.take i := List.take_append_of_le_length hle
    have hS : rlaPrefixSet (tr ++ [(e, b)]) i = rlaPrefixSet tr i :=
      rlaPrefixSet_append_of_le tr (e, b) hle
    rw [hS]; congr 1
    apply Finset.sum_congr rfl; intro x _
    have hX_eq : rlaX A (tr ++ [(e, b)]) i x = rlaX A tr i x := by
      unfold rlaX rlaO_le; rw [htake, hS]
    by_cases hxU : x ∈ rlaCandList tr
    · rw [hX_eq, rlaBeforeSet_append_of_mem tr e b hxU]
    · have hX0 : rlaX A tr i x = 0 := by
        unfold rlaX rlaO_le
        have hxS : x ∉ rlaPrefixSet tr i := fun h =>
          hxU (List.mem_toFinset.mp
            (rlaCurSet_subset_candList tr (rlaPrefixSet_subset_curSet tr i h)))
        have hxTake : x ∉ ((tr.take i).map Prod.fst).toFinset := fun h => by
          rw [List.mem_toFinset, List.mem_map] at h
          obtain ⟨p, hp, rfl⟩ := h
          exact hxU (List.mem_map.mpr ⟨p, List.mem_of_mem_take hp, rfl⟩)
        simp only [Finset.mem_sdiff, Finset.mem_inter, hxS, hxTake, and_false, false_and,
          or_self, ↓reduceIte]
      rw [hX_eq, hX0, zero_mul, zero_mul]

private theorem rlaStopTAux_le_length {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (acc : Finset α) (tr : List (α × Bool)) :
    rlaStopTAux c B r acc tr ≤ tr.length := by
  induction tr generalizing acc with
  | nil => simp [rlaStopTAux]
  | cons p rest ih =>
      rcases p with ⟨u, b⟩
      simp only [rlaStopTAux, List.length_cons]
      by_cases h : B - c r < modularSum c (insert u acc)
      · simp only [h, ↓reduceIte]; exact Nat.zero_le _
      · simp only [h, ↓reduceIte]; exact Nat.add_le_add_right (ih _) 1

/-- The stopping index `rlaStopT` is bounded by `tr.length`. -/
theorem rlaStopT_le_length {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (tr : List (α × Bool)) :
    rlaStopT c B r tr ≤ tr.length :=
  rlaStopTAux_le_length c B r ∅ tr

private theorem rlaStopTAux_spec {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (acc : Finset α) (tr : List (α × Bool)) :
    (∀ i (hi : i < tr.length), i < rlaStopTAux c B r acc tr →
      modularSum c (insert tr[i].1 (acc ∪ rlaPrefixSet tr i)) ≤ B - c r) ∧
    (∀ (h : rlaStopTAux c B r acc tr < tr.length),
      B - c r < modularSum c (insert tr[rlaStopTAux c B r acc tr].1
        (acc ∪ rlaPrefixSet tr (rlaStopTAux c B r acc tr)))) := by
  induction tr generalizing acc with
  | nil => exact ⟨fun _ hi => by simp at hi, fun h => by simp [rlaStopTAux] at h⟩
  | cons p rest ih =>
      rcases p with ⟨u, b⟩
      have hpref_succ : ∀ j, acc ∪ rlaPrefixSet ((u, b) :: rest) (j + 1) =
          (if b then insert u acc else acc) ∪ rlaPrefixSet rest j := fun j => by
        cases b <;> ext x <;> simp [rlaPrefixSet]
      simp only [rlaStopTAux]
      by_cases hlt : B - c r < modularSum c (insert u acc)
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun i _ hi => by omega, fun _ => by simpa [rlaPrefixSet] using hlt⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨ih1, ih2⟩ := ih (if b then insert u acc else acc)
        refine ⟨fun i hi hlti => ?_, fun hlti => ?_⟩
        · cases i with
          | zero => simpa [rlaPrefixSet] using le_of_not_gt hlt
          | succ j =>
              rw [hpref_succ j]
              exact ih1 j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hlti)
        · rw [hpref_succ]; exact ih2 (Nat.lt_of_succ_lt_succ hlti)

/-- Exact specification of `rlaStopT` (`main.tex:483-485`): it is the least index `i < tr.length`
with `c(S_i ∪ {u_{i+1}}) > B - c(r)`, or `tr.length` if none exists. -/
theorem rlaStopT_spec {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (tr : List (α × Bool)) :
    (∀ i (hi : i < tr.length), i < rlaStopT c B r tr →
      modularSum c (insert tr[i].1 (rlaPrefixSet tr i)) ≤ B - c r) ∧
    (∀ (h : rlaStopT c B r tr < tr.length),
      B - c r < modularSum c (insert tr[rlaStopT c B r tr].1
        (rlaPrefixSet tr (rlaStopT c B r tr)))) := by
  simpa [rlaStopT] using rlaStopTAux_spec c B r ∅ tr

private theorem rlaStopTAux_append_eq {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (acc : Finset α) (tr : List (α × Bool)) (e : α) (b : Bool) :
    rlaStopTAux c B r acc (tr ++ [(e, b)]) =
      if rlaStopTAux c B r acc tr < tr.length then
        rlaStopTAux c B r acc tr
      else if B - c r < modularSum c (insert e (acc ∪ rlaCurSet tr)) then
        tr.length
      else
        tr.length + 1 := by
  induction tr generalizing acc with
  | nil => simp [rlaStopTAux]
  | cons p rest ih =>
      rcases p with ⟨u, bu⟩
      have hcur_cons : (if bu then insert u acc else acc) ∪ rlaCurSet rest =
          acc ∪ rlaCurSet ((u, bu) :: rest) := by
        cases bu <;> ext x <;> simp [rlaCurSet, rlaPrefixSet]
      simp only [List.cons_append, rlaStopTAux, List.length_cons]
      by_cases hlt : B - c r < modularSum c (insert u acc)
      · simp only [hlt, ↓reduceIte, Nat.zero_lt_succ]
      · simp only [hlt, ↓reduceIte]
        rw [ih (if bu then insert u acc else acc), hcur_cons]
        by_cases hsub : rlaStopTAux c B r (if bu then insert u acc else acc) rest < rest.length
        · have hsub' :
              rlaStopTAux c B r (if bu then insert u acc else acc) rest + 1 < rest.length + 1 := by
            omega
          simp only [hsub, hsub', ↓reduceIte]
        · have hsub' :
              ¬ rlaStopTAux c B r (if bu then insert u acc else acc) rest + 1 <
                rest.length + 1 := by
            omega
          simp only [hsub, hsub', ↓reduceIte]
          by_cases hc : B - c r < modularSum c (insert e (acc ∪ rlaCurSet ((u, bu) :: rest))) <;>
            simp only [hc, ↓reduceIte]

private theorem rlaStopT_append_eq {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (r : α) (tr : List (α × Bool)) (e : α) (b : Bool) :
    rlaStopT c B r (tr ++ [(e, b)]) =
      if rlaStopT c B r tr < tr.length then
        rlaStopT c B r tr
      else if B - c r < modularSum c (insert e (rlaCurSet tr)) then
        tr.length
      else
        tr.length + 1 := by
  unfold rlaStopT
  rw [rlaStopTAux_append_eq, Finset.empty_union]

private theorem rlaMartingale_expect_zero_fixed {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε' : ℝ} {u : List α} {V A : Finset α}
    (hf_empty : f ∅ = 0) (huV : u.toFinset ⊆ V) (i : ℕ) :
    ∀ k, pmfExpect (rlaPhase1LoopPMF f c B Γ ε' u k) (fun tr => rlaMartingale f V A tr i) = 0 := by
  have hstep : ∀ θ e, e ∈ V → ∀ tr,
      pmfExpect (rlaPhase1StepPMF f c B θ e tr) (fun t => rlaMartingale f V A t i) =
        rlaMartingale f V A tr i := by
    intro θ e heV tr
    rw [rlaPhase1StepPMF_eq]
    dsimp only
    split_ifs with hcond
    · rw [pmfExpect_map _ (Set.toFinite _), pmfExpect_coinPMF, fairCoin_coe]
      rw [rlaMartingale_append_eq f V A tr e true i heV hcond.1,
        rlaMartingale_append_eq f V A tr e false i heV hcond.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> ring
    · rw [pmfExpect_pure]
  have hpass : ∀ θ rem, (∀ e ∈ rem, e ∈ V) → ∀ tr,
      pmfExpect (rlaPhase1PassPMF f c B θ rem tr) (fun t => rlaMartingale f V A t i) =
        rlaMartingale f V A tr i := by
    intro θ rem
    induction rem with
    | nil => intro _ tr; rw [rlaPhase1PassPMF_nil, pmfExpect_pure]
    | cons e rest ih =>
        intro hrem tr
        rw [rlaPhase1PassPMF_cons, pmfExpect_bind _ _ (rlaPhase1StepPMF_support_finite ..)
          (fun _ _ => rlaPhase1PassPMF_support_finite ..)]
        calc pmfExpect _ _ =
              pmfExpect (rlaPhase1StepPMF f c B θ e tr) (fun t => rlaMartingale f V A t i) :=
              pmfExpect_congr_on_support _ (rlaPhase1StepPMF_support_finite ..) fun t _ =>
                ih (fun x hx => hrem x (List.mem_cons_of_mem _ hx)) t
          _ = rlaMartingale f V A tr i := hstep θ e (hrem e List.mem_cons_self) tr
  intro k
  induction k with
  | zero =>
      rw [rlaPhase1LoopPMF_zero, pmfExpect_pure]
      unfold rlaMartingale rlaX rlaO_le
      simp [hf_empty]
  | succ k ih =>
      rw [rlaPhase1LoopPMF_succ, pmfExpect_bind _ _ (rlaPhase1LoopPMF_support_finite ..)
        (fun _ _ => rlaPhase1PassPMF_support_finite ..)]
      calc pmfExpect _ _ =
            pmfExpect (rlaPhase1LoopPMF f c B Γ ε' u k) (fun tr => rlaMartingale f V A tr i) :=
            pmfExpect_congr_on_support _ (rlaPhase1LoopPMF_support_finite ..) fun tr _ =>
              hpass _ u (fun e he => huV (List.mem_toFinset.mpr he)) tr
        _ = 0 := ih

private theorem rlaMartingale_expect_zero_stopT {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε' : ℝ} {u : List α} {V A : Finset α} {r : α}
    (hf_empty : f ∅ = 0) (huV : u.toFinset ⊆ V) :
    ∀ k, pmfExpect (rlaPhase1LoopPMF f c B Γ ε' u k)
      (fun tr => rlaMartingale f V A tr (rlaStopT c B r tr)) = 0 := by
  have hstep : ∀ θ e, e ∈ V → ∀ tr,
      pmfExpect (rlaPhase1StepPMF f c B θ e tr)
        (fun t => rlaMartingale f V A t (rlaStopT c B r t)) =
      rlaMartingale f V A tr (rlaStopT c B r tr) := by
    intro θ e heV tr
    rw [rlaPhase1StepPMF_eq]
    dsimp only
    split_ifs with hcond
    · rw [pmfExpect_map _ (Set.toFinite _), pmfExpect_coinPMF, fairCoin_coe]
      rw [rlaStopT_append_eq c B r tr e true, rlaStopT_append_eq c B r tr e false]
      by_cases hlt : rlaStopT c B r tr < tr.length
      · simp only [hlt, ↓reduceIte]
        rw [rlaMartingale_append_eq f V A tr e true (rlaStopT c B r tr) heV hcond.1,
          rlaMartingale_append_eq f V A tr e false (rlaStopT c B r tr) heV hcond.1]
        have hn : ¬ tr.length < rlaStopT c B r tr := by omega
        simp only [hn, ↓reduceIte, add_zero]
        ring
      · have hTeq : rlaStopT c B r tr = tr.length := by
          have hle := rlaStopT_le_length c B r tr
          omega
        simp only [hlt, ↓reduceIte]
        by_cases hstop : B - c r < modularSum c (insert e (rlaCurSet tr))
        · simp only [hstop, ↓reduceIte]
          rw [rlaMartingale_append_eq f V A tr e true tr.length heV hcond.1,
            rlaMartingale_append_eq f V A tr e false tr.length heV hcond.1, hTeq]
          simp only [lt_irrefl, ↓reduceIte, add_zero]; ring
        · simp only [hstop, ↓reduceIte]
          rw [rlaMartingale_append_eq f V A tr e true (tr.length + 1) heV hcond.1,
            rlaMartingale_append_eq f V A tr e false (tr.length + 1) heV hcond.1]
          have hmt : rlaMartingale f V A tr (tr.length + 1) = rlaMartingale f V A tr tr.length := by
            unfold rlaMartingale rlaX rlaO_le
            have h1 : tr.take (tr.length + 1) = tr.take tr.length := by
              rw [List.take_of_length_le (by omega), List.take_length]
            have h2 : rlaPrefixSet tr (tr.length + 1) = rlaPrefixSet tr tr.length := by
              rw [rlaPrefixSet_eq_curSet_of_ge (by omega), rlaCurSet_eq]
            rw [h1, h2]
          rw [hmt, hTeq]
          simp only [Nat.lt_succ_self, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> ring
    · rw [pmfExpect_pure]
  have hpass : ∀ θ rem, (∀ e ∈ rem, e ∈ V) → ∀ tr,
      pmfExpect (rlaPhase1PassPMF f c B θ rem tr)
        (fun t => rlaMartingale f V A t (rlaStopT c B r t)) =
      rlaMartingale f V A tr (rlaStopT c B r tr) := by
    intro θ rem
    induction rem with
    | nil => intro _ tr; rw [rlaPhase1PassPMF_nil, pmfExpect_pure]
    | cons e rest ih =>
        intro hrem tr
        rw [rlaPhase1PassPMF_cons, pmfExpect_bind _ _ (rlaPhase1StepPMF_support_finite ..)
          (fun _ _ => rlaPhase1PassPMF_support_finite ..)]
        calc pmfExpect _ _ =
              pmfExpect (rlaPhase1StepPMF f c B θ e tr)
                (fun t => rlaMartingale f V A t (rlaStopT c B r t)) :=
              pmfExpect_congr_on_support _ (rlaPhase1StepPMF_support_finite ..) fun t _ =>
                ih (fun x hx => hrem x (List.mem_cons_of_mem _ hx)) t
          _ = rlaMartingale f V A tr (rlaStopT c B r tr) := hstep θ e (hrem e List.mem_cons_self) tr
  intro k
  induction k with
  | zero =>
      rw [rlaPhase1LoopPMF_zero, pmfExpect_pure]
      unfold rlaMartingale rlaX rlaO_le
      simp [hf_empty]
  | succ k ih =>
      rw [rlaPhase1LoopPMF_succ, pmfExpect_bind _ _ (rlaPhase1LoopPMF_support_finite ..)
        (fun _ _ => rlaPhase1PassPMF_support_finite ..)]
      calc pmfExpect _ _ =
            pmfExpect (rlaPhase1LoopPMF f c B Γ ε' u k)
              (fun tr => rlaMartingale f V A tr (rlaStopT c B r tr)) :=
            pmfExpect_congr_on_support _ (rlaPhase1LoopPMF_support_finite ..) fun tr _ =>
              hpass _ u (fun e he => huV (List.mem_toFinset.mpr he)) tr
        _ = 0 := ih

/-- **Lemma 5 (a)** (`lem:rla1`, `main.tex:506-507`):
For every index `i : ℕ` (and every Phase 1 threshold parameter `Γ`),
`E[f(S_i)] = E[∑_{e ∈ V} X_e * f(e | S^{<e})]`. -/
theorem rla_lemma_5_a {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε : ℝ} {xs : List α} (O : Finset α) (i : ℕ)
    (hf_empty : f ∅ = 0) :
    let μ := rlaPhase1PMF f c B Γ (rlaEps' ε) xs.eraseDups
    pmfExpect μ (fun tr => f (rlaPrefixSet tr i)) =
      pmfExpect μ (fun tr =>
        ∑ e ∈ xs.toFinset, rlaX O tr i e * marginalGain f (rlaBeforeSet tr e) e) := by
  have huV : xs.eraseDups.toFinset ⊆ xs.toFinset := by intro x hx; simpa using hx
  have h0 := rlaMartingale_expect_zero_fixed (f := f) (c := c) (B := B) (Γ := Γ)
    (ε' := rlaEps' ε) (u := xs.eraseDups) (V := xs.toFinset) (A := O) hf_empty huV i
    (rlaNumIters (rlaEps' ε))
  rw [← rlaPhase1PMF_eq] at h0
  unfold rlaMartingale at h0
  rw [pmfExpect_sub _ (rlaPhase1PMF_support_finite ..)] at h0
  linarith

/-- **Lemma 5 (b)** (`lem:rla1`, `main.tex:508-509`):
For every index `i : ℕ` and element `r : α`,
`E[f(S_i)] = E[∑_{e ∈ V} Y_e * f(e | S^{<e})]`. -/
theorem rla_lemma_5_b {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε : ℝ} {xs : List α} (O : Finset α) (r : α) (i : ℕ)
    (hf_empty : f ∅ = 0) :
    let μ := rlaPhase1PMF f c B Γ (rlaEps' ε) xs.eraseDups
    pmfExpect μ (fun tr => f (rlaPrefixSet tr i)) =
      pmfExpect μ (fun tr =>
        ∑ e ∈ xs.toFinset, rlaY O r tr i e * marginalGain f (rlaBeforeSet tr e) e) := by
  have h := rla_lemma_5_a (f := f) (c := c) (B := B) (Γ := Γ) (ε := ε) (xs := xs)
    (O.erase r) i hf_empty
  refine h.trans (pmfExpect_congr_on_support _ (rlaPhase1PMF_support_finite ..) fun tr _ => ?_)
  apply Finset.sum_congr rfl; intro e _
  rw [rlaY_eq_rlaX_erase]

/-- **Lemma 5 (a) at stopping time `T`** (`lem:rla1`, `main.tex:483-507`):
`E[f(S_T)] = E[∑_{e ∈ V} X_e(T) * f(e | S^{<e})]`. -/
theorem rla_lemma_5_a_stopT {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε : ℝ} {xs : List α} (O : Finset α) (r : α)
    (hf_empty : f ∅ = 0) :
    let μ := rlaPhase1PMF f c B Γ (rlaEps' ε) xs.eraseDups
    pmfExpect μ (fun tr => f (rlaPrefixSet tr (rlaStopT c B r tr))) =
      pmfExpect μ (fun tr =>
        ∑ e ∈ xs.toFinset,
          rlaX O tr (rlaStopT c B r tr) e * marginalGain f (rlaBeforeSet tr e) e) := by
  have huV : xs.eraseDups.toFinset ⊆ xs.toFinset := by intro x hx; simpa using hx
  have h0 := rlaMartingale_expect_zero_stopT (f := f) (c := c) (B := B) (Γ := Γ)
    (ε' := rlaEps' ε) (u := xs.eraseDups) (V := xs.toFinset) (A := O) (r := r) hf_empty huV
    (rlaNumIters (rlaEps' ε))
  rw [← rlaPhase1PMF_eq] at h0
  unfold rlaMartingale at h0
  rw [pmfExpect_sub _ (rlaPhase1PMF_support_finite ..)] at h0
  linarith

/-- **Lemma 5 (b) at stopping time `T`** (`lem:rla1`, `main.tex:483-509`):
`E[f(S_T)] = E[∑_{e ∈ V} Y_e(T) * f(e | S^{<e})]`. -/
theorem rla_lemma_5_b_stopT {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε : ℝ} {xs : List α} (O : Finset α) (r : α)
    (hf_empty : f ∅ = 0) :
    let μ := rlaPhase1PMF f c B Γ (rlaEps' ε) xs.eraseDups
    pmfExpect μ (fun tr => f (rlaPrefixSet tr (rlaStopT c B r tr))) =
      pmfExpect μ (fun tr =>
        ∑ e ∈ xs.toFinset,
          rlaY O r tr (rlaStopT c B r tr) e * marginalGain f (rlaBeforeSet tr e) e) := by
  have h := rla_lemma_5_a_stopT (f := f) (c := c) (B := B) (Γ := Γ) (ε := ε) (xs := xs)
    (O.erase r) r hf_empty
  refine h.trans (pmfExpect_congr_on_support _ (rlaPhase1PMF_support_finite ..) fun tr _ => ?_)
  apply Finset.sum_congr rfl; intro e _
  rw [rlaY_eq_rlaX_erase]

/-! ## Query-tree equivalence and `O(n log(1 / ε) / ε)` query complexity (Theorem 4) -/

private theorem evalRandProg_rlaPhase1LoopProg {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (k : ℕ) :
    evalRandProg f (rlaPhase1LoopProg c B Γ ε' u k) =
      PMF.map (fun tr => (tr, f (rlaCurSet tr))) (rlaPhase1LoopPMF f c B Γ ε' u k) := by
  have hpass_pair : ∀ θ rem tr,
      evalRandProg f (rlaPhase1PassProg c B θ rem (tr, f (rlaCurSet tr))) =
        PMF.map (fun t => (t, f (rlaCurSet t))) (rlaPhase1PassPMF f c B θ rem tr) := by
    intro θ rem
    induction rem with
    | nil => intro tr; simp [rlaPhase1PassProg, rlaPhase1PassPMF, PMF.map]
    | cons e rest ih =>
        intro tr
        simp only [rlaPhase1PassProg, rlaPhase1PassPMF_cons, rlaPhase1StepPMF_eq]
        by_cases h1 : e ∉ rlaCandList tr ∧ modularSum c (rlaCurSet tr) + c e ≤ B
        · rw [ite_eq_left h1, evalRandProg_bind, evalRandProg_askVal, PMF.pure_bind]
          by_cases h2 : θ ≤ marginalGain f (rlaCurSet tr) e / c e
          · have h2' : θ ≤ (f (insert e (rlaCurSet tr)) - f (rlaCurSet tr)) / c e := h2
            have hboth : e ∉ rlaCandList tr ∧ modularSum c (rlaCurSet tr) + c e ≤ B ∧
                θ ≤ marginalGain f (rlaCurSet tr) e / c e := ⟨h1.1, h1.2, h2⟩
            rw [ite_eq_left h2', ite_eq_left hboth, evalRandProg_bind, evalRandProg_flipCoin,
              PMF.map_bind, PMF.map, PMF.bind_bind]
            congr 1; funext b
            cases b with
            | true =>
                simp only [↓reduceIte, Function.comp_apply, PMF.pure_bind]
                have hcur : rlaCurSet (tr ++ [(e, true)]) = insert e (rlaCurSet tr) := by
                  simp [rlaCurSet_append_singleton]
                rw [← hcur]; exact ih (tr ++ [(e, true)])
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply, PMF.pure_bind]
                have hcur : rlaCurSet (tr ++ [(e, false)]) = rlaCurSet tr := by
                  simp [rlaCurSet_append_singleton]
                rw [← hcur]; exact ih (tr ++ [(e, false)])
          · have h2' : ¬ (θ ≤ (f (insert e (rlaCurSet tr)) - f (rlaCurSet tr)) / c e) := h2
            have hnb : ¬ (e ∉ rlaCandList tr ∧ modularSum c (rlaCurSet tr) + c e ≤ B ∧
                θ ≤ marginalGain f (rlaCurSet tr) e / c e) := fun h => h2 h.2.2
            rw [ite_eq_right h2', ite_eq_right hnb, PMF.pure_bind]; exact ih tr
        · have hnb : ¬ (e ∉ rlaCandList tr ∧ modularSum c (rlaCurSet tr) + c e ≤ B ∧
              θ ≤ marginalGain f (rlaCurSet tr) e / c e) := fun h => h1 ⟨h.1, h.2.1⟩
          rw [ite_eq_right h1, ite_eq_right hnb, PMF.pure_bind]; exact ih tr
  induction k with
  | zero =>
      simp only [rlaPhase1LoopProg, rlaPhase1LoopPMF_zero, evalRandProg_bind, evalRandProg_askVal,
        evalRandProg_pure, PMF.pure_bind, PMF.map, Function.comp_apply, rlaCurSet_nil]
  | succ k ih =>
      simp only [rlaPhase1LoopProg, rlaPhase1LoopPMF_succ, evalRandProg_bind, ih, PMF.map_bind]
      rw [PMF.map, PMF.bind_bind]
      congr 1; funext tr
      simp only [Function.comp_apply, PMF.pure_bind]
      exact hpass_pair _ u tr

private theorem evalRandProg_rlaPhase2ScanProg {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u : List α) (tr : List (α × Bool))
    (n : ℕ) (best : Finset α × ℝ) :
    evalRandProg f (rlaPhase2ScanProg c B ε' u tr n best) =
      PMF.pure (rlaPhase2Scan f c B ε' u tr n best) := by
  induction n with
  | zero => simp [rlaPhase2ScanProg, rlaPhase2Scan]
  | succ n ih =>
      simp only [rlaPhase2ScanProg, rlaPhase2Scan_succ, evalRandProg_bind, ih,
        evalRandProg_bestAddM, evalRandProg_pure, PMF.pure_bind]

/-- Evaluating the randomized query program `rlaProg` against `f` produces the exact `PMF`
`rlaAlg`. -/
theorem evalRandProg_rlaProg {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) :
    evalRandProg f (rlaProg c B xs ε) = rlaAlg f c B xs ε := by
  simp only [rlaProg, rlaAlg_eq, evalRandProg_bind, evalRandProg_larProg, evalRandProg_askVal,
    PMF.pure_bind]
  congr 1; funext S'
  rw [evalRandProg_rlaPhase1LoopProg, ← rlaPhase1PMF_eq, PMF.map, PMF.bind_bind]
  congr 1; funext tr
  simp only [Function.comp_apply, PMF.pure_bind, evalRandProg_rlaPhase2ScanProg,
    evalRandProg_pure, rlaPhase2Best_eq]

private theorem maxValueQueries_rlaPhase1PassProg {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B θ : ℝ)
    (rem : List α) (st : List (α × Bool) × ℝ) :
    maxValueQueries oracle (rlaPhase1PassProg c B θ rem st) ≤ rem.length := by
  induction rem generalizing st with
  | nil => simp [rlaPhase1PassProg]
  | cons e rest ih =>
      rcases st with ⟨tr, vS⟩
      simp only [rlaPhase1PassProg, List.length_cons]
      split_ifs
      · refine le_trans (maxValueQueries_bind_le oracle _ _ rest.length fun vS' => ?_) ?_
        · split_ifs
          · refine le_trans (maxValueQueries_bind_le oracle _ _ rest.length fun b => by
              cases b <;> exact ih _) ?_
            simp
          · exact ih (tr, vS)
        · simp [Nat.add_comm]
      · exact le_trans (ih (tr, vS)) (by omega)

private theorem maxValueQueries_rlaPhase1LoopProg {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) (k : ℕ) :
    maxValueQueries oracle (rlaPhase1LoopProg c B Γ ε' u k) ≤ 1 + u.length * k := by
  induction k with
  | zero =>
      simp only [rlaPhase1LoopProg, mul_zero, add_zero]
      refine le_trans (maxValueQueries_bind_le oracle _ _ 0 fun _ => by simp) ?_
      simp
  | succ k ih =>
      simp only [rlaPhase1LoopProg]
      refine le_trans (maxValueQueries_bind_le oracle _ _ u.length fun st =>
        maxValueQueries_rlaPhase1PassProg oracle c B (rlaTheta Γ ε' B k) u st) ?_
      have hmul : u.length * (k + 1) = u.length * k + u.length := by ring
      omega

private theorem maxValueQueries_rlaPhase2ScanProg {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B ε' : ℝ)
    (u : List α) (tr : List (α × Bool)) (n : ℕ) (best : Finset α × ℝ) :
    maxValueQueries oracle (rlaPhase2ScanProg c B ε' u tr n best) ≤ n * (u.length + 1) := by
  induction n with
  | zero => simp [rlaPhase2ScanProg]
  | succ n ih =>
      simp only [rlaPhase2ScanProg]
      refine le_trans (maxValueQueries_bind_le oracle _ _ (u.length + 1) fun prev => ?_) ?_
      · refine le_trans (maxValueQueries_bind_le oracle _ _ 0 fun _ => by simp) ?_
        have h := maxValueQueries_bestAddM oracle c B u
          (rlaPrefixBest c (ε' * B * (1 + ε') ^ n) tr)
        omega
      · have hmul : (n + 1) * (u.length + 1) = n * (u.length + 1) + (u.length + 1) := by ring
        omega

/-- **Theorem 4 (Explicit query bound)** (`theo:rla`, `main.tex:513-518`):
Algorithm 4 (`RLA`) makes at most
`2 * n + 5 + n * rlaNumIters (ε / 10) + (rlaDelta (ε / 10) + 1) * (n + 1)` value-oracle queries
in the worst case across all coin-flip outcomes and any value oracle. -/
theorem rla_theorem_4_queries {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) :
    maxValueQueries oracle (rlaProg c B xs ε) ≤
      2 * xs.length + 5 + xs.length * rlaNumIters (rlaEps' ε) +
        (rlaDelta (rlaEps' ε) + 1) * (xs.length + 1) := by
  unfold rlaProg
  have hu : xs.eraseDups.length ≤ xs.length := by
    rw [List.length_eraseDups]; exact List.toFinset_card_le xs
  refine le_trans (maxValueQueries_bind_le oracle _ _
      (1 + (1 + xs.eraseDups.length * rlaNumIters (rlaEps' ε)) +
        (rlaDelta (rlaEps' ε) + 1) * (xs.eraseDups.length + 1)) fun S' => ?_) ?_
  · refine le_trans (maxValueQueries_bind_le oracle _ _
        ((1 + xs.eraseDups.length * rlaNumIters (rlaEps' ε)) +
          (rlaDelta (rlaEps' ε) + 1) * (xs.eraseDups.length + 1)) fun Γ => ?_) ?_
    · refine le_trans (maxValueQueries_bind_le oracle _ _
          ((rlaDelta (rlaEps' ε) + 1) * (xs.eraseDups.length + 1)) fun st => ?_) ?_
      · refine le_trans (maxValueQueries_bind_le oracle _ _ 0 fun _ => by simp) ?_
        have h2 := maxValueQueries_rlaPhase2ScanProg oracle c B (rlaEps' ε) xs.eraseDups st.1
          (rlaDelta (rlaEps' ε) + 1)
          (if Γ < st.2 then (rlaCurSet st.1, st.2) else (S', Γ))
        omega
      · have h1 := maxValueQueries_rlaPhase1LoopProg oracle c B Γ (rlaEps' ε) xs.eraseDups
          (rlaNumIters (rlaEps' ε))
        omega
    · simp; omega
  · have hlar := lar_theorem_2_queries oracle c B larP larP_le_one larAlpha xs
    have hm1 : xs.eraseDups.length * rlaNumIters (rlaEps' ε) ≤
        xs.length * rlaNumIters (rlaEps' ε) := Nat.mul_le_mul_right _ hu
    have hm2 : (rlaDelta (rlaEps' ε) + 1) * (xs.eraseDups.length + 1) ≤
        (rlaDelta (rlaEps' ε) + 1) * (xs.length + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hu 1)
    omega

/-- **Theorem 4 (Asymptotic `O(n log(1 / ε) / ε)` query complexity)** (`theo:rla`,
`main.tex:513-518`): for every `ε ∈ (0, 1)` and nonempty `xs`, Algorithm 4 makes at most
`1000 * n * log(2 / ε) / ε` value-oracle queries in the worst case. -/
theorem rla_theorem_4_queries_asymp {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) {xs : List α} {ε : ℝ}
    (hxs : 0 < xs.length) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (maxValueQueries oracle (rlaProg c B xs ε) : ℝ) ≤
      1000 * (xs.length : ℝ) * Real.log (2 / ε) / ε := by
  have hε'0 : 0 < rlaEps' ε := by rw [rlaEps'_eq]; linarith
  have hε'1 : rlaEps' ε < 1 := by rw [rlaEps'_eq]; linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2)]; exact Real.log_lt_log (Real.exp_pos _) hexp
  have hL_ge : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hL_pos : (1 : ℝ) / 2 < Real.log (2 / ε) := lt_of_lt_of_le hlog2 hL_ge
  have hlog_num_le : Real.log (16.034 / (rlaEps' ε * (1 - rlaEps' ε))) ≤ 9 * Real.log (2 / ε) := by
    have hratio : 16.034 / (rlaEps' ε * (1 - rlaEps' ε)) ≤ 2 ^ 8 * (2 / ε) := by
      rw [rlaEps'_eq, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have hmul : (2 : ℝ) ^ 8 * (2 / ε) * (ε / 10 * (1 - ε / 10)) =
          (512 / 10) * (1 - ε / 10) := by field_simp [ne_of_gt hε0]; ring
      rw [hmul]; nlinarith
    have h1 := Real.log_le_log (by positivity) hratio
    have h2 : Real.log (2 ^ 8 * (2 / ε)) = 8 * Real.log 2 + Real.log (2 / ε) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    linarith
  set Q := Real.log (2 / ε) / ε
  have hIters_Q : (rlaNumIters (rlaEps' ε) : ℝ) ≤ 90 * Q + 2 := by
    have h1 : (rlaNumIters (rlaEps' ε) : ℝ) ≤
        (⌈Real.log (16.034 / (rlaEps' ε * (1 - rlaEps' ε))) / rlaEps' ε⌉₊ : ℝ) + 1 := by
      exact_mod_cast rlaNumIters_le_ceil hε'0 hε'1
    have h2 : (⌈Real.log (16.034 / (rlaEps' ε * (1 - rlaEps' ε))) / rlaEps' ε⌉₊ : ℝ) <
        Real.log (16.034 / (rlaEps' ε * (1 - rlaEps' ε))) / rlaEps' ε + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
        rw [one_le_div (mul_pos hε'0 (by linarith))]; nlinarith)) (le_of_lt hε'0))
    have h3 : Real.log (16.034 / (rlaEps' ε * (1 - rlaEps' ε))) / rlaEps' ε ≤ 90 * Q := by
      rw [rlaEps'_eq]
      have hdiv : 9 * Real.log (2 / ε) / (ε / 10) = 90 * Q := by
        simp [Q]; field_simp [ne_of_gt hε0]; ring
      rw [← hdiv]; exact div_le_div_of_nonneg_right hlog_num_le (by linarith)
    linarith
  have hDelta_Q : (rlaDelta (rlaEps' ε) : ℝ) ≤ 80 * Q + 1 := by
    have hlogb_le : Real.logb 2 (1 / rlaEps' ε) ≤ 8 * Real.log (2 / ε) := by
      have h1e : 1 / rlaEps' ε ≤ 2 ^ 3 * (2 / ε) := by
        rw [rlaEps'_eq, div_div_eq_mul_div, one_mul]
        have : (2 : ℝ) ^ 3 * (2 / ε) = 16 / ε := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hε0)
      have h1 := Real.log_le_log (one_div_pos.mpr hε'0) h1e
      have h2 : Real.log (2 ^ 3 * (2 / ε)) = 3 * Real.log 2 + Real.log (2 / ε) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
      change Real.log (1 / rlaEps' ε) / Real.log 2 ≤ 8 * Real.log (2 / ε)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hceil_lt : (rlaDelta (rlaEps' ε) : ℝ) < Real.logb 2 (1 / rlaEps' ε) / rlaEps' ε + 1 := by
      rw [rlaDelta_eq, dlaDelta_eq]
      refine Nat.ceil_lt_add_one (div_nonneg ?_ (le_of_lt hε'0))
      change 0 ≤ Real.log (1 / rlaEps' ε) / Real.log 2
      exact div_nonneg (Real.log_nonneg (by rw [one_le_div hε'0]; linarith)) (by linarith)
    have h3 : Real.logb 2 (1 / rlaEps' ε) / rlaEps' ε ≤ 80 * Q := by
      rw [rlaEps'_eq]
      have hdiv : 8 * Real.log (2 / ε) / (ε / 10) = 80 * Q := by
        simp [Q]; field_simp [ne_of_gt hε0]; ring
      rw [← hdiv]; exact div_le_div_of_nonneg_right hlogb_le (by linarith)
    linarith
  have hraw : (maxValueQueries oracle (rlaProg c B xs ε) : ℝ) ≤
      2 * (xs.length : ℝ) + 5 + (xs.length : ℝ) * (rlaNumIters (rlaEps' ε) : ℝ) +
        ((rlaDelta (rlaEps' ε) : ℝ) + 1) * ((xs.length : ℝ) + 1) := by
    exact_mod_cast rla_theorem_4_queries oracle c B xs ε
  have hn1 : (1 : ℝ) ≤ (xs.length : ℝ) := by exact_mod_cast hxs
  have h1_le_2Q : (1 : ℝ) ≤ 2 * Q := by
    have : 1 ≤ 2 * Real.log (2 / ε) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    simpa [Q, mul_div_assoc] using this
  have hmon1 := mul_le_mul_of_nonneg_left hIters_Q (Nat.cast_nonneg xs.length)
  have hmon2 := mul_le_mul_of_nonneg_right (by linarith : (rlaDelta (rlaEps' ε) : ℝ) + 1 ≤
    80 * Q + 2) (by positivity : (0 : ℝ) ≤ (xs.length : ℝ) + 1)
  have hrew : 1000 * (xs.length : ℝ) * Real.log (2 / ε) / ε = 1000 * (xs.length : ℝ) * Q := by
    simp [Q]; ring
  nlinarith

end Papers.arxiv_2305_10292
