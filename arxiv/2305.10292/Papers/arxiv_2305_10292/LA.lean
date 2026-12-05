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

public import Papers.arxiv_2305_10292.Preliminaries
public import Cslib.Foundations.Control.Monad.IsMonadHom

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`LA`): Linear-Query Deterministic 19-Approximation

This module formalizes Section 4.1 (`alg:la`, `lem:la1`, `theo:la1`) of Pham, Tran, Ha, and Thai,
*Linear Query Approximation Algorithms for Non-monotone Submodular Maximization under Knapsack
Constraint* (`arXiv:2305.10292`).

## Main definitions

* `Papers.arxiv_2305_10292.bestSuffixIdx`, `Papers.arxiv_2305_10292.bestSuffix`:
  largest feasible suffix `T(j)` of an ordered list `T` with `c(T(j)) ≤ B`.
* `Papers.arxiv_2305_10292.maxSingleton`, `Papers.arxiv_2305_10292.maxSingletonM`:
  maximal singleton `{e_max}` maximizing `f({e})` over the ground set.
* `Papers.arxiv_2305_10292.laLoop`, `Papers.arxiv_2305_10292.laAlg`:
  pure deterministic Algorithm 1 (`LA`).
* `Papers.arxiv_2305_10292.laAlgM`, `Papers.arxiv_2305_10292.laQuery`:
  monadic and `FreeM (ValueQuery α ℝ)` query-tree presentations of `LA`.

## Main results

* `Papers.arxiv_2305_10292.prefix_growth_le_mul_bestSuffix`:
  shared suffix-truncation bound `f T ≤ (1 + 2 / a) * f T'` for any threshold parameter `a > 0`.
* `Papers.arxiv_2305_10292.la_lemma_2`: Lemma 2 (`lem:la1`), `f O₁ ≤ 3 * (f X + f Y)`.
* `Papers.arxiv_2305_10292.laAlg_feasible`: feasibility (`S ⊆ V` and `c(S) ≤ B`).
* `Papers.arxiv_2305_10292.la_theorem_1_approx`: Theorem 1 (`theo:la1`),
  `f O ≤ 19 * f (laAlg ...)`.
* `Papers.arxiv_2305_10292.la_theorem_1_queries`, `Papers.arxiv_2305_10292.laQuery_upperBound`:
  Theorem 1 (`theo:la1`), `O(n)` value-query complexity (`≤ 3 * n + 4`).
-/

public section

open Cslib (FreeM IsMonadHom)
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query
open scoped BigOperators

namespace Papers.arxiv_2305_10292

/-! ## Maximal singleton and feasible suffix extraction -/

/-- Scan a candidate list to find the singleton `{e}` maximizing `f {e}`. -/
noncomputable def scanMaxSingleton {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (best : Finset α) (bestVal : ℝ) : List α → Finset α × ℝ
  | [] => (best, bestVal)
  | e :: rest =>
    let v := f {e}
    if bestVal < v then
      scanMaxSingleton f {e} v rest
    else
      scanMaxSingleton f best bestVal rest

/-- Maximal singleton `{e_max}` over `u` (or `∅` if `u` is empty). -/
noncomputable def maxSingleton {α : Type*} [DecidableEq α] (f : Finset α → ℝ) :
    List α → Finset α × ℝ
  | [] => (∅, f ∅)
  | e :: rest => scanMaxSingleton f {e} (f {e}) rest

/-- Monadic version of `scanMaxSingleton` querying `evalSet` once per candidate. -/
noncomputable def scanMaxSingletonM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (best : Finset α) (bestVal : ℝ) : List α → m (Finset α × ℝ)
  | [] => pure (best, bestVal)
  | e :: rest => do
    let v ← evalSet {e}
    if bestVal < v then
      scanMaxSingletonM evalSet {e} v rest
    else
      scanMaxSingletonM evalSet best bestVal rest

/-- Monadic version of `maxSingleton`. -/
noncomputable def maxSingletonM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) : List α → m (Finset α × ℝ)
  | [] => do
    let v0 ← evalSet ∅
    pure (∅, v0)
  | e :: rest => do
    let v0 ← evalSet {e}
    scanMaxSingletonM evalSet {e} v0 rest

@[simp] theorem scanMaxSingleton_nil {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (best : Finset α) (bestVal : ℝ) :
    scanMaxSingleton f best bestVal [] = (best, bestVal) := by rfl

theorem scanMaxSingleton_cons {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (best : Finset α) (bestVal : ℝ) (e : α) (rest : List α) :
    scanMaxSingleton f best bestVal (e :: rest) =
      if bestVal < f {e} then
        scanMaxSingleton f {e} (f {e}) rest
      else
        scanMaxSingleton f best bestVal rest := by rfl

@[simp] theorem maxSingleton_nil {α : Type*} [DecidableEq α] (f : Finset α → ℝ) :
    maxSingleton f [] = (∅, f ∅) := by rfl

theorem maxSingleton_cons {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (e : α) (rest : List α) :
    maxSingleton f (e :: rest) = scanMaxSingleton f {e} (f {e}) rest := by rfl

@[simp] theorem scanMaxSingletonM_nil {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (best : Finset α) (bestVal : ℝ) :
    scanMaxSingletonM evalSet best bestVal [] = pure (best, bestVal) := by rfl

theorem scanMaxSingletonM_cons {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (best : Finset α) (bestVal : ℝ) (e : α) (rest : List α) :
    scanMaxSingletonM evalSet best bestVal (e :: rest) = (do
      let v ← evalSet {e}
      if bestVal < v then
        scanMaxSingletonM evalSet {e} v rest
      else
        scanMaxSingletonM evalSet best bestVal rest) := by rfl

theorem maxSingletonM_nil {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) :
    maxSingletonM evalSet [] = (do let v0 ← evalSet ∅; pure (∅, v0)) := by rfl

theorem maxSingletonM_cons {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (e : α) (rest : List α) :
    maxSingletonM evalSet (e :: rest) = (do
      let v0 ← evalSet {e}
      scanMaxSingletonM evalSet {e} v0 rest) := by rfl

theorem scanMaxSingleton_snd {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (best : Finset α) (rest : List α) :
    (scanMaxSingleton f best (f best) rest).2 = f (scanMaxSingleton f best (f best) rest).1 := by
  induction rest generalizing best with
  | nil => rfl
  | cons e rest ih =>
    simp only [scanMaxSingleton]
    split_ifs
    · exact ih {e}
    · exact ih best

theorem maxSingleton_snd {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (u : List α) :
    (maxSingleton f u).2 = f (maxSingleton f u).1 := by
  cases u with
  | nil => rfl
  | cons e rest => exact scanMaxSingleton_snd f {e} rest

theorem scanMaxSingleton_subset {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    {S : Finset α} {best : Finset α} (hbest : best ⊆ S) (bestVal : ℝ)
    {rest : List α} (hrest : ∀ e ∈ rest, e ∈ S) :
    (scanMaxSingleton f best bestVal rest).1 ⊆ S := by
  induction rest generalizing best bestVal with
  | nil => exact hbest
  | cons e rest ih =>
    simp only [scanMaxSingleton]
    have he : ({e} : Finset α) ⊆ S :=
      Finset.singleton_subset_iff.mpr (hrest e (List.mem_cons_self ..))
    have hrest' : ∀ x ∈ rest, x ∈ S := fun x hx => hrest x (List.mem_cons_of_mem e hx)
    split_ifs
    · exact ih he (f {e}) hrest'
    · exact ih hbest bestVal hrest'

theorem maxSingleton_subset {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (u : List α) :
    (maxSingleton f u).1 ⊆ u.toFinset := by
  cases u with
  | nil => simp [maxSingleton]
  | cons e rest =>
    exact scanMaxSingleton_subset f
      (Finset.singleton_subset_iff.mpr (by simp)) (f {e})
      (fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem e hx))

theorem scanMaxSingleton_card_le_one {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    {best : Finset α} (hbest : best.card ≤ 1) (bestVal : ℝ) (rest : List α) :
    (scanMaxSingleton f best bestVal rest).1.card ≤ 1 := by
  induction rest generalizing best bestVal with
  | nil => exact hbest
  | cons e rest ih =>
    simp only [scanMaxSingleton]
    split_ifs
    · exact ih (by simp) (f {e})
    · exact ih hbest bestVal

theorem maxSingleton_card_le_one {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (u : List α) :
    (maxSingleton f u).1.card ≤ 1 := by
  cases u with
  | nil => simp [maxSingleton]
  | cons e rest => exact scanMaxSingleton_card_le_one f (by simp) (f {e}) rest

private theorem eq_empty_or_singleton_of_card_le_one {α : Type*}
    {S : Finset α} (h : S.card ≤ 1) : S = ∅ ∨ ∃ a, S = {a} := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    refine Or.inr ⟨a, ?_⟩
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx => Finset.card_le_one.mp h x hx a ha, fun hx => hx ▸ ha⟩
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

theorem maxSingleton_cost_le {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    {c : α → ℝ} {B : ℝ} {u : List α} (hB : 0 ≤ B) (hc_le : ∀ e ∈ u, c e ≤ B) :
    modularSum c (maxSingleton f u).1 ≤ B := by
  have hsub := maxSingleton_subset f u
  rcases eq_empty_or_singleton_of_card_le_one (maxSingleton_card_le_one f u) with h0 | ⟨a, h1⟩
  · simp [h0, modularSum, hB]
  · rw [h1] at hsub ⊢
    have ha_u : a ∈ u := List.mem_toFinset.mp (hsub (Finset.mem_singleton_self a))
    simpa [modularSum] using hc_le a ha_u

private theorem scanMaxSingleton_le {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (best : Finset α) (rest : List α) :
    f best ≤ (scanMaxSingleton f best (f best) rest).2 ∧
      ∀ e ∈ rest, f {e} ≤ (scanMaxSingleton f best (f best) rest).2 := by
  induction rest generalizing best with
  | nil => simp [scanMaxSingleton]
  | cons e rest ih =>
    simp only [scanMaxSingleton]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih {e}
      refine ⟨le_trans (le_of_lt h) h1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1
      · exact h2 x hx'
    · push Not at h
      obtain ⟨h1, h2⟩ := ih best
      refine ⟨h1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans h h1
      · exact h2 x hx'

/-- Every element `e ∈ u` satisfies `f {e} ≤ f (maxSingleton f u).1`. -/
theorem singleton_le_maxSingleton {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    {u : List α} {e : α} (he : e ∈ u) :
    f {e} ≤ f (maxSingleton f u).1 := by
  rw [← maxSingleton_snd f u]
  cases u with
  | nil => simp at he
  | cons a rest =>
    obtain ⟨h1, h2⟩ := scanMaxSingleton_le f {a} rest
    rcases List.mem_cons.mp he with rfl | he'
    · exact h1
    · exact h2 e he'

/-- Largest suffix length `j ≤ l.length` such that `c(suffixFinset l j) ≤ B`. -/
noncomputable def bestSuffixIdx {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (l : List α) : ℕ :=
  if h : ((Finset.range (l.length + 1)).filter
      (fun j => modularSum c (suffixFinset l j) ≤ B)).Nonempty then
    ((Finset.range (l.length + 1)).filter
      (fun j => modularSum c (suffixFinset l j) ≤ B)).max' h
  else
    0

/-- Feasible suffix `T'` consisting of the last `bestSuffixIdx c B l` elements of `l`. -/
noncomputable def bestSuffix {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (l : List α) : Finset α :=
  suffixFinset l (bestSuffixIdx c B l)

theorem bestSuffixIdx_le_length {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (l : List α) :
    bestSuffixIdx c B l ≤ l.length := by
  unfold bestSuffixIdx
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    omega
  · exact Nat.zero_le _

theorem bestSuffix_subset {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (l : List α) :
    bestSuffix c B l ⊆ l.toFinset :=
  suffixFinset_subset_toFinset l _

theorem bestSuffix_cost_le {α : Type*} [DecidableEq α]
    (c : α → ℝ) {B : ℝ} (hB : 0 ≤ B) (l : List α) :
    modularSum c (bestSuffix c B l) ≤ B := by
  have h0 : 0 ∈ (Finset.range (l.length + 1)).filter
      (fun j => modularSum c (suffixFinset l j) ≤ B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by simp [modularSum, hB]⟩
  have hne : ((Finset.range (l.length + 1)).filter
      (fun j => modularSum c (suffixFinset l j) ≤ B)).Nonempty := ⟨0, h0⟩
  unfold bestSuffix bestSuffixIdx
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

theorem bestSuffixIdx_eq_length_of_cost_le {α : Type*} [DecidableEq α]
    {c : α → ℝ} {B : ℝ} {l : List α} (hcost : modularSum c l.toFinset ≤ B) :
    bestSuffixIdx c B l = l.length := by
  have hlen : l.length ∈ (Finset.range (l.length + 1)).filter
      (fun j => modularSum c (suffixFinset l j) ≤ B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      by simpa using hcost⟩
  have hne : ((Finset.range (l.length + 1)).filter
      (fun j => modularSum c (suffixFinset l j) ≤ B)).Nonempty := ⟨l.length, hlen⟩
  apply le_antisymm (bestSuffixIdx_le_length c B l)
  unfold bestSuffixIdx
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ l.length hlen

theorem bestSuffix_eq_toFinset_of_cost_le {α : Type*} [DecidableEq α]
    {c : α → ℝ} {B : ℝ} {l : List α} (hcost : modularSum c l.toFinset ≤ B) :
    bestSuffix c B l = l.toFinset := by
  simp [bestSuffix, bestSuffixIdx_eq_length_of_cost_le hcost]

theorem getElem_notMem_suffixFinset {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {j : ℕ} (hj : j < l.length) :
    l[l.length - (j + 1)]'(by omega) ∉ suffixFinset l j := by
  intro hmem
  have hpref : l[l.length - (j + 1)]'(by omega) ∈ prefixFinset l (l.length - j) :=
    getElem_mem_prefixFinset (by omega) (by omega)
  exact Finset.disjoint_left.mp (disjoint_prefixFinset_suffixFinset hl j) hpref hmem

theorem gt_half_cost_bestSuffix_of_gt {α : Type*} [DecidableEq α]
    {c : α → ℝ} {B : ℝ} {l : List α} (hl : l.Nodup)
    (hB : 0 ≤ B) (hc_half : ∀ e ∈ l, c e ≤ B / 2)
    (hgt : B < modularSum c l.toFinset) :
    B / 2 < modularSum c (bestSuffix c B l) := by
  set j := bestSuffixIdx c B l with hj_def
  have hj_le : j ≤ l.length := bestSuffixIdx_le_length c B l
  have hj_lt : j < l.length := by
    by_contra hge
    have heq : j = l.length := by omega
    have hcost := bestSuffix_cost_le c hB l
    have hsuf : bestSuffix c B l = l.toFinset := by
      change suffixFinset l j = l.toFinset
      rw [heq, suffixFinset_length]
    rw [hsuf] at hcost
    linarith
  have hnot_mem : j + 1 ∉ (Finset.range (l.length + 1)).filter
      (fun k => modularSum c (suffixFinset l k) ≤ B) := by
    intro hmem
    have hne : ((Finset.range (l.length + 1)).filter
        (fun k => modularSum c (suffixFinset l k) ≤ B)).Nonempty := ⟨j + 1, hmem⟩
    have hle : j + 1 ≤ j := by
      conv_rhs => rw [hj_def, bestSuffixIdx]
      simp only [hne, ↓reduceDIte]
      exact Finset.le_max' _ (j + 1) hmem
    omega
  have hgt_next : B < modularSum c (suffixFinset l (j + 1)) := by
    by_contra hle
    push Not at hle
    exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
  rw [suffixFinset_succ hj_lt, modularSum,
    Finset.sum_insert (getElem_notMem_suffixFinset hl hj_lt)] at hgt_next
  have hchalf := hc_half (l[l.length - (j + 1)]'(by omega)) (List.getElem_mem (by omega))
  change B < c (l[l.length - (j + 1)]'(by omega)) + modularSum c (bestSuffix c B l) at hgt_next
  linarith

/-- Helper: sum of `g` over a duplicate-free list `l` equals the indexed sum over `Finset.range`. -/
private theorem sum_toFinset_eq_range {α : Type*} [DecidableEq α]
    (g : α → ℝ) {l : List α} (hl : l.Nodup) :
    ∑ x ∈ l.toFinset, g x =
      ∑ k ∈ Finset.range l.length, if hk : k < l.length then g (l[k]'hk) else 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    have hxs_nodup : xs.Nodup := (List.nodup_append.mp hl).1
    have ha_notMem : a ∉ xs := by
      intro hmem
      exact (List.nodup_append.mp hl).2.2 a hmem a (by simp) rfl
    have hto : (xs ++ [a]).toFinset = insert a xs.toFinset := by
      ext x; simp
    rw [hto, Finset.sum_insert (by simpa using ha_notMem), ih hxs_nodup]
    have hrange : Finset.range (xs ++ [a]).length = Finset.range (xs.length + 1) := by simp
    rw [hrange, Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_xs : k < xs.length := Finset.mem_range.mp hk
      have hk_app : k < (xs ++ [a]).length := by simp; omega
      simp only [hk_xs, hk_app, ↓reduceDIte, List.getElem_append_left hk_xs]
    · have hlt : xs.length < (xs ++ [a]).length := by simp
      simp only [hlt, ↓reduceDIte, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero]

/-- Monotonicity of `f` along prefixes when every marginal gain along `l` is nonnegative. -/
theorem prefixFinset_mono_of_nonneg_gain {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {l : List α}
    (hnonneg : ∀ k (hk : k < l.length), 0 ≤ marginalGain f (prefixFinset l k) (l[k]'hk))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2l : k₂ ≤ l.length) :
    f (prefixFinset l k₁) ≤ f (prefixFinset l k₂) := by
  have htel := sum_marginalGain_prefixFinset f l h12 h2l
  have hsum : 0 ≤ ∑ k ∈ Finset.Ico k₁ k₂,
      if hk : k < l.length then marginalGain f (prefixFinset l k) (l[k]'hk) else 0 := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hklt : k < l.length := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 h2l
    simp only [hklt, ↓reduceDIte]
    exact hnonneg k hklt
  linarith

/-- **Shared suffix-truncation lemma** (used in Theorem 1 with `a = 1` and Theorem 2 with
`a = α`): if every element `l[k]` added to `l` satisfies
`f(l[k] | prefix k) ≥ a (c(l[k])/B) f(prefix k)` and `c(e) ≤ B / 2` for all `e ∈ l`, then
`f l.toFinset ≤ (1 + 2 / a) * f (bestSuffix c B l)`. -/
theorem prefix_growth_le_mul_bestSuffix {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B a : ℝ}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (ha : 0 < a)
    {l : List α} (hl : l.Nodup)
    (hc_pos : ∀ e ∈ l, 0 < c e) (hc_half : ∀ e ∈ l, c e ≤ B / 2)
    (hstep : ∀ k (hk : k < l.length),
      a * (c (l[k]'hk) / B) * f (prefixFinset l k) ≤
        marginalGain f (prefixFinset l k) (l[k]'hk)) :
    f l.toFinset ≤ (1 + 2 / a) * f (bestSuffix c B l) := by
  have hgain_nonneg : ∀ k (hk : k < l.length),
      0 ≤ marginalGain f (prefixFinset l k) (l[k]'hk) := by
    intro k hk
    have h1 := hstep k hk
    have hc0 : 0 ≤ c (l[k]'hk) := le_of_lt (hc_pos _ (List.getElem_mem hk))
    have hf0 : 0 ≤ f (prefixFinset l k) := hf_nonneg _
    have hprod : 0 ≤ a * (c (l[k]'hk) / B) * f (prefixFinset l k) := by positivity
    linarith
  have hmono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ l.length →
      f (prefixFinset l k₁) ≤ f (prefixFinset l k₂) :=
    fun h12 h2l => prefixFinset_mono_of_nonneg_gain hgain_nonneg h12 h2l
  by_cases hcost : modularSum c l.toFinset ≤ B
  · rw [bestSuffix_eq_toFinset_of_cost_le hcost]
    have h1 : 1 ≤ 1 + 2 / a := by
      have : 0 ≤ 2 / a := by positivity
      linarith
    have hf0 : 0 ≤ f l.toFinset := hf_nonneg _
    nlinarith
  · push Not at hcost
    let j := bestSuffixIdx c B l
    let m := l.length - j
    have hm_le : m ≤ l.length := Nat.sub_le _ _
    have htel := sum_marginalGain_prefixFinset f l hm_le le_rfl
    rw [prefixFinset_length] at htel
    have hsum_lb :
        a * (modularSum c (bestSuffix c B l) / B) * f (prefixFinset l m) ≤
          f l.toFinset - f (prefixFinset l m) := by
      rw [← htel]
      have hsuf_sum :
          modularSum c (bestSuffix c B l) =
            ∑ k ∈ Finset.Ico m l.length, if hk : k < l.length then c (l[k]'hk) else 0 := by
        have h1 : modularSum c (bestSuffix c B l) =
            ∑ i ∈ Finset.range (l.drop m).length,
              if hi : i < (l.drop m).length then c ((l.drop m)[i]'hi) else 0 := by
          dsimp only [bestSuffix, m, j]
          exact modularSum_suffixFinset c hl (bestSuffixIdx c B l)
        rw [h1]
        have hlen_drop : (l.drop m).length = l.length - m := List.length_drop
        refine Finset.sum_nbij (fun i => m + i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range, hlen_drop] at hi
          rw [Finset.mem_Ico]; omega
        · intro i₁ _ i₂ _ h
          dsimp only at h; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Ico] at hk
          refine ⟨k - m, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_range, hlen_drop]
          omega
        · intro i hi
          rw [Finset.mem_range, hlen_drop] at hi
          have hi' : i < (l.drop m).length := by omega
          have hmi : m + i < l.length := by omega
          simp only [hi', hmi, ↓reduceDIte, List.getElem_drop]
      rw [hsuf_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_lt : k < l.length := (Finset.mem_Ico.mp hk).2
      simp only [hk_lt, ↓reduceDIte]
      have hst := hstep k hk_lt
      have hfm : f (prefixFinset l m) ≤ f (prefixFinset l k) := hmono hk_ge (le_of_lt hk_lt)
      have hc0 : 0 ≤ a * (c (l[k]'hk_lt) / B) := by
        have := le_of_lt (hc_pos _ (List.getElem_mem hk_lt))
        positivity
      have hmul : a * (c (l[k]'hk_lt) / B) * f (prefixFinset l m) ≤
          a * (c (l[k]'hk_lt) / B) * f (prefixFinset l k) :=
        mul_le_mul_of_nonneg_left hfm hc0
      linarith
    have hcost_gt : B / 2 < modularSum c (bestSuffix c B l) :=
      gt_half_cost_bestSuffix_of_gt hl (le_of_lt hB) hc_half hcost
    have hhalf_lb : (a / 2) * f (prefixFinset l m) ≤ f l.toFinset - f (prefixFinset l m) := by
      have hdiv : (1 : ℝ) / 2 ≤ modularSum c (bestSuffix c B l) / B := by
        rw [div_le_div_iff₀ (by norm_num) hB]
        linarith
      have hf0 : 0 ≤ f (prefixFinset l m) := hf_nonneg _
      have ha_div : a * (1 / 2) * f (prefixFinset l m) ≤
          a * (modularSum c (bestSuffix c B l) / B) * f (prefixFinset l m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (le_of_lt ha)) hf0
      linarith
    have hsub_le : f l.toFinset - f (prefixFinset l m) ≤ f (bestSuffix c B l) := by
      have hunion : prefixFinset l m ∪ bestSuffix c B l = l.toFinset :=
        prefixFinset_union_suffixFinset l j
      have hdisj : Disjoint (prefixFinset l m) (bestSuffix c B l) :=
        disjoint_prefixFinset_suffixFinset hl j
      rw [← hunion]
      exact sub_le_of_disjoint_of_map_empty hf_sub hf_empty hdisj
    have hfm_le : f (prefixFinset l m) ≤ (2 / a) * f (bestSuffix c B l) := by
      have h1 : (a / 2) * f (prefixFinset l m) ≤ f (bestSuffix c B l) := le_trans hhalf_lb hsub_le
      have h2 : f (prefixFinset l m) ≤ f (bestSuffix c B l) / (a / 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : f (bestSuffix c B l) / (a / 2) = (2 / a) * f (bestSuffix c B l) := by
        field_simp
      linarith
    linarith

/-! ## Algorithm 1 (`LA`): pure, monadic, and `FreeM` query presentations -/

/-- One step of the main loop of Algorithm 1 (`LA`), maintaining ordered lists `(xl, yl)`. -/
noncomputable def laStep {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ)
    (e : α) (st : List α × List α) : List α × List α :=
  let X := st.1.toFinset
  let Y := st.2.toFinset
  let gx := marginalGain f X e / c e
  let gy := marginalGain f Y e / c e
  let tx := f X / B
  let ty := f Y / B
  if tx ≤ gx ∧ ty ≤ gy then
    if gy ≤ gx then (st.1 ++ [e], st.2) else (st.1, st.2 ++ [e])
  else if tx ≤ gx then
    (st.1 ++ [e], st.2)
  else if ty ≤ gy then
    (st.1, st.2 ++ [e])
  else
    st

/-- Main loop of Algorithm 1 (`LA`) over a list `rem` of elements from `V₁`. -/
noncomputable def laLoop {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) :
    List α → List α × List α → List α × List α
  | [], st => st
  | e :: rest, st => laLoop f c B rest (laStep f c B e st)

/-- Filtered list `V₁ = {e ∈ u : c(e) ≤ B / 2}` of small-cost elements. -/
noncomputable def smallCostList {α : Type*} [DecidableEq α] (c : α → ℝ) (B : ℝ)
    (xs : List α) : List α :=
  xs.eraseDups.filter fun e => decide (c e ≤ B / 2)

theorem smallCostList_nodup {α : Type*} [DecidableEq α] (c : α → ℝ) (B : ℝ) (xs : List α) :
    (smallCostList c B xs).Nodup :=
  (List.nodup_eraseDups xs).filter _

theorem mem_smallCostList {α : Type*} [DecidableEq α] {c : α → ℝ} {B : ℝ} {xs : List α} {e : α} :
    e ∈ smallCostList c B xs ↔ e ∈ xs ∧ c e ≤ B / 2 := by
  simp only [smallCostList, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]

theorem smallCostList_toFinset_subset {α : Type*} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (xs : List α) :
    (smallCostList c B xs).toFinset ⊆ xs.toFinset := by
  intro e he
  exact List.mem_toFinset.mpr (mem_smallCostList.mp (List.mem_toFinset.mp he)).1

theorem smallCostList_length_le {α : Type*} [DecidableEq α] (c : α → ℝ) (B : ℝ) (xs : List α) :
    (smallCostList c B xs).length ≤ xs.eraseDups.length :=
  List.length_filter_le _ _

theorem smallCostList_eq_eraseDups_of_le_half {α : Type*} [DecidableEq α]
    {c : α → ℝ} {B : ℝ} {xs : List α} (hc : ∀ e ∈ xs, c e ≤ B / 2) :
    smallCostList c B xs = xs.eraseDups :=
  List.filter_eq_self.mpr fun e he => decide_eq_true (hc e (List.mem_eraseDups.mp he))

/-- Ordered sets `(X_list, Y_list)` produced at the end of the main loop of Algorithm 1 (`LA`). -/
noncomputable def laMainLists {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) : List α × List α :=
  laLoop f c B (smallCostList c B xs) ([], [])

/-- Pure deterministic Algorithm 1 (`LA`, `alg:la`, `main.tex:262-286`). -/
noncomputable def laAlg {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) : Finset α :=
  let u := xs.eraseDups
  let emax := (maxSingleton f u).1
  let (xl, yl) := laMainLists f c B xs
  let X' := bestSuffix c B xl
  let Y' := bestSuffix c B yl
  let best1 := if f X' < f Y' then Y' else X'
  if f best1 < f emax then emax else best1

/-- Monadic main loop of Algorithm 1 (`LA`), caching `(f X, f Y)` to make 2 queries per element. -/
noncomputable def laLoopM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B : ℝ) :
    List α → List α × List α × ℝ × ℝ → m (List α × List α × ℝ × ℝ)
  | [], st => pure st
  | e :: rest, (xl, yl, vx, vy) => do
    let X := xl.toFinset
    let Y := yl.toFinset
    let vx' ← evalSet (insert e X)
    let vy' ← evalSet (insert e Y)
    let gx := (vx' - vx) / c e
    let gy := (vy' - vy) / c e
    let tx := vx / B
    let ty := vy / B
    let next :=
      if tx ≤ gx ∧ ty ≤ gy then
        if gy ≤ gx then (xl ++ [e], yl, vx', vy) else (xl, yl ++ [e], vx, vy')
      else if tx ≤ gx then
        (xl ++ [e], yl, vx', vy)
      else if ty ≤ gy then
        (xl, yl ++ [e], vx, vy')
      else
        (xl, yl, vx, vy)
    laLoopM evalSet c B rest next

/-- Monadic version of Algorithm 1 (`LA`). -/
noncomputable def laAlgM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) : m (Finset α) := do
  let u := xs.eraseDups
  let (emax, vemax) ← maxSingletonM evalSet u
  let v0 ← evalSet ∅
  let (xl, yl, _, _) ← laLoopM evalSet c B (smallCostList c B xs) ([], [], v0, v0)
  let X' := bestSuffix c B xl
  let Y' := bestSuffix c B yl
  let vX' ← evalSet X'
  let vY' ← evalSet Y'
  let (best1, vbest1) := if vX' < vY' then (Y', vY') else (X', vX')
  pure (if vbest1 < vemax then emax else best1)

/-- Value-oracle query program for Algorithm 1 (`LA`) in `FreeM (ValueQuery α ℝ)`. -/
noncomputable def laQuery {α : Type} [DecidableEq α] (c : α → ℝ) (B : ℝ) (xs : List α) :
    FreeM (ValueQuery α ℝ) (Finset α) :=
  laAlgM ValueQuery.ask c B xs

/-! ## Loop invariants, Lemma 2, and Theorem 1 -/

private structure LALoopInv {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (V1 : Finset α)
    (seen : List α) (xl yl : List α) : Prop where
  xl_nodup : xl.Nodup
  yl_nodup : yl.Nodup
  disj : Disjoint xl.toFinset yl.toFinset
  xl_sub : xl.toFinset ⊆ V1
  yl_sub : yl.toFinset ⊆ V1
  xl_step : ∀ k (hk : k < xl.length),
    (c (xl[k]'hk) / B) * f (prefixFinset xl k) ≤ marginalGain f (prefixFinset xl k) (xl[k]'hk)
  yl_step : ∀ k (hk : k < yl.length),
    (c (yl[k]'hk) / B) * f (prefixFinset yl k) ≤ marginalGain f (prefixFinset yl k) (yl[k]'hk)
  seen_X : ∀ e ∈ seen, e ∉ xl.toFinset →
    (∃ t ≤ xl.length, marginalGain f (prefixFinset xl t) e / c e < f (prefixFinset xl t) / B) ∨
    (∃ k : Fin yl.length, yl[k] = e ∧
      ∃ t ≤ xl.length,
        marginalGain f (prefixFinset xl t) e ≤ marginalGain f (prefixFinset yl k.val) yl[k])
  seen_Y : ∀ e ∈ seen, e ∉ yl.toFinset →
    (∃ t ≤ yl.length, marginalGain f (prefixFinset yl t) e / c e < f (prefixFinset yl t) / B) ∨
    (∃ k : Fin xl.length, xl[k] = e ∧
      ∃ t ≤ yl.length,
        marginalGain f (prefixFinset yl t) e ≤ marginalGain f (prefixFinset xl k.val) xl[k])

private theorem laLoopInv_init {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (V1 : Finset α) :
    LALoopInv f c B V1 [] [] [] where
  xl_nodup := List.nodup_nil
  yl_nodup := List.nodup_nil
  disj := Finset.disjoint_empty_left _
  xl_sub := Finset.empty_subset _
  yl_sub := Finset.empty_subset _
  xl_step := fun _ hk => absurd hk (Nat.not_lt_zero _)
  yl_step := fun _ hk => absurd hk (Nat.not_lt_zero _)
  seen_X := fun _ h => absurd h List.not_mem_nil
  seen_Y := fun _ h => absurd h List.not_mem_nil

private theorem prefixFinset_append_singleton_of_le {α : Type*} [DecidableEq α]
    (l : List α) (e : α) {t : ℕ} (ht : t ≤ l.length) :
    prefixFinset (l ++ [e]) t = prefixFinset l t :=
  prefixFinset_append_of_le l [e] ht

private theorem laStep_preserves_inv {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {V1 : Finset α}
    {seen xl yl : List α} {e : α}
    (he_V1 : e ∈ V1) (hc_e : 0 < c e)
    (he_not_xl : e ∉ xl) (he_not_yl : e ∉ yl)
    (hinv : LALoopInv f c B V1 seen xl yl) :
    LALoopInv f c B V1 (e :: seen) (laStep f c B e (xl, yl)).1 (laStep f c B e (xl, yl)).2 := by
  have hstep_append : ∀ {l : List α}
      (hpre : ∀ k (hk : k < l.length),
        (c (l[k]'hk) / B) * f (prefixFinset l k) ≤ marginalGain f (prefixFinset l k) (l[k]'hk))
      (hnew : f l.toFinset / B ≤ marginalGain f l.toFinset e / c e)
      (k : ℕ) (hk : k < (l ++ [e]).length),
      (c ((l ++ [e])[k]'hk) / B) * f (prefixFinset (l ++ [e]) k) ≤
        marginalGain f (prefixFinset (l ++ [e]) k) ((l ++ [e])[k]'hk) := by
    intro l hpre hnew k hk
    by_cases hkl : k < l.length
    · rw [List.getElem_append_left hkl, prefixFinset_append_singleton_of_le l e (le_of_lt hkl)]
      exact hpre k hkl
    · have hkeq : k = l.length := by simp at hk; omega
      subst hkeq
      have hget : (l ++ [e])[l.length]'hk = e := by simp
      have hpref : prefixFinset (l ++ [e]) l.length = l.toFinset :=
        prefixFinset_append_length l [e]
      rw [hget, hpref]
      have h1 : (f l.toFinset / B) * c e ≤ marginalGain f l.toFinset e :=
        (le_div_iff₀ hc_e).mp hnew
      linarith [show (c e / B) * f l.toFinset = (f l.toFinset / B) * c e by ring]
  have hlift_X_left : ∀ {x : α}, x ∈ seen → x ∉ (xl ++ [e]).toFinset →
      (∃ t ≤ (xl ++ [e]).length,
        marginalGain f (prefixFinset (xl ++ [e]) t) x / c x < f (prefixFinset (xl ++ [e]) t) / B) ∨
      (∃ k : Fin yl.length, yl[k] = x ∧
        ∃ t ≤ (xl ++ [e]).length,
          marginalGain f (prefixFinset (xl ++ [e]) t) x ≤
            marginalGain f (prefixFinset yl k.val) yl[k]) := by
    intro x hx hnot
    have hnot' : x ∉ xl.toFinset := fun h => hnot (by simp [h])
    rcases hinv.seen_X x hx hnot' with ⟨t, ht, hlt⟩ | ⟨k, hget, t, ht, hle⟩
    · refine Or.inl ⟨t, by simp; omega, ?_⟩
      rwa [prefixFinset_append_singleton_of_le xl e ht]
    · refine Or.inr ⟨k, hget, t, by simp; omega, ?_⟩
      rwa [prefixFinset_append_singleton_of_le xl e ht]
  have hlift_Y_left : ∀ {x : α}, x ∈ seen → x ∉ yl.toFinset →
      (∃ t ≤ yl.length,
        marginalGain f (prefixFinset yl t) x / c x < f (prefixFinset yl t) / B) ∨
      (∃ k : Fin (xl ++ [e]).length, (xl ++ [e])[k] = x ∧
        ∃ t ≤ yl.length,
          marginalGain f (prefixFinset yl t) x ≤
            marginalGain f (prefixFinset (xl ++ [e]) k.val) (xl ++ [e])[k]) := by
    intro x hx hnot
    rcases hinv.seen_Y x hx hnot with ⟨t, ht, hlt⟩ | ⟨k, hget, t, ht, hle⟩
    · exact Or.inl ⟨t, ht, hlt⟩
    · have hk' : k.val < (xl ++ [e]).length := by
        rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt k.isLt
      refine Or.inr ⟨⟨k.val, hk'⟩, ?_, t, ht, ?_⟩
      · change (xl ++ [e])[k.val]'hk' = x
        rw [List.getElem_append_left k.isLt]; exact hget
      · change marginalGain f (prefixFinset yl t) x ≤
          marginalGain f (prefixFinset (xl ++ [e]) k.val) ((xl ++ [e])[k.val]'hk')
        rw [List.getElem_append_left k.isLt,
          prefixFinset_append_singleton_of_le xl e (le_of_lt k.isLt)]
        exact hle
  have hlift_Y_right : ∀ {x : α}, x ∈ seen → x ∉ (yl ++ [e]).toFinset →
      (∃ t ≤ (yl ++ [e]).length,
        marginalGain f (prefixFinset (yl ++ [e]) t) x / c x < f (prefixFinset (yl ++ [e]) t) / B) ∨
      (∃ k : Fin xl.length, xl[k] = x ∧
        ∃ t ≤ (yl ++ [e]).length,
          marginalGain f (prefixFinset (yl ++ [e]) t) x ≤
            marginalGain f (prefixFinset xl k.val) xl[k]) := by
    intro x hx hnot
    have hnot' : x ∉ yl.toFinset := fun h => hnot (by simp [h])
    rcases hinv.seen_Y x hx hnot' with ⟨t, ht, hlt⟩ | ⟨k, hget, t, ht, hle⟩
    · refine Or.inl ⟨t, by simp; omega, ?_⟩
      rwa [prefixFinset_append_singleton_of_le yl e ht]
    · refine Or.inr ⟨k, hget, t, by simp; omega, ?_⟩
      rwa [prefixFinset_append_singleton_of_le yl e ht]
  have hlift_X_right : ∀ {x : α}, x ∈ seen → x ∉ xl.toFinset →
      (∃ t ≤ xl.length,
        marginalGain f (prefixFinset xl t) x / c x < f (prefixFinset xl t) / B) ∨
      (∃ k : Fin (yl ++ [e]).length, (yl ++ [e])[k] = x ∧
        ∃ t ≤ xl.length,
          marginalGain f (prefixFinset xl t) x ≤
            marginalGain f (prefixFinset (yl ++ [e]) k.val) (yl ++ [e])[k]) := by
    intro x hx hnot
    rcases hinv.seen_X x hx hnot with ⟨t, ht, hlt⟩ | ⟨k, hget, t, ht, hle⟩
    · exact Or.inl ⟨t, ht, hlt⟩
    · have hk' : k.val < (yl ++ [e]).length := by
        rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt k.isLt
      refine Or.inr ⟨⟨k.val, hk'⟩, ?_, t, ht, ?_⟩
      · change (yl ++ [e])[k.val]'hk' = x
        rw [List.getElem_append_left k.isLt]; exact hget
      · change marginalGain f (prefixFinset xl t) x ≤
          marginalGain f (prefixFinset (yl ++ [e]) k.val) ((yl ++ [e])[k.val]'hk')
        rw [List.getElem_append_left k.isLt,
          prefixFinset_append_singleton_of_le yl e (le_of_lt k.isLt)]
        exact hle
  have hnodup_xl' : (xl ++ [e]).Nodup :=
    List.nodup_append.mpr ⟨hinv.xl_nodup, List.nodup_singleton e, fun a ha b hb hab => by
      subst hab; rw [List.mem_singleton.mp hb] at ha; exact he_not_xl ha⟩
  have hnodup_yl' : (yl ++ [e]).Nodup :=
    List.nodup_append.mpr ⟨hinv.yl_nodup, List.nodup_singleton e, fun a ha b hb hab => by
      subst hab; rw [List.mem_singleton.mp hb] at ha; exact he_not_yl ha⟩
  unfold laStep
  dsimp only
  split_ifs with hboth hcmp hgx hgy
  · refine ⟨hnodup_xl', hinv.yl_nodup, ?_, ?_, hinv.yl_sub,
      hstep_append hinv.xl_step hboth.1, hinv.yl_step, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz1
      rcases hz1 with hz1 | rfl
      · exact Finset.disjoint_left.mp hinv.disj hz1 hz2
      · exact he_not_yl (List.mem_toFinset.mp hz2)
    · intro z hz
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      rcases hz with hz | rfl
      · exact hinv.xl_sub hz
      · exact he_V1
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd (by simp) hnot
      · exact hlift_X_left hx' hnot
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine Or.inr ⟨⟨xl.length, by simp⟩, by simp, yl.length, le_rfl, ?_⟩
        change marginalGain f (prefixFinset yl yl.length) x ≤
          marginalGain f (prefixFinset (xl ++ [x]) xl.length) ((xl ++ [x])[xl.length]'(by simp))
        have hpref : prefixFinset (xl ++ [x]) xl.length = xl.toFinset :=
          prefixFinset_append_length xl [x]
        have hget : (xl ++ [x])[xl.length]'(by simp) = x := by simp
        rw [hpref, hget, prefixFinset_length]
        exact (div_le_div_iff_of_pos_right hc_e).mp hcmp
      · exact hlift_Y_left hx' hnot
  · push Not at hcmp
    refine ⟨hinv.xl_nodup, hnodup_yl', ?_, hinv.xl_sub, ?_, hinv.xl_step,
      hstep_append hinv.yl_step hboth.2, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz2
      rcases hz2 with hz2 | rfl
      · exact Finset.disjoint_left.mp hinv.disj hz1 hz2
      · exact he_not_xl (List.mem_toFinset.mp hz1)
    · intro z hz
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      rcases hz with hz | rfl
      · exact hinv.yl_sub hz
      · exact he_V1
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine Or.inr ⟨⟨yl.length, by simp⟩, by simp, xl.length, le_rfl, ?_⟩
        change marginalGain f (prefixFinset xl xl.length) x ≤
          marginalGain f (prefixFinset (yl ++ [x]) yl.length) ((yl ++ [x])[yl.length]'(by simp))
        have hpref : prefixFinset (yl ++ [x]) yl.length = yl.toFinset :=
          prefixFinset_append_length yl [x]
        have hget : (yl ++ [x])[yl.length]'(by simp) = x := by simp
        rw [hpref, hget, prefixFinset_length]
        exact le_of_lt ((div_lt_div_iff_of_pos_right hc_e).mp hcmp)
      · exact hlift_X_right hx' hnot
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd (by simp) hnot
      · exact hlift_Y_right hx' hnot
  · have hny : marginalGain f yl.toFinset e / c e < f yl.toFinset / B := by
      by_contra hge
      push Not at hge
      exact hboth ⟨hgx, hge⟩
    refine ⟨hnodup_xl', hinv.yl_nodup, ?_, ?_, hinv.yl_sub,
      hstep_append hinv.xl_step hgx, hinv.yl_step, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz1
      rcases hz1 with hz1 | rfl
      · exact Finset.disjoint_left.mp hinv.disj hz1 hz2
      · exact he_not_yl (List.mem_toFinset.mp hz2)
    · intro z hz
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      rcases hz with hz | rfl
      · exact hinv.xl_sub hz
      · exact he_V1
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd (by simp) hnot
      · exact hlift_X_left hx' hnot
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl ⟨yl.length, le_rfl, by simpa only [prefixFinset_length] using hny⟩
      · exact hlift_Y_left hx' hnot
  · push Not at hgx
    refine ⟨hinv.xl_nodup, hnodup_yl', ?_, hinv.xl_sub, ?_, hinv.xl_step,
      hstep_append hinv.yl_step hgy, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz2
      rcases hz2 with hz2 | rfl
      · exact Finset.disjoint_left.mp hinv.disj hz1 hz2
      · exact he_not_xl (List.mem_toFinset.mp hz1)
    · intro z hz
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      rcases hz with hz | rfl
      · exact hinv.yl_sub hz
      · exact he_V1
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl ⟨xl.length, le_rfl, by simpa only [prefixFinset_length] using hgx⟩
      · exact hlift_X_right hx' hnot
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd (by simp) hnot
      · exact hlift_Y_right hx' hnot
  · push Not at hgx hgy
    refine ⟨hinv.xl_nodup, hinv.yl_nodup, hinv.disj, hinv.xl_sub, hinv.yl_sub,
      hinv.xl_step, hinv.yl_step, ?_, ?_⟩
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl ⟨xl.length, le_rfl, by simpa only [prefixFinset_length] using hgx⟩
      · exact hinv.seen_X x hx' hnot
    · intro x hx hnot
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl ⟨yl.length, le_rfl, by simpa only [prefixFinset_length] using hgy⟩
      · exact hinv.seen_Y x hx' hnot

private theorem laLoop_preserves_inv {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {V1 : Finset α}
    (hc_pos : ∀ e ∈ V1, 0 < c e) :
    ∀ (rem seen xl yl : List α),
      rem.Nodup →
      (∀ e ∈ rem, e ∈ V1) →
      (∀ e ∈ rem, e ∉ xl ∧ e ∉ yl) →
      LALoopInv f c B V1 seen xl yl →
      LALoopInv f c B V1 (rem.reverse ++ seen)
        (laLoop f c B rem (xl, yl)).1 (laLoop f c B rem (xl, yl)).2 := by
  intro rem
  induction rem with
  | nil =>
    intro seen xl yl _ _ _ hinv
    simpa [laLoop] using hinv
  | cons e rest ih =>
    intro seen xl yl hnodup hV1 hfresh hinv
    obtain ⟨he_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have he_V1 : e ∈ V1 := hV1 e (List.mem_cons_self ..)
    have hstep_inv := laStep_preserves_inv he_V1 (hc_pos e he_V1)
      (hfresh e (List.mem_cons_self ..)).1 (hfresh e (List.mem_cons_self ..)).2 hinv
    have hfresh' : ∀ x ∈ rest,
        x ∉ (laStep f c B e (xl, yl)).1 ∧ x ∉ (laStep f c B e (xl, yl)).2 := by
      intro x hx
      have hne : x ≠ e := fun heq => he_not_rest (heq ▸ hx)
      have ⟨hx1, hx2⟩ := hfresh x (List.mem_cons_of_mem e hx)
      unfold laStep
      dsimp only
      split_ifs <;> simp [hx1, hx2, hne]
    have hrec := ih (e :: seen) (laStep f c B e (xl, yl)).1 (laStep f c B e (xl, yl)).2
      hrest_nodup (fun x hx => hV1 x (List.mem_cons_of_mem e hx)) hfresh' hstep_inv
    simpa [laLoop, List.reverse_cons, List.append_assoc] using hrec

private theorem laMainLists_inv {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {xs : List α}
    (hc_pos : ∀ e ∈ xs, 0 < c e) :
    LALoopInv f c B (smallCostList c B xs).toFinset (smallCostList c B xs).reverse
      (laMainLists f c B xs).1 (laMainLists f c B xs).2 := by
  have hnodup : (smallCostList c B xs).Nodup := (List.nodup_eraseDups xs).filter _
  have hc_V1 : ∀ e ∈ (smallCostList c B xs).toFinset, 0 < c e := by
    intro e he
    rw [List.mem_toFinset, smallCostList, List.mem_filter] at he
    exact hc_pos e (List.mem_eraseDups.mp he.1)
  simpa [laMainLists] using
    laLoop_preserves_inv (f := f) (c := c) (B := B) (V1 := (smallCostList c B xs).toFinset)
      hc_V1 (smallCostList c B xs) [] [] [] hnodup
      (fun e he => List.mem_toFinset.mpr he) (fun _ _ => ⟨List.not_mem_nil, List.not_mem_nil⟩)
      (laLoopInv_init f c B _)

/-- Helper: bound `f (X ∪ O₁) ≤ 2 * f X + f Y` from the `LA` loop invariant. -/
private theorem la_union_bound {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B)
    {xl yl : List α} (hyl_nodup : yl.Nodup)
    (hc_pos_xl : ∀ e ∈ xl, 0 < c e) (hc_pos_yl : ∀ e ∈ yl, 0 < c e)
    (hxl_step : ∀ k (hk : k < xl.length),
      (c (xl[k]'hk) / B) * f (prefixFinset xl k) ≤ marginalGain f (prefixFinset xl k) (xl[k]'hk))
    (hyl_step : ∀ k (hk : k < yl.length),
      (c (yl[k]'hk) / B) * f (prefixFinset yl k) ≤ marginalGain f (prefixFinset yl k) (yl[k]'hk))
    {O₁ : Finset α} (hO₁_cost : modularSum c O₁ ≤ B)
    (hc_pos_O₁ : ∀ e ∈ O₁, 0 < c e)
    (hseen : ∀ e ∈ O₁, e ∉ xl.toFinset →
      (∃ t ≤ xl.length, marginalGain f (prefixFinset xl t) e / c e < f (prefixFinset xl t) / B) ∨
      (∃ k : Fin yl.length, yl[k] = e ∧
        ∃ t ≤ xl.length,
          marginalGain f (prefixFinset xl t) e ≤ marginalGain f (prefixFinset yl k.val) yl[k])) :
    f (xl.toFinset ∪ O₁) ≤ 2 * f xl.toFinset + f yl.toFinset := by
  let X := xl.toFinset
  let Y := yl.toFinset
  have hsub_sum := hf_sub.sub_le_sum_marginalGain_sdiff X O₁
  have hmg_xl_nonneg : ∀ k (hk : k < xl.length),
      0 ≤ marginalGain f (prefixFinset xl k) (xl[k]'hk) := by
    intro k hk
    have h1 := hxl_step k hk
    have hc0 : 0 ≤ c (xl[k]'hk) := le_of_lt (hc_pos_xl _ (List.getElem_mem hk))
    have hf0 : 0 ≤ f (prefixFinset xl k) := hf_nonneg _
    have hprod : 0 ≤ (c (xl[k]'hk) / B) * f (prefixFinset xl k) := by positivity
    linarith
  have hmg_yl_nonneg : ∀ k (hk : k < yl.length),
      0 ≤ marginalGain f (prefixFinset yl k) (yl[k]'hk) := by
    intro k hk
    have h1 := hyl_step k hk
    have hc0 : 0 ≤ c (yl[k]'hk) := le_of_lt (hc_pos_yl _ (List.getElem_mem hk))
    have hf0 : 0 ≤ f (prefixFinset yl k) := hf_nonneg _
    have hprod : 0 ≤ (c (yl[k]'hk) / B) * f (prefixFinset yl k) := by positivity
    linarith
  have hxl_pref_le : ∀ {t : ℕ}, t ≤ xl.length → f (prefixFinset xl t) ≤ f X := by
    intro t ht
    simpa only [prefixFinset_length] using
      prefixFinset_mono_of_nonneg_gain hmg_xl_nonneg ht le_rfl
  let yGain : α → ℝ := fun e =>
    if h : ∃ k : Fin yl.length, yl[k] = e then
      marginalGain f (prefixFinset yl h.choose.val) yl[h.choose]
    else 0
  have hpt : ∀ e ∈ O₁ \ X, marginalGain f X e ≤ (c e / B) * f X + yGain e := by
    intro e he
    have heO : e ∈ O₁ := (Finset.mem_sdiff.mp he).1
    have heX : e ∉ X := (Finset.mem_sdiff.mp he).2
    have hce : 0 < c e := hc_pos_O₁ e heO
    have hfX : 0 ≤ f X := hf_nonneg X
    have hterm1_nonneg : 0 ≤ (c e / B) * f X := by positivity
    have hyGain_nonneg : 0 ≤ yGain e := by
      dsimp only [yGain]
      split_ifs with h
      · exact hmg_yl_nonneg h.choose.val h.choose.isLt
      · exact le_rfl
    rcases hseen e heO heX with ⟨t, ht, hlt⟩ | ⟨k, hget, t, ht, hle⟩
    · have hdim : marginalGain f X e ≤ marginalGain f (prefixFinset xl t) e :=
        hf_sub.marginalGain_le e (prefixFinset_subset_toFinset xl t) heX
      have h1 : marginalGain f (prefixFinset xl t) e < (f (prefixFinset xl t) / B) * c e :=
        (div_lt_iff₀ hce).mp hlt
      have h2 : f (prefixFinset xl t) ≤ f X := hxl_pref_le ht
      have h3 : (f (prefixFinset xl t) / B) * c e ≤ (c e / B) * f X := by
        have : (f (prefixFinset xl t) / B) * c e = (c e / B) * f (prefixFinset xl t) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hdim : marginalGain f X e ≤ marginalGain f (prefixFinset xl t) e :=
        hf_sub.marginalGain_le e (prefixFinset_subset_toFinset xl t) heX
      have hex : ∃ idx : Fin yl.length, yl[idx] = e := ⟨k, hget⟩
      have hidx_eq : hex.choose = k := by
        have h1 : yl[hex.choose.val]'hex.choose.isLt = yl[k.val]'k.isLt :=
          hex.choose_spec.trans hget.symm
        ext
        exact (List.Nodup.getElem_inj_iff hyl_nodup).mp h1
      have hy_eq : yGain e = marginalGain f (prefixFinset yl k.val) yl[k] := by
        dsimp only [yGain]
        simp only [hex, ↓reduceDIte, hidx_eq]
      linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum_le
  have hsum1 : ∑ e ∈ O₁ \ X, (c e / B) * f X ≤ f X := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hcost_sdiff : modularSum c (O₁ \ X) ≤ B := by
      have hle : ∑ e ∈ O₁ \ X, c e ≤ ∑ e ∈ O₁, c e :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun e he _ =>
          le_of_lt (hc_pos_O₁ e he)
      exact le_trans hle hO₁_cost
    have hdiv : (∑ e ∈ O₁ \ X, c e) / B ≤ 1 := (div_le_one hB).mpr hcost_sdiff
    have hfX : 0 ≤ f X := hf_nonneg X
    nlinarith
  have hsum2 : ∑ e ∈ O₁ \ X, yGain e ≤ f Y := by
    have htel := sum_marginalGain_prefixFinset f yl (Nat.zero_le yl.length) le_rfl
    rw [prefixFinset_length, prefixFinset_zero, hf_empty, sub_zero] at htel
    have hY_sum : ∑ e ∈ Y, yGain e = f Y := by
      rw [← htel, Nat.Ico_zero_eq_range, sum_toFinset_eq_range yGain hyl_nodup]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k < yl.length := Finset.mem_range.mp hk
      simp only [hkl, ↓reduceDIte]
      have hex : ∃ idx : Fin yl.length, yl[idx] = yl[k]'hkl := ⟨⟨k, hkl⟩, rfl⟩
      have hidx_eq : hex.choose = ⟨k, hkl⟩ := by
        ext
        exact (List.Nodup.getElem_inj_iff hyl_nodup).mp hex.choose_spec
      dsimp only [yGain]
      simp only [hex, ↓reduceDIte, hidx_eq]
      rfl
    rw [← hY_sum]
    have hsub_inter : ∑ e ∈ O₁ \ X, yGain e = ∑ e ∈ (O₁ \ X) ∩ Y, yGain e := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun e he henot => ?_
      have henotY : e ∉ Y := fun hY => henot (Finset.mem_inter.mpr ⟨he, hY⟩)
      have hnex : ¬ ∃ k : Fin yl.length, yl[k] = e := by
        rintro ⟨k, rfl⟩
        exact henotY (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
      simp only [yGain, hnex, ↓reduceDIte]
    rw [hsub_inter]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun e _ _ => ?_
    dsimp only [yGain]
    split_ifs with h
    · exact hmg_yl_nonneg h.choose.val h.choose.isLt
    · exact le_rfl
  linarith

/-- **Lemma 2** (`lem:la1`, `main.tex:290-296`): at the end of the main loop of Algorithm 1 (`LA`),
for any feasible `O₁ ⊆ V₁` (`c(O₁) ≤ B`), `f O₁ ≤ 3 * (f X + f Y)`. -/
theorem la_lemma_2 {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hc_pos : ∀ e ∈ xs, 0 < c e)
    {O₁ : Finset α}
    (hO₁_sub : O₁ ⊆ (smallCostList c B xs).toFinset)
    (hO₁_cost : modularSum c O₁ ≤ B) :
    f O₁ ≤ 3 * (f (laMainLists f c B xs).1.toFinset + f (laMainLists f c B xs).2.toFinset) := by
  have hinv := laMainLists_inv (f := f) (c := c) (B := B) (xs := xs) hc_pos
  set xl := (laMainLists f c B xs).1
  set yl := (laMainLists f c B xs).2
  have hc_pos_V1 : ∀ e ∈ (smallCostList c B xs).toFinset, 0 < c e := by
    intro e he
    rw [List.mem_toFinset, smallCostList, List.mem_filter] at he
    exact hc_pos e (List.mem_eraseDups.mp he.1)
  have hc_pos_xl : ∀ e ∈ xl, 0 < c e :=
    fun e he => hc_pos_V1 e (hinv.xl_sub (List.mem_toFinset.mpr he))
  have hc_pos_yl : ∀ e ∈ yl, 0 < c e :=
    fun e he => hc_pos_V1 e (hinv.yl_sub (List.mem_toFinset.mpr he))
  have hc_pos_O₁ : ∀ e ∈ O₁, 0 < c e := fun e he => hc_pos_V1 e (hO₁_sub he)
  have hseenX : ∀ e ∈ O₁, e ∉ xl.toFinset →
      (∃ t ≤ xl.length, marginalGain f (prefixFinset xl t) e / c e < f (prefixFinset xl t) / B) ∨
      (∃ k : Fin yl.length, yl[k] = e ∧
        ∃ t ≤ xl.length,
          marginalGain f (prefixFinset xl t) e ≤ marginalGain f (prefixFinset yl k.val) yl[k]) :=
    fun e heO henot => hinv.seen_X e (List.mem_reverse.mpr (List.mem_toFinset.mp (hO₁_sub heO)))
      henot
  have hseenY : ∀ e ∈ O₁, e ∉ yl.toFinset →
      (∃ t ≤ yl.length, marginalGain f (prefixFinset yl t) e / c e < f (prefixFinset yl t) / B) ∨
      (∃ k : Fin xl.length, xl[k] = e ∧
        ∃ t ≤ yl.length,
          marginalGain f (prefixFinset yl t) e ≤ marginalGain f (prefixFinset xl k.val) xl[k]) :=
    fun e heO henot => hinv.seen_Y e (List.mem_reverse.mpr (List.mem_toFinset.mp (hO₁_sub heO)))
      henot
  have hX := la_union_bound hf_sub hf_nonneg hf_empty hB hinv.yl_nodup hc_pos_xl hc_pos_yl
    hinv.xl_step hinv.yl_step hO₁_cost hc_pos_O₁ hseenX
  have hY := la_union_bound hf_sub hf_nonneg hf_empty hB hinv.xl_nodup hc_pos_yl hc_pos_xl
    hinv.yl_step hinv.xl_step hO₁_cost hc_pos_O₁ hseenY
  have hdisj_union := le_union_add_union_of_disjoint hf_sub hf_nonneg O₁ xl.toFinset yl.toFinset
    hinv.disj
  rw [Finset.union_comm O₁ xl.toFinset, Finset.union_comm O₁ yl.toFinset] at hdisj_union
  linarith

/-- Feasibility of Algorithm 1 (`LA`): output is a subset of `xs.toFinset` with cost `≤ B`. -/
theorem laAlg_feasible {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) {c : α → ℝ} {B : ℝ} {xs : List α}
    (hB : 0 ≤ B) (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B) :
    laAlg f c B xs ⊆ xs.toFinset ∧ modularSum c (laAlg f c B xs) ≤ B := by
  have hinv := laMainLists_inv (f := f) (c := c) (B := B) (xs := xs) hc_pos
  have hV1_sub : (smallCostList c B xs).toFinset ⊆ xs.toFinset := by
    intro e he
    rw [List.mem_toFinset, smallCostList, List.mem_filter] at he
    exact List.mem_toFinset.mpr (List.mem_eraseDups.mp he.1)
  have hu_eq : xs.eraseDups.toFinset = xs.toFinset := by
    ext e; simp
  have hX'_sub : bestSuffix c B (laMainLists f c B xs).1 ⊆ xs.toFinset :=
    (bestSuffix_subset c B _).trans (hinv.xl_sub.trans hV1_sub)
  have hY'_sub : bestSuffix c B (laMainLists f c B xs).2 ⊆ xs.toFinset :=
    (bestSuffix_subset c B _).trans (hinv.yl_sub.trans hV1_sub)
  have hemax_sub : (maxSingleton f xs.eraseDups).1 ⊆ xs.toFinset :=
    hu_eq ▸ maxSingleton_subset f xs.eraseDups
  have hX'_cost := bestSuffix_cost_le c hB (laMainLists f c B xs).1
  have hY'_cost := bestSuffix_cost_le c hB (laMainLists f c B xs).2
  have hemax_cost : modularSum c (maxSingleton f xs.eraseDups).1 ≤ B :=
    maxSingleton_cost_le f hB fun e he => hc_le e (List.mem_eraseDups.mp he)
  unfold laAlg
  dsimp only
  split_ifs <;> exact ⟨‹_›, ‹_›⟩

/-- Helper: maximal singleton `{e_max}` has value at most `f (laAlg ...)`. -/
theorem maxSingleton_le_laAlg {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) :
    f (maxSingleton f xs.eraseDups).1 ≤ f (laAlg f c B xs) := by
  unfold laAlg
  dsimp only
  split_ifs <;> linarith

/-- **Theorem 1 (Approximation factor)** (`theo:la1`, `main.tex:297-300`):
Algorithm 1 (`LA`) is deterministic and achieves an approximation factor of `19`:
for every feasible subset `O ⊆ V` with `c(O) ≤ B`, `f O ≤ 19 * f (laAlg f c B xs)`. -/
theorem la_theorem_1_approx {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hc_pos : ∀ e ∈ xs, 0 < c e)
    {O : Finset α} (hO_sub : O ⊆ xs.toFinset) (hO_cost : modularSum c O ≤ B) :
    f O ≤ 19 * f (laAlg f c B xs) := by
  have hinv := laMainLists_inv (f := f) (c := c) (B := B) (xs := xs) hc_pos
  set xl := (laMainLists f c B xs).1
  set yl := (laMainLists f c B xs).2
  set V1 := (smallCostList c B xs).toFinset
  set O₁ := O ∩ V1
  set O₂ := O \ V1
  have hO_union : O = O₁ ∪ O₂ := by
    ext x
    by_cases hx : x ∈ V1 <;> simp [O₁, O₂]
  have hsubadd : f O ≤ f O₁ + f O₂ := by
    rw [hO_union]
    exact union_le_add_of_map_empty hf_sub hf_nonneg O₁ O₂
  have hO₁_cost : modularSum c O₁ ≤ B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub he)))) hO_cost
  have hlem2 := la_lemma_2 hf_sub hf_nonneg hf_empty hB hc_pos Finset.inter_subset_right hO₁_cost
  have hV1_half : ∀ e ∈ V1, c e ≤ B / 2 := by
    intro e he
    rw [List.mem_toFinset, smallCostList, List.mem_filter] at he
    exact of_decide_eq_true he.2
  have hV1_pos : ∀ e ∈ V1, 0 < c e := by
    intro e he
    rw [List.mem_toFinset, smallCostList, List.mem_filter] at he
    exact hc_pos e (List.mem_eraseDups.mp he.1)
  have hX_le : f xl.toFinset ≤ 3 * f (bestSuffix c B xl) := by
    have h := prefix_growth_le_mul_bestSuffix (a := 1) hf_sub hf_nonneg hf_empty hB one_pos
      hinv.xl_nodup (fun e he => hV1_pos e (hinv.xl_sub (List.mem_toFinset.mpr he)))
      (fun e he => hV1_half e (hinv.xl_sub (List.mem_toFinset.mpr he)))
      (fun k hk => by simpa only [one_mul] using hinv.xl_step k hk)
    norm_num at h
    exact h
  have hY_le : f yl.toFinset ≤ 3 * f (bestSuffix c B yl) := by
    have h := prefix_growth_le_mul_bestSuffix (a := 1) hf_sub hf_nonneg hf_empty hB one_pos
      hinv.yl_nodup (fun e he => hV1_pos e (hinv.yl_sub (List.mem_toFinset.mpr he)))
      (fun e he => hV1_half e (hinv.yl_sub (List.mem_toFinset.mpr he)))
      (fun k hk => by simpa only [one_mul] using hinv.yl_step k hk)
    norm_num at h
    exact h
  have hX'_le_S : f (bestSuffix c B xl) ≤ f (laAlg f c B xs) := by
    unfold laAlg; dsimp only; split_ifs <;> linarith
  have hY'_le_S : f (bestSuffix c B yl) ≤ f (laAlg f c B xs) := by
    unfold laAlg; dsimp only; split_ifs <;> linarith
  have hemax_le_S : f (maxSingleton f xs.eraseDups).1 ≤ f (laAlg f c B xs) :=
    maxSingleton_le_laAlg f c B xs
  have hO₂_card : O₂.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have ha_gt : B / 2 < c a := by
      have haO : a ∈ O := (Finset.mem_sdiff.mp ha).1
      have haV1 : a ∉ V1 := (Finset.mem_sdiff.mp ha).2
      by_contra hle; push Not at hle
      apply haV1
      rw [List.mem_toFinset, smallCostList, List.mem_filter]
      exact ⟨List.mem_eraseDups.mpr (List.mem_toFinset.mp (hO_sub haO)), decide_eq_true hle⟩
    have hb_gt : B / 2 < c b := by
      have hbO : b ∈ O := (Finset.mem_sdiff.mp hb).1
      have hbV1 : b ∉ V1 := (Finset.mem_sdiff.mp hb).2
      by_contra hle; push Not at hle
      apply hbV1
      rw [List.mem_toFinset, smallCostList, List.mem_filter]
      exact ⟨List.mem_eraseDups.mpr (List.mem_toFinset.mp (hO_sub hbO)), decide_eq_true hle⟩
    have hpair_sub : ({a, b} : Finset α) ⊆ O := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (Finset.mem_sdiff.mp ha).1
      · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_sdiff.mp hb).1
    have hsum_pair : c a + c b ≤ modularSum c O := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
        fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub he)))
      rwa [Finset.sum_pair hab] at hle
    linarith
  have hO₂_le : f O₂ ≤ f (laAlg f c B xs) := by
    rcases eq_empty_or_singleton_of_card_le_one hO₂_card with h0 | ⟨a, h1⟩
    · rw [h0, hf_empty]
      exact hf_nonneg _
    · rw [h1]
      have haO : a ∈ O := (Finset.mem_sdiff.mp (h1 ▸ Finset.mem_singleton_self a)).1
      have ha_u : a ∈ xs.eraseDups := List.mem_eraseDups.mpr (List.mem_toFinset.mp (hO_sub haO))
      exact le_trans (singleton_le_maxSingleton f ha_u) hemax_le_S
  linarith

/-- Corollary of Theorem 1 in terms of `optValue`: `optValue f c xs B ≤ 19 * f (laAlg f c B xs)`. -/
theorem la_theorem_1_optValue {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ S, 0 ≤ f S) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hc_pos : ∀ e ∈ xs, 0 < c e) :
    optValue f c xs B ≤ 19 * f (laAlg f c B xs) := by
  obtain ⟨O, hO_sub, hO_cost, hO_eq⟩ := exists_opt_subset f c xs (le_of_lt hB)
  rw [← hO_eq]
  exact la_theorem_1_approx hf_sub hf_nonneg hf_empty hB hc_pos hO_sub hO_cost

/-! ## Query-tree equivalence and `O(n)` query complexity (Theorem 1) -/

private theorem eval_scanMaxSingletonM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (best : Finset α) (bestVal : ℝ) (rest : List α) :
    (scanMaxSingletonM ValueQuery.ask best bestVal rest).eval oracle =
      scanMaxSingleton (fun S => oracle (.value S)) best bestVal rest := by
  induction rest generalizing best bestVal with
  | nil => simp [scanMaxSingletonM, scanMaxSingleton]
  | cons e rest ih =>
    simp only [scanMaxSingletonM, scanMaxSingleton, FreeM.eval_bind, ValueQuery.eval_ask]
    by_cases h : bestVal < oracle (.value {e})
    · simp only [h, ↓reduceIte]
      exact ih {e} (oracle (.value {e}))
    · simp only [h, ↓reduceIte]
      exact ih best bestVal

private theorem eval_maxSingletonM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (u : List α) :
    (maxSingletonM ValueQuery.ask u).eval oracle =
      maxSingleton (fun S => oracle (.value S)) u := by
  cases u with
  | nil => simp [maxSingletonM, maxSingleton]
  | cons e rest =>
    simp only [maxSingletonM, maxSingleton, FreeM.eval_bind, ValueQuery.eval_ask]
    exact eval_scanMaxSingletonM oracle {e} (oracle (.value {e})) rest

private theorem eval_laLoopM_step {α : Type}
    (P : List α × List α × ℝ × ℝ → List α × List α → Prop)
    (xl yl : List α) (e : α) (vx vy vx' vy' ce B : ℝ)
    (hX : P (xl ++ [e], yl, vx', vy) (xl ++ [e], yl))
    (hY : P (xl, yl ++ [e], vx, vy') (xl, yl ++ [e]))
    (hN : P (xl, yl, vx, vy) (xl, yl)) :
    let gx := (vx' - vx) / ce
    let gy := (vy' - vy) / ce
    let tx := vx / B
    let ty := vy / B
    P (if tx ≤ gx ∧ ty ≤ gy then
         if gy ≤ gx then (xl ++ [e], yl, vx', vy) else (xl, yl ++ [e], vx, vy')
       else if tx ≤ gx then (xl ++ [e], yl, vx', vy)
       else if ty ≤ gy then (xl, yl ++ [e], vx, vy')
       else (xl, yl, vx, vy))
      (if tx ≤ gx ∧ ty ≤ gy then
         if gy ≤ gx then (xl ++ [e], yl) else (xl, yl ++ [e])
       else if tx ≤ gx then (xl ++ [e], yl)
       else if ty ≤ gy then (xl, yl ++ [e])
       else (xl, yl)) := by
  dsimp only
  split_ifs <;> assumption

private theorem eval_laLoopM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (rem : List α) (xl yl : List α) :
    let f := fun S => oracle (.value S)
    let res := (laLoopM ValueQuery.ask c B rem (xl, yl, f xl.toFinset, f yl.toFinset)).eval oracle
    res.1 = (laLoop f c B rem (xl, yl)).1 ∧ res.2.1 = (laLoop f c B rem (xl, yl)).2 := by
  induction rem generalizing xl yl with
  | nil =>
    simp [laLoopM, laLoop]
  | cons e rest ih =>
    dsimp only
    rw [laLoopM, FreeM.eval_bind, ValueQuery.eval_ask, FreeM.eval_bind, ValueQuery.eval_ask,
      laLoop, laStep]
    simp only [marginalGain]
    have hxl_ins : insert e xl.toFinset = (xl ++ [e]).toFinset := by ext x; simp
    have hyl_ins : insert e yl.toFinset = (yl ++ [e]).toFinset := by ext x; simp
    exact eval_laLoopM_step
      (fun a b =>
        ((laLoopM ValueQuery.ask c B rest a).eval oracle).1 =
          (laLoop (fun S => oracle (.value S)) c B rest b).1 ∧
        ((laLoopM ValueQuery.ask c B rest a).eval oracle).2.1 =
          (laLoop (fun S => oracle (.value S)) c B rest b).2)
      xl yl e (oracle (.value xl.toFinset)) (oracle (.value yl.toFinset))
      (oracle (.value (insert e xl.toFinset))) (oracle (.value (insert e yl.toFinset))) (c e) B
      (by rw [hxl_ins]; exact ih (xl ++ [e]) yl)
      (by rw [hyl_ins]; exact ih xl (yl ++ [e]))
      (ih xl yl)

/-- Evaluating `laQuery c B xs` against `ValueQuery.oracleOf f` agrees identically with `laAlg`. -/
theorem eval_laQuery_oracleOf {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) :
    (laQuery c B xs).eval (ValueQuery.oracleOf f) = laAlg f c B xs := by
  let o : {ι : Type} → ValueQuery α ℝ ι → ι := ValueQuery.oracleOf f
  have hloop := eval_laLoopM o c B (smallCostList c B xs) [] []
  have hmax := eval_maxSingletonM o xs.eraseDups
  simp only [laQuery, laAlgM, laAlg, laMainLists, FreeM.eval_bind, ValueQuery.eval_ask,
    FreeM.eval_pure]
  change (let (emax, vemax) := (maxSingletonM ValueQuery.ask xs.eraseDups).eval o
    let v0 := o (.value ∅)
    let (xl, yl, _, _) := (laLoopM ValueQuery.ask c B (smallCostList c B xs)
      ([], [], v0, v0)).eval o
    let X' := bestSuffix c B xl
    let Y' := bestSuffix c B yl
    let vX' := o (.value X')
    let vY' := o (.value Y')
    let (best1, vbest1) := if vX' < vY' then (Y', vY') else (X', vX')
    if vbest1 < vemax then emax else best1) = _
  rw [hmax]
  dsimp only
  have hloop1 : ((laLoopM ValueQuery.ask c B (smallCostList c B xs)
      ([], [], o (.value ∅), o (.value ∅))).eval o).1 =
      (laLoop f c B (smallCostList c B xs) ([], [])).1 := by
    simpa [o] using hloop.1
  have hloop2 : ((laLoopM ValueQuery.ask c B (smallCostList c B xs)
      ([], [], o (.value ∅), o (.value ∅))).eval o).2.1 =
      (laLoop f c B (smallCostList c B xs) ([], [])).2 := by
    simpa [o] using hloop.2
  rw [hloop1, hloop2]
  simp only [o, ValueQuery.oracleOf_value, maxSingleton_snd]
  by_cases h1 : f (bestSuffix c B (laLoop f c B (smallCostList c B xs) ([], [])).1) <
      f (bestSuffix c B (laLoop f c B (smallCostList c B xs) ([], [])).2)
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

private theorem countQueries_scanMaxSingletonM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (best : Finset α) (bestVal : ℝ) (rest : List α) :
    (scanMaxSingletonM ValueQuery.ask best bestVal rest).countQueries oracle = rest.length := by
  induction rest generalizing best bestVal with
  | nil => simp [scanMaxSingletonM]
  | cons e rest ih =>
    simp only [scanMaxSingletonM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, List.length_cons]
    by_cases h : bestVal < oracle (.value {e})
    · simp only [h, ↓reduceIte, ih, Nat.add_comm]
    · simp only [h, ↓reduceIte, ih, Nat.add_comm]

private theorem countQueries_maxSingletonM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (u : List α) :
    (maxSingletonM ValueQuery.ask u).countQueries oracle ≤ u.length + 1 := by
  cases u with
  | nil => simp [maxSingletonM]
  | cons e rest =>
    simp only [maxSingletonM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, countQueries_scanMaxSingletonM, List.length_cons]
    omega

private theorem countQueries_laLoopM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (rem : List α) (st : List α × List α × ℝ × ℝ) :
    (laLoopM ValueQuery.ask c B rem st).countQueries oracle = 2 * rem.length := by
  induction rem generalizing st with
  | nil => simp [laLoopM]
  | cons e rest ih =>
    rcases st with ⟨xl, yl, vx, vy⟩
    simp only [laLoopM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, ih, List.length_cons]
    omega

/-- **Theorem 1 (Query complexity)** (`theo:la1`, `main.tex:297-300`):
Algorithm 1 (`LA`) makes at most `3 * n + 4` value-oracle queries (`O(n)`) against any oracle. -/
theorem la_theorem_1_queries {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ) (xs : List α) :
    (laQuery c B xs).countQueries oracle ≤ 3 * xs.length + 4 := by
  simp only [laQuery, laAlgM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
    ValueQuery.eval_ask, countQueries_laLoopM, FreeM.countQueries_pure]
  have hmax := countQueries_maxSingletonM oracle xs.eraseDups
  have h1 : xs.eraseDups.length ≤ xs.length := by
    rw [List.length_eraseDups]
    exact List.toFinset_card_le xs
  have h2 : (smallCostList c B xs).length ≤ xs.eraseDups.length := List.length_filter_le _ _
  omega

/-- Uniform `Cslib.Query.UpperBound` for Algorithm 1 (`LA`): `3 * n + 4 = O(n)` queries. -/
theorem laQuery_upperBound {α : Type} [DecidableEq α] (c : α → ℝ) (B : ℝ) :
    UpperBound (fun xs : List α => laQuery c B xs) List.length (fun n => 3 * n + 4) :=
  UpperBound.of_pointwise
    (fun _ _ h => by omega)
    (fun oracle xs => la_theorem_1_queries oracle c B xs)

end Papers.arxiv_2305_10292
