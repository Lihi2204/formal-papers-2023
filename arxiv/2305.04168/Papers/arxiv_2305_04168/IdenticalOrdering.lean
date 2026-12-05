module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, Ryoga Mahara, Souta
   Sakamoto, "EFX Allocations for Indivisible Chores: Matching-Based Approach",
   arXiv:2305.04168, https://arxiv.org/abs/2305.04168. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Papers.arxiv_2305_04168.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Perm.Basic

/-!
# EFX Allocations when `n - 1` Agents Have Identical Ordering Costs (`arXiv:2305.04168`, Section 4)

This module formalizes Section 4 of Kobayashi, Mahara, and Sakamoto,
*EFX Allocations for Indivisible Chores: Matching-Based Approach* (`arXiv:2305.04168`):
identical ordering cost functions, Lemma 4.2, Algorithm 2,
Theorem 4.1 (`\label{thm:ordering}` / Result 1.2 `\label{res:2}`), and the Section 4 remark
generalizing the remaining agent to an arbitrary monotone (possibly non-additive) cost function.

## Main definitions

* `Papers.arxiv_2305_04168.IdenticalOrderingPair`, `HasIdenticalOrderingExcept`:
  pairwise and `(n - 1)`-agent identical ordering cost functions.
* `Papers.arxiv_2305_04168.sortChoresDesc`, `alg2InsertSlot`, `alg2`, `alg2Timed`:
  computable Algorithm 2 and its `TimeM ℕ`-instrumented version.

## Main results

* `Papers.arxiv_2305_04168.exists_giveGood_hasPerfectMatching_of_le_except`,
  `lemma_add`: Lemma 4.2, both for a general monotone remaining agent and
  for `AdditiveValuation`.
* `Papers.arxiv_2305_04168.alg2_isComplete_and_isChoreEFX`,
  `exists_isChoreEFX_of_identicalOrdering_generalLast`,
  `exists_isChoreEFX_of_identicalOrdering`, `alg2Timed_spec`:
  Theorem 4.1, Result 1.2, and the Section 4 remark.
-/

public section

namespace Papers.arxiv_2305_04168

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Circuits.BipartiteMatching
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Identical ordering cost functions -/

section IdenticalOrderingDefs

variable {n m : ℕ} {R : Type*} [LinearOrder R]

/-- Two item-cost functions `w₁, w₂ : Fin m → R` have identical ordering if
`w₁ e < w₁ e' ↔ w₂ e < w₂ e'` for all chores `e, e'`. -/
@[expose] def IdenticalOrderingPair (w₁ w₂ : Fin m → R) : Prop :=
  ∀ e e' : Fin m, w₁ e < w₁ e' ↔ w₂ e < w₂ e'

theorem IdenticalOrderingPair.le_iff {w₁ w₂ : Fin m → R} (h : IdenticalOrderingPair w₁ w₂)
    (e e' : Fin m) : w₁ e ≤ w₁ e' ↔ w₂ e ≤ w₂ e' := by
  rw [← not_lt, ← not_lt, h e' e]

/-- All agents other than `i₀` have pairwise identical ordering additive cost functions. -/
@[expose] def HasIdenticalOrderingExcept [AddCommMonoid R] (W : AdditiveValuation n m R)
    (i₀ : Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ i₀ → j ≠ i₀ → IdenticalOrderingPair (W.weight i) (W.weight j)

end IdenticalOrderingDefs

/-! ### Lemma 4.2 -/

section LemmaAdd

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- Auxiliary path-cycle rotation used in Case 2 of Lemma 4.2:
given a first visit `g^[t] x₀ = i₀` with `t > 0` and `g^[k] x₀ ≠ i₀` for all `k < t`,
there is a permutation `σ` mapping `i₀ ↦ x₀`, `g^[k] x₀ ↦ g^[k+1] x₀` for `k < t`, and fixing
all other vertices. -/
private theorem exists_perm_rotate_path_to_sink {α : Type*} [Finite α]
    (g : α → α) {x₀ i₀ : α} {t : ℕ} (ht_pos : 0 < t)
    (hreach : g^[t] x₀ = i₀) (hfirst : ∀ k < t, g^[k] x₀ ≠ i₀) :
    ∃ (P : Finset α) (σ : Equiv.Perm α),
      i₀ ∉ P ∧
      x₀ ∈ P ∧
      g^[t - 1] x₀ ∈ P ∧
      (∀ a ∈ P, a ≠ i₀) ∧
      σ i₀ = x₀ ∧
      (∀ a ∈ P, σ a = g a) ∧
      (∀ a ∈ P, a ≠ g^[t - 1] x₀ → g a ≠ i₀) ∧
      (∀ a, a ≠ i₀ → a ∉ P → σ a = a) := by
  classical
  -- First show the prefix `k ↦ g^[k] x₀` is injective on `0 ≤ k < t`
  have hinj_prefix : ∀ a < t, ∀ b < t, g^[a] x₀ = g^[b] x₀ → a = b := by
    have hlt_false : ∀ a b : ℕ, a < b → b < t → g^[a] x₀ = g^[b] x₀ → False := by
      intro a b hab hbt heq
      have hred := Cslib.FunctionalGraph.iterate_add_mod_sub hab.le heq (by omega : a ≤ t)
      have hmod := Nat.mod_lt (t - a) (Nat.sub_pos_of_lt hab)
      exact hfirst (a + (t - a) % (b - a)) (by omega) (hred.trans hreach)
    intro a ha b hb heq
    rcases lt_trichotomy a b with h | rfl | h
    · exact (hlt_false a b h hb heq).elim
    · rfl
    · exact (hlt_false b a h ha heq.symm).elim
  let P : Finset α := (Finset.range t).image (fun k => g^[k] x₀)
  have hi₀_notMem : i₀ ∉ P := by
    intro hmem
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
    exact hfirst k (Finset.mem_range.mp hk) heq
  have hx₀_mem : x₀ ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ht_pos, rfl⟩
  have hlast_mem : g^[t - 1] x₀ ∈ P :=
    Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hP_ne_i₀ : ∀ a ∈ P, a ≠ i₀ := fun a ha hEq => hi₀_notMem (hEq ▸ ha)
  have hg_last : g (g^[t - 1] x₀) = i₀ := by
    rw [← Function.iterate_succ_apply' g (t - 1) x₀, Nat.succ_eq_add_one,
      Nat.sub_add_cancel ht_pos, hreach]
  have hg_in_P_or_i₀ : ∀ a ∈ P, g a ∈ P ∨ g a = i₀ := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hklt : k < t := Finset.mem_range.mp hk
    rw [← Function.iterate_succ_apply' g k x₀, Nat.succ_eq_add_one]
    by_cases hlast : k + 1 = t
    · exact Or.inr (hlast ▸ hreach)
    · exact Or.inl (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩)
  have hg_ne_x₀ : ∀ a ∈ P, g a ≠ x₀ := by
    intro a ha hEq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hklt : k < t := Finset.mem_range.mp hk
    rw [← Function.iterate_succ_apply' g k x₀, Nat.succ_eq_add_one] at hEq
    by_cases hlast : k + 1 = t
    · rw [hlast, hreach] at hEq
      exact hfirst 0 ht_pos hEq.symm
    · have := hinj_prefix (k + 1) (by omega) 0 ht_pos hEq
      omega
  have hg_inj : Set.InjOn g (P : Set α) := by
    intro a ha b hb hab
    obtain ⟨ka, hka, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨kb, hkb, rfl⟩ := Finset.mem_image.mp hb
    have hka_lt : ka < t := Finset.mem_range.mp hka
    have hkb_lt : kb < t := Finset.mem_range.mp hkb
    have hsucc : g^[ka + 1] x₀ = g^[kb + 1] x₀ := by
      simpa only [Function.iterate_succ_apply'] using hab
    by_cases h1 : ka + 1 = t <;> by_cases h2 : kb + 1 = t
    · have : ka = kb := by omega
      rw [this]
    · rw [h1, hreach] at hsucc
      exact absurd hsucc.symm (hfirst (kb + 1) (by omega))
    · rw [h2, hreach] at hsucc
      exact absurd hsucc (hfirst (ka + 1) (by omega))
    · have := hinj_prefix (ka + 1) (by omega) (kb + 1) (by omega) hsucc
      have : ka = kb := by omega
      rw [this]
  let τ : α → α := fun a => if a = i₀ then x₀ else if a ∈ P then g a else a
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    dsimp only [τ] at hab
    by_cases hai : a = i₀ <;> by_cases hbi : b = i₀
    · exact hai.trans hbi.symm
    · rw [ite_eq_left hai, ite_eq_right hbi] at hab
      by_cases hbP : b ∈ P
      · rw [ite_eq_left hbP] at hab
        exact absurd hab.symm (hg_ne_x₀ b hbP)
      · rw [ite_eq_right hbP] at hab
        exact absurd (hab ▸ hx₀_mem) hbP
    · rw [ite_eq_right hai, ite_eq_left hbi] at hab
      by_cases haP : a ∈ P
      · rw [ite_eq_left haP] at hab
        exact absurd hab (hg_ne_x₀ a haP)
      · rw [ite_eq_right haP] at hab
        exact absurd (hab.symm ▸ hx₀_mem) haP
    · rw [ite_eq_right hai, ite_eq_right hbi] at hab
      by_cases haP : a ∈ P <;> by_cases hbP : b ∈ P
      · rw [ite_eq_left haP, ite_eq_left hbP] at hab
        exact hg_inj haP hbP hab
      · rw [ite_eq_left haP, ite_eq_right hbP] at hab
        rcases hg_in_P_or_i₀ a haP with hP | hi
        · exact absurd (hab ▸ hP) hbP
        · exact absurd (hab.symm.trans hi) hbi
      · rw [ite_eq_right haP, ite_eq_left hbP] at hab
        rcases hg_in_P_or_i₀ b hbP with hP | hi
        · exact absurd (hab.symm ▸ hP) haP
        · exact absurd (hab.trans hi) hai
      · rw [ite_eq_right haP, ite_eq_right hbP] at hab
        exact hab
  refine ⟨P, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj),
    hi₀_notMem, hx₀_mem, hlast_mem, hP_ne_i₀, ?_, ?_, ?_, ?_⟩
  · change τ i₀ = x₀
    simp [τ]
  · intro a ha
    change τ a = g a
    simp [τ, hP_ne_i₀ a ha, ha]
  · intro a ha hne heq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hklt : k < t := Finset.mem_range.mp hk
    by_cases hlast : k + 1 = t
    · exact hne (congrArg (fun j => g^[j] x₀) (by omega))
    · rw [← Function.iterate_succ_apply' g k x₀, Nat.succ_eq_add_one] at heq
      exact hfirst (k + 1) (by omega) heq
  · intro a hai haP
    change τ a = a
    simp [τ, hai, haP]

/-- **Lemma 4.2**, in generalized form where the distinguished agent `i₀`
may have an arbitrary monotone cost function (Section 4 remark): if `G_A` has a perfect matching
and every agent `i ≠ i₀` is additive with `c_i(e) ≤ c_i(e')` for all `e' ∈ M'`, then there exists
a slot `u* ∈ U` such that adding `e` to `A_{u*}` preserves the existence of a perfect matching in
the EFX-graph. -/
theorem exists_giveGood_hasPerfectMatching_of_le_except
    (V : MonotoneValuation n m R) (i₀ : Fin n) (w : Fin n → Fin m → R)
    (hadd : ∀ i : Fin n, i ≠ i₀ → ∀ S : Finset (Fin m), V.val i S = ∑ f ∈ S, w i f)
    {A : BundleAllocation n m} (hpm : HasPerfectMatching (efxGraph V A))
    {e : Fin m} (he : e ∉ A.allocatedGoods)
    (hmin : ∀ i : Fin n, i ≠ i₀ → ∀ e' ∈ A.allocatedGoods, w i e ≤ w i e') :
    ∃ u : Fin n, HasPerfectMatching (efxGraph V (A.giveGood u e he)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i₀
  obtain ⟨X, hX_bool⟩ := hpm
  have hX : ∀ i : Fin n, efxEdge V A i (X i) := fun i =>
    (efxGraph_eq_true_iff V A i _).mp (hX_bool i)
  let f : Fin n → Fin n := minCostBundle V hn A
  let g : Fin n → Fin n := fun i => if i = i₀ then i₀ else X.symm (f i)
  by_cases hreach : ∀ x : Fin n, ∃ t : ℕ, g^[t] x = i₀
  · -- Case 2: `D_A` has no directed cycles; add `e` to `X(i₀)`
    let uStar : Fin n := X i₀
    let A' : BundleAllocation n m := A.giveGood uStar e he
    refine ⟨uStar, ?_⟩
    by_cases hself : efxEdge V A' i₀ uStar
    · refine ⟨X, fun j => (efxGraph_eq_true_iff V A' j _).mpr ?_⟩
      by_cases hji : j = i₀
      · exact hji ▸ hself
      · exact efxEdge_giveGood_of_ne V he (X.injective.ne hji) (hX j)
    · let u : Fin n := minCostBundle V hn A' i₀
      have hu_edge : efxEdge V A' i₀ u := (efxMinEdge_minCostBundle V hn A' i₀).1
      have hu_ne : u ≠ uStar := fun hEq => hself (hEq ▸ hu_edge)
      let x₀ : Fin n := X.symm u
      have hx₀_ne : x₀ ≠ i₀ := fun hEq => hu_ne (by
        have : X x₀ = X i₀ := congrArg X hEq
        simpa [x₀, uStar] using this)
      obtain ⟨t, _, ht_eq, ht_first⟩ :=
        Cslib.FunctionalGraph.exists_first_visit g (· = i₀) x₀ (hreach x₀)
      have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => hx₀_ne (by simpa [h0] using ht_eq)
      obtain ⟨P, σ, hi₀_notP, _, _, hP_ne_i₀, hσ_i₀, hσ_P, hP_g_ne, hσ_out⟩ :=
        exists_perm_rotate_path_to_sink g ht_pos ht_eq ht_first
      let X' : Equiv.Perm (Fin n) := σ.trans X
      refine ⟨X', fun j => (efxGraph_eq_true_iff V A' j _).mpr ?_⟩
      by_cases hji : j = i₀
      · rw [hji]
        have hX'i : X' i₀ = u := by simp [X', hσ_i₀, x₀]
        rwa [hX'i]
      · by_cases hjP : j ∈ P
        · have hX'j : X' j = f j := by
            simp only [X', Equiv.trans_apply, hσ_P j hjP, g, ite_eq_right hji,
              Equiv.apply_symm_apply]
          rw [hX'j]
          by_cases hlast : j = g^[t - 1] x₀
          · have hfj_eq : f j = uStar := by
              have hgj : g j = i₀ := by
                rw [hlast, ← Function.iterate_succ_apply' g (t - 1) x₀, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel ht_pos, ht_eq]
              have hgj' : X.symm (f j) = i₀ := by
                simpa [g, ite_eq_right hji] using hgj
              simpa [uStar] using congrArg X hgj'
            rw [hfj_eq]
            exact efxEdge_giveGood_self_of_min_additive V (hadd j hji) he (hmin j hji)
              (hfj_eq ▸ efxMinEdge_minCostBundle V hn A j)
          · have hgj_ne : g j ≠ i₀ := hP_g_ne j hjP hlast
            have hfj_ne : f j ≠ uStar := by
              intro hEq
              apply hgj_ne
              simp [g, ite_eq_right hji, hEq, uStar]
            exact efxEdge_giveGood_of_ne V he hfj_ne (efxMinEdge_minCostBundle V hn A j).1
        · have hX'j : X' j = X j := by simp [X', hσ_out j hji hjP]
          rw [hX'j]
          exact efxEdge_giveGood_of_ne V he (X.injective.ne hji) (hX j)
  · -- Case 1: `D_A` has a directed cycle avoiding `i₀`
    push Not at hreach
    obtain ⟨x, hx_never⟩ := hreach
    obtain ⟨t₀, ht₀⟩ := Cslib.FunctionalGraph.exists_iterate_mem_periodicPts g x
    let y : Fin n := g^[t₀] x
    obtain ⟨C, σ, hyC, hC_iter, hσ_in, hσ_out⟩ := exists_perm_rotate_periodic_cycle g ht₀
    have hC_ne : ∀ a ∈ C, a ≠ i₀ := by
      intro a ha
      obtain ⟨k, rfl⟩ := hC_iter a ha
      simpa [y, ← Function.iterate_add_apply] using hx_never (k + t₀)
    let X' : Equiv.Perm (Fin n) := σ.trans X
    have hX'_edge : ∀ j : Fin n, efxEdge V A j (X' j) := by
      intro j
      by_cases hjC : j ∈ C
      · have hne : j ≠ i₀ := hC_ne j hjC
        have hX'j : X' j = f j := by
          simp only [X', Equiv.trans_apply, hσ_in j hjC, g, ite_eq_right hne,
            Equiv.apply_symm_apply]
        rw [hX'j]
        exact (efxMinEdge_minCostBundle V hn A j).1
      · simp only [X', Equiv.trans_apply, hσ_out j hjC]
        exact hX j
    have hy_ne : y ≠ i₀ := hC_ne y hyC
    have hX'y : X' y = f y := by
      simp only [X', Equiv.trans_apply, hσ_in y hyC, g, ite_eq_right hy_ne, Equiv.apply_symm_apply]
    have hmin_y : efxMinEdge V A y (X' y) := hX'y ▸ efxMinEdge_minCostBundle V hn A y
    refine ⟨X' y, X', fun j => (efxGraph_eq_true_iff _ _ j _).mpr ?_⟩
    exact perfectMatching_giveGood_of_efxMinEdge_additive V (hadd y hy_ne) hX'_edge hmin_y he
      (hmin y hy_ne) j

/-- **Lemma 4.2** specialized to `AdditiveValuation`. -/
theorem lemma_add (W : AdditiveValuation n m R) (i₀ : Fin n)
    {A : BundleAllocation n m} (hpm : HasPerfectMatching (efxGraph W.toMonotoneValuation A))
    {e : Fin m} (he : e ∉ A.allocatedGoods)
    (hmin : ∀ i : Fin n, i ≠ i₀ → ∀ e' ∈ A.allocatedGoods, W.weight i e ≤ W.weight i e') :
    ∃ u : Fin n,
      HasPerfectMatching (efxGraph W.toMonotoneValuation (A.giveGood u e he)) :=
  exists_giveGood_hasPerfectMatching_of_le_except W.toMonotoneValuation i₀ W.weight
    (fun _ _ _ => rfl) hpm he hmin

end LemmaAdd

/-! ### Algorithm 2 and Theorem 4.1 -/

section SortChores

variable {m : ℕ} {R : Type*} [LinearOrder R]

/-- Computably sorts all chores `Fin m` in non-increasing order of `key : Fin m → R`
(Line 2 of Algorithm 2). -/
def sortChoresDesc (key : Fin m → R) : List (Fin m) :=
  (List.finRange m).mergeSort (fun a b => decide (key b ≤ key a))

private theorem sortChoresDesc_perm (key : Fin m → R) :
    (sortChoresDesc key).Perm (List.finRange m) :=
  List.mergeSort_perm _ _

private theorem sortChoresDesc_nodup (key : Fin m → R) : (sortChoresDesc key).Nodup :=
  (sortChoresDesc_perm key).nodup_iff.mpr (List.nodup_finRange m)

private theorem sortChoresDesc_length (key : Fin m → R) : (sortChoresDesc key).length = m := by
  rw [(sortChoresDesc_perm key).length_eq, List.length_finRange]

private theorem mem_sortChoresDesc (key : Fin m → R) (e : Fin m) : e ∈ sortChoresDesc key :=
  (sortChoresDesc_perm key).symm.subset (List.mem_finRange e)

private theorem sortChoresDesc_pairwise (key : Fin m → R) :
    (sortChoresDesc key).Pairwise (fun a b => key b ≤ key a) := by
  have hpw := List.pairwise_mergeSort (l := List.finRange m)
    (le := fun a b => decide (key b ≤ key a))
    (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
    (fun a b => by
      rcases le_total (key b) (key a) with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
  exact hpw.imp fun h => of_decide_eq_true h

private theorem sortChoresDesc_antitone (key : Fin m → R) {s t : ℕ}
    (hst : s < t) (ht : t < (sortChoresDesc key).length) :
    key (sortChoresDesc key)[t] ≤ key (sortChoresDesc key)[s] :=
  List.pairwise_iff_getElem.mp (sortChoresDesc_pairwise key) s t (lt_trans hst ht) ht hst

end SortChores

section Algorithm2

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- Representative identical-ordering key: picks the smallest agent `≠ i₀` if `n ≥ 2`, or the
zero key if `n = 1`. -/
def representativeKey (w : Fin n → Fin m → R) (i₀ : Fin n) : Fin m → R :=
  if h : (Finset.univ.erase i₀).Nonempty then w ((Finset.univ.erase i₀).min' h) else fun _ => 0

/-- Single insertion step of Algorithm 2 (`\label{alg:02}`, lines 4–6): searches `u ∈ Fin n` via
`decidePerfectMatching` for a slot `u*` keeping a perfect matching in `G_{A'}`, and adds `e` to
`A_{u*}`. -/
def alg2InsertSlot (V : MonotoneValuation n m R) (hn : 0 < n) (A : BundleAllocation n m)
    (e : Fin m) (he : e ∉ A.allocatedGoods) : Fin n :=
  let good := Finset.univ.filter fun u : Fin n =>
    decidePerfectMatching (efxGraph V (A.giveGood u e he)) = true
  if h : good.Nonempty then good.min' h else ⟨0, hn⟩

omit [AddCommMonoid R] [IsOrderedCancelAddMonoid R] in
/-- Whenever some slot `u ∈ Fin n` preserves a perfect matching in the EFX-graph after adding `e`,
`alg2InsertSlot V hn A e he` selects such a slot. -/
theorem alg2InsertSlot_spec (V : MonotoneValuation n m R) (hn : 0 < n)
    {A : BundleAllocation n m} {e : Fin m} (he : e ∉ A.allocatedGoods)
    (hex : ∃ u : Fin n, HasPerfectMatching (efxGraph V (A.giveGood u e he))) :
    HasPerfectMatching (efxGraph V (A.giveGood (alg2InsertSlot V hn A e he) e he)) := by
  let good := Finset.univ.filter fun u : Fin n =>
    decidePerfectMatching (efxGraph V (A.giveGood u e he)) = true
  have hne : good.Nonempty := by
    obtain ⟨u, hu⟩ := hex
    exact ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, (decidePerfectMatching_eq_true_iff _).mpr hu⟩⟩
  have hmem : alg2InsertSlot V hn A e he ∈ good := by
    change (if h : good.Nonempty then good.min' h else ⟨0, hn⟩) ∈ good
    rw [dite_eq_left hne]
    exact Finset.min'_mem good hne
  exact (decidePerfectMatching_eq_true_iff _).mp (Finset.mem_filter.mp hmem).2

/-- Prefix of the sorted chore list of length `t`, as a `Finset (Fin m)`. -/
private def listPrefixFinset (L : List (Fin m)) (t : ℕ) : Finset (Fin m) :=
  (L.take t).toFinset

private theorem getElem_notMem_listPrefixFinset {L : List (Fin m)} (hnodup : L.Nodup)
    {t : ℕ} (ht : t < L.length) : L[t] ∉ listPrefixFinset L t := by
  intro hmem
  rw [listPrefixFinset, List.mem_toFinset] at hmem
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
  have hk_lt : k < t := by
    rw [List.length_take] at hk
    omega
  rw [List.getElem_take] at heq
  have := (List.Nodup.getElem_inj_iff hnodup).mp heq
  omega

private theorem listPrefixFinset_succ {L : List (Fin m)} {t : ℕ} (ht : t < L.length) :
    insert L[t] (listPrefixFinset L t) = listPrefixFinset L (t + 1) := by
  ext x
  simp only [listPrefixFinset, Finset.mem_insert, List.mem_toFinset,
    List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.mem_append, List.mem_singleton]
  tauto

/-- Loop of Algorithm 2 (`\label{alg:02}`, lines 3–6) over the first `t` chores of a duplicate-free
chore list `L`, packaged with its allocated-chore invariant. -/
private def alg2LoopAux (V : MonotoneValuation n m R) (hn : 0 < n) (L : List (Fin m))
    (hnodup : L.Nodup) :
    ∀ t : ℕ, t ≤ L.length → { A : BundleAllocation n m // A.allocatedGoods = listPrefixFinset L t }
  | 0, _ => ⟨BundleAllocation.empty, by simp [listPrefixFinset]⟩
  | t + 1, ht =>
    let prev := alg2LoopAux V hn L hnodup t (by omega)
    have ht_lt : t < L.length := by omega
    have hnot : L[t] ∉ prev.1.allocatedGoods := by
      rw [prev.2]
      exact getElem_notMem_listPrefixFinset hnodup ht_lt
    let uStar := alg2InsertSlot V hn prev.1 L[t] hnot
    ⟨prev.1.giveGood uStar L[t] hnot, by
      rw [BundleAllocation.allocatedGoods_giveGood, prev.2]
      exact listPrefixFinset_succ ht_lt⟩

/-- Allocation to `U` produced after all `m` iterations of the for-loop of Algorithm 2. -/
def alg2PreAlloc (V : MonotoneValuation n m R) (hn : 0 < n) (w : Fin n → Fin m → R) (i₀ : Fin n) :
    BundleAllocation n m :=
  let L := sortChoresDesc (representativeKey w i₀)
  (alg2LoopAux V hn L (sortChoresDesc_nodup _) L.length le_rfl).1

/-- **Algorithm 2**: computes a complete EFX allocation when all agents other
than `i₀` have identical ordering additive cost functions (and `i₀` has any monotone cost
function). -/
def alg2 (V : MonotoneValuation n m R) (hn : 0 < n) (w : Fin n → Fin m → R) (i₀ : Fin n) :
    BundleAllocation n m :=
  efxFromMatching V (alg2PreAlloc V hn w i₀)

private theorem alg2LoopAux_hasPerfectMatching
    (V : MonotoneValuation n m R) (hn : 0 < n) (i₀ : Fin n) (w : Fin n → Fin m → R)
    (hadd : ∀ i : Fin n, i ≠ i₀ → ∀ S : Finset (Fin m), V.val i S = ∑ f ∈ S, w i f)
    (hio : ∀ i j : Fin n, i ≠ i₀ → j ≠ i₀ → IdenticalOrderingPair (w i) (w j)) :
    ∀ (t : ℕ) (ht : t ≤ (sortChoresDesc (representativeKey w i₀)).length),
      HasPerfectMatching (efxGraph V
        (alg2LoopAux V hn (sortChoresDesc (representativeKey w i₀))
          (sortChoresDesc_nodup _) t ht).1)
  | 0, _ => by
    refine ⟨Equiv.refl (Fin n), fun i => (efxGraph_eq_true_iff _ _ i _).mpr ?_⟩
    exact efxEdge_of_card_le_one V (by simp [alg2LoopAux]) i
  | t + 1, ht => by
    set L := sortChoresDesc (representativeKey w i₀)
    have ht_lt : t < L.length := by omega
    have ih := alg2LoopAux_hasPerfectMatching V hn i₀ w hadd hio t (by omega)
    let prev := alg2LoopAux V hn L (sortChoresDesc_nodup _) t (by omega)
    have hnot : L[t] ∉ prev.1.allocatedGoods := by
      rw [prev.2]
      exact getElem_notMem_listPrefixFinset (sortChoresDesc_nodup _) ht_lt
    have hmin : ∀ i : Fin n, i ≠ i₀ → ∀ e' ∈ prev.1.allocatedGoods, w i L[t] ≤ w i e' := by
      intro i hi e' he'
      rw [prev.2, listPrefixFinset, List.mem_toFinset] at he'
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp he'
      have hs_lt : s < t := by
        rw [List.length_take] at hs
        omega
      rw [List.getElem_take]
      have hne_erase : (Finset.univ.erase i₀).Nonempty :=
        ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      let j₀ : Fin n := (Finset.univ.erase i₀).min' hne_erase
      have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp (Finset.min'_mem _ hne_erase)).1
      have hkey : representativeKey w i₀ = w j₀ := dite_eq_left hne_erase
      have hle_j₀ : w j₀ L[t] ≤ w j₀ L[s] := by
        simpa [L, hkey] using sortChoresDesc_antitone (representativeKey w i₀) hs_lt ht_lt
      exact (hio j₀ i hj₀_ne hi).le_iff L[t] L[s] |>.mp hle_j₀
    have hex := exists_giveGood_hasPerfectMatching_of_le_except V i₀ w hadd ih hnot hmin
    exact alg2InsertSlot_spec V hn hnot hex

/-- **Theorem 4.1 (generalized algorithm correctness)** (`\label{thm:ordering}`, Section 4 remark):
`alg2 V hn w i₀` returns a complete EFX allocation whenever agents `i ≠ i₀` are additive with
identical ordering and agent `i₀` has an arbitrary monotone cost function. -/
theorem alg2_isComplete_and_isChoreEFX
    (V : MonotoneValuation n m R) (hn : 0 < n) (i₀ : Fin n) (w : Fin n → Fin m → R)
    (hadd : ∀ i : Fin n, i ≠ i₀ → ∀ S : Finset (Fin m), V.val i S = ∑ f ∈ S, w i f)
    (hio : ∀ i j : Fin n, i ≠ i₀ → j ≠ i₀ → IdenticalOrderingPair (w i) (w j)) :
    (alg2 V hn w i₀).IsComplete ∧ IsChoreEFX V (alg2 V hn w i₀) := by
  have hpm := alg2LoopAux_hasPerfectMatching V hn i₀ w hadd hio _ le_rfl
  refine ⟨?_, isChoreEFX_efxFromMatching V hpm⟩
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ, alg2,
    efxFromMatching_allocatedGoods, alg2PreAlloc, (alg2LoopAux _ _ _ _ _ _).2]
  ext e
  simp only [listPrefixFinset, List.take_length, List.mem_toFinset, Finset.mem_univ, iff_true]
  exact mem_sortChoresDesc _ e

/-- **Theorem 4.1 (generalized existence, Section 4 remark)**:
an EFX allocation exists when `n - 1` agents have additive identical-ordering cost functions and
the remaining agent `i₀` has an arbitrary monotone (possibly non-additive) cost function. -/
theorem exists_isChoreEFX_of_identicalOrdering_generalLast
    (V : MonotoneValuation n m R) (i₀ : Fin n) (w : Fin n → Fin m → R)
    (hadd : ∀ i : Fin n, i ≠ i₀ → ∀ S : Finset (Fin m), V.val i S = ∑ f ∈ S, w i f)
    (hio : ∀ i j : Fin n, i ≠ i₀ → j ≠ i₀ → IdenticalOrderingPair (w i) (w j)) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ IsChoreEFX V A := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i₀
  exact ⟨alg2 V hn w i₀, alg2_isComplete_and_isChoreEFX V hn i₀ w hadd hio⟩

/-- **Theorem 4.1 / Result 1.2 (existence)**:
there exists a complete EFX allocation of chores whenever `n - 1` agents have identical ordering
additive cost functions. -/
theorem exists_isChoreEFX_of_identicalOrdering (W : AdditiveValuation n m R)
    (hio : ∃ i₀ : Fin n, HasIdenticalOrderingExcept W i₀) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ IsChoreEFX W.toMonotoneValuation A := by
  obtain ⟨i₀, hi₀⟩ := hio
  exact exists_isChoreEFX_of_identicalOrdering_generalLast
    W.toMonotoneValuation i₀ W.weight (fun _ _ _ => rfl) hi₀

/-- Total work charged to one for-loop iteration of Algorithm 2 (`\label{alg:02}`, lines 4–6):
for each candidate slot `u ∈ Fin n`, building `G_{A'}` takes `n * n * (m + n)` and testing a
perfect matching takes `matchingWork (efxGraph V (A.giveGood u e he))`. -/
private def alg2StepWork (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (e : Fin m) (he : e ∉ A.allocatedGoods) : ℕ :=
  ∑ u : Fin n, (n * n * (m + n) + matchingWork (efxGraph V (A.giveGood u e he)))

omit [AddCommMonoid R] [IsOrderedCancelAddMonoid R] in
private theorem alg2StepWork_le (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (e : Fin m) (he : e ∉ A.allocatedGoods) :
    alg2StepWork V A e he ≤
      n * (n * n * (m + n) + (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n)) := by
  calc alg2StepWork V A e he
      ≤ ∑ _u : Fin n,
          (n * n * (m + n) + (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n)) :=
        Finset.sum_le_sum fun u _ => Nat.add_le_add_left (matchingWork_le _) _
    _ = n * (n * n * (m + n) +
          (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n)) := by
        simp

/-- Accumulated loop work of Algorithm 2 over `t` steps. -/
private def alg2LoopWork (V : MonotoneValuation n m R) (hn : 0 < n) (L : List (Fin m))
    (hnodup : L.Nodup) : ∀ t : ℕ, t ≤ L.length → ℕ
  | 0, _ => 0
  | t + 1, ht =>
    let prev := alg2LoopAux V hn L hnodup t (by omega)
    have ht_lt : t < L.length := by omega
    have hnot : L[t] ∉ prev.1.allocatedGoods := by
      rw [prev.2]
      exact getElem_notMem_listPrefixFinset hnodup ht_lt
    alg2LoopWork V hn L hnodup t (by omega) + alg2StepWork V prev.1 L[t] hnot

omit [AddCommMonoid R] [IsOrderedCancelAddMonoid R] in
private theorem alg2LoopWork_le (V : MonotoneValuation n m R) (hn : 0 < n) (L : List (Fin m))
    (hnodup : L.Nodup) :
    ∀ (t : ℕ) (ht : t ≤ L.length),
      alg2LoopWork V hn L hnodup t ht ≤
        t * (n * (n * n * (m + n) +
          (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n)))
  | 0, _ => by simp [alg2LoopWork]
  | t + 1, ht => by
    have ht_lt : t < L.length := by omega
    have ih := alg2LoopWork_le V hn L hnodup t (by omega)
    let prev := alg2LoopAux V hn L hnodup t (by omega)
    have hnot : L[t] ∉ prev.1.allocatedGoods := by
      rw [prev.2]
      exact getElem_notMem_listPrefixFinset hnodup ht_lt
    have hstep := alg2StepWork_le V prev.1 L[t] hnot
    simp only [alg2LoopWork]
    rw [Nat.add_one_mul]
    exact Nat.add_le_add ih hstep

/-- Timed version of Algorithm 2 in `TimeM ℕ`:
charges `m * m` for sorting, `alg2LoopWork` for the `m` matching-tested insertions, and
`efxFromMatchingTimed` for extracting the final EFX allocation. -/
def alg2Timed (V : MonotoneValuation n m R) (hn : 0 < n) (w : Fin n → Fin m → R) (i₀ : Fin n) :
    TimeM ℕ (BundleAllocation n m) :=
  let L := sortChoresDesc (representativeKey w i₀)
  let loopTime := alg2LoopWork V hn L (sortChoresDesc_nodup _) L.length le_rfl
  let final := efxFromMatchingTimed V (alg2PreAlloc V hn w i₀)
  ⟨final.ret, m * m + loopTime + final.time⟩

/-- **Theorem 4.1 (algorithmic + polynomial time)**:
`alg2Timed V hn w i₀` computes a complete EFX allocation in time bounded by an explicit polynomial
in `(n, m)` in the arithmetic/comparison model backed by `bipartiteMatching`. -/
theorem alg2Timed_spec
    (V : MonotoneValuation n m R) (hn : 0 < n) (i₀ : Fin n) (w : Fin n → Fin m → R)
    (hadd : ∀ i : Fin n, i ≠ i₀ → ∀ S : Finset (Fin m), V.val i S = ∑ f ∈ S, w i f)
    (hio : ∀ i j : Fin n, i ≠ i₀ → j ≠ i₀ → IdenticalOrderingPair (w i) (w j)) :
    let res := alg2Timed V hn w i₀
    let matchBound := ((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n
    res.ret.IsComplete ∧
      IsChoreEFX V res.ret ∧
      res.time ≤
        m * m + m * (n * (n * n * (m + n) + matchBound)) +
          (n * n * (m + n) + matchBound + n) := by
  have hcorr := alg2_isComplete_and_isChoreEFX V hn i₀ w hadd hio
  have hpm : HasPerfectMatching (efxGraph V (alg2PreAlloc V hn w i₀)) :=
    alg2LoopAux_hasPerfectMatching V hn i₀ w hadd hio _ le_rfl
  have hfinal := efxFromMatchingTimed_spec V hpm
  have hret : (alg2Timed V hn w i₀).ret = alg2 V hn w i₀ := efxFromMatchingTimed_ret _ _
  refine ⟨hret ▸ hcorr.1, hret ▸ hcorr.2, ?_⟩
  dsimp only [alg2Timed]
  have hloop :
      alg2LoopWork V hn (sortChoresDesc (representativeKey w i₀))
          (sortChoresDesc_nodup _) (sortChoresDesc (representativeKey w i₀)).length le_rfl ≤
        m * (n * (n * n * (m + n) +
          (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n))) := by
    calc _ ≤ (sortChoresDesc (representativeKey w i₀)).length *
            (n * (n * n * (m + n) +
              (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n))) :=
          alg2LoopWork_le V hn _ (sortChoresDesc_nodup _) _ le_rfl
      _ = m * _ := by rw [sortChoresDesc_length]
  have htime := hfinal.2.2
  omega

end Algorithm2

end Papers.arxiv_2305_04168
