module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
   Algorithms", arXiv:2305.10810, https://arxiv.org/abs/2305.10810, DOI:
   https://doi.org/10.1137/23m1573410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Order Statistics, Convex Gradient Bounds, Series Convolutions, and Radius Analysis

Standalone analytic, order-statistic, geometric, and asymptotic foundations for
Kuwaranancharoen and Sundaram (`arXiv:2305.10810`).

## Main declarations

* **Order statistics**: `Papers.arxiv_2305_10810.kthSmallest`,
  `Papers.arxiv_2305_10810.kthLargest`, `Papers.arxiv_2305_10810.card_filter_lt_kthSmallest_le`,
  `Papers.arxiv_2305_10810.card_filter_gt_kthLargest_le`,
  `Papers.arxiv_2305_10810.kthLargest_succ_le_sup'_sdiff`,
  `Papers.arxiv_2305_10810.inf'_sdiff_le_kthSmallest_succ`,
  `Papers.arxiv_2305_10810.kthLargest_one_eq_sup'`,
  `Papers.arxiv_2305_10810.kthSmallest_one_eq_inf'`,
  `Papers.arxiv_2305_10810.mem_Icc_of_le_kthLargest_ge_kthSmallest`.
* **Convexity, Lipschitz gradients, and angles**:
  `Papers.arxiv_2305_10810.strongConvexOn_iff_inner_grad_sub_ge`,
  `Papers.arxiv_2305_10810.coercive_bregman_of_convex_hasLipschitzGrad`,
  `Papers.arxiv_2305_10810.quad_upper_of_hasLipschitzGrad`,
  `Papers.arxiv_2305_10810.angle_sub_le_arcsin_div`.
* **Series of products and geometric convolutions**: `Papers.arxiv_2305_10810.cauchyConv`,
  `Papers.arxiv_2305_10810.isBoundedUnder_le_cauchyConv`,
  `Papers.arxiv_2305_10810.isBoundedUnder_ge_cauchyConv`,
  `Papers.arxiv_2305_10810.limsup_cauchyConv_le`,
  `Papers.arxiv_2305_10810.limsup_cauchyConv_le_of_limsup_le`,
  `Papers.arxiv_2305_10810.le_liminf_cauchyConv`,
  `Papers.arxiv_2305_10810.tendsto_cauchyConv_zero_of_nonneg`,
  `Papers.arxiv_2305_10810.tendsto_cauchyConv_zero_of_summable_abs`,
  `Papers.arxiv_2305_10810.exists_counterexample_limsup_cauchyConv_signed`,
  `Papers.arxiv_2305_10810.exists_counterexample_tendsto_cauchyConv_signed`,
  `Papers.arxiv_2305_10810.geom_conv_le`, `Papers.arxiv_2305_10810.isBigO_geom_conv`.
* **Normalized rate, radius, and diameter analysis**: `Papers.arxiv_2305_10810.normalizedRate`,
  `Papers.arxiv_2305_10810.normalizedRadius`, `Papers.arxiv_2305_10810.normalizedDiameter`,
  `Papers.arxiv_2305_10810.strictAntiOn_normalizedRadius_of_one_le`,
  `Papers.arxiv_2305_10810.strictMonoOn_normalizedRadius_of_lt_one`,
  `Papers.arxiv_2305_10810.strictAntiOn_normalizedRadius_of_lt_one`,
  `Papers.arxiv_2305_10810.normalizedRadius_le_of_lt_one`,
  `Papers.arxiv_2305_10810.normalizedRadius_strictMono_gamma`,
  `Papers.arxiv_2305_10810.normalizedDiameter_strictMono_kappa`,
  `Papers.arxiv_2305_10810.normalizedDiameter_strictMono_gamma`,
  `Papers.arxiv_2305_10810.tendsto_normalizedRadius_div_of_lt_one`,
  `Papers.arxiv_2305_10810.tendsto_normalizedRadius_div_one`,
  `Papers.arxiv_2305_10810.tendsto_normalizedRadius_div_of_one_lt`,
  `Papers.arxiv_2305_10810.tendsto_normalizedDiameter_div_of_lt_one`,
  `Papers.arxiv_2305_10810.tendsto_normalizedDiameter_div_one`,
  `Papers.arxiv_2305_10810.tendsto_normalizedDiameter_div_of_one_lt`.

## Source correspondence

* `sec-background.tex` (line 8): $k$-th largest and smallest `kthLargest`, `kthSmallest`.
* `appx-proof_conv.tex` (lines 5–26, 188–194): `\label{def: strongly convex 2}`, arcsin bound.
* `appx-tech_lemma.tex` (lines 14–100): `\label{lem: limsup liminf sum of prod}`, `\label{lem:
  R* decreasing}`.
* `sec-main_results.tex` (lines 100–130, 220–248) & `appx-proof_conv.tex` (lines 153–171):
  `\label{def: norm-conv}`, asymptotics, `geom_conv_le`.

## Formalization Notes

* Statement discrepancy in `appx-tech_lemma.tex` (`\label{lem: limsup liminf sum of prod}`
  and `\label{cor: lim sum of prod}`): the source proof bounds `∑ a[s] * b[k - s]` above by
  `(a^* + ε) * ∑ b[s]` without assuming `0 ≤ b[k]` (or `Summable |b k|`) or boundedness of `a`.
  For signed convergent series both fail (`exists_counterexample_limsup_cauchyConv_signed`,
  `exists_counterexample_tendsto_cauchyConv_signed`). Adding `∀ k, 0 ≤ b k` (and boundedness
  of `a` for `limsup`/`liminf`) repairs both results.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2305_10810

/-! ### 1. Order statistics `kthSmallest` and `kthLargest` -/

section OrderStatistics

variable {ι : Type*}

/-- The `k`-th smallest value (`1 ≤ k ≤ s.card`) of `v : ι → ℝ` over `s : Finset ι`. -/
def kthSmallest (s : Finset ι) (v : ι → ℝ) (k : ℕ) : ℝ :=
  ((s.val.map v).sort (· ≤ ·)).getD (k - 1) 0

/-- Definitional unfolding of `Papers.arxiv_2305_10810.kthSmallest`. -/
theorem kthSmallest_def (s : Finset ι) (v : ι → ℝ) (k : ℕ) :
    kthSmallest s v k = ((s.val.map v).sort (· ≤ ·)).getD (k - 1) 0 := rfl

/-- The `k`-th largest value (`1 ≤ k ≤ s.card`) of `v : ι → ℝ` over `s : Finset ι`. -/
def kthLargest (s : Finset ι) (v : ι → ℝ) (k : ℕ) : ℝ :=
  ((s.val.map v).sort (· ≤ ·)).getD (s.card - k) 0

/-- Definitional unfolding of `Papers.arxiv_2305_10810.kthLargest`. -/
theorem kthLargest_def (s : Finset ι) (v : ι → ℝ) (k : ℕ) :
    kthLargest s v k = ((s.val.map v).sort (· ≤ ·)).getD (s.card - k) 0 := rfl

/-- On an empty finset, `kthSmallest` returns `0`. -/
@[simp, grind =] theorem kthSmallest_empty (v : ι → ℝ) (k : ℕ) :
    kthSmallest (∅ : Finset ι) v k = 0 := by simp [kthSmallest_def]

/-- On an empty finset, `kthLargest` returns `0`. -/
@[simp, grind =] theorem kthLargest_empty (v : ι → ℝ) (k : ℕ) :
    kthLargest (∅ : Finset ι) v k = 0 := by simp [kthLargest_def]

/-- Evaluating `kthSmallest` at `k = 0` coincides with `k = 1` by truncated subtraction. -/
@[simp, grind =] theorem kthSmallest_zero (s : Finset ι) (v : ι → ℝ) :
    kthSmallest s v 0 = kthSmallest s v 1 := by simp [kthSmallest_def]

/-- Evaluating `kthLargest` at `k = 0` returns the out-of-bounds default `0`. -/
@[simp, grind =] theorem kthLargest_zero (s : Finset ι) (v : ι → ℝ) : kthLargest s v 0 = 0 := by
  simp [kthLargest_def, List.getD_eq_getElem?_getD]

private lemma sorted_length_eq (s : Finset ι) (v : ι → ℝ) :
    ((s.val.map v).sort (· ≤ ·)).length = s.card := by
  rw [Multiset.length_sort, Multiset.card_map, Finset.card_def]

private lemma sorted_getElem_le_getElem (s : Finset ι) (v : ι → ℝ) {i j : ℕ}
    (hij : i ≤ j) (hj : j < ((s.val.map v).sort (· ≤ ·)).length) :
    ((s.val.map v).sort (· ≤ ·))[i] ≤ ((s.val.map v).sort (· ≤ ·))[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.1 (Multiset.pairwise_sort (s.val.map v) (· ≤ ·))
      i j (hij.trans_lt hj) hj hlt

private lemma kthSmallest_eq_getElem {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) :
    kthSmallest s v k = ((s.val.map v).sort (· ≤ ·))[k - 1]'(by
      rw [sorted_length_eq]; omega) := by
  have hlt : k - 1 < ((s.val.map v).sort (· ≤ ·)).length := by rw [sorted_length_eq]; omega
  rw [kthSmallest_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl

private lemma kthLargest_eq_getElem {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) :
    kthLargest s v k = ((s.val.map v).sort (· ≤ ·))[s.card - k]'(by
      rw [sorted_length_eq]; omega) := by
  have hlt : s.card - k < ((s.val.map v).sort (· ≤ ·)).length := by rw [sorted_length_eq]; omega
  rw [kthLargest_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl

private lemma card_filter_eq_sorted_filter (s : Finset ι) (v : ι → ℝ) (p : ℝ → Prop)
    [DecidablePred p] :
    (s.filter fun i ↦ p (v i)).card = (((s.val.map v).sort (· ≤ ·)).filter p).length := by
  have hlen : (((s.val.map v).sort (· ≤ ·)).filter p).length =
      (Multiset.filter p (s.val.map v)).card := by
    rw [← Multiset.coe_card, ← Multiset.filter_coe, Multiset.sort_eq]
  rw [hlen, Multiset.filter_map, Multiset.card_map]; rfl

private lemma length_filter_le_of_forall_ge {α : Type*} (l : List α) (p : α → Bool) (n : ℕ)
    (h : ∀ j, n ≤ j → ∀ hj : j < l.length, p l[j] = false) : (l.filter p).length ≤ n := by
  have hdrop : (l.drop n).filter p = [] := List.filter_eq_nil_iff.2 fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy; rw [List.length_drop] at hj
    rw [List.getElem_drop, h (n + j) (Nat.le_add_right n j) (by omega)]; simp
  conv_lhs => rw [← List.take_append_drop n l, List.filter_append, hdrop, List.append_nil]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

private lemma length_filter_le_of_forall_lt {α : Type*} (l : List α) (p : α → Bool) (n : ℕ)
    (h : ∀ j, j < n → ∀ hj : j < l.length, p l[j] = false) :
    (l.filter p).length ≤ l.length - n := by
  have htake : (l.take n).filter p = [] := List.filter_eq_nil_iff.2 fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_take, h j (hj.trans_le (List.length_take_le n l))
      (hj.trans_le (List.length_take_le' n l))]; simp
  conv_lhs => rw [← List.take_append_drop n l, List.filter_append, htake, List.nil_append]
  exact (List.length_filter_le _ _).trans (by rw [List.length_drop])

private lemma le_length_filter_of_forall_lt {α : Type*} (l : List α) (p : α → Bool) (n : ℕ)
    (hn : n ≤ l.length) (h : ∀ j, j < n → ∀ hj : j < l.length, p l[j] = true) :
    n ≤ (l.filter p).length := by
  have htake : (l.take n).filter p = l.take n := List.filter_eq_self.2 fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact (List.getElem_take ..).symm ▸
      h j (hj.trans_le (List.length_take_le n l)) (hj.trans_le (List.length_take_le' n l))
  calc n = ((l.take n).filter p).length := by rw [htake, List.length_take, min_eq_left hn]
    _ ≤ (l.filter p).length := by
      conv_rhs => rw [← List.take_append_drop n l, List.filter_append, List.length_append]
      exact Nat.le_add_right _ _

private lemma le_length_filter_of_forall_ge {α : Type*} (l : List α) (p : α → Bool) (n : ℕ)
    (h : ∀ j, n ≤ j → ∀ hj : j < l.length, p l[j] = true) :
    l.length - n ≤ (l.filter p).length := by
  have hdrop : (l.drop n).filter p = l.drop n := List.filter_eq_self.2 fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy; rw [List.length_drop] at hj
    exact (List.getElem_drop ..).symm ▸ h (n + j) (Nat.le_add_right n j) (by omega)
  calc l.length - n = ((l.drop n).filter p).length := by rw [hdrop, List.length_drop]
    _ ≤ (l.filter p).length := by
      conv_rhs => rw [← List.take_append_drop n l, List.filter_append, List.length_append]
      exact Nat.le_add_left _ _

/-- For `1 ≤ k ≤ s.card`, some `i ∈ s` attains `v i = kthSmallest s v k`. -/
theorem exists_mem_eq_kthSmallest {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) : ∃ i ∈ s, v i = kthSmallest s v k := by
  rw [kthSmallest_eq_getElem v hk1 hkc]
  obtain ⟨i, hi, heq⟩ := Multiset.mem_map.1 ((Multiset.mem_sort (· ≤ ·)).1
    (List.getElem_mem (l := (s.val.map v).sort (· ≤ ·)) (n := k - 1)
      (by rw [sorted_length_eq]; omega)))
  exact ⟨i, Finset.mem_def.2 hi, heq⟩

/-- For `1 ≤ k ≤ s.card`, some `i ∈ s` attains `v i = kthLargest s v k`. -/
theorem exists_mem_eq_kthLargest {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) : ∃ i ∈ s, v i = kthLargest s v k := by
  rw [kthLargest_eq_getElem v hk1 hkc]
  obtain ⟨i, hi, heq⟩ := Multiset.mem_map.1 ((Multiset.mem_sort (· ≤ ·)).1
    (List.getElem_mem (l := (s.val.map v).sort (· ≤ ·)) (n := s.card - k)
      (by rw [sorted_length_eq]; omega)))
  exact ⟨i, Finset.mem_def.2 hi, heq⟩

/-- `kthSmallest` is monotone in `k` on `1 ≤ k ≤ s.card`. -/
theorem kthSmallest_mono {s : Finset ι} (v : ι → ℝ) {k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ s.card) :
    kthSmallest s v k₁ ≤ kthSmallest s v k₂ := by
  rw [kthSmallest_eq_getElem v hk1 (hk12.trans hk2), kthSmallest_eq_getElem v (hk1.trans hk12) hk2]
  exact sorted_getElem_le_getElem s v (Nat.sub_le_sub_right hk12 1)
    (by rw [sorted_length_eq]; omega)

/-- `kthLargest` is antitone in `k` on `1 ≤ k ≤ s.card`. -/
theorem kthLargest_anti {s : Finset ι} (v : ι → ℝ) {k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ s.card) :
    kthLargest s v k₂ ≤ kthLargest s v k₁ := by
  rw [kthLargest_eq_getElem v (hk1.trans hk12) hk2, kthLargest_eq_getElem v hk1 (hk12.trans hk2)]
  exact sorted_getElem_le_getElem s v (Nat.sub_le_sub_left hk12 s.card)
    (by rw [sorted_length_eq]; omega)

/-- The `1`-st smallest element of a nonempty finset equals `s.inf' hne v`. -/
theorem kthSmallest_one_eq_inf' {s : Finset ι} (v : ι → ℝ) (hne : s.Nonempty) :
    kthSmallest s v 1 = s.inf' hne v := by
  have hcard : 1 ≤ s.card := Finset.card_pos.2 hne
  refine le_antisymm (Finset.le_inf' hne v fun i hi ↦ ?_) ?_
  · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem
      ((Multiset.mem_sort (· ≤ ·)).2 (Multiset.mem_map_of_mem v hi))
    rw [← hjeq, kthSmallest_eq_getElem v le_rfl hcard]
    exact sorted_getElem_le_getElem s v (Nat.zero_le j) hj
  · obtain ⟨i, hi, heq⟩ := exists_mem_eq_kthSmallest v le_rfl hcard
    exact heq ▸ Finset.inf'_le v hi

/-- The `1`-st largest element of a nonempty finset equals `s.sup' hne v`. -/
theorem kthLargest_one_eq_sup' {s : Finset ι} (v : ι → ℝ) (hne : s.Nonempty) :
    kthLargest s v 1 = s.sup' hne v := by
  have hcard : 1 ≤ s.card := Finset.card_pos.2 hne
  refine le_antisymm ?_ (Finset.sup'_le hne v fun i hi ↦ ?_)
  · obtain ⟨i, hi, heq⟩ := exists_mem_eq_kthLargest v le_rfl hcard
    exact heq ▸ Finset.le_sup' v hi
  · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem
      ((Multiset.mem_sort (· ≤ ·)).2 (Multiset.mem_map_of_mem v hi))
    rw [← hjeq, kthLargest_eq_getElem v le_rfl hcard]
    exact sorted_getElem_le_getElem s v (by rw [sorted_length_eq] at hj; omega)
      (by rw [sorted_length_eq]; omega)

/-- At most `k - 1` elements of `s` have value strictly below `kthSmallest s v k`. -/
theorem card_filter_lt_kthSmallest_le {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) : (s.filter fun i ↦ v i < kthSmallest s v k).card ≤ k - 1 := by
  rw [card_filter_eq_sorted_filter s v (· < kthSmallest s v k)]
  refine length_filter_le_of_forall_ge _ _ (k - 1) fun j hkj hj ↦ ?_
  rw [decide_eq_false_iff_not, not_lt, kthSmallest_eq_getElem v hk1 hkc]
  exact sorted_getElem_le_getElem s v hkj hj

/-- At most `k - 1` elements of `s` have value strictly above `kthLargest s v k`. -/
theorem card_filter_gt_kthLargest_le {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) : (s.filter fun i ↦ kthLargest s v k < v i).card ≤ k - 1 := by
  rw [card_filter_eq_sorted_filter s v (kthLargest s v k < ·)]
  have hlen := sorted_length_eq s v
  refine (length_filter_le_of_forall_lt _ _ (s.card - k + 1) fun j hjk _ ↦ ?_).trans
    (by rw [hlen]; omega)
  rw [decide_eq_false_iff_not, not_lt, kthLargest_eq_getElem v hk1 hkc]
  exact sorted_getElem_le_getElem s v (Nat.lt_succ_iff.1 hjk) (by rw [hlen]; omega)

/-- At least `k` elements of `s` have value at most `kthSmallest s v k`. -/
theorem card_filter_le_kthSmallest_ge {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) : k ≤ (s.filter fun i ↦ v i ≤ kthSmallest s v k).card := by
  rw [card_filter_eq_sorted_filter s v (· ≤ kthSmallest s v k)]
  have hlen := sorted_length_eq s v
  refine le_length_filter_of_forall_lt _ _ k (by rw [hlen]; exact hkc) fun j hjk _ ↦ ?_
  rw [decide_eq_true_eq, kthSmallest_eq_getElem v hk1 hkc]
  exact sorted_getElem_le_getElem s v (Nat.le_sub_one_of_lt hjk) (by rw [hlen]; omega)

/-- At least `k` elements of `s` have value at least `kthLargest s v k`. -/
theorem card_filter_ge_kthLargest_ge {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) : k ≤ (s.filter fun i ↦ kthLargest s v k ≤ v i).card := by
  rw [card_filter_eq_sorted_filter s v (kthLargest s v k ≤ ·)]
  have hlen := sorted_length_eq s v
  refine (by rw [hlen]; omega : k ≤ ((s.val.map v).sort (· ≤ ·)).length - (s.card - k)).trans
    (le_length_filter_of_forall_ge _ _ (s.card - k) fun j hkj hj ↦ ?_)
  rw [decide_eq_true_eq, kthLargest_eq_getElem v hk1 hkc]
  exact sorted_getElem_le_getElem s v hkj hj

/-- If `(s ∩ byz).card ≤ F` and `s \ byz` is nonempty, then
`kthLargest s v (F + 1) ≤ (s \ byz).sup' hne v`. -/
theorem kthLargest_succ_le_sup'_sdiff [DecidableEq ι] {s byz : Finset ι} (v : ι → ℝ) {F : ℕ}
    (hbyz : (s ∩ byz).card ≤ F) (hne : (s \ byz).Nonempty) :
    kthLargest s v (F + 1) ≤ (s \ byz).sup' hne v := by
  by_cases hcard : F + 1 ≤ s.card
  · by_contra! hlt
    have hsub : (s.filter fun i ↦ kthLargest s v (F + 1) ≤ v i) ⊆ s ∩ byz := fun i hi ↦ by
      rw [Finset.mem_filter] at hi; refine Finset.mem_inter.2 ⟨hi.1, ?_⟩
      by_contra hib; linarith [Finset.le_sup' v (Finset.mem_sdiff.2 ⟨hi.1, hib⟩)]
    have hge := card_filter_ge_kthLargest_ge v (by omega : 1 ≤ F + 1) hcard
    have hle := (Finset.card_le_card hsub).trans hbyz; omega
  · have h1 : kthLargest s v (F + 1) = kthSmallest s v 1 := by
      rw [kthLargest_def, show s.card - (F + 1) = 0 by omega, kthSmallest_def, Nat.sub_self]
    rw [h1, kthSmallest_one_eq_inf' v (hne.mono Finset.sdiff_subset)]
    obtain ⟨i, hi⟩ := hne
    exact (Finset.inf'_le v (Finset.sdiff_subset hi)).trans (Finset.le_sup' v hi)

/-- If `(s ∩ byz).card ≤ F`, `F + 1 ≤ s.card`, and `s \ byz` is nonempty, then
`(s \ byz).inf' hne v ≤ kthSmallest s v (F + 1)`. -/
theorem inf'_sdiff_le_kthSmallest_succ [DecidableEq ι] {s byz : Finset ι} (v : ι → ℝ) {F : ℕ}
    (hbyz : (s ∩ byz).card ≤ F) (hcard : F + 1 ≤ s.card) (hne : (s \ byz).Nonempty) :
    (s \ byz).inf' hne v ≤ kthSmallest s v (F + 1) := by
  by_contra! hlt
  have hsub : (s.filter fun i ↦ v i ≤ kthSmallest s v (F + 1)) ⊆ s ∩ byz := fun i hi ↦ by
    rw [Finset.mem_filter] at hi; refine Finset.mem_inter.2 ⟨hi.1, ?_⟩
    by_contra hib; linarith [Finset.inf'_le v (Finset.mem_sdiff.2 ⟨hi.1, hib⟩)]
  have hge := card_filter_le_kthSmallest_ge v (by omega : 1 ≤ F + 1) hcard
  have hle := (Finset.card_le_card hsub).trans hbyz; omega

/-- For `1 ≤ k ≤ s.card`, any scalar in `[kthSmallest s v k, kthLargest s v k]` lies in
`[s.inf' hne v, s.sup' hne v]`. -/
theorem mem_Icc_of_le_kthLargest_ge_kthSmallest {s : Finset ι} (v : ι → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkc : k ≤ s.card) (hne : s.Nonempty) {x : ℝ}
    (hlo : kthSmallest s v k ≤ x) (hhi : x ≤ kthLargest s v k) :
    x ∈ Set.Icc (s.inf' hne v) (s.sup' hne v) :=
  ⟨((kthSmallest_one_eq_inf' v hne).symm ▸ kthSmallest_mono v le_rfl hk1 hkc).trans hlo,
   hhi.trans ((kthLargest_anti v le_rfl hk1 hkc).trans (kthLargest_one_eq_sup' v hne).le)⟩

/-- Any scalar clamped between `min (kthSmallest s v (F + 1)) (v i)` and
`max (kthLargest s v (F + 1)) (v i)` for `i ∈ s \ byz` lies in
`[inf' (s \ byz) v, sup' (s \ byz) v]`. -/
theorem mem_Icc_sdiff_of_min_kthSmallest_le_max_kthLargest [DecidableEq ι] {s byz : Finset ι}
    (v : ι → ℝ) {F : ℕ} (hbyz : (s ∩ byz).card ≤ F) (hcard : F + 1 ≤ s.card)
    (hne : (s \ byz).Nonempty) {i : ι} (hi : i ∈ s \ byz) {x : ℝ}
    (hlo : min (kthSmallest s v (F + 1)) (v i) ≤ x)
    (hhi : x ≤ max (kthLargest s v (F + 1)) (v i)) :
    x ∈ Set.Icc ((s \ byz).inf' hne v) ((s \ byz).sup' hne v) :=
  ⟨(le_min (inf'_sdiff_le_kthSmallest_succ v hbyz hcard hne) (Finset.inf'_le v hi)).trans hlo,
   hhi.trans (max_le (kthLargest_succ_le_sup'_sdiff v hbyz hne) (Finset.le_sup' v hi))⟩

end OrderStatistics

/-! ### 2. Convex, Lipschitz-gradient, and angle inequalities -/

section ConvexAndAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order gradient-monotonicity characterization of `μ`-strong convexity on `Set.univ`:
`StrongConvexOn Set.univ μ f ↔ ∀ x₁ x₂, μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ`. -/
theorem strongConvexOn_iff_inner_grad_sub_ge {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x₁ x₂ : E, μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := by
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hd x).hasFDerivWithinAt)]
  simp only [Set.mem_univ, forall_const, sub_apply, innerSL_apply_apply, inner_sub_left]

/-- Bregman cocoercivity lower bound for a convex function with `L`-Lipschitz gradient (`0 < L`):
`f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + 1 / (2 * L) * ‖g x₁ - g x₂‖ ^ 2 ≤ f x₁`. -/
theorem coercive_bregman_of_convex_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x₁ x₂ : E) :
    f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + 1 / (2 * L) * ‖g x₁ - g x₂‖ ^ 2 ≤ f x₁ := by
  linarith [TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq x₂ x₁]

/-- Quadratic upper bound for a function with `L`-Lipschitz gradient:
`f x₁ ≤ f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + L / 2 * ‖x₁ - x₂‖ ^ 2`. -/
theorem quad_upper_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x₁ x₂ : E) :
    f x₁ ≤ f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + L / 2 * ‖x₁ - x₂‖ ^ 2 :=
  hsmooth.apply_le_add_inner_add_div_norm_sq x₂ x₁

/-- If `v` lies in the closed ball around `u` of radius `r < ‖u‖` (`0 ≤ r`), then `0 < ⟪u, v⟫_ℝ`,
`v ≠ 0`, and `InnerProductGeometry.angle u v ≤ Real.arcsin (r / ‖u‖)`. -/
theorem angle_sub_le_arcsin_div {u v : E} {r : ℝ} (hr0 : 0 ≤ r) (huv : ‖u - v‖ ≤ r)
    (hru : r < ‖u‖) :
    0 < ⟪u, v⟫_ℝ ∧ v ≠ 0 ∧ InnerProductGeometry.angle u v ≤ Real.arcsin (r / ‖u‖) := by
  have hu_pos : 0 < ‖u‖ := hr0.trans_lt hru
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.1 hu_pos.ne'
  have huv_sq : ‖u - v‖ ^ 2 < ‖u‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) hr0).2 huv).trans_lt (by nlinarith)
  have hinner_pos : 0 < ⟪u, v⟫_ℝ := by
    have hexp := norm_sub_sq_real u v; nlinarith [sq_nonneg ‖v‖]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by subst hv0; simp at hinner_pos
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  refine ⟨hinner_pos, hv_ne, ?_⟩
  set θ := InnerProductGeometry.angle u v
  have hcos_pos : 0 < Real.cos θ := by
    rw [InnerProductGeometry.cos_angle]; exact div_pos hinner_pos (mul_pos hu_pos hv_pos)
  have hθ_le_half : θ ≤ Real.pi / 2 := by
    by_contra! hgt
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le
      ((InnerProductGeometry.angle_le_pi u v).trans (by linarith [Real.pi_pos]))]
  have hid : ‖v‖ ^ 2 * ‖u - v‖ ^ 2 - (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) =
      (‖v‖ ^ 2 - ⟪u, v⟫_ℝ) ^ 2 := by rw [norm_sub_sq_real u v]; ring
  have hdet_le : ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ ≤ (r * ‖v‖) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq ⟪u, v⟫_ℝ]
    have hsq_le := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hr0).2 huv) (sq_nonneg ‖v‖)
    nlinarith [sq_nonneg (‖v‖ ^ 2 - ⟪u, v⟫_ℝ)]
  have hsqrt_le : √(⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ) ≤ r * ‖v‖ :=
    (Real.sqrt_le_sqrt hdet_le).trans_eq (Real.sqrt_sq (mul_nonneg hr0 (norm_nonneg v)))
  have hsin_le : Real.sin θ ≤ r / ‖u‖ := by
    rw [InnerProductGeometry.sin_angle hu_ne hv_ne, div_le_div_iff₀ (mul_pos hu_pos hv_pos) hu_pos]
    exact (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg u)).trans_eq (by ring)
  rw [(Real.arcsin_sin (by linarith [Real.pi_pos, InnerProductGeometry.angle_nonneg u v])
    hθ_le_half).symm]
  exact Real.arcsin_le_arcsin hsin_le

end ConvexAndAngle

/-! ### 3. Series of products, signed counterexamples, and geometric convolutions -/

section SeriesOfProducts

/-- Discrete Cauchy convolution `(cauchyConv a b) k = ∑ s ∈ Finset.range (k + 1), a s * b (k - s)`.
-/
def cauchyConv (a b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ s ∈ Finset.range (k + 1), a s * b (k - s)

/-- Definitional unfolding of `Papers.arxiv_2305_10810.cauchyConv`. -/
theorem cauchyConv_def (a b : ℕ → ℝ) (k : ℕ) :
    cauchyConv a b k = ∑ s ∈ Finset.range (k + 1), a s * b (k - s) := rfl

/-- At `k = 0`, the Cauchy convolution reduces to `a 0 * b 0`. -/
@[simp, grind =] theorem cauchyConv_zero (a b : ℕ → ℝ) : cauchyConv a b 0 = a 0 * b 0 := by
  simp [cauchyConv_def]

/-- Commutativity of discrete Cauchy convolution. -/
theorem cauchyConv_comm (a b : ℕ → ℝ) (k : ℕ) : cauchyConv a b k = cauchyConv b a k := by
  rw [cauchyConv_def, cauchyConv_def, ← Finset.sum_range_reflect (fun s ↦ a s * b (k - s)) (k + 1)]
  exact Finset.sum_congr rfl fun s hs ↦ by
    have hsk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hsk, mul_comm]

/-- Negating the left factor negates `cauchyConv`. -/
@[simp, grind =] theorem cauchyConv_neg_left (a b : ℕ → ℝ) (k : ℕ) :
    cauchyConv (-a) b k = -cauchyConv a b k := by simp [cauchyConv_def, Finset.sum_neg_distrib]

private lemma global_upper_of_isBoundedUnder {a : ℕ → ℝ}
    (ha : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, a k ≤ M := by
  rcases ha with ⟨M₀, hM₀⟩; rw [Filter.eventually_map, Filter.eventually_atTop] at hM₀
  rcases hM₀ with ⟨N, hN⟩
  refine ⟨max (max M₀ 0) (∑ j ∈ Finset.range N, max (a j) 0),
    le_trans (le_max_right M₀ 0) (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · exact (hN k hk).trans ((le_max_left M₀ 0).trans (le_max_left _ _))
  · push Not at hk
    exact (le_max_left (a k) 0).trans ((Finset.single_le_sum
      (fun j _ ↦ le_max_right (a j) 0) (Finset.mem_range.2 hk)).trans (le_max_right _ _))

private lemma neg_isBoundedUnder_le {a : ℕ → ℝ}
    (ha : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (-a) := by
  rcases ha with ⟨m, hm⟩; rw [Filter.eventually_map] at hm
  exact ⟨-m, Filter.eventually_map.2 (hm.mono fun _ hk ↦ neg_le_neg hk)⟩

private lemma neg_isBoundedUnder_ge {a : ℕ → ℝ}
    (ha : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (-a) := by
  rcases ha with ⟨M, hM⟩; rw [Filter.eventually_map] at hM
  exact ⟨-M, Filter.eventually_map.2 (hM.mono fun _ hk ↦ neg_le_neg hk)⟩

private lemma partial_sum_le_lim {b : ℕ → ℝ} {b_lim : ℝ} (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim)) (n : ℕ) : ∑ s ∈ Finset.range n, b s ≤ b_lim := by
  have hmono : Monotone fun k ↦ ∑ s ∈ Finset.range (k + 1), b s := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hij 1))
      fun k _ _ ↦ hb_nonneg k
  cases n with
  | zero => exact (Finset.sum_nonneg fun s _ ↦ hb_nonneg s).trans (hmono.ge_of_tendsto hb_tendsto 0)
  | succ m => exact hmono.ge_of_tendsto hb_tendsto m

private lemma tendsto_zero_of_partial_sum_tendsto {b : ℕ → ℝ} {b_lim : ℝ}
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim)) : Filter.Tendsto b Filter.atTop (𝓝 0) := by
  have hdiff := (hb_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).sub hb_tendsto
  rw [sub_self] at hdiff; simp only [Function.comp_def] at hdiff
  have heq : (fun k ↦ (∑ s ∈ Finset.range (k + 1 + 1), b s) -
      (∑ s ∈ Finset.range (k + 1), b s)) = fun k ↦ b (k + 1) := by
    ext k; rw [Finset.sum_range_succ]; ring
  rw [heq] at hdiff; exact (Filter.tendsto_add_atTop_iff_nat 1).1 hdiff

/-- If `b ≥ 0` has convergent partial sums and `a` is bounded above at infinity, then
`cauchyConv a b` is bounded above at infinity. -/
theorem isBoundedUnder_le_cauchyConv {a b : ℕ → ℝ} {b_lim : ℝ} (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim))
    (ha_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (cauchyConv a b) := by
  obtain ⟨M, hM0, haM⟩ := global_upper_of_isBoundedUnder ha_above
  refine ⟨M * b_lim, Filter.eventually_map.2 (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  rw [cauchyConv_def]
  refine (Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_right (haM s) (hb_nonneg (k - s))).trans ?_
  rw [← Finset.mul_sum, show (∑ i ∈ Finset.range (k + 1), b (k - i)) =
    ∑ i ∈ Finset.range (k + 1), b i by
      rw [← Finset.sum_range_reflect b (k + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_sub_cancel]]
  exact mul_le_mul_of_nonneg_left (partial_sum_le_lim hb_nonneg hb_tendsto (k + 1)) hM0

/-- If `b ≥ 0` has convergent partial sums and `a` is bounded below at infinity, then
`cauchyConv a b` is bounded below at infinity. -/
theorem isBoundedUnder_ge_cauchyConv {a b : ℕ → ℝ} {b_lim : ℝ} (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim))
    (ha_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (cauchyConv a b) := by
  obtain ⟨M, hM⟩ :=
    isBoundedUnder_le_cauchyConv hb_nonneg hb_tendsto (neg_isBoundedUnder_le ha_below)
  rw [Filter.eventually_map] at hM
  refine ⟨-M, Filter.eventually_map.2 (hM.mono fun k hk ↦ ?_)⟩
  rw [cauchyConv_neg_left] at hk; linarith

private lemma tendsto_head_sum_zero {a b : ℕ → ℝ}
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0)) (K : ℕ) :
    Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range K, a s * b (k - s)) Filter.atTop (𝓝 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    have hterm : Filter.Tendsto (fun k ↦ a K * b (k - K)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a K)).mul (hb0.comp (Filter.tendsto_sub_atTop_nat K))
    simpa using ih.add hterm

private lemma limsup_cauchyConv_le_of_eventually_le {a b : ℕ → ℝ} {b_lim M : ℝ}
    (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim))
    (ha_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a)
    (hM : ∀ᶠ k in Filter.atTop, a k ≤ M) :
    Filter.limsup (cauchyConv a b) Filter.atTop ≤ M * b_lim := by
  have hcobdd := (isBoundedUnder_ge_cauchyConv hb_nonneg hb_tendsto ha_below).isCoboundedUnder_le
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hM
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hhead := tendsto_head_sum_zero (a := a) (tendsto_zero_of_partial_sum_tendsto hb_tendsto) K
  have htail : Filter.Tendsto
      (fun k ↦ M * ∑ t ∈ Finset.range (k + 1 - K), b t) Filter.atTop (𝓝 (M * b_lim)) := by
    have hev : (fun k : ℕ ↦ ∑ t ∈ Finset.range (k + 1 - K), b t) =ᶠ[Filter.atTop]
        fun k : ℕ ↦ ∑ t ∈ Finset.range (k - K + 1), b t := by
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      rw [show k + 1 - K = k - K + 1 by omega]
    exact Filter.Tendsto.const_mul M
      ((hb_tendsto.comp (Filter.tendsto_sub_atTop_nat K)).congr' hev.symm)
  have hU : Filter.Tendsto (fun k ↦ (∑ s ∈ Finset.range K, a s * b (k - s)) +
      M * ∑ t ∈ Finset.range (k + 1 - K), b t) Filter.atTop (𝓝 (M * b_lim)) := by
    simpa using hhead.add htail
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop K,
    hU.eventually (Iic_mem_nhds (by linarith : M * b_lim < M * b_lim + ε))] with k hk hUk
  have hsplit : cauchyConv a b k = (∑ s ∈ Finset.range K, a s * b (k - s)) +
      ∑ s ∈ Finset.Ico K (k + 1), a s * b (k - s) := by
    rw [cauchyConv_def, ← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ k + 1)]
  have htail_le : ∑ s ∈ Finset.Ico K (k + 1), a s * b (k - s) ≤
      M * ∑ t ∈ Finset.range (k + 1 - K), b t := by
    refine (Finset.sum_le_sum fun s hs ↦
      mul_le_mul_of_nonneg_right (hK s (Finset.mem_Ico.1 hs).1) (hb_nonneg (k - s))).trans_eq ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect b (k + 1 - K)]
    exact Finset.sum_congr rfl fun t ht ↦ by
      have htlt := Finset.mem_range.1 ht; congr 1; omega
  linarith

/-- **Repaired Lemma (`lem: limsup liminf sum of prod`, upper bound):**
if `0 ≤ b k` for all `k`, partial sums of `b` converge to `b_lim`, and `a` is bounded above and
below, then `limsup (cauchyConv a b) atTop ≤ limsup a atTop * b_lim`. -/
theorem limsup_cauchyConv_le {a b : ℕ → ℝ} {b_lim : ℝ} (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim))
    (ha_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a)
    (ha_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a) :
    Filter.limsup (cauchyConv a b) Filter.atTop ≤ Filter.limsup a Filter.atTop * b_lim := by
  have hb_lim_nonneg : 0 ≤ b_lim := by simpa using partial_sum_le_lim hb_nonneg hb_tendsto 0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (b_lim + 1)
  have hev : ∀ᶠ k in Filter.atTop, a k ≤ Filter.limsup a Filter.atTop + δ :=
    (Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (by positivity)) ha_above).mono
      fun _ h ↦ h.le
  have hle := limsup_cauchyConv_le_of_eventually_le hb_nonneg hb_tendsto ha_below hev
  have hδb : δ * b_lim ≤ ε := by
    rw [show δ * b_lim = ε * (b_lim / (b_lim + 1)) by ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  linarith

/-- Convenient nonnegative `limsup`-bounded form of `limsup_cauchyConv_le`. -/
theorem limsup_cauchyConv_le_of_limsup_le {a b : ℕ → ℝ} {b_lim aStar : ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a)
    (ha_lim : Filter.limsup a Filter.atTop ≤ aStar) (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim)) :
    Filter.limsup (cauchyConv a b) Filter.atTop ≤ aStar * b_lim := by
  have ha_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a :=
    ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall ha_nonneg)⟩
  have hb_lim_nonneg : 0 ≤ b_lim := by simpa using partial_sum_le_lim hb_nonneg hb_tendsto 0
  exact (limsup_cauchyConv_le hb_nonneg hb_tendsto ha_above ha_below).trans
    (mul_le_mul_of_nonneg_right ha_lim hb_lim_nonneg)

/-- **Repaired Lemma (`lem: limsup liminf sum of prod`, lower bound):**
if `0 ≤ b k` for all `k`, partial sums of `b` converge to `b_lim`, and `a` is bounded above and
below, then `liminf a atTop * b_lim ≤ liminf (cauchyConv a b) atTop`. -/
theorem le_liminf_cauchyConv {a b : ℕ → ℝ} {b_lim : ℝ} (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim))
    (ha_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a)
    (ha_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a) :
    Filter.liminf a Filter.atTop * b_lim ≤ Filter.liminf (cauchyConv a b) Filter.atTop := by
  have hb_lim_nonneg : 0 ≤ b_lim := by simpa using partial_sum_le_lim hb_nonneg hb_tendsto 0
  have hcobdd_ge := (isBoundedUnder_le_cauchyConv hb_nonneg hb_tendsto ha_above).isCoboundedUnder_ge
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := (ε / 2) / (b_lim + 1)
  have hev_a : ∀ᶠ k in Filter.atTop, Filter.liminf a Filter.atTop - δ ≤ a k :=
    (Filter.eventually_lt_of_lt_liminf (sub_lt_self _ (by positivity : 0 < δ)) ha_below).mono
      fun _ h ↦ h.le
  set M := -(Filter.liminf a Filter.atTop - δ)
  have hsup_neg := limsup_cauchyConv_le_of_eventually_le hb_nonneg hb_tendsto
    (neg_isBoundedUnder_ge ha_above)
    (hev_a.mono fun k hk ↦ by change -a k ≤ M; dsimp only [M]; linarith)
  have hev_upper : ∀ᶠ k in Filter.atTop, cauchyConv (-a) b k < M * b_lim + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt
      (hsup_neg.trans_lt (lt_add_of_pos_right _ (by positivity : 0 < ε / 2)))
      (isBoundedUnder_le_cauchyConv hb_nonneg hb_tendsto (neg_isBoundedUnder_le ha_below))
  have hev_lower : ∀ᶠ k in Filter.atTop,
      Filter.liminf a Filter.atTop * b_lim - ε ≤ cauchyConv a b k := by
    filter_upwards [hev_upper] with k hk
    rw [cauchyConv_neg_left] at hk
    have hδb : δ * b_lim ≤ ε / 2 := by
      rw [show δ * b_lim = (ε / 2) * (b_lim / (b_lim + 1)) by ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    dsimp only [M] at hk; linarith
  linarith [Filter.le_liminf_of_le hcobdd_ge hev_lower]

/-- **Repaired Corollary (`cor: lim sum of prod`, nonnegative `b`):**
if `a k → 0`, `0 ≤ b k` for all `k`, and partial sums of `b` converge, then
`cauchyConv a b k → 0`. -/
theorem tendsto_cauchyConv_zero_of_nonneg {a b : ℕ → ℝ} {b_lim : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 0)) (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_tendsto : Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s)
      Filter.atTop (𝓝 b_lim)) :
    Filter.Tendsto (cauchyConv a b) Filter.atTop (𝓝 0) := by
  have hsup := limsup_cauchyConv_le hb_nonneg hb_tendsto ha.isBoundedUnder_le ha.isBoundedUnder_ge
  have hinf := le_liminf_cauchyConv hb_nonneg hb_tendsto ha.isBoundedUnder_le ha.isBoundedUnder_ge
  rw [ha.limsup_eq, zero_mul] at hsup; rw [ha.liminf_eq, zero_mul] at hinf
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup
    (isBoundedUnder_le_cauchyConv hb_nonneg hb_tendsto ha.isBoundedUnder_le)
    (isBoundedUnder_ge_cauchyConv hb_nonneg hb_tendsto ha.isBoundedUnder_ge)

/-- **Repaired Corollary (`cor: lim sum of prod`, absolutely summable `b`):**
if `a k → 0` and `∑' k, |b k|` converges, then `cauchyConv a b k → 0`. -/
theorem tendsto_cauchyConv_zero_of_summable_abs {a b : ℕ → ℝ}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 0)) (hb : Summable fun k ↦ |b k|) :
    Filter.Tendsto (cauchyConv a b) Filter.atTop (𝓝 0) := by
  have hmaj := tendsto_cauchyConv_zero_of_nonneg (by simpa using ha.abs)
    (fun k ↦ abs_nonneg (b k)) (hb.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  refine squeeze_zero_norm (fun k ↦ ?_) hmaj
  rw [Real.norm_eq_abs, cauchyConv_def, cauchyConv_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ abs_mul _ _)

private lemma limsup_liminf_alt {f : ℕ → ℝ} {c : ℝ} (hbnd : ∀ k ≥ 1, -c ≤ f k ∧ f k ≤ c)
    (heven : ∀ m ≥ 1, f (2 * m) = c) (hodd : ∀ m ≥ 1, f (2 * m + 1) = -c) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f ∧
      Filter.limsup f Filter.atTop = c ∧ Filter.liminf f Filter.atTop = -c := by
  have ha : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
    ⟨c, Filter.eventually_map.2 (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ (hbnd k hk).2⟩)⟩
  have hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f :=
    ⟨-c, Filter.eventually_map.2 (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ (hbnd k hk).1⟩)⟩
  exact ⟨ha, hb, le_antisymm (Filter.limsup_le_of_le hb.isCoboundedUnder_le
      (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ (hbnd k hk).2⟩))
    (Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.2 fun N ↦
      ⟨2 * (N + 1), by omega, (heven (N + 1) (by omega)).ge⟩) ha),
    le_antisymm (Filter.liminf_le_of_frequently_le (Filter.frequently_atTop.2 fun N ↦
      ⟨2 * (N + 1) + 1, by omega, (hodd (N + 1) (by omega)).le⟩) hb)
    (Filter.le_liminf_of_le ha.isCoboundedUnder_ge
      (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ (hbnd k hk).1⟩))⟩

/-- **Counterexample for signed `b` in Cauchy-convolution `limsup`/`liminf` bounds:**
with `a k = (-1)^k` and `b = [1, -1, 0, 0, ...]`, partial sums of `b` tend to `0`, `limsup a = 1`,
`liminf a = -1`, yet `limsup (cauchyConv a b) = 2` and `liminf (cauchyConv a b) = -2`. -/
theorem exists_counterexample_limsup_cauchyConv_signed :
    ∃ (a b : ℕ → ℝ) (b_lim : ℝ),
      Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s) Filter.atTop (𝓝 b_lim) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop a ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a ∧
      Filter.limsup a Filter.atTop = 1 ∧ Filter.liminf a Filter.atTop = -1 ∧
      Filter.limsup (cauchyConv a b) Filter.atTop = 2 ∧
      Filter.liminf (cauchyConv a b) Filter.atTop = -2 ∧
      Filter.limsup a Filter.atTop * b_lim < Filter.limsup (cauchyConv a b) Filter.atTop ∧
      Filter.liminf (cauchyConv a b) Filter.atTop < Filter.liminf a Filter.atTop * b_lim := by
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
  have hconv : ∀ k ≥ 1, cauchyConv a b k = 2 * (-1 : ℝ) ^ k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cauchyConv_def, show m + 1 + 1 = (m + 1) + 1 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ s ∈ Finset.range m, a s * b (m + 1 - s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hsm := Finset.mem_range.1 hs
        simp [b, show m + 1 - s ≠ 0 by omega, show m + 1 - s ≠ 1 by omega]
    rw [hzero, zero_add, Nat.sub_self, show m + 1 - m = 1 by omega]
    simp only [b, ↓reduceIte, one_ne_zero, mul_one, a, pow_succ]; ring
  obtain ⟨haa, hab, hsa, hia⟩ := limsup_liminf_alt (f := a) (c := 1)
    (fun k _ ↦ by rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [a, h])
    (fun m _ ↦ by simp [a, pow_mul]) (fun m _ ↦ by simp [a, pow_add, pow_mul])
  obtain ⟨_, _, hsc, hic⟩ := limsup_liminf_alt (f := cauchyConv a b) (c := 2)
    (fun k hk ↦ by rw [hconv k hk]; rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h])
    (fun m hm ↦ by rw [hconv _ (by omega)]; simp [pow_mul])
    (fun m hm ↦ by rw [hconv _ (by omega)]; simp [pow_add, pow_mul])
  refine ⟨a, b, 0, ?_, haa, hab, hsa, hia, hsc, hic,
    by rw [hsa, hsc]; norm_num, by rw [hia, hic]; norm_num⟩
  have hev : (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 1 + 1 = m + 2 from rfl, Finset.sum_range_succ', Finset.sum_range_succ']; simp [b]
  exact tendsto_const_nhds.congr' hev.symm

/-- **Counterexample for signed `b` in Cauchy-convolution convergence to zero:**
with `a k = b k = (-1)^k / √(k + 1)`, `a k → 0` and partial sums of `b` converge, yet
`cauchyConv a b (2 * m) ≥ 1` for all `m : ℕ`, so `¬ Tendsto (cauchyConv a b) atTop (𝓝 0)`. -/
theorem exists_counterexample_tendsto_cauchyConv_signed :
    ∃ (a b : ℕ → ℝ) (b_lim : ℝ),
      Filter.Tendsto a Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k ↦ ∑ s ∈ Finset.range (k + 1), b s) Filter.atTop (𝓝 b_lim) ∧
      (∀ m : ℕ, 1 ≤ cauchyConv a b (2 * m)) ∧
      ¬ Filter.Tendsto (cauchyConv a b) Filter.atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun k ↦ (√((k : ℝ) + 1))⁻¹
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * u k
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop))
  have hu_anti : Antitone u := fun i j hij ↦
    (inv_le_inv₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))).2
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1))
  obtain ⟨b_lim, hb_lim⟩ := hu_anti.tendsto_alternating_series_of_tendsto_zero hu_tendsto
  have hge_even : ∀ m : ℕ, 1 ≤ cauchyConv a a (2 * m) := fun m ↦ by
    rw [cauchyConv_def]
    have hterm : ∀ s ∈ Finset.range (2 * m + 1),
        (1 : ℝ) / ((2 * m : ℝ) + 1) ≤ a s * a (2 * m - s) := fun s hs ↦ by
      have hsm : s ≤ 2 * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      have hpow : (-1 : ℝ) ^ s * (-1 : ℝ) ^ (2 * m - s) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hsm, pow_mul]; norm_num
      have h1 : (s : ℝ) + 1 ≤ (2 * m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hsm 1
      have h2 : ((2 * m - s : ℕ) : ℝ) + 1 ≤ (2 * m : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.sub_le (2 * m) s) 1
      have hprod_le : √((s : ℝ) + 1) * √(((2 * m - s : ℕ) : ℝ) + 1) ≤ (2 * m : ℝ) + 1 :=
        (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
      have haa : a s * a (2 * m - s) = (√((s : ℝ) + 1) * √(((2 * m - s : ℕ) : ℝ) + 1))⁻¹ := by
        dsimp only [a, u]
        rw [show ((-1 : ℝ) ^ s * (√((s : ℝ) + 1))⁻¹) * ((-1 : ℝ) ^ (2 * m - s) *
            (√(((2 * m - s : ℕ) : ℝ) + 1))⁻¹) = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ (2 * m - s)) *
            ((√((s : ℝ) + 1))⁻¹ * (√(((2 * m - s : ℕ) : ℝ) + 1))⁻¹) by ring, hpow, one_mul,
          mul_inv]
      rw [haa, one_div]
      exact (inv_le_inv₀ (by positivity)
        (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)))).2 hprod_le
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hsum
    rwa [mul_one_div_cancel (by positivity : (2 * (m : ℝ) + 1) ≠ 0)] at hsum
  refine ⟨a, a, b_lim, ?_, hb_lim.comp (Filter.tendsto_add_atTop_nat 1), hge_even, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun k ↦ ‖a k‖) = u := by
      ext k; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact heq ▸ hu_tendsto
  · intro hlim
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    linarith [hN (2 * N) (by omega), hge_even N]

private lemma sub_mul_geom_conv_eq (r ξ : ℝ) (k : ℕ) :
    (r - ξ) * ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s) = r ^ k - ξ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - s) =
        ξ * ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s hs ↦ by
        have hsk := Finset.mem_range.1 hs
        rw [show k - s = (k - 1 - s) + 1 by omega, pow_succ]; ring
    rw [mul_add, hsplit]
    calc (r - ξ) * (ξ * ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s)) + (r - ξ) * r ^ k
        = ξ * ((r - ξ) * ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s)) + (r - ξ) * r ^ k := by
          ring
      _ = ξ * (r ^ k - ξ ^ k) + (r - ξ) * r ^ k := by rw [ih]
      _ = r ^ (k + 1) - ξ ^ (k + 1) := by ring

/-- **Geometric-series convolution bound:** if `0 ≤ r`, `0 < ξ`, `r ≠ ξ`, `0 ≤ C`, and
`∀ k, |c k| ≤ C * ξ ^ k`, then
`|∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)| ≤ (C / |r - ξ|) * (max r ξ) ^ k`. -/
theorem geom_conv_le {r ξ C : ℝ} {c : ℕ → ℝ} (hr : 0 ≤ r) (hξ : 0 < ξ) (hne : r ≠ ξ)
    (hC : 0 ≤ C) (hc : ∀ k : ℕ, |c k| ≤ C * ξ ^ k) (k : ℕ) :
    |∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)| ≤ C / |r - ξ| * (max r ξ) ^ k := by
  have hgeom : ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s) ≤ (max r ξ) ^ k / |r - ξ| := by
    have hnonneg : 0 ≤ ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s) :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hr s) (pow_nonneg hξ.le _)
    have heq : ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s) = (r ^ k - ξ ^ k) / (r - ξ) :=
      eq_div_of_mul_eq (sub_ne_zero.2 hne) (by rw [mul_comm]; exact sub_mul_geom_conv_eq r ξ k)
    rw [← abs_of_nonneg hnonneg, heq, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have hmax : max (r ^ k) (ξ ^ k) = (max r ξ) ^ k := by
      rcases le_total r ξ with h | h
      · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hr h k)]
      · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hξ.le h k)]
    rw [← hmax, abs_le]
    exact ⟨by linarith [pow_nonneg hr k, le_max_right (r ^ k) (ξ ^ k)],
      by linarith [pow_nonneg hξ.le k, le_max_left (r ^ k) (ξ ^ k)]⟩
  calc |∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)|
      ≤ ∑ s ∈ Finset.range k, |r ^ s * c (k - 1 - s)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ Finset.range k, r ^ s * |c (k - 1 - s)| :=
      Finset.sum_congr rfl fun s _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hr s)]
    _ ≤ ∑ s ∈ Finset.range k, r ^ s * (C * ξ ^ (k - 1 - s)) :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hc _) (pow_nonneg hr s)
    _ = C * ∑ s ∈ Finset.range k, r ^ s * ξ ^ (k - 1 - s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ C * ((max r ξ) ^ k / |r - ξ|) := mul_le_mul_of_nonneg_left hgeom hC
    _ = C / |r - ξ| * (max r ξ) ^ k := by ring

/-- Reflected-index variant of `geom_conv_le`:
`|∑ s ∈ Finset.range k, r ^ (k - 1 - s) * c s| ≤ (C / |r - ξ|) * (max r ξ) ^ k`. -/
theorem geom_conv_le_right {r ξ C : ℝ} {c : ℕ → ℝ} (hr : 0 ≤ r) (hξ : 0 < ξ) (hne : r ≠ ξ)
    (hC : 0 ≤ C) (hc : ∀ k : ℕ, |c k| ≤ C * ξ ^ k) (k : ℕ) :
    |∑ s ∈ Finset.range k, r ^ (k - 1 - s) * c s| ≤ C / |r - ξ| * (max r ξ) ^ k := by
  have heq : ∑ s ∈ Finset.range k, r ^ (k - 1 - s) * c s =
      ∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s) := by
    rw [← Finset.sum_range_reflect (fun s ↦ r ^ s * c (k - 1 - s)) k]
    exact Finset.sum_congr rfl fun s hs ↦ by
      have hsk := Finset.mem_range.1 hs; rw [show k - 1 - (k - 1 - s) = s by omega]
  exact heq ▸ geom_conv_le hr hξ hne hC hc k

/-- **`IsBigO` form of `geom_conv_le`:** if `0 ≤ r`, `0 < ξ`, `r ≠ ξ`, and `c =O[atTop] (ξ ^ ·)`,
then `(fun k ↦ ∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)) =O[atTop] (fun k ↦ (max r ξ) ^ k)`. -/
theorem isBigO_geom_conv {r ξ : ℝ} {c : ℕ → ℝ} (hr : 0 ≤ r) (hξ : 0 < ξ) (hne : r ≠ ξ)
    (hc : c =O[Filter.atTop] fun k ↦ ξ ^ k) :
    (fun k ↦ ∑ s ∈ Finset.range k, r ^ s * c (k - 1 - s)) =O[Filter.atTop]
      fun k ↦ (max r ξ) ^ k := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.1 hc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC₀
  let C : ℝ := max (max C₀ 0) (∑ j ∈ Finset.range N, |c j| / ξ ^ j)
  have hC0 : 0 ≤ C := (le_max_right C₀ 0).trans (le_max_left _ _)
  have hc_all : ∀ k : ℕ, |c k| ≤ C * ξ ^ k := fun k ↦ by
    by_cases hk : N ≤ k
    · have h1 := hN k hk
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hξ.le k)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C₀ 0).trans (le_max_left _ _)) (pow_nonneg hξ.le k))
    · push Not at hk
      have hle : |c k| / ξ ^ k ≤ ∑ j ∈ Finset.range N, |c j| / ξ ^ j :=
        Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg hξ.le j))
          (Finset.mem_range.2 hk)
      exact (div_le_iff₀ (pow_pos hξ k)).1 (hle.trans (by dsimp only [C]; exact le_max_right _ _))
  refine Asymptotics.IsBigO.of_bound (C / |r - ξ|) (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_of_le_left hr) k)]
  exact geom_conv_le hr hξ hne hC0 hc_all k

end SeriesOfProducts

/-! ### 4. Normalized rate, radius, and diameter analysis -/

section FunctionAnalysis

/-- Normalized convergence rate `√γ * √(1 - αTilde)`. -/
def normalizedRate (γ αTilde : ℝ) : ℝ := √γ * √(1 - αTilde)

/-- Definitional unfolding of `Papers.arxiv_2305_10810.normalizedRate`. -/
theorem normalizedRate_def (γ αTilde : ℝ) :
    normalizedRate γ αTilde = √γ * √(1 - αTilde) := rfl

/-- Nonnegativity of `normalizedRate`. -/
@[simp] theorem normalizedRate_nonneg (γ αTilde : ℝ) : 0 ≤ normalizedRate γ αTilde := by
  rw [normalizedRate_def]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Normalized convergence radius `√s / (1 - √γ * √(1 - s))`. -/
def normalizedRadius (γ s : ℝ) : ℝ := √s / (1 - √γ * √(1 - s))

/-- Definitional unfolding of `Papers.arxiv_2305_10810.normalizedRadius`. -/
theorem normalizedRadius_def (γ s : ℝ) :
    normalizedRadius γ s = √s / (1 - √γ * √(1 - s)) := rfl

/-- Evaluating `normalizedRadius γ` at `s = 1` returns `1`. -/
@[simp, grind =] theorem normalizedRadius_one (γ : ℝ) : normalizedRadius γ 1 = 1 := by
  simp [normalizedRadius_def]

/-- Evaluating `normalizedRadius γ` at `s = 0` returns `0`. -/
@[simp, grind =] theorem normalizedRadius_zero (γ : ℝ) : normalizedRadius γ 0 = 0 := by
  simp [normalizedRadius_def]

/-- Normalized approximate consensus diameter `κ * αTilde * (1 + √(κ * γ) * Rnorm γ αTilde)`. -/
def normalizedDiameter (κ γ αTilde : ℝ) : ℝ :=
  κ * αTilde * (1 + √(κ * γ) * normalizedRadius γ αTilde)

/-- Definitional unfolding of `Papers.arxiv_2305_10810.normalizedDiameter`. -/
theorem normalizedDiameter_def (κ γ αTilde : ℝ) :
    normalizedDiameter κ γ αTilde =
      κ * αTilde * (1 + √(κ * γ) * normalizedRadius γ αTilde) := rfl

private lemma mul_sqrt_sub_lt_one_of_lt_one {γ s : ℝ} (hγ1 : γ < 1) (hs0 : 0 ≤ s) :
    √γ * √(1 - s) < 1 :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (by linarith)) (Real.sqrt_nonneg _)).trans_lt
    (by simpa using (Real.sqrt_lt' one_pos).2 (by simpa using hγ1))

private lemma mul_sqrt_sub_lt_one_of_one_le {γ s : ℝ} (hγ : 1 ≤ γ)
    (hs : s ∈ Set.Ioc (1 - 1 / γ) 1) : √γ * √(1 - s) < 1 := by
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  rw [← Real.sqrt_mul hγpos.le]
  exact (Real.sqrt_lt' one_pos).2 (by
    simpa using (mul_lt_mul_of_pos_left (by linarith [hs.1] : 1 - s < 1 / γ) hγpos).trans_eq
      (mul_one_div_cancel hγpos.ne'))

/-- `normalizedRate γ s < 1` in the Type-I regime (`γ < 1`, `0 ≤ s`). -/
theorem normalizedRate_lt_one_of_lt_one {γ s : ℝ} (hγ1 : γ < 1) (hs0 : 0 ≤ s) :
    normalizedRate γ s < 1 := by
  rw [normalizedRate_def]; exact mul_sqrt_sub_lt_one_of_lt_one hγ1 hs0

/-- `normalizedRate γ s < 1` in the Type-II regime (`1 ≤ γ`, `s ∈ (1 - 1 / γ, 1]`). -/
theorem normalizedRate_lt_one_of_one_le {γ s : ℝ} (hγ : 1 ≤ γ)
    (hs : s ∈ Set.Ioc (1 - 1 / γ) 1) : normalizedRate γ s < 1 := by
  rw [normalizedRate_def]; exact mul_sqrt_sub_lt_one_of_one_le hγ hs

private lemma normalizedRadius_sub_eq {γ s₁ s₂ : ℝ} (hs₁0 : 0 ≤ s₁) (hs₂1 : s₂ ≤ 1)
    (hlt : s₁ < s₂) (hd₁ : 0 < 1 - √γ * √(1 - s₁)) (hd₂ : 0 < 1 - √γ * √(1 - s₂)) :
    let A := √(s₂ * (1 - s₁)) + √(s₁ * (1 - s₂))
    let B := √s₂ + √s₁
    0 < A ∧ 0 < B ∧ normalizedRadius γ s₁ - normalizedRadius γ s₂ =
      (s₂ - s₁) * (√γ * B - A) / (A * B * (1 - √γ * √(1 - s₁)) * (1 - √γ * √(1 - s₂))) := by
  intro A B
  have hs₂_pos : 0 < s₂ := hs₁0.trans_lt hlt
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg
    (Real.sqrt_pos.2 (mul_pos hs₂_pos (by linarith))) (Real.sqrt_nonneg _)
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hs₂_pos) (Real.sqrt_nonneg _)
  refine ⟨hA_pos, hB_pos, ?_⟩
  have hdiff_s : √s₂ - √s₁ = (s₂ - s₁) / B := eq_div_of_mul_eq hB_pos.ne' (by
    dsimp only [B]; calc (√s₂ - √s₁) * (√s₂ + √s₁) = (√s₂) ^ 2 - (√s₁) ^ 2 := by ring
      _ = s₂ - s₁ := by rw [Real.sq_sqrt hs₂_pos.le, Real.sq_sqrt hs₁0])
  have hdiff_p : √s₂ * √(1 - s₁) - √s₁ * √(1 - s₂) = (s₂ - s₁) / A := by
    rw [← Real.sqrt_mul hs₂_pos.le, ← Real.sqrt_mul hs₁0]
    exact eq_div_of_mul_eq hA_pos.ne' (by
      dsimp only [A]; calc
        (√(s₂ * (1 - s₁)) - √(s₁ * (1 - s₂))) * (√(s₂ * (1 - s₁)) + √(s₁ * (1 - s₂)))
            = (√(s₂ * (1 - s₁))) ^ 2 - (√(s₁ * (1 - s₂))) ^ 2 := by ring
        _ = s₂ - s₁ := by
          rw [Real.sq_sqrt (mul_nonneg hs₂_pos.le (by linarith)),
            Real.sq_sqrt (mul_nonneg hs₁0 (by linarith))]; ring)
  rw [normalizedRadius_def, normalizedRadius_def, div_sub_div _ _ hd₁.ne' hd₂.ne',
    show √s₁ * (1 - √γ * √(1 - s₂)) - (1 - √γ * √(1 - s₁)) * √s₂ =
      √γ * (√s₂ * √(1 - s₁) - √s₁ * √(1 - s₂)) - (√s₂ - √s₁) by ring, hdiff_p, hdiff_s]
  have hA_ne : A ≠ 0 := hA_pos.ne'; have hB_ne : B ≠ 0 := hB_pos.ne'
  have hd1_ne : 1 - √γ * √(1 - s₁) ≠ 0 := hd₁.ne'; have hd2_ne : 1 - √γ * √(1 - s₂) ≠ 0 := hd₂.ne'
  field_simp

private lemma normalizedRadius_lt_of_A_lt {γ s₁ s₂ : ℝ} (hs₁0 : 0 < s₁) (hs₂1 : s₂ ≤ 1)
    (hlt : s₁ < s₂) (hd₁ : 0 < 1 - √γ * √(1 - s₁)) (hd₂ : 0 < 1 - √γ * √(1 - s₂))
    (h1 : √(1 - s₁) ≤ √γ) (h2 : √(1 - s₂) < √γ) :
    normalizedRadius γ s₂ < normalizedRadius γ s₁ := by
  have hs₂0 : 0 < s₂ := hs₁0.trans hlt
  obtain ⟨hA_pos, hB_pos, heq⟩ := normalizedRadius_sub_eq hs₁0.le hs₂1 hlt hd₁ hd₂
  have hA_lt : √(s₂ * (1 - s₁)) + √(s₁ * (1 - s₂)) < √γ * (√s₂ + √s₁) := by
    rw [Real.sqrt_mul hs₂0.le, Real.sqrt_mul hs₁0.le]
    linarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg s₂),
      mul_lt_mul_of_pos_left h2 (Real.sqrt_pos.2 hs₁0)]
  have hdiff : 0 < normalizedRadius γ s₁ - normalizedRadius γ s₂ := by
    rw [heq]; exact div_pos (mul_pos (sub_pos.2 hlt) (sub_pos.2 hA_lt))
      (mul_pos (mul_pos (mul_pos hA_pos hB_pos) hd₁) hd₂)
  linarith

/-- **Lemma (`lem: R* decreasing`, part 1):** for `1 ≤ γ`, `normalizedRadius γ` is strictly
decreasing on `(1 - 1 / γ, 1]`. -/
theorem strictAntiOn_normalizedRadius_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) :
    StrictAntiOn (normalizedRadius γ) (Set.Ioc (1 - 1 / γ) 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  have hinv : 1 / γ ≤ γ := ((div_le_one (zero_lt_one.trans_le hγ)).2 hγ).trans hγ
  exact normalizedRadius_lt_of_A_lt ((sub_nonneg.2 (div_le_self zero_le_one hγ)).trans_lt hs₁.1)
    hs₂.2 hlt (sub_pos.2 (mul_sqrt_sub_lt_one_of_one_le hγ hs₁))
    (sub_pos.2 (mul_sqrt_sub_lt_one_of_one_le hγ hs₂))
    (Real.sqrt_le_sqrt (by linarith [hs₁.1]))
    (Real.sqrt_lt_sqrt (sub_nonneg.2 hs₂.2) (by linarith [hs₂.1]))

/-- **Lemma (`lem: R* decreasing`, part 2a):** for `0 ≤ γ < 1`, `normalizedRadius γ` is
strictly increasing on `(0, 1 - γ]`. -/
theorem strictMonoOn_normalizedRadius_of_lt_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    StrictMonoOn (normalizedRadius γ) (Set.Ioc 0 (1 - γ)) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  have hs₂0 : 0 < s₂ := hs₁.1.trans hlt
  have hd₁ : 0 < 1 - √γ * √(1 - s₁) := sub_pos.2 (mul_sqrt_sub_lt_one_of_lt_one hγ1 hs₁.1.le)
  have hd₂ : 0 < 1 - √γ * √(1 - s₂) := sub_pos.2 (mul_sqrt_sub_lt_one_of_lt_one hγ1 hs₂0.le)
  obtain ⟨hA_pos, hB_pos, heq⟩ := normalizedRadius_sub_eq hs₁.1.le (by linarith [hs₂.2]) hlt hd₁ hd₂
  have h1_gt : √γ < √(1 - s₁) := Real.sqrt_lt_sqrt hγ0 (by linarith [hs₂.2, hlt])
  have h2_ge : √γ ≤ √(1 - s₂) := Real.sqrt_le_sqrt (by linarith [hs₂.2])
  have hA_gt : √γ * (√s₂ + √s₁) < √(s₂ * (1 - s₁)) + √(s₁ * (1 - s₂)) := by
    rw [Real.sqrt_mul hs₂0.le, Real.sqrt_mul hs₁.1.le]
    linarith [mul_lt_mul_of_pos_left h1_gt (Real.sqrt_pos.2 hs₂0),
      mul_le_mul_of_nonneg_left h2_ge (Real.sqrt_nonneg s₁)]
  have hdiff : normalizedRadius γ s₁ - normalizedRadius γ s₂ < 0 := by
    rw [heq]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hlt) (sub_neg.2 hA_gt))
      (mul_pos (mul_pos (mul_pos hA_pos hB_pos) hd₁) hd₂)
  linarith

/-- **Lemma (`lem: R* decreasing`, part 2b):** for `γ < 1`, `normalizedRadius γ` is
strictly decreasing on `[1 - γ, 1]`. -/
theorem strictAntiOn_normalizedRadius_of_lt_one {γ : ℝ} (hγ1 : γ < 1) :
    StrictAntiOn (normalizedRadius γ) (Set.Icc (1 - γ) 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  by_cases hγz : γ ≤ 0
  · exfalso; linarith [hs₁.1, hs₂.2, hlt]
  have hs₁0 : 0 < s₁ := (sub_pos.2 hγ1).trans_le hs₁.1
  exact normalizedRadius_lt_of_A_lt hs₁0 hs₂.2 hlt
    (sub_pos.2 (mul_sqrt_sub_lt_one_of_lt_one hγ1 hs₁0.le))
    (sub_pos.2 (mul_sqrt_sub_lt_one_of_lt_one hγ1 (hs₁0.trans hlt).le))
    (Real.sqrt_le_sqrt (by linarith [hs₁.1]))
    (Real.sqrt_lt_sqrt (sub_nonneg.2 hs₂.2) (by linarith [hs₁.1]))

/-- Exact value `normalizedRadius γ (1 - γ) = 1 / √(1 - γ)` for `0 ≤ γ < 1`. -/
theorem normalizedRadius_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    normalizedRadius γ (1 - γ) = 1 / √(1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hsq : √(1 - γ) ≠ 0 := (Real.sqrt_pos.2 h1γ).ne'
  have hid : 1 - γ = √(1 - γ) * √(1 - γ) := (Real.mul_self_sqrt h1γ.le).symm
  rw [normalizedRadius_def, sub_sub_cancel, Real.mul_self_sqrt hγ0]; conv_lhs => rhs; rw [hid]
  field_simp

/-- Global maximum bound `normalizedRadius γ s ≤ 1 / √(1 - γ)` for `0 ≤ γ < 1` and
`s ∈ Set.Ioc 0 1` (`sec-main_results.tex` line 121). -/
theorem normalizedRadius_le_of_lt_one {γ s : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hs : s ∈ Set.Ioc 0 1) : normalizedRadius γ s ≤ 1 / √(1 - γ) := by
  rw [← normalizedRadius_one_sub hγ0 hγ1]
  rcases le_total s (1 - γ) with hle | hge
  · exact (strictMonoOn_normalizedRadius_of_lt_one hγ0 hγ1).monotoneOn
      ⟨hs.1, hle⟩ ⟨sub_pos.2 hγ1, le_rfl⟩ hle
  · exact (strictAntiOn_normalizedRadius_of_lt_one hγ1).antitoneOn
      ⟨le_rfl, by linarith⟩ ⟨hge, hs.2⟩ hge

/-- `normalizedRadius` is strictly increasing in `γ` for fixed `s ∈ (0, 1)` on `0 ≤ γ`,
`√γ * √(1 - s) < 1`. -/
theorem normalizedRadius_strictMono_gamma {s γ₁ γ₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hγ1 : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hdom : √γ₂ * √(1 - s) < 1) :
    normalizedRadius γ₁ s < normalizedRadius γ₂ s := by
  have hmul : √γ₁ * √(1 - s) < √γ₂ * √(1 - s) :=
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hγ1 hγ) (Real.sqrt_pos.2 (sub_pos.2 hs1))
  rw [normalizedRadius_def, normalizedRadius_def]
  exact div_lt_div_of_pos_left (Real.sqrt_pos.2 hs0) (sub_pos.2 hdom) (by linarith)

/-- `StrictMonoOn` formulation of monotonicity of `normalizedRadius · s` in `γ` on
`Set.Ico 0 (1 / (1 - s))`. -/
theorem strictMonoOn_normalizedRadius_gamma {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    StrictMonoOn (fun γ ↦ normalizedRadius γ s) (Set.Ico 0 (1 / (1 - s))) := fun _ h₁ _ h₂ hlt ↦
  normalizedRadius_strictMono_gamma hs0 hs1 h₁.1 hlt (by
    rw [← Real.sqrt_mul h₂.1]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using (lt_div_iff₀ (sub_pos.2 hs1)).1 h₂.2))

/-- `normalizedDiameter κ γ s` is strictly increasing in `κ > 0` across `dom_{D*}`. -/
theorem normalizedDiameter_strictMono_kappa {γ s κ₁ κ₂ : ℝ} (hγ0 : 0 ≤ γ)
    (hs0 : 0 < s) (hdom : √γ * √(1 - s) < 1) (hκ1 : 0 < κ₁) (hκ : κ₁ < κ₂) :
    normalizedDiameter κ₁ γ s < normalizedDiameter κ₂ γ s := by
  have hR_pos : 0 < normalizedRadius γ s := by
    rw [normalizedRadius_def]; exact div_pos (Real.sqrt_pos.2 hs0) (sub_pos.2 hdom)
  have hright : 1 + √(κ₁ * γ) * normalizedRadius γ s ≤ 1 + √(κ₂ * γ) * normalizedRadius γ s := by
    linarith [mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hκ.le hγ0)) hR_pos.le]
  rw [normalizedDiameter_def, normalizedDiameter_def]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hκ hs0) (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left hright (mul_pos (hκ1.trans hκ) hs0).le)

/-- `normalizedDiameter κ γ s` is strictly increasing in `γ` across `dom_{D*}`. -/
theorem normalizedDiameter_strictMono_gamma {κ s γ₁ γ₂ : ℝ} (hκ : 0 < κ) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hγ1 : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hdom : √γ₂ * √(1 - s) < 1) :
    normalizedDiameter κ γ₁ s < normalizedDiameter κ γ₂ s := by
  have hR_le : normalizedRadius γ₁ s ≤ normalizedRadius γ₂ s := by
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · simp
    · exact (normalizedRadius_strictMono_gamma hs0 hlt hγ1 hγ hdom).le
  have hR1_pos : 0 < normalizedRadius γ₁ s := by
    rw [normalizedRadius_def]
    exact div_pos (Real.sqrt_pos.2 hs0) (sub_pos.2
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hγ.le) (Real.sqrt_nonneg _)).trans_lt hdom))
  have hsqrt_lt := Real.sqrt_lt_sqrt (mul_nonneg hκ.le hγ1) (mul_lt_mul_of_pos_left hγ hκ)
  have hmul_lt := (mul_lt_mul_of_pos_right hsqrt_lt hR1_pos).trans_le
    (mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg _))
  rw [normalizedDiameter_def, normalizedDiameter_def]
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hκ hs0)

/-- Boundary asymptotic (`sec-main_results.tex` line 127): for `γ < 1`,
`normalizedRadius γ s / (√s / (1 - √γ)) → 1` as `s → 0⁺`. -/
theorem tendsto_normalizedRadius_div_of_lt_one {γ : ℝ} (hγ1 : γ < 1) :
    Filter.Tendsto (fun s ↦ normalizedRadius γ s / (√s / (1 - √γ))) (𝓝[>] 0) (𝓝 1) := by
  have h1γ : 1 - √γ ≠ 0 := sub_ne_zero.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hγ1)).ne'
  have hev : (fun s ↦ normalizedRadius γ s / (√s / (1 - √γ))) =ᶠ[𝓝[>] 0]
      fun s ↦ (1 - √γ) / (1 - √γ * √(1 - s)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs_ne : √s ≠ 0 := (Real.sqrt_pos.2 hs.1).ne'
    have hden_ne := (sub_pos.2 (mul_sqrt_sub_lt_one_of_lt_one hγ1 hs.1.le)).ne'
    rw [normalizedRadius_def]; field_simp
  have hcont : ContinuousAt (fun s : ℝ ↦ (1 - √γ) / (1 - √γ * √(1 - s))) 0 :=
    ContinuousAt.div continuousAt_const (continuousAt_const.sub (continuousAt_const.mul
      ((Real.continuous_sqrt.continuousAt).comp (continuousAt_const.sub continuousAt_id))))
      (by simpa using h1γ)
  have hlim : Filter.Tendsto (fun s ↦ (1 - √γ) / (1 - √γ * √(1 - s))) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_self h1γ] using hcont.continuousWithinAt.tendsto
  exact hlim.congr' hev.symm

/-- Boundary asymptotic (`sec-main_results.tex` line 128): for `γ = 1`,
`normalizedRadius 1 s / (2 / √s) → 1` as `s → 0⁺`. -/
theorem tendsto_normalizedRadius_div_one :
    Filter.Tendsto (fun s ↦ normalizedRadius 1 s / (2 / √s)) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun s ↦ normalizedRadius 1 s / (2 / √s)) =ᶠ[𝓝[>] 0]
      fun s ↦ (1 + √(1 - s)) / 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hden : 1 - √(1 - s) ≠ 0 := by
      have hlt : √(1 - s) < 1 := (Real.sqrt_lt' one_pos).2 (by norm_num; linarith [hs.1])
      linarith
    have hrat : (1 - √(1 - s)) * (1 + √(1 - s)) = s := by
      calc (1 - √(1 - s)) * (1 + √(1 - s)) = 1 - (√(1 - s)) ^ 2 := by ring
        _ = s := by rw [Real.sq_sqrt (by linarith [hs.2])]; ring
    rw [normalizedRadius_def, Real.sqrt_one, one_mul]
    calc √s / (1 - √(1 - s)) / (2 / √s) = (√s * √s) / (2 * (1 - √(1 - s))) := by field_simp
      _ = ((1 - √(1 - s)) * (1 + √(1 - s))) / (2 * (1 - √(1 - s))) := by
        rw [Real.mul_self_sqrt hs.1.le, hrat]
      _ = (1 + √(1 - s)) / 2 := by field_simp
  have hcont : ContinuousAt (fun s : ℝ ↦ (1 + √(1 - s)) / 2) 0 :=
    ContinuousAt.div_const (continuousAt_const.add
      ((Real.continuous_sqrt.continuousAt).comp (continuousAt_const.sub continuousAt_id))) 2
  have hlim : Filter.Tendsto (fun s ↦ (1 + √(1 - s)) / 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using hcont.continuousWithinAt.tendsto
  exact hlim.congr' hev.symm

/-- Boundary asymptotic (`sec-main_results.tex` line 129): for `1 < γ`,
`normalizedRadius γ s / ((2 / γ) * √(1 - 1 / γ) / (s - (1 - 1 / γ))) → 1` as
`s → (1 - 1 / γ)⁺`. -/
theorem tendsto_normalizedRadius_div_of_one_lt {γ : ℝ} (hγ : 1 < γ) :
    Filter.Tendsto
      (fun s ↦ normalizedRadius γ s / ((2 / γ) * √(1 - 1 / γ) / (s - (1 - 1 / γ))))
      (𝓝[>] (1 - 1 / γ)) (𝓝 1) := by
  set s₀ : ℝ := 1 - 1 / γ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hs₀_pos : 0 < s₀ := sub_pos.2 ((div_lt_one hγ_pos).2 hγ)
  have hs₀_lt1 : s₀ < 1 := sub_lt_self 1 (div_pos zero_lt_one hγ_pos)
  have hev : (fun s ↦ normalizedRadius γ s / ((2 / γ) * √s₀ / (s - s₀))) =ᶠ[𝓝[>] s₀]
      fun s ↦ √s * (1 + √γ * √(1 - s)) / (2 * √s₀) := by
    filter_upwards [Ioo_mem_nhdsGT hs₀_lt1] with s hs
    have hden_ne := (sub_pos.2 (mul_sqrt_sub_lt_one_of_one_le hγ.le ⟨hs.1, hs.2.le⟩)).ne'
    have hrat : (1 - √γ * √(1 - s)) * (1 + √γ * √(1 - s)) = γ * (s - s₀) := by
      calc (1 - √γ * √(1 - s)) * (1 + √γ * √(1 - s))
            = 1 - (√γ) ^ 2 * (√(1 - s)) ^ 2 := by ring
        _ = 1 - γ * (1 - s) := by rw [Real.sq_sqrt hγ_pos.le, Real.sq_sqrt (by linarith [hs.2])]
        _ = γ * (s - (1 - 1 / γ)) := by field_simp; ring
    have hs_sub_ne : s - s₀ ≠ 0 := (sub_pos.2 hs.1).ne'
    have hs₀_ne : √s₀ ≠ 0 := (Real.sqrt_pos.2 hs₀_pos).ne'
    have hpos_conj : 1 + √γ * √(1 - s) ≠ 0 := by positivity
    rw [normalizedRadius_def]
    calc √s / (1 - √γ * √(1 - s)) / ((2 / γ) * √s₀ / (s - s₀))
          = (√s * (1 + √γ * √(1 - s)) * (s - s₀)) /
              (((1 - √γ * √(1 - s)) * (1 + √γ * √(1 - s))) * ((2 / γ) * √s₀)) := by field_simp
      _ = (√s * (1 + √γ * √(1 - s)) * (s - s₀)) / ((γ * (s - s₀)) * ((2 / γ) * √s₀)) := by
        rw [hrat]
      _ = √s * (1 + √γ * √(1 - s)) / (2 * √s₀) := by field_simp
  have hcont : ContinuousAt (fun s : ℝ ↦ √s * (1 + √γ * √(1 - s))) s₀ :=
    (Real.continuous_sqrt.continuousAt).mul (continuousAt_const.add (continuousAt_const.mul
      ((Real.continuous_sqrt.continuousAt).comp (continuousAt_const.sub continuousAt_id))))
  have hval : √s₀ * (1 + √γ * √(1 - s₀)) / (2 * √s₀) = 1 := by
    have hs₀_ne : √s₀ ≠ 0 := (Real.sqrt_pos.2 hs₀_pos).ne'
    rw [show 1 - s₀ = 1 / γ by dsimp only [s₀]; ring, one_div, Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hγ_pos).ne']
    field_simp; ring
  have hlim : Filter.Tendsto (fun s ↦ √s * (1 + √γ * √(1 - s)) / (2 * √s₀))
      (𝓝[>] s₀) (𝓝 1) := by simpa [hval] using hcont.continuousWithinAt.tendsto.div_const (2 * √s₀)
  exact hlim.congr' hev.symm

/-- Boundary asymptotic (`sec-main_results.tex` line 245): for `γ < 1` and `0 < κ`,
`normalizedDiameter κ γ s / (κ * s) → 1` as `s → 0⁺`. -/
theorem tendsto_normalizedDiameter_div_of_lt_one {κ γ : ℝ} (hκ : 0 < κ) (hγ1 : γ < 1) :
    Filter.Tendsto (fun s ↦ normalizedDiameter κ γ s / (κ * s)) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun s ↦ normalizedDiameter κ γ s / (κ * s)) =ᶠ[𝓝[>] 0]
      fun s ↦ 1 + √(κ * γ) * (√s / (1 - √γ * √(1 - s))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hκ0 : κ ≠ 0 := hκ.ne'; have hs0 : s ≠ 0 := hs.1.ne'
    have hden_ne := (sub_pos.2 (mul_sqrt_sub_lt_one_of_lt_one hγ1 hs.1.le)).ne'
    rw [normalizedDiameter_def, normalizedRadius_def]; field_simp
  have h1γ : 1 - √γ ≠ 0 := sub_ne_zero.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hγ1)).ne'
  have hcont : ContinuousAt (fun s : ℝ ↦ 1 + √(κ * γ) * (√s / (1 - √γ * √(1 - s)))) 0 :=
    continuousAt_const.add (continuousAt_const.mul (ContinuousAt.div
      Real.continuous_sqrt.continuousAt (continuousAt_const.sub (continuousAt_const.mul
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id))))
      (by simpa using h1γ)))
  have hlim : Filter.Tendsto (fun s ↦ 1 + √(κ * γ) * (√s / (1 - √γ * √(1 - s))))
      (𝓝[>] 0) (𝓝 1) := by simpa using hcont.continuousWithinAt.tendsto
  exact hlim.congr' hev.symm

/-- Boundary asymptotic (`sec-main_results.tex` line 246): for `γ = 1` and `0 < κ`,
`normalizedDiameter κ 1 s / (2 * κ * √κ * √s) → 1` as `s → 0⁺`. -/
theorem tendsto_normalizedDiameter_div_one {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun s ↦ normalizedDiameter κ 1 s / (2 * κ * √κ * √s)) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun s ↦ normalizedDiameter κ 1 s / (2 * κ * √κ * √s)) =ᶠ[𝓝[>] 0]
      fun s ↦ √s / (2 * √κ) + normalizedRadius 1 s / (2 / √s) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hκ0 : κ ≠ 0 := hκ.ne'; have hsk0 : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    have hs0 : √s ≠ 0 := (Real.sqrt_pos.2 hs.1).ne'
    rw [normalizedDiameter_def, mul_one]
    calc κ * s * (1 + √κ * normalizedRadius 1 s) / (2 * κ * √κ * √s)
        = κ * (√s * √s) * (1 + √κ * normalizedRadius 1 s) / (2 * κ * √κ * √s) := by
          rw [Real.mul_self_sqrt hs.1.le]
      _ = √s / (2 * √κ) + normalizedRadius 1 s / (2 / √s) := by field_simp
  have hcont : ContinuousAt (fun s : ℝ ↦ √s / (2 * √κ)) 0 :=
    Real.continuous_sqrt.continuousAt.div_const _
  have h0 : Filter.Tendsto (fun s : ℝ ↦ √s / (2 * √κ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hcont.continuousWithinAt.tendsto
  have hlim : Filter.Tendsto (fun s ↦ √s / (2 * √κ) + normalizedRadius 1 s / (2 / √s))
      (𝓝[>] 0) (𝓝 1) := by simpa using h0.add tendsto_normalizedRadius_div_one
  exact hlim.congr' hev.symm

/-- Boundary asymptotic (`sec-main_results.tex` line 247): for `1 < γ` and `0 < κ`,
`normalizedDiameter κ γ s / ((2 / √γ) * (κ * s₀) * √(κ * s₀) / (s - s₀)) → 1`
as `s → s₀⁺` where `s₀ = 1 - 1 / γ`. -/
theorem tendsto_normalizedDiameter_div_of_one_lt {κ γ : ℝ} (hκ : 0 < κ) (hγ : 1 < γ) :
    Filter.Tendsto (fun s ↦ normalizedDiameter κ γ s /
      ((2 / √γ) * (κ * (1 - 1 / γ)) * √(κ * (1 - 1 / γ)) / (s - (1 - 1 / γ))))
      (𝓝[>] (1 - 1 / γ)) (𝓝 1) := by
  set s₀ : ℝ := 1 - 1 / γ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hs₀_pos : 0 < s₀ := sub_pos.2 ((div_lt_one hγ_pos).2 hγ)
  have hs₀_lt1 : s₀ < 1 := sub_lt_self 1 (div_pos zero_lt_one hγ_pos)
  have hev : (fun s ↦ normalizedDiameter κ γ s /
      ((2 / √γ) * (κ * s₀) * √(κ * s₀) / (s - s₀))) =ᶠ[𝓝[>] s₀] fun s ↦
      s * (s - s₀) / (2 / √γ * s₀ * √(κ * s₀)) +
        (s / s₀) * (normalizedRadius γ s / ((2 / γ) * √s₀ / (s - s₀))) := by
    filter_upwards [Ioo_mem_nhdsGT hs₀_lt1] with s hs
    have hsub : s - s₀ ≠ 0 := (sub_pos.2 hs.1).ne'; have hκ0 : κ ≠ 0 := hκ.ne'
    have hs₀0 : s₀ ≠ 0 := hs₀_pos.ne'; have hγ0 : γ ≠ 0 := hγ_pos.ne'
    have hsq_γ : √γ ≠ 0 := (Real.sqrt_pos.2 hγ_pos).ne'
    have hsq_s0 : √s₀ ≠ 0 := (Real.sqrt_pos.2 hs₀_pos).ne'
    have hsq_ks0 : √(κ * s₀) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hκ hs₀_pos)).ne'
    rw [normalizedDiameter_def, Real.sqrt_mul hκ.le, Real.sqrt_mul hκ.le]
    field_simp
    calc s * √γ * (1 + √κ * √γ * normalizedRadius γ s)
        = s * √γ + s * normalizedRadius γ s * (√κ * (√γ * √γ)) := by ring
      _ = s * √γ + s * normalizedRadius γ s * (√κ * γ) := by rw [Real.mul_self_sqrt hγ_pos.le]
      _ = _ := by ring
  have hc1 : ContinuousAt (fun s : ℝ ↦ s * (s - s₀) / (2 / √γ * s₀ * √(κ * s₀))) s₀ :=
    (continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).div_const _
  have h1 : Filter.Tendsto (fun s ↦ s * (s - s₀) / (2 / √γ * s₀ * √(κ * s₀)))
      (𝓝[>] s₀) (𝓝 0) := by simpa using hc1.continuousWithinAt.tendsto
  have hc2 : ContinuousAt (fun s : ℝ ↦ s / s₀) s₀ := continuousAt_id.div_const s₀
  have h2 : Filter.Tendsto (fun s ↦ s / s₀) (𝓝[>] s₀) (𝓝 1) := by
    simpa [div_self hs₀_pos.ne'] using hc2.continuousWithinAt.tendsto
  have hlim := h1.add (h2.mul (tendsto_normalizedRadius_div_of_one_lt hγ))
  rw [zero_add, one_mul] at hlim
  exact hlim.congr' hev.symm

end FunctionAnalysis

end Papers.arxiv_2305_10810

end
