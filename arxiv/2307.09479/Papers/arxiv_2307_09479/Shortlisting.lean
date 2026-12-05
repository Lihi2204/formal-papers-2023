module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipankar Das, "A Model of Competitive
   Assortment Planning Algorithm", arXiv:2307.09479 (v1), https://arxiv.org/abs/2307.09479.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Papers.arxiv_2307_09479.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Two-Stage Review-Count Shortlisting, Ranking Orders, and Iterative Stage 2 Selection

This module formalizes Definitions 1 and 2, the Stage 1 and Stage 2 review-count thresholds and
shortlists, constructive sorting existence of `IsStageOneRanked` and `IsStageTwoRanked`, and the
general iterative Stage 2 peeling/ranking algorithm from Section 2 and Section 3.2.1 of
Dipankar Das, *A Model of Competitive Assortment Planning Algorithm* (`arXiv:2307.09479v1`), under
standard Lean axioms.

## Main declarations

* `stageOneShortlist_nonempty`, `stageTwoShortlist_nonempty`,
  `stageTwoShortlist_stageOneShortlist_nonempty`: weighted-average threshold bounds and
  nonemptiness guarantees across the two-stage funnel $S_2 \subseteq S_1 \subseteq S$.
* `IsStageOneRanked`, `IsStageTwoRanked`, `exists_isStageOneRanked`, `exists_isStageTwoRanked`:
  exact shortlist coverage, no-duplicate, and descending ranking properties, together with
  constructive existence via `List.insertionSort` without extra tie-breaking assumptions.
* `iterativeStageTwoSelect`: general iterative Stage 2 peeling algorithm from Section 2,
  terminating by decreasing candidate pool cardinality with proofs of duplicate-freedom, exact
  pool coverage under positive prices, and singleton-step unfolding.

## Source correspondence

* Section 2 (`manuscript.tex:72`): `iterativeStageTwoSelect`,
  `iterativeStageTwoSelect_singleton_shortlist`.
* Section 3.2.1, Definitions 1 & 2 (`manuscript.tex:162–169`): `stageOneThreshold`,
  `stageTwoThreshold`, `stageOneShortlist_nonempty`, `stageTwoShortlist_nonempty`.
* Section 3.2.1, Stage 1 & Stage 2 rules (`manuscript.tex:172–191`):
  `IsStageOneRanked`, `IsStageTwoRanked`, `exists_isStageOneRanked`, `exists_isStageTwoRanked`.

## Formalization Notes

* In Definition 2 (`manuscript.tex:167–168`), the prose sentence writes $\tilde{n}$ immediately
  before the Stage 2 formula $\breve{n} = (\sum_{k} p_k n_k) / (\sum_k p_k)$.
* In Stage 2 (`\label{7}`, `manuscript.tex:187`), the tie-breaking subscript writes
  $\lambda_{(j,n,t \mid n_t \geq \tilde{n})} \geq \lambda_{(j+1,n,t \mid n_t \geq \breve{n})}$,
  where $\tilde{n}$ on the left-hand term is a typographical slip for $\breve{n}$.
-/

public section

namespace Papers.arxiv_2307_09479

section ThresholdProperties

variable {ι : Type*}

theorem stageOneShortlist_subset (S : Finset ι) (qBar : ι → ℝ) (n : ι → ℕ) :
    stageOneShortlist S qBar n ⊆ S := by
  intro k hk
  exact (mem_stageOneShortlist.mp hk).1

theorem stageTwoShortlist_subset (S : Finset ι) (p : ι → ℝ) (n : ι → ℕ) :
    stageTwoShortlist S p n ⊆ S := by
  intro k hk
  exact (mem_stageTwoShortlist.mp hk).1

/-- Any product $k_{\min} \in S$ with the minimum review count in $S$ has review count at most
the Stage 1 weighted average threshold $\tilde{n}$. -/
theorem le_stageOneThreshold_of_forall_le {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ}
    (hq_nonneg : ∀ k ∈ S, 0 ≤ qBar k) (hq_sum : 0 < ∑ k ∈ S, qBar k)
    {kMin : ι} (hmin : ∀ k ∈ S, n kMin ≤ n k) :
    (n kMin : ℝ) ≤ stageOneThreshold S qBar n := by
  rw [stageOneThreshold_def, le_div_iff₀ hq_sum, mul_comm (n kMin : ℝ), Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmin k hk)) (hq_nonneg k hk)

/-- Any product $k_{\max} \in S$ with the maximum review count in $S$ has review count at least
the Stage 1 weighted average threshold $\tilde{n}$. -/
theorem stageOneThreshold_le_of_forall_le {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ}
    (hq_nonneg : ∀ k ∈ S, 0 ≤ qBar k) (hq_sum : 0 < ∑ k ∈ S, qBar k)
    {kMax : ι} (hmax : ∀ k ∈ S, n k ≤ n kMax) :
    stageOneThreshold S qBar n ≤ (n kMax : ℝ) := by
  rw [stageOneThreshold_def, div_le_iff₀ hq_sum, mul_comm (n kMax : ℝ), Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmax k hk)) (hq_nonneg k hk)

/-- The Stage 1 shortlist is guaranteed to be nonempty whenever $S$ is nonempty and quality
ratings are non-negative with positive total weight. -/
theorem stageOneShortlist_nonempty {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ}
    (hS : S.Nonempty) (hq_nonneg : ∀ k ∈ S, 0 ≤ qBar k) (hq_sum : 0 < ∑ k ∈ S, qBar k) :
    (stageOneShortlist S qBar n).Nonempty := by
  obtain ⟨kMax, hkMaxS, hmax⟩ := Finset.exists_max_image S n hS
  exact ⟨kMax, mem_stageOneShortlist.mpr
    ⟨hkMaxS, stageOneThreshold_le_of_forall_le hq_nonneg hq_sum hmax⟩⟩

/-- Equal-access invariance for Stage 1 shortlisting: two products in $S$ with the same review
count have identical Stage 1 admission status. -/
theorem mem_stageOneShortlist_congr {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ}
    {k₁ k₂ : ι} (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) (hn : n k₁ = n k₂) :
    k₁ ∈ stageOneShortlist S qBar n ↔ k₂ ∈ stageOneShortlist S qBar n := by
  simp [hk₁, hk₂, hn]

/-- Equal-access invariance for Stage 2 shortlisting: two products in $S$ with the same review
count have identical Stage 2 admission status. -/
theorem mem_stageTwoShortlist_congr {S : Finset ι} {p : ι → ℝ} {n : ι → ℕ}
    {k₁ k₂ : ι} (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) (hn : n k₁ = n k₂) :
    k₁ ∈ stageTwoShortlist S p n ↔ k₂ ∈ stageTwoShortlist S p n := by
  simp [hk₁, hk₂, hn]

/-- When all products in $S$ have identical review count $c$, $\tilde{n}(S) = c$. -/
theorem stageOneThreshold_eq_of_const {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ} {c : ℕ}
    (hc : ∀ k ∈ S, n k = c) (hq_sum : ∑ k ∈ S, qBar k ≠ 0) :
    stageOneThreshold S qBar n = (c : ℝ) := by
  rw [stageOneThreshold_def]
  have hnum : ∑ k ∈ S, qBar k * (n k : ℝ) = (∑ k ∈ S, qBar k) * (c : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hc k hk]
  rw [hnum, mul_div_cancel_left₀ _ hq_sum]

/-- When all products in $S$ have identical review count $c$, $\breve{n}(S) = c$. -/
theorem stageTwoThreshold_eq_of_const {S : Finset ι} {p : ι → ℝ} {n : ι → ℕ} {c : ℕ}
    (hc : ∀ k ∈ S, n k = c) (hp_sum : ∑ k ∈ S, p k ≠ 0) :
    stageTwoThreshold S p n = (c : ℝ) := by
  rw [stageTwoThreshold_def, ← stageOneThreshold_def]
  exact stageOneThreshold_eq_of_const hc hp_sum

@[simp]
theorem stageOneThreshold_singleton (a : ι) {qBar : ι → ℝ} (hq : qBar a ≠ 0) (n : ι → ℕ) :
    stageOneThreshold {a} qBar n = (n a : ℝ) := by
  rw [stageOneThreshold_def, Finset.sum_singleton, Finset.sum_singleton,
    mul_div_cancel_left₀ _ hq]

@[simp]
theorem stageTwoThreshold_singleton (a : ι) {p : ι → ℝ} (hp : p a ≠ 0) (n : ι → ℕ) :
    stageTwoThreshold {a} p n = (n a : ℝ) := by
  rw [stageTwoThreshold_def, ← stageOneThreshold_def]
  exact stageOneThreshold_singleton a hp n

@[simp]
theorem stageTwoShortlist_singleton (a : ι) {p : ι → ℝ} (hp : p a ≠ 0) (n : ι → ℕ) :
    stageTwoShortlist {a} p n = {a} := by
  ext k
  simp only [mem_stageTwoShortlist, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, stageTwoThreshold_singleton a hp n]⟩⟩

theorem le_stageTwoThreshold_of_forall_le {S : Finset ι} {p : ι → ℝ} {n : ι → ℕ}
    (hp_nonneg : ∀ k ∈ S, 0 ≤ p k) (hp_sum : 0 < ∑ k ∈ S, p k)
    {kMin : ι} (hmin : ∀ k ∈ S, n kMin ≤ n k) :
    (n kMin : ℝ) ≤ stageTwoThreshold S p n := by
  rw [stageTwoThreshold_def, ← stageOneThreshold_def]
  exact le_stageOneThreshold_of_forall_le hp_nonneg hp_sum hmin

theorem stageTwoThreshold_le_of_forall_le {S : Finset ι} {p : ι → ℝ} {n : ι → ℕ}
    (hp_nonneg : ∀ k ∈ S, 0 ≤ p k) (hp_sum : 0 < ∑ k ∈ S, p k)
    {kMax : ι} (hmax : ∀ k ∈ S, n k ≤ n kMax) :
    stageTwoThreshold S p n ≤ (n kMax : ℝ) := by
  rw [stageTwoThreshold_def, ← stageOneThreshold_def]
  exact stageOneThreshold_le_of_forall_le hp_nonneg hp_sum hmax

/-- The Stage 2 shortlist is nonempty whenever $S$ is nonempty and prices are non-negative with
positive sum. -/
theorem stageTwoShortlist_nonempty {S : Finset ι} {p : ι → ℝ} {n : ι → ℕ}
    (hS : S.Nonempty) (hp_nonneg : ∀ k ∈ S, 0 ≤ p k) (hp_sum : 0 < ∑ k ∈ S, p k) :
    (stageTwoShortlist S p n).Nonempty := by
  obtain ⟨kMax, hkMaxS, hmax⟩ := Finset.exists_max_image S n hS
  exact ⟨kMax, mem_stageTwoShortlist.mpr
    ⟨hkMaxS, stageTwoThreshold_le_of_forall_le hp_nonneg hp_sum hmax⟩⟩

/-- Two-stage sequential shortlisting $S_2 = \mathrm{stageTwoShortlist}(S_1)$ with
$S_1 = \mathrm{stageOneShortlist}(S)$ preserves nonemptiness under positive prices and non-negative
ratings with positive total weight. -/
theorem stageTwoShortlist_stageOneShortlist_nonempty {S : Finset ι} {qBar p : ι → ℝ} {n : ι → ℕ}
    (hS : S.Nonempty) (hq_nonneg : ∀ k ∈ S, 0 ≤ qBar k) (hq_sum : 0 < ∑ k ∈ S, qBar k)
    (hp_pos : ∀ k ∈ S, 0 < p k) :
    (stageTwoShortlist (stageOneShortlist S qBar n) p n).Nonempty := by
  have hS₁ : (stageOneShortlist S qBar n).Nonempty :=
    stageOneShortlist_nonempty hS hq_nonneg hq_sum
  have hsub : stageOneShortlist S qBar n ⊆ S := stageOneShortlist_subset S qBar n
  have hp_nonneg : ∀ k ∈ stageOneShortlist S qBar n, 0 ≤ p k :=
    fun k hk ↦ (hp_pos k (hsub hk)).le
  have hp_sum : 0 < ∑ k ∈ stageOneShortlist S qBar n, p k :=
    Finset.sum_pos (fun k hk ↦ hp_pos k (hsub hk)) hS₁
  exact stageTwoShortlist_nonempty hS₁ hp_nonneg hp_sum

end ThresholdProperties

section CatalogShortlists

variable {K : ℕ}

theorem ProductCatalog.stageOneShortlist_subset
    (C : ProductCatalog K) (S : Finset (Fin K)) :
    C.stageOneShortlist S ⊆ S := by
  rw [ProductCatalog.stageOneShortlist_def]
  exact Papers.arxiv_2307_09479.stageOneShortlist_subset S C.avgRating C.reviewCount

theorem ProductCatalog.stageTwoShortlist_subset
    (C : ProductCatalog K) (S : Finset (Fin K)) :
    C.stageTwoShortlist S ⊆ S := by
  rw [ProductCatalog.stageTwoShortlist_def]
  exact Papers.arxiv_2307_09479.stageTwoShortlist_subset S C.price C.reviewCount

theorem ProductCatalog.MeetsTwoStageThresholds.stageOneThreshold_le
    {C : ProductCatalog K} {S₀ S₁ : Finset (Fin K)} {k : Fin K}
    (h : C.MeetsTwoStageThresholds S₀ S₁ k) :
    C.stageOneThreshold S₀ ≤ (C.reviewCount k : ℝ) :=
  ((C.meetsTwoStageThresholds_iff.mp h).1).2

theorem ProductCatalog.MeetsTwoStageThresholds.stageTwoThreshold_le
    {C : ProductCatalog K} {S₀ S₁ : Finset (Fin K)} {k : Fin K}
    (h : C.MeetsTwoStageThresholds S₀ S₁ k) :
    C.stageTwoThreshold S₁ ≤ (C.reviewCount k : ℝ) :=
  ((C.meetsTwoStageThresholds_iff.mp h).2).2

end CatalogShortlists

/-! ### Stage 1 and Stage 2 Ranking APIs and Constructive Existence -/

section RankingOrders

variable {ι : Type*}

theorem IsStageOneRanked.mem_shortlist_iff {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ}
    {L : List ι} (hL : IsStageOneRanked S qBar n L) (k : ι) :
    k ∈ L ↔ k ∈ stageOneShortlist S qBar n :=
  ((isStageOneRanked_def S qBar n L).mp hL).1 k

theorem IsStageOneRanked.mem_shortlist {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageOneRanked S qBar n L) {k : ι} (hk : k ∈ L) :
    k ∈ stageOneShortlist S qBar n :=
  (hL.mem_shortlist_iff k).mp hk

theorem IsStageOneRanked.mem_finset {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageOneRanked S qBar n L) {k : ι} (hk : k ∈ L) :
    k ∈ S :=
  (mem_stageOneShortlist.mp (hL.mem_shortlist hk)).1

theorem IsStageOneRanked.threshold_le_reviewCount {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ}
    {L : List ι} (hL : IsStageOneRanked S qBar n L) {k : ι} (hk : k ∈ L) :
    stageOneThreshold S qBar n ≤ (n k : ℝ) :=
  (mem_stageOneShortlist.mp (hL.mem_shortlist hk)).2

theorem IsStageOneRanked.nodup {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageOneRanked S qBar n L) : L.Nodup :=
  ((isStageOneRanked_def S qBar n L).mp hL).2.1

theorem IsStageOneRanked.pairwise {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageOneRanked S qBar n L) : L.Pairwise (fun a b ↦ qBar b ≤ qBar a) :=
  ((isStageOneRanked_def S qBar n L).mp hL).2.2

/-- A Stage 1 ranked list contains exactly `|stageOneShortlist S qBar n|` products. -/
theorem IsStageOneRanked.length_eq_card {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ}
    {L : List ι} (hL : IsStageOneRanked S qBar n L) :
    L.length = (stageOneShortlist S qBar n).card := by
  classical
  have hfin : L.toFinset = stageOneShortlist S qBar n := by
    ext k
    simp [List.mem_toFinset, hL.mem_shortlist_iff]
  rw [← hfin, List.toFinset_card_of_nodup hL.nodup]

theorem IsStageOneRanked.qBar_ge_of_le {S : Finset ι} {qBar : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageOneRanked S qBar n L) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    qBar L[j] ≤ qBar L[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hL.pairwise i j (lt_of_lt_of_le hlt hj.le) hj hlt

theorem IsStageTwoRanked.mem_shortlist_iff {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ}
    {L : List ι} (hL : IsStageTwoRanked S₁ p lam n L) (k : ι) :
    k ∈ L ↔ k ∈ stageTwoShortlist S₁ p n :=
  ((isStageTwoRanked_def S₁ p lam n L).mp hL).1 k

theorem IsStageTwoRanked.mem_shortlist {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageTwoRanked S₁ p lam n L) {k : ι} (hk : k ∈ L) :
    k ∈ stageTwoShortlist S₁ p n :=
  (hL.mem_shortlist_iff k).mp hk

theorem IsStageTwoRanked.mem_stageOne {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageTwoRanked S₁ p lam n L) {k : ι} (hk : k ∈ L) :
    k ∈ S₁ :=
  (mem_stageTwoShortlist.mp (hL.mem_shortlist hk)).1

theorem IsStageTwoRanked.threshold_le_reviewCount {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ}
    {L : List ι} (hL : IsStageTwoRanked S₁ p lam n L) {k : ι} (hk : k ∈ L) :
    stageTwoThreshold S₁ p n ≤ (n k : ℝ) :=
  (mem_stageTwoShortlist.mp (hL.mem_shortlist hk)).2

theorem IsStageTwoRanked.nodup {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageTwoRanked S₁ p lam n L) : L.Nodup :=
  ((isStageTwoRanked_def S₁ p lam n L).mp hL).2.1

theorem IsStageTwoRanked.pairwise {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageTwoRanked S₁ p lam n L) :
    L.Pairwise (fun a b ↦ p b ≤ p a ∧ (p a = p b → lam b ≤ lam a)) :=
  ((isStageTwoRanked_def S₁ p lam n L).mp hL).2.2

/-- A Stage 2 ranked list contains exactly `|stageTwoShortlist S₁ p n|` products. -/
theorem IsStageTwoRanked.length_eq_card {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ}
    {L : List ι} (hL : IsStageTwoRanked S₁ p lam n L) :
    L.length = (stageTwoShortlist S₁ p n).card := by
  classical
  have hfin : L.toFinset = stageTwoShortlist S₁ p n := by
    ext k
    simp [List.mem_toFinset, hL.mem_shortlist_iff]
  rw [← hfin, List.toFinset_card_of_nodup hL.nodup]

theorem IsStageTwoRanked.price_ge_of_le {S₁ : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ} {L : List ι}
    (hL : IsStageTwoRanked S₁ p lam n L) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    p L[j] ≤ p L[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hL.pairwise i j (lt_of_lt_of_le hlt hj.le) hj hlt).1

theorem IsStageTwoRanked.demand_ge_of_price_eq_of_le {S₁ : Finset ι} {p lam : ι → ℝ}
    {n : ι → ℕ} {L : List ι} (hL : IsStageTwoRanked S₁ p lam n L) {i j : ℕ} (hij : i ≤ j)
    (hj : j < L.length) (hp : p L[i] = p L[j]) :
    lam L[j] ≤ lam L[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hL.pairwise i j (lt_of_lt_of_le hlt hj.le) hj hlt).2 hp

private def stageOneOrder (qBar : ι → ℝ) (a b : ι) : Prop :=
  qBar b ≤ qBar a

private theorem stageOneOrder_total (qBar : ι → ℝ) :
    Std.Total (stageOneOrder qBar) where
  total a b := le_total (qBar b) (qBar a)

private theorem stageOneOrder_trans (qBar : ι → ℝ) :
    IsTrans ι (stageOneOrder qBar) where
  trans _ _ _ hab hbc := le_trans hbc hab

private def stageTwoOrder (p lam : ι → ℝ) (a b : ι) : Prop :=
  p b ≤ p a ∧ (p a = p b → lam b ≤ lam a)

private theorem stageTwoOrder_total (p lam : ι → ℝ) :
    Std.Total (stageTwoOrder p lam) where
  total a b := by
    rcases lt_trichotomy (p a) (p b) with hlt | heq | hgt
    · exact Or.inr ⟨hlt.le, fun hba ↦ False.elim (hlt.ne' hba)⟩
    · rcases le_total (lam b) (lam a) with hlam | hlam
      · exact Or.inl ⟨heq.ge, fun _ ↦ hlam⟩
      · exact Or.inr ⟨heq.le, fun _ ↦ hlam⟩
    · exact Or.inl ⟨hgt.le, fun hab ↦ False.elim (hgt.ne hab.symm)⟩

private theorem stageTwoOrder_trans (p lam : ι → ℝ) :
    IsTrans ι (stageTwoOrder p lam) where
  trans a b c hab hbc := by
    refine ⟨le_trans hbc.1 hab.1, fun hac ↦ ?_⟩
    have hba : p b = p a := le_antisymm hab.1 (hac ▸ hbc.1)
    have hcb : p c = p b := le_antisymm hbc.1 (hac ▸ hab.1)
    exact le_trans (hbc.2 hcb.symm) (hab.2 hba.symm)

private noncomputable def sortStageOneList (S : Finset ι) (qBar : ι → ℝ) : List ι :=
  @List.insertionSort ι (stageOneOrder qBar) (Classical.decRel (stageOneOrder qBar)) S.toList

private noncomputable def sortStageTwoList (S : Finset ι) (p lam : ι → ℝ) : List ι :=
  @List.insertionSort ι (stageTwoOrder p lam) (Classical.decRel (stageTwoOrder p lam)) S.toList

private theorem sortStageTwoList_mem_iff (S : Finset ι) (p lam : ι → ℝ) (k : ι) :
    k ∈ sortStageTwoList S p lam ↔ k ∈ S := by
  unfold sortStageTwoList
  rw [List.mem_insertionSort, Finset.mem_toList]

private theorem sortStageTwoList_nodup (S : Finset ι) (p lam : ι → ℝ) :
    (sortStageTwoList S p lam).Nodup := by
  unfold sortStageTwoList
  exact (@List.perm_insertionSort ι (stageTwoOrder p lam)
    (Classical.decRel (stageTwoOrder p lam)) S.toList).nodup_iff.mpr S.nodup_toList

private theorem sortStageTwoList_pairwise (S : Finset ι) (p lam : ι → ℝ) :
    (sortStageTwoList S p lam).Pairwise (stageTwoOrder p lam) := by
  unfold sortStageTwoList
  exact @List.pairwise_insertionSort ι (stageTwoOrder p lam)
    (Classical.decRel (stageTwoOrder p lam)) (stageTwoOrder_total p lam)
    (stageTwoOrder_trans p lam) S.toList

/-- Constructive existence of a Stage 1 ranked list `L` covering `stageOneShortlist S qBar n` in
descending order of average review rating $\bar{q}$. -/
theorem exists_isStageOneRanked (S : Finset ι) (qBar : ι → ℝ) (n : ι → ℕ) :
    ∃ L : List ι, IsStageOneRanked S qBar n L := by
  let S₁ := stageOneShortlist S qBar n
  refine ⟨sortStageOneList S₁ qBar, ?_⟩
  rw [isStageOneRanked_def]
  unfold sortStageOneList
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rw [List.mem_insertionSort, Finset.mem_toList]
  · exact (@List.perm_insertionSort ι (stageOneOrder qBar)
      (Classical.decRel (stageOneOrder qBar)) S₁.toList).nodup_iff.mpr S₁.nodup_toList
  · exact @List.pairwise_insertionSort ι (stageOneOrder qBar)
      (Classical.decRel (stageOneOrder qBar)) (stageOneOrder_total qBar)
      (stageOneOrder_trans qBar) S₁.toList

/-- Constructive existence of a Stage 2 ranked list `L` covering `stageTwoShortlist S₁ p n` in
descending order of price $p$ with ties broken by descending $\lambda$. -/
theorem exists_isStageTwoRanked (S₁ : Finset ι) (p lam : ι → ℝ) (n : ι → ℕ) :
    ∃ L : List ι, IsStageTwoRanked S₁ p lam n L := by
  let S₂ := stageTwoShortlist S₁ p n
  refine ⟨sortStageTwoList S₂ p lam, ?_⟩
  rw [isStageTwoRanked_def]
  exact ⟨fun k ↦ sortStageTwoList_mem_iff S₂ p lam k,
    sortStageTwoList_nodup S₂ p lam,
    sortStageTwoList_pairwise S₂ p lam⟩

/-! ### General Iterative Stage 2 Selection Algorithm (Section 2) -/

private theorem list_eq_singleton_of_nodup {a : ι} {l : List ι}
    (hl : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x = a) : l = [a] := by
  cases l with
  | nil =>
    exact False.elim (by simpa using (hmem a).mpr rfl)
  | cons x tl =>
    have hx : x = a := (hmem x).mp List.mem_cons_self
    subst hx
    cases tl with
    | nil => rfl
    | cons y rest =>
      have hy : y = x := (hmem y).mp (List.mem_cons_of_mem x List.mem_cons_self)
      subst hy
      exact False.elim ((List.nodup_cons.mp hl).1 List.mem_cons_self)

section IterativeStageTwo

variable [DecidableEq ι]

/-- General iterative Stage 2 peeling/ranking algorithm from Section 2 (`manuscript.tex:72`):
starting from candidate pool `R`, compute the Stage 2 shortlist `B = stageTwoShortlist R p n`,
emit `B` ordered in descending `(p, λ)` order, remove `B` from `R`, and repeat on `R \ B` until
termination. -/
noncomputable def iterativeStageTwoSelect
    (R : Finset ι) (p lam : ι → ℝ) (n : ι → ℕ) : List ι :=
  let B := stageTwoShortlist R p n
  if _h : B.Nonempty then
    sortStageTwoList B p lam ++ iterativeStageTwoSelect (R \ B) p lam n
  else
    []
termination_by R.card
decreasing_by
  have hsub : B ⊆ R := stageTwoShortlist_subset R p n
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩)
  obtain ⟨x, hx⟩ := ‹B.Nonempty›
  have hxR : x ∈ R := hsub hx
  rw [← heq] at hxR
  exact (Finset.mem_sdiff.mp hxR).2 hx

/-- On an empty candidate pool, `iterativeStageTwoSelect` returns the empty list. -/
@[simp]
theorem iterativeStageTwoSelect_empty (p lam : ι → ℝ) (n : ι → ℕ) :
    iterativeStageTwoSelect (∅ : Finset ι) p lam n = [] := by
  unfold iterativeStageTwoSelect
  dsimp only
  have hsub : stageTwoShortlist (∅ : Finset ι) p n ⊆ ∅ :=
    stageTwoShortlist_subset ∅ p n
  have hnot : ¬ (stageTwoShortlist (∅ : Finset ι) p n).Nonempty := by
    rintro ⟨x, hx⟩
    exact Finset.notMem_empty x (hsub hx)
  simp [hnot]

private theorem iterativeStageTwoSelect_step_aux {R : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ}
    (hB : (stageTwoShortlist R p n).Nonempty) :
    iterativeStageTwoSelect R p lam n =
      sortStageTwoList (stageTwoShortlist R p n) p lam ++
        iterativeStageTwoSelect (R \ stageTwoShortlist R p n) p lam n := by
  conv_lhs => unfold iterativeStageTwoSelect
  simp [hB]

/-- Unfolding step for `iterativeStageTwoSelect` when the current Stage 2 shortlist is nonempty:
produces a Stage 2 ranked prefix `head` covering `stageTwoShortlist R p n` followed by recursion
on `R \ stageTwoShortlist R p n`. -/
theorem iterativeStageTwoSelect_step {R : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ}
    (hB : (stageTwoShortlist R p n).Nonempty) :
    ∃ head : List ι,
      IsStageTwoRanked R p lam n head ∧
      iterativeStageTwoSelect R p lam n =
        head ++ iterativeStageTwoSelect (R \ stageTwoShortlist R p n) p lam n := by
  refine ⟨sortStageTwoList (stageTwoShortlist R p n) p lam, ?_,
    iterativeStageTwoSelect_step_aux hB⟩
  rw [isStageTwoRanked_def]
  exact ⟨fun k ↦ sortStageTwoList_mem_iff _ p lam k,
    sortStageTwoList_nodup _ p lam,
    sortStageTwoList_pairwise _ p lam⟩

private theorem card_sdiff_stageTwoShortlist_lt
    {R : Finset ι} {p : ι → ℝ} {n : ι → ℕ} (hB : (stageTwoShortlist R p n).Nonempty) :
    (R \ stageTwoShortlist R p n).card < R.card := by
  have hsub : stageTwoShortlist R p n ⊆ R := stageTwoShortlist_subset R p n
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩)
  obtain ⟨x, hx⟩ := hB
  have hxR : x ∈ R := hsub hx
  rw [← heq] at hxR
  exact (Finset.mem_sdiff.mp hxR).2 hx

/-- Every element emitted by `iterativeStageTwoSelect R p lam n` belongs to `R`. -/
theorem mem_iterativeStageTwoSelect_subset (R : Finset ι) (p lam : ι → ℝ) (n : ι → ℕ) :
    ∀ k ∈ iterativeStageTwoSelect R p lam n, k ∈ R := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    intro k hk
    by_cases hB : (stageTwoShortlist R p n).Nonempty
    · rw [iterativeStageTwoSelect_step_aux hB, List.mem_append] at hk
      rcases hk with hkB | hkRest
      · rw [sortStageTwoList_mem_iff] at hkB
        exact stageTwoShortlist_subset R p n hkB
      · have hlt := card_sdiff_stageTwoShortlist_lt hB
        have hmem := ih (R \ stageTwoShortlist R p n).card (hcard ▸ hlt) _ rfl k hkRest
        exact (Finset.mem_sdiff.mp hmem).1
    · conv_lhs at hk => unfold iterativeStageTwoSelect
      simp [hB] at hk

/-- `iterativeStageTwoSelect R p lam n` never outputs duplicate products. -/
theorem iterativeStageTwoSelect_nodup (R : Finset ι) (p lam : ι → ℝ) (n : ι → ℕ) :
    (iterativeStageTwoSelect R p lam n).Nodup := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hB : (stageTwoShortlist R p n).Nonempty
    · rw [iterativeStageTwoSelect_step_aux hB, List.nodup_append]
      have hlt := card_sdiff_stageTwoShortlist_lt hB
      refine ⟨sortStageTwoList_nodup _ p lam,
        ih (R \ stageTwoShortlist R p n).card (hcard ▸ hlt) _ rfl, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [sortStageTwoList_mem_iff] at ha
      have haSdiff := mem_iterativeStageTwoSelect_subset _ p lam n a hb
      exact (Finset.mem_sdiff.mp haSdiff).2 ha
    · unfold iterativeStageTwoSelect
      simp [hB]

/-- Under strictly positive prices on `R`, `iterativeStageTwoSelect R p lam n` selects every product
in `R` without omission. -/
theorem mem_iterativeStageTwoSelect_iff (R : Finset ι) (p lam : ι → ℝ) (n : ι → ℕ)
    (hp : ∀ k ∈ R, 0 < p k) (k : ι) :
    k ∈ iterativeStageTwoSelect R p lam n ↔ k ∈ R := by
  constructor
  · exact fun hk ↦ mem_iterativeStageTwoSelect_subset R p lam n k hk
  · induction hcard : R.card using Nat.strong_induction_on generalizing R with
    | ind m ih =>
      intro hkR
      have hR_ne : R.Nonempty := ⟨k, hkR⟩
      have hB : (stageTwoShortlist R p n).Nonempty :=
        stageTwoShortlist_nonempty hR_ne (fun x hx ↦ (hp x hx).le) (Finset.sum_pos hp hR_ne)
      rw [iterativeStageTwoSelect_step_aux hB, List.mem_append, sortStageTwoList_mem_iff]
      by_cases hkB : k ∈ stageTwoShortlist R p n
      · exact Or.inl hkB
      · have hlt := card_sdiff_stageTwoShortlist_lt hB
        refine Or.inr (ih (R \ stageTwoShortlist R p n).card (hcard ▸ hlt) _ ?_ rfl ?_)
        · intro x hx
          exact hp x (Finset.mem_sdiff.mp hx).1
        · exact Finset.mem_sdiff.mpr ⟨hkR, hkB⟩

/-- When a Stage 2 round selects a unique product `a`, `iterativeStageTwoSelect` places `a` first
and recurses on `R \ {a}`. -/
theorem iterativeStageTwoSelect_singleton_shortlist
    {R : Finset ι} {p lam : ι → ℝ} {n : ι → ℕ} {a : ι}
    (ha : stageTwoShortlist R p n = {a}) :
    iterativeStageTwoSelect R p lam n =
      a :: iterativeStageTwoSelect (R \ {a}) p lam n := by
  have hB : (stageTwoShortlist R p n).Nonempty := by rw [ha]; exact Finset.singleton_nonempty a
  rw [iterativeStageTwoSelect_step_aux hB, ha]
  have hsort : sortStageTwoList ({a} : Finset ι) p lam = [a] := by
    refine list_eq_singleton_of_nodup (sortStageTwoList_nodup {a} p lam) fun x ↦ ?_
    rw [sortStageTwoList_mem_iff, Finset.mem_singleton]
  rw [hsort, List.singleton_append]

end IterativeStageTwo

end RankingOrders

end Papers.arxiv_2307_09479
