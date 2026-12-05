module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Nkongolo, "Fuzzy Feature Selection
   with Key-based Cryptographic Transformations", arXiv:2306.09583v1,
   https://arxiv.org/abs/2306.09583v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2306_09583.Membership
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Fuzzy Networks, Top-k Selection, Lemma 1, Theorem 2, and Complexity

Formalizes Algorithms 1–3, canonical top-$k$ feature selection built on Mathlib's `Tuple.sortDesc`,
the Dynamic Fuzzy Network (DFN) architecture, Lemma 1 (Relevance Function Property), Theorem 2
(Dynamic Fuzzy Network Algorithm), and the asymptotic complexity bounds $O(f \cdot n + g)$ and
best-case $O(f + g)$ (bridged to `Mathlib`'s `Asymptotics.IsBigO` and `CslibFrontier`'s
`Cslib.CostIsBigO`, including concrete instantiations on `DynamicFuzzyNetwork.executionCost`) from
Mike Nkongolo, *Fuzzy Feature Selection with Key-based Cryptographic Transformations*
(`arXiv:2306.09583v1`, Algorithms 1–3, Complexity Analysis, Lemma 1, and Theorem 2).

## Main definitions

* `Papers.arxiv_2306_09583.selectAboveThreshold` and `selectAboveThresholdLoop`: Algorithm 1
  threshold-based fuzzy feature selection and its imperative loop realization.
* `Papers.arxiv_2306_09583.topK`: canonical top-$k$ feature selector via `Tuple.sortDesc`.
* `Papers.arxiv_2306_09583.DynamicFuzzyNetwork`: $L$-layer, $n$-feature, $N$-fuzzy-set dynamic
  fuzzy network with fuzzification, hidden/output propagation, relevance scoring, top-$k$ selection,
  dynamic node/membership update operations, and layer-size-linked `executionCost`.
* `Papers.arxiv_2306_09583.sampleDFN` and `sampleDataset`: concrete 4-layer, 3-feature,
  3-fuzzy-set non-degenerate intended-domain witness.

## Main results

* `selectAboveThresholdLoop_eq`: exact equivalence of Algorithm 1's imperative loop and filter.
* `card_topK`, `topK_ge_of_mem_of_not_mem`, `sum_le_sum_topK`, `topK_comp_strictMono`: cardinality,
  dominance, total-relevance optimality, and strict-monotonicity invariance of `topK`.
* `lemma_1_relevance_property`, `lemma_1_additive_relevance`, `lemma_1_centroid_defuzz`, and
  `lemma_1_monotone_not_strict`: Lemma 1 (general, additive-vector, and 3-set centroid forms) plus
  sharpness counterexample showing non-strict monotonicity alone is insufficient.
* `theorem_2_dfn_algorithm`, `theorem_2_respects_lemma_1`, `theorem_2_dynamic_updates`: Theorem 2
  correctness, optimality, Lemma 1 compatibility, and dynamic update preservation.
* `dfn_overall_complexity_isBigO`, `dfn_best_case_complexity_isBigO`, `dfn_costIsBigO_linear`,
  `dfn_costIsBigO_multivariate`, `dfn_network_executionCost_isBigO`,
  `dfn_network_best_case_executionCost_isBigO`, and `dfn_network_costIsBigO`: $O(f \cdot n + g)$
  and best-case $O(f + g)$ bounds, both in general form and instantiated on
  `DynamicFuzzyNetwork.executionCost`.
* `dfn_nonvacuity_witness`: joint non-degenerate witness inhabiting all Lemma 1 and Theorem 2
  hypotheses simultaneously.
-/

public section

namespace Papers.arxiv_2306_09583

open Asymptotics

/-! ### Algorithm 1: Threshold-Based Dynamic Fuzzy Feature Selection -/

/-- Declarative threshold-based fuzzy feature selection (`arXiv:2306.09583v1`, Algorithm 1):
selects every feature `i : Fin n` whose relevance score `R i` meets the high-relevance threshold
`τ`. -/
noncomputable def selectAboveThreshold {n : ℕ} (R : Fin n → ℝ) (τ : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ τ ≤ R i

/-- Imperative loop realization of Algorithm 1 (`arXiv:2306.09583v1`), starting from `∅` and
iterating `i` from `0` to `n - 1`, inserting `i` whenever `τ ≤ R i`. -/
noncomputable def selectAboveThresholdLoop {n : ℕ} (R : Fin n → ℝ) (τ : ℝ) : Finset (Fin n) := by
  classical
  exact (List.finRange n).foldl (fun F i ↦ if τ ≤ R i then insert i F else F) ∅

/-- Membership characterization of `selectAboveThreshold`. -/
theorem mem_selectAboveThreshold_iff {n : ℕ} (R : Fin n → ℝ) (τ : ℝ) (i : Fin n) :
    i ∈ selectAboveThreshold R τ ↔ τ ≤ R i := by
  classical
  unfold selectAboveThreshold
  simp

private theorem foldl_select_eq {n : ℕ} (R : Fin n → ℝ) (τ : ℝ) [DecidablePred fun i ↦ τ ≤ R i]
    (l : List (Fin n)) (acc : Finset (Fin n)) :
    l.foldl (fun F i ↦ if τ ≤ R i then insert i F else F) acc =
      acc ∪ l.toFinset.filter (fun i ↦ τ ≤ R i) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [ih]
    by_cases h : τ ≤ R a
    · simp only [h, ↓reduceIte]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ((rfl | hx) | ⟨hx, hrx⟩)
        · exact Or.inr ⟨Or.inl rfl, h⟩
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hrx⟩
      · rintro (hx | ⟨rfl | hx, hrx⟩)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hx, hrx⟩
    · simp only [h, ↓reduceIte]
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (hx | ⟨hx, hrx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hrx⟩
      · rintro (hx | ⟨rfl | hx, hrx⟩)
        · exact Or.inl hx
        · exact absurd hrx h
        · exact Or.inr ⟨hx, hrx⟩

/-- The imperative loop of Algorithm 1 (`arXiv:2306.09583v1`) produces the exact threshold filter
`selectAboveThreshold R τ`. -/
theorem selectAboveThresholdLoop_eq {n : ℕ} (R : Fin n → ℝ) (τ : ℝ) :
    selectAboveThresholdLoop R τ = selectAboveThreshold R τ := by
  classical
  unfold selectAboveThresholdLoop selectAboveThreshold
  convert foldl_select_eq R τ (List.finRange n) ∅ using 1
  ext x
  simp

/-- Raising the high-relevance threshold shrinks the selected feature set (antitonicity in `τ`). -/
theorem selectAboveThreshold_anti_threshold {n : ℕ} (R : Fin n → ℝ) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    selectAboveThreshold R τ₂ ⊆ selectAboveThreshold R τ₁ := by
  intro i hi
  rw [mem_selectAboveThreshold_iff] at hi ⊢
  exact h.trans hi

/-- Upward closure of Algorithm 1: any feature with relevance at least that of a selected feature
is also selected. -/
theorem selectAboveThreshold_upward_closed {n : ℕ} {R : Fin n → ℝ} {τ : ℝ} {i j : Fin n}
    (hj : j ∈ selectAboveThreshold R τ) (hle : R j ≤ R i) :
    i ∈ selectAboveThreshold R τ := by
  rw [mem_selectAboveThreshold_iff] at hj ⊢
  exact hj.trans hle

/-! ### Canonical Top-k Feature Selection (Algorithms 2–3) -/

/-- Canonical top-$k$ feature selection $\mathrm{TopK}(\mathbf{R}, k)$ (`arXiv:2306.09583v1`,
Algorithms 2–3), sorting features in descending relevance order via Mathlib's `Tuple.sortDesc`
(breaking ties stably by ascending feature index) and selecting the first `min k n` features. -/
def topK {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k).image (Tuple.sortDesc R)

/-- Rank characterization of `topK`: feature `i` is selected iff its descending rank
`(Tuple.sortDesc R).symm i` is strictly less than `k`. -/
theorem mem_topK_iff {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) (k : ℕ) (i : Fin n) :
    i ∈ topK R k ↔ ((Tuple.sortDesc R).symm i : ℕ) < k := by
  unfold topK
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hi
    exact ⟨(Tuple.sortDesc R).symm i, hi, by simp⟩

/-- Exact cardinality of `topK R k`: always equals `min k n`. -/
theorem card_topK {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) (k : ℕ) :
    (topK R k).card = min k n := by
  unfold topK
  rw [Finset.card_image_of_injective _ (Tuple.sortDesc R).injective]
  have hbij :
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k).card = (Finset.range (min k n)).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (lt_min hj j.isLt)
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm (min_le_right k n)⟩,
        by simp [lt_of_lt_of_le hm (min_le_left k n)], rfl⟩
  rw [hbij, Finset.card_range]

/-- When `k ≤ n`, `topK R k` selects exactly `k` features. -/
theorem card_topK_of_le {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) {k : ℕ} (hk : k ≤ n) :
    (topK R k).card = k := by
  rw [card_topK, min_eq_left hk]

/-- Dominance property of `topK`: every selected feature has relevance score at least as large as
every unselected feature. -/
theorem topK_ge_of_mem_of_not_mem {n : ℕ} {α : Type*} [LinearOrder α] {R : Fin n → α} {k : ℕ}
    {i j : Fin n} (hi : i ∈ topK R k) (hj : j ∉ topK R k) :
    R j ≤ R i := by
  rw [mem_topK_iff] at hi hj
  have hle : (Tuple.sortDesc R).symm i ≤ (Tuple.sortDesc R).symm j := by
    exact Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le hi (not_lt.mp hj)))
  have hanti := Tuple.antitone_sortDesc R hle
  simpa [Function.comp] using hanti

/-- Strict dominance inclusion: any feature with strictly greater relevance than a selected feature
must also be selected by `topK`. -/
theorem mem_topK_of_lt {n : ℕ} {α : Type*} [LinearOrder α] {R : Fin n → α} {k : ℕ}
    {i j : Fin n} (hj : j ∈ topK R k) (hlt : R j < R i) :
    i ∈ topK R k := by
  by_contra hi
  have hle := topK_ge_of_mem_of_not_mem hj hi
  exact not_lt_of_ge hle hlt

/-- Tie-breaking stability of `topK`: among equal-relevance features, smaller indices are preferred.
-/
theorem mem_topK_of_eq_of_le {n : ℕ} {α : Type*} [LinearOrder α] {R : Fin n → α} {k : ℕ}
    {i j : Fin n} (heq : R i = R j) (hj : j ∈ topK R k) (hij : i ≤ j) :
    i ∈ topK R k := by
  rw [mem_topK_iff] at hj ⊢
  have hstab := (Tuple.isStable_iff R (Tuple.sortDesc R)).mp (Tuple.isStable_sortDesc R) heq
  have hrank : (Tuple.sortDesc R).symm i ≤ (Tuple.sortDesc R).symm j := hstab.mp hij
  exact lt_of_le_of_lt hrank hj

/-- Total-relevance optimality of `topK`: among all subsets `T : Finset (Fin n)` of cardinality
`min k n`, `topK R k` maximizes the sum of relevance scores `∑ i ∈ T, R i`. -/
theorem sum_le_sum_topK {n : ℕ} {R : Fin n → ℝ} {k : ℕ} {T : Finset (Fin n)}
    (hT : T.card = min k n) :
    ∑ i ∈ T, R i ≤ ∑ i ∈ topK R k, R i := by
  set S : Finset (Fin n) := topK R k
  have hcard : T.card = S.card := hT.trans (card_topK R k).symm
  have hdiff_card : (T \ S).card = (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2
    omega
  have hsum_T : ∑ i ∈ T, R i = (∑ i ∈ T \ S, R i) + ∑ i ∈ T ∩ S, R i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hsum_S : ∑ i ∈ S, R i = (∑ i ∈ S \ T, R i) + ∑ i ∈ S ∩ T, R i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  rw [hsum_T, hsum_S, Finset.inter_comm S T]
  suffices h : ∑ i ∈ T \ S, R i ≤ ∑ i ∈ S \ T, R i by linarith
  by_cases hne : (S \ T).Nonempty
  · obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := (S \ T).exists_min_image R hne
    have hleft : ∑ t ∈ T \ S, R t ≤ ((T \ S).card : ℝ) * R s₀ := by
      calc ∑ t ∈ T \ S, R t
          ≤ ∑ _t ∈ T \ S, R s₀ := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_not : t ∉ S := (Finset.mem_sdiff.mp ht).2
            have hs₀_in : s₀ ∈ S := (Finset.mem_sdiff.mp hs₀_mem).1
            exact topK_ge_of_mem_of_not_mem hs₀_in ht_not
        _ = ((T \ S).card : ℝ) * R s₀ := by simp
    have hright : ((S \ T).card : ℝ) * R s₀ ≤ ∑ s ∈ S \ T, R s := by
      calc ((S \ T).card : ℝ) * R s₀
          = ∑ _s ∈ S \ T, R s₀ := by simp
        _ ≤ ∑ s ∈ S \ T, R s := Finset.sum_le_sum fun s hs ↦ hs₀_min s hs
    rw [hdiff_card] at hleft
    exact hleft.trans hright
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hTS_empty : T \ S = ∅ := Finset.card_eq_zero.mp (hdiff_card.trans (by simp [hne]))
    simp [hne, hTS_empty]

/-- Composing relevance scores with any strictly monotone function `g` leaves `Tuple.sortDesc`
invariant. -/
theorem sortDesc_comp_strictMono {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : StrictMono g) (R : Fin n → α) :
    Tuple.sortDesc (g ∘ R) = Tuple.sortDesc R := by
  symm
  rw [Tuple.eq_sortDesc_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact hg.monotone (Tuple.antitone_sortDesc R hij)
  · rw [Tuple.isStable_iff]
    intro i j heq
    have hReq : R i = R j := hg.injective heq
    exact (Tuple.isStable_iff R (Tuple.sortDesc R)).mp (Tuple.isStable_sortDesc R) hReq

/-- Composing relevance scores with any strictly monotone function `g` preserves `topK` identically.
-/
theorem topK_comp_strictMono {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : StrictMono g) (R : Fin n → α) (k : ℕ) :
    topK (g ∘ R) k = topK R k := by
  unfold topK
  rw [sortDesc_comp_strictMono hg R]

/-- `topK R 0 = ∅`. -/
theorem topK_zero {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) :
    topK R 0 = ∅ := by
  ext i
  simp [mem_topK_iff]

/-- When `n ≤ k`, `topK R k = Finset.univ`. -/
theorem topK_of_ge {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) {k : ℕ} (hk : n ≤ k) :
    topK R k = Finset.univ := by
  ext i
  simp [mem_topK_iff, lt_of_lt_of_le ((Tuple.sortDesc R).symm i).isLt hk]

/-- Monotonicity of `topK R k` in `k`. -/
theorem topK_mono_k {n : ℕ} {α : Type*} [LinearOrder α] (R : Fin n → α) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    topK R k₁ ⊆ topK R k₂ := by
  intro i hi
  rw [mem_topK_iff] at hi ⊢
  exact lt_of_lt_of_le hi hk

/-! ### Lemma 1: Relevance Function Property -/

/-- **Lemma 1 (Relevance Function Property)** (`arXiv:2306.09583v1`, Lemma 1).
If higher similarity to the output fuzzy value yields strictly higher propagated fuzzy values
(`∀ x y, sim y < sim x → prop y < prop x`) and the relevance function `g` is strictly monotone on
propagated fuzzy values (`StrictMono g`), then the composite relevance score `f x = g (prop x)`
satisfies `sim x_j < sim x_i → f x_j < f x_i`. -/
theorem lemma_1_relevance_property {X V : Type*} [Preorder V]
    (sim : X → ℝ) (prop : X → V) (g : V → ℝ)
    (hprop : ∀ x y : X, sim y < sim x → prop y < prop x)
    (hg : StrictMono g) {x_i x_j : X} (hsim : sim x_j < sim x_i) :
    g (prop x_j) < g (prop x_i) :=
  hg (hprop x_i x_j hsim)

/-- **Lemma 1 (Vector / Additive Relevance Specialization)** (`arXiv:2306.09583v1`, Additive
Relevance equation, Lemma 1, and Figure 5).
For vector-valued propagated fuzzy memberships `prop : X → (Fin m → ℝ)` equipped with the product
partial order and the paper's additive relevance function `additiveRelevance` (`∑ j, v j`), strict
monotonicity of `additiveRelevance` holds unconditionally, yielding Lemma 1 directly. -/
theorem lemma_1_additive_relevance {X : Type*} {m : ℕ}
    (sim : X → ℝ) (prop : X → Fin m → ℝ)
    (hprop : ∀ x y : X, sim y < sim x → prop y < prop x)
    {x_i x_j : X} (hsim : sim x_j < sim x_i) :
    additiveRelevance (prop x_j) < additiveRelevance (prop x_i) :=
  lemma_1_relevance_property sim prop additiveRelevance hprop strictMono_additiveRelevance hsim

/-- **Lemma 1 (Concrete 3-Set Centroid Fuzzy Inference Specialization)** (`arXiv:2306.09583v1`,
3-set fuzzy inference and Lemma 1).
For an aligned Ruspini triangular partition `a < b < c` with strictly increasing output consequents
`yLow < yMed < yHigh`, feature values in `[a, c]` strictly ordered by `x_j < x_i` yield strictly
higher centroid relevance scores `fuzzyInference3 ... x_j < fuzzyInference3 ... x_i`. -/
theorem lemma_1_centroid_defuzz {a b c yLow yMed yHigh x_i x_j : ℝ}
    (hab : a < b) (hbc : b < c) (h12 : yLow < yMed) (h23 : yMed < yHigh)
    (hxi : x_i ∈ Set.Icc a c) (hxj : x_j ∈ Set.Icc a c) (hlt : x_j < x_i) :
    fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh x_j <
      fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh x_i :=
  strictMonoOn_fuzzyInference3_ruspini hab hbc h12 h23 hxj hxi hlt

/-- **Sharpness Witness for Lemma 1** (`arXiv:2306.09583v1`, Lemma 1 proof): non-strict
monotonicity (`Monotone g`) alone does not imply the strict inequality `g v_j < g v_i` from
`v_j < v_i`. Witnessed by the non-constant fuzzy-valued clamping map `g v = max 0 (min 1 v)` at
`v_j = 1 < 2`. -/
theorem lemma_1_monotone_not_strict :
    ∃ (g : ℝ → ℝ) (v_j v_i : ℝ),
      Monotone g ∧ (∃ u w, g u < g w) ∧ v_j < v_i ∧ ¬ (g v_j < g v_i) := by
  refine ⟨fun v ↦ max 0 (min 1 v), 1, 2, ?_, ?_, by norm_num, ?_⟩
  · intro x y hxy
    exact max_le_max_left 0 (min_le_min_left 1 hxy)
  · refine ⟨0, 1, ?_⟩
    norm_num
  · norm_num

/-! ### Dynamic Fuzzy Network Architecture, Algorithms 2–3, and Theorem 2 -/

/-- An $L$-layer Dynamic Fuzzy Network (DFN) over `n` input features and `N` fuzzy sets per feature
(`arXiv:2306.09583v1`, DFN Architecture, Algorithm 3, and Theorem 2). Following the paper's
abstract $\mathrm{Compute}(\mathbf{F})$ and $\mathrm{Compute}(\mathbf{H})$ notation,
`hiddenCompute` and `outputCompute` act on fuzzy activation tables `Fin n → Fin N → ℝ`, while
`layerSizes` records the per-layer node counts $N_1, \dots, N_L$ updated by `addNode`/`removeNode`
and tracked in `totalNodes` and `executionCost`. -/
@[ext]
structure DynamicFuzzyNetwork (n N L : ℕ) where
  /-- Number of nodes `N_l` in each layer `l : Fin L` (Algorithm 3). -/
  layerSizes : Fin L → ℕ
  /-- Every layer contains at least one node. -/
  layerSizes_pos : ∀ l : Fin L, 0 < layerSizes l
  /-- Fuzzy membership functions $\mu_{i,j}(x)$ for feature `i` and fuzzy set `j`. -/
  membership : Fin n → Fin N → ℝ → ℝ
  /-- Every membership value lies in `[0, 1]`. -/
  membership_mem_Icc : ∀ i j x, membership i j x ∈ Set.Icc (0 : ℝ) 1
  /-- Fuzzy-layer to hidden-layer propagation $\mathbf{H} = \mathrm{Compute}(\mathbf{F})$
  (Algorithm 3). -/
  hiddenCompute : (Fin n → Fin N → ℝ) → (Fin n → Fin N → ℝ)
  /-- Hidden-layer to output-layer propagation $\mathbf{O} = \mathrm{Compute}(\mathbf{H})$
  (Algorithm 3). -/
  outputCompute : (Fin n → Fin N → ℝ) → (Fin n → Fin N → ℝ)
  /-- Feature relevance map converting a feature's propagated fuzzy vector to a crisp score
  (Algorithm 3). -/
  relevance : (Fin N → ℝ) → ℝ

namespace DynamicFuzzyNetwork

/-- Fuzzification step (Algorithm 2): evaluates `membership i j (x i)` for each feature `i`
and fuzzy set `j`. -/
def fuzzify {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (x : Fin n → ℝ) :
    Fin n → Fin N → ℝ :=
  fun i j ↦ net.membership i j (x i)

/-- Propagation from fuzzy layer to hidden layer: $\mathbf{H} = \mathrm{Compute}(\mathbf{F})$
(Algorithm 3). -/
def propagateHidden {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (x : Fin n → ℝ) :
    Fin n → Fin N → ℝ :=
  net.hiddenCompute (net.fuzzify x)

/-- Propagation from hidden layer to output layer: $\mathbf{O} = \mathrm{Compute}(\mathbf{H})$
(Algorithm 3). -/
def propagateOutput {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (x : Fin n → ℝ) :
    Fin n → Fin N → ℝ :=
  net.outputCompute (net.propagateHidden x)

/-- Single-instance feature relevance vector (Algorithms 2–3). -/
def featureRelevance {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ net.relevance (net.propagateOutput x i)

/-- Single-instance top-$k$ feature selection (Algorithms 2–3). -/
noncomputable def selectTopK {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (x : Fin n → ℝ)
    (k : ℕ) : Finset (Fin n) :=
  topK (net.featureRelevance x) k

/-- Dataset-level feature relevance vector, averaging feature relevance across all `d` instances of
dataset `D : Fin d → Fin n → ℝ`. -/
noncomputable def datasetRelevance {n N L d : ℕ} (net : DynamicFuzzyNetwork n N L)
    (D : Fin d → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (∑ t : Fin d, net.featureRelevance (D t) i) / (d : ℝ)

/-- Dataset-level top-$k$ feature selection $\mathbf{S} = \mathrm{TopK}(\mathbf{R}, k)$
(`arXiv:2306.09583v1`, Algorithm 3 and Theorem 2). -/
noncomputable def datasetSelectTopK {n N L d : ℕ} (net : DynamicFuzzyNetwork n N L)
    (D : Fin d → Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  topK (net.datasetRelevance D) k

/-- Semantic characterization: `net.datasetSelectTopK D k` selects the top-`k` features of
`net.datasetRelevance D`. -/
theorem datasetSelectTopK_eq_topK {n N L d : ℕ} (net : DynamicFuzzyNetwork n N L)
    (D : Fin d → Fin n → ℝ) (k : ℕ) :
    net.datasetSelectTopK D k = topK (net.datasetRelevance D) k := by
  rfl

/-- For a single-instance dataset (`d = 1`), `datasetRelevance` reduces identically to
`featureRelevance (D 0)`. -/
theorem datasetRelevance_single {n N L : ℕ} (net : DynamicFuzzyNetwork n N L)
    (D : Fin 1 → Fin n → ℝ) :
    net.datasetRelevance D = net.featureRelevance (D 0) := by
  funext i
  simp [datasetRelevance]

/-- Total number of nodes across all `L` layers of the DFN. -/
def totalNodes {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) : ℕ :=
  ∑ l : Fin L, net.layerSizes l

/-- Step (6) `UpdateMembershipFunctions` (Algorithm 3 and Theorem 2): updates the membership
functions while preserving valid `[0, 1]` ranges and layer architecture. -/
def updateMembership {n N L : ℕ} (net : DynamicFuzzyNetwork n N L)
    (μ' : Fin n → Fin N → ℝ → ℝ) (hμ' : ∀ i j x, μ' i j x ∈ Set.Icc (0 : ℝ) 1) :
    DynamicFuzzyNetwork n N L where
  layerSizes := net.layerSizes
  layerSizes_pos := net.layerSizes_pos
  membership := μ'
  membership_mem_Icc := hμ'
  hiddenCompute := net.hiddenCompute
  outputCompute := net.outputCompute
  relevance := net.relevance

/-- Step (6) `UpdateNodes` (insertion; Algorithm 3 and Theorem 2): adds one node to layer `l`. -/
def addNode {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L) :
    DynamicFuzzyNetwork n N L where
  layerSizes := Function.update net.layerSizes l (net.layerSizes l + 1)
  layerSizes_pos := fun m ↦ by
    by_cases hm : m = l
    · subst hm
      simp
    · simp [Function.update_of_ne hm, net.layerSizes_pos m]
  membership := net.membership
  membership_mem_Icc := net.membership_mem_Icc
  hiddenCompute := net.hiddenCompute
  outputCompute := net.outputCompute
  relevance := net.relevance

/-- Step (6) `UpdateNodes` (deletion; Algorithm 3 and Theorem 2): removes one node from layer `l`
provided `1 < net.layerSizes l`, preserving layer nonemptiness. -/
def removeNode {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L)
    (hl : 1 < net.layerSizes l) :
    DynamicFuzzyNetwork n N L where
  layerSizes := Function.update net.layerSizes l (net.layerSizes l - 1)
  layerSizes_pos := fun m ↦ by
    by_cases hm : m = l
    · subst hm
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne hm, net.layerSizes_pos m]
  membership := net.membership
  membership_mem_Icc := net.membership_mem_Icc
  hiddenCompute := net.hiddenCompute
  outputCompute := net.outputCompute
  relevance := net.relevance

/-- Adding a node to layer `l` increases `totalNodes` by `1`. -/
theorem totalNodes_addNode {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L) :
    (net.addNode l).totalNodes = net.totalNodes + 1 := by
  unfold totalNodes addNode
  simp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase _ net.layerSizes (Finset.mem_univ l)]
  have hsum :
      ∑ x ∈ Finset.univ.erase l, Function.update net.layerSizes l (net.layerSizes l + 1) x =
        ∑ x ∈ Finset.univ.erase l, net.layerSizes x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self, hsum]
  omega

/-- Removing a node from layer `l` (when `1 < net.layerSizes l`) decreases `totalNodes` by `1`. -/
theorem totalNodes_removeNode {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L)
    (hl : 1 < net.layerSizes l) :
    (net.removeNode l hl).totalNodes + 1 = net.totalNodes := by
  unfold totalNodes removeNode
  simp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase _ net.layerSizes (Finset.mem_univ l)]
  have hsum :
      ∑ x ∈ Finset.univ.erase l, Function.update net.layerSizes l (net.layerSizes l - 1) x =
        ∑ x ∈ Finset.univ.erase l, net.layerSizes x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self, hsum]
  omega

/-- Removing the node just added to layer `l` recovers the original network identically. -/
theorem removeNode_addNode {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L) :
    (net.addNode l).removeNode l (by
      have hpos := net.layerSizes_pos l
      simp [addNode]
      omega) = net := by
  ext m
  · by_cases hm : m = l
    · subst hm
      simp [addNode, removeNode]
    · simp [addNode, removeNode]
  · rfl
  · rfl
  · rfl
  · rfl

/-- Updating membership functions leaves layer sizes and total node count unchanged. -/
theorem totalNodes_updateMembership {n N L : ℕ} (net : DynamicFuzzyNetwork n N L)
    (μ' : Fin n → Fin N → ℝ → ℝ) (hμ' : ∀ i j x, μ' i j x ∈ Set.Icc (0 : ℝ) 1) :
    (net.updateMembership μ' hμ').totalNodes = net.totalNodes := by
  rfl

/-- Concrete computational cost of propagating `n` input features across all `net.totalNodes`
nodes (sum of `net.layerSizes l` over all `L` layers) plus `finalSteps` steps for computing the
final fuzzy set and relevance aggregation (`arXiv:2306.09583v1`, Complexity Analysis). -/
def executionCost {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (finalSteps : ℕ) : ℕ :=
  net.totalNodes * n + finalSteps

/-- Adding a node to layer `l` increases `executionCost` by `n` (one additional node evaluation
per input feature). -/
theorem executionCost_addNode {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L)
    (finalSteps : ℕ) :
    (net.addNode l).executionCost finalSteps = net.executionCost finalSteps + n := by
  unfold executionCost
  rw [net.totalNodes_addNode l]
  ring

/-- Removing a node from layer `l` (when `1 < net.layerSizes l`) decreases `executionCost` by `n`.
-/
theorem executionCost_removeNode {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L)
    (hl : 1 < net.layerSizes l) (finalSteps : ℕ) :
    (net.removeNode l hl).executionCost finalSteps + n = net.executionCost finalSteps := by
  unfold executionCost
  rw [← net.totalNodes_removeNode l hl]
  ring

end DynamicFuzzyNetwork

/-- **Theorem 2 (Dynamic Fuzzy Network Algorithm)** (`arXiv:2306.09583v1`, Theorem 2).
Given a Dynamic Fuzzy Network `net` with `L` layers, `N` fuzzy sets, and `n` features, a dataset
`D : Fin d → Fin n → ℝ`, and target count `k : ℕ`, the selected feature subset
`S = net.datasetSelectTopK D k` satisfies:
1. Exact cardinality `S.card = min k n`;
2. Dominance: every selected feature `i ∈ S` has relevance at least that of every unselected
   feature `j ∉ S`;
3. Global total-relevance optimality over all subsets `T` of cardinality `min k n`. -/
theorem theorem_2_dfn_algorithm {n N L d : ℕ} (net : DynamicFuzzyNetwork n N L)
    (D : Fin d → Fin n → ℝ) (k : ℕ) :
    let S := net.datasetSelectTopK D k
    S.card = min k n ∧
    (∀ i ∈ S, ∀ j ∉ S, net.datasetRelevance D j ≤ net.datasetRelevance D i) ∧
    (∀ T : Finset (Fin n), T.card = min k n →
      ∑ i ∈ T, net.datasetRelevance D i ≤ ∑ i ∈ S, net.datasetRelevance D i) := by
  refine ⟨card_topK _ k, ?_, ?_⟩
  · intro i hi j hj
    exact topK_ge_of_mem_of_not_mem hi hj
  · intro T hT
    exact sum_le_sum_topK hT

/-- **Theorem 2 Compatibility with Lemma 1** (`arXiv:2306.09583v1`, Lemma 1 and Theorem 2).
If `D` is nonempty (`0 < d`), `net.relevance` is strictly monotone, and feature `i` achieves
strictly higher propagated fuzzy values than feature `j` on every instance of `D`, then feature `i`
has strictly greater dataset relevance than feature `j`; consequently, whenever `j` is selected by
Theorem 2 (`j ∈ net.datasetSelectTopK D k`), feature `i` is necessarily selected as well. -/
theorem theorem_2_respects_lemma_1 {n N L d : ℕ} (hd : 0 < d) (net : DynamicFuzzyNetwork n N L)
    (D : Fin d → Fin n → ℝ) (k : ℕ) (hrel : StrictMono net.relevance) {i j : Fin n}
    (hdom : ∀ t : Fin d, net.propagateOutput (D t) j < net.propagateOutput (D t) i) :
    net.datasetRelevance D j < net.datasetRelevance D i ∧
    (j ∈ net.datasetSelectTopK D k → i ∈ net.datasetSelectTopK D k) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum_lt :
      ∑ t : Fin d, net.featureRelevance (D t) j < ∑ t : Fin d, net.featureRelevance (D t) i := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne fun t _ ↦ hrel (hdom t)
  have hlt : net.datasetRelevance D j < net.datasetRelevance D i :=
    div_lt_div_of_pos_right hsum_lt hd_pos
  exact ⟨hlt, fun hj ↦ mem_topK_of_lt hj hlt⟩

/-- **Theorem 2 Step (6) Dynamic Update Well-Formedness** (`arXiv:2306.09583v1`, Algorithm 3 and
Theorem 2, Step 6).
Updating membership functions preserves node counts and `[0, 1]` membership bounds; adding a node
increments `totalNodes` by `1` and is inverted by `removeNode`. -/
theorem theorem_2_dynamic_updates {n N L : ℕ} (net : DynamicFuzzyNetwork n N L) (l : Fin L)
    (μ' : Fin n → Fin N → ℝ → ℝ) (hμ' : ∀ i j x, μ' i j x ∈ Set.Icc (0 : ℝ) 1) :
    (net.updateMembership μ' hμ').totalNodes = net.totalNodes ∧
    (net.addNode l).totalNodes = net.totalNodes + 1 ∧
    ((net.addNode l).removeNode l (by
      have hpos := net.layerSizes_pos l
      simp [DynamicFuzzyNetwork.addNode]
      omega)) = net :=
  ⟨net.totalNodes_updateMembership μ' hμ', net.totalNodes_addNode l, net.removeNode_addNode l⟩

/-! ### Asymptotic Complexity Analysis -/

/-- **Overall Complexity $O(f \cdot n + g)$** (`arXiv:2306.09583v1`, Complexity Analysis).
If per-feature propagation cost is bounded uniformly across all `n p` features by `t_prop p` with
`t_prop =O[l] f`, and computing the final fuzzy set costs `finalCost =O[l] g` (with `f, g ≥ 0`
eventually), then total cost `(∑ i : Fin (n p), propCost p i) + finalCost p` is
`O(f · n + g)` along `l`. -/
theorem dfn_overall_complexity_isBigO {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {f g t_prop finalCost : ι → ℝ} {propCost : ∀ p, Fin (n p) → ℝ}
    (hf : ∀ᶠ p in l, 0 ≤ f p) (hg : ∀ᶠ p in l, 0 ≤ g p)
    (hbound : ∀ᶠ p in l, ∀ i : Fin (n p), ‖propCost p i‖ ≤ t_prop p)
    (hprop : t_prop =O[l] f) (hfinal : finalCost =O[l] g) :
    (fun p ↦ (∑ i : Fin (n p), propCost p i) + finalCost p) =O[l]
      (fun p ↦ f p * (n p : ℝ) + g p) := by
  rw [Asymptotics.isBigO_iff] at hprop hfinal ⊢
  obtain ⟨C₁, hC₁⟩ := hprop
  obtain ⟨C₂, hC₂⟩ := hfinal
  refine ⟨max (max C₁ 0) (max C₂ 0), ?_⟩
  filter_upwards [hf, hg, hbound, hC₁, hC₂] with p hfp hgp hbp h1 h2
  set C := max (max C₁ 0) (max C₂ 0)
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hnf : 0 ≤ f p * (n p : ℝ) + g p := by positivity
  rw [Real.norm_of_nonneg hnf]
  have h1' : t_prop p ≤ C * f p := by
    calc t_prop p ≤ ‖t_prop p‖ := le_abs_self _
      _ ≤ C₁ * ‖f p‖ := h1
      _ = C₁ * f p := by rw [Real.norm_of_nonneg hfp]
      _ ≤ C * f p := mul_le_mul_of_nonneg_right hC1 hfp
  have h2' : ‖finalCost p‖ ≤ C * g p := by
    calc ‖finalCost p‖ ≤ C₂ * ‖g p‖ := h2
      _ = C₂ * g p := by rw [Real.norm_of_nonneg hgp]
      _ ≤ C * g p := mul_le_mul_of_nonneg_right hC2 hgp
  have hsum : ‖∑ i : Fin (n p), propCost p i‖ ≤ (n p : ℝ) * (C * f p) := by
    calc ‖∑ i : Fin (n p), propCost p i‖
        ≤ ∑ i : Fin (n p), ‖propCost p i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (n p), t_prop p := Finset.sum_le_sum fun i _ ↦ hbp i
      _ = (n p : ℝ) * t_prop p := by simp
      _ ≤ (n p : ℝ) * (C * f p) := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)
  calc ‖(∑ i : Fin (n p), propCost p i) + finalCost p‖
      ≤ ‖∑ i : Fin (n p), propCost p i‖ + ‖finalCost p‖ := norm_add_le _ _
    _ ≤ (n p : ℝ) * (C * f p) + C * g p := add_le_add hsum h2'
    _ = C * (f p * (n p : ℝ) + g p) := by ring

/-- **Best-Case Complexity $O(f + g)$** (`arXiv:2306.09583v1`, Complexity Analysis).
When the number of input features `n p` is eventually bounded (`n p ≤ N₀`), the overall bound
`O(f · n + g)` simplifies to `O(f + g)`. -/
theorem dfn_best_case_complexity_isBigO {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {f g t_prop finalCost : ι → ℝ} {propCost : ∀ p, Fin (n p) → ℝ} {N₀ : ℕ}
    (hf : ∀ᶠ p in l, 0 ≤ f p) (hg : ∀ᶠ p in l, 0 ≤ g p)
    (hn : ∀ᶠ p in l, n p ≤ N₀)
    (hbound : ∀ᶠ p in l, ∀ i : Fin (n p), ‖propCost p i‖ ≤ t_prop p)
    (hprop : t_prop =O[l] f) (hfinal : finalCost =O[l] g) :
    (fun p ↦ (∑ i : Fin (n p), propCost p i) + finalCost p) =O[l] (fun p ↦ f p + g p) := by
  have hoverall := dfn_overall_complexity_isBigO hf hg hbound hprop hfinal
  refine hoverall.trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨max (N₀ : ℝ) 1, ?_⟩
  filter_upwards [hf, hg, hn] with p hfp hgp hnp
  have h1 : 0 ≤ f p * (n p : ℝ) + g p := by positivity
  have h2 : 0 ≤ f p + g p := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hnpR : (n p : ℝ) ≤ max (N₀ : ℝ) 1 := (Nat.cast_le.mpr hnp).trans (le_max_left _ _)
  have h1le : (1 : ℝ) ≤ max (N₀ : ℝ) 1 := le_max_right _ _
  nlinarith

/-- **Linear `Cslib.CostIsBigO` Bound in Feature Count `n`** (bridging the Complexity Analysis of
`arXiv:2306.09583v1` to `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`).
For fixed per-feature propagation step count `c_f` and final-set step count `c_g`, any DFN
execution with `cost x ≤ c_f * size x + c_g` is `Cslib.CostIsBigO Filter.atTop (fun n ↦ (n : ℝ))`.
-/
theorem dfn_costIsBigO_linear {α : Type*} {size : α → ℕ} {cost : α → ℕ} (c_f c_g : ℕ)
    (h : ∀ x, cost x ≤ c_f * size x + c_g) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ)) size cost :=
  Cslib.CostIsBigO.of_le_add_mul c_g c_f fun x ↦ by
    have hx := h x
    omega

/-- **Multivariate `Cslib.CostIsBigO` Bound $O(f \cdot n + g)$** (bridging the Complexity Analysis
of `arXiv:2306.09583v1` to `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`).
On triples `(f, n, g) : ℕ × ℕ × ℕ` ordered componentwise along `Filter.atTop`, any cost bounded by
`c₁ * (f * n) + c₂ * g` satisfies `Cslib.CostIsBigO` with comparison function `f * n + g`. -/
theorem dfn_costIsBigO_multivariate {α : Type*} {size : α → ℕ × ℕ × ℕ} {cost : α → ℕ}
    (c₁ c₂ : ℕ) (h : ∀ x, cost x ≤ c₁ * ((size x).1 * (size x).2.1) + c₂ * (size x).2.2) :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * (p.2.1 : ℝ) + (p.2.2 : ℝ)) size cost := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ × ℕ ↦ c₁ * (p.1 * p.2.1) + c₂ * p.2.2) ?_ ?_ h
  · intro p q hpq
    exact Nat.add_le_add
      (Nat.mul_le_mul_left c₁ (Nat.mul_le_mul hpq.1 hpq.2.1))
      (Nat.mul_le_mul_left c₂ hpq.2.2)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(max c₁ c₂ : ℝ), ?_⟩
    filter_upwards with p
    have hlhs : 0 ≤ ((c₁ * (p.1 * p.2.1) + c₂ * p.2.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrhs : 0 ≤ (p.1 : ℝ) * (p.2.1 : ℝ) + (p.2.2 : ℝ) := by positivity
    rw [Real.norm_of_nonneg hlhs, Real.norm_of_nonneg hrhs]
    push_cast
    have hc1 : (c₁ : ℝ) ≤ (max c₁ c₂ : ℝ) := by exact_mod_cast le_max_left c₁ c₂
    have hc2 : (c₂ : ℝ) ≤ (max c₁ c₂ : ℝ) := by exact_mod_cast le_max_right c₁ c₂
    have hprod : 0 ≤ (p.1 : ℝ) * (p.2.1 : ℝ) := by positivity
    have hg0 : 0 ≤ (p.2.2 : ℝ) := Nat.cast_nonneg _
    nlinarith [hc1, hc2, hprod, hg0]

/-- **Concrete DFN Architecture Complexity $O(f \cdot n + g)$** (`arXiv:2306.09583v1`, Complexity
Analysis): instantiates `dfn_overall_complexity_isBigO` on `DynamicFuzzyNetwork.executionCost`,
linking `DynamicFuzzyNetwork.layerSizes` (via `totalNodes`) directly to the asymptotic bound. -/
theorem dfn_network_executionCost_isBigO {ι : Type*} {l : Filter ι}
    {n N L : ι → ℕ} (net : ∀ p, DynamicFuzzyNetwork (n p) (N p) (L p))
    (finalSteps : ι → ℕ) {f g : ι → ℝ}
    (hf : ∀ᶠ p in l, 0 ≤ f p) (hg : ∀ᶠ p in l, 0 ≤ g p)
    (hnodes : (fun p ↦ ((net p).totalNodes : ℝ)) =O[l] f)
    (hfinal : (fun p ↦ (finalSteps p : ℝ)) =O[l] g) :
    (fun p ↦ ((net p).executionCost (finalSteps p) : ℝ)) =O[l]
      (fun p ↦ f p * (n p : ℝ) + g p) := by
  have heq :
      (fun p ↦ ((net p).executionCost (finalSteps p) : ℝ)) =
        fun p ↦ (∑ _i : Fin (n p), ((net p).totalNodes : ℝ)) + (finalSteps p : ℝ) := by
    funext p
    simp only [DynamicFuzzyNetwork.executionCost, Nat.cast_add, Nat.cast_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [heq]
  exact dfn_overall_complexity_isBigO hf hg
    (by filter_upwards with p _; exact le_of_eq (Real.norm_of_nonneg (Nat.cast_nonneg _)))
    hnodes hfinal

/-- **Concrete DFN Best-Case Complexity $O(f + g)$** (`arXiv:2306.09583v1`, Complexity Analysis):
when feature count `n p` is eventually bounded by `N₀`, `DynamicFuzzyNetwork.executionCost` is
`O(f + g)`. -/
theorem dfn_network_best_case_executionCost_isBigO {ι : Type*} {l : Filter ι}
    {n N L : ι → ℕ} (net : ∀ p, DynamicFuzzyNetwork (n p) (N p) (L p))
    (finalSteps : ι → ℕ) {f g : ι → ℝ} {N₀ : ℕ}
    (hf : ∀ᶠ p in l, 0 ≤ f p) (hg : ∀ᶠ p in l, 0 ≤ g p)
    (hn : ∀ᶠ p in l, n p ≤ N₀)
    (hnodes : (fun p ↦ ((net p).totalNodes : ℝ)) =O[l] f)
    (hfinal : (fun p ↦ (finalSteps p : ℝ)) =O[l] g) :
    (fun p ↦ ((net p).executionCost (finalSteps p) : ℝ)) =O[l] (fun p ↦ f p + g p) := by
  have heq :
      (fun p ↦ ((net p).executionCost (finalSteps p) : ℝ)) =
        fun p ↦ (∑ _i : Fin (n p), ((net p).totalNodes : ℝ)) + (finalSteps p : ℝ) := by
    funext p
    simp only [DynamicFuzzyNetwork.executionCost, Nat.cast_add, Nat.cast_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [heq]
  exact dfn_best_case_complexity_isBigO hf hg hn
    (by filter_upwards with p _; exact le_of_eq (Real.norm_of_nonneg (Nat.cast_nonneg _)))
    hnodes hfinal

/-- **Concrete DFN `Cslib.CostIsBigO` Bound**: instantiates `dfn_costIsBigO_multivariate` on
`(net.totalNodes, n, finalSteps)` for `DynamicFuzzyNetwork.executionCost`. -/
theorem dfn_network_costIsBigO {α : Type*} {n N L : α → ℕ}
    (net : ∀ x, DynamicFuzzyNetwork (n x) (N x) (L x)) (finalSteps : α → ℕ) :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * (p.2.1 : ℝ) + (p.2.2 : ℝ))
      (fun x ↦ ((net x).totalNodes, n x, finalSteps x))
      (fun x ↦ (net x).executionCost (finalSteps x)) :=
  dfn_costIsBigO_multivariate 1 1 fun x ↦ by
    simp [DynamicFuzzyNetwork.executionCost]

/-! ### Concrete Non-Degenerate Intended-Domain Witness (`n = 3`, `N = 3`, `L = 4`) -/

/-- Concrete Ruspini 3-set specification with knots `0 < 1/2 < 1` used in `sampleDFN`. -/
noncomputable def sampleSpec : TriangularFuzzySpec :=
  TriangularFuzzySpec.ruspini 0 (1 / 2) 1 (by norm_num) (by norm_num)

/-- Concrete 4-layer, 3-feature, 3-fuzzy-set Dynamic Fuzzy Network (`layerSizes = ![3, 9, 6, 3]`)
with genuine triangular membership functions, nontrivial weighted propagation `(1, 2, 3)`
amplifying medium/high memberships, and the paper's `additiveRelevance` function. -/
noncomputable def sampleDFN : DynamicFuzzyNetwork 3 3 4 where
  layerSizes := ![3, 9, 6, 3]
  layerSizes_pos := fun l ↦ by fin_cases l <;> norm_num
  membership := fun _ j x ↦ sampleSpec.memberships x j
  membership_mem_Icc := fun _ j x ↦ sampleSpec.memberships_mem_Icc x j
  hiddenCompute := fun F i j ↦
    match j with
    | ⟨0, _⟩ => F i 0
    | ⟨1, _⟩ => 2 * F i 1
    | ⟨2, _⟩ => 3 * F i 2
  outputCompute := fun H ↦ H
  relevance := additiveRelevance

/-- Concrete 2-instance, 3-feature dataset (`D 0 = ![0, 1, 1/2]`, `D 1 = ![0, 1, 1/2]`). -/
noncomputable def sampleDataset : Fin 2 → Fin 3 → ℝ :=
  ![![0, 1, 1 / 2], ![0, 1, 1 / 2]]

/-- Joint non-vacuity and concrete evaluation witness for `DynamicFuzzyNetwork`, Lemma 1, and
Theorem 2 on `sampleDFN` and `sampleDataset`:
1. `sampleDFN` has `4` layers and `21` total nodes (growing to `22` after `addNode`);
2. Dataset relevance scores are strictly separated: `R 0 = 1 < R 2 = 2 < R 1 = 3`;
3. `sampleDFN.datasetSelectTopK sampleDataset 2 = {1, 2}` has cardinality `2` and achieves the
   strictly optimal total relevance `5`. -/
theorem dfn_nonvacuity_witness :
    sampleDFN.totalNodes = 21 ∧
    (sampleDFN.addNode 2).totalNodes = 22 ∧
    sampleDFN.datasetRelevance sampleDataset 0 = 1 ∧
    sampleDFN.datasetRelevance sampleDataset 1 = 3 ∧
    sampleDFN.datasetRelevance sampleDataset 2 = 2 ∧
    sampleDFN.datasetSelectTopK sampleDataset 2 = {1, 2} := by
  have htot : sampleDFN.totalNodes = 21 := by
    simp [DynamicFuzzyNetwork.totalNodes, sampleDFN, Fin.sum_univ_four]
  have hadd : (sampleDFN.addNode 2).totalNodes = 22 := by
    rw [sampleDFN.totalNodes_addNode, htot]
  have h01 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfeat : ∀ t : Fin 2,
      sampleDFN.featureRelevance (sampleDataset t) 0 = 1 ∧
      sampleDFN.featureRelevance (sampleDataset t) 1 = 3 ∧
      sampleDFN.featureRelevance (sampleDataset t) 2 = 2 := by
    intro t
    have ht : sampleDataset t = ![0, 1, 1 / 2] := by fin_cases t <;> rfl
    rw [ht]
    have heval : ∀ z : ℝ,
        sampleDFN.relevance
          (fun j : Fin 3 ↦ match j with
            | ⟨0, _⟩ => sampleSpec.memberships z 0
            | ⟨1, _⟩ => 2 * sampleSpec.memberships z 1
            | ⟨2, _⟩ => 3 * sampleSpec.memberships z 2) =
        muLow 0 (1 / 2) z + 2 * muMed 0 (1 / 2) 1 z + 3 * muHigh (1 / 2) 1 z := by
      intro z
      change additiveRelevance _ = _
      rw [additiveRelevance_fin_three]
      simp [sampleSpec]
    refine ⟨?_, ?_, ?_⟩
    · change sampleDFN.relevance _ = 1
      have hspec := heval 0
      rw [muLow_of_le le_rfl, muMed_of_le le_rfl, muHigh_of_le h01.le] at hspec
      simpa [DynamicFuzzyNetwork.featureRelevance, DynamicFuzzyNetwork.propagateOutput,
        DynamicFuzzyNetwork.propagateHidden, DynamicFuzzyNetwork.fuzzify, sampleDFN] using
        hspec.trans (by norm_num)
    · change sampleDFN.relevance _ = 3
      have hspec := heval 1
      rw [muLow_of_ge h01 h12.le, muMed_of_ge le_rfl, muHigh_of_ge h12 le_rfl] at hspec
      simpa [DynamicFuzzyNetwork.featureRelevance, DynamicFuzzyNetwork.propagateOutput,
        DynamicFuzzyNetwork.propagateHidden, DynamicFuzzyNetwork.fuzzify, sampleDFN] using
        hspec.trans (by norm_num)
    · change sampleDFN.relevance _ = 2
      have hspec := heval (1 / 2)
      rw [muLow_of_ge h01 le_rfl, muMed_peak h01 h12, muHigh_of_le le_rfl] at hspec
      simpa [DynamicFuzzyNetwork.featureRelevance, DynamicFuzzyNetwork.propagateOutput,
        DynamicFuzzyNetwork.propagateHidden, DynamicFuzzyNetwork.fuzzify, sampleDFN] using
        hspec.trans (by norm_num)
  have hR0 : sampleDFN.datasetRelevance sampleDataset 0 = 1 := by
    simp only [DynamicFuzzyNetwork.datasetRelevance, Fin.sum_univ_two, (hfeat 0).1, (hfeat 1).1]
    norm_num
  have hR1 : sampleDFN.datasetRelevance sampleDataset 1 = 3 := by
    simp only [DynamicFuzzyNetwork.datasetRelevance, Fin.sum_univ_two, (hfeat 0).2.1, (hfeat 1).2.1]
    norm_num
  have hR2 : sampleDFN.datasetRelevance sampleDataset 2 = 2 := by
    simp only [DynamicFuzzyNetwork.datasetRelevance, Fin.sum_univ_two, (hfeat 0).2.2, (hfeat 1).2.2]
    norm_num
  have hS : sampleDFN.datasetSelectTopK sampleDataset 2 = {1, 2} := by
    set S := sampleDFN.datasetSelectTopK sampleDataset 2
    have hcard : S.card = 2 := card_topK_of_le _ (by norm_num)
    have h0_not : (0 : Fin 3) ∉ S := by
      intro h0
      have h1 : (1 : Fin 3) ∈ S := mem_topK_of_lt h0 (by rw [hR0, hR1]; norm_num)
      have h2 : (2 : Fin 3) ∈ S := mem_topK_of_lt h0 (by rw [hR0, hR2]; norm_num)
      have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
      have h3 : ({0, 1, 2} : Finset (Fin 3)).card ≤ S.card := Finset.card_le_card hsub
      have hcard3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
      omega
    have hsub : S ⊆ ({1, 2} : Finset (Fin 3)) := by
      intro x hx
      fin_cases x
      · exact absurd hx h0_not
      · simp
      · simp
    exact Finset.eq_of_subset_of_card_le hsub (by
      have hcard2 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      omega)
  exact ⟨htot, hadd, hR0, hR1, hR2, hS⟩

end Papers.arxiv_2306_09583
