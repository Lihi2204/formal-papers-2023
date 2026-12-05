module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Matroid.Rank
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Offline Prophet Selection and Single-Sample Threshold Mechanism (Algorithm 1)

This module formalizes the offline prophet selection `prophetSelect` on a uniform matroid
`Matroid.unif k n`, the single-sample threshold `algThreshold` (`k`-th largest sample value when
`1 ≤ k ≤ n`, and `dflt` otherwise), the sequential greedy threshold selection
`onlineThresholdSelect` under an arbitrary arrival permutation `σ : Equiv.Perm (Fin n)`, and the
causal deterministic online mechanism interface (`onlineAcceptedSet` and `algorithmOneRule`),
together with matroid independence, order-statistic sum identities, optimality of the prophet
selection, adversarial arrival-order minimization at `Tuple.sort r`, measurability, and a 3-item
concrete verification witness.

## Main declarations

* `Papers.arxiv_2306_17716.prophetSelect`: offline selection of up to `k` items with largest
  realized
  values (`prophetSelect_def`, `prophetSelect_card`, `prophetSelect_indep`,
  `prophetSelect_isBase`, `sum_prophetSelect_eq_sum_orderStatistic`, `sum_le_sum_prophetSelect`,
  `sum_le_sum_prophetSelect_real`, `mem_prophetSelect_iff_of_injective`,
  `measurable_sum_prophetSelect`).
* `Papers.arxiv_2306_17716.algThreshold`: threshold `T` computed from the sample tuple `s`
  (`algThreshold_def`, `algThreshold_of_not`, `algThreshold_of_le`, `algThreshold_lt_iff`,
  `le_algThreshold_iff`, `algThreshold_eq_iff_of_injective`, `measurable_algThreshold`).
* `Papers.arxiv_2306_17716.onlineThresholdSelect`: sequential threshold selection along an arrival
  permutation `σ` (`onlineThresholdSelect_def`, `onlineThresholdSelect_subset_above`,
  `onlineThresholdSelect_card`, `onlineThresholdSelect_indep`,
  `onlineThresholdSelect_eq_filter_of_le`, `mem_onlineThresholdSelect_sort_iff_of_injective`,
  `sum_onlineThresholdSelect_sort_le`, `sum_onlineThresholdSelect_sort_le_real`,
  `measurable_sum_onlineThresholdSelect`).
* `Papers.arxiv_2306_17716.onlineAcceptedSet`, `Papers.arxiv_2306_17716.algorithmOneRule`:
  causal deterministic
  online decision interface and its realization of Algorithm 1 (`onlineAcceptedSet_def`,
  `mem_onlineAcceptedSet_iff`, `onlineAcceptedSet_algorithmOneRule`, `algorithmOneRule_indep`).
* `Papers.arxiv_2306_17716.algorithm_fin3_witness`: concrete 3-item verification on `![1, 5, 3]`
  and
  `![4, 2, 6]` for `k = 2`.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* `\label{alg}` (Algorithm 1, deterministic mechanism for uniform matroids of rank `k`):
  `Papers.arxiv_2306_17716.algThreshold`, `Papers.arxiv_2306_17716.onlineThresholdSelect`,
  `Papers.arxiv_2306_17716.onlineAcceptedSet`, `Papers.arxiv_2306_17716.algorithmOneRule`, and
  `Papers.arxiv_2306_17716.onlineAcceptedSet_algorithmOneRule`.
* `\label{lm:prophet_prob}` (offline prophet selection of the `k` largest realized values):
  `Papers.arxiv_2306_17716.prophetSelect`, `Papers.arxiv_2306_17716.prophetSelect_isBase`,
  `Papers.arxiv_2306_17716.sum_prophetSelect_eq_sum_orderStatistic`, and
  `Papers.arxiv_2306_17716.sum_le_sum_prophetSelect`.
* Section "Expected Gain of Gambler" (adversarial arrival order selecting the smallest realizations
exceeding `T` first): `Papers.arxiv_2306_17716.mem_onlineThresholdSelect_sort_iff_of_injective`
  and
  `Papers.arxiv_2306_17716.sum_onlineThresholdSelect_sort_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2306_17716

/-! ### Private combinatorial and fold helpers -/

private lemma card_fin_filter_ge (n m : ℕ) :
    #{j : Fin n | m ≤ j.1} = n - m := by
  rw [← Nat.card_Ico m n]
  refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro b hb
    rcases Finset.mem_Ico.mp hb with ⟨hmb, hbn⟩
    exact ⟨⟨b, hbn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmb⟩, rfl⟩

private lemma card_gt_sort_of_injective {α : Type*} [LinearOrder α] {n : ℕ}
    {f : Fin n → α} (hf : Function.Injective f) (j : Fin n) :
    #{a : Fin n | f (Tuple.sort f j) < f a} = n - (j.1 + 1) := by
  have hstrict : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  have hcard : #{a : Fin n | f (Tuple.sort f j) < f a} =
      #{b : Fin n | f (Tuple.sort f j) < f (Tuple.sort f b)} :=
    Finset.card_equiv (Tuple.sort f).symm (by simp)
  rw [hcard]
  have hfilt : (Finset.univ.filter (fun b : Fin n ↦ f (Tuple.sort f j) < f (Tuple.sort f b))) =
      Finset.univ.filter (fun b : Fin n ↦ j.1 + 1 ≤ b.1) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hstrict.lt_iff_lt (a := j) (b := b)).trans Fin.lt_def
  rw [hfilt, card_fin_filter_ge]

private lemma sum_le_sum_of_sdiff_bound {n : ℕ} {A B : Finset (Fin n)} {g : Fin n → ℝ}
    (hg : Monotone g)
    (h0 : A \ B = ∅ → 0 ≤ ∑ b ∈ B \ A, g b)
    (hsep : (A \ B).Nonempty → ∃ m : Fin n, (∀ a ∈ A \ B, a ≤ m) ∧ (∀ b ∈ B \ A, m ≤ b) ∧
      ((A \ B).card : ℝ) * g m ≤ ((B \ A).card : ℝ) * g m) :
    ∑ a ∈ A, g a ≤ ∑ b ∈ B, g b := by
  have hA : ∑ a ∈ A, g a = ∑ a ∈ A \ B, g a + ∑ a ∈ A ∩ B, g a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ b ∈ B, g b = ∑ b ∈ B \ A, g b + ∑ b ∈ B ∩ A, g b := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  rw [hA, hB, Finset.inter_comm B A]
  refine add_le_add_left ?_ _
  rcases (A \ B).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]
    exact h0 hemp
  · obtain ⟨m, ham, hmb, hmid⟩ := hsep hne
    have h1 : ∑ a ∈ A \ B, g a ≤ ((A \ B).card : ℝ) * g m := by
      simpa [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul (A \ B) g (g m) (fun a ha ↦ hg (ham a ha))
    have h2 : ((B \ A).card : ℝ) * g m ≤ ∑ b ∈ B \ A, g b := by
      simpa [nsmul_eq_mul] using
        Finset.card_nsmul_le_sum (B \ A) g (g m) (fun b hb ↦ hg (hmb b hb))
    exact h1.trans (hmid.trans h2)

private def selectStep {α : Type*} [LinearOrder α] {n : ℕ} (k : ℕ) (T : α) (r : Fin n → α)
    (S : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  if T < r x ∧ S.card < k then insert x S else S

private lemma subset_foldl_selectStep {α : Type*} [LinearOrder α] {n : ℕ}
    (k : ℕ) (T : α) (r : Fin n → α) (S : Finset (Fin n)) (l : List (Fin n)) :
    S ⊆ l.foldl (selectStep k T r) S := by
  induction l generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, selectStep]
    split_ifs
    · exact (Finset.subset_insert x S).trans (ih _)
    · exact ih S

private lemma foldl_selectStep_subset {α : Type*} [LinearOrder α] {n : ℕ}
    (k : ℕ) (T : α) (r : Fin n → α) (S : Finset (Fin n)) (l : List (Fin n)) :
    l.foldl (selectStep k T r) S ⊆ S ∪ l.toFinset.filter (fun x ↦ T < r x) := by
  induction l generalizing S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, selectStep]
    split_ifs with h
    · refine (ih (insert x S)).trans ?_
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, Finset.mem_filter]
        at hz ⊢
      rcases hz with (rfl | hzS) | ⟨hzxs, hrz⟩
      · exact Or.inr ⟨Or.inl rfl, h.1⟩
      · exact Or.inl hzS
      · exact Or.inr ⟨Or.inr hzxs, hrz⟩
    · refine (ih S).trans (Finset.union_subset_union_right ?_)
      exact Finset.filter_subset_filter _ (by simp)

private lemma card_foldl_selectStep {α : Type*} [LinearOrder α] {n : ℕ}
    (k : ℕ) (T : α) (r : Fin n → α) {S : Finset (Fin n)} {l : List (Fin n)}
    (hl : l.Nodup) (hdisj : ∀ x ∈ l, x ∉ S) (hSk : S.card ≤ k) :
    (l.foldl (selectStep k T r) S).card =
      min k (S.card + (l.filter (fun x ↦ decide (T < r x))).length) := by
  induction l generalizing S with
  | nil => simp [hSk]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hx, hxs⟩
    have hxS : x ∉ S := hdisj x List.mem_cons_self
    simp only [List.foldl_cons, selectStep, List.filter_cons]
    by_cases h : T < r x ∧ S.card < k
    · have hdisj' : ∀ y ∈ xs, y ∉ insert x S := by
        intro y hy
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun hyx ↦ hx (hyx ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩
      simp only [h, and_self, ite_true]
      rw [ih hxs hdisj' (by rw [Finset.card_insert_of_notMem hxS]; omega),
        Finset.card_insert_of_notMem hxS]
      simp
      omega
    · simp only [h, ite_false]
      have hdisj' : ∀ y ∈ xs, y ∉ S := fun y hy ↦ hdisj y (List.mem_cons_of_mem x hy)
      rw [ih hxs hdisj' hSk]
      by_cases hTrx : T < r x
      · have hnotlt : ¬ S.card < k := fun hlt ↦ h ⟨hTrx, hlt⟩
        have hSkEq : S.card = k := by omega
        simp [decide_eq_true hTrx, hSkEq]
      · simp [decide_eq_false hTrx]

private lemma card_foldl_selectStep_eq_foldl_nat {α : Type*} [LinearOrder α] {n : ℕ}
    (k : ℕ) (T : α) (r : Fin n → α) {S : Finset (Fin n)} {l : List (Fin n)}
    (hl : l.Nodup) (hdisj : ∀ x ∈ l, x ∉ S) :
    (l.foldl (selectStep k T r) S).card =
      l.foldl (fun c x ↦ if T < r x ∧ c < k then c + 1 else c) S.card := by
  induction l generalizing S with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hx, hxs⟩
    have hxS : x ∉ S := hdisj x List.mem_cons_self
    simp only [List.foldl_cons, selectStep]
    by_cases h : T < r x ∧ S.card < k
    · have hdisj' : ∀ y ∈ xs, y ∉ insert x S := by
        intro y hy
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun hyx ↦ hx (hyx ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩
      simp [h, ih hxs hdisj', Finset.card_insert_of_notMem hxS]
    · simp [h, ih hxs (fun y hy ↦ hdisj y (List.mem_cons_of_mem x hy))]

private lemma mem_foldl_selectStep_append_cons {α : Type*} [LinearOrder α] {n : ℕ}
    (k : ℕ) (T : α) (r : Fin n → α) {S : Finset (Fin n)} {l₁ l₂ : List (Fin n)} {x : Fin n}
    (hnodup : (l₁ ++ x :: l₂).Nodup) (hdisj : ∀ z ∈ l₁ ++ x :: l₂, z ∉ S) :
    x ∈ (l₁ ++ x :: l₂).foldl (selectStep k T r) S ↔
      T < r x ∧ (l₁.foldl (selectStep k T r) S).card < k := by
  rw [List.foldl_append, List.foldl_cons]
  have hnodup' := List.nodup_append.mp hnodup
  have hx_l₁ : x ∉ l₁ := fun hxl₁ ↦ hnodup'.2.2 x hxl₁ x List.mem_cons_self rfl
  have hx_l₂ : x ∉ l₂ := (List.nodup_cons.mp hnodup'.2.1).1
  have hx_S : x ∉ S := hdisj x (by simp)
  have hx_S₁ : x ∉ l₁.foldl (selectStep k T r) S := by
    intro hmem
    have hsub := foldl_selectStep_subset k T r S l₁ hmem
    simp [hx_S, hx_l₁] at hsub
  simp only [selectStep]
  by_cases h : T < r x ∧ (l₁.foldl (selectStep k T r) S).card < k
  · simp [h, subset_foldl_selectStep k T r _ l₂ (Finset.mem_insert_self x _)]
  · simp only [h, ite_false, iff_false]
    intro hmem
    have hsub := foldl_selectStep_subset k T r _ l₂ hmem
    simp [hx_S₁, hx_l₂] at hsub

private lemma finRange_eq_take_append_cons {n : ℕ} (t : Fin n) :
    List.finRange n =
      List.take t.1 (List.finRange n) ++ t :: List.drop (t.1 + 1) (List.finRange n) := by
  have ht : t.1 < (List.finRange n).length := by simp
  conv_lhs =>
    rw [← List.take_append_drop t.1 (List.finRange n), List.drop_eq_getElem_cons ht]
  simp

private lemma take_finRange_eq_map {n : ℕ} (t : Fin n) :
    List.take t.1 (List.finRange n) =
      (List.finRange t.1).map (fun u : Fin t.1 ↦ ⟨u.1, Nat.lt_trans u.2 t.2⟩) := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    simp

private lemma mem_take_finRange_iff {n m : ℕ} (hm : m ≤ n) (u : Fin n) :
    u ∈ List.take m (List.finRange n) ↔ u.1 < m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_take, List.length_finRange, Nat.min_eq_left hm] at hk
    simpa using hk
  · intro hu
    refine ⟨u.1, ?_, ?_⟩
    · simp [Nat.min_eq_left hm, hu]
    · apply Fin.ext
      simp [List.getElem_take, List.getElem_finRange]

private lemma length_filter_map_take_finRange {n m : ℕ} (hm : m ≤ n)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) :
    (((List.take m (List.finRange n)).map σ).filter p).length =
      #{u : Fin n | u.1 < m ∧ p (σ u) = true} := by
  have hnodup : (((List.take m (List.finRange n)).map σ).filter p).Nodup :=
    ((List.nodup_finRange n).sublist (List.take_sublist _ _)).map σ.injective |>.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun x _ ↦ σ.symm x) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map,
      mem_take_finRange_iff hm] at hx
    rcases hx with ⟨⟨u, hu, rfl⟩, hp⟩
    simpa [hu] using hp
  · intro x₁ _ x₂ _ h
    exact σ.symm.injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨σ u, ?_, by simp⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map,
      mem_take_finRange_iff hm]
    exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩

/-! ### 1. Offline prophet selection (`prophetSelect`) -/

/-- The offline prophet's selection of up to `k` items with the largest realized values in
`r : Fin n → α`, breaking ties via `Tuple.sort r`. -/
def prophetSelect {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (r : Fin n → α) : Finset (Fin n) :=
  (Finset.univ.filter (fun j : Fin n ↦ n - k ≤ j.1)).image (Tuple.sort r)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.prophetSelect`. -/
theorem prophetSelect_def {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (r : Fin n → α) :
    prophetSelect k r =
      (Finset.univ.filter (fun j : Fin n ↦ n - k ≤ j.1)).image (Tuple.sort r) := rfl

/-- The prophet selects `min k n` items. -/
@[simp]
theorem prophetSelect_card {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (r : Fin n → α) :
    (prophetSelect k r).card = min k n := by
  rw [prophetSelect_def, Finset.card_image_of_injective _ (Tuple.sort r).injective,
    card_fin_filter_ge]
  omega

/-- The prophet's selected set is independent in `Matroid.unif k n`. -/
theorem prophetSelect_indep {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (r : Fin n → α) :
    (Matroid.unif k n).Indep (prophetSelect k r : Set (Fin n)) := by
  rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard, prophetSelect_card]
  exact Nat.cast_le.mpr (Nat.min_le_left k n)

/-- When `k ≤ n`, the prophet's selected set is a basis of `Matroid.unif k n`. -/
theorem prophetSelect_isBase {α : Type*} [LinearOrder α] {k n : ℕ} (hk : k ≤ n)
    (r : Fin n → α) :
    (Matroid.unif k n).IsBase (prophetSelect k r : Set (Fin n)) := by
  rw [Matroid.unif_isBase_iff hk, Set.encard_coe_eq_coe_finsetCard, prophetSelect_card,
    Nat.min_eq_left hk]

/-- Summing any weight function `w` over `prophetSelect k r` equals summing `w` over the top
`min k n` order statistics of `r`. -/
theorem sum_prophetSelect_eq_sum_orderStatistic {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (w : α → ℝ) (r : Fin n → α) :
    ∑ i ∈ prophetSelect k r, w (r i) =
      ∑ j : Fin n with n - k ≤ j.1, w (TauCeti.orderStatistic j r) := by
  rw [prophetSelect_def, Finset.sum_image (Tuple.sort r).injective.injOn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.orderStatistic_def]

/-- For any monotone nonnegative weight function `w`, `prophetSelect k r` maximizes the total
weight `∑ i ∈ I, w (r i)` among all independent sets `I` of `Matroid.unif k n`. -/
theorem sum_le_sum_prophetSelect {α : Type*} [LinearOrder α] {k n : ℕ}
    (w : α → ℝ) (hw : Monotone w) (hwnonneg : ∀ a, 0 ≤ w a)
    {r : Fin n → α} {I : Finset (Fin n)} (hI : (Matroid.unif k n).Indep (I : Set (Fin n))) :
    ∑ i ∈ I, w (r i) ≤ ∑ i ∈ prophetSelect k r, w (r i) := by
  let s := Tuple.sort r
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ n - k ≤ j.1)
  let J : Finset (Fin n) := I.image s.symm
  have hIcard : I.card ≤ k := by
    rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard] at hI
    exact Nat.cast_le.mp hI
  have hJcard : J.card ≤ S.card := by
    have hJc : J.card = I.card := Finset.card_image_of_injective _ s.symm.injective
    have hSc : S.card = min k n := by
      rw [card_fin_filter_ge]
      omega
    have hIn : I.card ≤ n := by
      simpa using Finset.card_le_univ I
    omega
  have hsdiff : (J \ S).card ≤ (S \ J).card := by
    have h1 := Finset.card_sdiff_add_card_inter J S
    have h2 := Finset.card_sdiff_add_card_inter S J
    rw [Finset.inter_comm S J] at h2
    omega
  have hsumJ : ∑ i ∈ I, w (r i) = ∑ j ∈ J, w (r (s j)) := by
    rw [Finset.sum_image s.symm.injective.injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [s]
  have hsumS : ∑ i ∈ prophetSelect k r, w (r i) = ∑ j ∈ S, w (r (s j)) := by
    rw [prophetSelect_def, Finset.sum_image s.injective.injOn]
  rw [hsumJ, hsumS]
  refine sum_le_sum_of_sdiff_bound (hw.comp (Tuple.monotone_sort r))
    (fun _ ↦ Finset.sum_nonneg fun b _ ↦ hwnonneg _) ?_
  intro hne
  have hpos : 0 < (J \ S).card := Finset.card_pos.mpr hne
  have hSpos : 0 < S.card := by
    have hle : (S \ J).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hSpos
  have hj₀ge : n - k ≤ j₀.1 := (Finset.mem_filter.mp hj₀).2
  have hnk : n - k < n := Nat.lt_of_le_of_lt hj₀ge j₀.2
  refine ⟨⟨n - k, hnk⟩, ?_, ?_, ?_⟩
  · intro a ha
    have ha' := (Finset.mem_sdiff.mp ha).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha'
    exact Fin.le_iff_val_le_val.mpr ha'.le
  · intro b hb
    have hb' := (Finset.mem_sdiff.mp hb).1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
    exact Fin.le_iff_val_le_val.mpr hb'
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsdiff) (hwnonneg _)

/-- Specialization of `Papers.arxiv_2306_17716.sum_le_sum_prophetSelect` to nonnegative
real-valued
items (`w = id`). -/
theorem sum_le_sum_prophetSelect_real {k n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {I : Finset (Fin n)} (hI : (Matroid.unif k n).Indep (I : Set (Fin n))) :
    ∑ i ∈ I, r i ≤ ∑ i ∈ prophetSelect k r, r i := by
  have hpos : ∀ i : Fin n, max (r i) 0 = r i := fun i ↦ max_eq_left (hr i)
  have hle := sum_le_sum_prophetSelect (fun x : ℝ ↦ max x 0)
    (fun _ _ h ↦ max_le_max_right 0 h) (fun a ↦ le_max_right a 0) (r := r) hI
  simpa only [hpos] using hle

/-- When `r` is injective, an item `i` is selected by `prophetSelect k r` if and only if strictly
fewer than `k` items have value strictly greater than `r i`. -/
theorem mem_prophetSelect_iff_of_injective {α : Type*} [LinearOrder α] {k n : ℕ}
    {r : Fin n → α} (hr : Function.Injective r) (i : Fin n) :
    i ∈ prophetSelect k r ↔ #{a : Fin n | r i < r a} < k := by
  let s := Tuple.sort r
  let j := s.symm i
  have hri : r i = r (s j) := by simp [j]
  have hmem : i ∈ prophetSelect k r ↔ n - k ≤ j.1 := by
    rw [prophetSelect_def, Finset.mem_image]
    constructor
    · rintro ⟨j', hj', hjj'⟩
      have heq : j' = j := s.injective (hjj'.trans (s.apply_symm_apply i).symm)
      subst heq
      exact (Finset.mem_filter.mp hj').2
    · intro hle
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, s.apply_symm_apply i⟩
  rw [hmem, hri, card_gt_sort_of_injective hr j]
  have hjlt : j.1 < n := j.2
  omega

/-- The total value selected by `prophetSelect k` is a measurable function of the realization
tuple `r : Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_sum_prophetSelect {k n : ℕ} :
    Measurable (fun r : Fin n → ℝ ↦ ∑ i ∈ prophetSelect k r, r i) := by
  have heq : (fun r : Fin n → ℝ ↦ ∑ i ∈ prophetSelect k r, r i) =
      fun r : Fin n → ℝ ↦ ∑ j : Fin n with n - k ≤ j.1, TauCeti.orderStatistic j r := by
    funext r
    exact sum_prophetSelect_eq_sum_orderStatistic k id r
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ TauCeti.measurable_orderStatistic j

/-! ### 2. Algorithm 1 Threshold (`algThreshold`) -/

/-- The threshold `T` computed by Algorithm 1 from the sample tuple `s : Fin n → α`: the `k`-th
largest sample value when `1 ≤ k ≤ n`, and `dflt` otherwise. -/
noncomputable def algThreshold {α : Type*} [LinearOrder α] (dflt : α) (k : ℕ) {n : ℕ}
    (s : Fin n → α) : α :=
  if h : 1 ≤ k ∧ k ≤ n then TauCeti.orderStatistic ⟨n - k, by omega⟩ s else dflt

/-- Definitional unfolding of `Papers.arxiv_2306_17716.algThreshold`. -/
theorem algThreshold_def {α : Type*} [LinearOrder α] (dflt : α) (k : ℕ) {n : ℕ}
    (s : Fin n → α) :
    algThreshold dflt k s =
      if h : 1 ≤ k ∧ k ≤ n then TauCeti.orderStatistic ⟨n - k, by omega⟩ s else dflt := rfl

/-- Outside the regime `1 ≤ k ≤ n`, `algThreshold` returns the default value `dflt`. -/
theorem algThreshold_of_not {α : Type*} [LinearOrder α] {dflt : α} {k n : ℕ} {s : Fin n → α}
    (h : ¬ (1 ≤ k ∧ k ≤ n)) :
    algThreshold dflt k s = dflt := by
  simp [algThreshold_def, h]

/-- In the regime `1 ≤ k ≤ n`, `algThreshold` equals the `(n - k)`-th ascending order statistic
(the `k`-th largest entry) of `s`. -/
theorem algThreshold_of_le {α : Type*} [LinearOrder α] {dflt : α} {k n : ℕ} {s : Fin n → α}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    algThreshold dflt k s = TauCeti.orderStatistic ⟨n - k, by omega⟩ s := by
  simp [algThreshold_def, hk1, hkn]

/-- For `1 ≤ k ≤ n`, `algThreshold dflt k s < x` holds if and only if strictly fewer than `k`
samples are at least `x`. -/
theorem algThreshold_lt_iff {α : Type*} [LinearOrder α] {dflt : α} {k n : ℕ} {s : Fin n → α}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : α) :
    algThreshold dflt k s < x ↔ #{i : Fin n | x ≤ s i} < k := by
  rw [algThreshold_of_le hk1 hkn, TauCeti.orderStatistic_lt_iff]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ s i < x))
      (Finset.univ.filter (fun i : Fin n ↦ x ≤ s i)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h2 h1
  have hunion : Finset.univ.filter (fun i : Fin n ↦ s i < x) ∪
      Finset.univ.filter (fun i : Fin n ↦ x ≤ s i) = Finset.univ := by
    ext i
    simp [lt_or_ge]
  have hpart : #{i : Fin n | s i < x} + #{i : Fin n | x ≤ s i} = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  simp only
  omega

/-- For `1 ≤ k ≤ n`, `x ≤ algThreshold dflt k s` holds if and only if at least `k` samples are
at least `x`. -/
theorem le_algThreshold_iff {α : Type*} [LinearOrder α] {dflt : α} {k n : ℕ} {s : Fin n → α}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : α) :
    x ≤ algThreshold dflt k s ↔ k ≤ #{i : Fin n | x ≤ s i} := by
  rw [← not_lt, algThreshold_lt_iff hk1 hkn x, not_lt]

/-- When `1 ≤ k ≤ n` and `s` is injective, `algThreshold dflt k s = t` if and only if `t` is
attained by some sample and `k - 1` samples strictly exceed `t`. -/
theorem algThreshold_eq_iff_of_injective {α : Type*} [LinearOrder α] {dflt : α} {k n : ℕ}
    {s : Fin n → α} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hs : Function.Injective s) (t : α) :
    algThreshold dflt k s = t ↔ (∃ i, s i = t) ∧ #{i : Fin n | t < s i} = k - 1 := by
  let j₀ : Fin n := ⟨n - k, by omega⟩
  rw [algThreshold_of_le hk1 hkn]
  constructor
  · intro heq
    have hval : s (Tuple.sort s j₀) = t := by
      simpa [TauCeti.orderStatistic_def] using heq
    refine ⟨⟨Tuple.sort s j₀, hval⟩, ?_⟩
    rw [← hval, card_gt_sort_of_injective hs j₀]
    dsimp [j₀]
    omega
  · rintro ⟨⟨i, hi⟩, hcard⟩
    let j := (Tuple.sort s).symm i
    have hval : s (Tuple.sort s j) = t := by simpa [j] using hi
    rw [← hval, card_gt_sort_of_injective hs j] at hcard
    have hjlt : j.1 < n := j.2
    have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
    rw [TauCeti.orderStatistic_def]
    change s (Tuple.sort s j₀) = t
    rw [← hjeq, hval]

/-- The Algorithm 1 threshold with default `0` is a measurable function of the sample tuple
`s : Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_algThreshold {k n : ℕ} :
    Measurable (fun s : Fin n → ℝ ↦ algThreshold 0 k s) := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · have heq : (fun s : Fin n → ℝ ↦ algThreshold 0 k s) =
        TauCeti.orderStatistic ⟨n - k, by omega⟩ := by
      funext s
      exact algThreshold_of_le h.1 h.2
    rw [heq]
    exact TauCeti.measurable_orderStatistic _
  · have heq : (fun s : Fin n → ℝ ↦ algThreshold 0 k s) = fun _ ↦ (0 : ℝ) := by
      funext s
      exact algThreshold_of_not h
    rw [heq]
    exact measurable_const

/-! ### 3. Algorithm 1 Sequential Selection (`onlineThresholdSelect`) -/

/-- Sequential threshold selection of Algorithm 1: scans items in arrival order
`σ 0, ..., σ (n - 1)` and greedily accepts each item `i` with `T < r i` while fewer than `k`
items have been accepted. -/
def onlineThresholdSelect {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : α) (r : Fin n → α) : Finset (Fin n) :=
  (List.finRange n).foldl
    (fun S t ↦ if T < r (σ t) ∧ S.card < k then insert (σ t) S else S) ∅

/-- Definitional unfolding of `Papers.arxiv_2306_17716.onlineThresholdSelect`. -/
theorem onlineThresholdSelect_def {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : α) (r : Fin n → α) :
    onlineThresholdSelect k σ T r =
      (List.finRange n).foldl
        (fun S t ↦ if T < r (σ t) ∧ S.card < k then insert (σ t) S else S) ∅ := rfl

private lemma onlineThresholdSelect_eq_foldl_map {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : α) (r : Fin n → α) :
    onlineThresholdSelect k σ T r =
      ((List.finRange n).map σ).foldl (selectStep k T r) ∅ := by
  rw [onlineThresholdSelect_def, List.foldl_map]
  rfl

/-- Every item accepted by `onlineThresholdSelect k σ T r` has realized value strictly exceeding
`T`. -/
theorem onlineThresholdSelect_subset_above {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : α) (r : Fin n → α) :
    onlineThresholdSelect k σ T r ⊆ Finset.univ.filter (fun i ↦ T < r i) := by
  rw [onlineThresholdSelect_eq_foldl_map]
  refine (foldl_selectStep_subset k T r ∅ ((List.finRange n).map σ)).trans ?_
  rw [Finset.empty_union]
  exact Finset.filter_subset_filter _ (Finset.subset_univ _)

/-- `onlineThresholdSelect k σ T r` accepts `min k #{i : Fin n | T < r i}` items. -/
@[simp]
theorem onlineThresholdSelect_card {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : α) (r : Fin n → α) :
    (onlineThresholdSelect k σ T r).card = min k #{i : Fin n | T < r i} := by
  rw [onlineThresholdSelect_eq_foldl_map]
  have hnodup : ((List.finRange n).map σ).Nodup :=
    (List.nodup_finRange n).map σ.injective
  rw [card_foldl_selectStep k T r hnodup (by simp) (by simp), Finset.card_empty, zero_add]
  congr 1
  have htake : (List.finRange n).map σ = (List.take n (List.finRange n)).map σ := by simp
  rw [htake, length_filter_map_take_finRange le_rfl σ]
  refine Finset.card_bij (fun u _ ↦ σ u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, u.2, true_and, decide_eq_true_eq] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact σ.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    simp [hi]

/-- The set selected by `onlineThresholdSelect k σ T r` is independent in `Matroid.unif k n`. -/
theorem onlineThresholdSelect_indep {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : α) (r : Fin n → α) :
    (Matroid.unif k n).Indep (onlineThresholdSelect k σ T r : Set (Fin n)) := by
  rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard, onlineThresholdSelect_card]
  exact Nat.cast_le.mpr (Nat.min_le_left k _)

/-- When at most `k` items exceed the threshold `T`, `onlineThresholdSelect k σ T r` accepts all
items exceeding `T`. -/
theorem onlineThresholdSelect_eq_filter_of_le {α : Type*} [LinearOrder α] {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) {T : α} {r : Fin n → α} (h : #{i : Fin n | T < r i} ≤ k) :
    onlineThresholdSelect k σ T r = Finset.univ.filter (fun i ↦ T < r i) := by
  refine Finset.eq_of_subset_of_card_le (onlineThresholdSelect_subset_above k σ T r) ?_
  rw [onlineThresholdSelect_card, Nat.min_eq_right h]

private lemma mem_onlineThresholdSelect_iff {α : Type*} [LinearOrder α] {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : α) (r : Fin n → α) (i : Fin n) :
    i ∈ onlineThresholdSelect k σ T r ↔
      T < r i ∧
        (((List.take (σ.symm i).1 (List.finRange n)).map σ).filter
          (fun x ↦ decide (T < r x))).length < k := by
  rw [onlineThresholdSelect_eq_foldl_map]
  have hsplit : (List.finRange n).map σ =
      (List.take (σ.symm i).1 (List.finRange n)).map σ ++
        i :: (List.drop ((σ.symm i).1 + 1) (List.finRange n)).map σ := by
    conv_lhs => rw [finRange_eq_take_append_cons (σ.symm i)]
    simp
  have hnodup : ((List.take (σ.symm i).1 (List.finRange n)).map σ ++
      i :: (List.drop ((σ.symm i).1 + 1) (List.finRange n)).map σ).Nodup := by
    rw [← hsplit]
    exact (List.nodup_finRange n).map σ.injective
  have hnodup₁ : ((List.take (σ.symm i).1 (List.finRange n)).map σ).Nodup :=
    (List.nodup_append.mp hnodup).1
  rw [hsplit, mem_foldl_selectStep_append_cons k T r hnodup (by simp),
    card_foldl_selectStep k T r hnodup₁ (by simp) (by simp), Finset.card_empty, zero_add]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- When `r` is injective and items arrive in ascending order `Tuple.sort r`, an item `i` is
accepted if and only if `T < r i` and strictly fewer than `k` items lie strictly between `T` and
`r i`. -/
theorem mem_onlineThresholdSelect_sort_iff_of_injective {α : Type*} [LinearOrder α] {k n : ℕ}
    {T : α} {r : Fin n → α} (hr : Function.Injective r) (i : Fin n) :
    i ∈ onlineThresholdSelect k (Tuple.sort r) T r ↔
      T < r i ∧ #{a : Fin n | T < r a ∧ r a < r i} < k := by
  let s := Tuple.sort r
  have hstrict : StrictMono (r ∘ s) :=
    (Tuple.monotone_sort r).strictMono_of_injective (hr.comp s.injective)
  rw [mem_onlineThresholdSelect_iff s T r i,
    length_filter_map_take_finRange (s.symm i).2.le s]
  refine and_congr_right fun _ ↦ ?_
  have hcard : #{u : Fin n | u.1 < (s.symm i).1 ∧ decide (T < r (s u)) = true} =
      #{a : Fin n | T < r a ∧ r a < r i} := by
    refine Finset.card_bij (fun u _ ↦ s u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and] at hu ⊢
      have hlt : r (s u) < r (s (s.symm i)) := hstrict (Fin.lt_def.mpr hu.1)
      exact ⟨hu.2, by simpa using hlt⟩
    · intro u₁ _ u₂ _ h
      exact s.injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨s.symm a, ?_, s.apply_symm_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, s.apply_symm_apply,
        ha.1, and_true, true_and]
      have hlt : r (s (s.symm a)) < r (s (s.symm i)) := by simpa using ha.2
      exact Fin.lt_def.mp (hstrict.lt_iff_lt.mp hlt)
  rw [hcard]

/-- Among all arrival orders `σ`, presenting items in ascending order `Tuple.sort r` minimizes
the total monotone weight `∑ i ∈ onlineThresholdSelect k σ T r, w (r i)` accepted by the
threshold mechanism. -/
theorem sum_onlineThresholdSelect_sort_le {α : Type*} [LinearOrder α] {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) (w : α → ℝ) (hw : Monotone w) (T : α) (r : Fin n → α) :
    ∑ i ∈ onlineThresholdSelect k (Tuple.sort r) T r, w (r i) ≤
      ∑ i ∈ onlineThresholdSelect k σ T r, w (r i) := by
  let s := Tuple.sort r
  let m := #{i : Fin n | T < r i}
  have hmn : m ≤ n := by
    simpa [m] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n ↦ T < r i))
  have habove : Finset.univ.filter (fun u : Fin n ↦ T < r (s u)) =
      Finset.univ.filter (fun u : Fin n ↦ n - m ≤ u.1) := by
    have hre : #{u : Fin n | T < r (s u)} = m := Finset.card_equiv s (by simp)
    have hcard_eq : #{u : Fin n | T < r (s u)} = #{u : Fin n | n - m ≤ u.1} := by
      rw [hre, card_fin_filter_ge]
      omega
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) hcard_eq.ge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_contra hlt
    push Not at hlt
    have hsub : Finset.univ.filter (fun v : Fin n ↦ u.1 ≤ v.1) ⊆
        Finset.univ.filter (fun v : Fin n ↦ T < r (s v)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact lt_of_lt_of_le hu (Tuple.monotone_sort r (Fin.le_iff_val_le_val.mpr hv))
    have hcard_le := Finset.card_le_card hsub
    rw [card_fin_filter_ge, hre] at hcard_le
    omega
  let A : Finset (Fin n) := (onlineThresholdSelect k s T r).image s.symm
  let B : Finset (Fin n) := (onlineThresholdSelect k σ T r).image s.symm
  let W : Finset (Fin n) :=
    Finset.univ.filter (fun u : Fin n ↦ n - m ≤ u.1 ∧ u.1 < n - m + min k m)
  have hW_card : W.card = min k m := by
    have hico : (Finset.Ico (n - m) (n - m + min k m)).card = min k m := by
      rw [Nat.card_Ico]
      omega
    rw [← hico]
    refine Finset.card_bij (fun (u : Fin n) _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h
      exact Fin.ext h
    · intro b hb
      rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
      exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  have hA_sub : A ⊆ W := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rw [mem_onlineThresholdSelect_iff s T r a,
      length_filter_map_take_finRange (s.symm a).2.le s] at ha
    have hu_above : s.symm a ∈ Finset.univ.filter (fun v : Fin n ↦ n - m ≤ v.1) := by
      rw [← habove]
      simp [ha.1]
    have hge : n - m ≤ (s.symm a).1 := (Finset.mem_filter.mp hu_above).2
    have hfilt : (Finset.univ.filter (fun v : Fin n ↦
        v.1 < (s.symm a).1 ∧ decide (T < r (s v)) = true)) =
        Finset.univ.filter (fun v : Fin n ↦ n - m ≤ v.1 ∧ v.1 < (s.symm a).1) := by
      ext v
      have hv_iff : T < r (s v) ↔ n - m ≤ v.1 := by
        have := Finset.ext_iff.mp habove v
        simpa using this
      simp only [Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and, hv_iff]
      tauto
    have hcnt : #{v : Fin n | n - m ≤ v.1 ∧ v.1 < (s.symm a).1} =
        (s.symm a).1 - (n - m) := by
      rw [← Nat.card_Ico (n - m) (s.symm a).1]
      refine Finset.card_bij (fun (v : Fin n) _ ↦ v.1) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ h
        exact Fin.ext h
      · intro b hb
        rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
        exact ⟨⟨b, lt_trans h2 (s.symm a).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    have hlt_k : (s.symm a).1 - (n - m) < k := by
      rw [← hcnt, ← hfilt]
      exact ha.2
    have hlt_n : (s.symm a).1 < n := (s.symm a).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, by omega⟩
  have hA_eq : A = W := by
    refine Finset.eq_of_subset_of_card_le hA_sub ?_
    rw [hW_card, Finset.card_image_of_injective _ s.symm.injective, onlineThresholdSelect_card]
  have hB_sub : B ⊆ Finset.univ.filter (fun u : Fin n ↦ n - m ≤ u.1) := by
    rw [← habove]
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨b, hb, rfl⟩
    have hb' := onlineThresholdSelect_subset_above k σ T r hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
    simpa using hb'
  have hAB_card : A.card = B.card := by
    simp only [A, B, Finset.card_image_of_injective _ s.symm.injective, onlineThresholdSelect_card]
  have hsdiff_card : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    omega
  have hsumA : ∑ i ∈ onlineThresholdSelect k s T r, w (r i) = ∑ u ∈ A, w (r (s u)) := by
    rw [Finset.sum_image s.symm.injective.injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [s]
  have hsumB : ∑ i ∈ onlineThresholdSelect k σ T r, w (r i) = ∑ u ∈ B, w (r (s u)) := by
    rw [Finset.sum_image s.symm.injective.injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [s]
  rw [hsumA, hsumB]
  refine sum_le_sum_of_sdiff_bound (hw.comp (Tuple.monotone_sort r)) ?_ ?_
  · intro hemp
    have hBemp : B \ A = ∅ :=
      Finset.card_eq_zero.mp (by rw [← hsdiff_card, hemp, Finset.card_empty])
    rw [hBemp, Finset.sum_empty]
  · intro hne
    have hBne : (B \ A).Nonempty :=
      Finset.card_pos.mp (by rw [← hsdiff_card]; exact Finset.card_pos.mpr hne)
    obtain ⟨b₀, hb₀⟩ := hBne
    have hb₀_in : n - m ≤ b₀.1 := (Finset.mem_filter.mp (hB_sub (Finset.mem_sdiff.mp hb₀).1)).2
    have hb₀_out : b₀ ∉ W := by
      rw [← hA_eq]
      exact (Finset.mem_sdiff.mp hb₀).2
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hb₀_out
    have hge_u : n - m + min k m ≤ b₀.1 := hb₀_out hb₀_in
    refine ⟨⟨n - m + min k m, lt_of_le_of_lt hge_u b₀.2⟩, ?_, ?_, ?_⟩
    · intro a ha
      have haW : a ∈ W := hA_eq ▸ (Finset.mem_sdiff.mp ha).1
      exact Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp haW).2.2.le
    · intro b hb
      have hb_in : n - m ≤ b.1 := (Finset.mem_filter.mp (hB_sub (Finset.mem_sdiff.mp hb).1)).2
      have hb_out : b ∉ W := by
        rw [← hA_eq]
        exact (Finset.mem_sdiff.mp hb).2
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hb_out
      exact Fin.le_iff_val_le_val.mpr (hb_out hb_in)
    · rw [hsdiff_card]

/-- Specialization of `Papers.arxiv_2306_17716.sum_onlineThresholdSelect_sort_le` to real-valued
items
(`w = id`). -/
theorem sum_onlineThresholdSelect_sort_le_real {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) (T : ℝ) (r : Fin n → ℝ) :
    ∑ i ∈ onlineThresholdSelect k (Tuple.sort r) T r, r i ≤
      ∑ i ∈ onlineThresholdSelect k σ T r, r i :=
  sum_onlineThresholdSelect_sort_le σ id monotone_id T r

private lemma measurableSet_foldl_selectStep {n : ℕ} (k : ℕ)
    {T : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hT : Measurable T)
    (l : List (Fin n)) (S₀ S : Finset (Fin n)) :
    MeasurableSet {sr : (Fin n → ℝ) × (Fin n → ℝ) |
      l.foldl (fun A i ↦ selectStep k (T sr) sr.2 A i) S₀ = S} := by
  induction l generalizing S₀ with
  | nil =>
    by_cases h : S₀ = S
    · subst h
      simp
    · have hemp : {sr : (Fin n → ℝ) × (Fin n → ℝ) | S₀ = S} = ∅ := by
        ext sr
        simp [h]
      simp [hemp]
  | cons i xs ih =>
    let E : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      {sr | T sr < sr.2 i ∧ S₀.card < k}
    have hE : MeasurableSet E := by
      by_cases hk : S₀.card < k
      · have hEeq : E = {sr : (Fin n → ℝ) × (Fin n → ℝ) | T sr < sr.2 i} := by
          ext sr
          simp [E, hk]
        rw [hEeq]
        exact measurableSet_lt hT ((measurable_pi_apply i).comp measurable_snd)
      · have hEeq : E = ∅ := by
          ext sr
          simp [E, hk]
        rw [hEeq]
        exact MeasurableSet.empty
    have hset : {sr : (Fin n → ℝ) × (Fin n → ℝ) |
        (i :: xs).foldl (fun A j ↦ selectStep k (T sr) sr.2 A j) S₀ = S} =
        (E ∩ {sr | xs.foldl (fun A j ↦ selectStep k (T sr) sr.2 A j) (insert i S₀) = S}) ∪
          (Eᶜ ∩ {sr | xs.foldl (fun A j ↦ selectStep k (T sr) sr.2 A j) S₀ = S}) := by
      ext sr
      simp only [List.foldl_cons, selectStep, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, E]
      by_cases h : T sr < sr.2 i ∧ S₀.card < k <;> simp [h]
    rw [hset]
    exact (hE.inter (ih (insert i S₀))).union (hE.compl.inter (ih S₀))

/-- For fixed `k`, `n`, and arrival order `σ`, the total realized value accepted by Algorithm 1 is
a measurable function of the sample-realization pair `(s, r) : (Fin n → ℝ) × (Fin n → ℝ)`. -/
@[fun_prop]
theorem measurable_sum_onlineThresholdSelect {k n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i ∈ onlineThresholdSelect k σ (algThreshold 0 k sr.1) sr.2, sr.2 i) := by
  let T : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun sr ↦ algThreshold 0 k sr.1
  have hT : Measurable T := measurable_algThreshold.comp measurable_fst
  have hrepr : (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i ∈ onlineThresholdSelect k σ (T sr) sr.2, sr.2 i) =
      fun sr ↦ ∑ S : Finset (Fin n),
        if onlineThresholdSelect k σ (T sr) sr.2 = S then ∑ i ∈ S, sr.2 i else 0 := by
    funext sr
    simp
  rw [hrepr]
  refine Finset.measurable_sum _ fun S _ ↦ ?_
  have hmeasSet : MeasurableSet {sr : (Fin n → ℝ) × (Fin n → ℝ) |
      onlineThresholdSelect k σ (T sr) sr.2 = S} := by
    have heq : {sr : (Fin n → ℝ) × (Fin n → ℝ) |
        onlineThresholdSelect k σ (T sr) sr.2 = S} =
        {sr : (Fin n → ℝ) × (Fin n → ℝ) |
          ((List.finRange n).map σ).foldl (fun A i ↦ selectStep k (T sr) sr.2 A i) ∅ = S} := by
      ext sr
      simp [onlineThresholdSelect_eq_foldl_map]
    rw [heq]
    exact measurableSet_foldl_selectStep k hT ((List.finRange n).map σ) ∅ S
  have hsumS : Measurable (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i ∈ S, sr.2 i) :=
    Finset.measurable_sum S fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
  exact Measurable.ite hmeasSet hsumS measurable_const

/-! ### 4. Causal Deterministic Online Mechanism Interface -/

/-- The set of items accepted by a causal deterministic online decision rule `decide`, where the
decision at step `t : Fin n` depends only on the sample tuple `s : Fin n → ℝ` and the observed
prefix of realizations `j ↦ r j` for `j ≤ t`. -/
def onlineAcceptedSet {n : ℕ}
    (decide : (t : Fin n) → (Fin n → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool)
    (s r : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun t : Fin n ↦
    decide t s (fun j ↦ r ⟨j.1, Nat.lt_of_lt_of_le j.2 t.2⟩))

/-- Definitional unfolding of `Papers.arxiv_2306_17716.onlineAcceptedSet`. -/
theorem onlineAcceptedSet_def {n : ℕ}
    (decide : (t : Fin n) → (Fin n → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool)
    (s r : Fin n → ℝ) :
    onlineAcceptedSet decide s r =
      Finset.univ.filter (fun t : Fin n ↦
        decide t s (fun j ↦ r ⟨j.1, Nat.lt_of_lt_of_le j.2 t.2⟩)) := rfl

/-- Membership characterization for `Papers.arxiv_2306_17716.onlineAcceptedSet`. -/
@[simp]
theorem mem_onlineAcceptedSet_iff {n : ℕ}
    (decide : (t : Fin n) → (Fin n → ℝ) → (Fin (t.1 + 1) → ℝ) → Bool)
    (s r : Fin n → ℝ) (t : Fin n) :
    t ∈ onlineAcceptedSet decide s r ↔
      decide t s (fun j ↦ r ⟨j.1, Nat.lt_of_lt_of_le j.2 t.2⟩) = true := by
  simp [onlineAcceptedSet_def]

/-- Causal deterministic online decision rule for Algorithm 1: at step `t : Fin n`, computes the
threshold `T = algThreshold 0 k s`, counts how many prior items `0, ..., t - 1` were accepted using
`prefixR`, and accepts item `t` if and only if `T < prefixR (Fin.last t.1)` and the prior accepted
count is strictly less than `k`. -/
noncomputable def algorithmOneRule (k n : ℕ) (t : Fin n) (s : Fin n → ℝ)
    (prefixR : Fin (t.1 + 1) → ℝ) : Bool :=
  let T := algThreshold 0 k s
  let priorCount := (List.finRange t.1).foldl
    (fun (c : ℕ) (u : Fin t.1) ↦ if T < prefixR u.castSucc ∧ c < k then c + 1 else c) 0
  decide (T < prefixR (Fin.last t.1) ∧ priorCount < k)

/-- Evaluating the causal rule `algorithmOneRule k n` on `(s, r)` yields the exact same accepted
set as `onlineThresholdSelect k (Equiv.refl (Fin n)) (algThreshold 0 k s) r`. -/
theorem onlineAcceptedSet_algorithmOneRule (k n : ℕ) (s r : Fin n → ℝ) :
    onlineAcceptedSet (algorithmOneRule k n) s r =
      onlineThresholdSelect k (Equiv.refl (Fin n)) (algThreshold 0 k s) r := by
  ext t
  rw [mem_onlineAcceptedSet_iff, onlineThresholdSelect_eq_foldl_map]
  have hsplit : (List.finRange n).map (Equiv.refl (Fin n)) =
      List.take t.1 (List.finRange n) ++ t :: List.drop (t.1 + 1) (List.finRange n) := by
    simp only [Equiv.coe_refl, List.map_id]
    exact finRange_eq_take_append_cons t
  have hnodup : (List.take t.1 (List.finRange n) ++
      t :: List.drop (t.1 + 1) (List.finRange n)).Nodup := by
    rw [← hsplit]
    exact (List.nodup_finRange n).map (Equiv.refl (Fin n)).injective
  have hnodup₁ : (List.take t.1 (List.finRange n)).Nodup :=
    (List.nodup_append.mp hnodup).1
  rw [hsplit, mem_foldl_selectStep_append_cons k (algThreshold 0 k s) r hnodup (by simp),
    card_foldl_selectStep_eq_foldl_nat k (algThreshold 0 k s) r hnodup₁ (by simp),
    Finset.card_empty, take_finRange_eq_map t, List.foldl_map]
  simp [algorithmOneRule]

/-- The set accepted by `algorithmOneRule k n` is always independent in `Matroid.unif k n`. -/
theorem algorithmOneRule_indep (k n : ℕ) (s r : Fin n → ℝ) :
    (Matroid.unif k n).Indep (onlineAcceptedSet (algorithmOneRule k n) s r : Set (Fin n)) := by
  rw [onlineAcceptedSet_algorithmOneRule]
  exact onlineThresholdSelect_indep k (Equiv.refl (Fin n)) (algThreshold 0 k s) r

/-! ### 5. Concrete 3-item verification witness -/

private lemma fin3_filter_eq {p : Fin 3 → Prop} [DecidablePred p] (s : Finset (Fin 3))
    (h0 : p 0 ↔ 0 ∈ s) (h1 : p 1 ↔ 1 ∈ s) (h2 : p 2 ↔ 2 ∈ s) :
    Finset.univ.filter p = s := by
  ext i
  rw [Finset.mem_filter]
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Concrete 3-item verification witness (`k = 2`, `n = 3`) evaluating `algThreshold 0 2`,
`prophetSelect 2`, and `onlineThresholdSelect 2` on `s = ![1, 5, 3]` and `r = ![4, 2, 6]`, and
instantiating `sum_onlineThresholdSelect_sort_le_real` and `sum_le_sum_prophetSelect_real`. -/
theorem algorithm_fin3_witness :
    let s : Fin 3 → ℝ := ![1, 5, 3]
    let r : Fin 3 → ℝ := ![4, 2, 6]
    algThreshold 0 2 s = 3 ∧
      prophetSelect 2 r = {0, 2} ∧
      onlineThresholdSelect 2 (Equiv.refl (Fin 3)) (algThreshold 0 2 s) r = {0, 2} ∧
      onlineThresholdSelect 2 (Tuple.sort r) 1 r = {0, 1} ∧
      ∑ i ∈ prophetSelect 2 r, r i = 10 ∧
      ∑ i ∈ onlineThresholdSelect 2 (Tuple.sort r) (algThreshold 0 2 s) r, r i ≤
        ∑ i ∈ onlineThresholdSelect 2 (Equiv.refl (Fin 3)) (algThreshold 0 2 s) r, r i ∧
      ∑ i ∈ onlineThresholdSelect 2 (Equiv.refl (Fin 3)) (algThreshold 0 2 s) r, r i ≤
        ∑ i ∈ prophetSelect 2 r, r i := by
  dsimp only
  have fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i
    fin_cases i <;> simp
  have hs_inj : Function.Injective (![1, 5, 3] : Fin 3 → ℝ) := by
    intro a b h
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      simp at h ⊢
  have hr_inj : Function.Injective (![4, 2, 6] : Fin 3 → ℝ) := by
    intro a b h
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      simp at h ⊢
  have hT : algThreshold 0 2 (![1, 5, 3] : Fin 3 → ℝ) = 3 := by
    rw [algThreshold_eq_iff_of_injective (by decide) (by decide) hs_inj]
    refine ⟨⟨2, by simp⟩, ?_⟩
    have hfilt : (Finset.univ.filter (fun i : Fin 3 ↦ (3 : ℝ) < ![1, 5, 3] i)) = {1} :=
      fin3_filter_eq {1} (by simp) (by simp; norm_num) (by simp)
    rw [hfilt]
    simp
  have hP : prophetSelect 2 (![4, 2, 6] : Fin 3 → ℝ) = {0, 2} := by
    ext i
    rw [mem_prophetSelect_iff_of_injective hr_inj]
    rcases fin3_cases i with rfl | rfl | rfl
    · have hf : (Finset.univ.filter (fun a : Fin 3 ↦
          (![4, 2, 6] : Fin 3 → ℝ) 0 < ![4, 2, 6] a)) = {2} :=
        fin3_filter_eq {2} (by simp) (by simp; norm_num) (by simp; norm_num)
      rw [hf]
      simp
    · have hf : (Finset.univ.filter (fun a : Fin 3 ↦
          (![4, 2, 6] : Fin 3 → ℝ) 1 < ![4, 2, 6] a)) = {0, 2} :=
        fin3_filter_eq {0, 2}
          (by simp; norm_num) (by simp) (by simp; norm_num)
      rw [hf]
      simp
    · have hf : (Finset.univ.filter (fun a : Fin 3 ↦
          (![4, 2, 6] : Fin 3 → ℝ) 2 < ![4, 2, 6] a)) = ∅ :=
        fin3_filter_eq ∅ (by simp; norm_num) (by simp; norm_num) (by simp)
      rw [hf]
      simp
  have hO_refl :
      onlineThresholdSelect 2 (Equiv.refl (Fin 3))
        (algThreshold 0 2 (![1, 5, 3] : Fin 3 → ℝ)) (![4, 2, 6] : Fin 3 → ℝ) = {0, 2} := by
    rw [hT]
    have hf : (Finset.univ.filter (fun i : Fin 3 ↦ (3 : ℝ) < ![4, 2, 6] i)) = {0, 2} :=
      fin3_filter_eq {0, 2} (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    rw [onlineThresholdSelect_eq_filter_of_le (Equiv.refl (Fin 3)) (by rw [hf]; simp), hf]
  have hO_sort1 :
      onlineThresholdSelect 2 (Tuple.sort (![4, 2, 6] : Fin 3 → ℝ)) 1 (![4, 2, 6] : Fin 3 → ℝ) =
        {0, 1} := by
    ext i
    rw [mem_onlineThresholdSelect_sort_iff_of_injective hr_inj]
    rcases fin3_cases i with rfl | rfl | rfl
    · have hf : (Finset.univ.filter (fun a : Fin 3 ↦
          (1 : ℝ) < ![4, 2, 6] a ∧ (![4, 2, 6] : Fin 3 → ℝ) a < ![4, 2, 6] 0)) = {1} :=
        fin3_filter_eq {1} (by simp) (by simp; norm_num) (by simp; norm_num)
      rw [hf]
      simp
    · have hf : (Finset.univ.filter (fun a : Fin 3 ↦
          (1 : ℝ) < ![4, 2, 6] a ∧ (![4, 2, 6] : Fin 3 → ℝ) a < ![4, 2, 6] 1)) = ∅ :=
        fin3_filter_eq ∅ (by simp; norm_num) (by simp) (by simp; norm_num)
      rw [hf]
      simp
    · have hf : (Finset.univ.filter (fun a : Fin 3 ↦
          (1 : ℝ) < ![4, 2, 6] a ∧ (![4, 2, 6] : Fin 3 → ℝ) a < ![4, 2, 6] 2)) = {0, 1} :=
        fin3_filter_eq {0, 1}
          (by simp; norm_num) (by simp; norm_num) (by simp)
      rw [hf]
      simp
  have hsumP : ∑ i ∈ prophetSelect 2 (![4, 2, 6] : Fin 3 → ℝ), (![4, 2, 6] : Fin 3 → ℝ) i = 10 := by
    rw [hP, Finset.sum_pair (by decide)]
    norm_num
  have hr_nonneg : ∀ i : Fin 3, (0 : ℝ) ≤ (![4, 2, 6] : Fin 3 → ℝ) i := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp
  refine ⟨hT, hP, hO_refl, hO_sort1, hsumP, ?_, ?_⟩
  · exact sum_onlineThresholdSelect_sort_le_real (Equiv.refl (Fin 3)) _ _
  · exact sum_le_sum_prophetSelect_real hr_nonneg
      (onlineThresholdSelect_indep 2 (Equiv.refl (Fin 3)) _ _)

end Papers.arxiv_2306_17716
