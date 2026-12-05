module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2306_17716.TwoPointProphet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected Gain of the Gambler in the Two-Point Model (Section 1.5)

This module formalizes Section 1.5 of Pashkovich and Sayutina:
lower-bounding the probability `q_j` that Algorithm 1 accepts element `j` under worst-case arrival
order `Tuple.sort r` in the two-point model across all regimes (`j ≤ j^* - 2`, `j = j^* - 1`,
`j = j^*`, `j^* < j < k^*`, and `j ≥ k^*`), and deducing that for any arrival order `σ` and
nonnegative monotone weight function `weight`, the gambler's expected gain is at least
`∑ j, q_j * weight (w_j)`.

## Main declarations

* `Papers.arxiv_2306_17716.gamblerAcceptEvent`, `Papers.arxiv_2306_17716.gamblerAcceptAtEvent`:
  events that
  element `j` is an `R`-element accepted by Algorithm 1 under worst-case arrival order (overall and
  at threshold `w_t`).
* `Papers.arxiv_2306_17716.twoPoint_gambler_accept_prob_ge`: lower bound `q_j`
  on the acceptance probability of element `j` by Algorithm 1 in the two-point model.
* `Papers.arxiv_2306_17716.twoPoint_expected_gambler_gain_ge`: lower bound `∑ j, q_j * weight
  (w_j)` on the expected weight collected by Algorithm 1 under any arrival
  order `σ`.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* Section 1.5, Lemma 1.2 (`\label{lm:gambler_prob}`, lines 179–421):
  `Papers.arxiv_2306_17716.twoPoint_gambler_accept_prob_ge` and
  `Papers.arxiv_2306_17716.twoPoint_expected_gambler_gain_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2306_17716

open ProbabilityTheory

/-! ### 1. Threshold-slice acceptance events and disjointness -/

/-- The event (set of coin-flip configurations `b : Fin n → Bool`) that element `j : Fin (2 * n)`
is an `R`-element and is accepted by Algorithm 1 under worst-case arrival order `Tuple.sort r`. -/
def gamblerAcceptEvent {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    (y z : Fin n → α) (j : Fin (2 * n)) : Set (Fin n → Bool) :=
  {b : Fin n → Bool |
    twoPointIsR y z b j = true ∧
      twoPointItemOf y z j ∈
        onlineThresholdSelect 2 (Tuple.sort (twoPointRealization y z b))
          (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b)}

/-- Definitional unfolding of `Papers.arxiv_2306_17716.gamblerAcceptEvent`. -/
theorem gamblerAcceptEvent_def {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    (y z : Fin n → α) (j : Fin (2 * n)) :
    gamblerAcceptEvent dflt y z j =
      {b : Fin n → Bool |
        twoPointIsR y z b j = true ∧
          twoPointItemOf y z j ∈
            onlineThresholdSelect 2 (Tuple.sort (twoPointRealization y z b))
              (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b)} := rfl

/-- The sub-event of `gamblerAcceptEvent dflt y z j` where the Algorithm 1 threshold equals
`twoPointWeightSeq y z t`. -/
def gamblerAcceptAtEvent {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    (y z : Fin n → α) (j t : Fin (2 * n)) : Set (Fin n → Bool) :=
  {b : Fin n → Bool |
    twoPointIsR y z b j = true ∧
      algThreshold dflt 2 (twoPointSample y z b) = twoPointWeightSeq y z t ∧
      twoPointItemOf y z j ∈
        onlineThresholdSelect 2 (Tuple.sort (twoPointRealization y z b))
          (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b)}

/-- Definitional unfolding of `Papers.arxiv_2306_17716.gamblerAcceptAtEvent`. -/
theorem gamblerAcceptAtEvent_def {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    (y z : Fin n → α) (j t : Fin (2 * n)) :
    gamblerAcceptAtEvent dflt y z j t =
      {b : Fin n → Bool |
        twoPointIsR y z b j = true ∧
          algThreshold dflt 2 (twoPointSample y z b) = twoPointWeightSeq y z t ∧
          twoPointItemOf y z j ∈
            onlineThresholdSelect 2 (Tuple.sort (twoPointRealization y z b))
              (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b)} := rfl

private lemma gamblerAcceptAtEvent_subset {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    (y z : Fin n → α) (j t : Fin (2 * n)) :
    gamblerAcceptAtEvent dflt y z j t ⊆ gamblerAcceptEvent dflt y z j := by
  intro b hb
  rw [gamblerAcceptAtEvent_def] at hb
  rw [gamblerAcceptEvent_def]
  exact ⟨hb.1, hb.2.2⟩

private lemma gamblerAcceptAtEvent_disjoint {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (j : Fin (2 * n)) {t₁ t₂ : Fin (2 * n)} (hne : t₁ ≠ t₂) :
    Disjoint (gamblerAcceptAtEvent dflt y z j t₁) (gamblerAcceptAtEvent dflt y z j t₂) := by
  rw [Set.disjoint_left]
  intro b hb₁ hb₂
  rw [gamblerAcceptAtEvent_def] at hb₁ hb₂
  have heq : twoPointWeightSeq y z t₁ = twoPointWeightSeq y z t₂ := hb₁.2.1.symm.trans hb₂.2.1
  exact hne ((twoPointWeightSeq_strictAnti hinj).injective heq)

private lemma uniformOn_gambler_accept_ge_one {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    (y z : Fin n → α) (j t₁ : Fin (2 * n)) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₁) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) :=
  MeasureTheory.measureReal_mono (gamblerAcceptAtEvent_subset dflt y z j t₁)

private lemma uniformOn_gambler_accept_ge_two {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (j t₁ t₂ : Fin (2 * n)) (h12 : t₁ < t₂) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₁) +
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₂) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  rw [← MeasureTheory.measureReal_union (gamblerAcceptAtEvent_disjoint dflt hinj j h12.ne)
    MeasurableSet.of_discrete]
  refine MeasureTheory.measureReal_mono ?_
  exact Set.union_subset (gamblerAcceptAtEvent_subset dflt y z j t₁)
    (gamblerAcceptAtEvent_subset dflt y z j t₂)

private lemma uniformOn_gambler_accept_ge_three {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (j t₁ t₂ t₃ : Fin (2 * n)) (h12 : t₁ < t₂) (h23 : t₂ < t₃) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₁) +
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₂) +
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₃) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  have hd12 := gamblerAcceptAtEvent_disjoint dflt hinj j h12.ne
  have hd13 := gamblerAcceptAtEvent_disjoint dflt hinj j (lt_trans h12 h23).ne
  have hd23 := gamblerAcceptAtEvent_disjoint dflt hinj j h23.ne
  have hd12_3 : Disjoint (gamblerAcceptAtEvent dflt y z j t₁ ∪ gamblerAcceptAtEvent dflt y z j t₂)
      (gamblerAcceptAtEvent dflt y z j t₃) := Set.disjoint_union_left.mpr ⟨hd13, hd23⟩
  rw [← MeasureTheory.measureReal_union hd12 MeasurableSet.of_discrete,
    ← MeasureTheory.measureReal_union hd12_3 MeasurableSet.of_discrete]
  refine MeasureTheory.measureReal_mono ?_
  exact Set.union_subset
    (Set.union_subset (gamblerAcceptAtEvent_subset dflt y z j t₁)
      (gamblerAcceptAtEvent_subset dflt y z j t₂))
    (gamblerAcceptAtEvent_subset dflt y z j t₃)

/-! ### 2. Threshold-slice cylinder lower bound -/

private lemma card_filter_between_fin {m : ℕ} (j t : Fin m) :
    #{u : Fin m | j < u ∧ u < t} = t.1 - (j.1 + 1) := by
  refine (Finset.card_bij (fun (u : Fin m) _ ↦ u.1) ?_ ?_ ?_).trans (Nat.card_Ioo j.1 t.1)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp hu.1, Fin.lt_def.mp hu.2⟩
  · intro u₁ _ u₂ _ h
    exact Fin.ext h
  · intro x hx
    rcases Finset.mem_Ioo.mp hx with ⟨hx1, hx2⟩
    exact ⟨⟨x, lt_trans hx2 t.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hx1, Fin.lt_def.mpr hx2⟩, rfl⟩

private lemma algThreshold_eq_weightSeq_of_prefix_pair {α : Type*} [LinearOrder α] {n : ℕ}
    (dflt : α) {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {s₁ t : Fin (2 * n)} (hs₁t : s₁ < t) {b : Fin n → Bool}
    (hpref : twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) = {s₁, t}) :
    algThreshold dflt 2 (twoPointSample y z b) = twoPointWeightSeq y z t := by
  rw [algThreshold_eq_iff_of_injective (by decide) hn (twoPointSample_injective hinj b)
    (twoPointWeightSeq y z t)]
  refine ⟨?_, ?_⟩
  · apply (exists_sample_eq_weightSeq_iff hinj b t).mpr
    have ht_mem : t ∈ twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) := by
      rw [hpref]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (mem_twoPointSSet_iff y z b t).mp (Finset.mem_inter.mp ht_mem).1
  · rw [card_sample_gt_weightSeq hinj b t]
    have hfilt : Finset.univ.filter (fun u : Fin (2 * n) ↦ u < t ∧ twoPointIsS y z b u = true) =
        {s₁} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hut, hs⟩
        have hu_pref : u ∈ twoPointPrefix n (t.1 + 1) := by
          simp only [mem_twoPointPrefix_iff]
          exact Nat.lt_succ_of_lt (Fin.lt_def.mp hut)
        have hu_in : u ∈ twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) :=
          Finset.mem_inter.mpr ⟨(mem_twoPointSSet_iff y z b u).mpr hs, hu_pref⟩
        rw [hpref, Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with rfl | rfl
        · rfl
        · exact absurd hut (lt_irrefl _)
      · rintro rfl
        have hu_in : u ∈ twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) := by
          rw [hpref]
          exact Finset.mem_insert_self _ _
        exact ⟨hs₁t, (mem_twoPointSSet_iff y z b u).mp (Finset.mem_inter.mp hu_in).1⟩
    rw [hfilt, Finset.card_singleton]

private lemma gambler_accept_of_prefix_pair {α : Type*} [LinearOrder α] {n : ℕ}
    (dflt : α) {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j s₁ t : Fin (2 * n)} (hjt : j < t) (hs₁t : s₁ < t) (hs₁j : s₁ ≠ j)
    (hcase : t.1 ≤ j.1 + 2 ∨ (t.1 = j.1 + 3 ∧ j < s₁)) {b : Fin n → Bool}
    (hpref : twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) = {s₁, t}) :
    b ∈ gamblerAcceptAtEvent dflt y z j t := by
  rw [gamblerAcceptAtEvent_def]
  have hT := algThreshold_eq_weightSeq_of_prefix_pair dflt hinj hn hs₁t hpref
  have hjR : twoPointIsR y z b j = true := by
    rw [twoPointIsR_def, Bool.not_eq_true']
    cases hs : twoPointIsS y z b j
    · rfl
    · exfalso
      have hj_pref : j ∈ twoPointPrefix n (t.1 + 1) := by
        simp only [mem_twoPointPrefix_iff]
        exact Nat.lt_succ_of_lt (Fin.lt_def.mp hjt)
      have hj_in : j ∈ twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) :=
        Finset.mem_inter.mpr ⟨(mem_twoPointSSet_iff y z b j).mpr hs, hj_pref⟩
      rw [hpref, Finset.mem_insert, Finset.mem_singleton] at hj_in
      rcases hj_in with h1 | h2
      · exact hs₁j h1.symm
      · exact hjt.ne h2
  refine ⟨hjR, hT, ?_⟩
  rw [hT, mem_onlineThresholdSelect_sort_iff_of_injective (twoPointRealization_injective hinj b)]
  have hreal : twoPointRealization y z b (twoPointItemOf y z j) = twoPointWeightSeq y z j :=
    (real_eq_weightSeq_iff hinj b (twoPointItemOf y z j) j).mpr ⟨hjR, rfl⟩
  rw [hreal, card_real_between_weightSeq hinj b j t]
  refine ⟨twoPointWeightSeq_strictAnti hinj hjt, ?_⟩
  let B : Finset (Fin (2 * n)) := Finset.univ.filter (fun u : Fin (2 * n) ↦ j < u ∧ u < t)
  have hfilt : Finset.univ.filter (fun u : Fin (2 * n) ↦
      j < u ∧ u < t ∧ twoPointIsR y z b u = true) = B.erase s₁ := by
    ext u
    simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hju, hut, huR⟩
      refine ⟨?_, hju, hut⟩
      intro heq
      subst heq
      have hs₁_in : u ∈ twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) := by
        rw [hpref]
        exact Finset.mem_insert_self _ _
      have hs₁_S : twoPointIsS y z b u = true :=
        (mem_twoPointSSet_iff y z b u).mp (Finset.mem_inter.mp hs₁_in).1
      rw [twoPointIsR_def, hs₁_S] at huR
      cases huR
    · rintro ⟨hne, hju, hut⟩
      refine ⟨hju, hut, ?_⟩
      rw [twoPointIsR_def, Bool.not_eq_true']
      cases hs : twoPointIsS y z b u
      · rfl
      · exfalso
        have hu_pref : u ∈ twoPointPrefix n (t.1 + 1) := by
          simp only [mem_twoPointPrefix_iff]
          exact Nat.lt_succ_of_lt (Fin.lt_def.mp hut)
        have hu_in : u ∈ twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) :=
          Finset.mem_inter.mpr ⟨(mem_twoPointSSet_iff y z b u).mpr hs, hu_pref⟩
        rw [hpref, Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h1 | h2
        · exact hne h1
        · exact hut.ne h2
  rw [hfilt]
  have hB_card : B.card = t.1 - (j.1 + 1) := card_filter_between_fin j t
  rcases hcase with hle2 | ⟨heq3, hjs₁⟩
  · have herase_le : (B.erase s₁).card ≤ B.card := Finset.card_erase_le
    omega
  · have hs₁_mem : s₁ ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hjs₁, hs₁t⟩
    rw [Finset.card_erase_of_mem hs₁_mem, hB_card]
    omega

private lemma uniformOn_gambler_threshold_ge {α : Type*} [LinearOrder α] {n : ℕ}
    (dflt : α) {y z : Fin n → α} (hyz : ∀ i, z i < y i)
    (hinj : Function.Injective (Sum.elim y z)) (hn : 2 ≤ n)
    (j t : Fin (2 * n)) (hjt : j < t)
    (S₁ : Finset (Fin (2 * n)))
    (hS₁ : ∀ s₁ ∈ S₁, s₁ < t ∧ s₁ ≠ j ∧ (t.1 ≤ j.1 + 2 ∨ (t.1 = j.1 + 3 ∧ j < s₁)) ∧
      twoPointConsistent y z (t.1 + 1) ({s₁, t} : Finset (Fin (2 * n)))) :
    (S₁.card : ℝ) / (2 : ℝ) ^ ((t.1 + 1) - twoPointZPrefixCard y z (t.1 + 1)) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t) := by
  classical
  let ℱ : Finset (Finset (Fin (2 * n))) :=
    S₁.image (fun s₁ ↦ ({s₁, t} : Finset (Fin (2 * n))))
  have hinjOn : Set.InjOn (fun s₁ : Fin (2 * n) ↦ ({s₁, t} : Finset (Fin (2 * n)))) S₁ := by
    intro s₁ hs₁ s₂ _ h
    dsimp only at h
    have hs₁_in : s₁ ∈ ({s₂, t} : Finset (Fin (2 * n))) := by
      rw [← h]
      exact Finset.mem_insert_self _ _
    rw [Finset.mem_insert, Finset.mem_singleton] at hs₁_in
    rcases hs₁_in with rfl | rfl
    · rfl
    · exact absurd (hS₁ s₁ hs₁).1 (lt_irrefl _)
  have hℱ_card : ℱ.card = S₁.card := Finset.card_image_of_injOn hinjOn
  have hℱ_valid : ∀ C ∈ ℱ, C ⊆ twoPointPrefix n (t.1 + 1) ∧ twoPointConsistent y z (t.1 + 1) C := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨s₁, hs₁, rfl⟩
    refine ⟨?_, (hS₁ s₁ hs₁).2.2.2⟩
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [mem_twoPointPrefix_iff]
    rcases hu with rfl | rfl
    · exact Nat.lt_succ_of_lt (Fin.lt_def.mp (hS₁ u hs₁).1)
    · exact Nat.lt_succ_self _
  have hsub : {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) ∈ ℱ} ⊆
      gamblerAcceptAtEvent dflt y z j t := by
    intro b hb
    rw [Set.mem_ofPred_eq] at hb
    rcases Finset.mem_image.mp hb with ⟨s₁, hs₁, hpref⟩
    have hprop := hS₁ s₁ hs₁
    exact gambler_accept_of_prefix_pair dflt hinj hn hjt hprop.1 hprop.2.1 hprop.2.2.1 hpref.symm
  calc
    (S₁.card : ℝ) / (2 : ℝ) ^ ((t.1 + 1) - twoPointZPrefixCard y z (t.1 + 1))
        = (ℱ.card : ℝ) / (2 : ℝ) ^ ((t.1 + 1) - twoPointZPrefixCard y z (t.1 + 1)) := by
          rw [hℱ_card]
    _ = (uniformOn (Set.univ : Set (Fin n → Bool))).real
          {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n (t.1 + 1) ∈ ℱ} :=
          (uniformOn_twoPoint_prefix_family hyz hinj (by omega) ℱ hℱ_valid).symm
    _ ≤ (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t) :=
          MeasureTheory.measureReal_mono hsub

private lemma twoPointZPrefixCard_pos_of_firstZ_lt {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) {t : Fin (2 * n)} (ht : twoPointFirstZ y z hn < t) :
    1 ≤ twoPointZPrefixCard y z (t.1 + 1) := by
  rw [twoPointZPrefixCard_def]
  refine Finset.card_pos.mpr ⟨twoPointFirstZ y z hn, ?_⟩
  simp only [Finset.mem_filter, mem_twoPointPrefix_iff, twoPointIsZ_firstZ, and_true]
  exact Nat.lt_succ_of_lt (Fin.lt_def.mp ht)

private lemma uniformOn_gambler_threshold_ge_of_firstZ_lt {α : Type*} [LinearOrder α] {n : ℕ}
    (dflt : α) {y z : Fin n → α} (hyz : ∀ i, z i < y i)
    (hinj : Function.Injective (Sum.elim y z)) (hn : 2 ≤ n)
    (j t : Fin (2 * n)) (hjt : j < t) (ht_gt : twoPointFirstZ y z hn < t)
    (S₁ : Finset (Fin (2 * n)))
    (hS₁ : ∀ s₁ ∈ S₁, s₁ < t ∧ s₁ ≠ j ∧ (t.1 ≤ j.1 + 2 ∨ (t.1 = j.1 + 3 ∧ j < s₁)) ∧
      twoPointConsistent y z (t.1 + 1) ({s₁, t} : Finset (Fin (2 * n)))) :
    (S₁.card : ℝ) / (2 : ℝ) ^ t.1 ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t) := by
  have hz_pos : 1 ≤ twoPointZPrefixCard y z (t.1 + 1) :=
    twoPointZPrefixCard_pos_of_firstZ_lt y z hn ht_gt
  have hexp_le : (t.1 + 1) - twoPointZPrefixCard y z (t.1 + 1) ≤ t.1 := by omega
  have hpow_le : (2 : ℝ) ^ ((t.1 + 1) - twoPointZPrefixCard y z (t.1 + 1)) ≤ (2 : ℝ) ^ t.1 :=
    pow_le_pow_right₀ (by norm_num) hexp_le
  have hdiv_le : (S₁.card : ℝ) / (2 : ℝ) ^ t.1 ≤
      (S₁.card : ℝ) / (2 : ℝ) ^ ((t.1 + 1) - twoPointZPrefixCard y z (t.1 + 1)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by norm_num) _) hpow_le
  exact hdiv_le.trans (uniformOn_gambler_threshold_ge dflt hyz hinj hn j t hjt S₁ hS₁)

private lemma gambler_accept_succ_ge {α : Type*} [LinearOrder α] {n : ℕ}
    (dflt : α) {y z : Fin n → α} (hyz : ∀ i, z i < y i)
    (hinj : Function.Injective (Sum.elim y z)) (hn : 2 ≤ n)
    (j t₁ : Fin (2 * n)) (ht₁_val : t₁.1 = j.1 + 1) (ht₁_lt : t₁ < twoPointFirstZ y z hn) :
    (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₁) := by
  have ht₁_bound : t₁.1 < 2 * n := t₁.2
  have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₁
    (Fin.lt_def.mpr (by omega)) (twoPointPrefix n j.1) (fun s₁ hs₁ ↦ by
      simp only [mem_twoPointPrefix_iff] at hs₁
      exact ⟨Fin.lt_def.mpr (by omega), fun heq ↦ by subst heq; omega,
        Or.inl (by omega), twoPointConsistent_pair_lt_firstZ y z hn ht₁_lt⟩)
  rwa [twoPointPrefix_card (by omega), twoPointZPrefixCard_lt_firstZ y z hn ht₁_lt,
    Nat.sub_zero, ht₁_val] at h

/-! ### 3. Case-by-case probability bounds (Cases 1–6 of Lemma 1.2) -/

private lemma gambler_case_le_sub_four {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 3 < (twoPointFirstZ y z hn).1) :
    (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  have hj₀_bound : j₀.1 < 2 * n := j₀.2
  let t₁ : Fin (2 * n) := ⟨j.1 + 1, by omega⟩
  let t₂ : Fin (2 * n) := ⟨j.1 + 2, by omega⟩
  let t₃ : Fin (2 * n) := ⟨j.1 + 3, by omega⟩
  have ht₁_lt : t₁ < j₀ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
  have ht₂_lt : t₂ < j₀ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have ht₃_lt : t₃ < j₀ := Fin.lt_def.mpr (by dsimp [t₃]; omega)
  have h1 := gambler_accept_succ_ge dflt hyz hinj hn j t₁ rfl ht₁_lt
  have h2 : ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₂) := by
    let S₁ : Finset (Fin (2 * n)) := insert t₁ (twoPointPrefix n j.1)
    have ht₁_not : t₁ ∉ twoPointPrefix n j.1 := by
      simp only [mem_twoPointPrefix_iff, not_lt]
      exact Nat.le_succ j.1
    have hS₁_card : S₁.card = j.1 + 1 := by
      rw [Finset.card_insert_of_notMem ht₁_not, twoPointPrefix_card (by omega)]
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₂
      (Fin.lt_def.mpr (by dsimp [t₂]; omega)) S₁ (fun s₁ hs₁ ↦ by
        simp only [S₁, Finset.mem_insert, mem_twoPointPrefix_iff] at hs₁
        rcases hs₁ with hs₁_eq | hs₁
        · subst s₁
          exact ⟨Fin.lt_def.mpr (by dsimp [t₁, t₂]; omega),
            fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁] at this; omega,
            Or.inl (by dsimp [t₂]; omega), twoPointConsistent_pair_lt_firstZ y z hn ht₂_lt⟩
        · exact ⟨Fin.lt_def.mpr (by dsimp [t₂]; omega),
            fun heq ↦ by subst heq; omega, Or.inl (by dsimp [t₂]; omega),
            twoPointConsistent_pair_lt_firstZ y z hn ht₂_lt⟩)
    rwa [hS₁_card, twoPointZPrefixCard_lt_firstZ y z hn ht₂_lt, Nat.sub_zero] at h
  have h3 : (2 : ℝ) / (2 : ℝ) ^ (j.1 + 4) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₃) := by
    let S₁ : Finset (Fin (2 * n)) := {t₁, t₂}
    have hne : t₁ ≠ t₂ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁, t₂] at this; omega
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₃
      (Fin.lt_def.mpr (by dsimp [t₃]; omega)) S₁ (fun s₁ hs₁ ↦ by
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hs₁
        rcases hs₁ with hs₁_eq | hs₁_eq
        · subst s₁
          exact ⟨Fin.lt_def.mpr (by dsimp [t₁, t₃]; omega),
            fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁] at this; omega,
            Or.inr ⟨rfl, Fin.lt_def.mpr (by dsimp [t₁]; omega)⟩,
            twoPointConsistent_pair_lt_firstZ y z hn ht₃_lt⟩
        · subst s₁
          exact ⟨Fin.lt_def.mpr (by dsimp [t₂, t₃]; omega),
            fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₂] at this; omega,
            Or.inr ⟨rfl, Fin.lt_def.mpr (by dsimp [t₂]; omega)⟩,
            twoPointConsistent_pair_lt_firstZ y z hn ht₃_lt⟩)
    rwa [Finset.card_pair hne, Nat.cast_ofNat, twoPointZPrefixCard_lt_firstZ y z hn ht₃_lt,
      Nat.sub_zero] at h
  have hsum := uniformOn_gambler_accept_ge_three dflt hinj j t₁ t₂ t₃
    (Fin.lt_def.mpr (by dsimp [t₁, t₂]; omega)) (Fin.lt_def.mpr (by dsimp [t₂, t₃]; omega))
  have halg : (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) =
      (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 3) +
        (2 : ℝ) / (2 : ℝ) ^ (j.1 + 4) := by
    have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 2 * (2 : ℝ) ^ (j.1 + 2) := by
      rw [show (j.1 + 1) + 2 = (j.1 + 2) + 1 by omega, pow_succ, mul_comm]
    have hp2 : (2 : ℝ) ^ (j.1 + 4) = 2 * (2 : ℝ) ^ (j.1 + 3) := by
      rw [show j.1 + 4 = (j.1 + 3) + 1 by omega, pow_succ, mul_comm]
    have hp0 : (2 : ℝ) ^ (j.1 + 3) = 2 * (2 : ℝ) ^ (j.1 + 2) := by
      rw [show j.1 + 3 = (j.1 + 2) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1, hp2, hp0]
    push_cast
    field_simp
    ring
  linarith

private lemma gambler_case_eq_sub_three {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 3 = (twoPointFirstZ y z hn).1) :
    (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  have hj₀_bound : j₀.1 < 2 * n := j₀.2
  let t₁ : Fin (2 * n) := ⟨j.1 + 1, by omega⟩
  let t₂ : Fin (2 * n) := ⟨j.1 + 2, by omega⟩
  have ht₁_lt : t₁ < j₀ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
  have ht₂_lt : t₂ < j₀ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have h1 := gambler_accept_succ_ge dflt hyz hinj hn j t₁ rfl ht₁_lt
  have h2 : ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₂) := by
    let S₁ : Finset (Fin (2 * n)) := insert t₁ (twoPointPrefix n j.1)
    have ht₁_not : t₁ ∉ twoPointPrefix n j.1 := by
      simp only [mem_twoPointPrefix_iff, not_lt]
      exact Nat.le_succ j.1
    have hS₁_card : S₁.card = j.1 + 1 := by
      rw [Finset.card_insert_of_notMem ht₁_not, twoPointPrefix_card (by omega)]
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₂
      (Fin.lt_def.mpr (by dsimp [t₂]; omega)) S₁ (fun s₁ hs₁ ↦ by
        simp only [S₁, Finset.mem_insert, mem_twoPointPrefix_iff] at hs₁
        rcases hs₁ with hs₁_eq | hs₁
        · subst s₁
          exact ⟨Fin.lt_def.mpr (by dsimp [t₁, t₂]; omega),
            fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁] at this; omega,
            Or.inl (by dsimp [t₂]; omega), twoPointConsistent_pair_lt_firstZ y z hn ht₂_lt⟩
        · exact ⟨Fin.lt_def.mpr (by dsimp [t₂]; omega),
            fun heq ↦ by subst heq; omega, Or.inl (by dsimp [t₂]; omega),
            twoPointConsistent_pair_lt_firstZ y z hn ht₂_lt⟩)
    rwa [hS₁_card, twoPointZPrefixCard_lt_firstZ y z hn ht₂_lt, Nat.sub_zero] at h
  have h3 : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
    let P₂ : Finset (Fin (2 * n)) := {t₁, t₂}
    let S₁ : Finset (Fin (2 * n)) := P₂.erase jy₀
    have hne : t₁ ≠ t₂ := fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁, t₂] at this; omega
    have hcard_ge : 1 ≤ S₁.card := by
      dsimp only [S₁]
      by_cases hjy : jy₀ ∈ P₂
      · rw [Finset.card_erase_of_mem hjy, Finset.card_pair hne]
      · rw [Finset.erase_eq_of_notMem hjy, Finset.card_pair hne]
        omega
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j j₀
      (Fin.lt_def.mpr (by omega)) S₁ (fun s₁ hs₁ ↦ by
        have hs₁_ne : s₁ ≠ jy₀ := Finset.ne_of_mem_erase hs₁
        have hs₁_mem := Finset.mem_of_mem_erase hs₁
        simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hs₁_mem
        rcases hs₁_mem with hs₁_eq | hs₁_eq
        · subst s₁
          exact ⟨ht₁_lt, fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁] at this; omega,
            Or.inr ⟨hj.symm, Fin.lt_def.mpr (by dsimp [t₁]; omega)⟩,
            twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩
        · subst s₁
          exact ⟨ht₂_lt, fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₂] at this; omega,
            Or.inr ⟨hj.symm, Fin.lt_def.mpr (by dsimp [t₂]; omega)⟩,
            twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩)
    rw [twoPointZPrefixCard_between y z hn le_rfl (twoPointFirstZ_lt_secondZ y z hn),
      Nat.add_sub_cancel, ← hj] at h
    have hmono : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤ (S₁.card : ℝ) / (2 : ℝ) ^ (j.1 + 3) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) (pow_nonneg (by norm_num) _)
    exact hmono.trans h
  have hsum := uniformOn_gambler_accept_ge_three dflt hinj j t₁ t₂ j₀
    (Fin.lt_def.mpr (by dsimp [t₁, t₂]; omega)) ht₂_lt
  have halg : (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) =
      (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 3) +
        (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) := by
    have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 2 * (2 : ℝ) ^ (j.1 + 2) := by
      rw [show (j.1 + 1) + 2 = (j.1 + 2) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1]
    push_cast
    field_simp
    ring
  linarith

private lemma gambler_case_eq_sub_two_gt {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 2 = (twoPointFirstZ y z hn).1)
    (hk : (twoPointFirstZ y z hn).1 + 1 < (twoPointSecondZ y z hn).1) :
    (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  have hk₀_bound : k₀.1 < 2 * n := k₀.2
  let t₁ : Fin (2 * n) := ⟨j.1 + 1, by omega⟩
  let t₃ : Fin (2 * n) := ⟨j.1 + 3, by omega⟩
  have ht₁_lt : t₁ < j₀ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
  have ht₃_gt : j₀ < t₃ := Fin.lt_def.mpr (by dsimp [t₃]; omega)
  have ht₃_lt : t₃ < k₀ := Fin.lt_def.mpr (by dsimp [t₃]; omega)
  have h1 := gambler_accept_succ_ge dflt hyz hinj hn j t₁ rfl ht₁_lt
  let P₂ : Finset (Fin (2 * n)) := insert t₁ (twoPointPrefix n j.1)
  have ht₁_not : t₁ ∉ twoPointPrefix n j.1 := by
    simp only [mem_twoPointPrefix_iff, not_lt]
    exact Nat.le_succ j.1
  have hP₂_card : P₂.card = j.1 + 1 := by
    rw [Finset.card_insert_of_notMem ht₁_not, twoPointPrefix_card (by omega)]
  have h2_bound : ∀ S₁ : Finset (Fin (2 * n)), S₁ ⊆ P₂.erase jy₀ →
      (S₁.card : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
        (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
    intro S₁ hS₁_sub
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j j₀
      (Fin.lt_def.mpr (by omega)) S₁ (fun s₁ hs₁ ↦ by
        have hmem := hS₁_sub hs₁
        have hs₁_ne : s₁ ≠ jy₀ := Finset.ne_of_mem_erase hmem
        have hs₁_P₂ := Finset.mem_of_mem_erase hmem
        simp only [P₂, Finset.mem_insert, mem_twoPointPrefix_iff] at hs₁_P₂
        rcases hs₁_P₂ with hs₁_eq | hs₁_P₂
        · subst s₁
          exact ⟨ht₁_lt, fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁] at this; omega,
            Or.inl (by omega), twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩
        · exact ⟨Fin.lt_def.mpr (by omega), fun heq ↦ by subst heq; omega,
            Or.inl (by omega), twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩)
    rwa [twoPointZPrefixCard_between y z hn le_rfl (twoPointFirstZ_lt_secondZ y z hn),
      Nat.add_sub_cancel, ← hj] at h
  have hsum := uniformOn_gambler_accept_ge_three dflt hinj j t₁ j₀ t₃ ht₁_lt ht₃_gt
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hne_pow : (2 : ℝ) ^ (j.1 + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 2 * (2 : ℝ) ^ (j.1 + 2) := by
    rw [show (j.1 + 1) + 2 = (j.1 + 2) + 1 by omega, pow_succ, mul_comm]
  by_cases hjy_t₁ : jy₀ = t₁
  · have ht₁_in : t₁ ∈ P₂ := Finset.mem_insert_self _ _
    have h2 : (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
        (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
      have h := h2_bound (P₂.erase jy₀) Finset.Subset.rfl
      rwa [hjy_t₁, Finset.card_erase_of_mem ht₁_in, hP₂_card, Nat.add_sub_cancel] at h
    have h3 : (2 : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤
        (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₃) := by
      have hne_pair : j₀ ≠ jy₀ := hjy_lt.ne'
      have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₃
        (Fin.lt_def.mpr (by dsimp [t₃]; omega)) {j₀, jy₀} (fun s₁ hs₁ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
          rcases hs₁ with hs₁_eq | hs₁_eq
          · subst s₁
            exact ⟨ht₃_gt, fun heq ↦ by have := congrArg Fin.val heq; omega,
              Or.inr ⟨rfl, Fin.lt_def.mpr (by omega)⟩,
              twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₃_gt ht₃_lt.le
                (Finset.mem_insert_self _ _)⟩
          · subst s₁
            exact ⟨lt_trans hjy_lt ht₃_gt,
              fun heq ↦ by
                have := congrArg Fin.val heq
                rw [hjy_t₁] at this
                dsimp [t₁] at this
                omega,
              Or.inr ⟨rfl, by rw [hjy_t₁]; exact Fin.lt_def.mpr (by dsimp [t₁]; omega)⟩,
              twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₃_gt ht₃_lt.le
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
      rwa [Finset.card_pair hne_pair, Nat.cast_ofNat,
        twoPointZPrefixCard_between y z hn ht₃_gt.le ht₃_lt, Nat.add_sub_cancel] at h
    have halg : (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
        (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
          (2 : ℝ) / (2 : ℝ) ^ (j.1 + 3) := by
      rw [hp1]
      push_cast
      have hnum : (3 * ((j.1 : ℝ) + 1) - 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) =
          (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
            (2 : ℝ) / (2 * (2 : ℝ) ^ (j.1 + 2)) - (j.1 : ℝ) / (2 * (2 : ℝ) ^ (j.1 + 2)) := by
        field_simp
        ring
      have hnonneg : (0 : ℝ) ≤ (j.1 : ℝ) / (2 * (2 : ℝ) ^ (j.1 + 2)) :=
        div_nonneg (Nat.cast_nonneg _) (by positivity)
      linarith
    linarith
  · by_cases hjy_j : jy₀ = j
    · have hjy_not : jy₀ ∉ P₂ := by
        simp only [P₂, Finset.mem_insert, mem_twoPointPrefix_iff, not_or]
        exact ⟨hjy_t₁, fun h ↦ by rw [hjy_j] at h; omega⟩
      have h2 : ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
          (uniformOn (Set.univ : Set (Fin n → Bool))).real
            (gamblerAcceptAtEvent dflt y z j j₀) := by
        have h := h2_bound (P₂.erase jy₀) Finset.Subset.rfl
        rwa [Finset.erase_eq_of_notMem hjy_not, hP₂_card] at h
      have h3 : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤
          (uniformOn (Set.univ : Set (Fin n → Bool))).real
            (gamblerAcceptAtEvent dflt y z j t₃) := by
        have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₃
          (Fin.lt_def.mpr (by dsimp [t₃]; omega)) {j₀} (fun s₁ hs₁ ↦ by
            rw [Finset.mem_singleton] at hs₁
            subst s₁
            exact ⟨ht₃_gt, fun heq ↦ by have := congrArg Fin.val heq; omega,
              Or.inr ⟨rfl, Fin.lt_def.mpr (by omega)⟩,
              twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₃_gt ht₃_lt.le
                (Finset.mem_insert_self _ _)⟩)
        rwa [Finset.card_singleton, Nat.cast_one,
          twoPointZPrefixCard_between y z hn ht₃_gt.le ht₃_lt, Nat.add_sub_cancel] at h
      have halg : (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
          (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
            (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) := by
        rw [hp1]
        push_cast
        have hnum : (3 * ((j.1 : ℝ) + 1) - 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) =
            (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + ((j.1 : ℝ) + 1) / (2 : ℝ) ^ (j.1 + 2) +
              (1 : ℝ) / (2 * (2 : ℝ) ^ (j.1 + 2)) -
              ((j.1 : ℝ) + 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) := by
          field_simp
          ring
        have hnonneg : (0 : ℝ) ≤ ((j.1 : ℝ) + 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) := by positivity
        linarith
      linarith
    · have hjy_lt_j : jy₀.1 < j.1 := by
        have hlt_val : jy₀.1 < j₀.1 := hjy_lt
        have hne1 : jy₀.1 ≠ t₁.1 := fun h ↦ hjy_t₁ (Fin.ext h)
        have hne2 : jy₀.1 ≠ j.1 := fun h ↦ hjy_j (Fin.ext h)
        dsimp [t₁] at hne1
        omega
      have hj_ge1 : 1 ≤ j.1 := by omega
      have hjy_in : jy₀ ∈ P₂ :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy_lt_j⟩)
      have h2 : (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
          (uniformOn (Set.univ : Set (Fin n → Bool))).real
            (gamblerAcceptAtEvent dflt y z j j₀) := by
        have h := h2_bound (P₂.erase jy₀) Finset.Subset.rfl
        rwa [Finset.card_erase_of_mem hjy_in, hP₂_card, Nat.add_sub_cancel] at h
      have h3 : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤
          (uniformOn (Set.univ : Set (Fin n → Bool))).real
            (gamblerAcceptAtEvent dflt y z j t₃) := by
        have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₃
          (Fin.lt_def.mpr (by dsimp [t₃]; omega)) {j₀} (fun s₁ hs₁ ↦ by
            rw [Finset.mem_singleton] at hs₁
            subst s₁
            exact ⟨ht₃_gt, fun heq ↦ by have := congrArg Fin.val heq; omega,
              Or.inr ⟨rfl, Fin.lt_def.mpr (by omega)⟩,
              twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₃_gt ht₃_lt.le
                (Finset.mem_insert_self _ _)⟩)
        rwa [Finset.card_singleton, Nat.cast_one,
          twoPointZPrefixCard_between y z hn ht₃_gt.le ht₃_lt, Nat.add_sub_cancel] at h
      have halg : (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
          (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
            (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) := by
        rw [hp1]
        have hj1_real : (1 : ℝ) ≤ (j.1 : ℝ) := Nat.one_le_cast.mpr hj_ge1
        push_cast
        have hnum : (3 * ((j.1 : ℝ) + 1) - 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) =
            (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
              (1 : ℝ) / (2 * (2 : ℝ) ^ (j.1 + 2)) -
              ((j.1 : ℝ) - 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) := by
          field_simp
          ring
        have hnonneg : (0 : ℝ) ≤ ((j.1 : ℝ) - 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) :=
          div_nonneg (sub_nonneg.mpr hj1_real) (by positivity)
        linarith
      linarith

private lemma gambler_case_eq_sub_two_succ {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 2 = (twoPointFirstZ y z hn).1)
    (hk : (twoPointSecondZ y z hn).1 = (twoPointFirstZ y z hn).1 + 1) :
    (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  let t₁ : Fin (2 * n) := ⟨j.1 + 1, by omega⟩
  have ht₁_lt : t₁ < j₀ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have h1 := gambler_accept_succ_ge dflt hyz hinj hn j t₁ rfl ht₁_lt
  have h2 : (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
    let P₂ : Finset (Fin (2 * n)) := insert t₁ (twoPointPrefix n j.1)
    let S₁ : Finset (Fin (2 * n)) := P₂.erase jy₀
    have ht₁_not : t₁ ∉ twoPointPrefix n j.1 := by
      simp only [mem_twoPointPrefix_iff, not_lt]
      exact Nat.le_succ j.1
    have hP₂_card : P₂.card = j.1 + 1 := by
      rw [Finset.card_insert_of_notMem ht₁_not, twoPointPrefix_card (by omega)]
    have hcard_ge : j.1 ≤ S₁.card := by
      dsimp only [S₁]
      by_cases hjy : jy₀ ∈ P₂
      · rw [Finset.card_erase_of_mem hjy, hP₂_card]
        omega
      · rw [Finset.erase_eq_of_notMem hjy, hP₂_card]
        omega
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j j₀
      (Fin.lt_def.mpr (by omega)) S₁ (fun s₁ hs₁ ↦ by
        have hs₁_ne : s₁ ≠ jy₀ := Finset.ne_of_mem_erase hs₁
        have hs₁_P₂ := Finset.mem_of_mem_erase hs₁
        simp only [P₂, Finset.mem_insert, mem_twoPointPrefix_iff] at hs₁_P₂
        rcases hs₁_P₂ with hs₁_eq | hs₁_P₂
        · subst s₁
          exact ⟨ht₁_lt, fun heq ↦ by have := congrArg Fin.val heq; dsimp [t₁] at this; omega,
            Or.inl (by omega), twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩
        · exact ⟨Fin.lt_def.mpr (by omega), fun heq ↦ by subst heq; omega,
            Or.inl (by omega), twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩)
    rw [twoPointZPrefixCard_between y z hn le_rfl hjk, Nat.add_sub_cancel, ← hj] at h
    have hmono : (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤ (S₁.card : ℝ) / (2 : ℝ) ^ (j.1 + 2) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) (pow_nonneg (by norm_num) _)
    exact hmono.trans h
  have h3 : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j k₀) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j k₀
      (Fin.lt_def.mpr (by omega)) {j₀} (fun s₁ hs₁ ↦ by
        rw [Finset.mem_singleton] at hs₁
        subst s₁
        exact ⟨hjk, fun heq ↦ by have := congrArg Fin.val heq; omega,
          Or.inr ⟨by omega, Fin.lt_def.mpr (by omega)⟩,
          twoPointConsistent_pair_gt_firstZ hyz hinj hn hjk le_rfl (Finset.mem_insert_self _ _)⟩)
    rwa [Finset.card_singleton, Nat.cast_one, twoPointZPrefixCard_eq_secondZ y z hn,
      show k₀.1 + 1 - 2 = j.1 + 2 by omega] at h
  have hsum := uniformOn_gambler_accept_ge_three dflt hinj j t₁ j₀ k₀ ht₁_lt hjk
  have halg : (3 * ((j.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
        (1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) := by
    have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 2 * (2 : ℝ) ^ (j.1 + 2) := by
      rw [show (j.1 + 1) + 2 = (j.1 + 2) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1]
    push_cast
    have hnum : (3 * ((j.1 : ℝ) + 1) - 1) / (2 * (2 : ℝ) ^ (j.1 + 2)) =
        (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) + (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
          (1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) - (j.1 : ℝ) / (2 * (2 : ℝ) ^ (j.1 + 2)) := by
      field_simp
      ring
    have hnonneg : (0 : ℝ) ≤ (j.1 : ℝ) / (2 * (2 : ℝ) ^ (j.1 + 2)) :=
      div_nonneg (Nat.cast_nonneg _) (by positivity)
    linarith
  linarith

private lemma gambler_case_pred_firstZ_gt_eq {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 1 = (twoPointFirstZ y z hn).1)
    (hk : (twoPointFirstZ y z hn).1 + 1 < (twoPointSecondZ y z hn).1)
    (hjY : twoPointFirstZY y z hn = j) :
    (4 * ((j.1 + 1 : ℕ) : ℝ) - 2) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let k₀ := twoPointSecondZ y z hn
  have hk₀_bound : k₀.1 < 2 * n := k₀.2
  let t₂ : Fin (2 * n) := ⟨j.1 + 2, by omega⟩
  have hjj₀ : j < j₀ := Fin.lt_def.mpr (by omega)
  have ht₂_gt : j₀ < t₂ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have ht₂_lt : t₂ < k₀ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have h1 : (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j j₀ hjj₀
      (twoPointPrefix n j.1) (fun s₁ hs₁ ↦ by
        simp only [mem_twoPointPrefix_iff] at hs₁
        have hs₁_ne : s₁ ≠ twoPointFirstZY y z hn := by
          rw [hjY]
          intro heq
          subst heq
          omega
        exact ⟨Fin.lt_def.mpr (by omega), fun heq ↦ by subst heq; omega, Or.inl (by omega),
          twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩)
    rwa [twoPointPrefix_card (by omega),
      twoPointZPrefixCard_between y z hn le_rfl (twoPointFirstZ_lt_secondZ y z hn),
      Nat.add_sub_cancel, ← hj] at h
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₂) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₂
      (Fin.lt_def.mpr (by dsimp [t₂]; omega)) {j₀} (fun s₁ hs₁ ↦ by
        rw [Finset.mem_singleton] at hs₁
        subst s₁
        exact ⟨ht₂_gt, fun heq ↦ by have := congrArg Fin.val heq; omega,
          Or.inl (by dsimp [t₂]; omega),
          twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₂_gt ht₂_lt.le
            (Finset.mem_insert_self _ _)⟩)
    rwa [Finset.card_singleton, Nat.cast_one,
      twoPointZPrefixCard_between y z hn ht₂_gt.le ht₂_lt, Nat.add_sub_cancel] at h
  have hsum := uniformOn_gambler_accept_ge_two dflt hinj j j₀ t₂ ht₂_gt
  have halg : (4 * ((j.1 + 1 : ℕ) : ℝ) - 2) / (2 : ℝ) ^ ((j.1 + 1) + 2) =
      (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 1) + (1 : ℝ) / (2 : ℝ) ^ (j.1 + 2) := by
    have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 4 * (2 : ℝ) ^ (j.1 + 1) := by
      rw [show (j.1 + 1) + 2 = (j.1 + 1) + 2 by rfl, pow_add]
      norm_num [mul_comm]
    have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
      rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1, hp2]
    push_cast
    field_simp
    ring
  linarith

private lemma gambler_case_pred_firstZ_gt_ne {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 1 = (twoPointFirstZ y z hn).1)
    (hk : (twoPointFirstZ y z hn).1 + 1 < (twoPointSecondZ y z hn).1)
    (hjY : twoPointFirstZY y z hn ≠ j) :
    (4 * ((j.1 + 1 : ℕ) : ℝ) - 3) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  have hk₀_bound : k₀.1 < 2 * n := k₀.2
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hjy_lt_j : jy₀ < j := by
    have hlt_val : jy₀.1 < j₀.1 := hjy_lt
    have hne_val : jy₀.1 ≠ j.1 := fun h ↦ hjY (Fin.ext h)
    exact Fin.lt_def.mpr (by omega)
  have hj_ge1 : 1 ≤ j.1 := by
    have : jy₀.1 < j.1 := hjy_lt_j
    omega
  let t₂ : Fin (2 * n) := ⟨j.1 + 2, by omega⟩
  let t₃ : Fin (2 * n) := ⟨j.1 + 3, by omega⟩
  have hjj₀ : j < j₀ := Fin.lt_def.mpr (by omega)
  have ht₂_gt : j₀ < t₂ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have ht₂_lt : t₂ < k₀ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have ht₃_gt : j₀ < t₃ := Fin.lt_def.mpr (by dsimp [t₃]; omega)
  have ht₃_le : t₃ ≤ k₀ := Fin.le_iff_val_le_val.mpr (by dsimp [t₃]; omega)
  have h1 : ((j.1 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
    let S₁ : Finset (Fin (2 * n)) := (twoPointPrefix n j.1).erase jy₀
    have hjy_in : jy₀ ∈ twoPointPrefix n j.1 := by
      simp only [mem_twoPointPrefix_iff]
      exact hjy_lt_j
    have hS₁_card : S₁.card = j.1 - 1 := by
      rw [Finset.card_erase_of_mem hjy_in, twoPointPrefix_card (by omega)]
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j j₀ hjj₀
      S₁ (fun s₁ hs₁ ↦ by
        have hs₁_ne : s₁ ≠ jy₀ := Finset.ne_of_mem_erase hs₁
        have hs₁_P := Finset.mem_of_mem_erase hs₁
        simp only [mem_twoPointPrefix_iff] at hs₁_P
        exact ⟨Fin.lt_def.mpr (by omega), fun heq ↦ by subst heq; omega, Or.inl (by omega),
          twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩)
    rwa [hS₁_card, twoPointZPrefixCard_between y z hn le_rfl (twoPointFirstZ_lt_secondZ y z hn),
      Nat.add_sub_cancel, ← hj] at h
  have h2 : (2 : ℝ) / (2 : ℝ) ^ (j.1 + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₂) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j t₂
      (Fin.lt_def.mpr (by dsimp [t₂]; omega)) {j₀, jy₀} (fun s₁ hs₁ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
        rcases hs₁ with hs₁_eq | hs₁_eq
        · subst s₁
          exact ⟨ht₂_gt, fun heq ↦ by have := congrArg Fin.val heq; omega,
            Or.inl (by dsimp [t₂]; omega),
            twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₂_gt ht₂_lt.le
              (Finset.mem_insert_self _ _)⟩
        · subst s₁
          exact ⟨lt_trans hjy_lt ht₂_gt, hjY, Or.inl (by dsimp [t₂]; omega),
            twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₂_gt ht₂_lt.le
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
    rwa [Finset.card_pair hjy_lt.ne', Nat.cast_ofNat,
      twoPointZPrefixCard_between y z hn ht₂_gt.le ht₂_lt, Nat.add_sub_cancel] at h
  have h3 : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t₃) := by
    have h := uniformOn_gambler_threshold_ge_of_firstZ_lt dflt hyz hinj hn j t₃
      (Fin.lt_def.mpr (by dsimp [t₃]; omega)) ht₃_gt {j₀} (fun s₁ hs₁ ↦ by
        rw [Finset.mem_singleton] at hs₁
        subst s₁
        exact ⟨ht₃_gt, fun heq ↦ by have := congrArg Fin.val heq; omega,
          Or.inr ⟨rfl, hjj₀⟩,
          twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₃_gt ht₃_le
            (Finset.mem_insert_self _ _)⟩)
    rwa [Finset.card_singleton, Nat.cast_one] at h
  have hsum := uniformOn_gambler_accept_ge_three dflt hinj j j₀ t₂ t₃ ht₂_gt
    (Fin.lt_def.mpr (by dsimp [t₂, t₃]; omega))
  have halg : (4 * ((j.1 + 1 : ℕ) : ℝ) - 3) / (2 : ℝ) ^ ((j.1 + 1) + 2) =
      ((j.1 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 1) + (2 : ℝ) / (2 : ℝ) ^ (j.1 + 2) +
        (1 : ℝ) / (2 : ℝ) ^ (j.1 + 3) := by
    have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 4 * (2 : ℝ) ^ (j.1 + 1) := by
      rw [show (j.1 + 1) + 2 = (j.1 + 1) + 2 by rfl, pow_add]
      norm_num [mul_comm]
    have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
      rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1, hp2, Nat.cast_sub hj_ge1]
    push_cast
    field_simp
    ring
  linarith

private lemma gambler_case_pred_firstZ_succ_eq {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 1 = (twoPointFirstZ y z hn).1)
    (hk : (twoPointSecondZ y z hn).1 = (twoPointFirstZ y z hn).1 + 1)
    (hjY : twoPointFirstZY y z hn = j) :
    (4 * ((j.1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let k₀ := twoPointSecondZ y z hn
  have hjj₀ : j < j₀ := Fin.lt_def.mpr (by omega)
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have h1 : (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j j₀ hjj₀
      (twoPointPrefix n j.1) (fun s₁ hs₁ ↦ by
        simp only [mem_twoPointPrefix_iff] at hs₁
        have hs₁_ne : s₁ ≠ twoPointFirstZY y z hn := by
          rw [hjY]
          intro heq
          subst heq
          omega
        exact ⟨Fin.lt_def.mpr (by omega), fun heq ↦ by subst heq; omega, Or.inl (by omega),
          twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩)
    rwa [twoPointPrefix_card (by omega), twoPointZPrefixCard_between y z hn le_rfl hjk,
      Nat.add_sub_cancel, ← hj] at h
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j k₀) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j k₀ (lt_trans hjj₀ hjk)
      {j₀} (fun s₁ hs₁ ↦ by
        rw [Finset.mem_singleton] at hs₁
        subst s₁
        exact ⟨hjk, fun heq ↦ by have := congrArg Fin.val heq; omega,
          Or.inl (by omega),
          twoPointConsistent_pair_gt_firstZ hyz hinj hn hjk le_rfl (Finset.mem_insert_self _ _)⟩)
    rwa [Finset.card_singleton, Nat.cast_one, twoPointZPrefixCard_eq_secondZ y z hn,
      show k₀.1 + 1 - 2 = j.1 + 1 by omega] at h
  have hsum := uniformOn_gambler_accept_ge_two dflt hinj j j₀ k₀ hjk
  have halg : (4 * ((j.1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ ((j.1 + 1) + 2) =
      (j.1 : ℝ) / (2 : ℝ) ^ (j.1 + 1) + (1 : ℝ) / (2 : ℝ) ^ (j.1 + 1) := by
    have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 4 * (2 : ℝ) ^ (j.1 + 1) := by
      rw [show (j.1 + 1) + 2 = (j.1 + 1) + 2 by rfl, pow_add]
      norm_num [mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1]
    push_cast
    field_simp
  linarith

private lemma gambler_case_pred_firstZ_succ_ne {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j.1 + 1 = (twoPointFirstZ y z hn).1)
    (hk : (twoPointSecondZ y z hn).1 = (twoPointFirstZ y z hn).1 + 1)
    (hjY : twoPointFirstZY y z hn ≠ j) :
    (4 * ((j.1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ ((j.1 + 1) + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hjj₀ : j < j₀ := Fin.lt_def.mpr (by omega)
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have hjy_lt_j : jy₀ < j := by
    have hlt_val : jy₀.1 < j₀.1 := hjy_lt
    have hne_val : jy₀.1 ≠ j.1 := fun h ↦ hjY (Fin.ext h)
    exact Fin.lt_def.mpr (by omega)
  have hj_ge1 : 1 ≤ j.1 := by
    have : jy₀.1 < j.1 := hjy_lt_j
    omega
  have h1 : ((j.1 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j j₀) := by
    let S₁ : Finset (Fin (2 * n)) := (twoPointPrefix n j.1).erase jy₀
    have hjy_in : jy₀ ∈ twoPointPrefix n j.1 := by
      simp only [mem_twoPointPrefix_iff]
      exact hjy_lt_j
    have hS₁_card : S₁.card = j.1 - 1 := by
      rw [Finset.card_erase_of_mem hjy_in, twoPointPrefix_card (by omega)]
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j j₀ hjj₀
      S₁ (fun s₁ hs₁ ↦ by
        have hs₁_ne : s₁ ≠ jy₀ := Finset.ne_of_mem_erase hs₁
        have hs₁_P := Finset.mem_of_mem_erase hs₁
        simp only [mem_twoPointPrefix_iff] at hs₁_P
        exact ⟨Fin.lt_def.mpr (by omega), fun heq ↦ by subst heq; omega, Or.inl (by omega),
          twoPointConsistent_pair_eq_firstZ y z hn hs₁_ne⟩)
    rwa [hS₁_card, twoPointZPrefixCard_between y z hn le_rfl hjk,
      Nat.add_sub_cancel, ← hj] at h
  have h2 : (2 : ℝ) / (2 : ℝ) ^ (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j k₀) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j k₀ (lt_trans hjj₀ hjk)
      {j₀, jy₀} (fun s₁ hs₁ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
        rcases hs₁ with hs₁_eq | hs₁_eq
        · subst s₁
          exact ⟨hjk, fun heq ↦ by have := congrArg Fin.val heq; omega, Or.inl (by omega),
            twoPointConsistent_pair_gt_firstZ hyz hinj hn hjk le_rfl (Finset.mem_insert_self _ _)⟩
        · subst s₁
          exact ⟨lt_trans hjy_lt hjk, hjY, Or.inl (by omega),
            twoPointConsistent_pair_gt_firstZ hyz hinj hn hjk le_rfl
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
    rwa [Finset.card_pair hjy_lt.ne', Nat.cast_ofNat, twoPointZPrefixCard_eq_secondZ y z hn,
      show k₀.1 + 1 - 2 = j.1 + 1 by omega] at h
  have hsum := uniformOn_gambler_accept_ge_two dflt hinj j j₀ k₀ hjk
  have halg : (4 * ((j.1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ ((j.1 + 1) + 2) =
      ((j.1 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 1) + (2 : ℝ) / (2 : ℝ) ^ (j.1 + 1) := by
    have hp1 : (2 : ℝ) ^ ((j.1 + 1) + 2) = 4 * (2 : ℝ) ^ (j.1 + 1) := by
      rw [show (j.1 + 1) + 2 = (j.1 + 1) + 2 by rfl, pow_add]
      norm_num [mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1, Nat.cast_sub hj_ge1]
    push_cast
    field_simp
    ring
  linarith

private lemma gambler_case_eq_firstZ_gt {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) (hk : (twoPointFirstZ y z hn).1 + 1 < (twoPointSecondZ y z hn).1) :
    (3 : ℝ) / (2 : ℝ) ^ (((twoPointFirstZ y z hn).1 + 1) + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real
        (gamblerAcceptEvent dflt y z (twoPointFirstZ y z hn)) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  let t₁ : Fin (2 * n) := ⟨j₀.1 + 1, by have := k₀.2; omega⟩
  let t₂ : Fin (2 * n) := ⟨j₀.1 + 2, by have := k₀.2; omega⟩
  have ht₁_gt : j₀ < t₁ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
  have ht₁_lt : t₁ < k₀ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
  have ht₂_gt : j₀ < t₂ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have ht₂_le : t₂ ≤ k₀ := Fin.le_iff_val_le_val.mpr (by dsimp [t₂]; omega)
  have h1 : (1 : ℝ) / (2 : ℝ) ^ (j₀.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j₀ t₁) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j₀ t₁ ht₁_gt
      {jy₀} (fun s₁ hs₁ ↦ by
        rw [Finset.mem_singleton] at hs₁
        subst s₁
        exact ⟨lt_trans hjy_lt ht₁_gt, hjy_lt.ne, Or.inl (by dsimp [t₁]; omega),
          twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₁_gt ht₁_lt.le
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
    rwa [Finset.card_singleton, Nat.cast_one,
      twoPointZPrefixCard_between y z hn ht₁_gt.le ht₁_lt, Nat.add_sub_cancel] at h
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (j₀.1 + 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j₀ t₂) := by
    have h := uniformOn_gambler_threshold_ge_of_firstZ_lt dflt hyz hinj hn j₀ t₂ ht₂_gt ht₂_gt
      {jy₀} (fun s₁ hs₁ ↦ by
        rw [Finset.mem_singleton] at hs₁
        subst s₁
        exact ⟨lt_trans hjy_lt ht₂_gt, hjy_lt.ne, Or.inl (by dsimp [t₂]; omega),
          twoPointConsistent_pair_gt_firstZ hyz hinj hn ht₂_gt ht₂_le
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
    rwa [Finset.card_singleton, Nat.cast_one] at h
  have hsum := uniformOn_gambler_accept_ge_two dflt hinj j₀ t₁ t₂
    (Fin.lt_def.mpr (by dsimp [t₁, t₂]; omega))
  have halg : (3 : ℝ) / (2 : ℝ) ^ ((j₀.1 + 1) + 1) =
      (1 : ℝ) / (2 : ℝ) ^ (j₀.1 + 1) + (1 : ℝ) / (2 : ℝ) ^ (j₀.1 + 2) := by
    have hp1 : (2 : ℝ) ^ ((j₀.1 + 1) + 1) = 2 * (2 : ℝ) ^ (j₀.1 + 1) := by
      rw [show (j₀.1 + 1) + 1 = (j₀.1 + 1) + 1 by rfl, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (j₀.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp1]
    field_simp
    ring
  linarith

private lemma gambler_case_eq_firstZ_succ {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) (hk : (twoPointSecondZ y z hn).1 = (twoPointFirstZ y z hn).1 + 1) :
    (4 : ℝ) / (2 : ℝ) ^ (((twoPointFirstZ y z hn).1 + 1) + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real
        (gamblerAcceptEvent dflt y z (twoPointFirstZ y z hn)) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have h1 : (1 : ℝ) / (2 : ℝ) ^ j₀.1 ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j₀ k₀) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j₀ k₀ hjk
      {jy₀} (fun s₁ hs₁ ↦ by
        rw [Finset.mem_singleton] at hs₁
        subst s₁
        exact ⟨lt_trans hjy_lt hjk, hjy_lt.ne, Or.inl (by omega),
          twoPointConsistent_pair_gt_firstZ hyz hinj hn hjk le_rfl
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
    rwa [Finset.card_singleton, Nat.cast_one, twoPointZPrefixCard_eq_secondZ y z hn,
      show k₀.1 + 1 - 2 = j₀.1 by omega] at h
  have hsum := uniformOn_gambler_accept_ge_one dflt y z j₀ k₀
  have halg : (4 : ℝ) / (2 : ℝ) ^ ((j₀.1 + 1) + 1) = (1 : ℝ) / (2 : ℝ) ^ j₀.1 := by
    have hp : (2 : ℝ) ^ ((j₀.1 + 1) + 1) = 4 * (2 : ℝ) ^ j₀.1 := by
      rw [show (j₀.1 + 1) + 1 = j₀.1 + 2 by omega, pow_add]
      norm_num [mul_comm]
    have hne : (2 : ℝ) ^ j₀.1 ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp]
    field_simp
  linarith

private lemma gambler_accept_pair_between {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j t : Fin (2 * n)} (hj_gt : twoPointFirstZ y z hn < j)
    (hjt : j < t) (ht_le : t ≤ twoPointSecondZ y z hn) (ht_step : t.1 ≤ j.1 + 2) :
    (2 : ℝ) / (2 : ℝ) ^ t.1 ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j t) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have ht_gt : j₀ < t := lt_trans hj_gt hjt
  have h := uniformOn_gambler_threshold_ge_of_firstZ_lt dflt hyz hinj hn j t hjt ht_gt
    {j₀, jy₀} (fun s₁ hs₁ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
      rcases hs₁ with hs₁_eq | hs₁_eq
      · subst s₁
        exact ⟨ht_gt, hj_gt.ne, Or.inl ht_step,
          twoPointConsistent_pair_gt_firstZ hyz hinj hn ht_gt ht_le
            (Finset.mem_insert_self _ _)⟩
      · subst s₁
        exact ⟨lt_trans hjy_lt ht_gt, (lt_trans hjy_lt hj_gt).ne, Or.inl ht_step,
          twoPointConsistent_pair_gt_firstZ hyz hinj hn ht_gt ht_le
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
  rwa [Finset.card_pair hjy_lt.ne', Nat.cast_ofNat] at h

private lemma gambler_case_between_lt {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj_gt : twoPointFirstZ y z hn < j)
    (hk_lt : j.1 + 1 < (twoPointSecondZ y z hn).1) :
    (3 : ℝ) / (2 : ℝ) ^ (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let k₀ := twoPointSecondZ y z hn
  let t₁ : Fin (2 * n) := ⟨j.1 + 1, by have := k₀.2; omega⟩
  let t₂ : Fin (2 * n) := ⟨j.1 + 2, by have := k₀.2; omega⟩
  have hjt₁ : j < t₁ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
  have hjt₂ : j < t₂ := Fin.lt_def.mpr (by dsimp [t₂]; omega)
  have h1 := gambler_accept_pair_between dflt hyz hinj hn hj_gt hjt₁
    (Fin.le_iff_val_le_val.mpr (by dsimp [t₁]; omega)) (by dsimp [t₁]; omega)
  have h2 := gambler_accept_pair_between dflt hyz hinj hn hj_gt hjt₂
    (Fin.le_iff_val_le_val.mpr (by dsimp [t₂]; omega)) (by dsimp [t₂]; omega)
  have hsum := uniformOn_gambler_accept_ge_two dflt hinj j t₁ t₂
    (Fin.lt_def.mpr (by dsimp [t₁, t₂]; omega))
  have halg : (3 : ℝ) / (2 : ℝ) ^ (j.1 + 1) =
      (2 : ℝ) / (2 : ℝ) ^ (j.1 + 1) + (2 : ℝ) / (2 : ℝ) ^ (j.1 + 2) := by
    have hp : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
      rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp]
    field_simp
    ring
  linarith

private lemma gambler_case_between_pred_kStar {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj_gt : twoPointFirstZ y z hn < j)
    (hk_eq : j.1 + 1 = (twoPointSecondZ y z hn).1) :
    (1 : ℝ) / (2 : ℝ) ^ ((j.1 + 1) - 2) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have hjk_lt : j < k₀ := Fin.lt_def.mpr (by omega)
  have hj_ge1 : 1 ≤ j.1 := by
    have : j₀.1 < j.1 := hj_gt
    omega
  have h1 : (2 : ℝ) / (2 : ℝ) ^ j.1 ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptAtEvent dflt y z j k₀) := by
    have h := uniformOn_gambler_threshold_ge dflt hyz hinj hn j k₀ hjk_lt
      {j₀, jy₀} (fun s₁ hs₁ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁
        rcases hs₁ with hs₁_eq | hs₁_eq
        · subst s₁
          exact ⟨hjk, hj_gt.ne, Or.inl (by omega),
            twoPointConsistent_pair_gt_firstZ hyz hinj hn hjk le_rfl (Finset.mem_insert_self _ _)⟩
        · subst s₁
          exact ⟨lt_trans hjy_lt hjk, (lt_trans hjy_lt hj_gt).ne, Or.inl (by omega),
            twoPointConsistent_pair_gt_firstZ hyz hinj hn hjk le_rfl
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
    rwa [Finset.card_pair hjy_lt.ne', Nat.cast_ofNat, twoPointZPrefixCard_eq_secondZ y z hn,
      show k₀.1 + 1 - 2 = j.1 by omega] at h
  have hsum := uniformOn_gambler_accept_ge_one dflt y z j k₀
  have halg : (1 : ℝ) / (2 : ℝ) ^ ((j.1 + 1) - 2) = (2 : ℝ) / (2 : ℝ) ^ j.1 := by
    have hp : (2 : ℝ) ^ j.1 = 2 * (2 : ℝ) ^ ((j.1 + 1) - 2) := by
      conv_lhs => rw [show j.1 = ((j.1 + 1) - 2) + 1 by omega, pow_succ, mul_comm]
    have hne : (2 : ℝ) ^ ((j.1 + 1) - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp]
    field_simp
  linarith

/-! ### 4. Main gambler acceptance lower bound and expected gain (Lemma 1.2) -/

/-- Lower bound `q_j` on the probability that Algorithm 1 under
worst-case arrival order `Tuple.sort r` accepts element `j : Fin (2 * n)` in the two-point model. -/
theorem twoPoint_gambler_accept_prob_ge {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) (j : Fin (2 * n)) :
    gamblerAcceptLowerBound ((twoPointFirstZ y z hn).1 + 1)
        ((twoPointSecondZ y z hn).1 + 1) ((twoPointFirstZY y z hn).1 + 1) (j.1 + 1) ≤
      (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) := by
  let j₀ := twoPointFirstZ y z hn
  let k₀ := twoPointSecondZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  by_cases hk_le : k₀.1 + 1 ≤ j.1 + 1
  · rw [gamblerAcceptLowerBound_kStar_le hk_le]
    exact ENNReal.toReal_nonneg
  · push Not at hk_le
    by_cases hj_sub2 : (j.1 + 1) + 2 ≤ j₀.1 + 1
    · rw [gamblerAcceptLowerBound_le_sub_two (by omega) hj_sub2 hk_le]
      by_cases h4 : j.1 + 3 < j₀.1
      · exact gambler_case_le_sub_four dflt hyz hinj hn h4
      · by_cases h3 : j.1 + 3 = j₀.1
        · exact gambler_case_eq_sub_three dflt hyz hinj hn h3
        · have h2 : j.1 + 2 = j₀.1 := by omega
          by_cases hk_gt : j₀.1 + 1 < k₀.1
          · exact gambler_case_eq_sub_two_gt dflt hyz hinj hn h2 hk_gt
          · have hk_eq : k₀.1 = j₀.1 + 1 := by
              have : j₀.1 < k₀.1 := hjk
              omega
            exact gambler_case_eq_sub_two_succ dflt hyz hinj hn h2 hk_eq
    · push Not at hj_sub2
      by_cases hj_pred : (j.1 + 1) + 1 = j₀.1 + 1
      · have hj_pred' : j.1 + 1 = j₀.1 := by omega
        by_cases hk_gt : (j₀.1 + 1) + 1 < k₀.1 + 1
        · have hk_gt' : j₀.1 + 1 < k₀.1 := by omega
          by_cases hjY_eq : jy₀.1 + 1 = (j₀.1 + 1) - 1
          · rw [gamblerAcceptLowerBound_pred_jStar_gt_eq (by omega) hj_pred hk_gt hjY_eq]
            exact gambler_case_pred_firstZ_gt_eq dflt hyz hinj hn hj_pred' hk_gt'
              (Fin.ext (by omega))
          · rw [gamblerAcceptLowerBound_pred_jStar_gt_ne (by omega) hj_pred hk_gt hjY_eq]
            exact gambler_case_pred_firstZ_gt_ne dflt hyz hinj hn hj_pred' hk_gt'
              (fun h ↦ hjY_eq (by have := congrArg Fin.val h; omega))
        · have hk_succ : k₀.1 + 1 = (j₀.1 + 1) + 1 := by omega
          have hk_succ' : k₀.1 = j₀.1 + 1 := by omega
          rw [gamblerAcceptLowerBound_pred_jStar_succ (by omega) hj_pred hk_succ]
          by_cases hjY_eq : jy₀ = j
          · exact gambler_case_pred_firstZ_succ_eq dflt hyz hinj hn hj_pred' hk_succ' hjY_eq
          · exact gambler_case_pred_firstZ_succ_ne dflt hyz hinj hn hj_pred' hk_succ' hjY_eq
      · push Not at hj_pred
        by_cases hj_eq : j.1 + 1 = j₀.1 + 1
        · have hj_fin : j = j₀ := Fin.ext (by omega)
          subst hj_fin
          by_cases hk_gt : (j₀.1 + 1) + 1 < k₀.1 + 1
          · rw [gamblerAcceptLowerBound_eq_jStar_gt (by omega) hk_gt]
            exact gambler_case_eq_firstZ_gt dflt hyz hinj hn (by omega)
          · have hk_succ : k₀.1 + 1 = (j₀.1 + 1) + 1 := by omega
            rw [gamblerAcceptLowerBound_eq_jStar_succ (by omega) hk_succ]
            exact gambler_case_eq_firstZ_succ dflt hyz hinj hn (by omega)
        · have hj_gt_val : j₀.1 + 1 < j.1 + 1 := by omega
          have hj_gt : j₀ < j := Fin.lt_def.mpr (by omega)
          by_cases hk_lt : (j.1 + 1) + 1 < k₀.1 + 1
          · rw [gamblerAcceptLowerBound_between_lt hj_gt_val hk_lt]
            exact gambler_case_between_lt dflt hyz hinj hn hj_gt (by omega)
          · have hk_pred : (j.1 + 1) + 1 = k₀.1 + 1 := by omega
            rw [gamblerAcceptLowerBound_between_pred_kStar hj_gt_val hk_pred]
            exact gambler_case_between_pred_kStar dflt hyz hinj hn hj_gt (by omega)

/-- Lower bound on the expected gain of Algorithm 1 in the two-point
model under any arrival order `σ : Equiv.Perm (Fin n)` and any nonnegative monotone weight
function `weight : α → ℝ`:
`∑ j : Fin (2 * n), q_j * weight (w_j) ≤ 𝔼[∑ i ∈ onlineThresholdSelect 2 σ T r, weight (r i)]`. -/
theorem twoPoint_expected_gambler_gain_ge {α : Type*} [LinearOrder α] {n : ℕ} (dflt : α)
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) (weight : α → ℝ) (hweight_nonneg : ∀ a, 0 ≤ weight a)
    (hweight_mono : Monotone weight) (σ : Equiv.Perm (Fin n)) :
    ∑ j : Fin (2 * n),
        gamblerAcceptLowerBound ((twoPointFirstZ y z hn).1 + 1)
          ((twoPointSecondZ y z hn).1 + 1) ((twoPointFirstZY y z hn).1 + 1) (j.1 + 1) *
          weight (twoPointWeightSeq y z j) ≤
      ∫ b : Fin n → Bool,
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b),
          weight (twoPointRealization y z b i)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool))) := by
  classical
  have hpoint : ∀ b : Fin n → Bool,
      ∑ j : Fin (2 * n),
          (if b ∈ gamblerAcceptEvent dflt y z j then (1 : ℝ) else 0) *
            weight (twoPointWeightSeq y z j) ≤
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b),
          weight (twoPointRealization y z b i) := by
    intro b
    have hsort := sum_onlineThresholdSelect_sort_le (k := 2) σ weight hweight_mono
      (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b)
    rw [sum_selection_eq_sum_elements hinj weight b
      (onlineThresholdSelect 2 (Tuple.sort (twoPointRealization y z b))
        (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b))] at hsort
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hsort
    by_cases hP : twoPointIsR y z b j = true ∧
        twoPointItemOf y z j ∈
          onlineThresholdSelect 2 (Tuple.sort (twoPointRealization y z b))
            (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b)
    · have hmem : b ∈ gamblerAcceptEvent dflt y z j := by
        rw [gamblerAcceptEvent_def]
        exact hP
      simp [hP, hmem]
    · have hnot : b ∉ gamblerAcceptEvent dflt y z j := by
        rw [gamblerAcceptEvent_def]
        exact hP
      simp [hP, hnot]
  have hint_mono :
      ∫ b : Fin n → Bool,
          ∑ j : Fin (2 * n),
            (if b ∈ gamblerAcceptEvent dflt y z j then (1 : ℝ) else 0) *
              weight (twoPointWeightSeq y z j)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool))) ≤
      ∫ b : Fin n → Bool,
          ∑ i ∈ onlineThresholdSelect 2 σ
              (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b),
            weight (twoPointRealization y z b i)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool))) :=
    MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite hpoint
  have hexp_eq :
      ∫ b : Fin n → Bool,
          ∑ j : Fin (2 * n),
            (if b ∈ gamblerAcceptEvent dflt y z j then (1 : ℝ) else 0) *
              weight (twoPointWeightSeq y z j)
        ∂(uniformOn (Set.univ : Set (Fin n → Bool))) =
      ∑ j : Fin (2 * n),
        (uniformOn (Set.univ : Set (Fin n → Bool))).real (gamblerAcceptEvent dflt y z j) *
          weight (twoPointWeightSeq y z j) := by
    rw [integral_uniformOn_bool, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, ← integral_uniformOn_bool,
      integral_indicator_uniformOn_bool]
  refine le_trans ?_ (hexp_eq.symm.trans_le hint_mono)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (twoPoint_gambler_accept_prob_ge dflt hyz hinj hn j) (hweight_nonneg _)

end Papers.arxiv_2306_17716
