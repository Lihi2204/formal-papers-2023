module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2306_17716.Formulas
public import Papers.arxiv_2306_17716.TwoPointModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected Gain of the Prophet in the Two-Point Model (Section 1.4)

This module formalizes Section 1.4 of Pashkovich and Sayutina:
computing the exact probability `p_j` that the offline rank-2 prophet accepts element `j` in the
two-point model (`j < j^*`, `j = j^*`, `j^* < j < k^*`, `j = k^*`, and `j > k^*`), and deducing
that the prophet's expected gain equals `∑ j, p_j * w_j`.

## Main declarations

* `Papers.arxiv_2306_17716.integral_indicator_uniformOn_bool`: expectation of a Boolean event
  indicator
  under `uniformOn (Set.univ : Set (Fin n → Bool))` equals its `Measure.real` probability.
* `Papers.arxiv_2306_17716.twoPoint_prophet_accept_prob`: exact acceptance probability `p_j` of
  element
  `j` by `prophetSelect 2` in the two-point model.
* `Papers.arxiv_2306_17716.twoPoint_expected_prophet_gain`: exact expected weight `∑ j, p_j * w_j`
  collected by `prophetSelect 2`.
* `Papers.arxiv_2306_17716.twoPointProphet_fin2_witness`: concrete `n = 2` verification on `y =
  ![4, 2]`,
  `z = ![3, 1]`.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* Section 1.4, Lemma 1.1 (`\label{lm:prophet_prob}`, lines 127–166):
  `Papers.arxiv_2306_17716.twoPoint_prophet_accept_prob` and
  `Papers.arxiv_2306_17716.twoPoint_expected_prophet_gain`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2306_17716

open ProbabilityTheory

/-! ### 1. Indicator expectation and cylinder characterization of prophet acceptance -/

/-- Integrating the `{0, 1}` indicator of any event `E` on `Fin n → Bool` against
`uniformOn Set.univ` yields `(uniformOn Set.univ).real E`. -/
theorem integral_indicator_uniformOn_bool {n : ℕ} (E : Set (Fin n → Bool))
    [DecidablePred (· ∈ E)] :
    ∫ b, (if b ∈ E then (1 : ℝ) else 0) ∂(uniformOn (Set.univ : Set (Fin n → Bool))) =
      (uniformOn (Set.univ : Set (Fin n → Bool))).real E := by
  rw [integral_uniformOn_bool, uniformOn_bool_real, div_eq_inv_mul]
  congr 1
  simp [Finset.sum_boole]

private lemma twoPointSSet_inter_prefix_consistent {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (L : ℕ) (b : Fin n → Bool) :
    twoPointConsistent y z L (twoPointSSet y z b ∩ twoPointPrefix n L) := by
  intro u hu hz
  have hz_eq := twoPointZPos_eq_of_isZ hz
  have hy_lt : twoPointYPos y z (twoPointItemOf y z u) < u := by
    have hlt := twoPointYPos_lt_zPos hyz hinj (twoPointItemOf y z u)
    rwa [hz_eq] at hlt
  have hy_mem : twoPointYPos y z (twoPointItemOf y z u) ∈ twoPointPrefix n L := by
    simp only [mem_twoPointPrefix_iff] at hu ⊢
    exact lt_trans hy_lt hu
  simp only [Finset.mem_inter, hu, hy_mem, and_true, mem_twoPointSSet_iff]
  have h1 : twoPointIsS y z b u = !b (twoPointItemOf y z u) := by
    have := twoPointIsS_zPos y z b (twoPointItemOf y z u)
    rwa [hz_eq] at this
  have h2 : twoPointIsS y z b (twoPointYPos y z (twoPointItemOf y z u)) =
      b (twoPointItemOf y z u) := twoPointIsS_yPos y z b _
  rw [h1, h2]
  cases b (twoPointItemOf y z u) <;> simp

private lemma sdiff_prefix_card_eq_card_real_gt {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (b : Fin n → Bool) (j : Fin (2 * n)) :
    (twoPointPrefix n j.1 \ (twoPointSSet y z b ∩ twoPointPrefix n (j.1 + 1))).card =
      #{i : Fin n | twoPointWeightSeq y z j < twoPointRealization y z b i} := by
  rw [card_real_gt_weightSeq hinj b j]
  congr 1
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_twoPointPrefix_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, mem_twoPointSSet_iff,
    twoPointIsR_def, Bool.not_eq_true']
  constructor
  · rintro ⟨hu, hnot⟩
    refine ⟨Fin.lt_def.mpr hu, ?_⟩
    cases hs : twoPointIsS y z b u
    · rfl
    · exact absurd ⟨hs, by omega⟩ hnot
  · rintro ⟨hu, hr⟩
    refine ⟨Fin.lt_def.mp hu, ?_⟩
    intro h
    rw [h.1] at hr
    cases hr

private lemma prophet_accept_iff_prefix_mem {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (j : Fin (2 * n)) (ℱ : Finset (Finset (Fin (2 * n))))
    (hℱ : ∀ C : Finset (Fin (2 * n)), C ∈ ℱ ↔
      C ⊆ twoPointPrefix n (j.1 + 1) ∧ twoPointConsistent y z (j.1 + 1) C ∧
        j ∉ C ∧ (twoPointPrefix n j.1 \ C).card ≤ 1)
    (b : Fin n → Bool) :
    (twoPointIsR y z b j = true ∧
      twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)) ↔
      twoPointSSet y z b ∩ twoPointPrefix n (j.1 + 1) ∈ ℱ := by
  rw [hℱ, mem_prophetSelect_iff_of_injective (twoPointRealization_injective hinj b)]
  have hj_not : j ∉ twoPointSSet y z b ∩ twoPointPrefix n (j.1 + 1) ↔
      twoPointIsR y z b j = true := by
    have hj_in : j ∈ twoPointPrefix n (j.1 + 1) := by simp
    simp [hj_in, twoPointIsR_def]
  constructor
  · rintro ⟨hr, hcard⟩
    have hreal : twoPointRealization y z b (twoPointItemOf y z j) = twoPointWeightSeq y z j :=
      (real_eq_weightSeq_iff hinj b (twoPointItemOf y z j) j).mpr ⟨hr, rfl⟩
    rw [hreal, ← sdiff_prefix_card_eq_card_real_gt hinj b j] at hcard
    exact ⟨Finset.inter_subset_right, twoPointSSet_inter_prefix_consistent hyz hinj _ b,
      hj_not.mpr hr, Nat.lt_succ_iff.mp hcard⟩
  · rintro ⟨_, _, hj_out, hcard⟩
    have hr := hj_not.mp hj_out
    have hreal : twoPointRealization y z b (twoPointItemOf y z j) = twoPointWeightSeq y z j :=
      (real_eq_weightSeq_iff hinj b (twoPointItemOf y z j) j).mpr ⟨hr, rfl⟩
    refine ⟨hr, ?_⟩
    rw [hreal, ← sdiff_prefix_card_eq_card_real_gt hinj b j]
    exact Nat.lt_succ_of_le hcard

private lemma subset_prefix_sdiff_card_le_one_iff {n : ℕ} (j : Fin (2 * n))
    (C : Finset (Fin (2 * n))) :
    (C ⊆ twoPointPrefix n (j.1 + 1) ∧ j ∉ C ∧ (twoPointPrefix n j.1 \ C).card ≤ 1) ↔
      (C = twoPointPrefix n j.1 ∨
        ∃ u ∈ twoPointPrefix n j.1, C = (twoPointPrefix n j.1).erase u) := by
  have hsub_succ : twoPointPrefix n j.1 ⊆ twoPointPrefix n (j.1 + 1) := by
    intro u hu
    simp only [mem_twoPointPrefix_iff] at hu ⊢
    omega
  have hj_not_pred : j ∉ twoPointPrefix n j.1 := by simp
  constructor
  · rintro ⟨hCsub, hjC, hcard⟩
    have hCsub' : C ⊆ twoPointPrefix n j.1 := by
      intro u hu
      have hu1 := hCsub hu
      simp only [mem_twoPointPrefix_iff] at hu1 ⊢
      have hne : u ≠ j := fun h ↦ hjC (h ▸ hu)
      have hval : u.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      omega
    have hss : twoPointPrefix n j.1 \ (twoPointPrefix n j.1 \ C) = C :=
      Finset.sdiff_sdiff_eq_self hCsub'
    rcases (twoPointPrefix n j.1 \ C).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
    · left
      rw [← hss, hemp, Finset.sdiff_empty]
    · have hsub_sing : twoPointPrefix n j.1 \ C ⊆ {v} := fun w hw ↦
        Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard w hw v hv)
      have hDeq : twoPointPrefix n j.1 \ C = {v} :=
        Finset.Subset.antisymm hsub_sing (Finset.singleton_subset_iff.mpr hv)
      right
      refine ⟨v, (Finset.mem_sdiff.mp hv).1, ?_⟩
      rw [← hss, hDeq, Finset.sdiff_singleton_eq_erase]
  · rintro (rfl | ⟨u, _, rfl⟩)
    · refine ⟨hsub_succ, hj_not_pred, ?_⟩
      simp
    · refine ⟨(Finset.erase_subset _ _).trans hsub_succ,
        fun h ↦ hj_not_pred (Finset.mem_of_mem_erase h), ?_⟩
      have hsdiff : twoPointPrefix n j.1 \ (twoPointPrefix n j.1).erase u ⊆ {u} := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_erase, not_and, Finset.mem_singleton] at hv ⊢
        by_contra hne
        exact hv.2 hne hv.1
      exact (Finset.card_le_card hsdiff).trans (by simp)

private lemma erase_prefix_injOn {n L : ℕ} :
    Set.InjOn (fun u : Fin (2 * n) ↦ (twoPointPrefix n L).erase u) (twoPointPrefix n L) := by
  intro u₁ hu₁ u₂ _ h
  dsimp only at h
  by_contra hne
  have hmem : u₁ ∈ (twoPointPrefix n L).erase u₂ := Finset.mem_erase.mpr ⟨hne, hu₁⟩
  rw [← h] at hmem
  exact Finset.notMem_erase u₁ _ hmem

private lemma prefix_ne_erase_prefix {n L : ℕ} {u : Fin (2 * n)} (hu : u ∈ twoPointPrefix n L) :
    twoPointPrefix n L ≠ (twoPointPrefix n L).erase u := by
  intro h
  have : u ∈ (twoPointPrefix n L).erase u := h ▸ hu
  exact Finset.notMem_erase u _ this

/-! ### 2. Branch-by-branch acceptance probabilities (Lemma 1.1) -/

private lemma prophet_accept_prob_lt_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : j < twoPointFirstZ y z hn) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {b : Fin n → Bool |
          twoPointIsR y z b j = true ∧
            twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)} =
      ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j.1 + 1) := by
  classical
  let P := twoPointPrefix n j.1
  let ℱ : Finset (Finset (Fin (2 * n))) := insert P (P.image (fun u ↦ P.erase u))
  have hcons : ∀ C : Finset (Fin (2 * n)), C ⊆ twoPointPrefix n (j.1 + 1) →
      twoPointConsistent y z (j.1 + 1) C := by
    intro C _ u hu hz
    have hut : u ≤ j := by
      simp only [mem_twoPointPrefix_iff] at hu
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have hy := twoPointIsY_of_lt_firstZ (lt_of_le_of_lt hut hj)
    rw [twoPointIsZ_eq_not_isY, hy] at hz
    cases hz
  have hℱ_iff : ∀ C : Finset (Fin (2 * n)), C ∈ ℱ ↔
      C ⊆ twoPointPrefix n (j.1 + 1) ∧ twoPointConsistent y z (j.1 + 1) C ∧
        j ∉ C ∧ (twoPointPrefix n j.1 \ C).card ≤ 1 := by
    intro C
    constructor
    · intro hC
      simp only [ℱ, Finset.mem_insert, Finset.mem_image] at hC
      rcases hC with rfl | ⟨u, hu, rfl⟩
      · have hpair := (subset_prefix_sdiff_card_le_one_iff j P).mpr (Or.inl rfl)
        exact ⟨hpair.1, hcons _ hpair.1, hpair.2.1, hpair.2.2⟩
      · have hpair := (subset_prefix_sdiff_card_le_one_iff j (P.erase u)).mpr
          (Or.inr ⟨u, hu, rfl⟩)
        exact ⟨hpair.1, hcons _ hpair.1, hpair.2.1, hpair.2.2⟩
    · rintro ⟨hsub, _, hjC, hcard⟩
      rcases (subset_prefix_sdiff_card_le_one_iff j C).mp ⟨hsub, hjC, hcard⟩ with
        rfl | ⟨u, hu, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  have hset : {b : Fin n → Bool |
      twoPointIsR y z b j = true ∧
        twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)} =
      {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n (j.1 + 1) ∈ ℱ} := by
    ext b
    exact prophet_accept_iff_prefix_mem hyz hinj j ℱ hℱ_iff b
  have hnotmem : P ∉ P.image (fun u ↦ P.erase u) := by
    rw [Finset.mem_image]
    rintro ⟨u, hu, heq⟩
    exact prefix_ne_erase_prefix hu heq.symm
  have hℱ_card : ℱ.card = j.1 + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn erase_prefix_injOn,
      twoPointPrefix_card (by omega)]
  rw [hset, uniformOn_twoPoint_prefix_family hyz hinj (by omega) ℱ
    (fun C hC ↦ ⟨(hℱ_iff C).mp hC |>.1, (hℱ_iff C).mp hC |>.2.1⟩),
    twoPointZPrefixCard_lt_firstZ y z hn hj, Nat.sub_zero, hℱ_card]

private lemma prophet_accept_prob_eq_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {b : Fin n → Bool |
          twoPointIsR y z b (twoPointFirstZ y z hn) = true ∧
            twoPointItemOf y z (twoPointFirstZ y z hn) ∈
              prophetSelect 2 (twoPointRealization y z b)} =
      ((twoPointFirstZ y z hn).1 : ℝ) / (2 : ℝ) ^ (twoPointFirstZ y z hn).1 := by
  classical
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let P := twoPointPrefix n j₀.1
  let ℱ : Finset (Finset (Fin (2 * n))) := insert P ((P.erase jy₀).image (fun u ↦ P.erase u))
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hjy_mem : jy₀ ∈ P := by
    simp only [P, mem_twoPointPrefix_iff]
    exact hjy_lt
  have hcons_iff : ∀ C : Finset (Fin (2 * n)), j₀ ∉ C →
      (twoPointConsistent y z (j₀.1 + 1) C ↔ jy₀ ∈ C) := by
    intro C hj₀C
    constructor
    · intro hcons
      have hj₀_in : j₀ ∈ twoPointPrefix n (j₀.1 + 1) := by simp
      have hiff := hcons j₀ hj₀_in (twoPointIsZ_firstZ y z hn)
      rw [← twoPointFirstZY_def] at hiff
      by_contra hnot
      exact hj₀C (hiff.mpr hnot)
    · intro hjyC u hu hz
      have hu_eq : u = j₀ := by
        by_contra hne
        have huj : u < j₀ := by
          simp only [mem_twoPointPrefix_iff] at hu
          exact lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by omega)) hne
        have hy := twoPointIsY_of_lt_firstZ huj
        rw [twoPointIsZ_eq_not_isY, hy] at hz
        cases hz
      subst hu_eq
      rw [← twoPointFirstZY_def]
      exact ⟨fun h ↦ absurd h hj₀C, fun h ↦ absurd hjyC h⟩
  have hℱ_iff : ∀ C : Finset (Fin (2 * n)), C ∈ ℱ ↔
      C ⊆ twoPointPrefix n (j₀.1 + 1) ∧ twoPointConsistent y z (j₀.1 + 1) C ∧
        j₀ ∉ C ∧ (twoPointPrefix n j₀.1 \ C).card ≤ 1 := by
    intro C
    constructor
    · intro hC
      simp only [ℱ, Finset.mem_insert, Finset.mem_image] at hC
      rcases hC with rfl | ⟨u, hu, rfl⟩
      · have hpair := (subset_prefix_sdiff_card_le_one_iff j₀ P).mpr (Or.inl rfl)
        exact ⟨hpair.1, (hcons_iff P hpair.2.1).mpr hjy_mem, hpair.2.1, hpair.2.2⟩
      · have huP : u ∈ P := Finset.mem_of_mem_erase hu
        have hne : jy₀ ≠ u := (Finset.ne_of_mem_erase hu).symm
        have hpair := (subset_prefix_sdiff_card_le_one_iff j₀ (P.erase u)).mpr
          (Or.inr ⟨u, huP, rfl⟩)
        exact ⟨hpair.1, (hcons_iff _ hpair.2.1).mpr (Finset.mem_erase.mpr ⟨hne, hjy_mem⟩),
          hpair.2.1, hpair.2.2⟩
    · rintro ⟨hsub, hcons, hj₀C, hcard⟩
      have hjyC : jy₀ ∈ C := (hcons_iff C hj₀C).mp hcons
      rcases (subset_prefix_sdiff_card_le_one_iff j₀ C).mp ⟨hsub, hj₀C, hcard⟩ with
        rfl | ⟨u, huP, rfl⟩
      · exact Finset.mem_insert_self _ _
      · have hne : u ≠ jy₀ := fun h ↦ Finset.notMem_erase u P (h ▸ hjyC)
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hne, huP⟩, rfl⟩)
  have hset : {b : Fin n → Bool |
      twoPointIsR y z b j₀ = true ∧
        twoPointItemOf y z j₀ ∈ prophetSelect 2 (twoPointRealization y z b)} =
      {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n (j₀.1 + 1) ∈ ℱ} := by
    ext b
    exact prophet_accept_iff_prefix_mem hyz hinj j₀ ℱ hℱ_iff b
  have hnotmem : P ∉ (P.erase jy₀).image (fun u ↦ P.erase u) := by
    rw [Finset.mem_image]
    rintro ⟨u, hu, heq⟩
    exact prefix_ne_erase_prefix (Finset.mem_of_mem_erase hu) heq.symm
  have hinjOn : Set.InjOn (fun u : Fin (2 * n) ↦ P.erase u) (P.erase jy₀) :=
    erase_prefix_injOn.mono (Finset.erase_subset _ _)
  have hj₀_pos : 1 ≤ j₀.1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hjy_lt)
  have hℱ_card : ℱ.card = j₀.1 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinjOn,
      Finset.card_erase_of_mem hjy_mem, twoPointPrefix_card (by omega)]
    omega
  rw [hset, uniformOn_twoPoint_prefix_family hyz hinj (by omega) ℱ
    (fun C hC ↦ ⟨(hℱ_iff C).mp hC |>.1, (hℱ_iff C).mp hC |>.2.1⟩),
    twoPointZPrefixCard_between y z hn le_rfl (twoPointFirstZ_lt_secondZ y z hn),
    Nat.add_sub_cancel, hℱ_card]

private lemma prophet_accept_prob_between {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)}
    (hj1 : twoPointFirstZ y z hn < j) (hj2 : j < twoPointSecondZ y z hn) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {b : Fin n → Bool |
          twoPointIsR y z b j = true ∧
            twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)} =
      1 / (2 : ℝ) ^ (j.1 - 1) := by
  classical
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let P := twoPointPrefix n j.1
  let ℱ : Finset (Finset (Fin (2 * n))) := {P.erase j₀, P.erase jy₀}
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hj₀_mem : j₀ ∈ P := by
    simp only [P, mem_twoPointPrefix_iff]
    exact hj1
  have hjy_mem : jy₀ ∈ P := by
    simp only [P, mem_twoPointPrefix_iff]
    exact lt_trans hjy_lt hj1
  have hcons_iff : ∀ C : Finset (Fin (2 * n)),
      twoPointConsistent y z (j.1 + 1) C ↔ (j₀ ∈ C ↔ jy₀ ∉ C) := by
    intro C
    constructor
    · intro hcons
      have hj₀_in : j₀ ∈ twoPointPrefix n (j.1 + 1) := by
        simp only [mem_twoPointPrefix_iff]
        omega
      have hiff := hcons j₀ hj₀_in (twoPointIsZ_firstZ y z hn)
      rwa [← twoPointFirstZY_def] at hiff
    · intro hiff u hu hz
      have hu_eq : u = j₀ := by
        by_contra hne
        have hut : u ≤ j := by
          simp only [mem_twoPointPrefix_iff] at hu
          exact Fin.le_iff_val_le_val.mpr (by omega)
        have hy := twoPointIsY_of_lt_secondZ_ne (lt_of_le_of_lt hut hj2) hne
        rw [twoPointIsZ_eq_not_isY, hy] at hz
        cases hz
      subst hu_eq
      rwa [← twoPointFirstZY_def]
  have hℱ_iff : ∀ C : Finset (Fin (2 * n)), C ∈ ℱ ↔
      C ⊆ twoPointPrefix n (j.1 + 1) ∧ twoPointConsistent y z (j.1 + 1) C ∧
        j ∉ C ∧ (twoPointPrefix n j.1 \ C).card ≤ 1 := by
    intro C
    constructor
    · intro hC
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · have hpair := (subset_prefix_sdiff_card_le_one_iff j (P.erase j₀)).mpr
          (Or.inr ⟨j₀, hj₀_mem, rfl⟩)
        have hiff : j₀ ∈ P.erase j₀ ↔ jy₀ ∉ P.erase j₀ := by
          simp [hjy_lt.ne, hjy_mem]
        exact ⟨hpair.1, (hcons_iff _).mpr hiff, hpair.2.1, hpair.2.2⟩
      · have hpair := (subset_prefix_sdiff_card_le_one_iff j (P.erase jy₀)).mpr
          (Or.inr ⟨jy₀, hjy_mem, rfl⟩)
        have hiff : j₀ ∈ P.erase jy₀ ↔ jy₀ ∉ P.erase jy₀ := by
          simp [hjy_lt.ne', hj₀_mem]
        exact ⟨hpair.1, (hcons_iff _).mpr hiff, hpair.2.1, hpair.2.2⟩
    · rintro ⟨hsub, hcons, hjC, hcard⟩
      have hiff := (hcons_iff C).mp hcons
      rcases (subset_prefix_sdiff_card_le_one_iff j C).mp ⟨hsub, hjC, hcard⟩ with
        rfl | ⟨u, huP, rfl⟩
      · exfalso
        exact (hiff.mp hj₀_mem) hjy_mem
      · by_cases h1 : u = j₀
        · subst h1
          exact Finset.mem_insert_self _ _
        · by_cases h2 : u = jy₀
          · subst h2
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exfalso
            have hj₀_in : j₀ ∈ P.erase u := Finset.mem_erase.mpr ⟨Ne.symm h1, hj₀_mem⟩
            have hjy_in : jy₀ ∈ P.erase u := Finset.mem_erase.mpr ⟨Ne.symm h2, hjy_mem⟩
            exact (hiff.mp hj₀_in) hjy_in
  have hset : {b : Fin n → Bool |
      twoPointIsR y z b j = true ∧
        twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)} =
      {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n (j.1 + 1) ∈ ℱ} := by
    ext b
    exact prophet_accept_iff_prefix_mem hyz hinj j ℱ hℱ_iff b
  have hpair_ne : P.erase j₀ ≠ P.erase jy₀ := by
    intro h
    have : j₀ ∈ P.erase jy₀ := Finset.mem_erase.mpr ⟨hjy_lt.ne', hj₀_mem⟩
    rw [← h] at this
    exact Finset.notMem_erase j₀ P this
  have hj_pos : 1 ≤ j.1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hj1)
  have hpow : (2 : ℝ) ^ j.1 = 2 * (2 : ℝ) ^ (j.1 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj_pos, pow_succ']
  rw [hset, uniformOn_twoPoint_prefix_family hyz hinj (by omega) ℱ
    (fun C hC ↦ ⟨(hℱ_iff C).mp hC |>.1, (hℱ_iff C).mp hC |>.2.1⟩),
    twoPointZPrefixCard_between y z hn hj1.le hj2, Nat.add_sub_cancel,
    Finset.card_pair hpair_ne, Nat.cast_ofNat, hpow,
    div_mul_eq_div_div, div_self (by norm_num)]

private lemma prophet_accept_prob_eq_secondZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {b : Fin n → Bool |
          twoPointIsR y z b (twoPointSecondZ y z hn) = true ∧
            twoPointItemOf y z (twoPointSecondZ y z hn) ∈
              prophetSelect 2 (twoPointRealization y z b)} =
      1 / (2 : ℝ) ^ ((twoPointSecondZ y z hn).1 - 2) := by
  classical
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  let ky₀ := twoPointSecondZY y z hn
  let P := twoPointPrefix n k₀.1
  let ℱ : Finset (Finset (Fin (2 * n))) := {P.erase j₀, P.erase jy₀}
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have hky_lt : ky₀ < k₀ := twoPointSecondZY_lt_secondZ hyz hinj hn
  have hj₀_mem : j₀ ∈ P := by
    simp only [P, mem_twoPointPrefix_iff]
    exact hjk
  have hjy_mem : jy₀ ∈ P := by
    simp only [P, mem_twoPointPrefix_iff]
    exact lt_trans hjy_lt hjk
  have hky_mem : ky₀ ∈ P := by
    simp only [P, mem_twoPointPrefix_iff]
    exact hky_lt
  have hcons_iff : ∀ C : Finset (Fin (2 * n)), k₀ ∉ C →
      (twoPointConsistent y z (k₀.1 + 1) C ↔ (j₀ ∈ C ↔ jy₀ ∉ C) ∧ ky₀ ∈ C) := by
    intro C hk₀C
    constructor
    · intro hcons
      refine ⟨?_, ?_⟩
      · have hj₀_in : j₀ ∈ twoPointPrefix n (k₀.1 + 1) := by
          simp only [mem_twoPointPrefix_iff]
          omega
        have hiff := hcons j₀ hj₀_in (twoPointIsZ_firstZ y z hn)
        rwa [← twoPointFirstZY_def] at hiff
      · have hk₀_in : k₀ ∈ twoPointPrefix n (k₀.1 + 1) := by simp
        have hiff := hcons k₀ hk₀_in (twoPointIsZ_secondZ y z hn)
        rw [← twoPointSecondZY_def] at hiff
        by_contra hnot
        exact hk₀C (hiff.mpr hnot)
    · rintro ⟨hiff, hkyC⟩ u hu hz
      have hu_le : u ≤ k₀ := by
        simp only [mem_twoPointPrefix_iff] at hu
        exact Fin.le_iff_val_le_val.mpr (by omega)
      by_cases h1 : u = j₀
      · subst h1
        rwa [← twoPointFirstZY_def]
      · by_cases h2 : u = k₀
        · subst h2
          rw [← twoPointSecondZY_def]
          exact ⟨fun h ↦ absurd h hk₀C, fun h ↦ absurd hkyC h⟩
        · have hy := twoPointIsY_of_lt_secondZ_ne (lt_of_le_of_ne hu_le h2) h1
          rw [twoPointIsZ_eq_not_isY, hy] at hz
          cases hz
  have hℱ_iff : ∀ C : Finset (Fin (2 * n)), C ∈ ℱ ↔
      C ⊆ twoPointPrefix n (k₀.1 + 1) ∧ twoPointConsistent y z (k₀.1 + 1) C ∧
        k₀ ∉ C ∧ (twoPointPrefix n k₀.1 \ C).card ≤ 1 := by
    intro C
    constructor
    · intro hC
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · have hpair := (subset_prefix_sdiff_card_le_one_iff k₀ (P.erase j₀)).mpr
          (Or.inr ⟨j₀, hj₀_mem, rfl⟩)
        have hiff : j₀ ∈ P.erase j₀ ↔ jy₀ ∉ P.erase j₀ := by
          simp [hjy_lt.ne, hjy_mem]
        have hky_in : ky₀ ∈ P.erase j₀ :=
          Finset.mem_erase.mpr ⟨(twoPointFirstZ_ne_secondZY y z hn).symm, hky_mem⟩
        exact ⟨hpair.1, (hcons_iff _ hpair.2.1).mpr ⟨hiff, hky_in⟩, hpair.2.1, hpair.2.2⟩
      · have hpair := (subset_prefix_sdiff_card_le_one_iff k₀ (P.erase jy₀)).mpr
          (Or.inr ⟨jy₀, hjy_mem, rfl⟩)
        have hiff : j₀ ∈ P.erase jy₀ ↔ jy₀ ∉ P.erase jy₀ := by
          simp [hjy_lt.ne', hj₀_mem]
        have hky_in : ky₀ ∈ P.erase jy₀ :=
          Finset.mem_erase.mpr ⟨(twoPointFirstZY_ne_secondZY y z hn).symm, hky_mem⟩
        exact ⟨hpair.1, (hcons_iff _ hpair.2.1).mpr ⟨hiff, hky_in⟩, hpair.2.1, hpair.2.2⟩
    · rintro ⟨hsub, hcons, hk₀C, hcard⟩
      obtain ⟨hiff, _⟩ := (hcons_iff C hk₀C).mp hcons
      rcases (subset_prefix_sdiff_card_le_one_iff k₀ C).mp ⟨hsub, hk₀C, hcard⟩ with
        rfl | ⟨u, huP, rfl⟩
      · exfalso
        exact (hiff.mp hj₀_mem) hjy_mem
      · by_cases h1 : u = j₀
        · subst h1
          exact Finset.mem_insert_self _ _
        · by_cases h2 : u = jy₀
          · subst h2
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exfalso
            have hj₀_in : j₀ ∈ P.erase u := Finset.mem_erase.mpr ⟨Ne.symm h1, hj₀_mem⟩
            have hjy_in : jy₀ ∈ P.erase u := Finset.mem_erase.mpr ⟨Ne.symm h2, hjy_mem⟩
            exact (hiff.mp hj₀_in) hjy_in
  have hset : {b : Fin n → Bool |
      twoPointIsR y z b k₀ = true ∧
        twoPointItemOf y z k₀ ∈ prophetSelect 2 (twoPointRealization y z b)} =
      {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n (k₀.1 + 1) ∈ ℱ} := by
    ext b
    exact prophet_accept_iff_prefix_mem hyz hinj k₀ ℱ hℱ_iff b
  have hpair_ne : P.erase j₀ ≠ P.erase jy₀ := by
    intro h
    have : j₀ ∈ P.erase jy₀ := Finset.mem_erase.mpr ⟨hjy_lt.ne', hj₀_mem⟩
    rw [← h] at this
    exact Finset.notMem_erase j₀ P this
  have hk_ge2 : 2 ≤ k₀.1 := by
    have : jy₀.1 < j₀.1 := hjy_lt
    have : j₀.1 < k₀.1 := hjk
    omega
  have hpow : (2 : ℝ) ^ (k₀.1 - 1) = 2 * (2 : ℝ) ^ (k₀.1 - 2) := by
    have hsub : k₀.1 - 1 = (k₀.1 - 2) + 1 := by omega
    rw [hsub, pow_succ']
  rw [hset, uniformOn_twoPoint_prefix_family hyz hinj (by omega) ℱ
    (fun C hC ↦ ⟨(hℱ_iff C).mp hC |>.1, (hℱ_iff C).mp hC |>.2.1⟩),
    twoPointZPrefixCard_eq_secondZ y z hn, show k₀.1 + 1 - 2 = k₀.1 - 1 by omega,
    Finset.card_pair hpair_ne, Nat.cast_ofNat, hpow,
    div_mul_eq_div_div, div_self (by norm_num)]

private lemma prophet_accept_prob_gt_secondZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {j : Fin (2 * n)} (hj : twoPointSecondZ y z hn < j) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {b : Fin n → Bool |
          twoPointIsR y z b j = true ∧
            twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)} = 0 := by
  let j₀ := twoPointFirstZ y z hn
  let jy₀ := twoPointFirstZY y z hn
  let k₀ := twoPointSecondZ y z hn
  let ky₀ := twoPointSecondZY y z hn
  have hjy_lt : jy₀ < j₀ := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have hky_lt : ky₀ < k₀ := twoPointSecondZY_lt_secondZ hyz hinj hn
  have hemp : {b : Fin n → Bool |
      twoPointIsR y z b j = true ∧
        twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)} = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hr, hmem⟩
    rw [mem_prophetSelect_iff_of_injective (twoPointRealization_injective hinj b)] at hmem
    have hreal : twoPointRealization y z b (twoPointItemOf y z j) = twoPointWeightSeq y z j :=
      (real_eq_weightSeq_iff hinj b (twoPointItemOf y z j) j).mpr ⟨hr, rfl⟩
    rw [hreal, card_real_gt_weightSeq hinj b j] at hmem
    obtain ⟨u₁, hu₁_pair, hu₁_R⟩ : ∃ u₁ ∈ ({j₀, jy₀} : Finset (Fin (2 * n))),
        twoPointIsR y z b u₁ = true := by
      by_cases h : twoPointIsR y z b j₀ = true
      · exact ⟨j₀, Finset.mem_insert_self _ _, h⟩
      · have hs : j₀ ∈ twoPointSSet y z b := by
          rw [mem_twoPointSSet_iff]
          rw [twoPointIsR_def, Bool.not_eq_true'] at h
          exact Bool.eq_true_of_not_eq_false h
        have hnot : jy₀ ∉ twoPointSSet y z b :=
          fun h' ↦ ((twoPointFirstZY_mem_sSet_iff y z hn b).mp h') hs
        rw [mem_twoPointSSet_iff] at hnot
        refine ⟨jy₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [twoPointIsR_def]
        cases h' : twoPointIsS y z b jy₀ <;> simp_all
    obtain ⟨u₂, hu₂_pair, hu₂_R⟩ : ∃ u₂ ∈ ({k₀, ky₀} : Finset (Fin (2 * n))),
        twoPointIsR y z b u₂ = true := by
      by_cases h : twoPointIsR y z b k₀ = true
      · exact ⟨k₀, Finset.mem_insert_self _ _, h⟩
      · have hs : k₀ ∈ twoPointSSet y z b := by
          rw [mem_twoPointSSet_iff]
          rw [twoPointIsR_def, Bool.not_eq_true'] at h
          exact Bool.eq_true_of_not_eq_false h
        have hnot : ky₀ ∉ twoPointSSet y z b :=
          fun h' ↦ ((twoPointSecondZY_mem_sSet_iff y z hn b).mp h') hs
        rw [mem_twoPointSSet_iff] at hnot
        refine ⟨ky₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [twoPointIsR_def]
        cases h' : twoPointIsS y z b ky₀ <;> simp_all
    have hu₁_lt : u₁ < j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_pair
      rcases hu₁_pair with rfl | rfl
      · exact lt_trans hjk hj
      · exact lt_trans (lt_trans hjy_lt hjk) hj
    have hu₂_lt : u₂ < j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂_pair
      rcases hu₂_pair with rfl | rfl
      · exact hj
      · exact lt_trans hky_lt hj
    have hne : u₁ ≠ u₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_pair hu₂_pair
      rcases hu₁_pair with rfl | rfl <;> rcases hu₂_pair with rfl | rfl
      · exact hjk.ne
      · exact twoPointFirstZ_ne_secondZY y z hn
      · exact (lt_trans hjy_lt hjk).ne
      · exact twoPointFirstZY_ne_secondZY y z hn
    have hsub : ({u₁, u₂} : Finset (Fin (2 * n))) ⊆
        Finset.univ.filter (fun u : Fin (2 * n) ↦ u < j ∧ twoPointIsR y z b u = true) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl
      · exact ⟨hu₁_lt, hu₁_R⟩
      · exact ⟨hu₂_lt, hu₂_R⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    omega
  rw [hemp]
  simp

/-! ### 3. Main prophet acceptance probability and expected gain (Lemma 1.1) -/

/-- Exact acceptance probability `p_j` of element `j : Fin (2 * n)` by
the offline rank-2 prophet `prophetSelect 2` in the two-point model. -/
theorem twoPoint_prophet_accept_prob {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) (j : Fin (2 * n)) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {b : Fin n → Bool |
          twoPointIsR y z b j = true ∧
            twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)} =
      prophetAcceptProb ((twoPointFirstZ y z hn).1 + 1)
        ((twoPointSecondZ y z hn).1 + 1) (j.1 + 1) := by
  let j₀ := twoPointFirstZ y z hn
  let k₀ := twoPointSecondZ y z hn
  rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
  · rw [prophetAcceptProb_lt_jStar (by omega) (by exact Nat.add_lt_add_right hj_lt 1)]
    exact prophet_accept_prob_lt_firstZ hyz hinj hn hj_lt
  · rw [prophetAcceptProb_eq_jStar (by omega), Nat.add_sub_cancel]
    exact prophet_accept_prob_eq_firstZ hyz hinj hn
  · rcases lt_trichotomy j k₀ with hk_lt | rfl | hk_gt
    · rw [prophetAcceptProb_between (by exact Nat.add_lt_add_right hj_gt 1)
        (by exact Nat.add_lt_add_right hk_lt 1), show j.1 + 1 - 2 = j.1 - 1 by omega]
      exact prophet_accept_prob_between hyz hinj hn hj_gt hk_lt
    · rw [prophetAcceptProb_eq_kStar (by exact Nat.add_lt_add_right hj_gt 1),
        show k₀.1 + 1 - 3 = k₀.1 - 2 by omega]
      exact prophet_accept_prob_eq_secondZ hyz hinj hn
    · rw [prophetAcceptProb_gt_kStar (by exact Nat.add_lt_add_right hj_gt 1)
        (by exact Nat.add_lt_add_right hk_gt 1)]
      exact prophet_accept_prob_gt_secondZ hyz hinj hn hk_gt

/-- Exact expected gain of the offline rank-2 prophet
`prophetSelect 2` in the two-point model:
`𝔼[∑ i ∈ prophetSelect 2 r, weight (r i)] = ∑ j : Fin (2 * n), p_j * weight (w_j)`. -/
theorem twoPoint_expected_prophet_gain {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) (weight : α → ℝ) :
    ∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
          weight (twoPointRealization y z b i)
      ∂(uniformOn (Set.univ : Set (Fin n → Bool))) =
      ∑ j : Fin (2 * n),
        prophetAcceptProb ((twoPointFirstZ y z hn).1 + 1)
          ((twoPointSecondZ y z hn).1 + 1) (j.1 + 1) *
          weight (twoPointWeightSeq y z j) := by
  classical
  have hpoint : ∀ b : Fin n → Bool,
      ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
        weight (twoPointRealization y z b i) =
      ∑ j : Fin (2 * n),
        (if b ∈ {b : Fin n → Bool |
            twoPointIsR y z b j = true ∧
              twoPointItemOf y z j ∈ prophetSelect 2 (twoPointRealization y z b)}
          then (1 : ℝ) else 0) * weight (twoPointWeightSeq y z j) := by
    intro b
    rw [sum_selection_eq_sum_elements hinj weight b (prophetSelect 2 (twoPointRealization y z b))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  simp_rw [hpoint]
  rw [integral_uniformOn_bool, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, ← integral_uniformOn_bool,
    integral_indicator_uniformOn_bool, twoPoint_prophet_accept_prob hyz hinj hn j]

/-! ### 4. Concrete verification witness (`n = 2`) -/

/-- Concrete `n = 2` verification of `twoPoint_expected_prophet_gain` on `y = ![4, 2]`,
`z = ![3, 1]`, where the four sorted weights are `4 > 3 > 2 > 1`, `j^* = 3`, `k^* = 4`, and the
expected prophet gain equals `1/2 * 4 + 1/2 * 3 + 1/2 * 2 + 1/2 * 1 = 5`. -/
theorem twoPointProphet_fin2_witness :
    let y : Fin 2 → ℝ := ![4, 2]
    let z : Fin 2 → ℝ := ![3, 1]
    (∀ i : Fin 2, z i < y i) ∧
      Function.Injective (Sum.elim y z) ∧
      ∫ b : Fin 2 → Bool,
          ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
            twoPointRealization y z b i
        ∂(uniformOn (Set.univ : Set (Fin 2 → Bool))) = 5 := by
  dsimp only
  have hyz : ∀ i : Fin 2, (![3, 1] : Fin 2 → ℝ) i < (![4, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hinj : Function.Injective (Sum.elim (![4, 2] : Fin 2 → ℝ) (![3, 1] : Fin 2 → ℝ)) := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp at h ⊢
  refine ⟨hyz, hinj, ?_⟩
  rw [integral_uniformOn_bool]
  have hfin2 : ∀ b : Fin 2 → Bool,
      b = ![false, false] ∨ b = ![false, true] ∨ b = ![true, false] ∨ b = ![true, true] := by
    intro b
    cases h0 : b 0 <;> cases h1 : b 1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  have hcard : ∀ b : Fin 2 → Bool,
      prophetSelect 2 (twoPointRealization (![4, 2] : Fin 2 → ℝ) (![3, 1] : Fin 2 → ℝ) b) =
        Finset.univ := by
    intro b
    refine Finset.eq_univ_of_card _ ?_
    rw [prophetSelect_card]
    simp
  have hsum : ∀ b : Fin 2 → Bool,
      ∑ i ∈ prophetSelect 2 (twoPointRealization (![4, 2] : Fin 2 → ℝ) (![3, 1] : Fin 2 → ℝ) b),
        twoPointRealization (![4, 2] : Fin 2 → ℝ) (![3, 1] : Fin 2 → ℝ) b i =
        twoPointRealization (![4, 2] : Fin 2 → ℝ) (![3, 1] : Fin 2 → ℝ) b 0 +
          twoPointRealization (![4, 2] : Fin 2 → ℝ) (![3, 1] : Fin 2 → ℝ) b 1 := by
    intro b
    rw [hcard b, Fin.sum_univ_two]
  simp_rw [hsum]
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hfin2 b
  rw [huniv]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [twoPointRealization_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, ite_false, ite_true]
  norm_num

end Papers.arxiv_2306_17716
