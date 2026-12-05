module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Hercher and Frank Niedermeyer, "Efficient Calculation the Number of Partitions of the
Set {1, 2, ..., 3n} into Subsets {x, y, z} Satisfying x + y = z", arXiv:2307.00303,
https://arxiv.org/abs/2307.00303 (DOI: 10.1142/S2811007224500056). Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_00303.IncrementalUpdates

import Mathlib.Algebra.BigOperators.Fin

/-!
# Recursive Counting Algorithms and Correctness (`arXiv:2307.00303`)

This module formalizes the recursive counting algorithms of Section 2 (Algorithm 1 / `Algo_0`,
Algorithm 2 / `Algo_1` threading incremental `(S₁, S₂)` sums via `IncrementalUpdates` and pruning
via Theorem 1, the reduced `S₁ = S₂` search, and the improved algorithm incorporating Theorem 2),
together with complete proofs that every algorithm returns `sumTriplePartitionCount S`,
plus verified exact small values of OEIS A108235 (`a₁ = 1`, `a₂ = 0`, `a₃ = 0`, `a₄ = 8`,
`a₅ = 21`).

## Main declarations (in `Papers.arxiv_2307_00303`)

* `validMinPartners`, `sumTriplePartitionCount_eq_sum_partners`:
  fundamental recursive decomposition of `sumTriplePartitionCount S` by choosing the unique triple
  `{b₁, y, b₁ + y}` containing the smallest element `b₁` of `S`.
* `sumTriplePartitionCount_empty`, `sumTriplePartitionCount_card_three`:
  base cases `m = 0` and `m = 1` (`S.card = 3`).
* `countPartitionsNaive`, `countPartitionsNaive_eq`: naive recursive
  counter and proof that it equals `sumTriplePartitionCount S`.
* `countPartitionsBasicAux`, `countPartitionsBasic`,
  `countPartitionsBasicAux_eq`, `countPartitionsBasic_eq`: stateful
  `(S, S₁, S₂)` recursive counter maintaining incremental `(S₁, S₂)` updates from
  `IncrementalUpdates` and pruning `S₁ > S₂`.
* `countPartitionsTight`, `countPartitionsTight_le`,
  `countPartitionsTight_eq`: reduced search in the `S₁ = S₂` regime.
* `countPartitionsImproved`, `countPartitionsImproved_eq`: improved
  recursive counter checking `b₁ + b_{2m} > b_{3m}`, `b₁ + b_{2m} = b_{3m}`,
  `b₁ + b_{2m+1} > b_{3m}`, and `S₁ = S₂`.
* `sumTriplePartitionCount_Icc_one` through
  `sumTriplePartitionCount_Icc_five`: verified exact small values of OEIS A108235.

## Source correspondence

* Section 2, Algorithm 1 (`\label{Algo_0}`, `main.tex` lines 113–139):
  `sumTriplePartitionCount_eq_sum_partners`, `countPartitionsNaive`,
  `countPartitionsNaive_eq`.
* Section 2, Algorithm 2 (`\label{Algo_1}`, `main.tex` lines 155–200):
  `countPartitionsBasicAux`, `countPartitionsBasic`,
  `countPartitionsBasicAux_eq`, `countPartitionsBasic_eq`.
* Section 2 improvements (`main.tex` lines 224–234):
  `countPartitionsTight`, `countPartitionsTight_eq`,
  `countPartitionsImproved`, `countPartitionsImproved_eq`.
* Section 2, OEIS A108235 small values (`main.tex` lines 236–241):
  `sumTriplePartitionCount_Icc_one`–`five`.

## Formalization notes

Section 2 bullet 4 (`main.tex` line 230) overstates the tight-sum trigger as `i ≥ 2m + 1`;
`countPartitionsImproved` uses the sharp repaired condition `b₁ + b_{2m+1} > b_{3m}` (counterexample
in `Pruning.lean`). See `README.md#formalization-notes`.
-/

open Finset

namespace Papers.arxiv_2307_00303

section RecursiveDecomposition

variable {α : Type*} [AddCommMonoid α] [LinearOrder α]

/-- Given a finite set `S` and a sum-triple `t ⊆ S`, there is a canonical bijection between
sum-triple partitions of `S` containing `t` and sum-triple partitions of `S \ t`. -/
private def sumTriplePartitionsWithPartEquiv {S : Finset α} (t : Finset α)
    (ht_sub : t ⊆ S) (ht_triple : IsSumTriple t) :
    {P : Finpartition S // IsSumTriplePartition P ∧ t ∈ P.parts} ≃
      {Q : Finpartition (S \ t) // IsSumTriplePartition Q} where
  toFun P :=
    have hsup : (P.1.parts.erase t).sup id = S \ t := by
      ext a
      simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro ⟨u, ⟨hut, huP⟩, hau⟩
        exact ⟨P.1.le huP hau, fun hat ↦ hut (P.1.eq_of_mem_parts huP P.2.2 hau hat)⟩
      · rintro ⟨haS, hant⟩
        rcases P.1.exists_mem haS with ⟨u, huP, hau⟩
        exact ⟨u, ⟨fun h ↦ hant (h ▸ hau), huP⟩, hau⟩
    ⟨P.1.ofSubset (Finset.erase_subset t P.1.parts) hsup,
      fun u hu ↦ P.2.1 u (Finset.mem_of_mem_erase hu)⟩
  invFun Q :=
    have hdisj : Disjoint (S \ t) t := Finset.sdiff_disjoint
    have ht_ne_bot : t ≠ ⊥ := by
      intro h
      have hne := ht_triple.nonempty
      rw [h] at hne
      exact Finset.not_nonempty_empty hne
    have hsup_eq : (S \ t) ⊔ t = S := by
      simp [Finset.sdiff_union_of_subset ht_sub]
    let P0 : Finpartition S :=
      { parts := insert t Q.1.parts
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro u hu v hv huv
          rw [Finset.mem_coe, Finset.mem_insert] at hu hv
          change Disjoint u v
          rcases hu with rfl | huQ
          · rcases hv with rfl | hvQ
            · exact absurd rfl huv
            · exact Disjoint.mono_right (Q.1.le hvQ) hdisj.symm
          · rcases hv with rfl | hvQ
            · exact Disjoint.mono_left (Q.1.le huQ) hdisj
            · exact Q.1.disjoint huQ hvQ huv
        sup_parts := by
          rw [Finset.sup_insert, id_eq, Q.1.sup_parts, sup_comm]
          exact hsup_eq
        bot_notMem := by
          rw [Finset.mem_insert, not_or]
          exact ⟨ht_ne_bot.symm, Q.1.bot_notMem⟩ }
    ⟨P0,
      fun u hu ↦ by
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | huQ
        · exact ht_triple
        · exact Q.2 u huQ,
      Finset.mem_insert_self t Q.1.parts⟩
  left_inv P := by
    ext : 1
    apply Finpartition.ext
    change insert t (P.1.parts.erase t) = P.1.parts
    exact Finset.insert_erase P.2.2
  right_inv Q := by
    ext : 1
    apply Finpartition.ext
    change (insert t Q.1.parts).erase t = Q.1.parts
    have ht_notQ : t ∉ Q.1.parts := by
      intro htQ
      rcases ht_triple.nonempty with ⟨x, hxt⟩
      have hx_sdiff : x ∈ S \ t := Q.1.le htQ hxt
      exact (Finset.mem_sdiff.mp hx_sdiff).2 hxt
    exact Finset.erase_insert ht_notQ

@[expose] public section

/-- The set of valid partner elements `y ∈ S` for the minimum element `b₁ = S.min' hne` of a
nonempty set `S`: those `y ∈ S` with `b₁ < y` and `b₁ + y ∈ S`. -/
def validMinPartners (S : Finset α) (hne : S.Nonempty) : Finset α :=
  S.filter fun y ↦ S.min' hne < y ∧ S.min' hne + y ∈ S

lemma validMinPartners_def (S : Finset α) (hne : S.Nonempty) :
    validMinPartners S hne = S.filter fun y ↦ S.min' hne < y ∧ S.min' hne + y ∈ S :=
  rfl

@[simp, grind =]
lemma mem_validMinPartners {S : Finset α} {hne : S.Nonempty} {y : α} :
    y ∈ validMinPartners S hne ↔ y ∈ S ∧ S.min' hne < y ∧ S.min' hne + y ∈ S := by
  simp [validMinPartners]

/-- Base case `S = ∅`: the unique empty partition is vacuously a sum-triple partition. -/
@[simp]
lemma sumTriplePartitionCount_empty : sumTriplePartitionCount (∅ : Finset α) = 1 := by
  rw [sumTriplePartitionCount_def]
  have hEq : sumTriplePartitions (∅ : Finset α) = {Finpartition.empty (Finset α)} := by
    ext P
    simp only [mem_sumTriplePartitions, Finset.mem_singleton]
    constructor
    · intro _
      apply Finpartition.ext
      change P.parts = ∅
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have hte : t = ⊥ := Finset.subset_empty.mp (P.le ht)
      exact P.bot_notMem (hte ▸ ht)
    · rintro rfl
      intro t ht
      simp [Finpartition.empty] at ht
  rw [hEq, Finset.card_singleton]

end

variable [IsOrderedCancelAddMonoid α]

public section

/-- Fundamental recursive counting identity: for any nonempty finite set `S` of positive elements,
`sumTriplePartitionCount S` equals the sum over all `y ∈ S` with `b₁ < y` and `b₁ + y ∈ S` of
`sumTriplePartitionCount (S \ {b₁, y, b₁ + y})`. -/
theorem sumTriplePartitionCount_eq_sum_partners {S : Finset α} (hne : S.Nonempty)
    (hpos : ∀ a ∈ S, (0 : α) < a) :
    sumTriplePartitionCount S =
      ∑ y ∈ validMinPartners S hne,
        sumTriplePartitionCount (S \ {S.min' hne, y, S.min' hne + y}) := by
  set b₁ := S.min' hne
  have hb₁_mem : b₁ ∈ S := Finset.min'_mem S hne
  have hb₁_pos : 0 < b₁ := hpos b₁ hb₁_mem
  have htriple_of_mem : ∀ y ∈ validMinPartners S hne,
      IsSumTriple ({b₁, y, b₁ + y} : Finset α) := by
    intro y hy
    rcases mem_validMinPartners.mp hy with ⟨hyS, hby, hsumS⟩
    have hyz : y < b₁ + y := lt_add_of_pos_left y hb₁_pos
    exact (isSumTriple_iff_exists_lt fun a ha ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hb₁_pos
      · exact hpos a hyS
      · exact hpos _ hsumS).mpr ⟨b₁, y, b₁ + y, hby, hyz, rfl, rfl⟩
  have hsub_of_mem : ∀ y ∈ validMinPartners S hne, ({b₁, y, b₁ + y} : Finset α) ⊆ S := by
    intro y hy u hu
    rcases mem_validMinPartners.mp hy with ⟨hyS, _, hsumS⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hb₁_mem
    · exact hyS
    · exact hsumS
  have hfiber : ∀ P ∈ sumTriplePartitions S,
      ∃! y ∈ validMinPartners S hne, ({b₁, y, b₁ + y} : Finset α) ∈ P.parts := by
    intro P hP
    have hP' : IsSumTriplePartition P := mem_sumTriplePartitions.mp hP
    rcases P.exists_mem hb₁_mem with ⟨t, ht, hb₁_t⟩
    rcases (isSumTriple_iff_exists_lt (fun a ha ↦ hpos a (P.le ht ha))).mp (hP' t ht) with
      ⟨x, y, z, hxy, hyz, rfl, hsum⟩
    have hx_eq : x = b₁ := by
      have hxS : x ∈ S := P.le ht (by simp)
      have hle : b₁ ≤ x := Finset.min'_le S x hxS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁_t
      rcases hb₁_t with rfl | rfl | rfl
      · rfl
      · exact absurd (lt_of_le_of_lt hle hxy) (lt_irrefl _)
      · exact absurd (lt_of_le_of_lt hle (lt_trans hxy hyz)) (lt_irrefl _)
    subst hx_eq
    subst hsum
    have hy_valid : y ∈ validMinPartners S hne :=
      mem_validMinPartners.mpr ⟨P.le ht (by simp), hxy, P.le ht (by simp [b₁])⟩
    refine ⟨y, ⟨hy_valid, ht⟩, ?_⟩
    rintro y' ⟨hy'_valid, ht'⟩
    have heq : ({b₁, y', b₁ + y'} : Finset α) = {b₁, y, b₁ + y} :=
      P.eq_of_mem_parts ht' ht (a := b₁) (by simp) (by simp)
    rcases mem_validMinPartners.mp hy'_valid with ⟨_, hby', _⟩
    have hy'_in : y' ∈ ({b₁, y, b₁ + y} : Finset α) := heq ▸ by simp
    have hy_in : y ∈ ({b₁, y', b₁ + y'} : Finset α) := heq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'_in hy_in
    rcases hy'_in with h1 | h2 | h3
    · exact absurd h1 (ne_of_gt hby')
    · exact h2
    · rcases hy_in with h4 | h5 | h6
      · exact absurd h4 (ne_of_gt hxy)
      · exact h5.symm
      · have hlt1 : y < b₁ + y := lt_add_of_pos_left y hb₁_pos
        have hlt2 : y' < b₁ + y' := lt_add_of_pos_left y' hb₁_pos
        exact absurd (lt_trans (h3 ▸ hlt1) (h6 ▸ hlt2)) (lt_irrefl y)
  have hbiUnion : sumTriplePartitions S =
      (validMinPartners S hne).biUnion fun y ↦
        (sumTriplePartitions S).filter fun P ↦ ({b₁, y, b₁ + y} : Finset α) ∈ P.parts := by
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hP
      rcases (hfiber P hP).exists with ⟨y, hy, hmem⟩
      exact ⟨y, hy, hP, hmem⟩
    · rintro ⟨_, _, hP, _⟩
      exact hP
  have hdisj : (validMinPartners S hne : Set α).PairwiseDisjoint fun y ↦
      (sumTriplePartitions S).filter fun P ↦ ({b₁, y, b₁ + y} : Finset α) ∈ P.parts := by
    intro y₁ hy₁ y₂ hy₂ hne_y
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    rw [Finset.mem_filter] at hP₁ hP₂
    exact hne_y ((hfiber P hP₁.1).unique ⟨hy₁, hP₁.2⟩ ⟨hy₂, hP₂.2⟩)
  rw [sumTriplePartitionCount_def, hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [sumTriplePartitionCount_def]
  have e := sumTriplePartitionsWithPartEquiv ({b₁, y, b₁ + y} : Finset α)
    (hsub_of_mem y hy) (htriple_of_mem y hy)
  have hcardL :
      ((sumTriplePartitions S).filter fun P ↦ ({b₁, y, b₁ + y} : Finset α) ∈ P.parts).card =
        Fintype.card {P : Finpartition S //
          IsSumTriplePartition P ∧ ({b₁, y, b₁ + y} : Finset α) ∈ P.parts} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨P, hP⟩ ↦ ⟨P, by
          rw [Finset.mem_filter, mem_sumTriplePartitions] at hP; exact hP⟩
        invFun := fun ⟨P, hP⟩ ↦ ⟨P, by
          rw [Finset.mem_filter, mem_sumTriplePartitions]; exact hP⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcardR : (sumTriplePartitions (S \ {b₁, y, b₁ + y})).card =
      Fintype.card {Q : Finpartition (S \ {b₁, y, b₁ + y}) // IsSumTriplePartition Q} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, mem_sumTriplePartitions.mp hQ⟩
        invFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, mem_sumTriplePartitions.mpr hQ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcardL, hcardR]
  exact Fintype.card_congr e

/-- Base case `m = 1` (`S.card = 3`, all elements positive): `sumTriplePartitionCount S = 1` iff
`S₁ = S₂` (i.e. `b₁ + b₂ = b₃`), and `0` otherwise. -/
theorem sumTriplePartitionCount_card_three {S : Finset α} (hcard : S.card = 3)
    (hpos : ∀ a ∈ S, (0 : α) < a) :
    sumTriplePartitionCount S = if lowerTwoThirdsSum S = upperOneThirdSum S then 1 else 0 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let b := S.orderEmbOfFin hcard
  have hS_eq : S = {b ⟨0, by omega⟩, b ⟨1, by omega⟩, b ⟨2, by omega⟩} := by
    rw [← Finset.image_orderEmbOfFin_univ S hcard]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [b]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
  have hS1 : lowerTwoThirdsSum S = b ⟨0, by omega⟩ + b ⟨1, by omega⟩ := by
    have hcard' : S.card = 3 * 1 := hcard
    rw [lowerTwoThirdsSum_eq_sum_orderEmbOfFin hcard', Fin.sum_univ_two]
    rfl
  have hS2 : upperOneThirdSum S = b ⟨2, by omega⟩ := by
    have hcard' : S.card = 3 * 1 := hcard
    rw [upperOneThirdSum_eq_sum_orderEmbOfFin hcard', Fin.sum_univ_one]
    rfl
  have h01 : b ⟨0, by omega⟩ < b ⟨1, by omega⟩ := b.strictMono (by simp [Fin.lt_def])
  have h12 : b ⟨1, by omega⟩ < b ⟨2, by omega⟩ := b.strictMono (by simp [Fin.lt_def])
  split_ifs with hS12
  · rw [hS1, hS2] at hS12
    have htriple : IsSumTriple S :=
      (isSumTriple_iff_exists_lt hpos).mpr
        ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b ⟨2, by omega⟩, h01, h12, hS_eq, hS12⟩
    have hind : IsSumTriplePartition (Finpartition.indiscrete hne.ne_empty) := by
      intro t ht
      simp only [Finpartition.indiscrete, Finset.mem_singleton] at ht
      exact ht ▸ htriple
    have hEq : sumTriplePartitions S = {Finpartition.indiscrete hne.ne_empty} := by
      ext P
      simp only [mem_sumTriplePartitions, Finset.mem_singleton]
      constructor
      · intro hP
        have h1 : P.parts.card = 1 := IsSumTriplePartition.card_parts_eq hP (m := 1) hcard
        rcases Finset.card_eq_one.mp h1 with ⟨t, ht⟩
        have hsup := P.sup_parts
        rw [ht, Finset.sup_singleton, id_eq] at hsup
        apply Finpartition.ext
        rw [ht, hsup]
        rfl
      · rintro rfl
        exact hind
    rw [sumTriplePartitionCount_def, hEq, Finset.card_singleton]
  · rw [sumTriplePartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    have hP' := mem_sumTriplePartitions.mp hP
    have h1 : P.parts.card = 1 := IsSumTriplePartition.card_parts_eq hP' (m := 1) hcard
    rcases Finset.card_eq_one.mp h1 with ⟨t, ht⟩
    have hsup := P.sup_parts
    rw [ht, Finset.sup_singleton, id_eq] at hsup
    have hS_triple : IsSumTriple S := hsup ▸ hP' t (by rw [ht]; simp)
    rcases (isSumTriple_iff_exists_lt hpos).mp hS_triple with
      ⟨x, y, z, hxy, hyz, hSeq2, hsum⟩
    have hmem_l : ∀ u ∈ ({x, y, z} : Finset α),
        u ∈ ({b ⟨0, by omega⟩, b ⟨1, by omega⟩, b ⟨2, by omega⟩} : Finset α) := fun u hu ↦
      (hSeq2.symm.trans hS_eq) ▸ hu
    have hmem_r : ∀ u ∈ ({b ⟨0, by omega⟩, b ⟨1, by omega⟩, b ⟨2, by omega⟩} : Finset α),
        u ∈ ({x, y, z} : Finset α) := fun u hu ↦
      (hS_eq.symm.trans hSeq2) ▸ hu
    have hx_eq : x = b ⟨0, by omega⟩ := by
      have h1 := hmem_l x (by simp)
      have h2 := hmem_r (b ⟨0, by omega⟩) (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · rfl
      · rcases h2 with h | h | h
        · exact h.symm
        · exact absurd (lt_trans h01 hxy) (by rw [h]; exact lt_irrefl _)
        · exact absurd (lt_trans h01 (lt_trans hxy hyz)) (by rw [h]; exact lt_irrefl _)
      · rcases h2 with h | h | h
        · exact h.symm
        · exact absurd (lt_trans (lt_trans h01 h12) hxy) (by rw [h]; exact lt_irrefl _)
        · exact absurd (lt_trans (lt_trans h01 h12) (lt_trans hxy hyz))
            (by rw [h]; exact lt_irrefl _)
    have hz_eq : z = b ⟨2, by omega⟩ := by
      have h1 := hmem_l z (by simp)
      have h2 := hmem_r (b ⟨2, by omega⟩) (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · rcases h2 with h | h | h
        · exact absurd (lt_trans h01 h12) (by rw [h]; exact not_lt_of_gt (lt_trans hxy hyz))
        · exact absurd (lt_trans h01 h12) (by rw [h]; exact not_lt_of_gt hyz)
        · exact h.symm
      · rcases h2 with h | h | h
        · exact absurd h12 (by rw [h]; exact not_lt_of_gt (lt_trans hxy hyz))
        · exact absurd h12 (by rw [h]; exact not_lt_of_gt hyz)
        · exact h.symm
      · rfl
    have hy_eq : y = b ⟨1, by omega⟩ := by
      have h1 := hmem_l y (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h
      · exact absurd (hx_eq ▸ h) (ne_of_gt hxy)
      · exact h
      · exact absurd (hz_eq ▸ h) (ne_of_lt hyz)
    apply hS12
    rw [hS1, hS2, ← hx_eq, ← hy_eq, ← hz_eq, hsum]

end

end RecursiveDecomposition

section Algorithms

/-- Removing any triple containing `S.min' hne` strictly decreases the cardinality of `S`. -/
public lemma card_sdiff_min_triple_lt {S : Finset ℕ} (hne : S.Nonempty) (y : ℕ) :
    (S \ {S.min' hne, y, S.min' hne + y}).card < S.card := by
  set b₁ := S.min' hne
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.sdiff_subset, fun hEq ↦ ?_⟩
  have hmem : b₁ ∈ S \ {b₁, y, b₁ + y} := hEq.symm ▸ Finset.min'_mem S hne
  simp at hmem

/-- If `S.card` is not a multiple of `3`, `sumTriplePartitionCount S = 0`. -/
public lemma sumTriplePartitionCount_eq_zero_of_not_dvd {S : Finset ℕ}
    (hndvd : S.card ≠ 3 * (S.card / 3)) : sumTriplePartitionCount S = 0 := by
  rw [sumTriplePartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hcard := IsSumTriplePartition.card_eq_three_mul (mem_sumTriplePartitions.mp hP)
  omega

private lemma sdiff_min_tight_of_tight {S : Finset ℕ} (hne : S.Nonempty)
    (hcard : S.card = 3 * (S.card / 3)) (h3 : S.card ≠ 3)
    (hS12 : lowerTwoThirdsSum S = upperOneThirdSum S)
    {y : ℕ} (hy : y ∈ validMinPartners S hne)
    (hyL : y ∈ lowerTwoThirds S hcard) (hzU : S.min' hne + y ∈ upperOneThird S hcard) :
    lowerTwoThirdsSum (S \ {S.min' hne, y, S.min' hne + y}) =
      upperOneThirdSum (S \ {S.min' hne, y, S.min' hne + y}) := by
  set b₁ := S.min' hne
  set m := S.card / 3
  have hm : 2 ≤ m := by
    have : 0 < S.card := Finset.card_pos.mpr hne
    omega
  have hb0 : S.orderEmbOfFin hcard ⟨0, by omega⟩ = b₁ := Finset.orderEmbOfFin_zero hcard (by omega)
  rcases mem_validMinPartners.mp hy with ⟨hyS, hby, hzS⟩
  have hy_img : y ∈ Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
    rw [Finset.image_orderEmbOfFin_univ]; exact hyS
  have hz_img : b₁ + y ∈ Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
    rw [Finset.image_orderEmbOfFin_univ]; exact hzS
  rcases Finset.mem_image.mp hy_img with ⟨iy, _, hiy⟩
  rcases Finset.mem_image.mp hz_img with ⟨iz, _, hiz⟩
  have h0y : 0 < iy.1 := by
    have : S.orderEmbOfFin hcard ⟨0, by omega⟩ < S.orderEmbOfFin hcard iy := by
      rw [hb0, hiy]; exact hby
    simpa [Fin.lt_def] using (S.orderEmbOfFin hcard).lt_iff_lt.mp this
  have hiy_lt : iy.1 < 2 * m := by
    have hle := ((mem_lowerTwoThirds_iff_le hcard (by omega)).mp hyL).2
    rw [← hiy] at hle
    have : iy.1 ≤ 2 * m - 1 := (S.orderEmbOfFin hcard).le_iff_le.mp hle
    omega
  have hiz_ge : 2 * m ≤ iz.1 := by
    have hge := ((mem_upperOneThird_iff_ge hcard (by omega)).mp hzU).2
    rw [← hiz] at hge
    exact (S.orderEmbOfFin hcard).le_iff_le.mp hge
  have hupd := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case2 hcard hm h0y hiy_lt
    hiz_ge
  dsimp only at hupd
  rw [hb0, hiy, hiz] at hupd
  omega

/-- Helper computing updated sums `(S₁', S₂')` on `S \ {b₁, y, b₁ + y}` via the three-branch
incremental formulas of `IncrementalUpdates`. -/
private def nextSums (S : Finset ℕ) (S₁ S₂ : ℕ) (hcard : S.card = 3 * (S.card / 3))
    (hm : 2 ≤ S.card / 3) (hne : S.Nonempty) (y : ℕ) : ℕ × ℕ :=
  let m := S.card / 3
  let b := S.orderEmbOfFin hcard
  let b₁ := S.min' hne
  let b2m := b ⟨2 * m - 1, by omega⟩
  let b2m1 := b ⟨2 * m, by omega⟩
  if b2m < y then
    (S₁ - b₁ - b2m, S₂ - y - (b₁ + y) + b2m)
  else if b2m1 ≤ b₁ + y then
    (S₁ - b₁ - y, S₂ - (b₁ + y))
  else
    (S₁ - b₁ - y - (b₁ + y) + b2m1, S₂ - b2m1)

private lemma nextSums_eq (S : Finset ℕ) (hcard : S.card = 3 * (S.card / 3))
    (hm : 2 ≤ S.card / 3) (hne : S.Nonempty) (hpos : ∀ a ∈ S, 0 < a)
    {y : ℕ} (hy : y ∈ validMinPartners S hne) :
    nextSums S (lowerTwoThirdsSum S) (upperOneThirdSum S) hcard hm hne y =
      (lowerTwoThirdsSum (S \ {S.min' hne, y, S.min' hne + y}),
       upperOneThirdSum (S \ {S.min' hne, y, S.min' hne + y})) := by
  set m := S.card / 3
  let b := S.orderEmbOfFin hcard
  have hb0 : b ⟨0, by omega⟩ = S.min' hne := Finset.orderEmbOfFin_zero hcard (by omega)
  rcases mem_validMinPartners.mp hy with ⟨hyS, hby, hzS⟩
  have hy_img : y ∈ Finset.image b Finset.univ := by
    rw [Finset.image_orderEmbOfFin_univ]; exact hyS
  have hz_img : S.min' hne + y ∈ Finset.image b Finset.univ := by
    rw [Finset.image_orderEmbOfFin_univ]; exact hzS
  rcases Finset.mem_image.mp hy_img with ⟨iy, _, hiy⟩
  rcases Finset.mem_image.mp hz_img with ⟨iz, _, hiz⟩
  have h0y : 0 < iy.1 := by
    have : b ⟨0, by omega⟩ < b iy := by rw [hb0, hiy]; exact hby
    simpa [Fin.lt_def] using b.lt_iff_lt.mp this
  have hyz : iy < iz := by
    have : b iy < b iz := by
      rw [hiy, hiz]
      exact lt_add_of_pos_left y (hpos _ (Finset.min'_mem S hne))
    exact b.lt_iff_lt.mp this
  dsimp only [nextSums]
  by_cases h1 : b ⟨2 * m - 1, by omega⟩ < y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hiy_ge : 2 * m ≤ iy.1 := by
      have : (⟨2 * m - 1, by omega⟩ : Fin (3 * m)) < iy := by
        apply b.lt_iff_lt.mp; rwa [hiy]
      have : 2 * m - 1 < iy.1 := this
      omega
    have hupd := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case1 hcard hm hiy_ge hyz
    dsimp only at hupd
    rw [hb0, hiy, hiz] at hupd
    exact Prod.ext hupd.1.symm hupd.2.symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hiy_lt : iy.1 < 2 * m := by
      have hle : b iy ≤ b ⟨2 * m - 1, by omega⟩ := by
        rw [hiy]; exact not_lt.mp h1
      have : iy.1 ≤ 2 * m - 1 := b.le_iff_le.mp hle
      omega
    by_cases h2 : b ⟨2 * m, by omega⟩ ≤ S.min' hne + y
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      have hiz_ge : 2 * m ≤ iz.1 := by
        have : (⟨2 * m, by omega⟩ : Fin (3 * m)) ≤ iz := by
          apply b.le_iff_le.mp; rwa [hiz]
        exact this
      have hupd := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case2 hcard hm h0y hiy_lt
        hiz_ge
      dsimp only at hupd
      rw [hb0, hiy, hiz] at hupd
      exact Prod.ext hupd.1.symm hupd.2.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hiz_lt : iz.1 < 2 * m := by
        have : b iz < b ⟨2 * m, by omega⟩ := by
          rw [hiz]; exact lt_of_not_ge h2
        exact b.lt_iff_lt.mp this
      have hupd := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case3 hcard hm h0y hyz
        hiz_lt
      dsimp only at hupd
      rw [hb0, hiy, hiz] at hupd
      exact Prod.ext hupd.1.symm hupd.2.symm

public section

/-- Naive recursive counter for the number of sum-triple partitions of a finite set `S` of
positive natural numbers, enumerating all triples `{b₁, y, b₁ + y}` containing `b₁ = min S`. -/
def countPartitionsNaive (S : Finset ℕ) : ℕ :=
  if hne : S.Nonempty then
    if S.card % 3 ≠ 0 then 0
    else if S.card = 3 then
      if lowerTwoThirdsSum S = upperOneThirdSum S then 1 else 0
    else
      ∑ y ∈ validMinPartners S hne,
        countPartitionsNaive (S \ {S.min' hne, y, S.min' hne + y})
  else 1
termination_by S.card
decreasing_by exact card_sdiff_min_triple_lt hne y

/-- For every finite set `S` of positive natural numbers, `countPartitionsNaive S` equals
`sumTriplePartitionCount S`. -/
theorem countPartitionsNaive_eq (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a) :
    countPartitionsNaive S = sumTriplePartitionCount S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rw [countPartitionsNaive]
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      by_cases hmod : S.card % 3 ≠ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
        exact (sumTriplePartitionCount_eq_zero_of_not_dvd (by omega)).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
        by_cases h3 : S.card = 3
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
          exact (sumTriplePartitionCount_card_three h3 hpos).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3,
            sumTriplePartitionCount_eq_sum_partners hne hpos]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          exact ih _ (hn ▸ card_sdiff_min_triple_lt hne y) _
            (fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1) rfl
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      simp

/-- Stateful basic recursive counting helper taking `(S, S₁, S₂)` and maintaining `S₁, S₂`
incrementally across recursive calls while pruning any branch with `S₁ > S₂`. -/
def countPartitionsBasicAux (S : Finset ℕ) (S₁ S₂ : ℕ) : ℕ :=
  if hne : S.Nonempty then
    if hcard : S.card = 3 * (S.card / 3) then
      if _ : S.card = 3 then
        if S₁ = S₂ then 1 else 0
      else if S₂ < S₁ then 0
      else
        let hm : 2 ≤ S.card / 3 := by
          have : 0 < S.card := Finset.card_pos.mpr hne
          omega
        ∑ y ∈ validMinPartners S hne,
          let p := nextSums S S₁ S₂ hcard hm hne y
          countPartitionsBasicAux (S \ {S.min' hne, y, S.min' hne + y}) p.1 p.2
    else 0
  else 1
termination_by S.card
decreasing_by exact card_sdiff_min_triple_lt hne y

/-- Stateful basic recursive counting function with `S₁ > S₂` pruning and incremental `(S₁, S₂)`
updates across recursive calls. -/
def countPartitionsBasic (S : Finset ℕ) : ℕ :=
  countPartitionsBasicAux S (lowerTwoThirdsSum S) (upperOneThirdSum S)

/-- Exactness of the stateful incremental counter `countPartitionsBasicAux` whenever
`S₁ = lowerTwoThirdsSum S` and `S₂ = upperOneThirdSum S`. -/
theorem countPartitionsBasicAux_eq (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a) :
    countPartitionsBasicAux S (lowerTwoThirdsSum S) (upperOneThirdSum S) =
      sumTriplePartitionCount S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rw [countPartitionsBasicAux]
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      by_cases hcard : S.card = 3 * (S.card / 3)
      · rw [dite_eq_left_of_eq_true (eq_true hcard)]
        by_cases h3 : S.card = 3
        · rw [dite_eq_left_of_eq_true (eq_true h3)]
          exact (sumTriplePartitionCount_card_three h3 hpos).symm
        · rw [dite_eq_right_of_eq_false (eq_false h3)]
          by_cases hprune : upperOneThirdSum S < lowerTwoThirdsSum S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hprune h]
            symm
            rw [sumTriplePartitionCount_def, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro P hP
            have hle := IsSumTriplePartition.lowerTwoThirdsSum_le_upperOneThirdSum
              (mem_sumTriplePartitions.mp hP) hpos
            omega
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hprune,
              sumTriplePartitionCount_eq_sum_partners hne hpos]
            dsimp only
            have hm : 2 ≤ S.card / 3 := by
              have : 0 < S.card := Finset.card_pos.mpr hne
              omega
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [nextSums_eq S hcard hm hne hpos hy]
            exact ih _ (hn ▸ card_sdiff_min_triple_lt hne y) _
              (fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1) rfl
      · rw [dite_eq_right_of_eq_false (eq_false hcard)]
        exact (sumTriplePartitionCount_eq_zero_of_not_dvd hcard).symm
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      simp

/-- For every finite set `S` of positive natural numbers, `countPartitionsBasic S` equals
`sumTriplePartitionCount S`. -/
theorem countPartitionsBasic_eq (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a) :
    countPartitionsBasic S = sumTriplePartitionCount S :=
  countPartitionsBasicAux_eq S hpos

/-- Reduced recursive search function for the tight regime `S₁ = S₂`: restricts valid partners
`y` of `b₁` to `{b₂, ..., b_{2m}}` with `b₁ + y ∈ {b_{2m+1}, ..., b_{3m}}`, without recomputing
`S₁` and `S₂` on recursive calls. -/
def countPartitionsTight (S : Finset ℕ) : ℕ :=
  if hne : S.Nonempty then
    if hcard : S.card = 3 * (S.card / 3) then
      if S.card = 3 then
        if lowerTwoThirdsSum S = upperOneThirdSum S then 1 else 0
      else
        let b₁ := S.min' hne
        ∑ y ∈ (validMinPartners S hne).filter (fun y ↦
            y ∈ lowerTwoThirds S hcard ∧ b₁ + y ∈ upperOneThird S hcard),
          countPartitionsTight (S \ {b₁, y, b₁ + y})
    else 0
  else 1
termination_by S.card
decreasing_by exact card_sdiff_min_triple_lt hne y

/-- `countPartitionsTight S` never overcounts `sumTriplePartitionCount S`. -/
lemma countPartitionsTight_le (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a) :
    countPartitionsTight S ≤ sumTriplePartitionCount S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rw [countPartitionsTight]
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      by_cases hcard : S.card = 3 * (S.card / 3)
      · rw [dite_eq_left_of_eq_true (eq_true hcard)]
        by_cases h3 : S.card = 3
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h, sumTriplePartitionCount_card_three h3 hpos]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3,
            sumTriplePartitionCount_eq_sum_partners hne hpos]
          dsimp only
          calc ∑ y ∈ (validMinPartners S hne).filter _,
                  countPartitionsTight (S \ {S.min' hne, y, S.min' hne + y})
              ≤ ∑ y ∈ (validMinPartners S hne).filter _,
                  sumTriplePartitionCount (S \ {S.min' hne, y, S.min' hne + y}) :=
                Finset.sum_le_sum fun y _ ↦
                  ih _ (hn ▸ card_sdiff_min_triple_lt hne y) _
                    (fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1) rfl
            _ ≤ ∑ y ∈ validMinPartners S hne,
                  sumTriplePartitionCount (S \ {S.min' hne, y, S.min' hne + y}) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      · rw [dite_eq_right_of_eq_false (eq_false hcard)]
        exact Nat.zero_le _
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      simp

/-- Exactness of the reduced tight-regime search `countPartitionsTight`: whenever `S₁ = S₂` holds
on a set `S` of positive natural numbers, `countPartitionsTight S = sumTriplePartitionCount S`. -/
theorem countPartitionsTight_eq (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a)
    (hS12 : lowerTwoThirdsSum S = upperOneThirdSum S) :
    countPartitionsTight S = sumTriplePartitionCount S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rw [countPartitionsTight]
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      by_cases hcard : S.card = 3 * (S.card / 3)
      · rw [dite_eq_left_of_eq_true (eq_true hcard)]
        by_cases h3 : S.card = 3
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
          exact (sumTriplePartitionCount_card_three h3 hpos).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3,
            sumTriplePartitionCount_eq_sum_partners hne hpos]
          dsimp only
          set b₁ := S.min' hne
          have hzero : ∀ y ∈ validMinPartners S hne,
              ¬(y ∈ lowerTwoThirds S hcard ∧ b₁ + y ∈ upperOneThird S hcard) →
              sumTriplePartitionCount (S \ {b₁, y, b₁ + y}) = 0 := by
            intro y hy hnot
            rw [sumTriplePartitionCount_def, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro Q hQ
            have hQ' := mem_sumTriplePartitions.mp hQ
            rcases mem_validMinPartners.mp hy with ⟨hyS, hby, hsumS⟩
            have hb₁_mem : b₁ ∈ S := Finset.min'_mem S hne
            have hb₁_pos : 0 < b₁ := hpos b₁ hb₁_mem
            have hsub : ({b₁, y, b₁ + y} : Finset ℕ) ⊆ S := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            have htriple : IsSumTriple ({b₁, y, b₁ + y} : Finset ℕ) :=
              (isSumTriple_iff_exists_lt fun a ha ↦ hpos a (hsub ha)).mpr
                ⟨b₁, y, b₁ + y, hby, lt_add_of_pos_left y hb₁_pos, rfl, rfl⟩
            let P := (sumTriplePartitionsWithPartEquiv ({b₁, y, b₁ + y} : Finset ℕ) hsub
              htriple).symm ⟨Q, hQ'⟩
            have hsep := (IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_iff
              P.2.1 hcard hpos).mp hS12
            have hmax_eq : ({b₁, y, b₁ + y} : Finset ℕ).max' htriple.nonempty = b₁ + y := by
              apply le_antisymm
              · rw [Finset.max'_le_iff]
                intro a ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl | rfl <;> omega
              · exact Finset.le_max' _ _ (by simp)
            have hy_small : y ∈ sumTripleSmallSet P.1 :=
              (mem_sumTripleSmallSet_iff P.2.1).mpr ⟨{b₁, y, b₁ + y}, P.2.2, by
                rw [hmax_eq, Finset.mem_erase]
                exact ⟨by omega, by simp⟩⟩
            have hz_max : b₁ + y ∈ sumTripleMaxSet P.1 :=
              (mem_sumTripleMaxSet_iff P.2.1).mpr ⟨{b₁, y, b₁ + y}, P.2.2, hmax_eq⟩
            rw [hsep.1] at hy_small
            rw [hsep.2] at hz_max
            exact hnot ⟨hy_small, hz_max⟩
          rw [← Finset.sum_filter_of_ne (p := fun y ↦
            y ∈ lowerTwoThirds S hcard ∧ b₁ + y ∈ upperOneThird S hcard)
            (fun y hy hne0 ↦ by_contra fun hnot ↦ hne0 (hzero y hy hnot))]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [Finset.mem_filter] at hy
          exact ih _ (hn ▸ card_sdiff_min_triple_lt hne y) _
            (fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1)
            (sdiff_min_tight_of_tight hne hcard h3 hS12 hy.1 hy.2.1 hy.2.2) rfl
      · rw [dite_eq_right_of_eq_false (eq_false hcard)]
        exact (sumTriplePartitionCount_eq_zero_of_not_dvd hcard).symm
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      simp

/-- Improved recursive counting algorithm combining pruning of `S₁ > S₂`, pruning of
`b₁ + b_{2m} > b_{3m}`, forced triple `{b₁, b_{2m}, b_{3m}}` when `b₁ + b_{2m} = b_{3m}`
(entering the tight-sum search directly without repeating a partner loop), tight-sum switching when
`b₁ + b_{2m+1} > b_{3m}`, and tight-sum switching when `S₁ = S₂`. -/
def countPartitionsImproved (S : Finset ℕ) : ℕ :=
  if hne : S.Nonempty then
    if hcard : S.card = 3 * (S.card / 3) then
      if S.card = 3 then
        if lowerTwoThirdsSum S = upperOneThirdSum S then 1 else 0
      else if upperOneThirdSum S < lowerTwoThirdsSum S then 0
      else
        let m := S.card / 3
        have hm : 0 < m := by
          have : 0 < S.card := Finset.card_pos.mpr hne
          omega
        let b := S.orderEmbOfFin hcard
        let b₁ := b ⟨0, by omega⟩
        let b2m := b ⟨2 * m - 1, by omega⟩
        let b2m1 := b ⟨2 * m, by omega⟩
        let b3m := b ⟨3 * m - 1, by omega⟩
        if b3m < b₁ + b2m then 0
        else if b₁ + b2m = b3m then
          if lowerTwoThirdsSum S = upperOneThirdSum S then
            countPartitionsTight (S \ {b₁, b2m, b3m})
          else 0
        else if b3m < b₁ + b2m1 then
          if lowerTwoThirdsSum S = upperOneThirdSum S then
            countPartitionsTight S
          else 0
        else if lowerTwoThirdsSum S = upperOneThirdSum S then
          countPartitionsTight S
        else
          ∑ y ∈ validMinPartners S hne,
            countPartitionsImproved (S \ {S.min' hne, y, S.min' hne + y})
    else 0
  else 1
termination_by S.card
decreasing_by exact card_sdiff_min_triple_lt hne y

/-- Exactness of `countPartitionsImproved`: for every finite set `S` of positive natural numbers,
`countPartitionsImproved S = sumTriplePartitionCount S`. -/
theorem countPartitionsImproved_eq (S : Finset ℕ) (hpos : ∀ a ∈ S, 0 < a) :
    countPartitionsImproved S = sumTriplePartitionCount S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rw [countPartitionsImproved]
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      by_cases hcard : S.card = 3 * (S.card / 3)
      · rw [dite_eq_left_of_eq_true (eq_true hcard)]
        by_cases h3 : S.card = 3
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
          exact (sumTriplePartitionCount_card_three h3 hpos).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
          by_cases hgt : upperOneThirdSum S < lowerTwoThirdsSum S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
            symm
            rw [sumTriplePartitionCount_def, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro P hP
            have hle := IsSumTriplePartition.lowerTwoThirdsSum_le_upperOneThirdSum
              (mem_sumTriplePartitions.mp hP) hpos
            omega
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
            dsimp only
            set m := S.card / 3
            have hm : 0 < m := by
              have : 0 < S.card := Finset.card_pos.mpr hne
              omega
            let b := S.orderEmbOfFin hcard
            by_cases hb2m_gt : S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ <
                S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard ⟨2 * m - 1, by omega⟩
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb2m_gt h]
              symm
              rw [sumTriplePartitionCount_def, Finset.card_eq_zero,
                Finset.eq_empty_iff_forall_notMem]
              intro P hP
              have hle := IsSumTriplePartition.first_add_twoMul_le_last
                (mem_sumTriplePartitions.mp hP) hcard hm hpos
              omega
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb2m_gt]
              by_cases hb2m_eq :
                  S.orderEmbOfFin hcard ⟨0, by omega⟩ +
                    S.orderEmbOfFin hcard ⟨2 * m - 1, by omega⟩ =
                    S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb2m_eq h]
                set t : Finset ℕ :=
                  {b ⟨0, by omega⟩, b ⟨2 * m - 1, by omega⟩, b ⟨3 * m - 1, by omega⟩}
                have ht_sub : t ⊆ S := by
                  intro u hu
                  simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl <;> exact S.orderEmbOfFin_mem hcard _
                have ht_triple : IsSumTriple t :=
                  (isSumTriple_iff_exists_lt fun a ha ↦ hpos a (ht_sub ha)).mpr
                    ⟨b ⟨0, by omega⟩, b ⟨2 * m - 1, by omega⟩, b ⟨3 * m - 1, by omega⟩,
                      b.strictMono (Fin.mk_lt_mk.mpr (by omega)),
                      b.strictMono (Fin.mk_lt_mk.mpr (by omega)), rfl, hb2m_eq⟩
                by_cases hS12 : lowerTwoThirdsSum S = upperOneThirdSum S
                · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS12 h]
                  have hbij : sumTriplePartitionCount S = sumTriplePartitionCount (S \ t) := by
                    rw [sumTriplePartitionCount_def, sumTriplePartitionCount_def]
                    have hmem_all : ∀ P ∈ sumTriplePartitions S, t ∈ P.parts := fun P hP ↦
                      (IsSumTriplePartition.mem_parts_and_eq_of_first_add_twoMul_eq_last
                        (mem_sumTriplePartitions.mp hP) hcard hm hpos hb2m_eq).1
                    have he1 :
                        (sumTriplePartitions S).card =
                          Fintype.card {P : Finpartition S //
                            IsSumTriplePartition P ∧ t ∈ P.parts} := by
                      rw [← Fintype.card_coe]
                      refine Fintype.card_congr
                        { toFun := fun ⟨P, hP⟩ ↦ ⟨P, mem_sumTriplePartitions.mp hP, hmem_all P hP⟩
                          invFun := fun ⟨P, hP⟩ ↦ ⟨P, mem_sumTriplePartitions.mpr hP.1⟩
                          left_inv := fun _ ↦ rfl
                          right_inv := fun _ ↦ rfl }
                    have he2 :
                        (sumTriplePartitions (S \ t)).card =
                          Fintype.card {Q : Finpartition (S \ t) // IsSumTriplePartition Q} := by
                      rw [← Fintype.card_coe]
                      refine Fintype.card_congr
                        { toFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, mem_sumTriplePartitions.mp hQ⟩
                          invFun := fun ⟨Q, hQ⟩ ↦ ⟨Q, mem_sumTriplePartitions.mpr hQ⟩
                          left_inv := fun _ ↦ rfl
                          right_inv := fun _ ↦ rfl }
                    rw [he1, he2]
                    exact Fintype.card_congr (sumTriplePartitionsWithPartEquiv t ht_sub ht_triple)
                  rw [hbij]
                  by_cases hnon : (sumTriplePartitions (S \ t)).Nonempty
                  · rcases hnon with ⟨Q, hQ⟩
                    have hQ' := mem_sumTriplePartitions.mp hQ
                    let P := (sumTriplePartitionsWithPartEquiv t ht_sub ht_triple).symm ⟨Q, hQ'⟩
                    have hSt_tight :
                        lowerTwoThirdsSum (S \ t) = upperOneThirdSum (S \ t) :=
                      IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_sdiff
                        P.2.1 hcard hpos P.2.2 hS12
                    exact countPartitionsTight_eq (S \ t)
                      (fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1) hSt_tight
                  · rw [Finset.not_nonempty_iff_eq_empty] at hnon
                    have hzero' : sumTriplePartitionCount (S \ t) = 0 := by
                      rw [sumTriplePartitionCount_def, hnon, Finset.card_empty]
                    have hle := countPartitionsTight_le (S \ t)
                      (fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1)
                    omega
                · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS12]
                  symm
                  rw [sumTriplePartitionCount_def, Finset.card_eq_zero,
                    Finset.eq_empty_iff_forall_notMem]
                  intro P hP
                  exact hS12 (IsSumTriplePartition.mem_parts_and_eq_of_first_add_twoMul_eq_last
                    (mem_sumTriplePartitions.mp hP) hcard hm hpos hb2m_eq).2
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb2m_eq]
                by_cases hb2m1_gt : S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ <
                    S.orderEmbOfFin hcard ⟨0, by omega⟩ +
                      S.orderEmbOfFin hcard ⟨2 * m, by omega⟩
                · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb2m1_gt h]
                  by_cases hS12 : lowerTwoThirdsSum S = upperOneThirdSum S
                  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS12 h]
                    exact countPartitionsTight_eq S hpos hS12
                  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS12]
                    symm
                    rw [sumTriplePartitionCount_def, Finset.card_eq_zero,
                      Finset.eq_empty_iff_forall_notMem]
                    intro P hP
                    open IsSumTriplePartition in
                    exact hS12
                      (lowerTwoThirdsSum_eq_upperOneThirdSum_of_first_add_next_gt
                        (mem_sumTriplePartitions.mp hP) hcard hm hpos hb2m1_gt)
                · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb2m1_gt]
                  by_cases hS12 : lowerTwoThirdsSum S = upperOneThirdSum S
                  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS12 h]
                    exact countPartitionsTight_eq S hpos hS12
                  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS12,
                      sumTriplePartitionCount_eq_sum_partners hne hpos]
                    refine Finset.sum_congr rfl fun y _ ↦ ?_
                    exact ih _ (hn ▸ card_sdiff_min_triple_lt hne y) _
                      (fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1) rfl
      · rw [dite_eq_right_of_eq_false (eq_false hcard)]
        exact (sumTriplePartitionCount_eq_zero_of_not_dvd hcard).symm
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      simp

/-- Pure `List ℕ` recursive counter on strictly sorted lists (with fuel) for fast kernel
verification of small exact OEIS A108235 values. -/
private def countSortedList : ℕ → List ℕ → ℕ
  | _, [] => 1
  | 0, _ => 0
  | fuel + 1, b₁ :: rest =>
    (rest.filter (fun y ↦ (b₁ + y) ∈ rest)).foldl
      (fun acc y ↦ acc + countSortedList fuel ((rest.erase y).erase (b₁ + y))) 0

private lemma countSortedList_eq_sum (fuel : ℕ) (b₁ : ℕ) (rest : List ℕ) :
    countSortedList (fuel + 1) (b₁ :: rest) =
      ((rest.filter (fun y ↦ (b₁ + y) ∈ rest)).map
        (fun y ↦ countSortedList fuel ((rest.erase y).erase (b₁ + y)))).sum := by
  simp only [countSortedList]
  generalize rest.filter (fun y ↦ (b₁ + y) ∈ rest) = l
  suffices ∀ (acc : ℕ) (l : List ℕ),
      l.foldl (fun a y ↦ a + countSortedList fuel ((rest.erase y).erase (b₁ + y))) acc =
        acc + (l.map (fun y ↦ countSortedList fuel ((rest.erase y).erase (b₁ + y)))).sum by
    simpa using this 0 l
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma countSortedList_eq_sumTriplePartitionCount :
    ∀ (fuel : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ a ∈ l, 0 < a) → l.length ≤ 3 * fuel →
      countSortedList fuel l = sumTriplePartitionCount l.toFinset
  | fuel, [], _, _, _ => by
    simp [countSortedList]
  | 0, _ :: _, _, _, hlen => by
    simp at hlen
  | fuel + 1, b₁ :: rest, hpair, hpos, hlen => by
    have hlt_rest : ∀ y ∈ rest, b₁ < y := (List.pairwise_cons.mp hpair).1
    have hpair_rest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have hnodup_rest : rest.Nodup := hpair_rest.imp ne_of_lt
    have hb₁_notMem : b₁ ∉ rest := fun h ↦ lt_irrefl b₁ (hlt_rest b₁ h)
    have hne : (b₁ :: rest).toFinset.Nonempty := ⟨b₁, by simp⟩
    have hmin : (b₁ :: rest).toFinset.min' hne = b₁ := by
      apply le_antisymm
      · exact Finset.min'_le _ b₁ (by simp)
      · rw [Finset.le_min'_iff]
        intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at ha
        rcases ha with rfl | harest
        · exact le_rfl
        · exact le_of_lt (hlt_rest a harest)
    have hpos' : ∀ a ∈ (b₁ :: rest).toFinset, 0 < a := fun a ha ↦
      hpos a (List.mem_toFinset.mp ha)
    rw [countSortedList_eq_sum, sumTriplePartitionCount_eq_sum_partners hne hpos']
    have hfilt_nodup : (rest.filter (fun y ↦ decide (b₁ + y ∈ rest))).Nodup :=
      hnodup_rest.filter _
    have hpartners : validMinPartners (b₁ :: rest).toFinset hne =
        (rest.filter (fun y ↦ decide (b₁ + y ∈ rest))).toFinset := by
      ext y
      rw [mem_validMinPartners, hmin]
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨rfl | hy, hby, hsum | hsum⟩
        · exact absurd hby (lt_irrefl _)
        · exact absurd hby (lt_irrefl _)
        · have := hpos b₁ (by simp); omega
        · exact ⟨hy, hsum⟩
      · rintro ⟨hy, hsum⟩
        exact ⟨Or.inr hy, hlt_rest y hy, Or.inr hsum⟩
    rw [hpartners, ← List.sum_toFinset _ hfilt_nodup]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    rcases hy with ⟨hy_rest, hsum_rest⟩
    have hpair1 : (rest.erase y).Pairwise (· < ·) := hpair_rest.sublist (List.erase_sublist)
    have hpair2 : ((rest.erase y).erase (b₁ + y)).Pairwise (· < ·) :=
      hpair1.sublist (List.erase_sublist)
    have hpos2 : ∀ a ∈ (rest.erase y).erase (b₁ + y), 0 < a := fun a ha ↦
      hpos a (List.mem_cons_of_mem b₁ (List.mem_of_mem_erase (List.mem_of_mem_erase ha)))
    have hsum_in_erase : b₁ + y ∈ rest.erase y := by
      rw [List.mem_erase_of_ne]
      · exact hsum_rest
      · have := hpos b₁ (by simp); omega
    have hlen2 : ((rest.erase y).erase (b₁ + y)).length ≤ 3 * fuel := by
      rw [List.length_erase_of_mem hsum_in_erase, List.length_erase_of_mem hy_rest]
      simp only [List.length_cons] at hlen
      have hlen_rest : 2 ≤ rest.length := by
        have h1 : 1 ≤ (rest.erase y).length := List.length_pos_of_mem hsum_in_erase
        rw [List.length_erase_of_mem hy_rest] at h1
        omega
      omega
    rw [countSortedList_eq_sumTriplePartitionCount fuel _ hpair2 hpos2 hlen2, hmin]
    congr 1
    ext a
    simp only [List.mem_toFinset, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    have hnodup1 : (rest.erase y).Nodup := hpair1.imp ne_of_lt
    rw [hnodup1.mem_erase_iff, hnodup_rest.mem_erase_iff]
    constructor
    · rintro ⟨ha1, ha2, harest⟩
      exact ⟨Or.inr harest, fun h ↦ hb₁_notMem (h ▸ harest), ha2, ha1⟩
    · rintro ⟨rfl | harest, hne1, hne2, hne3⟩
      · exact absurd rfl hne1
      · exact ⟨hne3, hne2, harest⟩

/-- Exact OEIS A108235 value for `n = 1`: `a₁ = 1` (the unique partition `{{1, 2, 3}}`). -/
theorem sumTriplePartitionCount_Icc_one :
    sumTriplePartitionCount (Finset.Icc 1 (3 * 1)) = 1 := by
  have hEq : ([1, 2, 3] : List ℕ).toFinset = Finset.Icc 1 (3 * 1) := by decide
  rw [← hEq, ← countSortedList_eq_sumTriplePartitionCount 1 [1, 2, 3] (by decide) (by decide)
    (by decide)]
  decide

/-- Exact OEIS A108235 value for `n = 2`: `a₂ = 0` (by the mod-4 obstruction). -/
theorem sumTriplePartitionCount_Icc_two :
    sumTriplePartitionCount (Finset.Icc 1 (3 * 2)) = 0 := by
  rw [sumTriplePartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hmod := IsSumTriplePartition.mod_four_eq_zero_or_one_Icc (mem_sumTriplePartitions.mp hP)
  omega

/-- Exact OEIS A108235 value for `n = 3`: `a₃ = 0` (by the mod-4 obstruction). -/
theorem sumTriplePartitionCount_Icc_three :
    sumTriplePartitionCount (Finset.Icc 1 (3 * 3)) = 0 := by
  rw [sumTriplePartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hmod := IsSumTriplePartition.mod_four_eq_zero_or_one_Icc (mem_sumTriplePartitions.mp hP)
  omega

/-- Exact OEIS A108235 value for `n = 4`: `a₄ = 8`. -/
theorem sumTriplePartitionCount_Icc_four :
    sumTriplePartitionCount (Finset.Icc 1 (3 * 4)) = 8 := by
  have hEq : (List.range' 1 12).toFinset = Finset.Icc 1 (3 * 4) := by decide
  rw [← hEq, ← countSortedList_eq_sumTriplePartitionCount 4 (List.range' 1 12)
    (by decide) (by decide) (by decide)]
  decide

/-- Exact OEIS A108235 value for `n = 5`: `a₅ = 21`. -/
theorem sumTriplePartitionCount_Icc_five :
    sumTriplePartitionCount (Finset.Icc 1 (3 * 5)) = 21 := by
  have hEq : (List.range' 1 15).toFinset = Finset.Icc 1 (3 * 5) := by decide
  rw [← hEq, ← countSortedList_eq_sumTriplePartitionCount 5 (List.range' 1 15)
    (by decide) (by decide) (by decide)]
  decide

end

end Algorithms

end Papers.arxiv_2307_00303
