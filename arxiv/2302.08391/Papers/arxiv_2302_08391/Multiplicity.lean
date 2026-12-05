module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah E. Burson, Hayan Nam, Simone
   Sisneros-Thiry, "On integer partitions corresponding to numerical semigroups",
   arXiv:2302.08391, https://arxiv.org/abs/2302.08391. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08391.MultiplicityAlmostHalf
public import Papers.arxiv_2302_08391.MultiplicityCore

/-!
# Multiplicity Enumeration of Numerical Semigroup Partitions

This module re-exports `MultiplicityCore` and `MultiplicityAlmostHalf` and establishes the
sharp boundary multiplicity recurrences at `3 * j + 2` (`j + 1`) and `3 * j` (`j`) for `4 ≤ j` in
standard Lean axioms.

## Main declarations

- Re-exported from `MultiplicityCore`: `pm_le_pBar`, `pm_eq_pBar`, `pm_equiv_pmDist`,
  `pm_eq_pmDist`.
- Re-exported from `MultiplicityAlmostHalf`: `pm_two_mul`, `pm_two_mul_sub_one`,
  `pm_two_mul_sub_two`, `pm_two_mul_sub_three`, `pm_recurrence_add`, `pm_recurrence`,
  `aCount_succ_eq_add`, `aCount_succ_sub_aCount`.
- `Papers.arxiv_2302_08391.pm_three_mul_add_two_recurrence`,
  `Papers.arxiv_2302_08391.pm_three_mul_recurrence`:
  boundary recurrences at `3 * j + 2` (`j + 1`) and `3 * j` (`j`) for `4 ≤ j`.

## Source correspondence

- `main.tex` (`sec:multiplicity`):
  all propositions, theorems, lemmas, and corollaries of the multiplicity section across
  `MultiplicityCore`, `MultiplicityAlmostHalf`, and `Multiplicity`.

## Formalization Notes

- In `arXiv:2302.08391v1`, the fourth identity `PM (2 * n - 3) (n - 3) = aCount (n + 1) - 5`
  requires `7 ≤ n` rather than `5 ≤ n`: at `n = 5`, `PM 7 2 = 0` while `(aCount 6 : ℤ) - 5 = -2`,
  and at `n = 6`, `PM 9 3 = 1` while `aCount 7 - 5 = 0` in `ℕ` (or `(aCount 7 : ℤ) - 5 = -2`).
- The bijection `PMSet n j ≃ PMDistSet (n + 2) (j + 1)` requires `j + 1 ≤ n` in addition to
  `0 < j` and `n ≤ 3 * j` (at `n = j = 1`, `PM 1 1 = 0 ≠ 1 = PMDist 3 2`; at `n = j ≥ 2`,
  `PM j j = 0 ≠ 1 = PMDist (j + 2) (j + 1)`).
-/

@[expose] public section

namespace Papers.arxiv_2302_08391

/-! ### Boundary recurrences for `n = 2j + 1` and `n = 2j` -/

private def exc14 (j s : ℕ) (hs : 2 ≤ s ∧ s ≤ j + 1) : (2 * j + 2).Partition :=
  ofList (s :: s :: List.replicate (j + 1 - s) 2)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega)
    (by simp; omega)

private theorem exc14_parts (j s : ℕ) (hs : 2 ≤ s ∧ s ≤ j + 1) :
    (exc14 j s hs).parts =
      ((s :: s :: List.replicate (j + 1 - s) 2 : List ℕ) : Multiset ℕ) := by
  rw [exc14, ofList_parts]

private theorem exc14_largestPart (j s : ℕ) (hs : 2 ≤ s ∧ s ≤ j + 1) :
    (exc14 j s hs).largestPart = s := by
  refine largestPart_ofList_cons _ _ fun x hx ↦ ?_
  simp only [List.mem_cons, List.mem_replicate] at hx
  rcases hx with rfl | ⟨_, rfl⟩ <;> omega

private theorem exc14_mem_setABar (j s : ℕ) (hs : 2 ≤ s ∧ s ≤ j + 1) :
    exc14 j s hs ∈ setABar (2 * j + 2) ∧ frob (exc14 j s hs) = j + 2 := by
  have h1 : 1 ∉ (exc14 j s hs).parts := by
    rw [exc14_parts]
    simp only [Multiset.mem_coe, List.mem_cons, List.mem_replicate]
    rintro (h | h | ⟨_, h⟩) <;> omega
  have hcard : (exc14 j s hs).parts.card = j + 3 - s := by
    rw [exc14_parts, Multiset.coe_card]; simp; omega
  have hcnt : 2 ≤ (exc14 j s hs).parts.count (exc14 j s hs).largestPart := by
    rw [exc14_largestPart, exc14_parts, Multiset.coe_count, List.count_cons_self,
      List.count_cons_self]
    omega
  have hf : frob (exc14 j s hs) = j + 2 := by
    rw [frob_eq_largestPart_add_card_sub_one (by omega), exc14_largestPart, hcard]; omega
  exact ⟨mem_setABar.mpr ⟨by omega, h1, hcnt⟩, hf⟩

/-- For `4 ≤ j`, `PM (3 * j + 2) (j + 1) - PM (3 * j) j = aBarCount (2 * j + 2) - j`. -/
theorem pm_three_mul_add_two_recurrence {j : ℕ} (hj : 4 ≤ j) :
    PM (3 * j + 2) (j + 1) - PM (3 * j) j = aBarCount (2 * j + 2) - j := by
  classical
  have h1 := card_PMSet_eq_PMDist_add_filter_eq (n := 3 * j + 2) (m := j + 1) (by omega)
  have h2 : PM (3 * j) j = PMDist (3 * j + 2) (j + 1) :=
    pm_eq_pmDist (n := 3 * j) (j := j) (by omega) (by omega) le_rfl
  rw [h1, ← h2, Nat.add_sub_cancel_left]
  set excSet : Finset (2 * j + 2).Partition :=
    (setABar (2 * j + 2)).filter fun q ↦ frob q = j + 2
  have hsub : excSet ⊆ setABar (2 * j + 2) := Finset.filter_subset _ _
  have hexc_card : excSet.card = j := by
    calc
      excSet.card = (Finset.Icc 2 (j + 1)).card := by
        refine (Finset.card_bij
          (fun s hs ↦ exc14 j s (by simp only [Finset.mem_Icc] at hs; exact hs))
          (fun s hs ↦ by
            simp only [excSet, Finset.mem_filter]
            exact exc14_mem_setABar j s (by simp only [Finset.mem_Icc] at hs; exact hs))
          (fun s₁ _ s₂ _ heq ↦ by
            have h := congrArg Nat.Partition.largestPart heq
            rwa [exc14_largestPart, exc14_largestPart] at h)
          (fun q hq ↦ ?_)).symm
        simp only [excSet, Finset.mem_filter, mem_setABar] at hq
        rcases hq with ⟨⟨hcard, h1, hlp⟩, hfrob⟩
        set s := q.largestPart
        have hs2 : 2 ≤ s := by
          have hmem := Nat.Partition.largestPart_mem_parts (by omega : 0 < 2 * j + 2) q
          have := q.parts_pos hmem
          have hne : s ≠ 1 := fun h ↦ h1 (by rw [← h]; exact hmem); omega
        have hbound := sum_two_mul_largestPart_add_two_mul_card_sub_two_le q h1 hlp
        rw [frob_eq_largestPart_add_card_sub_one (by omega)] at hfrob
        have hs_le : s ≤ j + 1 := by omega
        have hcard_eq : q.parts.card = j + 3 - s := by omega
        refine ⟨s, Finset.mem_Icc.mpr ⟨hs2, hs_le⟩, ?_⟩
        apply Nat.Partition.ext
        rw [exc14_parts]
        have hrep : Multiset.replicate 2 s ≤ q.parts := Multiset.le_count_iff_replicate_le.mp hlp
        set t := q.parts - Multiset.replicate 2 s
        have ht_def : t = q.parts - Multiset.replicate 2 s := rfl
        have ht_sum : t.sum = 2 * (j + 1 - s) := by
          have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
          rw [← ht_def, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum] at hs
          omega
        have ht_card : t.card = j + 1 - s := by
          have hc := congrArg Multiset.card (Multiset.sub_add_cancel hrep)
          rw [← ht_def, Multiset.card_add, Multiset.card_replicate] at hc
          omega
        have ht_eq2 : ∀ x ∈ t, x = 2 := by
          intro x hx
          have hmem := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
          have := q.parts_pos hmem; have hne : x ≠ 1 := fun h ↦ h1 (by rw [← h]; exact hmem)
          by_contra! hxne
          have hx3 : 3 ≤ x := by omega
          have hsub_sum := congrArg Multiset.sum (Multiset.cons_erase hx)
          rw [Multiset.sum_cons] at hsub_sum
          have hge2 : ∀ y ∈ t.erase x, 2 ≤ y := fun y hy ↦ by
            have hm := Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_of_mem_erase hy)
            have := q.parts_pos hm; have hy1 : y ≠ 1 := fun h ↦ h1 (by rw [← h]; exact hm); omega
          have hle := Multiset.card_nsmul_le_sum hge2
          have hce := congrArg Multiset.card (Multiset.cons_erase hx)
          rw [Multiset.card_cons] at hce
          rw [smul_eq_mul, mul_comm] at hle
          omega
        have ht_rep : t = Multiset.replicate (j + 1 - s) 2 :=
          ht_card ▸ Multiset.eq_replicate_card.mpr ht_eq2
        have hsub_t : t + Multiset.replicate 2 s = q.parts := Multiset.sub_add_cancel hrep
        rw [← hsub_t, ht_rep]
        ext a
        simp only [Multiset.count_add, Multiset.coe_count, List.count_cons,
          Multiset.count_replicate, List.count_replicate, beq_iff_eq]
        split_ifs <;> omega
      _ = j := by simp
  have hbij : ((PMSet (3 * j + 2) (j + 1)).filter fun p ↦
      (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1).card =
      (setABar (2 * j + 2) \ excSet).card := by
    refine Finset.card_bij
      (fun p hp ↦ removeOnes (by omega : 3 * j + 2 - (j + 1 - 1) = 2 * j + 2) p (by
        rw [Finset.mem_filter, mem_PMSet] at hp
        have := mult_def p; omega))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · rw [Finset.mem_filter, mem_PMSet] at hp
      rcases hp with ⟨⟨hp_ns, hmult⟩, hrow_eq⟩
      have hcnt : p.parts.count 1 = j := by have := mult_def p; omega
      set q := removeOnes (by omega : 3 * j + 2 - (j + 1 - 1) = 2 * j + 2) p hcnt.ge
      have hq1 : 1 ∉ q.parts := removeOnes_notMem_one _ hcnt
      have hp_eq : p = addOnes (by omega : 2 * j + 2 + (j + 1 - 1) = 3 * j + 2) q := by
        apply Nat.Partition.ext; rw [addOnes_parts, removeOnes_parts]
        exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hcnt.ge)).symm
      have hp_card : 2 ≤ p.parts.card := by
        have hmem := Nat.Partition.largestPart_mem_parts (by omega : 0 < 2 * j + 2) q
        have hge2 : 2 ≤ q.largestPart := by
          have := q.parts_pos hmem
          have hne : q.largestPart ≠ 1 := fun h ↦ hq1 (by rw [h] at hmem; exact hmem); omega
        have hpL : 2 ≤ p.largestPart := by
          rw [hp_eq, largestPart_addOnes _ (by omega) hq1]; exact hge2
        by_contra! hlt_c
        have hrow1_0 : (YoungDiagram.ofPartition p).rowLen 1 = 0 :=
          YoungDiagram.rowLen_eq_zero_of_colLen_le
            (by rw [YoungDiagram.colLen_zero_ofPartition]; omega)
        rw [hrow1_0, ← Nat.Partition.largestPart_eq_rowLen_zero] at hrow_eq
        omega
      have hcntL_p : 2 ≤ p.parts.count p.largestPart :=
        (rowLen_zero_eq_rowLen_one_iff hp_card).mp hrow_eq
      have hcntL_q : 2 ≤ q.parts.count q.largestPart := by
        rwa [hp_eq, count_largestPart_addOnes _ (by omega) hq1] at hcntL_p
      have hqA : q ∈ setABar (2 * j + 2) :=
        mem_setABar.mpr ⟨hcntL_q.trans (Multiset.count_le_card _ _), hq1, hcntL_q⟩
      refine Finset.mem_sdiff.mpr ⟨hqA, fun h ↦ ?_⟩
      simp only [excSet, Finset.mem_filter] at h
      have hfrob : frob p = 2 * (j + 1) := by
        rw [hp_eq, frob_addOnes _ (by omega) hq1, h.2]; omega
      exact not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega) hmult hfrob hp_ns
    · exact removeOnes_inj heq
    · rw [Finset.mem_sdiff, Finset.mem_filter, mem_setABar] at hq
      rcases hq with ⟨⟨hq_card, hq1, hq_lp⟩, hnot⟩
      have hbound := sum_two_mul_largestPart_add_two_mul_card_sub_two_le q hq1 hq_lp
      have hf_eq := frob_eq_largestPart_add_card_sub_one (by omega : 0 < 2 * j + 2) q
      have hf_lt : frob q < j + 2 := by
        have hne : frob q ≠ j + 2 := fun h ↦ hnot ⟨⟨hq_card, hq1, hq_lp⟩, h⟩
        omega
      let p := addOnes (by omega : 2 * j + 2 + (j + 1 - 1) = 3 * j + 2) q
      have hp_mult : mult p = j + 1 := mult_addOnes (by omega) _ hq1
      have hp_ns : IsNumSemigroupPartition p := by
        refine isNumSemigroupPartition_of_frob_lt_two_mul_mult ?_
        rw [frob_addOnes _ (by omega) hq1, hp_mult]; omega
      have hp_card : 2 ≤ p.parts.card := by rw [addOnes_parts, Multiset.card_add]; omega
      have hp_lp : 2 ≤ p.parts.count p.largestPart := by
        rwa [count_largestPart_addOnes _ (by omega) hq1]
      have hp_row : (YoungDiagram.ofPartition p).rowLen 0 =
          (YoungDiagram.ofPartition p).rowLen 1 :=
        (rowLen_zero_eq_rowLen_one_iff hp_card).mpr hp_lp
      refine ⟨p, Finset.mem_filter.mpr ⟨mem_PMSet.mpr ⟨hp_ns, hp_mult⟩, hp_row⟩, ?_⟩
      apply Nat.Partition.ext
      rw [removeOnes_parts, addOnes_parts, add_tsub_cancel_right]
  rw [hbij, aBarCount_def, ← Finset.card_sdiff_add_card_eq_card hsub, hexc_card]
  exact (Nat.add_sub_cancel _ _).symm

private def castPart {m n : ℕ} (h : m = n) (p : m.Partition) : n.Partition where
  parts := p.parts
  parts_pos := p.parts_pos
  parts_sum := h ▸ p.parts_sum

private theorem castPart_parts {m n : ℕ} (h : m = n) (p : m.Partition) :
    (castPart h p).parts = p.parts := rfl

private theorem castPart_largestPart {m n : ℕ} (h : m = n) (p : m.Partition) :
    (castPart h p).largestPart = p.largestPart := by subst h; rfl

private theorem castPart_mult {m n : ℕ} (h : m = n) (p : m.Partition) :
    mult (castPart h p) = mult p := by subst h; rfl

private theorem castPart_frob {m n : ℕ} (h : m = n) (p : m.Partition) :
    frob (castPart h p) = frob p := by subst h; rfl

private theorem castPart_betaSet {m n : ℕ} (h : m = n) (p : m.Partition) :
    (castPart h p).betaSet = p.betaSet := by subst h; rfl

private theorem castPart_isNS {m n : ℕ} (h : m = n) (p : m.Partition) :
    IsNumSemigroupPartition (castPart h p) ↔ IsNumSemigroupPartition p := by subst h; rfl

private theorem castPart_rowLen {m n : ℕ} (h : m = n) (p : m.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition (castPart h p)).rowLen i =
      (YoungDiagram.ofPartition p).rowLen i := by subst h; rfl

private def exc15Front (j s : ℕ) (hs : 3 ≤ s ∧ s ≤ j) : (2 * j + 1).Partition :=
  ofList (s :: (s - 1) :: List.replicate (j + 1 - s) 2)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega)
    (by simp; omega)

private def exc15 (j s : ℕ) (hs : 3 ≤ s ∧ s ≤ j) : (3 * j).Partition :=
  addOnes (by omega : 2 * j + 1 + (j - 1) = 3 * j) (exc15Front j s hs)

private theorem exc15Front_parts (j s : ℕ) (hs : 3 ≤ s ∧ s ≤ j) :
    (exc15Front j s hs).parts =
      ((s :: (s - 1) :: List.replicate (j + 1 - s) 2 : List ℕ) : Multiset ℕ) := by
  rw [exc15Front, ofList_parts]

private theorem exc15_parts (j s : ℕ) (hs : 3 ≤ s ∧ s ≤ j) :
    (exc15 j s hs).parts =
      ((s :: (s - 1) :: List.replicate (j + 1 - s) 2 : List ℕ) : Multiset ℕ) +
        Multiset.replicate (j - 1) 1 := by
  rw [exc15, addOnes_parts, exc15Front_parts]

private theorem exc15_largestPart (j s : ℕ) (hs : 3 ≤ s ∧ s ≤ j) :
    (exc15 j s hs).largestPart = s := by
  have h1 : 1 ∉ (exc15Front j s hs).parts := by
    rw [exc15Front_parts]; simp only [Multiset.mem_coe, List.mem_cons, List.mem_replicate]
    rintro (h | h | ⟨_, h⟩) <;> omega
  rw [exc15, largestPart_addOnes _ (by omega) h1]
  refine largestPart_ofList_cons _ _ fun x hx ↦ ?_
  simp only [List.mem_cons, List.mem_replicate] at hx
  rcases hx with rfl | ⟨_, rfl⟩ <;> omega

private theorem exc15_card (j s : ℕ) (hs : 3 ≤ s ∧ s ≤ j) :
    (exc15 j s hs).parts.card = 2 * j + 2 - s := by
  rw [exc15_parts, Multiset.card_add, Multiset.coe_card, Multiset.card_replicate]
  simp; omega

private theorem exc15_rowLen_zero_and_one (j s : ℕ) (hs : 3 ≤ s ∧ s ≤ j) :
    (YoungDiagram.ofPartition (exc15 j s hs)).rowLen 0 = s ∧
      (YoungDiagram.ofPartition (exc15 j s hs)).rowLen 1 = s - 1 := by
  have hpair : ((s :: (s - 1) :: List.replicate (j + 1 - s) 2) ++
      List.replicate (j - 1) 1).Pairwise (· ≥ ·) := by
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
        List.pairwise_replicate.mpr (Or.inr le_rfl)⟩⟩
      · simp only [List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩ <;> omega
      · simp only [List.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; omega
    · intro x hx y hy
      simp only [List.mem_cons, List.mem_replicate] at hx hy
      rcases hy with ⟨_, rfl⟩
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega
  have hparts_coe : (exc15 j s hs).parts =
      (((s :: (s - 1) :: List.replicate (j + 1 - s) 2) ++
        List.replicate (j - 1) 1 : List ℕ) : Multiset ℕ) := by
    rw [exc15_parts]
    conv_lhs => rw [← Multiset.coe_replicate, Multiset.coe_add]
  have hsort := hparts_coe ▸ coe_sort_ge_of_pairwise hpair
  refine ⟨?_, ?_⟩
  · rw [YoungDiagram.rowLen_ofPartition, hsort]; rfl
  · rw [YoungDiagram.rowLen_ofPartition, hsort]; rfl

private theorem exc15_mem_PMSet (j s : ℕ) (hj : 4 ≤ j) (hs : 3 ≤ s ∧ s ≤ j) :
    exc15 j s hs ∈ PMSet (3 * j) j := by
  set p := exc15 j s hs
  set front := s :: (s - 1) :: List.replicate (j + 1 - s) 2
  have hfront_pair : front.Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_replicate.mpr (Or.inr le_rfl)⟩⟩
    · simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega
    · simp only [List.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; omega
  have hfront_ge2 : ∀ x ∈ front, 2 ≤ x := fun x hx ↦ by
    simp only [front, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega
  have hbeta := mem_betaSet_front_replicate_ones_iff (exc15_parts j s hs) hfront_pair hfront_ge2
  have hmult : mult p = j := by
    rw [mult_def, exc15_parts, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.coe_count, List.count_eq_zero.mpr (fun h ↦ by have := hfront_ge2 1 h; omega)]
    omega
  refine mem_PMSet.mpr ⟨?_, hmult⟩
  rw [isNumSemigroupPartition_iff_ge_mult]
  intro x hx y hy _ _
  rw [hmult] at hx hy
  rw [mem_numSet_iff, hbeta]
  have hlen : front.length = j + 3 - s := by simp [front]; omega
  rintro (⟨k, hk, heq⟩ | ⟨_, hle⟩)
  · rw [hlen] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [front, List.getD_cons_zero, hlen] at heq
      have hsum : x + y = 2 * j + 1 := by omega
      have hj1 : j + 1 ∈ p.betaSet := by
        rw [hbeta]
        refine Or.inl ⟨j + 2 - s, by rw [hlen]; omega, ?_⟩
        have hget : front.getD (j + 2 - s) 0 = 2 := by
          obtain ⟨d, hd⟩ : ∃ d, j + 2 - s = d + 2 := ⟨j - s, by omega⟩
          rw [hd]
          simp only [front, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
        rw [hget, hlen]; omega
      have hne_x : x ≠ j + 1 := fun h ↦ by rw [← h] at hj1; contradiction
      have hne_y : y ≠ j + 1 := fun h ↦ by rw [← h] at hj1; contradiction
      omega
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [front, List.getD_cons_succ, List.getD_cons_zero, hlen] at heq; omega
      · have hget : front.getD k 0 = 2 := by
          obtain ⟨d, hd⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
          rw [hd]
          simp only [front, List.getD_cons_succ]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
        rw [hget, hlen] at heq; omega
  · omega

private def abar15Exc (j s : ℕ) (hs : 4 ≤ s ∧ s ≤ j) : (2 * j + 1).Partition :=
  ofList ((s - 1) :: (s - 1) :: 3 :: List.replicate (j - s) 2)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | rfl | ⟨_, rfl⟩ <;> omega)
    (by simp; omega)

private theorem abar15Exc_parts (j s : ℕ) (hs : 4 ≤ s ∧ s ≤ j) :
    (abar15Exc j s hs).parts =
      (((s - 1) :: (s - 1) :: 3 :: List.replicate (j - s) 2 : List ℕ) : Multiset ℕ) := by
  rw [abar15Exc, ofList_parts]

private theorem abar15Exc_largestPart (j s : ℕ) (hs : 4 ≤ s ∧ s ≤ j) :
    (abar15Exc j s hs).largestPart = s - 1 := by
  refine largestPart_ofList_cons _ _ fun x hx ↦ ?_
  simp only [List.mem_cons, List.mem_replicate] at hx
  rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega

private theorem abar15Exc_mem_setABar (j s : ℕ) (hs : 4 ≤ s ∧ s ≤ j) :
    abar15Exc j s hs ∈ setABar (2 * j + 1) ∧ frob (abar15Exc j s hs) = j + 1 := by
  have h1 : 1 ∉ (abar15Exc j s hs).parts := by
    rw [abar15Exc_parts]; simp only [Multiset.mem_coe, List.mem_cons, List.mem_replicate]
    rintro (h | h | h | ⟨_, h⟩) <;> omega
  have hcard : (abar15Exc j s hs).parts.card = j + 3 - s := by
    rw [abar15Exc_parts, Multiset.coe_card]; simp; omega
  have hcnt : 2 ≤ (abar15Exc j s hs).parts.count (abar15Exc j s hs).largestPart := by
    rw [abar15Exc_largestPart, abar15Exc_parts, Multiset.coe_count, List.count_cons_self,
      List.count_cons_self]
    omega
  have hf : frob (abar15Exc j s hs) = j + 1 := by
    rw [frob_eq_largestPart_add_card_sub_one (by omega), abar15Exc_largestPart, hcard]; omega
  exact ⟨mem_setABar.mpr ⟨by omega, h1, hcnt⟩, hf⟩

private theorem lower15_mem_PMSet {j : ℕ} (hj : 4 ≤ j) (h3j : 3 * j - 2 + 2 = 3 * j)
    {p : (3 * j).Partition} (hp_ns : IsNumSemigroupPartition p) (hp_mult : mult p = j)
    (hp_ne0 : p ≠ exc15 j 3 ⟨le_rfl, by omega⟩)
    (hnot_exc : ∀ s (hs : 4 ≤ s ∧ s ≤ j), p ≠ exc15 j s ⟨by omega, hs.2⟩)
    (hp1 : 1 ∈ p.parts) (hpL : 3 ≤ p.largestPart)
    (hp_uniq : p.parts.count p.largestPart = 1) :
    lowerLargestAndDropOne (castPart h3j.symm p)
        (by rw [castPart_parts]; exact hp1)
        (by rw [castPart_largestPart]; exact hpL) ∈
      PMSet (3 * j - 2) (j - 1) := by
  set p' := castPart h3j.symm p
  have hp'_ns : IsNumSemigroupPartition p' := (castPart_isNS h3j.symm p).mpr hp_ns
  have hp'_mult : mult p' = j := (castPart_mult h3j.symm p).trans hp_mult
  have hp'_1 : 1 ∈ p'.parts := hp1
  have hp'_L : 3 ≤ p'.largestPart := by rw [castPart_largestPart]; exact hpL
  have hp'_uniq : p'.parts.count p'.largestPart = 1 := by
    rw [castPart_parts, castPart_largestPart]; exact hp_uniq
  set μ := lowerLargestAndDropOne p' hp'_1 hp'_L
  have hμ_mult : mult μ = j - 1 := by
    rw [mult_def, lowerLargestAndDropOne_count_one p' hp'_1 hp'_L]
    have := mult_def p'; omega
  refine mem_PMSet.mpr ⟨?_, hμ_mult⟩
  have hp'_eq : p' = bumpLargestAndAddOne (by omega : 0 < 3 * j - 2) μ := by
    apply Nat.Partition.ext
    exact (bump_lower_parts (by omega) p' hp'_1 hp'_L hp'_uniq).symm
  rcases lt_or_ge (frob p') (2 * j) with hf_lt | hf_ge
  · refine isNumSemigroupPartition_of_frob_lt_two_mul_mult ?_
    have hfb : frob p' = frob μ + 2 := by
      rw [hp'_eq]; exact bumpLargestAndAddOne_frob (by omega) μ
    rw [hμ_mult]; omega
  · have hnot_2j : frob p' ≠ 2 * j := fun heq ↦
      not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega) hp'_mult heq hp'_ns
    have hf_ge1 : 2 * j + 1 ≤ frob p' := by omega
    have hnot_2j1 : 2 * j - 1 ∉ p'.betaSet := by
      intro hmem
      have hf_le := mem_betaSet_lt_frob_le p' hmem (by omega)
      rw [hp'_mult] at hf_le
      have hf_eq : frob p' = 2 * j + 1 := by omega
      rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff] at hmem
      rcases hmem with ⟨i, hi, hi_eq⟩
      have hi0 : 1 ≤ i := by
        by_contra! h0
        have hi0' : i = 0 := by omega
        subst hi0'
        rw [YoungDiagram.firstColHook_apply, ← frob_of_pos (by omega) p'] at hi_eq
        omega
      have hchar := firstColHook_lt_frob_eq_iff p' hi0 hi
        (by rw [hi_eq, hf_eq, hp'_mult]; omega)
      rcases hchar with ⟨_, hrow1_gt, hrow_all2⟩
      set d := YoungDiagram.ofPartition p'
      have hcol0 : d.colLen 0 = p'.parts.card := YoungDiagram.colLen_zero_ofPartition p'
      have hcol1_ge2 : 2 ≤ d.colLen 1 :=
        (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hrow1_gt))
      have hcard_eq := card_eq_frob_add_sum_rowLen_sub_one p' (by change 1 ≤ d.colLen 1; omega)
      change 3 * j - 2 + 2 = frob p' +
        ∑ r ∈ Finset.Ico 1 (d.colLen 1), (d.rowLen r - 1) at hcard_eq
      have hsplit_sum : ∑ r ∈ Finset.Ico 1 (d.colLen 1), (d.rowLen r - 1) =
          (d.rowLen 1 - 1) + ∑ r ∈ Finset.Ico 2 (d.colLen 1), (d.rowLen r - 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hcol1_ge2]
      have htail_sum : ∑ r ∈ Finset.Ico 2 (d.colLen 1), (d.rowLen r - 1) =
          d.colLen 1 - 2 := by
        have hcon : ∑ r ∈ Finset.Ico 2 (d.colLen 1), (d.rowLen r - 1) =
            ∑ _ ∈ Finset.Ico 2 (d.colLen 1), 1 :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [Finset.mem_Ico] at hr
            rw [hrow_all2 r hr.1 hr.2]
        rw [hcon, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      rw [hsplit_sum, htail_sum, hf_eq] at hcard_eq
      have hrow1_eq : d.rowLen 1 + d.colLen 1 = j + 2 := by omega
      have hcnt_col := colLen_one_add_count_one p'
      change d.colLen 1 + p'.parts.count 1 = p'.parts.card at hcnt_col
      have hcnt1' : p'.parts.count 1 = j - 1 := by have := mult_def p'; omega
      have hf_p' := frob_eq_rowLen_zero_add_card_sub_one (by omega) p'
      change frob p' = d.rowLen 0 + p'.parts.card - 1 at hf_p'
      have hrow0_eq : d.rowLen 0 + d.colLen 1 = j + 3 := by omega
      have hrow1_sub : d.rowLen 1 = d.rowLen 0 - 1 := by omega
      have hcol_ge3 : 3 ≤ d.colLen 1 := by
        by_contra! hlt_c
        have hc2 : d.colLen 1 = 2 := by omega
        have h0j1 : d.rowLen 0 = j + 1 := by omega
        have h1j : d.rowLen 1 = j := by omega
        have hj_mem : j ∈ numSet p' := by
          rw [mem_numSet_iff, Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]
          rintro ⟨r, hr, hr_eq⟩
          change r < d.colLen 0 at hr
          change d.firstColHook r = j at hr_eq
          rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | hr2
          · rw [YoungDiagram.firstColHook_apply, ← frob_of_pos (by omega) p'] at hr_eq; omega
          · rw [YoungDiagram.firstColHook_eq_rowLen_add hr, hcol0] at hr_eq
            change d.rowLen 1 + (p'.parts.card - 1 - 1) = j at hr_eq
            omega
          · have hpos_r := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr)
            have hle_r : ¬ 1 < d.rowLen r := by
              rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega
            rw [YoungDiagram.firstColHook_eq_rowLen_add hr, hcol0] at hr_eq
            change d.rowLen r + (p'.parts.card - 1 - r) = j at hr_eq
            omega
        have hj1_mem : j + 1 ∈ numSet p' := by
          rw [mem_numSet_iff, Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]
          rintro ⟨r, hr, hr_eq⟩
          change r < d.colLen 0 at hr
          change d.firstColHook r = j + 1 at hr_eq
          rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | hr2
          · rw [YoungDiagram.firstColHook_apply, ← frob_of_pos (by omega) p'] at hr_eq; omega
          · rw [YoungDiagram.firstColHook_eq_rowLen_add hr, hcol0] at hr_eq
            change d.rowLen 1 + (p'.parts.card - 1 - 1) = j + 1 at hr_eq
            omega
          · have hpos_r := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr)
            have hle_r : ¬ 1 < d.rowLen r := by
              rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega
            rw [YoungDiagram.firstColHook_eq_rowLen_add hr, hcol0] at hr_eq
            change d.rowLen r + (p'.parts.card - 1 - r) = j + 1 at hr_eq
            omega
        have hbad := hp'_ns j hj_mem (j + 1) hj1_mem
        rw [mem_numSet_iff, show j + (j + 1) = frob p' by omega] at hbad
        exact hbad (frob_mem_betaSet (by omega) p')
      set s := d.rowLen 0
      have hs_bounds : 3 ≤ s ∧ s ≤ j := by
        have hs3 : 3 ≤ s := by
          have hanti := d.rowLen_anti 1 2 (by omega)
          have h2 := hrow_all2 2 (by omega) hcol_ge3
          omega
        exact ⟨hs3, by omega⟩
      have hsort_eq : p.parts.sort (· ≥ ·) =
          (s :: (s - 1) :: List.replicate (j + 1 - s) 2) ++ List.replicate (j - 1) 1 := by
        have hlen_l : (p.parts.sort (· ≥ ·)).length =
            ((s :: (s - 1) :: List.replicate (j + 1 - s) 2) ++
              List.replicate (j - 1) 1).length := by
          rw [Multiset.length_sort, List.length_append, List.length_cons, List.length_cons,
            List.length_replicate, List.length_replicate]
          rw [show p.parts.card = p'.parts.card from rfl]
          omega
        refine List.ext_getElem hlen_l fun r hr1 hr2 ↦ ?_
        have hrow_r : (p.parts.sort (· ≥ ·))[r] = d.rowLen r := by
          change (p.parts.sort (· ≥ ·))[r] = (YoungDiagram.ofPartition p').rowLen r
          rw [castPart_rowLen h3j.symm p r, YoungDiagram.rowLen_ofPartition,
            List.getD_eq_getElem _ _ hr1]
        rw [hrow_r]
        rcases (by omega : r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < d.colLen 1) ∨
            d.colLen 1 ≤ r) with rfl | rfl | ⟨hr2, hrc⟩ | hrc
        · simp [s]
        · simp [hrow1_sub, s]
        · rw [hrow_all2 r hr2 hrc]
          obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · have hpos_r : 1 ≤ d.rowLen r :=
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
              (by rw [hcol0]
                  change r < p.parts.card
                  have hls : (p.parts.sort (· ≥ ·)).length = p.parts.card := Multiset.length_sort _
                  omega))
          have hle_r : ¬ 1 < d.rowLen r := by
            rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; omega
          have h1_r : d.rowLen r = 1 := by omega
          rw [h1_r]
          obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      have hp_eq : p = exc15 j s hs_bounds := by
        apply Nat.Partition.ext
        have hcoe : ((p.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = p.parts :=
          Multiset.sort_eq _ _
        rw [← hcoe, hsort_eq, exc15_parts, ← Multiset.coe_replicate, ← Multiset.coe_add]
      rcases eq_or_ne s 3 with hs3 | hs3
      · have hp_eq0 : p = exc15 j 3 ⟨le_rfl, by omega⟩ := by
          apply Nat.Partition.ext
          rw [congrArg Nat.Partition.parts hp_eq, exc15_parts, exc15_parts, hs3]
        exact hp_ne0 hp_eq0
      · exact hnot_exc s ⟨by omega, hs_bounds.2⟩ hp_eq
    rw [isNumSemigroupPartition_iff_ge_mult]
    intro a ha b hb ha_mem hb_mem
    rw [hμ_mult] at ha hb
    rw [mem_numSet_iff]
    intro hmem
    rcases lt_trichotomy (a + b) (frob μ) with hlt | heq | hgt
    · have hmem' : a + b + 1 ∈ p'.betaSet := by
        rw [hp'_eq]; exact (mem_betaSet_bump_succ_iff (by omega) μ (by omega) hlt).mpr hmem
      have hle_b := mem_betaSet_lt_frob_le p' hmem'
        (by rw [hp'_eq, bumpLargestAndAddOne_frob (by omega) μ]; omega)
      rw [hp'_mult] at hle_b
      have hsum_eq : a + b + 1 = 2 * j - 1 := by omega
      exact hnot_2j1 (hsum_eq ▸ hmem')
    · have ha_lt : a < frob μ := by omega
      have hb_lt : b < frob μ := by omega
      have ha1_mem : a + 1 ∈ numSet p' := by
        rw [hp'_eq]; exact (mem_numSet_bump_succ_iff (by omega) μ (by omega) ha_lt).mpr ha_mem
      have hb1_mem : b + 1 ∈ numSet p' := by
        rw [hp'_eq]; exact (mem_numSet_bump_succ_iff (by omega) μ (by omega) hb_lt).mpr hb_mem
      have hbad := hp'_ns (a + 1) ha1_mem (b + 1) hb1_mem
      have hfb : frob p' = frob μ + 2 := by
        rw [hp'_eq]; exact bumpLargestAndAddOne_frob (by omega) μ
      rw [mem_numSet_iff, show (a + 1) + (b + 1) = frob p' by omega] at hbad
      exact hbad (frob_mem_betaSet (by omega) p')
    · exact (Nat.lt_le_asymm hgt (le_frob_of_mem_betaSet μ hmem)).elim

private theorem lower15_inj {j : ℕ} (h3j : 3 * j - 2 + 2 = 3 * j)
    {p₁ p₂ : (3 * j).Partition} (hp₁_1 : 1 ∈ p₁.parts) (hp₁_L : 3 ≤ p₁.largestPart)
    (hp₁_u : p₁.parts.count p₁.largestPart = 1)
    (hp₂_1 : 1 ∈ p₂.parts) (hp₂_L : 3 ≤ p₂.largestPart)
    (hp₂_u : p₂.parts.count p₂.largestPart = 1)
    (heq : lowerLargestAndDropOne (castPart h3j.symm p₁)
        (by rw [castPart_parts]; exact hp₁_1) (by rw [castPart_largestPart]; exact hp₁_L) =
      lowerLargestAndDropOne (castPart h3j.symm p₂)
        (by rw [castPart_parts]; exact hp₂_1) (by rw [castPart_largestPart]; exact hp₂_L)) :
    p₁ = p₂ := by
  have hp₁_u' : (castPart h3j.symm p₁).parts.count (castPart h3j.symm p₁).largestPart = 1 := by
    rw [castPart_parts, castPart_largestPart]; exact hp₁_u
  have hp₂_u' : (castPart h3j.symm p₂).parts.count (castPart h3j.symm p₂).largestPart = 1 := by
    rw [castPart_parts, castPart_largestPart]; exact hp₂_u
  have h1 : (castPart h3j.symm p₁).parts =
      (bumpLargestAndAddOne (by omega : 0 < 3 * j - 2)
        (lowerLargestAndDropOne (castPart h3j.symm p₁)
          (by rw [castPart_parts]; exact hp₁_1)
          (by rw [castPart_largestPart]; exact hp₁_L))).parts :=
    (bump_lower_parts (by omega : 0 < 3 * j - 2) (castPart h3j.symm p₁)
      (by rw [castPart_parts]; exact hp₁_1) (by rw [castPart_largestPart]; exact hp₁_L)
      hp₁_u').symm
  have h2 : (castPart h3j.symm p₂).parts =
      (bumpLargestAndAddOne (by omega : 0 < 3 * j - 2)
        (lowerLargestAndDropOne (castPart h3j.symm p₂)
          (by rw [castPart_parts]; exact hp₂_1)
          (by rw [castPart_largestPart]; exact hp₂_L))).parts :=
    (bump_lower_parts (by omega : 0 < 3 * j - 2) (castPart h3j.symm p₂)
      (by rw [castPart_parts]; exact hp₂_1) (by rw [castPart_largestPart]; exact hp₂_L)
      hp₂_u').symm
  apply Nat.Partition.ext
  change (castPart h3j.symm p₁).parts = (castPart h3j.symm p₂).parts
  rw [h1, h2]
  exact congrArg (fun μ ↦ (bumpLargestAndAddOne (by omega : 0 < 3 * j - 2) μ).parts) heq

private theorem bump15_mem_Mdist {j : ℕ} (hj : 4 ≤ j) (h3j : 3 * j - 2 + 2 = 3 * j)
    {μ : (3 * j - 2).Partition} (hμ : μ ∈ PMSet (3 * j - 2) (j - 1)) :
    let p := castPart h3j (bumpLargestAndAddOne (by omega : 0 < 3 * j - 2) μ)
    p ∈ PMSet (3 * j) j ∧
      (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 ∧
      ∀ s (hs : 3 ≤ s ∧ s ≤ j), p ≠ exc15 j s hs := by
  rw [mem_PMSet] at hμ
  rcases hμ with ⟨hμ_ns, hμ_mult⟩
  have hL2 : 2 ≤ μ.largestPart :=
    largestPart_ge_two_of_PMSet (by omega) (mem_PMSet.mpr ⟨hμ_ns, hμ_mult⟩)
  set q := bumpLargestAndAddOne (by omega : 0 < 3 * j - 2) μ
  let p := castPart h3j q
  have hp_mult : mult p = j := by
    rw [castPart_mult, mult_def, bumpLargestAndAddOne_count_one (by omega) μ hL2]
    have := mult_def μ; omega
  have hp_ns : IsNumSemigroupPartition p := by
    rw [castPart_isNS]
    rcases lt_or_ge (frob μ) (2 * (j - 1)) with hf_lt | hf_ge
    · refine isNumSemigroupPartition_of_frob_lt_two_mul_mult ?_
      rw [bumpLargestAndAddOne_frob (by omega) μ, mult_def,
        bumpLargestAndAddOne_count_one (by omega) μ hL2]
      have := mult_def μ; omega
    · have hne_2 : frob μ ≠ 2 * (j - 1) := fun h ↦
        not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega) hμ_mult h hμ_ns
      have hf_ge1 : 2 * j - 1 ≤ frob μ := by omega
      rw [isNumSemigroupPartition_iff_ge_mult]
      intro x hx y hy hx_mem hy_mem
      have hq_mult : mult q = j := by
        rw [mult_def, bumpLargestAndAddOne_count_one (by omega) μ hL2]
        have := mult_def μ; omega
      rw [hq_mult] at hx hy
      rw [mem_numSet_iff]
      intro hxy
      rcases lt_trichotomy (x + y) (frob q) with hlt | heq | hgt
      · have hne_f1 : x + y ≠ frob μ + 1 := fun heq1 ↦
          frob_add_one_notMem_betaSet_bump (by omega) μ (heq1 ▸ hxy)
        have hlt_frob : x + y - 1 < frob μ := by
          have hfb : frob q = frob μ + 2 := bumpLargestAndAddOne_frob (by omega) μ
          omega
        have hmem_μ : x + y - 1 ∈ μ.betaSet := by
          have hsucc : (x + y - 1) + 1 = x + y := by omega
          rw [← hsucc] at hxy
          exact (mem_betaSet_bump_succ_iff (by omega) μ (by omega) hlt_frob).mp hxy
        have hle_b := mem_betaSet_lt_frob_le μ hmem_μ hlt_frob
        rw [hμ_mult] at hle_b
        omega
      · have hxm_μ : x - 1 ∈ numSet μ := by
          have hx_lt : x - 1 < frob μ := by
            have hfb : frob q = frob μ + 2 := bumpLargestAndAddOne_frob (by omega) μ
            omega
          have hsucc : (x - 1) + 1 = x := by omega
          rw [← hsucc] at hx_mem
          exact (mem_numSet_bump_succ_iff (by omega) μ (by omega) hx_lt).mp hx_mem
        have hym_μ : y - 1 ∈ numSet μ := by
          have hy_lt : y - 1 < frob μ := by
            have hfb : frob q = frob μ + 2 := bumpLargestAndAddOne_frob (by omega) μ
            omega
          have hsucc : (y - 1) + 1 = y := by omega
          rw [← hsucc] at hy_mem
          exact (mem_numSet_bump_succ_iff (by omega) μ (by omega) hy_lt).mp hy_mem
        have hbad := hμ_ns (x - 1) hxm_μ (y - 1) hym_μ
        rw [mem_numSet_iff, show (x - 1) + (y - 1) = frob μ by
          have hfb : frob q = frob μ + 2 := bumpLargestAndAddOne_frob (by omega) μ
          omega] at hbad
        exact hbad (frob_mem_betaSet (by omega) μ)
      · exact (Nat.lt_le_asymm hgt (le_frob_of_mem_betaSet q hxy)).elim
  have hnot_exc_all : ∀ s (hs : 3 ≤ s ∧ s ≤ j), p ≠ exc15 j s hs := by
    intro s hs heq_s
    have hparts_s : q.parts = (exc15 j s hs).parts := congrArg Nat.Partition.parts heq_s
    have hcard_μ : μ.parts.card = 2 * j + 1 - s := by
      have hc1 : q.parts.card = μ.parts.card + 1 :=
        bumpLargestAndAddOne_card (by omega : 0 < 3 * j - 2) μ
      have hc_s := exc15_card j s hs
      have hc_q : q.parts.card = (exc15 j s hs).parts.card := congrArg Multiset.card hparts_s
      omega
    have hμ_card2 : 2 ≤ μ.parts.card := by
      have := Multiset.count_le_card 1 μ.parts; have := mult_def μ; omega
    have hrow1_μ : (YoungDiagram.ofPartition μ).rowLen 1 = s - 1 := by
      have h1 := bumpLargestAndAddOne_rowLen_of_lt (by omega : 0 < 3 * j - 2) μ le_rfl hμ_card2
      have h2 : (YoungDiagram.ofPartition q).rowLen 1 =
          (YoungDiagram.ofPartition (exc15 j s hs)).rowLen 1 := by
        simp only [YoungDiagram.rowLen_ofPartition, hparts_s]
      rw [← h1, h2, (exc15_rowLen_zero_and_one j s hs).2]
    have hfch : (YoungDiagram.ofPartition μ).firstColHook 1 = 2 * mult μ := by
      rw [YoungDiagram.firstColHook_eq_rowLen_add
        (by rw [YoungDiagram.colLen_zero_ofPartition]; omega),
        YoungDiagram.colLen_zero_ofPartition, hrow1_μ, hcard_μ, hμ_mult]
      omega
    have hbad_mem : 2 * mult μ ∈ μ.betaSet := by
      rw [Nat.Partition.betaSet_def, YoungDiagram.mem_betaSet_iff]
      exact ⟨1, by rw [YoungDiagram.colLen_zero_ofPartition]; omega, hfch⟩
    have hsum_mem := hμ_ns (mult μ) (mult_mem_numSet μ) (mult μ) (mult_mem_numSet μ)
    rw [mem_numSet_iff, ← two_mul] at hsum_mem
    exact hsum_mem hbad_mem
  have hp_row : (YoungDiagram.ofPartition p).rowLen 1 <
      (YoungDiagram.ofPartition p).rowLen 0 := by
    rw [castPart_rowLen, castPart_rowLen, ← Nat.Partition.largestPart_eq_rowLen_zero,
      bumpLargestAndAddOne_largestPart (by omega) μ]
    have hμ_card2 : 2 ≤ μ.parts.card := by
      have := Multiset.count_le_card 1 μ.parts; have := mult_def μ; omega
    rw [bumpLargestAndAddOne_rowLen_of_lt (by omega : 0 < 3 * j - 2) μ le_rfl hμ_card2]
    have hanti := (YoungDiagram.ofPartition μ).rowLen_anti 0 1 (by omega)
    rw [← Nat.Partition.largestPart_eq_rowLen_zero] at hanti
    omega
  exact ⟨mem_PMSet.mpr ⟨hp_ns, hp_mult⟩, hp_row, hnot_exc_all⟩

/-- For `4 ≤ j`, `PM (3 * j) j - PM (3 * j - 2) (j - 1) = aBarCount (2 * j + 1) + 1`. -/
theorem pm_three_mul_recurrence {j : ℕ} (hj : 4 ≤ j) :
    PM (3 * j) j - PM (3 * j - 2) (j - 1) = aBarCount (2 * j + 1) + 1 := by
  classical
  set p0 := exc15 j 3 ⟨le_rfl, by omega⟩
  have hp0_mem : p0 ∈ PMSet (3 * j) j := exc15_mem_PMSet j 3 hj ⟨le_rfl, by omega⟩
  have hp0_row := exc15_rowLen_zero_and_one j 3 ⟨le_rfl, by omega⟩
  set M := (PMSet (3 * j) j).erase p0
  have hM_card : PM (3 * j) j = M.card + 1 := by
    rw [PM_def, ← Finset.card_erase_add_one hp0_mem]
  have hM_ge2 : ∀ p ∈ M, 2 ≤ p.parts.card := fun p hp ↦ by
    have hpm := (mem_PMSet.mp (Finset.mem_of_mem_erase hp)).2
    have hcnt : p.parts.count 1 = j - 1 := by have := mult_def p; omega
    have hpos : 1 ∈ p.parts := by rw [← Multiset.count_pos]; omega
    by_contra! hlt
    have hle : p.parts.card ≤ 1 := by omega
    have := Multiset.count_le_card 1 p.parts
    omega
  have hM_row : ∀ p ∈ M,
      (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1 ∨
        (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 := by
    intro p _
    have hanti := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (by omega)
    omega
  set M_eq := M.filter fun p ↦
    (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1
  set M_exc := M.filter fun p ↦
    (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 ∧
      ∃ s, ∃ hs : 4 ≤ s ∧ s ≤ j, p = exc15 j s ⟨by omega, hs.2⟩
  set M_dist := M.filter fun p ↦
    (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 ∧
      ∀ s (hs : 4 ≤ s ∧ s ≤ j), p ≠ exc15 j s ⟨by omega, hs.2⟩
  have hM_split1 : M.card = M_eq.card + (M.filter fun p ↦
      (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := M) (fun p ↦
      (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1)
    have hneg : (M.filter fun p ↦
        ¬((YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1)) =
        M.filter fun p ↦
          (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 := by
      ext p; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hp, hne⟩ ↦ ⟨hp, (hM_row p hp).resolve_left hne⟩,
        fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt.ne'⟩⟩
    rw [← hs, hneg]
  have hM_split2 : (M.filter fun p ↦
      (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0).card =
      M_exc.card + M_dist.card := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := M.filter fun p ↦
        (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0)
      (fun p ↦ ∃ s, ∃ hs : 4 ≤ s ∧ s ≤ j, p = exc15 j s ⟨by omega, hs.2⟩)
    rw [Finset.filter_filter, Finset.filter_filter] at hs
    have h1 : M.filter (fun p ↦
        (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 ∧
          ∃ s, ∃ hs : 4 ≤ s ∧ s ≤ j, p = exc15 j s ⟨by omega, hs.2⟩) = M_exc := rfl
    have h2 : M.filter (fun p ↦
        (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0 ∧
          ¬ ∃ s, ∃ hs : 4 ≤ s ∧ s ≤ j, p = exc15 j s ⟨by omega, hs.2⟩) = M_dist := by
      ext p; simp only [Finset.mem_filter, M_dist]; push Not; rfl
    rw [← hs, h1, h2]
  set AB_ne := (setABar (2 * j + 1)).filter fun q ↦ frob q ≠ j + 1
  set AB_eq := (setABar (2 * j + 1)).filter fun q ↦ frob q = j + 1
  have hAB_split : aBarCount (2 * j + 1) = AB_ne.card + AB_eq.card := by
    rw [aBarCount_def]
    have hs := Finset.card_filter_add_card_filter_not (s := setABar (2 * j + 1))
      (fun q ↦ frob q ≠ j + 1)
    have h2 : (setABar (2 * j + 1)).filter (fun q ↦ ¬ frob q ≠ j + 1) = AB_eq := by
      ext q; simp [AB_eq]
    rw [← hs, h2]
  have hMeq_card : M_eq.card = AB_ne.card := by
    refine Finset.card_bij
      (fun p hp ↦ removeOnes (by omega : 3 * j - (j - 1) = 2 * j + 1) p (by
        rw [Finset.mem_filter, Finset.mem_erase, mem_PMSet] at hp
        have := mult_def p; omega))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_erase, mem_PMSet] at hp
      rcases hp with ⟨⟨_, hp_ns, hmult⟩, hrow_eq⟩
      have hcnt : p.parts.count 1 = j - 1 := by have := mult_def p; omega
      set q := removeOnes (by omega : 3 * j - (j - 1) = 2 * j + 1) p hcnt.ge
      have hq1 : 1 ∉ q.parts := removeOnes_notMem_one _ hcnt
      have hp_eq : p = addOnes (by omega : 2 * j + 1 + (j - 1) = 3 * j) q := by
        apply Nat.Partition.ext; rw [addOnes_parts, removeOnes_parts]
        exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hcnt.ge)).symm
      have hp_card : 2 ≤ p.parts.card := hM_ge2 p (Finset.mem_filter.mp ‹_›).1
      have hcntL_p : 2 ≤ p.parts.count p.largestPart :=
        (rowLen_zero_eq_rowLen_one_iff hp_card).mp hrow_eq
      have hcntL_q : 2 ≤ q.parts.count q.largestPart := by
        rwa [hp_eq, count_largestPart_addOnes _ (by omega) hq1] at hcntL_p
      have hqA : q ∈ setABar (2 * j + 1) :=
        mem_setABar.mpr ⟨hcntL_q.trans (Multiset.count_le_card _ _), hq1, hcntL_q⟩
      refine Finset.mem_filter.mpr ⟨hqA, fun hf ↦ ?_⟩
      have hfrob : frob p = 2 * j := by rw [hp_eq, frob_addOnes _ (by omega) hq1, hf]; omega
      exact not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega) hmult hfrob hp_ns
    · exact removeOnes_inj heq
    · rw [Finset.mem_filter, mem_setABar] at hq
      rcases hq with ⟨⟨hq_card, hq1, hq_lp⟩, hne_frob⟩
      have hbound := sum_two_mul_largestPart_add_two_mul_card_sub_two_le q hq1 hq_lp
      have hf_eq := frob_eq_largestPart_add_card_sub_one (by omega : 0 < 2 * j + 1) q
      have hf_lt : frob q < j + 1 := by omega
      let p := addOnes (by omega : 2 * j + 1 + (j - 1) = 3 * j) q
      have hp_mult : mult p = j := mult_addOnes (by omega) _ hq1
      have hp_ns : IsNumSemigroupPartition p := by
        refine isNumSemigroupPartition_of_frob_lt_two_mul_mult ?_
        rw [frob_addOnes _ (by omega) hq1, hp_mult]; omega
      have hp_card : 2 ≤ p.parts.card := by rw [addOnes_parts, Multiset.card_add]; omega
      have hp_lp : 2 ≤ p.parts.count p.largestPart := by
        rwa [count_largestPart_addOnes _ (by omega) hq1]
      have hp_row : (YoungDiagram.ofPartition p).rowLen 0 =
          (YoungDiagram.ofPartition p).rowLen 1 :=
        (rowLen_zero_eq_rowLen_one_iff hp_card).mpr hp_lp
      have hp_ne0 : p ≠ p0 := fun heq ↦ by
        have h0 := congrArg (fun r ↦ (YoungDiagram.ofPartition r).rowLen 0) heq
        have h1 := congrArg (fun r ↦ (YoungDiagram.ofPartition r).rowLen 1) heq
        change (YoungDiagram.ofPartition p0).rowLen 0 = 3 ∧
          (YoungDiagram.ofPartition p0).rowLen 1 = 2 at hp0_row
        rw [hp0_row.1] at h0; rw [hp0_row.2] at h1; omega
      refine ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hp_ne0, mem_PMSet.mpr ⟨hp_ns, hp_mult⟩⟩, hp_row⟩, ?_⟩
      apply Nat.Partition.ext
      rw [removeOnes_parts, addOnes_parts, add_tsub_cancel_right]
  have hMexc_card : M_exc.card = (Finset.Icc 4 j).card := by
    refine (Finset.card_bij
      (fun s hs ↦ exc15 j s (by simp only [Finset.mem_Icc] at hs; exact ⟨by omega, hs.2⟩))
      (fun s hs ↦ by
        simp only [Finset.mem_Icc] at hs
        have hrow := exc15_rowLen_zero_and_one j s ⟨by omega, hs.2⟩
        have hne : exc15 j s ⟨by omega, hs.2⟩ ≠ p0 := fun h ↦ by
          have := congrArg Nat.Partition.largestPart h
          rw [exc15_largestPart, exc15_largestPart] at this; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨hne, exc15_mem_PMSet j s hj ⟨by omega, hs.2⟩⟩, ?_, s, hs, rfl⟩
        omega)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have := congrArg Nat.Partition.largestPart heq
        rwa [exc15_largestPart, exc15_largestPart] at this)
      (fun p hp ↦ by
        simp only [M_exc, Finset.mem_filter] at hp
        rcases hp.2.2 with ⟨s, hs, rfl⟩
        exact ⟨s, Finset.mem_Icc.mpr hs, rfl⟩)).symm
  have hABeq_card : AB_eq.card = (Finset.Icc 4 j).card := by
    refine (Finset.card_bij
      (fun s hs ↦ abar15Exc j s (by simp only [Finset.mem_Icc] at hs; exact hs))
      (fun s hs ↦ by
        simp only [Finset.mem_Icc] at hs
        exact Finset.mem_filter.mpr (abar15Exc_mem_setABar j s hs))
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        simp only [Finset.mem_Icc] at hs₁ hs₂
        have h := congrArg Nat.Partition.largestPart heq
        rw [abar15Exc_largestPart, abar15Exc_largestPart] at h; omega)
      (fun μ hμ ↦ ?_)).symm
    simp only [AB_eq, Finset.mem_filter, mem_setABar] at hμ
    rcases hμ with ⟨⟨hcard, h1, hlp⟩, hfrob⟩
    have hbound := sum_two_mul_largestPart_add_two_mul_card_sub_two_le μ h1 hlp
    rw [frob_eq_largestPart_add_card_sub_one (by omega)] at hfrob
    have hcard3 : 3 ≤ μ.parts.card := by
      by_contra! hlt
      have hc2 : μ.parts.card = 2 := by omega
      have hrep : Multiset.replicate 2 μ.largestPart = μ.parts := by
        apply Multiset.eq_of_le_of_card_le (Multiset.le_count_iff_replicate_le.mp hlp)
        rw [Multiset.card_replicate]; exact hc2.le
      have hsum := congrArg Multiset.sum hrep
      rw [Multiset.sum_replicate, smul_eq_mul, μ.parts_sum] at hsum; omega
    have hL3 : 3 ≤ μ.largestPart := by
      by_contra! hlt
      have hmem := Nat.Partition.largestPart_mem_parts (by omega : 0 < 2 * j + 1) μ
      have := μ.parts_pos hmem
      have hne1 : μ.largestPart ≠ 1 := fun h ↦ h1 (by rw [h] at hmem; exact hmem)
      have hL2 : μ.largestPart = 2 := by omega
      have hall2 : ∀ x ∈ μ.parts, x = 2 := fun x hx ↦ by
        have := μ.parts_pos hx; have hne : x ≠ 1 := fun h ↦ h1 (by rw [h] at hx; exact hx)
        have := Nat.Partition.le_largestPart_of_mem hx; omega
      have hrep := Multiset.eq_replicate_card.mpr hall2
      have hsum := congrArg Multiset.sum hrep
      rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hsum; omega
    set s := μ.largestPart + 1
    have hs4 : 4 ≤ s ∧ s ≤ j := by omega
    refine ⟨s, Finset.mem_Icc.mpr hs4, ?_⟩
    apply Nat.Partition.ext
    rw [abar15Exc_parts]
    have hrep : Multiset.replicate 2 (s - 1) ≤ μ.parts := by
      rw [show s - 1 = μ.largestPart by omega]
      exact Multiset.le_count_iff_replicate_le.mp hlp
    set t := μ.parts - Multiset.replicate 2 (s - 1)
    have ht_def : t = μ.parts - Multiset.replicate 2 (s - 1) := rfl
    have ht_sum : t.sum = 2 * (j - s) + 3 := by
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
      rw [← ht_def, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.parts_sum] at hs
      omega
    have ht_card : t.card = j - s + 1 := by
      have hc := congrArg Multiset.card (Multiset.sub_add_cancel hrep)
      rw [← ht_def, Multiset.card_add, Multiset.card_replicate] at hc
      omega
    have ht_ge2 : ∀ x ∈ t, 2 ≤ x := fun x hx ↦ by
      have hm := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
      have := μ.parts_pos hm; have hne : x ≠ 1 := fun h ↦ h1 (by rw [h] at hm; exact hm); omega
    have hex3 : ∃ x ∈ t, x = 3 := by
      by_contra! hne3
      have hle2 : ∃ x ∈ t, 4 ≤ x := by
        by_contra! hlt4
        have hall2 : ∀ x ∈ t, x = 2 := fun x hx ↦ by
          have := ht_ge2 x hx; have := hne3 x hx; have := hlt4 x hx; omega
        have hsum2 := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr hall2)
        rw [Multiset.sum_replicate, smul_eq_mul] at hsum2; omega
      rcases hle2 with ⟨x, hx, hx4⟩
      have hsub_sum := congrArg Multiset.sum (Multiset.cons_erase hx)
      rw [Multiset.sum_cons] at hsub_sum
      have hge2' : ∀ y ∈ t.erase x, 2 ≤ y := fun y hy ↦ ht_ge2 y (Multiset.mem_of_mem_erase hy)
      have hle := Multiset.card_nsmul_le_sum hge2'
      have hce := congrArg Multiset.card (Multiset.cons_erase hx)
      rw [Multiset.card_cons] at hce
      rw [smul_eq_mul, mul_comm] at hle
      omega
    rcases hex3 with ⟨x, hx, rfl⟩
    have ht_eq2 : ∀ y ∈ t.erase 3, y = 2 := by
      intro y hy
      have hy2 := ht_ge2 y (Multiset.mem_of_mem_erase hy)
      by_contra! hyne
      have hy3 : 3 ≤ y := by omega
      have hsum1 := congrArg Multiset.sum (Multiset.cons_erase hx)
      have hsum2 := congrArg Multiset.sum (Multiset.cons_erase hy)
      rw [Multiset.sum_cons] at hsum1 hsum2
      have hge2'' : ∀ z ∈ (t.erase 3).erase y, 2 ≤ z := fun z hz ↦
        ht_ge2 z (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hz))
      have hle := Multiset.card_nsmul_le_sum hge2''
      have hc1 := congrArg Multiset.card (Multiset.cons_erase hx)
      have hc2 := congrArg Multiset.card (Multiset.cons_erase hy)
      rw [Multiset.card_cons] at hc1 hc2
      rw [smul_eq_mul, mul_comm] at hle
      omega
    have ht_rep : t.erase 3 = Multiset.replicate (j - s) 2 := by
      have hc1 := congrArg Multiset.card (Multiset.cons_erase hx)
      rw [Multiset.card_cons] at hc1
      rw [show j - s = (t.erase 3).card by omega]
      exact Multiset.eq_replicate_card.mpr ht_eq2
    have hsub_t : t + Multiset.replicate 2 (s - 1) = μ.parts := Multiset.sub_add_cancel hrep
    rw [← hsub_t, ← Multiset.cons_erase hx, ht_rep]
    ext a
    simp only [Multiset.count_add, Multiset.coe_count, Multiset.count_cons, List.count_cons,
      Multiset.count_replicate, List.count_replicate, beq_iff_eq]
    split_ifs <;> omega
  have hMdist_card : M_dist.card = PM (3 * j - 2) (j - 1) := by
    rw [PM_def]
    have hL3_dist : ∀ p ∈ M_dist,
        1 ∈ p.parts ∧ 3 ≤ p.largestPart ∧ p.parts.count p.largestPart = 1 := by
      intro p hp
      have hp_M : p ∈ M := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_filter, Finset.mem_erase, mem_PMSet] at hp
      rcases hp with ⟨⟨_, _, hmult⟩, hdist, _⟩
      have h1 : 1 ∈ p.parts := by rw [← Multiset.count_pos]; have := mult_def p; omega
      have huniq : p.parts.count p.largestPart = 1 :=
        (rowLen_one_lt_rowLen_zero_iff (hM_ge2 p hp_M)).mp hdist
      have hL3 : 3 ≤ p.largestPart := by
        by_contra! hlt
        have hmem := Nat.Partition.largestPart_mem_parts (by omega : 0 < 3 * j) p
        have hle1 : ∀ a ∈ p.parts.erase p.largestPart, a = 1 := fun a ha ↦ by
          have hm := Multiset.mem_of_mem_erase ha
          have ha_pos := p.parts_pos hm
          have ha_le := Nat.Partition.le_largestPart_of_mem hm
          by_contra! hne1
          have hne_L : a ≠ p.largestPart := fun h ↦ by
            rw [h] at ha
            have hc := Multiset.count_pos.mpr ha
            rw [Multiset.count_erase_self] at hc; omega
          omega
        have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
        have hcnt := congrArg (Multiset.count 1) (Multiset.cons_erase hmem)
        rw [Multiset.sum_cons, p.parts_sum, Multiset.eq_replicate_card.mpr hle1,
          Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
        rw [Multiset.count_cons, Multiset.eq_replicate_card.mpr hle1,
          Multiset.count_replicate_self] at hcnt
        have hcnt1 : p.parts.count 1 = j - 1 := by have := mult_def p; omega
        split_ifs at hcnt with hL1 <;> omega
      exact ⟨h1, hL3, huniq⟩
    have h3j : 3 * j - 2 + 2 = 3 * j := by omega
    refine Finset.card_bij
      (fun p hp ↦ lowerLargestAndDropOne (castPart h3j.symm p)
        (by rw [castPart_parts]; exact (hL3_dist p hp).1)
        (by rw [castPart_largestPart]; exact (hL3_dist p hp).2.1))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun μ hμ ↦ ?_)
    · have hp_mem := hp
      rw [Finset.mem_filter, Finset.mem_erase, mem_PMSet] at hp
      exact lower15_mem_PMSet hj h3j hp.1.2.1 hp.1.2.2 hp.1.1 hp.2.2
        (hL3_dist p hp_mem).1 (hL3_dist p hp_mem).2.1 (hL3_dist p hp_mem).2.2
    · exact lower15_inj h3j (hL3_dist p₁ hp₁).1 (hL3_dist p₁ hp₁).2.1
        (hL3_dist p₁ hp₁).2.2 (hL3_dist p₂ hp₂).1 (hL3_dist p₂ hp₂).2.1
        (hL3_dist p₂ hp₂).2.2 heq
    · obtain ⟨hpm, hrow, hnot_exc⟩ := bump15_mem_Mdist hj h3j hμ
      have hL2 : 2 ≤ μ.largestPart := largestPart_ge_two_of_PMSet (by omega) hμ
      let q := bumpLargestAndAddOne (by omega : 0 < 3 * j - 2) μ
      let p := castPart h3j q
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hnot_exc 3 ⟨le_rfl, by omega⟩, hpm⟩, hrow, fun s hs ↦ hnot_exc s ⟨by omega, hs.2⟩⟩, ?_⟩
      apply Nat.Partition.ext
      have hp_parts : (castPart h3j.symm p).parts = q.parts := rfl
      have hp_lp : (castPart h3j.symm p).largestPart = q.largestPart := by
        rw [castPart_largestPart, castPart_largestPart]
      rw [lowerLargestAndDropOne_parts, hp_parts, hp_lp]
      exact lower_bump_parts (by omega : 0 < 3 * j - 2) μ hL2
  rw [hM_card, hM_split1, hM_split2, hMeq_card, hMexc_card, hMdist_card, hAB_split, hABeq_card]
  omega

end Papers.arxiv_2302_08391
