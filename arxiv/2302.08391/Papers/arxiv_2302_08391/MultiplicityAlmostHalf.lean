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

public import Papers.arxiv_2302_08391.MultiplicityCore

/-!
# Exact Multiplicity Formulas Near `n / 2` and General Recurrence

This module establishes the near-half exact multiplicity formulas `PM (2 * n - i) (n - i)` for
`i ∈ {0, 1, 2, 3}`, the general multiplicity recurrence
`PM (2 * n - j) (n - j) - PM (2 * (n - 1) - j) ((n - 1) - j) = aBarCount (n + 1)` for
`2 * j + 2 ≤ n`, and the identity `aCount (n + 1) - aCount n = aBarCount (n + 1)` in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2302_08391.pm_two_mul`, `Papers.arxiv_2302_08391.pm_two_mul_sub_one`,
  `Papers.arxiv_2302_08391.pm_two_mul_sub_two`,
  `Papers.arxiv_2302_08391.pm_two_mul_sub_three`:
  evaluations of `PM (2 * n - i) (n - i)` for `i ∈ {0, 1, 2, 3}` in terms of `aCount (n + 1)`
  for `5 ≤ n` (`i ≤ 2`) and `7 ≤ n` (`i = 3`).
- `Papers.arxiv_2302_08391.card_PMSet_eq_PMDist_add_filter_eq`:
  decomposition of `PM n m` into `PMDist n m` and partitions with `rowLen 0 = rowLen 1`.
- `Papers.arxiv_2302_08391.pm_recurrence_add`, `Papers.arxiv_2302_08391.pm_recurrence`:
  recurrence `PM (2 * n - j) (n - j) - PM (2 * (n - 1) - j) ((n - 1) - j) = aBarCount (n + 1)`
  for `2 * j + 2 ≤ n`.
- `Papers.arxiv_2302_08391.aCount_succ_eq_add`,
  `Papers.arxiv_2302_08391.aCount_succ_sub_aCount`:
  identity `aCount (n + 1) - aCount n = aBarCount (n + 1)` for all `n : ℕ`.

## Source correspondence

- `main.tex` (`sec:multiplicity`, Theorems `prop:multAlmostHalf`,
  `Thm:multRec1`, and Corollary `cor:aabaridentity`).

## Formalization Notes

- In `arXiv:2302.08391v1`, the fourth identity `PM (2 * n - 3) (n - 3) = aCount (n + 1) - 5`
  requires `7 ≤ n` rather than `5 ≤ n`: at `n = 5`, `PM 7 2 = 0` while `(aCount 6 : ℤ) - 5 = -2`,
  and at `n = 6`, `PM 9 3 = 1` while `aCount 7 - 5 = 0` in `ℕ` (or `(aCount 7 : ℤ) - 5 = -2`).
-/

@[expose] public section

namespace Papers.arxiv_2302_08391

/-! ### Exact multiplicity formulas near `n / 2` -/

private theorem not_isNumSemigroupPartition_addOnes_indiscrete {n i : ℕ} (hn : 5 ≤ n)
    (hi : i ≤ 3) :
    ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i)
        (Nat.Partition.indiscrete (n + 1))) := by
  set p := addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i)
    (Nat.Partition.indiscrete (n + 1))
  have hparts : p.parts =
      (([n + 1] : List ℕ) : Multiset ℕ) + Multiset.replicate (n - i - 1) 1 := by
    rw [addOnes_parts, Nat.Partition.indiscrete_parts (by omega), Multiset.coe_singleton]
  have hbeta := mem_betaSet_front_replicate_ones_iff hparts (List.pairwise_singleton _ _)
    (fun a ha ↦ by simp only [List.mem_singleton] at ha; omega)
  have hmult : mult p = n - i := by
    rw [mult_def, hparts, Multiset.count_add, Multiset.count_replicate_self, Multiset.coe_count,
      List.count_eq_zero.mpr (by simp; omega), zero_add]
    omega
  intro hns
  have hm_mem : n - i ∈ numSet p := hmult ▸ mult_mem_numSet p
  have hn_mem : n ∈ numSet p := by
    rw [mem_numSet_iff, hbeta]
    rintro (⟨k, hk, heq⟩ | ⟨_, hle⟩)
    · simp only [List.length_singleton] at hk
      obtain rfl : k = 0 := by omega
      simp only [List.getD_cons_zero, List.length_singleton] at heq; omega
    · omega
  have hsum := hns (n - i) hm_mem n hn_mem
  rw [mem_numSet_iff, hbeta] at hsum
  apply hsum
  refine Or.inl ⟨0, by simp, ?_⟩
  simp only [List.getD_cons_zero, List.length_singleton]; omega

private theorem pm_almost_half_eq_aCount_sub_card {n i : ℕ} (hn : 5 ≤ n) (hi : i ≤ 3)
    (bad : Finset (n + 1).Partition) (hsub : bad ⊆ setA (n + 1))
    (hbad_iff : ∀ q ∈ setA (n + 1),
      ¬ IsNumSemigroupPartition
        (addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i) q) ↔ q ∈ bad) :
    PM (2 * n - i) (n - i) = aCount (n + 1) - bad.card := by
  classical
  have hcard_good : PM (2 * n - i) (n - i) = (setA (n + 1) \ bad).card := by
    rw [PM_def]
    refine Finset.card_bij
      (fun p hp ↦ removeOnes (by omega : 2 * n - i - (n - i - 1) = n + 1) p (by
        rw [mem_PMSet] at hp; rw [← hp.2, mult_def]; omega))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · rw [mem_PMSet] at hp
      have hcnt : p.parts.count 1 = n - i - 1 := by rw [← hp.2, mult_def]; omega
      set q := removeOnes (by omega : 2 * n - i - (n - i - 1) = n + 1) p hcnt.ge
      have hq1 : 1 ∉ q.parts := removeOnes_notMem_one _ hcnt
      have hp_eq : p = addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i) q := by
        apply Nat.Partition.ext
        rw [addOnes_parts, removeOnes_parts]
        exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hcnt.ge)).symm
      have hq_card : 2 ≤ q.parts.card := by
        by_contra! hlt
        have hpos : 0 < q.parts.card := Multiset.card_pos.mpr fun h0 ↦ by
          have := q.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        have hc1 : q.parts.card = 1 := by omega
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
        have ha_val : a = n + 1 := by simpa [ha] using q.parts_sum
        have hq_ind : q = Nat.Partition.indiscrete (n + 1) := by
          apply Nat.Partition.ext; rw [ha, ha_val, Nat.Partition.indiscrete_parts (by omega)]
        exact not_isNumSemigroupPartition_addOnes_indiscrete hn hi
          (hq_ind ▸ hp_eq ▸ hp.1)
      have hqA : q ∈ setA (n + 1) := mem_setA.mpr ⟨hq_card, hq1⟩
      exact Finset.mem_sdiff.mpr ⟨hqA, fun h ↦ (hbad_iff q hqA).mpr h (hp_eq ▸ hp.1)⟩
    · rw [mem_PMSet] at hp₁ hp₂
      exact removeOnes_inj heq
    · rw [Finset.mem_sdiff] at hq
      have hq1 : 1 ∉ q.parts := (mem_setA.mp hq.1).2
      have hns : IsNumSemigroupPartition
          (addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i) q) := by
        by_contra hbad
        exact hq.2 ((hbad_iff q hq.1).mp hbad)
      let p := addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i) q
      refine ⟨p, mem_PMSet.mpr ⟨hns, mult_addOnes (by omega) _ hq1⟩, ?_⟩
      apply Nat.Partition.ext
      rw [removeOnes_parts, addOnes_parts, add_tsub_cancel_right]
  rw [hcard_good, aCount_def, ← Finset.card_sdiff_add_card_eq_card hsub]
  omega

private theorem setA_bad_sort_bound {n i : ℕ} (hn : 5 ≤ n) (hi : i ≤ 3)
    {q : (n + 1).Partition} (hq : q ∈ setA (n + 1))
    (hbad : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i) q)) :
    (q.parts.sort (· ≥ ·)).length ≤ i + 1 ∧
      q.largestPart + (q.parts.sort (· ≥ ·)).length ≥ n + 2 - i := by
  rw [mem_setA] at hq
  set p := addOnes (by omega : n + 1 + (n - i - 1) = 2 * n - i) q
  have hmult : mult p = n - i := mult_addOnes (by omega) _ hq.2
  have hfrob : frob p = q.largestPart + q.parts.card - 1 + (n - i - 1) := by
    rw [frob_addOnes _ (Nat.succ_pos n) hq.2, frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n)]
  have hge2F : 2 * (n - i) ≤ frob p := by
    by_contra! hlt
    exact hbad (isNumSemigroupPartition_of_frob_lt_two_mul_mult (hmult ▸ hlt))
  have hlen : (q.parts.sort (· ≥ ·)).length = q.parts.card := Multiset.length_sort _
  have hbound : n + 2 - i ≤ q.largestPart + (q.parts.sort (· ≥ ·)).length := by omega
  have hsum_tail : q.largestPart + 2 * ((q.parts.sort (· ≥ ·)).length - 1) ≤ n + 1 := by
    have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos n) q
    have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_cons, q.parts_sum] at hsum
    have hcard := congrArg Multiset.card (Multiset.cons_erase hmem)
    rw [Multiset.card_cons] at hcard
    have hge2 : ∀ x ∈ q.parts.erase q.largestPart, 2 ≤ x := fun x hx ↦ by
      have hm := Multiset.mem_of_mem_erase hx
      have := q.parts_pos hm; have hne : x ≠ 1 := fun h ↦ hq.2 (by rw [h] at hm; exact hm); omega
    have hle := Multiset.card_nsmul_le_sum hge2
    rw [smul_eq_mul, mul_comm] at hle
    omega
  omega

private theorem setA_mem_sort_props {n : ℕ} {q : (n + 1).Partition} (hq : q ∈ setA (n + 1)) :
    (q.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) ∧ (q.parts.sort (· ≥ ·)).sum = n + 1 ∧
      2 ≤ (q.parts.sort (· ≥ ·)).length ∧ (∀ x ∈ q.parts.sort (· ≥ ·), 2 ≤ x) ∧
      q.largestPart = (q.parts.sort (· ≥ ·)).getD 0 0 := by
  rw [mem_setA] at hq
  have hcoe : ((q.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = q.parts := Multiset.sort_eq _ _
  refine ⟨Multiset.pairwise_sort _ _, ?_, ?_, ?_, ?_⟩
  · rw [← Multiset.sum_coe, hcoe, q.parts_sum]
  · rw [Multiset.length_sort]; exact hq.1
  · intro x hx
    have hm : x ∈ q.parts := hcoe ▸ Multiset.mem_coe.mpr hx
    have := q.parts_pos hm; have hne : x ≠ 1 := fun h ↦ hq.2 (by rw [h] at hm; exact hm); omega
  · rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.rowLen_ofPartition]

/-- For `5 ≤ n`, `PM (2 * n) n = aCount (n + 1)`. -/
theorem pm_two_mul {n : ℕ} (hn : 5 ≤ n) : PM (2 * n) n = aCount (n + 1) := by
  have heq := pm_almost_half_eq_aCount_sub_card hn (i := 0) (by omega) ∅
    (Finset.empty_subset _) fun q hqA ↦ ⟨fun hbad ↦ by
      have hb := setA_bad_sort_bound hn (by omega) hqA hbad
      have hs := setA_mem_sort_props hqA
      omega, fun h ↦ by simp at h⟩
  simpa using heq

/-- For `5 ≤ n`, `PM (2 * n - 1) (n - 1) = aCount (n + 1) - 1`. -/
theorem pm_two_mul_sub_one {n : ℕ} (hn : 5 ≤ n) :
    PM (2 * n - 1) (n - 1) = aCount (n + 1) - 1 := by
  let e : (n + 1).Partition := ofList [n - 1, 2]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp; omega)
  have he_not1 : 1 ∉ e.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have he_lp : e.largestPart = n - 1 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have he_bad : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 1 - 1) = 2 * n - 1) e) := by
    refine not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega)
      (mult_addOnes (by omega) _ he_not1) ?_
    rw [frob_addOnes _ (Nat.succ_pos n) he_not1,
      frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n), he_lp,
      show e.parts.card = 2 by simp [e, ofList_parts]]
    omega
  have heA : e ∈ setA (n + 1) := mem_setA.mpr ⟨by simp [e, ofList_parts], he_not1⟩
  have heq := pm_almost_half_eq_aCount_sub_card hn (i := 1) (by omega) {e}
    (Finset.singleton_subset_iff.mpr heA) fun q hqA ↦ by
    rw [Finset.mem_singleton]
    refine ⟨fun hbad ↦ ?_, fun h ↦ h ▸ he_bad⟩
    have hb := setA_bad_sort_bound hn (by omega) hqA hbad
    have ⟨_, hsum, hlen, hge2, hlp⟩ := setA_mem_sort_props hqA
    rcases hls : q.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp [hls] at hlen
    · simp [hls] at hlen
    · have hb2 : 2 ≤ b := hge2 b (by simp [hls])
      have hsum' : a + b = n + 1 := by simpa [hls] using hsum
      have hlp' : q.largestPart = a := by rw [hlp, hls]; rfl
      have hlen' : (q.parts.sort (· ≥ ·)).length = 2 := by simp [hls]
      exact eq_ofList_of_sort _ _ (by rw [hls, show b = 2 by omega, show a = n - 1 by omega])
    · simp [hls] at hb
  simpa using heq

private theorem is_ns_addOnes_n_sub_one_two {n : ℕ} (hn : 5 ≤ n) :
    IsNumSemigroupPartition (addOnes (by omega : n + 1 + (n - 2 - 1) = 2 * n - 2)
      (ofList [n - 1, 2]
        (fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega)
        (by simp; omega))) := by
  set p := addOnes (by omega : n + 1 + (n - 2 - 1) = 2 * n - 2)
    (ofList [n - 1, 2]
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega)
      (by simp; omega))
  have hparts : p.parts =
      (([n - 1, 2] : List ℕ) : Multiset ℕ) + Multiset.replicate (n - 3) 1 := by
    rw [addOnes_parts, ofList_parts, show n - 2 - 1 = n - 3 by omega]
  have hbeta := mem_betaSet_front_replicate_ones_iff hparts
    (by simp [List.pairwise_cons]; omega)
    (fun a ha ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega)
  have hmult : mult p = n - 2 := by
    rw [mult_def, hparts, Multiset.count_add, Multiset.count_replicate_self, Multiset.coe_count,
      List.count_eq_zero.mpr (by simp; omega)]
    omega
  rw [isNumSemigroupPartition_iff_ge_mult]
  intro x hx y hy hxm hym
  rw [hmult] at hx hy
  rw [mem_numSet_iff, hbeta]
  rintro (⟨k, hk, heq⟩ | ⟨_, hle⟩)
  · simp only [List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | k
    · simp only [List.getD_cons_zero, List.length_cons, List.length_nil] at heq
      have hne1 : x ≠ n - 1 := fun h ↦ by
        rw [mem_numSet_iff, hbeta] at hxm
        apply hxm; refine Or.inl ⟨1, by simp, ?_⟩
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
        omega
      have hne2 : y ≠ n - 1 := fun h ↦ by
        rw [mem_numSet_iff, hbeta] at hym
        apply hym; refine Or.inl ⟨1, by simp, ?_⟩
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
        omega
      omega
    · simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons,
        List.length_nil] at heq
      omega
    · omega
  · omega

/-- For `5 ≤ n`, `PM (2 * n - 2) (n - 2) = aCount (n + 1) - 2`. -/
theorem pm_two_mul_sub_two {n : ℕ} (hn : 5 ≤ n) :
    PM (2 * n - 2) (n - 2) = aCount (n + 1) - 2 := by
  let e1 : (n + 1).Partition := ofList [n - 2, 3]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp; omega)
  let e2 : (n + 1).Partition := ofList [n - 3, 2, 2]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    (by simp; omega)
  have he1_not1 : 1 ∉ e1.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have he2_not1 : 1 ∉ e2.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have he1_lp : e1.largestPart = n - 2 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have he2_lp : e2.largestPart = n - 3 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have he1_bad : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 2 - 1) = 2 * n - 2) e1) := by
    refine not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega)
      (mult_addOnes (by omega) _ he1_not1) ?_
    rw [frob_addOnes _ (Nat.succ_pos n) he1_not1,
      frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n), he1_lp,
      show e1.parts.card = 2 by simp [e1, ofList_parts]]
    omega
  have he2_bad : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 2 - 1) = 2 * n - 2) e2) := by
    refine not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega)
      (mult_addOnes (by omega) _ he2_not1) ?_
    rw [frob_addOnes _ (Nat.succ_pos n) he2_not1,
      frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n), he2_lp,
      show e2.parts.card = 3 by simp [e2, ofList_parts]]
    omega
  have hne12 : e1 ≠ e2 := fun h ↦ by
    have := congrArg (fun p : (n + 1).Partition ↦ p.parts.card) h
    have hc1 : e1.parts.card = 2 := by simp [e1, ofList_parts]
    have hc2 : e2.parts.card = 3 := by simp [e2, ofList_parts]
    omega
  have hsub : ({e1, e2} : Finset (n + 1).Partition) ⊆ setA (n + 1) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact mem_setA.mpr ⟨by simp [e1, ofList_parts], he1_not1⟩
    · exact mem_setA.mpr ⟨by simp [e2, ofList_parts], he2_not1⟩
  have heq := pm_almost_half_eq_aCount_sub_card hn (i := 2) (by omega) {e1, e2} hsub fun q hqA ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hbad ↦ ?_, fun h ↦ ?_⟩
    · have hb := setA_bad_sort_bound hn (by omega) hqA hbad
      have ⟨hpair, hsum, hlen, hge2, hlp⟩ := setA_mem_sort_props hqA
      rcases hls : q.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
      · simp [hls] at hlen
      · simp [hls] at hlen
      · have hb2 : 2 ≤ b := hge2 b (by simp [hls])
        have hsum' : a + b = n + 1 := by simpa [hls] using hsum
        have hlp' : q.largestPart = a := by rw [hlp, hls]; rfl
        have hlen' : (q.parts.sort (· ≥ ·)).length = 2 := by simp [hls]
        have hb3 : b ≤ 3 := by omega
        rcases eq_or_ne b 2 with rfl | hb2'
        · have hq_eq : q = ofList [n - 1, 2]
              (fun x hx ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> omega)
              (by simp; omega) :=
            eq_ofList_of_sort _ _ (by rw [hls, show a = n - 1 by omega])
          exact absurd (hq_eq ▸ hbad) (not_not.mpr (is_ns_addOnes_n_sub_one_two hn))
        · exact Or.inl (eq_ofList_of_sort _ _
            (by rw [hls, show b = 3 by omega, show a = n - 2 by omega]))
      · have hb2 : 2 ≤ b := hge2 b (by simp [hls])
        have hc2 : 2 ≤ c := hge2 c (by simp [hls])
        have hab : b ≤ a := (List.pairwise_cons.mp (hls ▸ hpair)).1 b (by simp)
        have hbc : c ≤ b :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp (hls ▸ hpair)).2).1 c (by simp)
        have hsum' : a + b + c = n + 1 := by simpa [hls, add_assoc] using hsum
        have hlp' : q.largestPart = a := by rw [hlp, hls]; rfl
        have hlen' : (q.parts.sort (· ≥ ·)).length = 3 := by simp [hls]
        have hbc' : b = 2 ∧ c = 2 := by omega
        exact Or.inr (eq_ofList_of_sort _ _
          (by rw [hls, hbc'.1, hbc'.2, show a = n - 3 by omega]))
      · simp [hls] at hb; omega
    · rcases h with rfl | rfl <;> assumption
  rw [Finset.card_pair hne12] at heq
  exact heq

private theorem is_ns_addOnes_n_sub_three_two_two {n : ℕ} (hn : 7 ≤ n) :
    IsNumSemigroupPartition (addOnes (by omega : n + 1 + (n - 3 - 1) = 2 * n - 3)
      (ofList [n - 3, 2, 2]
        (fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega)
        (by simp; omega))) := by
  set p := addOnes (by omega : n + 1 + (n - 3 - 1) = 2 * n - 3)
    (ofList [n - 3, 2, 2]
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega)
      (by simp; omega))
  have hparts : p.parts =
      (([n - 3, 2, 2] : List ℕ) : Multiset ℕ) + Multiset.replicate (n - 4) 1 := by
    rw [addOnes_parts, ofList_parts, show n - 3 - 1 = n - 4 by omega]
  have hbeta := mem_betaSet_front_replicate_ones_iff hparts
    (by simp [List.pairwise_cons]; omega)
    (fun a ha ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega)
  have hmult : mult p = n - 3 := by
    rw [mult_def, hparts, Multiset.count_add, Multiset.count_replicate_self, Multiset.coe_count,
      List.count_eq_zero.mpr (by simp; omega)]
    omega
  rw [isNumSemigroupPartition_iff_ge_mult]
  intro x hx y hy hxm hym
  rw [hmult] at hx hy
  rw [mem_numSet_iff, hbeta]
  rintro (⟨k, hk, heq⟩ | ⟨_, hle⟩)
  · simp only [List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | _ | k
    · simp only [List.getD_cons_zero, List.length_cons, List.length_nil] at heq
      have hn1x : x ≠ n - 1 := fun h ↦ by
        rw [mem_numSet_iff, hbeta] at hxm
        apply hxm; refine Or.inl ⟨1, by simp, ?_⟩
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
        omega
      have hn2x : x ≠ n - 2 := fun h ↦ by
        rw [mem_numSet_iff, hbeta] at hxm
        apply hxm; refine Or.inl ⟨2, by simp, ?_⟩
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
        omega
      have hn1y : y ≠ n - 1 := fun h ↦ by
        rw [mem_numSet_iff, hbeta] at hym
        apply hym; refine Or.inl ⟨1, by simp, ?_⟩
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
        omega
      have hn2y : y ≠ n - 2 := fun h ↦ by
        rw [mem_numSet_iff, hbeta] at hym
        apply hym; refine Or.inl ⟨2, by simp, ?_⟩
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, List.length_nil]
        omega
      omega
    · simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons,
        List.length_nil] at heq
      omega
    · simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons,
        List.length_nil] at heq
      omega
    · omega
  · omega

private theorem not_is_ns_addOnes_front_two {n m a b : ℕ} (hsum : n + 1 + (m - 1) = 2 * n - 3)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : b ≤ a) (hfab : a + b = n + 1)
    (hma : m ≤ a) (ha_lt : a < a + m) (hne : a ≠ b + (m - 1)) :
    ¬ IsNumSemigroupPartition
      (addOnes hsum (ofList [a, b]
        (fun x hx ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega)
        (by simp; omega))) := by
  set q := ofList [a, b]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp; omega)
  set p := addOnes hsum q
  have hparts : p.parts = (([a, b] : List ℕ) : Multiset ℕ) + Multiset.replicate (m - 1) 1 := by
    rw [addOnes_parts, ofList_parts]
  have hbeta := mem_betaSet_front_replicate_ones_iff hparts
    (by simp [List.pairwise_cons]; omega)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
  have hm_mem : m ∈ numSet p := by
    rw [mem_numSet_iff, hbeta]
    rintro (⟨k, hk, heq⟩ | ⟨_, hle⟩)
    · simp only [List.length_cons, List.length_nil] at hk
      rcases k with _ | _ | k
      · simp only [List.getD_cons_zero, List.length_cons, List.length_nil] at heq; omega
      · simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons,
          List.length_nil] at heq; omega
      · omega
    · omega
  have ha_mem : a ∈ numSet p := by
    rw [mem_numSet_iff, hbeta]
    rintro (⟨k, hk, heq⟩ | ⟨_, hle⟩)
    · simp only [List.length_cons, List.length_nil] at hk
      rcases k with _ | _ | k
      · simp only [List.getD_cons_zero, List.length_cons, List.length_nil] at heq; omega
      · simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons,
          List.length_nil] at heq; omega
      · omega
    · omega
  intro hns
  have hsum_bad := hns m hm_mem a ha_mem
  rw [mem_numSet_iff, hbeta] at hsum_bad
  apply hsum_bad
  refine Or.inl ⟨0, by simp, ?_⟩
  simp only [List.getD_cons_zero, List.length_cons, List.length_nil]; omega

/-- For `7 ≤ n`, `PM (2 * n - 3) (n - 3) = aCount (n + 1) - 5`. -/
theorem pm_two_mul_sub_three {n : ℕ} (hn : 7 ≤ n) :
    PM (2 * n - 3) (n - 3) = aCount (n + 1) - 5 := by
  let e1 : (n + 1).Partition := ofList [n - 1, 2]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp; omega)
  let e2 : (n + 1).Partition := ofList [n - 2, 3]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp; omega)
  let e3 : (n + 1).Partition := ofList [n - 3, 4]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
    (by simp; omega)
  let e4 : (n + 1).Partition := ofList [n - 4, 3, 2]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    (by simp; omega)
  let e5 : (n + 1).Partition := ofList [n - 5, 2, 2, 2]
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega)
    (by simp; omega)
  have h1n : 1 ∉ e1.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have h2n : 1 ∉ e2.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have h3n : 1 ∉ e3.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have h4n : 1 ∉ e4.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have h5n : 1 ∉ e5.parts := not_mem_one_ofList _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hl3 : e3.largestPart = n - 3 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hl4 : e4.largestPart = n - 4 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have hl5 : e5.largestPart = n - 5 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hb1 : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 3 - 1) = 2 * n - 3) e1) :=
    not_is_ns_addOnes_front_two (m := n - 3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hb2 : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 3 - 1) = 2 * n - 3) e2) :=
    not_is_ns_addOnes_front_two (m := n - 3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hb3 : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 3 - 1) = 2 * n - 3) e3) := by
    refine not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega)
      (mult_addOnes (by omega) _ h3n) ?_
    rw [frob_addOnes _ (Nat.succ_pos n) h3n,
      frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n), hl3,
      show e3.parts.card = 2 by simp [e3, ofList_parts]]; omega
  have hb4 : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 3 - 1) = 2 * n - 3) e4) := by
    refine not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega)
      (mult_addOnes (by omega) _ h4n) ?_
    rw [frob_addOnes _ (Nat.succ_pos n) h4n,
      frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n), hl4,
      show e4.parts.card = 3 by simp [e4, ofList_parts]]; omega
  have hb5 : ¬ IsNumSemigroupPartition
      (addOnes (by omega : n + 1 + (n - 3 - 1) = 2 * n - 3) e5) := by
    refine not_isNumSemigroupPartition_of_frob_eq_two_mul (by omega)
      (mult_addOnes (by omega) _ h5n) ?_
    rw [frob_addOnes _ (Nat.succ_pos n) h5n,
      frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n), hl5,
      show e5.parts.card = 4 by simp [e5, ofList_parts]]; omega
  have hsub : ({e1, e2, e3, e4, e5} : Finset (n + 1).Partition) ⊆ setA (n + 1) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact mem_setA.mpr ⟨by simp [e1, ofList_parts], h1n⟩
    · exact mem_setA.mpr ⟨by simp [e2, ofList_parts], h2n⟩
    · exact mem_setA.mpr ⟨by simp [e3, ofList_parts], h3n⟩
    · exact mem_setA.mpr ⟨by simp [e4, ofList_parts], h4n⟩
    · exact mem_setA.mpr ⟨by simp [e5, ofList_parts], h5n⟩
  have heq := pm_almost_half_eq_aCount_sub_card (by omega : 5 ≤ n) (i := 3) le_rfl
    {e1, e2, e3, e4, e5} hsub fun q hqA ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hbad ↦ ?_, fun h ↦ ?_⟩
    · have hb := setA_bad_sort_bound (by omega : 5 ≤ n) (by omega) hqA hbad
      have ⟨hpair, hsum, hlen, hge2, hlp⟩ := setA_mem_sort_props hqA
      rcases hls : q.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
      · simp [hls] at hlen
      · simp [hls] at hlen
      · have hb2 : 2 ≤ b := hge2 b (by simp [hls])
        have hsum' : a + b = n + 1 := by simpa [hls] using hsum
        have hlp' : q.largestPart = a := by rw [hlp, hls]; rfl
        have hlen' : (q.parts.sort (· ≥ ·)).length = 2 := by simp [hls]
        have hb4 : b ≤ 4 := by omega
        rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl
        · exact Or.inl (eq_ofList_of_sort _ _ (by rw [hls, show a = n - 1 by omega]))
        · exact Or.inr (Or.inl (eq_ofList_of_sort _ _ (by rw [hls, show a = n - 2 by omega])))
        · exact Or.inr (Or.inr (Or.inl
            (eq_ofList_of_sort _ _ (by rw [hls, show a = n - 3 by omega]))))
      · have hb2 : 2 ≤ b := hge2 b (by simp [hls])
        have hc2 : 2 ≤ c := hge2 c (by simp [hls])
        have hab : b ≤ a := (List.pairwise_cons.mp (hls ▸ hpair)).1 b (by simp)
        have hbc : c ≤ b :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp (hls ▸ hpair)).2).1 c (by simp)
        have hsum' : a + b + c = n + 1 := by simpa [hls, add_assoc] using hsum
        have hlp' : q.largestPart = a := by rw [hlp, hls]; rfl
        have hlen' : (q.parts.sort (· ≥ ·)).length = 3 := by simp [hls]
        have hbc' : (b = 2 ∧ c = 2) ∨ (b = 3 ∧ c = 2) := by omega
        rcases hbc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hq_eq : q = ofList [n - 3, 2, 2]
              (fun x hx ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl <;> omega)
              (by simp; omega) :=
            eq_ofList_of_sort _ _ (by rw [hls, show a = n - 3 by omega])
          exact absurd (hq_eq ▸ hbad) (not_not.mpr (is_ns_addOnes_n_sub_three_two_two hn))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (eq_ofList_of_sort _ _ (by rw [hls, show a = n - 4 by omega])))))
      · have hb2 : 2 ≤ b := hge2 b (by simp [hls])
        have hc2 : 2 ≤ c := hge2 c (by simp [hls])
        have hd2 : 2 ≤ d := hge2 d (by simp [hls])
        have hsum' : a + b + c + d = n + 1 := by simpa [hls, add_assoc] using hsum
        have hlp' : q.largestPart = a := by rw [hlp, hls]; rfl
        have hlen' : (q.parts.sort (· ≥ ·)).length = 4 := by simp [hls]
        have hbcd : b = 2 ∧ c = 2 ∧ d = 2 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (eq_ofList_of_sort _ _
          (by rw [hls, hbcd.1, hbcd.2.1, hbcd.2.2, show a = n - 5 by omega])))))
      · simp [hls] at hb; omega
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hl1 : e1.largestPart = n - 1 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hl2 : e2.largestPart = n - 2 := largestPart_ofList_cons _ _ fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hcard5' : ({e1, e2, e3, e4, e5} : Finset (n + 1).Partition).card = 5 := by
    have h12 : e1 ≠ e2 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h13 : e1 ≠ e3 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h14 : e1 ≠ e4 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h15 : e1 ≠ e5 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h23 : e2 ≠ e3 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h24 : e2 ≠ e4 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h25 : e2 ≠ e5 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h34 : e3 ≠ e4 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h35 : e3 ≠ e5 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    have h45 : e4 ≠ e5 := fun h ↦ by have := congrArg Nat.Partition.largestPart h; omega
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
      Finset.card_insert_of_notMem (by simp [h34, h35]), Finset.card_pair h45]
  rw [hcard5'] at heq
  exact heq

/-! ### Multiplicity recurrence and `aCount`/`aBarCount` identity -/

/-- Decomposition of `PM n m` into `PMDist n m` and partitions with `rowLen 0 = rowLen 1`. -/
theorem card_PMSet_eq_PMDist_add_filter_eq {n m : ℕ} (hgt : m - 1 < n) :
    PM n m = PMDist n m +
      ((PMSet n m).filter fun p ↦
        (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1).card := by
  have hge2 : ∀ p ∈ PMSet n m, 2 ≤ p.parts.card := by
    intro p hp
    rw [mem_PMSet] at hp
    have hcnt : p.parts.count 1 = m - 1 := by rw [← hp.2, mult_def]; omega
    have hnon1 : ∃ x ∈ p.parts, x ≠ 1 := by
      by_contra! hall
      have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
        Multiset.eq_replicate_card.mpr hall
      have hsum : p.parts.sum = p.parts.card := by conv_lhs => rw [hrep]; simp
      have hcnt_eq : p.parts.count 1 = p.parts.card := by
        conv_lhs => rw [hrep]; rw [Multiset.count_replicate_self]
      rw [p.parts_sum] at hsum; omega
    rcases hnon1 with ⟨x, hx, hx1⟩
    rcases eq_or_ne (m - 1) 0 with hm0 | hm0
    · by_contra! hlt
      have hcard1 : p.parts.card = 1 := by
        have hpos : 0 < p.parts.card := Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hx
        omega
      obtain ⟨y, hy⟩ := Multiset.card_eq_one.mp hcard1
      have h1mem : 1 ∈ p.parts := one_mem_parts_of_isNumSemigroupPartition (by omega) hp.1
      rw [hy, Multiset.mem_singleton] at hx h1mem
      exact hx1 (hx.trans h1mem.symm)
    · have h1mem : 1 ∈ p.parts := by rw [← Multiset.count_pos]; omega
      have hmem_erase : 1 ∈ p.parts.erase x := by
        rwa [Multiset.mem_erase_of_ne hx1.symm]
      have hpos_e : 0 < (p.parts.erase x).card :=
        Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hmem_erase
      have hce := congrArg Multiset.card (Multiset.cons_erase hx)
      rw [Multiset.card_cons] at hce
      omega
  rw [PM_def, PMDist_def]
  have hsplit := Finset.card_filter_add_card_filter_not (s := PMSet n m) (fun p ↦
    2 ≤ p.parts.card ∧
      (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0)
  have h1 : (PMSet n m).filter (fun p ↦ 2 ≤ p.parts.card ∧
      (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0) =
      PMDistSet n m := rfl
  have h2 : (PMSet n m).filter (fun p ↦ ¬ (2 ≤ p.parts.card ∧
      (YoungDiagram.ofPartition p).rowLen 1 < (YoungDiagram.ofPartition p).rowLen 0)) =
      (PMSet n m).filter (fun p ↦
        (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1) := by
    ext p
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, heq⟩ ↦ ⟨hp, fun h ↦ by omega⟩⟩
    have hc := hge2 p hp
    have hanti := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (by omega)
    omega
  rw [h1, h2] at hsplit
  exact hsplit.symm

private theorem card_filter_eq_rowLen_eq_aBarCount {n m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hsum : r + (m - 1) = n) (hlt : ∀ q ∈ setABar r, frob q + (m - 1) < 2 * m) :
    ((PMSet n m).filter fun p ↦
      (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1).card =
      aBarCount r := by
  rw [aBarCount_def]
  refine Finset.card_bij
    (fun p hp ↦ removeOnes (by omega : n - (m - 1) = r) p (by
      rw [Finset.mem_filter, mem_PMSet] at hp
      rw [← hp.1.2, mult_def]; omega))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
  · rw [Finset.mem_filter, mem_PMSet] at hp
    rcases hp with ⟨⟨_, hmult⟩, hrow_eq⟩
    have hcnt : p.parts.count 1 = m - 1 := by rw [← hmult, mult_def]; omega
    set q := removeOnes (by omega : n - (m - 1) = r) p hcnt.ge
    have hq1 : 1 ∉ q.parts := removeOnes_notMem_one _ hcnt
    have hp_eq : p = addOnes hsum q := by
      apply Nat.Partition.ext
      rw [addOnes_parts, removeOnes_parts]
      exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hcnt.ge)).symm
    have hp_card : 2 ≤ p.parts.card := by
      have hmem := Nat.Partition.largestPart_mem_parts hr q
      have hge2 : 2 ≤ q.largestPart := by
        have := q.parts_pos hmem; have hne : q.largestPart ≠ 1 := fun h ↦ hq1 (h ▸ hmem); omega
      have hpL : 2 ≤ p.largestPart := by
        rw [hp_eq, largestPart_addOnes hsum hr hq1]; exact hge2
      by_contra! hlt_c
      have hrow1_0 : (YoungDiagram.ofPartition p).rowLen 1 = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le
          (by rw [YoungDiagram.colLen_zero_ofPartition]; omega)
      rw [hrow1_0, ← Nat.Partition.largestPart_eq_rowLen_zero] at hrow_eq
      omega
    have hcntL_p : 2 ≤ p.parts.count p.largestPart :=
      (rowLen_zero_eq_rowLen_one_iff hp_card).mp hrow_eq
    have hcntL_q : 2 ≤ q.parts.count q.largestPart := by
      rwa [hp_eq, count_largestPart_addOnes hsum hr hq1] at hcntL_p
    exact mem_setABar.mpr ⟨hcntL_q.trans (Multiset.count_le_card _ _), hq1, hcntL_q⟩
  · exact removeOnes_inj heq
  · have hq' := mem_setABar.mp hq
    rcases hq' with ⟨hq_card, hq1, hq_lp⟩
    let p := addOnes hsum q
    have hp_mult : mult p = m := mult_addOnes hm hsum hq1
    have hp_ns : IsNumSemigroupPartition p := by
      refine isNumSemigroupPartition_of_frob_lt_two_mul_mult ?_
      rw [frob_addOnes hsum hr hq1, hp_mult]
      exact hlt q hq
    have hp_card : 2 ≤ p.parts.card := by rw [addOnes_parts, Multiset.card_add]; omega
    have hp_lp : 2 ≤ p.parts.count p.largestPart := by
      rwa [count_largestPart_addOnes hsum hr hq1]
    have hp_row : (YoungDiagram.ofPartition p).rowLen 0 =
        (YoungDiagram.ofPartition p).rowLen 1 :=
      (rowLen_zero_eq_rowLen_one_iff hp_card).mpr hp_lp
    refine ⟨p, Finset.mem_filter.mpr ⟨mem_PMSet.mpr ⟨hp_ns, hp_mult⟩, hp_row⟩, ?_⟩
    apply Nat.Partition.ext
    rw [removeOnes_parts, addOnes_parts, add_tsub_cancel_right]

/-- For `2 * j + 2 ≤ n`,
`PM (2 * n - j) (n - j) = PM (2 * (n - 1) - j) ((n - 1) - j) + aBarCount (n + 1)`. -/
theorem pm_recurrence_add {j n : ℕ} (hn : 2 * j + 2 ≤ n) :
    PM (2 * n - j) (n - j) =
      PM (2 * (n - 1) - j) ((n - 1) - j) + aBarCount (n + 1) := by
  have h1 := card_PMSet_eq_PMDist_add_filter_eq (n := 2 * n - j) (m := n - j) (by omega)
  have h2 : PM (2 * (n - 1) - j) ((n - 1) - j) = PMDist (2 * n - j) (n - j) := by
    have heq := pm_eq_pmDist (n := 2 * (n - 1) - j) (j := (n - 1) - j)
      (by omega) (by omega) (by omega)
    rw [show 2 * (n - 1) - j + 2 = 2 * n - j by omega,
      show (n - 1) - j + 1 = n - j by omega] at heq
    exact heq
  have h3 : ((PMSet (2 * n - j) (n - j)).filter fun p ↦
      (YoungDiagram.ofPartition p).rowLen 0 = (YoungDiagram.ofPartition p).rowLen 1).card =
      aBarCount (n + 1) := by
    refine card_filter_eq_rowLen_eq_aBarCount (Nat.succ_pos n) (by omega) (by omega) fun q hq ↦ ?_
    rw [mem_setABar] at hq
    rcases hq with ⟨hq_card, hq1, hq_lp⟩
    have hsum := sum_two_mul_largestPart_add_two_mul_card_sub_two_le q hq1 hq_lp
    rw [frob_eq_largestPart_add_card_sub_one (Nat.succ_pos n)]
    omega
  rw [h1, h2, h3]

/-- For `2 * j + 2 ≤ n`,
`PM (2 * n - j) (n - j) - PM (2 * (n - 1) - j) ((n - 1) - j) = aBarCount (n + 1)`. -/
theorem pm_recurrence {j n : ℕ} (hn : 2 * j + 2 ≤ n) :
    PM (2 * n - j) (n - j) - PM (2 * (n - 1) - j) ((n - 1) - j) = aBarCount (n + 1) := by
  rw [pm_recurrence_add hn, Nat.add_sub_cancel_left]

/-! ### Identity relating `aCount` and `aBarCount` -/

private theorem largestPart_ge_three_of_setA_sdiff_setABar {n : ℕ} {q : (n + 1).Partition}
    (hq : q ∈ setA (n + 1) \ setABar (n + 1)) :
    3 ≤ q.largestPart ∧ q.parts.count q.largestPart = 1 := by
  rw [Finset.mem_sdiff, mem_setA, mem_setABar] at hq
  have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos n) q
  have hcpos := Multiset.count_pos.mpr hmem
  have huniq : q.parts.count q.largestPart = 1 := by
    by_contra hne
    exact hq.2 ⟨hq.1.1, hq.1.2, by omega⟩
  have hL3 : 3 ≤ q.largestPart := by
    by_contra! hlt
    have := q.parts_pos hmem
    have hne1 : q.largestPart ≠ 1 := fun h ↦ hq.1.2 (by rw [h] at hmem; exact hmem)
    have hL2 : q.largestPart = 2 := by omega
    have hall2 : ∀ x ∈ q.parts, x = 2 := fun x hx ↦ by
      have := q.parts_pos hx
      have hne : x ≠ 1 := fun h ↦ hq.1.2 (by rw [h] at hx; exact hx)
      have := Nat.Partition.le_largestPart_of_mem hx; omega
    have hcnt2 : q.parts.count 2 = q.parts.card := by
      have hrep := Multiset.eq_replicate_card.mpr hall2
      conv_lhs => rw [hrep]; rw [Multiset.count_replicate_self]
    rw [hL2] at huniq
    have := hq.1.1
    omega
  exact ⟨hL3, huniq⟩

private def stepDownA {n : ℕ} (q : (n + 1).Partition)
    (hq : q ∈ setA (n + 1) \ setABar (n + 1)) : n.Partition where
  parts := (q.parts.erase q.largestPart) + {q.largestPart - 1}
  parts_pos hi := by
    have hL3 := (largestPart_ge_three_of_setA_sdiff_setABar hq).1
    rcases Multiset.mem_add.mp hi with h | h
    · exact q.parts_pos (Multiset.mem_of_mem_erase h)
    · rw [Multiset.mem_singleton.mp h]; omega
  parts_sum := by
    have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos n) q
    have hL1 : 1 ≤ q.largestPart := q.parts_pos hmem
    have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_cons, q.parts_sum] at hsum
    simp only [Multiset.sum_add, Multiset.sum_singleton]
    omega

/-- For every `n : ℕ`, `aCount (n + 1) = aCount n + aBarCount (n + 1)`. -/
theorem aCount_succ_eq_add (n : ℕ) : aCount (n + 1) = aCount n + aBarCount (n + 1) := by
  have hsub : setABar (n + 1) ⊆ setA (n + 1) := fun p hp ↦ by
    rw [mem_setABar] at hp; exact mem_setA.mpr ⟨hp.1, hp.2.1⟩
  rw [aCount_def, aCount_def, aBarCount_def, ← Finset.card_sdiff_add_card_eq_card hsub]
  congr 1
  refine Finset.card_bij (fun q hq ↦ stepDownA q hq)
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · have hq_mem := hq
    rw [Finset.mem_sdiff, mem_setA] at hq_mem
    have hL3 := (largestPart_ge_three_of_setA_sdiff_setABar hq).1
    have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos n) q
    rw [mem_setA]
    refine ⟨?_, ?_⟩
    · change 2 ≤ ((q.parts.erase q.largestPart) + {q.largestPart - 1}).card
      have hce := congrArg Multiset.card (Multiset.cons_erase hmem)
      rw [Multiset.card_cons] at hce
      rw [Multiset.card_add, Multiset.card_singleton]; omega
    · change 1 ∉ (q.parts.erase q.largestPart) + {q.largestPart - 1}
      rw [Multiset.mem_add, not_or]
      refine ⟨fun h ↦ hq_mem.1.2 (Multiset.mem_of_mem_erase h), fun h ↦ ?_⟩
      rw [Multiset.mem_singleton] at h; omega
  · have ⟨hL3₁, huniq₁⟩ := largestPart_ge_three_of_setA_sdiff_setABar hq₁
    have ⟨hL3₂, huniq₂⟩ := largestPart_ge_three_of_setA_sdiff_setABar hq₂
    have hlp_eq : ∀ (q : (n + 1).Partition) (hq : q ∈ setA (n + 1) \ setABar (n + 1)),
        (stepDownA q hq).largestPart = q.largestPart - 1 := by
      intro q hq'
      have ⟨h3, huniq⟩ := largestPart_ge_three_of_setA_sdiff_setABar hq'
      rw [Nat.Partition.largestPart_eq_iff (by omega : 0 < q.largestPart - 1)]
      change q.largestPart - 1 ∈ (q.parts.erase q.largestPart) + {q.largestPart - 1} ∧
        ∀ a ∈ (q.parts.erase q.largestPart) + {q.largestPart - 1}, a ≤ q.largestPart - 1
      refine ⟨Multiset.mem_add.mpr (Or.inr (by simp)), fun a ha ↦ ?_⟩
      rcases Multiset.mem_add.mp ha with h | h
      · have hne : a ≠ q.largestPart := fun h' ↦ by
          rw [h'] at h
          have hc := Multiset.count_pos.mpr h
          rw [Multiset.count_erase_self] at hc; omega
        have := Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase h)
        omega
      · rw [Multiset.mem_singleton.mp h]
    have hL_eq : q₁.largestPart = q₂.largestPart := by
      have h1 := hlp_eq q₁ hq₁
      have h2 := hlp_eq q₂ hq₂
      rw [heq] at h1
      omega
    have hparts : (stepDownA q₁ hq₁).parts = (stepDownA q₂ hq₂).parts :=
      congrArg Nat.Partition.parts heq
    change (q₁.parts.erase q₁.largestPart) + {q₁.largestPart - 1} =
      (q₂.parts.erase q₂.largestPart) + {q₂.largestPart - 1} at hparts
    rw [hL_eq] at hparts
    apply Nat.Partition.ext
    rw [← Multiset.cons_erase (Nat.Partition.largestPart_mem_parts (Nat.succ_pos n) q₁),
      ← Multiset.cons_erase (Nat.Partition.largestPart_mem_parts (Nat.succ_pos n) q₂),
      hL_eq, add_right_cancel hparts]
  · rw [mem_setA] at hp
    have hn0 : 0 < n := by
      by_contra! h0
      have hn0' : n = 0 := by omega
      subst hn0'
      have := p.card_parts_le; omega
    have hpos := Nat.Partition.largestPart_pos hn0 p
    have hmem := Nat.Partition.largestPart_mem_parts hn0 p
    let q : (n + 1).Partition :=
      { parts := (p.parts.erase p.largestPart) + {p.largestPart + 1}
        parts_pos := fun hi ↦ by
          rcases Multiset.mem_add.mp hi with h | h
          · exact p.parts_pos (Multiset.mem_of_mem_erase h)
          · rw [Multiset.mem_singleton.mp h]; exact Nat.succ_pos _
        parts_sum := by
          have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
          rw [Multiset.sum_cons, p.parts_sum] at hsum
          simp only [Multiset.sum_add, Multiset.sum_singleton]; omega }
    have hq_lp : q.largestPart = p.largestPart + 1 := by
      rw [Nat.Partition.largestPart_eq_iff (Nat.succ_pos p.largestPart)]
      refine ⟨Multiset.mem_add.mpr (Or.inr (by simp)), fun a ha ↦ ?_⟩
      rcases Multiset.mem_add.mp ha with h | h
      · exact (Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase h)).trans (by omega)
      · rw [Multiset.mem_singleton.mp h]
    have hq_cnt : q.parts.count q.largestPart = 1 := by
      rw [hq_lp]
      change ((p.parts.erase p.largestPart) + {p.largestPart + 1}).count (p.largestPart + 1) = 1
      have hnot : p.largestPart + 1 ∉ p.parts.erase p.largestPart := fun h ↦ by
        have := Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase h); omega
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, zero_add, Multiset.count_singleton]
      simp
    have hq_card : 2 ≤ q.parts.card := by
      have := congrArg Multiset.card (Multiset.cons_erase hmem)
      rw [Multiset.card_cons] at this
      change ((p.parts.erase p.largestPart) + {p.largestPart + 1}).card ≥ 2
      rw [Multiset.card_add, Multiset.card_singleton]; omega
    have hq1 : 1 ∉ q.parts := by
      change 1 ∉ (p.parts.erase p.largestPart) + {p.largestPart + 1}
      rw [Multiset.mem_add, not_or]
      refine ⟨fun h ↦ hp.2 (Multiset.mem_of_mem_erase h), fun h ↦ ?_⟩
      rw [Multiset.mem_singleton] at h; omega
    refine ⟨q, Finset.mem_sdiff.mpr ⟨mem_setA.mpr ⟨hq_card, hq1⟩,
      fun h ↦ by rw [mem_setABar] at h; have := hq_cnt; omega⟩, ?_⟩
    apply Nat.Partition.ext
    change (q.parts.erase q.largestPart) + {q.largestPart - 1} = p.parts
    rw [hq_lp, Nat.add_sub_cancel]
    have he : q.parts.erase (p.largestPart + 1) = p.parts.erase p.largestPart := by
      change (p.parts.erase p.largestPart + {p.largestPart + 1}).erase (p.largestPart + 1) =
        p.parts.erase p.largestPart
      rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
    rw [he, add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]

/-- For every `n : ℕ`, `aCount (n + 1) - aCount n = aBarCount (n + 1)`. -/
theorem aCount_succ_sub_aCount (n : ℕ) : aCount (n + 1) - aCount n = aBarCount (n + 1) := by
  rw [aCount_succ_eq_add n, Nat.add_sub_cancel_left]

end Papers.arxiv_2302_08391
