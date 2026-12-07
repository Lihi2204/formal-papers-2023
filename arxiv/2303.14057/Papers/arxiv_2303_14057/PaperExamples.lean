module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.StretchedSpecializations

/-!
# Concrete Paper Examples (Sections 1–3)

Formalization of the concrete examples from Engbers, Galvin, and Smyth, *"Reciprocals of thinned
exponential series"* ([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2),
`4-arxiv-submission-2.tex`), complementing `involutionR2_example_Icc6`,
`involutionR2_example_Icc9` (`InvolutionR2.lean`), `example_3_14_weightR2_repaired`
(`SpecializationsR2.lean`), and `involutionStretched_example_b3`, `involutionStretched_example_r6`
(`StretchedEquivariance.lean`).

## Main declarations & source correspondence (`4-arxiv-submission-2.tex`)
- **Example 1.3 (ll. 140–144)**: `example_1_3_interval`, `example_1_3_four_intervals`.
- **Example 2.1, items 1 & 2 (ll. 248–254)**: `example_2_1_items_1_and_2`.
- **Example 3.1, Cases A–E (ll. 321–336)**: `example_3_1_cases`.
- **Example 3.7 (ll. 428–440)**: `example_3_7_six_factorial_coeff`.
- **Example 3.11 (ll. 463–465)**: `example_3_11_perm_weight`.
- **Example 3.13 (ll. 500–518)**: `example_3_13_fixed_partitions`.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### Section 1 & Section 2 Examples (Examples 1.3 and 2.1) -/

section Examples1And2

/-- For `1 ≤ m`, the odd/even partition of `{1, ..., 2m - 1}` is odd-ended, with unique bottom
element `1` and unique top element `2m - 1`. -/
theorem example_1_3_interval {m : ℕ} (hm : 1 ≤ m) :
    let A : Set ℕ := oddPosSet ∩ Set.Icc 1 (2 * m - 1)
    let B : Set ℕ := evenPosSet ∩ Set.Icc 1 (2 * m - 1)
    IsOddEnded A B ∧ {x : ℕ | isBottom A B x} = {1} ∧
      {x : ℕ | isTop A B x} = {2 * m - 1} := by
  intro A B
  have hAB : A ∪ B = Set.Icc 1 (2 * m - 1) := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun h ↦ h.elim And.right And.right, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    rcases Nat.even_or_odd x with hev | hodd
    · exact Or.inr ⟨⟨hev, by omega⟩, hx1, hx2⟩
    · exact Or.inl ⟨hodd, hx1, hx2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isOddEnded_iff]; intro n hn ⟨k, hk⟩
    simp only [hAB, Set.mem_Icc] at hn ⊢; omega
  · ext x; simp only [Set.mem_ofPred_eq, isBottom_iff_union, hAB, Set.mem_Icc,
      Set.mem_singleton_iff, not_and_or, not_le]; omega
  · ext x; simp only [Set.mem_ofPred_eq, isTop_iff_union, hAB, Set.mem_Icc,
      Set.mem_singleton_iff, not_and_or, not_le]; omega

/-- The odd/even partition of `{1} ∪ {5} ∪ [9, 13] ∪ [19, ∞)` is odd-ended with four maximal
intervals, bottom elements `{1, 5, 9, 19}`, and top elements `{1, 5, 13}`. -/
theorem example_1_3_four_intervals :
    let S : Set ℕ := {1} ∪ {5} ∪ Set.Icc 9 13 ∪ Set.Ici 19
    let A : Set ℕ := oddPosSet ∩ S
    let B : Set ℕ := evenPosSet ∩ S
    IsOddEnded A B ∧ {x : ℕ | isBottom A B x} = {1, 5, 9, 19} ∧
      {x : ℕ | isTop A B x} = {1, 5, 13} := by
  intro S A B
  have hS_iff : ∀ x, x ∈ S ↔ x = 1 ∨ x = 5 ∨ (9 ≤ x ∧ x ≤ 13) ∨ 19 ≤ x := fun x ↦ by
    simp only [S, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc, Set.mem_Ici, or_assoc]
  have hAB : A ∪ B = S := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hxS ↦ ?_⟩
    have hx1 : 1 ≤ x := by
      have hx' := (hS_iff x).mp hxS
      rcases hx' with rfl | rfl | ⟨h1, _⟩ | h1 <;> omega
    rcases Nat.even_or_odd x with hev | hodd
    · exact Or.inr ⟨⟨hev, by omega⟩, hxS⟩
    · exact Or.inl ⟨hodd, hxS⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isOddEnded_iff]; intro n hn ⟨k, hk⟩
    simp only [hAB, hS_iff] at hn ⊢; omega
  · ext x; simp only [Set.mem_ofPred_eq, isBottom_iff_union, hAB, hS_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and_or, not_le]; omega
  · ext x; simp only [Set.mem_ofPred_eq, isTop_iff_union, hAB, hS_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and_or, not_le]; omega

private lemma sort_toFinset_of_nodup_pairwise {l : List ℕ} (hnd : l.Nodup)
    (hpw : l.Pairwise (· ≤ ·)) : l.toFinset.sort (· ≤ ·) = l :=
  (List.toFinset_sort (· ≤ ·) hnd).mpr hpw

/-- For `A = {1, 3}`, `B = {2}`, and `n = 9`, `involutionR2 A B` pairs `234/6/1/57/89` with
`234/6/1/57/8/9` (both having sorted underlying word `[2, 3, 4, 6, 1, 5, 7, 8, 9]`), and pairs
`234/1/56/78/9` with `234/1/56/789`. -/
theorem example_2_1_items_1_and_2 :
    let A : Set ℕ := {1, 3}; let B : Set ℕ := {2}
    let P₁ : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{2, 3, 4}, {6}, {1}, {5, 7}, {8, 9}], by decide, by decide, by decide⟩
    let P₁' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{2, 3, 4}, {6}, {1}, {5, 7}, {8}, {9}], by decide, by decide, by decide⟩
    let P₂ : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{2, 3, 4}, {1}, {5, 6}, {7, 8}, {9}], by decide, by decide, by decide⟩
    let P₂' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{2, 3, 4}, {1}, {5, 6}, {7, 8, 9}], by decide, by decide, by decide⟩
    involutionR2 A B P₁ = P₁' ∧ involutionR2 A B P₁' = P₁ ∧
      P₁.sortedUnderlying = [2, 3, 4, 6, 1, 5, 7, 8, 9] ∧
      P₁'.sortedUnderlying = [2, 3, 4, 6, 1, 5, 7, 8, 9] ∧
      involutionR2 A B P₂ = P₂' ∧ involutionR2 A B P₂' = P₂ := by
  intro A B P₁ P₁' P₂ P₂'
  have hmem1 : ∀ {n : ℕ}, n = 1 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inl (Or.inl rfl)
  have hmem2 : ∀ {n : ℕ}, n = 2 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inr rfl
  have hmem3 : ∀ {n : ℕ}, n = 3 → n ∈ A ∪ B := by rintro _ rfl; exact Or.inl (Or.inr rfl)
  have hs234 : ({2, 3, 4} : Finset ℕ).sort (· ≤ ·) = [2, 3, 4] :=
    sort_toFinset_of_nodup_pairwise (l := [2, 3, 4]) (by decide) (by decide)
  have hs57 : ({5, 7} : Finset ℕ).sort (· ≤ ·) = [5, 7] :=
    sort_toFinset_of_nodup_pairwise (l := [5, 7]) (by decide) (by decide)
  have hs89 : ({8, 9} : Finset ℕ).sort (· ≤ ·) = [8, 9] :=
    sort_toFinset_of_nodup_pairwise (l := [8, 9]) (by decide) (by decide)
  have hsu₁ : P₁.sortedUnderlying = [2, 3, 4, 6, 1, 5, 7, 8, 9] := by
    rw [OrderedSetPartition.sortedUnderlying_def]
    simp only [P₁, List.flatMap_cons, List.flatMap_nil, List.append_nil, Finset.sort_singleton,
      hs234, hs57, hs89]
    rfl
  have hfix₁ : involutionR2 A B P₁ = P₁' := by
    ext1; rw [involutionR2_caseD A B (by decide) (by decide) (hmem1 (by decide)),
      OrderedSetPartition.blocks_splitLast]; decide
  refine ⟨hfix₁, ?_, hsu₁, ?_, ?_, ?_⟩
  · ext1; rw [involutionR2_caseA A B (by decide) (by decide) (by decide) (hmem2 (by decide)),
      OrderedSetPartition.blocks_mergeLast]; decide
  · rw [← hfix₁, sortedUnderlying_involutionR2 A B P₁, hsu₁]
  · ext1; rw [involutionR2_caseA A B (by decide) (by decide) (by decide) (hmem3 (by decide)),
      OrderedSetPartition.blocks_mergeLast]; decide
  · ext1; rw [involutionR2_caseD A B (by decide) (by decide) (hmem2 (by decide)),
      OrderedSetPartition.blocks_splitLast]; decide

end Examples1And2

/-! ### Section 3 Examples (Examples 3.1, 3.7, 3.11, and 3.13) -/

section Section3Examples

/-- Concrete `involutionR2` transitions on `[9]` witnessing Cases A, B, C (both freeze skip and
block skip contrast), D, and E. -/
theorem example_3_1_cases :
    let A₁ : Set ℕ := {1, 3}; let B₁ : Set ℕ := {2}
    let A₂ : Set ℕ := {1, 3, 5}; let B₂ : Set ℕ := {4}
    let P_A : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 2, 3, 5, 6, 9}, {4, 7}, {8}], by decide, by decide, by decide⟩
    let P_A' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 2, 3, 5, 6, 9}, {4, 7, 8}], by decide, by decide, by decide⟩
    let P_B : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 2, 3, 5, 6, 9}, {4, 8}, {7}], by decide, by decide, by decide⟩
    let P_B' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 2, 3, 5, 6, 9}, {4}, {8}, {7}], by decide, by decide, by decide⟩
    let P_C : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 3, 5}, {2, 8}, {4, 6, 7}, {9}], by decide, by decide, by decide⟩
    let P_C' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 3, 5}, {2}, {8}, {4, 6, 7}, {9}], by decide, by decide, by decide⟩
    let P_C1 : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 2, 3, 6, 9}, {4, 5, 8}, {7}], by decide, by decide, by decide⟩
    let P_C1' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 2, 3, 6, 9}, {4, 5}, {8}, {7}], by decide, by decide, by decide⟩
    let P_D : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 4, 5, 7}, {3}, {2, 6, 8, 9}], by decide, by decide, by decide⟩
    let P_D' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 4, 5, 7}, {3}, {2, 6, 8}, {9}], by decide, by decide, by decide⟩
    let P_E : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 3, 5, 7, 8}, {4}, {2, 6, 9}], by decide, by decide, by decide⟩
    let P_E' : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{1, 3, 5, 7}, {8}, {4}, {2, 6, 9}], by decide, by decide, by decide⟩
    involutionR2 A₁ B₁ P_A = P_A' ∧ involutionR2 A₁ B₁ P_B = P_B' ∧
      involutionR2 A₁ B₁ P_C = P_C' ∧ involutionR2 A₁ B₁ P_C1 = P_C1' ∧
      involutionR2 A₂ B₂ P_D = P_D' ∧ involutionR2 A₂ B₂ P_E = P_E' := by
  intro A₁ B₁ A₂ B₂ P_A P_A' P_B P_B' P_C P_C' P_C1 P_C1' P_D P_D' P_E P_E'
  have h1_1 : ∀ {n : ℕ}, n = 1 → n ∈ A₁ ∪ B₁ := by rintro _ rfl; exact Or.inl (Or.inl rfl)
  have h1_2 : ∀ {n : ℕ}, n = 2 → n ∈ A₁ ∪ B₁ := by rintro _ rfl; exact Or.inr rfl
  have h1_3 : ∀ {n : ℕ}, n = 3 → n ∈ A₁ ∪ B₁ := by rintro _ rfl; exact Or.inl (Or.inr rfl)
  have hn1_4 : ∀ {n : ℕ}, n = 4 → n ∉ A₁ ∪ B₁ := by rintro _ rfl; simp [A₁, B₁]
  have h2_3 : ∀ {n : ℕ}, n = 3 → n ∈ A₂ ∪ B₂ := by
    rintro _ rfl; exact Or.inl (Or.inr (Or.inl rfl))
  have h2_4 : ∀ {n : ℕ}, n = 4 → n ∈ A₂ ∪ B₂ := by rintro _ rfl; exact Or.inr rfl
  have hn2_2 : ∀ {n : ℕ}, n = 2 → n ∉ A₂ ∪ B₂ := by rintro _ rfl; simp [A₂, B₂]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext1; rw [involutionR2_caseA A₁ B₁ (by decide) (by decide) (by decide) (h1_3 (by decide)),
      OrderedSetPartition.blocks_mergeLast]; decide
  · ext1; refine (blocks_involutionR2_caseB A₁ B₁ (by decide) (by decide) (by decide)).trans ?_
    rw [involutionR2_caseD A₁ B₁ (P := P_B.dropLast (by decide)) (by decide) (by decide)
      (h1_1 (by decide)), OrderedSetPartition.blocks_splitLast]; decide
  · ext1; refine (blocks_involutionR2_caseC A₁ B₁ (by decide) (by decide) (by decide)
      (hn1_4 (by decide))).trans ?_
    rw [involutionR2_caseD A₁ B₁ (P := (P_C.dropLast (by decide)).dropLast (by decide))
      (by decide) (by decide) (h1_1 (by decide)), OrderedSetPartition.blocks_splitLast]; decide
  · ext1; refine (blocks_involutionR2_caseB A₁ B₁ (by decide) (by decide) (by decide)).trans ?_
    rw [involutionR2_caseD A₁ B₁ (P := P_C1.dropLast (by decide)) (by decide) (by decide)
      (h1_2 (by decide)), OrderedSetPartition.blocks_splitLast]; decide
  · ext1; rw [involutionR2_caseD A₂ B₂ (by decide) (by decide) (h2_3 (by decide)),
      OrderedSetPartition.blocks_splitLast]; decide
  · ext1; refine (blocks_involutionR2_caseE A₂ B₂ (by decide) (by decide)
      (hn2_2 (by decide))).trans ?_
    rw [blocks_involutionR2_caseB A₂ B₂ (P := P_E.dropLast (by decide))
      (by decide) (by decide) (by decide),
      involutionR2_caseD A₂ B₂ (P := (P_E.dropLast (by decide)).dropLast (by decide))
        (by decide) (by decide) (h2_4 (by decide)), OrderedSetPartition.blocks_splitLast]; decide

private lemma isGoodRunSizes_one_three_iff (K : List ℕ) :
    IsGoodRunSizes ({1, 3} : Set ℕ) (∅ : Set ℕ) K ↔ ∀ k ∈ K, k = 1 ∨ k = 3 := by
  have htop1 : isTop ({1, 3} : Set ℕ) ∅ 1 := ⟨Or.inl (Or.inl rfl), by simp⟩
  have hbot1 : isBottom ({1, 3} : Set ℕ) ∅ 1 := isBottom_one (Or.inl rfl)
  have htop3 : isTop ({1, 3} : Set ℕ) ∅ 3 := ⟨Or.inl (Or.inr rfl), by simp⟩
  have hbot3 : isBottom ({1, 3} : Set ℕ) ∅ 3 := ⟨Or.inl (Or.inr rfl), by omega, Or.inr (by simp)⟩
  rw [isGoodRunSizes_iff]
  refine ⟨fun ⟨h1, _, _⟩ k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, fun i hi _ hnb ↦ ?_,
    fun i hi _ hnt _ ↦ ?_⟩⟩
  · rcases h1 k hk with rfl | ht | hb
    · exact Or.inl rfl
    · rcases (isTop_iff_union.mp ht).1 with (rfl | rfl) | h0
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp at h0
    · rcases (isBottom_iff_union.mp hb).1 with (rfl | rfl) | h0
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp at h0
  · rcases h k hk with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl htop3)
  · rcases h K[i] (List.getElem_mem hi) with hEq | hEq
    · exact False.elim (hnb (hEq ▸ hbot1))
    · exact False.elim (hnb (hEq ▸ hbot3))
  · rcases h K[i] (List.getElem_mem (by omega : i < K.length)) with hEq | hEq
    · exact False.elim (hnt (hEq ▸ htop1))
    · exact False.elim (hnt (hEq ▸ htop3))

private lemma weightR2_one_three_three : weightR2 ({1, 3} : Set ℕ) (∅ : Set ℕ) 3 = 2 := by
  rw [weightR2_def]
  have hset : (@Finset.filter _ (IsGoodRunSizes ({1, 3} : Set ℕ) ∅)
      (fun K ↦ Classical.propDecidable (IsGoodRunSizes ({1, 3} : Set ℕ) ∅ K))
      (posCompositions 3)) = {[1, 1, 1], [3]} := by
    ext K; simp only [Finset.mem_filter, mem_posCompositions_iff, isGoodRunSizes_one_three_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hpos, hsum⟩, h13⟩
      rcases K with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · simp at hsum
      · simp only [List.sum_singleton] at hsum; subst hsum; exact Or.inr rfl
      · have ha := h13 a List.mem_cons_self
        have hb := h13 b (List.mem_cons_of_mem a List.mem_cons_self)
        simp only [List.sum_cons, List.sum_nil] at hsum; omega
      · have ha := hpos a List.mem_cons_self
        have hb := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
        have hc := hpos c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
        simp only [List.sum_cons, List.sum_nil] at hsum
        have : a = 1 ∧ b = 1 ∧ c = 1 := by omega
        rcases this with ⟨rfl, rfl, rfl⟩; exact Or.inl rfl
      · have ha := hpos a List.mem_cons_self
        have hb := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
        have hc := hpos c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
        have hd := hpos d (List.mem_cons_of_mem a (List.mem_cons_of_mem b
          (List.mem_cons_of_mem c List.mem_cons_self)))
        simp only [List.sum_cons] at hsum; omega
    · rintro (rfl | rfl) <;> refine ⟨⟨?_, by decide⟩, ?_⟩ <;> intro k hk <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega
  rw [hset]; decide

private lemma weightR2_one_three_four : weightR2 ({1, 3} : Set ℕ) (∅ : Set ℕ) 4 = 3 := by
  rw [weightR2_def]
  have hset : (@Finset.filter _ (IsGoodRunSizes ({1, 3} : Set ℕ) ∅)
      (fun K ↦ Classical.propDecidable (IsGoodRunSizes ({1, 3} : Set ℕ) ∅ K))
      (posCompositions 4)) = {[1, 1, 1, 1], [3, 1], [1, 3]} := by
    ext K; simp only [Finset.mem_filter, mem_posCompositions_iff, isGoodRunSizes_one_three_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hpos, hsum⟩, h13⟩
      rcases K with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
      · simp at hsum
      · have ha := h13 a List.mem_cons_self; simp at hsum; omega
      · have ha := h13 a List.mem_cons_self
        have hb := h13 b (List.mem_cons_of_mem a List.mem_cons_self)
        simp only [List.sum_cons, List.sum_nil] at hsum
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      · have ha := h13 a List.mem_cons_self
        have hb := h13 b (List.mem_cons_of_mem a List.mem_cons_self)
        have hc := h13 c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
        simp only [List.sum_cons, List.sum_nil] at hsum
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          simp_all
      · have ha := hpos a List.mem_cons_self
        have hb := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
        have hc := hpos c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
        have hd := hpos d (List.mem_cons_of_mem a (List.mem_cons_of_mem b
          (List.mem_cons_of_mem c List.mem_cons_self)))
        simp only [List.sum_cons, List.sum_nil] at hsum
        have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inl rfl
      · have ha := hpos a List.mem_cons_self
        have hb := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
        have hc := hpos c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
        have hd := hpos d (List.mem_cons_of_mem a (List.mem_cons_of_mem b
          (List.mem_cons_of_mem c List.mem_cons_self)))
        have he := hpos e (List.mem_cons_of_mem a (List.mem_cons_of_mem b
          (List.mem_cons_of_mem c (List.mem_cons_of_mem d List.mem_cons_self))))
        simp only [List.sum_cons] at hsum; omega
    · rintro (rfl | rfl | rfl) <;> refine ⟨⟨?_, by decide⟩, ?_⟩ <;> intro k hk <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> omega
  rw [hset]; decide

private lemma coeff_thinnedExp_one_three_six_eq :
    PowerSeries.coeff 6 (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ {1, 3} ∅) 1) =
      61 / 36 := by
  let F : PowerSeries ℚ := PowerSeries.thinnedExp ℚ {1, 3} ∅
  let U := PowerSeries.invOfUnit F 1
  have hF : F = 1 - PowerSeries.X - PowerSeries.C (1 / 6 : ℚ) * PowerSeries.X ^ 3 := by
    ext n; rcases eq_or_ne n 0 with rfl | hn0; · simp [F]
    rw [show F = PowerSeries.thinnedExp ℚ {1, 3} ∅ from rfl,
      PowerSeries.coeff_thinnedExp_of_disjoint ℚ (by simp) (Nat.pos_of_ne_zero hn0)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      map_sub, PowerSeries.coeff_one, ite_eq_right hn0, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num
    · rcases eq_or_ne n 3 with rfl | hn3
      · norm_num [Nat.factorial]
      · simp [hn1, hn3]
  have hF0 : PowerSeries.constantCoeff F = (1 : ℚˣ) := by simp [F]
  let P : PowerSeries ℚ := 1 + PowerSeries.X + PowerSeries.X ^ 2 +
    PowerSeries.C (7 / 6 : ℚ) * PowerSeries.X ^ 3 +
    PowerSeries.C (4 / 3 : ℚ) * PowerSeries.X ^ 4 +
    PowerSeries.C (3 / 2 : ℚ) * PowerSeries.X ^ 5 +
    PowerSeries.C (61 / 36 : ℚ) * PowerSeries.X ^ 6
  let R : PowerSeries ℚ := -PowerSeries.C (23 / 12 : ℚ) -
    PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X -
    PowerSeries.C (61 / 216 : ℚ) * PowerSeries.X ^ 2
  have hC_mul : ∀ a b : ℚ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
    fun a b ↦ by ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_C]
  have hC_one : (1 : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) := (map_one PowerSeries.C).symm
  have hPF : P * F = 1 + R * PowerSeries.X ^ 7 := by
    dsimp [P, R]; rw [hF]
    calc (1 + PowerSeries.X + PowerSeries.X ^ 2 +
          PowerSeries.C (7 / 6 : ℚ) * PowerSeries.X ^ 3 +
          PowerSeries.C (4 / 3 : ℚ) * PowerSeries.X ^ 4 +
          PowerSeries.C (3 / 2 : ℚ) * PowerSeries.X ^ 5 +
          PowerSeries.C (61 / 36 : ℚ) * PowerSeries.X ^ 6) *
        (1 - PowerSeries.X - PowerSeries.C (1 / 6 : ℚ) * PowerSeries.X ^ 3)
      _ = 1 +
          (PowerSeries.C (7 / 6 : ℚ) - 1 - PowerSeries.C (1 / 6 : ℚ)) * PowerSeries.X ^ 3 +
          (PowerSeries.C (4 / 3 : ℚ) - PowerSeries.C (7 / 6 : ℚ) - PowerSeries.C (1 / 6 : ℚ)) *
            PowerSeries.X ^ 4 +
          (PowerSeries.C (3 / 2 : ℚ) - PowerSeries.C (4 / 3 : ℚ) - PowerSeries.C (1 / 6 : ℚ)) *
            PowerSeries.X ^ 5 +
          (PowerSeries.C (61 / 36 : ℚ) - PowerSeries.C (3 / 2 : ℚ) -
            PowerSeries.C (7 / 6 : ℚ) * PowerSeries.C (1 / 6 : ℚ)) * PowerSeries.X ^ 6 +
          (-PowerSeries.C (61 / 36 : ℚ) -
            PowerSeries.C (4 / 3 : ℚ) * PowerSeries.C (1 / 6 : ℚ)) * PowerSeries.X ^ 7 +
          (-PowerSeries.C (3 / 2 : ℚ) * PowerSeries.C (1 / 6 : ℚ)) * PowerSeries.X ^ 8 +
          (-PowerSeries.C (61 / 36 : ℚ) * PowerSeries.C (1 / 6 : ℚ)) * PowerSeries.X ^ 9 := by
          ring
      _ = 1 + (-PowerSeries.C (23 / 12 : ℚ) - PowerSeries.C (1 / 4 : ℚ) * PowerSeries.X -
            PowerSeries.C (61 / 216 : ℚ) * PowerSeries.X ^ 2) * PowerSeries.X ^ 7 := by
          conv_lhs =>
            rw [hC_one]
            simp only [hC_mul, ← map_sub PowerSeries.C, ← map_neg PowerSeries.C]
            norm_num
          ring
  have hPU : P = U + (R * U) * PowerSeries.X ^ 7 := by
    calc P = P * (F * U) := by rw [PowerSeries.mul_invOfUnit F 1 hF0, mul_one]
      _ = (P * F) * U := (mul_assoc P F U).symm
      _ = U + (R * U) * PowerSeries.X ^ 7 := by rw [hPF]; ring
  have hc : PowerSeries.coeff 6 P =
      PowerSeries.coeff 6 U + PowerSeries.coeff 6 ((R * U) * PowerSeries.X ^ 7) := by
    rw [← map_add, ← hPU]
  have hzero : PowerSeries.coeff 6 ((R * U) * PowerSeries.X ^ 7) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  rw [hzero, add_zero] at hc
  rw [← hc]; dsimp [P]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul]
  norm_num

/-- For `A = {1, 3}` and `B = ∅`, the permutation `σ = 456123` has weight `permWeightR2 A B σ = 4`
(counting `456/123`, `4/5/6/123`, `456/1/2/3`, and `4/5/6/1/2/3`), and
`6! * [x^6] (F_{A,B}(x))⁻¹ = C(6, 3) + 4 * C(6, 3) * 3! + 6! = 1220`. -/
theorem example_3_7_six_factorial_coeff :
    let A : Set ℕ := {1, 3}; let B : Set ℕ := ∅
    let σ : Equiv.Perm (Fin 6) :=
      { toFun := fun i ↦ ⟨(i.val + 3) % 6, Nat.mod_lt _ (by omega)⟩
        invFun := fun j ↦ ⟨(j.val + 3) % 6, Nat.mod_lt _ (by omega)⟩
        left_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by dsimp; omega) }
    permWeightR2 A B σ = 4 ∧
      (Nat.factorial 6 : ℚ) *
        PowerSeries.coeff 6 (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) = 1220 ∧
      Nat.choose 6 3 + 4 * Nat.choose 6 3 * Nat.factorial 3 + Nat.factorial 6 = 1220 := by
  intro A B σ
  have hruns : maxIncreasingRunLengths σ = [3, 3] := by
    rw [maxIncreasingRunLengths_eq_splitBy_lt, NSym.permWord_def]
    change ((List.ofFn fun i : Fin 6 ↦
      (⟨(i.val + 3) % 6 + 1, Nat.succ_pos _⟩ : ℕ+)).splitBy fun a b ↦ decide (a < b)).map
        List.length = [3, 3]
    decide
  have hw : permWeightR2 A B σ = 4 := by
    rw [permWeightR2_def, hruns]
    change weightR2 {1, 3} ∅ 3 * (weightR2 {1, 3} ∅ 3 * 1) = 4
    rw [weightR2_one_three_three]
  exact ⟨hw, by rw [coeff_thinnedExp_one_three_six_eq]; norm_num [Nat.factorial], by decide⟩

/-- For `A = {1, 3}` and `B = ∅`, the run weights are `weightR2 A B 3 = 2` and
`weightR2 A B 4 = 3`, so the permutation `σ = 4567123` has `permWeightR2 A B σ = 6`. -/
theorem example_3_11_perm_weight :
    let A : Set ℕ := {1, 3}; let B : Set ℕ := ∅
    let σ : Equiv.Perm (Fin 7) :=
      { toFun := fun i ↦ ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩
        invFun := fun j ↦ ⟨(j.val + 4) % 7, Nat.mod_lt _ (by omega)⟩
        left_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by dsimp; omega) }
    weightR2 A B 3 = 2 ∧ weightR2 A B 4 = 3 ∧ permWeightR2 A B σ = 6 := by
  intro A B σ
  have hruns : maxIncreasingRunLengths σ = [4, 3] := by
    rw [maxIncreasingRunLengths_eq_splitBy_lt, NSym.permWord_def]
    change ((List.ofFn fun i : Fin 7 ↦
      (⟨(i.val + 3) % 7 + 1, Nat.succ_pos _⟩ : ℕ+)).splitBy fun a b ↦ decide (a < b)).map
        List.length = [4, 3]
    decide
  refine ⟨weightR2_one_three_three, weightR2_one_three_four, ?_⟩
  rw [permWeightR2_def, hruns]
  change weightR2 {1, 3} ∅ 4 * (weightR2 {1, 3} ∅ 3 * 1) = 6
  rw [weightR2_one_three_four, weightR2_one_three_three]

private lemma fixed_and_good_of_runs {s : Finset ℕ} (P : OrderedSetPartition s)
    (hgood : ∀ seg ∈ partitionRunBlocks P, IsGoodRunSizes ({1, 3} : Set ℕ) ({2} : Set ℕ)
      (seg.map Finset.card)) :
    involutionR2 {1, 3} {2} P = P ∧ IsABGood {1, 3} {2} P := by
  have hg : IsABGood {1, 3} {2} P := isABGood_iff.mpr hgood
  exact ⟨((involutionR2_eq_self_iff_isABGood (Or.inl rfl) P).mpr hg).2, hg⟩

/-- For `A = {1, 3}` and `B = {2}`, the four partitions `9/8/7/6/5/4/3/2/1`, `234/6/1/578/9`,
`7/2/168/9/5/4/3`, and `7/1/268/9/5/4/3` of `[9]` are all fixed points of `involutionR2 A B`
(and `(A, B)`-good). -/
theorem example_3_13_fixed_partitions :
    let A : Set ℕ := {1, 3}; let B : Set ℕ := {2}
    let Q₁ : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{9}, {8}, {7}, {6}, {5}, {4}, {3}, {2}, {1}], by decide, by decide,
        by ext x; simp only [List.foldr, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Icc, Finset.notMem_empty, or_false]; omega⟩
    let Q₂ : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{2, 3, 4}, {6}, {1}, {5, 7, 8}, {9}], by decide, by decide,
        by ext x; simp only [List.foldr, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc, Finset.notMem_empty, or_false]; omega⟩
    let Q₃ : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{7}, {2}, {1, 6, 8}, {9}, {5}, {4}, {3}], by decide, by decide,
        by ext x; simp only [List.foldr, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc, Finset.notMem_empty, or_false]; omega⟩
    let Q₄ : OrderedSetPartition (Finset.Icc 1 9) :=
      ⟨[{7}, {1}, {2, 6, 8}, {9}, {5}, {4}, {3}], by decide, by decide,
        by ext x; simp only [List.foldr, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc, Finset.notMem_empty, or_false]; omega⟩
    (involutionR2 A B Q₁ = Q₁ ∧ IsABGood A B Q₁) ∧
      (involutionR2 A B Q₂ = Q₂ ∧ IsABGood A B Q₂) ∧
      (involutionR2 A B Q₃ = Q₃ ∧ IsABGood A B Q₃) ∧
      (involutionR2 A B Q₄ = Q₄ ∧ IsABGood A B Q₄) := by
  intro A B Q₁ Q₂ Q₃ Q₄
  have h1 : (1 : ℕ) ∈ ({1, 3} : Set ℕ) := Or.inl rfl
  have hn4 : (3 + 1 : ℕ) ∉ ({1, 3} : Set ℕ) ∪ ({2} : Set ℕ) := by decide
  have hg1 : IsGoodRunSizes ({1, 3} : Set ℕ) ({2} : Set ℕ) [1] :=
    isGoodRunSizes_singleton_one h1
  have hg31 : IsGoodRunSizes ({1, 3} : Set ℕ) ({2} : Set ℕ) [3, 1] :=
    (isGoodRunSizes_append_freeze_iff h1 [] hn4).mpr
      ⟨isGoodRunSizes_nil _ _, Or.inl (Or.inr rfl)⟩
  have hg131 : IsGoodRunSizes ({1, 3} : Set ℕ) ({2} : Set ℕ) [1, 3, 1] :=
    (isGoodRunSizes_append_freeze_iff h1 [1] hn4).mpr ⟨hg1, Or.inl (Or.inr rfl)⟩
  have hr1 : partitionRunBlocks Q₁ =
      [[{9}], [{8}], [{7}], [{6}], [{5}], [{4}], [{3}], [{2}], [{1}]] := by
    rw [partitionRunBlocks_def]; dsimp only [Q₁]; decide
  have hr2 : partitionRunBlocks Q₂ = [[{2, 3, 4}, {6}], [{1}, {5, 7, 8}, {9}]] := by
    rw [partitionRunBlocks_def]; dsimp only [Q₂]; decide
  have hr3 : partitionRunBlocks Q₃ =
      [[{7}], [{2}], [{1, 6, 8}, {9}], [{5}], [{4}], [{3}]] := by
    rw [partitionRunBlocks_def]; dsimp only [Q₃]; decide
  have hr4 : partitionRunBlocks Q₄ =
      [[{7}], [{1}, {2, 6, 8}, {9}], [{5}], [{4}], [{3}]] := by
    rw [partitionRunBlocks_def]; dsimp only [Q₄]; decide
  refine ⟨fixed_and_good_of_runs Q₁ ?_, fixed_and_good_of_runs Q₂ ?_,
    fixed_and_good_of_runs Q₃ ?_, fixed_and_good_of_runs Q₄ ?_⟩
  · rw [hr1]; intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hg1
  · rw [hr2]; intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl; exacts [hg31, hg131]
  · rw [hr3]; intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hg1, hg1, hg31, hg1, hg1, hg1]
  · rw [hr4]; intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl | rfl | rfl
    exacts [hg1, hg131, hg1, hg1, hg1]

end Section3Examples

end Papers.arxiv_2303_14057
