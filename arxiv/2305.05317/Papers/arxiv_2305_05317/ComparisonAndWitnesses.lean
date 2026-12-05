module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Wu, W. Lu, X. P. Qin, and X. W. Cao
   (Xia Wu, Wei Lu, Xupu Qin, Xiwang Cao), "Minimal Linear Codes Constructed from hierarchical
   posets with two levels", arXiv:2305.05317 (v1), https://arxiv.org/abs/2305.05317v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05317.TwoLevelCodes

/-!
# Specializations to One and Two Order Ideals and Intended-Domain Witnesses

This module formalizes the Section 3 Remark comparisons (`t = 1` and `t = 2`) and provides
concrete intended-domain witnesses across all regimes of Theorem `\label{33}` from X. Wu, W. Lu,
X. P. Qin, and X. W. Cao, *"Minimal Linear Codes Constructed from hierarchical posets with two
levels"* (`arXiv:2305.05317v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2305_05317`:

1. **Section 3 Remark comparisons (`t = 1, 2`)**:
   - `twoLevelCode_isMinimal_iff_of_t_eq_one` (`t = 1`, recovering the full single-ideal
     classification of Hyun–Kim–Wu–Yue `[HKWY2020, Theorem 6.1(3)]`).
   - `twoLevelCode_isMinimal_of_t_eq_two_card_one` (`t = 2`, $\lvert B_1 \rvert = \lvert B_2
     \rvert = 1$, $1 < m \le n - 2$, recovering `[HKWY2020, Theorem 6.2]`).
   - `twoLevelCode_isMinimal_of_t_eq_two_disjoint_sum` (`t = 2`, $B_1 \cap B_2 = \emptyset$,
     $\lvert B_1 \rvert + \lvert B_2 \rvert = l$, $m \ge 2$) and
     `twoLevelCode_isMinimal_iff_of_t_eq_two_disjoint_sum_eq_one` ($m = 1$), recovering
     `[HKWY2020, Theorem 6.4]`.
2. **Concrete intended-domain witnesses (`Witnesses`)**:
   - Non-degenerate `OrderIdeal (HierPoset m (m + l))` families witnessing every positive and
     negative regime `(1)`, `(2)`, `(3)`, `(4)(i)`, `(4)(ii)`, and `(4)(iii)` simultaneously for
     both `definingSetD` and `complOrderIdealSet`.

## Main declarations

* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_iff_of_t_eq_one`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_of_t_eq_two_card_one`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_of_t_eq_two_disjoint_sum`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_iff_of_t_eq_two_disjoint_sum_eq_one`
* `Papers.arxiv_2305_05317.witness_regime_one`
* `Papers.arxiv_2305_05317.witness_regime_two_minimal`
* `Papers.arxiv_2305_05317.witness_regime_two_not_minimal`
* `Papers.arxiv_2305_05317.witness_regime_three_not_minimal`
* `Papers.arxiv_2305_05317.witness_regime_four_i_minimal`
* `Papers.arxiv_2305_05317.witness_regime_four_ii_not_minimal`
* `Papers.arxiv_2305_05317.witness_regime_four_iii_minimal`

## Source correspondence

* `main.tex` (`arXiv:2305.05317v1`):
  * Section 3, Remark (`t = 1` and `t = 2`, `main.tex` L349–352):
    `twoLevelCode_isMinimal_iff_of_t_eq_one`,
    `twoLevelCode_isMinimal_of_t_eq_two_card_one`,
    `twoLevelCode_isMinimal_of_t_eq_two_disjoint_sum`,
    `twoLevelCode_isMinimal_iff_of_t_eq_two_disjoint_sum_eq_one`.
  * Section 3, Theorem `\label{33}(1)`–`(4)(iii)` non-vacuity witnesses:
    `witness_regime_one` through `witness_regime_four_iii_minimal`.
-/

public section

namespace Papers.arxiv_2305_05317

open Finset Matrix Set

/-! ### 1. Comparison with one- and two-ideal cases (`t = 1, 2`) -/

section RemarkComparison

/-- Comparison with the single-ideal case `t = 1` (Section 3, Remark): for `0 < m`, `0 < l`,
and nonempty `B 0 : Finset (Fin l)`, $\mathcal{C}(D)$ is minimal if and only if either
`m = 1 ∧ (B 0).card ≠ l - 1`, or `m = 2 ∧ 2 ≤ l ∧ (B 0).card < l`, or `2 < m ∧ 2 ≤ l`. -/
theorem twoLevelCode_isMinimal_iff_of_t_eq_one {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {B : Fin 1 → Finset (Fin l)} (hB : (B 0).Nonempty) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) ↔
      (m = 1 ∧ (B 0).card ≠ l - 1) ∨
      (m = 2 ∧ 2 ≤ l ∧ (B 0).card < l) ∨
      (2 < m ∧ 2 ≤ l) := by
  rw [twoLevelCode_isMinimal_iff hm hl Nat.one_pos (Fin.forall_fin_one.mpr hB)]
  have hpos : 0 < (B 0).card := hB.card_pos
  have hle : (B 0).card ≤ l := by simpa using Finset.card_le_univ (B 0)
  simp only [Fin.exists_fin_one, Fin.forall_fin_one]
  have hm1_iff : ((B 0).card = l ∨ (B 0).card < l - 1) ↔ (B 0).card ≠ l - 1 := by omega
  rw [hm1_iff]

/-- Comparison with the two-ideal singleton case `t = 2`, `|B₁| = |B₂| = 1`, `1 < m ≤ n - 2`
(Section 3, Remark): since `1 < m` means `2 ≤ m` and `m ≤ m + l - 2` means `2 ≤ l`,
$\mathcal{C}(D)$ is always minimal. -/
theorem twoLevelCode_isMinimal_of_t_eq_two_card_one {m l : ℕ} (hm1 : 1 < m)
    (hml : m ≤ m + l - 2) {B : Fin 2 → Finset (Fin l)}
    (h0 : (B 0).card = 1) (h1 : (B 1).card = 1) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  have hm : 2 ≤ m := by omega
  have hl : 2 ≤ l := by omega
  by_cases hm2 : m = 2
  · refine (twoLevelCode_isMinimal_iff_of_eq_two hm2 hl B).mpr ?_
    have h0_lt : (B 0).card < l := by omega
    have h1_lt : (B 1).card < l := by omega
    intro i
    fin_cases i
    · exact h0_lt
    · exact h1_lt
  · exact twoLevelCode_isMinimal_of_two_lt (by omega) hl B

/-- Comparison with the two-ideal disjoint complementary case `t = 2`, `Disjoint (B 0) (B 1)`,
`|B₁| + |B₂| = l` with nonempty `B₁, B₂` (Section 3, Remark): when `m ≥ 2`, $\mathcal{C}(D)$ is
always minimal (and `max |B₁| |B₂| ≤ m + l - 2` holds automatically). -/
theorem twoLevelCode_isMinimal_of_t_eq_two_disjoint_sum {m l : ℕ} (hm : 2 ≤ m)
    {B : Fin 2 → Finset (Fin l)} (hB : ∀ i : Fin 2, (B i).Nonempty)
    (hdisj : Disjoint (B 0) (B 1)) (hsum : (B 0).card + (B 1).card = l) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  have h0pos : 0 < (B 0).card := (hB 0).card_pos
  have h1pos : 0 < (B 1).card := (hB 1).card_pos
  have hunion : (B 0 ∪ B 1).card = l := by
    rw [Finset.card_union_of_disjoint hdisj, hsum]
  have hl2 : 2 ≤ l := by omega
  by_cases hm2 : m = 2
  · refine (twoLevelCode_isMinimal_iff_of_eq_two hm2 hl2 B).mpr ?_
    have h0_lt : (B 0).card < l := by omega
    have h1_lt : (B 1).card < l := by omega
    intro i
    fin_cases i
    · exact h0_lt
    · exact h1_lt
  · exact twoLevelCode_isMinimal_of_two_lt (by omega) hl2 B

/-- Comparison with the two-ideal disjoint complementary case `t = 2`, `Disjoint (B 0) (B 1)`,
`|B₁| + |B₂| = l` with nonempty `B₁, B₂` when `m = 1` (Section 3, Remark): $\mathcal{C}(D)$ is
minimal if and only if neither `B₁` nor `B₂` is a singleton (`1 < |B₁| ∧ 1 < |B₂|`). -/
theorem twoLevelCode_isMinimal_iff_of_t_eq_two_disjoint_sum_eq_one {m l : ℕ} (hm : m = 1)
    {B : Fin 2 → Finset (Fin l)} (hB : ∀ i : Fin 2, (B i).Nonempty)
    (hdisj : Disjoint (B 0) (B 1)) (hsum : (B 0).card + (B 1).card = l) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) ↔
      1 < (B 0).card ∧ 1 < (B 1).card := by
  have h0pos : 0 < (B 0).card := (hB 0).card_pos
  have h1pos : 0 < (B 1).card := (hB 1).card_pos
  have hunion : (B 0 ∪ B 1).card = l := by
    rw [Finset.card_union_of_disjoint hdisj, hsum]
  have hl1 : 1 ≤ l := by omega
  rw [twoLevelCode_isMinimal_iff_of_eq_one hm hl1 B]
  constructor
  · rintro (⟨i, hi⟩ | hlt)
    · fin_cases i
      · have hi0 : (B 0).card = l := hi
        omega
      · have hi1 : (B 1).card = l := hi
        omega
    · have h0_lt := hlt 0
      have h1_lt := hlt 1
      omega
  · rintro ⟨h0_gt, h1_gt⟩
    right
    have h0_lt : (B 0).card < l - 1 := by omega
    have h1_lt : (B 1).card < l - 1 := by omega
    intro i
    fin_cases i
    · exact h0_lt
    · exact h1_lt

end RemarkComparison

/-! ### 2. Concrete intended-domain witnesses -/

section Witnesses

/-- Intended-domain witness for regime `(1)` (`m = 3, l = 2, t = 2`): constructs two distinct
order ideals `I₀, I₁ : OrderIdeal (HierPoset 3 5)` and proves minimality of both the defining-set
code $\mathcal{C}(D)$ and the literal order-ideal complement code. -/
theorem witness_regime_one :
    ∃ (B : Fin 2 → Finset (Fin 2)) (hB : ∀ i : Fin 2, (B i).Nonempty),
      upperIdeal 3 2 (B 0) (hB 0) ≠ upperIdeal 3 2 (B 1) (hB 1) ∧
      IsMinimalLinearCode (setDefiningCode (definingSetD 3 2 B)) ∧
      IsMinimalLinearCode (setDefiningCode (complOrderIdealSet 3 2 B hB)) := by
  let B : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hB : ∀ i : Fin 2, (B i).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨0, by simp [B]⟩
    · exact ⟨1, by simp [B]⟩
  refine ⟨B, hB, ?_, twoLevelCode_isMinimal_of_two_lt (by omega) (by omega) B,
    complOrderIdealCode_isMinimal_of_two_lt (by omega) (by omega) Nat.two_pos B hB⟩
  intro heq
  have hmem : (⟨⟨3, by omega⟩⟩ : HierPoset 3 5) ∈ upperIdeal 3 2 (B 0) (hB 0) := by
    rw [mem_upperIdeal_iff]
    exact Or.inr ⟨0, by simp [B], rfl⟩
  rw [heq, mem_upperIdeal_iff] at hmem
  rcases hmem with hlt | ⟨j, hj, hval⟩
  · simp at hlt
  · simp only [B, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_singleton] at hj
    rw [hj] at hval
    simp at hval

/-- Intended-domain witness for regime `(2)` (`m = 2, l = 3, t = 2`), positive case
(`∀ i, (B i).card < 3`). -/
theorem witness_regime_two_minimal :
    ∃ (B : Fin 2 → Finset (Fin 3)) (hB : ∀ i : Fin 2, (B i).Nonempty),
      IsMinimalLinearCode (setDefiningCode (definingSetD 2 3 B)) ∧
      IsMinimalLinearCode (setDefiningCode (complOrderIdealSet 2 3 B hB)) := by
  let B : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have hB : ∀ i : Fin 2, (B i).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨0, by simp [B]⟩
    · exact ⟨1, by simp [B]⟩
  have hcard : ∀ i : Fin 2, (B i).card < 3 := by
    intro i
    fin_cases i <;> decide
  exact ⟨B, hB, (twoLevelCode_isMinimal_iff_of_eq_two rfl (by omega) B).mpr hcard,
    (complOrderIdealCode_isMinimal_iff_of_eq_two rfl (by omega) Nat.two_pos B hB).mpr hcard⟩

/-- Intended-domain witness for regime `(2)` (`m = 2, l = 2, t = 2`), negative case
(`(B 1).card = 2`). -/
theorem witness_regime_two_not_minimal :
    ∃ (B : Fin 2 → Finset (Fin 2)) (hB : ∀ i : Fin 2, (B i).Nonempty),
      ¬ IsMinimalLinearCode (setDefiningCode (definingSetD 2 2 B)) ∧
      ¬ IsMinimalLinearCode (setDefiningCode (complOrderIdealSet 2 2 B hB)) := by
  let B : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
  have hB : ∀ i : Fin 2, (B i).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨0, by simp [B]⟩
    · exact ⟨0, by simp [B]⟩
  have hnot : ¬ ∀ i : Fin 2, (B i).card < 2 := by decide
  refine ⟨B, hB, ?_, ?_⟩
  · rw [twoLevelCode_isMinimal_iff_of_eq_two rfl (by omega) B]
    exact hnot
  · rw [complOrderIdealCode_isMinimal_iff_of_eq_two rfl (by omega) Nat.two_pos B hB]
    exact hnot

/-- Intended-domain witness for regime `(3)` (`m = 2, l = 1, t = 2`), negative case. -/
theorem witness_regime_three_not_minimal :
    ∃ (B : Fin 2 → Finset (Fin 1)) (hB : ∀ i : Fin 2, (B i).Nonempty),
      ¬ IsMinimalLinearCode (setDefiningCode (definingSetD 2 1 B)) ∧
      ¬ IsMinimalLinearCode (setDefiningCode (complOrderIdealSet 2 1 B hB)) := by
  let B : Fin 2 → Finset (Fin 1) := ![{0}, {0}]
  have hB : ∀ i : Fin 2, (B i).Nonempty := by
    intro i
    fin_cases i <;> exact ⟨0, by simp [B]⟩
  exact ⟨B, hB, twoLevelCode_not_isMinimal_of_le_one (by omega) rfl Nat.two_pos hB,
    complOrderIdealCode_not_isMinimal_of_le_one (by omega) rfl Nat.two_pos hB⟩

/-- Intended-domain witness for regime `(4)(i)` (`m = 1, l = 2, t = 2`, `(B 1).card = 2`),
positive case. -/
theorem witness_regime_four_i_minimal :
    ∃ (B : Fin 2 → Finset (Fin 2)) (hB : ∀ i : Fin 2, (B i).Nonempty),
      IsMinimalLinearCode (setDefiningCode (definingSetD 1 2 B)) ∧
      IsMinimalLinearCode (setDefiningCode (complOrderIdealSet 1 2 B hB)) := by
  let B : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
  have hB : ∀ i : Fin 2, (B i).Nonempty := by
    intro i
    fin_cases i <;> exact ⟨0, by simp [B]⟩
  have hex : ∃ i0 : Fin 2, (B i0).card = 2 := ⟨1, by decide⟩
  exact ⟨B, hB, twoLevelCode_isMinimal_of_eq_one_exists_eq rfl hex,
    complOrderIdealCode_isMinimal_of_eq_one_exists_eq rfl Nat.two_pos hB hex⟩

/-- Intended-domain witness for regime `(4)(ii)` (`m = 1, l = 3, t = 2`, `(B 1).card = 2`),
negative case. -/
theorem witness_regime_four_ii_not_minimal :
    ∃ (B : Fin 2 → Finset (Fin 3)) (hB : ∀ i : Fin 2, (B i).Nonempty),
      ¬ IsMinimalLinearCode (setDefiningCode (definingSetD 1 3 B)) ∧
      ¬ IsMinimalLinearCode (setDefiningCode (complOrderIdealSet 1 3 B hB)) := by
  let B : Fin 2 → Finset (Fin 3) := ![{0}, {0, 1}]
  have hB : ∀ i : Fin 2, (B i).Nonempty := by
    intro i
    fin_cases i <;> exact ⟨0, by simp [B]⟩
  have hle : ∀ i : Fin 2, (B i).card ≤ 3 - 1 := by
    intro i
    fin_cases i <;> decide
  have hex : ∃ i0 : Fin 2, (B i0).card = 3 - 1 := ⟨1, by decide⟩
  refine ⟨B, hB,
    twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one rfl (by omega) hle hex,
    complOrderIdealCode_not_isMinimal_of_eq_one_exists_sub_one
      rfl (by omega) Nat.two_pos hB hle hex⟩

/-- Intended-domain witness for regime `(4)(iii)` (`m = 1, l = 4, t = 2`, `∀ i, (B i).card < 3`),
positive case. -/
theorem witness_regime_four_iii_minimal :
    ∃ (B : Fin 2 → Finset (Fin 4)) (hB : ∀ i : Fin 2, (B i).Nonempty),
      IsMinimalLinearCode (setDefiningCode (definingSetD 1 4 B)) ∧
      IsMinimalLinearCode (setDefiningCode (complOrderIdealSet 1 4 B hB)) := by
  let B : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  have hB : ∀ i : Fin 2, (B i).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨0, by simp [B]⟩
    · exact ⟨2, by simp [B]⟩
  have hcard : ∀ i : Fin 2, (B i).card < 4 - 1 := by
    intro i
    fin_cases i <;> decide
  exact ⟨B, hB, twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one rfl (by omega) hcard,
    complOrderIdealCode_isMinimal_of_eq_one_forall_lt_sub_one rfl (by omega) Nat.two_pos hB hcard⟩

end Witnesses

end Papers.arxiv_2305_05317
