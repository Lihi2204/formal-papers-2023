module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00645.Defs
public import Papers.arxiv_2302_00645.FuTangRefinement

import PaperLib.Combinatorics.Enumerative.RestrictedComposition.HuangIdentity
import Papers.arxiv_2302_00645.FuTangPerimeter

/-!
# Literal Disproofs and Non-Vacuity Witness for the Fu–Tang Refinement

This module formalizes the counterexamples refuting the literal Family 1 gap condition in
Theorem  (`draft.tex:127`)
together with the Figure 1 non-vacuity witness at `(n, m, k) = (7, 1, 1)` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `fu_tang_generalization_literal_false_3_1_1`, `fu_tang_generalization_literal_false_5_1_1`,
  `fu_tang_generalization_literal_false_7_1_2`, `fu_tang_generalization_literal_false_8_1_2`:
  counterexamples comparing `fuTangFamily1Literal` and `fuTangFamily2` at `k = 1` and `k = 2`.
- `fu_tang_generalization_literal_false`: universal refutation of equinumerosity for
  `fuTangFamily1Literal` and `fuTangFamily2`.
- `fu_tang_generalization_repaired_witness_7_1_1`: Figure 1 non-vacuity witness (`card = 8`) for
  `fu_tang_generalization_repaired`.

## Source correspondence

- `draft.tex:115-251` (,
  Figure 1): all disproofs and the `(7, 1, 1)` witness.

## Formalization Notes

In `draft.tex:127`, literal Family 1 writes `\lambda_{t_i} - \lambda_{t_{i+1}} > m` (`1 ≤ i < k`)
instead of `\lambda_{t_i} - \lambda_{t_i + 1} > m` (`1 ≤ i < r`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Literal Disproofs (`draft.tex:127`) and `(7, 1, 1)` Non-Vacuity Witness -/

private def allBlockLists : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (allBlockLists n).flatMap fun
      | [] => [[1]] | a :: xs => [1 :: a :: xs, (a + 1) :: xs]

private lemma allBlockLists_valid (n : ℕ) :
    ∀ l ∈ allBlockLists n, (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n := by
  induction n with
  | zero => intro l hl; simp only [allBlockLists, List.mem_singleton] at hl; subst hl; simp
  | succ n ih =>
    intro l hl; simp only [allBlockLists, List.mem_flatMap] at hl
    rcases hl with ⟨l', hl', hmem⟩; rcases ih l' hl' with ⟨hpos, hsum⟩
    cases l' with
    | nil => simp only [List.mem_singleton] at hmem; subst hmem; simp at hsum ⊢; omega
    | cons a xs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl
      · refine ⟨fun x hx ↦ ?_, by simp [hsum, Nat.add_comm]⟩
        rcases List.mem_cons.mp hx with rfl | hx <;> [exact le_rfl; exact hpos x hx]
      · refine ⟨fun x hx ↦ ?_, by simp only [List.sum_cons] at hsum ⊢; omega⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · have := hpos a List.mem_cons_self; omega
        · exact hpos x (List.mem_cons_of_mem a hx)

private lemma mem_allBlockLists {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x)
    (hsum : l.sum = n) : l ∈ allBlockLists n := by
  induction n generalizing l with
  | zero => cases l with | nil => simp [allBlockLists] | cons a _ =>
      have := hpos a List.mem_cons_self; simp at hsum; omega
  | succ n ih => cases l with | nil => simp at hsum | cons a xs =>
      simp only [allBlockLists, List.mem_flatMap]
      rcases eq_or_lt_of_le (hpos a List.mem_cons_self) with rfl | ha_gt
      · refine ⟨xs, ih (fun x hx ↦ hpos x (List.mem_cons_of_mem 1 hx))
          (by simp only [List.sum_cons] at hsum; omega), by cases xs <;> simp⟩
      · refine ⟨(a - 1) :: xs,
          ih (fun x hx ↦ ?_) (by simp only [List.sum_cons] at hsum ⊢; omega),
          by simp [show a - 1 + 1 = a by omega]⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hpos x (List.mem_cons_of_mem a hx)

private lemma pairwise_disjoint_of_mem {α β : Type*} (l : List α) (f : α → List β)
    (hnd : l.Nodup) (hd : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → List.Disjoint (f x) (f y)) :
    l.Pairwise (fun x y ↦ List.Disjoint (f x) (f y)) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons]
    exact ⟨fun b hb ↦
        hd a List.mem_cons_self b (List.mem_cons_of_mem a hb) (fun h ↦ hnd.1 (h ▸ hb)),
      ih hnd.2 fun x hx y hy ↦ hd x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

private lemma nodup_allBlockLists (n : ℕ) : (allBlockLists n).Nodup := by
  induction n with
  | zero => simp [allBlockLists]
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      rw [allBlockLists, List.nodup_flatMap]
      refine ⟨fun l _ ↦ by cases l <;> simp [List.nodup_cons],
        pairwise_disjoint_of_mem _ _ ih fun l₁ hl₁ l₂ hl₂ hne z hz₁ hz₂ ↦ ?_⟩
      cases l₁ with
      | nil => have hs := (allBlockLists_valid (m + 1) [] hl₁).2; simp at hs
      | cons a₁ xs₁ =>
        cases l₂ with
        | nil => have hs := (allBlockLists_valid (m + 1) [] hl₂).2; simp at hs
        | cons a₂ xs₂ =>
          have ha₁ := (allBlockLists_valid (m + 1) (a₁ :: xs₁) hl₁).1 a₁ List.mem_cons_self
          have ha₂ := (allBlockLists_valid (m + 1) (a₂ :: xs₂) hl₂).1 a₂ List.mem_cons_self
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;> simp only [List.cons.injEq] at h
          · exact hne (by simp [h])
          · omega
          · omega
          · exact hne (by simp [show a₁ = a₂ by omega, h.2])

private lemma card_composition_filter_eq_countP {n : ℕ} (P : List ℕ → Bool) :
    (Finset.univ.filter fun c : Composition n ↦ P c.blocks = true).card =
      (allBlockLists n).countP P := by
  let S : Finset (List ℕ) := (allBlockLists n).toFinset.filter fun l ↦ P l = true
  have e : { c : Composition n // P c.blocks = true } ≃ S :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c.blocks, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (mem_allBlockLists (fun _ hx ↦ c.one_le_blocks hx) c.blocks_sum),
          hc⟩⟩
      invFun := fun ⟨l, hl⟩ ↦
        have hl' := Finset.mem_filter.mp hl
        have hv := allBlockLists_valid n l (List.mem_toFinset.mp hl'.1)
        ⟨⟨l, fun {x} hx ↦ hv.1 x hx, hv.2⟩, hl'.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hset : ((allBlockLists n).filter P).toFinset = S := by ext l; simp [S]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe, ← hset,
    List.toFinset_card_of_nodup ((nodup_allBlockLists n).filter _), List.countP_eq_length_filter]

private def rowLensOfBlocks (b : List ℕ) : List ℕ :=
  b.foldr (fun a r ↦ match r with | [] => [a] | h :: _ => (a - 1 + h) :: r) []

private def literalPredB (m k : ℕ) (b : List ℕ) : Bool :=
  let w := rowLensOfBlocks b; let runs := congruenceRuns m w; let ends := runEndIndices m w
  if hne : w = [] then false
  else decide ((w.getLast hne ≡ 1 [MOD m + 1] ∧ runs.length = k + 1) ∨
      (¬ w.getLast hne ≡ 1 [MOD m + 1] ∧ m + 1 < w.getLast hne ∧ runs.length = k)) &&
    (List.finRange (k - 1)).all fun i ↦
      if hi1 : i.1 < ends.length then if hi2 : i.1 + 1 < ends.length then
        if hw1 : ends[i.1] < w.length then if hw2 : ends[i.1 + 1] < w.length then
          decide (m < w[ends[i.1]] - w[ends[i.1 + 1]])
        else false else false else false else false

private lemma isFuTangFamily1Literal_toSigmaPartition_iff (m k : ℕ) {n : ℕ} (c : Composition n) :
    IsFuTangFamily1Literal m k c.toSigmaPartition ↔ literalPredB m k c.blocks = true := by
  rw [isFuTangFamily1Literal_def]
  have hrow : rowLensOfBlocks c.blocks = c.toPartitionRowLens := c.toPartitionRowLens_def.symm
  simp only [Composition.toSigmaPartition_parts_sort, ← hrow]
  by_cases hne : rowLensOfBlocks c.blocks = []
  · simp [literalPredB, hne]
  · simp only [literalPredB, hne, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_finRange, true_implies]; constructor
    · rintro ⟨_, h1, h2⟩; refine ⟨h1, fun i ↦ ?_⟩
      rcases h2 i.1 (Nat.add_lt_of_lt_sub i.2) with ⟨hi1, hi2, hw1, hw2, hg⟩
      simp [hi1, hi2, hw1, hw2, hg]
    · rintro ⟨h1, h2⟩; refine ⟨hne, h1, fun i hi ↦ ?_⟩
      have h2' := h2 ⟨i, Nat.lt_sub_of_add_lt hi⟩; dsimp only at h2'
      split_ifs at h2' with hi1 hi2 hw1 hw2; exact ⟨hi1, hi2, hw1, hw2, by simpa using h2'⟩

private lemma card_fuTangFamily1Literal_eq (n m k : ℕ) :
    (fuTangFamily1Literal n m k).card = (allBlockLists n).countP (literalPredB m k) := by
  have e := perimFinsetEquiv (fuTangFamily1Literal n m k) (IsFuTangFamily1Literal m k)
    (fun c ↦ literalPredB m k c.blocks = true) (fun _ ↦ mem_fuTangFamily1Literal)
    (isFuTangFamily1Literal_toSigmaPartition_iff m k)
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_subtype]
  exact card_composition_filter_eq_countP _

private lemma card_fuTangFamily2_eq_huangLeft_countP (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (fuTangFamily2 n m k).card = (allBlockLists n).countP (fun b ↦
        decide (b.all (fun x ↦ x ≡ 1 [MOD m + 1] ∨ m + 1 < x)) &&
          decide (b.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m + 1])) = k)) := by
  rw [← fu_tang_generalization_repaired n m k hn hm,
    ← Fintype.card_coe, Fintype.card_congr (fuTangFamily1RepairedEquiv n m k hn),
    Fintype.card_coe, Composition.huangLeft_def]
  convert card_composition_filter_eq_countP _ using 2; ext c; simp

/-- Literal disproof at `(n, m, k) = (3, 1, 1)` (`draft.tex:127`): the literal Family 1 has
cardinality `1` (partition `(2, 1)`), whereas Family 2 has cardinality `0`. -/
theorem fu_tang_generalization_literal_false_3_1_1 :
    (fuTangFamily1Literal 3 1 1).card = 1 ∧ (fuTangFamily2 3 1 1).card = 0 ∧
      (fuTangFamily1Literal 3 1 1).card ≠ (fuTangFamily2 3 1 1).card := by
  have h1 : (fuTangFamily1Literal 3 1 1).card = 1 := by rw [card_fuTangFamily1Literal_eq]; decide
  have h2 : (fuTangFamily2 3 1 1).card = 0 := by
    rw [card_fuTangFamily2_eq_huangLeft_countP 3 1 1 (by decide) (by decide)]; decide
  exact ⟨h1, h2, by omega⟩

/-- Literal disproof at `(n, m, k) = (5, 1, 1)` (`draft.tex:127`): the literal Family 1 has
cardinality `6`, whereas Family 2 has cardinality `2`. -/
theorem fu_tang_generalization_literal_false_5_1_1 :
    (fuTangFamily1Literal 5 1 1).card = 6 ∧ (fuTangFamily2 5 1 1).card = 2 ∧
      (fuTangFamily1Literal 5 1 1).card ≠ (fuTangFamily2 5 1 1).card := by
  have h1 : (fuTangFamily1Literal 5 1 1).card = 6 := by rw [card_fuTangFamily1Literal_eq]; decide
  have h2 : (fuTangFamily2 5 1 1).card = 2 := by
    rw [card_fuTangFamily2_eq_huangLeft_countP 5 1 1 (by decide) (by decide)]; decide
  exact ⟨h1, h2, by omega⟩

/-- Literal disproof at `(n, m, k) = (7, 1, 2)` (`draft.tex:127`): the literal Family 1 has
cardinality `1` (partition `(5, 2, 1)`), whereas Family 2 has cardinality `0`. -/
theorem fu_tang_generalization_literal_false_7_1_2 :
    (fuTangFamily1Literal 7 1 2).card = 1 ∧ (fuTangFamily2 7 1 2).card = 0 ∧
      (fuTangFamily1Literal 7 1 2).card ≠ (fuTangFamily2 7 1 2).card := by
  have h1 : (fuTangFamily1Literal 7 1 2).card = 1 := by rw [card_fuTangFamily1Literal_eq]; decide
  have h2 : (fuTangFamily2 7 1 2).card = 0 := by
    rw [card_fuTangFamily2_eq_huangLeft_countP 7 1 2 (by decide) (by decide)]; decide
  exact ⟨h1, h2, by omega⟩

/-- Literal disproof at `(n, m, k) = (8, 1, 2)` (`draft.tex:127`): the literal Family 1 has
cardinality `5`, whereas Family 2 has cardinality `1` (partition `(4, 3, 3, 1, 1)`, matching the
unique repaired Family 1 partition `(7, 4)`). -/
theorem fu_tang_generalization_literal_false_8_1_2 :
    (fuTangFamily1Literal 8 1 2).card = 5 ∧ (fuTangFamily2 8 1 2).card = 1 ∧
      (fuTangFamily1Literal 8 1 2).card ≠ (fuTangFamily2 8 1 2).card := by
  have h1 : (fuTangFamily1Literal 8 1 2).card = 5 := by rw [card_fuTangFamily1Literal_eq]; decide
  have h2 : (fuTangFamily2 8 1 2).card = 1 := by
    rw [← fu_tang_generalization_repaired 8 1 2 (by decide) (by decide),
      ← Fintype.card_coe, Fintype.card_congr (fuTangFamily1RepairedEquiv 8 1 2 (by decide)),
      Fintype.card_coe]
    exact Composition.card_huangLeft_eq_card_huangRight_eight_two_two.1
  exact ⟨h1, h2, by omega⟩

/-- Universal refutation of the literal Family 1 gap phrasing in Theorem
 (`draft.tex:115-135`, `draft.tex:127`). -/
theorem fu_tang_generalization_literal_false :
    ¬ (∀ n m k : ℕ, 1 ≤ n → 1 ≤ m →
      (fuTangFamily1Literal n m k).card = (fuTangFamily2 n m k).card) := by
  intro h
  exact fu_tang_generalization_literal_false_3_1_1.2.2 (h 3 1 1 (by decide) (by decide))

/-- Non-vacuity witness for `fu_tang_generalization_repaired` at `(n, m, k) = (7, 1, 1)` (Figure 1,
`draft.tex:137-251`): both `fuTangFamily1Repaired 7 1 1` and `fuTangFamily2 7 1 1` have
cardinality `8`. -/
theorem fu_tang_generalization_repaired_witness_7_1_1 :
    (fuTangFamily1Repaired 7 1 1).card = 8 ∧ (fuTangFamily2 7 1 1).card = 8 := by
  have h2 : (fuTangFamily2 7 1 1).card = 8 := by
    rw [card_fuTangFamily2_eq_huangLeft_countP 7 1 1 (by decide) (by decide)]; decide
  exact ⟨(fu_tang_generalization_repaired 7 1 1 (by decide) (by decide)).trans h2, h2⟩

end Papers.arxiv_2302_00645
