module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gillen, Jonathan Michala,
   "Characterizing Rothe Diagrams", arXiv:2303.11392, https://arxiv.org/abs/2303.11392. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2303_11392.DotAndPopping
public import Papers.arxiv_2303_11392.NumberingAndStepOut

/-!
# Main Characterization Theorems and Rule Independence for Rothe Diagrams

This module completes the characterization of finite Rothe diagrams in
Ben Gillen and Jonathan Michala, *Characterizing Rothe Diagrams* (`arXiv:2303.11392`), by:

1. **Dotted and enumerated characterization (`(i) ↔ (iii)`)**: proving
   `isRotheDiagram_iff_dotted_and_enumerated` (and its conjunct-swapped form
   `isRotheDiagram_iff_enumerated_and_dotted`) directly from the inductive counting argument of the
   paper, showing that a dotted, enumerated bubble diagram `D` equals `rotheDiagram (rowDotPerm D)`.
2. **Five-way TFAE characterization**: proving `rotheDiagram_tfae`, establishing the equivalence of
   `IsRotheDiagram D` with each of the four rule pairs, together with direct pairwise equivalence
   corollaries and the combined all-rules characterization `isRotheDiagram_iff_all_rules`.
3. **Non-vacuity and rule independence**: verifying all rules on the benchmark Rothe diagrams
   `exRothe152869347` and `exRothe231`, documenting the exact rule profiles of the non-Rothe
   diagrams `exD1` and `exD2`, and recording pairwise independence separations among the rules.

## Main declarations

- `Papers.arxiv_2303_11392.isRotheDiagram_iff_dotted_and_enumerated`,
  `isRotheDiagram_iff_enumerated_and_dotted`.
- `Papers.arxiv_2303_11392.rotheDiagram_tfae`,
  `isVerticalPopping_and_emptyCellGap_iff_enumerated_and_dotted`,
  `isVerticalPopping_and_emptyCellGap_iff_dotted_and_southwest`,
  `isVerticalPopping_and_emptyCellGap_iff_enumerated_and_stepOutAvoiding`,
  `isEnumerated_and_dotted_iff_dotted_and_southwest`,
  `isEnumerated_and_dotted_iff_enumerated_and_stepOutAvoiding`,
  `isDotted_and_enumerated_iff_enumerated_and_stepOutAvoiding`,
  `isDotted_and_southwest_iff_enumerated_and_stepOutAvoiding`,
  `rotheDiagram_satisfies_all_rules`, `isRotheDiagram_iff_all_rules`.
- `Papers.arxiv_2303_11392.isRotheDiagram_exRothe152869347`,
  `isSouthwest_exRothe152869347`, `isRotheDiagram_exRothe231`, `not_isHorizontalPopping_exD1`,
  `isStepOutAvoiding_exD2`, `exRothe152869347_rule_profile`, `exRothe231_rule_profile`,
  `exD1_rule_profile`, `exD2_rule_profile`, `rules_nonvacuity_and_independence`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1: `rotheDiagram_tfae` and pairwise equivalence corollaries.
- Section 2: `exRothe152869347_rule_profile`, `exRothe231_rule_profile`,
  `exD1_rule_profile`, `exD2_rule_profile`, `rules_nonvacuity_and_independence`.
- Section 3: `isRotheDiagram_iff_dotted_and_enumerated`,
  `isRotheDiagram_iff_enumerated_and_dotted`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11392

section DottedAndEnumeratedCharacterization

/-- A bubble diagram is a Rothe diagram if and only if it satisfies the dot rule and the
numbering condition. -/
theorem isRotheDiagram_iff_dotted_and_enumerated (D : BubbleDiagram) :
    IsRotheDiagram D ↔ IsDotted D ∧ IsEnumerated D := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨isDotted_rotheDiagram w, isEnumerated_rotheDiagram w⟩
  · rintro ⟨hd, he⟩
    refine ⟨rowDotPerm D, ?_⟩
    have hcol : ∀ q : ℕ+, (rowDotPerm D).1.symm q = colDotRow D q := by
      intro q
      have hperm := isDotted_iff_perm_inv.mp hd
      have hq := congrArg (fun σ : FinitaryPosPerm ↦ σ.1 q) hperm.symm
      simpa using hq
    have hsub : ∀ i j : ℕ+, (i, j) ∈ D → (i, j) ∈ rotheDiagram (rowDotPerm D) := by
      intro i j hij
      rw [mem_rotheDiagram_iff, rowDotPerm_apply, hcol j]
      exact ⟨lt_rowDotCol_of_mem hij, lt_colDotRow_of_mem hij⟩
    have hsup : ∀ i j : ℕ+, (i, j) ∈ rotheDiagram (rowDotPerm D) → (i, j) ∈ D := by
      intro i
      refine PNat.strongInductionOn
        (p := fun i ↦ ∀ j : ℕ+, (i, j) ∈ rotheDiagram (rowDotPerm D) → (i, j) ∈ D) i
        fun i ih j hij ↦ ?_
      rw [mem_rotheDiagram_iff, rowDotPerm_apply, hcol j] at hij
      rcases hij with ⟨hj_dot, hi_dot⟩
      by_contra hnot
      have hj'_exists : ∃ j' : ℕ+, (i, j') ∈ D ∧ j < j' := by
        rcases exists_of_lt_rowDotCol hj_dot with ⟨j', hj', hjj'⟩ | ⟨i', hi', hdot⟩
        · refine ⟨j', hj', lt_of_le_of_ne hjj' ?_⟩
          rintro rfl
          exact hnot hj'
        · exfalso
          have h1 : colDotRow D j = i' := by
            rw [← hdot]
            exact isDotted_iff_forall_eq.mp hd i'
          rw [h1] at hi_dot
          exact hi'.not_gt hi_dot
      obtain ⟨j', hj'D, hjj'⟩ := hj'_exists
      have hi_j' : i < colDotRow D j' := lt_colDotRow_of_mem hj'D
      let Rlt : Finset ℕ+ := Finset.Ico (1 : ℕ+) i
      let Sgt : Finset ℕ+ := Rlt.filter fun i' ↦ j' < rowDotCol D i'
      let Sle : Finset ℕ+ := Rlt.filter fun i' ↦ ¬ j' < rowDotCol D i'
      have hR_split : Sgt.card + Sle.card = Rlt.card :=
        Finset.card_filter_add_card_filter_not (s := Rlt) (p := fun i' ↦ j' < rowDotCol D i')
      have hR_card : Rlt.card + 1 = (i : ℕ) := by
        have hipos : 1 ≤ (i : ℕ) := i.pos
        simp only [Rlt, PNat.card_Ico, PNat.one_coe]
        omega
      have hv_card : (D.filter fun p ↦ p.2 = j' ∧ p.1 < i).card = Sgt.card := by
        refine Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i' hi' ↦ ?_)
        · simp only [Finset.mem_filter, Sgt, Rlt, Finset.mem_Ico] at hp ⊢
          rcases hp with ⟨hpD, hp2, hp1⟩
          refine ⟨⟨bot_le, hp1⟩, ?_⟩
          simpa [hp2] using lt_rowDotCol_of_mem hpD
        · simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.1.trans hp₂.2.1.symm)
        · simp only [Sgt, Rlt, Finset.mem_filter, Finset.mem_Ico] at hi'
          rcases hi' with ⟨⟨_, hi'lt⟩, hi'gt⟩
          have hmem_rothe : (i', j') ∈ rotheDiagram (rowDotPerm D) := by
            rw [mem_rotheDiagram_iff, rowDotPerm_apply, hcol j']
            exact ⟨hi'gt, hi'lt.trans hi_j'⟩
          have hi'D : (i', j') ∈ D := ih i' hi'lt j' hmem_rothe
          exact ⟨(i', j'), Finset.mem_filter.mpr ⟨hi'D, rfl, hi'lt⟩, rfl⟩
      let Clt : Finset ℕ+ := Finset.Ico (1 : ℕ+) j'
      let B : Finset ℕ+ := Clt.filter fun k ↦ (i, k) ∈ D
      let E : Finset ℕ+ := Clt.filter fun k ↦ (i, k) ∉ D
      have hC_split : B.card + E.card = Clt.card :=
        Finset.card_filter_add_card_filter_not (s := Clt) (p := fun k ↦ (i, k) ∈ D)
      have hC_card : Clt.card + 1 = (j' : ℕ) := by
        have hjpos : 1 ≤ (j' : ℕ) := j'.pos
        simp only [Clt, PNat.card_Ico, PNat.one_coe]
        omega
      have hb_card : (D.filter fun p ↦ p.1 = i ∧ p.2 < j').card = B.card := by
        refine Finset.card_bij (fun p _ ↦ p.2)
          (fun ⟨a, b⟩ hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, B, Clt, Finset.mem_Ico] at hp ⊢
          exact ⟨⟨bot_le, hp.2.2⟩, hp.2.1 ▸ hp.1⟩
        · simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h
        · simp only [B, Clt, Finset.mem_filter, Finset.mem_Ico] at hk
          exact ⟨(i, k), Finset.mem_filter.mpr ⟨hk.2, rfl, hk.1.2⟩, rfl⟩
      have himg_sub : Sle.image (rowDotCol D) ⊆ E := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨i', hi', rfl⟩ := hk
        simp only [Sle, Rlt, Finset.mem_filter, Finset.mem_Ico, not_lt] at hi'
        rcases hi' with ⟨⟨_, hi'lt⟩, hi'le⟩
        have hne : rowDotCol D i' ≠ j' := by
          intro heq
          have h1 : colDotRow D j' = i' := by
            rw [← heq]
            exact isDotted_iff_forall_eq.mp hd i'
          rw [h1] at hi_j'
          exact hi'lt.not_gt hi_j'
        have hnotD : (i, rowDotCol D i') ∉ D := by
          intro hmem
          have h1 := lt_colDotRow_of_mem hmem
          rw [isDotted_iff_forall_eq.mp hd i'] at h1
          exact hi'lt.not_gt h1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨bot_le, lt_of_le_of_ne hi'le hne⟩, hnotD⟩
      have hjE : j ∈ E :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨bot_le, hjj'⟩, hnot⟩
      have hj_notMem : j ∉ Sle.image (rowDotCol D) := by
        intro hk
        rw [Finset.mem_image] at hk
        obtain ⟨i', hi', heq⟩ := hk
        simp only [Sle, Rlt, Finset.mem_filter, Finset.mem_Ico] at hi'
        have h1 : colDotRow D j = i' := by
          rw [← heq]
          exact isDotted_iff_forall_eq.mp hd i'
        rw [h1] at hi_dot
        exact hi'.1.2.not_gt hi_dot
      have hE_ge : Sle.card + 1 ≤ E.card := by
        have hsub_ins : insert j (Sle.image (rowDotCol D)) ⊆ E :=
          Finset.insert_subset_iff.mpr ⟨hjE, himg_sub⟩
        have hcard_le := Finset.card_le_card hsub_ins
        rw [Finset.card_insert_of_notMem hj_notMem,
          Finset.card_image_of_injective _ (rowDotCol_injective D)] at hcard_le
        exact hcard_le
      have heq_lab := he hj'D
      rw [hLabel_def, vLabel_def, hb_card, hv_card] at heq_lab
      omega
    ext ⟨i, j⟩
    exact ⟨hsub i j, hsup i j⟩

/-- A bubble diagram is a Rothe diagram if and only if it satisfies the numbering condition and
the dot rule. -/
theorem isRotheDiagram_iff_enumerated_and_dotted (D : BubbleDiagram) :
    IsRotheDiagram D ↔ IsEnumerated D ∧ IsDotted D :=
  (isRotheDiagram_iff_dotted_and_enumerated D).trans and_comm

/-- A bubble diagram is a Rothe diagram if and only if it satisfies both popping rules and the
numbering condition. -/
theorem isRotheDiagram_iff_popping_and_enumerated (D : BubbleDiagram) :
    IsRotheDiagram D ↔ IsVerticalPopping D ∧ IsHorizontalPopping D ∧ IsEnumerated D := by
  rw [isRotheDiagram_iff_dotted_and_enumerated,
    isDotted_iff_isVerticalPopping_and_isHorizontalPopping, and_assoc]

/-- A bubble diagram is a Rothe diagram if and only if it satisfies both popping rules and the
southwest rule. -/
theorem isRotheDiagram_iff_popping_and_southwest (D : BubbleDiagram) :
    IsRotheDiagram D ↔ IsVerticalPopping D ∧ IsHorizontalPopping D ∧ IsSouthwest D := by
  rw [isRotheDiagram_iff_dotted_and_southwest,
    isDotted_iff_isVerticalPopping_and_isHorizontalPopping, and_assoc]

end DottedAndEnumeratedCharacterization

section MainCharacterization

/-- Five-way characterization of finite Rothe diagrams: for any finite bubble diagram `D`, being a
Rothe diagram is equivalent to each of the four characterizing rule pairs (vertical popping and
empty cell gap, numbering and dot, dot and southwest, numbering and step-out avoidance). -/
theorem rotheDiagram_tfae (D : BubbleDiagram) :
    List.TFAE
      [IsRotheDiagram D,
       IsVerticalPopping D ∧ IsEmptyCellGap D,
       IsEnumerated D ∧ IsDotted D,
       IsDotted D ∧ IsSouthwest D,
       IsEnumerated D ∧ IsStepOutAvoiding D] := by
  refine List.tfae_of_forall (b := IsRotheDiagram D) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isRotheDiagram_iff_verticalPopping_and_emptyCellGap D).symm
  · exact (isRotheDiagram_iff_enumerated_and_dotted D).symm
  · exact (isRotheDiagram_iff_dotted_and_southwest D).symm
  · exact (isRotheDiagram_iff_enumerated_and_stepOutAvoiding D).symm

/-- Vertical popping plus the empty cell gap rule is equivalent to the numbering condition plus the
dot rule. -/
theorem isVerticalPopping_and_emptyCellGap_iff_enumerated_and_dotted (D : BubbleDiagram) :
    (IsVerticalPopping D ∧ IsEmptyCellGap D) ↔ (IsEnumerated D ∧ IsDotted D) :=
  (rotheDiagram_tfae D).out 2 3

/-- Vertical popping plus the empty cell gap rule is equivalent to the dot rule plus the
southwest rule. -/
theorem isVerticalPopping_and_emptyCellGap_iff_dotted_and_southwest (D : BubbleDiagram) :
    (IsVerticalPopping D ∧ IsEmptyCellGap D) ↔ (IsDotted D ∧ IsSouthwest D) :=
  (rotheDiagram_tfae D).out 2 4

/-- Vertical popping plus the empty cell gap rule is equivalent to the numbering condition plus
step-out avoidance. -/
theorem isVerticalPopping_and_emptyCellGap_iff_enumerated_and_stepOutAvoiding (D : BubbleDiagram) :
    (IsVerticalPopping D ∧ IsEmptyCellGap D) ↔ (IsEnumerated D ∧ IsStepOutAvoiding D) :=
  (rotheDiagram_tfae D).out 2 5

/-- The numbering condition plus the dot rule is equivalent to the dot rule plus the southwest
rule. -/
theorem isEnumerated_and_dotted_iff_dotted_and_southwest (D : BubbleDiagram) :
    (IsEnumerated D ∧ IsDotted D) ↔ (IsDotted D ∧ IsSouthwest D) :=
  (rotheDiagram_tfae D).out 3 4

/-- The numbering condition plus the dot rule is equivalent to the numbering condition plus
step-out avoidance. -/
theorem isEnumerated_and_dotted_iff_enumerated_and_stepOutAvoiding (D : BubbleDiagram) :
    (IsEnumerated D ∧ IsDotted D) ↔ (IsEnumerated D ∧ IsStepOutAvoiding D) :=
  (rotheDiagram_tfae D).out 3 5

/-- The dot rule plus the numbering condition is equivalent to the numbering condition plus
step-out avoidance. -/
theorem isDotted_and_enumerated_iff_enumerated_and_stepOutAvoiding (D : BubbleDiagram) :
    (IsDotted D ∧ IsEnumerated D) ↔ (IsEnumerated D ∧ IsStepOutAvoiding D) :=
  and_comm.trans (isEnumerated_and_dotted_iff_enumerated_and_stepOutAvoiding D)

/-- The dot rule plus the southwest rule is equivalent to the numbering condition plus step-out
avoidance. -/
theorem isDotted_and_southwest_iff_enumerated_and_stepOutAvoiding (D : BubbleDiagram) :
    (IsDotted D ∧ IsSouthwest D) ↔ (IsEnumerated D ∧ IsStepOutAvoiding D) :=
  (rotheDiagram_tfae D).out 4 5

/-- Every Rothe diagram satisfies all seven diagram properties: southwest, dot, vertical popping,
horizontal popping, numbering, step-out avoidance, and empty cell gap. -/
theorem rotheDiagram_satisfies_all_rules {D : BubbleDiagram} (h : IsRotheDiagram D) :
    IsSouthwest D ∧ IsDotted D ∧ IsVerticalPopping D ∧ IsHorizontalPopping D ∧
      IsEnumerated D ∧ IsStepOutAvoiding D ∧ IsEmptyCellGap D := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨isSouthwest_rotheDiagram w, isDotted_rotheDiagram w, isVerticalPopping_rotheDiagram w,
    isHorizontalPopping_rotheDiagram w, isEnumerated_rotheDiagram w,
    isStepOutAvoiding_rotheDiagram w, isEmptyCellGap_rotheDiagram w⟩

/-- A bubble diagram is a Rothe diagram if and only if it satisfies all seven diagram rules. -/
theorem isRotheDiagram_iff_all_rules (D : BubbleDiagram) :
    IsRotheDiagram D ↔
      IsSouthwest D ∧ IsDotted D ∧ IsVerticalPopping D ∧ IsHorizontalPopping D ∧
        IsEnumerated D ∧ IsStepOutAvoiding D ∧ IsEmptyCellGap D :=
  ⟨rotheDiagram_satisfies_all_rules,
    fun h ↦ (isRotheDiagram_iff_dotted_and_southwest D).mpr ⟨h.2.1, h.1⟩⟩

end MainCharacterization

section ToyExamplesAndIndependence

/-- The 12-bubble diagram `exRothe152869347` is a Rothe diagram. -/
theorem isRotheDiagram_exRothe152869347 : IsRotheDiagram exRothe152869347 :=
  ⟨perm152869347, rotheDiagram_perm152869347.symm⟩

/-- The 12-bubble Rothe diagram `exRothe152869347` satisfies the southwest rule. -/
theorem isSouthwest_exRothe152869347 : IsSouthwest exRothe152869347 :=
  rotheDiagram_perm152869347 ▸ isSouthwest_rotheDiagram perm152869347

/-- The 2-bubble diagram `exRothe231` is a Rothe diagram. -/
theorem isRotheDiagram_exRothe231 : IsRotheDiagram exRothe231 :=
  ⟨perm231, rotheDiagram_perm231.symm⟩

/-- The non-Rothe diagram `exD1 = {(1, 1), (2, 2)}` violates the horizontal popping rule because
the bubble `(2, 2)` lies strictly to the right of the column dot `(2, 1)`. -/
theorem not_isHorizontalPopping_exD1 : ¬ IsHorizontalPopping exD1 := by
  have htr : transpose exD1 = exD1 := by decide
  rw [isHorizontalPopping_iff_isVerticalPopping_transpose, htr]
  exact not_isVerticalPopping_exD1

/-- The non-Rothe diagram `exD2 = {(1, 2), (2, 1)}` is vacuously step-out avoiding because it has
no strictly northeast pair of bubbles (though `exD2` is not enumerated). -/
theorem isStepOutAvoiding_exD2 : IsStepOutAvoiding exD2 := by
  have hmem : ∀ p ∈ exD2, (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) := by decide
  intro i₁ j₁ i₂ j₂ ⟨h₁, h₂, hi, hj, _⟩
  rcases hmem (i₁, j₁) h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hmem (i₂, j₂) h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hi.false
  · exact hj.not_gt (by decide)
  · exact hi.not_gt (by decide)
  · exact hi.false

/-- Complete rule profile of the 12-bubble Rothe diagram `exRothe152869347`: it is nonempty and
satisfies `IsRotheDiagram` as well as all seven diagram rules. -/
theorem exRothe152869347_rule_profile :
    exRothe152869347.Nonempty ∧ IsRotheDiagram exRothe152869347 ∧
      IsSouthwest exRothe152869347 ∧ IsDotted exRothe152869347 ∧
      IsVerticalPopping exRothe152869347 ∧ IsHorizontalPopping exRothe152869347 ∧
      IsEnumerated exRothe152869347 ∧ IsStepOutAvoiding exRothe152869347 ∧
      IsEmptyCellGap exRothe152869347 :=
  ⟨⟨(2, 2), by decide⟩, isRotheDiagram_exRothe152869347,
    rotheDiagram_satisfies_all_rules isRotheDiagram_exRothe152869347⟩

/-- Complete rule profile of the 2-bubble Rothe diagram `exRothe231`: it is nonempty and satisfies
`IsRotheDiagram` as well as all seven diagram rules. -/
theorem exRothe231_rule_profile :
    exRothe231.Nonempty ∧ IsRotheDiagram exRothe231 ∧
      IsSouthwest exRothe231 ∧ IsDotted exRothe231 ∧
      IsVerticalPopping exRothe231 ∧ IsHorizontalPopping exRothe231 ∧
      IsEnumerated exRothe231 ∧ IsStepOutAvoiding exRothe231 ∧
      IsEmptyCellGap exRothe231 :=
  ⟨⟨(1, 1), by decide⟩, isRotheDiagram_exRothe231,
    rotheDiagram_satisfies_all_rules isRotheDiagram_exRothe231⟩

/-- Complete rule profile of the non-Rothe diagram `exD1 = {(1, 1), (2, 2)}`: it satisfies the
southwest, numbering, and empty cell gap rules, while failing `IsRotheDiagram`, the dot rule,
vertical popping, horizontal popping, and step-out avoidance. -/
theorem exD1_rule_profile :
    IsSouthwest exD1 ∧ IsEnumerated exD1 ∧ IsEmptyCellGap exD1 ∧
      ¬ IsRotheDiagram exD1 ∧ ¬ IsDotted exD1 ∧ ¬ IsVerticalPopping exD1 ∧
      ¬ IsHorizontalPopping exD1 ∧ ¬ IsStepOutAvoiding exD1 :=
  ⟨isSouthwest_exD1, isEnumerated_exD1, isEmptyCellGap_exD1,
    not_isRotheDiagram_exD1, not_isDotted_exD1, not_isVerticalPopping_exD1,
    not_isHorizontalPopping_exD1, not_isStepOutAvoiding_exD1⟩

/-- Complete rule profile of the non-Rothe diagram `exD2 = {(1, 2), (2, 1)}`: it satisfies the dot,
vertical popping, horizontal popping, and (vacuously) step-out avoidance rules, while failing
`IsRotheDiagram`, the southwest rule, the numbering condition, and the empty cell gap rule. -/
theorem exD2_rule_profile :
    IsDotted exD2 ∧ IsVerticalPopping exD2 ∧ IsHorizontalPopping exD2 ∧
      IsStepOutAvoiding exD2 ∧ ¬ IsRotheDiagram exD2 ∧ ¬ IsSouthwest exD2 ∧
      ¬ IsEnumerated exD2 ∧ ¬ IsEmptyCellGap exD2 :=
  ⟨isDotted_exD2, isVerticalPopping_exD2, isHorizontalPopping_exD2,
    isStepOutAvoiding_exD2, not_isRotheDiagram_exD2, not_isSouthwest_exD2,
    not_isEnumerated_exD2, not_isEmptyCellGap_exD2⟩

/-- The vertical and horizontal popping rules are independent of each other, as witnessed by the
single-bubble diagrams `{(1, 2)}` and `{(2, 1)}`. -/
theorem popping_rules_independent :
    (∃ D : BubbleDiagram, IsVerticalPopping D ∧ ¬ IsHorizontalPopping D) ∧
      (∃ D : BubbleDiagram, IsHorizontalPopping D ∧ ¬ IsVerticalPopping D) := by
  let D : BubbleDiagram := {((1 : ℕ+), (2 : ℕ+))}
  have hvD : IsVerticalPopping D := by
    intro i' i j hi' _ hmem
    have hi1 : i = 1 := by
      simp only [D, Finset.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem.1
    rw [hi1] at hi'
    exact (one_le : (1 : ℕ+) ≤ i').not_gt hi'
  have nhhD : ¬ IsHorizontalPopping D := by
    intro hh
    have hc : colDotRow D 1 = 1 := by
      refine le_antisymm (colDotRow_le_of_forall (fun i' hi' ↦ ?_) (fun j' hj' ↦ ?_)) bot_le
      · simp only [D, Finset.mem_singleton, Prod.mk.injEq] at hi'
        exact absurd hi'.2 (by decide)
      · exact absurd hj' (not_lt.mpr bot_le)
    have hlt : (1 : ℕ+) < 2 := by decide
    have hmem : ((1 : ℕ+), (2 : ℕ+)) ∈ D := by simp [D]
    exact hh hlt hc hmem
  refine ⟨⟨D, hvD, nhhD⟩, ⟨transpose D, ?_, ?_⟩⟩
  · rwa [isHorizontalPopping_iff_isVerticalPopping_transpose, transpose_transpose]
  · rwa [← isHorizontalPopping_iff_isVerticalPopping_transpose]

/-- Joint non-vacuity and pairwise independence summary for the Rothe diagram rules:
1. All rules are jointly satisfiable on the nontrivial benchmark Rothe diagram `exRothe152869347`.
2. `exD1` separates `{IsSouthwest, IsEnumerated, IsEmptyCellGap}` from `IsRotheDiagram` and from
   `IsDotted`, `IsVerticalPopping`, `IsHorizontalPopping`, and `IsStepOutAvoiding`.
3. `exD2` separates `{IsDotted, IsVerticalPopping, IsHorizontalPopping, IsStepOutAvoiding}` from
   `IsRotheDiagram` and from `IsSouthwest`, `IsEnumerated`, and `IsEmptyCellGap`.
4. Every single rule alone, as well as the pairs `(IsSouthwest, IsEnumerated)`,
   `(IsSouthwest, IsEmptyCellGap)`, `(IsEnumerated, IsEmptyCellGap)`, and
   `(IsDotted, IsStepOutAvoiding)`, fails to imply `IsRotheDiagram`. -/
theorem rules_nonvacuity_and_independence :
    (∃ D : BubbleDiagram, D.Nonempty ∧ IsRotheDiagram D ∧
      IsSouthwest D ∧ IsDotted D ∧ IsVerticalPopping D ∧ IsHorizontalPopping D ∧
      IsEnumerated D ∧ IsStepOutAvoiding D ∧ IsEmptyCellGap D) ∧
    (∃ D : BubbleDiagram,
      IsSouthwest D ∧ IsEnumerated D ∧ IsEmptyCellGap D ∧
      ¬ IsRotheDiagram D ∧ ¬ IsDotted D ∧ ¬ IsVerticalPopping D ∧
      ¬ IsHorizontalPopping D ∧ ¬ IsStepOutAvoiding D) ∧
    (∃ D : BubbleDiagram,
      IsDotted D ∧ IsVerticalPopping D ∧ IsHorizontalPopping D ∧ IsStepOutAvoiding D ∧
      ¬ IsRotheDiagram D ∧ ¬ IsSouthwest D ∧ ¬ IsEnumerated D ∧ ¬ IsEmptyCellGap D) ∧
    (∃ D : BubbleDiagram, IsVerticalPopping D ∧ ¬ IsHorizontalPopping D) ∧
    (∃ D : BubbleDiagram, IsHorizontalPopping D ∧ ¬ IsVerticalPopping D) :=
  ⟨⟨exRothe152869347, exRothe152869347_rule_profile⟩,
    ⟨exD1, exD1_rule_profile⟩,
    ⟨exD2, exD2_rule_profile⟩,
    popping_rules_independent⟩

end ToyExamplesAndIndependence

end Papers.arxiv_2303_11392
