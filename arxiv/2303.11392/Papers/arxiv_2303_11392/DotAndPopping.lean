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

public import Papers.arxiv_2303_11392.Basic

/-!
# Dot, Popping, and Empty Cell Gap Rules for Rothe Diagrams

This module formalizes Sections 2.2, 2.5, and the vertical-popping/empty-cell-gap and
dot/southwest characterizations of Ben Gillen and Jonathan Michala,
*Characterizing Rothe Diagrams* (`arXiv:2303.11392`):

1. **Row dots, column dots, and the dot rule**: inductive definitions `rowDotCol` and
   `colDotRow`, their finitary permutations `rowDotPerm` and `colDotPerm`, the predicate
   `IsDotted`, and the proof that every Rothe diagram $\mathbb{D}(w)$ satisfies the dot rule
   with dots at $(i, w(i))$.
2. **Vertical and horizontal popping rules**: `IsVerticalPopping`, `IsHorizontalPopping`, and
   the equivalence `isDotted_iff_isVerticalPopping_and_isHorizontalPopping`.
3. **Dot + southwest characterization**: `isRotheDiagram_iff_dotted_and_southwest`.
4. **Empty cell gap rule and vertical popping + gap characterization**: `hasBubbleWithBasement`,
   `finalCol`, `IsFinalBubble`, `gapBoxFinalBubbles`, `IsEmptyCellGap`, the proof that Rothe
   diagrams satisfy the empty cell gap rule, and
   `isRotheDiagram_iff_verticalPopping_and_emptyCellGap`.
5. **Concrete examples**: verification of dot, popping, and empty cell gap properties on
   $\mathbb{D}(152869347)$, $D_1$, and $D_2$.

## Main declarations

- `Papers.arxiv_2303_11392.finalCol`, `hasBubbleWithBasement`, `IsFinalBubble`,
  `gapBoxFinalBubbles`, `IsEmptyCellGap`.
- `Papers.arxiv_2303_11392.rowDotCol`, `colDotRow`, `rowDotPerm`, `colDotPerm`, `rowDots`,
  `colDots`, `IsDotted`, `isDotted_iff_forall_eq`, `isDotted_iff_perm_inv`,
  `isDotted_rotheDiagram`, `rowDots_eq_colDots_rotheDiagram`.
- `Papers.arxiv_2303_11392.IsVerticalPopping`, `IsHorizontalPopping`,
  `isDotted_iff_isVerticalPopping_and_isHorizontalPopping`.
- `Papers.arxiv_2303_11392.isRotheDiagram_iff_dotted_and_southwest`.
- `Papers.arxiv_2303_11392.isEmptyCellGap_rotheDiagram`,
  `isRotheDiagram_iff_verticalPopping_and_emptyCellGap`, `exRothe152869347_gapBox_d`,
  `exRothe152869347_gapBoxes`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.2: `rowDotCol`,
  `colDotRow`, `rowDots`, `colDots`, `IsDotted`, `isDotted_rotheDiagram`,
  `rowDots_eq_colDots_rotheDiagram`, `IsVerticalPopping`, `IsHorizontalPopping`,
  `isVerticalPopping_rotheDiagram`, `isHorizontalPopping_rotheDiagram`,
  `isDotted_iff_isVerticalPopping_and_isHorizontalPopping`, `isDotted_exRothe152869347`,
  `not_isDotted_exD1`, `isDotted_exD2`, `isVerticalPopping_exRothe152869347`,
  `isHorizontalPopping_exRothe152869347`, `not_isVerticalPopping_exD1`, `isVerticalPopping_exD2`,
  `isHorizontalPopping_exD2`.
- Section 2.5:
  `hasBubbleWithBasement`, `finalCol`, `IsFinalBubble`, `gapBoxFinalBubbles`, `IsEmptyCellGap`,
  `isEmptyCellGap_rotheDiagram`, `isEmptyCellGap_exRothe152869347`, `exRothe152869347_gapBox_d`,
  `exRothe152869347_gapBoxes`, `isEmptyCellGap_exD1`, `not_isEmptyCellGap_exD2`.
- Section 3: `isRotheDiagram_iff_verticalPopping_and_emptyCellGap`,
  `isRotheDiagram_iff_dotted_and_southwest`.

## Formalization Notes

In `main.tex` Section 2.5, the text for box $d$ writes $\mathcal{B}_{(7,7)}$ while
`fig:ecg_main` depicts $\mathcal{B}_{(6,7)}$ (witnessed by `exRothe152869347_gapBox_d`:
$(6,7) \in \mathbb{D}(152869347)$ and $(7,7) \notin \mathbb{D}(152869347)$); `gapBoxFinalBubbles`
also interprets $\mathcal{B}_{(i_0, w_0+n+1)} \subset \mathbb{N}^+ \times \mathbb{N}$ in
`(row, col)` order as used in the text and figures.
-/

public section

namespace Papers.arxiv_2303_11392

section FinalBubblesAndRowDots

/-- Presence of a bubble in row `i` and column `j : ℕ`, where column `0` carries a basement
bubble in every row. -/
@[expose] def hasBubbleWithBasement (D : BubbleDiagram) (i : ℕ+) (j : ℕ) : Prop :=
  j = 0 ∨ ∃ j' : ℕ+, (j' : ℕ) = j ∧ (i, j') ∈ D

theorem hasBubbleWithBasement_def (D : BubbleDiagram) (i : ℕ+) (j : ℕ) :
    hasBubbleWithBasement D i j ↔ j = 0 ∨ ∃ j' : ℕ+, (j' : ℕ) = j ∧ (i, j') ∈ D :=
  Iff.rfl

@[simp]
theorem hasBubbleWithBasement_zero (D : BubbleDiagram) (i : ℕ+) :
    hasBubbleWithBasement D i 0 :=
  Or.inl rfl

@[simp, grind =]
theorem hasBubbleWithBasement_pnat (D : BubbleDiagram) (i j : ℕ+) :
    hasBubbleWithBasement D i (j : ℕ) ↔ (i, j) ∈ D := by
  simp only [hasBubbleWithBasement, PNat.ne_zero, false_or]
  exact ⟨fun ⟨j', hj', hmem⟩ ↦ PNat.eq hj' ▸ hmem, fun hmem ↦ ⟨j, rfl, hmem⟩⟩

/-- The column index (`0` if row `i` is empty, otherwise the rightmost bubble column) of the
final bubble in row `i` of `D`. -/
@[expose] def finalCol (D : BubbleDiagram) (i : ℕ+) : ℕ :=
  ((D.filter (·.1 = i)).image (fun p ↦ (p.2 : ℕ))).sup id

theorem finalCol_def (D : BubbleDiagram) (i : ℕ+) :
    finalCol D i = ((D.filter (·.1 = i)).image (fun p ↦ (p.2 : ℕ))).sup id :=
  rfl

/-- A cell `(i, j)` with `j : ℕ` is the final bubble in row `i` of `D` iff `j = finalCol D i`. -/
@[expose] def IsFinalBubble (D : BubbleDiagram) (i : ℕ+) (j : ℕ) : Prop :=
  j = finalCol D i

theorem isFinalBubble_def (D : BubbleDiagram) (i : ℕ+) (j : ℕ) :
    IsFinalBubble D i j ↔ j = finalCol D i :=
  Iff.rfl

theorem lt_succPNat_finalCol_iff {D : BubbleDiagram} {i j : ℕ+} :
    j < (finalCol D i).succPNat ↔ ∃ j' : ℕ+, (i, j') ∈ D ∧ j ≤ j' := by
  constructor
  · intro hj
    have hjle : (j : ℕ) ≤ finalCol D i := by
      have := (PNat.coe_lt_coe j (finalCol D i).succPNat).mpr hj
      rw [Nat.succPNat_coe] at this
      omega
    have hne : ((D.filter (·.1 = i)).image (fun p ↦ (p.2 : ℕ))).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : finalCol D i = 0 := by simp [finalCol, hempty]
      have hjpos := j.pos
      omega
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    have hle_m : (j : ℕ) ≤ m := by
      change ((D.filter (·.1 = i)).image (fun p ↦ (p.2 : ℕ))).sup id = id m at hsup
      change finalCol D i = m at hsup
      omega
    simp only [Finset.mem_image, Finset.mem_filter] at hm
    obtain ⟨⟨r, c⟩, ⟨hmem, hr⟩, hmc⟩ := hm
    cases hr
    refine ⟨c, hmem, ?_⟩
    change (j : ℕ) ≤ (c : ℕ)
    change (c : ℕ) = m at hmc
    omega
  · rintro ⟨j', hj', hjj'⟩
    have hmem : (j' : ℕ) ∈ (D.filter (·.1 = i)).image (fun p ↦ (p.2 : ℕ)) :=
      Finset.mem_image.mpr ⟨(i, j'), Finset.mem_filter.mpr ⟨hj', rfl⟩, rfl⟩
    have hle : (j' : ℕ) ≤ finalCol D i := Finset.le_sup (f := id) hmem
    have hcoe : (j : ℕ) ≤ (j' : ℕ) := hjj'
    change (j : ℕ) < ((finalCol D i).succPNat : ℕ)
    rw [Nat.succPNat_coe]
    omega

theorem le_finalCol_of_mem {D : BubbleDiagram} {i j : ℕ+} (h : (i, j) ∈ D) :
    (j : ℕ) ≤ finalCol D i := by
  have hlt : j < (finalCol D i).succPNat := lt_succPNat_finalCol_iff.mpr ⟨j, h, le_rfl⟩
  have := (PNat.coe_lt_coe j (finalCol D i).succPNat).mpr hlt
  rw [Nat.succPNat_coe] at this
  omega

theorem hasBubbleWithBasement_finalCol (D : BubbleDiagram) (i : ℕ+) :
    hasBubbleWithBasement D i (finalCol D i) := by
  by_cases h0 : finalCol D i = 0
  · exact Or.inl h0
  · have hlt1 : (1 : ℕ+) < (finalCol D i).succPNat := by
      change (1 : ℕ) < ((finalCol D i).succPNat : ℕ)
      rw [Nat.succPNat_coe]
      omega
    obtain ⟨j', hj', _⟩ := lt_succPNat_finalCol_iff.mp hlt1
    have hne : ((D.filter (·.1 = i)).image (fun p ↦ (p.2 : ℕ))).Nonempty :=
      ⟨(j' : ℕ), Finset.mem_image.mpr ⟨(i, j'), Finset.mem_filter.mpr ⟨hj', rfl⟩, rfl⟩⟩
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    simp only [Finset.mem_image, Finset.mem_filter] at hm
    obtain ⟨⟨r, c⟩, ⟨hmem, hr⟩, hmc⟩ := hm
    cases hr
    exact Or.inr ⟨c, hmc.trans hsup.symm, hmem⟩

theorem isFinalBubble_iff {D : BubbleDiagram} {i : ℕ+} {j : ℕ} :
    IsFinalBubble D i j ↔
      hasBubbleWithBasement D i j ∧ ∀ k : ℕ, j < k → ¬ hasBubbleWithBasement D i k := by
  constructor
  · rintro rfl
    refine ⟨hasBubbleWithBasement_finalCol D i, fun k hk hbub ↦ ?_⟩
    rcases hbub with rfl | ⟨j', rfl, hj'⟩
    · omega
    · have := le_finalCol_of_mem hj'
      omega
  · rintro ⟨hbub, hmax⟩
    change j = finalCol D i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmax (finalCol D i) hlt (hasBubbleWithBasement_finalCol D i)
    · rcases hbub with rfl | ⟨j', rfl, hj'⟩
      · omega
      · exact absurd (le_finalCol_of_mem hj') (not_le.mpr hgt)

private def firstNotMemAux (prev : List ℕ+) : ℕ → ℕ+ → ℕ+
  | 0, j => j
  | k + 1, j => if j ∈ prev then firstNotMemAux prev k (j + 1) else j

private def countGe (prev : List ℕ+) (j : ℕ+) : ℕ :=
  (prev.filter (fun x ↦ decide (j ≤ x))).length

private lemma countGe_le_length (prev : List ℕ+) (j : ℕ+) : countGe prev j ≤ prev.length :=
  List.length_filter_le _ _

private lemma filter_length_le_of_imp {α : Type*} (p q : α → Bool) (L : List α)
    (h : ∀ x, p x = true → q x = true) : (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a <;> simp <;> omega
    · have hq : q a = true := h a hp
      simp [hq, ih]

private lemma countGe_succ_lt {prev : List ℕ+} {j : ℕ+} (hj : j ∈ prev) :
    countGe prev (j + 1) < countGe prev j := by
  unfold countGe
  induction prev with
  | nil => simp at hj
  | cons a t ih =>
    simp only [List.mem_cons] at hj
    simp only [List.filter_cons]
    have himp : ∀ x : ℕ+, decide (j + 1 ≤ x) = true → decide (j ≤ x) = true := by
      intro x hx
      rw [decide_eq_true_eq] at hx ⊢
      exact le_trans (PNat.lt_add_right j 1).le hx
    rcases hj with rfl | hjt
    · have h2 : decide (j + 1 ≤ j) = false := decide_eq_false (PNat.lt_add_right j 1).not_ge
      have hle := filter_length_le_of_imp (fun x ↦ decide (j + 1 ≤ x)) (fun x ↦ decide (j ≤ x)) t
        himp
      simp [h2]
      omega
    · have ih' := ih hjt
      by_cases ha1 : j + 1 ≤ a
      · have ha2 : j ≤ a := le_trans (PNat.lt_add_right j 1).le ha1
        simp [ha1, ha2, ih']
      · by_cases ha2 : j ≤ a <;> simp [ha1, ha2] <;> omega

private lemma firstNotMemAux_spec (prev : List ℕ+) (k : ℕ) (j : ℕ+)
    (hk : countGe prev j ≤ k) :
    j ≤ firstNotMemAux prev k j ∧ firstNotMemAux prev k j ∉ prev ∧
      ∀ x : ℕ+, j ≤ x → x < firstNotMemAux prev k j → x ∈ prev := by
  induction k generalizing j with
  | zero =>
    have hnot : j ∉ prev := by
      intro hj
      have hpos : 0 < countGe prev j := by
        unfold countGe
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hj, by simp⟩)
      omega
    exact ⟨le_rfl, hnot, fun x hx1 hx2 ↦ absurd hx2 (not_lt.mpr hx1)⟩
  | succ k ih =>
    unfold firstNotMemAux
    split_ifs with hj
    · have hk' : countGe prev (j + 1) ≤ k := by
        have := countGe_succ_lt hj
        omega
      obtain ⟨h1, h2, h3⟩ := ih (j + 1) hk'
      refine ⟨le_trans (PNat.lt_add_right j 1).le h1, h2, fun x hxj hxr ↦ ?_⟩
      rcases eq_or_lt_of_le hxj with rfl | hlt
      · exact hj
      · refine h3 x ?_ hxr
        change (j : ℕ) + 1 ≤ (x : ℕ)
        have : (j : ℕ) < (x : ℕ) := hlt
        omega
    · exact ⟨le_rfl, hj, fun x hx1 hx2 ↦ absurd hx2 (not_lt.mpr hx1)⟩

private def firstNotMem (prev : List ℕ+) (j : ℕ+) : ℕ+ :=
  firstNotMemAux prev prev.length j

private lemma firstNotMem_spec (prev : List ℕ+) (j : ℕ+) :
    j ≤ firstNotMem prev j ∧ firstNotMem prev j ∉ prev ∧
      ∀ x : ℕ+, j ≤ x → x < firstNotMem prev j → x ∈ prev :=
  firstNotMemAux_spec prev prev.length j (countGe_le_length prev j)

/-- Prefix list `[rowDotCol D k, ..., rowDotCol D 1]` of the first `k` row-dot column indices
of `D`. -/
def rowDotPrefix (D : BubbleDiagram) : ℕ → List ℕ+
  | 0 => []
  | k + 1 =>
      let prev := rowDotPrefix D k
      firstNotMem prev (finalCol D k.succPNat).succPNat :: prev

/-- Column index $c_i$ of the row dot in row $i$ of `D`: the least $j \in \mathbb{N}^+$ strictly
to the right of all bubbles in row $i$ and avoiding all previous row dots $c_{i'}$ ($i' < i$). -/
def rowDotCol (D : BubbleDiagram) (i : ℕ+) : ℕ+ :=
  firstNotMem (rowDotPrefix D i.natPred) (finalCol D i).succPNat

theorem rowDotPrefix_length (D : BubbleDiagram) (k : ℕ) : (rowDotPrefix D k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rowDotPrefix, ih]

theorem rowDotPrefix_succ (D : BubbleDiagram) (k : ℕ) :
    rowDotPrefix D (k + 1) = rowDotCol D k.succPNat :: rowDotPrefix D k := by
  simp [rowDotPrefix, rowDotCol]

theorem mem_rowDotPrefix_iff (D : BubbleDiagram) (k : ℕ) (x : ℕ+) :
    x ∈ rowDotPrefix D k ↔ ∃ i' : ℕ+, i'.natPred < k ∧ rowDotCol D i' = x := by
  induction k with
  | zero => simp [rowDotPrefix]
  | succ k ih =>
    rw [rowDotPrefix_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i', hi', rfl⟩)
      · exact ⟨k.succPNat, by simp, rfl⟩
      · exact ⟨i', Nat.lt_succ_of_lt hi', rfl⟩
    · rintro ⟨i', hi', rfl⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
      · exact Or.inr ⟨i', hlt, rfl⟩
      · left
        have hi_eq : i' = k.succPNat := by
          rw [← PNat.succPNat_natPred i', heq]
        rw [hi_eq]

theorem mem_rowDotPrefix_natPred_iff (D : BubbleDiagram) (i x : ℕ+) :
    x ∈ rowDotPrefix D i.natPred ↔ ∃ i' : ℕ+, i' < i ∧ rowDotCol D i' = x := by
  rw [mem_rowDotPrefix_iff]
  simp only [PNat.natPred_lt_natPred]

theorem lt_rowDotCol_of_mem {D : BubbleDiagram} {i j : ℕ+} (h : (i, j) ∈ D) :
    j < rowDotCol D i := by
  have h1 : j < (finalCol D i).succPNat := lt_succPNat_finalCol_iff.mpr ⟨j, h, le_rfl⟩
  have h2 : (finalCol D i).succPNat ≤ rowDotCol D i :=
    (firstNotMem_spec (rowDotPrefix D i.natPred) (finalCol D i).succPNat).1
  exact lt_of_lt_of_le h1 h2

theorem rowDotCol_ne_of_lt {D : BubbleDiagram} {i' i : ℕ+} (h : i' < i) :
    rowDotCol D i ≠ rowDotCol D i' := by
  have hnot := (firstNotMem_spec (rowDotPrefix D i.natPred) (finalCol D i).succPNat).2.1
  intro heq
  apply hnot
  change rowDotCol D i ∈ rowDotPrefix D i.natPred
  rw [mem_rowDotPrefix_natPred_iff]
  exact ⟨i', h, heq.symm⟩

theorem rowDotCol_injective (D : BubbleDiagram) : Function.Injective (rowDotCol D) := by
  intro i₁ i₂ h
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd h.symm (rowDotCol_ne_of_lt hlt)
  · rfl
  · exact absurd h (rowDotCol_ne_of_lt hgt)

theorem exists_of_lt_rowDotCol {D : BubbleDiagram} {i j : ℕ+} (hj : j < rowDotCol D i) :
    (∃ j' : ℕ+, (i, j') ∈ D ∧ j ≤ j') ∨ (∃ i' : ℕ+, i' < i ∧ rowDotCol D i' = j) := by
  by_cases hfc : j < (finalCol D i).succPNat
  · exact Or.inl (lt_succPNat_finalCol_iff.mp hfc)
  · right
    have hge : (finalCol D i).succPNat ≤ j := not_lt.mp hfc
    have hj' : j < firstNotMem (rowDotPrefix D i.natPred) (finalCol D i).succPNat := hj
    have hmem := (firstNotMem_spec (rowDotPrefix D i.natPred) (finalCol D i).succPNat).2.2 j
      hge hj'
    exact (mem_rowDotPrefix_natPred_iff D i j).mp hmem

theorem rowDotCol_le_of_forall {D : BubbleDiagram} {i j : ℕ+}
    (hbub : ∀ j' : ℕ+, (i, j') ∈ D → j' < j)
    (hdot : ∀ i' : ℕ+, i' < i → rowDotCol D i' ≠ j) :
    rowDotCol D i ≤ j := by
  by_contra hlt
  rcases exists_of_lt_rowDotCol (not_le.mp hlt) with ⟨j', hj', hjj'⟩ | ⟨i', hi', heq⟩
  · exact (hbub j' hj').not_ge hjj'
  · exact hdot i' hi' heq

theorem rowDotCol_eq_iff {D : BubbleDiagram} {i j : ℕ+} :
    rowDotCol D i = j ↔
      (∀ j' : ℕ+, (i, j') ∈ D → j' < j) ∧
        (∀ i' : ℕ+, i' < i → rowDotCol D i' ≠ j) ∧
          ∀ k : ℕ+, k < j →
            (∃ j' : ℕ+, (i, j') ∈ D ∧ k ≤ j') ∨ (∃ i' : ℕ+, i' < i ∧ rowDotCol D i' = k) := by
  constructor
  · rintro rfl
    refine ⟨fun j' hj' ↦ lt_rowDotCol_of_mem hj',
      fun i' hi' h ↦ rowDotCol_ne_of_lt hi' h.symm,
      fun k hk ↦ exists_of_lt_rowDotCol hk⟩
  · rintro ⟨hbub, hdot, hmin⟩
    apply le_antisymm (rowDotCol_le_of_forall hbub hdot)
    by_contra hlt
    rcases hmin (rowDotCol D i) (not_le.mp hlt) with ⟨j', hj', hle⟩ | ⟨i', hi', heq⟩
    · exact (lt_rowDotCol_of_mem hj').not_ge hle
    · exact rowDotCol_ne_of_lt hi' heq.symm

theorem rowDotCol_eq_of_notMem {D : BubbleDiagram} {i j : ℕ+}
    (hbub : ∀ j' : ℕ+, (i, j') ∈ D → j' < j)
    (hdot : ∀ i' : ℕ+, i' < i → rowDotCol D i' ≠ j)
    (hmin : ∀ k : ℕ+, (∀ j' : ℕ+, (i, j') ∈ D → j' < k) → k < j →
      ∃ i' : ℕ+, i' < i ∧ rowDotCol D i' = k) :
    rowDotCol D i = j := by
  refine rowDotCol_eq_iff.mpr ⟨hbub, hdot, fun k hk ↦ ?_⟩
  by_cases hright : ∀ j' : ℕ+, (i, j') ∈ D → j' < k
  · exact Or.inr (hmin k hright hk)
  · push Not at hright
    exact Or.inl hright

theorem rowDotCol_eventually_eq_id (D : BubbleDiagram) :
    ∃ K : ℕ+, (∀ p ∈ D, p.1 < K ∧ p.2 < K) ∧
      (∀ i : ℕ+, i < K → rowDotCol D i < K) ∧
      (∀ i : ℕ+, K ≤ i → rowDotCol D i = i) := by
  classical
  let M : ℕ+ := (D.sup (fun p ↦ max (p.1 : ℕ) (p.2 : ℕ))).succPNat
  have hM : ∀ p ∈ D, p.1 < M ∧ p.2 < M := by
    intro p hp
    have hle : max (p.1 : ℕ) (p.2 : ℕ) ≤ D.sup (fun q ↦ max (q.1 : ℕ) (q.2 : ℕ)) :=
      Finset.le_sup (f := fun q ↦ max (q.1 : ℕ) (q.2 : ℕ)) hp
    change (p.1 : ℕ) < (M : ℕ) ∧ (p.2 : ℕ) < (M : ℕ)
    change (p.1 : ℕ) < D.sup (fun q ↦ max (q.1 : ℕ) (q.2 : ℕ)) + 1 ∧
      (p.2 : ℕ) < D.sup (fun q ↦ max (q.1 : ℕ) (q.2 : ℕ)) + 1
    omega
  let K : ℕ+ :=
    (max (M : ℕ) ((Finset.Ico (1 : ℕ+) M).sup (fun i ↦ (rowDotCol D i : ℕ)))).succPNat
  have hMK : M ≤ K := by
    change (M : ℕ) ≤ max (M : ℕ) ((Finset.Ico (1 : ℕ+) M).sup (fun i ↦ (rowDotCol D i : ℕ))) + 1
    omega
  have hltK : ∀ i : ℕ+, i < K → rowDotCol D i < K := by
    intro i hiK
    rcases lt_or_ge i M with hiM | hMi
    · have hmem : i ∈ Finset.Ico (1 : ℕ+) M := Finset.mem_Ico.mpr ⟨bot_le, hiM⟩
      have hle : (rowDotCol D i : ℕ) ≤
          (Finset.Ico (1 : ℕ+) M).sup (fun j ↦ (rowDotCol D j : ℕ)) :=
        Finset.le_sup (f := fun j ↦ (rowDotCol D j : ℕ)) hmem
      change (rowDotCol D i : ℕ) <
        max (M : ℕ) ((Finset.Ico (1 : ℕ+) M).sup (fun j ↦ (rowDotCol D j : ℕ))) + 1
      omega
    · have hcard : (rowDotPrefix D i.natPred).toFinset.card < (Finset.Ico (1 : ℕ+) K).card := by
        have h1 : (rowDotPrefix D i.natPred).toFinset.card ≤ (rowDotPrefix D i.natPred).length :=
          List.toFinset_card_le _
        rw [rowDotPrefix_length] at h1
        have h2 : (Finset.Ico (1 : ℕ+) K).card = K.natPred := by
          rw [PNat.card_Ico]
          simp [PNat.natPred]
        have h3 : i.natPred < K.natPred := PNat.natPred_lt_natPred.mpr hiK
        omega
      have hnot_sub : ¬ Finset.Ico (1 : ℕ+) K ⊆ (rowDotPrefix D i.natPred).toFinset := fun hsub ↦
        hcard.not_ge (Finset.card_le_card hsub)
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨x, hxIco, hxnot⟩ := hnot_sub
      rw [Finset.mem_Ico] at hxIco
      rw [List.mem_toFinset, mem_rowDotPrefix_natPred_iff] at hxnot
      push Not at hxnot
      have hnoBub : ∀ j' : ℕ+, (i, j') ∈ D → j' < x := fun j' hj' ↦
        absurd (lt_of_le_of_lt hMi (hM _ hj').1) (lt_irrefl _)
      have hle : rowDotCol D i ≤ x := rowDotCol_le_of_forall hnoBub (fun i' hi' h ↦ hxnot i' hi' h)
      exact lt_of_le_of_lt hle hxIco.2
  have hsurj : ∀ x : ℕ+, x < K → ∃ i : ℕ+, i < K ∧ rowDotCol D i = x := by
    have himg : (Finset.Ico (1 : ℕ+) K).image (rowDotCol D) = Finset.Ico (1 : ℕ+) K := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨i, hi, rfl⟩ := hy
        exact Finset.mem_Ico.mpr ⟨bot_le, hltK i (Finset.mem_Ico.mp hi).2⟩
      · rw [Finset.card_image_of_injective _ (rowDotCol_injective D)]
    intro x hx
    have hxmem : x ∈ (Finset.Ico (1 : ℕ+) K).image (rowDotCol D) :=
      himg.symm ▸ Finset.mem_Ico.mpr ⟨bot_le, hx⟩
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxmem
    exact ⟨i, (Finset.mem_Ico.mp hi).2, hix⟩
  have heq_id : ∀ n : ℕ, (K : ℕ) ≤ n → ∀ i : ℕ+, (i : ℕ) = n → rowDotCol D i = i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnK i rfl
      refine rowDotCol_eq_of_notMem ?_ ?_ ?_
      · intro j' hj'
        have hiM : M ≤ i := le_trans hMK (by change (K : ℕ) ≤ (i : ℕ); exact hnK)
        exact absurd (lt_of_le_of_lt hiM (hM _ hj').1) (lt_irrefl _)
      · intro i' hi' heq
        rcases lt_or_ge i' K with hi'K | hKi'
        · have := hltK i' hi'K
          rw [heq] at this
          have hKi : K ≤ i := by change (K : ℕ) ≤ (i : ℕ); exact hnK
          exact this.not_ge hKi
        · have hih := ih (i' : ℕ) hi' hKi' i' rfl
          rw [hih] at heq
          exact hi'.ne heq
      · intro k _ hklt
        rcases lt_or_ge k K with hkK | hKk
        · obtain ⟨i', hi'K, hi'k⟩ := hsurj k hkK
          have hKi : K ≤ i := by change (K : ℕ) ≤ (i : ℕ); exact hnK
          exact ⟨i', lt_of_lt_of_le hi'K hKi, hi'k⟩
        · exact ⟨k, hklt, ih (k : ℕ) hklt hKk k rfl⟩
  refine ⟨K, fun p hp ↦ ⟨(hM p hp).1.trans_le hMK, (hM p hp).2.trans_le hMK⟩, hltK, fun i hi ↦ ?_⟩
  exact heq_id (i : ℕ) hi i rfl

private noncomputable def rowDotEquiv (D : BubbleDiagram) : Equiv.Perm ℕ+ :=
  Equiv.ofBijective (rowDotCol D) ⟨rowDotCol_injective D, fun x ↦ by
    obtain ⟨K, _, hltK, hid⟩ := rowDotCol_eventually_eq_id D
    rcases lt_or_ge x K with hxK | hKx
    · have hsub : (Finset.Ico (1 : ℕ+) K).image (rowDotCol D) = Finset.Ico (1 : ℕ+) K := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨i, hi, rfl⟩ := hy
          exact Finset.mem_Ico.mpr ⟨bot_le, hltK i (Finset.mem_Ico.mp hi).2⟩
        · rw [Finset.card_image_of_injective _ (rowDotCol_injective D)]
      have hxmem : x ∈ (Finset.Ico (1 : ℕ+) K).image (rowDotCol D) :=
        hsub.symm ▸ Finset.mem_Ico.mpr ⟨bot_le, hxK⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxmem
      exact ⟨i, hi⟩
    · exact ⟨x, hid x hKx⟩⟩

/-- The finitary permutation $i \mapsto c_i$ of $\mathbb{N}^+$ given by row dot columns. -/
noncomputable def rowDotPerm (D : BubbleDiagram) : FinitaryPosPerm :=
  ⟨rowDotEquiv D, Equiv.Perm.mem_finitary.mpr <| by
    obtain ⟨K, _, _, hid⟩ := rowDotCol_eventually_eq_id D
    refine (Set.finite_Iio K).subset fun i hi ↦ ?_
    by_contra hle
    exact hi (hid i (not_lt.mp hle))⟩

@[simp, grind =]
theorem rowDotPerm_apply (D : BubbleDiagram) (i : ℕ+) :
    (rowDotPerm D).1 i = rowDotCol D i := by
  unfold rowDotPerm rowDotEquiv
  rfl

/-- Row index $r_j$ of the column dot in column $j$ of `D`, defined by transpose duality as
`rowDotCol (transpose D) j`. -/
@[expose] def colDotRow (D : BubbleDiagram) (j : ℕ+) : ℕ+ :=
  rowDotCol (transpose D) j

theorem colDotRow_def (D : BubbleDiagram) (j : ℕ+) :
    colDotRow D j = rowDotCol (transpose D) j :=
  rfl

/-- The finitary permutation $j \mapsto r_j$ of $\mathbb{N}^+$ given by column dot rows. -/
noncomputable def colDotPerm (D : BubbleDiagram) : FinitaryPosPerm :=
  rowDotPerm (transpose D)

@[simp, grind =]
theorem colDotPerm_apply (D : BubbleDiagram) (j : ℕ+) :
    (colDotPerm D).1 j = colDotRow D j := by
  unfold colDotPerm
  exact rowDotPerm_apply (transpose D) j

theorem lt_colDotRow_of_mem {D : BubbleDiagram} {i j : ℕ+} (h : (i, j) ∈ D) :
    i < colDotRow D j :=
  lt_rowDotCol_of_mem (mem_transpose_mk_iff.mpr h)

theorem colDotRow_ne_of_lt {D : BubbleDiagram} {j' j : ℕ+} (h : j' < j) :
    colDotRow D j ≠ colDotRow D j' :=
  rowDotCol_ne_of_lt h

theorem colDotRow_injective (D : BubbleDiagram) : Function.Injective (colDotRow D) :=
  rowDotCol_injective (transpose D)

theorem exists_of_lt_colDotRow {D : BubbleDiagram} {i j : ℕ+} (hi : i < colDotRow D j) :
    (∃ i' : ℕ+, (i', j) ∈ D ∧ i ≤ i') ∨ (∃ j' : ℕ+, j' < j ∧ colDotRow D j' = i) := by
  simpa [colDotRow, mem_transpose_mk_iff] using exists_of_lt_rowDotCol (D := transpose D) hi

theorem colDotRow_le_of_forall {D : BubbleDiagram} {i j : ℕ+}
    (hbub : ∀ i' : ℕ+, (i', j) ∈ D → i' < i)
    (hdot : ∀ j' : ℕ+, j' < j → colDotRow D j' ≠ i) :
    colDotRow D j ≤ i :=
  rowDotCol_le_of_forall (fun i' hi' ↦ hbub i' (mem_transpose_mk_iff.mp hi')) hdot

theorem colDotRow_eq_of_notMem {D : BubbleDiagram} {i j : ℕ+}
    (hbub : ∀ i' : ℕ+, (i', j) ∈ D → i' < i)
    (hdot : ∀ j' : ℕ+, j' < j → colDotRow D j' ≠ i)
    (hmin : ∀ k : ℕ+, (∀ i' : ℕ+, (i', j) ∈ D → i' < k) → k < i →
      ∃ j' : ℕ+, j' < j ∧ colDotRow D j' = k) :
    colDotRow D j = i :=
  rowDotCol_eq_of_notMem (fun i' hi' ↦ hbub i' (mem_transpose_mk_iff.mp hi')) hdot
    (fun k hk ↦ hmin k (fun i' hi' ↦ hk i' (mem_transpose_mk_iff.mpr hi')))

theorem colDotRow_eq_iff {D : BubbleDiagram} {i j : ℕ+} :
    colDotRow D j = i ↔
      (∀ i' : ℕ+, (i', j) ∈ D → i' < i) ∧
        (∀ j' : ℕ+, j' < j → colDotRow D j' ≠ i) ∧
          ∀ k : ℕ+, k < i →
            (∃ i' : ℕ+, (i', j) ∈ D ∧ k ≤ i') ∨ (∃ j' : ℕ+, j' < j ∧ colDotRow D j' = k) := by
  simpa [colDotRow_def, mem_transpose_mk_iff] using rowDotCol_eq_iff (D := transpose D) (i := j)
    (j := i)

theorem colDotRow_eventually_eq_id (D : BubbleDiagram) :
    ∃ K : ℕ+, (∀ p ∈ D, p.1 < K ∧ p.2 < K) ∧
      (∀ j : ℕ+, j < K → colDotRow D j < K) ∧
      (∀ j : ℕ+, K ≤ j → colDotRow D j = j) := by
  obtain ⟨K, hD, hlt, hid⟩ := rowDotCol_eventually_eq_id (transpose D)
  refine ⟨K, fun p hp ↦ ?_, hlt, hid⟩
  have := hD p.swap (mem_transpose_iff.mpr (by simpa using hp))
  exact ⟨this.2, this.1⟩

/-- The set $R(D) = \{(i, c_i) \mid i \in \mathbb{N}^+\}$ of row dots of `D`. -/
@[expose] def rowDots (D : BubbleDiagram) : Set (ℕ+ × ℕ+) :=
  {p | p.2 = rowDotCol D p.1}

/-- The set $C(D) = \{(r_j, j) \mid j \in \mathbb{N}^+\}$ of column dots of `D`. -/
@[expose] def colDots (D : BubbleDiagram) : Set (ℕ+ × ℕ+) :=
  {p | p.1 = colDotRow D p.2}

@[simp, grind =]
theorem mem_rowDots_iff {D : BubbleDiagram} {p : ℕ+ × ℕ+} :
    p ∈ rowDots D ↔ p.2 = rowDotCol D p.1 :=
  Iff.rfl

@[simp, grind =]
theorem mem_colDots_iff {D : BubbleDiagram} {p : ℕ+ × ℕ+} :
    p ∈ colDots D ↔ p.1 = colDotRow D p.2 :=
  Iff.rfl

theorem colDots_eq_image_swap_rowDots (D : BubbleDiagram) :
    colDots D = Prod.swap '' rowDots (transpose D) := by
  ext ⟨i, j⟩
  simp [colDots, rowDots, colDotRow, eq_comm]

/-- A bubble diagram `D` satisfies the dot rule (`IsDotted D`) if $R(D) = C(D)$. -/
@[expose] def IsDotted (D : BubbleDiagram) : Prop :=
  rowDots D = colDots D

theorem isDotted_iff {D : BubbleDiagram} : IsDotted D ↔ rowDots D = colDots D :=
  Iff.rfl

theorem isDotted_iff_forall_eq {D : BubbleDiagram} :
    IsDotted D ↔ ∀ i : ℕ+, colDotRow D (rowDotCol D i) = i := by
  constructor
  · intro h i
    have hmem : (i, rowDotCol D i) ∈ rowDots D := rfl
    rw [h, mem_colDots_iff] at hmem
    exact hmem.symm
  · intro h
    ext ⟨i, j⟩
    simp only [mem_rowDots_iff, mem_colDots_iff]
    constructor
    · rintro rfl
      exact (h i).symm
    · rintro rfl
      have hinj := colDotRow_injective D
      have h1 : colDotRow D (rowDotCol D (colDotRow D j)) = colDotRow D j := h (colDotRow D j)
      exact (hinj h1).symm

theorem isDotted_iff_perm_inv {D : BubbleDiagram} :
    IsDotted D ↔ colDotPerm D = (rowDotPerm D)⁻¹ := by
  rw [isDotted_iff_forall_eq]
  constructor
  · intro h
    ext j
    have hsurj : Function.Surjective (rowDotPerm D).1 := (rowDotPerm D).1.surjective
    obtain ⟨i, hi⟩ := hsurj j
    rw [← hi, Subgroup.coe_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    simp only [rowDotPerm_apply, colDotPerm_apply]
    exact h i
  · intro h i
    have hcongr := congrArg (fun σ : FinitaryPosPerm ↦ σ.1 (rowDotCol D i)) h
    rw [colDotPerm_apply, Subgroup.coe_inv, Equiv.Perm.coe_inv, ← rowDotPerm_apply D i,
      Equiv.symm_apply_apply] at hcongr
    exact hcongr

theorem isDotted_transpose {D : BubbleDiagram} : IsDotted (transpose D) ↔ IsDotted D := by
  simp only [isDotted_iff, Set.ext_iff, Prod.forall, mem_rowDots_iff, mem_colDots_iff,
    colDotRow, transpose_transpose]
  exact ⟨fun h i j ↦ (h j i).symm, fun h i j ↦ (h j i).symm⟩

theorem IsDotted.transpose {D : BubbleDiagram} (h : IsDotted D) : IsDotted (transpose D) :=
  isDotted_transpose.mpr h

/-- Proposition (`pd=>dot`): for any permutation $w \in \mathfrak{S}_\infty$, the row dots of
$\mathbb{D}(w)$ lie in column $w(i)$ for each row $i$. -/
theorem rowDotCol_rotheDiagram (w : FinitaryPosPerm) (i : ℕ+) :
    rowDotCol (rotheDiagram w) i = w.1 i := by
  refine PNat.strongInductionOn (p := fun i ↦ rowDotCol (rotheDiagram w) i = w.1 i) i
    fun i ih ↦ ?_
  refine rowDotCol_eq_of_notMem ?_ ?_ ?_
  · intro j' hj'
    exact (mem_rotheDiagram_iff.mp hj').1
  · intro i' hi' heq
    rw [ih i' hi'] at heq
    exact hi'.ne (w.1.injective heq)
  · intro k hk hlt
    by_contra hno
    push Not at hno
    have hmem : (i, k) ∈ rotheDiagram w := by
      rw [mem_rotheDiagram_iff]
      refine ⟨hlt, ?_⟩
      by_contra hle
      have hle' : w.1.symm k ≤ i := not_lt.mp hle
      rcases eq_or_lt_of_le hle' with hsame | hlt'
      · have hwk : k = w.1 i := (Equiv.symm_apply_eq w.1).mp hsame
        exact hlt.ne hwk
      · exact hno (w.1.symm k) hlt' ((ih _ hlt').trans (w.1.apply_symm_apply k))
    exact (hk k hmem).false

theorem colDotRow_rotheDiagram (w : FinitaryPosPerm) (j : ℕ+) :
    colDotRow (rotheDiagram w) j = w.1.symm j := by
  rw [colDotRow_def, rotheDiagram_transpose, rowDotCol_rotheDiagram]
  rfl

theorem rowDots_rotheDiagram (w : FinitaryPosPerm) :
    rowDots (rotheDiagram w) = {p | p.2 = w.1 p.1} := by
  ext ⟨i, j⟩
  simp [rowDotCol_rotheDiagram]

theorem colDots_rotheDiagram (w : FinitaryPosPerm) :
    colDots (rotheDiagram w) = {p | p.1 = w.1.symm p.2} := by
  ext ⟨i, j⟩
  simp [colDotRow_rotheDiagram]

/-- Every Rothe diagram $\mathbb{D}(w)$ satisfies the dot rule (`IsDotted (rotheDiagram w)`). -/
theorem isDotted_rotheDiagram (w : FinitaryPosPerm) : IsDotted (rotheDiagram w) := by
  rw [isDotted_iff_forall_eq]
  intro i
  rw [rowDotCol_rotheDiagram, colDotRow_rotheDiagram, Equiv.symm_apply_apply]

/-- Combined form of Proposition (`pd=>dot`): for any permutation $w \in \mathfrak{S}_\infty$,
$R(\mathbb{D}(w)) = C(\mathbb{D}(w)) = \{(i, w(i)) \in \mathbb{N}^+ \times \mathbb{N}^+\}$. -/
theorem rowDots_eq_colDots_rotheDiagram (w : FinitaryPosPerm) :
    rowDots (rotheDiagram w) = colDots (rotheDiagram w) ∧
      colDots (rotheDiagram w) = {p | p.2 = w.1 p.1} :=
  ⟨isDotted_rotheDiagram w, (isDotted_rotheDiagram w).symm.trans (rowDots_rotheDiagram w)⟩

end FinalBubblesAndRowDots

section PoppingRules

/-- The vertical popping rule: no bubble in `D` may lie strictly above a row dot of `D`. -/
@[expose] def IsVerticalPopping (D : BubbleDiagram) : Prop :=
  ∀ ⦃i' i j : ℕ+⦄, i' < i → rowDotCol D i' = j → (i, j) ∉ D

theorem isVerticalPopping_iff {D : BubbleDiagram} :
    IsVerticalPopping D ↔ ∀ ⦃i' i j : ℕ+⦄, i' < i → rowDotCol D i' = j → (i, j) ∉ D :=
  Iff.rfl

/-- The horizontal popping rule: no bubble in `D` may lie strictly to the right of a column dot
of `D`. -/
@[expose] def IsHorizontalPopping (D : BubbleDiagram) : Prop :=
  ∀ ⦃i j' j : ℕ+⦄, j' < j → colDotRow D j' = i → (i, j) ∉ D

theorem isHorizontalPopping_iff {D : BubbleDiagram} :
    IsHorizontalPopping D ↔ ∀ ⦃i j' j : ℕ+⦄, j' < j → colDotRow D j' = i → (i, j) ∉ D :=
  Iff.rfl

theorem isHorizontalPopping_iff_isVerticalPopping_transpose (D : BubbleDiagram) :
    IsHorizontalPopping D ↔ IsVerticalPopping (transpose D) := by
  simp only [isHorizontalPopping_iff, isVerticalPopping_iff, colDotRow_def, mem_transpose_mk_iff]
  exact ⟨fun h j' j i hj' hdot ↦ h hj' hdot, fun h i j' j hj' hdot ↦ h hj' hdot⟩

/-- Every Rothe diagram $\mathbb{D}(w)$ satisfies the vertical popping rule. -/
theorem isVerticalPopping_rotheDiagram (w : FinitaryPosPerm) :
    IsVerticalPopping (rotheDiagram w) := by
  intro i' i j hi' hdot hmem
  rw [rowDotCol_rotheDiagram] at hdot
  rw [mem_rotheDiagram_iff] at hmem
  have hsymm : w.1.symm j = i' := (Equiv.symm_apply_eq w.1).mpr hdot.symm
  rw [hsymm] at hmem
  exact hi'.not_gt hmem.2

/-- Every Rothe diagram $\mathbb{D}(w)$ satisfies the horizontal popping rule. -/
theorem isHorizontalPopping_rotheDiagram (w : FinitaryPosPerm) :
    IsHorizontalPopping (rotheDiagram w) := by
  rw [isHorizontalPopping_iff_isVerticalPopping_transpose, rotheDiagram_transpose]
  exact isVerticalPopping_rotheDiagram w⁻¹

private lemma isVerticalPopping_of_isDotted {D : BubbleDiagram} (hd : IsDotted D) :
    IsVerticalPopping D := by
  intro i' i j hi' hdot hmem
  have hcol := lt_colDotRow_of_mem hmem
  rw [← hdot, isDotted_iff_forall_eq.mp hd i'] at hcol
  exact hi'.not_gt hcol

/-- A bubble diagram satisfies the dot rule iff it satisfies both the vertical and horizontal
popping rules. -/
theorem isDotted_iff_isVerticalPopping_and_isHorizontalPopping (D : BubbleDiagram) :
    IsDotted D ↔ IsVerticalPopping D ∧ IsHorizontalPopping D := by
  constructor
  · intro hd
    refine ⟨isVerticalPopping_of_isDotted hd, ?_⟩
    rw [isHorizontalPopping_iff_isVerticalPopping_transpose]
    exact isVerticalPopping_of_isDotted hd.transpose
  · rintro ⟨hv, hh⟩
    rw [isDotted_iff_forall_eq]
    intro i
    refine PNat.strongInductionOn (p := fun i ↦ colDotRow D (rowDotCol D i) = i) i
      fun i ih ↦ ?_
    set j := rowDotCol D i
    have hle : colDotRow D j ≤ i := by
      refine colDotRow_le_of_forall (fun i' hi' ↦ ?_) (fun j' hj' heq ↦ ?_)
      · by_contra hle'
        rcases eq_or_lt_of_le (not_lt.mp hle') with rfl | hlt
        · exact (lt_rowDotCol_of_mem hi').false
        · exact hv hlt rfl hi'
      · rcases exists_of_lt_rowDotCol hj' with ⟨j'', hj'', hj'j''⟩ | ⟨i', hi', hdot⟩
        · rcases eq_or_lt_of_le hj'j'' with rfl | hlt
          · have hlti := lt_colDotRow_of_mem hj''
            rw [heq] at hlti
            exact hlti.false
          · exact hh hlt heq hj''
        · have hih := ih i' hi'
          rw [hdot, heq] at hih
          exact hi'.ne hih.symm
    refine le_antisymm hle ?_
    by_contra hlt
    have hlt' : colDotRow D j < i := not_le.mp hlt
    have hih := ih (colDotRow D j) hlt'
    have hinj := colDotRow_injective D hih
    exact rowDotCol_ne_of_lt hlt' hinj.symm

end PoppingRules

section DottedAndSouthwestCharacterization

/-- Theorem (`(i) ↔ (iv)`): a bubble diagram is a Rothe diagram iff it satisfies the dot and
southwest rules. -/
theorem isRotheDiagram_iff_dotted_and_southwest (D : BubbleDiagram) :
    IsRotheDiagram D ↔ IsDotted D ∧ IsSouthwest D := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨isDotted_rotheDiagram w, isSouthwest_rotheDiagram w⟩
  · rintro ⟨hd, hs⟩
    refine ⟨rowDotPerm D, ?_⟩
    have hcol : ∀ q : ℕ+, (rowDotPerm D).1.symm q = colDotRow D q := by
      intro q
      have hperm := isDotted_iff_perm_inv.mp hd
      have hq := congrArg (fun σ : FinitaryPosPerm ↦ σ.1 q) hperm.symm
      simpa using hq
    ext ⟨i, j⟩
    rw [mem_rotheDiagram_iff, rowDotPerm_apply, hcol j]
    constructor
    · intro hmem
      exact ⟨lt_rowDotCol_of_mem hmem, lt_colDotRow_of_mem hmem⟩
    · rintro ⟨hj, hi⟩
      rcases exists_of_lt_rowDotCol hj with ⟨j', hj', hjj'⟩ | ⟨i', hi', hdot⟩
      · rcases exists_of_lt_colDotRow hi with ⟨i', hi', hii'⟩ | ⟨j'', hj'', hcdot⟩
        · have hsw := hs hj' hi'
          rwa [min_eq_left hii', min_eq_right hjj'] at hsw
        · exfalso
          have h1 : colDotRow D (rowDotCol D i) = colDotRow D j'' :=
            (isDotted_iff_forall_eq.mp hd i).trans hcdot.symm
          have hinj := colDotRow_injective D h1
          have hlt := lt_of_lt_of_le (lt_of_lt_of_le hj'' hjj') (lt_rowDotCol_of_mem hj').le
          exact hlt.ne hinj.symm
      · exfalso
        have h1 := isDotted_iff_forall_eq.mp hd i'
        rw [hdot] at h1
        rw [h1] at hi
        exact hi'.not_gt hi

end DottedAndSouthwestCharacterization

section EmptyCellGapRule

/-- Decidability instance for `IsFinalBubble D i j`. -/
instance instDecidableIsFinalBubble (D : BubbleDiagram) (i : ℕ+) (j : ℕ) :
    Decidable (IsFinalBubble D i j) :=
  inferInstanceAs (Decidable (j = finalCol D i))

/-- The finite set of final bubbles inside the gap box
$\mathcal{B}_{(i_0, w_0 + n + 1)} = \{1, \dots, i_0 - 1\} \times \{w_0, \dots, w_0 + n\}$. -/
@[expose] def gapBoxFinalBubbles (D : BubbleDiagram) (i₀ : ℕ+) (w₀ n : ℕ) : Finset (ℕ+ × ℕ) :=
  (Finset.Ico (1 : ℕ+) i₀ ×ˢ Finset.Icc w₀ (w₀ + n)).filter fun p ↦ IsFinalBubble D p.1 p.2

@[simp, grind =]
theorem mem_gapBoxFinalBubbles_iff {D : BubbleDiagram} {i₀ : ℕ+} {w₀ n : ℕ} {p : ℕ+ × ℕ} :
    p ∈ gapBoxFinalBubbles D i₀ w₀ n ↔
      p.1 < i₀ ∧ w₀ ≤ p.2 ∧ p.2 ≤ w₀ + n ∧ IsFinalBubble D p.1 p.2 := by
  simp [gapBoxFinalBubbles, one_le, and_assoc]

/-- The empty cell gap rule: whenever row $i_0$ has a bubble (possibly basement) in column
$w_0$, a bubble in column $w_0 + n + 1$ ($n \ge 1$), and $n$ empty cells strictly between them,
the box $\mathcal{B}_{(i_0, w_0 + n + 1)}$ contains exactly $n$ final bubbles. -/
@[expose] def IsEmptyCellGap (D : BubbleDiagram) : Prop :=
  ∀ (i₀ : ℕ+) (w₀ n : ℕ),
    1 ≤ n →
    hasBubbleWithBasement D i₀ w₀ →
    (∃ j : ℕ+, (j : ℕ) = w₀ + n + 1 ∧ (i₀, j) ∈ D) →
    (∀ k : ℕ, w₀ < k → k < w₀ + n + 1 → ¬ hasBubbleWithBasement D i₀ k) →
    (gapBoxFinalBubbles D i₀ w₀ n).card = n

theorem isEmptyCellGap_iff {D : BubbleDiagram} :
    IsEmptyCellGap D ↔
      ∀ (i₀ : ℕ+) (w₀ n : ℕ), 1 ≤ n → hasBubbleWithBasement D i₀ w₀ →
        (∃ j : ℕ+, (j : ℕ) = w₀ + n + 1 ∧ (i₀, j) ∈ D) →
        (∀ k : ℕ, w₀ < k → k < w₀ + n + 1 → ¬ hasBubbleWithBasement D i₀ k) →
        (gapBoxFinalBubbles D i₀ w₀ n).card = n :=
  Iff.rfl

private lemma finalCol_lt_rotheDiagram (w : FinitaryPosPerm) (i : ℕ+) :
    finalCol (rotheDiagram w) i < (w.1 i : ℕ) := by
  by_cases h0 : finalCol (rotheDiagram w) i = 0
  · rw [h0]
    exact (w.1 i).pos
  · obtain ⟨c, hcval, hmem⟩ := (hasBubbleWithBasement_finalCol (rotheDiagram w) i).resolve_left h0
    have hlt := (mem_rotheDiagram_iff.mp hmem).1
    have hcoe : (c : ℕ) < (w.1 i : ℕ) := hlt
    omega

/-- Every Rothe diagram satisfies the empty cell gap rule. -/
theorem isEmptyCellGap_rotheDiagram (w : FinitaryPosPerm) :
    IsEmptyCellGap (rotheDiagram w) := by
  intro i₀ w₀ n _ hw₀ ⟨j₁, hj₁val, hj₁mem⟩ hgap
  have hj₁rothe := mem_rotheDiagram_iff.mp hj₁mem
  have hcard :
      (gapBoxFinalBubbles (rotheDiagram w) i₀ w₀ n).card =
        (Finset.Icc (w₀ + 1) (w₀ + n)).card := by
    refine Finset.card_bij (fun p _ ↦ (w.1 p.1 : ℕ)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun k hk ↦ ?_)
    · rw [mem_gapBoxFinalBubbles_iff] at hp
      rcases hp with ⟨hpi₀, hw₀p, hpn, hpfin⟩
      rw [isFinalBubble_def] at hpfin
      have hflt : p.2 < (w.1 p.1 : ℕ) := hpfin ▸ finalCol_lt_rotheDiagram w p.1
      have hw₁ : w₀ + 1 ≤ (w.1 p.1 : ℕ) := by omega
      have hw₂ : (w.1 p.1 : ℕ) ≤ w₀ + n := by
        by_contra hgt
        have hge : (j₁ : ℕ) ≤ (w.1 p.1 : ℕ) := by omega
        have hj₁le : j₁ ≤ w.1 p.1 := hge
        rcases eq_or_lt_of_le hj₁le with heq | hlt
        · have : p.1 = w.1.symm j₁ := (Equiv.eq_symm_apply w.1).mpr heq.symm
          rw [this] at hpi₀
          exact hpi₀.not_gt hj₁rothe.2
        · have hmem' : (p.1, j₁) ∈ rotheDiagram w :=
            mem_rotheDiagram_iff.mpr ⟨hlt, hpi₀.trans hj₁rothe.2⟩
          have hle := le_finalCol_of_mem hmem'
          omega
      exact Finset.mem_Icc.mpr ⟨hw₁, hw₂⟩
    · rw [mem_gapBoxFinalBubbles_iff] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := w.1.injective (PNat.eq h)
      have h2 : p₁.2 = p₂.2 := by
        rw [isFinalBubble_def] at hp₁ hp₂
        rw [hp₁.2.2.2, hp₂.2.2.2, h1]
      exact Prod.ext h1 h2
    · rw [Finset.mem_Icc] at hk
      let c : ℕ+ := ⟨k, by omega⟩
      have hcval : (c : ℕ) = k := rfl
      have hci₀ : (i₀, c) ∉ rotheDiagram w := by
        intro hmem
        have hnot := hgap k (by omega) (by omega)
        exact hnot (Or.inr ⟨c, hcval, hmem⟩)
      have hcw : c < w.1 i₀ := lt_trans (show c < j₁ by change k < (j₁ : ℕ); omega) hj₁rothe.1
      have hsymm_le : w.1.symm c ≤ i₀ := by
        by_contra hlt
        exact hci₀ (mem_rotheDiagram_iff.mpr ⟨hcw, not_le.mp hlt⟩)
      have hsymm_lt : w.1.symm c < i₀ := by
        refine lt_of_le_of_ne hsymm_le fun heq ↦ ?_
        have := (Equiv.symm_apply_eq w.1).mp heq
        exact hcw.ne this
      let i := w.1.symm c
      have hflt : finalCol (rotheDiagram w) i < k := by
        have := finalCol_lt_rotheDiagram w i
        have hwi : (w.1 i : ℕ) = k := by simp [i, hcval]
        omega
      have hw₀le : w₀ ≤ finalCol (rotheDiagram w) i := by
        rcases eq_or_ne w₀ 0 with rfl | hw₀ne
        · exact Nat.zero_le _
        · obtain ⟨c₀, hc₀val, hc₀mem⟩ := hw₀.resolve_left hw₀ne
          have hc₀rothe := mem_rotheDiagram_iff.mp hc₀mem
          have hmem' : (i, c₀) ∈ rotheDiagram w := by
            rw [mem_rotheDiagram_iff]
            refine ⟨?_, hsymm_lt.trans hc₀rothe.2⟩
            change (c₀ : ℕ) < (w.1 i : ℕ)
            have : (w.1 i : ℕ) = k := by simp [i, hcval]
            omega
          have := le_finalCol_of_mem hmem'
          omega
      refine ⟨(i, finalCol (rotheDiagram w) i), mem_gapBoxFinalBubbles_iff.mpr
        ⟨hsymm_lt, hw₀le, by omega, rfl⟩, ?_⟩
      simp [i, hcval]
  rw [hcard, Nat.card_Icc]
  omega

private lemma subset_rotheDiagram_rowDotPerm_of_verticalPopping {D : BubbleDiagram}
    (hv : IsVerticalPopping D) {i₀ j : ℕ+} (hmem : (i₀, j) ∈ D) :
    (i₀, j) ∈ rotheDiagram (rowDotPerm D) := by
  rw [mem_rotheDiagram_iff, rowDotPerm_apply]
  refine ⟨lt_rowDotCol_of_mem hmem, ?_⟩
  by_contra hle
  have hle' : (rowDotPerm D).1.symm j ≤ i₀ := not_lt.mp hle
  set i' := (rowDotPerm D).1.symm j
  have hdot : rowDotCol D i' = j := by
    rw [← rowDotPerm_apply]
    exact (rowDotPerm D).1.apply_symm_apply j
  rcases eq_or_lt_of_le hle' with rfl | hlt
  · exact (lt_rowDotCol_of_mem hmem).ne hdot.symm
  · exact hv hlt hdot hmem

private lemma exists_rowDotCol_in_gap {D : BubbleDiagram}
    (hv : IsVerticalPopping D) (he : IsEmptyCellGap D)
    {i₀ : ℕ+} {w₀ n : ℕ} (hn : 1 ≤ n) (hw₀ : hasBubbleWithBasement D i₀ w₀)
    {j₁ : ℕ+} (hj₁val : (j₁ : ℕ) = w₀ + n + 1) (hj₁mem : (i₀, j₁) ∈ D)
    (hgap : ∀ k : ℕ, w₀ < k → k < w₀ + n + 1 → ¬ hasBubbleWithBasement D i₀ k)
    {k : ℕ} (hk1 : w₀ < k) (hk2 : k < w₀ + n + 1) :
    ∃ i' : ℕ+, i' < i₀ ∧ (rowDotCol D i' : ℕ) = k := by
  let S := gapBoxFinalBubbles D i₀ w₀ n
  have hScard : S.card = n := he i₀ w₀ n hn hw₀ ⟨j₁, hj₁val, hj₁mem⟩ hgap
  have himg_sub : S.image (fun p ↦ (rowDotCol D p.1 : ℕ)) ⊆ Finset.Icc (w₀ + 1) (w₀ + n) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    rw [mem_gapBoxFinalBubbles_iff] at hp
    rcases hp with ⟨hii₀, hw₀f, hfn, hfin⟩
    rw [isFinalBubble_def] at hfin
    have hflt : p.2 < (rowDotCol D p.1 : ℕ) := by
      by_cases hf0 : p.2 = 0
      · rw [hf0]; exact (rowDotCol D p.1).pos
      · obtain ⟨c, hcval, hcmem⟩ :=
          (hfin ▸ hasBubbleWithBasement_finalCol D p.1).resolve_left hf0
        have hlt := lt_rowDotCol_of_mem hcmem
        change (c : ℕ) < (rowDotCol D p.1 : ℕ) at hlt
        omega
    have hlt_j₁ : (rowDotCol D p.1 : ℕ) < w₀ + n + 1 := by
      by_contra hge
      have hj₁le : j₁ ≤ rowDotCol D p.1 := by
        change (j₁ : ℕ) ≤ (rowDotCol D p.1 : ℕ)
        omega
      rcases eq_or_lt_of_le hj₁le with heq | hlt
      · exact hv hii₀ heq.symm hj₁mem
      · rcases exists_of_lt_rowDotCol hlt with ⟨j', hj', hj₁j'⟩ | ⟨i', hi', hdot⟩
        · have := le_finalCol_of_mem hj'
          have : (j₁ : ℕ) ≤ (j' : ℕ) := hj₁j'
          omega
        · exact hv (hi'.trans hii₀) hdot hj₁mem
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      (rowDotCol D p₁.1 : ℕ) = (rowDotCol D p₂.1 : ℕ) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h
    rw [mem_gapBoxFinalBubbles_iff] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := rowDotCol_injective D (PNat.eq h)
    have h2 : p₁.2 = p₂.2 := by
      rw [isFinalBubble_def] at hp₁ hp₂
      rw [hp₁.2.2.2, hp₂.2.2.2, h1]
    exact Prod.ext h1 h2
  have himg_eq : S.image (fun p ↦ (rowDotCol D p.1 : ℕ)) = Finset.Icc (w₀ + 1) (w₀ + n) := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injOn hinj, hScard, Nat.card_Icc]
    omega
  have hkmem : k ∈ S.image (fun p ↦ (rowDotCol D p.1 : ℕ)) :=
    himg_eq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hkmem
  rw [mem_gapBoxFinalBubbles_iff] at hp
  exact ⟨p.1, hp.1, hpk⟩

/-- Theorem (`(i) ↔ (ii)`): a bubble diagram is a Rothe diagram iff it satisfies the vertical
popping and empty cell gap rules. -/
theorem isRotheDiagram_iff_verticalPopping_and_emptyCellGap (D : BubbleDiagram) :
    IsRotheDiagram D ↔ IsVerticalPopping D ∧ IsEmptyCellGap D := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨isVerticalPopping_rotheDiagram w, isEmptyCellGap_rotheDiagram w⟩
  · rintro ⟨hv, he⟩
    refine ⟨rowDotPerm D, ?_⟩
    ext ⟨i₀, j⟩
    constructor
    · exact subset_rotheDiagram_rowDotPerm_of_verticalPopping hv
    · intro hrothe
      by_contra hnot
      rw [mem_rotheDiagram_iff, rowDotPerm_apply] at hrothe
      rcases lt_or_ge (finalCol D i₀) (j : ℕ) with hfc_lt | hfc_ge
      · rcases exists_of_lt_rowDotCol hrothe.1 with ⟨j', hj', hjj'⟩ | ⟨i', hi', hdot⟩
        · have := le_finalCol_of_mem hj'
          have : (j : ℕ) ≤ (j' : ℕ) := hjj'
          omega
        · have hsymm : (rowDotPerm D).1.symm j = i' := by
            rw [Equiv.symm_apply_eq, rowDotPerm_apply]
            exact hdot.symm
          rw [hsymm] at hrothe
          exact hi'.not_gt hrothe.2
      · have hj_lt_fc : (j : ℕ) < finalCol D i₀ := by
          rcases eq_or_lt_of_le hfc_ge with hfeq | hflt
          · exfalso
            have hbub := hasBubbleWithBasement_finalCol D i₀
            rw [← hfeq, hasBubbleWithBasement_pnat] at hbub
            exact hnot hbub
          · exact hflt
        let A := (Finset.range (j : ℕ)).filter (hasBubbleWithBasement D i₀)
        have hAne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.pos,
          hasBubbleWithBasement_zero D i₀⟩⟩
        let w₀ := A.max' hAne
        have hw₀mem := Finset.max'_mem A hAne
        rw [Finset.mem_filter, Finset.mem_range] at hw₀mem
        let B := (Finset.Ioc (j : ℕ) (finalCol D i₀)).filter (hasBubbleWithBasement D i₀)
        have hBne : B.Nonempty := ⟨finalCol D i₀, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hj_lt_fc, le_rfl⟩, hasBubbleWithBasement_finalCol D i₀⟩⟩
        let m₁ := B.min' hBne
        have hm₁mem := Finset.min'_mem B hBne
        rw [Finset.mem_filter, Finset.mem_Ioc] at hm₁mem
        let j₁ : ℕ+ := ⟨m₁, by have := j.pos; omega⟩
        have hj₁mem : (i₀, j₁) ∈ D := (hasBubbleWithBasement_pnat D i₀ j₁).mp hm₁mem.2
        let n := m₁ - w₀ - 1
        have hn : 1 ≤ n := by omega
        have hj₁val : (j₁ : ℕ) = w₀ + n + 1 := by change m₁ = w₀ + (m₁ - w₀ - 1) + 1; omega
        have hgap : ∀ k : ℕ, w₀ < k → k < w₀ + n + 1 → ¬ hasBubbleWithBasement D i₀ k := by
          intro k hk1 hk2 hbub
          rcases lt_trichotomy k (j : ℕ) with hk_lt | rfl | hk_gt
          · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hbub⟩
            exact (Finset.le_max' A k hkA).not_gt hk1
          · exact hnot ((hasBubbleWithBasement_pnat D i₀ j).mp hbub)
          · have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk_gt, by omega⟩, hbub⟩
            exact (Finset.min'_le B k hkB).not_gt (by omega)
        obtain ⟨i', hi', hdot⟩ := exists_rowDotCol_in_gap hv he hn hw₀mem.2 hj₁val hj₁mem hgap
          hw₀mem.1 (by omega)
        have hsymm : (rowDotPerm D).1.symm j = i' := by
          rw [Equiv.symm_apply_eq, rowDotPerm_apply]
          exact PNat.eq hdot.symm
        rw [hsymm] at hrothe
        exact hi'.not_gt hrothe.2

end EmptyCellGapRule

section Examples

/-- The 12-bubble diagram `exRothe152869347` satisfies the dot rule. -/
theorem isDotted_exRothe152869347 : IsDotted exRothe152869347 :=
  rotheDiagram_perm152869347 ▸ isDotted_rotheDiagram perm152869347

/-- The 12-bubble diagram `exRothe152869347` satisfies the vertical popping rule. -/
theorem isVerticalPopping_exRothe152869347 : IsVerticalPopping exRothe152869347 :=
  rotheDiagram_perm152869347 ▸ isVerticalPopping_rotheDiagram perm152869347

/-- The 12-bubble diagram `exRothe152869347` satisfies the horizontal popping rule. -/
theorem isHorizontalPopping_exRothe152869347 : IsHorizontalPopping exRothe152869347 :=
  rotheDiagram_perm152869347 ▸ isHorizontalPopping_rotheDiagram perm152869347

/-- The 12-bubble diagram `exRothe152869347` satisfies the empty cell gap rule. -/
theorem isEmptyCellGap_exRothe152869347 : IsEmptyCellGap exRothe152869347 :=
  rotheDiagram_perm152869347 ▸ isEmptyCellGap_rotheDiagram perm152869347

/-- Explicit verification of box $d$ in Section 2.5 (`fig:ecg_main`): `(6, 7)` lies in
$\mathbb{D}(152869347)$ while `(7, 7)` does not (documenting the $\mathcal{B}_{(7, 7)}$ vs.
$\mathcal{B}_{(6, 7)}$ subscript typo in the example text), and the gap box
$\mathcal{B}_{(6, 7)}$ contains exactly `2` final bubbles. -/
theorem exRothe152869347_gapBox_d :
    (6, 7) ∈ exRothe152869347 ∧ (7, 7) ∉ exRothe152869347 ∧
      (gapBoxFinalBubbles exRothe152869347 6 4 2).card = 2 := by
  refine ⟨by decide, by decide, ?_⟩
  exact isEmptyCellGap_exRothe152869347 6 4 2 (by omega) (Or.inr ⟨4, rfl, by decide⟩)
    ⟨7, rfl, by decide⟩ fun k hk1 hk2 hbub ↦ by
      rcases hbub with rfl | ⟨j', rfl, hj'⟩
      · omega
      · have hj56 : j' = 5 ∨ j' = 6 := by
          rcases (by omega : (j' : ℕ) = 5 ∨ (j' : ℕ) = 6) with h | h
          · exact Or.inl (PNat.eq h)
          · exact Or.inr (PNat.eq h)
        rcases hj56 with rfl | rfl <;> revert hj' <;> decide

/-- Verification of all six gap boxes in the Section 2.5 $\mathbb{D}(152869347)$ example
(`fig:ecg_main`): boxes $a = \mathcal{B}_{(2, 2)}$, $b = \mathcal{B}_{(4, 3)}$,
$c = \mathcal{B}_{(4, 6)}$, $d = \mathcal{B}_{(6, 7)}$, and the two omitted boxes
$\mathcal{B}_{(5, 3)}$ and $\mathcal{B}_{(6, 3)}$. -/
theorem exRothe152869347_gapBoxes :
    (gapBoxFinalBubbles exRothe152869347 2 0 1).card = 1 ∧
      (gapBoxFinalBubbles exRothe152869347 4 0 2).card = 2 ∧
      (gapBoxFinalBubbles exRothe152869347 4 4 1).card = 1 ∧
      (gapBoxFinalBubbles exRothe152869347 6 4 2).card = 2 ∧
      (gapBoxFinalBubbles exRothe152869347 5 0 2).card = 2 ∧
      (gapBoxFinalBubbles exRothe152869347 6 0 2).card = 2 := by
  refine ⟨?_, ?_, ?_, exRothe152869347_gapBox_d.2.2, ?_, ?_⟩
  · exact isEmptyCellGap_exRothe152869347 2 0 1 le_rfl (hasBubbleWithBasement_zero _ _)
      ⟨2, rfl, by decide⟩ fun k hk1 hk2 hbub ↦ by
        rcases hbub with rfl | ⟨j', rfl, hj'⟩
        · omega
        · have : j' = 1 := PNat.eq (show (j' : ℕ) = 1 by omega)
          subst this; revert hj'; decide
  · exact isEmptyCellGap_exRothe152869347 4 0 2 (by omega) (hasBubbleWithBasement_zero _ _)
      ⟨3, rfl, by decide⟩ fun k hk1 hk2 hbub ↦ by
        rcases hbub with rfl | ⟨j', rfl, hj'⟩
        · omega
        · rcases (by omega : (j' : ℕ) = 1 ∨ (j' : ℕ) = 2) with h | h
          · have : j' = 1 := PNat.eq h; subst this; revert hj'; decide
          · have : j' = 2 := PNat.eq h; subst this; revert hj'; decide
  · exact isEmptyCellGap_exRothe152869347 4 4 1 le_rfl (Or.inr ⟨4, rfl, by decide⟩)
      ⟨6, rfl, by decide⟩ fun k hk1 hk2 hbub ↦ by
        rcases hbub with rfl | ⟨j', rfl, hj'⟩
        · omega
        · have : j' = 5 := PNat.eq (show (j' : ℕ) = 5 by omega)
          subst this; revert hj'; decide
  · exact isEmptyCellGap_exRothe152869347 5 0 2 (by omega) (hasBubbleWithBasement_zero _ _)
      ⟨3, rfl, by decide⟩ fun k hk1 hk2 hbub ↦ by
        rcases hbub with rfl | ⟨j', rfl, hj'⟩
        · omega
        · rcases (by omega : (j' : ℕ) = 1 ∨ (j' : ℕ) = 2) with h | h
          · have : j' = 1 := PNat.eq h; subst this; revert hj'; decide
          · have : j' = 2 := PNat.eq h; subst this; revert hj'; decide
  · exact isEmptyCellGap_exRothe152869347 6 0 2 (by omega) (hasBubbleWithBasement_zero _ _)
      ⟨3, rfl, by decide⟩ fun k hk1 hk2 hbub ↦ by
        rcases hbub with rfl | ⟨j', rfl, hj'⟩
        · omega
        · rcases (by omega : (j' : ℕ) = 1 ∨ (j' : ℕ) = 2) with h | h
          · have : j' = 1 := PNat.eq h; subst this; revert hj'; decide
          · have : j' = 2 := PNat.eq h; subst this; revert hj'; decide

/-- The non-Rothe diagram `exD1 = {(1, 1), (2, 2)}` violates the dot rule. -/
theorem not_isDotted_exD1 : ¬ IsDotted exD1 := by
  intro hd
  exact not_isRotheDiagram_exD1
    ((isRotheDiagram_iff_dotted_and_southwest exD1).mpr ⟨hd, isSouthwest_exD1⟩)

/-- The non-Rothe diagram `exD1 = {(1, 1), (2, 2)}` violates the vertical popping rule because
the bubble `(2, 2)` lies strictly above the row dot `(1, 2)`. -/
theorem not_isVerticalPopping_exD1 : ¬ IsVerticalPopping exD1 := by
  intro hv
  have hc1 : rowDotCol exD1 1 = 2 := by decide
  have h12 : (1 : ℕ+) < 2 := by decide
  have h22 : ((2 : ℕ+), (2 : ℕ+)) ∈ exD1 := by decide
  exact hv h12 hc1 h22

private lemma transpose_exD2 : transpose exD2 = exD2 := by
  decide

private lemma rowDotCol_exD2_1 : rowDotCol exD2 1 = 3 := by decide
private lemma rowDotCol_exD2_2 : rowDotCol exD2 2 = 2 := by decide
private lemma rowDotCol_exD2_3 : rowDotCol exD2 3 = 1 := by decide

private lemma mem_exD2_fst_lt4 {i j : ℕ+} (h : (i, j) ∈ exD2) : i < 4 := by
  have hall : ∀ p ∈ exD2, p.1 < 4 := by decide
  exact hall (i, j) h

private lemma mem_exD1_cases {i j : ℕ+} (h : (i, j) ∈ exD1) :
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := by
  have hall : ∀ p ∈ exD1, (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 2) := by decide
  exact hall (i, j) h

private lemma pnat_cases_four (i : ℕ+) : i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by
  have hpos := i.pos
  rcases (by omega : (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ 4 ≤ (i : ℕ)) with
    h | h | h | h
  · exact Or.inl (PNat.eq h)
  · exact Or.inr (Or.inl (PNat.eq h))
  · exact Or.inr (Or.inr (Or.inl (PNat.eq h)))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma rowDotCol_exD2_ge4 {i : ℕ+} (hi : 4 ≤ i) : rowDotCol exD2 i = i := by
  refine PNat.strongInductionOn (p := fun n ↦ 4 ≤ n → rowDotCol exD2 n = n) i
    (fun n ih hn ↦ ?_) hi
  have hn4 : 4 ≤ (n : ℕ) := hn
  refine rowDotCol_eq_of_notMem ?_ ?_ ?_
  · intro j' hj'
    have hlt : (n : ℕ) < 4 := mem_exD2_fst_lt4 hj'
    omega
  · intro i' hi' heq
    rcases pnat_cases_four i' with rfl | rfl | rfl | h4
    · rw [rowDotCol_exD2_1] at heq; have hval : (n : ℕ) = 3 := by rw [← heq]; rfl
      omega
    · rw [rowDotCol_exD2_2] at heq; have hval : (n : ℕ) = 2 := by rw [← heq]; rfl
      omega
    · rw [rowDotCol_exD2_3] at heq; have hval : (n : ℕ) = 1 := by rw [← heq]; rfl
      omega
    · rw [ih i' hi' h4] at heq; exact hi'.ne heq
  · intro k _ hkn
    rcases pnat_cases_four k with rfl | rfl | rfl | h4
    · exact ⟨3, by change (3 : ℕ) < (n : ℕ); omega, rowDotCol_exD2_3⟩
    · exact ⟨2, by change (2 : ℕ) < (n : ℕ); omega, rowDotCol_exD2_2⟩
    · exact ⟨1, by change (1 : ℕ) < (n : ℕ); omega, rowDotCol_exD2_1⟩
    · exact ⟨k, hkn, ih k hkn h4⟩

/-- The non-Rothe diagram `exD2 = {(1, 2), (2, 1)}` satisfies the dot rule, with row and column
dots coinciding along `(1, 3), (2, 2), (3, 1)` and `(i, i)` for `i ≥ 4`. -/
theorem isDotted_exD2 : IsDotted exD2 := by
  rw [isDotted_iff_forall_eq]
  intro i
  rw [colDotRow_def, transpose_exD2]
  rcases pnat_cases_four i with rfl | rfl | rfl | h4
  · rw [rowDotCol_exD2_1, rowDotCol_exD2_3]
  · rw [rowDotCol_exD2_2, rowDotCol_exD2_2]
  · rw [rowDotCol_exD2_3, rowDotCol_exD2_1]
  · rw [rowDotCol_exD2_ge4 h4, rowDotCol_exD2_ge4 h4]

/-- The non-Rothe diagram `exD2 = {(1, 2), (2, 1)}` satisfies the vertical popping rule. -/
theorem isVerticalPopping_exD2 : IsVerticalPopping exD2 :=
  (isDotted_iff_isVerticalPopping_and_isHorizontalPopping exD2).mp isDotted_exD2 |>.1

/-- The non-Rothe diagram `exD2 = {(1, 2), (2, 1)}` satisfies the horizontal popping rule. -/
theorem isHorizontalPopping_exD2 : IsHorizontalPopping exD2 :=
  (isDotted_iff_isVerticalPopping_and_isHorizontalPopping exD2).mp isDotted_exD2 |>.2

/-- The non-Rothe diagram `exD1 = {(1, 1), (2, 2)}` satisfies the empty cell gap rule (its unique
gap box `gapBoxFinalBubbles exD1 2 0 1 = {(1, 1)}` contains one final bubble). -/
theorem isEmptyCellGap_exD1 : IsEmptyCellGap exD1 := by
  intro i₀ w₀ n hn hw₀ ⟨j, hjval, hjmem⟩ hgap
  rcases mem_exD1_cases hjmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (1 : ℕ) = w₀ + n + 1 at hjval
    omega
  · change (2 : ℕ) = w₀ + n + 1 at hjval
    have hw0 : w₀ = 0 := by omega
    have hn1 : n = 1 := by omega
    subst hw0 hn1
    have hbox : gapBoxFinalBubbles exD1 2 0 1 = {(1, 1)} := by
      ext ⟨r, c⟩
      rw [mem_gapBoxFinalBubbles_iff, isFinalBubble_def]
      have hrc : r < (2 : ℕ+) ↔ r = 1 := by
        constructor
        · intro hr
          have hr' : (r : ℕ) < 2 := hr
          have hrpos := r.pos
          have h1 : ((1 : ℕ+) : ℕ) = 1 := rfl
          exact PNat.eq (by rw [h1]; omega)
        · rintro rfl; decide
      rw [hrc]
      constructor
      · rintro ⟨rfl, _, _, hfin⟩
        have hfc : finalCol exD1 1 = 1 := by decide
        rw [hfc] at hfin
        simp only [Finset.mem_singleton, Prod.mk.injEq, true_and]
        exact hfin
      · intro hmem
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨rfl, Nat.zero_le 1, by omega, by decide⟩
    rw [hbox, Finset.card_singleton]

/-- The non-Rothe diagram `exD2 = {(1, 2), (2, 1)}` fails the empty cell gap rule because
row `1` has a gap between basement `(1, 0)` and `(1, 2)` while `gapBoxFinalBubbles exD2 1 0 1` is
empty. -/
theorem not_isEmptyCellGap_exD2 : ¬ IsEmptyCellGap exD2 := by
  intro he
  have hcard := he 1 0 1 le_rfl (hasBubbleWithBasement_zero exD2 1)
    ⟨2, rfl, by decide⟩ (fun k hk1 hk2 hbub ↦ by
      have hk : k = 1 := by omega
      subst hk
      have hmem : ((1 : ℕ+), (1 : ℕ+)) ∈ exD2 := (hasBubbleWithBasement_pnat exD2 1 1).mp hbub
      revert hmem; decide)
  have hzero : gapBoxFinalBubbles exD2 1 0 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_gapBoxFinalBubbles_iff] at hp
    exact absurd hp.1 (not_lt.mpr (one_le : 1 ≤ p.1))
  rw [hzero, Finset.card_empty] at hcard
  omega

end Examples

end Papers.arxiv_2303_11392
