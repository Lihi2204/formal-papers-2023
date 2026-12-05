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

public import Papers.arxiv_2303_11392.NumberingAndStepOut

/-!
# Characterizations of Free Columns for Rothe Diagrams

This module formalizes Section 4 (together with the free-column corollary from the Introduction)
of Ben Gillen and Jonathan Michala, *Characterizing Rothe Diagrams* (`arXiv:2303.11392`):

1. **Free columns and placements** (`IsPlacement`, `placedDiagram`): representation of an ordered
   finite collection of columns $C = \alpha_1, \dots, \alpha_n$ as `List (Finset ℕ+)`, strictly
   increasing placements $w_1 < \cdots < w_n$, and the resulting bubble diagram
   $\{(i, w_j) \mid i \in \alpha_j\}$.
2. **Free-column horizontal numbering** (`freeColHLabel`, `IsEnumeratedFreeCols`,
   `targetPlacement`): row-by-row left-to-right numbering on free columns independent of placement,
   equivalence with the bottom-to-top sorted-column description and with `IsEnumerated` on placed
   diagrams, and uniqueness of any enumerated placement.
3. **Free-column step-out avoidance** (`IsFreeColsStepOut`, `IsFreeColsStepOutAvoiding`):
   invariance of step-outs across all valid placements of $C$.
4. **Rothe diagram placement characterization** (`existsUnique_rotheDiagram_placement_iff`,
   `exists_rotheDiagram_placement_iff`) and round-trip decomposition `nonemptyColumns`: an ordered
   collection of nonempty free columns admits a (unique) placement producing a Rothe diagram if
   and only if it is enumerated and step-out avoiding.
5. **Section 4 examples and boundary cases**: verification of the four-column example
   `[{1, 2}, {2, 4, 5}, {2}, {5}]` placing uniquely at `![1, 3, 4, 6]` into $\mathbb{D}(2514736)$,
   the non-enumerated single column `[{1, 3}]`, the step-out pair `[{1}, {2}]`, and the empty-column
   example `[{1, 2}, ∅, {2}]` illustrating why the nonempty-column hypothesis is required.

## Main declarations

- `Papers.arxiv_2303_11392.IsPlacement`, `placedDiagram`, `mem_placedDiagram_iff`,
  `mem_placedDiagram_apply_iff`.
- `Papers.arxiv_2303_11392.freeColHLabel`, `freeColHLabel_eq_hLabel_placedDiagram`,
  `vLabel_placedDiagram`, `IsEnumeratedFreeCols`, `targetPlacement`,
  `isEnumeratedFreeCols_iff_sorted`, `isEnumerated_placedDiagram_iff`,
  `existsUnique_enumerated_placement_iff`.
- `Papers.arxiv_2303_11392.IsFreeColsStepOut`, `IsFreeColsStepOutAvoiding`,
  `isFreeColsStepOut_iff_isStepOut_placedDiagram`, `isStepOutAvoiding_placedDiagram_iff`.
- `Papers.arxiv_2303_11392.isRotheDiagram_placedDiagram_iff`,
  `exists_rotheDiagram_placement_iff`, `existsUnique_rotheDiagram_placement_iff`,
  `nonemptyColIndices`, `nonemptyColumns`, `placedDiagram_nonemptyColumns`.
- `Papers.arxiv_2303_11392.perm2514736`, `exRothe2514736`, `freeColsExample`,
  `placedDiagram_freeColsExample`, `unique_rotheDiagram_placement_freeColsExample`,
  `placedDiagram_freeColsExample_ne_perm251463`, `freeColsBadExample`,
  `no_rotheDiagram_placement_freeColsBadExample`, `freeColsWithEmptyExample`,
  `existsUnique_rotheDiagram_placement_freeColsWithEmptyExample`.

## Source correspondence

Corresponds to `main.tex`:
- Abstract and Section 1: `existsUnique_rotheDiagram_placement_iff`.
- Section 4: all definitions, placement
  equivalences, the free-column placement corollary, and examples.

## Formalization Notes

In `main.tex` (Section 4 example, Figure `fig:free_cols` caption, and the placement summary), the
diagram obtained by placing $\{1, 2\}$, $\{2, 4, 5\}$, $\{2\}$, $\{5\}$ in columns $1, 3, 4, 6$
is misprinted as $\mathbb{D}(251463)$ instead of $\mathbb{D}(2514736)$ (while the TikZ picture in
`fig:free_cols` itself draws the 7 bubbles of $\mathbb{D}(2514736)$ on a $6 \times 7$ grid).
In $\mathbb{D}(251463)$, $(5, 6)$ is a death-ray origin rather than a bubble; we prove both
`placedDiagram_freeColsExample` ($\mathbb{D}(2514736)$) and
`placedDiagram_freeColsExample_ne_perm251463`.
-/

public section

namespace Papers.arxiv_2303_11392

section FreeColumnDefinitions

/-- A placement of a finite sequence of free columns $C$ is a strictly increasing assignment of
positive column indices $w_1 < \cdots < w_n$. -/
@[expose] def IsPlacement (C : List (Finset ℕ+)) (w : Fin C.length → ℕ+) : Prop :=
  StrictMono w

theorem isPlacement_def (C : List (Finset ℕ+)) (w : Fin C.length → ℕ+) :
    IsPlacement C w ↔ StrictMono w :=
  Iff.rfl

@[simp, grind =]
theorem isPlacement_iff {C : List (Finset ℕ+)} {w : Fin C.length → ℕ+} :
    IsPlacement C w ↔ StrictMono w :=
  Iff.rfl

/-- The bubble diagram obtained by placing each free column $C[j]$ at horizontal coordinate $w(j)$,
namely $\{(i, w(j)) \mid i \in C[j]\}$. -/
@[expose] def placedDiagram (C : List (Finset ℕ+)) (w : Fin C.length → ℕ+) : BubbleDiagram :=
  (Finset.univ : Finset (Fin C.length)).biUnion fun j ↦ (C[j]).image fun i ↦ (i, w j)

theorem placedDiagram_def (C : List (Finset ℕ+)) (w : Fin C.length → ℕ+) :
    placedDiagram C w =
      (Finset.univ : Finset (Fin C.length)).biUnion fun j ↦ (C[j]).image fun i ↦ (i, w j) :=
  rfl

@[simp, grind =]
theorem mem_placedDiagram_iff {C : List (Finset ℕ+)} {w : Fin C.length → ℕ+} {i c : ℕ+} :
    (i, c) ∈ placedDiagram C w ↔ ∃ j : Fin C.length, c = w j ∧ i ∈ C[j] := by
  simp only [placedDiagram, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.ext_iff]
  constructor
  · rintro ⟨j, a, ha, rfl, rfl⟩
    exact ⟨j, rfl, ha⟩
  · rintro ⟨j, rfl, hi⟩
    exact ⟨j, i, hi, rfl, rfl⟩

theorem mem_placedDiagram_prod_iff {C : List (Finset ℕ+)} {w : Fin C.length → ℕ+}
    {p : ℕ+ × ℕ+} :
    p ∈ placedDiagram C w ↔ ∃ j : Fin C.length, p.2 = w j ∧ p.1 ∈ C[j] :=
  mem_placedDiagram_iff

/-- Under any strictly increasing placement $w$, cell $(i, w(j))$ lies in `placedDiagram C w`
iff $i \in C[j]$. -/
theorem mem_placedDiagram_apply_iff {C : List (Finset ℕ+)} {w : Fin C.length → ℕ+}
    (hw : StrictMono w) {i : ℕ+} {j : Fin C.length} :
    (i, w j) ∈ placedDiagram C w ↔ i ∈ C[j] := by
  rw [mem_placedDiagram_iff]
  exact ⟨fun ⟨j', hj', hi⟩ ↦ hw.injective hj' ▸ hi, fun hi ↦ ⟨j, rfl, hi⟩⟩

@[simp]
theorem placedDiagram_nil (w : Fin ([] : List (Finset ℕ+)).length → ℕ+) :
    placedDiagram [] w = ∅ := by
  ext ⟨i, c⟩
  simp

theorem mem_placedDiagram_singleton_iff {α : Finset ℕ+}
    {w : Fin ([α] : List (Finset ℕ+)).length → ℕ+} {i c : ℕ+} :
    (i, c) ∈ placedDiagram [α] w ↔ c = w ⟨0, by simp⟩ ∧ i ∈ α := by
  rw [mem_placedDiagram_iff]
  constructor
  · rintro ⟨j, rfl, hi⟩
    have hj : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    exact ⟨rfl, hi⟩
  · rintro ⟨rfl, hi⟩
    exact ⟨⟨0, by simp⟩, rfl, hi⟩

end FreeColumnDefinitions

section FreeColumnNumbering

/-- Horizontal numbering label of row $i$ in the $j$-th free column of $C$: starts at $i$ for
the leftmost column containing row $i$ and increases by $1$ for each earlier column containing
row $i$. -/
@[expose] def freeColHLabel (C : List (Finset ℕ+)) (i : ℕ+) (j : Fin C.length) : ℕ :=
  (i : ℕ) + ((Finset.univ : Finset (Fin C.length)).filter fun j' ↦ j' < j ∧ i ∈ C[j']).card

theorem freeColHLabel_def (C : List (Finset ℕ+)) (i : ℕ+) (j : Fin C.length) :
    freeColHLabel C i j =
      (i : ℕ) +
        ((Finset.univ : Finset (Fin C.length)).filter fun j' ↦ j' < j ∧ i ∈ C[j']).card :=
  rfl

theorem le_freeColHLabel (C : List (Finset ℕ+)) (i : ℕ+) (j : Fin C.length) :
    (i : ℕ) ≤ freeColHLabel C i j :=
  Nat.le_add_right _ _

theorem freeColHLabel_pos (C : List (Finset ℕ+)) (i : ℕ+) (j : Fin C.length) :
    0 < freeColHLabel C i j :=
  lt_of_lt_of_le i.pos (le_freeColHLabel C i j)

theorem freeColHLabel_mono_col (C : List (Finset ℕ+)) (i : ℕ+) {j₁ j₂ : Fin C.length}
    (hj : j₁ ≤ j₂) : freeColHLabel C i j₁ ≤ freeColHLabel C i j₂ := by
  rw [freeColHLabel_def, freeColHLabel_def]
  refine Nat.add_le_add_left (Finset.card_le_card fun j' hj' ↦ ?_) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
  exact ⟨lt_of_lt_of_le hj'.1 hj, hj'.2⟩

theorem freeColHLabel_strictMono_col {C : List (Finset ℕ+)} {i : ℕ+} {j₁ j₂ : Fin C.length}
    (hi : i ∈ C[j₁]) (hj : j₁ < j₂) : freeColHLabel C i j₁ < freeColHLabel C i j₂ := by
  rw [freeColHLabel_def, freeColHLabel_def]
  refine Nat.add_lt_add_left (Finset.card_lt_card ⟨fun j' hj' ↦ ?_, fun hsub ↦ ?_⟩) _
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    exact ⟨hj'.1.trans hj, hj'.2⟩
  · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hi⟩)
    simp only [Finset.mem_filter] at hmem
    exact hmem.2.1.false

/-- For any strictly increasing placement $w$, the horizontal label of $(i, w(j))$ in
`placedDiagram C w` equals the free-column horizontal label `freeColHLabel C i j`. -/
theorem freeColHLabel_eq_hLabel_placedDiagram {C : List (Finset ℕ+)} {w : Fin C.length → ℕ+}
    (hw : StrictMono w) (i : ℕ+) (j : Fin C.length) :
    hLabel (placedDiagram C w) i (w j) = freeColHLabel C i j := by
  rw [hLabel_def, freeColHLabel_def]
  congr 1
  refine (Finset.card_bij (fun j' _ ↦ (i, w j'))
    (fun j' hj' ↦ ?_)
    (fun _ _ _ _ h ↦ hw.injective (Prod.ext_iff.mp h).2)
    (fun ⟨a, b⟩ hp ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    exact Finset.mem_filter.mpr ⟨(mem_placedDiagram_apply_iff hw).mpr hj'.2, rfl, hw hj'.1⟩
  · simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpD, rfl, hbw⟩
    obtain ⟨j', rfl, hiC⟩ := mem_placedDiagram_iff.mp hpD
    exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.lt_iff_lt.mp hbw, hiC⟩, rfl⟩

/-- Under any strictly increasing placement $w$, the vertical label of $(i, w(j))$ in
`placedDiagram C w` equals $(w(j) : \mathbb{N})$ plus the number of bubbles in $C[j]$ strictly
below row $i$. -/
theorem vLabel_placedDiagram {C : List (Finset ℕ+)} {w : Fin C.length → ℕ+}
    (hw : StrictMono w) (i : ℕ+) (j : Fin C.length) :
    vLabel (placedDiagram C w) i (w j) = (w j : ℕ) + (C[j].filter (· < i)).card := by
  rw [vLabel_def]
  congr 1
  refine (Finset.card_bij (fun a _ ↦ (a, w j))
    (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun ⟨a, b⟩ hp ↦ ?_)).symm
  · simp only [Finset.mem_filter] at ha
    exact Finset.mem_filter.mpr ⟨(mem_placedDiagram_apply_iff hw).mpr ha.1, rfl, ha.2⟩
  · simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpD, rfl, hai⟩
    rw [mem_placedDiagram_apply_iff hw] at hpD
    exact ⟨a, Finset.mem_filter.mpr ⟨hpD, hai⟩, rfl⟩

/-- A collection of free columns $C$ is enumerated if each column is nonempty, its bubbles from
lowest to highest receive consecutive horizontal labels $s_j, s_j + 1, s_j + 2, \dots$, and the
lowest-bubble labels $s_j$ strictly increase moving left to right. -/
@[expose] def IsEnumeratedFreeCols (C : List (Finset ℕ+)) : Prop :=
  (∀ j : Fin C.length, C[j].Nonempty) ∧
  (∀ (j : Fin C.length) (hne : C[j].Nonempty), ∀ i ∈ C[j],
    freeColHLabel C i j = freeColHLabel C (C[j].min' hne) j + (C[j].filter (· < i)).card) ∧
  (∀ ⦃j₁ j₂ : Fin C.length⦄, j₁ < j₂ →
    ∀ (h₁ : C[j₁].Nonempty) (h₂ : C[j₂].Nonempty),
      freeColHLabel C (C[j₁].min' h₁) j₁ < freeColHLabel C (C[j₂].min' h₂) j₂)

theorem isEnumeratedFreeCols_def (C : List (Finset ℕ+)) :
    IsEnumeratedFreeCols C ↔
      (∀ j : Fin C.length, C[j].Nonempty) ∧
      (∀ (j : Fin C.length) (hne : C[j].Nonempty), ∀ i ∈ C[j],
        freeColHLabel C i j = freeColHLabel C (C[j].min' hne) j + (C[j].filter (· < i)).card) ∧
      (∀ ⦃j₁ j₂ : Fin C.length⦄, j₁ < j₂ →
        ∀ (h₁ : C[j₁].Nonempty) (h₂ : C[j₂].Nonempty),
          freeColHLabel C (C[j₁].min' h₁) j₁ < freeColHLabel C (C[j₂].min' h₂) j₂) :=
  Iff.rfl

theorem isEnumeratedFreeCols_nil : IsEnumeratedFreeCols [] := by
  refine ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j₁ ↦ j₁.elim0⟩

/-- The canonical placement of an ordered collection of nonempty free columns $C$, placing column
$j$ at the horizontal label of its lowest bubble. -/
@[expose] def targetPlacement (C : List (Finset ℕ+)) (hC : ∀ α ∈ C, α.Nonempty)
    (j : Fin C.length) : ℕ+ :=
  ⟨freeColHLabel C (C[j].min' (hC C[j] (List.getElem_mem j.isLt))) j, freeColHLabel_pos C _ j⟩

@[simp, grind =]
theorem targetPlacement_coe (C : List (Finset ℕ+)) (hC : ∀ α ∈ C, α.Nonempty)
    (j : Fin C.length) :
    (targetPlacement C hC j : ℕ) =
      freeColHLabel C (C[j].min' (hC C[j] (List.getElem_mem j.isLt))) j :=
  rfl

/-- Characterization of `IsEnumeratedFreeCols` in terms of `targetPlacement` when all columns are
nonempty. -/
theorem isEnumeratedFreeCols_iff_targetPlacement (C : List (Finset ℕ+))
    (hC : ∀ α ∈ C, α.Nonempty) :
    IsEnumeratedFreeCols C ↔
      (∀ (j : Fin C.length) (i : ℕ+), i ∈ C[j] →
        freeColHLabel C i j = (targetPlacement C hC j : ℕ) + (C[j].filter (· < i)).card) ∧
      StrictMono (targetPlacement C hC) := by
  refine ⟨fun h ↦ ⟨fun j i hi ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩, fun ⟨hlab, hmono⟩ ↦ ?_⟩
  · exact h.2.1 j (hC C[j] (List.getElem_mem j.isLt)) i hi
  · exact (PNat.coe_lt_coe _ _).mp (h.2.2 hj _ _)
  · refine ⟨fun j ↦ hC C[j] (List.getElem_mem j.isLt), fun j hne i hi ↦ ?_,
      fun j₁ j₂ hj h₁ h₂ ↦ ?_⟩
    · exact hlab j i hi
    · exact (PNat.coe_lt_coe _ _).mpr (hmono hj)

private lemma sort_pos_length {s : Finset ℕ+} (hne : s.Nonempty) :
    0 < (s.sort (· ≤ ·)).length := by
  rw [Finset.length_sort]
  exact hne.card_pos

private lemma sort_strictMono_getElem (s : Finset ℕ+) :
    StrictMono (fun t : Fin (s.sort (· ≤ ·)).length ↦ (s.sort (· ≤ ·))[t]) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  intro a b hab
  refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle a.val b.val a.isLt b.isLt hab) ?_
  intro heq
  exact Fin.val_ne_of_ne hab.ne (hnd.getElem_inj_iff.mp heq)

private lemma sort_getElem_zero_eq_min' {s : Finset ℕ+} (hne : s.Nonempty) :
    (s.sort (· ≤ ·))[0]'(sort_pos_length hne) = s.min' hne :=
  (Finset.min'_eq_sorted_zero (s := s) (h := hne)).symm

private lemma card_filter_lt_sort_getElem (s : Finset ℕ+)
    (t : ℕ) (ht : t < (s.sort (· ≤ ·)).length) :
    (s.filter (· < (s.sort (· ≤ ·))[t])).card = t := by
  have hmono := sort_strictMono_getElem s
  let ft : Fin (s.sort (· ≤ ·)).length := ⟨t, ht⟩
  have hbij :
      (s.filter (· < (s.sort (· ≤ ·))[t])).card =
        ((Finset.univ : Finset (Fin (s.sort (· ≤ ·)).length)).filter (· < ft)).card := by
    refine (Finset.card_bij (fun u _ ↦ (s.sort (· ≤ ·))[u])
      (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ hmono.injective h) (fun a ha ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem u.isLt), hmono hu⟩
    · simp only [Finset.mem_filter] at ha
      have ha_sort : a ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha.1
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha_sort
      refine ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact hmono.lt_iff_lt.mp ha.2
  rw [hbij]
  refine Eq.trans ?_ (Finset.card_range t)
  refine Finset.card_bij (fun u _ ↦ u.val)
    (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  exact ⟨⟨k, (Finset.mem_range.mp hk).trans ht⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩

/-- Equivalence of `IsEnumeratedFreeCols` with the sorted bottom-to-top enumeration of each
column's bubbles. -/
theorem isEnumeratedFreeCols_iff_sorted (C : List (Finset ℕ+)) (hC : ∀ α ∈ C, α.Nonempty) :
    IsEnumeratedFreeCols C ↔
      (∀ (j : Fin C.length) (t : Fin (C[j].sort (· ≤ ·)).length)
          (h0 : 0 < (C[j].sort (· ≤ ·)).length),
        freeColHLabel C (C[j].sort (· ≤ ·))[t] j =
          freeColHLabel C (C[j].sort (· ≤ ·))[0] j + t.val) ∧
      (∀ ⦃j₁ j₂ : Fin C.length⦄, j₁ < j₂ →
        ∀ (h₁ : 0 < (C[j₁].sort (· ≤ ·)).length) (h₂ : 0 < (C[j₂].sort (· ≤ ·)).length),
          freeColHLabel C (C[j₁].sort (· ≤ ·))[0] j₁ <
            freeColHLabel C (C[j₂].sort (· ≤ ·))[0] j₂) := by
  have hjne : ∀ j : Fin C.length, C[j].Nonempty := fun j ↦ hC C[j] (List.getElem_mem j.isLt)
  rw [isEnumeratedFreeCols_def]
  constructor
  · rintro ⟨_, hcol, hinc⟩
    refine ⟨fun j t h0 ↦ ?_, fun j₁ j₂ hj h₁ h₂ ↦ ?_⟩
    · have ht_mem : (C[j].sort (· ≤ ·))[t] ∈ C[j] :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem t.isLt)
      rw [sort_getElem_zero_eq_min' (hjne j), ← card_filter_lt_sort_getElem C[j] t.val t.isLt]
      exact hcol j (hjne j) _ ht_mem
    · rw [sort_getElem_zero_eq_min' (hjne j₁), sort_getElem_zero_eq_min' (hjne j₂)]
      exact hinc hj (hjne j₁) (hjne j₂)
  · rintro ⟨hsort, hinc⟩
    refine ⟨hjne, fun j hne i hi ↦ ?_, fun j₁ j₂ hj h₁ h₂ ↦ ?_⟩
    · have hi_sort : i ∈ C[j].sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
      obtain ⟨t, ht, hi_eq⟩ := List.getElem_of_mem hi_sort
      have h1 := hsort j ⟨t, ht⟩ (sort_pos_length hne)
      change freeColHLabel C (C[j].sort (· ≤ ·))[t] j =
        freeColHLabel C (C[j].sort (· ≤ ·))[0] j + t at h1
      have h2 := card_filter_lt_sort_getElem C[j] t ht
      rw [← hi_eq, h2, h1, sort_getElem_zero_eq_min' hne]
    · rw [← sort_getElem_zero_eq_min' h₁, ← sort_getElem_zero_eq_min' h₂]
      exact hinc hj (sort_pos_length h₁) (sort_pos_length h₂)

/-- A strictly increasing placement $w$ of nonempty free columns yields an enumerated bubble
diagram if and only if $C$ is enumerated and $w$ equals `targetPlacement C hC`. -/
theorem isEnumerated_placedDiagram_iff (C : List (Finset ℕ+)) (hC : ∀ α ∈ C, α.Nonempty)
    {w : Fin C.length → ℕ+} (hw : StrictMono w) :
    IsEnumerated (placedDiagram C w) ↔ IsEnumeratedFreeCols C ∧ w = targetPlacement C hC := by
  constructor
  · intro hE
    have hw_eq : w = targetPlacement C hC := by
      ext j
      have hne := hC C[j] (List.getElem_mem j.isLt)
      let b := C[j].min' hne
      have hb_mem : (b, w j) ∈ placedDiagram C w :=
        (mem_placedDiagram_apply_iff hw).mpr (Finset.min'_mem C[j] hne)
      have hlab := hE hb_mem
      rw [freeColHLabel_eq_hLabel_placedDiagram hw, vLabel_placedDiagram hw] at hlab
      have hfilt : C[j].filter (· < b) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun a ha ↦ not_lt.mpr (Finset.min'_le C[j] a ha)
      rw [hfilt, Finset.card_empty, add_zero] at hlab
      exact PNat.eq hlab.symm
    refine ⟨(isEnumeratedFreeCols_iff_targetPlacement C hC).mpr ⟨fun j i hi ↦ ?_, ?_⟩, hw_eq⟩
    · have him : (i, w j) ∈ placedDiagram C w := (mem_placedDiagram_apply_iff hw).mpr hi
      have hlab := hE him
      rw [freeColHLabel_eq_hLabel_placedDiagram hw, vLabel_placedDiagram hw, hw_eq] at hlab
      exact hlab
    · exact hw_eq ▸ hw
  · rintro ⟨hEC, rfl⟩
    obtain ⟨hlab, hmono⟩ := (isEnumeratedFreeCols_iff_targetPlacement C hC).mp hEC
    intro i c hic
    obtain ⟨j, rfl, hi⟩ := mem_placedDiagram_iff.mp hic
    rw [freeColHLabel_eq_hLabel_placedDiagram hmono, vLabel_placedDiagram hmono]
    exact hlab j i hi

/-- The diagram obtained by placing an enumerated collection of nonempty free columns at
`targetPlacement C hC` is enumerated. -/
theorem isEnumerated_placedDiagram_targetPlacement {C : List (Finset ℕ+)}
    (hC : ∀ α ∈ C, α.Nonempty) (hE : IsEnumeratedFreeCols C) :
    StrictMono (targetPlacement C hC) ∧
      IsEnumerated (placedDiagram C (targetPlacement C hC)) := by
  have hmono : StrictMono (targetPlacement C hC) :=
    ((isEnumeratedFreeCols_iff_targetPlacement C hC).mp hE).2
  exact ⟨hmono, (isEnumerated_placedDiagram_iff C hC hmono).mpr ⟨hE, rfl⟩⟩

/-- An ordered collection of nonempty free columns admits a unique strictly increasing placement
yielding an enumerated diagram if and only if it satisfies `IsEnumeratedFreeCols`. -/
theorem existsUnique_enumerated_placement_iff (C : List (Finset ℕ+))
    (hC : ∀ α ∈ C, α.Nonempty) :
    (∃! w : Fin C.length → ℕ+, StrictMono w ∧ IsEnumerated (placedDiagram C w)) ↔
      IsEnumeratedFreeCols C := by
  constructor
  · rintro ⟨w, ⟨hw, hE⟩, _⟩
    exact ((isEnumerated_placedDiagram_iff C hC hw).mp hE).1
  · intro hEC
    obtain ⟨hmono, hE⟩ := isEnumerated_placedDiagram_targetPlacement hC hEC
    refine ⟨targetPlacement C hC, ⟨hmono, hE⟩, fun w ⟨hw, hwE⟩ ↦ ?_⟩
    exact ((isEnumerated_placedDiagram_iff C hC hw).mp hwE).2

end FreeColumnNumbering

section FreeColumnStepOut

/-- A step-out in a collection of free columns $C$ is a pair of bubbles $(i_1, j_1)$ and
$(i_2, j_2)$ ($i_1 \in C[j_1]$, $i_2 \in C[j_2]$) with $i_1 < i_2$ and $j_1 < j_2$ whose
free-column horizontal labels satisfy `freeColHLabel C i₂ j₂ = freeColHLabel C i₁ j₁ + 1`. -/
@[expose] def IsFreeColsStepOut (C : List (Finset ℕ+))
    (i₁ : ℕ+) (j₁ : Fin C.length) (i₂ : ℕ+) (j₂ : Fin C.length) : Prop :=
  i₁ ∈ C[j₁] ∧ i₂ ∈ C[j₂] ∧ i₁ < i₂ ∧ j₁ < j₂ ∧
    freeColHLabel C i₂ j₂ = freeColHLabel C i₁ j₁ + 1

/-- A collection of free columns $C$ is step-out avoiding if it contains no step-outs. -/
@[expose] def IsFreeColsStepOutAvoiding (C : List (Finset ℕ+)) : Prop :=
  ∀ ⦃i₁ : ℕ+⦄ ⦃j₁ : Fin C.length⦄ ⦃i₂ : ℕ+⦄ ⦃j₂ : Fin C.length⦄,
    ¬ IsFreeColsStepOut C i₁ j₁ i₂ j₂

theorem isFreeColsStepOut_def (C : List (Finset ℕ+))
    (i₁ : ℕ+) (j₁ : Fin C.length) (i₂ : ℕ+) (j₂ : Fin C.length) :
    IsFreeColsStepOut C i₁ j₁ i₂ j₂ ↔
      i₁ ∈ C[j₁] ∧ i₂ ∈ C[j₂] ∧ i₁ < i₂ ∧ j₁ < j₂ ∧
        freeColHLabel C i₂ j₂ = freeColHLabel C i₁ j₁ + 1 :=
  Iff.rfl

@[simp, grind =]
theorem isFreeColsStepOut_iff {C : List (Finset ℕ+)}
    {i₁ : ℕ+} {j₁ : Fin C.length} {i₂ : ℕ+} {j₂ : Fin C.length} :
    IsFreeColsStepOut C i₁ j₁ i₂ j₂ ↔
      i₁ ∈ C[j₁] ∧ i₂ ∈ C[j₂] ∧ i₁ < i₂ ∧ j₁ < j₂ ∧
        freeColHLabel C i₂ j₂ = freeColHLabel C i₁ j₁ + 1 :=
  Iff.rfl

theorem isFreeColsStepOutAvoiding_def (C : List (Finset ℕ+)) :
    IsFreeColsStepOutAvoiding C ↔
      ∀ ⦃i₁ : ℕ+⦄ ⦃j₁ : Fin C.length⦄ ⦃i₂ : ℕ+⦄ ⦃j₂ : Fin C.length⦄,
        ¬ IsFreeColsStepOut C i₁ j₁ i₂ j₂ :=
  Iff.rfl

@[simp, grind =]
theorem isFreeColsStepOutAvoiding_iff {C : List (Finset ℕ+)} :
    IsFreeColsStepOutAvoiding C ↔
      ∀ ⦃i₁ : ℕ+⦄ ⦃j₁ : Fin C.length⦄ ⦃i₂ : ℕ+⦄ ⦃j₂ : Fin C.length⦄,
        i₁ ∈ C[j₁] → i₂ ∈ C[j₂] → i₁ < i₂ → j₁ < j₂ →
          freeColHLabel C i₂ j₂ ≠ freeColHLabel C i₁ j₁ + 1 := by
  refine ⟨fun h i₁ j₁ i₂ j₂ h₁ h₂ hi hj heq ↦ h ⟨h₁, h₂, hi, hj, heq⟩, ?_⟩
  rintro h i₁ j₁ i₂ j₂ ⟨h₁, h₂, hi, hj, heq⟩
  exact h h₁ h₂ hi hj heq

theorem isFreeColsStepOutAvoiding_nil : IsFreeColsStepOutAvoiding [] := by
  intro i₁ j₁
  exact j₁.elim0

/-- Step-outs in `placedDiagram C w` correspond identically to free-column step-outs in $C$, for
every strictly increasing placement $w$. -/
theorem isFreeColsStepOut_iff_isStepOut_placedDiagram {C : List (Finset ℕ+)}
    {w : Fin C.length → ℕ+} (hw : StrictMono w)
    {i₁ : ℕ+} {j₁ : Fin C.length} {i₂ : ℕ+} {j₂ : Fin C.length} :
    IsFreeColsStepOut C i₁ j₁ i₂ j₂ ↔ IsStepOut (placedDiagram C w) i₁ (w j₁) i₂ (w j₂) := by
  rw [isFreeColsStepOut_iff, isStepOut_iff, mem_placedDiagram_apply_iff hw,
    mem_placedDiagram_apply_iff hw, hw.lt_iff_lt, freeColHLabel_eq_hLabel_placedDiagram hw,
    freeColHLabel_eq_hLabel_placedDiagram hw]

/-- A pair of bubbles is a step-out in one strictly increasing placement of $C$ iff it is a
step-out in every other strictly increasing placement of $C$. -/
theorem isStepOut_placedDiagram_iff_of_strictMono {C : List (Finset ℕ+)}
    {w₁ w₂ : Fin C.length → ℕ+} (hw₁ : StrictMono w₁) (hw₂ : StrictMono w₂)
    {i₁ : ℕ+} {j₁ : Fin C.length} {i₂ : ℕ+} {j₂ : Fin C.length} :
    IsStepOut (placedDiagram C w₁) i₁ (w₁ j₁) i₂ (w₁ j₂) ↔
      IsStepOut (placedDiagram C w₂) i₁ (w₂ j₁) i₂ (w₂ j₂) := by
  rw [← isFreeColsStepOut_iff_isStepOut_placedDiagram hw₁,
    isFreeColsStepOut_iff_isStepOut_placedDiagram hw₂]

/-- Under any strictly increasing placement $w$, `placedDiagram C w` is step-out avoiding if and
only if the free columns $C$ are step-out avoiding. -/
theorem isStepOutAvoiding_placedDiagram_iff {C : List (Finset ℕ+)} {w : Fin C.length → ℕ+}
    (hw : StrictMono w) :
    IsStepOutAvoiding (placedDiagram C w) ↔ IsFreeColsStepOutAvoiding C := by
  constructor
  · intro hS i₁ j₁ i₂ j₂ hso
    exact hS ((isFreeColsStepOut_iff_isStepOut_placedDiagram hw).mp hso)
  · intro hS i₁ c₁ i₂ c₂ hso
    rcases isStepOut_iff.mp hso with ⟨h₁, h₂, hi, hc, heq⟩
    obtain ⟨j₁, rfl, hj₁⟩ := mem_placedDiagram_iff.mp h₁
    obtain ⟨j₂, rfl, hj₂⟩ := mem_placedDiagram_iff.mp h₂
    have hj : j₁ < j₂ := hw.lt_iff_lt.mp hc
    rw [freeColHLabel_eq_hLabel_placedDiagram hw,
      freeColHLabel_eq_hLabel_placedDiagram hw] at heq
    exact hS ⟨hj₁, hj₂, hi, hj, heq⟩

/-- Step-out avoidance of `placedDiagram C w` is independent of the strictly increasing placement
$w$. -/
theorem isStepOutAvoiding_placedDiagram_iff_of_strictMono {C : List (Finset ℕ+)}
    {w₁ w₂ : Fin C.length → ℕ+} (hw₁ : StrictMono w₁) (hw₂ : StrictMono w₂) :
    IsStepOutAvoiding (placedDiagram C w₁) ↔ IsStepOutAvoiding (placedDiagram C w₂) := by
  rw [isStepOutAvoiding_placedDiagram_iff hw₁, isStepOutAvoiding_placedDiagram_iff hw₂]

end FreeColumnStepOut

section FreeColumnCharacterization

/-- A strictly increasing placement $w$ of nonempty free columns $C$ produces a Rothe diagram if
and only if $C$ is enumerated and step-out avoiding and $w = \mathrm{targetPlacement}\,C\,h_C$. -/
theorem isRotheDiagram_placedDiagram_iff (C : List (Finset ℕ+)) (hC : ∀ α ∈ C, α.Nonempty)
    {w : Fin C.length → ℕ+} (hw : StrictMono w) :
    IsRotheDiagram (placedDiagram C w) ↔
      IsEnumeratedFreeCols C ∧ IsFreeColsStepOutAvoiding C ∧ w = targetPlacement C hC := by
  rw [isRotheDiagram_iff_enumerated_and_stepOutAvoiding, isEnumerated_placedDiagram_iff C hC hw,
    isStepOutAvoiding_placedDiagram_iff hw]
  tauto

/-- Placing an enumerated, step-out avoiding collection of nonempty free columns at
`targetPlacement C hC` produces a Rothe diagram. -/
theorem isRotheDiagram_placedDiagram_targetPlacement {C : List (Finset ℕ+)}
    (hC : ∀ α ∈ C, α.Nonempty) (hE : IsEnumeratedFreeCols C)
    (hS : IsFreeColsStepOutAvoiding C) :
    StrictMono (targetPlacement C hC) ∧
      IsRotheDiagram (placedDiagram C (targetPlacement C hC)) := by
  have hmono : StrictMono (targetPlacement C hC) :=
    ((isEnumeratedFreeCols_iff_targetPlacement C hC).mp hE).2
  exact ⟨hmono, (isRotheDiagram_placedDiagram_iff C hC hmono).mpr ⟨hE, hS, rfl⟩⟩

/-- Existence version of the free-column characterization: an ordered collection of nonempty free
columns admits a placement resulting in a Rothe diagram if and only if it is enumerated and
step-out avoiding. -/
theorem exists_rotheDiagram_placement_iff (C : List (Finset ℕ+)) (hC : ∀ α ∈ C, α.Nonempty) :
    (∃ w : Fin C.length → ℕ+, StrictMono w ∧ IsRotheDiagram (placedDiagram C w)) ↔
      IsEnumeratedFreeCols C ∧ IsFreeColsStepOutAvoiding C := by
  constructor
  · rintro ⟨w, hw, hR⟩
    rcases (isRotheDiagram_placedDiagram_iff C hC hw).mp hR with ⟨hE, hS, _⟩
    exact ⟨hE, hS⟩
  · rintro ⟨hE, hS⟩
    obtain ⟨hmono, hR⟩ := isRotheDiagram_placedDiagram_targetPlacement hC hE hS
    exact ⟨targetPlacement C hC, hmono, hR⟩

/-- An ordered collection of nonempty free columns admits a unique placement resulting in a Rothe
diagram if and only if the collection is enumerated and step-out avoiding. -/
theorem existsUnique_rotheDiagram_placement_iff (C : List (Finset ℕ+))
    (hC : ∀ α ∈ C, α.Nonempty) :
    (∃! w : Fin C.length → ℕ+, StrictMono w ∧ IsRotheDiagram (placedDiagram C w)) ↔
      IsEnumeratedFreeCols C ∧ IsFreeColsStepOutAvoiding C := by
  constructor
  · rintro ⟨w, ⟨hw, hR⟩, _⟩
    exact (exists_rotheDiagram_placement_iff C hC).mp ⟨w, hw, hR⟩
  · rintro ⟨hE, hS⟩
    obtain ⟨hmono, hR⟩ := isRotheDiagram_placedDiagram_targetPlacement hC hE hS
    refine ⟨targetPlacement C hC, ⟨hmono, hR⟩, fun w ⟨hw, hwR⟩ ↦ ?_⟩
    exact ((isRotheDiagram_placedDiagram_iff C hC hw).mp hwR).2.2

/-- Variant of `existsUnique_rotheDiagram_placement_iff` written with `IsPlacement`. -/
theorem existsUnique_rotheDiagram_isPlacement_iff (C : List (Finset ℕ+))
    (hC : ∀ α ∈ C, α.Nonempty) :
    (∃! w : Fin C.length → ℕ+, IsPlacement C w ∧ IsRotheDiagram (placedDiagram C w)) ↔
      IsEnumeratedFreeCols C ∧ IsFreeColsStepOutAvoiding C := by
  simpa [isPlacement_iff] using existsUnique_rotheDiagram_placement_iff C hC

/-- The sorted list of column indices containing at least one bubble in $D$. -/
@[expose] def nonemptyColIndices (D : BubbleDiagram) : List ℕ+ :=
  (D.image Prod.snd).sort (· ≤ ·)

/-- The ordered list of nonempty columns of a bubble diagram $D$, listed from left to right. -/
@[expose] def nonemptyColumns (D : BubbleDiagram) : List (Finset ℕ+) :=
  (nonemptyColIndices D).map fun c ↦ (D.filter (·.2 = c)).image Prod.fst

/-- Every column in `nonemptyColumns D` is nonempty. -/
theorem mem_nonemptyColumns_nonempty (D : BubbleDiagram) :
    ∀ α ∈ nonemptyColumns D, α.Nonempty := by
  intro α hα
  simp only [nonemptyColumns, nonemptyColIndices, List.mem_map, Finset.mem_sort,
    Finset.mem_image] at hα
  obtain ⟨c, ⟨⟨i, c'⟩, hpD, hce⟩, rfl⟩ := hα
  refine ⟨i, Finset.mem_image.mpr ⟨(i, c'), Finset.mem_filter.mpr ⟨hpD, hce⟩, rfl⟩⟩

/-- Canonical strictly increasing placement recovering $D$ from `nonemptyColumns D`. -/
@[expose] def nonemptyColPlacement (D : BubbleDiagram) (j : Fin (nonemptyColumns D).length) :
    ℕ+ :=
  (nonemptyColIndices D)[j.val]'(by simpa [nonemptyColumns] using j.isLt)

theorem nonemptyColPlacement_strictMono (D : BubbleDiagram) :
    StrictMono (nonemptyColPlacement D) := by
  have hle : (nonemptyColIndices D).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort (D.image Prod.snd) (· ≤ ·)
  have hnd : (nonemptyColIndices D).Nodup := Finset.sort_nodup (D.image Prod.snd) (· ≤ ·)
  intro j₁ j₂ hj
  refine lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle j₁.val j₂.val
    (by simpa [nonemptyColumns] using j₁.isLt)
    (by simpa [nonemptyColumns] using j₂.isLt) hj) ?_
  intro heq
  exact Fin.val_ne_of_ne hj.ne (hnd.getElem_inj_iff.mp heq)

private lemma getElem_nonemptyColumns (D : BubbleDiagram)
    (j : Fin (nonemptyColumns D).length) :
    (nonemptyColumns D)[j] = (D.filter (·.2 = nonemptyColPlacement D j)).image Prod.fst := by
  dsimp only [nonemptyColumns, nonemptyColPlacement]
  exact List.getElem_map _

/-- Placing `nonemptyColumns D` at `nonemptyColPlacement D` reconstructs $D$. -/
theorem placedDiagram_nonemptyColumns (D : BubbleDiagram) :
    placedDiagram (nonemptyColumns D) (nonemptyColPlacement D) = D := by
  ext ⟨i, c⟩
  rw [mem_placedDiagram_iff]
  constructor
  · rintro ⟨j, rfl, hi⟩
    rw [getElem_nonemptyColumns, Finset.mem_image] at hi
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := hi
    rw [Finset.mem_filter] at hp
    exact hp.2 ▸ hp.1
  · intro hpD
    have hc : c ∈ nonemptyColIndices D :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨(i, c), hpD, rfl⟩)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    let j : Fin (nonemptyColumns D).length := ⟨k, by simpa [nonemptyColumns] using hk⟩
    refine ⟨j, rfl, ?_⟩
    rw [getElem_nonemptyColumns, Finset.mem_image]
    exact ⟨(i, nonemptyColPlacement D j), Finset.mem_filter.mpr ⟨hpD, rfl⟩, rfl⟩

/-- The nonempty columns of any Rothe diagram satisfy `IsEnumeratedFreeCols` and
`IsFreeColsStepOutAvoiding`, and their unique Rothe-diagram placement recovers the original
column positions. -/
theorem nonemptyColumns_of_isRotheDiagram {D : BubbleDiagram} (hD : IsRotheDiagram D) :
    IsEnumeratedFreeCols (nonemptyColumns D) ∧
      IsFreeColsStepOutAvoiding (nonemptyColumns D) ∧
      nonemptyColPlacement D =
        targetPlacement (nonemptyColumns D) (mem_nonemptyColumns_nonempty D) := by
  have hR : IsRotheDiagram (placedDiagram (nonemptyColumns D) (nonemptyColPlacement D)) := by
    rwa [placedDiagram_nonemptyColumns]
  exact (isRotheDiagram_placedDiagram_iff (nonemptyColumns D)
    (mem_nonemptyColumns_nonempty D) (nonemptyColPlacement_strictMono D)).mp hR

end FreeColumnCharacterization

section FreeColumnExamples

private def fin7Fun2514736 : Fin 7 → Fin 7
  | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 2 | 6 => 5

private def fin7Inv2514736 : Fin 7 → Fin 7
  | 0 => 2 | 1 => 0 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 6 | 6 => 4

private def permFin2514736 : Equiv.Perm (Fin 7) :=
  ⟨fin7Fun2514736, fin7Inv2514736, by decide, by decide⟩

/-- The permutation $w = 2514736 \in \mathfrak{S}_\infty$ fixing all $i \ge 8$. -/
def perm2514736 : FinitaryPosPerm := ofFinPerm 7 permFin2514736

/-- The explicit 7-bubble Rothe diagram $\mathbb{D}(2514736)$. -/
@[expose] def exRothe2514736 : BubbleDiagram :=
  {(1, 1), (2, 1), (2, 3), (2, 4), (4, 3), (5, 3), (5, 6)}

/-- Verification that `rotheDiagram perm2514736` equals `exRothe2514736`. -/
theorem rotheDiagram_perm2514736 : rotheDiagram perm2514736 = exRothe2514736 := by
  rw [perm2514736, rotheDiagram_ofFinPerm]
  decide

/-- The collection of free columns $C = [\{1, 2\}, \{2, 4, 5\}, \{2\}, \{5\}]$ from Section 4. -/
@[expose] def freeColsExample : List (Finset ℕ+) :=
  [{1, 2}, {2, 4, 5}, {2}, {5}]

/-- Every column in `freeColsExample` is nonempty. -/
theorem freeColsExample_nonempty : ∀ α ∈ freeColsExample, α.Nonempty := by
  intro α hα
  simp only [freeColsExample, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩

/-- The collection `freeColsExample` is enumerated. -/
theorem isEnumeratedFreeCols_freeColsExample : IsEnumeratedFreeCols freeColsExample := by
  rw [isEnumeratedFreeCols_iff_targetPlacement freeColsExample freeColsExample_nonempty]
  constructor
  · intro (j : Fin 4) i hi
    fin_cases j <;>
      simp only [freeColsExample, Fin.getElem_fin, List.getElem_cons_zero,
        List.getElem_cons_succ, Finset.mem_insert, Finset.mem_singleton] at hi
    · rcases hi with rfl | rfl <;> decide
    · rcases hi with rfl | rfl | rfl <;> decide
    · rcases hi with rfl; decide
    · rcases hi with rfl; decide
  · intro (a : Fin 4) (b : Fin 4) hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide

/-- The collection `freeColsExample` is step-out avoiding. -/
theorem isFreeColsStepOutAvoiding_freeColsExample :
    IsFreeColsStepOutAvoiding freeColsExample := by
  rw [isFreeColsStepOutAvoiding_iff]
  intro i₁ (j₁ : Fin 4) i₂ (j₂ : Fin 4) h₁ h₂ hi hj heq
  fin_cases j₁ <;> fin_cases j₂
  all_goals
    try exact absurd hj (by decide)
  all_goals
    simp only [freeColsExample, Fin.getElem_fin, List.getElem_cons_zero,
      List.getElem_cons_succ, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> revert hi heq <;> decide
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl <;> revert hi heq <;> decide
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl <;> revert hi heq <;> decide
  · rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl <;> revert hi heq <;> decide
  · rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl <;> revert hi heq <;> decide
  · rcases h₁ with rfl; rcases h₂ with rfl; revert hi heq; decide

/-- Under placement `![1, 3, 4, 6]`, `freeColsExample` forms $\mathbb{D}(2514736)$. -/
theorem placedDiagram_freeColsExample :
    placedDiagram freeColsExample ![1, 3, 4, 6] = rotheDiagram perm2514736 := by
  rw [rotheDiagram_perm2514736]
  decide

/-- The target placement of `freeColsExample` is `![1, 3, 4, 6]`. -/
theorem targetPlacement_freeColsExample :
    targetPlacement freeColsExample freeColsExample_nonempty = ![1, 3, 4, 6] := by
  refine funext fun (j : Fin 4) ↦ ?_
  fin_cases j <;> decide

/-- `![1, 3, 4, 6]` is the unique strictly increasing placement of `freeColsExample` yielding a
Rothe diagram. -/
theorem unique_rotheDiagram_placement_freeColsExample :
    ∃! w : Fin freeColsExample.length → ℕ+,
      StrictMono w ∧ IsRotheDiagram (placedDiagram freeColsExample w) :=
  (existsUnique_rotheDiagram_placement_iff freeColsExample freeColsExample_nonempty).mpr
    ⟨isEnumeratedFreeCols_freeColsExample, isFreeColsStepOutAvoiding_freeColsExample⟩

/-- Any strictly increasing placement of `freeColsExample` resulting in a Rothe diagram equals
`![1, 3, 4, 6]`. -/
theorem eq_placement_freeColsExample_of_isRotheDiagram {w : Fin freeColsExample.length → ℕ+}
    (hw : StrictMono w) (hR : IsRotheDiagram (placedDiagram freeColsExample w)) :
    w = ![1, 3, 4, 6] := by
  have heq := ((isRotheDiagram_placedDiagram_iff freeColsExample
    freeColsExample_nonempty hw).mp hR).2.2
  exact heq.trans targetPlacement_freeColsExample

/-- The diagram obtained by placing `freeColsExample` at `![1, 3, 4, 6]` differs from
$\mathbb{D}(251463)$ at $(5, 6)$. -/
theorem placedDiagram_freeColsExample_ne_perm251463 :
    placedDiagram freeColsExample ![1, 3, 4, 6] ≠ rotheDiagram perm251463 ∧
      (5, 6) ∈ placedDiagram freeColsExample ![1, 3, 4, 6] ∧
      (5, 6) ∉ rotheDiagram perm251463 := by
  have h56_in : (5, 6) ∈ placedDiagram freeColsExample ![1, 3, 4, 6] := by decide
  have h56_out : (5, 6) ∉ rotheDiagram perm251463 := by
    rw [mem_rotheDiagram_iff, perm251463_apply_5]
    exact fun h ↦ h.1.false
  refine ⟨fun h ↦ h56_out (h ▸ h56_in), h56_in, h56_out⟩

/-- The single free column $C = [\{1, 3\}]$ from Section 4. -/
@[expose] def freeColsBadExample : List (Finset ℕ+) := [{1, 3}]

/-- The single column `[{1, 3}]` fails `IsEnumeratedFreeCols`. -/
theorem not_isEnumeratedFreeCols_freeColsBadExample :
    ¬ IsEnumeratedFreeCols freeColsBadExample := by
  intro h
  let j0 : Fin freeColsBadExample.length := ⟨0, by decide⟩
  have hlab := h.2.1 j0 ⟨1, by decide⟩ 3 (by decide)
  have hmin : (freeColsBadExample[j0]).min' ⟨1, by decide⟩ = 1 := by decide
  rw [hmin] at hlab
  have hne : freeColHLabel freeColsBadExample 3 j0 ≠
      freeColHLabel freeColsBadExample 1 j0 +
        ((freeColsBadExample[j0]).filter (· < 3)).card := by
    decide
  exact hne hlab

/-- The single column `[{1, 3}]` has no placement resulting in a Rothe diagram. -/
theorem no_rotheDiagram_placement_freeColsBadExample :
    ¬ ∃ w : Fin freeColsBadExample.length → ℕ+,
      StrictMono w ∧ IsRotheDiagram (placedDiagram freeColsBadExample w) := by
  have hne : ∀ α ∈ freeColsBadExample, α.Nonempty := by
    intro α hα
    simp only [freeColsBadExample, List.mem_singleton] at hα
    exact hα ▸ ⟨1, by decide⟩
  rw [exists_rotheDiagram_placement_iff freeColsBadExample hne]
  exact fun ⟨hE, _⟩ ↦ not_isEnumeratedFreeCols_freeColsBadExample hE

/-- The pair of free columns `[{1}, {2}]`, which is enumerated but fails step-out avoidance. -/
@[expose] def freeColsStepOutBadExample : List (Finset ℕ+) := [{1}, {2}]

/-- The pair `[{1}, {2}]` satisfies `IsEnumeratedFreeCols`. -/
theorem isEnumeratedFreeCols_freeColsStepOutBadExample :
    IsEnumeratedFreeCols freeColsStepOutBadExample := by
  refine ⟨?_, ?_, ?_⟩
  · intro (j : Fin 2)
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · intro (j : Fin 2) hne i hi
    fin_cases j <;>
      simp only [freeColsStepOutBadExample, Fin.getElem_fin, List.getElem_cons_zero,
        List.getElem_cons_succ, Finset.mem_singleton] at hi <;>
      subst hi
    · have hmin : ({1} : Finset ℕ+).min' hne = 1 := Finset.min'_singleton 1
      change freeColHLabel freeColsStepOutBadExample 1 (0 : Fin 2) =
        freeColHLabel freeColsStepOutBadExample (({1} : Finset ℕ+).min' hne) (0 : Fin 2) +
          (({1} : Finset ℕ+).filter (· < 1)).card
      rw [hmin]
      decide
    · have hmin : ({2} : Finset ℕ+).min' hne = 2 := Finset.min'_singleton 2
      change freeColHLabel freeColsStepOutBadExample 2 (1 : Fin 2) =
        freeColHLabel freeColsStepOutBadExample (({2} : Finset ℕ+).min' hne) (1 : Fin 2) +
          (({2} : Finset ℕ+).filter (· < 2)).card
      rw [hmin]
      decide
  · intro (j₁ : Fin 2) (j₂ : Fin 2) hj h₁ h₂
    fin_cases j₁ <;> fin_cases j₂ <;> try exact absurd hj (by decide)
    have hmin1 : ({1} : Finset ℕ+).min' h₁ = 1 := Finset.min'_singleton 1
    have hmin2 : ({2} : Finset ℕ+).min' h₂ = 2 := Finset.min'_singleton 2
    change freeColHLabel freeColsStepOutBadExample (({1} : Finset ℕ+).min' h₁) (0 : Fin 2) <
      freeColHLabel freeColsStepOutBadExample (({2} : Finset ℕ+).min' h₂) (1 : Fin 2)
    rw [hmin1, hmin2]
    decide

/-- The pair `[{1}, {2}]` fails step-out avoidance. -/
theorem not_isFreeColsStepOutAvoiding_freeColsStepOutBadExample :
    ¬ IsFreeColsStepOutAvoiding freeColsStepOutBadExample := by
  intro h
  refine h (i₁ := 1) (j₁ := (⟨0, by decide⟩ : Fin freeColsStepOutBadExample.length))
    (i₂ := 2) (j₂ := (⟨1, by decide⟩ : Fin freeColsStepOutBadExample.length)) ?_
  rw [isFreeColsStepOut_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The pair `[{1}, {2}]` has no placement resulting in a Rothe diagram. -/
theorem no_rotheDiagram_placement_freeColsStepOutBadExample :
    ¬ ∃ w : Fin freeColsStepOutBadExample.length → ℕ+,
      StrictMono w ∧ IsRotheDiagram (placedDiagram freeColsStepOutBadExample w) := by
  have hne : ∀ α ∈ freeColsStepOutBadExample, α.Nonempty := by
    intro α hα
    simp only [freeColsStepOutBadExample, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  rw [exists_rotheDiagram_placement_iff freeColsStepOutBadExample hne]
  exact fun ⟨_, hS⟩ ↦ not_isFreeColsStepOutAvoiding_freeColsStepOutBadExample hS

private def fin4Fun2413 : Fin 4 → Fin 4 | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
private def fin4Inv2413 : Fin 4 → Fin 4 | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1

private def permFin2413 : Equiv.Perm (Fin 4) :=
  ⟨fin4Fun2413, fin4Inv2413, by decide, by decide⟩

/-- The permutation $w = 2413 \in \mathfrak{S}_\infty$ fixing all $i \ge 5$. -/
def perm2413 : FinitaryPosPerm := ofFinPerm 4 permFin2413

/-- The explicit 3-bubble Rothe diagram $\mathbb{D}(2413) = \{(1, 1), (2, 1), (2, 3)\}$. -/
@[expose] def exRothe2413 : BubbleDiagram := {(1, 1), (2, 1), (2, 3)}

/-- Verification that `rotheDiagram perm2413` equals `exRothe2413`. -/
theorem rotheDiagram_perm2413 : rotheDiagram perm2413 = exRothe2413 := by
  rw [perm2413, rotheDiagram_ofFinPerm]
  decide

/-- A collection containing an empty column, $C = [\{1, 2\}, \emptyset, \{2\}]$, which still
admits a unique Rothe-diagram placement `![1, 2, 3]`, demonstrating why the nonempty-column
hypothesis is necessary for the forward implication of `existsUnique_rotheDiagram_placement_iff`. -/
@[expose] def freeColsWithEmptyExample : List (Finset ℕ+) := [{1, 2}, ∅, {2}]

/-- Placing `[{1, 2}, ∅, {2}]` at `![1, 2, 3]` produces $\mathbb{D}(2413)$. -/
theorem placedDiagram_freeColsWithEmptyExample :
    placedDiagram freeColsWithEmptyExample ![1, 2, 3] = rotheDiagram perm2413 := by
  rw [rotheDiagram_perm2413]
  decide

/-- Despite containing an empty column, `[{1, 2}, ∅, {2}]` admits a unique placement resulting in
a Rothe diagram, namely `![1, 2, 3]`. -/
theorem existsUnique_rotheDiagram_placement_freeColsWithEmptyExample :
    ∃! w : Fin freeColsWithEmptyExample.length → ℕ+,
      StrictMono w ∧ IsRotheDiagram (placedDiagram freeColsWithEmptyExample w) := by
  refine ⟨![1, 2, 3], ⟨?_, ⟨perm2413, placedDiagram_freeColsWithEmptyExample⟩⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · rintro w ⟨hw, hR⟩
    have hE : IsEnumerated (placedDiagram freeColsWithEmptyExample w) :=
      ((isRotheDiagram_iff_enumerated_and_stepOutAvoiding _).mp hR).1
    let j0 : Fin freeColsWithEmptyExample.length := ⟨0, by decide⟩
    let j1 : Fin freeColsWithEmptyExample.length := ⟨1, by decide⟩
    let j2 : Fin freeColsWithEmptyExample.length := ⟨2, by decide⟩
    have h10 : (1, w j0) ∈ placedDiagram freeColsWithEmptyExample w :=
      (mem_placedDiagram_apply_iff hw).mpr (by decide)
    have h22 : (2, w j2) ∈ placedDiagram freeColsWithEmptyExample w :=
      (mem_placedDiagram_apply_iff hw).mpr (by decide)
    have hv10 := hE h10
    rw [freeColHLabel_eq_hLabel_placedDiagram hw, vLabel_placedDiagram hw] at hv10
    have hfilt10 : ({1, 2} : Finset ℕ+).filter (· < 1) = ∅ := by decide
    have hhl10 :
        freeColHLabel freeColsWithEmptyExample 1 ⟨0, by decide⟩ = 1 := by decide
    change freeColHLabel freeColsWithEmptyExample 1 ⟨0, by decide⟩ =
      (w j0 : ℕ) + (({1, 2} : Finset ℕ+).filter (· < 1)).card at hv10
    rw [hhl10, hfilt10, Finset.card_empty, add_zero] at hv10
    have hw0 : (w j0 : ℕ) = 1 := hv10.symm
    have hv22 := hE h22
    rw [freeColHLabel_eq_hLabel_placedDiagram hw, vLabel_placedDiagram hw] at hv22
    have hfilt22 : ({2} : Finset ℕ+).filter (· < 2) = ∅ := by decide
    have hhl22 :
        freeColHLabel freeColsWithEmptyExample 2 ⟨2, by decide⟩ = 3 := by decide
    change freeColHLabel freeColsWithEmptyExample 2 ⟨2, by decide⟩ =
      (w j2 : ℕ) + (({2} : Finset ℕ+).filter (· < 2)).card at hv22
    rw [hhl22, hfilt22, Finset.card_empty, add_zero] at hv22
    have hw2 : (w j2 : ℕ) = 3 := hv22.symm
    have h01 : (w j0 : ℕ) < (w j1 : ℕ) := (PNat.coe_lt_coe _ _).mpr (hw (by decide : j0 < j1))
    have h12 : (w j1 : ℕ) < (w j2 : ℕ) := (PNat.coe_lt_coe _ _).mpr (hw (by decide : j1 < j2))
    have hw1 : (w j1 : ℕ) = 2 := by omega
    refine funext fun (j : Fin 3) ↦ ?_
    fin_cases j
    · exact PNat.eq hw0
    · exact PNat.eq hw1
    · exact PNat.eq hw2

end FreeColumnExamples

end Papers.arxiv_2303_11392
