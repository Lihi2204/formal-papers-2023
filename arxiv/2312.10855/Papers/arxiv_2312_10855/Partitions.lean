module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Barrese, "Weighted File Placements
   on Singleton Boards", arXiv:2312.10855, https://arxiv.org/abs/2312.10855. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10855.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Constructive Partitions of Non-$m$-Level File Placements on Singleton Boards

Constructive partition of the set $\mathcal{F}'(B, m)$ of file placements on a singleton board
$B$ that are not $m$-level rook placements, together with cardinality formulas, concrete benchmark
examples, inductive weight-sum vanishing, and constructive derivation of total cancellation for
Kenneth Barrese, *Weighted File Placements on Singleton Boards* (`arXiv:2312.10855v1`), formalized
under standard Lean axioms.

## Main declarations

- **Multi-rook levels and canonical chosen level**: `multiRookLevels`,
  `multiRookLevels_nonempty_iff`, `minMultiRookCount`, `chosenLevel`,
  `two_le_levelCount_chosenLevel`, `levelCount_chosenLevel_le`,
  `chosenLevel_le_of_levelCount_eq`, and `chosenLevel_eq_of_forall_levelCount_eq`.
- **Level splitting and extremal rooks**: `rooksInLevel`, `rooksOutsideLevel`, `IsLeftmostInLevel`,
  `IsRightmostInLevel`, `leftmostColInLevel`, `rightmostColInLevel`, `leftmostRookInLevel`,
  `rightmostRookInLevel`, `existsUnique_isLeftmostInLevel`, and `existsUnique_isRightmostInLevel`.
- **Partition classes**: `levelMovementClass`, `partitionClass`, `self_mem_partitionClass`,
  `partitionClass_eq_of_mem`, `disjoint_partitionClass_of_ne`, `pairwiseDisjoint_partitionClasses`,
  and `biUnion_partitionClasses_eq`.
- **Cardinality and benchmark witnesses**: `levelMovementClassEquivFun`, `card_levelMovementClass`,
  `card_partitionClass`, `exBoardFig5`, `exFileFig5TopLeft`, `exFileFig5TopRight`,
  `exFileFig5BotLeft`, `exFileFig5BotRight`, and the non-singleton counterexample
  `not_card_partitionClass_nonSingleton`.
- **Vanishing of $m$-weight sums**: `mWeight_eq_mWeight_rooksOutsideLevel_mul`,
  `sum_mWeight_insert_level_col`, `sum_mWeight_partitionClass_of_levelCount_eq_two`,
  `chosenLevel_erase_rightmost`, `sum_mWeight_partitionClass_eq_mul_erase_rightmost`,
  `sum_mWeight_levelMovementClass_eq_zero`, `sum_mWeight_partitionClass_eq_zero`,
  `sum_mWeight_nonMLevelKFilePlacements_eq_zero_via_partition`, and
  `sum_mWeight_nonMLevelFilePlacements_eq_zero_via_partition`.

## Source correspondence

Source file: `main.tex`, Section 4 (`\label{sec:par}`):

- Lines 309–314: `multiRookLevels`, `chosenLevel`, `rooksInLevel`, `rooksOutsideLevel`,
  `IsLeftmostInLevel`, `levelMovementClass`, `partitionClass`, `pairwiseDisjoint_partitionClasses`,
  `biUnion_partitionClasses_eq`.
- Unlabeled Lemma (lines 315–321): `levelMovementClassEquivFun`, `card_levelMovementClass`,
  `card_partitionClass`.
- Figure 5 (`\label{parExample}`, lines 323–407 & 428–433): `exBoardFig5`, `exFileFig5TopLeft`,
  `exFileFig5TopRight`, `exFileFig5BotLeft`, `exFileFig5BotRight`,
  `partitionClass_exFileFig5TopLeft`, `sum_mWeight_partitionClass_exFileFig5TopLeft`, and
  single-rook movement non-cancellation witnesses.
- Lemma 8 (`\label{base case}`, lines 411–426): `sum_mWeight_partitionClass_of_levelCount_eq_two`,
  `sum_mWeight_levelMovementClass_of_levelCount_eq_two`.
- Theorem 9 (`\label{partitions}`, lines 434–459) and constructive derivation of Corollary 6:
  `sum_mWeight_partitionClass_eq_mul_erase_rightmost`, `sum_mWeight_partitionClass_eq_zero`,
  `sum_mWeight_nonMLevelKFilePlacements_eq_zero_via_partition`, and
  `sum_mWeight_nonMLevelFilePlacements_eq_zero_via_partition`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10855

/-! ### Section 1: Multi-Rook Levels, Chosen Level, and Extremal Rooks -/

/-- The finite set of $m$-levels containing at least two rooks of a cell placement $F$. -/
def multiRookLevels (m : ℕ) (F : Finset (ℕ × ℕ)) : Finset ℕ :=
  (F.image (cellLevel m)).filter fun l ↦ 2 ≤ levelCount m F l

/-- Definitional unfolding of `multiRookLevels`. -/
theorem multiRookLevels_def (m : ℕ) (F : Finset (ℕ × ℕ)) :
    multiRookLevels m F = (F.image (cellLevel m)).filter fun l ↦ 2 ≤ levelCount m F l := rfl

@[simp, grind =]
theorem mem_multiRookLevels {m : ℕ} {F : Finset (ℕ × ℕ)} {l : ℕ} :
    l ∈ multiRookLevels m F ↔ 2 ≤ levelCount m F l := by
  rw [multiRookLevels_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h ↦ h.2
  · intro hle
    refine ⟨?_, hle⟩
    have hpos : 0 < (F.filter fun c ↦ cellLevel m c = l).card := by
      rw [← levelCount_def]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩

/-- Equal level counts imply identical multi-rook level sets. -/
theorem multiRookLevels_eq_of_forall_levelCount_eq {m : ℕ} {F₁ F₂ : Finset (ℕ × ℕ)}
    (h : ∀ l, levelCount m F₁ l = levelCount m F₂ l) :
    multiRookLevels m F₁ = multiRookLevels m F₂ := by
  ext l; simp [h l]

/-- A file placement $F$ on $B$ fails to be an $m$-level rook placement if and only if
`multiRookLevels m F` is nonempty. -/
theorem multiRookLevels_nonempty_iff {m : ℕ} {B F : Finset (ℕ × ℕ)} (hF : IsFilePlacement B F) :
    (multiRookLevels m F).Nonempty ↔ ¬ IsMLevelRookPlacement m B F := by
  rw [isFilePlacement_iff] at hF
  constructor
  · rintro ⟨l, hl⟩ hml
    rw [mem_multiRookLevels, levelCount_def] at hl
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hl)
    rw [Finset.mem_filter] at hc₁ hc₂
    exact ((isMLevelRookPlacement_iff.mp hml).2 c₁ hc₁.1 c₂ hc₂.1 hne).1
      (hc₁.2.trans hc₂.2.symm)
  · intro hnot
    rw [isMLevelRookPlacement_iff, not_and_or] at hnot
    rcases hnot with hsub | hpair
    · exact False.elim (hsub hF.1)
    · push Not at hpair
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, hbad⟩ := hpair
      have hsame : cellLevel m c₁ = cellLevel m c₂ :=
        by_contra fun hlev ↦ hF.2 c₁ hc₁ c₂ hc₂ hne (hbad hlev)
      refine ⟨cellLevel m c₁, mem_multiRookLevels.mpr ?_⟩
      rw [levelCount_def]
      have hsub2 : ({c₁, c₂} : Finset (ℕ × ℕ)) ⊆
          F.filter fun c ↦ cellLevel m c = cellLevel m c₁ := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | h
        · exact Finset.mem_filter.mpr ⟨hc₁, rfl⟩
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hc₂, hsame.symm⟩
      calc 2 = ({c₁, c₂} : Finset (ℕ × ℕ)).card := (Finset.card_pair hne).symm
        _ ≤ (F.filter fun c ↦ cellLevel m c = cellLevel m c₁).card := Finset.card_le_card hsub2

/-- Any element of `nonMLevelFilePlacements B m` has at least one multi-rook level. -/
theorem multiRookLevels_nonempty_of_mem_nonMLevel {m : ℕ} {B F : Finset (ℕ × ℕ)}
    (hF : F ∈ nonMLevelFilePlacements B m) : (multiRookLevels m F).Nonempty :=
  (multiRookLevels_nonempty_iff (mem_nonMLevelFilePlacements.mp hF).1).mpr
    (mem_nonMLevelFilePlacements.mp hF).2

/-- The minimum number of rooks among all multi-rook levels of $F$, defaulting to $0$ when $F$ has
no multi-rook levels. -/
def minMultiRookCount (m : ℕ) (F : Finset (ℕ × ℕ)) : ℕ :=
  if h : (multiRookLevels m F).Nonempty then (multiRookLevels m F).inf' h (levelCount m F) else 0

/-- Definitional unfolding of `minMultiRookCount`. -/
theorem minMultiRookCount_def (m : ℕ) (F : Finset (ℕ × ℕ)) :
    minMultiRookCount m F =
      if h : (multiRookLevels m F).Nonempty then (multiRookLevels m F).inf' h (levelCount m F)
      else 0 := rfl

/-- The canonical chosen multi-rook level $l(F)$: the lowest $m$-level containing the fewest rooks
among levels with at least two rooks (defaulting to $0$ when no multi-rook level exists). -/
def chosenLevel (m : ℕ) (F : Finset (ℕ × ℕ)) : ℕ :=
  if h : ((multiRookLevels m F).filter fun l ↦ levelCount m F l = minMultiRookCount m F).Nonempty
  then ((multiRookLevels m F).filter fun l ↦ levelCount m F l = minMultiRookCount m F).min' h
  else 0

/-- Definitional unfolding of `chosenLevel`. -/
theorem chosenLevel_def (m : ℕ) (F : Finset (ℕ × ℕ)) :
    chosenLevel m F =
      if h :
          ((multiRookLevels m F).filter fun l ↦ levelCount m F l = minMultiRookCount m F).Nonempty
      then ((multiRookLevels m F).filter fun l ↦ levelCount m F l = minMultiRookCount m F).min' h
      else 0 := rfl

private theorem chosenLevel_spec_aux {m : ℕ} {F : Finset (ℕ × ℕ)}
    (h : (multiRookLevels m F).Nonempty) :
    chosenLevel m F ∈ multiRookLevels m F ∧
      levelCount m F (chosenLevel m F) = minMultiRookCount m F := by
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_inf' h (levelCount m F)
  have hmin : minMultiRookCount m F = levelCount m F l₀ := by
    rw [minMultiRookCount_def, dite_eq_left_of_eq_true (eq_true h), hl₀_eq]
  let S := (multiRookLevels m F).filter fun l ↦ levelCount m F l = minMultiRookCount m F
  have hS : S.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨hl₀_mem, hmin.symm⟩⟩
  have hchosen : chosenLevel m F = S.min' hS := by
    rw [chosenLevel_def, dite_eq_left_of_eq_true (eq_true hS)]
  have hmem := Finset.min'_mem S hS
  rw [Finset.mem_filter] at hmem
  rwa [hchosen]

/-- When `multiRookLevels m F` is nonempty, `chosenLevel m F` belongs to `multiRookLevels m F`. -/
theorem chosenLevel_mem_multiRookLevels {m : ℕ} {F : Finset (ℕ × ℕ)}
    (h : (multiRookLevels m F).Nonempty) : chosenLevel m F ∈ multiRookLevels m F :=
  (chosenLevel_spec_aux h).1

/-- When `multiRookLevels m F` is nonempty, `chosenLevel m F` contains at least $2$ rooks. -/
theorem two_le_levelCount_chosenLevel {m : ℕ} {F : Finset (ℕ × ℕ)}
    (h : (multiRookLevels m F).Nonempty) : 2 ≤ levelCount m F (chosenLevel m F) :=
  mem_multiRookLevels.mp (chosenLevel_mem_multiRookLevels h)

/-- When `multiRookLevels m F` is nonempty, `levelCount m F (chosenLevel m F)` equals
`minMultiRookCount m F`. -/
theorem levelCount_chosenLevel_eq_minMultiRookCount {m : ℕ} {F : Finset (ℕ × ℕ)}
    (h : (multiRookLevels m F).Nonempty) :
    levelCount m F (chosenLevel m F) = minMultiRookCount m F :=
  (chosenLevel_spec_aux h).2

/-- Minimality of `chosenLevel m F`: no multi-rook level of $F$ contains fewer rooks than
`chosenLevel m F`. -/
theorem levelCount_chosenLevel_le {m : ℕ} {F : Finset (ℕ × ℕ)}
    (h : (multiRookLevels m F).Nonempty) {l : ℕ} (hl : 2 ≤ levelCount m F l) :
    levelCount m F (chosenLevel m F) ≤ levelCount m F l := by
  rw [levelCount_chosenLevel_eq_minMultiRookCount h, minMultiRookCount_def,
    dite_eq_left_of_eq_true (eq_true h)]
  exact Finset.inf'_le (levelCount m F) (mem_multiRookLevels.mpr hl)

/-- Tie-breaking minimality of `chosenLevel m F`: among levels achieving the minimum multi-rook
count, `chosenLevel m F` is the smallest level index. -/
theorem chosenLevel_le_of_levelCount_eq {m : ℕ} {F : Finset (ℕ × ℕ)}
    (h : (multiRookLevels m F).Nonempty) {l : ℕ}
    (hl : levelCount m F l = levelCount m F (chosenLevel m F)) :
    chosenLevel m F ≤ l := by
  have hl2 : 2 ≤ levelCount m F l := hl ▸ two_le_levelCount_chosenLevel h
  let S := (multiRookLevels m F).filter fun l' ↦ levelCount m F l' = minMultiRookCount m F
  have hlS : l ∈ S := Finset.mem_filter.mpr
    ⟨mem_multiRookLevels.mpr hl2, hl.trans (levelCount_chosenLevel_eq_minMultiRookCount h)⟩
  have hS : S.Nonempty := ⟨l, hlS⟩
  rw [chosenLevel_def, dite_eq_left_of_eq_true (eq_true hS)]
  exact Finset.min'_le S l hlS

/-- If two placements have identical level counts across all levels, they share the same
`chosenLevel`. -/
theorem chosenLevel_eq_of_forall_levelCount_eq {m : ℕ} {F₁ F₂ : Finset (ℕ × ℕ)}
    (h : ∀ l, levelCount m F₁ l = levelCount m F₂ l) :
    chosenLevel m F₁ = chosenLevel m F₂ := by
  have hmrl := multiRookLevels_eq_of_forall_levelCount_eq h
  have hmin : minMultiRookCount m F₁ = minMultiRookCount m F₂ := by
    rw [minMultiRookCount_def, minMultiRookCount_def]
    split_ifs with h1 h2 h2
    · exact le_antisymm
        (Finset.le_inf' h2 _ fun l hl ↦ by rw [← h l]; exact Finset.inf'_le _ (hmrl.symm ▸ hl))
        (Finset.le_inf' h1 _ fun l hl ↦ by rw [h l]; exact Finset.inf'_le _ (hmrl ▸ hl))
    · exact False.elim (h2 (hmrl ▸ h1))
    · exact False.elim (h1 (hmrl.symm ▸ h2))
    · rfl
  have hfilt :
      (multiRookLevels m F₁).filter (fun l ↦ levelCount m F₁ l = minMultiRookCount m F₁) =
        (multiRookLevels m F₂).filter (fun l ↦ levelCount m F₂ l = minMultiRookCount m F₂) := by
    ext l; simp only [Finset.mem_filter, hmrl, h l, hmin]
  rw [chosenLevel_def, chosenLevel_def]
  split_ifs with h1 h2 h2
  · simp only [hfilt]
  · exact False.elim (h2 (hfilt ▸ h1))
  · exact False.elim (h1 (hfilt.symm ▸ h2))
  · rfl

/-- If level $l$ has strictly fewer rooks than every other multi-rook level of $F$, then
`chosenLevel m F = l`. -/
theorem chosenLevel_eq_unique_min {m : ℕ} {F : Finset (ℕ × ℕ)} {l : ℕ}
    (hl : 2 ≤ levelCount m F l)
    (huniq : ∀ l', l' ≠ l → 2 ≤ levelCount m F l' → levelCount m F l < levelCount m F l') :
    chosenLevel m F = l := by
  have hne : (multiRookLevels m F).Nonempty := ⟨l, mem_multiRookLevels.mpr hl⟩
  have hle := levelCount_chosenLevel_le hne hl
  by_contra hdiff
  have hlt := huniq (chosenLevel m F) hdiff (two_le_levelCount_chosenLevel hne)
  omega

/-- The subset of cells of $F$ lying in $m$-level $l$. -/
def rooksInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) : Finset (ℕ × ℕ) :=
  F.filter fun c ↦ cellLevel m c = l

/-- Definitional unfolding of `rooksInLevel`. -/
theorem rooksInLevel_def (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    rooksInLevel m F l = F.filter fun c ↦ cellLevel m c = l := rfl

@[simp, grind =]
theorem mem_rooksInLevel {m : ℕ} {F : Finset (ℕ × ℕ)} {l : ℕ} {c : ℕ × ℕ} :
    c ∈ rooksInLevel m F l ↔ c ∈ F ∧ cellLevel m c = l := by
  rw [rooksInLevel_def, Finset.mem_filter]

/-- The subset of cells of $F$ lying outside $m$-level $l$. -/
def rooksOutsideLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) : Finset (ℕ × ℕ) :=
  F.filter fun c ↦ cellLevel m c ≠ l

/-- Definitional unfolding of `rooksOutsideLevel`. -/
theorem rooksOutsideLevel_def (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    rooksOutsideLevel m F l = F.filter fun c ↦ cellLevel m c ≠ l := rfl

@[simp, grind =]
theorem mem_rooksOutsideLevel {m : ℕ} {F : Finset (ℕ × ℕ)} {l : ℕ} {c : ℕ × ℕ} :
    c ∈ rooksOutsideLevel m F l ↔ c ∈ F ∧ cellLevel m c ≠ l := by
  rw [rooksOutsideLevel_def, Finset.mem_filter]

/-- Partition of $F$ into `rooksInLevel m F l` and `rooksOutsideLevel m F l`. -/
theorem rooksInLevel_union_rooksOutsideLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    rooksInLevel m F l ∪ rooksOutsideLevel m F l = F := by
  ext c; simp only [Finset.mem_union, mem_rooksInLevel, mem_rooksOutsideLevel]; tauto

/-- Disjointness of `rooksInLevel m F l` and `rooksOutsideLevel m F l`. -/
theorem disjoint_rooksInLevel_rooksOutsideLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    Disjoint (rooksInLevel m F l) (rooksOutsideLevel m F l) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  exact (mem_rooksOutsideLevel.mp h2).2 (mem_rooksInLevel.mp h1).2

/-- Cardinality of `rooksInLevel m F l` equals `levelCount m F l`. -/
@[simp]
theorem card_rooksInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    (rooksInLevel m F l).card = levelCount m F l := by
  rw [rooksInLevel_def, levelCount_def]

/-- Total rook count decomposition `(rooksInLevel m F l).card + (rooksOutsideLevel m F l).card =
F.card`. -/
theorem card_rooksInLevel_add_card_rooksOutsideLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    (rooksInLevel m F l).card + (rooksOutsideLevel m F l).card = F.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_rooksInLevel_rooksOutsideLevel m F l),
    rooksInLevel_union_rooksOutsideLevel]

/-- Both `rooksInLevel` and `rooksOutsideLevel` of a file placement are file placements. -/
theorem isFilePlacement_rooksInLevel {m : ℕ} {B F : Finset (ℕ × ℕ)} (l : ℕ)
    (hF : IsFilePlacement B F) : IsFilePlacement B (rooksInLevel m F l) :=
  hF.subset (Finset.filter_subset _ F)

/-- `rooksOutsideLevel m F l` is a file placement whenever $F$ is. -/
theorem isFilePlacement_rooksOutsideLevel {m : ℕ} {B F : Finset (ℕ × ℕ)} (l : ℕ)
    (hF : IsFilePlacement B F) : IsFilePlacement B (rooksOutsideLevel m F l) :=
  hF.subset (Finset.filter_subset _ F)

/-- Predicate asserting that cell $c$ is the leftmost rook of $F$ in $m$-level $l$. -/
def IsLeftmostInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) (c : ℕ × ℕ) : Prop :=
  c ∈ rooksInLevel m F l ∧ ∀ d ∈ rooksInLevel m F l, c.2 ≤ d.2

/-- Definitional unfolding of `IsLeftmostInLevel`. -/
theorem isLeftmostInLevel_def (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) (c : ℕ × ℕ) :
    IsLeftmostInLevel m F l c = (c ∈ rooksInLevel m F l ∧ ∀ d ∈ rooksInLevel m F l, c.2 ≤ d.2) :=
  rfl

/-- Decidability of `IsLeftmostInLevel`. -/
instance instDecidableIsLeftmostInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) (c : ℕ × ℕ) :
    Decidable (IsLeftmostInLevel m F l c) :=
  inferInstanceAs (Decidable (c ∈ rooksInLevel m F l ∧ ∀ d ∈ rooksInLevel m F l, c.2 ≤ d.2))

/-- Predicate asserting that cell $c$ is the rightmost rook of $F$ in $m$-level $l$. -/
def IsRightmostInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) (c : ℕ × ℕ) : Prop :=
  c ∈ rooksInLevel m F l ∧ ∀ d ∈ rooksInLevel m F l, d.2 ≤ c.2

/-- Definitional unfolding of `IsRightmostInLevel`. -/
theorem isRightmostInLevel_def (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) (c : ℕ × ℕ) :
    IsRightmostInLevel m F l c =
      (c ∈ rooksInLevel m F l ∧ ∀ d ∈ rooksInLevel m F l, d.2 ≤ c.2) := rfl

/-- Decidability of `IsRightmostInLevel`. -/
instance instDecidableIsRightmostInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) (c : ℕ × ℕ) :
    Decidable (IsRightmostInLevel m F l c) :=
  inferInstanceAs (Decidable (c ∈ rooksInLevel m F l ∧ ∀ d ∈ rooksInLevel m F l, d.2 ≤ c.2))

/-- Minimum column index among rooks of $F$ in level $l$ (defaulting to $0$ when empty). -/
def leftmostColInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) : ℕ :=
  if h : (rooksInLevel m F l).Nonempty then (rooksInLevel m F l).inf' h Prod.snd else 0

/-- Definitional unfolding of `leftmostColInLevel`. -/
theorem leftmostColInLevel_def (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    leftmostColInLevel m F l =
      if h : (rooksInLevel m F l).Nonempty then (rooksInLevel m F l).inf' h Prod.snd else 0 := rfl

/-- Maximum column index among rooks of $F$ in level $l$ (defaulting to $0$ when empty). -/
def rightmostColInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) : ℕ :=
  if h : (rooksInLevel m F l).Nonempty then (rooksInLevel m F l).sup' h Prod.snd else 0

/-- Definitional unfolding of `rightmostColInLevel`. -/
theorem rightmostColInLevel_def (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    rightmostColInLevel m F l =
      if h : (rooksInLevel m F l).Nonempty then (rooksInLevel m F l).sup' h Prod.snd else 0 := rfl

/-- Computable selector returning the leftmost rook of $F$ in $m$-level $l$ when present. -/
def leftmostRookInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) : Option (ℕ × ℕ) :=
  let S := (rooksInLevel m F l).filter fun c ↦ c.2 = leftmostColInLevel m F l
  if h : S.Nonempty then some (S.inf' h Prod.fst, leftmostColInLevel m F l) else none

/-- Computable selector returning the rightmost rook of $F$ in $m$-level $l$ when present. -/
def rightmostRookInLevel (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) : Option (ℕ × ℕ) :=
  let S := (rooksInLevel m F l).filter fun c ↦ c.2 = rightmostColInLevel m F l
  if h : S.Nonempty then some (S.sup' h Prod.fst, rightmostColInLevel m F l) else none

/-- Uniqueness of the leftmost rook in level $l$ for any file placement. -/
theorem IsLeftmostInLevel.unique {m : ℕ} {B F : Finset (ℕ × ℕ)} (hF : IsFilePlacement B F)
    {l : ℕ} {c₁ c₂ : ℕ × ℕ} (h₁ : IsLeftmostInLevel m F l c₁) (h₂ : IsLeftmostInLevel m F l c₂) :
    c₁ = c₂ := by
  have hcol : c₁.2 = c₂.2 := le_antisymm (h₁.2 c₂ h₂.1) (h₂.2 c₁ h₁.1)
  by_contra hne
  exact (isFilePlacement_iff.mp hF).2 c₁ (mem_rooksInLevel.mp h₁.1).1
    c₂ (mem_rooksInLevel.mp h₂.1).1 hne hcol

/-- Uniqueness of the rightmost rook in level $l$ for any file placement. -/
theorem IsRightmostInLevel.unique {m : ℕ} {B F : Finset (ℕ × ℕ)} (hF : IsFilePlacement B F)
    {l : ℕ} {c₁ c₂ : ℕ × ℕ} (h₁ : IsRightmostInLevel m F l c₁)
    (h₂ : IsRightmostInLevel m F l c₂) : c₁ = c₂ := by
  have hcol : c₁.2 = c₂.2 := le_antisymm (h₂.2 c₁ h₁.1) (h₁.2 c₂ h₂.1)
  by_contra hne
  exact (isFilePlacement_iff.mp hF).2 c₁ (mem_rooksInLevel.mp h₁.1).1
    c₂ (mem_rooksInLevel.mp h₂.1).1 hne hcol

/-- Existence and uniqueness of the leftmost rook in any nonempty level of a file placement. -/
theorem existsUnique_isLeftmostInLevel {m : ℕ} {B F : Finset (ℕ × ℕ)} (hF : IsFilePlacement B F)
    {l : ℕ} (hl : 1 ≤ levelCount m F l) : ∃! c, IsLeftmostInLevel m F l c := by
  have hne : (rooksInLevel m F l).Nonempty := Finset.card_pos.mp (by rwa [card_rooksInLevel])
  obtain ⟨c, hc_mem, hc_eq⟩ := Finset.exists_mem_eq_inf' hne Prod.snd
  refine ⟨c, ⟨hc_mem, fun d hd ↦ ?_⟩, fun d hd ↦ hd.unique hF ⟨hc_mem, fun e he ↦ ?_⟩⟩
  · rw [← hc_eq]; exact Finset.inf'_le Prod.snd hd
  · rw [← hc_eq]; exact Finset.inf'_le Prod.snd he

/-- Existence and uniqueness of the rightmost rook in any nonempty level of a file placement. -/
theorem existsUnique_isRightmostInLevel {m : ℕ} {B F : Finset (ℕ × ℕ)} (hF : IsFilePlacement B F)
    {l : ℕ} (hl : 1 ≤ levelCount m F l) : ∃! c, IsRightmostInLevel m F l c := by
  have hne : (rooksInLevel m F l).Nonempty := Finset.card_pos.mp (by rwa [card_rooksInLevel])
  obtain ⟨c, hc_mem, hc_eq⟩ := Finset.exists_mem_eq_sup' hne Prod.snd
  refine ⟨c, ⟨hc_mem, fun d hd ↦ ?_⟩, fun d hd ↦ hd.unique hF ⟨hc_mem, fun e he ↦ ?_⟩⟩
  · rw [← hc_eq]; exact Finset.le_sup' Prod.snd hd
  · rw [← hc_eq]; exact Finset.le_sup' Prod.snd he

/-- Characterization of `leftmostRookInLevel` on any file placement. -/
theorem leftmostRookInLevel_eq_some_iff {m : ℕ} {B F : Finset (ℕ × ℕ)} (hF : IsFilePlacement B F)
    {l : ℕ} {c : ℕ × ℕ} :
    leftmostRookInLevel m F l = some c ↔ IsLeftmostInLevel m F l c := by
  constructor
  · intro hopt; rw [leftmostRookInLevel] at hopt; split_ifs at hopt with hS
    · obtain rfl : c = (_, leftmostColInLevel m F l) := Option.some.inj hopt.symm
      let S := (rooksInLevel m F l).filter fun d ↦ d.2 = leftmostColInLevel m F l
      obtain ⟨c', hc', hc'_eq⟩ := Finset.exists_mem_eq_inf' (hS : S.Nonempty) Prod.fst
      have hc'mem := Finset.mem_filter.mp hc'
      have hcc' : (S.inf' hS Prod.fst, leftmostColInLevel m F l) = c' :=
        Prod.ext hc'_eq hc'mem.2.symm
      change IsLeftmostInLevel m F l (S.inf' hS Prod.fst, leftmostColInLevel m F l); rw [hcc']
      refine ⟨hc'mem.1, fun d hd ↦ ?_⟩
      rw [hc'mem.2, leftmostColInLevel_def, dite_eq_left_of_eq_true (eq_true ⟨c', hc'mem.1⟩)]
      exact Finset.inf'_le Prod.snd hd
  · intro hleft
    have hne : (rooksInLevel m F l).Nonempty := ⟨c, hleft.1⟩
    have hcol : c.2 = leftmostColInLevel m F l := by
      rw [leftmostColInLevel_def, dite_eq_left_of_eq_true (eq_true hne)]
      exact le_antisymm (Finset.le_inf' hne _ hleft.2) (Finset.inf'_le Prod.snd hleft.1)
    let S := (rooksInLevel m F l).filter fun d ↦ d.2 = leftmostColInLevel m F l
    have hS : S.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hleft.1, hcol⟩⟩
    have hinf : S.inf' hS Prod.fst = c.1 := by
      obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_inf' hS Prod.fst
      have hdc : d = c := by_contra fun hne' ↦ (isFilePlacement_iff.mp hF).2 d
        (mem_rooksInLevel.mp (Finset.mem_filter.mp hd).1).1 c (mem_rooksInLevel.mp hleft.1).1
        hne' ((Finset.mem_filter.mp hd).2.trans hcol.symm)
      rw [hdeq, hdc]
    rw [leftmostRookInLevel, dite_eq_left_of_eq_true (eq_true hS)]
    exact congrArg some (Prod.ext hinf hcol.symm)

/-- Characterization of `rightmostRookInLevel` on any file placement. -/
theorem rightmostRookInLevel_eq_some_iff {m : ℕ} {B F : Finset (ℕ × ℕ)} (hF : IsFilePlacement B F)
    {l : ℕ} {c : ℕ × ℕ} :
    rightmostRookInLevel m F l = some c ↔ IsRightmostInLevel m F l c := by
  constructor
  · intro hopt; rw [rightmostRookInLevel] at hopt; split_ifs at hopt with hS
    · obtain rfl : c = (_, rightmostColInLevel m F l) := Option.some.inj hopt.symm
      let S := (rooksInLevel m F l).filter fun d ↦ d.2 = rightmostColInLevel m F l
      obtain ⟨c', hc', hc'_eq⟩ := Finset.exists_mem_eq_sup' (hS : S.Nonempty) Prod.fst
      have hc'mem := Finset.mem_filter.mp hc'
      have hcc' : (S.sup' hS Prod.fst, rightmostColInLevel m F l) = c' :=
        Prod.ext hc'_eq hc'mem.2.symm
      change IsRightmostInLevel m F l (S.sup' hS Prod.fst, rightmostColInLevel m F l); rw [hcc']
      refine ⟨hc'mem.1, fun d hd ↦ ?_⟩
      rw [hc'mem.2, rightmostColInLevel_def, dite_eq_left_of_eq_true (eq_true ⟨c', hc'mem.1⟩)]
      exact Finset.le_sup' Prod.snd hd
  · intro hright
    have hne : (rooksInLevel m F l).Nonempty := ⟨c, hright.1⟩
    have hcol : c.2 = rightmostColInLevel m F l := by
      rw [rightmostColInLevel_def, dite_eq_left_of_eq_true (eq_true hne)]
      exact le_antisymm (Finset.le_sup' Prod.snd hright.1) (Finset.sup'_le hne _ hright.2)
    let S := (rooksInLevel m F l).filter fun d ↦ d.2 = rightmostColInLevel m F l
    have hS : S.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hright.1, hcol⟩⟩
    have hsup : S.sup' hS Prod.fst = c.1 := by
      obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup' hS Prod.fst
      have hdc : d = c := by_contra fun hne' ↦ (isFilePlacement_iff.mp hF).2 d
        (mem_rooksInLevel.mp (Finset.mem_filter.mp hd).1).1 c (mem_rooksInLevel.mp hright.1).1
        hne' ((Finset.mem_filter.mp hd).2.trans hcol.symm)
      rw [hdeq, hdc]
    rw [rightmostRookInLevel, dite_eq_left_of_eq_true (eq_true hS)]
    exact congrArg some (Prod.ext hsup hcol.symm)

/-! ### Section 2: Level-Relative Movement Classes and Canonical Partition -/

/-- The class $\mathcal{P}_l(B, m, F_0)$ of file placements on $B$ having the same total rook
count, the same rooks outside level $l$, the leftmost rook of $F_0$ in level $l$ fixed, and the
same column set in level $l$ as $F_0$. -/
def levelMovementClass (B : Finset (ℕ × ℕ)) (m l : ℕ) (F₀ : Finset (ℕ × ℕ)) :
    Finset (Finset (ℕ × ℕ)) :=
  (filePlacements B).filter fun F ↦
    F.card = F₀.card ∧
    rooksOutsideLevel m F l = rooksOutsideLevel m F₀ l ∧
    (∀ c ∈ rooksInLevel m F₀ l, IsLeftmostInLevel m F₀ l c → c ∈ rooksInLevel m F l) ∧
    (rooksInLevel m F l).image Prod.snd = (rooksInLevel m F₀ l).image Prod.snd

/-- Definitional unfolding of `levelMovementClass`. -/
theorem levelMovementClass_def (B : Finset (ℕ × ℕ)) (m l : ℕ) (F₀ : Finset (ℕ × ℕ)) :
    levelMovementClass B m l F₀ =
      (filePlacements B).filter fun F ↦
        F.card = F₀.card ∧
        rooksOutsideLevel m F l = rooksOutsideLevel m F₀ l ∧
        (∀ c ∈ rooksInLevel m F₀ l, IsLeftmostInLevel m F₀ l c → c ∈ rooksInLevel m F l) ∧
        (rooksInLevel m F l).image Prod.snd = (rooksInLevel m F₀ l).image Prod.snd := rfl

@[simp, grind =]
theorem mem_levelMovementClass {B : Finset (ℕ × ℕ)} {m l : ℕ} {F₀ F : Finset (ℕ × ℕ)} :
    F ∈ levelMovementClass B m l F₀ ↔
      IsFilePlacement B F ∧
      F.card = F₀.card ∧
      rooksOutsideLevel m F l = rooksOutsideLevel m F₀ l ∧
      (∀ c, IsLeftmostInLevel m F₀ l c → c ∈ rooksInLevel m F l) ∧
      (rooksInLevel m F l).image Prod.snd = (rooksInLevel m F₀ l).image Prod.snd := by
  rw [levelMovementClass_def, Finset.mem_filter, mem_filePlacements]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun c hc ↦ h.2.2.2.1 c hc.1 hc, h.2.2.2.2⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun c _ hc ↦ h.2.2.2.1 c hc, h.2.2.2.2⟩⟩

/-- Any placement in `levelMovementClass B m l F₀` preserves the leftmost rook predicate in
level $l$ and the columns of all remaining rooks in level $l$. -/
theorem mem_levelMovementClass_iff_leftmost_and_other_cols {B : Finset (ℕ × ℕ)} {m l : ℕ}
    {F₀ F : Finset (ℕ × ℕ)} (hF₀ : IsFilePlacement B F₀) :
    F ∈ levelMovementClass B m l F₀ ↔
      IsFilePlacement B F ∧
      F.card = F₀.card ∧
      rooksOutsideLevel m F l = rooksOutsideLevel m F₀ l ∧
      (∀ c, IsLeftmostInLevel m F l c ↔ IsLeftmostInLevel m F₀ l c) ∧
      (∀ c₀, IsLeftmostInLevel m F₀ l c₀ →
        ((rooksInLevel m F l).erase c₀).image Prod.snd =
          ((rooksInLevel m F₀ l).erase c₀).image Prod.snd) := by
  constructor
  · intro hF
    obtain ⟨hfile, hcard, hout, hleft, himg⟩ := mem_levelMovementClass.mp hF
    have hleft_iff : ∀ c, IsLeftmostInLevel m F l c ↔ IsLeftmostInLevel m F₀ l c := fun c ↦ by
      constructor
      · intro hc
        by_cases hne : (rooksInLevel m F₀ l).Nonempty
        · have hl1 : 1 ≤ levelCount m F₀ l := by
            rw [← card_rooksInLevel]; exact Finset.card_pos.mpr hne
          obtain ⟨c₀, hc₀, _⟩ := existsUnique_isLeftmostInLevel hF₀ hl1
          have hc₀F : IsLeftmostInLevel m F l c₀ := ⟨hleft c₀ hc₀, fun d hd ↦ by
            obtain ⟨d₀, hd₀, heq⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem _ hd)
            exact heq ▸ hc₀.2 d₀ hd₀⟩
          exact (hc.unique hfile hc₀F) ▸ hc₀
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hmem := himg ▸ Finset.mem_image_of_mem Prod.snd hc.1
          rw [hne, Finset.image_empty] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
      · intro hc
        refine ⟨hleft c hc, fun d hd ↦ ?_⟩
        obtain ⟨d₀, hd₀, heq⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem _ hd)
        exact heq ▸ hc.2 d₀ hd₀
    refine ⟨hfile, hcard, hout, hleft_iff, fun c₀ hc₀ ↦ ?_⟩
    have img_erase_eq : ∀ {G : Finset (ℕ × ℕ)}, IsFilePlacement B G → c₀ ∈ rooksInLevel m G l →
        ((rooksInLevel m G l).erase c₀).image Prod.snd =
          ((rooksInLevel m G l).image Prod.snd).erase c₀.2 := fun hG hc₀G ↦ by
      ext col; simp only [Finset.mem_image, Finset.mem_erase]
      exact ⟨by rintro ⟨d, ⟨hdne, hd⟩, rfl⟩; exact ⟨fun heq ↦ hdne (by_contra fun hne_dc ↦
        (isFilePlacement_iff.mp hG).2 d (mem_rooksInLevel.mp hd).1
          c₀ (mem_rooksInLevel.mp hc₀G).1 hne_dc heq), d, hd, rfl⟩,
        by rintro ⟨hcol, d, hd, rfl⟩; exact ⟨d, ⟨fun heq ↦ hcol (congrArg Prod.snd heq), hd⟩, rfl⟩⟩
    rw [img_erase_eq hfile (hleft c₀ hc₀), img_erase_eq hF₀ hc₀.1, himg]
  · rintro ⟨hfile, hcard, hout, hleft_iff, herase⟩
    refine mem_levelMovementClass.mpr ⟨hfile, hcard, hout, fun c hc ↦ ((hleft_iff c).mpr hc).1, ?_⟩
    by_cases hne : (rooksInLevel m F₀ l).Nonempty
    · have hl1 : 1 ≤ levelCount m F₀ l := by
        rw [← card_rooksInLevel]; exact Finset.card_pos.mpr hne
      obtain ⟨c₀, hc₀, _⟩ := existsUnique_isLeftmostInLevel hF₀ hl1
      rw [← Finset.insert_erase ((hleft_iff c₀).mpr hc₀).1, ← Finset.insert_erase hc₀.1,
        Finset.image_insert, Finset.image_insert, herase c₀ hc₀]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard_in : (rooksInLevel m F l).card = (rooksInLevel m F₀ l).card := by
        have h1 := card_rooksInLevel_add_card_rooksOutsideLevel m F l
        have h2 := card_rooksInLevel_add_card_rooksOutsideLevel m F₀ l
        rw [hout] at h1; omega
      rw [hne, Finset.card_empty, Finset.card_eq_zero] at hcard_in; rw [hne, hcard_in]

/-- Reflexivity of `levelMovementClass` for any file placement on $B$. -/
theorem self_mem_levelMovementClass {B : Finset (ℕ × ℕ)} {m l : ℕ} {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : IsFilePlacement B F₀) : F₀ ∈ levelMovementClass B m l F₀ :=
  mem_levelMovementClass.mpr ⟨hF₀, rfl, rfl, fun _ hc ↦ hc.1, rfl⟩

/-- Every placement in `levelMovementClass B m l F₀` has the exact same `levelCount` at every
level $l'$ as $F_0$. -/
theorem levelCount_eq_of_mem_levelMovementClass {B : Finset (ℕ × ℕ)} {m l : ℕ}
    {F₀ F : Finset (ℕ × ℕ)} (hF : F ∈ levelMovementClass B m l F₀) (l' : ℕ) :
    levelCount m F l' = levelCount m F₀ l' := by
  obtain ⟨_, hcard, hout, _, _⟩ := mem_levelMovementClass.mp hF
  by_cases hl : l' = l
  · subst hl
    have h1 := card_rooksInLevel_add_card_rooksOutsideLevel m F l'
    have h2 := card_rooksInLevel_add_card_rooksOutsideLevel m F₀ l'
    rw [card_rooksInLevel] at h1; rw [card_rooksInLevel] at h2; rw [hout] at h1; omega
  · have heq : F.filter (fun c ↦ cellLevel m c = l') =
        F₀.filter (fun c ↦ cellLevel m c = l') := by
      ext c; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hcF, hcl⟩ ↦ ⟨(mem_rooksOutsideLevel.mp <|
        hout ▸ mem_rooksOutsideLevel.mpr ⟨hcF, hcl ▸ hl⟩).1, hcl⟩,
        fun ⟨hcF₀, hcl⟩ ↦ ⟨(mem_rooksOutsideLevel.mp <|
          hout.symm ▸ mem_rooksOutsideLevel.mpr ⟨hcF₀, hcl ▸ hl⟩).1, hcl⟩⟩
    rw [levelCount_def, levelCount_def, heq]

/-- Every placement in `levelMovementClass B m l F₀` shares `chosenLevel` with $F_0$. -/
theorem chosenLevel_eq_of_mem_levelMovementClass {B : Finset (ℕ × ℕ)} {m l : ℕ}
    {F₀ F : Finset (ℕ × ℕ)} (hF : F ∈ levelMovementClass B m l F₀) :
    chosenLevel m F = chosenLevel m F₀ :=
  chosenLevel_eq_of_forall_levelCount_eq (levelCount_eq_of_mem_levelMovementClass hF)

/-- Symmetry of membership in `levelMovementClass`. -/
theorem mem_levelMovementClass_symm {B : Finset (ℕ × ℕ)} {m l : ℕ} {F₀ F : Finset (ℕ × ℕ)}
    (hF₀ : IsFilePlacement B F₀) (hF : F ∈ levelMovementClass B m l F₀) :
    F₀ ∈ levelMovementClass B m l F := by
  obtain ⟨_, hcard, hout, hleft_iff, _⟩ :=
    (mem_levelMovementClass_iff_leftmost_and_other_cols hF₀).mp hF
  obtain ⟨_, _, _, _, himg⟩ := mem_levelMovementClass.mp hF
  exact mem_levelMovementClass.mpr
    ⟨hF₀, hcard.symm, hout.symm, fun c hc ↦ ((hleft_iff c).mp hc).1, himg.symm⟩

/-- Transitivity of membership in `levelMovementClass`. -/
theorem mem_levelMovementClass_trans {B : Finset (ℕ × ℕ)} {m l : ℕ} {F₁ F₂ F₃ : Finset (ℕ × ℕ)}
    (hF₁ : IsFilePlacement B F₁) (h₁₂ : F₂ ∈ levelMovementClass B m l F₁)
    (h₂₃ : F₃ ∈ levelMovementClass B m l F₂) : F₃ ∈ levelMovementClass B m l F₁ := by
  obtain ⟨_, hcard₁₂, hout₁₂, hleft₁₂, _⟩ :=
    (mem_levelMovementClass_iff_leftmost_and_other_cols hF₁).mp h₁₂
  obtain ⟨_, _, _, _, himg₁₂⟩ := mem_levelMovementClass.mp h₁₂
  obtain ⟨hfile₃, hcard₂₃, hout₂₃, hleft₂₃, himg₂₃⟩ := mem_levelMovementClass.mp h₂₃
  exact mem_levelMovementClass.mpr
    ⟨hfile₃, hcard₂₃.trans hcard₁₂, hout₂₃.trans hout₁₂,
      fun c hc ↦ hleft₂₃ c ((hleft₁₂ c).mpr hc), himg₂₃.trans himg₁₂⟩

/-- Congruence of `levelMovementClass` classes under membership. -/
theorem levelMovementClass_eq_of_mem {B : Finset (ℕ × ℕ)} {m l : ℕ} {F₀ F : Finset (ℕ × ℕ)}
    (hF₀ : IsFilePlacement B F₀) (hF : F ∈ levelMovementClass B m l F₀) :
    levelMovementClass B m l F = levelMovementClass B m l F₀ := by
  have hfile := (mem_levelMovementClass.mp hF).1
  ext G
  exact ⟨fun hG ↦ mem_levelMovementClass_trans hF₀ hF hG,
    fun hG ↦ mem_levelMovementClass_trans hfile (mem_levelMovementClass_symm hF₀ hF) hG⟩

/-- A placement in `levelMovementClass B m l F₀` when $l$ has at least two rooks in $F_0$ is not
an $m$-level rook placement. -/
theorem mem_nonMLevelFilePlacements_of_mem_levelMovementClass {B : Finset (ℕ × ℕ)} {m l : ℕ}
    {F₀ F : Finset (ℕ × ℕ)} (hl : 2 ≤ levelCount m F₀ l)
    (hF : F ∈ levelMovementClass B m l F₀) : F ∈ nonMLevelFilePlacements B m := by
  have hfile := (mem_levelMovementClass.mp hF).1
  rw [mem_nonMLevelFilePlacements]
  refine ⟨hfile, (multiRookLevels_nonempty_iff hfile).mp ⟨l, mem_multiRookLevels.mpr ?_⟩⟩
  rwa [levelCount_eq_of_mem_levelMovementClass hF l]

/-- The canonical partition class $\mathcal{P}(F_0) = \mathcal{P}_{l(F_0)}(B, m, F_0)$ of $F_0$
obtained by fixing all rooks outside `chosenLevel m F₀` and the leftmost rook in
`chosenLevel m F₀`, while allowing the remaining rooks in `chosenLevel m F₀` to move arbitrarily
within their columns inside level `chosenLevel m F₀`. -/
def partitionClass (B : Finset (ℕ × ℕ)) (m : ℕ) (F₀ : Finset (ℕ × ℕ)) :
    Finset (Finset (ℕ × ℕ)) :=
  levelMovementClass B m (chosenLevel m F₀) F₀

/-- Definitional unfolding of `partitionClass`. -/
theorem partitionClass_def (B : Finset (ℕ × ℕ)) (m : ℕ) (F₀ : Finset (ℕ × ℕ)) :
    partitionClass B m F₀ = levelMovementClass B m (chosenLevel m F₀) F₀ := rfl

/-- Every non-$m$-level file placement belongs to its own partition class. -/
theorem self_mem_partitionClass {B : Finset (ℕ × ℕ)} {m : ℕ} {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : F₀ ∈ nonMLevelFilePlacements B m) : F₀ ∈ partitionClass B m F₀ :=
  self_mem_levelMovementClass (mem_nonMLevelFilePlacements.mp hF₀).1

/-- Every partition class of $F_0 \in \mathcal{F}'(B, m)$ is contained in $\mathcal{F}'(B, m)$. -/
theorem partitionClass_subset_nonMLevelFilePlacements {B : Finset (ℕ × ℕ)} {m : ℕ}
    {F₀ : Finset (ℕ × ℕ)} (hF₀ : F₀ ∈ nonMLevelFilePlacements B m) :
    partitionClass B m F₀ ⊆ nonMLevelFilePlacements B m := fun _ hF ↦
  mem_nonMLevelFilePlacements_of_mem_levelMovementClass
    (two_le_levelCount_chosenLevel (multiRookLevels_nonempty_of_mem_nonMLevel hF₀)) hF

/-- Every partition class of $F_0 \in \mathcal{F}'_k(B, m)$ is contained in
$\mathcal{F}'_k(B, m)$. -/
theorem partitionClass_subset_nonMLevelKFilePlacements {B : Finset (ℕ × ℕ)} {m k : ℕ}
    {F₀ : Finset (ℕ × ℕ)} (hF₀ : F₀ ∈ nonMLevelKFilePlacements B m k) :
    partitionClass B m F₀ ⊆ nonMLevelKFilePlacements B m k := fun F hF ↦ by
  rw [nonMLevelKFilePlacements_eq_filter_card] at hF₀ ⊢
  rw [Finset.mem_filter] at hF₀ ⊢
  refine ⟨partitionClass_subset_nonMLevelFilePlacements hF₀.1 hF, ?_⟩
  exact ((mem_levelMovementClass.mp hF).2.1).trans hF₀.2

/-- Any two elements in the same partition class determine the same partition class. -/
theorem partitionClass_eq_of_mem {B : Finset (ℕ × ℕ)} {m : ℕ} {F₀ F : Finset (ℕ × ℕ)}
    (hF₀ : F₀ ∈ nonMLevelFilePlacements B m) (hF : F ∈ partitionClass B m F₀) :
    partitionClass B m F = partitionClass B m F₀ := by
  have hfile₀ := (mem_nonMLevelFilePlacements.mp hF₀).1
  rw [partitionClass_def, partitionClass_def]
  rw [chosenLevel_eq_of_mem_levelMovementClass hF]
  exact levelMovementClass_eq_of_mem hfile₀ hF

/-- Distinct partition classes of elements of `nonMLevelFilePlacements B m` are disjoint. -/
theorem disjoint_partitionClass_of_ne {B : Finset (ℕ × ℕ)} {m : ℕ} {F₁ F₂ : Finset (ℕ × ℕ)}
    (hF₁ : F₁ ∈ nonMLevelFilePlacements B m) (hF₂ : F₂ ∈ nonMLevelFilePlacements B m)
    (hne : partitionClass B m F₁ ≠ partitionClass B m F₂) :
    Disjoint (partitionClass B m F₁) (partitionClass B m F₂) := by
  rw [Finset.disjoint_left]
  intro F h1 h2
  exact hne ((partitionClass_eq_of_mem hF₁ h1).symm.trans (partitionClass_eq_of_mem hF₂ h2))

/-- The image `(nonMLevelFilePlacements B m).image (partitionClass B m)` is a pairwise disjoint
family of blocks covering `nonMLevelFilePlacements B m`. -/
theorem pairwiseDisjoint_partitionClasses (B : Finset (ℕ × ℕ)) (m : ℕ) :
    ((nonMLevelFilePlacements B m).image (partitionClass B m) :
        Set (Finset (Finset (ℕ × ℕ)))).PairwiseDisjoint id := by
  intro P₁ hP₁ P₂ hP₂ hne
  obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₁)
  obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₂)
  exact disjoint_partitionClass_of_ne hF₁ hF₂ hne

/-- The union of the partition classes across `nonMLevelFilePlacements B m` equals
`nonMLevelFilePlacements B m`. -/
theorem biUnion_partitionClasses_eq (B : Finset (ℕ × ℕ)) (m : ℕ) :
    ((nonMLevelFilePlacements B m).image (partitionClass B m)).biUnion id =
      nonMLevelFilePlacements B m := by
  ext F
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨F₀, hF₀, rfl⟩, hF⟩
    exact partitionClass_subset_nonMLevelFilePlacements hF₀ hF
  · intro hF
    exact ⟨partitionClass B m F, ⟨F, hF, rfl⟩, self_mem_partitionClass hF⟩

/-- The union of the partition classes across `nonMLevelKFilePlacements B m k` equals
`nonMLevelKFilePlacements B m k`. -/
theorem biUnion_kPartitionClasses_eq (B : Finset (ℕ × ℕ)) (m k : ℕ) :
    ((nonMLevelKFilePlacements B m k).image (partitionClass B m)).biUnion id =
      nonMLevelKFilePlacements B m k := by
  ext F
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨F₀, hF₀, rfl⟩, hF⟩
    exact partitionClass_subset_nonMLevelKFilePlacements hF₀ hF
  · intro hF
    have hF' : F ∈ nonMLevelFilePlacements B m := by
      rw [nonMLevelKFilePlacements_eq_filter_card, Finset.mem_filter] at hF
      exact hF.1
    exact ⟨partitionClass B m F, ⟨F, hF, rfl⟩, self_mem_partitionClass hF'⟩

/-- Sum decomposition of any additive map over `nonMLevelFilePlacements B m` into sums over its
distinct partition classes. -/
theorem sum_nonMLevelFilePlacements_eq_sum_partitionClasses {α : Type*} [AddCommMonoid α]
    (B : Finset (ℕ × ℕ)) (m : ℕ) (f : Finset (ℕ × ℕ) → α) :
    ∑ F ∈ nonMLevelFilePlacements B m, f F =
      ∑ P ∈ (nonMLevelFilePlacements B m).image (partitionClass B m), ∑ F ∈ P, f F := by
  conv_lhs => rw [← biUnion_partitionClasses_eq B m]
  exact Finset.sum_biUnion (fun P₁ hP₁ P₂ hP₂ hne ↦
    pairwiseDisjoint_partitionClasses B m hP₁ hP₂ hne)

/-- Sum decomposition of any additive map over `nonMLevelKFilePlacements B m k` into sums over its
distinct partition classes. -/
theorem sum_nonMLevelKFilePlacements_eq_sum_partitionClasses {α : Type*} [AddCommMonoid α]
    (B : Finset (ℕ × ℕ)) (m k : ℕ) (f : Finset (ℕ × ℕ) → α) :
    ∑ F ∈ nonMLevelKFilePlacements B m k, f F =
      ∑ P ∈ (nonMLevelKFilePlacements B m k).image (partitionClass B m), ∑ F ∈ P, f F := by
  conv_lhs => rw [← biUnion_kPartitionClasses_eq B m k]
  refine Finset.sum_biUnion (fun P₁ hP₁ P₂ hP₂ hne ↦ ?_)
  obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₁)
  obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP₂)
  rw [nonMLevelKFilePlacements_eq_filter_card] at hF₁ hF₂
  exact disjoint_partitionClass_of_ne (Finset.mem_filter.mp hF₁).1
    (Finset.mem_filter.mp hF₂).1 hne

/-! ### Section 3: Cardinality of $\mathcal{P}_l$ and $\mathcal{P}(F_0)$ on Singleton Boards -/

/-- The finite set of columns of the non-leftmost rooks of $F_0$ in $m$-level $l$. -/
def nonLeftmostLevelCols (m l : ℕ) (F₀ : Finset (ℕ × ℕ)) : Finset ℕ :=
  ((rooksInLevel m F₀ l).image Prod.snd).erase (leftmostColInLevel m F₀ l)

/-- Definitional unfolding of `nonLeftmostLevelCols`. -/
theorem nonLeftmostLevelCols_def (m l : ℕ) (F₀ : Finset (ℕ × ℕ)) :
    nonLeftmostLevelCols m l F₀ =
      ((rooksInLevel m F₀ l).image Prod.snd).erase (leftmostColInLevel m F₀ l) := rfl

/-- Cardinality of `nonLeftmostLevelCols m l F₀` equals `levelCount m F₀ l - 1` for any file
placement $F_0$ with at least one rook in level $l$. -/
theorem card_nonLeftmostLevelCols {B : Finset (ℕ × ℕ)} {m l : ℕ} {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : IsFilePlacement B F₀) (hl : 1 ≤ levelCount m F₀ l) :
    (nonLeftmostLevelCols m l F₀).card = levelCount m F₀ l - 1 := by
  have hne : (rooksInLevel m F₀ l).Nonempty := Finset.card_pos.mp (by rwa [card_rooksInLevel])
  obtain ⟨c₀, hc₀, _⟩ := existsUnique_isLeftmostInLevel hF₀ hl
  have hcol : c₀.2 = leftmostColInLevel m F₀ l := by
    rw [leftmostColInLevel_def]; split_ifs
    exact le_antisymm (Finset.le_inf' hne _ fun d hd ↦ hc₀.2 d hd) (Finset.inf'_le Prod.snd hc₀.1)
  have hmem : leftmostColInLevel m F₀ l ∈ (rooksInLevel m F₀ l).image Prod.snd :=
    hcol ▸ Finset.mem_image_of_mem _ hc₀.1
  have hinj : Set.InjOn Prod.snd ((rooksInLevel m F₀ l : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    fun a ha b hb heq ↦ by_contra fun hne' ↦
      (isFilePlacement_iff.mp hF₀).2 a (mem_rooksInLevel.mp ha).1
        b (mem_rooksInLevel.mp hb).1 hne' heq
  rw [nonLeftmostLevelCols_def, Finset.card_erase_of_mem hmem, Finset.card_image_of_injOn hinj,
    card_rooksInLevel]

private theorem exists_cell_col_lt_of_mem_nonLeftmostLevelCols {N m l : ℕ} {B : FerrersBoard N}
    {F₀ : Finset (ℕ × ℕ)} (hF₀ : IsFilePlacement B.cells F₀)
    {c₀ : ℕ × ℕ} (hc₀ : IsLeftmostInLevel m F₀ l c₀) {col : ℕ}
    (hcol : col ∈ nonLeftmostLevelCols m l F₀) :
    c₀.2 < col ∧ col < N := by
  have hne : (rooksInLevel m F₀ l).Nonempty := ⟨c₀, hc₀.1⟩
  have hc₀_col : c₀.2 = leftmostColInLevel m F₀ l := by
    rw [leftmostColInLevel_def]; split_ifs
    exact le_antisymm (Finset.le_inf' hne _ fun d hd ↦ hc₀.2 d hd) (Finset.inf'_le Prod.snd hc₀.1)
  rw [nonLeftmostLevelCols_def, Finset.mem_erase, Finset.mem_image] at hcol
  obtain ⟨hne_col, d, hd, rfl⟩ := hcol
  have hd_le : c₀.2 ≤ d.2 := hc₀.2 d hd
  have hc₀_lt : c₀.2 < d.2 := lt_of_le_of_ne hd_le (fun heq ↦ hne_col (heq.symm.trans hc₀_col))
  have hd_N : d.2 < N :=
    ((B.mem_cells).mp ((isFilePlacement_iff.mp hF₀).1 (mem_rooksInLevel.mp hd).1)).1
  exact ⟨hc₀_lt, hd_N⟩

private theorem col_notMem_rooksOutsideLevel_of_mem_image {B : Finset (ℕ × ℕ)} {m l : ℕ}
    {F₀ : Finset (ℕ × ℕ)} (hF₀ : IsFilePlacement B F₀) {c d : ℕ × ℕ}
    (hc : c ∈ rooksInLevel m F₀ l) (hd : d ∈ rooksOutsideLevel m F₀ l) : c.2 ≠ d.2 := by
  intro heq
  have hc_F := (mem_rooksInLevel.mp hc).1
  have hd_F := (mem_rooksOutsideLevel.mp hd).1
  have hc_l := (mem_rooksInLevel.mp hc).2
  have hd_l := (mem_rooksOutsideLevel.mp hd).2
  have hne : c ≠ d := fun hcd ↦ hd_l (hcd ▸ hc_l)
  exact (isFilePlacement_iff.mp hF₀).2 c hc_F d hd_F hne heq

/-- Explicit bijection between `levelMovementClass B.cells m l F₀` and the function space
`nonLeftmostLevelCols m l F₀ → Fin m` on any singleton board $B$ with $m \ge 1$. -/
noncomputable def levelMovementClassEquivFun {N m l : ℕ} {B : FerrersBoard N}
    (hB : B.IsSingletonBoard m) (hm : 1 ≤ m) {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : IsFilePlacement B.cells F₀) (hl : 1 ≤ levelCount m F₀ l) :
    { F // F ∈ levelMovementClass B.cells m l F₀ } ≃ (nonLeftmostLevelCols m l F₀ → Fin m) := by
  classical
  let hne : (rooksInLevel m F₀ l).Nonempty := Finset.card_pos.mp (by rwa [card_rooksInLevel])
  let c₀ := Classical.choose (existsUnique_isLeftmostInLevel hF₀ hl)
  have hc₀ : IsLeftmostInLevel m F₀ l c₀ :=
    (Classical.choose_spec (existsUnique_isLeftmostInLevel hF₀ hl)).1
  have hc₀_col : c₀.2 = leftmostColInLevel m F₀ l := by
    rw [leftmostColInLevel_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact le_antisymm (Finset.le_inf' hne _ fun d hd ↦ hc₀.2 d hd) (Finset.inf'_le Prod.snd hc₀.1)
  have hc₀_B : c₀ ∈ B.cells := (isFilePlacement_iff.mp hF₀).1 (mem_rooksInLevel.mp hc₀.1).1
  have hc₀_l : cellLevel m c₀ = l := (mem_rooksInLevel.mp hc₀.1).2
  let toFun : { F // F ∈ levelMovementClass B.cells m l F₀ } →
      (nonLeftmostLevelCols m l F₀ → Fin m) := fun ⟨F, hF⟩ ⟨col, hcol⟩ ↦
    have hmem_img : col ∈ (rooksInLevel m F l).image Prod.snd :=
      (mem_levelMovementClass.mp hF).2.2.2.2 ▸ (Finset.mem_erase.mp hcol).2
    let d := Classical.choose (Finset.mem_image.mp hmem_img)
    have hd : d ∈ rooksInLevel m F l ∧ d.2 = col :=
      Classical.choose_spec (Finset.mem_image.mp hmem_img)
    have hlt : d.1 - l * m < m := by
      have hlev := (cellLevel_eq_iff hm).mp (mem_rooksInLevel.mp hd.1).2
      rw [Nat.succ_mul] at hlev; omega
    ⟨d.1 - l * m, hlt⟩
  let invFun : (nonLeftmostLevelCols m l F₀ → Fin m) →
      { F // F ∈ levelMovementClass B.cells m l F₀ } := fun g ↦
    let S_cols := (nonLeftmostLevelCols m l F₀).attach.image fun x ↦ (l * m + (g x).1, x.1)
    let F := rooksOutsideLevel m F₀ l ∪ insert c₀ S_cols
    ⟨F, by
      have hS_B : ∀ c ∈ S_cols, c ∈ B.cells ∧ cellLevel m c = l := fun c hc ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hx_lt, hx_N⟩ := exists_cell_col_lt_of_mem_nonLeftmostLevelCols hF₀ hc₀ x.2
        refine ⟨B.mem_cells_level_of_lt_col_of_isSingletonBoard hB hm hc₀_B hc₀_l hx_lt hx_N
          (g x).isLt, (cellLevel_eq_iff hm).mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left (g x).isLt _
      have hc_col : ∀ c ∈ insert c₀ S_cols, c.2 ∈ (rooksInLevel m F₀ l).image Prod.snd :=
        fun c hc ↦ by
          rcases Finset.mem_insert.mp hc with rfl | hc_S
          · exact Finset.mem_image_of_mem _ hc₀.1
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc_S; exact (Finset.mem_erase.mp x.2).2
      have hc_col_inj : ∀ c₁ ∈ insert c₀ S_cols, ∀ c₂ ∈ insert c₀ S_cols,
          c₁ ≠ c₂ → c₁.2 ≠ c₂.2 := fun c₁ hc₁ c₂ hc₂ hne_c heq ↦ by
        rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | h2
        · exact hne_c rfl
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2
          exact (Finset.mem_erase.mp x.2).1 (heq.symm.trans hc₀_col)
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          exact (Finset.mem_erase.mp x.2).1 (heq.trans hc₀_col)
        · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h2
          obtain rfl : x₁ = x₂ := Subtype.ext heq; exact hne_c rfl
      have hfile : IsFilePlacement B.cells F := by
        rw [isFilePlacement_iff]
        refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne_c heq ↦ ?_⟩
        · rcases Finset.mem_union.mp hc with h1 | h1
          · exact (isFilePlacement_iff.mp hF₀).1 (mem_rooksOutsideLevel.mp h1).1
          · rcases Finset.mem_insert.mp h1 with rfl | h2 <;> [exact hc₀_B; exact (hS_B c h2).1]
        · rcases Finset.mem_union.mp hc₁ with h1 | h1 <;>
            rcases Finset.mem_union.mp hc₂ with h2 | h2
          · exact (isFilePlacement_iff.mp hF₀).2 c₁ (mem_rooksOutsideLevel.mp h1).1
              c₂ (mem_rooksOutsideLevel.mp h2).1 hne_c heq
          · obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp (hc_col c₂ h2)
            exact col_notMem_rooksOutsideLevel_of_mem_image hF₀ hd h1 (hdeq.trans heq.symm)
          · obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp (hc_col c₁ h1)
            exact col_notMem_rooksOutsideLevel_of_mem_image hF₀ hd h2 (hdeq.trans heq)
          · exact hc_col_inj c₁ h1 c₂ h2 hne_c heq
      have hout : rooksOutsideLevel m F l = rooksOutsideLevel m F₀ l := by
        ext c; rw [mem_rooksOutsideLevel]; dsimp only [F]; rw [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro ⟨h1 | (rfl | h1), hlev⟩ <;> [exact h1; exact False.elim (hlev hc₀_l);
          exact False.elim (hlev (hS_B c h1).2)],
          fun hc ↦ ⟨Or.inl hc, (mem_rooksOutsideLevel.mp hc).2⟩⟩
      have hin : rooksInLevel m F l = insert c₀ S_cols := by
        ext c; rw [mem_rooksInLevel]; dsimp only [F]; rw [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro ⟨h1 | (rfl | h1), hlev⟩ <;>
          [exact False.elim ((mem_rooksOutsideLevel.mp h1).2 hlev); exact Or.inl rfl;
            exact Or.inr h1],
          by rintro (rfl | h1) <;> [exact ⟨Or.inr (Or.inl rfl), hc₀_l⟩;
          exact ⟨Or.inr (Or.inr h1), (hS_B c h1).2⟩]⟩
      have hc₀_notMem : c₀ ∉ S_cols := fun hc ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
        exact (Finset.mem_erase.mp x.2).1 ((congrArg Prod.snd hx).trans hc₀_col)
      have himg : (rooksInLevel m F l).image Prod.snd = (rooksInLevel m F₀ l).image Prod.snd := by
        rw [hin, Finset.image_insert]
        have hS_img : S_cols.image Prod.snd = nonLeftmostLevelCols m l F₀ := by
          ext col; simp only [S_cols, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun ⟨_, ⟨x, hx, heq⟩, hsnd⟩ ↦ (congrArg Prod.snd heq ▸ hsnd) ▸ hx,
            fun h ↦ ⟨_, ⟨col, h, rfl⟩, rfl⟩⟩
        rw [hS_img, nonLeftmostLevelCols_def, ← hc₀_col,
          Finset.insert_erase (Finset.mem_image_of_mem _ hc₀.1)]
      have hcard : F.card = F₀.card := by
        have hdisj : Disjoint (rooksOutsideLevel m F₀ l) (insert c₀ S_cols) := by
          rw [Finset.disjoint_left]; intro c hc_out hc_in
          rcases Finset.mem_insert.mp hc_in with rfl | hc_S
          · exact (mem_rooksOutsideLevel.mp hc_out).2 hc₀_l
          · exact (mem_rooksOutsideLevel.mp hc_out).2 (hS_B c hc_S).2
        have hS_card : S_cols.card = (nonLeftmostLevelCols m l F₀).card := by
          rw [Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (Prod.mk.inj h).2),
            Finset.card_attach]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hc₀_notMem, hS_card,
          card_nonLeftmostLevelCols hF₀ hl]
        have htot := card_rooksInLevel_add_card_rooksOutsideLevel m F₀ l
        rw [card_rooksInLevel] at htot; omega
      refine mem_levelMovementClass.mpr ⟨hfile, hcard, hout, fun c hc ↦ ?_, himg⟩
      rw [hc.unique hF₀ hc₀, hin]; exact Finset.mem_insert_self _ _⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨F, hF⟩; ext c; simp only [invFun]
    obtain ⟨hfile, _, hout, hleft, himg⟩ := mem_levelMovementClass.mp hF
    rw [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hc_out | rfl | hc_S)
      · rw [← hout] at hc_out; exact (mem_rooksOutsideLevel.mp hc_out).1
      · exact (mem_rooksInLevel.mp (hleft c₀ hc₀)).1
      · obtain ⟨⟨col, hcol⟩, _, rfl⟩ := Finset.mem_image.mp hc_S
        have hmem_img : col ∈ (rooksInLevel m F l).image Prod.snd :=
          himg ▸ (Finset.mem_erase.mp hcol).2
        let d := Classical.choose (Finset.mem_image.mp hmem_img)
        have hd := Classical.choose_spec (Finset.mem_image.mp hmem_img)
        have hd_lo : l * m ≤ d.1 := ((cellLevel_eq_iff hm).mp (mem_rooksInLevel.mp hd.1).2).1
        have hmk : (l * m + (toFun ⟨F, hF⟩ ⟨col, hcol⟩).1, col) = d :=
          Prod.ext (by change l * m + (d.1 - l * m) = d.1; omega) hd.2.symm
        exact hmk ▸ (mem_rooksInLevel.mp hd.1).1
    · intro hcF
      by_cases hlev : cellLevel m c = l
      · right; by_cases heq : c = c₀
        · exact Or.inl heq
        · right
          have hc₀_F := (mem_rooksInLevel.mp (hleft c₀ hc₀)).1
          have hc_col : c.2 ∈ nonLeftmostLevelCols m l F₀ := by
            rw [nonLeftmostLevelCols_def, Finset.mem_erase, ← himg, ← hc₀_col]
            exact ⟨fun hcol ↦ heq (by_contra fun hne ↦ (isFilePlacement_iff.mp hfile).2 c hcF
              c₀ hc₀_F hne hcol), Finset.mem_image_of_mem _ (mem_rooksInLevel.mpr ⟨hcF, hlev⟩)⟩
          refine Finset.mem_image.mpr ⟨⟨c.2, hc_col⟩, Finset.mem_attach _ _, ?_⟩
          have hmem_img : c.2 ∈ (rooksInLevel m F l).image Prod.snd :=
            himg ▸ (Finset.mem_erase.mp hc_col).2
          let d := Classical.choose (Finset.mem_image.mp hmem_img)
          have hd := Classical.choose_spec (Finset.mem_image.mp hmem_img)
          have hcd : d = c := by_contra fun hne ↦
            (isFilePlacement_iff.mp hfile).2 d (mem_rooksInLevel.mp hd.1).1 c hcF hne hd.2
          have hc_lo : l * m ≤ c.1 := ((cellLevel_eq_iff hm).mp hlev).1
          exact Prod.ext (by change l * m + (d.1 - l * m) = c.1; rw [hcd]; omega) rfl
      · exact Or.inl (hout ▸ mem_rooksOutsideLevel.mpr ⟨hcF, hlev⟩)
  · intro g; ext ⟨col, hcol⟩; simp only [toFun, invFun]
    have hmem_img : col ∈ (rooksInLevel m (invFun g).1 l).image Prod.snd :=
      (mem_levelMovementClass.mp (invFun g).2).2.2.2.2 ▸ (Finset.mem_erase.mp hcol).2
    let d := Classical.choose (Finset.mem_image.mp hmem_img)
    have hd := Classical.choose_spec (Finset.mem_image.mp hmem_img)
    let c := (l * m + (g ⟨col, hcol⟩).1, col)
    have hc_mem : c ∈ (invFun g).1 := Finset.mem_union_right _ <| Finset.mem_insert_of_mem <|
      Finset.mem_image.mpr ⟨⟨col, hcol⟩, Finset.mem_attach _ _, rfl⟩
    have hdc : d = c := by_contra fun hne ↦ (isFilePlacement_iff.mp
      (mem_levelMovementClass.mp (invFun g).2).1).2 d (mem_rooksInLevel.mp hd.1).1 c hc_mem
      hne hd.2
    change d.1 - l * m = (g ⟨col, hcol⟩).1; rw [hdc]; change (l * m + (g ⟨col, hcol⟩).1) - l * m = _
    omega

/-- Cardinality of `levelMovementClass B.cells m l F₀` on a singleton board $B$ with $m \ge 1$
and at least one rook of $F_0$ in level $l$. -/
theorem card_levelMovementClass {N m l : ℕ} {B : FerrersBoard N} (hB : B.IsSingletonBoard m)
    (hm : 1 ≤ m) {F₀ : Finset (ℕ × ℕ)} (hF₀ : IsFilePlacement B.cells F₀)
    (hl : 1 ≤ levelCount m F₀ l) :
    (levelMovementClass B.cells m l F₀).card = m ^ (levelCount m F₀ l - 1) := by
  have heq := Fintype.card_congr (levelMovementClassEquivFun hB hm hF₀ hl)
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_nonLeftmostLevelCols hF₀ hl] at heq
  exact heq

/-- Cardinality of the partition class $\mathcal{P}(F_0)$ on a singleton board $B$ with $m \ge 1$
equals $m^{c - 1}$, where $c$ is the number of rooks in `chosenLevel m F₀`. -/
theorem card_partitionClass {N m : ℕ} {B : FerrersBoard N} (hB : B.IsSingletonBoard m)
    (hm : 1 ≤ m) {F₀ : Finset (ℕ × ℕ)} (hF₀ : F₀ ∈ nonMLevelFilePlacements B.cells m) :
    (partitionClass B.cells m F₀).card = m ^ (levelCount m F₀ (chosenLevel m F₀) - 1) := by
  have hfile := (mem_nonMLevelFilePlacements.mp hF₀).1
  have h2 := two_le_levelCount_chosenLevel (multiRookLevels_nonempty_of_mem_nonMLevel hF₀)
  exact card_levelMovementClass hB hm hfile (by omega)

/-! ### Section 4: Concrete Partition Benchmark and Single-Rook Counterexamples -/

/-- The seven-column singleton board $B = (1, 3, 4, 4, 4, 4, 4)$ for $m = 2$. -/
def exBoardFig5 : FerrersBoard 7 := ⟨![1, 3, 4, 4, 4, 4, 4], by decide⟩

/-- `exBoardFig5` is a singleton board with respect to $m = 2$. -/
theorem isSingletonBoard_exBoardFig5 : exBoardFig5.IsSingletonBoard 2 := by decide

/-- Top-left 6-rook placement on `exBoardFig5` in the four-placement benchmark partition. -/
def exFileFig5TopLeft : Finset (ℕ × ℕ) := {(2, 1), (1, 2), (0, 3), (3, 4), (0, 5), (2, 6)}

/-- Top-right 6-rook placement on `exBoardFig5` in the benchmark partition. -/
def exFileFig5TopRight : Finset (ℕ × ℕ) := {(2, 1), (1, 2), (1, 3), (3, 4), (0, 5), (2, 6)}

/-- Bottom-left 6-rook placement on `exBoardFig5` in the benchmark partition. -/
def exFileFig5BotLeft : Finset (ℕ × ℕ) := {(2, 1), (1, 2), (0, 3), (3, 4), (1, 5), (2, 6)}

/-- Bottom-right 6-rook placement on `exBoardFig5` in the benchmark partition. -/
def exFileFig5BotRight : Finset (ℕ × ℕ) := {(2, 1), (1, 2), (1, 3), (3, 4), (1, 5), (2, 6)}

/-- Variant of `exFileFig5TopLeft` obtained by moving only the leftmost rook in level $0$. -/
def exFileFig5LeftmostMoved : Finset (ℕ × ℕ) := {(2, 1), (0, 2), (0, 3), (3, 4), (0, 5), (2, 6)}

/-- `exFileFig5TopLeft` is a non-$2$-level file placement on `exBoardFig5` whose `chosenLevel` is
$0$ (since both level $0$ and level $1$ contain $3$ rooks). -/
theorem exFileFig5TopLeft_spec :
    exFileFig5TopLeft ∈ nonMLevelFilePlacements exBoardFig5.cells 2 ∧
      chosenLevel 2 exFileFig5TopLeft = 0 ∧
      levelCount 2 exFileFig5TopLeft 0 = 3 ∧
      levelCount 2 exFileFig5TopLeft 1 = 3 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [mem_nonMLevelFilePlacements, isFilePlacement_iff, isMLevelRookPlacement_iff]
  decide

/-- Exact enumeration of the four-element partition class of `exFileFig5TopLeft`. -/
theorem partitionClass_exFileFig5TopLeft :
    partitionClass exBoardFig5.cells 2 exFileFig5TopLeft =
      {exFileFig5TopLeft, exFileFig5TopRight, exFileFig5BotLeft, exFileFig5BotRight} := by
  have hmem := exFileFig5TopLeft_spec.1
  have hcard : (partitionClass exBoardFig5.cells 2 exFileFig5TopLeft).card = 4 := by
    rw [card_partitionClass isSingletonBoard_exBoardFig5 (by decide) hmem]; decide
  let S : Finset (Finset (ℕ × ℕ)) :=
    {exFileFig5TopLeft, exFileFig5TopRight, exFileFig5BotLeft, exFileFig5BotRight}
  have hScard : S.card = 4 := by decide
  have hsub : S ⊆ partitionClass exBoardFig5.cells 2 exFileFig5TopLeft := by
    intro F hF
    rw [partitionClass_def, levelMovementClass_def, Finset.mem_filter, mem_filePlacements,
      isFilePlacement_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl <;> decide
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hScard])).symm

/-- The $2$-weights of the four placements in the partition class of `exFileFig5TopLeft` sum to
$0$. -/
theorem sum_mWeight_partitionClass_exFileFig5TopLeft :
    ∑ F ∈ partitionClass exBoardFig5.cells 2 exFileFig5TopLeft, mWeight 2 F = 0 := by
  rw [partitionClass_exFileFig5TopLeft]; decide

/-- Single-rook movements within level $0$ on `exFileFig5TopLeft` need not sum to zero: moving
only the rook in column $3$ or column $5$ sums to $2 = -2 W$, and moving only the leftmost rook
in column $2$ sums to $-2 = 2 W$ (where $W = -1$ is the outside-level weight). -/
theorem single_rook_movement_non_cancellation :
    mWeight 2 (rooksOutsideLevel 2 exFileFig5TopLeft 0) = -1 ∧
      mWeight 2 exFileFig5TopLeft + mWeight 2 exFileFig5TopRight = 2 ∧
      mWeight 2 exFileFig5TopLeft + mWeight 2 exFileFig5BotLeft = 2 ∧
      exFileFig5LeftmostMoved ∈ nonMLevelFilePlacements exBoardFig5.cells 2 ∧
      mWeight 2 exFileFig5TopLeft + mWeight 2 exFileFig5LeftmostMoved = -2 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  rw [mem_nonMLevelFilePlacements, isFilePlacement_iff, isMLevelRookPlacement_iff]
  decide

/-- The two-column non-singleton Ferrers board $B = (1, 1)$ for $m = 2$. -/
def exBoardNonSingleton2 : FerrersBoard 2 := ⟨![1, 1], by decide⟩

/-- Sharpness counterexample on the non-singleton board $B = (1, 1)$ at $m = 2$: the partition
class of $\{(0, 0), (0, 1)\}$ has cardinality $1 \ne 2^{2 - 1}$ and nonzero $2$-weight sum $-1$. -/
theorem nonSingleton_counterexample_exBoardNonSingleton2 :
    ¬ exBoardNonSingleton2.IsSingletonBoard 2 ∧
      ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)) ∈
        nonMLevelFilePlacements exBoardNonSingleton2.cells 2 ∧
      (partitionClass exBoardNonSingleton2.cells 2 {(0, 0), (0, 1)}).card = 1 ∧
      (partitionClass exBoardNonSingleton2.cells 2 {(0, 0), (0, 1)}).card ≠
        2 ^ (levelCount 2 {(0, 0), (0, 1)} (chosenLevel 2 {(0, 0), (0, 1)}) - 1) ∧
      ∑ F ∈ partitionClass exBoardNonSingleton2.cells 2 {(0, 0), (0, 1)}, mWeight 2 F = -1 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  rw [mem_nonMLevelFilePlacements, isFilePlacement_iff, isMLevelRookPlacement_iff]
  decide

/-! ### Section 5: Weight Factorization, Inductive Cancellation, and Partition Proof -/

/-- Factorization of `mWeight m F` into the $m$-weight of rooks outside level $l$ and the
product of $m$-falling factorials across the $m$ rows of level $l$. -/
theorem mWeight_eq_mWeight_rooksOutsideLevel_mul {m : ℕ} (hm : 1 ≤ m) (F : Finset (ℕ × ℕ))
    (l : ℕ) :
    mWeight m F =
      mWeight m (rooksOutsideLevel m F l) *
        ∏ r ∈ Finset.range m, mFallingFactorial (1 : ℤ) (rowCount F (l * m + r)) m := by
  let S_out := (rooksOutsideLevel m F l).image Prod.fst
  let S_in := (Finset.range m).image fun r ↦ l * m + r
  have hdisj : Disjoint S_out S_in := Finset.disjoint_left.mpr fun row h1 h2 ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h2
    have hlt := Finset.mem_range.mp hr
    exact (mem_rooksOutsideLevel.mp hc).2
      ((cellLevel_eq_iff hm).mpr ⟨by omega, by rw [Nat.succ_mul]; omega⟩)
  have hsub_F : F.image Prod.fst ⊆ S_out ∪ S_in := fun row hrow ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hrow
    by_cases hlev : cellLevel m c = l
    · have hbounds := (cellLevel_eq_iff hm).mp hlev; rw [Nat.succ_mul] at hbounds
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c.1 - l * m, Finset.mem_range.mpr (by omega), by omega⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (mem_rooksOutsideLevel.mpr ⟨hc, hlev⟩))
  rw [mWeight_eq_prod_of_subset m F hsub_F, mWeight_eq_prod_of_subset m (rooksOutsideLevel m F l)
    (le_rfl : (rooksOutsideLevel m F l).image Prod.fst ⊆ S_out), Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun row hrow ↦ ?_
    have hrow_notIn : row ∉ S_in := Finset.disjoint_left.mp hdisj hrow
    have hfilt : F.filter (fun c ↦ c.1 = row) =
        (rooksOutsideLevel m F l).filter (fun c ↦ c.1 = row) := by
      ext c; simp only [Finset.mem_filter, mem_rooksOutsideLevel]
      refine ⟨fun ⟨hcF, hcr⟩ ↦ ⟨⟨hcF, fun hlev ↦ hrow_notIn ?_⟩, hcr⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      have hbounds := (cellLevel_eq_iff hm).mp hlev; rw [Nat.succ_mul] at hbounds
      exact Finset.mem_image.mpr ⟨c.1 - l * m, Finset.mem_range.mpr (by omega), by omega⟩
    rw [rowCount_def, rowCount_def, hfilt]
  · exact Finset.prod_image fun r₁ _ r₂ _ h ↦ Nat.add_left_cancel h

/-- Summing `mWeight m (insert (l * m + r, col) F)` over all $m$ rows $r < m$ of level $l$ yields
$\mathrm{wt}_m(F) \cdot m \cdot (1 - \mathrm{levelCount}_m(F, l))$ whenever column `col` is
unoccupied in $F$. -/
theorem sum_mWeight_insert_level_col {m : ℕ} (hm : 1 ≤ m) {F : Finset (ℕ × ℕ)} (l col : ℕ)
    (hcol : ∀ c ∈ F, c.2 ≠ col) :
    ∑ r ∈ Finset.range m, mWeight m (insert (l * m + r, col) F) =
      mWeight m F * (m : ℤ) * (1 - (levelCount m F l : ℤ)) := by
  have hterm : ∀ r ∈ Finset.range m, mWeight m (insert (l * m + r, col) F) =
      mWeight m F * (1 - (m : ℤ) * (rowCount F (l * m + r) : ℤ)) := fun r _ ↦
    mWeight_insert_of_notMem m fun hmem ↦ hcol (l * m + r, col) hmem rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Nat.cast_sum,
    ← levelCount_eq_sum_rowCount hm F l]
  ring

/-- When level $l$ contains exactly one rook of $F_0$, `levelMovementClass B m l F₀` is the
singleton `{F₀}`. -/
theorem levelMovementClass_eq_singleton_of_levelCount_eq_one {B : Finset (ℕ × ℕ)} {m l : ℕ}
    {F₀ : Finset (ℕ × ℕ)} (hF₀ : IsFilePlacement B F₀) (hl : levelCount m F₀ l = 1) :
    levelMovementClass B m l F₀ = {F₀} := by
  ext F; simp only [Finset.mem_singleton]
  refine ⟨fun hF ↦ ?_, fun h ↦ h.symm ▸ self_mem_levelMovementClass hF₀⟩
  obtain ⟨_, _, hout, hleft, _⟩ := mem_levelMovementClass.mp hF
  obtain ⟨c₀, hc₀, _⟩ := existsUnique_isLeftmostInLevel hF₀ (by omega : 1 ≤ levelCount m F₀ l)
  have hcardF : (rooksInLevel m F l).card = 1 := by
    rw [card_rooksInLevel, levelCount_eq_of_mem_levelMovementClass hF l, hl]
  have hsing : ∀ G : Finset (ℕ × ℕ), c₀ ∈ rooksInLevel m G l → (rooksInLevel m G l).card = 1 →
      rooksInLevel m G l = {c₀} := fun G hc hcard ↦ by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    exact (Finset.mem_singleton.mp (hx ▸ hc)) ▸ hx
  rw [← rooksInLevel_union_rooksOutsideLevel m F l, ← rooksInLevel_union_rooksOutsideLevel m F₀ l,
    hsing F (hleft c₀ hc₀) hcardF, hsing F₀ hc₀.1 (by rw [card_rooksInLevel, hl]), hout]

private theorem rightmost_ne_leftmost_of_two_le {B F₀ : Finset (ℕ × ℕ)} {m l : ℕ}
    (hF₀ : IsFilePlacement B F₀) (hl : 2 ≤ levelCount m F₀ l) {cL cR : ℕ × ℕ}
    (hcL : IsLeftmostInLevel m F₀ l cL) (hcR : IsRightmostInLevel m F₀ l cR) :
    cL.2 < cR.2 ∧ cL ≠ cR := by
  have hne : cL ≠ cR := by
    rintro rfl
    have hsub : rooksInLevel m F₀ l ⊆ {cL} := fun d hd ↦ by
      have hcol : d.2 = cL.2 := le_antisymm (hcR.2 d hd) (hcL.2 d hd)
      by_contra hne_d
      exact (isFilePlacement_iff.mp hF₀).2 d (mem_rooksInLevel.mp hd).1
        cL (mem_rooksInLevel.mp hcL.1).1 (mt Finset.mem_singleton.mpr hne_d) hcol
    have hle : (rooksInLevel m F₀ l).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton cL).le
    rw [card_rooksInLevel] at hle
    omega
  have hcolne : cL.2 ≠ cR.2 := fun heq ↦
    (isFilePlacement_iff.mp hF₀).2 cL (mem_rooksInLevel.mp hcL.1).1
      cR (mem_rooksInLevel.mp hcR.1).1 hne heq
  exact ⟨lt_of_le_of_ne (hcL.2 cR hcR.1) hcolne, hne⟩

private theorem rooksOutsideLevel_erase_of_inLevel {m l : ℕ} {F : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hc : cellLevel m c = l) :
    rooksOutsideLevel m (F.erase c) l = rooksOutsideLevel m F l := by
  ext d; simp only [mem_rooksOutsideLevel, Finset.mem_erase]
  exact ⟨fun ⟨h, hlev⟩ ↦ ⟨h.2, hlev⟩, fun ⟨hd, hlev⟩ ↦ ⟨⟨fun heq ↦ hlev (heq ▸ hc), hd⟩, hlev⟩⟩

private theorem col_notMem_and_levelCount_of_mem_erase_rightmost {B F₀ : Finset (ℕ × ℕ)}
    {m l : ℕ} (hF₀ : IsFilePlacement B F₀) {cR : ℕ × ℕ} (hcR : IsRightmostInLevel m F₀ l cR)
    {F_hat : Finset (ℕ × ℕ)} (hF_hat : F_hat ∈ levelMovementClass B m l (F₀.erase cR)) :
    (∀ c ∈ F_hat, c.2 ≠ cR.2) ∧ levelCount m F_hat l = levelCount m F₀ l - 1 := by
  have hcR_F₀ : cR ∈ F₀ := (mem_rooksInLevel.mp hcR.1).1
  have hcR_l : cellLevel m cR = l := (mem_rooksInLevel.mp hcR.1).2
  obtain ⟨_, _, hout, _, himg⟩ := mem_levelMovementClass.mp hF_hat
  have hout_erase := rooksOutsideLevel_erase_of_inLevel (F := F₀) hcR_l
  have hcol_free : ∀ c ∈ F_hat, c.2 ≠ cR.2 := fun c hc heq ↦ by
    by_cases hlev : cellLevel m c = l
    · obtain ⟨d, hd, hdcol⟩ := Finset.mem_image.mp <|
        himg ▸ Finset.mem_image.mpr ⟨c, mem_rooksInLevel.mpr ⟨hc, hlev⟩, heq⟩
      rw [mem_rooksInLevel, Finset.mem_erase] at hd
      exact (isFilePlacement_iff.mp hF₀).2 d hd.1.2 cR hcR_F₀ hd.1.1 hdcol
    · have hc_out : c ∈ rooksOutsideLevel m F₀ l :=
        hout_erase ▸ hout ▸ mem_rooksOutsideLevel.mpr ⟨hc, hlev⟩
      rw [mem_rooksOutsideLevel] at hc_out
      exact (isFilePlacement_iff.mp hF₀).2 c hc_out.1 cR hcR_F₀
        (fun hcc ↦ hc_out.2 (hcc ▸ hcR_l)) heq
  have hlev_cnt : levelCount m F_hat l = levelCount m F₀ l - 1 := by
    rw [levelCount_eq_of_mem_levelMovementClass hF_hat l, ← card_rooksInLevel]
    have hin : rooksInLevel m (F₀.erase cR) l = (rooksInLevel m F₀ l).erase cR := by
      ext c; simp only [mem_rooksInLevel, Finset.mem_erase]; tauto
    rw [hin, Finset.card_erase_of_mem hcR.1, card_rooksInLevel]
  exact ⟨hcol_free, hlev_cnt⟩

/-- Fiber decomposition of sums over `levelMovementClass B.cells m l F₀` by erasing the rightmost
rook `cR` in level $l$ and summing over all $m$ rows $r < m$ in column `cR.2`. -/
theorem sum_levelMovementClass_erase_rightmost {α : Type*} [AddCommMonoid α]
    {N m l : ℕ} (hm : 1 ≤ m) {B : FerrersBoard N} (hB : B.IsSingletonBoard m)
    {F₀ : Finset (ℕ × ℕ)} (hF₀ : IsFilePlacement B.cells F₀) (hl : 2 ≤ levelCount m F₀ l)
    {cR : ℕ × ℕ} (hcR : IsRightmostInLevel m F₀ l cR) (g : Finset (ℕ × ℕ) → α) :
    ∑ F ∈ levelMovementClass B.cells m l F₀, g F =
      ∑ F_hat ∈ levelMovementClass B.cells m l (F₀.erase cR),
        ∑ r ∈ Finset.range m, g (insert (l * m + r, cR.2) F_hat) := by
  obtain ⟨cL, hcL, _⟩ := existsUnique_isLeftmostInLevel hF₀ (by omega : 1 ≤ levelCount m F₀ l)
  obtain ⟨hcL_lt, hcL_ne⟩ := rightmost_ne_leftmost_of_two_le hF₀ hl hcL hcR
  have hcL_B : cL ∈ B.cells := (isFilePlacement_iff.mp hF₀).1 (mem_rooksInLevel.mp hcL.1).1
  have hcL_l : cellLevel m cL = l := (mem_rooksInLevel.mp hcL.1).2
  have hcR_F₀ : cR ∈ F₀ := (mem_rooksInLevel.mp hcR.1).1
  have hcR_l : cellLevel m cR = l := (mem_rooksInLevel.mp hcR.1).2
  have hcR_N : cR.2 < N := ((B.mem_cells).mp ((isFilePlacement_iff.mp hF₀).1 hcR_F₀)).1
  have hF_hat₀ : IsFilePlacement B.cells (F₀.erase cR) := hF₀.subset (Finset.erase_subset cR F₀)
  have hout_erase := rooksOutsideLevel_erase_of_inLevel (F := F₀) hcR_l
  have hleft_erase : ∀ c, IsLeftmostInLevel m (F₀.erase cR) l c ↔ c = cL := by
    have hcL_erase : IsLeftmostInLevel m (F₀.erase cR) l cL := by
      refine ⟨mem_rooksInLevel.mpr ⟨Finset.mem_erase.mpr ⟨hcL_ne, (mem_rooksInLevel.mp hcL.1).1⟩,
        hcL_l⟩, fun d hd ↦ ?_⟩
      rw [mem_rooksInLevel, Finset.mem_erase] at hd
      exact hcL.2 d (mem_rooksInLevel.mpr ⟨hd.1.2, hd.2⟩)
    exact fun c ↦ ⟨fun hc ↦ hc.unique hF_hat₀ hcL_erase, fun h ↦ h ▸ hcL_erase⟩
  have hbiUnion : levelMovementClass B.cells m l F₀ =
      (levelMovementClass B.cells m l (F₀.erase cR)).biUnion fun F_hat ↦
        (Finset.range m).image fun r ↦ insert (l * m + r, cR.2) F_hat := by
    ext F; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hF
      obtain ⟨hfile, hcard, hout, hleft, himg⟩ := mem_levelMovementClass.mp hF
      obtain ⟨c, hc_in, hc_col⟩ := Finset.mem_image.mp <|
        himg ▸ Finset.mem_image_of_mem _ hcR.1
      have hc_F : c ∈ F := (mem_rooksInLevel.mp hc_in).1
      have hc_l : cellLevel m c = l := (mem_rooksInLevel.mp hc_in).2
      have hbounds := (cellLevel_eq_iff hm).mp hc_l
      rw [Nat.succ_mul] at hbounds
      let r := c.1 - l * m
      have hc_eq : (l * m + r, cR.2) = c := Prod.ext (by omega) hc_col.symm
      refine ⟨F.erase c, ?_, r, by omega, by rw [hc_eq, Finset.insert_erase hc_F]⟩
      refine mem_levelMovementClass.mpr ⟨hfile.subset (Finset.erase_subset c F),
        by rw [Finset.card_erase_of_mem hc_F, Finset.card_erase_of_mem hcR_F₀, hcard],
        by rw [rooksOutsideLevel_erase_of_inLevel hc_l, hout, hout_erase], ?_, ?_⟩
      · intro c' hc'
        have hcL_F := hleft cL hcL
        have hcL_nec : cL ≠ c := fun h ↦ by
          have : cL.2 = cR.2 := (congrArg Prod.snd h).trans hc_col
          omega
        rw [(hleft_erase c').mp hc']
        exact mem_rooksInLevel.mpr ⟨Finset.mem_erase.mpr ⟨hcL_nec, (mem_rooksInLevel.mp hcL_F).1⟩,
          (mem_rooksInLevel.mp hcL_F).2⟩
      · ext col; simp only [Finset.mem_image, mem_rooksInLevel, Finset.mem_erase]
        constructor
        · rintro ⟨d, ⟨⟨hdne, hdF⟩, hdl⟩, rfl⟩
          have hdcol : d.2 ≠ cR.2 := fun heq ↦ hdne <| by_contra fun hne_dc ↦
            (isFilePlacement_iff.mp hfile).2 d hdF c hc_F hne_dc (heq.trans hc_col.symm)
          obtain ⟨d₀, hd₀, hd₀col⟩ := Finset.mem_image.mp <|
            himg ▸ Finset.mem_image_of_mem _ (mem_rooksInLevel.mpr ⟨hdF, hdl⟩)
          exact ⟨d₀, ⟨⟨fun heq ↦ hdcol (hd₀col.symm.trans (congrArg Prod.snd heq)),
            (mem_rooksInLevel.mp hd₀).1⟩, (mem_rooksInLevel.mp hd₀).2⟩, hd₀col⟩
        · rintro ⟨d₀, ⟨⟨hd₀ne, hd₀F₀⟩, hd₀l⟩, rfl⟩
          have hd₀col : d₀.2 ≠ cR.2 := fun heq ↦ hd₀ne <| by_contra fun hne_d₀ ↦
            (isFilePlacement_iff.mp hF₀).2 d₀ hd₀F₀ cR hcR_F₀ hne_d₀ heq
          obtain ⟨d, hd, hdcol⟩ := Finset.mem_image.mp <|
            himg.symm ▸ Finset.mem_image_of_mem _ (mem_rooksInLevel.mpr ⟨hd₀F₀, hd₀l⟩)
          exact ⟨d, ⟨⟨fun heq ↦ hd₀col ((hdcol.symm.trans (congrArg Prod.snd heq)).trans hc_col),
            (mem_rooksInLevel.mp hd).1⟩, (mem_rooksInLevel.mp hd).2⟩, hdcol⟩
    · rintro ⟨F_hat, hF_hat, r, hr, rfl⟩
      have hprop := col_notMem_and_levelCount_of_mem_erase_rightmost hF₀ hcR hF_hat
      obtain ⟨hfile_hat, hcard_hat, hout_hat, hleft_hat, himg_hat⟩ :=
        mem_levelMovementClass.mp hF_hat
      let c := (l * m + r, cR.2)
      have hc_B : c ∈ B.cells :=
        B.mem_cells_level_of_lt_col_of_isSingletonBoard hB hm hcL_B hcL_l hcL_lt hcR_N hr
      have hc_l : cellLevel m c = l := (cellLevel_eq_iff hm).mpr
        ⟨Nat.le_add_right _ _, by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _⟩
      have hfile_ins : IsFilePlacement B.cells (insert c F_hat) := by
        rw [isFilePlacement_iff]
        refine ⟨Finset.insert_subset hc_B hfile_hat.1, fun c₁ hc₁ c₂ hc₂ hne heq ↦ ?_⟩
        rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | h2
        · exact hne rfl
        · exact hprop.1 c₂ h2 heq.symm
        · exact hprop.1 c₁ h1 heq
        · exact hfile_hat.2 c₁ h1 c₂ h2 hne heq
      refine mem_levelMovementClass.mpr ⟨hfile_ins, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (fun h ↦ hprop.1 c h rfl), hcard_hat,
          Finset.card_erase_of_mem hcR_F₀]
        have hpos : 1 ≤ F₀.card := Finset.card_pos.mpr ⟨cR, hcR_F₀⟩; omega
      · rw [← hout_erase, ← hout_hat]
        ext d; simp only [mem_rooksOutsideLevel, Finset.mem_insert]
        exact ⟨fun ⟨hd, hlev⟩ ↦ ⟨hd.resolve_left (fun heq ↦ hlev (heq ▸ hc_l)), hlev⟩,
          fun ⟨hd, hlev⟩ ↦ ⟨Or.inr hd, hlev⟩⟩
      · intro c' hc'
        have hcL_hat := hleft_hat cL ((hleft_erase cL).mpr rfl)
        rw [hc'.unique hF₀ hcL]
        exact mem_rooksInLevel.mpr ⟨Finset.mem_insert_of_mem (mem_rooksInLevel.mp hcL_hat).1,
          (mem_rooksInLevel.mp hcL_hat).2⟩
      · ext col; simp only [Finset.mem_image, mem_rooksInLevel, Finset.mem_insert]
        constructor
        · rintro ⟨d, ⟨rfl | hd, hdl⟩, rfl⟩
          · exact ⟨cR, ⟨hcR_F₀, hcR_l⟩, rfl⟩
          · obtain ⟨d₀, hd₀, hd₀col⟩ := Finset.mem_image.mp <|
              himg_hat ▸ Finset.mem_image_of_mem _ (mem_rooksInLevel.mpr ⟨hd, hdl⟩)
            rw [mem_rooksInLevel, Finset.mem_erase] at hd₀
            exact ⟨d₀, ⟨hd₀.1.2, hd₀.2⟩, hd₀col⟩
        · rintro ⟨d₀, ⟨hd₀, hd₀l⟩, rfl⟩
          by_cases hd₀c : d₀ = cR
          · exact ⟨c, ⟨Or.inl rfl, hc_l⟩, by simp [c, hd₀c]⟩
          · obtain ⟨d, hd, hdcol⟩ := Finset.mem_image.mp <| himg_hat.symm ▸ Finset.mem_image_of_mem
              _ (mem_rooksInLevel.mpr ⟨Finset.mem_erase.mpr ⟨hd₀c, hd₀⟩, hd₀l⟩)
            exact ⟨d, ⟨Or.inr (mem_rooksInLevel.mp hd).1, (mem_rooksInLevel.mp hd).2⟩, hdcol⟩
  rw [hbiUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun F_hat hF_hat ↦ Finset.sum_image fun r₁ _ r₂ _ heq ↦ ?_
    have hc₁ : (l * m + r₁, cR.2) ∉ F_hat := fun h ↦
      (col_notMem_and_levelCount_of_mem_erase_rightmost hF₀ hcR hF_hat).1 _ h rfl
    have hc_eq : (l * m + r₁, cR.2) = (l * m + r₂, cR.2) := by_contra fun hne ↦
      hc₁ ((Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _)).resolve_left hne)
    exact Nat.add_left_cancel (Prod.mk.inj hc_eq).1
  · intro F₁ hF₁ F₂ hF₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro F h1 h2
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
    have h1free := (col_notMem_and_levelCount_of_mem_erase_rightmost hF₀ hcR hF₁).1
    have h2free := (col_notMem_and_levelCount_of_mem_erase_rightmost hF₀ hcR hF₂).1
    have hfilt := congrArg (fun S : Finset (ℕ × ℕ) ↦ S.filter fun c ↦ c.2 ≠ cR.2) heq
    have hkill : ∀ r (F' : Finset (ℕ × ℕ)), (∀ c ∈ F', c.2 ≠ cR.2) →
        (insert (l * m + r, cR.2) F').filter (fun c ↦ c.2 ≠ cR.2) = F' := fun r F' hfree ↦ by
      ext c; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hc, hne'⟩ ↦ hc.resolve_left (fun h ↦ hne' (by simp [h])),
        fun hc ↦ ⟨Or.inr hc, hfree c hc⟩⟩
    rw [hkill r₁ F₁ h1free, hkill r₂ F₂ h2free] at hfilt
    exact hne hfilt.symm

/-- Multiplicative reduction of the $m$-weight sum over `levelMovementClass B.cells m l F₀` when
erasing the rightmost rook `cR` in level $l$. -/
theorem sum_mWeight_levelMovementClass_eq_mul_erase_rightmost {N m l : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard N} (hB : B.IsSingletonBoard m) {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : IsFilePlacement B.cells F₀) (hl : 2 ≤ levelCount m F₀ l) {cR : ℕ × ℕ}
    (hcR : IsRightmostInLevel m F₀ l cR) :
    ∑ F ∈ levelMovementClass B.cells m l F₀, mWeight m F =
      (m : ℤ) * (2 - (levelCount m F₀ l : ℤ)) *
        ∑ F_hat ∈ levelMovementClass B.cells m l (F₀.erase cR), mWeight m F_hat := by
  rw [sum_levelMovementClass_erase_rightmost hm hB hF₀ hl hcR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F_hat hF_hat ↦ ?_
  have hprop := col_notMem_and_levelCount_of_mem_erase_rightmost hF₀ hcR hF_hat
  rw [sum_mWeight_insert_level_col hm l cR.2 hprop.1, hprop.2]
  have hcast : ((levelCount m F₀ l - 1 : ℕ) : ℤ) = (levelCount m F₀ l : ℤ) - 1 := by omega
  rw [hcast]; ring

/-- Base case for an arbitrary level $l$: if level $l$ contains exactly $2$ rooks of $F_0$, then
the $m$-weights over `levelMovementClass B.cells m l F₀` sum to $0$. -/
theorem sum_mWeight_levelMovementClass_of_levelCount_eq_two {N m l : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard N} (hB : B.IsSingletonBoard m) {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : IsFilePlacement B.cells F₀) (hl : levelCount m F₀ l = 2) :
    ∑ F ∈ levelMovementClass B.cells m l F₀, mWeight m F = 0 := by
  obtain ⟨cR, hcR, _⟩ := existsUnique_isRightmostInLevel hF₀ (by omega : 1 ≤ levelCount m F₀ l)
  rw [sum_mWeight_levelMovementClass_eq_mul_erase_rightmost hm hB hF₀ (by omega) hcR, hl]
  norm_num

/-- Base case on `partitionClass`: when `chosenLevel m F₀` contains exactly $2$ rooks of $F_0$,
the $m$-weights over $\mathcal{P}(F_0)$ sum to $0$. -/
theorem sum_mWeight_partitionClass_of_levelCount_eq_two {N m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard N} (hB : B.IsSingletonBoard m) {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : F₀ ∈ nonMLevelFilePlacements B.cells m)
    (hl : levelCount m F₀ (chosenLevel m F₀) = 2) :
    ∑ F ∈ partitionClass B.cells m F₀, mWeight m F = 0 :=
  sum_mWeight_levelMovementClass_of_levelCount_eq_two hm hB
    (mem_nonMLevelFilePlacements.mp hF₀).1 hl

/-- When `chosenLevel m F₀` contains strictly more than $2$ rooks, erasing the rightmost rook in
`chosenLevel m F₀` yields a non-$m$-level file placement with the exact same `chosenLevel`. -/
theorem chosenLevel_erase_rightmost {B : Finset (ℕ × ℕ)} {m : ℕ} {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : F₀ ∈ nonMLevelFilePlacements B m) (hl : 2 < levelCount m F₀ (chosenLevel m F₀))
    {cR : ℕ × ℕ} (hcR : IsRightmostInLevel m F₀ (chosenLevel m F₀) cR) :
    F₀.erase cR ∈ nonMLevelFilePlacements B m ∧
      chosenLevel m (F₀.erase cR) = chosenLevel m F₀ ∧
      levelCount m (F₀.erase cR) (chosenLevel m F₀) =
        levelCount m F₀ (chosenLevel m F₀) - 1 := by
  have hfile := (mem_nonMLevelFilePlacements.mp hF₀).1
  have hmrl := multiRookLevels_nonempty_of_mem_nonMLevel hF₀
  have hF_hat : IsFilePlacement B (F₀.erase cR) := hfile.subset (Finset.erase_subset cR F₀)
  have hcR_l : cellLevel m cR = chosenLevel m F₀ := (mem_rooksInLevel.mp hcR.1).2
  have hcnt_l : levelCount m (F₀.erase cR) (chosenLevel m F₀) =
      levelCount m F₀ (chosenLevel m F₀) - 1 := by
    have hin : rooksInLevel m (F₀.erase cR) (chosenLevel m F₀) =
        (rooksInLevel m F₀ (chosenLevel m F₀)).erase cR := by
      ext c; simp only [mem_rooksInLevel, Finset.mem_erase]; tauto
    rw [← card_rooksInLevel, hin, Finset.card_erase_of_mem hcR.1, card_rooksInLevel]
  have hcnt_ne : ∀ l', l' ≠ chosenLevel m F₀ →
      levelCount m (F₀.erase cR) l' = levelCount m F₀ l' := fun l' hl' ↦ by
    have heq : (F₀.erase cR).filter (fun c ↦ cellLevel m c = l') =
        F₀.filter (fun c ↦ cellLevel m c = l') := by
      ext c; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h, hc⟩ ↦ ⟨h.2, hc⟩,
        fun ⟨hc, hcl⟩ ↦ ⟨⟨fun heq ↦ hl' (hcl ▸ heq ▸ hcR_l), hc⟩, hcl⟩⟩
    rw [levelCount_def, levelCount_def, heq]
  have hchosen : chosenLevel m (F₀.erase cR) = chosenLevel m F₀ := by
    refine chosenLevel_eq_unique_min
      (by omega : 2 ≤ levelCount m (F₀.erase cR) (chosenLevel m F₀)) fun l' hl' h2' ↦ ?_
    rw [hcnt_ne l' hl'] at h2' ⊢; have hmin := levelCount_chosenLevel_le hmrl h2'; omega
  exact ⟨mem_nonMLevelFilePlacements.mpr ⟨hF_hat, (multiRookLevels_nonempty_iff hF_hat).mp
    ⟨chosenLevel m F₀, mem_multiRookLevels.mpr (by omega)⟩⟩, hchosen, hcnt_l⟩

/-- Inductive step identity on `partitionClass`: when `chosenLevel m F₀` has $c > 2$ rooks, the
$m$-weight sum over $\mathcal{P}(F_0)$ equals $m(2 - c)$ times the $m$-weight sum over
$\mathcal{P}(F_0 \setminus \{c_R\})$. -/
theorem sum_mWeight_partitionClass_eq_mul_erase_rightmost {N m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard N} (hB : B.IsSingletonBoard m) {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : F₀ ∈ nonMLevelFilePlacements B.cells m)
    (hl : 2 < levelCount m F₀ (chosenLevel m F₀)) {cR : ℕ × ℕ}
    (hcR : IsRightmostInLevel m F₀ (chosenLevel m F₀) cR) :
    ∑ F ∈ partitionClass B.cells m F₀, mWeight m F =
      (m : ℤ) * (2 - (levelCount m F₀ (chosenLevel m F₀) : ℤ)) *
        ∑ F_hat ∈ partitionClass B.cells m (F₀.erase cR), mWeight m F_hat := by
  have hfile := (mem_nonMLevelFilePlacements.mp hF₀).1
  rw [partitionClass_def, partitionClass_def, (chosenLevel_erase_rightmost hF₀ hl hcR).2.1]
  exact sum_mWeight_levelMovementClass_eq_mul_erase_rightmost hm hB hfile (by omega) hcR

/-- General vanishing of the $m$-weight sum over `levelMovementClass B.cells m l F₀` for any
level $l$ containing at least two rooks of $F_0$ on a singleton board $B$ with $m \ge 1$. -/
theorem sum_mWeight_levelMovementClass_eq_zero {N m l : ℕ} (hm : 1 ≤ m) {B : FerrersBoard N}
    (hB : B.IsSingletonBoard m) :
    ∀ k : ℕ, ∀ F₀ : Finset (ℕ × ℕ), IsFilePlacement B.cells F₀ → levelCount m F₀ l = k + 2 →
      ∑ F ∈ levelMovementClass B.cells m l F₀, mWeight m F = 0 := fun k ↦ by
  induction k with
  | zero => exact fun F₀ hF₀ hcnt ↦
      sum_mWeight_levelMovementClass_of_levelCount_eq_two hm hB hF₀ hcnt
  | succ k ih =>
    intro F₀ hF₀ hcnt
    obtain ⟨cR, hcR, _⟩ := existsUnique_isRightmostInLevel hF₀ (by omega : 1 ≤ levelCount m F₀ l)
    rw [sum_mWeight_levelMovementClass_eq_mul_erase_rightmost hm hB hF₀ (by omega) hcR]
    have hin : rooksInLevel m (F₀.erase cR) l = (rooksInLevel m F₀ l).erase cR := by
      ext c; simp only [mem_rooksInLevel, Finset.mem_erase]; tauto
    have hcnt' : levelCount m (F₀.erase cR) l = k + 2 := by
      rw [← card_rooksInLevel, hin, Finset.card_erase_of_mem hcR.1, card_rooksInLevel, hcnt]; omega
    rw [ih (F₀.erase cR) (hF₀.subset (Finset.erase_subset cR F₀)) hcnt', mul_zero]

/-- On a singleton board $B$ with $m \ge 1$, the $m$-weights of all file placements in any
partition class $\mathcal{P}(F_0)$ sum to $0$. -/
theorem sum_mWeight_partitionClass_eq_zero {N m : ℕ} (hm : 1 ≤ m) {B : FerrersBoard N}
    (hB : B.IsSingletonBoard m) {F₀ : Finset (ℕ × ℕ)}
    (hF₀ : F₀ ∈ nonMLevelFilePlacements B.cells m) :
    ∑ F ∈ partitionClass B.cells m F₀, mWeight m F = 0 := by
  have h2 := two_le_levelCount_chosenLevel (multiRookLevels_nonempty_of_mem_nonMLevel hF₀)
  exact sum_mWeight_levelMovementClass_eq_zero hm hB (levelCount m F₀ (chosenLevel m F₀) - 2) F₀
    (mem_nonMLevelFilePlacements.mp hF₀).1 (by omega)

/-- Constructive partition proof of total cancellation for fixed rook count $k$: on a singleton
board $B$ with $m \ge 1$, the $m$-weights of all $k$-rook file placements that are not $m$-level
rook placements sum to $0$. -/
theorem sum_mWeight_nonMLevelKFilePlacements_eq_zero_via_partition {N m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard N} (hB : B.IsSingletonBoard m) (k : ℕ) :
    ∑ F ∈ nonMLevelKFilePlacements B.cells m k, mWeight m F = 0 := by
  rw [sum_nonMLevelKFilePlacements_eq_sum_partitionClasses]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_image.mp hP
  rw [nonMLevelKFilePlacements_eq_filter_card, Finset.mem_filter] at hF₀
  exact sum_mWeight_partitionClass_eq_zero hm hB hF₀.1

/-- Constructive partition proof of total cancellation across all file placements that are not
$m$-level rook placements on a singleton board $B$ with $m \ge 1$. -/
theorem sum_mWeight_nonMLevelFilePlacements_eq_zero_via_partition {N m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard N} (hB : B.IsSingletonBoard m) :
    ∑ F ∈ nonMLevelFilePlacements B.cells m, mWeight m F = 0 := by
  rw [sum_nonMLevelFilePlacements_eq_sum_partitionClasses]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_image.mp hP
  exact sum_mWeight_partitionClass_eq_zero hm hB hF₀

/-- Constructive equality $f_{k, m}(B) = r_{k, m}(B)$ for every singleton board $B$ and $m \ge 1$,
deduced directly from the partition cancellation of non-$m$-level placements. -/
theorem weightedFileNumber_eq_mLevelRookNumber_via_partition {N m : ℕ} (hm : 1 ≤ m)
    {B : FerrersBoard N} (hB : B.IsSingletonBoard m) (k : ℕ) :
    weightedFileNumber B.cells m k = (mLevelRookNumber B.cells m k : ℤ) := by
  rw [weightedFileNumber_eq_mLevelRookNumber_add_nonMLevel,
    sum_mWeight_nonMLevelKFilePlacements_eq_zero_via_partition hm hB k, add_zero]

end Papers.arxiv_2312_10855
