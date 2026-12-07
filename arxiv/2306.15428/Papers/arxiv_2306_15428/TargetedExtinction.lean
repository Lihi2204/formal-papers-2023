module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Damaris Zurell, Karoline
   Wiesner, "Evaluating The Impact Of Species Specialisation On Ecological Network Robustness
   Using Analytic Methods", arXiv:2306.15428 (v2), https://arxiv.org/abs/2306.15428. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15428.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Targeted Species Extinctions

Formalization of the ordered-group targeted extinction formulas from Section 4 of C. Jones,
D. Zurell, and K. Wiesner, *Evaluating The Impact Of Species Specialisation On Ecological Network
Robustness Using Analytic Methods*, `arXiv:2306.15428v2`, proved unconditionally under standard
Lean axioms.

## Main declarations

- Ordered group partition API (`groupMembers`, `groupCard`, `groupNeighbors`, `groupDeg`,
  `aboveMembers`, `belowMembers`, `aboveDeg`, `belowDeg`, `atOrAboveDeg`, `atOrBelowDeg`).
- Targeted extinction probabilities for descending and ascending group removal:
  `targetedDescExtinctProb`, `targetedAscExtinctProb`, `targetedDesc_extinctProb_eq`,
  `targetedAsc_extinctProb_eq`, `targetedDesc_extinctProb_fullLoss_eq`,
  `targetedAsc_extinctProb_fullLoss_eq`, and concrete counterexamples
  `targetedDesc_literal_counterexample`, `targetedAsc_literal_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2306.15428v2`):

- Section 4 (lines 172-208, 224-240): Equations `\label{eq:high_degree}` (lines 176-183) and
  `\label{eq:low_degree}` (lines 187-194), and arbitrary ordered groups such as IUCN risk
  categories (lines 224-239). Step-indexed survival curves and Figure 5 live in
  `TargetedExamples.lean`, and Section 5 / Figure 7 live in `Multilayer.lean`.

## Formalization Notes

In `main.tex` lines 180 and 191 (`\label{eq:high_degree}` and `\label{eq:low_degree}`), the middle
branch writes only the single hypergeometric term at `j = j_d` instead of summing over
`j ∈ [j_d, min k_d φ_d]`. That single-term formula is exact for full neighbor loss (`i_k = k`, as
in Figures 4-6), but fails for partial thresholds (`i_k < k`), as witnessed by
`targetedDesc_literal_counterexample` and `targetedAsc_literal_counterexample`. Also line 196
writes `j_k` as a typographical variant for `j_d`.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section CombinatorialCounting

private lemma card_powersetCard_filter_inter_eq {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) {φ j : ℕ} (hj : j ≤ φ) :
    ((U.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j).card =
      A.card.choose j * (U.card - A.card).choose (φ - j) := by
  let L := (U.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j
  let R := A.powersetCard j ×ˢ (U \ A).powersetCard (φ - j)
  have hbij : L.card = R.card := by
    refine Finset.card_bij (fun S _ ↦ (S ∩ A, S \ A)) ?_ ?_ ?_
    · intro S hS
      simp only [L, Finset.mem_filter, Finset.mem_powersetCard] at hS
      simp only [R, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨?_, ?_⟩⟩
      · intro x hx
        simp only [Finset.mem_sdiff] at hx ⊢
        exact ⟨hS.1.1 hx.1, hx.2⟩
      · have hpart := Finset.card_sdiff_add_card_inter S A
        omega
    · intro S₁ _ S₂ _ hEq
      have h1 : S₁ ∩ A = S₂ ∩ A := (Prod.ext_iff.mp hEq).1
      have h2 : S₁ \ A = S₂ \ A := (Prod.ext_iff.mp hEq).2
      rw [← Finset.sdiff_union_inter S₁ A, ← Finset.sdiff_union_inter S₂ A, h1, h2]
    · rintro ⟨T₁, T₂⟩ hT
      simp only [R, Finset.mem_product, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hT₁A, hT₁c⟩, ⟨hT₂cA, hT₂c⟩⟩
      have hdisj : Disjoint T₁ T₂ := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact (Finset.mem_sdiff.mp (hT₂cA hx₂)).2 (hT₁A hx₁)
      have hinter : (T₁ ∪ T₂) ∩ A = T₁ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx₁ | hx₂, hxA⟩
          · exact hx₁
          · exact absurd hxA (Finset.mem_sdiff.mp (hT₂cA hx₂)).2
        · intro hx₁
          exact ⟨Or.inl hx₁, hT₁A hx₁⟩
      have hdiff : (T₁ ∪ T₂) \ A = T₂ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx₁ | hx₂, hnxA⟩
          · exact absurd (hT₁A hx₁) hnxA
          · exact hx₂
        · intro hx₂
          exact ⟨Or.inr hx₂, (Finset.mem_sdiff.mp (hT₂cA hx₂)).2⟩
      refine ⟨T₁ ∪ T₂, ?_, Prod.ext hinter hdiff⟩
      simp only [L, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hT₁A.trans hAU) (fun x hx ↦ (Finset.mem_sdiff.mp
        (hT₂cA hx)).1), ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj]
        omega
      · rw [hinter]
        exact hT₁c
  rw [hbij]
  simp only [R, Finset.card_product, Finset.card_powersetCard]
  rw [Finset.card_sdiff_of_subset hAU]

private lemma card_powersetCard_filter_inter_ge {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (φ j₀ : ℕ) :
    ((U.powersetCard φ).filter fun S : Finset α ↦ j₀ ≤ (S ∩ A).card).card =
      ∑ j ∈ Finset.Icc j₀ (min A.card φ),
        A.card.choose j * (U.card - A.card).choose (φ - j) := by
  let F := (U.powersetCard φ).filter fun S : Finset α ↦ j₀ ≤ (S ∩ A).card
  have hmaps : ∀ S ∈ F, (S ∩ A).card ∈ Finset.Icc j₀ (min A.card φ) := by
    intro S hS
    simp only [F, Finset.mem_filter, Finset.mem_powersetCard] at hS
    refine Finset.mem_Icc.mpr ⟨hS.2, le_min ?_ ?_⟩
    · exact Finset.card_le_card Finset.inter_subset_right
    · exact hS.1.2 ▸ Finset.card_le_card Finset.inter_subset_left
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjIcc := Finset.mem_Icc.mp hj
  have hjφ : j ≤ φ := hjIcc.2.trans (min_le_right _ _)
  have hfilter : F.filter (fun S ↦ (S ∩ A).card = j) =
      (U.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j := by
    ext S
    simp only [F, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS, _⟩, hEq⟩
      exact ⟨hS, hEq⟩
    · rintro ⟨hS, hEq⟩
      exact ⟨⟨hS, hEq ▸ hjIcc.1⟩, hEq⟩
  rw [hfilter, card_powersetCard_filter_inter_eq U A hAU hjφ]

end CombinatorialCounting

section GroupPartition

variable {α β : Type*} [Fintype α] {n : ℕ}

/-- Primary species belonging to ordered group `l`. -/
def groupMembers (group : α → Fin (n + 1)) (l : Fin (n + 1)) : Finset α :=
  Finset.univ.filter fun a ↦ group a = l

/-- Cardinality `N_l` of ordered primary group `l`. -/
def groupCard (group : α → Fin (n + 1)) (l : Fin (n + 1)) : ℕ :=
  (groupMembers group l).card

/-- Primary neighbors of secondary species `b` belonging to ordered group `l`. -/
def groupNeighbors (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (l : Fin (n + 1)) : Finset α :=
  (botNeighborFinset G b).filter fun a ↦ group a = l

/-- Number `k_l` of primary neighbors of secondary species `b` in ordered group `l`. -/
def groupDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (l : Fin (n + 1)) : ℕ :=
  (groupNeighbors G group b l).card

/-- Primary species strictly above group `d` (already removed in descending order). -/
def aboveMembers (group : α → Fin (n + 1)) (d : Fin (n + 1)) : Finset α :=
  Finset.univ.filter fun a ↦ d < group a

/-- Primary species strictly below group `d` (already removed in ascending order). -/
def belowMembers (group : α → Fin (n + 1)) (d : Fin (n + 1)) : Finset α :=
  Finset.univ.filter fun a ↦ group a < d

/-- Total number of primary species strictly above group `d`. -/
def aboveCount (group : α → Fin (n + 1)) (d : Fin (n + 1)) : ℕ :=
  (aboveMembers group d).card

/-- Total number of primary species strictly below group `d`. -/
def belowCount (group : α → Fin (n + 1)) (d : Fin (n + 1)) : ℕ :=
  (belowMembers group d).card

/-- Neighbor count of `b` strictly above group `d`. -/
def aboveDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l ↦ d < l), groupDeg G group b l

/-- Neighbor count of `b` strictly below group `d`. -/
def belowDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l ↦ l < d), groupDeg G group b l

/-- Neighbor count of `b` at or above group `d`. -/
def atOrAboveDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l ↦ d ≤ l), groupDeg G group b l

/-- Neighbor count of `b` at or below group `d`. -/
def atOrBelowDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l ↦ l ≤ d), groupDeg G group b l

/-- Unfolding lemma for `groupMembers`. -/
lemma groupMembers_def (group : α → Fin (n + 1)) (l : Fin (n + 1)) :
    groupMembers group l = Finset.univ.filter fun a ↦ group a = l := by
  unfold groupMembers; rfl

/-- Membership characterization for `groupMembers`. -/
@[simp] lemma mem_groupMembers (group : α → Fin (n + 1)) (l : Fin (n + 1)) (a : α) :
    a ∈ groupMembers group l ↔ group a = l := by
  simp [groupMembers]

/-- Unfolding lemma for `groupCard`. -/
lemma groupCard_def (group : α → Fin (n + 1)) (l : Fin (n + 1)) :
    groupCard group l = (groupMembers group l).card := by
  unfold groupCard; rfl

/-- Unfolding lemma for `groupNeighbors`. -/
lemma groupNeighbors_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (l : Fin (n + 1)) :
    groupNeighbors G group b l = (botNeighborFinset G b).filter fun a ↦ group a = l := by
  unfold groupNeighbors; rfl

/-- Membership characterization for `groupNeighbors`. -/
@[simp] lemma mem_groupNeighbors (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (l : Fin (n + 1)) (a : α) :
    a ∈ groupNeighbors G group b l ↔ G.Adj a b ∧ group a = l := by
  simp [groupNeighbors]

/-- Unfolding lemma for `groupDeg`. -/
lemma groupDeg_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (l : Fin (n + 1)) :
    groupDeg G group b l = (groupNeighbors G group b l).card := by
  unfold groupDeg; rfl

/-- Group neighbors of `b` in group `l` form a subset of `groupMembers group l`. -/
lemma groupNeighbors_subset_groupMembers (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (l : Fin (n + 1)) :
    groupNeighbors G group b l ⊆ groupMembers group l := by
  intro a ha
  simp only [mem_groupNeighbors] at ha
  simp [ha.2]

/-- Neighbor count in group `l` is bounded by group cardinality. -/
lemma groupDeg_le_groupCard (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (l : Fin (n + 1)) :
    groupDeg G group b l ≤ groupCard group l := by
  rw [groupDeg_def, groupCard_def]
  exact Finset.card_le_card (groupNeighbors_subset_groupMembers G group b l)

/-- Unfolding lemma for `aboveMembers`. -/
lemma aboveMembers_def (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    aboveMembers group d = Finset.univ.filter fun a ↦ d < group a := by
  unfold aboveMembers; rfl

/-- Membership characterization for `aboveMembers`. -/
@[simp] lemma mem_aboveMembers (group : α → Fin (n + 1)) (d : Fin (n + 1)) (a : α) :
    a ∈ aboveMembers group d ↔ d < group a := by
  simp [aboveMembers]

/-- Unfolding lemma for `belowMembers`. -/
lemma belowMembers_def (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    belowMembers group d = Finset.univ.filter fun a ↦ group a < d := by
  unfold belowMembers; rfl

/-- Membership characterization for `belowMembers`. -/
@[simp] lemma mem_belowMembers (group : α → Fin (n + 1)) (d : Fin (n + 1)) (a : α) :
    a ∈ belowMembers group d ↔ group a < d := by
  simp [belowMembers]

/-- Unfolding lemma for `aboveCount`. -/
lemma aboveCount_def (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    aboveCount group d = (aboveMembers group d).card := by
  unfold aboveCount; rfl

/-- Unfolding lemma for `belowCount`. -/
lemma belowCount_def (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    belowCount group d = (belowMembers group d).card := by
  unfold belowCount; rfl

/-- Unfolding lemma for `aboveDeg`. -/
lemma aboveDeg_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    aboveDeg G group b d = ∑ l ∈ Finset.univ.filter (fun l ↦ d < l), groupDeg G group b l := by
  unfold aboveDeg; rfl

/-- Unfolding lemma for `belowDeg`. -/
lemma belowDeg_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    belowDeg G group b d = ∑ l ∈ Finset.univ.filter (fun l ↦ l < d), groupDeg G group b l := by
  unfold belowDeg; rfl

/-- Unfolding lemma for `atOrAboveDeg`. -/
lemma atOrAboveDeg_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    atOrAboveDeg G group b d =
      ∑ l ∈ Finset.univ.filter (fun l ↦ d ≤ l), groupDeg G group b l := by
  unfold atOrAboveDeg; rfl

/-- Unfolding lemma for `atOrBelowDeg`. -/
lemma atOrBelowDeg_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    atOrBelowDeg G group b d =
      ∑ l ∈ Finset.univ.filter (fun l ↦ l ≤ d), groupDeg G group b l := by
  unfold atOrBelowDeg; rfl

/-- Neighbors at or above group `d` equal neighbors strictly above `d` plus group `d`. -/
lemma atOrAboveDeg_eq_aboveDeg_add (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    atOrAboveDeg G group b d = aboveDeg G group b d + groupDeg G group b d := by
  rw [atOrAboveDeg_def, aboveDeg_def]
  have hpart : Finset.univ.filter (fun l ↦ d ≤ l) =
      insert d (Finset.univ.filter (fun l ↦ d < l)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact hlt.le
  rw [hpart, Finset.sum_insert]
  · ring
  · simp

/-- Neighbors at or below group `d` equal neighbors strictly below `d` plus group `d`. -/
lemma atOrBelowDeg_eq_belowDeg_add (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    atOrBelowDeg G group b d = belowDeg G group b d + groupDeg G group b d := by
  rw [atOrBelowDeg_def, belowDeg_def]
  have hpart : Finset.univ.filter (fun l ↦ l ≤ d) =
      insert d (Finset.univ.filter (fun l ↦ l < d)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact hlt.le
  rw [hpart, Finset.sum_insert]
  · ring
  · simp

/-- Sum of `groupDeg` over all groups equals `secDeg`. -/
lemma sum_groupDeg_eq_secDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) :
    ∑ l : Fin (n + 1), groupDeg G group b l = secDeg G b := by
  classical
  simp only [groupDeg_def, groupNeighbors_def]
  rw [← Finset.card_biUnion]
  · rw [secDeg_def]
    congr 1
    ext a
    simp
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

/-- Decomposition of `secDeg` around group `d` into above, at, and below neighbors. -/
lemma aboveDeg_add_groupDeg_add_belowDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    aboveDeg G group b d + groupDeg G group b d + belowDeg G group b d = secDeg G b := by
  rw [← atOrAboveDeg_eq_aboveDeg_add, atOrAboveDeg_def, belowDeg_def,
    ← sum_groupDeg_eq_secDeg G group b]
  have hdisj : Disjoint (Finset.univ.filter fun l : Fin (n + 1) ↦ d ≤ l)
      (Finset.univ.filter fun l : Fin (n + 1) ↦ l < d) := by
    rw [Finset.disjoint_left]
    intro l h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact absurd (lt_of_lt_of_le h₂.2 h₁.2) (lt_irrefl l)
  rw [← Finset.sum_union hdisj]
  congr 1
  ext l
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt d l⟩

private lemma pairwiseDisjoint_groupMembers (group : α → Fin (n + 1))
    (s : Finset (Fin (n + 1))) :
    (s : Set (Fin (n + 1))).PairwiseDisjoint (groupMembers group) := by
  intro l₁ _ l₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro a h₁ h₂
  simp only [mem_groupMembers] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- Cardinality of `aboveMembers` equals the sum of group cardinalities above `d`. -/
lemma aboveCount_eq_sum (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    aboveCount group d = ∑ l ∈ Finset.univ.filter (fun l ↦ d < l), groupCard group l := by
  classical
  rw [aboveCount_def, aboveMembers_def]
  have hpart : (Finset.univ.filter fun a ↦ d < group a) =
      (Finset.univ.filter fun l ↦ d < l).biUnion (groupMembers group) := by
    ext a
    simp
  rw [hpart, Finset.card_biUnion (pairwiseDisjoint_groupMembers group _)]
  simp [groupCard_def]

/-- Cardinality of `belowMembers` equals the sum of group cardinalities below `d`. -/
lemma belowCount_eq_sum (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    belowCount group d = ∑ l ∈ Finset.univ.filter (fun l ↦ l < d), groupCard group l := by
  classical
  rw [belowCount_def, belowMembers_def]
  have hpart : (Finset.univ.filter fun a ↦ group a < d) =
      (Finset.univ.filter fun l ↦ l < d).biUnion (groupMembers group) := by
    ext a
    simp
  rw [hpart, Finset.card_biUnion (pairwiseDisjoint_groupMembers group _)]
  simp [groupCard_def]

/-- Sum of `groupCard` over all groups equals `Fintype.card α`. -/
lemma sum_groupCard_eq_card (group : α → Fin (n + 1)) :
    ∑ l : Fin (n + 1), groupCard group l = Fintype.card α := by
  classical
  simp only [groupCard_def]
  rw [← Finset.card_biUnion (pairwiseDisjoint_groupMembers group _)]
  rw [← Finset.card_univ]
  congr 1
  ext a
  simp

/-- `aboveMembers group d` and `groupMembers group d` are disjoint. -/
lemma disjoint_aboveMembers_groupMembers (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    Disjoint (aboveMembers group d) (groupMembers group d) := by
  rw [Finset.disjoint_left]
  intro a h₁ h₂
  simp only [mem_aboveMembers, mem_groupMembers] at h₁ h₂
  exact ne_of_gt h₁ h₂

/-- `belowMembers group d` and `groupMembers group d` are disjoint. -/
lemma disjoint_belowMembers_groupMembers (group : α → Fin (n + 1)) (d : Fin (n + 1)) :
    Disjoint (belowMembers group d) (groupMembers group d) := by
  rw [Finset.disjoint_left]
  intro a h₁ h₂
  simp only [mem_belowMembers, mem_groupMembers] at h₁ h₂
  exact ne_of_lt h₁ h₂

private lemma card_inter_aboveMembers [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    (aboveMembers group d ∩ botNeighborFinset G b).card = aboveDeg G group b d := by
  classical
  rw [aboveDeg_def]
  have hpart : aboveMembers group d ∩ botNeighborFinset G b =
      (Finset.univ.filter fun l ↦ d < l).biUnion (groupNeighbors G group b) := by
    ext a
    simp only [Finset.mem_inter, mem_aboveMembers, mem_botNeighborFinset, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_groupNeighbors]
    exact ⟨fun ⟨hd, hadj⟩ ↦ ⟨group a, hd, hadj, rfl⟩,
      fun ⟨l, hd, hadj, hl⟩ ↦ ⟨hl ▸ hd, hadj⟩⟩
  rw [hpart, Finset.card_biUnion]
  · simp [groupDeg_def]
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [mem_groupNeighbors] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

private lemma card_inter_belowMembers [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1)) :
    (belowMembers group d ∩ botNeighborFinset G b).card = belowDeg G group b d := by
  classical
  rw [belowDeg_def]
  have hpart : belowMembers group d ∩ botNeighborFinset G b =
      (Finset.univ.filter fun l ↦ l < d).biUnion (groupNeighbors G group b) := by
    ext a
    simp only [Finset.mem_inter, mem_belowMembers, mem_botNeighborFinset, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_groupNeighbors]
    exact ⟨fun ⟨hd, hadj⟩ ↦ ⟨group a, hd, hadj, rfl⟩,
      fun ⟨l, hd, hadj, hl⟩ ↦ ⟨hl ▸ hd, hadj⟩⟩
  rw [hpart, Finset.card_biUnion]
  · simp [groupDeg_def]
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [mem_groupNeighbors] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- Lost neighbors under `aboveMembers group d ∪ S_d` split cleanly into `aboveDeg` plus
`S_d ∩ groupNeighbors`. -/
lemma card_lostNeighbors_aboveMembers_union [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1))
    {S_d : Finset α} (hS : S_d ⊆ groupMembers group d) :
    (lostNeighbors G (aboveMembers group d ∪ S_d) b).card =
      aboveDeg G group b d + (S_d ∩ groupNeighbors G group b d).card := by
  rw [lostNeighbors_def, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
  · rw [card_inter_aboveMembers]
    congr 2
    ext a
    simp only [Finset.mem_inter, mem_botNeighborFinset, mem_groupNeighbors]
    exact ⟨fun ⟨haS, hadj⟩ ↦ ⟨haS, hadj, (mem_groupMembers group d a).mp (hS haS)⟩,
      fun ⟨haS, hadj, _⟩ ↦ ⟨haS, hadj⟩⟩
  · rw [Finset.disjoint_left]
    intro a h₁ h₂
    have ha₁ := (Finset.mem_inter.mp h₁).1
    have ha₂ := hS (Finset.mem_inter.mp h₂).1
    exact (Finset.disjoint_left.mp (disjoint_aboveMembers_groupMembers group d)) ha₁ ha₂

/-- Lost neighbors under `belowMembers group d ∪ S_d` split cleanly into `belowDeg` plus
`S_d ∩ groupNeighbors`. -/
lemma card_lostNeighbors_belowMembers_union [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (b : β) (d : Fin (n + 1))
    {S_d : Finset α} (hS : S_d ⊆ groupMembers group d) :
    (lostNeighbors G (belowMembers group d ∪ S_d) b).card =
      belowDeg G group b d + (S_d ∩ groupNeighbors G group b d).card := by
  rw [lostNeighbors_def, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
  · rw [card_inter_belowMembers]
    congr 2
    ext a
    simp only [Finset.mem_inter, mem_botNeighborFinset, mem_groupNeighbors]
    exact ⟨fun ⟨haS, hadj⟩ ↦ ⟨haS, hadj, (mem_groupMembers group d a).mp (hS haS)⟩,
      fun ⟨haS, hadj, _⟩ ↦ ⟨haS, hadj⟩⟩
  · rw [Finset.disjoint_left]
    intro a h₁ h₂
    have ha₁ := (Finset.mem_inter.mp h₁).1
    have ha₂ := hS (Finset.mem_inter.mp h₂).1
    exact (Finset.disjoint_left.mp (disjoint_belowMembers_groupMembers group d)) ha₁ ha₂

end GroupPartition

section TargetedExtinction

variable {α β : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Subsets of `φ_d` species in group `d` that drive secondary species `b` extinct under
descending group removal. -/
def targetedDescSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) : Finset (Finset α) :=
  ((groupMembers group d).powersetCard φ_d).filter fun S_d ↦
    thresh b ≤ (lostNeighbors G (aboveMembers group d ∪ S_d) b).card

/-- Membership characterization for `targetedDescSubsets`. -/
@[simp] lemma mem_targetedDescSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) (S_d : Finset α) :
    S_d ∈ targetedDescSubsets G group thresh d φ_d b ↔
      S_d ⊆ groupMembers group d ∧ S_d.card = φ_d ∧
        isExtinctUnder G thresh (aboveMembers group d ∪ S_d) b := by
  simp [targetedDescSubsets, Finset.mem_powersetCard, isExtinctUnder_iff, and_assoc]

/-- Extinction probability of secondary species `b` when removing `φ_d` species from group `d`
in descending group order. -/
noncomputable def targetedDescExtinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) : ℝ :=
  ((targetedDescSubsets G group thresh d φ_d b).card : ℝ) / ((groupCard group d).choose φ_d : ℝ)

/-- Unfolding lemma for `targetedDescExtinctProb`. -/
lemma targetedDescExtinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) :
    targetedDescExtinctProb G group thresh d φ_d b =
      ((targetedDescSubsets G group thresh d φ_d b).card : ℝ) /
        ((groupCard group d).choose φ_d : ℝ) := by
  unfold targetedDescExtinctProb; rfl

/-- Subsets of `φ_d` species in group `d` that drive secondary species `b` extinct under
ascending group removal. -/
def targetedAscSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) : Finset (Finset α) :=
  ((groupMembers group d).powersetCard φ_d).filter fun S_d ↦
    thresh b ≤ (lostNeighbors G (belowMembers group d ∪ S_d) b).card

/-- Membership characterization for `targetedAscSubsets`. -/
@[simp] lemma mem_targetedAscSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) (S_d : Finset α) :
    S_d ∈ targetedAscSubsets G group thresh d φ_d b ↔
      S_d ⊆ groupMembers group d ∧ S_d.card = φ_d ∧
        isExtinctUnder G thresh (belowMembers group d ∪ S_d) b := by
  simp [targetedAscSubsets, Finset.mem_powersetCard, isExtinctUnder_iff, and_assoc]

/-- Extinction probability of secondary species `b` when removing `φ_d` species from group `d`
in ascending group order. -/
noncomputable def targetedAscExtinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) : ℝ :=
  ((targetedAscSubsets G group thresh d φ_d b).card : ℝ) / ((groupCard group d).choose φ_d : ℝ)

/-- Unfolding lemma for `targetedAscExtinctProb`. -/
lemma targetedAscExtinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    (φ_d : ℕ) (b : β) :
    targetedAscExtinctProb G group thresh d φ_d b =
      ((targetedAscSubsets G group thresh d φ_d b).card : ℝ) /
        ((groupCard group d).choose φ_d : ℝ) := by
  unfold targetedAscExtinctProb; rfl

/-- Exact 3-branch extinction probability for descending group removal, with the repaired
hypergeometric sum in the middle branch. -/
theorem targetedDesc_extinctProb_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    {φ_d : ℕ} (hφ : φ_d ≤ groupCard group d) (b : β) :
    targetedDescExtinctProb G group thresh d φ_d b =
      if atOrAboveDeg G group b d < thresh b ∨
          φ_d < thresh b - aboveDeg G group b d then 0
      else if aboveDeg G group b d < thresh b then
        ∑ j ∈ Finset.Icc (thresh b - aboveDeg G group b d) (min (groupDeg G group b d) φ_d),
          ((groupDeg G group b d).choose j : ℝ) *
            ((groupCard group d - groupDeg G group b d).choose (φ_d - j) : ℝ) /
            ((groupCard group d).choose φ_d : ℝ)
      else 1 := by
  have hpos : (0 : ℝ) < ((groupCard group d).choose φ_d : ℝ) := by
    exact_mod_cast Nat.choose_pos hφ
  have hne : ((groupCard group d).choose φ_d : ℝ) ≠ 0 := hpos.ne'
  rw [targetedDescExtinctProb_def]
  have hAt := atOrAboveDeg_eq_aboveDeg_add G group b d
  by_cases hzero : atOrAboveDeg G group b d < thresh b ∨ φ_d < thresh b - aboveDeg G group b d
  · simp only [hzero, ↓reduceIte]
    have hempty : targetedDescSubsets G group thresh d φ_d b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S_d hS
      rw [mem_targetedDescSubsets] at hS
      rcases hS with ⟨hSub, hCard, hExt⟩
      rw [isExtinctUnder_iff, card_lostNeighbors_aboveMembers_union G group b d hSub] at hExt
      have hle1 : (S_d ∩ groupNeighbors G group b d).card ≤ groupDeg G group b d := by
        rw [groupDeg_def]
        exact Finset.card_le_card Finset.inter_subset_right
      have hle2 : (S_d ∩ groupNeighbors G group b d).card ≤ φ_d :=
        hCard ▸ Finset.card_le_card Finset.inter_subset_left
      omega
    simp [hempty]
  · simp only [hzero, ↓reduceIte]
    push Not at hzero
    by_cases hmid : aboveDeg G group b d < thresh b
    · simp only [hmid, ↓reduceIte]
      have hfilter : targetedDescSubsets G group thresh d φ_d b =
          ((groupMembers group d).powersetCard φ_d).filter fun S_d ↦
            thresh b - aboveDeg G group b d ≤ (S_d ∩ groupNeighbors G group b d).card := by
        ext S_d
        simp only [mem_targetedDescSubsets, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hSub, hCard, hExt⟩
          rw [isExtinctUnder_iff, card_lostNeighbors_aboveMembers_union G group b d hSub] at hExt
          exact ⟨⟨hSub, hCard⟩, by omega⟩
        · rintro ⟨⟨hSub, hCard⟩, hLe⟩
          refine ⟨hSub, hCard, ?_⟩
          rw [isExtinctUnder_iff, card_lostNeighbors_aboveMembers_union G group b d hSub]
          omega
      rw [hfilter, card_powersetCard_filter_inter_ge (groupMembers group d)
        (groupNeighbors G group b d) (groupNeighbors_subset_groupMembers G group b d) φ_d
        (thresh b - aboveDeg G group b d)]
      rw [← groupCard_def, ← groupDeg_def, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_mul]
    · simp only [hmid, ↓reduceIte]
      have hge : thresh b ≤ aboveDeg G group b d := Nat.le_of_not_lt hmid
      have hfull : targetedDescSubsets G group thresh d φ_d b =
          (groupMembers group d).powersetCard φ_d := by
        ext S_d
        simp only [mem_targetedDescSubsets, Finset.mem_powersetCard]
        refine ⟨fun ⟨hSub, hCard, _⟩ ↦ ⟨hSub, hCard⟩, fun ⟨hSub, hCard⟩ ↦ ⟨hSub, hCard, ?_⟩⟩
        rw [isExtinctUnder_iff, card_lostNeighbors_aboveMembers_union G group b d hSub]
        omega
      rw [hfull, Finset.card_powersetCard, ← groupCard_def, div_self hne]

/-- Exact 3-branch extinction probability for ascending group removal, with the repaired
hypergeometric sum in the middle branch. -/
theorem targetedAsc_extinctProb_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    {φ_d : ℕ} (hφ : φ_d ≤ groupCard group d) (b : β) :
    targetedAscExtinctProb G group thresh d φ_d b =
      if atOrBelowDeg G group b d < thresh b ∨
          φ_d < thresh b - belowDeg G group b d then 0
      else if belowDeg G group b d < thresh b then
        ∑ j ∈ Finset.Icc (thresh b - belowDeg G group b d) (min (groupDeg G group b d) φ_d),
          ((groupDeg G group b d).choose j : ℝ) *
            ((groupCard group d - groupDeg G group b d).choose (φ_d - j) : ℝ) /
            ((groupCard group d).choose φ_d : ℝ)
      else 1 := by
  have hpos : (0 : ℝ) < ((groupCard group d).choose φ_d : ℝ) := by
    exact_mod_cast Nat.choose_pos hφ
  have hne : ((groupCard group d).choose φ_d : ℝ) ≠ 0 := hpos.ne'
  rw [targetedAscExtinctProb_def]
  have hAt := atOrBelowDeg_eq_belowDeg_add G group b d
  by_cases hzero : atOrBelowDeg G group b d < thresh b ∨ φ_d < thresh b - belowDeg G group b d
  · simp only [hzero, ↓reduceIte]
    have hempty : targetedAscSubsets G group thresh d φ_d b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S_d hS
      rw [mem_targetedAscSubsets] at hS
      rcases hS with ⟨hSub, hCard, hExt⟩
      rw [isExtinctUnder_iff, card_lostNeighbors_belowMembers_union G group b d hSub] at hExt
      have hle1 : (S_d ∩ groupNeighbors G group b d).card ≤ groupDeg G group b d := by
        rw [groupDeg_def]
        exact Finset.card_le_card Finset.inter_subset_right
      have hle2 : (S_d ∩ groupNeighbors G group b d).card ≤ φ_d :=
        hCard ▸ Finset.card_le_card Finset.inter_subset_left
      omega
    simp [hempty]
  · simp only [hzero, ↓reduceIte]
    push Not at hzero
    by_cases hmid : belowDeg G group b d < thresh b
    · simp only [hmid, ↓reduceIte]
      have hfilter : targetedAscSubsets G group thresh d φ_d b =
          ((groupMembers group d).powersetCard φ_d).filter fun S_d ↦
            thresh b - belowDeg G group b d ≤ (S_d ∩ groupNeighbors G group b d).card := by
        ext S_d
        simp only [mem_targetedAscSubsets, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hSub, hCard, hExt⟩
          rw [isExtinctUnder_iff, card_lostNeighbors_belowMembers_union G group b d hSub] at hExt
          exact ⟨⟨hSub, hCard⟩, by omega⟩
        · rintro ⟨⟨hSub, hCard⟩, hLe⟩
          refine ⟨hSub, hCard, ?_⟩
          rw [isExtinctUnder_iff, card_lostNeighbors_belowMembers_union G group b d hSub]
          omega
      rw [hfilter, card_powersetCard_filter_inter_ge (groupMembers group d)
        (groupNeighbors G group b d) (groupNeighbors_subset_groupMembers G group b d) φ_d
        (thresh b - belowDeg G group b d)]
      rw [← groupCard_def, ← groupDeg_def, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_mul]
    · simp only [hmid, ↓reduceIte]
      have hge : thresh b ≤ belowDeg G group b d := Nat.le_of_not_lt hmid
      have hfull : targetedAscSubsets G group thresh d φ_d b =
          (groupMembers group d).powersetCard φ_d := by
        ext S_d
        simp only [mem_targetedAscSubsets, Finset.mem_powersetCard]
        refine ⟨fun ⟨hSub, hCard, _⟩ ↦ ⟨hSub, hCard⟩, fun ⟨hSub, hCard⟩ ↦ ⟨hSub, hCard, ?_⟩⟩
        rw [isExtinctUnder_iff, card_lostNeighbors_belowMembers_union G group b d hSub]
        omega
      rw [hfull, Finset.card_powersetCard, ← groupCard_def, div_self hne]

/-- Under full neighbor loss (`thresh b = secDeg G b`), `j_d = k_d` in the middle branch, so
the paper's literal single-term descending formula holds verbatim. -/
theorem targetedDesc_extinctProb_fullLoss_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (d : Fin (n + 1))
    {φ_d : ℕ} (hφ : φ_d ≤ groupCard group d) (b : β) :
    targetedDescExtinctProb G group (secDeg G) d φ_d b =
      if atOrAboveDeg G group b d < secDeg G b ∨
          φ_d < secDeg G b - aboveDeg G group b d then 0
      else if aboveDeg G group b d < secDeg G b then
        ((groupDeg G group b d).choose (secDeg G b - aboveDeg G group b d) : ℝ) *
          ((groupCard group d - groupDeg G group b d).choose
            (φ_d - (secDeg G b - aboveDeg G group b d)) : ℝ) /
          ((groupCard group d).choose φ_d : ℝ)
      else 1 := by
  rw [targetedDesc_extinctProb_eq G group (secDeg G) d hφ b]
  have hsum := aboveDeg_add_groupDeg_add_belowDeg G group b d
  have hAt := atOrAboveDeg_eq_aboveDeg_add G group b d
  split_ifs with h1 h2
  · rfl
  · push Not at h1
    have hj : secDeg G b - aboveDeg G group b d = groupDeg G group b d := by omega
    have hmin : min (groupDeg G group b d) φ_d = groupDeg G group b d :=
      min_eq_left (by omega)
    rw [hj, hmin, Finset.Icc_self, Finset.sum_singleton]
  · rfl

/-- Under full neighbor loss (`thresh b = secDeg G b`), `j_d = k_d` in the middle branch, so
the paper's literal single-term ascending formula holds verbatim. -/
theorem targetedAsc_extinctProb_fullLoss_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (d : Fin (n + 1))
    {φ_d : ℕ} (hφ : φ_d ≤ groupCard group d) (b : β) :
    targetedAscExtinctProb G group (secDeg G) d φ_d b =
      if atOrBelowDeg G group b d < secDeg G b ∨
          φ_d < secDeg G b - belowDeg G group b d then 0
      else if belowDeg G group b d < secDeg G b then
        ((groupDeg G group b d).choose (secDeg G b - belowDeg G group b d) : ℝ) *
          ((groupCard group d - groupDeg G group b d).choose
            (φ_d - (secDeg G b - belowDeg G group b d)) : ℝ) /
          ((groupCard group d).choose φ_d : ℝ)
      else 1 := by
  rw [targetedAsc_extinctProb_eq G group (secDeg G) d hφ b]
  have hsum := aboveDeg_add_groupDeg_add_belowDeg G group b d
  have hAt := atOrBelowDeg_eq_belowDeg_add G group b d
  split_ifs with h1 h2
  · rfl
  · push Not at h1
    have hj : secDeg G b - belowDeg G group b d = groupDeg G group b d := by omega
    have hmin : min (groupDeg G group b d) φ_d = groupDeg G group b d :=
      min_eq_left (by omega)
    rw [hj, hmin, Finset.Icc_self, Finset.sum_singleton]
  · rfl

/-- Counterexample showing that for partial thresholds (`thresh b < secDeg G b`), the paper's
literal single-term descending middle branch evaluates to `2 / 3` whereas the true extinction
probability is `5 / 6`. -/
theorem targetedDesc_literal_counterexample :
    let adj : Fin 4 → Fin 1 → Prop := fun a _ ↦ a.val < 2
    let G : BipartiteGraph (Fin 4) (Fin 1) := BipartiteGraph.ofAdj adj
    let group : Fin 4 → Fin 1 := fun _ ↦ 0
    let thresh : Fin 1 → ℕ := fun _ ↦ 1
    let N_d := groupCard group 0
    let k_d := groupDeg G group 0 0
    let j_d := thresh 0 - aboveDeg G group 0 0
    aboveDeg G group 0 0 < thresh 0 ∧ thresh 0 ≤ atOrAboveDeg G group 0 0 ∧ j_d ≤ 2 ∧
      targetedDescExtinctProb G group thresh 0 2 0 = 5 / 6 ∧
      ((k_d.choose j_d : ℝ) * ((N_d - k_d).choose (2 - j_d) : ℝ) /
        (N_d.choose 2 : ℝ)) = 2 / 3 ∧
      targetedDescExtinctProb G group thresh 0 2 0 ≠
        ((k_d.choose j_d : ℝ) * ((N_d - k_d).choose (2 - j_d) : ℝ) /
          (N_d.choose 2 : ℝ)) := by
  intro adj G group thresh N_d k_d j_d
  have hN : N_d = 4 := by
    simp [N_d, groupCard_def, groupMembers_def, group]
  have hgn : groupNeighbors G group 0 0 = {0, 1} := by
    ext a
    simp only [mem_groupNeighbors, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> simp [G, adj, group]
  have hk : k_d = 2 := by
    simp [k_d, groupDeg_def, hgn]
  have ha : aboveDeg G group 0 0 = 0 := by
    rw [aboveDeg_def]
    have hempty : (Finset.univ.filter fun l : Fin 1 ↦ (0 : Fin 1) < l) = ∅ := by decide
    simp [hempty]
  have hAt : atOrAboveDeg G group 0 0 = 2 := by
    rw [atOrAboveDeg_eq_aboveDeg_add, ha, zero_add]
    exact hk
  have hj : j_d = 1 := by simp [j_d, thresh, ha]
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hprob : targetedDescExtinctProb G group thresh 0 2 0 = 5 / 6 := by
    rw [targetedDesc_extinctProb_eq G group thresh 0 (by change 2 ≤ N_d; omega)]
    rw [show thresh 0 = 1 from rfl, ha, hAt]
    change ∑ j ∈ Finset.Icc 1 (min k_d 2),
      (k_d.choose j : ℝ) * ((N_d - k_d).choose (2 - j) : ℝ) / (N_d.choose 2 : ℝ) = 5 / 6
    rw [hN, hk]
    norm_num [Finset.sum_Icc_succ_top, hc42]
  have hlit :
      ((k_d.choose j_d : ℝ) * ((N_d - k_d).choose (2 - j_d) : ℝ) /
        (N_d.choose 2 : ℝ)) = 2 / 3 := by
    rw [hN, hk, hj, hc42]
    norm_num
  refine ⟨by omega, by omega, by omega, hprob, hlit, ?_⟩
  rw [hprob, hlit]
  norm_num

/-- Counterexample showing that for partial thresholds (`thresh b < secDeg G b`), the paper's
literal single-term ascending middle branch evaluates to `2 / 3` whereas the true extinction
probability is `5 / 6`. -/
theorem targetedAsc_literal_counterexample :
    let adj : Fin 4 → Fin 1 → Prop := fun a _ ↦ a.val < 2
    let G : BipartiteGraph (Fin 4) (Fin 1) := BipartiteGraph.ofAdj adj
    let group : Fin 4 → Fin 1 := fun _ ↦ 0
    let thresh : Fin 1 → ℕ := fun _ ↦ 1
    let N_d := groupCard group 0
    let k_d := groupDeg G group 0 0
    let j_d := thresh 0 - belowDeg G group 0 0
    belowDeg G group 0 0 < thresh 0 ∧ thresh 0 ≤ atOrBelowDeg G group 0 0 ∧ j_d ≤ 2 ∧
      targetedAscExtinctProb G group thresh 0 2 0 = 5 / 6 ∧
      ((k_d.choose j_d : ℝ) * ((N_d - k_d).choose (2 - j_d) : ℝ) /
        (N_d.choose 2 : ℝ)) = 2 / 3 ∧
      targetedAscExtinctProb G group thresh 0 2 0 ≠
        ((k_d.choose j_d : ℝ) * ((N_d - k_d).choose (2 - j_d) : ℝ) /
          (N_d.choose 2 : ℝ)) := by
  intro adj G group thresh N_d k_d j_d
  have hN : N_d = 4 := by
    simp [N_d, groupCard_def, groupMembers_def, group]
  have hgn : groupNeighbors G group 0 0 = {0, 1} := by
    ext a
    simp only [mem_groupNeighbors, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> simp [G, adj, group]
  have hk : k_d = 2 := by
    simp [k_d, groupDeg_def, hgn]
  have hb : belowDeg G group 0 0 = 0 := by
    rw [belowDeg_def]
    simp
  have hAt : atOrBelowDeg G group 0 0 = 2 := by
    rw [atOrBelowDeg_eq_belowDeg_add, hb, zero_add]
    exact hk
  have hj : j_d = 1 := by simp [j_d, thresh, hb]
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hprob : targetedAscExtinctProb G group thresh 0 2 0 = 5 / 6 := by
    rw [targetedAsc_extinctProb_eq G group thresh 0 (by change 2 ≤ N_d; omega)]
    rw [show thresh 0 = 1 from rfl, hb, hAt]
    change ∑ j ∈ Finset.Icc 1 (min k_d 2),
      (k_d.choose j : ℝ) * ((N_d - k_d).choose (2 - j) : ℝ) / (N_d.choose 2 : ℝ) = 5 / 6
    rw [hN, hk]
    norm_num [Finset.sum_Icc_succ_top, hc42]
  have hlit :
      ((k_d.choose j_d : ℝ) * ((N_d - k_d).choose (2 - j_d) : ℝ) /
        (N_d.choose 2 : ℝ)) = 2 / 3 := by
    rw [hN, hk, hj, hc42]
    norm_num
  refine ⟨by omega, by omega, by omega, hprob, hlit, ?_⟩
  rw [hprob, hlit]
  norm_num

end TargetedExtinction

end Papers.arxiv_2306_15428
