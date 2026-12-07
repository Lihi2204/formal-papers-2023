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

public import Papers.arxiv_2306_15428.TargetedExtinction

/-!
# Targeted Extinction Survival Curves and Figure 5

Step-indexed ascending and descending targeted removal ensembles, equivalence with per-group
extinction formulas on active intervals, degree-ordered targeting (`degGroup`), and the concrete
Figure 5 counterexample (`fig5Graph`) showing ascending degree removal can yield lower robustness
than descending degree removal (`\label{fig:eco_scheme}`, `main.tex:209-222`).

## Main declarations

- `targetedAscEnsemble`, `targetedDescEnsemble`: downward- and upward-closed primary removal
  ensembles under an ordered partition `group : α → Fin (n + 1)`.
- `targetedAscStepExtinctProb`, `targetedDescStepExtinctProb`, `targetedAscAvgSurviveProb`,
  `targetedDescAvgSurviveProb`: step-indexed targeted extinction and survival curves.
- `targetedAscStepExtinctProb_eq`, `targetedDescStepExtinctProb_eq`: bridge to
  `targetedAscExtinctProb` and `targetedDescExtinctProb` on each active group interval.
- `degGroup`, `degAscSurviveCurve`, `degDescSurviveCurve`, `fig5Graph`: Figure 5 network and
  `fig5_asc_robustnessMean_lt_desc`, `fig5_asc_robustnessPaper_lt_desc`.

## Source correspondence

From `main.tex` (`arXiv:2306.15428v2`), Section 4 (lines 209-222,
Figure 5 `\label{fig:eco_scheme}`, `high_low_example.png`).

## Formalization Notes

None for these curve and counterexample constructions; see `TargetedExtinction.lean` and
`README.md#formalization-notes` for the middle-branch sum omission in `\label{eq:high_degree}` and
`\label{eq:low_degree}`.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section TargetedCurvesAndFig5

variable {α β : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Ensemble of `φ`-element primary subsets downward-closed with respect to `group`
(ascending removal order). -/
def targetedAscEnsemble (group : α → Fin (n + 1)) (φ : ℕ) : Finset (Finset α) :=
  (Finset.univ.powersetCard φ).filter fun S ↦ ∀ a ∈ S, ∀ a', group a' < group a → a' ∈ S

/-- Ensemble of `φ`-element primary subsets upward-closed with respect to `group`
(descending removal order). -/
def targetedDescEnsemble (group : α → Fin (n + 1)) (φ : ℕ) : Finset (Finset α) :=
  (Finset.univ.powersetCard φ).filter fun S ↦ ∀ a ∈ S, ∀ a', group a < group a' → a' ∈ S

/-- Extinction probability of `b` at total removal count `φ` under ascending group order. -/
noncomputable def targetedAscStepExtinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) (b : β) : ℝ :=
  (((targetedAscEnsemble group φ).filter fun S ↦
      thresh b ≤ (lostNeighbors G S b).card).card : ℝ) /
    ((targetedAscEnsemble group φ).card : ℝ)

/-- Extinction probability of `b` at total removal count `φ` under descending group order. -/
noncomputable def targetedDescStepExtinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) (b : β) : ℝ :=
  (((targetedDescEnsemble group φ).filter fun S ↦
      thresh b ≤ (lostNeighbors G S b).card).card : ℝ) /
    ((targetedDescEnsemble group φ).card : ℝ)

/-- Average survival probability at total removal count `φ` under ascending group order. -/
noncomputable def targetedAscAvgSurviveProb [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) : ℝ :=
  (∑ b : β, (1 - targetedAscStepExtinctProb G group thresh φ b)) / (Fintype.card β : ℝ)

/-- Average survival probability at total removal count `φ` under descending group order. -/
noncomputable def targetedDescAvgSurviveProb [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) : ℝ :=
  (∑ b : β, (1 - targetedDescStepExtinctProb G group thresh φ b)) / (Fintype.card β : ℝ)

/-- Unfolding lemma for `targetedAscStepExtinctProb`. -/
lemma targetedAscStepExtinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) (b : β) :
    targetedAscStepExtinctProb G group thresh φ b =
      (((targetedAscEnsemble group φ).filter fun S ↦
          thresh b ≤ (lostNeighbors G S b).card).card : ℝ) /
        ((targetedAscEnsemble group φ).card : ℝ) := by
  unfold targetedAscStepExtinctProb; rfl

/-- Unfolding lemma for `targetedDescStepExtinctProb`. -/
lemma targetedDescStepExtinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) (b : β) :
    targetedDescStepExtinctProb G group thresh φ b =
      (((targetedDescEnsemble group φ).filter fun S ↦
          thresh b ≤ (lostNeighbors G S b).card).card : ℝ) /
        ((targetedDescEnsemble group φ).card : ℝ) := by
  unfold targetedDescStepExtinctProb; rfl

/-- Unfolding lemma for `targetedAscAvgSurviveProb`. -/
lemma targetedAscAvgSurviveProb_def [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) :
    targetedAscAvgSurviveProb G group thresh φ =
      (∑ b : β, (1 - targetedAscStepExtinctProb G group thresh φ b)) / (Fintype.card β : ℝ) := by
  unfold targetedAscAvgSurviveProb; rfl

/-- Unfolding lemma for `targetedDescAvgSurviveProb`. -/
lemma targetedDescAvgSurviveProb_def [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (group : α → Fin (n + 1)) (thresh : β → ℕ) (φ : ℕ) :
    targetedDescAvgSurviveProb G group thresh φ =
      (∑ b : β, (1 - targetedDescStepExtinctProb G group thresh φ b)) / (Fintype.card β : ℝ) := by
  unfold targetedDescAvgSurviveProb; rfl

private lemma targetedAscEnsemble_eq_image (group : α → Fin (n + 1)) (d : Fin (n + 1))
    {φ : ℕ} (hlo : belowCount group d ≤ φ)
    (hhi : φ < belowCount group d + groupCard group d) :
    targetedAscEnsemble group φ =
      ((groupMembers group d).powersetCard (φ - belowCount group d)).image
        (fun S_d ↦ belowMembers group d ∪ S_d) := by
  ext S
  simp only [targetedAscEnsemble, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hcard, hdown⟩
    have hsub_below : belowMembers group d ⊆ S := by
      intro a₀ ha₀
      by_contra ha₀n
      have hsub : S ⊆ belowMembers group d \ {a₀} := by
        intro a ha
        simp only [Finset.mem_sdiff, mem_belowMembers, Finset.mem_singleton]
        refine ⟨?_, fun heq ↦ ha₀n (heq ▸ ha)⟩
        by_contra hge
        have hlt : group a₀ < group a :=
          lt_of_lt_of_le ((mem_belowMembers group d a₀).mp ha₀) (not_lt.mp hge)
        exact ha₀n (hdown a ha a₀ hlt)
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₀),
        Finset.card_singleton, ← belowCount_def] at hcard_le
      have hpos : 0 < belowCount group d := by
        rw [belowCount_def]
        exact Finset.card_pos.mpr ⟨a₀, ha₀⟩
      omega
    have hsub_union : S ⊆ belowMembers group d ∪ groupMembers group d := by
      intro a₁ ha₁
      by_contra ha₁n
      simp only [Finset.mem_union, mem_belowMembers, mem_groupMembers, not_or] at ha₁n
      have hgt : d < group a₁ := lt_of_le_of_ne (not_lt.mp ha₁n.1) (Ne.symm ha₁n.2)
      have hall : belowMembers group d ∪ groupMembers group d ⊆ S := by
        intro a ha
        simp only [Finset.mem_union, mem_belowMembers, mem_groupMembers] at ha
        exact hdown a₁ ha₁ a (Or.elim ha (fun h ↦ h.trans hgt) (fun h ↦ h ▸ hgt))
      have hcard_le := Finset.card_le_card hall
      rw [Finset.card_union_of_disjoint (disjoint_belowMembers_groupMembers group d),
        ← belowCount_def, ← groupCard_def] at hcard_le
      omega
    have hun : S = belowMembers group d ∪ (S ∩ groupMembers group d) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro ha
        rcases Finset.mem_union.mp (hsub_union ha) with hb | hg
        · exact Or.inl hb
        · exact Or.inr ⟨ha, hg⟩
      · rintro (hb | ⟨ha, _⟩)
        · exact hsub_below hb
        · exact ha
    refine ⟨S ∩ groupMembers group d, ⟨Finset.inter_subset_right, ?_⟩, hun.symm⟩
    have hdisj : Disjoint (belowMembers group d) (S ∩ groupMembers group d) :=
      (disjoint_belowMembers_groupMembers group d).mono_right Finset.inter_subset_right
    have hsc : S.card = belowCount group d + (S ∩ groupMembers group d).card := by
      conv_lhs => rw [hun]
      rw [Finset.card_union_of_disjoint hdisj, belowCount_def]
    omega
  · rintro ⟨S_d, ⟨hS_d, hcard_d⟩, rfl⟩
    have hdisj : Disjoint (belowMembers group d) S_d :=
      (disjoint_belowMembers_groupMembers group d).mono_right hS_d
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, ← belowCount_def]
      omega
    · intro a ha a' hlt
      simp only [Finset.mem_union] at ha ⊢
      refine Or.inl ?_
      rw [mem_belowMembers]
      rcases ha with ha | ha
      · exact hlt.trans ((mem_belowMembers group d a).mp ha)
      · exact ((mem_groupMembers group d a).mp (hS_d ha)) ▸ hlt

private lemma targetedDescEnsemble_eq_image (group : α → Fin (n + 1)) (d : Fin (n + 1))
    {φ : ℕ} (hlo : aboveCount group d ≤ φ)
    (hhi : φ < aboveCount group d + groupCard group d) :
    targetedDescEnsemble group φ =
      ((groupMembers group d).powersetCard (φ - aboveCount group d)).image
        (fun S_d ↦ aboveMembers group d ∪ S_d) := by
  ext S
  simp only [targetedDescEnsemble, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hcard, hup⟩
    have hsub_above : aboveMembers group d ⊆ S := by
      intro a₀ ha₀
      by_contra ha₀n
      have hsub : S ⊆ aboveMembers group d \ {a₀} := by
        intro a ha
        simp only [Finset.mem_sdiff, mem_aboveMembers, Finset.mem_singleton]
        refine ⟨?_, fun heq ↦ ha₀n (heq ▸ ha)⟩
        by_contra hle
        have hlt : group a < group a₀ :=
          lt_of_le_of_lt (not_lt.mp hle) ((mem_aboveMembers group d a₀).mp ha₀)
        exact ha₀n (hup a ha a₀ hlt)
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₀),
        Finset.card_singleton, ← aboveCount_def] at hcard_le
      have hpos : 0 < aboveCount group d := by
        rw [aboveCount_def]
        exact Finset.card_pos.mpr ⟨a₀, ha₀⟩
      omega
    have hsub_union : S ⊆ aboveMembers group d ∪ groupMembers group d := by
      intro a₁ ha₁
      by_contra ha₁n
      simp only [Finset.mem_union, mem_aboveMembers, mem_groupMembers, not_or] at ha₁n
      have hlt : group a₁ < d := lt_of_le_of_ne (not_lt.mp ha₁n.1) ha₁n.2
      have hall : aboveMembers group d ∪ groupMembers group d ⊆ S := by
        intro a ha
        simp only [Finset.mem_union, mem_aboveMembers, mem_groupMembers] at ha
        exact hup a₁ ha₁ a (Or.elim ha (fun h ↦ hlt.trans h) (fun h ↦ h ▸ hlt))
      have hcard_le := Finset.card_le_card hall
      rw [Finset.card_union_of_disjoint (disjoint_aboveMembers_groupMembers group d),
        ← aboveCount_def, ← groupCard_def] at hcard_le
      omega
    have hun : S = aboveMembers group d ∪ (S ∩ groupMembers group d) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro ha
        rcases Finset.mem_union.mp (hsub_union ha) with hb | hg
        · exact Or.inl hb
        · exact Or.inr ⟨ha, hg⟩
      · rintro (hb | ⟨ha, _⟩)
        · exact hsub_above hb
        · exact ha
    refine ⟨S ∩ groupMembers group d, ⟨Finset.inter_subset_right, ?_⟩, hun.symm⟩
    have hdisj : Disjoint (aboveMembers group d) (S ∩ groupMembers group d) :=
      (disjoint_aboveMembers_groupMembers group d).mono_right Finset.inter_subset_right
    have hsc : S.card = aboveCount group d + (S ∩ groupMembers group d).card := by
      conv_lhs => rw [hun]
      rw [Finset.card_union_of_disjoint hdisj, aboveCount_def]
    omega
  · rintro ⟨S_d, ⟨hS_d, hcard_d⟩, rfl⟩
    have hdisj : Disjoint (aboveMembers group d) S_d :=
      (disjoint_aboveMembers_groupMembers group d).mono_right hS_d
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, ← aboveCount_def]
      omega
    · intro a ha a' hlt
      simp only [Finset.mem_union] at ha ⊢
      refine Or.inl ?_
      rw [mem_aboveMembers]
      rcases ha with ha | ha
      · exact ((mem_aboveMembers group d a).mp ha).trans hlt
      · exact ((mem_groupMembers group d a).mp (hS_d ha)) ▸ hlt

/-- When `φ` lies in the active interval of group `d`, the step-indexed ascending extinction
probability equals `targetedAscExtinctProb` at `φ - belowCount group d`. -/
theorem targetedAscStepExtinctProb_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    {φ : ℕ} (hlo : belowCount group d ≤ φ)
    (hhi : φ < belowCount group d + groupCard group d) (b : β) :
    targetedAscStepExtinctProb G group thresh φ b =
      targetedAscExtinctProb G group thresh d (φ - belowCount group d) b := by
  rw [targetedAscStepExtinctProb_def, targetedAscExtinctProb_def,
    targetedAscEnsemble_eq_image group d hlo hhi]
  have hinj : ∀ S₁ ∈ (groupMembers group d).powersetCard (φ - belowCount group d),
      ∀ S₂ ∈ (groupMembers group d).powersetCard (φ - belowCount group d),
      belowMembers group d ∪ S₁ = belowMembers group d ∪ S₂ → S₁ = S₂ := by
    intro S₁ h₁ S₂ h₂ heq
    have hsub₁ := (Finset.mem_powersetCard.mp h₁).1
    have hsub₂ := (Finset.mem_powersetCard.mp h₂).1
    have hd₁ := (disjoint_belowMembers_groupMembers group d).mono_right hsub₁
    have hd₂ := (disjoint_belowMembers_groupMembers group d).mono_right hsub₂
    calc S₁ = (belowMembers group d ∪ S₁) \ belowMembers group d :=
          (Finset.union_sdiff_cancel_left hd₁).symm
      _ = (belowMembers group d ∪ S₂) \ belowMembers group d := by rw [heq]
      _ = S₂ := Finset.union_sdiff_cancel_left hd₂
  have hden :
      (((groupMembers group d).powersetCard (φ - belowCount group d)).image
        (fun S_d ↦ belowMembers group d ∪ S_d)).card =
        (groupCard group d).choose (φ - belowCount group d) := by
    rw [Finset.card_image_of_injOn (fun S₁ h₁ S₂ h₂ heq ↦ hinj S₁ h₁ S₂ h₂ heq),
      Finset.card_powersetCard, groupCard_def]
  have hnum :
      ((((groupMembers group d).powersetCard (φ - belowCount group d)).image
        (fun S_d ↦ belowMembers group d ∪ S_d)).filter
          fun S ↦ thresh b ≤ (lostNeighbors G S b).card).card =
        (targetedAscSubsets G group thresh d (φ - belowCount group d) b).card := by
    refine Finset.card_bij (fun S _ ↦ S ∩ groupMembers group d) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard] at hS
      rcases hS with ⟨⟨S_d, ⟨hsub, hcard⟩, rfl⟩, hExt⟩
      have hEq : (belowMembers group d ∪ S_d) ∩ groupMembers group d = S_d := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_belowMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub]
      rw [hEq, mem_targetedAscSubsets, isExtinctUnder_iff]
      exact ⟨hsub, hcard, hExt⟩
    · intro S₁ h₁ S₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard] at h₁ h₂
      rcases h₁ with ⟨⟨S₁', ⟨hsub₁, _⟩, rfl⟩, _⟩
      rcases h₂ with ⟨⟨S₂', ⟨hsub₂, _⟩, rfl⟩, _⟩
      have heq₁ : (belowMembers group d ∪ S₁') ∩ groupMembers group d = S₁' := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_belowMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub₁]
      have heq₂ : (belowMembers group d ∪ S₂') ∩ groupMembers group d = S₂' := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_belowMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub₂]
      rw [heq₁, heq₂] at heq
      rw [heq]
    · intro S_d hS_d
      rw [mem_targetedAscSubsets, isExtinctUnder_iff] at hS_d
      rcases hS_d with ⟨hsub, hcard, hExt⟩
      refine ⟨belowMembers group d ∪ S_d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard]
        exact ⟨⟨S_d, ⟨hsub, hcard⟩, rfl⟩, hExt⟩
      · rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_belowMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub]
  rw [hden, hnum]

/-- When `φ` lies in the active interval of group `d`, the step-indexed descending extinction
probability equals `targetedDescExtinctProb` at `φ - aboveCount group d`. -/
theorem targetedDescStepExtinctProb_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (d : Fin (n + 1))
    {φ : ℕ} (hlo : aboveCount group d ≤ φ)
    (hhi : φ < aboveCount group d + groupCard group d) (b : β) :
    targetedDescStepExtinctProb G group thresh φ b =
      targetedDescExtinctProb G group thresh d (φ - aboveCount group d) b := by
  rw [targetedDescStepExtinctProb_def, targetedDescExtinctProb_def,
    targetedDescEnsemble_eq_image group d hlo hhi]
  have hinj : ∀ S₁ ∈ (groupMembers group d).powersetCard (φ - aboveCount group d),
      ∀ S₂ ∈ (groupMembers group d).powersetCard (φ - aboveCount group d),
      aboveMembers group d ∪ S₁ = aboveMembers group d ∪ S₂ → S₁ = S₂ := by
    intro S₁ h₁ S₂ h₂ heq
    have hsub₁ := (Finset.mem_powersetCard.mp h₁).1
    have hsub₂ := (Finset.mem_powersetCard.mp h₂).1
    have hd₁ := (disjoint_aboveMembers_groupMembers group d).mono_right hsub₁
    have hd₂ := (disjoint_aboveMembers_groupMembers group d).mono_right hsub₂
    calc S₁ = (aboveMembers group d ∪ S₁) \ aboveMembers group d :=
          (Finset.union_sdiff_cancel_left hd₁).symm
      _ = (aboveMembers group d ∪ S₂) \ aboveMembers group d := by rw [heq]
      _ = S₂ := Finset.union_sdiff_cancel_left hd₂
  have hden :
      (((groupMembers group d).powersetCard (φ - aboveCount group d)).image
        (fun S_d ↦ aboveMembers group d ∪ S_d)).card =
        (groupCard group d).choose (φ - aboveCount group d) := by
    rw [Finset.card_image_of_injOn (fun S₁ h₁ S₂ h₂ heq ↦ hinj S₁ h₁ S₂ h₂ heq),
      Finset.card_powersetCard, groupCard_def]
  have hnum :
      ((((groupMembers group d).powersetCard (φ - aboveCount group d)).image
        (fun S_d ↦ aboveMembers group d ∪ S_d)).filter
          fun S ↦ thresh b ≤ (lostNeighbors G S b).card).card =
        (targetedDescSubsets G group thresh d (φ - aboveCount group d) b).card := by
    refine Finset.card_bij (fun S _ ↦ S ∩ groupMembers group d) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard] at hS
      rcases hS with ⟨⟨S_d, ⟨hsub, hcard⟩, rfl⟩, hExt⟩
      have hEq : (aboveMembers group d ∪ S_d) ∩ groupMembers group d = S_d := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_aboveMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub]
      rw [hEq, mem_targetedDescSubsets, isExtinctUnder_iff]
      exact ⟨hsub, hcard, hExt⟩
    · intro S₁ h₁ S₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard] at h₁ h₂
      rcases h₁ with ⟨⟨S₁', ⟨hsub₁, _⟩, rfl⟩, _⟩
      rcases h₂ with ⟨⟨S₂', ⟨hsub₂, _⟩, rfl⟩, _⟩
      have heq₁ : (aboveMembers group d ∪ S₁') ∩ groupMembers group d = S₁' := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_aboveMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub₁]
      have heq₂ : (aboveMembers group d ∪ S₂') ∩ groupMembers group d = S₂' := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_aboveMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub₂]
      rw [heq₁, heq₂] at heq
      rw [heq]
    · intro S_d hS_d
      rw [mem_targetedDescSubsets, isExtinctUnder_iff] at hS_d
      rcases hS_d with ⟨hsub, hcard, hExt⟩
      refine ⟨aboveMembers group d ∪ S_d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard]
        exact ⟨⟨S_d, ⟨hsub, hcard⟩, rfl⟩, hExt⟩
      · rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (disjoint_aboveMembers_groupMembers group d),
          Finset.empty_union, Finset.inter_eq_left.mpr hsub]
  rw [hden, hnum]

/-- At full primary removal `φ = Fintype.card α`, ascending extinction probability checks
`thresh b ≤ secDeg G b`. -/
lemma targetedAscStepExtinctProb_card_univ (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (b : β) :
    targetedAscStepExtinctProb G group thresh (Fintype.card α) b =
      if thresh b ≤ secDeg G b then 1 else 0 := by
  rw [targetedAscStepExtinctProb_def]
  have hens : targetedAscEnsemble group (Fintype.card α) = {Finset.univ} := by
    ext S
    simp only [targetedAscEnsemble, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _⟩
      exact Finset.eq_univ_of_card S hcard
    · rintro rfl
      exact ⟨Finset.card_univ, fun _ _ a' _ ↦ Finset.mem_univ a'⟩
  have hext : thresh b ≤ (lostNeighbors G (Finset.univ : Finset α) b).card ↔
      thresh b ≤ secDeg G b := by
    rw [lostNeighbors_def, Finset.univ_inter, secDeg_def]
  rw [hens, Finset.filter_singleton, Finset.card_singleton]
  by_cases h2 : thresh b ≤ secDeg G b
  · have h1 : thresh b ≤ (lostNeighbors G (Finset.univ : Finset α) b).card := hext.mpr h2
    simp [h1, h2]
  · have h1 : ¬thresh b ≤ (lostNeighbors G (Finset.univ : Finset α) b).card :=
      fun h ↦ h2 (hext.mp h)
    simp [h1, h2]

/-- At full primary removal `φ = Fintype.card α`, descending extinction probability checks
`thresh b ≤ secDeg G b`. -/
lemma targetedDescStepExtinctProb_card_univ (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (group : α → Fin (n + 1)) (thresh : β → ℕ) (b : β) :
    targetedDescStepExtinctProb G group thresh (Fintype.card α) b =
      if thresh b ≤ secDeg G b then 1 else 0 := by
  rw [targetedDescStepExtinctProb_def]
  have hens : targetedDescEnsemble group (Fintype.card α) = {Finset.univ} := by
    ext S
    simp only [targetedDescEnsemble, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _⟩
      exact Finset.eq_univ_of_card S hcard
    · rintro rfl
      exact ⟨Finset.card_univ, fun _ _ a' _ ↦ Finset.mem_univ a'⟩
  have hext : thresh b ≤ (lostNeighbors G (Finset.univ : Finset α) b).card ↔
      thresh b ≤ secDeg G b := by
    rw [lostNeighbors_def, Finset.univ_inter, secDeg_def]
  rw [hens, Finset.filter_singleton, Finset.card_singleton]
  by_cases h2 : thresh b ≤ secDeg G b
  · have h1 : thresh b ≤ (lostNeighbors G (Finset.univ : Finset α) b).card := hext.mpr h2
    simp [h1, h2]
  · have h1 : ¬thresh b ≤ (lostNeighbors G (Finset.univ : Finset α) b).card :=
      fun h ↦ h2 (hext.mp h)
    simp [h1, h2]

/-- Partition of primary species by primary degree `primDeg G a`. -/
def degGroup [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    α → Fin (Fintype.card β + 1) :=
  fun a ↦ ⟨primDeg G a, Nat.lt_succ_of_le (primDeg_le_card G a)⟩

omit [Fintype α] [DecidableEq α] in
/-- Unfolding lemma for `degGroup`. -/
lemma degGroup_def [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj] (a : α) :
    degGroup G a = ⟨primDeg G a, Nat.lt_succ_of_le (primDeg_le_card G a)⟩ := by
  unfold degGroup; rfl

/-- Survival curve under ascending degree-targeted primary removal (full neighbor loss). -/
noncomputable def degAscSurviveCurve [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (φ : ℕ) : ℝ :=
  targetedAscAvgSurviveProb G (degGroup G) (secDeg G) φ

/-- Survival curve under descending degree-targeted primary removal (full neighbor loss). -/
noncomputable def degDescSurviveCurve [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (φ : ℕ) : ℝ :=
  targetedDescAvgSurviveProb G (degGroup G) (secDeg G) φ

/-- Unfolding lemma for `degAscSurviveCurve`. -/
lemma degAscSurviveCurve_def [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (φ : ℕ) :
    degAscSurviveCurve G φ = targetedAscAvgSurviveProb G (degGroup G) (secDeg G) φ := by
  unfold degAscSurviveCurve; rfl

/-- Unfolding lemma for `degDescSurviveCurve`. -/
lemma degDescSurviveCurve_def [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (φ : ℕ) :
    degDescSurviveCurve G φ = targetedDescAvgSurviveProb G (degGroup G) (secDeg G) φ := by
  unfold degDescSurviveCurve; rfl

/-- Explicit Figure 5 bipartite network with 6 primary pollinators (`Fin 6`) and 5 secondary
plants (`Fin 5`): degree-1 pollinators `0, 1, 2` connect to plants `0, 2, 1`, and degree-2
pollinators `3, 4, 5` connect to plants `3, 4`. -/
def fig5Graph : BipartiteGraph (Fin 6) (Fin 5) :=
  BipartiteGraph.ofAdj fun a b ↦
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      ((a = 3 ∨ a = 4 ∨ a = 5) ∧ (b = 3 ∨ b = 4))

/-- Adjacency characterization for `fig5Graph`. -/
@[simp, grind =] lemma fig5Graph_adj (a : Fin 6) (b : Fin 5) :
    fig5Graph.Adj a b ↔
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        ((a = 3 ∨ a = 4 ∨ a = 5) ∧ (b = 3 ∨ b = 4)) := Iff.rfl

/-- Decidability instance for adjacency in `fig5Graph`. -/
instance instDecidableRelFig5Graph : DecidableRel fig5Graph.Adj :=
  fun a b ↦ decidable_of_iff _ (fig5Graph_adj a b).symm

private lemma fig5_botNeighborFinset (b : Fin 5) :
    botNeighborFinset fig5Graph b =
      match b with
      | 0 => {0}
      | 1 => {2}
      | 2 => {1}
      | 3 => {3, 4, 5}
      | 4 => {3, 4, 5} := by
  ext a
  rw [mem_botNeighborFinset, fig5Graph_adj]
  fin_cases b <;> fin_cases a <;> decide

private lemma fig5_topNeighborFinset (a : Fin 6) :
    topNeighborFinset fig5Graph a =
      match a with
      | 0 => {0}
      | 1 => {2}
      | 2 => {1}
      | 3 => {3, 4}
      | 4 => {3, 4}
      | 5 => {3, 4} := by
  ext b
  rw [mem_topNeighborFinset, fig5Graph_adj]
  fin_cases a <;> fin_cases b <;> decide

private lemma fig5_degGroup (a : Fin 6) :
    degGroup fig5Graph a = if a.val < 3 then 1 else 2 := by
  apply Fin.ext
  rw [degGroup_def]
  simp only [primDeg_def, fig5_topNeighborFinset]
  fin_cases a <;> decide

private lemma fig5_groupMembers_one :
    groupMembers (degGroup fig5Graph) 1 = {0, 1, 2} := by
  ext a
  rw [mem_groupMembers, fig5_degGroup]
  fin_cases a <;> decide

private lemma fig5_groupMembers_two :
    groupMembers (degGroup fig5Graph) 2 = {3, 4, 5} := by
  ext a
  rw [mem_groupMembers, fig5_degGroup]
  fin_cases a <;> decide

private lemma fig5_groupNeighbors_one (b : Fin 5) :
    groupNeighbors fig5Graph (degGroup fig5Graph) b 1 =
      if b.val < 3 then botNeighborFinset fig5Graph b else ∅ := by
  ext a
  rw [mem_groupNeighbors, fig5Graph_adj, fig5_degGroup]
  fin_cases b <;> fin_cases a <;> simp [mem_botNeighborFinset, fig5Graph_adj]

private lemma fig5_groupNeighbors_two (b : Fin 5) :
    groupNeighbors fig5Graph (degGroup fig5Graph) b 2 =
      if b.val < 3 then ∅ else botNeighborFinset fig5Graph b := by
  ext a
  rw [mem_groupNeighbors, fig5Graph_adj, fig5_degGroup]
  fin_cases b <;> fin_cases a <;> simp [mem_botNeighborFinset, fig5Graph_adj]

private lemma fig5_groupNeighbors_zero (b : Fin 5) :
    groupNeighbors fig5Graph (degGroup fig5Graph) b 0 = ∅ := by
  ext a
  rw [mem_groupNeighbors, fig5_degGroup]
  fin_cases a <;> simp

private lemma fig5_groupNeighbors_ge_three (b : Fin 5)
    (l : Fin (Fintype.card (Fin 5) + 1)) (hl : 2 < l) :
    groupNeighbors fig5Graph (degGroup fig5Graph) b l = ∅ := by
  ext a
  rw [mem_groupNeighbors, fig5_degGroup]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro _ hEq
  have hlt : 2 < l.val := hl
  have hval := congr_arg Fin.val hEq
  fin_cases a <;> simp [Fintype.card_fin] at hval <;> omega

private lemma fig5_asc_values :
    degAscSurviveCurve fig5Graph 0 = 1 ∧
    degAscSurviveCurve fig5Graph 1 = 4 / 5 ∧
    degAscSurviveCurve fig5Graph 2 = 3 / 5 ∧
    degAscSurviveCurve fig5Graph 3 = 2 / 5 ∧
    degAscSurviveCurve fig5Graph 4 = 2 / 5 ∧
    degAscSurviveCurve fig5Graph 5 = 2 / 5 ∧
    degAscSurviveCurve fig5Graph 6 = 0 := by
  have hc0 : groupCard (degGroup fig5Graph) 0 = 0 := by
    rw [groupCard_def, groupMembers_def]
    have hempty : (Finset.univ.filter fun a : Fin 6 ↦ degGroup fig5Graph a = 0) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fig5_degGroup]
      fin_cases a <;> simp
    simp [hempty]
  have hc1 : groupCard (degGroup fig5Graph) 1 = 3 := by
    rw [groupCard_def, fig5_groupMembers_one]; decide
  have hc2 : groupCard (degGroup fig5Graph) 2 = 3 := by
    rw [groupCard_def, fig5_groupMembers_two]; decide
  have hlt1 :
      (Finset.univ.filter fun l : Fin (Fintype.card (Fin 5) + 1) ↦ l < 1) = {0} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.lt_def, Fintype.card_fin] at hv ⊢
    change v < 1 ↔ v = 0
    omega
  have hlt2 :
      (Finset.univ.filter fun l : Fin (Fintype.card (Fin 5) + 1) ↦ l < 2) = {0, 1} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.lt_def, Fintype.card_fin] at hv ⊢
    change v < 2 ↔ v = 0 ∨ v = 1
    omega
  have hb1 : belowCount (degGroup fig5Graph) 1 = 0 := by
    rw [belowCount_eq_sum, hlt1, Finset.sum_singleton, hc0]
  have hb2 : belowCount (degGroup fig5Graph) 2 = 3 := by
    rw [belowCount_eq_sum, hlt2, Finset.sum_pair (by decide), hc0, hc1]
  have hsec : ∀ b : Fin 5, secDeg fig5Graph b = if b.val < 3 then 1 else 3 := by
    intro b
    rw [secDeg_def, fig5_botNeighborFinset]
    fin_cases b <;> decide
  have hgd0 : ∀ b : Fin 5, groupDeg fig5Graph (degGroup fig5Graph) b 0 = 0 := by
    intro b; simp [groupDeg_def, fig5_groupNeighbors_zero]
  have hgd1 : ∀ b : Fin 5,
      groupDeg fig5Graph (degGroup fig5Graph) b 1 = if b.val < 3 then 1 else 0 := by
    intro b
    rw [groupDeg_def, fig5_groupNeighbors_one]
    fin_cases b <;> simp [fig5_botNeighborFinset]
  have hgd2 : ∀ b : Fin 5,
      groupDeg fig5Graph (degGroup fig5Graph) b 2 = if b.val < 3 then 0 else 3 := by
    intro b
    rw [groupDeg_def, fig5_groupNeighbors_two]
    fin_cases b <;> simp [fig5_botNeighborFinset]
  have hbd1 : ∀ b : Fin 5, belowDeg fig5Graph (degGroup fig5Graph) b 1 = 0 := by
    intro b
    rw [belowDeg_def, hlt1, Finset.sum_singleton, hgd0]
  have hat1 : ∀ b : Fin 5,
      atOrBelowDeg fig5Graph (degGroup fig5Graph) b 1 = if b.val < 3 then 1 else 0 := by
    intro b
    rw [atOrBelowDeg_eq_belowDeg_add, hbd1, hgd1, zero_add]
  have hbd2 : ∀ b : Fin 5,
      belowDeg fig5Graph (degGroup fig5Graph) b 2 = if b.val < 3 then 1 else 0 := by
    intro b
    rw [belowDeg_def, hlt2, Finset.sum_pair (by decide), hgd0, hgd1, zero_add]
  have hat2 : ∀ b : Fin 5,
      atOrBelowDeg fig5Graph (degGroup fig5Graph) b 2 = if b.val < 3 then 1 else 3 := by
    intro b
    rw [atOrBelowDeg_eq_belowDeg_add, hbd2, hgd2]
    fin_cases b <;> simp
  have step1 : ∀ φ_d ≤ 3, ∀ b : Fin 5,
      targetedAscExtinctProb fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1 φ_d b =
        if b.val < 3 then if φ_d = 0 then 0 else (φ_d : ℝ) / 3 else 0 := by
    intro φ_d hφ b
    rw [targetedAsc_extinctProb_fullLoss_eq fig5Graph (degGroup fig5Graph) 1
      (by rw [hc1]; exact hφ) b]
    rw [hc1, hsec b, hbd1 b, hgd1 b, hat1 b]
    fin_cases b <;> interval_cases φ_d <;> norm_num
  have step2 : ∀ φ_d ≤ 3, ∀ b : Fin 5,
      targetedAscExtinctProb fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2 φ_d b =
        if b.val < 3 then 1 else if φ_d < 3 then 0 else 1 := by
    intro φ_d hφ b
    rw [targetedAsc_extinctProb_fullLoss_eq fig5Graph (degGroup fig5Graph) 2
      (by rw [hc2]; exact hφ) b]
    rw [hc2, hsec b, hbd2 b, hgd2 b, hat2 b]
    fin_cases b <;> interval_cases φ_d <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [degAscSurviveCurve_def, targetedAscAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedAscStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1
      (φ := 0) (by rw [hb1]) (by rw [hb1, hc1]; omega)]
    simp [hb1, step1 0 (by omega)]
    norm_num
  · simp only [degAscSurviveCurve_def, targetedAscAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedAscStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1
      (φ := 1) (by rw [hb1]; omega) (by rw [hb1, hc1]; omega)]
    simp [hb1, step1 1 (by omega)]
    norm_num
  · simp only [degAscSurviveCurve_def, targetedAscAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedAscStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1
      (φ := 2) (by rw [hb1]; omega) (by rw [hb1, hc1]; omega)]
    simp [hb1, step1 2 (by omega)]
    norm_num
  · simp only [degAscSurviveCurve_def, targetedAscAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedAscStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2
      (φ := 3) (by rw [hb2]) (by rw [hb2, hc2]; omega)]
    simp [hb2, step2 0 (by omega)]
    norm_num
  · simp only [degAscSurviveCurve_def, targetedAscAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedAscStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2
      (φ := 4) (by rw [hb2]; omega) (by rw [hb2, hc2]; omega)]
    simp [hb2, step2 1 (by omega)]
    norm_num
  · simp only [degAscSurviveCurve_def, targetedAscAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedAscStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2
      (φ := 5) (by rw [hb2]; omega) (by rw [hb2, hc2]; omega)]
    simp [hb2, step2 2 (by omega)]
    norm_num
  · simp only [degAscSurviveCurve_def, targetedAscAvgSurviveProb_def]
    have h6 : ∀ b : Fin 5,
        targetedAscStepExtinctProb fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 6 b = 1 :=
      fun b ↦ by
        simpa using targetedAscStepExtinctProb_card_univ fig5Graph (degGroup fig5Graph)
          (secDeg fig5Graph) b
    simp [h6]

private lemma fig5_desc_values :
    degDescSurviveCurve fig5Graph 0 = 1 ∧
    degDescSurviveCurve fig5Graph 1 = 1 ∧
    degDescSurviveCurve fig5Graph 2 = 1 ∧
    degDescSurviveCurve fig5Graph 3 = 3 / 5 ∧
    degDescSurviveCurve fig5Graph 4 = 2 / 5 ∧
    degDescSurviveCurve fig5Graph 5 = 1 / 5 ∧
    degDescSurviveCurve fig5Graph 6 = 0 := by
  have hc_gt2 : ∀ l : Fin (Fintype.card (Fin 5) + 1),
      2 < l → groupCard (degGroup fig5Graph) l = 0 := by
    intro l hl
    rw [groupCard_def, groupMembers_def]
    have hempty : (Finset.univ.filter fun a : Fin 6 ↦ degGroup fig5Graph a = l) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, fig5_degGroup]
      intro hEq
      have hlt : 2 < l.val := hl
      have hval := congr_arg Fin.val hEq
      fin_cases a <;> simp [Fintype.card_fin] at hval <;> omega
    simp [hempty]
  have hc1 : groupCard (degGroup fig5Graph) 1 = 3 := by
    rw [groupCard_def, fig5_groupMembers_one]; decide
  have hc2 : groupCard (degGroup fig5Graph) 2 = 3 := by
    rw [groupCard_def, fig5_groupMembers_two]; decide
  have hgt1 :
      (Finset.univ.filter fun l : Fin (Fintype.card (Fin 5) + 1) ↦ 1 < l) =
        insert 2 (Finset.univ.filter fun l : Fin (Fintype.card (Fin 5) + 1) ↦ 2 < l) := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.lt_def, Fintype.card_fin] at hv ⊢
    change 1 < v ↔ v = 2 ∨ 2 < v
    omega
  have ha2 : aboveCount (degGroup fig5Graph) 2 = 0 := by
    rw [aboveCount_eq_sum]
    exact Finset.sum_eq_zero fun l hl ↦ hc_gt2 l (Finset.mem_filter.mp hl).2
  have ha1 : aboveCount (degGroup fig5Graph) 1 = 3 := by
    rw [aboveCount_eq_sum, hgt1, Finset.sum_insert (by simp), hc2,
      Finset.sum_eq_zero (fun l hl ↦ hc_gt2 l (Finset.mem_filter.mp hl).2), add_zero]
  have hsec : ∀ b : Fin 5, secDeg fig5Graph b = if b.val < 3 then 1 else 3 := by
    intro b
    rw [secDeg_def, fig5_botNeighborFinset]
    fin_cases b <;> decide
  have hgd_gt2 : ∀ b : Fin 5, ∀ l : Fin (Fintype.card (Fin 5) + 1), 2 < l →
      groupDeg fig5Graph (degGroup fig5Graph) b l = 0 := by
    intro b l hl; simp [groupDeg_def, fig5_groupNeighbors_ge_three b l hl]
  have hgd1 : ∀ b : Fin 5,
      groupDeg fig5Graph (degGroup fig5Graph) b 1 = if b.val < 3 then 1 else 0 := by
    intro b
    rw [groupDeg_def, fig5_groupNeighbors_one]
    fin_cases b <;> simp [fig5_botNeighborFinset]
  have hgd2 : ∀ b : Fin 5,
      groupDeg fig5Graph (degGroup fig5Graph) b 2 = if b.val < 3 then 0 else 3 := by
    intro b
    rw [groupDeg_def, fig5_groupNeighbors_two]
    fin_cases b <;> simp [fig5_botNeighborFinset]
  have had2 : ∀ b : Fin 5, aboveDeg fig5Graph (degGroup fig5Graph) b 2 = 0 := by
    intro b
    rw [aboveDeg_def]
    exact Finset.sum_eq_zero fun l hl ↦ hgd_gt2 b l (Finset.mem_filter.mp hl).2
  have hat2 : ∀ b : Fin 5,
      atOrAboveDeg fig5Graph (degGroup fig5Graph) b 2 = if b.val < 3 then 0 else 3 := by
    intro b
    rw [atOrAboveDeg_eq_aboveDeg_add, had2, hgd2, zero_add]
  have had1 : ∀ b : Fin 5,
      aboveDeg fig5Graph (degGroup fig5Graph) b 1 = if b.val < 3 then 0 else 3 := by
    intro b
    rw [aboveDeg_def, hgt1, Finset.sum_insert (by simp), hgd2,
      Finset.sum_eq_zero (fun l hl ↦ hgd_gt2 b l (Finset.mem_filter.mp hl).2), add_zero]
  have hat1 : ∀ b : Fin 5,
      atOrAboveDeg fig5Graph (degGroup fig5Graph) b 1 = if b.val < 3 then 1 else 3 := by
    intro b
    rw [atOrAboveDeg_eq_aboveDeg_add, had1, hgd1]
    fin_cases b <;> simp
  have step2 : ∀ φ_d ≤ 3, ∀ b : Fin 5,
      targetedDescExtinctProb fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2 φ_d b =
        if b.val < 3 then 0 else if φ_d < 3 then 0 else 1 := by
    intro φ_d hφ b
    rw [targetedDesc_extinctProb_fullLoss_eq fig5Graph (degGroup fig5Graph) 2
      (by rw [hc2]; exact hφ) b]
    rw [hc2, hsec b, had2 b, hgd2 b, hat2 b]
    fin_cases b <;> interval_cases φ_d <;> norm_num
  have step1 : ∀ φ_d ≤ 3, ∀ b : Fin 5,
      targetedDescExtinctProb fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1 φ_d b =
        if b.val < 3 then if φ_d = 0 then 0 else (φ_d : ℝ) / 3 else 1 := by
    intro φ_d hφ b
    rw [targetedDesc_extinctProb_fullLoss_eq fig5Graph (degGroup fig5Graph) 1
      (by rw [hc1]; exact hφ) b]
    rw [hc1, hsec b, had1 b, hgd1 b, hat1 b]
    fin_cases b <;> interval_cases φ_d <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [degDescSurviveCurve_def, targetedDescAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedDescStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2
      (φ := 0) (by rw [ha2]) (by rw [ha2, hc2]; omega)]
    simp [ha2, step2 0 (by omega)]
    norm_num
  · simp only [degDescSurviveCurve_def, targetedDescAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedDescStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2
      (φ := 1) (by rw [ha2]; omega) (by rw [ha2, hc2]; omega)]
    simp [ha2, step2 1 (by omega)]
    norm_num
  · simp only [degDescSurviveCurve_def, targetedDescAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedDescStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 2
      (φ := 2) (by rw [ha2]; omega) (by rw [ha2, hc2]; omega)]
    simp [ha2, step2 2 (by omega)]
    norm_num
  · simp only [degDescSurviveCurve_def, targetedDescAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedDescStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1
      (φ := 3) (by rw [ha1]) (by rw [ha1, hc1]; omega)]
    simp [ha1, step1 0 (by omega)]
    norm_num
  · simp only [degDescSurviveCurve_def, targetedDescAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedDescStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1
      (φ := 4) (by rw [ha1]; omega) (by rw [ha1, hc1]; omega)]
    simp [ha1, step1 1 (by omega)]
    norm_num
  · simp only [degDescSurviveCurve_def, targetedDescAvgSurviveProb_def]
    rw [Fin.sum_univ_five]
    simp_rw [targetedDescStepExtinctProb_eq fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 1
      (φ := 5) (by rw [ha1]; omega) (by rw [ha1, hc1]; omega)]
    simp [ha1, step1 2 (by omega)]
    norm_num
  · simp only [degDescSurviveCurve_def, targetedDescAvgSurviveProb_def]
    have h6 : ∀ b : Fin 5,
        targetedDescStepExtinctProb fig5Graph (degGroup fig5Graph) (secDeg fig5Graph) 6 b = 1 :=
      fun b ↦ by
        simpa using targetedDescStepExtinctProb_card_univ fig5Graph (degGroup fig5Graph)
          (secDeg fig5Graph) b
    simp [h6]

/-- On the Figure 5 network, ascending degree removal achieves strictly lower mean robustness
(`18 / 35`) than descending degree removal (`3 / 5`), refuting the folklore that descending
degree removal always minimizes robustness. -/
theorem fig5_asc_robustnessMean_lt_desc :
    robustnessMeanOfCurve 6 (degAscSurviveCurve fig5Graph) = 18 / 35 ∧
    robustnessMeanOfCurve 6 (degDescSurviveCurve fig5Graph) = 3 / 5 ∧
    robustnessMeanOfCurve 6 (degAscSurviveCurve fig5Graph) <
      robustnessMeanOfCurve 6 (degDescSurviveCurve fig5Graph) := by
  rcases fig5_asc_values with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases fig5_desc_values with ⟨d0, d1, d2, d3, d4, d5, d6⟩
  have hA : robustnessMeanOfCurve 6 (degAscSurviveCurve fig5Graph) = 18 / 35 := by
    rw [robustnessMeanOfCurve_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [a0, a1, a2, a3, a4, a5, a6]
    norm_num
  have hD : robustnessMeanOfCurve 6 (degDescSurviveCurve fig5Graph) = 3 / 5 := by
    rw [robustnessMeanOfCurve_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [d0, d1, d2, d3, d4, d5, d6]
    norm_num
  refine ⟨hA, hD, ?_⟩
  rw [hA, hD]
  norm_num

/-- On the Figure 5 network, ascending degree removal also gives strictly lower sum-based
robustness (`3 / 5`) than descending degree removal (`7 / 10`). -/
theorem fig5_asc_robustnessPaper_lt_desc :
    robustnessPaperOfCurve 6 (degAscSurviveCurve fig5Graph) = 3 / 5 ∧
    robustnessPaperOfCurve 6 (degDescSurviveCurve fig5Graph) = 7 / 10 ∧
    robustnessPaperOfCurve 6 (degAscSurviveCurve fig5Graph) <
      robustnessPaperOfCurve 6 (degDescSurviveCurve fig5Graph) := by
  rcases fig5_asc_values with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases fig5_desc_values with ⟨d0, d1, d2, d3, d4, d5, d6⟩
  have hA : robustnessPaperOfCurve 6 (degAscSurviveCurve fig5Graph) = 3 / 5 := by
    rw [robustnessPaperOfCurve_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [a0, a1, a2, a3, a4, a5, a6]
    norm_num
  have hD : robustnessPaperOfCurve 6 (degDescSurviveCurve fig5Graph) = 7 / 10 := by
    rw [robustnessPaperOfCurve_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [d0, d1, d2, d3, d4, d5, d6]
    norm_num
  refine ⟨hA, hD, ?_⟩
  rw [hA, hD]
  norm_num

end TargetedCurvesAndFig5

end Papers.arxiv_2306_15428
