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
# Multi-layer Ecosystems and Layer Collapse

Formalization of Section 5 and Figure 7 (`\label{fig:layer_predict}`, `multi_layer.png`) of
C. Jones, D. Zurell, and K. Wiesner, *Evaluating The Impact Of Species Specialisation On Ecological
Network Robustness Using Analytic Methods*, `arXiv:2306.15428v2`.

## Main declarations

- `collapseLayers`, `threeLayerExtinct`, `threeLayerExtinct_iff_collapseLayers`: reduction of
  three-layer secondary extinction to full-neighbor loss on the collapsed bipartite network.
- `threeLayerExtinctSubsets`, `threeLayerExtinctProb`, `threeLayerAvgSurviveProb`,
  `threeLayerExtinctProb_eq_hypergeometric`.
- `fig7Graph1`, `fig7Graph2`, `fig7_collapse_secDeg`, `fig7_avgSurviveProb_one`,
  `fig7_avgSurviveProb_curve`: Figure 7 concrete 3-layer network (`5` plants, `6` pollinators,
  `5` predators, `24 / 25` survival at `φ = 1`).

## Source correspondence

From `main.tex` (`arXiv:2306.15428v2`), Section 5 (lines 241-271).

## Formalization Notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section MultilayerEcosystems

variable {α γ β : Type*}

/-- Collapse a three-layer network `G₁ : α ↔ γ` and `G₂ : γ ↔ β` into a bipartite graph
connecting primary species `a : α` to secondary species `b : β` via shared middle species. -/
def collapseLayers (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β) :
    BipartiteGraph α β :=
  BipartiteGraph.ofAdj fun a b ↦ ∃ m : γ, G₁.Adj a m ∧ G₂.Adj m b

/-- Adjacency characterization for `collapseLayers`. -/
@[simp] lemma collapseLayers_adj (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    (a : α) (b : β) :
    (collapseLayers G₁ G₂).Adj a b ↔ ∃ m : γ, G₁.Adj a m ∧ G₂.Adj m b := by
  simp [collapseLayers]

/-- Decidability instance for adjacency in `collapseLayers`. -/
instance instDecidableRelCollapseLayers [Fintype γ] (G₁ : BipartiteGraph α γ)
    (G₂ : BipartiteGraph γ β) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (collapseLayers G₁ G₂).Adj :=
  fun a b ↦ decidable_of_iff (∃ m : γ, G₁.Adj a m ∧ G₂.Adj m b)
    (collapseLayers_adj G₁ G₂ a b).symm

/-- Secondary species `b` goes extinct in a three-layer ecosystem under removed primary set `S`
when every middle-layer neighbor `m` of `b` loses all of its primary neighbors. -/
def threeLayerExtinct [Fintype α] [Fintype γ]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Finset α) (b : β) : Prop :=
  ∀ m ∈ botNeighborFinset G₂ b, botNeighborFinset G₁ m ⊆ S

/-- Unfolding lemma for `threeLayerExtinct`. -/
@[simp] lemma threeLayerExtinct_iff [Fintype α] [Fintype γ]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Finset α) (b : β) :
    threeLayerExtinct G₁ G₂ S b ↔
      ∀ m ∈ botNeighborFinset G₂ b, botNeighborFinset G₁ m ⊆ S := Iff.rfl

/-- Three-layer extinction of `b` under primary removal `S` is unconditionally equivalent to
full-neighbor-loss extinction on the collapsed bipartite graph `collapseLayers G₁ G₂`. -/
theorem threeLayerExtinct_iff_collapseLayers [Fintype α] [Fintype γ] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (S : Finset α) (b : β) :
    threeLayerExtinct G₁ G₂ S b ↔
      isExtinctUnder (collapseLayers G₁ G₂) (secDeg (collapseLayers G₁ G₂)) S b := by
  rw [threeLayerExtinct_iff, isExtinctUnder_iff, lostNeighbors_def, secDeg_def]
  have hsub : botNeighborFinset (collapseLayers G₁ G₂) b ⊆ S ↔
      ∀ m ∈ botNeighborFinset G₂ b, botNeighborFinset G₁ m ⊆ S := by
    constructor
    · intro h m hm a ha
      refine h ((mem_botNeighborFinset (collapseLayers G₁ G₂) b a).mpr ?_)
      rw [collapseLayers_adj]
      exact ⟨m, (mem_botNeighborFinset G₁ m a).mp ha, (mem_botNeighborFinset G₂ b m).mp hm⟩
    · intro h a ha
      rw [mem_botNeighborFinset, collapseLayers_adj] at ha
      rcases ha with ⟨m, hm₁, hm₂⟩
      exact h m ((mem_botNeighborFinset G₂ b m).mpr hm₂) ((mem_botNeighborFinset G₁ m a).mpr hm₁)
  rw [← hsub]
  constructor
  · intro h
    rw [Finset.inter_eq_right.mpr h]
  · intro h
    have hEq : S ∩ botNeighborFinset (collapseLayers G₁ G₂) b =
        botNeighborFinset (collapseLayers G₁ G₂) b :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right h
    intro a ha
    rw [← hEq] at ha
    exact (Finset.mem_inter.mp ha).1

/-- Primary removal subsets of size `φ` causing secondary species `b` to go extinct in a
three-layer ecosystem. -/
def threeLayerExtinctSubsets [Fintype α] [Fintype γ] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) (b : β) : Finset (Finset α) :=
  (Finset.univ.powersetCard φ).filter fun S ↦
    ∀ m ∈ botNeighborFinset G₂ b, botNeighborFinset G₁ m ⊆ S

/-- Membership characterization for `threeLayerExtinctSubsets`. -/
@[simp] lemma mem_threeLayerExtinctSubsets [Fintype α] [Fintype γ] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) (b : β) (S : Finset α) :
    S ∈ threeLayerExtinctSubsets G₁ G₂ φ b ↔
      S.card = φ ∧ threeLayerExtinct G₁ G₂ S b := by
  simp [threeLayerExtinctSubsets, Finset.mem_powersetCard, threeLayerExtinct]

/-- Extinction probability of secondary species `b` under uniform removal of `φ` primary
species in a three-layer ecosystem. -/
noncomputable def threeLayerExtinctProb [Fintype α] [Fintype γ] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) (b : β) : ℝ :=
  ((threeLayerExtinctSubsets G₁ G₂ φ b).card : ℝ) / ((Fintype.card α).choose φ : ℝ)

/-- Unfolding lemma for `threeLayerExtinctProb`. -/
lemma threeLayerExtinctProb_def [Fintype α] [Fintype γ] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) (b : β) :
    threeLayerExtinctProb G₁ G₂ φ b =
      ((threeLayerExtinctSubsets G₁ G₂ φ b).card : ℝ) / ((Fintype.card α).choose φ : ℝ) := by
  unfold threeLayerExtinctProb; rfl

/-- Average survival probability across secondary species in a three-layer ecosystem after `φ`
random primary extinctions. -/
noncomputable def threeLayerAvgSurviveProb [Fintype α] [Fintype γ] [Fintype β] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) : ℝ :=
  (∑ b : β, (1 - threeLayerExtinctProb G₁ G₂ φ b)) / (Fintype.card β : ℝ)

/-- Unfolding lemma for `threeLayerAvgSurviveProb`. -/
lemma threeLayerAvgSurviveProb_def [Fintype α] [Fintype γ] [Fintype β] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) :
    threeLayerAvgSurviveProb G₁ G₂ φ =
      (∑ b : β, (1 - threeLayerExtinctProb G₁ G₂ φ b)) / (Fintype.card β : ℝ) := by
  unfold threeLayerAvgSurviveProb; rfl

/-- Three-layer extinction probability equals bipartite full-loss extinction probability on
`collapseLayers G₁ G₂`. -/
theorem threeLayerExtinctProb_eq_extinctProb_collapseLayers [Fintype α] [Fintype γ]
    [DecidableEq α] (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) (b : β) :
    threeLayerExtinctProb G₁ G₂ φ b =
      extinctProb (collapseLayers G₁ G₂) (secDeg (collapseLayers G₁ G₂)) φ b := by
  have hsub : threeLayerExtinctSubsets G₁ G₂ φ b =
      extinctSubsets (collapseLayers G₁ G₂) (secDeg (collapseLayers G₁ G₂)) φ b := by
    ext S
    rw [mem_threeLayerExtinctSubsets, mem_extinctSubsets, threeLayerExtinct_iff_collapseLayers]
  rw [threeLayerExtinctProb_def, extinctProb_def, hsub]

/-- Three-layer average survival probability equals `avgSurviveProb` on `collapseLayers`. -/
theorem threeLayerAvgSurviveProb_eq_avgSurviveProb_collapseLayers [Fintype α] [Fintype γ]
    [Fintype β] [DecidableEq α] (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) :
    threeLayerAvgSurviveProb G₁ G₂ φ =
      avgSurviveProb (collapseLayers G₁ G₂) (secDeg (collapseLayers G₁ G₂)) φ := by
  rw [threeLayerAvgSurviveProb_def, avgSurviveProb_def]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [threeLayerExtinctProb_eq_extinctProb_collapseLayers]

/-- Exact hypergeometric formula for three-layer secondary extinction probability in terms of
the collapsed unique primary degree `u = secDeg (collapseLayers G₁ G₂) b`. -/
theorem threeLayerExtinctProb_eq_hypergeometric [Fintype α] [Fintype γ] [DecidableEq α]
    (G₁ : BipartiteGraph α γ) (G₂ : BipartiteGraph γ β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : ℕ) (b : β) :
    threeLayerExtinctProb G₁ G₂ φ b =
      if secDeg (collapseLayers G₁ G₂) b ≤ φ then
        ((Fintype.card α - secDeg (collapseLayers G₁ G₂) b).choose
          (φ - secDeg (collapseLayers G₁ G₂) b) : ℝ) /
        ((Fintype.card α).choose φ : ℝ)
      else 0 := by
  rw [threeLayerExtinctProb_eq_extinctProb_collapseLayers, extinctProb_def]
  set H := collapseLayers G₁ G₂
  set u := secDeg H b
  have hsub : extinctSubsets H (secDeg H) φ b =
      (Finset.univ.powersetCard φ).filter fun S : Finset α ↦
        (S ∩ botNeighborFinset H b).card = u := by
    ext S
    simp only [mem_extinctSubsets, isExtinctUnder_iff, lostNeighbors_def, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcard, hle⟩
      have hle' : (S ∩ botNeighborFinset H b).card ≤ u := by
        dsimp only [u]
        rw [secDeg_def H b]
        exact Finset.card_le_card Finset.inter_subset_right
      exact ⟨hcard, le_antisymm hle' hle⟩
    · rintro ⟨hcard, heq⟩
      exact ⟨hcard, heq ▸ le_rfl⟩
  rw [hsub]
  by_cases hu : u ≤ φ
  · simp only [hu, ↓reduceIte]
    rw [card_powersetCard_inter_eq (botNeighborFinset H b) hu, ← secDeg_def H b]
    have hchoose : (u.choose u : ℝ) = 1 := by simp
    rw [Nat.cast_mul, hchoose, one_mul]
  · simp only [hu, ↓reduceIte]
    rw [card_powersetCard_inter_of_lt (botNeighborFinset H b) (Nat.lt_of_not_ge hu)]
    simp

/-- Primary-to-middle bipartite graph of the Figure 7 three-layer ecosystem (5 plants, 6
pollinators). -/
def fig7Graph1 : BipartiteGraph (Fin 5) (Fin 6) :=
  BipartiteGraph.ofAdj fun a m ↦
    (m = 0 ∧ a = 0) ∨
    (m = 1 ∧ (a = 0 ∨ a = 1)) ∨
    (m = 2 ∧ (a = 0 ∨ a = 2)) ∨
    (m = 3 ∧ a = 3) ∨
    (m = 4 ∧ a = 3) ∨
    (m = 5 ∧ (a = 2 ∨ a = 3 ∨ a = 4))

/-- Middle-to-secondary bipartite graph of the Figure 7 three-layer ecosystem (6 pollinators,
5 predators). -/
def fig7Graph2 : BipartiteGraph (Fin 6) (Fin 5) :=
  BipartiteGraph.ofAdj fun m b ↦
    (b = 0 ∧ m = 2) ∨
    (b = 1 ∧ (m = 0 ∨ m = 1 ∨ m = 2)) ∨
    (b = 2 ∧ (m = 1 ∨ m = 4)) ∨
    (b = 3 ∧ (m = 2 ∨ m = 5)) ∨
    (b = 4 ∧ m = 4)

/-- Adjacency characterization for `fig7Graph1`. -/
lemma fig7Graph1_adj (a : Fin 5) (m : Fin 6) :
    fig7Graph1.Adj a m ↔
      (m = 0 ∧ a = 0) ∨ (m = 1 ∧ (a = 0 ∨ a = 1)) ∨ (m = 2 ∧ (a = 0 ∨ a = 2)) ∨
      (m = 3 ∧ a = 3) ∨ (m = 4 ∧ a = 3) ∨ (m = 5 ∧ (a = 2 ∨ a = 3 ∨ a = 4)) := by
  simp [fig7Graph1]

/-- Adjacency characterization for `fig7Graph2`. -/
lemma fig7Graph2_adj (m : Fin 6) (b : Fin 5) :
    fig7Graph2.Adj m b ↔
      (b = 0 ∧ m = 2) ∨ (b = 1 ∧ (m = 0 ∨ m = 1 ∨ m = 2)) ∨
      (b = 2 ∧ (m = 1 ∨ m = 4)) ∨ (b = 3 ∧ (m = 2 ∨ m = 5)) ∨ (b = 4 ∧ m = 4) := by
  simp [fig7Graph2]

/-- Decidability instance for adjacency in `fig7Graph1`. -/
instance instDecidableRelFig7Graph1 : DecidableRel fig7Graph1.Adj :=
  fun a m ↦ decidable_of_iff _ (fig7Graph1_adj a m).symm

/-- Decidability instance for adjacency in `fig7Graph2`. -/
instance instDecidableRelFig7Graph2 : DecidableRel fig7Graph2.Adj :=
  fun m b ↦ decidable_of_iff _ (fig7Graph2_adj m b).symm

private lemma fig7_collapse_botNeighborFinset (b : Fin 5) :
    botNeighborFinset (collapseLayers fig7Graph1 fig7Graph2) b =
      match b with
      | 0 => {0, 2}
      | 1 => {0, 1, 2}
      | 2 => {0, 1, 3}
      | 3 => {0, 2, 3, 4}
      | 4 => {3} := by
  ext a
  rw [mem_botNeighborFinset, collapseLayers_adj]
  simp only [fig7Graph1_adj, fig7Graph2_adj]
  fin_cases b <;> fin_cases a <;> decide

/-- Collapsed unique primary neighbor counts `u_b` for the 5 secondary predators of Figure 7
are `(2, 3, 3, 4, 1)`. -/
theorem fig7_collapse_secDeg :
    secDeg (collapseLayers fig7Graph1 fig7Graph2) 0 = 2 ∧
    secDeg (collapseLayers fig7Graph1 fig7Graph2) 1 = 3 ∧
    secDeg (collapseLayers fig7Graph1 fig7Graph2) 2 = 3 ∧
    secDeg (collapseLayers fig7Graph1 fig7Graph2) 3 = 4 ∧
    secDeg (collapseLayers fig7Graph1 fig7Graph2) 4 = 1 := by
  simp only [secDeg_def, fig7_collapse_botNeighborFinset]
  decide

/-- On the Figure 7 three-layer network, removing `φ = 1` primary plant yields average predator
survival probability `24 / 25`. -/
theorem fig7_avgSurviveProb_one :
    threeLayerAvgSurviveProb fig7Graph1 fig7Graph2 1 = 24 / 25 := by
  rcases fig7_collapse_secDeg with ⟨h0, h1, h2, h3, h4⟩
  rw [threeLayerAvgSurviveProb_def, Fin.sum_univ_five]
  simp_rw [threeLayerExtinctProb_eq_hypergeometric]
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- Exact analytically predicted survival curve values for the Figure 7 three-layer network at
`φ = 0, 1, 2, 3, 4, 5` primary extinctions. -/
theorem fig7_avgSurviveProb_curve :
    threeLayerAvgSurviveProb fig7Graph1 fig7Graph2 0 = 1 ∧
    threeLayerAvgSurviveProb fig7Graph1 fig7Graph2 1 = 24 / 25 ∧
    threeLayerAvgSurviveProb fig7Graph1 fig7Graph2 2 = 9 / 10 ∧
    threeLayerAvgSurviveProb fig7Graph1 fig7Graph2 3 = 39 / 50 ∧
    threeLayerAvgSurviveProb fig7Graph1 fig7Graph2 4 = 13 / 25 ∧
    threeLayerAvgSurviveProb fig7Graph1 fig7Graph2 5 = 0 := by
  rcases fig7_collapse_secDeg with ⟨h0, h1, h2, h3, h4⟩
  have h50 : Nat.choose 5 0 = 1 := by decide
  have h51 : Nat.choose 5 1 = 5 := by decide
  have h52 : Nat.choose 5 2 = 10 := by decide
  have h53 : Nat.choose 5 3 = 10 := by decide
  have h54 : Nat.choose 5 4 = 5 := by decide
  have h55 : Nat.choose 5 5 = 1 := by decide
  refine ⟨?_, fig7_avgSurviveProb_one, ?_, ?_, ?_, ?_⟩ <;>
    · rw [threeLayerAvgSurviveProb_def, Fin.sum_univ_five]
      simp_rw [threeLayerExtinctProb_eq_hypergeometric]
      rw [h0, h1, h2, h3, h4]
      norm_num [Nat.choose, h50, h51, h52, h53, h54, h55]

end MultilayerEcosystems

end Papers.arxiv_2306_15428
