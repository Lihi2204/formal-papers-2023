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

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Ecological Network Robustness: Core Definitions and Combinatorial Counting

Core definitions, secondary degree statistics, robustness metrics, and the exact hypergeometric
subset-counting lemma for bipartite ecological networks following Section 2 of C. Jones, D.
Zurell, and K. Wiesner, *Evaluating The Impact Of
Species Specialisation On Ecological Network Robustness Using Analytic Methods*,
`arXiv:2306.15428v2`.

## Main declarations

- `botNeighborFinset`, `topNeighborFinset`, `secDeg`, `primDeg`, `edgeFinset`, `totalEdges`:
  finite neighborhoods, secondary/primary species degrees, and total interaction count on a
  canonical `BipartiteGraph α β`.
- `lostNeighbors`, `remainingDeg`, `isExtinctUnder`, `extinctSubsets`, `extinctProb`,
  `avgExtinctProb`, `avgSurviveProb`, `degDist`: random primary-extinction probability model.
- `robustnessPaperOfCurve`, `robustnessMeanOfCurve`, `robustnessTrapOfCurve`,
  `robustnessPaper`, `robustnessMean`, `robustnessTrap`, `curveDivergence`: the paper's sum-based
  robustness index, the `(N_p + 1)`-normalized mean robustness, the
  trapezoidal area robustness, and curve divergence.
- `secDegMean`, `secDegVariance`, `secDegVariance_eq_secondMoment_sub_sq`: secondary degree mean
  and population sample variance via `ProbabilityTheory.sampleMean` and
  `ProbabilityTheory.sampleVariance`.
- `card_powersetCard_inter_eq`, `card_powersetCard_inter_div_eq_hypergeometric`: exact
  combinatorial count of `φ`-subsets meeting a `k`-subset in `j` elements, bridging directly to
  `TauCeti.Probability.hypergeometricMeasure`.

## Source correspondence

From `main.tex` (`arXiv:2306.15428v2`):

- Section 2 (`\label{sec:rand_extinct}`, lines 51-121): `secDeg`, `remainingDeg`,
  `isExtinctUnder`, `extinctProb`, `avgExtinctProb`, `avgSurviveProb`, `degDist`,
  `robustnessPaper`, `robustnessMean`, `robustnessTrap`, `curveDivergence`.
- Section 3 (lines 147-153): `secDegMean`, `secDegVariance`.

## Formalization Notes

None in this definitions module; see `RandomExtinction.lean` and `README.md#formalization-notes` for
discrepancies
between `\label{eq:rob_eq}` (line 67) and line 97.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section GraphDegrees

variable {α β : Type*}

/-- The finite set of primary neighbors `a : α` adjacent to secondary species `b : β`. -/
def botNeighborFinset [Fintype α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (b : β) : Finset α :=
  Finset.univ.filter fun a ↦ G.Adj a b

/-- The finite set of secondary neighbors `b : β` adjacent to primary species `a : α`. -/
def topNeighborFinset [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (a : α) : Finset β :=
  Finset.univ.filter fun b ↦ G.Adj a b

/-- The degree `k_b` of secondary species `b : β` (number of primary neighbors). -/
def secDeg [Fintype α] (G : BipartiteGraph α β) [DecidableRel G.Adj] (b : β) : ℕ :=
  (botNeighborFinset G b).card

/-- The degree of primary species `a : α` (number of secondary neighbors). -/
def primDeg [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj] (a : α) : ℕ :=
  (topNeighborFinset G a).card

/-- The finite set of bipartite edges `(a, b) ∈ α × β`. -/
def edgeFinset [Fintype α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] : Finset (α × β) :=
  Finset.univ.filter fun p ↦ G.Adj p.1 p.2

/-- Total number of bipartite edges `E` in `G`. -/
def totalEdges [Fintype α] [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj] : ℕ :=
  (edgeFinset G).card

section BotAPI

variable [Fintype α] (G : BipartiteGraph α β) [DecidableRel G.Adj]

@[simp, grind =] lemma mem_botNeighborFinset (b : β) (a : α) :
    a ∈ botNeighborFinset G b ↔ G.Adj a b := by
  simp [botNeighborFinset]

lemma botNeighborFinset_def (b : β) :
    botNeighborFinset G b = Finset.univ.filter fun a ↦ G.Adj a b := by
  unfold botNeighborFinset; rfl

lemma secDeg_def (b : β) : secDeg G b = (botNeighborFinset G b).card := by
  unfold secDeg; rfl

lemma coe_botNeighborFinset (b : β) :
    (botNeighborFinset G b : Set α) = G.botNeighborSet b := by
  ext a
  simp

lemma secDeg_le_card (b : β) : secDeg G b ≤ Fintype.card α := by
  rw [secDeg_def, botNeighborFinset_def]
  simpa using Finset.card_filter_le (Finset.univ : Finset α) (fun a ↦ G.Adj a b)

end BotAPI

section TopAPI

variable [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]

@[simp, grind =] lemma mem_topNeighborFinset (a : α) (b : β) :
    b ∈ topNeighborFinset G a ↔ G.Adj a b := by
  simp [topNeighborFinset]

lemma topNeighborFinset_def (a : α) :
    topNeighborFinset G a = Finset.univ.filter fun b ↦ G.Adj a b := by
  unfold topNeighborFinset; rfl

lemma primDeg_def (a : α) : primDeg G a = (topNeighborFinset G a).card := by
  unfold primDeg; rfl

lemma coe_topNeighborFinset (a : α) :
    (topNeighborFinset G a : Set β) = G.topNeighborSet a := by
  ext b
  simp

lemma primDeg_le_card (a : α) : primDeg G a ≤ Fintype.card β := by
  rw [primDeg_def, topNeighborFinset_def]
  simpa using Finset.card_filter_le (Finset.univ : Finset β) (fun b ↦ G.Adj a b)

end TopAPI

section EdgeAPI

variable [Fintype α] [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]

@[simp, grind =] lemma mem_edgeFinset (p : α × β) :
    p ∈ edgeFinset G ↔ G.Adj p.1 p.2 := by
  simp [edgeFinset]

lemma totalEdges_def : totalEdges G = (edgeFinset G).card := by
  unfold totalEdges; rfl

lemma totalEdges_le_mul : totalEdges G ≤ Fintype.card α * Fintype.card β := by
  rw [totalEdges_def]
  calc
    (edgeFinset G).card ≤ (Finset.univ : Finset (α × β)).card := by
      unfold edgeFinset
      exact Finset.card_filter_le _ _
    _ = Fintype.card α * Fintype.card β := Fintype.card_prod α β

/-- The sum of secondary degrees equals the total number of edges `E`. -/
theorem sum_secDeg_eq_totalEdges : ∑ b : β, secDeg G b = totalEdges G := by
  classical
  have hmap : edgeFinset G =
      (Finset.univ : Finset β).biUnion fun b ↦ (botNeighborFinset G b).map
        ⟨fun a ↦ (a, b), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨a, b⟩
    simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      mem_botNeighborFinset, true_and]
    constructor
    · intro h
      exact ⟨b, a, h, rfl⟩
    · rintro ⟨b', a', h, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
      exact h
  rw [totalEdges_def, hmap, Finset.card_biUnion]
  · simp [secDeg_def]
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_map] at h₁ h₂
    rcases h₁ with ⟨a₁, _, hEq₁⟩
    rcases h₂ with ⟨a₂, _, hEq₂⟩
    have hb₁ : b₁ = b := (Prod.ext_iff.mp hEq₁).2
    have hb₂ : b₂ = b := (Prod.ext_iff.mp hEq₂).2
    exact hne (hb₁.trans hb₂.symm)

/-- The sum of primary degrees equals the total number of edges `E`. -/
theorem sum_primDeg_eq_totalEdges : ∑ a : α, primDeg G a = totalEdges G := by
  classical
  have hmap : edgeFinset G =
      (Finset.univ : Finset α).biUnion fun a ↦ (topNeighborFinset G a).map
        ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨a, b⟩
    simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      mem_topNeighborFinset, true_and]
    constructor
    · intro h
      exact ⟨a, b, h, rfl⟩
    · rintro ⟨a', b', h, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
      exact h
  rw [totalEdges_def, hmap, Finset.card_biUnion]
  · simp [primDeg_def]
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_map] at h₁ h₂
    rcases h₁ with ⟨b₁, _, hEq₁⟩
    rcases h₂ with ⟨b₂, _, hEq₂⟩
    have ha₁ : a₁ = a := (Prod.ext_iff.mp hEq₁).1
    have ha₂ : a₂ = a := (Prod.ext_iff.mp hEq₂).1
    exact hne (ha₁.trans ha₂.symm)

end EdgeAPI

end GraphDegrees

section ExtinctionModel

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- Primary neighbors of secondary species `b` lost when primary subset `S` goes extinct. -/
def lostNeighbors (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (S : Finset α) (b : β) : Finset α :=
  S ∩ botNeighborFinset G b

/-- Remaining degree `k'_b` of secondary species `b` after primary subset `S` goes extinct. -/
def remainingDeg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (S : Finset α) (b : β) : ℕ :=
  (botNeighborFinset G b \ S).card

/-- Secondary species `b` goes extinct under removed primary set `S` when it has lost at least
`thresh b` neighbors. -/
def isExtinctUnder (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (S : Finset α) (b : β) : Prop :=
  thresh b ≤ (lostNeighbors G S b).card

lemma lostNeighbors_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (S : Finset α) (b : β) :
    lostNeighbors G S b = S ∩ botNeighborFinset G b := by
  unfold lostNeighbors; rfl

lemma remainingDeg_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (S : Finset α) (b : β) :
    remainingDeg G S b = (botNeighborFinset G b \ S).card := by
  unfold remainingDeg; rfl

@[simp] lemma isExtinctUnder_iff (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (S : Finset α) (b : β) :
    isExtinctUnder G thresh S b ↔ thresh b ≤ (lostNeighbors G S b).card := Iff.rfl

/-- Partition of `botNeighborFinset G b` into surviving and lost neighbors. -/
theorem remainingDeg_add_lostNeighbors (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (S : Finset α) (b : β) :
    remainingDeg G S b + (lostNeighbors G S b).card = secDeg G b := by
  have h := Finset.card_sdiff_add_card_inter (botNeighborFinset G b) S
  rw [Finset.inter_comm] at h
  simpa [remainingDeg_def, lostNeighbors_def, secDeg_def] using h

/-- Extinction via lost neighbors (`j ≥ i_b`) matches remaining degree (`k'_b ≤ k_b - i_b`). -/
theorem isExtinctUnder_iff_remainingDeg_le (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (S : Finset α) (b : β) (ht : thresh b ≤ secDeg G b) :
    isExtinctUnder G thresh S b ↔ remainingDeg G S b ≤ secDeg G b - thresh b := by
  have hsum := remainingDeg_add_lostNeighbors G S b
  rw [isExtinctUnder_iff]
  omega

/-- The `φ`-element primary extinction subsets under which secondary species `b` goes extinct. -/
def extinctSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) (b : β) : Finset (Finset α) :=
  (Finset.univ.powersetCard φ).filter fun S ↦ thresh b ≤ (lostNeighbors G S b).card

@[simp] lemma mem_extinctSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) (b : β) (S : Finset α) :
    S ∈ extinctSubsets G thresh φ b ↔
      S.card = φ ∧ isExtinctUnder G thresh S b := by
  simp [extinctSubsets, Finset.mem_powersetCard, isExtinctUnder]

/-- Exact probability `Pr(b extinct | φ)` under uniform random removal of `φ` primary species. -/
noncomputable def extinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) (b : β) : ℝ :=
  ((extinctSubsets G thresh φ b).card : ℝ) / ((Fintype.card α).choose φ : ℝ)

lemma extinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) (b : β) :
    extinctProb G thresh φ b =
      ((extinctSubsets G thresh φ b).card : ℝ) / ((Fintype.card α).choose φ : ℝ) := by
  unfold extinctProb; rfl

lemma extinctProb_nonneg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) (b : β) :
    0 ≤ extinctProb G thresh φ b := by
  rw [extinctProb_def]
  positivity

lemma extinctProb_le_one (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) (b : β) :
    extinctProb G thresh φ b ≤ 1 := by
  rw [extinctProb_def]
  have hcard : (extinctSubsets G thresh φ b).card ≤ (Fintype.card α).choose φ := by
    unfold extinctSubsets
    calc
      ((Finset.univ.powersetCard φ).filter
          fun S ↦ thresh b ≤ (lostNeighbors G S b).card).card
        ≤ (Finset.univ.powersetCard φ : Finset (Finset α)).card :=
          Finset.card_filter_le _ _
      _ = (Fintype.card α).choose φ := by simp
  have hchoose : (0 : ℝ) ≤ ((Fintype.card α).choose φ : ℝ) := by positivity
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hcard) hchoose

lemma extinctProb_eq_zero_of_gt (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) {φ : ℕ} (hφ : Fintype.card α < φ) (b : β) :
    extinctProb G thresh φ b = 0 := by
  rw [extinctProb_def, Nat.choose_eq_zero_of_lt hφ]
  simp

section NetworkAvg

variable [Fintype β]

/-- Average secondary extinction probability `Pr(extinct | φ)` across all secondary species. -/
noncomputable def avgExtinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) : ℝ :=
  (∑ b : β, extinctProb G thresh φ b) / (Fintype.card β : ℝ)

/-- Average secondary survival probability `Pr(survive | φ)` across all secondary species. -/
noncomputable def avgSurviveProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) : ℝ :=
  (∑ b : β, (1 - extinctProb G thresh φ b)) / (Fintype.card β : ℝ)

lemma avgExtinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) :
    avgExtinctProb G thresh φ =
      (∑ b : β, extinctProb G thresh φ b) / (Fintype.card β : ℝ) := by
  unfold avgExtinctProb; rfl

lemma avgSurviveProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) :
    avgSurviveProb G thresh φ =
      (∑ b : β, (1 - extinctProb G thresh φ b)) / (Fintype.card β : ℝ) := by
  unfold avgSurviveProb; rfl

lemma avgExtinctProb_nonneg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) :
    0 ≤ avgExtinctProb G thresh φ := by
  rw [avgExtinctProb_def]
  exact div_nonneg (Finset.sum_nonneg fun b _ ↦ extinctProb_nonneg G thresh φ b) (by positivity)

lemma avgExtinctProb_le_one (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) :
    avgExtinctProb G thresh φ ≤ 1 := by
  rw [avgExtinctProb_def]
  have hsum : ∑ b : β, extinctProb G thresh φ b ≤ (Fintype.card β : ℝ) := by
    calc
      ∑ b : β, extinctProb G thresh φ b ≤ ∑ _b : β, (1 : ℝ) :=
        Finset.sum_le_sum fun b _ ↦ extinctProb_le_one G thresh φ b
      _ = (Fintype.card β : ℝ) := by simp
  exact div_le_one_of_le₀ hsum (by positivity)

lemma avgSurviveProb_nonneg (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) :
    0 ≤ avgSurviveProb G thresh φ := by
  rw [avgSurviveProb_def]
  refine div_nonneg (Finset.sum_nonneg fun b _ ↦ ?_) (by positivity)
  linarith [extinctProb_le_one G thresh φ b]

lemma avgSurviveProb_le_one (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) (φ : ℕ) :
    avgSurviveProb G thresh φ ≤ 1 := by
  rw [avgSurviveProb_def]
  have hsum : ∑ b : β, (1 - extinctProb G thresh φ b) ≤ (Fintype.card β : ℝ) := by
    calc
      ∑ b : β, (1 - extinctProb G thresh φ b) ≤ ∑ _b : β, (1 : ℝ) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        linarith [extinctProb_nonneg G thresh φ b]
      _ = (Fintype.card β : ℝ) := by simp
  exact div_le_one_of_le₀ hsum (by positivity)

/-- `Pr(survive | φ) = 1 - Pr(extinct | φ)` when there is at least one secondary species. -/
theorem avgSurviveProb_eq_one_sub (G : BipartiteGraph α β) [DecidableRel G.Adj]
    [Nonempty β] (thresh : β → ℕ) (φ : ℕ) :
    avgSurviveProb G thresh φ = 1 - avgExtinctProb G thresh φ := by
  rw [avgSurviveProb_def, avgExtinctProb_def]
  have hcard : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sub_div, div_self hcard]

end NetworkAvg

end ExtinctionModel

section DegreeDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Empirical secondary degree distribution `p(k)`: fraction of secondary species of degree `k`. -/
noncomputable def degDist (G : BipartiteGraph α β) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun b : β ↦ secDeg G b = k).card : ℝ) / (Fintype.card β : ℝ)

lemma degDist_def (G : BipartiteGraph α β) [DecidableRel G.Adj] (k : ℕ) :
    degDist G k =
      ((Finset.univ.filter fun b : β ↦ secDeg G b = k).card : ℝ) / (Fintype.card β : ℝ) := by
  unfold degDist; rfl

lemma degDist_nonneg (G : BipartiteGraph α β) [DecidableRel G.Adj] (k : ℕ) :
    0 ≤ degDist G k := by
  rw [degDist_def]
  positivity

/-- The secondary degree probabilities `p(k)` over `0 ≤ k ≤ N_p` sum to `1`. -/
theorem sum_degDist_eq_one (G : BipartiteGraph α β) [DecidableRel G.Adj] [Nonempty β] :
    ∑ k ∈ Finset.range (Fintype.card α + 1), degDist G k = 1 := by
  classical
  simp only [degDist_def]
  rw [← Finset.sum_div]
  have hcard : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpart :
      ∑ k ∈ Finset.range (Fintype.card α + 1),
        (Finset.univ.filter fun b : β ↦ secDeg G b = k).card = Fintype.card β := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_eq_right', iff_true]
      exact Nat.lt_succ_of_le (secDeg_le_card G b)
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro b h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  rw [← Nat.cast_sum, hpart, div_self hcard]

end DegreeDist

section RobustnessMetrics

/-- The literal robustness sum from `\label{eq:rob_eq}` (`main.tex:67`):
`(1 / N_p) * ∑_{φ = 0}^{N_p} surv(φ)` applied to a general survival curve `surv`. -/
noncomputable def robustnessPaperOfCurve (N_p : ℕ) (surv : ℕ → ℝ) : ℝ :=
  (∑ φ ∈ Finset.range (N_p + 1), surv φ) / (N_p : ℝ)

/-- The `(N_p + 1)`-normalized mean robustness `(1 / (N_p + 1)) * ∑_{φ = 0}^{N_p} surv(φ)`
consistent with `main.tex:97`, `main.tex:373`, and the paper's plotted numerical values. -/
noncomputable def robustnessMeanOfCurve (N_p : ℕ) (surv : ℕ → ℝ) : ℝ :=
  (∑ φ ∈ Finset.range (N_p + 1), surv φ) / ((N_p : ℝ) + 1)

/-- The trapezoidal area under the discrete robustness curve over `φ / N_p ∈ [0, 1]`. -/
noncomputable def robustnessTrapOfCurve (N_p : ℕ) (surv : ℕ → ℝ) : ℝ :=
  ((surv 0 + surv N_p) / 2 + ∑ φ ∈ Finset.Ico 1 N_p, surv φ) / (N_p : ℝ)

lemma robustnessPaperOfCurve_def (N_p : ℕ) (surv : ℕ → ℝ) :
    robustnessPaperOfCurve N_p surv = (∑ φ ∈ Finset.range (N_p + 1), surv φ) / (N_p : ℝ) := by
  unfold robustnessPaperOfCurve; rfl

lemma robustnessMeanOfCurve_def (N_p : ℕ) (surv : ℕ → ℝ) :
    robustnessMeanOfCurve N_p surv =
      (∑ φ ∈ Finset.range (N_p + 1), surv φ) / ((N_p : ℝ) + 1) := by
  unfold robustnessMeanOfCurve; rfl

lemma robustnessTrapOfCurve_def (N_p : ℕ) (surv : ℕ → ℝ) :
    robustnessTrapOfCurve N_p surv =
      ((surv 0 + surv N_p) / 2 + ∑ φ ∈ Finset.Ico 1 N_p, surv φ) / (N_p : ℝ) := by
  unfold robustnessTrapOfCurve; rfl

lemma robustnessPaperOfCurve_mono {N_p : ℕ} {surv₁ surv₂ : ℕ → ℝ}
    (h : ∀ φ ≤ N_p, surv₁ φ ≤ surv₂ φ) :
    robustnessPaperOfCurve N_p surv₁ ≤ robustnessPaperOfCurve N_p surv₂ := by
  rw [robustnessPaperOfCurve_def, robustnessPaperOfCurve_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun φ hφ ↦ h φ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hφ))

lemma robustnessMeanOfCurve_mono {N_p : ℕ} {surv₁ surv₂ : ℕ → ℝ}
    (h : ∀ φ ≤ N_p, surv₁ φ ≤ surv₂ φ) :
    robustnessMeanOfCurve N_p surv₁ ≤ robustnessMeanOfCurve N_p surv₂ := by
  rw [robustnessMeanOfCurve_def, robustnessMeanOfCurve_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun φ hφ ↦ h φ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hφ))

lemma robustnessTrapOfCurve_mono {N_p : ℕ} {surv₁ surv₂ : ℕ → ℝ}
    (h : ∀ φ ≤ N_p, surv₁ φ ≤ surv₂ φ) :
    robustnessTrapOfCurve N_p surv₁ ≤ robustnessTrapOfCurve N_p surv₂ := by
  rw [robustnessTrapOfCurve_def, robustnessTrapOfCurve_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h0 : surv₁ 0 ≤ surv₂ 0 := h 0 (Nat.zero_le _)
  have hN : surv₁ N_p ≤ surv₂ N_p := h N_p le_rfl
  have hsum : ∑ φ ∈ Finset.Ico 1 N_p, surv₁ φ ≤ ∑ φ ∈ Finset.Ico 1 N_p, surv₂ φ :=
    Finset.sum_le_sum fun φ hφ ↦ h φ (Finset.mem_Ico.mp hφ).2.le
  linarith

/-- Absolute curve divergence `D` between two survival curves (`main.tex:118`). -/
noncomputable def curveDivergence (N_p : ℕ) (p₁ p₂ : ℕ → ℝ) : ℝ :=
  (∑ φ ∈ Finset.range (N_p + 1), |p₁ φ - p₂ φ|) / (N_p : ℝ)

lemma curveDivergence_def (N_p : ℕ) (p₁ p₂ : ℕ → ℝ) :
    curveDivergence N_p p₁ p₂ = (∑ φ ∈ Finset.range (N_p + 1), |p₁ φ - p₂ φ|) / (N_p : ℝ) := by
  unfold curveDivergence; rfl

theorem curveDivergence_nonneg (N_p : ℕ) (p₁ p₂ : ℕ → ℝ) :
    0 ≤ curveDivergence N_p p₁ p₂ := by
  rw [curveDivergence_def]
  exact div_nonneg (Finset.sum_nonneg fun φ _ ↦ abs_nonneg _) (by positivity)

theorem curveDivergence_comm (N_p : ℕ) (p₁ p₂ : ℕ → ℝ) :
    curveDivergence N_p p₁ p₂ = curveDivergence N_p p₂ p₁ := by
  rw [curveDivergence_def, curveDivergence_def]
  congr 1
  refine Finset.sum_congr rfl fun φ _ ↦ abs_sub_comm (p₁ φ) (p₂ φ)

section NetworkRobustness

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Paper's literal robustness `R` (`\label{eq:rob_eq}`, `main.tex:67`) for bipartite graph `G`. -/
noncomputable def robustnessPaper [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) : ℝ :=
  robustnessPaperOfCurve (Fintype.card α) (avgSurviveProb G thresh)

/-- Normalized `(N_p + 1)`-mean robustness for bipartite graph `G`. -/
noncomputable def robustnessMean [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) : ℝ :=
  robustnessMeanOfCurve (Fintype.card α) (avgSurviveProb G thresh)

/-- Trapezoidal area robustness for bipartite graph `G`. -/
noncomputable def robustnessTrap [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) : ℝ :=
  robustnessTrapOfCurve (Fintype.card α) (avgSurviveProb G thresh)

lemma robustnessPaper_def [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) :
    robustnessPaper G thresh =
      robustnessPaperOfCurve (Fintype.card α) (avgSurviveProb G thresh) := by
  unfold robustnessPaper; rfl

lemma robustnessMean_def [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) :
    robustnessMean G thresh =
      robustnessMeanOfCurve (Fintype.card α) (avgSurviveProb G thresh) := by
  unfold robustnessMean; rfl

lemma robustnessTrap_def [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) :
    robustnessTrap G thresh =
      robustnessTrapOfCurve (Fintype.card α) (avgSurviveProb G thresh) := by
  unfold robustnessTrap; rfl

/-- Mean secondary species degree using `ProbabilityTheory.sampleMean`. -/
noncomputable def secDegMean (G : BipartiteGraph α β) [DecidableRel G.Adj] : ℝ :=
  ProbabilityTheory.sampleMean (fun b : β ↦ (secDeg G b : ℝ))

/-- Population sample variance of secondary degrees via `ProbabilityTheory.sampleVariance`. -/
noncomputable def secDegVariance (G : BipartiteGraph α β) [DecidableRel G.Adj] : ℝ :=
  ProbabilityTheory.sampleVariance (fun b : β ↦ (secDeg G b : ℝ))

lemma secDegMean_def (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    secDegMean G = ProbabilityTheory.sampleMean (fun b : β ↦ (secDeg G b : ℝ)) := by
  unfold secDegMean; rfl

lemma secDegVariance_def (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    secDegVariance G = ProbabilityTheory.sampleVariance (fun b : β ↦ (secDeg G b : ℝ)) := by
  unfold secDegVariance; rfl

lemma secDegMean_eq_totalEdges_div (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    secDegMean G = (totalEdges G : ℝ) / (Fintype.card β : ℝ) := by
  rw [secDegMean_def, ProbabilityTheory.sampleMean_apply]
  congr 1
  exact_mod_cast sum_secDeg_eq_totalEdges G

/-- Express secondary degree variance as `E[k^2] - E[k]^2` (`main.tex:148`). -/
theorem secDegVariance_eq_secondMoment_sub_sq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    [Nonempty β] :
    secDegVariance G =
      (∑ b : β, (secDeg G b : ℝ) ^ 2) / (Fintype.card β : ℝ) - secDegMean G ^ 2 := by
  rw [secDegVariance_def, secDegMean_def]
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def]
  have hcard : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm0 : ∑ b : β, (secDeg G b : ℝ) =
      (Fintype.card β : ℝ) * ProbabilityTheory.sampleMean (fun b : β ↦ (secDeg G b : ℝ)) := by
    rw [ProbabilityTheory.sampleMean_apply, mul_div_cancel₀ _ hcard]
  set m := ProbabilityTheory.sampleMean (fun b : β ↦ (secDeg G b : ℝ))
  have hsum :
      ∑ b : β, ((secDeg G b : ℝ) - m) ^ 2 =
        (∑ b : β, (secDeg G b : ℝ) ^ 2) - (Fintype.card β : ℝ) * m ^ 2 := by
    calc
      ∑ b : β, ((secDeg G b : ℝ) - m) ^ 2
          = ∑ b : β, ((secDeg G b : ℝ) ^ 2 - 2 * m * (secDeg G b : ℝ) + m ^ 2) := by
            refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ b : β, (secDeg G b : ℝ) ^ 2) -
            2 * m * (∑ b : β, (secDeg G b : ℝ)) + (Fintype.card β : ℝ) * m ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ b : β, (secDeg G b : ℝ) ^ 2) - (Fintype.card β : ℝ) * m ^ 2 := by
            rw [hm0]
            ring
  rw [hsum, sub_div, mul_div_cancel_left₀ _ hcard]

end NetworkRobustness

end RobustnessMetrics

section HypergeometricCounting

/-- Exact count of `φ`-subsets of a finite universe `α` whose intersection with `A` has
cardinality `j`, when `j ≤ φ`. -/
theorem card_powersetCard_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) {φ j : ℕ} (hj : j ≤ φ) :
    ((Finset.univ.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j).card =
      A.card.choose j * (Fintype.card α - A.card).choose (φ - j) := by
  let L := (Finset.univ.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j
  let R := A.powersetCard j ×ˢ (Finset.univ \ A).powersetCard (φ - j)
  have hbij : L.card = R.card := by
    refine Finset.card_bij (fun S _ ↦ (S ∩ A, S \ A)) ?_ ?_ ?_
    · intro S hS
      simp only [L, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      simp only [R, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨?_, ?_⟩⟩
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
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
      refine ⟨T₁ ∪ T₂, ?_, ?_⟩
      · have hinter : (T₁ ∪ T₂) ∩ A = T₁ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx₁ | hx₂, hxA⟩
            · exact hx₁
            · exact absurd hxA (Finset.mem_sdiff.mp (hT₂cA hx₂)).2
          · intro hx₁
            exact ⟨Or.inl hx₁, hT₁A hx₁⟩
        simp only [L, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        rw [Finset.card_union_of_disjoint hdisj, hinter]
        exact ⟨by omega, hT₁c⟩
      · ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx₁ | hx₂, hxA⟩
            · exact hx₁
            · exact absurd hxA (Finset.mem_sdiff.mp (hT₂cA hx₂)).2
          · intro hx₁
            exact ⟨Or.inl hx₁, hT₁A hx₁⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx₁ | hx₂, hnxA⟩
            · exact absurd (hT₁A hx₁) hnxA
            · exact hx₂
          · intro hx₂
            exact ⟨Or.inr hx₂, (Finset.mem_sdiff.mp (hT₂cA hx₂)).2⟩
  rw [hbij]
  simp only [R, Finset.card_product, Finset.card_powersetCard]
  congr 1
  have hAc : (Finset.univ \ A).card = Fintype.card α - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  rw [hAc]

/-- There are no `φ`-subsets meeting `A` in `j > φ` elements. -/
theorem card_powersetCard_inter_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) {φ j : ℕ} (hj : φ < j) :
    ((Finset.univ.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  have hcard : S.card = φ := (Finset.mem_powersetCard.mp hS).2
  have hle : (S ∩ A).card ≤ φ := hcard ▸ Finset.card_le_card Finset.inter_subset_left
  omega

/-- The uniform probability over `φ`-subsets that `#(S ∩ A) = j` equals the canonical
`TauCeti.Probability.hypergeometricMeasure` probability mass at `{j}`. -/
theorem card_powersetCard_inter_div_eq_hypergeometric {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (φ j : ℕ) :
    (((Finset.univ.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j).card : ℝ) /
        ((Fintype.card α).choose φ : ℝ) =
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) A.card φ).real {j} := by
  have hK : A.card ≤ Fintype.card α := by
    simpa using Finset.card_le_univ A
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hK j]
  by_cases hj : j ≤ φ
  · simp only [hj, ↓reduceIte]
    rw [card_powersetCard_inter_eq A hj, Nat.cast_mul]
  · have hlt : φ < j := Nat.lt_of_not_ge hj
    simp only [hj, ↓reduceIte]
    rw [card_powersetCard_inter_of_lt A hlt]
    simp

end HypergeometricCounting

end Papers.arxiv_2306_15428
