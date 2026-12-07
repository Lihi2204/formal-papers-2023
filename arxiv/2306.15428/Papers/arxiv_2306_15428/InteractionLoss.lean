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
public import Papers.arxiv_2306_15428.DataErrors
public import Papers.arxiv_2306_15428.RandomExtinction
public import Papers.arxiv_2306_15428.VarianceOptimality
public import Papers.arxiv_2306_15428.WeightedExtinction

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gradual Interaction Loss and Minimum Interaction-Strength Variance

Formalization of Section 8 (`main.tex:410-438`, Equation (16)) and Figure 11 (`bond_remove.png`) of
C. Jones, D. Zurell, and K. Wiesner, *Evaluating The Impact Of Species Specialisation On Ecological
Network Robustness Using Analytic Methods*, `arXiv:2306.15428v2`, under standard Lean axioms.

## Main declarations

- `interStrength`, `totalInterStrength`, `botInterUnits`, `interUnits`, `unitGraph`:
  integer interaction-strength totals and the unit-edge bipartite multigraph representation
  treating each unit of interaction strength as an edge (`main.tex:414`).
- `interLossDegProb_eq_hypergeometric`, `interLossDegProb_eq_ite`: exact hypergeometric law for
  remaining interaction strength `k'_A = k_A - j` after removing `φ` units of interaction
  strength (`main.tex:416-422`, Equation (16)).
- `interLossExtinctProb_eq_sum_hypergeometric`, `interLossExtinctProb_fullLoss_eq`,
  `interLossRobustnessMean_closedForm`, and threshold monotonicity (`Figure 11`).
- `species_fragile_inter_robust_witness`, `species_robust_inter_fragile_witness`: concrete
  networks demonstrating both directions of divergence between species-extinction robustness and
  interaction-loss robustness (`main.tex:437`).
- `almostUniform_minimizes_interStrengthVariance_and_maximizes_interLossRobustness` and
  `regular_minimizes_interStrengthVariance_and_maximizes_interLossRobustness`: minimum variance in
  secondary interaction strength maximizes robustness against interaction loss (`main.tex:437`).
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section InteractionUnits

variable {α β : Type*} [Fintype α]

/-- Total integer interaction strength `k_b = ∑_{a ~ b} w(a, b)` of secondary species `b`. -/
def interStrength (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (b : β) : ℕ :=
  ∑ a ∈ botNeighborFinset G b, w a b

/-- Total network interaction strength `E = ∑_{b} k_b` (`main.tex:414`). -/
def totalInterStrength [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) : ℕ :=
  ∑ b : β, interStrength G w b

lemma interStrength_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (b : β) :
    interStrength G w b = ∑ a ∈ botNeighborFinset G b, w a b := by
  unfold interStrength; rfl

lemma totalInterStrength_def [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) :
    totalInterStrength G w = ∑ b : β, interStrength G w b := by
  unfold totalInterStrength; rfl

/-- When `w` vanishes off edges of `G`, `interStrength G w b` equals the full sum over `α`. -/
lemma interStrength_eq_sum_univ (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (hw : ∀ a b, ¬G.Adj a b → w a b = 0) (b : β) :
    interStrength G w b = ∑ a : α, w a b := by
  classical
  rw [interStrength_def, botNeighborFinset_def]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦
    hw a b (by simpa [Finset.mem_filter] using ha)

/-- Under unit weights `w ≡ 1`, `interStrength` reduces to `secDeg`. -/
lemma interStrength_unit (G : BipartiteGraph α β) [DecidableRel G.Adj] (b : β) :
    interStrength G (fun _ _ ↦ 1) b = secDeg G b := by
  rw [interStrength_def, secDeg_def, Finset.sum_const, smul_eq_mul, mul_one]

/-- Under unit weights `w ≡ 1`, `totalInterStrength` reduces to `totalEdges`. -/
lemma totalInterStrength_unit [Fintype β] (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    totalInterStrength G (fun _ _ ↦ 1) = totalEdges G := by
  rw [totalInterStrength_def, ← sum_secDeg_eq_totalEdges]
  exact Finset.sum_congr rfl fun b _ ↦ interStrength_unit G b

lemma interStrength_le_totalInterStrength [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (b : β) :
    interStrength G w b ≤ totalInterStrength G w := by
  rw [totalInterStrength_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)

private def unitEmb {α β : Type*} (a : α) (b : β) : ℕ ↪ (α × β) × ℕ :=
  ⟨fun i ↦ ((a, b), i), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

/-- Discrete interaction units incident to secondary species `b`, indexed as `((a, b), i)` for
`a ∈ botNeighborFinset G b` and `i < w a b`. -/
def botInterUnits [DecidableEq α] [DecidableEq β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (b : β) : Finset ((α × β) × ℕ) :=
  (botNeighborFinset G b).biUnion fun a ↦ (Finset.range (w a b)).map (unitEmb a b)

/-- All `E` discrete interaction units across the network (`main.tex:414`). -/
def interUnits [Fintype β] [DecidableEq α] [DecidableEq β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) : Finset ((α × β) × ℕ) :=
  Finset.univ.biUnion fun b ↦ botInterUnits G w b

@[simp] lemma mem_botInterUnits [DecidableEq α] [DecidableEq β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (b : β) (u : (α × β) × ℕ) :
    u ∈ botInterUnits G w b ↔ u.1.2 = b ∧ G.Adj u.1.1 b ∧ u.2 < w u.1.1 b := by
  rcases u with ⟨⟨a, b'⟩, i⟩
  simp only [botInterUnits, Finset.mem_biUnion, mem_botNeighborFinset, Finset.mem_map,
    Finset.mem_range]
  constructor
  · rintro ⟨a', ha', i', hi', hEq⟩
    cases hEq
    exact ⟨rfl, ha', hi'⟩
  · rintro ⟨rfl, ha, hi⟩
    exact ⟨a, ha, i, hi, rfl⟩

@[simp] lemma mem_interUnits [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ) (u : (α × β) × ℕ) :
    u ∈ interUnits G w ↔ G.Adj u.1.1 u.1.2 ∧ u.2 < w u.1.1 u.1.2 := by
  simp only [interUnits, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_botInterUnits]
  exact ⟨fun ⟨_, hb, ha, hi⟩ ↦ hb ▸ ⟨ha, hi⟩, fun ⟨ha, hi⟩ ↦ ⟨u.1.2, rfl, ha, hi⟩⟩

lemma botInterUnits_subset_interUnits [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ) (b : β) :
    botInterUnits G w b ⊆ interUnits G w := by
  intro u hu
  rw [mem_botInterUnits] at hu
  rw [mem_interUnits]
  rcases hu with ⟨rfl, ha, hi⟩
  exact ⟨ha, hi⟩

lemma disjoint_botInterUnits [DecidableEq α] [DecidableEq β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) {b₁ b₂ : β} (hne : b₁ ≠ b₂) :
    Disjoint (botInterUnits G w b₁) (botInterUnits G w b₂) := by
  rw [Finset.disjoint_left]
  intro u h₁ h₂
  rw [mem_botInterUnits] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

@[simp] lemma card_botInterUnits [DecidableEq α] [DecidableEq β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (b : β) :
    (botInterUnits G w b).card = interStrength G w b := by
  rw [botInterUnits, Finset.card_biUnion]
  · simp_rw [Finset.card_map, Finset.card_range, interStrength_def]
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨i₂, _, hEq⟩
    cases hEq
    exact hne rfl

@[simp] lemma card_interUnits [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ) :
    (interUnits G w).card = totalInterStrength G w := by
  rw [interUnits, Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦ disjoint_botInterUnits G w hne)]
  simp_rw [card_botInterUnits, totalInterStrength_def]

/-- The canonical unit-edge bipartite graph on `↥(interUnits G w)` and `β`, treating each unit
of interaction strength as an edge (`main.tex:414`). -/
def unitGraph [Fintype β] [DecidableEq α] [DecidableEq β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) : BipartiteGraph ↥(interUnits G w) β :=
  BipartiteGraph.ofAdj fun u b ↦ u.1 ∈ botInterUnits G w b

instance instDecidableRelUnitGraph [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ) :
    DecidableRel (unitGraph G w).Adj :=
  fun u b ↦ inferInstanceAs (Decidable (u.1 ∈ botInterUnits G w b))

@[simp] lemma unitGraph_adj [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ)
    (u : ↥(interUnits G w)) (b : β) :
    (unitGraph G w).Adj u b ↔ u.1 ∈ botInterUnits G w b := Iff.rfl

lemma map_botNeighborFinset_unitGraph [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ) (b : β) :
    (botNeighborFinset (unitGraph G w) b).map ⟨Subtype.val, Subtype.val_injective⟩ =
      botInterUnits G w b := by
  ext x
  simp only [Finset.mem_map, mem_botNeighborFinset, unitGraph_adj, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu,
    fun hx ↦ ⟨⟨x, botInterUnits_subset_interUnits G w b hx⟩, hx, rfl⟩⟩

@[simp] lemma secDeg_unitGraph [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ) (b : β) :
    secDeg (unitGraph G w) b = interStrength G w b := by
  rw [secDeg_def, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
    map_botNeighborFinset_unitGraph, card_botInterUnits]

@[simp] lemma totalEdges_unitGraph [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℕ) :
    totalEdges (unitGraph G w) = totalInterStrength G w := by
  rw [← sum_secDeg_eq_totalEdges, totalInterStrength_def]
  exact Finset.sum_congr rfl fun b _ ↦ secDeg_unitGraph G w b

end InteractionUnits

section InteractionLossModel

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

/-- Interaction strength lost by secondary species `b` when unit set `U` is removed. -/
def lostInterStrength (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (U : Finset ((α × β) × ℕ)) (b : β) : ℕ :=
  (U ∩ botInterUnits G w b).card

/-- Remaining interaction strength `k'_b` of secondary species `b` after removing `U`. -/
def remainingInterStrength (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (U : Finset ((α × β) × ℕ)) (b : β) : ℕ :=
  interStrength G w b - lostInterStrength G w U b

lemma lostInterStrength_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (U : Finset ((α × β) × ℕ)) (b : β) :
    lostInterStrength G w U b = (U ∩ botInterUnits G w b).card := by
  unfold lostInterStrength; rfl

lemma remainingInterStrength_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (U : Finset ((α × β) × ℕ)) (b : β) :
    remainingInterStrength G w U b = interStrength G w b - lostInterStrength G w U b := by
  unfold remainingInterStrength; rfl

lemma lostInterStrength_le_interStrength (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (U : Finset ((α × β) × ℕ)) (b : β) :
    lostInterStrength G w U b ≤ interStrength G w b := by
  rw [lostInterStrength_def, ← card_botInterUnits G w b]
  exact Finset.card_le_card Finset.inter_subset_right

lemma remainingInterStrength_add_lostInterStrength (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (U : Finset ((α × β) × ℕ)) (b : β) :
    remainingInterStrength G w U b + lostInterStrength G w U b = interStrength G w b := by
  have h := lostInterStrength_le_interStrength G w U b
  rw [remainingInterStrength_def]
  omega

section NetworkInteractionLoss

variable [Fintype β]

/-- Probability `Pr(k'_b = k_b - j | φ)` under uniform removal of `φ` interaction units
(`main.tex:416-422`, Equation (16)). -/
noncomputable def interLossDegProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (φ : ℕ) (b : β) (j : ℕ) : ℝ :=
  (((interUnits G w).powersetCard φ).filter fun U ↦
      remainingInterStrength G w U b = interStrength G w b - j).card /
    ((totalInterStrength G w).choose φ : ℝ)

lemma interLossDegProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (φ : ℕ) (b : β) (j : ℕ) :
    interLossDegProb G w φ b j =
      (((interUnits G w).powersetCard φ).filter fun U ↦
          remainingInterStrength G w U b = interStrength G w b - j).card /
        ((totalInterStrength G w).choose φ : ℝ) := by
  unfold interLossDegProb; rfl

/-- Secondary species `b` goes extinct under unit removal `U` if it loses at least `thresh b`
units of interaction strength. -/
def isInterLossExtinctUnder (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (U : Finset ((α × β) × ℕ)) (b : β) : Prop :=
  thresh b ≤ lostInterStrength G w U b

/-- `φ`-element subsets of `interUnits G w` causing extinction of secondary species `b`. -/
def interLossExtinctSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) (b : β) : Finset (Finset ((α × β) × ℕ)) :=
  ((interUnits G w).powersetCard φ).filter fun U ↦ thresh b ≤ lostInterStrength G w U b

@[simp] lemma mem_interLossExtinctSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) (b : β) (U : Finset ((α × β) × ℕ)) :
    U ∈ interLossExtinctSubsets G w thresh φ b ↔
      U ⊆ interUnits G w ∧ U.card = φ ∧ isInterLossExtinctUnder G w thresh U b := by
  simp [interLossExtinctSubsets, Finset.mem_powersetCard, isInterLossExtinctUnder, and_assoc]

/-- Extinction probability `Pr(b extinct | φ)` under uniform removal of `φ` interaction units. -/
noncomputable def interLossExtinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) (b : β) : ℝ :=
  ((interLossExtinctSubsets G w thresh φ b).card : ℝ) /
    ((totalInterStrength G w).choose φ : ℝ)

/-- Network-averaged extinction probability `Pr(extinct | φ)` under interaction loss. -/
noncomputable def interLossAvgExtinctProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) : ℝ :=
  (∑ b : β, interLossExtinctProb G w thresh φ b) / (Fintype.card β : ℝ)

/-- Network-averaged survival probability `Pr(survive | φ)` under interaction loss. -/
noncomputable def interLossAvgSurviveProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) : ℝ :=
  (∑ b : β, (1 - interLossExtinctProb G w thresh φ b)) / (Fintype.card β : ℝ)

/-- Paper's literal robustness `R` under interaction loss (`main.tex:437`). -/
noncomputable def interLossRobustnessPaper (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) : ℝ :=
  robustnessPaperOfCurve (totalInterStrength G w) (interLossAvgSurviveProb G w thresh)

/-- Normalized `(E + 1)`-mean robustness under interaction loss. -/
noncomputable def interLossRobustnessMean (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) : ℝ :=
  robustnessMeanOfCurve (totalInterStrength G w) (interLossAvgSurviveProb G w thresh)

/-- Trapezoidal area robustness under interaction loss. -/
noncomputable def interLossRobustnessTrap (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) : ℝ :=
  robustnessTrapOfCurve (totalInterStrength G w) (interLossAvgSurviveProb G w thresh)

lemma interLossExtinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) (b : β) :
    interLossExtinctProb G w thresh φ b =
      ((interLossExtinctSubsets G w thresh φ b).card : ℝ) /
        ((totalInterStrength G w).choose φ : ℝ) := by
  unfold interLossExtinctProb; rfl

lemma interLossAvgExtinctProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) :
    interLossAvgExtinctProb G w thresh φ =
      (∑ b : β, interLossExtinctProb G w thresh φ b) / (Fintype.card β : ℝ) := by
  unfold interLossAvgExtinctProb; rfl

lemma interLossAvgSurviveProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) :
    interLossAvgSurviveProb G w thresh φ =
      (∑ b : β, (1 - interLossExtinctProb G w thresh φ b)) / (Fintype.card β : ℝ) := by
  unfold interLossAvgSurviveProb; rfl

lemma interLossRobustnessPaper_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) :
    interLossRobustnessPaper G w thresh =
      robustnessPaperOfCurve (totalInterStrength G w) (interLossAvgSurviveProb G w thresh) := by
  unfold interLossRobustnessPaper; rfl

lemma interLossRobustnessMean_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) :
    interLossRobustnessMean G w thresh =
      robustnessMeanOfCurve (totalInterStrength G w) (interLossAvgSurviveProb G w thresh) := by
  unfold interLossRobustnessMean; rfl

lemma interLossRobustnessTrap_def (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (thresh : β → ℕ) :
    interLossRobustnessTrap G w thresh =
      robustnessTrapOfCurve (totalInterStrength G w) (interLossAvgSurviveProb G w thresh) := by
  unfold interLossRobustnessTrap; rfl

private lemma card_interUnits_filter_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (φ : ℕ) (b : β) (P : ℕ → Prop) [DecidablePred P] :
    (((interUnits G w).powersetCard φ).filter fun U ↦ P (lostInterStrength G w U b)).card =
      ((Finset.univ.powersetCard φ).filter fun S : Finset ↥(interUnits G w) ↦
        P (lostNeighbors (unitGraph G w) S b).card).card := by
  classical
  let emb : ↥(interUnits G w) ↪ (α × β) × ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.card_bij (fun U _ ↦ Finset.univ.filter fun u : ↥(interUnits G w) ↦ u.1 ∈ U)
    ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU ⊢
    rcases hU with ⟨⟨hUsub, hUcard⟩, hP⟩
    have hmap : (Finset.univ.filter fun u : ↥(interUnits G w) ↦ u.1 ∈ U).map emb = U := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hUsub hx⟩, hx, rfl⟩⟩
    have hcard : (Finset.univ.filter fun u : ↥(interUnits G w) ↦ u.1 ∈ U).card = φ := by
      rw [← Finset.card_map emb, hmap, hUcard]
    have hinter :
        (lostNeighbors (unitGraph G w)
          (Finset.univ.filter fun u : ↥(interUnits G w) ↦ u.1 ∈ U) b).map emb =
        U ∩ botInterUnits G w b := by
      ext x
      simp only [lostNeighbors_def, Finset.mem_map, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_botNeighborFinset, unitGraph_adj, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, ⟨huU, hub⟩, hux⟩ ↦ hux ▸ ⟨huU, hub⟩,
        fun ⟨hxU, hxb⟩ ↦ ⟨⟨x, botInterUnits_subset_interUnits G w b hxb⟩, ⟨hxU, hxb⟩, rfl⟩⟩
    refine ⟨hcard, ?_⟩
    rwa [← Finset.card_map emb, hinter, ← lostInterStrength_def]
  · intro U₁ hU₁ U₂ hU₂ hEq
    have hsub₁ : U₁ ⊆ interUnits G w :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU₁).1).1
    have hsub₂ : U₂ ⊆ interUnits G w :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU₂).1).1
    have hmap₁ : (Finset.univ.filter fun u : ↥(interUnits G w) ↦ u.1 ∈ U₁).map emb = U₁ := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hsub₁ hx⟩, hx, rfl⟩⟩
    have hmap₂ : (Finset.univ.filter fun u : ↥(interUnits G w) ↦ u.1 ∈ U₂).map emb = U₂ := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hsub₂ hx⟩, hx, rfl⟩⟩
    rw [← hmap₁, ← hmap₂, hEq]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    rcases hS with ⟨hScard, hP⟩
    refine ⟨S.map emb, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_map, hScard, and_true]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
        exact u.2
      · have hinter : (S.map emb) ∩ botInterUnits G w b =
            (lostNeighbors (unitGraph G w) S b).map emb := by
          ext x
          simp only [lostNeighbors_def, Finset.mem_inter, Finset.mem_map, mem_botNeighborFinset,
            unitGraph_adj, emb, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨⟨u, huS, hux⟩, hxb⟩ ↦ ⟨u, ⟨huS, hux ▸ hxb⟩, hux⟩,
            fun ⟨u, ⟨huS, hub⟩, hux⟩ ↦ ⟨⟨u, huS, hux⟩, hux ▸ hub⟩⟩
        rw [lostInterStrength_def, hinter, Finset.card_map]
        exact hP
    · ext u
      simp [emb]

/-- Interaction-loss extinction probability equals `extinctProb` on `unitGraph G w`. -/
theorem interLossExtinctProb_eq_extinctProb_unitGraph (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) (b : β) :
    interLossExtinctProb G w thresh φ b = extinctProb (unitGraph G w) thresh φ b := by
  rw [interLossExtinctProb_def, extinctProb_def (unitGraph G w) thresh φ b,
    interLossExtinctSubsets]
  have hcard : Fintype.card ↥(interUnits G w) = totalInterStrength G w := by
    rw [Fintype.card_coe, card_interUnits]
  rw [hcard]
  congr 2
  classical
  have hL :
      ((interUnits G w).powersetCard φ).filter (fun U ↦ thresh b ≤ lostInterStrength G w U b) =
        ((interUnits G w).powersetCard φ).filter
          (fun U ↦ thresh b ≤ lostInterStrength G w U b) :=
    Finset.filter_congr (fun _ _ ↦ Iff.rfl)
  have hR :
      extinctSubsets (unitGraph G w) thresh φ b =
        (Finset.univ.powersetCard φ).filter (fun S : Finset ↥(interUnits G w) ↦
          thresh b ≤ (lostNeighbors (unitGraph G w) S b).card) := by
    ext S
    simp only [mem_extinctSubsets, isExtinctUnder_iff, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
  rw [hL, hR]
  exact card_interUnits_filter_eq G w φ b (fun m ↦ thresh b ≤ m)

/-- Network-averaged interaction-loss extinction probability equals `avgExtinctProb` on
`unitGraph G w`. -/
theorem interLossAvgExtinctProb_eq_avgExtinctProb_unitGraph (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) :
    interLossAvgExtinctProb G w thresh φ = avgExtinctProb (unitGraph G w) thresh φ := by
  rw [interLossAvgExtinctProb_def, avgExtinctProb_def]
  simp_rw [interLossExtinctProb_eq_extinctProb_unitGraph]

/-- Network-averaged interaction-loss survival probability equals `avgSurviveProb` on
`unitGraph G w`. -/
theorem interLossAvgSurviveProb_eq_avgSurviveProb_unitGraph (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) :
    interLossAvgSurviveProb G w thresh φ = avgSurviveProb (unitGraph G w) thresh φ := by
  rw [interLossAvgSurviveProb_def, avgSurviveProb_def]
  simp_rw [interLossExtinctProb_eq_extinctProb_unitGraph]

/-- Interaction-loss `interLossRobustnessMean` equals `robustnessMean` on `unitGraph G w`. -/
theorem interLossRobustnessMean_eq_robustnessMean_unitGraph (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) :
    interLossRobustnessMean G w thresh = robustnessMean (unitGraph G w) thresh := by
  rw [interLossRobustnessMean_def, robustnessMean_def, Fintype.card_coe, card_interUnits]
  congr 1
  ext φ
  exact interLossAvgSurviveProb_eq_avgSurviveProb_unitGraph G w thresh φ

/-- Interaction-loss `interLossRobustnessPaper` equals `robustnessPaper` on `unitGraph G w`. -/
theorem interLossRobustnessPaper_eq_robustnessPaper_unitGraph (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) :
    interLossRobustnessPaper G w thresh = robustnessPaper (unitGraph G w) thresh := by
  rw [interLossRobustnessPaper_def, robustnessPaper_def, Fintype.card_coe, card_interUnits]
  congr 1
  ext φ
  exact interLossAvgSurviveProb_eq_avgSurviveProb_unitGraph G w thresh φ

/-- Interaction-loss `interLossRobustnessTrap` equals `robustnessTrap` on `unitGraph G w`. -/
theorem interLossRobustnessTrap_eq_robustnessTrap_unitGraph (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) :
    interLossRobustnessTrap G w thresh = robustnessTrap (unitGraph G w) thresh := by
  rw [interLossRobustnessTrap_def, robustnessTrap_def, Fintype.card_coe, card_interUnits]
  congr 1
  ext φ
  exact interLossAvgSurviveProb_eq_avgSurviveProb_unitGraph G w thresh φ

/-- Hypergeometric law for `Pr(k'_b = k_b - j | φ)` under uniform removal of `φ` interaction
units (`main.tex:416-422`, Equation (16)). -/
theorem interLossDegProb_eq_hypergeometric (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (φ : ℕ) (b : β) {j : ℕ} (hj : j ≤ interStrength G w b) :
    interLossDegProb G w φ b j =
      (TauCeti.Probability.hypergeometricMeasure
        (totalInterStrength G w) (interStrength G w b) φ).real {j} := by
  classical
  have hcard : Fintype.card ↥(interUnits G w) = totalInterStrength G w := by
    rw [Fintype.card_coe, card_interUnits]
  have hcongr :
      ((interUnits G w).powersetCard φ).filter (fun U ↦
          remainingInterStrength G w U b = interStrength G w b - j) =
        ((interUnits G w).powersetCard φ).filter (fun U ↦
          lostInterStrength G w U b = j) := by
    ext U
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    have hsum := remainingInterStrength_add_lostInterStrength G w U b
    omega
  rw [interLossDegProb_def, hcongr, card_interUnits_filter_eq G w φ b (fun m ↦ m = j)]
  have hdeg : secDeg (unitGraph G w) b = interStrength G w b := secDeg_unitGraph G w b
  have hunit := extinct_degree_prob_eq_hypergeometric (unitGraph G w) φ b (j := j) (hdeg ▸ hj)
  have hcongr2 :
      (Finset.univ.powersetCard φ).filter (fun S : Finset ↥(interUnits G w) ↦
          remainingDeg (unitGraph G w) S b = secDeg (unitGraph G w) b - j) =
        (Finset.univ.powersetCard φ).filter (fun S : Finset ↥(interUnits G w) ↦
          (lostNeighbors (unitGraph G w) S b).card = j) := by
    ext S
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    have hsum := remainingDeg_add_lostNeighbors (unitGraph G w) S b
    have hj' : j ≤ secDeg (unitGraph G w) b := hdeg ▸ hj
    omega
  rw [hcongr2] at hunit
  rwa [hcard, hdeg] at hunit

/-- Literal piecewise binomial formula for `Pr(k'_b = k_b - j | φ)` (`main.tex:416-422`,
Equation (16)). -/
theorem interLossDegProb_eq_ite (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (φ : ℕ) (b : β) {j : ℕ} (hj : j ≤ interStrength G w b) :
    interLossDegProb G w φ b j =
      if j ≤ φ then
        ((interStrength G w b).choose j *
          (totalInterStrength G w - interStrength G w b).choose (φ - j) : ℝ) /
          ((totalInterStrength G w).choose φ : ℝ)
      else 0 := by
  rw [interLossDegProb_eq_hypergeometric G w φ b hj,
    TauCeti.Probability.hypergeometricMeasure_real_singleton
      (interStrength_le_totalInterStrength G w b) j]

/-- Hypergeometric tail sum for `interLossExtinctProb` (`main.tex:424`). -/
theorem interLossExtinctProb_eq_sum_hypergeometric (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) (φ : ℕ) (b : β) :
    interLossExtinctProb G w thresh φ b =
      ∑ j ∈ Finset.Icc (thresh b) (interStrength G w b),
        (TauCeti.Probability.hypergeometricMeasure
          (totalInterStrength G w) (interStrength G w b) φ).real {j} := by
  rw [interLossExtinctProb_eq_extinctProb_unitGraph,
    extinctProb_eq_sum_hypergeometric (unitGraph G w) thresh φ b,
    Fintype.card_coe, card_interUnits, secDeg_unitGraph]

/-- Closed-form interaction-loss extinction probability when full interaction strength `k_b` must
be lost (`thresh = interStrength G w`). -/
theorem interLossExtinctProb_fullLoss_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) (φ : ℕ) (b : β) :
    interLossExtinctProb G w (interStrength G w) φ b =
      if interStrength G w b ≤ φ then
        ((totalInterStrength G w - interStrength G w b).choose (φ - interStrength G w b) : ℝ) /
          ((totalInterStrength G w).choose φ : ℝ)
      else 0 := by
  rw [interLossExtinctProb_eq_sum_hypergeometric, Finset.Icc_self, Finset.sum_singleton,
    TauCeti.Probability.hypergeometricMeasure_real_singleton
      (interStrength_le_totalInterStrength G w b)]
  by_cases h : interStrength G w b ≤ φ <;> simp [h]

/-- Chu-Vandermonde closed form for `interLossRobustnessMean`. -/
theorem interLossRobustnessMean_closedForm [Nonempty β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℕ) (thresh : β → ℕ) :
    interLossRobustnessMean G w thresh =
      (∑ b : β, ((min (thresh b) (interStrength G w b + 1) : ℕ) : ℝ) /
          ((interStrength G w b : ℝ) + 1)) / (Fintype.card β : ℝ) := by
  rw [interLossRobustnessMean_eq_robustnessMean_unitGraph,
    robustnessMean_closedForm (unitGraph G w) thresh]
  simp_rw [secDeg_unitGraph]

/-- Monotonicity of interaction-loss survival probability in the extinction threshold (`Figure 11`,
`bond_remove.png`, `main.tex:426-435`). -/
theorem interLossAvgSurviveProb_mono_thresh (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) {thresh₁ thresh₂ : β → ℕ} (ht : ∀ b : β, thresh₁ b ≤ thresh₂ b)
    (φ : ℕ) :
    interLossAvgSurviveProb G w thresh₁ φ ≤ interLossAvgSurviveProb G w thresh₂ φ := by
  rw [interLossAvgSurviveProb_def, interLossAvgSurviveProb_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)
  have hsub : interLossExtinctSubsets G w thresh₂ φ b ⊆
      interLossExtinctSubsets G w thresh₁ φ b := by
    intro U hU
    simp only [mem_interLossExtinctSubsets, isInterLossExtinctUnder] at hU ⊢
    exact ⟨hU.1, hU.2.1, (ht b).trans hU.2.2⟩
  have hle : interLossExtinctProb G w thresh₂ φ b ≤ interLossExtinctProb G w thresh₁ φ b := by
    rw [interLossExtinctProb_def, interLossExtinctProb_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  linarith

/-- Monotonicity of `interLossRobustnessMean` in the sensitivity threshold `T` (`Figure 11`). -/
theorem interLossRobustnessMean_mono_sensitivity (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    interLossRobustnessMean G w (fun b ↦ sensitivityThresh T₁ (interStrength G w b)) ≤
      interLossRobustnessMean G w (fun b ↦ sensitivityThresh T₂ (interStrength G w b)) := by
  rw [interLossRobustnessMean_def, interLossRobustnessMean_def]
  refine robustnessMeanOfCurve_mono fun φ _ ↦
    interLossAvgSurviveProb_mono_thresh G w (fun b ↦ ?_) φ
  rw [sensitivityThresh_def, sensitivityThresh_def]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _))

/-- Monotonicity of `interLossRobustnessPaper` in the sensitivity threshold `T` (`Figure 11`). -/
theorem interLossRobustnessPaper_mono_sensitivity (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    interLossRobustnessPaper G w (fun b ↦ sensitivityThresh T₁ (interStrength G w b)) ≤
      interLossRobustnessPaper G w (fun b ↦ sensitivityThresh T₂ (interStrength G w b)) := by
  rw [interLossRobustnessPaper_def, interLossRobustnessPaper_def]
  refine robustnessPaperOfCurve_mono fun φ _ ↦
    interLossAvgSurviveProb_mono_thresh G w (fun b ↦ ?_) φ
  rw [sensitivityThresh_def, sensitivityThresh_def]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _))

/-- Monotonicity of `interLossRobustnessTrap` in the sensitivity threshold `T` (`Figure 11`). -/
theorem interLossRobustnessTrap_mono_sensitivity (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℕ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    interLossRobustnessTrap G w (fun b ↦ sensitivityThresh T₁ (interStrength G w b)) ≤
      interLossRobustnessTrap G w (fun b ↦ sensitivityThresh T₂ (interStrength G w b)) := by
  rw [interLossRobustnessTrap_def, interLossRobustnessTrap_def]
  refine robustnessTrapOfCurve_mono fun φ _ ↦
    interLossAvgSurviveProb_mono_thresh G w (fun b ↦ ?_) φ
  rw [sensitivityThresh_def, sensitivityThresh_def]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _))

end NetworkInteractionLoss

end InteractionLossModel

section SpeciesVsInteractionDivergence

/-- Cast integer edge weights `w : α → β → ℕ` to real weights for the species-removal model. -/
def realWeights {α β : Type*} (w : α → β → ℕ) : α → β → ℝ :=
  fun a b ↦ (w a b : ℝ)

private lemma botNeighbor_complete {n m : ℕ} (b : Fin m) :
    botNeighborFinset (BipartiteGraph.completeGraph (Fin n) (Fin m)) b = Finset.univ := by
  ext a
  simp [mem_botNeighborFinset]

private lemma weighted_curve_eval {n : ℕ} (w : Fin n → Fin 1 → ℝ) (thresh : Fin 1 → ℝ)
    (surv : ℕ → ℝ)
    (hsurv : ∀ φ ≤ n, weightedAvgSurviveProb
      (BipartiteGraph.completeGraph (Fin n) (Fin 1)) w thresh φ = surv φ) :
    weightedRobustnessMean (BipartiteGraph.completeGraph (Fin n) (Fin 1)) w thresh =
      robustnessMeanOfCurve n surv ∧
    weightedRobustnessTrap (BipartiteGraph.completeGraph (Fin n) (Fin 1)) w thresh =
      robustnessTrapOfCurve n surv ∧
    weightedRobustnessPaper (BipartiteGraph.completeGraph (Fin n) (Fin 1)) w thresh =
      robustnessPaperOfCurve n surv := by
  have h1 : ∀ φ ∈ Finset.range (n + 1),
      weightedAvgSurviveProb (BipartiteGraph.completeGraph (Fin n) (Fin 1)) w thresh φ = surv φ :=
    fun φ hφ ↦ hsurv φ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hφ))
  have h2 : ∀ φ ∈ Finset.Ico 1 n,
      weightedAvgSurviveProb (BipartiteGraph.completeGraph (Fin n) (Fin 1)) w thresh φ = surv φ :=
    fun φ hφ ↦ hsurv φ (Finset.mem_Ico.mp hφ).2.le
  refine ⟨?_, ?_, ?_⟩
  · rw [weightedRobustnessMean_def, robustnessMeanOfCurve_def, robustnessMeanOfCurve_def,
      Fintype.card_fin]
    exact congrArg (· / _) (Finset.sum_congr rfl h1)
  · rw [weightedRobustnessTrap_def, robustnessTrapOfCurve_def, robustnessTrapOfCurve_def,
      Fintype.card_fin, hsurv 0 (Nat.zero_le n), hsurv n le_rfl]
    congr 2
    exact Finset.sum_congr rfl h2
  · rw [weightedRobustnessPaper_def, robustnessPaperOfCurve_def, robustnessPaperOfCurve_def,
      Fintype.card_fin]
    exact congrArg (· / _) (Finset.sum_congr rfl h1)

private lemma interLoss_step_curve {α : Type*} [Fintype α] [DecidableEq α]
    (G : BipartiteGraph α (Fin 1)) [DecidableRel G.Adj] (w : α → Fin 1 → ℕ)
    (thresh : Fin 1 → ℕ) (ht : thresh 0 ≤ interStrength G w 0) :
    let E := totalInterStrength G w
    let surv : ℕ → ℝ := fun φ ↦ if φ < thresh 0 then 1 else 0
    interLossRobustnessMean G w thresh = (thresh 0 : ℝ) / ((E : ℝ) + 1) ∧
    interLossRobustnessPaper G w thresh = (thresh 0 : ℝ) / (E : ℝ) ∧
    interLossRobustnessTrap G w thresh = robustnessTrapOfCurve E surv := by
  classical
  have hE : totalInterStrength G w = interStrength G w 0 := by
    rw [totalInterStrength_def, Fin.sum_univ_one]
  have hfull : ∀ b : Fin 1, secDeg (unitGraph G w) b = Fintype.card ↥(interUnits G w) := by
    intro b
    obtain rfl : b = 0 := Subsingleton.elim b 0
    rw [secDeg_unitGraph, Fintype.card_coe, card_interUnits, hE]
  have hsurv : ∀ φ ≤ totalInterStrength G w,
      interLossAvgSurviveProb G w thresh φ = if φ < thresh 0 then 1 else 0 := by
    intro φ hφ
    rw [interLossAvgSurviveProb_eq_avgSurviveProb_unitGraph, avgSurviveProb_eq_one_sub,
      avgExtinctProb_def, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one,
      extinctProb_fullDeg_eq (unitGraph G w) thresh (by rwa [Fintype.card_coe, card_interUnits])
        0 (hfull 0)]
    by_cases hlt : φ < thresh 0
    · simp [hlt, show ¬thresh 0 ≤ φ by omega]
    · simp [hlt, show thresh 0 ≤ φ by omega]
  have hmean :
      interLossRobustnessMean G w thresh =
        (thresh 0 : ℝ) / ((totalInterStrength G w : ℝ) + 1) := by
    rw [interLossRobustnessMean_eq_robustnessMean_unitGraph,
      robustnessMean_fullDeg_eq (unitGraph G w) thresh (thresh 0) hfull
        (fun b ↦ by obtain rfl : b = 0 := Subsingleton.elim b 0; rfl)
        (by rw [Fintype.card_coe, card_interUnits, hE]; exact ht),
      Fintype.card_coe, card_interUnits]
  have hpaper :
      interLossRobustnessPaper G w thresh =
        (thresh 0 : ℝ) / (totalInterStrength G w : ℝ) := by
    rw [interLossRobustnessPaper_eq_robustnessPaper_unitGraph,
      robustnessPaper_fullDeg_eq (unitGraph G w) thresh (thresh 0) hfull
        (fun b ↦ by obtain rfl : b = 0 := Subsingleton.elim b 0; rfl)
        (by rw [Fintype.card_coe, card_interUnits, hE]; exact ht),
      Fintype.card_coe, card_interUnits]
  have htrap : interLossRobustnessTrap G w thresh =
      robustnessTrapOfCurve (totalInterStrength G w) (fun φ ↦ if φ < thresh 0 then 1 else 0) := by
    rw [interLossRobustnessTrap_def, robustnessTrapOfCurve_def, robustnessTrapOfCurve_def,
      hsurv 0 (Nat.zero_le _), hsurv (totalInterStrength G w) le_rfl]
    congr 2
    exact Finset.sum_congr rfl fun φ hφ ↦ hsurv φ (Finset.mem_Ico.mp hφ).2.le
  exact ⟨hmean, hpaper, htrap⟩

/-- Concrete network witness fragile against primary species loss yet robust against interaction
loss at sensitivity threshold `T = 7 / 10` (`main.tex:437`): on `K_{4,1}` with integer weights
`(1, 1, 1, 17)`, `R_species < R_inter` holds across all three robustness definitions (`Mean`:
`1 / 2 < 2 / 3`, `Trap`: `1 / 2 < 27 / 40`, `Paper`: `5 / 8 < 7 / 10`). -/
theorem species_fragile_inter_robust_witness :
    let G := BipartiteGraph.completeGraph (Fin 4) (Fin 1)
    let w : Fin 4 → Fin 1 → ℕ := fun a _ ↦ if a = 3 then 17 else 1
    let thresh_sp : Fin 1 → ℝ := propThresh G (realWeights w) (7 / 10)
    let thresh_in : Fin 1 → ℕ :=
      fun b ↦ sensitivityThresh (7 / 10) (interStrength G w b)
    weightedRobustnessMean G (realWeights w) thresh_sp <
        interLossRobustnessMean G w thresh_in ∧
      weightedRobustnessTrap G (realWeights w) thresh_sp <
        interLossRobustnessTrap G w thresh_in ∧
      weightedRobustnessPaper G (realWeights w) thresh_sp <
        interLossRobustnessPaper G w thresh_in := by
  classical
  let G := BipartiteGraph.completeGraph (Fin 4) (Fin 1)
  let w : Fin 4 → Fin 1 → ℕ := fun a _ ↦ if a = 3 then 17 else 1
  let thresh_sp : Fin 1 → ℝ := propThresh G (realWeights w) (7 / 10)
  let thresh_in : Fin 1 → ℕ :=
    fun b ↦ sensitivityThresh (7 / 10) (interStrength G w b)
  have hk : interStrength G w 0 = 20 := by
    rw [interStrength_def, botNeighbor_complete, Fin.sum_univ_four]
    norm_num [w]
  have hE : totalInterStrength G w = 20 := by
    rw [totalInterStrength_def, Fin.sum_univ_one, hk]
  have htot : totalWeight G (realWeights w) 0 = 20 := by
    rw [totalWeight_def, botNeighbor_complete, Fin.sum_univ_four]
    norm_num [realWeights, w]
  have ht_sp : thresh_sp 0 = 14 := by
    rw [show thresh_sp 0 = propThresh G (realWeights w) (7 / 10) 0 from rfl,
      propThresh_def, htot]
    norm_num
  have ht_in : thresh_in 0 = 14 := by
    rw [show thresh_in 0 = sensitivityThresh (7 / 10) (interStrength G w 0) from rfl,
      sensitivityThresh_def, hk, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hsp_ext : ∀ S : Finset (Fin 4),
      thresh_sp 0 ≤ lostWeight G (realWeights w) S 0 ↔ (3 : Fin 4) ∈ S := by
    intro S
    rw [ht_sp, lostWeight_def, lostNeighbors_def, botNeighbor_complete, Finset.inter_univ]
    constructor
    · intro h
      by_contra h3
      have hsub : S ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
        intro a ha
        fin_cases a <;> simp_all
      have hle : ∑ a ∈ S, realWeights w a 0 ≤
          ∑ a ∈ ({0, 1, 2} : Finset (Fin 4)), realWeights w a 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ by
          dsimp [realWeights, w]; split_ifs <;> norm_num
      have hsum3 : ∑ a ∈ ({0, 1, 2} : Finset (Fin 4)), realWeights w a 0 = 3 := by
        norm_num [realWeights, w]
      linarith
    · intro h3
      have hle : realWeights w 3 0 ≤ ∑ a ∈ S, realWeights w a 0 :=
        Finset.single_le_sum (f := fun a ↦ realWeights w a 0)
          (fun a _ ↦ by unfold realWeights w; split_ifs <;> norm_num) h3
      have hw3 : realWeights w 3 0 = 17 := by norm_num [realWeights, w]
      linarith
  have hsp_surv : ∀ φ ≤ 4,
      weightedAvgSurviveProb G (realWeights w) thresh_sp φ =
        (4 - (φ : ℝ)) / 4 := by
    intro φ hφ
    rw [weightedAvgSurviveProb_def, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one,
      weightedExtinctProb_def, Fintype.card_fin]
    have hfilt :
        weightedExtinctSubsets G (realWeights w) thresh_sp φ 0 =
          (Finset.univ.powersetCard φ).filter (fun S : Finset (Fin 4) ↦ (3 : Fin 4) ∈ S) := by
      ext S
      simp only [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, hsp_ext,
        Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [hfilt]
    cases φ with
    | zero =>
      have hempty : ((Finset.univ : Finset (Fin 4)).powersetCard 0).filter
          (fun S : Finset (Fin 4) ↦ (3 : Fin 4) ∈ S) = ∅ := by decide
      rw [hempty, Finset.card_empty]
      norm_num
    | succ k =>
      have hk4 : k ≤ 3 := by omega
      have hR : (3 : ℕ).choose k =
          ((Finset.univ.erase (3 : Fin 4)).powersetCard k).card := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      have hcard_in :
          (((Finset.univ : Finset (Fin 4)).powersetCard (k + 1)).filter
            (fun S : Finset (Fin 4) ↦ (3 : Fin 4) ∈ S)).card = (3 : ℕ).choose k := by
        rw [hR]
        refine Finset.card_bij (fun (S : Finset (Fin 4)) _ ↦ S.erase 3) ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase 3 (Finset.subset_univ S),
            by rw [Finset.card_erase_of_mem hS.2]; omega⟩
        · intro S₁ hS₁ S₂ hS₂ hEq
          have h1 : (3 : Fin 4) ∈ S₁ := (Finset.mem_filter.mp hS₁).2
          have h2 : (3 : Fin 4) ∈ S₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have h3T : (3 : Fin 4) ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
          refine ⟨insert 3 T, ?_, Finset.erase_insert h3T⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_insert, true_or, and_true]
          rw [Finset.card_insert_of_notMem h3T, hT.2]
      rw [hcard_in]
      interval_cases k <;> norm_num [Nat.choose]
  obtain ⟨hsp_mean, hsp_trap, hsp_paper⟩ :=
    weighted_curve_eval (realWeights w) thresh_sp (fun φ ↦ (4 - (φ : ℝ)) / 4) hsp_surv
  have hsp_mean_val : weightedRobustnessMean G (realWeights w) thresh_sp = 1 / 2 := by
    rw [hsp_mean, robustnessMeanOfCurve_def]
    norm_num [Finset.sum_range_succ]
  have hsp_trap_val : weightedRobustnessTrap G (realWeights w) thresh_sp = 1 / 2 := by
    rw [hsp_trap, robustnessTrapOfCurve_def]
    have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
    rw [hIco]
    norm_num
  have hsp_paper_val : weightedRobustnessPaper G (realWeights w) thresh_sp = 5 / 8 := by
    rw [hsp_paper, robustnessPaperOfCurve_def]
    norm_num [Finset.sum_range_succ]
  obtain ⟨hin_mean, hin_paper, hin_trap⟩ :=
    interLoss_step_curve G w thresh_in (by rw [ht_in, hk]; decide)
  have hin_mean_val : interLossRobustnessMean G w thresh_in = 2 / 3 := by
    rw [hin_mean, ht_in, hE]
    norm_num
  have hin_paper_val : interLossRobustnessPaper G w thresh_in = 7 / 10 := by
    rw [hin_paper, ht_in, hE]
    norm_num
  have hin_trap_val : interLossRobustnessTrap G w thresh_in = 27 / 40 := by
    rw [hin_trap, hE, ht_in, robustnessTrapOfCurve_def]
    have hsum : ∑ φ ∈ Finset.Ico 1 20, (if φ < 14 then (1 : ℝ) else 0) = 13 := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Ico 1 20).filter (· < 14) = Finset.Ico 1 14 := by
        ext φ; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      norm_num
    rw [hsum]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · change weightedRobustnessMean G (realWeights w) thresh_sp <
      interLossRobustnessMean G w thresh_in
    rw [hsp_mean_val, hin_mean_val]; norm_num
  · change weightedRobustnessTrap G (realWeights w) thresh_sp <
      interLossRobustnessTrap G w thresh_in
    rw [hsp_trap_val, hin_trap_val]; norm_num
  · change weightedRobustnessPaper G (realWeights w) thresh_sp <
      interLossRobustnessPaper G w thresh_in
    rw [hsp_paper_val, hin_paper_val]; norm_num

/-- Concrete network witness robust against primary species loss yet fragile against interaction
loss at sensitivity threshold `T = 3 / 5` (`main.tex:437`, "and vice versa"): on `K_{2,1}` with
uniform integer weights `(5, 5)`, `R_inter < R_species` holds across all three robustness
definitions (`Mean`: `6 / 11 < 2 / 3`, `Trap`: `11 / 20 < 3 / 4`, `Paper`: `3 / 5 < 1`). -/
theorem species_robust_inter_fragile_witness :
    let G := BipartiteGraph.completeGraph (Fin 2) (Fin 1)
    let w : Fin 2 → Fin 1 → ℕ := fun _ _ ↦ 5
    let thresh_sp : Fin 1 → ℝ := propThresh G (realWeights w) (3 / 5)
    let thresh_in : Fin 1 → ℕ :=
      fun b ↦ sensitivityThresh (3 / 5) (interStrength G w b)
    interLossRobustnessMean G w thresh_in <
        weightedRobustnessMean G (realWeights w) thresh_sp ∧
      interLossRobustnessTrap G w thresh_in <
        weightedRobustnessTrap G (realWeights w) thresh_sp ∧
      interLossRobustnessPaper G w thresh_in <
        weightedRobustnessPaper G (realWeights w) thresh_sp := by
  classical
  let G := BipartiteGraph.completeGraph (Fin 2) (Fin 1)
  let w : Fin 2 → Fin 1 → ℕ := fun _ _ ↦ 5
  let thresh_sp : Fin 1 → ℝ := propThresh G (realWeights w) (3 / 5)
  let thresh_in : Fin 1 → ℕ :=
    fun b ↦ sensitivityThresh (3 / 5) (interStrength G w b)
  have hk : interStrength G w 0 = 10 := by
    rw [interStrength_def, botNeighbor_complete, Fin.sum_univ_two]
    norm_num [w]
  have hE : totalInterStrength G w = 10 := by
    rw [totalInterStrength_def, Fin.sum_univ_one, hk]
  have htot : totalWeight G (realWeights w) 0 = 10 := by
    rw [totalWeight_def, botNeighbor_complete, Fin.sum_univ_two]
    norm_num [realWeights, w]
  have ht_sp : thresh_sp 0 = 6 := by
    rw [show thresh_sp 0 = propThresh G (realWeights w) (3 / 5) 0 from rfl,
      propThresh_def, htot]
    norm_num
  have ht_in : thresh_in 0 = 6 := by
    rw [show thresh_in 0 = sensitivityThresh (3 / 5) (interStrength G w 0) from rfl,
      sensitivityThresh_def, hk, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hsp_surv : ∀ φ ≤ 2,
      weightedAvgSurviveProb G (realWeights w) thresh_sp φ =
        if φ < 2 then 1 else 0 := by
    intro φ hφ
    rw [weightedAvgSurviveProb_def, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one,
      weightedExtinctProb_def, Fintype.card_fin]
    rcases φ with _ | _ | _ | φ
    · have hempty : weightedExtinctSubsets G (realWeights w) thresh_sp 0 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, ht_sp] at hS
        have hS0 : S = ∅ := Finset.card_eq_zero.mp hS.1
        subst hS0
        simp only [lostWeight_def, lostNeighbors_def, Finset.empty_inter, Finset.sum_empty] at hS
        linarith
      rw [hempty, Finset.card_empty]
      norm_num
    · have hempty : weightedExtinctSubsets G (realWeights w) thresh_sp 1 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, ht_sp, lostWeight_def,
          lostNeighbors_def, botNeighbor_complete, Finset.inter_univ] at hS
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS.1
        fin_cases a <;> norm_num [realWeights, w] at hS
      rw [hempty, Finset.card_empty]
      norm_num
    · have hall : weightedExtinctSubsets G (realWeights w) thresh_sp 2 0 = {Finset.univ} := by
        ext S
        simp only [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, ht_sp, lostWeight_def,
          lostNeighbors_def, Finset.mem_singleton]
        refine ⟨fun ⟨hc, _⟩ ↦ Finset.eq_univ_of_card S (by simpa using hc), ?_⟩
        rintro rfl
        refine ⟨by decide, ?_⟩
        rw [Finset.univ_inter, botNeighbor_complete, Fin.sum_univ_two]
        norm_num [realWeights, w]
      rw [hall, Finset.card_singleton]
      norm_num
    · omega
  obtain ⟨hsp_mean, hsp_trap, hsp_paper⟩ :=
    weighted_curve_eval (realWeights w) thresh_sp (fun φ ↦ if φ < 2 then 1 else 0) hsp_surv
  have hsp_mean_val : weightedRobustnessMean G (realWeights w) thresh_sp = 2 / 3 := by
    rw [hsp_mean, robustnessMeanOfCurve_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have hsp_trap_val : weightedRobustnessTrap G (realWeights w) thresh_sp = 3 / 4 := by
    rw [hsp_trap, robustnessTrapOfCurve_def]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco]
    simp only [Finset.sum_singleton]
    norm_num
  have hsp_paper_val : weightedRobustnessPaper G (realWeights w) thresh_sp = 1 := by
    rw [hsp_paper, robustnessPaperOfCurve_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  obtain ⟨hin_mean, hin_paper, hin_trap⟩ :=
    interLoss_step_curve G w thresh_in (by rw [ht_in, hk]; decide)
  have hin_mean_val : interLossRobustnessMean G w thresh_in = 6 / 11 := by
    rw [hin_mean, ht_in, hE]
    norm_num
  have hin_paper_val : interLossRobustnessPaper G w thresh_in = 3 / 5 := by
    rw [hin_paper, ht_in, hE]
    norm_num
  have hin_trap_val : interLossRobustnessTrap G w thresh_in = 11 / 20 := by
    rw [hin_trap, hE, ht_in, robustnessTrapOfCurve_def]
    have hsum : ∑ φ ∈ Finset.Ico 1 10, (if φ < 6 then (1 : ℝ) else 0) = 5 := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Ico 1 10).filter (· < 6) = Finset.Ico 1 6 := by
        ext φ; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      norm_num
    rw [hsum]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · change interLossRobustnessMean G w thresh_in <
      weightedRobustnessMean G (realWeights w) thresh_sp
    rw [hin_mean_val, hsp_mean_val]; norm_num
  · change interLossRobustnessTrap G w thresh_in <
      weightedRobustnessTrap G (realWeights w) thresh_sp
    rw [hin_trap_val, hsp_trap_val]; norm_num
  · change interLossRobustnessPaper G w thresh_in <
      weightedRobustnessPaper G (realWeights w) thresh_sp
    rw [hin_paper_val, hsp_paper_val]; norm_num

end SpeciesVsInteractionDivergence

section InteractionVarianceOptimality

variable {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
  [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β]

/-- Mean secondary species interaction strength via `ProbabilityTheory.sampleMean`. -/
noncomputable def interStrengthMean (G : BipartiteGraph α₁ β) [DecidableRel G.Adj]
    (w : α₁ → β → ℕ) : ℝ :=
  ProbabilityTheory.sampleMean (fun b : β ↦ (interStrength G w b : ℝ))

/-- Population sample variance of secondary species interaction strength via
`ProbabilityTheory.sampleVariance` (`main.tex:437`). -/
noncomputable def interStrengthVariance (G : BipartiteGraph α₁ β) [DecidableRel G.Adj]
    (w : α₁ → β → ℕ) : ℝ :=
  ProbabilityTheory.sampleVariance (fun b : β ↦ (interStrength G w b : ℝ))

lemma interStrengthMean_eq_secDegMean_unitGraph (G : BipartiteGraph α₁ β) [DecidableRel G.Adj]
    (w : α₁ → β → ℕ) :
    interStrengthMean G w = secDegMean (unitGraph G w) := by
  rw [interStrengthMean, secDegMean_def]
  congr 1
  ext b
  rw [secDeg_unitGraph]

lemma interStrengthVariance_eq_secDegVariance_unitGraph (G : BipartiteGraph α₁ β)
    [DecidableRel G.Adj] (w : α₁ → β → ℕ) :
    interStrengthVariance G w = secDegVariance (unitGraph G w) := by
  rw [interStrengthVariance, secDegVariance_def]
  congr 1
  ext b
  rw [secDeg_unitGraph]

/-- Minimum interaction-strength variance maximizes robustness against interaction loss:
any almost-uniform integer interaction-strength assignment `(G', w')`
(`∀ b₁ b₂, interStrength G' w' b₁ ≤ interStrength G' w' b₂ + 1`) with the same total interaction
strength `E` as `(G, w)` achieves minimum interaction-strength variance and maximum
`interLossRobustnessMean`, `interLossRobustnessPaper`, and `interLossRobustnessTrap`
(`main.tex:437`). -/
theorem almostUniform_minimizes_interStrengthVariance_and_maximizes_interLossRobustness
    (G : BipartiteGraph α₁ β) [DecidableRel G.Adj] (w : α₁ → β → ℕ)
    (G' : BipartiteGraph α₂ β) [DecidableRel G'.Adj] (w' : α₂ → β → ℕ)
    (hE : totalInterStrength G' w' = totalInterStrength G w)
    (hunif : ∀ b₁ b₂ : β, interStrength G' w' b₁ ≤ interStrength G' w' b₂ + 1) :
    interStrengthVariance G' w' ≤ interStrengthVariance G w ∧
      interLossRobustnessMean G w (interStrength G w) ≤
        interLossRobustnessMean G' w' (interStrength G' w') ∧
      interLossRobustnessPaper G w (interStrength G w) ≤
        interLossRobustnessPaper G' w' (interStrength G' w') ∧
      interLossRobustnessTrap G w (interStrength G w) ≤
        interLossRobustnessTrap G' w' (interStrength G' w') := by
  classical
  have hcard : Fintype.card ↥(interUnits G w) = Fintype.card ↥(interUnits G' w') := by
    rw [Fintype.card_coe, Fintype.card_coe, card_interUnits, card_interUnits, hE]
  let e : ↥(interUnits G w) ≃ ↥(interUnits G' w') := Fintype.equivOfCardEq hcard
  let H' : BipartiteGraph ↥(interUnits G w) β :=
    BipartiteGraph.ofAdj fun u b ↦ (unitGraph G' w').Adj (e u) b
  have hbot : ∀ b : β,
      botNeighborFinset H' b = (botNeighborFinset (unitGraph G' w') b).map e.symm.toEmbedding := by
    intro b
    ext u
    simp only [mem_botNeighborFinset, H', BipartiteGraph.ofAdj_adj, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun hu ↦ ⟨e u, hu, e.symm_apply_apply u⟩, fun ⟨v, hv, hvu⟩ ↦ hvu ▸ by simpa using hv⟩
  have hdegH' : ∀ b : β, secDeg H' b = interStrength G' w' b := by
    intro b
    rw [secDeg_def, hbot b, Finset.card_map, ← secDeg_def, secDeg_unitGraph]
  have hEH' : totalEdges H' = totalEdges (unitGraph G w) := by
    rw [← sum_secDeg_eq_totalEdges, totalEdges_unitGraph]
    exact (Finset.sum_congr rfl fun b _ ↦ hdegH' b).trans
      ((totalInterStrength_def G' w').symm.trans hE)
  have hunifH' : ∀ b₁ b₂ : β, secDeg H' b₁ ≤ secDeg H' b₂ + 1 := by
    intro b₁ b₂
    rw [hdegH' b₁, hdegH' b₂]
    exact hunif b₁ b₂
  obtain ⟨hvar, hmean, hpaper, htrap⟩ :=
    almostUniform_minimizes_secDegVariance_and_maximizes_robustness
      (unitGraph G w) H' hEH' hunifH'
  have hvarH' : secDegVariance H' = interStrengthVariance G' w' := by
    rw [secDegVariance_def, interStrengthVariance]
    congr 1; ext b; rw [hdegH' b]
  have hsurvH' : ∀ φ : ℕ, avgSurviveProb H' (secDeg H') φ =
      avgSurviveProb (unitGraph G' w') (secDeg (unitGraph G' w')) φ := by
    intro φ
    rw [avgSurviveProb_def, avgSurviveProb_def]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [extinctProb_fullLoss_eq, extinctProb_fullLoss_eq, hdegH' b, secDeg_unitGraph, hcard]
  have hmeanH' : robustnessMean H' (secDeg H') =
      interLossRobustnessMean G' w' (interStrength G' w') := by
    rw [interLossRobustnessMean_eq_robustnessMean_unitGraph,
      show interStrength G' w' = secDeg (unitGraph G' w') from
        (funext fun b ↦ (secDeg_unitGraph G' w' b).symm),
      robustnessMean_def, robustnessMean_def, robustnessMeanOfCurve_def,
      robustnessMeanOfCurve_def, hcard]
    congr 1
    exact Finset.sum_congr rfl fun φ _ ↦ hsurvH' φ
  have hpaperH' : robustnessPaper H' (secDeg H') =
      interLossRobustnessPaper G' w' (interStrength G' w') := by
    rw [interLossRobustnessPaper_eq_robustnessPaper_unitGraph,
      show interStrength G' w' = secDeg (unitGraph G' w') from
        (funext fun b ↦ (secDeg_unitGraph G' w' b).symm),
      robustnessPaper_def, robustnessPaper_def, robustnessPaperOfCurve_def,
      robustnessPaperOfCurve_def, hcard]
    congr 1
    exact Finset.sum_congr rfl fun φ _ ↦ hsurvH' φ
  have htrapH' : robustnessTrap H' (secDeg H') =
      interLossRobustnessTrap G' w' (interStrength G' w') := by
    rw [interLossRobustnessTrap_eq_robustnessTrap_unitGraph,
      show interStrength G' w' = secDeg (unitGraph G' w') from
        (funext fun b ↦ (secDeg_unitGraph G' w' b).symm),
      robustnessTrap_def, robustnessTrap_def, robustnessTrapOfCurve_def,
      robustnessTrapOfCurve_def, hcard, hsurvH' 0, hsurvH' _]
    congr 2
    exact Finset.sum_congr rfl fun φ _ ↦ hsurvH' φ
  have hrew : interStrength G w = secDeg (unitGraph G w) :=
    funext fun b ↦ (secDeg_unitGraph G w b).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [interStrengthVariance_eq_secDegVariance_unitGraph G w, ← hvarH']
    exact hvar
  · rw [interLossRobustnessMean_eq_robustnessMean_unitGraph, hrew, ← hmeanH']
    exact hmean
  · rw [interLossRobustnessPaper_eq_robustnessPaper_unitGraph, hrew, ← hpaperH']
    exact hpaper
  · rw [interLossRobustnessTrap_eq_robustnessTrap_unitGraph, hrew, ← htrapH']
    exact htrap

/-- Regular specialization: when `Fintype.card β ∣ totalInterStrength G w`, any equal-strength
assignment `(G', w')` (`interStrength G' w' b = totalInterStrength G w / Fintype.card β`) has
zero interaction-strength variance and maximizes all three interaction-loss robustness metrics
(`main.tex:437`). -/
theorem regular_minimizes_interStrengthVariance_and_maximizes_interLossRobustness
    (G : BipartiteGraph α₁ β) [DecidableRel G.Adj] (w : α₁ → β → ℕ)
    (G' : BipartiteGraph α₂ β) [DecidableRel G'.Adj] (w' : α₂ → β → ℕ)
    (hE : totalInterStrength G' w' = totalInterStrength G w)
    (hreg : ∀ b : β, interStrength G' w' b = totalInterStrength G w / Fintype.card β) :
    interStrengthVariance G' w' ≤ interStrengthVariance G w ∧
      interStrengthVariance G' w' = 0 ∧
      interLossRobustnessMean G w (interStrength G w) ≤
        interLossRobustnessMean G' w' (interStrength G' w') ∧
      interLossRobustnessPaper G w (interStrength G w) ≤
        interLossRobustnessPaper G' w' (interStrength G' w') ∧
      interLossRobustnessTrap G w (interStrength G w) ≤
        interLossRobustnessTrap G' w' (interStrength G' w') := by
  have hunif : ∀ b₁ b₂ : β, interStrength G' w' b₁ ≤ interStrength G' w' b₂ + 1 := by
    intro b₁ b₂
    rw [hreg b₁, hreg b₂]
    omega
  obtain ⟨hvar, hmean, hpaper, htrap⟩ :=
    almostUniform_minimizes_interStrengthVariance_and_maximizes_interLossRobustness
      G w G' w' hE hunif
  have hdiv : Fintype.card β ∣ totalEdges (unitGraph G' w') := by
    rw [totalEdges_unitGraph, hE]
    by_cases hne : Nonempty β
    · have hsum : ∑ _b : β, (totalInterStrength G w / Fintype.card β) = totalInterStrength G w := by
        simpa [hreg] using (totalInterStrength_def G' w').symm.trans hE
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      exact ⟨totalInterStrength G w / Fintype.card β, hsum.symm⟩
    · rw [not_nonempty_iff] at hne
      have h0 : totalInterStrength G w = 0 := by
        rw [totalInterStrength_def]
        exact Finset.sum_eq_zero fun b _ ↦ isEmptyElim b
      rw [h0]
      exact dvd_zero _
  have hunif_u : ∀ b₁ b₂ : β,
      secDeg (unitGraph G' w') b₁ ≤ secDeg (unitGraph G' w') b₂ + 1 := by
    intro b₁ b₂
    rw [secDeg_unitGraph, secDeg_unitGraph]
    exact hunif b₁ b₂
  have hvar0 : interStrengthVariance G' w' = 0 := by
    rw [interStrengthVariance_eq_secDegVariance_unitGraph]
    exact (regular_of_almostUniform_dvd (unitGraph G' w') hdiv hunif_u).2
  exact ⟨hvar, hvar0, hmean, hpaper, htrap⟩

end InteractionVarianceOptimality

end Papers.arxiv_2306_15428
