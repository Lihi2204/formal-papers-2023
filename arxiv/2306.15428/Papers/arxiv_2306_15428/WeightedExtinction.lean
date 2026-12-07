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
public import Papers.arxiv_2306_15428.RandomExtinction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring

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
# Weighted Secondary Extinctions, Specialisation, and Generalisation

Formalization of Section 7 (`main.tex:338-409`) and Figure 10 (`gen_spec_example.png`) of
C. Jones, D. Zurell, and K. Wiesner, *Evaluating The Impact Of Species Specialisation On Ecological
Network Robustness Using Analytic Methods*, `arXiv:2306.15428v2`, under standard Lean axioms.

Covers weighted extinction (`lostWeight`, `weightExceedProb`), hypergeometric expansion and
monotonicity, binary powers-of-2 cuts (`binCode`), maximal specialist robustness and Section 7
errata, maximal generalist Chu-Vandermonde closed form (`robustnessMean_closedForm`), the `T = 0.5`
crossover, Figure 10(b) sub-half generalist behavior, and `K_{3,1}` non-extremality witnesses.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section WeightedModel

variable {α β : Type*} [Fintype α]

/-- Total interaction weight lost by secondary species `b` when primary set `S` goes extinct. -/
noncomputable def lostWeight [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (S : Finset α) (b : β) : ℝ := ∑ a ∈ lostNeighbors G S b, w a b

/-- Total incoming interaction weight of secondary species `b` in `G`. -/
noncomputable def totalWeight (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (b : β) : ℝ := ∑ a ∈ botNeighborFinset G b, w a b

/-- Integer sensitivity threshold `⌈T * W⌉` (`main.tex:346`). -/
noncomputable def sensitivityThresh (T W : ℝ) : ℕ := Nat.ceil (T * W)

/-- Proportional interaction-weight threshold `T * totalWeight G w b`. -/
noncomputable def propThresh (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (T : ℝ) (b : β) : ℝ := T * totalWeight G w b

/-- Secondary species `b` goes extinct under `S` when its lost weight reaches `thresh b`. -/
def isWeightedExtinctUnder [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (S : Finset α) (b : β) : Prop :=
  thresh b ≤ lostWeight G w S b

/-- Primary removal subsets of size `φ` causing weighted extinction of `b`. -/
noncomputable def weightedExtinctSubsets [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) :
    Finset (Finset α) :=
  @Finset.filter _ (fun S ↦ thresh b ≤ lostWeight G w S b) (Classical.decPred _)
    (Finset.univ.powersetCard φ)

/-- Weighted extinction probability `Pr(b extinct | φ)` under uniform `φ`-subset removal. -/
noncomputable def weightedExtinctProb [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) : ℝ :=
  ((weightedExtinctSubsets G w thresh φ b).card : ℝ) / ((Fintype.card α).choose φ : ℝ)

/-- Network-averaged weighted extinction probability `Pr(extinct | φ)`. -/
noncomputable def weightedAvgExtinctProb [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) : ℝ :=
  (∑ b : β, weightedExtinctProb G w thresh φ b) / (Fintype.card β : ℝ)

/-- Network-averaged weighted survival probability `Pr(survive | φ)`. -/
noncomputable def weightedAvgSurviveProb [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) : ℝ :=
  (∑ b : β, (1 - weightedExtinctProb G w thresh φ b)) / (Fintype.card β : ℝ)

/-- Paper's literal robustness `R` for the weighted extinction model. -/
noncomputable def weightedRobustnessPaper [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) : ℝ :=
  robustnessPaperOfCurve (Fintype.card α) (weightedAvgSurviveProb G w thresh)

/-- Normalized `(N_p + 1)`-mean robustness for the weighted extinction model. -/
noncomputable def weightedRobustnessMean [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) : ℝ :=
  robustnessMeanOfCurve (Fintype.card α) (weightedAvgSurviveProb G w thresh)

/-- Trapezoidal area robustness for the weighted extinction model. -/
noncomputable def weightedRobustnessTrap [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) : ℝ :=
  robustnessTrapOfCurve (Fintype.card α) (weightedAvgSurviveProb G w thresh)

/-- `j`-element subsets of neighbors of `b` whose weight sum reaches `thresh b`. -/
noncomputable def weightExceedSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) (j : ℕ) : Finset (Finset α) :=
  @Finset.filter _ (fun J ↦ thresh b ≤ ∑ a ∈ J, w a b) (Classical.decPred _)
    ((botNeighborFinset G b).powersetCard j)

/-- Conditional probability `Pr(∑_{0}^{j} W ≥ thresh b)` over `j`-subsets of `b`'s neighbors. -/
noncomputable def weightExceedProb (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) (j : ℕ) : ℝ :=
  ((weightExceedSubsets G w thresh b j).card : ℝ) / ((secDeg G b).choose j : ℝ)

lemma lostWeight_def [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (S : Finset α) (b : β) :
    lostWeight G w S b = ∑ a ∈ lostNeighbors G S b, w a b := by unfold lostWeight; rfl

lemma totalWeight_def (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (b : β) :
    totalWeight G w b = ∑ a ∈ botNeighborFinset G b, w a b := by unfold totalWeight; rfl

lemma sensitivityThresh_def (T W : ℝ) : sensitivityThresh T W = Nat.ceil (T * W) := by
  unfold sensitivityThresh; rfl

lemma propThresh_def (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (T : ℝ)
    (b : β) : propThresh G w T b = T * totalWeight G w b := by unfold propThresh; rfl

@[simp] lemma isWeightedExtinctUnder_iff [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (S : Finset α) (b : β) :
    isWeightedExtinctUnder G w thresh S b ↔ thresh b ≤ lostWeight G w S b := by
  unfold isWeightedExtinctUnder; rfl

lemma weightedExtinctSubsets_def [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) :
    weightedExtinctSubsets G w thresh φ b = @Finset.filter _ (fun S ↦ thresh b ≤ lostWeight G w S b)
      (Classical.decPred _) (Finset.univ.powersetCard φ) := by
  unfold weightedExtinctSubsets; rfl

@[simp] lemma mem_weightedExtinctSubsets [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) (S : Finset α) :
    S ∈ weightedExtinctSubsets G w thresh φ b ↔
      S.card = φ ∧ isWeightedExtinctUnder G w thresh S b := by
  rw [weightedExtinctSubsets_def, Finset.mem_filter, Finset.mem_powersetCard]
  simp [Finset.subset_univ, isWeightedExtinctUnder_iff]

lemma weightedExtinctProb_def [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) : weightedExtinctProb G w thresh φ b =
      ((weightedExtinctSubsets G w thresh φ b).card : ℝ) / ((Fintype.card α).choose φ : ℝ) := by
  unfold weightedExtinctProb; rfl

lemma weightedAvgExtinctProb_def [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) :
    weightedAvgExtinctProb G w thresh φ =
      (∑ b : β, weightedExtinctProb G w thresh φ b) / (Fintype.card β : ℝ) := by
  unfold weightedAvgExtinctProb; rfl

lemma weightedAvgSurviveProb_def [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) :
    weightedAvgSurviveProb G w thresh φ =
      (∑ b : β, (1 - weightedExtinctProb G w thresh φ b)) / (Fintype.card β : ℝ) := by
  unfold weightedAvgSurviveProb; rfl

lemma weightedRobustnessPaper_def [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) : weightedRobustnessPaper G w thresh =
      robustnessPaperOfCurve (Fintype.card α) (weightedAvgSurviveProb G w thresh) := by
  unfold weightedRobustnessPaper; rfl

lemma weightedRobustnessMean_def [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) : weightedRobustnessMean G w thresh =
      robustnessMeanOfCurve (Fintype.card α) (weightedAvgSurviveProb G w thresh) := by
  unfold weightedRobustnessMean; rfl

lemma weightedRobustnessTrap_def [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) : weightedRobustnessTrap G w thresh =
      robustnessTrapOfCurve (Fintype.card α) (weightedAvgSurviveProb G w thresh) := by
  unfold weightedRobustnessTrap; rfl

lemma weightExceedSubsets_def (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ)
    (thresh : β → ℝ) (b : β) (j : ℕ) : weightExceedSubsets G w thresh b j =
      @Finset.filter _ (fun J ↦ thresh b ≤ ∑ a ∈ J, w a b) (Classical.decPred _)
        ((botNeighborFinset G b).powersetCard j) := by unfold weightExceedSubsets; rfl

@[simp] lemma mem_weightExceedSubsets (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) (j : ℕ) (J : Finset α) :
    J ∈ weightExceedSubsets G w thresh b j ↔
      J ⊆ botNeighborFinset G b ∧ J.card = j ∧ thresh b ≤ ∑ a ∈ J, w a b := by
  rw [weightExceedSubsets_def, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

lemma weightExceedProb_def (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ)
    (thresh : β → ℝ) (b : β) (j : ℕ) : weightExceedProb G w thresh b j =
      ((weightExceedSubsets G w thresh b j).card : ℝ) / ((secDeg G b).choose j : ℝ) := by
  unfold weightExceedProb; rfl

lemma lostWeight_nonneg [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (S : Finset α) (b : β) (hw : ∀ a ∈ botNeighborFinset G b, 0 ≤ w a b) :
    0 ≤ lostWeight G w S b := by
  rw [lostWeight_def]
  exact sum_nonneg fun a ha ↦ hw a (by rw [lostNeighbors_def] at ha; exact (mem_inter.mp ha).2)

lemma totalWeight_nonneg (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (b : β)
    (hw : ∀ a ∈ botNeighborFinset G b, 0 ≤ w a b) : 0 ≤ totalWeight G w b := by
  rw [totalWeight_def]; exact sum_nonneg hw

lemma weightedExtinctProb_nonneg [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) :
    0 ≤ weightedExtinctProb G w thresh φ b := by rw [weightedExtinctProb_def]; positivity

lemma weightedExtinctProb_le_one [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) :
    weightedExtinctProb G w thresh φ b ≤ 1 := by
  rw [weightedExtinctProb_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by
    rw [weightedExtinctSubsets_def]; exact (card_filter_le _ _).trans (by simp))) (by positivity)

lemma weightExceedProb_nonneg (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ)
    (thresh : β → ℝ) (b : β) (j : ℕ) : 0 ≤ weightExceedProb G w thresh b j := by
  rw [weightExceedProb_def]; positivity

lemma weightExceedProb_le_one (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ)
    (thresh : β → ℝ) (b : β) (j : ℕ) : weightExceedProb G w thresh b j ≤ 1 := by
  rw [weightExceedProb_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by
    rw [weightExceedSubsets_def, secDeg_def]
    exact (card_filter_le _ _).trans (card_powersetCard _ _).le)) (by positivity)

lemma weightedAvgExtinctProb_nonneg [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) :
    0 ≤ weightedAvgExtinctProb G w thresh φ := by
  rw [weightedAvgExtinctProb_def]
  exact div_nonneg (sum_nonneg fun b _ ↦ weightedExtinctProb_nonneg G w thresh φ b) (by positivity)

lemma weightedAvgExtinctProb_le_one [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) :
    weightedAvgExtinctProb G w thresh φ ≤ 1 := by
  rw [weightedAvgExtinctProb_def]
  exact div_le_one_of_le₀ ((sum_le_sum fun b _ ↦
    weightedExtinctProb_le_one G w thresh φ b).trans (by simp)) (by positivity)

lemma weightedAvgSurviveProb_nonneg [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) :
    0 ≤ weightedAvgSurviveProb G w thresh φ := by
  rw [weightedAvgSurviveProb_def]
  exact div_nonneg (sum_nonneg fun b _ ↦
    sub_nonneg.mpr (weightedExtinctProb_le_one G w thresh φ b)) (by positivity)

lemma weightedAvgSurviveProb_le_one [DecidableEq α] [Fintype β] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) :
    weightedAvgSurviveProb G w thresh φ ≤ 1 := by
  rw [weightedAvgSurviveProb_def]
  exact div_le_one_of_le₀ ((sum_le_sum fun b _ ↦
    sub_le_self 1 (weightedExtinctProb_nonneg G w thresh φ b)).trans (by simp)) (by positivity)

/-- `weightedAvgSurviveProb = 1 - weightedAvgExtinctProb` when `[Nonempty β]`. -/
theorem weightedAvgSurviveProb_eq_one_sub [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) :
    weightedAvgSurviveProb G w thresh φ = 1 - weightedAvgExtinctProb G w thresh φ := by
  rw [weightedAvgSurviveProb_def, weightedAvgExtinctProb_def, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, sub_div, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Repaired complement identity for `weightedRobustnessPaper`. -/
theorem weightedRobustnessPaper_complement_repaired [DecidableEq α] [Fintype β]
    [Nonempty β] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) :
    weightedRobustnessPaper G w thresh = ((Fintype.card α : ℝ) + 1) / (Fintype.card α : ℝ) -
      (∑ φ ∈ range (Fintype.card α + 1), weightedAvgExtinctProb G w thresh φ) /
        (Fintype.card α : ℝ) := by
  rw [weightedRobustnessPaper_def, robustnessPaperOfCurve_def]
  simp_rw [weightedAvgSurviveProb_eq_one_sub, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one, sub_div]; simp

/-- Exact `1 - ...` complement identity for `weightedRobustnessMean`. -/
theorem weightedRobustnessMean_complement [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) :
    weightedRobustnessMean G w thresh = 1 -
      (∑ φ ∈ range (Fintype.card α + 1), weightedAvgExtinctProb G w thresh φ) /
        ((Fintype.card α : ℝ) + 1) := by
  rw [weightedRobustnessMean_def, robustnessMeanOfCurve_def]
  simp_rw [weightedAvgSurviveProb_eq_one_sub, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one, sub_div]
  rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]

/-- Exact `1 - ...` complement identity for `weightedRobustnessTrap`. -/
theorem weightedRobustnessTrap_complement [DecidableEq α] [Fintype β] [Nonempty α] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) :
    weightedRobustnessTrap G w thresh = 1 -
      ((weightedAvgExtinctProb G w thresh 0 + weightedAvgExtinctProb G w thresh (Fintype.card α)) /
        2 + ∑ φ ∈ Ico 1 (Fintype.card α), weightedAvgExtinctProb G w thresh φ) /
          (Fintype.card α : ℝ) := by
  rw [weightedRobustnessTrap_def, robustnessTrapOfCurve_def]
  simp_rw [weightedAvgSurviveProb_eq_one_sub]
  have hsum :
      ((1 - weightedAvgExtinctProb G w thresh 0 +
            (1 - weightedAvgExtinctProb G w thresh (Fintype.card α))) / 2 +
          ∑ φ ∈ Ico 1 (Fintype.card α), (1 - weightedAvgExtinctProb G w thresh φ)) =
        (Fintype.card α : ℝ) - ((weightedAvgExtinctProb G w thresh 0 +
            weightedAvgExtinctProb G w thresh (Fintype.card α)) / 2 +
          ∑ φ ∈ Ico 1 (Fintype.card α), weightedAvgExtinctProb G w thresh φ) := by
    rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
  rw [hsum, sub_div, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end WeightedModel

section MonotonicityAndHypergeometric

variable {α β : Type*} [Fintype α]

/-- Under nonnegative interaction weights, `weightExceedProb` is monotone nondecreasing in `j`
(`main.tex:348`). -/
theorem weightExceedProb_mono (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β)
    (hw : ∀ a ∈ botNeighborFinset G b, 0 ≤ w a b) {j : ℕ} (hj : j + 1 ≤ secDeg G b) :
    weightExceedProb G w thresh b j ≤ weightExceedProb G w thresh b (j + 1) := by
  classical
  let E₀ := weightExceedSubsets G w thresh b j
  let E₁ := weightExceedSubsets G w thresh b (j + 1)
  let P := (E₀ ×ˢ E₁).filter fun p : Finset α × Finset α ↦ p.1 ⊆ p.2
  have hleft : (secDeg G b - j) * E₀.card ≤ P.card := by
    rw [show P.card = ∑ J ∈ E₀, (E₁.filter fun J' ↦ J ⊆ J').card by
      simp only [P, card_filter, sum_product]]
    calc (secDeg G b - j) * E₀.card = ∑ _J ∈ E₀, (secDeg G b - j) := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ J ∈ E₀, (E₁.filter fun J' ↦ J ⊆ J').card := sum_le_sum fun J hJ ↦ by
          rcases (mem_weightExceedSubsets G w thresh b j J).mp hJ with ⟨hJA, hJc, hJs⟩
          rw [← show (botNeighborFinset G b \ J).card = secDeg G b - j by
            rw [card_sdiff_of_subset hJA, secDeg_def, hJc]]
          refine card_le_card_of_injOn (fun a ↦ insert a J) (fun a ha ↦ ?_)
            (fun a₁ ha₁ a₂ _ hEq ↦ ?_)
          · simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at ha
            simp only [mem_coe, mem_filter, E₁, mem_weightExceedSubsets]
            exact ⟨⟨insert_subset_iff.mpr ⟨ha.1, hJA⟩, by rw [card_insert_of_notMem ha.2, hJc],
              by rw [sum_insert ha.2]; linarith [hw a ha.1]⟩, subset_insert a J⟩
          · dsimp only at hEq; simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at ha₁
            rcases mem_insert.mp (hEq ▸ mem_insert_self a₁ J) with rfl | h
            exacts [rfl, absurd h ha₁.2]
  have hright : P.card ≤ (j + 1) * E₁.card := by
    rw [show P.card = ∑ J' ∈ E₁, (E₀.filter fun J ↦ J ⊆ J').card by
      simp only [P, card_filter, sum_product_right]]
    calc ∑ J' ∈ E₁, (E₀.filter fun J ↦ J ⊆ J').card ≤ ∑ _J' ∈ E₁, (j + 1) :=
          sum_le_sum fun J' hJ' ↦ by
            rcases (mem_weightExceedSubsets G w thresh b (j + 1) J').mp hJ' with ⟨_, hJ'c, _⟩
            have hsub : E₀.filter (· ⊆ J') ⊆ J'.powersetCard j := fun J hJ ↦ by
              simp only [mem_filter, E₀, mem_weightExceedSubsets] at hJ
              exact mem_powersetCard.mpr ⟨hJ.2, hJ.1.2.1⟩
            calc (E₀.filter (· ⊆ J')).card ≤ (J'.powersetCard j).card := card_le_card hsub
              _ = j + 1 := by rw [card_powersetCard, hJ'c, Nat.choose_succ_self_right]
      _ = (j + 1) * E₁.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hReal : ((secDeg G b - j : ℕ) : ℝ) * (E₀.card : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (E₁.card : ℝ) :=
    by exact_mod_cast hleft.trans hright
  have hchooseR : ((j + 1 : ℕ) : ℝ) * ((secDeg G b).choose (j + 1) : ℝ) =
      ((secDeg G b - j : ℕ) : ℝ) * ((secDeg G b).choose j : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_succ_right_eq (secDeg G b) j; linarith :
      (j + 1) * (secDeg G b).choose (j + 1) = (secDeg G b - j) * (secDeg G b).choose j)
  rw [weightExceedProb_def, weightExceedProb_def, div_le_div_iff₀
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos hj))]
  have hmul : ((j : ℝ) + 1) * ((E₀.card : ℝ) * ((secDeg G b).choose (j + 1) : ℝ)) ≤
      ((j : ℝ) + 1) * ((E₁.card : ℝ) * ((secDeg G b).choose j : ℝ)) := calc
    ((j : ℝ) + 1) * ((E₀.card : ℝ) * ((secDeg G b).choose (j + 1) : ℝ))
        = (E₀.card : ℝ) * (((j + 1 : ℕ) : ℝ) * ((secDeg G b).choose (j + 1) : ℝ)) := by
          push_cast; ring
    _ = (((secDeg G b - j : ℕ) : ℝ) * (E₀.card : ℝ)) * ((secDeg G b).choose j : ℝ) := by
        rw [hchooseR]; ring
    _ ≤ (((j + 1 : ℕ) : ℝ) * (E₁.card : ℝ)) * ((secDeg G b).choose j : ℝ) :=
        mul_le_mul_of_nonneg_right hReal (by positivity)
    _ = ((j : ℝ) + 1) * ((E₁.card : ℝ) * ((secDeg G b).choose j : ℝ)) := by push_cast; ring
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma card_powersetCard_inter_filter_eq [DecidableEq α] (A : Finset α) {φ j : ℕ}
    (hj : j ≤ φ) (P : Finset α → Prop) [DecidablePred P] :
    ((univ.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j ∧ P (S ∩ A)).card =
      ((A.powersetCard j).filter P).card * (Fintype.card α - A.card).choose (φ - j) := by
  let L := (univ.powersetCard φ).filter fun S : Finset α ↦ (S ∩ A).card = j ∧ P (S ∩ A)
  let R := (A.powersetCard j).filter P ×ˢ (univ \ A).powersetCard (φ - j)
  have hbij : L.card = R.card := by
    refine card_bij (fun S _ ↦ (S ∩ A, S \ A)) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_) ?_
    · simp only [L, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
      simp only [R, mem_product, mem_filter, mem_powersetCard]
      exact ⟨⟨⟨inter_subset_right, hS.2.1⟩, hS.2.2⟩,
        ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩,
          by have := card_sdiff_add_card_inter S A; omega⟩⟩
    · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      rw [← sdiff_union_inter S₁ A, ← sdiff_union_inter S₂ A, h1, h2]
    · rintro ⟨T₁, T₂⟩ hT; simp only [R, mem_product, mem_filter, mem_powersetCard] at hT
      rcases hT with ⟨⟨⟨hT₁A, hT₁c⟩, hT₁P⟩, ⟨hT₂cA, hT₂c⟩⟩
      have hdisj : Disjoint T₁ T₂ := disjoint_left.mpr fun x hx₁ hx₂ ↦
        (mem_sdiff.mp (hT₂cA hx₂)).2 (hT₁A hx₁)
      have hinter : (T₁ ∪ T₂) ∩ A = T₁ := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨by rintro ⟨h1 | h2, hxA⟩; exacts [h1, absurd hxA (mem_sdiff.mp (hT₂cA h2)).2],
          fun h1 ↦ ⟨Or.inl h1, hT₁A h1⟩⟩
      refine ⟨T₁ ∪ T₂, ?_, Prod.ext hinter ?_⟩
      · simp only [L, mem_filter, mem_powersetCard, subset_univ, true_and]
        rw [card_union_of_disjoint hdisj, hinter]; exact ⟨by omega, hT₁c, hT₁P⟩
      · ext x; simp only [mem_sdiff, mem_union]
        exact ⟨by rintro ⟨h1 | h2, hnxA⟩; exacts [absurd (hT₁A h1) hnxA, h2],
          fun h2 ↦ ⟨Or.inr h2, (mem_sdiff.mp (hT₂cA h2)).2⟩⟩
  rw [show ((univ.powersetCard φ).filter fun S : Finset α ↦
      (S ∩ A).card = j ∧ P (S ∩ A)).card = L.card from rfl, hbij]
  simp only [R, card_product, card_powersetCard, card_sdiff_of_subset (subset_univ A), card_univ]

/-- Exact hypergeometric expansion of `weightedExtinctProb` (`main.tex:343`). -/
theorem weightedExtinctProb_eq_sum_hypergeometric [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) :
    weightedExtinctProb G w thresh φ b = ∑ j ∈ Icc 0 (secDeg G b),
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} *
        weightExceedProb G w thresh b j := by
  classical
  rw [weightedExtinctProb_def]
  have hpart :
      weightedExtinctSubsets G w thresh φ b = (Icc 0 (secDeg G b)).biUnion fun j ↦
        (univ.powersetCard φ).filter fun S : Finset α ↦
          (S ∩ botNeighborFinset G b).card = j ∧
            thresh b ≤ ∑ a ∈ S ∩ botNeighborFinset G b, w a b := by
    ext S; simp only [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, lostWeight_def,
      lostNeighbors_def, mem_biUnion, mem_Icc, mem_filter, mem_powersetCard, subset_univ,
      true_and, zero_le]
    exact ⟨fun ⟨hS, ht⟩ ↦ ⟨(S ∩ botNeighborFinset G b).card,
      by rw [secDeg_def]; exact card_le_card inter_subset_right, hS, rfl, ht⟩,
      fun ⟨_, _, hS, _, ht⟩ ↦ ⟨hS, ht⟩⟩
  rw [hpart, card_biUnion]
  · simp only [Nat.cast_sum, sum_div]; refine sum_congr rfl fun j hj ↦ ?_
    rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (secDeg_le_card G b) j]
    by_cases hjφ : j ≤ φ
    · simp only [hjφ, ↓reduceIte]
      have hcard := @card_powersetCard_inter_filter_eq α _ _ (botNeighborFinset G b) φ j hjφ
        (fun J ↦ thresh b ≤ ∑ a ∈ J, w a b) (Classical.decPred _)
      rw [← weightExceedSubsets_def, ← secDeg_def] at hcard
      rw [hcard, Nat.cast_mul, weightExceedProb_def]
      field_simp [Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (mem_Icc.mp hj).2)]
    · simp only [hjφ, ↓reduceIte, zero_mul]
      have hzero : ((univ.powersetCard φ).filter fun S : Finset α ↦
          (S ∩ botNeighborFinset G b).card = j ∧
            thresh b ≤ ∑ a ∈ S ∩ botNeighborFinset G b, w a b).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro S hS
        have := (mem_powersetCard.mp hS).2 ▸ card_le_card (s := S ∩ botNeighborFinset G b)
          inter_subset_left
        omega
      simp [hzero]
  · intro j₁ _ j₂ _ hne; refine disjoint_left.mpr fun S h₁ h₂ ↦ ?_
    simp only [mem_filter] at h₁ h₂; exact hne (h₁.2.1.symm.trans h₂.2.1)

/-- When `0 < thresh b`, `weightedExtinctProb` equals Eq. (14) starting at `j = 1`. -/
theorem weightedExtinctProb_eq_sum_hypergeometric_pos [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β)
    (ht : 0 < thresh b) :
    weightedExtinctProb G w thresh φ b = ∑ j ∈ Icc 1 (secDeg G b),
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} *
        weightExceedProb G w thresh b j := by
  rw [weightedExtinctProb_eq_sum_hypergeometric]
  have hIcc : Icc 0 (secDeg G b) = insert 0 (Icc 1 (secDeg G b)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have hE0 : weightExceedSubsets G w thresh b 0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro J hJ
    simp only [mem_weightExceedSubsets, card_eq_zero] at hJ
    rcases hJ with ⟨_, rfl, hsum⟩; simp only [sum_empty] at hsum; linarith
  rw [hIcc, sum_insert (by simp), weightExceedProb_def, hE0]; simp

/-- Boundary discrepancy in Eq. (14): when `thresh b ≤ 0` and `φ = 0`, the true probability is
`1` whereas starting at `j = 1` gives `0` (`main.tex:343`). -/
theorem weightedExtinctProb_zero_thresh_mismatch [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) (b : β) (ht : thresh b ≤ 0) :
    weightedExtinctProb G w thresh 0 b = 1 ∧
      (∑ j ∈ Icc 1 (secDeg G b),
        (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) 0).real {j} *
          weightExceedProb G w thresh b j) = 0 ∧
      weightedExtinctProb G w thresh 0 b ≠
        ∑ j ∈ Icc 1 (secDeg G b),
          (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) 0).real {j} *
            weightExceedProb G w thresh b j := by
  have htrue : weightedExtinctProb G w thresh 0 b = 1 := by
    have hsub : weightedExtinctSubsets G w thresh 0 b = {∅} := by
      ext S; simp only [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, lostWeight_def,
        lostNeighbors_def, card_eq_zero, mem_singleton]
      exact ⟨fun h ↦ h.1, by rintro rfl; simpa using ht⟩
    rw [weightedExtinctProb_def, hsub]; simp
  have hsum : (∑ j ∈ Icc 1 (secDeg G b),
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) 0).real {j} *
        weightExceedProb G w thresh b j) = 0 := sum_eq_zero fun j hj ↦ by
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (secDeg_le_card G b) j]
    simp [show ¬ j ≤ 0 by omega]
  exact ⟨htrue, hsum, by rw [htrue, hsum]; norm_num⟩

end MonotonicityAndHypergeometric

section BinaryPowersCut

private lemma sum_two_pow_lt (e : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i < e) :
    ∑ i ∈ S, 2 ^ i < 2 ^ e := by
  have hgeom : ∀ n, ∑ i ∈ range n, 2 ^ i + 1 = 2 ^ n := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, pow_succ]; omega
  have hle : ∑ i ∈ S, 2 ^ i ≤ ∑ i ∈ range e, 2 ^ i :=
    sum_le_sum_of_subset fun i hi ↦ mem_range.mpr (hS i hi)
  have := hgeom e; omega

/-- Binary power-of-2 encoding `∑_{z ∈ J} 2^{k - 1 - z}` (`main.tex:350`). -/
def binCode {k : ℕ} (J : Finset (Fin k)) : ℕ := ∑ z ∈ J, 2 ^ (k - 1 - z.val)

lemma binCode_def {k : ℕ} (J : Finset (Fin k)) :
    binCode J = ∑ z ∈ J, 2 ^ (k - 1 - z.val) := by unfold binCode; rfl

/-- Distinct subsets of `Fin k` have distinct binary power-of-2 codes. -/
theorem binCode_injective {k : ℕ} : Function.Injective (binCode (k := k)) := by
  classical
  intro J₁ J₂ hEq
  let f : Fin k ↪ ℕ := ⟨fun z ↦ k - 1 - z.val, fun z₁ z₂ h ↦ by
    dsimp only at h; have := z₁.isLt; have := z₂.isLt; exact Fin.ext (by omega)⟩
  let S₁ := J₁.map f; let S₂ := J₂.map f
  have hS : ∑ i ∈ S₁, 2 ^ i = ∑ i ∈ S₂, 2 ^ i := by
    simp only [S₁, S₂, sum_map]
    change ∑ z ∈ J₁, 2 ^ (k - 1 - z.val) = ∑ z ∈ J₂, 2 ^ (k - 1 - z.val)
    simpa [binCode_def] using hEq
  have hSe : S₁ = S₂ := by
    by_contra hne
    let D := (S₁ \ S₂) ∪ (S₂ \ S₁)
    have hD : D.Nonempty := nonempty_iff_ne_empty.mpr fun hEmp ↦ by
      rw [union_eq_empty, sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at hEmp
      exact hne (Subset.antisymm hEmp.1 hEmp.2)
    let e := D.max' hD
    have hsplit : ∀ S : Finset ℕ, ∑ i ∈ S, 2 ^ i =
        (∑ i ∈ S.filter (· ≤ e), 2 ^ i) + ∑ i ∈ S.filter (e < ·), 2 ^ i := fun S ↦ by
      rw [← sum_filter_add_sum_filter_not S (· ≤ e)]; congr 2; ext i; simp [not_le]
    have hupper : S₁.filter (e < ·) = S₂.filter (e < ·) := by
      ext i; simp only [mem_filter]
      refine ⟨fun ⟨hi, hgt⟩ ↦ ⟨?_, hgt⟩, fun ⟨hi, hgt⟩ ↦ ⟨?_, hgt⟩⟩ <;> by_contra hni
      · exact Nat.not_lt_of_ge (le_max' D i (mem_union_left _ (mem_sdiff.mpr ⟨hi, hni⟩))) hgt
      · exact Nat.not_lt_of_ge (le_max' D i (mem_union_right _ (mem_sdiff.mpr ⟨hi, hni⟩))) hgt
    have hle_eq : ∑ i ∈ S₁.filter (· ≤ e), 2 ^ i = ∑ i ∈ S₂.filter (· ≤ e), 2 ^ i := by
      have h1 := hsplit S₁; have h2 := hsplit S₂; rw [hupper] at h1; omega
    have hcontra : ∀ (A B : Finset ℕ), e ∈ A \ B →
        ∑ i ∈ A.filter (· ≤ e), 2 ^ i = ∑ i ∈ B.filter (· ≤ e), 2 ^ i → False := by
      intro A B he hsum
      have hge : 2 ^ e ≤ ∑ i ∈ A.filter (· ≤ e), 2 ^ i :=
        single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨(mem_sdiff.mp he).1, le_rfl⟩)
      have hlt : ∑ i ∈ B.filter (· ≤ e), 2 ^ i < 2 ^ e := sum_two_pow_lt e _ fun i hi ↦
        lt_of_le_of_ne (mem_filter.mp hi).2 fun h ↦
          (mem_sdiff.mp he).2 (by rw [← h]; exact (mem_filter.mp hi).1)
      omega
    rcases mem_union.mp (max'_mem D hD) with he | he
    exacts [hcontra S₁ S₂ he hle_eq, hcontra S₂ S₁ he hle_eq.symm]
  ext z; have hz : f z ∈ S₁ ↔ f z ∈ S₂ := by rw [hSe]
  simpa [S₁, S₂, mem_map] using hz

/-- Binary-code characterization of exceeding threshold `τ` under powers-of-2 weights
(`main.tex:350`). -/
theorem binCode_cut_iff {k : ℕ} (J : Finset (Fin k)) (τ : ℝ) :
    τ ≤ (∑ z ∈ J, (2 : ℝ) ^ (k - 1 - z.val)) ↔ Nat.ceil τ ≤ binCode J := by
  have hcast : ∑ z ∈ J, (2 : ℝ) ^ (k - 1 - z.val) = (binCode J : ℝ) := by
    rw [binCode_def]; push_cast; rfl
  rw [hcast, Nat.ceil_le]

/-- Ordered threshold partition property of powers-of-2 weights (`main.tex:350`). -/
theorem binCode_threshold_partition {k : ℕ} (J₁ J₂ : Finset (Fin k)) (τ : ℝ)
    (h : binCode J₁ ≤ binCode J₂) :
    (τ ≤ ∑ z ∈ J₁, (2 : ℝ) ^ (k - 1 - z.val) → τ ≤ ∑ z ∈ J₂, (2 : ℝ) ^ (k - 1 - z.val)) ∧
      (binCode J₂ < Nat.ceil τ → ∑ z ∈ J₁, (2 : ℝ) ^ (k - 1 - z.val) < τ) := by
  refine ⟨fun h1 ↦ (binCode_cut_iff J₂ τ).mpr ((binCode_cut_iff J₁ τ).mp h1 |>.trans h),
    fun h2 ↦ ?_⟩
  by_contra hle; rw [not_lt, binCode_cut_iff] at hle; omega

end BinaryPowersCut

section SpecialistModel

variable {α β : Type*} [Fintype α]

/-- Maximal specialist condition at secondary species `b` (`main.tex:369`). -/
def IsSpecialistAt (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) : Prop :=
  ∃ a₀ ∈ botNeighborFinset G b,
    ∀ J ⊆ botNeighborFinset G b, thresh b ≤ ∑ a ∈ J, w a b ↔ a₀ ∈ J

@[simp] lemma isSpecialistAt_iff (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) :
    IsSpecialistAt G w thresh b ↔ ∃ a₀ ∈ botNeighborFinset G b,
      ∀ J ⊆ botNeighborFinset G b, thresh b ≤ ∑ a ∈ J, w a b ↔ a₀ ∈ J := by
  unfold IsSpecialistAt; rfl

/-- Sufficient dominant-weight criterion for `IsSpecialistAt` (`main.tex:369`). -/
theorem specialist_of_dominant_weight [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) {a₀ : α}
    (ha₀ : a₀ ∈ botNeighborFinset G b) (hw : ∀ a ∈ botNeighborFinset G b, 0 ≤ w a b)
    (hge : thresh b ≤ w a₀ b) (hlt : ∑ a ∈ (botNeighborFinset G b).erase a₀, w a b < thresh b) :
    IsSpecialistAt G w thresh b := by
  refine ⟨a₀, ha₀, fun J hJ ↦ ⟨fun hsum ↦ ?_, fun ha₀J ↦ ?_⟩⟩
  · by_contra ha₀J
    have := sum_le_sum_of_subset_of_nonneg (subset_erase.mpr ⟨hJ, ha₀J⟩)
      fun a ha _ ↦ hw a (erase_subset _ _ ha)
    linarith
  · have := single_le_sum (fun a ha ↦ hw a (hJ ha)) ha₀J; linarith

/-- In the maximal specialist regime, `weightExceedProb G w thresh b j = j / k_b`
(`main.tex:369`). -/
theorem weightExceedProb_specialist (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) (hs : IsSpecialistAt G w thresh b)
    {j : ℕ} (hj : j ≤ secDeg G b) :
    weightExceedProb G w thresh b j = (j : ℝ) / (secDeg G b : ℝ) := by
  classical
  rcases (isSpecialistAt_iff G w thresh b).mp hs with ⟨a₀, ha₀, ha₀_iff⟩
  have hkpos : 1 ≤ secDeg G b := by rw [secDeg_def, one_le_card]; exact ⟨a₀, ha₀⟩
  rw [weightExceedProb_def]
  cases j with
  | zero =>
    have hE0 : weightExceedSubsets G w thresh b 0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro J hJ
      simp only [mem_weightExceedSubsets, card_eq_zero] at hJ
      rcases hJ with ⟨hsub, rfl, hsum⟩; exact absurd ((ha₀_iff ∅ hsub).mp hsum) (by simp)
    simp [hE0]
  | succ j =>
    have hsub : (weightExceedSubsets G w thresh b (j + 1)).card =
        (((botNeighborFinset G b).erase a₀).powersetCard j).card := by
      refine card_bij (fun J _ ↦ J.erase a₀) ?_ ?_ ?_
      · intro J hJ; simp only [mem_weightExceedSubsets] at hJ
        exact mem_powersetCard.mpr ⟨erase_subset_erase a₀ hJ.1,
          by rw [card_erase_of_mem ((ha₀_iff J hJ.1).mp hJ.2.2), hJ.2.1]; omega⟩
      · intro J₁ hJ₁ J₂ hJ₂ hEq; simp only [mem_weightExceedSubsets] at hJ₁ hJ₂
        rw [← insert_erase ((ha₀_iff J₁ hJ₁.1).mp hJ₁.2.2),
          ← insert_erase ((ha₀_iff J₂ hJ₂.1).mp hJ₂.2.2), hEq]
      · intro T hT; rcases mem_powersetCard.mp hT with ⟨hTA, hTcard⟩
        have ha₀nT : a₀ ∉ T := fun h ↦ (mem_erase.mp (hTA h)).1 rfl
        have hJ_sub : insert a₀ T ⊆ botNeighborFinset G b :=
          insert_subset_iff.mpr ⟨ha₀, hTA.trans (erase_subset _ _)⟩
        refine ⟨insert a₀ T, (mem_weightExceedSubsets G w thresh b (j + 1) _).mpr ⟨hJ_sub,
          by rw [card_insert_of_notMem ha₀nT, hTcard],
          (ha₀_iff _ hJ_sub).mpr (mem_insert_self a₀ T)⟩, erase_insert ha₀nT⟩
    rw [hsub, card_powersetCard, card_erase_of_mem ha₀, ← secDeg_def]
    have hchooseR : ((secDeg G b - 1).choose j : ℝ) * (secDeg G b : ℝ) =
        ((j : ℝ) + 1) * ((secDeg G b).choose (j + 1) : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (secDeg G b - 1) j
      have hk : secDeg G b - 1 + 1 = secDeg G b := by omega
      rw [hk] at h
      exact_mod_cast (by linarith : (secDeg G b - 1).choose j * secDeg G b =
        (j + 1) * (secDeg G b).choose (j + 1))
    rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos hj)).ne'
      (Nat.cast_pos.mpr hkpos).ne']
    simpa [Nat.cast_add, Nat.cast_one] using hchooseR

private lemma sum_Icc_hypergeometric_eq_sum_range {N K φ : ℕ} (hK : K ≤ N) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 0 K, (TauCeti.Probability.hypergeometricMeasure N K φ).real {j} * f j =
      ∑ j ∈ range (φ + 1), (TauCeti.Probability.hypergeometricWeight N K φ j).toReal * f j := by
  have hmeas : ∀ j, (TauCeti.Probability.hypergeometricMeasure N K φ).real {j} =
      (TauCeti.Probability.hypergeometricWeight N K φ j).toReal := fun j ↦ by
    rw [MeasureTheory.measureReal_def, TauCeti.Probability.hypergeometricMeasure_singleton hK]
  simp_rw [hmeas]
  have hzero : ∀ j, (φ < j ∨ K < j) →
      (TauCeti.Probability.hypergeometricWeight N K φ j).toReal * f j = 0 := fun j hj ↦ by
    have h0 : TauCeti.Probability.hypergeometricWeight N K φ j = 0 := by
      by_contra hne
      have := (TauCeti.Probability.hypergeometricWeight_ne_zero_iff N K φ j).mp hne; omega
    simp [h0]
  have h1 : ∑ j ∈ Icc 0 K, (TauCeti.Probability.hypergeometricWeight N K φ j).toReal * f j =
      ∑ j ∈ Icc 0 (min K φ), (TauCeti.Probability.hypergeometricWeight N K φ j).toReal * f j := by
    symm; refine sum_subset (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
      (fun j hj hnot ↦ hzero j (Or.inl (by
        simp only [mem_Icc, not_and, not_le] at hj hnot; have := hnot hj.1; omega)))
  have h2 : ∑ j ∈ range (φ + 1), (TauCeti.Probability.hypergeometricWeight N K φ j).toReal * f j =
      ∑ j ∈ Icc 0 (min K φ), (TauCeti.Probability.hypergeometricWeight N K φ j).toReal * f j := by
    symm; refine sum_subset (fun j hj ↦ by simp only [mem_Icc, mem_range] at hj ⊢; omega)
      (fun j hj hnot ↦ hzero j (Or.inr (by
        simp only [mem_Icc, mem_range, not_and, not_le] at hj hnot
        have := hnot (Nat.zero_le j); omega)))
  rw [h1, h2]

/-- Expected number of lost neighbors `𝔼(j | φ) = φ * k_b / N_p`. -/
theorem expected_lostNeighbors_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (φ : ℕ) (hφ : φ ≤ Fintype.card α) (_hα : 0 < Fintype.card α) (b : β) :
    ∑ j ∈ Icc 0 (secDeg G b),
        (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} *
          (j : ℝ) = (φ : ℝ) * (secDeg G b : ℝ) / (Fintype.card α : ℝ) := by
  have hk : secDeg G b ≤ Fintype.card α := secDeg_le_card G b
  have hint := TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hk hφ
  rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.integral_hypergeometricMeasure (fun k ↦ (k : ℝ)) hk] at hint
  simpa only [smul_eq_mul] using
    (sum_Icc_hypergeometric_eq_sum_range (φ := φ) hk (fun j ↦ (j : ℝ))).trans hint

/-- Expected remaining degree `𝔼(k'_b | φ) = k_b * (N_p - φ) / N_p` (`main.tex:373` repair). -/
theorem expected_remainingDeg_eq (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (φ : ℕ) (hφ : φ ≤ Fintype.card α) (hα : 0 < Fintype.card α) (b : β) :
    ∑ j ∈ Icc 0 (secDeg G b),
        (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} *
          ((secDeg G b : ℝ) - (j : ℝ)) =
      (secDeg G b : ℝ) * ((Fintype.card α : ℝ) - (φ : ℝ)) / (Fintype.card α : ℝ) := by
  have hk : secDeg G b ≤ Fintype.card α := secDeg_le_card G b
  have h1 : ∑ j ∈ Icc 0 (secDeg G b),
      (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} = 1 := by
    have hs := sum_Icc_hypergeometric_eq_sum_range (φ := φ) hk (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hs
    rw [hs, ← ENNReal.toReal_sum (fun j _ ↦
      TauCeti.Probability.hypergeometricWeight_ne_top (Fintype.card α) (secDeg G b) φ j hφ),
      TauCeti.Probability.sum_hypergeometricWeight hk hφ, ENNReal.toReal_one]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [h1, one_mul, expected_lostNeighbors_eq G φ hφ hα b]
  field_simp [Nat.cast_ne_zero.mpr hα.ne']

/-- Counterexample showing `main.tex:373` confuses remaining degree `k'_A` with lost neighbors `j`
(`K_{1,1}` at `φ = 0` gives `1 ≠ 0`). -/
theorem expected_remainingDeg_line373_counterexample :
    let G : BipartiteGraph (Fin 1) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
    (∑ j ∈ Icc 0 (secDeg G 0),
        (TauCeti.Probability.hypergeometricMeasure (Fintype.card (Fin 1)) (secDeg G 0) 0).real
          {j} * ((secDeg G 0 : ℝ) - (j : ℝ))) / (secDeg G 0 : ℝ) ≠
      (0 : ℝ) / (Fintype.card (Fin 1) : ℝ) := by
  let G : BipartiteGraph (Fin 1) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
  have hk : secDeg G 0 = 1 := by rw [secDeg_def, botNeighborFinset_def]; decide
  change (∑ j ∈ Icc 0 (secDeg G 0),
    (TauCeti.Probability.hypergeometricMeasure (Fintype.card (Fin 1)) (secDeg G 0) 0).real
      {j} * ((secDeg G 0 : ℝ) - (j : ℝ))) / (secDeg G 0 : ℝ) ≠
    (0 : ℝ) / (Fintype.card (Fin 1) : ℝ)
  rw [expected_remainingDeg_eq G 0 (by simp) (by simp) 0, hk, Fintype.card_fin]; norm_num

/-- In the maximal specialist regime, `weightedExtinctProb G w thresh φ b = φ / N_p`
(`main.tex:374`). -/
theorem weightedExtinctProb_specialist [DecidableEq α] (G : BipartiteGraph α β)
    [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ) {b : β}
    (hs : IsSpecialistAt G w thresh b) {φ : ℕ} (hφ : φ ≤ Fintype.card α) :
    weightedExtinctProb G w thresh φ b = (φ : ℝ) / (Fintype.card α : ℝ) := by
  rcases (isSpecialistAt_iff G w thresh b).mp hs with ⟨a₀, ha₀, _⟩
  have hkpos : 0 < secDeg G b := by rw [secDeg_def, card_pos]; exact ⟨a₀, ha₀⟩
  have hα : 0 < Fintype.card α := hkpos.trans_le (secDeg_le_card G b)
  rw [weightedExtinctProb_eq_sum_hypergeometric]
  have hcongr : ∑ j ∈ Icc 0 (secDeg G b),
        (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} *
          weightExceedProb G w thresh b j =
      (∑ j ∈ Icc 0 (secDeg G b),
          (TauCeti.Probability.hypergeometricMeasure (Fintype.card α) (secDeg G b) φ).real {j} *
            (j : ℝ)) / (secDeg G b : ℝ) := by
    rw [sum_div]; refine sum_congr rfl fun j hj ↦ ?_
    rw [weightExceedProb_specialist G w thresh b hs (mem_Icc.mp hj).2, mul_div_assoc']
  rw [hcongr, expected_lostNeighbors_eq G φ hφ hα b]; field_simp [Nat.cast_ne_zero.mpr hkpos.ne']

private lemma sum_range_natCast_real (n : ℕ) :
    ∑ φ ∈ range (n + 1), (φ : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma specialist_setup [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ)
    (hs : ∀ b : β, IsSpecialistAt G w thresh b) :
    Nonempty α ∧ (∀ φ ≤ Fintype.card α,
      weightedAvgExtinctProb G w thresh φ = (φ : ℝ) / (Fintype.card α : ℝ)) ∧
      ∑ φ ∈ range (Fintype.card α + 1), weightedAvgExtinctProb G w thresh φ =
        ((Fintype.card α : ℝ) + 1) / 2 := by
  obtain ⟨b₀⟩ := ‹Nonempty β›; obtain ⟨a₀, _, _⟩ := (isSpecialistAt_iff G w thresh b₀).mp (hs b₀)
  have : Nonempty α := ⟨a₀⟩
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : ∀ φ ≤ Fintype.card α,
      weightedAvgExtinctProb G w thresh φ = (φ : ℝ) / (Fintype.card α : ℝ) := fun φ hφ ↦ by
    rw [weightedAvgExtinctProb_def]; simp_rw [weightedExtinctProb_specialist G w thresh (hs _) hφ]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hβ]
  refine ⟨⟨a₀⟩, havg, ?_⟩
  rw [sum_congr rfl fun φ hφ ↦ havg φ (Nat.lt_succ_iff.mp (mem_range.mp hφ)),
    ← sum_div, sum_range_natCast_real]; field_simp [hα]

/-- Maximal specialist `weightedRobustnessMean` equals `1 / 2` (`main.tex:377`). -/
theorem weightedRobustnessMean_specialist [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ)
    (hs : ∀ b : β, IsSpecialistAt G w thresh b) :
    weightedRobustnessMean G w thresh = 1 / 2 := by
  obtain ⟨_, _, hsum⟩ := specialist_setup G w thresh hs
  rw [weightedRobustnessMean_complement, hsum]
  have hN1 : (Fintype.card α : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]; ring

/-- Maximal specialist `weightedRobustnessTrap` equals `1 / 2` (`main.tex:377`). -/
theorem weightedRobustnessTrap_specialist [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ)
    (hs : ∀ b : β, IsSpecialistAt G w thresh b) :
    weightedRobustnessTrap G w thresh = 1 / 2 := by
  obtain ⟨hαne, havg, _⟩ := specialist_setup G w thresh hs; have : Nonempty α := hαne
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weightedRobustnessTrap_complement, havg 0 (Nat.zero_le _), havg (Fintype.card α) le_rfl]
  have hIco : ∑ φ ∈ Ico 1 (Fintype.card α), weightedAvgExtinctProb G w thresh φ =
      ((Fintype.card α : ℝ) - 1) / 2 := by
    rw [sum_congr rfl fun φ hφ ↦ havg φ (mem_Ico.mp hφ).2.le, ← sum_div]
    have hIco_eq : Ico 1 (Fintype.card α) = (range (Fintype.card α)).erase 0 := by
      ext φ; simp only [mem_Ico, mem_erase, mem_range]; omega
    have hsum0 : ∑ φ ∈ Ico 1 (Fintype.card α), (φ : ℝ) = ∑ φ ∈ range (Fintype.card α), (φ : ℝ) := by
      rw [hIco_eq, sum_erase_eq_sub (mem_range.mpr Fintype.card_pos)]; simp
    have hm1 : Fintype.card α = (Fintype.card α - 1) + 1 := by
      have := Fintype.card_pos (α := α); omega
    rw [hsum0, hm1, sum_range_natCast_real, ← hm1, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    field_simp [hα]; ring
  rw [hIco]; field_simp [hα]; ring

/-- Maximal specialist `weightedRobustnessPaper` equals `(N_p + 1) / (2 * N_p)`. -/
theorem weightedRobustnessPaper_specialist [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (w : α → β → ℝ) (thresh : β → ℝ)
    (hs : ∀ b : β, IsSpecialistAt G w thresh b) :
    weightedRobustnessPaper G w thresh =
      ((Fintype.card α : ℝ) + 1) / (2 * (Fintype.card α : ℝ)) := by
  obtain ⟨hαne, _, hsum⟩ := specialist_setup G w thresh hs; have : Nonempty α := hαne
  rw [weightedRobustnessPaper_complement_repaired, hsum]
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]; ring

/-- Counterexample showing `weightedRobustnessPaper` in the maximal specialist case can differ from
`1 / 2` (`K_{1,1}` gives `1 ≠ 1 / 2`, refuting `main.tex:377` under Eq. (1)). -/
theorem specialist_robustnessPaper_ne_half :
    let G : BipartiteGraph (Fin 1) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
    let w : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let thresh : Fin 1 → ℝ := fun _ ↦ 1
    (∀ b : Fin 1, IsSpecialistAt G w thresh b) ∧
      weightedRobustnessPaper G w thresh = 1 ∧ weightedRobustnessPaper G w thresh ≠ 1 / 2 := by
  let G : BipartiteGraph (Fin 1) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
  let w : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let thresh : Fin 1 → ℝ := fun _ ↦ 1
  have hs : ∀ b : Fin 1, IsSpecialistAt G w thresh b := fun b ↦ by
    refine specialist_of_dominant_weight G w thresh b (a₀ := 0)
      (by rw [mem_botNeighborFinset]; trivial) (fun _ _ ↦ by norm_num)
      (by norm_num [w, thresh]) ?_
    have he : (botNeighborFinset G b).erase 0 = ∅ := by
      rw [botNeighborFinset_def]; ext a; fin_cases a; simp [G]
    simp [he, thresh]
  have hR : weightedRobustnessPaper G w thresh = 1 := by
    rw [weightedRobustnessPaper_specialist G w thresh hs, Fintype.card_fin]; norm_num
  exact ⟨hs, hR, by rw [hR]; norm_num⟩

end SpecialistModel

section GeneralistAndCrossover

variable {α β : Type*} [Fintype α]

/-- Under uniform edge weights `c > 0`, `weightExceedProb` is a step function at `⌈thresh b / c⌉`
(`main.tex:379`). -/
theorem weightExceedProb_uniform (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (b : β) {c : ℝ} (hc : 0 < c)
    (hw : ∀ a ∈ botNeighborFinset G b, w a b = c) {j : ℕ} (hj : j ≤ secDeg G b) :
    weightExceedProb G w thresh b j = if Nat.ceil (thresh b / c) ≤ j then 1 else 0 := by
  classical
  rw [weightExceedProb_def]
  have hsum_eq : ∀ J ∈ (botNeighborFinset G b).powersetCard j,
      (thresh b ≤ ∑ a ∈ J, w a b) ↔ Nat.ceil (thresh b / c) ≤ j := fun J hJ ↦ by
    rcases mem_powersetCard.mp hJ with ⟨hJA, hJc⟩
    rw [show ∑ a ∈ J, w a b = (j : ℝ) * c by
      rw [sum_congr rfl fun a ha ↦ hw a (hJA ha), sum_const, hJc, nsmul_eq_mul],
      ← div_le_iff₀ hc, Nat.ceil_le]
  by_cases hle : Nat.ceil (thresh b / c) ≤ j
  · simp only [hle, ↓reduceIte]
    have hE : weightExceedSubsets G w thresh b j = (botNeighborFinset G b).powersetCard j := by
      ext J; simp only [mem_weightExceedSubsets, mem_powersetCard]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, (hsum_eq J (mem_powersetCard.mpr h)).mpr hle⟩⟩
    rw [hE, card_powersetCard, ← secDeg_def,
      div_self (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hj))]
  · simp only [hle, ↓reduceIte]
    have hE : weightExceedSubsets G w thresh b j = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro J hJ; rw [mem_weightExceedSubsets] at hJ
      exact hle ((hsum_eq J (mem_powersetCard.mpr ⟨hJ.1, hJ.2.1⟩)).mp hJ.2.2)
    simp [hE]

/-- Under uniform edge weights `c > 0`, `weightedExtinctProb` reduces to `extinctProb`
(`main.tex:379`). -/
theorem weightedExtinctProb_uniform [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (w : α → β → ℝ) (thresh : β → ℝ) (φ : ℕ) (b : β) {c : ℝ} (hc : 0 < c)
    (hw : ∀ a ∈ botNeighborFinset G b, w a b = c) :
    weightedExtinctProb G w thresh φ b =
      extinctProb G (fun b' ↦ Nat.ceil (thresh b' / c)) φ b := by
  have hsub : weightedExtinctSubsets G w thresh φ b =
      extinctSubsets G (fun b' ↦ Nat.ceil (thresh b' / c)) φ b := by
    ext S; simp only [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, lostWeight_def,
      mem_extinctSubsets, isExtinctUnder_iff]
    refine and_congr_right fun _ ↦ ?_
    have hsub : lostNeighbors G S b ⊆ botNeighborFinset G b := by
      rw [lostNeighbors_def]; exact inter_subset_right
    rw [show ∑ a ∈ lostNeighbors G S b, w a b = ((lostNeighbors G S b).card : ℝ) * c by
      rw [sum_congr rfl fun a ha ↦ hw a (hsub ha), sum_const, nsmul_eq_mul],
      ← div_le_iff₀ hc, Nat.ceil_le]
  rw [weightedExtinctProb_def, extinctProb_def, hsub]

/-- When a secondary species `b` has degree `N_p`, `extinctProb` is an indicator at `thresh b ≤ φ`
(`main.tex:383-393`). -/
theorem extinctProb_fullDeg_eq [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj]
    (thresh : β → ℕ) {φ : ℕ} (hφ : φ ≤ Fintype.card α) (b : β)
    (hb : secDeg G b = Fintype.card α) :
    extinctProb G thresh φ b = if thresh b ≤ φ then 1 else 0 := by
  have huniv : botNeighborFinset G b = univ := eq_univ_of_card _ (by rwa [← secDeg_def])
  rw [extinctProb_def]
  by_cases ht : thresh b ≤ φ
  · simp only [ht, ↓reduceIte]
    have hE : extinctSubsets G thresh φ b = univ.powersetCard φ := by
      ext S; simp only [mem_extinctSubsets, isExtinctUnder_iff, lostNeighbors_def, huniv,
        inter_univ, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ ht⟩⟩
    rw [hE, card_powersetCard, card_univ,
      div_self (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hφ))]
  · simp only [ht, ↓reduceIte]
    have hE : extinctSubsets G thresh φ b = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro S hS
      simp only [mem_extinctSubsets, isExtinctUnder_iff, lostNeighbors_def, huniv,
        inter_univ] at hS
      exact ht (hS.1 ▸ hS.2)
    simp [hE]

private lemma sum_range_choose_mul_choose_eq :
    ∀ (N j k : ℕ), j ≤ k → k ≤ N →
      ∑ φ ∈ range (N + 1), φ.choose j * (N - φ).choose (k - j) =
        (N + 1).choose (k + 1) := by
  intro N; induction N with
  | zero =>
    intro j k hj hk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := ⟨by omega, by omega⟩
    simp
  | succ N ih =>
    intro j k hj hk; rw [sum_range_succ']
    simp_rw [show ∀ x, N + 1 - (x + 1) = N - x from fun x ↦ Nat.succ_sub_succ_eq_sub N x]
    cases j with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      by_cases hkN : k ≤ N
      · have ih0 := ih 0 k (Nat.zero_le k) hkN
        simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero] at ih0
        rw [ih0, Nat.choose_succ_succ' (N + 1) k, add_comm]
      · obtain rfl : k = N + 1 := by omega
        simp [sum_eq_zero fun x _ ↦ Nat.choose_eq_zero_of_lt (by omega : N - x < N + 1)]
    | succ j =>
      simp only [Nat.choose_zero_succ, zero_mul, add_zero]
      have hsplit :
          ∑ x ∈ range (N + 1), (x + 1).choose (j + 1) * (N - x).choose (k - (j + 1)) =
            ∑ x ∈ range (N + 1), x.choose j * (N - x).choose (k - (j + 1)) +
              ∑ x ∈ range (N + 1), x.choose (j + 1) * (N - x).choose (k - (j + 1)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ ↦ by rw [Nat.choose_succ_succ x j, add_mul]
      have h1 :
          ∑ x ∈ range (N + 1), x.choose j * (N - x).choose (k - (j + 1)) = (N + 1).choose k := by
        have ih1 := ih j (k - 1) (by omega) (by omega)
        rwa [show k - 1 - j = k - (j + 1) by omega, show k - 1 + 1 = k by omega] at ih1
      rw [hsplit, h1]
      by_cases hkN : k ≤ N
      · rw [ih (j + 1) k hj hkN, Nat.choose_succ_succ' (N + 1) k]
      · obtain rfl : k = N + 1 := by omega
        have hzero :
            ∑ x ∈ range (N + 1), x.choose (j + 1) * (N - x).choose (N + 1 - (j + 1)) = 0 :=
          sum_eq_zero fun x hx ↦ by
            rw [mem_range] at hx
            by_cases hlt : x < j + 1
            · simp [Nat.choose_eq_zero_of_lt hlt]
            · simp [Nat.choose_eq_zero_of_lt (by omega : N - x < N - j)]
        rw [hzero, add_zero, Nat.choose_self, Nat.choose_self]

private lemma choose_hypergeometric_symm_nat {N k φ j : ℕ} (hjk : j ≤ k) (hjφ : j ≤ φ) :
    (k + 1) * (N + 1).choose (k + 1) * (k.choose j * (N - k).choose (φ - j)) =
      (N + 1) * (φ.choose j * (N - φ).choose (k - j)) * N.choose φ := by
  have habs : (k + 1) * (N + 1).choose (k + 1) = (N + 1) * N.choose k := by
    have h := Nat.add_one_mul_choose_eq N k; linarith
  have h1 := Nat.choose_mul (n := N) hjk; have h2 := Nat.choose_mul (n := N) hjφ
  let M := N - j; let a := k - j; let b := φ - j
  have h3 : M.choose a * (M - a).choose b = M.choose (a + b) * (a + b).choose a := by
    have h := (Nat.choose_mul (n := M) (Nat.le_add_right a b)).symm
    rwa [Nat.add_sub_cancel_left] at h
  have h4 : M.choose b * (M - b).choose a = M.choose (a + b) * (a + b).choose b := by
    have h := (Nat.choose_mul (n := M) (Nat.le_add_left b a)).symm
    rwa [Nat.add_sub_cancel_right] at h
  have hsymm : (a + b).choose a = (a + b).choose b := by
    rw [← Nat.choose_symm (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  have h34 : (N - j).choose a * (N - k).choose b = (N - j).choose b * (N - φ).choose a := by
    rw [← show M - a = N - k by omega, ← show M - b = N - φ by omega, h3, h4, hsymm]
  calc (k + 1) * (N + 1).choose (k + 1) * (k.choose j * (N - k).choose (φ - j))
      = (N + 1) * (N.choose k * k.choose j * (N - k).choose (φ - j)) := by rw [habs]; ring
    _ = (N + 1) * (N.choose j * ((N - j).choose a * (N - k).choose b)) := by rw [h1]; ring
    _ = (N + 1) * (N.choose j * ((N - j).choose b * (N - φ).choose a)) := by rw [h34]
    _ = (N + 1) * ((N.choose j * (N - j).choose (φ - j)) * (N - φ).choose (k - j)) := by ring
    _ = (N + 1) * (φ.choose j * (N - φ).choose (k - j)) * N.choose φ := by rw [← h2]; ring

private lemma sum_hypergeometricMeasure_over_sample {N k j : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    ∑ φ ∈ range (N + 1), (TauCeti.Probability.hypergeometricMeasure N k φ).real {j} =
      ((N : ℝ) + 1) / ((k : ℝ) + 1) := by
  have hterm : ∀ φ ∈ range (N + 1),
      ((k : ℝ) + 1) * ((N + 1).choose (k + 1) : ℝ) *
          (TauCeti.Probability.hypergeometricMeasure N k φ).real {j} =
        ((N : ℝ) + 1) * ((φ.choose j : ℝ) * ((N - φ).choose (k - j) : ℝ)) := fun φ hφ ↦ by
    have hφN : φ ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hφ)
    rw [TauCeti.Probability.hypergeometricMeasure_real_singleton hk j]
    by_cases hjφ : j ≤ φ
    · simp only [hjφ, ↓reduceIte]
      by_cases hdiff : φ - j ≤ N - k
      · rw [mul_div_assoc', div_eq_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hφN))]
        exact_mod_cast choose_hypergeometric_symm_nat hjk hjφ
      · simp [Nat.choose_eq_zero_of_lt (by omega : N - k < φ - j),
          Nat.choose_eq_zero_of_lt (by omega : N - φ < k - j)]
    · simp [hjφ, Nat.choose_eq_zero_of_lt (by omega : φ < j)]
  have hsum : ((k : ℝ) + 1) * ((N + 1).choose (k + 1) : ℝ) *
        ∑ φ ∈ range (N + 1), (TauCeti.Probability.hypergeometricMeasure N k φ).real {j} =
      ((N : ℝ) + 1) * ((N + 1).choose (k + 1) : ℝ) := by
    rw [mul_sum, sum_congr rfl hterm, ← mul_sum]
    congr 1; exact_mod_cast sum_range_choose_mul_choose_eq N j k hjk hk
  have hc1 : ((N + 1).choose (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  rw [eq_div_iff (by positivity)]
  have hmul : ((∑ φ ∈ range (N + 1),
      (TauCeti.Probability.hypergeometricMeasure N k φ).real {j}) * ((k : ℝ) + 1) -
      ((N : ℝ) + 1)) * ((N + 1).choose (k + 1) : ℝ) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hc1)

/-- Chu-Vandermonde closed form for `robustnessMean` (`main.tex:383-395`). -/
theorem robustnessMean_closedForm [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (thresh : β → ℕ) :
    robustnessMean G thresh =
      (∑ b : β, ((min (thresh b) (secDeg G b + 1) : ℕ) : ℝ) / ((secDeg G b : ℝ) + 1)) /
        (Fintype.card β : ℝ) := by
  rw [robustnessMean_complement]; simp_rw [avgExtinctProb_def]; rw [← sum_div, sum_comm]
  have hcardβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN1 : (Fintype.card α : ℝ) + 1 ≠ 0 := by positivity
  have hspec : ∀ b : β, 1 - (∑ φ ∈ range (Fintype.card α + 1), extinctProb G thresh φ b) /
        ((Fintype.card α : ℝ) + 1) =
      ((min (thresh b) (secDeg G b + 1) : ℕ) : ℝ) / ((secDeg G b : ℝ) + 1) := fun b ↦ by
    have hk : secDeg G b ≤ Fintype.card α := secDeg_le_card G b
    by_cases htk : secDeg G b + 1 ≤ thresh b
    · have hzero : ∀ φ, extinctProb G thresh φ b = 0 := fun φ ↦ by
        rw [extinctProb_eq_sum_hypergeometric, Icc_eq_empty (by omega)]; simp
      simp [hzero, min_eq_right htk, div_self (by positivity : (secDeg G b : ℝ) + 1 ≠ 0)]
    · have hsum : ∑ φ ∈ range (Fintype.card α + 1), extinctProb G thresh φ b =
          ((secDeg G b + 1 - thresh b : ℕ) : ℝ) *
            (((Fintype.card α : ℝ) + 1) / ((secDeg G b : ℝ) + 1)) := by
        simp_rw [extinctProb_eq_sum_hypergeometric]; rw [sum_comm]
        rw [sum_congr rfl fun j hj ↦
          sum_hypergeometricMeasure_over_sample (mem_Icc.mp hj).2 hk,
          sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [hsum, min_eq_left (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hk1 : (secDeg G b : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hN1, hk1]; ring
  have havg :
      1 - (∑ b : β, ∑ φ ∈ range (Fintype.card α + 1), extinctProb G thresh φ b) /
          (Fintype.card β : ℝ) / ((Fintype.card α : ℝ) + 1) =
        (∑ b : β, (1 - (∑ φ ∈ range (Fintype.card α + 1), extinctProb G thresh φ b) /
          ((Fintype.card α : ℝ) + 1))) / (Fintype.card β : ℝ) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hcardβ]
    simp_rw [← sum_div]; ring
  rw [havg]; congr 1; exact sum_congr rfl fun b _ ↦ hspec b

/-- Closed-form `robustnessMean` when all secondary species have degree `N_p` and `i_k ≤ N_p`. -/
theorem robustnessMean_fullDeg_eq [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (thresh : β → ℕ) (i_k : ℕ)
    (hdeg : ∀ b : β, secDeg G b = Fintype.card α)
    (ht : ∀ b : β, thresh b = i_k) (hi : i_k ≤ Fintype.card α) :
    robustnessMean G thresh = (i_k : ℝ) / ((Fintype.card α : ℝ) + 1) := by
  rw [robustnessMean_closedForm]
  simp_rw [hdeg, ht, min_eq_left (by omega : i_k ≤ Fintype.card α + 1)]
  rw [sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Closed-form `robustnessPaper` when all secondary species have degree `N_p` and `i_k ≤ N_p`
(`main.tex:395`). -/
theorem robustnessPaper_fullDeg_eq [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] (thresh : β → ℕ) (i_k : ℕ)
    (hdeg : ∀ b : β, secDeg G b = Fintype.card α)
    (ht : ∀ b : β, thresh b = i_k) (hi : i_k ≤ Fintype.card α) :
    robustnessPaper G thresh = (i_k : ℝ) / (Fintype.card α : ℝ) := by
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsurv : ∀ φ ≤ Fintype.card α,
      avgSurviveProb G thresh φ = if φ < i_k then 1 else 0 := fun φ hφ ↦ by
    rw [avgSurviveProb_eq_one_sub, avgExtinctProb_def]
    simp_rw [extinctProb_fullDeg_eq G thresh hφ _ (hdeg _), ht]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hβ]
    by_cases hlt : φ < i_k
    · simp [hlt, show ¬ i_k ≤ φ by omega]
    · simp [hlt, show i_k ≤ φ by omega]
  rw [robustnessPaper_def, robustnessPaperOfCurve_def,
    sum_congr rfl fun φ hφ ↦ hsurv φ (Nat.lt_succ_iff.mp (mem_range.mp hφ)), ← sum_filter]
  have hfilt : (range (Fintype.card α + 1)).filter (· < i_k) = range i_k := by
    ext φ; simp only [mem_filter, mem_range]; omega
  rw [hfilt, sum_const, card_range, nsmul_eq_mul, mul_one]

private lemma weightedAvgSurviveProb_uniform_eq [DecidableEq α] [Fintype β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {c : ℝ} (hc : 0 < c)
    (w : α → β → ℝ) (thresh : β → ℝ) (i_k : ℕ)
    (hw : ∀ b : β, ∀ a ∈ botNeighborFinset G b, w a b = c)
    (hceil : ∀ b : β, Nat.ceil (thresh b / c) = i_k) (φ : ℕ) :
    weightedAvgSurviveProb G w thresh φ = avgSurviveProb G (fun _ ↦ i_k) φ := by
  rw [weightedAvgSurviveProb_def, avgSurviveProb_def]
  congr 1; refine sum_congr rfl fun b _ ↦ ?_
  rw [weightedExtinctProb_uniform G w thresh φ b hc (hw b)]
  have hsub : extinctSubsets G (fun b' ↦ Nat.ceil (thresh b' / c)) φ b =
      extinctSubsets G (fun _ ↦ i_k) φ b := by
    ext S; simp [mem_extinctSubsets, isExtinctUnder_iff, hceil b]
  rw [extinctProb_def, extinctProb_def, hsub]

private lemma weightedRobustness_uniform_fullDeg [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {c T : ℝ} (hc : 0 < c)
    (w : α → β → ℝ) (thresh : β → ℝ)
    (hw : ∀ b : β, ∀ a ∈ botNeighborFinset G b, w a b = c)
    (hdeg : ∀ b : β, secDeg G b = Fintype.card α)
    (ht : ∀ b : β, thresh b = T * (c * (Fintype.card α : ℝ))) (hT1 : T ≤ 1) :
    let i_k := Nat.ceil (T * (Fintype.card α : ℝ))
    weightedRobustnessMean G w thresh = (i_k : ℝ) / ((Fintype.card α : ℝ) + 1) ∧
      weightedRobustnessPaper G w thresh = (i_k : ℝ) / (Fintype.card α : ℝ) := by
  let i_k := Nat.ceil (T * (Fintype.card α : ℝ))
  have hi : i_k ≤ Fintype.card α :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hT1)
  have hceil : ∀ b : β, Nat.ceil (thresh b / c) = i_k := fun b ↦ by
    rw [ht b, show T * (c * (Fintype.card α : ℝ)) / c = T * (Fintype.card α : ℝ) by
      field_simp [hc.ne']]
  have hsurv := weightedAvgSurviveProb_uniform_eq G hc w thresh i_k hw hceil
  refine ⟨?_, ?_⟩
  · rw [weightedRobustnessMean_def, show robustnessMeanOfCurve (Fintype.card α)
        (weightedAvgSurviveProb G w thresh) = robustnessMean G (fun _ ↦ i_k) by
      rw [robustnessMean_def, robustnessMeanOfCurve_def, robustnessMeanOfCurve_def]
      exact congrArg (· / _) (sum_congr rfl fun φ _ ↦ hsurv φ),
      robustnessMean_fullDeg_eq G (fun _ ↦ i_k) i_k hdeg (fun _ ↦ rfl) hi]
  · rw [weightedRobustnessPaper_def, show robustnessPaperOfCurve (Fintype.card α)
        (weightedAvgSurviveProb G w thresh) = robustnessPaper G (fun _ ↦ i_k) by
      rw [robustnessPaper_def, robustnessPaperOfCurve_def, robustnessPaperOfCurve_def]
      exact congrArg (· / _) (sum_congr rfl fun φ _ ↦ hsurv φ),
      robustnessPaper_fullDeg_eq G (fun _ ↦ i_k) i_k hdeg (fun _ ↦ rfl) hi]

private lemma two_mul_ceil_le_succ_of_lt_half {N : ℕ} {T : ℝ} (hT : T < 1 / 2) :
    2 * Nat.ceil (T * (N : ℝ)) ≤ N + 1 := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmR : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : N = 2 * m)
    have := Nat.ceil_le.mpr (by rw [hmR]; nlinarith [Nat.cast_nonneg (α := ℝ) m] :
      T * (N : ℝ) ≤ (m : ℝ)); omega
  · have hmR : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : N = 2 * m + 1)
    have := Nat.ceil_le.mpr (by push_cast; rw [hmR]; nlinarith [Nat.cast_nonneg (α := ℝ) m] :
      T * (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ)); omega

/-- Generalist vs specialist crossover for `0 ≤ T < 1 / 2` (`main.tex:395`). -/
theorem generalist_le_specialist_of_lt_half [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {c T : ℝ} (hc : 0 < c)
    (w w_s : α → β → ℝ) (thresh thresh_s : β → ℝ)
    (hw : ∀ b : β, ∀ a ∈ botNeighborFinset G b, w a b = c)
    (hdeg : ∀ b : β, secDeg G b = Fintype.card α) (hα : 1 ≤ Fintype.card α)
    (ht : ∀ b : β, thresh b = T * (c * (Fintype.card α : ℝ)))
    (hs : ∀ b : β, IsSpecialistAt G w_s thresh_s b) (_hT0 : 0 ≤ T) (hT : T < 1 / 2) :
    weightedRobustnessMean G w thresh ≤ weightedRobustnessMean G w_s thresh_s ∧
      weightedRobustnessPaper G w thresh ≤ weightedRobustnessPaper G w_s thresh_s := by
  obtain ⟨hM, hP⟩ := weightedRobustness_uniform_fullDeg G hc w thresh hw hdeg ht (by linarith)
  rw [hM, hP, weightedRobustnessMean_specialist G w_s thresh_s hs,
    weightedRobustnessPaper_specialist G w_s thresh_s hs]
  have hb : 2 * (Nat.ceil (T * (Fintype.card α : ℝ)) : ℝ) ≤ (Fintype.card α : ℝ) + 1 := by
    exact_mod_cast two_mul_ceil_le_succ_of_lt_half hT
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
  exact ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith,
    by rw [div_le_div_iff₀ hN (by positivity)]; nlinarith⟩

/-- Strict crossover when `0 ≤ T < 1 / 2` and `N_p` is even (`main.tex:395`). -/
theorem generalist_lt_specialist_of_lt_half_even [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {c T : ℝ} (hc : 0 < c)
    (w w_s : α → β → ℝ) (thresh thresh_s : β → ℝ)
    (hw : ∀ b : β, ∀ a ∈ botNeighborFinset G b, w a b = c)
    (hdeg : ∀ b : β, secDeg G b = Fintype.card α) (hα : 1 ≤ Fintype.card α)
    (heven : Even (Fintype.card α))
    (ht : ∀ b : β, thresh b = T * (c * (Fintype.card α : ℝ)))
    (hs : ∀ b : β, IsSpecialistAt G w_s thresh_s b) (_hT0 : 0 ≤ T) (hT : T < 1 / 2) :
    weightedRobustnessMean G w thresh < weightedRobustnessMean G w_s thresh_s ∧
      weightedRobustnessPaper G w thresh < weightedRobustnessPaper G w_s thresh_s := by
  obtain ⟨hM, hP⟩ := weightedRobustness_uniform_fullDeg G hc w thresh hw hdeg ht (by linarith)
  rw [hM, hP, weightedRobustnessMean_specialist G w_s thresh_s hs,
    weightedRobustnessPaper_specialist G w_s thresh_s hs]
  rcases heven with ⟨m, hm⟩
  have hmR : (Fintype.card α : ℝ) = 2 * (m : ℝ) := by
    exact_mod_cast (by omega : Fintype.card α = 2 * m)
  have hc1 : Nat.ceil (T * (Fintype.card α : ℝ)) ≤ m := Nat.ceil_le.mpr (by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [hmR]; nlinarith)
  have hb : 2 * (Nat.ceil (T * (Fintype.card α : ℝ)) : ℝ) < (Fintype.card α : ℝ) + 1 := by
    exact_mod_cast (by omega : 2 * Nat.ceil (T * (Fintype.card α : ℝ)) < Fintype.card α + 1)
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
  exact ⟨by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith,
    by rw [div_lt_div_iff₀ hN (by positivity)]; nlinarith⟩

/-- Generalist vs specialist crossover for `1 / 2 < T ≤ 1` (`main.tex:395`). -/
theorem specialist_le_generalist_of_half_lt [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {c T : ℝ} (hc : 0 < c)
    (w w_s : α → β → ℝ) (thresh thresh_s : β → ℝ)
    (hw : ∀ b : β, ∀ a ∈ botNeighborFinset G b, w a b = c)
    (hdeg : ∀ b : β, secDeg G b = Fintype.card α) (hα : 1 ≤ Fintype.card α)
    (ht : ∀ b : β, thresh b = T * (c * (Fintype.card α : ℝ)))
    (hs : ∀ b : β, IsSpecialistAt G w_s thresh_s b) (hT : 1 / 2 < T) (hT1 : T ≤ 1) :
    weightedRobustnessMean G w_s thresh_s ≤ weightedRobustnessMean G w thresh ∧
      weightedRobustnessPaper G w_s thresh_s ≤ weightedRobustnessPaper G w thresh := by
  obtain ⟨hM, hP⟩ := weightedRobustness_uniform_fullDeg G hc w thresh hw hdeg ht hT1
  rw [hM, hP, weightedRobustnessMean_specialist G w_s thresh_s hs,
    weightedRobustnessPaper_specialist G w_s thresh_s hs]
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
  have hltN : Fintype.card α < 2 * Nat.ceil (T * (Fintype.card α : ℝ)) := by
    exact_mod_cast (by have := Nat.le_ceil (T * (Fintype.card α : ℝ)); nlinarith :
      (Fintype.card α : ℝ) < 2 * (Nat.ceil (T * (Fintype.card α : ℝ)) : ℝ))
  have hb : (Fintype.card α : ℝ) + 1 ≤ 2 * (Nat.ceil (T * (Fintype.card α : ℝ)) : ℝ) := by
    exact_mod_cast (by omega : Fintype.card α + 1 ≤ 2 * Nat.ceil (T * (Fintype.card α : ℝ)))
  exact ⟨by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith,
    by rw [div_le_div_iff₀ (by positivity) hN]; nlinarith⟩

/-- Strict crossover when `1 / 2 < T ≤ 1` and either `N_p` is even or `(N_p + 1) / (2 * N_p) < T`
(`main.tex:395`). -/
theorem specialist_lt_generalist_of_half_lt [DecidableEq α] [Fintype β] [Nonempty β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {c T : ℝ} (hc : 0 < c)
    (w w_s : α → β → ℝ) (thresh thresh_s : β → ℝ)
    (hw : ∀ b : β, ∀ a ∈ botNeighborFinset G b, w a b = c)
    (hdeg : ∀ b : β, secDeg G b = Fintype.card α) (hα : 1 ≤ Fintype.card α)
    (ht : ∀ b : β, thresh b = T * (c * (Fintype.card α : ℝ)))
    (hs : ∀ b : β, IsSpecialistAt G w_s thresh_s b) (hT : 1 / 2 < T) (hT1 : T ≤ 1)
    (hstrict : Even (Fintype.card α) ∨
      ((Fintype.card α : ℝ) + 1) / (2 * (Fintype.card α : ℝ)) < T) :
    weightedRobustnessMean G w_s thresh_s < weightedRobustnessMean G w thresh ∧
      weightedRobustnessPaper G w_s thresh_s < weightedRobustnessPaper G w thresh := by
  obtain ⟨hM, hP⟩ := weightedRobustness_uniform_fullDeg G hc w thresh hw hdeg ht hT1
  rw [hM, hP, weightedRobustnessMean_specialist G w_s thresh_s hs,
    weightedRobustnessPaper_specialist G w_s thresh_s hs]
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
  have hb : (Fintype.card α : ℝ) + 1 < 2 * (Nat.ceil (T * (Fintype.card α : ℝ)) : ℝ) := by
    rcases hstrict with ⟨m, hm⟩ | hgt
    · have hlt : Fintype.card α < 2 * Nat.ceil (T * (Fintype.card α : ℝ)) := by
        exact_mod_cast (by have := Nat.le_ceil (T * (Fintype.card α : ℝ)); nlinarith :
          (Fintype.card α : ℝ) < 2 * (Nat.ceil (T * (Fintype.card α : ℝ)) : ℝ))
      exact_mod_cast (by omega : Fintype.card α + 1 < 2 * Nat.ceil (T * (Fintype.card α : ℝ)))
    · have := (div_lt_iff₀ (by positivity)).mp hgt
      have := Nat.le_ceil (T * (Fintype.card α : ℝ)); linarith
  exact ⟨by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith,
    by rw [div_lt_div_iff₀ (by positivity) hN]; nlinarith⟩

private lemma k31_botNeighbor (b : Fin 1) :
    botNeighborFinset (BipartiteGraph.ofAdj fun (_ : Fin 3) (_ : Fin 1) ↦ True) b = univ := by
  rw [botNeighborFinset_def]; ext a; simp

/-- Tie witness at `N_p = 3, T = 11 / 20 > 1 / 2` where generalist and specialist both give
`weightedRobustnessMean = 1 / 2`. -/
theorem generalist_specialist_tie_witness :
    let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
    let w : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let thresh : Fin 1 → ℝ := fun _ ↦ (11 / 20 : ℝ) * 3
    let w_s : Fin 3 → Fin 1 → ℝ := fun a _ ↦ if a = 0 then 1 else 0
    let thresh_s : Fin 1 → ℝ := fun _ ↦ 1
    (1 / 2 : ℝ) < 11 / 20 ∧ (11 / 20 : ℝ) ≤ 1 ∧ weightedRobustnessMean G w thresh = 1 / 2 ∧
      weightedRobustnessMean G w_s thresh_s = 1 / 2 ∧
      weightedRobustnessMean G w thresh = weightedRobustnessMean G w_s thresh_s := by
  let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
  let w : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  let thresh : Fin 1 → ℝ := fun _ ↦ (11 / 20 : ℝ) * 3
  let w_s : Fin 3 → Fin 1 → ℝ := fun a _ ↦ if a = 0 then 1 else 0
  let thresh_s : Fin 1 → ℝ := fun _ ↦ 1
  have hs : ∀ b : Fin 1, IsSpecialistAt G w_s thresh_s b := fun b ↦ by
    refine specialist_of_dominant_weight G w_s thresh_s b (a₀ := 0)
      (by rw [mem_botNeighborFinset]; trivial)
      (fun a _ ↦ by dsimp [w_s]; split_ifs <;> norm_num) (by norm_num [w_s, thresh_s]) ?_
    rw [sum_eq_zero fun a ha ↦ by simp [w_s, (mem_erase.mp ha).1]]; norm_num [thresh_s]
  have hgen : weightedRobustnessMean G w thresh = 1 / 2 := by
    have h := (weightedRobustness_uniform_fullDeg G one_pos w thresh (fun _ _ _ ↦ rfl)
      (fun b ↦ by rw [secDeg_def, k31_botNeighbor]; decide)
      (T := 11 / 20) (fun _ ↦ by simp [thresh, Fintype.card_fin]) (by norm_num)).1
    have hc : Nat.ceil ((11 / 20 : ℝ) * (Fintype.card (Fin 3) : ℝ)) = 2 := by
      rw [Fintype.card_fin, Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [h, hc, Fintype.card_fin]; norm_num
  have hspec := weightedRobustnessMean_specialist G w_s thresh_s hs
  exact ⟨by norm_num, by norm_num, hgen, hspec, hgen.trans hspec.symm⟩

/-- Figure 10(b) sub-half generalist witness when `k < N_p` (`N_p = 4, N_s = 1, k = 2, T = 1 / 2`:
`weightedRobustnessMean = 1 / 3 < 1 / 2`). -/
theorem fig10b_subhalf_generalist_witness :
    let G : BipartiteGraph (Fin 4) (Fin 1) := BipartiteGraph.ofAdj fun a _ ↦ a.val < 2
    let w : Fin 4 → Fin 1 → ℝ := fun _ _ ↦ 1
    let thresh : Fin 1 → ℝ := propThresh G w (1 / 2)
    secDeg G 0 = 2 ∧ secDeg G 0 < Fintype.card (Fin 4) ∧
      weightedRobustnessMean G w thresh = 1 / 3 ∧ weightedRobustnessMean G w thresh < 1 / 2 := by
  let G : BipartiteGraph (Fin 4) (Fin 1) := BipartiteGraph.ofAdj fun a _ ↦ a.val < 2
  let w : Fin 4 → Fin 1 → ℝ := fun _ _ ↦ 1
  let thresh : Fin 1 → ℝ := propThresh G w (1 / 2)
  have hdeg : secDeg G 0 = 2 := by rw [secDeg_def, botNeighborFinset_def]; decide
  have htot : totalWeight G w 0 = 2 := by
    rw [totalWeight_def, sum_congr rfl (fun _ _ ↦ rfl), sum_const, nsmul_eq_mul, mul_one,
      ← secDeg_def, hdeg]; norm_num
  have hceil : ∀ b : Fin 1, Nat.ceil (thresh b / 1) = 1 := fun b ↦ by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    rw [div_one, show thresh 0 = 1 by simp only [thresh, propThresh_def, htot]; norm_num,
      Nat.ceil_one]
  have hmean : weightedRobustnessMean G w thresh = 1 / 3 := by
    have hsurv := weightedAvgSurviveProb_uniform_eq G one_pos w thresh 1 (fun _ _ _ ↦ rfl) hceil
    rw [weightedRobustnessMean_def, show robustnessMeanOfCurve (Fintype.card (Fin 4))
        (weightedAvgSurviveProb G w thresh) = robustnessMean G (fun _ ↦ 1) by
      rw [robustnessMean_def, robustnessMeanOfCurve_def, robustnessMeanOfCurve_def]
      exact congrArg (· / _) (sum_congr rfl fun φ _ ↦ hsurv φ),
      robustnessMean_closedForm]
    simp [hdeg]; norm_num
  exact ⟨hdeg, by rw [hdeg, Fintype.card_fin]; norm_num, hmean, by rw [hmean]; norm_num⟩

private lemma k31_ref_witness {τ : ℝ} (hτ1 : 1 < τ) (hτ2 : τ ≤ 2) :
    let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
    let w_u : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let w_s : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![3, 0, 0] : Fin 3 → ℝ) a
    let thresh : Fin 1 → ℝ := fun _ ↦ τ
    totalWeight G w_u 0 = 3 ∧ totalWeight G w_s 0 = 3 ∧ IsSpecialistAt G w_s thresh 0 ∧
      weightedRobustnessMean G w_s thresh = 1 / 2 ∧
      weightedRobustnessMean G w_u thresh = 1 / 2 := by
  let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
  let w_u : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  let w_s : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![3, 0, 0] : Fin 3 → ℝ) a
  let thresh : Fin 1 → ℝ := fun _ ↦ τ
  have htot_u : totalWeight G w_u 0 = 3 := by
    rw [totalWeight_def, k31_botNeighbor, Fin.sum_univ_three]; norm_num [w_u]
  have htot_s : totalWeight G w_s 0 = 3 := by
    rw [totalWeight_def, k31_botNeighbor, Fin.sum_univ_three]; norm_num [w_s]
  have hs : ∀ b : Fin 1, IsSpecialistAt G w_s thresh b := fun b ↦ by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    refine specialist_of_dominant_weight G w_s thresh 0 (a₀ := 0)
      (by rw [mem_botNeighborFinset]; trivial) (fun a _ ↦ by fin_cases a <;> norm_num [w_s])
      (by norm_num [w_s, thresh]; linarith) ?_
    rw [show (botNeighborFinset G 0).erase 0 = ({1, 2} : Finset (Fin 3)) by
      rw [k31_botNeighbor]; decide]
    norm_num [w_s, thresh]; linarith
  have hmean_u : weightedRobustnessMean G w_u thresh = 1 / 2 := by
    have h := (weightedRobustness_uniform_fullDeg G one_pos w_u thresh (fun _ _ _ ↦ rfl)
      (fun b ↦ by rw [secDeg_def, k31_botNeighbor]; decide)
      (T := τ / 3) (fun _ ↦ by simp [thresh, Fintype.card_fin]) (by linarith)).1
    have hc : Nat.ceil ((τ / 3) * (Fintype.card (Fin 3) : ℝ)) = 2 := by
      rw [Fintype.card_fin, Nat.ceil_eq_iff (by norm_num)]; constructor <;> linarith
    rw [h, hc, Fintype.card_fin]; norm_num
  exact ⟨htot_u, htot_s, hs 0, weightedRobustnessMean_specialist G w_s thresh hs, hmean_u⟩

private lemma k31_extinctProb_eq (w : Fin 3 → Fin 1 → ℝ) (τ : ℝ) (φ : ℕ)
    (E : Finset (Finset (Fin 3)))
    (hE : ∀ S : Finset (Fin 3), (S.card = φ ∧ τ ≤ ∑ a ∈ S, w a 0) ↔ S ∈ E) :
    weightedExtinctProb (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) φ 0 =
      (E.card : ℝ) / ((3 : ℕ).choose φ : ℝ) := by
  have hsub :
      weightedExtinctSubsets (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) φ 0 = E := by
    ext S; simp only [mem_weightedExtinctSubsets, isWeightedExtinctUnder_iff, lostWeight_def,
      lostNeighbors_def, k31_botNeighbor, inter_univ, hE]
  rw [weightedExtinctProb_def, hsub, Fintype.card_fin]

private lemma k31_robustness_eval (w : Fin 3 → Fin 1 → ℝ) (τ c1 c2 : ℝ)
    (hτ0 : 0 < τ) (hτ3 : τ ≤ ∑ a : Fin 3, w a 0)
    (h1 : weightedExtinctProb (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) 1 0 = c1)
    (h2 : weightedExtinctProb (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) 2 0 = c2) :
    weightedRobustnessMean (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) =
      (3 - (c1 + c2)) / 4 := by
  have h0 : weightedExtinctProb (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) 0 0 = 0 := by
    rw [k31_extinctProb_eq w τ 0 ∅ fun S ↦ by
      simp only [card_eq_zero, notMem_empty, iff_false]; rintro ⟨rfl, h⟩; norm_num at h; linarith]
    simp
  have h3 : weightedExtinctProb (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) 3 0 = 1 := by
    rw [k31_extinctProb_eq w τ 3 {univ} fun S ↦ by
      simp only [mem_singleton]
      exact ⟨fun ⟨hc, _⟩ ↦ eq_univ_of_card S (by simpa using hc),
        by rintro rfl; exact ⟨by decide, hτ3⟩⟩]
    norm_num
  rw [weightedRobustnessMean_complement, Fintype.card_fin]
  have havg : ∀ φ,
      weightedAvgExtinctProb (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) φ =
        weightedExtinctProb (BipartiteGraph.ofAdj fun _ _ ↦ True) w (fun _ ↦ τ) φ 0 := fun φ ↦ by
    rw [weightedAvgExtinctProb_def]; simp
  simp_rw [havg, sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2, h3]; ring

private lemma k31_card2_sum (w : Fin 3 → Fin 1 → ℝ) (htot : ∑ a : Fin 3, w a 0 = 3)
    {S : Finset (Fin 3)} (hc : S.card = 2) :
    ∃ a : Fin 3, S = univ.erase a ∧ ∑ x ∈ S, w x 0 = 3 - w a 0 := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (univ \ S).card = 1 by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hc])
  have hS : S = univ.erase a := by
    ext x; have hx : x ∈ univ \ S ↔ x = a := by rw [ha, mem_singleton]
    simp at hx ⊢; tauto
  refine ⟨a, hS, ?_⟩
  have hadd := add_sum_erase univ (fun x ↦ w x 0) (mem_univ a)
  rw [htot] at hadd; rw [hS]; linarith

/-- Non-extremality witness above both specialist and uniform generalist on `K_{3,1}`
(`main.tex:408`): `w = ![7 / 5, 7 / 5, 1 / 5]` at `τ = 17 / 10` gives `Mean = 2 / 3 > 1 / 2`. -/
theorem nonextremal_above_specialist_generalist_witness :
    let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
    let w : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![7 / 5, 7 / 5, 1 / 5] : Fin 3 → ℝ) a
    let w_u : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let w_s : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![3, 0, 0] : Fin 3 → ℝ) a
    let thresh : Fin 1 → ℝ := fun _ ↦ 17 / 10
    totalWeight G w 0 = 3 ∧ totalWeight G w_u 0 = 3 ∧ totalWeight G w_s 0 = 3 ∧
      IsSpecialistAt G w_s thresh 0 ∧ weightedRobustnessMean G w_s thresh = 1 / 2 ∧
      weightedRobustnessMean G w_u thresh = 1 / 2 ∧ weightedRobustnessMean G w thresh = 2 / 3 ∧
      weightedRobustnessMean G w_s thresh < weightedRobustnessMean G w thresh ∧
      weightedRobustnessMean G w_u thresh < weightedRobustnessMean G w thresh := by
  let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
  let w : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![7 / 5, 7 / 5, 1 / 5] : Fin 3 → ℝ) a
  have hsum : ∑ a : Fin 3, w a 0 = 3 := by rw [Fin.sum_univ_three]; norm_num [w]
  have htot : totalWeight G w 0 = 3 := by rw [totalWeight_def, k31_botNeighbor]; exact hsum
  obtain ⟨htot_u, htot_s, hs, hms, hmu⟩ :=
    k31_ref_witness (τ := 17 / 10) (by norm_num) (by norm_num)
  have he1 : weightedExtinctProb G w (fun _ ↦ 17 / 10) 1 0 = 0 := by
    rw [k31_extinctProb_eq w _ 1 ∅ fun S ↦ by
      simp only [card_eq_one, notMem_empty, iff_false]
      rintro ⟨⟨a, rfl⟩, h⟩; fin_cases a <;> norm_num [w] at h]; simp
  have he2 : weightedExtinctProb G w (fun _ ↦ 17 / 10) 2 0 = 1 / 3 := by
    rw [k31_extinctProb_eq w _ 2 {{0, 1}} fun S ↦ by
      simp only [mem_singleton]
      refine ⟨fun ⟨hc, h⟩ ↦ ?_, by rintro rfl; constructor <;> norm_num [w]⟩
      obtain ⟨a, rfl, hsumS⟩ := k31_card2_sum w hsum hc
      rw [hsumS] at h; fin_cases a; · norm_num [w] at h
      · norm_num [w] at h
      · decide]
    norm_num
  have hmw : weightedRobustnessMean G w (fun _ ↦ 17 / 10) = 2 / 3 := by
    rw [k31_robustness_eval w (17 / 10) 0 (1 / 3) (by norm_num) (by rw [hsum]; norm_num) he1 he2]
    norm_num
  exact ⟨htot, htot_u, htot_s, hs, hms, hmu, hmw,
    by rw [hms, hmw]; norm_num, by rw [hmu, hmw]; norm_num⟩

/-- Non-extremality witness below both specialist and uniform generalist on `K_{3,1}`
(`main.tex:408`): `w = ![13 / 10, 13 / 10, 4 / 10]` at `τ = 6 / 5` gives `Mean = 1 / 3 < 1 / 2`. -/
theorem nonextremal_below_specialist_generalist_witness :
    let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
    let w : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![13 / 10, 13 / 10, 4 / 10] : Fin 3 → ℝ) a
    let w_u : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let w_s : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![3, 0, 0] : Fin 3 → ℝ) a
    let thresh : Fin 1 → ℝ := fun _ ↦ 6 / 5
    totalWeight G w 0 = 3 ∧ totalWeight G w_u 0 = 3 ∧ totalWeight G w_s 0 = 3 ∧
      IsSpecialistAt G w_s thresh 0 ∧ weightedRobustnessMean G w_s thresh = 1 / 2 ∧
      weightedRobustnessMean G w_u thresh = 1 / 2 ∧ weightedRobustnessMean G w thresh = 1 / 3 ∧
      weightedRobustnessMean G w thresh < weightedRobustnessMean G w_s thresh ∧
      weightedRobustnessMean G w thresh < weightedRobustnessMean G w_u thresh := by
  let G : BipartiteGraph (Fin 3) (Fin 1) := BipartiteGraph.ofAdj fun _ _ ↦ True
  let w : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![13 / 10, 13 / 10, 4 / 10] : Fin 3 → ℝ) a
  have hsum : ∑ a : Fin 3, w a 0 = 3 := by rw [Fin.sum_univ_three]; norm_num [w]
  have htot : totalWeight G w 0 = 3 := by rw [totalWeight_def, k31_botNeighbor]; exact hsum
  obtain ⟨htot_u, htot_s, hs, hms, hmu⟩ :=
    k31_ref_witness (τ := 6 / 5) (by norm_num) (by norm_num)
  have he1 : weightedExtinctProb G w (fun _ ↦ 6 / 5) 1 0 = 2 / 3 := by
    rw [k31_extinctProb_eq w _ 1 {{0}, {1}} fun S ↦ by
      simp only [mem_insert, mem_singleton]
      refine ⟨fun ⟨hc, h⟩ ↦ ?_, by rintro (rfl | rfl) <;> constructor <;> norm_num [w]⟩
      obtain ⟨a, rfl⟩ := card_eq_one.mp hc
      fin_cases a; · simp
      · simp
      · norm_num [w] at h]
    have hc : ({({0} : Finset (Fin 3)), {1}} : Finset (Finset (Fin 3))).card = 2 := by decide
    rw [hc]; norm_num
  have he2 : weightedExtinctProb G w (fun _ ↦ 6 / 5) 2 0 = 1 := by
    rw [k31_extinctProb_eq w _ 2 (univ.powersetCard 2) fun S ↦ by
      simp only [mem_powersetCard, subset_univ, true_and]
      refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, ?_⟩⟩
      obtain ⟨a, _, hsumS⟩ := k31_card2_sum w hsum hc
      rw [hsumS]; fin_cases a <;> norm_num [w]]
    rw [card_powersetCard, card_univ, Fintype.card_fin]; norm_num
  have hmw : weightedRobustnessMean G w (fun _ ↦ 6 / 5) = 1 / 3 := by
    rw [k31_robustness_eval w (6 / 5) (2 / 3) 1 (by norm_num) (by rw [hsum]; norm_num) he1 he2]
    norm_num
  exact ⟨htot, htot_u, htot_s, hs, hms, hmu, hmw,
    by rw [hmw, hms]; norm_num, by rw [hmw, hmu]; norm_num⟩

end GeneralistAndCrossover

end Papers.arxiv_2306_15428
