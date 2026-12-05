module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Justo Puerto, Antonio M.
   Rodríguez-Chía, Francisco Temprano, "A Mathematical Programming approach to Overlapping
   community detection by cluster's Shapley value", arXiv:2301.10580,
   https://arxiv.org/abs/2301.10580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Interval.Finset.Nat
public import PaperLib.Optimization.GameTheory.Cooperative
public import PaperLib.Probability.ConfigurationModel.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Core Definitions for Overlapping Community Detection via Cluster Shapley Value

This module defines the cooperative game, topological edge weights, modularity weights,
configuration-model probability formulas, and random-graph weight expectations used throughout
the formalization of Benati, Puerto, Rodríguez-Chía, and Temprano (`arXiv:2301.10580`).

## Main declarations

- `Papers.arxiv_2301_10580.wgcCharFun`, `Papers.arxiv_2301_10580.wgcGame`,
  `Papers.arxiv_2301_10580.wgcGameRestrict`, `Papers.arxiv_2301_10580.wgcShapleyPayoff`:
  the Weighted Graph Community (WGC) cooperative game and its closed-form Shapley payoff.
- `Papers.arxiv_2301_10580.IsStableCoalition`,
  `Papers.arxiv_2301_10580.IsStrictlyStableCoalition`:
  coalition stability and stricter internal stability.
- `Papers.arxiv_2301_10580.partitionRatio`, `Papers.arxiv_2301_10580.commonNeighborCount`,
  `Papers.arxiv_2301_10580.neighborhoodRatio`, `Papers.arxiv_2301_10580.jkWeight`:
  the Jonnalagadda--Kuppusamy topological similarity weights.
- `Papers.arxiv_2301_10580.newmanModularity`, `Papers.arxiv_2301_10580.newmanModularityWeight`,
  `Papers.arxiv_2301_10580.exactModularityWeight`:
  unweighted modularity, approximate modularity weights, and exact configuration-model modularity
  weights.
- `Papers.arxiv_2301_10580.pAdjacency`, `Papers.arxiv_2301_10580.pCommonNeighbour`,
  `Papers.arxiv_2301_10580.pTriangle`, `Papers.arxiv_2301_10580.configJKWeight`,
  `Papers.arxiv_2301_10580.expectedConfigWeight`:
  exact configuration-model probabilities and expected weights.

## Source correspondence

Corresponds to Section 2 (`templateArxiv.tex`, Equations (1)–(4), (20)–(24), and (35)) of
`arXiv:2301.10580`.
-/

namespace Papers.arxiv_2301_10580

open scoped BigOperators
open ProbabilityTheory.ConfigurationModel

public section

noncomputable section

/-! ### Weighted Graph Community (WGC) Cooperative Game -/

/-- Characteristic function `\varphi(S) = \frac{1}{2} \sum_{i \in S} \sum_{j \in S \setminus \{i\}}
W_{ij}` of the Weighted Graph Community (WGC) cooperative game. For symmetric weights on a linearly
ordered vertex set, this coincides with `\sum_{i, j \in S,\, i < j} W_{ij}`. -/
def wgcCharFun {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S.erase i, W i j

theorem wgcCharFun_def {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V) :
    wgcCharFun W S = (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S.erase i, W i j := by
  rfl

@[simp]
theorem wgcCharFun_empty {V : Type*} [DecidableEq V] (W : V → V → ℝ) :
    wgcCharFun W ∅ = 0 := by
  simp [wgcCharFun]

/-- The Weighted Graph Community (WGC) game packaged as a canonical `GameTheory.CooperativeGame`. -/
def wgcGame {V : Type*} [DecidableEq V] (W : V → V → ℝ) : GameTheory.CooperativeGame V where
  val := wgcCharFun W
  val_empty := wgcCharFun_empty W

@[simp]
theorem wgcGame_apply {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V) :
    wgcGame W S = wgcCharFun W S := by
  rfl

/-- Restriction of the WGC characteristic function to subsets of a fixed coalition `S`. -/
def wgcGameRestrict {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V)
    (T : Finset S) : ℝ :=
  wgcCharFun W (T.map (Function.Embedding.subtype fun v ↦ v ∈ S))

theorem wgcGameRestrict_def {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V)
    (T : Finset S) :
    wgcGameRestrict W S T = wgcCharFun W (T.map (Function.Embedding.subtype fun v ↦ v ∈ S)) := by
  rfl

@[simp]
theorem wgcGameRestrict_empty {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V) :
    wgcGameRestrict W S ∅ = 0 := by
  simp [wgcGameRestrict]

/-- Closed-form Shapley payoff `\varphi_i(S) = \frac{1}{2} \sum_{j \in S \setminus \{i\}} W_{ij}`
of player `i` in coalition `S`. -/
def wgcShapleyPayoff {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V) (i : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ S.erase i, W i j

theorem wgcShapleyPayoff_def {V : Type*} [DecidableEq V] (W : V → V → ℝ) (S : Finset V) (i : V) :
    wgcShapleyPayoff W S i = (1 / 2 : ℝ) * ∑ j ∈ S.erase i, W i j := by
  rfl

@[simp]
theorem wgcShapleyPayoff_empty {V : Type*} [DecidableEq V] (W : V → V → ℝ) (i : V) :
    wgcShapleyPayoff W ∅ i = 0 := by
  simp [wgcShapleyPayoff]

/-- A coalition `S` is stable (internal stability against the complementary coalition) if every
member `i ∈ S` obtains at least as much Shapley payoff in `S` as by swinging to
`(V \ S) ∪ {i}`. -/
def IsStableCoalition {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (S : Finset V) : Prop :=
  ∀ i ∈ S, wgcShapleyPayoff W (insert i (Finset.univ \ S)) i ≤ wgcShapleyPayoff W S i

theorem isStableCoalition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {S : Finset V} :
    IsStableCoalition W S ↔
      ∀ i ∈ S, wgcShapleyPayoff W (insert i (Finset.univ \ S)) i ≤ wgcShapleyPayoff W S i := by
  rfl

/-- Stricter internal stability: no member `i ∈ S` gains by swinging from `S` to `S' ∪ {i}` for any
subset `S' ⊆ V \ S`. -/
def IsStrictlyStableCoalition {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ S' : Finset V, S' ⊆ Finset.univ \ S →
    wgcShapleyPayoff W (insert i S') i ≤ wgcShapleyPayoff W S i

theorem isStrictlyStableCoalition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {S : Finset V} :
    IsStrictlyStableCoalition W S ↔
      ∀ i ∈ S, ∀ S' : Finset V, S' ⊆ Finset.univ \ S →
        wgcShapleyPayoff W (insert i S') i ≤ wgcShapleyPayoff W S i := by
  rfl

/-! ### Jonnalagadda--Kuppusamy Topological Weights and Modularity -/

/-- Partition ratio `P_{ij} = k_i^{-1} + k_j^{-1}` determined by vertex degrees `k_i, k_j`. -/
def partitionRatio (ki kj : ℕ) : ℝ :=
  (ki : ℝ)⁻¹ + (kj : ℝ)⁻¹

theorem partitionRatio_def (ki kj : ℕ) :
    partitionRatio ki kj = (ki : ℝ)⁻¹ + (kj : ℝ)⁻¹ := by
  rfl

theorem partitionRatio_comm (ki kj : ℕ) :
    partitionRatio ki kj = partitionRatio kj ki := by
  simp only [partitionRatio, add_comm]

theorem partitionRatio_nonneg (ki kj : ℕ) : 0 ≤ partitionRatio ki kj := by
  unfold partitionRatio
  positivity

/-- Number of common neighbors of vertices `i` and `j` in a simple graph `G`. -/
def commonNeighborCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℕ :=
  (G.neighborFinset i ∩ G.neighborFinset j).card

theorem commonNeighborCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    commonNeighborCount G i j = (G.neighborFinset i ∩ G.neighborFinset j).card := by
  rfl

theorem commonNeighborCount_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    commonNeighborCount G i j = commonNeighborCount G j i := by
  simp only [commonNeighborCount, Finset.inter_comm]

/-- Neighbourhood ratio `CN_{ij} = (|\mathrm{common\ neighbors}(i, j)| + 1) P_{ij}`. -/
def neighborhoodRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  ((commonNeighborCount G i j : ℝ) + 1) * partitionRatio (G.degree i) (G.degree j)

theorem neighborhoodRatio_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    neighborhoodRatio G i j =
      ((commonNeighborCount G i j : ℝ) + 1) * partitionRatio (G.degree i) (G.degree j) := by
  rfl

theorem neighborhoodRatio_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    neighborhoodRatio G i j = neighborhoodRatio G j i := by
  simp only [neighborhoodRatio, commonNeighborCount_comm, partitionRatio_comm]

/-- Jonnalagadda--Kuppusamy topological similarity weight `W_{ij}` for a simple graph `G`
(equation `(4)` of the source paper, extended by `0` on the diagonal `i = j`). -/
def jkWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  if i = j then 0
  else if 1 ≤ G.degree i ∧ 1 ≤ G.degree j ∧ ¬ G.Adj i j then
    (neighborhoodRatio G i j - partitionRatio (G.degree i) (G.degree j)) / 4
  else if (G.degree i = 1 ∨ G.degree j = 1) ∧ G.Adj i j then
    partitionRatio (G.degree i) (G.degree j)
  else if 1 < G.degree i ∧ 1 < G.degree j ∧ G.Adj i j then
    2 * neighborhoodRatio G i j + partitionRatio (G.degree i) (G.degree j)
  else 0

theorem jkWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    jkWeight G i j =
      if i = j then 0
      else if 1 ≤ G.degree i ∧ 1 ≤ G.degree j ∧ ¬ G.Adj i j then
        (neighborhoodRatio G i j - partitionRatio (G.degree i) (G.degree j)) / 4
      else if (G.degree i = 1 ∨ G.degree j = 1) ∧ G.Adj i j then
        partitionRatio (G.degree i) (G.degree j)
      else if 1 < G.degree i ∧ 1 < G.degree j ∧ G.Adj i j then
        2 * neighborhoodRatio G i j + partitionRatio (G.degree i) (G.degree j)
      else 0 := by
  rfl

@[simp]
theorem jkWeight_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    jkWeight G i i = 0 := by
  simp [jkWeight]

/-- Unweighted Newman--Girvan modularity `m(\Pi)` with respect to a same-community indicator
`sameComm`. -/
def newmanModularity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sameComm : V → V → Bool) : ℝ :=
  (1 / (2 * (G.edgeFinset.card : ℝ))) *
    ∑ i : V, ∑ j : V,
      ((if G.Adj i j then (1 : ℝ) else 0) -
        (G.degree i : ℝ) * (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
      (if sameComm i j then (1 : ℝ) else 0)

theorem newmanModularity_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sameComm : V → V → Bool) :
    newmanModularity G sameComm =
      (1 / (2 * (G.edgeFinset.card : ℝ))) *
        ∑ i : V, ∑ j : V,
          ((if G.Adj i j then (1 : ℝ) else 0) -
            (G.degree i : ℝ) * (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
          (if sameComm i j then (1 : ℝ) else 0) := by
  rfl

/-- Total incident weight `W_i = \sum_j W_{ij}` of vertex `i`. -/
def vertexWeightSum {V : Type*} [Fintype V] (W : V → V → ℝ) (i : V) : ℝ :=
  ∑ j : V, W i j

theorem vertexWeightSum_def {V : Type*} [Fintype V] (W : V → V → ℝ) (i : V) :
    vertexWeightSum W i = ∑ j : V, W i j := by
  rfl

/-- Half total weight `W = \frac{1}{2} \sum_{i, j} W_{ij}` of a symmetric weight matrix, so that
`2 W = \sum_{i, j} W_{ij}`. -/
def totalHalfWeight {V : Type*} [Fintype V] (W : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W i j

theorem totalHalfWeight_def {V : Type*} [Fintype V] (W : V → V → ℝ) :
    totalHalfWeight W = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W i j := by
  rfl

/-- Approximate Newman weighted modularity matrix `W'_{ij} = W_{ij} - W_i W_j / (2 W)`. -/
def newmanModularityWeight {V : Type*} [Fintype V] (W : V → V → ℝ) (i j : V) : ℝ :=
  W i j - vertexWeightSum W i * vertexWeightSum W j / (2 * totalHalfWeight W)

theorem newmanModularityWeight_def {V : Type*} [Fintype V] (W : V → V → ℝ) (i j : V) :
    newmanModularityWeight W i j =
      W i j - vertexWeightSum W i * vertexWeightSum W j / (2 * totalHalfWeight W) := by
  rfl

/-! ### Configuration Model Probabilities and Expected Weights -/

/-- Falling odd-number denominator `\prod_{p=1}^{t} (2m + 1 - 2p)` in the configuration model
matching probability formulas. -/
def stubPairDenom (m t : ℕ) : ℝ :=
  ∏ p ∈ Finset.Icc 1 t, (2 * (m : ℝ) + 1 - 2 * (p : ℝ))

theorem stubPairDenom_def (m t : ℕ) :
    stubPairDenom m t = ∏ p ∈ Finset.Icc 1 t, (2 * (m : ℝ) + 1 - 2 * (p : ℝ)) := by
  rfl

@[simp]
theorem stubPairDenom_zero (m : ℕ) : stubPairDenom m 0 = 1 := by
  simp [stubPairDenom]

/-- Individual inclusion-exclusion term `\binom{a}{t} \binom{b}{t} t! / \prod_{p=1}^{t}(2m+1-2p)`
for `t` matched stub pairs between two stub sets of sizes `a` and `b`. -/
def matchingTerm (a b m t : ℕ) : ℝ :=
  ((a.choose t : ℝ) * (b.choose t : ℝ) * (t.factorial : ℝ)) / stubPairDenom m t

theorem matchingTerm_def (a b m t : ℕ) :
    matchingTerm a b m t =
      ((a.choose t : ℝ) * (b.choose t : ℝ) * (t.factorial : ℝ)) / stubPairDenom m t := by
  rfl

/-- Closed-form adjacency probability `P_{\mathrm{adjacency}}(k_i, k_j, m)` in the configuration
model (Proposition 1, first identity). -/
def pAdjacency (ki kj m : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (min ki kj), (-1 : ℝ) ^ (t + 1) * matchingTerm ki kj m t

theorem pAdjacency_def (ki kj m : ℕ) :
    pAdjacency ki kj m =
      ∑ t ∈ Finset.Icc 1 (min ki kj), (-1 : ℝ) ^ (t + 1) * matchingTerm ki kj m t := by
  rfl

@[simp]
theorem pAdjacency_zero_left (kj m : ℕ) : pAdjacency 0 kj m = 0 := by
  simp [pAdjacency]

@[simp]
theorem pAdjacency_zero_right (ki m : ℕ) : pAdjacency ki 0 m = 0 := by
  simp [pAdjacency]

/-- Closed-form common-neighbor probability `P_{\mathrm{common\ neighbour}}(k_i, k_j, k_r, m)` in
the configuration model (Proposition 1, second identity). -/
def pCommonNeighbour (ki kj kr m : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (min kj (kr - 1)),
    (-1 : ℝ) ^ (t + 1) * pAdjacency ki (kr - t) (m - t) * matchingTerm kr kj m t

theorem pCommonNeighbour_def (ki kj kr m : ℕ) :
    pCommonNeighbour ki kj kr m =
      ∑ t ∈ Finset.Icc 1 (min kj (kr - 1)),
        (-1 : ℝ) ^ (t + 1) * pAdjacency ki (kr - t) (m - t) * matchingTerm kr kj m t := by
  rfl

@[simp]
theorem pCommonNeighbour_zero_left (kj kr m : ℕ) : pCommonNeighbour 0 kj kr m = 0 := by
  simp [pCommonNeighbour]

@[simp]
theorem pCommonNeighbour_zero_mid (ki kr m : ℕ) : pCommonNeighbour ki 0 kr m = 0 := by
  simp [pCommonNeighbour]

@[simp]
theorem pCommonNeighbour_zero_right (ki kj m : ℕ) : pCommonNeighbour ki kj 0 m = 0 := by
  simp [pCommonNeighbour]

@[simp]
theorem pCommonNeighbour_one_right (ki kj m : ℕ) : pCommonNeighbour ki kj 1 m = 0 := by
  simp [pCommonNeighbour]

/-- Closed-form triangle probability `P_{\mathrm{triangle}}(k_i, k_j, k_r, m)` in the configuration
model (Proposition 1, third identity). -/
def pTriangle (ki kj kr m : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (min (ki - 1) (kj - 1)),
    (-1 : ℝ) ^ (t + 1) * pCommonNeighbour (ki - t) (kj - t) kr (m - t) * matchingTerm ki kj m t

theorem pTriangle_def (ki kj kr m : ℕ) :
    pTriangle ki kj kr m =
      ∑ t ∈ Finset.Icc 1 (min (ki - 1) (kj - 1)),
        (-1 : ℝ) ^ (t + 1) * pCommonNeighbour (ki - t) (kj - t) kr (m - t) *
          matchingTerm ki kj m t := by
  rfl

@[simp]
theorem pTriangle_le_one_left {ki : ℕ} (h : ki ≤ 1) (kj kr m : ℕ) :
    pTriangle ki kj kr m = 0 := by
  have h0 : ki - 1 = 0 := Nat.sub_eq_zero_of_le h
  simp [pTriangle, h0]

@[simp]
theorem pTriangle_le_one_mid {kj : ℕ} (h : kj ≤ 1) (ki kr m : ℕ) :
    pTriangle ki kj kr m = 0 := by
  have h0 : kj - 1 = 0 := Nat.sub_eq_zero_of_le h
  simp [pTriangle, h0]

/-- Uniform expectation of a real-valued random variable over the finite configuration model
`Configuration k`. -/
def configExpectation {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ)
    (f : Configuration k → ℝ) : ℝ :=
  (∑ C : Configuration k, f C) / (Fintype.card (Configuration k) : ℝ)

theorem configExpectation_def {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ)
    (f : Configuration k → ℝ) :
    configExpectation k f =
      (∑ C : Configuration k, f C) / (Fintype.card (Configuration k) : ℝ) := by
  rfl

/-- Indicator random variable `X_{l_1 l_2}` that stubs `l₁` and `l₂` are paired in configuration
`C`. -/
def stubIndicator {V : Type*} [DecidableEq V] {k : V → ℕ}
    (l₁ l₂ : Stub k) (C : Configuration k) : ℝ :=
  if C l₁ = l₂ then 1 else 0

theorem stubIndicator_def {V : Type*} [DecidableEq V] {k : V → ℕ}
    (l₁ l₂ : Stub k) (C : Configuration k) :
    stubIndicator l₁ l₂ C = if C l₁ = l₂ then 1 else 0 := by
  rfl

/-- Indicator random variable `Y_{ij}` that nodes `i` and `j` are connected in the random
configuration graph `C.toSimpleGraph`. -/
def adjIndicator {V : Type*} [DecidableEq V] {k : V → ℕ}
    (i j : V) (C : Configuration k) : ℝ :=
  if (C.toSimpleGraph).Adj i j then 1 else 0

theorem adjIndicator_def {V : Type*} [DecidableEq V] {k : V → ℕ}
    (i j : V) (C : Configuration k) :
    adjIndicator i j C = if (C.toSimpleGraph).Adj i j then 1 else 0 := by
  rfl

/-- Random Jonnalagadda--Kuppusamy weight `W_{ij}(C)` of nodes `i` and `j` in a configuration `C`
with fixed stub degrees `k`. -/
def configJKWeight {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) (i j : V)
    (C : Configuration k) : ℝ :=
  let pij := partitionRatio (k i) (k j)
  let c := ∑ r ∈ (Finset.univ.erase i).erase j, adjIndicator i r C * adjIndicator j r C
  let cn := (c + 1) * pij
  if i = j then 0
  else if 1 ≤ k i ∧ 1 ≤ k j ∧ ¬ (C.toSimpleGraph).Adj i j then
    (cn - pij) / 4
  else if (k i = 1 ∨ k j = 1) ∧ (C.toSimpleGraph).Adj i j then
    pij
  else if 1 < k i ∧ 1 < k j ∧ (C.toSimpleGraph).Adj i j then
    2 * cn + pij
  else 0

theorem configJKWeight_def {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) (i j : V)
    (C : Configuration k) :
    configJKWeight k i j C =
      let pij := partitionRatio (k i) (k j)
      let c := ∑ r ∈ (Finset.univ.erase i).erase j, adjIndicator i r C * adjIndicator j r C
      let cn := (c + 1) * pij
      if i = j then 0
      else if 1 ≤ k i ∧ 1 ≤ k j ∧ ¬ (C.toSimpleGraph).Adj i j then
        (cn - pij) / 4
      else if (k i = 1 ∨ k j = 1) ∧ (C.toSimpleGraph).Adj i j then
        pij
      else if 1 < k i ∧ 1 < k j ∧ (C.toSimpleGraph).Adj i j then
        2 * cn + pij
      else 0 := by
  rfl

@[simp]
theorem configJKWeight_self {V : Type*} [Fintype V] [DecidableEq V] (k : V → ℕ) (i : V)
    (C : Configuration k) :
    configJKWeight k i i C = 0 := by
  simp [configJKWeight]

/-- Expected Jonnalagadda--Kuppusamy weight `E[W_{ij}]` under the configuration model with stub
degree sequence `k`. -/
def expectedConfigWeight {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (i j : V) : ℝ :=
  configExpectation k (configJKWeight k i j)

theorem expectedConfigWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → ℕ) (i j : V) :
    expectedConfigWeight k i j = configExpectation k (configJKWeight k i j) := by
  rfl

/-- Exact configuration-model modularity weights `W^*_{ij} = W_{ij} - E[W_{ij}]`
(equation `\label{w_star}`). -/
def exactModularityWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  jkWeight G i j - expectedConfigWeight (fun v ↦ G.degree v) i j

theorem exactModularityWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    exactModularityWeight G i j =
      jkWeight G i j - expectedConfigWeight (fun v ↦ G.degree v) i j := by
  rfl

end

end

end Papers.arxiv_2301_10580
