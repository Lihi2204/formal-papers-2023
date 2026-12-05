module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2301_02210.Defs

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Synthetic Signed Random Networks

This module formalizes the synthetic signed random network models studied in Section 5 of
Claudia Kann and Michelle Feng, *A Repulsive Bounded-Confidence Model of Opinion Dynamics in
Polarized Communities* (`arXiv:2301.02210v1`):

1. **Signed Erdős–Rényi model**: independent pairs of binomial random graphs
   `(G₁, G₂) ~ G(V, p₁) × G(V, p₂)` via `Papers.arxiv_2301_02210.erSignedPairMeasure`, the
   difference adjacency entry `Papers.arxiv_2301_02210.signedEdgeEntry` (`A₁ - A₂` taking values
   in `{-1, 0, 1}`), its bridge `signedEdgeEntry_eq_ofGraphs_adjEntry` to
   `SignedOpinionNetwork.ofGraphs`, and the exact marginal probabilities of neutral (`0`),
   attractive (`1`), and repulsive (`-1`) edges between any two distinct vertices.
2. **Signed Stochastic Block Model (SBM)**: inhomogeneous random graph edge probabilities
   `Papers.arxiv_2301_02210.sbmEdgeProb` (`p` within communities and `p * ρ` across
   communities), single-layer law `Papers.arxiv_2301_02210.sbmRandomMeasure`, independent
   signed-pair law `Papers.arxiv_2301_02210.sbmSignedPairMeasure`, exact measure-level reduction
   to the Erdős–Rényi model when `ρ = 1`, all six within-group and cross-group signed-edge
   probabilities, and a concrete four-vertex two-community non-vacuity witness distinguishing the
   SBM law from every signed Erdős–Rényi law.

## Main declarations

- `Papers.arxiv_2301_02210.erSignedPairMeasure`,
  `Papers.arxiv_2301_02210.erSignedPairMeasure_def`,
  `Papers.arxiv_2301_02210.instIsProbabilityMeasureErSignedPairMeasure`,
  `Papers.arxiv_2301_02210.signedEdgeEntry`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_def`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_symm`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_self`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_mem`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_eq_zero_iff`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_eq_one_iff`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_eq_neg_one_iff`,
  `Papers.arxiv_2301_02210.signedEdgeEntry_eq_ofGraphs_adjEntry`,
  `Papers.arxiv_2301_02210.erSignedPairMeasure_edge_zero`,
  `Papers.arxiv_2301_02210.erSignedPairMeasure_edge_one`,
  `Papers.arxiv_2301_02210.erSignedPairMeasure_edge_neg_one`,
  `Papers.arxiv_2301_02210.erSignedPairMeasure_edge_prob_sum`,
  `Papers.arxiv_2301_02210.erSignedPairMeasure_edge_rhs_sum`.
- `Papers.arxiv_2301_02210.sbmEdgeProb`,
  `Papers.arxiv_2301_02210.sbmEdgeProb_mk_of_eq`,
  `Papers.arxiv_2301_02210.sbmEdgeProb_mk_of_ne`,
  `Papers.arxiv_2301_02210.sbmEdgeProb_one`,
  `Papers.arxiv_2301_02210.sbmRandomMeasure`,
  `Papers.arxiv_2301_02210.sbmRandomMeasure_def`,
  `Papers.arxiv_2301_02210.instIsProbabilityMeasureSbmRandomMeasure`,
  `Papers.arxiv_2301_02210.sbmRandomMeasure_one`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_def`,
  `Papers.arxiv_2301_02210.instIsProbabilityMeasureSbmSignedPairMeasure`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_one`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_within_edge_zero`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_within_edge_one`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_within_edge_neg_one`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_cross_edge_zero`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_cross_edge_one`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_cross_edge_neg_one`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_edge_prob_sum`,
  `Papers.arxiv_2301_02210.sbmSignedPairMeasure_cross_edge_rhs_sum`,
  `Papers.arxiv_2301_02210.exists_sbmSignedPairMeasure_ne_erSignedPairMeasure`.

## Source correspondence

`ex_article.tex`:
- ,  (lines 470–482): `erSignedPairMeasure`, `signedEdgeEntry`,
  `signedEdgeEntry_eq_ofGraphs_adjEntry`, `erSignedPairMeasure_edge_zero`,
  `erSignedPairMeasure_edge_one`, `erSignedPairMeasure_edge_neg_one`,
  `erSignedPairMeasure_edge_prob_sum`.
- Stochastic Block Models, , and `ρ = 1` reduction (lines 544–613):
  `sbmEdgeProb`, `sbmRandomMeasure`, `sbmSignedPairMeasure`, `sbmRandomMeasure_one`,
  `sbmSignedPairMeasure_one`, and the within-group and cross-group edge probability theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02210

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped Finset

/-! ### 1. Signed Erdős–Rényi random network model -/

section SignedEdges

/-- Signed adjacency entry `(A₁ - A₂)_{i, j} ∈ {-1, 0, 1}` associated to an ordered pair of simple
graphs `G = (G₁, G₂)` on `V`: `+1` when only `G₁` has edge `{i, j}`, `-1` when only `G₂` has edge
`{i, j}`, and `0` when both or neither contain `{i, j}`. -/
noncomputable def signedEdgeEntry {V : Type*} (G : SimpleGraph V × SimpleGraph V)
    (i j : V) : ℤ := by
  classical
  exact (if G.1.Adj i j then 1 else 0) - (if G.2.Adj i j then 1 else 0)

/-- Explicit `if`-difference formula for `signedEdgeEntry` under any decidability instances on
`G.1.Adj` and `G.2.Adj`. -/
theorem signedEdgeEntry_def {V : Type*} (G : SimpleGraph V × SimpleGraph V)
    [DecidableRel G.1.Adj] [DecidableRel G.2.Adj] (i j : V) :
    signedEdgeEntry G i j =
      (if G.1.Adj i j then 1 else 0) - (if G.2.Adj i j then 1 else 0) := by
  unfold signedEdgeEntry
  by_cases h1 : G.1.Adj i j <;> by_cases h2 : G.2.Adj i j <;> simp [h1, h2]

/-- `signedEdgeEntry` is symmetric in its vertex arguments. -/
theorem signedEdgeEntry_symm {V : Type*} (G : SimpleGraph V × SimpleGraph V) (i j : V) :
    signedEdgeEntry G i j = signedEdgeEntry G j i := by
  classical
  simp only [signedEdgeEntry_def, SimpleGraph.adj_comm]

/-- Diagonal entries of `signedEdgeEntry` vanish because simple graphs are loopless. -/
@[simp]
theorem signedEdgeEntry_self {V : Type*} (G : SimpleGraph V × SimpleGraph V) (i : V) :
    signedEdgeEntry G i i = 0 := by
  classical
  simp [signedEdgeEntry_def]

/-- Every `signedEdgeEntry` takes values in `{-1, 0, 1}`. -/
theorem signedEdgeEntry_mem {V : Type*} (G : SimpleGraph V × SimpleGraph V) (i j : V) :
    signedEdgeEntry G i j ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  rw [signedEdgeEntry_def]
  by_cases h1 : G.1.Adj i j <;> by_cases h2 : G.2.Adj i j <;> simp [h1, h2]

/-- `signedEdgeEntry G i j = 0` iff `{i, j}` is either present in both graphs or absent from both
graphs. -/
theorem signedEdgeEntry_eq_zero_iff {V : Type*} {G : SimpleGraph V × SimpleGraph V} {i j : V} :
    signedEdgeEntry G i j = 0 ↔ (G.1.Adj i j ↔ G.2.Adj i j) := by
  classical
  rw [signedEdgeEntry_def]
  by_cases h1 : G.1.Adj i j <;> by_cases h2 : G.2.Adj i j <;> simp [h1, h2]

/-- `signedEdgeEntry G i j = 1` iff `{i, j}` is present in `G.1` and absent from `G.2`. -/
theorem signedEdgeEntry_eq_one_iff {V : Type*} {G : SimpleGraph V × SimpleGraph V} {i j : V} :
    signedEdgeEntry G i j = 1 ↔ G.1.Adj i j ∧ ¬ G.2.Adj i j := by
  classical
  rw [signedEdgeEntry_def]
  by_cases h1 : G.1.Adj i j <;> by_cases h2 : G.2.Adj i j <;> simp [h1, h2]

/-- `signedEdgeEntry G i j = -1` iff `{i, j}` is absent from `G.1` and present in `G.2`. -/
theorem signedEdgeEntry_eq_neg_one_iff {V : Type*} {G : SimpleGraph V × SimpleGraph V} {i j : V} :
    signedEdgeEntry G i j = -1 ↔ ¬ G.1.Adj i j ∧ G.2.Adj i j := by
  classical
  rw [signedEdgeEntry_def]
  by_cases h1 : G.1.Adj i j <;> by_cases h2 : G.2.Adj i j <;> simp [h1, h2]

/-- Off the diagonal (`i ≠ j`), `signedEdgeEntry G i j` agrees with the signed adjacency entry
`(SignedOpinionNetwork.ofGraphs G.1 G.2).adjEntry i j`. -/
theorem signedEdgeEntry_eq_ofGraphs_adjEntry {V : Type*} (G : SimpleGraph V × SimpleGraph V)
    {i j : V} (hij : i ≠ j) :
    signedEdgeEntry G i j = (SignedOpinionNetwork.ofGraphs G.1 G.2).adjEntry i j := by
  classical
  rw [signedEdgeEntry_def, SignedOpinionNetwork.ofGraphs_adjEntry_eq_sub G.1 G.2 hij]

end SignedEdges

section InhomogeneousSignedPairHelpers

private lemma adjSet_eq_edgeSet {V : Type*} (i j : V) :
    {H : SimpleGraph V | H.Adj i j} = {H : SimpleGraph V | s(i, j) ∈ H.edgeSet} := by
  ext H
  simp

private lemma inhomogeneousRandomMeasure_real_adj {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real {H : SimpleGraph V | H.Adj i j} =
      (q s(i, j) : ℝ) := by
  have hnd : ¬ (s(i, j)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hij
  rw [adjSet_eq_edgeSet, SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem q hnd]

private lemma inhomogeneousRandomMeasure_real_not_adj {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real {H : SimpleGraph V | H.Adj i j}ᶜ =
      1 - (q s(i, j) : ℝ) := by
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    inhomogeneousRandomMeasure_real_adj q hij]

private lemma inhomogeneousProd_edge_zero {V : Type*} [Fintype V]
    (q₁ q₂ : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) :
    ((SimpleGraph.inhomogeneousRandomMeasure V q₁).prod
        (SimpleGraph.inhomogeneousRandomMeasure V q₂)).real
        {G | signedEdgeEntry G i j = 0} =
      (1 - (q₁ s(i, j) : ℝ)) * (1 - (q₂ s(i, j) : ℝ)) +
        (q₁ s(i, j) : ℝ) * (q₂ s(i, j) : ℝ) := by
  let E : Set (SimpleGraph V) := {H | H.Adj i j}
  have hset : {G : SimpleGraph V × SimpleGraph V | signedEdgeEntry G i j = 0} =
      (Eᶜ ×ˢ Eᶜ) ∪ (E ×ˢ E) := by
    ext ⟨G₁, G₂⟩
    simp only [Set.mem_ofPred_eq, signedEdgeEntry_eq_zero_iff, Set.mem_union, Set.mem_prod,
      Set.mem_compl_iff, E]
    tauto
  have hdisj : Disjoint (Eᶜ ×ˢ Eᶜ) (E ×ˢ E) :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ h1.1 h2.1
  rw [hset, measureReal_union hdisj (Set.toFinite _).measurableSet,
    measureReal_prod_prod, measureReal_prod_prod,
    inhomogeneousRandomMeasure_real_not_adj q₁ hij,
    inhomogeneousRandomMeasure_real_not_adj q₂ hij,
    inhomogeneousRandomMeasure_real_adj q₁ hij,
    inhomogeneousRandomMeasure_real_adj q₂ hij]

private lemma inhomogeneousProd_edge_one {V : Type*} [Fintype V]
    (q₁ q₂ : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) :
    ((SimpleGraph.inhomogeneousRandomMeasure V q₁).prod
        (SimpleGraph.inhomogeneousRandomMeasure V q₂)).real
        {G | signedEdgeEntry G i j = 1} =
      (q₁ s(i, j) : ℝ) * (1 - (q₂ s(i, j) : ℝ)) := by
  let E : Set (SimpleGraph V) := {H | H.Adj i j}
  have hset : {G : SimpleGraph V × SimpleGraph V | signedEdgeEntry G i j = 1} = E ×ˢ Eᶜ := by
    ext ⟨G₁, G₂⟩
    simp [signedEdgeEntry_eq_one_iff, E]
  rw [hset, measureReal_prod_prod, inhomogeneousRandomMeasure_real_adj q₁ hij,
    inhomogeneousRandomMeasure_real_not_adj q₂ hij]

private lemma inhomogeneousProd_edge_neg_one {V : Type*} [Fintype V]
    (q₁ q₂ : Sym2 V → unitInterval) {i j : V} (hij : i ≠ j) :
    ((SimpleGraph.inhomogeneousRandomMeasure V q₁).prod
        (SimpleGraph.inhomogeneousRandomMeasure V q₂)).real
        {G | signedEdgeEntry G i j = -1} =
      (1 - (q₁ s(i, j) : ℝ)) * (q₂ s(i, j) : ℝ) := by
  let E : Set (SimpleGraph V) := {H | H.Adj i j}
  have hset : {G : SimpleGraph V × SimpleGraph V | signedEdgeEntry G i j = -1} = Eᶜ ×ˢ E := by
    ext ⟨G₁, G₂⟩
    simp [signedEdgeEntry_eq_neg_one_iff, E]
  rw [hset, measureReal_prod_prod, inhomogeneousRandomMeasure_real_not_adj q₁ hij,
    inhomogeneousRandomMeasure_real_adj q₂ hij]

private lemma signedPair_edge_prob_sum {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V × SimpleGraph V)) [IsProbabilityMeasure μ] (i j : V) :
    μ.real {G | signedEdgeEntry G i j = 0} +
      μ.real {G | signedEdgeEntry G i j = 1} +
      μ.real {G | signedEdgeEntry G i j = -1} = 1 := by
  let S₀ : Set (SimpleGraph V × SimpleGraph V) := {G | signedEdgeEntry G i j = 0}
  let S₁ : Set (SimpleGraph V × SimpleGraph V) := {G | signedEdgeEntry G i j = 1}
  let S₂ : Set (SimpleGraph V × SimpleGraph V) := {G | signedEdgeEntry G i j = -1}
  have hd01 : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun G h0 h1 ↦ by
    change signedEdgeEntry G i j = 0 at h0
    change signedEdgeEntry G i j = 1 at h1
    omega
  have hd012 : Disjoint (S₀ ∪ S₁) S₂ := Set.disjoint_left.mpr fun G h01 h2 ↦ by
    change signedEdgeEntry G i j = -1 at h2
    rcases h01 with h0 | h1
    · change signedEdgeEntry G i j = 0 at h0; omega
    · change signedEdgeEntry G i j = 1 at h1; omega
  have huniv : (S₀ ∪ S₁) ∪ S₂ = Set.univ := by
    ext G
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₀, S₁, S₂]
    have hmem := signedEdgeEntry_mem G i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> omega
  change μ.real S₀ + μ.real S₁ + μ.real S₂ = 1
  rw [← measureReal_union hd01 (Set.toFinite S₁).measurableSet,
    ← measureReal_union hd012 (Set.toFinite S₂).measurableSet, huniv, probReal_univ]

end InhomogeneousSignedPairHelpers

section ErdosRenyi

/-- Product probability measure on pairs of simple graphs `(G₁, G₂)` on `V` drawn independently
from `G(V, p₁)` and `G(V, p₂)`, modeling a signed Erdős–Rényi network with difference adjacency
matrix `A₁ - A₂`. -/
noncomputable def erSignedPairMeasure (V : Type*) (p₁ p₂ : unitInterval) :
    Measure (SimpleGraph V × SimpleGraph V) :=
  (SimpleGraph.binomialRandom V p₁).prod (SimpleGraph.binomialRandom V p₂)

/-- Definitional product-measure unfolding of `erSignedPairMeasure`. -/
theorem erSignedPairMeasure_def (V : Type*) (p₁ p₂ : unitInterval) :
    erSignedPairMeasure V p₁ p₂ =
      (SimpleGraph.binomialRandom V p₁).prod (SimpleGraph.binomialRandom V p₂) := by
  unfold erSignedPairMeasure
  rfl

/-- `erSignedPairMeasure V p₁ p₂` is a probability measure on `SimpleGraph V × SimpleGraph V`. -/
instance instIsProbabilityMeasureErSignedPairMeasure (V : Type*) [Countable V]
    (p₁ p₂ : unitInterval) :
    IsProbabilityMeasure (erSignedPairMeasure V p₁ p₂) := by
  rw [erSignedPairMeasure_def]
  infer_instance

/-- Under the signed Erdős–Rényi law `erSignedPairMeasure V p₁ p₂`, any distinct vertices `i ≠ j`
have neutral signed edge entry `0` with probability `(1 - p₁)(1 - p₂) + p₁ p₂`. -/
theorem erSignedPairMeasure_edge_zero {V : Type*} [Finite V] (p₁ p₂ : unitInterval)
    {i j : V} (hij : i ≠ j) :
    (erSignedPairMeasure V p₁ p₂).real {G | signedEdgeEntry G i j = 0} =
      (1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ)) + (p₁ : ℝ) * (p₂ : ℝ) := by
  let inst : Fintype V := Fintype.ofFinite V
  rw [erSignedPairMeasure_def,
    ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p₁,
    ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p₂]
  exact inhomogeneousProd_edge_zero (fun _ ↦ p₁) (fun _ ↦ p₂) hij

/-- Under the signed Erdős–Rényi law `erSignedPairMeasure V p₁ p₂`, any distinct vertices `i ≠ j`
have attractive signed edge entry `+1` with probability `p₁ (1 - p₂)`. -/
theorem erSignedPairMeasure_edge_one {V : Type*} [Finite V] (p₁ p₂ : unitInterval)
    {i j : V} (hij : i ≠ j) :
    (erSignedPairMeasure V p₁ p₂).real {G | signedEdgeEntry G i j = 1} =
      (p₁ : ℝ) * (1 - (p₂ : ℝ)) := by
  let inst : Fintype V := Fintype.ofFinite V
  rw [erSignedPairMeasure_def,
    ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p₁,
    ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p₂]
  exact inhomogeneousProd_edge_one (fun _ ↦ p₁) (fun _ ↦ p₂) hij

/-- Under the signed Erdős–Rényi law `erSignedPairMeasure V p₁ p₂`, any distinct vertices `i ≠ j`
have repulsive signed edge entry `-1` with probability `(1 - p₁) p₂`. -/
theorem erSignedPairMeasure_edge_neg_one {V : Type*} [Finite V] (p₁ p₂ : unitInterval)
    {i j : V} (hij : i ≠ j) :
    (erSignedPairMeasure V p₁ p₂).real {G | signedEdgeEntry G i j = -1} =
      (1 - (p₁ : ℝ)) * (p₂ : ℝ) := by
  let inst : Fintype V := Fintype.ofFinite V
  rw [erSignedPairMeasure_def,
    ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p₁,
    ← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p₂]
  exact inhomogeneousProd_edge_neg_one (fun _ ↦ p₁) (fun _ ↦ p₂) hij

/-- The probabilities of neutral (`0`), attractive (`1`), and repulsive (`-1`) entries at `(i, j)`
under `erSignedPairMeasure V p₁ p₂` sum to `1`. -/
theorem erSignedPairMeasure_edge_prob_sum {V : Type*} [Finite V] (p₁ p₂ : unitInterval)
    (i j : V) :
    (erSignedPairMeasure V p₁ p₂).real {G | signedEdgeEntry G i j = 0} +
      (erSignedPairMeasure V p₁ p₂).real {G | signedEdgeEntry G i j = 1} +
      (erSignedPairMeasure V p₁ p₂).real {G | signedEdgeEntry G i j = -1} = 1 :=
  signedPair_edge_prob_sum (erSignedPairMeasure V p₁ p₂) i j

/-- Algebraic normalization of the three closed-form Erdős–Rényi edge-sign probabilities:
`((1 - p₁)(1 - p₂) + p₁ p₂) + p₁ (1 - p₂) + (1 - p₁) p₂ = 1`. -/
theorem erSignedPairMeasure_edge_rhs_sum (p₁ p₂ : unitInterval) :
    ((1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ)) + (p₁ : ℝ) * (p₂ : ℝ)) +
      (p₁ : ℝ) * (1 - (p₂ : ℝ)) + (1 - (p₁ : ℝ)) * (p₂ : ℝ) = 1 := by
  ring

end ErdosRenyi

/-! ### 2. Signed Stochastic Block Model -/

section StochasticBlockModel

/-- Stochastic Block Model unordered-pair edge probability for community assignment `κ : V → K`,
within-community base probability `p`, and cross-community scaling ratio `ρ`: equal to `p` when
both endpoints share a community (`κ u = κ v`) and `p * ρ` otherwise. -/
noncomputable def sbmEdgeProb {V K : Type*} (κ : V → K) (p ρ : unitInterval)
    (e : Sym2 V) : unitInterval := by
  classical
  exact Sym2.lift ⟨fun u v ↦ if κ u = κ v then p else p * ρ, fun u v ↦ by
    simp only [eq_comm]⟩ e

/-- Within the same community (`κ i = κ j`), `sbmEdgeProb κ p ρ s(i, j)` equals `p`. -/
theorem sbmEdgeProb_mk_of_eq {V K : Type*} (κ : V → K) (p ρ : unitInterval)
    {i j : V} (h : κ i = κ j) :
    sbmEdgeProb κ p ρ s(i, j) = p := by
  classical
  unfold sbmEdgeProb
  simp [h]

/-- Across distinct communities (`κ i ≠ κ j`), `sbmEdgeProb κ p ρ s(i, j)` equals `p * ρ`. -/
theorem sbmEdgeProb_mk_of_ne {V K : Type*} (κ : V → K) (p ρ : unitInterval)
    {i j : V} (h : κ i ≠ κ j) :
    sbmEdgeProb κ p ρ s(i, j) = p * ρ := by
  classical
  unfold sbmEdgeProb
  simp [h]

/-- When `ρ = 1`, `sbmEdgeProb κ p 1` is constantly equal to `p` on all pairs. -/
@[simp]
theorem sbmEdgeProb_one {V K : Type*} (κ : V → K) (p : unitInterval) (e : Sym2 V) :
    sbmEdgeProb κ p 1 e = p := by
  induction e using Sym2.ind with | _ u v =>
  by_cases h : κ u = κ v
  · exact sbmEdgeProb_mk_of_eq κ p 1 h
  · rw [sbmEdgeProb_mk_of_ne κ p 1 h, mul_one]

/-- Single-layer Stochastic Block Model random graph probability measure on `SimpleGraph V` with
community assignment `κ`, within-group probability `p`, and cross-group ratio `ρ`. -/
noncomputable def sbmRandomMeasure {V K : Type*} [Fintype V] (κ : V → K)
    (p ρ : unitInterval) : Measure (SimpleGraph V) :=
  SimpleGraph.inhomogeneousRandomMeasure V (sbmEdgeProb κ p ρ)

/-- Definitional unfolding of `sbmRandomMeasure` in terms of
`SimpleGraph.inhomogeneousRandomMeasure`. -/
theorem sbmRandomMeasure_def {V K : Type*} [Fintype V] (κ : V → K)
    (p ρ : unitInterval) :
    sbmRandomMeasure κ p ρ = SimpleGraph.inhomogeneousRandomMeasure V (sbmEdgeProb κ p ρ) := by
  unfold sbmRandomMeasure
  rfl

/-- `sbmRandomMeasure κ p ρ` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureSbmRandomMeasure {V K : Type*} [Fintype V]
    (κ : V → K) (p ρ : unitInterval) :
    IsProbabilityMeasure (sbmRandomMeasure κ p ρ) := by
  rw [sbmRandomMeasure_def]
  infer_instance

/-- At cross-group ratio `ρ = 1`, `sbmRandomMeasure κ p 1` coincides with the Erdős–Rényi measure
`SimpleGraph.binomialRandom V p`. -/
@[simp]
theorem sbmRandomMeasure_one {V K : Type*} [Fintype V] (κ : V → K) (p : unitInterval) :
    sbmRandomMeasure κ p 1 = SimpleGraph.binomialRandom V p := by
  have hprob : sbmEdgeProb κ p 1 = fun _ ↦ p := funext (sbmEdgeProb_one κ p)
  rw [sbmRandomMeasure_def, hprob,
    SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- Product probability measure on pairs of simple graphs `(G₁, G₂)` drawn independently from
`sbmRandomMeasure κ p₁ ρ` and `sbmRandomMeasure κ p₂ ρ`, modeling a signed Stochastic Block Model
with difference adjacency matrix `A₁ - A₂`. -/
noncomputable def sbmSignedPairMeasure {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) : Measure (SimpleGraph V × SimpleGraph V) :=
  (sbmRandomMeasure κ p₁ ρ).prod (sbmRandomMeasure κ p₂ ρ)

/-- Definitional product-measure unfolding of `sbmSignedPairMeasure`. -/
theorem sbmSignedPairMeasure_def {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) :
    sbmSignedPairMeasure κ p₁ p₂ ρ =
      (sbmRandomMeasure κ p₁ ρ).prod (sbmRandomMeasure κ p₂ ρ) := by
  unfold sbmSignedPairMeasure
  rfl

/-- `sbmSignedPairMeasure κ p₁ p₂ ρ` is a probability measure on `SimpleGraph V × SimpleGraph V`. -/
instance instIsProbabilityMeasureSbmSignedPairMeasure {V K : Type*} [Fintype V]
    (κ : V → K) (p₁ p₂ ρ : unitInterval) :
    IsProbabilityMeasure (sbmSignedPairMeasure κ p₁ p₂ ρ) := by
  rw [sbmSignedPairMeasure_def]
  infer_instance

/-- At cross-group ratio `ρ = 1`, the signed Stochastic Block Model `sbmSignedPairMeasure κ p₁ p₂ 1`
coincides with the signed Erdős–Rényi law `erSignedPairMeasure V p₁ p₂`. -/
@[simp]
theorem sbmSignedPairMeasure_one {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ : unitInterval) :
    sbmSignedPairMeasure κ p₁ p₂ 1 = erSignedPairMeasure V p₁ p₂ := by
  rw [sbmSignedPairMeasure_def, sbmRandomMeasure_one, sbmRandomMeasure_one,
    erSignedPairMeasure_def]

/-- Within-community neutral edge probability under `sbmSignedPairMeasure κ p₁ p₂ ρ`: for distinct
vertices `i ≠ j` with `κ i = κ j`, the entry is `0` with probability `(1 - p₁)(1 - p₂) + p₁ p₂`. -/
theorem sbmSignedPairMeasure_within_edge_zero {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) {i j : V} (hij : i ≠ j) (hκ : κ i = κ j) :
    (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = 0} =
      (1 - (p₁ : ℝ)) * (1 - (p₂ : ℝ)) + (p₁ : ℝ) * (p₂ : ℝ) := by
  rw [sbmSignedPairMeasure_def, sbmRandomMeasure_def, sbmRandomMeasure_def,
    inhomogeneousProd_edge_zero _ _ hij, sbmEdgeProb_mk_of_eq κ p₁ ρ hκ,
    sbmEdgeProb_mk_of_eq κ p₂ ρ hκ]

/-- Within-community attractive edge probability under `sbmSignedPairMeasure κ p₁ p₂ ρ`: for
distinct vertices `i ≠ j` with `κ i = κ j`, the entry is `+1` with probability `p₁ (1 - p₂)`. -/
theorem sbmSignedPairMeasure_within_edge_one {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) {i j : V} (hij : i ≠ j) (hκ : κ i = κ j) :
    (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = 1} =
      (p₁ : ℝ) * (1 - (p₂ : ℝ)) := by
  rw [sbmSignedPairMeasure_def, sbmRandomMeasure_def, sbmRandomMeasure_def,
    inhomogeneousProd_edge_one _ _ hij, sbmEdgeProb_mk_of_eq κ p₁ ρ hκ,
    sbmEdgeProb_mk_of_eq κ p₂ ρ hκ]

/-- Within-community repulsive edge probability under `sbmSignedPairMeasure κ p₁ p₂ ρ`: for
distinct vertices `i ≠ j` with `κ i = κ j`, the entry is `-1` with probability `(1 - p₁) p₂`. -/
theorem sbmSignedPairMeasure_within_edge_neg_one {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) {i j : V} (hij : i ≠ j) (hκ : κ i = κ j) :
    (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = -1} =
      (1 - (p₁ : ℝ)) * (p₂ : ℝ) := by
  rw [sbmSignedPairMeasure_def, sbmRandomMeasure_def, sbmRandomMeasure_def,
    inhomogeneousProd_edge_neg_one _ _ hij, sbmEdgeProb_mk_of_eq κ p₁ ρ hκ,
    sbmEdgeProb_mk_of_eq κ p₂ ρ hκ]

/-- Cross-community neutral edge probability under `sbmSignedPairMeasure κ p₁ p₂ ρ`: for distinct
vertices `i ≠ j` in distinct communities (`κ i ≠ κ j`), the entry is `0` with probability
`(1 - p₁ ρ)(1 - p₂ ρ) + ρ² p₁ p₂`. -/
theorem sbmSignedPairMeasure_cross_edge_zero {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) {i j : V} (hij : i ≠ j) (hκ : κ i ≠ κ j) :
    (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = 0} =
      (1 - (p₁ : ℝ) * (ρ : ℝ)) * (1 - (p₂ : ℝ) * (ρ : ℝ)) +
        (ρ : ℝ) ^ 2 * (p₁ : ℝ) * (p₂ : ℝ) := by
  rw [sbmSignedPairMeasure_def, sbmRandomMeasure_def, sbmRandomMeasure_def,
    inhomogeneousProd_edge_zero _ _ hij, sbmEdgeProb_mk_of_ne κ p₁ ρ hκ,
    sbmEdgeProb_mk_of_ne κ p₂ ρ hκ]
  change (1 - (p₁ : ℝ) * (ρ : ℝ)) * (1 - (p₂ : ℝ) * (ρ : ℝ)) +
      ((p₁ : ℝ) * (ρ : ℝ)) * ((p₂ : ℝ) * (ρ : ℝ)) = _
  ring

/-- Cross-community attractive edge probability under `sbmSignedPairMeasure κ p₁ p₂ ρ`: for
distinct vertices `i ≠ j` in distinct communities (`κ i ≠ κ j`), the entry is `+1` with probability
`p₁ ρ (1 - p₂ ρ)`. -/
theorem sbmSignedPairMeasure_cross_edge_one {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) {i j : V} (hij : i ≠ j) (hκ : κ i ≠ κ j) :
    (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = 1} =
      (p₁ : ℝ) * (ρ : ℝ) * (1 - (p₂ : ℝ) * (ρ : ℝ)) := by
  rw [sbmSignedPairMeasure_def, sbmRandomMeasure_def, sbmRandomMeasure_def,
    inhomogeneousProd_edge_one _ _ hij, sbmEdgeProb_mk_of_ne κ p₁ ρ hκ,
    sbmEdgeProb_mk_of_ne κ p₂ ρ hκ]
  rfl

/-- Cross-community repulsive edge probability under `sbmSignedPairMeasure κ p₁ p₂ ρ`: for
distinct vertices `i ≠ j` in distinct communities (`κ i ≠ κ j`), the entry is `-1` with probability
`(1 - p₁ ρ) p₂ ρ`. -/
theorem sbmSignedPairMeasure_cross_edge_neg_one {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) {i j : V} (hij : i ≠ j) (hκ : κ i ≠ κ j) :
    (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = -1} =
      (1 - (p₁ : ℝ) * (ρ : ℝ)) * (p₂ : ℝ) * (ρ : ℝ) := by
  rw [sbmSignedPairMeasure_def, sbmRandomMeasure_def, sbmRandomMeasure_def,
    inhomogeneousProd_edge_neg_one _ _ hij, sbmEdgeProb_mk_of_ne κ p₁ ρ hκ,
    sbmEdgeProb_mk_of_ne κ p₂ ρ hκ]
  change (1 - (p₁ : ℝ) * (ρ : ℝ)) * ((p₂ : ℝ) * (ρ : ℝ)) = _
  ring

/-- The probabilities of neutral (`0`), attractive (`1`), and repulsive (`-1`) entries at `(i, j)`
under `sbmSignedPairMeasure κ p₁ p₂ ρ` sum to `1` (both within and across communities). -/
theorem sbmSignedPairMeasure_edge_prob_sum {V K : Type*} [Fintype V] (κ : V → K)
    (p₁ p₂ ρ : unitInterval) (i j : V) :
    (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = 0} +
      (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = 1} +
      (sbmSignedPairMeasure κ p₁ p₂ ρ).real {G | signedEdgeEntry G i j = -1} = 1 :=
  signedPair_edge_prob_sum (sbmSignedPairMeasure κ p₁ p₂ ρ) i j

/-- Algebraic normalization of the three closed-form cross-community SBM edge-sign probabilities:
`((1 - p₁ ρ)(1 - p₂ ρ) + ρ² p₁ p₂) + p₁ ρ (1 - p₂ ρ) + (1 - p₁ ρ) p₂ ρ = 1`. -/
theorem sbmSignedPairMeasure_cross_edge_rhs_sum (p₁ p₂ ρ : unitInterval) :
    ((1 - (p₁ : ℝ) * (ρ : ℝ)) * (1 - (p₂ : ℝ) * (ρ : ℝ)) +
        (ρ : ℝ) ^ 2 * (p₁ : ℝ) * (p₂ : ℝ)) +
      (p₁ : ℝ) * (ρ : ℝ) * (1 - (p₂ : ℝ) * (ρ : ℝ)) +
      (1 - (p₁ : ℝ) * (ρ : ℝ)) * (p₂ : ℝ) * (ρ : ℝ) = 1 := by
  ring

/-- Non-vacuity witness on `V = Fin 4` partitioned into `K = Fin 2` (`p₁ = 1/2`, `p₂ = 0`,
`ρ = 1/2`): the signed Stochastic Block Model law is distinct from every signed Erdős–Rényi law
`erSignedPairMeasure (Fin 4) q₁ q₂` (in particular for `q₁ = p₁, q₂ = p₂`). -/
theorem exists_sbmSignedPairMeasure_ne_erSignedPairMeasure :
    ∃ (κ : Fin 4 → Fin 2) (p₁ p₂ ρ : unitInterval),
      ∀ q₁ q₂ : unitInterval,
        sbmSignedPairMeasure κ p₁ p₂ ρ ≠ erSignedPairMeasure (Fin 4) q₁ q₂ := by
  let κ : Fin 4 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨κ, half, 0, half, fun q₁ q₂ hEq ↦ ?_⟩
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have hκ01 : κ 0 = κ 1 := by decide
  have hκ02 : κ 0 ≠ κ 2 := by decide
  have hm1 := congrArg (fun μ : Measure (SimpleGraph (Fin 4) × SimpleGraph (Fin 4)) ↦
    μ.real {G | signedEdgeEntry G 0 1 = 1}) hEq
  have hm2 := congrArg (fun μ : Measure (SimpleGraph (Fin 4) × SimpleGraph (Fin 4)) ↦
    μ.real {G | signedEdgeEntry G 0 2 = 1}) hEq
  rw [sbmSignedPairMeasure_within_edge_one κ half 0 half h01 hκ01,
    erSignedPairMeasure_edge_one q₁ q₂ h01] at hm1
  rw [sbmSignedPairMeasure_cross_edge_one κ half 0 half h02 hκ02,
    erSignedPairMeasure_edge_one q₁ q₂ h02] at hm2
  have hdiff : ((half : ℝ) * (1 - (0 : unitInterval))) =
      (half : ℝ) * (half : ℝ) * (1 - (0 : unitInterval) * (half : ℝ)) :=
    hm1.trans hm2.symm
  norm_num [half] at hdiff

end StochasticBlockModel

end Papers.arxiv_2301_02210
