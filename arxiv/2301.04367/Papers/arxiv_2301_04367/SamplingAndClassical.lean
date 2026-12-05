module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "An MCMC sampling of
   densest $k$-sub-graphs of regular graphs with connected complement graph", arXiv:2301.04367,
   https://arxiv.org/abs/2301.04367. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2301_04367.ExclusionProcess
public import Papers.arxiv_2301_04367.TokenGraph

import Mathlib.Data.Finset.SymmDiff

/-!
# Token-Graph Markov Bridges, Complement MCMC Sampling, and Classical Exclusion Process

Formalizes under standard Lean axioms the token-graph representation of the looped generalized
exclusion process, complement-graph densest $k$-subgraph monotonicity, local post-burn-in MCMC
sampling dynamics, and the classical exclusion process comparison from Jens Walter Fischer,
*An MCMC sampling of densest $k$-sub-graphs of regular graphs with connected complement graph*
(`arXiv:2301.04367v1`).

## Main declarations

* `Papers.arxiv_2301_04367.card_loopedBipartiteEdges_eq_degree_tokenGraph_add`,
  `tokenChainMatrix_eq_tokenGraph_piecewise`,
  `sum_denom_tokenStationaryDist_eq_two_mul_edges_add`,
  `tokenStationaryDist_eq_degree_div_edges`,
  `tokenChain_ergodic_reversible_stationary_eq_degree_div_edges`: explicit formulas for the looped
  bipartite environment size, Markov transition kernel, normalizing denominator, and stationary
  distribution directly in terms of `tokenGraph L k`.
* `Papers.arxiv_2301_04367.tokenStationaryDist_compl_le_iff_subgraphDensity_le`,
  `tokenStationaryDist_compl_lt_iff_subgraphDensity_lt`,
  `forall_tokenStationaryDist_compl_le_iff_isDensestKSubgraph`,
  `forall_tokenStationaryDist_compl_le_iff_isLeastDenseKSubgraph_compl`, `mcmcStepUpdate`,
  `mcmcSampleMultiset`, `mcmcEmpiricalLaw`, `tendsto_mcmcEmpiricalLaw_compl`: complement
  stationary-weight monotonicity, densest $k$-subgraph maximizers, local degree bounds, and
  post-burn-in MCMC empirical convergence.
* `Papers.arxiv_2301_04367.classicalDirectedEdges`, `classicalTokenMatrix`, `uniformTokenDist`,
  `eq_uniformTokenDist_of_isStationaryMeasure_classicalTokenMatrix`: classical exclusion process of
  constant environment size $\bar{d} k$ and unique uniform stationary law.

## Source correspondence

* Section 1 (`montecarlo_PIDS.tex`): strict density ordering of the complement stationary law
  (`tokenStationaryDist_compl_lt_iff_subgraphDensity_lt`).
* Sections 2, 3, and 5.1 (`montecarlo_AAG.tex`, `montecarlo_RES.tex`, `montecarlo_Proofs.tex`):
  looped bipartite cardinality $|\Sigma'_{k,t}| = \mathrm{deg}_k(\mathfrak{v}) + k$
  (`card_loopedBipartiteEdges_eq_degree_tokenGraph_add`), Proposition
  `\label{prop:exclusion_process_with_loops}` (`tokenChainMatrix_eq_tokenGraph_piecewise`), and
  Theorem `\label{thm:stat_dist_S_BE}` (`sum_denom_tokenStationaryDist_eq_two_mul_edges_add`,
  `tokenStationaryDist_eq_degree_div_edges`,
  `tokenChain_ergodic_reversible_stationary_eq_degree_div_edges`).
* Section 4 (`montecarlo_ALG.tex`): cut-degree and complement-edge identities
  (`sum_degree_eq_card_interedges_add_two_mul_card_induce_edges`,
  `card_interedges_add_two_mul_card_induce_edges`, `card_induce_edges_add_compl`,
  `card_interedges_compl_add_two_mul_card_induce_edges`), complement monotonicity and densest
  $k$-subgraph characterization (`tokenStationaryDist_le_iff_induce_edges_ge`,
  `tokenStationaryDist_le_iff_subgraphDensity_ge`,
  `forall_tokenStationaryDist_le_iff_isLeastDenseKSubgraph`,
  `tokenStationaryDist_compl_le_iff_induce_edges_le`,
  `tokenStationaryDist_compl_lt_iff_induce_edges_lt`,
  `tokenStationaryDist_compl_le_iff_subgraphDensity_le`,
  `forall_tokenStationaryDist_compl_le_iff_max_induce_edges`,
  `forall_tokenStationaryDist_compl_le_iff_max_density_ratio`,
  `forall_tokenStationaryDist_compl_le_iff_isDensestKSubgraph`,
  `forall_tokenStationaryDist_compl_le_iff_isLeastDenseKSubgraph_compl`), local environment bounds
  (`card_interedges_le_mul_of_isRegularOfDegree`,
  `card_loopedBipartiteEdges_le_of_isRegularOfDegree`), and Algorithm
  `\label{alg:local_algo_S_k_MC}` (`mcmcStepUpdate`, `mcmcStepLaw_eq_tokenChainMatrix`,
  `mcmcSampleMultiset`, `mcmcEmpiricalLaw`, `isProbDist_mcmcEmpiricalLaw`,
  `tvDistVec_mcmcEmpiricalLaw_le_maxTvDist`, `tendsto_mcmcEmpiricalLaw_compl`,
  `tendsto_mcmcEmpiricalLaw_compl_subgraphDensity`).
* Appendix A (`montecarlo_appendix.tex`, Figure 2 `\label{fig:bipartite_graph_interpretation_DSC}`):
  `classicalDirectedEdges`, `card_classicalDirectedEdges_of_isRegularOfDegree`,
  `card_classicalDirectedEdges_figOneConfig`, `exchangeUpdate`, `classicalTokenMatrix`,
  `classicalTokenMatrix_eq_piecewise_of_isRegularOfDegree`,
  `classicalTokenMatrix_eq_tokenGraph_piecewise_of_isRegularOfDegree`,
  `isSymm_classicalTokenMatrix`, `isStochasticMatrix_classicalTokenMatrix`,
  `col_sum_classicalTokenMatrix`, `uniformTokenDist`, `isProbDist_uniformTokenDist`,
  `isReversibleMeasure_classicalTokenMatrix`, `isStationaryMeasure_classicalTokenMatrix`,
  `eq_uniformTokenDist_of_isStationaryMeasure_classicalTokenMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2301_04367

/-! ### 1. Token-graph representation of the looped exclusion process -/

/-- For any finite simple graph `L` and $k$-element vertex subset `s`, the looped bipartite edge
set `loopedBipartiteEdges L s.1` has cardinality `(tokenGraph L k).degree s + k`. -/
theorem card_loopedBipartiteEdges_eq_degree_tokenGraph_add
    {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
    {k : ℕ} (s : tokenVerts V k) :
    (loopedBipartiteEdges L s.1).card = (tokenGraph L k).degree s + k := by
  rw [card_loopedBipartiteEdges, degree_tokenGraph_eq_card_interedges, s.2]

/-- Explicit three-branch transition probability formula for `tokenChainMatrix L k` on
`tokenGraph L k` when $1 \le k$: self-loop weight $k / (\mathrm{deg}_k(s) + k)$, adjacent weight
$1 / (\mathrm{deg}_k(s) + k)$, and $0$ otherwise. -/
theorem tokenChainMatrix_eq_tokenGraph_piecewise {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) (s t : tokenVerts V k) :
    tokenChainMatrix L k s t =
      if s = t then (k : ℝ) / (((tokenGraph L k).degree s : ℝ) + k)
      else if (tokenGraph L k).Adj s t then 1 / (((tokenGraph L k).degree s : ℝ) + k)
      else 0 := by
  rw [degree_tokenGraph_eq_card_interedges]
  rcases eq_or_ne s t with rfl | hne
  · simp [tokenChainMatrix_self L hk s]
  · simp only [hne, ↓reduceIte]
    by_cases hadj : (tokenGraph L k).Adj s t
    · simp only [hadj, ↓reduceIte]
      exact tokenChainMatrix_of_adj_symmDiff L ((tokenGraph_adj L s t).mp hadj)
    · simp only [hadj, ↓reduceIte]
      exact tokenChainMatrix_of_not_adj_of_ne L hne (mt (tokenGraph_adj L s t).mpr hadj)

/-- The normalizing denominator $\sum_{t \in \mathfrak{V}_k} (|E_{t, t^c}| + k)$ of
`tokenStationaryDist L k` equals $2 |\mathfrak{E}_k| + k \binom{|V|}{k}$, where $\mathfrak{E}_k$
is the edge set of `tokenGraph L k`. -/
theorem sum_denom_tokenStationaryDist_eq_two_mul_edges_add
    {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    (∑ t : tokenVerts V k, (((L.interedges t.1 t.1ᶜ).card : ℝ) + k)) =
      2 * ((tokenGraph L k).edgeFinset.card : ℝ) + (k : ℝ) * ((Fintype.card V).choose k : ℝ) := by
  rw [sum_denom_tokenStationaryDist]
  congr 1
  have hsum : ∑ t : tokenVerts V k, (L.interedges t.1 t.1ᶜ).card =
      2 * (tokenGraph L k).edgeFinset.card :=
    (Finset.sum_congr rfl fun t _ ↦ (degree_tokenGraph_eq_card_interedges L k t).symm).trans
      (tokenGraph L k).sum_degrees_eq_twice_card_edges
  exact_mod_cast hsum

/-- Explicit formula $\pi_k^{\mathrm{MC}}(s) =
\frac{\mathrm{deg}_k(s) + k}{2 |\mathfrak{E}_k| + k \binom{|V|}{k}}$ for the stationary
distribution in terms of the vertex degree and edge count of `tokenGraph L k`. -/
theorem tokenStationaryDist_eq_degree_div_edges {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (s : tokenVerts V k) :
    tokenStationaryDist L k s =
      (((tokenGraph L k).degree s : ℝ) + k) /
        (2 * ((tokenGraph L k).edgeFinset.card : ℝ) +
          (k : ℝ) * ((Fintype.card V).choose k : ℝ)) := by
  rw [tokenStationaryDist_apply, ← degree_tokenGraph_eq_card_interedges,
    sum_denom_tokenStationaryDist_eq_two_mul_edges_add]

/-- Full ergodic, reversible, and stationary characterization of `tokenChainMatrix L k` on a
connected simple graph `L` for `1 ≤ k < Fintype.card V`, together with the explicit token-graph
degree and edge-count formula for `tokenStationaryDist L k`. -/
theorem tokenChain_ergodic_reversible_stationary_eq_degree_div_edges
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    (hL : L.Connected) {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) :
    (tokenChainMatrix L k).IsAperiodic ∧ (tokenChainMatrix L k).IsIrreducible ∧
      (tokenChainMatrix L k).IsPrimitive ∧
      IsReversibleMeasure (tokenChainMatrix L k) (tokenStationaryDist L k) ∧
      IsStationaryMeasure (tokenChainMatrix L k) (tokenStationaryDist L k) ∧
      IsProbDist (tokenStationaryDist L k) ∧
      (∀ μ, IsStationaryMeasure (tokenChainMatrix L k) μ → IsProbDist μ →
        μ = tokenStationaryDist L k) ∧
      Tendsto ((tokenChainMatrix L k).maxTvDist (tokenStationaryDist L k)) atTop (𝓝 0) ∧
      ∀ s : tokenVerts V k, tokenStationaryDist L k s =
        (((tokenGraph L k).degree s : ℝ) + k) /
          (2 * ((tokenGraph L k).edgeFinset.card : ℝ) +
            (k : ℝ) * ((Fintype.card V).choose k : ℝ)) := by
  rcases tokenChain_ergodic_reversible_stationary hL hk hkn with
    ⟨hAp, hIrr, hPrim, hRev, hStat, hProb, hUniq, hTend⟩
  exact ⟨hAp, hIrr, hPrim, hRev, hStat, hProb, hUniq, hTend,
    tokenStationaryDist_eq_degree_div_edges L⟩

/-! ### 2. Complement-graph densest $k$-subgraph monotonicity and local MCMC sampling -/

private lemma card_interedges_eq_sum {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : Finset V) : (G.interedges s t).card = ∑ v ∈ s, (t.filter fun w ↦ G.Adj v w).card := by
  classical
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun v _ ↦ Finset.card_map _
  · intro v _ v' _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
      Prod.mk.injEq] at ha hb
    rcases ha with ⟨_, _, rfl, rfl⟩; rcases hb with ⟨_, _, h1, _⟩; exact hne h1.symm

private lemma card_interedges_self_eq_two_mul_card_induce_edgeFinset {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    (G.interedges s s).card = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  rw [← inducedEdgeCount_def, two_mul_inducedEdgeCount_eq_card_interedges]

/-- For any finite simple graph `G` and vertex subset `s`, the sum of degrees in `G` over `s`
equals the number of cut edges from `s` to `sᶜ` plus twice the number of induced edges on `s`. -/
theorem sum_degree_eq_card_interedges_add_two_mul_card_induce_edges
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    ∑ v ∈ s, G.degree v =
      (G.interedges s sᶜ).card + 2 * (G.induce (s : Set V)).edgeFinset.card := by
  have hrow (v : V) : G.degree v =
      (sᶜ.filter fun w ↦ G.Adj v w).card + (s.filter fun w ↦ G.Adj v w).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hdisj : Disjoint (sᶜ.filter fun w ↦ G.Adj v w) (s.filter fun w ↦ G.Adj v w) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [Finset.mem_filter, Finset.mem_compl] at hw1; rw [Finset.mem_filter] at hw2
      exact hw1.1 hw2.1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
    tauto
  calc ∑ v ∈ s, G.degree v
      = ∑ v ∈ s, ((sᶜ.filter fun w ↦ G.Adj v w).card + (s.filter fun w ↦ G.Adj v w).card) :=
        Finset.sum_congr rfl fun v _ ↦ hrow v
    _ = (G.interedges s sᶜ).card + (G.interedges s s).card := by
        rw [Finset.sum_add_distrib, ← card_interedges_eq_sum, ← card_interedges_eq_sum]
    _ = (G.interedges s sᶜ).card + 2 * (G.induce (s : Set V)).edgeFinset.card := by
        rw [card_interedges_self_eq_two_mul_card_induce_edgeFinset]

/-- On a $d$-regular finite graph `L`, the number of cut edges leaving `s` plus twice the number
of induced edges on `s` equals `s.card * d`. -/
theorem card_interedges_add_two_mul_card_induce_edges
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d : ℕ} (hreg : L.IsRegularOfDegree d) (s : Finset V) :
    (L.interedges s sᶜ).card + 2 * (L.induce (s : Set V)).edgeFinset.card = s.card * d := by
  rw [← sum_degree_eq_card_interedges_add_two_mul_card_induce_edges L s]
  calc ∑ v ∈ s, L.degree v = ∑ _v ∈ s, d := Finset.sum_congr rfl fun v _ ↦ hreg v
    _ = s.card * d := by simp

/-- For any simple graph `L` and finite subset `s`, the induced edge counts of `L` and `Lᶜ` on `s`
sum to `s.card.choose 2`. -/
theorem card_induce_edges_add_compl {V : Type*} [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    (L.induce (s : Set V)).edgeFinset.card + (Lᶜ.induce (s : Set V)).edgeFinset.card =
      s.card.choose 2 := by
  classical
  rw [← inducedEdgeCount_def, ← inducedEdgeCount_def]
  exact inducedEdgeCount_add_compl L s

/-- On a $d$-regular finite graph `L`, the number of cut edges of the complement `Lᶜ` leaving `s`
plus `2 * s.card.choose 2` equals `s.card * (Fintype.card V - 1 - d)` plus twice the induced edge
count of `L` on `s`. -/
theorem card_interedges_compl_add_two_mul_card_induce_edges
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d : ℕ} (hreg : L.IsRegularOfDegree d) (s : Finset V) :
    (Lᶜ.interedges s sᶜ).card + 2 * (s.card.choose 2) =
      s.card * (Fintype.card V - 1 - d) + 2 * (L.induce (s : Set V)).edgeFinset.card := by
  have h1 := card_interedges_add_two_mul_card_induce_edges hreg.compl s
  have h2 := card_induce_edges_add_compl L s; omega

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, `tokenStationaryDist L k` reverses
the induced edge-count order among $k$-element subsets. -/
theorem tokenStationaryDist_le_iff_induce_edges_ge
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s t : {s : Finset V // s.card = k}) :
    tokenStationaryDist L k s ≤ tokenStationaryDist L k t ↔
      (L.induce (t.1 : Set V)).edgeFinset.card ≤ (L.induce (s.1 : Set V)).edgeFinset.card := by
  simp only [tokenStationaryDist_apply,
    div_le_div_iff_of_pos_right (denom_tokenStationaryDist_pos L hk hkn)]
  have hs := card_interedges_add_two_mul_card_induce_edges hreg s.1
  have ht := card_interedges_add_two_mul_card_induce_edges hreg t.1
  rw [s.2] at hs; rw [t.2] at ht
  exact_mod_cast (by omega :
    (L.interedges s.1 s.1ᶜ).card + k ≤ (L.interedges t.1 t.1ᶜ).card + k ↔
      (L.induce (t.1 : Set V)).edgeFinset.card ≤ (L.induce (s.1 : Set V)).edgeFinset.card)

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, `tokenStationaryDist L k` orders
$k$-element subsets anti-monotonically with respect to `subgraphDensity L`. -/
theorem tokenStationaryDist_le_iff_subgraphDensity_ge
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s t : tokenVerts V k) :
    tokenStationaryDist L k s ≤ tokenStationaryDist L k t ↔
      subgraphDensity L t.1 ≤ subgraphDensity L s.1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [tokenStationaryDist_le_iff_induce_edges_ge hreg hk hkn,
    subgraphDensity_def, subgraphDensity_def, inducedEdgeCount_def, inducedEdgeCount_def,
    s.2, t.2, div_le_div_iff_of_pos_right hk_pos]
  exact_mod_cast Iff.rfl

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, a $k$-element subset `s` maximizes
`tokenStationaryDist L k` if and only if `s.1` induces a least dense $k$-subgraph of `L`. -/
theorem forall_tokenStationaryDist_le_iff_isLeastDenseKSubgraph
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s : tokenVerts V k) :
    (∀ t : tokenVerts V k, tokenStationaryDist L k t ≤ tokenStationaryDist L k s) ↔
      IsLeastDenseKSubgraph L k s.1 := by
  rw [isLeastDenseKSubgraph_iff_edgeCount L hk]
  simp only [tokenStationaryDist_le_iff_induce_edges_ge hreg hk hkn, inducedEdgeCount_def]
  exact ⟨fun h ↦ ⟨s.2, fun t ht ↦ h ⟨t, ht⟩⟩, fun ⟨_, h⟩ t ↦ h t.1 t.2⟩

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, the complement stationary
distribution `tokenStationaryDist Lᶜ k` preserves the induced edge-count order in `L`. -/
theorem tokenStationaryDist_compl_le_iff_induce_edges_le
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s t : {s : Finset V // s.card = k}) :
    tokenStationaryDist Lᶜ k s ≤ tokenStationaryDist Lᶜ k t ↔
      (L.induce (s.1 : Set V)).edgeFinset.card ≤ (L.induce (t.1 : Set V)).edgeFinset.card := by
  simp only [tokenStationaryDist_apply,
    div_le_div_iff_of_pos_right (denom_tokenStationaryDist_pos Lᶜ hk hkn)]
  have hs := card_interedges_compl_add_two_mul_card_induce_edges hreg s.1
  have ht := card_interedges_compl_add_two_mul_card_induce_edges hreg t.1
  rw [s.2] at hs; rw [t.2] at ht
  exact_mod_cast (by omega :
    (Lᶜ.interedges s.1 s.1ᶜ).card + k ≤ (Lᶜ.interedges t.1 t.1ᶜ).card + k ↔
      (L.induce (s.1 : Set V)).edgeFinset.card ≤ (L.induce (t.1 : Set V)).edgeFinset.card)

/-- Strict induced edge-count monotonicity of the complement stationary distribution
`tokenStationaryDist Lᶜ k` on a $d$-regular graph `L` for `1 ≤ k ≤ Fintype.card V`. -/
theorem tokenStationaryDist_compl_lt_iff_induce_edges_lt
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s t : {s : Finset V // s.card = k}) :
    tokenStationaryDist Lᶜ k s < tokenStationaryDist Lᶜ k t ↔
      (L.induce (s.1 : Set V)).edgeFinset.card < (L.induce (t.1 : Set V)).edgeFinset.card := by
  rw [lt_iff_not_ge, lt_iff_not_ge,
    tokenStationaryDist_compl_le_iff_induce_edges_le hreg hk hkn t s]

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, the complement stationary
distribution `tokenStationaryDist Lᶜ k` orders $k$-element subsets monotonically with respect to
`subgraphDensity L`. -/
theorem tokenStationaryDist_compl_le_iff_subgraphDensity_le
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s t : tokenVerts V k) :
    tokenStationaryDist Lᶜ k s ≤ tokenStationaryDist Lᶜ k t ↔
      subgraphDensity L s.1 ≤ subgraphDensity L t.1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [tokenStationaryDist_compl_le_iff_induce_edges_le hreg hk hkn,
    subgraphDensity_def, subgraphDensity_def, inducedEdgeCount_def, inducedEdgeCount_def,
    s.2, t.2, div_le_div_iff_of_pos_right hk_pos]
  exact_mod_cast Iff.rfl

/-- Strict monotonicity of the complement stationary distribution `tokenStationaryDist Lᶜ k` with
respect to `subgraphDensity L` on a $d$-regular graph `L` for `1 ≤ k ≤ Fintype.card V`: strictly
denser $k$-subgraphs of `L` receive strictly larger stationary probability under `Lᶜ`. -/
theorem tokenStationaryDist_compl_lt_iff_subgraphDensity_lt
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s t : tokenVerts V k) :
    tokenStationaryDist Lᶜ k s < tokenStationaryDist Lᶜ k t ↔
      subgraphDensity L s.1 < subgraphDensity L t.1 := by
  rw [lt_iff_not_ge, lt_iff_not_ge,
    tokenStationaryDist_compl_le_iff_subgraphDensity_le hreg hk hkn t s]

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, a $k$-element subset `s` maximizes
`tokenStationaryDist Lᶜ k` if and only if `s` maximizes the induced edge count in `L`. -/
theorem forall_tokenStationaryDist_compl_le_iff_max_induce_edges
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s : {s : Finset V // s.card = k}) :
    (∀ t : {s : Finset V // s.card = k}, tokenStationaryDist Lᶜ k t ≤ tokenStationaryDist Lᶜ k s) ↔
      ∀ t : {s : Finset V // s.card = k},
        (L.induce (t.1 : Set V)).edgeFinset.card ≤ (L.induce (s.1 : Set V)).edgeFinset.card :=
  forall_congr' fun t ↦ tokenStationaryDist_compl_le_iff_induce_edges_le hreg hk hkn t s

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, a $k$-element subset `s` maximizes
`tokenStationaryDist Lᶜ k` if and only if `s` maximizes the induced edge-to-vertex ratio
`|E_s| / |s|` among $k$-element subsets. -/
theorem forall_tokenStationaryDist_compl_le_iff_max_density_ratio
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s : {s : Finset V // s.card = k}) :
    (∀ t : {s : Finset V // s.card = k}, tokenStationaryDist Lᶜ k t ≤ tokenStationaryDist Lᶜ k s) ↔
      ∀ t : {s : Finset V // s.card = k},
        ((L.induce (t.1 : Set V)).edgeFinset.card : ℝ) / (t.1.card : ℝ) ≤
          ((L.induce (s.1 : Set V)).edgeFinset.card : ℝ) / (s.1.card : ℝ) := by
  rw [forall_tokenStationaryDist_compl_le_iff_max_induce_edges hreg hk hkn]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine forall_congr' fun t ↦ ?_
  rw [t.2, s.2, div_le_div_iff_of_pos_right hk_pos]; exact_mod_cast Iff.rfl

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, a state `s : tokenVerts V k`
maximizes `tokenStationaryDist Lᶜ k` if and only if `s.1` induces a densest $k$-subgraph of `L`. -/
theorem forall_tokenStationaryDist_compl_le_iff_isDensestKSubgraph
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s : tokenVerts V k) :
    (∀ t : tokenVerts V k, tokenStationaryDist Lᶜ k t ≤ tokenStationaryDist Lᶜ k s) ↔
      IsDensestKSubgraph L k s.1 := by
  rw [forall_tokenStationaryDist_compl_le_iff_max_induce_edges hreg hk hkn,
    isDensestKSubgraph_iff_edgeCount L hk]
  simp only [inducedEdgeCount_def]
  exact ⟨fun h ↦ ⟨s.2, fun t ht ↦ h ⟨t, ht⟩⟩, fun ⟨_, h⟩ t ↦ h t.1 t.2⟩

/-- On a $d$-regular graph `L` with `1 ≤ k ≤ Fintype.card V`, a state `s : tokenVerts V k`
maximizes `tokenStationaryDist Lᶜ k` if and only if `s.1` induces a least dense $k$-subgraph of
`Lᶜ`. -/
theorem forall_tokenStationaryDist_compl_le_iff_isLeastDenseKSubgraph_compl
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (s : tokenVerts V k) :
    (∀ t : tokenVerts V k, tokenStationaryDist Lᶜ k t ≤ tokenStationaryDist Lᶜ k s) ↔
      IsLeastDenseKSubgraph Lᶜ k s.1 := by
  rw [forall_tokenStationaryDist_compl_le_iff_isDensestKSubgraph hreg hk hkn,
    isDensestKSubgraph_iff_isLeastDenseKSubgraph_compl L hk]

/-- On a $d$-regular finite graph `G`, the number of cut edges from `s` to `sᶜ` is at most
`s.card * d`. -/
theorem card_interedges_le_mul_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (s : Finset V) :
    (G.interedges s sᶜ).card ≤ s.card * d := by
  have := card_interedges_add_two_mul_card_induce_edges hreg s; omega

/-- On a $d$-regular finite graph `G`, the looped bipartite edge set of `s` has cardinality at
most `s.card * (d + 1)`. -/
theorem card_loopedBipartiteEdges_le_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (s : Finset V) :
    (loopedBipartiteEdges G s).card ≤ s.card * (d + 1) := by
  rw [card_loopedBipartiteEdges]; have := card_interedges_le_mul_of_isRegularOfDegree hreg s
  nlinarith

/-- Single-step local MCMC update on state $s \in \mathfrak{V}_k$ along a drawn directed edge
$e = (v, w) \in \Sigma'_{k, t}$, replacing $v$ by $w$. -/
def mcmcStepUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (s : {s : Finset V // s.card = k}) (e : loopedBipartiteEdges G s.1) :
    {s : Finset V // s.card = k} :=
  ⟨insert e.1.2 (s.1.erase e.1.1), by
    rcases (mem_loopedBipartiteEdges_iff G s.1 e.1).mp e.2 with ⟨hv, hw, _⟩ | ⟨heq, hv⟩
    · exact card_insert_erase_of_mem_notMem s.2 hv hw
    · rw [← heq, Finset.insert_erase hv, s.2]⟩

lemma mcmcStepUpdate_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (s : {s : Finset V // s.card = k}) (e : loopedBipartiteEdges G s.1) :
    (mcmcStepUpdate G s e).1 = insert e.1.2 (s.1.erase e.1.1) := rfl

/-- Drawing an edge uniformly from `loopedBipartiteEdges G s.1` and applying `mcmcStepUpdate G s`
induces the exact one-step transition probabilities of `tokenChainMatrix G k`. -/
theorem mcmcStepLaw_eq_tokenChainMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (s t : {s : Finset V // s.card = k}) :
    ((Finset.univ.filter fun e : loopedBipartiteEdges G s.1 ↦
      mcmcStepUpdate G s e = t).card : ℝ) / ((loopedBipartiteEdges G s.1).card : ℝ) =
      tokenChainMatrix G k s t := by
  rw [tokenChainMatrix_apply]; congr 2
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff,
        mcmcStepUpdate_def] at he ⊢; exact ⟨e.2, he⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ by
      simp only [Finset.mem_filter] at he
      exact ⟨⟨e, he.1⟩, by simpa [Subtype.ext_iff, mcmcStepUpdate_def] using he.2, rfl⟩)

/-- Multiset of $m$ consecutive trajectory samples collected after burn-in time
$t_{\mathrm{mix}}$. -/
def mcmcSampleMultiset {α : Type*} (ω : ℕ → α) (tMix m : ℕ) : Multiset α :=
  (Multiset.range m).map fun i ↦ ω (tMix + 1 + i)

lemma mcmcSampleMultiset_def {α : Type*} (ω : ℕ → α) (tMix m : ℕ) :
    mcmcSampleMultiset ω tMix m = (Multiset.range m).map fun i ↦ ω (tMix + 1 + i) := rfl

@[simp] lemma card_mcmcSampleMultiset {α : Type*} (ω : ℕ → α) (tMix m : ℕ) :
    (mcmcSampleMultiset ω tMix m).card = m := by simp [mcmcSampleMultiset]

/-- Expected empirical distribution of $m \ge 1$ consecutive post-burn-in samples collected after
$t_{\mathrm{mix}} + 1$ steps of `tokenChainMatrix G k` starting from initial law $\nu_0$. -/
noncomputable def mcmcEmpiricalLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ν₀ : {s : Finset V // s.card = k} → ℝ)
    (tMix m : ℕ) (s : {s : Finset V // s.card = k}) : ℝ :=
  (1 / (m : ℝ)) * ∑ i ∈ Finset.range m, (ν₀ ᵥ* (tokenChainMatrix G k) ^ (tMix + 1 + i)) s

lemma mcmcEmpiricalLaw_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ν₀ : {s : Finset V // s.card = k} → ℝ)
    (tMix m : ℕ) : mcmcEmpiricalLaw G k ν₀ tMix m = fun s ↦
      (1 / (m : ℝ)) * ∑ i ∈ Finset.range m, (ν₀ ᵥ* (tokenChainMatrix G k) ^ (tMix + 1 + i)) s := rfl

lemma mcmcEmpiricalLaw_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ν₀ : {s : Finset V // s.card = k} → ℝ)
    (tMix m : ℕ) (s : {s : Finset V // s.card = k}) :
    mcmcEmpiricalLaw G k ν₀ tMix m s =
      (1 / (m : ℝ)) * ∑ i ∈ Finset.range m, (ν₀ ᵥ* (tokenChainMatrix G k) ^ (tMix + 1 + i)) s := rfl

/-- For `1 ≤ k`, `1 ≤ m`, and any initial probability distribution `ν₀`, the expected empirical
post-burn-in law `mcmcEmpiricalLaw G k ν₀ tMix m` is a probability distribution. -/
theorem isProbDist_mcmcEmpiricalLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {ν₀ : {s : Finset V // s.card = k} → ℝ} (hν₀ : IsProbDist ν₀) (tMix : ℕ) :
    IsProbDist (mcmcEmpiricalLaw G k ν₀ tMix m) := by
  have hS := isStochasticMatrix_tokenChainMatrix G hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨fun s ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    ((hS.pow (tMix + 1 + i)).vecMul_isProbDist hν₀).nonneg s), ?_⟩
  simp only [mcmcEmpiricalLaw_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have h1 : ∀ i ∈ Finset.range m, ∑ s, (ν₀ ᵥ* tokenChainMatrix G k ^ (tMix + 1 + i)) s = 1 :=
    fun i _ ↦ ((hS.pow (tMix + 1 + i)).vecMul_isProbDist hν₀).sum_eq_one
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_div_mul_cancel hm_pos.ne']

/-- The total variation distance between `mcmcEmpiricalLaw G k ν₀ tMix m` and
`tokenStationaryDist G k` is bounded above by the worst-case total variation distance of
`tokenChainMatrix G k` at burn-in time `tMix`. -/
theorem tvDistVec_mcmcEmpiricalLaw_le_maxTvDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {ν₀ : {s : Finset V // s.card = k} → ℝ} (hν₀ : IsProbDist ν₀) (tMix : ℕ) :
    tvDistVec (mcmcEmpiricalLaw G k ν₀ tMix m) (tokenStationaryDist G k) ≤
      (tokenChainMatrix G k).maxTvDist (tokenStationaryDist G k) tMix := by
  have hS := isStochasticMatrix_tokenChainMatrix G hk
  have hstat := isStationaryMeasure_tokenChainMatrix G hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [tvDistVec_apply]
  have hdiff (s : {s : Finset V // s.card = k}) :
      mcmcEmpiricalLaw G k ν₀ tMix m s - tokenStationaryDist G k s =
        (1 / (m : ℝ)) * ∑ i ∈ Finset.range m,
          ((ν₀ ᵥ* tokenChainMatrix G k ^ (tMix + 1 + i)) s - tokenStationaryDist G k s) := by
    have hcancel :
        (1 / (m : ℝ)) * ((m : ℝ) * tokenStationaryDist G k s) = tokenStationaryDist G k s := by
      field_simp [hm_pos.ne']
    rw [mcmcEmpiricalLaw_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_sub, hcancel]
  simp_rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)), ← Finset.mul_sum]
  calc (1 / 2 : ℝ) * ((1 / (m : ℝ)) * ∑ s, |∑ i ∈ Finset.range m,
          ((ν₀ ᵥ* tokenChainMatrix G k ^ (tMix + 1 + i)) s - tokenStationaryDist G k s)|)
      ≤ (1 / 2 : ℝ) * ((1 / (m : ℝ)) * ∑ s, ∑ i ∈ Finset.range m,
          |(ν₀ ᵥ* tokenChainMatrix G k ^ (tMix + 1 + i)) s - tokenStationaryDist G k s|) := by
        gcongr with s; exact Finset.abs_sum_le_sum_abs _ _
    _ = (1 / (m : ℝ)) * ∑ i ∈ Finset.range m,
          tvDistVec (ν₀ ᵥ* tokenChainMatrix G k ^ (tMix + 1 + i)) (tokenStationaryDist G k) := by
        rw [Finset.sum_comm]; simp_rw [tvDistVec_apply, ← Finset.mul_sum]; ring
    _ ≤ (1 / (m : ℝ)) * ∑ _i ∈ Finset.range m,
          (tokenChainMatrix G k).maxTvDist (tokenStationaryDist G k) tMix := by
        gcongr with i
        exact (Matrix.tvDistVec_vecMul_pow_le_maxTvDist _ _ (tMix + 1 + i) hν₀).trans
          (Matrix.maxTvDist_antitone hS hstat (by omega : tMix ≤ tMix + 1 + i))
    _ = (tokenChainMatrix G k).maxTvDist (tokenStationaryDist G k) tMix := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hm_pos.ne']

/-- On a $d$-regular graph `L` with connected complement `Lᶜ`, `1 ≤ k ≤ Fintype.card V`, and
`1 ≤ m`, the post-burn-in empirical law on `Lᶜ` converges in total variation to
`tokenStationaryDist Lᶜ k` as `tMix → ∞`, and `tokenStationaryDist Lᶜ k` orders states
monotonically by their induced edge count in `L`. -/
theorem tendsto_mcmcEmpiricalLaw_compl
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    (hLc : Lᶜ.Connected) {d k m : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkn : k ≤ Fintype.card V) {ν₀ : {s : Finset V // s.card = k} → ℝ} (hν₀ : IsProbDist ν₀) :
    Tendsto (fun tMix ↦ tvDistVec (mcmcEmpiricalLaw Lᶜ k ν₀ tMix m) (tokenStationaryDist Lᶜ k))
      atTop (𝓝 0) ∧
      (∀ s t : {s : Finset V // s.card = k},
        tokenStationaryDist Lᶜ k s ≤ tokenStationaryDist Lᶜ k t ↔
          (L.induce (s.1 : Set V)).edgeFinset.card ≤ (L.induce (t.1 : Set V)).edgeFinset.card) :=
  ⟨squeeze_zero (fun _ ↦ tvDistVec_nonneg _ _)
      (fun tMix ↦ tvDistVec_mcmcEmpiricalLaw_le_maxTvDist Lᶜ hk hm hν₀ tMix)
      (tendsto_maxTvDist_tokenChainMatrix hLc hk hkn),
    tokenStationaryDist_compl_le_iff_induce_edges_le hreg hk hkn⟩

/-- On a $d$-regular graph `L` with connected complement `Lᶜ`, `1 ≤ k ≤ Fintype.card V`, and
`1 ≤ m`, the post-burn-in empirical law on `Lᶜ` converges in total variation to
`tokenStationaryDist Lᶜ k`, which orders $k$-subsets monotonically by `subgraphDensity L` and has
maximizers coinciding with densest $k$-subgraphs of `L`. -/
theorem tendsto_mcmcEmpiricalLaw_compl_subgraphDensity
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    (hLc : Lᶜ.Connected) {d k m : ℕ} (hreg : L.IsRegularOfDegree d) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkn : k ≤ Fintype.card V) {ν₀ : tokenVerts V k → ℝ} (hν₀ : IsProbDist ν₀) :
    Tendsto (fun tMix ↦ tvDistVec (mcmcEmpiricalLaw Lᶜ k ν₀ tMix m) (tokenStationaryDist Lᶜ k))
      atTop (𝓝 0) ∧
      (∀ s t : tokenVerts V k,
        tokenStationaryDist Lᶜ k s ≤ tokenStationaryDist Lᶜ k t ↔
          subgraphDensity L s.1 ≤ subgraphDensity L t.1) ∧
      (∀ s : tokenVerts V k,
        (∀ t : tokenVerts V k, tokenStationaryDist Lᶜ k t ≤ tokenStationaryDist Lᶜ k s) ↔
          IsDensestKSubgraph L k s.1) :=
  ⟨(tendsto_mcmcEmpiricalLaw_compl hLc hreg hk hm hkn hν₀).1,
    tokenStationaryDist_compl_le_iff_subgraphDensity_le hreg hk hkn,
    forall_tokenStationaryDist_compl_le_iff_isDensestKSubgraph hreg hk hkn⟩

/-! ### 3. Classical exclusion process and uniform stationary law -/

/-- Directed edge set $\Sigma_{k, t} = E_{\mathfrak{v}, \mathfrak{v}^c} \sqcup E_{\mathfrak{v}}$
of the classical exclusion process environment graph $B_t$. -/
def classicalDirectedEdges {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) : Finset (V × V) :=
  L.interedges s sᶜ ∪ L.interedges s s

lemma classicalDirectedEdges_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    classicalDirectedEdges L s = L.interedges s sᶜ ∪ L.interedges s s := rfl

@[simp, grind =]
lemma mem_classicalDirectedEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) (e : V × V) :
    e ∈ classicalDirectedEdges L s ↔ e.1 ∈ s ∧ L.Adj e.1 e.2 := by
  simp only [classicalDirectedEdges, Finset.mem_union, L.mem_interedges_iff, Finset.mem_compl]
  tauto

private lemma disjoint_interedges_compl_self {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    Disjoint (L.interedges s sᶜ) (L.interedges s s) :=
  L.interedges_disjoint_right s disjoint_compl_left

/-- On a $d$-regular finite graph `L`, the classical directed edge set `classicalDirectedEdges L s`
has constant cardinality `d * s.card` independent of the induced geometry of `s`. -/
theorem card_classicalDirectedEdges_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d : ℕ} (hreg : L.IsRegularOfDegree d) (s : Finset V) :
    (classicalDirectedEdges L s).card = d * s.card := by
  rw [classicalDirectedEdges, Finset.card_union_of_disjoint (disjoint_interedges_compl_self L s),
    card_interedges_self_eq_two_mul_card_induce_edgeFinset,
    card_interedges_add_two_mul_card_induce_edges hreg s, Nat.mul_comm]

/-- On the $3$-regular $6$-vertex reference graph `figOneGraph` and $3$-element subset
`figOneConfig`, `classicalDirectedEdges` has cardinality $9$. -/
theorem card_classicalDirectedEdges_figOneConfig :
    (classicalDirectedEdges figOneGraph figOneConfig).card = 9 := by
  rw [card_classicalDirectedEdges_of_isRegularOfDegree isRegularOfDegree_figOneGraph,
    card_figOneConfig]

/-- Occupied-set update when exchanging endpoint occupancy along $e = (v, w)$ with $v \in s$. -/
def exchangeUpdate {V : Type*} [DecidableEq V] (s : Finset V) (e : V × V) : Finset V :=
  if e.2 ∈ s then s else insert e.2 (s.erase e.1)

lemma exchangeUpdate_def {V : Type*} [DecidableEq V] (s : Finset V) (e : V × V) :
    exchangeUpdate s e = if e.2 ∈ s then s else insert e.2 (s.erase e.1) := rfl

/-- Transition matrix of the classical exclusion process on $\mathfrak{V}_k$, drawing uniformly
from $\Sigma_{k, t}$ and exchanging the endpoint states. -/
noncomputable def classicalTokenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    Matrix {s : Finset V // s.card = k} {s : Finset V // s.card = k} ℝ :=
  Matrix.of fun s t ↦
    (((classicalDirectedEdges L s.1).filter fun e ↦ exchangeUpdate s.1 e = t.1).card : ℝ) /
      ((classicalDirectedEdges L s.1).card : ℝ)

lemma classicalTokenMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    classicalTokenMatrix L k = Matrix.of fun s t ↦
      (((classicalDirectedEdges L s.1).filter fun e ↦ exchangeUpdate s.1 e = t.1).card : ℝ) /
        ((classicalDirectedEdges L s.1).card : ℝ) := rfl

lemma classicalTokenMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) (s t : {s : Finset V // s.card = k}) :
    classicalTokenMatrix L k s t =
      (((classicalDirectedEdges L s.1).filter fun e ↦ exchangeUpdate s.1 e = t.1).card : ℝ) /
        ((classicalDirectedEdges L s.1).card : ℝ) := rfl

/-- Explicit three-branch formula for `classicalTokenMatrix L k s t` on a $d$-regular graph `L`:
self-transition weight `2 * |E_s| / (d * k)`, single-swap weight `1 / (d * k)`, and `0`
otherwise. -/
theorem classicalTokenMatrix_eq_piecewise_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (s t : {s : Finset V // s.card = k}) :
    classicalTokenMatrix L k s t = by
      classical
      exact if s = t then
        ((2 * (L.induce (s.1 : Set V)).edgeFinset.card : ℕ) : ℝ) / ((d * k : ℕ) : ℝ)
      else if ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y} then 1 / ((d * k : ℕ) : ℝ)
      else 0 := by
  classical
  rw [classicalTokenMatrix_apply, card_classicalDirectedEdges_of_isRegularOfDegree hreg, s.2]
  rcases eq_or_ne s t with rfl | hne
  · simp only [↓reduceIte]; congr 2
    have hfilter : ((classicalDirectedEdges L s.1).filter fun e ↦
        exchangeUpdate s.1 e = s.1) = L.interedges s.1 s.1 := by
      rw [Finset.ext_iff]; rintro ⟨v, w⟩
      rw [Finset.mem_filter, mem_classicalDirectedEdges_iff, L.mk_mem_interedges_iff]
      refine ⟨fun ⟨⟨hvs, hadj⟩, heq⟩ ↦ ⟨hvs, ?_, hadj⟩,
        fun ⟨hvs, hws, hadj⟩ ↦ ⟨⟨hvs, hadj⟩, by simp [exchangeUpdate, hws]⟩⟩
      by_contra hws; simp only [exchangeUpdate, hws, ↓reduceIte] at heq
      exact hws (heq ▸ Finset.mem_insert_self w (s.1.erase v))
    rw [hfilter, card_interedges_self_eq_two_mul_card_induce_edgeFinset]
  · simp only [hne, ↓reduceIte]
    have hne' : s.1 ≠ t.1 := fun h ↦ hne (Subtype.ext h)
    by_cases hadj : ∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}
    · simp only [hadj, ↓reduceIte]; congr 2
      obtain ⟨v, w, hvw, hins⟩ := (exists_adj_symmDiff_iff_exists_cut_swap L s t).mp hadj
      have hvw_mem := (L.mk_mem_interedges_iff).mp hvw
      have hsub : ((classicalDirectedEdges L s.1).filter fun e ↦ exchangeUpdate s.1 e = t.1) =
          ((L.interedges s.1 s.1ᶜ).filter fun e ↦ insert e.2 (s.1.erase e.1) = t.1) := by
        rw [Finset.ext_iff]; rintro ⟨v', w'⟩
        rw [Finset.mem_filter, Finset.mem_filter, mem_classicalDirectedEdges_iff,
          L.mk_mem_interedges_iff, Finset.mem_compl]
        refine ⟨fun ⟨⟨hv's, hadj'⟩, heq'⟩ ↦ ?_,
          fun ⟨⟨hv's, hw's, hadj'⟩, heq'⟩ ↦ ⟨⟨hv's, hadj'⟩, by simp [exchangeUpdate, hw's, heq']⟩⟩
        by_cases hw's : w' ∈ s.1
        · simp only [exchangeUpdate, hw's, ↓reduceIte] at heq'; exact (hne' heq').elim
        · simp only [exchangeUpdate, hw's, ↓reduceIte] at heq'; exact ⟨⟨hv's, hw's, hadj'⟩, heq'⟩
      rw [hsub, filter_swap_eq_singleton_of_cut (S := L.interedges s.1 s.1ᶜ)
        (fun e he ↦ by
          have := (L.mem_interedges_iff).mp he
          exact ⟨this.1, fun hw ↦ (Finset.mem_compl.mp this.2.1 hw).elim⟩)
        hvw hvw_mem.1 (Finset.mem_compl.mp hvw_mem.2.1) hins, Finset.card_singleton, Nat.cast_one]
    · simp only [hadj, ↓reduceIte]
      have hempty : ((classicalDirectedEdges L s.1).filter fun e ↦
          exchangeUpdate s.1 e = t.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; rintro ⟨v, w⟩ hmem heq
        rw [mem_classicalDirectedEdges_iff] at hmem
        by_cases hws : w ∈ s.1
        · simp only [exchangeUpdate, hws, ↓reduceIte] at heq; exact hne' heq
        · simp only [exchangeUpdate, hws, ↓reduceIte] at heq
          exact hadj ((exists_adj_symmDiff_iff_exists_cut_swap L s t).mpr ⟨v, w,
            (L.mk_mem_interedges_iff).mpr ⟨hmem.1, Finset.mem_compl.mpr hws, hmem.2⟩, heq⟩)
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Token-graph transition formula for `classicalTokenMatrix L k` on a $d$-regular graph `L`:
self-loop weight `2 * inducedEdgeCount L s.1 / (d * k)`, adjacent weight `1 / (d * k)` on
`tokenGraph L k`, and `0` otherwise. -/
theorem classicalTokenMatrix_eq_tokenGraph_piecewise_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    {d k : ℕ} (hreg : L.IsRegularOfDegree d) (s t : tokenVerts V k) :
    classicalTokenMatrix L k s t =
      if s = t then ((2 * inducedEdgeCount L s.1 : ℕ) : ℝ) / ((d * k : ℕ) : ℝ)
      else if (tokenGraph L k).Adj s t then 1 / ((d * k : ℕ) : ℝ)
      else 0 := by
  rw [classicalTokenMatrix_eq_piecewise_of_isRegularOfDegree hreg s t, inducedEdgeCount_def]
  rcases eq_or_ne s t with rfl | hne
  · simp
  · simp [hne]

/-- On a $d$-regular graph `L`, the classical exclusion transition matrix `classicalTokenMatrix L k`
is symmetric. -/
theorem isSymm_classicalTokenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d) (k : ℕ) :
    (classicalTokenMatrix L k).IsSymm := by
  classical
  ext s t; rw [Matrix.transpose_apply,
    classicalTokenMatrix_eq_piecewise_of_isRegularOfDegree hreg s t,
    classicalTokenMatrix_eq_piecewise_of_isRegularOfDegree hreg t s]
  rcases eq_or_ne s t with rfl | hne
  · rfl
  · have hsymm : (∃ x y : V, L.Adj x y ∧ symmDiff t.1 s.1 = {x, y}) ↔
        (∃ x y : V, L.Adj x y ∧ symmDiff s.1 t.1 = {x, y}) := by simp_rw [symmDiff_comm t.1 s.1]
    simp only [hne, hne.symm, ↓reduceIte, hsymm]

/-- On a $d$-regular graph `L` with `1 ≤ d` and `1 ≤ k`, `classicalTokenMatrix L k` is
row-stochastic. -/
theorem isStochasticMatrix_classicalTokenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd : 1 ≤ d) (hk : 1 ≤ k) : IsStochasticMatrix (classicalTokenMatrix L k) := by
  refine ⟨fun s t ↦ by rw [classicalTokenMatrix_apply]; positivity, fun s ↦ ?_⟩
  have hden_pos : (0 : ℝ) < (classicalDirectedEdges L s.1).card := by
    rw [card_classicalDirectedEdges_of_isRegularOfDegree hreg, s.2]
    exact_mod_cast Nat.mul_pos hd hk
  simp only [classicalTokenMatrix_apply, ← Finset.sum_div, ← Nat.cast_sum]
  have hpart : (∑ t : {s : Finset V // s.card = k},
      ((classicalDirectedEdges L s.1).filter fun e ↦ exchangeUpdate s.1 e = t.1).card) =
      (classicalDirectedEdges L s.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨v, w⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      refine ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ?_⟩
      have hvw := (mem_classicalDirectedEdges_iff L s.1 (v, w)).mp h
      have hcard' : (exchangeUpdate s.1 (v, w)).card = k := by
        by_cases hws : w ∈ s.1
        · simp [exchangeUpdate, hws, s.2]
        · simp only [exchangeUpdate, hws, ↓reduceIte]
          exact card_insert_erase_of_mem_notMem s.2 hvw.1 hws
      exact ⟨⟨exchangeUpdate s.1 (v, w), hcard'⟩, h, rfl⟩
    · intro t₁ _ t₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e he₁ he₂; simp only [Finset.mem_filter] at he₁ he₂
      exact hne (Subtype.ext (he₁.2.symm.trans he₂.2))
  rw [hpart]; exact div_self hden_pos.ne'

/-- On a $d$-regular graph `L` with `1 ≤ d` and `1 ≤ k`, every column of
`classicalTokenMatrix L k` sums to $1$ (double stochasticity). -/
theorem col_sum_classicalTokenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (t : {s : Finset V // s.card = k}) :
    ∑ s : {s : Finset V // s.card = k}, classicalTokenMatrix L k s t = 1 := by
  have hsymm := isSymm_classicalTokenMatrix hreg k
  have hS := isStochasticMatrix_classicalTokenMatrix hreg hd hk
  calc ∑ s, classicalTokenMatrix L k s t
      = ∑ s, classicalTokenMatrix L k t s := Finset.sum_congr rfl fun s _ ↦ hsymm.apply t s
    _ = 1 := hS.row_sum t

/-- Uniform distribution $u_k(\mathfrak{v}) = 1 / \binom{|V|}{k}$ over $k$-element subsets. -/
noncomputable def uniformTokenDist (V : Type*) [Fintype V] (k : ℕ) :
    {s : Finset V // s.card = k} → ℝ :=
  fun _ ↦ 1 / ((Fintype.card V).choose k : ℝ)

lemma uniformTokenDist_def (V : Type*) [Fintype V] (k : ℕ) :
    uniformTokenDist V k = fun _ ↦ 1 / ((Fintype.card V).choose k : ℝ) := rfl

@[simp, grind =]
lemma uniformTokenDist_apply (V : Type*) [Fintype V] (k : ℕ)
    (s : {s : Finset V // s.card = k}) :
    uniformTokenDist V k s = 1 / ((Fintype.card V).choose k : ℝ) := rfl

/-- For `k ≤ Fintype.card V`, `uniformTokenDist V k` is a probability distribution on $k$-element
subsets of `V`. -/
theorem isProbDist_uniformTokenDist (V : Type*) [Fintype V] {k : ℕ} (hkn : k ≤ Fintype.card V) :
    IsProbDist (uniformTokenDist V k) := by
  classical
  have hchoose : (0 : ℝ) < (Fintype.card V).choose k := by exact_mod_cast Nat.choose_pos hkn
  refine ⟨fun _ ↦ one_div_nonneg.mpr hchoose.le, ?_⟩
  simp only [uniformTokenDist_def, Finset.sum_const, Finset.card_univ, card_kSubsets, nsmul_eq_mul]
  exact mul_one_div_cancel hchoose.ne'

/-- On a $d$-regular graph `L`, `uniformTokenDist V k` satisfies detailed balance with respect to
`classicalTokenMatrix L k`. -/
theorem isReversibleMeasure_classicalTokenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d) (k : ℕ) :
    IsReversibleMeasure (classicalTokenMatrix L k) (uniformTokenDist V k) := fun s t ↦ by
  simp only [uniformTokenDist_apply]; rw [(isSymm_classicalTokenMatrix hreg k).apply t s]

/-- On a $d$-regular graph `L` with `1 ≤ d` and `1 ≤ k`, `uniformTokenDist V k` is a stationary
measure of `classicalTokenMatrix L k`. -/
theorem isStationaryMeasure_classicalTokenMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd : 1 ≤ d) (hk : 1 ≤ k) :
    IsStationaryMeasure (classicalTokenMatrix L k) (uniformTokenDist V k) :=
  (isReversibleMeasure_classicalTokenMatrix hreg k).isStationaryMeasure
    (isStochasticMatrix_classicalTokenMatrix hreg hd hk)

private lemma classicalTokenMatrix_pos_of_swap {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd : 1 ≤ d) (hk : 1 ≤ k) {u w : {s : Finset V // s.card = k}} (huw : singleSwapStep L u w) :
    0 < classicalTokenMatrix L k u w := by
  classical
  have hne : u ≠ w := by
    intro rfl; obtain ⟨x, y, _, hsd⟩ := huw; rw [symmDiff_self, eq_comm] at hsd
    exact Finset.insert_ne_empty x {y} hsd
  have hex : ∃ x y : V, L.Adj x y ∧ symmDiff u.1 w.1 = {x, y} := huw
  rw [classicalTokenMatrix_eq_piecewise_of_isRegularOfDegree hreg u w,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hex h]
  exact one_div_pos.mpr (by exact_mod_cast Nat.mul_pos hd hk)

/-- On a connected $d$-regular graph `L` with `1 ≤ d` and `1 ≤ k ≤ Fintype.card V`,
`uniformTokenDist V k` is the unique stationary probability distribution of
`classicalTokenMatrix L k`. -/
theorem eq_uniformTokenDist_of_isStationaryMeasure_classicalTokenMatrix
    {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]
    (hL : L.Connected) {d k : ℕ} (hreg : L.IsRegularOfDegree d) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card V) {μ : {s : Finset V // s.card = k} → ℝ}
    (hμ_stat : IsStationaryMeasure (classicalTokenMatrix L k) μ) (hμ_prob : IsProbDist μ) :
    μ = uniformTokenDist V k := by
  classical
  have hS := isStochasticMatrix_classicalTokenMatrix hreg hd hk
  have hIrr : (classicalTokenMatrix L k).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hS.nonneg]
    intro s t; induction reflTransGen_singleSwapStep_of_connected hL s t with
    | refl =>
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [s.2]; exact hk)
      have hdeg_pos : 0 < (L.neighborFinset x).card := by
        rw [L.card_neighborFinset_eq_degree, hreg x]; exact hd
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hdeg_pos; rw [L.mem_neighborFinset] at hy
      by_cases hys : y ∈ s.1
      · have hedge : 0 < (L.induce (s.1 : Set V)).edgeFinset.card :=
          Finset.card_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr fun hbot ↦ by
            have hadj : (L.induce (s.1 : Set V)).Adj ⟨x, hx⟩ ⟨y, hys⟩ := hy
            rw [hbot] at hadj; exact hadj)
        have hpos : 0 < classicalTokenMatrix L k s s := by
          rw [classicalTokenMatrix_eq_piecewise_of_isRegularOfDegree hreg s s]
          simp only [↓reduceIte]
          exact div_pos (by exact_mod_cast (by omega :
            0 < 2 * (L.induce (s.1 : Set V)).edgeFinset.card))
            (by exact_mod_cast Nat.mul_pos hd hk)
        exact Matrix.hasAccess_of_pos hpos
      · let s' : {s : Finset V // s.card = k} :=
          ⟨insert y (s.1.erase x), card_insert_erase_of_mem_notMem s.2 hx hys⟩
        have hadj₁ : singleSwapStep L s s' := singleSwapStep_of_insert_erase hy hx hys rfl
        have hadj₂ : singleSwapStep L s' s := by
          simpa [singleSwapStep_iff, symmDiff_comm s'.1 s.1] using hadj₁
        exact (Matrix.hasAccess_of_pos (classicalTokenMatrix_pos_of_swap hreg hd hk hadj₁)).trans
          hS.nonneg (Matrix.hasAccess_of_pos (classicalTokenMatrix_pos_of_swap hreg hd hk hadj₂))
    | @tail u w _ huw ih =>
      exact ih.trans hS.nonneg
        (Matrix.hasAccess_of_pos (classicalTokenMatrix_pos_of_swap hreg hd hk huw))
  have hchoose : (0 : ℝ) < (Fintype.card V).choose k := by exact_mod_cast Nat.choose_pos hkn
  exact eq_of_isStationaryMeasure_of_isIrreducible hIrr
    (isStationaryMeasure_classicalTokenMatrix hreg hd hk) (isProbDist_uniformTokenDist V hkn)
    (fun _ ↦ one_div_pos.mpr hchoose) hμ_stat hμ_prob

end Papers.arxiv_2301_04367
