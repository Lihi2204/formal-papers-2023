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

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Token Graph Geometry, Subgraph Density, and Appendix Graph Results

This module formalizes the graph-theoretic foundations of token graphs $\mathfrak{L}_k$,
vertex-induced subgraph density, and the combinatorial results of Section 5 and Appendix B in
Jens Walter Fischer, *An MCMC sampling of densest $k$-sub-graphs of regular graphs with connected
complement graph* (`arXiv:2301.04367v1`), under standard Lean axioms.

## Main declarations

- **Induced subgraphs, density, and complement duality**:
  `tokenVerts`, `card_tokenVerts`, `inducedEdgeCount`, `subgraphDensity`, `inducedAvgDegree`,
  `IsDensestKSubgraph`, `IsLeastDenseKSubgraph`, `exists_isDensestKSubgraph`,
  `exists_isLeastDenseKSubgraph`, `inducedEdgeCount_add_compl`,
  `isDensestKSubgraph_iff_isLeastDenseKSubgraph_compl`.
- **The $k$-token graph $\mathfrak{L}_k$ and degree formulas**:
  `tokenGraph`, `tokenGraph_adj`, `tokenGraph_adj_iff_insert_erase`,
  `tokenGraphOneIso`, `tokenGraphComplSetIso`, `tokenGraphTopIsoJohnson`,
  `degree_tokenGraph_eq_card_interedges`, `degree_tokenGraph_add_twice_inducedEdgeCount`,
  `degree_tokenGraph_eq_real`, `degree_tokenGraph_le_mul_sub`, `degree_tokenGraph_le_mul`,
  `degree_tokenGraph_ge_of_le_edgeConnectivity`.
- **Connectedness, edge counts, and average-degree quotients**:
  `preconnected_tokenGraph`, `connected_tokenGraph`,
  `card_edgeFinset_tokenGraph_eq_mul_choose`, `card_edgeFinset_tokenGraph`,
  `avgDegree`, `avgDegree_eq_sum_degree_div`, `avgDegree_eq_of_isRegular`,
  `card_edgeFinset_tokenGraph_real_eq_mul_avgDegree`, `card_edgeFinset_tokenGraph_real`,
  `card_edgeFinset_tokenGraph_real_choose_sub_avgDegree`,
  `card_edgeFinset_tokenGraph_real_choose_sub`, `card_edgeFinset_tokenGraph_real_sub`,
  `avgDegree_tokenGraph_eq_avgDegree_mul`, `avgDegree_tokenGraph_div_mul_sub`,
  `avgDegree_div_card_sub_one_le`, `avgDegree_div_card_sub_one_eq_one_iff`,
  `avgDegree_tokenGraph`, `avgDegree_tokenGraph_div`, `avgDegree_div_card_sub_one_le_one`.
- **Vertex connectivity bounds and maximally connected $1$-token cases**:
  `not_preconnected_induce_compl_neighborSet`, `vertexConnectivity_le_minDegree`,
  `vertexConnectivity_tokenGraph_le_minDegree`, `vertexConnectivity_tokenGraph_one_eq_minDegree`,
  `vertexConnectivity_tokenGraph_top_one`, `isVertexConnected_two_cycleGraph`,
  `vertexConnectivity_cycleGraph`, `vertexConnectivity_tokenGraph_cycleGraph_one`.

## Source correspondence

- Section 1 (`montecarlo_PIDS.tex`): vertex-induced subgraph density `subgraphDensity`,
  average degree `inducedAvgDegree`, and densest-$k$-subgraph extremality `IsDensestKSubgraph`.
- Section 2 (`montecarlo_AAG.tex`): definition `\label{def:mathfrak_L_k}` (`tokenGraph`) and
  cut-edge characterization `degree_tokenGraph_eq_card_interedges`.
- Section 4 (`montecarlo_ALG.tex`): degree-density relation
  `degree_tokenGraph_add_twice_inducedEdgeCount` (`degree_tokenGraph_eq_real`) and complement
  duality `isDensestKSubgraph_iff_isLeastDenseKSubgraph_compl`.
- Section 5 (`montecarlo_Proofs.tex`): regularity upper bound `inducedAvgDegree_le_of_isRegular`
  and conditional cut lower bound `degree_tokenGraph_ge_of_le_edgeConnectivity`.
- Appendix B (`montecarlo_appendix.tex`):
  - Theorem `\label{thm:L_k_vertex_connectivity}`: sharp universal upper bound
    `vertexConnectivity_tokenGraph_le_minDegree`, neighborhood separation
    `not_preconnected_induce_compl_neighborSet`, and $k = 1$ equality on maximally
    vertex-connected graphs (`vertexConnectivity_tokenGraph_one_eq_minDegree`,
    `vertexConnectivity_tokenGraph_top_one`, `vertexConnectivity_tokenGraph_cycleGraph_one`).
  - Proposition `\label{prop:size_edge_set_E_k}` and `\label{eq:size_of_edge_set_L_k_short}`:
    vertex count `card_tokenVerts` and edge-set cardinalities
    `card_edgeFinset_tokenGraph_eq_mul_choose`, `card_edgeFinset_tokenGraph`,
    `card_edgeFinset_tokenGraph_real_eq_mul_avgDegree`, `card_edgeFinset_tokenGraph_real` (for all
    `1 ≤ k`), and the binomial-difference forms
    `card_edgeFinset_tokenGraph_real_choose_sub_avgDegree`,
    `card_edgeFinset_tokenGraph_real_choose_sub`, and `card_edgeFinset_tokenGraph_real_sub`
    (assuming `2 ≤ k` so `ℕ` subtraction `k - 2` matches integer $\binom{\bar{n}-2}{k-2}$).
  - Proposition `\label{prop:average_degree_quotient_upper_bound}` and
    `\label{eq:expression_quotient_average_degree}`: average degree `avgDegree`,
    `avgDegree_eq_sum_degree_div`, `avgDegree_tokenGraph_eq_avgDegree_mul`,
    `avgDegree_tokenGraph_div_mul_sub`, `avgDegree_div_card_sub_one_le`,
    `avgDegree_div_card_sub_one_eq_one_iff`, and regular specializations `avgDegree_tokenGraph`,
    `avgDegree_tokenGraph_div`, `avgDegree_div_card_sub_one_le_one`.

## Formalization Notes

- **Appendix vertex connectivity**: the equality
  $\kappa(\mathfrak{L}_k) = \min_{\mathfrak{v} \in \mathfrak{V}_k} \mathrm{deg}_k(\mathfrak{v})$
  need not hold for arbitrary connected graphs (even $3$-regular graphs with connected
  complement); this module proves the universal upper bound
  $\kappa(\mathfrak{L}_k) \le \min_{\mathfrak{v}} \mathrm{deg}_k(\mathfrak{v})$, shows that
  deleting the open neighborhood of any non-universal token configuration disconnects
  $\mathfrak{L}_k$, and establishes equality at $k = 1$ whenever $\kappa(L) = \delta(L)$
  (including complete graphs and cycles), while explicit finite counterexamples for $k = 1$ and
  $k = 2$ are formalized in the companion examples module.
- **Cut lower bound in Section 5**: the lower bound $\mathrm{deg}_k(\mathfrak{v}) \ge \bar{d}$ on
  a $\bar{d}$-regular graph requires edge connectivity $\lambda(L) \ge \bar{d}$
  (`degree_tokenGraph_ge_of_le_edgeConnectivity`); explicit $3$-regular counterexamples with
  connected complement where a cut has size $2 < 3$ are formalized in the companion examples
  module.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2301_04367

/-! ### 1. Token Vertices, Induced Subgraphs, Density, and Complement Duality -/

section DensityAndSubgraphs

/-- The set of `k`-element vertex subsets of `V`, serving as the vertex set `\mathfrak{V}_k` of
the `k`-token graph `\mathfrak{L}_k`. -/
abbrev tokenVerts (V : Type*) (k : ℕ) : Type _ :=
  {s : Finset V // s.card = k}

/-- Definitional unfolding of `tokenVerts`. -/
theorem tokenVerts_def (V : Type*) (k : ℕ) :
    tokenVerts V k = {s : Finset V // s.card = k} :=
  rfl

/-- On a finite vertex type `V`, the number of `k`-element vertex subsets equals
`(Fintype.card V).choose k`. -/
theorem card_tokenVerts (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (tokenVerts V k) = (Fintype.card V).choose k := by
  classical
  let e : tokenVerts V k ≃ (Finset.univ : Finset V).powersetCard k :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Number of edges in the vertex-induced subgraph `L[s]`. -/
def inducedEdgeCount {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) : ℕ :=
  (L.induce (s : Set V)).edgeFinset.card

/-- Definitional unfolding of `inducedEdgeCount`. -/
theorem inducedEdgeCount_def {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    inducedEdgeCount L s = (L.induce (s : Set V)).edgeFinset.card :=
  rfl

/-- Handshaking identity on the vertex-induced subgraph `L[s]`: twice the induced edge count equals
the sum of induced vertex degrees over `s`. -/
theorem two_mul_inducedEdgeCount_eq_sum_degree {V : Type*} (L : SimpleGraph V)
    [DecidableRel L.Adj] (s : Finset V) :
    2 * inducedEdgeCount L s = ∑ v : s, (L.induce (s : Set V)).degree v :=
  (L.induce (s : Set V)).sum_degrees_eq_twice_card_edges.symm

/-- Twice the induced edge count of `s` equals the number of ordered adjacent pairs in `s × s`. -/
theorem two_mul_inducedEdgeCount_eq_card_interedges {V : Type*}
    (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    2 * inducedEdgeCount L s = (L.interedges s s).card := by
  classical
  rw [inducedEdgeCount_def, (L.induce (s : Set V)).two_mul_card_edgeFinset]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
    (fun p hp ↦ L.mk_mem_interedges_iff.mpr ⟨p.1.2, p.2.2, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
    fun p hp ↦ ?_
  obtain ⟨hp1, hp2, hadj⟩ := L.mem_interedges_iff.mp hp
  exact ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- Induced subgraph density `\rho(s) = |E_s| / |s|`. -/
noncomputable def subgraphDensity {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    (s : Finset V) : ℝ :=
  (inducedEdgeCount L s : ℝ) / (s.card : ℝ)

/-- Definitional unfolding of `subgraphDensity`. -/
theorem subgraphDensity_def {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    subgraphDensity L s = (inducedEdgeCount L s : ℝ) / (s.card : ℝ) :=
  rfl

/-- Subgraph density is nonnegative. -/
theorem subgraphDensity_nonneg {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    (s : Finset V) : 0 ≤ subgraphDensity L s := by
  rw [subgraphDensity_def]
  positivity

/-- On any nonempty subset `s`, `subgraphDensity L s ≤ (s.card - 1 : ℝ) / 2`. -/
theorem subgraphDensity_le {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj] {s : Finset V}
    (hs : s.Nonempty) : subgraphDensity L s ≤ (s.card - 1 : ℝ) / 2 := by
  have hle : inducedEdgeCount L s ≤ s.card.choose 2 := by
    rw [inducedEdgeCount_def]
    simpa [Fintype.card_coe] using (L.induce (s : Set V)).card_edgeFinset_le_card_choose_two
  have hchoose : (s.card.choose 2 : ℝ) = (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h1 : 1 ≤ s.card := hs.card_pos
    have heven : 2 ∣ s.card * (s.card - 1) := (Nat.even_mul_pred_self s.card).two_dvd
    have hr : ((s.card * (s.card - 1) / 2 : ℕ) : ℝ) =
        ((s.card * (s.card - 1) : ℕ) : ℝ) / 2 :=
      Nat.cast_div heven (by norm_num)
    rw [hr, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have hs0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [subgraphDensity_def, div_le_div_iff₀ hs0 (by norm_num : (0 : ℝ) < 2)]
  have hleR : (inducedEdgeCount L s : ℝ) ≤ (s.card.choose 2 : ℝ) := by exact_mod_cast hle
  linarith [hchoose]

/-- Average degree of the vertex-induced subgraph `L[s]`: `avg deg(L_s) = 2 * \rho(s)`. -/
noncomputable def inducedAvgDegree {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    (s : Finset V) : ℝ :=
  (2 * (inducedEdgeCount L s : ℝ)) / (s.card : ℝ)

/-- Definitional unfolding of `inducedAvgDegree`. -/
theorem inducedAvgDegree_def {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj] (s : Finset V) :
    inducedAvgDegree L s = (2 * (inducedEdgeCount L s : ℝ)) / (s.card : ℝ) :=
  rfl

/-- `inducedAvgDegree L s = 2 * subgraphDensity L s`. -/
theorem inducedAvgDegree_eq_two_mul_subgraphDensity {V : Type*} (L : SimpleGraph V)
    [DecidableRel L.Adj] (s : Finset V) :
    inducedAvgDegree L s = 2 * subgraphDensity L s := by
  rw [inducedAvgDegree_def, subgraphDensity_def, mul_div_assoc']

/-- `inducedAvgDegree L s` equals the average of vertex degrees in `L[s]`. -/
theorem inducedAvgDegree_eq_sum_degree_div {V : Type*} (L : SimpleGraph V)
    [DecidableRel L.Adj] (s : Finset V) :
    inducedAvgDegree L s =
      (∑ v : s, ((L.induce (s : Set V)).degree v : ℝ)) / (s.card : ℝ) := by
  rw [inducedAvgDegree_def]
  congr 1
  exact_mod_cast two_mul_inducedEdgeCount_eq_sum_degree L s

/-- If `L` is `d`-regular, then `inducedAvgDegree L s ≤ d` for any `s`. -/
theorem inducedAvgDegree_le_of_isRegular {V : Type*} [Fintype V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d) (s : Finset V) :
    inducedAvgDegree L s ≤ d := by
  rw [inducedAvgDegree_eq_sum_degree_div]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hs0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    rw [div_le_iff₀ hs0]
    have hdeg : ∀ v : s, (L.induce (s : Set V)).degree v ≤ d := by
      intro v
      rw [← hreg.degree_eq v.1, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
      intro w hw
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
      simpa [SimpleGraph.mem_neighborFinset] using hw
    have hsum : ∑ v : s, ((L.induce (s : Set V)).degree v : ℝ) ≤
        ∑ _v : s, (d : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hdeg v
    simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_coe, mul_comm] using hsum

/-- A `k`-subset `s` induces a densest `k`-subgraph of `L` if `s.card = k` and every
`k`-subset has density at most `subgraphDensity L s`. -/
def IsDensestKSubgraph {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    (k : ℕ) (s : Finset V) : Prop :=
  s.card = k ∧ ∀ t : Finset V, t.card = k → subgraphDensity L t ≤ subgraphDensity L s

/-- A `k`-subset `s` induces a least dense `k`-subgraph of `L` if `s.card = k` and
`subgraphDensity L s ≤ subgraphDensity L t` for every `k`-subset `t`. -/
def IsLeastDenseKSubgraph {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    (k : ℕ) (s : Finset V) : Prop :=
  s.card = k ∧ ∀ t : Finset V, t.card = k → subgraphDensity L s ≤ subgraphDensity L t

/-- For `1 ≤ k`, `IsDensestKSubgraph L k s` is equivalent to maximizing `inducedEdgeCount L`
among `k`-subsets. -/
theorem isDensestKSubgraph_iff_edgeCount {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    {k : ℕ} (hk : 1 ≤ k) (s : Finset V) :
    IsDensestKSubgraph L k s ↔
      s.card = k ∧ ∀ t : Finset V, t.card = k → inducedEdgeCount L t ≤ inducedEdgeCount L s := by
  refine and_congr_right fun hs ↦ forall₂_congr fun t ht ↦ ?_
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [subgraphDensity_def, subgraphDensity_def, hs, ht, div_le_div_iff_of_pos_right hk0]
  exact Nat.cast_le

/-- For `1 ≤ k`, `IsLeastDenseKSubgraph L k s` is equivalent to minimizing `inducedEdgeCount L`
among `k`-subsets. -/
theorem isLeastDenseKSubgraph_iff_edgeCount {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    {k : ℕ} (hk : 1 ≤ k) (s : Finset V) :
    IsLeastDenseKSubgraph L k s ↔
      s.card = k ∧ ∀ t : Finset V, t.card = k → inducedEdgeCount L s ≤ inducedEdgeCount L t := by
  refine and_congr_right fun hs ↦ forall₂_congr fun t ht ↦ ?_
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [subgraphDensity_def, subgraphDensity_def, hs, ht, div_le_div_iff_of_pos_right hk0]
  exact Nat.cast_le

/-- On a finite vertex type with `k ≤ Fintype.card V`, there exists a densest `k`-subgraph. -/
theorem exists_isDensestKSubgraph {V : Type*} [Fintype V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ s : Finset V, IsDensestKSubgraph L k s := by
  classical
  let P := (Finset.univ : Finset V).powersetCard k
  have hP : P.Nonempty := by
    obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hk)
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
  obtain ⟨s, hsP, hmax⟩ := P.exists_max_image (subgraphDensity L) hP
  refine ⟨s, (Finset.mem_powersetCard.mp hsP).2, fun t ht ↦ ?_⟩
  exact hmax t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩)

/-- On a finite vertex type with `k ≤ Fintype.card V`, there exists a least dense `k`-subgraph. -/
theorem exists_isLeastDenseKSubgraph {V : Type*} [Fintype V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ s : Finset V, IsLeastDenseKSubgraph L k s := by
  classical
  let P := (Finset.univ : Finset V).powersetCard k
  have hP : P.Nonempty := by
    obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hk)
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
  obtain ⟨s, hsP, hmin⟩ := P.exists_min_image (subgraphDensity L) hP
  refine ⟨s, (Finset.mem_powersetCard.mp hsP).2, fun t ht ↦ ?_⟩
  exact hmin t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩)

/-- For any `s : Finset V`, the induced edge counts of `L` and `Lᶜ` on `s` sum to
`s.card.choose 2`. -/
theorem inducedEdgeCount_add_compl {V : Type*} (L : SimpleGraph V) [DecidableRel L.Adj]
    [DecidableRel Lᶜ.Adj] (s : Finset V) :
    inducedEdgeCount L s + inducedEdgeCount Lᶜ s = s.card.choose 2 := by
  classical
  have hdisj : Disjoint (L.induce (s : Set V)).edgeFinset (Lᶜ.induce (s : Set V)).edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset, disjoint_iff_inf_le]
    intro ⟨u, hu⟩ ⟨v, hv⟩ h
    rcases h with ⟨h1, h2⟩
    exact h2.2 h1
  have hunion : (L.induce (s : Set V)).edgeFinset ∪ (Lᶜ.induce (s : Set V)).edgeFinset =
      (⊤ : SimpleGraph s).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj, SimpleGraph.compl_adj, SimpleGraph.top_adj, ne_eq, Subtype.ext_iff]
      by_cases hne : (u : V) = (v : V)
      · simp [hne]
      · simp only [hne, not_false_eq_true, true_and, iff_true]
        exact em (L.Adj u v)
  rw [inducedEdgeCount_def, inducedEdgeCount_def,
    ← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

/-- Complement duality: for `1 ≤ k`, a `k`-subset `s` induces a densest `k`-subgraph of `L` iff
it induces a least dense `k`-subgraph of `Lᶜ`. -/
theorem isDensestKSubgraph_iff_isLeastDenseKSubgraph_compl {V : Type*} (L : SimpleGraph V)
    [DecidableRel L.Adj] [DecidableRel Lᶜ.Adj] {k : ℕ} (hk : 1 ≤ k) (s : Finset V) :
    IsDensestKSubgraph L k s ↔ IsLeastDenseKSubgraph Lᶜ k s := by
  rw [isDensestKSubgraph_iff_edgeCount L hk, isLeastDenseKSubgraph_iff_edgeCount Lᶜ hk]
  refine and_congr_right fun hs ↦ forall₂_congr fun t ht ↦ ?_
  have hs_sum := inducedEdgeCount_add_compl L s
  have ht_sum := inducedEdgeCount_add_compl L t
  rw [hs] at hs_sum
  rw [ht] at ht_sum
  omega

end DensityAndSubgraphs

/-! ### 2. The k-Token Graph L_k, Canonical Isomorphisms, and Cut-Edge Degree -/

section TokenGraphDefinition

/-- The `k`-token graph `\mathfrak{L}_k` of a simple graph `L`: vertices are `k`-element subsets
of `V`, and `s` and `t` are adjacent iff `s.1 ∆ t.1 = {u, v}` for some edge `L.Adj u v`. -/
def tokenGraph {V : Type*} (L : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    SimpleGraph (tokenVerts V k) where
  Adj s t := ∃ u v : V, L.Adj u v ∧ symmDiff s.1 t.1 = {u, v}
  symm.symm _ _ := fun ⟨u, v, huv, hsd⟩ ↦ ⟨u, v, huv, by rw [symmDiff_comm]; exact hsd⟩
  loopless := ⟨fun s ⟨u, v, _, hsd⟩ ↦ by
    rw [symmDiff_self, Finset.bot_eq_empty] at hsd
    have hmem : u ∈ (∅ : Finset V) := by
      rw [hsd]
      exact Finset.mem_insert_self u {v}
    exact Finset.notMem_empty u hmem⟩

/-- Definitional unfolding of `tokenGraph` adjacency. -/
theorem tokenGraph_def {V : Type*} (L : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    (tokenGraph L k).Adj = fun s t ↦ ∃ u v : V, L.Adj u v ∧ symmDiff s.1 t.1 = {u, v} :=
  rfl

/-- Adjacency characterization for `tokenGraph L k`. -/
@[simp, grind =]
theorem tokenGraph_adj {V : Type*} (L : SimpleGraph V) [DecidableEq V] {k : ℕ}
    (s t : tokenVerts V k) :
    (tokenGraph L k).Adj s t ↔ ∃ u v : V, L.Adj u v ∧ symmDiff s.1 t.1 = {u, v} :=
  Iff.rfl

/-- Swap characterization of adjacency in `tokenGraph L k`: `s` and `t` are adjacent iff `t` is
obtained from `s` by sliding one token along an edge `L.Adj u v` with `u ∈ s.1` and
`v ∉ s.1`. -/
theorem tokenGraph_adj_iff_insert_erase {V : Type*} (L : SimpleGraph V) [DecidableEq V] {k : ℕ}
    (s t : tokenVerts V k) :
    (tokenGraph L k).Adj s t ↔
      ∃ u ∈ s.1, ∃ v ∉ s.1, L.Adj u v ∧ t.1 = insert v (s.1.erase u) := by
  constructor
  · rintro ⟨u, v, huv, hsd⟩
    have hu_mem : u ∈ symmDiff s.1 t.1 := by rw [hsd]; simp
    have hv_mem : v ∈ symmDiff s.1 t.1 := by rw [hsd]; simp
    have hcard : (symmDiff s.1 t.1).card = 2 := by
      rw [hsd, Finset.card_pair huv.ne]
    have hs_diff : (s.1 \ t.1).card = (t.1 \ s.1).card := by
      have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
      have h2 := Finset.card_sdiff_add_card_inter t.1 s.1
      rw [Finset.inter_comm t.1 s.1] at h2
      omega
    have hdisj : Disjoint (s.1 \ t.1) (t.1 \ s.1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hcard_sum : (s.1 \ t.1).card + (t.1 \ s.1).card = 2 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.symmDiff_def, hcard]
    have hc1 : (s.1 \ t.1).card = 1 := by omega
    have hc2 : (t.1 \ s.1).card = 1 := by omega
    have hmem_case : (u ∈ s.1 ∧ u ∉ t.1 ∧ v ∈ t.1 ∧ v ∉ s.1) ∨
        (v ∈ s.1 ∧ v ∉ t.1 ∧ u ∈ t.1 ∧ u ∉ s.1) := by
      rw [Finset.mem_symmDiff] at hu_mem hv_mem
      rcases hu_mem with ⟨hus, hut⟩ | ⟨hut, hus⟩ <;> rcases hv_mem with ⟨hvs, hvt⟩ | ⟨hvt, hvs⟩
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
        have huw : u = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨hus, hut⟩)
        have hvw : v = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨hvs, hvt⟩)
        exact absurd (huw.trans hvw.symm) huv.ne
      · exact Or.inl ⟨hus, hut, hvt, hvs⟩
      · exact Or.inr ⟨hvs, hvt, hut, hus⟩
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc2
        have huw : u = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨hut, hus⟩)
        have hvw : v = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨hvt, hvs⟩)
        exact absurd (huw.trans hvw.symm) huv.ne
    suffices ∀ a b : V, a ∈ s.1 → a ∉ t.1 → b ∈ t.1 → b ∉ s.1 → L.Adj a b →
        t.1 = insert b (s.1.erase a) by
      rcases hmem_case with ⟨hus, hut, hvt, hvs⟩ | ⟨hvs, hvt, hut, hus⟩
      · exact ⟨u, hus, v, hvs, huv, this u v hus hut hvt hvs huv⟩
      · exact ⟨v, hvs, u, hus, huv.symm, this v u hvs hvt hut hus huv.symm⟩
    intro a b has hat hbt hbs _
    have hss : s.1 \ t.1 = {a} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      exact (Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨has, hat⟩)) ▸ hw
    have hts : t.1 \ s.1 = {b} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc2
      exact (Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨hbt, hbs⟩)) ▸ hw
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxs : x ∈ s.1
      · exact Or.inr ⟨fun hxa ↦ hat (hxa ▸ hx), hxs⟩
      · exact Or.inl (Finset.mem_singleton.mp (hts ▸ Finset.mem_sdiff.mpr ⟨hx, hxs⟩))
    · rintro (rfl | ⟨hne, hxs⟩)
      · exact hbt
      · by_contra hxt
        exact hne (Finset.mem_singleton.mp (hss ▸ Finset.mem_sdiff.mpr ⟨hxs, hxt⟩))
  · rintro ⟨u, hus, v, hvs, huv, hteq⟩
    refine ⟨u, v, huv, ?_⟩
    rw [hteq]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (⟨hxs, hnot⟩ | ⟨(rfl | ⟨hne, hxs⟩), hns⟩)
      · push Not at hnot
        have hxu : x = u := by by_contra hxne; exact (hnot.2 hxne) hxs
        simp [hxu]
      · simp
      · exact absurd hxs hns
    · rintro (rfl | h)
      · exact Or.inl ⟨hus, fun hh ↦ hh.elim huv.ne (fun h' ↦ h'.1 rfl)⟩
      · rw [Finset.mem_singleton] at h; subst h
        exact Or.inr ⟨Or.inl rfl, hvs⟩

/-- Decidability of adjacency in `tokenGraph L k` when `L.Adj` is decidable. -/
instance instDecidableRelTokenGraphAdj {V : Type*} (L : SimpleGraph V) [DecidableEq V]
    [DecidableRel L.Adj] (k : ℕ) : DecidableRel (tokenGraph L k).Adj :=
  fun s t ↦ decidable_of_iff
    (∃ u ∈ s.1, ∃ v ∈ t.1 \ s.1, L.Adj u v ∧ t.1 = insert v (s.1.erase u))
    (by
      rw [tokenGraph_adj_iff_insert_erase]
      refine ⟨fun ⟨u, hus, v, hvts, huv, hteq⟩ ↦ ?_,
        fun ⟨u, hus, v, hvs, huv, hteq⟩ ↦ ?_⟩
      · have hv := Finset.mem_sdiff.mp hvts
        exact ⟨u, hus, v, hv.2, huv, hteq⟩
      · have hvt : v ∈ t.1 := by rw [hteq]; exact Finset.mem_insert_self _ _
        exact ⟨u, hus, v, Finset.mem_sdiff.mpr ⟨hvt, hvs⟩, huv, hteq⟩)

/-- Canonical graph isomorphism `tokenGraph L 1 ≃g L`. -/
noncomputable def tokenGraphOneIso {V : Type*} (L : SimpleGraph V) [DecidableEq V] :
    tokenGraph L 1 ≃g L where
  toFun s := (Finset.card_eq_one.mp s.2).choose
  invFun v := ⟨{v}, Finset.card_singleton v⟩
  left_inv s := Subtype.ext (Finset.card_eq_one.mp s.2).choose_spec.symm
  right_inv v := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
  map_rel_iff' {s t} := by
    let a := (Finset.card_eq_one.mp s.2).choose
    let b := (Finset.card_eq_one.mp t.2).choose
    have hsa : s.1 = {a} := (Finset.card_eq_one.mp s.2).choose_spec
    have htb : t.1 = {b} := (Finset.card_eq_one.mp t.2).choose_spec
    change L.Adj a b ↔ (tokenGraph L 1).Adj s t
    rw [tokenGraph_adj_iff_insert_erase]
    constructor
    · intro hadj
      refine ⟨a, by rw [hsa]; exact Finset.mem_singleton_self _,
        b, by rw [hsa, Finset.mem_singleton]; exact hadj.ne', hadj, ?_⟩
      rw [htb, hsa, Finset.erase_singleton, Finset.insert_empty]
    · rintro ⟨u, hus, v, -, huv, hteq⟩
      rw [hsa, Finset.mem_singleton] at hus
      subst hus
      rw [hsa, Finset.erase_singleton, Finset.insert_empty] at hteq
      have hvt : v = b := Finset.singleton_injective (hteq.symm.trans htb)
      rwa [← hvt]

/-- Inverse action of `tokenGraphOneIso` sending a vertex `v` to the singleton `{v}`. -/
@[simp]
theorem tokenGraphOneIso_symm_apply {V : Type*} (L : SimpleGraph V) [DecidableEq V] (v : V) :
    (tokenGraphOneIso L).symm v = ⟨{v}, Finset.card_singleton v⟩ :=
  rfl

/-- Action of `tokenGraphOneIso` on a singleton token configuration `{v}`. -/
@[simp]
theorem tokenGraphOneIso_apply_singleton {V : Type*} (L : SimpleGraph V) [DecidableEq V]
    (v : V) (h : ({v} : Finset V).card = 1) :
    tokenGraphOneIso L ⟨{v}, h⟩ = v :=
  (tokenGraphOneIso L).apply_symm_apply v

/-- Complement-set symmetry `tokenGraph L k ≃g tokenGraph L (Fintype.card V - k)` via `s ↦ sᶜ`. -/
def tokenGraphComplSetIso {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    tokenGraph L k ≃g tokenGraph L (Fintype.card V - k) where
  toFun s := ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]⟩
  invFun s := ⟨s.1ᶜ, by
    rw [Finset.card_compl, s.2]
    exact Nat.sub_sub_self hk⟩
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv s := Subtype.ext (compl_compl s.1)
  map_rel_iff' {s t} := by
    change (tokenGraph L (Fintype.card V - k)).Adj ⟨s.1ᶜ, _⟩ ⟨t.1ᶜ, _⟩ ↔ (tokenGraph L k).Adj s t
    simp only [tokenGraph_adj, compl_symmDiff_compl]

/-- Underlying finset of `tokenGraphComplSetIso L hk s` is the complement `s.1ᶜ`. -/
@[simp]
theorem tokenGraphComplSetIso_apply_val {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) (s : tokenVerts V k) :
    (tokenGraphComplSetIso L hk s).1 = s.1ᶜ :=
  rfl

/-- For `1 ≤ k`, the `k`-token graph of the complete graph `⊤` is canonically isomorphic to the
Johnson graph `SimpleGraph.johnsonGraph V k`. -/
def tokenGraphTopIsoJohnson (V : Type*) [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    tokenGraph (⊤ : SimpleGraph V) k ≃g SimpleGraph.johnsonGraph V k where
  toEquiv := Equiv.refl (tokenVerts V k)
  map_rel_iff' {s t} := by
    change (SimpleGraph.johnsonGraph V k).Adj s t ↔ (tokenGraph (⊤ : SimpleGraph V) k).Adj s t
    rw [SimpleGraph.johnsonGraph_adj, tokenGraph_adj_iff_insert_erase]
    constructor
    · intro hcard
      have hss : s.1 ∩ t.1 ⊂ s.1 := by
        rw [Finset.ssubset_iff_of_subset Finset.inter_subset_left]
        by_contra! hnot
        have heq : s.1 ∩ t.1 = s.1 :=
          Finset.Subset.antisymm Finset.inter_subset_left fun x hx ↦ hnot x hx
        rw [heq, s.2] at hcard
        omega
      obtain ⟨u, hus, hut⟩ := (Finset.ssubset_iff_of_subset Finset.inter_subset_left).mp hss
      have hunt : u ∉ t.1 := fun h ↦ hut (Finset.mem_inter.mpr ⟨hus, h⟩)
      have hst : s.1 ∩ t.1 = s.1.erase u := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.mem_erase.mpr ⟨fun hxu ↦ hunt (hxu ▸ hx.2), hx.1⟩
        · rw [Finset.card_erase_of_mem hus, s.2]
          omega
      have hts : s.1 ∩ t.1 ⊂ t.1 := by
        rw [Finset.ssubset_iff_of_subset Finset.inter_subset_right]
        by_contra! hnot
        have heq : s.1 ∩ t.1 = t.1 :=
          Finset.Subset.antisymm Finset.inter_subset_right fun x hx ↦ hnot x hx
        rw [heq, t.2] at hcard
        omega
      obtain ⟨v, hvt, hvs⟩ := (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mp hts
      have hvns : v ∉ s.1 := fun hv ↦ hvs (Finset.mem_inter.mpr ⟨hv, hvt⟩)
      have huv : u ≠ v := fun heq ↦ hvns (heq ▸ hus)
      refine ⟨u, hus, v, hvns, huv, ?_⟩
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvt
        · have hx' : x ∈ s.1 ∩ t.1 := hst ▸ hx
          exact (Finset.mem_inter.mp hx').2
      · rw [Finset.card_insert_of_notMem (fun h ↦ hvns (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hus, s.2, t.2]
        omega
    · rintro ⟨u, hus, v, hvs, -, hteq⟩
      have hinter : s.1 ∩ t.1 = s.1.erase u := by
        rw [hteq]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxs, rfl | ⟨hne, _⟩⟩
          · exact absurd hxs hvs
          · exact ⟨hne, hxs⟩
        · rintro ⟨hne, hxs⟩
          exact ⟨hxs, Or.inr ⟨hne, hxs⟩⟩
      rw [hinter, Finset.card_erase_of_mem hus, s.2]
      omega

/-- The degree of a vertex `s` in `tokenGraph L k` equals the number of cut edges `(u, v)` in
`L.interedges s.1 s.1ᶜ`. -/
theorem degree_tokenGraph_eq_card_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) (s : tokenVerts V k) :
    (tokenGraph L k).degree s = (L.interedges s.1 s.1ᶜ).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun p hp ↦ ⟨insert p.2 (s.1.erase p.1), by
      obtain ⟨hp1, hp2, -⟩ := L.mem_interedges_iff.mp hp
      rw [Finset.card_insert_of_notMem (fun h ↦ Finset.mem_compl.mp hp2
        (Finset.mem_of_mem_erase h)), Finset.card_erase_add_one hp1, s.2]⟩)
    (fun p hp ↦ by
      obtain ⟨hp1, hp2, hadj⟩ := L.mem_interedges_iff.mp hp
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((tokenGraph_adj_iff_insert_erase L s _).mpr ⟨p.1, hp1, p.2, Finset.mem_compl.mp hp2,
          hadj, rfl⟩))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      obtain ⟨hp₁1, hp₁2, -⟩ := L.mem_interedges_iff.mp hp₁
      obtain ⟨hp₂1, hp₂2, -⟩ := L.mem_interedges_iff.mp hp₂
      have hset : insert p₁.2 (s.1.erase p₁.1) = insert p₂.2 (s.1.erase p₂.1) :=
        congrArg Subtype.val heq
      have h2 : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ insert p₂.2 (s.1.erase p₂.1) := hset ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd (Finset.mem_of_mem_erase h) (Finset.mem_compl.mp hp₁2)
      have h1 : p₁.1 = p₂.1 := by
        by_contra hne
        have hmem : p₁.1 ∈ insert p₁.2 (s.1.erase p₁.1) :=
          hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hp₁1⟩)
        rcases Finset.mem_insert.mp hmem with h | h
        · exact Finset.mem_compl.mp hp₁2 (h ▸ hp₁1)
        · exact (Finset.mem_erase.mp h).1 rfl
      exact Prod.ext h1 h2)
    (fun t ht ↦ by
      obtain ⟨u, hus, v, hvs, hadj, hteq⟩ :=
        (tokenGraph_adj_iff_insert_erase L s t).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp ht)
      exact ⟨(u, v), L.mk_mem_interedges_iff.mpr ⟨hus, Finset.mem_compl.mpr hvs, hadj⟩,
        Subtype.ext hteq.symm⟩)

/-- Cut-degree identity on a `d`-regular graph `L`:
`(tokenGraph L k).degree s + 2 * inducedEdgeCount L s.1 = k * d`. -/
theorem degree_tokenGraph_add_twice_inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (k : ℕ) (s : tokenVerts V k) :
    (tokenGraph L k).degree s + 2 * inducedEdgeCount L s.1 = k * d := by
  rw [degree_tokenGraph_eq_card_interedges, two_mul_inducedEdgeCount_eq_card_interedges]
  have hdisj := L.interedges_disjoint_right s.1 (disjoint_compl_right : Disjoint s.1 s.1ᶜ)
  rw [← Finset.card_union_of_disjoint hdisj.symm]
  have hunion : L.interedges s.1 s.1ᶜ ∪ L.interedges s.1 s.1 = L.interedges s.1 Finset.univ := by
    ext p
    simp only [Finset.mem_union, SimpleGraph.mem_interedges_iff, Finset.mem_compl,
      Finset.mem_univ, true_and]
    tauto
  rw [hunion, SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]
  have hrow : ∀ u ∈ s.1, ∑ v : V, (if L.Adj u v then 1 else 0) = d := by
    intro u _
    have hdeg := hreg.degree_eq u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter] at hdeg
    simpa using hdeg
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, s.2, smul_eq_mul]

/-- Real-valued degree identity on a `d`-regular graph `L`:
`((tokenGraph L k).degree s : ℝ) = (k : ℝ) * ((d : ℝ) - inducedAvgDegree L s.1)`. -/
theorem degree_tokenGraph_eq_real {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (k : ℕ) (s : tokenVerts V k) :
    ((tokenGraph L k).degree s : ℝ) = (k : ℝ) * ((d : ℝ) - inducedAvgDegree L s.1) := by
  have h := degree_tokenGraph_add_twice_inducedEdgeCount L hreg k s
  have hR : ((tokenGraph L k).degree s : ℝ) + 2 * (inducedEdgeCount L s.1 : ℝ) =
      (k : ℝ) * (d : ℝ) := by
    exact_mod_cast h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hdeg : (tokenGraph L 0).degree s = 0 := by
      have hk' := h
      omega
    simp [hdeg]
  · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [inducedAvgDegree_def, s.2]
    field_simp
    linarith

/-- Trivial upper bound on token-graph degrees: `(tokenGraph L k).degree s ≤ k * (card V - k)`. -/
theorem degree_tokenGraph_le_mul_sub {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) (s : tokenVerts V k) :
    (tokenGraph L k).degree s ≤ k * (Fintype.card V - k) := by
  rw [degree_tokenGraph_eq_card_interedges]
  refine (L.card_interedges_le_mul s.1 s.1ᶜ).trans_eq ?_
  rw [s.2, Finset.card_compl, s.2]

/-- Regularity upper bound on token-graph degrees: `(tokenGraph L k).degree s ≤ k * d`. -/
theorem degree_tokenGraph_le_mul {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (k : ℕ) (s : tokenVerts V k) :
    (tokenGraph L k).degree s ≤ k * d := by
  linarith [degree_tokenGraph_add_twice_inducedEdgeCount L hreg k s]

private lemma exists_cross_edge_of_walk {V : Type*} {L : SimpleGraph V} {s : Finset V}
    {u v : V} (w : L.Walk u v) (hu : u ∈ s) (hv : v ∉ s) :
    ∃ a b : V, L.Adj a b ∧ a ∈ s ∧ b ∉ s ∧ s(a, b) ∈ w.edges := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ s
    · obtain ⟨a, b, hab, has, hbs, hmem⟩ := ih hy hv
      exact ⟨a, b, hab, has, hbs, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨x, y, hxy, hu, hy, List.mem_cons_self⟩

/-- If the edge connectivity of `L` is at least `d`, then every cut `(s.1, s.1ᶜ)` with
`1 ≤ k < Fintype.card V` has at least `d` cut edges, so `(tokenGraph L k).degree s ≥ d`. -/
theorem degree_tokenGraph_ge_of_le_edgeConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ}
    (hconn : (d : ℕ∞) ≤ L.edgeConnectivity) (hk1 : 1 ≤ k) (hkn : k < Fintype.card V)
    (s : tokenVerts V k) : d ≤ (tokenGraph L k).degree s := by
  classical
  rw [degree_tokenGraph_eq_card_interedges]
  have hs_ne : s.1.Nonempty := Finset.card_pos.mp (by omega)
  have hsc_ne : s.1ᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl, s.2]; omega)
  obtain ⟨u, hu⟩ := hs_ne
  obtain ⟨v, hv⟩ := hsc_ne
  let F : Finset (Sym2 V) :=
    Finset.image (fun p : V × V ↦ s(p.1, p.2)) (L.interedges s.1 s.1ᶜ)
  have hF_card : F.card ≤ (L.interedges s.1 s.1ᶜ).card := Finset.card_image_le
  by_contra! hlt
  have hF_encard : (F : Set (Sym2 V)).encard < (d : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hF_card.trans_lt hlt
  have hreach := (SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mpr hconn u v) hF_encard
  obtain ⟨w⟩ := hreach
  obtain ⟨a, b, hadj_del, has, hbs, -⟩ := exists_cross_edge_of_walk w hu (by simpa using hv)
  rw [SimpleGraph.deleteEdges_adj] at hadj_del
  have hnot : s(a, b) ∉ (F : Set (Sym2 V)) := hadj_del.2
  have hFmem : s(a, b) ∈ F :=
    Finset.mem_image.mpr ⟨(a, b), L.mk_mem_interedges_iff.mpr
      ⟨has, Finset.mem_compl.mpr hbs, hadj_del.1⟩, rfl⟩
  exact hnot (Finset.mem_coe.mpr hFmem)

end TokenGraphDefinition

/-! ### 3. Connectedness, Token-Graph Edge Count, and Average Degree Quotient -/

section ConnectednessAndCounting

private lemma reachable_tokenGraph_of_walk {V : Type*} {L : SimpleGraph V} [DecidableEq V]
    {k : ℕ} {s : tokenVerts V k} {u v : V} (hus : u ∈ s.1) (hvs : v ∉ s.1)
    (w : L.Walk u v) :
    (tokenGraph L k).Reachable s
      ⟨insert v (s.1.erase u), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hvs (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hus, s.2]⟩ := by
  classical
  induction w generalizing s with
  | nil => exact absurd hus hvs
  | @cons x y z hxy rest ih =>
    by_cases hys : y ∈ s.1
    · have hyz : y ∈ s.1 := hys
      have hr1 := ih hyz hvs
      let s₁ : tokenVerts V k := ⟨insert z (s.1.erase y), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hvs (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hyz, s.2]⟩
      have hxs₁ : x ∈ s₁.1 := by
        have hne : x ≠ y := hxy.ne
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hus⟩)
      have hys₁ : y ∉ s₁.1 := by
        intro hy_in
        rcases Finset.mem_insert.mp hy_in with hyz_eq | hy_er
        · exact hvs (hyz_eq ▸ hyz)
        · exact (Finset.mem_erase.mp hy_er).1 rfl
      have hadj : (tokenGraph L k).Adj s₁
          ⟨insert y (s₁.1.erase x), by
            rw [Finset.card_insert_of_notMem (fun h ↦ hys₁ (Finset.mem_of_mem_erase h)),
              Finset.card_erase_add_one hxs₁, s₁.2]⟩ :=
        (tokenGraph_adj_iff_insert_erase L s₁ _).mpr ⟨x, hxs₁, y, hys₁, hxy, rfl⟩
      have heq : (⟨insert y (s₁.1.erase x), by
            rw [Finset.card_insert_of_notMem (fun h ↦ hys₁ (Finset.mem_of_mem_erase h)),
              Finset.card_erase_add_one hxs₁, s₁.2]⟩ : tokenVerts V k) =
          ⟨insert z (s.1.erase x), by
            rw [Finset.card_insert_of_notMem (fun h ↦ hvs (Finset.mem_of_mem_erase h)),
              Finset.card_erase_add_one hus, s.2]⟩ := by
        apply Subtype.ext
        ext a
        have hxz : x ≠ z := fun h ↦ hvs (h ▸ hus)
        have hxy' : x ≠ y := hxy.ne
        have hyz' : y ≠ z := fun h ↦ hvs (h ▸ hyz)
        simp only [s₁, Finset.mem_insert, Finset.mem_erase]
        by_cases hax : a = x <;> by_cases hay : a = y <;> by_cases haz : a = z
        all_goals simp [hax, hay, haz, hxy', hxz, hyz', hxy'.symm, hxz.symm, hyz'.symm, hus, hyz]
      exact hr1.trans (heq ▸ hadj.reachable)
    · let s₁ : tokenVerts V k := ⟨insert y (s.1.erase x), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hys (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hus, s.2]⟩
      have hadj : (tokenGraph L k).Adj s s₁ :=
        (tokenGraph_adj_iff_insert_erase L s s₁).mpr ⟨x, hus, y, hys, hxy, rfl⟩
      rcases eq_or_ne y z with rfl | hyz
      · exact hadj.reachable
      · have hys₁ : y ∈ s₁.1 := Finset.mem_insert_self _ _
        have hzs₁ : z ∉ s₁.1 := by
          intro hz_in
          rcases Finset.mem_insert.mp hz_in with hzy | hz_er
          · exact hyz hzy.symm
          · exact hvs (Finset.mem_of_mem_erase hz_er)
        have hr2 := ih hys₁ hzs₁
        have heq : (⟨insert z (s₁.1.erase y), by
              rw [Finset.card_insert_of_notMem (fun h ↦ hzs₁ (Finset.mem_of_mem_erase h)),
                Finset.card_erase_add_one hys₁, s₁.2]⟩ : tokenVerts V k) =
            ⟨insert z (s.1.erase x), by
              rw [Finset.card_insert_of_notMem (fun h ↦ hvs (Finset.mem_of_mem_erase h)),
                Finset.card_erase_add_one hus, s.2]⟩ := by
          apply Subtype.ext
          ext a
          simp only [s₁, Finset.mem_insert, Finset.mem_erase]
          by_cases hay : a = y
          · subst hay; simp [hys]
          · simp [hay]
        exact hadj.reachable.trans (heq ▸ hr2)

/-- If `L` is connected, then `tokenGraph L k` is connected whenever `k ≤ Fintype.card V`
(or even on an infinite type, `tokenGraph L k` is preconnected). -/
theorem preconnected_tokenGraph {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    (hpre : L.Preconnected) (k : ℕ) : (tokenGraph L k).Preconnected := by
  classical
  intro s t
  suffices ∀ n : ℕ, ∀ s t : tokenVerts V k, (s.1 \ t.1).card = n →
      (tokenGraph L k).Reachable s t from
    this (s.1 \ t.1).card s t rfl
  intro n
  induction n with
  | zero =>
    intro s t hn
    have hsub : s.1 ⊆ t.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
    have heq : s = t := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2]))
    rw [heq]
  | succ m ih =>
    intro s t hn
    have hst_ne : (s.1 \ t.1).Nonempty := Finset.card_pos.mp (by omega)
    have hts_card : (t.1 \ s.1).card = m + 1 := by
      have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
      have h2 := Finset.card_sdiff_add_card_inter t.1 s.1
      rw [Finset.inter_comm t.1 s.1] at h2
      omega
    have hts_ne : (t.1 \ s.1).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hst_ne
    obtain ⟨v, hv⟩ := hts_ne
    rw [Finset.mem_sdiff] at hu hv
    obtain ⟨w⟩ := hpre u v
    let s' : tokenVerts V k := ⟨insert v (s.1.erase u), by
      rw [Finset.card_insert_of_notMem (fun h ↦ hv.2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hu.1, s.2]⟩
    have hr1 : (tokenGraph L k).Reachable s s' := reachable_tokenGraph_of_walk hu.1 hv.2 w
    have hcard_next : (s'.1 \ t.1).card = m := by
      have h_eq : s'.1 \ t.1 = (s.1 \ t.1).erase u := by
        ext x
        simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hxs⟩, hxt⟩
          · exact absurd hv.1 hxt
          · exact ⟨hne, hxs, hxt⟩
        · rintro ⟨hne, hxs, hxt⟩
          exact ⟨Or.inr ⟨hne, hxs⟩, hxt⟩
      rw [h_eq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu), hn]
      simp
    exact hr1.trans (ih s' t hcard_next)

/-- If `L` is connected and `k ≤ Fintype.card V`, then `tokenGraph L k` is connected. -/
theorem connected_tokenGraph {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    (hconn : L.Connected) {k : ℕ} (hk : k ≤ Fintype.card V) :
    (tokenGraph L k).Connected := by
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hk)
  have : Nonempty (tokenVerts V k) := ⟨⟨s, hs⟩⟩
  exact ⟨preconnected_tokenGraph hconn.preconnected k⟩

/-- For any finite simple graph `L` and `1 ≤ k`, the number of edges in `tokenGraph L k` equals
`L.edgeFinset.card * (Fintype.card V - 2).choose (k - 1)`. -/
theorem card_edgeFinset_tokenGraph_eq_mul_choose {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk1 : 1 ≤ k) :
    (tokenGraph L k).edgeFinset.card =
      L.edgeFinset.card * (Fintype.card V - 2).choose (k - 1) := by
  classical
  have h_double : 2 * (tokenGraph L k).edgeFinset.card =
      ∑ s : tokenVerts V k, (L.interedges s.1 s.1ᶜ).card :=
    (tokenGraph L k).sum_degrees_eq_twice_card_edges.symm.trans
      (Finset.sum_congr rfl fun s _ ↦ degree_tokenGraph_eq_card_interedges L k s)
  have h_swap : ∑ s : tokenVerts V k, (L.interedges s.1 s.1ᶜ).card =
      ∑ p ∈ L.interedges Finset.univ Finset.univ,
        #{s : tokenVerts V k | p.1 ∈ s.1 ∧ p.2 ∉ s.1} := by
    have h_eq : ∀ s : tokenVerts V k, L.interedges s.1 s.1ᶜ =
        (L.interedges Finset.univ Finset.univ).filter (fun p ↦ p.1 ∈ s.1 ∧ p.2 ∉ s.1) := by
      intro s; ext p
      simp only [Finset.mem_filter, SimpleGraph.mem_interedges_iff, Finset.mem_compl,
        Finset.mem_univ, true_and]
      tauto
    simp_rw [h_eq, Finset.card_filter]
    rw [Finset.sum_comm]
  have h_fiber : ∀ p ∈ L.interedges Finset.univ Finset.univ,
      #{s : tokenVerts V k | p.1 ∈ s.1 ∧ p.2 ∉ s.1} = (Fintype.card V - 2).choose (k - 1) := by
    intro p hp
    have hpne : p.1 ≠ p.2 := (L.mem_interedges_iff.mp hp).2.2.ne
    let U : Finset V := (Finset.univ.erase p.1).erase p.2
    have hU : U.card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    let e : {s : tokenVerts V k | p.1 ∈ s.1 ∧ p.2 ∉ s.1} ≃
        (U.powersetCard (k - 1) : Finset (Finset V)) :=
      { toFun := fun s ↦ ⟨s.1.1.erase p.1, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
          rw [Finset.mem_erase] at hx
          exact Finset.mem_erase.mpr ⟨fun h2 ↦ s.2.2 (h2 ▸ hx.2),
            Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ _⟩⟩,
          by rw [Finset.card_erase_of_mem s.2.1, s.1.2]⟩⟩
        invFun := fun t ↦
          have hp1t : p.1 ∉ t.1 := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp
              ((Finset.mem_powersetCard.mp t.2).1 h)).2).1 rfl
          have hp2t : p.2 ∉ t.1 := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp t.2).1 h)).1 rfl
          ⟨⟨insert p.1 t.1, by
              rw [Finset.card_insert_of_notMem hp1t, (Finset.mem_powersetCard.mp t.2).2]; omega⟩,
            Finset.mem_insert_self _ _, fun h ↦ by
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact hpne h1.symm
              · exact hp2t h2⟩
        left_inv := fun s ↦ Subtype.ext (Subtype.ext (Finset.insert_erase s.2.1))
        right_inv := fun t ↦ Subtype.ext (Finset.erase_insert fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp
            ((Finset.mem_powersetCard.mp t.2).1 h)).2).1 rfl) }
    have hcard_e := Fintype.card_congr e
    rw [Fintype.card_coe, Finset.card_powersetCard, hU] at hcard_e
    simpa [Fintype.card_coe] using hcard_e
  have h_univ : (L.interedges Finset.univ Finset.univ).card = 2 * L.edgeFinset.card := by
    rw [SimpleGraph.interedges_def, Finset.univ_product_univ, ← L.two_mul_card_edgeFinset]
  have h_eq2 : 2 * (tokenGraph L k).edgeFinset.card =
      2 * (L.edgeFinset.card * (Fintype.card V - 2).choose (k - 1)) := by
    rw [h_double, h_swap, Finset.sum_congr rfl h_fiber, Finset.sum_const,
      h_univ, smul_eq_mul, mul_assoc]
  exact Nat.mul_left_cancel (by positivity) h_eq2

/-- On a `d`-regular graph `L` with `n = Fintype.card V` and `1 ≤ k`, the number of edges in
`tokenGraph L k` is `(n - 2).choose (k - 1) * (n * d / 2)`. -/
theorem card_edgeFinset_tokenGraph {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) :
    (tokenGraph L k).edgeFinset.card =
      (Fintype.card V - 2).choose (k - 1) * (Fintype.card V * d / 2) := by
  have hL : 2 * L.edgeFinset.card = Fintype.card V * d := by
    rw [← L.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]
  rw [card_edgeFinset_tokenGraph_eq_mul_choose L hk1, mul_comm]
  congr 1; omega

/-- Global average degree `avgDegree G = 2 * |E(G)| / |V|` of a finite simple graph `G`. -/
noncomputable def avgDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `avgDegree`. -/
theorem avgDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) :=
  rfl

/-- The global average degree of `G` equals the arithmetic mean of its vertex degrees. -/
theorem avgDegree_eq_sum_degree_div {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    avgDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  rw [avgDegree_def]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm

/-- On a nonempty `d`-regular finite graph `L`, `avgDegree L = d`. -/
theorem avgDegree_eq_of_isRegular {V : Type*} [Fintype V] [Nonempty V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d) :
    avgDegree L = d := by
  rw [avgDegree_eq_sum_degree_div]
  have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp [hreg.degree_eq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

private lemma mul_mul_choose_sub_two_eq (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hn2 : 2 ≤ n) :
    n * (n - 1) * (n - 2).choose (k - 1) = n.choose k * k * (n - k) := by
  have h1 := Nat.choose_mul_succ_eq (n - 2) (k - 1)
  rw [show n - 2 + 1 = n - 1 by omega, show n - 1 - (k - 1) = n - k by omega, mul_comm] at h1
  have h2 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h2
  calc
    n * (n - 1) * (n - 2).choose (k - 1) = n * ((n - 1) * (n - 2).choose (k - 1)) := by ring
    _ = (n * (n - 1).choose (k - 1)) * (n - k) := by rw [h1]; ring
    _ = n.choose k * k * (n - k) := by rw [h2]

private lemma mul_choose_sub_two_add_eq (n k : ℕ) (hk2 : 2 ≤ k) (hn2 : 2 ≤ n) :
    n * (n - 2).choose (k - 1) + n * (n - 2).choose (k - 2) = k * n.choose k := by
  have h_pascal := Nat.choose_succ_succ (n - 2) (k - 2)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
    show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h_pascal
  have h_absorb := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h_absorb
  calc
    n * (n - 2).choose (k - 1) + n * (n - 2).choose (k - 2) =
        n * ((n - 2).choose (k - 2) + (n - 2).choose (k - 1)) := by ring
    _ = k * n.choose k := by rw [← h_pascal, h_absorb, mul_comm]

/-- Real-valued edge count of `tokenGraph L k` for any simple graph `L` on `n ≥ 2` vertices with
`1 ≤ k ≤ n` in terms of `avgDegree L`:
`|(tokenGraph L k).edgeFinset| = k * (n - k) * C(n, k) * (avgDegree L / (2 * (n - 1)))`. -/
theorem card_edgeFinset_tokenGraph_real_eq_mul_avgDegree {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V) (hn2 : 2 ≤ Fintype.card V) :
    ((tokenGraph L k).edgeFinset.card : ℝ) =
      (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) * ((Fintype.card V).choose k : ℝ) *
        (avgDegree L / (2 * ((Fintype.card V : ℝ) - 1))) := by
  rw [card_edgeFinset_tokenGraph_eq_mul_choose L hk1, Nat.cast_mul, avgDegree_def]
  have hR : ((Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2).choose (k - 1) : ℕ) :
      ℝ) = (((Fintype.card V).choose k * k * (Fintype.card V - k) : ℕ) : ℝ) := by
    exact_mod_cast mul_mul_choose_sub_two_eq (Fintype.card V) k hk1 hk2 hn2
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hk2] at hR
  have hn2R : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  nlinarith [hR]

/-- Real-valued edge count formula of `tokenGraph L k` for a `d`-regular graph `L` on `n ≥ 2`
vertices with `1 ≤ k ≤ n`:
`|(tokenGraph L k).edgeFinset| = (d * k * (n - k) / (2 * (n - 1))) * C(n, k)`. -/
theorem card_edgeFinset_tokenGraph_real {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V) (hn2 : 2 ≤ Fintype.card V) :
    ((tokenGraph L k).edgeFinset.card : ℝ) =
      ((d : ℝ) * (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) /
        (2 * ((Fintype.card V : ℝ) - 1))) * ((Fintype.card V).choose k : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [card_edgeFinset_tokenGraph_real_eq_mul_avgDegree L hk1 hk2 hn2,
    avgDegree_eq_of_isRegular L hreg]
  ring

/-- Binomial-difference edge count formula for `tokenGraph L k` on any simple graph `L` when
`2 ≤ k ≤ Fintype.card V`:
`|(tokenGraph L k).edgeFinset| = (avgDegree L * k * C(n, k) - n * avgDegree L * C(n - 2, k - 2)) /
2`. -/
theorem card_edgeFinset_tokenGraph_real_choose_sub_avgDegree {V : Type*} [Fintype V]
    [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ((tokenGraph L k).edgeFinset.card : ℝ) =
      (avgDegree L * (k : ℝ) * ((Fintype.card V).choose k : ℝ) -
        (Fintype.card V : ℝ) * avgDegree L *
          ((Fintype.card V - 2).choose (k - 2) : ℝ)) / 2 := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  have h_avg : 2 * (L.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * avgDegree L := by
    rw [avgDegree_def, mul_div_cancel₀ _ hn_ne]
  have h_sum : (Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 1) : ℝ) +
      (Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ) =
      (k : ℝ) * ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast mul_choose_sub_two_add_eq (Fintype.card V) k hk2 hn2
  rw [card_edgeFinset_tokenGraph_eq_mul_choose L (by omega), Nat.cast_mul]
  have h_twice : 2 * ((L.edgeFinset.card : ℝ) * ((Fintype.card V - 2).choose (k - 1) : ℝ)) =
      avgDegree L * ((Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 1) : ℝ)) := by
    rw [← mul_assoc, h_avg, mul_comm (Fintype.card V : ℝ), mul_assoc]
  have h_mul := congrArg (avgDegree L * ·) h_sum
  ring_nf at h_twice h_mul ⊢
  linarith

/-- Binomial-difference edge count formula for `tokenGraph L k` on a `d`-regular graph `L` when
`2 ≤ k ≤ Fintype.card V`:
`|(tokenGraph L k).edgeFinset| = (d * k * C(n, k) - n * d * C(n - 2, k - 2)) / 2`. -/
theorem card_edgeFinset_tokenGraph_real_choose_sub {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ((tokenGraph L k).edgeFinset.card : ℝ) =
      ((d : ℝ) * (k : ℝ) * ((Fintype.card V).choose k : ℝ) -
        (Fintype.card V : ℝ) * (d : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ)) / 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [card_edgeFinset_tokenGraph_real_choose_sub_avgDegree L hk2 hkn,
    avgDegree_eq_of_isRegular L hreg]

/-- Alternative form of the edge count of `tokenGraph L k`:
`|(tokenGraph L k).edgeFinset| = (k * (n - k) / 2) * C(n, k) -
  (((n - 1 - d) * k * (n - k)) / (2 * (n - 1))) * C(n, k)`. -/
theorem card_edgeFinset_tokenGraph_real_sub {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V) (hn2 : 2 ≤ Fintype.card V) :
    ((tokenGraph L k).edgeFinset.card : ℝ) =
      ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) / 2) * ((Fintype.card V).choose k : ℝ) -
      ((((Fintype.card V : ℝ) - 1 - (d : ℝ)) * (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) /
        (2 * ((Fintype.card V : ℝ) - 1))) * ((Fintype.card V).choose k : ℝ) := by
  rw [card_edgeFinset_tokenGraph_real L hreg hk1 hk2 hn2]
  have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

/-- For any simple graph `L` on `n ≥ 2` vertices and `1 ≤ k ≤ n`,
`avgDegree (tokenGraph L k) = k * (n - k) * (avgDegree L / (n - 1))`. -/
theorem avgDegree_tokenGraph_eq_avgDegree_mul {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V) (hn2 : 2 ≤ Fintype.card V) :
    avgDegree (tokenGraph L k) =
      (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) *
        (avgDegree L / ((Fintype.card V : ℝ) - 1)) := by
  rw [avgDegree_def, card_tokenVerts,
    card_edgeFinset_tokenGraph_real_eq_mul_avgDegree L hk1 hk2 hn2]
  have hchoose_pos : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk2
  have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- For any simple graph `L` and `1 ≤ k < Fintype.card V`, dividing `avgDegree (tokenGraph L k)`
by `k * (Fintype.card V - k)` yields `avgDegree L / (Fintype.card V - 1)`. -/
theorem avgDegree_tokenGraph_div_mul_sub {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V) :
    avgDegree (tokenGraph L k) / ((k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ))) =
      avgDegree L / ((Fintype.card V : ℝ) - 1) := by
  rw [avgDegree_tokenGraph_eq_avgDegree_mul L hk1 hk2.le (by omega)]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hltR : (k : ℝ) < Fintype.card V := by exact_mod_cast hk2
  exact mul_div_cancel_left₀ _ (mul_ne_zero hk_ne (by linarith))

/-- For any simple graph `L` on `n ≥ 2` vertices, `avgDegree L / (n - 1) ≤ 1`. -/
theorem avgDegree_div_card_sub_one_le {V : Type*} [Fintype V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (hn2 : 2 ≤ Fintype.card V) :
    avgDegree L / ((Fintype.card V : ℝ) - 1) ≤ 1 := by
  have hdeg_le : ∀ v : V, (L.degree v : ℝ) ≤ (Fintype.card V : ℝ) - 1 := fun v ↦ by
    have hR : (L.degree v : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (L.degree_lt_card_verts v)
    rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hR
  have hsum_le : ∑ v : V, (L.degree v : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hdeg_le v
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hn2R : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
  rw [avgDegree_eq_sum_degree_div, div_div,
    div_le_one (mul_pos (by linarith) (by linarith))]
  exact hsum_le

/-- For any simple graph `L` on `n ≥ 2` vertices, `avgDegree L / (n - 1) = 1` if and only if
`L = ⊤`. -/
theorem avgDegree_div_card_sub_one_eq_one_iff {V : Type*} [Fintype V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (hn2 : 2 ≤ Fintype.card V) :
    avgDegree L / ((Fintype.card V : ℝ) - 1) = 1 ↔ L = ⊤ := by
  have hn2R : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
  rw [avgDegree_eq_sum_degree_div, div_div,
    div_eq_one_iff_eq (mul_pos (by linarith) (by linarith)).ne']
  have hrhs : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
      ((∑ _v : V, (Fintype.card V - 1) : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  rw [hrhs, ← Nat.cast_sum, Nat.cast_inj,
    Finset.sum_eq_sum_iff_of_le fun v _ ↦ Nat.le_sub_one_of_lt (L.degree_lt_card_verts v)]
  simp only [Finset.mem_univ, forall_true_left, SimpleGraph.degree_eq_card_sub_one]
  refine ⟨fun hall ↦ ?_, fun htop v w hne ↦ htop ▸ hne⟩
  ext u v
  exact ⟨fun h ↦ h.ne, fun hne ↦ hall u hne⟩

/-- Average degree of `tokenGraph L k` for a `d`-regular graph `L` on `n ≥ 2` vertices:
`avgDegree (tokenGraph L k) = d * k * (n - k) / (n - 1)`. -/
theorem avgDegree_tokenGraph {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V) (hn2 : 2 ≤ Fintype.card V) :
    avgDegree (tokenGraph L k) =
      (d : ℝ) * (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [avgDegree_tokenGraph_eq_avgDegree_mul L hk1 hk2 hn2, avgDegree_eq_of_isRegular L hreg]
  ring

/-- Quotient of average degrees of `tokenGraph L k` by `tokenGraph (⊤ : SimpleGraph V) k` for a
`d`-regular graph `L`:
`avgDegree (tokenGraph L k) / avgDegree (tokenGraph ⊤ k) = d / (n - 1)`. -/
theorem avgDegree_tokenGraph_div {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V) :
    avgDegree (tokenGraph L k) / avgDegree (tokenGraph (⊤ : SimpleGraph V) k) =
      (d : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hT := avgDegree_tokenGraph (⊤ : SimpleGraph V) SimpleGraph.IsRegularOfDegree.top
    hk1 hk2.le hn2
  have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn2
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have hT_eq : avgDegree (tokenGraph (⊤ : SimpleGraph V) k) =
      (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) := by
    rw [hT, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]; field_simp
  rw [hT_eq, avgDegree_tokenGraph_div_mul_sub L hk1 hk2, avgDegree_eq_of_isRegular L hreg]

/-- On any `d`-regular graph with `1 ≤ k < Fintype.card V`,
`avgDegree (tokenGraph L k) / avgDegree (tokenGraph ⊤ k) ≤ 1`. -/
theorem avgDegree_div_card_sub_one_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d k : ℕ} (hreg : L.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V) :
    avgDegree (tokenGraph L k) / avgDegree (tokenGraph (⊤ : SimpleGraph V) k) ≤ 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [avgDegree_tokenGraph_div L hreg hk1 hk2, ← avgDegree_eq_of_isRegular L hreg]
  exact avgDegree_div_card_sub_one_le L (by omega)

end ConnectednessAndCounting

/-! ### 4. Vertex Connectivity Bounds and Special Cases -/

section VertexConnectivity

/-- Deleting the open neighborhood `G.neighborSet v` of any vertex `v` in a graph `G` with at
least two vertices leaves `v` isolated from every remaining vertex, so if `G.neighborSet vᶜ`
has at least one other vertex (i.e. `v` is not universal), the induced subgraph is not
preconnected. -/
theorem not_preconnected_induce_compl_neighborSet {V : Type*}
    (G : SimpleGraph V) (v : V) (hnu : ¬ G.IsUniversal v) :
    ¬ (G.induce (G.neighborSet v)ᶜ).Preconnected := by
  intro hpre
  have hex : ∃ w : V, v ≠ w ∧ ¬ G.Adj v w := by
    by_contra! hall
    exact hnu fun w hvw ↦ hall w hvw.symm.symm
  obtain ⟨w, hvw, hnadj⟩ := hex
  have hv_mem : v ∈ (G.neighborSet v)ᶜ := by simp
  have hw_mem : w ∈ (G.neighborSet v)ᶜ := by simpa [SimpleGraph.mem_neighborSet] using hnadj
  obtain ⟨p⟩ := hpre ⟨v, hv_mem⟩ ⟨w, hw_mem⟩
  cases p with
  | nil => exact hvw rfl
  | @cons _ y _ hadj _ =>
    have hy_not : y.1 ∉ G.neighborSet v := y.2
    exact hy_not hadj

/-- On any finite simple graph `G`, `G.vertexConnectivity ≤ (G.minDegree : ℕ∞)`. -/
theorem vertexConnectivity_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.vertexConnectivity ≤ (G.minDegree : ℕ∞) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  by_cases hu : G.IsUniversal v
  · have hdeg : G.degree v = Fintype.card V - 1 := (G.degree_eq_card_sub_one v).mpr hu
    rw [hdeg]
    simpa [ENat.card_eq_coe_fintype_card] using G.vertexConnectivity_le_card_sub_one
  · have hnp := not_preconnected_induce_compl_neighborSet G v hu
    have hnot : ¬ G.IsVertexConnected (G.degree v + 1) := by
      intro hconn
      have hlt : (G.neighborSet v).encard < ((G.degree v + 1 : ℕ) : ℕ∞) := by
        rw [SimpleGraph.encard_neighborSet]
        exact_mod_cast Nat.lt_succ_self (G.degree v)
      exact hnp ((SimpleGraph.isVertexConnected_iff.mp hconn).2 hlt)
    have hnot' : ¬ G.IsVertexConnected ((G.degree v + 1 : ℕ) : ℕ∞) := hnot
    rw [SimpleGraph.isVertexConnected_iff_le_vertexConnectivity] at hnot'
    by_contra! hgt
    have hle : ((G.degree v + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity :=
      Order.add_one_le_of_lt hgt
    exact hnot' hle

/-- Upper bound on the vertex connectivity of any token graph:
`(tokenGraph L k).vertexConnectivity ≤ ((tokenGraph L k).minDegree : ℕ∞)`. -/
theorem vertexConnectivity_tokenGraph_le_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k : ℕ) :
    (tokenGraph L k).vertexConnectivity ≤ ((tokenGraph L k).minDegree : ℕ∞) :=
  vertexConnectivity_le_minDegree (tokenGraph L k)

/-- For `k = 1`, `tokenGraph L 1` is isomorphic to `L`, so its vertex connectivity equals
`L.vertexConnectivity` and its minimum degree equals `L.minDegree`. In particular, if
`L.vertexConnectivity = (L.minDegree : ℕ∞)`, the equality holds for `tokenGraph L 1`. -/
theorem vertexConnectivity_tokenGraph_one_eq_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj]
    (hmax : L.vertexConnectivity = (L.minDegree : ℕ∞)) :
    (tokenGraph L 1).vertexConnectivity = ((tokenGraph L 1).minDegree : ℕ∞) := by
  classical
  have e := tokenGraphOneIso L
  have hmin : (tokenGraph L 1).minDegree = L.minDegree := e.minDegree_eq
  rw [e.symm.vertexConnectivity_eq, hmin, hmax]

/-- For the complete graph `⊤` on `V` and `k = 1`, `tokenGraph ⊤ 1` achieves equality in the
vertex-connectivity bound: `(tokenGraph ⊤ 1).vertexConnectivity =
((tokenGraph ⊤ 1).minDegree : ℕ∞)`. -/
theorem vertexConnectivity_tokenGraph_top_one {V : Type*} [Fintype V] [DecidableEq V] :
    (tokenGraph (⊤ : SimpleGraph V) 1).vertexConnectivity =
      ((tokenGraph (⊤ : SimpleGraph V) 1).minDegree : ℕ∞) := by
  apply vertexConnectivity_tokenGraph_one_eq_minDegree
  rw [SimpleGraph.vertexConnectivity_top, SimpleGraph.minDegree_top, ENat.card_eq_coe_fintype_card]
  rcases isEmpty_or_nonempty V with hV | _
  · simp
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    norm_cast

/-- Any cycle graph `cycleGraph (n + 3)` on `n + 3` vertices is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_two_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  refine ⟨by norm_cast; omega, SimpleGraph.connected_cycleGraph_add_one, fun v hcut ↦ ?_⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
  obtain ⟨a, b, hav, hbv, _, hall⟩ := hcut
  have h_adj_succ : ∀ i : Fin (n + 3), (SimpleGraph.cycleGraph (n + 3)).Adj i (i + 1) :=
    TauCeti.cycleGraph_adj_add_one (by omega)
  have hv1_ne : v + 1 ∈ ({v}ᶜ : Set (Fin (n + 3))) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have h1 : (1 : Fin (n + 3)) = 0 := by
      have := congrArg (fun x ↦ x - v) h
      simpa only [add_sub_cancel_left, sub_self] using this
    exact absurd (congrArg Fin.val h1) (by simp)
  have h_not_v : ∀ (m : ℕ) (hm : m ≤ n + 1),
      v + 1 + ⟨m, by omega⟩ ∈ ({v}ᶜ : Set (Fin (n + 3))) := by
    intro m hm
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have h0 : (1 + ⟨m, by omega⟩ : Fin (n + 3)) = 0 := by
      have := congrArg (fun x ↦ x - v) h
      simpa only [add_assoc, add_sub_cancel_left, sub_self] using this
    have hval := congrArg Fin.val h0
    rw [Fin.val_add, Fin.val_one, Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 + m < n + 3)] at hval
    omega
  have h_reach_fwd : ∀ (m : ℕ) (hm : m ≤ n + 1),
      ((SimpleGraph.cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Reachable
        ⟨v + 1, hv1_ne⟩ ⟨v + 1 + ⟨m, by omega⟩, h_not_v m hm⟩ := by
    intro m hm
    induction m with
    | zero =>
      have heq : (⟨v + 1 + ⟨0, by omega⟩, h_not_v 0 hm⟩ :
          ({v}ᶜ : Set (Fin (n + 3)))) = ⟨v + 1, hv1_ne⟩ :=
        Subtype.ext (by simp)
      rw [heq]
    | succ m ih =>
      have hm' : m ≤ n + 1 := by omega
      have h_prev := ih hm'
      have hadj : ((SimpleGraph.cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Adj
          ⟨v + 1 + ⟨m, by omega⟩, h_not_v m hm'⟩
          ⟨v + 1 + ⟨m + 1, by omega⟩, h_not_v (m + 1) hm⟩ := by
        change (SimpleGraph.cycleGraph (n + 3)).Adj (v + 1 + ⟨m, by omega⟩)
          (v + 1 + ⟨m + 1, by omega⟩)
        have h_mk : (⟨m + 1, by omega⟩ : Fin (n + 3)) = ⟨m, by omega⟩ + 1 := by
          ext
          rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : m + 1 < n + 3)]
        rw [h_mk, ← add_assoc]
        exact h_adj_succ _
      exact h_prev.trans hadj.reachable
  have h_pt : ∀ (x : Fin (n + 3)) (hxv : x ≠ v),
      ((SimpleGraph.cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Reachable
        ⟨v + 1, hv1_ne⟩ ⟨x, by simpa using hxv⟩ := by
    intro x hxv
    let d : Fin (n + 3) := x - (v + 1)
    have h_x : v + 1 + d = x := add_sub_cancel (v + 1) x
    have hd_le : d.val ≤ n + 1 := by
      by_contra! hgt
      have hd_eq : d.val = n + 2 := by have := d.isLt; omega
      have hd1 : d + 1 = 0 := by
        ext
        rw [Fin.val_add, hd_eq, Fin.val_one, Nat.mod_self, Fin.val_zero]
      have hxv_eq : x = v := by
        calc
          x = v + 1 + d := h_x.symm
          _ = v + (d + 1) := by rw [add_assoc, add_comm 1 d]
          _ = v + 0 := by rw [hd1]
          _ = v := add_zero v
      exact hxv hxv_eq
    have hx_sub : (⟨v + 1 + ⟨d.val, by omega⟩, h_not_v d.val hd_le⟩ :
        ({v}ᶜ : Set (Fin (n + 3)))) = ⟨x, by simpa using hxv⟩ :=
      Subtype.ext (by simp [h_x])
    exact hx_sub ▸ h_reach_fwd d.val hd_le
  obtain ⟨w_ind⟩ := (h_pt a hav).symm.trans (h_pt b hbv)
  let w := w_ind.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set (Fin (n + 3)))).toHom
  have hmem : v ∈ w.support := hall w
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
  obtain ⟨u, -, hvu⟩ := hmem
  exact (Set.mem_compl_singleton_iff.mp u.2) (by simpa using hvu)

/-- Every cycle graph `cycleGraph (n + 3)` on `n + 3` vertices has vertex connectivity `2`. -/
theorem vertexConnectivity_cycleGraph (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).vertexConnectivity = 2 := by
  have hle : (SimpleGraph.cycleGraph (n + 3)).vertexConnectivity ≤ 2 := by
    have hdeg : (SimpleGraph.cycleGraph (n + 3)).minDegree = 2 := by
      have hreg : (SimpleGraph.cycleGraph (n + 3)).IsRegularOfDegree 2 :=
        fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
      exact hreg.minDegree_eq
    simpa [hdeg] using vertexConnectivity_le_minDegree (SimpleGraph.cycleGraph (n + 3))
  have hge : (2 : ℕ∞) ≤ (SimpleGraph.cycleGraph (n + 3)).vertexConnectivity :=
    (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 2).mp
      (isVertexConnected_two_cycleGraph n)
  exact le_antisymm hle hge

/-- For `k = 1` on any cycle graph `cycleGraph (n + 3)`, `tokenGraph (cycleGraph (n + 3)) 1`
achieves equality in the vertex-connectivity bound (`= 2`). -/
theorem vertexConnectivity_tokenGraph_cycleGraph_one (n : ℕ) :
    (tokenGraph (SimpleGraph.cycleGraph (n + 3)) 1).vertexConnectivity =
      ((tokenGraph (SimpleGraph.cycleGraph (n + 3)) 1).minDegree : ℕ∞) := by
  apply vertexConnectivity_tokenGraph_one_eq_minDegree
  rw [vertexConnectivity_cycleGraph]
  have hreg : (SimpleGraph.cycleGraph (n + 3)).IsRegularOfDegree 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simp [hreg.minDegree_eq]

end VertexConnectivity

end Papers.arxiv_2301_04367
