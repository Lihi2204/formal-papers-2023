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

public import Papers.arxiv_2301_04367.TokenGraph

import Mathlib.Tactic.FinCases

/-!
# Token Graph Connectivity Counterexamples and Non-Regular Outlook Example

This module formalizes concrete finite counterexamples and structural sharpness examples for token
graphs $\mathfrak{L}_k$ accompanying Jens Walter Fischer, *An MCMC sampling of densest
$k$-sub-graphs of regular graphs with connected complement graph* (`arXiv:2301.04367v1`), under
standard Lean axioms.

## Main declarations

- **Eight-vertex $3$-regular counterexample (`k = 1` connectivity and `k = 4` cut degree)**:
  `counterexampleGraph8`, `isRegularOfDegree_counterexampleGraph8`,
  `connected_counterexampleGraph8`, `connected_compl_counterexampleGraph8`,
  `minDegree_tokenGraph_counterexampleGraph8_one`,
  `vertexConnectivity_tokenGraph_counterexampleGraph8_one`,
  `vertexConnectivity_tokenGraph_counterexampleGraph8_one_le_two`,
  `vertexConnectivity_tokenGraph_counterexampleGraph8_one_lt_minDegree`,
  `degree_tokenGraph_counterexampleGraph8_four`,
  `minDegree_tokenGraph_counterexampleGraph8_four_lt`.
- **Ten-vertex $3$-regular counterexample (`k = 2` connectivity) and universal-vertex sharpness**:
  `counterexampleGraph10`, `isRegularOfDegree_counterexampleGraph10`,
  `connected_counterexampleGraph10`, `connected_compl_counterexampleGraph10`,
  `minDegree_tokenGraph_counterexampleGraph10_two`,
  `not_isVertexConnected_tokenGraph_counterexampleGraph10_two`,
  `vertexConnectivity_tokenGraph_counterexampleGraph10_two_lt_minDegree`,
  `preconnected_induce_compl_neighborSet_top_one`.
- **Glued-cliques non-regular example**:
  `outlookGluedGraph`, `connected_outlookGluedGraph`,
  `not_connected_compl_outlookGluedGraph_one`, `connected_compl_outlookGluedGraph`,
  `not_exists_isRegularOfDegree_outlookGluedGraph`, `outlookLeftSet`, `outlookRightSet`,
  `isDensestKSubgraph_outlookLeftSet`, `isDensestKSubgraph_outlookRightSet`,
  `subgraphDensity_outlookLeftSet_eq_outlookRightSet`,
  `degree_tokenGraph_outlookLeftSet`, `minDegree_tokenGraph_outlookGluedGraph`,
  `one_lt_degree_tokenGraph_of_subset_right`,
  `degree_tokenGraph_outlookLeftSet_lt_of_subset_right`,
  `degree_tokenGraph_outlookLeftSet_lt_outlookRightSet`.

## Source correspondence

- Section 5 (`montecarlo_Proofs.tex:58`): `counterexampleGraph8` at $k = 4$ shows that a
  $3$-regular connected graph with connected complement can admit a $4$-vertex subset whose token
  degree (cut size) is $2 < 3$, clarifying why the conditional lower bound
  `degree_tokenGraph_ge_of_le_edgeConnectivity` requires edge connectivity at least $\bar{d}$.
- Section 6 (`montecarlo_Outlook.tex:2`): `outlookGluedGraph` formalizes the glued complete graphs
  $K_k$ and $K_{\bar{n}-k}$ joined by a single bridge edge, proving connectedness of $L$ for
  $1 \le k < \bar{n}$, disconnectedness of $L^c$ at $k = 1$, connectedness of $L^c$ and
  non-regularity of $L$ for $2 \le k$ and $2k + 1 \le \bar{n}$, and the split in token-graph
  degrees between densest $k$-subgraphs (`degree_tokenGraph_outlookLeftSet` vs.
  `degree_tokenGraph_outlookLeftSet_lt_outlookRightSet`).
- Appendix B (`montecarlo_appendix.tex:32-34`):
  `counterexampleGraph8` ($k = 1$) and `counterexampleGraph10` ($k = 2$) satisfy all standing
  assumptions of `arXiv:2301.04367v1` ($3$-regular, connected, connected complement) while having
  $\kappa(\mathfrak{L}_k) < \min_{\mathfrak{v}} \mathrm{deg}_k(\mathfrak{v})$, and
  `preconnected_induce_compl_neighborSet_top_one` shows that deleting the open neighborhood of a
  universal minimum-degree vertex leaves a preconnected $1$-vertex subgraph.

## Formalization Notes

- **Appendix B vertex connectivity (`\label{thm:L_k_vertex_connectivity}`, `arXiv:2301.04367v1`)**:
  on `counterexampleGraph8` ($k = 1$), $\min_{\mathfrak{v}} \mathrm{deg}_1(\mathfrak{v}) = 3$ while
  $\kappa(\mathfrak{L}_1) = 2$; on `counterexampleGraph10` ($k = 2$),
  $\min_{\mathfrak{v}} \mathrm{deg}_2(\mathfrak{v}) = 4$ while $\kappa(\mathfrak{L}_2) \le 3 < 4$;
  and on $\mathfrak{L}_1(K_3) \cong K_3$, every vertex has minimum degree $2$ and is universal, so
  removing its open neighborhood leaves a single vertex rather than a disconnected graph.
- **Section 5 cut-size bound (`montecarlo_Proofs.tex:58`, `arXiv:2301.04367v1`)**: on
  `counterexampleGraph8` ($\bar{d} = 3$, $k = 4$), the subset $\{0, 1, 2, 3\}$ has
  $\mathrm{deg}_4(\{0, 1, 2, 3\}) = 2 < 3$, so $\min_{\mathfrak{v}} \mathrm{deg}_4(\mathfrak{v}) <
  \bar{d}$ unless $\lambda(L) \ge \bar{d}$ is assumed.
- **Section 6 complement connectedness (`montecarlo_Outlook.tex:2`, `arXiv:2301.04367v1`)**: in the
  glued-cliques construction on $\bar{n}$ vertices, when $k = 1$ (which satisfies
  $k < \lfloor \bar{n}/2 \rfloor$ for $\bar{n} \ge 4$), the bridge endpoint in $K_{\bar{n}-1}$ is
  universal in $L$ and therefore isolated in $L^c$ (`not_connected_compl_outlookGluedGraph_one`),
  whereas $L^c$ is connected for all $2 \le k$ with $2k + 1 \le \bar{n}$
  (`connected_compl_outlookGluedGraph`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2301_04367

/-! ### 1. Eight-Vertex 3-Regular Counterexample (k = 1 and k = 4) -/

section CounterexampleGraph8

/-- Eight-vertex $3$-regular graph formed by taking two $K_4$ cliques on $\{0, 1, 2, 3\}$ and
$\{4, 5, 6, 7\}$, deleting the edges $\{0, 1\}$ and $\{4, 5\}$, and adding the two bridge edges
$\{0, 4\}$ and $\{1, 5\}$. -/
def counterexampleGraph8 : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧
    ((u.val < 4 ∧ v.val < 4 ∧ ¬ (u.val < 2 ∧ v.val < 2)) ∨
     (4 ≤ u.val ∧ 4 ≤ v.val ∧ ¬ (u.val < 6 ∧ v.val < 6)) ∨
     (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨
     (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1))
  symm.symm _ _ h := ⟨h.1.symm, by omega⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `counterexampleGraph8`. -/
theorem counterexampleGraph8_def :
    counterexampleGraph8.Adj = fun u v ↦ u ≠ v ∧
      ((u.val < 4 ∧ v.val < 4 ∧ ¬ (u.val < 2 ∧ v.val < 2)) ∨
       (4 ≤ u.val ∧ 4 ≤ v.val ∧ ¬ (u.val < 6 ∧ v.val < 6)) ∨
       (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨
       (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1)) :=
  rfl

@[simp, grind =]
theorem counterexampleGraph8_adj (u v : Fin 8) :
    counterexampleGraph8.Adj u v ↔ u ≠ v ∧
      ((u.val < 4 ∧ v.val < 4 ∧ ¬ (u.val < 2 ∧ v.val < 2)) ∨
       (4 ≤ u.val ∧ 4 ≤ v.val ∧ ¬ (u.val < 6 ∧ v.val < 6)) ∨
       (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨
       (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1)) :=
  Iff.rfl

/-- Decidability of adjacency in `counterexampleGraph8`. -/
instance instDecidableRelCounterexampleGraph8Adj : DecidableRel counterexampleGraph8.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧
      ((u.val < 4 ∧ v.val < 4 ∧ ¬ (u.val < 2 ∧ v.val < 2)) ∨
       (4 ≤ u.val ∧ 4 ≤ v.val ∧ ¬ (u.val < 6 ∧ v.val < 6)) ∨
       (u.val = 0 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨
       (u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1)))
    (counterexampleGraph8_adj u v).symm

/-- The graph `counterexampleGraph8` is $3$-regular. -/
theorem isRegularOfDegree_counterexampleGraph8 : counterexampleGraph8.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- The graph `counterexampleGraph8` is connected. -/
theorem connected_counterexampleGraph8 : counterexampleGraph8.Connected := by
  have h0 : ∀ v : Fin 8, counterexampleGraph8.Reachable 0 v := by
    have h02 : counterexampleGraph8.Adj 0 2 := by decide
    have h04 : counterexampleGraph8.Adj 0 4 := by decide
    have h46 : counterexampleGraph8.Adj 4 6 := by decide
    intro v
    fin_cases v
    · exact .rfl
    · exact h02.reachable.trans (by decide : counterexampleGraph8.Adj 2 1).reachable
    · exact h02.reachable
    · exact (by decide : counterexampleGraph8.Adj 0 3).reachable
    · exact h04.reachable
    · exact h04.reachable.trans (h46.reachable.trans
        (by decide : counterexampleGraph8.Adj 6 5).reachable)
    · exact h04.reachable.trans h46.reachable
    · exact h04.reachable.trans (by decide : counterexampleGraph8.Adj 4 7).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The complement graph `counterexampleGraph8ᶜ` is connected. -/
theorem connected_compl_counterexampleGraph8 : counterexampleGraph8ᶜ.Connected := by
  have h0 : ∀ v : Fin 8, counterexampleGraph8ᶜ.Reachable 0 v := by
    have h01 : counterexampleGraph8ᶜ.Adj 0 1 := by decide
    have h06 : counterexampleGraph8ᶜ.Adj 0 6 := by decide
    intro v
    fin_cases v
    · exact .rfl
    · exact h01.reachable
    · exact h06.reachable.trans (by decide : counterexampleGraph8ᶜ.Adj 6 2).reachable
    · exact h06.reachable.trans (by decide : counterexampleGraph8ᶜ.Adj 6 3).reachable
    · exact h01.reachable.trans (by decide : counterexampleGraph8ᶜ.Adj 1 4).reachable
    · exact (by decide : counterexampleGraph8ᶜ.Adj 0 5).reachable
    · exact h06.reachable
    · exact (by decide : counterexampleGraph8ᶜ.Adj 0 7).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The $1$-token graph of `counterexampleGraph8` has minimum degree $3$. -/
theorem minDegree_tokenGraph_counterexampleGraph8_one :
    (tokenGraph counterexampleGraph8 1).minDegree = 3 := by
  rw [(tokenGraphOneIso counterexampleGraph8).minDegree_eq]
  exact isRegularOfDegree_counterexampleGraph8.minDegree_eq

private def hamiltonianCyclePerm8 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 2, 3, 1, 5, 7, 6, 4]
  invFun := ![0, 3, 1, 2, 7, 4, 6, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma cycleGraph8_adj_imp_counterexampleGraph8 :
    ∀ u v : Fin 8, (SimpleGraph.cycleGraph 8).Adj u v →
      counterexampleGraph8.Adj (hamiltonianCyclePerm8 u) (hamiltonianCyclePerm8 v) := by
  decide

private lemma isVertexConnected_two_counterexampleGraph8 :
    counterexampleGraph8.IsVertexConnected 2 := by
  let f : SimpleGraph.cycleGraph 8 →g counterexampleGraph8 :=
    { toFun := hamiltonianCyclePerm8
      map_rel' := fun {u v} h ↦ cycleGraph8_adj_imp_counterexampleGraph8 u v h }
  have hc := isVertexConnected_two_cycleGraph 5
  rw [SimpleGraph.isVertexConnected_def]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, fun u v ↦ ?_⟩
  have hr := (hc.isVertexReachable (hamiltonianCyclePerm8.symm u)
    (hamiltonianCyclePerm8.symm v)).map f hamiltonianCyclePerm8.injective
  simpa [f] using hr

private lemma adj_lt_four_of_notMem_zero_one :
    ∀ u v : Fin 8, counterexampleGraph8.Adj u v → u ≠ 0 → u ≠ 1 → u.val < 4 → v.val < 4 := by
  decide

private lemma not_isVertexConnected_three_counterexampleGraph8 :
    ¬ counterexampleGraph8.IsVertexConnected 3 := by
  intro hconn
  let S : Set (Fin 8) := (({0, 1} : Finset (Fin 8)) : Set (Fin 8))
  have hS : S.encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    decide
  have hpre := (SimpleGraph.isVertexConnected_iff.mp hconn).2 hS
  have h2 : (2 : Fin 8) ∈ Sᶜ := by simp [S]
  have h6 : (6 : Fin 8) ∈ Sᶜ := by simp [S]
  obtain ⟨p⟩ := hpre ⟨2, h2⟩ ⟨6, h6⟩
  have hclosed : ∀ {x y : ↑Sᶜ}, (counterexampleGraph8.induce Sᶜ).Walk x y →
      x.1.val < 4 → y.1.val < 4 := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha4
      have haS : a.1 ≠ 0 ∧ a.1 ≠ 1 := by
        simpa [S, Set.mem_compl_iff] using a.2
      exact ih (adj_lt_four_of_notMem_zero_one a.1 b.1 hab haS.1 haS.2 ha4)
  have h2_lt : (⟨2, h2⟩ : ↑Sᶜ).1.val < 4 := by simp
  have hlt : (6 : Fin 8).val < 4 := hclosed p h2_lt
  exact absurd hlt (by decide)

/-- The $1$-token graph of `counterexampleGraph8` has vertex connectivity $2$. -/
theorem vertexConnectivity_tokenGraph_counterexampleGraph8_one :
    (tokenGraph counterexampleGraph8 1).vertexConnectivity = 2 := by
  rw [(tokenGraphOneIso counterexampleGraph8).symm.vertexConnectivity_eq]
  apply le_antisymm
  · by_contra! hgt
    have hle : (3 : ℕ∞) ≤ counterexampleGraph8.vertexConnectivity := Order.add_one_le_of_lt hgt
    exact not_isVertexConnected_three_counterexampleGraph8
      ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 3).mpr hle)
  · exact (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 2).mp
      isVertexConnected_two_counterexampleGraph8

/-- The vertex connectivity of `tokenGraph counterexampleGraph8 1` is at most $2$. -/
theorem vertexConnectivity_tokenGraph_counterexampleGraph8_one_le_two :
    (tokenGraph counterexampleGraph8 1).vertexConnectivity ≤ 2 := by
  rw [vertexConnectivity_tokenGraph_counterexampleGraph8_one]

/-- On `counterexampleGraph8` at $k = 1$, the vertex connectivity of the token graph is strictly
smaller than its minimum degree ($2 < 3$). -/
theorem vertexConnectivity_tokenGraph_counterexampleGraph8_one_lt_minDegree :
    (tokenGraph counterexampleGraph8 1).vertexConnectivity <
      ((tokenGraph counterexampleGraph8 1).minDegree : ℕ∞) := by
  rw [vertexConnectivity_tokenGraph_counterexampleGraph8_one,
    minDegree_tokenGraph_counterexampleGraph8_one]
  decide

/-- In `tokenGraph counterexampleGraph8 4`, the $4$-element clique-minus-edge configuration
`{0, 1, 2, 3}` has token degree $2$, strictly below the underlying regularity degree $3$. -/
theorem degree_tokenGraph_counterexampleGraph8_four :
    (tokenGraph counterexampleGraph8 4).degree ⟨{0, 1, 2, 3}, by decide⟩ = 2 := by
  rw [degree_tokenGraph_eq_card_interedges]
  decide

/-- The minimum degree of `tokenGraph counterexampleGraph8 4` is strictly less than the underlying
regularity degree $3$. -/
theorem minDegree_tokenGraph_counterexampleGraph8_four_lt :
    (tokenGraph counterexampleGraph8 4).minDegree < 3 := by
  have hle := (tokenGraph counterexampleGraph8 4).minDegree_le_degree
    (⟨{0, 1, 2, 3}, by decide⟩ : tokenVerts (Fin 8) 4)
  rw [degree_tokenGraph_counterexampleGraph8_four] at hle
  omega

end CounterexampleGraph8

/-! ### 2. Ten-Vertex 3-Regular Counterexample (k = 2) and Universal-Vertex Sharpness -/

section CounterexampleGraph10

/-- Ten-vertex $3$-regular graph consisting of two $4$-vertex diamonds $\{0, 1, 2, 3\}$ and
$\{6, 7, 8, 9\}$ attached to central bridge vertices $4$ and $5$ via $\{2, 4\}$, $\{3, 4\}$,
$\{4, 5\}$, $\{5, 6\}$, and $\{5, 7\}$. -/
def counterexampleGraph10 : SimpleGraph (Fin 10) where
  Adj u v := u ≠ v ∧
    ((u.val < 4 ∧ v.val < 4 ∧ ¬ (2 ≤ u.val ∧ 2 ≤ v.val)) ∨
     (6 ≤ u.val ∧ 6 ≤ v.val ∧ ¬ (u.val < 8 ∧ v.val < 8)) ∨
     ((u.val = 2 ∨ u.val = 3) ∧ v.val = 4) ∨
     (u.val = 4 ∧ (v.val = 2 ∨ v.val = 3)) ∨
     (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
     (u.val = 5 ∧ (v.val = 6 ∨ v.val = 7)) ∨
     ((u.val = 6 ∨ u.val = 7) ∧ v.val = 5))
  symm.symm _ _ h := ⟨h.1.symm, by omega⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `counterexampleGraph10`. -/
theorem counterexampleGraph10_def :
    counterexampleGraph10.Adj = fun u v ↦ u ≠ v ∧
      ((u.val < 4 ∧ v.val < 4 ∧ ¬ (2 ≤ u.val ∧ 2 ≤ v.val)) ∨
       (6 ≤ u.val ∧ 6 ≤ v.val ∧ ¬ (u.val < 8 ∧ v.val < 8)) ∨
       ((u.val = 2 ∨ u.val = 3) ∧ v.val = 4) ∨
       (u.val = 4 ∧ (v.val = 2 ∨ v.val = 3)) ∨
       (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
       (u.val = 5 ∧ (v.val = 6 ∨ v.val = 7)) ∨
       ((u.val = 6 ∨ u.val = 7) ∧ v.val = 5)) :=
  rfl

@[simp, grind =]
theorem counterexampleGraph10_adj (u v : Fin 10) :
    counterexampleGraph10.Adj u v ↔ u ≠ v ∧
      ((u.val < 4 ∧ v.val < 4 ∧ ¬ (2 ≤ u.val ∧ 2 ≤ v.val)) ∨
       (6 ≤ u.val ∧ 6 ≤ v.val ∧ ¬ (u.val < 8 ∧ v.val < 8)) ∨
       ((u.val = 2 ∨ u.val = 3) ∧ v.val = 4) ∨
       (u.val = 4 ∧ (v.val = 2 ∨ v.val = 3)) ∨
       (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
       (u.val = 5 ∧ (v.val = 6 ∨ v.val = 7)) ∨
       ((u.val = 6 ∨ u.val = 7) ∧ v.val = 5)) :=
  Iff.rfl

/-- Decidability of adjacency in `counterexampleGraph10`. -/
instance instDecidableRelCounterexampleGraph10Adj : DecidableRel counterexampleGraph10.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧
      ((u.val < 4 ∧ v.val < 4 ∧ ¬ (2 ≤ u.val ∧ 2 ≤ v.val)) ∨
       (6 ≤ u.val ∧ 6 ≤ v.val ∧ ¬ (u.val < 8 ∧ v.val < 8)) ∨
       ((u.val = 2 ∨ u.val = 3) ∧ v.val = 4) ∨
       (u.val = 4 ∧ (v.val = 2 ∨ v.val = 3)) ∨
       (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
       (u.val = 5 ∧ (v.val = 6 ∨ v.val = 7)) ∨
       ((u.val = 6 ∨ u.val = 7) ∧ v.val = 5)))
    (counterexampleGraph10_adj u v).symm

/-- The graph `counterexampleGraph10` is $3$-regular. -/
theorem isRegularOfDegree_counterexampleGraph10 : counterexampleGraph10.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- The graph `counterexampleGraph10` is connected. -/
theorem connected_counterexampleGraph10 : counterexampleGraph10.Connected := by
  have h0 : ∀ v : Fin 10, counterexampleGraph10.Reachable 0 v := by
    have h02 : counterexampleGraph10.Adj 0 2 := by decide
    have r4 : counterexampleGraph10.Reachable 0 4 :=
      h02.reachable.trans (by decide : counterexampleGraph10.Adj 2 4).reachable
    have r5 : counterexampleGraph10.Reachable 0 5 :=
      r4.trans (by decide : counterexampleGraph10.Adj 4 5).reachable
    have r6 : counterexampleGraph10.Reachable 0 6 :=
      r5.trans (by decide : counterexampleGraph10.Adj 5 6).reachable
    intro v
    fin_cases v
    · exact .rfl
    · exact (by decide : counterexampleGraph10.Adj 0 1).reachable
    · exact h02.reachable
    · exact (by decide : counterexampleGraph10.Adj 0 3).reachable
    · exact r4
    · exact r5
    · exact r6
    · exact r5.trans (by decide : counterexampleGraph10.Adj 5 7).reachable
    · exact r6.trans (by decide : counterexampleGraph10.Adj 6 8).reachable
    · exact r6.trans (by decide : counterexampleGraph10.Adj 6 9).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- The complement graph `counterexampleGraph10ᶜ` is connected. -/
theorem connected_compl_counterexampleGraph10 : counterexampleGraph10ᶜ.Connected := by
  have h0 : ∀ v : Fin 10, counterexampleGraph10ᶜ.Reachable 0 v := by
    have h09 : counterexampleGraph10ᶜ.Adj 0 9 := by decide
    intro v
    fin_cases v
    · exact .rfl
    · exact h09.reachable.trans (by decide : counterexampleGraph10ᶜ.Adj 9 1).reachable
    · exact h09.reachable.trans (by decide : counterexampleGraph10ᶜ.Adj 9 2).reachable
    · exact h09.reachable.trans (by decide : counterexampleGraph10ᶜ.Adj 9 3).reachable
    · exact (by decide : counterexampleGraph10ᶜ.Adj 0 4).reachable
    · exact (by decide : counterexampleGraph10ᶜ.Adj 0 5).reachable
    · exact (by decide : counterexampleGraph10ᶜ.Adj 0 6).reachable
    · exact (by decide : counterexampleGraph10ᶜ.Adj 0 7).reachable
    · exact (by decide : counterexampleGraph10ᶜ.Adj 0 8).reachable
    · exact h09.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma inducedEdgeCount_counterexampleGraph10_two_le (s : tokenVerts (Fin 10) 2) :
    inducedEdgeCount counterexampleGraph10 s.1 ≤ 1 := by
  rw [inducedEdgeCount_def]
  have hle := (counterexampleGraph10.induce (s.1 : Set (Fin 10))).card_edgeFinset_le_card_choose_two
  simpa [Fintype.card_coe, s.2] using hle

private lemma four_le_degree_tokenGraph_counterexampleGraph10_two (s : tokenVerts (Fin 10) 2) :
    4 ≤ (tokenGraph counterexampleGraph10 2).degree s := by
  have hsum := degree_tokenGraph_add_twice_inducedEdgeCount counterexampleGraph10
    isRegularOfDegree_counterexampleGraph10 2 s
  have hle := inducedEdgeCount_counterexampleGraph10_two_le s
  omega

private lemma degree_tokenGraph_counterexampleGraph10_zero_one :
    (tokenGraph counterexampleGraph10 2).degree ⟨{0, 1}, by decide⟩ = 4 := by
  rw [degree_tokenGraph_eq_card_interedges]
  decide

/-- The $2$-token graph of `counterexampleGraph10` has minimum degree $4$. -/
theorem minDegree_tokenGraph_counterexampleGraph10_two :
    (tokenGraph counterexampleGraph10 2).minDegree = 4 := by
  let s₀ : tokenVerts (Fin 10) 2 := ⟨{0, 1}, by decide⟩
  have : Nonempty (tokenVerts (Fin 10) 2) := ⟨s₀⟩
  apply le_antisymm
  · simpa [s₀, degree_tokenGraph_counterexampleGraph10_zero_one] using
      (tokenGraph counterexampleGraph10 2).minDegree_le_degree s₀
  · obtain ⟨v, hv⟩ := (tokenGraph counterexampleGraph10 2).exists_minimal_degree_vertex
    rw [hv]
    exact four_le_degree_tokenGraph_counterexampleGraph10_two v

private def sep04 : tokenVerts (Fin 10) 2 := ⟨{0, 4}, by decide⟩
private def sep14 : tokenVerts (Fin 10) 2 := ⟨{1, 4}, by decide⟩
private def sep23 : tokenVerts (Fin 10) 2 := ⟨{2, 3}, by decide⟩

private def separator10Set : Set (tokenVerts (Fin 10) 2) :=
  {sep04, sep14, sep23}

private lemma ne_of_mem_notMem {s t : tokenVerts (Fin 10) 2} {x : Fin 10}
    (hxs : x ∈ s.1) (hxt : x ∉ t.1) : s ≠ t :=
  fun h ↦ hxt (congrArg Subtype.val h ▸ hxs)

private lemma encard_separator10Set : separator10Set.encard = 3 := by
  have h04_14 : sep04 ≠ sep14 := ne_of_mem_notMem (x := 0) (by decide) (by decide)
  have h04_23 : sep04 ≠ sep23 := ne_of_mem_notMem (x := 0) (by decide) (by decide)
  have h14_23 : sep14 ≠ sep23 := ne_of_mem_notMem (x := 1) (by decide) (by decide)
  change (insert sep04 (insert sep14 ({sep23} : Set (tokenVerts (Fin 10) 2)))).encard = 3
  rw [Set.encard_insert_of_notMem (by simp [h04_14, h04_23]),
    Set.encard_insert_of_notMem (by simp [h14_23]), Set.encard_singleton]
  rfl

private lemma counterexampleGraph10_adj_lt_four :
    ∀ u v : Fin 10, counterexampleGraph10.Adj u v → u.val < 4 →
      v.val < 4 ∨ ((u = 2 ∨ u = 3) ∧ v = 4) := by
  decide

private lemma lt_four_closed_of_adj_induce_separator10Set
    {s t : ↑separator10Setᶜ}
    (hadj : ((tokenGraph counterexampleGraph10 2).induce separator10Setᶜ).Adj s t)
    (hs : ∀ x ∈ s.1.1, x.val < 4) :
    ∀ x ∈ t.1.1, x.val < 4 := by
  obtain ⟨u, hus, v, -, huv, hteq⟩ :=
    (tokenGraph_adj_iff_insert_erase counterexampleGraph10 s.1 t.1).mp hadj
  have hcard_er : (s.1.1.erase u).card = 1 := by rw [Finset.card_erase_of_mem hus, s.1.2]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_er
  have hw_er : w ∈ s.1.1.erase u := hw_eq ▸ Finset.mem_singleton_self w
  have hwu : w ≠ u := (Finset.mem_erase.mp hw_er).1
  have hws : w ∈ s.1.1 := (Finset.mem_erase.mp hw_er).2
  have hs_pair : s.1.1 = {u, w} := by rw [← Finset.insert_erase hus, hw_eq]
  have ht_pair : t.1.1 = {v, w} := by rw [hteq, hw_eq]
  have hu4 : u.val < 4 := hs u hus
  have hw4 : w.val < 4 := hs w hws
  rcases counterexampleGraph10_adj_lt_four u v huv hu4 with hv4 | ⟨hu23, rfl⟩
  · intro x hx
    rw [ht_pair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv4
    · exact hw4
  · exfalso
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by fin_cases w <;> simp_all
    rcases hw_cases with rfl | rfl | rfl | rfl
    · exact t.2 (by
        have ht_eq : t.1 = sep04 := Subtype.ext (by rw [ht_pair, Finset.pair_comm]; rfl)
        simp [separator10Set, ht_eq])
    · exact t.2 (by
        have ht_eq : t.1 = sep14 := Subtype.ext (by rw [ht_pair, Finset.pair_comm]; rfl)
        simp [separator10Set, ht_eq])
    · rcases hu23 with rfl | rfl
      · exact hwu rfl
      · exact s.2 (by
          have hs_eq : s.1 = sep23 := Subtype.ext (by rw [hs_pair, Finset.pair_comm]; rfl)
          simp [separator10Set, hs_eq])
    · rcases hu23 with rfl | rfl
      · exact s.2 (by
          have hs_eq : s.1 = sep23 := Subtype.ext (by rw [hs_pair]; rfl)
          simp [separator10Set, hs_eq])
      · exact hwu rfl

/-- The $2$-token graph of `counterexampleGraph10` is not $4$-vertex-connected: deleting the three
vertices `{0, 4}`, `{1, 4}`, and `{2, 3}` separates `{0, 1}` (trapped inside the five-element
region `{{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}}`) from `{8, 9}`. -/
theorem not_isVertexConnected_tokenGraph_counterexampleGraph10_two :
    ¬ (tokenGraph counterexampleGraph10 2).IsVertexConnected 4 := by
  intro hconn
  have hlt : separator10Set.encard < 4 := by rw [encard_separator10Set]; decide
  have hpre := (SimpleGraph.isVertexConnected_iff.mp hconn).2 hlt
  let s₀ : tokenVerts (Fin 10) 2 := ⟨{0, 1}, by decide⟩
  let s₁ : tokenVerts (Fin 10) 2 := ⟨{8, 9}, by decide⟩
  have hs₀ : s₀ ∈ separator10Setᶜ := by
    simp only [separator10Set, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(ne_of_mem_notMem (x := 4) (by decide) (by simp [s₀])).symm,
      (ne_of_mem_notMem (x := 4) (by decide) (by simp [s₀])).symm,
      ne_of_mem_notMem (x := 0) (by simp [s₀]) (by decide)⟩
  have hs₁ : s₁ ∈ separator10Setᶜ := by
    simp only [separator10Set, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne_of_mem_notMem (x := 8) (by simp [s₁]) (by decide),
      ne_of_mem_notMem (x := 8) (by simp [s₁]) (by decide),
      ne_of_mem_notMem (x := 8) (by simp [s₁]) (by decide)⟩
  obtain ⟨p⟩ := hpre ⟨s₀, hs₀⟩ ⟨s₁, hs₁⟩
  have hwalk : ∀ {a b : ↑separator10Setᶜ},
      ((tokenGraph counterexampleGraph10 2).induce separator10Setᶜ).Walk a b →
        (∀ x ∈ a.1.1, x.val < 4) → ∀ x ∈ b.1.1, x.val < 4 := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons _ _ _ hxy _ ih => exact fun hx ↦ ih (lt_four_closed_of_adj_induce_separator10Set hxy hx)
  have hs₀_lt : ∀ x ∈ (⟨s₀, hs₀⟩ : ↑separator10Setᶜ).1.1, x.val < 4 := by
    intro x hx
    simp only [s₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  have h8 : (8 : Fin 10) ∈ (⟨s₁, hs₁⟩ : ↑separator10Setᶜ).1.1 := by simp [s₁]
  exact absurd (hwalk p hs₀_lt (8 : Fin 10) h8) (by decide)

/-- On `counterexampleGraph10` at $k = 2$, the vertex connectivity of the token graph is strictly
smaller than its minimum degree ($\kappa(\mathfrak{L}_2) \le 3 < 4$). -/
theorem vertexConnectivity_tokenGraph_counterexampleGraph10_two_lt_minDegree :
    (tokenGraph counterexampleGraph10 2).vertexConnectivity <
      ((tokenGraph counterexampleGraph10 2).minDegree : ℕ∞) := by
  have : Nonempty (tokenVerts (Fin 10) 2) := ⟨⟨{0, 1}, by decide⟩⟩
  rw [minDegree_tokenGraph_counterexampleGraph10_two]
  by_contra! hge
  exact not_isVertexConnected_tokenGraph_counterexampleGraph10_two
    ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 4).mpr hge)

/-- On `G = tokenGraph (⊤ : SimpleGraph (Fin 3)) 1`, the configuration `v₀ = {0}` attains
`G.minDegree`, yet deleting its open neighborhood `G.neighborSet v₀` leaves a preconnected
single-vertex graph, demonstrating that the non-universality hypothesis `¬ G.IsUniversal v` in
`not_preconnected_induce_compl_neighborSet` cannot be omitted. -/
theorem preconnected_induce_compl_neighborSet_top_one :
    (tokenGraph (⊤ : SimpleGraph (Fin 3)) 1).degree ⟨{0}, by decide⟩ =
        (tokenGraph (⊤ : SimpleGraph (Fin 3)) 1).minDegree ∧
      ((tokenGraph (⊤ : SimpleGraph (Fin 3)) 1).induce
        ((tokenGraph (⊤ : SimpleGraph (Fin 3)) 1).neighborSet ⟨{0}, by decide⟩)ᶜ).Preconnected := by
  let G := tokenGraph (⊤ : SimpleGraph (Fin 3)) 1
  let v₀ : tokenVerts (Fin 3) 1 := ⟨{0}, by decide⟩
  refine ⟨?_, ?_⟩
  · let e := tokenGraphOneIso (⊤ : SimpleGraph (Fin 3))
    have hmin : G.minDegree = (⊤ : SimpleGraph (Fin 3)).minDegree := e.minDegree_eq
    have hdeg : G.degree v₀ = (⊤ : SimpleGraph (Fin 3)).degree (e v₀) := (e.degree_eq v₀).symm
    have hev₀ : e v₀ = 0 := tokenGraphOneIso_apply_singleton _ 0 _
    rw [hdeg, hev₀, hmin, SimpleGraph.minDegree_top]
    decide
  · have h_eq : ∀ u : ↑(G.neighborSet v₀)ᶜ, u.1 = v₀ := by
      intro u
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp u.1.2
      by_cases hx0 : x = 0
      · exact Subtype.ext (hx.trans (by subst hx0; rfl))
      · exfalso
        apply u.2
        change G.Adj v₀ u.1
        rw [tokenGraph_adj_iff_insert_erase]
        refine ⟨0, by simp [v₀], x, by simp [v₀, hx0], Ne.symm hx0, ?_⟩
        rw [hx]
        simp [v₀]
    intro a b
    have hab : a = b := Subtype.ext ((h_eq a).trans (h_eq b).symm)
    rw [hab]

end CounterexampleGraph10

/-! ### 3. Glued-Cliques Non-Regular Example -/

section OutlookGluedGraph

/-- Graph on `Fin n` formed by gluing the left clique `{u | u.val < k}` and the right clique
`{u | k ≤ u.val}` along the single bridge edge between `0` and `k` (when `1 ≤ k < n`). -/
def outlookGluedGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    ((u.val < k ∧ v.val < k) ∨ (k ≤ u.val ∧ k ≤ v.val) ∨
     (u.val = 0 ∧ v.val = k) ∨ (u.val = k ∧ v.val = 0))
  symm.symm _ _ h := ⟨h.1.symm, by omega⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `outlookGluedGraph`. -/
theorem outlookGluedGraph_def (n k : ℕ) :
    (outlookGluedGraph n k).Adj = fun u v ↦ u ≠ v ∧
      ((u.val < k ∧ v.val < k) ∨ (k ≤ u.val ∧ k ≤ v.val) ∨
       (u.val = 0 ∧ v.val = k) ∨ (u.val = k ∧ v.val = 0)) :=
  rfl

@[simp, grind =]
theorem outlookGluedGraph_adj {n k : ℕ} (u v : Fin n) :
    (outlookGluedGraph n k).Adj u v ↔ u ≠ v ∧
      ((u.val < k ∧ v.val < k) ∨ (k ≤ u.val ∧ k ≤ v.val) ∨
       (u.val = 0 ∧ v.val = k) ∨ (u.val = k ∧ v.val = 0)) :=
  Iff.rfl

/-- Decidability of adjacency in `outlookGluedGraph n k`. -/
instance instDecidableRelOutlookGluedGraphAdj (n k : ℕ) :
    DecidableRel (outlookGluedGraph n k).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧
      ((u.val < k ∧ v.val < k) ∨ (k ≤ u.val ∧ k ≤ v.val) ∨
       (u.val = 0 ∧ v.val = k) ∨ (u.val = k ∧ v.val = 0)))
    (outlookGluedGraph_adj u v).symm

/-- Whenever `1 ≤ k` and `k < n`, the glued-cliques graph `outlookGluedGraph n k` is connected. -/
theorem connected_outlookGluedGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (outlookGluedGraph n k).Connected := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let vₖ : Fin n := ⟨k, hkn⟩
  have : Nonempty (Fin n) := ⟨v₀⟩
  have hadj₀ₖ : (outlookGluedGraph n k).Adj v₀ vₖ := by
    refine ⟨fun h ↦ ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have hv := congrArg Fin.val h
    simp [v₀, vₖ] at hv
    omega
  have hreach : ∀ u : Fin n, (outlookGluedGraph n k).Reachable v₀ u := by
    intro u
    by_cases huk : u.val < k
    · rcases eq_or_ne u v₀ with rfl | hne
      · exact .rfl
      · have hadj₀u : (outlookGluedGraph n k).Adj v₀ u :=
          ⟨hne.symm, Or.inl ⟨by simp [v₀]; omega, huk⟩⟩
        exact hadj₀u.reachable
    · rcases eq_or_ne u vₖ with rfl | hne
      · exact hadj₀ₖ.reachable
      · have hadjₖu : (outlookGluedGraph n k).Adj vₖ u :=
          ⟨hne.symm, Or.inr (Or.inl ⟨by simp [vₖ], by omega⟩)⟩
        exact hadj₀ₖ.reachable.trans hadjₖu.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- At `k = 1` with `2 ≤ n`, the complement `(outlookGluedGraph n 1)ᶜ` is not connected because
vertex `1` is adjacent to every other vertex in `outlookGluedGraph n 1` and hence isolated in the
complement. -/
theorem not_connected_compl_outlookGluedGraph_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ (outlookGluedGraph n 1)ᶜ.Connected := by
  intro hconn
  have hex : ∃ v₀ v₁ : Fin n, v₁ ≠ v₀ ∧
      ∀ w : Fin n, v₁ ≠ w → (outlookGluedGraph n 1).Adj v₁ w := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, fun w hne ↦ ⟨hne, ?_⟩⟩
    · intro h
      have hv := congrArg Fin.val h
      simp at hv
    · by_cases hw0 : w.val = 0
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hw0⟩))
      · exact Or.inr (Or.inl ⟨le_rfl, by omega⟩)
  obtain ⟨v₀, v₁, hv₁₀, h_univ⟩ := hex
  obtain ⟨p⟩ := hconn.preconnected v₁ v₀
  cases p with
  | nil => exact hv₁₀ rfl
  | @cons _ w _ hadj _ =>
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 (h_univ w hadj.1)

/-- For `2 ≤ k` and `2 * k + 1 ≤ n`, the complement `(outlookGluedGraph n k)ᶜ` is connected. -/
theorem connected_compl_outlookGluedGraph {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (outlookGluedGraph n k)ᶜ.Connected := by
  let v₁ : Fin n := ⟨1, by omega⟩
  let vₖ₁ : Fin n := ⟨k + 1, by omega⟩
  have : Nonempty (Fin n) := ⟨v₁⟩
  have hadj_right : ∀ w : Fin n, k ≤ w.val → (outlookGluedGraph n k)ᶜ.Adj v₁ w := fun w hw ↦ by
    rw [SimpleGraph.compl_adj]
    refine ⟨fun h ↦ by have := congrArg Fin.val h; simp [v₁] at this; omega, ?_⟩
    simp only [outlookGluedGraph_adj, not_and, v₁]
    omega
  have hadj_left : ∀ u : Fin n, u.val < k → (outlookGluedGraph n k)ᶜ.Adj vₖ₁ u := fun u hu ↦ by
    rw [SimpleGraph.compl_adj]
    refine ⟨fun h ↦ by have := congrArg Fin.val h; simp [vₖ₁] at this; omega, ?_⟩
    simp only [outlookGluedGraph_adj, not_and, vₖ₁]
    omega
  have hreach : ∀ u : Fin n, (outlookGluedGraph n k)ᶜ.Reachable v₁ u := fun u ↦ by
    by_cases hu : k ≤ u.val
    · exact (hadj_right u hu).reachable
    · exact (hadj_right vₖ₁ (by simp [vₖ₁])).reachable.trans (hadj_left u (by omega)).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- The `k`-element vertex subset `{0, ..., k - 1}` forming the left clique of
`outlookGluedGraph n k`. -/
def outlookLeftSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ u.val < k

/-- Definitional unfolding of `outlookLeftSet`. -/
theorem outlookLeftSet_def (n k : ℕ) :
    outlookLeftSet n k = Finset.univ.filter fun u : Fin n ↦ u.val < k :=
  rfl

@[simp, grind =]
theorem mem_outlookLeftSet {n k : ℕ} (u : Fin n) :
    u ∈ outlookLeftSet n k ↔ u.val < k := by
  simp [outlookLeftSet]

/-- A `k`-element vertex subset `{k + 1, ..., 2 * k}` inside the right clique of
`outlookGluedGraph n k` avoiding the bridge vertex `k`. -/
def outlookRightSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ k + 1 ≤ u.val ∧ u.val < 2 * k + 1

/-- Definitional unfolding of `outlookRightSet`. -/
theorem outlookRightSet_def (n k : ℕ) :
    outlookRightSet n k = Finset.univ.filter fun u : Fin n ↦ k + 1 ≤ u.val ∧ u.val < 2 * k + 1 :=
  rfl

@[simp, grind =]
theorem mem_outlookRightSet {n k : ℕ} (u : Fin n) :
    u ∈ outlookRightSet n k ↔ k + 1 ≤ u.val ∧ u.val < 2 * k + 1 := by
  simp [outlookRightSet]

/-- When `k ≤ n`, `outlookLeftSet n k` has cardinality `k`. -/
theorem card_outlookLeftSet {n k : ℕ} (hkn : k ≤ n) :
    (outlookLeftSet n k).card = k := by
  refine (Finset.card_bij (fun (u : Fin n) (hu : u ∈ outlookLeftSet n k) ↦
      (⟨u.val, (mem_outlookLeftSet _).mp hu⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    (fun i _ ↦ ⟨⟨i.val, i.isLt.trans_le hkn⟩, (mem_outlookLeftSet _).mpr i.isLt,
      Fin.ext rfl⟩)).trans (Finset.card_fin k)

/-- When `2 * k + 1 ≤ n`, `outlookRightSet n k` has cardinality `k`. -/
theorem card_outlookRightSet {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    (outlookRightSet n k).card = k := by
  refine (Finset.card_bij (fun (u : Fin n) (hu : u ∈ outlookRightSet n k) ↦
      (⟨u.val - (k + 1), by have := (mem_outlookRightSet _).mp hu; omega⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ hu₁ u₂ hu₂ h ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin k → ℕ) h
      have h₁ := (mem_outlookRightSet _).mp hu₁
      have h₂ := (mem_outlookRightSet _).mp hu₂
      dsimp at hv; omega))
    (fun i _ ↦ ⟨⟨k + 1 + i.val, by omega⟩,
      (mem_outlookRightSet _).mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)).trans (Finset.card_fin k)

private lemma degree_outlookGluedGraph_one_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (outlookGluedGraph n k).degree ⟨1, by omega⟩ = k - 1 := by
  let v₁ : Fin n := ⟨1, by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h_eq : (outlookGluedGraph n k).neighborFinset v₁ = (outlookLeftSet n k).erase v₁ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, mem_outlookLeftSet,
      outlookGluedGraph_adj]
    refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, ?_⟩,
      fun ⟨hne, hw⟩ ↦ ⟨hne.symm, Or.inl ⟨by simp [v₁]; omega, hw⟩⟩⟩
    simp [v₁] at h
    omega
  rw [h_eq, Finset.card_erase_of_mem ((mem_outlookLeftSet _).mpr (by simp [v₁]; omega)),
    card_outlookLeftSet hkn]

private lemma degree_outlookGluedGraph_k_add_one_eq {n k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 1 ≤ n) :
    (outlookGluedGraph n k).degree ⟨k + 1, by omega⟩ = n - k - 1 := by
  let vₖ₁ : Fin n := ⟨k + 1, by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h_eq : (outlookGluedGraph n k).neighborFinset vₖ₁ = (outlookLeftSet n k)ᶜ.erase vₖ₁ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_compl,
      mem_outlookLeftSet, not_lt, outlookGluedGraph_adj]
    refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, ?_⟩,
      fun ⟨hne, hw⟩ ↦ ⟨hne.symm, Or.inr (Or.inl ⟨by simp [vₖ₁], hw⟩)⟩⟩
    simp [vₖ₁] at h
    omega
  have hv_mem : vₖ₁ ∈ (outlookLeftSet n k)ᶜ := by simp [vₖ₁]
  rw [h_eq, Finset.card_erase_of_mem hv_mem, Finset.card_compl, Fintype.card_fin,
    card_outlookLeftSet (by omega)]

/-- For `2 ≤ k` and `2 * k + 1 ≤ n`, `outlookGluedGraph n k` is not regular of any degree `d`
(vertex `1` has degree `k - 1` while vertex `k + 1` has degree `n - k - 1`). -/
theorem not_exists_isRegularOfDegree_outlookGluedGraph {n k : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ¬ ∃ d, (outlookGluedGraph n k).IsRegularOfDegree d := by
  rintro ⟨d, hreg⟩
  have h1 : (outlookGluedGraph n k).degree ⟨1, by omega⟩ = d := hreg ⟨1, by omega⟩
  have hk1 : (outlookGluedGraph n k).degree ⟨k + 1, by omega⟩ = d := hreg ⟨k + 1, by omega⟩
  rw [degree_outlookGluedGraph_one_eq hk (by omega)] at h1
  rw [degree_outlookGluedGraph_k_add_one_eq hk hn] at hk1
  omega

private lemma inducedEdgeCount_eq_choose_two_of_clique {V : Type*}
    (L : SimpleGraph V) [DecidableRel L.Adj] {s : Finset V}
    (hclique : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → L.Adj u v) :
    inducedEdgeCount L s = s.card.choose 2 := by
  classical
  have h_inter : L.interedges s s = s.offDiag := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mk_mem_interedges_iff, Finset.mem_offDiag]
    exact ⟨fun ⟨hu, hv, hadj⟩ ↦ ⟨hu, hv, hadj.ne⟩,
      fun ⟨hu, hv, hne⟩ ↦ ⟨hu, hv, hclique u hu v hv hne⟩⟩
  have h2 := two_mul_inducedEdgeCount_eq_card_interedges L s
  rw [h_inter, Finset.offDiag_card] at h2
  have hchoose : 2 * s.card.choose 2 = s.card * s.card - s.card := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s.card).two_dvd]
    rcases s.card with _ | m
    · simp
    · simp [Nat.add_one_mul, Nat.mul_add_one]
  omega

private lemma isDensestKSubgraph_of_inducedEdgeCount_eq_choose {V : Type*} (L : SimpleGraph V)
    [DecidableRel L.Adj] {k : ℕ} {s : Finset V} (hs : s.card = k)
    (hedge : inducedEdgeCount L s = k.choose 2) :
    IsDensestKSubgraph L k s := by
  refine ⟨hs, fun t ht ↦ ?_⟩
  rw [subgraphDensity_def, subgraphDensity_def, hs, ht, hedge]
  have htle : inducedEdgeCount L t ≤ k.choose 2 := by
    rw [inducedEdgeCount_def, ← ht]
    simpa [Fintype.card_coe] using (L.induce (t : Set V)).card_edgeFinset_le_card_choose_two
  exact div_le_div_of_nonneg_right (by exact_mod_cast htle) (by positivity)

/-- When `k ≤ n`, `outlookLeftSet n k` induces a `k`-clique with `k.choose 2` edges in
`outlookGluedGraph n k`. -/
theorem inducedEdgeCount_outlookLeftSet {n k : ℕ} (hkn : k ≤ n) :
    inducedEdgeCount (outlookGluedGraph n k) (outlookLeftSet n k) = k.choose 2 := by
  rw [inducedEdgeCount_eq_choose_two_of_clique, card_outlookLeftSet hkn]
  intro u hu v hv hne
  exact ⟨hne, Or.inl ⟨(mem_outlookLeftSet _).mp hu, (mem_outlookLeftSet _).mp hv⟩⟩

/-- When `2 * k + 1 ≤ n`, `outlookRightSet n k` induces a `k`-clique with `k.choose 2` edges in
`outlookGluedGraph n k`. -/
theorem inducedEdgeCount_outlookRightSet {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    inducedEdgeCount (outlookGluedGraph n k) (outlookRightSet n k) = k.choose 2 := by
  rw [inducedEdgeCount_eq_choose_two_of_clique, card_outlookRightSet hn]
  intro u hu v hv hne
  have hu' := ((mem_outlookRightSet _).mp hu).1
  have hv' := ((mem_outlookRightSet _).mp hv).1
  exact ⟨hne, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩

/-- When `k ≤ n`, `outlookLeftSet n k` is a densest `k`-subgraph of `outlookGluedGraph n k`. -/
theorem isDensestKSubgraph_outlookLeftSet {n k : ℕ} (hkn : k ≤ n) :
    IsDensestKSubgraph (outlookGluedGraph n k) k (outlookLeftSet n k) :=
  isDensestKSubgraph_of_inducedEdgeCount_eq_choose (outlookGluedGraph n k)
    (card_outlookLeftSet hkn) (inducedEdgeCount_outlookLeftSet hkn)

/-- When `2 * k + 1 ≤ n`, `outlookRightSet n k` is a densest `k`-subgraph of
`outlookGluedGraph n k`. -/
theorem isDensestKSubgraph_outlookRightSet {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    IsDensestKSubgraph (outlookGluedGraph n k) k (outlookRightSet n k) :=
  isDensestKSubgraph_of_inducedEdgeCount_eq_choose (outlookGluedGraph n k)
    (card_outlookRightSet hn) (inducedEdgeCount_outlookRightSet hn)

/-- For `2 * k + 1 ≤ n`, `outlookLeftSet n k` and `outlookRightSet n k` have identical induced
subgraph density in `outlookGluedGraph n k`. -/
theorem subgraphDensity_outlookLeftSet_eq_outlookRightSet {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    subgraphDensity (outlookGluedGraph n k) (outlookLeftSet n k) =
      subgraphDensity (outlookGluedGraph n k) (outlookRightSet n k) := by
  rw [subgraphDensity_def, subgraphDensity_def, card_outlookLeftSet (by omega),
    card_outlookRightSet hn, inducedEdgeCount_outlookLeftSet (by omega),
    inducedEdgeCount_outlookRightSet hn]

/-- Whenever `1 ≤ k` and `k < n`, the left clique `outlookLeftSet n k` has degree $1$ in
`tokenGraph (outlookGluedGraph n k) k`, corresponding to the single bridge edge `{0, k}`. -/
theorem degree_tokenGraph_outlookLeftSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (tokenGraph (outlookGluedGraph n k) k).degree
      ⟨outlookLeftSet n k, card_outlookLeftSet hkn.le⟩ = 1 := by
  rw [degree_tokenGraph_eq_card_interedges]
  let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨k, hkn⟩)
  have h_eq : (outlookGluedGraph n k).interedges (outlookLeftSet n k) (outlookLeftSet n k)ᶜ =
      {p₀} := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mk_mem_interedges_iff, mem_outlookLeftSet, Finset.mem_compl, not_lt,
      outlookGluedGraph_adj, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p₀]
    refine ⟨fun ⟨hu, hv, _, h⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
    · omega
    · refine ⟨by omega, by omega, fun heq ↦ ?_, Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))⟩
      have hval := congrArg Fin.val heq
      omega
  rw [h_eq, Finset.card_singleton]

/-- Whenever `1 ≤ k` and `k < n`, the minimum degree of `tokenGraph (outlookGluedGraph n k) k` is
$1$, attained by `outlookLeftSet n k`. -/
theorem minDegree_tokenGraph_outlookGluedGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (tokenGraph (outlookGluedGraph n k) k).minDegree = 1 := by
  let sL : tokenVerts (Fin n) k := ⟨outlookLeftSet n k, card_outlookLeftSet hkn.le⟩
  have : Nonempty (tokenVerts (Fin n) k) := ⟨sL⟩
  apply le_antisymm
  · simpa [sL, degree_tokenGraph_outlookLeftSet hk1 hkn] using
      (tokenGraph (outlookGluedGraph n k) k).minDegree_le_degree sL
  · obtain ⟨s, hs⟩ := (tokenGraph (outlookGluedGraph n k) k).exists_minimal_degree_vertex
    rw [hs]
    have hconn := connected_tokenGraph (connected_outlookGluedGraph hk1 hkn)
      (by simpa using hkn.le)
    have hs_ne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    have hsc_ne : s.1ᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin, s.2]; omega)
    obtain ⟨u, hu⟩ := hs_ne
    obtain ⟨v, hv⟩ := hsc_ne
    have hex_t : ∃ t : tokenVerts (Fin n) k, s ≠ t := by
      refine ⟨⟨insert v (s.1.erase u), by
        rw [Finset.card_insert_of_notMem (fun h ↦ Finset.mem_compl.mp hv
          (Finset.mem_of_mem_erase h)), Finset.card_erase_add_one hu, s.2]⟩, fun h ↦ ?_⟩
      have hv_in : v ∈ s.1 := by
        rw [congrArg Subtype.val h]
        exact Finset.mem_insert_self _ _
      exact Finset.mem_compl.mp hv hv_in
    obtain ⟨t, hst⟩ := hex_t
    obtain ⟨p⟩ := hconn.preconnected s t
    cases p with
    | nil => exact absurd rfl hst
    | @cons _ w _ hadj _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩

/-- For `2 ≤ k` and `2 * k + 1 ≤ n`, every `k`-subset `t` contained in the right clique
`{u | k ≤ u.val}` has token degree at least `k`, and in particular strictly greater than $1$. -/
theorem one_lt_degree_tokenGraph_of_subset_right {n k : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (t : tokenVerts (Fin n) k)
    (ht : ∀ u ∈ t.1, k ≤ u.val) :
    1 < (tokenGraph (outlookGluedGraph n k) k).degree t := by
  rw [degree_tokenGraph_eq_card_interedges]
  let R : Finset (Fin n) := (outlookLeftSet n k)ᶜ
  have hR_card : R.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, card_outlookLeftSet (by omega)]
  obtain ⟨w, hwR, hwt⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := t.1) (t := R) (by rw [t.2, hR_card]; omega)
  have hwk : k ≤ w.val := by
    simpa [R] using hwR
  have htle : t.1.card ≤ ((outlookGluedGraph n k).interedges t.1 t.1ᶜ).card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ (u, w)) ?_
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    intro u hu
    rw [Finset.mem_coe] at hu ⊢
    refine (outlookGluedGraph n k).mk_mem_interedges_iff.mpr
      ⟨hu, Finset.mem_compl.mpr hwt, ⟨fun heq ↦ hwt (heq ▸ hu),
        Or.inr (Or.inl ⟨ht u hu, hwk⟩)⟩⟩
  have hcard := t.2
  omega

/-- For `2 ≤ k` and `2 * k + 1 ≤ n`, the left clique `outlookLeftSet n k` has strictly smaller
token degree than every `k`-subset `t` contained in the right clique `{u | k ≤ u.val}`. -/
theorem degree_tokenGraph_outlookLeftSet_lt_of_subset_right {n k : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (t : tokenVerts (Fin n) k)
    (ht : ∀ u ∈ t.1, k ≤ u.val) :
    (tokenGraph (outlookGluedGraph n k) k).degree
      ⟨outlookLeftSet n k, card_outlookLeftSet (by omega)⟩ <
      (tokenGraph (outlookGluedGraph n k) k).degree t := by
  rw [degree_tokenGraph_outlookLeftSet (by omega) (by omega)]
  exact one_lt_degree_tokenGraph_of_subset_right hk hn t ht

/-- For `2 ≤ k` and `2 * k + 1 ≤ n`, although `outlookLeftSet n k` and `outlookRightSet n k` are
both densest `k`-subgraphs of `outlookGluedGraph n k` with identical density, the left clique has
strictly smaller degree in `tokenGraph (outlookGluedGraph n k) k` than `outlookRightSet n k`. -/
theorem degree_tokenGraph_outlookLeftSet_lt_outlookRightSet {n k : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (tokenGraph (outlookGluedGraph n k) k).degree
      ⟨outlookLeftSet n k, card_outlookLeftSet (by omega)⟩ <
      (tokenGraph (outlookGluedGraph n k) k).degree
        ⟨outlookRightSet n k, card_outlookRightSet hn⟩ := by
  apply degree_tokenGraph_outlookLeftSet_lt_of_subset_right hk hn
  intro u hu
  have h := ((mem_outlookRightSet _).mp hu).1
  omega

end OutlookGluedGraph

end Papers.arxiv_2301_04367
