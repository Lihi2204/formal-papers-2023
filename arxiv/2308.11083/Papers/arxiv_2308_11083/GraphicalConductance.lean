module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2308_11083.ProbVectors

/-!
# Graph Conductance and Graphical Allocation Probability Vectors

This module formalizes cut-edge counts, conductance of $d$-regular graphs, the rank-indexed
probability allocation vector of graphical balanced allocation $\mathrm{Graphical}(G)$, and the
prefix-sum, suffix-sum, and $\mathcal{C}_1$/$\mathcal{C}_2$ expansion bounds for `arXiv:2308.11083`:
1. Symmetry of higher-index tie-breaking (`chooseLighterHigherIndex_comm`), lifting bin selection to
   undirected edges (`chooseLighterEdge`), and the two-to-one fiberwise correspondence between
   ordered adjacent pairs `G.interedges univ univ` and undirected edges `G.edgeFinset`.
2. Cut-edge counts `cutEdgeCount`, cut symmetry, degree-sum cut identities, graph conductance
   `graphConductance`, positivity characterization, the strict upper bound
   `graphConductance G d < 1` for $n \ge 4$, and complete-graph conductance witnesses.
3. The graphical rank-allocation probability vector `graphicalProbVec`, equivalence between
   uniform undirected-edge sampling and uniform ordered-adjacent-pair sampling, prefix-sum and
   suffix-sum expansion inequalities, and Conditions $\mathcal{C}_1$ and $\mathcal{C}_2$.

## Main declarations

* `Papers.arxiv_2308_11083.chooseLighterHigherIndex_comm`,
  `Papers.arxiv_2308_11083.chooseLighterEdge`
* `Papers.arxiv_2308_11083.cutEdgeCount`,
  `Papers.arxiv_2308_11083.card_interedges_self_add_cutEdgeCount`,
  `Papers.arxiv_2308_11083.card_interedges_univ_of_isRegularOfDegree`,
  `Papers.arxiv_2308_11083.two_mul_card_edgeFinset_of_isRegularOfDegree`,
  `Papers.arxiv_2308_11083.graphConductance`,
  `Papers.arxiv_2308_11083.graphConductance_lt_one_of_four_le`,
  `Papers.arxiv_2308_11083.isRegularOfDegree_top`,
  `Papers.arxiv_2308_11083.graphConductance_top_pos`
* `Papers.arxiv_2308_11083.graphicalProbVec`,
  `Papers.arxiv_2308_11083.graphicalProbVec_eq_interedges`,
  `Papers.arxiv_2308_11083.isProbVec_graphicalProbVec`,
  `Papers.arxiv_2308_11083.prefixSum_graphicalProbVec_le`,
  `Papers.arxiv_2308_11083.suffixSum_graphicalProbVec_ge`,
  `Papers.arxiv_2308_11083.isCondC2_graphicalProbVec`,
  `Papers.arxiv_2308_11083.isCondC1_graphicalProbVec`,
  `Papers.arxiv_2308_11083.isCondC1_graphicalProbVec_of_four_le`,
  `Papers.arxiv_2308_11083.isCondC1_graphicalProbVec_min`,
  `Papers.arxiv_2308_11083.graphicalProbVec_top_apply`

## Source correspondence

* `arXiv:2308.11083`, `\label{sec:notation_and_processes}` (`\Graphical(G)`):
  `chooseLighterHigherIndex_comm`, `chooseLighterEdge`, `graphicalProbVec`,
  `graphicalProbVec_eq_interedges`, `graphicalProbVec_top_apply`.
* `arXiv:2308.11083`, `\label{sec:weighted_graphical}` and `\label{lem:expansion}`:
  `cutEdgeCount`, `graphConductance`, `isProbVec_graphicalProbVec`,
  `prefixSum_graphicalProbVec_le`, `suffixSum_graphicalProbVec_ge`,
  `isCondC2_graphicalProbVec`, `graphConductance_lt_one_of_four_le`,
  `isCondC1_graphicalProbVec`, `isCondC1_graphicalProbVec_of_four_le`,
  `isCondC1_graphicalProbVec_min`, `graphConductance_top_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti

/-! ### 1. Undirected Edge Tie-Breaking and Ordered-Pair Correspondence -/

section EdgeTieBreaking

/-- `chooseLighterHigherIndex x` is symmetric in its two candidate bins, since `binRank x` is a
permutation and `max` is commutative. -/
theorem chooseLighterHigherIndex_comm {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) :
    chooseLighterHigherIndex x i₁ i₂ = chooseLighterHigherIndex x i₂ i₁ := by
  apply (binRank x).injective
  rw [binRank_chooseLighterHigherIndex, binRank_chooseLighterHigherIndex, max_comm]

/-- Undirected-edge bin selector lifting `chooseLighterHigherIndex x` to `Sym2 (Fin n)`. -/
noncomputable def chooseLighterEdge {n : ℕ} (x : Fin n → ℝ) : Sym2 (Fin n) → Fin n :=
  Sym2.lift ⟨chooseLighterHigherIndex x, chooseLighterHigherIndex_comm x⟩

lemma chooseLighterEdge_def {n : ℕ} (x : Fin n → ℝ) :
    chooseLighterEdge x =
      Sym2.lift ⟨chooseLighterHigherIndex x, chooseLighterHigherIndex_comm x⟩ := by rfl

@[simp, grind =]
theorem chooseLighterEdge_mk {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) :
    chooseLighterEdge x s(i₁, i₂) = chooseLighterHigherIndex x i₁ i₂ := by rfl

theorem binRank_chooseLighterEdge_mk {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) :
    binRank x (chooseLighterEdge x s(i₁, i₂)) = max (binRank x i₁) (binRank x i₂) :=
  binRank_chooseLighterHigherIndex x i₁ i₂

private lemma card_fiber_interedges_univ_eq_two {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    ((G.interedges univ univ).filter fun p : Fin n × Fin n ↦ s(p.1, p.2) = e).card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hpair : (u, v) ≠ (v, u) := fun h ↦ G.ne_of_adj hadj (Prod.mk.inj h).1
    have hset : ((G.interedges univ univ).filter fun p : Fin n × Fin n ↦ s(p.1, p.2) = s(u, v)) =
        {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, SimpleGraph.mem_interedges_iff, mem_univ, true_and, Sym2.eq,
        Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, mem_insert, mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
        ⟨h.elim (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hadj) (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hadj.symm), h⟩⟩
    rw [hset, card_pair hpair]

/-- Two-to-one fiberwise sum identity relating ordered adjacent pairs `G.interedges univ univ` and
undirected edges `G.edgeFinset`. -/
theorem sum_interedges_univ_eq_two_mul_sum_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (g : Sym2 (Fin n) → ℝ) :
    (∑ p ∈ G.interedges univ univ, g s(p.1, p.2)) = 2 * ∑ e ∈ G.edgeFinset, g e := by
  have hmaps : ∀ p ∈ G.interedges univ univ, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ by
    simpa [SimpleGraph.mem_edgeFinset] using ((G.mem_interedges_iff).mp hp).2.2
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  have hconst : (∑ p ∈ (G.interedges univ univ).filter (fun p ↦ s(p.1, p.2) = e), g s(p.1, p.2)) =
      ∑ _p ∈ (G.interedges univ univ).filter (fun p ↦ s(p.1, p.2) = e), g e :=
    sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
  rw [hconst, sum_const, card_fiber_interedges_univ_eq_two G he, nsmul_eq_mul, Nat.cast_ofNat]

/-- Every undirected edge in `G.edgeFinset` corresponds to two ordered adjacent pairs in
`G.interedges univ univ`. -/
theorem card_interedges_univ_eq_two_mul_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (G.interedges univ univ).card = 2 * G.edgeFinset.card := by
  have h := sum_interedges_univ_eq_two_mul_sum_edgeFinset G (fun _ ↦ (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end EdgeTieBreaking

/-! ### 2. Cut-Edge Counts, Degree-Sum Identities, and Graph Conductance -/

section Conductance

/-- Number of edges crossing the cut $(S, V \setminus S)$ in a simple graph $G$ on `Fin n`,
counting each undirected cut edge once. -/
def cutEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : ℕ :=
  (G.interedges S Sᶜ).card

lemma cutEdgeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    cutEdgeCount G S = (G.interedges S Sᶜ).card := by rfl

@[simp, grind =]
theorem cutEdgeCount_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutEdgeCount G ∅ = 0 := by simp [cutEdgeCount_def]

@[simp, grind =]
theorem cutEdgeCount_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutEdgeCount G univ = 0 := by
  rw [cutEdgeCount_def, compl_univ, SimpleGraph.interedges_def, product_empty, filter_empty,
    card_empty]

/-- Cut symmetry $|E(S^c, S)| = |E(S, S^c)|$. -/
theorem cutEdgeCount_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    cutEdgeCount G Sᶜ = cutEdgeCount G S := by
  have := G.symm
  rw [cutEdgeCount_def, cutEdgeCount_def, compl_compl]
  exact Rel.card_interedges_comm Sᶜ S

/-- `cutEdgeCount G S` equals the number of undirected edges in `G.edgeFinset` having one endpoint
in `S` and the other in `Sᶜ`. -/
theorem cutEdgeCount_eq_card_edgeFinset_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    cutEdgeCount G S =
      (G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v)).card := by
  rw [cutEdgeCount_def]
  refine card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rw [G.mk_mem_interedges_iff] at hp
    exact mem_filter.mpr ⟨by simpa [SimpleGraph.mem_edgeFinset] using hp.2.2,
      u, hp.1, v, hp.2.1, rfl⟩
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    rw [G.mk_mem_interedges_iff] at hp₁ hp₂
    rw [Sym2.eq, Sym2.rel_iff'] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim ((mem_compl.mp hp₂.2.1) hp₁.1)
  · intro e he
    obtain ⟨hadj, u, hu, v, hv, rfl⟩ := by simpa [mem_filter, SimpleGraph.mem_edgeFinset] using he
    exact ⟨(u, v), (G.mk_mem_interedges_iff).mpr ⟨hu, mem_compl.mpr hv, hadj⟩, rfl⟩

/-- Vertex-degree sum over $S$ splits into internal ordered adjacent pairs in $S \times S$ plus
cut edges between $S$ and $S^c$. -/
theorem sum_degree_eq_card_interedges_add_cutEdgeCount {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    (∑ u ∈ S, G.degree u) = (G.interedges S S).card + cutEdgeCount G S := by
  have hpart : G.interedges S univ = G.interedges S S ∪ G.interedges S Sᶜ := by
    ext ⟨u, v⟩
    simp only [G.mk_mem_interedges_iff, mem_univ, mem_union, mem_compl]
    tauto
  have hdisj : Disjoint (G.interedges S S) (G.interedges S Sᶜ) :=
    G.interedges_disjoint_right S disjoint_compl_right
  have hcard_univ : (G.interedges S univ).card = ∑ u ∈ S, G.degree u := by
    rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, card_biUnion]
    · refine sum_congr rfl fun u _ ↦ ?_
      rw [card_map, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    · intro u _ v _ huv
      change Disjoint _ _
      rw [disjoint_left]
      intro p hpu hpv
      simp only [mem_map, mem_filter, mem_univ, true_and] at hpu hpv
      obtain ⟨w₁, _, rfl⟩ := hpu
      obtain ⟨w₂, _, h2⟩ := hpv
      exact huv (Prod.mk.inj h2).1.symm
  rw [cutEdgeCount_def, ← card_union_of_disjoint hdisj, ← hpart, hcard_univ]

/-- For a $d$-regular graph $G$, $d |S| = |E_{\mathrm{ord}}(S, S)| + |E(S, V \setminus S)|$. -/
theorem card_interedges_self_add_cutEdgeCount {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) (S : Finset (Fin n)) :
    (G.interedges S S).card + cutEdgeCount G S = d * S.card := by
  rw [← sum_degree_eq_card_interedges_add_cutEdgeCount]
  simp [hreg.degree_eq, mul_comm]

/-- For a $d$-regular graph $G$ on `Fin n`, `G.interedges univ univ` has cardinality $d n$. -/
theorem card_interedges_univ_of_isRegularOfDegree {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) :
    (G.interedges univ univ).card = d * n := by
  simpa using card_interedges_self_add_cutEdgeCount hreg univ

/-- Handshaking identity $2 |E(G)| = d n$ for a $d$-regular graph $G$ on `Fin n`. -/
theorem two_mul_card_edgeFinset_of_isRegularOfDegree {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = d * n := by
  rw [← card_interedges_univ_eq_two_mul_card_edgeFinset,
    card_interedges_univ_of_isRegularOfDegree hreg]

lemma cutSubsets_nonempty {n : ℕ} (hn : 2 ≤ n) :
    ((univ : Finset (Finset (Fin n))).filter
      fun S ↦ 1 ≤ S.card ∧ (S.card : ℝ) ≤ (n : ℝ) / 2).Nonempty := by
  refine ⟨{⟨0, by omega⟩}, mem_filter.mpr ⟨mem_univ _, by simp, ?_⟩⟩
  simp only [card_singleton, Nat.cast_one]
  linarith [show (2 : ℝ) ≤ (n : ℝ) from Nat.ofNat_le_cast.mpr hn]

/-- Conductance $\phi(G) = \min_{1 \le |S| \le n / 2} |E(S, V \setminus S)| / (|S| \cdot d)$ of a
$d$-regular graph $G$ on `Fin n` (taking value $0$ in degenerate cases $n < 2$ or $d = 0$). -/
noncomputable def graphConductance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ 1 ≤ d then
    ((univ : Finset (Finset (Fin n))).filter
      fun S ↦ 1 ≤ S.card ∧ (S.card : ℝ) ≤ (n : ℝ) / 2).inf'
      (cutSubsets_nonempty h.1)
      (fun S ↦ (cutEdgeCount G S : ℝ) / ((S.card : ℝ) * (d : ℝ)))
  else 0

lemma graphConductance_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    graphConductance G d =
      if h : 2 ≤ n ∧ 1 ≤ d then
        ((univ : Finset (Finset (Fin n))).filter
          fun S ↦ 1 ≤ S.card ∧ (S.card : ℝ) ≤ (n : ℝ) / 2).inf'
          (cutSubsets_nonempty h.1)
          (fun S ↦ (cutEdgeCount G S : ℝ) / ((S.card : ℝ) * (d : ℝ)))
      else 0 := by rfl

theorem graphConductance_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) :
    0 ≤ graphConductance G d := by
  rw [graphConductance_def]
  split_ifs with h
  · exact le_inf' _ _ fun S _ ↦ by positivity
  · exact le_rfl

/-- Cut-ratio bound: for $n \ge 2$, $d \ge 1$, and any $S \subseteq \mathrm{Fin}\, n$ with
$1 \le |S| \le n / 2$, $\phi(G) |S| d \le |E(S, V \setminus S)|$. -/
theorem graphConductance_mul_le_cutEdgeCount {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hd : 1 ≤ d) {S : Finset (Fin n)}
    (hS1 : 1 ≤ S.card) (hS2 : (S.card : ℝ) ≤ (n : ℝ) / 2) :
    graphConductance G d * ((S.card : ℝ) * (d : ℝ)) ≤ (cutEdgeCount G S : ℝ) := by
  have hden_pos : (0 : ℝ) < (S.card : ℝ) * (d : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr hd)
  rw [← le_div_iff₀ hden_pos, graphConductance_def, dite_eq_left ⟨hn, hd⟩]
  exact inf'_le _ (mem_filter.mpr ⟨mem_univ S, hS1, hS2⟩)

/-- Greatest-lower-bound characterization of `graphConductance` for $n \ge 2$ and $d \ge 1$. -/
theorem le_graphConductance_iff {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) {c : ℝ} :
    c ≤ graphConductance G d ↔
      ∀ S : Finset (Fin n), 1 ≤ S.card → (S.card : ℝ) ≤ (n : ℝ) / 2 →
        c ≤ (cutEdgeCount G S : ℝ) / ((S.card : ℝ) * (d : ℝ)) := by
  rw [graphConductance_def, dite_eq_left ⟨hn, hd⟩, le_inf'_iff]
  exact ⟨fun h S hS1 hS2 ↦ h S (mem_filter.mpr ⟨mem_univ S, hS1, hS2⟩),
    fun h S hS ↦ h S (mem_filter.mp hS).2.1 (mem_filter.mp hS).2.2⟩

/-- For $n \ge 2$ and $d \ge 1$, `0 < graphConductance G d` holds iff every subset $S$ with
$1 \le |S| \le n / 2$ has at least one edge crossing the cut $(S, V \setminus S)$. -/
theorem graphConductance_pos_iff {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) :
    0 < graphConductance G d ↔
      ∀ S : Finset (Fin n), 1 ≤ S.card → (S.card : ℝ) ≤ (n : ℝ) / 2 → 0 < cutEdgeCount G S := by
  rw [graphConductance_def, dite_eq_left ⟨hn, hd⟩, lt_inf'_iff]
  refine ⟨fun h S hS1 hS2 ↦ ?_, fun h S hS ↦ ?_⟩
  · have hpos := h S (mem_filter.mpr ⟨mem_univ S, hS1, hS2⟩)
    by_contra h0
    simp [show cutEdgeCount G S = 0 by omega] at hpos
  · obtain ⟨_, hS1, hS2⟩ := mem_filter.mp hS
    exact div_pos (Nat.cast_pos.mpr (h S hS1 hS2))
      (mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr hd))

/-- For any $d$-regular graph $G$ on `Fin n`, $\phi(G) \le 1$. -/
theorem graphConductance_le_one {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) :
    graphConductance G d ≤ 1 := by
  by_cases h : 2 ≤ n ∧ 1 ≤ d
  · obtain ⟨hn, hd⟩ := h
    let S : Finset (Fin n) := {⟨0, by omega⟩}
    have hS1 : 1 ≤ S.card := by simp [S]
    have hS2 : (S.card : ℝ) ≤ (n : ℝ) / 2 := by
      simp only [S, card_singleton, Nat.cast_one]
      linarith [show (2 : ℝ) ≤ (n : ℝ) from Nat.ofNat_le_cast.mpr hn]
    have hmul := graphConductance_mul_le_cutEdgeCount G hn hd hS1 hS2
    have hcut_le : cutEdgeCount G S ≤ d * S.card := by
      have hsum := card_interedges_self_add_cutEdgeCount hreg S
      omega
    have hden_pos : (0 : ℝ) < (S.card : ℝ) * (d : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr hd)
    have hcast : (cutEdgeCount G S : ℝ) ≤ (d : ℝ) * (S.card : ℝ) := by exact_mod_cast hcut_le
    exact le_of_mul_le_mul_right (by linarith) hden_pos
  · rw [graphConductance_def, dite_eq_right h]
    exact zero_le_one

/-- For every $n \ge 4$ and $d \ge 1$, any $d$-regular graph $G$ on `Fin n` satisfies
$\phi(G) < 1$ (since an edge $\{u, v\}$ forms a $2$-vertex cut of size at most $2 d - 2 < 2 d$). -/
theorem graphConductance_lt_one_of_four_le {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 4 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) :
    graphConductance G d < 1 := by
  let u : Fin n := ⟨0, by omega⟩
  have hdeg : 0 < (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq u]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg
  have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have huv : u ≠ v := G.ne_of_adj hadj
  let S : Finset (Fin n) := {u, v}
  have hScard : S.card = 2 := card_pair huv
  have hS2 : (S.card : ℝ) ≤ (n : ℝ) / 2 := by
    rw [hScard, Nat.cast_ofNat]
    linarith [show (4 : ℝ) ≤ (n : ℝ) from Nat.ofNat_le_cast.mpr hn]
  have hint_ge : 2 ≤ (G.interedges S S).card := by
    have hpair_ne : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.mk.inj h).1
    have hsub : ({(u, v), (v, u)} : Finset (Fin n × Fin n)) ⊆ G.interedges S S := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp'
      · exact (G.mk_mem_interedges_iff).mpr
          ⟨mem_insert_self u {v}, mem_insert_of_mem (mem_singleton_self v), hadj⟩
      · rw [mem_singleton.mp hp']
        exact (G.mk_mem_interedges_iff).mpr
          ⟨mem_insert_of_mem (mem_singleton_self v), mem_insert_self u {v}, hadj.symm⟩
    exact (card_pair hpair_ne).symm.le.trans (card_le_card hsub)
  have hcut_lt : cutEdgeCount G S < 2 * d := by
    have hsum := card_interedges_self_add_cutEdgeCount hreg S
    rw [hScard] at hsum
    omega
  have hmul := graphConductance_mul_le_cutEdgeCount G (by omega) hd (by omega) hS2
  rw [hScard, Nat.cast_ofNat] at hmul
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hcut_real : (cutEdgeCount G S : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hcut_lt
  exact lt_of_mul_lt_mul_right (hmul.trans_lt (by linarith)) hden_pos.le

/-- Concrete regularity witness: the complete graph $\top$ on `Fin n` is $(n - 1)$-regular. -/
theorem isRegularOfDegree_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin n))

/-- Concrete conductance witness: for $n \ge 2$, the complete graph $\top$ on `Fin n` has
conductance strictly exceeding $1 / 2$ (in particular $\phi(\top) > 0$). -/
theorem one_half_lt_graphConductance_top {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 < graphConductance (⊤ : SimpleGraph (Fin n)) (n - 1) := by
  have hd : 1 ≤ n - 1 := by omega
  rw [graphConductance_def, dite_eq_left ⟨hn, hd⟩, lt_inf'_iff]
  intro S hS
  obtain ⟨_, hS1, hS2⟩ := mem_filter.mp hS
  have hcut : cutEdgeCount (⊤ : SimpleGraph (Fin n)) S = S.card * (n - S.card) := by
    rw [cutEdgeCount_def]
    have heq : (⊤ : SimpleGraph (Fin n)).interedges S Sᶜ = S ×ˢ Sᶜ := by
      ext ⟨u, v⟩
      simp only [(⊤ : SimpleGraph (Fin n)).mk_mem_interedges_iff, SimpleGraph.top_adj,
        mem_product, mem_compl]
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun huv ↦ h.2 (huv ▸ h.1)⟩⟩
    rw [heq, card_product, card_compl, Fintype.card_fin]
  have hSle : S.card ≤ n := by simpa using S.card_le_univ
  have hden_pos : (0 : ℝ) < (S.card : ℝ) * ((n - 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hS1) (Nat.cast_pos.mpr hd)
  rw [lt_div_iff₀ hden_pos, hcut, Nat.cast_mul, Nat.cast_sub hSle, Nat.cast_sub (by omega)]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS1
  nlinarith

theorem graphConductance_top_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < graphConductance (⊤ : SimpleGraph (Fin n)) (n - 1) :=
  lt_trans (by norm_num) (one_half_lt_graphConductance_top hn)

end Conductance

/-! ### 3. Graphical Allocation Probability Vector and Expansion Bounds -/

section GraphicalProbVec

/-- Rank-indexed allocation probability vector of $\mathrm{Graphical}(G)$ at load vector $x$:
the fraction of undirected edges $e \in E(G)$ whose selected bin `chooseLighterEdge x e` has rank
$r$ under `binRank x`. -/
noncomputable def graphicalProbVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (r : Fin n) : ℝ :=
  ((G.edgeFinset.filter fun e ↦ binRank x (chooseLighterEdge x e) = r).card : ℝ) /
    (G.edgeFinset.card : ℝ)

lemma graphicalProbVec_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) :
    graphicalProbVec G x = fun r ↦
      ((G.edgeFinset.filter fun e ↦ binRank x (chooseLighterEdge x e) = r).card : ℝ) /
        (G.edgeFinset.card : ℝ) := by rfl

@[simp, grind =]
lemma graphicalProbVec_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (r : Fin n) :
    graphicalProbVec G x r =
      ((G.edgeFinset.filter fun e ↦ binRank x (chooseLighterEdge x e) = r).card : ℝ) /
        (G.edgeFinset.card : ℝ) := by rfl

/-- Equivalence between uniform undirected-edge sampling (`G.edgeFinset`) and uniform ordered
adjacent-pair sampling (`G.interedges univ univ`) for `graphicalProbVec`. -/
theorem graphicalProbVec_eq_interedges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (r : Fin n) :
    graphicalProbVec G x r =
      (((G.interedges univ univ).filter
        fun p ↦ max (binRank x p.1) (binRank x p.2) = r).card : ℝ) /
        ((G.interedges univ univ).card : ℝ) := by
  rw [graphicalProbVec_apply, card_interedges_univ_eq_two_mul_card_edgeFinset]
  have hnum : (((G.interedges univ univ).filter
        fun p ↦ max (binRank x p.1) (binRank x p.2) = r).card : ℝ) =
      2 * ((G.edgeFinset.filter fun e ↦ binRank x (chooseLighterEdge x e) = r).card : ℝ) := by
    have hsum := sum_interedges_univ_eq_two_mul_sum_edgeFinset G
      (fun e ↦ if binRank x (chooseLighterEdge x e) = r then (1 : ℝ) else 0)
    have hlhs : (∑ p ∈ G.interedges univ univ,
        if binRank x (chooseLighterEdge x s(p.1, p.2)) = r then (1 : ℝ) else 0) =
        (((G.interedges univ univ).filter
          fun p ↦ max (binRank x p.1) (binRank x p.2) = r).card : ℝ) := by
      simp [binRank_chooseLighterHigherIndex, sum_boole]
    have hrhs : (∑ e ∈ G.edgeFinset,
        if binRank x (chooseLighterEdge x e) = r then (1 : ℝ) else 0) =
        ((G.edgeFinset.filter fun e ↦ binRank x (chooseLighterEdge x e) = r).card : ℝ) := by
      simp [sum_boole]
    linarith
  rw [hnum, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h0 : (G.edgeFinset.card : ℝ) = 0
  · simp [h0]
  · field_simp [h0]

/-- Exact prefix-sum identity: for a $d$-regular graph $G$ and any $k$,
`prefixSum k (graphicalProbVec G x)` equals $|E_{\mathrm{ord}}(S_k, S_k)| / (d n)$ where $S_k$ is
the set of bins of $0$-based rank $< k$ under `binRank x`. -/
theorem prefixSum_graphicalProbVec_eq_card_interedges {n d : ℕ} (k : ℕ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (x : Fin n → ℝ) :
    prefixSum k (graphicalProbVec G x) =
      ((G.interedges (univ.filter fun i : Fin n ↦ (binRank x i).1 < k)
        (univ.filter fun i : Fin n ↦ (binRank x i).1 < k)).card : ℝ) /
        ((d : ℝ) * (n : ℝ)) := by
  set S : Finset (Fin n) := univ.filter fun i : Fin n ↦ (binRank x i).1 < k
  have hcard_univ : ((G.interedges univ univ).card : ℝ) = (d : ℝ) * (n : ℝ) := by
    exact_mod_cast card_interedges_univ_of_isRegularOfDegree hreg
  rw [prefixSum_def]
  simp_rw [graphicalProbVec_eq_interedges, hcard_univ, ← sum_div]
  congr 1
  norm_cast
  have hmaps : ∀ p ∈ G.interedges S S,
      max (binRank x p.1) (binRank x p.2) ∈ univ.filter (fun r : Fin n ↦ r.1 < k) := by
    intro p hp
    rw [G.mem_interedges_iff] at hp
    exact mem_filter.mpr ⟨mem_univ _,
      max_lt (mem_filter.mp hp.1).2 (mem_filter.mp hp.2.1).2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun r hr ↦ ?_
  congr 1
  ext p
  simp only [mem_filter, G.mem_interedges_iff, mem_univ, true_and, S]
  have hrk : r.1 < k := (mem_filter.mp hr).2
  constructor
  · rintro ⟨hadj, hmax⟩
    have hp1 : binRank x p.1 ≤ r := hmax ▸ le_max_left (binRank x p.1) (binRank x p.2)
    have hp2 : binRank x p.2 ≤ r := hmax ▸ le_max_right (binRank x p.1) (binRank x p.2)
    exact ⟨⟨lt_of_le_of_lt (Fin.le_def.mp hp1) hrk,
      lt_of_le_of_lt (Fin.le_def.mp hp2) hrk, hadj⟩, hmax⟩
  · rintro ⟨⟨_, _, hadj⟩, hmax⟩
    exact ⟨hadj, hmax⟩

/-- For any $d$-regular graph $G$ on `Fin n` with $n \ge 2$ and $d \ge 1$, `graphicalProbVec G x`
is a valid probability vector. -/
theorem isProbVec_graphicalProbVec {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (x : Fin n → ℝ) :
    IsProbVec (graphicalProbVec G x) := by
  have h2e : 2 * G.edgeFinset.card = d * n := two_mul_card_edgeFinset_of_isRegularOfDegree hreg
  have hedge_pos : 0 < G.edgeFinset.card := by
    have hdn : 0 < d * n := Nat.mul_pos (by omega) (by omega)
    omega
  have hedge_pos_r : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hedge_pos
  rw [isProbVec_iff]
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [graphicalProbVec_apply]
    exact ⟨by positivity, (div_le_one hedge_pos_r).mpr (by exact_mod_cast card_filter_le _ _)⟩
  · rw [← prefixSum_of_le (le_rfl : n ≤ n), prefixSum_graphicalProbVec_eq_card_interedges n hreg x]
    have hSuniv : (univ.filter fun i : Fin n ↦ (binRank x i).1 < n) = univ := by
      ext i
      simp
    rw [hSuniv, card_interedges_univ_of_isRegularOfDegree hreg, Nat.cast_mul]
    exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega)))

private lemma card_filter_binRank_lt {n k : ℕ} (x : Fin n → ℝ) (hk : k ≤ n) :
    (univ.filter fun i : Fin n ↦ (binRank x i).1 < k).card = k := by
  have hmap : (univ.filter fun i : Fin n ↦ (binRank x i).1 < k) =
      (univ.filter fun r : Fin n ↦ r.1 < k).map (binRank x).symm.toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun hi ↦ ⟨binRank x i, hi, Equiv.symm_apply_apply _ _⟩,
      fun ⟨r, hr, hri⟩ ↦ by simpa [← hri] using hr⟩
  rw [hmap, card_map, card_filter_val_lt hk]

/-- Prefix-sum expansion bound for $\mathrm{Graphical}(G)$: on a $d$-regular graph $G$ with
$n \ge 2$ and $d \ge 1$, for every $1 \le k$ with $k \le n / 2$,
$\sum_{r < k} p_r \le (1 - \phi(G)) k / n$. -/
theorem prefixSum_graphicalProbVec_le {n d k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (x : Fin n → ℝ)
    (hk1 : 1 ≤ k) (hkle : (k : ℝ) ≤ (n : ℝ) / 2) :
    prefixSum k (graphicalProbVec G x) ≤ (1 - graphConductance G d) * (k : ℝ) / (n : ℝ) := by
  have hk_le_n : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ (n : ℝ) by linarith)
  rw [prefixSum_graphicalProbVec_eq_card_interedges k hreg x]
  set S : Finset (Fin n) := univ.filter fun i : Fin n ↦ (binRank x i).1 < k
  have hScard : S.card = k := card_filter_binRank_lt x hk_le_n
  have hdeg : ((G.interedges S S).card : ℝ) + (cutEdgeCount G S : ℝ) = (d : ℝ) * (k : ℝ) := by
    have hnat := card_interedges_self_add_cutEdgeCount hreg S
    rw [hScard] at hnat
    exact_mod_cast hnat
  have hcond := graphConductance_mul_le_cutEdgeCount G hn hd (by rw [hScard]; exact hk1)
    (by rw [hScard]; exact hkle)
  rw [hScard] at hcond
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    ((G.interedges S S).card : ℝ) / ((d : ℝ) * (n : ℝ))
      ≤ ((1 - graphConductance G d) * (k : ℝ) * (d : ℝ)) / ((d : ℝ) * (n : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (1 - graphConductance G d) * (k : ℝ) / (n : ℝ) := by
        field_simp [hd_pos.ne', hn_pos.ne']

/-- Suffix-sum expansion bound for $\mathrm{Graphical}(G)$: on a $d$-regular graph $G$ with
$n \ge 2$ and $d \ge 1$, for every $m < n$ with $n / 2 \le m$,
$(1 + \phi(G)) (n - m) / n \le \sum_{r \ge m} p_r$. -/
theorem suffixSum_graphicalProbVec_ge {n d m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (x : Fin n → ℝ)
    (hm_ge : (n : ℝ) / 2 ≤ (m : ℝ)) (hm_lt : m < n) :
    (1 + graphConductance G d) * ((n - m : ℕ) : ℝ) / (n : ℝ) ≤
      suffixSum m (graphicalProbVec G x) := by
  have hp := isProbVec_graphicalProbVec hn hd hreg x
  rw [suffixSum_eq_one_sub_prefixSum hp, prefixSum_graphicalProbVec_eq_card_interedges m hreg x]
  set S : Finset (Fin n) := univ.filter fun i : Fin n ↦ (binRank x i).1 < m
  have hScard : S.card = m := card_filter_binRank_lt x hm_lt.le
  have hcompl_card : (Sᶜ).card = n - m := by rw [card_compl, Fintype.card_fin, hScard]
  have hcond := graphConductance_mul_le_cutEdgeCount G hn hd (by rw [hcompl_card]; omega)
    (by rw [hcompl_card, Nat.cast_sub hm_lt.le]; linarith)
  rw [cutEdgeCount_compl, hcompl_card] at hcond
  have hdeg : ((G.interedges S S).card : ℝ) + (cutEdgeCount G S : ℝ) = (d : ℝ) * (m : ℝ) := by
    have hnat := card_interedges_self_add_cutEdgeCount hreg S
    rw [hScard] at hnat
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpref : ((G.interedges S S).card : ℝ) / ((d : ℝ) * (n : ℝ)) ≤
      ((m : ℝ) - graphConductance G d * ((n - m : ℕ) : ℝ)) / (n : ℝ) := by
    calc
      ((G.interedges S S).card : ℝ) / ((d : ℝ) * (n : ℝ))
        ≤ (((m : ℝ) - graphConductance G d * ((n - m : ℕ) : ℝ)) * (d : ℝ)) /
            ((d : ℝ) * (n : ℝ)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ((m : ℝ) - graphConductance G d * ((n - m : ℕ) : ℝ)) / (n : ℝ) := by
          field_simp [hd_pos.ne', hn_pos.ne']
  have hident : 1 - ((m : ℝ) - graphConductance G d * ((n - m : ℕ) : ℝ)) / (n : ℝ) =
      (1 + graphConductance G d) * ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hm_lt.le]
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Condition $\mathcal{C}_2$ with $C = 2$ for $\mathrm{Graphical}(G)$ on any $d$-regular graph
$G$. -/
theorem isCondC2_graphicalProbVec {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree d) (x : Fin n → ℝ) :
    IsCondC2 2 (graphicalProbVec G x) := by
  rw [isCondC2_iff]
  refine ⟨by norm_num, fun r ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos r)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [graphicalProbVec_eq_interedges, card_interedges_univ_of_isRegularOfDegree hreg,
      Nat.zero_mul, Nat.cast_zero, div_zero]
    positivity
  · rw [graphicalProbVec_eq_interedges, card_interedges_univ_of_isRegularOfDegree hreg,
      Nat.cast_mul]
    let i : Fin n := (binRank x).symm r
    have hsub : ((G.interedges univ univ).filter fun p ↦ max (binRank x p.1) (binRank x p.2) = r) ⊆
        G.interedges {i} univ ∪ G.interedges univ {i} := by
      intro ⟨u, v⟩ hp
      obtain ⟨hadj, hmax⟩ := by simpa [mem_filter, G.mk_mem_interedges_iff] using hp
      rw [mem_union, G.mk_mem_interedges_iff, G.mk_mem_interedges_iff]
      rcases max_choice (binRank x u) (binRank x v) with hmu | hmv
      · have hui : u = i := by simpa [i] using congrArg (binRank x).symm (hmu.symm.trans hmax)
        exact Or.inl ⟨mem_singleton.mpr hui, mem_univ v, hadj⟩
      · have hvi : v = i := by simpa [i] using congrArg (binRank x).symm (hmv.symm.trans hmax)
        exact Or.inr ⟨mem_univ u, mem_singleton.mpr hvi, hadj⟩
    have hdeg_left : (G.interedges {i} univ).card = d := by
      have h := card_interedges_self_add_cutEdgeCount hreg {i}
      rw [card_singleton, mul_one, cutEdgeCount_def] at h
      have hpart : G.interedges {i} univ = G.interedges {i} {i} ∪ G.interedges {i} ({i}ᶜ) := by
        ext ⟨a, b⟩
        simp only [G.mk_mem_interedges_iff, mem_univ, mem_union, mem_compl]
        tauto
      rw [hpart, card_union_of_disjoint (G.interedges_disjoint_right {i} disjoint_compl_right), h]
    have hdeg_right : (G.interedges univ {i}).card = d := by
      have := G.symm
      rw [SimpleGraph.interedges, Rel.card_interedges_comm, ← SimpleGraph.interedges, hdeg_left]
    have hcard_le : ((G.interedges univ univ).filter
        fun p ↦ max (binRank x p.1) (binRank x p.2) = r).card ≤ 2 * d :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hcard_r : (((G.interedges univ univ).filter
        fun p ↦ max (binRank x p.1) (binRank x p.2) = r).card : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast hcard_le
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    calc
      (((G.interedges univ univ).filter
          fun p ↦ max (binRank x p.1) (binRank x p.2) = r).card : ℝ) / ((d : ℝ) * (n : ℝ))
        ≤ (2 * (d : ℝ)) / ((d : ℝ) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hcard_r (by positivity)
      _ = 2 / (n : ℝ) := by field_simp [hd_pos_r.ne', hn_pos.ne']

/-- Condition $\mathcal{C}_1(1 / 2, \varepsilon)$ for `graphicalProbVec G x` for any
$\varepsilon \in (0, 1)$ with $\varepsilon \le \phi(G)$. -/
theorem isCondC1_graphicalProbVec_of_le {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hε_le : ε ≤ graphConductance G d) (x : Fin n → ℝ) :
    IsCondC1 (1 / 2) ε (graphicalProbVec G x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [isCondC1_iff]
  refine ⟨by norm_num, hε, ?_, ?_⟩
  · intro k hk1 hkle
    refine (prefixSum_graphicalProbVec_le hn hd hreg x hk1 (by linarith)).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) hn_pos.le
  · intro m hm_ge hm_lt
    rw [show 1 + ε * (1 / 2) / (1 - 1 / 2) = 1 + ε by ring]
    have hmono : (1 + ε) * ((n - m : ℕ) : ℝ) / (n : ℝ) ≤
        (1 + graphConductance G d) * ((n - m : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hn_pos.le
    exact hmono.trans (suffixSum_graphicalProbVec_ge hn hd hreg x (by linarith) hm_lt)

/-- Condition $\mathcal{C}_1(1 / 2, \phi(G))$ for `graphicalProbVec G x` whenever
$\phi(G) \in (0, 1)$. -/
theorem isCondC1_graphicalProbVec {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hφ : graphConductance G d ∈ Set.Ioo 0 1) (x : Fin n → ℝ) :
    IsCondC1 (1 / 2) (graphConductance G d) (graphicalProbVec G x) :=
  isCondC1_graphicalProbVec_of_le hn hd hreg hφ le_rfl x

/-- On any $d$-regular graph $G$ with $n \ge 4$, $d \ge 1$, and $\phi(G) > 0$,
`graphicalProbVec G x` satisfies Condition $\mathcal{C}_1(1 / 2, \phi(G))$. -/
theorem isCondC1_graphicalProbVec_of_four_le {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 4 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hφ : 0 < graphConductance G d) (x : Fin n → ℝ) :
    IsCondC1 (1 / 2) (graphConductance G d) (graphicalProbVec G x) :=
  isCondC1_graphicalProbVec (by omega) hd hreg
    ⟨hφ, graphConductance_lt_one_of_four_le hn hd hreg⟩ x

/-- Uniform version valid for all $n \ge 2$ (including $n \in \{2, 3\}$ where $\phi(G)$ may equal
$1$): if $\phi(G) > 0$, then `graphicalProbVec G x` satisfies
$\mathcal{C}_1(1 / 2, \min(\phi(G), 1 / 2))$. -/
theorem isCondC1_graphicalProbVec_min {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hφ : 0 < graphConductance G d) (x : Fin n → ℝ) :
    IsCondC1 (1 / 2) (min (graphConductance G d) (1 / 2)) (graphicalProbVec G x) :=
  isCondC1_graphicalProbVec_of_le hn hd hreg
    ⟨lt_min hφ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    (min_le_left _ _) x

/-- Explicit formula for `graphicalProbVec` on the complete graph $\top$:
for $0$-based rank $r$, `graphicalProbVec ⊤ x r = 2 r / ((n - 1) n)`. -/
theorem graphicalProbVec_top_apply {n : ℕ} (x : Fin n → ℝ) (r : Fin n) :
    graphicalProbVec (⊤ : SimpleGraph (Fin n)) x r =
      (2 * (r.1 : ℝ)) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
  have hreg := isRegularOfDegree_top n
  rw [graphicalProbVec_eq_interedges, card_interedges_univ_of_isRegularOfDegree hreg, Nat.cast_mul]
  congr 1
  let E : Fin n × Fin n ≃ Fin n × Fin n := (binRank x).prodCongr (binRank x)
  have hmap : (((⊤ : SimpleGraph (Fin n)).interedges univ univ).filter
        fun p ↦ max (binRank x p.1) (binRank x p.2) = r).map E.toEmbedding =
      (univ.filter fun q : Fin n × Fin n ↦ q.1 ≠ q.2 ∧ max q.1 q.2 = r) := by
    ext ⟨a, b⟩
    simp only [mem_map, mem_filter, SimpleGraph.mem_interedges_iff, mem_univ, true_and,
      SimpleGraph.top_adj, Equiv.toEmbedding_apply, Equiv.prodCongr_apply, E]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨huv, hmax⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨(binRank x).injective.ne huv, hmax⟩
    · rintro ⟨hab, hmax⟩
      refine ⟨((binRank x).symm a, (binRank x).symm b), ?_, by simp⟩
      exact ⟨(binRank x).symm.injective.ne hab, by simpa using hmax⟩
  let fL : Fin n ↪ Fin n × Fin n := ⟨fun a ↦ (a, r), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let fR : Fin n ↪ Fin n × Fin n := ⟨fun b ↦ (r, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsplit : (univ.filter fun q : Fin n × Fin n ↦ q.1 ≠ q.2 ∧ max q.1 q.2 = r) =
      (univ.filter fun a : Fin n ↦ a < r).map fL ∪
      (univ.filter fun b : Fin n ↦ b < r).map fR := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, fL, fR]
    constructor
    · rintro ⟨hab, hmax⟩
      rcases max_choice a b with hma | hmb
      · right
        have har : a = r := hma.symm.trans hmax
        subst har
        exact ⟨b, lt_of_le_of_ne (hma ▸ le_max_right a b) hab.symm, rfl⟩
      · left
        have hbr : b = r := hmb.symm.trans hmax
        subst hbr
        exact ⟨a, lt_of_le_of_ne (hmb ▸ le_max_left a b) hab, rfl⟩
    · rintro (⟨a', ha', heq⟩ | ⟨b', hb', heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨ne_of_lt ha', max_eq_right ha'.le⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨(ne_of_lt hb').symm, max_eq_left hb'.le⟩
  have hdisj : Disjoint ((univ.filter fun a : Fin n ↦ a < r).map fL)
      ((univ.filter fun b : Fin n ↦ b < r).map fR) := by
    rw [disjoint_left]
    intro p hp1 hp2
    simp only [mem_map, mem_filter, mem_univ, true_and, fL, fR] at hp1 hp2
    obtain ⟨a, ha, rfl⟩ := hp1
    obtain ⟨b, _, heq⟩ := hp2
    exact (ne_of_lt ha) (Prod.mk.inj heq).1.symm
  have hcard : (((⊤ : SimpleGraph (Fin n)).interedges univ univ).filter
      fun p ↦ max (binRank x p.1) (binRank x p.2) = r).card = 2 * r.1 := by
    rw [← card_map E.toEmbedding, hmap, hsplit, card_union_of_disjoint hdisj, card_map, card_map]
    have hlt : (univ.filter fun a : Fin n ↦ a < r) = univ.filter (fun a : Fin n ↦ a.1 < r.1) :=
      rfl
    rw [hlt, card_filter_val_lt r.2.le]
    omega
  exact_mod_cast hcard

end GraphicalProbVec

end Papers.arxiv_2308_11083
