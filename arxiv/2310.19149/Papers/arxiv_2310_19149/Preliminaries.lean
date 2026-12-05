module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Noga Ron-Zewi, Shubhangi
   Saraf, "Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes",
   arXiv:2310.19149 (v1), https://arxiv.org/abs/2310.19149v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.Basic
public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.RandomExpander
public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.RoutedProduct
public import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Spectral, Combinatorial, and Unique-Neighbor Expanders

Formalization of Sections 1 and 2 of Swastik Kopparty, Noga Ron-Zewi, and Shubhangi Saraf,
*"Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes"*
(`arXiv:2310.19149v1`), establishing the expander definitions, the lossless combinatorial-to-unique
neighbor implication, the Expander Mixing Lemma, explicit spectral expander families, edge-vertex
incidence graphs, unbalanced random unique-neighbor expanders, and the routed product.

## Main declarations

- **Section 1 (Combinatorial and unique-neighbor expanders)**:
  `Papers.arxiv_2310_19149.fact_comb_to_UN`,
  `Papers.arxiv_2310_19149.fact_comb_to_UN_isWeakUniqueNeighborExpander`.
- **Section 2.1 (Spectral expanders, Expander Mixing Lemma, and incidence graphs)**:
  `Papers.arxiv_2310_19149.thm_eml`, `Papers.arxiv_2310_19149.thm_eml_self`,
  `Papers.arxiv_2310_19149.thm_eml_self_le`, `Papers.arxiv_2310_19149.thm_spectral_explicit`,
  `Papers.arxiv_2310_19149.edgeVertexIncidenceGraph_biregular`,
  `Papers.arxiv_2310_19149.edgeVertexIncidenceGraph_isUnbalanced`,
  `Papers.arxiv_2310_19149.edgeVertexIncidenceGraph_sum_subset_le_interedges`,
  `Papers.arxiv_2310_19149.edgeVertexIncidenceGraph_two_mul_card_le_interedges`.
- **Sections 2.2 & 2.3 (Bipartite combinatorial and unique-neighbor expanders)**:
  `Papers.arxiv_2310_19149.biregular_mul_card_le_mul_card_rightNeighbors`,
  `Papers.arxiv_2310_19149.strongUniqueNeighborExpander_isCombinatorialExpander`,
  `Papers.arxiv_2310_19149.lem_UN_random`.
- **Section 2.4 (The routed product)**:
  `Papers.arxiv_2310_19149.exists_rightOrdering_of_biregular`,
  `Papers.arxiv_2310_19149.routedProduct_leftRegular_and_unbalanced`,
  `Papers.arxiv_2310_19149.routedProduct_biregular`,
  `Papers.arxiv_2310_19149.routedProduct_card_routedIndexSet`,
  `Papers.arxiv_2310_19149.routedProduct_mem_uniqueNeighbors_iff`,
  `Papers.arxiv_2310_19149.routedProduct_card_uniqueNeighbors_subset_le`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2310_19149.preliminaries_witness`.

## Source correspondence

Corresponds to `arXiv:2310.19149v1`, Sections 1 and 2 (`\label{sec:intro}` and
`\label{sec:prelim}`):

- Section 1: `fact_comb_to_UN`,
  `fact_comb_to_UN_isWeakUniqueNeighborExpander`.
- Section 2.1, Definition 2.1 (Spectral expander): `SimpleGraph.IsSpectralExpander`.
- Section 2.1, Theorem 2.2 (`\label{thm:eml}`, Expander Mixing Lemma): `thm_eml`, `thm_eml_self`,
  `thm_eml_self_le`.
- Section 2.1, Theorem 2.3 (`\label{thm:spectral_explicit}`, Explicit spectral expanders):
  `thm_spectral_explicit`.
- Section 2.1, Definition 2.4 (Edge-vertex incidence graph): `SimpleGraph.edgeVertexIncidenceGraph`,
  `edgeVertexIncidenceGraph_biregular`, `edgeVertexIncidenceGraph_isUnbalanced`,
  `edgeVertexIncidenceGraph_sum_subset_le_interedges`,
  `edgeVertexIncidenceGraph_two_mul_card_le_interedges`.
- Section 2.2, Definition 2.5 (Combinatorial expander): `BipartiteGraph.IsLeftRegular`,
  `BipartiteGraph.IsBiregular`, `BipartiteGraph.IsUnbalanced`,
  `BipartiteGraph.IsCombinatorialExpander`, `biregular_mul_card_le_mul_card_rightNeighbors`.
- Section 2.3, Definition 2.6 (Unique-neighbor expander):
  `BipartiteGraph.IsWeakUniqueNeighborExpander`, `BipartiteGraph.IsStrongUniqueNeighborExpander`,
  `strongUniqueNeighborExpander_isCombinatorialExpander`.
- Section 2.3, Lemma 2.7 (`\label{lem:UN_random}`, Non-explicit unique-neighbor expanders):
  `lem_UN_random`.
- Section 2.4, Definition 2.8 (The routed product): `BipartiteGraph.routedProduct`,
  `exists_rightOrdering_of_biregular`, `routedProduct_leftRegular_and_unbalanced`,
  `routedProduct_biregular`, `routedProduct_card_routedIndexSet`,
  `routedProduct_mem_uniqueNeighbors_iff`,
  `routedProduct_card_uniqueNeighbors_subset_le`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2310_19149

/-! ### 1. Combinatorial, Lossless, and Unique-Neighbor Expanders -/

section IntroExpanders

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Every $(d, \delta, 1 - \varepsilon)$-combinatorial expander is a
$(d, \delta, 1 - 2\varepsilon)$-strong unique-neighbor expander. -/
theorem fact_comb_to_UN {G : BipartiteGraph L R} {d : ℕ} {δ ε : ℝ}
    (h : G.IsCombinatorialExpander d δ (1 - ε)) :
    G.IsStrongUniqueNeighborExpander d δ (1 - 2 * ε) :=
  h.isStrongUniqueNeighborExpander_of_one_sub

/-- When $\varepsilon < 1 / 2$ and $0 < d$, every $(d, \delta, 1 - \varepsilon)$-combinatorial
expander is a $(d, \delta)$-weak unique-neighbor expander. -/
theorem fact_comb_to_UN_isWeakUniqueNeighborExpander {G : BipartiteGraph L R} {d : ℕ} {δ ε : ℝ}
    (h : G.IsCombinatorialExpander d δ (1 - ε)) (hε : ε < 1 / 2) (hd : 0 < d) :
    G.IsWeakUniqueNeighborExpander d δ :=
  (fact_comb_to_UN h).isWeakUniqueNeighborExpander (by linarith) hd

end IntroExpanders

/-! ### 2. Spectral Expanders, Expander Mixing, and Incidence Graphs -/

section SpectralExpanders

/-- **Expander Mixing Lemma**: for any $d$-regular $\lambda$-spectral expander $G = (V, E)$
and subsets $S, T \subseteq V$, the ordered edge count $|E(S, T)|$ differs from
$(d / |V|) |S| |T|$ by at most $\lambda \sqrt{|S| |T|}$. -/
theorem thm_eml {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {lam : ℝ} (hG : G.IsSpectralExpander d lam) (S T : Finset V) :
    |((Rel.interedges G.Adj S T).card : ℝ) -
        (d : ℝ) / Fintype.card V * (#S : ℝ) * (#T : ℝ)| ≤
      lam * Real.sqrt ((#S : ℝ) * (#T : ℝ)) :=
  hG.abs_card_interedges_sub_div_le S T

/-- Within-set specialization of the Expander Mixing Lemma: for any $d$-regular
$\lambda$-spectral expander $G = (V, E)$ and subset $U \subseteq V$,
$\left||E(U, U)| - \frac{d}{|V|} |U|^2\right| \le \lambda |U|$. -/
theorem thm_eml_self {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {lam : ℝ} (hG : G.IsSpectralExpander d lam) (U : Finset V) :
    |((Rel.interedges G.Adj U U).card : ℝ) -
        (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2| ≤ lam * (#U : ℝ) := by
  have h := thm_eml hG U U
  have hsq : Real.sqrt ((#U : ℝ) * (#U : ℝ)) = (#U : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg _)
  rw [hsq] at h
  have hmul :
      (d : ℝ) / Fintype.card V * (#U : ℝ) * (#U : ℝ) =
        (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2 := by ring
  rwa [hmul] at h

/-- Within-set upper bound from the Expander Mixing Lemma: for any $d$-regular
$\lambda$-spectral expander $G = (V, E)$ and subset $U \subseteq V$,
$|E(U, U)| \le \frac{d}{|V|} |U|^2 + \lambda |U|$. -/
theorem thm_eml_self_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {lam : ℝ} (hG : G.IsSpectralExpander d lam) (U : Finset V) :
    ((Rel.interedges G.Adj U U).card : ℝ) ≤
      (d : ℝ) / Fintype.card V * (#U : ℝ) ^ 2 + lam * (#U : ℝ) := by
  linarith [(abs_le.mp (thm_eml_self hG U)).2]

/-- **Explicit spectral expanders**: for any $\delta > 0$ and $d_0 \in \mathbb{N}$, there exist
$d \ge \max(1, d_0)$ and $N_0 \in \mathbb{N}$ such that every integer $N \ge N_0$ admits a
$d$-regular $(\delta d)$-spectral expander on $n$ vertices with $N / 2 \le n \le N$. -/
theorem thm_spectral_explicit {δ : ℝ} (hδ : 0 < δ) (d₀ : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ d₀ ≤ d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ n : ℕ, ((1 / 2 : ℝ) * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) ∧
        ∃ G : SimpleGraph (Fin n), G.IsSpectralExpander d (δ * (d : ℝ)) := by
  simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using
    SimpleGraph.exists_isSpectralExpander_family_ge d₀ hδ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

/-- The edge-vertex incidence bipartite graph $I(G) = (E(G), V, \mathcal{I})$ of a $d$-regular
finite simple graph $G = (V, E)$ is $(2, d)$-biregular. -/
theorem edgeVertexIncidenceGraph_biregular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.edgeVertexIncidenceGraph.IsBiregular 2 d :=
  h.edgeVertexIncidenceGraph_isBiregular

/-- The edge-vertex incidence graph $I(G) = (E(G), V, \mathcal{I})$ of a $d$-regular graph
($d \ge 1$) is $(2 / d)$-unbalanced, i.e., $|V| \le (2 / d) |E|$. -/
theorem edgeVertexIncidenceGraph_isUnbalanced {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {d : ℕ} (h : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.edgeVertexIncidenceGraph.IsUnbalanced (2 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine (edgeVertexIncidenceGraph_biregular h).isUnbalanced_of_mul_le hd ?_
  rw [Nat.cast_ofNat, div_mul_cancel₀ _ hd_pos.ne']

/-- For any subset $U_0 \subseteq N_{I(G)}(S)$ of incident vertices of an edge set
$S \subseteq E(G)$, the sum of incident edge counts over $U_0$ is at most
$|E(N_{I(G)}(S), N_{I(G)}(S))|$. -/
theorem edgeVertexIncidenceGraph_sum_subset_le_interedges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] [DecidableRel G.Adj]
    (S : Finset G.edgeSet) {U₀ : Finset V}
    (hU₀ : U₀ ⊆ G.edgeVertexIncidenceGraph.rightNeighbors S) :
    ∑ v ∈ U₀, #(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) ≤
      (Rel.interedges G.Adj (G.edgeVertexIncidenceGraph.rightNeighbors S)
        (G.edgeVertexIncidenceGraph.rightNeighbors S)).card := by
  calc
    ∑ v ∈ U₀, #(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S)
        ≤ ∑ v ∈ G.edgeVertexIncidenceGraph.rightNeighbors S,
            #(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) :=
          Finset.sum_le_sum_of_subset hU₀
    _ ≤ (Rel.interedges G.Adj (G.edgeVertexIncidenceGraph.rightNeighbors S)
          (G.edgeVertexIncidenceGraph.rightNeighbors S)).card := by
          classical
          have hpart :
              Rel.interedges G.Adj (G.edgeVertexIncidenceGraph.rightNeighbors S)
                (G.edgeVertexIncidenceGraph.rightNeighbors S) =
              (G.edgeVertexIncidenceGraph.rightNeighbors S).biUnion
                (fun v ↦ Rel.interedges G.Adj {v}
                  (G.edgeVertexIncidenceGraph.rightNeighbors S)) := by
            have hT :
                G.edgeVertexIncidenceGraph.rightNeighbors S =
                  (G.edgeVertexIncidenceGraph.rightNeighbors S).biUnion (fun v ↦ {v}) := by
              ext x; simp
            nth_rw 1 [hT]
            exact Rel.interedges_biUnion_left G.Adj _ _ (fun v ↦ {v})
          have hdisj :
              ((G.edgeVertexIncidenceGraph.rightNeighbors S : Set V)).PairwiseDisjoint
                (fun v ↦ Rel.interedges G.Adj {v}
                  (G.edgeVertexIncidenceGraph.rightNeighbors S)) := by
            intro v₁ _ v₂ _ hne
            exact Rel.interedges_disjoint_left G.Adj (Finset.disjoint_singleton.mpr hne) _
          rw [hpart, Finset.card_biUnion hdisj]
          exact Finset.sum_le_sum fun v _ ↦
            G.edgeVertexIncidenceGraph_card_botNeighborFinset_inter_le_interedges S v

/-- For any edge subset $S \subseteq E(G)$ with endpoint set $U = N_{I(G)}(S) \subseteq V$,
$2 |S| \le |E(U, U)|$. -/
theorem edgeVertexIncidenceGraph_two_mul_card_le_interedges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset G.edgeSet) :
    2 * #S ≤
      (Rel.interedges G.Adj (G.edgeVertexIncidenceGraph.rightNeighbors S)
        (G.edgeVertexIncidenceGraph.rightNeighbors S)).card :=
  G.two_mul_card_le_card_interedges_rightNeighbors S

end SpectralExpanders

/-! ### 3. Bipartite Combinatorial and Unique-Neighbor Expanders -/

section CombinatorialAndUN

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Neighborhood-size lower bound in a $(d_1, d_2)$-biregular bipartite graph:
$d_1 |S| \le d_2 |N_G(S)|$ for every $S \subseteq L$. -/
theorem biregular_mul_card_le_mul_card_rightNeighbors {G : BipartiteGraph L R} {d₁ d₂ : ℕ}
    (h : G.IsBiregular d₁ d₂) (S : Finset L) :
    d₁ * #S ≤ d₂ * #(G.rightNeighbors S) :=
  h.mul_card_le_mul_card_rightNeighbors S

/-- Every $(d, \delta, \alpha)$-strong unique-neighbor expander is a
$(d, \delta, \alpha)$-combinatorial expander. -/
theorem strongUniqueNeighborExpander_isCombinatorialExpander {G : BipartiteGraph L R}
    {d : ℕ} {δ α : ℝ} (h : G.IsStrongUniqueNeighborExpander d δ α) :
    G.IsCombinatorialExpander d δ α :=
  h.isCombinatorialExpander

/-- **Existence of unbalanced lossless unique-neighbor expanders**: for every $\varepsilon > 0$
and $\beta \in (0, 1]$, there exist $\delta > 0$ and integers $d, n_0 \ge 1$ such that for every
$n \ge n_0$, there exist $m \in \mathbb{N}$ and a $d$-left-regular, $\beta$-unbalanced
$(d, \delta, 1 - \varepsilon)$-strong unique-neighbor expander on $\mathrm{Fin}\, n$ and
$\mathrm{Fin}\, m$. -/
theorem lem_UN_random {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (δ : ℝ) (d n₀ : ℕ), 0 < δ ∧ 1 ≤ d ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
        G.IsLeftRegular d ∧ G.IsUnbalanced β ∧
          G.IsStrongUniqueNeighborExpander d δ (1 - ε) :=
  BipartiteGraph.exists_strongUniqueNeighborExpander_unbalanced hε hβ0 hβ1

end CombinatorialAndUN

/-! ### 4. The Routed Product -/

section RoutedProduct

variable {L R R' : Type*}

/-- Any $(d_1, d_2)$-biregular bipartite graph $G = (L, R, \mathcal{E})$ admits a local
ordering $\pi_v \colon \mathrm{Fin}\, d_2 \simeq \{u \in L \mid G.\mathrm{Adj}(u, v)\}$ of the
$d_2$ edges incident to each right vertex $v \in R$. -/
theorem exists_rightOrdering_of_biregular [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d₁ d₂ : ℕ} (h : G.IsBiregular d₁ d₂) :
    Nonempty (∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) :=
  BipartiteGraph.exists_rightOrdering_of_isBiregular h

/-- Degree and unbalancedness preservation under the routed product: if $G$ is
$(d_1, d_2)$-biregular and $G'$ is $d'$-left-regular and $\beta'$-unbalanced, then
$G \circ_{\pi} G'$ is $(d_1 d')$-left-regular and $(d_1 \beta')$-unbalanced. -/
theorem routedProduct_leftRegular_and_unbalanced [Fintype L] [Fintype R] [Fintype R']
    {d₁ d₂ d' : ℕ} {β' : ℝ} {G : BipartiteGraph L R}
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) {G' : BipartiteGraph (Fin d₂) R'}
    (hG : G.IsBiregular d₁ d₂) (hG' : G'.IsLeftRegular d') (hunb : G'.IsUnbalanced β') :
    (G.routedProduct ord G').IsLeftRegular (d₁ * d') ∧
      (G.routedProduct ord G').IsUnbalanced ((d₁ : ℝ) * β') :=
  ⟨hG.isLeftRegular.routedProduct ord hG', BipartiteGraph.IsUnbalanced.routedProduct hG ord hunb⟩

/-- Biregularity preservation under the routed product: if $G$ is $(d_1, d_2)$-biregular and
$G'$ is $(d', d'_2)$-biregular, then $G \circ_{\pi} G'$ is $(d_1 d', d'_2)$-biregular. -/
theorem routedProduct_biregular [Fintype L] [Fintype R] [Fintype R']
    {d₁ d₂ d' d₂' : ℕ} {G : BipartiteGraph L R}
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) {G' : BipartiteGraph (Fin d₂) R'}
    (hG : G.IsBiregular d₁ d₂) (hG' : G'.IsBiregular d' d₂') :
    (G.routedProduct ord G').IsBiregular (d₁ * d') d₂' :=
  hG.routedProduct ord hG'

/-- The number of active ports at $v \in R$ for a left subset $S \subseteq L$ equals
$|N_G(v) \cap S|$. -/
theorem routedProduct_card_routedIndexSet [Fintype L] [DecidableEq L] {d₂ : ℕ}
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (S : Finset L)
    (v : R) :
    #(BipartiteGraph.routedIndexSet G ord S v) = #(G.botNeighborFinset v ∩ S) :=
  BipartiteGraph.card_routedIndexSet G ord S v

/-- Fiberwise characterization of unique neighbors in the routed product: $(v, v') \in R \times R'$
is a unique neighbor of $S \subseteq L$ in $G \circ_{\pi} G'$ if and only if $v'$ is a unique
neighbor of the active port subset $I_v(S)$ in $G'$. -/
theorem routedProduct_mem_uniqueNeighbors_iff [Fintype R] [Fintype R'] {d₂ : ℕ}
    {G : BipartiteGraph L R} {ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}}
    {G' : BipartiteGraph (Fin d₂) R'} {S : Finset L} {v : R} {v' : R'} :
    (v, v') ∈ (G.routedProduct ord G').uniqueNeighbors S ↔
      v' ∈ G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v) :=
  BipartiteGraph.mem_uniqueNeighbors_routedProduct

/-- Fiberwise unique-neighbor lower bound for the routed product: for any $B \subseteq N_G(S)$,
$\sum_{v \in B} |N_{\mathrm{uniq}, G'}(I_v(S))| \le |N_{\mathrm{uniq}, G \circ_{\pi} G'}(S)|$. -/
theorem routedProduct_card_uniqueNeighbors_subset_le [Fintype R] [Fintype R'] {d₂ : ℕ}
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (S : Finset L) {B : Finset R}
    (hB : B ⊆ G.rightNeighbors S) :
    ∑ v ∈ B, #(G'.uniqueNeighbors (BipartiteGraph.routedIndexSet G ord S v)) ≤
      #((G.routedProduct ord G').uniqueNeighbors S) :=
  BipartiteGraph.card_uniqueNeighbors_routedProduct_subset_le G ord G' S hB

end RoutedProduct

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma completeGraph_two_two_isBiregular :
    (BipartiteGraph.completeGraph (Fin 2) (Fin 2)).IsBiregular 2 2 := by
  rw [BipartiteGraph.isBiregular_iff_degrees]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [BipartiteGraph.leftDegree_def,
      show (BipartiteGraph.completeGraph (Fin 2) (Fin 2)).topNeighborFinset u = Finset.univ by
        ext; simp,
      Finset.card_univ, Fintype.card_fin]
  · rw [BipartiteGraph.rightDegree_def,
      show (BipartiteGraph.completeGraph (Fin 2) (Fin 2)).botNeighborFinset v = Finset.univ by
        ext; simp,
      Finset.card_univ, Fintype.card_fin]

private lemma matching_two_isLeftRegular_and_unbalanced :
    (BipartiteGraph.matching 2).IsLeftRegular 1 ∧ (BipartiteGraph.matching 2).IsUnbalanced 1 := by
  refine ⟨BipartiteGraph.matching_two_isStrongUniqueNeighborExpander.isLeftRegular, ?_⟩
  rw [BipartiteGraph.isUnbalanced_iff]
  simp

/-- Concrete non-vacuity witness instantiating the preliminary expander results on
`BipartiteGraph.matching 2`, `(⊤ : SimpleGraph (Fin 3))`, the routed product
$K_{2, 2} \circ_{\pi} 2 K_2$, the incidence routed product $I(K_3) \circ_{\pi} 2 K_2$, and
the explicit spectral and random unbalanced expander families. -/
theorem preliminaries_witness :
    (BipartiteGraph.matching 2).IsCombinatorialExpander 1 1 1 ∧
      (BipartiteGraph.matching 2).IsStrongUniqueNeighborExpander 1 1 (1 - 2 * 0) ∧
      (⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 1 ∧
      |((Rel.interedges (⊤ : SimpleGraph (Fin 3)).Adj Finset.univ Finset.univ).card : ℝ) -
          (2 : ℝ) / Fintype.card (Fin 3) * (#(Finset.univ : Finset (Fin 3)) : ℝ) *
            (#(Finset.univ : Finset (Fin 3)) : ℝ)| ≤
        1 * Real.sqrt ((#(Finset.univ : Finset (Fin 3)) : ℝ) *
          (#(Finset.univ : Finset (Fin 3)) : ℝ)) ∧
      (⊤ : SimpleGraph (Fin 3)).edgeVertexIncidenceGraph.IsBiregular 2 2 ∧
      ((BipartiteGraph.completeGraph (Fin 2) (Fin 2)).routedProduct
        BipartiteGraph.completeGraphTwoRouting (BipartiteGraph.matching 2)).IsLeftRegular
        (2 * 1) ∧
      ((BipartiteGraph.completeGraph (Fin 2) (Fin 2)).routedProduct
        BipartiteGraph.completeGraphTwoRouting (BipartiteGraph.matching 2)).IsUnbalanced
        ((2 : ℝ) * 1) ∧
      (∃ ord : ∀ v : Fin 3, Fin 2 ≃
          {e : (⊤ : SimpleGraph (Fin 3)).edgeSet //
            (⊤ : SimpleGraph (Fin 3)).edgeVertexIncidenceGraph.Adj e v},
        ((⊤ : SimpleGraph (Fin 3)).edgeVertexIncidenceGraph.routedProduct ord
          (BipartiteGraph.matching 2)).IsLeftRegular (2 * 1) ∧
        ((⊤ : SimpleGraph (Fin 3)).edgeVertexIncidenceGraph.routedProduct ord
          (BipartiteGraph.matching 2)).IsUnbalanced ((2 : ℝ) * 1)) ∧
      (∃ d : ℕ, 1 ≤ d ∧ 2 ≤ d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ n : ℕ, ((1 / 2 : ℝ) * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) ∧
          ∃ G : SimpleGraph (Fin n), G.IsSpectralExpander d ((1 / 2 : ℝ) * (d : ℝ))) ∧
      (∃ (δ : ℝ) (d n₀ : ℕ), 0 < δ ∧ 1 ≤ d ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ (m : ℕ) (G : BipartiteGraph (Fin n) (Fin m)),
          G.IsLeftRegular d ∧ G.IsUnbalanced (1 / 2) ∧
            G.IsStrongUniqueNeighborExpander d δ (1 - 1 / 2)) := by
  have hm_sun := BipartiteGraph.matching_two_isStrongUniqueNeighborExpander
  have hm_comb : (BipartiteGraph.matching 2).IsCombinatorialExpander 1 1 1 :=
    strongUniqueNeighborExpander_isCombinatorialExpander hm_sun
  have hm_comb_sub : (BipartiteGraph.matching 2).IsCombinatorialExpander 1 1 (1 - 0) := by
    simpa using hm_comb
  have hk3 : (⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 1 :=
    SimpleGraph.isSpectralExpander_top_fin_three
  have hk3_inc : (⊤ : SimpleGraph (Fin 3)).edgeVertexIncidenceGraph.IsBiregular 2 2 :=
    edgeVertexIncidenceGraph_biregular hk3.isRegularOfDegree
  obtain ⟨hm_reg, hm_unb⟩ := matching_two_isLeftRegular_and_unbalanced
  obtain ⟨hprod_reg, hprod_unb⟩ :=
    routedProduct_leftRegular_and_unbalanced BipartiteGraph.completeGraphTwoRouting
      completeGraph_two_two_isBiregular hm_reg hm_unb
  obtain ⟨ord⟩ := exists_rightOrdering_of_biregular hk3_inc
  obtain ⟨hinc_prod_reg, hinc_prod_unb⟩ :=
    routedProduct_leftRegular_and_unbalanced ord hk3_inc hm_reg hm_unb
  exact ⟨hm_comb, fact_comb_to_UN hm_comb_sub, hk3, thm_eml hk3 Finset.univ Finset.univ,
    hk3_inc, hprod_reg, hprod_unb, ⟨ord, hinc_prod_reg, hinc_prod_unb⟩,
    thm_spectral_explicit (by norm_num : (0 : ℝ) < 1 / 2) 2,
    lem_UN_random (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩

end Witnesses

end Papers.arxiv_2310_19149
