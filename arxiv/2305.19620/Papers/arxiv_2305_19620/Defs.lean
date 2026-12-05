module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Mostafa
   Tavakoli, "Graphs whose mixed metric dimension is equal to their order", arXiv:2305.19620,
   https://arxiv.org/abs/2305.19620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.MaximalNeighbor

/-!
# Foundational Definitions, Characterization, and Small Examples (`arXiv:2305.19620`, §1–§2)

This module formalizes the core definitions, cited characterization results from Section 1, and
the introductory examples and small benchmark graphs from the opening of Section 2 of
Ali Ghalavand, Sandi Klavžar, and Mostafa Tavakoli, *Graphs whose mixed metric dimension is equal
to their order* (`arXiv:2305.19620`):

1. **Max-mdim graphs (`IsMaxMdim`)**: finite simple graphs whose mixed metric dimension
   `G.mixedMetricDim` equals their vertex count `Fintype.card V`, together with the maximal-neighbor
   characterization and the forcing lemma.
2. **Chemical graphs (`IsChemicalGraph`)** and **cut-vertex invariants** (`cutVertexSet`,
   `cutVertexCount`, representing $\mathrm{CV}(G)$ and $\zeta(G)$).
3. **Introductory examples and benchmark graphs**: complete graphs (`isMaxMdim_completeGraph`),
   $K_4 - e$ (`SimpleGraph.diamondGraph`, `isMaxMdim_diamondGraph`), the $6$-vertex strong product
   $P_3 \boxtimes P_2$ (`fig1Graph`), and the $6$-vertex degree-$4$
   graph $G_6$ (`graphG6`) demonstrating sharpness of $n(G) \ge 7$ in
   `\label{thm:Delta}`.

## Main declarations

* `Papers.arxiv_2305_19620.IsMaxMdim`
* `Papers.arxiv_2305_19620.mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor`
* `Papers.arxiv_2305_19620.isMaxMdim_iff_forall_hasMaximalNeighbor`
* `Papers.arxiv_2305_19620.mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor`
* `Papers.arxiv_2305_19620.IsChemicalGraph`
* `Papers.arxiv_2305_19620.cutVertexSet`, `Papers.arxiv_2305_19620.cutVertexCount`
* `Papers.arxiv_2305_19620.isMaxMdim_completeGraph`
* `Papers.arxiv_2305_19620.diamondGraph_connected`,
  `Papers.arxiv_2305_19620.isMaxMdim_diamondGraph`
* `Papers.arxiv_2305_19620.fig1Graph`, `Papers.arxiv_2305_19620.isMaxMdim_fig1Graph`
* `Papers.arxiv_2305_19620.graphG6`, `Papers.arxiv_2305_19620.isMaxMdim_graphG6`,
  `Papers.arxiv_2305_19620.maxDegree_graphG6`

## Source correspondence

* `main.tex` (`arXiv:2305.19620`):
  * Lines 89–95, `\label{thm:motivation}`: `IsMaxMdim`,
    `mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor`,
    `isMaxMdim_iff_forall_hasMaximalNeighbor`.
  * Lines 99–101: `cutVertexSet`, `cutVertexCount`, `cutVertexCount_eq_zero_iff`.
  * Lines 103–105, `\label{lem:max-neigbor}`:
    `mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor`.
  * Lines 114–116: `isMaxMdim_completeGraph`, `diamondGraph_connected`, `isMaxMdim_diamondGraph`
    (on `SimpleGraph.diamondGraph`).
  * Lines 117–147, `\label{fig:P3-strong-P2}`: `fig1Graph`, `fig1Graph_connected`,
    `isMaxMdim_fig1Graph`, `maxDegree_fig1Graph`.
  * Lines 163–197, `\label{fig:G6}`: `graphG6`, `graphG6_connected`, `isMaxMdim_graphG6`,
    `maxDegree_graphG6`.
  * Line 204: `IsChemicalGraph`.

## Formalization Notes

None in this module (nontriviality `[Nontrivial V]` on `completeGraph V` reflects the standard
graph-theoretic convention $n(G) \ge 2$ for complete max-mdim graphs, since $K_1$ has
$\mathrm{mdim}(K_1) = 0$).
-/

public section

namespace Papers.arxiv_2305_19620

open SimpleGraph

/-! ### 1. Max-mdim Graphs and Maximal-Neighbor Characterization -/

section MaxMdim

variable {V W : Type*}

/-- A finite simple graph `G` on vertex type `V` is a **max-mdim graph** if its mixed metric
dimension equals its order `Fintype.card V`. -/
def IsMaxMdim [Fintype V] (G : SimpleGraph V) : Prop :=
  G.mixedMetricDim = Fintype.card V

/-- Definitional expansion of `IsMaxMdim`. -/
theorem isMaxMdim_def [Fintype V] (G : SimpleGraph V) :
    IsMaxMdim G = (G.mixedMetricDim = Fintype.card V) := by
  rfl

/-- Logical characterization of `IsMaxMdim`. -/
@[simp, grind =]
theorem isMaxMdim_iff [Fintype V] {G : SimpleGraph V} :
    IsMaxMdim G ↔ G.mixedMetricDim = Fintype.card V := by
  rfl

/-- Graph isomorphisms preserve and reflect `IsMaxMdim`. -/
theorem Iso.isMaxMdim_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMaxMdim G ↔ IsMaxMdim H := by
  rw [isMaxMdim_def, isMaxMdim_def, e.mixedMetricDim_eq, Fintype.card_congr e.toEquiv]

/-- Characterization of finite graphs whose mixed metric dimension equals their order:
`G.mixedMetricDim = Fintype.card V` if and only if every vertex of `G` has a maximal neighbor
(Kelenc, Kuziak, Taranenko, and Yero). -/
theorem mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor [Fintype V] (G : SimpleGraph V) :
    G.mixedMetricDim = Fintype.card V ↔ ∀ v : V, PaperLib.SimpleGraph.HasMaximalNeighbor G v :=
  PaperLib.SimpleGraph.mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor G

/-- A finite simple graph `G` is a max-mdim graph if and only if every vertex of `G` has a maximal
neighbor. -/
theorem isMaxMdim_iff_forall_hasMaximalNeighbor [Fintype V] (G : SimpleGraph V) :
    IsMaxMdim G ↔ ∀ v : V, PaperLib.SimpleGraph.HasMaximalNeighbor G v := by
  rw [isMaxMdim_iff, mixedMetricDim_eq_card_iff_forall_hasMaximalNeighbor]

/-- Every vertex of a max-mdim graph has a maximal neighbor. -/
theorem IsMaxMdim.hasMaximalNeighbor [Fintype V] {G : SimpleGraph V} (hG : IsMaxMdim G) (v : V) :
    PaperLib.SimpleGraph.HasMaximalNeighbor G v :=
  (isMaxMdim_iff_forall_hasMaximalNeighbor G).mp hG v

/-- A finite simple graph in which every vertex has a maximal neighbor is a max-mdim graph. -/
theorem IsMaxMdim.of_forall_hasMaximalNeighbor [Fintype V] {G : SimpleGraph V}
    (h : ∀ v : V, PaperLib.SimpleGraph.HasMaximalNeighbor G v) : IsMaxMdim G :=
  (isMaxMdim_iff_forall_hasMaximalNeighbor G).mpr h

/-- If `S` is a mixed resolving set (`SimpleGraph.IsMixedMetricGenerator`) for a simple graph `G`
and a vertex `v` of `G` has a maximal neighbor, then `v ∈ S`. -/
theorem mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor {G : SimpleGraph V} {S : Set V}
    {v : V} (hS : G.IsMixedMetricGenerator S)
    (hv : PaperLib.SimpleGraph.HasMaximalNeighbor G v) : v ∈ S :=
  PaperLib.SimpleGraph.mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor hv hS

end MaxMdim

/-! ### 2. Chemical Graphs and Cut-Vertex Invariants -/

section Invariants

variable {V W : Type*}

/-- A finite simple graph `G` is a **chemical graph** if its maximum degree is at most `4`. -/
def IsChemicalGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree ≤ 4

/-- Definitional expansion of `IsChemicalGraph`. -/
theorem isChemicalGraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsChemicalGraph G = (G.maxDegree ≤ 4) := by
  rfl

/-- Logical characterization of `IsChemicalGraph`. -/
@[simp, grind =]
theorem isChemicalGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsChemicalGraph G ↔ G.maxDegree ≤ 4 := by
  rfl

/-- Graph isomorphisms preserve and reflect `IsChemicalGraph`. -/
theorem Iso.isChemicalGraph_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsChemicalGraph G ↔ IsChemicalGraph H := by
  rw [isChemicalGraph_def, isChemicalGraph_def, e.maxDegree_eq]

/-- The set $\mathrm{CV}(G)$ of all cut vertices of a simple graph `G`. -/
def cutVertexSet (G : SimpleGraph V) : Set V :=
  {v : V | G.IsCutVertex v}

/-- Definitional expansion of `cutVertexSet`. -/
theorem cutVertexSet_def (G : SimpleGraph V) :
    cutVertexSet G = {v : V | G.IsCutVertex v} := by
  rfl

/-- Membership in `cutVertexSet G` is equivalent to `G.IsCutVertex v`. -/
@[simp, grind =]
theorem mem_cutVertexSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ cutVertexSet G ↔ G.IsCutVertex v := by
  rfl

/-- The number $\zeta(G) = |\mathrm{CV}(G)|$ of cut vertices of a simple graph `G`. -/
noncomputable def cutVertexCount (G : SimpleGraph V) : ℕ :=
  (cutVertexSet G).ncard

/-- Definitional expansion of `cutVertexCount`. -/
theorem cutVertexCount_def (G : SimpleGraph V) :
    cutVertexCount G = (cutVertexSet G).ncard := by
  rfl

/-- On a finite vertex type `V`, `cutVertexCount G ≤ Fintype.card V`. -/
theorem cutVertexCount_le_card [Fintype V] (G : SimpleGraph V) :
    cutVertexCount G ≤ Fintype.card V := by
  rw [cutVertexCount_def, ← Nat.card_eq_fintype_card]
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ V)

/-- On a finite vertex type `V`, the set of non-cut vertices `Set.univ \ cutVertexSet G` has
cardinality `Fintype.card V - cutVertexCount G`. -/
theorem ncard_compl_cutVertexSet [Fintype V] (G : SimpleGraph V) :
    (Set.univ \ cutVertexSet G).ncard = Fintype.card V - cutVertexCount G := by
  rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ V,
    Nat.card_eq_fintype_card, cutVertexCount_def]

/-- On a finite vertex type `V`, `cutVertexCount G = 0` if and only if `G` has no cut vertices. -/
theorem cutVertexCount_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    cutVertexCount G = 0 ↔ ∀ v : V, ¬ G.IsCutVertex v := by
  rw [cutVertexCount_def, Set.ncard_eq_zero (s := cutVertexSet G) (hs := Set.toFinite _),
    Set.eq_empty_iff_forall_notMem]
  simp

end Invariants

/-! ### 3. Introductory Examples and Benchmark Graphs (`K_n`, `K_4 - e`, `P_3 ⊠ P_2`, `G_6`) -/

section Examples

/-- Every complete graph on a nontrivial finite vertex type is a max-mdim graph. -/
theorem isMaxMdim_completeGraph {V : Type*} [Fintype V] [Nontrivial V] :
    IsMaxMdim (completeGraph V) := by
  rw [isMaxMdim_iff]
  exact PaperLib.SimpleGraph.mixedMetricDim_completeGraph

/-- The canonical diamond graph $K_4 - e$ (`SimpleGraph.diamondGraph`) is connected. -/
theorem diamondGraph_connected : SimpleGraph.diamondGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h1 : ∀ w : Fin 4, SimpleGraph.diamondGraph.Reachable 1 w := by
    intro w
    fin_cases w
    · exact Adj.reachable (SimpleGraph.diamondGraph_adj.mpr (by decide))
    · exact Reachable.refl 1
    · exact Adj.reachable (SimpleGraph.diamondGraph_adj.mpr (by decide))
    · exact Adj.reachable (SimpleGraph.diamondGraph_adj.mpr (by decide))
  exact (h1 u).symm.trans (h1 v)

/-- The canonical diamond graph $K_4 - e$ (`SimpleGraph.diamondGraph`) is a max-mdim graph. -/
theorem isMaxMdim_diamondGraph : IsMaxMdim SimpleGraph.diamondGraph := by
  rw [isMaxMdim_iff_forall_hasMaximalNeighbor]
  simp only [PaperLib.SimpleGraph.hasMaximalNeighbor_iff,
    PaperLib.SimpleGraph.isMaximalNeighbor_iff, SimpleGraph.diamondGraph_adj]
  decide

/-- The $6$-vertex strong-product graph $P_3 \boxtimes P_2$ depicted in Figure 1 of the source
paper. -/
abbrev fig1Graph : SimpleGraph (Fin 3 × Fin 2) :=
  pathGraph 3 ⊠ pathGraph 2

/-- The graph `fig1Graph` ($P_3 \boxtimes P_2$) is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected :=
  SimpleGraph.Connected.strongProd (connected_pathGraph_add_one 2) (connected_pathGraph_add_one 1)

/-- The graph `fig1Graph` ($P_3 \boxtimes P_2$) is a max-mdim graph. -/
theorem isMaxMdim_fig1Graph : IsMaxMdim fig1Graph := by
  rw [isMaxMdim_iff_forall_hasMaximalNeighbor]
  rintro ⟨i, b⟩
  refine ⟨(i, 1 - b), ?_, ?_⟩
  · have hb : b ≠ 1 - b := by fin_cases b <;> decide
    have hadj : (pathGraph 2).Adj b (1 - b) := by fin_cases b <;> decide
    exact strongProd_adj.mpr ⟨fun h ↦ hb (congrArg Prod.snd h), Or.inl rfl, Or.inr hadj⟩
  · rintro ⟨j, c⟩ hij hjne
    rcases strongProd_adj.mp hij with ⟨_, hij1, _⟩
    have hbc : 1 - b = c ∨ (pathGraph 2).Adj (1 - b) c := by
      fin_cases b <;> fin_cases c <;> decide
    exact strongProd_adj.mpr ⟨hjne.symm, hij1, hbc⟩

/-- The graph `fig1Graph` ($P_3 \boxtimes P_2$) has maximum degree `5`. -/
theorem maxDegree_fig1Graph : fig1Graph.maxDegree = 5 := by
  decide

/-- The $6$-vertex graph $G_6$ from Figure 2 (`0 = x₃`, `1 = y`, `2 = x`, `3 = x₂`, `4 = x₁`,
`5 = x₁'`), which satisfies `n(G_6) = 6`, `Δ(G_6) = 4`, and `IsMaxMdim G_6`. -/
@[expose]
def graphG6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
    (u = 5 ∧ (v = 3 ∨ v = 4))
  symm := ⟨by
    rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> simp⟩
  loopless := ⟨by
    rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp at h⟩

/-- Decidable adjacency on `graphG6`. -/
instance instDecidableRelGraphG6Adj : DecidableRel graphG6.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
    (u = 5 ∧ (v = 3 ∨ v = 4)))

/-- Explicit characterization of adjacency in `graphG6`. -/
@[simp]
theorem graphG6_adj {u v : Fin 6} :
    graphG6.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
      (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
      (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
      (u = 5 ∧ (v = 3 ∨ v = 4)) :=
  Iff.rfl

/-- The graph `graphG6` is connected. -/
theorem graphG6_connected : graphG6.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h1 : ∀ w : Fin 6, graphG6.Reachable 1 w := by
    intro w
    fin_cases w
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : graphG6.Adj 1 3)).trans
        (Adj.reachable (by decide : graphG6.Adj 3 5))
  exact (h1 u).symm.trans (h1 v)

/-- The graph `graphG6` is a max-mdim graph (`mdim(G_6) = 6`). -/
theorem isMaxMdim_graphG6 : IsMaxMdim graphG6 := by
  rw [isMaxMdim_iff_forall_hasMaximalNeighbor]
  simp only [PaperLib.SimpleGraph.hasMaximalNeighbor_iff,
    PaperLib.SimpleGraph.isMaximalNeighbor_iff]
  decide

/-- The graph `graphG6` has maximum degree `4`, witnessing that the order hypothesis `7 ≤ n(G)` in
the maximum-degree bound `\label{thm:Delta}` is sharp. -/
theorem maxDegree_graphG6 : graphG6.maxDegree = 4 := by
  decide

end Examples

end Papers.arxiv_2305_19620
