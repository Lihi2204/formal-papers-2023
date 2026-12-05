module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.NeighborClosure
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.ForbiddenSubgraph
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Grid
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.GridBoundary
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.GridForbidden

/-!
# Preliminaries for $3$-Neighbor Bootstrap Percolation on Grids

Formalizes Section 3 of Jaka Hedžet and Michael A. Henning,
"$3$-Neighbor bootstrap percolation on grids" (`arXiv:2307.14033v1`, 2023-07-26), together with
shared rectangular-grid column decomposition, summation, and $3$-neighbor propagation helpers
used in the $3 \times m$, $5 \times m$, and $4 \times m$ grid proofs.

## Main declarations

- `Papers.arxiv_2307_14033.percolatingSet_inter_nonempty_of_forbidden`: every $r$-percolating
  set intersects every $r$-forbidden subgraph (`\label{lem:subgraph condition}`, generalized to all
  $r \in \mathbb{N}$).
- `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_path_boundary_boxProd`,
  `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_cycle_boxProd`: boundary-to-boundary
  paths and cycles in $P_n \mathbin{\square} P_m$ are $3$-forbidden.
- `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_p2_boundary_boxProd`,
  `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_col_fiber_boxProd`,
  `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_row_fiber_boxProd`,
  `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_c4_boxProd`: adjacent boundary $P_2$s,
  fibers, and $C_4$ subgraphs in $P_n \mathbin{\square} P_m$ are $3$-forbidden.
- `Papers.arxiv_2307_14033.exists_min_three_grid_no_consec_nonCorner`: repaired statement of
  `\label{lem:three boundary vertices}` for $n, m \ge 3$ and non-corner middle boundary vertices
  (implying no three consecutive collinear boundary vertices).
- `Papers.arxiv_2307_14033.percolationNumber_three_pathBox_two_three`,
  `Papers.arxiv_2307_14033.not_exists_min_pathBox_two_three_no_consec_boundary`: sharp
  $P_2 \mathbin{\square} P_3$ counterexample to the unguarded statement of
  `\label{lem:three boundary vertices}`.
- Shared grid helpers: `Papers.arxiv_2307_14033.boxProd_percolationNumber_eq_rectGrid`,
  `Papers.arxiv_2307_14033.rectGrid_adj_row`, `Papers.arxiv_2307_14033.rectGrid_adj_col`,
  `Papers.arxiv_2307_14033.gridColCard`,
  `Papers.arxiv_2307_14033.card_eq_sum_Ico_gridColCard`,
  `Papers.arxiv_2307_14033.card_inter_union_gridColFinset_two`,
  `Papers.arxiv_2307_14033.card_inter_union_gridColFinset_three`,
  `Papers.arxiv_2307_14033.sum_Ico_pair_blocks`,
  `Papers.arxiv_2307_14033.sum_Ico_triple_blocks`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{lem:subgraph condition}`:
    `Papers.arxiv_2307_14033.percolatingSet_inter_nonempty_of_forbidden`
  - `\label{cor:subgraph condition_1a}`:
    `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_path_boundary_boxProd`,
    `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_cycle_boxProd`
  - `\label{cor:subgraph condition_1}`:
    `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_p2_boundary_boxProd`,
    `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_col_fiber_boxProd`,
    `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_row_fiber_boxProd`,
    `Papers.arxiv_2307_14033.isForbiddenSubgraph_three_of_c4_boxProd`
  - `\label{lem:three boundary vertices}`:
    `Papers.arxiv_2307_14033.exists_min_three_grid_no_consec_nonCorner`
    (repaired; counterexample in
    `Papers.arxiv_2307_14033.not_exists_min_pathBox_two_three_no_consec_boundary`).

## Formalization Notes

- `\label{lem:three boundary vertices}` is stated for arbitrary $m, n \in \mathbb{N}$ (and under the
  paper's standing boundary-vertex convention $n, m \ge 2$). For $G = P_2 \mathbin{\square} P_3$,
  $m(G, 3) = 5$ and every minimum $3$-percolating set contains all four degree-$2$ corners together
  with one degree-$3$ midpoint, hence always contains three consecutive collinear boundary vertices
  centered at a degree-$3$ vertex. Restricting to $n, m \ge 3$ and non-corner middle vertices
  restores the lemma and suffices for all downstream results in the paper.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Section 3 Preliminary Results (`arXiv:2307.14033v1`) -/

section Section3Prelims

/-- If `H` is a nonempty subgraph of `G` in which every vertex has strictly fewer than `r`
neighbors in `V(G) \ V(H)`, then every `r`-percolating set of `G` contains at least one vertex of
`H`. -/
theorem percolatingSet_inter_nonempty_of_forbidden {V : Type*} {G : SimpleGraph V}
    {r : ℕ} {H : G.Subgraph} (hne : H.verts.Nonempty)
    (hdeg : ∀ v ∈ H.verts, (G.neighborSet v \ H.verts).encard < r)
    {A : Set V} (hA : IsPercolatingSet G r A) :
    (A ∩ H.verts).Nonempty :=
  have hF : IsForbiddenSubgraph G r H := by rw [isForbiddenSubgraph_iff]; exact ⟨hne, hdeg⟩
  hF.inter_nonempty_of_isPercolatingSet hA

private lemma degree_boxProd_eq_rectGrid (n m : ℕ) (v : Fin n × Fin m) :
    (pathGraph n □ pathGraph m).degree v = (rectGridGraph n m).degree v := by
  have hset : (pathGraph n □ pathGraph m).neighborSet v = (rectGridGraph n m).neighborSet v := by
    ext w
    simp [rectGridGraph_eq_boxProd]
  have heq : ↑((pathGraph n □ pathGraph m).neighborSet v) ≃
      ↑((rectGridGraph n m).neighborSet v) :=
    { toFun := fun z ↦ ⟨z.1, hset ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, hset.symm ▸ z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp only [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr heq

private lemma isForbiddenSubgraph_three_boxProd_of_rectGrid {n m : ℕ}
    {H : (pathGraph n □ pathGraph m).Subgraph} {K : (rectGridGraph n m).Subgraph}
    (hK : IsForbiddenSubgraph (rectGridGraph n m) 3 K) (hverts : K.verts = H.verts) :
    IsForbiddenSubgraph (pathGraph n □ pathGraph m) 3 H := by
  rw [isForbiddenSubgraph_iff] at hK ⊢
  refine ⟨hverts ▸ hK.1, fun w hw ↦ ?_⟩
  have hns : (pathGraph n □ pathGraph m).neighborSet w = (rectGridGraph n m).neighborSet w := by
    ext z
    simp [rectGridGraph_eq_boxProd]
  rw [hns, ← hverts]
  exact hK.2 w (hverts.symm ▸ hw)

/-- Any simple path joining two distinct boundary vertices (of degree at most `3`) in
`pathGraph n □ pathGraph m` is a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_path_boundary_boxProd {n m : ℕ} {u v : Fin n × Fin m}
    {p : (pathGraph n □ pathGraph m).Walk u v} (hp : p.IsPath) (huv : u ≠ v)
    (hu : (pathGraph n □ pathGraph m).degree u ≤ 3)
    (hv : (pathGraph n □ pathGraph m).degree v ≤ 3) :
    IsForbiddenSubgraph (pathGraph n □ pathGraph m) 3 p.toSubgraph := by
  let q := p.map (rectGridIsoBoxProd n m).symm.toHom
  have hq : q.IsPath := hp.map (rectGridIsoBoxProd n m).symm.injective
  have hforb := isForbiddenSubgraph_three_of_isPath_boundary hq huv
    (by rw [isGridBoundary_def]; change (rectGridGraph n m).degree u ≤ 3
        rw [← degree_boxProd_eq_rectGrid]; exact hu)
    (by rw [isGridBoundary_def]; change (rectGridGraph n m).degree v ≤ 3
        rw [← degree_boxProd_eq_rectGrid]; exact hv)
  refine isForbiddenSubgraph_three_boxProd_of_rectGrid hforb ?_
  ext w
  dsimp only [q]
  rw [Walk.mem_verts_toSubgraph, Walk.mem_verts_toSubgraph, Walk.support_map]
  simp

/-- Every cycle in `pathGraph n □ pathGraph m` is a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_cycle_boxProd {n m : ℕ} {u : Fin n × Fin m}
    {c : (pathGraph n □ pathGraph m).Walk u u} (hc : c.IsCycle) :
    IsForbiddenSubgraph (pathGraph n □ pathGraph m) 3 c.toSubgraph := by
  let q := c.map (rectGridIsoBoxProd n m).symm.toHom
  have hq : q.IsCycle := hc.map (rectGridIsoBoxProd n m).symm.injective
  have hforb := isForbiddenSubgraph_three_of_isCycle hq
  refine isForbiddenSubgraph_three_boxProd_of_rectGrid hforb ?_
  ext w
  dsimp only [q]
  rw [Walk.mem_verts_toSubgraph, Walk.mem_verts_toSubgraph, Walk.support_map]
  simp

/-- Any two adjacent boundary vertices (of degree at most `3`) in `pathGraph n □ pathGraph m`
induce a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_p2_boundary_boxProd {n m : ℕ} {u v : Fin n × Fin m}
    (hadj : (pathGraph n □ pathGraph m).Adj u v)
    (hu : (pathGraph n □ pathGraph m).degree u ≤ 3)
    (hv : (pathGraph n □ pathGraph m).degree v ≤ 3) :
    IsForbiddenSubgraph (pathGraph n □ pathGraph m) 3
      ((⊤ : (pathGraph n □ pathGraph m).Subgraph).induce ({u, v} : Set (Fin n × Fin m))) := by
  have hu' : isGridBoundary u := by
    rw [isGridBoundary_def, ← degree_boxProd_eq_rectGrid]; exact hu
  have hv' : isGridBoundary v := by
    rw [isGridBoundary_def, ← degree_boxProd_eq_rectGrid]; exact hv
  have hadj' : (rectGridGraph n m).Adj u v := by rwa [rectGridGraph_eq_boxProd]
  exact isForbiddenSubgraph_three_boxProd_of_rectGrid
    (isForbiddenSubgraph_three_of_boundary_pair hadj' hu' hv') rfl

/-- Every column fiber in `pathGraph n □ pathGraph m` (`0 < n`) induces a $3$-forbidden
subgraph. -/
theorem isForbiddenSubgraph_three_of_col_fiber_boxProd {n m : ℕ} (hn : 0 < n) (j : Fin m) :
    IsForbiddenSubgraph (pathGraph n □ pathGraph m) 3
      ((⊤ : (pathGraph n □ pathGraph m).Subgraph).induce (gridCol j)) :=
  isForbiddenSubgraph_three_boxProd_of_rectGrid (isForbiddenSubgraph_three_gridCol hn j) rfl

/-- Every row fiber in `pathGraph n □ pathGraph m` (`0 < m`) induces a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_row_fiber_boxProd {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    IsForbiddenSubgraph (pathGraph n □ pathGraph m) 3
      ((⊤ : (pathGraph n □ pathGraph m).Subgraph).induce (gridRow i)) :=
  isForbiddenSubgraph_three_boxProd_of_rectGrid (isForbiddenSubgraph_three_gridRow hm i) rfl

/-- Any subgraph `H` of `pathGraph n □ pathGraph m` isomorphic to `cycleGraph 4` is a
$3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_c4_boxProd {n m : ℕ}
    {H : (pathGraph n □ pathGraph m).Subgraph} (hc4 : Nonempty (H.coe ≃g cycleGraph 4)) :
    IsForbiddenSubgraph (pathGraph n □ pathGraph m) 3 H := by
  classical
  obtain ⟨e⟩ := hc4
  have hne : H.verts.Nonempty := ⟨(e.symm 0).1, (e.symm 0).2⟩
  refine isForbiddenSubgraph_of_degree_lt_add hne fun v hv ↦ ?_
  have hdeg_coe : H.coe.degree ⟨v, hv⟩ = (cycleGraph 4).degree (e ⟨v, hv⟩) :=
    (e.degree_eq ⟨v, hv⟩).symm
  rw [cycleGraph_degree_three_le] at hdeg_coe
  have hsub : Subtype.val '' H.coe.neighborSet ⟨v, hv⟩ ⊆
      (pathGraph n □ pathGraph m).neighborSet v ∩ H.verts := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨H.adj_sub hw, w.2⟩
  have hnc : (H.coe.neighborSet ⟨v, hv⟩).ncard = 2 := by
    rw [ncard_neighborSet, hdeg_coe]
  have h2 : 2 ≤ ((pathGraph n □ pathGraph m).neighborSet v ∩ H.verts).ncard := by
    rw [← hnc, ← Set.ncard_image_of_injective (H.coe.neighborSet ⟨v, hv⟩) Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdeg : (pathGraph n □ pathGraph m).degree v ≤ 4 := by
    rw [degree_boxProd_eq_rectGrid]
    exact degree_rectGridGraph_le_four n m v
  omega

/-- For `3 ≤ n` and `3 ≤ m`, `pathGraph n □ pathGraph m` admits a minimum $3$-percolating finset
`S` containing no three consecutive boundary vertices centered at a non-corner boundary vertex (and
in particular no three consecutive collinear boundary vertices). -/
theorem exists_min_three_grid_no_consec_nonCorner {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∃ S : Finset (Fin n × Fin m),
      IsMinPercolatingSet (pathGraph n □ pathGraph m) 3 (S : Set (Fin n × Fin m)) ∧
        NoThreeConsecNonCornerBoundary (S : Set (Fin n × Fin m)) := by
  obtain ⟨S, hSmin, hno⟩ := exists_isMinPercolatingSet_no_three_consec_nonCorner_boundary hn hm
  rw [rectGridGraph_eq_boxProd] at hSmin
  exact ⟨S, hSmin, hno⟩

/-- Exact $3$-percolation number of `pathGraph 2 □ pathGraph 3` (`m(P_2 □ P_3, 3) = 5`). -/
theorem percolationNumber_three_pathBox_two_three :
    percolationNumber (pathGraph 2 □ pathGraph 3) 3 = 5 := by
  rw [← rectGridGraph_eq_boxProd]
  exact percolationNumber_rectGridGraph_two_three

/-- On `pathGraph 2 □ pathGraph 3`, no minimum $3$-percolating finset avoids three consecutive
collinear boundary vertices (showing the `3 ≤ n` bound for non-consecutive boundary sets is
sharp). -/
theorem not_exists_min_pathBox_two_three_no_consec_boundary :
    ¬ ∃ S : Finset (Fin 2 × Fin 3),
      IsMinPercolatingSet (pathGraph 2 □ pathGraph 3) 3 (S : Set (Fin 2 × Fin 3)) ∧
        NoThreeConsecCollinearBoundary (S : Set (Fin 2 × Fin 3)) := by
  rw [← rectGridGraph_eq_boxProd]
  exact not_exists_min_two_three_no_consec_boundary

end Section3Prelims

/-! ### 2. Shared Grid Adjacency, Column Summation, and Propagation Helpers -/

section SharedGridHelpers

lemma boxProd_percolationNumber_eq_rectGrid (n m r : ℕ) :
    percolationNumber (pathGraph n □ pathGraph m) r = percolationNumber (rectGridGraph n m) r := by
  rw [← rectGridGraph_eq_boxProd]

lemma rectGrid_adj_col {n m : ℕ} (i : Fin n) {j₁ j₂ : Fin m}
    (h : (j₁ : ℕ) + 1 = j₂ ∨ (j₂ : ℕ) + 1 = j₁) :
    (rectGridGraph n m).Adj (i, j₁) (i, j₂) :=
  rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, h⟩)

lemma rectGrid_adj_row {n m : ℕ} {i₁ i₂ : Fin n} (j : Fin m)
    (h : (i₁ : ℕ) + 1 = i₂ ∨ (i₂ : ℕ) + 1 = i₁) :
    (rectGridGraph n m).Adj (i₁, j) (i₂, j) :=
  rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, h⟩)

lemma card_inter_union_gridColFinset_two {n m : ℕ} (S : Finset (Fin n × Fin m))
    {j₁ j₂ : Fin m} (h12 : j₁ ≠ j₂) :
    (S ∩ (gridColFinset j₁ ∪ gridColFinset j₂)).card =
      (S ∩ gridColFinset j₁).card + (S ∩ gridColFinset j₂).card := by
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint
    ((disjoint_gridColFinset h12).mono Finset.inter_subset_right Finset.inter_subset_right)

lemma card_inter_union_gridColFinset_three {n m : ℕ} (S : Finset (Fin n × Fin m))
    {j₁ j₂ j₃ : Fin m} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) :
    (S ∩ (gridColFinset j₁ ∪ gridColFinset j₂ ∪ gridColFinset j₃)).card =
      (S ∩ gridColFinset j₁).card + (S ∩ gridColFinset j₂).card +
        (S ∩ gridColFinset j₃).card := by
  rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
  have hd12 : Disjoint (S ∩ gridColFinset j₁) (S ∩ gridColFinset j₂) :=
    (disjoint_gridColFinset h12).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd123 : Disjoint (S ∩ gridColFinset j₁ ∪ S ∩ gridColFinset j₂) (S ∩ gridColFinset j₃) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_gridColFinset h13).mono Finset.inter_subset_right Finset.inter_subset_right,
       (disjoint_gridColFinset h23).mono Finset.inter_subset_right Finset.inter_subset_right⟩
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]

/-- Number of vertices of `S` in column `j` (`0`-indexed; `0` when `m ≤ j`). -/
def gridColCard {n m : ℕ} (S : Finset (Fin n × Fin m)) (j : ℕ) : ℕ :=
  if h : j < m then (S ∩ gridColFinset ⟨j, h⟩).card else 0

lemma gridColCard_def {n m : ℕ} (S : Finset (Fin n × Fin m)) (j : ℕ) :
    gridColCard S j = if h : j < m then (S ∩ gridColFinset ⟨j, h⟩).card else 0 := rfl

@[simp]
lemma gridColCard_lt {n m : ℕ} (S : Finset (Fin n × Fin m)) {j : ℕ} (hj : j < m) :
    gridColCard S j = (S ∩ gridColFinset ⟨j, hj⟩).card := by
  simp [gridColCard_def, hj]

@[simp]
lemma gridColCard_ge {n m : ℕ} (S : Finset (Fin n × Fin m)) {j : ℕ} (hj : m ≤ j) :
    gridColCard S j = 0 := by
  simp [gridColCard_def, hj]

/-- Column cardinality decomposition indexed over `Finset.Ico 0 m`. -/
lemma card_eq_sum_Ico_gridColCard {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    S.card = ∑ j ∈ Finset.Ico 0 m, gridColCard S j := by
  rw [card_eq_sum_inter_gridColFinset, Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ gridColCard S j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gridColCard_lt S j.isLt]

lemma sum_Ico_pair_blocks (f : ℕ → ℕ) (a : ℕ) :
    ∀ k : ℕ, (∑ j ∈ Finset.Ico a (a + 2 * k), f j) =
      ∑ t ∈ Finset.range k, (f (a + 2 * t) + f (a + 2 * t + 1))
  | 0 => by simp
  | k + 1 => by
    have hsplit : Finset.Ico a (a + 2 * (k + 1)) =
        Finset.Ico a (a + 2 * k) ∪ Finset.Ico (a + 2 * k) (a + 2 * (k + 1)) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico a (a + 2 * k))
        (Finset.Ico (a + 2 * k) (a + 2 * (k + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + 2 * k) (a + 2 * (k + 1))
    rw [hsplit, Finset.sum_union hdisj, sum_Ico_pair_blocks f a k, Finset.sum_range_succ]
    have h2 : ∑ j ∈ Finset.Ico (a + 2 * k) (a + 2 * (k + 1)), f j =
        f (a + 2 * k) + f (a + 2 * k + 1) := by
      have hsucc : a + 2 * (k + 1) = (a + 2 * k + 1) + 1 := by omega
      rw [hsucc, Finset.sum_Ico_succ_top (by omega),
        Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [h2]

lemma sum_Ico_triple_blocks (f : ℕ → ℕ) (a : ℕ) :
    ∀ k : ℕ, (∑ j ∈ Finset.Ico a (a + 3 * k), f j) =
      ∑ t ∈ Finset.range k, (f (a + 3 * t) + f (a + 3 * t + 1) + f (a + 3 * t + 2))
  | 0 => by simp
  | k + 1 => by
    have hsplit : Finset.Ico a (a + 3 * (k + 1)) =
        Finset.Ico a (a + 3 * k) ∪ Finset.Ico (a + 3 * k) (a + 3 * (k + 1)) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico a (a + 3 * k))
        (Finset.Ico (a + 3 * k) (a + 3 * (k + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + 3 * k) (a + 3 * (k + 1))
    rw [hsplit, Finset.sum_union hdisj, sum_Ico_triple_blocks f a k, Finset.sum_range_succ]
    have h3 : ∑ j ∈ Finset.Ico (a + 3 * k) (a + 3 * (k + 1)), f j =
        f (a + 3 * k) + f (a + 3 * k + 1) + f (a + 3 * k + 2) := by
      have hsucc : a + 3 * (k + 1) = (a + 3 * k + 2) + 1 := by omega
      rw [hsucc, Finset.sum_Ico_succ_top (by omega),
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
        Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [h3]

end SharedGridHelpers

end Papers.arxiv_2307_14033
