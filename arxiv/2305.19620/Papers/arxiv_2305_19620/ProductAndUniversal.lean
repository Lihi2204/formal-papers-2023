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

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2305_19620.Defs

/-!
# Strong Products, Sharpness Families, and Universal Vertices (`arXiv:2305.19620`, §2)

This module formalizes the strong-product construction of max-mdim graphs, the infinite sharpness
family $P_n \boxtimes K_2$ attaining maximum degree `5`, and the mixed metric dimension of graphs
containing universal vertices from Section 2 of Ali Ghalavand, Sandi Klavžar, and Mostafa Tavakoli,
*Graphs whose mixed metric dimension is equal to their order* (`arXiv:2305.19620`):

1. **Strong products with complete graphs**: in `G ⊠ completeGraph W`, any
   two distinct vertices `(v, w₁)` and `(v, w₂)` in the same fiber over `v` are maximal neighbors
   of each other, so `G ⊠ completeGraph (Fin 2)` (as well as `G ⊠ completeGraph W` for nontrivial
   `W` and `G ⊠ pathGraph 2`) is a max-mdim graph for every finite graph `G`.
2. **Sharpness family $P_n \boxtimes K_2$**: for every `n ≥ 3`,
   `pathGraph n ⊠ completeGraph (Fin 2)` is a connected max-mdim graph on `2 * n` vertices with
   maximum degree `5`, showing that the lower bound `5 ≤ G.maxDegree` for connected max-mdim graphs
   of order at least `7`
   cannot be improved.
3. **Graphs with universal vertices**: finite degree characterization of `SimpleGraph.IsUniversal`,
   max-mdim property when at least two universal vertices exist (including subgraphs of
   `completeGraph V` obtained by deleting edges avoiding two distinct vertices), and the exact
   formula `G.mixedMetricDim = Fintype.card V - 1` when `G` has a unique universal vertex `x`,
   proved via the explicit distance-`2` versus distance-`1` resolving witness outside
   `G.closedNeighborSet a` for `{x}ᶜ`.

## Main declarations

* `Papers.arxiv_2305_19620.isMaximalNeighbor_strongProd_completeGraph`
* `Papers.arxiv_2305_19620.isMaximalNeighbor_strongProd_completeGraph_two`
* `Papers.arxiv_2305_19620.isMaxMdim_strongProd_completeGraph`
* `Papers.arxiv_2305_19620.isMaxMdim_strongProd_completeGraph_two`
* `Papers.arxiv_2305_19620.isMaxMdim_strongProd_pathGraph_two`
* `Papers.arxiv_2305_19620.connected_pathGraph_strongProd_completeGraph_two`
* `Papers.arxiv_2305_19620.maxDegree_pathGraph_strongProd_completeGraph_two`
* `Papers.arxiv_2305_19620.sharpness_pathGraph_strongProd_completeGraph_two`
* `Papers.arxiv_2305_19620.isUniversal_iff_degree_eq_card_sub_one`
* `Papers.arxiv_2305_19620.isMaxMdim_of_two_universal`
* `Papers.arxiv_2305_19620.isMaxMdim_completeGraph_deleteEdges`
* `Papers.arxiv_2305_19620.exists_edist_two_edgeEDist_one_of_unique_isUniversal`
* `Papers.arxiv_2305_19620.isMixedMetricGenerator_compl_singleton_of_unique_isUniversal`
* `Papers.arxiv_2305_19620.mixedMetricDim_eq_card_sub_one_of_existsUnique_isUniversal`

## Source correspondence

* `main.tex` (`arXiv:2305.19620`):
  * Line 99: `isUniversal_iff_degree_eq_card_sub_one`.
  * Line 115: `isUniversal_completeGraph_deleteEdges_of_forall_notMem`,
    `isUniversal_completeGraph_deleteEdges_subgraph_iff`,
    `isMaxMdim_completeGraph_deleteEdges`,
    `isMaxMdim_completeGraph_deleteEdges_subgraph`.
  * Lines 212–219, `\label{prop:strong}`:
    `isMaximalNeighbor_strongProd_completeGraph`,
    `isMaximalNeighbor_strongProd_completeGraph_two`,
    `isMaxMdim_strongProd_completeGraph_two`,
    `isMaxMdim_strongProd_completeGraph`,
    `isMaxMdim_strongProd_pathGraph_two`.
  * Line 221: `connected_pathGraph_strongProd_completeGraph_two`,
    `isMaxMdim_pathGraph_strongProd_completeGraph_two`,
    `card_pathGraph_strongProd_completeGraph_two`,
    `maxDegree_pathGraph_strongProd_completeGraph_two`,
    `sharpness_pathGraph_strongProd_completeGraph_two`.
  * Lines 405–420:
    `isMaximalNeighbor_of_isUniversal`,
    `isMaxMdim_of_two_universal`,
    `isMaxMdim_of_two_le_ncard_isUniversal`,
    `degree_le_card_sub_two_of_unique_isUniversal`,
    `nonempty_compl_closedNeighborSet_of_unique_isUniversal`,
    `edist_two_and_edgeEDist_one_of_notMem_closedNeighborSet`,
    `exists_edist_two_edgeEDist_one_of_unique_isUniversal`,
    `isMixedMetricGenerator_compl_singleton_of_unique_isUniversal`,
    `mixedMetricDim_eq_card_sub_one_of_existsUnique_isUniversal`,
    `mixedMetricDim_eq_card_sub_one_of_ncard_isUniversal_eq_one`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_19620

open SimpleGraph

/-! ### 1. Strong Products with Complete Graphs -/

section StrongProd

variable {V W : Type*}

/-- In the strong product `G ⊠ completeGraph W`, any two distinct vertices `(v, w₁)` and `(v, w₂)`
sharing the same first coordinate are maximal neighbors of each other. -/
theorem isMaximalNeighbor_strongProd_completeGraph (G : SimpleGraph V) (v : V) {w₁ w₂ : W}
    (hw : w₁ ≠ w₂) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (G ⊠ completeGraph W) (v, w₁) (v, w₂) := by
  refine ⟨strongProd_adj.mpr ⟨fun h ↦ hw (congrArg Prod.snd h), Or.inl rfl, Or.inr hw⟩, ?_⟩
  rintro ⟨u, w₃⟩ hadj hne
  rcases strongProd_adj.mp hadj with ⟨_, hvu, _⟩
  by_cases hw₂₃ : w₂ = w₃
  · exact strongProd_adj.mpr ⟨hne.symm, hvu, Or.inl hw₂₃⟩
  · exact strongProd_adj.mpr ⟨hne.symm, hvu, Or.inr hw₂₃⟩

/-- In `G ⊠ completeGraph (Fin 2)`, `(v, 1 - b)` is a maximal neighbor of `(v, b)` for every
vertex `v : V` and fiber coordinate `b : Fin 2`. -/
theorem isMaximalNeighbor_strongProd_completeGraph_two (G : SimpleGraph V) (v : V) (b : Fin 2) :
    PaperLib.SimpleGraph.IsMaximalNeighbor (G ⊠ completeGraph (Fin 2)) (v, b) (v, 1 - b) := by
  apply isMaximalNeighbor_strongProd_completeGraph
  fin_cases b <;> decide

/-- Every vertex of `G ⊠ completeGraph W` has a maximal neighbor whenever `W` is nontrivial. -/
theorem hasMaximalNeighbor_strongProd_completeGraph [Nontrivial W] (G : SimpleGraph V)
    (p : V × W) : PaperLib.SimpleGraph.HasMaximalNeighbor (G ⊠ completeGraph W) p := by
  obtain ⟨w, hw⟩ := exists_ne p.2
  exact ⟨(p.1, w), isMaximalNeighbor_strongProd_completeGraph G p.1 hw.symm⟩

/-- For any finite simple graph `G` and nontrivial finite vertex type `W`, the strong product
`G ⊠ completeGraph W` is a max-mdim graph. -/
theorem isMaxMdim_strongProd_completeGraph [Fintype V] [Fintype W] [Nontrivial W]
    (G : SimpleGraph V) : IsMaxMdim (G ⊠ completeGraph W) :=
  IsMaxMdim.of_forall_hasMaximalNeighbor (hasMaximalNeighbor_strongProd_completeGraph G)

/-- For any finite simple graph `G`, the strong product `G ⊠ completeGraph (Fin 2)` is a max-mdim
graph. -/
theorem isMaxMdim_strongProd_completeGraph_two [Fintype V] (G : SimpleGraph V) :
    IsMaxMdim (G ⊠ completeGraph (Fin 2)) :=
  isMaxMdim_strongProd_completeGraph G

/-- The `2`-vertex path graph `pathGraph 2` coincides with `completeGraph (Fin 2)`. -/
theorem pathGraph_two_eq_completeGraph : pathGraph 2 = completeGraph (Fin 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- For any finite simple graph `G`, the strong product `G ⊠ pathGraph 2` is a max-mdim graph. -/
theorem isMaxMdim_strongProd_pathGraph_two [Fintype V] (G : SimpleGraph V) :
    IsMaxMdim (G ⊠ pathGraph 2) := by
  rw [pathGraph_two_eq_completeGraph]
  exact isMaxMdim_strongProd_completeGraph_two G

end StrongProd

/-! ### 2. The Infinite Sharpness Family `pathGraph n ⊠ completeGraph (Fin 2)` -/

section SharpnessFamily

/-- The vertex type `Fin n × Fin 2` of `pathGraph n ⊠ completeGraph (Fin 2)` has cardinality
`2 * n`. -/
theorem card_pathGraph_strongProd_completeGraph_two (n : ℕ) :
    Fintype.card (Fin n × Fin 2) = 2 * n := by
  simp [Nat.mul_comm]

/-- For every `n ≥ 1`, `pathGraph n ⊠ completeGraph (Fin 2)` is connected. -/
theorem connected_pathGraph_strongProd_completeGraph_two {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n ⊠ completeGraph (Fin 2)).Connected := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact SimpleGraph.Connected.strongProd (connected_pathGraph_add_one k) connected_top

/-- For every `n : ℕ`, `pathGraph n ⊠ completeGraph (Fin 2)` is a max-mdim graph. -/
theorem isMaxMdim_pathGraph_strongProd_completeGraph_two (n : ℕ) :
    IsMaxMdim (pathGraph n ⊠ completeGraph (Fin 2)) :=
  isMaxMdim_strongProd_completeGraph_two (pathGraph n)

private lemma ncard_closedNeighborSet_completeGraph_two (b : Fin 2) :
    ((completeGraph (Fin 2)).closedNeighborSet b).ncard = 2 := by
  have hEq : (completeGraph (Fin 2)).closedNeighborSet b = Set.univ := by
    ext c
    simp only [mem_closedNeighborSet, top_adj, Set.mem_univ, iff_true]
    exact (eq_or_ne c b).imp_right Ne.symm
  rw [hEq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_closedNeighborSet_pathGraph_le (n : ℕ) (i : Fin n) :
    ((pathGraph n).closedNeighborSet i).ncard ≤ 3 := by
  have hsub : (pathGraph n).neighborSet i ⊆
      {j : Fin n | j.val + 1 = i.val} ∪ {j : Fin n | i.val + 1 = j.val} := by
    intro j hj
    rcases pathGraph_adj.mp ((mem_neighborSet (pathGraph n) i j).mp hj) with hij | hji
    · exact Or.inr hij
    · exact Or.inl hji
  have hs₁ : ({j : Fin n | j.val + 1 = i.val} : Set (Fin n)).Subsingleton := by
    intro a ha b hb
    exact Fin.ext (by simp only [Set.mem_ofPred_eq] at ha hb; omega)
  have hs₂ : ({j : Fin n | i.val + 1 = j.val} : Set (Fin n)).Subsingleton := by
    intro a ha b hb
    exact Fin.ext (by simp only [Set.mem_ofPred_eq] at ha hb; omega)
  have hle : ((pathGraph n).neighborSet i).ncard ≤ 2 := by
    calc
      ((pathGraph n).neighborSet i).ncard ≤
          ({j : Fin n | j.val + 1 = i.val} ∪ {j : Fin n | i.val + 1 = j.val}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({j : Fin n | j.val + 1 = i.val} : Set (Fin n)).ncard +
          ({j : Fin n | i.val + 1 = j.val} : Set (Fin n)).ncard :=
        Set.ncard_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add
        (Set.ncard_le_one_iff_subsingleton.mpr hs₁) (Set.ncard_le_one_iff_subsingleton.mpr hs₂)
  rw [← ncard_neighborSet_add_one_eq_ncard_closedNeighborSet]
  omega

private lemma degree_eq_ncard_neighborSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v = (G.neighborSet v).ncard := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

/-- For every `n ≥ 3`, the strong product `pathGraph n ⊠ completeGraph (Fin 2)` has maximum degree
`5`. -/
theorem maxDegree_pathGraph_strongProd_completeGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (pathGraph n ⊠ completeGraph (Fin 2)).maxDegree = 5 := by
  let P := pathGraph n ⊠ completeGraph (Fin 2)
  apply le_antisymm
  · apply P.maxDegree_le_of_forall_degree_le
    rintro ⟨i, b⟩
    rw [degree_eq_ncard_neighborSet, ncard_neighborSet_strongProd,
      ncard_closedNeighborSet_completeGraph_two]
    have hi := ncard_closedNeighborSet_pathGraph_le n i
    dsimp only
    omega
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    let S : Finset (Fin n) := {i₀, i₁, i₂}
    have hsub : (S : Set (Fin n)) ⊆ (pathGraph n).closedNeighborSet i₁ := by
      intro j hj
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [mem_closedNeighborSet]
      rcases hj with rfl | rfl | rfl
      · exact Or.inr (pathGraph_adj.mpr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (pathGraph_adj.mpr (Or.inl rfl))
    have hcard3 : S.card = 3 := by
      have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
      have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
      simp [S, h01, h02, h12]
    have h3 : 3 ≤ ((pathGraph n).closedNeighborSet i₁).ncard := by
      calc
        3 = (S : Set (Fin n)).ncard := by rw [Set.ncard_coe_finset, hcard3]
        _ ≤ ((pathGraph n).closedNeighborSet i₁).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdeg5 : 5 ≤ P.degree (i₁, 0) := by
      rw [degree_eq_ncard_neighborSet, ncard_neighborSet_strongProd,
        ncard_closedNeighborSet_completeGraph_two]
      dsimp only
      omega
    exact hdeg5.trans (P.degree_le_maxDegree (i₁, 0))

/-- For every `n ≥ 4`, `pathGraph n ⊠ completeGraph (Fin 2)` is a connected max-mdim graph of
order `2 * n ≥ 7` and maximum degree `5` (in particular, not a chemical graph). -/
theorem sharpness_pathGraph_strongProd_completeGraph_two {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n ⊠ completeGraph (Fin 2)).Connected ∧
      IsMaxMdim (pathGraph n ⊠ completeGraph (Fin 2)) ∧
      7 ≤ Fintype.card (Fin n × Fin 2) ∧
      (pathGraph n ⊠ completeGraph (Fin 2)).maxDegree = 5 := by
  refine ⟨connected_pathGraph_strongProd_completeGraph_two (by omega),
    isMaxMdim_pathGraph_strongProd_completeGraph_two n, ?_,
    maxDegree_pathGraph_strongProd_completeGraph_two (by omega)⟩
  rw [card_pathGraph_strongProd_completeGraph_two]
  omega

end SharpnessFamily

/-! ### 3. Graphs with Universal Vertices -/

section UniversalVertices

variable {V : Type*}

/-- On a finite simple graph `G`, a vertex `v` is universal (`G.IsUniversal v`) if and only if its
degree equals `Fintype.card V - 1`. -/
theorem isUniversal_iff_degree_eq_card_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.IsUniversal v ↔ G.degree v = Fintype.card V - 1 := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne', Finset.mem_univ w⟩
  have herase : (Finset.univ.erase v).card = Fintype.card V - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ v)
  rw [← neighborSet_eq_compl_singleton, ← card_neighborFinset_eq_degree, ← herase]
  refine ⟨fun hEq ↦ congrArg Finset.card ?_, fun hcard ↦ ?_⟩
  · ext w
    simp [← mem_neighborSet, hEq]
  · have hfin := Finset.eq_of_subset_of_card_le hsub hcard.ge
    ext w
    simp [← mem_neighborFinset, hfin]

/-- Every universal vertex `x` is a maximal neighbor of every vertex `u ≠ x`. -/
theorem isMaximalNeighbor_of_isUniversal {G : SimpleGraph V} {x u : V} (hx : G.IsUniversal x)
    (hux : u ≠ x) : PaperLib.SimpleGraph.IsMaximalNeighbor G u x :=
  ⟨(hx hux.symm).symm, fun _ _ hzx ↦ hx hzx.symm⟩

/-- Every vertex `u ≠ x` has a maximal neighbor whenever `x` is a universal vertex of `G`. -/
theorem hasMaximalNeighbor_of_isUniversal_of_ne {G : SimpleGraph V} {x u : V}
    (hx : G.IsUniversal x) (hux : u ≠ x) : PaperLib.SimpleGraph.HasMaximalNeighbor G u :=
  ⟨x, isMaximalNeighbor_of_isUniversal hx hux⟩

/-- Every finite simple graph possessing at least two distinct universal vertices is a max-mdim
graph. -/
theorem isMaxMdim_of_two_universal [Fintype V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (hx : G.IsUniversal x) (hy : G.IsUniversal y) : IsMaxMdim G := by
  apply IsMaxMdim.of_forall_hasMaximalNeighbor
  intro u
  by_cases hux : u = x
  · subst hux
    exact hasMaximalNeighbor_of_isUniversal_of_ne hy hxy
  · exact hasMaximalNeighbor_of_isUniversal_of_ne hx hux

/-- Set-cardinality form: if `{v : V | G.IsUniversal v}` has cardinality at least `2`, then `G` is
a max-mdim graph. -/
theorem isMaxMdim_of_two_le_ncard_isUniversal [Fintype V] {G : SimpleGraph V}
    (h : 2 ≤ {v : V | G.IsUniversal v}.ncard) : IsMaxMdim G := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h
  exact isMaxMdim_of_two_universal hxy hx hy

/-- Deleting a set of edges `s` from `completeGraph V` leaves a vertex `x` universal whenever no
edge in `s` is incident to `x`. -/
theorem isUniversal_completeGraph_deleteEdges_of_forall_notMem {s : Set (Sym2 V)} {x : V}
    (hx : ∀ e ∈ s, x ∉ e) : ((completeGraph V).deleteEdges s).IsUniversal x := by
  intro w hxw
  rw [deleteEdges_adj]
  exact ⟨hxw, fun hmem ↦ hx s(x, w) hmem (Sym2.mem_mk_left x w)⟩

/-- For any subgraph `M` of `completeGraph V` (in particular, any matching), a vertex `v` is
universal in `(completeGraph V).deleteEdges M.edgeSet` if and only if `v ∉ M.support`. -/
theorem isUniversal_completeGraph_deleteEdges_subgraph_iff (M : (completeGraph V).Subgraph)
    (v : V) : ((completeGraph V).deleteEdges M.edgeSet).IsUniversal v ↔ v ∉ M.support := by
  refine ⟨fun huniv hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨w, hvw⟩ := M.mem_support.mp hv
    have hne : v ≠ w := M.adj_sub hvw
    exact (deleteEdges_adj.mp (huniv hne)).2 (M.mem_edgeSet.mpr hvw)
  · apply isUniversal_completeGraph_deleteEdges_of_forall_notMem
    intro e he hve
    induction e using Sym2.ind with
    | _ a b =>
      have hab : M.Adj a b := M.mem_edgeSet.mp he
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hv (M.mem_support.mpr ⟨b, hab⟩)
      · exact hv (M.mem_support.mpr ⟨a, hab.symm⟩)

/-- Deleting any set of edges (such as a matching) from `completeGraph V` while leaving two
distinct vertices `x ≠ y` untouched yields a max-mdim graph. -/
theorem isMaxMdim_completeGraph_deleteEdges [Fintype V] {s : Set (Sym2 V)} {x y : V}
    (hxy : x ≠ y) (hx : ∀ e ∈ s, x ∉ e) (hy : ∀ e ∈ s, y ∉ e) :
    IsMaxMdim ((completeGraph V).deleteEdges s) :=
  isMaxMdim_of_two_universal hxy
    (isUniversal_completeGraph_deleteEdges_of_forall_notMem hx)
    (isUniversal_completeGraph_deleteEdges_of_forall_notMem hy)

/-- Deleting the edges of any subgraph `M` (in particular, any matching) from `completeGraph V`
yields a max-mdim graph whenever at least two vertices lie outside `M.support`. -/
theorem isMaxMdim_completeGraph_deleteEdges_subgraph [Fintype V] (M : (completeGraph V).Subgraph)
    (h : 2 ≤ (Set.univ \ M.support).ncard) :
    IsMaxMdim ((completeGraph V).deleteEdges M.edgeSet) := by
  have hEq : {v : V | ((completeGraph V).deleteEdges M.edgeSet).IsUniversal v} =
      Set.univ \ M.support := by
    ext v
    simp [isUniversal_completeGraph_deleteEdges_subgraph_iff]
  exact isMaxMdim_of_two_le_ncard_isUniversal (hEq ▸ h)

/-- If `x` is the unique universal vertex of a finite graph `G`, every vertex `a ≠ x` has degree
at most `Fintype.card V - 2`. -/
theorem degree_le_card_sub_two_of_unique_isUniversal [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x a : V} (huniq : ∀ y : V, G.IsUniversal y → y = x) (hax : a ≠ x) :
    G.degree a ≤ Fintype.card V - 2 := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, x, hax⟩
  have hlt := G.degree_lt_card_verts a
  have hne : G.degree a ≠ Fintype.card V - 1 := fun hEq ↦
    hax (huniq a ((isUniversal_iff_degree_eq_card_sub_one G a).mpr hEq))
  omega

/-- If `x` is the unique universal vertex of `G`, then for every vertex `a ≠ x`, the complement
`Set.univ \ G.closedNeighborSet a` of the closed neighborhood of `a` is nonempty. -/
theorem nonempty_compl_closedNeighborSet_of_unique_isUniversal {G : SimpleGraph V} {x a : V}
    (huniq : ∀ y : V, G.IsUniversal y → y = x) (hax : a ≠ x) :
    (Set.univ \ G.closedNeighborSet a).Nonempty := by
  have hna : ¬ G.IsUniversal a := fun ha ↦ hax (huniq a ha)
  by_contra hnot
  apply hna
  intro v hav
  by_contra hnadj
  exact hnot ⟨v, Set.mem_univ v, fun hmem ↦
    ((G.mem_closedNeighborSet a v).mp hmem).elim hav.symm hnadj⟩

/-- If `x` is a universal vertex of `G` and `a ≠ x`, then every vertex
`v ∉ G.closedNeighborSet a` satisfies `v ≠ x`, `G.edist v a = 2`, and
`G.edgeEDist v s(a, x) = 1`. -/
theorem edist_two_and_edgeEDist_one_of_notMem_closedNeighborSet {G : SimpleGraph V} {x a v : V}
    (hx : G.IsUniversal x) (hax : a ≠ x) (hv : v ∉ G.closedNeighborSet a) :
    v ≠ x ∧ G.edist v a = 2 ∧ G.edgeEDist v s(a, x) = 1 := by
  have hva : v ≠ a := fun h ↦ hv ((G.mem_closedNeighborSet a v).mpr (Or.inl h))
  have hnadj : ¬ G.Adj a v := fun h ↦ hv ((G.mem_closedNeighborSet a v).mpr (Or.inr h))
  have hxa : G.Adj x a := hx hax.symm
  have hvx : v ≠ x := fun h ↦ hnadj (h ▸ hxa.symm)
  have hvx_adj : G.Adj v x := (hx hvx.symm).symm
  have hvx_edist : G.edist v x = 1 := edist_eq_one_iff_adj.mpr hvx_adj
  have hva_le : G.edist v a ≤ 2 := G.edist_le (Walk.cons hvx_adj (Walk.cons hxa .nil))
  have hva_ge : 1 ≤ G.edist v a := Order.one_le_iff_pos.mpr (edist_pos_of_ne hva)
  have hva_ne1 : G.edist v a ≠ 1 := mt edist_eq_one_iff_adj.mp fun h ↦ hnadj h.symm
  have hva_eq2 : G.edist v a = 2 := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hva_le)
    rw [← hk] at hva_le hva_ge hva_ne1 ⊢
    norm_cast at hva_le hva_ge hva_ne1 ⊢
    omega
  exact ⟨hvx, hva_eq2, by rw [edgeEDist_mk, hva_eq2, hvx_edist]; rfl⟩

/-- If `x` is the unique universal vertex of `G`, then for every `a ≠ x` there exists a vertex
`v ∉ G.closedNeighborSet a` (in particular `v ≠ x`) at distance `2` from `a` and distance `1` from
the edge `s(a, x)`. -/
theorem exists_edist_two_edgeEDist_one_of_unique_isUniversal {G : SimpleGraph V} {x a : V}
    (hx : G.IsUniversal x) (huniq : ∀ y : V, G.IsUniversal y → y = x) (hax : a ≠ x) :
    ∃ v : V, v ≠ x ∧ v ≠ a ∧ ¬ G.Adj a v ∧ G.edist v a = 2 ∧ G.edgeEDist v s(a, x) = 1 := by
  obtain ⟨v, _, hv⟩ := nonempty_compl_closedNeighborSet_of_unique_isUniversal huniq hax
  obtain ⟨hvx, hva2, hvax1⟩ := edist_two_and_edgeEDist_one_of_notMem_closedNeighborSet hx hax hv
  exact ⟨v, hvx, fun h ↦ hv (by simp [h]), fun h ↦ hv (by simp [h]), hva2, hvax1⟩

private lemma sep_vertex_edge_compl_of_unique_isUniversal {G : SimpleGraph V} {x : V}
    (hx : G.IsUniversal x) (huniq : ∀ y : V, G.IsUniversal y → y = x) (a : V) (e : G.edgeSet) :
    ∃ u ∈ ({x}ᶜ : Set V), G.elemEDist u (.inl a) ≠ G.elemEDist u (.inr e) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ p q =>
    have hpq : G.Adj p q := hs
    by_cases hae : a ∈ s(p, q)
    · obtain ⟨b, hab, heq⟩ : ∃ b : V, G.Adj a b ∧ s(p, q) = s(a, b) :=
        (Sym2.mem_iff.mp hae).elim (fun h ↦ ⟨q, h ▸ hpq, h ▸ rfl⟩)
          (fun h ↦ ⟨p, h ▸ hpq.symm, h ▸ Sym2.eq_swap⟩)
      by_cases hbx : b = x
      · subst hbx
        obtain ⟨v, hvx, _, _, hva2, hvax1⟩ :=
          exists_edist_two_edgeEDist_one_of_unique_isUniversal hx huniq hab.ne
        exact ⟨v, hvx, by simp [heq, hva2, hvax1]⟩
      · exact ⟨b, hbx, by simp [heq, (edist_pos_of_ne hab.ne').ne']⟩
    · by_cases hax : a = x
      · subst hax
        have hpx : p ≠ a := fun h ↦ hae (by simp [h])
        exact ⟨p, hpx, by simp [(edist_pos_of_ne hpx).ne']⟩
      · exact ⟨a, hax, fun h ↦ hae ((G.edgeEDist_eq_zero_iff).mp (by simpa using h.symm))⟩

private lemma exists_ne_mem_xor_of_ne_edgeSet {G : SimpleGraph V} (x : V) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) :
    ∃ u : V, u ≠ x ∧ ((u ∈ e₁.1 ∧ u ∉ e₂.1) ∨ (u ∈ e₂.1 ∧ u ∉ e₁.1)) := by
  by_contra hnot
  have hiff : ∀ u : V, u ≠ x → (u ∈ e₁.1 ↔ u ∈ e₂.1) := fun u hux ↦
    ⟨fun h1 ↦ by_contra fun h2 ↦ hnot ⟨u, hux, Or.inl ⟨h1, h2⟩⟩,
      fun h2 ↦ by_contra fun h1 ↦ hnot ⟨u, hux, Or.inr ⟨h2, h1⟩⟩⟩
  have hthree : ∀ {s₁ s₂ : Sym2 V}, s₁ ∈ G.edgeSet → s₂ ∈ G.edgeSet →
      x ∈ s₁ → x ∉ s₂ → (∀ u, u ≠ x → (u ∈ s₁ ↔ u ∈ s₂)) → False := by
    intro s₁ s₂ _ hs₂ hx₁ hx₂ hsame
    induction s₁ using Sym2.ind with | _ a b => induction s₂ using Sym2.ind with | _ c d =>
      have hcd : c ≠ d := hs₂.ne
      have hcx : c ≠ x := fun h ↦ hx₂ (by simp [h])
      have hdx : d ≠ x := fun h ↦ hx₂ (by simp [h])
      rcases Sym2.mem_iff.mp ((hsame c hcx).mpr (by simp)) with rfl | rfl <;>
        rcases Sym2.mem_iff.mp ((hsame d hdx).mpr (by simp)) with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
      all_goals first | exact hcd rfl | exact hcx rfl | exact hdx rfl
  refine hne (Subtype.ext (Sym2.ext fun u ↦ ?_))
  by_cases hux : u = x
  · subst hux
    exact ⟨fun hx₁ ↦ by_contra fun hx₂ ↦ hthree e₁.2 e₂.2 hx₁ hx₂ hiff,
      fun hx₂ ↦ by_contra fun hx₁ ↦ hthree e₂.2 e₁.2 hx₂ hx₁ fun w hw ↦ (hiff w hw).symm⟩
  · exact hiff u hux

/-- If `x` is the unique universal vertex of `G`, then `({x}ᶜ : Set V)` is a mixed metric
generator of `G`. -/
theorem isMixedMetricGenerator_compl_singleton_of_unique_isUniversal {G : SimpleGraph V} {x : V}
    (hx : G.IsUniversal x) (huniq : ∀ y : V, G.IsUniversal y → y = x) :
    G.IsMixedMetricGenerator ({x}ᶜ : Set V) := by
  rw [isMixedMetricGenerator_def]
  rintro (a | e₁) (b | e₂) hxy
  · have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
    by_cases hax : a = x
    · subst hax
      exact ⟨b, hab.symm, by simp [(edist_pos_of_ne hab.symm).ne']⟩
    · exact ⟨a, hax, by simp [(edist_pos_of_ne hab).ne]⟩
  · exact sep_vertex_edge_compl_of_unique_isUniversal hx huniq a e₂
  · obtain ⟨u, hu, hdiff⟩ := sep_vertex_edge_compl_of_unique_isUniversal hx huniq b e₁
    exact ⟨u, hu, hdiff.symm⟩
  · obtain ⟨u, hux, (⟨hu₁, hu₂⟩ | ⟨hu₂, hu₁⟩)⟩ :=
      exists_ne_mem_xor_of_ne_edgeSet x fun h ↦ hxy (congrArg Sum.inr h)
    · exact ⟨u, hux, fun h ↦ hu₂ ((G.edgeEDist_eq_zero_iff).mp
        (by simpa [(G.edgeEDist_eq_zero_iff).mpr hu₁] using h.symm))⟩
    · exact ⟨u, hux, fun h ↦ hu₁ ((G.edgeEDist_eq_zero_iff).mp
        (by simpa [(G.edgeEDist_eq_zero_iff).mpr hu₂] using h))⟩

/-- If `x` is the unique universal vertex of `G`, then `x` has no maximal neighbor in `G`. -/
theorem not_hasMaximalNeighbor_of_unique_isUniversal {G : SimpleGraph V} {x : V}
    (hx : G.IsUniversal x) (huniq : ∀ y : V, G.IsUniversal y → y = x) :
    ¬ PaperLib.SimpleGraph.HasMaximalNeighbor G x := by
  rintro ⟨y, hy⟩
  have hy_univ : G.IsUniversal y := by
    intro w hyw
    by_cases hwx : w = x
    · exact hwx ▸ hy.adj.symm
    · exact hy.adj_of_adj_ne (hx (Ne.symm hwx)) hyw.symm
  exact hy.ne (huniq y hy_univ).symm

/-- If a finite simple graph `G` has a unique universal vertex, then its mixed metric dimension
equals `Fintype.card V - 1`. -/
theorem mixedMetricDim_eq_card_sub_one_of_existsUnique_isUniversal [Fintype V]
    {G : SimpleGraph V} (h : ∃! x : V, G.IsUniversal x) :
    G.mixedMetricDim = Fintype.card V - 1 := by
  classical
  obtain ⟨x, hx, huniq⟩ := h
  apply le_antisymm
  · have hcoe : ((Finset.univ.erase x : Finset V) : Set V) = ({x}ᶜ : Set V) := by
      ext u
      simp
    have hgen : G.IsMixedMetricGenerator ((Finset.univ.erase x : Finset V) : Set V) :=
      hcoe ▸ isMixedMetricGenerator_compl_singleton_of_unique_isUniversal hx huniq
    simpa [Finset.card_erase_of_mem (Finset.mem_univ x)] using
      mixedMetricDim_le_of_isMixedMetricGenerator hgen
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
    have hsub : Finset.univ.erase x ⊆ S := fun u hu ↦
      mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor hS
        (hasMaximalNeighbor_of_isUniversal_of_ne hx (Finset.ne_of_mem_erase hu))
    simpa [hcard, Finset.card_erase_of_mem (Finset.mem_univ x)] using Finset.card_le_card hsub

/-- Set-cardinality form: if `{v : V | G.IsUniversal v}` has cardinality `1`, then
`G.mixedMetricDim = Fintype.card V - 1`. -/
theorem mixedMetricDim_eq_card_sub_one_of_ncard_isUniversal_eq_one [Fintype V]
    {G : SimpleGraph V} (h : {v : V | G.IsUniversal v}.ncard = 1) :
    G.mixedMetricDim = Fintype.card V - 1 := by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h
  apply mixedMetricDim_eq_card_sub_one_of_existsUnique_isUniversal
  refine ⟨x, ?_, fun y hy ↦ ?_⟩
  · have hmem : x ∈ ({x} : Set V) := Set.mem_singleton x
    rwa [← hx] at hmem
  · have hmem : y ∈ {v : V | G.IsUniversal v} := hy
    rwa [hx, Set.mem_singleton_iff] at hmem

end UniversalVertices

end Papers.arxiv_2305_19620
