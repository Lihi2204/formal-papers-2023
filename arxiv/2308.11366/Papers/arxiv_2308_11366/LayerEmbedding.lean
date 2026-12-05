module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, "A class of graphs of zero
   Turán density in a hypercube", arXiv:2308.11366 (v1), https://arxiv.org/abs/2308.11366v1 (DOI:
   https://doi.org/10.1017/s0963548324000063; Combinatorics, Probability and Computing, 2024).
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypercubeTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.PartiteRepresentation
public import PaperLib.Combinatorics.Hypergraph.Uniform

import Papers.arxiv_2308_11366.BinomialBounds

/-!
# Upset Hypergraphs, Dual-Orientation Layer Embeddings, and Conlon's Theorem

This module formalizes upset subcubes $\mathrm{Up}(x)$, full-vertex uniform hypergraphs in
upset edge layers $U_{x,k}$, the $k$-star double-counting identity, Erdős-type partite layer
embeddings in both orientations, and Conlon's zero-Turán-density theorem from Maria Axenovich,
*"A class of graphs of zero Turán density in a hypercube"* (`arXiv:2308.11366v1`):

1. **Upset subcubes, $U_{x,k}$, full vertices, and $k$-star double counting**: `cubeUpSet`,
   `upSetLayerGraph`, `fullVertexHypergraph`, equivalence between full-degree vertices of
   $U_{x,k}$ and hyperedges of `fullVertexHypergraph`, and `sum_card_fullVertexHypergraph_edges`.
2. **Partite layer embedding via Erdős's 1964 hypergraph Turán theorem**: subgraph copy
   extraction `exists_copy_of_embeds_fullVertexHypergraph` and central-band dual-orientation
   embedding `exists_copy_cubeEdgeLayer_band_of_partiteRep` via $(k + 1)$-lifting and
   complement duality.
3. **Central-layer bipartite embeddings and Conlon's theorem**: connected bipartite layer
   embeddings `exists_copy_cubeEdgeLayer_band`, `exists_copies_in_central_cubeEdgeLayer`, and
   `exists_copies_in_central_cubeEdgeLayer_edgeFinset`, central-layer edge pigeonhole
   `exists_dense_central_cubeEdgeLayer`,
   `hasZeroHypercubeTuranDensity_of_central_cubeEdgeLayer`, and Conlon's theorem
   `hasZeroHypercubeTuranDensity_of_hasPartiteRep`.

## Main declarations

- `Papers.arxiv_2308_11366.cubeUpSet`, `Papers.arxiv_2308_11366.upSetLayerGraph`,
  `Papers.arxiv_2308_11366.fullVertexHypergraph`,
  `Papers.arxiv_2308_11366.natCard_neighborSet_upSetLayerGraph_eq_iff`,
  `Papers.arxiv_2308_11366.sdiffToCompl_mem_fullVertexHypergraph_edges_iff`,
  `Papers.arxiv_2308_11366.sum_card_fullVertexHypergraph_edges`.
- `Papers.arxiv_2308_11366.exists_copy_of_embeds_fullVertexHypergraph`,
  `Papers.arxiv_2308_11366.exists_copy_cubeEdgeLayer_band_of_partiteRep`.
- `Papers.arxiv_2308_11366.exists_copy_cubeEdgeLayer_band`,
  `Papers.arxiv_2308_11366.exists_copies_in_central_cubeEdgeLayer`,
  `Papers.arxiv_2308_11366.exists_copies_in_central_cubeEdgeLayer_edgeFinset`,
  `Papers.arxiv_2308_11366.exists_dense_central_cubeEdgeLayer`,
  `Papers.arxiv_2308_11366.hasZeroHypercubeTuranDensity_of_central_cubeEdgeLayer`,
  `Papers.arxiv_2308_11366.hasZeroHypercubeTuranDensity_of_hasPartiteRep`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11366v1`):
- Section 1, lines 120–121 (Conlon's theorem via Erdős 1964):
  `hasZeroHypercubeTuranDensity_of_hasPartiteRep`.
- Section 2, , lines 238–263 ($\mathrm{Up}(x)$, $U_{x,k}$, full vertices,
  $k$-star averaging, Erdős's hypergraph Turán bound, and reflection $j' = n + 1 - j$):
  `cubeUpSet`, `upSetLayerGraph`, `fullVertexHypergraph`, `sum_card_fullVertexHypergraph_edges`,
  `exists_copy_of_embeds_fullVertexHypergraph`, `exists_copy_cubeEdgeLayer_band_of_partiteRep`,
  `exists_copy_cubeEdgeLayer_band`, `exists_copies_in_central_cubeEdgeLayer`,
  `exists_copies_in_central_cubeEdgeLayer_edgeFinset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11366

open Finset SimpleGraph

/-! ### 1. Upset Subcubes, $U_{x,k}$, Full Vertices, and $k$-Star Double Counting -/

/-- The upset $\mathrm{Up}(x) = \{y \subseteq [n] : x \subseteq y\}$ of `x` in `Q_n`. -/
def cubeUpSet (n : ℕ) (x : Finset (Fin n)) : Finset (Finset (Fin n)) := univ.filter (x ⊆ ·)

theorem cubeUpSet_def (n : ℕ) (x : Finset (Fin n)) : cubeUpSet n x = univ.filter (x ⊆ ·) := rfl

@[simp] theorem mem_cubeUpSet_iff {n : ℕ} {x y : Finset (Fin n)} :
    y ∈ cubeUpSet n x ↔ x ⊆ y := by simp [cubeUpSet_def]

/-- Exact cardinality `2 ^ (n - #x)` of the upset `cubeUpSet n x`. -/
theorem card_cubeUpSet (n : ℕ) (x : Finset (Fin n)) : #(cubeUpSet n x) = 2 ^ (n - #x) := by
  have hbij : #(xᶜ.powerset) = #(cubeUpSet n x) := by
    refine card_bij (fun s _ ↦ x ∪ s) (fun _ _ ↦ mem_cubeUpSet_iff.mpr subset_union_left) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      have hd₁ : Disjoint x s₁ := disjoint_compl_right.mono_right (mem_powerset.mp hs₁)
      have hd₂ : Disjoint x s₂ := disjoint_compl_right.mono_right (mem_powerset.mp hs₂)
      simpa only [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] using
        congr_arg (· \ x) heq
    · intro y hy; rw [mem_cubeUpSet_iff] at hy
      exact ⟨y \ x, mem_powerset.mpr fun _ hi ↦ mem_compl.mpr (mem_sdiff.mp hi).2,
        union_sdiff_of_subset hy⟩
  rw [← hbij, card_powerset, Finset.card_compl, Fintype.card_fin]

/-- The subgraph $U_{x,k}$ formed by intersecting `G` with the `k`-th edge layer of the subcube
induced by `cubeUpSet n x`. -/
def upSetLayerGraph {n : ℕ} (G : SimpleGraph (Finset (Fin n))) (x : Finset (Fin n))
    (k : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj A B := G.Adj A B ∧ (cubeEdgeLayer n (#x + k)).Adj A B ∧ x ⊆ A ∧ x ⊆ B
  symm := ⟨fun _ _ ⟨hg, hl, ha, hb⟩ ↦ ⟨hg.symm, hl.symm, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨hg, _⟩ ↦ hg.ne rfl⟩

theorem upSetLayerGraph_def {n : ℕ} (G : SimpleGraph (Finset (Fin n))) (x : Finset (Fin n))
    (k : ℕ) : upSetLayerGraph G x k =
      { Adj := fun A B ↦ G.Adj A B ∧ (cubeEdgeLayer n (#x + k)).Adj A B ∧ x ⊆ A ∧ x ⊆ B
        symm := ⟨fun _ _ ⟨hg, hl, ha, hb⟩ ↦ ⟨hg.symm, hl.symm, hb, ha⟩⟩
        loopless := ⟨fun _ ⟨hg, _⟩ ↦ hg.ne rfl⟩ } := rfl

@[simp] theorem upSetLayerGraph_adj {n : ℕ} {G : SimpleGraph (Finset (Fin n))}
    {x : Finset (Fin n)} {k : ℕ} {A B : Finset (Fin n)} :
    (upSetLayerGraph G x k).Adj A B ↔
      G.Adj A B ∧ (cubeEdgeLayer n (#x + k)).Adj A B ∧ x ⊆ A ∧ x ⊆ B := Iff.rfl

theorem upSetLayerGraph_le_left {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    (x : Finset (Fin n)) (k : ℕ) : upSetLayerGraph G x k ≤ G := fun _ _ h ↦ h.1

theorem upSetLayerGraph_le_cubeEdgeLayer {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    (x : Finset (Fin n)) (k j : ℕ) (hj : #x + k = j) :
    upSetLayerGraph G x k ≤ cubeEdgeLayer n j := hj ▸ fun _ _ h ↦ h.2.1

private lemma upSetLayerGraph_adj_top_iff {n : ℕ} {G : SimpleGraph (Finset (Fin n))}
    {x y z : Finset (Fin n)} {k : ℕ} (hxy : x ⊆ y) (hy : #y = #x + k) :
    (upSetLayerGraph G x k).Adj y z ↔ ∃ i ∈ y \ x, z = y.erase i ∧ G.Adj y (y.erase i) := by
  rw [upSetLayerGraph_adj]; constructor
  · rintro ⟨hg, hl, _, hxz⟩
    rcases cubeEdgeLayer_adj_iff_subset.mp hl with ⟨_, hy1, _⟩ | ⟨hzy, hz1, _⟩
    · omega
    · have hsdiff : #(y \ z) = 1 := by have h := card_sdiff_add_card_eq_card hzy; omega
      obtain ⟨i, hi⟩ := card_eq_one.mp hsdiff
      obtain ⟨hiy, hiz⟩ := mem_sdiff.mp (hi ▸ mem_singleton_self i)
      have hz_eq : z = y.erase i := eq_of_subset_of_card_le (subset_erase.mpr ⟨hzy, hiz⟩)
        (by rw [card_erase_of_mem hiy]; omega)
      exact ⟨i, mem_sdiff.mpr ⟨hiy, fun hx ↦ hiz (hxz hx)⟩, hz_eq, hz_eq ▸ hg⟩
  · rintro ⟨i, hi, rfl, hg⟩
    obtain ⟨hiy, hix⟩ := mem_sdiff.mp hi
    exact ⟨hg, cubeEdgeLayer_adj_iff_subset.mpr
      (Or.inr ⟨erase_subset i y, (card_erase_add_one hiy).trans hy, hy⟩), hxy,
      subset_erase.mpr ⟨hxy, hix⟩⟩

private lemma natCard_neighborSet_upSetLayerGraph {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    (x y : Finset (Fin n)) (k : ℕ) (hxy : x ⊆ y) (hy : #y = #x + k) :
    Nat.card ((upSetLayerGraph G x k).neighborSet y) =
      (by classical exact #((y \ x).filter fun i ↦ G.Adj y (y.erase i))) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  refine (card_bij (fun i _ ↦ y.erase i) ?_ ?_ ?_).symm
  · intro i hi; rcases mem_filter.mp hi with ⟨hiyx, hg⟩
    rw [Set.mem_toFinset, mem_neighborSet, upSetLayerGraph_adj_top_iff hxy hy]
    exact ⟨i, hiyx, rfl, hg⟩
  · intro i₁ hi₁ i₂ _ heq; by_contra hne
    exact notMem_erase i₁ y
      (heq ▸ mem_erase.mpr ⟨hne, (mem_sdiff.mp (mem_filter.mp hi₁).1).1⟩)
  · intro z hz; rw [Set.mem_toFinset, mem_neighborSet, upSetLayerGraph_adj_top_iff hxy hy] at hz
    rcases hz with ⟨i, hiyx, rfl, hg⟩; exact ⟨i, mem_filter.mpr ⟨hiyx, hg⟩, rfl⟩

/-- Every vertex `y` in the `k`-th vertex layer of `cubeUpSet n x` has degree at most `k` in
`upSetLayerGraph G x k`. -/
theorem natCard_neighborSet_upSetLayerGraph_le {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    {x y : Finset (Fin n)} {k : ℕ} (hxy : x ⊆ y) (hy : #y = #x + k) :
    Nat.card ((upSetLayerGraph G x k).neighborSet y) ≤ k := by
  classical
  rw [natCard_neighborSet_upSetLayerGraph G x y k hxy hy]
  exact (card_filter_le _ _).trans_eq (by have h := card_sdiff_add_card_eq_card hxy; omega)

/-- A vertex `y` in the `k`-th vertex layer of `cubeUpSet n x` has full degree `k` in
`upSetLayerGraph G x k` iff all `k` downward edges `y.erase i` (`i ∈ y \ x`) lie in `G`. -/
theorem natCard_neighborSet_upSetLayerGraph_eq_iff {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    {x y : Finset (Fin n)} {k : ℕ} (hxy : x ⊆ y) (hy : #y = #x + k) :
    Nat.card ((upSetLayerGraph G x k).neighborSet y) = k ↔
      ∀ i ∈ y \ x, G.Adj y (y.erase i) := by
  classical
  rw [natCard_neighborSet_upSetLayerGraph G x y k hxy hy]
  have hsdiff : #(y \ x) = k := by have h := card_sdiff_add_card_eq_card hxy; omega
  rw [← hsdiff, card_filter_eq_iff]

/-- Pullback of `y \ x` to the complement subtype `{i : Fin n // i ∉ x}`. -/
def sdiffToCompl {n : ℕ} (x y : Finset (Fin n)) : Finset {i : Fin n // i ∉ x} :=
  univ.filter fun a ↦ a.1 ∈ y

@[simp] theorem mem_sdiffToCompl_iff {n : ℕ} {x y : Finset (Fin n)} {a : {i : Fin n // i ∉ x}} :
    a ∈ sdiffToCompl x y ↔ a.1 ∈ y := by simp [sdiffToCompl]

@[simp] theorem map_subtype_sdiffToCompl {n : ℕ} (x y : Finset (Fin n)) :
    (sdiffToCompl x y).map (Function.Embedding.subtype (· ∉ x)) = y \ x := by
  ext i; simp only [mem_map, Function.Embedding.coe_subtype, mem_sdiffToCompl_iff, mem_sdiff]
  exact ⟨fun ⟨a, hay, hai⟩ ↦ ⟨hai ▸ hay, hai ▸ a.2⟩, fun ⟨hiy, hix⟩ ↦ ⟨⟨i, hix⟩, hiy, rfl⟩⟩

@[simp] theorem card_sdiffToCompl {n : ℕ} (x y : Finset (Fin n)) :
    #(sdiffToCompl x y) = #(y \ x) := by rw [← map_subtype_sdiffToCompl x y, card_map]

/-- The full-vertex `k`-uniform hypergraph on `{i : Fin n // i ∉ x}` whose hyperedges are the
`k`-subsets `e` such that `x ∪ e` is adjacent in `G` to `(x ∪ e).erase a` for every `a ∈ e`. -/
noncomputable def fullVertexHypergraph {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    (x : Finset (Fin n)) (k : ℕ) : TauCeti.UniformHypergraph k {i : Fin n // i ∉ x} := by
  classical
  exact
    { edges := (univ.powersetCard k).filter fun e ↦
        ∀ a ∈ e, G.Adj (x ∪ e.map (Function.Embedding.subtype (· ∉ x)))
          ((x ∪ e.map (Function.Embedding.subtype (· ∉ x))).erase a.1)
      edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 }

theorem fullVertexHypergraph_edges_def {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    (x : Finset (Fin n)) (k : ℕ) :
    (fullVertexHypergraph G x k).edges =
      (by
        classical
        exact (univ.powersetCard k).filter fun e ↦
          ∀ a ∈ e, G.Adj (x ∪ e.map (Function.Embedding.subtype (· ∉ x)))
            ((x ∪ e.map (Function.Embedding.subtype (· ∉ x))).erase a.1)) := rfl

@[simp] theorem mem_fullVertexHypergraph_edges_iff {n : ℕ} {G : SimpleGraph (Finset (Fin n))}
    {x : Finset (Fin n)} {k : ℕ} {e : Finset {i : Fin n // i ∉ x}} :
    e ∈ (fullVertexHypergraph G x k).edges ↔
      #e = k ∧ ∀ a ∈ e, G.Adj (x ∪ e.map (Function.Embedding.subtype (· ∉ x)))
        ((x ∪ e.map (Function.Embedding.subtype (· ∉ x))).erase a.1) := by
  classical
  simp [fullVertexHypergraph_edges_def]

/-- Graph-to-hypergraph full-vertex correspondence: for `x ∈ V_{j - k}` (`k ≤ j`) and
`y ∈ Up(x) ∩ V_j`, `sdiffToCompl x y` is a hyperedge of `fullVertexHypergraph G x k` iff `y` has
full degree `k` in `upSetLayerGraph G x k`. -/
theorem sdiffToCompl_mem_fullVertexHypergraph_edges_iff {n j k : ℕ} (hkj : k ≤ j)
    {G : SimpleGraph (Finset (Fin n))} {x y : Finset (Fin n)}
    (hx : x ∈ cubeVertexLayer n (j - k)) (hxy : y ∈ cubeUpSet n x)
    (hy : y ∈ cubeVertexLayer n j) :
    sdiffToCompl x y ∈ (fullVertexHypergraph G x k).edges ↔
      Nat.card ((upSetLayerGraph G x k).neighborSet y) = k := by
  rw [mem_cubeVertexLayer_iff] at hx hy; rw [mem_cubeUpSet_iff] at hxy
  rw [natCard_neighborSet_upSetLayerGraph_eq_iff G hxy (by omega),
    mem_fullVertexHypergraph_edges_iff, map_subtype_sdiffToCompl, union_sdiff_of_subset hxy,
    card_sdiffToCompl]
  have hsdiff : #(y \ x) = k := by have h := card_sdiff_add_card_eq_card hxy; omega
  refine ⟨fun ⟨_, h⟩ i hi ↦
      h ⟨i, (mem_sdiff.mp hi).2⟩ (mem_sdiffToCompl_iff.mpr (mem_sdiff.mp hi).1),
    fun h ↦ ⟨hsdiff, fun a ha ↦ h a.1 (mem_sdiff.mpr ⟨mem_sdiffToCompl_iff.mp ha, a.2⟩)⟩⟩

/-- `Nat.card G.edgeSet` agrees with `#G.edgeFinset` whenever `G.edgeSet` is a `Fintype`. -/
theorem natCard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : Nat.card G.edgeSet = #G.edgeFinset := by
  rw [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card]

theorem natCard_edgeSet_cubeEdgeLayer (n i : ℕ) :
    Nat.card (cubeEdgeLayer n i).edgeSet = i * n.choose i := by
  rw [natCard_edgeSet_eq_card_edgeFinset, card_edgeFinset_cubeEdgeLayer]

theorem natCard_edgeSet_setHypercubeGraph (n : ℕ) :
    Nat.card (setHypercubeGraph n).edgeSet = n * 2 ^ (n - 1) := by
  rw [natCard_edgeSet_eq_card_edgeFinset, card_edgeFinset_setHypercubeGraph]

private lemma natCard_neighborSet_eq_degree {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, ← card_neighborFinset_eq_degree, neighborFinset,
    Set.toFinset_card]

/-- Degree-sum identity on the top vertex layer `cubeVertexLayer n j` for any subgraph
`G ≤ cubeEdgeLayer n j` (`1 ≤ j`). -/
theorem sum_natCard_neighborSet_cubeVertexLayer {n j : ℕ} (hj : 1 ≤ j)
    {G : SimpleGraph (Finset (Fin n))} (hG : G ≤ cubeEdgeLayer n j) :
    ∑ y ∈ cubeVertexLayer n j, Nat.card (G.neighborSet y) = Nat.card G.edgeSet := by
  classical
  have hbip : G.IsBipartiteWith (cubeVertexLayer n (j - 1)) (cubeVertexLayer n j) :=
    ⟨(isBipartiteWith_cubeEdgeLayer hj).disjoint,
      fun _ _ huv ↦ (isBipartiteWith_cubeEdgeLayer hj).mem_of_adj (hG huv)⟩
  simpa only [natCard_neighborSet_eq_degree, natCard_edgeSet_eq_card_edgeFinset] using
    isBipartiteWith_sum_degrees_eq_card_edges' hbip

/-- **Exact $k$-star double-counting identity**: for any subgraph `G ≤ cubeEdgeLayer n j` with
`k ≤ j`, summing `#(fullVertexHypergraph G x k).edges` over `x ∈ V_{j - k}` equals summing
`binom(d_G(y), k)` over `y ∈ V_j`. -/
theorem sum_card_fullVertexHypergraph_edges {n j k : ℕ} (hkj : k ≤ j)
    {G : SimpleGraph (Finset (Fin n))} (hG : G ≤ cubeEdgeLayer n j) :
    ∑ x ∈ cubeVertexLayer n (j - k), #(fullVertexHypergraph G x k).edges =
      ∑ y ∈ cubeVertexLayer n j, (Nat.card (G.neighborSet y)).choose k := by
  classical
  let N : Finset (Fin n) → Finset (Fin n) := fun y ↦ y.filter fun i ↦ G.Adj y (y.erase i)
  have hrhs : ∑ y ∈ cubeVertexLayer n j, (Nat.card (G.neighborSet y)).choose k =
      ∑ y ∈ cubeVertexLayer n j, #((N y).powersetCard k) := by
    refine sum_congr rfl fun y hy ↦ ?_
    have hup : upSetLayerGraph G ∅ j = G := by
      ext A B; simp only [upSetLayerGraph_adj, card_empty, zero_add, empty_subset, and_true]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hG h⟩⟩
    have hc := natCard_neighborSet_upSetLayerGraph G ∅ y j (empty_subset y)
      (by simpa using mem_cubeVertexLayer_iff.mp hy)
    rw [hup, sdiff_empty] at hc; rw [hc, card_powersetCard]
  rw [hrhs, ← card_sigma, ← card_sigma]
  refine card_bij
    (fun p _ ↦ ⟨p.1 ∪ p.2.map (Function.Embedding.subtype (· ∉ p.1)),
      p.2.map (Function.Embedding.subtype (· ∉ p.1))⟩) ?_ ?_ ?_
  · rintro ⟨x, e⟩ hp
    rcases mem_sigma.mp hp with ⟨hx, he⟩; rw [mem_cubeVertexLayer_iff] at hx
    rcases mem_fullVertexHypergraph_edges_iff.mp he with ⟨he_card, he_adj⟩
    have hdisj : Disjoint x (e.map (Function.Embedding.subtype (· ∉ x))) :=
      disjoint_right.mpr fun _ hi ↦ by rcases mem_map.mp hi with ⟨a, _, rfl⟩; exact a.2
    refine mem_sigma.mpr ⟨mem_cubeVertexLayer_iff.mpr
      (by rw [card_union_of_disjoint hdisj, hx, card_map, he_card]; omega),
      mem_powersetCard.mpr ⟨fun i hi ↦ ?_, by rw [card_map, he_card]⟩⟩
    rcases mem_map.mp hi with ⟨a, hae, rfl⟩
    exact mem_filter.mpr ⟨subset_union_right hi, he_adj a hae⟩
  · rintro ⟨x₁, e₁⟩ _ ⟨x₂, e₂⟩ _ heq
    rcases Sigma.mk.inj heq with ⟨hu_eq, hs_eq⟩
    have hs_eq' : e₁.map (Function.Embedding.subtype (· ∉ x₁)) =
        e₂.map (Function.Embedding.subtype (· ∉ x₂)) := eq_of_heq hs_eq
    have hdisj₁ : Disjoint x₁ (e₁.map (Function.Embedding.subtype (· ∉ x₁))) :=
      disjoint_right.mpr fun _ hi ↦ by rcases mem_map.mp hi with ⟨a, _, rfl⟩; exact a.2
    have hdisj₂ : Disjoint x₂ (e₂.map (Function.Embedding.subtype (· ∉ x₂))) :=
      disjoint_right.mpr fun _ hi ↦ by rcases mem_map.mp hi with ⟨a, _, rfl⟩; exact a.2
    have hx_eq : x₁ = x₂ := by
      have h := congr_arg₂ (· \ ·) hu_eq hs_eq'
      simpa only [union_sdiff_cancel_right hdisj₁, union_sdiff_cancel_right hdisj₂] using h
    subst hx_eq; exact Sigma.ext rfl (heq_of_eq (Finset.map_inj.mp hs_eq'))
  · rintro ⟨y, s⟩ hq
    rcases mem_sigma.mp hq with ⟨hy, hs⟩; dsimp only at hy hs
    rw [mem_cubeVertexLayer_iff] at hy
    rcases mem_powersetCard.mp hs with ⟨hsN, hs_card⟩
    have hsy : s ⊆ y := fun _ hi ↦ (mem_filter.mp (hsN hi)).1
    let x := y \ s; let e := sdiffToCompl x s
    have he_map : e.map (Function.Embedding.subtype (· ∉ x)) = s := by
      rw [map_subtype_sdiffToCompl, sdiff_eq_self_of_disjoint sdiff_disjoint.symm]
    have hxu : x ∪ e.map (Function.Embedding.subtype (· ∉ x)) = y := by
      rw [he_map, sdiff_union_of_subset hsy]
    have hx_card : #x = j - k := by
      have h := card_sdiff_add_card_eq_card hsy; dsimp only [x]; omega
    have he_mem : e ∈ (fullVertexHypergraph G x k).edges :=
      mem_fullVertexHypergraph_edges_iff.mpr
        ⟨by rw [← card_map (Function.Embedding.subtype (· ∉ x)), he_map, hs_card], fun a ha ↦ by
          rw [hxu]; exact (mem_filter.mp (hsN (mem_sdiffToCompl_iff.mp ha))).2⟩
    exact ⟨⟨x, e⟩, mem_sigma.mpr ⟨mem_cubeVertexLayer_iff.mpr hx_card, he_mem⟩,
      Sigma.ext hxu (heq_of_eq he_map)⟩

/-! ### 2. Partite Layer Embedding via Erdős's 1964 Hypergraph Turán Theorem -/

/-- Embedding `completeMultipartite (fun _ : Fin k ↦ m)` into `fullVertexHypergraph G x k`
produces a copy `f : Z.Copy G` mapping top vertices of `rep : PartiteRep Z k m` into `V_j` and
bottom vertices into `V_{j - 1}`. -/
theorem exists_copy_of_embeds_fullVertexHypergraph {W : Type*} {Z : SimpleGraph W} {k m n j : ℕ}
    (rep : PartiteRep Z k m) (hkj : k ≤ j) {G : SimpleGraph (Finset (Fin n))}
    {x : Finset (Fin n)} (hx : x ∈ cubeVertexLayer n (j - k))
    (hemb : (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin k ↦ m)).Embeds
      (fullVertexHypergraph G x k)) :
    ∃ f : Z.Copy G,
      (∀ z : W, rep.IsTop z → f z ∈ cubeVertexLayer n j) ∧
      (∀ z : W, rep.IsBot z → f z ∈ cubeVertexLayer n (j - 1)) := by
  obtain ⟨φ, hφ_inj, hφ_edge⟩ :=
    (TauCeti.UniformHypergraph.embeds_completeMultipartite_iff (fun _ : Fin k ↦ m)
      (fullVertexHypergraph G x k)).mp hemb
  let ψ₀ : Fin m ↪ {i : Fin n // i ∉ x} :=
    ⟨fun a ↦ φ ⟨rep.part a, a⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (hφ_inj h)).2⟩
  let subEmb : {i : Fin n // i ∉ x} ↪ Fin n := Function.Embedding.subtype (· ∉ x)
  let ψ : Fin m ↪ Fin n := ψ₀.trans subEmb
  let fFun : W → Finset (Fin n) := fun z ↦ x ∪ (rep.toCopy z).map ψ
  have hdisj : ∀ S : Finset (Fin m), Disjoint x (S.map ψ) := fun S ↦
    disjoint_right.mpr fun _ hi ↦ by rcases mem_map.mp hi with ⟨a, _, rfl⟩; exact (ψ₀ a).2
  have hf_inj : Function.Injective fFun := fun z₁ z₂ heq ↦ by
    have hs := congr_arg (· \ x) heq
    rw [union_sdiff_cancel_left (hdisj _), union_sdiff_cancel_left (hdisj _)] at hs
    exact rep.injective (Finset.map_inj.mp hs)
  rw [mem_cubeVertexLayer_iff] at hx
  have hf_top : ∀ z : W, rep.IsTop z → fFun z ∈ cubeVertexLayer n j := fun z hz ↦ by
    rw [mem_cubeVertexLayer_iff, card_union_of_disjoint (hdisj _), hx, card_map,
      rep.isTop_iff.mp hz]; omega
  have hf_bot : ∀ z : W, rep.IsBot z → fFun z ∈ cubeVertexLayer n (j - 1) := fun z hz ↦ by
    have hk1 := rep.hk
    rw [mem_cubeVertexLayer_iff, card_union_of_disjoint (hdisj _), hx, card_map,
      rep.isBot_iff.mp hz]; omega
  have hadj_top_bot : ∀ {u v : W}, Z.Adj u v → rep.IsTop u → rep.IsBot v →
      G.Adj (fFun u) (fFun v) := by
    intro u v huv hu hv
    have hex : ∀ r : Fin k, ∃ a : Fin m, a ∈ rep.toCopy u ∧ rep.part a = r := fun r ↦
      let ⟨a, ha, _⟩ := rep.existsUnique_mem_part_eq_of_isTop hu r; ⟨a, ha⟩
    let g : Fin k → Fin m := fun r ↦ Classical.choose (hex r)
    have hg_mem : ∀ r : Fin k, g r ∈ rep.toCopy u ∧ rep.part (g r) = r := fun r ↦
      Classical.choose_spec (hex r)
    have he_eq : (univ.image fun r : Fin k ↦ φ ⟨r, g r⟩) = (rep.toCopy u).map ψ₀ := by
      ext b; simp only [mem_image, mem_univ, true_and, mem_map]; constructor
      · rintro ⟨r, rfl⟩
        exact ⟨g r, (hg_mem r).1, by change φ ⟨rep.part (g r), g r⟩ = _; rw [(hg_mem r).2]⟩
      · rintro ⟨a, hau, rfl⟩
        have hag : a = g (rep.part a) :=
          rep.injOn_part u hu hau (hg_mem (rep.part a)).1 (hg_mem (rep.part a)).2.symm
        exact ⟨rep.part a, by
          change φ ⟨rep.part a, g (rep.part a)⟩ = φ ⟨rep.part a, a⟩; rw [← hag]⟩
    have he_edge : (rep.toCopy u).map ψ₀ ∈ (fullVertexHypergraph G x k).edges :=
      he_eq ▸ hφ_edge g
    have hsub : rep.toCopy v ⊆ rep.toCopy u := rep.subset_of_adj_isBot huv.symm hv
    have hsdiff : #(rep.toCopy u \ rep.toCopy v) = 1 := by
      have h := card_sdiff_add_card_eq_card hsub
      have := rep.isTop_iff.mp hu; have := rep.isBot_iff.mp hv; have := rep.hk; omega
    obtain ⟨a₀, ha₀⟩ := card_eq_one.mp hsdiff
    obtain ⟨ha₀_u, ha₀_nv⟩ := mem_sdiff.mp (ha₀ ▸ mem_singleton_self a₀)
    have hv_er : rep.toCopy v = (rep.toCopy u).erase a₀ :=
      eq_of_subset_of_card_le (subset_erase.mpr ⟨hsub, ha₀_nv⟩)
        (by rw [card_erase_of_mem ha₀_u, rep.isTop_iff.mp hu, rep.isBot_iff.mp hv])
    have hmap_u : x ∪ ((rep.toCopy u).map ψ₀).map subEmb = fFun u := by
      simp [fFun, ψ, Finset.map_map]
    have hf_er : (fFun u).erase (ψ₀ a₀).1 = fFun v := by
      change (fFun u).erase (ψ a₀) = fFun v
      ext i; simp only [fFun, hv_er, mem_erase, mem_union, mem_map]; constructor
      · rintro ⟨hne, hix | ⟨a, hau, rfl⟩⟩
        · exact Or.inl hix
        · exact Or.inr ⟨a, ⟨fun ha ↦ hne (congr_arg ψ ha), hau⟩, rfl⟩
      · rintro (hix | ⟨a, ⟨hne, hau⟩, rfl⟩)
        · exact ⟨fun hEq ↦ (show ψ a₀ ∉ x from (ψ₀ a₀).2) (hEq ▸ hix), Or.inl hix⟩
        · exact ⟨fun hEq ↦ hne (ψ.injective hEq), Or.inr ⟨a, hau, rfl⟩⟩
    have hadj_full :=
      (mem_fullVertexHypergraph_edges_iff.mp he_edge).2 (ψ₀ a₀) (mem_map_of_mem ψ₀ ha₀_u)
    rwa [hmap_u, hf_er] at hadj_full
  refine ⟨{
    toHom := { toFun := fFun, map_rel' := fun {u v} huv ↦ ?_ }
    injective' := hf_inj }, hf_top, hf_bot⟩
  rcases rep.adj_isTop_isBot_or_isBot_isTop huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hadj_top_bot huv hu hv
  · exact (hadj_top_bot huv.symm hv hu).symm

private lemma exists_top_copy_cubeEdgeLayer_band_of_partiteRep {W : Type*} {Z : SimpleGraph W}
    {k₀ m₀ : ℕ} (rep₀ : PartiteRep Z k₀ m₀) {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₁ : ℕ, 512 ≤ n₁ ∧ ∀ ⦃n j : ℕ⦄, n₁ < n →
      n + 3 ≤ 3 * j → 3 * j ≤ 2 * n →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
        γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        ∃ f : Z.Copy G,
          (∀ z : W, rep₀.IsTop z → f z ∈ cubeVertexLayer n j) ∧
          (∀ z : W, rep₀.IsBot z → f z ∈ cubeVertexLayer n (j - 1)) := by
  let rep := rep₀.lift; let k := k₀ + 1; let m := m₀ + 1
  have hk2 : 2 ≤ k := by have := rep₀.hk; omega
  have hk1 : 1 ≤ k := by omega
  let s : Fin k → ℕ := fun _ ↦ m
  obtain ⟨C, hC_nonneg, hErdos⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite k hk2 s
      fun _ ↦ Nat.succ_pos m₀
  let P_nat : ℕ := m ^ (k - 1)
  have hP_pos_nat : 1 ≤ P_nat := Nat.one_le_pow _ _ (Nat.succ_pos m₀)
  have hP_cast : (∏ i : Fin (k - 1), (s ⟨i.1, by omega⟩ : ℝ)) = (P_nat : ℝ) := by
    simp [s, P_nat]
  let c₀ : ℝ := (γ / 12) ^ k / (k.factorial : ℝ)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc₀_pos : 0 < c₀ := by positivity
  let N_deg : ℕ := Nat.ceil (6 * ((k : ℝ) - 1) / γ)
  let N_erdos : ℕ := Nat.ceil ((C / c₀) ^ P_nat)
  let n₁ : ℕ := max (max 512 (3 * k)) (max N_deg N_erdos)
  refine ⟨n₁, (le_max_left 512 (3 * k)).trans (le_max_left _ _), ?_⟩
  intro n j hn hlo hhi G hG hG_dense
  have h3k : 3 * k ≤ n := ((le_max_right 512 (3 * k)).trans (le_max_left _ _)).trans hn.le
  have hkj : k ≤ j := by omega
  have hj1 : 1 ≤ j := by omega
  have hjn : j ≤ n := by omega
  let S := cubeVertexLayer n j
  let d : Finset (Fin n) → ℕ := fun y ↦ Nat.card (G.neighborSet y)
  have hS_card : #S = n.choose j := card_cubeVertexLayer n j
  have hS_pos : 0 < #S := hS_card ▸ Nat.choose_pos hjn
  have hS_rpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS_pos
  have hsum_d : ∑ y ∈ S, (d y : ℝ) = (Nat.card G.edgeSet : ℝ) := by
    exact_mod_cast sum_natCard_neighborSet_cubeVertexLayer hj1 hG
  have hd_bar_ge : γ * (j : ℝ) ≤ (∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) := by
    rw [le_div_iff₀ hS_rpos, hsum_d, hS_card]
    have hl_card : (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) = (j : ℝ) * (n.choose j : ℝ) := by
      rw [natCard_edgeSet_cubeEdgeLayer]; push_cast; rfl
    rw [hl_card] at hG_dense; linarith
  have hj_ge : (n : ℝ) / 3 ≤ (j : ℝ) := by
    have hlo_r : (n : ℝ) + 3 ≤ 3 * (j : ℝ) := by exact_mod_cast hlo
    linarith
  have hk_le_gamma_n : (k : ℝ) - 1 ≤ (γ / 6) * (n : ℝ) := by
    have hN_deg_le : (N_deg : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left N_deg N_erdos).trans (le_max_right _ _)).trans hn.le
    have hmul := (div_le_iff₀ hγ).mp ((Nat.le_ceil _).trans hN_deg_le); linarith
  have hd_bar_sub : (γ / 6) * (n : ℝ) ≤ (∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_left hj_ge hγ.le; linarith
  have hd_avg : ((k : ℝ) - 1) * (#S : ℝ) ≤ ∑ y ∈ S, (d y : ℝ) := by
    rw [← le_div_iff₀ hS_rpos]
    have : 0 ≤ (γ / 6) * (n : ℝ) := by positivity
    linarith
  have hstar_ge := sum_choose_ge_of_sum_ge S d hk1 (card_pos.mp hS_pos) hd_avg
  have hpow_ge :
      ((γ / 6) * (n : ℝ)) ^ k ≤ ((∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1)) ^ k :=
    pow_le_pow_left₀ (by positivity) hd_bar_sub k
  have hbin_ratio : (1 / 2 : ℝ) ^ k * (n.choose (j - k) : ℝ) ≤ (#S : ℝ) :=
    hS_card ▸ half_pow_mul_choose_sub_le_choose hkj hhi
  let X := cubeVertexLayer n (j - k)
  have hX_card : #X = n.choose (j - k) := card_cubeVertexLayer n (j - k)
  have hX_ne : X.Nonempty := card_pos.mp (hX_card ▸ Nat.choose_pos (by omega))
  have hdouble : ∑ x ∈ X, (#(fullVertexHypergraph G x k).edges : ℝ) =
      ∑ y ∈ S, ((d y).choose k : ℝ) := by
    exact_mod_cast sum_card_fullVertexHypergraph_edges hkj hG
  have hsum_X : (1 : ℝ) * ∑ _x ∈ X, c₀ * (n : ℝ) ^ k ≤
      ∑ x ∈ X, (#(fullVertexHypergraph G x k).edges : ℝ) := by
    rw [one_mul, sum_const, nsmul_eq_mul, hX_card, hdouble]
    have h1 : ((γ / 6) * (n : ℝ)) ^ k * ((1 / 2 : ℝ) ^ k * (n.choose (j - k) : ℝ)) /
        (k.factorial : ℝ) ≤
        ((∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1)) ^ k * (#S : ℝ) / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hpow_ge hbin_ratio (by positivity)
          ((by positivity : (0 : ℝ) ≤ ((γ / 6) * (n : ℝ)) ^ k).trans hpow_ge))
        hfac_pos.le
    have h12 : (γ / 12 : ℝ) ^ k = (γ / 6) ^ k * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; ring_nf
    have h2 : (n.choose (j - k) : ℝ) * (c₀ * (n : ℝ) ^ k) =
        ((γ / 6) * (n : ℝ)) ^ k * ((1 / 2 : ℝ) ^ k * (n.choose (j - k) : ℝ)) /
          (k.factorial : ℝ) := by dsimp only [c₀]; rw [mul_pow, h12]; ring
    exact h2.trans_le (h1.trans hstar_ge)
  obtain ⟨x, hxX, hx_ge⟩ := exists_mem_edge_ge_mul_of_sum_ge hX_ne
    (fun _ ↦ c₀ * (n : ℝ) ^ k) (fun x ↦ (#(fullVertexHypergraph G x k).edges : ℝ)) hsum_X
  rw [one_mul] at hx_ge
  have hemb : (TauCeti.UniformHypergraph.completeMultipartite s).Embeds
      (fullVertexHypergraph G x k) := by
    by_contra hnot
    have hle := hErdos (fullVertexHypergraph G x k) hnot; rw [hP_cast] at hle
    have hV_le : Fintype.card {i : Fin n // i ∉ x} ≤ n :=
      (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
    have hexp_nonneg : 0 ≤ (k : ℝ) - 1 / (P_nat : ℝ) := by
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hP1_r : (1 : ℝ) ≤ (P_nat : ℝ) := by exact_mod_cast hP_pos_nat
      linarith [div_le_one_of_le₀ hP1_r (by positivity)]
    have hupper : (#(fullVertexHypergraph G x k).edges : ℝ) ≤
        C * (n : ℝ) ^ ((k : ℝ) - 1 / (P_nat : ℝ)) :=
      hle.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hV_le) hexp_nonneg) hC_nonneg)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hP_rpos : (0 : ℝ) < (P_nat : ℝ) := by exact_mod_cast hP_pos_nat
    have hN_erdos_lt : (N_erdos : ℝ) < (n : ℝ) := by
      exact_mod_cast ((le_max_right N_deg N_erdos).trans (le_max_right _ _)).trans_lt hn
    have hpow_lt : (C / c₀) ^ P_nat < ((n : ℝ) ^ (1 / (P_nat : ℝ))) ^ P_nat := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (P_nat : ℝ))) P_nat, ← Real.rpow_mul hn_pos.le,
        one_div_mul_cancel hP_rpos.ne', Real.rpow_one]
      exact (Nat.le_ceil _).trans_lt hN_erdos_lt
    have hC_lt : C < c₀ * (n : ℝ) ^ (1 / (P_nat : ℝ)) := by
      have := (div_lt_iff₀ hc₀_pos).mp
        (lt_of_pow_lt_pow_left₀ P_nat (Real.rpow_nonneg hn_pos.le _) hpow_lt)
      linarith
    have hnk_split :
        (n : ℝ) ^ ((k : ℝ) - 1 / (P_nat : ℝ)) * (n : ℝ) ^ (1 / (P_nat : ℝ)) = (n : ℝ) ^ k := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_natCast]
    have hm := mul_lt_mul_of_pos_right hC_lt
      (Real.rpow_pos_of_pos hn_pos ((k : ℝ) - 1 / (P_nat : ℝ)))
    have hstrict : C * (n : ℝ) ^ ((k : ℝ) - 1 / (P_nat : ℝ)) < c₀ * (n : ℝ) ^ k := by
      calc
        C * (n : ℝ) ^ ((k : ℝ) - 1 / (P_nat : ℝ)) <
            (c₀ * (n : ℝ) ^ (1 / (P_nat : ℝ))) *
              (n : ℝ) ^ ((k : ℝ) - 1 / (P_nat : ℝ)) := hm
        _ = c₀ * ((n : ℝ) ^ ((k : ℝ) - 1 / (P_nat : ℝ)) *
              (n : ℝ) ^ (1 / (P_nat : ℝ))) := by ring
        _ = c₀ * (n : ℝ) ^ k := by rw [hnk_split]
    linarith
  obtain ⟨f, htop, hbot⟩ := exists_copy_of_embeds_fullVertexHypergraph rep hkj hxX hemb
  exact ⟨f, fun z hz ↦ htop z ((rep₀.lift_isTop_iff z).mpr hz),
    fun z hz ↦ hbot z ((rep₀.lift_isBot_iff z).mpr hz)⟩

/-- **Central-band dual-orientation partite layer embedding**: for any `rep : PartiteRep Z k m`
and `γ > 0`, there exists `n₁ ≥ 512` such that in every dense central-band edge layer
`G ≤ cubeEdgeLayer n j` (`n > n₁`, `n + 3 ≤ 3 * j ≤ 2 * n`), `G` contains both a copy of `Z`
mapping top vertices to `V_j` (and bottom to `V_{j - 1}`) and a copy mapping top vertices to
`V_{j - 1}` (and bottom to `V_j`). -/
theorem exists_copy_cubeEdgeLayer_band_of_partiteRep {W : Type*} {Z : SimpleGraph W} {k m : ℕ}
    (rep : PartiteRep Z k m) {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₁ : ℕ, 512 ≤ n₁ ∧ ∀ ⦃n j : ℕ⦄, n₁ < n →
      n + 3 ≤ 3 * j → 3 * j ≤ 2 * n →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
        γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        (∃ f₁ : Z.Copy G,
          (∀ z : W, rep.IsTop z → f₁ z ∈ cubeVertexLayer n j) ∧
          (∀ z : W, rep.IsBot z → f₁ z ∈ cubeVertexLayer n (j - 1))) ∧
        (∃ f₂ : Z.Copy G,
          (∀ z : W, rep.IsTop z → f₂ z ∈ cubeVertexLayer n (j - 1)) ∧
          (∀ z : W, rep.IsBot z → f₂ z ∈ cubeVertexLayer n j)) := by
  obtain ⟨n₁, hn₁, htop_engine⟩ := exists_top_copy_cubeEdgeLayer_band_of_partiteRep rep hγ
  refine ⟨n₁, hn₁, fun {n j} hn hlo hhi {G} hG hG_dense ↦
    ⟨htop_engine hn hlo hhi hG hG_dense, ?_⟩⟩
  have hj1 : 1 ≤ j := by omega
  have hjn : j ≤ n := by omega
  let j' := n + 1 - j
  let G' := G.comap Compl.compl
  let eCompl : G' ≃g G :=
    { toFun := Compl.compl, invFun := Compl.compl
      left_inv := compl_compl, right_inv := compl_compl
      map_rel_iff' := Iff.rfl }
  have hG'_le : G' ≤ cubeEdgeLayer n j' := fun A B hadj ↦
    ((cubeEdgeLayerComplIso hj1 hjn).symm.map_rel_iff (a := A) (b := B)).mp (hG hadj)
  have hG'_card : Nat.card G'.edgeSet = Nat.card G.edgeSet := by
    classical
    rw [natCard_edgeSet_eq_card_edgeFinset, natCard_edgeSet_eq_card_edgeFinset]
    exact eCompl.card_edgeFinset_eq
  have hL'_card :
      Nat.card (cubeEdgeLayer n j').edgeSet = Nat.card (cubeEdgeLayer n j).edgeSet := by
    rw [natCard_edgeSet_eq_card_edgeFinset, natCard_edgeSet_eq_card_edgeFinset]
    exact (cubeEdgeLayerComplIso hj1 hjn).symm.card_edgeFinset_eq
  have hG'_dense :
      γ * (Nat.card (cubeEdgeLayer n j').edgeSet : ℝ) ≤ (Nat.card G'.edgeSet : ℝ) := by
    rwa [hL'_card, hG'_card]
  obtain ⟨f₁', hf₁'_top, hf₁'_bot⟩ :=
    htop_engine hn (by omega : n + 3 ≤ 3 * j') (by omega : 3 * j' ≤ 2 * n) hG'_le hG'_dense
  refine ⟨eCompl.toCopy.comp f₁', fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hc := mem_cubeVertexLayer_iff.mp (hf₁'_top z hz)
    change (f₁' z)ᶜ ∈ cubeVertexLayer n (j - 1)
    rw [mem_cubeVertexLayer_iff, Finset.card_compl, Fintype.card_fin, hc]; omega
  · have hc := mem_cubeVertexLayer_iff.mp (hf₁'_bot z hz)
    change (f₁' z)ᶜ ∈ cubeVertexLayer n j
    rw [mem_cubeVertexLayer_iff, Finset.card_compl, Fintype.card_fin, hc]; omega

/-! ### 3. Connected Bipartite Central-Layer Embeddings and Conlon's Theorem -/

/-- **Central-band connected bipartite layer embedding**: for any connected graph `Z` with a
partite representation and any `γ > 0`, there exists `n₁ ≥ 512` such that for every `n > n₁`,
every `j` with `n + 3 ≤ 3 * j ≤ 2 * n`, every `G ≤ cubeEdgeLayer n j` of relative edge density
at least `γ`, and every bipartition `(odd, even)` of `Z`, `G` contains copies of `Z` placing
`odd` in `V_j` (and `even` in `V_{j - 1}`) and placing `odd` in `V_{j - 1}` (and `even` in
`V_j`). -/
theorem exists_copy_cubeEdgeLayer_band {W : Type*} {Z : SimpleGraph W}
    (hconn : Z.Connected) (hrep : Z.HasPartiteRep) {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₁ : ℕ, 512 ≤ n₁ ∧ ∀ ⦃n j : ℕ⦄, n₁ < n →
      n + 3 ≤ 3 * j → 3 * j ≤ 2 * n →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
        γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        ∀ ⦃odd even : Set W⦄, Z.IsBipartiteWith odd even →
          (∃ f₁ : Z.Copy G,
            (∀ z ∈ odd, f₁ z ∈ cubeVertexLayer n j) ∧
            (∀ z ∈ even, f₁ z ∈ cubeVertexLayer n (j - 1))) ∧
          (∃ f₂ : Z.Copy G,
            (∀ z ∈ odd, f₂ z ∈ cubeVertexLayer n (j - 1)) ∧
            (∀ z ∈ even, f₂ z ∈ cubeVertexLayer n j)) := by
  obtain ⟨k, m, ⟨rep⟩⟩ := hasPartiteRep_iff.mp hrep
  obtain ⟨n₁, hn₁, hband⟩ := exists_copy_cubeEdgeLayer_band_of_partiteRep rep hγ
  refine ⟨n₁, hn₁, fun {n j} hn hlo hhi {G} hG hG_dense {odd even} hbip ↦ ?_⟩
  by_cases hsub : Subsingleton W
  · classical
    have hL_pos : 0 < Nat.card (cubeEdgeLayer n j).edgeSet := by
      rw [natCard_edgeSet_cubeEdgeLayer]
      exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    have hG_pos : 0 < Nat.card G.edgeSet := by
      have hL_rpos : (0 : ℝ) < (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) := by
        exact_mod_cast hL_pos
      exact_mod_cast lt_of_lt_of_le (mul_pos hγ hL_rpos) hG_dense
    rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hG_pos
    obtain ⟨e, he⟩ := Set.nonempty_coe_sort.mp hG_pos
    obtain ⟨a, b, ha_bot, hb_top⟩ :
        ∃ a b : Finset (Fin n), a ∈ cubeVertexLayer n (j - 1) ∧ b ∈ cubeVertexLayer n j := by
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      rcases (hG he).2.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, v, mem_cubeVertexLayer_iff.mpr hu, mem_cubeVertexLayer_iff.mpr hv⟩
      · exact ⟨v, u, mem_cubeVertexLayer_iff.mpr hv, mem_cubeVertexLayer_iff.mpr hu⟩
    let x₁ : Finset (Fin n) := if ∀ w : W, w ∈ odd then b else a
    let x₂ : Finset (Fin n) := if ∀ w : W, w ∈ odd then a else b
    let f₁ : Z.Copy G :=
      { toHom := { toFun := fun _ ↦ x₁, map_rel' := fun huv ↦ (huv.ne (hsub.elim _ _)).elim }
        injective' := fun _ _ _ ↦ hsub.elim _ _ }
    let f₂ : Z.Copy G :=
      { toHom := { toFun := fun _ ↦ x₂, map_rel' := fun huv ↦ (huv.ne (hsub.elim _ _)).elim }
        injective' := fun _ _ _ ↦ hsub.elim _ _ }
    obtain ⟨w₀⟩ := hconn.nonempty
    have hnot_both : ¬(w₀ ∈ odd ∧ w₀ ∈ even) := fun ⟨ho, hev⟩ ↦
      Set.disjoint_left.mp hbip.disjoint ho hev
    refine ⟨⟨f₁, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, ⟨f₂, fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
    · change x₁ ∈ _; dsimp only [x₁]; split_ifs with h
      · exact hb_top
      · exact (h fun w ↦ hsub.elim z w ▸ hz).elim
    · change x₁ ∈ _; dsimp only [x₁]; split_ifs with h
      · exact (hnot_both ⟨h w₀, hsub.elim z w₀ ▸ hz⟩).elim
      · exact ha_bot
    · change x₂ ∈ _; dsimp only [x₂]; split_ifs with h
      · exact ha_bot
      · exact (h fun w ↦ hsub.elim z w ▸ hz).elim
    · change x₂ ∈ _; dsimp only [x₂]; split_ifs with h
      · exact (hnot_both ⟨h w₀, hsub.elim z w₀ ▸ hz⟩).elim
      · exact hb_top
  · have hnt : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
    have hcov : odd ∪ even = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦ by
      obtain ⟨w', hne⟩ := exists_ne w
      obtain ⟨p⟩ := hconn.preconnected w w'
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ _ _ hadj _ =>
        rcases hbip.mem_of_adj hadj with ⟨hw, _⟩ | ⟨hw, _⟩
        exacts [Or.inl hw, Or.inr hw]
    obtain ⟨⟨f₁, hf₁_top, hf₁_bot⟩, ⟨f₂, hf₂_top, hf₂_bot⟩⟩ := hband hn hlo hhi hG hG_dense
    rcases rep.topSet_eq_or_eq_of_connected_isBipartiteWith hconn hbip hcov with
      ⟨htop_odd, hbot_even⟩ | ⟨htop_even, hbot_odd⟩
    · exact ⟨⟨f₁, fun z hz ↦ hf₁_top z (rep.mem_topSet_iff.mp (htop_odd.symm ▸ hz)),
          fun z hz ↦ hf₁_bot z (rep.mem_botSet_iff.mp (hbot_even.symm ▸ hz))⟩,
        ⟨f₂, fun z hz ↦ hf₂_top z (rep.mem_topSet_iff.mp (htop_odd.symm ▸ hz)),
          fun z hz ↦ hf₂_bot z (rep.mem_botSet_iff.mp (hbot_even.symm ▸ hz))⟩⟩
    · exact ⟨⟨f₂, fun z hz ↦ hf₂_bot z (rep.mem_botSet_iff.mp (hbot_odd.symm ▸ hz)),
          fun z hz ↦ hf₂_top z (rep.mem_topSet_iff.mp (htop_even.symm ▸ hz))⟩,
        ⟨f₁, fun z hz ↦ hf₁_bot z (rep.mem_botSet_iff.mp (hbot_odd.symm ▸ hz)),
          fun z hz ↦ hf₁_top z (rep.mem_topSet_iff.mp (htop_even.symm ▸ hz))⟩⟩

/-- **Dual-orientation embedding in dense central hypercube edge layers**: for any connected
graph `Z` with a partite representation and any `γ > 0`, there exists `n₁ : ℕ` such that for all
`n > n₁`, all `j` in `[n / 2 - n ^ (2 / 3), n / 2 + n ^ (2 / 3)]`, all `G ≤ cubeEdgeLayer n j`
with `γ * |E(L_j)| ≤ |E(G)|`, and any bipartition `(odd, even)` of `Z`, `G` contains both a copy
of `Z` with `odd` in `V_j` (and `even` in `V_{j - 1}`) and a copy with `odd` in `V_{j - 1}` (and
`even` in `V_j`). -/
theorem exists_copies_in_central_cubeEdgeLayer {W : Type*} {Z : SimpleGraph W}
    (hconn : Z.Connected) (hrep : Z.HasPartiteRep) {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₁ : ℕ, ∀ ⦃n j : ℕ⦄, n₁ < n →
      (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ) →
      (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
        γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        ∀ ⦃odd even : Set W⦄, Z.IsBipartiteWith odd even →
          (∃ f₁ : Z.Copy G,
            (∀ z ∈ odd, f₁ z ∈ cubeVertexLayer n j) ∧
            (∀ z ∈ even, f₁ z ∈ cubeVertexLayer n (j - 1))) ∧
          (∃ f₂ : Z.Copy G,
            (∀ z ∈ odd, f₂ z ∈ cubeVertexLayer n (j - 1)) ∧
            (∀ z ∈ even, f₂ z ∈ cubeVertexLayer n j)) := by
  obtain ⟨n₁, hn₁, hband⟩ := exists_copy_cubeEdgeLayer_band hconn hrep hγ
  refine ⟨n₁, fun {n j} hn hlo hhi {G} hG hG_dense {odd even} hbip ↦ ?_⟩
  obtain ⟨hband_lo, hband_hi⟩ := central_band_strict_bounds (hn₁.trans hn.le) hlo hhi
  exact hband hn hband_lo hband_hi hG hG_dense hbip

/-- `edgeFinset` specialization of `exists_copies_in_central_cubeEdgeLayer` when `G.edgeSet`
carries a `Fintype` instance. -/
theorem exists_copies_in_central_cubeEdgeLayer_edgeFinset {W : Type*} {Z : SimpleGraph W}
    (hconn : Z.Connected) (hrep : Z.HasPartiteRep) {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₁ : ℕ, ∀ ⦃n j : ℕ⦄, n₁ < n →
      (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ) →
      (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄ [Fintype G.edgeSet], G ≤ cubeEdgeLayer n j →
        γ * (#(cubeEdgeLayer n j).edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) →
        ∀ ⦃odd even : Set W⦄, Z.IsBipartiteWith odd even →
          (∃ f₁ : Z.Copy G,
            (∀ z ∈ odd, f₁ z ∈ cubeVertexLayer n j) ∧
            (∀ z ∈ even, f₁ z ∈ cubeVertexLayer n (j - 1))) ∧
          (∃ f₂ : Z.Copy G,
            (∀ z ∈ odd, f₂ z ∈ cubeVertexLayer n (j - 1)) ∧
            (∀ z ∈ even, f₂ z ∈ cubeVertexLayer n j)) := by
  obtain ⟨n₁, hmain⟩ := exists_copies_in_central_cubeEdgeLayer hconn hrep hγ
  refine ⟨n₁, fun {n j} hn hlo hhi {G} _ hG hG_dense {odd even} hbip ↦ ?_⟩
  rw [← natCard_edgeSet_eq_card_edgeFinset, ← natCard_edgeSet_eq_card_edgeFinset] at hG_dense
  exact hmain hn hlo hhi hG hG_dense hbip

/-- Partition of `Nat.card G.edgeSet` across the spanning hypercube edge layers `1, ..., n` for
any `G ≤ setHypercubeGraph n`. -/
theorem sum_natCard_edgeSet_inf_cubeEdgeLayer {n : ℕ} {G : SimpleGraph (Finset (Fin n))}
    (hG : G ≤ setHypercubeGraph n) :
    ∑ i ∈ Finset.Icc 1 n, Nat.card (G ⊓ cubeEdgeLayer n i).edgeSet = Nat.card G.edgeSet := by
  classical
  simp_rw [natCard_edgeSet_eq_card_edgeFinset]
  have hdisj : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint
      (fun i ↦ (G ⊓ cubeEdgeLayer n i).edgeFinset) := fun i _ j _ hij ↦
    (pairwiseDisjoint_cubeEdgeLayer_edgeFinset n trivial trivial hij).mono
      (edgeFinset_mono inf_le_right) (edgeFinset_mono inf_le_right)
  rw [← card_biUnion hdisj]; refine congr_arg Finset.card ?_
  ext e; simp only [mem_biUnion, mem_Icc, edgeFinset_inf, mem_inter]
  refine ⟨fun ⟨_, _, heG, _⟩ ↦ heG, fun heG ↦ ?_⟩
  have heQ : e ∈ (setHypercubeGraph n).edgeFinset := edgeFinset_mono hG heG
  rcases mem_biUnion.mp (biUnion_cubeEdgeLayer_edgeFinset n ▸ heQ) with ⟨i, hi, hei⟩
  exact ⟨i, mem_Icc.mp hi, heG, hei⟩

/-- **Central-layer edge pigeonhole**: for any `γ > 0`, there exists `N ≥ 512` such that for
every `n ≥ N` and every `G ≤ setHypercubeGraph n` with `2 * γ * |E(Q_n)| ≤ |E(G)|`, some central
edge layer `j ∈ [n / 2 - n ^ (2 / 3), n / 2 + n ^ (2 / 3)]` (`1 ≤ j ≤ n`) satisfies
`γ * |E(L_j)| ≤ |E(G ⊓ L_j)|`. -/
theorem exists_dense_central_cubeEdgeLayer {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : ℕ, 512 ≤ N ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ setHypercubeGraph n →
        2 * γ * (Nat.card (setHypercubeGraph n).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        ∃ j : ℕ, (1 ≤ j ∧ j ≤ n) ∧
          (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ) ∧
          (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3) ∧
          γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤
            (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ) := by
  obtain ⟨N₀, _, htail⟩ := exists_nat_mul_sum_choose_tail_lt hγ
  refine ⟨max 512 N₀, le_max_left _ _, fun {n} hn {G} hG hG_dense ↦ ?_⟩
  have hn512 : 512 ≤ n := (le_max_left 512 N₀).trans hn
  let pred : ℕ → Prop := fun j ↦ |(j : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)
  classical
  let C := (Finset.Icc 1 n).filter pred
  let T := (Finset.Icc 1 n).filter (fun j ↦ ¬pred j)
  have hC_ne : C.Nonempty := by
    obtain ⟨⟨h1, h2⟩, hlo, hhi⟩ := half_mem_central_band (by omega : 8 ≤ n)
    exact ⟨n / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩,
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩⟩
  have hpart_G : (Nat.card G.edgeSet : ℝ) =
      (∑ j ∈ C, (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ)) +
        ∑ j ∈ T, (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ) := by
    have hsum : (Nat.card G.edgeSet : ℝ) =
        ∑ j ∈ Finset.Icc 1 n, (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ) := by
      exact_mod_cast (sum_natCard_edgeSet_inf_cubeEdgeLayer hG).symm
    rw [hsum, ← sum_filter_add_sum_filter_not (Finset.Icc 1 n) pred]
  have hT_le : ∑ j ∈ T, (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ) <
      γ * (Nat.card (setHypercubeGraph n).edgeSet : ℝ) := by
    let T' := (Finset.range (n + 1)).filter
      (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|)
    have hsub : T ⊆ T' := fun j hj ↦ by
      rcases mem_filter.mp hj with ⟨hjI, hnot⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hjI).2; omega),
        lt_of_not_ge hnot⟩
    have hstep1 : ∑ j ∈ T, (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ) ≤
        ∑ j ∈ T, (n : ℝ) * (n.choose j : ℝ) := sum_le_sum fun j hj ↦ by
      have hjn : j ≤ n := (mem_Icc.mp (mem_filter.mp hj).1).2
      have hle_L : Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet ≤ j * n.choose j := by
        rw [natCard_edgeSet_eq_card_edgeFinset, ← card_edgeFinset_cubeEdgeLayer n j]
        exact card_le_card (edgeFinset_mono inf_le_right)
      exact_mod_cast hle_L.trans (Nat.mul_le_mul_right _ hjn)
    have hstep2 :
        ∑ j ∈ T, (n : ℝ) * (n.choose j : ℝ) ≤ (n : ℝ) * ∑ i ∈ T', (n.choose i : ℝ) := by
      rw [mul_sum]; exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hstep3 := htail n ((le_max_right 512 N₀).trans hn)
    rw [← natCard_edgeSet_setHypercubeGraph n] at hstep3
    exact (hstep1.trans hstep2).trans_lt hstep3
  have hC_L_le : ∑ j ∈ C, (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤
      (Nat.card (setHypercubeGraph n).edgeSet : ℝ) := by
    have hQ := sum_natCard_edgeSet_inf_cubeEdgeLayer (le_rfl : setHypercubeGraph n ≤ _)
    simp_rw [show ∀ i, setHypercubeGraph n ⊓ cubeEdgeLayer n i = cubeEdgeLayer n i from fun i ↦
      inf_of_le_right (cubeEdgeLayer_le n i)] at hQ
    have hQ_r : ∑ i ∈ Finset.Icc 1 n, (Nat.card (cubeEdgeLayer n i).edgeSet : ℝ) =
        (Nat.card (setHypercubeGraph n).edgeSet : ℝ) := by exact_mod_cast hQ
    rw [← hQ_r]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
  have havg : γ * ∑ j ∈ C, (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤
      ∑ j ∈ C, (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hC_L_le hγ.le]
  obtain ⟨j, hjC, hj_dense⟩ := exists_mem_edge_ge_mul_of_sum_ge hC_ne
    (fun j ↦ (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ))
    (fun j ↦ (Nat.card (G ⊓ cubeEdgeLayer n j).edgeSet : ℝ)) havg
  rcases mem_filter.mp hjC with ⟨hjI, hj_abs⟩
  dsimp only [pred] at hj_abs; rw [abs_sub_le_iff] at hj_abs
  exact ⟨j, mem_Icc.mp hjI, by linarith [hj_abs.1, hj_abs.2],
    by linarith [hj_abs.1, hj_abs.2], hj_dense⟩

/-- Reduction from hypercube Turán density to dense central edge layers: if every dense central
edge layer `G ≤ cubeEdgeLayer n j` (`n > n₀(γ)`) contains a copy of `H`, then `H` has zero Turán
density in a hypercube. -/
theorem hasZeroHypercubeTuranDensity_of_central_cubeEdgeLayer {W : Type*} {H : SimpleGraph W}
    (hcentral : ∀ γ : ℝ, 0 < γ → ∃ n₀ : ℕ, ∀ ⦃n j : ℕ⦄, n₀ < n →
      (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ) →
      (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
        γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        H ⊑ G) :
    H.HasZeroHypercubeTuranDensity := by
  rw [hasZeroHypercubeTuranDensity_iff_forall_eps]; intro ε hε
  have hγ : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, _, hpig⟩ := exists_dense_central_cubeEdgeLayer hγ
  obtain ⟨n₀, hlay⟩ := hcentral (ε / 2) hγ
  refine ⟨max N₁ (n₀ + 1), fun n hn ↦ ?_⟩
  let B : ℝ := ε * (#(setHypercubeGraph n).edgeFinset : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hex_le : hypercubeExtremalNumber n H ≤ Nat.floor B := by
    rw [hypercubeExtremalNumber_le_iff]; intro G _ hG hfree
    rw [Nat.le_floor_iff hB_nonneg]; by_contra! hgt
    have hdense : 2 * (ε / 2) * (Nat.card (setHypercubeGraph n).edgeSet : ℝ) ≤
        (Nat.card G.edgeSet : ℝ) := by
      rw [natCard_edgeSet_eq_card_edgeFinset, natCard_edgeSet_eq_card_edgeFinset]
      linarith [hgt]
    obtain ⟨j, _, hlo, hhi, hj_dense⟩ := hpig ((le_max_left _ _).trans hn) hG hdense
    have hcont : H ⊑ G ⊓ cubeEdgeLayer n j :=
      hlay ((le_max_right _ _).trans hn) hlo hhi inf_le_right hj_dense
    exact hfree (hcont.trans (IsContained.of_le inf_le_left))
  exact (Nat.cast_le.mpr hex_le).trans (Nat.floor_le hB_nonneg)

/-- **Conlon's theorem**: every simple graph admitting a partite representation has zero Turán
density in a hypercube ($\mathrm{ex}(Q_n, H) = o(\|Q_n\|)$). -/
theorem hasZeroHypercubeTuranDensity_of_hasPartiteRep {W : Type*} {H : SimpleGraph W}
    (hrep : H.HasPartiteRep) : H.HasZeroHypercubeTuranDensity := by
  obtain ⟨k, m, ⟨rep⟩⟩ := hasPartiteRep_iff.mp hrep
  refine hasZeroHypercubeTuranDensity_of_central_cubeEdgeLayer fun γ hγ ↦ ?_
  obtain ⟨n₁, hn₁, hband⟩ := exists_copy_cubeEdgeLayer_band_of_partiteRep rep hγ
  refine ⟨n₁, fun {n j} hn hlo hhi {G} hG hG_dense ↦ ?_⟩
  obtain ⟨hband_lo, hband_hi⟩ := central_band_strict_bounds (hn₁.trans hn.le) hlo hhi
  obtain ⟨⟨f₁, _, _⟩, _⟩ := hband hn hband_lo hband_hi hG hG_dense
  exact ⟨f₁⟩

end Papers.arxiv_2308_11366
