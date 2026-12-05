module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Digraph.Subgraph
public import Mathlib.Basic.Real.Basic

/-!
# Foundations of Perfect Transfer Networks

Foundational definitions and structural lemmas for binary phylogenetic networks, tree-based
networks, time-consistent maps, character labelings, perfect transfer networks (PTNs), and base
trees, following Preliminaries of Alitzel López Sánchez and Manuel Lafond,
*Predicting Horizontal Gene Transfers with Perfect Transfer Networks* (`arXiv:2312.02962v1`).

## Main declarations

- `Papers.arxiv_2312_02962.reachableSet`, `Papers.arxiv_2312_02962.reachableFinset`,
  `Papers.arxiv_2312_02962.isWeaklyConnected`
- `Papers.arxiv_2312_02962.IsBinaryNetwork`, `Papers.arxiv_2312_02962.networkLeaves`,
  `Papers.arxiv_2312_02962.treeNodes`, `Papers.arxiv_2312_02962.reticulationNodes`,
  `Papers.arxiv_2312_02962.subdivisionNodes`, `Papers.arxiv_2312_02962.IsTreeEdge`,
  `Papers.arxiv_2312_02962.IsBinaryTree`
- `Papers.arxiv_2312_02962.TreeBasedNetwork`, `Papers.arxiv_2312_02962.IsTimeConsistentMap`,
  `Papers.arxiv_2312_02962.IsTimeConsistent`
- `Papers.arxiv_2312_02962.CharLabeling`, `Papers.arxiv_2312_02962.charVerts`,
  `Papers.arxiv_2312_02962.charComplVerts`, `Papers.arxiv_2312_02962.IsNoLoss`,
  `Papers.arxiv_2312_02962.HasUniqueOrigin`, `Papers.arxiv_2312_02962.Explains`,
  `Papers.arxiv_2312_02962.IsPTN`, `Papers.arxiv_2312_02962.ExplainsTaxa`,
  `Papers.arxiv_2312_02962.IsPTNTaxa`
- `Papers.arxiv_2312_02962.IsBaseTreeEmbedding`, `Papers.arxiv_2312_02962.IsBaseTreeOf`

## Source correspondence

- `preprint_ptn.tex` (`arXiv:2312.02962v1`, Section *Preliminaries*):
  - Binary phylogenetic networks, leaves, tree/reticulation/subdivision nodes, tree edges, trees,
    reachability `R_u(G)`, and induced subgraphs `G[W]`: `IsBinaryNetwork`, `networkLeaves`,
    `treeNodes`, `reticulationNodes`, `subdivisionNodes`, `IsTreeEdge`, `IsBinaryTree`,
    `reachableSet`, `reachableFinset`, `isWeaklyConnected`.
  - Tree-based networks and time-consistent maps: `TreeBasedNetwork`, `IsTimeConsistentMap`,
    `IsTimeConsistent`, `IsBaseTreeEmbedding`, `IsBaseTreeOf`.
  - `\label{def:hgt-explain}`: `CharLabeling`, `charVerts`, `charComplVerts`, `IsNoLoss`,
    `HasUniqueOrigin`, `Explains`, `IsPTN`, `ExplainsTaxa`, `IsPTNTaxa`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section DigraphHelpers

variable {V : Type*}

/-- The set of vertices reachable from `u` along directed paths in `D` (corresponding to
`R_u(G)` in the paper, with `u ∈ reachableSet D u`). -/
def reachableSet (D : Digraph V) (u : V) : Set V := {v | ReflTransGen D.Adj u v}

/-- Definitional unfolding of `reachableSet`. -/
lemma reachableSet_def (D : Digraph V) (u : V) :
    reachableSet D u = {v | ReflTransGen D.Adj u v} := rfl

/-- Membership characterization for `reachableSet`. -/
@[simp, grind =]
theorem mem_reachableSet_iff {D : Digraph V} {u v : V} :
    v ∈ reachableSet D u ↔ ReflTransGen D.Adj u v := .rfl

/-- Every vertex is reachable from itself. -/
theorem self_mem_reachableSet (D : Digraph V) (u : V) : u ∈ reachableSet D u :=
  ReflTransGen.refl

/-- Transitivity of reachability sets. -/
theorem reachableSet_subset_of_mem {D : Digraph V} {u v : V} (hv : v ∈ reachableSet D u) :
    reachableSet D v ⊆ reachableSet D u :=
  fun _ hw ↦ ReflTransGen.trans hv hw

/-- Finite set of vertices reachable from `u` in a finite digraph `D`. -/
noncomputable def reachableFinset [Fintype V] (D : Digraph V) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ReflTransGen D.Adj u v

/-- Definitional unfolding of `reachableFinset`. -/
lemma reachableFinset_def [Fintype V] (D : Digraph V) (u : V) :
    reachableFinset D u =
      @Finset.filter V (fun v ↦ ReflTransGen D.Adj u v) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `reachableFinset`. -/
@[simp, grind =]
theorem mem_reachableFinset_iff [Fintype V] {D : Digraph V} {u v : V} :
    v ∈ reachableFinset D u ↔ ReflTransGen D.Adj u v := by
  classical simp [reachableFinset_def]

/-- Coercion of `reachableFinset` to `Set V` equals `reachableSet`. -/
@[simp]
theorem coe_reachableFinset [Fintype V] (D : Digraph V) (u : V) :
    (reachableFinset D u : Set V) = reachableSet D u := by
  ext v; simp

/-- A digraph is connected (weakly connected) if its underlying undirected simple graph is
connected. -/
def isWeaklyConnected (D : Digraph V) : Prop := D.toSimpleGraphInclusive.Connected

/-- Definitional unfolding of `isWeaklyConnected`. -/
lemma isWeaklyConnected_def (D : Digraph V) :
    isWeaklyConnected D = D.toSimpleGraphInclusive.Connected := rfl

/-- Characterization of `isWeaklyConnected`. -/
@[grind =]
theorem isWeaklyConnected_iff {D : Digraph V} :
    isWeaklyConnected D ↔ D.toSimpleGraphInclusive.Connected := .rfl

end DigraphHelpers

section NetworksAndTrees

variable {V : Type*} [Fintype V]

/-- The set of leaves `L(G)` of a finite network `G`: when `Fintype.card V = 1`, the unique
vertex is considered both the root and the sole leaf; otherwise leaves are vertices of
in-degree `1` and out-degree `0`. -/
def networkLeaves (G : Digraph V) : Set V :=
  if Fintype.card V = 1 then Set.univ
  else {v | G.inDegree v = 1 ∧ G.outDegree v = 0}

/-- Definitional unfolding of `networkLeaves`. -/
lemma networkLeaves_def (G : Digraph V) :
    networkLeaves G =
      if Fintype.card V = 1 then Set.univ
      else {v | G.inDegree v = 1 ∧ G.outDegree v = 0} := rfl

/-- Membership in `networkLeaves` when `Fintype.card V ≠ 1`. -/
theorem mem_networkLeaves_iff_of_card_ne_one {G : Digraph V} (hcard : Fintype.card V ≠ 1)
    {v : V} :
    v ∈ networkLeaves G ↔ G.inDegree v = 1 ∧ G.outDegree v = 0 := by
  simp [networkLeaves_def, hcard]

/-- Membership in `networkLeaves` when `Fintype.card V = 1`. -/
theorem networkLeaves_eq_univ_of_card_eq_one {G : Digraph V} (hcard : Fintype.card V = 1) :
    networkLeaves G = Set.univ := by
  simp [networkLeaves_def, hcard]

/-- Tree nodes of `G`: vertices with in-degree `1` and out-degree `2`. -/
def treeNodes (G : Digraph V) : Set V := {v | G.inDegree v = 1 ∧ G.outDegree v = 2}

/-- Definitional unfolding of `treeNodes`. -/
lemma treeNodes_def (G : Digraph V) :
    treeNodes G = {v | G.inDegree v = 1 ∧ G.outDegree v = 2} := rfl

/-- Membership characterization for `treeNodes`. -/
@[simp, grind =]
theorem mem_treeNodes_iff {G : Digraph V} {v : V} :
    v ∈ treeNodes G ↔ G.inDegree v = 1 ∧ G.outDegree v = 2 := .rfl

/-- Reticulation nodes of `G`: vertices with in-degree `2` and out-degree `1`. -/
def reticulationNodes (G : Digraph V) : Set V := {v | G.inDegree v = 2 ∧ G.outDegree v = 1}

/-- Definitional unfolding of `reticulationNodes`. -/
lemma reticulationNodes_def (G : Digraph V) :
    reticulationNodes G = {v | G.inDegree v = 2 ∧ G.outDegree v = 1} := rfl

/-- Membership characterization for `reticulationNodes`. -/
@[simp, grind =]
theorem mem_reticulationNodes_iff {G : Digraph V} {v : V} :
    v ∈ reticulationNodes G ↔ G.inDegree v = 2 ∧ G.outDegree v = 1 := .rfl

/-- Subdivision nodes of `G`: vertices with in-degree `1` and out-degree `1`. -/
def subdivisionNodes (G : Digraph V) : Set V := {v | G.inDegree v = 1 ∧ G.outDegree v = 1}

/-- Definitional unfolding of `subdivisionNodes`. -/
lemma subdivisionNodes_def (G : Digraph V) :
    subdivisionNodes G = {v | G.inDegree v = 1 ∧ G.outDegree v = 1} := rfl

/-- Membership characterization for `subdivisionNodes`. -/
@[simp, grind =]
theorem mem_subdivisionNodes_iff {G : Digraph V} {v : V} :
    v ∈ subdivisionNodes G ↔ G.inDegree v = 1 ∧ G.outDegree v = 1 := .rfl

/-- Predicate that a network `G` contains no subdivision nodes. -/
def HasNoSubdivisionNodes (G : Digraph V) : Prop := subdivisionNodes G = ∅

/-- Definitional unfolding of `HasNoSubdivisionNodes`. -/
lemma hasNoSubdivisionNodes_def (G : Digraph V) :
    HasNoSubdivisionNodes G = (subdivisionNodes G = ∅) := rfl

/-- Characterization of `HasNoSubdivisionNodes`. -/
@[grind =]
theorem hasNoSubdivisionNodes_iff {G : Digraph V} :
    HasNoSubdivisionNodes G ↔ ∀ v : V, ¬ (G.inDegree v = 1 ∧ G.outDegree v = 1) := by
  simp [hasNoSubdivisionNodes_def, subdivisionNodes_def, Set.eq_empty_iff_forall_notMem]

/-- An edge `(u, v)` of `G` is a tree edge if `v` is a tree node or a leaf. -/
def IsTreeEdge (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧ (v ∈ treeNodes G ∨ v ∈ networkLeaves G)

/-- Definitional unfolding of `IsTreeEdge`. -/
lemma isTreeEdge_def (G : Digraph V) (u v : V) :
    IsTreeEdge G u v = (G.Adj u v ∧ (v ∈ treeNodes G ∨ v ∈ networkLeaves G)) := rfl

/-- A binary phylogenetic network `G = (V, E)` is a finite directed acyclic graph such that either
`|V| = 1`, or there is a unique root of in-degree `0` and out-degree `2` and every other vertex
is a leaf `(1, 0)`, tree node `(1, 2)`, reticulation node `(2, 1)`, or subdivision node
`(1, 1)`. -/
def IsBinaryNetwork (G : Digraph V) : Prop :=
  G.IsAcyclic ∧
    (Fintype.card V = 1 ∨
      ((∃! r : V, G.inDegree r = 0 ∧ G.outDegree r = 2) ∧
        ∀ v : V,
          (G.inDegree v = 0 ∧ G.outDegree v = 2) ∨
          (G.inDegree v = 1 ∧ G.outDegree v = 0) ∨
          (G.inDegree v = 1 ∧ G.outDegree v = 2) ∨
          (G.inDegree v = 2 ∧ G.outDegree v = 1) ∨
          (G.inDegree v = 1 ∧ G.outDegree v = 1)))

/-- Definitional unfolding of `IsBinaryNetwork`. -/
lemma isBinaryNetwork_def (G : Digraph V) :
    IsBinaryNetwork G =
      (G.IsAcyclic ∧
        (Fintype.card V = 1 ∨
          ((∃! r : V, G.inDegree r = 0 ∧ G.outDegree r = 2) ∧
            ∀ v : V,
              (G.inDegree v = 0 ∧ G.outDegree v = 2) ∨
              (G.inDegree v = 1 ∧ G.outDegree v = 0) ∨
              (G.inDegree v = 1 ∧ G.outDegree v = 2) ∨
              (G.inDegree v = 2 ∧ G.outDegree v = 1) ∨
              (G.inDegree v = 1 ∧ G.outDegree v = 1)))) := rfl

/-- Every binary network is directed-acyclic. -/
theorem IsBinaryNetwork.isAcyclic {G : Digraph V} (h : IsBinaryNetwork G) : G.IsAcyclic := h.1

/-- Every binary network has a unique root vertex (having in-degree `0` and out-degree `2` when
`Fintype.card V ≠ 1`, or the unique vertex when `Fintype.card V = 1`). -/
theorem IsBinaryNetwork.existsUnique_root {G : Digraph V} (h : IsBinaryNetwork G) :
    ∃! r : V, (Fintype.card V = 1 ∧ G.inDegree r = 0 ∧ G.outDegree r = 0) ∨
      (Fintype.card V ≠ 1 ∧ G.inDegree r = 0 ∧ G.outDegree r = 2) := by
  rcases h.2 with hcard | ⟨⟨r, hr, huniq⟩, _⟩
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r⟩ := hne
    refine ⟨r, .inl ⟨hcard, ?_, ?_⟩, fun y _ ↦ Subsingleton.elim y r⟩
    · rw [Digraph.isSource_iff_inDegree_eq_zero.mp]
      intro u hu; exact h.1.isLoopless r (Subsingleton.elim u r ▸ hu)
    · rw [Digraph.isSink_iff_outDegree_eq_zero.mp]
      intro u hu; exact h.1.isLoopless r (Subsingleton.elim u r ▸ hu)
  · have hne1 : Fintype.card V ≠ 1 := by
      intro h1
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      have h0 : G.outDegree r = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp
        fun u hu ↦ h.1.isLoopless r (Subsingleton.elim u r ▸ hu)
      omega
    refine ⟨r, .inr ⟨hne1, hr⟩, ?_⟩
    rintro y (⟨h1, _⟩ | ⟨_, hy⟩)
    · exact (hne1 h1).elim
    · exact huniq y hy

/-- The root vertex `ρ(G)` of a binary network `G`. -/
noncomputable def networkRoot {G : Digraph V} (h : IsBinaryNetwork G) : V :=
  h.existsUnique_root.choose

/-- Specification of `networkRoot`: it satisfies the unique root degree condition. -/
theorem networkRoot_spec {G : Digraph V} (h : IsBinaryNetwork G) :
    (Fintype.card V = 1 ∧ G.inDegree (networkRoot h) = 0 ∧
      G.outDegree (networkRoot h) = 0) ∨
    (Fintype.card V ≠ 1 ∧ G.inDegree (networkRoot h) = 0 ∧
      G.outDegree (networkRoot h) = 2) :=
  h.existsUnique_root.choose_spec.1

/-- Uniqueness of `networkRoot`: any vertex of in-degree `0` in a binary network equals
`networkRoot h`. -/
theorem eq_networkRoot_of_inDegree_eq_zero {G : Digraph V} (h : IsBinaryNetwork G) {v : V}
    (hv : G.inDegree v = 0) : v = networkRoot h := by
  rcases h.2 with hcard | ⟨_, hdeg⟩
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact Subsingleton.elim v (networkRoot h)
  · rcases hdeg v with h0 | h1 | h2 | h3 | h4 <;> try omega
    exact h.existsUnique_root.choose_spec.2 v (.inr ⟨by
      intro h1; have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      have h0' : G.outDegree v = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp
        fun u hu ↦ h.1.isLoopless v (Subsingleton.elim u v ▸ hu)
      omega, h0⟩)

/-- The root of a binary network always has in-degree `0`. -/
theorem inDegree_networkRoot {G : Digraph V} (h : IsBinaryNetwork G) :
    G.inDegree (networkRoot h) = 0 := by
  rcases networkRoot_spec h with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> exact h0

/-- A phylogenetic tree `T` is a binary network whose underlying undirected graph is acyclic. -/
def IsBinaryTree (T : Digraph V) : Prop :=
  IsBinaryNetwork T ∧ T.toSimpleGraphInclusive.IsAcyclic

/-- Definitional unfolding of `IsBinaryTree`. -/
lemma isBinaryTree_def (T : Digraph V) :
    IsBinaryTree T = (IsBinaryNetwork T ∧ T.toSimpleGraphInclusive.IsAcyclic) := rfl

/-- Every binary tree is a rooted tree (`Digraph.IsRootedTree`). -/
theorem IsBinaryTree.isRootedTree {T : Digraph V} (h : IsBinaryTree T) : T.IsRootedTree := by
  have hacyc : T.IsAcyclic := h.1.1
  have hreach : ∀ x : V, ReflTransGen T.Adj (networkRoot h.1) x := by
    intro x
    obtain ⟨s, hs, hsx⟩ := Digraph.IsAcyclic.exists_isSource_reflTransGen hacyc x
    have hs0 : T.inDegree s = 0 := Digraph.isSource_iff_inDegree_eq_zero.mp hs
    rwa [eq_networkRoot_of_inDegree_eq_zero h.1 hs0] at hsx
  have hpath : ∀ x : V, T.toSimpleGraphInclusive.Reachable (networkRoot h.1) x := by
    intro x
    induction hreach x with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail y z _ hyz ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨hacyc.isLoopless.ne_of_adj hyz, .inl hyz⟩
  have htree : T.toSimpleGraphInclusive.IsTree :=
    ⟨{ nonempty := ⟨networkRoot h.1⟩
       preconnected := fun u v ↦ (hpath u).symm.trans (hpath v) }, h.2⟩
  rw [Digraph.isRootedTree_iff, Digraph.isOrientedTree_iff]
  refine ⟨⟨hacyc.isOriented, htree⟩, fun v ↦ ?_⟩
  suffices hle : T.inDegree v ≤ 1 by
    rw [Digraph.inDegree_def, Set.ncard_le_one_iff_eq] at hle
    rcases hle with hemp | ⟨u, hu⟩
    · exact hemp ▸ Set.subsingleton_empty
    · exact hu ▸ Set.subsingleton_singleton
  rcases h.1.2 with hcard | ⟨_, hdeg⟩
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    have h0 : T.inDegree v = 0 := Digraph.isSource_iff_inDegree_eq_zero.mp
      fun u hu ↦ hacyc.isLoopless v (Subsingleton.elim u v ▸ hu)
    omega
  · rcases hdeg v with h0 | h1 | h2 | h3 | h4 <;> try omega
    exfalso
    have harc : T.arcCount + 1 = Fintype.card V :=
      (Digraph.IsOrientedTree.arcCount_add_one_eq_card ⟨hacyc.isOriented, htree⟩)
    have hsum : ∑ u : V, T.inDegree u = T.arcCount := Digraph.sum_inDegree_eq_arcCount T
    have hge : ∀ u : V, u ≠ networkRoot h.1 → 1 ≤ T.inDegree u := by
      intro u hu
      rcases hdeg u with h0 | h1 | h2 | h3 | h4 <;> try omega
      exact (hu (eq_networkRoot_of_inDegree_eq_zero h.1 h0.1)).elim
    have hv_ne : v ≠ networkRoot h.1 := by
      intro hvr; rw [hvr, inDegree_networkRoot] at h3; omega
    classical
    have hsum_ge : Fintype.card V ≤ ∑ u : V, T.inDegree u := by
      have hsplit : ∑ u : V, T.inDegree u =
          T.inDegree v + ∑ u ∈ Finset.univ.erase v, T.inDegree u :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)).symm
      have hrest : Fintype.card V - 2 ≤ ∑ u ∈ Finset.univ.erase v, T.inDegree u := by
        calc
          Fintype.card V - 2
              = ((Finset.univ.erase v).erase (networkRoot h.1)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv_ne.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
            omega
          _ = ∑ _u ∈ (Finset.univ.erase v).erase (networkRoot h.1), 1 := by simp
          _ ≤ ∑ u ∈ (Finset.univ.erase v).erase (networkRoot h.1), T.inDegree u := by
            refine Finset.sum_le_sum fun u hu ↦ hge u ?_
            exact (Finset.mem_erase.mp hu).1
          _ ≤ ∑ u ∈ Finset.univ.erase v, T.inDegree u :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      omega
    omega

end NetworksAndTrees

/-- A tree-based network `G = (V, E_S ∪ E_T)` is a binary network without subdivision nodes
equipped with a partition `{E_S, E_T}` of its edges such that `support = (V, E_S)` is a rooted
tree with the same leaf set as `G`. -/
@[ext]
structure TreeBasedNetwork (V : Type*) [Fintype V] where
  /-- The support tree `𝒯_G = (V, E_S)` of vertical descent. -/
  support : Digraph V
  /-- The transfer edges `(V, E_T)` of horizontal gene transfer. -/
  transfer : Digraph V
  /-- Support edges and transfer edges are disjoint. -/
  disjoint_edges : Disjoint support transfer
  /-- The combined network `G = (V, E_S ∪ E_T)` is a binary phylogenetic network. -/
  isBinaryNetwork_digraph : IsBinaryNetwork (support ⊔ transfer)
  /-- `G` has no subdivision nodes. -/
  no_subdivision_digraph : HasNoSubdivisionNodes (support ⊔ transfer)
  /-- The support subgraph `𝒯_G` is a rooted tree. -/
  isRootedTree_support : support.IsRootedTree
  /-- `𝒯_G` and `G` have the exact same set of leaves. -/
  leaves_eq : networkLeaves support = networkLeaves (support ⊔ transfer)

section TreeBasedNetworks

variable {V : Type*} [Fintype V]

namespace TreeBasedNetwork

/-- The full directed graph `G = (V, E_S ∪ E_T)` of a tree-based network. -/
abbrev digraph (G : TreeBasedNetwork V) : Digraph V := G.support ⊔ G.transfer

/-- Adjacency in `G.digraph` splits into support or transfer adjacency. -/
@[grind =]
theorem digraph_adj (G : TreeBasedNetwork V) (u v : V) :
    G.digraph.Adj u v ↔ G.support.Adj u v ∨ G.transfer.Adj u v := .rfl

/-- Support edges and transfer edges cannot share an arc. -/
theorem not_transfer_of_support {G : TreeBasedNetwork V} {u v : V} (h : G.support.Adj u v) :
    ¬ G.transfer.Adj u v := by
  intro ht
  have hle : (G.support ⊓ G.transfer).Adj u v := ⟨h, ht⟩
  rw [disjoint_iff.mp G.disjoint_edges] at hle
  exact hle

/-- Every support arc is an arc of `G.digraph`. -/
theorem support_le_digraph (G : TreeBasedNetwork V) : G.support ≤ G.digraph := le_sup_left

/-- Every transfer arc is an arc of `G.digraph`. -/
theorem transfer_le_digraph (G : TreeBasedNetwork V) : G.transfer ≤ G.digraph := le_sup_right

/-- The root of `G.digraph` is also the unique source of `G.support`. -/
theorem networkRoot_isSource_support (G : TreeBasedNetwork V) :
    G.support.IsSource (networkRoot G.isBinaryNetwork_digraph) := by
  intro u hu
  have hadj : G.digraph.Adj u (networkRoot G.isBinaryNetwork_digraph) := Or.inl hu
  have hpos : 0 < G.digraph.inDegree (networkRoot G.isBinaryNetwork_digraph) :=
    Digraph.inDegree_pos_iff.mpr ⟨u, hadj⟩
  have h0 : G.digraph.inDegree (networkRoot G.isBinaryNetwork_digraph) = 0 :=
    inDegree_networkRoot G.isBinaryNetwork_digraph
  omega

/-- Every vertex of `G` is reachable from `networkRoot` in `G.support`. -/
theorem reflTransGen_support_networkRoot (G : TreeBasedNetwork V) (v : V) :
    ReflTransGen G.support.Adj (networkRoot G.isBinaryNetwork_digraph) v := by
  have hne : Nonempty V := ⟨networkRoot G.isBinaryNetwork_digraph⟩
  obtain ⟨r, ⟨hrsrc, hreach⟩, hruniq⟩ := G.isRootedTree_support.existsUnique_root
  have hroot_src := networkRoot_isSource_support G
  have hroot_reach := hreach (networkRoot G.isBinaryNetwork_digraph)
  have hr_eq : r = networkRoot G.isBinaryNetwork_digraph := by
    rcases reflTransGen_iff_eq_or_transGen.mp hroot_reach with rfl | htr
    · rfl
    · obtain ⟨w, _, hw⟩ := TransGen.tail'_iff.mp htr
      exact (hroot_src w hw).elim
  exact hr_eq ▸ hreach v

end TreeBasedNetwork

/-- A time-consistent map `τ : V → ℝ` on a tree-based network `G` decreases strictly along every
support edge and is constant across every transfer edge. -/
def IsTimeConsistentMap (G : TreeBasedNetwork V) (τ : V → ℝ) : Prop :=
  (∀ ⦃u v : V⦄, G.support.Adj u v → τ v < τ u) ∧
  (∀ ⦃u v : V⦄, G.transfer.Adj u v → τ u = τ v)

/-- Definitional unfolding of `IsTimeConsistentMap`. -/
lemma isTimeConsistentMap_def (G : TreeBasedNetwork V) (τ : V → ℝ) :
    IsTimeConsistentMap G τ =
      ((∀ ⦃u v : V⦄, G.support.Adj u v → τ v < τ u) ∧
        (∀ ⦃u v : V⦄, G.transfer.Adj u v → τ u = τ v)) := rfl

/-- A tree-based network `G` is time-consistent if it admits a time-consistent map `τ : V → ℝ`. -/
def IsTimeConsistent (G : TreeBasedNetwork V) : Prop :=
  ∃ τ : V → ℝ, IsTimeConsistentMap G τ

/-- Definitional unfolding of `IsTimeConsistent`. -/
lemma isTimeConsistent_def (G : TreeBasedNetwork V) :
    IsTimeConsistent G = ∃ τ : V → ℝ, IsTimeConsistentMap G τ := rfl

end TreeBasedNetworks

section PerfectTransferNetworks

variable {V C : Type*}

/-- A `C`-labeling of a network assigns a finite subset of characters to each vertex. -/
abbrev CharLabeling (V C : Type*) := V → Finset C

/-- The set `V_c(l) = {v ∈ V : c ∈ l(v)}` of vertices possessing character `c` under `l`. -/
def charVerts (l : CharLabeling V C) (c : C) : Set V := {v | c ∈ l v}

/-- Definitional unfolding of `charVerts`. -/
lemma charVerts_def (l : CharLabeling V C) (c : C) : charVerts l c = {v | c ∈ l v} := rfl

/-- Membership characterization for `charVerts`. -/
@[simp, grind =]
theorem mem_charVerts_iff {l : CharLabeling V C} {c : C} {v : V} :
    v ∈ charVerts l c ↔ c ∈ l v := .rfl

/-- The set `V̄_c(l) = V \ V_c(l) = {v ∈ V : c ∉ l(v)}` of vertices lacking character `c`. -/
def charComplVerts (l : CharLabeling V C) (c : C) : Set V := {v | c ∉ l v}

/-- Definitional unfolding of `charComplVerts`. -/
lemma charComplVerts_def (l : CharLabeling V C) (c : C) :
    charComplVerts l c = {v | c ∉ l v} := rfl

/-- Membership characterization for `charComplVerts`. -/
@[grind =]
theorem mem_charComplVerts_iff {l : CharLabeling V C} {c : C} {v : V} :
    v ∈ charComplVerts l c ↔ c ∉ l v := .rfl

/-- `charComplVerts l c` is the set complement of `charVerts l c`. -/
@[simp]
theorem charComplVerts_eq_compl (l : CharLabeling V C) (c : C) :
    charComplVerts l c = (charVerts l c)ᶜ := rfl

/-- A labeling `l` satisfies the no-loss ("never lost once acquired") condition along a digraph `D`
if `l(u) ⊆ l(v)` for every arc `(u, v)` of `D`. -/
def IsNoLoss (D : Digraph V) (l : CharLabeling V C) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → l u ⊆ l v

/-- Definitional unfolding of `IsNoLoss`. -/
lemma isNoLoss_def (D : Digraph V) (l : CharLabeling V C) :
    IsNoLoss D l = ∀ ⦃u v : V⦄, D.Adj u v → l u ⊆ l v := rfl

/-- Along a directed path in `D`, a no-loss labeling is monotone. -/
theorem IsNoLoss.subset_of_reflTransGen {D : Digraph V} {l : CharLabeling V C}
    (h : IsNoLoss D l) {u v : V} (huv : ReflTransGen D.Adj u v) : l u ⊆ l v := by
  induction huv with
  | refl => exact Finset.Subset.rfl
  | tail _ hxy ih => exact ih.trans (h hxy)

/-- Single-origin condition (`\label{def:hgt-explain}`, bullet 3): in the induced subdigraph
`D[S]`, there exists a unique vertex `r ∈ S` that reaches every vertex of `S` in `D[S]`. -/
def HasUniqueOrigin (D : Digraph V) (S : Set V) : Prop :=
  ∃! r : V, ∃ hr : r ∈ S, ∀ (u : V) (hu : u ∈ S), ReflTransGen (D.induce S).Adj ⟨r, hr⟩ ⟨u, hu⟩

/-- Definitional unfolding of `HasUniqueOrigin`. -/
lemma hasUniqueOrigin_def (D : Digraph V) (S : Set V) :
    HasUniqueOrigin D S =
      ∃! r : V, ∃ hr : r ∈ S, ∀ (u : V) (hu : u ∈ S),
        ReflTransGen (D.induce S).Adj ⟨r, hr⟩ ⟨u, hu⟩ := rfl

/-- Definition 1: a `C`-labeling `l` of a tree-based network `G`
explains leaf character assignment `leafChars` if:
1. `l(v) = leafChars(v)` for every leaf `v ∈ L(G)`;
2. `l` is no-loss along support edges `E_S`;
3. for every character `c : C`, `G[V_c(l)]` has a unique origin vertex reaching all of `V_c(l)`. -/
def Explains [Fintype V] (G : TreeBasedNetwork V) (leafChars : V → Finset C)
    (l : CharLabeling V C) : Prop :=
  (∀ v ∈ networkLeaves G.digraph, l v = leafChars v) ∧
  IsNoLoss G.support l ∧
  ∀ c : C, HasUniqueOrigin G.digraph (charVerts l c)

/-- Definitional unfolding of `Explains`. -/
lemma explains_def [Fintype V] (G : TreeBasedNetwork V) (leafChars : V → Finset C)
    (l : CharLabeling V C) :
    Explains G leafChars l =
      ((∀ v ∈ networkLeaves G.digraph, l v = leafChars v) ∧
        IsNoLoss G.support l ∧
        ∀ c : C, HasUniqueOrigin G.digraph (charVerts l c)) := rfl

/-- `(G, leafChars)` is a perfect transfer network (PTN) if there exists a `C`-labeling `l` of `G`
that explains `leafChars`. -/
def IsPTN [Fintype V] (G : TreeBasedNetwork V) (leafChars : V → Finset C) : Prop :=
  ∃ l : CharLabeling V C, Explains G leafChars l

/-- Definitional unfolding of `IsPTN`. -/
lemma isPTN_def [Fintype V] (G : TreeBasedNetwork V) (leafChars : V → Finset C) :
    IsPTN G leafChars = ∃ l : CharLabeling V C, Explains G leafChars l := rfl

/-- Variant of `Explains` stated directly with an `𝒮`-map bijection `σ : L(G) ≃ S` and taxon
character map `traits : S → Finset C`. -/
noncomputable def ExplainsTaxa [Fintype V] {S : Type*} (G : TreeBasedNetwork V)
    (σ : networkLeaves G.digraph ≃ S) (traits : S → Finset C) (l : CharLabeling V C) : Prop := by
  classical
  exact Explains G (fun v ↦ if hv : v ∈ networkLeaves G.digraph then traits (σ ⟨v, hv⟩) else ∅) l

/-- `(G, σ)` is a perfect transfer network for `(S, traits)` if some labeling explains it. -/
def IsPTNTaxa [Fintype V] {S : Type*} (G : TreeBasedNetwork V)
    (σ : networkLeaves G.digraph ≃ S) (traits : S → Finset C) : Prop :=
  ∃ l : CharLabeling V C, ExplainsTaxa G σ traits l

/-- An embedding `ι : W → V` exhibiting a binary tree `T` as the base tree of a tree-based
network `G`: `ι` is injective, maps leaves of `T` onto leaves of `G.support`, preserves ancestor
reachability between `T` and `G.support`, and every vertex of `G` outside `range ι` is a
subdivision node of `G.support`. -/
def IsBaseTreeEmbedding {W : Type*} [Fintype W] [Fintype V]
    (T : Digraph W) (G : TreeBasedNetwork V) (ι : W → V) : Prop :=
  IsBinaryTree T ∧
  Function.Injective ι ∧
  (∀ w : W, w ∈ networkLeaves T ↔ ι w ∈ networkLeaves G.support) ∧
  (∀ x y : W, ReflTransGen T.Adj x y ↔ ReflTransGen G.support.Adj (ι x) (ι y)) ∧
  (∀ v : V, v ∉ Set.range ι → v ∈ subdivisionNodes G.support)

/-- `T` is the base tree of `G` (obtained from `G.support` by suppressing subdivision nodes). -/
def IsBaseTreeOf {W : Type*} [Fintype W] [Fintype V]
    (T : Digraph W) (G : TreeBasedNetwork V) : Prop :=
  ∃ ι : W → V, IsBaseTreeEmbedding T G ι

end PerfectTransferNetworks

end Papers.arxiv_2312_02962
