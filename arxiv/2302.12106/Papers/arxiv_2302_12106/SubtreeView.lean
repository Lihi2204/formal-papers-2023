module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

/-!
# Subtree View of Tree Decompositions

This module formalizes Definition 2.1 and the dual bag construction from
`arXiv:2302.12106v1`:

1. **Vertex subtrees (`vertexSubtree`, `IsSubtreeDecomposition`)**: for each vertex `v` of `G`,
   the induced subgraph `vertexSubtree T B v := (⊤ : T.Subgraph).induce {x : I | v ∈ B x}` on
   the tree `T`, the characterization of tree decompositions via nonempty vertex subtrees and
   intersecting edge subtrees (`isTreeDecomposition_iff_isSubtreeDecomposition`), and the
   groundedness equivalence `(∀ v, v ∈ (vertexSubtree T B v).verts) ↔ ∀ x, x ∈ B x`
   (`forall_mem_verts_vertexSubtree_iff`).
2. **Dual bag construction (`bagsOfSubtrees`)**: recovering a bag family from a collection of
   subtrees of `T` (`isTreeDecomposition_bagsOfSubtrees`,
   `isTreeDecompositionOfWidthLe_bagsOfSubtrees`).

## Main declarations

* `Papers.arxiv_2302_12106.vertexSubtree`, `Papers.arxiv_2302_12106.vertexSubtreeCoeIso`,
  `Papers.arxiv_2302_12106.IsSubtreeDecomposition`,
  `Papers.arxiv_2302_12106.isTreeDecomposition_iff_isSubtreeDecomposition`,
  `Papers.arxiv_2302_12106.bagsOfSubtrees`,
  `Papers.arxiv_2302_12106.isTreeDecomposition_bagsOfSubtrees`,
  `Papers.arxiv_2302_12106.isTreeDecompositionOfWidthLe_bagsOfSubtrees`,
  `Papers.arxiv_2302_12106.forall_mem_verts_vertexSubtree_iff`

## Source correspondence

Corresponds to Section 2 of `arXiv:2302.12106v1`:

* Definition 2.1 — `vertexSubtree`, `vertexSubtree_def`, `verts_vertexSubtree`,
  `adj_vertexSubtree`, `vertexSubtreeCoeIso`, `IsSubtreeDecomposition`,
  `isSubtreeDecomposition_def`, `isSubtreeDecomposition_iff`,
  `isTreeDecomposition_iff_isSubtreeDecomposition`, `bagsOfSubtrees`, `bagsOfSubtrees_def`,
  `mem_bagsOfSubtrees_iff`, `bagsOfSubtrees_vertexSubtree`, `vertexSubtree_bagsOfSubtrees_eq`,
  `isTreeDecomposition_bagsOfSubtrees`, `isTreeDecompositionOfWidthLe_bagsOfSubtrees`,
  `forall_mem_verts_vertexSubtree_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

section SubtreeView

variable {I V : Type*}

/-- For an index graph `T : SimpleGraph I` and bag family `B : I → Set V`, `vertexSubtree T B v` is
the induced subgraph of `T` on the fiber `{x : I | v ∈ B x}` of nodes whose bag contains `v`. -/
def vertexSubtree (T : SimpleGraph I) (B : I → Set V) (v : V) : T.Subgraph :=
  (⊤ : T.Subgraph).induce {x : I | v ∈ B x}

/-- Definitional expansion of `vertexSubtree`. -/
theorem vertexSubtree_def (T : SimpleGraph I) (B : I → Set V) (v : V) :
    vertexSubtree T B v = (⊤ : T.Subgraph).induce {x : I | v ∈ B x} := rfl

@[simp, grind =]
theorem verts_vertexSubtree (T : SimpleGraph I) (B : I → Set V) (v : V) :
    (vertexSubtree T B v).verts = {x : I | v ∈ B x} := rfl

@[simp, grind =]
theorem adj_vertexSubtree (T : SimpleGraph I) (B : I → Set V) (v : V) (x y : I) :
    (vertexSubtree T B v).Adj x y ↔ v ∈ B x ∧ v ∈ B y ∧ T.Adj x y := by
  simp [vertexSubtree_def]

/-- Graph isomorphism between `(vertexSubtree T B v).coe` and `T.induce {x : I | v ∈ B x}`. -/
def vertexSubtreeCoeIso (T : SimpleGraph I) (B : I → Set V) (v : V) :
    (vertexSubtree T B v).coe ≃g T.induce {x : I | v ∈ B x} where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    simp only [Subgraph.coe_adj, adj_vertexSubtree]
    exact ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun h ↦ h.2.2⟩

/-- Subtree formulation of a tree decomposition: `T` is a tree, every vertex fiber
`vertexSubtree T B v` is a (nonempty) subtree of `T`, and adjacent vertices of `G` have
intersecting vertex subtrees in `T`. -/
def IsSubtreeDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (B : I → Set V) : Prop :=
  T.IsTree ∧ (∀ v : V, (vertexSubtree T B v).IsSubtree) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ((vertexSubtree T B u).verts ∩ (vertexSubtree T B v).verts).Nonempty

/-- Definitional expansion of `IsSubtreeDecomposition`. -/
theorem isSubtreeDecomposition_def (G : SimpleGraph V) (T : SimpleGraph I) (B : I → Set V) :
    IsSubtreeDecomposition G T B =
      (T.IsTree ∧ (∀ v : V, (vertexSubtree T B v).IsSubtree) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          ((vertexSubtree T B u).verts ∩ (vertexSubtree T B v).verts).Nonempty) := rfl

@[simp, grind =]
theorem isSubtreeDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I} {B : I → Set V} :
    IsSubtreeDecomposition G T B ↔
      T.IsTree ∧ (∀ v : V, (vertexSubtree T B v).IsSubtree) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          ((vertexSubtree T B u).verts ∩ (vertexSubtree T B v).verts).Nonempty := Iff.rfl

/-- Equivalence between `SimpleGraph.IsTreeDecomposition` and the subtree characterization
`IsSubtreeDecomposition`. -/
theorem isTreeDecomposition_iff_isSubtreeDecomposition {G : SimpleGraph V} {T : SimpleGraph I}
    {B : I → Set V} :
    G.IsTreeDecomposition T B ↔ IsSubtreeDecomposition G T B := by
  rw [isTreeDecomposition_iff, isSubtreeDecomposition_iff]
  constructor
  · rintro ⟨hT, hcov, hadj, hpre⟩
    refine ⟨hT, fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [Subgraph.isSubtree_def, (vertexSubtreeCoeIso T B v).isTree_iff, isTree_iff]
      obtain ⟨x, hx⟩ : ∃ x : I, v ∈ B x := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ v)
      exact ⟨(connected_iff _).mpr ⟨hpre v, ⟨⟨x, hx⟩⟩⟩, hT.isAcyclic.induce _⟩
    · obtain ⟨x, hxu, hxv⟩ := hadj huv
      exact ⟨x, hxu, hxv⟩
  · rintro ⟨hT, hsub, hadj⟩
    refine ⟨hT, ?_, fun u v huv ↦ ?_, fun v ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := (hsub v).nonempty_verts
      exact ⟨x, hx⟩
    · obtain ⟨x, hxu, hxv⟩ := hadj huv
      exact ⟨x, hxu, hxv⟩
    · exact ((vertexSubtreeCoeIso T B v).isTree_iff.mp (hsub v).isTree).connected.preconnected

/-- Dual bag family associated to a collection of subgraphs `F : V → T.Subgraph`, assigning to each
node `x : I` the set `{v : V | x ∈ (F v).verts}` of vertices whose subgraph contains `x`. -/
def bagsOfSubtrees {T : SimpleGraph I} (F : V → T.Subgraph) (x : I) : Set V :=
  {v : V | x ∈ (F v).verts}

/-- Definitional expansion of `bagsOfSubtrees`. -/
theorem bagsOfSubtrees_def {T : SimpleGraph I} (F : V → T.Subgraph) (x : I) :
    bagsOfSubtrees F x = {v : V | x ∈ (F v).verts} := rfl

@[simp, grind =]
theorem mem_bagsOfSubtrees_iff {T : SimpleGraph I} {F : V → T.Subgraph} {x : I} {v : V} :
    v ∈ bagsOfSubtrees F x ↔ x ∈ (F v).verts := Iff.rfl

@[simp]
theorem bagsOfSubtrees_vertexSubtree (T : SimpleGraph I) (B : I → Set V) :
    bagsOfSubtrees (vertexSubtree T B) = B := by
  ext x v
  simp

/-- In a tree `T`, every subtree `F v` is induced by its vertex set and is therefore recovered as
`vertexSubtree T (bagsOfSubtrees F) v`. -/
theorem vertexSubtree_bagsOfSubtrees_eq {T : SimpleGraph I} {F : V → T.Subgraph}
    (hT : T.IsTree) (hF : ∀ v : V, (F v).IsSubtree) (v : V) :
    vertexSubtree T (bagsOfSubtrees F) v = F v := by
  ext x y
  · simp
  · simp only [adj_vertexSubtree, mem_bagsOfSubtrees_iff]
    refine ⟨fun ⟨hx, hy, hadj⟩ ↦ ?_, fun h ↦ ⟨(F v).edge_vert h, (F v).edge_vert h.symm,
      (F v).adj_sub h⟩⟩
    have hle : hT.pathSubgraph x y ≤ F v := hT.pathSubgraph_le_of_isSubtree (hF v) hx hy
    have hp : hadj.toWalk.IsPath := Walk.IsPath.of_adj hadj
    rw [← hT.toSubgraph_eq_pathSubgraph hp, Adj.toSubgraph_toWalk] at hle
    exact hle.2 (by simp)

/-- A family `F : V → T.Subgraph` of subtrees of a tree `T` whose vertex sets meet across every
edge of `G` induces a tree decomposition `(T, bagsOfSubtrees F)` of `G`. -/
theorem isTreeDecomposition_bagsOfSubtrees {G : SimpleGraph V} {T : SimpleGraph I}
    {F : V → T.Subgraph} (hT : T.IsTree) (hF : ∀ v : V, (F v).IsSubtree)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → ((F u).verts ∩ (F v).verts).Nonempty) :
    G.IsTreeDecomposition T (bagsOfSubtrees F) := by
  rw [isTreeDecomposition_iff_isSubtreeDecomposition, isSubtreeDecomposition_iff]
  refine ⟨hT, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [vertexSubtree_bagsOfSubtrees_eq hT hF v]
    exact hF v
  · simpa using hadj huv

/-- Width-bounded form of `isTreeDecomposition_bagsOfSubtrees`: if every node `x : I` lies in at
most `k + 1` subtrees `F v`, then `(T, bagsOfSubtrees F)` has width at most `k`. -/
theorem isTreeDecompositionOfWidthLe_bagsOfSubtrees {G : SimpleGraph V} {T : SimpleGraph I}
    {F : V → T.Subgraph} {k : ℕ} (hT : T.IsTree) (hF : ∀ v : V, (F v).IsSubtree)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → ((F u).verts ∩ (F v).verts).Nonempty)
    (hw : ∀ x : I, {v : V | x ∈ (F v).verts}.Finite ∧ {v : V | x ∈ (F v).verts}.ncard ≤ k + 1) :
    G.IsTreeDecompositionOfWidthLe T (bagsOfSubtrees F) k :=
  isTreeDecompositionOfWidthLe_iff.mpr ⟨isTreeDecomposition_bagsOfSubtrees hT hF hadj, hw⟩

/-- When `T` and `G` share the vertex set `V`, the groundedness condition that every vertex `v`
belongs to its own subtree `vertexSubtree T B v` is equivalent to every bag `B x` containing `x`. -/
theorem forall_mem_verts_vertexSubtree_iff {T : SimpleGraph V} {B : V → Set V} :
    (∀ v : V, v ∈ (vertexSubtree T B v).verts) ↔ ∀ x : V, x ∈ B x := by
  simp

end SubtreeView

end Papers.arxiv_2302_12106

end
