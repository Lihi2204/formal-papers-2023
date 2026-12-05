module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import PaperLib.Probability.BranchingProcess.TreeMeasure

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration

/-!
# Rooted Ordered Trees, Unary-Suppression Skeletons, and Galton–Watson Terminal Tree Law

This module develops the finite rooted ordered tree carrier, unary-suppression skeleton reduction,
and Galton–Watson terminal tree measure infrastructure for Boris Pittel, "Counting subtrees of
the branching process tree by the number of leaves" (`arXiv:2305.03690v1`):

1. **Finite rooted ordered trees**:
   `OrderedTree`, leaf and root-branching constructors `OrderedTree.leaf` and `OrderedTree.node`,
   vertex count `OrderedTree.vertexCount`, out-degree `OrderedTree.outDegree`, leaf finset
   `OrderedTree.leaves`, leaf count `OrderedTree.leafCount`, descendant subtrees
   `OrderedTree.subtreeAt`, subtree leaf-count histogram `OrderedTree.subtreeLeafCount`,
   root-branching recursions, and well-founded structural induction `OrderedTree.induction`.
2. **Unary-suppression skeletons and binary tree invariants**:
   `OrderedTree.skeleton`, leaf-count preservation `OrderedTree.leafCount_skeleton`, absence of
   unary vertices `OrderedTree.outDegree_skeleton_ne_one`, subtree leaf-count multiplicity bound
   `OrderedTree.mul_subtreeLeafCount_le_leafCount_of_outDegree_ne_one`, and the binary vertex-leaf
   relation `OrderedTree.vertexCount_binary_eq`.
3. **Galton–Watson terminal tree law and root-branching disintegration**:
   offspring probabilities `offspringProb` and variance `offspringVariance`, the measurable
   terminal tree map `terminalTreeMap` and pushforward law `terminalTreeLaw`, singleton weight
   identification `terminalTreeLaw_real_singleton`, countable expectation expansion
   `integral_terminalTreeLaw_eq_tsum`, root-branching disintegration
   `integral_terminalTreeLaw_branch`, leaf-count distribution `leafProb`, and conditional random
   subtree leaf distribution `condSubtreeLeafProb`.

## Main declarations

- `Papers.arxiv_2305_03690.OrderedTree`, `Papers.arxiv_2305_03690.OrderedTree.leaf`,
  `Papers.arxiv_2305_03690.OrderedTree.node`, `Papers.arxiv_2305_03690.OrderedTree.vertexCount`,
  `Papers.arxiv_2305_03690.OrderedTree.outDegree`, `Papers.arxiv_2305_03690.OrderedTree.leaves`,
  `Papers.arxiv_2305_03690.OrderedTree.leafCount`,
  `Papers.arxiv_2305_03690.OrderedTree.subtreeAt`,
  `Papers.arxiv_2305_03690.OrderedTree.subtreeLeafCount`,
  `Papers.arxiv_2305_03690.OrderedTree.induction`: finite rooted ordered trees and subtree leaf
  counts.
- `Papers.arxiv_2305_03690.OrderedTree.skeleton`,
  `Papers.arxiv_2305_03690.OrderedTree.leafCount_skeleton`,
  `Papers.arxiv_2305_03690.OrderedTree.outDegree_skeleton_ne_one`,
  `Papers.arxiv_2305_03690.OrderedTree.mul_subtreeLeafCount_le_leafCount_of_outDegree_ne_one`,
  `Papers.arxiv_2305_03690.OrderedTree.mul_subtreeLeafCount_skeleton_le`,
  `Papers.arxiv_2305_03690.OrderedTree.vertexCount_binary_eq`: unary-suppression skeletons and
  subtree multiplicity bounds.
- `Papers.arxiv_2305_03690.offspringProb`, `Papers.arxiv_2305_03690.offspringVariance`,
  `Papers.arxiv_2305_03690.terminalTreeMap`, `Papers.arxiv_2305_03690.terminalTreeLaw`,
  `Papers.arxiv_2305_03690.terminalTreeLaw_real_singleton`,
  `Papers.arxiv_2305_03690.integral_terminalTreeLaw_eq_tsum`,
  `Papers.arxiv_2305_03690.integral_terminalTreeLaw_branch`, `Papers.arxiv_2305_03690.leafProb`,
  `Papers.arxiv_2305_03690.condExpGivenLeaves`,
  `Papers.arxiv_2305_03690.randomSubtreeLeafProb`,
  `Papers.arxiv_2305_03690.condSubtreeLeafProb`: Galton–Watson terminal tree measure,
  root-branching disintegration, and conditioned subtree leaf distribution.

## Source correspondence

- `main.tex`:
  - Introduction and terminal tree distribution: `OrderedTree`, `offspringProb`,
    `offspringVariance`, `terminalTreeMap`, `terminalTreeLaw`, `terminalTreeLaw_real_singleton`,
    `leafProb`, `condExpGivenLeaves`, `randomSubtreeLeafProb`, `condSubtreeLeafProb`.
  - Root-branching decomposition: `OrderedTree.node`, `OrderedTree.vertexCount_node`,
    `OrderedTree.leafCount_node`, `OrderedTree.subtreeLeafCount_node`, `OrderedTree.induction`,
    `integral_terminalTreeLaw_branch`.
  - Binary tree vertex identity and unary-suppression bound $t X(t) \le \ell$:
    `OrderedTree.vertexCount_binary_eq`, `OrderedTree.skeleton`, `OrderedTree.leafCount_skeleton`,
    `OrderedTree.outDegree_skeleton_ne_one`,
    `OrderedTree.mul_subtreeLeafCount_le_leafCount_of_outDegree_ne_one`,
    `OrderedTree.mul_subtreeLeafCount_skeleton_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03690

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Finite rooted ordered trees (`OrderedTree`) -/

section OrderedTreeCore

/-- A finite rooted ordered tree represented by its finite prefix-closed, sibling-closed set of
Ulam–Harris words `vertices : Finset (List ℕ)`. -/
@[ext]
structure OrderedTree where
  /-- The finite set of Ulam–Harris vertices of the tree. -/
  vertices : Finset (List ℕ)
  /-- Proof that `vertices` satisfies the rooted ordered tree axioms. -/
  isTree : ProbabilityTheory.IsRootedOrderedTree vertices

instance instDecidableEqOrderedTree : DecidableEq OrderedTree :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.vertices = T₂.vertices) OrderedTree.ext_iff.symm

instance instCountableOrderedTree : Countable OrderedTree :=
  Function.Injective.countable fun _ _ h ↦ OrderedTree.ext h

instance instMeasurableSpaceOrderedTree : MeasurableSpace OrderedTree := ⊤

instance instMeasurableSingletonClassOrderedTree : MeasurableSingletonClass OrderedTree :=
  ⟨fun _ ↦ trivial⟩

/-- Any descendant subtree of a rooted ordered tree is again a rooted ordered tree. -/
theorem treeSubtree_isRootedOrderedTree {V : Finset (List ℕ)}
    (hV : ProbabilityTheory.IsRootedOrderedTree V) {v : List ℕ} (hv : v ∈ V) :
    ProbabilityTheory.IsRootedOrderedTree (ProbabilityTheory.treeSubtree V v) :=
  hV.treeSubtree hv

private lemma isRootedOrderedTree_singleton_nil :
    ProbabilityTheory.IsRootedOrderedTree ({[]} : Finset (List ℕ)) := by
  refine ⟨Finset.mem_singleton_self _, fun u v huv hv ↦ ?_, fun u i j hj _ ↦ ?_⟩
  · rw [Finset.mem_singleton] at hv ⊢; subst hv; simpa using huv
  · rw [Finset.mem_singleton] at hj; simp at hj

/-- The root-only ordered tree `{[]}` consisting of a single leaf vertex. -/
def OrderedTree.leaf : OrderedTree where
  vertices := {[]}
  isTree := by exact isRootedOrderedTree_singleton_nil

@[simp, grind =]
theorem OrderedTree.vertices_leaf : OrderedTree.leaf.vertices = {[]} := rfl

/-- The ordered tree formed by joining `k` child subtrees `children 0, ..., children (k - 1)`
under the root `[]`. -/
def OrderedTree.node (k : ℕ) (children : Fin k → OrderedTree) : OrderedTree where
  vertices := ProbabilityTheory.treeBranch k (fun i ↦ (children i).vertices)
  isTree := by
    exact ProbabilityTheory.IsRootedOrderedTree.treeBranch fun i ↦ (children i).isTree

@[simp, grind =]
theorem OrderedTree.vertices_node (k : ℕ) (children : Fin k → OrderedTree) :
    (OrderedTree.node k children).vertices =
      ProbabilityTheory.treeBranch k (fun i ↦ (children i).vertices) := rfl

@[simp, grind =]
theorem OrderedTree.node_zero (children : Fin 0 → OrderedTree) :
    OrderedTree.node 0 children = OrderedTree.leaf := by
  ext w
  simp [ProbabilityTheory.treeBranch_def]

/-- Total number of vertices $V(T) = |\mathcal{V}(T)|$ of a finite rooted ordered tree $T$. -/
def OrderedTree.vertexCount (T : OrderedTree) : ℕ :=
  T.vertices.card

/-- Definitional unfolding of `OrderedTree.vertexCount`. -/
theorem OrderedTree.vertexCount_def (T : OrderedTree) :
    T.vertexCount = T.vertices.card := rfl

@[simp, grind =]
theorem OrderedTree.vertexCount_leaf : OrderedTree.leaf.vertexCount = 1 := rfl

/-- Every finite rooted ordered tree has at least one vertex (its root). -/
theorem OrderedTree.vertexCount_pos (T : OrderedTree) : 1 ≤ T.vertexCount :=
  Finset.card_pos.mpr ⟨[], T.isTree.1⟩

/-- Out-degree $d(u, T)$ (number of immediate children) of a vertex $u$ in $T$. -/
def OrderedTree.outDegree (T : OrderedTree) (u : List ℕ) : ℕ :=
  ProbabilityTheory.treeOffspringCount T.vertices u

/-- Definitional unfolding of `OrderedTree.outDegree`. -/
theorem OrderedTree.outDegree_def (T : OrderedTree) (u : List ℕ) :
    T.outDegree u = ProbabilityTheory.treeOffspringCount T.vertices u := rfl

@[simp, grind =]
theorem OrderedTree.outDegree_leaf (u : List ℕ) : OrderedTree.leaf.outDegree u = 0 := by
  have hempty : ProbabilityTheory.treeChildIndices ({[]} : Finset (List ℕ)) u = ∅ := by
    ext j; simp [ProbabilityTheory.mem_treeChildIndices_iff]
  rw [OrderedTree.outDegree_def, OrderedTree.vertices_leaf,
    ProbabilityTheory.treeOffspringCount_apply, hempty, Finset.card_empty]

/-- In a rooted ordered tree `T`, the `j`-th child `u ++ [j]` belongs to `T.vertices` if and
only if `j < T.outDegree u`. -/
theorem OrderedTree.snoc_mem_iff_lt_outDegree (T : OrderedTree) {u : List ℕ} {j : ℕ} :
    u ++ [j] ∈ T.vertices ↔ j < T.outDegree u :=
  T.isTree.snoc_mem_iff_lt_treeOffspringCount

/-- Any word outside `T.vertices` has out-degree `0`. -/
theorem OrderedTree.outDegree_eq_zero_of_notMem (T : OrderedTree) {u : List ℕ}
    (hu : u ∉ T.vertices) : T.outDegree u = 0 := by
  by_contra hne
  exact hu (T.isTree.2.1 ⟨[0], rfl⟩ ((T.snoc_mem_iff_lt_outDegree).mpr (Nat.pos_of_ne_zero hne)))

@[simp, grind =]
theorem OrderedTree.outDegree_node_nil (k : ℕ) (F : Fin k → OrderedTree) :
    (OrderedTree.node k F).outDegree [] = k := by
  have h : ProbabilityTheory.treeChildIndices (OrderedTree.node k F).vertices [] =
      Finset.range k := by
    ext j
    rw [ProbabilityTheory.mem_treeChildIndices_iff, OrderedTree.vertices_node,
      List.nil_append, ProbabilityTheory.cons_mem_treeBranch_iff, Finset.mem_range]
    exact ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, (F ⟨j, hj⟩).isTree.1⟩⟩
  rw [OrderedTree.outDegree_def, ProbabilityTheory.treeOffspringCount_apply, h, Finset.card_range]

@[simp, grind =]
theorem OrderedTree.outDegree_node_cons (k : ℕ) (F : Fin k → OrderedTree) (i : Fin k)
    (w : List ℕ) :
    (OrderedTree.node k F).outDegree ((i : ℕ) :: w) = (F i).outDegree w := by
  simp only [OrderedTree.outDegree_def, ProbabilityTheory.treeOffspringCount_apply]
  congr 1; ext j; simp [ProbabilityTheory.mem_treeChildIndices_iff]

/-- The finite set of leaves (vertices with out-degree `0`) of `T`. -/
def OrderedTree.leaves (T : OrderedTree) : Finset (List ℕ) :=
  T.vertices.filter fun u ↦ T.outDegree u = 0

/-- Definitional unfolding of `OrderedTree.leaves`. -/
theorem OrderedTree.leaves_def (T : OrderedTree) :
    T.leaves = T.vertices.filter fun u ↦ T.outDegree u = 0 := rfl

@[simp, grind =]
theorem OrderedTree.mem_leaves_iff {T : OrderedTree} {u : List ℕ} :
    u ∈ T.leaves ↔ u ∈ T.vertices ∧ T.outDegree u = 0 :=
  Finset.mem_filter

@[simp, grind =]
theorem OrderedTree.leaves_leaf : OrderedTree.leaf.leaves = {[]} := by ext u; simp

/-- Total number of leaves $L_T = |\mathrm{leaves}(T)|$ of a finite rooted ordered tree $T$. -/
def OrderedTree.leafCount (T : OrderedTree) : ℕ :=
  T.leaves.card

/-- Definitional unfolding of `OrderedTree.leafCount`. -/
theorem OrderedTree.leafCount_def (T : OrderedTree) :
    T.leafCount = T.leaves.card := rfl

@[simp, grind =]
theorem OrderedTree.leafCount_leaf : OrderedTree.leaf.leafCount = 1 := by
  rw [OrderedTree.leafCount_def, OrderedTree.leaves_leaf, Finset.card_singleton]

/-- Every finite rooted ordered tree has at least one leaf (any vertex of maximum depth). -/
theorem OrderedTree.leafCount_pos (T : OrderedTree) : 1 ≤ T.leafCount := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image T.vertices List.length ⟨[], T.isTree.1⟩
  refine Finset.card_pos.mpr ⟨u, OrderedTree.mem_leaves_iff.mpr ⟨hu, ?_⟩⟩
  by_contra hne
  have hlen := hmax (u ++ [0]) ((T.snoc_mem_iff_lt_outDegree).mpr (Nat.pos_of_ne_zero hne))
  simp at hlen

/-- The number of leaves of `T` does not exceed its total vertex count. -/
theorem OrderedTree.leafCount_le_vertexCount (T : OrderedTree) :
    T.leafCount ≤ T.vertexCount :=
  Finset.card_filter_le _ _

/-- The full descendant subtree $T_v$ rooted at vertex $v$, defaulting to `OrderedTree.leaf` when
$v \notin \mathcal{V}(T)$. -/
def OrderedTree.subtreeAt (T : OrderedTree) (v : List ℕ) : OrderedTree :=
  if hv : v ∈ T.vertices then
    ⟨ProbabilityTheory.treeSubtree T.vertices v,
      by exact treeSubtree_isRootedOrderedTree T.isTree hv⟩
  else
    OrderedTree.leaf

/-- Definitional unfolding of `OrderedTree.subtreeAt`. -/
theorem OrderedTree.subtreeAt_def (T : OrderedTree) (v : List ℕ) :
    T.subtreeAt v =
      if hv : v ∈ T.vertices then
        ⟨ProbabilityTheory.treeSubtree T.vertices v,
          by exact treeSubtree_isRootedOrderedTree T.isTree hv⟩
      else
        OrderedTree.leaf := rfl

@[simp, grind =]
theorem OrderedTree.vertices_subtreeAt_of_mem {T : OrderedTree} {v : List ℕ}
    (hv : v ∈ T.vertices) :
    (T.subtreeAt v).vertices = ProbabilityTheory.treeSubtree T.vertices v := by
  rw [OrderedTree.subtreeAt_def]; split_ifs; rfl

/-- Outside `T.vertices`, `T.subtreeAt v` defaults to `OrderedTree.leaf`. -/
theorem OrderedTree.subtreeAt_of_notMem {T : OrderedTree} {v : List ℕ}
    (hv : v ∉ T.vertices) :
    T.subtreeAt v = OrderedTree.leaf := by
  rw [OrderedTree.subtreeAt_def]; split_ifs; rfl

@[simp, grind =]
theorem OrderedTree.subtreeAt_nil (T : OrderedTree) :
    T.subtreeAt [] = T := by
  ext w
  rw [OrderedTree.vertices_subtreeAt_of_mem T.isTree.1,
    ProbabilityTheory.mem_treeSubtree_iff T.isTree.1, List.nil_append]

@[simp, grind =]
theorem OrderedTree.subtreeAt_node_cons (k : ℕ) (F : Fin k → OrderedTree) (j : ℕ)
    (w : List ℕ) :
    (OrderedTree.node k F).subtreeAt (j :: w) =
      if hj : j < k then (F ⟨j, hj⟩).subtreeAt w else OrderedTree.leaf := by
  split_ifs with hj
  · by_cases hw : w ∈ (F ⟨j, hj⟩).vertices
    · have hmem : j :: w ∈ (OrderedTree.node k F).vertices :=
        (OrderedTree.vertices_node k F) ▸
          ProbabilityTheory.cons_mem_treeBranch_iff.mpr ⟨hj, hw⟩
      ext z
      rw [OrderedTree.vertices_subtreeAt_of_mem hmem,
        ProbabilityTheory.mem_treeSubtree_iff hmem, OrderedTree.vertices_node,
        List.cons_append, ProbabilityTheory.cons_mem_treeBranch_iff,
        OrderedTree.vertices_subtreeAt_of_mem hw, ProbabilityTheory.mem_treeSubtree_iff hw]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hj, hz⟩⟩
    · have hnot : j :: w ∉ (OrderedTree.node k F).vertices := by
        rw [OrderedTree.vertices_node, ProbabilityTheory.cons_mem_treeBranch_iff]
        rintro ⟨_, hw'⟩; exact hw hw'
      rw [OrderedTree.subtreeAt_of_notMem hnot, OrderedTree.subtreeAt_of_notMem hw]
  · have hnot : j :: w ∉ (OrderedTree.node k F).vertices := by
      rw [OrderedTree.vertices_node, ProbabilityTheory.cons_mem_treeBranch_iff]
      rintro ⟨hj', _⟩; exact hj hj'
    exact OrderedTree.subtreeAt_of_notMem hnot

@[grind =]
theorem OrderedTree.subtreeAt_node_singleton (k : ℕ) (F : Fin k → OrderedTree) (i : Fin k) :
    (OrderedTree.node k F).subtreeAt [(i : ℕ)] = F i := by
  rw [OrderedTree.subtreeAt_node_cons]
  split_ifs with h
  · rw [Fin.eta, OrderedTree.subtreeAt_nil]
  · exact absurd i.isLt h

private lemma outDegree_subtreeAt_of_mem {T : OrderedTree} {v : List ℕ} (hv : v ∈ T.vertices)
    (w : List ℕ) :
    (T.subtreeAt v).outDegree w = T.outDegree (v ++ w) := by
  have hlt : ∀ j : ℕ, j < (T.subtreeAt v).outDegree w ↔ j < T.outDegree (v ++ w) := fun j ↦ by
    rw [← (T.subtreeAt v).snoc_mem_iff_lt_outDegree,
      OrderedTree.vertices_subtreeAt_of_mem hv, ProbabilityTheory.mem_treeSubtree_iff hv,
      ← List.append_assoc, T.snoc_mem_iff_lt_outDegree]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl _ ((hlt _).mpr h)
  · exact lt_irrefl _ ((hlt _).mp h)

private lemma leafCount_subtreeAt_le (T : OrderedTree) (v : List ℕ) :
    (T.subtreeAt v).leafCount ≤ T.leafCount := by
  by_cases hv : v ∈ T.vertices
  · rw [OrderedTree.leafCount_def, OrderedTree.leafCount_def]
    refine Finset.card_le_card_of_injOn (fun w ↦ v ++ w) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ List.append_cancel_left h)
    rw [Finset.mem_coe, OrderedTree.mem_leaves_iff,
      OrderedTree.vertices_subtreeAt_of_mem hv,
      ProbabilityTheory.mem_treeSubtree_iff hv, outDegree_subtreeAt_of_mem hv] at hw
    exact Finset.mem_coe.mpr (OrderedTree.mem_leaves_iff.mpr hw)
  · rw [OrderedTree.subtreeAt_of_notMem hv, OrderedTree.leafCount_leaf]
    exact T.leafCount_pos

/-- Number of vertices $v \in \mathcal{V}(T)$ whose descendant subtree $T_v$ has exactly $t$
leaves ($X_T(t)$). -/
def OrderedTree.subtreeLeafCount (T : OrderedTree) (t : ℕ) : ℕ :=
  (T.vertices.filter fun v ↦ (T.subtreeAt v).leafCount = t).card

/-- Definitional unfolding of `OrderedTree.subtreeLeafCount`. -/
theorem OrderedTree.subtreeLeafCount_def (T : OrderedTree) (t : ℕ) :
    T.subtreeLeafCount t =
      (T.vertices.filter fun v ↦ (T.subtreeAt v).leafCount = t).card := rfl

private lemma subtreeLeafCount_le_vertexCount (T : OrderedTree) (t : ℕ) :
    T.subtreeLeafCount t ≤ T.vertexCount :=
  Finset.card_filter_le _ _

/-- For `t = 0`, `T.subtreeLeafCount t = 0` because every subtree has at least one leaf. -/
theorem OrderedTree.subtreeLeafCount_eq_zero_of_lt (T : OrderedTree) {t : ℕ} (ht : t = 0) :
    T.subtreeLeafCount t = 0 := by
  subst ht
  rw [OrderedTree.subtreeLeafCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ h0
  have hpos := (T.subtreeAt v).leafCount_pos
  omega

/-- For `t > T.leafCount`, `T.subtreeLeafCount t = 0` because no subtree has more leaves than
`T`. -/
theorem OrderedTree.subtreeLeafCount_eq_zero_of_gt (T : OrderedTree) {t : ℕ}
    (ht : T.leafCount < t) :
    T.subtreeLeafCount t = 0 := by
  rw [OrderedTree.subtreeLeafCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hvt
  have hle := leafCount_subtreeAt_le T v
  omega

/-- Partitioning vertices by the leaf count of their descendant subtrees yields
$\sum_{t=1}^{L_T} X_T(t) = V(T)$. -/
theorem OrderedTree.sum_subtreeLeafCount_eq_vertexCount (T : OrderedTree) :
    ∑ t ∈ Finset.Icc 1 T.leafCount, T.subtreeLeafCount t = T.vertexCount := by
  have hmaps : ∀ v ∈ T.vertices, (T.subtreeAt v).leafCount ∈ Finset.Icc 1 T.leafCount :=
    fun v _ ↦ Finset.mem_Icc.mpr ⟨(T.subtreeAt v).leafCount_pos, leafCount_subtreeAt_le T v⟩
  simpa only [OrderedTree.subtreeLeafCount_def, OrderedTree.vertexCount_def] using
    (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- Infinite-sum form $\sum_{t=0}^\infty X_T(t) = V(T)$ of the subtree leaf-count partition. -/
theorem OrderedTree.tsum_subtreeLeafCount_eq_vertexCount (T : OrderedTree) :
    ∑' t : ℕ, T.subtreeLeafCount t = T.vertexCount := by
  rw [tsum_eq_sum (s := Finset.Icc 1 T.leafCount), T.sum_subtreeLeafCount_eq_vertexCount]
  intro t ht
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht0 | htl
  · exact T.subtreeLeafCount_eq_zero_of_lt (by omega)
  · exact T.subtreeLeafCount_eq_zero_of_gt htl

private lemma mem_node_vertices_iff {k : ℕ} {F : Fin k → OrderedTree} {w : List ℕ} :
    w ∈ (OrderedTree.node k F).vertices ↔
      w = [] ∨ ∃ i : Fin k, ∃ u ∈ (F i).vertices, w = (i : ℕ) :: u := by
  cases w with
  | nil => rw [OrderedTree.vertices_node, ProbabilityTheory.treeBranch_def]; simp
  | cons j u =>
    rw [OrderedTree.vertices_node, ProbabilityTheory.cons_mem_treeBranch_iff]
    simp only [reduceCtorEq, List.cons.injEq, false_or]
    refine ⟨fun ⟨hj, hu⟩ ↦ ⟨⟨j, hj⟩, u, hu, rfl, rfl⟩, ?_⟩
    rintro ⟨i, u', hu', rfl, rfl⟩; exact ⟨i.isLt, hu'⟩

private lemma node_vertices_eq_insert_biUnion (k : ℕ) (F : Fin k → OrderedTree) :
    (OrderedTree.node k F).vertices =
      insert [] ((Finset.univ : Finset (Fin k)).biUnion fun i ↦
        (F i).vertices.image (fun u ↦ (i : ℕ) :: u)) := by
  ext w
  rw [mem_node_vertices_iff, Finset.mem_insert, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Finset.mem_image]
  exact or_congr_right
    ⟨fun ⟨i, u, hu, hw⟩ ↦ ⟨i, u, hu, hw.symm⟩, fun ⟨i, u, hu, hw⟩ ↦ ⟨i, u, hu, hw.symm⟩⟩

private lemma pairwiseDisjoint_cons_image (k : ℕ) (S : Fin k → Finset (List ℕ)) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
      (fun i ↦ (S i).image (fun u ↦ (i : ℕ) :: u)) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
  rw [Finset.mem_image] at hw₁ hw₂
  rcases hw₁ with ⟨u₁, _, rfl⟩; rcases hw₂ with ⟨u₂, _, heq⟩
  exact Fin.ext (List.cons.inj heq).1.symm

/-- Root-branching identity for vertex count:
$V(\mathrm{node}(k, F)) = 1 + \sum_{i=0}^{k-1} V(F_i)$. -/
theorem OrderedTree.vertexCount_node (k : ℕ) (F : Fin k → OrderedTree) :
    (OrderedTree.node k F).vertexCount = 1 + ∑ i : Fin k, (F i).vertexCount := by
  rw [OrderedTree.vertexCount_def, node_vertices_eq_insert_biUnion,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_biUnion (pairwiseDisjoint_cons_image k fun i ↦ (F i).vertices), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_image_of_injective _ List.cons_injective, OrderedTree.vertexCount_def]

/-- Root-branching identity for leaf count:
$L_{\mathrm{node}(k, F)} = 1$ if $k = 0$, and $\sum_{i=0}^{k-1} L_{F_i}$ otherwise. -/
theorem OrderedTree.leafCount_node (k : ℕ) (F : Fin k → OrderedTree) :
    (OrderedTree.node k F).leafCount = if k = 0 then 1 else ∑ i : Fin k, (F i).leafCount := by
  split_ifs with hk
  · subst hk; rw [OrderedTree.node_zero, OrderedTree.leafCount_leaf]
  · have hleaves : (OrderedTree.node k F).leaves =
        (Finset.univ : Finset (Fin k)).biUnion fun i ↦
          (F i).leaves.image (fun u ↦ (i : ℕ) :: u) := by
      ext w
      rw [OrderedTree.mem_leaves_iff, mem_node_vertices_iff, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_image, OrderedTree.mem_leaves_iff]
      constructor
      · rintro ⟨rfl | ⟨i, u, hu, rfl⟩, hdeg⟩
        · rw [OrderedTree.outDegree_node_nil] at hdeg; exact (hk hdeg).elim
        · rw [OrderedTree.outDegree_node_cons] at hdeg; exact ⟨i, u, ⟨hu, hdeg⟩, rfl⟩
      · rintro ⟨i, u, ⟨hu, hdeg⟩, rfl⟩
        refine ⟨Or.inr ⟨i, u, hu, rfl⟩, ?_⟩
        rwa [OrderedTree.outDegree_node_cons]
    rw [OrderedTree.leafCount_def, hleaves,
      Finset.card_biUnion (pairwiseDisjoint_cons_image k fun i ↦ (F i).leaves)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ List.cons_injective, OrderedTree.leafCount_def]

/-- Root-branching identity for subtree leaf counts:
$X_{\mathrm{node}(k, F)}(t) = \mathbf{1}_{\{L_{\mathrm{node}(k, F)} = t\}} +
\sum_{i=0}^{k-1} X_{F_i}(t)$. -/
theorem OrderedTree.subtreeLeafCount_node (k : ℕ) (F : Fin k → OrderedTree) (t : ℕ) :
    (OrderedTree.node k F).subtreeLeafCount t =
      (if (OrderedTree.node k F).leafCount = t then 1 else 0) +
        ∑ i : Fin k, (F i).subtreeLeafCount t := by
  classical
  let P : List ℕ → Prop := fun v ↦ ((OrderedTree.node k F).subtreeAt v).leafCount = t
  have hfilter : (OrderedTree.node k F).vertices.filter P =
      (if P [] then {[]} else ∅) ∪
        (Finset.univ : Finset (Fin k)).biUnion fun i ↦
          ((F i).vertices.filter fun u ↦ ((F i).subtreeAt u).leafCount = t).image
            (fun u ↦ (i : ℕ) :: u) := by
    ext w
    rw [Finset.mem_filter, mem_node_vertices_iff, Finset.mem_union, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨rfl | ⟨i, u, hu, rfl⟩, hP⟩
      · exact Or.inl (by simp [hP])
      · refine Or.inr ⟨i, u, ⟨hu, ?_⟩, rfl⟩
        simpa [P, OrderedTree.subtreeAt_node_cons, Fin.eta] using hP
    · rintro (h0 | ⟨i, u, ⟨hu, hPu⟩, rfl⟩)
      · split_ifs at h0 with hP
        · rw [Finset.mem_singleton] at h0; subst h0; exact ⟨Or.inl rfl, hP⟩
        · simp at h0
      · refine ⟨Or.inr ⟨i, u, hu, rfl⟩, ?_⟩
        simpa [P, OrderedTree.subtreeAt_node_cons, Fin.eta] using hPu
  have hdisj : Disjoint (if P [] then ({[]} : Finset (List ℕ)) else ∅)
      ((Finset.univ : Finset (Fin k)).biUnion fun i ↦
        ((F i).vertices.filter fun u ↦ ((F i).subtreeAt u).leafCount = t).image
          (fun u ↦ (i : ℕ) :: u)) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hw_nil : w = [] := by
      split_ifs at hw₁
      exacts [Finset.mem_singleton.mp hw₁, by simp at hw₁]
    subst hw_nil; simp at hw₂
  rw [OrderedTree.subtreeLeafCount_def, hfilter, Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion (pairwiseDisjoint_cons_image k _)]
  congr 1
  · dsimp [P]; rw [OrderedTree.subtreeAt_nil]; split_ifs <;> simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ List.cons_injective, OrderedTree.subtreeLeafCount_def]

/-- A finite rooted ordered tree whose root has out-degree `0` equals `OrderedTree.leaf`. -/
theorem OrderedTree.eq_leaf_of_outDegree_nil_eq_zero {T : OrderedTree}
    (h0 : T.outDegree [] = 0) : T = OrderedTree.leaf := by
  ext w
  rw [OrderedTree.vertices_leaf, Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ T.isTree.1⟩
  cases w with
  | nil => rfl
  | cons j u =>
    have hj : ([] : List ℕ) ++ [j] ∈ T.vertices := T.isTree.2.1 ⟨u, rfl⟩ hw
    have hlt := (T.snoc_mem_iff_lt_outDegree).mp hj
    omega

/-- Any finite rooted ordered tree decomposes at its root into `OrderedTree.node` applied to its
immediate child subtrees. -/
theorem OrderedTree.eq_node_subtreeAt_of_eq {T : OrderedTree} {k : ℕ}
    (hk : T.outDegree [] = k) :
    T = OrderedTree.node k (fun i : Fin k ↦ T.subtreeAt [(i : ℕ)]) := by
  ext w
  cases w with
  | nil => rw [OrderedTree.vertices_node, ProbabilityTheory.treeBranch_def]; simp [T.isTree.1]
  | cons j u =>
    rw [OrderedTree.vertices_node, ProbabilityTheory.cons_mem_treeBranch_iff]
    constructor
    · intro hju
      have hj_mem : ([j] : List ℕ) ∈ T.vertices := T.isTree.2.1 ⟨u, rfl⟩ hju
      have hj : j < k := hk ▸ (T.snoc_mem_iff_lt_outDegree).mp hj_mem
      refine ⟨hj, ?_⟩
      rw [OrderedTree.vertices_subtreeAt_of_mem hj_mem,
        ProbabilityTheory.mem_treeSubtree_iff hj_mem, List.singleton_append]
      exact hju
    · rintro ⟨hj, hu⟩
      have hj_mem : ([j] : List ℕ) ∈ T.vertices := (T.snoc_mem_iff_lt_outDegree).mpr (hk ▸ hj)
      rw [OrderedTree.vertices_subtreeAt_of_mem hj_mem,
        ProbabilityTheory.mem_treeSubtree_iff hj_mem, List.singleton_append] at hu
      exact hu

private lemma vertexCount_subtreeAt_singleton_lt (T : OrderedTree) {j : ℕ}
    (hj : j < T.outDegree []) :
    (T.subtreeAt [j]).vertexCount < T.vertexCount := by
  have hj_mem : [j] ∈ T.vertices := (T.snoc_mem_iff_lt_outDegree).mpr hj
  have hsub : (T.subtreeAt [j]).vertices.image (fun w ↦ j :: w) ⊆ T.vertices.erase [] := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨w, hw, rfl⟩
    rw [OrderedTree.vertices_subtreeAt_of_mem hj_mem,
      ProbabilityTheory.mem_treeSubtree_iff hj_mem, List.singleton_append] at hw
    exact Finset.mem_erase.mpr ⟨List.cons_ne_nil j w, hw⟩
  have hcard : (T.subtreeAt [j]).vertexCount ≤ (T.vertices.erase []).card := by
    rw [OrderedTree.vertexCount_def,
      ← Finset.card_image_of_injective (T.subtreeAt [j]).vertices List.cons_injective]
    exact Finset.card_le_card hsub
  have herase : (T.vertices.erase []).card = T.vertexCount - 1 :=
    Finset.card_erase_of_mem T.isTree.1
  have hpos := T.vertexCount_pos
  omega

/-- Well-founded structural induction principle on `OrderedTree`, reducing `T` either to
`OrderedTree.leaf` or to `OrderedTree.node k F` with smaller child subtrees `F i`. -/
def OrderedTree.induction {motive : OrderedTree → Sort*}
    (T : OrderedTree)
    (leaf : motive OrderedTree.leaf)
    (node : ∀ (k : ℕ) (F : Fin k → OrderedTree),
      (∀ i : Fin k, motive (F i)) → motive (OrderedTree.node k F)) :
    motive T :=
  if h0 : T.outDegree [] = 0 then
    have hT : T = OrderedTree.leaf := OrderedTree.eq_leaf_of_outDegree_nil_eq_zero h0
    hT.symm ▸ leaf
  else
    have hT : T = OrderedTree.node (T.outDegree [])
        (fun i : Fin (T.outDegree []) ↦ T.subtreeAt [(i : ℕ)]) :=
      OrderedTree.eq_node_subtreeAt_of_eq rfl
    have ih : ∀ i : Fin (T.outDegree []), motive (T.subtreeAt [(i : ℕ)]) :=
      fun i ↦ (T.subtreeAt [(i : ℕ)]).induction leaf node
    hT.symm ▸ node (T.outDegree []) (fun i : Fin (T.outDegree []) ↦ T.subtreeAt [(i : ℕ)]) ih
termination_by T.vertexCount
decreasing_by
  exact vertexCount_subtreeAt_singleton_lt T i.isLt

private lemma node_succ_injective :
    Function.Injective (fun p : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
      OrderedTree.node (p.1 + 1) p.2) := by
  rintro ⟨j₁, F₁⟩ ⟨j₂, F₂⟩ heq
  have hdeg : j₁ + 1 = j₂ + 1 := by
    simpa [OrderedTree.outDegree_node_nil] using
      congrArg (fun T : OrderedTree ↦ T.outDegree []) heq
  obtain rfl : j₁ = j₂ := Nat.succ.inj hdeg
  congr 1
  funext i
  have hsub := congrArg (fun T : OrderedTree ↦ T.subtreeAt [(i : ℕ)]) heq
  simpa [OrderedTree.subtreeAt_node_cons, i.isLt] using hsub

end OrderedTreeCore

/-! ### 2. Unary-suppression skeletons and binary tree invariants -/

section SkeletonAndBinary

/-- The unary-suppression skeleton of `T`, obtained by contracting every vertex of out-degree `1`
to its unique child while preserving the root leaf and all vertices of out-degree `≥ 2`. -/
def OrderedTree.skeleton (T : OrderedTree) : OrderedTree :=
  if _h0 : T.outDegree [] = 0 then
    OrderedTree.leaf
  else if _h1 : T.outDegree [] = 1 then
    (T.subtreeAt [0]).skeleton
  else
    OrderedTree.node (T.outDegree []) fun i : Fin (T.outDegree []) ↦
      (T.subtreeAt [(i : ℕ)]).skeleton
termination_by T.vertexCount
decreasing_by
  · exact vertexCount_subtreeAt_singleton_lt T (by omega)
  · exact vertexCount_subtreeAt_singleton_lt T i.isLt

@[simp, grind =]
theorem OrderedTree.skeleton_leaf :
    OrderedTree.leaf.skeleton = OrderedTree.leaf := by
  rw [OrderedTree.skeleton]; simp

@[grind =]
theorem OrderedTree.skeleton_node_zero (F : Fin 0 → OrderedTree) :
    (OrderedTree.node 0 F).skeleton = OrderedTree.leaf := by
  rw [OrderedTree.node_zero, OrderedTree.skeleton_leaf]

@[simp, grind =]
theorem OrderedTree.skeleton_node_one (F : Fin 1 → OrderedTree) :
    (OrderedTree.node 1 F).skeleton = (F 0).skeleton := by
  rw [OrderedTree.skeleton]; simp

private lemma node_congr_deg {k m : ℕ} (h : k = m) (F : Fin k → OrderedTree)
    (G : Fin m → OrderedTree) (hFG : ∀ i : Fin k, F i = G ⟨i, h ▸ i.isLt⟩) :
    OrderedTree.node k F = OrderedTree.node m G := by
  subst h; congr 1; funext i; exact hFG i

@[simp, grind =]
theorem OrderedTree.skeleton_node_add_two (k : ℕ) (F : Fin (k + 2) → OrderedTree) :
    (OrderedTree.node (k + 2) F).skeleton =
      OrderedTree.node (k + 2) (fun i ↦ (F i).skeleton) := by
  rw [OrderedTree.skeleton]
  split_ifs with h0 h1
  · rw [OrderedTree.outDegree_node_nil] at h0; omega
  · rw [OrderedTree.outDegree_node_nil] at h1; omega
  · refine node_congr_deg (OrderedTree.outDegree_node_nil (k + 2) F) _ _ fun i ↦ ?_
    have hi : (i : ℕ) < k + 2 :=
      Nat.lt_of_lt_of_eq i.isLt (OrderedTree.outDegree_node_nil (k + 2) F)
    let j : Fin (k + 2) := ⟨i, hi⟩
    have hij : ([(i : ℕ)] : List ℕ) = [(j : ℕ)] := rfl
    rw [hij, OrderedTree.subtreeAt_node_singleton]

/-- Suppressing unary vertices preserves the total number of leaves:
$L_{\mathrm{skeleton}(T)} = L_T$. -/
theorem OrderedTree.leafCount_skeleton (T : OrderedTree) :
    T.skeleton.leafCount = T.leafCount := by
  induction T using OrderedTree.induction with
  | leaf => rw [OrderedTree.skeleton_leaf]
  | node k F ih =>
    rcases k with _ | _ | k
    · simp
    · simp [ih 0, OrderedTree.leafCount_node]
    · have hne : k + 2 ≠ 0 := Nat.succ_ne_zero _
      simp only [OrderedTree.skeleton_node_add_two, OrderedTree.leafCount_node, hne, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ ↦ ih i

/-- No vertex of `T.skeleton` has out-degree equal to `1`. -/
theorem OrderedTree.outDegree_skeleton_ne_one (T : OrderedTree) (u : List ℕ) :
    T.skeleton.outDegree u ≠ 1 := by
  induction T using OrderedTree.induction generalizing u with
  | leaf => simp
  | node k F ih =>
    rcases k with _ | _ | k
    · simp
    · rw [OrderedTree.skeleton_node_one]; exact ih 0 u
    · rw [OrderedTree.skeleton_node_add_two]
      cases u with
      | nil => rw [OrderedTree.outDegree_node_nil]; omega
      | cons j w =>
        by_cases hj : j < k + 2
        · exact (OrderedTree.outDegree_node_cons (k + 2) (fun i ↦ (F i).skeleton)
            ⟨j, hj⟩ w) ▸ ih ⟨j, hj⟩ w
        · have hnot : j :: w ∉
              (OrderedTree.node (k + 2) fun i ↦ (F i).skeleton).vertices := by
            rw [OrderedTree.vertices_node, ProbabilityTheory.cons_mem_treeBranch_iff]
            rintro ⟨hj', _⟩; exact hj hj'
          rw [OrderedTree.outDegree_eq_zero_of_notMem _ hnot]; omega

private lemma mul_subtreeLeafCount_leaf_le (t : ℕ) :
    t * OrderedTree.leaf.subtreeLeafCount t ≤ OrderedTree.leaf.leafCount := by
  rcases lt_trichotomy t 1 with ht0 | rfl | ht1
  · have ht : t = 0 := by omega
    simp [ht]
  · rw [one_mul, ← OrderedTree.leafCount_leaf]
    exact subtreeLeafCount_le_vertexCount OrderedTree.leaf 1
  · rw [OrderedTree.subtreeLeafCount_eq_zero_of_gt OrderedTree.leaf (by simpa using ht1), mul_zero]
    exact Nat.zero_le _

/-- Whenever a finite rooted ordered tree `T` has no vertices of out-degree `1`, its subtree
leaf counts satisfy $t\,X_T(t) \le L_T$ for all $t \in \mathbb{N}$. -/
theorem OrderedTree.mul_subtreeLeafCount_le_leafCount_of_outDegree_ne_one (T : OrderedTree)
    (hdeg : ∀ u ∈ T.vertices, T.outDegree u ≠ 1) (t : ℕ) :
    t * T.subtreeLeafCount t ≤ T.leafCount := by
  induction T using OrderedTree.induction generalizing t with
  | leaf => exact mul_subtreeLeafCount_leaf_le t
  | node k F ih =>
    have ih' : ∀ (i : Fin k) (s : ℕ), s * (F i).subtreeLeafCount s ≤ (F i).leafCount := by
      intro i s
      refine ih i (fun u hu ↦ ?_) s
      have hmem : (i : ℕ) :: u ∈ (OrderedTree.node k F).vertices :=
        (OrderedTree.vertices_node k F) ▸
          ProbabilityTheory.cons_mem_treeBranch_iff.mpr ⟨i.isLt, hu⟩
      simpa [OrderedTree.outDegree_node_cons] using hdeg ((i : ℕ) :: u) hmem
    rcases k with _ | _ | k
    · rw [OrderedTree.node_zero]; exact mul_subtreeLeafCount_leaf_le t
    · have hroot := hdeg [] (OrderedTree.node 1 F).isTree.1
      rw [OrderedTree.outDegree_node_nil] at hroot
      exact (hroot rfl).elim
    · have hne : k + 2 ≠ 0 := Nat.succ_ne_zero _
      have hL : (OrderedTree.node (k + 2) F).leafCount = ∑ i : Fin (k + 2), (F i).leafCount := by
        simp only [OrderedTree.leafCount_node, hne, ↓reduceIte]
      have hchild_lt : ∀ i : Fin (k + 2),
          (F i).leafCount < (OrderedTree.node (k + 2) F).leafCount := by
        intro i
        have hpair : ∃ j : Fin (k + 2), i ≠ j := by
          by_cases hi0 : (i : ℕ) = 0
          · exact ⟨⟨1, by omega⟩, fun h ↦ by
              have hv := congrArg Fin.val h
              rw [hi0] at hv
              exact Nat.zero_ne_one hv⟩
          · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h)⟩
        rcases hpair with ⟨j, hij⟩
        have hsum2 : (F i).leafCount + (F j).leafCount ≤
            (OrderedTree.node (k + 2) F).leafCount := by
          rw [hL]
          exact Finset.add_le_sum (f := fun m : Fin (k + 2) ↦ (F m).leafCount)
            (fun m _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
        have hjpos := (F j).leafCount_pos
        omega
      rcases lt_trichotomy t (OrderedTree.node (k + 2) F).leafCount with ht_lt | rfl | ht_gt
      · have ht_lt' : t < ∑ i : Fin (k + 2), (F i).leafCount := hL ▸ ht_lt
        simp only [OrderedTree.subtreeLeafCount_node, hL, ht_lt'.ne.symm, ↓reduceIte, zero_add,
          Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ ih' i t
      · have hzero : ∀ i : Fin (k + 2),
            (F i).subtreeLeafCount (OrderedTree.node (k + 2) F).leafCount = 0 :=
          fun i ↦ (F i).subtreeLeafCount_eq_zero_of_gt (hchild_lt i)
        simp only [OrderedTree.subtreeLeafCount_node, ↓reduceIte,
          Finset.sum_eq_zero fun i _ ↦ hzero i, add_zero, mul_one, le_rfl]
      · rw [(OrderedTree.node (k + 2) F).subtreeLeafCount_eq_zero_of_gt ht_gt, mul_zero]
        exact Nat.zero_le _

/-- Universal subtree leaf-count multiplicity bound on the unary-suppression skeleton:
$t\,X_{\mathrm{skeleton}(T)}(t) \le L_T$ for every finite rooted ordered tree $T$ and
$t \in \mathbb{N}$. -/
theorem OrderedTree.mul_subtreeLeafCount_skeleton_le (T : OrderedTree) (t : ℕ) :
    t * T.skeleton.subtreeLeafCount t ≤ T.leafCount :=
  (T.skeleton.mul_subtreeLeafCount_le_leafCount_of_outDegree_ne_one
    (fun u _ ↦ T.outDegree_skeleton_ne_one u) t).trans_eq T.leafCount_skeleton

/-- In any full binary rooted ordered tree (every vertex has out-degree `0` or `2`), the total
vertex count satisfies $V(T) = 2 L_T - 1$. -/
theorem OrderedTree.vertexCount_binary_eq (T : OrderedTree)
    (hbin : ∀ u ∈ T.vertices, T.outDegree u = 0 ∨ T.outDegree u = 2) :
    T.vertexCount = 2 * T.leafCount - 1 := by
  induction T using OrderedTree.induction with
  | leaf => rfl
  | node k F ih =>
    have ih' : ∀ i : Fin k, (F i).vertexCount = 2 * (F i).leafCount - 1 := by
      intro i
      refine ih i fun u hu ↦ ?_
      have hmem : (i : ℕ) :: u ∈ (OrderedTree.node k F).vertices :=
        (OrderedTree.vertices_node k F) ▸
          ProbabilityTheory.cons_mem_treeBranch_iff.mpr ⟨i.isLt, hu⟩
      simpa [OrderedTree.outDegree_node_cons] using hbin ((i : ℕ) :: u) hmem
    have hroot := hbin [] (OrderedTree.node k F).isTree.1
    rw [OrderedTree.outDegree_node_nil] at hroot
    rcases hroot with rfl | rfl
    · rw [OrderedTree.node_zero]; rfl
    · have h0 := ih' 0
      have h1 := ih' 1
      have hL0 := (F 0).leafCount_pos
      have hL1 := (F 1).leafCount_pos
      have hne2 : (2 : ℕ) ≠ 0 := by decide
      simp only [OrderedTree.vertexCount_node, OrderedTree.leafCount_node, hne2, ↓reduceIte,
        Fin.sum_univ_two]
      omega

end SkeletonAndBinary

/-! ### 3. Galton–Watson terminal tree law and root-branching disintegration -/

noncomputable section GaltonWatsonTreeLaw

private lemma summable_measureReal_mul_norm {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] {f : α → E} (hf : Integrable f P) :
    Summable fun x : α ↦ P.real {x} * ‖f x‖ := by
  have hfin : (∑' x : α, ENNReal.ofReal (P.real {x} * ‖f x‖)) < ⊤ := by
    have hcongr : (fun x : α ↦ ENNReal.ofReal (P.real {x} * ‖f x‖)) =
        fun x : α ↦ ENNReal.ofReal ‖f x‖ * P {x} := funext fun x ↦ by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    rw [hcongr]
    simpa [hasFiniteIntegral_iff_norm, lintegral_countable'] using hf.2
  exact (ENNReal.summable_toReal hfin.ne).congr fun x ↦
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (norm_nonneg (f x)))

private lemma integrable_of_summable_measureReal_norm {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] {f : α → E}
    (hf : Summable fun x : α ↦ P.real {x} * ‖f x‖) :
    Integrable f P := by
  refine ⟨.of_discrete, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have hcongr : (fun x : α ↦ ENNReal.ofReal ‖f x‖ * P {x}) =
      fun x : α ↦ ENNReal.ofReal (P.real {x} * ‖f x‖) := funext fun x ↦ by
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg
    (fun x ↦ mul_nonneg measureReal_nonneg (norm_nonneg (f x))) hf]
  exact ENNReal.ofReal_lt_top

/-- Offspring probability mass $p_j = \mu_{\mathbb{R}}(\{j\})$ for a measure $\mu$ on
$\mathbb{N}$. -/
def offspringProb (μ : Measure ℕ) (j : ℕ) : ℝ :=
  μ.real {j}

/-- Definitional unfolding of `offspringProb`. -/
theorem offspringProb_def (μ : Measure ℕ) (j : ℕ) :
    offspringProb μ j = μ.real {j} := rfl

/-- Nonnegativity of `offspringProb`. -/
theorem offspringProb_nonneg (μ : Measure ℕ) (j : ℕ) : 0 ≤ offspringProb μ j :=
  measureReal_nonneg

/-- For a probability measure `μ` on `ℕ`, `offspringProb μ` sums to `1`. -/
theorem hasSum_offspringProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (offspringProb μ) 1 := by
  have hsum := summable_measureReal_mul_norm μ (integrable_const (μ := μ) (1 : ℝ))
  simp only [norm_one, mul_one] at hsum
  have hint : ∫ _ : ℕ, (1 : ℝ) ∂μ = ∑' j : ℕ, μ.real {j} := by
    simpa using integral_countable (integrable_const (μ := μ) (1 : ℝ))
  rw [integral_const, probReal_univ, one_smul] at hint
  exact hint ▸ hsum.hasSum

/-- Offspring variance $\sigma^2 = \int_{\mathbb{N}} (k - 1)^2\,\mathrm{d}\mu(k)$ relative to unit
critical mean. -/
def offspringVariance (μ : Measure ℕ) : ℝ :=
  ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ

/-- Definitional unfolding of `offspringVariance`. -/
theorem offspringVariance_def (μ : Measure ℕ) :
    offspringVariance μ = ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ := rfl

/-- Nonnegativity of `offspringVariance`. -/
theorem offspringVariance_nonneg (μ : Measure ℕ) : 0 ≤ offspringVariance μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- For a critical offspring distribution `μ`, $p_0 > 0 \iff p_1 < 1$. -/
theorem offspringProb_zero_pos_iff_one_lt_one (μ : Measure ℕ)
    [hμ : ProbabilityTheory.IsCriticalOffspring μ] :
    0 < offspringProb μ 0 ↔ offspringProb μ 1 < 1 := by
  constructor
  · intro hp0
    have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
    have hunion : μ.real ({0} ∪ {1}) = μ.real {0} + μ.real {1} :=
      measureReal_union hdisj (measurableSet_singleton 1)
    have hle : μ.real ({0} ∪ {1}) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    rw [offspringProb_def] at hp0 ⊢
    linarith
  · intro hp1
    by_contra! hp0_le
    have hp0 : μ.real {0} = 0 := le_antisymm hp0_le (offspringProb_nonneg μ 0)
    have hμ0 : μ {0} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (measure_ne_top μ {0})
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
      hμ.toHasFiniteOffspringMean.integrable_natCast
    have hsub_int : Integrable (fun k : ℕ ↦ (k : ℝ) - 1) μ :=
      hint.sub (integrable_const (1 : ℝ))
    have hsub_zero : ∫ k : ℕ, ((k : ℝ) - 1) ∂μ = 0 := by
      rw [integral_sub hint (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul,
        ← ProbabilityTheory.offspringMean_def, hμ.offspringMean_eq_one, sub_self]
    have hae_nn : ∀ᵐ k : ℕ ∂μ, 0 ≤ (k : ℝ) - 1 := by
      rw [ae_iff]
      refine measure_mono_null (fun k (hk : ¬ (0 ≤ (k : ℝ) - 1)) ↦ ?_) hμ0
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact hk (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)))
    have hae_zero : ∀ᵐ k : ℕ ∂μ, (k : ℝ) - 1 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hsub_int).mp hsub_zero
    have hnull : μ {k : ℕ | ¬ ((k : ℝ) - 1 = 0)} = 0 := ae_iff.mp hae_zero
    have hne1 : ∀ k : ℕ, k ≠ 1 → μ.real {k} = 0 := by
      intro k hk
      have hμk : μ {k} = 0 := measure_mono_null (fun a ha ↦ by
        rw [Set.mem_singleton_iff] at ha; subst ha
        rw [Set.mem_ofPred, sub_eq_zero, Nat.cast_eq_one]; exact hk) hnull
      simp [Measure.real, hμk]
    have hsum1 : μ.real {1} = 1 := by
      have ht := (hasSum_offspringProb μ).tsum_eq
      simp_rw [offspringProb_def] at ht
      rwa [tsum_eq_single 1 hne1] at ht
    rw [offspringProb_def] at hp1
    linarith

/-- For a critical offspring distribution `μ` with finite second moment and $p_0 > 0$, the
variance $\sigma^2 = \int (k - 1)^2\,\mathrm{d}\mu(k)$ is strictly positive. -/
theorem offspringVariance_pos (μ : Measure ℕ)
    [hμ : ProbabilityTheory.IsCriticalOffspring μ]
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (hp0 : 0 < offspringProb μ 0) :
    0 < offspringVariance μ := by
  have hint : Integrable (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) μ := by
    have hcongr : (fun k : ℕ ↦ ((k : ℝ) - 1) ^ 2) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 1 := funext fun k ↦ by ring
    rw [hcongr]
    exact (h2.sub (hμ.toHasFiniteOffspringMean.integrable_natCast.const_mul 2)).add
      (integrable_const (1 : ℝ))
  have hmono : ∫ k in ({0} : Set ℕ), ((k : ℝ) - 1) ^ 2 ∂μ ≤
      ∫ k : ℕ, ((k : ℝ) - 1) ^ 2 ∂μ :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hset : ∫ k in ({0} : Set ℕ), ((k : ℝ) - 1) ^ 2 ∂μ = offspringProb μ 0 := by
    rw [integral_singleton, smul_eq_mul, offspringProb_def]; norm_num
  rw [offspringVariance_def]; linarith

private lemma isRootedOrderedTree_toFinset_ulamHarrisAliveSet {ω : List ℕ → ℕ}
    (hfin : (ProbabilityTheory.ulamHarrisAliveSet ω).Finite) :
    ProbabilityTheory.IsRootedOrderedTree hfin.toFinset := by
  refine ⟨?_, fun u v huv hv ↦ ?_, fun u i j hj hij ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset]; exact ProbabilityTheory.nil_mem_ulamHarrisAliveSet ω
  · rw [Set.Finite.mem_toFinset] at hv ⊢
    exact ProbabilityTheory.mem_ulamHarrisAliveSet_of_prefix huv hv
  · rw [Set.Finite.mem_toFinset, ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff] at hj ⊢
    exact ⟨hj.1, Nat.lt_trans hij hj.2⟩

/-- Measurable map extracting the finite terminal rooted ordered tree from an Ulam–Harris
reproduction configuration `ω : List ℕ → ℕ`, defaulting to `OrderedTree.leaf` on the null event of
infinite survival. -/
noncomputable def terminalTreeMap (ω : List ℕ → ℕ) : OrderedTree := by
  classical
  exact if hfin : (ProbabilityTheory.ulamHarrisAliveSet ω).Finite then
    ⟨hfin.toFinset, by exact isRootedOrderedTree_toFinset_ulamHarrisAliveSet hfin⟩
  else
    OrderedTree.leaf

private lemma terminalTreeMap_eq_iff_of_ne_leaf (ω : List ℕ → ℕ) {T : OrderedTree}
    (hT : T ≠ OrderedTree.leaf) :
    terminalTreeMap ω = T ↔
      ProbabilityTheory.ulamHarrisAliveSet ω = (T.vertices : Set (List ℕ)) := by
  classical
  rw [terminalTreeMap]
  split_ifs with hfin
  · rw [OrderedTree.ext_iff, ← Finset.coe_inj, Set.Finite.coe_toFinset]
  · exact ⟨fun h ↦ (hT h.symm).elim, fun h ↦ (hfin (h ▸ T.vertices.finite_toSet)).elim⟩

private lemma terminalTreeMap_eq_leaf_iff (ω : List ℕ → ℕ) :
    terminalTreeMap ω = OrderedTree.leaf ↔
      ProbabilityTheory.ulamHarrisAliveSet ω = ({[]} : Set (List ℕ)) ∨
        ProbabilityTheory.HasInfiniteUlamHarrisRay ω := by
  classical
  rw [terminalTreeMap, ProbabilityTheory.hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet]
  split_ifs with hfin
  · rw [OrderedTree.ext_iff, OrderedTree.vertices_leaf, ← Finset.coe_inj,
      Set.Finite.coe_toFinset, Finset.coe_singleton]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hinf ↦ (hinf hfin).elim⟩
  · exact ⟨fun _ ↦ Or.inr hfin, fun _ ↦ rfl⟩

private lemma measurableSet_ulamHarrisAliveSet_eq_tree (T : OrderedTree) :
    MeasurableSet {ω : List ℕ → ℕ |
      ProbabilityTheory.ulamHarrisAliveSet ω = (T.vertices : Set (List ℕ))} := by
  have hset : {ω : List ℕ → ℕ |
      ProbabilityTheory.ulamHarrisAliveSet ω = (T.vertices : Set (List ℕ))} =
      Set.pi (T.vertices : Set (List ℕ)) fun u ↦ {T.outDegree u} := by
    ext ω; rw [Set.mem_ofPred, T.isTree.ulamHarrisAliveSet_eq_coe_iff ω, Set.mem_pi]
    simp [OrderedTree.outDegree_def]
  rw [hset]
  exact MeasurableSet.pi T.vertices.countable_toSet fun _ _ ↦ measurableSet_singleton _

/-- Measurability of `terminalTreeMap`. -/
@[fun_prop]
theorem measurable_terminalTreeMap : Measurable terminalTreeMap := by
  refine measurable_to_countable' fun T ↦ ?_
  by_cases hT : T = OrderedTree.leaf
  · subst hT
    have hpre : terminalTreeMap ⁻¹' {OrderedTree.leaf} =
        {ω : List ℕ → ℕ |
          ProbabilityTheory.ulamHarrisAliveSet ω = (OrderedTree.leaf.vertices : Set (List ℕ))} ∪
          {ω : List ℕ → ℕ | ProbabilityTheory.HasInfiniteUlamHarrisRay ω} := by
      ext ω; simpa using terminalTreeMap_eq_leaf_iff ω
    rw [hpre]
    exact (measurableSet_ulamHarrisAliveSet_eq_tree OrderedTree.leaf).union
      ProbabilityTheory.measurableSet_hasInfiniteUlamHarrisRay
  · have hpre : terminalTreeMap ⁻¹' {T} =
        {ω : List ℕ → ℕ |
          ProbabilityTheory.ulamHarrisAliveSet ω = (T.vertices : Set (List ℕ))} := by
      ext ω; exact terminalTreeMap_eq_iff_of_ne_leaf ω hT
    rw [hpre]; exact measurableSet_ulamHarrisAliveSet_eq_tree T

/-- The Galton–Watson terminal tree law on `OrderedTree`, defined as the pushforward of
`ProbabilityTheory.gwTreeMeasure μ` along `terminalTreeMap`. -/
def terminalTreeLaw (μ : Measure ℕ) : Measure OrderedTree :=
  (ProbabilityTheory.gwTreeMeasure μ).map terminalTreeMap

/-- Definitional unfolding of `terminalTreeLaw`. -/
theorem terminalTreeLaw_def (μ : Measure ℕ) :
    terminalTreeLaw μ = (ProbabilityTheory.gwTreeMeasure μ).map terminalTreeMap := rfl

instance instIsProbabilityMeasureTerminalTreeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (terminalTreeLaw μ) :=
  ⟨by rw [terminalTreeLaw_def, Measure.map_apply measurable_terminalTreeMap MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma gwTreeMeasure_real_ulamHarrisAliveSet_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (T : OrderedTree) :
    (ProbabilityTheory.gwTreeMeasure μ).real
        {ω : List ℕ → ℕ | ProbabilityTheory.ulamHarrisAliveSet ω = (T.vertices : Set (List ℕ))} =
      ProbabilityTheory.gwTreeWeight μ T.vertices := by
  have hset : {ω : List ℕ → ℕ |
      ProbabilityTheory.ulamHarrisAliveSet ω = (T.vertices : Set (List ℕ))} =
      Set.pi (T.vertices : Set (List ℕ)) fun u ↦ {T.outDegree u} := by
    ext ω; rw [Set.mem_ofPred, T.isTree.ulamHarrisAliveSet_eq_coe_iff ω, Set.mem_pi]
    simp [OrderedTree.outDegree_def]
  rw [Measure.real, hset, ProbabilityTheory.gwTreeMeasure_def,
    Measure.infinitePi_pi (fun _ : List ℕ ↦ μ) fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod, ProbabilityTheory.gwTreeWeight_apply]
  rfl

/-- For every non-leaf tree `T`, `(terminalTreeLaw μ).real {T} = gwTreeWeight μ T.vertices`. -/
theorem terminalTreeLaw_real_singleton_of_ne_leaf (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {T : OrderedTree} (hT : T ≠ OrderedTree.leaf) :
    (terminalTreeLaw μ).real {T} = ProbabilityTheory.gwTreeWeight μ T.vertices := by
  have hpre : terminalTreeMap ⁻¹' {T} =
      {ω : List ℕ → ℕ |
        ProbabilityTheory.ulamHarrisAliveSet ω = (T.vertices : Set (List ℕ))} := by
    ext ω; exact terminalTreeMap_eq_iff_of_ne_leaf ω hT
  rw [terminalTreeLaw_def, Measure.real,
    Measure.map_apply measurable_terminalTreeMap (measurableSet_singleton T), hpre]
  exact gwTreeMeasure_real_ulamHarrisAliveSet_eq μ T

/-- For the leaf tree `OrderedTree.leaf`, `(terminalTreeLaw μ).real {OrderedTree.leaf}` equals
$p_0 + p_{\mathrm{surv}}(\mu)$. -/
theorem terminalTreeLaw_real_leaf (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (terminalTreeLaw μ).real {OrderedTree.leaf} =
      ProbabilityTheory.gwTreeWeight μ OrderedTree.leaf.vertices +
        ProbabilityTheory.gwSurvivalProb μ := by
  let S₁ : Set (List ℕ → ℕ) :=
    {ω : List ℕ → ℕ |
      ProbabilityTheory.ulamHarrisAliveSet ω = (OrderedTree.leaf.vertices : Set (List ℕ))}
  let S₂ : Set (List ℕ → ℕ) :=
    {ω : List ℕ → ℕ | ProbabilityTheory.HasInfiniteUlamHarrisRay ω}
  have hpre : terminalTreeMap ⁻¹' {OrderedTree.leaf} = S₁ ∪ S₂ := by
    ext ω; simpa [S₁, S₂] using terminalTreeMap_eq_leaf_iff ω
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    rw [Set.mem_ofPred, ProbabilityTheory.hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet]
      at hω₂
    rw [Set.mem_ofPred] at hω₁
    exact hω₂ (hω₁ ▸ OrderedTree.leaf.vertices.finite_toSet)
  rw [terminalTreeLaw_def, Measure.real,
    Measure.map_apply measurable_terminalTreeMap (measurableSet_singleton OrderedTree.leaf), hpre]
  change (ProbabilityTheory.gwTreeMeasure μ).real (S₁ ∪ S₂) = _
  rw [measureReal_union hdisj ProbabilityTheory.measurableSet_hasInfiniteUlamHarrisRay]
  exact congrArg₂ (· + ·) (gwTreeMeasure_real_ulamHarrisAliveSet_eq μ OrderedTree.leaf)
    (ProbabilityTheory.gwTreeMeasure_real_hasInfiniteUlamHarrisRay μ)

/-- Under almost-sure extinction (`gwExtinctionProb μ = 1`), the singleton probability of any
`T : OrderedTree` under `terminalTreeLaw μ` equals `ProbabilityTheory.gwTreeWeight μ T.vertices`. -/
theorem terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hext : ProbabilityTheory.gwExtinctionProb μ = 1) (T : OrderedTree) :
    (terminalTreeLaw μ).real {T} = ProbabilityTheory.gwTreeWeight μ T.vertices := by
  by_cases hT : T = OrderedTree.leaf
  · subst hT
    rw [terminalTreeLaw_real_leaf, ProbabilityTheory.gwSurvivalProb_def, hext, sub_self, add_zero]
  · exact terminalTreeLaw_real_singleton_of_ne_leaf μ hT

/-- Under a critical offspring law `μ` with $p_0 > 0$, `(terminalTreeLaw μ).real {T}` equals
`ProbabilityTheory.gwTreeWeight μ T.vertices` for every `T : OrderedTree`. -/
theorem terminalTreeLaw_real_singleton_of_isCriticalOffspring (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (T : OrderedTree) :
    (terminalTreeLaw μ).real {T} = ProbabilityTheory.gwTreeWeight μ T.vertices :=
  terminalTreeLaw_real_singleton μ
    (ProbabilityTheory.gwExtinctionProb_eq_one_of_isCriticalOffspring μ
      ((offspringProb_zero_pos_iff_one_lt_one μ).mp hp0))
    T

/-- Countable expectation formula on `OrderedTree` for `terminalTreeLaw μ`:
$\int \Phi(T)\,\mathrm{d}\mathbb{P}_\mu(T) = \sum_{T} \mathbb{P}_\mu(\{T\}) \cdot \Phi(T)$. -/
theorem integral_terminalTreeLaw_eq_tsum (μ : Measure ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : OrderedTree → E) (hΦ : Integrable Φ (terminalTreeLaw μ)) :
    ∫ T, Φ T ∂terminalTreeLaw μ =
      ∑' T : OrderedTree, (terminalTreeLaw μ).real {T} • Φ T :=
  integral_countable hΦ

private lemma terminalTreeLaw_real_node (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (k : ℕ) (F : Fin k → OrderedTree) :
    (terminalTreeLaw μ).real {OrderedTree.node k F} =
      offspringProb μ k * ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0,
    OrderedTree.vertices_node,
    ProbabilityTheory.gwTreeWeight_treeBranch μ fun i ↦ (F i).isTree,
    offspringProb_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0]

private lemma pi_terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : Fin k → OrderedTree) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real {F} =
      ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  have hset : ({F} : Set (Fin k → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma branch_fiber_integral (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : OrderedTree → E)
    (hsum_sig : Summable fun p : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
      (terminalTreeLaw μ).real {OrderedTree.node (p.1 + 1) p.2} *
        ‖Φ (OrderedTree.node (p.1 + 1) p.2)‖)
    (j : ℕ) :
    offspringProb μ (j + 1) •
        ∫ F : Fin (j + 1) → OrderedTree, Φ (OrderedTree.node (j + 1) F)
          ∂Measure.pi (fun _ ↦ terminalTreeLaw μ) =
      ∑' F : Fin (j + 1) → OrderedTree,
        (terminalTreeLaw μ).real {OrderedTree.node (j + 1) F} •
          Φ (OrderedTree.node (j + 1) F) := by
  by_cases hpj : offspringProb μ (j + 1) = 0
  · rw [hpj, zero_smul]
    symm
    have h0 : (fun F : Fin (j + 1) → OrderedTree ↦
        (terminalTreeLaw μ).real {OrderedTree.node (j + 1) F} •
          Φ (OrderedTree.node (j + 1) F)) = fun _ ↦ (0 : E) := funext fun F ↦ by
      rw [terminalTreeLaw_real_node μ hp0 (j + 1) F, hpj, zero_mul, zero_smul]
    rw [h0, tsum_zero]
  · have hpj_pos : 0 < offspringProb μ (j + 1) :=
      lt_of_le_of_ne (offspringProb_nonneg μ (j + 1)) (Ne.symm hpj)
    let Pj := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
    have hfib_norm : Summable fun F : Fin (j + 1) → OrderedTree ↦
        offspringProb μ (j + 1) *
          (Pj.real {F} * ‖Φ (OrderedTree.node (j + 1) F)‖) := by
      refine (hsum_sig.comp_injective (sigma_mk_injective (i := j))).congr fun F ↦ ?_
      dsimp [Pj]
      rw [terminalTreeLaw_real_node μ hp0 (j + 1) F, pi_terminalTreeLaw_real_singleton,
        mul_assoc]
    have hfib_int : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
        Φ (OrderedTree.node (j + 1) F)) Pj := by
      refine integrable_of_summable_measureReal_norm Pj ?_
      simpa [hpj_pos.ne'] using hfib_norm.mul_left (offspringProb μ (j + 1))⁻¹
    have hsum_F : Summable fun F : Fin (j + 1) → OrderedTree ↦
        Pj.real {F} • Φ (OrderedTree.node (j + 1) F) :=
      (summable_measureReal_mul_norm Pj hfib_int).of_norm_bounded fun F ↦ by
        rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
    rw [integral_countable hfib_int, ← hsum_F.tsum_const_smul (offspringProb μ (j + 1))]
    refine tsum_congr fun F ↦ ?_
    dsimp [Pj]
    rw [smul_smul, terminalTreeLaw_real_node μ hp0 (j + 1) F,
      pi_terminalTreeLaw_real_singleton]

private lemma tsum_node_succ_eq {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : OrderedTree → E) :
    (∑' p : (Σ j : ℕ, Fin (j + 1) → OrderedTree), f (OrderedTree.node (p.1 + 1) p.2)) =
      ∑' T : OrderedTree, if T = OrderedTree.leaf then 0 else f T := by
  have hdeg_pos : ∀ T : OrderedTree,
      (if T = OrderedTree.leaf then (0 : E) else f T) ≠ 0 → 1 ≤ T.outDegree [] := by
    intro T hT
    have hne : T ≠ OrderedTree.leaf := fun h ↦ hT (by simp [h])
    by_contra! h0
    exact hne (OrderedTree.eq_leaf_of_outDegree_nil_eq_zero (by omega))
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun T ↦ ⟨T.1.outDegree [] - 1, fun i ↦ T.1.subtreeAt [(i : ℕ)]⟩)
    (fun T₁ T₂ h ↦ ?_) (fun p hp ↦ ?_) (fun T ↦ ?_)
  · have h1 := hdeg_pos T₁.1 T₁.2
    have h2 := hdeg_pos T₂.1 T₂.2
    have hnode₁ : T₁.1 = OrderedTree.node (T₁.1.outDegree [] - 1 + 1)
        (fun i ↦ T₁.1.subtreeAt [(i : ℕ)]) :=
      OrderedTree.eq_node_subtreeAt_of_eq (by omega)
    have hnode₂ : T₂.1 = OrderedTree.node (T₂.1.outDegree [] - 1 + 1)
        (fun i ↦ T₂.1.subtreeAt [(i : ℕ)]) :=
      OrderedTree.eq_node_subtreeAt_of_eq (by omega)
    ext1
    rw [hnode₁, hnode₂]
    exact congrArg (fun q : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
      OrderedTree.node (q.1 + 1) q.2) h
  · have hne : OrderedTree.node (p.1 + 1) p.2 ≠ OrderedTree.leaf := by
      intro h
      have hd := congrArg (fun T : OrderedTree ↦ T.outDegree []) h
      simp at hd
    have hmem : OrderedTree.node (p.1 + 1) p.2 ∈
        Function.support (fun T : OrderedTree ↦ if T = OrderedTree.leaf then (0 : E) else f T) :=
      Function.mem_support.mpr (by simp [hne, Function.mem_support.mp hp])
    refine ⟨⟨OrderedTree.node (p.1 + 1) p.2, hmem⟩, node_succ_injective ?_⟩
    exact (OrderedTree.eq_node_subtreeAt_of_eq (by simp)).symm
  · have h1 := hdeg_pos T.1 T.2
    have hne : T.1 ≠ OrderedTree.leaf := fun h ↦ T.2 (by simp [h])
    have hnode : OrderedTree.node (T.1.outDegree [] - 1 + 1)
        (fun i ↦ T.1.subtreeAt [(i : ℕ)]) = T.1 :=
      (OrderedTree.eq_node_subtreeAt_of_eq (by omega)).symm
    simp [hnode, hne]

/-- **Root-branching disintegration** of the Galton–Watson terminal tree law: for any critical
offspring law `μ` with $p_0 > 0$ and any integrable functional $\Phi : \mathrm{OrderedTree} \to E$,
$\int \Phi(T)\,\mathrm{d}\mathbb{P}_\mu(T) = p_0 \cdot \Phi(\mathrm{leaf}) +
\sum_{j=0}^\infty p_{j+1} \int \Phi(\mathrm{node}(j + 1, F))\,\mathrm{d}\mathbb{P}_\mu^{\otimes
(j+1)}(F)$. -/
theorem integral_terminalTreeLaw_branch (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : OrderedTree → E) (hΦ : Integrable Φ (terminalTreeLaw μ)) :
    ∫ T, Φ T ∂terminalTreeLaw μ =
      offspringProb μ 0 • Φ OrderedTree.leaf +
        ∑' j : ℕ, offspringProb μ (j + 1) •
          ∫ F : Fin (j + 1) → OrderedTree, Φ (OrderedTree.node (j + 1) F)
            ∂Measure.pi (fun _ ↦ terminalTreeLaw μ) := by
  let P := terminalTreeLaw μ
  let f : OrderedTree → E := fun T ↦ P.real {T} • Φ T
  have hf_norm : Summable fun T : OrderedTree ↦ ‖f T‖ := by
    have hcongr : (fun T : OrderedTree ↦ ‖f T‖) = fun T ↦ P.real {T} * ‖Φ T‖ :=
      funext fun T ↦ by rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
    rw [hcongr]
    exact summable_measureReal_mul_norm P hΦ
  have hf : Summable f := hf_norm.of_norm
  have hsum_sig_norm :
      Summable fun p : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
        P.real {OrderedTree.node (p.1 + 1) p.2} * ‖Φ (OrderedTree.node (p.1 + 1) p.2)‖ := by
    have h1 := hf_norm.comp_injective node_succ_injective
    refine h1.congr fun p ↦ ?_
    simp [f, norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  have hsum_sig :
      Summable fun p : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
        f (OrderedTree.node (p.1 + 1) p.2) :=
    hf.comp_injective node_succ_injective
  have hleaf_wt : P.real {OrderedTree.leaf} = offspringProb μ 0 := by
    have h0 := terminalTreeLaw_real_node μ hp0 0 Fin.elim0
    simpa [P] using h0
  rw [integral_terminalTreeLaw_eq_tsum μ Φ hΦ]
  change ∑' T : OrderedTree, f T = _
  rw [hf.tsum_eq_add_tsum_ite OrderedTree.leaf, ← tsum_node_succ_eq f,
    hsum_sig.tsum_sigma' fun j ↦ hsum_sig.comp_injective (sigma_mk_injective (i := j))]
  dsimp [f]
  rw [hleaf_wt]
  congr 1
  exact (tsum_congr (branch_fiber_integral μ hp0 Φ hsum_sig_norm)).symm

/-- Probability $\mathbb{P}(L = \ell)$ that the terminal Galton–Watson tree has $\ell$ leaves. -/
def leafProb (μ : Measure ℕ) (ℓ : ℕ) : ℝ :=
  (terminalTreeLaw μ).real {T : OrderedTree | T.leafCount = ℓ}

/-- Definitional unfolding of `leafProb`. -/
theorem leafProb_def (μ : Measure ℕ) (ℓ : ℕ) :
    leafProb μ ℓ = (terminalTreeLaw μ).real {T : OrderedTree | T.leafCount = ℓ} := rfl

/-- Nonnegativity of `leafProb`. -/
theorem leafProb_nonneg (μ : Measure ℕ) (ℓ : ℕ) : 0 ≤ leafProb μ ℓ :=
  measureReal_nonneg

/-- Since every finite rooted ordered tree has at least one leaf, $\mathbb{P}(L = 0) = 0$. -/
theorem leafProb_zero (μ : Measure ℕ) : leafProb μ 0 = 0 := by
  have hempty : {T : OrderedTree | T.leafCount = 0} = ∅ := by
    ext T
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    exact Nat.ne_of_gt T.leafCount_pos
  rw [leafProb_def, hempty, measureReal_empty]

/-- For a critical offspring law `μ`, the leaf-count distribution `leafProb μ` sums to `1`. -/
theorem hasSum_leafProb_eq_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] :
    HasSum (leafProb μ) 1 := by
  let S : ℕ → Set OrderedTree := fun ℓ ↦ {T : OrderedTree | T.leafCount = ℓ}
  have hdisj : Pairwise (Disjoint on S) := fun i j hij ↦
    Set.disjoint_left.mpr fun T (hi : T.leafCount = i) (hj : T.leafCount = j) ↦
      hij (hi.symm.trans hj)
  have huniv : (⋃ ℓ : ℕ, S ℓ) = Set.univ := by ext T; simp [S]
  have hmeas : (terminalTreeLaw μ) (⋃ ℓ : ℕ, S ℓ) = ∑' ℓ : ℕ, (terminalTreeLaw μ) (S ℓ) :=
    measure_iUnion hdisj fun _ ↦ .of_discrete
  rw [huniv, measure_univ] at hmeas
  have hsumm : Summable (leafProb μ) :=
    ENNReal.summable_toReal (hmeas ▸ ENNReal.one_ne_top)
  have htsum : ∑' ℓ : ℕ, leafProb μ ℓ = 1 := by
    change (∑' ℓ : ℕ, ((terminalTreeLaw μ) (S ℓ)).toReal) = 1
    rw [← ENNReal.tsum_toReal_eq fun ℓ ↦ measure_ne_top (terminalTreeLaw μ) (S ℓ),
      ← hmeas, ENNReal.toReal_one]
  exact htsum ▸ hsumm.hasSum

/-- Conditional expectation $\mathbb{E}[Z \mid L = \ell] = \mathbb{P}(L = \ell)^{-1}
\int_{\{L = \ell\}} Z(T)\,\mathrm{d}\mathbb{P}_\mu(T)$ given $\ell$ leaves (defaulting to `0` when
$\mathbb{P}(L = \ell) = 0$). -/
def condExpGivenLeaves (μ : Measure ℕ) (Z : OrderedTree → ℝ) (ℓ : ℕ) : ℝ :=
  (leafProb μ ℓ)⁻¹ * ∫ T in {T : OrderedTree | T.leafCount = ℓ}, Z T ∂terminalTreeLaw μ

/-- Definitional unfolding of `condExpGivenLeaves`. -/
theorem condExpGivenLeaves_def (μ : Measure ℕ) (Z : OrderedTree → ℝ) (ℓ : ℕ) :
    condExpGivenLeaves μ Z ℓ =
      (leafProb μ ℓ)⁻¹ * ∫ T in {T : OrderedTree | T.leafCount = ℓ}, Z T ∂terminalTreeLaw μ :=
  rfl

/-- Conditional probability $\mathbb{P}(\mathcal{L} = t \mid T) = X_T(t) / V(T)$ that a
uniformly random vertex of `T` has a descendant subtree with `t` leaves. -/
def randomSubtreeLeafProb (t : ℕ) (T : OrderedTree) : ℝ :=
  (T.subtreeLeafCount t : ℝ) / (T.vertexCount : ℝ)

/-- Definitional unfolding of `randomSubtreeLeafProb`. -/
theorem randomSubtreeLeafProb_def (t : ℕ) (T : OrderedTree) :
    randomSubtreeLeafProb t T = (T.subtreeLeafCount t : ℝ) / (T.vertexCount : ℝ) := rfl

/-- Nonnegativity of `randomSubtreeLeafProb`. -/
theorem randomSubtreeLeafProb_nonneg (t : ℕ) (T : OrderedTree) :
    0 ≤ randomSubtreeLeafProb t T := by
  rw [randomSubtreeLeafProb_def]; positivity

/-- Upper bound `randomSubtreeLeafProb t T ≤ 1`. -/
theorem randomSubtreeLeafProb_le_one (t : ℕ) (T : OrderedTree) :
    randomSubtreeLeafProb t T ≤ 1 := by
  rw [randomSubtreeLeafProb_def]
  exact div_le_one_of_le₀
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Integrability of `randomSubtreeLeafProb t` under `terminalTreeLaw μ`. -/
theorem integrable_randomSubtreeLeafProb (μ : Measure ℕ) [IsProbabilityMeasure μ] (t : ℕ) :
    Integrable (randomSubtreeLeafProb t) (terminalTreeLaw μ) := by
  refine (integrable_const (1 : ℝ)).mono' .of_discrete (Eventually.of_forall fun T ↦ ?_)
  rw [Real.norm_of_nonneg (randomSubtreeLeafProb_nonneg t T)]
  exact randomSubtreeLeafProb_le_one t T

/-- Given `T`, the conditional distribution of $\mathcal{L}$ sums to `1` over $t \in [1, L_T]$. -/
theorem sum_randomSubtreeLeafProb_eq_one (T : OrderedTree) :
    ∑ t ∈ Finset.Icc 1 T.leafCount, randomSubtreeLeafProb t T = 1 := by
  simp_rw [randomSubtreeLeafProb_def, ← Finset.sum_div, ← Nat.cast_sum,
    T.sum_subtreeLeafCount_eq_vertexCount]
  have hpos : (T.vertexCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := T.vertexCount_pos; omega)
  exact div_self hpos

/-- Conditional distribution $\mathbb{P}(\mathcal{L} = t \mid L = \ell) =
\mathbb{E}[X_T(t) / V(T) \mid L = \ell]$ of the number of leaves $\mathcal{L}$ in a uniformly
random subtree of the terminal tree given $L = \ell$. -/
def condSubtreeLeafProb (μ : Measure ℕ) (t ℓ : ℕ) : ℝ :=
  condExpGivenLeaves μ (randomSubtreeLeafProb t) ℓ

/-- Definitional unfolding of `condSubtreeLeafProb`. -/
theorem condSubtreeLeafProb_def (μ : Measure ℕ) (t ℓ : ℕ) :
    condSubtreeLeafProb μ t ℓ = condExpGivenLeaves μ (randomSubtreeLeafProb t) ℓ := rfl

private lemma integrable_finset_sum_aux {α : Type*} [MeasurableSpace α] (P : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_restrict {α : Type*} [MeasurableSpace α] (P : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∑ i ∈ s, ∫ x, f i x ∂P = ∫ x, (∑ i ∈ s, f i x) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux P s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Given `L = ℓ` with positive probability, the conditional distribution
`condSubtreeLeafProb μ t ℓ` sums to `1` over $t \in [1, \ell]$. -/
theorem sum_condSubtreeLeafProb_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ] {ℓ : ℕ}
    (hℓ : 0 < leafProb μ ℓ) :
    ∑ t ∈ Finset.Icc 1 ℓ, condSubtreeLeafProb μ t ℓ = 1 := by
  let S : Set OrderedTree := {T : OrderedTree | T.leafCount = ℓ}
  simp_rw [condSubtreeLeafProb_def, condExpGivenLeaves_def, ← Finset.mul_sum]
  rw [integral_finset_sum_restrict ((terminalTreeLaw μ).restrict S) _ _
    fun t _ ↦ (integrable_randomSubtreeLeafProb μ t).integrableOn]
  have hae : ∀ᵐ T ∂(terminalTreeLaw μ).restrict S,
      ∑ t ∈ Finset.Icc 1 ℓ, randomSubtreeLeafProb t T = 1 := by
    refine ae_restrict_of_forall_mem .of_discrete fun T (hT : T.leafCount = ℓ) ↦ ?_
    rw [← hT]
    exact sum_randomSubtreeLeafProb_eq_one T
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, ← leafProb_def,
    inv_mul_cancel₀ hℓ.ne']

/-- Nonnegativity of `condSubtreeLeafProb`. -/
theorem condSubtreeLeafProb_nonneg (μ : Measure ℕ) (t ℓ : ℕ) :
    0 ≤ condSubtreeLeafProb μ t ℓ := by
  rw [condSubtreeLeafProb_def, condExpGivenLeaves_def]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (integral_nonneg fun T ↦ randomSubtreeLeafProb_nonneg t T)

/-- For `t > ℓ`, `condSubtreeLeafProb μ t ℓ = 0`. -/
theorem condSubtreeLeafProb_eq_zero_of_gt (μ : Measure ℕ) {t ℓ : ℕ} (ht : ℓ < t) :
    condSubtreeLeafProb μ t ℓ = 0 := by
  rw [condSubtreeLeafProb_def, condExpGivenLeaves_def]
  have hzero : ∫ T in {T : OrderedTree | T.leafCount = ℓ},
      randomSubtreeLeafProb t T ∂terminalTreeLaw μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun T (hT : T.leafCount = ℓ) ↦ ?_
    rw [randomSubtreeLeafProb_def, T.subtreeLeafCount_eq_zero_of_gt (hT ▸ ht),
      Nat.cast_zero, zero_div]
  rw [hzero, mul_zero]

private lemma integral_binaryOffspringMeasure_aux {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂ProbabilityTheory.binaryOffspringMeasure p₀ p₁ p₂ =
      p₀ * f 0 + p₁ * f 1 + p₂ * f 2 := by
  have hi0 : Integrable f (ENNReal.ofReal p₀ • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal p₁ • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal p₂ • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [ProbabilityTheory.binaryOffspringMeasure_def, integral_add_measure (hi0.add_measure hi1) hi2,
    integral_add_measure hi0 hi1]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁,
    ENNReal.toReal_ofReal hp₂]

/-- Benchmark witness: the symmetric critical binary offspring distribution
$\pi_{1/2, 0, 1/2}$ satisfies `ProbabilityTheory.IsCriticalOffspring`, finite second moment,
$p_0 = 1/2 > 0$, and $\sigma^2 = 1 > 0$. -/
theorem exists_critical_finite_variance_offspring_witness :
    ∃ μ : Measure ℕ, ProbabilityTheory.IsCriticalOffspring μ ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ ∧ 0 < offspringProb μ 0 ∧
      offspringVariance μ = 1 := by
  let μ := ProbabilityTheory.binaryOffspringMeasure (1 / 2) 0 (1 / 2)
  have hcrit : ProbabilityTheory.IsCriticalOffspring μ :=
    ProbabilityTheory.isCriticalOffspring_binaryOffspringMeasure
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := by
    dsimp [μ]
    rw [ProbabilityTheory.binaryOffspringMeasure_def]
    exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hp0 : 0 < offspringProb μ 0 := by
    dsimp [μ]
    rw [offspringProb_def, Measure.real, ProbabilityTheory.binaryOffspringMeasure_apply]
    norm_num
  have hvar : offspringVariance μ = 1 := by
    dsimp [μ]
    rw [offspringVariance_def,
      integral_binaryOffspringMeasure_aux (by norm_num) le_rfl (by norm_num)]
    norm_num
  exact ⟨μ, hcrit, h2, hp0, hvar⟩

end GaltonWatsonTreeLaw

end Papers.arxiv_2305_03690
