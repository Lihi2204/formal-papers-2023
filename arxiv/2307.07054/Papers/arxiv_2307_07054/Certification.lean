module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.HamiltonTutte

/-!
# Hamilton-Tutte Certificate Storage and Depth-First Verification

This module formalizes stored Hamilton-Tutte certificate trees (`httree` and `htnode`) and their
independent depth-first verification algorithm from Cook, Helsgaun, Hougardy, and Schroeder
(`arXiv:2307.07054v1`, Section 4, lines 854–933), proved under standard Lean axioms:

1. **Certificate tree storage without leaves (Section 4.1, lines 869–891)**:
   elimination target tags `HTElimTarget` (edge elimination, edge fixing, and pair elimination),
   stored non-leaf tree nodes `HTCertNode` recording the incoming Hamilton reveal, Tutte move, and
   non-leaf child list (with `HTCertNode.nodeCount` and `HTCertNode.depth`), and certificate tree
   headers `HTCertTree` (`httree`).
2. **Depth-first verification run (Section 4.2, lines 919–933)**:
   the mutually recursive verification procedures `verifyHTCertNode` and `verifyHTCertReveal`,
   their soundness theorems (`isIncompatible_of_verifyHTCertNode_eq_true`,
   `isIncompatible_of_verifyHTCertReveal_eq_true`), target-specific soundness theorems for single
   edges (`isEliminatedEdge_of_verifyHTCertNode`), general $e$-centered paths
   (`isEliminatedEdge_of_verifyHTCertNodes_centeredPath`), two-edge non-pairs
   (`isIncompatible_pair_of_verifyHTCertNode`), and fixed edges
   (`isFixedEdge_of_verifyHTCertNodes`), together with full header-and-tree verification
   `HTCertTree.verify` (`HTCertTree.isEliminatedEdge_of_verify_eq_true`,
   `HTCertTree.isIncompatible_pair_of_verify_eq_true`, `HTCertTree.isFixedEdge_of_verify_all`).
3. **Leaf-omission compression from game trees (Section 4.1–4.2, lines 874–876 and 925–930)**:
   converting a `HTGameTree` to a stored `Option (HTCertNode V)` by dropping leaf nodes
   (`HTCertNode.fromHTGameTree`) and proving completeness of depth-first verification for every
   valid winning game tree (`verifyHTCertNode_fromHTGameTree_eq_true`).

## Main declarations

* `Papers.arxiv_2307_07054.HTElimTarget`: Target tag of a stored certificate tree (edge
  elimination, edge fixing, or pair elimination).
* `Papers.arxiv_2307_07054.HTCertNode`, `Papers.arxiv_2307_07054.HTCertNode.hamiltonReveal`,
  `Papers.arxiv_2307_07054.HTCertNode.tutteMove`,
  `Papers.arxiv_2307_07054.HTCertNode.children`,
  `Papers.arxiv_2307_07054.HTCertNode.nodeCount`,
  `Papers.arxiv_2307_07054.HTCertNode.depth`: Stored non-leaf certificate nodes and size/depth
  metrics.
* `Papers.arxiv_2307_07054.HTCertTree`: Certificate tree header (`httree`) pairing a target,
  root node, and construction parameters.
* `Papers.arxiv_2307_07054.verifyHTCertNode`, `Papers.arxiv_2307_07054.verifyHTCertReveal`:
  Depth-first certificate verification procedures.
* `Papers.arxiv_2307_07054.isIncompatible_of_verifyHTCertNode_eq_true`,
  `Papers.arxiv_2307_07054.isIncompatible_of_verifyHTCertReveal_eq_true`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_verifyHTCertNode`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_verifyHTCertNodes_centeredPath`,
  `Papers.arxiv_2307_07054.isIncompatible_pair_of_verifyHTCertNode`,
  `Papers.arxiv_2307_07054.isFixedEdge_of_verifyHTCertNodes`: Soundness of depth-first
  verification for edge sets, edges, non-pairs, and fixed edges.
* `Papers.arxiv_2307_07054.HTCertTree.verify`,
  `Papers.arxiv_2307_07054.HTCertTree.isEliminatedEdge_of_verify_eq_true`,
  `Papers.arxiv_2307_07054.HTCertTree.isIncompatible_pair_of_verify_eq_true`,
  `Papers.arxiv_2307_07054.HTCertTree.isFixedEdge_of_verify_all`: Full certificate tree
  verification and target soundness.
* `Papers.arxiv_2307_07054.HTCertNode.fromHTGameTree`,
  `Papers.arxiv_2307_07054.verifyHTCertNode_fromHTGameTree_eq_true`: Leaf-omission compression
  of a Hamilton-Tutte game tree and completeness of depth-first verification.

## Source correspondence

* Section 4 (`\label{section_certification}`, lines 854–867): independent certification of
  local elimination results from remote or untrusted runs.
* Section 4.1 (`\subsection{Hamilton-Tutte tree storage}`, lines 869–891): `httree` and `htnode`
  storage omitting leaf nodes.
* Section 4.2 (`\subsection{Verification run}`, lines 919–933): depth-first certificate
  verification against all Hamilton reveals at each stored node.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Section 4.1: Stored Hamilton-Tutte certificate trees (`HTCertNode`, `HTCertTree`) -/

section CertDataStructures

/-- Target type of a stored Hamilton-Tutte certificate tree: edge elimination, edge fixing, or
two-edge pair (non-pair) elimination. -/
inductive HTElimTarget (V : Type*) where
  /-- Edge elimination target for an undirected edge `e : Sym2 V`. -/
  | edgeElim (e : Sym2 V) : HTElimTarget V
  /-- Edge fixing target for an undirected edge `s(a, b)` with endpoints `a b : V`. -/
  | edgeFix (a b : V) : HTElimTarget V
  /-- Non-pair elimination target for a two-edge path $x - y - z$ (`{s(x, y), s(y, z)}`). -/
  | pairElim (x y z : V) : HTElimTarget V
  deriving DecidableEq

instance {V : Type*} [Inhabited V] : Inhabited (HTElimTarget V) :=
  ⟨.edgeFix default default⟩

/-- A stored non-leaf node (`htnode`) of a Hamilton-Tutte certificate tree: leaf nodes are omitted
from storage; each stored non-leaf node records the incoming `hamiltonReveal` from its parent (or
the initial edge set at the root), its `tutteMove : V`, and the list `children` of non-leaf child
certificate nodes. -/
inductive HTCertNode (V : Type*) where
  /-- Construct a non-leaf certificate node with incoming `hamiltonReveal`, `tutteMove`, and
  non-leaf `children`. -/
  | mk (hamiltonReveal : Finset (Sym2 V)) (tutteMove : V)
      (children : List (HTCertNode V)) : HTCertNode V

instance {V : Type*} [Inhabited V] : Inhabited (HTCertNode V) :=
  ⟨.mk ∅ default []⟩

variable {V : Type*}

/-- The Hamilton reveal edge set stored at a certificate node `HTCertNode`. -/
def HTCertNode.hamiltonReveal : HTCertNode V → Finset (Sym2 V)
  | .mk H _ _ => H

/-- The Tutte vertex move stored at a certificate node `HTCertNode`. -/
def HTCertNode.tutteMove : HTCertNode V → V
  | .mk _ v _ => v

/-- The list of non-leaf child nodes stored at a certificate node `HTCertNode`. -/
def HTCertNode.children : HTCertNode V → List (HTCertNode V)
  | .mk _ _ cs => cs

@[simp, grind =]
lemma HTCertNode.hamiltonReveal_mk (H : Finset (Sym2 V)) (v : V)
    (cs : List (HTCertNode V)) :
    (HTCertNode.mk H v cs).hamiltonReveal = H := by rfl

@[simp, grind =]
lemma HTCertNode.tutteMove_mk (H : Finset (Sym2 V)) (v : V)
    (cs : List (HTCertNode V)) :
    (HTCertNode.mk H v cs).tutteMove = v := by rfl

@[simp, grind =]
lemma HTCertNode.children_mk (H : Finset (Sym2 V)) (v : V)
    (cs : List (HTCertNode V)) :
    (HTCertNode.mk H v cs).children = cs := by rfl

/-- Total number of stored non-leaf nodes in a certificate subtree. -/
def HTCertNode.nodeCount : HTCertNode V → ℕ
  | .mk _ _ children => 1 + children.foldr (fun c acc ↦ c.nodeCount + acc) 0

@[simp, grind =]
lemma HTCertNode.nodeCount_mk (H : Finset (Sym2 V)) (v : V) (children : List (HTCertNode V)) :
    (HTCertNode.mk H v children).nodeCount =
      1 + children.foldr (fun c acc ↦ c.nodeCount + acc) 0 := by
  rw [HTCertNode.nodeCount]

/-- Maximum depth of a stored certificate subtree. -/
def HTCertNode.depth : HTCertNode V → ℕ
  | .mk _ _ children => 1 + children.foldr (fun c acc ↦ max c.depth acc) 0

@[simp, grind =]
lemma HTCertNode.depth_mk (H : Finset (Sym2 V)) (v : V) (children : List (HTCertNode V)) :
    (HTCertNode.mk H v children).depth =
      1 + children.foldr (fun c acc ↦ max c.depth acc) 0 := by
  rw [HTCertNode.depth]

/-- Header and root data structure (`httree`) for a stored Hamilton-Tutte certificate tree,
recording the elimination target, root non-leaf node, and construction parameters. -/
structure HTCertTree (V : Type*) where
  /-- Elimination target type (edge elimination, edge fixing, or pair elimination). -/
  target : HTElimTarget V
  /-- Root node of the stored Hamilton-Tutte certificate tree. -/
  root : HTCertNode V
  /-- Configured upper bound on the number of stored nodes in the tree. -/
  maxCount : ℕ
  /-- Configured upper bound on the depth of the stored tree. -/
  maxDepth : ℕ
  /-- Bootstrap parameter level used in the tree's construction. -/
  level : ℕ

instance [Inhabited V] : Inhabited (HTCertTree V) :=
  ⟨{ target := default, root := default, maxCount := 1, maxDepth := 1, level := 1 }⟩

end CertDataStructures

/-! ### Section 4.2: Depth-first verification run and soundness -/

section VerificationRun

variable {V : Type*} [Fintype V] [DecidableEq V]

mutual

/-- Depth-first verification of a stored certificate node `x = mk reveal v children` with parent
edge set `parentEdges`: forms `Px = parentEdges ∪ reveal` and verifies every Hamilton reveal
`H ∈ hamiltonReveals G Px v` against `children` via `verifyHTCertReveal`. -/
def verifyHTCertNode (G : SimpleGraph V) [DecidableRel G.Adj]
    (verifyLeafIncompatible : Finset (Sym2 V) → Bool)
    (parentEdges : Finset (Sym2 V)) : HTCertNode V → Bool
  | .mk reveal v children =>
      let Px := parentEdges ∪ reveal
      decide (∀ H ∈ hamiltonReveals G Px v,
        verifyHTCertReveal G verifyLeafIncompatible Px H children = true)

/-- Depth-first verification of an individual Hamilton reveal `H` at node edge set `Px` against
the stored non-leaf child list `children`:
* if a stored child `c ∈ children` has `c.hamiltonReveal = H`, recursively verify `c` with parent
  edge set `Px`;
* otherwise, verify that the leaf edge set `Px ∪ H` is incompatible with TSP optimality using
  `verifyLeafIncompatible (Px ∪ H)`. -/
def verifyHTCertReveal (G : SimpleGraph V) [DecidableRel G.Adj]
    (verifyLeafIncompatible : Finset (Sym2 V) → Bool)
    (Px H : Finset (Sym2 V)) : List (HTCertNode V) → Bool
  | [] => verifyLeafIncompatible (Px ∪ H)
  | c :: cs =>
      if c.hamiltonReveal = H then
        verifyHTCertNode G verifyLeafIncompatible Px c
      else
        verifyHTCertReveal G verifyLeafIncompatible Px H cs

end

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma verifyHTCertReveal_nil (verifyLeafIncompatible : Finset (Sym2 V) → Bool)
    (Px H : Finset (Sym2 V)) :
    verifyHTCertReveal G verifyLeafIncompatible Px H [] = verifyLeafIncompatible (Px ∪ H) := by
  rfl

@[simp, grind =]
lemma verifyHTCertReveal_cons (verifyLeafIncompatible : Finset (Sym2 V) → Bool)
    (Px H : Finset (Sym2 V)) (c : HTCertNode V) (cs : List (HTCertNode V)) :
    verifyHTCertReveal G verifyLeafIncompatible Px H (c :: cs) =
      if c.hamiltonReveal = H then
        verifyHTCertNode G verifyLeafIncompatible Px c
      else
        verifyHTCertReveal G verifyLeafIncompatible Px H cs := by rfl

@[simp, grind =]
lemma verifyHTCertNode_mk (verifyLeafIncompatible : Finset (Sym2 V) → Bool)
    (parentEdges reveal : Finset (Sym2 V)) (v : V) (children : List (HTCertNode V)) :
    verifyHTCertNode G verifyLeafIncompatible parentEdges (.mk reveal v children) =
      decide (∀ H ∈ hamiltonReveals G (parentEdges ∪ reveal) v,
        verifyHTCertReveal G verifyLeafIncompatible (parentEdges ∪ reveal) H children = true) := by
  rfl

lemma verifyHTCertNode_mk_eq_true_iff {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    {parentEdges reveal : Finset (Sym2 V)} {v : V} {children : List (HTCertNode V)} :
    verifyHTCertNode G verifyLeafIncompatible parentEdges (.mk reveal v children) = true ↔
      ∀ H ∈ hamiltonReveals G (parentEdges ∪ reveal) v,
        verifyHTCertReveal G verifyLeafIncompatible (parentEdges ∪ reveal) H children = true := by
  simp [verifyHTCertNode_mk]

mutual

/-- **Soundness of Depth-First Certificate Verification (`verifyHTCertNode`)**: if
`verifyLeafIncompatible` soundly certifies incompatibility of leaf edge sets with TSP optimality,
then `verifyHTCertNode G verifyLeafIncompatible parentEdges node = true` implies that
`parentEdges ∪ node.hamiltonReveal` is incompatible with TSP optimality. -/
theorem isIncompatible_of_verifyHTCertNode_eq_true {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {parentEdges : Finset (Sym2 V)} {node : HTCertNode V}
    (hVer : verifyHTCertNode G verifyLeafIncompatible parentEdges node = true) :
    IsIncompatible G d (parentEdges ∪ node.hamiltonReveal) := by
  rcases node with ⟨reveal, v, children⟩
  rw [HTCertNode.hamiltonReveal_mk]
  rw [verifyHTCertNode_mk_eq_true_iff] at hVer
  refine isIncompatible_of_forall_hamiltonReveals v fun H hH ↦ ?_
  exact isIncompatible_of_verifyHTCertReveal_eq_true hLeaf (hVer H hH)

/-- Soundness of `verifyHTCertReveal` for an individual Hamilton reveal `H` against a stored
non-leaf child list `children`. -/
theorem isIncompatible_of_verifyHTCertReveal_eq_true {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {Px H : Finset (Sym2 V)} {children : List (HTCertNode V)}
    (hVer : verifyHTCertReveal G verifyLeafIncompatible Px H children = true) :
    IsIncompatible G d (Px ∪ H) := by
  cases children with
  | nil =>
    rw [verifyHTCertReveal_nil] at hVer
    exact hLeaf (Px ∪ H) hVer
  | cons c cs =>
    rw [verifyHTCertReveal_cons] at hVer
    split_ifs at hVer with hEq
    · rw [← hEq]
      exact isIncompatible_of_verifyHTCertNode_eq_true hLeaf hVer
    · exact isIncompatible_of_verifyHTCertReveal_eq_true hLeaf hVer

end

/-- **Edge Elimination Certificate Soundness ($t = 1$)**: if a stored Hamilton-Tutte certificate
root node `root` with `root.hamiltonReveal = {e}` passes depth-first verification
(`verifyHTCertNode G verifyLeafIncompatible ∅ root = true`), then `e` is eliminated from
`(G, d)`. -/
theorem isEliminatedEdge_of_verifyHTCertNode {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {e : Sym2 V} {root : HTCertNode V}
    (hRoot : root.hamiltonReveal = {e})
    (hVer : verifyHTCertNode G verifyLeafIncompatible ∅ root = true) :
    IsEliminatedEdge G d e := by
  rw [isEliminatedEdge_iff_isIncompatible_singleton]
  have hInc := isIncompatible_of_verifyHTCertNode_eq_true hLeaf hVer
  rwa [empty_union, hRoot] at hInc

/-- **General $e$-Centered Path Edge Elimination Certificate Soundness**: for any initial path
length `1 ≤ t < Fintype.card V`, if every $e$-centered path `F₀ ∈ centeredPathWitnessFamily G e t`
has a stored certificate root `roots F₀` with `(roots F₀).hamiltonReveal = F₀` passing depth-first
verification, then `e` is eliminated from `(G, d)`. -/
theorem isEliminatedEdge_of_verifyHTCertNodes_centeredPath {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {e : Sym2 V} {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t < Fintype.card V)
    (roots : Finset (Sym2 V) → HTCertNode V)
    (hRoot : ∀ F₀ ∈ centeredPathWitnessFamily G e t, (roots F₀).hamiltonReveal = F₀)
    (hVer : ∀ F₀ ∈ centeredPathWitnessFamily G e t,
      verifyHTCertNode G verifyLeafIncompatible ∅ (roots F₀) = true) :
    IsEliminatedEdge G d e := by
  refine isEliminatedEdge_of_isEdgeWitnessFamily
    (isEdgeWitnessFamily_centeredPathWitnessFamily ht₁ ht₂) ?_
  intro F₀ hF₀
  have hInc := isIncompatible_of_verifyHTCertNode_eq_true hLeaf (hVer F₀ hF₀)
  rwa [empty_union, hRoot F₀ hF₀] at hInc

/-- **Non-Pair Elimination Certificate Soundness**: if a stored Hamilton-Tutte certificate root
node `root` with `root.hamiltonReveal = {s(x, y), s(y, z)}` passes depth-first verification, then
the two-edge path `{s(x, y), s(y, z)}` is incompatible with TSP optimality. -/
theorem isIncompatible_pair_of_verifyHTCertNode {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {x y z : V} {root : HTCertNode V}
    (hRoot : root.hamiltonReveal = {s(x, y), s(y, z)})
    (hVer : verifyHTCertNode G verifyLeafIncompatible ∅ root = true) :
    IsIncompatible G d {s(x, y), s(y, z)} := by
  have hInc := isIncompatible_of_verifyHTCertNode_eq_true hLeaf hVer
  rwa [empty_union, hRoot] at hInc

/-- **Edge Fixing Certificate Soundness**: if for every 4-edge candidate set
`F ∈ edgeFixingCandidateSets G a b` there is a stored Hamilton-Tutte certificate root `roots F`
with `(roots F).hamiltonReveal = F` passing depth-first verification, then `s(a, b)` is a fixed
edge in `(G, d)`. -/
theorem isFixedEdge_of_verifyHTCertNodes {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {a b : V} (roots : Finset (Sym2 V) → HTCertNode V)
    (hRoot : ∀ F ∈ edgeFixingCandidateSets G a b, (roots F).hamiltonReveal = F)
    (hVer : ∀ F ∈ edgeFixingCandidateSets G a b,
      verifyHTCertNode G verifyLeafIncompatible ∅ (roots F) = true) :
    IsFixedEdge G d s(a, b) := by
  refine isFixedEdge_of_edgeFixingCandidates_incompatible fun F hF ↦ ?_
  have hInc := isIncompatible_of_verifyHTCertNode_eq_true hLeaf (hVer F hF)
  rwa [empty_union, hRoot F hF] at hInc

omit [DecidableRel G.Adj] in
/-- Full verification of a stored Hamilton-Tutte certificate tree `tree : HTCertTree V`: checks
the node-count and depth bounds (`tree.root.nodeCount ≤ tree.maxCount` and
`tree.root.depth ≤ tree.maxDepth`), checks that `tree.root.hamiltonReveal` matches `tree.target`,
and runs the depth-first verification `verifyHTCertNode G verifyLeafIncompatible ∅ tree.root`. -/
def HTCertTree.verify (G : SimpleGraph V) [DecidableRel G.Adj]
    (verifyLeafIncompatible : Finset (Sym2 V) → Bool)
    (tree : HTCertTree V) : Bool :=
  decide (tree.root.nodeCount ≤ tree.maxCount ∧ tree.root.depth ≤ tree.maxDepth) &&
  match tree.target with
  | .edgeElim e =>
      decide (tree.root.hamiltonReveal = {e}) &&
        verifyHTCertNode G verifyLeafIncompatible ∅ tree.root
  | .pairElim x y z =>
      decide (tree.root.hamiltonReveal = {s(x, y), s(y, z)}) &&
        verifyHTCertNode G verifyLeafIncompatible ∅ tree.root
  | .edgeFix a b =>
      decide (tree.root.hamiltonReveal ∈ edgeFixingCandidateSets G a b) &&
        verifyHTCertNode G verifyLeafIncompatible ∅ tree.root

omit [DecidableRel G.Adj] in
lemma HTCertTree.verify_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (verifyLeafIncompatible : Finset (Sym2 V) → Bool)
    (tree : HTCertTree V) :
    tree.verify G verifyLeafIncompatible =
      (decide (tree.root.nodeCount ≤ tree.maxCount ∧ tree.root.depth ≤ tree.maxDepth) &&
      match tree.target with
      | .edgeElim e =>
          decide (tree.root.hamiltonReveal = {e}) &&
            verifyHTCertNode G verifyLeafIncompatible ∅ tree.root
      | .pairElim x y z =>
          decide (tree.root.hamiltonReveal = {s(x, y), s(y, z)}) &&
            verifyHTCertNode G verifyLeafIncompatible ∅ tree.root
      | .edgeFix a b =>
          decide (tree.root.hamiltonReveal ∈ edgeFixingCandidateSets G a b) &&
            verifyHTCertNode G verifyLeafIncompatible ∅ tree.root) := by rfl

/-- If an `HTCertTree` with target `.edgeElim e` passes `HTCertTree.verify`, then `e` is
eliminated from `(G, d)`. -/
theorem HTCertTree.isEliminatedEdge_of_verify_eq_true {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {tree : HTCertTree V} {e : Sym2 V} (hTarget : tree.target = .edgeElim e)
    (hVer : tree.verify G verifyLeafIncompatible = true) :
    IsEliminatedEdge G d e := by
  simp only [HTCertTree.verify_def, hTarget, Bool.and_eq_true, decide_eq_true_eq] at hVer
  exact isEliminatedEdge_of_verifyHTCertNode hLeaf hVer.2.1 hVer.2.2

/-- If an `HTCertTree` with target `.pairElim x y z` passes `HTCertTree.verify`, then the
two-edge path `{s(x, y), s(y, z)}` is incompatible with TSP optimality. -/
theorem HTCertTree.isIncompatible_pair_of_verify_eq_true {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {tree : HTCertTree V} {x y z : V} (hTarget : tree.target = .pairElim x y z)
    (hVer : tree.verify G verifyLeafIncompatible = true) :
    IsIncompatible G d {s(x, y), s(y, z)} := by
  simp only [HTCertTree.verify_def, hTarget, Bool.and_eq_true, decide_eq_true_eq] at hVer
  exact isIncompatible_pair_of_verifyHTCertNode hLeaf hVer.2.1 hVer.2.2

/-- If every 4-edge candidate set `F ∈ edgeFixingCandidateSets G a b` has a stored certificate
tree `trees F` targeting `.edgeFix a b` with root reveal `F` that passes `HTCertTree.verify`,
then `s(a, b)` is a fixed edge in `(G, d)`. -/
theorem HTCertTree.isFixedEdge_of_verify_all {d : Sym2 V → ℝ}
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    (hLeaf : ∀ F, verifyLeafIncompatible F = true → IsIncompatible G d F)
    {a b : V} (trees : Finset (Sym2 V) → HTCertTree V)
    (hTarget : ∀ F ∈ edgeFixingCandidateSets G a b, (trees F).target = .edgeFix a b)
    (hRoot : ∀ F ∈ edgeFixingCandidateSets G a b, (trees F).root.hamiltonReveal = F)
    (hVer : ∀ F ∈ edgeFixingCandidateSets G a b,
      (trees F).verify G verifyLeafIncompatible = true) :
    IsFixedEdge G d s(a, b) := by
  refine isFixedEdge_of_verifyHTCertNodes hLeaf (fun F ↦ (trees F).root) hRoot fun F hF ↦ ?_
  have hV := hVer F hF
  simp only [HTCertTree.verify_def, hTarget F hF, Bool.and_eq_true, decide_eq_true_eq] at hV
  exact hV.2.2

end VerificationRun

/-! ### Section 4.1–4.2: Leaf-omission compression from `HTGameTree` and completeness -/

section GameTreeCompression

variable {V : Type*} [DecidableEq V]

/-- Compress a Hamilton-Tutte game tree `HTGameTree V` into an optional stored certificate node
`Option (HTCertNode V)` relative to `parentEdges`, omitting all leaf nodes and recording the
incremental reveal `F \ parentEdges` at each non-leaf node. -/
def HTCertNode.fromHTGameTree (parentEdges : Finset (Sym2 V)) :
    HTGameTree V → Option (HTCertNode V)
  | .leaf _ => none
  | .node F v children =>
      some (.mk (F \ parentEdges) v (children.filterMap (HTCertNode.fromHTGameTree F)))

@[simp, grind =]
lemma HTCertNode.fromHTGameTree_leaf (parentEdges F : Finset (Sym2 V)) :
    HTCertNode.fromHTGameTree parentEdges (.leaf F) = none := by
  rw [HTCertNode.fromHTGameTree]

@[simp, grind =]
lemma HTCertNode.fromHTGameTree_node (parentEdges F : Finset (Sym2 V)) (v : V)
    (children : List (HTGameTree V)) :
    HTCertNode.fromHTGameTree parentEdges (.node F v children) =
      some (.mk (F \ parentEdges) v (children.filterMap (HTCertNode.fromHTGameTree F))) := by
  rw [HTCertNode.fromHTGameTree]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma disjoint_of_mem_hamiltonReveals {F H : Finset (Sym2 V)} {v : V}
    (hH : H ∈ hamiltonReveals G F v) :
    Disjoint F H := by
  rw [hamiltonReveals_def] at hH
  split_ifs at hH with h0 h1
  · obtain ⟨⟨u, w⟩, _, rfl⟩ := mem_image.mp hH
    rw [Finset.disjoint_left]
    intro e heF heH
    have hv : v ∈ e := by
      simp only [mem_insert, mem_singleton] at heH
      rcases heH with rfl | rfl
      · exact Sym2.mem_mk_left v u
      · exact Sym2.mem_mk_left v w
    have hmem : e ∈ incidentEdges F v := mem_incidentEdges_iff.mpr ⟨heF, hv⟩
    have hpos : 0 < incidentDegree F v := by
      rw [incidentDegree_def]
      exact Finset.card_pos.mpr ⟨e, hmem⟩
    lia
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hH
    rw [mem_filter] at hw
    exact disjoint_singleton_right.mpr hw.2
  · rw [mem_singleton.mp hH]
    exact disjoint_empty_right F

private lemma verifyHTCertReveal_eq_true_of_mem_or_leaf
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool}
    {Px H : Finset (Sym2 V)} {cs : List (HTCertNode V)}
    (hNodes : ∀ c ∈ cs, c.hamiltonReveal = H →
      verifyHTCertNode G verifyLeafIncompatible Px c = true)
    (hCov : (∃ c ∈ cs, c.hamiltonReveal = H) ∨ verifyLeafIncompatible (Px ∪ H) = true) :
    verifyHTCertReveal G verifyLeafIncompatible Px H cs = true := by
  induction cs with
  | nil =>
    rw [verifyHTCertReveal_nil]
    rcases hCov with ⟨c, hc, _⟩ | hLeaf
    · simp at hc
    · exact hLeaf
  | cons c cs ih =>
    rw [verifyHTCertReveal_cons]
    split_ifs with hEq
    · exact hNodes c (List.mem_cons_self) hEq
    · refine ih (fun c' hc' ↦ hNodes c' (List.mem_cons_of_mem c hc')) ?_
      rcases hCov with ⟨c', hc', hc'Eq⟩ | hLeaf
      · rcases List.mem_cons.mp hc' with rfl | hc'Mem
        · exact (hEq hc'Eq).elim
        · exact Or.inl ⟨c', hc'Mem, hc'Eq⟩
      · exact Or.inr hLeaf

/-- **Completeness of Leaf-Omitted Certificate Verification**: compressing any valid non-leaf
Hamilton-Tutte game tree `tree` (with `parentEdges ⊆ tree.rootEdgeSet`) whose leaf edge sets all
pass `verifyLeafIncompatible` yields a stored certificate node that passes `verifyHTCertNode`. -/
theorem verifyHTCertNode_fromHTGameTree_eq_true
    {verifyLeafIncompatible : Finset (Sym2 V) → Bool} :
    ∀ {tree : HTGameTree V} {parentEdges : Finset (Sym2 V)} {node : HTCertNode V},
      tree.IsValidFor G →
      parentEdges ⊆ tree.rootEdgeSet →
      (∀ L ∈ tree.leafEdgeSets, verifyLeafIncompatible L = true) →
      HTCertNode.fromHTGameTree parentEdges tree = some node →
      verifyHTCertNode G verifyLeafIncompatible parentEdges node = true
  | .leaf F, parentEdges, node, _, _, _, hFrom => by
    rw [HTCertNode.fromHTGameTree_leaf] at hFrom
    simp at hFrom
  | .node F v children, parentEdges, node, hValid, hSub, hLeaves, hFrom => by
    rw [HTCertNode.fromHTGameTree_node] at hFrom
    have hNode := Option.some.inj hFrom
    subst hNode
    rw [HTGameTree.isValidFor_node] at hValid
    rw [HTGameTree.rootEdgeSet_node] at hSub
    rw [verifyHTCertNode_mk_eq_true_iff]
    have hUnion : parentEdges ∪ (F \ parentEdges) = F := union_sdiff_of_subset hSub
    rw [hUnion]
    intro H hH
    refine verifyHTCertReveal_eq_true_of_mem_or_leaf ?_ ?_
    · intro c hc _
      obtain ⟨child, hchild_mem, hchild_from⟩ := List.mem_filterMap.mp hc
      obtain ⟨hF_sub, hchild_valid⟩ := hValid.2.2 child hchild_mem
      have hchild_leaves : ∀ L ∈ child.leafEdgeSets, verifyLeafIncompatible L = true :=
        fun L hL ↦ hLeaves L (HTGameTree.mem_leafEdgeSets_node.mpr ⟨child, hchild_mem, hL⟩)
      exact verifyHTCertNode_fromHTGameTree_eq_true hchild_valid hF_sub hchild_leaves hchild_from
    · obtain ⟨child, hchild_mem, hchild_root⟩ := hValid.2.1 H hH
      cases hchild : child with
      | leaf L =>
        rw [hchild, HTGameTree.rootEdgeSet_leaf] at hchild_root
        refine Or.inr (hLeaves (F ∪ H) ?_)
        refine HTGameTree.mem_leafEdgeSets_node.mpr ⟨child, hchild_mem, ?_⟩
        rw [hchild, HTGameTree.leafEdgeSets_leaf, hchild_root]
        exact mem_singleton_self (F ∪ H)
      | node F' v' cs' =>
        rw [hchild, HTGameTree.rootEdgeSet_node] at hchild_root
        refine Or.inl ⟨.mk (F' \ F) v' (cs'.filterMap (HTCertNode.fromHTGameTree F')), ?_, ?_⟩
        · refine List.mem_filterMap.mpr ⟨child, hchild_mem, ?_⟩
          rw [hchild, HTCertNode.fromHTGameTree_node]
        · rw [HTCertNode.hamiltonReveal_mk, hchild_root]
          exact union_sdiff_cancel_left (disjoint_of_mem_hamiltonReveals hH)

end GameTreeCompression

end Papers.arxiv_2307_07054
