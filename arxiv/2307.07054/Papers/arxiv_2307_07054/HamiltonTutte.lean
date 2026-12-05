module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.Defs
public import Papers.arxiv_2307_07054.Witnesses
public import Papers.arxiv_2307_07054.SetAndFullWitnesses
public import Papers.arxiv_2307_07054.SmallIncompatible

/-!
# Hamilton-Tutte Game Trees, Algorithm 1, Paired Tutte Moves, Thresholds, and Look-Ahead

This module formalizes the Hamilton-Tutte two-player elimination game, paired follow-up Tutte
moves, Hamilton-Tutte game trees, the backtracking tree-construction algorithm (Algorithm 1),
complexity and branching thresholds, and look-ahead 3-edge path elimination from Cook, Helsgaun,
Hougardy, and Schroeder (`arXiv:2307.07054v1`), proved under standard Lean axioms:

1. **Hamilton reveals and witness coverage (Section 1.3, lines 230–247)**:
   given a revealed edge set `F : Finset (Sym2 V)` and a Tutte vertex move `v : V`,
   `hamiltonReveals G F v` enumerates all possible Hamilton replies at `v` (pairs of incident
   edges when `v` has degree `0` in `F`, single-edge extensions when `v` is a degree-`1` path
   endpoint in `F`, and `{∅}` when `v` already has degree at least `2` in `F`), together with the
   tour coverage theorem `exists_hamiltonReveal_subset_tour`, the set-witness refinement theorem
   `isSetWitnessFamily_hamiltonReveals`, and `isIncompatible_of_forall_hamiltonReveals`.
2. **Paired $(c, d)$ follow-up Tutte-move elimination (Section 2.2, lines 489–491; Section 3.6,
   lines 817–818)**:
   `isEliminatedEdge_of_pairedTutteMoves` connects `hamiltonReveals` with
   `isIncompatible_of_pairedTutteConflict`, showing that an edge $ab$ is eliminated when $cd$ is
   absent from $G$ or incompatible with $ab$ and all non-$cd$ Hamilton reveal pairs at $(c, d)$
   are incompatible with TSP optimality.
3. **Hamilton-Tutte game trees (`HTGameTree`, Section 1.3, lines 248–267, Figure 3)**:
   inductive game trees with leaf edge sets `HTGameTree.leafEdgeSets`
   ($\mathcal{Q} = \{F_x : x \text{ is a leaf node of the game tree}\}$), complexity threshold
   compliance `HTGameTree.AllBelowThreshold`, structural validity `HTGameTree.IsValidFor`,
   witness-family generation (`HTGameTree.exists_leaf_subset_tour`,
   `HTGameTree.isSetWitnessFamily_leafEdgeSets`, `HTGameTree.isEdgeWitnessFamily_leafEdgeSets`),
   and forests of game trees rooted at initial $e$-centered paths of length $t$
   (`isEdgeWitnessFamily_biUnion_leafEdgeSets`, `isEliminatedEdge_of_winning_htGameTrees`).
4. **Backtracking search algorithm (Section 1.3, Algorithm 1, lines 274–320)**:
   the recursive backtracking procedures `tutteMoveAlgo`, `hamiltonRevealAlgo`, and
   `hamiltonTutteAlgo`, and their soundness theorems (`isIncompatible_of_tutteMoveAlgo_eq_true`,
   `isIncompatible_of_hamiltonRevealAlgo_eq_true`,
   `isEliminatedEdge_of_hamiltonTutteAlgo_eq_true`).
5. **Complexity thresholds and dynamic branching bounds (Section 2.3, lines 494–502)**:
   `HTThresholdConfig` ($|P_F| \le 5$, initial path edges, cumulative added edges, and the
   dynamic active-reveal bound `HTThresholdConfig.maxActiveReveals` switching from `5` to `1`
   once `10` or more edges have been added beyond the initial path).
6. **Three-edge path look-ahead elimination (Section 5.1.3, lines 1007–1011)**:
   `isIncompatible_threeEdgePath_of_tutteLookahead` and
   `isIncompatible_threeEdgePath_of_tutteLookahead_shorterTour`.

## Main declarations

* `Papers.arxiv_2307_07054.hamiltonReveals`: All valid Hamilton reveals in response to a Tutte
  move `v` from current edge set `F`.
* `Papers.arxiv_2307_07054.exists_hamiltonReveal_subset_tour`: Every tour containing `F`
  contains `F ∪ H` for some `H ∈ hamiltonReveals G F v`.
* `Papers.arxiv_2307_07054.isSetWitnessFamily_hamiltonReveals`: Expanding `F` by all
  `H ∈ hamiltonReveals G F v` produces an `F`-witness family.
* `Papers.arxiv_2307_07054.isEliminatedEdge_of_pairedTutteMoves`: Edge elimination via a paired
  $(c, d)$ Tutte move when $cd$ is absent from $G$ or incompatible with $ab$.
* `Papers.arxiv_2307_07054.HTGameTree`, `Papers.arxiv_2307_07054.HTGameTree.rootEdgeSet`,
  `Papers.arxiv_2307_07054.HTGameTree.leafEdgeSets`,
  `Papers.arxiv_2307_07054.HTGameTree.AllBelowThreshold`,
  `Papers.arxiv_2307_07054.HTGameTree.IsValidFor`: Hamilton-Tutte game trees and their
  structural invariants.
* `Papers.arxiv_2307_07054.HTGameTree.exists_leaf_subset_tour`,
  `Papers.arxiv_2307_07054.HTGameTree.isSetWitnessFamily_leafEdgeSets`,
  `Papers.arxiv_2307_07054.HTGameTree.isEdgeWitnessFamily_leafEdgeSets`,
  `Papers.arxiv_2307_07054.isEdgeWitnessFamily_biUnion_leafEdgeSets`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_winning_htGameTrees`: Witness-family and
  edge-elimination theorems for Hamilton-Tutte game trees.
* `Papers.arxiv_2307_07054.tutteMoveAlgo`, `Papers.arxiv_2307_07054.hamiltonRevealAlgo`,
  `Papers.arxiv_2307_07054.hamiltonTutteAlgo`: Algorithm 1 backtracking functions.
* `Papers.arxiv_2307_07054.isIncompatible_of_tutteMoveAlgo_eq_true`,
  `Papers.arxiv_2307_07054.isIncompatible_of_hamiltonRevealAlgo_eq_true`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_hamiltonTutteAlgo_eq_true`: Soundness of
  Algorithm 1.
* `Papers.arxiv_2307_07054.HTThresholdConfig`,
  `Papers.arxiv_2307_07054.HTThresholdConfig.maxActiveReveals`: Complexity thresholds and
  dynamic active-reveal bound (`5` switching to `1` at `+ 10` added edges).
* `Papers.arxiv_2307_07054.isIncompatible_threeEdgePath_of_tutteLookahead`,
  `Papers.arxiv_2307_07054.isIncompatible_threeEdgePath_of_tutteLookahead_shorterTour`:
  Look-ahead Tutte elimination for three-edge paths.

## Source correspondence

* Section 1.3 (`\label{section_ht}`, lines 224–325, Figure 3, Algorithm 1 `\label{algo_HT}`):
  Hamilton reveals, Hamilton-Tutte game trees, witness family of leaf edge sets, and the
  backtracking search procedure (`HamiltonTutte`, `TutteMove`, `HamiltonReveal`).
* Section 2.2 (lines 489–491) and Section 3.6 (lines 817–818): paired $(c, d)$ follow-up Tutte
  moves where $cd \notin E(G)$ or $\{ab, cd\}$ is incompatible.
* Section 2.3 (`\subsection{Thresholds}`, lines 494–502): $|P_F| \le 5$, $|F|$ threshold, and the
  active Hamilton reveal bound switching from $5$ to $1$ after $10$ added edges.
* Section 5.1.3 (lines 1007–1011): 3-edge path look-ahead Tutte elimination.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Section 1.3: Hamilton reveals and witness coverage -/

section HamiltonReveals

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite family of Hamilton reveals in `G` in response to a Tutte vertex move `v : V` from
current revealed edge set `F : Finset (Sym2 V)`:
* if `incidentDegree F v = 0` (`v` is not yet in any path of $P_F$), Hamilton reveals a pair of
  distinct incident edges `{s(v, u), s(v, w)}` in `G`;
* if `incidentDegree F v = 1` (`v` is an endpoint of a path in $P_F$), Hamilton reveals a single
  new incident edge `{s(v, w)}` in `G` with `s(v, w) ∉ F`;
* if `2 ≤ incidentDegree F v` (both tour edges at `v` are already revealed in `F`), the reveal
  adds no edges (`{∅}`). -/
def hamiltonReveals (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (v : V) : Finset (Finset (Sym2 V)) :=
  if incidentDegree F v = 0 then
    ((G.neighborFinset v).offDiag).image (fun uw ↦ {s(v, uw.1), s(v, uw.2)})
  else if incidentDegree F v = 1 then
    ((G.neighborFinset v).filter (fun w ↦ s(v, w) ∉ F)).image (fun w ↦ {s(v, w)})
  else
    {∅}

lemma hamiltonReveals_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (v : V) :
    hamiltonReveals G F v =
      if incidentDegree F v = 0 then
        ((G.neighborFinset v).offDiag).image (fun uw ↦ {s(v, uw.1), s(v, uw.2)})
      else if incidentDegree F v = 1 then
        ((G.neighborFinset v).filter (fun w ↦ s(v, w) ∉ F)).image (fun w ↦ {s(v, w)})
      else
        {∅} := by rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma hamiltonReveals_of_incidentDegree_eq_zero {F : Finset (Sym2 V)} {v : V}
    (h : incidentDegree F v = 0) :
    hamiltonReveals G F v =
      ((G.neighborFinset v).offDiag).image (fun uw ↦ {s(v, uw.1), s(v, uw.2)}) := by
  simp [hamiltonReveals_def, h]

@[simp, grind =]
lemma hamiltonReveals_of_incidentDegree_eq_one {F : Finset (Sym2 V)} {v : V}
    (h : incidentDegree F v = 1) :
    hamiltonReveals G F v =
      ((G.neighborFinset v).filter (fun w ↦ s(v, w) ∉ F)).image (fun w ↦ {s(v, w)}) := by
  simp [hamiltonReveals_def, h]

@[simp, grind =]
lemma hamiltonReveals_of_two_le_incidentDegree {F : Finset (Sym2 V)} {v : V}
    (h : 2 ≤ incidentDegree F v) :
    hamiltonReveals G F v = {∅} := by
  have h0 : incidentDegree F v ≠ 0 := by lia
  have h1 : incidentDegree F v ≠ 1 := by lia
  simp [hamiltonReveals_def, h0, h1]

/-- Every Hamilton reveal `H ∈ hamiltonReveals G F v` is a subset of `G.edgeFinset`. -/
theorem subset_edgeFinset_of_mem_hamiltonReveals {F H : Finset (Sym2 V)} {v : V}
    (hH : H ∈ hamiltonReveals G F v) :
    H ⊆ G.edgeFinset := by
  rw [hamiltonReveals_def] at hH
  split_ifs at hH with h0 h1
  · obtain ⟨⟨u, w⟩, huw, rfl⟩ := mem_image.mp hH
    rw [mem_offDiag, mem_neighborFinset, mem_neighborFinset] at huw
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_edgeFinset.mpr huw.1
    · exact mem_edgeFinset.mpr huw.2.1
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hH
    rw [mem_filter, mem_neighborFinset] at hw
    intro e he
    rw [mem_singleton.mp he]
    exact mem_edgeFinset.mpr hw.1
  · rw [mem_singleton.mp hH]
    exact empty_subset _

/-- **Fundamental Hamilton Reveal Coverage Theorem**: for any tour `T : Tour G` containing
`F ⊆ T.edgeSet` and any Tutte move `v : V`, there exists a Hamilton reveal
`H ∈ hamiltonReveals G F v` such that `F ∪ H ⊆ T.edgeSet`. -/
theorem exists_hamiltonReveal_subset_tour (T : Tour G) {F : Finset (Sym2 V)}
    (hF : F ⊆ T.edgeSet) (v : V) :
    ∃ H ∈ hamiltonReveals G F v, F ∪ H ⊆ T.edgeSet := by
  obtain ⟨x, y, hxy, hvx, hvy, hinc⟩ := T.exists_incidentEdges_eq_pair v
  have hvxT : s(v, x) ∈ T.edgeSet := by
    have : s(v, x) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
    exact (mem_incidentEdges_iff.mp this).1
  have hvyT : s(v, y) ∈ T.edgeSet := by
    have : s(v, y) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
    exact (mem_incidentEdges_iff.mp this).1
  by_cases h0 : incidentDegree F v = 0
  · refine ⟨{s(v, x), s(v, y)}, ?_, ?_⟩
    · rw [hamiltonReveals_of_incidentDegree_eq_zero h0, mem_image]
      refine ⟨(x, y), mem_offDiag.mpr ⟨?_, ?_, hxy⟩, rfl⟩
      · exact (G.mem_neighborFinset v x).mpr hvx
      · exact (G.mem_neighborFinset v y).mpr hvy
    · refine union_subset hF ?_
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact hvxT
      · exact hvyT
  · by_cases h1 : incidentDegree F v = 1
    · have hnot_both : ¬(s(v, x) ∈ F ∧ s(v, y) ∈ F) := by
        rintro ⟨hxF, hyF⟩
        have hsub : ({s(v, x), s(v, y)} : Finset (Sym2 V)) ⊆ incidentEdges F v := by
          intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_incidentEdges_iff.mpr ⟨hxF, Sym2.mem_mk_left v x⟩
          · exact mem_incidentEdges_iff.mpr ⟨hyF, Sym2.mem_mk_left v y⟩
        have hne : s(v, x) ≠ s(v, y) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, hxv⟩
          · exact hxy h
          · exact hvx.ne hxv.symm
        have hcard : 2 ≤ incidentDegree F v := by
          rw [incidentDegree_def, ← card_pair hne]
          exact card_le_card hsub
        lia
      by_cases hxF : s(v, x) ∈ F
      · have hyF : s(v, y) ∉ F := fun hyF ↦ hnot_both ⟨hxF, hyF⟩
        refine ⟨{s(v, y)}, ?_, union_subset hF (singleton_subset_iff.mpr hvyT)⟩
        rw [hamiltonReveals_of_incidentDegree_eq_one h1, mem_image]
        exact ⟨y, mem_filter.mpr ⟨(G.mem_neighborFinset v y).mpr hvy, hyF⟩, rfl⟩
      · refine ⟨{s(v, x)}, ?_, union_subset hF (singleton_subset_iff.mpr hvxT)⟩
        rw [hamiltonReveals_of_incidentDegree_eq_one h1, mem_image]
        exact ⟨x, mem_filter.mpr ⟨(G.mem_neighborFinset v x).mpr hvx, hxF⟩, rfl⟩
    · have hle2 : incidentDegree F v ≤ 2 := T.incidentDegree_le_two_of_subset hF v
      have h2 : 2 ≤ incidentDegree F v := by lia
      refine ⟨∅, ?_, by simp [hF]⟩
      rw [hamiltonReveals_of_two_le_incidentDegree h2]
      exact mem_singleton_self ∅

/-- **Hamilton reveal witness-family theorem**: for any edge set `F ⊆ G.edgeFinset` and any Tutte
move `v : V`, the family of extensions `(hamiltonReveals G F v).image (fun H ↦ F ∪ H)` is an
`F`-witness family in `G`. -/
theorem isSetWitnessFamily_hamiltonReveals {F : Finset (Sym2 V)}
    (hF : F ⊆ G.edgeFinset) (v : V) :
    IsSetWitnessFamily G F ((hamiltonReveals G F v).image (fun H ↦ F ∪ H)) := by
  rw [isSetWitnessFamily_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro F' hF'
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hF'
    exact union_subset hF (subset_edgeFinset_of_mem_hamiltonReveals hH)
  · intro F' hF'
    obtain ⟨H, _, rfl⟩ := mem_image.mp hF'
    exact subset_union_left
  · intro T hFT
    obtain ⟨H, hH, hsub⟩ := exists_hamiltonReveal_subset_tour T hFT v
    exact ⟨F ∪ H, mem_image_of_mem _ hH, hsub⟩

/-- If every Hamilton reveal extension `F ∪ H` (`H ∈ hamiltonReveals G F v`) at vertex `v` is
incompatible with TSP optimality, then `F` itself is incompatible with TSP optimality. -/
theorem isIncompatible_of_forall_hamiltonReveals {d : Sym2 V → ℝ} {F : Finset (Sym2 V)}
    (v : V) (hInc : ∀ H ∈ hamiltonReveals G F v, IsIncompatible G d (F ∪ H)) :
    IsIncompatible G d F := by
  rw [isIncompatible_iff]
  intro T hT hFT
  obtain ⟨H, hH, hsub⟩ := exists_hamiltonReveal_subset_tour T hFT v
  exact isIncompatible_iff.mp (hInc H hH) T hT hsub

/-- **Paired $(c, d)$ Tutte-move edge elimination**: if `s(c, d_vert)` is either absent from
`G.edgeFinset` or incompatible with `s(a, b)`, and every pair of Hamilton reveals
`H₁ ∈ hamiltonReveals G {s(a, b)} c` and `H₂ ∈ hamiltonReveals G ({s(a, b)} ∪ H₁) d_vert` that do
not contain `s(c, d_vert)` yields an incompatible edge set `{s(a, b)} ∪ H₁ ∪ H₂`, then `s(a, b)`
is eliminated from `(G, d)`. -/
theorem isEliminatedEdge_of_pairedTutteMoves {d : Sym2 V → ℝ} {a b c d_vert : V}
    (hcd : s(c, d_vert) ∉ G.edgeFinset ∨ IsIncompatible G d {s(a, b), s(c, d_vert)})
    (hInc : ∀ H₁ ∈ hamiltonReveals G {s(a, b)} c, s(c, d_vert) ∉ H₁ →
      ∀ H₂ ∈ hamiltonReveals G ({s(a, b)} ∪ H₁) d_vert, s(c, d_vert) ∉ H₂ →
        IsIncompatible G d ({s(a, b)} ∪ H₁ ∪ H₂)) :
    IsEliminatedEdge G d s(a, b) := by
  rw [isEliminatedEdge_iff_isIncompatible_singleton]
  refine isIncompatible_of_forall_hamiltonReveals c fun H₁ hH₁ ↦ ?_
  by_cases h1 : s(c, d_vert) ∈ H₁
  · refine isIncompatible_of_pairedTutteConflict hcd ?_
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_union_left H₁ (mem_singleton_self _)
    · exact mem_union_right {s(a, b)} h1
  · refine isIncompatible_of_forall_hamiltonReveals d_vert fun H₂ hH₂ ↦ ?_
    by_cases h2 : s(c, d_vert) ∈ H₂
    · refine isIncompatible_of_pairedTutteConflict hcd ?_
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_union_left H₂ (mem_union_left H₁ (mem_singleton_self _))
      · exact mem_union_right ({s(a, b)} ∪ H₁) h2
    · exact hInc H₁ hH₁ h1 H₂ hH₂ h2

end HamiltonReveals

/-! ### Section 1.3: Hamilton-Tutte game trees (`HTGameTree`) -/

section HTGameTree

/-- A Hamilton-Tutte game tree: each node `x` carries its accumulated revealed edge set `F`
($F_x$); internal nodes also record the selected Tutte move `tutteMove : V` and the list
`children` of child subtrees corresponding to Hamilton reveals. -/
inductive HTGameTree (V : Type*) where
  /-- A leaf node $x$ with revealed edge set $F_x$. -/
  | leaf (F : Finset (Sym2 V)) : HTGameTree V
  /-- An internal tree node $x$ with revealed edge set $F_x$, selected Tutte vertex move
  `tutteMove`, and child game trees `children`. -/
  | node (F : Finset (Sym2 V)) (tutteMove : V) (children : List (HTGameTree V)) : HTGameTree V

instance {V : Type*} : Inhabited (HTGameTree V) :=
  ⟨.leaf ∅⟩

variable {V : Type*}

/-- The revealed edge set $F_x$ at the root of a Hamilton-Tutte game tree. -/
def HTGameTree.rootEdgeSet : HTGameTree V → Finset (Sym2 V)
  | .leaf F => F
  | .node F _ _ => F

@[simp, grind =]
lemma HTGameTree.rootEdgeSet_leaf (F : Finset (Sym2 V)) :
    (HTGameTree.leaf F).rootEdgeSet = F := by rfl

@[simp, grind =]
lemma HTGameTree.rootEdgeSet_node (F : Finset (Sym2 V)) (v : V)
    (children : List (HTGameTree V)) :
    (HTGameTree.node F v children).rootEdgeSet = F := by rfl

/-- The family $\mathcal{Q} = \{F_x : x \text{ is a leaf node of the game tree}\}$ of edge sets at
all leaves of a Hamilton-Tutte game tree. -/
def HTGameTree.leafEdgeSets [DecidableEq V] : HTGameTree V → Finset (Finset (Sym2 V))
  | .leaf F => {F}
  | .node _ _ children => children.foldr (fun c acc ↦ c.leafEdgeSets ∪ acc) ∅

@[simp, grind =]
lemma HTGameTree.leafEdgeSets_leaf [DecidableEq V] (F : Finset (Sym2 V)) :
    (HTGameTree.leaf F).leafEdgeSets = {F} := by
  rw [HTGameTree.leafEdgeSets]

lemma HTGameTree.leafEdgeSets_node [DecidableEq V] (F : Finset (Sym2 V)) (v : V)
    (children : List (HTGameTree V)) :
    (HTGameTree.node F v children).leafEdgeSets =
      children.foldr (fun c acc ↦ c.leafEdgeSets ∪ acc) ∅ := by
  rw [HTGameTree.leafEdgeSets]

@[simp, grind =]
lemma HTGameTree.mem_leafEdgeSets_node [DecidableEq V] {F : Finset (Sym2 V)} {v : V}
    {children : List (HTGameTree V)} {L : Finset (Sym2 V)} :
    L ∈ (HTGameTree.node F v children).leafEdgeSets ↔
      ∃ c ∈ children, L ∈ c.leafEdgeSets := by
  rw [HTGameTree.leafEdgeSets_node]
  induction children with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- Predicate asserting that the revealed edge set $F_x$ at every node $x$ of a Hamilton-Tutte
game tree satisfies the complexity threshold predicate `withinThreshold`. -/
def HTGameTree.AllBelowThreshold (withinThreshold : Finset (Sym2 V) → Prop) :
    HTGameTree V → Prop
  | .leaf F => withinThreshold F
  | .node F _ children =>
      withinThreshold F ∧ ∀ c ∈ children, c.AllBelowThreshold withinThreshold

@[simp, grind =]
lemma HTGameTree.allBelowThreshold_leaf (withinThreshold : Finset (Sym2 V) → Prop)
    (F : Finset (Sym2 V)) :
    (HTGameTree.leaf F).AllBelowThreshold withinThreshold ↔ withinThreshold F := by
  rw [HTGameTree.AllBelowThreshold]

@[simp, grind =]
lemma HTGameTree.allBelowThreshold_node (withinThreshold : Finset (Sym2 V) → Prop)
    (F : Finset (Sym2 V)) (v : V) (children : List (HTGameTree V)) :
    (HTGameTree.node F v children).AllBelowThreshold withinThreshold ↔
      withinThreshold F ∧ ∀ c ∈ children, c.AllBelowThreshold withinThreshold := by
  rw [HTGameTree.AllBelowThreshold]

/-- If `tree.AllBelowThreshold withinThreshold` holds, then the root edge set satisfies
`withinThreshold`. -/
lemma HTGameTree.AllBelowThreshold.rootEdgeSet {withinThreshold : Finset (Sym2 V) → Prop} :
    ∀ {tree : HTGameTree V}, tree.AllBelowThreshold withinThreshold →
      withinThreshold tree.rootEdgeSet
  | .leaf _, h => by
    rw [HTGameTree.allBelowThreshold_leaf] at h
    exact h
  | .node _ _ _, h => by
    rw [HTGameTree.allBelowThreshold_node] at h
    exact h.1

/-- If `tree.AllBelowThreshold withinThreshold` holds, then every leaf edge set
`F ∈ tree.leafEdgeSets` satisfies `withinThreshold`. -/
lemma HTGameTree.AllBelowThreshold.of_mem_leafEdgeSets [DecidableEq V]
    {withinThreshold : Finset (Sym2 V) → Prop} :
    ∀ {tree : HTGameTree V},
      tree.AllBelowThreshold withinThreshold →
      ∀ {F : Finset (Sym2 V)}, F ∈ tree.leafEdgeSets → withinThreshold F
  | .leaf F₀, h, F, hF => by
    rw [HTGameTree.allBelowThreshold_leaf] at h
    rw [HTGameTree.leafEdgeSets_leaf, mem_singleton] at hF
    subst hF
    exact h
  | .node _ _ _, h, _, hF => by
    rw [HTGameTree.allBelowThreshold_node] at h
    obtain ⟨c, hc, hFc⟩ := HTGameTree.mem_leafEdgeSets_node.mp hF
    exact (h.2 c hc).of_mem_leafEdgeSets hFc

variable [Fintype V] [DecidableEq V]

/-- Structural validity of a Hamilton-Tutte game tree for a graph `G`: every node's edge set is a
subset of `G.edgeFinset`, and at every internal node `node F v children`, for every Hamilton
reveal `H ∈ hamiltonReveals G F v` there is a child `c ∈ children` with `c.rootEdgeSet = F ∪ H`,
and every child `c ∈ children` satisfies `F ⊆ c.rootEdgeSet` and is itself valid for `G`. -/
def HTGameTree.IsValidFor (G : SimpleGraph V) [DecidableRel G.Adj] : HTGameTree V → Prop
  | .leaf F => F ⊆ G.edgeFinset
  | .node F v children =>
      F ⊆ G.edgeFinset ∧
      (∀ H ∈ hamiltonReveals G F v, ∃ child ∈ children, child.rootEdgeSet = F ∪ H) ∧
      (∀ child ∈ children, F ⊆ child.rootEdgeSet ∧ child.IsValidFor G)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma HTGameTree.isValidFor_leaf {F : Finset (Sym2 V)} :
    (HTGameTree.leaf F).IsValidFor G ↔ F ⊆ G.edgeFinset := by
  rw [HTGameTree.IsValidFor]

@[simp, grind =]
lemma HTGameTree.isValidFor_node {F : Finset (Sym2 V)} {v : V}
    {children : List (HTGameTree V)} :
    (HTGameTree.node F v children).IsValidFor G ↔
      F ⊆ G.edgeFinset ∧
      (∀ H ∈ hamiltonReveals G F v, ∃ child ∈ children, child.rootEdgeSet = F ∪ H) ∧
      (∀ child ∈ children, F ⊆ child.rootEdgeSet ∧ child.IsValidFor G) := by
  rw [HTGameTree.IsValidFor]

/-- The root edge set of a valid `HTGameTree` is a subset of `G.edgeFinset`. -/
lemma HTGameTree.IsValidFor.rootEdgeSet_subset_edgeFinset :
    ∀ {tree : HTGameTree V}, tree.IsValidFor G → tree.rootEdgeSet ⊆ G.edgeFinset
  | .leaf _, hValid => by
    rw [HTGameTree.isValidFor_leaf] at hValid
    exact hValid
  | .node _ _ _, hValid => by
    rw [HTGameTree.isValidFor_node] at hValid
    exact hValid.1

/-- Every leaf edge set `F_leaf ∈ tree.leafEdgeSets` of a valid `HTGameTree` is a subset of
`G.edgeFinset` and contains `tree.rootEdgeSet` as a subset. -/
lemma HTGameTree.IsValidFor.subset_of_mem_leafEdgeSets :
    ∀ {tree : HTGameTree V},
      tree.IsValidFor G →
      ∀ {F_leaf : Finset (Sym2 V)},
        F_leaf ∈ tree.leafEdgeSets →
        F_leaf ⊆ G.edgeFinset ∧ tree.rootEdgeSet ⊆ F_leaf
  | .leaf _, hValid, _, hLeaf => by
    rw [HTGameTree.isValidFor_leaf] at hValid
    rw [HTGameTree.leafEdgeSets_leaf, mem_singleton] at hLeaf
    subst hLeaf
    exact ⟨hValid, Subset.rfl⟩
  | .node _ _ _, hValid, _, hLeaf => by
    rw [HTGameTree.isValidFor_node] at hValid
    obtain ⟨c, hc, hFc⟩ := HTGameTree.mem_leafEdgeSets_node.mp hLeaf
    obtain ⟨hF_sub_c, hc_valid⟩ := hValid.2.2 c hc
    obtain ⟨hLeaf_edge, hc_sub_leaf⟩ := hc_valid.subset_of_mem_leafEdgeSets hFc
    exact ⟨hLeaf_edge, hF_sub_c.trans hc_sub_leaf⟩

/-- **Hamilton-Tutte Game Tree Tour Coverage Theorem**: in any valid Hamilton-Tutte game tree
`tree` for `G`, every tour `T : Tour G` containing `tree.rootEdgeSet` contains at least one leaf
edge set `F_leaf ∈ tree.leafEdgeSets`. -/
theorem HTGameTree.exists_leaf_subset_tour :
    ∀ {tree : HTGameTree V},
      tree.IsValidFor G →
      ∀ (T : Tour G), tree.rootEdgeSet ⊆ T.edgeSet →
        ∃ F_leaf ∈ tree.leafEdgeSets, F_leaf ⊆ T.edgeSet
  | .leaf F, _, _, hRoot => by
    rw [HTGameTree.leafEdgeSets_leaf]
    exact ⟨F, mem_singleton_self F, hRoot⟩
  | .node F v children, hValid, T, hRoot => by
    rw [HTGameTree.isValidFor_node] at hValid
    rw [HTGameTree.rootEdgeSet_node] at hRoot
    obtain ⟨H, hH, hFH_sub⟩ := exists_hamiltonReveal_subset_tour T hRoot v
    obtain ⟨child, hchild_mem, hchild_root⟩ := hValid.2.1 H hH
    have hchild_valid : child.IsValidFor G := (hValid.2.2 child hchild_mem).2
    have hchild_sub : child.rootEdgeSet ⊆ T.edgeSet := hchild_root.symm ▸ hFH_sub
    obtain ⟨F_leaf, hF_leaf_mem, hF_leaf_sub⟩ :=
      child.exists_leaf_subset_tour hchild_valid T hchild_sub
    exact ⟨F_leaf, HTGameTree.mem_leafEdgeSets_node.mpr ⟨child, hchild_mem, hF_leaf_mem⟩,
      hF_leaf_sub⟩

/-- **Hamilton-Tutte Game Tree Set-Witness Family Theorem**: for any valid Hamilton-Tutte game tree
`tree`, the family `tree.leafEdgeSets`
($\mathcal{Q} = \{F_x : x \text{ is a leaf node of the game tree}\}$) is a
`tree.rootEdgeSet`-witness family in `G`. -/
theorem HTGameTree.isSetWitnessFamily_leafEdgeSets {tree : HTGameTree V}
    (hValid : tree.IsValidFor G) :
    IsSetWitnessFamily G tree.rootEdgeSet tree.leafEdgeSets := by
  rw [isSetWitnessFamily_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    exact (hValid.subset_of_mem_leafEdgeSets hF).1
  · intro F hF
    exact (hValid.subset_of_mem_leafEdgeSets hF).2
  · intro T hRoot
    exact tree.exists_leaf_subset_tour hValid T hRoot

/-- **Hamilton-Tutte Game Tree Edge-Witness Family Theorem**: for any valid Hamilton-Tutte game
tree `tree` rooted at `{e}`, the leaf family `tree.leafEdgeSets` is an `e`-witness family in
`G`. -/
theorem HTGameTree.isEdgeWitnessFamily_leafEdgeSets {tree : HTGameTree V} {e : Sym2 V}
    (hValid : tree.IsValidFor G) (hRoot : tree.rootEdgeSet = {e}) :
    IsEdgeWitnessFamily G e tree.leafEdgeSets := by
  rw [← isSetWitnessFamily_singleton_iff, ← hRoot]
  exact tree.isSetWitnessFamily_leafEdgeSets hValid

/-- If `tree` is a valid Hamilton-Tutte game tree for `G` and every leaf edge set
`F ∈ tree.leafEdgeSets` is incompatible with TSP optimality, then `tree.rootEdgeSet` is
incompatible with TSP optimality. -/
theorem HTGameTree.isIncompatible_rootEdgeSet_of_leafEdgeSets {d : Sym2 V → ℝ}
    {tree : HTGameTree V} (hValid : tree.IsValidFor G)
    (hInc : ∀ F ∈ tree.leafEdgeSets, IsIncompatible G d F) :
    IsIncompatible G d tree.rootEdgeSet :=
  isIncompatible_of_isSetWitnessFamily (tree.isSetWitnessFamily_leafEdgeSets hValid) hInc

/-- **Hamilton-Tutte Forest Witness-Family Theorem**: given a valid Hamilton-Tutte game tree
`trees F₀` rooted at each initial $e$-centered path edge set
`F₀ ∈ centeredPathWitnessFamily G e t` (for `1 ≤ t < Fintype.card V`), the union of all leaf edge
sets across the forest is an `e`-witness family in `G`. -/
theorem isEdgeWitnessFamily_biUnion_leafEdgeSets {e : Sym2 V} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t < Fintype.card V)
    (trees : Finset (Sym2 V) → HTGameTree V)
    (hRoot : ∀ F₀ ∈ centeredPathWitnessFamily G e t, (trees F₀).rootEdgeSet = F₀)
    (hValid : ∀ F₀ ∈ centeredPathWitnessFamily G e t, (trees F₀).IsValidFor G) :
    IsEdgeWitnessFamily G e
      ((centeredPathWitnessFamily G e t).biUnion (fun F₀ ↦ (trees F₀).leafEdgeSets)) := by
  have hCP : IsEdgeWitnessFamily G e (centeredPathWitnessFamily G e t) :=
    isEdgeWitnessFamily_centeredPathWitnessFamily ht₁ ht₂
  rw [isEdgeWitnessFamily_iff] at hCP ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨F₀, hF₀, hF_leaf⟩ := mem_biUnion.mp hF
    exact ((hValid F₀ hF₀).subset_of_mem_leafEdgeSets hF_leaf).1
  · intro F hF
    obtain ⟨F₀, hF₀, hF_leaf⟩ := mem_biUnion.mp hF
    have heF₀ : e ∈ (trees F₀).rootEdgeSet := (hRoot F₀ hF₀).symm ▸ hCP.2.1 F₀ hF₀
    exact ((hValid F₀ hF₀).subset_of_mem_leafEdgeSets hF_leaf).2 heF₀
  · intro T heT
    obtain ⟨F₀, hF₀, hF₀T⟩ := hCP.2.2 T heT
    have hRootT : (trees F₀).rootEdgeSet ⊆ T.edgeSet := (hRoot F₀ hF₀).symm ▸ hF₀T
    obtain ⟨F_leaf, hF_leaf_mem, hF_leaf_sub⟩ :=
      (trees F₀).exists_leaf_subset_tour (hValid F₀ hF₀) T hRootT
    exact ⟨F_leaf, mem_biUnion.mpr ⟨F₀, hF₀, hF_leaf_mem⟩, hF_leaf_sub⟩

/-- **Winning Hamilton-Tutte Strategy Edge Elimination Theorem**: if for every initial $e$-centered
path edge set `F₀ ∈ centeredPathWitnessFamily G e t` (`1 ≤ t < Fintype.card V`), there is a valid
Hamilton-Tutte game tree `trees F₀` rooted at `F₀` whose leaf edge sets are all incompatible with
TSP optimality, then the edge `e` is eliminated from `(G, d)`. -/
theorem isEliminatedEdge_of_winning_htGameTrees {d : Sym2 V → ℝ} {e : Sym2 V} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t < Fintype.card V)
    (trees : Finset (Sym2 V) → HTGameTree V)
    (hRoot : ∀ F₀ ∈ centeredPathWitnessFamily G e t, (trees F₀).rootEdgeSet = F₀)
    (hValid : ∀ F₀ ∈ centeredPathWitnessFamily G e t, (trees F₀).IsValidFor G)
    (hInc : ∀ F₀ ∈ centeredPathWitnessFamily G e t,
      ∀ F ∈ (trees F₀).leafEdgeSets, IsIncompatible G d F) :
    IsEliminatedEdge G d e := by
  refine isEliminatedEdge_of_isEdgeWitnessFamily
    (isEdgeWitnessFamily_biUnion_leafEdgeSets ht₁ ht₂ trees hRoot hValid) ?_
  intro F hF
  obtain ⟨F₀, hF₀, hF_leaf⟩ := mem_biUnion.mp hF
  exact hInc F₀ hF₀ F hF_leaf

end HTGameTree

/-! ### Section 1.3, Algorithm 1: Backtracking search (`HamiltonTutte`, `TutteMove`) -/

section BacktrackingAlgo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Backtracking procedure `\textsc{TutteMove}(F)` parameterized by a recursion depth / fuel bound
`fuel : ℕ`, complexity threshold test `exceedsThreshold`, nowhere-$k$-optimality test
`isNowhereKOpt`, and candidate Tutte-move generator `candidates`. -/
def tutteMoveAlgo (G : SimpleGraph V) [DecidableRel G.Adj]
    (exceedsThreshold : Finset (Sym2 V) → Bool)
    (isNowhereKOpt : Finset (Sym2 V) → Bool)
    (candidates : Finset (Sym2 V) → List V) :
    ℕ → Finset (Sym2 V) → Bool
  | 0, F =>
      if exceedsThreshold F then
        false
      else
        isNowhereKOpt F
  | fuel + 1, F =>
      if exceedsThreshold F then
        false
      else if isNowhereKOpt F then
        true
      else
        (candidates F).any (fun v ↦
          decide (∀ H ∈ hamiltonReveals G F v,
            tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel (F ∪ H) = true))

/-- Backtracking procedure `\textsc{HamiltonReveal}(F, v)`: returns `true` (`Success`) if and only
if for every Hamilton reveal `H ∈ hamiltonReveals G F v`, the recursive call
`tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel (F ∪ H)` returns `true`. -/
def hamiltonRevealAlgo (G : SimpleGraph V) [DecidableRel G.Adj]
    (exceedsThreshold : Finset (Sym2 V) → Bool)
    (isNowhereKOpt : Finset (Sym2 V) → Bool)
    (candidates : Finset (Sym2 V) → List V)
    (fuel : ℕ) (F : Finset (Sym2 V)) (v : V) : Bool :=
  decide (∀ H ∈ hamiltonReveals G F v,
    tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel (F ∪ H) = true)

lemma hamiltonRevealAlgo_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (exceedsThreshold : Finset (Sym2 V) → Bool)
    (isNowhereKOpt : Finset (Sym2 V) → Bool)
    (candidates : Finset (Sym2 V) → List V)
    (fuel : ℕ) (F : Finset (Sym2 V)) (v : V) :
    hamiltonRevealAlgo G exceedsThreshold isNowhereKOpt candidates fuel F v =
      decide (∀ H ∈ hamiltonReveals G F v,
        tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel (F ∪ H) = true) := by rfl

/-- Backtracking procedure `\textsc{HamiltonTutte}(e, t)`: returns `true` (`Success`) if and only
if for every $e$-centered path of length $t$ in `G` (`F₀ ∈ centeredPathWitnessFamily G e t`),
`tutteMoveAlgo` returns `true`. -/
noncomputable def hamiltonTutteAlgo (G : SimpleGraph V) [DecidableRel G.Adj]
    (exceedsThreshold : Finset (Sym2 V) → Bool)
    (isNowhereKOpt : Finset (Sym2 V) → Bool)
    (candidates : Finset (Sym2 V) → List V)
    (fuel : ℕ) (e : Sym2 V) (t : ℕ) : Bool :=
  decide (∀ F₀ ∈ centeredPathWitnessFamily G e t,
    tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel F₀ = true)

lemma hamiltonTutteAlgo_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (exceedsThreshold : Finset (Sym2 V) → Bool)
    (isNowhereKOpt : Finset (Sym2 V) → Bool)
    (candidates : Finset (Sym2 V) → List V)
    (fuel : ℕ) (e : Sym2 V) (t : ℕ) :
    hamiltonTutteAlgo G exceedsThreshold isNowhereKOpt candidates fuel e t =
      decide (∀ F₀ ∈ centeredPathWitnessFamily G e t,
        tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel F₀ = true) := by rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma tutteMoveAlgo_zero (exceedsThreshold isNowhereKOpt : Finset (Sym2 V) → Bool)
    (candidates : Finset (Sym2 V) → List V) (F : Finset (Sym2 V)) :
    tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates 0 F =
      if exceedsThreshold F then false else isNowhereKOpt F := by rfl

@[simp, grind =]
lemma tutteMoveAlgo_succ (exceedsThreshold isNowhereKOpt : Finset (Sym2 V) → Bool)
    (candidates : Finset (Sym2 V) → List V) (fuel : ℕ) (F : Finset (Sym2 V)) :
    tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates (fuel + 1) F =
      if exceedsThreshold F then
        false
      else if isNowhereKOpt F then
        true
      else
        (candidates F).any (fun v ↦
          hamiltonRevealAlgo G exceedsThreshold isNowhereKOpt candidates fuel F v) := by rfl

@[simp, grind =]
lemma hamiltonRevealAlgo_eq_true_iff {exceedsThreshold isNowhereKOpt : Finset (Sym2 V) → Bool}
    {candidates : Finset (Sym2 V) → List V} {fuel : ℕ} {F : Finset (Sym2 V)} {v : V} :
    hamiltonRevealAlgo G exceedsThreshold isNowhereKOpt candidates fuel F v = true ↔
      ∀ H ∈ hamiltonReveals G F v,
        tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel (F ∪ H) = true := by
  simp [hamiltonRevealAlgo_def]

@[simp, grind =]
lemma hamiltonTutteAlgo_eq_true_iff {exceedsThreshold isNowhereKOpt : Finset (Sym2 V) → Bool}
    {candidates : Finset (Sym2 V) → List V} {fuel : ℕ} {e : Sym2 V} {t : ℕ} :
    hamiltonTutteAlgo G exceedsThreshold isNowhereKOpt candidates fuel e t = true ↔
      ∀ F₀ ∈ centeredPathWitnessFamily G e t,
        tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel F₀ = true := by
  simp [hamiltonTutteAlgo_def]

/-- **Soundness of `\textsc{TutteMove}`**: if `isNowhereKOpt` soundly certifies incompatibility
with TSP optimality, then whenever `tutteMoveAlgo` returns `true` on `F`, `F` is incompatible with
TSP optimality. -/
theorem isIncompatible_of_tutteMoveAlgo_eq_true {d : Sym2 V → ℝ}
    {exceedsThreshold isNowhereKOpt : Finset (Sym2 V) → Bool}
    {candidates : Finset (Sym2 V) → List V}
    (hKOpt : ∀ F, isNowhereKOpt F = true → IsIncompatible G d F)
    {fuel : ℕ} {F : Finset (Sym2 V)}
    (hAlgo : tutteMoveAlgo G exceedsThreshold isNowhereKOpt candidates fuel F = true) :
    IsIncompatible G d F := by
  induction fuel generalizing F with
  | zero =>
    rw [tutteMoveAlgo_zero] at hAlgo
    split_ifs at hAlgo
    exact hKOpt F hAlgo
  | succ fuel ih =>
    rw [tutteMoveAlgo_succ] at hAlgo
    split_ifs at hAlgo with hEx hNowhere
    · exact hKOpt F hNowhere
    · obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hAlgo
      rw [hamiltonRevealAlgo_eq_true_iff] at hv
      refine isIncompatible_of_forall_hamiltonReveals v fun H hH ↦ ?_
      exact ih (hv H hH)

/-- **Soundness of `\textsc{HamiltonReveal}`**: if `isNowhereKOpt` soundly certifies
incompatibility with TSP optimality, then whenever `hamiltonRevealAlgo` returns `true` on `(F, v)`,
`F` is incompatible with TSP optimality. -/
theorem isIncompatible_of_hamiltonRevealAlgo_eq_true {d : Sym2 V → ℝ}
    {exceedsThreshold isNowhereKOpt : Finset (Sym2 V) → Bool}
    {candidates : Finset (Sym2 V) → List V}
    (hKOpt : ∀ F, isNowhereKOpt F = true → IsIncompatible G d F)
    {fuel : ℕ} {F : Finset (Sym2 V)} {v : V}
    (hAlgo : hamiltonRevealAlgo G exceedsThreshold isNowhereKOpt candidates fuel F v = true) :
    IsIncompatible G d F := by
  rw [hamiltonRevealAlgo_eq_true_iff] at hAlgo
  refine isIncompatible_of_forall_hamiltonReveals v fun H hH ↦ ?_
  exact isIncompatible_of_tutteMoveAlgo_eq_true hKOpt (hAlgo H hH)

/-- **Soundness of `\textsc{HamiltonTutte}`**: if `isNowhereKOpt` soundly certifies incompatibility
with TSP optimality and `1 ≤ t < Fintype.card V`, then whenever
`hamiltonTutteAlgo G exceedsThreshold isNowhereKOpt candidates fuel e t = true`, the edge `e` is
eliminated from `(G, d)`. -/
theorem isEliminatedEdge_of_hamiltonTutteAlgo_eq_true {d : Sym2 V → ℝ}
    {exceedsThreshold isNowhereKOpt : Finset (Sym2 V) → Bool}
    {candidates : Finset (Sym2 V) → List V}
    (hKOpt : ∀ F, isNowhereKOpt F = true → IsIncompatible G d F)
    {fuel : ℕ} {e : Sym2 V} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t < Fintype.card V)
    (hAlgo : hamiltonTutteAlgo G exceedsThreshold isNowhereKOpt candidates fuel e t = true) :
    IsEliminatedEdge G d e := by
  rw [hamiltonTutteAlgo_eq_true_iff] at hAlgo
  refine isEliminatedEdge_of_isEdgeWitnessFamily
    (isEdgeWitnessFamily_centeredPathWitnessFamily ht₁ ht₂) ?_
  intro F₀ hF₀
  exact isIncompatible_of_tutteMoveAlgo_eq_true hKOpt (hAlgo F₀ hF₀)

end BacktrackingAlgo

/-! ### Section 2.3: Complexity thresholds and dynamic branching bounds -/

section Thresholds

/-- Configuration parameters for the Hamilton-Tutte complexity and branching thresholds:
* `maxPaths : ℕ := 5`: upper bound on $|P_F|$;
* `initPathEdges : ℕ`: length $t$ of the initial path requested in the first Tutte move;
* `maxAddedEdges : ℕ`: upper bound on the cumulative number of edges added by subsequent Hamilton
  reveals;
* `deepSearchEdgeSwitch : ℕ := 10`: threshold of added edges beyond the initial path at which the
  active-reveal branching bound switches from `normalBranchBound` to `deepBranchBound`;
* `normalBranchBound : ℕ := 5`: maximum number of undiscarded Hamilton reveals before reaching the
  deep-search threshold;
* `deepBranchBound : ℕ := 1`: maximum number of undiscarded Hamilton reveals once at least
  `deepSearchEdgeSwitch` edges have been added beyond the initial path. -/
structure HTThresholdConfig where
  /-- Upper bound on the number of paths $|P_F|$ in the path system (default `5`). -/
  maxPaths : ℕ := 5
  /-- Number of edges in the initial path requested in the first Tutte move. -/
  initPathEdges : ℕ
  /-- Upper bound on the cumulative number of edges added by subsequent Hamilton reveals. -/
  maxAddedEdges : ℕ
  /-- Number of added edges beyond `initPathEdges` at which the active-reveal branching bound
  switches to `deepBranchBound` (default `10`). -/
  deepSearchEdgeSwitch : ℕ := 10
  /-- Maximum number of undiscarded Hamilton reveals per Tutte move below the deep-search switch
  (default `5`). -/
  normalBranchBound : ℕ := 5
  /-- Maximum number of undiscarded Hamilton reveals per Tutte move at or above the deep-search
  switch (default `1`). -/
  deepBranchBound : ℕ := 1
  deriving DecidableEq, Repr

instance : Inhabited HTThresholdConfig :=
  ⟨{ initPathEdges := 1, maxAddedEdges := 10 }⟩

/-- Upper bound `initPathEdges + maxAddedEdges` on the total cardinality $|F|$ of the revealed edge
set. -/
def HTThresholdConfig.maxEdges (cfg : HTThresholdConfig) : ℕ :=
  cfg.initPathEdges + cfg.maxAddedEdges

lemma HTThresholdConfig.maxEdges_def (cfg : HTThresholdConfig) :
    cfg.maxEdges = cfg.initPathEdges + cfg.maxAddedEdges := by rfl

variable {V : Type*}

/-- An edge set `F` with `numPaths` paths in its path system $P_F$ is within the complexity
threshold `cfg` if $|P_F| \le \mathrm{maxPaths}$ and $|F| \le \mathrm{maxEdges}$. -/
def HTThresholdConfig.WithinThreshold (cfg : HTThresholdConfig)
    (F : Finset (Sym2 V)) (numPaths : ℕ) : Prop :=
  numPaths ≤ cfg.maxPaths ∧ F.card ≤ cfg.maxEdges

lemma HTThresholdConfig.withinThreshold_def (cfg : HTThresholdConfig)
    (F : Finset (Sym2 V)) (numPaths : ℕ) :
    cfg.WithinThreshold F numPaths ↔ numPaths ≤ cfg.maxPaths ∧ F.card ≤ cfg.maxEdges := Iff.rfl

@[simp, grind =]
lemma HTThresholdConfig.withinThreshold_iff {cfg : HTThresholdConfig}
    {F : Finset (Sym2 V)} {numPaths : ℕ} :
    cfg.WithinThreshold F numPaths ↔ numPaths ≤ cfg.maxPaths ∧ F.card ≤ cfg.maxEdges := Iff.rfl

/-- Boolean test checking whether `(F, numPaths)` exceeds the complexity threshold `cfg`. -/
def HTThresholdConfig.exceedsThreshold (cfg : HTThresholdConfig)
    (F : Finset (Sym2 V)) (numPaths : ℕ) : Bool :=
  decide (cfg.maxPaths < numPaths ∨ cfg.maxEdges < F.card)

lemma HTThresholdConfig.exceedsThreshold_def (cfg : HTThresholdConfig)
    (F : Finset (Sym2 V)) (numPaths : ℕ) :
    cfg.exceedsThreshold F numPaths =
      decide (cfg.maxPaths < numPaths ∨ cfg.maxEdges < F.card) := by rfl

@[simp, grind =]
lemma HTThresholdConfig.exceedsThreshold_eq_false_iff {cfg : HTThresholdConfig}
    {F : Finset (Sym2 V)} {numPaths : ℕ} :
    cfg.exceedsThreshold F numPaths = false ↔ cfg.WithinThreshold F numPaths := by
  simp only [HTThresholdConfig.exceedsThreshold_def, HTThresholdConfig.withinThreshold_iff,
    decide_eq_false_iff_not, not_or, not_lt]

/-- Dynamic upper bound on the number of active (undiscarded) Hamilton reveals allowed at a Tutte
move from revealed edge set `F`: equals `normalBranchBound` (`5`) when fewer than
`deepSearchEdgeSwitch` (`10`) edges have been added beyond `initPathEdges`, and switches to
`deepBranchBound` (`1`) when `initPathEdges + deepSearchEdgeSwitch ≤ F.card`. -/
def HTThresholdConfig.maxActiveReveals (cfg : HTThresholdConfig)
    (F : Finset (Sym2 V)) : ℕ :=
  if cfg.initPathEdges + cfg.deepSearchEdgeSwitch ≤ F.card then
    cfg.deepBranchBound
  else
    cfg.normalBranchBound

lemma HTThresholdConfig.maxActiveReveals_def (cfg : HTThresholdConfig)
    (F : Finset (Sym2 V)) :
    cfg.maxActiveReveals F =
      if cfg.initPathEdges + cfg.deepSearchEdgeSwitch ≤ F.card then
        cfg.deepBranchBound
      else
        cfg.normalBranchBound := by rfl

@[simp, grind =]
lemma HTThresholdConfig.maxActiveReveals_of_lt {cfg : HTThresholdConfig}
    {F : Finset (Sym2 V)} (h : F.card < cfg.initPathEdges + cfg.deepSearchEdgeSwitch) :
    cfg.maxActiveReveals F = cfg.normalBranchBound := by
  simp [HTThresholdConfig.maxActiveReveals_def, not_le_of_gt h]

@[simp, grind =]
lemma HTThresholdConfig.maxActiveReveals_of_le {cfg : HTThresholdConfig}
    {F : Finset (Sym2 V)} (h : cfg.initPathEdges + cfg.deepSearchEdgeSwitch ≤ F.card) :
    cfg.maxActiveReveals F = cfg.deepBranchBound := by
  simp [HTThresholdConfig.maxActiveReveals_def, h]

/-- Under the default branching parameters (`deepSearchEdgeSwitch = 10`, `normalBranchBound = 5`,
`deepBranchBound = 1`), `maxActiveReveals` is `5` whenever fewer than `10` edges have been added
beyond `initPathEdges`. -/
theorem HTThresholdConfig.maxActiveReveals_default_of_lt (initPathEdges maxAddedEdges : ℕ)
    {F : Finset (Sym2 V)} (h : F.card < initPathEdges + 10) :
    ({ initPathEdges := initPathEdges, maxAddedEdges := maxAddedEdges } :
      HTThresholdConfig).maxActiveReveals F = 5 :=
  HTThresholdConfig.maxActiveReveals_of_lt h

/-- Under the default branching parameters (`deepSearchEdgeSwitch = 10`, `normalBranchBound = 5`,
`deepBranchBound = 1`), `maxActiveReveals` switches to `1` once `10` or more edges have been added
beyond `initPathEdges`. -/
theorem HTThresholdConfig.maxActiveReveals_default_of_le (initPathEdges maxAddedEdges : ℕ)
    {F : Finset (Sym2 V)} (h : initPathEdges + 10 ≤ F.card) :
    ({ initPathEdges := initPathEdges, maxAddedEdges := maxAddedEdges } :
      HTThresholdConfig).maxActiveReveals F = 1 :=
  HTThresholdConfig.maxActiveReveals_of_le h

end Thresholds

/-! ### Section 5.1.3: Look-ahead elimination for three-edge paths (`MetricExcess`) -/

section MetricExcess

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Three-Edge Path Look-Ahead Tutte Elimination**: for any three-edge path
`{s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)}`, if there is a look-ahead Tutte move `z : V` such that every
Hamilton reply `H ∈ hamiltonReveals G {s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} z` yields an incompatible
edge set `{s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} ∪ H`, then the three-edge path
`{s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)}` is incompatible with TSP optimality. -/
theorem isIncompatible_threeEdgePath_of_tutteLookahead {d : Sym2 V → ℝ}
    {u₁ u₂ u₃ u₄ : V} (z : V)
    (hInc : ∀ H ∈ hamiltonReveals G {s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} z,
      IsIncompatible G d ({s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} ∪ H)) :
    IsIncompatible G d {s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} :=
  isIncompatible_of_forall_hamiltonReveals z hInc

/-- **Three-Edge Path Look-Ahead Elimination via Shorter Tours**: if there is a look-ahead Tutte
move `z : V` such that for every Hamilton reply
`H ∈ hamiltonReveals G {s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} z`, every tour `T : Tour G` containing
`{s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} ∪ H` admits a strictly shorter tour `T' : Tour G`, then the
three-edge path `{s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)}` is incompatible with TSP optimality. -/
theorem isIncompatible_threeEdgePath_of_tutteLookahead_shorterTour {d : Sym2 V → ℝ}
    {u₁ u₂ u₃ u₄ : V} (z : V)
    (hShorter : ∀ H ∈ hamiltonReveals G {s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} z,
      ∀ T : Tour G, {s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} ∪ H ⊆ T.edgeSet →
        ∃ T' : Tour G, T'.length d < T.length d) :
    IsIncompatible G d {s(u₁, u₂), s(u₂, u₃), s(u₃, u₄)} := by
  refine isIncompatible_threeEdgePath_of_tutteLookahead z fun H hH ↦ ?_
  exact isIncompatible_of_exists_shorter_tour (hShorter H hH)

end MetricExcess

end Papers.arxiv_2307_07054
