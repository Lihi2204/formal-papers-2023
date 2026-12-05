module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2307_07054.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# $k$-Opt Moves, Path Systems, Path Orderings, Outside Matchings, and TSP-Solver Reduction

This module formalizes $k$-opt local improvement moves, local $k$-opt exchange specifications,
vertex-disjoint path systems, normalized path orderings, outside matchings, compressed tours,
the exact $2m$ ordering-extension count when extending an $m$-path system by one path, and the
TSP-solver reduction with penalty-cost edge fixing for local edge elimination in the symmetric
traveling salesman problem from Cook, Helsgaun, Hougardy, and Schroeder (`arXiv:2307.07054v1`).

All results in this module are proved under standard Lean axioms.

## Source correspondence

* Section 1.2 (`\label{section_nowhere}`, lines 181–215): $k$-opt moves, non-optimality, move
  padding, local $k$-opt moves, path systems, path orderings, and the $2^{m-1}(m-1)!$ count.
* Section 2.1.1 (lines 347–386): oriented paths, outside matchings $O_F(\sigma, \mathbf{b})$, and
  compressed tour edge sets $T_F(\sigma, \mathbf{b})$.
* Section 2.1.4 (lines 462–474): extracting $k$-opt moves via a TSP solver on
  $T_F(\sigma, \mathbf{b})$ and fixing $O_F(\sigma, \mathbf{b})$ by adding a penalty constant $M$.
* Section 5.1.2 (lines 1001–1012): each path ordering of an $m$-path system extends in exactly
  $2m$ ways when a new path is adjoined.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Section 1.2: $k$-Opt moves, padding, and local $k$-opt exchanges -/

section KOptMove

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A $k$-opt move for a tour `T : Tour G` with respect to edge lengths `d : Sym2 V → ℝ` and
integer $k \ge 2$ deletes a subset `deleted ⊆ T.edgeSet` of $k$ edges and adds a set `added` of
$k$ edges of strictly smaller total length so that `(T.edgeSet \ deleted) ∪ added` is the edge
set of a tour `newTour : Tour G`. -/
structure KOptMove (G : SimpleGraph V) (d : Sym2 V → ℝ) (k : ℕ) (T : Tour G) where
  /-- The set of $k$ edges removed from `T.edgeSet`. -/
  deleted : Finset (Sym2 V)
  /-- The set of $k$ edges added to reconnect the tour. -/
  added : Finset (Sym2 V)
  /-- The reconnected tour $T'$ obtained after performing the $k$-opt exchange. -/
  newTour : Tour G
  /-- A $k$-opt move exchanges at least $2$ edges ($k \ge 2$). -/
  two_le_k : 2 ≤ k
  /-- The deleted edges are a subset of the original tour's edge set. -/
  deleted_subset : deleted ⊆ T.edgeSet
  /-- Exactly $k$ edges are deleted. -/
  card_deleted : deleted.card = k
  /-- Exactly $k$ edges are added. -/
  card_added : added.card = k
  /-- The new tour's edge set equals `(T.edgeSet \ deleted) ∪ added`. -/
  newTour_edgeSet : newTour.edgeSet = (T.edgeSet \ deleted) ∪ added
  /-- The total length of the added edges is strictly less than that of the deleted edges. -/
  sum_added_lt_sum_deleted : ∑ e ∈ added, d e < ∑ e ∈ deleted, d e

/-- Every edge added in a $k$-opt move belongs to the edge set of the new tour. -/
lemma KOptMove.added_subset_newTour_edgeSet {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G}
    (m : KOptMove G d k T) : m.added ⊆ m.newTour.edgeSet := by
  rw [m.newTour_edgeSet]; exact subset_union_right

/-- Every edge added in a $k$-opt move belongs to `G.edgeFinset`. -/
lemma KOptMove.added_subset_edgeFinset [Fintype V] [DecidableRel G.Adj]
    {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G} (m : KOptMove G d k T) :
    m.added ⊆ G.edgeFinset :=
  m.added_subset_newTour_edgeSet.trans m.newTour.edgeSet_subset_edgeFinset

/-- In any $k$-opt move `m : KOptMove G d k T`, the retained tour edges `T.edgeSet \ m.deleted`
and the added edges `m.added` are disjoint. -/
lemma KOptMove.disjoint_sdiff_added {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G}
    (m : KOptMove G d k T) : Disjoint (T.edgeSet \ m.deleted) m.added := by
  let _ : Fintype V := T.isHamiltonianCycle.isHamiltonian_tail.fintype
  rw [← card_union_eq_card_add_card]
  have hcard_union : ((T.edgeSet \ m.deleted) ∪ m.added).card = Fintype.card V := by
    rw [← m.newTour_edgeSet, m.newTour.card_edgeSet]
  have hcard_sdiff : (T.edgeSet \ m.deleted).card + m.deleted.card = Fintype.card V := by
    rw [card_sdiff_add_card_eq_card m.deleted_subset, T.card_edgeSet]
  have hdel := m.card_deleted; have hadd := m.card_added; lia

/-- The length of the new tour produced by a $k$-opt move equals the original tour length minus
the length of the deleted edges plus the length of the added edges. -/
theorem KOptMove.newTour_length_eq {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G}
    (m : KOptMove G d k T) :
    m.newTour.length d = T.length d - ∑ e ∈ m.deleted, d e + ∑ e ∈ m.added, d e := by
  rw [Tour.length_def, m.newTour_edgeSet, sum_union m.disjoint_sdiff_added, Tour.length_def]
  linarith [sum_sdiff m.deleted_subset (f := d)]

/-- A $k$-opt move produces a tour of strictly smaller total length than the original tour. -/
theorem KOptMove.newTour_length_lt {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G}
    (m : KOptMove G d k T) : m.newTour.length d < T.length d := by
  rw [m.newTour_length_eq]; linarith [m.sum_added_lt_sum_deleted]

/-- A $k$-opt move for a tour `T` certifies that `T` is not an optimal TSP tour. -/
theorem KOptMove.not_isOptimal {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G}
    (m : KOptMove G d k T) : ¬T.IsOptimal d :=
  T.not_isOptimal_of_lt_length m.newTour_length_lt

/-- Padding an $l$-opt move `m` with a set `S ⊆ T.edgeSet \ m.deleted` of $k - l$ retained tour
edges produces a $k$-opt move yielding the same new tour. -/
def KOptMove.pad {d : Sym2 V → ℝ} {l k : ℕ} {T : Tour G}
    (m : KOptMove G d l T) (hlk : l ≤ k) (S : Finset (Sym2 V))
    (hS_sub : S ⊆ T.edgeSet \ m.deleted) (hS_card : S.card = k - l) :
    KOptMove G d k T where
  deleted := m.deleted ∪ S
  added := m.added ∪ S
  newTour := m.newTour
  two_le_k := m.two_le_k.trans hlk
  deleted_subset := union_subset m.deleted_subset (hS_sub.trans sdiff_subset)
  card_deleted := by
    have hdisj : Disjoint m.deleted S := disjoint_sdiff_self_right.mono_right hS_sub
    rw [card_union_of_disjoint hdisj, m.card_deleted, hS_card, Nat.add_sub_of_le hlk]
  card_added := by
    have hdisj : Disjoint m.added S := m.disjoint_sdiff_added.symm.mono_right hS_sub
    rw [card_union_of_disjoint hdisj, m.card_added, hS_card, Nat.add_sub_of_le hlk]
  newTour_edgeSet := by
    rw [m.newTour_edgeSet]
    ext e
    simp only [mem_union, mem_sdiff]
    by_cases heS : e ∈ S
    · have he_sdiff : e ∈ T.edgeSet ∧ e ∉ m.deleted := mem_sdiff.mp (hS_sub heS)
      simp [heS, he_sdiff.1, he_sdiff.2]
    · simp [heS]
  sum_added_lt_sum_deleted := by
    have hdisj_del : Disjoint m.deleted S := disjoint_sdiff_self_right.mono_right hS_sub
    have hdisj_add : Disjoint m.added S := m.disjoint_sdiff_added.symm.mono_right hS_sub
    rw [sum_union hdisj_add, sum_union hdisj_del]
    linarith [m.sum_added_lt_sum_deleted]

@[simp, grind =]
lemma KOptMove.newTour_pad {d : Sym2 V → ℝ} {l k : ℕ} {T : Tour G}
    (m : KOptMove G d l T) (hlk : l ≤ k) (S : Finset (Sym2 V))
    (hS_sub : S ⊆ T.edgeSet \ m.deleted) (hS_card : S.card = k - l) :
    (m.pad hlk S hS_sub hS_card).newTour = m.newTour := by rfl

@[simp, grind =]
lemma KOptMove.deleted_pad {d : Sym2 V → ℝ} {l k : ℕ} {T : Tour G}
    (m : KOptMove G d l T) (hlk : l ≤ k) (S : Finset (Sym2 V))
    (hS_sub : S ⊆ T.edgeSet \ m.deleted) (hS_card : S.card = k - l) :
    (m.pad hlk S hS_sub hS_card).deleted = m.deleted ∪ S := by rfl

@[simp, grind =]
lemma KOptMove.added_pad {d : Sym2 V → ℝ} {l k : ℕ} {T : Tour G}
    (m : KOptMove G d l T) (hlk : l ≤ k) (S : Finset (Sym2 V))
    (hS_sub : S ⊆ T.edgeSet \ m.deleted) (hS_card : S.card = k - l) :
    (m.pad hlk S hS_sub hS_card).added = m.added ∪ S := by rfl

/-- Any $l$-opt move with $l \le k \le |V|$ can be padded to a $k$-opt move. -/
theorem KOptMove.padTo [Fintype V] {d : Sym2 V → ℝ} {l k : ℕ} {T : Tour G}
    (m : KOptMove G d l T) (hlk : l ≤ k) (hk : k ≤ Fintype.card V) :
    Nonempty (KOptMove G d k T) := by
  have hle : k - l ≤ (T.edgeSet \ m.deleted).card := by
    have hcard : (T.edgeSet \ m.deleted).card + m.deleted.card = Fintype.card V := by
      rw [card_sdiff_add_card_eq_card m.deleted_subset, T.card_edgeSet]
    rw [m.card_deleted] at hcard; lia
  obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hle
  exact ⟨m.pad hlk S hS_sub hS_card⟩

/-- If an $l$-opt move `m` deletes only edges from `F ⊆ T.edgeSet` and `l ≤ k ≤ F.card`, then `m`
can be padded to a $k$-opt move deleting only edges from `F` with the same new tour. -/
theorem KOptMove.exists_padTo_subset {d : Sym2 V → ℝ} {l k : ℕ} {T : Tour G}
    {F : Finset (Sym2 V)} (m : KOptMove G d l T)
    (hF : F ⊆ T.edgeSet) (hdel : m.deleted ⊆ F) (hlk : l ≤ k) (hk : k ≤ F.card) :
    ∃ m' : KOptMove G d k T, m'.deleted ⊆ F ∧ m'.newTour = m.newTour := by
  have hle : k - l ≤ (F \ m.deleted).card := by
    have hcard := card_sdiff_add_card_eq_card hdel
    rw [m.card_deleted] at hcard; lia
  obtain ⟨S, hS_sub_F, hS_card⟩ := exists_subset_card_eq hle
  have hS_sub : S ⊆ T.edgeSet \ m.deleted := hS_sub_F.trans (sdiff_subset_sdiff hF Subset.rfl)
  refine ⟨m.pad hlk S hS_sub hS_card, ?_, rfl⟩
  exact union_subset hdel (hS_sub_F.trans sdiff_subset)

/-- A local $k$-opt exchange specification `(deleted, added)` supported on an edge set `F`: it
deletes $k \ge 2$ edges from `F` and adds $k$ replacement edges of strictly smaller total
length. -/
structure LocalKOptMove (d : Sym2 V → ℝ) (k : ℕ) (F : Finset (Sym2 V)) where
  /-- The $k$ edges of `F` deleted by the move. -/
  deleted : Finset (Sym2 V)
  /-- The $k$ edges added by the move to reconnect the paths. -/
  added : Finset (Sym2 V)
  /-- A $k$-opt move exchanges at least $2$ edges ($k \ge 2$). -/
  two_le_k : 2 ≤ k
  /-- All deleted edges belong to `F`. -/
  deleted_subset : deleted ⊆ F
  /-- Exactly $k$ edges are deleted. -/
  card_deleted : deleted.card = k
  /-- Exactly $k$ edges are added. -/
  card_added : added.card = k
  /-- The replacement edges have strictly smaller total length than the deleted edges. -/
  sum_added_lt_sum_deleted : ∑ e ∈ added, d e < ∑ e ∈ deleted, d e

/-- Any `m : KOptMove G d k T` whose deleted edges lie in `F` induces a `LocalKOptMove d k F`. -/
def KOptMove.toLocalKOptMove {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G} {F : Finset (Sym2 V)}
    (m : KOptMove G d k T) (hdel : m.deleted ⊆ F) : LocalKOptMove d k F where
  deleted := m.deleted
  added := m.added
  two_le_k := m.two_le_k
  deleted_subset := hdel
  card_deleted := m.card_deleted
  card_added := m.card_added
  sum_added_lt_sum_deleted := m.sum_added_lt_sum_deleted

@[simp, grind =]
lemma KOptMove.deleted_toLocalKOptMove {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G}
    {F : Finset (Sym2 V)} (m : KOptMove G d k T) (hdel : m.deleted ⊆ F) :
    (m.toLocalKOptMove hdel).deleted = m.deleted := by rfl

@[simp, grind =]
lemma KOptMove.added_toLocalKOptMove {d : Sym2 V → ℝ} {k : ℕ} {T : Tour G}
    {F : Finset (Sym2 V)} (m : KOptMove G d k T) (hdel : m.deleted ⊆ F) :
    (m.toLocalKOptMove hdel).added = m.added := by rfl

/-- The modified local edge set `(F \ loc.deleted) ∪ loc.added` obtained by applying a local
$k$-opt move `loc` to `F`. -/
def LocalKOptMove.modifiedEdges {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) : Finset (Sym2 V) :=
  (F \ loc.deleted) ∪ loc.added

lemma LocalKOptMove.modifiedEdges_def {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) :
    loc.modifiedEdges = (F \ loc.deleted) ∪ loc.added := by rfl

/-- For any tour `T` containing `F`, `(T.edgeSet \ loc.deleted) ∪ loc.added` decomposes into
`T.edgeSet \ F` together with `loc.modifiedEdges`. -/
theorem LocalKOptMove.sdiff_union_added_eq {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) {T : Tour G} (hF : F ⊆ T.edgeSet) :
    (T.edgeSet \ loc.deleted) ∪ loc.added = (T.edgeSet \ F) ∪ loc.modifiedEdges := by
  ext e
  simp only [LocalKOptMove.modifiedEdges_def, mem_union, mem_sdiff]
  constructor
  · rintro (⟨heT, heD⟩ | heA)
    · by_cases heF : e ∈ F
      · exact Or.inr (Or.inl ⟨heF, heD⟩)
      · exact Or.inl ⟨heT, heF⟩
    · exact Or.inr (Or.inr heA)
  · rintro (⟨heT, heF⟩ | ⟨heF, heD⟩ | heA)
    · exact Or.inl ⟨heT, fun heD ↦ heF (loc.deleted_subset heD)⟩
    · exact Or.inl ⟨hF heF, heD⟩
    · exact Or.inr heA

/-- If a local $k$-opt move `loc : LocalKOptMove d k F` reconnects a tour `T : Tour G` (containing
`F`) into a tour `T' : Tour G` with `T'.edgeSet = (T.edgeSet \ loc.deleted) ∪ loc.added`, then
`loc` yields a valid `KOptMove G d k T` deleting only edges in `F`. -/
def LocalKOptMove.toKOptMove {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) {T : Tour G} (hF : F ⊆ T.edgeSet)
    (T' : Tour G) (hT' : T'.edgeSet = (T.edgeSet \ loc.deleted) ∪ loc.added) :
    KOptMove G d k T where
  deleted := loc.deleted
  added := loc.added
  newTour := T'
  two_le_k := loc.two_le_k
  deleted_subset := loc.deleted_subset.trans hF
  card_deleted := loc.card_deleted
  card_added := loc.card_added
  newTour_edgeSet := hT'
  sum_added_lt_sum_deleted := loc.sum_added_lt_sum_deleted

@[simp, grind =]
lemma LocalKOptMove.deleted_toKOptMove {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) {T : Tour G} (hF : F ⊆ T.edgeSet)
    (T' : Tour G) (hT' : T'.edgeSet = (T.edgeSet \ loc.deleted) ∪ loc.added) :
    (loc.toKOptMove hF T' hT').deleted = loc.deleted := by rfl

@[simp, grind =]
lemma LocalKOptMove.added_toKOptMove {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) {T : Tour G} (hF : F ⊆ T.edgeSet)
    (T' : Tour G) (hT' : T'.edgeSet = (T.edgeSet \ loc.deleted) ∪ loc.added) :
    (loc.toKOptMove hF T' hT').added = loc.added := by rfl

@[simp, grind =]
lemma LocalKOptMove.newTour_toKOptMove {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) {T : Tour G} (hF : F ⊆ T.edgeSet)
    (T' : Tour G) (hT' : T'.edgeSet = (T.edgeSet \ loc.deleted) ∪ loc.added) :
    (loc.toKOptMove hF T' hT').newTour = T' := by rfl

lemma LocalKOptMove.toKOptMove_deleted_subset {d : Sym2 V → ℝ} {k : ℕ} {F : Finset (Sym2 V)}
    (loc : LocalKOptMove d k F) {T : Tour G} (hF : F ⊆ T.edgeSet)
    (T' : Tour G) (hT' : T'.edgeSet = (T.edgeSet \ loc.deleted) ∪ loc.added) :
    (loc.toKOptMove hF T' hT').deleted ⊆ F :=
  loc.deleted_subset

end KOptMove

/-! ### Sections 1.2 & 2.1.1: Path systems, path orderings, and the $2^{m-1}(m-1)!$ enumeration -/

section PathSystemsAndOrderings

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A path system $P = \{p_1, \ldots, p_m\}$ in a simple graph `G` consists of $m$ non-trivial,
pairwise vertex-disjoint simple paths $\vv{p}_i$ from $s_i$ (`startVert i`) to $t_i$
(`endVert i`). -/
structure PathSystem (G : SimpleGraph V) (m : ℕ) where
  /-- Start vertex $s_i$ of the $i$-th path in the system. -/
  startVert : Fin m → V
  /-- End vertex $t_i$ of the $i$-th path in the system. -/
  endVert : Fin m → V
  /-- Each path has distinct endpoints $s_i \ne t_i$. -/
  start_ne_end : ∀ i : Fin m, startVert i ≠ endVert i
  /-- The oriented walk $\vv{p}_i$ from $s_i$ to $t_i$ in `G`. -/
  path : ∀ i : Fin m, G.Walk (startVert i) (endVert i)
  /-- Each walk $\vv{p}_i$ is a simple path. -/
  isPath : ∀ i : Fin m, (path i).IsPath
  /-- Distinct paths in the system have disjoint vertex supports. -/
  pairwise_disjoint_support :
    ∀ i j : Fin m, i ≠ j → Disjoint (path i).support.toFinset (path j).support.toFinset

/-- The empty path system ($m = 0$) in `G`. -/
def PathSystem.empty (G : SimpleGraph V) : PathSystem G 0 where
  startVert := Fin.elim0
  endVert := Fin.elim0
  start_ne_end := fun i ↦ i.elim0
  path := fun i ↦ i.elim0
  isPath := fun i ↦ i.elim0
  pairwise_disjoint_support := fun i ↦ i.elim0

/-- The single-edge path system ($m = 1$) associated with an adjacent pair `h : G.Adj u v`. -/
@[expose] def PathSystem.ofAdj {u v : V} (h : G.Adj u v) : PathSystem G 1 where
  startVert := fun _ ↦ u
  endVert := fun _ ↦ v
  start_ne_end := fun _ ↦ h.ne
  path := fun _ ↦ h.toWalk
  isPath := fun _ ↦ Walk.IsPath.of_adj h
  pairwise_disjoint_support := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim

@[simp, grind =]
lemma PathSystem.startVert_ofAdj {u v : V} (h : G.Adj u v) (i : Fin 1) :
    (PathSystem.ofAdj h).startVert i = u := rfl

@[simp, grind =]
lemma PathSystem.endVert_ofAdj {u v : V} (h : G.Adj u v) (i : Fin 1) :
    (PathSystem.ofAdj h).endVert i = v := rfl

@[simp, grind =]
lemma PathSystem.path_ofAdj {u v : V} (h : G.Adj u v) (i : Fin 1) :
    (PathSystem.ofAdj h).path i = h.toWalk := rfl

/-- The edge set $E(p_i)$ of the $i$-th path in a path system `P`. -/
def PathSystem.pathEdges {m : ℕ} (P : PathSystem G m) (i : Fin m) : Finset (Sym2 V) :=
  (P.path i).edges.toFinset

lemma PathSystem.pathEdges_def {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.pathEdges i = (P.path i).edges.toFinset := by rfl

@[simp, grind =]
lemma PathSystem.mem_pathEdges_iff {m : ℕ} {P : PathSystem G m} {i : Fin m} {e : Sym2 V} :
    e ∈ P.pathEdges i ↔ e ∈ (P.path i).edges :=
  List.mem_toFinset

/-- The total edge set $F = \bigcup_{i=1}^m E(p_i)$ of a path system `P`. -/
def PathSystem.edgeSet {m : ℕ} (P : PathSystem G m) : Finset (Sym2 V) :=
  Finset.univ.biUnion P.pathEdges

lemma PathSystem.edgeSet_def {m : ℕ} (P : PathSystem G m) :
    P.edgeSet = Finset.univ.biUnion P.pathEdges := by rfl

@[simp, grind =]
lemma PathSystem.mem_edgeSet_iff {m : ℕ} {P : PathSystem G m} {e : Sym2 V} :
    e ∈ P.edgeSet ↔ ∃ i : Fin m, e ∈ P.pathEdges i := by
  simp [PathSystem.edgeSet_def]

lemma PathSystem.pathEdges_subset_edgeSet {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.pathEdges i ⊆ P.edgeSet :=
  subset_biUnion_of_mem P.pathEdges (mem_univ i)

/-- Every edge of a path system in `G` belongs to `G.edgeFinset`. -/
lemma PathSystem.edgeSet_subset_edgeFinset [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (P : PathSystem G m) : P.edgeSet ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨i, hi⟩ := PathSystem.mem_edgeSet_iff.mp he
  exact mem_edgeFinset.mpr ((P.path i).edges_subset_edgeSet (PathSystem.mem_pathEdges_iff.mp hi))

/-- The vertex set $V_F$ of all vertices belonging to paths in `P`. -/
def PathSystem.vertexSet {m : ℕ} (P : PathSystem G m) : Finset V :=
  Finset.univ.biUnion fun i ↦ (P.path i).support.toFinset

lemma PathSystem.vertexSet_def {m : ℕ} (P : PathSystem G m) :
    P.vertexSet = Finset.univ.biUnion fun i ↦ (P.path i).support.toFinset := by rfl

@[simp, grind =]
lemma PathSystem.mem_vertexSet_iff {m : ℕ} {P : PathSystem G m} {v : V} :
    v ∈ P.vertexSet ↔ ∃ i : Fin m, v ∈ (P.path i).support := by
  simp [PathSystem.vertexSet_def]

/-- If a vertex `v` belongs to the support of both `P.path i` and `P.path j`, then `i = j`. -/
lemma PathSystem.mem_path_support_unique {m : ℕ} (P : PathSystem G m) {v : V} {i j : Fin m}
    (hi : v ∈ (P.path i).support) (hj : v ∈ (P.path j).support) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (P.pairwise_disjoint_support i j hij)
    (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

/-- The start vertices `P.startVert i` of a path system are pairwise distinct. -/
lemma PathSystem.startVert_injective {m : ℕ} (P : PathSystem G m) :
    Function.Injective P.startVert := fun i j h ↦ by
  have hj : P.startVert i ∈ (P.path j).support := by rw [h]; exact (P.path j).start_mem_support
  exact P.mem_path_support_unique (P.path i).start_mem_support hj

/-- The end vertices `P.endVert i` of a path system are pairwise distinct. -/
lemma PathSystem.endVert_injective {m : ℕ} (P : PathSystem G m) :
    Function.Injective P.endVert := fun i j h ↦ by
  have hj : P.endVert i ∈ (P.path j).support := by rw [h]; exact (P.path j).end_mem_support
  exact P.mem_path_support_unique (P.path i).end_mem_support hj

/-- Every start vertex `P.startVert i` is distinct from every end vertex `P.endVert j`. -/
lemma PathSystem.startVert_ne_endVert_of_all {m : ℕ} (P : PathSystem G m) (i j : Fin m) :
    P.startVert i ≠ P.endVert j := by
  intro h
  have hj : P.startVert i ∈ (P.path j).support := by rw [h]; exact (P.path j).end_mem_support
  have hij : i = j := P.mem_path_support_unique (P.path i).start_mem_support hj
  subst hij
  exact P.start_ne_end i h

/-- The finite set $\{s_1, t_1, \ldots, s_m, t_m\}$ of all path endpoints in `P`. -/
def PathSystem.endpoints {m : ℕ} (P : PathSystem G m) : Finset V :=
  Finset.univ.image P.startVert ∪ Finset.univ.image P.endVert

lemma PathSystem.endpoints_def {m : ℕ} (P : PathSystem G m) :
    P.endpoints = Finset.univ.image P.startVert ∪ Finset.univ.image P.endVert := by rfl

@[simp, grind =]
lemma PathSystem.mem_endpoints_iff {m : ℕ} {P : PathSystem G m} {v : V} :
    v ∈ P.endpoints ↔ (∃ i : Fin m, P.startVert i = v) ∨ (∃ i : Fin m, P.endVert i = v) := by
  simp [PathSystem.endpoints_def]

lemma PathSystem.startVert_mem_endpoints {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.startVert i ∈ P.endpoints :=
  PathSystem.mem_endpoints_iff.mpr (Or.inl ⟨i, rfl⟩)

lemma PathSystem.endVert_mem_endpoints {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.endVert i ∈ P.endpoints :=
  PathSystem.mem_endpoints_iff.mpr (Or.inr ⟨i, rfl⟩)

lemma PathSystem.endpoints_subset_vertexSet {m : ℕ} (P : PathSystem G m) :
    P.endpoints ⊆ P.vertexSet := by
  intro v hv
  rcases PathSystem.mem_endpoints_iff.mp hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact PathSystem.mem_vertexSet_iff.mpr ⟨i, (P.path i).start_mem_support⟩
  · exact PathSystem.mem_vertexSet_iff.mpr ⟨i, (P.path i).end_mem_support⟩

/-- A path system of $m$ vertex-disjoint non-trivial paths has exactly $2m$ distinct endpoints. -/
@[simp, grind =]
theorem PathSystem.card_endpoints {m : ℕ} (P : PathSystem G m) : P.endpoints.card = 2 * m := by
  have hdisj : Disjoint (Finset.univ.image P.startVert) (Finset.univ.image P.endVert) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    rcases mem_image.mp h₁ with ⟨i, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨j, _, hji⟩
    exact P.startVert_ne_endVert_of_all i j hji.symm
  rw [PathSystem.endpoints_def, card_union_of_disjoint hdisj,
    card_image_of_injective _ P.startVert_injective,
    card_image_of_injective _ P.endVert_injective, card_fin]
  lia

/-- Entry vertex of the $i$-th path under orientation bit `b : Bool`: `startVert i` ($s_i$) when
`b = false` and `endVert i` ($t_i$) when `b = true`. -/
@[expose] def PathSystem.entryVert {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) : V :=
  if b then P.endVert i else P.startVert i

lemma PathSystem.entryVert_def {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    P.entryVert i b = if b then P.endVert i else P.startVert i := rfl

@[simp, grind =]
lemma PathSystem.entryVert_false {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.entryVert i false = P.startVert i := rfl

@[simp, grind =]
lemma PathSystem.entryVert_true {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.entryVert i true = P.endVert i := rfl

/-- Exit vertex of the $i$-th path under orientation bit `b : Bool`: `endVert i` ($t_i$) when
`b = false` and `startVert i` ($s_i$) when `b = true`. -/
@[expose] def PathSystem.exitVert {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) : V :=
  if b then P.startVert i else P.endVert i

lemma PathSystem.exitVert_def {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    P.exitVert i b = if b then P.startVert i else P.endVert i := rfl

@[simp, grind =]
lemma PathSystem.exitVert_false {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.exitVert i false = P.endVert i := rfl

@[simp, grind =]
lemma PathSystem.exitVert_true {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.exitVert i true = P.startVert i := rfl

lemma PathSystem.entryVert_mem_support {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    P.entryVert i b ∈ (P.path i).support := by
  cases b
  · exact (P.path i).start_mem_support
  · exact (P.path i).end_mem_support

lemma PathSystem.exitVert_mem_support {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    P.exitVert i b ∈ (P.path i).support := by
  cases b
  · exact (P.path i).end_mem_support
  · exact (P.path i).start_mem_support

lemma PathSystem.entryVert_mem_endpoints {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    P.entryVert i b ∈ P.endpoints := by
  cases b
  · exact P.startVert_mem_endpoints i
  · exact P.endVert_mem_endpoints i

lemma PathSystem.exitVert_mem_endpoints {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    P.exitVert i b ∈ P.endpoints := by
  cases b
  · exact P.endVert_mem_endpoints i
  · exact P.startVert_mem_endpoints i

/-- The entry vertex and exit vertex of an oriented path are always distinct. -/
lemma PathSystem.entryVert_ne_exitVert {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    P.entryVert i b ≠ P.exitVert i b := by
  cases b
  · exact P.start_ne_end i
  · exact (P.start_ne_end i).symm

/-- Two entry vertices coincide if and only if they have the same path index and orientation. -/
@[simp, grind =]
lemma PathSystem.entryVert_eq_iff {m : ℕ} (P : PathSystem G m) {i j : Fin m} {b₁ b₂ : Bool} :
    P.entryVert i b₁ = P.entryVert j b₂ ↔ i = j ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hj : P.entryVert i b₁ ∈ (P.path j).support := by
      rw [h]; exact P.entryVert_mem_support j b₂
    have hij : i = j := P.mem_path_support_unique (P.entryVert_mem_support i b₁) hj
    subst hij
    refine ⟨rfl, ?_⟩
    cases b₁ <;> cases b₂
    · rfl
    · exact (P.start_ne_end i h).elim
    · exact (P.start_ne_end i h.symm).elim
    · rfl
  · rintro ⟨rfl, rfl⟩; rfl

/-- Two exit vertices coincide if and only if they have the same path index and orientation. -/
@[simp, grind =]
lemma PathSystem.exitVert_eq_iff {m : ℕ} (P : PathSystem G m) {i j : Fin m} {b₁ b₂ : Bool} :
    P.exitVert i b₁ = P.exitVert j b₂ ↔ i = j ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hj : P.exitVert i b₁ ∈ (P.path j).support := by
      rw [h]; exact P.exitVert_mem_support j b₂
    have hij : i = j := P.mem_path_support_unique (P.exitVert_mem_support i b₁) hj
    subst hij
    refine ⟨rfl, ?_⟩
    cases b₁ <;> cases b₂
    · rfl
    · exact (P.start_ne_end i h.symm).elim
    · exact (P.start_ne_end i h).elim
    · rfl
  · rintro ⟨rfl, rfl⟩; rfl

/-- An entry vertex equals an exit vertex if and only if they lie on the same path with opposite
orientations. -/
lemma PathSystem.entryVert_eq_exitVert_iff {m : ℕ} (P : PathSystem G m)
    {i j : Fin m} {b₁ b₂ : Bool} :
    P.entryVert i b₁ = P.exitVert j b₂ ↔ i = j ∧ b₁ = !b₂ := by
  constructor
  · intro h
    have hj : P.entryVert i b₁ ∈ (P.path j).support := by
      rw [h]; exact P.exitVert_mem_support j b₂
    have hij : i = j := P.mem_path_support_unique (P.entryVert_mem_support i b₁) hj
    subst hij
    refine ⟨rfl, ?_⟩
    cases b₁ <;> cases b₂
    · exact (P.start_ne_end i h).elim
    · rfl
    · rfl
    · exact (P.start_ne_end i h.symm).elim
  · rintro ⟨rfl, rfl⟩; cases b₂ <;> rfl

/-- Under any fixed orientation assignment `orient : Fin m → Bool`, every entry vertex is distinct
from every exit vertex across all paths in `P`. -/
lemma PathSystem.entryVert_ne_exitVert_all {m : ℕ} (P : PathSystem G m)
    (orient : Fin m → Bool) (i j : Fin m) :
    P.entryVert i (orient i) ≠ P.exitVert j (orient j) := by
  intro h
  rcases P.entryVert_eq_exitVert_iff.mp h with ⟨rfl, hb⟩
  cases hbi : orient i <;> simp [hbi] at hb

/-- The oriented path $\overline{p}_i$ determined by orientation bit `b : Bool`: $\vv{p}_i$ when
`b = false` and $\cev{p}_i$ when `b = true`. -/
def PathSystem.orientedWalk {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    (b : Bool) → G.Walk (P.entryVert i b) (P.exitVert i b)
  | false => P.path i
  | true => (P.path i).reverse

@[simp, grind =]
lemma PathSystem.orientedWalk_false {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.orientedWalk i false = P.path i := by rfl

@[simp, grind =]
lemma PathSystem.orientedWalk_true {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    P.orientedWalk i true = (P.path i).reverse := by rfl

@[simp, grind =]
lemma PathSystem.edges_toFinset_orientedWalk {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    (P.orientedWalk i b).edges.toFinset = P.pathEdges i := by
  cases b <;> simp [PathSystem.pathEdges_def]

@[simp, grind =]
lemma PathSystem.support_toFinset_orientedWalk {m : ℕ} (P : PathSystem G m) (i : Fin m)
    (b : Bool) : (P.orientedWalk i b).support.toFinset = (P.path i).support.toFinset := by
  cases b <;> simp

lemma PathSystem.isPath_orientedWalk {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    (P.orientedWalk i b).IsPath := by
  cases b
  · exact P.isPath i
  · exact (P.isPath i).reverse

/-- A path ordering $(\sigma, \mathbf{b})$ for a path system of $m$ paths consists of a
permutation `perm : Equiv.Perm (Fin m)` and an orientation vector `orient : Fin m → Bool`
normalized so that `perm 0 = 0` and `orient 0 = false`. -/
@[ext]
structure PathOrdering (m : ℕ) where
  /-- Permutation $\sigma$ of the $m$ paths. -/
  perm : Equiv.Perm (Fin m)
  /-- Binary orientation vector $\mathbf{b} \in \{0, 1\}^m$. -/
  orient : Fin m → Bool
  /-- Normalization $\sigma(1) = 1$ (0-indexed: `perm 0 = 0`). -/
  perm_zero : ∀ h : 0 < m, perm ⟨0, h⟩ = ⟨0, h⟩
  /-- Normalization $\mathbf{b}[1] = 0$ (0-indexed: `orient 0 = false`). -/
  orient_zero : ∀ h : 0 < m, orient ⟨0, h⟩ = false

/-- The trivial path ordering with identity permutation and all paths oriented forward. -/
def PathOrdering.trivial (m : ℕ) : PathOrdering m where
  perm := Equiv.refl (Fin m)
  orient := fun _ ↦ false
  perm_zero := fun _ ↦ rfl
  orient_zero := fun _ ↦ rfl

@[simp, grind =]
lemma PathOrdering.perm_trivial (m : ℕ) :
    (PathOrdering.trivial m).perm = Equiv.refl (Fin m) := by rfl

@[simp, grind =]
lemma PathOrdering.orient_trivial (m : ℕ) (i : Fin m) :
    (PathOrdering.trivial m).orient i = false := by rfl

instance (m : ℕ) : Inhabited (PathOrdering m) := ⟨PathOrdering.trivial m⟩

/-- Equivalence between `PathOrdering m` and the subtype of normalized pairs
`(perm, orient) : Equiv.Perm (Fin m) × (Fin m → Bool)`. -/
def pathOrderingSubtypeEquiv (m : ℕ) :
    PathOrdering m ≃
      { p : Equiv.Perm (Fin m) × (Fin m → Bool) //
        (∀ h : 0 < m, p.1 ⟨0, h⟩ = ⟨0, h⟩) ∧ (∀ h : 0 < m, p.2 ⟨0, h⟩ = false) } where
  toFun ord := ⟨(ord.perm, ord.orient), ⟨ord.perm_zero, ord.orient_zero⟩⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (m : ℕ) : DecidableEq (PathOrdering m) :=
  Equiv.decidableEq (pathOrderingSubtypeEquiv m)

instance (m : ℕ) : Fintype (PathOrdering m) :=
  Fintype.ofEquiv _ (pathOrderingSubtypeEquiv m).symm

/-- Lifting a permutation `τ : Equiv.Perm (Fin m)` to a permutation of `Fin (m + 1)` that fixes
`0` and acts as `τ` on `i.succ`. -/
def liftPermSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (τ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (τ.symm i).succ)
  left_inv x := Fin.cases rfl (fun i ↦ by simp) x
  right_inv x := Fin.cases rfl (fun i ↦ by simp) x

@[simp, grind =]
lemma liftPermSucc_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) : liftPermSucc τ 0 = 0 := by rfl

@[simp, grind =]
lemma liftPermSucc_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPermSucc τ i.succ = (τ i).succ := by
  simp [liftPermSucc]

/-- Restricting a permutation `σ : Equiv.Perm (Fin (m + 1))` with `σ 0 = 0` to `Fin m`. -/
def restrictPermSucc {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ 0 = 0) :
    Equiv.Perm (Fin m) where
  toFun i := (σ i.succ).pred (fun h ↦ Fin.succ_ne_zero i (σ.injective (h.trans hσ.symm)))
  invFun i :=
    (σ.symm i.succ).pred (fun h ↦
      Fin.succ_ne_zero i (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr hσ.symm).symm)))
  left_inv i := by simp
  right_inv i := by simp

@[simp, grind =]
lemma restrictPermSucc_liftPermSucc {m : ℕ} (τ : Equiv.Perm (Fin m))
    (h : liftPermSucc τ 0 = 0 := liftPermSucc_zero τ) :
    restrictPermSucc (liftPermSucc τ) h = τ := by
  ext i; simp [restrictPermSucc]

@[simp, grind =]
lemma liftPermSucc_restrictPermSucc {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ 0 = 0) :
    liftPermSucc (restrictPermSucc σ hσ) = σ := by
  ext x
  refine Fin.cases (congrArg Fin.val hσ.symm) (fun i ↦ by simp [restrictPermSucc]) x

/-- Canonical equivalence between normalized path orderings on $m + 1$ paths and pairs of a
permutation of `Fin m` and a binary orientation vector `Fin m → Bool`. -/
def pathOrderingSuccEquiv (m : ℕ) :
    PathOrdering (m + 1) ≃ Equiv.Perm (Fin m) × (Fin m → Bool) where
  toFun ord :=
    (restrictPermSucc ord.perm (ord.perm_zero (Nat.succ_pos m)), fun i ↦ ord.orient i.succ)
  invFun p :=
    { perm := liftPermSucc p.1
      orient := Fin.cases false p.2
      perm_zero := fun _ ↦ liftPermSucc_zero p.1
      orient_zero := fun _ ↦ rfl }
  left_inv ord := by
    apply PathOrdering.ext
    · exact liftPermSucc_restrictPermSucc ord.perm (ord.perm_zero (Nat.succ_pos m))
    · funext x
      exact Fin.cases (ord.orient_zero (Nat.succ_pos m)).symm (fun _ ↦ rfl) x
  right_inv p := Prod.ext (restrictPermSucc_liftPermSucc p.1 (liftPermSucc_zero p.1)) rfl

lemma card_pathOrdering_succ (m : ℕ) :
    Fintype.card (PathOrdering (m + 1)) = 2 ^ m * m.factorial := by
  rw [Fintype.card_congr (pathOrderingSuccEquiv m), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- For a path system with $m \ge 1$ paths, there are exactly $2^{m-1}(m-1)!$ distinct path
orderings. -/
theorem card_pathOrdering {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (PathOrdering m) = 2 ^ (m - 1) * (m - 1).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using card_pathOrdering_succ k

end PathSystemsAndOrderings

/-! ### Section 2.1.1: Outside matching $O_F(\sigma, \mathbf{b})$ and compressed tour -/

section OutsideMatching

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Cyclic successor on `Fin m`, mapping $i$ to $(i + 1) \bmod m$ and wrapping $m - 1$ to $0$. -/
def nextFin {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩

lemma nextFin_def {m : ℕ} (i : Fin m) :
    nextFin i = ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =]
lemma val_nextFin {m : ℕ} (i : Fin m) : (nextFin i).val = (i.val + 1) % m := by rfl

lemma val_nextFin_of_lt {m : ℕ} (i : Fin m) (h : i.val + 1 < m) :
    (nextFin i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h

@[simp, grind =]
lemma nextFin_last (m : ℕ) : nextFin (Fin.last m) = ⟨0, Nat.succ_pos m⟩ := by
  ext; simp [nextFin]

lemma nextFin_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : nextFin i ≠ i := by
  intro h
  have hval : (i.val + 1) % m = i.val := congrArg Fin.val h
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hval; lia
  · have heq : i.val + 1 = m := by have := i.isLt; lia
    rw [heq, Nat.mod_self] at hval; lia

/-- The $i$-th outside matching edge $o_i$ for a path system `P` and path ordering `ord`, joining
the exit vertex of the $\sigma(i)$-th oriented path to the entry vertex of the $\sigma(i + 1)$-th
oriented path. -/
def PathSystem.outsideEdge {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) (i : Fin m) :
    Sym2 V :=
  s(P.exitVert (ord.perm i) (ord.orient (ord.perm i)),
    P.entryVert (ord.perm (nextFin i)) (ord.orient (ord.perm (nextFin i))))

lemma PathSystem.outsideEdge_def {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) (i : Fin m) :
    P.outsideEdge ord i =
      s(P.exitVert (ord.perm i) (ord.orient (ord.perm i)),
        P.entryVert (ord.perm (nextFin i)) (ord.orient (ord.perm (nextFin i)))) := by rfl

/-- Outside matching edge when $\mathbf{b}[\sigma(i)] = 0$ and $\mathbf{b}[\sigma(i+1)] = 0$. -/
theorem PathSystem.outsideEdge_false_false {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m)
    (i : Fin m) (h₁ : ord.orient (ord.perm i) = false)
    (h₂ : ord.orient (ord.perm (nextFin i)) = false) :
    P.outsideEdge ord i = s(P.endVert (ord.perm i), P.startVert (ord.perm (nextFin i))) := by
  simp [PathSystem.outsideEdge_def, h₁, h₂]

/-- Outside matching edge when $\mathbf{b}[\sigma(i)] = 0$ and $\mathbf{b}[\sigma(i+1)] = 1$. -/
theorem PathSystem.outsideEdge_false_true {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m)
    (i : Fin m) (h₁ : ord.orient (ord.perm i) = false)
    (h₂ : ord.orient (ord.perm (nextFin i)) = true) :
    P.outsideEdge ord i = s(P.endVert (ord.perm i), P.endVert (ord.perm (nextFin i))) := by
  simp [PathSystem.outsideEdge_def, h₁, h₂]

/-- Outside matching edge when $\mathbf{b}[\sigma(i)] = 1$ and $\mathbf{b}[\sigma(i+1)] = 0$. -/
theorem PathSystem.outsideEdge_true_false {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m)
    (i : Fin m) (h₁ : ord.orient (ord.perm i) = true)
    (h₂ : ord.orient (ord.perm (nextFin i)) = false) :
    P.outsideEdge ord i = s(P.startVert (ord.perm i), P.startVert (ord.perm (nextFin i))) := by
  simp [PathSystem.outsideEdge_def, h₁, h₂]

/-- Outside matching edge when $\mathbf{b}[\sigma(i)] = 1$ and $\mathbf{b}[\sigma(i+1)] = 1$. -/
theorem PathSystem.outsideEdge_true_true {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m)
    (i : Fin m) (h₁ : ord.orient (ord.perm i) = true)
    (h₂ : ord.orient (ord.perm (nextFin i)) = true) :
    P.outsideEdge ord i = s(P.startVert (ord.perm i), P.endVert (ord.perm (nextFin i))) := by
  simp [PathSystem.outsideEdge_def, h₁, h₂]

/-- Every outside matching edge joins two distinct endpoints. -/
lemma PathSystem.outsideEdge_ne_diag {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m)
    (i : Fin m) :
    P.exitVert (ord.perm i) (ord.orient (ord.perm i)) ≠
      P.entryVert (ord.perm (nextFin i)) (ord.orient (ord.perm (nextFin i))) :=
  (P.entryVert_ne_exitVert_all ord.orient (ord.perm (nextFin i)) (ord.perm i)).symm

/-- Distinct indices yield distinct outside matching edges. -/
lemma PathSystem.outsideEdge_injective {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    Function.Injective (P.outsideEdge ord) := by
  intro i j h
  rw [PathSystem.outsideEdge_def, PathSystem.outsideEdge_def] at h
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · exact ord.perm.injective (P.exitVert_eq_iff.mp h₁).1
  · exact (P.entryVert_ne_exitVert_all ord.orient _ _ h₁.symm).elim

/-- The outside matching $O_F(\sigma, \mathbf{b}) = \{o_1, \ldots, o_m\}$ of a path system `P`
under path ordering `ord`. -/
def PathSystem.outsideMatching {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    Finset (Sym2 V) :=
  Finset.univ.image (P.outsideEdge ord)

lemma PathSystem.outsideMatching_def {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    P.outsideMatching ord = Finset.univ.image (P.outsideEdge ord) := by rfl

@[simp, grind =]
lemma PathSystem.mem_outsideMatching_iff {m : ℕ} {P : PathSystem G m} {ord : PathOrdering m}
    {e : Sym2 V} : e ∈ P.outsideMatching ord ↔ ∃ i : Fin m, P.outsideEdge ord i = e := by
  simp [PathSystem.outsideMatching_def]

lemma PathSystem.outsideEdge_mem_outsideMatching {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) (i : Fin m) : P.outsideEdge ord i ∈ P.outsideMatching ord :=
  mem_image_of_mem (P.outsideEdge ord) (mem_univ i)

@[simp, grind =]
lemma PathSystem.card_outsideMatching {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    (P.outsideMatching ord).card = m := by
  rw [PathSystem.outsideMatching_def, card_image_of_injective _ (P.outsideEdge_injective ord),
    card_fin]

lemma PathSystem.card_outsideMatching_le {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    (P.outsideMatching ord).card ≤ m :=
  (P.card_outsideMatching ord).le

private lemma walk_support_card_le_two_of_endpoints_edge {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (he : s(v, u) ∈ p.edges) : p.support.toFinset.card ≤ 2 := by
  rcases p with _ | @⟨_, w, _, huw, q⟩
  · simp at he
  rw [Walk.cons_isPath_iff] at hp
  rw [Walk.edges_cons, List.mem_cons] at he
  rcases he with hEq | hmem
  · have hvw : v = w := by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact (huw.ne h).elim
      · exact h
    subst hvw
    have hqnil : q.Nil := Walk.isPath_iff_nil.mp hp.1
    cases hqnil
    simpa [Walk.support_cons, Walk.support_nil] using card_le_two (a := u) (b := v)
  · exact (hp.2 (q.snd_mem_support_of_mem_edges hmem)).elim

/-- Whenever a path system `P` covers at least $3$ vertices, its edge set `P.edgeSet` is disjoint
from every outside matching `P.outsideMatching ord`. -/
theorem PathSystem.disjoint_edgeSet_outsideMatching {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) (hcard : 3 ≤ P.vertexSet.card) :
    Disjoint P.edgeSet (P.outsideMatching ord) := by
  rw [Finset.disjoint_left]
  intro e heP heO
  obtain ⟨j, hj⟩ := PathSystem.mem_edgeSet_iff.mp heP
  obtain ⟨i, rfl⟩ := PathSystem.mem_outsideMatching_iff.mp heO
  have hj_edges : P.outsideEdge ord i ∈ (P.path j).edges := PathSystem.mem_pathEdges_iff.mp hj
  rw [PathSystem.outsideEdge_def] at hj_edges
  have h1_supp := (P.path j).fst_mem_support_of_mem_edges hj_edges
  have h2_supp := (P.path j).snd_mem_support_of_mem_edges hj_edges
  have hi_eq : ord.perm i = j := P.mem_path_support_unique (P.exitVert_mem_support _ _) h1_supp
  have hnext_eq : ord.perm (nextFin i) = j :=
    P.mem_path_support_unique (P.entryVert_mem_support _ _) h2_supp
  have hnext_i : nextFin i = i := ord.perm.injective (hnext_eq.trans hi_eq.symm)
  by_cases hm2 : 2 ≤ m
  · exact nextFin_ne_self hm2 i hnext_i
  · have hm1 : m = 1 := by have := i.pos; lia
    subst hm1
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hi0 : ord.perm i = 0 := Subsingleton.elim _ 0
    have hni0 : ord.perm (nextFin i) = 0 := Subsingleton.elim _ 0
    have hor0 : ord.orient 0 = false := ord.orient_zero Nat.one_pos
    rw [hi0, hni0, hor0, PathSystem.exitVert_false, PathSystem.entryVert_false] at hj_edges
    have hle2 := walk_support_card_le_two_of_endpoints_edge (P.path 0) (P.isPath 0) hj_edges
    have hvset : P.vertexSet = (P.path 0).support.toFinset := by
      ext v; simp [PathSystem.mem_vertexSet_iff, Fin.exists_fin_one]
    rw [hvset] at hcard; lia

/-- For any path system with at least $2$ paths, `P.edgeSet` is disjoint from every outside
matching `P.outsideMatching ord`. -/
theorem PathSystem.disjoint_edgeSet_outsideMatching_of_two_le {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) (hm : 2 ≤ m) :
    Disjoint P.edgeSet (P.outsideMatching ord) := by
  apply P.disjoint_edgeSet_outsideMatching ord
  have h1 : P.endpoints.card ≤ P.vertexSet.card := card_le_card P.endpoints_subset_vertexSet
  have h2 : P.endpoints.card = 2 * m := P.card_endpoints
  lia

/-- The edge set $T_F(\sigma, \mathbf{b}) = F \cup O_F(\sigma, \mathbf{b})$ of the compressed tour
joining the paths of `P` with `P.outsideMatching ord`. -/
def PathSystem.compressedTourEdges {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    Finset (Sym2 V) :=
  P.edgeSet ∪ P.outsideMatching ord

lemma PathSystem.compressedTourEdges_def {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    P.compressedTourEdges ord = P.edgeSet ∪ P.outsideMatching ord := by rfl

@[simp, grind =]
lemma PathSystem.mem_compressedTourEdges_iff {m : ℕ} {P : PathSystem G m} {ord : PathOrdering m}
    {e : Sym2 V} : e ∈ P.compressedTourEdges ord ↔ e ∈ P.edgeSet ∨ e ∈ P.outsideMatching ord :=
  mem_union

lemma PathSystem.edgeSet_subset_compressedTourEdges {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) : P.edgeSet ⊆ P.compressedTourEdges ord :=
  subset_union_left

lemma PathSystem.outsideMatching_subset_compressedTourEdges {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) : P.outsideMatching ord ⊆ P.compressedTourEdges ord :=
  subset_union_right

end OutsideMatching

/-! ### Section 5.1.2: Exact $2m$ ordering-extension count -/

section PathOrderingExtension

private def removeAt {m : ℕ} (k x : Fin (m + 1)) (hx : x ≠ k) : Fin m :=
  if h : x < k then
    x.castPred (ne_of_lt (lt_of_lt_of_le h (Fin.le_last k)))
  else
    x.pred (fun h0 ↦ by
      subst h0
      exact hx (le_antisymm (Fin.zero_le k) (not_lt.mp h)))

private lemma succAbove_removeAt {m : ℕ} (k x : Fin (m + 1)) (hx : x ≠ k) :
    k.succAbove (removeAt k x hx) = x := by
  unfold removeAt
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using h)]; simp
  · have hkx : k < x := lt_of_le_of_ne (not_lt.mp h) hx.symm
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le k) hkx)
    have hle : k ≤ (x.pred hx0).castSucc := by
      rw [Fin.le_def]; change k.val ≤ x.val - 1; have : k.val < x.val := hkx; lia
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp

private lemma removeAt_succAbove {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    removeAt k (k.succAbove i) (Fin.succAbove_ne k i) = i :=
  Fin.succAbove_right_injective (succAbove_removeAt k (k.succAbove i) (Fin.succAbove_ne k i))

private lemma removeAt_zero {m : ℕ} (hm : 1 ≤ m) {k : Fin (m + 1)} (hk : k ≠ 0) :
    removeAt k 0 hk.symm = ⟨0, hm⟩ := by
  have hpos : (0 : Fin (m + 1)) < k := lt_of_le_of_ne (Fin.zero_le k) hk.symm
  unfold removeAt
  split_ifs
  rfl

private lemma succAbove_zero_of_ne_zero {m : ℕ} (hm : 1 ≤ m) {k : Fin (m + 1)} (hk : k ≠ 0) :
    k.succAbove ⟨0, hm⟩ = 0 := by
  have hlt : (⟨0, hm⟩ : Fin m).castSucc < k := by
    change (0 : Fin (m + 1)) < k
    exact lt_of_le_of_ne (Fin.zero_le k) hk.symm
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl

private lemma symm_last_ne_zero {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 1)))
    (hσ : σ 0 = 0) : σ.symm (Fin.last m) ≠ 0 := by
  intro h
  have hlast : Fin.last m = 0 := by
    calc Fin.last m = σ (σ.symm (Fin.last m)) := (σ.apply_symm_apply _).symm
      _ = σ 0 := by rw [h]
      _ = 0 := hσ
  have hm0 : m = 0 := congrArg Fin.val hlast
  lia

private def restrictPermAtLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun i :=
    (σ ((σ.symm (Fin.last m)).succAbove i)).castPred (fun h ↦
      Fin.succAbove_ne _ i (σ.injective (h.trans (σ.apply_symm_apply _).symm)))
  invFun j :=
    removeAt (σ.symm (Fin.last m)) (σ.symm j.castSucc) (fun h ↦
      (Fin.castSucc_lt_last j).ne (σ.symm.injective h))
  left_inv i := by
    simp only [Fin.castSucc_castPred, Equiv.symm_apply_apply]
    exact removeAt_succAbove _ i
  right_inv j := by
    simp only [succAbove_removeAt, Equiv.apply_symm_apply, Fin.castPred_castSucc]

private def extendPermAtLast {m : ℕ} (τ : Equiv.Perm (Fin m)) (pos : Fin m) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x :=
    if h : x = pos.succ then Fin.last m else (τ (removeAt pos.succ x h)).castSucc
  invFun y :=
    if h : y = Fin.last m then pos.succ else pos.succ.succAbove (τ.symm (y.castPred h))
  left_inv x := by
    dsimp only
    by_cases hx : x = pos.succ
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      have hne : (τ (removeAt pos.succ x hx)).castSucc ≠ Fin.last m := (Fin.castSucc_lt_last _).ne
      simp [hne, succAbove_removeAt]
  right_inv y := by
    dsimp only
    by_cases hy : y = Fin.last m
    · simp [hy]
    · simp only [hy, ↓reduceDIte]
      have hne : pos.succ.succAbove (τ.symm (y.castPred hy)) ≠ pos.succ :=
        Fin.succAbove_ne pos.succ _
      simp [hne, removeAt_succAbove]

private lemma extendPermAtLast_symm_last {m : ℕ} (τ : Equiv.Perm (Fin m)) (pos : Fin m) :
    (extendPermAtLast τ pos).symm (Fin.last m) = pos.succ := by
  simp [extendPermAtLast]

private lemma restrictPermAtLast_extendPermAtLast {m : ℕ} (τ : Equiv.Perm (Fin m)) (pos : Fin m) :
    restrictPermAtLast (extendPermAtLast τ pos) = τ := by
  apply Equiv.ext
  intro i
  apply Fin.castSucc_injective
  simp only [restrictPermAtLast, Equiv.coe_fn_mk, extendPermAtLast_symm_last, Fin.castSucc_castPred]
  have hne : pos.succ.succAbove i ≠ pos.succ := Fin.succAbove_ne pos.succ i
  simp [extendPermAtLast, hne, removeAt_succAbove]

private lemma extendPermAtLast_restrictPermAtLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hk : σ.symm (Fin.last m) ≠ 0) :
    extendPermAtLast (restrictPermAtLast σ) ((σ.symm (Fin.last m)).pred hk) = σ := by
  apply Equiv.ext
  intro x
  have hsucc : ((σ.symm (Fin.last m)).pred hk).succ = σ.symm (Fin.last m) := Fin.succ_pred _ _
  simp only [extendPermAtLast, Equiv.coe_fn_mk]
  split_ifs with hx
  · rw [hx, hsucc, Equiv.apply_symm_apply]
  · simp only [restrictPermAtLast, Equiv.coe_fn_mk, Fin.castSucc_castPred]
    have hx' : x ≠ σ.symm (Fin.last m) := fun h ↦ hx (h.trans hsucc.symm)
    have hrem :
        (σ.symm (Fin.last m)).succAbove
          (removeAt ((σ.symm (Fin.last m)).pred hk).succ x hx) = x := by
      simpa [hsucc] using succAbove_removeAt (σ.symm (Fin.last m)) x hx'
    rw [hrem]

/-- Restriction of a path ordering `ord' : PathOrdering (m + 1)` to its first $m$ paths ($m \ge 1$)
by deleting `Fin.last m` from the cyclic order and restricting orientations to `Fin.castSucc`. -/
def PathOrdering.restrict {m : ℕ} (ord' : PathOrdering (m + 1)) (hm : 1 ≤ m) :
    PathOrdering m where
  perm := restrictPermAtLast ord'.perm
  orient := fun j ↦ ord'.orient j.castSucc
  perm_zero := fun h ↦ by
    have hk : ord'.perm.symm (Fin.last m) ≠ 0 :=
      symm_last_ne_zero hm ord'.perm (ord'.perm_zero (Nat.succ_pos m))
    have h0 : (ord'.perm.symm (Fin.last m)).succAbove ⟨0, h⟩ = 0 :=
      succAbove_zero_of_ne_zero h hk
    have hσ0 : ord'.perm 0 = 0 := ord'.perm_zero (Nat.succ_pos m)
    apply Fin.ext
    simp [restrictPermAtLast, h0, hσ0]
  orient_zero := fun _ ↦ ord'.orient_zero (Nat.succ_pos m)

@[simp, grind =]
lemma PathOrdering.orient_restrict {m : ℕ} (ord' : PathOrdering (m + 1)) (hm : 1 ≤ m)
    (j : Fin m) : (ord'.restrict hm).orient j = ord'.orient j.castSucc := by rfl

lemma PathOrdering.castSucc_perm_restrict {m : ℕ} (ord' : PathOrdering (m + 1)) (hm : 1 ≤ m)
    (i : Fin m) :
    ((ord'.restrict hm).perm i).castSucc =
      ord'.perm ((ord'.perm.symm (Fin.last m)).succAbove i) := by
  simp [PathOrdering.restrict, restrictPermAtLast]

lemma PathOrdering.perm_symm_restrict_lt_iff {m : ℕ} (ord' : PathOrdering (m + 1)) (hm : 1 ≤ m)
    (i j : Fin m) :
    (ord'.restrict hm).perm.symm i < (ord'.restrict hm).perm.symm j ↔
      ord'.perm.symm i.castSucc < ord'.perm.symm j.castSucc := by
  let k := ord'.perm.symm (Fin.last m)
  have hL : k.succAbove ((ord'.restrict hm).perm.symm i) = ord'.perm.symm i.castSucc :=
    ord'.perm.injective (by
      rw [← PathOrdering.castSucc_perm_restrict ord' hm, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply])
  have hR : k.succAbove ((ord'.restrict hm).perm.symm j) = ord'.perm.symm j.castSucc :=
    ord'.perm.injective (by
      rw [← PathOrdering.castSucc_perm_restrict ord' hm, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply])
  rw [← hL, ← hR]
  exact (Fin.strictMono_succAbove k).lt_iff_lt.symm

/-- Extension of a path ordering `ord : PathOrdering m` ($m \ge 1$) by inserting `Fin.last m` at
position `pos.succ` (immediately after `ord.perm pos`) with orientation `b : Bool`. -/
def PathOrdering.extend {m : ℕ} (ord : PathOrdering m) (hm : 1 ≤ m) (pos : Fin m) (b : Bool) :
    PathOrdering (m + 1) where
  perm := extendPermAtLast ord.perm pos
  orient := Fin.lastCases b ord.orient
  perm_zero := fun _ ↦ by
    have hne : (0 : Fin (m + 1)) ≠ pos.succ := (Fin.succ_ne_zero pos).symm
    change extendPermAtLast ord.perm pos 0 = 0
    simp only [extendPermAtLast, Equiv.coe_fn_mk]
    split_ifs with h
    · exact (hne h).elim
    · rw [removeAt_zero hm (Fin.succ_ne_zero pos), ord.perm_zero hm]; rfl
  orient_zero := fun _ ↦ by
    change Fin.lastCases b ord.orient (⟨0, hm⟩ : Fin m).castSucc = false
    rw [Fin.lastCases_castSucc]
    exact ord.orient_zero hm

@[simp, grind =]
lemma PathOrdering.orient_extend_castSucc {m : ℕ} (ord : PathOrdering m) (hm : 1 ≤ m)
    (pos : Fin m) (b : Bool) (j : Fin m) :
    (ord.extend hm pos b).orient j.castSucc = ord.orient j := by
  change Fin.lastCases b ord.orient j.castSucc = ord.orient j
  exact Fin.lastCases_castSucc j

@[simp, grind =]
lemma PathOrdering.orient_extend_last {m : ℕ} (ord : PathOrdering m) (hm : 1 ≤ m)
    (pos : Fin m) (b : Bool) :
    (ord.extend hm pos b).orient (Fin.last m) = b := by
  change Fin.lastCases b ord.orient (Fin.last m) = b
  exact Fin.lastCases_last

@[simp, grind =]
lemma PathOrdering.perm_extend_succ {m : ℕ} (ord : PathOrdering m) (hm : 1 ≤ m)
    (pos : Fin m) (b : Bool) :
    (ord.extend hm pos b).perm pos.succ = Fin.last m := by
  simp [PathOrdering.extend, extendPermAtLast]

@[simp, grind =]
lemma PathOrdering.perm_extend_succAbove {m : ℕ} (ord : PathOrdering m) (hm : 1 ≤ m)
    (pos : Fin m) (b : Bool) (i : Fin m) :
    (ord.extend hm pos b).perm (pos.succ.succAbove i) = (ord.perm i).castSucc := by
  have hne : pos.succ.succAbove i ≠ pos.succ := Fin.succAbove_ne pos.succ i
  simp [PathOrdering.extend, extendPermAtLast, hne, removeAt_succAbove]

@[simp, grind =]
lemma PathOrdering.restrict_extend {m : ℕ} (ord : PathOrdering m) (hm : 1 ≤ m)
    (pos : Fin m) (b : Bool) :
    (ord.extend hm pos b).restrict hm = ord := by
  apply PathOrdering.ext
  · exact restrictPermAtLast_extendPermAtLast ord.perm pos
  · funext j; exact ord.orient_extend_castSucc hm pos b j

/-- Explicit bijection between extensions `ord' : PathOrdering (m + 1)` restricting to a given
`ord : PathOrdering m` ($m \ge 1$) and pairs `(pos, b) : Fin m × Bool` specifying the insertion
slot `pos` and orientation `b` of the newly adjoined path. -/
def pathOrderingExtensionEquiv {m : ℕ} (hm : 1 ≤ m) (ord : PathOrdering m) :
    {ord' : PathOrdering (m + 1) // ord'.restrict hm = ord} ≃ Fin m × Bool where
  toFun x :=
    ((x.1.perm.symm (Fin.last m)).pred
        (symm_last_ne_zero hm x.1.perm (x.1.perm_zero (Nat.succ_pos m))),
      x.1.orient (Fin.last m))
  invFun p := ⟨ord.extend hm p.1 p.2, ord.restrict_extend hm p.1 p.2⟩
  left_inv x := by
    rcases x with ⟨ord', hres⟩
    apply Subtype.ext
    apply PathOrdering.ext
    · have hperm : ord.perm = restrictPermAtLast ord'.perm := by
        rw [← hres]; rfl
      change extendPermAtLast ord.perm _ = ord'.perm
      rw [hperm]
      exact extendPermAtLast_restrictPermAtLast ord'.perm
        (symm_last_ne_zero hm ord'.perm (ord'.perm_zero (Nat.succ_pos m)))
    · funext y
      refine Fin.lastCases ?_ ?_ y
      · exact ord.orient_extend_last hm _ (ord'.orient (Fin.last m))
      · intro j
        rw [ord.orient_extend_castSucc]
        exact (congrArg (fun o ↦ o.orient j) hres).symm
  right_inv p := by
    rcases p with ⟨pos, b⟩
    apply Prod.ext
    · apply Fin.ext
      have hsymm : (ord.extend hm pos b).perm.symm (Fin.last m) = pos.succ :=
        extendPermAtLast_symm_last ord.perm pos
      simp [hsymm]
    · exact ord.orient_extend_last hm pos b

@[simp, grind =]
lemma pathOrderingExtensionEquiv_symm_apply {m : ℕ} (hm : 1 ≤ m) (ord : PathOrdering m)
    (pos : Fin m) (b : Bool) :
    ((pathOrderingExtensionEquiv hm ord).symm (pos, b)).val = ord.extend hm pos b := by rfl

/-- Each path ordering `ord : PathOrdering m` ($m \ge 1$) has exactly $2m$ extensions to a path
ordering on $m + 1$ paths. -/
theorem card_pathOrdering_extensions {m : ℕ} (hm : 1 ≤ m) (ord : PathOrdering m) :
    Fintype.card {ord' : PathOrdering (m + 1) // ord'.restrict hm = ord} = 2 * m := by
  rw [Fintype.card_congr (pathOrderingExtensionEquiv hm ord), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Finset-filter form of the exact $2m$ ordering-extension count. -/
theorem card_filter_pathOrdering_restrict {m : ℕ} (hm : 1 ≤ m) (ord : PathOrdering m) :
    (Finset.univ.filter (fun ord' : PathOrdering (m + 1) ↦ ord'.restrict hm = ord)).card =
      2 * m := by
  rw [← Fintype.card_subtype, card_pathOrdering_extensions hm ord]

end PathOrderingExtension

/-! ### Section 2.1.4: Adopting a TSP solver and penalty-cost fixing of outside matchings -/

section AdoptingTSPSolver

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- For any two tours `T₁ T₂ : Tour G`, `(T₁.edgeSet \ T₂.edgeSet).card` equals
`(T₂.edgeSet \ T₁.edgeSet).card`. -/
lemma Tour.card_sdiff_eq_card_sdiff (T₁ T₂ : Tour G) :
    (T₁.edgeSet \ T₂.edgeSet).card = (T₂.edgeSet \ T₁.edgeSet).card := by
  let _ : Fintype V := T₁.isHamiltonianCycle.isHamiltonian_tail.fintype
  have h₁ := card_sdiff_add_card_inter T₁.edgeSet T₂.edgeSet
  have h₂ := card_sdiff_add_card_inter T₂.edgeSet T₁.edgeSet
  rw [inter_comm] at h₂; rw [T₁.card_edgeSet] at h₁; rw [T₂.card_edgeSet] at h₂; lia

/-- Removing `T₁.edgeSet \ T₂.edgeSet` from `T₁.edgeSet` and adding `T₂.edgeSet \ T₁.edgeSet`
yields `T₂.edgeSet`. -/
lemma Tour.sdiff_sdiff_union_sdiff (T₁ T₂ : Tour G) :
    (T₁.edgeSet \ (T₁.edgeSet \ T₂.edgeSet)) ∪ (T₂.edgeSet \ T₁.edgeSet) = T₂.edgeSet := by
  ext e; by_cases he : e ∈ T₁.edgeSet <;> simp [he]

/-- Any two tours `T₁ T₂ : Tour G` with distinct edge sets differ in at least `2` edges in each
direction. -/
theorem two_le_card_sdiff_of_edgeSet_ne {T₁ T₂ : Tour G} (hne : T₁.edgeSet ≠ T₂.edgeSet) :
    2 ≤ (T₁.edgeSet \ T₂.edgeSet).card := by
  let _ : Fintype V := T₁.isHamiltonianCycle.isHamiltonian_tail.fintype
  by_contra hlt
  have hne_empty : T₁.edgeSet \ T₂.edgeSet ≠ ∅ := by
    intro hemp
    have hsub : T₁.edgeSet ⊆ T₂.edgeSet := sdiff_eq_empty_iff_subset.mp hemp
    exact hne (eq_of_subset_of_card_le hsub (by rw [T₁.card_edgeSet, T₂.card_edgeSet]))
  have hpos : 0 < (T₁.edgeSet \ T₂.edgeSet).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr hne_empty)
  have hcard₁ : (T₁.edgeSet \ T₂.edgeSet).card = 1 := by lia
  have hcard₂ : (T₂.edgeSet \ T₁.edgeSet).card = 1 := by
    rw [← Tour.card_sdiff_eq_card_sdiff T₁ T₂, hcard₁]
  obtain ⟨e₁, he₁⟩ := card_eq_one.mp hcard₁
  obtain ⟨e₂, he₂⟩ := card_eq_one.mp hcard₂
  have he₁_mem : e₁ ∈ T₁.edgeSet \ T₂.edgeSet := by rw [he₁]; simp
  have he₂_mem : e₂ ∈ T₂.edgeSet \ T₁.edgeSet := by rw [he₂]; simp
  obtain ⟨he₁T₁, he₁T₂⟩ := mem_sdiff.mp he₁_mem
  obtain ⟨he₂T₂, he₂T₁⟩ := mem_sdiff.mp he₂_mem
  induction e₁ with
  | h u v =>
    have huv : u ≠ v := T₁.ne_of_mem_edgeSet he₁T₁
    have hmem_e₂ : ∀ w : V, s(w, (if w = u then v else u)) = s(u, v) → w ∈ e₂ := by
      intro w hw_eq
      have hw_mem : s(w, (if w = u then v else u)) ∈ T₁.edgeSet := hw_eq.symm ▸ he₁T₁
      obtain ⟨x, hxw, _, hsx_T₁, hinc₁⟩ := T₁.exists_other_incidentEdge hw_mem
      have hsx_ne : s(w, x) ≠ s(u, v) := by
        rw [← hw_eq]; intro hEq
        have hww : w ≠ (if w = u then v else u) := T₁.ne_of_mem_edgeSet hw_mem
        rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hxw h
        · exact hww h
      have hsx_T₂ : s(w, x) ∈ T₂.edgeSet := by
        by_contra hnot
        have : s(w, x) ∈ ({s(u, v)} : Finset (Sym2 V)) := by
          rw [← he₁, mem_sdiff]; exact ⟨hsx_T₁, hnot⟩
        exact hsx_ne (mem_singleton.mp this)
      obtain ⟨y, hyx, _, hsy_T₂, _⟩ := T₂.exists_other_incidentEdge hsx_T₂
      have hsy_not_T₁ : s(w, y) ∉ T₁.edgeSet := by
        intro hsy_T₁
        have hwy : w ≠ y := T₂.ne_of_mem_edgeSet hsy_T₂
        have hmem_inc : s(w, y) ∈ incidentEdges T₁.edgeSet w :=
          mem_incidentEdges_iff.mpr ⟨hsy_T₁, Sym2.mem_mk_left w y⟩
        rw [hinc₁, mem_insert, mem_singleton] at hmem_inc
        rcases hmem_inc with h₁ | h₂
        · rw [hw_eq] at h₁; exact he₁T₂ (h₁ ▸ hsy_T₂)
        · rcases Sym2.eq_iff.mp h₂ with ⟨_, h⟩ | ⟨_, h⟩
          · exact hyx h
          · exact hwy h.symm
      have hsy_eq_e₂ : s(w, y) = e₂ := by
        have : s(w, y) ∈ ({e₂} : Finset (Sym2 V)) := by
          rw [← he₂, mem_sdiff]; exact ⟨hsy_T₂, hsy_not_T₁⟩
        exact mem_singleton.mp this
      rw [← hsy_eq_e₂]; exact Sym2.mem_mk_left w y
    have hu_e₂ : u ∈ e₂ := hmem_e₂ u (by simp)
    have hv_e₂ : v ∈ e₂ := hmem_e₂ v (by simp [huv.symm, Sym2.eq_swap])
    have he₂_eq : e₂ = s(u, v) := by
      induction e₂ with
      | h a b =>
        rcases Sym2.mem_iff.mp hu_e₂ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv_e₂ with h₁ | h₂
        · exact (huv h₁.symm).elim
        · subst h₂; rfl
        · subst h₁; exact Sym2.eq_swap
        · exact (huv h₂.symm).elim
    exact he₂T₁ (he₂_eq ▸ he₁T₁)

/-- For any two tours `T₁ T₂ : Tour G`, the difference of their lengths equals the difference
between the total lengths of `T₁.edgeSet \ T₂.edgeSet` and `T₂.edgeSet \ T₁.edgeSet`. -/
lemma Tour.length_sub_length_eq_sum_sdiff_sub_sum_sdiff (d : Sym2 V → ℝ) (T₁ T₂ : Tour G) :
    T₁.length d - T₂.length d =
      (∑ e ∈ T₁.edgeSet \ T₂.edgeSet, d e) - (∑ e ∈ T₂.edgeSet \ T₁.edgeSet, d e) := by
  rw [Tour.length_def, Tour.length_def]
  have h₁' := sum_sdiff (inter_subset_left (s₁ := T₁.edgeSet) (s₂ := T₂.edgeSet)) (f := d)
  have h₂' := sum_sdiff (inter_subset_right (s₁ := T₁.edgeSet) (s₂ := T₂.edgeSet)) (f := d)
  rw [sdiff_inter_self_left] at h₁'; rw [sdiff_inter_self_right] at h₂'; linarith

/-- Any tour `T' : Tour G` strictly shorter than `T_curr : Tour G` defines a canonical $k$-opt
move on `T_curr` with $k = |E(T_{\mathrm{curr}}) \setminus E(T')| \ge 2$. -/
def KOptMove.ofShorterTour {d : Sym2 V → ℝ} {T_curr T' : Tour G}
    (hlt : T'.length d < T_curr.length d) :
    KOptMove G d (T_curr.edgeSet \ T'.edgeSet).card T_curr where
  deleted := T_curr.edgeSet \ T'.edgeSet
  added := T'.edgeSet \ T_curr.edgeSet
  newTour := T'
  two_le_k :=
    two_le_card_sdiff_of_edgeSet_ne fun hEq ↦
      ne_of_lt hlt (Tour.length_eq_of_edgeSet_eq hEq.symm)
  deleted_subset := sdiff_subset
  card_deleted := rfl
  card_added := (Tour.card_sdiff_eq_card_sdiff T_curr T').symm
  newTour_edgeSet := (Tour.sdiff_sdiff_union_sdiff T_curr T').symm
  sum_added_lt_sum_deleted := by
    linarith [Tour.length_sub_length_eq_sum_sdiff_sub_sum_sdiff d T_curr T']

@[simp, grind =]
lemma KOptMove.deleted_ofShorterTour {d : Sym2 V → ℝ} {T_curr T' : Tour G}
    (hlt : T'.length d < T_curr.length d) :
    (KOptMove.ofShorterTour hlt).deleted = T_curr.edgeSet \ T'.edgeSet := by rfl

@[simp, grind =]
lemma KOptMove.added_ofShorterTour {d : Sym2 V → ℝ} {T_curr T' : Tour G}
    (hlt : T'.length d < T_curr.length d) :
    (KOptMove.ofShorterTour hlt).added = T'.edgeSet \ T_curr.edgeSet := by rfl

@[simp, grind =]
lemma KOptMove.newTour_ofShorterTour {d : Sym2 V → ℝ} {T_curr T' : Tour G}
    (hlt : T'.length d < T_curr.length d) :
    (KOptMove.ofShorterTour hlt).newTour = T' := by rfl

/-- Given a tour `T_curr : Tour G` and an outside matching `O`, any strictly shorter tour
`T' : Tour G` containing all edges of `O` yields a valid $k$-opt move for `T_curr` whose deleted
edges all belong to `T_curr.edgeSet \ O`. -/
theorem exists_kOptMove_of_shorter_tour_containing_outsideMatching
    {d : Sym2 V → ℝ} {T_curr T' : Tour G} {O : Finset (Sym2 V)}
    (hO_new : O ⊆ T'.edgeSet) (hlt : T'.length d < T_curr.length d) :
    ∃ (k : ℕ) (mov : KOptMove G d k T_curr),
      mov.deleted = T_curr.edgeSet \ T'.edgeSet ∧
      mov.added = T'.edgeSet \ T_curr.edgeSet ∧
      mov.newTour = T' ∧
      mov.deleted ⊆ T_curr.edgeSet \ O :=
  ⟨(T_curr.edgeSet \ T'.edgeSet).card, KOptMove.ofShorterTour hlt, rfl, rfl, rfl,
    sdiff_subset_sdiff Subset.rfl hO_new⟩

/-- Edge-length function modified by adding a penalty constant `M : ℝ` to the cost of every edge
not in the outside matching `O`. -/
def penalizedLength (d : Sym2 V → ℝ) (O : Finset (Sym2 V)) (M : ℝ) (e : Sym2 V) : ℝ :=
  if e ∈ O then d e else d e + M

lemma penalizedLength_def (d : Sym2 V → ℝ) (O : Finset (Sym2 V)) (M : ℝ) (e : Sym2 V) :
    penalizedLength d O M e = if e ∈ O then d e else d e + M := by rfl

@[simp, grind =]
lemma penalizedLength_of_mem {d : Sym2 V → ℝ} {O : Finset (Sym2 V)} {M : ℝ} {e : Sym2 V}
    (he : e ∈ O) : penalizedLength d O M e = d e := by
  simp [penalizedLength_def, he]

@[simp, grind =]
lemma penalizedLength_of_notMem {d : Sym2 V → ℝ} {O : Finset (Sym2 V)} {M : ℝ} {e : Sym2 V}
    (he : e ∉ O) : penalizedLength d O M e = d e + M := by
  simp [penalizedLength_def, he]

/-- The penalized length of any tour `T : Tour G` equals its original length `T.length d` plus
`((T.edgeSet \ O).card : ℝ) * M`. -/
theorem Tour.length_penalizedLength_eq (d : Sym2 V → ℝ) (O : Finset (Sym2 V)) (M : ℝ)
    (T : Tour G) :
    T.length (penalizedLength d O M) = T.length d + ((T.edgeSet \ O).card : ℝ) * M := by
  have hpeq : ∀ e, penalizedLength d O M e = d e + if e ∈ O then 0 else M := fun e ↦ by
    by_cases he : e ∈ O <;> simp [he]
  simp only [Tour.length_def, hpeq, sum_add_distrib]
  congr 1
  rw [← sum_filter_not_add_sum_filter T.edgeSet (· ∈ O)]
  have h₁ : ∑ x ∈ T.edgeSet with x ∉ O, (if x ∈ O then (0 : ℝ) else M) =
      ((T.edgeSet \ O).card : ℝ) * M := by
    rw [← sdiff_eq_filter]
    have : ∑ x ∈ T.edgeSet \ O, (if x ∈ O then (0 : ℝ) else M) = ∑ _x ∈ T.edgeSet \ O, M :=
      sum_congr rfl fun e he ↦ by simp [(mem_sdiff.mp he).2]
    rw [this, sum_const, nsmul_eq_mul]
  have h₂ : ∑ x ∈ T.edgeSet with x ∈ O, (if x ∈ O then (0 : ℝ) else M) = 0 :=
    sum_eq_zero fun e he ↦ by simp [(mem_filter.mp he).2]
  linarith

/-- For any two tours `T₁ T₂ : Tour G` that both include all edges of `O`, the number of non-`O`
edges in `T₁` and `T₂` are equal. -/
lemma Tour.card_sdiff_eq_of_subset {O : Finset (Sym2 V)} {T₁ T₂ : Tour G}
    (h₁ : O ⊆ T₁.edgeSet) (h₂ : O ⊆ T₂.edgeSet) :
    (T₁.edgeSet \ O).card = (T₂.edgeSet \ O).card := by
  let _ : Fintype V := T₁.isHamiltonianCycle.isHamiltonian_tail.fintype
  have hc₁ : (T₁.edgeSet \ O).card + O.card = Fintype.card V := by
    rw [card_sdiff_add_card_eq_card h₁, T₁.card_edgeSet]
  have hc₂ : (T₂.edgeSet \ O).card + O.card = Fintype.card V := by
    rw [card_sdiff_add_card_eq_card h₂, T₂.card_edgeSet]
  lia

/-- On tours containing `O`, comparing lengths under `penalizedLength d O M` is equivalent to
comparing lengths under `d`. -/
@[simp, grind =]
theorem Tour.length_penalizedLength_lt_iff_of_subset
    {d : Sym2 V → ℝ} {O : Finset (Sym2 V)} {M : ℝ} {T' T₁ : Tour G}
    (h' : O ⊆ T'.edgeSet) (h₁ : O ⊆ T₁.edgeSet) :
    T'.length (penalizedLength d O M) < T₁.length (penalizedLength d O M) ↔
      T'.length d < T₁.length d := by
  rw [T'.length_penalizedLength_eq, T₁.length_penalizedLength_eq,
    Tour.card_sdiff_eq_of_subset h' h₁]
  exact add_lt_add_iff_right _

/-- If `T₁` contains `O` and `T₂` omits at least one edge of `O`, then `T₂` contains strictly more
edges outside `O` than `T₁`. -/
lemma Tour.card_sdiff_lt_of_not_subset {O : Finset (Sym2 V)} {T₁ T₂ : Tour G}
    (h₁ : O ⊆ T₁.edgeSet) (h₂ : ¬O ⊆ T₂.edgeSet) :
    (T₁.edgeSet \ O).card + 1 ≤ (T₂.edgeSet \ O).card := by
  let _ : Fintype V := T₁.isHamiltonianCycle.isHamiltonian_tail.fintype
  have hc₁ : (T₁.edgeSet \ O).card + O.card = Fintype.card V := by
    rw [card_sdiff_add_card_eq_card h₁, T₁.card_edgeSet]
  have hc₂ : (T₂.edgeSet \ O).card + (T₂.edgeSet ∩ O).card = Fintype.card V := by
    rw [card_sdiff_add_card_inter, T₂.card_edgeSet]
  have hssub : T₂.edgeSet ∩ O ⊂ O := by
    rw [ssubset_iff_subset_ne]
    refine ⟨inter_subset_right, fun hEq ↦ h₂ ?_⟩
    rw [← hEq]; exact inter_subset_left
  have hlt : (T₂.edgeSet ∩ O).card < O.card := card_lt_card hssub
  lia

/-- If `T₁` contains all edges of `O` and `T₂` omits at least one edge of `O`, then for any
non-negative penalty constant `M > T₁.length d - T₂.length d`, the penalized length of `T₁` is
strictly less than that of `T₂`. -/
theorem Tour.length_penalizedLength_lt_of_not_subset
    {d : Sym2 V → ℝ} {O : Finset (Sym2 V)} {M : ℝ} {T₁ T₂ : Tour G}
    (h₁ : O ⊆ T₁.edgeSet) (h₂ : ¬O ⊆ T₂.edgeSet)
    (hM_nonneg : 0 ≤ M) (hM : T₁.length d - T₂.length d < M) :
    T₁.length (penalizedLength d O M) < T₂.length (penalizedLength d O M) := by
  rw [T₁.length_penalizedLength_eq, T₂.length_penalizedLength_eq]
  have hcard : ((T₁.edgeSet \ O).card : ℝ) + 1 ≤ ((T₂.edgeSet \ O).card : ℝ) := by
    exact_mod_cast Tour.card_sdiff_lt_of_not_subset h₁ h₂
  have hmul : (((T₁.edgeSet \ O).card : ℝ) + 1) * M ≤ ((T₂.edgeSet \ O).card : ℝ) * M :=
    mul_le_mul_of_nonneg_right hcard hM_nonneg
  linarith

end AdoptingTSPSolver

end Papers.arxiv_2307_07054
