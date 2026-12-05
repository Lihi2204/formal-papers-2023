module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannick Borowitz, Ernestine Großmann,
   Christian Schulz, "Engineering Fully Dynamic $\Delta$-Orientation Algorithms",
   arXiv:2301.06968, https://arxiv.org/abs/2301.06968. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2301_06968.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $K$-Flips, Brodal–Fagerberg Algorithms, and Performance Profiles

This module formalizes Algorithms 4 and 5 (Sections 3.2.5–3.2.6) and the performance-profile
methodology (Section 4) from Borowitz, Großmann, and Schulz,
*Engineering Fully Dynamic $\Delta$-Orientation Algorithms* (`arXiv:2301.06968`):

1. **Algorithm 4 (`algo:kflip`, Section 3.2.5, Berglin–Brodal 2020): $K$-Flips**:
   - `QueueState`, `QueueState.toDigraph`, `IsValidQueueOrientation`: per-vertex FIFO queue
     representation of an edge orientation (`Q_v`).
   - `kFlipOnce`, `kFlips`, `kFlipsInsert`, `kFlipsDelete`: FIFO-queue edge flipping of a
     maximum-out-degree vertex repeated `k` times per update.
   - `kFlipsInsert_correct`, `kFlipsDelete_correct`: maintain valid queue orientations with at
     most `k` edge flips per update ($O(k)$ worst-case flip count).
2. **Algorithm 5 (`algo:brodal`, Section 3.2.6, Brodal–Fagerberg 1999): Known / Adaptive
   $\tilde\alpha$**:
   - `flipAllOutEdges`, `disagreement`, `disagreement_flipAllOutEdges_le`: flipping all outgoing
     arcs of a vertex `w` with `outDegree D w ≥ α_tilde + 1` strictly decreases the disagreement
     potential $\Phi(D, D^*)$ against any $\alpha$-orientation $D^*$ by at least
     `outDegree D w - 2 * α ≥ α_tilde + 1 - 2 * α ≥ 1` whenever `2 * α ≤ α_tilde`.
   - `BfWorkInvariant`, `bfStep`, `bfStep_preserves_invariant`: exact worklist invariant
     `S = {x | α_tilde < outDegree D x}` matching Algorithm 5 lines 583–595.
   - `bfInsert_terminates_and_valid`: for any graph with arboricity `≤ α` and `2 * α ≤ α_tilde`,
     Algorithm 5 insertion terminates in finitely many vertex- and edge-flips and outputs a valid
     $\tilde\alpha$-orientation (Section 3.2.6, line 618).
   - `bfInsertList_amortized_flips_le`, `bfInsertList_amortized_O1`: across any `m`-edge
     insertion sequence into the empty graph whose final graph has arboricity `≤ α`,
     `(α_tilde + 1 - 2 * α) * totalEdgeFlips ≤ (α_tilde + 1) * m` (yielding
     `totalEdgeFlips ≤ 3 * m`, i.e., $O(1)$ amortized edge flips per insertion, for
     `3 * α ≤ α_tilde`).
   - `bfDelete_isCOrientation`, `bfRebuild_terminates_and_valid`: deletion preservation and
     adaptive rebuild with scaled parameter $\tilde\alpha' \ge 2 \alpha(G)$ (lines 599–621).
3. **Performance Profiles (Section 4 Methodology, lines 642–650)**:
   - `performanceProfile`, `performanceProfile_mem_Icc`, `performanceProfile_mono`,
     `performanceProfile_piecewise_constant`, `performanceProfile_at_one`: boundedness in
     `[0, 1]`, monotonicity for $\tau \ge 1$, piecewise constancy between consecutive instance
     ratios, and exact best-instance fraction at $\tau = 1$.
-/

public section

namespace Papers.arxiv_2301_06968

open Finset

/-! ### 1. Algorithm 4: $K$-Flips (Berglin and Brodal 2020) -/

section KFlipsAlgorithm

variable {V : Type*}

/-- FIFO-queue representation of an edge orientation used by Algorithm 4 ($K$-Flips): each
vertex `v` stores its out-neighbors in a FIFO queue `queues v` (Section 3.2.5). -/
@[ext]
structure QueueState (V : Type*) where
  /-- Out-edge FIFO queue $Q_v$ for each vertex `v`. -/
  queues : V → List V

/-- Underlying directed graph represented by a `QueueState`. -/
def QueueState.toDigraph (Q : QueueState V) : Digraph V where
  Adj u v := v ∈ Q.queues u

/-- Adjacency characterization of `QueueState.toDigraph`. -/
@[simp]
theorem QueueState.toDigraph_adj (Q : QueueState V) (u v : V) :
    Q.toDigraph.Adj u v ↔ v ∈ Q.queues u := Iff.rfl

/-- A `QueueState` validly represents an orientation of `G` when every vertex queue is
duplicate-free and the induced digraph is an orientation of `G`. -/
def IsValidQueueOrientation (Q : QueueState V) (G : SimpleGraph V) : Prop :=
  (∀ v : V, (Q.queues v).Nodup) ∧ IsOrientationOf Q.toDigraph G

/-- Characterization of `IsValidQueueOrientation`. -/
theorem isValidQueueOrientation_iff {Q : QueueState V} {G : SimpleGraph V} :
    IsValidQueueOrientation Q G ↔
      (∀ v : V, (Q.queues v).Nodup) ∧ IsOrientationOf Q.toDigraph G :=
  Iff.rfl

/-- On any duplicate-free queue state, vertex out-degree equals queue length. -/
theorem QueueState.outDegree_eq_length [Finite V] {Q : QueueState V}
    (hnd : ∀ v : V, (Q.queues v).Nodup) (v : V) :
    outDegree Q.toDigraph v = (Q.queues v).length := by
  classical
  have := Fintype.ofFinite V
  rw [outDegree_eq_card_outNeighbors]
  have hset : outNeighbors Q.toDigraph v = (Q.queues v).toFinset := by
    ext w
    simp [mem_outNeighbors, QueueState.toDigraph_adj]
  rw [hset, List.toFinset_card_of_nodup (hnd v)]

/-- Canonical maximum-out-degree vertex of a `QueueState` on a nonempty finite linearly ordered
vertex set (modeling the bucket priority queue in Section 3.2.5). -/
def QueueState.maxDegVertex [Fintype V] [LinearOrder V] [Nonempty V] (Q : QueueState V) : V :=
  let m := Finset.univ.sup (fun v : V ↦ (Q.queues v).length)
  let maxs := Finset.univ.filter (fun v : V ↦ (Q.queues v).length = m)
  have hmaxs : maxs.Nonempty := by
    obtain ⟨v, _, hv⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun v : V ↦ (Q.queues v).length)
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv.symm⟩⟩
  maxs.min' hmaxs

/-- `QueueState.maxDegVertex` attains the maximum queue length across all vertices. -/
theorem QueueState.maxDegVertex_spec [Fintype V] [LinearOrder V] [Nonempty V]
    (Q : QueueState V) (w : V) :
    (Q.queues w).length ≤ (Q.queues Q.maxDegVertex).length := by
  unfold QueueState.maxDegVertex
  dsimp only
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun v : V ↦
      (Q.queues v).length = Finset.univ.sup (fun v : V ↦ (Q.queues v).length)))
    (by
      obtain ⟨v, _, hv⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun v : V ↦ (Q.queues v).length)
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv.symm⟩⟩)
  rw [Finset.mem_filter] at hmem
  rw [hmem.2]
  exact Finset.le_sup (f := fun v : V ↦ (Q.queues v).length) (Finset.mem_univ w)

/-- Perform one FIFO flip at a maximum-out-degree vertex `u`: pop the head `(u, v)` of `Q_u`
and push `(v, u)` to the back of `Q_v` (Algorithm 4, lines 554–556). Returns `(Q', flips)`. -/
def kFlipOnce [Fintype V] [LinearOrder V] [Nonempty V] (Q : QueueState V) :
    QueueState V × ℕ :=
  let u := Q.maxDegVertex
  match Q.queues u with
  | [] => (Q, 0)
  | v :: rest =>
    ({ queues := fun w ↦
        if w = u then rest
        else if w = v then Q.queues v ++ [u]
        else Q.queues w }, 1)

/-- One FIFO flip preserves `IsValidQueueOrientation` and corresponds to `flipEdge` on the
underlying digraph. -/
theorem kFlipOnce_preserves_valid [Fintype V] [LinearOrder V] [Nonempty V]
    {Q : QueueState V} {G : SimpleGraph V} (hQ : IsValidQueueOrientation Q G) :
    IsValidQueueOrientation (kFlipOnce Q).1 G ∧ (kFlipOnce Q).2 ≤ 1 := by
  unfold kFlipOnce
  dsimp only
  set u := Q.maxDegVertex
  cases hqu : Q.queues u with
  | nil => exact ⟨hQ, Nat.zero_le 1⟩
  | cons v rest =>
    dsimp only
    have huv : Q.toDigraph.Adj u v := by simp [QueueState.toDigraph_adj, hqu]
    have hne : u ≠ v := hQ.2.ne_of_adj huv
    have hnvu : ¬ Q.toDigraph.Adj v u := hQ.2.not_adj_symm huv
    have hunot_v : u ∉ Q.queues v := hnvu
    have hnd_u : (v :: rest).Nodup := hqu ▸ hQ.1 u
    rw [List.nodup_cons] at hnd_u
    refine ⟨⟨?_, ?_⟩, le_rfl⟩
    · intro w
      by_cases hwu : w = u
      · simp [hwu, hnd_u.2]
      · by_cases hwv : w = v
        · simp only [hwv, hne.symm, ↓reduceIte]
          rw [List.nodup_append]
          exact ⟨hQ.1 v, List.nodup_singleton u, fun a ha b hb hab ↦ by
            rw [List.mem_singleton.1 hb] at hab
            exact hunot_v (hab ▸ ha)⟩
        · simp [hwu, hwv, hQ.1 w]
    · have hdig : ({ queues := fun w ↦
          if w = u then rest else if w = v then Q.queues v ++ [u] else Q.queues w } :
          QueueState V).toDigraph = flipEdge Q.toDigraph u v := by
        ext x y
        simp only [QueueState.toDigraph_adj, flipEdge_adj]
        by_cases hxu : x = u
        · subst x
          simp only [↓reduceIte, hqu, List.mem_cons, true_and, hne, false_and, or_false]
          constructor
          · intro hy
            exact ⟨Or.inr hy, fun hyeq ↦ hnd_u.1 (hyeq ▸ hy)⟩
          · rintro ⟨rfl | hy, hne_y⟩
            · exact (hne_y rfl).elim
            · exact hy
        · by_cases hxv : x = v
          · subst x
            simp only [hxu, ↓reduceIte, List.mem_append, List.mem_singleton, false_and,
              not_false_eq_true, and_true, true_and]
          · simp [hxu, hxv]
      rw [hdig]
      exact hQ.2.flipEdge huv

/-- **Procedure `K-flips` (Algorithm 4, lines 552–558)**: perform `k` FIFO flips at maximum
out-degree vertices, returning `(Q', totalFlips)`. -/
def kFlips [Fintype V] [LinearOrder V] [Nonempty V] : ℕ → QueueState V → QueueState V × ℕ
  | 0, Q => (Q, 0)
  | k + 1, Q =>
    let step := kFlipOnce Q
    let rest := kFlips k step.1
    (rest.1, step.2 + rest.2)

/-- `kFlips k` preserves `IsValidQueueOrientation` and executes at most `k` edge flips. -/
theorem kFlips_correct [Fintype V] [LinearOrder V] [Nonempty V]
    {G : SimpleGraph V} :
    ∀ (k : ℕ) (Q : QueueState V),
      IsValidQueueOrientation Q G →
      IsValidQueueOrientation (kFlips k Q).1 G ∧ (kFlips k Q).2 ≤ k
  | 0, Q, hQ => ⟨hQ, le_rfl⟩
  | k + 1, Q, hQ => by
    unfold kFlips
    dsimp only
    obtain ⟨hQ1, hflips1⟩ := kFlipOnce_preserves_valid hQ
    obtain ⟨hQ2, hflips2⟩ := kFlips_correct k (kFlipOnce Q).1 hQ1
    exact ⟨hQ2, by omega⟩

/-- **Algorithm 4 (`insertion`, lines 542–545)**: enqueue `(u, v)` into `Q_u` and run `kFlips k`. -/
def kFlipsInsert [Fintype V] [LinearOrder V] [Nonempty V] (Q : QueueState V) (u v : V) (k : ℕ) :
    QueueState V × ℕ :=
  let Q₁ : QueueState V :=
    { queues := fun w ↦ if w = u then Q.queues u ++ [v] else Q.queues w }
  kFlips k Q₁

/-- **Algorithm 4 (`deletion`, lines 546–549)**: remove `{u, v}` from the endpoint queues and run
`kFlips k`. -/
def kFlipsDelete [Fintype V] [LinearOrder V] [Nonempty V] (Q : QueueState V) (u v : V) (k : ℕ) :
    QueueState V × ℕ :=
  let Q₁ : QueueState V :=
    { queues := fun w ↦
        if w = u then (Q.queues u).erase v
        else if w = v then (Q.queues v).erase u
        else Q.queues w }
  kFlips k Q₁

/-- Algorithm 4 `insertion` maintains `IsValidQueueOrientation` on `addEdge G u v` with at most
`k` edge flips ($O(k)$ worst-case flip count). -/
theorem kFlipsInsert_correct [Fintype V] [LinearOrder V] [Nonempty V]
    {Q : QueueState V} {G : SimpleGraph V} (hQ : IsValidQueueOrientation Q G)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (k : ℕ) :
    IsValidQueueOrientation (kFlipsInsert Q u v k).1 (addEdge G u v) ∧
      (kFlipsInsert Q u v k).2 ≤ k := by
  let Q₁ : QueueState V :=
    { queues := fun w ↦ if w = u then Q.queues u ++ [v] else Q.queues w }
  have hvnot : v ∉ Q.queues u := fun h ↦ hnadj (hQ.2.adj_of_dir h)
  have hQ₁ : IsValidQueueOrientation Q₁ (addEdge G u v) := by
    refine ⟨?_, ?_⟩
    · intro w
      by_cases hwu : w = u
      · simp only [Q₁, hwu, ↓reduceIte]
        rw [List.nodup_append]
        exact ⟨hQ.1 u, List.nodup_singleton v, fun a ha b hb hab ↦ by
          rw [List.mem_singleton.1 hb] at hab
          exact hvnot (hab ▸ ha)⟩
      · simp [Q₁, hwu, hQ.1 w]
    · have hdig : Q₁.toDigraph = insertArc Q.toDigraph u v := by
        ext x y
        by_cases hxu : x = u
        · subst x
          simp [Q₁, QueueState.toDigraph_adj, insertArc_adj]
        · simp [Q₁, hxu, QueueState.toDigraph_adj, insertArc_adj]
      rw [hdig]
      exact hQ.2.insertArc hne hnadj
  exact kFlips_correct k Q₁ hQ₁

/-- Algorithm 4 `deletion` maintains `IsValidQueueOrientation` on `deleteEdge G u v` with at most
`k` edge flips ($O(k)$ worst-case flip count). -/
theorem kFlipsDelete_correct [Fintype V] [LinearOrder V] [Nonempty V]
    {Q : QueueState V} {G : SimpleGraph V} (hQ : IsValidQueueOrientation Q G)
    {u v : V} (hne : u ≠ v) (k : ℕ) :
    IsValidQueueOrientation (kFlipsDelete Q u v k).1 (deleteEdge G u v) ∧
      (kFlipsDelete Q u v k).2 ≤ k := by
  let Q₁ : QueueState V :=
    { queues := fun w ↦
        if w = u then (Q.queues u).erase v
        else if w = v then (Q.queues v).erase u
        else Q.queues w }
  have hQ₁ : IsValidQueueOrientation Q₁ (deleteEdge G u v) := by
    refine ⟨?_, ?_⟩
    · intro w
      by_cases hwu : w = u
      · simp only [Q₁, hwu, ↓reduceIte]
        exact (hQ.1 u).erase v
      · by_cases hwv : w = v
        · simp only [Q₁, hwv, hne.symm, ↓reduceIte]
          exact (hQ.1 v).erase u
        · simp [Q₁, hwu, hwv, hQ.1 w]
    · have hdig : Q₁.toDigraph = deleteUndirectedArc Q.toDigraph u v := by
        ext x y
        by_cases hxu : x = u
        · subst x
          simp only [Q₁, ↓reduceIte, QueueState.toDigraph_adj, deleteUndirectedArc_adj,
            (hQ.1 u).mem_erase_iff, true_and, hne, false_and, or_false]
          tauto
        · by_cases hxv : x = v
          · subst x
            simp only [Q₁, hxu, ↓reduceIte, QueueState.toDigraph_adj, deleteUndirectedArc_adj,
              (hQ.1 v).mem_erase_iff, false_and, true_and, false_or]
            tauto
          · simp [Q₁, hxu, hxv, QueueState.toDigraph_adj, deleteUndirectedArc_adj]
      rw [hdig]
      exact hQ.2.deleteUndirectedArc u v
  exact kFlips_correct k Q₁ hQ₁

end KFlipsAlgorithm

/-! ### 2. Algorithm 5: Brodal and Fagerberg (1999) — Termination and Amortized Flip Bounds -/

section BrodalFagerberg

variable {V : Type*}

/-- Flip **all** outgoing arcs of vertex `w` in `D` (Algorithm 5, lines 587–593): every arc
`(w, x)` is replaced by `(x, w)`, leaving `w` with out-degree `0`. -/
def flipAllOutEdges (D : Digraph V) (w : V) : Digraph V where
  Adj x y := (D.Adj x y ∧ x ≠ w) ∨ (y = w ∧ D.Adj w x)

/-- Adjacency characterization of `flipAllOutEdges`. -/
@[simp]
theorem flipAllOutEdges_adj {D : Digraph V} {w x y : V} :
    (flipAllOutEdges D w).Adj x y ↔ (D.Adj x y ∧ x ≠ w) ∨ (y = w ∧ D.Adj w x) :=
  Iff.rfl

/-- Flipping all outgoing arcs of `w` preserves `IsOrientationOf _ G`. -/
theorem IsOrientationOf.flipAllOutEdges {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (w : V) :
    IsOrientationOf (flipAllOutEdges D w) G := by
  rw [isOrientationOf_iff]
  constructor
  · rintro x y ⟨⟨hxy, hxw⟩ | ⟨h1, hwx⟩, ⟨hyx, hyw⟩ | ⟨h2, hwy⟩⟩
    · exact hD.not_adj_symm hxy hyx
    · exact hxw h2
    · exact hyw h1
    · exact hD.loopless w (h2 ▸ hwx)
  · intro x y
    rw [hD.adj_iff, flipAllOutEdges_adj, flipAllOutEdges_adj]
    constructor
    · rintro (hxy | hyx)
      · by_cases hxw : x = w
        · subst x; exact Or.inr (Or.inr ⟨rfl, hxy⟩)
        · exact Or.inl (Or.inl ⟨hxy, hxw⟩)
      · by_cases hyw : y = w
        · subst y; exact Or.inl (Or.inr ⟨rfl, hyx⟩)
        · exact Or.inr (Or.inl ⟨hyx, hyw⟩)
    · rintro ((⟨hxy, _⟩ | ⟨rfl, hwx⟩) | (⟨hyx, _⟩ | ⟨rfl, hwy⟩))
      · exact Or.inl hxy
      · exact Or.inr hwx
      · exact Or.inr hyx
      · exact Or.inl hwy

/-- After `flipAllOutEdges D w`, vertex `w` has out-degree `0` (Algorithm 5, line 593). -/
theorem outDegree_flipAllOutEdges_self [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (w : V) :
    outDegree (flipAllOutEdges D w) w = 0 := by
  classical
  have := Fintype.ofFinite V
  rw [outDegree_eq_card_outNeighbors, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_outNeighbors, flipAllOutEdges_adj] at hy
  rcases hy with ⟨_, hne⟩ | ⟨_, hww⟩
  · exact hne rfl
  · exact hD.loopless w hww

/-- After `flipAllOutEdges D w`, every former out-neighbor `x` of `w` gains `1` out-degree. -/
theorem outDegree_flipAllOutEdges_of_adj [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {w x : V} (hwx : D.Adj w x) :
    outDegree (flipAllOutEdges D w) x = outDegree D x + 1 := by
  classical
  have := Fintype.ofFinite V
  have hxw : x ≠ w := (hD.ne_of_adj hwx).symm
  have hnxw : ¬ D.Adj x w := hD.not_adj_symm hwx
  rw [outDegree_eq_card_outNeighbors, outDegree_eq_card_outNeighbors]
  have hset : outNeighbors (flipAllOutEdges D w) x = insert w (outNeighbors D x) := by
    ext y
    simp only [mem_outNeighbors, flipAllOutEdges_adj, Finset.mem_insert, hxw, ne_eq,
      not_false_eq_true, and_true, hwx, and_true]
    tauto
  rw [hset, Finset.card_insert_of_notMem (by simp [mem_outNeighbors, hnxw])]

/-- After `flipAllOutEdges D w`, any vertex `x ≠ w` with `¬ D.Adj w x` keeps its out-degree. -/
theorem outDegree_flipAllOutEdges_of_not_adj [Finite V] {D : Digraph V} {w x : V}
    (hxw : x ≠ w) (hnwx : ¬ D.Adj w x) :
    outDegree (flipAllOutEdges D w) x = outDegree D x := by
  classical
  have := Fintype.ofFinite V
  rw [outDegree_eq_card_outNeighbors, outDegree_eq_card_outNeighbors]
  congr 1
  ext y
  simp [mem_outNeighbors, flipAllOutEdges_adj, hxw, hnwx]

/-- Disagreement potential $\Phi(D, D^*)$: number of ordered arcs `(u, v)` present in `D` whose
reversal `(v, u)` is present in `D^*` (counting undirected edges oriented oppositely). -/
noncomputable def disagreement [Fintype V] (D Dstar : Digraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2 ∧ Dstar.Adj p.2 p.1)).card

/-- The empty digraph has disagreement `0` with any digraph. -/
@[simp]
theorem disagreement_bot [Fintype V] (Dstar : Digraph V) :
    disagreement (⊥ : Digraph V) Dstar = 0 := by
  classical
  simp [disagreement]

/-- Inserting one new arc `(u, v)` increases `disagreement` by at most `1`. -/
theorem disagreement_insertArc_le [Fintype V] (D Dstar : Digraph V) (u v : V) :
    disagreement (insertArc D u v) Dstar ≤ disagreement D Dstar + 1 := by
  classical
  unfold disagreement
  have hsub :
      Finset.univ.filter (fun p : V × V ↦ (insertArc D u v).Adj p.1 p.2 ∧ Dstar.Adj p.2 p.1) ⊆
      insert (u, v) (Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2 ∧ Dstar.Adj p.2 p.1)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertArc_adj] at hp
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp.1 with hD | ⟨h1, h2⟩
    · exact Or.inr ⟨hD, hp.2⟩
    · exact Or.inl (Prod.ext h1 h2)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- **Core Brodal–Fagerberg Potential Drop Lemma**: if `D` and `D*` are both orientations of `G`,
and `D*` is an $\alpha$-orientation (`∀ v, outDegree D* v ≤ α`), then flipping all outgoing arcs
of `w` satisfies:
`disagreement (flipAllOutEdges D w) D* + outDegree D w ≤ disagreement D D* + 2 * α`. -/
theorem disagreement_flipAllOutEdges_le [Fintype V] {D Dstar : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (hDstar : IsOrientationOf Dstar G) {α : ℕ}
    (hα : ∀ v : V, outDegree Dstar v ≤ α) (w : V) :
    disagreement (flipAllOutEdges D w) Dstar + outDegree D w ≤
      disagreement D Dstar + 2 * α := by
  classical
  let D' := flipAllOutEdges D w
  let S := Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2 ∧ Dstar.Adj p.2 p.1)
  let S' := Finset.univ.filter (fun p : V × V ↦ D'.Adj p.1 p.2 ∧ Dstar.Adj p.2 p.1)
  let A := (outNeighbors D w).filter (fun x ↦ Dstar.Adj x w)
  let B := (outNeighbors D w).filter (fun x ↦ Dstar.Adj w x)
  let A_pairs := A.image (fun x ↦ (w, x))
  let B_pairs := B.image (fun x ↦ (x, w))
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_filter] at hxA hxB
    exact hDstar.not_adj_symm hxA.2 hxB.2
  have hAB_union : A ∪ B = outNeighbors D w := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, mem_outNeighbors]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hwx
      rcases (hDstar.adj_iff w x).1 (hD.adj_of_dir hwx) with hstar | hstar
      · exact Or.inr ⟨hwx, hstar⟩
      · exact Or.inl ⟨hwx, hstar⟩
  have hAB_card : A.card + B.card = outDegree D w := by
    rw [outDegree_eq_card_outNeighbors, ← hAB_union, Finset.card_union_of_disjoint hAB_disj]
  have hB_le : B.card ≤ α := by
    have hB_sub : B ⊆ outNeighbors Dstar w := fun x hx ↦
      mem_outNeighbors.2 (Finset.mem_filter.1 hx).2
    calc B.card ≤ (outNeighbors Dstar w).card := Finset.card_le_card hB_sub
      _ = outDegree Dstar w := (outDegree_eq_card_outNeighbors Dstar w).symm
      _ ≤ α := hα w
  have hA_sub : A_pairs ⊆ S := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, mem_outNeighbors] at hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.1, hx.2⟩
  have hB_sub : B_pairs ⊆ S' := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, mem_outNeighbors] at hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨rfl, hx.1⟩, hx.2⟩
  have hB_disj_S : Disjoint B_pairs S := by
    rw [Finset.disjoint_left]
    intro p hpB hpS
    rcases Finset.mem_image.1 hpB with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, mem_outNeighbors] at hx
    rw [Finset.mem_filter] at hpS
    exact hD.not_adj_symm hx.1 hpS.2.1
  have hA_disj_S' : Disjoint A_pairs S' := by
    rw [Finset.disjoint_left]
    intro p hpA hpS'
    rcases Finset.mem_image.1 hpA with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hpS'
    rcases hpS'.2.1 with ⟨_, hne⟩ | ⟨_, hww⟩
    · exact hne rfl
    · exact hD.loopless w hww
  have hS'_eq : S' = (S \ A_pairs) ∪ B_pairs := by
    ext ⟨x, y⟩
    simp only [S, S', A_pairs, B_pairs, A, B, D', Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, flipAllOutEdges_adj,
      mem_outNeighbors, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxy, hxw⟩ | ⟨rfl, hwx⟩, hstar⟩
      · refine Or.inl ⟨⟨hxy, hstar⟩, ?_⟩
        rintro ⟨z, _, rfl, _⟩
        exact hxw rfl
      · exact Or.inr ⟨x, ⟨hwx, hstar⟩, rfl, rfl⟩
    · rintro (⟨⟨hxy, hstar⟩, hnotA⟩ | ⟨z, ⟨hwz, hstar⟩, rfl, rfl⟩)
      · have hxw : x ≠ w := by
          intro h
          subst h
          exact hnotA ⟨y, ⟨hxy, hstar⟩, rfl, rfl⟩
        exact ⟨Or.inl ⟨hxy, hxw⟩, hstar⟩
      · exact ⟨Or.inr ⟨rfl, hwz⟩, hstar⟩
  have hdisj_union : Disjoint (S \ A_pairs) B_pairs :=
    Disjoint.mono_left Finset.sdiff_subset hB_disj_S.symm
  have hcard_S' : S'.card = (S \ A_pairs).card + B_pairs.card := by
    rw [hS'_eq, Finset.card_union_of_disjoint hdisj_union]
  have hcard_A : A_pairs.card = A.card :=
    Finset.card_image_of_injective A (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hcard_B : B_pairs.card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hcard_sdiff : (S \ A_pairs).card + A_pairs.card = S.card :=
    Finset.card_sdiff_add_card_eq_card hA_sub
  change S'.card + outDegree D w ≤ S.card + 2 * α
  omega

/-- Worklist invariant of Algorithm 5 (`algo:brodal`, lines 583–595): `D` is an orientation of `G`
and the worklist `S` consists of precisely the vertices whose out-degree exceeds `α_tilde`. -/
def BfWorkInvariant (D : Digraph V) (G : SimpleGraph V) (α_tilde : ℕ) (S : Finset V) : Prop :=
  IsOrientationOf D G ∧ ∀ x : V, x ∈ S ↔ α_tilde < outDegree D x

/-- One while-loop iteration of Algorithm 5 (lines 586–593): pop `w` from `S`, flip all outgoing
edges of `w`, and push every former out-neighbor `x` whose new out-degree equals `α_tilde + 1`. -/
noncomputable def bfStep [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) (α_tilde : ℕ)
    (w : V) : Digraph V × Finset V × ℕ := by
  classical
  let D' := flipAllOutEdges D w
  let pushed := (outNeighbors D w).filter (fun x ↦ outDegree D' x = α_tilde + 1)
  exact (D', (S.erase w) ∪ pushed, outDegree D w)

/-- One iteration of Algorithm 5 preserves the exact worklist invariant
`S' = {x | α_tilde < outDegree D' x}`, and strictly decreases `disagreement D D*` whenever
`2 * α ≤ α_tilde` and `D*` is an $\alpha$-orientation of `G`. -/
theorem bfStep_preserves_invariant [Fintype V] [DecidableEq V] {D Dstar : Digraph V}
    {G : SimpleGraph V} {α α_tilde : ℕ} {S : Finset V} {w : V}
    (hinv : BfWorkInvariant D G α_tilde S) (hw : w ∈ S)
    (hDstar : IsOrientationOf Dstar G) (hα : ∀ v : V, outDegree Dstar v ≤ α)
    (h2α : 2 * α ≤ α_tilde) :
    let step := bfStep D S α_tilde w
    BfWorkInvariant step.1 G α_tilde step.2.1 ∧
    α_tilde + 1 ≤ step.2.2 ∧
    disagreement step.1 Dstar + (step.2.2 - 2 * α) ≤ disagreement D Dstar ∧
    disagreement step.1 Dstar < disagreement D Dstar ∧
    (α_tilde + 1 - 2 * α) * step.2.2 ≤
      (α_tilde + 1) * (disagreement D Dstar - disagreement step.1 Dstar) := by
  classical
  let D' := flipAllOutEdges D w
  have hw_deg : α_tilde < outDegree D w := (hinv.2 w).1 hw
  have hD' : IsOrientationOf D' G := hinv.1.flipAllOutEdges w
  have hinv' : BfWorkInvariant D' G α_tilde ((bfStep D S α_tilde w).2.1) := by
    refine ⟨hD', fun x ↦ ?_⟩
    simp only [bfStep, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, mem_outNeighbors]
    by_cases hxw : x = w
    · subst x
      rw [outDegree_flipAllOutEdges_self hinv.1 w]
      constructor
      · rintro (⟨hne, _⟩ | ⟨hww, _⟩)
        · exact (hne rfl).elim
        · exact (hinv.1.loopless w hww).elim
      · intro h; omega
    · by_cases hwx : D.Adj w x
      · have hdegx : outDegree D' x = outDegree D x + 1 :=
          outDegree_flipAllOutEdges_of_adj hinv.1 hwx
        rw [hinv.2 x]
        change (x ≠ w ∧ α_tilde < outDegree D x) ∨
          (D.Adj w x ∧ outDegree D' x = α_tilde + 1) ↔ α_tilde < outDegree D' x
        rw [hdegx]
        simp only [hxw, hwx, ne_eq, not_false_eq_true, true_and]
        omega
      · have hdegx : outDegree D' x = outDegree D x :=
          outDegree_flipAllOutEdges_of_not_adj hxw hwx
        rw [hinv.2 x]
        change (x ≠ w ∧ α_tilde < outDegree D x) ∨
          (D.Adj w x ∧ outDegree D' x = α_tilde + 1) ↔ α_tilde < outDegree D' x
        simp only [hxw, hwx, ne_eq, not_false_eq_true, true_and, false_and, or_false, hdegx]
  have hdrop : disagreement D' Dstar + outDegree D w ≤ disagreement D Dstar + 2 * α :=
    disagreement_flipAllOutEdges_le hinv.1 hDstar hα w
  have hdiff : disagreement D' Dstar + (outDegree D w - 2 * α) ≤ disagreement D Dstar := by
    omega
  have hlt : disagreement D' Dstar < disagreement D Dstar := by omega
  have hscale : (α_tilde + 1 - 2 * α) * outDegree D w ≤
      (α_tilde + 1) * (disagreement D Dstar - disagreement D' Dstar) := by
    have h1 : outDegree D w - 2 * α ≤ disagreement D Dstar - disagreement D' Dstar := by omega
    have h2 : (α_tilde + 1 - 2 * α) * outDegree D w ≤
        (α_tilde + 1) * (outDegree D w - 2 * α) := by
      have hge1 : 2 * α ≤ outDegree D w := by omega
      have hge2 : 2 * α ≤ α_tilde + 1 := by omega
      zify [hge1, hge2]
      nlinarith
    exact h2.trans (Nat.mul_le_mul_left _ h1)
  refine ⟨hinv', by change α_tilde + 1 ≤ outDegree D w; omega, hdiff, hlt, hscale⟩

/-- **Brodal–Fagerberg while-loop termination theorem (Algorithm 5, lines 585–594; line 618)**:
for any valid worklist state `(D, S)` on a graph `G` admitting an $\alpha$-orientation `D*` with
`2 * α ≤ α_tilde`, iterating `bfStep` terminates in finitely many vertex-flips and edge-flips
producing a valid $\tilde\alpha$-orientation `D_out` with exact potential accounting:
- `vertexFlips * (α_tilde + 1 - 2 * α) ≤ disagreement D D* - disagreement D_out D*`,
- `(α_tilde + 1 - 2 * α) * edgeFlips ≤`
  `(α_tilde + 1) * (disagreement D D* - disagreement D_out D*)`. -/
theorem bfWorklist_terminates [Fintype V] {G : SimpleGraph V}
    {Dstar : Digraph V} (hDstar : IsOrientationOf Dstar G) {α α_tilde : ℕ}
    (hα : ∀ v : V, outDegree Dstar v ≤ α) (h2α : 2 * α ≤ α_tilde) :
    ∀ (k : ℕ) (D : Digraph V) (S : Finset V),
      disagreement D Dstar = k →
      BfWorkInvariant D G α_tilde S →
      ∃ (D_out : Digraph V) (vertexFlips edgeFlips : ℕ),
        IsCOrientation D_out G α_tilde ∧
        disagreement D_out Dstar ≤ disagreement D Dstar ∧
        vertexFlips * (α_tilde + 1 - 2 * α) ≤ disagreement D Dstar - disagreement D_out Dstar ∧
        (α_tilde + 1 - 2 * α) * edgeFlips ≤
          (α_tilde + 1) * (disagreement D Dstar - disagreement D_out Dstar) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro D S hk hinv
    rcases S.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · refine ⟨D, 0, 0, IsCOrientation.of_maxOutDegree_le hinv.1 ?_, le_rfl, by simp, by simp⟩
      rw [maxOutDegree_le_iff]
      intro x
      by_contra hgt
      push Not at hgt
      exact Finset.notMem_empty x ((hinv.2 x).2 hgt)
    · set step := bfStep D S α_tilde w
      have hstep := bfStep_preserves_invariant hinv hw hDstar hα h2α
      change BfWorkInvariant step.1 G α_tilde step.2.1 ∧
        α_tilde + 1 ≤ step.2.2 ∧
        disagreement step.1 Dstar + (step.2.2 - 2 * α) ≤ disagreement D Dstar ∧
        disagreement step.1 Dstar < disagreement D Dstar ∧
        (α_tilde + 1 - 2 * α) * step.2.2 ≤
          (α_tilde + 1) * (disagreement D Dstar - disagreement step.1 Dstar) at hstep
      rcases hstep with ⟨hinv', hdeg_ge, hdrop, hlt, hscale⟩
      obtain ⟨D_out, vf, ef, hcout, hdis_le, hvf, hef⟩ :=
        ih (disagreement step.1 Dstar) (hk ▸ hlt) step.1 step.2.1 rfl hinv'
      refine ⟨D_out, vf + 1, ef + step.2.2, hcout, hdis_le.trans hlt.le, ?_, ?_⟩
      · have h1 : α_tilde + 1 - 2 * α ≤ disagreement D Dstar - disagreement step.1 Dstar := by
          omega
        have hmul : (vf + 1) * (α_tilde + 1 - 2 * α) =
            vf * (α_tilde + 1 - 2 * α) + (α_tilde + 1 - 2 * α) := by ring
        omega
      · have hmul1 : (α_tilde + 1 - 2 * α) * (ef + step.2.2) =
            (α_tilde + 1 - 2 * α) * ef + (α_tilde + 1 - 2 * α) * step.2.2 := by ring
        have hmul2 : (α_tilde + 1) * (disagreement D Dstar - disagreement D_out Dstar) =
            (α_tilde + 1) * (disagreement step.1 Dstar - disagreement D_out Dstar) +
            (α_tilde + 1) * (disagreement D Dstar - disagreement step.1 Dstar) := by
          have hsub : disagreement D Dstar - disagreement D_out Dstar =
              (disagreement step.1 Dstar - disagreement D_out Dstar) +
              (disagreement D Dstar - disagreement step.1 Dstar) := by omega
          rw [hsub, Nat.mul_add]
        omega

/-- **Brodal–Fagerberg Insertion Theorem (Algorithm 5, Section 3.2.6, line 618)**:
starting from any $\tilde\alpha$-orientation `D` of `G`, if `addEdge G u v` has arboricity at
most `α` and `2 * α ≤ α_tilde`, then inserting `{u, v}` via Algorithm 5 terminates in finitely
many flips and yields a valid $\tilde\alpha$-orientation of `addEdge G u v`. -/
theorem bfInsert_terminates_and_valid [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} {α α_tilde : ℕ} (hD : IsCOrientation D G α_tilde)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (harb : arboricity (addEdge G u v) ≤ α) (h2α : 2 * α ≤ α_tilde) :
    ∃ (D_out : Digraph V) (vertexFlips edgeFlips : ℕ),
      IsCOrientation D_out (addEdge G u v) α_tilde ∧
      vertexFlips ≤ (addEdge G u v).edgeSet.ncard ∧
      (α_tilde + 1 - 2 * α) * edgeFlips ≤ (α_tilde + 1) * (addEdge G u v).edgeSet.ncard := by
  classical
  obtain ⟨Dstar, hDstar⟩ := exists_cOrientation_of_isForestPartition (arboricity_le_iff.1 harb)
  let D₁ := insertArc D u v
  have hD₁ : IsOrientationOf D₁ (addEdge G u v) := hD.isOrientationOf.insertArc hne hnadj
  have hnuv : ¬ D.Adj u v := fun h ↦ hnadj (hD.isOrientationOf.adj_of_dir h)
  let S₀ : Finset V := if outDegree D₁ u = α_tilde + 1 then {u} else ∅
  have hinv₀ : BfWorkInvariant D₁ (addEdge G u v) α_tilde S₀ := by
    refine ⟨hD₁, fun x ↦ ?_⟩
    dsimp only [S₀]
    by_cases hxu : x = u
    · subst x
      have hdu : outDegree D₁ u = outDegree D u + 1 := outDegree_insertArc_self hnuv
      have hdu_le : outDegree D u ≤ α_tilde := (isCOrientation_iff.1 hD).2 u
      split_ifs with heq
      · simp only [Finset.mem_singleton, true_iff]; omega
      · simp only [Finset.notMem_empty, false_iff]; omega
    · have hdx : outDegree D₁ x = outDegree D x := outDegree_insertArc_of_ne hxu
      have hdx_le : outDegree D x ≤ α_tilde := (isCOrientation_iff.1 hD).2 x
      split_ifs
      · simp only [Finset.mem_singleton, hxu, false_iff]; omega
      · simp only [Finset.notMem_empty, false_iff]; omega
  obtain ⟨D_out, vf, ef, hcout, _, hvf, hef⟩ :=
    bfWorklist_terminates hDstar.isOrientationOf (isCOrientation_iff.1 hDstar).2 h2α
      (disagreement D₁ Dstar) D₁ S₀ rfl hinv₀
  have hncard_eq : (addEdge G u v).edgeSet.ncard = (addEdge G u v).edgeFinset.card := by
    rw [← (addEdge G u v).coe_edgeFinset, Set.ncard_coe_finset]
  have hdis_le_edges : disagreement D₁ Dstar ≤ (addEdge G u v).edgeSet.ncard := by
    rw [hncard_eq, ← hD₁.sum_outDegree_eq_card_edgeFinset]
    unfold disagreement
    have hcard_sum :
        (Finset.univ.filter (fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ Dstar.Adj p.2 p.1)).card ≤
          (Finset.univ.filter (fun p : V × V ↦ D₁.Adj p.1 p.2)).card :=
      Finset.card_le_card (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1)
    have htot :
        (Finset.univ.filter (fun p : V × V ↦ D₁.Adj p.1 p.2)).card = ∑ x : V, outDegree D₁ x := by
      have hbij :
          (Finset.univ.filter (fun p : V × V ↦ D₁.Adj p.1 p.2)).card =
            (Finset.univ.sigma (fun x : V ↦ outNeighbors D₁ x)).card := by
        refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
          (fun p hp ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_outNeighbors.2 hp⟩)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
          (fun s hs ↦ ⟨(s.1, s.2), by
            rw [Finset.mem_sigma] at hs
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_outNeighbors.1 hs.2⟩, rfl⟩)
      rw [hbij, Finset.card_sigma]
      exact Finset.sum_congr rfl fun x _ ↦ (outDegree_eq_card_outNeighbors D₁ x).symm
    omega
  refine ⟨D_out, vf, ef, hcout, ?_, ?_⟩
  · have hpos : 1 ≤ α_tilde + 1 - 2 * α := by omega
    have hv1 : vf ≤ vf * (α_tilde + 1 - 2 * α) := Nat.le_mul_of_pos_right vf hpos
    omega
  · have h1 : disagreement D₁ Dstar - disagreement D_out Dstar ≤
        (addEdge G u v).edgeSet.ncard := by omega
    exact hef.trans (Nat.mul_le_mul_left _ h1)

/-- Build the graph formed by inserting a list of edges into `G₀`. -/
def graphOfEdgeList (G₀ : SimpleGraph V) : List (V × V) → SimpleGraph V
  | [] => G₀
  | e :: rest => graphOfEdgeList (addEdge G₀ e.1 e.2) rest

/-- Base equation for `graphOfEdgeList`. -/
@[simp]
theorem graphOfEdgeList_nil (G₀ : SimpleGraph V) : graphOfEdgeList G₀ [] = G₀ := by
  rfl

/-- Cons equation for `graphOfEdgeList`. -/
@[simp]
theorem graphOfEdgeList_cons (G₀ : SimpleGraph V) (e : V × V) (rest : List (V × V)) :
    graphOfEdgeList G₀ (e :: rest) = graphOfEdgeList (addEdge G₀ e.1 e.2) rest := by
  rfl

/-- Predicate stating that `es` is a valid insertion sequence starting from `G₀` (each edge is a
non-edge with distinct endpoints when inserted). -/
def IsValidInsertionList (G₀ : SimpleGraph V) : List (V × V) → Prop
  | [] => True
  | e :: rest =>
      e.1 ≠ e.2 ∧ ¬ G₀.Adj e.1 e.2 ∧ IsValidInsertionList (addEdge G₀ e.1 e.2) rest

/-- Base equation for `IsValidInsertionList`. -/
@[simp]
theorem isValidInsertionList_nil (G₀ : SimpleGraph V) : IsValidInsertionList G₀ [] := by
  trivial

/-- Cons characterization for `IsValidInsertionList`. -/
theorem isValidInsertionList_cons {G₀ : SimpleGraph V} {e : V × V} {rest : List (V × V)} :
    IsValidInsertionList G₀ (e :: rest) ↔
      e.1 ≠ e.2 ∧ ¬ G₀.Adj e.1 e.2 ∧ IsValidInsertionList (addEdge G₀ e.1 e.2) rest := by
  rfl

/-- Helper: inserting a list of `m` valid edges from an initial graph `G₀` whose final graph
admits an $\alpha$-orientation `Dstar_final` with `2 * α ≤ α_tilde` maintains an
$\tilde\alpha$-orientation at every step with amortized edge-flip accounting against the
restriction of `Dstar_final`. -/
private theorem bfInsertList_amortized_aux [Fintype V]
    {α α_tilde : ℕ} (h2α : 2 * α ≤ α_tilde) :
    ∀ (es : List (V × V)) (G₀ : SimpleGraph V) (D₀ Dstar_final : Digraph V),
      IsValidInsertionList G₀ es →
      IsCOrientation D₀ G₀ α_tilde →
      IsCOrientation Dstar_final (graphOfEdgeList G₀ es) α →
      ∃ (D_final : Digraph V) (totalEdgeFlips : ℕ),
        IsCOrientation D_final (graphOfEdgeList G₀ es) α_tilde ∧
        (α_tilde + 1 - 2 * α) * totalEdgeFlips ≤
          (α_tilde + 1) * (disagreement D₀ Dstar_final + es.length)
  | [], G₀, D₀, _, _, hD₀, _ => ⟨D₀, 0, hD₀, by simp⟩
  | e :: rest, G₀, D₀, Dstar_final, ⟨hne, hnadj, hrest⟩, hD₀, hDstar => by
    classical
    let G₁ := addEdge G₀ e.1 e.2
    have hG₁_le : G₁ ≤ graphOfEdgeList G₁ rest := by
      clear * -
      suffices ∀ (l : List (V × V)) (H : SimpleGraph V), H ≤ graphOfEdgeList H l from this rest G₁
      intro l
      induction l with
      | nil => intro H; exact le_rfl
      | cons a t ih =>
        intro H
        exact le_trans (fun _ _ h ↦ addEdge_adj.2 (Or.inl h)) (ih (addEdge H a.1 a.2))
    let Dstar₁ : Digraph V := ⟨fun x y ↦ Dstar_final.Adj x y ∧ G₁.Adj x y⟩
    have hDstar₁_ori : IsOrientationOf Dstar₁ G₁ := by
      rw [isOrientationOf_iff]
      refine ⟨fun x y ⟨h1, h2⟩ ↦ hDstar.isOrientationOf.not_adj_symm h1.1 h2.1, fun x y ↦ ?_⟩
      constructor
      · intro hxy
        rcases (hDstar.isOrientationOf.adj_iff x y).1 (hG₁_le hxy) with h | h
        · exact Or.inl ⟨h, hxy⟩
        · exact Or.inr ⟨h, hxy.symm⟩
      · rintro (⟨_, hxy⟩ | ⟨_, hyx⟩)
        · exact hxy
        · exact hyx.symm
    have hDstar₁_α : ∀ v : V, outDegree Dstar₁ v ≤ α := fun v ↦
      (outDegree_mono (D₁ := Dstar₁) (D₂ := Dstar_final) (fun _ _ h ↦ h.1) v).trans
        ((isCOrientation_iff.1 hDstar).2 v)
    let D₁ := insertArc D₀ e.1 e.2
    have hD₁ : IsOrientationOf D₁ G₁ := hD₀.isOrientationOf.insertArc hne hnadj
    have hnuv : ¬ D₀.Adj e.1 e.2 := fun h ↦ hnadj (hD₀.isOrientationOf.adj_of_dir h)
    let S₀ : Finset V := if outDegree D₁ e.1 = α_tilde + 1 then {e.1} else ∅
    have hinv₀ : BfWorkInvariant D₁ G₁ α_tilde S₀ := by
      refine ⟨hD₁, fun x ↦ ?_⟩
      dsimp only [S₀]
      by_cases hxu : x = e.1
      · subst x
        have hdu : outDegree D₁ e.1 = outDegree D₀ e.1 + 1 := outDegree_insertArc_self hnuv
        have hdu_le : outDegree D₀ e.1 ≤ α_tilde := (isCOrientation_iff.1 hD₀).2 e.1
        split_ifs with heq
        · simp only [Finset.mem_singleton, true_iff]; omega
        · simp only [Finset.notMem_empty, false_iff]; omega
      · have hdx : outDegree D₁ x = outDegree D₀ x := outDegree_insertArc_of_ne hxu
        have hdx_le : outDegree D₀ x ≤ α_tilde := (isCOrientation_iff.1 hD₀).2 x
        split_ifs
        · simp only [Finset.mem_singleton, hxu, false_iff]; omega
        · simp only [Finset.notMem_empty, false_iff]; omega
    obtain ⟨D_mid, _, ef₁, hDmid, hdis_mid_le, _, hef₁⟩ :=
      bfWorklist_terminates hDstar₁_ori hDstar₁_α h2α (disagreement D₁ Dstar₁) D₁ S₀ rfl hinv₀
    have hdis_eq_mid : disagreement D_mid Dstar₁ = disagreement D_mid Dstar_final := by
      unfold disagreement
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dstar₁]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, (hDmid.isOrientationOf.adj_of_dir h1).symm⟩
    have hdis_eq_D₁ : disagreement D₁ Dstar₁ = disagreement D₁ Dstar_final := by
      unfold disagreement
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dstar₁]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, (hD₁.adj_of_dir h1).symm⟩
    have hdis_inc : disagreement D₁ Dstar_final ≤ disagreement D₀ Dstar_final + 1 :=
      disagreement_insertArc_le D₀ Dstar_final e.1 e.2
    obtain ⟨D_final, ef_rest, hDfinal, hef_rest⟩ :=
      bfInsertList_amortized_aux h2α rest G₁ D_mid Dstar_final hrest hDmid hDstar
    refine ⟨D_final, ef₁ + ef_rest, hDfinal, ?_⟩
    rw [hdis_eq_D₁, hdis_eq_mid] at hef₁ hdis_mid_le
    simp only [List.length_cons]
    have hmul : (α_tilde + 1 - 2 * α) * (ef₁ + ef_rest) =
        (α_tilde + 1 - 2 * α) * ef₁ + (α_tilde + 1 - 2 * α) * ef_rest := by ring
    have hrhs : (α_tilde + 1) * (disagreement D₁ Dstar_final - disagreement D_mid Dstar_final) +
        (α_tilde + 1) * (disagreement D_mid Dstar_final + rest.length) =
        (α_tilde + 1) * (disagreement D₁ Dstar_final + rest.length) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hle_tot : (α_tilde + 1) * (disagreement D₁ Dstar_final + rest.length) ≤
        (α_tilde + 1) * (disagreement D₀ Dstar_final + (rest.length + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Brodal–Fagerberg Amortized Edge-Flip Bound (Section 3.2.6, lines 618–619)**:
inserting `m` edges starting from the empty graph via Algorithm 5, where the resulting graph
`G_final` has arboricity at most `α` and `2 * α ≤ α_tilde`, yields a valid
$\tilde\alpha$-orientation with total edge flips satisfying
`(α_tilde + 1 - 2 * α) * totalEdgeFlips ≤ (α_tilde + 1) * m`. -/
theorem bfInsertList_amortized_flips_le [Fintype V]
    {es : List (V × V)} {α α_tilde : ℕ}
    (hes : IsValidInsertionList (⊥ : SimpleGraph V) es)
    (harb : arboricity (graphOfEdgeList (⊥ : SimpleGraph V) es) ≤ α)
    (h2α : 2 * α ≤ α_tilde) :
    ∃ (D_final : Digraph V) (totalEdgeFlips : ℕ),
      IsCOrientation D_final (graphOfEdgeList (⊥ : SimpleGraph V) es) α_tilde ∧
      (α_tilde + 1 - 2 * α) * totalEdgeFlips ≤ (α_tilde + 1) * es.length := by
  obtain ⟨Dstar, hDstar⟩ := exists_cOrientation_of_isForestPartition (arboricity_le_iff.1 harb)
  have hbot : IsCOrientation (⊥ : Digraph V) (⊥ : SimpleGraph V) α_tilde :=
    IsCOrientation.of_maxOutDegree_le isOrientationOf_bot (by simp)
  obtain ⟨D_final, tf, hDfinal, hbd⟩ :=
    bfInsertList_amortized_aux h2α es ⊥ ⊥ Dstar hes hbot hDstar
  rw [disagreement_bot, zero_add] at hbd
  exact ⟨D_final, tf, hDfinal, hbd⟩

/-- **Amortized $O(1)$ edge flips per insertion (Section 3.2.6, line 619)**:
when `3 * α ≤ α_tilde`, total edge flips across `m` insertions are at most `3 * m`. -/
theorem bfInsertList_amortized_O1 [Fintype V]
    {es : List (V × V)} {α α_tilde : ℕ}
    (hes : IsValidInsertionList (⊥ : SimpleGraph V) es)
    (harb : arboricity (graphOfEdgeList (⊥ : SimpleGraph V) es) ≤ α)
    (h3α : 3 * α ≤ α_tilde) :
    ∃ (D_final : Digraph V) (totalEdgeFlips : ℕ),
      IsCOrientation D_final (graphOfEdgeList (⊥ : SimpleGraph V) es) α_tilde ∧
      totalEdgeFlips ≤ 3 * es.length := by
  obtain ⟨D_final, tf, hDfinal, hbd⟩ :=
    bfInsertList_amortized_flips_le (α := α) (α_tilde := α_tilde) hes harb (by omega)
  refine ⟨D_final, tf, hDfinal, ?_⟩
  have h1 : α_tilde + 1 ≤ 3 * (α_tilde + 1 - 2 * α) := by omega
  have h2 : (α_tilde + 1 - 2 * α) * tf ≤ (α_tilde + 1 - 2 * α) * (3 * es.length) := by
    calc (α_tilde + 1 - 2 * α) * tf
        ≤ (α_tilde + 1) * es.length := hbd
      _ ≤ 3 * (α_tilde + 1 - 2 * α) * es.length := Nat.mul_le_mul_right _ h1
      _ = (α_tilde + 1 - 2 * α) * (3 * es.length) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- **Algorithm 5 (`deletion`, lines 599–602)**: deleting `{u, v}` preserves an
$\tilde\alpha$-orientation. -/
theorem bfDelete_isCOrientation [Fintype V] {D : Digraph V} {G : SimpleGraph V} {α_tilde : ℕ}
    (hD : IsCOrientation D G α_tilde) (u v : V) :
    IsCOrientation (deleteUndirectedArc D u v) (deleteEdge G u v) α_tilde :=
  IsCOrientation.of_maxOutDegree_le (hD.isOrientationOf.deleteUndirectedArc u v)
    ((maxOutDegree_deleteUndirectedArc_le D u v).trans hD.maxOutDegree_le)

/-- **Algorithm 5 (`Rebuild`, lines 605–609, 621)**: rebuilding from the empty orientation by
re-inserting a valid edge list of `G` with updated parameter `α_tilde' ≥ 2 * arboricity G`
terminates and outputs a valid `α_tilde'`-orientation of `G`. -/
theorem bfRebuild_terminates_and_valid [Fintype V] {G : SimpleGraph V}
    {es : List (V × V)} (hes : IsValidInsertionList (⊥ : SimpleGraph V) es)
    (hG : graphOfEdgeList (⊥ : SimpleGraph V) es = G) {α_tilde' : ℕ}
    (h2α : 2 * arboricity G ≤ α_tilde') :
    ∃ (D_rebuilt : Digraph V) (totalEdgeFlips : ℕ),
      IsCOrientation D_rebuilt G α_tilde' ∧
      (α_tilde' + 1 - 2 * arboricity G) * totalEdgeFlips ≤ (α_tilde' + 1) * es.length := by
  subst hG
  exact bfInsertList_amortized_flips_le hes le_rfl h2α

end BrodalFagerberg

/-! ### 3. Performance Profiles (Section 4 Methodology, Lines 642–650) -/

section PerformanceProfiles

variable {ι : Type*}

/-- Performance profile function (Dolan–Moré 2002; Section 4, lines 644–650): fraction of
benchmark instances `i ∈ I` on which `score i ≤ τ * best i`. -/
noncomputable def performanceProfile (I : Finset ι) (score best : ι → ℝ) (τ : ℝ) : ℝ := by
  classical
  exact ((I.filter (fun i ↦ score i ≤ τ * best i)).card : ℝ) / (I.card : ℝ)

/-- Every performance profile value lies in `[0, 1]`. -/
theorem performanceProfile_mem_Icc (I : Finset ι) (score best : ι → ℝ) (τ : ℝ) :
    0 ≤ performanceProfile I score best τ ∧ performanceProfile I score best τ ≤ 1 := by
  classical
  unfold performanceProfile
  constructor
  · positivity
  · rcases I.eq_empty_or_nonempty with rfl | hI
    · simp
    · rw [div_le_one (Nat.cast_pos.2 hI.card_pos)]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ I)

/-- **Monotonicity of performance profiles (Section 4, line 649)**: whenever `0 ≤ best i` on `I`,
`τ ↦ performanceProfile I score best τ` is non-decreasing. -/
theorem performanceProfile_mono {I : Finset ι} {score best : ι → ℝ}
    (hbest : ∀ i ∈ I, 0 ≤ best i) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    performanceProfile I score best τ₁ ≤ performanceProfile I score best τ₂ := by
  classical
  unfold performanceProfile
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : I.filter (fun i ↦ score i ≤ τ₁ * best i) ⊆
      I.filter (fun i ↦ score i ≤ τ₂ * best i) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, hi.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hτ (hbest i hi.1)
  exact_mod_cast Finset.card_le_card hsub

/-- **Piecewise constancy of performance profiles (Section 4, line 649)**: on any interval
`[τ₁, τ₂]` containing no instance ratio `score i / best i` in `(τ₁, τ₂]` (for `best i > 0`),
the performance profile is constant. -/
theorem performanceProfile_piecewise_constant {I : Finset ι} {score best : ι → ℝ}
    (hbest : ∀ i ∈ I, 0 < best i) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hno_jump : ∀ i ∈ I, ¬ (τ₁ < score i / best i ∧ score i / best i ≤ τ₂)) :
    performanceProfile I score best τ₁ = performanceProfile I score best τ₂ := by
  classical
  unfold performanceProfile
  congr 3
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hle⟩
    exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_right hτ (hbest i hi).le)⟩
  · rintro ⟨hi, hle⟩
    refine ⟨hi, ?_⟩
    have hb : 0 < best i := hbest i hi
    have hdiv : score i / best i ≤ τ₂ := (div_le_iff₀ hb).2 hle
    have hnotlt : ¬ τ₁ < score i / best i := fun hlt ↦ hno_jump i hi ⟨hlt, hdiv⟩
    exact (div_le_iff₀ hb).1 (not_lt.1 hnotlt)

/-- **Value at $\tau = 1$ (Section 4, line 650)**: evaluating the performance profile at
$\tau = 1$ gives the exact fraction of instances where `score i ≤ best i`. -/
theorem performanceProfile_at_one (I : Finset ι) (score best : ι → ℝ) :
    performanceProfile I score best 1 =
      (((I.filter (fun i ↦ score i ≤ best i)).card : ℝ) / (I.card : ℝ)) := by
  classical
  unfold performanceProfile
  simp only [one_mul]

end PerformanceProfiles

end Papers.arxiv_2301_06968
