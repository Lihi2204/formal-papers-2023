module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dani Dorfman, Haim Kaplan, Robert E.
   Tarjan, Uri Zwick, "Optimal energetic paths for electric cars", arXiv:2305.19015,
   https://arxiv.org/abs/2305.19015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_19015.Verification
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Energetic Bellman–Ford Algorithm (`e-BF`, Section 3)

This file formalizes the queue-based energetic Bellman–Ford algorithm `e-BF` from
Section 3 and Figure 2 (left) of *Optimal energetic paths for electric cars*
(`arXiv:2305.19015`, `main.tex:252-356`), together with its full correctness, predecessor-tree
construction, termination, and `O(mn)` running-time analysis (**Theorem 3.1**).

The FIFO queue `Q` is represented as the concatenation `curr ++ next`, where `curr` holds
the vertices remaining in the current pass and `next` holds the vertices enqueued during the
current pass (forming the next pass, matching the proof of Theorem 3.1 at `main.tex:276`).
-/

public section

namespace Papers.arxiv_2305_19015

universe u

open WeightedDigraph

/-! ### Adjacency-list representation and `e-BF` algorithm -/

/-- A duplicate-free outgoing adjacency-list representation `adj : V → List V` of a
weighted directed graph `G`. -/
structure OutAdjList {V : Type u} (G : WeightedDigraph V) where
  /-- List of outgoing neighbors of each vertex. -/
  neighbors : V → List V
  /-- Membership matches adjacency in `G`. -/
  mem_iff : ∀ u v : V, v ∈ neighbors u ↔ G.Adj u v
  /-- Each outgoing adjacency list has no duplicates. -/
  nodup : ∀ u : V, (neighbors u).Nodup

attribute [nolint defsWithUnderscore] OutAdjList.neighbors

/-- Canonical outgoing adjacency lists of a finite weighted digraph, built via
`Finset.toList`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalOutAdj {V : Type u} [Fintype V] (G : WeightedDigraph V)
    [DecidableRel G.Adj] : OutAdjList G where
  neighbors u := (Finset.univ.filter fun v ↦ G.Adj u v).toList
  mem_iff u v := by simp
  nodup u := Finset.nodup_toList _

/-- The sum of lengths of all outgoing adjacency lists equals `m = |A|`. -/
theorem OutAdjList.sum_length_eq_arcCount {V : Type u} [Fintype V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] (A : OutAdjList G) :
    ∑ u : V, (A.neighbors u).length = G.arcCount := by
  have hcard : ∀ u : V, (A.neighbors u).length = (Finset.univ.filter fun v ↦ G.Adj u v).card := by
    classical
    intro u
    rw [← List.toFinset_card_of_nodup (A.nodup u)]
    congr 1
    ext v
    simp [A.mem_iff]
  simp_rw [hcard]
  exact G.arcCount_eq_sum_outDegree.symm

/-- Execution state of the queue-based energetic Bellman–Ford algorithm `e-BF`
(`main.tex:261-265, 290-316`), partitioning the FIFO queue `Q = curr ++ next` into the
current pass `curr` and the next pass `next` (`main.tex:276`). -/
structure EBFState (V : Type u) where
  /-- Tentative energetic costs `d(v)`. -/
  dist : V → WithTop ℝ
  /-- Predecessor pointers `π(v)`. -/
  pred : V → Option V
  /-- Vertices still to be scanned in the current pass. -/
  curr : List V
  /-- Vertices enqueued during the current pass (to be scanned in the next pass). -/
  next : List V
  /-- Number of completed passes. -/
  passes : ℕ
  /-- Total number of `delete-first` vertex scans performed. -/
  vertexScans : ℕ
  /-- Total number of outgoing arcs inspected. -/
  arcScans : ℕ
  /-- Total number of successful relaxations performed. -/
  relaxations : ℕ

attribute [nolint defsWithUnderscore] EBFState.dist EBFState.pred EBFState.curr
  EBFState.next EBFState.passes EBFState.vertexScans EBFState.arcScans EBFState.relaxations

/-- The full FIFO queue `Q = curr ++ next` of an `e-BF` state. -/
@[nolint defsWithUnderscore]
def EBFState.queue {V : Type u} (st : EBFState V) : List V :=
  st.curr ++ st.next

/-- Initial state of `e-BF` from source `s`: `d(s) = 0`, `d(v) = ∞` (`v ≠ s`),
`π(v) = none`, and `Q = [s]` (`main.tex:293-301`). -/
@[nolint defsWithUnderscore]
def eBFInit {V : Type u} [DecidableEq V] (s : V) : EBFState V where
  dist := Function.update (fun _ ↦ ⊤) s (0 : ℝ)
  pred := fun _ ↦ none
  curr := [s]
  next := []
  passes := 0
  vertexScans := 0
  arcScans := 0
  relaxations := 0

/-- Relax one outgoing arc `uv` during the scan of `u` (`main.tex:306-310`). -/
@[nolint defsWithUnderscore]
noncomputable def eBFRelaxArc {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u v : V) (st : EBFState V) : EBFState V :=
  let cand := eAdd B (st.dist u) (WithTop.some (G.cost u v))
  if cand < st.dist v then
    { dist := Function.update st.dist v cand
      pred := Function.update st.pred v (some u)
      curr := st.curr
      next := if v ∈ st.curr ∨ v ∈ st.next then st.next else st.next ++ [v]
      passes := st.passes
      vertexScans := st.vertexScans
      arcScans := st.arcScans + 1
      relaxations := st.relaxations + 1 }
  else
    { st with arcScans := st.arcScans + 1 }

/-- Scan the outgoing adjacency list `nbrs` of vertex `u` (`main.tex:305-311`). -/
@[nolint defsWithUnderscore]
noncomputable def eBFScanList {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u : V) (nbrs : List V) (st : EBFState V) : EBFState V :=
  nbrs.foldl (fun acc v ↦ eBFRelaxArc G B u v acc) st

/-- Pop the front vertex `u` from `curr` and scan all its outgoing arcs (`main.tex:304-311`). -/
@[nolint defsWithUnderscore]
noncomputable def eBFScanStep {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    (B : ℝ) (A : OutAdjList G) (st : EBFState V) : EBFState V :=
  match st.curr with
  | [] => st
  | u :: rest =>
    eBFScanList G B u (A.neighbors u)
      { st with curr := rest, vertexScans := st.vertexScans + 1 }

/-- Drain all vertices in `curr` during one pass over the FIFO queue. -/
@[nolint defsWithUnderscore]
noncomputable def eBFDrainCurr {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    (B : ℝ) (A : OutAdjList G) : ℕ → EBFState V → EBFState V
  | 0, st => st
  | k + 1, st => eBFDrainCurr B A k (eBFScanStep B A st)

/-- Execute one pass of `e-BF` (`main.tex:276`): if `curr` is empty, the queue is empty
and the algorithm has terminated; otherwise scan every vertex in `curr`, promote `next`
to `curr`, and increment `passes`. -/
@[nolint defsWithUnderscore]
noncomputable def eBFPass {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    (B : ℝ) (A : OutAdjList G) (st : EBFState V) : EBFState V :=
  if st.curr = [] then st
  else
    let st' := eBFDrainCurr B A st.curr.length st
    { st' with curr := st'.next, next := [], passes := st'.passes + 1 }

/-- Run `k` passes of `e-BF` from source `s`. -/
@[nolint defsWithUnderscore]
noncomputable def eBFRun {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    (B : ℝ) (A : OutAdjList G) (s : V) (k : ℕ) : EBFState V :=
  (eBFPass B A)^[k] (eBFInit s)

/-- The complete `e-BF` algorithm on a finite graph: run `n = |V|` passes from source `s`
(proven below to terminate with empty queue `Q = []` whenever `G` has no traversable
negative cycles). -/
@[nolint defsWithUnderscore]
noncomputable def eBF {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    (B : ℝ) (A : OutAdjList G) (s : V) : EBFState V :=
  eBFRun B A s (Fintype.card V)

/-- Total operation count of `e-BF` (initialization of `n` vertices + vertex scans +
arc inspections). -/
@[nolint defsWithUnderscore]
def eBFTotalOps {V : Type u} [Fintype V] (st : EBFState V) : ℕ :=
  Fintype.card V + st.vertexScans + st.arcScans

/-! ### Step-level invariants -/

/-- Exact-path soundness: every finite tentative cost `d(v)` equals `d_B(P)` for some
`s`-`v` walk `P` (`main.tex:261`). -/
@[nolint defsWithUnderscore]
def EBFSound {V : Type u} (G : WeightedDigraph V) (B : ℝ) (s : V) (d : V → WithTop ℝ) : Prop :=
  ∀ v : V, d v < ⊤ → ∃ p : G.Walk s v, pathEnergeticCost G B p = d v

/-- Queue invariant between vertex scans: every relaxable arc `uv ∈ A` has its tail `u`
currently present in `Q = curr ++ next`. -/
@[nolint defsWithUnderscore]
def EBFQueueInv {V : Type u} (G : WeightedDigraph V) (B : ℝ) (st : EBFState V) : Prop :=
  ∀ u v : V, G.Adj u v → eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v →
    u ∈ st.curr ∨ u ∈ st.next

/-- Intermediate scan invariant while scanning the suffix `rem` of `u`'s outgoing arcs. -/
private def EBFScanInv {V : Type u} (G : WeightedDigraph V) (B : ℝ) (u : V) (rem : List V)
    (st : EBFState V) : Prop :=
  ∀ w x : V, G.Adj w x → eAdd B (st.dist w) (WithTop.some (G.cost w x)) < st.dist x →
    w ∈ st.curr ∨ w ∈ st.next ∨ (w = u ∧ x ∈ rem)

private theorem eBFRelaxArc_dist_le {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u v : V) (st : EBFState V) (w : V) :
    (eBFRelaxArc G B u v st).dist w ≤ st.dist w := by
  unfold eBFRelaxArc
  dsimp only
  by_cases h : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v
  · simp only [h, ↓reduceIte]
    by_cases hw : w = v
    · subst hw; simp [h.le]
    · simp [hw]
  · simp only [h, ↓reduceIte, le_refl]

private theorem eBFRelaxArc_curr {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u v : V) (st : EBFState V) :
    (eBFRelaxArc G B u v st).curr = st.curr := by
  unfold eBFRelaxArc
  dsimp only
  by_cases h : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v <;>
    simp only [h, ↓reduceIte]

private theorem eBFRelaxArc_next_subset {V : Type u} [DecidableEq V] (G : WeightedDigraph V)
    (B : ℝ) (u v : V) (st : EBFState V) {w : V} (hw : w ∈ st.next) :
    w ∈ (eBFRelaxArc G B u v st).next := by
  unfold eBFRelaxArc
  dsimp only
  by_cases h : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v
  · simp only [h, ↓reduceIte]
    split_ifs <;> simp [hw]
  · simp only [h, ↓reduceIte, hw]

private theorem eBFRelaxArc_nodup {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u v : V) (st : EBFState V) (hnd : (st.curr ++ st.next).Nodup) :
    ((eBFRelaxArc G B u v st).curr ++ (eBFRelaxArc G B u v st).next).Nodup := by
  unfold eBFRelaxArc
  dsimp only
  by_cases h1 : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v
  · simp only [h1, ↓reduceIte]
    split_ifs with h2
    · exact hnd
    · rw [← List.append_assoc, ← List.concat_eq_append]
      exact hnd.concat (by simpa [List.mem_append] using h2)
  · simp only [h1, ↓reduceIte, hnd]

private theorem eBFRelaxArc_counters {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u v : V) (st : EBFState V) :
    (eBFRelaxArc G B u v st).arcScans = st.arcScans + 1 ∧
      (eBFRelaxArc G B u v st).vertexScans = st.vertexScans ∧
      (eBFRelaxArc G B u v st).next.length ≤ st.next.length + 1 := by
  unfold eBFRelaxArc
  dsimp only
  by_cases h1 : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v
  · simp only [h1, ↓reduceIte]
    split_ifs <;> simp
  · simp only [h1, ↓reduceIte, Nat.le_succ, and_self]

private theorem eBFRelaxArc_sound {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {s u v : V} (hadj : G.Adj u v) {st : EBFState V}
    (hsound : EBFSound G B s st.dist) :
    EBFSound G B s (eBFRelaxArc G B u v st).dist := by
  unfold eBFRelaxArc
  dsimp only
  by_cases hlt : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v
  · simp only [hlt, ↓reduceIte]
    intro w hw
    by_cases hwv : w = v
    · subst hwv
      simp only [Function.update_self] at hw ⊢
      have hdu : st.dist u < ⊤ := by
        by_contra htop
        have hu : st.dist u = ⊤ := top_unique (not_lt.mp htop)
        rw [hu, eAdd_top_left] at hw
        exact lt_irrefl _ hw
      obtain ⟨p, hp⟩ := hsound u hdu
      exact ⟨p.snoc hadj, by rw [pathEnergeticCost_cons G hB p hadj, hp]⟩
    · simp only [Function.update_of_ne hwv] at hw ⊢
      exact hsound w hw
  · simp only [hlt, ↓reduceIte]
    exact hsound

private theorem eBFRelaxArc_predInv {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B) {s u v : V} (hadj : G.Adj u v)
    {st : EBFState V} (hinv : PredInv G B s st.dist st.pred) :
    PredInv G B s (eBFRelaxArc G B u v st).dist (eBFRelaxArc G B u v st).pred := by
  unfold eBFRelaxArc
  dsimp only
  by_cases hlt : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v
  · simp only [hlt, ↓reduceIte]
    exact hinv.relax hB hneg hadj hlt
  · simp only [hlt, ↓reduceIte]
    exact hinv

private theorem eBFRelaxArc_target_le {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u v : V) (st : EBFState V) :
    (eBFRelaxArc G B u v st).dist v ≤ eAdd B (st.dist u) (WithTop.some (G.cost u v)) := by
  unfold eBFRelaxArc
  dsimp only
  by_cases hlt : eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    exact not_lt.mp hlt

private theorem eBFRelaxArc_scanInv {V : Type u} [DecidableEq V] {G : WeightedDigraph V} (B : ℝ)
    (u v : V) (rem : List V) (st : EBFState V)
    (hinv : EBFScanInv G B u (v :: rem) st) :
    EBFScanInv G B u rem (eBFRelaxArc G B u v st) := by
  intro w x hwx hlt
  by_cases hwv : w = v
  · subst hwv
    by_cases htrig : eAdd B (st.dist u) (WithTop.some (G.cost u w)) < st.dist w
    · unfold eBFRelaxArc
      dsimp only
      simp only [htrig, ↓reduceIte]
      by_cases hmem : w ∈ st.curr ∨ w ∈ st.next
      · rcases hmem with hc | hn
        · exact Or.inl hc
        · exact Or.inr (Or.inl (by simp [hn]))
      · exact Or.inr (Or.inl (by simp [hmem]))
    · have hdist_eq : (eBFRelaxArc G B u w st).dist = st.dist := by
        unfold eBFRelaxArc; dsimp only; simp [htrig]
      rw [hdist_eq] at hlt
      rcases hinv w x hwx hlt with hc | hn | ⟨rfl, hxmem⟩
      · exact Or.inl (by rw [eBFRelaxArc_curr]; exact hc)
      · exact Or.inr (Or.inl (eBFRelaxArc_next_subset G B u w st hn))
      · rcases List.mem_cons.mp hxmem with rfl | hxrem
        · exact absurd hlt htrig
        · exact Or.inr (Or.inr ⟨rfl, hxrem⟩)
  · have hdw : (eBFRelaxArc G B u v st).dist w = st.dist w := by
      unfold eBFRelaxArc; dsimp only; split_ifs <;> simp [hwv]
    have hlt_old : eAdd B (st.dist w) (WithTop.some (G.cost w x)) < st.dist x :=
      lt_of_lt_of_le (by rwa [← hdw]) (eBFRelaxArc_dist_le G B u v st x)
    rcases hinv w x hwx hlt_old with hc | hn | ⟨rfl, hxmem⟩
    · exact Or.inl (by rw [eBFRelaxArc_curr]; exact hc)
    · exact Or.inr (Or.inl (eBFRelaxArc_next_subset G B u v st hn))
    · rcases List.mem_cons.mp hxmem with rfl | hxrem
      · exfalso
        have hle := eBFRelaxArc_target_le G B w x st
        rw [hdw] at hlt
        exact not_le.mpr hlt hle
      · exact Or.inr (Or.inr ⟨rfl, hxrem⟩)

private theorem eBFScanList_dist_le {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u : V) (nbrs : List V) (st : EBFState V) (w : V) :
    (eBFScanList G B u nbrs st).dist w ≤ st.dist w := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (eBFRelaxArc_dist_le G B u v st w)

private theorem eBFScanList_curr {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u : V) (nbrs : List V) (st : EBFState V) :
    (eBFScanList G B u nbrs st).curr = st.curr := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldl_cons]
    rw [ih, eBFRelaxArc_curr]

private theorem eBFScanList_nodup {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u : V) (nbrs : List V) (st : EBFState V) (hnd : (st.curr ++ st.next).Nodup) :
    ((eBFScanList G B u nbrs st).curr ++ (eBFScanList G B u nbrs st).next).Nodup := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => exact hnd
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih _ (eBFRelaxArc_nodup G B u v st hnd)

private theorem eBFScanList_counters {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u : V) (nbrs : List V) (st : EBFState V) :
    (eBFScanList G B u nbrs st).arcScans = st.arcScans + nbrs.length ∧
      (eBFScanList G B u nbrs st).vertexScans = st.vertexScans ∧
      (eBFScanList G B u nbrs st).next.length ≤ st.next.length + nbrs.length := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3⟩ := ih (eBFRelaxArc G B u v st)
    obtain ⟨r1, r2, r3⟩ := eBFRelaxArc_counters G B u v st
    refine ⟨by omega, by omega, by omega⟩

private theorem eBFScanList_sound {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) {s u : V} (nbrs : List V) (hnbrs : ∀ v ∈ nbrs, G.Adj u v)
    {st : EBFState V} (hsound : EBFSound G B s st.dist) :
    EBFSound G B s (eBFScanList G B u nbrs st).dist := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => exact hsound
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx ↦ hnbrs x (List.mem_cons_of_mem v hx))
      (eBFRelaxArc_sound hB (hnbrs v (List.mem_cons_self)) hsound)

private theorem eBFScanList_predInv {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B) {s u : V}
    (nbrs : List V) (hnbrs : ∀ v ∈ nbrs, G.Adj u v)
    {st : EBFState V} (hinv : PredInv G B s st.dist st.pred) :
    PredInv G B s (eBFScanList G B u nbrs st).dist (eBFScanList G B u nbrs st).pred := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => exact hinv
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx ↦ hnbrs x (List.mem_cons_of_mem v hx))
      (eBFRelaxArc_predInv hB hneg (hnbrs v (List.mem_cons_self)) hinv)

private theorem eBFScanList_scanInv {V : Type u} [DecidableEq V] {G : WeightedDigraph V} (B : ℝ)
    (u : V) (nbrs : List V) (st : EBFState V) (hinv : EBFScanInv G B u nbrs st) :
    EBFQueueInv G B (eBFScanList G B u nbrs st) := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil =>
    intro w x hwx hlt
    rcases hinv w x hwx hlt with hc | hn | ⟨_, hx⟩
    · exact Or.inl hc
    · exact Or.inr hn
    · cases hx
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih _ (eBFRelaxArc_scanInv B u v vs st hinv)

private theorem eBFScanList_mem_le {V : Type u} [DecidableEq V] (G : WeightedDigraph V) (B : ℝ)
    (u : V) {v : V} (nbrs : List V) (hv : v ∈ nbrs) (st : EBFState V) :
    (eBFScanList G B u nbrs st).dist v ≤ eAdd B (st.dist u) (WithTop.some (G.cost u v)) := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => cases hv
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl | hxs
    · exact (eBFScanList_dist_le G B u xs _ v).trans (eBFRelaxArc_target_le G B u v st)
    · exact (ih hxs _).trans (eAdd_mono (eBFRelaxArc_dist_le G B u x st u) le_rfl)

/-- If all distances already satisfy the triangle inequality `d v ≤ d u ⊕_B c(uv)`, then
`eBFScanList` performs no relaxations and leaves `next` unchanged. -/
private theorem eBFScanList_next_eq_of_opt {V : Type u} [DecidableEq V] {G : WeightedDigraph V}
    (B : ℝ) (u : V) (nbrs : List V) (hnbrs : ∀ v ∈ nbrs, G.Adj u v) (st : EBFState V)
    (hopt : ∀ a b : V, G.Adj a b → st.dist b ≤ eAdd B (st.dist a) (WithTop.some (G.cost a b))) :
    (eBFScanList G B u nbrs st).dist = st.dist ∧
      (eBFScanList G B u nbrs st).next = st.next := by
  unfold eBFScanList
  induction nbrs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    simp only [List.foldl_cons]
    have hnotlt : ¬ eAdd B (st.dist u) (WithTop.some (G.cost u v)) < st.dist v :=
      not_lt.mpr (hopt u v (hnbrs v List.mem_cons_self))
    have hstep : eBFRelaxArc G B u v st = { st with arcScans := st.arcScans + 1 } := by
      unfold eBFRelaxArc; dsimp only; simp [hnotlt]
    rw [hstep]
    exact ih (fun x hx ↦ hnbrs x (List.mem_cons_of_mem v hx)) _ hopt

/-! ### Pass-level invariants and Theorem 3.1 -/

private theorem eBFScanStep_preserves {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B) (A : OutAdjList G) {s : V}
    (st : EBFState V) (hsound : EBFSound G B s st.dist)
    (hpred : PredInv G B s st.dist st.pred) (hq : EBFQueueInv G B st)
    (hnd : (st.curr ++ st.next).Nodup) :
    let st' := eBFScanStep B A st
    (∀ w, st'.dist w ≤ st.dist w) ∧
    EBFSound G B s st'.dist ∧
    PredInv G B s st'.dist st'.pred ∧
    EBFQueueInv G B st' ∧
    (st'.curr ++ st'.next).Nodup := by
  cases hcurr : st.curr with
  | nil =>
    simp only [eBFScanStep, hcurr]
    exact ⟨fun _ ↦ le_rfl, hsound, hpred, hq, by simpa [hcurr] using hnd⟩
  | cons u rest =>
    simp only [eBFScanStep, hcurr]
    have hnbrs : ∀ v ∈ A.neighbors u, G.Adj u v := fun v hv ↦ (A.mem_iff u v).mp hv
    have hnd_rest : (rest ++ st.next).Nodup := by
      rw [hcurr, List.cons_append] at hnd
      exact (List.nodup_cons.mp hnd).2
    have hscan_init : EBFScanInv G B u (A.neighbors u)
        { st with curr := rest, vertexScans := st.vertexScans + 1 } := by
      intro w x hwx hlt
      rcases hq w x hwx hlt with hc | hn
      · rw [hcurr] at hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact Or.inr (Or.inr ⟨rfl, (A.mem_iff w x).mpr hwx⟩)
        · exact Or.inl hrest
      · exact Or.inr (Or.inl hn)
    refine ⟨fun w ↦ eBFScanList_dist_le G B u (A.neighbors u) _ w,
      eBFScanList_sound hB (A.neighbors u) hnbrs hsound,
      eBFScanList_predInv hB hneg (A.neighbors u) hnbrs hpred,
      eBFScanList_scanInv B u (A.neighbors u) _ hscan_init,
      eBFScanList_nodup G B u (A.neighbors u) _ hnd_rest⟩

private theorem eBFDrainCurr_spec {V : Type u} [DecidableEq V] {G : WeightedDigraph V} {B : ℝ}
    (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B) (A : OutAdjList G) {s : V} :
    ∀ (k : ℕ) (st : EBFState V), st.curr.length = k →
      EBFSound G B s st.dist → PredInv G B s st.dist st.pred → EBFQueueInv G B st →
      (st.curr ++ st.next).Nodup →
      let st' := eBFDrainCurr B A k st
      st'.curr = [] ∧
      (∀ w, st'.dist w ≤ st.dist w) ∧
      EBFSound G B s st'.dist ∧
      PredInv G B s st'.dist st'.pred ∧
      EBFQueueInv G B st' ∧
      st'.next.Nodup ∧
      (∀ u ∈ st.curr, ∀ v, G.Adj u v →
        st'.dist v ≤ eAdd B (st.dist u) (WithTop.some (G.cost u v))) ∧
      st'.vertexScans = st.vertexScans + st.curr.length ∧
      st'.arcScans = st.arcScans + (st.curr.map fun u ↦ (A.neighbors u).length).sum ∧
      st'.next.length ≤ st.next.length + (st.curr.map fun u ↦ (A.neighbors u).length).sum := by
  intro k
  induction k with
  | zero =>
    intro st hlen hsound hpred hq hnd
    have hnil : st.curr = [] := List.eq_nil_of_length_eq_zero hlen
    dsimp only [eBFDrainCurr]
    refine ⟨hnil, fun _ ↦ le_rfl, hsound, hpred, hq, by simpa [hnil] using hnd,
      fun u hu ↦ by simp [hnil] at hu, by simp [hnil], by simp [hnil], by simp [hnil]⟩
  | succ k ih =>
    intro st hlen hsound hpred hq hnd
    cases hcurr : st.curr with
    | nil => simp [hcurr] at hlen
    | cons u rest =>
      have hrest_len : rest.length = k := by simp [hcurr] at hlen; omega
      let st₁ := eBFScanStep B A st
      have hstep := eBFScanStep_preserves hB hneg A st hsound hpred hq hnd
      have hst₁_curr : st₁.curr = rest := by
        simp only [st₁, eBFScanStep, hcurr]
        exact eBFScanList_curr G B u (A.neighbors u) _
      have hst₁_cnt := eBFScanList_counters G B u (A.neighbors u)
        { st with curr := rest, vertexScans := st.vertexScans + 1 }
      have hrec := ih st₁ (by rw [hst₁_curr, hrest_len]) hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
        hstep.2.2.2.2
      dsimp only [eBFDrainCurr]
      refine ⟨hrec.1, fun w ↦ (hrec.2.1 w).trans (hstep.1 w), hrec.2.2.1, hrec.2.2.2.1,
        hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro w hw v hwv
        rcases List.mem_cons.mp hw with rfl | hwrest
        · refine (hrec.2.1 v).trans ?_
          simp only [st₁, eBFScanStep, hcurr]
          exact eBFScanList_mem_le G B w (A.neighbors w) ((A.mem_iff w v).mpr hwv) _
        · exact (hrec.2.2.2.2.2.2.1 w (by rwa [hst₁_curr]) v hwv).trans
            (eAdd_mono (hstep.1 w) le_rfl)
      · have hv1 : st₁.vertexScans = st.vertexScans + 1 := by
          simp only [st₁, eBFScanStep, hcurr]
          exact hst₁_cnt.2.1
        change (eBFDrainCurr B A k st₁).vertexScans = _
        rw [hrec.2.2.2.2.2.2.2.1, hv1, hst₁_curr, List.length_cons]
        omega
      · have ha1 : st₁.arcScans = st.arcScans + (A.neighbors u).length := by
          simp only [st₁, eBFScanStep, hcurr]
          exact hst₁_cnt.1
        change (eBFDrainCurr B A k st₁).arcScans = _
        rw [hrec.2.2.2.2.2.2.2.2.1, ha1, hst₁_curr, List.map_cons, List.sum_cons]
        omega
      · have hn1 : st₁.next.length ≤ st.next.length + (A.neighbors u).length := by
          simp only [st₁, eBFScanStep, hcurr]
          exact hst₁_cnt.2.2
        have hlen2 := hrec.2.2.2.2.2.2.2.2.2
        rw [hst₁_curr] at hlen2
        rw [List.map_cons, List.sum_cons]
        change (eBFDrainCurr B A k st₁).next.length ≤ _
        omega

/-- Sum of adjacency-list lengths over any duplicate-free list of vertices is at most `m = |A|`. -/
private theorem sum_neighbors_length_le_arcCount {V : Type u} [Fintype V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] (A : OutAdjList G) {l : List V} (hnd : l.Nodup) :
    (l.map fun u ↦ (A.neighbors u).length).sum ≤ G.arcCount := by
  classical
  rw [← A.sum_length_eq_arcCount]
  have h1 : (l.map fun u ↦ (A.neighbors u).length).sum =
      ∑ u ∈ l.toFinset, (A.neighbors u).length := by
    rw [List.sum_toFinset _ hnd]
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private theorem eBFDrainCurr_passes {V : Type u} [DecidableEq V] {G : WeightedDigraph V} (B : ℝ)
    (A : OutAdjList G) : ∀ (k : ℕ) (st : EBFState V),
    (eBFDrainCurr B A k st).passes = st.passes
  | 0, _ => rfl
  | k + 1, st => by
    rw [eBFDrainCurr, eBFDrainCurr_passes B A k]
    unfold eBFScanStep
    cases st.curr with
    | nil => rfl
    | cons u rest =>
      suffices ∀ (nbrs : List V) (s₀ : EBFState V),
          (eBFScanList G B u nbrs s₀).passes = s₀.passes by
        exact this (A.neighbors u) _
      intro nbrs
      induction nbrs with
      | nil => intro _; rfl
      | cons v vs ih =>
        intro s₀
        change (eBFScanList G B u vs (eBFRelaxArc G B u v s₀)).passes = s₀.passes
        rw [ih]
        unfold eBFRelaxArc; dsimp only; split_ifs <;> rfl

/-- Core pass invariant for `e-BF` (`main.tex:276`): after `k` passes from source `s`:
1. `next = []` and `curr.Nodup`;
2. `EBFSound`, `PredInv`, and `EBFQueueInv` hold;
3. for every walk `p : G.Walk s v` of length `≤ k`, `dist v ≤ pathEnergeticCost G B p`;
4. exact operation bounds: `passes ≤ k`, `arcScans ≤ k * m`, `vertexScans ≤ 1 + (k - 1) * m`
   (more sharply, `curr.length ≤ (if k = 0 then 1 else min n m)` and
   `vertexScans ≤ k * m + 1`). -/
theorem eBFRun_invariant {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B)
    (A : OutAdjList G) (s : V) (k : ℕ) :
    let st := eBFRun B A s k
    st.next = [] ∧
    st.curr.Nodup ∧
    EBFSound G B s st.dist ∧
    PredInv G B s st.dist st.pred ∧
    EBFQueueInv G B st ∧
    (∀ (v : V) (p : G.Walk s v), p.length ≤ k → st.dist v ≤ pathEnergeticCost G B p) ∧
    st.passes ≤ k ∧
    st.arcScans ≤ k * G.arcCount ∧
    (k = 0 → st.curr.length ≤ 1) ∧
    (0 < k → st.curr.length ≤ min (Fintype.card V) G.arcCount) ∧
    st.vertexScans ≤ 1 + (k - 1) * min (Fintype.card V) G.arcCount := by
  induction k with
  | zero =>
    dsimp only [eBFRun, Function.iterate_zero, id_eq, eBFInit]
    refine ⟨rfl, List.nodup_singleton s, ?_, predInv_init G B s, ?_, ?_, le_rfl,
      by simp, fun _ ↦ le_rfl, fun h ↦ absurd h (lt_irrefl 0), by simp⟩
    · intro v hv
      by_cases hvs : v = s
      · subst hvs
        exact ⟨Walk.nil, by rw [pathEnergeticCost_nil]; simp⟩
      · simp [hvs] at hv
    · intro u v _ hlt
      by_cases hus : u = s
      · exact Or.inl (by simp [hus])
      · simp [hus] at hlt
    · intro v p hp
      have hlen0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
      induction p using Walk.induction with
      | nil =>
        rw [pathEnergeticCost_nil]
        simp
      | snoc _ _ _ =>
        rw [Walk.length_snoc] at hlen0
        omega
  | succ k ih =>
    set st := eBFRun B A s k
    obtain ⟨hnext, hnd, hsound, hpred, hq, hoptk, hpass, harcs, hcur0, hcurpos, hvscans⟩ := ih
    have hstep_eq : eBFRun B A s (k + 1) = eBFPass B A st :=
      Function.iterate_succ_apply' (eBFPass B A) k (eBFInit s)
    dsimp only
    rw [hstep_eq]
    by_cases hempty : st.curr = []
    · have hpass_eq : eBFPass B A st = st := by
        simp only [eBFPass, hempty, ↓reduceIte]
      rw [hpass_eq]
      refine ⟨hnext, hnd, hsound, hpred, hq, ?_, by omega,
        harcs.trans (Nat.mul_le_mul_right _ (Nat.le_succ k)),
        fun h ↦ by omega, fun _ ↦ by simp [hempty],
        hvscans.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1)⟩
      -- When `curr = []` and `next = []`, `EBFQueueInv` says no arc can be relaxed!
      intro v p hp
      clear hp
      induction p using Walk.induction with
      | nil =>
        rw [pathEnergeticCost_nil, hpred.dist_source]
      | @snoc a b p hadj ihp =>
        rw [pathEnergeticCost_cons G hB p hadj]
        have hle : st.dist b ≤ eAdd B (st.dist a) (WithTop.some (G.cost a b)) := by
          by_contra hlt
          rcases hq a b hadj (lt_of_not_ge hlt) with hc | hn
          · simp [hempty] at hc
          · simp [hnext] at hn
        exact hle.trans (eAdd_mono ihp le_rfl)
    · set st' := eBFDrainCurr B A st.curr.length st
      have hpass_eq : eBFPass B A st =
          { st' with curr := st'.next, next := [], passes := st'.passes + 1 } := by
        simp only [eBFPass, hempty, ↓reduceIte, st']
      rw [hpass_eq]
      dsimp only
      have hnd_app : (st.curr ++ st.next).Nodup := by simpa [hnext] using hnd
      have hdr := eBFDrainCurr_spec hB hneg A st.curr.length st rfl hsound hpred hq hnd_app
      have hsum_le : (st.curr.map fun u ↦ (A.neighbors u).length).sum ≤ G.arcCount :=
        sum_neighbors_length_le_arcCount A hnd
      have hnext_le_m : st'.next.length ≤ G.arcCount := by
        have h1 := hdr.2.2.2.2.2.2.2.2.2
        rw [hnext, List.length_nil, zero_add] at h1
        exact h1.trans hsum_le
      have hnext_le_n : st'.next.length ≤ Fintype.card V := hdr.2.2.2.2.2.1.length_le_card
      have hpasses_eq : st'.passes = st.passes := eBFDrainCurr_passes B A st.curr.length st
      refine ⟨rfl, hdr.2.2.2.2.2.1, hdr.2.2.1, hdr.2.2.2.1, ?_, ?_, by omega, ?_,
        fun h ↦ by omega, fun _ ↦ le_min hnext_le_n hnext_le_m, ?_⟩
      · intro u v huv hlt
        rcases hdr.2.2.2.2.1 u v huv hlt with hc | hn
        · rw [hdr.1] at hc; cases hc
        · exact Or.inl hn
      · intro v p hp
        cases p with
        | nil =>
          change st'.dist s ≤ pathEnergeticCost G B Walk.nil
          rw [pathEnergeticCost_nil, hdr.2.2.2.1.dist_source]
        | @cons a _ p' e =>
          let p₀ : G.Walk s a := p'
          have hp₀_len : p₀.length ≤ k := by
            change (p₀.snoc e.down).length ≤ k + 1 at hp
            rw [Walk.length_snoc] at hp
            omega
          have hda : st.dist a ≤ pathEnergeticCost G B p₀ := hoptk a p₀ hp₀_len
          change st'.dist v ≤ pathEnergeticCost G B (p₀.snoc e.down)
          rw [pathEnergeticCost_cons G hB p₀ e.down]
          by_cases hrel : eAdd B (st.dist a) (WithTop.some (G.cost a v)) < st.dist v
          · rcases hq a v e.down hrel with hca | hna
            · exact (hdr.2.2.2.2.2.2.1 a hca v e.down).trans (eAdd_mono hda le_rfl)
            · rw [hnext] at hna; cases hna
          · exact (hdr.2.1 v).trans ((not_lt.mp hrel).trans (eAdd_mono hda le_rfl))
      · have h1 := hdr.2.2.2.2.2.2.2.2.1
        calc st'.arcScans = st.arcScans + (st.curr.map fun u ↦ (A.neighbors u).length).sum := h1
          _ ≤ k * G.arcCount + G.arcCount := Nat.add_le_add harcs hsum_le
          _ = (k + 1) * G.arcCount := by rw [Nat.succ_mul]
      · have hv_eq : st'.vertexScans = st.vertexScans + st.curr.length := hdr.2.2.2.2.2.2.2.1
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hc0 := hcur0 rfl
          have hv0 : st.vertexScans = 0 := by
            simp [st, eBFRun, eBFInit]
          omega
        · have hcpos := hcurpos hkpos
          have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
          calc st'.vertexScans = st.vertexScans + st.curr.length := hv_eq
            _ ≤ (1 + (k - 1) * min (Fintype.card V) G.arcCount) +
                  min (Fintype.card V) G.arcCount := Nat.add_le_add hvscans hcpos
            _ = 1 + ((k - 1 + 1) * min (Fintype.card V) G.arcCount) := by
                rw [Nat.add_assoc, ← Nat.succ_mul]
            _ = 1 + k * min (Fintype.card V) G.arcCount := by rw [hsub]

/-- **Termination of `e-BF`**: after `n = |V|` passes on a graph with no traversable
negative cycles, the FIFO queue `Q = curr ++ next` is empty (`eBFPass` is a fixed point). -/
theorem eBF_queue_empty {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {B : ℝ} (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B)
    (A : OutAdjList G) (s : V) :
    (eBF B A s).queue = [] := by
  classical
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  let st₀ := eBFRun B A s (Fintype.card V - 1)
  have hinv₀ := eBFRun_invariant hB hneg A s (Fintype.card V - 1)
  obtain ⟨hnext₀, _, hsound₀, hpred₀, _, hopt₀, _, _, _, _, _⟩ := hinv₀
  have hdist₀ : ∀ v : V, st₀.dist v = energeticCost G B s v := by
    intro v
    refine le_antisymm ?_ ?_
    · by_cases htop : energeticCost G B s v = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hpsimple, hpmin⟩ :=
          exists_isSimple_isMinEnergeticPath hB hneg (lt_top_iff_ne_top.mpr htop)
        have hlen : p.length ≤ Fintype.card V - 1 := by
          have := Walk.length_lt_card_of_isSimple p hpsimple
          omega
        exact (hopt₀ v p hlen).trans_eq (isMinEnergeticPath_iff.mp hpmin).2
    · by_cases htop : st₀.dist v = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hp⟩ := hsound₀ v (lt_top_iff_ne_top.mpr htop)
        exact (energeticCost_le G B p).trans_eq hp
  have htri : ∀ u v : V, G.Adj u v →
      st₀.dist v ≤ eAdd B (st₀.dist u) (WithTop.some (G.cost u v)) := by
    intro u v huv
    rw [hdist₀ u, hdist₀ v]
    by_cases htop : energeticCost G B s u = ⊤
    · rw [htop, eAdd_top_left]; exact le_top
    · obtain ⟨p, -, hpmin⟩ :=
        exists_isSimple_isMinEnergeticPath hB hneg (lt_top_iff_ne_top.mpr htop)
      rw [← (isMinEnergeticPath_iff.mp hpmin).2, ← pathEnergeticCost_cons G hB p huv]
      exact energeticCost_le G B (p.snoc huv)
  have hstep : eBF B A s = eBFPass B A st₀ := by
    unfold eBF
    have heq : Fintype.card V = (Fintype.card V - 1) + 1 := (Nat.sub_add_cancel hcard_pos).symm
    rw [heq, eBFRun, Function.iterate_succ_apply']
    rfl
  rw [EBFState.queue, hstep]
  unfold eBFPass
  split_ifs with hempty
  · rw [hempty, List.nil_append]
    exact hnext₀
  · dsimp only
    suffices ∀ (k : ℕ) (st : EBFState V),
        st.dist = st₀.dist → st.next = [] →
        (eBFDrainCurr B A k st).dist = st₀.dist ∧ (eBFDrainCurr B A k st).next = [] by
      have h := (this st₀.curr.length st₀ rfl hnext₀).2
      simp [h]
    intro k
    induction k with
    | zero => intro st hd hn; exact ⟨hd, hn⟩
    | succ k ih =>
      intro st hd hn
      cases hcurr : st.curr with
      | nil =>
        have hnoop : eBFScanStep B A st = st := by simp [eBFScanStep, hcurr]
        rw [eBFDrainCurr, hnoop]
        exact ih st hd hn
      | cons u rest =>
        have hnbrs : ∀ v ∈ A.neighbors u, G.Adj u v := fun v hv ↦ (A.mem_iff u v).mp hv
        have hscan := eBFScanList_next_eq_of_opt B u (A.neighbors u) hnbrs
          { st with curr := rest, vertexScans := st.vertexScans + 1 }
          (fun a b hab ↦ by simpa [hd] using htri a b hab)
        have hstep_d : (eBFScanStep B A st).dist = st₀.dist := by
          simp only [eBFScanStep, hcurr]
          exact hscan.1.trans hd
        have hstep_n : (eBFScanStep B A st).next = [] := by
          simp only [eBFScanStep, hcurr]
          exact hscan.2.trans hn
        exact ih (eBFScanStep B A st) hstep_d hstep_n

/-- **Theorem 3.1 (`main.tex:269-273`)**: if `G = (V, A, c)` has no
traversable negative cycles, then `e-BF` terminates with empty queue, computes
`d(v) = δ_B(s, v)` for every vertex `v ∈ V`, produces predecessor pointers `π` forming
a tree of minimum energetic paths from `s` to all reachable vertices, and satisfies exact
`O(mn)` pass, arc-scan, and vertex-scan bounds. -/
theorem eBF_correct {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    [DecidableRel G.Adj] {B : ℝ} (hB : 0 ≤ B) (hneg : HasNoTraversableNegativeCycles G B)
    (A : OutAdjList G) (s : V) :
    let res := eBF B A s
    res.queue = [] ∧
    (∀ v : V, res.dist v = energeticCost G B s v) ∧
    IsMinEnergeticTree G B s res.pred ∧
    res.passes ≤ Fintype.card V ∧
    res.arcScans ≤ Fintype.card V * G.arcCount ∧
    res.vertexScans ≤ 1 + (Fintype.card V - 1) * min (Fintype.card V) G.arcCount ∧
    eBFTotalOps res ≤ Fintype.card V + 2 * (Fintype.card V * G.arcCount) + 1 := by
  have hinv := eBFRun_invariant hB hneg A s (Fintype.card V)
  obtain ⟨_, _, hsound, hpred, _, hoptn, hpass, harcs, _, _, hvscans⟩ := hinv
  have hdist : ∀ v : V, (eBF B A s).dist v = energeticCost G B s v := by
    intro v
    refine le_antisymm ?_ ?_
    · by_cases htop : energeticCost G B s v = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hpsimple, hpmin⟩ :=
          exists_isSimple_isMinEnergeticPath hB hneg (lt_top_iff_ne_top.mpr htop)
        have hlen : p.length ≤ Fintype.card V :=
          (Walk.length_lt_card_of_isSimple p hpsimple).le
        exact (hoptn v p hlen).trans_eq (isMinEnergeticPath_iff.mp hpmin).2
    · by_cases htop : (eBF B A s).dist v = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨p, hp⟩ := hsound v (lt_top_iff_ne_top.mpr htop)
        exact (energeticCost_le G B p).trans_eq hp
  have htree : IsMinEnergeticTree G B s (eBF B A s).pred :=
    hpred.toIsMinEnergeticTree hB hdist
  have htot : eBFTotalOps (eBF B A s) ≤
      Fintype.card V + 2 * (Fintype.card V * G.arcCount) + 1 := by
    unfold eBFTotalOps eBF
    have hmul : (Fintype.card V - 1) * min (Fintype.card V) G.arcCount ≤
        Fintype.card V * G.arcCount :=
      Nat.mul_le_mul (Nat.sub_le _ 1) (min_le_right _ _)
    omega
  exact ⟨eBF_queue_empty hB hneg A s, hdist, htree, hpass, harcs, hvscans, htot⟩

/-- Asymptotic `O(mn)` operation budget of `e-BF`: `f(n, m) = n + 2mn + 1` is monotone,
bounds `eBFTotalOps (eBF B A s)`, and is `O(mn)` along `min n m → ∞` (in fact `≤ 4mn`
for all `n ≥ 1, m ≥ 1`, `main.tex:272`). -/
@[nolint defsWithUnderscore]
def eBFBudget (n m : ℕ) : ℕ := n + 2 * (n * m) + 1

/-- **Asymptotic `O(mn)` bound for Theorem 3.1 (`main.tex:272`)**:
`eBFBudget` is monotone, satisfies `eBFBudget = O(m * n)` as `min n m → ∞` (equivalently
for all `n ≥ 1, m ≥ 1`), and bounds `eBFTotalOps (eBF B A s)` for every graph with no
traversable negative cycles. -/
theorem eBF_isBigO_mn :
    Monotone (fun p : ℕ × ℕ ↦ eBFBudget p.1 p.2) ∧
    (fun p : ℕ × ℕ ↦ (eBFBudget p.1 p.2 : ℝ))
      =O[Filter.comap (fun p : ℕ × ℕ ↦ min p.1 p.2) Filter.atTop]
      (fun p : ℕ × ℕ ↦ ((p.2 * p.1 : ℕ) : ℝ)) ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedDigraph V) [DecidableRel G.Adj]
      (A : OutAdjList G) (B : ℝ) (s : V),
      0 ≤ B → HasNoTraversableNegativeCycles G B →
      eBFTotalOps (eBF B A s) ≤ eBFBudget (Fintype.card V) G.arcCount := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ ⟨hn, hm⟩
    dsimp only [eBFBudget]
    have hmul : n₁ * m₁ ≤ n₂ * m₂ := Nat.mul_le_mul hn hm
    omega
  · refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_comap.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with _ hb ⟨n, m⟩ rfl
    have hn : 1 ≤ n := le_trans hb (min_le_left n m)
    have hm : 1 ≤ m := le_trans hb (min_le_right n m)
    have hle : eBFBudget n m ≤ 4 * (m * n) := by
      unfold eBFBudget
      have h1 : n ≤ m * n := Nat.le_mul_of_pos_left n hm
      have h2 : 1 ≤ m * n := Nat.mul_pos hm hn
      have h3 : n * m = m * n := Nat.mul_comm n m
      omega
    have hleR : (eBFBudget n m : ℝ) ≤ (4 * (m * n) : ℕ) := Nat.cast_le.mpr hle
    rw [Real.norm_natCast, Real.norm_natCast]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hleR
  · intro V _ _ G _ A B s hB hneg
    exact (eBF_correct hB hneg A s).2.2.2.2.2.2

end Papers.arxiv_2305_19015
