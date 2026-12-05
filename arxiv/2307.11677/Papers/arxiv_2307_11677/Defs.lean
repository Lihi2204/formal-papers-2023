module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck, "Improved Approximate Distance
   Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs", arXiv:2307.11677,
   https://arxiv.org/abs/2307.11677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WithBot

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Approximate Distance Oracles in Dense Graphs

This module provides the shared definitions and basic graph-theoretic infrastructure for our
formalization of Bilò, Chechik, Choudhary, Cohen, Friedrich, and Schirneck,
*"Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs"*
(`arXiv:2307.11677`, Sections 3–5).

We build directly on Mathlib's `SimpleGraph` and `CslibFrontier`'s weighted shortest-path
metric (`SimpleGraph.walkLength`, `SimpleGraph.vertexDist`, and
`SimpleGraph.exists_isPath_walkLength_eq_vertexDist`).

## Main definitions

* `BoundedPosWeights` / `UnitBoundedWeights`: edge weights in `(0, W]` and `[1, W]` respectively.
* `graphEDist`: extended shortest-path distance in `WithTop ℝ` (`⊤` for disconnected pairs).
* `HasStretch` / `HasSubsetMultStretch`: `(α, β)`-approximate distance oracle stretch and
  `(B × B)`-subset multiplicative `α`-stretch.
* `walkMaxEdgeWeight`: maximum weight of an edge along a walk (for the sharpened footnote bound).
* `reachableFinset` / `metricBall`: connected-component finset and closed distance ball `B_r(v)`.
* `IsKClosest`: specification of a vertex's `K`-closest vicinity `K[v]`.
* `IsSmallBallVertex`: the set `V_r = {v ∈ V | B_r(v) ⊆ K[v]}`.
* `AuxAdj` / `AuxWalk`: the directed auxiliary graph `H` on `K`-vicinities and its walks.
* `bfsLayer` / `bfsEst` / `bfsWork`: explicit layered emulated BFS computing `A_h(s)`,
  `d_h(s, v)`, and exact edge-relaxation work count.

## Main results

* `exists_isKClosest`: existence of a `K`-closest vicinity for every vertex.
* `isSmallBallVertex_iff_card_metricBall_le`: exact characterization `B_r(v) ⊆ K[v] ↔ |B_r(v)| ≤ K`.
* `mem_isKClosest_of_mem_shortest_walk`: prefix-closure of `K[v]` under shortest paths.
* `mem_bfsLayer_iff`, `bfsEst_le_auxWalk_weight`, `exists_auxWalk_weight_eq_bfsEst`:
  exact correctness of the layered emulated BFS.
* `card_bfsLayer_le`, `bfsWork_le`: exact `K ^ h` size and work bounds for the emulated BFS.
-/

public section

namespace Papers.arxiv_2307_11677

open SimpleGraph

section WeightsAndDist

variable {V : Type*}

/-- Positive real edge weights on `G` bounded above by `W ≥ 0`. This strictly generalizes the
paper's `w : E → [1, W]` convention while keeping edge weights strictly positive so that
shortest-path prefixes strictly decrease distance. -/
def BoundedPosWeights (G : SimpleGraph V) (w : Sym2 V → ℝ) (W : ℝ) : Prop :=
  0 ≤ W ∧ ∀ ⦃u v : V⦄, G.Adj u v → 0 < w s(u, v) ∧ w s(u, v) ≤ W

/-- The paper's `[1, W]` edge-weight convention from Section 3 (`w : E → [1, W]`). -/
def UnitBoundedWeights (G : SimpleGraph V) (w : Sym2 V → ℝ) (W : ℝ) : Prop :=
  1 ≤ W ∧ ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ w s(u, v) ∧ w s(u, v) ≤ W

lemma BoundedPosWeights.intro {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hW : 0 ≤ W) (h : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w s(u, v) ∧ w s(u, v) ≤ W) :
    BoundedPosWeights G w W :=
  ⟨hW, h⟩

lemma UnitBoundedWeights.intro {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hW : 1 ≤ W) (h : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ w s(u, v) ∧ w s(u, v) ≤ W) :
    UnitBoundedWeights G w W :=
  ⟨hW, h⟩

lemma UnitBoundedWeights.toBoundedPosWeights {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : UnitBoundedWeights G w W) : BoundedPosWeights G w W :=
  ⟨by linarith [hw.1], fun _ _ hab => ⟨by linarith [(hw.2 hab).1], (hw.2 hab).2⟩⟩

lemma BoundedPosWeights.W_nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) : 0 ≤ W :=
  hw.1

lemma BoundedPosWeights.nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w s(u, v) :=
  fun _ _ hab => (hw.2 hab).1.le

lemma BoundedPosWeights.pos {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w s(u, v) :=
  fun _ _ hab => (hw.2 hab).1

lemma BoundedPosWeights.le_W {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) : ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) ≤ W :=
  fun _ _ hab => (hw.2 hab).2

/-- Extended shortest-path distance in `WithTop ℝ`, taking value `⊤` (`+∞`) on pairs in different
connected components and `SimpleGraph.vertexDist G w u v` on reachable pairs. -/
noncomputable def graphEDist (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) : WithTop ℝ := by
  classical
  exact if G.Reachable u v then (SimpleGraph.vertexDist G w u v : WithTop ℝ) else ⊤

lemma graphEDist_of_reachable {G : SimpleGraph V} {w : Sym2 V → ℝ} {u v : V}
    (hr : G.Reachable u v) :
    graphEDist G w u v = (SimpleGraph.vertexDist G w u v : WithTop ℝ) := by
  classical
  simp [graphEDist, hr]

lemma graphEDist_of_not_reachable {G : SimpleGraph V} {w : Sym2 V → ℝ} {u v : V}
    (hr : ¬G.Reachable u v) : graphEDist G w u v = ⊤ := by
  classical
  simp [graphEDist, hr]

lemma graphEDist_eq_top_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {u v : V} :
    graphEDist G w u v = ⊤ ↔ ¬G.Reachable u v := by
  by_cases hr : G.Reachable u v
  · simp [graphEDist_of_reachable hr, hr]
  · simp [graphEDist_of_not_reachable hr, hr]

lemma graphEDist_comm (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    graphEDist G w u v = graphEDist G w v u := by
  by_cases hr : G.Reachable u v
  · rw [graphEDist_of_reachable hr, graphEDist_of_reachable hr.symm, vertexDist_comm]
  · have hr' : ¬G.Reachable v u := fun h => hr h.symm
    rw [graphEDist_of_not_reachable hr, graphEDist_of_not_reachable hr']

lemma graphEDist_self {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (u : V) :
    graphEDist G w u u = (0 : ℝ) := by
  rw [graphEDist_of_reachable Reachable.rfl, vertexDist_self hw]

lemma graphEDist_triangle {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (u v x : V) :
    graphEDist G w u x ≤ graphEDist G w u v + graphEDist G w v x := by
  by_cases h1 : G.Reachable u v
  · by_cases h2 : G.Reachable v x
    · rw [graphEDist_of_reachable (h1.trans h2), graphEDist_of_reachable h1,
        graphEDist_of_reachable h2, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (vertexDist_triangle hw h1 h2)
    · rw [graphEDist_of_not_reachable h2, add_top]
      exact le_top
  · rw [graphEDist_of_not_reachable h1, top_add]
    exact le_top

/-- A distance oracle output `est : V → V → WithTop ℝ` has stretch `(α, β)` on `(G, w)` if
disconnected pairs return `⊤` and every reachable pair `(s, t)` returns a finite estimate `r`
with `d(s, t) ≤ r ≤ α * d(s, t) + β` (Section 3 of `arXiv:2307.11677`). -/
def HasStretch (G : SimpleGraph V) (w : Sym2 V → ℝ) (α β : ℝ)
    (est : V → V → WithTop ℝ) : Prop :=
  ∀ s t : V,
    (¬G.Reachable s t → est s t = ⊤) ∧
    (G.Reachable s t → ∃ r : ℝ, est s t = (r : WithTop ℝ) ∧
      SimpleGraph.vertexDist G w s t ≤ r ∧
      r ≤ α * SimpleGraph.vertexDist G w s t + β)

lemma hasStretch_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {α β : ℝ}
    {est : V → V → WithTop ℝ} :
    HasStretch G w α β est ↔
      ∀ s t : V,
        (¬G.Reachable s t → est s t = ⊤) ∧
        (G.Reachable s t → ∃ r : ℝ, est s t = (r : WithTop ℝ) ∧
          SimpleGraph.vertexDist G w s t ≤ r ∧
          r ≤ α * SimpleGraph.vertexDist G w s t + β) :=
  Iff.rfl

/-- A `(B × B)`-subset distance oracle output `est` has multiplicative stretch `α` on `B` if
disconnected pairs in `B × B` return `⊤` and every reachable pair `(s, t) ∈ B × B` returns a
finite estimate `r` with `d(s, t) ≤ r ≤ α * d(s, t)` (Theorem 7 of `arXiv:2307.11677`). -/
def HasSubsetMultStretch (G : SimpleGraph V) (w : Sym2 V → ℝ) (B : Finset V) (α : ℝ)
    (est : V → V → WithTop ℝ) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B,
    (¬G.Reachable s t → est s t = ⊤) ∧
    (G.Reachable s t → ∃ r : ℝ, est s t = (r : WithTop ℝ) ∧
      SimpleGraph.vertexDist G w s t ≤ r ∧
      r ≤ α * SimpleGraph.vertexDist G w s t)

lemma hasSubsetMultStretch_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {B : Finset V} {α : ℝ}
    {est : V → V → WithTop ℝ} :
    HasSubsetMultStretch G w B α est ↔
      ∀ s ∈ B, ∀ t ∈ B,
        (¬G.Reachable s t → est s t = ⊤) ∧
        (G.Reachable s t → ∃ r : ℝ, est s t = (r : WithTop ℝ) ∧
          SimpleGraph.vertexDist G w s t ≤ r ∧
          r ≤ α * SimpleGraph.vertexDist G w s t) :=
  Iff.rfl

/-- Maximum edge weight along a walk `p`, returning `0` on the empty walk. -/
def walkMaxEdgeWeight {G : SimpleGraph V} (w : Sym2 V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => max (w s(u, v)) (walkMaxEdgeWeight w p)

lemma walkMaxEdgeWeight_nonneg {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    0 ≤ walkMaxEdgeWeight w p := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_trans ih (le_max_right _ _)

lemma walkMaxEdgeWeight_le {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hW : 0 ≤ W) (hw : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ W)
    {u v : V} (p : G.Walk u v) : walkMaxEdgeWeight w p ≤ W := by
  induction p with
  | nil => exact hW
  | cons hadj _ ih => exact max_le (hw hadj) ih

lemma edge_weight_le_walkMaxEdgeWeight {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) :
    w e ≤ walkMaxEdgeWeight w p := by
  induction p with
  | nil => simp at he
  | cons hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact le_max_left _ _
    · exact (ih hq).trans (le_max_right _ _)

lemma walkMaxEdgeWeight_reverse {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkMaxEdgeWeight w p.reverse = walkMaxEdgeWeight w p := by
  have hle : ∀ {a b : V} (q : G.Walk a b) (M : ℝ), 0 ≤ M →
      (∀ e ∈ q.edges, w e ≤ M) → walkMaxEdgeWeight w q ≤ M := by
    intro a b q M hM hq
    induction q with
    | nil => exact hM
    | cons _ q' ih => exact max_le (hq _ (by simp)) (ih fun e he => hq e (by simp [he]))
  refine le_antisymm ?_ ?_
  · exact hle p.reverse _ (walkMaxEdgeWeight_nonneg w p) fun e he =>
      edge_weight_le_walkMaxEdgeWeight p (by simpa [Walk.edges_reverse] using he)
  · exact hle p _ (walkMaxEdgeWeight_nonneg w p.reverse) fun e he =>
      edge_weight_le_walkMaxEdgeWeight p.reverse (by simpa [Walk.edges_reverse] using he)

/-- Every vertex in `p.support` occurs at some index `i ≤ p.length` via `p.getVert i`. -/
lemma exists_getVert_eq_of_mem_support {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hx : x ∈ p.support) :
    ∃ i ≤ p.length, p.getVert i = x := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, le_rfl, hx.symm⟩
  | cons _ q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hq
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨i, hi, heq⟩ := ih hq
      exact ⟨i + 1, Nat.succ_le_succ hi, heq⟩

lemma walkLength_pos_of_ne {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : 0 < walkLength w p := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q =>
    rw [walkLength_cons]
    have hq := walkLength_nonneg w (fun a b h => (hw h).le) q
    linarith [hw hadj]

private lemma walkLength_takeUntil_add_dropUntil [DecidableEq V] {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {u v x : V} (p : G.Walk u v) (hx : x ∈ p.support) :
    walkLength w (p.takeUntil x hx) + walkLength w (p.dropUntil x hx) = walkLength w p := by
  rw [← walkLength_append, Walk.take_spec]

/-- On a shortest walk `p` from `s` to `t`, every vertex `x ∈ p.support` splits `p` into
shortest subwalks whose distances sum to `d(s, t)`. -/
lemma vertexDist_add_vertexDist_eq_of_mem_shortest [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {s t x : V}
    (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t) (hx : x ∈ p.support) :
    vertexDist G w s x + vertexDist G w x t = vertexDist G w s t ∧
    walkLength w (p.takeUntil x hx) = vertexDist G w s x ∧
    walkLength w (p.dropUntil x hx) = vertexDist G w x t := by
  have h1 : vertexDist G w s x ≤ walkLength w (p.takeUntil x hx) := vertexDist_le hw _
  have h2 : vertexDist G w x t ≤ walkLength w (p.dropUntil x hx) := vertexDist_le hw _
  have hsum : walkLength w (p.takeUntil x hx) + walkLength w (p.dropUntil x hx) =
      vertexDist G w s t := by
    rw [walkLength_takeUntil_add_dropUntil, hp]
  have htri : vertexDist G w s t ≤ vertexDist G w s x + vertexDist G w x t :=
    vertexDist_triangle hw ⟨p.takeUntil x hx⟩ ⟨p.dropUntil x hx⟩
  refine ⟨by linarith, by linarith, by linarith⟩

lemma walkLength_pos_of_length_pos {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {u v : V}
    (q : G.Walk u v) (hlen : 0 < q.length) : 0 < walkLength w q := by
  cases q with
  | nil => simp at hlen
  | cons hadj r =>
    rw [walkLength_cons]
    have hr := walkLength_nonneg w (fun a b h => (hw h).le) r
    linarith [hw hadj]

/-- Splitting a walk `p` at a single index `k ≤ p.length` into prefix and suffix walks with
lengths `k` and `p.length - k` whose weights sum to `walkLength w p`. -/
lemma exists_walk_split_at {G : SimpleGraph V} (w : Sym2 V → ℝ) {s t : V}
    (p : G.Walk s t) {k : ℕ} (hk : k ≤ p.length) :
    ∃ (p₁ : G.Walk s (p.getVert k)) (p₂ : G.Walk (p.getVert k) t),
      p₁.length = k ∧ p₂.length = p.length - k ∧
      walkLength w p₁ + walkLength w p₂ = walkLength w p := by
  induction p generalizing k with
  | nil =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    dsimp only [Walk.getVert]
    exact ⟨.nil, .nil, rfl, rfl, by simp⟩
  | @cons a b c hadj q ih =>
    cases k with
    | zero =>
      dsimp only [Walk.getVert]
      exact ⟨.nil, .cons hadj q, rfl, by simp, by simp⟩
    | succ k' =>
      have hk' : k' ≤ q.length := by simpa using hk
      obtain ⟨q₁, q₂, h1, h2, hsum⟩ := ih hk'
      dsimp only [Walk.getVert]
      refine ⟨.cons hadj q₁, q₂, by simp [h1], by simp [h2], ?_⟩
      rw [walkLength_cons, walkLength_cons]
      linarith

/-- Clean three-way walk split at `i ≤ j ≤ p.length`. -/
lemma exists_walk_split_two {G : SimpleGraph V} (w : Sym2 V → ℝ) {s t : V}
    (p : G.Walk s t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ (p₁ : G.Walk s (p.getVert i)) (p₂ : G.Walk (p.getVert i) (p.getVert j))
      (p₃ : G.Walk (p.getVert j) t),
      p₁.length = i ∧ p₂.length = j - i ∧
      walkLength w p₁ + walkLength w p₂ + walkLength w p₃ = walkLength w p := by
  induction p generalizing i j with
  | nil =>
    have hi : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi; subst hj0
    dsimp only [Walk.getVert]
    exact ⟨.nil, .nil, .nil, rfl, rfl, by simp⟩
  | @cons a b c hadj q ih =>
    cases i with
    | zero =>
      cases j with
      | zero =>
        dsimp only [Walk.getVert]
        exact ⟨.nil, .nil, .cons hadj q, rfl, rfl, by simp⟩
      | succ j' =>
        have hj' : j' ≤ q.length := by simpa using hj
        obtain ⟨q₁, q₂, hlen1, _, hsum⟩ := exists_walk_split_at w q hj'
        dsimp only [Walk.getVert]
        refine ⟨.nil, .cons hadj q₁, q₂, rfl, by simp [hlen1], ?_⟩
        rw [walkLength_nil, zero_add, walkLength_cons, walkLength_cons]
        linarith
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hij' : i' ≤ j' := by omega
        have hj' : j' ≤ q.length := by simpa using hj
        obtain ⟨q₁, q₂, q₃, hlen1, hlen2, hsum⟩ := ih hij' hj'
        dsimp only [Walk.getVert]
        refine ⟨.cons hadj q₁, q₂, q₃, by simp [hlen1], by simpa using hlen2, ?_⟩
        rw [walkLength_cons, walkLength_cons]
        linarith

/-- Distances along a shortest walk `p` from `s` to `t` strictly increase at each step when edge
weights are strictly positive. -/
lemma vertexDist_getVert_strictMono {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) {s t : V}
    (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    vertexDist G w s (p.getVert i) < vertexDist G w s (p.getVert j) := by
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun a b h => (hw h).le
  obtain ⟨p₁, p₂, p₃, _, hlen2, hsum⟩ := exists_walk_split_two w p hij.le hj
  have h1 : vertexDist G w s (p.getVert i) ≤ walkLength w p₁ := vertexDist_le hw0 p₁
  have h2 : vertexDist G w (p.getVert i) (p.getVert j) ≤ walkLength w p₂ := vertexDist_le hw0 p₂
  have h3 : vertexDist G w (p.getVert j) t ≤ walkLength w p₃ := vertexDist_le hw0 p₃
  have htri1 : vertexDist G w s (p.getVert j) ≤
      vertexDist G w s (p.getVert i) + vertexDist G w (p.getVert i) (p.getVert j) :=
    vertexDist_triangle hw0 ⟨p₁⟩ ⟨p₂⟩
  have htri2 : vertexDist G w s t ≤
      vertexDist G w s (p.getVert j) + vertexDist G w (p.getVert j) t :=
    vertexDist_triangle hw0 ⟨p₁.append p₂⟩ ⟨p₃⟩
  have hpos : 0 < walkLength w p₂ := walkLength_pos_of_length_pos hw p₂ (by omega)
  linarith

/-- For any two indices `i ≤ j ≤ p.length` along a shortest walk `p` from `s` to `t`, the
distance between `p.getVert i` and `p.getVert j` equals the difference of their distances from
`s`. -/
lemma vertexDist_getVert_eq_sub {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {s t : V}
    (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    vertexDist G w (p.getVert i) (p.getVert j) =
      vertexDist G w s (p.getVert j) - vertexDist G w s (p.getVert i) := by
  obtain ⟨p₁, p₂, p₃, _, _, hsum⟩ := exists_walk_split_two w p hij hj
  have h1 : vertexDist G w s (p.getVert i) ≤ walkLength w p₁ := vertexDist_le hw p₁
  have h2 : vertexDist G w (p.getVert i) (p.getVert j) ≤ walkLength w p₂ := vertexDist_le hw p₂
  have h3 : vertexDist G w (p.getVert j) t ≤ walkLength w p₃ := vertexDist_le hw p₃
  have htri1 : vertexDist G w s (p.getVert j) ≤
      vertexDist G w s (p.getVert i) + vertexDist G w (p.getVert i) (p.getVert j) :=
    vertexDist_triangle hw ⟨p₁⟩ ⟨p₂⟩
  have htri2 : vertexDist G w s t ≤
      vertexDist G w s (p.getVert j) + vertexDist G w (p.getVert j) t :=
    vertexDist_triangle hw ⟨p₁.append p₂⟩ ⟨p₃⟩
  linarith

/-- Consecutive vertices along a walk `p` are adjacent, so their graph distance is at most
`walkMaxEdgeWeight w p`. -/
lemma vertexDist_getVert_succ_le_walkMaxEdgeWeight {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {s t : V}
    (p : G.Walk s t) {i : ℕ} (hi : i < p.length) :
    vertexDist G w (p.getVert i) (p.getVert (i + 1)) ≤ walkMaxEdgeWeight w p := by
  have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
  have hmem : s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := by
    induction p generalizing i with
    | nil => simp at hi
    | cons _ q ih =>
      cases i with
      | zero =>
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ, Walk.edges_cons, List.mem_cons]
        exact Or.inl trivial
      | succ i' =>
        simp only [Walk.getVert_cons_succ, Walk.edges_cons, List.mem_cons]
        have hi' : i' < q.length := by simpa using hi
        exact Or.inr (ih hi' (q.adj_getVert_succ hi'))
  exact (vertexDist_adj_le hw hadj).trans (edge_weight_le_walkMaxEdgeWeight p hmem)

end WeightsAndDist

section VicinityAndBalls

variable {V : Type*} [Fintype V]

/-- The connected component of `v` in `G` as a `Finset V`. -/
noncomputable def reachableFinset (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => G.Reachable v u

lemma mem_reachableFinset_iff {G : SimpleGraph V} {v u : V} :
    u ∈ reachableFinset G v ↔ G.Reachable v u := by
  classical
  simp [reachableFinset]

lemma self_mem_reachableFinset (G : SimpleGraph V) (v : V) : v ∈ reachableFinset G v :=
  mem_reachableFinset_iff.mpr Reachable.rfl

lemma card_reachableFinset_pos (G : SimpleGraph V) (v : V) :
    0 < (reachableFinset G v).card :=
  Finset.card_pos.mpr ⟨v, self_mem_reachableFinset G v⟩

/-- The closed weighted metric ball `B_r(v) = {u ∈ V | d(v, u) ≤ r}` (only reachable vertices
have finite distance `≤ r`). -/
noncomputable def metricBall (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) (r : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun u => G.Reachable v u ∧ SimpleGraph.vertexDist G w v u ≤ r

lemma mem_metricBall_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {v u : V} {r : ℝ} :
    u ∈ metricBall G w v r ↔ G.Reachable v u ∧ SimpleGraph.vertexDist G w v u ≤ r := by
  classical
  simp [metricBall]

lemma metricBall_subset_reachableFinset (G : SimpleGraph V) (w : Sym2 V → ℝ) (v : V) (r : ℝ) :
    metricBall G w v r ⊆ reachableFinset G v := by
  intro u hu
  exact mem_reachableFinset_iff.mpr (mem_metricBall_iff.mp hu).1

lemma self_mem_metricBall {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (v : V) {r : ℝ} (hr : 0 ≤ r) :
    v ∈ metricBall G w v r := by
  rw [mem_metricBall_iff, vertexDist_self hw]
  exact ⟨Reachable.rfl, hr⟩

/-- `S` is a valid `K`-closest vicinity `K[v]` of `v` in `(G, w)`: it is a subset of `v`'s
connected component of size `min K |C(v)|` such that every vertex in `S` is at least as close to
`v` as every vertex in `C(v) \ S` (ties broken arbitrarily). -/
def IsKClosest (G : SimpleGraph V) (w : Sym2 V → ℝ) (K : ℕ) (v : V) (S : Finset V) : Prop :=
  S ⊆ reachableFinset G v ∧
  S.card = min K (reachableFinset G v).card ∧
  ∀ a ∈ S, ∀ b ∈ reachableFinset G v, b ∉ S →
    SimpleGraph.vertexDist G w v a ≤ SimpleGraph.vertexDist G w v b

lemma IsKClosest.intro {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ} {v : V} {S : Finset V}
    (hsub : S ⊆ reachableFinset G v) (hcard : S.card = min K (reachableFinset G v).card)
    (hord : ∀ a ∈ S, ∀ b ∈ reachableFinset G v, b ∉ S →
      SimpleGraph.vertexDist G w v a ≤ SimpleGraph.vertexDist G w v b) :
    IsKClosest G w K v S :=
  ⟨hsub, hcard, hord⟩

/-- Existence of a `K`-closest vicinity `K[v]` for every vertex `v` and cutoff `K`, proved by
greedily inserting a closest remaining vertex at each step. -/
theorem exists_isKClosest (G : SimpleGraph V) (w : Sym2 V → ℝ) (K : ℕ) (v : V) :
    ∃ S : Finset V, IsKClosest G w K v S := by
  classical
  let C := reachableFinset G v
  induction K with
  | zero =>
    exact ⟨∅, Finset.empty_subset C, by simp, fun _ ha => by simp at ha⟩
  | succ K ih =>
    obtain ⟨S, hsub, hcard, hord⟩ := ih
    by_cases hfull : (C \ S).Nonempty
    · obtain ⟨x, hx_mem, hx_min⟩ :=
        Finset.exists_min_image (C \ S) (fun u => SimpleGraph.vertexDist G w v u) hfull
      have hxC : x ∈ C := (Finset.mem_sdiff.mp hx_mem).1
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx_mem).2
      have hK_lt : K < (reachableFinset G v).card := by
        have hS_lt : S.card < (reachableFinset G v).card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hxS (heq ▸ hxC)⟩)
        omega
      refine ⟨insert x S, Finset.insert_subset_iff.mpr ⟨hxC, hsub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxS, hcard, min_eq_left hK_lt.le, min_eq_left hK_lt]
      · intro a ha b hb hb_not
        have hbS : b ∉ S := fun h => hb_not (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp ha with rfl | haS
        · exact hx_min b (Finset.mem_sdiff.mpr ⟨hb, hbS⟩)
        · exact hord a haS b hb hbS
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hfull
      have heq : S = C := Finset.Subset.antisymm hsub hfull
      have hC_le : (reachableFinset G v).card ≤ K := by
        have h1 : (reachableFinset G v).card = min K (reachableFinset G v).card := by
          simpa [C, heq] using hcard
        omega
      refine ⟨S, hsub, ?_, hord⟩
      rw [hcard, min_eq_right hC_le, min_eq_right (Nat.le_succ_of_le hC_le)]

lemma IsKClosest.card_eq {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ} {v : V} {S : Finset V}
    (hS : IsKClosest G w K v S) : S.card = min K (reachableFinset G v).card :=
  hS.2.1

lemma IsKClosest.card_le {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ} {v : V} {S : Finset V}
    (hS : IsKClosest G w K v S) : S.card ≤ K := by
  rw [hS.2.1]
  exact min_le_left _ _

lemma IsKClosest.reachable {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ} {v u : V} {S : Finset V}
    (hS : IsKClosest G w K v S) (hu : u ∈ S) : G.Reachable v u :=
  mem_reachableFinset_iff.mp (hS.1 hu)

lemma IsKClosest.self_mem {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (hK : 1 ≤ K) {v : V} {S : Finset V}
    (hS : IsKClosest G w K v S) : v ∈ S := by
  by_contra hv
  have hpos : 0 < S.card := by
    rw [hS.2.1]
    exact lt_min (by omega) (card_reachableFinset_pos G v)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hne : v ≠ a := fun h => hv (h ▸ ha)
  have hle : vertexDist G w v a ≤ vertexDist G w v v :=
    hS.2.2 a ha v (self_mem_reachableFinset G v) hv
  rw [vertexDist_self hw.nonneg] at hle
  have hgt : 0 < vertexDist G w v a := vertexDist_pos_of_ne hw.pos (hS.reachable ha) hne
  linarith

/-- The set `V_r = {v ∈ V | B_r(v) ⊆ K[v]}` from Section 4 of `arXiv:2307.11677`. -/
def IsSmallBallVertex (G : SimpleGraph V) (w : Sym2 V → ℝ) (K_map : V → Finset V)
    (r : ℝ) (v : V) : Prop :=
  metricBall G w v r ⊆ K_map v

lemma IsSmallBallVertex.subset {G : SimpleGraph V} {w : Sym2 V → ℝ} {K_map : V → Finset V}
    {r : ℝ} {v : V} (h : IsSmallBallVertex G w K_map r v) :
    metricBall G w v r ⊆ K_map v :=
  h

lemma isSmallBallVertex_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {K_map : V → Finset V}
    {r : ℝ} {v : V} :
    IsSmallBallVertex G w K_map r v ↔ metricBall G w v r ⊆ K_map v :=
  Iff.rfl

/-- Even under arbitrary tie-breaking in `K[v]`, `B_r(v) ⊆ K[v]` holds if and only if
`|B_r(v)| ≤ K`. -/
theorem isSmallBallVertex_iff_card_metricBall_le {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {K : ℕ} {K_map : V → Finset V} {v : V} {r : ℝ}
    (hK : IsKClosest G w K v (K_map v)) :
    IsSmallBallVertex G w K_map r v ↔ (metricBall G w v r).card ≤ K := by
  classical
  constructor
  · intro hsub
    exact (Finset.card_le_card hsub).trans hK.card_le
  · intro hcard u hu
    by_contra hu_not
    have hsub : K_map v ⊆ metricBall G w v r := by
      intro a ha
      rw [mem_metricBall_iff]
      refine ⟨hK.reachable ha, ?_⟩
      have hle := hK.2.2 a ha u (metricBall_subset_reachableFinset G w v r hu) hu_not
      exact hle.trans (mem_metricBall_iff.mp hu).2
    have hsub_ins : insert u (K_map v) ⊆ metricBall G w v r :=
      Finset.insert_subset_iff.mpr ⟨hu, hsub⟩
    have hcard_ins : (K_map v).card + 1 ≤ (metricBall G w v r).card := by
      have := Finset.card_le_card hsub_ins
      rwa [Finset.card_insert_of_notMem hu_not] at this
    have hC_gt : K < (reachableFinset G v).card := by
      by_contra hle
      push Not at hle
      have hcard_eq : (K_map v).card = (reachableFinset G v).card := by
        rw [hK.2.1, min_eq_right hle]
      have heq : K_map v = reachableFinset G v :=
        Finset.eq_of_subset_of_card_le hK.1 (by omega)
      exact hu_not (heq ▸ metricBall_subset_reachableFinset G w v r hu)
    have hKv_card : (K_map v).card = K := by
      rw [hK.2.1, min_eq_left hC_gt.le]
    omega

/-- If `v ∉ V_r`, then `K[v] ⊆ B_r(v)`, `|C(v)| > K`, and `|K[v]| = K`. -/
theorem isKClosest_subset_metricBall_of_not_small {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {K : ℕ} {K_map : V → Finset V} {v : V} {r : ℝ}
    (hK : IsKClosest G w K v (K_map v)) (hnot : ¬IsSmallBallVertex G w K_map r v) :
    K_map v ⊆ metricBall G w v r ∧ K < (reachableFinset G v).card ∧ (K_map v).card = K := by
  have hex : ∃ u ∈ metricBall G w v r, u ∉ K_map v := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨u, hu, hu_not⟩ := hex
  have hsub : K_map v ⊆ metricBall G w v r := by
    intro a ha
    rw [mem_metricBall_iff]
    refine ⟨hK.reachable ha, ?_⟩
    exact (hK.2.2 a ha u (metricBall_subset_reachableFinset G w v r hu) hu_not).trans
      (mem_metricBall_iff.mp hu).2
  have hC_gt : K < (reachableFinset G v).card := by
    by_contra hle
    push Not at hle
    have heq : K_map v = reachableFinset G v :=
      Finset.eq_of_subset_of_card_le hK.1 (by rw [hK.2.1, min_eq_right hle])
    exact hu_not (heq ▸ metricBall_subset_reachableFinset G w v r hu)
  exact ⟨hsub, hC_gt, by rw [hK.2.1, min_eq_left hC_gt.le]⟩

/-- Shortest-path prefix closure of `K[v]` (Section 4, "Reporting paths", `main.tex:671`):
under strictly positive edge weights, every vertex on a shortest `v`-`v'`-path for `v' ∈ K[v]`
also lies in `K[v]`. -/
theorem mem_isKClosest_of_mem_shortest_walk {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} {v v' u : V} {S : Finset V}
    (hS : IsKClosest G w K v S) (hv' : v' ∈ S)
    (p : G.Walk v v') (hp : walkLength w p = vertexDist G w v v') (hu : u ∈ p.support) :
    u ∈ S := by
  by_cases huv' : u = v'
  · exact huv' ▸ hv'
  · by_contra hu_not
    classical
    have hsplit := vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp hu
    have hdrop_pos : 0 < walkLength w (p.dropUntil u hu) :=
      walkLength_pos_of_ne hw.pos (p.dropUntil u hu) huv'
    have hlt : vertexDist G w v u < vertexDist G w v v' := by linarith [hsplit.1, hsplit.2.2]
    have hreach : G.Reachable v u := ⟨p.takeUntil u hu⟩
    have hle : vertexDist G w v v' ≤ vertexDist G w v u :=
      hS.2.2 v' hv' u (mem_reachableFinset_iff.mpr hreach) hu_not
    linarith

/-- Truncated shortest-path tree property on `K[v]`: every vertex `v' ∈ K[v] \ {v}` has a parent
`u ∈ K[v]` adjacent to `v'` in `G` with `d(v, u) + w(u, v') = d(v, v')` (and `d(v, u) < d(v, v')`).
-/
theorem exists_spt_parent_in_isKClosest {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} {v v' : V} {S : Finset V}
    (hS : IsKClosest G w K v S) (hv' : v' ∈ S) (hne : v' ≠ v) :
    ∃ u ∈ S, G.Adj u v' ∧
      vertexDist G w v u + w s(u, v') = vertexDist G w v v' ∧
      vertexDist G w v u < vertexDist G w v v' := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist hw.nonneg (hS.reachable hv')
  have hlen : 0 < p.length := by
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  set k := p.length - 1
  have hk_lt : k < p.length := Nat.sub_lt hlen Nat.one_pos
  have hk_succ : k + 1 = p.length := Nat.sub_add_cancel hlen
  let u := p.getVert k
  have hu_mem : u ∈ p.support := Walk.getVert_mem_support p k
  have hu_S : u ∈ S := mem_isKClosest_of_mem_shortest_walk hw hS hv' p hp hu_mem
  have hadj : G.Adj u v' := by
    have h := p.adj_getVert_succ hk_lt
    rwa [hk_succ, Walk.getVert_length] at h
  obtain ⟨p₁, p₂, _, hlen2, hsum⟩ := exists_walk_split_at w p hk_lt.le
  have hlen2_eq : p₂.length = 1 := by omega
  have hp₂_wt : walkLength w p₂ = w s(u, v') := by
    have haux : ∀ {a b : V} (q : G.Walk a b), q.length = 1 → walkLength w q = w s(a, b) := by
      intro a b q hq
      cases q with
      | nil => simp at hq
      | cons h1 r =>
        cases r with
        | nil => simp [walkLength_cons, walkLength_nil]
        | cons _ _ => simp at hq
    exact haux p₂ hlen2_eq
  have hp₁_ge : vertexDist G w v u ≤ walkLength w p₁ := vertexDist_le hw.nonneg p₁
  have htri : vertexDist G w v v' ≤ vertexDist G w v u + w s(u, v') := by
    have h1 := vertexDist_triangle hw.nonneg ⟨p₁⟩ ⟨hadj.toWalk⟩
    have h2 := vertexDist_adj_le hw.nonneg hadj
    linarith
  have heq : vertexDist G w v u + w s(u, v') = vertexDist G w v v' := by linarith
  exact ⟨u, hu_S, hadj, heq, by linarith [hw.pos hadj]⟩

end VicinityAndBalls

section AuxiliaryGraphAndBFS

variable {V : Type*}

/-- Directed adjacency in the auxiliary graph `H`: `u → v` iff `v ∈ K[u] \ {u}`. -/
def AuxAdj (K_map : V → Finset V) (u v : V) : Prop :=
  v ∈ K_map u ∧ v ≠ u

lemma AuxAdj.intro {K_map : V → Finset V} {u v : V} (hmem : v ∈ K_map u) (hne : v ≠ u) :
    AuxAdj K_map u v :=
  ⟨hmem, hne⟩

lemma AuxAdj.mem {K_map : V → Finset V} {u v : V} (h : AuxAdj K_map u v) : v ∈ K_map u :=
  h.1

lemma AuxAdj.ne {K_map : V → Finset V} {u v : V} (h : AuxAdj K_map u v) : v ≠ u :=
  h.2

/-- A directed walk of `k` hops in the auxiliary graph `H`. -/
inductive AuxWalk (K_map : V → Finset V) : V → V → ℕ → Type _
  | nil (u : V) : AuxWalk K_map u u 0
  | cons {u v x : V} {k : ℕ} (h : AuxAdj K_map u v) (p : AuxWalk K_map v x k) :
      AuxWalk K_map u x (k + 1)

/-- Weight of a directed walk in the auxiliary graph `H`, summing `d_G(a, b)` along each hop. -/
noncomputable def AuxWalk.weight {K_map : V → Finset V} (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∀ {u v : V} {k : ℕ}, AuxWalk K_map u v k → ℝ
  | _, _, _, .nil _ => 0
  | u, _, _, .cons (v := v) _ p =>
      SimpleGraph.vertexDist G w u v + AuxWalk.weight G w p

@[simp]
lemma AuxWalk.weight_nil {K_map : V → Finset V} (G : SimpleGraph V) (w : Sym2 V → ℝ) (u : V) :
    (AuxWalk.nil (K_map := K_map) u).weight G w = 0 := by
  rfl

@[simp]
lemma AuxWalk.weight_cons {K_map : V → Finset V} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {u v x : V} {k : ℕ} (h : AuxAdj K_map u v) (p : AuxWalk K_map v x k) :
    (AuxWalk.cons h p).weight G w = SimpleGraph.vertexDist G w u v + p.weight G w := by
  rfl

/-- Transporting the endpoint of an `AuxWalk` preserves its weight. -/
def AuxWalk.copy {K_map : V → Finset V} {u v v' : V} {k : ℕ}
    (p : AuxWalk K_map u v k) (hv : v = v') : AuxWalk K_map u v' k :=
  hv ▸ p

@[simp]
lemma AuxWalk.weight_copy {K_map : V → Finset V} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {u v v' : V} {k : ℕ} (p : AuxWalk K_map u v k) (hv : v = v') :
    (p.copy hv).weight G w = p.weight G w := by
  subst hv
  rfl

/-- Concatenation of two walks in `H` (indexed by `k₂ + k₁` for definitional equality). -/
def AuxWalk.append {K_map : V → Finset V} :
    ∀ {u v x : V} {k₁ k₂ : ℕ},
      AuxWalk K_map u v k₁ → AuxWalk K_map v x k₂ → AuxWalk K_map u x (k₂ + k₁)
  | _, _, _, 0, _, .nil _, q => q
  | _, _, _, _ + 1, _, .cons h p, q => AuxWalk.cons h (AuxWalk.append p q)

/-- Appending a single hop at the end of a walk in `H`. -/
def AuxWalk.snoc {K_map : V → Finset V} {u v x : V} {k : ℕ}
    (p : AuxWalk K_map u v k) (h : AuxAdj K_map v x) : AuxWalk K_map u x (k + 1) :=
  match p with
  | .nil _ => AuxWalk.cons h (AuxWalk.nil x)
  | .cons h' q => AuxWalk.cons h' (AuxWalk.snoc q h)

lemma AuxWalk.weight_append {K_map : V → Finset V} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {u v x : V} {k₁ k₂ : ℕ} (p : AuxWalk K_map u v k₁) (q : AuxWalk K_map v x k₂) :
    (p.append q).weight G w = p.weight G w + q.weight G w := by
  induction p with
  | nil _ => simp [AuxWalk.append, AuxWalk.weight]
  | cons _ _ ih =>
    simp only [AuxWalk.append, AuxWalk.weight, ih, add_assoc]

lemma AuxWalk.weight_snoc {K_map : V → Finset V} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {u v x : V} {k : ℕ} (p : AuxWalk K_map u v k) (h : AuxAdj K_map v x) :
    (p.snoc h).weight G w = p.weight G w + SimpleGraph.vertexDist G w v x := by
  induction p with
  | nil _ => simp [AuxWalk.snoc, AuxWalk.weight]
  | cons _ _ ih =>
    simp only [AuxWalk.snoc, AuxWalk.weight, ih, add_assoc]

lemma AuxWalk.weight_nonneg {K_map : V → Finset V} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {u v : V} {k : ℕ} (p : AuxWalk K_map u v k) : 0 ≤ p.weight G w := by
  induction p with
  | nil _ => exact le_rfl
  | cons _ _ ih => exact add_nonneg (vertexDist_nonneg hw _ _) ih

/-- Every `H`-walk between vertices whose vicinities lie in their connected components yields
reachability in `G` and has weight at least `d_G(u, v)`. -/
lemma AuxWalk.reachable_and_vertexDist_le {K_map : V → Finset V} {G : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hreach : ∀ u, ∀ v ∈ K_map u, G.Reachable u v)
    {u v : V} {k : ℕ} (p : AuxWalk K_map u v k) :
    G.Reachable u v ∧ SimpleGraph.vertexDist G w u v ≤ p.weight G w := by
  induction p with
  | nil a =>
    exact ⟨Reachable.rfl, by rw [vertexDist_self hw, AuxWalk.weight]⟩
  | @cons a b x _ h q ih =>
    have hab : G.Reachable a b := hreach a b h.1
    refine ⟨hab.trans ih.1, ?_⟩
    rw [AuxWalk.weight]
    have htri := vertexDist_triangle hw hab ih.1
    linarith [ih.2]

variable [DecidableEq V]

/-- The set `A_h(s)` of vertices reachable from `s` in at most `h` hops in `H`, computed by
layered emulated BFS. -/
def bfsLayer (K_map : V → Finset V) (s : V) : ℕ → Finset V
  | 0 => {s}
  | h + 1 => bfsLayer K_map s h ∪ (bfsLayer K_map s h).biUnion fun u => (K_map u).erase u

lemma self_mem_bfsLayer (K_map : V → Finset V) (s : V) (h : ℕ) :
    s ∈ bfsLayer K_map s h := by
  induction h with
  | zero => simp [bfsLayer]
  | succ h ih => exact Finset.mem_union_left _ ih

lemma bfsLayer_mono (K_map : V → Finset V) (s : V) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    bfsLayer K_map s h₁ ⊆ bfsLayer K_map s h₂ := by
  induction hle with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

/-- `bfsLayer K_map s h` equals the exact set of vertices with directed hop-distance `≤ h`
from `s` in `H`. -/
theorem mem_bfsLayer_iff (K_map : V → Finset V) (s v : V) (h : ℕ) :
    v ∈ bfsLayer K_map s h ↔ ∃ k ≤ h, Nonempty (AuxWalk K_map s v k) := by
  induction h generalizing v with
  | zero =>
    simp only [bfsLayer, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨0, rfl, ⟨AuxWalk.nil v⟩⟩
    · rintro ⟨k, rfl, ⟨p⟩⟩
      cases p
      rfl
  | succ h ih =>
    simp only [bfsLayer, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro (hv | ⟨u, hu, hne, hvu⟩)
      · obtain ⟨k, hk, hp⟩ := (ih v).mp hv
        exact ⟨k, Nat.le_succ_of_le hk, hp⟩
      · obtain ⟨k, hk, ⟨p⟩⟩ := (ih u).mp hu
        exact ⟨k + 1, Nat.succ_le_succ hk, ⟨p.snoc ⟨hvu, hne⟩⟩⟩
    · rintro ⟨k, hk, ⟨p⟩⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact Or.inl ((ih v).mpr ⟨k, Nat.lt_succ_iff.mp hlt, ⟨p⟩⟩)
      · suffices ∀ {a b : V} {m : ℕ} (q : AuxWalk K_map a b (m + 1)),
            ∃ u, Nonempty (AuxWalk K_map a u m) ∧ AuxAdj K_map u b by
          obtain ⟨u, hpu, huv⟩ := this p
          exact Or.inr ⟨u, (ih u).mpr ⟨h, le_rfl, hpu⟩, huv.2, huv.1⟩
        intro a b m q
        induction m generalizing a with
        | zero =>
          cases q with
          | cons h1 q1 =>
            cases q1
            exact ⟨a, ⟨AuxWalk.nil a⟩, h1⟩
        | succ m' ihm =>
          cases q with
          | cons h1 q1 =>
            obtain ⟨u, ⟨qu⟩, huv⟩ := ihm q1
            exact ⟨u, ⟨AuxWalk.cons h1 qu⟩, huv⟩

/-- Exact edge-relaxation work performed by the `h`-layer emulated BFS from `s`. -/
def bfsWork (K_map : V → Finset V) (s : V) : ℕ → ℕ
  | 0 => 1
  | h + 1 => bfsWork K_map s h + ∑ u ∈ bfsLayer K_map s h, ((K_map u).erase u).card

/-- Exact cardinality bound `|A_h(s)| ≤ K ^ h` for `K ≥ 1`. -/
theorem card_bfsLayer_le {K_map : V → Finset V} {K : ℕ} (hK : 1 ≤ K)
    (hcard : ∀ u, (K_map u).card ≤ K) (hself : ∀ u, u ∈ K_map u) (s : V) (h : ℕ) :
    (bfsLayer K_map s h).card ≤ K ^ h := by
  induction h with
  | zero => simp [bfsLayer]
  | succ h ih =>
    have hstep : ∀ u, ((K_map u).erase u).card ≤ K - 1 := fun u => by
      rw [Finset.card_erase_of_mem (hself u)]
      exact Nat.sub_le_sub_right (hcard u) 1
    calc (bfsLayer K_map s (h + 1)).card
        ≤ (bfsLayer K_map s h).card +
            ((bfsLayer K_map s h).biUnion fun u => (K_map u).erase u).card :=
          Finset.card_union_le _ _
      _ ≤ (bfsLayer K_map s h).card +
            ∑ u ∈ bfsLayer K_map s h, ((K_map u).erase u).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (bfsLayer K_map s h).card + ∑ _u ∈ bfsLayer K_map s h, (K - 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u _ => hstep u) _
      _ = (bfsLayer K_map s h).card * (1 + (K - 1)) := by
          simp only [Finset.sum_const, smul_eq_mul]
          ring
      _ = (bfsLayer K_map s h).card * K := by
          congr 1; omega
      _ ≤ K ^ h * K := Nat.mul_le_mul_right K ih
      _ = K ^ (h + 1) := by rw [pow_succ]

/-- Exact work bound `bfsWork ≤ K ^ h` for the `h`-layer emulated BFS (`K ≥ 1`). -/
theorem bfsWork_le {K_map : V → Finset V} {K : ℕ} (hK : 1 ≤ K)
    (hcard : ∀ u, (K_map u).card ≤ K) (hself : ∀ u, u ∈ K_map u) (s : V) (h : ℕ) :
    bfsWork K_map s h ≤ K ^ h := by
  induction h with
  | zero => simp [bfsWork]
  | succ h ih =>
    have hstep : ∀ u, ((K_map u).erase u).card ≤ K - 1 := fun u => by
      rw [Finset.card_erase_of_mem (hself u)]
      exact Nat.sub_le_sub_right (hcard u) 1
    have hlayer := card_bfsLayer_le hK hcard hself s h
    calc bfsWork K_map s (h + 1)
        = bfsWork K_map s h + ∑ u ∈ bfsLayer K_map s h, ((K_map u).erase u).card := rfl
      _ ≤ K ^ h + ∑ _u ∈ bfsLayer K_map s h, (K - 1) :=
          Nat.add_le_add ih (Finset.sum_le_sum fun u _ => hstep u)
      _ = K ^ h + (bfsLayer K_map s h).card * (K - 1) := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ K ^ h + K ^ h * (K - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right (K - 1) hlayer) _
      _ = K ^ h * (1 + (K - 1)) := by ring
      _ = K ^ h * K := by congr 1; omega
      _ = K ^ (h + 1) := by rw [pow_succ]

/-- Bounded-hop distance estimate `d_h(s, v)` computed by the `h`-layer emulated BFS: the minimum
weight of an `H`-walk from `s` to `v` using at most `h` edges (`⊤` if `v ∉ A_h(s)`). -/
noncomputable def bfsEst (G : SimpleGraph V) (w : Sym2 V → ℝ) (K_map : V → Finset V)
    (s : V) : ℕ → V → WithTop ℝ
  | 0, v => if v = s then (0 : ℝ) else ⊤
  | h + 1, v =>
      min (bfsEst G w K_map s h v)
        ((bfsLayer K_map s h).inf fun u =>
          if v ∈ (K_map u).erase u then
            bfsEst G w K_map s h u + (SimpleGraph.vertexDist G w u v : WithTop ℝ)
          else ⊤)

lemma bfsEst_anti (G : SimpleGraph V) (w : Sym2 V → ℝ) (K_map : V → Finset V) (s v : V)
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    bfsEst G w K_map s h₂ v ≤ bfsEst G w K_map s h₁ v := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact (min_le_left _ _).trans ih

lemma bfsEst_le_step (G : SimpleGraph V) (w : Sym2 V → ℝ) (K_map : V → Finset V) (s : V)
    {h : ℕ} {u v : V} (hu : u ∈ bfsLayer K_map s h) (huv : AuxAdj K_map u v) :
    bfsEst G w K_map s (h + 1) v ≤
      bfsEst G w K_map s h u + (SimpleGraph.vertexDist G w u v : WithTop ℝ) := by
  refine (min_le_right _ _).trans ?_
  have hmem : v ∈ (K_map u).erase u := Finset.mem_erase.mpr ⟨huv.2, huv.1⟩
  have hinf := Finset.inf_le (f := fun u =>
    if v ∈ (K_map u).erase u then
      bfsEst G w K_map s h u + (SimpleGraph.vertexDist G w u v : WithTop ℝ)
    else ⊤) hu
  simpa [hmem] using hinf

/-- Every `H`-walk from `s` to `v` of at most `h` hops upper-bounds `bfsEst G w K_map s h v`. -/
theorem bfsEst_le_auxWalk_weight (G : SimpleGraph V) (w : Sym2 V → ℝ) (K_map : V → Finset V)
    {s v : V} {k h : ℕ} (p : AuxWalk K_map s v k) (hk : k ≤ h) :
    bfsEst G w K_map s h v ≤ (p.weight G w : WithTop ℝ) := by
  suffices ∀ {m : ℕ} {x : V} (q : AuxWalk K_map s x m),
      bfsEst G w K_map s m x ≤ (q.weight G w : WithTop ℝ) from
    (bfsEst_anti G w K_map s v hk).trans (this p)
  intro m
  induction m with
  | zero =>
    intro x q
    cases q
    simp [bfsEst, AuxWalk.weight]
  | succ m ih =>
    intro x q
    suffices ∀ {a b : V} {n : ℕ} (r : AuxWalk K_map a b (n + 1)),
        ∃ (u : V) (r' : AuxWalk K_map a u n) (hux : AuxAdj K_map u b),
          r.weight G w = r'.weight G w + SimpleGraph.vertexDist G w u b by
      obtain ⟨u, r', hux, hwt⟩ := this q
      have hu_layer : u ∈ bfsLayer K_map s m :=
        (mem_bfsLayer_iff K_map s u m).mpr ⟨m, le_rfl, ⟨r'⟩⟩
      have h1 : bfsEst G w K_map s (m + 1) x ≤
          bfsEst G w K_map s m u + (SimpleGraph.vertexDist G w u x : WithTop ℝ) :=
        bfsEst_le_step G w K_map s hu_layer hux
      have h2 : bfsEst G w K_map s m u + (SimpleGraph.vertexDist G w u x : WithTop ℝ) ≤
          (r'.weight G w : WithTop ℝ) + (SimpleGraph.vertexDist G w u x : WithTop ℝ) := by
        gcongr
        exact ih r'
      exact h1.trans (h2.trans_eq (by rw [← WithTop.coe_add, hwt]))
    intro a b n r
    induction n generalizing a with
    | zero =>
      cases r with
      | cons h1 r1 =>
        cases r1
        exact ⟨a, AuxWalk.nil a, h1, by simp [AuxWalk.weight]⟩
    | succ n' ihn =>
      cases r with
      | cons h1 r1 =>
        obtain ⟨u, r', hux, hwt⟩ := ihn r1
        refine ⟨u, AuxWalk.cons h1 r', hux, ?_⟩
        simp only [AuxWalk.weight, hwt, add_assoc]

/-- Every finite value `bfsEst G w K_map s h v = r` is attained by an actual `H`-walk from `s` to
`v` of at most `h` hops. -/
theorem exists_auxWalk_weight_eq_bfsEst (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (K_map : V → Finset V) (s v : V) (h : ℕ) :
    (v ∉ bfsLayer K_map s h ∧ bfsEst G w K_map s h v = ⊤) ∨
    (v ∈ bfsLayer K_map s h ∧
      ∃ (k : ℕ) (_ : k ≤ h) (p : AuxWalk K_map s v k),
        bfsEst G w K_map s h v = (p.weight G w : WithTop ℝ)) := by
  induction h generalizing v with
  | zero =>
    by_cases hvs : v = s
    · subst hvs
      exact Or.inr ⟨self_mem_bfsLayer K_map v 0, 0, le_rfl, AuxWalk.nil v,
        by simp [bfsEst, AuxWalk.weight]⟩
    · exact Or.inl ⟨by simp [bfsLayer, hvs], by simp [bfsEst, hvs]⟩
  | succ h ih =>
    let f : V → WithTop ℝ := fun u =>
      if v ∈ (K_map u).erase u then
        bfsEst G w K_map s h u + (SimpleGraph.vertexDist G w u v : WithTop ℝ)
      else ⊤
    have hne : (bfsLayer K_map s h).Nonempty := ⟨s, self_mem_bfsLayer K_map s h⟩
    obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_mem_eq_inf (bfsLayer K_map s h) hne f
    have hdef : bfsEst G w K_map s (h + 1) v = min (bfsEst G w K_map s h v) (f u₀) := by
      change min (bfsEst G w K_map s h v) ((bfsLayer K_map s h).inf f) = _
      rw [hmin]
    rcases le_total (bfsEst G w K_map s h v) (f u₀) with hle | hle
    · rw [min_eq_left hle] at hdef
      rcases ih v with ⟨hv_not, hv_top⟩ | ⟨hv_in, k, hk, p, hp⟩
      · have hfu₀_top : f u₀ = ⊤ := top_le_iff.mp (hv_top ▸ hle)
        have hnot_next : v ∉ bfsLayer K_map s (h + 1) := by
          simp only [bfsLayer, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]
          refine ⟨hv_not, fun u hu hvu => ?_⟩
          have hfu_le : f u₀ ≤ f u := by
            rw [← hmin]; exact Finset.inf_le hu
          have hfu_top : f u = ⊤ := top_le_iff.mp (hfu₀_top ▸ hfu_le)
          simp only [f, hvu, ↓reduceIte] at hfu_top
          rcases ih u with ⟨hu_not, _⟩ | ⟨_, _, _, p, hp⟩
          · exact hu_not hu
          · rw [hp, ← WithTop.coe_add] at hfu_top
            exact WithTop.coe_ne_top hfu_top
        exact Or.inl ⟨hnot_next, hdef.trans hv_top⟩
      · exact Or.inr ⟨bfsLayer_mono K_map s (Nat.le_succ h) hv_in,
          k, Nat.le_succ_of_le hk, p, hdef.trans hp⟩
    · rw [min_eq_right hle] at hdef
      by_cases hvu₀ : v ∈ (K_map u₀).erase u₀
      · rcases ih u₀ with ⟨hu₀_not, _⟩ | ⟨_, k, hk, p, hp⟩
        · exact absurd hu₀ hu₀_not
        · have huv : AuxAdj K_map u₀ v := by
            rcases Finset.mem_erase.mp hvu₀ with ⟨h1, h2⟩
            exact ⟨h2, h1⟩
          have hv_in : v ∈ bfsLayer K_map s (h + 1) :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u₀, hu₀, hvu₀⟩)
          let p' := p.snoc huv
          refine Or.inr ⟨hv_in, k + 1, Nat.succ_le_succ hk, p', ?_⟩
          rw [hdef]
          simp only [f, hvu₀, ↓reduceIte, hp, ← WithTop.coe_add]
          congr 1
          exact (p.weight_snoc G w huv).symm
      · have hfu₀_top : f u₀ = ⊤ := by simp only [f, hvu₀, ↓reduceIte]
        have hv_top : bfsEst G w K_map s h v = ⊤ := top_le_iff.mp (hfu₀_top ▸ hle)
        have hnot_next : v ∉ bfsLayer K_map s (h + 1) := by
          simp only [bfsLayer, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]
          refine ⟨?_, fun u hu hvu => ?_⟩
          · rcases ih v with ⟨hv_not, _⟩ | ⟨_, _, _, p, hp⟩
            · exact hv_not
            · rw [hp] at hv_top
              exact absurd hv_top WithTop.coe_ne_top
          · have hfu_le : f u₀ ≤ f u := by
              rw [← hmin]; exact Finset.inf_le hu
            have hfu_top : f u = ⊤ := top_le_iff.mp (hfu₀_top ▸ hfu_le)
            simp only [f, hvu, ↓reduceIte] at hfu_top
            rcases ih u with ⟨hu_not, _⟩ | ⟨_, _, _, p, hp⟩
            · exact hu_not hu
            · rw [hp, ← WithTop.coe_add] at hfu_top
              exact WithTop.coe_ne_top hfu_top
        exact Or.inl ⟨hnot_next, hdef.trans hfu₀_top⟩

/-- `bfsEst` never underestimates the true graph distance `vertexDist G w s v`. -/
theorem vertexDist_le_bfsEst {G : SimpleGraph V} {w : Sym2 V → ℝ} {K_map : V → Finset V}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hreach : ∀ u, ∀ v ∈ K_map u, G.Reachable u v)
    {s v : V} {h : ℕ} {r : ℝ} (heq : bfsEst G w K_map s h v = (r : WithTop ℝ)) :
    G.Reachable s v ∧ SimpleGraph.vertexDist G w s v ≤ r := by
  rcases exists_auxWalk_weight_eq_bfsEst G w K_map s v h with ⟨_, htop⟩ | ⟨_, _, _, p, hp⟩
  · rw [heq] at htop
    exact absurd htop WithTop.coe_ne_top
  · have hpr : p.weight G w = r := WithTop.coe_injective (hp.symm.trans heq)
    simpa [hpr] using p.reachable_and_vertexDist_le hw hreach

end AuxiliaryGraphAndBFS

end Papers.arxiv_2307_11677
