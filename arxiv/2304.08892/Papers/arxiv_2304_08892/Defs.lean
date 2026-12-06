module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892v1, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "Parallel Greedy Spanners" (`arXiv:2304.08892v1`)

This module defines the fundamental graph-theoretic, flow, demand, moving-cut, and
length-constrained expander structures used throughout Haeupler, Hershkowitz, and Tan,
*Parallel Greedy Spanners* (`arXiv:2304.08892v1`):

## Main definitions

* `Papers.arxiv_2304_08892.IsSpanner`: multiplicative `t`-spanner (recalled from
  `SimpleGraph.IsMultSpanner` in `PaperLib.Combinatorics.SimpleGraph.Spanner.Basic`;
  `main.tex:136`).
* `Papers.arxiv_2304_08892.IsUnspannedEdge`, `Papers.arxiv_2304_08892.IsUnspannedEdgeSet`:
  `t`-unspanned edges and edge sets (`main.tex:145, 178`).
* `Papers.arxiv_2304_08892.IsEdgeMatching`, `Papers.arxiv_2304_08892.IsPGSequence`,
  `Papers.arxiv_2304_08892.IsPGGraph`, `Papers.arxiv_2304_08892.IsParallelGreedyOutput`:
  matchings, `t`-`pg` graphs (`main.tex:610`), and outputs of Parallel Greedy (Algorithm 2,
  `main.tex:185`).
* `Papers.arxiv_2304_08892.arboricity`: minimum size of an edge-disjoint forest cover
  (`main.tex:274`), together with `ncard_neighborSet_eq_degree` bridging the `DecidableRel`-free
  vertex degree `(G.neighborSet v).ncard` used in statements with `SimpleGraph.degree`.
* `Papers.arxiv_2304_08892.walkLen`, `Papers.arxiv_2304_08892.wdist`: weighted walk lengths
  and shortest-path metric in `ℝ≥0∞` (`main.tex:272`).
* `Papers.arxiv_2304_08892.Demand`, `Papers.arxiv_2304_08892.MulticommodityFlow`,
  `Papers.arxiv_2304_08892.IsRoutable`, `Papers.arxiv_2304_08892.IsMatchingRoutable`:
  multicommodity flows, demands, and routability (`main.tex:277-293`).
* `Papers.arxiv_2304_08892.MovingCut`, `Papers.arxiv_2304_08892.cutDist`,
  `Papers.arxiv_2304_08892.sepDemand`, `Papers.arxiv_2304_08892.cutSparsity`,
  `Papers.arxiv_2304_08892.IsCapLengthExpander`, `Papers.arxiv_2304_08892.IsLengthExpander`,
  `Papers.arxiv_2304_08892.linkedDegree`,
  `Papers.arxiv_2304_08892.IsPureLinkedExpanderDecomp`: length-constrained cuts,
  expanders, self-loop degree augmentation, and linked expander decompositions
  (`main.tex:316-398`).
-/

public section

open scoped ENNReal Finset SimpleGraph

namespace Papers.arxiv_2304_08892

variable {V : Type*}

/-! ### 1. Spanners, Unspanned Edges, Matchings, and `t`-`pg` Graphs -/

/-- A multiplicative `t`-spanner of `G` (`main.tex:136`), recalling
`SimpleGraph.IsMultSpanner` from `PaperLib.Combinatorics.SimpleGraph.Spanner.Basic`. -/
@[nolint defsWithUnderscore]
abbrev IsSpanner (G : SimpleGraph V) (t : ℝ) (H : SimpleGraph V) : Prop :=
  G.IsMultSpanner t H

/-- Characterization of `IsSpanner`. -/
lemma isSpanner_iff {G H : SimpleGraph V} {t : ℝ} :
    IsSpanner G t H ↔ G.IsMultSpanner t H :=
  Iff.rfl

/-- An edge `{u, v}` of `G` is `t`-unspanned with respect to `H` if `d_H(u, v) > t`
(`main.tex:145`). Using `H.edist` in `ℕ∞` treats unreachable pairs as having distance `∞ > t`. -/
@[nolint defsWithUnderscore]
def IsUnspannedEdge (G H : SimpleGraph V) (t : ℕ) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ Sym2.lift ⟨fun u v ↦ (t : ℕ∞) < H.edist u v,
    fun u v ↦ by dsimp only; rw [SimpleGraph.edist_comm]⟩ e

/-- A characterization of `IsUnspannedEdge` on an explicit edge `s(u, v)`. -/
lemma isUnspannedEdge_mk_iff {G H : SimpleGraph V} {t : ℕ} {u v : V} :
    IsUnspannedEdge G H t s(u, v) ↔ G.Adj u v ∧ (t : ℕ∞) < H.edist u v := by
  unfold IsUnspannedEdge
  rfl

/-- An edge set `Ehat` is `t`-unspanned with respect to `H` if every edge in `Ehat` is
`t`-unspanned with respect to `H` (`main.tex:178`). -/
@[nolint defsWithUnderscore]
def IsUnspannedEdgeSet (G H : SimpleGraph V) (t : ℕ) (Ehat : Set (Sym2 V)) : Prop :=
  ∀ e ∈ Ehat, IsUnspannedEdge G H t e

/-- A set of edges `M` is a matching in `G` if every edge belongs to `G` and distinct edges in
`M` are vertex-disjoint (`main.tex:272`). -/
@[nolint defsWithUnderscore]
def IsEdgeMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- A matching is preserved by taking subsets. -/
lemma IsEdgeMatching.subset {G : SimpleGraph V} {M₁ M₂ : Set (Sym2 V)}
    (hM : IsEdgeMatching G M₂) (hsub : M₁ ⊆ M₂) : IsEdgeMatching G M₁ :=
  ⟨hsub.trans hM.1, fun e₁ he₁ e₂ he₂ hne v ↦ hM.2 e₁ (hsub he₁) e₂ (hsub he₂) hne v⟩

/-- A matching in `G` is also a matching in any supergraph `G'` of `G`. -/
lemma IsEdgeMatching.mono {G G' : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsEdgeMatching G M) (hle : G ≤ G') : IsEdgeMatching G' M :=
  ⟨hM.1.trans (SimpleGraph.edgeSet_mono hle), hM.2⟩

/-- In a matching `M`, each vertex `v` is incident to at most one edge of `M`. -/
lemma IsEdgeMatching.eq_of_mem_of_mem {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsEdgeMatching G M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact hM.2 e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩

/-- The prefix graph formed by the union of the first `i` edge sets in a list `seq`. -/
@[nolint defsWithUnderscore]
def prefixGraph (seq : List (Set (Sym2 V))) (i : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    (⋃ j : Fin (min i seq.length),
      seq.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩)

/-- The union graph of a list of edge sets `seq`. -/
@[nolint defsWithUnderscore]
def unionGraph (seq : List (Set (Sym2 V))) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (⋃ j : Fin seq.length, seq.get j)

/-- A sequence of edge sets `(E_1, ..., E_k)` on `V` is `t`-`pg` if each `E_i` is a matching of
non-loop edges whose endpoints have distance `> t` in the prefix graph `G_{i-1}`
(`main.tex:610-617`). -/
@[nolint defsWithUnderscore]
def IsPGSequence (t : ℕ) (seq : List (Set (Sym2 V))) : Prop :=
  ∀ i : Fin seq.length,
    IsEdgeMatching (⊤ : SimpleGraph V) (seq.get i) ∧
    ∀ u v : V, s(u, v) ∈ seq.get i → (t : ℕ∞) < (prefixGraph seq i.1).edist u v

/-- A simple graph `G` is `t`-`pg` if its edge set is the union of some `t`-`pg` sequence
(`main.tex:616`). -/
@[nolint defsWithUnderscore]
def IsPGGraph (t : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ seq : List (Set (Sym2 V)), IsPGSequence t seq ∧ unionGraph seq = G

/-- A subgraph `H` of `G` is an output of the Parallel Greedy algorithm (Algorithm 2,
`main.tex:185-198`) with parameter `t` if `H ≤ G`, `H` is generated by a `t`-`pg` sequence of
matchings inside `G`, and no edge of `G` remains `t`-unspanned with respect to `H`. -/
@[nolint defsWithUnderscore]
def IsParallelGreedyOutput (G : SimpleGraph V) (t : ℕ) (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ IsPGGraph t H ∧ ∀ e ∈ G.edgeSet, ¬ IsUnspannedEdge G H t e

/-- Monotonicity of `IsPGSequence` in `t`: every `t₂`-`pg` sequence is also `t₁`-`pg` for
`t₁ ≤ t₂`. -/
lemma IsPGSequence.mono_t {t₁ t₂ : ℕ} {seq : List (Set (Sym2 V))}
    (h : IsPGSequence t₂ seq) (ht : t₁ ≤ t₂) : IsPGSequence t₁ seq := fun i ↦
  ⟨(h i).1, fun u v huv ↦ lt_of_le_of_lt (Nat.cast_le.mpr ht) ((h i).2 u v huv)⟩

/-- Monotonicity of `IsPGGraph` in `t`: every `t₂`-`pg` graph is also `t₁`-`pg` for `t₁ ≤ t₂`. -/
lemma IsPGGraph.mono_t {t₁ t₂ : ℕ} {G : SimpleGraph V}
    (h : IsPGGraph t₂ G) (ht : t₁ ≤ t₂) : IsPGGraph t₁ G :=
  let ⟨seq, hseq, heq⟩ := h
  ⟨seq, hseq.mono_t ht, heq⟩

/-- Adjacency in `prefixGraph` when all edges are irreflexive (non-diagonal). -/
lemma prefixGraph_adj_iff {seq : List (Set (Sym2 V))} {i : ℕ} {u v : V} :
    (prefixGraph seq i).Adj u v ↔
      (∃ j : Fin (min i seq.length),
        s(u, v) ∈ seq.get ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩) ∧ u ≠ v := by
  simp [prefixGraph, SimpleGraph.fromEdgeSet_adj]

/-- Adjacency in `unionGraph`. -/
lemma unionGraph_adj_iff {seq : List (Set (Sym2 V))} {u v : V} :
    (unionGraph seq).Adj u v ↔ (∃ j : Fin seq.length, s(u, v) ∈ seq.get j) ∧ u ≠ v := by
  simp [unionGraph, SimpleGraph.fromEdgeSet_adj]

/-- Every prefix graph is a subgraph of the union graph. -/
lemma prefixGraph_le_unionGraph (seq : List (Set (Sym2 V))) (i : ℕ) :
    prefixGraph seq i ≤ unionGraph seq := by
  intro u v huv
  rw [prefixGraph_adj_iff] at huv
  rw [unionGraph_adj_iff]
  obtain ⟨⟨j, hj⟩, hne⟩ := huv
  exact ⟨⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩, hj⟩, hne⟩

/-- `prefixGraph seq seq.length` equals `unionGraph seq`. -/
lemma prefixGraph_length (seq : List (Set (Sym2 V))) :
    prefixGraph seq seq.length = unionGraph seq := by
  ext u v
  rw [prefixGraph_adj_iff, unionGraph_adj_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, hne⟩
    exact ⟨⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right _ _)⟩, hj⟩, hne⟩
  · rintro ⟨⟨j, hj⟩, hne⟩
    exact ⟨⟨⟨j.1, by simp [j.2]⟩, hj⟩, hne⟩

/-- `prefixGraph seq 0` is the empty graph `⊥`. -/
@[simp]
lemma prefixGraph_zero (seq : List (Set (Sym2 V))) :
    prefixGraph seq 0 = ⊥ := by
  ext u v
  simp [prefixGraph_adj_iff]

/-! ### 2. Arboricity -/

/-- The arboricity of a simple graph `G`: the minimum number `k` of pairwise edge-disjoint
acyclic spanning subgraphs (forests) whose union is `G` (`main.tex:274`). -/
@[nolint defsWithUnderscore]
noncomputable def arboricity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Fin k → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)}

/-- On a finite graph with decidable adjacency, `(G.neighborSet v).ncard` equals `G.degree v`. -/
lemma ncard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]

/-! ### 3. Edge Lengths, Weighted Walk Lengths, and Shortest-Path Distances -/

/-- The unit edge-length function assigning length `1` to every edge (`main.tex:272`). -/
@[nolint defsWithUnderscore]
def unitLen : Sym2 V → ℝ := fun _ ↦ 1

@[simp]
lemma unitLen_apply (e : Sym2 V) : unitLen e = 1 := by
  unfold unitLen
  rfl

/-- Total weighted length of a walk `p` in `G` under edge-length function `len`. -/
@[nolint defsWithUnderscore]
def walkLen {G : SimpleGraph V} (len : Sym2 V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => len s(u, w) + walkLen len p

@[simp]
lemma walkLen_nil {G : SimpleGraph V} (len : Sym2 V → ℝ) (u : V) :
    walkLen len (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  unfold walkLen
  rfl

@[simp]
lemma walkLen_cons {G : SimpleGraph V} (len : Sym2 V → ℝ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkLen len (SimpleGraph.Walk.cons h p) = len s(u, v) + walkLen len p := by
  conv_lhs => unfold walkLen

/-- `walkLen` equals the sum of `len` over the walk's edge list. -/
lemma walkLen_eq_sum_edges {G : SimpleGraph V} (len : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkLen len p = (p.edges.map len).sum := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- `walkLen` is additive under walk concatenation. -/
lemma walkLen_append {G : SimpleGraph V} (len : Sym2 V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkLen len (p.append q) = walkLen len p + walkLen len q := by
  simp [walkLen_eq_sum_edges, SimpleGraph.Walk.edges_append]

/-- `walkLen` is invariant under walk reversal. -/
lemma walkLen_reverse {G : SimpleGraph V} (len : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkLen len p.reverse = walkLen len p := by
  simp [walkLen_eq_sum_edges, SimpleGraph.Walk.edges_reverse]

/-- Under `unitLen`, `walkLen` equals the hop length `p.length`. -/
@[simp]
lemma walkLen_unitLen {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLen unitLen p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkLen_cons, unitLen_apply, ih, SimpleGraph.Walk.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

/-- If `len` is nonnegative on edges of `G`, then `walkLen len p ≥ 0`. -/
lemma walkLen_nonneg {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {u v : V} (p : G.Walk u v) :
    0 ≤ walkLen len p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih =>
    exact add_nonneg (hlen _ h) ih

/-- Pointwise monotonicity of `walkLen` in the edge-length function. -/
lemma walkLen_mono {G : SimpleGraph V} {len₁ len₂ : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, len₁ e ≤ len₂ e) {u v : V} (p : G.Walk u v) :
    walkLen len₁ p ≤ walkLen len₂ p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih =>
    exact add_le_add (hle _ h) ih

/-- If every edge of `G` has length at least `1`, then `p.length ≤ walkLen len p`. -/
lemma length_le_walkLen {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 1 ≤ len e) {u v : V} (p : G.Walk u v) :
    (p.length : ℝ) ≤ walkLen len p := by
  rw [← walkLen_unitLen p]
  exact walkLen_mono hlen p

/-- Mapping a walk along a subgraph inclusion preserves `walkLen`. -/
lemma walkLen_mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (len : Sym2 V → ℝ)
    {u v : V} (p : G₁.Walk u v) :
    walkLen len (p.mapLe hle) = walkLen len p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.mapLe]
  | cons h p ih => simp [SimpleGraph.Walk.mapLe, ih]

/-- Every walk contains a simple path of no greater weighted length when edge lengths are
nonnegative. -/
lemma exists_path_walkLen_le {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {u v : V} (p : G.Walk u v) :
    ∃ q : G.Path u v, walkLen len q.1 ≤ walkLen len p := by
  classical
  have haux : ∀ n : ℕ, ∀ {x y : V} (w : G.Walk x y), w.length ≤ n →
      ∃ q : G.Path x y, walkLen len q.1 ≤ walkLen len w := by
    intro n
    induction n with
    | zero =>
      intro x y w hw
      cases w with
      | nil => exact ⟨⟨.nil, SimpleGraph.Walk.IsPath.nil⟩, le_rfl⟩
      | cons _ _ => simp at hw
    | succ n ih =>
      intro x y w hw
      cases w with
      | nil => exact ⟨⟨.nil, SimpleGraph.Walk.IsPath.nil⟩, le_rfl⟩
      | cons h w' =>
        have hw' : w'.length ≤ n := by simp at hw; omega
        obtain ⟨q', hq'⟩ := ih w' hw'
        by_cases hx : x ∈ q'.1.support
        · let r := q'.1.dropUntil x hx
          have hr_path : r.IsPath := q'.2.dropUntil hx
          have hsplit := SimpleGraph.Walk.take_spec q'.1 hx
          have hlen_split : walkLen len (q'.1.takeUntil x hx) + walkLen len r =
              walkLen len q'.1 := by
            rw [← walkLen_append, hsplit]
          have htake_nn : 0 ≤ walkLen len (q'.1.takeUntil x hx) := walkLen_nonneg hlen _
          have hr_le : walkLen len r ≤ walkLen len q'.1 := by linarith
          refine ⟨⟨r, hr_path⟩, ?_⟩
          rw [walkLen_cons]
          linarith [hlen s(x, _) h]
        · refine ⟨⟨.cons h q'.1, SimpleGraph.Walk.IsPath.cons q'.2 hx⟩, ?_⟩
          rw [walkLen_cons, walkLen_cons]
          linarith
  exact haux p.length p le_rfl

/-- Shortest-path distance between vertices `u` and `v` in `G` with edge lengths `len`,
valued in `ℝ≥0∞` (`⊤` when unreachable). -/
@[nolint defsWithUnderscore]
noncomputable def wdist (G : SimpleGraph V) (len : Sym2 V → ℝ) (u v : V) : ℝ≥0∞ :=
  ⨅ p : G.Walk u v, ENNReal.ofReal (walkLen len p)

/-- Distance from a vertex to itself is `0`. -/
@[simp]
lemma wdist_self (G : SimpleGraph V) (len : Sym2 V → ℝ) (u : V) :
    wdist G len u u = 0 := by
  refine le_antisymm ?_ zero_le
  exact (iInf_le (fun p : G.Walk u u ↦ ENNReal.ofReal (walkLen len p)) .nil).trans (by simp)

/-- Every walk gives an upper bound on `wdist`. -/
lemma wdist_le_walkLen {G : SimpleGraph V} (len : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    wdist G len u v ≤ ENNReal.ofReal (walkLen len p) :=
  iInf_le (fun q : G.Walk u v ↦ ENNReal.ofReal (walkLen len q)) p

/-- Symmetry of `wdist`. -/
lemma wdist_comm (G : SimpleGraph V) (len : Sym2 V → ℝ) (u v : V) :
    wdist G len u v = wdist G len v u := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ ?_
    simpa [walkLen_reverse] using wdist_le_walkLen len p.reverse
  · refine le_iInf fun p ↦ ?_
    simpa [walkLen_reverse] using wdist_le_walkLen len p.reverse

/-- Triangle inequality for `wdist` under nonnegative edge lengths. -/
lemma wdist_triangle {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) (u v w : V) :
    wdist G len u w ≤ wdist G len u v + wdist G len v w := by
  unfold wdist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  have hp := walkLen_nonneg hlen p
  have hq := walkLen_nonneg hlen q
  rw [← ENNReal.ofReal_add hp hq, ← walkLen_append]
  exact iInf_le (fun r : G.Walk u w ↦ ENNReal.ofReal (walkLen len r)) (p.append q)

/-- `wdist` is monotone in edge lengths. -/
lemma wdist_mono_len {G : SimpleGraph V} {len₁ len₂ : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, len₁ e ≤ len₂ e) (u v : V) :
    wdist G len₁ u v ≤ wdist G len₂ u v :=
  iInf_mono fun p ↦ ENNReal.ofReal_le_ofReal (walkLen_mono hle p)

/-- `wdist` is antitone in the graph (more edges means shorter or equal distances). -/
lemma wdist_anti_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (len : Sym2 V → ℝ) (u v : V) :
    wdist G₂ len u v ≤ wdist G₁ len u v :=
  le_iInf fun p ↦ by
    simpa [walkLen_mapLe] using wdist_le_walkLen len (p.mapLe hle)

/-- `wdist` is finite if and only if `u` and `v` are reachable in `G`. -/
lemma wdist_lt_top_iff_reachable {G : SimpleGraph V} (len : Sym2 V → ℝ) {u v : V} :
    wdist G len u v < ⊤ ↔ G.Reachable u v := by
  constructor
  · intro hlt
    by_contra hnr
    have : IsEmpty (G.Walk u v) := ⟨fun p ↦ hnr ⟨p⟩⟩
    simp [wdist] at hlt
  · rintro ⟨p⟩
    exact lt_of_le_of_lt (wdist_le_walkLen len p) ENNReal.ofReal_lt_top

/-- Under `unitLen`, `wdist` coincides with `SimpleGraph.edist` cast into `ℝ≥0∞`. -/
lemma wdist_unitLen_eq_edist (G : SimpleGraph V) (u v : V) :
    wdist G unitLen u v = ((G.edist u v : ℕ∞) : ℝ≥0∞) := by
  by_cases hreach : G.Reachable u v
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hed : G.edist u v = (G.dist u v : ℕ∞) := hreach.coe_dist_eq_edist.symm
    rw [hed]
    refine le_antisymm ?_ ?_
    · calc wdist G unitLen u v ≤ ENNReal.ofReal (walkLen unitLen p) := wdist_le_walkLen unitLen p
        _ = (G.dist u v : ℝ≥0∞) := by simp [hp]
        _ = ((G.dist u v : ℕ∞) : ℝ≥0∞) := by simp
    · refine le_iInf fun q ↦ ?_
      rw [walkLen_unitLen]
      have hle : G.dist u v ≤ q.length := SimpleGraph.dist_le q
      calc ((G.dist u v : ℕ∞) : ℝ≥0∞) = (G.dist u v : ℝ≥0∞) := by simp
        _ ≤ (q.length : ℝ≥0∞) := Nat.cast_le.mpr hle
        _ = ENNReal.ofReal (q.length : ℝ) := by simp
  · have hed : G.edist u v = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hreach
    have hw : wdist G unitLen u v = ⊤ := by
      by_contra hne
      exact hreach ((wdist_lt_top_iff_reachable unitLen).mp (lt_top_iff_ne_top.mpr hne))
    simp [hed, hw]

/-- On a finite vertex type, `G.Path u v` is finite. -/
noncomputable instance instFinitePath [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  let _ : Fintype V := Fintype.ofFinite V
  let f : G.Path u v → Σ k : Fin (Fintype.card V + 1), Fin k → V := fun p ↦
    ⟨⟨p.1.support.length, Nat.lt_succ_of_le p.2.support_nodup.length_le_card⟩,
      fun i ↦ p.1.support.get i⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    have hlen : p.1.support.length = q.1.support.length :=
      congrArg (fun x ↦ x.1.1) hpq
    refine List.ext_get hlen fun i hi₁ hi₂ ↦ ?_
    have hget : ∀ (x y : Σ k : Fin (Fintype.card V + 1), Fin k → V), x = y →
        ∀ j (hj₁ : j < x.1.1) (hj₂ : j < y.1.1), x.2 ⟨j, hj₁⟩ = y.2 ⟨j, hj₂⟩ := by
      rintro x _ rfl j hj₁ hj₂
      rfl
    exact hget (f p) (f q) hpq i hi₁ hi₂
  exact Finite.of_injective f hinj

/-- On a finite vertex type with nonnegative edge lengths, `wdist` is attained by a simple path
whenever `u` and `v` are reachable. -/
lemma exists_path_walkLen_eq_wdist [Finite V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {u v : V} (hreach : G.Reachable u v) :
    ∃ p : G.Path u v, ENNReal.ofReal (walkLen len p.1) = wdist G len u v := by
  classical
  let _ : Fintype (G.Path u v) := Fintype.ofFinite _
  obtain ⟨w⟩ := hreach
  obtain ⟨p₀, _⟩ := exists_path_walkLen_le hlen w
  have hne : (Finset.univ : Finset (G.Path u v)).Nonempty := ⟨p₀, Finset.mem_univ _⟩
  obtain ⟨p, -, hpmin⟩ := Finset.exists_min_image Finset.univ
    (fun q : G.Path u v ↦ ENNReal.ofReal (walkLen len q.1)) hne
  refine ⟨p, le_antisymm ?_ (wdist_le_walkLen len p.1)⟩
  refine le_iInf fun q ↦ ?_
  obtain ⟨q', hq'⟩ := exists_path_walkLen_le hlen q
  calc ENNReal.ofReal (walkLen len p.1)
      ≤ ENNReal.ofReal (walkLen len q'.1) := hpmin q' (Finset.mem_univ _)
    _ ≤ ENNReal.ofReal (walkLen len q) := ENNReal.ofReal_le_ofReal hq'

/-- Characterization of `wdist ≤ r` via simple paths on finite graphs. -/
lemma wdist_le_ofReal_iff [Finite V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {u v : V} {r : ℝ} (hr : 0 ≤ r) :
    wdist G len u v ≤ ENNReal.ofReal r ↔ ∃ p : G.Path u v, walkLen len p.1 ≤ r := by
  constructor
  · intro hle
    have hreach : G.Reachable u v :=
      (wdist_lt_top_iff_reachable len).mp (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
    obtain ⟨p, hp⟩ := exists_path_walkLen_eq_wdist hlen hreach
    rw [← hp, ENNReal.ofReal_le_ofReal_iff hr] at hle
    exact ⟨p, hle⟩
  · rintro ⟨p, hp⟩
    exact (wdist_le_walkLen len p.1).trans (ENNReal.ofReal_le_ofReal hp)

/-- Characterization of `r < wdist` via simple paths on finite graphs. -/
lemma ofReal_lt_wdist_iff [Finite V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {u v : V} {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r < wdist G len u v ↔ ∀ p : G.Path u v, r < walkLen len p.1 := by
  rw [← not_le, wdist_le_ofReal_iff hlen hr]
  push Not
  rfl

/-! ### 4. Demands and Multicommodity Flows -/

/-- A demand `D : V × V → ℝ≥0` assigning a nonnegative value to every ordered vertex pair
(`main.tex:284`). -/
@[ext]
structure Demand (V : Type*) where
  /-- Flow demand from `u` to `v`. -/
  val : V → V → ℝ
  /-- Every demand entry is nonnegative. -/
  nonneg : ∀ u v, 0 ≤ val u v

namespace Demand

attribute [nolint defsWithUnderscore] val

/-- The zero demand. -/
@[nolint defsWithUnderscore]
def zero : Demand V where
  val := fun _ _ ↦ 0
  nonneg := fun _ _ ↦ le_rfl

/-- Total outgoing demand at vertex `v`. -/
@[nolint defsWithUnderscore]
def outLoad [Fintype V] (D : Demand V) (v : V) : ℝ :=
  ∑ u : V, D.val v u

/-- Total incoming demand at vertex `v`. -/
@[nolint defsWithUnderscore]
def inLoad [Fintype V] (D : Demand V) (v : V) : ℝ :=
  ∑ u : V, D.val u v

/-- Total size `|D| = ∑_{u, v} D(u, v)` of a demand (`main.tex:285`). -/
@[nolint defsWithUnderscore]
def size [Fintype V] (D : Demand V) : ℝ :=
  ∑ u : V, ∑ v : V, D.val u v

/-- A demand `D` is `cap`-bounded if both its incoming and outgoing load at every vertex `v`
are at most `cap v`. -/
@[nolint defsWithUnderscore]
def IsCapBounded [Fintype V] (D : Demand V) (cap : V → ℝ) : Prop :=
  ∀ v : V, D.inLoad v ≤ cap v ∧ D.outLoad v ≤ cap v

/-- A demand `D` is unit in `G` if its incoming and outgoing loads at every vertex `v` are at
most `deg_G(v)` (`main.tex:285`). -/
@[nolint defsWithUnderscore]
def IsUnit [Fintype V] (G : SimpleGraph V) (D : Demand V) : Prop :=
  D.IsCapBounded (fun v ↦ ((G.neighborSet v).ncard : ℝ))

/-- A demand `D` is `h`-length constrained in `(G, len)` if every pair `(u, v)` with `D(u, v) > 0`
has weighted distance at most `h` in `(G, len)` (`main.tex:286`). -/
@[nolint defsWithUnderscore]
def IsHLength (G : SimpleGraph V) (len : Sym2 V → ℝ) (h : ℝ) (D : Demand V) : Prop :=
  ∀ u v : V, 0 < D.val u v → wdist G len u v ≤ ENNReal.ofReal h

/-- `Demand.outLoad` is nonnegative. -/
lemma outLoad_nonneg [Fintype V] (D : Demand V) (v : V) : 0 ≤ D.outLoad v :=
  Finset.sum_nonneg fun _ _ ↦ D.nonneg _ _

/-- `Demand.inLoad` is nonnegative. -/
lemma inLoad_nonneg [Fintype V] (D : Demand V) (v : V) : 0 ≤ D.inLoad v :=
  Finset.sum_nonneg fun _ _ ↦ D.nonneg _ _

/-- `Demand.size` is nonnegative. -/
lemma size_nonneg [Fintype V] (D : Demand V) : 0 ≤ D.size :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ D.nonneg _ _

/-- The size of a `cap`-bounded demand is at most `∑ v, cap v`. -/
lemma size_le_sum_cap [Fintype V] {D : Demand V} {cap : V → ℝ}
    (h : D.IsCapBounded cap) : D.size ≤ ∑ v : V, cap v :=
  Finset.sum_le_sum fun v _ ↦ (h v).2

/-- Monotonicity of `IsCapBounded` in the vertex capacities. -/
lemma IsCapBounded.mono [Fintype V] {D : Demand V} {cap₁ cap₂ : V → ℝ}
    (h : D.IsCapBounded cap₁) (hle : ∀ v, cap₁ v ≤ cap₂ v) : D.IsCapBounded cap₂ :=
  fun v ↦ ⟨(h v).1.trans (hle v), (h v).2.trans (hle v)⟩

/-- Sum formula for `Demand.outLoad`. -/
lemma outLoad_eq_sum [Fintype V] (D : Demand V) (v : V) :
    D.outLoad v = ∑ u : V, D.val v u := by rfl

/-- Sum formula for `Demand.inLoad`. -/
lemma inLoad_eq_sum [Fintype V] (D : Demand V) (v : V) :
    D.inLoad v = ∑ u : V, D.val u v := by rfl

/-- Sum formula for `Demand.size`. -/
lemma size_eq_sum [Fintype V] (D : Demand V) :
    D.size = ∑ u : V, ∑ v : V, D.val u v := by rfl

/-- Characterization of `Demand.IsCapBounded`. -/
lemma isCapBounded_iff [Fintype V] {D : Demand V} {cap : V → ℝ} :
    D.IsCapBounded cap ↔ ∀ v : V, D.inLoad v ≤ cap v ∧ D.outLoad v ≤ cap v := Iff.rfl

/-- Characterization of `Demand.IsUnit`. -/
lemma isUnit_iff [Fintype V] {G : SimpleGraph V} {D : Demand V} :
    D.IsUnit G ↔ D.IsCapBounded (fun v ↦ ((G.neighborSet v).ncard : ℝ)) := Iff.rfl

/-- Characterization of `Demand.IsHLength`. -/
lemma isHLength_iff {G : SimpleGraph V} {len : Sym2 V → ℝ} {h : ℝ} {D : Demand V} :
    D.IsHLength G len h ↔ ∀ u v : V, 0 < D.val u v → wdist G len u v ≤ ENNReal.ofReal h :=
  Iff.rfl

/-- Every entry `D.val u v` is bounded by `D.outLoad u`. -/
lemma val_le_outLoad [Fintype V] (D : Demand V) (u v : V) :
    D.val u v ≤ D.outLoad u :=
  Finset.single_le_sum (fun w _ ↦ D.nonneg u w) (Finset.mem_univ v)

/-- Every entry `D.val u v` is bounded by `D.inLoad v`. -/
lemma val_le_inLoad [Fintype V] (D : Demand V) (u v : V) :
    D.val u v ≤ D.inLoad v :=
  Finset.single_le_sum (fun w _ ↦ D.nonneg w v) (Finset.mem_univ u)

end Demand

/-- A multicommodity flow in `G` assigning a nonnegative flow value to every simple path in `G`
(`main.tex:277`). -/
@[ext]
structure MulticommodityFlow (G : SimpleGraph V) where
  /-- Flow value on a simple path `p` from `u` to `v`. -/
  val : ∀ {u v : V}, G.Path u v → ℝ
  /-- Flow values are nonnegative. -/
  nonneg : ∀ {u v : V} (p : G.Path u v), 0 ≤ val p

namespace MulticommodityFlow

attribute [nolint defsWithUnderscore] val

/-- Congestion of flow `F` on an edge `e`: total flow over all simple paths containing `e`
(`main.tex:280`). -/
@[nolint defsWithUnderscore]
noncomputable def edgeCongestion [Fintype V] {G : SimpleGraph V}
    (F : MulticommodityFlow G) (e : Sym2 V) : ℝ := by
  classical
  let _ : ∀ u v, Fintype (G.Path u v) := fun _ _ ↦ Fintype.ofFinite _
  exact ∑ u : V, ∑ v : V, ∑ p : G.Path u v, if e ∈ p.1.edges then F.val p else 0

/-- A flow `F` has congestion at most `η` if `0 ≤ η` and every edge of `G` has congestion at
most `η` (`main.tex:280`). -/
@[nolint defsWithUnderscore]
def HasCongestion [Fintype V] {G : SimpleGraph V}
    (F : MulticommodityFlow G) (η : ℝ) : Prop :=
  0 ≤ η ∧ ∀ e ∈ G.edgeSet, F.edgeCongestion e ≤ η

/-- A flow `F` has dilation (length) at most `h` under edge lengths `len` if every flow-path
with positive flow has weighted length at most `h` (`main.tex:281`). -/
@[nolint defsWithUnderscore]
def HasDilation {G : SimpleGraph V} (F : MulticommodityFlow G)
    (len : Sym2 V → ℝ) (h : ℝ) : Prop :=
  ∀ u v : V, ∀ p : G.Path u v, 0 < F.val p → walkLen len p.1 ≤ h

/-- The demand `D_F` routed by flow `F` (`main.tex:287-289`). -/
@[nolint defsWithUnderscore]
noncomputable def routedDemand [Fintype V] {G : SimpleGraph V}
    (F : MulticommodityFlow G) : Demand V where
  val u v := by
    classical
    let _ : Fintype (G.Path u v) := Fintype.ofFinite _
    exact ∑ p : G.Path u v, F.val p
  nonneg u v := by
    classical
    exact Finset.sum_nonneg fun p _ ↦ F.nonneg p

/-- `edgeCongestion` is nonnegative. -/
lemma edgeCongestion_nonneg [Fintype V] {G : SimpleGraph V}
    (F : MulticommodityFlow G) (e : Sym2 V) : 0 ≤ F.edgeCongestion e := by
  classical
  unfold edgeCongestion
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs
  · exact F.nonneg p
  · exact le_rfl

/-- Increasing the congestion bound preserves `HasCongestion`. -/
lemma HasCongestion.mono [Fintype V] {G : SimpleGraph V} {F : MulticommodityFlow G}
    {η₁ η₂ : ℝ} (h : F.HasCongestion η₁) (hle : η₁ ≤ η₂) : F.HasCongestion η₂ :=
  ⟨h.1.trans hle, fun e he ↦ (h.2 e he).trans hle⟩

/-- Increasing the dilation bound preserves `HasDilation`. -/
lemma HasDilation.mono {G : SimpleGraph V} {F : MulticommodityFlow G}
    {len : Sym2 V → ℝ} {h₁ h₂ : ℝ} (h : F.HasDilation len h₁) (hle : h₁ ≤ h₂) :
    F.HasDilation len h₂ :=
  fun u v p hp ↦ (h u v p hp).trans hle

/-- Sum formula for `MulticommodityFlow.edgeCongestion`. -/
lemma edgeCongestion_eq_sum [Fintype V] {G : SimpleGraph V}
    (F : MulticommodityFlow G) (e : Sym2 V)
    [∀ u v, Fintype (G.Path u v)] [DecidableEq (Sym2 V)] :
    F.edgeCongestion e =
      ∑ u : V, ∑ v : V, ∑ p : G.Path u v, if e ∈ p.1.edges then F.val p else 0 := by
  classical
  unfold edgeCongestion
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  refine Finset.sum_congr (by ext p; simp) fun p _ ↦ ?_
  split_ifs
  · exact (rfl : F.val p = F.val p)
  · rfl

/-- Evaluation of `MulticommodityFlow.routedDemand`. -/
lemma routedDemand_val [Fintype V] {G : SimpleGraph V}
    (F : MulticommodityFlow G) (u v : V) [Fintype (G.Path u v)] :
    F.routedDemand.val u v = ∑ p : G.Path u v, F.val p := by
  classical
  unfold routedDemand
  dsimp only
  refine Finset.sum_congr (by ext p; simp) fun p _ ↦ (rfl : F.val p = F.val p)

/-- Characterization of `MulticommodityFlow.HasCongestion`. -/
lemma hasCongestion_iff [Fintype V] {G : SimpleGraph V} {F : MulticommodityFlow G} {η : ℝ} :
    F.HasCongestion η ↔ 0 ≤ η ∧ ∀ e ∈ G.edgeSet, F.edgeCongestion e ≤ η := Iff.rfl

/-- Characterization of `MulticommodityFlow.HasDilation`. -/
lemma hasDilation_iff {G : SimpleGraph V} {F : MulticommodityFlow G}
    {len : Sym2 V → ℝ} {h : ℝ} :
    F.HasDilation len h ↔ ∀ u v : V, ∀ p : G.Path u v, 0 < F.val p → walkLen len p.1 ≤ h :=
  Iff.rfl

end MulticommodityFlow

/-- A demand `D` is routable in `(G, len)` with congestion `η` and dilation `h` if there exists
a multicommodity flow `F` routing `D` with congestion `≤ η` and dilation `≤ h`
(`main.tex:292`). -/
@[nolint defsWithUnderscore]
def IsRoutable [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (D : Demand V) (η h : ℝ) : Prop :=
  ∃ F : MulticommodityFlow G, F.HasCongestion η ∧ F.HasDilation len h ∧ F.routedDemand = D

/-- Characterization of `IsRoutable`. -/
lemma isRoutable_iff [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {D : Demand V} {η h : ℝ} :
    IsRoutable G len D η h ↔
      ∃ F : MulticommodityFlow G, F.HasCongestion η ∧ F.HasDilation len h ∧ F.routedDemand = D :=
  Iff.rfl

/-- A demand `D` is an oriented matching demand for matching `M` at weight `δ` if each edge
`{u, v} ∈ M` receives `δ` in one canonical direction and `0` in the opposite direction, while
non-matching pairs receive `0` (`main.tex:292`). -/
@[nolint defsWithUnderscore]
def IsMatchingDemand (M : Set (Sym2 V)) (δ : ℝ) (D : Demand V) : Prop :=
  (∀ u v : V, s(u, v) ∈ M → u ≠ v →
    (D.val u v = δ ∧ D.val v u = 0) ∨ (D.val u v = 0 ∧ D.val v u = δ)) ∧
  (∀ u v : V, (s(u, v) ∉ M ∨ u = v) → D.val u v = 0)

/-- A matching `M` is `δ`-routable in `(G, len)` with congestion `η` and dilation `h` if every
canonical oriented matching demand `D_M` for `M` at weight `δ` is routable with congestion `η`
and dilation `h` (`main.tex:292`). -/
@[nolint defsWithUnderscore]
def IsMatchingRoutable [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (M : Set (Sym2 V)) (δ η h : ℝ) : Prop :=
  ∀ D : Demand V, IsMatchingDemand M δ D → IsRoutable G len D η h

/-- Every matching admits at least one canonical oriented matching demand for any `δ ≥ 0`. -/
lemma exists_isMatchingDemand (G : SimpleGraph V) {M : Set (Sym2 V)}
    (_hM : IsEdgeMatching G M) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ D : Demand V, IsMatchingDemand M δ D := by
  classical
  let r : V → V → Prop := WellOrderingRel
  refine ⟨⟨fun u v ↦ if s(u, v) ∈ M ∧ r u v then δ else 0, fun u v ↦ ?_⟩, ?_, ?_⟩
  · split_ifs
    · exact hδ
    · exact le_rfl
  · intro u v huv hne
    rcases trichotomous_of r u v with hlt | rfl | hgt
    · left
      have hnot : ¬ r v u := fun hvu ↦ irrefl_of r u (trans_of r hlt hvu)
      simp [huv, hlt, hnot, Sym2.eq_swap]
    · exact absurd rfl hne
    · right
      have hnot : ¬ r u v := fun huv' ↦ irrefl_of r v (trans_of r hgt huv')
      simp [huv, hgt, hnot, Sym2.eq_swap]
  · intro u v h
    rcases h with hnot | rfl
    · simp [hnot]
    · have hirr : ¬ r u u := irrefl_of r u
      simp [hirr]

/-- Any oriented matching demand for a matching `M` at weight `δ ≥ 0` has incoming and outgoing
load at most `δ` at every vertex. -/
lemma isCapBounded_of_isMatchingDemand [Fintype V] {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsEdgeMatching G M) {δ : ℝ} (hδ : 0 ≤ δ) {D : Demand V}
    (hD : IsMatchingDemand M δ D) :
    D.IsCapBounded (fun _ ↦ δ) := by
  classical
  intro v
  have hbound : ∀ (f : V → ℝ), (∀ u, 0 ≤ f u) →
      (∀ u, 0 < f u → s(u, v) ∈ M ∧ f u ≤ δ) → ∑ u : V, f u ≤ δ := by
    intro f hf hpos
    by_cases hex : ∃ u : V, 0 < f u
    · obtain ⟨u₀, hu₀⟩ := hex
      have hzero : ∀ u : V, u ≠ u₀ → f u = 0 := by
        intro u hne
        by_contra hnz
        have hlt : 0 < f u := lt_of_le_of_ne (hf u) (Ne.symm hnz)
        have heq : s(u, v) = s(u₀, v) :=
          hM.eq_of_mem_of_mem (hpos u hlt).1 (hpos u₀ hu₀).1
            (Sym2.mem_mk_right u v) (Sym2.mem_mk_right u₀ v)
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, h2⟩
        · exact hne rfl
        · have hmem' : s(v, v) ∈ G.edgeSet := by
            have h0 := hM.1 (hpos u₀ hu₀).1
            rwa [← h2] at h0
          exact G.loopless.irrefl v hmem'
      rw [Finset.sum_eq_single u₀ (fun u _ hne ↦ hzero u hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact (hpos u₀ hu₀).2
    · push Not at hex
      have h0 : ∑ u : V, f u = 0 :=
        Finset.sum_eq_zero fun u _ ↦ le_antisymm (hex u) (hf u)
      linarith
  constructor
  · refine hbound (fun u ↦ D.val u v) (fun u ↦ D.nonneg u v) fun u hpos ↦ ?_
    by_cases hmem : s(u, v) ∈ M
    · have hne : u ≠ v := fun heq ↦ G.loopless.irrefl u (by subst heq; exact hM.1 hmem)
      rcases hD.1 u v hmem hne with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨hmem, h1.le⟩
      · linarith
    · exfalso; linarith [hD.2 u v (Or.inl hmem)]
  · refine hbound (fun u ↦ D.val v u) (fun u ↦ D.nonneg v u) fun u hpos ↦ ?_
    by_cases hmem : s(v, u) ∈ M
    · have hne : v ≠ u := fun heq ↦ G.loopless.irrefl v (by subst heq; exact hM.1 hmem)
      have hmem' : s(u, v) ∈ M := by rwa [Sym2.eq_swap]
      rcases hD.1 v u hmem hne with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨hmem', h1.le⟩
      · linarith
    · exfalso; linarith [hD.2 v u (Or.inl hmem)]

/-! ### 5. Length-Constrained Cuts, Expanders, and Linked Expander Decompositions -/

/-- An `L`-length moving cut of `G`: assigns to each edge `e ∈ E(G)` a step count
`steps e ∈ {0, 1, ..., L}`, representing `C(e) = steps e / L ∈ {0, 1/L, ..., 1}`
(`main.tex:316-318`). -/
@[ext]
structure MovingCut (G : SimpleGraph V) (L : ℕ) where
  /-- Numerator `k ∈ {0, ..., L}` with `C(e) = k / L`. -/
  steps : Sym2 V → ℕ
  /-- Each step count is at most `L`. -/
  le_L : ∀ e, steps e ≤ L
  /-- Edges outside `G` receive cut value `0`. -/
  support_subset : ∀ e, steps e ≠ 0 → e ∈ G.edgeSet

namespace MovingCut

attribute [nolint defsWithUnderscore] steps

/-- The real value `C(e) = steps e / L ∈ [0, 1]` of an `L`-length moving cut. -/
@[nolint defsWithUnderscore]
noncomputable def val {G : SimpleGraph V} {L : ℕ} (C : MovingCut G L) (e : Sym2 V) : ℝ :=
  (C.steps e : ℝ) / (L : ℝ)

/-- Support `{e | C(e) > 0}` of a moving cut. -/
@[nolint defsWithUnderscore]
def support {G : SimpleGraph V} {L : ℕ} (C : MovingCut G L) : Set (Sym2 V) :=
  {e | C.steps e ≠ 0}

/-- A moving cut is pure if every edge has `C(e) ∈ {0, 1}` (`main.tex:317`). -/
@[nolint defsWithUnderscore]
def IsPure {G : SimpleGraph V} {L : ℕ} (C : MovingCut G L) : Prop :=
  ∀ e, C.steps e = 0 ∨ C.steps e = L

/-- The zero moving cut. -/
@[nolint defsWithUnderscore]
def zero (G : SimpleGraph V) (L : ℕ) : MovingCut G L where
  steps := fun _ ↦ 0
  le_L := fun _ ↦ Nat.zero_le L
  support_subset := fun _ h ↦ absurd rfl h

/-- Construct a pure `L`-length moving cut from an edge subset `S ⊆ G.edgeSet`. -/
@[nolint defsWithUnderscore]
noncomputable def ofPureSet (G : SimpleGraph V) (L : ℕ) (S : Set (Sym2 V))
    (hS : S ⊆ G.edgeSet) : MovingCut G L where
  steps := by
    classical
    exact fun e ↦ if e ∈ S then L else 0
  le_L := by
    classical
    intro e; split_ifs <;> omega
  support_subset := by
    classical
    intro e he
    split_ifs at he with h
    · exact hS h
    · exact absurd rfl he

/-- `ofPureSet` always produces a pure moving cut. -/
lemma isPure_ofPureSet (G : SimpleGraph V) (L : ℕ) (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) :
    (ofPureSet G L S hS).IsPure := by
  classical
  intro e
  simp only [ofPureSet]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- When `1 ≤ L`, the support of `ofPureSet G L S hS` is `S`. -/
lemma support_ofPureSet {G : SimpleGraph V} {L : ℕ} (hL : 1 ≤ L)
    (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) :
    (ofPureSet G L S hS).support = S := by
  classical
  ext e
  simp only [support, Set.mem_ofPred_eq, ofPureSet]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ by omega⟩
  · exact ⟨fun hne ↦ absurd rfl hne, fun he ↦ absurd he h⟩

/-- The size `|C| = ∑_{e ∈ E(G)} C(e)` of a moving cut (`main.tex:317`). -/
@[nolint defsWithUnderscore]
noncomputable def size [Fintype V] {G : SimpleGraph V} {L : ℕ} (C : MovingCut G L) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, C.val e

/-- Vertex cut load `C(v) = ∑_{e ∋ v} C(e)` (`main.tex:392`). -/
@[nolint defsWithUnderscore]
noncomputable def vertexLoad [Fintype V] {G : SimpleGraph V} {L : ℕ}
    (C : MovingCut G L) (v : V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, if v ∈ e then C.val e else 0

/-- Cut values are nonnegative. -/
lemma val_nonneg {G : SimpleGraph V} {L : ℕ} (C : MovingCut G L) (e : Sym2 V) :
    0 ≤ C.val e :=
  div_nonneg (Nat.cast_nonneg (C.steps e)) (Nat.cast_nonneg L)

/-- Cut values are at most `1` when `1 ≤ L`. -/
lemma val_le_one {G : SimpleGraph V} {L : ℕ} (hL : 1 ≤ L) (C : MovingCut G L) (e : Sym2 V) :
    C.val e ≤ 1 := by
  unfold val
  rw [div_le_one (by exact_mod_cast (by omega : 0 < L))]
  exact Nat.cast_le.mpr (C.le_L e)

/-- Cut size is nonnegative. -/
lemma size_nonneg [Fintype V] {G : SimpleGraph V} {L : ℕ} (C : MovingCut G L) :
    0 ≤ C.size := by
  classical
  exact Finset.sum_nonneg fun e _ ↦ C.val_nonneg e

/-- For a pure cut with `1 ≤ L`, `C.size` equals the cardinality of its support finset. -/
lemma size_ofPureSet [Fintype V] {G : SimpleGraph V} {L : ℕ} (hL : 1 ≤ L)
    (S : Finset (Sym2 V)) (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet) :
    (ofPureSet G L (S : Set (Sym2 V)) hS).size = (S.card : ℝ) := by
  classical
  have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hsub : S ⊆ G.edgeFinset := fun e he ↦ G.mem_edgeFinset.mpr (hS he)
  unfold size val ofPureSet
  simp only [Finset.mem_coe]
  calc ∑ e ∈ G.edgeFinset, ((if e ∈ S then L else 0 : ℕ) : ℝ) / (L : ℝ)
      = ∑ e ∈ G.edgeFinset, if e ∈ S then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs
        · exact div_self hLpos
        · simp
    _ = ∑ e ∈ S, (1 : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    _ = (S.card : ℝ) := by simp

/-- Value formula `C.val e = (C.steps e : ℝ) / L`. -/
lemma val_eq {G : SimpleGraph V} {L : ℕ} (C : MovingCut G L) (e : Sym2 V) :
    C.val e = (C.steps e : ℝ) / (L : ℝ) := by rfl

/-- Membership in `MovingCut.support`. -/
lemma mem_support_iff {G : SimpleGraph V} {L : ℕ} {C : MovingCut G L} {e : Sym2 V} :
    e ∈ C.support ↔ C.steps e ≠ 0 := Iff.rfl

/-- Characterization of `MovingCut.IsPure`. -/
lemma isPure_iff {G : SimpleGraph V} {L : ℕ} {C : MovingCut G L} :
    C.IsPure ↔ ∀ e, C.steps e = 0 ∨ C.steps e = L := Iff.rfl

/-- Sum formula for `MovingCut.size`. -/
lemma size_eq_sum [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}
    (C : MovingCut G L) :
    C.size = ∑ e ∈ G.edgeFinset, C.val e := by
  classical
  unfold size
  refine Finset.sum_congr (by ext e; simp [SimpleGraph.mem_edgeFinset]) fun e _ ↦
    (rfl : C.val e = C.val e)

/-- Sum formula for `MovingCut.vertexLoad`. -/
lemma vertexLoad_eq_sum [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} (C : MovingCut G L) (v : V) :
    C.vertexLoad v = ∑ e ∈ G.edgeFinset, if v ∈ e then C.val e else 0 := by
  classical
  unfold vertexLoad
  refine Finset.sum_congr (by ext e; simp [SimpleGraph.mem_edgeFinset]) fun e _ ↦ ?_
  split_ifs
  · exact (rfl : C.val e = C.val e)
  · rfl

end MovingCut

/-- Edge lengths of `G - C` for a general (non-pure) `L`-length moving cut `C`:
`l_{G - C}(e) = l_G(e) + L * C(e)` (`main.tex:322`). -/
@[nolint defsWithUnderscore]
noncomputable def applyCutLen {G : SimpleGraph V} {L : ℕ}
    (len : Sym2 V → ℝ) (C : MovingCut G L) (e : Sym2 V) : ℝ :=
  len e + (L : ℝ) * C.val e

/-- Formula for `applyCutLen`. -/
lemma applyCutLen_eq {G : SimpleGraph V} {L : ℕ}
    (len : Sym2 V → ℝ) (C : MovingCut G L) (e : Sym2 V) :
    applyCutLen len C e = len e + (L : ℝ) * C.val e := by rfl

/-- Shortest-path distance in `G - C` (`main.tex:321-323`): if `C` is pure, edges in `C.support`
are deleted; otherwise edge lengths increase by `L * C(e)`. -/
@[nolint defsWithUnderscore]
noncomputable def cutDist (G : SimpleGraph V) (len : Sym2 V → ℝ) (L : ℕ)
    (C : MovingCut G L) (u v : V) : ℝ≥0∞ := by
  classical
  exact if C.IsPure then wdist (G.deleteEdges C.support) len u v
    else wdist G (applyCutLen len C) u v

/-- For a pure cut `C` on a graph with strictly positive edge lengths, `L`-separation in
`G.deleteEdges C.support` agrees with `L`-separation under edge-length increase
`applyCutLen len C`. -/
lemma ofReal_lt_cutDist_iff_applyCutLen [Finite V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 < len e) {L : ℕ} (hL : 1 ≤ L) (C : MovingCut G L) (u v : V) :
    ENNReal.ofReal (L : ℝ) < cutDist G len L C u v ↔
      ENNReal.ofReal (L : ℝ) < wdist G (applyCutLen len C) u v := by
  classical
  have hlen0 : ∀ e ∈ G.edgeSet, 0 ≤ len e := fun e he ↦ (hlen e he).le
  have hlenC0 : ∀ e ∈ G.edgeSet, 0 ≤ applyCutLen len C e := fun e he ↦
    add_nonneg (hlen0 e he) (mul_nonneg (Nat.cast_nonneg _) (C.val_nonneg e))
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  unfold cutDist
  split_ifs with hpure
  · have hlenDel0 : ∀ e ∈ (G.deleteEdges C.support).edgeSet, 0 ≤ len e := fun e he ↦
      hlen0 e ((SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)) he)
    rw [ofReal_lt_wdist_iff hlenDel0 hL0, ofReal_lt_wdist_iff hlenC0 hL0]
    constructor
    · intro h p
      by_cases hhit : ∃ e ∈ p.1.edges, e ∈ C.support
      · obtain ⟨e, he_p, he_supp⟩ := hhit
        have hstep : C.steps e = L := by
          rcases hpure e with h0 | hL'
          · exact absurd h0 he_supp
          · exact hL'
        have hval : (L : ℝ) * C.val e = (L : ℝ) := by
          simp [MovingCut.val, hstep, mul_div_cancel₀ _ hLpos]
        have heG : e ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he_p
        have he_gt : (L : ℝ) < applyCutLen len C e := by
          unfold applyCutLen; linarith [hlen e heG]
        have hle_sum : applyCutLen len C e ≤ walkLen (applyCutLen len C) p.1 := by
          rw [walkLen_eq_sum_edges]
          exact List.single_le_sum (fun x hx ↦ by
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
            exact hlenC0 e' (SimpleGraph.Walk.edges_subset_edgeSet p.1 he'))
            (applyCutLen len C e) (List.mem_map_of_mem he_p)
        exact lt_of_lt_of_le he_gt hle_sum
      · push Not at hhit
        have htr : ∀ e ∈ p.1.edges, e ∉ C.support := hhit
        let q : (G.deleteEdges C.support).Walk u v :=
          p.1.toDeleteEdges C.support (fun e he ↦ htr e he)
        have hq_path : q.IsPath := by
          simp [q]
        have hlen_eq : walkLen (applyCutLen len C) p.1 = walkLen len q := by
          rw [walkLen_eq_sum_edges, walkLen_eq_sum_edges]
          have hedges : q.edges = p.1.edges := by simp [q]
          rw [hedges]
          congr 1
          refine List.map_congr_left fun e he ↦ ?_
          have h0 : C.steps e = 0 := by
            by_contra hnz
            exact htr e he hnz
          simp [applyCutLen, MovingCut.val, h0]
        rw [hlen_eq]
        exact h ⟨q, hq_path⟩
    · intro h p
      let q : G.Walk u v := p.1.mapLe (SimpleGraph.deleteEdges_le C.support)
      have hq_path : q.IsPath := p.2.mapLe (SimpleGraph.deleteEdges_le C.support)
      have hlen_eq : walkLen (applyCutLen len C) q = walkLen len p.1 := by
        rw [walkLen_eq_sum_edges, walkLen_eq_sum_edges]
        have hedges : q.edges = p.1.edges := by simp [q, SimpleGraph.Walk.mapLe]
        rw [hedges]
        congr 1
        refine List.map_congr_left fun e he ↦ ?_
        have heDel : e ∈ (G.deleteEdges C.support).edgeSet :=
          SimpleGraph.Walk.edges_subset_edgeSet p.1 he
        rw [SimpleGraph.edgeSet_deleteEdges] at heDel
        have h0 : C.steps e = 0 := by
          by_contra hnz
          exact heDel.2 hnz
        simp [applyCutLen, MovingCut.val, h0]
      rw [← hlen_eq]
      exact h ⟨q, hq_path⟩
  · rfl

/-- The amount `sep_L(C, D)` of `L`-length separated demand (`main.tex:330-333`). -/
@[nolint defsWithUnderscore]
noncomputable def sepDemand [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℕ) (C : MovingCut G L) (D : Demand V) : ℝ := by
  classical
  exact ∑ u : V, ∑ v : V, if ENNReal.ofReal (L : ℝ) < cutDist G len L C u v then D.val u v else 0

/-- `sepDemand` is nonnegative. -/
lemma sepDemand_nonneg [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℕ) (C : MovingCut G L) (D : Demand V) :
    0 ≤ sepDemand G len L C D := by
  classical
  unfold sepDemand
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  by_cases h : ENNReal.ofReal (L : ℝ) < cutDist G len L C u v
  · simp only [h, ↓reduceIte]; exact D.nonneg u v
  · simp only [h, ↓reduceIte]; exact le_rfl

/-- `sepDemand` is at most the total demand size `D.size`. -/
lemma sepDemand_le_size [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℕ) (C : MovingCut G L) (D : Demand V) :
    sepDemand G len L C D ≤ D.size := by
  classical
  unfold sepDemand Demand.size
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases h : ENNReal.ofReal (L : ℝ) < cutDist G len L C u v
  · simp only [h, ↓reduceIte]; exact le_rfl
  · simp only [h, ↓reduceIte]; exact D.nonneg u v

/-- The `L`-length sparsity `spars_L(C, D) = |C| / sep_L(C, D)` of cut `C` for demand `D`
(`main.tex:336-339`). -/
@[nolint defsWithUnderscore]
noncomputable def cutSparsity [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℕ) (C : MovingCut G L) (D : Demand V) : ℝ :=
  C.size / sepDemand G len L C D

/-- `(G, len)` with vertex capacity function `cap` is an `(h, s)`-length `φ`-expander if every
`(h * s)`-length cut `C` and every `h`-length `cap`-bounded demand `D` with positive separation
satisfies `φ ≤ spars_{h*s}(C, D)` (`main.tex:342-358`). -/
@[nolint defsWithUnderscore]
def IsCapLengthExpander [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (cap : V → ℝ) (h s : ℕ) (φ : ℝ) : Prop :=
  ∀ (C : MovingCut G (h * s)) (D : Demand V),
    D.IsCapBounded cap → D.IsHLength G len (h : ℝ) →
      0 < sepDemand G len (h * s) C D → φ ≤ cutSparsity G len (h * s) C D

/-- Equivalent product characterization of `IsCapLengthExpander` avoiding division. -/
lemma isCapLengthExpander_iff_mul [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {cap : V → ℝ} {h s : ℕ} {φ : ℝ} :
    IsCapLengthExpander G len cap h s φ ↔
      ∀ (C : MovingCut G (h * s)) (D : Demand V),
        D.IsCapBounded cap → D.IsHLength G len (h : ℝ) →
          φ * sepDemand G len (h * s) C D ≤ C.size := by
  constructor
  · intro hexp C D hcap hlen
    rcases lt_or_eq_of_le (sepDemand_nonneg G len (h * s) C D) with hpos | hzero
    · have hle := hexp C D hcap hlen hpos
      exact (le_div_iff₀ hpos).mp hle
    · rw [← hzero, mul_zero]
      exact C.size_nonneg
  · intro hmul C D hcap hlen hpos
    exact (le_div_iff₀ hpos).mpr (hmul C D hcap hlen)

/-- Standard `(h, s)`-length `φ`-expander on `(G, len)` (`main.tex:356-358`): vertex capacities
equal vertex degrees `deg_G(v)`. -/
@[nolint defsWithUnderscore]
def IsLengthExpander [Fintype V] (G : SimpleGraph V)
    (len : Sym2 V → ℝ) (h s : ℕ) (φ : ℝ) : Prop :=
  IsCapLengthExpander G len (fun v ↦ ((G.neighborSet v).ncard : ℝ)) h s φ

/-- Vertex degree in `G + L^ℓ_C - C` for a pure cut `C`: remaining non-loop degree plus
`ℓ * C(v)` added self-loops (`main.tex:391-393`). -/
@[nolint defsWithUnderscore]
noncomputable def linkedDegree [Fintype V] (G : SimpleGraph V) (L : ℕ)
    (C : MovingCut G L) (ℓ : ℝ) (v : V) : ℝ :=
  (((G.deleteEdges C.support).neighborSet v).ncard : ℝ) + ℓ * C.vertexLoad v

/-- For a pure cut `C` with `1 ≤ L`, the cut load `C(v)` plus the surviving degree in
`G - C` equals `deg_G(v)`. -/
lemma ncard_deleteEdges_add_vertexLoad [Fintype V] (G : SimpleGraph V)
    {L : ℕ} (hL : 1 ≤ L) {C : MovingCut G L} (hpure : C.IsPure) (v : V) :
    (((G.deleteEdges C.support).neighborSet v).ncard : ℝ) + C.vertexLoad v =
      ((G.neighborSet v).ncard : ℝ) := by
  classical
  have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hinc_eq : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      ((H.neighborSet v).ncard : ℝ) = ∑ e ∈ H.edgeFinset, if v ∈ e then (1 : ℝ) else 0 := by
    intro H _
    rw [ncard_neighborSet_eq_degree H v, ← H.card_incidenceFinset_eq_degree v]
    have hfilt : H.incidenceFinset v = H.edgeFinset.filter (fun e ↦ v ∈ e) := by
      ext e
      simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
        Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rw [hfilt, Finset.sum_boole]
  rw [hinc_eq (G.deleteEdges C.support), hinc_eq G]
  unfold MovingCut.vertexLoad
  have hdel : ∑ e ∈ (G.deleteEdges C.support).edgeFinset, (if v ∈ e then (1 : ℝ) else 0) =
      ∑ e ∈ G.edgeFinset, if e ∉ C.support then (if v ∈ e then (1 : ℝ) else 0) else 0 := by
    rw [← Finset.sum_filter (s := G.edgeFinset) (p := fun e ↦ e ∉ C.support)]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
  rw [hdel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases hpure e with h0 | hL'
  · have hns : e ∉ C.support := by simp [MovingCut.support, h0]
    simp [hns, MovingCut.val, h0]
  · have hs : e ∈ C.support := by simp [MovingCut.support, hL']; omega
    simp [hs, MovingCut.val, hL', div_self hLpos]

/-- A pure `ℓ`-linked `(h, s)`-length `φ`-expander decomposition of `(G, len)` with cut slack `κ`
(`main.tex:396-398`): a pure `(h * s)`-length cut `C` with `|C| ≤ κ * φ * |E(G)|` such that
`G + L^ℓ_C - C` is an `(h, s)`-length `φ`-expander. -/
@[nolint defsWithUnderscore]
def IsPureLinkedExpanderDecomp [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (h s : ℕ) (φ ℓ κ : ℝ) (C : MovingCut G (h * s)) : Prop :=
  C.IsPure ∧
  C.size ≤ κ * φ * (G.edgeSet.ncard : ℝ) ∧
  IsCapLengthExpander (G.deleteEdges C.support) len (linkedDegree G (h * s) C ℓ) h s φ

/-- Sum formula for `sepDemand`. -/
lemma sepDemand_eq_sum [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℕ) (C : MovingCut G L) (D : Demand V)
    [∀ u v, Decidable (ENNReal.ofReal (L : ℝ) < cutDist G len L C u v)] :
    sepDemand G len L C D =
      ∑ u : V, ∑ v : V,
        if ENNReal.ofReal (L : ℝ) < cutDist G len L C u v then D.val u v else 0 := by
  classical
  unfold sepDemand
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : ENNReal.ofReal (L : ℝ) < cutDist G len L C u v
  · rw [show (if ENNReal.ofReal (L : ℝ) < cutDist G len L C u v then D.val u v else 0) =
        D.val u v by simp only [h, ↓reduceIte]]
    simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- Formula for `cutSparsity`. -/
lemma cutSparsity_eq [Fintype V] (G : SimpleGraph V) (len : Sym2 V → ℝ)
    (L : ℕ) (C : MovingCut G L) (D : Demand V) :
    cutSparsity G len L C D = C.size / sepDemand G len L C D := by rfl

/-- Characterization of `IsCapLengthExpander`. -/
lemma isCapLengthExpander_iff [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {cap : V → ℝ} {h s : ℕ} {φ : ℝ} :
    IsCapLengthExpander G len cap h s φ ↔
      ∀ (C : MovingCut G (h * s)) (D : Demand V),
        D.IsCapBounded cap → D.IsHLength G len (h : ℝ) →
          0 < sepDemand G len (h * s) C D → φ ≤ cutSparsity G len (h * s) C D := by rfl

/-- Characterization of `IsLengthExpander`. -/
lemma isLengthExpander_iff [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {h s : ℕ} {φ : ℝ} :
    IsLengthExpander G len h s φ ↔
      IsCapLengthExpander G len (fun v ↦ ((G.neighborSet v).ncard : ℝ)) h s φ := Iff.rfl

/-- Formula for `linkedDegree`. -/
lemma linkedDegree_eq [Fintype V] (G : SimpleGraph V) (L : ℕ)
    (C : MovingCut G L) (ℓ : ℝ) (v : V) :
    linkedDegree G L C ℓ v =
      (((G.deleteEdges C.support).neighborSet v).ncard : ℝ) + ℓ * C.vertexLoad v := by rfl

/-- Characterization of `IsPureLinkedExpanderDecomp`. -/
lemma isPureLinkedExpanderDecomp_iff [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {h s : ℕ} {φ ℓ κ : ℝ} {C : MovingCut G (h * s)} :
    IsPureLinkedExpanderDecomp G len h s φ ℓ κ C ↔
      C.IsPure ∧ C.size ≤ κ * φ * (G.edgeSet.ncard : ℝ) ∧
      IsCapLengthExpander (G.deleteEdges C.support) len (linkedDegree G (h * s) C ℓ) h s φ :=
  Iff.rfl

/-- Distance formula for `cutDist` when the cut `C` is pure. -/
lemma cutDist_of_isPure {G : SimpleGraph V} (len : Sym2 V → ℝ) {L : ℕ}
    {C : MovingCut G L} (hpure : C.IsPure) (u v : V) :
    cutDist G len L C u v = wdist (G.deleteEdges C.support) len u v := by
  classical
  simp [cutDist, hpure]

/-- Characterization of `IsEdgeMatching`. -/
lemma isEdgeMatching_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    IsEdgeMatching G M ↔
      M ⊆ G.edgeSet ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂) := Iff.rfl

/-- Characterization of `IsMatchingDemand`. -/
lemma isMatchingDemand_iff {M : Set (Sym2 V)} {δ : ℝ} {D : Demand V} :
    IsMatchingDemand M δ D ↔
      (∀ u v : V, s(u, v) ∈ M → u ≠ v →
        (D.val u v = δ ∧ D.val v u = 0) ∨ (D.val u v = 0 ∧ D.val v u = δ)) ∧
      (∀ u v : V, (s(u, v) ∉ M ∨ u = v) → D.val u v = 0) := Iff.rfl

/-- Characterization of `IsMatchingRoutable`. -/
lemma isMatchingRoutable_iff [Fintype V] {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {M : Set (Sym2 V)} {δ η h : ℝ} :
    IsMatchingRoutable G len M δ η h ↔
      ∀ D : Demand V, IsMatchingDemand M δ D → IsRoutable G len D η h := Iff.rfl

/-- Characterization of `IsPGSequence`. -/
lemma isPGSequence_iff {t : ℕ} {seq : List (Set (Sym2 V))} :
    IsPGSequence t seq ↔
      ∀ i : Fin seq.length,
        IsEdgeMatching (⊤ : SimpleGraph V) (seq.get i) ∧
        ∀ u v : V, s(u, v) ∈ seq.get i → (t : ℕ∞) < (prefixGraph seq i.1).edist u v := Iff.rfl

/-- Characterization of `IsPGGraph`. -/
lemma isPGGraph_iff {t : ℕ} {G : SimpleGraph V} :
    IsPGGraph t G ↔ ∃ seq : List (Set (Sym2 V)), IsPGSequence t seq ∧ unionGraph seq = G :=
  Iff.rfl

/-- Characterization of `IsParallelGreedyOutput`. -/
lemma isParallelGreedyOutput_iff {G H : SimpleGraph V} {t : ℕ} :
    IsParallelGreedyOutput G t H ↔
      H ≤ G ∧ IsPGGraph t H ∧ ∀ e ∈ G.edgeSet, ¬ IsUnspannedEdge G H t e := Iff.rfl

/-- Characterization of `IsUnspannedEdgeSet`. -/
lemma isUnspannedEdgeSet_iff {G H : SimpleGraph V} {t : ℕ} {Ehat : Set (Sym2 V)} :
    IsUnspannedEdgeSet G H t Ehat ↔ ∀ e ∈ Ehat, IsUnspannedEdge G H t e := Iff.rfl

/-- Cut value formula for `MovingCut.ofPureSet` when `1 ≤ L`. -/
lemma MovingCut.val_ofPureSet {G : SimpleGraph V} {L : ℕ} (hL : 1 ≤ L)
    (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) (e : Sym2 V) [Decidable (e ∈ S)] :
    (MovingCut.ofPureSet G L S hS).val e = if e ∈ S then 1 else 0 := by
  classical
  have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  unfold MovingCut.val MovingCut.ofPureSet
  dsimp only
  split_ifs
  · exact div_self hLpos
  · simp

/-- Zero self-distance for `cutDist`. -/
@[simp]
lemma cutDist_self {G : SimpleGraph V} (len : Sym2 V → ℝ) {L : ℕ}
    (C : MovingCut G L) (u : V) :
    cutDist G len L C u u = 0 := by
  classical
  by_cases hpure : C.IsPure <;> simp [cutDist, hpure]

/-- Symmetry of `cutDist`. -/
lemma cutDist_comm {G : SimpleGraph V} (len : Sym2 V → ℝ) {L : ℕ}
    (C : MovingCut G L) (u v : V) :
    cutDist G len L C u v = cutDist G len L C v u := by
  classical
  by_cases hpure : C.IsPure <;> simp [cutDist, hpure, wdist_comm]

/-- Triangle inequality for `cutDist` under nonnegative edge lengths. -/
lemma cutDist_triangle {G : SimpleGraph V} {len : Sym2 V → ℝ}
    (hlen : ∀ e ∈ G.edgeSet, 0 ≤ len e) {L : ℕ} (C : MovingCut G L) (u v w : V) :
    cutDist G len L C u w ≤ cutDist G len L C u v + cutDist G len L C v w := by
  classical
  unfold cutDist
  split_ifs
  · exact wdist_triangle (fun e he ↦
      hlen e ((SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le C.support)) he)) u v w
  · exact wdist_triangle (fun e he ↦ by
      rw [applyCutLen_eq]
      exact add_nonneg (hlen e he) (mul_nonneg (Nat.cast_nonneg _) (C.val_nonneg e))) u v w

/-- `cutDist` is bounded above by distance after deleting `C.support`. -/
lemma cutDist_le_wdist_deleteEdges {G : SimpleGraph V} {len : Sym2 V → ℝ}
    {L : ℕ} (C : MovingCut G L) (u x : V) :
    cutDist G len L C u x ≤ wdist (G.deleteEdges C.support) len u x := by
  classical
  unfold cutDist
  split_ifs
  · exact le_rfl
  · refine le_iInf fun p ↦ ?_
    let q : G.Walk u x := p.mapLe (SimpleGraph.deleteEdges_le C.support)
    have hlen_eq : walkLen (applyCutLen len C) q = walkLen len p := by
      rw [walkLen_eq_sum_edges, walkLen_eq_sum_edges]
      have hedges : q.edges = p.edges := by simp [q, SimpleGraph.Walk.mapLe]
      rw [hedges]
      congr 1
      refine List.map_congr_left fun e he ↦ ?_
      have heDel : e ∈ (G.deleteEdges C.support).edgeSet :=
        SimpleGraph.Walk.edges_subset_edgeSet p he
      rw [SimpleGraph.edgeSet_deleteEdges] at heDel
      have h0 : C.steps e = 0 := by
        by_contra hnz
        exact heDel.2 hnz
      simp [applyCutLen_eq, MovingCut.val_eq, h0]
    rw [← hlen_eq]
    exact wdist_le_walkLen (applyCutLen len C) q

/-- Definition formula for `arboricity`. -/
lemma arboricity_eq_sInf (G : SimpleGraph V) :
    arboricity G =
      sInf {k : ℕ | ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)} := by
  unfold arboricity; rfl

end Papers.arxiv_2304_08892
