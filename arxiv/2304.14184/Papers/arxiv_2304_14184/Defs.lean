module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith

/-!
# Weighted Graphs, Replacement Distances, Spanners, RPCs, and Lemma 1

Core mathematical definitions and weighted shortest-path API for the formalization of
*Compact Distance Oracles with Large Sensitivity and Low Stretch* (`arXiv:2304.14184`),
covering Preliminaries (`main.tex:431-499`), replacement path coverings (`main.tex:517-527`),
and Lemma 1 (`lem:spanner_proxy`, `main.tex:584-591`, proof `main.tex:1039-1050`).

## Main definitions

* `Papers.arxiv_2304_14184.IsPosWeight`: symmetric strictly positive real edge weights on a
  `SimpleGraph V`.
* `Papers.arxiv_2304_14184.HasPolyWeights`: polynomial-size edge-weight range hypothesis.
* `Papers.arxiv_2304_14184.walkWeight`, `wdist`, `IsShortestPath`, `HasHopDiameter`:
  weighted walk lengths, extended-nonnegative-real graph distances (`ℝ≥0∞`, with `⊤` for
  disconnected pairs), shortest paths, and hop diameter.
* `Papers.arxiv_2304_14184.deleteEdgeSet`, `rdist`, `IsReplacementPath`: edge-failure graph
  `G - F`, replacement distance `d_{G-F}(s, t)`, and replacement paths.
* `Papers.arxiv_2304_14184.IsWeightedSpanner`, `IsDistanceOracle`,
  `IsCompatibleSpannerOracle`, `IsRPC`, `IsFDSO`: weighted spanners, distance oracles,
  spanner-oracle compatibility, `(L, f)`-replacement path coverings, and `f`-DSOs.

## Main results

* `Papers.arxiv_2304_14184.exists_minHop_isShortestPath`: every connected pair in a finite
  positively weighted graph admits a minimum-hop shortest simple path.
* `Papers.arxiv_2304_14184.isPath_of_isShortestPath`: under positive edge weights, every
  shortest walk is a simple path.
* `Papers.arxiv_2304_14184.lemma_spanner_proxy`: Lemma 1 (`lem:spanner_proxy`,
  `main.tex:584-591`), showing that if `F ∩ E(S_i) = ∅` then
  `d(s, t, F) ≤ D_i(s, t) ≤ (2k - 1) d_{G_i}(s, t)`.
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u

section CoreDefs

variable {V : Type u}

/-- A symmetric edge-weight function `w : V → V → ℝ≥0` that is strictly positive on every edge
of `G`. -/
structure IsPosWeight (G : SimpleGraph V) (w : V → V → ℝ≥0) : Prop where
  /-- Edge weights are undirected (symmetric in their endpoints). -/
  symm : ∀ u v, w u v = w v u
  /-- Every edge of `G` has strictly positive weight. -/
  pos : ∀ ⦃u v⦄, G.Adj u v → 0 < w u v

/-- A subgraph of a positively weighted graph inherits positive weights. -/
theorem IsPosWeight.mono {H G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) (hHG : H ≤ G) : IsPosWeight H w where
  symm := hw.symm
  pos := fun _ _ hadj ↦ hw.pos (hHG hadj)

/-- Polynomial edge weights (`main.tex:360-366, 436-437`): the set of edge weights of `G` has
cardinality at most `C * (|V| + 1) ^ c` for constants `C, c`. -/
def HasPolyWeights [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ≥0) (C c : ℕ) : Prop :=
  ∃ 𝒲 : Finset ℝ≥0, 𝒲.card ≤ C * (Fintype.card V + 1) ^ c ∧
    ∀ ⦃u v⦄, G.Adj u v → w u v ∈ 𝒲

/-- Characterization of `HasPolyWeights`. -/
theorem hasPolyWeights_iff [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ≥0} {C c : ℕ} :
    HasPolyWeights G w C c ↔
      ∃ 𝒲 : Finset ℝ≥0, 𝒲.card ≤ C * (Fintype.card V + 1) ^ c ∧
        ∀ ⦃u v⦄, G.Adj u v → w u v ∈ 𝒲 := Iff.rfl

/-- The total weight `|P| = ∑_{e ∈ E(P)} w(e)` of a walk `p` in `G` (`main.tex:443`). -/
@[expose] def walkWeight {G : SimpleGraph V} (w : V → V → ℝ≥0) :
    ∀ {u v : V}, G.Walk u v → ℝ≥0
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w u v + walkWeight w p

@[simp]
theorem walkWeight_nil {G : SimpleGraph V} (w : V → V → ℝ≥0) (u : V) :
    walkWeight w (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp]
theorem walkWeight_cons {G : SimpleGraph V} (w : V → V → ℝ≥0) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    walkWeight w (SimpleGraph.Walk.cons h p) = w u v + walkWeight w p := rfl

/-- Walk weight is additive under walk concatenation (`P ∘ Q`). -/
theorem walkWeight_append {G : SimpleGraph V} (w : V → V → ℝ≥0) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Walk weight is invariant under reversing a walk when weights are symmetric. -/
theorem walkWeight_reverse {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hsym : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkWeight_append, ih]
    simp [hsym, add_comm]

/-- Mapping a walk along a subgraph inclusion preserves walk weight. -/
theorem walkWeight_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ≥0)
    {u v : V} (p : H.Walk u v) :
    walkWeight w (p.mapLe hHG) = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [SimpleGraph.Walk.mapLe, ih]

/-- Any non-empty walk in a positively weighted graph has strictly positive weight. -/
theorem walkWeight_pos_of_length_pos {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {u v : V} {p : G.Walk u v} (hlen : 0 < p.length) :
    0 < walkWeight w p := by
  cases p with
  | nil => simp at hlen
  | cons h p =>
    exact lt_of_lt_of_le (hw.pos h) le_self_add

/-- A walk of zero weight in a positively weighted graph has length zero. -/
theorem length_eq_zero_of_walkWeight_eq_zero {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {u v : V} {p : G.Walk u v} (h0 : walkWeight w p = 0) :
    p.length = 0 := by
  by_contra hne
  have hpos := walkWeight_pos_of_length_pos hw (Nat.pos_of_ne_zero hne)
  exact (ne_of_gt hpos) h0

/-- Weighted distance `d_G(u, v) ∈ ℝ≥0∞` (`main.tex:448-450`), equal to the infimum of walk
weights and `⊤` (`+∞`) when `u` and `v` are disconnected. -/
noncomputable def wdist (G : SimpleGraph V) (w : V → V → ℝ≥0) (u v : V) : ℝ≥0∞ :=
  ⨅ (p : G.Walk u v), (walkWeight w p : ℝ≥0∞)

/-- Every walk weight upper-bounds the weighted distance. -/
theorem wdist_le_walkWeight {G : SimpleGraph V} (w : V → V → ℝ≥0) {u v : V}
    (p : G.Walk u v) : wdist G w u v ≤ (walkWeight w p : ℝ≥0∞) :=
  iInf_le (fun q : G.Walk u v ↦ (walkWeight w q : ℝ≥0∞)) p

/-- Weighted distance from a vertex to itself is `0`. -/
@[simp]
theorem wdist_self (G : SimpleGraph V) (w : V → V → ℝ≥0) (u : V) :
    wdist G w u u = 0 :=
  le_antisymm (by simpa using wdist_le_walkWeight w (SimpleGraph.Walk.nil : G.Walk u u))
    zero_le

/-- Weighted distance is bounded above by the weight of a single edge. -/
theorem wdist_le_weight_of_adj {G : SimpleGraph V} (w : V → V → ℝ≥0) {u v : V}
    (h : G.Adj u v) : wdist G w u v ≤ (w u v : ℝ≥0∞) := by
  have := wdist_le_walkWeight w (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa using this

/-- Weighted distance is symmetric when edge weights are symmetric. -/
theorem wdist_comm {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hsym : ∀ x y, w x y = w y x) (u v : V) :
    wdist G w u v = wdist G w v u := by
  apply le_antisymm
  · refine le_iInf fun p ↦ ?_
    calc wdist G w u v ≤ (walkWeight w p.reverse : ℝ≥0∞) := wdist_le_walkWeight w p.reverse
      _ = (walkWeight w p : ℝ≥0∞) := by rw [walkWeight_reverse hsym]
  · refine le_iInf fun p ↦ ?_
    calc wdist G w v u ≤ (walkWeight w p.reverse : ℝ≥0∞) := wdist_le_walkWeight w p.reverse
      _ = (walkWeight w p : ℝ≥0∞) := by rw [walkWeight_reverse hsym]

/-- Triangle inequality for weighted distances (`ℝ≥0∞`). -/
theorem wdist_triangle (G : SimpleGraph V) (w : V → V → ℝ≥0) (u v z : V) :
    wdist G w u z ≤ wdist G w u v + wdist G w v z := by
  have h1 : wdist G w u v = ⨅ (p : G.Walk u v), (walkWeight w p : ℝ≥0∞) := rfl
  have h2 : wdist G w v z = ⨅ (q : G.Walk v z), (walkWeight w q : ℝ≥0∞) := rfl
  rw [h1, h2, ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  calc wdist G w u z ≤ (walkWeight w (p.append q) : ℝ≥0∞) :=
        wdist_le_walkWeight w (p.append q)
    _ = (walkWeight w p : ℝ≥0∞) + (walkWeight w q : ℝ≥0∞) := by
        rw [walkWeight_append, ENNReal.coe_add]

/-- Subgraph antitonicity: adding edges cannot increase weighted distances. -/
theorem wdist_anti {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ≥0) (u v : V) :
    wdist G w u v ≤ wdist H w u v := by
  refine le_iInf fun p ↦ ?_
  calc wdist G w u v ≤ (walkWeight w (p.mapLe hHG) : ℝ≥0∞) :=
        wdist_le_walkWeight w (p.mapLe hHG)
    _ = (walkWeight w p : ℝ≥0∞) := by rw [walkWeight_mapLe]

/-- `wdist G w u v = ⊤` if and only if `u` and `v` are not reachable in `G`. -/
theorem wdist_eq_top_iff_not_reachable (G : SimpleGraph V) (w : V → V → ℝ≥0) (u v : V) :
    wdist G w u v = ⊤ ↔ ¬ G.Reachable u v := by
  constructor
  · intro htop hreach
    obtain ⟨p⟩ := hreach
    have hle := wdist_le_walkWeight w p
    rw [htop] at hle
    exact (ENNReal.coe_ne_top (r := walkWeight w p)) (top_le_iff.mp hle)
  · intro hnot
    have : IsEmpty (G.Walk u v) := ⟨fun p ↦ hnot ⟨p⟩⟩
    simp [wdist]

/-- `wdist G w u v < ⊤` if and only if `u` and `v` are reachable in `G`. -/
theorem wdist_lt_top_iff_reachable (G : SimpleGraph V) (w : V → V → ℝ≥0) (u v : V) :
    wdist G w u v < ⊤ ↔ G.Reachable u v := by
  rw [lt_top_iff_ne_top, not_iff_comm, wdist_eq_top_iff_not_reachable]

/-- Predicate asserting that `p` is a shortest `u`-`v`-walk in `(G, w)`. -/
def IsShortestPath (G : SimpleGraph V) (w : V → V → ℝ≥0) {u v : V} (p : G.Walk u v) : Prop :=
  (walkWeight w p : ℝ≥0∞) = wdist G w u v

/-- Characterization of `IsShortestPath`. -/
theorem isShortestPath_iff {G : SimpleGraph V} {w : V → V → ℝ≥0} {u v : V} {p : G.Walk u v} :
    IsShortestPath G w p ↔ (walkWeight w p : ℝ≥0∞) = wdist G w u v := Iff.rfl

/-- The empty walk is always a shortest path. -/
theorem isShortestPath_nil (G : SimpleGraph V) (w : V → V → ℝ≥0) (u : V) :
    IsShortestPath G w (SimpleGraph.Walk.nil : G.Walk u u) := by
  simp [IsShortestPath]

/-- `IsShortestPath` is preserved under `Walk.copy`. -/
theorem isShortestPath_copy {G : SimpleGraph V} {w : V → V → ℝ≥0} {u v u' v' : V}
    {p : G.Walk u v} (hu : u = u') (hv : v = v') (hp : IsShortestPath G w p) :
    IsShortestPath G w (p.copy hu hv) := by
  subst hu; subst hv; exact hp

/-- A walk is a shortest path iff its weight is `≤` the weight of every walk with the same
endpoints. -/
theorem isShortestPath_iff_le_all {G : SimpleGraph V} {w : V → V → ℝ≥0} {u v : V}
    {p : G.Walk u v} :
    IsShortestPath G w p ↔ ∀ q : G.Walk u v, walkWeight w p ≤ walkWeight w q := by
  constructor
  · intro hp q
    have hle : (walkWeight w p : ℝ≥0∞) ≤ (walkWeight w q : ℝ≥0∞) := by
      rw [hp]; exact wdist_le_walkWeight w q
    exact ENNReal.coe_le_coe.mp hle
  · intro hall
    apply le_antisymm
    · exact le_iInf fun q ↦ ENNReal.coe_le_coe.mpr (hall q)
    · exact wdist_le_walkWeight w p

/-- Every prefix and suffix of a shortest path is a shortest path. -/
theorem isShortestPath_of_append {G : SimpleGraph V} {w : V → V → ℝ≥0} {u v z : V}
    {p : G.Walk u v} {q : G.Walk v z} (hpq : IsShortestPath G w (p.append q)) :
    IsShortestPath G w p ∧ IsShortestPath G w q := by
  rw [isShortestPath_iff_le_all] at hpq
  refine ⟨isShortestPath_iff_le_all.mpr fun p' ↦ ?_, isShortestPath_iff_le_all.mpr fun q' ↦ ?_⟩
  · have h := hpq (p'.append q)
    rw [walkWeight_append, walkWeight_append] at h
    exact le_of_add_le_add_right h
  · have h := hpq (p.append q')
    rw [walkWeight_append, walkWeight_append] at h
    exact le_of_add_le_add_left h

/-- Reversing a shortest path yields a shortest path when weights are symmetric. -/
theorem isShortestPath_reverse {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hsym : ∀ x y, w x y = w y x) {u v : V} {p : G.Walk u v} (hp : IsShortestPath G w p) :
    IsShortestPath G w p.reverse := by
  rw [IsShortestPath, walkWeight_reverse hsym, hp, wdist_comm hsym]

/-- Removing cycles from a walk via `bypass` never increases walk weight, and strictly decreases
weight if the walk is not a simple path under positive weights. -/
theorem walkWeight_takeUntil_add_dropUntil {G : SimpleGraph V} [DecidableEq V]
    (w : V → V → ℝ≥0) {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support) :
    walkWeight w (p.takeUntil x hx) + walkWeight w (p.dropUntil x hx) = walkWeight w p := by
  rw [← walkWeight_append, SimpleGraph.Walk.take_spec]

/-- Every walk contains a simple path with the same endpoints whose weight is at most the walk's
weight, and strictly less if the walk is not already a simple path (under positive weights). -/
theorem exists_isPath_walkWeight_le {G : SimpleGraph V} {w : V → V → ℝ≥0}
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ walkWeight w q ≤ walkWeight w p ∧ q.length ≤ p.length ∧
      q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  classical
  induction hlen : p.length using Nat.strong_induction_on generalizing u p with
  | ind n ih =>
    by_cases hp : p.IsPath
    · exact ⟨p, hp, le_rfl, hlen.le, fun _ hx ↦ hx, fun _ he ↦ he⟩
    · cases p with
      | nil => exact absurd SimpleGraph.Walk.IsPath.nil hp
      | cons hadj p' =>
        by_cases hu : u ∈ p'.support
        · let q := p'.dropUntil u hu
          have hqlen : q.length < (SimpleGraph.Walk.cons hadj p').length := by
            have hle : q.length ≤ p'.length := SimpleGraph.Walk.length_dropUntil_le_length p' hu
            simp only [SimpleGraph.Walk.length_cons]
            omega
          obtain ⟨r, hrp, hrw, hrl, hrs, hre⟩ := ih q.length (by omega) q rfl
          have hqw : walkWeight w q ≤ walkWeight w p' := by
            have hsum := walkWeight_takeUntil_add_dropUntil w p' hu
            calc walkWeight w q ≤ walkWeight w (p'.takeUntil u hu) + walkWeight w q :=
                  le_add_self
              _ = walkWeight w p' := hsum
          refine ⟨r, hrp, ?_, by omega, ?_, ?_⟩
          · calc walkWeight w r ≤ walkWeight w q := hrw
              _ ≤ walkWeight w p' := hqw
              _ ≤ w u _ + walkWeight w p' := le_add_self
          · intro x hx
            have h1 := hrs hx
            have h2 := SimpleGraph.Walk.support_dropUntil_subset_support p' hu h1
            exact List.mem_cons_of_mem u h2
          · intro e he
            have h1 := hre he
            have h2 : e ∈ p'.edges := by
              have hspec := SimpleGraph.Walk.take_spec p' hu
              have : p'.edges = (p'.takeUntil u hu).edges ++ q.edges := by
                rw [← SimpleGraph.Walk.edges_append, hspec]
              rw [this]
              exact List.mem_append_right _ h1
            exact List.mem_cons_of_mem _ h2
        · have hp'len : p'.length < n := by
            rw [← hlen]; simp
          obtain ⟨r, hrp, hrw, hrl, hrs, hre⟩ := ih p'.length hp'len p' rfl
          have hne : u ∉ r.support := fun h ↦ hu (hrs h)
          refine ⟨SimpleGraph.Walk.cons hadj r, hrp.cons hne, ?_, ?_, ?_, ?_⟩
          · exact add_le_add_right hrw (w u _)
          · simp only [SimpleGraph.Walk.length_cons]; omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem u (hrs hx')
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hre he')

/-- Under strictly positive edge weights, every shortest walk is automatically a simple path. -/
theorem isPath_of_isShortestPath {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {u v : V} {p : G.Walk u v} (hp : IsShortestPath G w p) :
    p.IsPath := by
  classical
  by_contra hnot
  induction hlen : p.length using Nat.strong_induction_on generalizing u p with
  | ind n ih =>
    cases p with
    | nil => exact hnot SimpleGraph.Walk.IsPath.nil
    | cons hadj p' =>
      by_cases hu : u ∈ p'.support
      · let q := p'.dropUntil u hu
        have hqw : walkWeight w q ≤ walkWeight w p' := by
          have hsum := walkWeight_takeUntil_add_dropUntil w p' hu
          calc walkWeight w q ≤ walkWeight w (p'.takeUntil u hu) + walkWeight w q := le_add_self
            _ = walkWeight w p' := hsum
        have hlt : walkWeight w q < walkWeight w (SimpleGraph.Walk.cons hadj p') := by
          rw [walkWeight_cons]
          exact lt_of_le_of_lt hqw (lt_add_of_pos_left _ (hw.pos hadj))
        have hmin := (isShortestPath_iff_le_all.mp hp) q
        exact not_lt_of_ge hmin hlt
      · have hp'short : IsShortestPath G w p' := by
          have hcons : SimpleGraph.Walk.cons hadj p' =
              (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append p' := rfl
          rw [hcons] at hp
          exact (isShortestPath_of_append hp).2
        have hp'not : ¬ p'.IsPath := fun h ↦ hnot (h.cons hu)
        exact ih p'.length (by rw [← hlen]; simp) hp'short hp'not rfl

/-- On a finite graph with positive edge weights, every reachable pair admits a minimum-hop
shortest simple path (i.e., a shortest path with the fewest edges among all shortest paths). -/
theorem exists_minHop_isShortestPath [Finite V] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {u v : V} (hreach : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ IsShortestPath G w p ∧
      ∀ q : G.Walk u v, IsShortestPath G w q → p.length ≤ q.length := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Set ℝ≥0 := {r | ∃ p : G.Path u v, walkWeight w p.1 = r}
  have hSfin : S.Finite := (Set.finite_range fun p : G.Path u v ↦ walkWeight w p.1).subset
    (by rintro r ⟨p, rfl⟩; exact ⟨p, rfl⟩)
  obtain ⟨p₀⟩ := hreach
  obtain ⟨p₁, hp₁, _, _, _, _⟩ := exists_isPath_walkWeight_le (w := w) p₀
  have hSne : S.Nonempty := ⟨walkWeight w p₁, ⟨⟨p₁, hp₁⟩, rfl⟩⟩
  obtain ⟨rmin, hrmin_mem, hrmin_le⟩ := hSfin.exists_minimalFor id S hSne
  have hmin_all : ∀ q : G.Walk u v, rmin ≤ walkWeight w q := by
    intro q
    obtain ⟨q', hq'p, hq'w, _, _, _⟩ := exists_isPath_walkWeight_le (w := w) q
    have hmem : walkWeight w q' ∈ S := ⟨⟨q', hq'p⟩, rfl⟩
    by_contra hlt
    push Not at hlt
    have hlt' : walkWeight w q' < rmin := lt_of_le_of_lt hq'w hlt
    have hge := hrmin_le hmem (le_of_lt hlt')
    exact not_lt_of_ge hge hlt'
  have hLne : {l : ℕ | ∃ p : G.Walk u v, IsShortestPath G w p ∧ p.length = l}.Nonempty := by
    obtain ⟨⟨p, hp⟩, hpw⟩ := hrmin_mem
    refine ⟨p.length, p, ?_, rfl⟩
    rw [isShortestPath_iff_le_all]
    intro q
    rw [hpw]
    exact hmin_all q
  let lmin := Nat.find hLne
  obtain ⟨p, hpshort, hplen⟩ := Nat.find_spec hLne
  refine ⟨p, isPath_of_isShortestPath hw hpshort, hpshort, fun q hq ↦ ?_⟩
  rw [hplen]
  exact Nat.find_min' hLne ⟨q, hq, rfl⟩

/-- Every reachable pair in a finite positively weighted graph admits a shortest path. -/
theorem exists_isShortestPath [Finite V] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {u v : V} (hreach : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ IsShortestPath G w p := by
  obtain ⟨p, hp, hs, _⟩ := exists_minHop_isShortestPath hw hreach
  exact ⟨p, hp, hs⟩

/-- A positively weighted graph has hop diameter at most `D` if every shortest path between
any pair of vertices has at most `D` edges (`main.tex:453-454`). -/
def HasHopDiameter (G : SimpleGraph V) (w : V → V → ℝ≥0) (D : ℕ) : Prop :=
  ∀ u v (p : G.Walk u v), IsShortestPath G w p → p.length ≤ D

/-- Characterization of `HasHopDiameter`. -/
theorem hasHopDiameter_iff {G : SimpleGraph V} {w : V → V → ℝ≥0} {D : ℕ} :
    HasHopDiameter G w D ↔ ∀ u v (p : G.Walk u v), IsShortestPath G w p → p.length ≤ D :=
  Iff.rfl

/-- The graph `G - F` obtained by deleting a finite set of edges `F` from `G` (`main.tex:465`). -/
@[expose] def deleteEdgeSet (G : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges (F : Set (Sym2 V))

/-- Deleting edges produces a subgraph of `G`. -/
theorem deleteEdgeSet_le (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    deleteEdgeSet G F ≤ G :=
  SimpleGraph.deleteEdges_le _

/-- Characterization of adjacency in `G - F`. -/
theorem deleteEdgeSet_adj {G : SimpleGraph V} {F : Finset (Sym2 V)} {u v : V} :
    (deleteEdgeSet G F).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ F := by
  simp [deleteEdgeSet, SimpleGraph.deleteEdges_adj]

/-- A subgraph `H ≤ G` whose edge set is disjoint from `F` is a subgraph of `G - F`. -/
theorem le_deleteEdgeSet_of_disjoint {H G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hHG : H ≤ G) (hdisj : ∀ e ∈ F, e ∉ H.edgeSet) :
    H ≤ deleteEdgeSet G F := by
  intro u v huv
  rw [deleteEdgeSet_adj]
  refine ⟨hHG huv, fun hmem ↦ hdisj s(u, v) hmem huv⟩

/-- Replacement distance `d(s, t, F) = d_{G-F}(s, t)` (`main.tex:468`). -/
noncomputable def rdist (G : SimpleGraph V) (w : V → V → ℝ≥0) (s t : V)
    (F : Finset (Sym2 V)) : ℝ≥0∞ :=
  wdist (deleteEdgeSet G F) w s t

/-- Characterization of `rdist` as `wdist` in `deleteEdgeSet G F`. -/
theorem rdist_eq_wdist (G : SimpleGraph V) (w : V → V → ℝ≥0) (s t : V) (F : Finset (Sym2 V)) :
    rdist G w s t F = wdist (deleteEdgeSet G F) w s t := by rfl

/-- A replacement path `P(s, t, F)` is a shortest `s`-`t`-path in `G - F` (`main.tex:466-467`). -/
def IsReplacementPath (G : SimpleGraph V) (w : V → V → ℝ≥0) (F : Finset (Sym2 V))
    {s t : V} (p : (deleteEdgeSet G F).Walk s t) : Prop :=
  IsShortestPath (deleteEdgeSet G F) w p

/-- Characterization of `IsReplacementPath`. -/
theorem isReplacementPath_iff {G : SimpleGraph V} {w : V → V → ℝ≥0} {F : Finset (Sym2 V)}
    {s t : V} {p : (deleteEdgeSet G F).Walk s t} :
    IsReplacementPath G w F p ↔ IsShortestPath (deleteEdgeSet G F) w p := Iff.rfl

/-- If `H ≤ G` avoids all failing edges in `F`, then `d(s, t, F) ≤ d_H(s, t)`. -/
theorem rdist_le_wdist_of_disjoint {H G : SimpleGraph V} {w : V → V → ℝ≥0}
    {F : Finset (Sym2 V)} (hHG : H ≤ G) (hdisj : ∀ e ∈ F, e ∉ H.edgeSet) (s t : V) :
    rdist G w s t F ≤ wdist H w s t :=
  wdist_anti (le_deleteEdgeSet_of_disjoint hHG hdisj) w s t

/-- A subgraph `S ≤ G` is a weighted `σ`-spanner of `(G, w)` (`main.tex:459-462`) if
`d_G(s, t) ≤ d_S(s, t) ≤ σ · d_G(s, t)` for all `s, t ∈ V`. -/
def IsWeightedSpanner (G : SimpleGraph V) (w : V → V → ℝ≥0) (σ : ℝ≥0∞)
    (S : SimpleGraph V) : Prop :=
  S ≤ G ∧ ∀ s t : V, wdist G w s t ≤ wdist S w s t ∧ wdist S w s t ≤ σ * wdist G w s t

/-- Characterization of `IsWeightedSpanner`. -/
theorem isWeightedSpanner_iff {G S : SimpleGraph V} {w : V → V → ℝ≥0} {σ : ℝ≥0∞} :
    IsWeightedSpanner G w σ S ↔
      S ≤ G ∧ ∀ s t : V, wdist G w s t ≤ wdist S w s t ∧ wdist S w s t ≤ σ * wdist G w s t :=
  Iff.rfl

/-- A `σ`-approximate distance oracle `D : V → V → ℝ≥0∞` for `(G, w)` (`main.tex:334-335`). -/
def IsDistanceOracle (G : SimpleGraph V) (w : V → V → ℝ≥0) (σ : ℝ≥0∞)
    (D : V → V → ℝ≥0∞) : Prop :=
  ∀ s t : V, wdist G w s t ≤ D s t ∧ D s t ≤ σ * wdist G w s t

/-- Characterization of `IsDistanceOracle`. -/
theorem isDistanceOracle_iff {G : SimpleGraph V} {w : V → V → ℝ≥0} {σ : ℝ≥0∞}
    {D : V → V → ℝ≥0∞} :
    IsDistanceOracle G w σ D ↔
      ∀ s t : V, wdist G w s t ≤ D s t ∧ D s t ≤ σ * wdist G w s t := Iff.rfl

/-- A spanner `S` and distance oracle `D` for `(G, w)` are compatible with stretch `σ`
(`main.tex:551-553, 596-597, 1040-1047`) if `S ≤ G`, `d_S(s, t) ≤ D(s, t)`, and
`D(s, t) ≤ σ · d_G(s, t)` for all `s, t ∈ V`. -/
def IsCompatibleSpannerOracle (G : SimpleGraph V) (w : V → V → ℝ≥0) (σ : ℝ≥0∞)
    (S : SimpleGraph V) (D : V → V → ℝ≥0∞) : Prop :=
  S ≤ G ∧ ∀ s t : V, wdist S w s t ≤ D s t ∧ D s t ≤ σ * wdist G w s t

/-- Characterization of `IsCompatibleSpannerOracle`. -/
theorem isCompatibleSpannerOracle_iff {G S : SimpleGraph V} {w : V → V → ℝ≥0} {σ : ℝ≥0∞}
    {D : V → V → ℝ≥0∞} :
    IsCompatibleSpannerOracle G w σ S D ↔
      S ≤ G ∧ ∀ s t : V, wdist S w s t ≤ D s t ∧ D s t ≤ σ * wdist G w s t := Iff.rfl

/-- Every compatible spanner-oracle pair gives a valid `σ`-approximate distance oracle and
`σ`-spanner for `(G, w)`. -/
theorem IsCompatibleSpannerOracle.isDistanceOracle {G S : SimpleGraph V} {w : V → V → ℝ≥0}
    {σ : ℝ≥0∞} {D : V → V → ℝ≥0∞} (h : IsCompatibleSpannerOracle G w σ S D) :
    IsDistanceOracle G w σ D := fun s t ↦
  ⟨(wdist_anti h.1 w s t).trans (h.2 s t).1, (h.2 s t).2⟩

/-- Every compatible spanner-oracle pair makes `S` a weighted `σ`-spanner of `(G, w)`. -/
theorem IsCompatibleSpannerOracle.isWeightedSpanner {G S : SimpleGraph V} {w : V → V → ℝ≥0}
    {σ : ℝ≥0∞} {D : V → V → ℝ≥0∞} (h : IsCompatibleSpannerOracle G w σ S D) :
    IsWeightedSpanner G w σ S :=
  ⟨h.1, fun s t ↦ ⟨wdist_anti h.1 w s t, (h.2 s t).1.trans (h.2 s t).2⟩⟩

/-- An `(L, f)`-replacement path covering (`(L, f)`-RPC, `main.tex:517-523`): a family
`𝒢 : ι → SimpleGraph V` of spanning subgraphs of `G` such that for every `s, t ∈ V` and
`F ⊆ E` with `|F| ≤ f`, whenever there is a replacement path in `G - F` with at most `L` edges,
some `𝒢 i` avoids `F` and achieves `d_{𝒢 i}(s, t) = d(s, t, F)`. -/
def IsRPC {ι : Type*} (G : SimpleGraph V) (w : V → V → ℝ≥0) (L f : ℕ)
    (𝒢 : ι → SimpleGraph V) : Prop :=
  (∀ i, 𝒢 i ≤ G) ∧
    ∀ (s t : V) (F : Finset (Sym2 V)), F.card ≤ f →
      (∃ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p ∧ p.length ≤ L) →
      ∃ i : ι, (∀ e ∈ F, e ∉ (𝒢 i).edgeSet) ∧ wdist (𝒢 i) w s t = rdist G w s t F

/-- Characterization of `IsRPC`. -/
theorem isRPC_iff {ι : Type*} {G : SimpleGraph V} {w : V → V → ℝ≥0} {L f : ℕ}
    {𝒢 : ι → SimpleGraph V} :
    IsRPC G w L f 𝒢 ↔
      (∀ i, 𝒢 i ≤ G) ∧
        ∀ (s t : V) (F : Finset (Sym2 V)), F.card ≤ f →
          (∃ p : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F p ∧ p.length ≤ L) →
          ∃ i : ι, (∀ e ∈ F, e ∉ (𝒢 i).edgeSet) ∧ wdist (𝒢 i) w s t = rdist G w s t F :=
  Iff.rfl

/-- An `f`-edge fault-tolerant distance sensitivity oracle (`f`-DSO) with stretch `σ`
(`main.tex:469-474`). -/
def IsFDSO (G : SimpleGraph V) (w : V → V → ℝ≥0) (f : ℕ) (σ : ℝ≥0∞)
    (query : V → V → Finset (Sym2 V) → ℝ≥0∞) : Prop :=
  ∀ (s t : V) (F : Finset (Sym2 V)), F.card ≤ f →
    rdist G w s t F ≤ query s t F ∧ query s t F ≤ σ * rdist G w s t F

/-- Characterization of `IsFDSO`. -/
theorem isFDSO_iff {G : SimpleGraph V} {w : V → V → ℝ≥0} {f : ℕ} {σ : ℝ≥0∞}
    {query : V → V → Finset (Sym2 V) → ℝ≥0∞} :
    IsFDSO G w f σ query ↔
      ∀ (s t : V) (F : Finset (Sym2 V)), F.card ≤ f →
        rdist G w s t F ≤ query s t F ∧ query s t F ≤ σ * rdist G w s t F := Iff.rfl

/-- **Lemma 1** (`lem:spanner_proxy`, `main.tex:584-591`, proof `main.tex:1039-1050`):
Let `G_i ≤ G` be a subgraph, `S_i` its associated spanner, and `D_i` its `(2k - 1)`-approximate
distance oracle compatible with `S_i`. For any vertices `s, t ∈ V` and edge set `F` (in
particular any `F` with `|F| ≤ f`), if `F ∩ E(S_i) = ∅`, then
`d(s, t, F) ≤ D_i(s, t) ≤ (2k - 1) · d_{G_i}(s, t)`. -/
theorem lemma_spanner_proxy {G Gi Si : SimpleGraph V} {w : V → V → ℝ≥0} {k : ℕ}
    {Di : V → V → ℝ≥0∞} (hGi : Gi ≤ G)
    (hcomp : IsCompatibleSpannerOracle Gi w ((2 * k - 1 : ℕ) : ℝ≥0∞) Si Di)
    (s t : V) (F : Finset (Sym2 V))
    (hdisj : ∀ e ∈ F, e ∉ Si.edgeSet) :
    rdist G w s t F ≤ Di s t ∧ Di s t ≤ ((2 * k - 1 : ℕ) : ℝ≥0∞) * wdist Gi w s t := by
  have hSi_le_G : Si ≤ G := hcomp.1.trans hGi
  refine ⟨?_, (hcomp.2 s t).2⟩
  exact (rdist_le_wdist_of_disjoint hSi_le_G hdisj s t).trans (hcomp.2 s t).1

end CoreDefs

end Papers.arxiv_2304_14184
