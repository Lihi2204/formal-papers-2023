module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Planar Directed Steiner Tree

This module establishes the foundational graph-theoretic and optimization definitions for
Friggstad and Mousavi's $O(\log k)$-approximation for Planar Directed Steiner Tree and
$O(R + \log k)$-approximation for Multi-Rooted Planar Directed Steiner Tree
(`arXiv:2302.04747`, Sections 1--2).

Input graphs are finite directed multigraphs represented by `Cslib.Complexity.Graph`
(`vertices : List ℕ`, `edges : List (ℕ × ℕ)`), directly supporting parallel directed edges created
during separator contractions as well as topological planarity via
`Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding` (proved equivalent to genus-zero rotation
systems via `CslibFrontier`).

## Main definitions

* `Papers.arxiv_2302_04747.ValidGraph`: every edge endpoint is declared in `G.vertices`.
* `Papers.arxiv_2302_04747.IsPlanar`: existence of a planar polygonal embedding in `ℂ`.
* `Papers.arxiv_2302_04747.IsDiwalk`, `Papers.arxiv_2302_04747.IsDipath`,
  `Papers.arxiv_2302_04747.Reachable`: directed walks, simple dipaths, and reachability.
* `Papers.arxiv_2302_04747.walkCost`, `Papers.arxiv_2302_04747.dist`,
  `Papers.arxiv_2302_04747.distFromSet`: edge-cost shortest-dipath distances.
* `Papers.arxiv_2302_04747.PartialArborescence`,
  `Papers.arxiv_2302_04747.IsBFSArborescence`: partial and shortest-path arborescences.
* `Papers.arxiv_2302_04747.MRDSTInstance`, `Papers.arxiv_2302_04747.DSTInstance`,
  `Papers.arxiv_2302_04747.NodeWeightedMRDSTInstance`: single-rooted, multi-rooted, and
  node-weighted Directed Steiner Tree instances, feasibility, and optimal costs.

## Main results

* `Papers.arxiv_2302_04747.isPlanar_iff_exists_numericalGenusZero`: topological planarity is
  equivalent to admitting a genus-zero rotation system.
* `Papers.arxiv_2302_04747.exists_isDipath_le_cost_of_isDiwalk`: loop erasure on directed walks
  produces a simple dipath of no greater cost.
* `Papers.arxiv_2302_04747.exists_min_dipath_of_reachable`: shortest-dipath distances are
  attained by simple dipaths.
* `Papers.arxiv_2302_04747.exists_feasible_branching_le_cost`: every feasible MR-DST solution
  contains a feasible branching (in-degree at most `1`, fewer than `|V|` edges) of no greater cost.
* `Papers.arxiv_2302_04747.NodeWeightedMRDSTInstance.optCost_toEdgeWeighted`: exact
  graph-preserving cost equivalence between node-weighted and edge-weighted planar MR-DST.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph

/-! ### Valid Multidigraphs and Topological Planarity -/

/-- A listed multigraph `G` is valid if both endpoints of every edge are declared in
`G.vertices`. -/
def ValidGraph (G : Graph) : Prop :=
  ∀ v ∈ G.incidenceVertices, v ∈ G.vertices

/-- Characterization of `ValidGraph` directly in terms of edge pairs. -/
theorem validGraph_iff (G : Graph) :
    ValidGraph G ↔ ∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  constructor
  · intro h e he
    refine ⟨h e.1 ?_, h e.2 ?_⟩
    · exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
    · exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
  · intro h v hv
    obtain ⟨e, he, hve⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
    rcases hve with rfl | rfl
    · exact (h e he).1
    · exact (h e he).2

/-- A valid multigraph declares every vertex in its incidence list. -/
theorem ValidGraph.incidence_sub {G : Graph} (hG : ValidGraph G) :
    ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := hG

/-- Construct `ValidGraph G` from endpoint declaration on the incidence list. -/
theorem ValidGraph.of_incidence_sub {G : Graph}
    (h : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) : ValidGraph G := h

/-- A valid multigraph declares both endpoints of any indexed edge. -/
theorem ValidGraph.endpoints_mem {G : Graph} (hG : ValidGraph G) (e : Fin G.edges.length) :
    (G.edges[e]).1 ∈ G.vertices ∧ (G.edges[e]).2 ∈ G.vertices :=
  (validGraph_iff G).mp hG _ (List.getElem_mem e.isLt)

/-- Topological planarity of a listed multigraph `G`: existence of a planar polygonal embedding
in `ℂ`. -/
def IsPlanar (G : Graph) : Prop :=
  ∃ D : PolygonalDrawing G, D.IsEmbedding

/-- A valid multigraph is topologically planar if and only if it admits a genus-zero rotation
system. -/
theorem isPlanar_iff_exists_numericalGenusZero {G : Graph} (hG : ValidGraph G) :
    IsPlanar G ↔ ∃ r : RotationSystem G, r.NumericalGenusZero :=
  (RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing hG).symm

/-- The deduplicated finite vertex set of a listed multigraph `G`. -/
def vertexFinset (G : Graph) : Finset ℕ :=
  G.vertices.toFinset

@[simp]
theorem mem_vertexFinset {G : Graph} {v : ℕ} : v ∈ vertexFinset G ↔ v ∈ G.vertices :=
  List.mem_toFinset

/-! ### Directed Walks, Simple Dipaths, and Reachability -/

/-- `IsDiwalk G F u v p` asserts that the edge sequence `p` forms a directed walk in `G` from `u`
to `v` using only edges in `F`. -/
def IsDiwalk (G : Graph) (F : Finset (Fin G.edges.length)) :
    ℕ → ℕ → List (Fin G.edges.length) → Prop
  | u, v, [] => u = v
  | u, v, e :: es => e ∈ F ∧ (G.edges[e]).1 = u ∧ IsDiwalk G F (G.edges[e]).2 v es

@[simp]
theorem isDiwalk_nil {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ} :
    IsDiwalk G F u v [] ↔ u = v := Iff.rfl

@[simp]
theorem isDiwalk_cons {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {e : Fin G.edges.length} {es : List (Fin G.edges.length)} :
    IsDiwalk G F u v (e :: es) ↔
      e ∈ F ∧ (G.edges[e]).1 = u ∧ IsDiwalk G F (G.edges[e]).2 v es := Iff.rfl

/-- Concatenation of two directed walks. -/
theorem IsDiwalk.append {G : Graph} {F : Finset (Fin G.edges.length)} {u v w : ℕ}
    {p q : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) (hq : IsDiwalk G F v w q) :
    IsDiwalk G F u w (p ++ q) := by
  induction p generalizing u with
  | nil =>
    subst hp
    exact hq
  | cons e es ih =>
    rcases hp with ⟨he, hsrc, hrest⟩
    exact ⟨he, hsrc, ih hrest⟩

/-- Monotonicity of directed walks under enlarging the allowed edge set. -/
theorem IsDiwalk.mono {G : Graph} {F₁ F₂ : Finset (Fin G.edges.length)} (hsub : F₁ ⊆ F₂)
    {u v : ℕ} {p : List (Fin G.edges.length)} (hp : IsDiwalk G F₁ u v p) :
    IsDiwalk G F₂ u v p := by
  induction p generalizing u with
  | nil => exact hp
  | cons e es ih =>
    rcases hp with ⟨he, hsrc, hrest⟩
    exact ⟨hsub he, hsrc, ih hrest⟩

/-- Every edge appearing in a directed walk belongs to the allowed edge set `F`. -/
theorem IsDiwalk.mem_edges {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) {e : Fin G.edges.length}
    (he : e ∈ p) : e ∈ F := by
  induction p generalizing u with
  | nil => cases he
  | cons a as ih =>
    rcases hp with ⟨ha, -, hrest⟩
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ha
    · exact ih hrest hmem

/-- The sequence of vertices visited by a directed walk starting at `u`. -/
def diwalkVertices (G : Graph) : ℕ → List (Fin G.edges.length) → List ℕ
  | u, [] => [u]
  | u, e :: es => u :: diwalkVertices G (G.edges[e]).2 es

@[simp]
theorem diwalkVertices_nil (G : Graph) (u : ℕ) : diwalkVertices G u [] = [u] := by
  rfl

@[simp]
theorem diwalkVertices_cons (G : Graph) (u : ℕ) (e : Fin G.edges.length)
    (es : List (Fin G.edges.length)) :
    diwalkVertices G u (e :: es) = u :: diwalkVertices G (G.edges[e]).2 es := by
  rfl

@[simp]
theorem length_diwalkVertices (G : Graph) (u : ℕ) (p : List (Fin G.edges.length)) :
    (diwalkVertices G u p).length = p.length + 1 := by
  induction p generalizing u with
  | nil => rfl
  | cons e es ih => simp [diwalkVertices, ih]

/-- The starting vertex always belongs to `diwalkVertices`. -/
theorem start_mem_diwalkVertices (G : Graph) (u : ℕ) (p : List (Fin G.edges.length)) :
    u ∈ diwalkVertices G u p := by
  cases p <;> simp [diwalkVertices]

/-- The ending vertex of a directed walk belongs to `diwalkVertices`. -/
theorem IsDiwalk.end_mem_diwalkVertices {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) :
    v ∈ diwalkVertices G u p := by
  induction p generalizing u with
  | nil =>
    subst hp
    simp [diwalkVertices]
  | cons e es ih =>
    rcases hp with ⟨-, -, hrest⟩
    exact List.mem_cons_of_mem u (ih hrest)

/-- Every vertex on a directed walk starting in `G.vertices` belongs to `G.vertices` when `G` is
valid. -/
theorem IsDiwalk.vertices_mem {G : Graph} (hG : ValidGraph G) {F : Finset (Fin G.edges.length)}
    {u v : ℕ} {p : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) (hu : u ∈ G.vertices) :
    ∀ w ∈ diwalkVertices G u p, w ∈ G.vertices := by
  induction p generalizing u with
  | nil =>
    intro w hw
    simp only [diwalkVertices, List.mem_singleton] at hw
    exact hw ▸ hu
  | cons e es ih =>
    rcases hp with ⟨-, -, hrest⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hu
    · exact ih hrest (hG.endpoints_mem e).2 w hw'

/-- Splitting a directed walk at any intermediate vertex occurring on it. -/
theorem IsDiwalk.split_at_vertex {G : Graph} {F : Finset (Fin G.edges.length)} {u v w : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) (hw : w ∈ diwalkVertices G u p) :
    ∃ p₁ p₂ : List (Fin G.edges.length),
      p = p₁ ++ p₂ ∧ IsDiwalk G F u w p₁ ∧ IsDiwalk G F w v p₂ := by
  induction p generalizing u with
  | nil =>
    simp only [diwalkVertices, List.mem_singleton] at hw
    subst hw
    exact ⟨[], [], rfl, rfl, hp⟩
  | cons e es ih =>
    rcases hp with ⟨he, hsrc, hrest⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨[], e :: es, rfl, rfl, ⟨he, hsrc, hrest⟩⟩
    · obtain ⟨p₁, p₂, heq, h1, h2⟩ := ih hrest hw'
      exact ⟨e :: p₁, p₂, by simp [heq], ⟨he, hsrc, h1⟩, h2⟩

/-- Splitting a directed walk at a strict tail vertex (one visited after the first step). -/
theorem IsDiwalk.split_at_tail_vertex {G : Graph} {F : Finset (Fin G.edges.length)} {u v w : ℕ}
    {e : Fin G.edges.length} {es : List (Fin G.edges.length)}
    (hp : IsDiwalk G F u v (e :: es)) (hw : w ∈ diwalkVertices G (G.edges[e]).2 es) :
    ∃ p₁ p₂ : List (Fin G.edges.length),
      e :: es = p₁ ++ p₂ ∧ p₁ ≠ [] ∧ IsDiwalk G F u w p₁ ∧ IsDiwalk G F w v p₂ := by
  rcases hp with ⟨he, hsrc, hrest⟩
  obtain ⟨q₁, q₂, heq, h1, h2⟩ := hrest.split_at_vertex hw
  exact ⟨e :: q₁, q₂, by simp [heq], List.cons_ne_nil _ _, ⟨he, hsrc, h1⟩, h2⟩

/-- A simple directed path (dipath) from `u` to `v` in edge set `F`: a directed walk visiting no
vertex twice. -/
def IsDipath (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ)
    (p : List (Fin G.edges.length)) : Prop :=
  IsDiwalk G F u v p ∧ (diwalkVertices G u p).Nodup

/-- A simple dipath is a directed walk. -/
theorem IsDipath.isDiwalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDipath G F u v p) : IsDiwalk G F u v p := hp.1

/-- A simple dipath visits no vertex twice. -/
theorem IsDipath.nodup_vertices {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDipath G F u v p) :
    (diwalkVertices G u p).Nodup := hp.2

/-- Construct a simple dipath from a directed walk with duplicate-free vertices. -/
theorem IsDipath.mk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hw : IsDiwalk G F u v p)
    (hnd : (diwalkVertices G u p).Nodup) : IsDipath G F u v p := ⟨hw, hnd⟩

/-- Every simple dipath has duplicate-free edge list. -/
theorem IsDipath.nodup_edges {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDipath G F u v p) : p.Nodup := by
  rcases hp with ⟨hw, hnd⟩
  induction p generalizing u with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    rcases hw with ⟨-, hsrc, hrest⟩
    rw [diwalkVertices_cons, List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, ih hrest hnd.2⟩
    intro hmem
    have hstart : u ∈ diwalkVertices G (G.edges[e]).2 es := by
      clear hnd ih
      have hgen : ∀ (w : ℕ) (l : List (Fin G.edges.length)),
          IsDiwalk G F w v l → e ∈ l → u ∈ diwalkVertices G w l := by
        intro w l hl hmem'
        induction l generalizing w with
        | nil => cases hmem'
        | cons a as ihes =>
          rcases hl with ⟨-, hasrc, harest⟩
          rcases List.mem_cons.mp hmem' with rfl | hmem''
          · rw [← hsrc, hasrc]
            exact start_mem_diwalkVertices G _ _
          · exact List.mem_cons_of_mem _ (ihes _ harest hmem'')
      exact hgen _ es hrest hmem
    exact hnd.1 hstart

/-- A simple dipath in a valid graph has length strictly less than the number of distinct vertices.
-/
theorem IsDipath.length_lt_card {G : Graph} (hG : ValidGraph G)
    {F : Finset (Fin G.edges.length)} {u v : ℕ} {p : List (Fin G.edges.length)}
    (hp : IsDipath G F u v p) (hu : u ∈ G.vertices) :
    p.length < (vertexFinset G).card := by
  have hsub : (diwalkVertices G u p).toFinset ⊆ vertexFinset G := by
    intro w hw
    exact mem_vertexFinset.mpr (hp.1.vertices_mem hG hu w (List.mem_toFinset.mp hw))
  have hcard : (diwalkVertices G u p).toFinset.card = (diwalkVertices G u p).length :=
    List.toFinset_card_of_nodup hp.2
  have hle := Finset.card_le_card hsub
  rw [hcard, length_diwalkVertices] at hle
  omega

/-- Reachability of `v` from `u` via a directed walk in `F`. -/
def Reachable (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ) : Prop :=
  ∃ p : List (Fin G.edges.length), IsDiwalk G F u v p

/-- Extract a witnessing directed walk from reachability. -/
theorem Reachable.exists_isDiwalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    (h : Reachable G F u v) : ∃ p : List (Fin G.edges.length), IsDiwalk G F u v p := h

/-- Construct reachability from a directed walk. -/
theorem Reachable.of_isDiwalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) : Reachable G F u v := ⟨p, hp⟩

/-- Reachability is reflexive. -/
theorem Reachable.refl (G : Graph) (F : Finset (Fin G.edges.length)) (u : ℕ) :
    Reachable G F u u :=
  ⟨[], rfl⟩

/-- Reachability is transitive. -/
theorem Reachable.trans {G : Graph} {F : Finset (Fin G.edges.length)} {u v w : ℕ}
    (h1 : Reachable G F u v) (h2 : Reachable G F v w) : Reachable G F u w := by
  rcases h1 with ⟨p, hp⟩
  rcases h2 with ⟨q, hq⟩
  exact ⟨p ++ q, hp.append hq⟩

/-- Reachability is monotone in the edge set. -/
theorem Reachable.mono {G : Graph} {F₁ F₂ : Finset (Fin G.edges.length)} (hsub : F₁ ⊆ F₂)
    {u v : ℕ} (h : Reachable G F₁ u v) : Reachable G F₂ u v := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, hp.mono hsub⟩

/-- A single edge gives reachability from its source to its target. -/
theorem Reachable.of_edge {G : Graph} {F : Finset (Fin G.edges.length)}
    {e : Fin G.edges.length} (he : e ∈ F) :
    Reachable G F (G.edges[e]).1 (G.edges[e]).2 :=
  ⟨[e], ⟨he, rfl, rfl⟩⟩

/-! ### Edge Costs, Walk Costs, Loop Erasure, and Shortest-Path Distances -/

/-- The cost of a subset of edges `F`. -/
def edgeSetCost {G : Graph} (c : Fin G.edges.length → ℝ)
    (F : Finset (Fin G.edges.length)) : ℝ :=
  ∑ e ∈ F, c e

/-- Sum expression for `edgeSetCost`. -/
theorem edgeSetCost_eq_sum {G : Graph} (c : Fin G.edges.length → ℝ)
    (F : Finset (Fin G.edges.length)) :
    edgeSetCost c F = ∑ e ∈ F, c e := by rfl

/-- Edge-set cost of the empty edge set is zero. -/
@[simp]
theorem edgeSetCost_empty {G : Graph} (c : Fin G.edges.length → ℝ) :
    edgeSetCost c ∅ = 0 := by
  simp [edgeSetCost]

/-- Edge-set cost of a disjoint union is the sum of costs. -/
theorem edgeSetCost_union_of_disjoint {G : Graph} (c : Fin G.edges.length → ℝ)
    {F₁ F₂ : Finset (Fin G.edges.length)} (hdisj : Disjoint F₁ F₂) :
    edgeSetCost c (F₁ ∪ F₂) = edgeSetCost c F₁ + edgeSetCost c F₂ :=
  Finset.sum_union hdisj

/-- The cost of a directed walk `p` (sum of edge costs along `p`). -/
def walkCost {G : Graph} (c : Fin G.edges.length → ℝ) (p : List (Fin G.edges.length)) : ℝ :=
  (p.map c).sum

@[simp]
theorem walkCost_nil {G : Graph} (c : Fin G.edges.length → ℝ) : walkCost c [] = 0 := by
  rfl

@[simp]
theorem walkCost_cons {G : Graph} (c : Fin G.edges.length → ℝ) (e : Fin G.edges.length)
    (es : List (Fin G.edges.length)) :
    walkCost c (e :: es) = c e + walkCost c es := by
  rfl

@[simp]
theorem walkCost_append {G : Graph} (c : Fin G.edges.length → ℝ)
    (p q : List (Fin G.edges.length)) :
    walkCost c (p ++ q) = walkCost c p + walkCost c q := by
  simp [walkCost]

/-- Walk cost is non-negative when all edge costs are non-negative. -/
theorem walkCost_nonneg {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    (p : List (Fin G.edges.length)) : 0 ≤ walkCost c p := by
  induction p with
  | nil => simp
  | cons e es ih =>
    rw [walkCost_cons]
    linarith [hc e]

/-- Edge-set cost is non-negative when all edge costs are non-negative. -/
theorem edgeSetCost_nonneg {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    (F : Finset (Fin G.edges.length)) : 0 ≤ edgeSetCost c F :=
  Finset.sum_nonneg fun e _ => hc e

/-- Edge-set cost is monotone under inclusion for non-negative costs. -/
theorem edgeSetCost_mono {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    {F₁ F₂ : Finset (Fin G.edges.length)} (hsub : F₁ ⊆ F₂) :
    edgeSetCost c F₁ ≤ edgeSetCost c F₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hc e

/-- Edge-set cost of a union is at most the sum of edge-set costs for non-negative costs. -/
theorem edgeSetCost_union_le {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    (F₁ F₂ : Finset (Fin G.edges.length)) :
    edgeSetCost c (F₁ ∪ F₂) ≤ edgeSetCost c F₁ + edgeSetCost c F₂ := by
  classical
  have h := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := c)
  have hinter : 0 ≤ ∑ e ∈ F₁ ∩ F₂, c e := Finset.sum_nonneg fun e _ => hc e
  unfold edgeSetCost
  linarith

/-- For a simple dipath (whose edges are duplicate-free), its walk cost equals the edge-set cost
of its edges. -/
theorem IsDipath.walkCost_eq_edgeSetCost {G : Graph} {c : Fin G.edges.length → ℝ}
    {F : Finset (Fin G.edges.length)} {u v : ℕ} {p : List (Fin G.edges.length)}
    (hp : IsDipath G F u v p) :
    walkCost c p = edgeSetCost c p.toFinset := by
  classical
  unfold walkCost edgeSetCost
  rw [List.sum_toFinset _ hp.nodup_edges]

/-- Loop erasure: every directed walk can be shortened to a simple dipath with the same endpoints,
a subset of edges, no greater length, and no greater cost (for non-negative edge costs). -/
theorem exists_isDipath_le_cost_of_isDiwalk {G : Graph} {c : Fin G.edges.length → ℝ}
    (hc : ∀ e, 0 ≤ c e) {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDiwalk G F u v p) :
    ∃ q : List (Fin G.edges.length),
      IsDipath G F u v q ∧ (∀ e ∈ q, e ∈ p) ∧ q.length ≤ p.length ∧
        walkCost c q ≤ walkCost c p := by
  induction hlen : p.length using Nat.strong_induction_on generalizing u p with
  | ind n ih =>
    cases p with
    | nil =>
      subst hp
      exact ⟨[], ⟨rfl, List.nodup_singleton u⟩, fun _ h => h, Nat.zero_le _, le_rfl⟩
    | cons e es =>
      rcases hp with ⟨he, hsrc, hrest⟩
      by_cases hmem : u ∈ diwalkVertices G (G.edges[e]).2 es
      · obtain ⟨q₁, q₂, heq, hne, -, hq₂⟩ :=
          (show IsDiwalk G F u v (e :: es) from ⟨he, hsrc, hrest⟩).split_at_tail_vertex hmem
        have hlt : q₂.length < n := by
          have hlen_eq : (e :: es).length = q₁.length + q₂.length := by
            rw [heq, List.length_append]
          have hpos : 0 < q₁.length := List.length_pos_of_ne_nil hne
          omega
        obtain ⟨q, hqp, hqsub, hqlen, hqcost⟩ := ih q₂.length hlt hq₂ rfl
        refine ⟨q, hqp, fun a ha => ?_, by omega, ?_⟩
        · rw [heq, List.mem_append]
          exact Or.inr (hqsub a ha)
        · have hcost_eq : walkCost c (e :: es) = walkCost c q₁ + walkCost c q₂ := by
            rw [heq, walkCost_append]
          linarith [walkCost_nonneg hc q₁]
      · have hlt : es.length < n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨q, ⟨hqw, hqnd⟩, hqsub, hqlen, hqcost⟩ := ih es.length hlt hrest rfl
        have hu_not_q : u ∉ diwalkVertices G (G.edges[e]).2 q := by
          intro huq
          have hsub_v : ∀ x ∈ diwalkVertices G (G.edges[e]).2 q,
              x ∈ diwalkVertices G (G.edges[e]).2 es := by
            intro x hx
            cases q with
            | nil =>
              simp only [diwalkVertices_nil, List.mem_singleton] at hx
              subst hx
              exact start_mem_diwalkVertices G _ _
            | cons a as =>
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact start_mem_diwalkVertices G _ _
              · have hfind : ∀ (w : ℕ) (hd : Fin G.edges.length) (tl : List (Fin G.edges.length)),
                    IsDiwalk G F w v (hd :: tl) →
                    x ∈ diwalkVertices G (G.edges[hd]).2 tl →
                    ∃ a' ∈ hd :: tl, (G.edges[a']).2 = x := by
                  intro w hd tl
                  induction tl generalizing w hd with
                  | nil =>
                    intro _ hxm
                    simp only [diwalkVertices_nil, List.mem_singleton] at hxm
                    exact ⟨hd, List.mem_cons_self, hxm.symm⟩
                  | cons b bs ihas =>
                    intro hdw hxm
                    rcases hdw with ⟨-, -, hbw⟩
                    rcases List.mem_cons.mp hxm with rfl | hx''
                    · exact ⟨hd, List.mem_cons_self, rfl⟩
                    · obtain ⟨c', hc'm, hxc'⟩ := ihas _ b hbw hx''
                      exact ⟨c', List.mem_cons_of_mem hd hc'm, hxc'⟩
                obtain ⟨a', ha'q, hxa'⟩ := hfind _ a as hqw hx'
                have ha'es : a' ∈ es := hqsub a' ha'q
                have hmem_head : ∀ (w : ℕ) (l : List (Fin G.edges.length)),
                    IsDiwalk G F w v l → a' ∈ l → x ∈ diwalkVertices G w l := by
                  intro w l
                  induction l generalizing w with
                  | nil => intro _ hm; cases hm
                  | cons b bs ihb =>
                    intro hdw hm
                    rcases hdw with ⟨-, -, hbrest⟩
                    rcases List.mem_cons.mp hm with rfl | ha'bs
                    · rw [← hxa']
                      exact List.mem_cons_of_mem _ (start_mem_diwalkVertices G _ _)
                    · exact List.mem_cons_of_mem _ (ihb _ hbrest ha'bs)
                exact hmem_head _ es hrest ha'es
          exact hmem (hsub_v u huq)
        refine ⟨e :: q, ⟨⟨he, hsrc, hqw⟩, List.nodup_cons.mpr ⟨hu_not_q, hqnd⟩⟩, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem e (hqsub a ha')
        · simp only [List.length_cons]; omega
        · simp only [walkCost_cons]; linarith

/-- Reachability is equivalent to the existence of a simple dipath. -/
theorem reachable_iff_exists_isDipath {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ} :
    Reachable G F u v ↔ ∃ p : List (Fin G.edges.length), IsDipath G F u v p := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq, -, -, -⟩ :=
      exists_isDipath_le_cost_of_isDiwalk (c := fun _ => (0 : ℝ)) (fun _ => le_rfl) hp
    exact ⟨q, hq⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.1⟩

/-- Every simple dipath in `G` has length at most `G.edges.length`. -/
theorem IsDipath.length_le_edges {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Fin G.edges.length)} (hp : IsDipath G F u v p) :
    p.length ≤ G.edges.length := by
  have h := hp.nodup_edges.length_le_card
  simpa only [Fintype.card_fin] using h

/-- There are only finitely many simple dipaths from `u` to `v` in `G`. -/
theorem finite_isDipath (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ) :
    {p : List (Fin G.edges.length) | IsDipath G F u v p}.Finite := by
  have hsub : {p : List (Fin G.edges.length) | IsDipath G F u v p} ⊆
      ⋃ k ≤ G.edges.length, {p : List (Fin G.edges.length) | p.length = k} := by
    intro p hp
    exact Set.mem_iUnion₂.mpr ⟨p.length, hp.length_le_edges, rfl⟩
  refine Set.Finite.subset ((Set.finite_le_nat G.edges.length).biUnion fun k _ => ?_) hsub
  have heq : {p : List (Fin G.edges.length) | p.length = k} =
      Set.range (fun f : Fin k → Fin G.edges.length => List.ofFn f) := by
    ext p
    constructor
    · intro hp
      have hp' : p.length = k := hp
      exact ⟨fun i => p[i.val]'(hp'.symm ▸ i.isLt),
        List.ext_getElem (by simp [hp']) (by simp)⟩
    · rintro ⟨f, rfl⟩
      simp
  rw [heq]
  exact Set.finite_range _

/-- The shortest-dipath distance `dist G c u v` in `WithTop ℝ`, equal to `⊤` if `v` is not
reachable from `u`. -/
noncomputable def dist (G : Graph) (c : Fin G.edges.length → ℝ) (u v : ℕ) : WithTop ℝ :=
  let _ := Classical.dec (Reachable G Finset.univ u v)
  if h : Reachable G Finset.univ u v then
    let S : Finset (List (Fin G.edges.length)) := (finite_isDipath G Finset.univ u v).toFinset
    have hS : S.Nonempty := by
      obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp h
      exact ⟨p, (finite_isDipath G Finset.univ u v).mem_toFinset.mpr hp⟩
    ((S.image (walkCost c)).min' (hS.image _) : ℝ)
  else ⊤

/-- If `v` is unreachable from `u`, then `dist G c u v = ⊤`. -/
theorem dist_eq_top_of_not_reachable {G : Graph} {c : Fin G.edges.length → ℝ} {u v : ℕ}
    (h : ¬ Reachable G Finset.univ u v) : dist G c u v = ⊤ := by
  classical
  simp [dist, h]

/-- If `v` is reachable from `u`, then `dist G c u v` is finite and attained by a simple dipath. -/
theorem exists_min_dipath_of_reachable {G : Graph} {c : Fin G.edges.length → ℝ}
    (hc : ∀ e, 0 ≤ c e) {u v : ℕ} (h : Reachable G Finset.univ u v) :
    ∃ p : List (Fin G.edges.length),
      IsDipath G Finset.univ u v p ∧
        (walkCost c p : WithTop ℝ) = dist G c u v ∧
        ∀ q : List (Fin G.edges.length), IsDiwalk G Finset.univ u v q →
          walkCost c p ≤ walkCost c q := by
  classical
  let S : Finset (List (Fin G.edges.length)) := (finite_isDipath G Finset.univ u v).toFinset
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp h
    exact ⟨p, (finite_isDipath G Finset.univ u v).mem_toFinset.mpr hp⟩
  have hmin_mem := Finset.min'_mem (S.image (walkCost c)) (hS.image _)
  obtain ⟨p, hpS, hpcost⟩ := Finset.mem_image.mp hmin_mem
  have hpdip : IsDipath G Finset.univ u v p :=
    (finite_isDipath G Finset.univ u v).mem_toFinset.mp hpS
  refine ⟨p, hpdip, ?_, ?_⟩
  · simp only [dist, h, ↓reduceDIte]
    exact congrArg ((↑) : ℝ → WithTop ℝ) hpcost
  · intro q hq
    obtain ⟨q', hq'dip, -, -, hq'cost⟩ := exists_isDipath_le_cost_of_isDiwalk hc hq
    have hq'S : q' ∈ S := (finite_isDipath G Finset.univ u v).mem_toFinset.mpr hq'dip
    have hle := Finset.min'_le (S.image (walkCost c)) (walkCost c q')
      (Finset.mem_image_of_mem _ hq'S)
    linarith

/-- Every directed walk has cost at least `dist G c u v`. -/
theorem dist_le_walkCost {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    {F : Finset (Fin G.edges.length)} {u v : ℕ} {p : List (Fin G.edges.length)}
    (hp : IsDiwalk G F u v p) :
    dist G c u v ≤ (walkCost c p : WithTop ℝ) := by
  have hp' : IsDiwalk G Finset.univ u v p := hp.mono (Finset.subset_univ F)
  obtain ⟨q, -, hqeq, hqmin⟩ := exists_min_dipath_of_reachable hc ⟨p, hp'⟩
  rw [← hqeq]
  exact WithTop.coe_le_coe.mpr (hqmin p hp')

/-- `dist G c u v` is finite if and only if `v` is reachable from `u`. -/
theorem dist_ne_top_iff_reachable {G : Graph} {c : Fin G.edges.length → ℝ} {u v : ℕ} :
    dist G c u v ≠ ⊤ ↔ Reachable G Finset.univ u v := by
  classical
  by_cases h : Reachable G Finset.univ u v
  · simp [dist, h]
  · simp [dist, h]

/-- `dist G c u u = 0` for non-negative edge costs. -/
theorem dist_self {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e) (u : ℕ) :
    dist G c u u = (0 : ℝ) := by
  obtain ⟨p, -, hpeq, hpmin⟩ := exists_min_dipath_of_reachable hc (Reachable.refl G Finset.univ u)
  have hle : walkCost c p ≤ 0 := by simpa [walkCost_nil] using hpmin [] rfl
  have hge : 0 ≤ walkCost c p := walkCost_nonneg hc p
  rw [← hpeq]
  exact congrArg ((↑) : ℝ → WithTop ℝ) (le_antisymm hle hge)

/-- Non-negativity of shortest-dipath distances. -/
theorem dist_nonneg {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e) (u v : ℕ) :
    ((0 : ℝ) : WithTop ℝ) ≤ dist G c u v := by
  by_cases h : Reachable G Finset.univ u v
  · obtain ⟨p, -, hpeq, -⟩ := exists_min_dipath_of_reachable hc h
    rw [← hpeq]
    exact WithTop.coe_le_coe.mpr (walkCost_nonneg hc p)
  · rw [dist_eq_top_of_not_reachable h]
    exact le_top

/-- Triangle inequality for shortest-dipath distances. -/
theorem dist_triangle {G : Graph} {c : Fin G.edges.length → ℝ} (hc : ∀ e, 0 ≤ c e)
    (u v w : ℕ) :
    dist G c u w ≤ dist G c u v + dist G c v w := by
  by_cases huv : Reachable G Finset.univ u v
  · by_cases hvw : Reachable G Finset.univ v w
    · obtain ⟨p, hp, hpeq, -⟩ := exists_min_dipath_of_reachable hc huv
      obtain ⟨q, hq, hqeq, -⟩ := exists_min_dipath_of_reachable hc hvw
      rw [← hpeq, ← hqeq, ← WithTop.coe_add, ← walkCost_append]
      exact dist_le_walkCost hc (hp.1.append hq.1)
    · rw [dist_eq_top_of_not_reachable hvw, WithTop.add_top]
      exact le_top
  · rw [dist_eq_top_of_not_reachable huv, WithTop.top_add]
    exact le_top

/-- Shortest-dipath distance from a set of vertices `S` to `v`: `min_{u ∈ S} d_c(u, v)`. -/
noncomputable def distFromSet (G : Graph) (c : Fin G.edges.length → ℝ)
    (S : Finset ℕ) (v : ℕ) : WithTop ℝ :=
  S.inf fun u => dist G c u v

/-- `distFromSet` is at most the distance from any member of `S`. -/
theorem distFromSet_le {G : Graph} {c : Fin G.edges.length → ℝ} {S : Finset ℕ} {u v : ℕ}
    (hu : u ∈ S) : distFromSet G c S v ≤ dist G c u v :=
  Finset.inf_le hu

/-- `distFromSet` for a singleton equals `dist`. -/
@[simp]
theorem distFromSet_singleton (G : Graph) (c : Fin G.edges.length → ℝ) (r v : ℕ) :
    distFromSet G c {r} v = dist G c r v :=
  Finset.inf_singleton

/-- When `S` is nonempty, `distFromSet G c S v` is attained by some `r ∈ S`. -/
theorem exists_mem_distFromSet_eq {G : Graph} {c : Fin G.edges.length → ℝ} {S : Finset ℕ}
    (hS : S.Nonempty) (v : ℕ) :
    ∃ r ∈ S, distFromSet G c S v = dist G c r v := by
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image S (fun u => dist G c u v) hS
  refine ⟨r, hr, le_antisymm (Finset.inf_le hr) ?_⟩
  exact Finset.le_inf fun u hu => hmin u hu

/-- `distFromSet` is finite if and only if `v` is reachable from some vertex in `S`. -/
theorem distFromSet_ne_top_iff {G : Graph} {c : Fin G.edges.length → ℝ} {S : Finset ℕ} {v : ℕ} :
    distFromSet G c S v ≠ ⊤ ↔ ∃ r ∈ S, Reachable G Finset.univ r v := by
  by_cases hS : S.Nonempty
  · obtain ⟨r, hr, hreq⟩ := exists_mem_distFromSet_eq (G := G) (c := c) hS v
    constructor
    · intro hne
      rw [hreq, dist_ne_top_iff_reachable] at hne
      exact ⟨r, hr, hne⟩
    · rintro ⟨r', hr', hreach⟩
      intro htop
      have hle : distFromSet G c S v ≤ dist G c r' v := distFromSet_le hr'
      rw [htop, top_le_iff] at hle
      exact (dist_ne_top_iff_reachable.mpr hreach) hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [distFromSet]

/-! ### Partial Arborescences and Shortest-Path (BFS) Arborescences -/

/-- A partial arborescence rooted at `r` in a multidigraph `G` (Section 2): a subgraph
`(verts, edges)` with `r ∈ verts`, in-degree `0` at `r`, in-degree `1` at every vertex in
`verts \ {r}`, and every vertex in `verts` reachable from `r` in `edges`. -/
@[ext]
structure PartialArborescence (G : Graph) (r : ℕ) where
  /-- Vertex set of the partial arborescence. -/
  verts : Finset ℕ
  /-- Edge set of the partial arborescence. -/
  edges : Finset (Fin G.edges.length)
  /-- All vertices are declared vertices of `G`. -/
  verts_sub : ∀ v ∈ verts, v ∈ G.vertices
  /-- The root belongs to the partial arborescence. -/
  root_mem : r ∈ verts
  /-- Every edge in the partial arborescence connects two vertices in `verts`. -/
  edges_in : ∀ e ∈ edges, (G.edges[e]).1 ∈ verts ∧ (G.edges[e]).2 ∈ verts
  /-- The root has in-degree zero in `edges`. -/
  root_indeg_zero : ∀ e ∈ edges, (G.edges[e]).2 ≠ r
  /-- Every non-root vertex in `verts` has in-degree exactly one in `edges`. -/
  indeg_one : ∀ v ∈ verts, v ≠ r → ∃! e ∈ edges, (G.edges[e]).2 = v
  /-- Every vertex in `verts` is reachable from `r` using only edges in `edges`. -/
  reachable : ∀ v ∈ verts, Reachable G edges r v

/-- The trivial partial arborescence consisting solely of the root vertex `r` and no edges. -/
def PartialArborescence.singleton (G : Graph) (r : ℕ) (hr : r ∈ G.vertices) :
    PartialArborescence G r where
  verts := {r}
  edges := ∅
  verts_sub v hv := by simp only [Finset.mem_singleton] at hv; exact hv ▸ hr
  root_mem := Finset.mem_singleton_self r
  edges_in _ he := (Finset.notMem_empty _ he).elim
  root_indeg_zero _ he := (Finset.notMem_empty _ he).elim
  indeg_one v hv hne := (hne (Finset.mem_singleton.mp hv)).elim
  reachable v hv := by
    rw [Finset.mem_singleton.mp hv]
    exact Reachable.refl G ∅ r

/-- A partial arborescence has exactly `|verts| - 1` edges. -/
theorem PartialArborescence.card_edges_add_one {G : Graph} {r : ℕ}
    (T : PartialArborescence G r) :
    T.edges.card + 1 = T.verts.card := by
  have hbij : T.edges.card = (T.verts.erase r).card := by
    refine Finset.card_bij (fun e _ => (G.edges[e]).2) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_erase.mpr ⟨T.root_indeg_zero e he, (T.edges_in e he).2⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hv := (T.edges_in e₁ he₁).2
      have hne := T.root_indeg_zero e₁ he₁
      obtain ⟨e, ⟨-, -⟩, huniq⟩ := T.indeg_one _ hv hne
      exact (huniq e₁ ⟨he₁, rfl⟩).trans (huniq e₂ ⟨he₂, heq.symm⟩).symm
    · intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hne, hvm⟩
      obtain ⟨e, ⟨he, het⟩, -⟩ := T.indeg_one v hvm hne
      exact ⟨e, he, het⟩
  rw [hbij, Finset.card_erase_add_one T.root_mem]

/-- Every simple dipath in a partial arborescence `T` from `r` to `v` is unique. -/
theorem PartialArborescence.dipath_unique {G : Graph} {r : ℕ} (T : PartialArborescence G r)
    {v : ℕ} {p q : List (Fin G.edges.length)}
    (hp : IsDipath G T.edges r v p) (hq : IsDipath G T.edges r v q) :
    p = q := by
  -- Induction on the sum of lengths, peeling the last edge (uniquely determined by `v`).
  induction hsum : p.length + q.length using Nat.strong_induction_on generalizing v p q with
  | ind n ih =>
    by_cases hvr : v = r
    · subst v
      have hnil : ∀ {s : List (Fin G.edges.length)}, IsDipath G T.edges r r s → s = [] := by
        intro s hs
        cases s with
        | nil => rfl
        | cons e es =>
          have hmem : r ∈ diwalkVertices G (G.edges[e]).2 es := hs.1.2.2.end_mem_diwalkVertices
          exact ((List.nodup_cons.mp hs.2).1 hmem).elim
      exact (hnil hp).trans (hnil hq).symm
    · have peel : ∀ {s : List (Fin G.edges.length)}, IsDipath G T.edges r v s →
          ∃ s' e, s = s' ++ [e] ∧ e ∈ T.edges ∧ (G.edges[e]).2 = v ∧
            IsDipath G T.edges r (G.edges[e]).1 s' := by
        intro s hs
        cases hrev : s.reverse with
        | nil =>
          have hs0 : s = [] := List.reverse_eq_nil_iff.mp hrev
          subst hs0
          exact (hvr hs.1.symm).elim
        | cons e rs =>
          have hseq : s = rs.reverse ++ [e] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hsplit : ∀ {u : ℕ} {a : List (Fin G.edges.length)},
              IsDiwalk G T.edges u v (a ++ [e]) →
              e ∈ T.edges ∧ (G.edges[e]).2 = v ∧ IsDiwalk G T.edges u (G.edges[e]).1 a := by
            intro u a ha
            induction a generalizing u with
            | nil =>
              rcases ha with ⟨he, hsrc, hlast⟩
              exact ⟨he, hlast, hsrc.symm⟩
            | cons b bs ihb =>
              rcases ha with ⟨hb, hbsrc, hbrest⟩
              obtain ⟨he, het, hbw⟩ := ihb hbrest
              exact ⟨he, het, ⟨hb, hbsrc, hbw⟩⟩
          have hverts_sub : ∀ {u : ℕ} {a : List (Fin G.edges.length)},
              IsDiwalk G T.edges u (G.edges[e]).1 a →
              diwalkVertices G u (a ++ [e]) = diwalkVertices G u a ++ [(G.edges[e]).2] := by
            intro u a ha
            induction a generalizing u with
            | nil =>
              subst ha
              rfl
            | cons b bs ihb =>
              rcases ha with ⟨-, -, hbrest⟩
              rw [List.cons_append, diwalkVertices_cons, diwalkVertices_cons, List.cons_append,
                ihb hbrest]
          rw [hseq] at hs
          obtain ⟨he, het, hw'⟩ := hsplit hs.1
          have hnd' : (diwalkVertices G r rs.reverse).Nodup := by
            have hnd_all := hs.2
            rw [hverts_sub hw'] at hnd_all
            exact (List.nodup_append.mp hnd_all).1
          exact ⟨rs.reverse, e, hseq, he, het, ⟨hw', hnd'⟩⟩
      obtain ⟨p', e₁, rfl, he₁, het₁, hp'⟩ := peel hp
      obtain ⟨q', e₂, rfl, he₂, het₂, hq'⟩ := peel hq
      have hv_mem : v ∈ T.verts := het₁ ▸ (T.edges_in e₁ he₁).2
      obtain ⟨e, -, huniq⟩ := T.indeg_one v hv_mem hvr
      have he_eq : e₁ = e₂ := (huniq e₁ ⟨he₁, het₁⟩).trans (huniq e₂ ⟨he₂, het₂⟩).symm
      subst he_eq
      have hlt : p'.length + q'.length < n := by
        simp only [List.length_append, List.length_singleton] at hsum; omega
      rw [ih (p'.length + q'.length) hlt hp' hq' rfl]

/-- A BFS (shortest-path) arborescence rooted at `r` (Section 2): a partial arborescence spanning
all vertices reachable from `r`, where every unique dipath in `B` from `r` to `v` has minimum cost
`d_c(r, v)`. -/
def IsBFSArborescence (G : Graph) (c : Fin G.edges.length → ℝ) (r : ℕ)
    (B : PartialArborescence G r) : Prop :=
  (∀ v ∈ G.vertices, Reachable G Finset.univ r v → v ∈ B.verts) ∧
    ∀ v ∈ B.verts, ∀ p : List (Fin G.edges.length),
      IsDipath G B.edges r v p → (walkCost c p : WithTop ℝ) = dist G c r v

/-- Construct `IsBFSArborescence` from spanning reachability and shortest-path optimality. -/
theorem IsBFSArborescence.mk {G : Graph} {c : Fin G.edges.length → ℝ} {r : ℕ}
    {B : PartialArborescence G r}
    (hspan : ∀ v ∈ G.vertices, Reachable G Finset.univ r v → v ∈ B.verts)
    (hopt : ∀ v ∈ B.verts, ∀ p : List (Fin G.edges.length),
      IsDipath G B.edges r v p → (walkCost c p : WithTop ℝ) = dist G c r v) :
    IsBFSArborescence G c r B := ⟨hspan, hopt⟩

/-- Every vertex reachable from `r` belongs to a BFS arborescence rooted at `r`. -/
theorem IsBFSArborescence.mem_verts {G : Graph} {c : Fin G.edges.length → ℝ} {r : ℕ}
    {B : PartialArborescence G r} (hB : IsBFSArborescence G c r B)
    {v : ℕ} (hv : v ∈ G.vertices) (hr : Reachable G Finset.univ r v) : v ∈ B.verts :=
  hB.1 v hv hr

/-- Every dipath in a BFS arborescence from `r` to `v` is a shortest dipath. -/
theorem IsBFSArborescence.dist_eq {G : Graph} {c : Fin G.edges.length → ℝ} {r : ℕ}
    {B : PartialArborescence G r} (hB : IsBFSArborescence G c r B)
    {v : ℕ} (hv : v ∈ B.verts) {p : List (Fin G.edges.length)} (hp : IsDipath G B.edges r v p) :
    (walkCost c p : WithTop ℝ) = dist G c r v :=
  hB.2 v hv p hp

/-! ### Directed Steiner Tree, Multi-Rooted DST, and Node-Weighted Variants -/

/-- A Multi-Rooted Directed Steiner Tree (MR-DST) instance `I = (G, c, R, X)` (Section 1--2). -/
@[ext]
structure MRDSTInstance where
  /-- Underlying directed multigraph. -/
  graph : Graph
  /-- Non-negative edge costs. -/
  cost : Fin graph.edges.length → ℝ
  /-- Edge costs are non-negative. -/
  cost_nonneg : ∀ e, 0 ≤ cost e
  /-- Every edge endpoint is declared in `graph.vertices`. -/
  valid : ValidGraph graph
  /-- Nonempty set of roots `{r₁, ..., r_R}`. -/
  roots : Finset ℕ
  /-- Every root is a vertex of `graph`. -/
  roots_sub : ∀ r ∈ roots, r ∈ graph.vertices
  /-- There is at least one root. -/
  roots_nonempty : roots.Nonempty
  /-- Set of terminals `X ⊆ V \ R`. -/
  terminals : Finset ℕ
  /-- Every terminal is a vertex of `graph`. -/
  terminals_sub : ∀ t ∈ terminals, t ∈ graph.vertices
  /-- Terminals are disjoint from roots. -/
  disjoint_roots_terminals : Disjoint roots terminals

/-- A single-rooted Directed Steiner Tree (DST) instance `I = (G, c, r, X)` (Section 1). -/
@[ext]
structure DSTInstance where
  /-- Underlying directed multigraph. -/
  graph : Graph
  /-- Non-negative edge costs. -/
  cost : Fin graph.edges.length → ℝ
  /-- Edge costs are non-negative. -/
  cost_nonneg : ∀ e, 0 ≤ cost e
  /-- Every edge endpoint is declared in `graph.vertices`. -/
  valid : ValidGraph graph
  /-- The root node `r ∈ V`. -/
  root : ℕ
  /-- The root is a vertex of `graph`. -/
  root_mem : root ∈ graph.vertices
  /-- Set of terminals `X ⊆ V \ {r}`. -/
  terminals : Finset ℕ
  /-- Every terminal is a vertex of `graph`. -/
  terminals_sub : ∀ t ∈ terminals, t ∈ graph.vertices
  /-- The root is not a terminal. -/
  root_notMem_terminals : root ∉ terminals

/-- Every single-rooted DST instance is an MR-DST instance with `roots = {r}`. -/
@[expose] def DSTInstance.toMRDSTInstance (I : DSTInstance) : MRDSTInstance where
  graph := I.graph
  cost := I.cost
  cost_nonneg := I.cost_nonneg
  valid := I.valid
  roots := {I.root}
  roots_sub r hr := by rw [Finset.mem_singleton.mp hr]; exact I.root_mem
  roots_nonempty := Finset.singleton_nonempty I.root
  terminals := I.terminals
  terminals_sub := I.terminals_sub
  disjoint_roots_terminals := Finset.disjoint_singleton_left.mpr I.root_notMem_terminals

/-- Underlying graph of `I.toMRDSTInstance`. -/
theorem DSTInstance.toMRDSTInstance_graph (I : DSTInstance) :
    I.toMRDSTInstance.graph = I.graph := rfl

/-- Edge cost function of `I.toMRDSTInstance`. -/
theorem DSTInstance.toMRDSTInstance_cost (I : DSTInstance) (e : Fin I.graph.edges.length) :
    I.toMRDSTInstance.cost e = I.cost e := rfl

/-- Root set of `I.toMRDSTInstance`. -/
theorem DSTInstance.toMRDSTInstance_roots (I : DSTInstance) :
    I.toMRDSTInstance.roots = {I.root} := rfl

/-- Terminal set of `I.toMRDSTInstance`. -/
theorem DSTInstance.toMRDSTInstance_terminals (I : DSTInstance) :
    I.toMRDSTInstance.terminals = I.terminals := rfl

/-- Feasibility of an edge subset `F` for an MR-DST instance: every terminal is reachable from at
least one root using only edges in `F`. -/
def MRDSTInstance.IsFeasible (I : MRDSTInstance) (F : Finset (Fin I.graph.edges.length)) : Prop :=
  ∀ t ∈ I.terminals, ∃ r ∈ I.roots, Reachable I.graph F r t

/-- Characterization of `MRDSTInstance.IsFeasible`. -/
theorem MRDSTInstance.isFeasible_iff (I : MRDSTInstance)
    (F : Finset (Fin I.graph.edges.length)) :
    I.IsFeasible F ↔ ∀ t ∈ I.terminals, ∃ r ∈ I.roots, Reachable I.graph F r t := Iff.rfl

/-- Feasibility of an edge subset `F` for a single-rooted DST instance. -/
def DSTInstance.IsFeasible (I : DSTInstance) (F : Finset (Fin I.graph.edges.length)) : Prop :=
  ∀ t ∈ I.terminals, Reachable I.graph F I.root t

/-- Characterization of `DSTInstance.IsFeasible`. -/
theorem DSTInstance.isFeasible_iff (I : DSTInstance)
    (F : Finset (Fin I.graph.edges.length)) :
    I.IsFeasible F ↔ ∀ t ∈ I.terminals, Reachable I.graph F I.root t := Iff.rfl

theorem DSTInstance.isFeasible_iff_toMRDST (I : DSTInstance)
    (F : Finset (Fin I.graph.edges.length)) :
    I.IsFeasible F ↔ I.toMRDSTInstance.IsFeasible F := by
  simp [DSTInstance.IsFeasible, MRDSTInstance.IsFeasible, DSTInstance.toMRDSTInstance]

/-- Monotonicity of feasibility under enlarging the edge set. -/
theorem MRDSTInstance.IsFeasible.mono {I : MRDSTInstance}
    {F₁ F₂ : Finset (Fin I.graph.edges.length)} (hsub : F₁ ⊆ F₂) (hF : I.IsFeasible F₁) :
    I.IsFeasible F₂ := by
  intro t ht
  obtain ⟨r, hr, hreach⟩ := hF t ht
  exact ⟨r, hr, hreach.mono hsub⟩

/-- The finite collection of all feasible solutions of an MR-DST instance. -/
noncomputable def MRDSTInstance.feasibleFinset (I : MRDSTInstance) :
    Finset (Finset (Fin I.graph.edges.length)) := by
  classical
  exact Finset.univ.filter fun F => I.IsFeasible F

/-- An MR-DST instance is feasible if the full edge set `Finset.univ` is feasible. -/
def MRDSTInstance.Feasible (I : MRDSTInstance) : Prop :=
  I.IsFeasible Finset.univ

/-- Characterization of `MRDSTInstance.Feasible`. -/
theorem MRDSTInstance.feasible_iff (I : MRDSTInstance) :
    I.Feasible ↔ I.IsFeasible Finset.univ := Iff.rfl

theorem MRDSTInstance.feasible_iff_exists (I : MRDSTInstance) :
    I.Feasible ↔ ∃ F : Finset (Fin I.graph.edges.length), I.IsFeasible F :=
  ⟨fun h => ⟨Finset.univ, h⟩, fun ⟨F, hF⟩ => hF.mono (Finset.subset_univ F)⟩

/-- The optimal cost `opt(I)` of a feasible MR-DST instance (defaulting to `0` when infeasible). -/
noncomputable def MRDSTInstance.optCost (I : MRDSTInstance) : ℝ := by
  classical
  exact if h : I.feasibleFinset.Nonempty then
    (I.feasibleFinset.image (edgeSetCost I.cost)).min' (h.image _)
  else 0

/-- The optimal cost of a single-rooted DST instance. -/
noncomputable def DSTInstance.optCost (I : DSTInstance) : ℝ :=
  I.toMRDSTInstance.optCost

/-- Characterization of `DSTInstance.optCost`. -/
theorem DSTInstance.optCost_eq_toMRDST (I : DSTInstance) :
    I.optCost = I.toMRDSTInstance.optCost := by rfl

/-- Every feasible solution has cost at least `I.optCost`. -/
theorem MRDSTInstance.optCost_le {I : MRDSTInstance} {F : Finset (Fin I.graph.edges.length)}
    (hF : I.IsFeasible F) :
    I.optCost ≤ edgeSetCost I.cost F := by
  classical
  have hmem : F ∈ I.feasibleFinset := Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩
  have hne : I.feasibleFinset.Nonempty := ⟨F, hmem⟩
  simp only [MRDSTInstance.optCost, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- Every feasible MR-DST instance attains its optimal cost at some feasible solution `F`. -/
theorem MRDSTInstance.exists_opt_solution {I : MRDSTInstance} (hI : I.Feasible) :
    ∃ F : Finset (Fin I.graph.edges.length),
      I.IsFeasible F ∧ edgeSetCost I.cost F = I.optCost := by
  classical
  have hne : I.feasibleFinset.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
  have hmin := Finset.min'_mem (I.feasibleFinset.image (edgeSetCost I.cost)) (hne.image _)
  obtain ⟨F, hFmem, hFcost⟩ := Finset.mem_image.mp hmin
  refine ⟨F, (Finset.mem_filter.mp hFmem).2, ?_⟩
  simp only [MRDSTInstance.optCost, hne, ↓reduceDIte, hFcost]

/-- `optCost` is non-negative. -/
theorem MRDSTInstance.optCost_nonneg (I : MRDSTInstance) : 0 ≤ I.optCost := by
  classical
  by_cases hI : I.Feasible
  · obtain ⟨F, -, hF⟩ := I.exists_opt_solution hI
    rw [← hF]
    exact edgeSetCost_nonneg I.cost_nonneg F
  · have hempty : ¬ I.feasibleFinset.Nonempty := by
      rintro ⟨F, hF⟩
      exact hI ((Finset.mem_filter.mp hF).2.mono (Finset.subset_univ F))
    simp [MRDSTInstance.optCost, hempty]

/-- Every feasible MR-DST solution contains a feasible sub-solution `B ⊆ F` that is a branching:
no edge enters any root, every non-root vertex has in-degree at most `1` in `B`, every vertex
incident to `B` is reachable from `I.roots` in `B`, `B.card < (vertexFinset I.graph).card`, and
`edgeSetCost I.cost B ≤ edgeSetCost I.cost F`. -/
theorem exists_feasible_branching_le_cost {I : MRDSTInstance}
    {F : Finset (Fin I.graph.edges.length)} (hF : I.IsFeasible F) :
    ∃ B : Finset (Fin I.graph.edges.length),
      B ⊆ F ∧ I.IsFeasible B ∧
        (∀ e ∈ B, (I.graph.edges[e]).2 ∉ I.roots) ∧
        (∀ e₁ ∈ B, ∀ e₂ ∈ B, (I.graph.edges[e₁]).2 = (I.graph.edges[e₂]).2 → e₁ = e₂) ∧
        (∀ e ∈ B, ∃ r ∈ I.roots, Reachable I.graph B r (I.graph.edges[e]).1) ∧
        B.card < (vertexFinset I.graph).card ∧
        edgeSetCost I.cost B ≤ edgeSetCost I.cost F := by
  classical
  -- For each vertex `v` reachable from `I.roots` in `F`, pick a minimum-hop walk from `I.roots`.
  let Rset : Finset ℕ := (vertexFinset I.graph).filter fun v =>
    ∃ r ∈ I.roots, Reachable I.graph F r v
  have hop_ex : ∀ v ∈ Rset, ∃ k : ℕ, ∃ r ∈ I.roots, ∃ p, IsDiwalk I.graph F r v p ∧ p.length = k :=
    fun v hv => by
      obtain ⟨r, hr, p, hp⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨p.length, r, hr, p, hp, rfl⟩
  let hop : ℕ → ℕ := fun v =>
    if hv : v ∈ Rset then Nat.find (hop_ex v hv) else 0
  have hop_zero_of_root : ∀ r ∈ I.roots, hop r = 0 := by
    intro r hr
    have hrR : r ∈ Rset :=
      Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.roots_sub r hr), r, hr, Reachable.refl _ _ _⟩
    simp only [hop, hrR, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hop_ex r hrR) ⟨r, hr, [], rfl, rfl⟩)
  -- For each `v ∈ Rset \ I.roots`, pick the last edge of a minimum-hop walk to `v`.
  have parent_ex : ∀ v, v ∈ Rset ∧ v ∉ I.roots →
      ∃ e ∈ F, (I.graph.edges[e]).2 = v ∧ (I.graph.edges[e]).1 ∈ Rset ∧
        hop (I.graph.edges[e]).1 < hop v := by
    intro v ⟨hvR, hvNotR⟩
    obtain ⟨r, hr, p, hp, hplen⟩ := Nat.find_spec (hop_ex v hvR)
    have hhop_eq : hop v = p.length := by simp [hop, hvR, hplen]
    cases hrev : p.reverse with
    | nil =>
      have hp0 : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst hp0
      have hrv : r = v := hp
      exact (hvNotR (hrv ▸ hr)).elim
    | cons e rs =>
      have hpeq : p = rs.reverse ++ [e] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hsplit : ∀ {u : ℕ} {a : List (Fin I.graph.edges.length)},
          IsDiwalk I.graph F u v (a ++ [e]) →
          e ∈ F ∧ (I.graph.edges[e]).2 = v ∧ IsDiwalk I.graph F u (I.graph.edges[e]).1 a := by
        intro u a ha
        induction a generalizing u with
        | nil =>
          rcases ha with ⟨he, hsrc, hlast⟩
          exact ⟨he, hlast, hsrc.symm⟩
        | cons b bs ihb =>
          rcases ha with ⟨hb, hbsrc, hbrest⟩
          obtain ⟨he, het, hbw⟩ := ihb hbrest
          exact ⟨he, het, ⟨hb, hbsrc, hbw⟩⟩
      rw [hpeq] at hp
      obtain ⟨he, het, hpref⟩ := hsplit hp
      have huR : (I.graph.edges[e]).1 ∈ Rset :=
        Finset.mem_filter.mpr
          ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).1, r, hr, rs.reverse, hpref⟩
      have hhu : hop (I.graph.edges[e]).1 ≤ rs.reverse.length := by
        simp only [hop, huR, ↓reduceDIte]
        exact Nat.find_min' (hop_ex _ huR) ⟨r, hr, rs.reverse, hpref, rfl⟩
      have hlt : rs.reverse.length < p.length := by rw [hpeq]; simp
      exact ⟨e, he, het, huR, by omega⟩
  let nonRootR : Finset ℕ := Rset \ I.roots
  let parEdge : ∀ v ∈ nonRootR, Fin I.graph.edges.length := fun v hv =>
    Classical.choose (parent_ex v (Finset.mem_sdiff.mp hv))
  have parEdge_spec : ∀ v (hv : v ∈ nonRootR),
      parEdge v hv ∈ F ∧ (I.graph.edges[parEdge v hv]).2 = v ∧
        (I.graph.edges[parEdge v hv]).1 ∈ Rset ∧
        hop (I.graph.edges[parEdge v hv]).1 < hop v :=
    fun v hv => Classical.choose_spec (parent_ex v (Finset.mem_sdiff.mp hv))
  let B : Finset (Fin I.graph.edges.length) := nonRootR.attach.image fun x => parEdge x.1 x.2
  have hBsub : B ⊆ F := by
    intro e he
    obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
    exact (parEdge_spec v hv).1
  have hBnoRoot : ∀ e ∈ B, (I.graph.edges[e]).2 ∉ I.roots := by
    intro e he
    obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
    rw [(parEdge_spec v hv).2.1]
    exact (Finset.mem_sdiff.mp hv).2
  have hBindeg : ∀ e₁ ∈ B, ∀ e₂ ∈ B,
      (I.graph.edges[e₁]).2 = (I.graph.edges[e₂]).2 → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨⟨v₁, hv₁⟩, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨⟨v₂, hv₂⟩, -, rfl⟩ := Finset.mem_image.mp he₂
    rw [(parEdge_spec v₁ hv₁).2.1, (parEdge_spec v₂ hv₂).2.1] at heq
    subst heq
    rfl
  have hBreach : ∀ v ∈ Rset, ∃ r ∈ I.roots, Reachable I.graph B r v := by
    intro v hv
    induction hhv : hop v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hvr : v ∈ I.roots
      · exact ⟨v, hvr, Reachable.refl _ _ _⟩
      · have hvnr : v ∈ nonRootR := Finset.mem_sdiff.mpr ⟨hv, hvr⟩
        have hspec := parEdge_spec v hvnr
        have hlt : hop (I.graph.edges[parEdge v hvnr]).1 < k := hhv ▸ hspec.2.2.2
        obtain ⟨r, hr, hru⟩ := ih _ hlt _ hspec.2.2.1 rfl
        have heB : parEdge v hvnr ∈ B :=
          Finset.mem_image.mpr ⟨⟨v, hvnr⟩, Finset.mem_attach _ _, rfl⟩
        have huv : Reachable I.graph B (I.graph.edges[parEdge v hvnr]).1 v :=
          ⟨[parEdge v hvnr], ⟨heB, rfl, hspec.2.1⟩⟩
        exact ⟨r, hr, hru.trans huv⟩
  have hBfeas : I.IsFeasible B := by
    intro t ht
    have htR : t ∈ Rset :=
      Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.terminals_sub t ht), hF t ht⟩
    exact hBreach t htR
  have hBinc : ∀ e ∈ B, ∃ r ∈ I.roots, Reachable I.graph B r (I.graph.edges[e]).1 := by
    intro e he
    obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
    exact hBreach _ (parEdge_spec v hv).2.2.1
  have hBcard : B.card < (vertexFinset I.graph).card := by
    have hle1 : B.card ≤ nonRootR.card := by
      calc B.card ≤ nonRootR.attach.card := Finset.card_image_le
        _ = nonRootR.card := Finset.card_attach
    obtain ⟨r₀, hr₀⟩ := I.roots_nonempty
    have hsub : nonRootR ⊂ vertexFinset I.graph := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro v hv
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
      · intro heq
        have hr_in : r₀ ∈ vertexFinset I.graph := mem_vertexFinset.mpr (I.roots_sub r₀ hr₀)
        rw [← heq] at hr_in
        exact (Finset.mem_sdiff.mp hr_in).2 hr₀
    exact lt_of_le_of_lt hle1 (Finset.card_lt_card hsub)
  exact ⟨B, hBsub, hBfeas, hBnoRoot, hBindeg, hBinc, hBcard, edgeSetCost_mono I.cost_nonneg hBsub⟩

/-! ### Node-Weighted Planar Directed Steiner Tree (Abstract and Section 1) -/

/-- A node-weighted MR-DST instance (Section 1, p. 3): Steiner nodes `v ∈ V \ (R ∪ X)` carry
non-negative costs `nodeCost v ≥ 0`, and the goal is to pick a minimum-cost Steiner node subset `S`
such that `G[R ∪ X ∪ S]` connects every terminal from some root. -/
@[ext]
structure NodeWeightedMRDSTInstance where
  /-- Underlying directed multigraph. -/
  graph : Graph
  /-- Non-negative node costs (evaluated on Steiner nodes). -/
  nodeCost : ℕ → ℝ
  /-- Node costs are non-negative. -/
  nodeCost_nonneg : ∀ v, 0 ≤ nodeCost v
  /-- Every edge endpoint is declared in `graph.vertices`. -/
  valid : ValidGraph graph
  /-- Nonempty set of roots. -/
  roots : Finset ℕ
  /-- Every root is a vertex of `graph`. -/
  roots_sub : ∀ r ∈ roots, r ∈ graph.vertices
  /-- There is at least one root. -/
  roots_nonempty : roots.Nonempty
  /-- Set of terminals disjoint from roots. -/
  terminals : Finset ℕ
  /-- Every terminal is a vertex of `graph`. -/
  terminals_sub : ∀ t ∈ terminals, t ∈ graph.vertices
  /-- Terminals are disjoint from roots. -/
  disjoint_roots_terminals : Disjoint roots terminals

/-- The edges of `G` induced by a vertex subset `U`. -/
def inducedEdges (G : Graph) (U : Finset ℕ) : Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e => (G.edges[e]).1 ∈ U ∧ (G.edges[e]).2 ∈ U

/-- Membership characterization of `inducedEdges`. -/
theorem mem_inducedEdges_iff (G : Graph) (U : Finset ℕ) (e : Fin G.edges.length) :
    e ∈ inducedEdges G U ↔ (G.edges[e]).1 ∈ U ∧ (G.edges[e]).2 ∈ U := by
  simp [inducedEdges]

/-- Feasibility of a Steiner node subset `S` for a node-weighted MR-DST instance. -/
def NodeWeightedMRDSTInstance.IsFeasible (I : NodeWeightedMRDSTInstance) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v ∈ I.graph.vertices) ∧ Disjoint S (I.roots ∪ I.terminals) ∧
    ∀ t ∈ I.terminals, ∃ r ∈ I.roots,
      Reachable I.graph (inducedEdges I.graph (I.roots ∪ I.terminals ∪ S)) r t

/-- Characterization of `NodeWeightedMRDSTInstance.IsFeasible`. -/
theorem NodeWeightedMRDSTInstance.isFeasible_iff (I : NodeWeightedMRDSTInstance) (S : Finset ℕ) :
    I.IsFeasible S ↔
      (∀ v ∈ S, v ∈ I.graph.vertices) ∧ Disjoint S (I.roots ∪ I.terminals) ∧
        ∀ t ∈ I.terminals, ∃ r ∈ I.roots,
          Reachable I.graph (inducedEdges I.graph (I.roots ∪ I.terminals ∪ S)) r t := Iff.rfl

/-- The cost of a Steiner node subset `S`. -/
def NodeWeightedMRDSTInstance.steinerCost (I : NodeWeightedMRDSTInstance) (S : Finset ℕ) : ℝ :=
  ∑ v ∈ S, I.nodeCost v

/-- Sum expansion of `NodeWeightedMRDSTInstance.steinerCost`. -/
theorem NodeWeightedMRDSTInstance.steinerCost_eq_sum (I : NodeWeightedMRDSTInstance)
    (S : Finset ℕ) :
    I.steinerCost S = ∑ v ∈ S, I.nodeCost v := by rfl

/-- Exact graph-preserving reduction from node-weighted MR-DST to edge-weighted MR-DST on the
exact same graph `I.graph`: assign each directed edge `(u, v)` the cost of its head `v` if `v` is
a Steiner node, and `0` if `v ∈ roots ∪ terminals`. Because every minimal MR-DST solution is a
branching (in-degree `≤ 1`), this preserves both planarity and exact optimal cost. -/
@[expose] def NodeWeightedMRDSTInstance.toEdgeWeighted (I : NodeWeightedMRDSTInstance) :
    MRDSTInstance where
  graph := I.graph
  cost e := if (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals then 0 else
    I.nodeCost (I.graph.edges[e]).2
  cost_nonneg e := by
    split_ifs
    · exact le_rfl
    · exact I.nodeCost_nonneg _
  valid := I.valid
  roots := I.roots
  roots_sub := I.roots_sub
  roots_nonempty := I.roots_nonempty
  terminals := I.terminals
  terminals_sub := I.terminals_sub
  disjoint_roots_terminals := I.disjoint_roots_terminals

/-- Underlying graph of `I.toEdgeWeighted`. -/
theorem NodeWeightedMRDSTInstance.toEdgeWeighted_graph (I : NodeWeightedMRDSTInstance) :
    I.toEdgeWeighted.graph = I.graph := rfl

/-- Edge cost of `I.toEdgeWeighted`. -/
theorem NodeWeightedMRDSTInstance.toEdgeWeighted_cost (I : NodeWeightedMRDSTInstance)
    (e : Fin I.graph.edges.length) :
    I.toEdgeWeighted.cost e =
      if (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals then 0
      else I.nodeCost (I.graph.edges[e]).2 := rfl

/-- Root set of `I.toEdgeWeighted`. -/
theorem NodeWeightedMRDSTInstance.toEdgeWeighted_roots (I : NodeWeightedMRDSTInstance) :
    I.toEdgeWeighted.roots = I.roots := rfl

/-- Terminal set of `I.toEdgeWeighted`. -/
theorem NodeWeightedMRDSTInstance.toEdgeWeighted_terminals (I : NodeWeightedMRDSTInstance) :
    I.toEdgeWeighted.terminals = I.terminals := rfl

/-- Extracting a feasible Steiner node set from an edge-weighted solution of `I.toEdgeWeighted`,
with node cost at most the edge cost. -/
def NodeWeightedMRDSTInstance.steinerOfEdges (I : NodeWeightedMRDSTInstance)
    (F : Finset (Fin I.graph.edges.length)) : Finset ℕ :=
  (F.image fun e => (I.graph.edges[e]).2) \ (I.roots ∪ I.terminals)

/-- `steinerOfEdges F` is feasible for the node-weighted instance whenever `F` is feasible for
`I.toEdgeWeighted`, with `steinerCost ≤ edgeSetCost`. -/
theorem NodeWeightedMRDSTInstance.steinerOfEdges_feasible_and_le
    (I : NodeWeightedMRDSTInstance) {F : Finset (Fin I.graph.edges.length)}
    (hF : I.toEdgeWeighted.IsFeasible F) :
    I.IsFeasible (I.steinerOfEdges F) ∧
      I.steinerCost (I.steinerOfEdges F) ≤ edgeSetCost I.toEdgeWeighted.cost F := by
  classical
  let S := I.steinerOfEdges F
  have hSsub : ∀ v ∈ S, v ∈ I.graph.vertices := by
    intro v hv
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
    exact (I.valid.endpoints_mem e).2
  have hSdisj : Disjoint S (I.roots ∪ I.terminals) := Finset.sdiff_disjoint
  have hSreach : ∀ t ∈ I.terminals, ∃ r ∈ I.roots,
      Reachable I.graph (inducedEdges I.graph (I.roots ∪ I.terminals ∪ S)) r t := by
    intro t ht
    obtain ⟨r, hr, p, hp⟩ := hF t ht
    refine ⟨r, hr, p, ?_⟩
    have hmem : ∀ {u w : ℕ} {q : List (Fin I.graph.edges.length)},
        IsDiwalk I.graph F u w q → u ∈ I.roots ∪ I.terminals ∪ S →
        IsDiwalk I.graph (inducedEdges I.graph (I.roots ∪ I.terminals ∪ S)) u w q := by
      intro u w q hq hu
      induction q generalizing u with
      | nil => exact hq
      | cons e es ih =>
        rcases hq with ⟨heF, hsrc, hrest⟩
        have hhead : (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals ∪ S := by
          by_cases hrt : (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals
          · exact Finset.mem_union_left _ hrt
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ heF, hrt⟩)
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc ▸ hu, hhead⟩, hsrc, ih hrest hhead⟩
    exact hmem hp (Finset.mem_union_left _ (Finset.mem_union_left _ hr))
  have hcost : I.steinerCost S ≤ edgeSetCost I.toEdgeWeighted.cost F := by
    -- Pick one incoming edge in `F` for each `v ∈ S`.
    have hex : ∀ v ∈ S, ∃ e ∈ F, (I.graph.edges[e]).2 = v := fun v hv =>
      Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
    let chosen : Finset (Fin I.graph.edges.length) :=
      S.attach.image fun x => Classical.choose (hex x.1 x.2)
    have hchosen_sub : chosen ⊆ F := by
      intro e he
      obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
      exact (Classical.choose_spec (hex v hv)).1
    have hsum_eq : I.steinerCost S = edgeSetCost (G := I.graph) I.toEdgeWeighted.cost chosen := by
      unfold NodeWeightedMRDSTInstance.steinerCost edgeSetCost
      symm
      refine Finset.sum_bij (fun e _ => (I.graph.edges[e]).2) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
        exact (Classical.choose_spec (hex v hv)).2.symm ▸ hv
      · intro e₁ he₁ e₂ he₂ heq
        obtain ⟨⟨v₁, hv₁⟩, -, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨⟨v₂, hv₂⟩, -, rfl⟩ := Finset.mem_image.mp he₂
        have hv_eq : v₁ = v₂ :=
          (Classical.choose_spec (hex v₁ hv₁)).2.symm.trans
            (heq.trans (Classical.choose_spec (hex v₂ hv₂)).2)
        subst hv_eq
        rfl
      · intro v hv
        exact ⟨Classical.choose (hex v hv),
          Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩,
          (Classical.choose_spec (hex v hv)).2⟩
      · intro e he
        obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.mp he
        have hhead := (Classical.choose_spec (hex v hv)).2
        have hnot : (I.graph.edges[Classical.choose (hex v hv)]).2 ∉ I.roots ∪ I.terminals := by
          rw [hhead]
          exact (Finset.mem_sdiff.mp hv).2
        change (if (I.graph.edges[Classical.choose (hex v hv)]).2 ∈ I.roots ∪ I.terminals then 0
          else I.nodeCost (I.graph.edges[Classical.choose (hex v hv)]).2) = _
        exact ite_eq_right fun h => (hnot h).elim
    rw [hsum_eq]
    exact edgeSetCost_mono I.toEdgeWeighted.cost_nonneg hchosen_sub
  exact ⟨⟨hSsub, hSdisj, hSreach⟩, hcost⟩

/-- Every feasible Steiner node set `S` yields a feasible edge set `B` for `I.toEdgeWeighted` of
edge cost at most `I.steinerCost S`. -/
theorem NodeWeightedMRDSTInstance.exists_edgeSolution_le_steinerCost
    (I : NodeWeightedMRDSTInstance) {S : Finset ℕ} (hS : I.IsFeasible S) :
    ∃ B : Finset (Fin I.graph.edges.length),
      I.toEdgeWeighted.IsFeasible B ∧ edgeSetCost I.toEdgeWeighted.cost B ≤ I.steinerCost S := by
  classical
  let F := inducedEdges I.graph (I.roots ∪ I.terminals ∪ S)
  have hF : I.toEdgeWeighted.IsFeasible F := hS.2.2
  obtain ⟨B, hBsub, hBfeas, -, hBindeg, -, -, -⟩ := exists_feasible_branching_le_cost hF
  refine ⟨B, hBfeas, ?_⟩
  let Bstein := B.filter fun e => (I.graph.edges[e]).2 ∉ I.roots ∪ I.terminals
  have hcost_eq : edgeSetCost I.toEdgeWeighted.cost B =
      ∑ e ∈ Bstein, I.nodeCost (I.graph.edges[e]).2 := by
    unfold edgeSetCost
    rw [← Finset.sum_filter_add_sum_filter_not B
      (fun e => (I.graph.edges[e]).2 ∉ I.roots ∪ I.terminals)]
    have hzero : ∑ e ∈ B.filter (fun e => ¬ (I.graph.edges[e]).2 ∉ I.roots ∪ I.terminals),
        I.toEdgeWeighted.cost e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hmem : (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals :=
        not_not.mp (Finset.mem_filter.mp he).2
      change (if (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals then 0
        else I.nodeCost (I.graph.edges[e]).2) = 0
      exact ite_eq_left_iff.mpr fun h => (h hmem).elim
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    have hnot := (Finset.mem_filter.mp he).2
    change (if (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals then 0
      else I.nodeCost (I.graph.edges[e]).2) = _
    exact ite_eq_right fun h => (hnot h).elim
  rw [hcost_eq]
  have hmap : ∑ e ∈ Bstein, I.nodeCost (I.graph.edges[e]).2 =
      ∑ v ∈ Bstein.image (fun e => (I.graph.edges[e]).2), I.nodeCost v := by
    symm
    refine Finset.sum_image fun e₁ he₁ e₂ he₂ heq =>
      hBindeg e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 heq
  rw [hmap]
  have hsubS : Bstein.image (fun e => (I.graph.edges[e]).2) ⊆ S := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    have heF : e ∈ F := hBsub (Finset.mem_filter.mp he).1
    have hmemU : (I.graph.edges[e]).2 ∈ I.roots ∪ I.terminals ∪ S :=
      (Finset.mem_filter.mp heF).2.2
    exact (Finset.mem_union.mp hmemU).resolve_left (Finset.mem_filter.mp he).2
  exact Finset.sum_le_sum_of_subset_of_nonneg hsubS fun v _ _ => I.nodeCost_nonneg v

/-- The optimal node-weighted MR-DST cost equals the optimal edge-weighted cost of
`I.toEdgeWeighted`. -/
theorem NodeWeightedMRDSTInstance.optCost_toEdgeWeighted (I : NodeWeightedMRDSTInstance)
    (hfeas : ∃ S, I.IsFeasible S) :
    (∀ S, I.IsFeasible S → I.toEdgeWeighted.optCost ≤ I.steinerCost S) ∧
      ∃ S, I.IsFeasible S ∧ I.steinerCost S = I.toEdgeWeighted.optCost := by
  have h1 : ∀ S, I.IsFeasible S → I.toEdgeWeighted.optCost ≤ I.steinerCost S := by
    intro S hS
    obtain ⟨B, hBfeas, hBcost⟩ := I.exists_edgeSolution_le_steinerCost hS
    exact (I.toEdgeWeighted.optCost_le hBfeas).trans hBcost
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨B₀, hB₀, -⟩ := I.exists_edgeSolution_le_steinerCost hS₀
  obtain ⟨F, hFfeas, hFopt⟩ :=
    I.toEdgeWeighted.exists_opt_solution (I.toEdgeWeighted.feasible_iff_exists.mpr ⟨B₀, hB₀⟩)
  obtain ⟨hSfeas, hScost⟩ := I.steinerOfEdges_feasible_and_le hFfeas
  refine ⟨h1, I.steinerOfEdges F, hSfeas, le_antisymm (hScost.trans_eq hFopt) (h1 _ hSfeas)⟩

end Papers.arxiv_2302_04747
