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

public import Papers.arxiv_2302_04747.PlanarMinor
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CycleSpace

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Spanning Trees and Multigraph Face Triangulation

This module provides undirected walks, simple paths, spanning trees, `ℤ/2ℤ` vertex-parity
identities, and genus-preserving multigraph face triangulation (reducing every face cycle length
to at most `3` via `RotationSystem.insertEdge` and `CycleSurgery.splice`). These results are the
structural foundation for Thorup's three-path planar separator theorem (Theorem 3 of
`arXiv:2302.04747`) in `PlanarSeparator.lean`.

## Main definitions

* `Papers.arxiv_2302_04747.IsUWalk`, `Papers.arxiv_2302_04747.IsUPath`: undirected walks and
  simple paths in a listed multigraph.
* `Papers.arxiv_2302_04747.SpanningTree`: an undirected spanning tree of a listed multigraph.
* `Papers.arxiv_2302_04747.treePathVerts`: the unique set of vertices on the path between two
  vertices in a spanning tree.

## Main results

* `Papers.arxiv_2302_04747.SpanningTree.of_card_edges_add_one`: a connected spanning edge set
  with `|T| + 1 = |V|` is a `SpanningTree`.
* `Papers.arxiv_2302_04747.PartialArborescence.toSpanningTree`: a spanning partial arborescence
  induces an undirected `SpanningTree`.
* `Papers.arxiv_2302_04747.exists_triangulated_rotation`: any valid multigraph with a genus-zero
  rotation system extends (keeping its edge list as a prefix) to one whose faces all have length
  at most `3`.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open Equiv Perm.CycleSurgery

/-! ### Undirected Walks, Simple Paths, and Vertex Parity -/

/-- `IsUWalk G F u v p` asserts that the dart sequence `p` forms an undirected walk in `G` from
`u` to `v` using only edges in `F`. -/
def IsUWalk (G : Graph) (F : Finset (Fin G.edges.length)) :
    ℕ → ℕ → List (Dart G) → Prop
  | u, v, [] => u = v
  | u, v, d :: ds => d.1 ∈ F ∧ d.vertex = u ∧ IsUWalk G F d.reverse.vertex v ds

@[simp]
theorem isUWalk_nil {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ} :
    IsUWalk G F u v [] ↔ u = v := Iff.rfl

@[simp]
theorem isUWalk_cons {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {d : Dart G} {ds : List (Dart G)} :
    IsUWalk G F u v (d :: ds) ↔
      d.1 ∈ F ∧ d.vertex = u ∧ IsUWalk G F d.reverse.vertex v ds := Iff.rfl

/-- Concatenation of undirected walks. -/
theorem IsUWalk.append {G : Graph} {F : Finset (Fin G.edges.length)} {u v w : ℕ}
    {p q : List (Dart G)} (hp : IsUWalk G F u v p) (hq : IsUWalk G F v w q) :
    IsUWalk G F u w (p ++ q) := by
  induction p generalizing u with
  | nil => subst hp; exact hq
  | cons d ds ih =>
    rcases hp with ⟨hd, hsrc, hrest⟩
    exact ⟨hd, hsrc, ih hrest⟩

/-- Reversal of an undirected walk. -/
def reverseUWalk {G : Graph} (p : List (Dart G)) : List (Dart G) :=
  (p.map Dart.reverse).reverse

/-- Reversing an undirected walk reverses its endpoints. -/
theorem IsUWalk.reverse {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) :
    IsUWalk G F v u (reverseUWalk p) := by
  induction p generalizing u with
  | nil => subst hp; rfl
  | cons d ds ih =>
    rcases hp with ⟨hd, hsrc, hrest⟩
    simp only [reverseUWalk, List.map_cons, List.reverse_cons]
    refine (ih hrest).append ?_
    exact ⟨hd, rfl, by simpa [Dart.reverse_reverse] using hsrc⟩

/-- Vertices visited by an undirected walk starting at `u`. -/
def uwalkVertices (G : Graph) : ℕ → List (Dart G) → List ℕ
  | u, [] => [u]
  | u, d :: ds => u :: uwalkVertices G d.reverse.vertex ds

@[simp]
theorem uwalkVertices_nil (G : Graph) (u : ℕ) : uwalkVertices G u [] = [u] := by rfl

@[simp]
theorem uwalkVertices_cons (G : Graph) (u : ℕ) (d : Dart G) (ds : List (Dart G)) :
    uwalkVertices G u (d :: ds) = u :: uwalkVertices G d.reverse.vertex ds := by rfl

/-- The starting vertex belongs to `uwalkVertices`. -/
theorem start_mem_uwalkVertices (G : Graph) (u : ℕ) (p : List (Dart G)) :
    u ∈ uwalkVertices G u p := by
  cases p <;> simp

/-- The ending vertex of an undirected walk belongs to `uwalkVertices`. -/
theorem IsUWalk.end_mem_uwalkVertices {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) : v ∈ uwalkVertices G u p := by
  induction p generalizing u with
  | nil => subst hp; simp
  | cons d ds ih =>
    rcases hp with ⟨-, -, hrest⟩
    exact List.mem_cons_of_mem u (ih hrest)

/-- Vertices of a concatenated undirected walk belong to the union of the two parts. -/
theorem IsUWalk.mem_uwalkVertices_append {G : Graph} {F : Finset (Fin G.edges.length)}
    {u v : ℕ} {p q : List (Dart G)} (hp : IsUWalk G F u v p) {x : ℕ}
    (hx : x ∈ uwalkVertices G u (p ++ q)) :
    x ∈ uwalkVertices G u p ∨ x ∈ uwalkVertices G v q := by
  induction p generalizing u with
  | nil => subst hp; exact Or.inr hx
  | cons d ds ih =>
    rcases hp with ⟨-, -, hrest⟩
    rw [List.cons_append, uwalkVertices_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl (start_mem_uwalkVertices G _ _)
    · rcases ih hrest hx' with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem u h1)
      · exact Or.inr h2

/-- Reversing an undirected walk preserves its visited vertex set. -/
theorem IsUWalk.mem_uwalkVertices_reverse {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) {x : ℕ}
    (hx : x ∈ uwalkVertices G v (reverseUWalk p)) :
    x ∈ uwalkVertices G u p := by
  induction p generalizing u with
  | nil => subst hp; exact hx
  | cons d ds ih =>
    rcases hp with ⟨hd, hsrc, hrest⟩
    simp only [reverseUWalk, List.map_cons, List.reverse_cons] at hx
    rcases (hrest.reverse).mem_uwalkVertices_append hx with h1 | h2
    · exact List.mem_cons_of_mem u (ih hrest h1)
    · simp only [uwalkVertices_cons, uwalkVertices_nil, List.mem_cons, List.not_mem_nil,
        or_false, Dart.reverse_reverse, hsrc] at h2
      rcases h2 with rfl | rfl
      · exact List.mem_cons_of_mem u (start_mem_uwalkVertices G _ _)
      · exact start_mem_uwalkVertices G _ _

/-- Both endpoints of every dart in an undirected walk belong to `uwalkVertices`. -/
theorem IsUWalk.dart_vertices_mem {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) {d : Dart G} (hd : d ∈ p) :
    d.vertex ∈ uwalkVertices G u p ∧ d.reverse.vertex ∈ uwalkVertices G u p := by
  induction p generalizing u with
  | nil => cases hd
  | cons a as ih =>
    rcases hp with ⟨-, hasrc, harest⟩
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact ⟨hasrc ▸ start_mem_uwalkVertices G _ _,
        List.mem_cons_of_mem u (start_mem_uwalkVertices G _ _)⟩
    · obtain ⟨h1, h2⟩ := ih harest hd'
      exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

/-- A simple undirected path in `G` using only edges in `F`. -/
def IsUPath (G : Graph) (F : Finset (Fin G.edges.length)) (u v : ℕ) (p : List (Dart G)) : Prop :=
  IsUWalk G F u v p ∧ (uwalkVertices G u p).Nodup

/-- Construct `IsUPath` from an undirected walk with duplicate-free vertices. -/
theorem IsUPath.mk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ} {p : List (Dart G)}
    (hw : IsUWalk G F u v p) (hnd : (uwalkVertices G u p).Nodup) : IsUPath G F u v p :=
  ⟨hw, hnd⟩

/-- A simple undirected path is an undirected walk. -/
theorem IsUPath.isUWalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ} {p : List (Dart G)}
    (hp : IsUPath G F u v p) : IsUWalk G F u v p := hp.1

/-- A simple undirected path visits no vertex twice. -/
theorem IsUPath.nodup_vertices {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F u v p) : (uwalkVertices G u p).Nodup := hp.2

/-- Every dart appearing in an undirected walk belongs to the allowed edge set `F`. -/
theorem IsUWalk.mem_edges {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) {d : Dart G} (hd : d ∈ p) : d.1 ∈ F := by
  induction p generalizing u with
  | nil => cases hd
  | cons a as ih =>
    rcases hp with ⟨ha, -, hrest⟩
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact ha
    · exact ih hrest hd'

/-- Splitting an undirected walk at a strict tail vertex. -/
private theorem IsUWalk.split_at_tail {G : Graph} {F : Finset (Fin G.edges.length)} {u v w : ℕ}
    {d : Dart G} {ds : List (Dart G)} (hp : IsUWalk G F u v (d :: ds))
    (hw : w ∈ uwalkVertices G d.reverse.vertex ds) :
    ∃ p₁ p₂ : List (Dart G), d :: ds = p₁ ++ p₂ ∧ p₁ ≠ [] ∧
      IsUWalk G F u w p₁ ∧ IsUWalk G F w v p₂ := by
  have hsplit : ∀ {a b : ℕ} {l : List (Dart G)}, IsUWalk G F a b l →
      w ∈ uwalkVertices G a l →
      ∃ q₁ q₂, l = q₁ ++ q₂ ∧ IsUWalk G F a w q₁ ∧ IsUWalk G F w b q₂ := by
    intro a b l hl hwm
    induction l generalizing a with
    | nil =>
      simp only [uwalkVertices_nil, List.mem_singleton] at hwm
      subst hwm
      exact ⟨[], [], rfl, rfl, hl⟩
    | cons x xs ih =>
      rcases hl with ⟨hx, hxsrc, hxrest⟩
      rcases List.mem_cons.mp hwm with rfl | hwm'
      · exact ⟨[], x :: xs, rfl, rfl, ⟨hx, hxsrc, hxrest⟩⟩
      · obtain ⟨q₁, q₂, heq, h1, h2⟩ := ih hxrest hwm'
        exact ⟨x :: q₁, q₂, by simp [heq], ⟨hx, hxsrc, h1⟩, h2⟩
  rcases hp with ⟨hd, hsrc, hrest⟩
  obtain ⟨q₁, q₂, heq, h1, h2⟩ := hsplit hrest hw
  exact ⟨d :: q₁, q₂, by simp [heq], List.cons_ne_nil _ _, ⟨hd, hsrc, h1⟩, h2⟩

/-- Loop erasure for undirected walks: produces a simple undirected path visiting a subset of the
original vertices and using a subset of the original darts. -/
theorem exists_isUPath_of_isUWalk {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUWalk G F u v p) :
    ∃ q : List (Dart G), IsUPath G F u v q ∧
      (∀ d ∈ q, d ∈ p) ∧ (∀ x ∈ uwalkVertices G u q, x ∈ uwalkVertices G u p) := by
  induction hlen : p.length using Nat.strong_induction_on generalizing u p with
  | ind n ih =>
    cases p with
    | nil =>
      subst hp
      exact ⟨[], ⟨rfl, List.nodup_singleton u⟩, fun _ h => h, fun _ h => h⟩
    | cons d ds =>
      rcases hp with ⟨hd, hsrc, hrest⟩
      by_cases hmem : u ∈ uwalkVertices G d.reverse.vertex ds
      · obtain ⟨q₁, q₂, heq, hne, hq₁, hq₂⟩ :=
          (show IsUWalk G F u v (d :: ds) from ⟨hd, hsrc, hrest⟩).split_at_tail hmem
        have hlt : q₂.length < n := by
          have h1 : (d :: ds).length = q₁.length + q₂.length := by rw [heq, List.length_append]
          have hpos : 0 < q₁.length := List.length_pos_of_ne_nil hne
          omega
        obtain ⟨q, hqp, hqsub, hqvsub⟩ := ih q₂.length hlt hq₂ rfl
        refine ⟨q, hqp, fun a ha => by rw [heq, List.mem_append]; exact Or.inr (hqsub a ha),
          fun x hx => ?_⟩
        have hx2 := hqvsub x hx
        have hfull : ∀ (a b : ℕ) (l₁ l₂ : List (Dart G)), IsUWalk G F a b l₁ →
            uwalkVertices G a (l₁ ++ l₂) =
              (uwalkVertices G a l₁).dropLast ++ uwalkVertices G b l₂ := by
          intro a b l₁ l₂ hl₁
          induction l₁ generalizing a with
          | nil =>
            have hab : a = b := hl₁
            subst hab
            simp
          | cons c cs ihc =>
            rcases hl₁ with ⟨-, -, hcrest⟩
            have hne_cs : uwalkVertices G c.reverse.vertex cs ≠ [] := by
              cases cs <;> simp
            simp only [List.cons_append, uwalkVertices_cons, List.dropLast_cons_of_ne_nil hne_cs]
            exact congrArg (a :: ·) (ihc _ hcrest)
        rw [heq, hfull u u q₁ q₂ hq₁, List.mem_append]
        exact Or.inr hx2
      · have hlt : ds.length < n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨q, ⟨hqw, hqnd⟩, hqsub, hqvsub⟩ := ih ds.length hlt hrest rfl
        have hu_not : u ∉ uwalkVertices G d.reverse.vertex q :=
          fun huq => hmem (hqvsub u huq)
        refine ⟨d :: q, ⟨⟨hd, hsrc, hqw⟩, List.nodup_cons.mpr ⟨hu_not, hqnd⟩⟩, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem d (hqsub a ha')
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact start_mem_uwalkVertices G _ _
          · exact List.mem_cons_of_mem u (hqvsub x hx')

/-- `WeaklyReachable` is equivalent to the existence of an undirected walk. -/
theorem weaklyReachable_iff_exists_isUWalk {G : Graph} {F : Finset (Fin G.edges.length)}
    {u v : ℕ} :
    WeaklyReachable G F u v ↔ ∃ p : List (Dart G), IsUWalk G F u v p := by
  constructor
  · intro h
    rw [weaklyReachable_iff] at h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨p, hp⟩ := ih
      rw [weakAdj_iff] at hyz
      rcases hyz with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hstep : IsUWalk G F y z [(e, false)] := by
          refine ⟨he, ?_, ?_⟩
          · have hv := Dart.edge_eq_vertices e
            rw [← h1]; exact (congrArg Prod.fst hv).symm
          · have hv := Dart.edge_eq_vertices e
            simpa [Dart.reverse, ← h2] using (congrArg Prod.snd hv).symm
        exact ⟨p ++ [(e, false)], hp.append hstep⟩
      · have hstep : IsUWalk G F y z [(e, true)] := by
          refine ⟨he, ?_, ?_⟩
          · have hv := Dart.edge_eq_vertices e
            rw [← h2]; exact (congrArg Prod.snd hv).symm
          · have hv := Dart.edge_eq_vertices e
            simpa [Dart.reverse, ← h1] using (congrArg Prod.fst hv).symm
        exact ⟨p ++ [(e, true)], hp.append hstep⟩
  · rintro ⟨p, hp⟩
    rw [weaklyReachable_iff]
    induction p generalizing u with
    | nil => subst hp; exact Relation.ReflTransGen.refl
    | cons d ds ih =>
      rcases hp with ⟨hd, hsrc, hrest⟩
      have hadj : WeakAdj G F u d.reverse.vertex := by
        rw [weakAdj_iff]
        refine ⟨d.1, hd, ?_⟩
        have hv := Dart.edge_eq_vertices d.1
        rcases d with ⟨e, b⟩
        cases b
        · exact Or.inl ⟨(congrArg Prod.fst hv).trans hsrc, congrArg Prod.snd hv⟩
        · exact Or.inr ⟨congrArg Prod.fst hv, (congrArg Prod.snd hv).trans hsrc⟩
      exact Relation.ReflTransGen.head hadj (ih hrest)

/-- Every edge index appears at most once in a simple undirected path. -/
theorem IsUPath.nodup_edges {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F u v p) : (p.map Prod.fst).Nodup := by
  rcases hp with ⟨hw, hnd⟩
  induction p generalizing u with
  | nil => exact List.nodup_nil
  | cons d ds ih =>
    rcases hw with ⟨-, hsrc, hrest⟩
    rw [uwalkVertices_cons, List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, ih hrest hnd.2⟩
    intro hmem
    obtain ⟨d', hd'm, hd'eq⟩ := List.mem_map.mp hmem
    have hverts := hrest.dart_vertices_mem hd'm
    have heq_u : Dart.vertex (G := G) d' = u ∨ Dart.vertex (G := G) (Dart.reverse d') = u := by
      rcases d with ⟨e, b⟩
      rcases d' with ⟨e', b'⟩
      dsimp only at hd'eq
      subst hd'eq
      cases b <;> cases b'
      · exact Or.inl hsrc
      · exact Or.inr (by simpa [Dart.reverse] using hsrc)
      · exact Or.inr (by simpa [Dart.reverse] using hsrc)
      · exact Or.inl hsrc
    rcases heq_u with h1 | h2
    · exact hnd.1 (h1 ▸ hverts.1)
    · exact hnd.1 (h2 ▸ hverts.2)

/-- `vertexParity` is additive (XOR-linear) in the edge indicator `x`. -/
theorem vertexParity_add (G : Graph) (x y : Fin G.edges.length → Bool) (v : ℕ) :
    G.vertexParity (x + y) v = (G.vertexParity x v ^^ G.vertexParity y v) := by
  classical
  change G.vertexParity (x + y) v = G.vertexParity x v + G.vertexParity y v
  simp only [Graph.vertexParity, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> rfl

/-- `VertexEven` is closed under XOR addition. -/
theorem VertexEven.add {G : Graph} {x y : Fin G.edges.length → Bool}
    (hx : G.VertexEven x) (hy : G.VertexEven y) : G.VertexEven (x + y) :=
  fun v => by rw [vertexParity_add, hx v, hy v]; rfl

/-- Indicator of a single edge index `e`. -/
def singleEdge (G : Graph) (e : Fin G.edges.length) : Fin G.edges.length → Bool :=
  fun i => decide (i = e)

/-- Evaluation of `singleEdge`. -/
theorem singleEdge_apply (G : Graph) (e i : Fin G.edges.length) :
    singleEdge G e i = decide (i = e) := by rfl

/-- Vertex parity of a single edge `e`. -/
theorem vertexParity_singleEdge (G : Graph) (e : Fin G.edges.length) (v : ℕ) :
    G.vertexParity (singleEdge G e) v =
      (decide (Dart.vertex (G := G) (e, false) = v) ^^
        decide (Dart.vertex (G := G) (e, true) = v)) := by
  classical
  unfold Graph.vertexParity singleEdge
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single e]
  · rw [Fintype.sum_bool]
    simp only [decide_true]
    change ((if Dart.vertex (G := G) (e, true) = v then true else false) ^^
        (if Dart.vertex (G := G) (e, false) = v then true else false)) = _
    by_cases h1 : Dart.vertex (G := G) (e, false) = v <;>
      by_cases h2 : Dart.vertex (G := G) (e, true) = v <;> simp [h1, h2]
  · intro i _ hne
    rw [Fintype.sum_bool]
    simp only [hne, decide_false]
    change ((if Dart.vertex (G := G) (i, true) = v then false else false) ^^
        (if Dart.vertex (G := G) (i, false) = v then false else false)) = false
    split_ifs <;> rfl
  · intro h; exact (h (Finset.mem_univ e)).elim

/-- Edge indicator of a dart list `p`. -/
def pathEdgeInd {G : Graph} (p : List (Dart G)) : Fin G.edges.length → Bool :=
  fun i => decide (i ∈ p.map Prod.fst)

/-- Evaluation of `pathEdgeInd`. -/
theorem pathEdgeInd_apply {G : Graph} (p : List (Dart G)) (i : Fin G.edges.length) :
    pathEdgeInd p i = decide (i ∈ p.map Prod.fst) := by rfl

/-- `pathEdgeInd` of the empty walk is identically `false`. -/
theorem pathEdgeInd_nil (G : Graph) : pathEdgeInd (G := G) [] = fun _ => false := by rfl

/-- Vertex parity of a simple undirected path `p` from `u` to `v`. -/
theorem vertexParity_pathEdgeInd {G : Graph} {F : Finset (Fin G.edges.length)} {u v : ℕ}
    {p : List (Dart G)} (hp : IsUPath G F u v p) (w : ℕ) :
    G.vertexParity (pathEdgeInd p) w = (decide (u = w) ^^ decide (v = w)) := by
  have hnd := hp.nodup_edges
  rcases hp with ⟨hw, hndv⟩
  induction p generalizing u with
  | nil =>
    subst hw
    have hzero : pathEdgeInd (G := G) [] = fun _ => false := rfl
    rw [hzero]
    have hvp : G.vertexParity (fun _ => false) w = false := by
      classical
      unfold Graph.vertexParity
      exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl
    rw [hvp, Bool.xor_self]
  | cons d ds ih =>
    rcases hw with ⟨-, hsrc, hrest⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [uwalkVertices_cons, List.nodup_cons] at hndv
    have hadd : pathEdgeInd (d :: ds) = singleEdge G d.1 + pathEdgeInd ds := by
      funext i
      change decide (i ∈ d.1 :: ds.map Prod.fst) =
        (decide (i = d.1) ^^ decide (i ∈ ds.map Prod.fst))
      by_cases hi : i = d.1
      · subst hi; simp [hnd.1]
      · simp [hi]
    rw [hadd, vertexParity_add, vertexParity_singleEdge, ih hnd.2 hrest hndv.2]
    have hpair : (decide (Dart.vertex (G := G) (d.1, false) = w) ^^
        decide (Dart.vertex (G := G) (d.1, true) = w)) =
        (decide (u = w) ^^ decide (d.reverse.vertex = w)) := by
      rcases d with ⟨e, b⟩
      cases b
      · simp only [Dart.reverse, Bool.not_false] at hsrc ⊢
        rw [hsrc]
      · simp only [Dart.reverse, Bool.not_true] at hsrc ⊢
        rw [hsrc, Bool.xor_comm]
    rw [hpair, Bool.xor_assoc, ← Bool.xor_assoc (decide (d.reverse.vertex = w)),
      Bool.xor_self, Bool.false_xor]

/-! ### Spanning Trees of Listed Multigraphs -/

/-- An undirected spanning tree of a valid listed multigraph `G` rooted at `r ∈ G.vertices`. -/
@[ext]
structure SpanningTree (G : Graph) (r : ℕ) where
  /-- Edge indices belonging to the spanning tree. -/
  edges : Finset (Fin G.edges.length)
  /-- The root is a vertex of `G`. -/
  root_mem : r ∈ G.vertices
  /-- Every vertex of `G` is weakly reachable from `r` using only tree edges. -/
  connected : ∀ v ∈ G.vertices, WeaklyReachable G edges r v
  /-- No nonempty `VertexEven` edge set is contained in `edges` (acyclicity). -/
  acyclic : ∀ x : Fin G.edges.length → Bool,
    (∀ e, x e = true → e ∈ edges) → G.VertexEven x → x = fun _ => false

/-- Adding one edge merges at most two connected components; hence any connected spanning edge set
has at least `|V| - 1` edges. -/
theorem card_vertices_le_card_edges_add_one {G : Graph} (hG : ValidGraph G)
    {F : Finset (Fin G.edges.length)} {r : ℕ}
    (hconn : ∀ v ∈ G.vertices, WeaklyReachable G F r v) :
    (vertexFinset G).card ≤ F.card + 1 := by
  classical
  have hrep : ∀ (E : Finset (Fin G.edges.length)),
      ∃ R : Finset ℕ, R ⊆ vertexFinset G ∧
        (∀ v ∈ vertexFinset G, ∃ a ∈ R, WeaklyReachable G E a v) ∧
        (∀ a ∈ R, ∀ b ∈ R, WeaklyReachable G E a b → a = b) ∧
        (vertexFinset G).card ≤ E.card + R.card := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      refine ⟨vertexFinset G, Finset.Subset.refl _,
        fun v hv => ⟨v, hv, WeaklyReachable.refl _ _ _⟩, fun a _ b _ hab => ?_, by simp⟩
      rw [weaklyReachable_iff] at hab
      cases hab with
      | refl => rfl
      | tail _ hstep =>
        rw [weakAdj_iff] at hstep
        rcases hstep with ⟨e, he, -⟩
        exact (Finset.notMem_empty e he).elim
    | @insert e E' he ih =>
      obtain ⟨R, hRV, hcov, huniq, hcard⟩ := ih
      have hmono : ∀ {a b}, WeaklyReachable G E' a b → WeaklyReachable G (insert e E') a b :=
        fun h => h.mono (Finset.subset_insert e E')
      have huV : (G.edges[e]).1 ∈ vertexFinset G := mem_vertexFinset.mpr (hG.endpoints_mem e).1
      have hvV : (G.edges[e]).2 ∈ vertexFinset G := mem_vertexFinset.mpr (hG.endpoints_mem e).2
      obtain ⟨a, haR, hau⟩ := hcov _ huV
      obtain ⟨b, hbR, hbv⟩ := hcov _ hvV
      have he_reach : WeaklyReachable G (insert e E') (G.edges[e]).1 (G.edges[e]).2 := by
        rw [weaklyReachable_iff]
        exact Relation.ReflTransGen.single
          (by rw [weakAdj_iff]; exact ⟨e, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩)
      have hclass : ∀ x y, WeaklyReachable G (insert e E') x y →
          WeaklyReachable G E' x y ∨
            ((WeaklyReachable G E' a x ∨ WeaklyReachable G E' b x) ∧
             (WeaklyReachable G E' a y ∨ WeaklyReachable G E' b y)) := by
        intro x y hxy
        rw [weaklyReachable_iff] at hxy
        induction hxy with
        | refl => exact Or.inl (WeaklyReachable.refl _ _ _)
        | @tail y z _ hyz ihy =>
          rw [weakAdj_iff] at hyz
          rcases hyz with ⟨j, hj, hdir⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · have hy_ab : WeaklyReachable G E' a y ∨ WeaklyReachable G E' b y := by
              rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inl (h1 ▸ hau)
              · exact Or.inr (h2 ▸ hbv)
            have hz_ab : WeaklyReachable G E' a z ∨ WeaklyReachable G E' b z := by
              rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inr (h2 ▸ hbv)
              · exact Or.inl (h1 ▸ hau)
            rcases ihy with hxy' | ⟨hx_ab, _⟩
            · refine Or.inr ⟨?_, hz_ab⟩
              rcases hy_ab with hay | hby
              · exact Or.inl (hay.trans hxy'.symm)
              · exact Or.inr (hby.trans hxy'.symm)
            · exact Or.inr ⟨hx_ab, hz_ab⟩
          · have hyz' : WeaklyReachable G E' y z := by
              rw [weaklyReachable_iff]
              exact Relation.ReflTransGen.single (by rw [weakAdj_iff]; exact ⟨j, hj', hdir⟩)
            rcases ihy with hxy' | ⟨hx_ab, hy_ab⟩
            · exact Or.inl (hxy'.trans hyz')
            · refine Or.inr ⟨hx_ab, ?_⟩
              rcases hy_ab with hay | hby
              · exact Or.inl (hay.trans hyz')
              · exact Or.inr (hby.trans hyz')
      by_cases hab : a = b
      · subst hab
        refine ⟨R, hRV, fun v hv => ?_, fun x hx y hy hxy => ?_, ?_⟩
        · obtain ⟨c, hcR, hcv⟩ := hcov v hv
          exact ⟨c, hcR, hmono hcv⟩
        · rcases hclass x y hxy with hxy' | ⟨hx', hy'⟩
          · exact huniq x hx y hy hxy'
          · rcases hx' with hax | hax <;> rcases hy' with hay | hay
            · exact huniq x hx y hy (hax.symm.trans hay)
            · exact huniq x hx y hy (hax.symm.trans hay)
            · exact huniq x hx y hy (hax.symm.trans hay)
            · exact huniq x hx y hy (hax.symm.trans hay)
        · rw [Finset.card_insert_of_notMem he]; omega
      · refine ⟨R.erase b, (Finset.erase_subset b R).trans hRV, fun v hv => ?_,
            fun x hx y hy hxy => ?_, ?_⟩
        · obtain ⟨c, hcR, hcv⟩ := hcov v hv
          by_cases hcb : c = b
          · subst hcb
            exact ⟨a, Finset.mem_erase.mpr ⟨hab, haR⟩,
              (hmono hau).trans (he_reach.trans ((hmono hbv).symm.trans (hmono hcv)))⟩
          · exact ⟨c, Finset.mem_erase.mpr ⟨hcb, hcR⟩, hmono hcv⟩
        · rcases Finset.mem_erase.mp hx with ⟨hxb, hxR⟩
          rcases Finset.mem_erase.mp hy with ⟨hyb, hyR⟩
          rcases hclass x y hxy with hxy' | ⟨hx_ab, hy_ab⟩
          · exact huniq x hxR y hyR hxy'
          · have hax : WeaklyReachable G E' a x := hx_ab.resolve_right fun hbx =>
              hxb (huniq b hbR x hxR hbx).symm
            have hay : WeaklyReachable G E' a y := hy_ab.resolve_right fun hby =>
              hyb (huniq b hbR y hyR hby).symm
            exact huniq x hxR y hyR (hax.symm.trans hay)
        · rw [Finset.card_insert_of_notMem he, Finset.card_erase_of_mem hbR]
          have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨b, hbR⟩
          omega
  obtain ⟨R, hRV, hcov, huniq, hcard⟩ := hrep F
  have hRcard : R.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have hra := hconn a (mem_vertexFinset.mp (hRV ha))
    have hrb := hconn b (mem_vertexFinset.mp (hRV hb))
    exact huniq a ha b hb (hra.symm.trans hrb)
  omega

/-- Any connected spanning edge set with `|E_T| + 1 = |V|` is a `SpanningTree`. -/
def SpanningTree.of_card_edges_add_one {G : Graph} (hG : ValidGraph G)
    {E : Finset (Fin G.edges.length)} {r : ℕ} (hr : r ∈ G.vertices)
    (hconn : ∀ v ∈ G.vertices, WeaklyReachable G E r v)
    (hcard : E.card + 1 = (vertexFinset G).card) :
    SpanningTree G r where
  edges := E
  root_mem := hr
  connected := hconn
  acyclic := by
    intro x hsupp heven
    by_contra hne
    have hex : ∃ e₀, x e₀ = true := by
      by_contra hall
      push Not at hall
      exact hne (funext fun e => Bool.eq_false_iff.mpr (hall e))
    obtain ⟨e₀, he₀x⟩ := hex
    have he₀E : e₀ ∈ E := hsupp e₀ he₀x
    let u₀ := (G.edges[e₀]).1
    let v₀ := (G.edges[e₀]).2
    have huv : WeaklyReachable G (E.erase e₀) u₀ v₀ := by
      classical
      by_contra hnot
      let A : Finset ℕ := (vertexFinset G).filter fun w => WeaklyReachable G (E.erase e₀) u₀ w
      have hu₀A : u₀ ∈ A :=
        Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (hG.endpoints_mem e₀).1,
          WeaklyReachable.refl _ _ _⟩
      have hv₀A : v₀ ∉ A := fun h => hnot (Finset.mem_filter.mp h).2
      have hsum0 : (∑ w ∈ A, G.vertexParity x w) = false :=
        Finset.sum_eq_zero fun w _ => heven w
      have hswap : (∑ w ∈ A, G.vertexParity x w) =
          ∑ d : Dart G, if d.vertex ∈ A then x d.1 else (0 : Bool) := by
        simp only [Graph.vertexParity]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hdA : d.vertex ∈ A
        · simp only [hdA, ↓reduceIte]
          rw [Finset.sum_eq_single d.vertex]
          · simp
          · intro w _ hne; simp [hne.symm]
          · intro h; exact (h hdA).elim
        · simp only [hdA, ↓reduceIte]
          exact Finset.sum_eq_zero fun w hw => by
            have hne : d.vertex ≠ w := fun heq => hdA (heq ▸ hw)
            simp [hne]
      have hpair : (∑ d : Dart G, if d.vertex ∈ A then x d.1 else (0 : Bool)) =
          ∑ e : Fin G.edges.length,
            if x e = true then
              (decide ((G.edges[e]).1 ∈ A) ^^ decide ((G.edges[e]).2 ∈ A))
            else false := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hve := Dart.edge_eq_vertices e
        have h1 : Dart.vertex (G := G) (e, false) = (G.edges[e]).1 := (congrArg Prod.fst hve).symm
        have h2 : Dart.vertex (G := G) (e, true) = (G.edges[e]).2 := (congrArg Prod.snd hve).symm
        rw [Fintype.sum_bool]
        simp only [h1, h2]
        cases hxe : x e
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change ((if (G.edges[e]).2 ∈ A then false else false) ^^
              (if (G.edges[e]).1 ∈ A then false else false)) = false
          split_ifs <;> rfl
        · simp only [↓reduceIte]
          change ((if (G.edges[e]).2 ∈ A then true else false) ^^
              (if (G.edges[e]).1 ∈ A then true else false)) =
              (decide ((G.edges[e]).1 ∈ A) ^^ decide ((G.edges[e]).2 ∈ A))
          by_cases ha1 : G.edges[e.val].1 ∈ A <;> by_cases ha2 : G.edges[e.val].2 ∈ A <;>
            simp [ha1, ha2]
      have hsingle : (∑ e : Fin G.edges.length,
          if x e = true then
            (decide ((G.edges[e]).1 ∈ A) ^^ decide ((G.edges[e]).2 ∈ A))
          else false) = true := by
        rw [Finset.sum_eq_single e₀]
        · have hu0 : (G.edges[e₀]).1 ∈ A := hu₀A
          have hv0 : (G.edges[e₀]).2 ∉ A := hv₀A
          simp only [he₀x, ↓reduceIte, hu0, hv0, decide_true, decide_false, Bool.xor_false]
        · intro e _ hne
          cases hxe : x e
          · rfl
          · have heE : e ∈ E.erase e₀ := Finset.mem_erase.mpr ⟨hne, hsupp e hxe⟩
            have hadj : WeaklyReachable G (E.erase e₀) (G.edges[e]).1 (G.edges[e]).2 := by
              rw [weaklyReachable_iff]
              exact Relation.ReflTransGen.single
                (by rw [weakAdj_iff]; exact ⟨e, heE, Or.inl ⟨rfl, rfl⟩⟩)
            have hiff : (G.edges[e]).1 ∈ A ↔ (G.edges[e]).2 ∈ A := by
              simp only [A, Finset.mem_filter, mem_vertexFinset,
                (hG.endpoints_mem e).1, (hG.endpoints_mem e).2, true_and]
              exact ⟨fun h => h.trans hadj, fun h => h.trans hadj.symm⟩
            simp only [↓reduceIte]
            change (decide ((G.edges[e]).1 ∈ A) ^^ decide ((G.edges[e]).2 ∈ A)) = false
            have hdeq : decide ((G.edges[e]).1 ∈ A) = decide ((G.edges[e]).2 ∈ A) :=
              decide_eq_decide.mpr hiff
            rw [hdeq, Bool.xor_self]
        · intro h; exact (h (Finset.mem_univ e₀)).elim
      rw [hswap, hpair, hsingle] at hsum0
      exact absurd hsum0 (by decide)
    have hconn' : ∀ v ∈ G.vertices, WeaklyReachable G (E.erase e₀) r v := by
      intro v hv
      have hrv := hconn v hv
      clear hv
      rw [weaklyReachable_iff] at hrv
      induction hrv with
      | refl => exact WeaklyReachable.refl _ _ _
      | @tail y z _ hyz ih =>
        refine ih.trans ?_
        rw [weakAdj_iff] at hyz
        rcases hyz with ⟨e, heE, hdir⟩
        by_cases hee₀ : e = e₀
        · subst hee₀
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ huv
          · exact h1 ▸ h2 ▸ huv.symm
        · rw [weaklyReachable_iff]
          exact Relation.ReflTransGen.single
            (by rw [weakAdj_iff]; exact ⟨e, Finset.mem_erase.mpr ⟨hee₀, heE⟩, hdir⟩)
    have hle := card_vertices_le_card_edges_add_one hG hconn'
    have herase : (E.erase e₀).card + 1 = E.card := Finset.card_erase_add_one he₀E
    omega

/-- Edge set of `SpanningTree.of_card_edges_add_one`. -/
@[simp]
theorem SpanningTree.of_card_edges_add_one_edges {G : Graph} (hG : ValidGraph G)
    {E : Finset (Fin G.edges.length)} {r : ℕ} (hr : r ∈ G.vertices)
    (hconn : ∀ v ∈ G.vertices, WeaklyReachable G E r v)
    (hcard : E.card + 1 = (vertexFinset G).card) :
    (SpanningTree.of_card_edges_add_one hG hr hconn hcard).edges = E := by rfl

/-- Any spanning partial arborescence induces an undirected `SpanningTree`. -/
def PartialArborescence.toSpanningTree {G : Graph} (hG : ValidGraph G) {r : ℕ}
    (T : PartialArborescence G r) (hspan : ∀ v ∈ G.vertices, v ∈ T.verts) :
    SpanningTree G r := by
  have hveq : T.verts = vertexFinset G := by
    ext v
    exact ⟨fun h => mem_vertexFinset.mpr (T.verts_sub v h),
      fun h => hspan v (mem_vertexFinset.mp h)⟩
  exact SpanningTree.of_card_edges_add_one hG (T.verts_sub r T.root_mem)
    (fun v hv => T.weaklyReachable (hspan v hv))
    (hveq ▸ T.card_edges_add_one)

/-- Edge set of `PartialArborescence.toSpanningTree`. -/
@[simp]
theorem PartialArborescence.toSpanningTree_edges {G : Graph} (hG : ValidGraph G) {r : ℕ}
    (T : PartialArborescence G r) (hspan : ∀ v ∈ G.vertices, v ∈ T.verts) :
    (T.toSpanningTree hG hspan).edges = T.edges := by rfl

/-- In a `SpanningTree`, any two simple undirected paths between `u` and `v` have the exact same
edge indicator (hence the exact same edges). -/
theorem SpanningTree.pathEdgeInd_eq {G : Graph} {r : ℕ} (T : SpanningTree G r)
    {u v : ℕ} {p q : List (Dart G)}
    (hp : IsUPath G T.edges u v p) (hq : IsUPath G T.edges u v q) :
    pathEdgeInd p = pathEdgeInd q := by
  have hsupp : ∀ e, (pathEdgeInd p + pathEdgeInd q) e = true → e ∈ T.edges := by
    intro e he
    have hmem : ∀ {a b : ℕ} {l : List (Dart G)}, IsUWalk G T.edges a b l →
        e ∈ l.map Prod.fst → e ∈ T.edges := by
      intro a b l hl hm
      obtain ⟨d, hdl, rfl⟩ := List.mem_map.mp hm
      clear hp hq he hm
      induction l generalizing a with
      | nil => cases hdl
      | cons x xs ih =>
        rcases hl with ⟨hx, -, hxrest⟩
        rcases List.mem_cons.mp hdl with rfl | hdl'
        · exact hx
        · exact ih hxrest hdl'
    change (decide (e ∈ p.map Prod.fst) ^^ decide (e ∈ q.map Prod.fst)) = true at he
    by_cases h1 : e ∈ p.map Prod.fst
    · exact hmem hp.1 h1
    · simp only [h1, decide_false, Bool.false_xor, decide_eq_true_eq] at he
      exact hmem hq.1 he
  have heven : G.VertexEven (pathEdgeInd p + pathEdgeInd q) := by
    intro w
    rw [vertexParity_add, vertexParity_pathEdgeInd hp, vertexParity_pathEdgeInd hq, Bool.xor_self]
  have hzero := T.acyclic _ hsupp heven
  funext e
  have hz := congrFun hzero e
  change (pathEdgeInd p e ^^ pathEdgeInd q e) = false at hz
  cases h1 : pathEdgeInd p e <;> cases h2 : pathEdgeInd q e <;> simp_all

/-- Existence of a simple undirected path between any two declared vertices in a `SpanningTree`. -/
theorem SpanningTree.exists_isUPath {G : Graph} {r : ℕ} (T : SpanningTree G r)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    ∃ p : List (Dart G), IsUPath G T.edges u v p := by
  have hwr : WeaklyReachable G T.edges u v := (T.connected u hu).symm.trans (T.connected v hv)
  obtain ⟨w, hw⟩ := weaklyReachable_iff_exists_isUWalk.mp hwr
  obtain ⟨p, hp, -, -⟩ := exists_isUPath_of_isUWalk hw
  exact ⟨p, hp⟩

/-- The set of vertices lying on the unique tree path between `u` and `v` in `T`. -/
noncomputable def treePathVerts {G : Graph} {r : ℕ} (T : SpanningTree G r) (u v : ℕ) :
    Finset ℕ := by
  classical
  exact if h : u ∈ G.vertices ∧ v ∈ G.vertices then
    (uwalkVertices G u (Classical.choose (T.exists_isUPath h.1 h.2))).toFinset
  else ∅

/-- Every simple undirected path in `T` between `u` and `v` has the same vertex set
`treePathVerts T u v`. -/
theorem SpanningTree.uwalkVertices_eq_treePathVerts {G : Graph} {r : ℕ} (T : SpanningTree G r)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) {p : List (Dart G)}
    (hp : IsUPath G T.edges u v p) :
    (uwalkVertices G u p).toFinset = treePathVerts T u v := by
  classical
  simp only [treePathVerts, hu, hv, and_self, ↓reduceDIte]
  let q := Classical.choose (T.exists_isUPath hu hv)
  have hq : IsUPath G T.edges u v q := Classical.choose_spec (T.exists_isUPath hu hv)
  have hind := T.pathEdgeInd_eq hp hq
  have hchar : ∀ {a b : ℕ} {l : List (Dart G)}, IsUWalk G T.edges a b l →
      ∀ x, x ∈ uwalkVertices G a l ↔
        x = a ∨ ∃ e : Fin G.edges.length, pathEdgeInd l e = true ∧
          (Dart.vertex (G := G) (e, false) = x ∨ Dart.vertex (G := G) (e, true) = x) := by
    intro a b l hl x
    constructor
    · intro hx
      induction l generalizing a with
      | nil =>
        simp only [uwalkVertices_nil, List.mem_singleton] at hx
        exact Or.inl hx
      | cons d ds ih =>
        rcases hl with ⟨-, hsrc, hrest⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases ih hrest hx' with rfl | ⟨e, he, hxe⟩
          · refine Or.inr ⟨d.1, ?_, ?_⟩
            · simp [pathEdgeInd]
            · rcases d with ⟨e, _ | _⟩
              · exact Or.inr rfl
              · exact Or.inl rfl
          · refine Or.inr ⟨e, ?_, hxe⟩
            simp only [pathEdgeInd, decide_eq_true_eq, List.map_cons, List.mem_cons] at he ⊢
            exact Or.inr he
    · rintro (rfl | ⟨e, he, hxe⟩)
      · exact start_mem_uwalkVertices G _ _
      · simp only [pathEdgeInd, decide_eq_true_eq, List.mem_map] at he
        obtain ⟨d, hdl, rfl⟩ := he
        have hv2 := hl.dart_vertices_mem hdl
        rcases d with ⟨e, _ | _⟩
        · rcases hxe with h1 | h2
          · exact h1 ▸ hv2.1
          · exact h2 ▸ hv2.2
        · rcases hxe with h1 | h2
          · exact h1 ▸ hv2.2
          · exact h2 ▸ hv2.1
  ext x
  simp only [List.mem_toFinset]
  rw [hchar hp.1, hchar hq.1, hind]

/-- Endpoints `u` and `v` belong to `treePathVerts T u v`. -/
theorem SpanningTree.end_mem_treePathVerts {G : Graph} {r : ℕ} (T : SpanningTree G r)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    u ∈ treePathVerts T u v ∧ v ∈ treePathVerts T u v := by
  obtain ⟨p, hp⟩ := T.exists_isUPath hu hv
  rw [← T.uwalkVertices_eq_treePathVerts hu hv hp]
  exact ⟨List.mem_toFinset.mpr (start_mem_uwalkVertices G u p),
    List.mem_toFinset.mpr hp.1.end_mem_uwalkVertices⟩

/-- Every vertex on the tree path `u -- v` lies on `r -- u` or `r -- v`. -/
theorem SpanningTree.treePathVerts_subset_union {G : Graph} {r : ℕ} (T : SpanningTree G r)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    treePathVerts T u v ⊆ treePathVerts T r u ∪ treePathVerts T r v := by
  obtain ⟨pu, hpu⟩ := T.exists_isUPath T.root_mem hu
  obtain ⟨pv, hpv⟩ := T.exists_isUPath T.root_mem hv
  have hwalk : IsUWalk G T.edges u v (reverseUWalk pu ++ pv) := hpu.1.reverse.append hpv.1
  obtain ⟨q, hq, -, hqv⟩ := exists_isUPath_of_isUWalk hwalk
  rw [← T.uwalkVertices_eq_treePathVerts hu hv hq,
    ← T.uwalkVertices_eq_treePathVerts T.root_mem hu hpu,
    ← T.uwalkVertices_eq_treePathVerts T.root_mem hv hpv]
  intro x hx
  have hxm := hqv x (List.mem_toFinset.mp hx)
  rcases (hpu.1.reverse).mem_uwalkVertices_append hxm with h1 | h2
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (hpu.1.mem_uwalkVertices_reverse h1))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h2)

/-! ### Multigraph Face Triangulation (`minimalPeriod faceNext ≤ 3`) -/

/-- Every element of a finite type is a periodic point of any permutation. -/
theorem perm_mem_periodicPts {α : Type*} [Finite α] (f : Perm α) (x : α) :
    x ∈ Function.periodicPts f := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (f^[n]) x)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    have h1 : (f^[i]) ((f^[j - i]) x) = (f^[i]) x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
    exact f.injective.iterate i h1
  · refine ⟨i - j, by omega, ?_⟩
    have h1 : (f^[j]) ((f^[i - j]) x) = (f^[j]) x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq.symm]
    exact f.injective.iterate j h1

/-- Applying a permutation preserves `Function.minimalPeriod`. -/
private theorem perm_minimalPeriod_apply {α : Type*} (f : Perm α) (x : α) :
    Function.minimalPeriod f (f x) = Function.minimalPeriod f x := by
  have hiff : ∀ n : ℕ, Function.IsPeriodicPt f n (f x) ↔ Function.IsPeriodicPt f n x := by
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']
    exact ⟨fun h => f.injective h, fun h => congrArg f h⟩
  exact Nat.dvd_antisymm
    (Function.IsPeriodicPt.minimalPeriod_dvd ((hiff _).mpr Function.iterate_minimalPeriod))
    (Function.IsPeriodicPt.minimalPeriod_dvd ((hiff _).mp Function.iterate_minimalPeriod))

/-- Excess face length sum `∑ d, (minimalPeriod faceNext d - 3)`. -/
private noncomputable def faceExcess {G : Graph} (r : RotationSystem G) : ℕ :=
  ∑ d : Dart G, (Function.minimalPeriod r.faceNext d - 3)

/-- Exact cycle-length decomposition of `CycleSurgery.splice f h (f (f h))` when
`4 ≤ minimalPeriod f h`: splits the `m`-cycle of `h` into a `3`-cycle and an `(m - 1)`-cycle,
leaving all other cycles unchanged. -/
private theorem sum_minimalPeriod_splice_lt {α : Type} [Fintype α] [DecidableEq α]
    (f : Perm α) (h : α) (hm : 4 ≤ Function.minimalPeriod f h) :
    (∑ z : Option (Option α),
        (Function.minimalPeriod (splice f h (f (f h))) z - 3)) <
      ∑ a : α, (Function.minimalPeriod f a - 3) := by
  let m := Function.minimalPeriod f h
  let k := f (f h)
  let g := splice f h k
  have hm_pos : 0 < m := by omega
  have hper_f : (f^[m]) h = h := Function.iterate_minimalPeriod
  have hinj : ∀ i j : ℕ, i < m → j < m → (f^[i]) h = (f^[j]) h → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper : Function.IsPeriodicPt f (j - i) h := by
        have h1 : (f^[i]) ((f^[j - i]) h) = (f^[i]) h := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
        exact f.injective.iterate i h1
      have hdvd := hper.minimalPeriod_dvd
      have hpos : 0 < j - i := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · have hper : Function.IsPeriodicPt f (i - j) h := by
        have h1 : (f^[j]) ((f^[i - j]) h) = (f^[j]) h := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq.symm]
        exact f.injective.iterate j h1
      have hdvd := hper.minimalPeriod_dvd
      have hpos : 0 < i - j := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
  have hne01 : h ≠ f h := fun heq => by
    have := hinj 0 1 (by omega) (by omega) (by simpa using heq); omega
  have hne02 : h ≠ k := fun heq => by
    have := hinj 0 2 (by omega) (by omega) (by simpa [k] using heq); omega
  have hne12 : f h ≠ k := fun heq => by
    have := hinj 1 2 (by omega) (by omega) (by simpa [k] using heq); omega
  have hg_none : g none = some (some h) := by
    simp [g, splice, swap_apply_def, hne02]
  have hg_sn : g (some none) = some (some k) := by
    simp [g, splice, swap_apply_def]
  have hg_old : ∀ a : α,
      g (some (some a)) =
        if f a = h then some none
        else if f a = k then none
        else some (some (f a)) := by
    intro a
    by_cases h1 : f a = h
    · simp [g, splice, swap_apply_def, h1]
    · by_cases h2 : f a = k
      · have hkh : k ≠ h := hne02.symm
        simp [g, splice, swap_apply_def, h2, hkh]
      · simp [g, splice, swap_apply_def, h1, h2]
  have hg_h : g (some (some h)) = some (some (f h)) := by
    simp only [hg_old h, hne01.symm, hne12, ↓reduceIte]
  have hg_fh : g (some (some (f h))) = none := by
    rw [hg_old (f h)]
    change (if k = h then some none else if k = k then none else some (some k)) = none
    simp [hne02.symm]
  have hper_c1 : ∀ z ∈ ({none, some (some h), some (some (f h))} : Finset (Option (Option α))),
      Function.minimalPeriod g z = 3 := by
    have hnone3 : Function.minimalPeriod g none = 3 := by
      have h3 : (g^[3]) none = none := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
          hg_none, hg_h, hg_fh]
      have hdvd : Function.minimalPeriod g none ∣ 3 :=
        Function.IsPeriodicPt.minimalPeriod_dvd h3
      have hne1 : g none ≠ none := by rw [hg_none]; simp
      have hne2 : (g^[2]) none ≠ none := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, hg_none, hg_h]
        simp
      have hpos : 0 < Function.minimalPeriod g none :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by omega, h3⟩
      have hle : Function.minimalPeriod g none ≤ 3 := Nat.le_of_dvd (by omega) hdvd
      interval_cases hp : Function.minimalPeriod g none
      · have h1 := Function.iterate_minimalPeriod (f := g) (x := none)
        rw [hp] at h1
        exact (hne1 (by simpa using h1)).elim
      · have h2 := Function.iterate_minimalPeriod (f := g) (x := none)
        rw [hp] at h2
        exact (hne2 (by simpa using h2)).elim
      · rfl
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hnone3
    · rw [← hg_none, perm_minimalPeriod_apply]; exact hnone3
    · rw [← hg_h, perm_minimalPeriod_apply, ← hg_none, perm_minimalPeriod_apply]
      exact hnone3
  have hg_iter_c2 : ∀ j : ℕ, j < m - 1 →
      (g^[j]) (some none) =
        if j = 0 then some none else some (some ((f^[j + 1]) h)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      by_cases hj0 : j = 0
      · subst hj0
        simpa [k] using hg_sn
      · simp only [hj0, ↓reduceIte, Nat.succ_ne_zero]
        rw [hg_old ((f^[j + 1]) h)]
        have hstep : f ((f^[j + 1]) h) = (f^[j + 2]) h :=
          (Function.iterate_succ_apply' f (j + 1) h).symm
        have hne_h : f ((f^[j + 1]) h) ≠ h := by
          rw [hstep]
          intro heq
          have := hinj (j + 2) 0 (by omega) (by omega) (by simpa using heq)
          omega
        have hne_k : f ((f^[j + 1]) h) ≠ k := by
          rw [hstep]
          intro heq
          have := hinj (j + 2) 2 (by omega) (by omega) (by simpa [k] using heq)
          omega
        simp only [hne_h, hne_k, ↓reduceIte]
        exact congrArg (fun x => some (some x)) hstep
  have hsn_per : Function.minimalPeriod g (some none) = m - 1 := by
    have hclose : (g^[m - 1]) (some none) = some none := by
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      rw [hm2, Function.iterate_succ_apply', hg_iter_c2 (m - 2) (by omega)]
      have hnz : m - 2 ≠ 0 := by omega
      simp only [hnz, ↓reduceIte]
      rw [hg_old ((f^[m - 2 + 1]) h)]
      have hhit : f ((f^[m - 2 + 1]) h) = h := by
        rw [← Function.iterate_succ_apply' f (m - 2 + 1) h,
          show (m - 2 + 1).succ = m by omega, hper_f]
      simp only [hhit, ↓reduceIte]
    have hdvd : Function.minimalPeriod g (some none) ∣ m - 1 :=
      Function.IsPeriodicPt.minimalPeriod_dvd hclose
    have hpos : 0 < Function.minimalPeriod g (some none) :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨m - 1, by omega, hclose⟩
    have hle : Function.minimalPeriod g (some none) ≤ m - 1 := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    have hlt : Function.minimalPeriod g (some none) < m - 1 := by omega
    have hpt := Function.iterate_minimalPeriod (f := g) (x := some none)
    have hnz : Function.minimalPeriod g (some none) ≠ 0 := by omega
    rw [hg_iter_c2 _ hlt] at hpt
    simp only [hnz, ↓reduceIte] at hpt
    cases hpt
  have hper_c2 : ∀ j : ℕ, 2 ≤ j → j < m →
      Function.minimalPeriod g (some (some ((f^[j]) h))) = m - 1 := by
    intro j hj2 hjm
    have hnz : j - 1 ≠ 0 := by omega
    have hreach : (g^[j - 1]) (some none) = some (some ((f^[j]) h)) := by
      rw [hg_iter_c2 (j - 1) (by omega)]
      simp only [hnz, ↓reduceIte, show j - 1 + 1 = j by omega]
    rw [← hreach]
    have hgen : ∀ n : ℕ, Function.minimalPeriod g ((g^[n]) (some none)) =
        Function.minimalPeriod g (some none) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply', perm_minimalPeriod_apply, ihn]
    rw [hgen, hsn_per]
  have hper_out : ∀ a : α, ¬ f.SameCycle h a →
      Function.minimalPeriod g (some (some a)) = Function.minimalPeriod f a := by
    intro a hnot
    have hiter : ∀ n : ℕ, (g^[n]) (some (some a)) = some (some ((f^[n]) a)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply', ihn, hg_old]
        have h1 : f ((f^[n]) a) ≠ h := fun heq => hnot <| by
          have hiter_eq : (f^[n + 1]) a = h := by rwa [Function.iterate_succ_apply']
          have hsc : f.SameCycle a h :=
            ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← Perm.iterate_eq_pow]; exact hiter_eq⟩
          exact hsc.symm
        have h2 : f ((f^[n]) a) ≠ k := fun heq => hnot <| by
          have hiter_eq : (f^[n + 1]) a = (f^[2]) h := by rwa [Function.iterate_succ_apply']
          have hsc1 : f.SameCycle h ((f^[2]) h) :=
            ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩
          have hsc2 : f.SameCycle a ((f^[n + 1]) a) :=
            ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩
          exact hsc1.trans (hiter_eq ▸ hsc2.symm)
        simp only [h1, h2, ↓reduceIte]
        rw [← Function.iterate_succ_apply' f n a]
    have hiff : ∀ n : ℕ, Function.IsPeriodicPt g n (some (some a)) ↔ Function.IsPeriodicPt f n a :=
      fun n => by
        simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
        exact ⟨fun h => Option.some.inj (Option.some.inj h), fun h => by rw [h]⟩
    have hd1 : Function.minimalPeriod g (some (some a)) ∣ Function.minimalPeriod f a :=
      Function.IsPeriodicPt.minimalPeriod_dvd ((hiff _).mpr Function.iterate_minimalPeriod)
    have hd2 : Function.minimalPeriod f a ∣ Function.minimalPeriod g (some (some a)) :=
      Function.IsPeriodicPt.minimalPeriod_dvd ((hiff _).mp Function.iterate_minimalPeriod)
    exact Nat.dvd_antisymm hd1 hd2
  have hsum_opt : (∑ z : Option (Option α), (Function.minimalPeriod g z - 3)) =
      (Function.minimalPeriod g none - 3) + (Function.minimalPeriod g (some none) - 3) +
        ∑ a : α, (Function.minimalPeriod g (some (some a)) - 3) := by
    rw [Fintype.sum_option, Fintype.sum_option, add_assoc]
  rw [hsum_opt]
  have hnone0 : Function.minimalPeriod g none - 3 = 0 := by
    rw [hper_c1 none (by simp)]
  rw [hnone0, zero_add, hsn_per]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α => f.SameCycle h a)
    (fun a => Function.minimalPeriod g (some (some a)) - 3)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α => f.SameCycle h a)
    (fun a => Function.minimalPeriod f a - 3)]
  have hout_eq :
      (∑ a ∈ Finset.univ.filter (fun a : α => ¬ f.SameCycle h a),
        (Function.minimalPeriod g (some (some a)) - 3)) =
      ∑ a ∈ Finset.univ.filter (fun a : α => ¬ f.SameCycle h a),
        (Function.minimalPeriod f a - 3) :=
    Finset.sum_congr rfl fun a ha => by rw [hper_out a (Finset.mem_filter.mp ha).2]
  rw [hout_eq]
  have horb_eq : Finset.univ.filter (fun a : α => f.SameCycle h a) =
      (Finset.range m).image (fun i => (f^[i]) h) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hsc
      obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
      refine ⟨n % m, Nat.mod_lt n hm_pos, ?_⟩
      rw [← Perm.iterate_eq_pow]
      exact Function.iterate_mod_minimalPeriod_eq (f := f) (x := h) (n := n)
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, by rw [zpow_natCast, Perm.iterate_eq_pow]⟩
  have hsum_f : (∑ a ∈ Finset.univ.filter (fun a : α => f.SameCycle h a),
      (Function.minimalPeriod f a - 3)) = m * (m - 3) := by
    rw [horb_eq, Finset.sum_image (fun i hi j hj heq =>
      hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq)]
    have hconst : ∀ i ∈ Finset.range m, Function.minimalPeriod f ((f^[i]) h) - 3 = m - 3 := by
      intro i _
      have hgen : ∀ n : ℕ, Function.minimalPeriod f ((f^[n]) h) = m := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply', perm_minimalPeriod_apply, ihn]
      rw [hgen i]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum_g : (∑ a ∈ Finset.univ.filter (fun a : α => f.SameCycle h a),
      (Function.minimalPeriod g (some (some a)) - 3)) = (m - 2) * (m - 4) := by
    rw [horb_eq, Finset.sum_image (fun i hi j hj heq =>
      hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq)]
    have hsplit : Finset.range m = insert 0 (insert 1 (Finset.Ico 2 m)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : Function.minimalPeriod g (some (some ((f^[0]) h))) - 3 = 0 := by
      simpa using congrArg (· - 3) (hper_c1 (some (some h)) (by simp))
    have h1 : Function.minimalPeriod g (some (some ((f^[1]) h))) - 3 = 0 := by
      simpa using congrArg (· - 3) (hper_c1 (some (some (f h))) (by simp))
    rw [h0, h1, zero_add, zero_add]
    have hconst : ∀ i ∈ Finset.Ico 2 m,
        Function.minimalPeriod g (some (some ((f^[i]) h))) - 3 = m - 4 := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨h2, hlt⟩
      rw [hper_c2 i h2 hlt]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [hsum_f, hsum_g]
  have hineq : (m - 1 - 3) + (m - 2) * (m - 4) < m * (m - 3) := by
    have h1 : m - 1 - 3 = m - 4 := by omega
    rw [h1]
    have h2 : (m - 4) + (m - 2) * (m - 4) = (m - 1) * (m - 4) := by
      have : m - 1 = 1 + (m - 2) := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [h2]
    calc (m - 1) * (m - 4) ≤ (m - 1) * (m - 3) := Nat.mul_le_mul_left _ (by omega)
      _ < m * (m - 3) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- Every valid multigraph with a genus-zero rotation system extends (by adding chords on the same
vertex set, keeping `G.edges` as a prefix) to a valid multigraph with a genus-zero rotation system
whose every face has length at most `3`. -/
theorem exists_triangulated_rotation {G : Graph} (hG : ValidGraph G)
    (r : RotationSystem G) (hr : r.NumericalGenusZero) :
    ∃ (G' : Graph) (r' : RotationSystem G'),
      G'.vertices = G.vertices ∧
      G.edges <+: G'.edges ∧
      ValidGraph G' ∧
      r'.NumericalGenusZero ∧
      ∀ d : Dart G', Function.minimalPeriod r'.faceNext d ≤ 3 := by
  induction hex : faceExcess r using Nat.strong_induction_on generalizing G r with
  | ind n ih =>
    by_cases hall : ∀ d : Dart G, Function.minimalPeriod r.faceNext d ≤ 3
    · exact ⟨G, r, rfl, List.prefix_rfl, hG, hr, hall⟩
    · push Not at hall
      obtain ⟨h, hh⟩ := hall
      let k := r.faceNext (r.faceNext h)
      have hf : r.faceNext.SameCycle h k := ⟨2, by rw [zpow_ofNat, sq]; rfl⟩
      let G₁ := cornerGraph h k
      let r₁ := r.insertEdge h k
      have hG₁ : ValidGraph G₁ := ValidGraph.of_incidence_sub
        (cornerGraph_endpoints_declared h k hG.incidence_sub)
      have hr₁ : r₁.NumericalGenusZero :=
        r.numericalGenusZero_insertEdge hG.incidence_sub hr h k hf
      have hex_lt : faceExcess r₁ < n := by
        rw [← hex]
        unfold faceExcess
        have hconj := r.faceNext_insertEdge h k
        have hper_eq : ∀ d : Dart G₁,
            Function.minimalPeriod r₁.faceNext d =
              Function.minimalPeriod (splice r.faceNext h k) (cornerDartEquiv h k d) := by
          intro d
          rw [← hconj]
          have hiter : ∀ t : ℕ,
              (((cornerDartEquiv h k).permCongr r₁.faceNext)^[t]) (cornerDartEquiv h k d) =
                cornerDartEquiv h k ((r₁.faceNext^[t]) d) := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht =>
              rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply']
              simp [Equiv.permCongr_apply]
          have hiff : ∀ t : ℕ,
              Function.IsPeriodicPt ((cornerDartEquiv h k).permCongr r₁.faceNext) t
                (cornerDartEquiv h k d) ↔
              Function.IsPeriodicPt r₁.faceNext t d := by
            intro t
            simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
            exact ⟨fun heq => (cornerDartEquiv h k).injective heq, fun heq => by rw [heq]⟩
          have hd1 : Function.minimalPeriod r₁.faceNext d ∣
              Function.minimalPeriod ((cornerDartEquiv h k).permCongr r₁.faceNext)
                (cornerDartEquiv h k d) :=
            Function.IsPeriodicPt.minimalPeriod_dvd
              ((hiff _).mp Function.iterate_minimalPeriod)
          have hd2 : Function.minimalPeriod ((cornerDartEquiv h k).permCongr r₁.faceNext)
                (cornerDartEquiv h k d) ∣
              Function.minimalPeriod r₁.faceNext d :=
            Function.IsPeriodicPt.minimalPeriod_dvd
              ((hiff _).mpr Function.iterate_minimalPeriod)
          exact Nat.dvd_antisymm hd1 hd2
        have hsum_eq : (∑ d : Dart G₁, (Function.minimalPeriod r₁.faceNext d - 3)) =
            ∑ z : Option (Option (Dart G)),
              (Function.minimalPeriod (splice r.faceNext h k) z - 3) := by
          rw [← Equiv.sum_comp (cornerDartEquiv h k).symm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hper_eq, Equiv.apply_symm_apply]
        rw [hsum_eq]
        exact sum_minimalPeriod_splice_lt r.faceNext h hh
      obtain ⟨G', r', hv', hpref', hVG', hrG', hlen'⟩ :=
        ih (faceExcess r₁) hex_lt hG₁ r₁ hr₁ rfl
      have hv1 : G₁.vertices = G.vertices := rfl
      have hpref1 : G.edges <+: G₁.edges := ⟨[(h.vertex, k.vertex)], rfl⟩
      exact ⟨G', r', hv'.trans hv1, hpref1.trans hpref', hVG', hrG', hlen'⟩

end Papers.arxiv_2302_04747
