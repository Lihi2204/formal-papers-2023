module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted Multidigraphs and Vertex/Arc Weighted Hilbert Spaces

Foundational definitions for the paper *Geometric and spectral analysis on weighted digraphs*
(`arXiv:2305.16773v1`), built on `DirectedMultigraph`, `Digraph`, and Mathlib's finite-dimensional
complex inner product space and orthonormal basis infrastructure.

## Main declarations

- `Papers.arxiv_2305_16773.WeightedDigraph`: weighted discrete multidigraph `(G, m)` with
  `DirectedMultigraph V A` and strictly positive vertex and arc weights `mV`, `mA`, together with
  combinatorial weights (`ofCombinatorial`), arc reversal (`reverse`), induced subdigraphs
  (`induce`), arc reweighting (`withArcWeight`), and underlying simple adjacency `adjDigraph`.
- Arc subsets and measures (`inArcs`, `outArcs`, `arcsBetween`, `inVertices`, `outVertices`,
  `inNeighbors`, `outNeighbors`, `neighbors`, `deg`, `vertexMeasure`, `arcMeasure`, `relIn`,
  `relOut`, `relTotal`).
- `Papers.arxiv_2305_16773.WeightedL2`: weighted Hilbert space `ℓ₂(X, m)` of complex-valued
  functions with `InnerProductSpace ℂ`, `FiniteDimensional ℂ`, canonical orthonormal basis
  `weightedOnb` (`δ_x`), and unitary identification with `EuclideanSpace ℂ X`.

## Source correspondence

- `main.tex`:
  - `\label{def:disc_graphs}`, `\label{in-out-vertices}`: `WeightedDigraph`, `inArcs`,
    `outArcs`, `arcsBetween`, `deg`, `inNeighbors`, `outNeighbors`, `neighbors`, `inVertices`,
    `outVertices`, `induce`.
  - `\label{def:weight_func}`, `\label{ex:comb_w}`: `mV`, `mA`,
    `vertexMeasure`, `arcMeasure`, `relIn`, `relOut`, `relTotal`, `ofCombinatorial`.
  - `\label{def:hil_spaces}`, `\label{rem:ONB}`: `WeightedL2`, `weightedInner`,
    `weightedDelta`, `weightedOnb`.

## Formalization notes

- In `\label{def:disc_graphs}`, $N_v := \{u \in V \mid A(u,v) \subset A\}$ is printed in the
  source text instead of $A(u,v) \neq \varnothing$; formalized with nonempty arc conditions
  (`arcsBetween` nonempty).
-/

public section

namespace Papers.arxiv_2305_16773

open Finset

section WeightedDigraph

/-- A weighted (discrete) multidigraph `(G, m)` on vertex type `V` and arc type `A`, bundling
a `DirectedMultigraph V A` (`src = ∂₋`, `tgt = ∂₊`) with strictly positive vertex and arc
weights. -/
@[ext]
structure WeightedDigraph (V A : Type*) where
  /-- Underlying directed multigraph `(V, A, ∂)` with `src = ∂₋` and `tgt = ∂₊`. -/
  graph : DirectedMultigraph V A
  /-- Positive vertex weight function `m : V → (0, ∞)`. -/
  mV : V → ℝ
  /-- Positive arc weight function `m : A → (0, ∞)`. -/
  mA : A → ℝ
  /-- Strict positivity of every vertex weight. -/
  mV_pos : ∀ v : V, 0 < mV v
  /-- Strict positivity of every arc weight. -/
  mA_pos : ∀ a : A, 0 < mA a

namespace WeightedDigraph

variable {V A : Type*}

/-- Combinatorial weights (`m(v) = 1`, `m(a) = 1`) on a `DirectedMultigraph V A`. -/
def ofCombinatorial (G : DirectedMultigraph V A) : WeightedDigraph V A where
  graph := G
  mV := fun _ ↦ 1
  mA := fun _ ↦ 1
  mV_pos := fun _ ↦ zero_lt_one
  mA_pos := fun _ ↦ zero_lt_one

theorem ofCombinatorial_def (G : DirectedMultigraph V A) :
    ofCombinatorial G = ⟨G, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩ := by
  rw [ofCombinatorial]

@[simp] theorem ofCombinatorial_graph (G : DirectedMultigraph V A) :
    (ofCombinatorial G).graph = G := by
  rw [ofCombinatorial]

@[simp] theorem ofCombinatorial_mV (G : DirectedMultigraph V A) (v : V) :
    (ofCombinatorial G).mV v = 1 := by
  rw [ofCombinatorial]

@[simp] theorem ofCombinatorial_mA (G : DirectedMultigraph V A) (a : A) :
    (ofCombinatorial G).mA a = 1 := by
  rw [ofCombinatorial]

/-- Replace the arc weight function `mA` on `(G, m)` while keeping `graph` and `mV`. -/
def withArcWeight (G : WeightedDigraph V A) (c : A → ℝ) (hc : ∀ a : A, 0 < c a) :
    WeightedDigraph V A where
  graph := G.graph
  mV := G.mV
  mA := c
  mV_pos := G.mV_pos
  mA_pos := hc

@[simp] theorem withArcWeight_graph (G : WeightedDigraph V A) (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    (G.withArcWeight c hc).graph = G.graph := by
  rw [withArcWeight]

@[simp] theorem withArcWeight_mV (G : WeightedDigraph V A) (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    (G.withArcWeight c hc).mV = G.mV := by
  rw [withArcWeight]

@[simp] theorem withArcWeight_mA (G : WeightedDigraph V A) (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    (G.withArcWeight c hc).mA = c := by
  rw [withArcWeight]

/-- Reverse every arc orientation (`src` and `tgt` swapped) while keeping all weights. -/
def reverse (G : WeightedDigraph V A) : WeightedDigraph V A where
  graph := ⟨G.graph.tgt, G.graph.src⟩
  mV := G.mV
  mA := G.mA
  mV_pos := G.mV_pos
  mA_pos := G.mA_pos

@[simp] theorem reverse_src (G : WeightedDigraph V A) (a : A) :
    G.reverse.graph.src a = G.graph.tgt a := by
  rw [reverse]

@[simp] theorem reverse_tgt (G : WeightedDigraph V A) (a : A) :
    G.reverse.graph.tgt a = G.graph.src a := by
  rw [reverse]

@[simp] theorem reverse_mV (G : WeightedDigraph V A) : G.reverse.mV = G.mV := by
  rw [reverse]

@[simp] theorem reverse_mA (G : WeightedDigraph V A) : G.reverse.mA = G.mA := by
  rw [reverse]

@[simp] theorem reverse_reverse (G : WeightedDigraph V A) : G.reverse.reverse = G := by
  ext <;> simp

/-- Underlying simple directed adjacency graph `Digraph V` of `G`: `u` is adjacent to `v` iff
some arc `a : A` satisfies `∂₋ a = u` and `∂₊ a = v`. -/
def adjDigraph (G : WeightedDigraph V A) : Digraph V where
  Adj u v := ∃ a : A, G.graph.src a = u ∧ G.graph.tgt a = v

theorem adjDigraph_def (G : WeightedDigraph V A) :
    G.adjDigraph = ⟨fun u v ↦ ∃ a : A, G.graph.src a = u ∧ G.graph.tgt a = v⟩ := by
  rw [adjDigraph]

@[simp] theorem adjDigraph_adj (G : WeightedDigraph V A) (u v : V) :
    G.adjDigraph.Adj u v ↔ ∃ a : A, G.graph.src a = u ∧ G.graph.tgt a = v := by
  rw [adjDigraph]

@[simp] theorem adjDigraph_reverse (G : WeightedDigraph V A) :
    G.reverse.adjDigraph = G.adjDigraph.reverse := by
  ext u v
  simp only [adjDigraph_adj, Digraph.reverse_adj, reverse_src, reverse_tgt, and_comm]

/-- Subdigraph induced by a subset of vertices `U : Set V` with restricted weights. -/
def induce (G : WeightedDigraph V A) (U : Set V) :
    WeightedDigraph U {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U} where
  graph :=
    { src := fun a ↦ ⟨G.graph.src a.1, a.2.1⟩
      tgt := fun a ↦ ⟨G.graph.tgt a.1, a.2.2⟩ }
  mV := fun v ↦ G.mV v.1
  mA := fun a ↦ G.mA a.1
  mV_pos := fun v ↦ G.mV_pos v.1
  mA_pos := fun a ↦ G.mA_pos a.1

@[simp] theorem induce_src (G : WeightedDigraph V A) (U : Set V)
    (a : {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}) :
    ((G.induce U).graph.src a).1 = G.graph.src a.1 := by
  rw [induce]

@[simp] theorem induce_tgt (G : WeightedDigraph V A) (U : Set V)
    (a : {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}) :
    ((G.induce U).graph.tgt a).1 = G.graph.tgt a.1 := by
  rw [induce]

@[simp] theorem induce_mV (G : WeightedDigraph V A) (U : Set V) (v : U) :
    (G.induce U).mV v = G.mV v.1 := by
  rw [induce]

@[simp] theorem induce_mA (G : WeightedDigraph V A) (U : Set V)
    (a : {a : A // G.graph.src a ∈ U ∧ G.graph.tgt a ∈ U}) :
    (G.induce U).mA a = G.mA a.1 := by
  rw [induce]

@[simp] theorem adjDigraph_induce (G : WeightedDigraph V A) (U : Set V) :
    (G.induce U).adjDigraph = G.adjDigraph.induce U := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [adjDigraph_adj, Digraph.induce_adj]
  constructor
  · rintro ⟨⟨a, _⟩, ha⟩
    refine ⟨a, ?_⟩
    simpa [Subtype.ext_iff] using ha
  · rintro ⟨a, hsrc, htgt⟩
    exact ⟨⟨a, hsrc ▸ hu, htgt ▸ hv⟩, Subtype.ext (by simpa using hsrc),
      Subtype.ext (by simpa using htgt)⟩

section NoFintypeA

/-- Set `V₊ = {∂₊ a | a ∈ A}` of vertices with at least one incoming arc. -/
def inVertices (G : WeightedDigraph V A) : Set V :=
  {v : V | ∃ a : A, G.graph.tgt a = v}

/-- Set `V₋ = {∂₋ a | a ∈ A}` of vertices with at least one outgoing arc. -/
def outVertices (G : WeightedDigraph V A) : Set V :=
  {v : V | ∃ a : A, G.graph.src a = v}

@[simp] theorem mem_inVertices {G : WeightedDigraph V A} {v : V} :
    v ∈ G.inVertices ↔ ∃ a : A, G.graph.tgt a = v := by
  rw [inVertices]; exact .rfl

@[simp] theorem mem_outVertices {G : WeightedDigraph V A} {v : V} :
    v ∈ G.outVertices ↔ ∃ a : A, G.graph.src a = v := by
  rw [outVertices]; exact .rfl

@[simp] theorem inVertices_reverse (G : WeightedDigraph V A) :
    G.reverse.inVertices = G.outVertices := by
  ext v; simp

@[simp] theorem outVertices_reverse (G : WeightedDigraph V A) :
    G.reverse.outVertices = G.inVertices := by
  ext v; simp

/-- Discrete vertex measure `m(U) = ∑_{v ∈ U} m(v)`. -/
def vertexMeasure (G : WeightedDigraph V A) (U : Finset V) : ℝ :=
  ∑ v ∈ U, G.mV v

/-- Discrete arc measure `m(B) = ∑_{a ∈ B} m(a)`. -/
def arcMeasure (G : WeightedDigraph V A) (B : Finset A) : ℝ :=
  ∑ a ∈ B, G.mA a

theorem vertexMeasure_def (G : WeightedDigraph V A) (U : Finset V) :
    G.vertexMeasure U = ∑ v ∈ U, G.mV v := by
  rw [vertexMeasure]

theorem arcMeasure_def (G : WeightedDigraph V A) (B : Finset A) :
    G.arcMeasure B = ∑ a ∈ B, G.mA a := by
  rw [arcMeasure]

@[simp] theorem vertexMeasure_reverse (G : WeightedDigraph V A) (U : Finset V) :
    G.reverse.vertexMeasure U = G.vertexMeasure U := by
  simp [vertexMeasure]

@[simp] theorem arcMeasure_reverse (G : WeightedDigraph V A) (B : Finset A) :
    G.reverse.arcMeasure B = G.arcMeasure B := by
  simp [arcMeasure]

theorem arcMeasure_nonneg (G : WeightedDigraph V A) (B : Finset A) :
    0 ≤ G.arcMeasure B := by
  rw [arcMeasure]
  exact Finset.sum_nonneg fun a _ ↦ (G.mA_pos a).le

theorem arcMeasure_pos_of_nonempty (G : WeightedDigraph V A) {B : Finset A} (hB : B.Nonempty) :
    0 < G.arcMeasure B := by
  rw [arcMeasure]
  exact Finset.sum_pos (fun a _ ↦ G.mA_pos a) hB

end NoFintypeA

section IncidenceAndWeights

variable [Fintype A]

/-- Set of arcs `A⁺(B, C) = {a ∈ A | ∂₋ a ∈ B, ∂₊ a ∈ C}` from `B` to `C`. -/
noncomputable def inArcs (G : WeightedDigraph V A) (B C : Set V) : Finset A := by
  classical exact Finset.univ.filter fun a ↦ G.graph.src a ∈ B ∧ G.graph.tgt a ∈ C

/-- Set of arcs `A⁻(B, C) = {a ∈ A | ∂₊ a ∈ B, ∂₋ a ∈ C}` from `C` to `B`. -/
noncomputable def outArcs (G : WeightedDigraph V A) (B C : Set V) : Finset A := by
  classical exact Finset.univ.filter fun a ↦ G.graph.tgt a ∈ B ∧ G.graph.src a ∈ C

/-- Set of arcs `A(B, C) = A⁺(B, C) ∪ A⁻(B, C)` between `B` and `C` in either direction. -/
noncomputable def arcsBetween (G : WeightedDigraph V A) (B C : Set V) : Finset A := by
  classical exact G.inArcs B C ∪ G.outArcs B C

@[simp] theorem mem_inArcs {G : WeightedDigraph V A} {B C : Set V} {a : A} :
    a ∈ G.inArcs B C ↔ G.graph.src a ∈ B ∧ G.graph.tgt a ∈ C := by
  classical simp [inArcs]

@[simp] theorem mem_outArcs {G : WeightedDigraph V A} {B C : Set V} {a : A} :
    a ∈ G.outArcs B C ↔ G.graph.tgt a ∈ B ∧ G.graph.src a ∈ C := by
  classical simp [outArcs]

@[simp] theorem mem_arcsBetween {G : WeightedDigraph V A} {B C : Set V} {a : A} :
    a ∈ G.arcsBetween B C ↔
      (G.graph.src a ∈ B ∧ G.graph.tgt a ∈ C) ∨ (G.graph.tgt a ∈ B ∧ G.graph.src a ∈ C) := by
  classical
  rw [arcsBetween, Finset.mem_union, mem_inArcs, mem_outArcs]

theorem outArcs_eq_inArcs_swap (G : WeightedDigraph V A) (B C : Set V) :
    G.outArcs B C = G.inArcs C B := by
  ext a; simp [and_comm]

@[simp] theorem inArcs_reverse (G : WeightedDigraph V A) (B C : Set V) :
    G.reverse.inArcs B C = G.outArcs B C := by
  ext a; simp

@[simp] theorem outArcs_reverse (G : WeightedDigraph V A) (B C : Set V) :
    G.reverse.outArcs B C = G.inArcs B C := by
  ext a; simp

theorem inEdges_eq_inArcs [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.graph.inEdges v = G.inArcs Set.univ {v} := by
  ext a; simp [DirectedMultigraph.mem_inEdges]

theorem outEdges_eq_outArcs [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.graph.outEdges v = G.outArcs Set.univ {v} := by
  ext a; simp [DirectedMultigraph.mem_outEdges]

@[simp] theorem inEdges_reverse [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.reverse.graph.inEdges v = G.graph.outEdges v := by
  ext a; simp [DirectedMultigraph.mem_inEdges, DirectedMultigraph.mem_outEdges]

@[simp] theorem outEdges_reverse [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.reverse.graph.outEdges v = G.graph.inEdges v := by
  ext a; simp [DirectedMultigraph.mem_inEdges, DirectedMultigraph.mem_outEdges]

/-- Total degree `deg(v) = |A_v⁺ ⊔ A_v⁻| = deg⁺(v) + deg⁻(v)`. -/
def deg [DecidableEq V] (G : WeightedDigraph V A) (v : V) : ℕ :=
  G.graph.indeg v + G.graph.outdeg v

theorem deg_def [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.deg v = G.graph.indeg v + G.graph.outdeg v := by
  rw [deg]

@[simp] theorem deg_reverse [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.reverse.deg v = G.deg v := by
  simp [deg, DirectedMultigraph.indeg_def, DirectedMultigraph.outdeg_def, add_comm]

/-- In-neighborhood `N_v⁺ = {u ∈ V | A⁺(u, v) ≠ ∅}` of vertices with an arc into `v`. -/
noncomputable def inNeighbors (G : WeightedDigraph V A) (v : V) : Set V :=
  {u : V | (G.inArcs {u} {v}).Nonempty}

/-- Out-neighborhood `N_v⁻ = {u ∈ V | A⁻(u, v) ≠ ∅}` of vertices reached by an arc from `v`. -/
noncomputable def outNeighbors (G : WeightedDigraph V A) (v : V) : Set V :=
  {u : V | (G.outArcs {u} {v}).Nonempty}

/-- Undirected neighborhood `N_v = N_v⁺ ∪ N_v⁻` of vertices adjacent to `v`. -/
noncomputable def neighbors (G : WeightedDigraph V A) (v : V) : Set V :=
  {u : V | (G.arcsBetween {u} {v}).Nonempty}

@[simp] theorem mem_inNeighbors {G : WeightedDigraph V A} {u v : V} :
    u ∈ G.inNeighbors v ↔ ∃ a : A, G.graph.src a = u ∧ G.graph.tgt a = v := by
  simp [inNeighbors, Finset.Nonempty]

@[simp] theorem mem_outNeighbors {G : WeightedDigraph V A} {u v : V} :
    u ∈ G.outNeighbors v ↔ ∃ a : A, G.graph.src a = v ∧ G.graph.tgt a = u := by
  simp [outNeighbors, Finset.Nonempty, and_comm]

@[simp] theorem mem_neighbors {G : WeightedDigraph V A} {u v : V} :
    u ∈ G.neighbors v ↔
      (∃ a : A, G.graph.src a = u ∧ G.graph.tgt a = v) ∨
        (∃ a : A, G.graph.src a = v ∧ G.graph.tgt a = u) := by
  simp only [neighbors, Set.mem_ofPred_eq, Finset.Nonempty, mem_arcsBetween,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact .inl ⟨a, h1, h2⟩
    · exact .inr ⟨a, h2, h1⟩
  · rintro (⟨a, h1, h2⟩ | ⟨a, h1, h2⟩)
    · exact ⟨a, .inl ⟨h1, h2⟩⟩
    · exact ⟨a, .inr ⟨h2, h1⟩⟩

theorem arcMeasure_inEdges_pos_iff [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    0 < G.arcMeasure (G.graph.inEdges v) ↔ v ∈ G.inVertices := by
  constructor
  · intro h
    by_contra hv
    have hempty : G.graph.inEdges v = ∅ := by
      ext a
      simp only [DirectedMultigraph.mem_inEdges, notMem_empty, iff_false]
      exact fun ha ↦ hv (mem_inVertices.mpr ⟨a, ha⟩)
    simp [arcMeasure, hempty] at h
  · rintro ⟨a, ha⟩
    exact G.arcMeasure_pos_of_nonempty ⟨a, (G.graph.mem_inEdges v a).mpr ha⟩

theorem arcMeasure_outEdges_pos_iff [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    0 < G.arcMeasure (G.graph.outEdges v) ↔ v ∈ G.outVertices := by
  simpa using G.reverse.arcMeasure_inEdges_pos_iff v

/-- In-relative weight `rel_m^+(v) = m(A_v^+) / m(v)`. -/
noncomputable def relIn [DecidableEq V] (G : WeightedDigraph V A) (v : V) : ℝ :=
  G.arcMeasure (G.graph.inEdges v) / G.mV v

/-- Out-relative weight `rel_m^-(v) = m(A_v^-) / m(v)`. -/
noncomputable def relOut [DecidableEq V] (G : WeightedDigraph V A) (v : V) : ℝ :=
  G.arcMeasure (G.graph.outEdges v) / G.mV v

/-- Undirected relative weight `rel_m(v) = rel_m^+(v) + rel_m^-(v)`. -/
noncomputable def relTotal [DecidableEq V] (G : WeightedDigraph V A) (v : V) : ℝ :=
  G.relIn v + G.relOut v

theorem relIn_def [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.relIn v = G.arcMeasure (G.graph.inEdges v) / G.mV v := by
  rw [relIn]

theorem relOut_def [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.relOut v = G.arcMeasure (G.graph.outEdges v) / G.mV v := by
  rw [relOut]

theorem relTotal_def [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.relTotal v = G.relIn v + G.relOut v := by
  rw [relTotal]

@[simp] theorem relIn_reverse [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.reverse.relIn v = G.relOut v := by
  simp [relIn, relOut]

@[simp] theorem relOut_reverse [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.reverse.relOut v = G.relIn v := by
  simp [relIn, relOut]

@[simp] theorem relTotal_reverse [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    G.reverse.relTotal v = G.relTotal v := by
  simp [relTotal, add_comm]

theorem relIn_nonneg [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    0 ≤ G.relIn v := by
  rw [relIn_def]
  exact div_nonneg (G.arcMeasure_nonneg _) (G.mV_pos v).le

theorem relOut_nonneg [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    0 ≤ G.relOut v := by
  rw [relOut_def]
  exact div_nonneg (G.arcMeasure_nonneg _) (G.mV_pos v).le

theorem relTotal_nonneg [DecidableEq V] (G : WeightedDigraph V A) (v : V) :
    0 ≤ G.relTotal v := by
  rw [relTotal_def]
  exact add_nonneg (G.relIn_nonneg v) (G.relOut_nonneg v)

theorem relIn_ofCombinatorial [DecidableEq V] (G : DirectedMultigraph V A) (v : V) :
    (ofCombinatorial G).relIn v = (G.indeg v : ℝ) := by
  simp [relIn, arcMeasure, DirectedMultigraph.indeg_def]

theorem relOut_ofCombinatorial [DecidableEq V] (G : DirectedMultigraph V A) (v : V) :
    (ofCombinatorial G).relOut v = (G.outdeg v : ℝ) := by
  simp [relOut, arcMeasure, DirectedMultigraph.outdeg_def]

theorem relTotal_ofCombinatorial [DecidableEq V] (G : DirectedMultigraph V A) (v : V) :
    (ofCombinatorial G).relTotal v = ((ofCombinatorial G).deg v : ℝ) := by
  simp [relTotal, deg, relIn_ofCombinatorial, relOut_ofCombinatorial]

end IncidenceAndWeights

end WeightedDigraph

end WeightedDigraph

section WeightedHilbertSpace

/-- The weighted Hilbert space `ℓ₂(X, m)` of complex-valued functions on a finite set `X` with
strictly positive weights `m : X → (0, ∞)`. Under Mathlib's `InnerProductSpace ℂ` convention
(conjugate-linear in the first slot, linear in the second), `⟪φ, ψ⟫_ℂ = ∑ x, conj(φ x) * ψ x *
m x`, so the paper's inner product `∑ x, φ x * conj(ψ x) * m x` is `⟪ψ, φ⟫_ℂ`. -/
structure WeightedL2 {X : Type*} (m : X → ℝ) (hm : ∀ x : X, 0 < m x) where
  /-- Underlying function `X → ℂ`. -/
  toFun : X → ℂ

namespace WeightedL2

variable {X : Type*} {m : X → ℝ} {hm : ∀ x : X, 0 < m x}

instance instFunLike : FunLike (WeightedL2 m hm) X ℂ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; exact congrArg WeightedL2.mk h

@[ext]
theorem ext {φ ψ : WeightedL2 m hm} (h : ∀ x : X, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] theorem coe_mk (f : X → ℂ) :
    (WeightedL2.mk (m := m) (hm := hm) f : X → ℂ) = f :=
  rfl

instance instZero : Zero (WeightedL2 m hm) where zero := ⟨0⟩
instance instAdd : Add (WeightedL2 m hm) where add φ ψ := ⟨φ.toFun + ψ.toFun⟩
instance instNeg : Neg (WeightedL2 m hm) where neg φ := ⟨-φ.toFun⟩
instance instSub : Sub (WeightedL2 m hm) where sub φ ψ := ⟨φ.toFun - ψ.toFun⟩
instance instSMulNat : SMul ℕ (WeightedL2 m hm) where smul n φ := ⟨n • φ.toFun⟩
instance instSMulInt : SMul ℤ (WeightedL2 m hm) where smul n φ := ⟨n • φ.toFun⟩
instance instSMulComplex : SMul ℂ (WeightedL2 m hm) where smul c φ := ⟨c • φ.toFun⟩

@[simp] theorem zero_apply (x : X) : (0 : WeightedL2 m hm) x = 0 := rfl
@[simp] theorem add_apply (φ ψ : WeightedL2 m hm) (x : X) : (φ + ψ) x = φ x + ψ x := rfl
@[simp] theorem neg_apply (φ : WeightedL2 m hm) (x : X) : (-φ) x = -φ x := rfl
@[simp] theorem sub_apply (φ ψ : WeightedL2 m hm) (x : X) : (φ - ψ) x = φ x - ψ x := rfl
@[simp] theorem smul_apply (c : ℂ) (φ : WeightedL2 m hm) (x : X) : (c • φ) x = c * φ x := rfl

instance instAddCommGroup : AddCommGroup (WeightedL2 m hm) where
  add_assoc φ ψ χ := by ext x; simp [add_assoc]
  zero_add φ := by ext x; simp
  add_zero φ := by ext x; simp
  nsmul := (· • ·)
  nsmul_zero φ := by ext x; change (0 : ℕ) • φ.toFun x = 0; simp
  nsmul_succ n φ := by
    ext x; change (n + 1) • φ.toFun x = n • φ.toFun x + φ.toFun x
    simp [nsmul_eq_mul]; ring
  zsmul := (· • ·)
  zsmul_zero' φ := by ext x; change (0 : ℤ) • φ.toFun x = 0; simp
  zsmul_succ' n φ := by
    ext x; change ((n + 1 : ℕ) : ℤ) • φ.toFun x = (n : ℤ) • φ.toFun x + φ.toFun x
    simp [zsmul_eq_mul]; ring
  zsmul_neg' n φ := by
    ext x; change Int.negSucc n • φ.toFun x = -(((n + 1 : ℕ) : ℤ) • φ.toFun x)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel φ := by ext x; simp
  add_comm φ ψ := by ext x; simp [add_comm]
  sub_eq_add_neg φ ψ := by ext x; simp [sub_eq_add_neg]

instance instModule : Module ℂ (WeightedL2 m hm) where
  one_smul φ := by ext x; simp
  mul_smul c d φ := by ext x; simp [mul_assoc]
  smul_zero c := by ext x; simp
  smul_add c φ ψ := by ext x; simp [mul_add]
  add_smul c d φ := by ext x; simp [add_mul]
  zero_smul φ := by ext x; simp

/-- Canonical linear equivalence `WeightedL2 m hm ≃ₗ[ℂ] (X → ℂ)`. -/
def toFunLinearEquiv : WeightedL2 m hm ≃ₗ[ℂ] (X → ℂ) where
  toFun := WeightedL2.toFun
  invFun := WeightedL2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toFunLinearEquiv_apply (φ : WeightedL2 m hm) :
    (toFunLinearEquiv : WeightedL2 m hm ≃ₗ[ℂ] (X → ℂ)) φ = φ.toFun := by
  rw [toFunLinearEquiv]; rfl

@[simp] theorem toFunLinearEquiv_symm_apply (f : X → ℂ) :
    (toFunLinearEquiv (m := m) (hm := hm)).symm f = ⟨f⟩ := by
  rw [toFunLinearEquiv]; rfl

instance instFiniteDimensional [Finite X] : FiniteDimensional ℂ (WeightedL2 m hm) :=
  (toFunLinearEquiv (m := m) (hm := hm)).symm.finiteDimensional

/-- Canonical orthonormal basis vector `δ_x` of `ℓ₂(X, m)`, equal to `m(x)⁻¹ᐟ²` at `x` and `0`
elsewhere. -/
noncomputable def delta [DecidableEq X] (x : X) : WeightedL2 m hm :=
  ⟨fun y ↦ if y = x then ((Real.sqrt (m x))⁻¹ : ℂ) else 0⟩

@[simp] theorem delta_apply [DecidableEq X] (x y : X) :
    delta (m := m) (hm := hm) x y = if y = x then ((Real.sqrt (m x))⁻¹ : ℂ) else 0 := by
  rw [delta]; rfl

/-- Constant function `x ↦ c` in `WeightedL2 m hm`. -/
def const (c : ℂ) : WeightedL2 m hm := ⟨fun _ ↦ c⟩

@[simp] theorem const_apply (c : ℂ) (x : X) : const (m := m) (hm := hm) c x = c := by
  rw [const]; rfl

/-- Indicator function `1_U` of a subset `U : Set X` in `WeightedL2 m hm`. -/
noncomputable def indicator (U : Set X) : WeightedL2 m hm := by
  classical exact ⟨fun x ↦ if x ∈ U then 1 else 0⟩

@[simp] theorem indicator_apply (U : Set X) [DecidablePred (· ∈ U)] (x : X) :
    indicator (m := m) (hm := hm) U x = if x ∈ U then 1 else 0 := by
  classical
  rw [indicator]
  simp

section InnerProduct

variable [Fintype X]

/-- `InnerProductSpace.Core ℂ` structure on `WeightedL2 m hm`. -/
@[expose, instance_reducible]
noncomputable def core : InnerProductSpace.Core ℂ (WeightedL2 m hm) where
  inner φ ψ := ∑ x : X, starRingEnd ℂ (φ x) * ψ x * (m x : ℂ)
  conj_inner_symm φ ψ := by
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  re_inner_nonneg φ := by
    have hmul : ∀ x : X, starRingEnd ℂ (φ x) * φ x * (m x : ℂ) =
        ((‖φ x‖ ^ 2 * m x : ℝ) : ℂ) := fun x ↦ by
      rw [mul_comm (starRingEnd ℂ (φ x)), Complex.mul_conj']
      push_cast; rfl
    rw [Finset.sum_congr rfl fun x _ ↦ hmul x, ← Complex.ofReal_sum]
    change 0 ≤ ((∑ x : X, ‖φ x‖ ^ 2 * m x : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (hm x).le
  add_left φ₁ φ₂ ψ := by
    simp only [add_apply, map_add, add_mul, Finset.sum_add_distrib]
  smul_left φ ψ c := by
    simp only [smul_apply, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  definite φ h := by
    ext x
    have hmul : ∀ y : X, starRingEnd ℂ (φ y) * φ y * (m y : ℂ) =
        ((‖φ y‖ ^ 2 * m y : ℝ) : ℂ) := fun y ↦ by
      rw [mul_comm (starRingEnd ℂ (φ y)), Complex.mul_conj']
      push_cast; rfl
    have hre : ∑ y : X, ‖φ y‖ ^ 2 * m y = 0 := by
      have h0 := congrArg Complex.re h
      simp only [hmul, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] at h0
      exact h0
    have hterm : ‖φ x‖ ^ 2 * m x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (sq_nonneg _) (hm y).le).mp hre x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hterm with hsq | hm0
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact ((hm x).ne' hm0).elim

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedL2 m hm) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (WeightedL2 m hm) _ _ _ (core (m := m) (hm := hm))

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℂ (WeightedL2 m hm) :=
  @InnerProductSpace.ofCore ℂ (WeightedL2 m hm) _ _ _ (core (m := m) (hm := hm)).toCore

theorem inner_eq_sum (φ ψ : WeightedL2 m hm) :
    inner ℂ φ ψ = ∑ x : X, starRingEnd ℂ (φ x) * ψ x * (m x : ℂ) := by
  rfl

theorem norm_sq_eq_sum (φ : WeightedL2 m hm) :
    ‖φ‖ ^ 2 = ∑ x : X, ‖φ x‖ ^ 2 * m x := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) φ, inner_eq_sum]
  have hmul : ∀ x : X, starRingEnd ℂ (φ x) * φ x * (m x : ℂ) =
      ((‖φ x‖ ^ 2 * m x : ℝ) : ℂ) := fun x ↦ by
    rw [mul_comm (starRingEnd ℂ (φ x)), Complex.mul_conj']
    push_cast; rfl
  rw [Finset.sum_congr rfl fun x _ ↦ hmul x, ← Complex.ofReal_sum]
  exact Complex.ofReal_re _

/-- Unitary isomorphism `WeightedL2 m hm ≃ₗᵢ[ℂ] EuclideanSpace ℂ X` sending `φ` to
`x ↦ √(m x) * φ x`. -/
noncomputable def toEuclidean : WeightedL2 m hm ≃ₗᵢ[ℂ] EuclideanSpace ℂ X where
  toFun φ := WithLp.toLp 2 (fun x ↦ (Real.sqrt (m x) : ℂ) * φ x)
  invFun u := ⟨fun x ↦ ((Real.sqrt (m x))⁻¹ : ℂ) * u x⟩
  left_inv φ := by
    ext x
    have hs : (Real.sqrt (m x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm x)).ne'
    simp [← mul_assoc, inv_mul_cancel₀ hs]
  right_inv u := by
    ext x
    have hs : (Real.sqrt (m x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm x)).ne'
    simp [← mul_assoc, mul_inv_cancel₀ hs]
  map_add' φ ψ := by ext x; simp [mul_add]
  map_smul' c φ := by ext x; simp; ring
  norm_map' φ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hm x).le, mul_comm]

@[simp] theorem toEuclidean_apply (φ : WeightedL2 m hm) (x : X) :
    (toEuclidean (m := m) (hm := hm) φ) x = (Real.sqrt (m x) : ℂ) * φ x := by
  rw [toEuclidean]; rfl

@[simp] theorem toEuclidean_symm_apply (u : EuclideanSpace ℂ X) (x : X) :
    ((toEuclidean (m := m) (hm := hm)).symm u) x = ((Real.sqrt (m x))⁻¹ : ℂ) * u x := by
  rw [toEuclidean]; rfl

/-- Canonical orthonormal basis `{δ_x | x ∈ X}` of `ℓ₂(X, m)`. -/
noncomputable def onb : OrthonormalBasis X ℂ (WeightedL2 m hm) :=
  OrthonormalBasis.ofRepr (toEuclidean (m := m) (hm := hm))

@[simp] theorem onb_apply [DecidableEq X] (x y : X) :
    onb (m := m) (hm := hm) x y = delta (m := m) (hm := hm) x y := by
  classical
  rw [← (onb (m := m) (hm := hm)).repr_symm_single x, onb]
  change ((toEuclidean (m := m) (hm := hm)).symm (EuclideanSpace.single x (1 : ℂ))) y = _
  rw [toEuclidean_symm_apply, delta_apply]
  have hs : (EuclideanSpace.single x (1 : ℂ) : EuclideanSpace ℂ X) y =
      if y = x then 1 else 0 := by
    simp
  rw [hs]
  split_ifs with h <;> simp [h]

theorem orthonormal_delta [DecidableEq X] :
    Orthonormal ℂ (delta (m := m) (hm := hm)) := by
  have heq : delta (m := m) (hm := hm) = onb (m := m) (hm := hm) := funext fun x ↦ by
    ext y; exact (onb_apply x y).symm
  rw [heq]
  exact onb.orthonormal

end InnerProduct

end WeightedL2

namespace WeightedDigraph

variable {V A : Type*}

/-- Vertex Hilbert space `ℓ₂(V, m)` of a weighted digraph `G`. -/
abbrev vertexSpace (G : WeightedDigraph V A) : Type _ :=
  WeightedL2 G.mV G.mV_pos

/-- Arc Hilbert space `ℓ₂(A, m)` of a weighted digraph `G`. -/
abbrev arcSpace (G : WeightedDigraph V A) : Type _ :=
  WeightedL2 G.mA G.mA_pos

end WeightedDigraph

end WeightedHilbertSpace

end Papers.arxiv_2305_16773
