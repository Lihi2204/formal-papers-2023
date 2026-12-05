module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Fioresi, F. Zanchetta, "Deep Learning
   and Geometric Deep Learning: an introduction for mathematicians and physicists",
   arXiv:2305.05601 (v1), https://arxiv.org/abs/2305.05601v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphs, Incidence Matrices, Graph Laplacians, and the Discrete Heat Equation

This module formalizes Subsections 4.1, 4.2, and 4.3 of R. Fioresi and F. Zanchetta,
*Deep Learning and Geometric Deep Learning: an introduction for mathematicians and physicists*
(`arXiv:2305.05601v1`), all verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05601.digraphAdjMatrix`: the `(0, 1)` real adjacency matrix of a
  directed graph `Digraph V`, together with symmetry of `G.adjMatrix ℝ` on `SimpleGraph V`.
- `Papers.arxiv_2305_05601.exampleUndirectedGraph` and
  `Papers.arxiv_2305_05601.exampleDirectedGraph`: the concrete 4-vertex undirected and
  directed graphs and their explicit adjacency matrices.
- `Papers.arxiv_2305_05601.IsWeightedAdjMatrix`, `Papers.arxiv_2305_05601.nodeWeightMatrix`,
  and `Papers.arxiv_2305_05601.degreeMatrix`: weighted adjacency matrices, diagonal node
  weight matrices, and the undirected degree matrix `D` satisfying `D_{vv} = ∑_u A_{vu}`.
- `Papers.arxiv_2305_05601.graphDiff` and `Papers.arxiv_2305_05601.digraphIncidenceMatrix`:
  the discrete differential `(df)(e_{ij}) = f(v_j) - f(v_i)` on loopless directed graphs, its
  signed incidence matrix `X`, the matrix-vector identity `X *ᵥ f = df`, and the concrete
  4-edge incidence computation.
- `Papers.arxiv_2305_05601.graphLaplacian`, `Papers.arxiv_2305_05601.SimpleGraphOrientation`,
  `Papers.arxiv_2305_05601.orientedIncidenceMatrix`, and
  `Papers.arxiv_2305_05601.graphLaplacian_eq_transpose_mul_orientedIncidenceMatrix`: the
  combinatorial graph Laplacian `L = D - A`, orientations of `SimpleGraph V`, the
  orientation-independent factorization `L = Xᵀ * X`, and the 3-vertex path example.
- `Papers.arxiv_2305_05601.intrinsicLaplacian`,
  `Papers.arxiv_2305_05601.graphCodiffLinearMap`, and
  `Papers.arxiv_2305_05601.dotProduct_intrinsicLaplacian`: the intrinsic Laplacian `d^* d`
  via canonical dual-space identification and the Dirichlet adjoint identity
  `⟨f, L g⟩ = ⟨df, dg⟩`.
- `Papers.arxiv_2305_05601.generalizedLaplacian`,
  `Papers.arxiv_2305_05601.diffusiveLaplacian`, and
  `Papers.arxiv_2305_05601.heat_step_iff_sum_neighborFinset`: the generalized Laplacian
  `L_g = W_v (D - W_a)`, the diffusive (normalized) Laplacian `L_d = D⁻¹ L = I - D⁻¹ A` on
  graphs without isolated vertices, and the discrete graph heat equation
  `h_{t+1}(v) - h_t(v) = -(L_d h_t)(v) ↔ h_{t+1}(v) = ∑_{u ∈ N(v)} h_t(u) / deg(v)`.

## Source correspondence

-  (`dl-notes2.tex`, lines 904–1030, `Fig. fig:graph-ex`,
  `Fig. fig:A_undirected`, `Fig. fig:A_directed`): directed and undirected graphs, adjacency
  matrices, 4-vertex examples, weighted adjacency and node weight matrices, node degree,
  neighbourhoods, and degree matrix.
-  (`dl-notes2.tex`, lines 1034–1123): vertex and edge function spaces `C(V)`
  and `C(E)`, discrete differential `d`, signed incidence matrix `X`, `df = X f`, and the
  4-edge example.
-  and  (`dl-notes2.tex`, lines 1125–1304,
  `Fig. fig:orient`): Laplacian matrix `L = D - A`, graph orientations, Proposition `L = Xᵀ X`,
  3-vertex path orientation example, intrinsic operator `d^* d`, generalized Laplacian `L_g`,
  and diffusive Laplacian `L_d = D⁻¹(D - A) = I - D⁻¹ A`.
-  and  (`dl-notes2.tex`, lines 1305–1366): discrete heat
  diffusion on graphs and neighbourhood-averaging update rule.

## Formalization Notes

None. The formula `L_d = D⁻¹(D - A) = I - D⁻¹ A` and division by `deg(v)` in
require `D` to be invertible, i.e., every vertex has positive degree (`∀ v, 0 < G.degree v`),
made explicit in Lean because `Matrix` nonsingular inversion returns `0` on singular matrices.
-/

public section

namespace Papers.arxiv_2305_05601

open Finset Matrix

/-! ### Directed and Undirected Graphs, Adjacency Matrices, and Concrete Examples -/

section GraphsAndAdjacency

/-- The bidirected digraph associated to an undirected simple graph is loopless and symmetric. -/
theorem isLoopless_and_isSymmetric_toDigraph {V : Type*} (G : SimpleGraph V) :
    G.toDigraph.IsLoopless ∧ G.toDigraph.IsSymmetric :=
  ⟨G.isLoopless_toDigraph, G.isSymmetric_toDigraph⟩

/-- The adjacency relation of the bidirected digraph of a simple graph is irreflexive. -/
theorem stdIrrefl_toDigraph {V : Type*} (G : SimpleGraph V) : Std.Irrefl G.toDigraph.Adj :=
  ⟨G.isLoopless_toDigraph.not_adj_self⟩

/-- The real `(0, 1)`-adjacency matrix of a directed graph `G : Digraph V`, with entry `(i, j)`
equal to `1` when `(i, j)` is a directed edge and `0` otherwise. -/
def digraphAdjMatrix {V : Type*} (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then 1 else 0

theorem digraphAdjMatrix_def {V : Type*} (G : Digraph V) [DecidableRel G.Adj] :
    digraphAdjMatrix G = Matrix.of fun i j ↦ if G.Adj i j then 1 else 0 := by
  rfl

@[simp]
theorem digraphAdjMatrix_apply {V : Type*} (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    digraphAdjMatrix G i j = if G.Adj i j then 1 else 0 := by
  rfl

/-- Diagonal entries of the adjacency matrix of a loopless directed graph vanish. -/
theorem digraphAdjMatrix_diag_eq_zero {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    [Std.Irrefl G.Adj] (v : V) : digraphAdjMatrix G v v = 0 := by
  simp [irrefl_of G.Adj v]

/-- Viewing a simple graph as a symmetric loopless digraph recovers `SimpleGraph.adjMatrix ℝ`. -/
theorem digraphAdjMatrix_toDigraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.toDigraph.Adj] :
    digraphAdjMatrix G.toDigraph = G.adjMatrix ℝ := by
  ext i j
  simp [SimpleGraph.adjMatrix_apply]

/-- In an undirected simple graph, entry `(i, j)` of the real adjacency matrix equals `1` if
and only if entry `(j, i)` equals `1`. -/
theorem adjMatrix_eq_one_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.adjMatrix ℝ i j = 1 ↔ G.adjMatrix ℝ j i = 1 := by
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- The real adjacency matrix of an undirected simple graph is symmetric. -/
theorem transpose_undirected_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ :=
  G.transpose_adjMatrix

/-- Concrete 4-vertex undirected graph on `Fin 4` with edges `{0, 1}`, `{0, 2}`, `{1, 2}`,
and `{2, 3}` (indexing `v₁, v₂, v₃, v₄` by `0, 1, 2, 3`). -/
def exampleUndirectedGraph : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  loopless := ⟨by
    intro i h
    fin_cases i <;> simp at h⟩

@[simp]
theorem exampleUndirectedGraph_adj (i j : Fin 4) :
    exampleUndirectedGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  rfl

/-- Decidability of adjacency in `exampleUndirectedGraph`. -/
instance instDecidableRelExampleUndirectedGraph : DecidableRel exampleUndirectedGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (exampleUndirectedGraph_adj i j)

/-- Explicit `4 × 4` real adjacency matrix of `exampleUndirectedGraph`. -/
theorem exampleUndirectedGraph_adjMatrix :
    exampleUndirectedGraph.adjMatrix ℝ =
      Matrix.of ![![(0 : ℝ), 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix_apply]

/-- Concrete 4-vertex loopless directed graph on `Fin 4` with directed edges `0 → 1`, `0 → 2`,
`2 → 1`, and `3 → 2` (indexing `v₁, v₂, v₃, v₄` by `0, 1, 2, 3`). -/
def exampleDirectedGraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2)

@[simp]
theorem exampleDirectedGraph_adj (i j : Fin 4) :
    exampleDirectedGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by
  rfl

/-- Decidability of adjacency in `exampleDirectedGraph`. -/
instance instDecidableRelExampleDirectedGraph : DecidableRel exampleDirectedGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (exampleDirectedGraph_adj i j)

/-- `exampleDirectedGraph` has no self-loops. -/
instance instIrreflExampleDirectedGraph : Std.Irrefl exampleDirectedGraph.Adj :=
  ⟨by intro i h; fin_cases i <;> simp at h⟩

/-- Explicit `4 × 4` real adjacency matrix of `exampleDirectedGraph`. -/
theorem exampleDirectedGraph_adjMatrix :
    digraphAdjMatrix exampleDirectedGraph =
      Matrix.of ![![(0 : ℝ), 1, 1, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Predicate characterizing a real weighted adjacency matrix `W` on a directed graph `G`:
entry `W i j` is nonzero if and only if `(i, j)` is an edge of `G`. -/
def IsWeightedAdjMatrix {V : Type*} (G : Digraph V) (W : Matrix V V ℝ) : Prop :=
  ∀ i j : V, W i j ≠ 0 ↔ G.Adj i j

theorem isWeightedAdjMatrix_def {V : Type*} (G : Digraph V) (W : Matrix V V ℝ) :
    IsWeightedAdjMatrix G W = ∀ i j : V, W i j ≠ 0 ↔ G.Adj i j := by
  rfl

@[simp]
theorem isWeightedAdjMatrix_iff {V : Type*} {G : Digraph V} {W : Matrix V V ℝ} :
    IsWeightedAdjMatrix G W ↔ ∀ i j : V, W i j ≠ 0 ↔ G.Adj i j := by
  rfl

/-- The unweighted `(0, 1)`-adjacency matrix is a weighted adjacency matrix with unit weights. -/
theorem isWeightedAdjMatrix_digraphAdjMatrix {V : Type*} (G : Digraph V) [DecidableRel G.Adj] :
    IsWeightedAdjMatrix G (digraphAdjMatrix G) := by
  intro i j
  simp

/-- Diagonal node weight matrix associating a real scalar weight `w v` to each vertex `v`. -/
def nodeWeightMatrix {V : Type*} [DecidableEq V] (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal w

theorem nodeWeightMatrix_def {V : Type*} [DecidableEq V] (w : V → ℝ) :
    nodeWeightMatrix w = Matrix.diagonal w := by
  rfl

@[simp]
theorem nodeWeightMatrix_apply_self {V : Type*} [DecidableEq V] (w : V → ℝ) (v : V) :
    nodeWeightMatrix w v v = w v := by
  simp [nodeWeightMatrix_def]

@[simp]
theorem nodeWeightMatrix_apply_of_ne {V : Type*} [DecidableEq V] (w : V → ℝ) {u v : V}
    (h : u ≠ v) : nodeWeightMatrix w u v = 0 := by
  simp [nodeWeightMatrix_def, h]

/-- The real degree matrix `D` of a finite undirected simple graph `G`, having node degrees
on its main diagonal and zeros off the diagonal. -/
def degreeMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (G.degree v : ℝ)

theorem degreeMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    degreeMatrix G = Matrix.diagonal fun v ↦ (G.degree v : ℝ) := by
  rfl

@[simp]
theorem degreeMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    degreeMatrix G v v = (G.degree v : ℝ) := by
  simp [degreeMatrix_def]

@[simp]
theorem degreeMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : u ≠ v) :
    degreeMatrix G u v = 0 := by
  simp [degreeMatrix_def, h]

/-- `degreeMatrix G` agrees with Mathlib's `SimpleGraph.degMatrix ℝ`. -/
theorem degreeMatrix_eq_degMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : degreeMatrix G = G.degMatrix ℝ := by
  rfl

/-- The degree of a vertex `v` in an undirected simple graph equals the row sum of the real
adjacency matrix at `v`, and coincides with the cardinality of the neighbourhood
`G.neighborFinset v`. -/
theorem degree_eq_sum_adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (G.degree v : ℝ) = ∑ u : V, G.adjMatrix ℝ v u := by
  simp_rw [SimpleGraph.adjMatrix_apply]
  exact G.degree_eq_sum_if_adj v

/-- Diagonal entry `D_{vv}` of `degreeMatrix G` equals the `v`-th row sum of `G.adjMatrix ℝ`. -/
theorem degreeMatrix_diag_eq_sum_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degreeMatrix G v v = ∑ u : V, G.adjMatrix ℝ v u := by
  rw [degreeMatrix_apply_self, degree_eq_sum_adjMatrix]

/-- A vertex `u` belongs to the neighbourhood `G.neighborFinset v` if and only if entry `(v, u)`
of the real adjacency matrix equals `1`. -/
theorem mem_neighborFinset_iff_adjMatrix_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u : V) :
    u ∈ G.neighborFinset v ↔ G.adjMatrix ℝ v u = 1 := by
  simp [SimpleGraph.adjMatrix_apply]

end GraphsAndAdjacency

/-! ### Discrete Differential and Oriented Incidence Matrix -/

section DifferentialAndIncidence

/-- The discrete differential `df` of a vertex function `f : V → ℝ` on a directed graph `G`,
assigning `f(v_j) - f(v_i)` to each directed edge `e = (v_i, v_j)` with tail `e.1.1` and head
`e.1.2`. -/
def graphDiff {V : Type*} (G : Digraph V) (f : V → ℝ)
    (e : { p : V × V // G.Adj p.1 p.2 }) : ℝ :=
  f e.1.2 - f e.1.1

theorem graphDiff_def {V : Type*} (G : Digraph V) :
    graphDiff G = fun f e ↦ f e.1.2 - f e.1.1 := by
  rfl

@[simp]
theorem graphDiff_apply {V : Type*} (G : Digraph V) (f : V → ℝ)
    (e : { p : V × V // G.Adj p.1 p.2 }) :
    graphDiff G f e = f e.1.2 - f e.1.1 := by
  rfl

/-- The discrete differential `d : C(V) →ₗ[ℝ] C(E)` as an `ℝ`-linear map from vertex functions
to edge functions on a directed graph `G`. -/
def graphDiffLinearMap {V : Type*} (G : Digraph V) :
    (V → ℝ) →ₗ[ℝ] ({ p : V × V // G.Adj p.1 p.2 } → ℝ) where
  toFun := graphDiff G
  map_add' f g := by ext e; simp [sub_add_sub_comm]
  map_smul' c f := by ext e; simp [mul_sub]

theorem graphDiffLinearMap_def {V : Type*} (G : Digraph V) (f : V → ℝ) :
    graphDiffLinearMap G f = graphDiff G f := by
  rfl

@[simp]
theorem graphDiffLinearMap_apply {V : Type*} (G : Digraph V) (f : V → ℝ)
    (e : { p : V × V // G.Adj p.1 p.2 }) :
    graphDiffLinearMap G f e = graphDiff G f e := by
  rfl

/-- The signed incidence matrix `X` of a directed graph `G`, indexed by edges as rows and
vertices as columns: entry `(e, v)` is `-1` if `v` is the tail `e.1.1`, `+1` if `v ≠ e.1.1`
is the head `e.1.2` (hence `+1` at `e.1.2` whenever `G` is loopless), and `0` otherwise. -/
def digraphIncidenceMatrix {V : Type*} [DecidableEq V] (G : Digraph V) :
    Matrix { p : V × V // G.Adj p.1 p.2 } V ℝ :=
  Matrix.of fun e v ↦ if v = e.1.1 then -1 else if v = e.1.2 then 1 else 0

theorem digraphIncidenceMatrix_def {V : Type*} [DecidableEq V] (G : Digraph V) :
    digraphIncidenceMatrix G =
      Matrix.of fun e v ↦ if v = e.1.1 then -1 else if v = e.1.2 then 1 else 0 := by
  rfl

@[simp]
theorem digraphIncidenceMatrix_apply {V : Type*} [DecidableEq V] (G : Digraph V)
    (e : { p : V × V // G.Adj p.1 p.2 }) (v : V) :
    digraphIncidenceMatrix G e v =
      if v = e.1.1 then -1 else if v = e.1.2 then 1 else 0 := by
  rfl

/-- For any edge `e` of a loopless directed graph `G`, its tail and head are distinct. -/
theorem ne_tail_head_of_edge {V : Type*} (G : Digraph V) [Std.Irrefl G.Adj]
    (e : { p : V × V // G.Adj p.1 p.2 }) : e.1.1 ≠ e.1.2 :=
  fun h ↦ irrefl_of G.Adj e.1.1 (h ▸ e.2)

/-- At the tail `e.1.1` of an edge `e`, the incidence matrix entry equals `-1`. -/
theorem digraphIncidenceMatrix_apply_tail {V : Type*} [DecidableEq V] (G : Digraph V)
    (e : { p : V × V // G.Adj p.1 p.2 }) :
    digraphIncidenceMatrix G e e.1.1 = -1 := by
  simp

/-- At the head `e.1.2` of an edge `e`, the incidence matrix entry equals `+1`. -/
theorem digraphIncidenceMatrix_apply_head {V : Type*} [DecidableEq V] (G : Digraph V)
    [Std.Irrefl G.Adj] (e : { p : V × V // G.Adj p.1 p.2 }) :
    digraphIncidenceMatrix G e e.1.2 = 1 := by
  have hne : e.1.2 ≠ e.1.1 := (ne_tail_head_of_edge G e).symm
  simp [hne]

/-- Multiplying the signed incidence matrix `digraphIncidenceMatrix G` by a vertex function `f`
evaluates to the discrete differential `graphDiff G f` at every edge `e`. -/
theorem digraphIncidenceMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Std.Irrefl G.Adj] (f : V → ℝ)
    (e : { p : V × V // G.Adj p.1 p.2 }) :
    (digraphIncidenceMatrix G *ᵥ f) e = graphDiff G f e := by
  have hne : e.1.1 ≠ e.1.2 := ne_tail_head_of_edge G e
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1.1)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e.1.2⟩)]
  have hrest :
      ∑ x ∈ (Finset.univ.erase e.1.1).erase e.1.2,
        digraphIncidenceMatrix G e x * f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx2 : x ≠ e.1.2 := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ e.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hx1, hx2]
  rw [hrest, add_zero, digraphIncidenceMatrix_apply_tail, digraphIncidenceMatrix_apply_head,
    graphDiff_apply]
  ring

/-- Matrix-vector identity `X *ᵥ f = df` on a finite loopless directed graph. -/
theorem digraphIncidenceMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [Std.Irrefl G.Adj] (f : V → ℝ) :
    digraphIncidenceMatrix G *ᵥ f = graphDiff G f := by
  ext e
  exact digraphIncidenceMatrix_mulVec_apply G f e

/-- Enumeration `e₁ = (0, 1)`, `e₂ = (0, 2)`, `e₃ = (2, 1)`, `e₄ = (3, 2)` of the four directed
edges of `exampleDirectedGraph`. -/
def exampleDirectedEdgeEquiv :
    Fin 4 ≃ { p : Fin 4 × Fin 4 // exampleDirectedGraph.Adj p.1 p.2 } where
  toFun :=
    ![⟨(0, 1), by simp⟩, ⟨(0, 2), by simp⟩, ⟨(2, 1), by simp⟩, ⟨(3, 2), by simp⟩]
  invFun e :=
    if e.1 = (0, 1) then 0
    else if e.1 = (0, 2) then 1
    else if e.1 = (2, 1) then 2
    else 3
  left_inv k := by fin_cases k <;> decide
  right_inv := by
    rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp at h ⊢

/-- Under the edge enumeration `exampleDirectedEdgeEquiv`, the incidence matrix of
`exampleDirectedGraph` equals the concrete `4 × 4` matrix with rows `[-1, 1, 0, 0]`,
`[-1, 0, 1, 0]`, `[0, 1, -1, 0]`, and `[0, 0, 1, -1]`. -/
theorem exampleDirectedGraph_incidenceMatrix :
    (digraphIncidenceMatrix exampleDirectedGraph).submatrix exampleDirectedEdgeEquiv id =
      Matrix.of
        ![![(-1 : ℝ), 1, 0, 0],
          ![-1, 0, 1, 0],
          ![0, 1, -1, 0],
          ![0, 0, 1, -1]] := by
  ext k j
  fin_cases k <;> fin_cases j <;> simp [exampleDirectedEdgeEquiv]

/-- Explicit action of the concrete `4 × 4` incidence matrix on any vertex function
`f : Fin 4 → ℝ`, yielding `[-f 0 + f 1, -f 0 + f 2, f 1 - f 2, f 2 - f 3]`, equal to the edge
values of `graphDiff exampleDirectedGraph f`. -/
theorem exampleDirectedGraph_incidenceMatrix_mulVec (f : Fin 4 → ℝ) :
    ((digraphIncidenceMatrix exampleDirectedGraph).submatrix exampleDirectedEdgeEquiv id) *ᵥ f =
      ![-f 0 + f 1, -f 0 + f 2, f 1 - f 2, f 2 - f 3] ∧
    ![-f 0 + f 1, -f 0 + f 2, f 1 - f 2, f 2 - f 3] =
      fun k : Fin 4 ↦ graphDiff exampleDirectedGraph f (exampleDirectedEdgeEquiv k) := by
  constructor
  · rw [exampleDirectedGraph_incidenceMatrix]
    ext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · ext k
    fin_cases k <;> simp [exampleDirectedEdgeEquiv] <;> ring

end DifferentialAndIncidence

/-! ### Graph Laplacian, Orientations, `L = Xᵀ X`, and Intrinsic `d^* d` -/

section LaplacianAndOrientation

/-- The combinatorial Laplacian matrix `L = D - A` of a finite undirected simple graph `G`. -/
def graphLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  degreeMatrix G - G.adjMatrix ℝ

theorem graphLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphLaplacian G = degreeMatrix G - G.adjMatrix ℝ := by
  rfl

/-- `graphLaplacian G` coincides with Mathlib's `SimpleGraph.lapMatrix ℝ`. -/
theorem graphLaplacian_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphLaplacian G = G.lapMatrix ℝ := by
  rfl

/-- The combinatorial Laplacian matrix of an undirected simple graph is symmetric. -/
theorem transpose_graphLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (graphLaplacian G)ᵀ = graphLaplacian G := by
  rw [graphLaplacian_eq_lapMatrix]
  exact G.isSymm_lapMatrix ℝ

/-- An orientation of an undirected simple graph `G : SimpleGraph V`, represented as an
oriented directed graph `D : Digraph V` whose underlying undirected graph is `G`
(`D.IsOrientationOf G`). -/
abbrev SimpleGraphOrientation {V : Type*} (G : SimpleGraph V) : Type _ :=
  { D : Digraph V // D.IsOrientationOf G }

/-- Every orientation of a simple graph is loopless (`Std.Irrefl`). -/
local instance instIrreflSimpleGraphOrientation {V : Type*} {G : SimpleGraph V}
    (o : SimpleGraphOrientation G) : Std.Irrefl o.1.Adj :=
  ⟨o.2.isLoopless.not_adj_self⟩

/-- Every undirected simple graph admits at least one orientation. -/
theorem nonempty_simpleGraphOrientation {V : Type*} (G : SimpleGraph V) :
    Nonempty (SimpleGraphOrientation G) :=
  let ⟨D, hD⟩ := G.exists_isOrientationOf
  ⟨⟨D, hD⟩⟩

/-- `exampleDirectedGraph` is an orientation of `exampleUndirectedGraph`. -/
theorem exampleDirectedGraph_isOrientationOf :
    exampleDirectedGraph.IsOrientationOf exampleUndirectedGraph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [Digraph.inf_adj, Digraph.reverse_adj]
  · ext u v
    fin_cases u <;> fin_cases v <;>
      simp [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]

/-- Canonical bijection between the directed edges of an orientation `o` of `G` and the
unordered edges `G.edgeSet`, sending each directed arc `(tail, head)` to `s(tail, head)`. -/
noncomputable def orientedEdgeEquiv {V : Type*} {G : SimpleGraph V}
    (o : SimpleGraphOrientation G) :
    { p : V × V // o.1.Adj p.1 p.2 } ≃ G.edgeSet := by
  classical
  refine
    { toFun := fun e ↦ ⟨s(e.1.1, e.1.2), (G.mem_edgeSet).mpr (o.2.adj_of_adj e.2)⟩
      invFun := fun e ↦
        let q := Quot.out e.1
        if hq : o.1.Adj q.1 q.2 then ⟨(q.1, q.2), hq⟩
        else ⟨(q.2, q.1), by
          have hmk : s(q.1, q.2) = e.1 := Quot.out_eq e.1
          have hadj : G.Adj q.1 q.2 := G.mem_edgeSet.mp (hmk.symm ▸ e.2)
          exact (o.2.adj_or_adj_of_adj hadj).resolve_left hq⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨u, v⟩, huv⟩
    apply Subtype.ext
    dsimp only
    set q := Quot.out s(u, v)
    have hq_eq : s(q.1, q.2) = s(u, v) := Quot.out_eq s(u, v)
    rcases Sym2.eq_iff.mp hq_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · split_ifs with hq
      · exact Prod.ext h1 h2
      · exact False.elim (hq (h1.symm ▸ h2.symm ▸ huv))
    · split_ifs with hq
      · exact False.elim (o.2.isOriented.not_adj_symm huv (h1 ▸ h2 ▸ hq))
      · exact Prod.ext h2 h1
  · intro e
    apply Subtype.ext
    dsimp only
    have hq_eq : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    split_ifs
    · exact hq_eq
    · exact Sym2.eq_swap.trans hq_eq

/-- The oriented incidence matrix `X` associated with an orientation `o` of an undirected
simple graph `G`. -/
def orientedIncidenceMatrix {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (o : SimpleGraphOrientation G) : Matrix { p : V × V // o.1.Adj p.1 p.2 } V ℝ :=
  digraphIncidenceMatrix o.1

theorem orientedIncidenceMatrix_def {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (o : SimpleGraphOrientation G) :
    orientedIncidenceMatrix o =
      Matrix.of fun e v ↦ if v = e.1.1 then -1 else if v = e.1.2 then 1 else 0 := by
  rfl

@[simp]
theorem orientedIncidenceMatrix_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (o : SimpleGraphOrientation G) (e : { p : V × V // o.1.Adj p.1 p.2 }) (v : V) :
    orientedIncidenceMatrix o e v =
      if v = e.1.1 then -1 else if v = e.1.2 then 1 else 0 := by
  rfl

/-- The discrete differential `df` associated with an orientation `o` of an undirected simple
graph `G`. -/
def orientedDiff {V : Type*} {G : SimpleGraph V} (o : SimpleGraphOrientation G) (f : V → ℝ) :
    { p : V × V // o.1.Adj p.1 p.2 } → ℝ :=
  graphDiff o.1 f

theorem orientedDiff_def {V : Type*} {G : SimpleGraph V} (o : SimpleGraphOrientation G)
    (f : V → ℝ) : orientedDiff o f = fun e ↦ f e.1.2 - f e.1.1 := by
  rfl

@[simp]
theorem orientedDiff_apply {V : Type*} {G : SimpleGraph V} (o : SimpleGraphOrientation G)
    (f : V → ℝ) (e : { p : V × V // o.1.Adj p.1 p.2 }) :
    orientedDiff o f e = f e.1.2 - f e.1.1 := by
  rfl

/-- `orientedIncidenceMatrix o *ᵥ f` equals `orientedDiff o f`. -/
theorem orientedIncidenceMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (o : SimpleGraphOrientation G) (f : V → ℝ) :
    orientedIncidenceMatrix o *ᵥ f = orientedDiff o f :=
  digraphIncidenceMatrix_mulVec o.1 f

private lemma sum_orientedIncidence_diag {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (o : SimpleGraphOrientation G)
    [DecidableRel o.1.Adj] (u : V) :
    (∑ e : { p : V × V // o.1.Adj p.1 p.2 },
      orientedIncidenceMatrix o e u * orientedIncidenceMatrix o e u) = (G.degree u : ℝ) := by
  have hsq : ∀ e : { p : V × V // o.1.Adj p.1 p.2 },
      orientedIncidenceMatrix o e u * orientedIncidenceMatrix o e u =
        if u = e.1.1 ∨ u = e.1.2 then 1 else 0 := by
    intro e
    have hne : e.1.2 ≠ e.1.1 := (ne_tail_head_of_edge o.1 e).symm
    by_cases h1 : u = e.1.1
    · subst h1; simp
    · by_cases h2 : u = e.1.2
      · subst h2; simp [hne]
      · simp [h1, h2]
  simp_rw [hsq, Finset.sum_boole]
  rw [← G.card_neighborFinset_eq_degree u]
  congr 1
  refine Finset.card_bij
    (fun (e : { p : V × V // o.1.Adj p.1 p.2 }) _ ↦ if u = e.1.1 then e.1.2 else e.1.1)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_neighborFinset]
    rcases he with h1 | h2
    · subst h1; simp [o.2.adj_of_adj e.2]
    · subst h2
      have hne : e.1.2 ≠ e.1.1 := (ne_tail_head_of_edge o.1 e).symm
      simp [hne, (o.2.adj_of_adj e.2).symm]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have hne₁ : e₁.1.2 ≠ e₁.1.1 := (ne_tail_head_of_edge o.1 e₁).symm
    have hne₂ : e₂.1.2 ≠ e₂.1.1 := (ne_tail_head_of_edge o.1 e₂).symm
    apply Subtype.ext
    rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
    · have heq1 : (if u = e₁.1.1 then e₁.1.2 else e₁.1.1) = e₁.1.2 := by simp [h1]
      have heq2 : (if u = e₂.1.1 then e₂.1.2 else e₂.1.1) = e₂.1.2 := by simp [h2]
      exact Prod.ext (h1.symm.trans h2) (heq1.symm.trans (heq.trans heq2))
    · have heq1 : (if u = e₁.1.1 then e₁.1.2 else e₁.1.1) = e₁.1.2 := by simp [h1]
      have heq2 : (if u = e₂.1.1 then e₂.1.2 else e₂.1.1) = e₂.1.1 := by simp [h2, hne₂]
      have hw : e₁.1.2 = e₂.1.1 := heq1.symm.trans (heq.trans heq2)
      exact False.elim (o.2.isOriented.not_adj_symm e₁.2 (hw ▸ h1 ▸ h2 ▸ e₂.2))
    · have heq1 : (if u = e₁.1.1 then e₁.1.2 else e₁.1.1) = e₁.1.1 := by simp [h1, hne₁]
      have heq2 : (if u = e₂.1.1 then e₂.1.2 else e₂.1.1) = e₂.1.2 := by simp [h2]
      have hw : e₁.1.1 = e₂.1.2 := heq1.symm.trans (heq.trans heq2)
      exact False.elim (o.2.isOriented.not_adj_symm e₁.2 (hw ▸ h1 ▸ h2 ▸ e₂.2))
    · have heq1 : (if u = e₁.1.1 then e₁.1.2 else e₁.1.1) = e₁.1.1 := by simp [h1, hne₁]
      have heq2 : (if u = e₂.1.1 then e₂.1.2 else e₂.1.1) = e₂.1.1 := by simp [h2, hne₂]
      exact Prod.ext (heq1.symm.trans (heq.trans heq2)) (h1.symm.trans h2)
  · rw [SimpleGraph.mem_neighborFinset] at hw
    rcases o.2.adj_or_adj_of_adj hw with huv | hwu
    · refine ⟨⟨(u, w), huv⟩, ?_, by simp⟩
      simp
    · refine ⟨⟨(w, u), hwu⟩, ?_, ?_⟩
      · simp
      · simp [hw.ne]

private lemma sum_orientedIncidence_offDiag_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (o : SimpleGraphOrientation G) [DecidableRel o.1.Adj]
    {u v : V} (huv : u ≠ v) (hadj : o.1.Adj u v) :
    (∑ e : { p : V × V // o.1.Adj p.1 p.2 },
      orientedIncidenceMatrix o e u * orientedIncidenceMatrix o e v) = -1 := by
  rw [Finset.sum_eq_single ⟨(u, v), hadj⟩]
  · simp [huv.symm]
  · intro e _ hne
    by_cases hu1 : u = e.1.1
    · by_cases hv1 : v = e.1.1
      · exact False.elim (huv (hu1.trans hv1.symm))
      · by_cases hv2 : v = e.1.2
        · exact False.elim (hne (Subtype.ext (Prod.ext hu1.symm hv2.symm)))
        · simp [hu1, hv1, hv2]
    · by_cases hu2 : u = e.1.2
      · by_cases hv1 : v = e.1.1
        · exact False.elim (o.2.isOriented.not_adj_symm hadj (hv1 ▸ hu2 ▸ e.2))
        · by_cases hv2 : v = e.1.2
          · exact False.elim (huv (hu2.trans hv2.symm))
          · simp [hu2, hv1, hv2]
      · simp [hu1, hu2]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- For every orientation `o` of a finite undirected simple graph `G`, the combinatorial
Laplacian matrix factors as `L = Xᵀ * X`, independently of the chosen orientation. -/
theorem graphLaplacian_eq_transpose_mul_orientedIncidenceMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : SimpleGraphOrientation G) [DecidableRel o.1.Adj] :
    graphLaplacian G = (orientedIncidenceMatrix o)ᵀ * orientedIncidenceMatrix o := by
  ext u v
  rw [Matrix.mul_apply, graphLaplacian_def]
  simp only [Matrix.sub_apply, Matrix.transpose_apply]
  rcases eq_or_ne u v with rfl | huv
  · rw [degreeMatrix_apply_self, SimpleGraph.adjMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ (G.loopless.irrefl u h).elim,
      sub_zero, sum_orientedIncidence_diag o u]
  · rw [degreeMatrix_apply_of_ne G huv, zero_sub, SimpleGraph.adjMatrix_apply]
    by_cases hadj : G.Adj u v
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
      rcases o.2.adj_or_adj_of_adj hadj with houv | hovu
      · exact (sum_orientedIncidence_offDiag_of_adj o huv houv).symm
      · have hcomm :
            (∑ e : { p : V × V // o.1.Adj p.1 p.2 },
              orientedIncidenceMatrix o e u * orientedIncidenceMatrix o e v) =
            ∑ e : { p : V × V // o.1.Adj p.1 p.2 },
              orientedIncidenceMatrix o e v * orientedIncidenceMatrix o e u :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hcomm, sum_orientedIncidence_offDiag_of_adj o huv.symm hovu]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, neg_zero]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hu : u = e.1.1 ∨ u = e.1.2
      · by_cases hv : v = e.1.1 ∨ v = e.1.2
        · exfalso
          rcases hu with rfl | rfl <;> rcases hv with hv | hv
          · exact huv hv.symm
          · exact hadj (hv ▸ o.2.adj_of_adj e.2)
          · exact hadj (hv ▸ (o.2.adj_of_adj e.2).symm)
          · exact huv hv.symm
        · push Not at hv
          simp [hv.1, hv.2]
      · push Not at hu
        simp [hu.1, hu.2]

/-- Independence of `Xᵀ * X` from the chosen orientation: any two orientations `o₁, o₂` of `G`
have identical Gram product `(orientedIncidenceMatrix o₁)ᵀ * orientedIncidenceMatrix o₁`. -/
theorem transpose_mul_orientedIncidenceMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (o₁ o₂ : SimpleGraphOrientation G)
    [DecidableRel o₁.1.Adj] [DecidableRel o₂.1.Adj] :
    (orientedIncidenceMatrix o₁)ᵀ * orientedIncidenceMatrix o₁ =
      (orientedIncidenceMatrix o₂)ᵀ * orientedIncidenceMatrix o₂ := by
  classical
  rw [← graphLaplacian_eq_transpose_mul_orientedIncidenceMatrix (G := G) o₁,
    ← graphLaplacian_eq_transpose_mul_orientedIncidenceMatrix (G := G) o₂]

/-- Concrete 3-vertex path graph `P₃` on `Fin 3` with undirected edges `{0, 1}` and `{1, 2}`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩

@[simp]
theorem pathThreeGraph_adj (i j : Fin 3) :
    pathThreeGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rfl

/-- Decidability of adjacency in `pathThreeGraph`. -/
instance instDecidableRelPathThreeGraph : DecidableRel pathThreeGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (pathThreeGraph_adj i j)

/-- Concrete directed graph on `Fin 3` orienting `P₃` via `0 → 1` and `2 → 1`. -/
def pathThreeOrientedDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1)

@[simp]
theorem pathThreeOrientedDigraph_adj (i j : Fin 3) :
    pathThreeOrientedDigraph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) := by
  rfl

/-- Decidability of adjacency in `pathThreeOrientedDigraph`. -/
instance instDecidableRelPathThreeOrientedDigraph :
    DecidableRel pathThreeOrientedDigraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (pathThreeOrientedDigraph_adj i j)

/-- `pathThreeOrientedDigraph` has no self-loops. -/
instance instIrreflPathThreeOrientedDigraph : Std.Irrefl pathThreeOrientedDigraph.Adj :=
  ⟨by intro i h; fin_cases i <;> simp at h⟩

/-- `pathThreeOrientedDigraph` is an orientation of `pathThreeGraph`. -/
theorem pathThreeOrientedDigraph_isOrientationOf :
    pathThreeOrientedDigraph.IsOrientationOf pathThreeGraph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [Digraph.inf_adj, Digraph.reverse_adj]
  · ext u v
    fin_cases u <;> fin_cases v <;>
      simp [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]

/-- The bundled orientation `0 → 1`, `2 → 1` of the 3-vertex path graph `pathThreeGraph`. -/
abbrev pathThreeOrientation : SimpleGraphOrientation pathThreeGraph :=
  ⟨pathThreeOrientedDigraph, pathThreeOrientedDigraph_isOrientationOf⟩

/-- Enumeration `e₁ = (0, 1)`, `e₂ = (2, 1)` of the two oriented edges of
`pathThreeOrientation`. -/
def pathThreeEdgeEquiv :
    Fin 2 ≃ { p : Fin 3 × Fin 3 // pathThreeOrientedDigraph.Adj p.1 p.2 } where
  toFun := ![⟨(0, 1), by simp⟩, ⟨(2, 1), by simp⟩]
  invFun e := if e.1 = (0, 1) then 0 else 1
  left_inv k := by fin_cases k <;> decide
  right_inv := by
    rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp at h ⊢

/-- Concrete `2 × 3` oriented incidence matrix `X = [[-1, 1, 0], [0, 1, -1]]` and its `3 × 2`
transpose `Xᵀ = [[-1, 0], [1, 1], [0, -1]]` for `pathThreeOrientation` under
`pathThreeEdgeEquiv`. -/
theorem pathThreeOrientation_incidenceMatrix :
    (orientedIncidenceMatrix pathThreeOrientation).submatrix pathThreeEdgeEquiv id =
      Matrix.of ![![(-1 : ℝ), 1, 0], ![0, 1, -1]] ∧
    ((orientedIncidenceMatrix pathThreeOrientation).submatrix pathThreeEdgeEquiv id)ᵀ =
      Matrix.of ![![(-1 : ℝ), 0], ![1, 1], ![0, -1]] := by
  have hX :
      (orientedIncidenceMatrix pathThreeOrientation).submatrix pathThreeEdgeEquiv id =
        Matrix.of ![![(-1 : ℝ), 1, 0], ![0, 1, -1]] := by
    ext k j
    fin_cases k <;> fin_cases j <;> simp [pathThreeOrientation, pathThreeEdgeEquiv]
  refine ⟨hX, ?_⟩
  rw [hX]
  ext j k
  fin_cases j <;> fin_cases k <;> rfl

/-- Concrete `3 × 3` Laplacian matrix of `pathThreeGraph` and its explicit factorization
`L = D - A = Xᵀ * X = [[1, -1, 0], [-1, 2, -1], [0, -1, 1]]`. -/
theorem pathThreeGraph_laplacian_and_factorization :
    graphLaplacian pathThreeGraph =
      Matrix.of ![![(1 : ℝ), -1, 0], ![-1, 2, -1], ![0, -1, 1]] ∧
    (orientedIncidenceMatrix pathThreeOrientation)ᵀ *
        orientedIncidenceMatrix pathThreeOrientation =
      Matrix.of ![![(1 : ℝ), -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
  have hL :
      graphLaplacian pathThreeGraph =
        Matrix.of ![![(1 : ℝ), -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [graphLaplacian_def, SimpleGraph.adjMatrix_apply] <;>
      norm_cast
  refine ⟨hL, ?_⟩
  rw [← graphLaplacian_eq_transpose_mul_orientedIncidenceMatrix pathThreeOrientation, hL]

/-- The intrinsic Laplacian operator `f ↦ L *ᵥ f` on vertex functions `C(V) = (V → ℝ)`. -/
def intrinsicLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) : V → ℝ :=
  graphLaplacian G *ᵥ f

theorem intrinsicLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) :
    intrinsicLaplacian G f = graphLaplacian G *ᵥ f := by
  rfl

@[simp]
theorem intrinsicLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) (v : V) :
    intrinsicLaplacian G f v = (graphLaplacian G *ᵥ f) v := by
  rfl

/-- The dual-adjoint differential `d^* : C(E) →ₗ[ℝ] C(V)` obtained by transporting the
algebraic transpose `Module.Dual.transpose (graphDiffLinearMap G)` across the canonical-basis
pairings `dotProductEquiv ℝ` on `C(E)` and `C(V)`. -/
def graphCodiffLinearMap {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] :
    ({ p : V × V // G.Adj p.1 p.2 } → ℝ) →ₗ[ℝ] (V → ℝ) :=
  ((dotProductEquiv ℝ V).symm.toLinearMap.comp
    (Module.Dual.transpose (graphDiffLinearMap G))).comp
    (dotProductEquiv ℝ { p : V × V // G.Adj p.1 p.2 }).toLinearMap

theorem graphCodiffLinearMap_def {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] :
    graphCodiffLinearMap G =
      ((dotProductEquiv ℝ V).symm.toLinearMap.comp
        (Module.Dual.transpose (graphDiffLinearMap G))).comp
        (dotProductEquiv ℝ { p : V × V // G.Adj p.1 p.2 }).toLinearMap := by
  rfl

/-- Under the canonical dual identifications `dotProductEquiv ℝ`, the dual morphism `d^*` is
represented by the transpose incidence matrix `Xᵀ`. -/
theorem graphCodiffLinearMap_eq_transpose_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] [Std.Irrefl G.Adj]
    (α : { p : V × V // G.Adj p.1 p.2 } → ℝ) :
    graphCodiffLinearMap G α = (digraphIncidenceMatrix G)ᵀ *ᵥ α := by
  ext v
  simp only [graphCodiffLinearMap_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    dotProductEquiv_symm_apply, Module.Dual.transpose_apply, dotProductEquiv_apply_apply,
    graphDiffLinearMap_def]
  have hsingle :
      graphDiff G ((LinearMap.single ℝ (fun _ : V ↦ ℝ) v) 1) =
        fun e ↦ digraphIncidenceMatrix G e v := by
    ext e
    have hne : e.1.1 ≠ e.1.2 := ne_tail_head_of_edge G e
    simp only [graphDiff_apply, LinearMap.single_apply, Pi.single_apply,
      digraphIncidenceMatrix_apply]
    by_cases hv1 : v = e.1.1
    · subst hv1
      simp [hne.symm]
    · by_cases hv2 : v = e.1.2
      · subst hv2
        simp [hne, hne.symm]
      · simp [hv1, hv2, Ne.symm hv1, Ne.symm hv2]
  rw [hsingle, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change α e * digraphIncidenceMatrix G e v = digraphIncidenceMatrix G e v * α e
  exact mul_comm _ _

/-- For every orientation `o` of an undirected simple graph `G`, the intrinsic composite
`d^* ∘ d : C(V) → C(V)` coincides with `intrinsicLaplacian G`. -/
theorem codiff_comp_diff_eq_intrinsicLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (o : SimpleGraphOrientation G)
    [DecidableRel o.1.Adj] (f : V → ℝ) :
    graphCodiffLinearMap o.1 (graphDiffLinearMap o.1 f) = intrinsicLaplacian G f := by
  rw [graphCodiffLinearMap_eq_transpose_mulVec, graphDiffLinearMap_def,
    ← digraphIncidenceMatrix_mulVec, Matrix.mulVec_mulVec, intrinsicLaplacian_def,
    graphLaplacian_eq_transpose_mul_orientedIncidenceMatrix o, orientedIncidenceMatrix]

/-- Adjointness and Dirichlet bilinear form identity: for every orientation `o` of `G` and all
`f, g : V → ℝ`, `⟨f, L g⟩ = ⟨d f, d g⟩`. -/
theorem dotProduct_intrinsicLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (o : SimpleGraphOrientation G)
    [DecidableRel o.1.Adj] (f g : V → ℝ) :
    dotProduct f (intrinsicLaplacian G g) = dotProduct (orientedDiff o f) (orientedDiff o g) := by
  rw [intrinsicLaplacian_def, graphLaplacian_eq_transpose_mul_orientedIncidenceMatrix o,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    orientedIncidenceMatrix_mulVec, orientedIncidenceMatrix_mulVec]

/-- Dirichlet energy identity: `⟨f, L f⟩ = ∑_e (df(e))²`. -/
theorem dotProduct_intrinsicLaplacian_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (o : SimpleGraphOrientation G)
    [DecidableRel o.1.Adj] (f : V → ℝ) :
    dotProduct f (intrinsicLaplacian G f) =
      ∑ e : { p : V × V // o.1.Adj p.1 p.2 }, (orientedDiff o f e) ^ 2 := by
  rw [dotProduct_intrinsicLaplacian o f f, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

end LaplacianAndOrientation

/-! ### Generalized Laplacian, Diffusive Laplacian, and Discrete Heat Equation -/

section GeneralizedDiffusiveAndHeat

/-- Generalized graph Laplacian `L_g = W_v * (D - W_a)` formed from a node weight matrix `W_v`,
a weighted adjacency matrix `W_a`, and a degree matrix `D`. -/
def generalizedLaplacian {V : Type*} [Fintype V] (Wv Wa D : Matrix V V ℝ) : Matrix V V ℝ :=
  Wv * (D - Wa)

theorem generalizedLaplacian_def {V : Type*} [Fintype V] (Wv Wa D : Matrix V V ℝ) :
    generalizedLaplacian Wv Wa D = Wv * (D - Wa) := by
  rfl

@[simp]
theorem generalizedLaplacian_apply {V : Type*} [Fintype V] (Wv Wa D : Matrix V V ℝ)
    (u v : V) :
    generalizedLaplacian Wv Wa D u v = (Wv * (D - Wa)) u v := by
  rfl

/-- Choosing `W_v = 1` and `W_a = G.adjMatrix ℝ` in `generalizedLaplacian` recovers
`graphLaplacian G`. -/
theorem generalizedLaplacian_one_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    generalizedLaplacian 1 (G.adjMatrix ℝ) (degreeMatrix G) = graphLaplacian G := by
  rw [generalizedLaplacian_def, Matrix.one_mul, graphLaplacian_def]

/-- The diffusive (random-walk normalized) Laplacian `L_d = D⁻¹ * L` of a finite undirected
simple graph `G`. -/
noncomputable def diffusiveLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  (degreeMatrix G)⁻¹ * graphLaplacian G

theorem diffusiveLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    diffusiveLaplacian G = (degreeMatrix G)⁻¹ * graphLaplacian G := by
  rfl

/-- `diffusiveLaplacian G` is the special case `W_v = D⁻¹`, `W_a = A` of
`generalizedLaplacian`. -/
theorem diffusiveLaplacian_eq_generalizedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    diffusiveLaplacian G =
      generalizedLaplacian (degreeMatrix G)⁻¹ (G.adjMatrix ℝ) (degreeMatrix G) := by
  rfl

/-- When every vertex of `G` has positive degree, `degreeMatrix G` is an invertible unit in
`Matrix V V ℝ`. -/
theorem isUnit_degreeMatrix_of_degree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    IsUnit (degreeMatrix G) := by
  rw [degreeMatrix_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro v
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hdeg v).ne')

/-- When every vertex of `G` has positive degree, the inverse of `degreeMatrix G` is the
diagonal matrix of reciprocal node degrees `(G.degree v : ℝ)⁻¹`. -/
theorem inv_degreeMatrix_of_degree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    (degreeMatrix G)⁻¹ = Matrix.diagonal fun v ↦ (G.degree v : ℝ)⁻¹ := by
  rw [degreeMatrix_def, Matrix.inv_diagonal]
  congr 1
  have hu : IsUnit (fun v : V ↦ (G.degree v : ℝ)) :=
    Pi.isUnit_iff.mpr fun v ↦ isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hdeg v).ne')
  rcases hu with ⟨u, hu⟩
  rw [← hu, Ring.inverse_unit]
  ext v
  have hv := congr_fun hu v
  exact eq_inv_of_mul_eq_one_left (by simpa [hv, mul_comm] using congr_fun u.inv_val v)

/-- When every vertex of `G` has positive degree, `diffusiveLaplacian G` equals
`1 - (degreeMatrix G)⁻¹ * G.adjMatrix ℝ`. -/
theorem diffusiveLaplacian_eq_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    diffusiveLaplacian G = 1 - (degreeMatrix G)⁻¹ * G.adjMatrix ℝ := by
  rw [diffusiveLaplacian_def, graphLaplacian_def, Matrix.mul_sub]
  have hunit : IsUnit (degreeMatrix G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_degreeMatrix_of_degree_pos hdeg)
  rw [Matrix.nonsing_inv_mul _ hunit]

/-- Action of `(degreeMatrix G)⁻¹ * G.adjMatrix ℝ` on a vertex signal `h : V → ℝ` when every
vertex has positive degree: the value at `v` is the neighbourhood average
`∑ u ∈ G.neighborFinset v, h u / (G.degree v : ℝ)`. -/
theorem inv_degreeMatrix_mul_adjMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (h : V → ℝ) (v : V) :
    (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ) *ᵥ h) v =
      ∑ u ∈ G.neighborFinset v, h u / (G.degree v : ℝ) := by
  rw [← Matrix.mulVec_mulVec, inv_degreeMatrix_of_degree_pos hdeg, Matrix.mulVec_diagonal,
    SimpleGraph.adjMatrix_mulVec_apply, inv_mul_eq_div]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

/-- Discrete heat diffusion step equivalence on a graph without isolated vertices: the discrete
heat equation `hNext - h = -(diffusiveLaplacian G *ᵥ h)` holds if and only if
`hNext v = (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ) *ᵥ h) v` for all `v`, and equivalently
`hNext v = ∑ u ∈ G.neighborFinset v, h u / (G.degree v : ℝ)` for all `v`. -/
theorem heat_step_iff_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (h hNext : V → ℝ) :
    (hNext - h = -(diffusiveLaplacian G *ᵥ h) ↔
      ∀ v : V, hNext v = (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ) *ᵥ h) v) ∧
    (∀ v : V,
      (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ) *ᵥ h) v =
        ∑ u ∈ G.neighborFinset v, h u / (G.degree v : ℝ)) ∧
    (hNext - h = -(diffusiveLaplacian G *ᵥ h) ↔
      ∀ v : V, hNext v = ∑ u ∈ G.neighborFinset v, h u / (G.degree v : ℝ)) := by
  have havg : ∀ v : V,
      (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ) *ᵥ h) v =
        ∑ u ∈ G.neighborFinset v, h u / (G.degree v : ℝ) :=
    inv_degreeMatrix_mul_adjMatrix_mulVec_apply G hdeg h
  have hstep :
      hNext - h = -(diffusiveLaplacian G *ᵥ h) ↔
        ∀ v : V, hNext v = (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ) *ᵥ h) v := by
    rw [diffusiveLaplacian_eq_one_sub G hdeg, Matrix.sub_mulVec, Matrix.one_mulVec, funext_iff]
    refine forall_congr' fun v ↦ ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    constructor <;> intro hv <;> linarith
  refine ⟨hstep, havg, hstep.trans (forall_congr' fun v ↦ ?_)⟩
  rw [havg v]

/-- Time-discrete heat trajectory formulation: a sequence `h : ℕ → V → ℝ` satisfies
`h (t + 1) - h t = -(diffusiveLaplacian G *ᵥ h t)` at step `t` if and only if every vertex
updates by averaging `h t` over `G.neighborFinset v`. -/
theorem heat_trajectory_step_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (h : ℕ → V → ℝ) (t : ℕ) :
    h (t + 1) - h t = -(diffusiveLaplacian G *ᵥ h t) ↔
      ∀ v : V, h (t + 1) v = ∑ u ∈ G.neighborFinset v, h t u / (G.degree v : ℝ) :=
  (heat_step_iff_sum_neighborFinset G hdeg (h t) (h (t + 1))).2.2

/-- Every vertex of `exampleUndirectedGraph` and `pathThreeGraph` has positive degree,
witnessing non-vacuity of the positive-degree condition on concrete graphs. -/
theorem degree_pos_exampleGraphs :
    (∀ v : Fin 4, 0 < exampleUndirectedGraph.degree v) ∧
      (∀ v : Fin 3, 0 < pathThreeGraph.degree v) := by
  constructor
  · intro v
    fin_cases v <;> decide
  · intro v
    fin_cases v <;> decide

end GeneralizedDiffusiveAndHeat

end Papers.arxiv_2305_05601
