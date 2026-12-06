module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohan Wang, Zhiyong Sun, "Modelling and
   Kron reduction of power flow networks in directed graphs", arXiv:2302.08896 (v1),
   https://arxiv.org/abs/2302.08896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Directed Power Flow Networks and Kron Reduction

Foundational definitions for the directed graph representation of lossless DC power flow networks,
incidence matrices and their outgoing/incoming variations, weighted directed Laplacians, walk
products, sink/source/boundary/retained vertex partitions, reachable vertex subsets, Schur
complement Kron reduction, and iterative Kron reduction.

## Main declarations

- `FiniteWeightedDigraph`: finite loopless directed graph equipped with positive edge weights.
- `FiniteWeightedDigraph.incidenceMatrix`, `FiniteWeightedDigraph.outIncidenceMatrix`,
  `FiniteWeightedDigraph.inIncidenceMatrix`, `FiniteWeightedDigraph.weightDiagonal`,
  `FiniteWeightedDigraph.weightedLaplacian`, `FiniteWeightedDigraph.degreeMatrix`,
  `FiniteWeightedDigraph.convLaplacian`.
- `walkProduct`: walk product along a directed walk in a weighted adjacency matrix.
- `isSink`, `isSource`, `sinkSet`, `sourceSet`.
- `IsValidRetainedSet`, `IsReachableSubset`.
- `retainedBlock`, `eliminatedBlock`, `retainedElimBlock`, `elimRetainedBlock`,
  `schurComplementOf`, `accompanyingMatrix`, `reducedPowerExtraction`, `iterativeKronStep`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.08896v1`):
  - Section 3.1–3.2: `retainedBlock`, `eliminatedBlock`,
    `retainedElimBlock`, `elimRetainedBlock`, `schurComplementOf`, `accompanyingMatrix`,
    `reducedPowerExtraction`, `iterativeKronStep` (Definition 1).
  - Section 3.3: `isSink`, `isSource`,
    `sinkSet`, `sourceSet`, `walkProduct` (Definition 4).
  - Section 4.1: `FiniteWeightedDigraph`,
    `FiniteWeightedDigraph.incidenceMatrix`, `FiniteWeightedDigraph.outIncidenceMatrix`,
    `FiniteWeightedDigraph.inIncidenceMatrix`, `FiniteWeightedDigraph.weightDiagonal`,
    `FiniteWeightedDigraph.weightedLaplacian` (Definition 5).
  - Section 4.2: `IsReachableSubset` (Definition 6).
  - Section 5.1: `IsValidRetainedSet`.
-/

public section

open scoped Matrix
open Finset Relation

namespace Papers.arxiv_2302_08896

/-! ### 1. Sinks, sources, and vertex subsets of a directed graph -/

section VertexRoles

variable {V : Type*}

/-- A vertex `v` in a directed graph `D` is a **sink** if it has no outgoing directed edges
(`∀ w, ¬ D.Adj v w`). -/
@[nolint defsWithUnderscore]
def isSink (D : Digraph V) (v : V) : Prop := ∀ w : V, ¬ D.Adj v w

/-- Definitional unfolding of `isSink`. -/
lemma isSink_def (D : Digraph V) (v : V) : isSink D v ↔ ∀ w : V, ¬ D.Adj v w := by
  unfold isSink; rfl

/-- Characterization of `isSink D v` via empty out-neighborhood. -/
@[simp, grind =]
theorem isSink_iff {D : Digraph V} {v : V} : isSink D v ↔ ∀ w : V, ¬ D.Adj v w :=
  isSink_def D v

/-- A vertex `v` in a directed graph `D` is a **source** if it has no incoming directed edges
(`∀ u, ¬ D.Adj u v`). -/
@[nolint defsWithUnderscore]
def isSource (D : Digraph V) (v : V) : Prop := ∀ u : V, ¬ D.Adj u v

/-- Definitional unfolding of `isSource`. -/
lemma isSource_def (D : Digraph V) (v : V) : isSource D v ↔ ∀ u : V, ¬ D.Adj u v := by
  unfold isSource; rfl

/-- Characterization of `isSource D v` via empty in-neighborhood. -/
@[simp, grind =]
theorem isSource_iff {D : Digraph V} {v : V} : isSource D v ↔ ∀ u : V, ¬ D.Adj u v :=
  isSource_def D v

/-- The set of all sink vertices of `D`. -/
@[nolint defsWithUnderscore]
def sinkSet (D : Digraph V) : Set V := {v : V | isSink D v}

/-- Membership in `sinkSet D`. -/
@[simp, grind =]
theorem mem_sinkSet_iff {D : Digraph V} {v : V} : v ∈ sinkSet D ↔ isSink D v := by
  unfold sinkSet; rfl

/-- The set of all source vertices of `D`. -/
@[nolint defsWithUnderscore]
def sourceSet (D : Digraph V) : Set V := {v : V | isSource D v}

/-- Membership in `sourceSet D`. -/
@[simp, grind =]
theorem mem_sourceSet_iff {D : Digraph V} {v : V} : v ∈ sourceSet D ↔ isSource D v := by
  unfold sourceSet; rfl

/-- Reachability from a sink vertex is reflexive only. -/
theorem isSink_reflTransGen_eq {D : Digraph V} {s v : V} (hs : isSink D s)
    (h : ReflTransGen D.Adj s v) : v = s := by
  induction h with
  | refl => rfl
  | @tail u w _ huw ih =>
    subst ih
    exact False.elim (hs w huw)

end VertexRoles

/-! ### 2. Reachable subsets and valid retained vertex partitions -/

section ReachableAndRetained

variable {V : Type*} [Fintype V]

/-- A proper vertex subset `α : Finset V` with `2 ≤ α.card` is a **reachable subset** of `D`
(Definition 6, Sugiyama–Sato 2022) if every eliminated vertex `u ∉ α` has a directed walk in `D`
to at least one retained vertex `v ∈ α`. -/
@[nolint defsWithUnderscore]
def IsReachableSubset (D : Digraph V) (α : Finset V) : Prop :=
  2 ≤ α.card ∧ α ≠ Finset.univ ∧ ∀ u ∉ α, ∃ v ∈ α, ReflTransGen D.Adj u v

/-- Definitional unfolding of `IsReachableSubset`. -/
lemma isReachableSubset_def (D : Digraph V) (α : Finset V) :
    IsReachableSubset D α ↔
      2 ≤ α.card ∧ α ≠ Finset.univ ∧ ∀ u ∉ α, ∃ v ∈ α, ReflTransGen D.Adj u v := by
  unfold IsReachableSubset; rfl

/-- A retained vertex subset `α : Finset V` is **valid** relative to a boundary set `Vb : Finset V`
(Section 5.1) if `Vb ⊆ α`, `2 ≤ α.card`, and `α ≠ Finset.univ`
(so at least one interior vertex is eliminated). -/
@[nolint defsWithUnderscore]
def IsValidRetainedSet (Vb α : Finset V) : Prop :=
  Vb ⊆ α ∧ 2 ≤ α.card ∧ α ≠ Finset.univ

/-- Definitional unfolding of `IsValidRetainedSet`. -/
lemma isValidRetainedSet_def (Vb α : Finset V) :
    IsValidRetainedSet Vb α ↔ Vb ⊆ α ∧ 2 ≤ α.card ∧ α ≠ Finset.univ := by
  unfold IsValidRetainedSet; rfl

end ReachableAndRetained

/-! ### 3. Walk products -/

section WalkProduct

variable {V : Type*}

/-- The **walk product** `∏ j : Fin k, A (w j.castSucc) (w j.succ)` along a vertex sequence
`w : Fin (k + 1) → V` in a weighted adjacency matrix `A : Matrix V V ℝ` (Definition 4). -/
@[nolint defsWithUnderscore]
def walkProduct {k : ℕ} (A : Matrix V V ℝ) (w : Fin (k + 1) → V) : ℝ :=
  ∏ j : Fin k, A (w j.castSucc) (w j.succ)

/-- Definitional unfolding of `walkProduct`. -/
lemma walkProduct_def {k : ℕ} (A : Matrix V V ℝ) (w : Fin (k + 1) → V) :
    walkProduct A w = ∏ j : Fin k, A (w j.castSucc) (w j.succ) := by
  unfold walkProduct; rfl

/-- The walk product of a zero-step walk is `1`. -/
@[simp]
theorem walkProduct_zero (A : Matrix V V ℝ) (w : Fin 1 → V) :
    walkProduct A w = 1 := by
  simp [walkProduct_def]

end WalkProduct

/-! ### 4. Finite weighted directed graphs and incidence-based weighted Laplacians -/

section WeightedDigraph

/-- A finite loopless weighted directed graph `G = (V, E_d, b)` modeling a lossless DC power flow
network (Sections 3.3 and 4.1), with positive edge
weights `b e > 0` on every directed edge `e ∈ E_d`. -/
structure FiniteWeightedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying directed graph on `V`. -/
  digraph : Digraph V
  /-- Decidability of adjacency for constructive matrix and sum operations. -/
  decAdj : DecidableRel digraph.Adj
  /-- No self-loops are permitted. -/
  loopless : digraph.IsLoopless
  /-- Positive susceptance weight `b_e > 0` on each directed edge `e = (u, v)`. -/
  weight : {p : V × V // digraph.Adj p.1 p.2} → ℝ
  /-- Every edge weight is strictly positive (`b_e > 0`). -/
  weight_pos : ∀ e, 0 < weight e

attribute [instance] FiniteWeightedDigraph.decAdj
attribute [nolint defsWithUnderscore]
  FiniteWeightedDigraph.digraph FiniteWeightedDigraph.decAdj FiniteWeightedDigraph.weight

namespace FiniteWeightedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite type of directed edges of `G`. -/
@[nolint defsWithUnderscore]
abbrev Edge (G : FiniteWeightedDigraph V) : Type _ :=
  {p : V × V // G.digraph.Adj p.1 p.2}

/-- The weighted adjacency matrix `A` of `G` (`A i j = b_{(i,j)}` if `(i, j)` is an edge, else `0`,
eq. `(5)`). -/
@[nolint defsWithUnderscore]
def adjMatrix (G : FiniteWeightedDigraph V) : Matrix V V ℝ :=
  fun i j ↦ if h : G.digraph.Adj i j then G.weight ⟨(i, j), h⟩ else 0

/-- Definitional unfolding of `adjMatrix`. -/
lemma adjMatrix_def (G : FiniteWeightedDigraph V) :
    G.adjMatrix = fun i j ↦ if h : G.digraph.Adj i j then G.weight ⟨(i, j), h⟩ else 0
    := by rfl

/-- Evaluation of `G.adjMatrix` at `(i, j)`. -/
@[simp, grind =]
theorem adjMatrix_apply (G : FiniteWeightedDigraph V) (i j : V) :
    G.adjMatrix i j = if h : G.digraph.Adj i j then G.weight ⟨(i, j), h⟩ else 0
    := by rfl

/-- Every entry of `G.adjMatrix` is non-negative. -/
theorem adjMatrix_nonneg (G : FiniteWeightedDigraph V) (i j : V) :
    0 ≤ G.adjMatrix i j := by
  by_cases h : G.digraph.Adj i j
  · simp [h, (G.weight_pos _).le]
  · simp [h]

/-- Diagonal entries of `G.adjMatrix` vanish because `G.digraph` is loopless. -/
theorem adjMatrix_diag (G : FiniteWeightedDigraph V) (i : V) :
    G.adjMatrix i i = 0 := by
  simp [G.loopless.not_adj_self i]

/-- Positive entries of `G.adjMatrix` coincide with edges of `G.digraph`. -/
theorem adjMatrix_pos_iff (G : FiniteWeightedDigraph V) (i j : V) :
    0 < G.adjMatrix i j ↔ G.digraph.Adj i j := by
  by_cases h : G.digraph.Adj i j
  · simp [h, G.weight_pos]
  · simp [h]

/-- The support digraph of `G.adjMatrix` equals `G.digraph`. -/
@[simp]
theorem supportDigraph_adjMatrix (G : FiniteWeightedDigraph V) :
    G.adjMatrix.supportDigraph = G.digraph := by
  ext i j
  exact G.adjMatrix_pos_iff i j

/-- The incidence matrix `H : Matrix V G.Edge ℝ` of `G` (`Section 3.3`): for a directed edge
`e = (u, v)` from `u` to `v`, `H u e = 1`, `H v e = -1`, and `0` elsewhere. -/
@[nolint defsWithUnderscore]
def incidenceMatrix (G : FiniteWeightedDigraph V) : Matrix V G.Edge ℝ :=
  fun i e ↦ if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0

/-- Definitional unfolding of `incidenceMatrix`. -/
lemma incidenceMatrix_def (G : FiniteWeightedDigraph V) :
    G.incidenceMatrix =
      fun i e ↦ if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0
    := by rfl

/-- Evaluation of `G.incidenceMatrix`. -/
@[simp, grind =]
theorem incidenceMatrix_apply (G : FiniteWeightedDigraph V) (i : V) (e : G.Edge) :
    G.incidenceMatrix i e = if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0
    := by rfl

/-- The outgoing incidence variation `H_o : Matrix V G.Edge ℝ` obtained from `H` by replacing
all `-1` entries with `0` (`Section 3.3`). -/
@[nolint defsWithUnderscore]
def outIncidenceMatrix (G : FiniteWeightedDigraph V) : Matrix V G.Edge ℝ :=
  fun i e ↦ if i = e.1.1 then 1 else 0

/-- Definitional unfolding of `outIncidenceMatrix`. -/
lemma outIncidenceMatrix_def (G : FiniteWeightedDigraph V) :
    G.outIncidenceMatrix = fun i e ↦ if i = e.1.1 then 1 else 0 := by rfl

/-- Evaluation of `G.outIncidenceMatrix`. -/
@[simp, grind =]
theorem outIncidenceMatrix_apply (G : FiniteWeightedDigraph V) (i : V) (e : G.Edge) :
    G.outIncidenceMatrix i e = if i = e.1.1 then 1 else 0 := by rfl

/-- The incoming incidence variation `H_i : Matrix V G.Edge ℝ` obtained from `H` by replacing
all `1` entries with `0` (`Section 3.3`). -/
@[nolint defsWithUnderscore]
def inIncidenceMatrix (G : FiniteWeightedDigraph V) : Matrix V G.Edge ℝ :=
  fun i e ↦ if i = e.1.2 then -1 else 0

/-- Definitional unfolding of `inIncidenceMatrix`. -/
lemma inIncidenceMatrix_def (G : FiniteWeightedDigraph V) :
    G.inIncidenceMatrix = fun i e ↦ if i = e.1.2 then -1 else 0 := by rfl

/-- Evaluation of `G.inIncidenceMatrix`. -/
@[simp, grind =]
theorem inIncidenceMatrix_apply (G : FiniteWeightedDigraph V) (i : V) (e : G.Edge) :
    G.inIncidenceMatrix i e = if i = e.1.2 then -1 else 0 := by rfl

/-- The positive definite diagonal edge-weight matrix `B = diag(b)` (`Section 4.1`). -/
@[nolint defsWithUnderscore]
def weightDiagonal (G : FiniteWeightedDigraph V) : Matrix G.Edge G.Edge ℝ :=
  Matrix.diagonal G.weight

/-- Definitional unfolding of `weightDiagonal`. -/
lemma weightDiagonal_def (G : FiniteWeightedDigraph V) :
    G.weightDiagonal = Matrix.diagonal G.weight := by rfl

/-- The **weighted Laplacian matrix** `L = H_o * B * Hᵀ` of `G` (Definition 5, eq. `(13)`). -/
@[nolint defsWithUnderscore]
def weightedLaplacian (G : FiniteWeightedDigraph V) : Matrix V V ℝ :=
  G.outIncidenceMatrix * G.weightDiagonal * G.incidenceMatrixᵀ

/-- Definitional unfolding of `weightedLaplacian`. -/
lemma weightedLaplacian_def (G : FiniteWeightedDigraph V) :
    G.weightedLaplacian = G.outIncidenceMatrix * G.weightDiagonal * G.incidenceMatrixᵀ
    := by rfl

/-- The diagonal out-degree matrix `D = diag(outWeight A)` (`Section 3.3`). -/
@[nolint defsWithUnderscore]
def degreeMatrix (G : FiniteWeightedDigraph V) : Matrix V V ℝ :=
  Matrix.diagonal G.adjMatrix.outWeight

/-- Definitional unfolding of `degreeMatrix`. -/
lemma degreeMatrix_def (G : FiniteWeightedDigraph V) :
    G.degreeMatrix = Matrix.diagonal G.adjMatrix.outWeight := by rfl

/-- The conventional directed Laplacian matrix `L_conv = D - A = G.adjMatrix.outLaplacian`
(`Section 4.2`, eq. `(15)`). -/
@[nolint defsWithUnderscore]
def convLaplacian (G : FiniteWeightedDigraph V) : Matrix V V ℝ :=
  G.degreeMatrix - G.adjMatrix

/-- Definitional unfolding of `convLaplacian`. -/
lemma convLaplacian_def (G : FiniteWeightedDigraph V) :
    G.convLaplacian = G.degreeMatrix - G.adjMatrix := by rfl

/-- `G.convLaplacian` coincides with `Matrix.outLaplacian G.adjMatrix`. -/
theorem convLaplacian_eq_outLaplacian (G : FiniteWeightedDigraph V) :
    G.convLaplacian = G.adjMatrix.outLaplacian := by
  rw [convLaplacian_def G, degreeMatrix_def G, Matrix.outLaplacian_def]

end FiniteWeightedDigraph

end WeightedDigraph

/-! ### 5. Block submatrices, Schur complement Kron reduction, and iterative Kron step -/

section KronReduction

section Submatrices

variable {V : Type*}

/-- Principal submatrix `L[α, α]` on retained vertices `α : Finset V`. -/
@[nolint defsWithUnderscore]
def retainedBlock (L : Matrix V V ℝ) (α : Finset V) : Matrix α α ℝ :=
  L.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `retainedBlock`. -/
lemma retainedBlock_def (L : Matrix V V ℝ) (α : Finset V) :
    retainedBlock L α = L.submatrix Subtype.val Subtype.val := by
  unfold retainedBlock; rfl

/-- Principal submatrix `L[αᶜ, αᶜ]` on eliminated vertices `αᶜ`. -/
@[nolint defsWithUnderscore]
def eliminatedBlock (L : Matrix V V ℝ) (α : Finset V) :
    Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℝ :=
  L.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `eliminatedBlock`. -/
lemma eliminatedBlock_def (L : Matrix V V ℝ) (α : Finset V) :
    eliminatedBlock L α = L.submatrix Subtype.val Subtype.val := by
  unfold eliminatedBlock; rfl

/-- Off-diagonal block `L[α, αᶜ]` coupling retained rows to eliminated columns. -/
@[nolint defsWithUnderscore]
def retainedElimBlock (L : Matrix V V ℝ) (α : Finset V) :
    Matrix α {v : V // v ∉ α} ℝ :=
  L.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `retainedElimBlock`. -/
lemma retainedElimBlock_def (L : Matrix V V ℝ) (α : Finset V) :
    retainedElimBlock L α = L.submatrix Subtype.val Subtype.val := by
  unfold retainedElimBlock; rfl

/-- Off-diagonal block `L[αᶜ, α]` coupling eliminated rows to retained columns. -/
@[nolint defsWithUnderscore]
def elimRetainedBlock (L : Matrix V V ℝ) (α : Finset V) :
    Matrix {v : V // v ∉ α} α ℝ :=
  L.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `elimRetainedBlock`. -/
lemma elimRetainedBlock_def (L : Matrix V V ℝ) (α : Finset V) :
    elimRetainedBlock L α = L.submatrix Subtype.val Subtype.val := by
  unfold elimRetainedBlock; rfl

/-- One step of **iterative Kron reduction** eliminating a single vertex `k : V` via rank-1
Schur complement `(L / L[{k}, {k}])_{i, j} = L_{i, j} - L_{i, k} * L_{k, j} / L_{k, k}`
(Definition 1, Sugiyama–Sato 2022, eq. `(4)`). -/
@[nolint defsWithUnderscore]
noncomputable def iterativeKronStep (L : Matrix V V ℝ) (k : V) :
    Matrix {v : V // v ≠ k} {v : V // v ≠ k} ℝ :=
  fun i j ↦ L i.1 j.1 - L i.1 k * L k j.1 / L k k

/-- Definitional unfolding of `iterativeKronStep`. -/
lemma iterativeKronStep_def (L : Matrix V V ℝ) (k : V) :
    iterativeKronStep L k =
      fun i j ↦ L i.1 j.1 - L i.1 k * L k j.1 / L k k := by
  unfold iterativeKronStep; rfl

end Submatrices

section FiniteKron

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Kron-reduced Laplacian** `L_red = L_αα - L_ααᶜ * L_{αᶜ, αᶜ}⁻¹ * L_αᶜα`
(Definition 7, eq. `(24)`), i.e., the Schur complement of `L` with
respect to the retained vertices `α`. -/
@[nolint defsWithUnderscore]
noncomputable def schurComplementOf (L : Matrix V V ℝ) (α : Finset V) : Matrix α α ℝ :=
  retainedBlock L α -
    retainedElimBlock L α * (eliminatedBlock L α)⁻¹ * elimRetainedBlock L α

/-- Definitional unfolding of `schurComplementOf`. -/
lemma schurComplementOf_def (L : Matrix V V ℝ) (α : Finset V) :
    schurComplementOf L α =
      retainedBlock L α -
        retainedElimBlock L α * (eliminatedBlock L α)⁻¹ * elimRetainedBlock L α := by
  unfold schurComplementOf; rfl

/-- The accompanying matrix `L_ac = - L_ααᶜ * L_{αᶜ, αᶜ}⁻¹` mapping eliminated power extractions
to retained power extractions (`Section 5.1`, eq. `(23)`). -/
@[nolint defsWithUnderscore]
noncomputable def accompanyingMatrix (L : Matrix V V ℝ) (α : Finset V) :
    Matrix α {v : V // v ∉ α} ℝ :=
  -(retainedElimBlock L α * (eliminatedBlock L α)⁻¹)

/-- Definitional unfolding of `accompanyingMatrix`. -/
lemma accompanyingMatrix_def (L : Matrix V V ℝ) (α : Finset V) :
    accompanyingMatrix L α = -(retainedElimBlock L α * (eliminatedBlock L α)⁻¹) := by
  unfold accompanyingMatrix; rfl

/-- The reduced active power extraction vector `P_{v,red} = P_{v,α} + L_ac *ᵥ P_{v,αᶜ}` at
retained vertices (`Section 5.1`, eq. `(23)` and eq. `(26)`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedPowerExtraction (L : Matrix V V ℝ) (α : Finset V)
    (P : V → ℝ) : α → ℝ :=
  (fun i : α ↦ P i.1) + accompanyingMatrix L α *ᵥ (fun j : {v : V // v ∉ α} ↦ P j.1)

/-- Definitional unfolding of `reducedPowerExtraction`. -/
lemma reducedPowerExtraction_def (L : Matrix V V ℝ) (α : Finset V) (P : V → ℝ) :
    reducedPowerExtraction L α P =
      (fun i : α ↦ P i.1) + accompanyingMatrix L α *ᵥ (fun j : {v : V // v ∉ α} ↦ P j.1) := by
  unfold reducedPowerExtraction; rfl

end FiniteKron

end KronReduction

end Papers.arxiv_2302_08896
