module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yumoto, Tatsuhiro Misumi, "Equivalence
   of lattice operators and graph matrices", arXiv:2311.11320 (v3),
   https://arxiv.org/abs/2311.11320v3, DOI: https://doi.org/10.1093/ptep/ptae009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SkewSpectrum.SkewAdjacency
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Definitions of Graph Matrices, Product Digraphs, and Lattice Operators

This module defines the graph-theoretic matrices, Cartesian-product lattice digraphs,
Clifford gamma-matrix families, and massless free scalar, naive Dirac, and Wilson Dirac lattice
operators studied in Jun Yumoto and Tatsuhiro Misumi, *"Equivalence of lattice operators and graph
matrices"* (`arXiv:2311.11320v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_11320.arcInit`, `Papers.arxiv_2311_11320.arcTer`,
  `Papers.arxiv_2311_11320.IsArcLoop`: initial/terminal endpoints and loop predicate on
  `D.arcSet`.
- `Papers.arxiv_2311_11320.inDegMatrix`, `Papers.arxiv_2311_11320.edgeIncMatrix`,
  `Papers.arxiv_2311_11320.dirIncMatrix`, `Papers.arxiv_2311_11320.weightedAdjMatrix`:
  degree, undirected/directed incidence, and weighted adjacency matrices.
- `Papers.arxiv_2311_11320.edgeCombLapMatrix`,
  `Papers.arxiv_2311_11320.faceCombLapMatrix`,
  `Papers.arxiv_2311_11320.hodgeCombLapMatrix`: 1-skeleton, diagonal face-degree, and full
  2-complex Hodge combinatorial Laplacian matrices.
- `Papers.arxiv_2311_11320.antiSymmAdjMatrix`: anti-symmetrized adjacency matrix
  $A_{\mathrm{as}} = A - A^{\mathsf{T}}$ of a directed graph.
- `Papers.arxiv_2311_11320.bettiZero`, `Papers.arxiv_2311_11320.latticeBosonOp`,
  `Papers.arxiv_2311_11320.latticeBosonAction`: zeroth Betti number and massless free lattice
  scalar boson operator and action.
- `Papers.arxiv_2311_11320.digraphPiBoxProd`, `Papers.arxiv_2311_11320.digraphBoxProd`,
  `Papers.arxiv_2311_11320.piDirectionalLift`: Cartesian box products of digraphs (reusing
  upstream `Digraph.directedCycle` and `Digraph.orientedPath`) and directional Kronecker lifts.
- `Papers.arxiv_2311_11320.IsCliffordGammaFamily`,
  `Papers.arxiv_2311_11320.IsEuclideanGammaFamily`, `Papers.arxiv_2311_11320.gammaRank`,
  `Papers.arxiv_2311_11320.fourierDiracSymbol`, `Papers.arxiv_2311_11320.naiveDiracMatrix`,
  `Papers.arxiv_2311_11320.wilsonTermMatrix`, `Papers.arxiv_2311_11320.wilsonDiracMatrix`,
  `Papers.arxiv_2311_11320.naiveFermionAction`,
  `Papers.arxiv_2311_11320.wilsonFermionAction`: Clifford/Euclidean gamma matrices and
  naive/Wilson lattice Dirac operators and actions.

## Source correspondence

- `draft_lesson.tex`:
  - Section 2.1, Definitions 1–3 (lines 173–212): `arcInit`, `arcTer`, `IsArcLoop`.
  - Section 2.2, Definitions 4–11 & Eqs. (1)–(18) (`\ref{def:adj}`, `\ref{eq:Lap0}`,
    `\ref{eq:Lap1}`, `\ref{eq:nlcm}`, `\ref{eq:lcm}`, `\ref{def:ASAM}`) (lines 236–459):
    `inDegMatrix`, `edgeIncMatrix`, `dirIncMatrix`, `weightedAdjMatrix`, `edgeCombLapMatrix`,
    `faceCombLapMatrix`, `hodgeCombLapMatrix`, `antiSymmAdjMatrix`.
  - Section 3.1 (lines 475–496) & Section 4.1, Eqs. (`\ref{eq:boson1}`)–(`\ref{eq:boson2}`)
    (lines 1246–1275): `bettiZero`, `latticeBosonOp`, `latticeBosonAction`.
  - Section 3.2.1, Fig. (`\ref{digraph:cyc_simpath}`) (lines 513–545): `Digraph.directedCycle`,
    `Digraph.orientedPath`.
  - Section 3.2.3, Eqs. (`\ref{eq:D-dim_graph}`), (`\ref{eq:D_matrix}`) (lines 876–935):
    `digraphPiBoxProd`, `digraphBoxProd`, `piDirectionalLift`, `IsCliffordGammaFamily`,
    `gammaRank`, `fourierDiracSymbol`, `naiveDiracMatrix`.
  - Section 4.2, Eqs. (52)–(56) (lines 1291–1344): `naiveFermionAction`, `wilsonTermMatrix`,
    `wilsonDiracMatrix`, `wilsonFermionAction`.

## Formalization Notes

See `README.md#formalization-notes` (combinatorial Laplacian face-boundary coboundary term
`hodgeCombLapMatrix` vs. diagonal-only `faceCombLapMatrix`, and naive fermion hopping sign).
-/

public section

namespace Papers.arxiv_2311_11320

open Finset Function Matrix
open scoped Matrix Kronecker

/-! ### 1. Digraph Arcs, Endpoints, Loops, and Finiteness -/

section ArcEndpoints

variable {V : Type*}

/-- Scoped decidability of membership in `D.arcSet` when `D.Adj` is decidable. -/
scoped instance instDecidablePredMemArcSet (D : Digraph V) [DecidableRel D.Adj] :
    DecidablePred (· ∈ D.arcSet) :=
  fun p ↦ decidable_of_iff (D.Adj p.1 p.2) D.mem_arcSet_iff.symm

/-- Scoped `Fintype` instance on `D.arcSet` for a finite vertex type `V`. -/
scoped instance instFintypeArcSet [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype D.arcSet :=
  Subtype.fintype (· ∈ D.arcSet)

/-- The cardinality of `D.arcSet` equals `D.arcCount`. -/
theorem card_arcSet [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype.card D.arcSet = D.arcCount := by
  rw [D.arcCount_eq_card_filter, Fintype.card_of_subtype]
  intro p
  simp

/-- The initial vertex (tail) $\mathrm{init}(e)$ of a directed arc $e \in E(D)$. -/
def arcInit (D : Digraph V) (e : D.arcSet) : V :=
  e.1.1

theorem arcInit_def (D : Digraph V) :
    arcInit D = fun e ↦ e.1.1 := by
  rfl

@[simp, grind =]
theorem arcInit_apply (D : Digraph V) (e : D.arcSet) :
    arcInit D e = e.1.1 := by
  rfl

/-- The terminal vertex (head) $\mathrm{ter}(e)$ of a directed arc $e \in E(D)$. -/
def arcTer (D : Digraph V) (e : D.arcSet) : V :=
  e.1.2

theorem arcTer_def (D : Digraph V) :
    arcTer D = fun e ↦ e.1.2 := by
  rfl

@[simp, grind =]
theorem arcTer_apply (D : Digraph V) (e : D.arcSet) :
    arcTer D e = e.1.2 := by
  rfl

/-- Every arc $e \in E(D)$ is directed from `arcInit D e` to `arcTer D e`. -/
theorem adj_arcInit_arcTer (D : Digraph V) (e : D.arcSet) :
    D.Adj (arcInit D e) (arcTer D e) :=
  D.mem_arcSet_iff.mp e.2

/-- A directed arc $e \in E(D)$ is a *loop* if $\mathrm{init}(e) = \mathrm{ter}(e)$. -/
def IsArcLoop (D : Digraph V) (e : D.arcSet) : Prop :=
  arcInit D e = arcTer D e

theorem isArcLoop_def (D : Digraph V) (e : D.arcSet) :
    IsArcLoop D e = (arcInit D e = arcTer D e) := by
  rfl

@[simp, grind =]
theorem isArcLoop_iff (D : Digraph V) (e : D.arcSet) :
    IsArcLoop D e ↔ e.1.1 = e.1.2 := by
  rfl

/-- In a loopless digraph, no directed arc is a loop. -/
theorem not_isArcLoop_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (e : D.arcSet) :
    ¬ IsArcLoop D e :=
  hD.ne_of_adj (D.mem_arcSet_iff.mp e.2)

end ArcEndpoints

/-! ### 2. Degree, Incidence, and Weighted Adjacency Matrices -/

section BasicGraphMatrices

variable {V : Type*}

/-- The directed in-degree matrix $D$ of a finite digraph, defined as the $|V| \times |V|$
diagonal matrix whose $(v, v)$-entry counts the number of directed arcs terminating at $v$. -/
noncomputable def inDegMatrix [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [AddMonoidWithOne R] : Matrix V V R :=
  Matrix.diagonal fun v ↦ (D.inDegree v : R)

theorem inDegMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [AddMonoidWithOne R] :
    inDegMatrix D R = Matrix.diagonal fun v ↦ (D.inDegree v : R) := by
  rfl

@[simp, grind =]
theorem inDegMatrix_apply_same [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [AddMonoidWithOne R] (v : V) :
    inDegMatrix D R v v = (D.inDegree v : R) := by
  exact Matrix.diagonal_apply_eq _ v

theorem inDegMatrix_apply_ne [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [AddMonoidWithOne R] {u v : V} (h : u ≠ v) :
    inDegMatrix D R u v = 0 := by
  exact Matrix.diagonal_apply_ne _ h

theorem inDegMatrix_apply [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [AddMonoidWithOne R] (u v : V) :
    inDegMatrix D R u v = if u = v then (D.inDegree u : R) else 0 := by
  exact Matrix.diagonal_apply _ u v

/-- The $|V| \times |E(G)|$ undirected incidence matrix $B$ of a simple graph $G$, indexed by
vertices $v \in V$ and edges $e \in E(G)$ via `G.incMatrix R`. -/
def edgeIncMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] : Matrix V G.edgeSet R :=
  Matrix.of fun v e ↦ G.incMatrix R v e.1

theorem edgeIncMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    edgeIncMatrix G R = Matrix.of fun v e ↦ G.incMatrix R v e.1 := by
  rfl

@[simp, grind =]
theorem edgeIncMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] (v : V) (e : G.edgeSet) :
    edgeIncMatrix G R v e = if v ∈ e.1 then 1 else 0 := by
  change G.incMatrix R v e.1 = if v ∈ e.1 then 1 else 0
  rw [G.incMatrix_apply']
  have hmem : e.1 ∈ G.incidenceSet v ↔ v ∈ e.1 := and_iff_right e.2
  simp [hmem]

/-- The $|V| \times |E(D)|$ directed incidence matrix $B$ of a digraph $D$ over a ring $R$,
indexed by vertices $v \in V$ and directed arcs $e \in E(D)$. -/
def dirIncMatrix [DecidableEq V] (D : Digraph V) (R : Type*) [Ring R] : Matrix V D.arcSet R :=
  Matrix.of fun v e ↦ (if v = e.1.2 then 1 else 0) - (if v = e.1.1 then 1 else 0)

theorem dirIncMatrix_def [DecidableEq V] (D : Digraph V) (R : Type*) [Ring R] :
    dirIncMatrix D R =
      Matrix.of fun v e ↦ (if v = e.1.2 then 1 else 0) - (if v = e.1.1 then 1 else 0) := by
  rfl

@[simp, grind =]
theorem dirIncMatrix_apply [DecidableEq V] (D : Digraph V) (R : Type*) [Ring R]
    (v : V) (e : D.arcSet) :
    dirIncMatrix D R v e = (if v = e.1.2 then 1 else 0) - (if v = e.1.1 then 1 else 0) := by
  rfl

/-- On a loopless digraph, `dirIncMatrix D R` is the restriction of `D.incMatrix R` from
`V × V` to `D.arcSet`. -/
theorem dirIncMatrix_eq_submatrix_incMatrix [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (R : Type*) [Ring R] :
    dirIncMatrix D R = (D.incMatrix R).submatrix id Subtype.val := by
  ext v e
  have hadj : D.Adj e.1.1 e.1.2 := D.mem_arcSet_iff.mp e.2
  have hne : e.1.1 ≠ e.1.2 := hD.ne_of_adj hadj
  rw [dirIncMatrix_apply, Matrix.submatrix_apply, Digraph.incMatrix_apply]
  simp only [id_eq, hadj, ne_eq, hne, not_false_eq_true, and_self, ↓reduceIte]
  by_cases hv2 : v = e.1.2
  · subst hv2; simp [hne.symm]
  · by_cases hv1 : v = e.1.1
    · subst hv1; simp [hne]
    · simp [hv2, hv1]

/-- Piecewise entry formula for `dirIncMatrix` on a loopless digraph: $-1$ if arc $e$ leaves $v$,
$1$ if arc $e$ enters $v$, and $0$ otherwise. -/
theorem dirIncMatrix_apply_of_isLoopless [DecidableEq V] {D : Digraph V} (hD : D.IsLoopless)
    (R : Type*) [Ring R] (v : V) (e : D.arcSet) :
    dirIncMatrix D R v e = if v = e.1.1 then -1 else if v = e.1.2 then 1 else 0 := by
  have hne : e.1.1 ≠ e.1.2 := not_isArcLoop_of_isLoopless hD e
  rw [dirIncMatrix_apply]
  by_cases h1 : v = e.1.1
  · subst h1; simp [hne]
  · by_cases h2 : v = e.1.2
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- The weighted adjacency matrix of a digraph $D$ with edge weight function $w : V \to V \to R$,
having $(i, j)$-entry $w(i, j)$ when `D.Adj i j` and $0$ otherwise. -/
def weightedAdjMatrix {R : Type*} (D : Digraph V) [DecidableRel D.Adj] (w : V → V → R) [Zero R] :
    Matrix V V R :=
  Matrix.of fun i j ↦ if D.Adj i j then w i j else 0

theorem weightedAdjMatrix_def {R : Type*} (D : Digraph V) [DecidableRel D.Adj] (w : V → V → R)
    [Zero R] :
    weightedAdjMatrix D w = Matrix.of fun i j ↦ if D.Adj i j then w i j else 0 := by
  rfl

@[simp, grind =]
theorem weightedAdjMatrix_apply {R : Type*} (D : Digraph V) [DecidableRel D.Adj] (w : V → V → R)
    [Zero R] (i j : V) :
    weightedAdjMatrix D w i j = if D.Adj i j then w i j else 0 := by
  rfl

/-- With unit weights $w(i, j) = 1$, `weightedAdjMatrix` recovers `D.adjMatrix R`. -/
@[simp]
theorem weightedAdjMatrix_const_one {R : Type*} (D : Digraph V) [DecidableRel D.Adj]
    [Zero R] [One R] :
    weightedAdjMatrix D (fun _ _ ↦ (1 : R)) = D.adjMatrix R := by
  exact (D.adjMatrix_def R).symm

end BasicGraphMatrices

/-! ### 3. Combinatorial Laplacians and Anti-Symmetrized Adjacency Matrix -/

section CombinatorialAndAntiSymm

variable {V : Type*}

/-- The 1-skeleton (edge) combinatorial Laplacian matrix $L_1 = B^{\mathsf{T}} B$ of a finite
digraph $D$ without 2-cell faces, indexed by directed arcs $e \in E(D)$. -/
def edgeCombLapMatrix [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*) [CommRing R] :
    Matrix D.arcSet D.arcSet R :=
  (dirIncMatrix D R)ᵀ * dirIncMatrix D R

theorem edgeCombLapMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [CommRing R] :
    edgeCombLapMatrix D R = (dirIncMatrix D R)ᵀ * dirIncMatrix D R := by
  rfl

/-- The diagonal face-degree augmented combinatorial Laplacian matrix
$B^{\mathsf{T}} B + \mathrm{diag}(\mathrm{deg}(F_e))$ of a finite digraph $D$ with face-degree
function `degF`. -/
def faceCombLapMatrix [Fintype V] [DecidableEq V] (D : Digraph V) (degF : D.arcSet → ℕ)
    (R : Type*) [CommRing R] : Matrix D.arcSet D.arcSet R :=
  edgeCombLapMatrix D R + Matrix.diagonal fun e ↦ (degF e : R)

theorem faceCombLapMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V) (degF : D.arcSet → ℕ)
    (R : Type*) [CommRing R] :
    faceCombLapMatrix D degF R =
      edgeCombLapMatrix D R + Matrix.diagonal fun e ↦ (degF e : R) := by
  rfl

@[simp]
theorem faceCombLapMatrix_zero [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [CommRing R] :
    faceCombLapMatrix D (fun _ ↦ 0) R = edgeCombLapMatrix D R := by
  ext e₁ e₂
  simp [faceCombLapMatrix_def]

/-- The full 2-complex Hodge 1-Laplacian matrix $L_1^{\mathrm{Hodge}} = B_1^{\mathsf{T}} B_1 +
B_2 B_2^{\mathsf{T}}$ of a finite digraph $D$ equipped with a 2-cell face boundary matrix
`B₂ : Matrix D.arcSet F R`. -/
def hodgeCombLapMatrix [Fintype V] [DecidableEq V] {F : Type*} [Fintype F]
    (D : Digraph V) {R : Type*} [CommRing R] (B₂ : Matrix D.arcSet F R) :
    Matrix D.arcSet D.arcSet R :=
  edgeCombLapMatrix D R + B₂ * B₂ᵀ

theorem hodgeCombLapMatrix_def [Fintype V] [DecidableEq V] {F : Type*} [Fintype F]
    (D : Digraph V) {R : Type*} [CommRing R] (B₂ : Matrix D.arcSet F R) :
    hodgeCombLapMatrix D B₂ = edgeCombLapMatrix D R + B₂ * B₂ᵀ := by
  rfl

@[simp]
theorem hodgeCombLapMatrix_zero [Fintype V] [DecidableEq V] {F : Type*} [Fintype F]
    (D : Digraph V) (R : Type*) [CommRing R] :
    hodgeCombLapMatrix D (0 : Matrix D.arcSet F R) = edgeCombLapMatrix D R := by
  simp [hodgeCombLapMatrix_def]

/-- The anti-symmetrized adjacency matrix $A_{\mathrm{as}} = A - A^{\mathsf{T}}$ of a digraph $D$
over a ring $R$. -/
noncomputable def antiSymmAdjMatrix (D : Digraph V) (R : Type*) [Ring R] : Matrix V V R :=
  D.adjMatrix R - (D.adjMatrix R)ᵀ

theorem antiSymmAdjMatrix_def (D : Digraph V) (R : Type*) [Ring R] :
    antiSymmAdjMatrix D R = D.adjMatrix R - (D.adjMatrix R)ᵀ := by
  rfl

@[simp, grind =]
theorem antiSymmAdjMatrix_apply (D : Digraph V) [DecidableRel D.Adj] (R : Type*) [Ring R]
    (i j : V) :
    antiSymmAdjMatrix D R i j = (if D.Adj i j then 1 else 0) - (if D.Adj j i then 1 else 0) := by
  rw [antiSymmAdjMatrix_def, Matrix.sub_apply, Matrix.transpose_apply, D.adjMatrix_apply,
    D.adjMatrix_apply]

/-- Skew-symmetry of the anti-symmetrized adjacency matrix:
$A_{\mathrm{as}}^{\mathsf{T}} = -A_{\mathrm{as}}$. -/
@[simp]
theorem transpose_antiSymmAdjMatrix (D : Digraph V) (R : Type*) [Ring R] :
    (antiSymmAdjMatrix D R)ᵀ = -antiSymmAdjMatrix D R := by
  rw [antiSymmAdjMatrix_def, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]

/-- Skew-Hermiticity of the anti-symmetrized adjacency matrix over any star ring:
$A_{\mathrm{as}}^\dagger = -A_{\mathrm{as}}$. -/
@[simp]
theorem conjTranspose_antiSymmAdjMatrix (D : Digraph V) (R : Type*) [Ring R] [StarRing R] :
    (antiSymmAdjMatrix D R)ᴴ = -antiSymmAdjMatrix D R := by
  classical
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, antiSymmAdjMatrix_apply,
    antiSymmAdjMatrix_apply]
  by_cases hij : D.Adj i j <;> by_cases hji : D.Adj j i <;> simp [hij, hji]

/-- Diagonal entries of `antiSymmAdjMatrix` vanish. -/
@[simp]
theorem antiSymmAdjMatrix_apply_self (D : Digraph V) (R : Type*) [Ring R] (i : V) :
    antiSymmAdjMatrix D R i i = 0 := by
  classical
  simp

/-- Piecewise entry formula for `antiSymmAdjMatrix` on an oriented digraph (having no anti-parallel
arcs): $1$ if an arc leaves $i$ and enters $j$, $-1$ if an arc leaves $j$ and enters $i$, and $0$
otherwise. -/
theorem antiSymmAdjMatrix_apply_of_isOriented {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOriented) (R : Type*) [Ring R] (i j : V) :
    antiSymmAdjMatrix D R i j =
      if D.Adj i j then 1 else if D.Adj j i then -1 else 0 := by
  rw [antiSymmAdjMatrix_apply]
  by_cases hij : D.Adj i j
  · have hji : ¬ D.Adj j i := hD.not_adj_symm hij
    simp [hij, hji]
  · by_cases hji : D.Adj j i <;> simp [hij, hji]

/-- For any orientation $D$ of a simple graph $G$, the real anti-symmetrized adjacency matrix
`antiSymmAdjMatrix D ℝ` satisfies `G.IsSkewAdjMatrix`. -/
theorem isSkewAdjMatrix_antiSymmAdjMatrix {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) :
    G.IsSkewAdjMatrix (antiSymmAdjMatrix D ℝ) := by
  classical
  rw [SimpleGraph.isSkewAdjMatrix_iff]
  refine ⟨transpose_antiSymmAdjMatrix D ℝ, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [antiSymmAdjMatrix_apply_of_isOriented hD.isOriented]
    rcases hD.adj_or_adj_of_adj hij with hdij | hdji
    · exact Or.inl (by simp [hdij])
    · have hnot : ¬ D.Adj i j := hD.isOriented.not_adj_symm hdji
      exact Or.inr (by simp [hnot, hdji])
  · have hnot1 : ¬ D.Adj i j := fun h ↦ hij (hD.adj_of_adj h)
    have hnot2 : ¬ D.Adj j i := fun h ↦ hij (hD.adj_of_adj h).symm
    simp [hnot1, hnot2]

end CombinatorialAndAntiSymm

/-! ### 4. Zeroth Betti Number and Lattice Scalar Boson Operator -/

section BettiAndBoson

variable {V : Type*}

/-- The zeroth Betti number $\beta_0(G)$ of a simple graph $G$, defined as the cardinality of its
connected components `Nat.card G.ConnectedComponent`. -/
noncomputable def bettiZero (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

theorem bettiZero_def (G : SimpleGraph V) :
    bettiZero G = Nat.card G.ConnectedComponent := by
  rfl

theorem bettiZero_eq_card_connectedComponent (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    bettiZero G = Fintype.card G.ConnectedComponent :=
  Nat.card_eq_fintype_card

/-- A connected simple graph has zeroth Betti number $\beta_0(G) = 1$. -/
theorem bettiZero_eq_one_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    bettiZero G = 1 :=
  G.card_connectedComponent_eq_one_iff.mpr hG

/-- The massless free lattice scalar boson operator $\mathcal{B} = -\frac{1}{2} L(G)$ on a finite
simple graph $G$. -/
noncomputable def latticeBosonOp [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  -(1 / 2 : ℝ) • G.lapMatrix ℝ

theorem latticeBosonOp_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    latticeBosonOp G = -(1 / 2 : ℝ) • G.lapMatrix ℝ := by
  rfl

@[simp, grind =]
theorem latticeBosonOp_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) :
    latticeBosonOp G i j = -(1 / 2 : ℝ) * G.lapMatrix ℝ i j := by
  rfl

/-- The massless free lattice scalar action $S_{\mathrm{b}}(\phi) = \phi^{\mathsf{T}} \mathcal{B}
\phi$ of a real scalar field $\phi : V \to \mathbb{R}$ on $G$. -/
noncomputable def latticeBosonAction [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : V → ℝ) : ℝ :=
  φ ⬝ᵥ (latticeBosonOp G *ᵥ φ)

theorem latticeBosonAction_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    latticeBosonAction G = fun φ ↦ φ ⬝ᵥ (latticeBosonOp G *ᵥ φ) := by
  rfl

@[simp, grind =]
theorem latticeBosonAction_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : V → ℝ) :
    latticeBosonAction G φ = φ ⬝ᵥ (latticeBosonOp G *ᵥ φ) := by
  rfl

end BettiAndBoson

/-! ### 5. Box Products and Directional Kronecker Lifts -/

section LatticeDigraphs

/-- The indexed Cartesian box product $\Box_{i \in \iota} D_i$ of a family of directed graphs
`D : ∀ i, Digraph (V i)`. -/
def digraphPiBoxProd {ι : Type*} {V : ι → Type*} (D : ∀ i, Digraph (V i)) :
    Digraph (∀ i, V i) where
  Adj x y := ∃ i, (D i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

theorem digraphPiBoxProd_def {ι : Type*} {V : ι → Type*} (D : ∀ i, Digraph (V i)) :
    digraphPiBoxProd D =
      { Adj := fun x y ↦ ∃ i, (D i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j } := by
  rfl

@[simp, grind =]
theorem digraphPiBoxProd_adj {ι : Type*} {V : ι → Type*} {D : ∀ i, Digraph (V i)}
    {x y : ∀ i, V i} :
    (digraphPiBoxProd D).Adj x y ↔
      ∃ i, (D i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j := by
  rfl

/-- Decidable adjacency instance for `digraphPiBoxProd`. -/
instance instDecidableRelDigraphPiBoxProdAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (D : ∀ i, Digraph (V i))
    [∀ i, DecidableRel (D i).Adj] :
    DecidableRel (digraphPiBoxProd D).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (∃ i, (D i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j))

/-- The binary Cartesian box product $D_1 \Box D_2$ of two directed graphs `D₁ : Digraph V` and
`D₂ : Digraph W`. -/
def digraphBoxProd {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) : Digraph (V × W) where
  Adj x y := (D₁.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ D₂.Adj x.2 y.2)

theorem digraphBoxProd_def {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) :
    digraphBoxProd D₁ D₂ =
      { Adj := fun x y ↦ (D₁.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ D₂.Adj x.2 y.2) } := by
  rfl

@[simp, grind =]
theorem digraphBoxProd_adj {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W} {x y : V × W} :
    (digraphBoxProd D₁ D₂).Adj x y ↔
      (D₁.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ D₂.Adj x.2 y.2) := by
  rfl

/-- Decidable adjacency instance for `digraphBoxProd`. -/
instance instDecidableRelDigraphBoxProdAdj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (D₁ : Digraph V) (D₂ : Digraph W) [DecidableRel D₁.Adj] [DecidableRel D₂.Adj] :
    DecidableRel (digraphBoxProd D₁ D₂).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((D₁.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ D₂.Adj x.2 y.2)))

/-- The directional Kronecker lift of a single-factor matrix `M : Matrix (V i) (V i) R` along
direction `i : ι` to the product vertex space `∀ j, V j`. -/
def piDirectionalLift {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ j, DecidableEq (V j)] {R : Type*} [Zero R] (i : ι) (M : Matrix (V i) (V i) R) :
    Matrix (∀ j, V j) (∀ j, V j) R :=
  Matrix.of fun x y ↦ if ∀ j, j ≠ i → x j = y j then M (x i) (y i) else 0

theorem piDirectionalLift_def {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ j, DecidableEq (V j)] {R : Type*} [Zero R] (i : ι) (M : Matrix (V i) (V i) R) :
    piDirectionalLift i M =
      Matrix.of fun x y ↦ if ∀ j, j ≠ i → x j = y j then M (x i) (y i) else 0 := by
  rfl

@[simp, grind =]
theorem piDirectionalLift_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ j, DecidableEq (V j)] {R : Type*} [Zero R] (i : ι) (M : Matrix (V i) (V i) R)
    (x y : ∀ j, V j) :
    piDirectionalLift i M x y = if ∀ j, j ≠ i → x j = y j then M (x i) (y i) else 0 := by
  rfl

end LatticeDigraphs

/-! ### 6. Clifford and Euclidean Gamma Matrices and Lattice Dirac / Wilson Operators -/

section DiracAndWilson

/-- A family of $S \times S$ complex matrices `γ : ι → Matrix S S ℂ` is a *Clifford gamma-matrix
family* if it satisfies the Clifford algebra anticommutation relation
$\{\gamma_\mu, \gamma_\nu\} = 2 \delta_{\mu\nu} \mathbf{1}_S$. -/
structure IsCliffordGammaFamily {ι S : Type*} [Fintype S] [DecidableEq S]
    (γ : ι → Matrix S S ℂ) : Prop where
  /-- Clifford anticommutation relation:
  $\gamma_\mu \gamma_\nu + \gamma_\nu \gamma_\mu = 2 \delta_{\mu\nu} \mathbf{1}_S$. -/
  anticomm : ∀ μ ν,
    γ μ * γ ν + γ ν * γ μ =
      @ite _ (μ = ν) (Classical.propDecidable (μ = ν)) ((2 : ℂ) • (1 : Matrix S S ℂ)) 0

@[simp, grind =]
theorem isCliffordGammaFamily_iff {ι S : Type*} [Fintype S] [DecidableEq S]
    {γ : ι → Matrix S S ℂ} :
    IsCliffordGammaFamily γ ↔
      ∀ μ ν, γ μ * γ ν + γ ν * γ μ =
        @ite _ (μ = ν) (Classical.propDecidable (μ = ν)) ((2 : ℂ) • (1 : Matrix S S ℂ)) 0 :=
  ⟨fun h ↦ h.anticomm, fun h ↦ ⟨h⟩⟩

/-- A Clifford gamma-matrix family `γ : ι → Matrix S S ℂ` is *Euclidean* (Hermitian) if each
$\gamma_\mu$ additionally satisfies $\gamma_\mu^\dagger = \gamma_\mu$. -/
structure IsEuclideanGammaFamily {ι S : Type*} [Fintype S] [DecidableEq S]
    (γ : ι → Matrix S S ℂ) : Prop extends IsCliffordGammaFamily γ where
  /-- Each Euclidean gamma matrix is Hermitian: $\gamma_\mu^\dagger = \gamma_\mu$. -/
  hermitian : ∀ μ, (γ μ)ᴴ = γ μ

@[simp, grind =]
theorem isEuclideanGammaFamily_iff {ι S : Type*} [Fintype S] [DecidableEq S]
    {γ : ι → Matrix S S ℂ} :
    IsEuclideanGammaFamily γ ↔
      IsCliffordGammaFamily γ ∧ ∀ μ, (γ μ)ᴴ = γ μ :=
  ⟨fun h ↦ ⟨h.toIsCliffordGammaFamily, h.hermitian⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The matrix rank $\mathrm{rank}\,\gamma = |S|$ of a Clifford gamma-matrix representation on
spinor index type `S` (proved equal to `(γ μ).rank` for every direction `μ`). -/
def gammaRank {ι S : Type*} [Fintype S] (_γ : ι → Matrix S S ℂ) : ℕ :=
  Fintype.card S

@[simp, grind =]
theorem gammaRank_eq_card {ι S : Type*} [Fintype S] (γ : ι → Matrix S S ℂ) :
    gammaRank γ = Fintype.card S := by
  rfl

/-- The Fourier-Dirac momentum-space symbol
$\hat{\mathcal{D}}(k) = 2 i \sum_{\mu} k_\mu \gamma_\mu$. -/
def fourierDiracSymbol {ι S : Type*} [Fintype ι] (γ : ι → Matrix S S ℂ) (k : ι → ℝ) :
    Matrix S S ℂ :=
  (2 * Complex.I) • ∑ μ : ι, (k μ : ℂ) • γ μ

theorem fourierDiracSymbol_def {ι S : Type*} [Fintype ι] (γ : ι → Matrix S S ℂ) (k : ι → ℝ) :
    fourierDiracSymbol γ k = (2 * Complex.I) • ∑ μ : ι, (k μ : ℂ) • γ μ := by
  rfl

@[simp, grind =]
theorem fourierDiracSymbol_apply {ι S : Type*} [Fintype ι] (γ : ι → Matrix S S ℂ) (k : ι → ℝ)
    (s t : S) :
    fourierDiracSymbol γ k s t = (2 * Complex.I) * ∑ μ : ι, (k μ : ℂ) * γ μ s t := by
  simp [fourierDiracSymbol_def, Matrix.sum_apply, Finset.mul_sum]

/-- The position-space $D$-dimensional naive lattice Dirac matrix
$\mathcal{D}(G) = \sum_{\mu} (A_{\mathrm{as}})_\mu \otimes \gamma_\mu$ on a product digraph
$G = \Box_\mu D_\mu$. -/
noncomputable def naiveDiracMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (D : ∀ i, Digraph (V i))
    {S : Type*} (γ : ι → Matrix S S ℂ) :
    Matrix ((∀ i, V i) × S) ((∀ i, V i) × S) ℂ :=
  ∑ μ : ι, piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ γ μ

theorem naiveDiracMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (D : ∀ i, Digraph (V i))
    {S : Type*} (γ : ι → Matrix S S ℂ) :
    naiveDiracMatrix D γ =
      ∑ μ : ι, piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ) ⊗ₖ γ μ := by
  rfl

@[simp, grind =]
theorem naiveDiracMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (D : ∀ i, Digraph (V i))
    {S : Type*} (γ : ι → Matrix S S ℂ) (p q : (∀ i, V i) × S) :
    naiveDiracMatrix D γ p q =
      ∑ μ : ι, piDirectionalLift μ (antiSymmAdjMatrix (D μ) ℂ) p.1 q.1 * γ μ p.2 q.2 := by
  simp [naiveDiracMatrix_def, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- The massless free naive lattice fermion action $S_{\mathrm{f}}(\bar{\psi}, \psi) =
\bar{\psi} \mathcal{D}(G) \psi$. -/
noncomputable def naiveFermionAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] (γ : ι → Matrix S S ℂ)
    (ψbar ψ : (∀ i, V i) × S → ℂ) : ℂ :=
  ψbar ⬝ᵥ (naiveDiracMatrix D γ *ᵥ ψ)

theorem naiveFermionAction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] (γ : ι → Matrix S S ℂ) :
    naiveFermionAction D γ = fun ψbar ψ ↦ ψbar ⬝ᵥ (naiveDiracMatrix D γ *ᵥ ψ) := by
  rfl

@[simp, grind =]
theorem naiveFermionAction_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (D : ∀ i, Digraph (V i))
    {S : Type*} [Fintype S] (γ : ι → Matrix S S ℂ)
    (ψbar ψ : (∀ i, V i) × S → ℂ) :
    naiveFermionAction D γ ψbar ψ = ψbar ⬝ᵥ (naiveDiracMatrix D γ *ᵥ ψ) := by
  rfl

/-- The Wilson term matrix $\mathcal{W}(G) = \frac{1}{2} L(G) \otimes \mathbf{1}_S$ of a finite
simple graph $G$ on spinor index type `S`. -/
noncomputable def wilsonTermMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (S : Type*) [DecidableEq S] :
    Matrix (W × S) (W × S) ℂ :=
  ((1 / 2 : ℂ) • G.lapMatrix ℂ) ⊗ₖ (1 : Matrix S S ℂ)

theorem wilsonTermMatrix_def {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (S : Type*) [DecidableEq S] :
    wilsonTermMatrix G S = ((1 / 2 : ℂ) • G.lapMatrix ℂ) ⊗ₖ (1 : Matrix S S ℂ) := by
  rfl

@[simp, grind =]
theorem wilsonTermMatrix_apply {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (S : Type*) [DecidableEq S]
    (p q : W × S) :
    wilsonTermMatrix G S p q =
      ((1 / 2 : ℂ) * G.lapMatrix ℂ p.1 q.1) * (if p.2 = q.2 then 1 else 0) := by
  simp [wilsonTermMatrix_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The massless Wilson lattice Dirac operator
$\mathcal{D}_{\mathrm{W}}(G) = \mathcal{D}(G) + \mathcal{W}(G) =
\sum_\mu (A_{\mathrm{as}})_\mu \otimes \gamma_\mu + \frac{1}{2} L(G) \otimes \mathbf{1}_S$ on a
product lattice with factor digraphs `D` and underlying undirected factor graphs `G`. -/
noncomputable def wilsonDiracMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [DecidableEq S] (γ : ι → Matrix S S ℂ) :
    Matrix ((∀ i, V i) × S) ((∀ i, V i) × S) ℂ :=
  naiveDiracMatrix D γ + wilsonTermMatrix (SimpleGraph.piBoxProd G) S

theorem wilsonDiracMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [DecidableEq S] (γ : ι → Matrix S S ℂ) :
    wilsonDiracMatrix D G γ =
      naiveDiracMatrix D γ + wilsonTermMatrix (SimpleGraph.piBoxProd G) S := by
  rfl

@[simp, grind =]
theorem wilsonDiracMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [DecidableEq S] (γ : ι → Matrix S S ℂ)
    (p q : (∀ i, V i) × S) :
    wilsonDiracMatrix D G γ p q =
      naiveDiracMatrix D γ p q + wilsonTermMatrix (SimpleGraph.piBoxProd G) S p q := by
  rfl

/-- The massless Wilson lattice fermion action
$S_{\mathrm{W}}(\bar{\psi}, \psi) = \bar{\psi} [\mathcal{D}(G) + \mathcal{W}(G)] \psi$. -/
noncomputable def wilsonFermionAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [Fintype S] [DecidableEq S] (γ : ι → Matrix S S ℂ)
    (ψbar ψ : (∀ i, V i) × S → ℂ) : ℂ :=
  ψbar ⬝ᵥ (wilsonDiracMatrix D G γ *ᵥ ψ)

theorem wilsonFermionAction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [Fintype S] [DecidableEq S] (γ : ι → Matrix S S ℂ) :
    wilsonFermionAction D G γ = fun ψbar ψ ↦ ψbar ⬝ᵥ (wilsonDiracMatrix D G γ *ᵥ ψ) := by
  rfl

@[simp, grind =]
theorem wilsonFermionAction_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [Fintype S] [DecidableEq S] (γ : ι → Matrix S S ℂ)
    (ψbar ψ : (∀ i, V i) × S → ℂ) :
    wilsonFermionAction D G γ ψbar ψ = ψbar ⬝ᵥ (wilsonDiracMatrix D G γ *ᵥ ψ) := by
  rfl

end DiracAndWilson

end Papers.arxiv_2311_11320

end
