module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Renaud Lambiotte, "SHEEP:
   Signed Hamiltonian Eigenvector Embedding for Proximity", arXiv:2302.07129 (v1),
   https://arxiv.org/abs/2302.07129. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SignedGraph.Looped
public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for SHEEP (Signed Hamiltonian Eigenvector Embedding for Proximity)

This module defines the algebraic, spectral, and energetic objects of Babul and Lambiotte
(`arXiv:2302.07129v1`) on canonical `Mathlib` and `PaperLib` carriers
(`SimpleGraph.LoopedSignedGraph`, `Matrix`, `Matrix.IsHermitian.eigenvaluesInc`,
`EuclideanSpace ℝ`, and `ProbabilityTheory.kendallConcordanceDiff`).

## Main declarations

* **Signed graph matrices and Laplacians**:
  `IsLoopless`, `IsCompleteSignedGraph`, `completeNegSignedGraph`,
  `isCompleteSignedGraph_completeNegSignedGraph`, `posEdgeSet`, `negEdgeSet`, `adjMatrix`,
  `posAdjMatrix`, `negAdjMatrix`, `adjMatrix_eq_posAdjMatrix_add_negAdjMatrix`, `posDegree`,
  `negDegree`, `netDegree`, `posDegreeMatrix`, `negDegreeMatrix`, `posLaplacian`,
  `opposingLaplacian`, `repellingLaplacian`, `opposingLaplacian_eq_posLaplacian_add`,
  `repellingLaplacian_eq_posLaplacian_sub`, `isHermitian_opposingLaplacian`,
  `isHermitian_repellingLaplacian`,
  `opposingLaplacian_eq_repellingLaplacian_add_two_mul_negDegreeMatrix`, and
  `repellingLaplacian_mulVec_one`.
* **Spring/anti-spring Hamiltonians, ground state energy, and sign-reshuffling null model**:
  `springHamiltonian`, `normSpringHamiltonian`, `groundStateEnergy`, `signReshuffleEnsemble`,
  `mem_signReshuffleEnsemble_self`, `signReshuffleEnsemble_nonempty`,
  `nullMeanGroundStateEnergy`, `nullStdGroundStateEnergy`, and `biPolarizationZScore`.
* **Higher-dimensional SHEEP embedding and generalized distance Hamiltonian**:
  `ascEigenbasis`, `sheepEmbedding`, `nodeExtremism`, `rankOneDistMatrix`, `distMatrix`,
  `distHamiltonian`, `normDistHamiltonian`, `generalizedHamiltonian`, and
  `normGeneralizedHamiltonian`.
* **Kendall's $\tau$ and threshold signed graphs**:
  `kendallTau` and `thresholdSignedGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.07129v1`):
* Section I.A (Notation): `IsLoopless`, `IsCompleteSignedGraph`, `posEdgeSet`, `negEdgeSet`,
  `adjMatrix`, `posAdjMatrix`, `negAdjMatrix`, `posDegree`, `negDegree`, `posDegreeMatrix`,
  `negDegreeMatrix`.
* Section III.A–C, Eqs. (2)–(9): `springHamiltonian`, `normSpringHamiltonian`, `posLaplacian`,
  `opposingLaplacian`, `repellingLaplacian`, `groundStateEnergy`.
* Section IV & IV.B, Eq. (13): `signReshuffleEnsemble`, `nullMeanGroundStateEnergy`,
  `nullStdGroundStateEnergy`, `biPolarizationZScore`.
* Section V.B, Eqs. (19)–(25): `ascEigenbasis`, `sheepEmbedding`, `rankOneDistMatrix`,
  `distMatrix`, `distHamiltonian`, `normDistHamiltonian`, `generalizedHamiltonian`,
  `normGeneralizedHamiltonian`.
* Section VI.A–B: `kendallTau`, `thresholdSignedGraph`, `netDegree`, `nodeExtremism`.

Note: `normSpringHamiltonian`, `normDistHamiltonian`, and `normGeneralizedHamiltonian` record
the $\frac{1}{2}$-prefactored ordered-pair convention alongside the unscaled ordered-pair
definitions `springHamiltonian`, `distHamiltonian`, and `generalizedHamiltonian`
(see `README.md#formalization-notes`).
-/

@[expose] public section

open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2302_07129

/-! ### 1. Signed Graph Adjacency Matrices, Degrees, and Laplacians -/

section SignedGraphMatrices

variable {V : Type*}

/-- A signed graph is loopless when every diagonal loop weight vanishes (`A_{ii} = 0`). -/
def IsLoopless (G : SimpleGraph.LoopedSignedGraph V) : Prop :=
  ∀ v : V, G.loopWeight v = 0

/-- Definitional unfolding of `IsLoopless`. -/
lemma isLoopless_def (G : SimpleGraph.LoopedSignedGraph V) :
    IsLoopless G ↔ ∀ v : V, G.loopWeight v = 0 := Iff.rfl

/-- A signed graph is `n`-complete when it is loopless and every pair of distinct vertices is
connected by a positive or negative edge. -/
def IsCompleteSignedGraph (G : SimpleGraph.LoopedSignedGraph V) : Prop :=
  IsLoopless G ∧ G.toSimpleGraph = ⊤

/-- Definitional unfolding of `IsCompleteSignedGraph`. -/
lemma isCompleteSignedGraph_def (G : SimpleGraph.LoopedSignedGraph V) :
    IsCompleteSignedGraph G ↔ IsLoopless G ∧ G.toSimpleGraph = ⊤ := Iff.rfl

/-- Complete `n`-vertex signed graph `Ĝ` in which every pair of distinct vertices is connected
by a negative edge and all diagonal loop weights vanish (Section IV.A and Appendix A). -/
noncomputable def completeNegSignedGraph (V : Type*) : SimpleGraph.LoopedSignedGraph V :=
  SimpleGraph.LoopedSignedGraph.ofSimpleGraph ⊤ (fun _ ↦ -1) (fun _ ↦ none)

/-- Definitional unfolding of `completeNegSignedGraph`. -/
lemma completeNegSignedGraph_def (V : Type*) :
    completeNegSignedGraph V =
      SimpleGraph.LoopedSignedGraph.ofSimpleGraph ⊤ (fun _ ↦ -1) (fun _ ↦ none) := rfl

/-- `completeNegSignedGraph V` is an `n`-complete signed graph (loopless with complete underlying
simple graph `⊤`). -/
theorem isCompleteSignedGraph_completeNegSignedGraph (V : Type*) :
    IsCompleteSignedGraph (completeNegSignedGraph V) :=
  ⟨fun v ↦ by simp [completeNegSignedGraph_def], by simp [completeNegSignedGraph_def]⟩

/-- Set of positive edges of `G`: unordered edges `e ∈ G.toSimpleGraph.edgeSet` with sign `1`. -/
def posEdgeSet (G : SimpleGraph.LoopedSignedGraph V) : Set (Sym2 V) :=
  {e ∈ G.toSimpleGraph.edgeSet | G.edgeSign e = 1}

/-- Definitional unfolding of `posEdgeSet`. -/
lemma posEdgeSet_def (G : SimpleGraph.LoopedSignedGraph V) :
    posEdgeSet G = {e ∈ G.toSimpleGraph.edgeSet | G.edgeSign e = 1} := rfl

/-- Set of negative edges of `G`: unordered edges `e ∈ G.toSimpleGraph.edgeSet` with sign `-1`. -/
def negEdgeSet (G : SimpleGraph.LoopedSignedGraph V) : Set (Sym2 V) :=
  {e ∈ G.toSimpleGraph.edgeSet | G.edgeSign e = -1}

/-- Definitional unfolding of `negEdgeSet`. -/
lemma negEdgeSet_def (G : SimpleGraph.LoopedSignedGraph V) :
    negEdgeSet G = {e ∈ G.toSimpleGraph.edgeSet | G.edgeSign e = -1} := rfl

/-- Real signed adjacency matrix `A ∈ ℝ^{V × V}` of `G`, with entries in `{-1, 0, 1}`. -/
def adjMatrix (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  G.interactionMatrix.map Int.cast

/-- Definitional unfolding of `adjMatrix`. -/
lemma adjMatrix_def (G : SimpleGraph.LoopedSignedGraph V) :
    adjMatrix G = G.interactionMatrix.map Int.cast := rfl

@[simp]
lemma adjMatrix_apply (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    adjMatrix G i j = (G.interactionMatrix i j : ℝ) := rfl

/-- Positive adjacency matrix `A⁺` with `A⁺_{ij} = 1` if `A_{ij} = 1` and `0` otherwise. -/
def posAdjMatrix (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.interactionMatrix i j = 1 then 1 else 0

/-- Definitional unfolding of `posAdjMatrix`. -/
lemma posAdjMatrix_def (G : SimpleGraph.LoopedSignedGraph V) :
    posAdjMatrix G = Matrix.of fun i j ↦ if G.interactionMatrix i j = 1 then 1 else 0 := rfl

@[simp]
lemma posAdjMatrix_apply (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    posAdjMatrix G i j = if G.interactionMatrix i j = 1 then 1 else 0 := rfl

/-- Negative adjacency matrix `A⁻` with `A⁻_{ij} = -1` if `A_{ij} = -1` and `0` otherwise. -/
def negAdjMatrix (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.interactionMatrix i j = -1 then -1 else 0

/-- Definitional unfolding of `negAdjMatrix`. -/
lemma negAdjMatrix_def (G : SimpleGraph.LoopedSignedGraph V) :
    negAdjMatrix G = Matrix.of fun i j ↦ if G.interactionMatrix i j = -1 then -1 else 0 := rfl

@[simp]
lemma negAdjMatrix_apply (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    negAdjMatrix G i j = if G.interactionMatrix i j = -1 then -1 else 0 := rfl

/-- The signed adjacency matrix decomposes as `A = A⁺ + A⁻`. -/
theorem adjMatrix_eq_posAdjMatrix_add_negAdjMatrix (G : SimpleGraph.LoopedSignedGraph V) :
    adjMatrix G = posAdjMatrix G + negAdjMatrix G := by
  ext i j
  simp only [adjMatrix_apply, Matrix.add_apply, posAdjMatrix_apply, negAdjMatrix_apply,
    SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]
  rcases G.interactionMatrix_mem i j with h | h | h
  · rw [SimpleGraph.LoopedSignedGraph.interactionMatrix_apply] at h; simp [h]
  · rw [SimpleGraph.LoopedSignedGraph.interactionMatrix_apply] at h; simp [h]
  · rw [SimpleGraph.LoopedSignedGraph.interactionMatrix_apply] at h; simp [h]

/-- `posAdjMatrix G` is symmetric. -/
theorem isSymm_posAdjMatrix (G : SimpleGraph.LoopedSignedGraph V) : (posAdjMatrix G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, posAdjMatrix_apply,
    SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, G.matrixWeight_symm i j]
  rfl

/-- `negAdjMatrix G` is symmetric. -/
theorem isSymm_negAdjMatrix (G : SimpleGraph.LoopedSignedGraph V) : (negAdjMatrix G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, negAdjMatrix_apply,
    SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, G.matrixWeight_symm i j]
  rfl

/-- `adjMatrix G` is symmetric. -/
theorem isSymm_adjMatrix (G : SimpleGraph.LoopedSignedGraph V) : (adjMatrix G).IsSymm := by
  ext i j
  simp [G.matrixWeight_symm i j]

/-- Nonnegativity of `posAdjMatrix G` entries. -/
theorem posAdjMatrix_nonneg (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    0 ≤ posAdjMatrix G i j := by
  simp only [posAdjMatrix_apply]
  split_ifs <;> norm_num

/-- Nonnegativity of `-negAdjMatrix G` entries. -/
theorem neg_negAdjMatrix_nonneg (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    0 ≤ -negAdjMatrix G i j := by
  simp only [negAdjMatrix_apply]
  split_ifs <;> norm_num

variable [Fintype V]

/-- Positive degree `deg⁺_i = ∑_j A⁺_{ij}` of node `i`. -/
def posDegree (G : SimpleGraph.LoopedSignedGraph V) (i : V) : ℝ :=
  ∑ j : V, posAdjMatrix G i j

/-- Definitional unfolding of `posDegree`. -/
lemma posDegree_def (G : SimpleGraph.LoopedSignedGraph V) (i : V) :
    posDegree G i = ∑ j : V, posAdjMatrix G i j := rfl

/-- Negative degree `deg⁻_i = - ∑_j A⁻_{ij} ≥ 0` of node `i`. -/
def negDegree (G : SimpleGraph.LoopedSignedGraph V) (i : V) : ℝ :=
  -∑ j : V, negAdjMatrix G i j

/-- Definitional unfolding of `negDegree`. -/
lemma negDegree_def (G : SimpleGraph.LoopedSignedGraph V) (i : V) :
    negDegree G i = -∑ j : V, negAdjMatrix G i j := rfl

/-- Net degree `deg⁻_i - deg⁺_i` (negative degree minus positive degree) of node `i`. -/
def netDegree (G : SimpleGraph.LoopedSignedGraph V) (i : V) : ℝ :=
  negDegree G i - posDegree G i

/-- Definitional unfolding of `netDegree`. -/
lemma netDegree_def (G : SimpleGraph.LoopedSignedGraph V) (i : V) :
    netDegree G i = negDegree G i - posDegree G i := rfl

/-- Positive degree is nonnegative. -/
theorem posDegree_nonneg (G : SimpleGraph.LoopedSignedGraph V) (i : V) : 0 ≤ posDegree G i :=
  Finset.sum_nonneg fun j _ ↦ posAdjMatrix_nonneg G i j

/-- Negative degree is nonnegative. -/
theorem negDegree_nonneg (G : SimpleGraph.LoopedSignedGraph V) (i : V) : 0 ≤ negDegree G i := by
  rw [negDegree_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun j _ ↦ neg_negAdjMatrix_nonneg G i j

variable [DecidableEq V]

/-- Positive degree diagonal matrix `D⁺ = diag(deg⁺)`. -/
def posDegreeMatrix (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (posDegree G)

/-- Definitional unfolding of `posDegreeMatrix`. -/
lemma posDegreeMatrix_def (G : SimpleGraph.LoopedSignedGraph V) :
    posDegreeMatrix G = Matrix.diagonal (posDegree G) := rfl

@[simp]
lemma posDegreeMatrix_apply (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    posDegreeMatrix G i j = if i = j then posDegree G i else 0 := by
  simp [posDegreeMatrix_def, Matrix.diagonal_apply]

/-- Negative degree diagonal matrix `D⁻ = diag(deg⁻)`. -/
def negDegreeMatrix (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (negDegree G)

/-- Definitional unfolding of `negDegreeMatrix`. -/
lemma negDegreeMatrix_def (G : SimpleGraph.LoopedSignedGraph V) :
    negDegreeMatrix G = Matrix.diagonal (negDegree G) := rfl

@[simp]
lemma negDegreeMatrix_apply (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    negDegreeMatrix G i j = if i = j then negDegree G i else 0 := by
  simp [negDegreeMatrix_def, Matrix.diagonal_apply]

/-- Positive subgraph Laplacian `L⁺ = D⁺ - A⁺`. -/
def posLaplacian (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  posDegreeMatrix G - posAdjMatrix G

/-- Definitional unfolding of `posLaplacian`. -/
lemma posLaplacian_def (G : SimpleGraph.LoopedSignedGraph V) :
    posLaplacian G = posDegreeMatrix G - posAdjMatrix G := rfl

/-- Opposing Laplacian `L_o = D⁺ - A⁺ + D⁻ - A⁻` (also known as the signed Laplacian). -/
def opposingLaplacian (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  posDegreeMatrix G - posAdjMatrix G + negDegreeMatrix G - negAdjMatrix G

/-- Definitional unfolding of `opposingLaplacian`. -/
lemma opposingLaplacian_def (G : SimpleGraph.LoopedSignedGraph V) :
    opposingLaplacian G =
      posDegreeMatrix G - posAdjMatrix G + negDegreeMatrix G - negAdjMatrix G := rfl

/-- Repelling Laplacian `L_r = D⁺ - A⁺ - D⁻ - A⁻` (also known as the net/physics Laplacian). -/
def repellingLaplacian (G : SimpleGraph.LoopedSignedGraph V) : Matrix V V ℝ :=
  posDegreeMatrix G - posAdjMatrix G - negDegreeMatrix G - negAdjMatrix G

/-- Definitional unfolding of `repellingLaplacian`. -/
lemma repellingLaplacian_def (G : SimpleGraph.LoopedSignedGraph V) :
    repellingLaplacian G =
      posDegreeMatrix G - posAdjMatrix G - negDegreeMatrix G - negAdjMatrix G := rfl

/-- Entrywise formula for `opposingLaplacian G`. -/
theorem opposingLaplacian_apply (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    opposingLaplacian G i j =
      (if i = j then posDegree G i + negDegree G i else 0) - adjMatrix G i j := by
  rw [opposingLaplacian_def, adjMatrix_eq_posAdjMatrix_add_negAdjMatrix]
  simp only [Matrix.sub_apply, Matrix.add_apply, posDegreeMatrix_apply, negDegreeMatrix_apply]
  split_ifs <;> ring

/-- Entrywise formula for `repellingLaplacian G`. -/
theorem repellingLaplacian_apply (G : SimpleGraph.LoopedSignedGraph V) (i j : V) :
    repellingLaplacian G i j =
      (if i = j then posDegree G i - negDegree G i else 0) - adjMatrix G i j := by
  rw [repellingLaplacian_def, adjMatrix_eq_posAdjMatrix_add_negAdjMatrix]
  simp only [Matrix.sub_apply, Matrix.add_apply, posDegreeMatrix_apply, negDegreeMatrix_apply]
  split_ifs <;> ring

/-- Decomposition `L_o = L⁺ + (D⁻ - A⁻)` of the opposing Laplacian (Eq. 3). -/
theorem opposingLaplacian_eq_posLaplacian_add (G : SimpleGraph.LoopedSignedGraph V) :
    opposingLaplacian G = posLaplacian G + (negDegreeMatrix G - negAdjMatrix G) := by
  rw [opposingLaplacian_def, posLaplacian_def]
  abel

/-- Decomposition `L_r = L⁺ - (D⁻ + A⁻)` of the repelling Laplacian (Eq. 4). -/
theorem repellingLaplacian_eq_posLaplacian_sub (G : SimpleGraph.LoopedSignedGraph V) :
    repellingLaplacian G = posLaplacian G - (negDegreeMatrix G + negAdjMatrix G) := by
  rw [repellingLaplacian_def, posLaplacian_def]
  abel

/-- Identity `L_o = L_r + 2 • D⁻` relating the opposing and repelling Laplacians. -/
theorem opposingLaplacian_eq_repellingLaplacian_add_two_mul_negDegreeMatrix
    (G : SimpleGraph.LoopedSignedGraph V) :
    opposingLaplacian G = repellingLaplacian G + (2 : ℝ) • negDegreeMatrix G := by
  ext i j
  simp only [opposingLaplacian_apply, repellingLaplacian_apply, Matrix.add_apply,
    Matrix.smul_apply, negDegreeMatrix_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `opposingLaplacian G` is symmetric. -/
theorem isSymm_opposingLaplacian (G : SimpleGraph.LoopedSignedGraph V) :
    (opposingLaplacian G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, opposingLaplacian_apply]
  rw [(isSymm_adjMatrix G).apply i j]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- `opposingLaplacian G` is Hermitian. -/
theorem isHermitian_opposingLaplacian (G : SimpleGraph.LoopedSignedGraph V) :
    (opposingLaplacian G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_opposingLaplacian G

/-- `repellingLaplacian G` is symmetric. -/
theorem isSymm_repellingLaplacian (G : SimpleGraph.LoopedSignedGraph V) :
    (repellingLaplacian G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, repellingLaplacian_apply]
  rw [(isSymm_adjMatrix G).apply i j]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- `repellingLaplacian G` is Hermitian. -/
theorem isHermitian_repellingLaplacian (G : SimpleGraph.LoopedSignedGraph V) :
    (repellingLaplacian G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_repellingLaplacian G

/-- Every row of `repellingLaplacian G` sums to zero (`L_r *ᵥ 1 = 0`). -/
theorem repellingLaplacian_mulVec_one (G : SimpleGraph.LoopedSignedGraph V) :
    repellingLaplacian G *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply,
    repellingLaplacian_apply, Finset.sum_sub_distrib, adjMatrix_eq_posAdjMatrix_add_negAdjMatrix,
    Matrix.add_apply, Finset.sum_add_distrib, posDegree_def, negDegree_def]
  simp

/-- On a loopless signed graph, the diagonal entry `(L_r)_{ii}` equals `-netDegree G i`. -/
theorem repellingLaplacian_diag_of_isLoopless {G : SimpleGraph.LoopedSignedGraph V}
    (hloop : IsLoopless G) (i : V) :
    repellingLaplacian G i i = -netDegree G i := by
  have hii : G.matrixWeight i i = 0 := hloop i
  simp [repellingLaplacian_apply, netDegree_def, adjMatrix_apply, hii]

end SignedGraphMatrices

section NullEnsemble

variable {V : Type*}

/-- Sign-reshuffling null ensemble `Ω_null(G)` (Section IV; Section IV.B, Eq. (13)):
the set of loopless signed graphs `G'` on the same underlying graph `G.toSimpleGraph` that
preserve the total number of positive edges `(posEdgeSet G').ncard = (posEdgeSet G).ncard`
(hence also the number of negative edges). -/
def signReshuffleEnsemble (G : SimpleGraph.LoopedSignedGraph V) :
    Set (SimpleGraph.LoopedSignedGraph V) :=
  {G' | IsLoopless G' ∧ G'.toSimpleGraph = G.toSimpleGraph ∧
    (posEdgeSet G').ncard = (posEdgeSet G).ncard}

/-- Definitional unfolding of `signReshuffleEnsemble`. -/
lemma signReshuffleEnsemble_def (G : SimpleGraph.LoopedSignedGraph V) :
    signReshuffleEnsemble G =
      {G' | IsLoopless G' ∧ G'.toSimpleGraph = G.toSimpleGraph ∧
        (posEdgeSet G').ncard = (posEdgeSet G).ncard} := rfl

/-- Any loopless signed graph `G` belongs to its own sign-reshuffling null ensemble. -/
theorem mem_signReshuffleEnsemble_self {G : SimpleGraph.LoopedSignedGraph V}
    (hloop : IsLoopless G) : G ∈ signReshuffleEnsemble G :=
  ⟨hloop, rfl, rfl⟩

/-- The sign-reshuffling null ensemble of any loopless signed graph is nonempty. -/
theorem signReshuffleEnsemble_nonempty {G : SimpleGraph.LoopedSignedGraph V}
    (hloop : IsLoopless G) : (signReshuffleEnsemble G).Nonempty :=
  ⟨G, mem_signReshuffleEnsemble_self hloop⟩

end NullEnsemble

/-! ### 2. Spring/Anti-Spring Hamiltonians and Ground State Energy -/

section Hamiltonians

variable {V : Type*} [Fintype V]

/-- Spring/anti-spring signed graph Hamiltonian (Eq. 2) for `k`-dimensional node positions
`x : V → EuclideanSpace ℝ (Fin k)`:
`H(x) = ∑_{i,j} A⁺_{ij} ‖x_i - x_j‖² + ∑_{i,j} A⁻_{ij} ‖x_i - x_j‖²`. -/
noncomputable def springHamiltonian (G : SimpleGraph.LoopedSignedGraph V) {k : ℕ}
    (x : V → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : V, ∑ j : V, posAdjMatrix G i j * ‖x i - x j‖ ^ 2 +
    ∑ i : V, ∑ j : V, negAdjMatrix G i j * ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `springHamiltonian`. -/
lemma springHamiltonian_def (G : SimpleGraph.LoopedSignedGraph V) {k : ℕ}
    (x : V → EuclideanSpace ℝ (Fin k)) :
    springHamiltonian G x =
      ∑ i : V, ∑ j : V, posAdjMatrix G i j * ‖x i - x j‖ ^ 2 +
        ∑ i : V, ∑ j : V, negAdjMatrix G i j * ‖x i - x j‖ ^ 2 := rfl

/-- Ordered-pair-normalized Hamiltonian `H_norm(x) = (1 / 2) * springHamiltonian G x`. -/
noncomputable def normSpringHamiltonian (G : SimpleGraph.LoopedSignedGraph V) {k : ℕ}
    (x : V → EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * springHamiltonian G x

/-- Definitional unfolding of `normSpringHamiltonian`. -/
lemma normSpringHamiltonian_def (G : SimpleGraph.LoopedSignedGraph V) {k : ℕ}
    (x : V → EuclideanSpace ℝ (Fin k)) :
    normSpringHamiltonian G x = (1 / 2 : ℝ) * springHamiltonian G x := rfl

variable [DecidableEq V]

/-- Ground state energy `E⁰(G) = λ_min(L_r(G))` of a nonempty signed graph. -/
noncomputable def groundStateEnergy (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] : ℝ :=
  (isHermitian_repellingLaplacian G).eigenvaluesInc ⟨0, Fintype.card_pos⟩

/-- Definitional unfolding of `groundStateEnergy`. -/
lemma groundStateEnergy_def (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    groundStateEnergy G =
      (isHermitian_repellingLaplacian G).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := rfl

/-- Mean ground state energy `⟨E₀⟩` over the sign-reshuffling null ensemble
`signReshuffleEnsemble G` (Section IV.B, Eq. (13)). -/
noncomputable def nullMeanGroundStateEnergy (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    ℝ :=
  (∑ᶠ G' ∈ signReshuffleEnsemble G, groundStateEnergy G') /
    ((signReshuffleEnsemble G).ncard : ℝ)

/-- Definitional unfolding of `nullMeanGroundStateEnergy`. -/
lemma nullMeanGroundStateEnergy_def (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    nullMeanGroundStateEnergy G =
      (∑ᶠ G' ∈ signReshuffleEnsemble G, groundStateEnergy G') /
        ((signReshuffleEnsemble G).ncard : ℝ) := rfl

/-- Standard deviation `σ` of the ground state energy over the sign-reshuffling null ensemble
`signReshuffleEnsemble G` (Section IV.B, Eq. (13)). -/
noncomputable def nullStdGroundStateEnergy (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    ℝ :=
  Real.sqrt
    ((∑ᶠ G' ∈ signReshuffleEnsemble G,
        (groundStateEnergy G' - nullMeanGroundStateEnergy G) ^ 2) /
      ((signReshuffleEnsemble G).ncard : ℝ))

/-- Definitional unfolding of `nullStdGroundStateEnergy`. -/
lemma nullStdGroundStateEnergy_def (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    nullStdGroundStateEnergy G =
      Real.sqrt
        ((∑ᶠ G' ∈ signReshuffleEnsemble G,
            (groundStateEnergy G' - nullMeanGroundStateEnergy G) ^ 2) /
          ((signReshuffleEnsemble G).ncard : ℝ)) := rfl

/-- Bi-polarization z-score `Z(G) = (E⁰(G) - ⟨E₀⟩) / σ` relative to the sign-reshuffling null
ensemble `signReshuffleEnsemble G` (Eq. (13)). -/
noncomputable def biPolarizationZScore (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] : ℝ :=
  (groundStateEnergy G - nullMeanGroundStateEnergy G) / nullStdGroundStateEnergy G

/-- Definitional unfolding of `biPolarizationZScore`. -/
lemma biPolarizationZScore_def (G : SimpleGraph.LoopedSignedGraph V) [Nonempty V] :
    biPolarizationZScore G =
      (groundStateEnergy G - nullMeanGroundStateEnergy G) / nullStdGroundStateEnergy G := rfl

end Hamiltonians

/-! ### 3. Higher-Dimensional SHEEP Embedding and Generalized Distance Hamiltonian -/

section RankOneDist

variable {V : Type*}

/-- Rank-one squared distance matrix `D(u)_{ij} = (u_i - u_j)²` associated with `u : V → ℝ`. -/
def rankOneDistMatrix (u : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (u i - u j) ^ 2

/-- Definitional unfolding of `rankOneDistMatrix`. -/
lemma rankOneDistMatrix_def (u : V → ℝ) :
    rankOneDistMatrix u = Matrix.of fun i j ↦ (u i - u j) ^ 2 := rfl

@[simp]
lemma rankOneDistMatrix_apply (u : V → ℝ) (i j : V) :
    rankOneDistMatrix u i j = (u i - u j) ^ 2 := rfl

end RankOneDist

section DistHamiltonians

variable {V : Type*} [Fintype V]

/-- Distance-matrix Hamiltonian `H(D) = ∑_{i,j} A⁺_{ij} D_{ij} + ∑_{i,j} A⁻_{ij} D_{ij}`
(Eq. (21)). -/
def distHamiltonian (G : SimpleGraph.LoopedSignedGraph V) (D : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, posAdjMatrix G i j * D i j + ∑ i : V, ∑ j : V, negAdjMatrix G i j * D i j

/-- Definitional unfolding of `distHamiltonian`. -/
lemma distHamiltonian_def (G : SimpleGraph.LoopedSignedGraph V) (D : Matrix V V ℝ) :
    distHamiltonian G D =
      ∑ i : V, ∑ j : V, posAdjMatrix G i j * D i j +
        ∑ i : V, ∑ j : V, negAdjMatrix G i j * D i j := rfl

/-- Ordered-pair-normalized distance Hamiltonian `H_norm(D) = (1 / 2) * distHamiltonian G D`. -/
noncomputable def normDistHamiltonian (G : SimpleGraph.LoopedSignedGraph V)
    (D : Matrix V V ℝ) : ℝ :=
  (1 / 2 : ℝ) * distHamiltonian G D

/-- Definitional unfolding of `normDistHamiltonian`. -/
lemma normDistHamiltonian_def (G : SimpleGraph.LoopedSignedGraph V) (D : Matrix V V ℝ) :
    normDistHamiltonian G D = (1 / 2 : ℝ) * distHamiltonian G D := rfl

/-- Higher-dimensional Frobenius-normalized Hamiltonian `H̃(D) = H(D) / √(∑_{i,j} D_{ij}²)`
(Eq. (25)). -/
noncomputable def generalizedHamiltonian (G : SimpleGraph.LoopedSignedGraph V) (D : Matrix V V ℝ) :
    ℝ :=
  distHamiltonian G D / Real.sqrt (∑ i : V, ∑ j : V, D i j ^ 2)

/-- Definitional unfolding of `generalizedHamiltonian`. -/
lemma generalizedHamiltonian_def (G : SimpleGraph.LoopedSignedGraph V) (D : Matrix V V ℝ) :
    generalizedHamiltonian G D =
      distHamiltonian G D / Real.sqrt (∑ i : V, ∑ j : V, D i j ^ 2) := rfl

/-- Ordered-pair-normalized higher-dimensional Hamiltonian
`H̃_norm(D) = H_norm(D) / √(∑_{i,j} D_{ij}²)`. -/
noncomputable def normGeneralizedHamiltonian (G : SimpleGraph.LoopedSignedGraph V)
    (D : Matrix V V ℝ) : ℝ :=
  normDistHamiltonian G D / Real.sqrt (∑ i : V, ∑ j : V, D i j ^ 2)

/-- Definitional unfolding of `normGeneralizedHamiltonian`. -/
lemma normGeneralizedHamiltonian_def (G : SimpleGraph.LoopedSignedGraph V) (D : Matrix V V ℝ) :
    normGeneralizedHamiltonian G D =
      normDistHamiltonian G D / Real.sqrt (∑ i : V, ∑ j : V, D i j ^ 2) := rfl

end DistHamiltonians

section HigherDimDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ascending orthonormal eigenbasis `w₀, ..., w_{n-1}` of `repellingLaplacian G`, ordered by
nondecreasing eigenvalues `eigenvaluesInc`. -/
noncomputable def ascEigenbasis (G : SimpleGraph.LoopedSignedGraph V) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_repellingLaplacian G)).eigenvectorBasis
    finrank_euclideanSpace).reindex Fin.revPerm

/-- Each basis vector `ascEigenbasis G r` is an eigenvector of `repellingLaplacian G` with
eigenvalue `(isHermitian_repellingLaplacian G).eigenvaluesInc r`. -/
theorem repellingLaplacian_mulVec_ascEigenbasis (G : SimpleGraph.LoopedSignedGraph V)
    (r : Fin (Fintype.card V)) :
    repellingLaplacian G *ᵥ (ascEigenbasis G r).ofLp =
      (isHermitian_repellingLaplacian G).eigenvaluesInc r • (ascEigenbasis G r).ofLp := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_repellingLaplacian G)
  have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace r.rev
  ext i
  have hi := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp i) heig
  simp only [ascEigenbasis, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀] at hi ⊢
  exact hi

/-- The `k`-dimensional SHEEP node embedding `x_i = (w₀(i), ..., w_{k-1}(i)) ∈ ℝ^k` formed from
the first `k` ascending eigenvectors of `repellingLaplacian G`. -/
noncomputable def sheepEmbedding (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) (i : V) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun r : Fin k ↦ (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i

/-- Definitional unfolding of `sheepEmbedding`. -/
lemma sheepEmbedding_def (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ) (hk : k ≤ Fintype.card V)
    (i : V) :
    sheepEmbedding G k hk i =
      WithLp.toLp 2 fun r : Fin k ↦ (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i := rfl

@[simp]
lemma sheepEmbedding_ofLp_apply (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) (i : V) (r : Fin k) :
    (sheepEmbedding G k hk i).ofLp r =
      (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i := rfl

/-- Node extremism measure `‖x_i‖` given by the Euclidean distance from node `i` to the origin
in the `k`-dimensional SHEEP embedding (Section VI.B). -/
noncomputable def nodeExtremism (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) (i : V) : ℝ :=
  ‖sheepEmbedding G k hk i‖

/-- Definitional unfolding of `nodeExtremism`. -/
lemma nodeExtremism_def (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ) (hk : k ≤ Fintype.card V)
    (i : V) :
    nodeExtremism G k hk i = ‖sheepEmbedding G k hk i‖ := rfl

/-- Squared distance matrix `D(k)_{ij} = ‖x_i - x_j‖²` of the `k`-dimensional SHEEP embedding
(Eq. (19)). -/
noncomputable def distMatrix (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ‖sheepEmbedding G k hk i - sheepEmbedding G k hk j‖ ^ 2

/-- Definitional unfolding of `distMatrix`. -/
lemma distMatrix_def (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    distMatrix G k hk =
      Matrix.of fun i j ↦ ‖sheepEmbedding G k hk i - sheepEmbedding G k hk j‖ ^ 2 := rfl

@[simp]
lemma distMatrix_apply (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ) (hk : k ≤ Fintype.card V)
    (i j : V) :
    distMatrix G k hk i j = ‖sheepEmbedding G k hk i - sheepEmbedding G k hk j‖ ^ 2 := rfl

end HigherDimDefinitions

/-! ### 4. Kendall's Tau Correlation and Threshold Signed Graphs -/

section KendallTauDef

variable {V : Type*} [Fintype V]

/-- Kendall's `τ` ordinal rank correlation between two real node attribute vectors `x, y : V → ℝ`,
expressed via `ProbabilityTheory.kendallConcordanceDiff` and normalized by the number of
unordered pairs `n(n - 1) / 2` (Section VI.A). -/
noncomputable def kendallTau (x y : V → ℝ) : ℝ :=
  ProbabilityTheory.kendallConcordanceDiff x y /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Definitional unfolding of `kendallTau`. -/
lemma kendallTau_def (x y : V → ℝ) :
    kendallTau x y =
      ProbabilityTheory.kendallConcordanceDiff x y /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := rfl

end KendallTauDef

section ThresholdDef

variable {V : Type*}

/-- Threshold signed complete graph constructed from continuous node positions `s : V → ℝ` and
threshold `θ : ℝ`: distinct nodes `i ≠ j` receive a positive edge if `|s_i - s_j| < θ` and a
negative edge otherwise (Section VI.A.1). -/
noncomputable def thresholdSignedGraph (s : V → ℝ) (θ : ℝ) : SimpleGraph.LoopedSignedGraph V := by
  classical
  exact SimpleGraph.LoopedSignedGraph.ofSimpleGraph ⊤
    (Sym2.lift ⟨fun i j ↦ if |s i - s j| < θ then (1 : ℤˣ) else (-1 : ℤˣ),
      fun i j ↦ by simp [abs_sub_comm]⟩)
    (fun _ ↦ none)

/-- Definitional unfolding of `thresholdSignedGraph`. -/
lemma thresholdSignedGraph_def (s : V → ℝ) (θ : ℝ) :
    thresholdSignedGraph s θ =
      @SimpleGraph.LoopedSignedGraph.ofSimpleGraph V ⊤
        (Sym2.lift ⟨fun i j ↦ if |s i - s j| < θ then (1 : ℤˣ) else (-1 : ℤˣ),
          fun i j ↦ by simp [abs_sub_comm]⟩)
        (fun _ ↦ none) := by
  classical
  rfl

end ThresholdDef

end Papers.arxiv_2302_07129
