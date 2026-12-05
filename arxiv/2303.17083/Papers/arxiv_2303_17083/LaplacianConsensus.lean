module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tadashi Wadayama and Ayano Nakai-Kasai, "Stochastic
Dynamics of Noisy Average Consensus: Analysis and Optimization",
arXiv:2303.17083 (2023-03-29), https://arxiv.org/abs/2303.17083.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_17083/README.md. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Matrix.Normed

/-!
# Weighted Graph Laplacians, Spectral Expansion, and Noiseless Average Consensus

This module formalizes Section 2.2 ("Average Consensus") of Tadashi Wadayama and Ayano
Nakai-Kasai, *Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization*
(`arXiv:2303.17083v1`), building on `SimpleGraph.edgeWeightedAdjMatrix` and `Matrix.outLaplacian`:

1. **Weighted vertex degrees** (`weightedDegree`):
   $\Delta_i = \sum_{j \in \mathcal{N}_i} \mu_{ij}$, nonnegativity, strict positivity on nontrivial
   connected graphs with positive edge weights, and specialization to combinatorial degree at unit
   weights.
2. **Weighted graph Laplacian** (`weightedLaplacian`): defined as
   `(G.edgeWeightedAdjMatrix μ).outLaplacian`, entry formulas on diagonal, adjacent, and
   non-adjacent vertex pairs, recovery of `SimpleGraph.lapMatrix ℝ` at unit weights, right-kernel
   action on $\mathbf{1}$, diagonal identity, symmetry/Hermiticity, positive semidefiniteness,
   strict positivity on nonzero zero-sum vectors, and kernel dimension `1` on connected positively
   weighted graphs.
3. **Ascending weighted Laplacian spectrum and orthogonal diagonalization**: ascending eigenvalues
   `weightedLapEigenvalues` ($0 = \lambda_1 < \lambda_2 \le \dots \le \lambda_n$),
   coherent orthonormal eigenbasis `weightedLapEigenbasis` with ground state
   $\bm{\xi}_1 = n^{-1/2}\mathbf{1}$, and orthogonal matrix `weightedLapOrthMatrix`
   ($\bm{L} = \bm{U}\mathrm{diag}(\lambda_1,\dots,\lambda_n)\bm{U}^\top$).
4. **Consensus average** (`consensusAvg`, `consensusAvgVec`): scalar mean
   $\gamma = \frac{1}{n}\sum_{i=1}^n c_i$ and constant consensus vector $\gamma\mathbf{1}$,
   linearity, idempotence, zero-sum residual, compatibility with `Matrix.centeringProj`, and
   projection onto $\bm{\xi}_1$.
5. **Matrix exponential and noiseless average consensus ODE**: orthogonal diagonalization of
   $\exp(-t\bm{L})$, preservation of $\mathbf{1}$, spectral expansion of $\exp(-t\bm{L})\bm{c}$,
   differentiation $\frac{d}{dt}(\exp(-t\bm{L})\bm{c}) = -\bm{L}(\exp(-t\bm{L})\bm{c})$, asymptotic
   convergence $\lim_{t \to \infty} \exp(-t\bm{L})\bm{c} = \gamma\mathbf{1}$, and a non-uniformly
   weighted connected witness on `Fin 3`.

## Main declarations

- **Weighted degrees**: `weightedDegree`, `weightedDegree_def`,
  `weightedDegree_apply`, `weightedDegree_nonneg`,
  `weightedDegree_pos`, `weightedDegree_const_one`,
  `outWeight_edgeWeightedAdjMatrix`.
- **Weighted Laplacian**: `weightedLaplacian`, `weightedLaplacian_def`,
  `weightedLaplacian_apply_diag`, `weightedLaplacian_apply_of_adj`,
  `weightedLaplacian_apply_of_not_adj`, `weightedLaplacian_mulVec_apply`,
  `weightedLaplacian_const_one_eq_lapMatrix`,
  `weightedLaplacian_mulVec_one`, `diag_weightedLaplacian`,
  `isSymm_weightedLaplacian`, `isHermitian_weightedLaplacian`,
  `posSemidef_weightedLaplacian`,
  `dotProduct_weightedLaplacian_mulVec_pos_of_sum_eq_zero`,
  `finrank_ker_toLin'_weightedLaplacian_eq_one`.
- **Spectrum, eigenbasis, and orthogonal matrix**: `weightedLapEigenvalues`,
  `weightedLapEigenvalues_def`, `weightedLapEigenvalues_apply`,
  `weightedLapEigenvalues_zero`, `weightedLapEigenvalues_mono`,
  `weightedLapEigenvalues_nonneg`, `weightedLapEigenvalues_pos_of_ne_zero`,
  `exists_weightedLapEigenbasis`, `weightedLapEigenbasis`,
  `weightedLapEigenbasis_zero`, `weightedLaplacian_mulVec_eigenbasis`,
  `weightedLapOrthMatrix`, `weightedLapOrthMatrix_def`,
  `weightedLapOrthMatrix_apply`, `weightedLapOrthMatrix_mul_transpose`,
  `transpose_mul_weightedLapOrthMatrix`, `isUnit_weightedLapOrthMatrix`,
  `inv_weightedLapOrthMatrix`, `weightedLaplacian_eq_orth_mul_diagonal`.
- **Consensus average**: `consensusAvg`, `consensusAvg_def`,
  `consensusAvg_const`, `consensusAvg_zero`, `consensusAvg_add`,
  `consensusAvg_sub`, `consensusAvg_neg`, `consensusAvg_smul`,
  `consensusAvgVec`, `consensusAvgVec_def`,
  `consensusAvgVec_apply`, `consensusAvgVec_zero`,
  `consensusAvgVec_add`, `consensusAvgVec_sub`,
  `consensusAvgVec_neg`, `consensusAvgVec_smul`,
  `consensusAvg_consensusAvgVec`, `consensusAvgVec_consensusAvgVec`,
  `sum_sub_consensusAvgVec`,
  `sub_consensusAvgVec_ofLp_eq_centeringProj_mulVec`,
  `inner_weightedLapEigenbasis_zero_smul`.
- **Matrix exponential and noiseless consensus**: `exp_neg_smul_weightedLaplacian_eq`,
  `exp_neg_smul_weightedLaplacian_mulVec_one`,
  `exp_neg_smul_weightedLaplacian_toEuclideanLin_ones`,
  `exp_neg_smul_weightedLaplacian_mulVec_eq`,
  `exp_neg_smul_weightedLaplacian_toEuclideanLin_eq`,
  `hasDerivAt_exp_neg_smul_weightedLaplacian_mulVec`,
  `tendsto_exp_neg_smul_weightedLaplacian_mulVec`,
  `tendsto_exp_neg_smul_weightedLaplacian_toEuclideanLin`,
  `weightedPath3_consensus_witness`.

## Source correspondence

Corresponds to `arXiv.tex`, `\label{sec:preliminaries}` (Section
2.2):
- `\label{mu_sum}`: `weightedDegree`, `weightedDegree_pos`.
- `\label{average_convergence}`: `consensusAvg`, `consensusAvgVec`,
  `tendsto_exp_neg_smul_weightedLaplacian_mulVec`,
  `tendsto_exp_neg_smul_weightedLaplacian_toEuclideanLin`.
- Weighted Laplacian definition and identities (`\bm{L}\mathbf{1} = \mathbf{0}`,
  `\mathrm{diag}(\bm{L}) = \bm{\Delta}`, `\bm{L} = \bm{L}^\top`, spectrum and diagonalization):
  `weightedLaplacian`, `weightedLaplacian_mulVec_one`,
  `diag_weightedLaplacian`, `isSymm_weightedLaplacian`,
  `posSemidef_weightedLaplacian`, `weightedLapEigenvalues`,
  `weightedLapEigenbasis`, `weightedLapOrthMatrix`,
  `weightedLaplacian_eq_orth_mul_diagonal`.
- `\label{consensus}`, and matrix-exponential spectral
  expansion: `weightedLaplacian_mulVec_apply`,
  `hasDerivAt_exp_neg_smul_weightedLaplacian_mulVec`,
  `exp_neg_smul_weightedLaplacian_eq`,
  `exp_neg_smul_weightedLaplacian_mulVec_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17083

open scoped Matrix InnerProductSpace Topology

open SimpleGraph

/-! ### 1. Weighted Vertex Degrees -/

section WeightedDegree

variable {V : Type*} [Fintype V]

/-- The weighted degree $\Delta_i = \sum_{j \in \mathcal{N}_i} \mu_{ij}$ of vertex `i` in a finite
simple graph `G` with edge weight function `μ : V → V → ℝ`. -/
noncomputable def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i, μ i j

/-- Function-level definitional unfolding of `SimpleGraph.weightedDegree`. -/
theorem weightedDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → V → ℝ) :
    weightedDegree G μ = fun i ↦ ∑ j ∈ G.neighborFinset i, μ i j := rfl

@[grind =]
theorem weightedDegree_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) (i : V) : weightedDegree G μ i = ∑ j ∈ G.neighborFinset i, μ i j := rfl

/-- If edge weights are nonnegative on adjacent pairs, every vertex has nonnegative weighted
degree. -/
theorem weightedDegree_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → V → ℝ}
    (hμ : ∀ u v, G.Adj u v → 0 ≤ μ u v) (i : V) : 0 ≤ weightedDegree G μ i :=
  Finset.sum_nonneg fun j hj ↦ hμ i j ((G.mem_neighborFinset i j).mp hj)

/-- On a nontrivial connected finite simple graph with strictly positive edge weights, every vertex
has strictly positive weighted degree $\Delta_i > 0$. -/
theorem weightedDegree_pos [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {μ : V → V → ℝ} (hμ_pos : ∀ u v, G.Adj u v → 0 < μ u v) (i : V) :
    0 < weightedDegree G μ i := by
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨w⟩ := hG i k
  cases w with
  | nil => exact absurd rfl hki
  | @cons _ j _ hadj _ =>
    exact Finset.sum_pos (fun u hu ↦ hμ_pos i u ((G.mem_neighborFinset i u).mp hu))
      ⟨j, (G.mem_neighborFinset i j).mpr hadj⟩

/-- With unit edge weights `1`, `weightedDegree G` recovers `(G.degree i : ℝ)`. -/
@[simp]
theorem weightedDegree_const_one (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    weightedDegree G (fun _ _ ↦ 1) i = G.degree i := by
  rw [weightedDegree_apply, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
    mul_one]

/-- The matrix out-weight of `G.edgeWeightedAdjMatrix μ` at `i` equals `weightedDegree G μ i`. -/
theorem outWeight_edgeWeightedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) (i : V) :
    (G.edgeWeightedAdjMatrix μ).outWeight i = weightedDegree G μ i := by
  rw [Matrix.outWeight_def, weightedDegree_apply, G.neighborFinset_eq_filter]
  simp only [edgeWeightedAdjMatrix_apply, Finset.sum_filter]

end WeightedDegree

/-! ### 2. Weighted Graph Laplacian -/

section WeightedLaplacianHelpers

private lemma nonneg_edgeWeightedAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : V → V → ℝ} (hμ : ∀ u v, G.Adj u v → 0 ≤ μ u v) (i j : V) :
    0 ≤ G.edgeWeightedAdjMatrix μ i j := by
  rw [edgeWeightedAdjMatrix_apply]; split_ifs with hij
  · exact hμ i j hij
  · exact le_rfl

private lemma isStronglyConnected_edgeWeightedAdjMatrix {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {μ : V → V → ℝ}
    (hμ_pos : ∀ u v, G.Adj u v → 0 < μ u v) :
    (G.edgeWeightedAdjMatrix μ).IsStronglyConnected := by
  rw [Matrix.isStronglyConnected_iff]; intro i j
  obtain ⟨w⟩ := hG i j
  induction w with
  | nil => exact .refl
  | @cons u v _ hadj _ ih =>
    exact Relation.ReflTransGen.head
      (by simp [Matrix.supportDigraph_adj, edgeWeightedAdjMatrix_apply, hadj, hμ_pos u v hadj]) ih

end WeightedLaplacianHelpers

section WeightedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge-weighted graph Laplacian `(G.edgeWeightedAdjMatrix μ).outLaplacian` of a finite simple
graph `G` with edge weight function `μ : V → V → ℝ`. -/
noncomputable def weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) : Matrix V V ℝ :=
  (G.edgeWeightedAdjMatrix μ).outLaplacian

/-- Definitional unfolding of `SimpleGraph.weightedLaplacian`. -/
theorem weightedLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → V → ℝ) :
    weightedLaplacian G μ = (G.edgeWeightedAdjMatrix μ).outLaplacian := rfl

/-- Diagonal entry of `SimpleGraph.weightedLaplacian`: $L_{ii} = \Delta_i$. -/
@[simp]
theorem weightedLaplacian_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) (i : V) : weightedLaplacian G μ i i = weightedDegree G μ i := by
  rw [weightedLaplacian_def, Matrix.outLaplacian_diag, outWeight_edgeWeightedAdjMatrix,
    edgeWeightedAdjMatrix_apply_self, sub_zero]

/-- Off-diagonal entry of `SimpleGraph.weightedLaplacian` on adjacent vertices:
$L_{ij} = -\mu_{ij}$. -/
theorem weightedLaplacian_apply_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) {i j : V} (hij : G.Adj i j) : weightedLaplacian G μ i j = -μ i j := by
  rw [weightedLaplacian_def, Matrix.outLaplacian_apply_of_ne _ hij.ne]
  simp [edgeWeightedAdjMatrix_apply, hij]

/-- Off-diagonal entry of `SimpleGraph.weightedLaplacian` on distinct non-adjacent vertices:
$L_{ij} = 0$. -/
theorem weightedLaplacian_apply_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) {i j : V} (hne : i ≠ j) (hij : ¬ G.Adj i j) :
    weightedLaplacian G μ i j = 0 := by
  rw [weightedLaplacian_def, Matrix.outLaplacian_apply_of_ne _ hne]
  simp [edgeWeightedAdjMatrix_apply, hij]

/-- Coordinatewise action of `weightedLaplacian G μ` on `x : V → ℝ`:
$(L x)_i = \sum_{j \in \mathcal{N}_i} \mu_{ij}(x_i - x_j)$. -/
theorem weightedLaplacian_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) (x : V → ℝ) (i : V) :
    (weightedLaplacian G μ *ᵥ x) i = ∑ j ∈ G.neighborFinset i, μ i j * (x i - x j) := by
  rw [weightedLaplacian_def, Matrix.outLaplacian_mulVec_apply, G.neighborFinset_eq_filter]
  simp only [edgeWeightedAdjMatrix_apply, ite_mul, zero_mul, Finset.sum_filter]

/-- With unit edge weights `1`, `weightedLaplacian G` recovers `G.lapMatrix ℝ`. -/
theorem weightedLaplacian_const_one_eq_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLaplacian G (fun _ _ ↦ 1) = G.lapMatrix ℝ := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, weightedLaplacian_mulVec_apply G,
    G.lapMatrix_mulVec_apply']
  exact Finset.sum_congr rfl fun _ _ ↦ one_mul _

/-- The all-ones vector lies in the right kernel of `weightedLaplacian G μ`:
$\bm{L}\mathbf{1} = \mathbf{0}$. -/
@[simp]
theorem weightedLaplacian_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → V → ℝ) :
    weightedLaplacian G μ *ᵥ (1 : V → ℝ) = 0 :=
  Matrix.outLaplacian_mulVec_const (G.edgeWeightedAdjMatrix μ) 1

/-- The diagonal vector of `weightedLaplacian G μ` equals `weightedDegree G μ`:
$\mathrm{diag}(\bm{L}) = \bm{\Delta}$. -/
@[simp]
theorem diag_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → V → ℝ) :
    Matrix.diag (weightedLaplacian G μ) = weightedDegree G μ :=
  funext (weightedLaplacian_apply_diag G μ)

/-- If `μ` is symmetric (`μ u v = μ v u`), then `weightedLaplacian G μ` is symmetric:
$\bm{L} = \bm{L}^\top$. -/
theorem isSymm_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → V → ℝ}
    (hμ_symm : ∀ u v, μ u v = μ v u) : (weightedLaplacian G μ).IsSymm :=
  (Matrix.isSymm_outLaplacian_iff _).mpr (G.isSymm_edgeWeightedAdjMatrix μ hμ_symm)

/-- If `μ` is symmetric, then `weightedLaplacian G μ` is Hermitian. -/
theorem isHermitian_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → V → ℝ}
    (hμ_symm : ∀ u v, μ u v = μ v u) : (weightedLaplacian G μ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedLaplacian G hμ_symm)

/-- For a symmetric edge weight `μ` that is nonnegative on adjacent pairs, `weightedLaplacian G μ`
is positive semidefinite. -/
theorem posSemidef_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → V → ℝ}
    (hμ_symm : ∀ u v, μ u v = μ v u) (hμ_nonneg : ∀ u v, G.Adj u v → 0 ≤ μ u v) :
    (weightedLaplacian G μ).PosSemidef := by
  have hsymm := G.isSymm_edgeWeightedAdjMatrix μ hμ_symm
  rw [weightedLaplacian_def, ← Matrix.symOutLaplacian_eq_of_isSymm hsymm]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced
    (nonneg_edgeWeightedAdjMatrix G hμ_nonneg) hsymm.isWeightBalanced

/-- On a connected finite simple graph with symmetric, strictly positive edge weights, the
quadratic form of `weightedLaplacian G μ` is strictly positive on every nonzero zero-sum vector. -/
theorem dotProduct_weightedLaplacian_mulVec_pos_of_sum_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {μ : V → V → ℝ}
    (hμ_symm : ∀ u v, μ u v = μ v u) (hμ_pos : ∀ u v, G.Adj u v → 0 < μ u v)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_sum : ∑ i, x i = 0) :
    0 < x ⬝ᵥ weightedLaplacian G μ *ᵥ x :=
  Matrix.dotProduct_outLaplacian_mulVec_pos_of_sum_eq_zero
    (nonneg_edgeWeightedAdjMatrix G fun u v h ↦ (hμ_pos u v h).le)
    (G.isSymm_edgeWeightedAdjMatrix μ hμ_symm).isWeightBalanced
    (isStronglyConnected_edgeWeightedAdjMatrix hG hμ_pos) hx_ne hx_sum

/-- On a connected finite simple graph with strictly positive edge weights, the right kernel of
`weightedLaplacian G μ` has dimension `1`. -/
theorem finrank_ker_toLin'_weightedLaplacian_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {μ : V → V → ℝ} (hμ_pos : ∀ u v, G.Adj u v → 0 < μ u v) :
    Module.finrank ℝ (LinearMap.ker (weightedLaplacian G μ).toLin') = 1 := by
  have : Nonempty V := hG.nonempty
  exact Matrix.finrank_ker_toLin'_outLaplacian_eq_one
    (nonneg_edgeWeightedAdjMatrix G fun u v h ↦ (hμ_pos u v h).le)
    (isStronglyConnected_edgeWeightedAdjMatrix hG hμ_pos)

end WeightedLaplacian

/-! ### 3. Ascending Weighted Laplacian Eigenvalues, Eigenbasis, and Orthogonal Matrix -/

section WeightedLapSpectrum

/-- The ascending real eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ of
`weightedLaplacian G μ` on `Fin n` for a symmetric weight `μ`. -/
noncomputable def weightedLapEigenvalues {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) : Fin n → ℝ :=
  fun i ↦ (isHermitian_weightedLaplacian G hμ_symm).eigenvalues₀
    (i.rev.cast (Fintype.card_fin n).symm)

/-- Definitional unfolding of `SimpleGraph.weightedLapEigenvalues`. -/
theorem weightedLapEigenvalues_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) :
    weightedLapEigenvalues G μ hμ_symm =
      fun i ↦ (isHermitian_weightedLaplacian G hμ_symm).eigenvalues₀
        (i.rev.cast (Fintype.card_fin n).symm) := rfl

@[grind =]
theorem weightedLapEigenvalues_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) (i : Fin n) :
    weightedLapEigenvalues G μ hμ_symm i =
      (isHermitian_weightedLaplacian G hμ_symm).eigenvalues₀
        (i.rev.cast (Fintype.card_fin n).symm) := rfl

/-- The ascending weighted Laplacian eigenvalues `weightedLapEigenvalues G μ hμ_symm` are
monotone. -/
theorem weightedLapEigenvalues_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (μ : Fin n → Fin n → ℝ) (hμ_symm : ∀ i j, μ i j = μ j i) :
    Monotone (weightedLapEigenvalues G μ hμ_symm) := fun i j hij ↦
  (isHermitian_weightedLaplacian G hμ_symm).eigenvalues₀_antitone
    (by simp only [Fin.le_def, Fin.val_cast]; exact Fin.rev_le_rev.mpr hij)

/-- Under nonnegative symmetric edge weights, every weighted Laplacian eigenvalue is nonnegative. -/
theorem weightedLapEigenvalues_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {μ : Fin n → Fin n → ℝ} (hμ_symm : ∀ i j, μ i j = μ j i)
    (hμ_nonneg : ∀ i j, G.Adj i j → 0 ≤ μ i j) (i : Fin n) :
    0 ≤ weightedLapEigenvalues G μ hμ_symm i := by
  let hH := isHermitian_weightedLaplacian G hμ_symm
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
    (i.rev.cast (Fintype.card_fin n).symm)
  have heq : weightedLapEigenvalues G μ hμ_symm i = hH.eigenvalues k := by
    simp [weightedLapEigenvalues_apply, Matrix.IsHermitian.eigenvalues, k]
  rw [heq, hH.eigenvalues_eq]
  simpa only [RCLike.re_to_real, star_trivial] using
    (posSemidef_weightedLaplacian G hμ_symm hμ_nonneg).dotProduct_mulVec_nonneg
      ⇑(hH.eigenvectorBasis k)

/-- For `n > 0` and nonnegative symmetric edge weights, the smallest ascending weighted Laplacian
eigenvalue $\lambda_1$ (`i = 0`) equals `0`. -/
theorem weightedLapEigenvalues_zero {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hμ_symm : ∀ i j, μ i j = μ j i)
    (hμ_nonneg : ∀ i j, G.Adj i j → 0 ≤ μ i j) :
    weightedLapEigenvalues G μ hμ_symm 0 = 0 := by
  let hH := isHermitian_weightedLaplacian G hμ_symm
  have hge := weightedLapEigenvalues_nonneg G hμ_symm hμ_nonneg 0
  have hdet : (weightedLaplacian G μ).det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := (0 : Fin n))
      (weightedLaplacian_mulVec_one G μ) (by simp)
  have hnot_unit : ¬ IsUnit (weightedLaplacian G μ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  obtain ⟨k, hk⟩ : (0 : ℝ) ∈ Set.range hH.eigenvalues := by
    rw [← hH.spectrum_real_eq_range_eigenvalues]; exact spectrum.zero_mem ℝ hnot_unit
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm k
  have hjlt : j.val < n := lt_of_lt_of_eq j.isLt (Fintype.card_fin n)
  have hle : weightedLapEigenvalues G μ hμ_symm 0 ≤ hH.eigenvalues₀ j :=
    hH.eigenvalues₀_antitone (by
      simp only [Fin.le_def, Fin.val_cast, Fin.val_rev, Fin.val_zero]; omega)
  have hj : hH.eigenvalues₀ j = 0 := hk
  linarith

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone_fin {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k : Fin n, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) (k : Fin n) :
    hA.eigenvalues₀ (k.cast (Fintype.card_fin n).symm) = lam k := by
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hTj : T (B j) = lam j • B j := PiLp.ext fun x ↦ congr_fun (hBeig j) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (lam j)) := by
    rw [← hT_std, LinearMap.charpoly_toMatrix, ← Matrix.charpoly_diagonal lam, ← hT_B,
      LinearMap.charpoly_toMatrix]
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  have hget := congrArg (fun l : List ℝ ↦ l[k.val]?)
    (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  have hk_card : k.val < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact k.isLt
  have hget' : hA.eigenvalues₀ (k.cast (Fintype.card_fin n).symm) = lam k := by
    simp only [List.getElem?_ofFn, hk_card, k.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  exact hget'

/-- Existence of an orthonormal eigenbasis of `weightedLaplacian G μ` ordered by
`weightedLapEigenvalues G μ hμ_symm` whose `0`-th basis vector is $n^{-1/2}\mathbf{1}$, together
with strict positivity of all higher eigenvalues $\lambda_2, \dots, \lambda_n$ on a connected
positively weighted graph. -/
theorem exists_weightedLapEigenbasis {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    ∃ B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      B 0 = (1 / Real.sqrt (n : ℝ)) • WithLp.toLp 2 (1 : Fin n → ℝ) ∧
        (∀ i : Fin n,
          weightedLaplacian G μ *ᵥ ⇑(B i) =
            weightedLapEigenvalues G μ hμ_symm i • ⇑(B i)) ∧
        (∀ i : Fin n, i ≠ 0 → 0 < weightedLapEigenvalues G μ hμ_symm i) := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (1 : Fin n → ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ ones)ᗮ
  let L_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin (weightedLaplacian G μ)
  have hL_symm : L_lin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_weightedLaplacian G hμ_symm)
  have hL_ones : L_lin ones = 0 := by
    apply WithLp.ofLp_injective
    exact weightedLaplacian_mulVec_one G μ
  have hW_inv : ∀ v ∈ W, L_lin v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  have hLW_symm : (L_lin.restrict hW_inv).IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) (0 : Fin n); simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace, Fintype.card_fin] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bdesc_vec : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ (Fin n)) else c • ones
  let lam_desc : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones]
  have hBdesc_orth : Orthonormal ℝ Bdesc_vec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bdesc_vec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bdesc_vec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bdesc_vec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left,
        starRingEnd_apply, star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bdesc_vec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  let Bdesc : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hBdesc_orth
      (hBdesc_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBdesc_k : ∀ k : Fin n, Bdesc k = Bdesc_vec k := fun k ↦ by
    dsimp [Bdesc]; rw [OrthonormalBasis.coe_mk]
  have hBdesc_eig : ∀ k : Fin n, weightedLaplacian G μ *ᵥ ⇑(Bdesc k) = lam_desc k • ⇑(Bdesc k) :=
    fun k ↦ by
      rw [hBdesc_k k]
      by_cases hk : k.val < n - 1
      · simp only [Bdesc_vec, lam_desc, hk, ↓reduceDIte]
        exact congrArg WithLp.ofLp (congrArg Subtype.val
          (hLW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
      · simp only [Bdesc_vec, lam_desc, hk, ↓reduceDIte, zero_smul]
        exact congrArg WithLp.ofLp (show L_lin (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlamW_pos : ∀ j : Fin (n - 1), 0 < lamW j := fun j ↦ by
    let u : Fin n → ℝ := ⇑(bW j : EuclideanSpace ℝ (Fin n))
    have heig : weightedLaplacian G μ *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have hu_sum : ∑ x : Fin n, u x = 0 := by
      have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW j).2
      rw [PiLp.inner_apply] at horth; simpa [ones, u] using horth
    have hpos := dotProduct_weightedLaplacian_mulVec_pos_of_sum_eq_zero hG hμ_symm hμ_pos
      (fun h0 ↦ by simp [h0] at hu1) hu_sum
    simpa only [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpos
  have hlam_anti : Antitone lam_desc := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam_desc, hi, hj, ↓reduceDIte]; exact hLW_symm.eigenvalues_antitone hm hij
    · by_cases hi : i.val < n - 1
      · simp only [lam_desc, hi, hj, ↓reduceDIte]; exact (hlamW_pos ⟨i.val, hi⟩).le
      · simp only [lam_desc, hi, hj, ↓reduceDIte, le_rfl]
  have heig_eq : ∀ i : Fin n, weightedLapEigenvalues G μ hμ_symm i = lam_desc i.rev := fun i ↦
    eigenvalues₀_eq_of_orthonormalBasis_antitone_fin
      (isHermitian_weightedLaplacian G hμ_symm) Bdesc lam_desc hlam_anti hBdesc_eig i.rev
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := Bdesc.reindex Fin.revPerm
  refine ⟨B, ?_, ?_, ?_⟩
  · simp only [B, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      hBdesc_k, Bdesc_vec, Fin.val_rev, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, c, ones]
  · intro i
    simp only [B, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    rw [heig_eq i]; exact hBdesc_eig i.rev
  · intro i hi
    have hlt : i.rev.val < n - 1 := by
      have hpos_i : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
      simp only [Fin.val_rev]; omega
    rw [heig_eq i]; simp only [lam_desc, hlt, ↓reduceDIte]; exact hlamW_pos ⟨i.rev.val, hlt⟩

/-- Coherent orthonormal eigenbasis $\bm{\xi}_1, \dots, \bm{\xi}_n$ of `EuclideanSpace ℝ (Fin n)`
for `weightedLaplacian G μ` ordered by `weightedLapEigenvalues G μ hμ_symm`, with first basis
vector $\bm{\xi}_1 = n^{-1/2}\mathbf{1}$. -/
noncomputable def weightedLapEigenbasis {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (exists_weightedLapEigenbasis G μ hG hμ_symm hμ_pos).choose

/-- On a connected graph on `Fin n` with symmetric, strictly positive edge weights, every ascending
weighted Laplacian eigenvalue $\lambda_i$ for $i \ne 0$ is strictly positive. -/
theorem weightedLapEigenvalues_pos_of_ne_zero {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    {i : Fin n} (hi : i ≠ 0) : 0 < weightedLapEigenvalues G μ hμ_symm i :=
  (exists_weightedLapEigenbasis G μ hG hμ_symm hμ_pos).choose_spec.2.2 i hi

/-- The `0`-th eigenvector in `weightedLapEigenbasis G` is the normalized all-ones vector
$\bm{\xi}_1 = n^{-1/2}\mathbf{1}$. -/
theorem weightedLapEigenbasis_zero {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    weightedLapEigenbasis G μ hG hμ_symm hμ_pos 0 =
      (1 / Real.sqrt (n : ℝ)) • WithLp.toLp 2 (1 : Fin n → ℝ) :=
  (exists_weightedLapEigenbasis G μ hG hμ_symm hμ_pos).choose_spec.1

/-- Eigenvector equation $\bm{L}\bm{\xi}_i = \lambda_i \bm{\xi}_i$ for `weightedLapEigenbasis G`. -/
theorem weightedLaplacian_mulVec_eigenbasis {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) (i : Fin n) :
    weightedLaplacian G μ *ᵥ ⇑(weightedLapEigenbasis G μ hG hμ_symm hμ_pos i) =
      weightedLapEigenvalues G μ hμ_symm i • ⇑(weightedLapEigenbasis G μ hG hμ_symm hμ_pos i) :=
  (exists_weightedLapEigenbasis G μ hG hμ_symm hμ_pos).choose_spec.2.1 i

/-- Orthogonal matrix $\bm{U} = (\bm{\xi}_1, \dots, \bm{\xi}_n) \in \mathbb{R}^{n \times n}$ whose
columns are the orthonormal eigenvectors `weightedLapEigenbasis G`. -/
noncomputable def weightedLapOrthMatrix {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ weightedLapEigenbasis G μ hG hμ_symm hμ_pos j i

/-- Definitional unfolding of `SimpleGraph.weightedLapOrthMatrix`. -/
theorem weightedLapOrthMatrix_def {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    weightedLapOrthMatrix G μ hG hμ_symm hμ_pos =
      Matrix.of fun i j ↦ weightedLapEigenbasis G μ hG hμ_symm hμ_pos j i := rfl

@[simp, grind =]
theorem weightedLapOrthMatrix_apply {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → Fin n → ℝ) (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) (i j : Fin n) :
    weightedLapOrthMatrix G μ hG hμ_symm hμ_pos i j =
      weightedLapEigenbasis G μ hG hμ_symm hμ_pos j i := rfl

/-- Left orthogonality $\bm{U}^\top \bm{U} = \bm{I}$ of `weightedLapOrthMatrix G`. -/
@[simp]
theorem transpose_mul_weightedLapOrthMatrix {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ *
      weightedLapOrthMatrix G μ hG hμ_symm hμ_pos = 1 := by
  let ξ := weightedLapEigenbasis G μ hG hμ_symm hμ_pos
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ k : Fin n, ξ i k * ξ j k = ⟪ξ i, ξ j⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [Matrix.transpose_apply, weightedLapOrthMatrix_apply]
  exact hinner.trans (orthonormal_iff_ite.mp ξ.orthonormal i j)

/-- Right orthogonality $\bm{U} \bm{U}^\top = \bm{I}$ of `weightedLapOrthMatrix G`. -/
@[simp]
theorem weightedLapOrthMatrix_mul_transpose {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
      (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_mul_weightedLapOrthMatrix hG hμ_symm hμ_pos)

/-- The orthogonal eigenvector matrix `weightedLapOrthMatrix G` is a unit in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_weightedLapOrthMatrix {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    IsUnit (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos) :=
  ⟨⟨weightedLapOrthMatrix G μ hG hμ_symm hμ_pos,
    (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ,
    weightedLapOrthMatrix_mul_transpose hG hμ_symm hμ_pos,
    transpose_mul_weightedLapOrthMatrix hG hμ_symm hμ_pos⟩, rfl⟩

/-- The matrix inverse of `weightedLapOrthMatrix G` equals its transpose:
$\bm{U}^{-1} = \bm{U}^\top$. -/
theorem inv_weightedLapOrthMatrix {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)⁻¹ =
      (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ :=
  Matrix.inv_eq_right_inv (weightedLapOrthMatrix_mul_transpose hG hμ_symm hμ_pos)

/-- Orthogonal diagonalization of `weightedLaplacian G μ`:
$\bm{L} = \bm{U}\mathrm{diag}(\lambda_1, \dots, \lambda_n)\bm{U}^\top$. -/
theorem weightedLaplacian_eq_orth_mul_diagonal {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) :
    weightedLaplacian G μ =
      weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (weightedLapEigenvalues G μ hμ_symm) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ := by
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hLU : weightedLaplacian G μ * U = U * Matrix.diagonal lam := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hcol :
        (∑ k : Fin n, weightedLaplacian G μ i k * U k j) =
          (weightedLaplacian G μ *ᵥ ⇑(weightedLapEigenbasis G μ hG hμ_symm hμ_pos j)) i := rfl
    rw [hcol, weightedLaplacian_mulVec_eigenbasis hG hμ_symm hμ_pos j]
    simp only [Pi.smul_apply, smul_eq_mul, U, weightedLapOrthMatrix_apply, lam, mul_comm]
  calc
    weightedLaplacian G μ = weightedLaplacian G μ * (U * Uᵀ) := by
      rw [weightedLapOrthMatrix_mul_transpose hG hμ_symm hμ_pos, Matrix.mul_one]
    _ = (weightedLaplacian G μ * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = U * Matrix.diagonal lam * Uᵀ := by rw [hLU]

end WeightedLapSpectrum

/-! ### 4. Consensus Average Scalar and Vector -/

section ConsensusAvg

/-- The consensus average $\gamma = \frac{1}{n}\sum_{i=1}^n c_i$ of `c : EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def consensusAvg {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, c i

/-- Definitional unfolding of `SimpleGraph.consensusAvg`. -/
theorem consensusAvg_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvg c = (n : ℝ)⁻¹ * ∑ i : Fin n, c i := rfl

@[simp]
theorem consensusAvg_zero {n : ℕ} : consensusAvg (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [consensusAvg_def]

/-- Additivity of `SimpleGraph.consensusAvg`. -/
theorem consensusAvg_add {n : ℕ} (c d : EuclideanSpace ℝ (Fin n)) :
    consensusAvg (c + d) = consensusAvg c + consensusAvg d := by
  simp only [consensusAvg_def, PiLp.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `SimpleGraph.consensusAvg`. -/
theorem consensusAvg_sub {n : ℕ} (c d : EuclideanSpace ℝ (Fin n)) :
    consensusAvg (c - d) = consensusAvg c - consensusAvg d := by
  simp only [consensusAvg_def, PiLp.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Negation linearity of `SimpleGraph.consensusAvg`. -/
theorem consensusAvg_neg {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvg (-c) = -consensusAvg c := by
  simp only [consensusAvg_def, PiLp.neg_apply, Finset.sum_neg_distrib, mul_neg]

/-- Scalar-multiplication linearity of `SimpleGraph.consensusAvg`. -/
theorem consensusAvg_smul {n : ℕ} (r : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvg (r • c) = r * consensusAvg c := by
  simp only [consensusAvg_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- For `n > 0`, the consensus average of the constant vector `(a, \dots, a)` equals `a`. -/
@[simp]
theorem consensusAvg_const {n : ℕ} [NeZero n] (a : ℝ) :
    consensusAvg (WithLp.toLp 2 (fun _ : Fin n ↦ a)) = a := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [consensusAvg_def]; simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- The constant consensus vector $\gamma\mathbf{1} \in \mathbb{R}^n$ associated with
`c : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def consensusAvgVec {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  consensusAvg c • WithLp.toLp 2 (1 : Fin n → ℝ)

/-- Definitional unfolding of `SimpleGraph.consensusAvgVec`. -/
theorem consensusAvgVec_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvgVec c = consensusAvg c • WithLp.toLp 2 (1 : Fin n → ℝ) := rfl

@[simp, grind =]
theorem consensusAvgVec_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    consensusAvgVec c i = consensusAvg c := by simp [consensusAvgVec_def]

@[simp]
theorem consensusAvgVec_zero {n : ℕ} : consensusAvgVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [consensusAvgVec_def]

/-- Additivity of `SimpleGraph.consensusAvgVec`. -/
theorem consensusAvgVec_add {n : ℕ} (c d : EuclideanSpace ℝ (Fin n)) :
    consensusAvgVec (c + d) = consensusAvgVec c + consensusAvgVec d := by
  rw [consensusAvgVec_def, consensusAvgVec_def, consensusAvgVec_def, consensusAvg_add, add_smul]

/-- Subtraction linearity of `SimpleGraph.consensusAvgVec`. -/
theorem consensusAvgVec_sub {n : ℕ} (c d : EuclideanSpace ℝ (Fin n)) :
    consensusAvgVec (c - d) = consensusAvgVec c - consensusAvgVec d := by
  rw [consensusAvgVec_def, consensusAvgVec_def, consensusAvgVec_def, consensusAvg_sub, sub_smul]

/-- Negation linearity of `SimpleGraph.consensusAvgVec`. -/
theorem consensusAvgVec_neg {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvgVec (-c) = -consensusAvgVec c := by
  rw [consensusAvgVec_def, consensusAvgVec_def, consensusAvg_neg, neg_smul]

/-- Scalar-multiplication linearity of `SimpleGraph.consensusAvgVec`. -/
theorem consensusAvgVec_smul {n : ℕ} (r : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvgVec (r • c) = r • consensusAvgVec c := by
  rw [consensusAvgVec_def, consensusAvgVec_def, consensusAvg_smul, mul_smul]

/-- For `n > 0`, `consensusAvg` of `consensusAvgVec c` equals `consensusAvg c`. -/
@[simp]
theorem consensusAvg_consensusAvgVec {n : ℕ} [NeZero n] (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvg (consensusAvgVec c) = consensusAvg c := by
  have h1 : WithLp.toLp 2 (1 : Fin n → ℝ) = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl
  rw [consensusAvgVec_def, consensusAvg_smul, h1, consensusAvg_const, mul_one]

/-- For `n > 0`, `consensusAvgVec` is idempotent. -/
@[simp]
theorem consensusAvgVec_consensusAvgVec {n : ℕ} [NeZero n] (c : EuclideanSpace ℝ (Fin n)) :
    consensusAvgVec (consensusAvgVec c) = consensusAvgVec c := by
  rw [consensusAvgVec_def, consensusAvg_consensusAvgVec, ← consensusAvgVec_def]

/-- For `n > 0`, the residual `c - consensusAvgVec c` has coordinate sum `0`. -/
theorem sum_sub_consensusAvgVec {n : ℕ} [NeZero n] (c : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (c - consensusAvgVec c) i = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [PiLp.sub_apply, consensusAvgVec_apply, consensusAvg_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]

/-- Subtracting `consensusAvgVec c` from `c` coincides with applying `Matrix.centeringProj (Fin n)`
to `c.ofLp`: $\bm{c} - \gamma\mathbf{1} = (\bm{I} - \frac{1}{n}\mathbf{1}\mathbf{1}^\top)\bm{c}$.
-/
theorem sub_consensusAvgVec_ofLp_eq_centeringProj_mulVec {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) :
    (c - consensusAvgVec c).ofLp = Matrix.centeringProj (Fin n) *ᵥ c.ofLp := by
  ext i; rw [Matrix.centeringProj_mulVec_apply]; simp [consensusAvgVec_apply, consensusAvg_def]

/-- Projection onto the normalized all-ones eigenvector $\bm{\xi}_1$ equals `consensusAvgVec c`:
$\langle \bm{\xi}_1, \bm{c} \rangle \bm{\xi}_1 = \gamma\mathbf{1}$. -/
theorem inner_weightedLapEigenbasis_zero_smul {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (c : EuclideanSpace ℝ (Fin n)) :
    ⟪weightedLapEigenbasis G μ hG hμ_symm hμ_pos 0, c⟫_ℝ •
      weightedLapEigenbasis G μ hG hμ_symm hμ_pos 0 = consensusAvgVec c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [weightedLapEigenbasis_zero hG hμ_symm hμ_pos, inner_smul_left, smul_smul]
  have hinner : ⟪WithLp.toLp 2 (1 : Fin n → ℝ), c⟫_ℝ = ∑ i : Fin n, c i := by
    rw [PiLp.inner_apply]; simp
  have hsq : (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) = (n : ℝ)⁻¹ := by
    have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp; rw [Real.sq_sqrt hn_pos.le]
  rw [starRingEnd_apply, star_trivial, hinner, consensusAvgVec_def, consensusAvg_def]
  congr 1
  calc
    (1 / Real.sqrt (n : ℝ) * ∑ i : Fin n, c i) * (1 / Real.sqrt (n : ℝ))
        = (1 / Real.sqrt (n : ℝ) * (1 / Real.sqrt (n : ℝ))) * ∑ i : Fin n, c i := by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, c i := by rw [hsq]

end ConsensusAvg

/-! ### 5. Matrix Exponential and Noiseless Average Consensus ODE -/

section MatrixExpAndConsensus

section GeneralVertex

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasDerivAt_exp_smul_matrix_mulVec_pair (A : Matrix V V ℝ) (c : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ c)
      ((NormedSpace.exp (t • A) * A) *ᵥ c) t ∧
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ c)
      ((A * NormedSpace.exp (t • A)) *ᵥ c) t := by
  open scoped Matrix.Norms.Operator in
  have hd1 := hasDerivAt_exp_smul_const A t
  open scoped Matrix.Norms.Operator in
  have hd2 := hasDerivAt_exp_smul_const' A t
  open scoped Matrix.Norms.Operator in
  let ev : Matrix V V ℝ →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.mk
      { toFun := fun M ↦ M *ᵥ c
        map_add' := fun M N ↦ Matrix.add_mulVec M N c
        map_smul' := fun r M ↦ Matrix.smul_mulVec r M c }
  open scoped Matrix.Norms.Operator in
  exact ⟨ev.hasFDerivAt.comp_hasDerivAt t hd1, ev.hasFDerivAt.comp_hasDerivAt t hd2⟩

/-- The matrix exponential $\exp(-t\bm{L})$ preserves the all-ones vector for every `t : ℝ`:
$\exp(-t\bm{L})\mathbf{1} = \mathbf{1}$. -/
theorem exp_neg_smul_weightedLaplacian_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → V → ℝ) (t : ℝ) :
    NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ (1 : V → ℝ) = 1 := by
  let g : ℝ → (V → ℝ) := fun u ↦ NormedSpace.exp (u • (-weightedLaplacian G μ)) *ᵥ (1 : V → ℝ)
  have hd : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have h1 := (hasDerivAt_exp_smul_matrix_mulVec_pair (-weightedLaplacian G μ) 1 u).1
    have hzero :
        (NormedSpace.exp (u • (-weightedLaplacian G μ)) * (-weightedLaplacian G μ)) *ᵥ
          (1 : V → ℝ) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, weightedLaplacian_mulVec_one G μ, neg_zero,
        Matrix.mulVec_zero]
    rwa [hzero] at h1
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t 0
  simpa [g, smul_neg, neg_smul] using hconst

/-- Euclidean-space form of `SimpleGraph.exp_neg_smul_weightedLaplacian_mulVec_one`:
$\exp(-t\bm{L})\mathbf{1} = \mathbf{1}$ in `EuclideanSpace ℝ V`. -/
theorem exp_neg_smul_weightedLaplacian_toEuclideanLin_ones (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : V → V → ℝ) (t : ℝ) :
    Matrix.toEuclideanLin (NormedSpace.exp (-t • weightedLaplacian G μ))
      (WithLp.toLp 2 (1 : V → ℝ)) = WithLp.toLp 2 (1 : V → ℝ) :=
  PiLp.ext fun i ↦ congr_fun (exp_neg_smul_weightedLaplacian_mulVec_one G μ t) i

/-- **Noiseless average consensus ODE**: the trajectory
$\bm{x}(t) = \exp(-t\bm{L})\bm{c}$ satisfies $\frac{d\bm{x}(t)}{dt} = -\bm{L}\bm{x}(t)$ for every
initial vector `c : V → ℝ` and every `t : ℝ`. -/
theorem hasDerivAt_exp_neg_smul_weightedLaplacian_mulVec (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : V → V → ℝ) (c : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • weightedLaplacian G μ) *ᵥ c)
      (-(weightedLaplacian G μ *ᵥ (NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ c))) t := by
  have h := (hasDerivAt_exp_smul_matrix_mulVec_pair (-weightedLaplacian G μ) c t).2
  have hfun : (fun u : ℝ ↦ NormedSpace.exp (u • (-weightedLaplacian G μ)) *ᵥ c) =
      fun u : ℝ ↦ NormedSpace.exp (-u • weightedLaplacian G μ) *ᵥ c := by
    ext u; rw [smul_neg, neg_smul]
  have hval :
      ((-weightedLaplacian G μ) * NormedSpace.exp (t • (-weightedLaplacian G μ))) *ᵥ c =
        -(weightedLaplacian G μ *ᵥ (NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ c)) := by
    rw [smul_neg, ← neg_smul, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  rwa [hfun, hval] at h

end GeneralVertex

section FinSpectralConsensus

private lemma tendsto_finset_sum_zero_pi {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Spectral diagonalization of the matrix exponential $\exp(-t\bm{L})$:
$\exp(-t\bm{L}) = \bm{U}\mathrm{diag}(e^{-t\lambda_1}, \dots, e^{-t\lambda_n})\bm{U}^\top$. -/
theorem exp_neg_smul_weightedLaplacian_eq {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j) (t : ℝ) :
    NormedSpace.exp (-t • weightedLaplacian G μ) =
      weightedLapOrthMatrix G μ hG hμ_symm hμ_pos *
        Matrix.diagonal (fun i ↦ Real.exp (-t * weightedLapEigenvalues G μ hμ_symm i)) *
        (weightedLapOrthMatrix G μ hG hμ_symm hμ_pos)ᵀ := by
  let U := weightedLapOrthMatrix G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hsmul : -t • weightedLaplacian G μ = U * Matrix.diagonal (fun i ↦ -t * lam i) * U⁻¹ := by
    have hdiag : (-t) • Matrix.diagonal lam = Matrix.diagonal (fun i ↦ -t * lam i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [weightedLaplacian_eq_orth_mul_diagonal hG hμ_symm hμ_pos, inv_weightedLapOrthMatrix]
    change (-t) • (U * Matrix.diagonal lam * Uᵀ) = U * Matrix.diagonal (fun i ↦ -t * lam i) * Uᵀ
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  rw [hsmul, Matrix.exp_conj U _ (isUnit_weightedLapOrthMatrix hG hμ_symm hμ_pos),
    inv_weightedLapOrthMatrix, Matrix.exp_diagonal, Pi.exp_def]
  simp_rw [← Real.exp_eq_exp_ℝ]; rfl

/-- Spectral expansion of the noiseless consensus state $\bm{x}(t) = \exp(-t\bm{L})\bm{c}$:
$\bm{x}(t) = \gamma\mathbf{1} + \sum_{i \ne 0} e^{-t\lambda_i}(\bm{\xi}_i^\top \bm{c})\bm{\xi}_i$.
-/
theorem exp_neg_smul_weightedLaplacian_mulVec_eq {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (t : ℝ) (c : Fin n → ℝ) :
    NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ c =
      (consensusAvgVec (WithLp.toLp 2 c)).ofLp +
        ∑ i ∈ Finset.univ.erase 0,
          (Real.exp (-t * weightedLapEigenvalues G μ hμ_symm i) *
            (⇑(weightedLapEigenbasis G μ hG hμ_symm hμ_pos i) ⬝ᵥ c)) •
            ⇑(weightedLapEigenbasis G μ hG hμ_symm hμ_pos i) := by
  let ξ := weightedLapEigenbasis G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hfull :
      NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ c =
        ∑ i : Fin n, (Real.exp (-t * lam i) * (⇑(ξ i) ⬝ᵥ c)) • ⇑(ξ i) := by
    rw [exp_neg_smul_weightedLaplacian_eq hG hμ_symm hμ_pos t, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]; ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
      weightedLapOrthMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hzero_term :
      (Real.exp (-t * lam 0) * (⇑(ξ 0) ⬝ᵥ c)) • ⇑(ξ 0) =
        (consensusAvgVec (WithLp.toLp 2 c)).ofLp := by
    have hlam0 := weightedLapEigenvalues_zero G hμ_symm fun i j h ↦ (hμ_pos i j h).le
    have hdot : ⇑(ξ 0) ⬝ᵥ c = ⟪ξ 0, WithLp.toLp 2 c⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    rw [show lam 0 = 0 from hlam0, mul_zero, Real.exp_zero, one_mul, hdot]
    exact congrArg WithLp.ofLp
      (inner_weightedLapEigenbasis_zero_smul hG hμ_symm hμ_pos (WithLp.toLp 2 c))
  rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)), hzero_term]

/-- Euclidean-space spectral expansion of $\exp(-t\bm{L})\bm{c}$:
$\exp(-t\bm{L})\bm{c} = \gamma\mathbf{1} + \sum_{i \ne 0} e^{-t\lambda_i}
\langle \bm{\xi}_i, \bm{c} \rangle \bm{\xi}_i$. -/
theorem exp_neg_smul_weightedLaplacian_toEuclideanLin_eq {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (t : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (NormedSpace.exp (-t • weightedLaplacian G μ)) c =
      consensusAvgVec c +
        ∑ i ∈ Finset.univ.erase 0,
          (Real.exp (-t * weightedLapEigenvalues G μ hμ_symm i) *
            ⟪weightedLapEigenbasis G μ hG hμ_symm hμ_pos i, c⟫_ℝ) •
            weightedLapEigenbasis G μ hG hμ_symm hμ_pos i := by
  let rhs := consensusAvgVec c + ∑ i ∈ Finset.univ.erase 0,
    (Real.exp (-t * weightedLapEigenvalues G μ hμ_symm i) *
      ⟪weightedLapEigenbasis G μ hG hμ_symm hμ_pos i, c⟫_ℝ) •
      weightedLapEigenbasis G μ hG hμ_symm hμ_pos i
  change Matrix.toEuclideanLin (NormedSpace.exp (-t • weightedLaplacian G μ)) c = rhs
  have h := exp_neg_smul_weightedLaplacian_mulVec_eq hG hμ_symm hμ_pos t c.ofLp
  have hdot : ∀ i : Fin n,
      ⇑(weightedLapEigenbasis G μ hG hμ_symm hμ_pos i) ⬝ᵥ c.ofLp =
        ⟪weightedLapEigenbasis G μ hG hμ_symm hμ_pos i, c⟫_ℝ := fun i ↦ by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  apply WithLp.ofLp_injective
  change NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ c.ofLp = rhs.ofLp
  rw [h]; ext k
  simp only [rhs, WithLp.toLp_ofLp, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hdot]

/-- **Asymptotic convergence of noiseless average consensus** (vector form): on a connected graph
on `Fin n` with symmetric, strictly positive edge weights, $\exp(-t\bm{L})\bm{c} \to
\gamma\mathbf{1}$ as $t \to \infty$ for every initial state `c : Fin n → ℝ`. -/
theorem tendsto_exp_neg_smul_weightedLaplacian_mulVec {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (c : Fin n → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • weightedLaplacian G μ) *ᵥ c)
      Filter.atTop (𝓝 (consensusAvgVec (WithLp.toLp 2 c)).ofLp) := by
  let ξ := weightedLapEigenbasis G μ hG hμ_symm hμ_pos
  let lam := weightedLapEigenvalues G μ hμ_symm
  have hdecay :
      Filter.Tendsto
        (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (Real.exp (-t * lam i) * (⇑(ξ i) ⬝ᵥ c)) • ⇑(ξ i))
        Filter.atTop (𝓝 0) :=
    tendsto_finset_sum_zero_pi (Finset.univ.erase (0 : Fin n)) fun i hi ↦ by
      have hpos : 0 < lam i :=
        weightedLapEigenvalues_pos_of_ne_zero hG hμ_symm hμ_pos (Finset.ne_of_mem_erase hi)
      have hlin : Filter.Tendsto (fun t : ℝ ↦ -t * lam i) Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id)).congr fun t ↦ (neg_mul t _).symm
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * lam i)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa only [zero_mul, zero_smul] using (hexp.mul_const (⇑(ξ i) ⬝ᵥ c)).smul_const ⇑(ξ i)
  have hsum :
      Filter.Tendsto
        (fun t : ℝ ↦
          (consensusAvgVec (WithLp.toLp 2 c)).ofLp +
            ∑ i ∈ Finset.univ.erase (0 : Fin n),
              (Real.exp (-t * lam i) * (⇑(ξ i) ⬝ᵥ c)) • ⇑(ξ i))
        Filter.atTop (𝓝 ((consensusAvgVec (WithLp.toLp 2 c)).ofLp + 0)) :=
    (tendsto_const_nhds (x := (consensusAvgVec (WithLp.toLp 2 c)).ofLp)).add hdecay
  rw [add_zero] at hsum
  exact hsum.congr fun t ↦ (exp_neg_smul_weightedLaplacian_mulVec_eq hG hμ_symm hμ_pos t c).symm

/-- **Asymptotic convergence of noiseless average consensus** (`EuclideanSpace` form):
$\exp(-t\bm{L})\bm{c} \to \gamma\mathbf{1}$ in `EuclideanSpace ℝ (Fin n)` as $t \to \infty$. -/
theorem tendsto_exp_neg_smul_weightedLaplacian_toEuclideanLin {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {μ : Fin n → Fin n → ℝ} (hG : G.Connected)
    (hμ_symm : ∀ i j, μ i j = μ j i) (hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j)
    (c : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun t : ℝ ↦ Matrix.toEuclideanLin (NormedSpace.exp (-t • weightedLaplacian G μ)) c)
      Filter.atTop (𝓝 (consensusAvgVec c)) :=
  ((PiLp.continuous_toLp 2 _).tendsto _).comp
    (tendsto_exp_neg_smul_weightedLaplacian_mulVec hG hμ_symm hμ_pos c.ofLp)

end FinSpectralConsensus

/-! ### 6. Intended-Domain Non-Vacuity Witness on `Fin 3` -/

section Witness

/-- Non-complete, non-uniformly weighted connected witness on `Fin 3`: the 3-vertex path
`0 — 1 — 2` with distinct edge weights `μ 0 1 = 1` and `μ 1 2 = 2` satisfies all hypotheses of the
spectral and average-consensus theorems, has strictly positive algebraic connectivity
`weightedLapEigenvalues G μ _ 1 > 0`, and drives any initial state to `consensusAvgVec`. -/
theorem weightedPath3_consensus_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (μ : Fin 3 → Fin 3 → ℝ)
      (hμ_symm : ∀ i j, μ i j = μ j i),
      G.Connected ∧ (∀ i j, G.Adj i j → 0 < μ i j) ∧ ¬ G.Adj 0 2 ∧
        0 < weightedLapEigenvalues G μ hμ_symm 1 ∧
        ∀ c : EuclideanSpace ℝ (Fin 3),
          Filter.Tendsto
            (fun t : ℝ ↦ Matrix.toEuclideanLin (NormedSpace.exp (-t • weightedLaplacian G μ)) c)
            Filter.atTop (𝓝 (consensusAvgVec c)) := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j ↦ (i.val + 1 = j.val)
  classical
  let μ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 2
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have hn02 : ¬ G.Adj 0 2 := by simp [G]
  have hG : G.Connected := ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable,
      h01.symm.reachable, .refl _, h12.reachable,
      h12.symm.reachable.trans h01.symm.reachable, h12.symm.reachable, .refl _]⟩
  have hμ_symm : ∀ i j, μ i j = μ j i := fun i j ↦ by
    dsimp [μ]; split_ifs with h1 h2 <;> tauto
  have hμ_pos : ∀ i j, G.Adj i j → 0 < μ i j := fun i j _ ↦ by
    dsimp [μ]; split_ifs <;> norm_num
  exact ⟨G, inferInstance, μ, hμ_symm, hG, hμ_pos, hn02,
    weightedLapEigenvalues_pos_of_ne_zero hG hμ_symm hμ_pos (by decide),
    tendsto_exp_neg_smul_weightedLaplacian_toEuclideanLin hG hμ_symm hμ_pos⟩

end Witness

end MatrixExpAndConsensus

end Papers.arxiv_2303_17083
