module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "A low-rank non-convex norm method for multiview graph clustering", arXiv:2312.11157
   (v1), https://arxiv.org/abs/2312.11157. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacianSpectrum
public import PaperLib.LinearAlgebra.Matrix.StiefelKyFan
public import PaperLib.LinearAlgebra.TensorProduct.TProduct
public import PaperLib.Optimization.BoxProjection.SimplexWaterfill
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.FinCases

/-!
# Multi-View Sample Collections, Similarity Kernels, and Spectral Embedding Tensors

Core definitions and foundational properties for Consensus Graph-Based Multi-View Clustering Using
Low-Rank Non-Convex Norm (`CGMVC-NC`) and Consensus Graph Learning (`CGL`), from Alaeddine Zahir,
Khalide Jbilou, and Ahmed Ratnani, *"A low-rank non-convex norm method for multiview graph
clustering"* (`arXiv:2312.11157v1`):

1. **Multi-view sample collections and pairwise squared Euclidean distances**:
   `MultiviewSamples`, `sampleCol`, `MultiviewSamples.sample`, and `pairSqDist`.
2. **Classical graph similarity kernels**:
   `gaussianSimilarity`, `cosineSimilarity`, `euclideanDistanceMatrix`, and
   `completeBinaryAffinity`.
3. **Adaptive-neighbor row weights and normalized affinity matrices**:
   `adaptiveNeighborRow`, `isUniqueMinOn_adaptiveNeighborRow`, `symmetrizeAffinity`,
   `normalizedAffinity`, and `cglPrintedAffinity`.
4. **Row-normalized spectral embeddings and third-order embedding tensor**:
   `rowNormSq`, `rowNormInvDiag`, `normalizeEmbeddingRows`, and `embeddingTensor`.

## Main declarations

- `MultiviewSamples`, `sampleCol`, `sampleCol_def`, `sampleCol_apply`, `MultiviewSamples.sample`,
  `MultiviewSamples.sample_def`, `MultiviewSamples.sample_apply`, `pairSqDist`, `pairSqDist_def`,
  `pairSqDist_apply`, `pairSqDist_nonneg`, `pairSqDist_self`, `pairSqDist_symm`,
  `pairSqDist_eq_zero_iff`.
- `gaussianSimilarity`, `gaussianSimilarity_def`, `gaussianSimilarity_apply`,
  `isSymm_gaussianSimilarity`, `gaussianSimilarity_nonneg`, `gaussianSimilarity_diag`,
  `gaussianSimilarity_le_one`, `cosineSimilarity`, `cosineSimilarity_def`,
  `cosineSimilarity_apply`, `isSymm_cosineSimilarity`, `abs_cosineSimilarity_le_one`,
  `euclideanDistanceMatrix`, `euclideanDistanceMatrix_def`, `euclideanDistanceMatrix_apply`,
  `isSymm_euclideanDistanceMatrix`, `euclideanDistanceMatrix_nonneg`,
  `euclideanDistanceMatrix_diag`, `completeBinaryAffinity`, `completeBinaryAffinity_def`,
  `completeBinaryAffinity_apply`, `isSymm_completeBinaryAffinity`,
  `completeBinaryAffinity_nonneg`.
- `adaptiveNeighborRow`, `adaptiveNeighborRow_def`, `adaptiveNeighborRow_apply`,
  `adaptiveNeighborRow_nonneg`, `isUniqueMinOn_adaptiveNeighborRow`, `symmetrizeAffinity`,
  `symmetrizeAffinity_def`, `symmetrizeAffinity_apply`, `isSymm_symmetrizeAffinity`,
  `symmetrizeAffinity_nonneg`, `rowSum_symmetrizeAffinity_eq_one`,
  `symmetrizeAffinity_mem_doublyStochastic`, `normalizedAffinity`, `normalizedAffinity_def`,
  `normalizedAffinity_apply`, `isSymm_normalizedAffinity`, `normalizedAffinity_nonneg`,
  `normalizedAffinity_eq_invSqrt_mul`, `normalizedAffinity_eq_diagonal_mul`,
  `normalizedAffinity_eq_self_of_mem_doublyStochastic`, `cglPrintedAffinity`,
  `cglPrintedAffinity_def`, `cglPrintedAffinity_apply`, `cglPrintedAffinity_nonneg`,
  `cglPrintedAffinity_eq_diagonal_mul`, `cglPrintedAffinity_eq_self_of_mem_doublyStochastic`.
- `rowNormSq`, `rowNormSq_def`, `rowNormSq_apply`, `rowNormSq_nonneg`, `rowNormSq_eq_zero_iff`,
  `rowNormInvDiag`, `rowNormInvDiag_def`, `rowNormInvDiag_apply`, `isSymm_rowNormInvDiag`,
  `normalizeEmbeddingRows`, `normalizeEmbeddingRows_def`, `normalizeEmbeddingRows_apply`,
  `rowNormSq_normalizeEmbeddingRows_eq_one`, `rowNormSq_normalizeEmbeddingRows_le_one`,
  `normalizeEmbeddingRows_mul_transpose`, `diag_normalizeEmbeddingRows_mul_transpose`,
  `embeddingTensor`, `embeddingTensor_def`, `embeddingTensor_apply`,
  `lateralSlice_embeddingTensor`, `isSymm_lateralSlice_embeddingTensor`, `embeddingTensor_diag`,
  `embeddingTensor_diag_le_one`.

## Source correspondence

Corresponds to Sections 3, 4.1–4.2, and Eqs. (8), (12)–(13) of
`Main.tex` (`arXiv:2312.11157v1`):

- Section 4.1 (`Data`): `MultiviewSamples`, `sampleCol`, `pairSqDist`.
- Section 4.2 (`Graph construction`): `gaussianSimilarity`, `cosineSimilarity`,
  `euclideanDistanceMatrix`, `completeBinaryAffinity`.
- Section 3 (Eqs. (3) and (5)) and Eq. (8):
  `adaptiveNeighborRow`, `symmetrizeAffinity`, `normalizedAffinity`, `cglPrintedAffinity`.
- Section 4.3 (Eq. (7)) and Section 4.4 (Eqs. (12)–(13)): `rowNormSq`, `rowNormInvDiag`,
  `normalizeEmbeddingRows`, `embeddingTensor`.

## Formalization notes

- In Eq. (5), the source prints $A^{(v)} = D^{(v)^{-0.5}} S^{(v)} D^{(v)^{0.5}}$
  with positive exponent $0.5$ on the right factor rather than the symmetric normalization
  $D^{(v)^{-0.5}} S^{(v)} D^{(v)^{-0.5}}$ required for symmetry of $H^{(v)}$ in Section 4.4.
  Both `normalizedAffinity` ($D^{-1/2} S D^{-1/2}$) and `cglPrintedAffinity` ($D^{-1/2} S D^{1/2}$)
  are formalized here.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2312_11157

/-! ### 1. Multi-View Sample Collections and Pairwise Distances -/

section MultiviewSamplesAndDistances

/-- Multi-view sample family `{X^{(v)}}_{v=1}^V` with `n` samples and `d v` features in view
`v`, where column `i` of `viewMatrix v` stores sample `x_i^{(v)} ∈ ℝ^{d v}`. -/
@[ext]
structure MultiviewSamples (V n : ℕ) (d : Fin V → ℕ) where
  /-- Feature matrix `X^{(v)} ∈ ℝ^{d_v × n}` of view `v`. -/
  viewMatrix : (v : Fin V) → Matrix (Fin (d v)) (Fin n) ℝ

/-- The `i`-th sample column vector `x_i ∈ ℝ^d` of a `d × n` feature matrix `X`. -/
def sampleCol {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) : Fin d → ℝ :=
  fun r ↦ X r i

/-- Definitional equality for `sampleCol`. -/
theorem sampleCol_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    sampleCol X i = fun r ↦ X r i :=
  rfl

/-- Coordinate evaluation of `sampleCol`. -/
@[simp, grind =]
theorem sampleCol_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) (r : Fin d) :
    sampleCol X i r = X r i :=
  rfl

/-- The `i`-th sample vector `x_i^{(v)} ∈ ℝ^{d v}` in view `v` of a `MultiviewSamples`
collection. -/
def MultiviewSamples.sample {V n : ℕ} {d : Fin V → ℕ} (samples : MultiviewSamples V n d)
    (v : Fin V) (i : Fin n) : Fin (d v) → ℝ :=
  sampleCol (samples.viewMatrix v) i

/-- Definitional equality for `MultiviewSamples.sample`. -/
theorem MultiviewSamples.sample_def {V n : ℕ} {d : Fin V → ℕ} (samples : MultiviewSamples V n d)
    (v : Fin V) (i : Fin n) :
    samples.sample v i = sampleCol (samples.viewMatrix v) i :=
  rfl

/-- Coordinate evaluation of `MultiviewSamples.sample`. -/
@[simp, grind =]
theorem MultiviewSamples.sample_apply {V n : ℕ} {d : Fin V → ℕ} (samples : MultiviewSamples V n d)
    (v : Fin V) (i : Fin n) (r : Fin (d v)) :
    samples.sample v i r = samples.viewMatrix v r i :=
  rfl

/-- Squared Euclidean distance `‖x_i - x_j‖_2^2 = ∑ r, (X r i - X r j)^2` between columns `i`
and `j` of a `d × n` feature matrix `X`. -/
def pairSqDist {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ r : Fin d, (X r i - X r j) ^ 2

/-- Definitional equality for `pairSqDist`. -/
theorem pairSqDist_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    pairSqDist X i j = ∑ r : Fin d, (X r i - X r j) ^ 2 :=
  rfl

/-- Coordinate expansion of `pairSqDist`. -/
@[simp, grind =]
theorem pairSqDist_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    pairSqDist X i j = ∑ r : Fin d, (X r i - X r j) ^ 2 :=
  rfl

/-- Nonnegativity of pairwise squared Euclidean distances. -/
theorem pairSqDist_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ pairSqDist X i j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Self-distance vanishes for `pairSqDist`. -/
theorem pairSqDist_self {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    pairSqDist X i i = 0 := by
  simp [pairSqDist_apply]

/-- Symmetry of `pairSqDist` in the sample indices `i` and `j`. -/
theorem pairSqDist_symm {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    pairSqDist X i j = pairSqDist X j i := by
  simp only [pairSqDist_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- `pairSqDist X i j = 0` if and only if sample columns `i` and `j` coincide. -/
theorem pairSqDist_eq_zero_iff {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    pairSqDist X i j = 0 ↔ sampleCol X i = sampleCol X j := by
  rw [pairSqDist_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff, sub_eq_zero]

end MultiviewSamplesAndDistances

/-! ### 2. Classical Graph Construction Similarity Kernels -/

section SimilarityKernels

/-- Gaussian kernel affinity matrix `s_{ij} = exp(-‖x_i - x_j‖_2^2 / (2 * γ))`. -/
noncomputable def gaussianSimilarity {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-pairSqDist X i j / (2 * γ))

/-- Definitional equality for `gaussianSimilarity`. -/
theorem gaussianSimilarity_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (γ : ℝ) :
    gaussianSimilarity X γ = Matrix.of fun i j ↦ Real.exp (-pairSqDist X i j / (2 * γ)) :=
  rfl

/-- Entrywise evaluation of `gaussianSimilarity`. -/
@[simp, grind =]
theorem gaussianSimilarity_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (γ : ℝ)
    (i j : Fin n) :
    gaussianSimilarity X γ i j = Real.exp (-pairSqDist X i j / (2 * γ)) :=
  rfl

/-- Symmetry of `gaussianSimilarity X γ`. -/
theorem isSymm_gaussianSimilarity {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (γ : ℝ) :
    (gaussianSimilarity X γ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaussianSimilarity_apply, pairSqDist_symm]

/-- Entrywise nonnegativity of `gaussianSimilarity X γ`. -/
theorem gaussianSimilarity_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (γ : ℝ) :
    (gaussianSimilarity X γ).IsNonnegWeightMatrix := fun i j ↦ by
  rw [gaussianSimilarity_apply]
  exact (Real.exp_pos _).le

/-- Unit diagonal of `gaussianSimilarity X γ` whenever `γ ≠ 0`. -/
theorem gaussianSimilarity_diag {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (i : Fin n) :
    gaussianSimilarity X γ i i = 1 := by
  rw [gaussianSimilarity_apply, pairSqDist_self, Real.exp_eq_one_iff]
  field_simp
  ring

/-- Unit upper bound `gaussianSimilarity X γ i j ≤ 1` whenever `0 < γ`. -/
theorem gaussianSimilarity_le_one {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {γ : ℝ} (hγ : 0 < γ) (i j : Fin n) :
    gaussianSimilarity X γ i j ≤ 1 := by
  rw [gaussianSimilarity_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (pairSqDist_nonneg X i j)) (by positivity)

/-- Cosine similarity matrix `s_{ij} = (x_iᵀ x_j) / (‖x_i‖_2 ‖x_j‖_2)`, guarded by `0` when
either sample vector has zero norm. -/
noncomputable def cosineSimilarity {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let ni := Real.sqrt (∑ r : Fin d, X r i ^ 2)
    let nj := Real.sqrt (∑ r : Fin d, X r j ^ 2)
    if ni = 0 ∨ nj = 0 then 0 else (∑ r : Fin d, X r i * X r j) / (ni * nj)

/-- Definitional equality for `cosineSimilarity`. -/
theorem cosineSimilarity_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    cosineSimilarity X = Matrix.of fun i j ↦
      let ni := Real.sqrt (∑ r : Fin d, X r i ^ 2)
      let nj := Real.sqrt (∑ r : Fin d, X r j ^ 2)
      if ni = 0 ∨ nj = 0 then 0 else (∑ r : Fin d, X r i * X r j) / (ni * nj) :=
  rfl

/-- Entrywise evaluation of `cosineSimilarity`. -/
@[simp, grind =]
theorem cosineSimilarity_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    cosineSimilarity X i j =
      let ni := Real.sqrt (∑ r : Fin d, X r i ^ 2)
      let nj := Real.sqrt (∑ r : Fin d, X r j ^ 2)
      if ni = 0 ∨ nj = 0 then 0 else (∑ r : Fin d, X r i * X r j) / (ni * nj) :=
  rfl

/-- Symmetry of `cosineSimilarity X`. -/
theorem isSymm_cosineSimilarity {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (cosineSimilarity X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cosineSimilarity_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    · exact mul_comm _ _

/-- Cauchy–Schwarz bound `|cosineSimilarity X i j| ≤ 1`. -/
theorem abs_cosineSimilarity_le_one {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    |cosineSimilarity X i j| ≤ 1 := by
  rw [cosineSimilarity_apply]
  dsimp only
  split_ifs with h
  · norm_num
  · push Not at h
    obtain ⟨hni, hnj⟩ := h
    have hni_pos : 0 < Real.sqrt (∑ r : Fin d, X r i ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hni)
    have hnj_pos : 0 < Real.sqrt (∑ r : Fin d, X r j ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnj)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ X r i) (fun r ↦ X r j)
    have hsq : (∑ r : Fin d, X r i * X r j) ^ 2 ≤
        (Real.sqrt (∑ r : Fin d, X r i ^ 2) * Real.sqrt (∑ r : Fin d, X r j ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hcs
    rw [abs_div, abs_of_pos (mul_pos hni_pos hnj_pos), div_le_one (mul_pos hni_pos hnj_pos)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_pos hni_pos hnj_pos).le)

/-- Pairwise Euclidean distance matrix `s_{ij} = ‖x_i - x_j‖_2`. -/
noncomputable def euclideanDistanceMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (pairSqDist X i j)

/-- Definitional equality for `euclideanDistanceMatrix`. -/
theorem euclideanDistanceMatrix_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    euclideanDistanceMatrix X = Matrix.of fun i j ↦ Real.sqrt (pairSqDist X i j) :=
  rfl

/-- Entrywise evaluation of `euclideanDistanceMatrix`. -/
@[simp, grind =]
theorem euclideanDistanceMatrix_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    euclideanDistanceMatrix X i j = Real.sqrt (pairSqDist X i j) :=
  rfl

/-- Symmetry of `euclideanDistanceMatrix X`. -/
theorem isSymm_euclideanDistanceMatrix {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (euclideanDistanceMatrix X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, euclideanDistanceMatrix_apply, pairSqDist_symm]

/-- Entrywise nonnegativity of `euclideanDistanceMatrix X`. -/
theorem euclideanDistanceMatrix_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (euclideanDistanceMatrix X).IsNonnegWeightMatrix := fun i j ↦ by
  rw [euclideanDistanceMatrix_apply]
  exact Real.sqrt_nonneg _

/-- Zero diagonal of `euclideanDistanceMatrix X`. -/
theorem euclideanDistanceMatrix_diag {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    euclideanDistanceMatrix X i i = 0 := by
  rw [euclideanDistanceMatrix_apply, pairSqDist_self, Real.sqrt_zero]

/-- Complete-graph binary affinity matrix with all entries equal to `1`. -/
def completeBinaryAffinity (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional equality for `completeBinaryAffinity`. -/
theorem completeBinaryAffinity_def (n : ℕ) :
    completeBinaryAffinity n = Matrix.of fun _ _ ↦ 1 :=
  rfl

/-- Entrywise evaluation of `completeBinaryAffinity`. -/
@[simp, grind =]
theorem completeBinaryAffinity_apply (n : ℕ) (i j : Fin n) :
    completeBinaryAffinity n i j = 1 :=
  rfl

/-- Symmetry of `completeBinaryAffinity n`. -/
theorem isSymm_completeBinaryAffinity (n : ℕ) :
    (completeBinaryAffinity n).IsSymm := by
  ext i j
  simp

/-- Entrywise nonnegativity of `completeBinaryAffinity n`. -/
theorem completeBinaryAffinity_nonneg (n : ℕ) :
    (completeBinaryAffinity n).IsNonnegWeightMatrix := fun _ _ ↦ zero_le_one

end SimilarityKernels

/-! ### 3. Adaptive Neighbor Graph and Normalized Affinity Matrices -/

section AdaptiveAndNormalizedAffinity

/-- Closed-form adaptive-neighbor row weights `s_i = (-e / (2 * γ) + η)_+` for distance vector
`e : Fin n → ℝ`, regularization parameter `γ`, and dual multiplier `η`. -/
noncomputable def adaptiveNeighborRow {n : ℕ} (e : Fin n → ℝ) (γ η : ℝ) : Fin n → ℝ :=
  Optimization.BoxProjection.simplexWaterfill e γ η

/-- Definitional equality for `adaptiveNeighborRow`. -/
theorem adaptiveNeighborRow_def {n : ℕ} (e : Fin n → ℝ) (γ η : ℝ) :
    adaptiveNeighborRow e γ η = Optimization.BoxProjection.simplexWaterfill e γ η :=
  rfl

/-- Coordinatewise evaluation of `adaptiveNeighborRow`. -/
@[simp, grind =]
theorem adaptiveNeighborRow_apply {n : ℕ} (e : Fin n → ℝ) (γ η : ℝ) (j : Fin n) :
    adaptiveNeighborRow e γ η j = max (-e j / (2 * γ) + η) 0 :=
  Optimization.BoxProjection.simplexWaterfill_apply e γ η j

/-- Entrywise nonnegativity of `adaptiveNeighborRow`. -/
theorem adaptiveNeighborRow_nonneg {n : ℕ} (e : Fin n → ℝ) (γ η : ℝ) (j : Fin n) :
    0 ≤ adaptiveNeighborRow e γ η j := by
  rw [adaptiveNeighborRow_def]
  exact Optimization.BoxProjection.simplexWaterfill_nonneg e γ η j

/-- Unique global optimality of `adaptiveNeighborRow e γ η` for the quadratic simplex
subproblem `s ↦ ∑ j, (e j * s j + γ * s j ^ 2)` over `ProbabilityTheory.IsProbDist` when `0 < γ`
and the weights sum to `1`. -/
theorem isUniqueMinOn_adaptiveNeighborRow {n : ℕ} (e : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (η : ℝ) (hsum : ∑ j : Fin n, adaptiveNeighborRow e γ η j = 1) :
    ProbabilityTheory.IsProbDist (adaptiveNeighborRow e γ η) ∧
      ∀ s : Fin n → ℝ, ProbabilityTheory.IsProbDist s →
        ∑ j : Fin n,
            (e j * adaptiveNeighborRow e γ η j + γ * adaptiveNeighborRow e γ η j ^ 2) ≤
          ∑ j : Fin n, (e j * s j + γ * s j ^ 2) ∧
        (∑ j : Fin n,
            (e j * adaptiveNeighborRow e γ η j + γ * adaptiveNeighborRow e γ η j ^ 2) =
          ∑ j : Fin n, (e j * s j + γ * s j ^ 2) ↔
          s = adaptiveNeighborRow e γ η) := by
  rw [adaptiveNeighborRow_def] at hsum ⊢
  exact Optimization.BoxProjection.isUniqueMinOn_simplexWaterfill e hγ η hsum

/-- Additive symmetrization `(1 / 2) • (S + Sᵀ)` of a square affinity matrix `S`. -/
noncomputable def symmetrizeAffinity {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (S + Sᵀ)

/-- Definitional equality for `symmetrizeAffinity`. -/
theorem symmetrizeAffinity_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    symmetrizeAffinity S = (1 / 2 : ℝ) • (S + Sᵀ) :=
  rfl

/-- Entrywise evaluation of `symmetrizeAffinity`. -/
@[simp, grind =]
theorem symmetrizeAffinity_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmetrizeAffinity S i j = (1 / 2 : ℝ) * (S i j + S j i) := by
  simp only [symmetrizeAffinity_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]

/-- Symmetry of `symmetrizeAffinity S`. -/
theorem isSymm_symmetrizeAffinity {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (symmetrizeAffinity S).IsSymm := by
  ext i j
  simp [add_comm]

/-- Entrywise nonnegativity of `symmetrizeAffinity S` when `S` is a nonnegative weight matrix. -/
theorem symmetrizeAffinity_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsNonnegWeightMatrix) :
    (symmetrizeAffinity S).IsNonnegWeightMatrix := fun i j ↦ by
  rw [symmetrizeAffinity_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (hS i j) (hS j i))

/-- Every row sum of `symmetrizeAffinity S` equals `1` whenever `S` is doubly stochastic. -/
theorem rowSum_symmetrizeAffinity_eq_one {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ doublyStochastic ℝ (Fin n)) (i : Fin n) :
    ∑ j : Fin n, symmetrizeAffinity S i j = 1 := by
  simp_rw [symmetrizeAffinity_apply]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_row_of_mem_doublyStochastic hS i,
    sum_col_of_mem_doublyStochastic hS i]
  norm_num

/-- Additive symmetrization preserves membership in `doublyStochastic ℝ (Fin n)`. -/
theorem symmetrizeAffinity_mem_doublyStochastic {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ doublyStochastic ℝ (Fin n)) :
    symmetrizeAffinity S ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨symmetrizeAffinity_nonneg fun i j ↦ nonneg_of_mem_doublyStochastic hS,
    rowSum_symmetrizeAffinity_eq_one hS, fun j ↦ ?_⟩
  have hcol : ∑ i : Fin n, symmetrizeAffinity S i j = ∑ i : Fin n, symmetrizeAffinity S j i :=
    Finset.sum_congr rfl fun i _ ↦ (isSymm_symmetrizeAffinity S).apply j i
  rw [hcol]
  exact rowSum_symmetrizeAffinity_eq_one hS j

/-- Symmetric normalized affinity matrix `D⁻¹/² S D⁻¹/²` with `(i, j)`-entry
`S i j / √(S.outWeight i * S.outWeight j)`. -/
noncomputable def normalizedAffinity {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symNormAffinity S

/-- Definitional equality for `normalizedAffinity`. -/
theorem normalizedAffinity_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    normalizedAffinity S = Matrix.symNormAffinity S :=
  rfl

/-- Entrywise evaluation of `normalizedAffinity`. -/
@[simp, grind =]
theorem normalizedAffinity_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    normalizedAffinity S i j = S i j / Real.sqrt (S.outWeight i * S.outWeight j) :=
  Matrix.symNormAffinity_apply S i j

/-- Symmetry of `normalizedAffinity S` when `S` is symmetric. -/
theorem isSymm_normalizedAffinity {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (normalizedAffinity S).IsSymm :=
  Matrix.isSymm_symNormAffinity hS

/-- Entrywise nonnegativity of `normalizedAffinity S` when `S` is a nonnegative weight matrix. -/
theorem normalizedAffinity_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsNonnegWeightMatrix) :
    (normalizedAffinity S).IsNonnegWeightMatrix :=
  Matrix.symNormAffinity_nonneg hS

/-- Entrywise inverse-square-root factorization of `normalizedAffinity S` for a symmetric
nonnegative weight matrix `S`. -/
theorem normalizedAffinity_eq_invSqrt_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) (i j : Fin n) :
    normalizedAffinity S i j =
      (Real.sqrt (S.outWeight i))⁻¹ * S i j * (Real.sqrt (S.outWeight j))⁻¹ :=
  Matrix.symNormAffinity_eq_invSqrt_mul hS_nonneg hS_symm i j

/-- Matrix product factorization `D⁻¹/² * S * D⁻¹/²` of `normalizedAffinity S` for a symmetric
nonnegative weight matrix `S`. -/
theorem normalizedAffinity_eq_diagonal_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    normalizedAffinity S =
      Matrix.diagonal (fun i ↦ (Real.sqrt (S.outWeight i))⁻¹) * S *
        Matrix.diagonal (fun j ↦ (Real.sqrt (S.outWeight j))⁻¹) :=
  Matrix.symNormAffinity_eq_diagonal_mul hS_nonneg hS_symm

/-- For any doubly stochastic matrix `S`, `normalizedAffinity S = S`. -/
theorem normalizedAffinity_eq_self_of_mem_doublyStochastic {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ doublyStochastic ℝ (Fin n)) :
    normalizedAffinity S = S := by
  ext i j
  rw [normalizedAffinity_apply, Matrix.outWeight_def, Matrix.outWeight_def,
    sum_row_of_mem_doublyStochastic hS i, sum_row_of_mem_doublyStochastic hS j,
    mul_one, Real.sqrt_one, div_one]

/-- Degree-rescaled affinity matrix `D⁻¹/² S D¹/²` as printed in CGL/CGMVC-NC with
`(i, j)`-entry `(√(S.outWeight i))⁻¹ * S i j * √(S.outWeight j)`. -/
noncomputable def cglPrintedAffinity {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt (S.outWeight i))⁻¹ * S i j * Real.sqrt (S.outWeight j)

/-- Definitional equality for `cglPrintedAffinity`. -/
theorem cglPrintedAffinity_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    cglPrintedAffinity S =
      Matrix.of fun i j ↦ (Real.sqrt (S.outWeight i))⁻¹ * S i j * Real.sqrt (S.outWeight j) :=
  rfl

/-- Entrywise evaluation of `cglPrintedAffinity`. -/
@[simp, grind =]
theorem cglPrintedAffinity_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    cglPrintedAffinity S i j =
      (Real.sqrt (S.outWeight i))⁻¹ * S i j * Real.sqrt (S.outWeight j) :=
  rfl

/-- Entrywise nonnegativity of `cglPrintedAffinity S` when `S` is a nonnegative weight matrix. -/
theorem cglPrintedAffinity_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsNonnegWeightMatrix) :
    (cglPrintedAffinity S).IsNonnegWeightMatrix := fun i j ↦ by
  rw [cglPrintedAffinity_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hS i j))
    (Real.sqrt_nonneg _)

/-- Matrix product factorization `D⁻¹/² * S * D¹/²` of `cglPrintedAffinity S`. -/
theorem cglPrintedAffinity_eq_diagonal_mul {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    cglPrintedAffinity S =
      Matrix.diagonal (fun i ↦ (Real.sqrt (S.outWeight i))⁻¹) * S *
        Matrix.diagonal (fun j ↦ Real.sqrt (S.outWeight j)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, cglPrintedAffinity_apply]

/-- For any doubly stochastic matrix `S`, `cglPrintedAffinity S = S`. -/
theorem cglPrintedAffinity_eq_self_of_mem_doublyStochastic {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S ∈ doublyStochastic ℝ (Fin n)) :
    cglPrintedAffinity S = S := by
  ext i j
  rw [cglPrintedAffinity_apply, Matrix.outWeight_def, Matrix.outWeight_def,
    sum_row_of_mem_doublyStochastic hS i, sum_row_of_mem_doublyStochastic hS j,
    Real.sqrt_one, inv_one, one_mul, mul_one]

end AdaptiveAndNormalizedAffinity

/-! ### 4. Row-Normalized Spectral Embedding and Embedding Tensor -/

section SpectralEmbeddingTensor

/-- Squared Euclidean norm `‖f_i‖_2^2 = ∑ j, (F i j)^2` of row `i` of `F`. -/
def rowNormSq {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin c, (F i j) ^ 2

/-- Definitional equality for `rowNormSq`. -/
theorem rowNormSq_def {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) :
    rowNormSq F i = ∑ j : Fin c, (F i j) ^ 2 :=
  rfl

/-- Coordinate expansion of `rowNormSq`. -/
@[simp, grind =]
theorem rowNormSq_apply {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) :
    rowNormSq F i = ∑ j : Fin c, (F i j) ^ 2 :=
  rfl

/-- Nonnegativity of `rowNormSq F i`. -/
theorem rowNormSq_nonneg {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) :
    0 ≤ rowNormSq F i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `rowNormSq F i = 0` if and only if every entry of row `i` vanishes. -/
theorem rowNormSq_eq_zero_iff {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) :
    rowNormSq F i = 0 ↔ ∀ j : Fin c, F i j = 0 := by
  rw [rowNormSq_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Diagonal row-scaling matrix `P = diag(‖f_i‖_2⁻¹)` used to row-normalize spectral embeddings. -/
noncomputable def rowNormInvDiag {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (rowNormSq F i))⁻¹

/-- Definitional equality for `rowNormInvDiag`. -/
theorem rowNormInvDiag_def {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) :
    rowNormInvDiag F = Matrix.diagonal fun i ↦ (Real.sqrt (rowNormSq F i))⁻¹ :=
  rfl

/-- Entrywise evaluation of `rowNormInvDiag`. -/
@[simp, grind =]
theorem rowNormInvDiag_apply {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) (i j : Fin n) :
    rowNormInvDiag F i j = if i = j then (Real.sqrt (rowNormSq F i))⁻¹ else 0 :=
  Matrix.diagonal_apply _ i j

/-- Symmetry of the diagonal row-scaling matrix `rowNormInvDiag F`. -/
theorem isSymm_rowNormInvDiag {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) :
    (rowNormInvDiag F).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Row-normalized spectral embedding matrix `F̄ = P * F`. -/
noncomputable def normalizeEmbeddingRows {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) :
    Matrix (Fin n) (Fin c) ℝ :=
  rowNormInvDiag F * F

/-- Definitional equality for `normalizeEmbeddingRows`. -/
theorem normalizeEmbeddingRows_def {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) :
    normalizeEmbeddingRows F = rowNormInvDiag F * F :=
  rfl

/-- Entrywise evaluation of `normalizeEmbeddingRows`. -/
@[simp, grind =]
theorem normalizeEmbeddingRows_apply {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ)
    (i : Fin n) (j : Fin c) :
    normalizeEmbeddingRows F i j = F i j / Real.sqrt (rowNormSq F i) := by
  rw [normalizeEmbeddingRows_def, rowNormInvDiag_def, Matrix.diagonal_mul, div_eq_inv_mul]

/-- Every nonzero row of `F` is normalized to unit squared Euclidean norm in
`normalizeEmbeddingRows F`. -/
theorem rowNormSq_normalizeEmbeddingRows_eq_one {n c : ℕ}
    (F : Matrix (Fin n) (Fin c) ℝ) {i : Fin n} (hi : 0 < rowNormSq F i) :
    rowNormSq (normalizeEmbeddingRows F) i = 1 := by
  rw [rowNormSq_apply]
  simp_rw [normalizeEmbeddingRows_apply, div_pow, ← Finset.sum_div, ← rowNormSq_apply,
    Real.sq_sqrt hi.le, div_self hi.ne']

/-- Every row of `normalizeEmbeddingRows F` has squared Euclidean norm at most `1`,
unconditionally (including zero rows and `c = 0`). -/
theorem rowNormSq_normalizeEmbeddingRows_le_one {n c : ℕ}
    (F : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) :
    rowNormSq (normalizeEmbeddingRows F) i ≤ 1 := by
  rcases eq_or_lt_of_le (rowNormSq_nonneg F i) with hi0 | hipos
  · have hrow0 : ∀ j : Fin c, F i j = 0 := (rowNormSq_eq_zero_iff F i).mp hi0.symm
    rw [rowNormSq_apply]
    simp [normalizeEmbeddingRows_apply, hrow0]
  · exact (rowNormSq_normalizeEmbeddingRows_eq_one F hipos).le

/-- Outer-product factorization `F̄ * F̄ᵀ = P * (F * Fᵀ) * P` for row-normalized embeddings. -/
theorem normalizeEmbeddingRows_mul_transpose {n c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) :
    normalizeEmbeddingRows F * (normalizeEmbeddingRows F)ᵀ =
      rowNormInvDiag F * (F * Fᵀ) * rowNormInvDiag F := by
  rw [normalizeEmbeddingRows_def, Matrix.transpose_mul, (isSymm_rowNormInvDiag F).eq]
  simp only [Matrix.mul_assoc]

/-- Diagonal entries of `F̄ * F̄ᵀ` equal `rowNormSq F̄ i`. -/
theorem diag_normalizeEmbeddingRows_mul_transpose {n c : ℕ}
    (F : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) :
    (normalizeEmbeddingRows F * (normalizeEmbeddingRows F)ᵀ) i i =
      rowNormSq (normalizeEmbeddingRows F) i := by
  rw [Matrix.mul_apply, rowNormSq_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, sq]

/-- Third-order spectral embedding tensor `F ∈ ℝ^{n × V × n}` whose `v`-th lateral slice is
`F̄^{(v)} * F̄^{(v)ᵀ}`. -/
noncomputable def embeddingTensor {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ) :
    Matrix.TProduct.Tensor3 n V n ℝ :=
  fun i v j ↦ (normalizeEmbeddingRows (F v) * (normalizeEmbeddingRows (F v))ᵀ) i j

/-- Definitional equality for `embeddingTensor`. -/
theorem embeddingTensor_def {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ) :
    embeddingTensor F = fun i v j ↦
      (normalizeEmbeddingRows (F v) * (normalizeEmbeddingRows (F v))ᵀ) i j :=
  rfl

/-- Entrywise evaluation of `embeddingTensor`. -/
@[simp, grind =]
theorem embeddingTensor_apply {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (i : Fin n) (v : Fin V) (j : Fin n) :
    embeddingTensor F i v j =
      (normalizeEmbeddingRows (F v) * (normalizeEmbeddingRows (F v))ᵀ) i j :=
  rfl

/-- The `v`-th lateral slice of `embeddingTensor F` equals `F̄^{(v)} * F̄^{(v)ᵀ}`. -/
@[simp, grind =]
theorem lateralSlice_embeddingTensor {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (v : Fin V) :
    Matrix.TProduct.lateralSlice (embeddingTensor F) v =
      normalizeEmbeddingRows (F v) * (normalizeEmbeddingRows (F v))ᵀ := by
  ext i j
  rw [Matrix.TProduct.lateralSlice_apply, embeddingTensor_apply]

/-- Every lateral slice of `embeddingTensor F` is symmetric. -/
theorem isSymm_lateralSlice_embeddingTensor {n V c : ℕ}
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (v : Fin V) :
    (Matrix.TProduct.lateralSlice (embeddingTensor F) v).IsSymm := by
  rw [lateralSlice_embeddingTensor]
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- Diagonal entries `(i, v, i)` of `embeddingTensor F` equal `rowNormSq (F̄ v) i`. -/
theorem embeddingTensor_diag {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (v : Fin V) (i : Fin n) :
    embeddingTensor F i v i = rowNormSq (normalizeEmbeddingRows (F v)) i := by
  rw [embeddingTensor_apply, diag_normalizeEmbeddingRows_mul_transpose]

/-- Every diagonal entry `(i, v, i)` of `embeddingTensor F` is bounded above by `1`. -/
theorem embeddingTensor_diag_le_one {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (v : Fin V) (i : Fin n) :
    embeddingTensor F i v i ≤ 1 := by
  rw [embeddingTensor_diag]
  exact rowNormSq_normalizeEmbeddingRows_le_one (F v) i

end SpectralEmbeddingTensor

end Papers.arxiv_2312_11157

end
