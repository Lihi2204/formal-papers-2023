module

/- Source paper attribution (adapted work):
Title: Dispersion entropy: A Measure of Irregularity for Graph Signals
Authors: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
Source: arXiv:2303.18079 (https://arxiv.org/abs/2303.18079)
Copyright: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors/licensors do not endorse this formalization or its creators. -/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Dispersion Embedding, Random-Walk Normalized Laplacian, and Smoothness

Formalization of the walk-normalized graph signal embedding construction, random-walk normalized
Laplacian, combinatorial Laplacian smoothness, and active-vertex restriction from Fabila-Carrasco,
Tan, and Escudero, *Dispersion entropy: A Measure of Irregularity for Graph Signals*
(`arXiv:2303.18079`).

## Main declarations

- **Walk row sums and diagonal normalization**: `Papers.arxiv_2303_18079.walkRowSum`,
  `Papers.arxiv_2303_18079.walkRowSum_def`, `Papers.arxiv_2303_18079.walkRowSum_zero`,
  `Papers.arxiv_2303_18079.walkRowSum_one`, `Papers.arxiv_2303_18079.walkRowSum_succ`,
  `Papers.arxiv_2303_18079.walkRowSum_reindex`, `Papers.arxiv_2303_18079.walkNormDiag`,
  `Papers.arxiv_2303_18079.walkNormDiag_def`, `Papers.arxiv_2303_18079.walkNormDiag_apply_self`,
  `Papers.arxiv_2303_18079.walkNormDiag_apply_of_ne`,
  `Papers.arxiv_2303_18079.walkNormDiag_mulVec_apply`,
  `Papers.arxiv_2303_18079.walkNormDiag_zero`, `Papers.arxiv_2303_18079.walkNormDiag_reindex`.
- **Graph signal embedding columns, matrix, and rows**: `Papers.arxiv_2303_18079.embeddingCol`,
  `Papers.arxiv_2303_18079.embeddingCol_def`, `Papers.arxiv_2303_18079.embeddingCol_apply`,
  `Papers.arxiv_2303_18079.embeddingCol_zero`,
  `Papers.arxiv_2303_18079.embeddingCol_const_eq_of_rowSum_ne_zero`,
  `Papers.arxiv_2303_18079.embeddingCol_reindex`, `Papers.arxiv_2303_18079.embeddingMatrix`,
  `Papers.arxiv_2303_18079.embeddingMatrix_def`,
  `Papers.arxiv_2303_18079.embeddingMatrix_apply`,
  `Papers.arxiv_2303_18079.embeddingRow`, `Papers.arxiv_2303_18079.embeddingRow_def`,
  `Papers.arxiv_2303_18079.embeddingRow_apply`, `Papers.arxiv_2303_18079.embeddingRow_reindex`.
- **Random-walk normalized Laplacian and `SimpleGraph.normWalkMatrix` bridges**:
  `Papers.arxiv_2303_18079.not_isIsolated_iff_hasNoIsolatedVertices`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_def`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_apply_self`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_apply_of_adj`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_apply_of_ne_not_adj`,
  `Papers.arxiv_2303_18079.walkNormDiag_one_mul_adjMatrix_eq_normWalkMatrix`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_one_sub_normWalkMatrix`,
  `Papers.arxiv_2303_18079.embeddingCol_one_eq_normWalkMatrix_mulVec`,
  `Papers.arxiv_2303_18079.embeddingCol_one_eq_sub_rwNormLapMatrix`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_normLapMatrix_of_isRegularOfDegree`.
- **Combinatorial Laplacian smoothness**: `Papers.arxiv_2303_18079.laplacianSmoothness`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_def`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_nonneg`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_eq_half_sum`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_eq_sum_edgeFinset`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_eq_zero_iff_forall_reachable`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_of_mulVec_eq_smul`.
- **Active vertices and graph/digraph bridges**: `Papers.arxiv_2303_18079.activeVertices`,
  `Papers.arxiv_2303_18079.activeVertices_def`,
  `Papers.arxiv_2303_18079.mem_activeVertices_iff`,
  `Papers.arxiv_2303_18079.activeVertices_reindex`,
  `Papers.arxiv_2303_18079.walkRowSum_simpleGraph_pow_eq_card_walks`,
  `Papers.arxiv_2303_18079.embeddingCol_simpleGraph_eq_sum_card_walks`,
  `Papers.arxiv_2303_18079.one_le_walkRowSum_simpleGraph_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.one_le_walkRowSum_simpleGraph`,
  `Papers.arxiv_2303_18079.activeVertices_simpleGraph_eq_univ_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.activeVertices_simpleGraph_eq_univ`,
  `Papers.arxiv_2303_18079.activeVertices_simpleGraph_eq_univ_of_connected`,
  `Papers.arxiv_2303_18079.toDigraph_adjMatrix`.

## Source correspondence

Corresponds to `Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`):
- Lines 155–185 (notation, step 1 embedding matrix, walk counts, `y_0 = X`, `y_1 = X - L X`):
  `Papers.arxiv_2303_18079.not_isIsolated_iff_hasNoIsolatedVertices`,
  `Papers.arxiv_2303_18079.walkRowSum`, `Papers.arxiv_2303_18079.walkNormDiag`,
  `Papers.arxiv_2303_18079.embeddingCol`, `Papers.arxiv_2303_18079.embeddingCol_zero`,
  `Papers.arxiv_2303_18079.embeddingMatrix`, `Papers.arxiv_2303_18079.embeddingRow`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix`,
  `Papers.arxiv_2303_18079.walkNormDiag_one_mul_adjMatrix_eq_normWalkMatrix`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_one_sub_normWalkMatrix`,
  `Papers.arxiv_2303_18079.embeddingCol_one_eq_normWalkMatrix_mulVec`,
  `Papers.arxiv_2303_18079.embeddingCol_one_eq_sub_rwNormLapMatrix`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix`,
  `Papers.arxiv_2303_18079.rwNormLapMatrix_eq_normLapMatrix_of_isRegularOfDegree`,
  `Papers.arxiv_2303_18079.walkRowSum_simpleGraph_pow_eq_card_walks`,
  `Papers.arxiv_2303_18079.embeddingCol_simpleGraph_eq_sum_card_walks`.
- Lines 248–251 (Laplacian smoothness `X^T Δ X` and eigenvector smoothness):
  `Papers.arxiv_2303_18079.laplacianSmoothness`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_nonneg`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_eq_half_sum`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_eq_sum_edgeFinset`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_eq_zero_iff_forall_reachable`,
  `Papers.arxiv_2303_18079.laplacianSmoothness_of_mulVec_eq_smul`.
- Lines 333–344 and 363–370 (`\label{eq:directedset}`, active vertices `V*` for directed and
  weighted graphs, and `V* = V` for connected non-trivial undirected graphs):
  `Papers.arxiv_2303_18079.activeVertices`, `Papers.arxiv_2303_18079.mem_activeVertices_iff`,
  `Papers.arxiv_2303_18079.activeVertices_reindex`,
  `Papers.arxiv_2303_18079.one_le_walkRowSum_simpleGraph_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.one_le_walkRowSum_simpleGraph`,
  `Papers.arxiv_2303_18079.activeVertices_simpleGraph_eq_univ_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.activeVertices_simpleGraph_eq_univ`,
  `Papers.arxiv_2303_18079.activeVertices_simpleGraph_eq_univ_of_connected`,
  `Papers.arxiv_2303_18079.toDigraph_adjMatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_18079

open Finset Matrix

/-! ### 1. Walk Row Sums and Diagonal Normalization -/

section WalkNormalization

/-- The row sum `∑ j, (W ^ r) i j` of the `r`-th power of a square matrix `W` at vertex `i`. -/
noncomputable def walkRowSum {V : Type*} [Fintype V] (W : Matrix V V ℝ) (r : ℕ) (i : V) : ℝ := by
  classical exact ∑ j : V, (W ^ r) i j

/-- Definitional expansion of `Papers.arxiv_2303_18079.walkRowSum`. -/
theorem walkRowSum_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) (r : ℕ)
    (i : V) : walkRowSum W r i = ∑ j : V, (W ^ r) i j := by
  dsimp only [walkRowSum]
  congr!

/-- At `r = 0`, the walk row sum of any matrix is `1`. -/
@[simp, grind =]
theorem walkRowSum_zero {V : Type*} [Fintype V] (W : Matrix V V ℝ) (i : V) :
    walkRowSum W 0 i = 1 := by
  classical
  rw [walkRowSum_def, pow_zero]
  simp [Matrix.one_apply]

/-- At `r = 1`, the walk row sum of `W` at `i` is `∑ j, W i j`. -/
theorem walkRowSum_one {V : Type*} [Fintype V] (W : Matrix V V ℝ) (i : V) :
    walkRowSum W 1 i = ∑ j : V, W i j := by
  classical
  rw [walkRowSum_def, pow_one]

/-- Inductive step for `walkRowSum` at `r + 1`. -/
theorem walkRowSum_succ {V : Type*} [Fintype V] (W : Matrix V V ℝ) (r : ℕ) (i : V) :
    walkRowSum W (r + 1) i = ∑ k : V, W i k * walkRowSum W r k := by
  classical
  simp only [walkRowSum_def, pow_succ', Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma reindex_pow {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (e : V ≃ U) (W : Matrix V V ℝ) (r : ℕ) :
    (W.reindex e e) ^ r = (W ^ r).reindex e e := by
  have h : (W.reindex e e) ^ r = (Matrix.reindexRingEquiv ℝ e W) ^ r := rfl
  rw [h, ← map_pow (Matrix.reindexRingEquiv ℝ e) W r]
  rfl

/-- Reindexing `W` by `e : V ≃ U` transports `walkRowSum` by `e.symm`. -/
theorem walkRowSum_reindex {V U : Type*} [Fintype V] [Fintype U] (e : V ≃ U)
    (W : Matrix V V ℝ) (r : ℕ) (i : U) :
    walkRowSum (W.reindex e e) r i = walkRowSum W r (e.symm i) := by
  classical
  rw [walkRowSum_def, walkRowSum_def, reindex_pow]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- The diagonal normalization matrix `D` whose `(i, i)`-entry is `(walkRowSum W r i)⁻¹` (and `0`
when `walkRowSum W r i = 0`). -/
noncomputable def walkNormDiag {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (r : ℕ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (walkRowSum W r i)⁻¹

/-- Definitional expansion of `Papers.arxiv_2303_18079.walkNormDiag`. -/
theorem walkNormDiag_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) (r : ℕ) :
    walkNormDiag W r = Matrix.diagonal fun i ↦ (walkRowSum W r i)⁻¹ := by
  rfl

/-- Diagonal entry of `walkNormDiag`. -/
@[simp, grind =]
theorem walkNormDiag_apply_self {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (r : ℕ) (i : V) : walkNormDiag W r i i = (walkRowSum W r i)⁻¹ := by
  simp [walkNormDiag_def]

/-- Off-diagonal entry of `walkNormDiag` is `0`. -/
@[simp, grind =]
theorem walkNormDiag_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (r : ℕ) {i j : V} (h : i ≠ j) : walkNormDiag W r i j = 0 := by
  simp [walkNormDiag_def, h]

/-- Action of `walkNormDiag` on a signal vector. -/
@[simp, grind =]
theorem walkNormDiag_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (r : ℕ) (X : V → ℝ) (i : V) :
    (walkNormDiag W r *ᵥ X) i = (walkRowSum W r i)⁻¹ * X i := by
  rw [walkNormDiag_def, Matrix.mulVec_diagonal]

/-- At `r = 0`, `walkNormDiag W 0` is the identity matrix. -/
@[simp, grind =]
theorem walkNormDiag_zero {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    walkNormDiag W 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Reindexing `W` by `e : V ≃ U` conjugates `walkNormDiag` by `Matrix.reindex e e`. -/
theorem walkNormDiag_reindex {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (e : V ≃ U) (W : Matrix V V ℝ) (r : ℕ) :
    walkNormDiag (W.reindex e e) r = (walkNormDiag W r).reindex e e := by
  ext i j
  rw [Matrix.reindex_apply (M := walkNormDiag W r), Matrix.submatrix_apply]
  by_cases h : i = j
  · subst h
    simp only [walkNormDiag_apply_self, walkRowSum_reindex]
  · have h' : e.symm i ≠ e.symm j := fun heq ↦ h (e.symm.injective heq)
    simp only [walkNormDiag_apply_of_ne _ _ h, walkNormDiag_apply_of_ne _ _ h']

end WalkNormalization

/-! ### 2. Embedding Columns, Embedding Matrix, and Embedding Rows -/

section EmbeddingMatrix

/-- The `k`-th embedding column `y_k = D (W ^ (k * L)) X` for delay time `L` and step `k`. -/
noncomputable def embeddingCol {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (L k : ℕ) : V → ℝ :=
  (walkNormDiag W (k * L) * W ^ (k * L)) *ᵥ X

/-- Definitional expansion of `Papers.arxiv_2303_18079.embeddingCol`. -/
theorem embeddingCol_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (L k : ℕ) :
    embeddingCol W X L k = (walkNormDiag W (k * L) * W ^ (k * L)) *ᵥ X := by
  rfl

/-- Entrywise formula for `embeddingCol` as a normalized weighted average over `k * L`-walks. -/
theorem embeddingCol_apply {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (L k : ℕ) (i : V) :
    embeddingCol W X L k i = (walkRowSum W (k * L) i)⁻¹ * ∑ j : V, (W ^ (k * L)) i j * X j := by
  rw [embeddingCol_def, ← Matrix.mulVec_mulVec, walkNormDiag_mulVec_apply, Matrix.mulVec]
  rfl

/-- The zeroth embedding column recovers the original signal `X`. -/
@[simp, grind =]
theorem embeddingCol_zero {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (L : ℕ) : embeddingCol W X L 0 = X := by
  simp [embeddingCol_def]

/-- On a constant signal, the `k`-th embedding column evaluates to the constant at any vertex
whose `(k * L)`-walk row sum is nonzero. -/
theorem embeddingCol_const_eq_of_rowSum_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {L k : ℕ} {c : ℝ} {i : V} (hi : walkRowSum W (k * L) i ≠ 0) :
    embeddingCol W (Function.const V c) L k i = c := by
  rw [embeddingCol_apply]
  simp only [Function.const_apply, ← Finset.sum_mul, ← walkRowSum_def]
  rw [inv_mul_cancel_left₀ hi]

/-- Reindexing `W` by `e : V ≃ U` transforms `embeddingCol` by precomposing the signal with `e`
and indexing via `e.symm`. -/
theorem embeddingCol_reindex {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (e : V ≃ U) (W : Matrix V V ℝ) (X : U → ℝ) (L k : ℕ) :
    embeddingCol (W.reindex e e) X L k = embeddingCol W (X ∘ e) L k ∘ e.symm := by
  ext i
  rw [embeddingCol_apply, Function.comp_apply, embeddingCol_apply, walkRowSum_reindex, reindex_pow]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp

/-- The `V × Fin m` embedding matrix `Y = [y_0, y_1, ..., y_{m - 1}]` for embedding dimension `m`
and delay time `L`. -/
noncomputable def embeddingMatrix {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (m L : ℕ) : Matrix V (Fin m) ℝ :=
  Matrix.of fun i (k : Fin m) ↦ embeddingCol W X L k.val i

/-- Definitional expansion of `Papers.arxiv_2303_18079.embeddingMatrix`. -/
theorem embeddingMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (m L : ℕ) :
    embeddingMatrix W X m L = Matrix.of fun i (k : Fin m) ↦ embeddingCol W X L k.val i := by
  rfl

/-- Entry `(i, k)` of `embeddingMatrix` equals `(embeddingCol W X L k.val) i`. -/
@[simp, grind =]
theorem embeddingMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (m L : ℕ) (i : V) (k : Fin m) :
    embeddingMatrix W X m L i k = embeddingCol W X L k.val i := by
  rfl

/-- The `i`-th row of the embedding matrix `embeddingMatrix W X m L`. -/
noncomputable def embeddingRow {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (m L : ℕ) (i : V) : Fin m → ℝ :=
  fun k ↦ embeddingMatrix W X m L i k

/-- Definitional expansion of `Papers.arxiv_2303_18079.embeddingRow`. -/
theorem embeddingRow_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (m L : ℕ) (i : V) :
    embeddingRow W X m L i = fun k ↦ embeddingMatrix W X m L i k := by
  rfl

/-- Coordinate `k` of `embeddingRow` at vertex `i`. -/
@[simp, grind =]
theorem embeddingRow_apply {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) (m L : ℕ) (i : V) (k : Fin m) :
    embeddingRow W X m L i k = embeddingCol W X L k.val i := by
  rfl

/-- Reindexing `W` by `e : V ≃ U` maps the embedding row at `i : U` to the embedding row at
`e.symm i` for the pulled-back signal `X ∘ e`. -/
theorem embeddingRow_reindex {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (e : V ≃ U) (W : Matrix V V ℝ) (X : U → ℝ) (m L : ℕ) (i : U) :
    embeddingRow (W.reindex e e) X m L i = embeddingRow W (X ∘ e) m L (e.symm i) := by
  ext k
  simp only [embeddingRow_apply, embeddingCol_reindex, Function.comp_apply]

end EmbeddingMatrix

/-! ### 3. Random-Walk Normalized Laplacian -/

section RWNormLaplacian

/-- Having no isolated vertices in the sense of `SimpleGraph.IsIsolated` is equivalent to
`SimpleGraph.HasNoIsolatedVertices`. -/
theorem not_isIsolated_iff_hasNoIsolatedVertices {V : Type*} (G : SimpleGraph V) :
    (∀ v : V, ¬ G.IsIsolated v) ↔ G.HasNoIsolatedVertices :=
  (forall_congr' fun _ ↦ SimpleGraph.exists_adj_iff_not_isIsolated.symm).trans
    G.hasNoIsolatedVertices_iff.symm

/-- The random-walk normalized Laplacian `I - D⁻¹ A` of a finite simple graph `G`, where `D⁻¹` is
`walkNormDiag (G.adjMatrix ℝ) 1`. -/
noncomputable def rwNormLapMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 - walkNormDiag (G.adjMatrix ℝ) 1 * G.adjMatrix ℝ

/-- Definitional expansion of `Papers.arxiv_2303_18079.rwNormLapMatrix`. -/
theorem rwNormLapMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    rwNormLapMatrix G = 1 - walkNormDiag (G.adjMatrix ℝ) 1 * G.adjMatrix ℝ := by
  rfl

/-- Diagonal entries of `rwNormLapMatrix G` are `1`. -/
@[simp, grind =]
theorem rwNormLapMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : rwNormLapMatrix G u u = 1 := by
  rw [rwNormLapMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq, walkNormDiag_def,
    Matrix.diagonal_mul]
  simp [SimpleGraph.adjMatrix_apply]

/-- Off-diagonal entry of `rwNormLapMatrix G` along an edge `(u, v)` is `-(G.degree u : ℝ)⁻¹`. -/
@[simp, grind =]
theorem rwNormLapMatrix_apply_of_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    rwNormLapMatrix G u v = -(G.degree u : ℝ)⁻¹ := by
  rw [rwNormLapMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne h.ne, walkNormDiag_def,
    Matrix.diagonal_mul, zero_sub]
  congr 1
  rw [walkRowSum_one]
  simp only [SimpleGraph.adjMatrix_apply, h, ↓reduceIte, mul_one,
    ← SimpleGraph.degree_eq_sum_if_adj]

/-- Off-diagonal entry of `rwNormLapMatrix G` between non-adjacent distinct vertices is `0`. -/
@[simp, grind =]
theorem rwNormLapMatrix_apply_of_ne_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    rwNormLapMatrix G u v = 0 := by
  rw [rwNormLapMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne hne, walkNormDiag_def,
    Matrix.diagonal_mul]
  simp [SimpleGraph.adjMatrix_apply, hnadj]

/-- For any finite simple graph `G`, `walkNormDiag (G.adjMatrix ℝ) 1 * G.adjMatrix ℝ` equals
`G.normWalkMatrix` (at isolated vertices `walkNormDiag` has `0⁻¹ = 0`, matching
`G.normWalkMatrix u v = 0`). -/
theorem walkNormDiag_one_mul_adjMatrix_eq_normWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    walkNormDiag (G.adjMatrix ℝ) 1 * G.adjMatrix ℝ = G.normWalkMatrix := by
  ext u v
  rw [walkNormDiag_def, Matrix.diagonal_mul, walkRowSum_one]
  simp only [SimpleGraph.adjMatrix_apply, ← SimpleGraph.degree_eq_sum_if_adj,
    SimpleGraph.normWalkMatrix_apply, mul_ite, mul_one, mul_zero]

/-- The random-walk normalized Laplacian `rwNormLapMatrix G` equals `1 - G.normWalkMatrix`. -/
theorem rwNormLapMatrix_eq_one_sub_normWalkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    rwNormLapMatrix G = 1 - G.normWalkMatrix := by
  rw [rwNormLapMatrix_def, walkNormDiag_one_mul_adjMatrix_eq_normWalkMatrix]

/-- At delay `L = 1`, the second embedding column `y₁ = D A X` equals `G.normWalkMatrix *ᵥ X`
(with `0⁻¹ = 0` at any isolated vertex, matching `G.normWalkMatrix`). -/
theorem embeddingCol_one_eq_normWalkMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) :
    embeddingCol (G.adjMatrix ℝ) X 1 1 = G.normWalkMatrix *ᵥ X := by
  rw [embeddingCol_def, one_mul, pow_one, walkNormDiag_one_mul_adjMatrix_eq_normWalkMatrix]

/-- At delay `L = 1`, the second embedding column `y₁` equals `X - rwNormLapMatrix G *ᵥ X`. -/
theorem embeddingCol_one_eq_sub_rwNormLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) :
    embeddingCol (G.adjMatrix ℝ) X 1 1 = X - rwNormLapMatrix G *ᵥ X := by
  rw [embeddingCol_def, rwNormLapMatrix_def, one_mul, pow_one, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_sub_cancel]

/-- On a graph without isolated vertices, `rwNormLapMatrix G` equals
`(G.degMatrix ℝ)⁻¹ * G.lapMatrix ℝ`. -/
theorem rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix_of_not_isIsolated {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : ∀ v : V, ¬ G.IsIsolated v) :
    rwNormLapMatrix G = (G.degMatrix ℝ)⁻¹ * G.lapMatrix ℝ := by
  have hrow : ∀ u : V, walkRowSum (G.adjMatrix ℝ) 1 u = (G.degree u : ℝ) := fun u ↦ by
    rw [walkRowSum_one]
    simp only [SimpleGraph.adjMatrix_apply, ← SimpleGraph.degree_eq_sum_if_adj]
  have hmul : walkNormDiag (G.adjMatrix ℝ) 1 * G.degMatrix ℝ = 1 := by
    rw [walkNormDiag_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      have hv : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((G.degree_pos u).mpr (h u)).ne'
      simp [hrow u, inv_mul_cancel₀ hv]
    · simp [huv]
  have hinv : (G.degMatrix ℝ)⁻¹ = walkNormDiag (G.adjMatrix ℝ) 1 :=
    Matrix.inv_eq_left_inv hmul
  rw [hinv, SimpleGraph.lapMatrix, Matrix.mul_sub, hmul, rwNormLapMatrix_def]

/-- On a graph satisfying `G.HasNoIsolatedVertices`, `rwNormLapMatrix G` equals
`(G.degMatrix ℝ)⁻¹ * G.lapMatrix ℝ`. -/
theorem rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.HasNoIsolatedVertices) :
    rwNormLapMatrix G = (G.degMatrix ℝ)⁻¹ * G.lapMatrix ℝ :=
  rwNormLapMatrix_eq_invDegMatrix_mul_lapMatrix_of_not_isIsolated
    ((not_isIsolated_iff_hasNoIsolatedVertices G).mpr h)

/-- On a `d`-regular graph with `0 < d`, the random-walk normalized Laplacian coincides with Fan
Chung's symmetric normalized Laplacian `G.normLapMatrix`. -/
theorem rwNormLapMatrix_eq_normLapMatrix_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    rwNormLapMatrix G = G.normLapMatrix := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have hpos : 0 < G.degree u := by rw [hreg.degree_eq u]; exact hd
    rw [rwNormLapMatrix_apply_self, G.normLapMatrix_apply_self_of_degree_pos hpos]
  · by_cases hadj : G.Adj u v
    · rw [rwNormLapMatrix_apply_of_adj G hadj, G.normLapMatrix_apply_of_adj hadj,
        hreg.degree_eq u, hreg.degree_eq v, Real.sqrt_mul_self (Nat.cast_nonneg d)]
    · rw [rwNormLapMatrix_apply_of_ne_not_adj G huv hadj,
        G.normLapMatrix_apply_of_ne_not_adj huv hadj]

end RWNormLaplacian

/-! ### 4. Combinatorial Laplacian Smoothness -/

section Smoothness

/-- The combinatorial Laplacian smoothness `Xᵀ Δ X` of a graph signal `X` on `G`. -/
noncomputable def laplacianSmoothness {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : V → ℝ) : ℝ :=
  dotProduct X (G.lapMatrix ℝ *ᵥ X)

/-- Definitional expansion of `Papers.arxiv_2303_18079.laplacianSmoothness`. -/
theorem laplacianSmoothness_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : V → ℝ) :
    laplacianSmoothness G X = dotProduct X (G.lapMatrix ℝ *ᵥ X) := by
  rfl

/-- Half-sum identity for `laplacianSmoothness`. -/
theorem laplacianSmoothness_eq_half_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) :
    laplacianSmoothness G X =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (X u - X v) ^ 2 else 0 :=
  G.dotProduct_lapMatrix_mulVec_eq_half_sum X

/-- Edge-sum identity for `laplacianSmoothness`. -/
theorem laplacianSmoothness_eq_sum_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) :
    laplacianSmoothness G X =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (X u - X v) ^ 2, fun u v ↦ by ring⟩ e :=
  G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset X

/-- Laplacian smoothness of any graph signal is nonnegative. -/
theorem laplacianSmoothness_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : V → ℝ) : 0 ≤ laplacianSmoothness G X := by
  rw [laplacianSmoothness_eq_half_sum]
  positivity

/-- A graph signal has zero Laplacian smoothness if and only if it is constant on each connected
component of `G`. -/
theorem laplacianSmoothness_eq_zero_iff_forall_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) :
    laplacianSmoothness G X = 0 ↔ ∀ u v : V, G.Reachable u v → X u = X v := by
  rw [laplacianSmoothness_def, ← Matrix.toLinearMap₂'_apply']
  exact G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ X

/-- For an eigenvector `X` of `G.lapMatrix ℝ` with eigenvalue `lam`, `laplacianSmoothness G X`
equals `lam * (X ⬝ᵥ X)`. -/
theorem laplacianSmoothness_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} {lam : ℝ}
    (h : G.lapMatrix ℝ *ᵥ X = lam • X) :
    laplacianSmoothness G X = lam * dotProduct X X := by
  rw [laplacianSmoothness_def, h, dotProduct_smul, smul_eq_mul]

end Smoothness

/-! ### 5. Active Vertices and Graph/Digraph Bridges -/

section ActiveVertices

/-- The finset `V*` of active vertices `i` whose `(k * L)`-walk row sum is nonzero for all
`k : Fin m`. -/
noncomputable def activeVertices {V : Type*} [Fintype V] (W : Matrix V V ℝ) (m L : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ k : Fin m, walkRowSum W (k.val * L) i ≠ 0

/-- Membership characterization for `Papers.arxiv_2303_18079.activeVertices`. -/
@[simp, grind =]
theorem mem_activeVertices_iff {V : Type*} [Fintype V] {W : Matrix V V ℝ} {m L : ℕ} {i : V} :
    i ∈ activeVertices W m L ↔ ∀ k : Fin m, walkRowSum W (k.val * L) i ≠ 0 := by
  classical
  simp [activeVertices]

/-- Definitional expansion of `Papers.arxiv_2303_18079.activeVertices`. -/
theorem activeVertices_def {V : Type*} [Fintype V] (W : Matrix V V ℝ) (m L : ℕ)
    [DecidablePred fun i : V ↦ ∀ k : Fin m, walkRowSum W (k.val * L) i ≠ 0] :
    activeVertices W m L =
      Finset.univ.filter fun i ↦ ∀ k : Fin m, walkRowSum W (k.val * L) i ≠ 0 := by
  ext i
  simp [mem_activeVertices_iff]

/-- Reindexing `W` by `e : V ≃ U` maps `activeVertices W m L` by `e`. -/
theorem activeVertices_reindex {V U : Type*} [Fintype V] [Fintype U] (e : V ≃ U)
    (W : Matrix V V ℝ) (m L : ℕ) :
    activeVertices (W.reindex e e) m L = (activeVertices W m L).map e.toEmbedding := by
  ext j
  simp only [mem_activeVertices_iff, Finset.mem_map, Equiv.coe_toEmbedding, walkRowSum_reindex]
  exact ⟨fun h ↦ ⟨e.symm j, h, e.apply_symm_apply j⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩

/-- In a simple graph, `walkRowSum (G.adjMatrix ℝ) r u` counts the total number of `r`-walks
starting at `u` (at `r = 0`, `walkRowSum_zero` evaluates to `1`). -/
theorem walkRowSum_simpleGraph_pow_eq_card_walks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (u : V) :
    walkRowSum (G.adjMatrix ℝ) r u =
      ∑ v : V, (Fintype.card { p : G.Walk u v | p.length = r } : ℝ) := by
  rw [walkRowSum_def]
  simp only [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]

/-- Entrywise walk-count formula for `embeddingCol` on a finite simple graph `G`:
`(embeddingCol (G.adjMatrix ℝ) X L k) u` averages `X v` weighted by the number of `(k * L)`-walks
from `u` to `v`, normalized by the total number of `(k * L)`-walks starting at `u` (at `k = 0`,
`embeddingCol_zero` gives `y₀ = X`). -/
theorem embeddingCol_simpleGraph_eq_sum_card_walks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) (L k : ℕ) (u : V) :
    embeddingCol (G.adjMatrix ℝ) X L k u =
      (∑ v : V, (Fintype.card { p : G.Walk u v | p.length = k * L } : ℝ))⁻¹ *
        ∑ v : V, (Fintype.card { p : G.Walk u v | p.length = k * L } : ℝ) * X v := by
  rw [embeddingCol_apply, walkRowSum_simpleGraph_pow_eq_card_walks]
  simp only [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]

private lemma walkRowSum_simpleGraph_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (u : V) : 0 ≤ walkRowSum (G.adjMatrix ℝ) r u := by
  induction r generalizing u with
  | zero => rw [walkRowSum_zero]; norm_num
  | succ r ih =>
    rw [walkRowSum_succ]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (ih k)
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num

/-- In a simple graph without isolated vertices, every vertex has `r`-walk row sum at least `1`
for every `r : ℕ`. -/
theorem one_le_walkRowSum_simpleGraph_of_not_isIsolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : ∀ v : V, ¬ G.IsIsolated v) (r : ℕ) (u : V) :
    1 ≤ walkRowSum (G.adjMatrix ℝ) r u := by
  induction r generalizing u with
  | zero => rw [walkRowSum_zero]
  | succ r ih =>
    rw [walkRowSum_succ]
    obtain ⟨w, hw⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (h u)
    have hterm : 1 ≤ G.adjMatrix ℝ u w * walkRowSum (G.adjMatrix ℝ) r w := by
      simpa [SimpleGraph.adjMatrix_apply, hw] using ih w
    refine hterm.trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg ?_
      (walkRowSum_simpleGraph_nonneg G r k)) (Finset.mem_univ w))
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num

/-- In a simple graph satisfying `G.HasNoIsolatedVertices`, every vertex has `r`-walk row sum at
least `1` for every `r : ℕ`. -/
theorem one_le_walkRowSum_simpleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.HasNoIsolatedVertices) (r : ℕ) (u : V) :
    1 ≤ walkRowSum (G.adjMatrix ℝ) r u :=
  one_le_walkRowSum_simpleGraph_of_not_isIsolated
    ((not_isIsolated_iff_hasNoIsolatedVertices G).mpr h) r u

/-- In a simple graph without isolated vertices, every vertex is active for all `m` and `L`. -/
theorem activeVertices_simpleGraph_eq_univ_of_not_isIsolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : ∀ v : V, ¬ G.IsIsolated v) (m L : ℕ) :
    activeVertices (G.adjMatrix ℝ) m L = Finset.univ := by
  ext u
  simp only [mem_activeVertices_iff, Finset.mem_univ, iff_true]
  intro k
  linarith [one_le_walkRowSum_simpleGraph_of_not_isIsolated h (k.val * L) u]

/-- In a simple graph satisfying `G.HasNoIsolatedVertices`, every vertex is active for all `m` and
`L`. -/
theorem activeVertices_simpleGraph_eq_univ {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.HasNoIsolatedVertices) (m L : ℕ) :
    activeVertices (G.adjMatrix ℝ) m L = Finset.univ :=
  activeVertices_simpleGraph_eq_univ_of_not_isIsolated
    ((not_isIsolated_iff_hasNoIsolatedVertices G).mpr h) m L

/-- In a connected simple graph on a nontrivial finite vertex type, every vertex is active for all
`m` and `L`. -/
theorem activeVertices_simpleGraph_eq_univ_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.Connected) (m L : ℕ) :
    activeVertices (G.adjMatrix ℝ) m L = Finset.univ :=
  activeVertices_simpleGraph_eq_univ_of_not_isIsolated (fun v ↦ h.preconnected.not_isIsolated v) m L

/-- The adjacency matrix of the bidirected digraph `G.toDigraph` equals `G.adjMatrix ℝ`. -/
theorem toDigraph_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.adjMatrix ℝ = G.adjMatrix ℝ := by
  classical
  ext u v
  simp [Digraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]

end ActiveVertices

end Papers.arxiv_2303_18079
