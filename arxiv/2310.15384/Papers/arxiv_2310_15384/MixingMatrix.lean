module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Angelia Nedić,
"Accelerating Distributed Nash Equilibrium Seeking", arXiv:2310.15384 (v1),
https://arxiv.org/abs/2310.15384. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Analysis.Matrix.Frobenius
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Communication Mixing Matrices, Consensus–Disagreement Decomposition, and Three-Point Projection

This module formalizes the communication-graph mixing-matrix theory, Frobenius-orthogonal consensus
and disagreement matrix decomposition, and three-point Hilbert metric projection inequality for
Tatiana Tatarenko and Angelia Nedić, *Accelerating Distributed Nash Equilibrium Seeking*
(`arXiv:2310.15384v1`):

1. **Undirected communication graphs and symmetric stochastic mixing matrices**:
   `GameTheory.commGraph`, `GameTheory.neighborSet`, and `GameTheory.IsConnectedMixingMatrix`
   model an undirected arc set on `Fin n` together with a symmetric row-stochastic (hence doubly
   stochastic) weight matrix whose positive entries match the arc set, reducing local matrix-row
   updates `(W * X) i` to sums over `GameTheory.neighborSet A i`.
2. **Coordinate averaging and strict contraction on the zero-sum subspace**:
   `GameTheory.onesVec`, `GameTheory.vecAvg`, `GameTheory.centeredMixCLM`, and
   `GameTheory.mixingContraction` formalize the operator norm of centered mixing
   `x ↦ W x - \bar{x} \mathbf{1}`, proving the averaging contraction inequality for all
   row-stochastic matrices and strict contraction `mixingContraction W < 1` for connected symmetric
   mixing matrices with positive diagonal weights, alongside explicit `2 × 2` sharpness and
   benchmark witnesses.
3. **Frobenius consensus–disagreement decomposition and quadratic mixing bounds**:
   `GameTheory.replicateRowMatrix`, `GameTheory.consensusVec`, `GameTheory.consensusMatrix`, and
   `GameTheory.disagreementMatrix` decompose any estimation matrix `X = X_∥ + X_⊥` into orthogonal
   consensus and zero-column-sum disagreement components under `Matrix.Norms.Frobenius`,
   establishing the Lyapunov contraction and three-square identities for `W * X`.
4. **Three-point projected step inequality**:
   `GameTheory.three_point_hilbertProjection_le`, `GameTheory.frobeniusConvex_of_convex`,
   `GameTheory.matrixProjection`, and `GameTheory.three_point_matrixProjection_le` establish the
   three-point variational inequality for projected steps `P_Y(y_t - α • g_t)` onto nonempty closed
   convex sets of matrices.

## Main declarations

- `GameTheory.commGraph`, `GameTheory.neighborSet`, `GameTheory.IsConnectedMixingMatrix`,
  `GameTheory.eq_zero_of_notMem_neighborSet`, `GameTheory.mul_apply_eq_sum_neighborSet`,
  `GameTheory.mul_row_eq_sum_neighborSet`: undirected communication graph, arc-set neighborhood,
  and symmetric doubly stochastic mixing matrices.
- `GameTheory.onesVec`, `GameTheory.vecAvg`, `GameTheory.centeredMixCLM`,
  `GameTheory.mixingContraction`, `GameTheory.norm_toEuclideanCLM_sub_vecAvg_le`,
  `GameTheory.mixingContraction_lt_one`: coordinate average, centered mixing operator norm,
  averaging bound, and strict contraction under positive self-loop weights.
- `GameTheory.replicateRowMatrix`, `GameTheory.consensusVec`, `GameTheory.consensusMatrix`,
  `GameTheory.disagreementMatrix`, `GameTheory.inner_consensusMatrix_disagreementMatrix`,
  `GameTheory.norm_sub_replicateRowMatrix_sq`, `GameTheory.norm_mul_disagreementMatrix_sq_le`,
  `GameTheory.norm_mul_sub_replicateRowMatrix_sq_le`,
  `GameTheory.norm_mul_sub_replicateRowMatrix_sq_le_of_le`,
  `GameTheory.norm_sub_sq_sub_norm_sub_sq_add_le`, `GameTheory.norm_mul_sub_self_sq_le`:
  Frobenius consensus–disagreement decomposition and matrix contraction estimates.
- `GameTheory.frobeniusConvex_of_convex`, `GameTheory.matrixProjection`,
  `GameTheory.three_point_hilbertProjection_le`, `GameTheory.three_point_matrixProjection_le`:
  Frobenius metric projection and three-point inequality on real inner product spaces and matrix
  spaces.
- `GameTheory.bipartiteSwapArcs`, `GameTheory.bipartiteSwapMatrix`,
  `GameTheory.isConnectedMixingMatrix_bipartiteSwapMatrix`,
  `GameTheory.mixingContraction_bipartiteSwapMatrix_eq_one`,
  `GameTheory.lazyTwoMatrix`, `GameTheory.isConnectedMixingMatrix_lazyTwoMatrix`,
  `GameTheory.mixingContraction_lazyTwoMatrix_eq`: explicit `2 × 2` counterexample without
  self-loops and positive witness with self-loops.

## Source correspondence

Anchored to `root.tex` (`arXiv:2310.15384v1`):

- `\label{assum:connected}` (lines 255–259, 309–314, 389): `GameTheory.commGraph`,
  `GameTheory.neighborSet`, `GameTheory.IsConnectedMixingMatrix`,
  `GameTheory.eq_zero_of_notMem_neighborSet`, `GameTheory.mul_apply_eq_sum_neighborSet`,
  `GameTheory.mul_row_eq_sum_neighborSet`.
- `\label{eq:sigma}` (lines 320–325): `GameTheory.onesVec`, `GameTheory.vecAvg`,
  `GameTheory.vecAvg_eq_inner_onesVec`, `GameTheory.centeredMixCLM`,
  `GameTheory.mixingContraction`, `GameTheory.norm_toEuclideanCLM_sub_vecAvg_le`,
  `GameTheory.mixingContraction_lt_one`,
  `GameTheory.isConnectedMixingMatrix_bipartiteSwapMatrix`,
  `GameTheory.mixingContraction_bipartiteSwapMatrix_eq_one`,
  `GameTheory.isConnectedMixingMatrix_lazyTwoMatrix`,
  `GameTheory.mixingContraction_lazyTwoMatrix_eq`.
- `\label{eq-perp-dec}` (lines 235–240, 417–422, 564): `GameTheory.replicateRowMatrix`,
  `GameTheory.norm_replicateRowMatrix_sub_sq`, `GameTheory.consensusVec`,
  `GameTheory.consensusMatrix`, `GameTheory.consensusMatrix_eq_ones_mul`,
  `GameTheory.disagreementMatrix`, `GameTheory.consensusMatrix_add_disagreementMatrix`,
  `GameTheory.inner_consensusMatrix_disagreementMatrix`,
  `GameTheory.inner_replicateRowMatrix_disagreementMatrix`,
  `GameTheory.norm_sub_replicateRowMatrix_sq`, `GameTheory.norm_sub_replicateRowMatrix_le_add`,
  `GameTheory.mul_replicateRowMatrix_of_rowStochastic`,
  `GameTheory.mul_consensusMatrix_of_rowStochastic`,
  `GameTheory.inner_replicateRowMatrix_mul_disagreementMatrix`.
- `\label{eq:rhs1}` (lines 594–600): `GameTheory.norm_mul_disagreementMatrix_sq_le`,
  `GameTheory.norm_mul_sub_replicateRowMatrix_sq_le`,
  `GameTheory.norm_mul_sub_replicateRowMatrix_sq_le_of_le`.
- `\label{eq:rhs2}` (lines 602–610): `GameTheory.norm_sub_sq_sub_norm_sub_sq_add_le`,
  `GameTheory.norm_mul_sub_self_sq_le`.
- `\label{lem:3p}` (lines 424–433): `GameTheory.frobeniusConvex_of_convex`,
  `GameTheory.matrixProjection`, `GameTheory.three_point_hilbertProjection_le`,
  `GameTheory.three_point_matrixProjection_le`.

## Formalization notes

1. **Positive diagonal weights for strict averaging contraction (`\label{assum:connected}`,
   `\label{eq:sigma}`, `arXiv:2310.15384v1`, lines 311–325)**: Under Assumption 4 alone, connected
   bipartite graphs without self-loops satisfy all stated conditions while having eigenvalue `-1` on
   the zero-sum subspace and averaging factor `σ = 1`; for instance, for `n = 2` with arc set
   `{{0, 1}}` and swap matrix `W = ((0, 1), (1, 0))`,
   `GameTheory.isConnectedMixingMatrix_bipartiteSwapMatrix` and
   `GameTheory.mixingContraction_bipartiteSwapMatrix_eq_one` show `mixingContraction W = 1` (and for
   `n = 1`, the zero-sum subspace is `{0}` so `mixingContraction W = 0`). Adding positive diagonal
   weights `∀ i, 0 < W i i`, as is standard in the consensus literature cited at lines 318 and 321
   (Olshevsky–Tsitsiklis 2009; Shi–Ling–Wu–Yin 2015), yields strict contraction
   `GameTheory.mixingContraction_lt_one` (`mixingContraction W < 1`).
2. **Step-size symbol in the three-point projection lemma (`\label{lem:3p}`, `arXiv:2310.15384v1`,
   lines 424–433)**: For `y_{t+1} = P_Y[y_t - α g_t]` on a nonempty closed convex set `Y`, the
   displayed inequality in Lemma 2 writes `γ ⟨g_t, y_{t+1} - y⟩` as a notation typo for
   `α ⟨g_t, y_{t+1} - y⟩` (matching its immediate application at line 453).
   `GameTheory.three_point_matrixProjection_le` formalizes the statement with `α` (and for arbitrary
   `α : ℝ`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
open GameTheory

namespace Papers.arxiv_2310_15384

private lemma norm_add_sq_of_inner_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (h : ⟪a, b⟫_ℝ = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_real h

/-! ### 1. Undirected communication graph and mixing matrix -/

section CommGraphAndMixing

/-- The loopless undirected simple graph on `Fin n` induced by a set `A` of unordered vertex pairs
`Sym2 (Fin n)`. -/
def commGraph {n : ℕ} (A : Set (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j ↦ s(i, j) ∈ A)

theorem commGraph_def {n : ℕ} (A : Set (Sym2 (Fin n))) :
    commGraph A = SimpleGraph.fromRel (fun i j ↦ s(i, j) ∈ A) := rfl

@[simp, grind =]
theorem commGraph_adj {n : ℕ} {A : Set (Sym2 (Fin n))} {i j : Fin n} :
    (commGraph A).Adj i j ↔ i ≠ j ∧ s(i, j) ∈ A := by
  rw [commGraph, SimpleGraph.fromRel_adj, Sym2.eq_swap (a := j) (b := i), or_self]

/-- The neighborhood `{j | s(i, j) ∈ A}` of player `i : Fin n` in the arc set `A` (including `i`
itself whenever `s(i, i) ∈ A`). -/
def neighborSet {n : ℕ} (A : Set (Sym2 (Fin n))) (i : Fin n) : Set (Fin n) :=
  {j | s(i, j) ∈ A}

theorem neighborSet_def {n : ℕ} (A : Set (Sym2 (Fin n))) (i : Fin n) :
    neighborSet A i = {j | s(i, j) ∈ A} := rfl

@[simp, grind =]
theorem mem_neighborSet_iff {n : ℕ} {A : Set (Sym2 (Fin n))} {i j : Fin n} :
    j ∈ neighborSet A i ↔ s(i, j) ∈ A := Iff.rfl

/-- `IsConnectedMixingMatrix A W` states that `commGraph A` on `Fin n` is connected and `W` is a
symmetric row-stochastic matrix whose strictly positive entries are precisely the pairs in `A`. -/
def IsConnectedMixingMatrix {n : ℕ} (A : Set (Sym2 (Fin n)))
    (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (commGraph A).Connected ∧ W.IsSymm ∧ W ∈ Matrix.rowStochastic ℝ (Fin n) ∧
    ∀ i j, 0 < W i j ↔ s(i, j) ∈ A

theorem isConnectedMixingMatrix_def {n : ℕ} (A : Set (Sym2 (Fin n)))
    (W : Matrix (Fin n) (Fin n) ℝ) :
    IsConnectedMixingMatrix A W =
      ((commGraph A).Connected ∧ W.IsSymm ∧ W ∈ Matrix.rowStochastic ℝ (Fin n) ∧
        ∀ i j, 0 < W i j ↔ s(i, j) ∈ A) := rfl

@[simp, grind =]
theorem isConnectedMixingMatrix_iff {n : ℕ} {A : Set (Sym2 (Fin n))}
    {W : Matrix (Fin n) (Fin n) ℝ} :
    IsConnectedMixingMatrix A W ↔
      (commGraph A).Connected ∧ W.IsSymm ∧ W ∈ Matrix.rowStochastic ℝ (Fin n) ∧
        ∀ i j, 0 < W i j ↔ s(i, j) ∈ A := Iff.rfl

namespace IsConnectedMixingMatrix

/-- Connectivity of `commGraph A` for a connected mixing matrix. -/
theorem connected {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) : (commGraph A).Connected := hW.1

/-- Symmetry of a connected mixing matrix. -/
theorem isSymm {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) : W.IsSymm := hW.2.1

/-- Row-stochasticity of a connected mixing matrix. -/
theorem rowStochastic {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) : W ∈ Matrix.rowStochastic ℝ (Fin n) := hW.2.2.1

/-- Column-stochasticity of a connected mixing matrix, deduced from symmetry and
row-stochasticity. -/
theorem colStochastic {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) : W ∈ Matrix.colStochastic ℝ (Fin n) := by
  rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic, hW.isSymm.eq]
  exact hW.rowStochastic

/-- Entrywise nonnegativity of a connected mixing matrix. -/
theorem nonneg {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (i j : Fin n) : 0 ≤ W i j :=
  Matrix.nonneg_of_mem_rowStochastic hW.rowStochastic

/-- Every row of a connected mixing matrix sums to `1`. -/
theorem row_sum {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (i : Fin n) : ∑ j, W i j = 1 :=
  Matrix.sum_row_of_mem_rowStochastic hW.rowStochastic i

/-- Every column of a connected mixing matrix sums to `1`. -/
theorem col_sum {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (j : Fin n) : ∑ i, W i j = 1 :=
  Matrix.sum_col_of_mem_colStochastic hW.colStochastic j

/-- Characterization of strictly positive entries of a connected mixing matrix via `A`. -/
theorem pos_iff {n : ℕ} {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (i j : Fin n) : 0 < W i j ↔ s(i, j) ∈ A :=
  hW.2.2.2 i j

end IsConnectedMixingMatrix

/-- Entries outside `neighborSet A i` vanish for any connected mixing matrix `W`. -/
theorem eq_zero_of_notMem_neighborSet {n : ℕ} {A : Set (Sym2 (Fin n))}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConnectedMixingMatrix A W) {i j : Fin n}
    (hj : j ∉ neighborSet A i) : W i j = 0 :=
  le_antisymm (not_lt.mp fun hpos ↦ hj ((hW.pos_iff i j).mp hpos)) (hW.nonneg i j)

/-- Multiplying an estimation matrix `X` on the left by a connected mixing matrix `W` evaluates
entry `(i, ℓ)` by summing only over `neighborSet A i`. -/
theorem mul_apply_eq_sum_neighborSet {n : ℕ} {A : Set (Sym2 (Fin n))}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConnectedMixingMatrix A W)
    (X : Matrix (Fin n) (Fin n) ℝ) (i ℓ : Fin n) [DecidablePred (· ∈ neighborSet A i)] :
    (W * X) i ℓ = ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), W i j * X j ℓ := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
  have hj' : j ∉ neighborSet A i := fun hmem ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
  rw [eq_zero_of_notMem_neighborSet hW hj', zero_mul]

/-- Row `i` of `W * X` is the `W i j`-weighted combination of rows `X j` over `neighborSet A i`. -/
theorem mul_row_eq_sum_neighborSet {n : ℕ} {A : Set (Sym2 (Fin n))}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConnectedMixingMatrix A W)
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) [DecidablePred (· ∈ neighborSet A i)] :
    (W * X) i = ∑ j ∈ Finset.univ.filter (· ∈ neighborSet A i), (W i j) • (X j) := by
  ext ℓ
  rw [mul_apply_eq_sum_neighborSet hW X i ℓ, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

end CommGraphAndMixing

/-! ### 2. Coordinate average and averaging contraction -/

section AveragingContraction

/-- The all-ones vector in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ 1)

theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem onesVec_apply {n : ℕ} (i : Fin n) : onesVec n i = 1 := rfl

/-- Arithmetic mean `(∑ i, x i) / n` of the coordinates of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecAvg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, x i) / n

theorem vecAvg_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    vecAvg x = (∑ i : Fin n, x i) / n := rfl

/-- Representation of `GameTheory.vecAvg x` via the Euclidean inner product with `onesVec n`. -/
theorem vecAvg_eq_inner_onesVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    vecAvg x = (1 / (n : ℝ)) * ⟪onesVec n, x⟫_ℝ := by
  rw [vecAvg_def, PiLp.inner_apply]
  simp only [onesVec_apply, RCLike.inner_apply, conj_trivial, mul_one, one_div_mul_eq_div]

private lemma vecAvg_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    vecAvg (x + y) = vecAvg x + vecAvg y := by
  simp only [vecAvg_def, PiLp.add_apply, Finset.sum_add_distrib, add_div]

private lemma vecAvg_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    vecAvg (c • x) = c * vecAvg x := by
  simp only [vecAvg_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

private lemma vecAvg_onesVec {n : ℕ} [NeZero n] : vecAvg (onesVec n) = 1 := by
  simp [vecAvg_def, Nat.cast_ne_zero.mpr (NeZero.ne n)]

private lemma sum_sub_vecAvg_smul {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (x - vecAvg x • onesVec n) i = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [PiLp.sub_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    vecAvg_def]
  rw [mul_div_cancel₀ _ hn, sub_self]

private lemma norm_sub_vecAvg_smul_le {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - vecAvg x • onesVec n‖ ≤ ‖x‖ := by
  set u := x - vecAvg x • onesVec n
  have horth : ⟪u, vecAvg x • onesVec n⟫_ℝ = 0 := by
    rw [real_inner_smul_right, PiLp.inner_apply]
    have hu0 : ∑ i : Fin n, u i = 0 := sum_sub_vecAvg_smul x
    simp only [onesVec_apply, RCLike.inner_apply, conj_trivial, one_mul, hu0, mul_zero]
  have hpyth : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖vecAvg x • onesVec n‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel x (vecAvg x • onesVec n)]
    exact norm_add_sq_of_inner_eq_zero horth
  nlinarith [sq_nonneg ‖vecAvg x • onesVec n‖, norm_nonneg u, norm_nonneg x]

/-- The continuous linear operator `x ↦ W x - (vecAvg x) • onesVec n` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def centeredMixCLM {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) W x - vecAvg x • onesVec n
      map_add' := fun x y ↦ by rw [map_add, vecAvg_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [map_smul, vecAvg_smul, mul_smul, RingHom.id_apply, smul_sub] }

theorem centeredMixCLM_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    centeredMixCLM W =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) W x - vecAvg x • onesVec n
          map_add' := fun x y ↦ by rw [map_add, vecAvg_add, add_smul]; abel
          map_smul' := fun c x ↦ by
            simp only [map_smul, vecAvg_smul, mul_smul, RingHom.id_apply, smul_sub] } := rfl

@[simp, grind =]
theorem centeredMixCLM_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    centeredMixCLM W x = Matrix.toEuclideanCLM (𝕜 := ℝ) W x - vecAvg x • onesVec n := rfl

/-- The operator norm `‖centeredMixCLM W‖` measuring the Euclidean contraction factor of `W`
toward the consensus subspace spanned by `onesVec n`. -/
noncomputable def mixingContraction {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖centeredMixCLM W‖

theorem mixingContraction_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    mixingContraction W = ‖centeredMixCLM W‖ := rfl

/-- Nonnegativity of the averaging contraction factor `GameTheory.mixingContraction W`. -/
theorem mixingContraction_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ mixingContraction W :=
  norm_nonneg (centeredMixCLM W)

private lemma toEuclideanCLM_onesVec_of_rowStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) W (onesVec n) = onesVec n := by
  rw [onesVec_def, Matrix.toEuclideanCLM_toLp]
  congr 1
  exact Matrix.one_vecMul_of_mem_rowStochastic hW

private lemma centeredMixCLM_onesVec_of_rowStochastic {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n)) :
    centeredMixCLM W (onesVec n) = 0 := by
  rw [centeredMixCLM_apply, toEuclideanCLM_onesVec_of_rowStochastic hW, vecAvg_onesVec, one_smul,
    sub_self]

private lemma centeredMixCLM_sub_vecAvg_smul {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    centeredMixCLM W (x - vecAvg x • onesVec n) = centeredMixCLM W x := by
  rw [map_sub, map_smul, centeredMixCLM_onesVec_of_rowStochastic hW, smul_zero, sub_zero]

/-- Averaging contraction bound for row-stochastic matrices: for any `x : EuclideanSpace ℝ (Fin n)`,
the distance from `W x` to `vecAvg x • onesVec n` is at most `mixingContraction W` times the
distance from `x` to `vecAvg x • onesVec n`. -/
theorem norm_toEuclideanCLM_sub_vecAvg_le {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x - vecAvg x • onesVec n‖ ≤
      mixingContraction W * ‖x - vecAvg x • onesVec n‖ := by
  rw [← centeredMixCLM_apply, ← centeredMixCLM_sub_vecAvg_smul hW x, mixingContraction_def]
  exact (centeredMixCLM W).le_opNorm (x - vecAvg x • onesVec n)

private lemma exists_adj_ne_of_walk {V α : Type*} {G : SimpleGraph V} {f : V → α} {a b : V}
    (p : G.Walk a b) (hab : f a ≠ f b) : ∃ i j, G.Adj i j ∧ f i ≠ f j := by
  induction p with
  | nil => exact absurd rfl hab
  | @cons u v _ hadj q ih =>
    by_cases h : f u = f v
    · exact ih (h ▸ hab)
    · exact ⟨u, v, hadj, h⟩

private lemma norm_sq_sub_toEuclideanCLM_norm_sq {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm)
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W u‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (W * W) i j * (u i - u j) ^ 2 := by
  let P : Matrix (Fin n) (Fin n) ℝ := W * W
  have hP_row : P ∈ Matrix.rowStochastic ℝ (Fin n) := Submonoid.mul_mem _ hW hW
  have hP_symm : P.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hSymm.eq]
  have hP_col : P ∈ Matrix.colStochastic ℝ (Fin n) := by
    rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic, hP_symm.eq]
    exact hP_row
  have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin n, (u i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hWu_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W u‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, P i j * (u i * u j) := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    have hcoord : ∀ k : Fin n, (Matrix.toEuclideanCLM (𝕜 := ℝ) W u k) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (W i k * W k j) * (u i * u j) := by
      intro k
      have hk : Matrix.toEuclideanCLM (𝕜 := ℝ) W u k = ∑ i : Fin n, W k i * u i := by
        rw [Matrix.ofLp_toEuclideanCLM]; rfl
      rw [hk, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSymm.apply i k]; ring
    simp_rw [hcoord]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]; rfl
  have hsum_left : ∑ i : Fin n, ∑ j : Fin n, P i j * (u i) ^ 2 = ∑ i : Fin n, (u i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hP_row i, one_mul]
  have hsum_right : ∑ i : Fin n, ∑ j : Fin n, P i j * (u j) ^ 2 = ∑ j : Fin n, (u j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, Matrix.sum_col_of_mem_colStochastic hP_col j, one_mul]
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, P i j * (u i - u j) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, P i j * (u i) ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, P i j * (u i * u j)) +
        (∑ i : Fin n, ∑ j : Fin n, P i j * (u j) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖u‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W u‖ ^ 2 =
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, P i j * (u i - u j) ^ 2
  rw [hexpand, hsum_left, hsum_right, hu_sq, hWu_sq]; ring

private lemma toEuclideanCLM_norm_lt_of_sum_eq_zero {n : ℕ} [NeZero n]
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (hdiag : ∀ i, 0 < W i i)
    {u : EuclideanSpace ℝ (Fin n)} (hsum : ∑ i : Fin n, u i = 0) (hne : u ≠ 0) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W u‖ < ‖u‖ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra! hall; exact hne (by ext i; exact hall i)
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, u i₀ ≠ u j₀ := by
    by_contra! hconst
    have hsum' : ∑ j : Fin n, u j = (n : ℝ) * u i₀ := by simp_rw [← hconst]; simp
    exact hi₀ ((mul_eq_zero.mp (hsum ▸ hsum').symm).resolve_left hn_ne)
  obtain ⟨p⟩ := hW.connected i₀ j₀
  obtain ⟨i₁, j₁, hadj, hne_ij⟩ := exists_adj_ne_of_walk p hj₀
  have hWij_pos : 0 < W i₁ j₁ := (hW.pos_iff i₁ j₁).mpr (commGraph_adj.mp hadj).2
  have hP_pos : 0 < (W * W) i₁ j₁ := by
    rw [Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (hdiag i₁) hWij_pos)
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hW.nonneg i₁ k) (hW.nonneg k j₁))
        (Finset.mem_univ i₁))
  have hP_row : W * W ∈ Matrix.rowStochastic ℝ (Fin n) :=
    Submonoid.mul_mem _ hW.rowStochastic hW.rowStochastic
  have hterm_pos : 0 < (W * W) i₁ j₁ * (u i₁ - u j₁) ^ 2 :=
    mul_pos hP_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_ij))
  have hj₁_le : (W * W) i₁ j₁ * (u i₁ - u j₁) ^ 2 ≤
      ∑ j : Fin n, (W * W) i₁ j * (u i₁ - u j) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (W * W) i₁ j * (u i₁ - u j) ^ 2)
      (fun _ _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP_row) (sq_nonneg _))
      (Finset.mem_univ j₁)
  have hi₁_le : ∑ j : Fin n, (W * W) i₁ j * (u i₁ - u j) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (W * W) i j * (u i - u j) ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ∑ j : Fin n, (W * W) i j * (u i - u j) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP_row) (sq_nonneg _))
      (Finset.mem_univ i₁)
  have hdiff_pos : 0 < ‖u‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W u‖ ^ 2 := by
    rw [norm_sq_sub_toEuclideanCLM_norm_sq hW.isSymm hW.rowStochastic u]
    linarith [lt_of_lt_of_le hterm_pos (le_trans hj₁_le hi₁_le)]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) W u), norm_nonneg u]

/-- Strict averaging contraction for connected symmetric mixing matrices with positive diagonal
weights: if `commGraph A` is connected, `W` is a symmetric row-stochastic mixing matrix compatible
with `A`, and `0 < W i i` for every player `i`, then `mixingContraction W < 1`. -/
theorem mixingContraction_lt_one {n : ℕ} [NeZero n] {A : Set (Sym2 (Fin n))}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsConnectedMixingMatrix A W)
    (hdiag : ∀ i, 0 < W i i) :
    mixingContraction W < 1 := by
  let zeroSum : Set (EuclideanSpace ℝ (Fin n)) := {u | ∑ i : Fin n, u i = 0}
  have hzeroSum_closed : IsClosed zeroSum := by
    have heq : zeroSum = {u : EuclideanSpace ℝ (Fin n) | ⟪onesVec n, u⟫_ℝ = 0} := by
      ext u
      simp only [zeroSum, Set.mem_ofPred_eq, PiLp.inner_apply, onesVec_apply, RCLike.inner_apply,
        conj_trivial, mul_one]
    rw [heq]
    exact isClosed_singleton.preimage (continuous_const.inner continuous_id)
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    zeroSum ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_compact : IsCompact S := (isCompact_sphere _ _).inter_left hzeroSum_closed
  have hCLM_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      centeredMixCLM W x = Matrix.toEuclideanCLM (𝕜 := ℝ) W (x - vecAvg x • onesVec n) := by
    intro x
    have havg0 : vecAvg (x - vecAvg x • onesVec n) = 0 := by
      rw [vecAvg_def, sum_sub_vecAvg_smul x, zero_div]
    rw [← centeredMixCLM_sub_vecAvg_smul hW.rowStochastic x, centeredMixCLM_apply, havg0,
      zero_smul, sub_zero]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hT_zero : centeredMixCLM W = 0 := by
      ext x i
      have hu_zero : x - vecAvg x • onesVec n = 0 := by
        by_contra hu_ne
        set u := x - vecAvg x • onesVec n
        have hu_sum : ∑ j : Fin n, u j = 0 := sum_sub_vecAvg_smul x
        have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
        let w : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
        have hw_S : w ∈ S := ⟨by change ∑ j : Fin n, (‖u‖⁻¹ * u j) = 0
                                 rw [← Finset.mul_sum, hu_sum, mul_zero],
          by rw [Metric.mem_sphere, dist_zero_right]; dsimp only [w]
             rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
               inv_mul_cancel₀ hu_norm_ne]⟩
        rw [hS_empty] at hw_S; exact hw_S
      rw [hCLM_eq x, hu_zero, map_zero]; rfl
    rw [mixingContraction_def, hT_zero, norm_zero]; exact zero_lt_one
  · let f : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W v‖
    obtain ⟨v₀, hv₀S, hv₀_max⟩ := hS_compact.exists_isMaxOn hS_ne
      (Matrix.toEuclideanCLM (𝕜 := ℝ) W).continuous.norm.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀S.2
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    have hc_nonneg : 0 ≤ f v₀ := norm_nonneg _
    have hc_lt : f v₀ < 1 :=
      lt_of_lt_of_eq (toEuclideanCLM_norm_lt_of_sum_eq_zero hW hdiag hv₀S.1 hv₀_ne) hv₀_norm
    have hbound : ∀ x : EuclideanSpace ℝ (Fin n), ‖centeredMixCLM W x‖ ≤ f v₀ * ‖x‖ := by
      intro x
      rw [hCLM_eq x]
      set u := x - vecAvg x • onesVec n
      rcases eq_or_ne u 0 with hu0 | hu_ne
      · rw [hu0, map_zero, norm_zero]; exact mul_nonneg hc_nonneg (norm_nonneg x)
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hu_sum : ∑ j : Fin n, u j = 0 := sum_sub_vecAvg_smul x
        let w : EuclideanSpace ℝ (Fin n) := (‖u‖⁻¹) • u
        have hfw_le : f w ≤ f v₀ := hv₀_max
          ⟨by change ∑ j : Fin n, (‖u‖⁻¹ * u j) = 0; rw [← Finset.mul_sum, hu_sum, mul_zero],
           by rw [Metric.mem_sphere, dist_zero_right]; dsimp only [w]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
                inv_mul_cancel₀ hu_pos.ne']⟩
        have hu_eq : u = ‖u‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hu_pos.ne']
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W u‖
            = ‖u‖ * f w := by
              conv_lhs => rw [hu_eq]
              rw [map_smul, norm_smul, Real.norm_of_nonneg hu_pos.le]
          _ ≤ ‖u‖ * f v₀ := mul_le_mul_of_nonneg_left hfw_le hu_pos.le
          _ = f v₀ * ‖u‖ := mul_comm _ _
          _ ≤ f v₀ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_sub_vecAvg_smul_le x) hc_nonneg
    exact lt_of_le_of_lt ((centeredMixCLM W).opNorm_le_bound hc_nonneg hbound) hc_lt

end AveragingContraction

/-! ### 3. Consensus and disagreement matrix decomposition -/

section ConsensusDisagreement

private lemma matrix_norm_sq_eq_sum_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]

/-- The `n × n` consensus matrix whose every row equals `v : EuclideanSpace ℝ (Fin n)`. -/
def replicateRowMatrix {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ j ↦ v j)

theorem replicateRowMatrix_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    replicateRowMatrix v = Matrix.of (fun _ j ↦ v j) := rfl

@[simp, grind =]
theorem replicateRowMatrix_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    replicateRowMatrix v i j = v j := rfl

/-- The squared Frobenius distance between two row-replicated matrices equals `n` times the squared
Euclidean distance between their generating row vectors. -/
theorem norm_replicateRowMatrix_sub_sq {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖replicateRowMatrix u - replicateRowMatrix v‖ ^ 2 = (n : ℝ) * ‖u - v‖ ^ 2 := by
  rw [matrix_norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.sub_apply, replicateRowMatrix_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The columnwise average vector in `EuclideanSpace ℝ (Fin n)` of a matrix `X`. -/
noncomputable def consensusVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ (∑ i : Fin n, X i j) / n)

theorem consensusVec_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusVec X = WithLp.toLp 2 (fun j ↦ (∑ i : Fin n, X i j) / n) := rfl

@[simp, grind =]
theorem consensusVec_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    consensusVec X j = (∑ i : Fin n, X i j) / n := rfl

@[simp]
theorem consensusVec_replicateRowMatrix {n : ℕ} [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    consensusVec (replicateRowMatrix v) = v := by
  ext j; simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- The consensus matrix `X_∥` obtained by replicating `consensusVec X` across all `n` rows. -/
noncomputable def consensusMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  replicateRowMatrix (consensusVec X)

theorem consensusMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusMatrix X = replicateRowMatrix (consensusVec X) := rfl

@[simp, grind =]
theorem consensusMatrix_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    consensusMatrix X i j = (∑ k : Fin n, X k j) / n := rfl

/-- Representation of `consensusMatrix X` as `(1 / n) • (𝟏 𝟏ᵀ * X)`. -/
theorem consensusMatrix_eq_ones_mul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusMatrix X = ((1 : ℝ) / n) • (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) * X) := by
  ext i j; simp [Matrix.mul_apply, div_eq_inv_mul]

/-- The disagreement matrix `X_⊥ = X - consensusMatrix X` measuring row deviations from
consensus. -/
noncomputable def disagreementMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X - consensusMatrix X

theorem disagreementMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    disagreementMatrix X = X - consensusMatrix X := rfl

@[simp, grind =]
theorem disagreementMatrix_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    disagreementMatrix X i j = X i j - (∑ k : Fin n, X k j) / n := rfl

/-- Decomposition `consensusMatrix X + disagreementMatrix X = X`. -/
@[simp]
theorem consensusMatrix_add_disagreementMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    consensusMatrix X + disagreementMatrix X = X :=
  add_sub_cancel _ _

@[simp]
theorem consensusMatrix_replicateRowMatrix {n : ℕ} [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    consensusMatrix (replicateRowMatrix v) = replicateRowMatrix v := by
  rw [consensusMatrix_def, consensusVec_replicateRowMatrix]

@[simp]
theorem disagreementMatrix_replicateRowMatrix {n : ℕ} [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    disagreementMatrix (replicateRowMatrix v) = 0 := by
  rw [disagreementMatrix_def, consensusMatrix_replicateRowMatrix, sub_self]

private lemma sum_col_disagreementMatrix {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i : Fin n, disagreementMatrix X i j = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [disagreementMatrix_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn, sub_self]

/-- Every row-replicated matrix is Frobenius-orthogonal to `disagreementMatrix X` when `n ≠ 0`. -/
theorem inner_replicateRowMatrix_disagreementMatrix {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ⟪replicateRowMatrix v, disagreementMatrix X⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [replicateRowMatrix_apply, ← Finset.mul_sum, sum_col_disagreementMatrix X j, mul_zero]

/-- Frobenius orthogonality `⟪consensusMatrix X, disagreementMatrix X⟫_ℝ = 0` when `n ≠ 0`. -/
theorem inner_consensusMatrix_disagreementMatrix {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ⟪consensusMatrix X, disagreementMatrix X⟫_ℝ = 0 :=
  inner_replicateRowMatrix_disagreementMatrix (consensusVec X) X

private lemma replicateRowMatrix_sub {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    replicateRowMatrix u - replicateRowMatrix v = replicateRowMatrix (u - v) := by
  ext i j; rfl

/-- Pythagorean decomposition of the squared Frobenius distance from `X` to `replicateRowMatrix v`
into consensus and disagreement components. -/
theorem norm_sub_replicateRowMatrix_sq {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖X - replicateRowMatrix v‖ ^ 2 =
      ‖consensusMatrix X - replicateRowMatrix v‖ ^ 2 + ‖disagreementMatrix X‖ ^ 2 := by
  have hsplit : X - replicateRowMatrix v =
      (consensusMatrix X - replicateRowMatrix v) + disagreementMatrix X := by
    rw [disagreementMatrix_def]; abel
  have horth : ⟪consensusMatrix X - replicateRowMatrix v, disagreementMatrix X⟫_ℝ = 0 := by
    rw [consensusMatrix_def, replicateRowMatrix_sub]
    exact inner_replicateRowMatrix_disagreementMatrix (consensusVec X - v) X
  rw [hsplit, norm_add_sq_of_inner_eq_zero horth]

/-- Triangle bound `‖X - replicateRowMatrix v‖ ≤ ‖consensusMatrix X - replicateRowMatrix v‖ +
‖disagreementMatrix X‖`. -/
theorem norm_sub_replicateRowMatrix_le_add {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖X - replicateRowMatrix v‖ ≤
      ‖consensusMatrix X - replicateRowMatrix v‖ + ‖disagreementMatrix X‖ := by
  have hsq := norm_sub_replicateRowMatrix_sq X v
  nlinarith [norm_nonneg (X - replicateRowMatrix v),
    norm_nonneg (consensusMatrix X - replicateRowMatrix v),
    norm_nonneg (disagreementMatrix X)]

/-- Left multiplication by a row-stochastic matrix fixes every row-replicated matrix. -/
theorem mul_replicateRowMatrix_of_rowStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    W * replicateRowMatrix v = replicateRowMatrix v := by
  ext i j; rw [Matrix.mul_apply]
  simp only [replicateRowMatrix_apply, ← Finset.sum_mul,
    Matrix.sum_row_of_mem_rowStochastic hW i, one_mul]

/-- Left multiplication by a row-stochastic matrix fixes `consensusMatrix X`. -/
theorem mul_consensusMatrix_of_rowStochastic {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    W * consensusMatrix X = consensusMatrix X := by
  rw [consensusMatrix_def, mul_replicateRowMatrix_of_rowStochastic hW]

/-- For a symmetric row-stochastic matrix `W`, `W * disagreementMatrix X` remains
Frobenius-orthogonal to every row-replicated matrix `replicateRowMatrix v`. -/
theorem inner_replicateRowMatrix_mul_disagreementMatrix {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm)
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ⟪replicateRowMatrix v, W * disagreementMatrix X⟫_ℝ = 0 := by
  have hCol : W ∈ Matrix.colStochastic ℝ (Fin n) := by
    rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic, hSymm.eq]; exact hW
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcol_zero : ∑ i : Fin n, (W * disagreementMatrix X) i j = 0 := by
    simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    have h1 : ∀ k : Fin n, ∑ i : Fin n, W i k * disagreementMatrix X k j =
        disagreementMatrix X k j := fun k ↦ by
      rw [← Finset.sum_mul, Matrix.sum_col_of_mem_colStochastic hCol k, one_mul]
    simp_rw [h1]; exact sum_col_disagreementMatrix X j
  simp only [replicateRowMatrix_apply, ← Finset.mul_sum, hcol_zero, mul_zero]

/-- Frobenius contraction of the disagreement matrix under a row-stochastic mixing matrix `W`:
`‖W * disagreementMatrix X‖ ^ 2 ≤ mixingContraction W ^ 2 * ‖disagreementMatrix X‖ ^ 2`. -/
theorem norm_mul_disagreementMatrix_sq_le {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖W * disagreementMatrix X‖ ^ 2 ≤ mixingContraction W ^ 2 * ‖disagreementMatrix X‖ ^ 2 := by
  let colVec : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ X i j)
  have hcol_dis : ∀ j : Fin n,
      ‖colVec j - vecAvg (colVec j) • onesVec n‖ ^ 2 =
        ∑ i : Fin n, (disagreementMatrix X i j) ^ 2 := by
    intro j; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, onesVec_apply,
      smul_eq_mul, mul_one, disagreementMatrix_apply]; rfl
  have hcol_Wdis : ∀ j : Fin n,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W (colVec j) - vecAvg (colVec j) • onesVec n‖ ^ 2 =
        ∑ i : Fin n, ((W * disagreementMatrix X) i j) ^ 2 := by
    intro j; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hmul : (W * disagreementMatrix X) i j =
        (W * X) i j - consensusMatrix X i j := by
      rw [disagreementMatrix_def, Matrix.mul_sub, mul_consensusMatrix_of_rowStochastic hW X,
        Matrix.sub_apply]
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) W (colVec j) i = (W * X) i j := by
      rw [Matrix.ofLp_toEuclideanCLM]; rfl
    have hclm : (Matrix.toEuclideanCLM (𝕜 := ℝ) W (colVec j) - vecAvg (colVec j) • onesVec n) i =
        (W * X) i j - consensusMatrix X i j := by
      simp only [PiLp.sub_apply, h1, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]; rfl
    rw [hclm, hmul]
  have hcol_le : ∀ j : Fin n,
      ∑ i : Fin n, ((W * disagreementMatrix X) i j) ^ 2 ≤
        mixingContraction W ^ 2 * ∑ i : Fin n, (disagreementMatrix X i j) ^ 2 := fun j ↦ by
    rw [← hcol_Wdis j, ← hcol_dis j, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanCLM_sub_vecAvg_le hW (colVec j)) 2
  rw [matrix_norm_sq_eq_sum_sq, matrix_norm_sq_eq_sum_sq]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hcol_le j

/-- Quadratic Frobenius contraction of `W * X - replicateRowMatrix v` into consensus error plus
`mixingContraction W ^ 2` times disagreement error for symmetric row-stochastic `W`. -/
theorem norm_mul_sub_replicateRowMatrix_sq_le {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm)
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖W * X - replicateRowMatrix v‖ ^ 2 ≤
      ‖consensusMatrix X - replicateRowMatrix v‖ ^ 2 +
        mixingContraction W ^ 2 * ‖disagreementMatrix X‖ ^ 2 := by
  have hdecomp : W * X - replicateRowMatrix v =
      (consensusMatrix X - replicateRowMatrix v) + W * disagreementMatrix X := by
    conv_lhs => rw [← consensusMatrix_add_disagreementMatrix X]
    rw [Matrix.mul_add, mul_consensusMatrix_of_rowStochastic hW X]; abel
  have horth : ⟪consensusMatrix X - replicateRowMatrix v, W * disagreementMatrix X⟫_ℝ = 0 := by
    rw [consensusMatrix_def, replicateRowMatrix_sub]
    exact inner_replicateRowMatrix_mul_disagreementMatrix hSymm hW (consensusVec X - v) X
  rw [hdecomp, norm_add_sq_of_inner_eq_zero horth]
  linarith [norm_mul_disagreementMatrix_sq_le hW X]

/-- Quadratic Frobenius contraction of `W * X - replicateRowMatrix v` for any upper bound `σ` on
`mixingContraction W`. -/
theorem norm_mul_sub_replicateRowMatrix_sq_le_of_le {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm)
    (hW : W ∈ Matrix.rowStochastic ℝ (Fin n)) {σ : ℝ}
    (hσ_le : mixingContraction W ≤ σ)
    (X : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖W * X - replicateRowMatrix v‖ ^ 2 ≤
      ‖consensusMatrix X - replicateRowMatrix v‖ ^ 2 + σ ^ 2 * ‖disagreementMatrix X‖ ^ 2 := by
  have hsq : mixingContraction W ^ 2 ≤ σ ^ 2 :=
    pow_le_pow_left₀ (mixingContraction_nonneg W) hσ_le 2
  have hmul : mixingContraction W ^ 2 * ‖disagreementMatrix X‖ ^ 2 ≤
      σ ^ 2 * ‖disagreementMatrix X‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  exact le_trans (norm_mul_sub_replicateRowMatrix_sq_le hSymm hW X v) (by linarith)

/-- Four-matrix Frobenius norm inequality
`‖A - B‖ ^ 2 - ‖A - C‖ ^ 2 + ‖C - D‖ ^ 2 ≤ ‖B - D‖ ^ 2 + ‖C - B‖ ^ 2 + ‖D - A‖ ^ 2`. -/
theorem norm_sub_sq_sub_norm_sub_sq_add_le {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    ‖A - B‖ ^ 2 - ‖A - C‖ ^ 2 + ‖C - D‖ ^ 2 ≤
      ‖B - D‖ ^ 2 + ‖C - B‖ ^ 2 + ‖D - A‖ ^ 2 := by
  have hsum : ‖A - B‖ ^ 2 + ‖C - D‖ ^ 2 ≤
      ‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 + ‖C - B‖ ^ 2 + ‖D - A‖ ^ 2 := by
    simp_rw [matrix_norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.sub_apply]
    nlinarith [sq_nonneg (A i j + B i j - C i j - D i j)]
  linarith

/-- Frobenius norm bound `‖W * X - X‖ ^ 2 ≤ ‖1 - W‖ ^ 2 * ‖X - replicateRowMatrix v‖ ^ 2` for any
row-stochastic matrix `W` and consensus reference `replicateRowMatrix v`. -/
theorem norm_mul_sub_self_sq_le {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.rowStochastic ℝ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖W * X - X‖ ^ 2 ≤
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) - W‖ ^ 2 * ‖X - replicateRowMatrix v‖ ^ 2 := by
  have hrew : W * X - X = -(((1 : Matrix (Fin n) (Fin n) ℝ) - W) * (X - replicateRowMatrix v)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      mul_replicateRowMatrix_of_rowStochastic hW v]
    abel
  have hnorm : ‖W * X - X‖ ≤
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) - W‖ * ‖X - replicateRowMatrix v‖ := by
    rw [hrew, norm_neg]
    exact Matrix.frobenius_norm_mul ((1 : Matrix (Fin n) (Fin n) ℝ) - W) (X - replicateRowMatrix v)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end ConsensusDisagreement

/-! ### 4. Three-point projection inequality -/

section ThreePointProjection

/-- General three-point inequality for `GameTheory.hilbertProjection` onto a nonempty complete
convex subset `K` of a real inner product space `E`: for `y_next = P_K(y_t - α • g_t)` and any
`y ∈ K`,
`α * ⟪g_t, y_next - y⟫_ℝ + (1 / 2) * ‖y_t - y_next‖ ^ 2 ≤
  (1 / 2) * ‖y - y_t‖ ^ 2 - (1 / 2) * ‖y - y_next‖ ^ 2`. -/
theorem three_point_hilbertProjection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (α : ℝ) (y_t g_t : E) {y : E} (hy : y ∈ K) :
    let y_next := hilbertProjection K hne hcomp hconv (y_t - α • g_t)
    α * ⟪g_t, y_next - y⟫_ℝ + (1 / 2 : ℝ) * ‖y_t - y_next‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖y - y_t‖ ^ 2 - (1 / 2 : ℝ) * ‖y - y_next‖ ^ 2 := by
  intro y_next
  have hproj : ⟪(y_t - α • g_t) - y_next, y - y_next⟫_ℝ ≤ 0 :=
    inner_hilbertProjection_le_zero hne hcomp hconv (y_t - α • g_t) hy
  have hshift : (y_t - α • g_t) - y_next = (y_t - y_next) - α • g_t := by abel
  rw [hshift, inner_sub_left, real_inner_smul_left] at hproj
  have h1 : ⟪y_t - y_next, y - y_next⟫_ℝ = -⟪y_t - y_next, y_next - y⟫_ℝ := by
    rw [← inner_neg_right]; congr 1; abel
  have h2 : ⟪g_t, y - y_next⟫_ℝ = -⟪g_t, y_next - y⟫_ℝ := by
    rw [← inner_neg_right]; congr 1; abel
  have h3 : ⟪y - y_next, y_t - y_next⟫_ℝ = -⟪y_t - y_next, y_next - y⟫_ℝ := by
    rw [real_inner_comm, h1]
  have hthree : ‖y - y_t‖ ^ 2 =
      ‖y - y_next‖ ^ 2 - 2 * ⟪y - y_next, y_t - y_next⟫_ℝ + ‖y_t - y_next‖ ^ 2 := by
    have hsub : y - y_t = (y - y_next) - (y_t - y_next) := by abel
    rw [hsub, norm_sub_sq_real]
  rw [h1, h2] at hproj
  rw [h3] at hthree
  linarith

private lemma frobenius_smul_eq_matrix_smul {n : ℕ} :
    (Matrix.frobeniusInnerProductSpace (m := Fin n) (n := Fin n) (𝕜 := ℝ)
      (E := ℝ)).toNormedSpace.toModule.toDistribMulAction.toDistribSMul.toSMul =
      Matrix.smul := by
  let instIPS := Matrix.frobeniusInnerProductSpace (m := Fin n) (n := Fin n) (𝕜 := ℝ) (E := ℝ)
  let smulF : SMul ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    instIPS.toNormedSpace.toModule.toDistribMulAction.toDistribSMul.toSMul
  have hpt : ∀ (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      @SMul.smul ℝ (Matrix (Fin n) (Fin n) ℝ) smulF r A =
        @SMul.smul ℝ (Matrix (Fin n) (Fin n) ℝ) Matrix.smul r A := by
    intro r A
    let xF : Matrix (Fin n) (Fin n) ℝ := @SMul.smul ℝ (Matrix (Fin n) (Fin n) ℝ) smulF r A
    let xM : Matrix (Fin n) (Fin n) ℝ := @SMul.smul ℝ (Matrix (Fin n) (Fin n) ℝ) Matrix.smul r A
    change xF = xM
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hleft : ⟪xF, xF - xM⟫_ℝ = starRingEnd ℝ r * ⟪A, xF - xM⟫_ℝ :=
      instIPS.smul_left A (xF - xM) r
    have hright : ⟪xM, xF - xM⟫_ℝ = starRingEnd ℝ r * ⟪A, xF - xM⟫_ℝ :=
      Matrix.frobenius_inner_smul_left r A (xF - xM)
    rw [inner_sub_left, hleft, hright, sub_self]
  change smulF = Matrix.smul
  cases hF : smulF with | mk f =>
  cases hM : (Matrix.smul : SMul ℝ (Matrix (Fin n) (Fin n) ℝ)) with | mk g =>
  congr
  funext r A
  have h := hpt r A
  rw [hF, hM] at h
  exact h

/-- Converts standard entrywise matrix convexity `Convex ℝ Y` into convexity with respect to the
`NormedSpace.toModule` scalar action of `Matrix.frobeniusInnerProductSpace`. -/
theorem frobeniusConvex_of_convex {n : ℕ} {Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hconv : Convex ℝ Y) :
    @Convex ℝ (Matrix (Fin n) (Fin n) ℝ) _ _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      (Matrix.frobeniusInnerProductSpace (m := Fin n) (n := Fin n) (𝕜 := ℝ)
        (E := ℝ)).toNormedSpace.toModule.toDistribMulAction.toDistribSMul.toSMul Y := by
  convert hconv using 1
  exact frobenius_smul_eq_matrix_smul

/-- Frobenius metric projection onto a nonempty closed convex subset `Y` of
`Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def matrixProjection {n : ℕ} (Y : Set (Matrix (Fin n) (Fin n) ℝ))
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  hilbertProjection Y hne hclosed.isComplete (frobeniusConvex_of_convex hconv) Z

theorem matrixProjection_def {n : ℕ} (Y : Set (Matrix (Fin n) (Fin n) ℝ))
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    matrixProjection Y hne hclosed hconv Z =
      hilbertProjection Y hne hclosed.isComplete (frobeniusConvex_of_convex hconv) Z := rfl

/-- The Frobenius metric projection onto `Y` belongs to `Y`. -/
theorem matrixProjection_mem {n : ℕ} (Y : Set (Matrix (Fin n) (Fin n) ℝ))
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    matrixProjection Y hne hclosed hconv Z ∈ Y :=
  hilbertProjection_mem Y hne hclosed.isComplete (frobeniusConvex_of_convex hconv) Z

/-- Obtuse-angle variational characterization of `GameTheory.matrixProjection`. -/
theorem inner_matrixProjection_le_zero {n : ℕ} {Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (Z : Matrix (Fin n) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ Y) :
    ⟪Z - matrixProjection Y hne hclosed hconv Z,
      M - matrixProjection Y hne hclosed hconv Z⟫_ℝ ≤ 0 :=
  inner_hilbertProjection_le_zero hne hclosed.isComplete (frobeniusConvex_of_convex hconv) Z hM

@[simp]
theorem matrixProjection_eq_self {n : ℕ} {Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ Y) :
    matrixProjection Y hne hclosed hconv Z = Z :=
  hilbertProjection_eq_self hne hclosed.isComplete (frobeniusConvex_of_convex hconv) hZ

/-- Non-expansiveness (`1`-Lipschitz continuity) of `GameTheory.matrixProjection`. -/
theorem lipschitzWith_one_matrixProjection {n : ℕ} (Y : Set (Matrix (Fin n) (Fin n) ℝ))
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y) :
    LipschitzWith 1 (matrixProjection Y hne hclosed hconv) :=
  lipschitzWith_one_hilbertProjection Y hne hclosed.isComplete (frobeniusConvex_of_convex hconv)

/-- Three-point inequality for Frobenius metric projection onto a nonempty closed convex set
`Y : Set (Matrix (Fin n) (Fin n) ℝ)`: for `y_next = P_Y(y_t - α • g_t)` and any `y ∈ Y`,
`α * ⟪g_t, y_next - y⟫_ℝ + (1 / 2) * ‖y_t - y_next‖ ^ 2 ≤
  (1 / 2) * ‖y - y_t‖ ^ 2 - (1 / 2) * ‖y - y_next‖ ^ 2`. -/
theorem three_point_matrixProjection_le {n : ℕ}
    {Y : Set (Matrix (Fin n) (Fin n) ℝ)} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) (α : ℝ) (y_t g_t : Matrix (Fin n) (Fin n) ℝ)
    {y : Matrix (Fin n) (Fin n) ℝ} (hy : y ∈ Y) :
    let y_next := matrixProjection Y hne hclosed hconv (y_t - α • g_t)
    α * ⟪g_t, y_next - y⟫_ℝ + (1 / 2 : ℝ) * ‖y_t - y_next‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖y - y_t‖ ^ 2 - (1 / 2 : ℝ) * ‖y - y_next‖ ^ 2 := by
  intro y_next
  have hsmul : @HSMul.hSMul ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
      (@instHSMul ℝ (Matrix (Fin n) (Fin n) ℝ)
        (Matrix.frobeniusInnerProductSpace (m := Fin n) (n := Fin n) (𝕜 := ℝ)
          (E := ℝ)).toNormedSpace.toModule.toDistribMulAction.toDistribSMul.toSMul) α g_t =
      α • g_t := by
    rw [frobenius_smul_eq_matrix_smul]
  have hgen := three_point_hilbertProjection_le hne hclosed.isComplete
    (frobeniusConvex_of_convex hconv) α y_t g_t hy
  dsimp only at hgen
  rwa [hsmul, ← matrixProjection_def] at hgen

end ThreePointProjection

/-! ### 5. Sharpness and benchmark witnesses on `Fin 2` -/

section BenchmarkWitnesses

/-- The single off-diagonal edge `{s(0, 1)}` on `Fin 2` (connected bipartite graph without
self-loops). -/
def bipartiteSwapArcs : Set (Sym2 (Fin 2)) := {s(0, 1)}

theorem bipartiteSwapArcs_def : bipartiteSwapArcs = {s(0, 1)} := rfl

@[simp, grind =]
theorem mem_bipartiteSwapArcs_iff {e : Sym2 (Fin 2)} :
    e ∈ bipartiteSwapArcs ↔ e = s(0, 1) := Iff.rfl

/-- The `2 × 2` symmetric off-diagonal swap matrix `((0, 1), (1, 0))` with zero diagonal. -/
def bipartiteSwapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem bipartiteSwapMatrix_def :
    bipartiteSwapMatrix = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl

@[simp, grind =]
theorem bipartiteSwapMatrix_apply (i j : Fin 2) :
    bipartiteSwapMatrix i j = if i = j then 0 else 1 := rfl

/-- `bipartiteSwapMatrix` satisfies all clauses of `IsConnectedMixingMatrix` on
`bipartiteSwapArcs`. -/
theorem isConnectedMixingMatrix_bipartiteSwapMatrix :
    IsConnectedMixingMatrix bipartiteSwapArcs bipartiteSwapMatrix := by
  refine ⟨⟨fun i j ↦ ?_⟩, ?_, ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (commGraph_adj.mpr ⟨by decide, rfl⟩)
    · exact SimpleGraph.Adj.reachable
        (commGraph_adj.mpr ⟨by decide, by simp [bipartiteSwapArcs, Sym2.eq_swap]⟩)
    · exact SimpleGraph.Reachable.refl _
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.mem_rowStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]⟩
  · fin_cases i <;> fin_cases j <;> simp [Sym2.eq_swap]

/-- Without positive diagonal weights, `bipartiteSwapMatrix` has `mixingContraction = 1`,
demonstrating that `∀ i, 0 < W i i` cannot be omitted from `mixingContraction_lt_one`. -/
theorem mixingContraction_bipartiteSwapMatrix_eq_one :
    mixingContraction bipartiteSwapMatrix = 1 := by
  refine le_antisymm ?_ ?_
  · refine (centeredMixCLM bipartiteSwapMatrix).opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hnorm_eq : ‖centeredMixCLM bipartiteSwapMatrix x‖ ^ 2 =
        ‖x - vecAvg x • onesVec 2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs, centeredMixCLM_apply,
        PiLp.sub_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one, vecAvg_def]
      have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) bipartiteSwapMatrix x 0 = x 1 := by
        change (bipartiteSwapMatrix *ᵥ x.ofLp) 0 = x 1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) bipartiteSwapMatrix x 1 = x 0 := by
        change (bipartiteSwapMatrix *ᵥ x.ofLp) 1 = x 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]; ring
    have hle : ‖x - vecAvg x • onesVec 2‖ ≤ ‖x‖ := norm_sub_vecAvg_smul_le x
    have hsq : ‖centeredMixCLM bipartiteSwapMatrix x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hnorm_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg (centeredMixCLM bipartiteSwapMatrix x), norm_nonneg x]
  · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else -1
    have hu_pos : 0 < ‖u‖ := by
      have hu_sq : ‖u‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
      nlinarith [norm_nonneg u]
    have hTu : centeredMixCLM bipartiteSwapMatrix u = -u := by
      ext i
      have havg : vecAvg u = 0 := by simp [vecAvg_def, Fin.sum_univ_two, u]
      rw [centeredMixCLM_apply, havg, zero_smul, sub_zero]
      fin_cases i
      · change (bipartiteSwapMatrix *ᵥ u.ofLp) 0 = -(u 0)
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
      · change (bipartiteSwapMatrix *ᵥ u.ofLp) 1 = -(u 1)
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
    have hle := (centeredMixCLM bipartiteSwapMatrix).le_opNorm u
    rw [hTu, norm_neg, ← mixingContraction_def] at hle
    exact (le_mul_iff_one_le_left hu_pos).mp hle

/-- The `2 × 2` lazy symmetric mixing matrix with diagonal `2 / 3` and off-diagonal `1 / 3`. -/
noncomputable def lazyTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ)

theorem lazyTwoMatrix_def :
    lazyTwoMatrix = Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ) := rfl

@[simp, grind =]
theorem lazyTwoMatrix_apply (i j : Fin 2) :
    lazyTwoMatrix i j = if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ) := rfl

/-- `lazyTwoMatrix` is a connected symmetric mixing matrix on `Set.univ : Set (Sym2 (Fin 2))`
with strictly positive diagonal entries. -/
theorem isConnectedMixingMatrix_lazyTwoMatrix :
    IsConnectedMixingMatrix Set.univ lazyTwoMatrix ∧ ∀ i : Fin 2, 0 < lazyTwoMatrix i i := by
  refine ⟨⟨⟨fun i j ↦ ?_⟩, ?_, ?_, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (commGraph_adj.mpr ⟨by decide, Set.mem_univ _⟩)
    · exact SimpleGraph.Adj.reachable (commGraph_adj.mpr ⟨by decide, Set.mem_univ _⟩)
    · exact SimpleGraph.Reachable.refl _
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.mem_rowStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num⟩
  · fin_cases i <;> fin_cases j <;> norm_num [lazyTwoMatrix]
  · fin_cases i <;> norm_num [lazyTwoMatrix]

/-- Exact averaging contraction factor `mixingContraction lazyTwoMatrix = 1 / 3 ∈ (0, 1)`. -/
theorem mixingContraction_lazyTwoMatrix_eq :
    mixingContraction lazyTwoMatrix = (1 / 3 : ℝ) := by
  have hpointwise : ∀ x : EuclideanSpace ℝ (Fin 2),
      centeredMixCLM lazyTwoMatrix x = (1 / 3 : ℝ) • (x - vecAvg x • onesVec 2) := by
    intro x; ext i; fin_cases i
    · change centeredMixCLM lazyTwoMatrix x 0 =
        ((1 / 3 : ℝ) • (x - vecAvg x • onesVec 2)) 0
      have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) lazyTwoMatrix x 0 =
          (2 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 1 := by
        change (lazyTwoMatrix *ᵥ x.ofLp) 0 = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [centeredMixCLM_apply]
      simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul,
        mul_one, vecAvg_def, Fin.sum_univ_two]
      rw [h0]; ring
    · change centeredMixCLM lazyTwoMatrix x 1 =
        ((1 / 3 : ℝ) • (x - vecAvg x • onesVec 2)) 1
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) lazyTwoMatrix x 1 =
          (1 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1 := by
        change (lazyTwoMatrix *ᵥ x.ofLp) 1 = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [centeredMixCLM_apply]
      simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul,
        mul_one, vecAvg_def, Fin.sum_univ_two]
      rw [h1]; ring
  refine le_antisymm ?_ ?_
  · refine (centeredMixCLM lazyTwoMatrix).opNorm_le_bound (by norm_num) fun x ↦ ?_
    rw [hpointwise x, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact mul_le_mul_of_nonneg_left (norm_sub_vecAvg_smul_le x) (by norm_num)
  · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else -1
    have hu_pos : 0 < ‖u‖ := by
      have hu_sq : ‖u‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
      nlinarith [norm_nonneg u]
    have havg : vecAvg u = 0 := by simp [vecAvg_def, Fin.sum_univ_two, u]
    have hle := (centeredMixCLM lazyTwoMatrix).le_opNorm u
    rw [hpointwise u, havg, zero_smul, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), ← mixingContraction_def] at hle
    exact le_of_mul_le_mul_right hle hu_pos

end BenchmarkWitnesses

end Papers.arxiv_2310_15384
