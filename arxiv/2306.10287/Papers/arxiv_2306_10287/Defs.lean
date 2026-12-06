/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia Horenko, Lukas Pospisil,
   "Linearly-scalable learning of smooth low-dimensional patterns with permutation-aided
   entropic dimension reduction", arXiv:2306.10287 (v1), https://arxiv.org/abs/2306.10287, DOI:
   https://doi.org/10.2140/camcos.2024.19.87. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for Permutation-Aided Entropic Dimension Reduction

This module defines the mathematical objects of Section 2 of Horenko and Pospisil
(`arXiv:2306.10287v1`):
- the feasible sets of feature probability distributions $\mathbb{P}^{(D)}$ and permutation
  matrices $\mathbb{P}^{(T \times T)}$, together with the equivalence between entrywise
  $\{0, 1\}$ doubly-stochastic matrices and `Equiv.Perm.permMatrix`;
- the periodic forward-difference operator $\Delta \in \mathbb{R}^{T \times T}$, its connection to
  the Laplacian matrix of `SimpleGraph.cycleGraph`, and positive semidefiniteness of
  $\Delta^\dagger \Delta$;
- the Euclidean pattern non-smoothness $S_d$, expected non-smoothness $\mathbb{E}_W[S]$,
  Shannon entropy regularization, and the joint objective functional
  $F^\epsilon_W[S^\epsilon](W, P)$.

## Main declarations

- `Papers.arxiv_2306_10287.isProbSimplex`: probability simplex $\mathbb{P}^{(D)}$, linked to
  `Finset.IsSimplexWeightOn` and `Convexity.StdSimplex`.
- `Papers.arxiv_2306_10287.isPermutationMatrix`: entrywise characterization of
  $\mathbb{P}^{(T \times T)}$.
- `Papers.arxiv_2306_10287.isPermutationMatrix_iff_exists_permMatrix`: equivalence with
  `Equiv.Perm.permMatrix ℝ`.
- `Papers.arxiv_2306_10287.periodicDiffMatrix`: periodic finite-differencing matrix $\Delta$.
- `Papers.arxiv_2306_10287.transpose_mul_periodicDiffMatrix_eq_cycleGraph_lapMatrix`:
  $\Delta^\dagger \Delta$ equals the Laplacian of `SimpleGraph.cycleGraph T` for $T \ge 3$.
- `Papers.arxiv_2306_10287.patternNonSmoothness`: Euclidean pattern non-smoothness $S_d$.
- `Papers.arxiv_2306_10287.entropicRegularizedFunctional`:
  objective $F^\epsilon_W[S^\epsilon](W, P)$.
- `Papers.arxiv_2306_10287.IsJointMinimizer`: global optimality predicate for the joint problem.

## Source correspondence

- `SER.tex` lines 160–177.
- `SER.tex` lines 185, 210 (`\label{theorem:theone}` item (1)).
- `SER.tex` lines 237, 306–310.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Algorithm 1 line 409).
-/

public section

namespace Papers.arxiv_2306_10287

open Finset Matrix

/-! ### Feasible sets: probability simplex and permutation matrices -/

/-- The feasible set $\mathbb{P}^{(D)}$ of $D$-dimensional feature probability distributions:
vectors $W \in \mathbb{R}^D$ with $W_d \ge 0$ and $\sum_{d=1}^D W_d = 1$. -/
def isProbSimplex {D : ℕ} (W : Fin D → ℝ) : Prop :=
  (∀ d, 0 ≤ W d) ∧ ∑ d : Fin D, W d = 1

/-- Definitional expansion of `isProbSimplex`. -/
lemma isProbSimplex_def {D : ℕ} (W : Fin D → ℝ) :
    isProbSimplex W = ((∀ d, 0 ≤ W d) ∧ ∑ d : Fin D, W d = 1) := by
  rfl

/-- Characterization of `isProbSimplex` in terms of `Finset.IsSimplexWeightOn`. -/
@[simp]
lemma isProbSimplex_iff_isSimplexWeightOn {D : ℕ} (W : Fin D → ℝ) :
    isProbSimplex W ↔ (Finset.univ : Finset (Fin D)).IsSimplexWeightOn W := by
  simp [isProbSimplex]

/-- Characterization of `isProbSimplex` in terms of `Convexity.StdSimplex ℝ (Fin D)`. -/
lemma isProbSimplex_iff_exists_stdSimplex {D : ℕ} (W : Fin D → ℝ) :
    isProbSimplex W ↔ ∃ s : Convexity.StdSimplex ℝ (Fin D), (s.weights : Fin D → ℝ) = W := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · refine ⟨⟨Finsupp.equivFunOnFinite.symm W, fun d ↦ hW.1 d, ?_⟩, ?_⟩
    · simpa [Finsupp.sum_fintype] using hW.2
    · ext d
      simp
  · rintro ⟨s, rfl⟩
    refine ⟨fun d ↦ s.nonneg d, ?_⟩
    simp

/-- Entrywise characterization of permutation matrices $\mathbb{P}^{(T \times T)}$:
matrices $P \in \mathbb{R}^{T \times T}$ with entries in $\{0, 1\}$ and unit column and row sums. -/
def isPermutationMatrix {T : ℕ} (P : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  (∀ i j, P i j = 0 ∨ P i j = 1) ∧
    (∀ j, ∑ i : Fin T, P i j = 1) ∧
    (∀ i, ∑ j : Fin T, P i j = 1)

/-- Definitional expansion of `isPermutationMatrix`. -/
lemma isPermutationMatrix_def {T : ℕ} (P : Matrix (Fin T) (Fin T) ℝ) :
    isPermutationMatrix P =
      ((∀ i j, P i j = 0 ∨ P i j = 1) ∧
        (∀ j, ∑ i : Fin T, P i j = 1) ∧
        (∀ i, ∑ j : Fin T, P i j = 1)) := by
  rfl

/-- Every entry of a permutation matrix is nonnegative. -/
lemma isPermutationMatrix.nonneg {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) (i j : Fin T) : 0 ≤ P i j := by
  rcases hP.1 i j with h0 | h1 <;> linarith

/-- Every entry of a permutation matrix is at most `1`. -/
lemma isPermutationMatrix.le_one {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) (i j : Fin T) : P i j ≤ 1 := by
  rcases hP.1 i j with h0 | h1 <;> linarith

/-- Every permutation matrix belongs to Mathlib's `doublyStochastic ℝ (Fin T)`. -/
lemma isPermutationMatrix.mem_doublyStochastic {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) : P ∈ doublyStochastic ℝ (Fin T) :=
  mem_doublyStochastic_iff_sum.mpr ⟨hP.nonneg, hP.2.2, hP.2.1⟩

/-- The permutation matrix associated with `σ : Equiv.Perm (Fin T)` satisfies
`isPermutationMatrix`. -/
@[simp]
lemma permMatrix_isPermutationMatrix {T : ℕ} (σ : Equiv.Perm (Fin T)) :
    isPermutationMatrix (σ.permMatrix ℝ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : σ i = j <;> simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv, h]
  · have hsum : ∑ i : Fin T, (if σ i = j then (1 : ℝ) else 0) =
        ∑ i : Fin T, (if i = σ.symm j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Equiv.eq_symm_apply]
    simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv] using hsum
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]

/-- Equivalence between the entrywise $\{0, 1\}$ doubly-stochastic definition
`isPermutationMatrix` and `Set.range (Equiv.Perm.permMatrix ℝ)`. -/
theorem isPermutationMatrix_iff_exists_permMatrix {T : ℕ} (P : Matrix (Fin T) (Fin T) ℝ) :
    isPermutationMatrix P ↔ ∃ σ : Equiv.Perm (Fin T), P = σ.permMatrix ℝ := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hex : ∀ i : Fin T, ∃ j : Fin T, P i j = 1 := by
      intro i
      by_contra! hall
      have hzero : ∀ j : Fin T, P i j = 0 := fun j ↦
        (hP.1 i j).resolve_right (hall j)
      have hsum := hP.2.2 i
      simp [hzero] at hsum
    classical
    let f : Fin T → Fin T := fun i ↦ Classical.choose (hex i)
    have hf_one : ∀ i, P i (f i) = 1 := fun i ↦ Classical.choose_spec (hex i)
    have hf_row_zero : ∀ i j, j ≠ f i → P i j = 0 := by
      intro i j hj
      have hle : P i (f i) + P i j ≤ ∑ k : Fin T, P i k := by
        have hpair : ∑ k ∈ ({f i, j} : Finset (Fin T)), P i k ≤ ∑ k : Fin T, P i k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hP.nonneg i k
        rwa [Finset.sum_pair hj.symm] at hpair
      rw [hf_one, hP.2.2] at hle
      linarith [hP.nonneg i j]
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      have hle : P i₁ (f i₁) + P i₂ (f i₁) ≤ ∑ i : Fin T, P i (f i₁) := by
        have hpair : ∑ i ∈ ({i₁, i₂} : Finset (Fin T)), P i (f i₁) ≤
            ∑ i : Fin T, P i (f i₁) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
            hP.nonneg i (f i₁)
        rwa [Finset.sum_pair hne] at hpair
      have h2 : P i₂ (f i₁) = 1 := by rw [heq]; exact hf_one i₂
      rw [hf_one, h2, hP.2.1] at hle
      linarith
    let σ : Equiv.Perm (Fin T) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_⟩
    ext i j
    by_cases hij : σ i = j
    · have hfij : f i = j := hij
      subst hfij
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv, hf_one i, σ]
    · have hfij : j ≠ f i := Ne.symm hij
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv, hij, hf_row_zero i j hfij]
  · rintro ⟨σ, rfl⟩
    exact permMatrix_isPermutationMatrix σ

/-- Equivalence between `isPermutationMatrix` and `Matrix.IsPermutationMatrix`. -/
lemma isPermutationMatrix_iff_matrix_isPermutationMatrix {T : ℕ}
    (P : Matrix (Fin T) (Fin T) ℝ) :
    isPermutationMatrix P ↔ Matrix.IsPermutationMatrix P :=
  (isPermutationMatrix_iff_exists_permMatrix P).trans
    (Matrix.isPermutationMatrix_def P).symm

/-- The transpose of a permutation matrix is a permutation matrix. -/
lemma isPermutationMatrix.transpose {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) : isPermutationMatrix Pᵀ := by
  rcases (isPermutationMatrix_iff_exists_permMatrix P).mp hP with ⟨σ, rfl⟩
  rw [Matrix.transpose_permMatrix]
  exact permMatrix_isPermutationMatrix σ⁻¹

/-- Orthogonality of permutation matrices: $P^\dagger P = I$. -/
lemma isPermutationMatrix.transpose_mul_self {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) : Pᵀ * P = 1 := by
  rcases (isPermutationMatrix_iff_exists_permMatrix P).mp hP with ⟨σ, rfl⟩
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Orthogonality of permutation matrices: $P P^\dagger = I$. -/
lemma isPermutationMatrix.mul_transpose_self {T : ℕ} {P : Matrix (Fin T) (Fin T) ℝ}
    (hP : isPermutationMatrix P) : P * Pᵀ = 1 := by
  rcases (isPermutationMatrix_iff_exists_permMatrix P).mp hP with ⟨σ, rfl⟩
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Product property (Theorem 1(1)): the matrix product of two permutation matrices is a
permutation matrix. -/
theorem isPermutationMatrix.mul {T : ℕ} {P₁ P₂ : Matrix (Fin T) (Fin T) ℝ}
    (h₁ : isPermutationMatrix P₁) (h₂ : isPermutationMatrix P₂) :
    isPermutationMatrix (P₁ * P₂) := by
  rcases (isPermutationMatrix_iff_exists_permMatrix P₁).mp h₁ with ⟨σ₁, rfl⟩
  rcases (isPermutationMatrix_iff_exists_permMatrix P₂).mp h₂ with ⟨σ₂, rfl⟩
  rw [← Matrix.permMatrix_mul]
  exact permMatrix_isPermutationMatrix (σ₂ * σ₁)

/-! ### Periodic finite-differencing operator and cycle graph Laplacian -/

/-- Cyclic successor index `(i + 1) mod T` on `Fin T`. -/
def nextMod {T : ℕ} (i : Fin T) : Fin T :=
  ⟨(i.val + 1) % T, Nat.mod_lt _ i.pos⟩

/-- Coordinate value of `nextMod`. -/
@[simp]
lemma nextMod_val {T : ℕ} (i : Fin T) : (nextMod i).val = (i.val + 1) % T := by
  rfl

/-- For `T ≥ 2` (`n + 2`), `nextMod i` coincides with `i + 1` in `Fin (n + 2)`. -/
@[simp]
lemma nextMod_eq_add_one {n : ℕ} (i : Fin (n + 2)) : nextMod i = i + 1 := by
  ext
  simp [nextMod, Fin.val_add]

/-- Periodic forward-difference matrix $\Delta \in \mathbb{R}^{T \times T}$ satisfying periodic
boundary conditions: $(\Delta v)_i = v_{i + 1 \bmod T} - v_i$. For $T \ge 2$, $\Delta_{i,i} = -1$,
$\Delta_{i, (i+1)\bmod T} = 1$, and all other entries vanish. -/
def periodicDiffMatrix (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun (i j : Fin T) ↦
    (if j = nextMod i then (1 : ℝ) else 0) - (if j = i then 1 else 0)

/-- Entry evaluation of `periodicDiffMatrix`. -/
@[simp]
lemma periodicDiffMatrix_apply {T : ℕ} (i j : Fin T) :
    periodicDiffMatrix T i j =
      (if j = nextMod i then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by
  rfl

/-- Multiplying a vector $v \in \mathbb{R}^T$ by `periodicDiffMatrix T` computes periodic forward
differences $(\Delta v)_i = v_{i + 1 \bmod T} - v_i$. -/
@[simp]
lemma periodicDiffMatrix_mulVec_apply {T : ℕ} (v : Fin T → ℝ) (i : Fin T) :
    (periodicDiffMatrix T *ᵥ v) i = v (nextMod i) - v i := by
  simp [Matrix.mulVec, dotProduct, periodicDiffMatrix_apply, sub_mul, Finset.sum_sub_distrib]

/-- For every $T \ge 2$, the diagonal entries of `periodicDiffMatrix T` equal `-1`. -/
lemma periodicDiffMatrix_diag {n : ℕ} (i : Fin (n + 2)) :
    periodicDiffMatrix (n + 2) i i = -1 := by
  have hne : i ≠ i + 1 := by
    intro h
    have h0 : (0 : Fin (n + 2)) = 1 := by
      have := congrArg (fun x ↦ x - i) h
      simp at this
    exact Fin.zero_ne_one h0
  simp [periodicDiffMatrix_apply, hne]

/-- For every $T \ge 2$, the cyclic superdiagonal entries $\Delta_{i, i+1}$ of
`periodicDiffMatrix T` equal `1`. -/
lemma periodicDiffMatrix_superdiag {n : ℕ} (i : Fin (n + 2)) :
    periodicDiffMatrix (n + 2) i (i + 1) = 1 := by
  have hne : i + 1 ≠ i := by
    intro h
    have h1 : (1 : Fin (n + 2)) = 0 := by
      have := congrArg (fun x ↦ x - i) h
      simp at this
    exact Fin.zero_ne_one h1.symm
  simp [periodicDiffMatrix_apply, hne]

/-- Off-diagonal entries of `periodicDiffMatrix T` outside the cyclic superdiagonal vanish. -/
lemma periodicDiffMatrix_of_ne {T : ℕ} {i j : Fin T}
    (h1 : j ≠ nextMod i) (h2 : j ≠ i) :
    periodicDiffMatrix T i j = 0 := by
  simp [periodicDiffMatrix_apply, h1, h2]

/-- For any matrix $\Delta \in \mathbb{R}^{T \times T}$, the quadratic form
$v^\dagger \Delta^\dagger \Delta v$ equals $\sum_{t=1}^T (\Delta v)_t^2 \ge 0$. -/
lemma dotProduct_transpose_mul_self_mulVec {T : ℕ} (Δ : Matrix (Fin T) (Fin T) ℝ)
    (v : Fin T → ℝ) :
    v ⬝ᵥ ((Δᵀ * Δ) *ᵥ v) = ∑ t : Fin T, (Δ *ᵥ v) t ^ 2 := by
  calc
    v ⬝ᵥ ((Δᵀ * Δ) *ᵥ v) = v ⬝ᵥ (Δᵀ *ᵥ (Δ *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
    _ = (v ᵥ* Δᵀ) ⬝ᵥ (Δ *ᵥ v) := Matrix.dotProduct_mulVec v Δᵀ (Δ *ᵥ v)
    _ = (Δ *ᵥ v) ⬝ᵥ (Δ *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = ∑ t : Fin T, (Δ *ᵥ v) t ^ 2 := by simp [dotProduct, sq]

/-- For any matrix $\Delta \in \mathbb{R}^{T \times T}$, $\Delta^\dagger \Delta$ is symmetric
positive semidefinite. -/
theorem transpose_mul_self_posSemidef {T : ℕ} (Δ : Matrix (Fin T) (Fin T) ℝ) :
    (Δᵀ * Δ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · simp only [star_trivial]
    rw [dotProduct_transpose_mul_self_mulVec]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For $T \ge 3$, $\Delta^\dagger \Delta$ for the periodic forward-difference matrix $\Delta$
equals the graph Laplacian matrix of `SimpleGraph.cycleGraph T`. -/
theorem transpose_mul_periodicDiffMatrix_eq_cycleGraph_lapMatrix (n : ℕ) :
    (periodicDiffMatrix (n + 3))ᵀ * periodicDiffMatrix (n + 3) =
      (SimpleGraph.cycleGraph (n + 3)).lapMatrix ℝ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, periodicDiffMatrix_apply,
    nextMod_eq_add_one, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.cycleGraph_degree_three_le, Nat.cast_ofNat,
    SimpleGraph.adjMatrix_apply, SimpleGraph.cycleGraph_adj]
  have expand_term (k : Fin (n + 3)) :
      ((if i = k + 1 then (1 : ℝ) else 0) - (if i = k then 1 else 0)) *
        ((if j = k + 1 then 1 else 0) - (if j = k then 1 else 0)) =
      (if i = k + 1 then (1 : ℝ) else 0) * (if j = k + 1 then 1 else 0) +
        (if i = k then 1 else 0) * (if j = k then 1 else 0) -
        (if i = k + 1 then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
        (if i = k then 1 else 0) * (if j = k + 1 then 1 else 0) := by ring
  simp_rw [expand_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin (n + 3),
      (if i = k + 1 then (1 : ℝ) else 0) * (if j = k + 1 then 1 else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single (i - 1)]
    · by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k _ hk
      have hne : i ≠ k + 1 := fun h ↦ hk (eq_sub_of_add_eq h.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hs2 : ∑ k : Fin (n + 3),
      (if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hs3 : ∑ k : Fin (n + 3),
      (if i = k + 1 then (1 : ℝ) else 0) * (if j = k then 1 else 0) =
      if i - j = 1 then 1 else 0 := by
    rw [Finset.sum_eq_single j]
    · by_cases hij : i - j = 1
      · have h1 : i = j + 1 := eq_add_of_sub_eq' hij
        simp [h1]
      · have h1 : i ≠ j + 1 := fun h ↦ hij (sub_eq_of_eq_add' h)
        simp [hij, h1]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hs4 : ∑ k : Fin (n + 3),
      (if i = k then (1 : ℝ) else 0) * (if j = k + 1 then 1 else 0) =
      if j - i = 1 then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hji : j - i = 1
      · have h1 : j = i + 1 := eq_add_of_sub_eq' hji
        simp [h1]
      · have h1 : j ≠ i + 1 := fun h ↦ hji (sub_eq_of_eq_add' h)
        simp [hji, h1]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hs1, hs2, hs3, hs4]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, sub_self]
    norm_num
  · have hdisj : ¬(i - j = 1 ∧ j - i = 1) := by
      rintro ⟨h1, h2⟩
      have hsum : (i - j) + (j - i) = (1 : Fin (n + 3)) + 1 := by rw [h1, h2]
      have h0 : (0 : Fin (n + 3)) = 2 := by
        calc
          (0 : Fin (n + 3)) = (i - j) + (j - i) := by abel
          _ = 2 := hsum
      have hval := congrArg Fin.val h0
      rw [Fin.val_zero, Fin.val_two] at hval
      omega
    by_cases h1 : i - j = 1
    · have h2 : ¬(j - i = 1) := fun h2 ↦ hdisj ⟨h1, h2⟩
      simp [hij, h1, h2]
    · by_cases h2 : j - i = 1
      · simp [hij, h1, h2]
      · simp [hij, h1, h2]

/-! ### Non-smoothness measure and entropy-regularized objective functional -/

/-- Squared Euclidean norm $\|v\|_2^2 = \sum_{t=1}^T v_t^2$ of a vector $v \in \mathbb{R}^T$. -/
def vecNormSq {T : ℕ} (v : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, v t ^ 2

/-- Definitional expansion of `vecNormSq`. -/
lemma vecNormSq_def {T : ℕ} (v : Fin T → ℝ) :
    vecNormSq v = ∑ t : Fin T, v t ^ 2 := by
  rfl

/-- `vecNormSq` is always nonnegative. -/
lemma vecNormSq_nonneg {T : ℕ} (v : Fin T → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `vecNormSq v` equals the self dot product `v ⬝ᵥ v`. -/
lemma vecNormSq_eq_dotProduct {T : ℕ} (v : Fin T → ℝ) :
    vecNormSq v = v ⬝ᵥ v := by
  simp [vecNormSq_def, dotProduct, sq]

/-- Euclidean pattern non-smoothness $S_d = \|\Delta P X_{:,d}\|_2^2$ in feature dimension `d`. -/
def patternNonSmoothness {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (d : Fin D) : ℝ :=
  vecNormSq (Δ *ᵥ (P *ᵥ fun t ↦ X t d))

/-- Definitional expansion of `patternNonSmoothness`. -/
lemma patternNonSmoothness_def {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (d : Fin D) :
    patternNonSmoothness X Δ P d = ∑ t : Fin T, (Δ *ᵥ (P *ᵥ fun s ↦ X s d)) t ^ 2 := by
  rfl

/-- `patternNonSmoothness` is always nonnegative. -/
lemma patternNonSmoothness_nonneg {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (d : Fin D) :
    0 ≤ patternNonSmoothness X Δ P d :=
  vecNormSq_nonneg _

/-- Quadratic form identity $S_d = X_{:,d}^\dagger P^\dagger \Delta^\dagger \Delta P X_{:,d}$. -/
theorem patternNonSmoothness_eq_dotProduct {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) (d : Fin D) :
    patternNonSmoothness X Δ P d =
      (fun t ↦ X t d) ⬝ᵥ ((Pᵀ * Δᵀ * Δ * P) *ᵥ fun t ↦ X t d) := by
  let x : Fin T → ℝ := fun t ↦ X t d
  calc
    patternNonSmoothness X Δ P d = (P *ᵥ x) ⬝ᵥ ((Δᵀ * Δ) *ᵥ (P *ᵥ x)) :=
      (dotProduct_transpose_mul_self_mulVec Δ (P *ᵥ x)).symm
    _ = ((P *ᵥ x) ᵥ* (Δᵀ * Δ)) ⬝ᵥ (P *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
    _ = ((P *ᵥ x) ᵥ* (Δᵀ * Δ) ᵥ* P) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* Pᵀ ᵥ* (Δᵀ * Δ) ᵥ* P) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
    _ = (x ᵥ* (Pᵀ * (Δᵀ * Δ) * P)) ⬝ᵥ x := by simp [Matrix.vecMul_vecMul]
    _ = x ⬝ᵥ ((Pᵀ * Δᵀ * Δ * P) *ᵥ x) := by
      rw [← Matrix.dotProduct_mulVec]
      simp [Matrix.mul_assoc]

/-- Direct $O(T)$ evaluation formula for periodic pattern non-smoothness under a crisp
permutation matrix $P = \sigma.\mathrm{permMatrix}\;\mathbb{R}$:
$S_d = \sum_{t=0}^{T-1} (X_{\sigma((t+1)\bmod T), d} - X_{\sigma(t), d})^2$. -/
theorem patternNonSmoothness_periodic_permMatrix {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (σ : Equiv.Perm (Fin T)) (d : Fin D) :
    patternNonSmoothness X (periodicDiffMatrix T) (σ.permMatrix ℝ) d =
      ∑ t : Fin T, (X (σ (nextMod t)) d - X (σ t) d) ^ 2 := by
  simp [patternNonSmoothness_def, Matrix.permMatrix_mulVec]

/-- Expected Euclidean non-smoothness $\mathbb{E}_W[S](W, P) = \sum_{d=1}^D W_d S_d$. -/
def expectedNonSmoothness {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ∑ d : Fin D, W d * patternNonSmoothness X Δ P d

/-- Definitional expansion of `expectedNonSmoothness`. -/
lemma expectedNonSmoothness_def {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (W : Fin D → ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    expectedNonSmoothness X Δ W P = ∑ d : Fin D, W d * patternNonSmoothness X Δ P d := by
  rfl

/-- Shannon entropy regularization term $\epsilon \sum_{d=1}^D W_d \log W_d$. -/
noncomputable def shannonEntropyTerm {D : ℕ} (ε : ℝ) (W : Fin D → ℝ) : ℝ :=
  ε * ∑ d : Fin D, W d * Real.log (W d)

/-- Definitional expansion of `shannonEntropyTerm`. -/
lemma shannonEntropyTerm_def {D : ℕ} (ε : ℝ) (W : Fin D → ℝ) :
    shannonEntropyTerm ε W = ε * ∑ d : Fin D, W d * Real.log (W d) := by
  rfl

/-- The entropy-regularized minimization functional $F^\epsilon_W[S^\epsilon](W, P)$ of
equation `(2)` in `arXiv:2306.10287v1`. -/
noncomputable def entropicRegularizedFunctional {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (W : Fin D → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  expectedNonSmoothness X Δ W P + shannonEntropyTerm ε W

/-- Definitional expansion of `entropicRegularizedFunctional`. -/
lemma entropicRegularizedFunctional_def {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (W : Fin D → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) :
    entropicRegularizedFunctional X Δ ε W P =
      expectedNonSmoothness X Δ W P + shannonEntropyTerm ε W := by
  rfl

/-- Global optimality predicate `IsJointMinimizer X Δ ε W* P*` stating that `(W*, P*)` belongs to
$\mathbb{P}^{(D)} \times \mathbb{P}^{(T \times T)}$ and minimizes $F^\epsilon_W[S^\epsilon](W, P)$
over all feasible pairs $(W, P) \in \mathbb{P}^{(D)} \times \mathbb{P}^{(T \times T)}$. -/
def IsJointMinimizer {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (W_opt : Fin D → ℝ)
    (P_opt : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  isProbSimplex W_opt ∧ isPermutationMatrix P_opt ∧
    ∀ W P, isProbSimplex W → isPermutationMatrix P →
      entropicRegularizedFunctional X Δ ε W_opt P_opt ≤
        entropicRegularizedFunctional X Δ ε W P

/-- Unfolding equivalence for `IsJointMinimizer`. -/
@[simp]
lemma isJointMinimizer_iff {T D : ℕ} (X : Matrix (Fin T) (Fin D) ℝ)
    (Δ : Matrix (Fin T) (Fin T) ℝ) (ε : ℝ) (W_opt : Fin D → ℝ)
    (P_opt : Matrix (Fin T) (Fin T) ℝ) :
    IsJointMinimizer X Δ ε W_opt P_opt ↔
      isProbSimplex W_opt ∧ isPermutationMatrix P_opt ∧
        ∀ W P, isProbSimplex W → isPermutationMatrix P →
          entropicRegularizedFunctional X Δ ε W_opt P_opt ≤
            entropicRegularizedFunctional X Δ ε W P := by
  rfl

end Papers.arxiv_2306_10287
