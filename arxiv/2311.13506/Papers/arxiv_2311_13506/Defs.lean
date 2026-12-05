module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Weighted Coupled Cell Networks, Coalescence, and Diffusive Admissible Systems

Core definitions and Section 2 results for weighted uniform coupled cell networks, network
coalescence, feedforward coalescence networks (FFCNs), diffusive input-additive admissible
systems, linearizations at the origin, and local equilibrium/bifurcation branches.

## Main declarations

- `couplingGraph`, `IsConnectedNetwork`, `valencyMatrix`, `IsRegular`, `IsRegularOfValency`:
  network connectivity, diagonal input valency matrix `D_N`, and regularity (reusing
  `Matrix.outWeight` and `Matrix.outLaplacian`).
- `coalesceMatrix`, `HasFeedforwardStructure`, `IsFFCN`, `initSubmatrix`, `dropFirstSubmatrix`,
  `firstCol`, `joinVec`: matrix and vector block algebra for coalescing two networks along the
  last cell of `N₁` and first cell of `N₂`, feedforward layer partitions
  (`IsFFCN.hasFeedforwardStructure`), and the FFCN Laplacian block form
  `coalesceMatrix_outLaplacian_eq_fromBlocks`.
- `admissibleSystem`, `IsDiffusive`, `fullSynchronySubspace`: input-additive ODE vector fields,
  full-synchrony invariance characterization (`invariant_fullSynchronySubspace_iff`), coalescence
  decomposition (`admissibleSystem_coalesce`), and origin Jacobian formulas (`jacobianAtOrigin_eq`,
  `jacobianAtOrigin_of_isRegularOfValency`, `jacobianAtOrigin_of_diffusive`).
- `eigenvector_coalescence_of_zero_left`, `eigenvector_coalescence_of_zero_right`:
  non-interacting eigenvector lifts for general coalescence Jacobians.
- `IsBranchDomain`, `IsEquilibriumBranch`, `IsBifurcationBranch`: local equilibrium and
  bifurcation branch predicates.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 2):
- Section 2 definitions (L319–349): `couplingGraph`, `IsConnectedNetwork`, `valencyMatrix`,
  `IsRegular`, `IsRegularOfValency`, and `Matrix.outLaplacian`.
- `\label{def:coalescence}`, FFCN definition (L353–482):
  `coalesceMatrix`, `IsFFCN`, `coalesceMatrix_block_form`.
- `\label{eq:systemglobal}`, `\label{rem:admcolsys}` (L488–506):
  `admissibleSystem`, `admissibleSystem_coalesce`.
- `\label{prop:Jac}` (L542–574): `jacobianAtOrigin_eq`, `jacobianAtOrigin_of_isRegularOfValency`,
  `jacobianAtOrigin_of_diffusive`, `rootMultiplicity_charpoly_affine_eq`,
  `charpoly_roots_complex_affine_eq`.
- Branch definitions (L579–580): `IsBranchDomain`, `IsEquilibriumBranch`, `IsBifurcationBranch`.
- `\label{Eq:block_formJ}`, `\label{prop:eigevaluenoninter}` (L616–673): `coalesceJacobianMatrix`,
  `eigenvector_coalescence_of_zero_left`, `eigenvector_coalescence_of_zero_right`.
- `\label{rem:fullsysinv}` (L712–721): `fullSynchronySubspace`,
  `invariant_fullSynchronySubspace_iff`, `isDiffusive_deriv_add_eq_zero`.
- `\label{eq:block_L}` (L751–761): `isFFCN_iff_firstRow_outLaplacian_eq_zero`,
  `coalesceMatrix_outLaplacian_eq_fromBlocks`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Polynomial
open scoped Topology

/-! ### Weighted networks, connectivity, valency, and regularity -/

section NetworkBasics

variable {V : Type*}

/-- The undirected coupling graph of a weighted network `W`, connecting distinct cells `u ≠ v`
whenever `W u v ≠ 0` or `W v u ≠ 0`. -/
def couplingGraph (W : Matrix V V ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v ↦ W u v ≠ 0 ∨ W v u ≠ 0

lemma couplingGraph_def (W : Matrix V V ℝ) :
    couplingGraph W = SimpleGraph.fromRel (fun u v ↦ W u v ≠ 0 ∨ W v u ≠ 0) := rfl

@[simp, grind =] theorem couplingGraph_adj (W : Matrix V V ℝ) (u v : V) :
    (couplingGraph W).Adj u v ↔ u ≠ v ∧ (W u v ≠ 0 ∨ W v u ≠ 0) := by
  simp [couplingGraph, SimpleGraph.fromRel_adj, or_comm]

/-- A weighted network `W` is connected if its undirected coupling graph is connected. -/
def IsConnectedNetwork (W : Matrix V V ℝ) : Prop := (couplingGraph W).Connected

lemma isConnectedNetwork_def (W : Matrix V V ℝ) :
    IsConnectedNetwork W ↔ (couplingGraph W).Connected := Iff.rfl

@[simp, grind =] theorem isConnectedNetwork_iff {W : Matrix V V ℝ} :
    IsConnectedNetwork W ↔ (couplingGraph W).Connected := Iff.rfl

/-- The diagonal input-valency matrix `D_N = diag(v(i))` of a finite weighted network `W`. -/
def valencyMatrix [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal W.outWeight

lemma valencyMatrix_def [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    valencyMatrix W = Matrix.diagonal W.outWeight := rfl

@[simp, grind =] theorem valencyMatrix_apply [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (i j : V) : valencyMatrix W i j = if i = j then W.outWeight i else 0 := by
  simp [valencyMatrix, diagonal_apply]

theorem outLaplacian_eq_valencyMatrix_sub [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    W.outLaplacian = valencyMatrix W - W := rfl

/-- A weighted network `W` is regular if every cell has the same input valency. -/
def IsRegular [Fintype V] (W : Matrix V V ℝ) : Prop :=
  ∀ i j : V, W.outWeight i = W.outWeight j

lemma isRegular_def [Fintype V] (W : Matrix V V ℝ) :
    IsRegular W ↔ ∀ i j : V, W.outWeight i = W.outWeight j := Iff.rfl

@[grind =] theorem isRegular_iff [Fintype V] {W : Matrix V V ℝ} :
    IsRegular W ↔ ∀ i j : V, W.outWeight i = W.outWeight j := Iff.rfl

/-- A weighted network `W` is regular of valency `v` if every cell has input valency `v`. -/
def IsRegularOfValency [Fintype V] (W : Matrix V V ℝ) (v : ℝ) : Prop :=
  ∀ i : V, W.outWeight i = v

lemma isRegularOfValency_def [Fintype V] (W : Matrix V V ℝ) (v : ℝ) :
    IsRegularOfValency W v ↔ ∀ i : V, W.outWeight i = v := Iff.rfl

@[grind =] theorem isRegularOfValency_iff [Fintype V] {W : Matrix V V ℝ} {v : ℝ} :
    IsRegularOfValency W v ↔ ∀ i : V, W.outWeight i = v := Iff.rfl

theorem IsRegularOfValency.isRegular [Fintype V] {W : Matrix V V ℝ} {v : ℝ}
    (hW : IsRegularOfValency W v) : IsRegular W := fun i j ↦ (hW i).trans (hW j).symm

theorem isRegular_iff_exists_valency [Fintype V] [Nonempty V] {W : Matrix V V ℝ} :
    IsRegular W ↔ ∃ v : ℝ, IsRegularOfValency W v :=
  ⟨fun h ↦ ⟨W.outWeight (Classical.arbitrary V), fun i ↦ h i _⟩, fun ⟨_, hv⟩ ↦ hv.isRegular⟩

theorem IsRegularOfValency.valencyMatrix_eq [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    {v : ℝ} (hW : IsRegularOfValency W v) : valencyMatrix W = v • (1 : Matrix V V ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hW i]
  · simp [hij]

end NetworkBasics

/-! ### Submatrix extractors, coalescence, and feedforward coalescence networks -/

section Submatrices

/-- Top-left `(m × m)` principal submatrix obtained by removing the last row and column. -/
def initSubmatrix {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A.submatrix Fin.castSucc Fin.castSucc

lemma initSubmatrix_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    initSubmatrix A = A.submatrix Fin.castSucc Fin.castSucc := rfl

@[simp, grind =] theorem initSubmatrix_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin m) : initSubmatrix A i j = A i.castSucc j.castSucc := rfl

/-- Last column (excluding the last row) of a `(m + 1) × (m + 1)` matrix. -/
def lastCol {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun i ↦ A i.castSucc (Fin.last m)

lemma lastCol_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    lastCol A = fun i ↦ A i.castSucc (Fin.last m) := rfl

@[simp, grind =] theorem lastCol_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin m) : lastCol A i = A i.castSucc (Fin.last m) := rfl

/-- Last row (excluding the last column) of a `(m + 1) × (m + 1)` matrix. -/
def lastRow {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun j ↦ A (Fin.last m) j.castSucc

lemma lastRow_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    lastRow A = fun j ↦ A (Fin.last m) j.castSucc := rfl

@[simp, grind =] theorem lastRow_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (j : Fin m) : lastRow A j = A (Fin.last m) j.castSucc := rfl

/-- Bottom-right `(m × m)` principal submatrix (`\underline{\overline{A}}`) obtained by removing
the first row and first column. -/
def dropFirstSubmatrix {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A.submatrix Fin.succ Fin.succ

lemma dropFirstSubmatrix_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    dropFirstSubmatrix A = A.submatrix Fin.succ Fin.succ := rfl

@[simp, grind =] theorem dropFirstSubmatrix_apply {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin m) :
    dropFirstSubmatrix A i j = A i.succ j.succ := rfl

/-- First column excluding the first row (`A^c`) of a `(m + 1) × (m + 1)` matrix. -/
def firstCol {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun i ↦ A i.succ 0

lemma firstCol_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    firstCol A = fun i ↦ A i.succ 0 := rfl

@[simp, grind =] theorem firstCol_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin m) : firstCol A i = A i.succ 0 := rfl

/-- First row excluding the first column (`A_c`) of a `(m + 1) × (m + 1)` matrix. -/
def firstRow {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun j ↦ A 0 j.succ

lemma firstRow_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    firstRow A = fun j ↦ A 0 j.succ := rfl

@[simp, grind =] theorem firstRow_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (j : Fin m) : firstRow A j = A 0 j.succ := rfl

/-- Matrix `\overline{A}` obtained by dropping the first row of `A`. -/
def dropFirstRow {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin (m + 1)) ℝ :=
  A.submatrix Fin.succ id

lemma dropFirstRow_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    dropFirstRow A = A.submatrix Fin.succ id := rfl

@[simp, grind =] theorem dropFirstRow_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin m) (j : Fin (m + 1)) : dropFirstRow A i j = A i.succ j := rfl

@[simp] theorem dropFirstSubmatrix_add {m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    dropFirstSubmatrix (A + B) = dropFirstSubmatrix A + dropFirstSubmatrix B := rfl

@[simp] theorem dropFirstSubmatrix_sub {m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    dropFirstSubmatrix (A - B) = dropFirstSubmatrix A - dropFirstSubmatrix B := rfl

@[simp] theorem dropFirstSubmatrix_smul {m : ℕ} (c : ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    dropFirstSubmatrix (c • A) = c • dropFirstSubmatrix A := rfl

@[simp] theorem dropFirstSubmatrix_one {m : ℕ} :
    dropFirstSubmatrix (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

@[simp] theorem dropFirstSubmatrix_diagonal {m : ℕ} (d : Fin (m + 1) → ℝ) :
    dropFirstSubmatrix (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ d i.succ) := by
  ext i j; simp [Matrix.diagonal_apply]

theorem dropFirstSubmatrix_scalar {m : ℕ} (c : ℝ) :
    dropFirstSubmatrix (Matrix.scalar (Fin (m + 1)) c) = Matrix.scalar (Fin m) c := by
  ext i j; simp [Matrix.diagonal_apply]

@[simp] theorem firstCol_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    firstCol (c • A) = c • firstCol A := rfl

@[simp] theorem firstCol_add {m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    firstCol (A + B) = firstCol A + firstCol B := rfl

@[simp] theorem firstCol_sub {m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    firstCol (A - B) = firstCol A - firstCol B := rfl

@[simp] theorem firstCol_one {m : ℕ} :
    firstCol (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 0 := by
  ext i; simp [Fin.succ_ne_zero]

@[simp] theorem firstCol_diagonal {m : ℕ} (d : Fin (m + 1) → ℝ) :
    firstCol (Matrix.diagonal d) = 0 := by
  ext i; simp [Fin.succ_ne_zero]

theorem firstCol_scalar {m : ℕ} (c : ℝ) :
    firstCol (Matrix.scalar (Fin (m + 1)) c) = 0 := by
  ext i; simp [Fin.succ_ne_zero]

end Submatrices

section Coalescence

/-- Vector concatenation `(v₁, c, v₂) ∈ ℝ^{m₁} × ℝ × ℝ^{m₂} ↦ ℝ^{m₁ + 1 + m₂}` ordered with
the coalescence cell `c` between `v₁` and `v₂`. -/
def joinVec {m₁ m₂ : ℕ} (v₁ : Fin m₁ → ℝ) (c : ℝ) (v₂ : Fin m₂ → ℝ) :
    Fin (m₁ + 1 + m₂) → ℝ :=
  Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) v₁ c) v₂ ∘ finSumFinEquiv.symm

lemma joinVec_def {m₁ m₂ : ℕ} (v₁ : Fin m₁ → ℝ) (c : ℝ) (v₂ : Fin m₂ → ℝ) :
    joinVec v₁ c v₂ = Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) v₁ c) v₂ ∘ finSumFinEquiv.symm := rfl

@[simp, grind =] theorem joinVec_castAdd {m₁ m₂ : ℕ} (v₁ : Fin m₁ → ℝ) (c : ℝ)
    (v₂ : Fin m₂ → ℝ) (i : Fin (m₁ + 1)) :
    joinVec v₁ c v₂ (Fin.castAdd m₂ i) = Fin.snoc (α := fun _ ↦ ℝ) v₁ c i := by
  change (Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) v₁ c) v₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
  simp

@[simp, grind =] theorem joinVec_natAdd {m₁ m₂ : ℕ} (v₁ : Fin m₁ → ℝ) (c : ℝ)
    (v₂ : Fin m₂ → ℝ) (j : Fin m₂) :
    joinVec v₁ c v₂ (Fin.natAdd (m₁ + 1) j) = v₂ j := by
  change (Sum.elim (Fin.snoc (α := fun _ ↦ ℝ) v₁ c) v₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp

@[simp] theorem joinVec_zero {m₁ m₂ : ℕ} :
    joinVec (0 : Fin m₁ → ℝ) 0 (0 : Fin m₂ → ℝ) = 0 := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, joinVec_castAdd, Pi.zero_apply]
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  · simp [finSumFinEquiv_apply_right]

@[simp] theorem joinVec_add {m₁ m₂ : ℕ} (u₁ v₁ : Fin m₁ → ℝ) (c d : ℝ) (u₂ v₂ : Fin m₂ → ℝ) :
    joinVec (u₁ + v₁) (c + d) (u₂ + v₂) = joinVec u₁ c u₂ + joinVec v₁ d v₂ := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, Pi.add_apply, joinVec_castAdd, joinVec_castAdd, joinVec_castAdd]
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  · simp [finSumFinEquiv_apply_right]

@[simp] theorem joinVec_smul {m₁ m₂ : ℕ} (a : ℝ) (v₁ : Fin m₁ → ℝ) (c : ℝ) (v₂ : Fin m₂ → ℝ) :
    joinVec (a • v₁) (a * c) (a • v₂) = a • joinVec v₁ c v₂ := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, Pi.smul_apply, joinVec_castAdd, joinVec_castAdd, smul_eq_mul]
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  · simp [finSumFinEquiv_apply_right]

theorem joinVec_inj {m₁ m₂ : ℕ} {u₁ v₁ : Fin m₁ → ℝ} {c d : ℝ} {u₂ v₂ : Fin m₂ → ℝ}
    (h : joinVec u₁ c u₂ = joinVec v₁ d v₂) : u₁ = v₁ ∧ c = d ∧ u₂ = v₂ := by
  refine ⟨funext fun p ↦ ?_, ?_, funext fun j ↦ ?_⟩
  · simpa using congrFun h (Fin.castAdd m₂ p.castSucc)
  · simpa using congrFun h (Fin.castAdd m₂ (Fin.last m₁))
  · simpa using congrFun h (Fin.natAdd (m₁ + 1) j)

@[simp] theorem joinVec_eq_zero_iff {m₁ m₂ : ℕ} {v₁ : Fin m₁ → ℝ} {c : ℝ} {v₂ : Fin m₂ → ℝ} :
    joinVec v₁ c v₂ = 0 ↔ v₁ = 0 ∧ c = 0 ∧ v₂ = 0 := by
  rw [← joinVec_zero (m₁ := m₁) (m₂ := m₂)]
  exact ⟨joinVec_inj, fun ⟨h1, hc, h2⟩ ↦ by subst h1 hc h2; rfl⟩

/-- Every vector `x : Fin (m₁ + 1 + m₂) → ℝ` splits uniquely as `joinVec` of its three blocks. -/
theorem eq_joinVec {m₁ m₂ : ℕ} (x : Fin (m₁ + 1 + m₂) → ℝ) :
    x = joinVec (Fin.init (x ∘ Fin.castAdd m₂)) (x (Fin.castAdd m₂ (Fin.last m₁)))
      (x ∘ Fin.natAdd (m₁ + 1)) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, joinVec_castAdd]
    exact Fin.lastCases (by simp) (fun p ↦ by simp [Fin.init_def]) i
  · simp [finSumFinEquiv_apply_right]

/-- The block-matrix representation on `Fin (m₁ + 1) ⊕ Fin m₂` of coalescing `W₁` and `W₂` by
merging the last cell of `N₁` (`Fin.last m₁`) with the first cell of `N₂` (`0`). -/
def coalesceBlockMatrix {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    Matrix (Fin (m₁ + 1) ⊕ Fin m₂) (Fin (m₁ + 1) ⊕ Fin m₂) ℝ :=
  Matrix.fromBlocks
    (W₁ + Matrix.single (Fin.last m₁) (Fin.last m₁) (W₂ 0 0))
    (Matrix.of fun i j ↦ if i = Fin.last m₁ then W₂ 0 j.succ else 0)
    (Matrix.of fun i j ↦ if j = Fin.last m₁ then W₂ i.succ 0 else 0)
    (dropFirstSubmatrix W₂)

/-- The weighted adjacency matrix `W_{N₁ ∘ N₂}` obtained by coalescing `W₁` and `W₂` at the last
cell of `N₁` and the first cell of `N₂`. -/
def coalesceMatrix {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    Matrix (Fin (m₁ + 1 + m₂)) (Fin (m₁ + 1 + m₂)) ℝ :=
  (coalesceBlockMatrix W₁ W₂).reindex finSumFinEquiv finSumFinEquiv

lemma coalesceMatrix_def {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    coalesceMatrix W₁ W₂ = (coalesceBlockMatrix W₁ W₂).reindex finSumFinEquiv finSumFinEquiv :=
  rfl

@[simp, grind =] theorem coalesceMatrix_submatrix_finSumFinEquiv {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    (coalesceMatrix W₁ W₂).submatrix finSumFinEquiv finSumFinEquiv =
      coalesceBlockMatrix W₁ W₂ := by
  ext (i | i) (j | j) <;> simp [coalesceMatrix]

theorem coalesceMatrix_reindex_symm {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    (coalesceMatrix W₁ W₂).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      coalesceBlockMatrix W₁ W₂ := by
  ext (i | i) (j | j) <;> simp [coalesceMatrix]

@[simp, grind =] theorem coalesceMatrix_castAdd_castAdd {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (i j : Fin (m₁ + 1)) :
    coalesceMatrix W₁ W₂ (Fin.castAdd m₂ i) (Fin.castAdd m₂ j) =
      W₁ i j + if i = Fin.last m₁ ∧ j = Fin.last m₁ then W₂ 0 0 else 0 := by
  change (coalesceBlockMatrix W₁ W₂) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp only [Equiv.symm_apply_apply, coalesceBlockMatrix, fromBlocks_apply₁₁, Matrix.add_apply,
    Matrix.single_apply, eq_comm]

@[simp, grind =] theorem coalesceMatrix_castAdd_natAdd {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (i : Fin (m₁ + 1)) (j : Fin m₂) :
    coalesceMatrix W₁ W₂ (Fin.castAdd m₂ i) (Fin.natAdd (m₁ + 1) j) =
      if i = Fin.last m₁ then W₂ 0 j.succ else 0 := by
  change (coalesceBlockMatrix W₁ W₂) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp [coalesceBlockMatrix]

@[simp, grind =] theorem coalesceMatrix_natAdd_castAdd {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (i : Fin m₂) (j : Fin (m₁ + 1)) :
    coalesceMatrix W₁ W₂ (Fin.natAdd (m₁ + 1) i) (Fin.castAdd m₂ j) =
      if j = Fin.last m₁ then W₂ i.succ 0 else 0 := by
  change (coalesceBlockMatrix W₁ W₂) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp [coalesceBlockMatrix]

@[simp, grind =] theorem coalesceMatrix_natAdd_natAdd {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (i j : Fin m₂) :
    coalesceMatrix W₁ W₂ (Fin.natAdd (m₁ + 1) i) (Fin.natAdd (m₁ + 1) j) = W₂ i.succ j.succ := by
  change (coalesceBlockMatrix W₁ W₂) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp [coalesceBlockMatrix]

@[simp] theorem coalesceMatrix_outWeight_castAdd {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (i : Fin (m₁ + 1)) :
    (coalesceMatrix W₁ W₂).outWeight (Fin.castAdd m₂ i) =
      W₁.outWeight i + if i = Fin.last m₁ then W₂.outWeight 0 else 0 := by
  rw [Matrix.outWeight_def, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, coalesceMatrix_castAdd_castAdd,
    coalesceMatrix_castAdd_natAdd, Finset.sum_add_distrib]
  by_cases hi : i = Fin.last m₁
  · subst hi
    simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    have hW2 : W₂.outWeight 0 = W₂ 0 0 + ∑ j : Fin m₂, W₂ 0 j.succ := by
      rw [Matrix.outWeight_def, Fin.sum_univ_succ]
    rw [hW2, ← Matrix.outWeight_def]; ring
  · simp [hi, Matrix.outWeight_def]

@[simp] theorem coalesceMatrix_outWeight_natAdd {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (i : Fin m₂) :
    (coalesceMatrix W₁ W₂).outWeight (Fin.natAdd (m₁ + 1) i) = W₂.outWeight i.succ := by
  rw [Matrix.outWeight_def, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, coalesceMatrix_natAdd_castAdd,
    coalesceMatrix_natAdd_natAdd]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.outWeight_def, Fin.sum_univ_succ]

private lemma castAdd_ne_natAdd {m₁ m₂ : ℕ} (i : Fin (m₁ + 1)) (j : Fin m₂) :
    Fin.castAdd m₂ i ≠ Fin.natAdd (m₁ + 1) j := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

/-- Block structure of the coalescence weighted Laplacian matrix. -/
theorem coalesceMatrix_block_form {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    (coalesceMatrix W₁ W₂).outLaplacian.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks
        (W₁.outLaplacian + Matrix.single (Fin.last m₁) (Fin.last m₁) (W₂.outLaplacian 0 0))
        (Matrix.of fun i j ↦ if i = Fin.last m₁ then W₂.outLaplacian 0 j.succ else 0)
        (Matrix.of fun i j ↦ if j = Fin.last m₁ then W₂.outLaplacian i.succ 0 else 0)
        (dropFirstSubmatrix W₂.outLaplacian) := by
  ext (i | i) (j | j)
  · simp only [reindex_apply, submatrix_apply, finSumFinEquiv.symm_symm,
      finSumFinEquiv_apply_left, Matrix.outLaplacian_apply, coalesceMatrix_outWeight_castAdd,
      coalesceMatrix_castAdd_castAdd, fromBlocks_apply₁₁, Matrix.add_apply, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = Fin.last m₁
      · simp [hi]; ring
      · simp [hi, Ne.symm]
    · by_cases hi : i = Fin.last m₁
      · have hj : j ≠ Fin.last m₁ := fun h ↦ hij (hi.trans h.symm)
        simp [hi, hj, Ne.symm]
      · simp [hij, hi, Ne.symm]
  · simp only [reindex_apply, submatrix_apply, finSumFinEquiv.symm_symm,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.outLaplacian_apply,
      coalesceMatrix_castAdd_natAdd, fromBlocks_apply₁₂, Matrix.of_apply,
      ite_eq_right_iff.mpr (fun h ↦ (castAdd_ne_natAdd i j h).elim),
      ite_eq_right_iff.mpr (fun h ↦ ((Fin.succ_ne_zero j).symm h).elim)]
    split_ifs <;> simp
  · simp only [reindex_apply, submatrix_apply, finSumFinEquiv.symm_symm,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.outLaplacian_apply,
      coalesceMatrix_natAdd_castAdd, fromBlocks_apply₂₁, Matrix.of_apply,
      ite_eq_right_iff.mpr (fun h ↦ ((castAdd_ne_natAdd j i).symm h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero i h).elim)]
    split_ifs <;> simp
  · simp [Matrix.outLaplacian_apply]

/-- A network `W` has a **feedforward structure** if its cells can be partitioned into an ordered
sequence of `k` nonempty layers (`Function.Surjective layer`) such that each cell only receives
edges from its own layer or the immediately preceding layer. -/
def HasFeedforwardStructure {V : Type*} (W : Matrix V V ℝ) : Prop :=
  ∃ (k : ℕ) (layer : V → Fin k), Function.Surjective layer ∧
    ∀ i j : V, W i j ≠ 0 → (layer i : ℕ) = (layer j : ℕ) ∨ (layer i : ℕ) = (layer j : ℕ) + 1

lemma hasFeedforwardStructure_def {V : Type*} (W : Matrix V V ℝ) :
    HasFeedforwardStructure W ↔ ∃ (k : ℕ) (layer : V → Fin k), Function.Surjective layer ∧
      ∀ i j : V, W i j ≠ 0 → (layer i : ℕ) = (layer j : ℕ) ∨ (layer i : ℕ) = (layer j : ℕ) + 1 :=
  Iff.rfl

/-- A coalescence `N₁ ∘ N₂` is a **feedforward coalescence network (FFCN)** if the coalescence cell
`0` of `N₂` receives no inputs from the other cells of `N₂`. -/
def IsFFCN {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) : Prop :=
  ∀ j : Fin m₂, W₂ 0 j.succ = 0

lemma isFFCN_def {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    IsFFCN W₂ ↔ ∀ j : Fin m₂, W₂ 0 j.succ = 0 := Iff.rfl

@[simp, grind =] theorem isFFCN_iff {m₂ : ℕ} {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} :
    IsFFCN W₂ ↔ ∀ j : Fin m₂, W₂ 0 j.succ = 0 := Iff.rfl

/-- Every feedforward coalescence network `N₁ ∘ N₂` has a feedforward structure, partitioned into
`N₁` (layer `0`) and `N₂ \ {c}` (layer `1`, when `0 < m₂`). -/
theorem IsFFCN.hasFeedforwardStructure {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂) :
    HasFeedforwardStructure (coalesceMatrix W₁ W₂) := by
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · refine ⟨1, fun _ ↦ 0, fun y ↦ ⟨0, Subsingleton.elim _ y⟩, fun _ _ _ ↦ .inl rfl⟩
  · let layer : Fin (m₁ + 1 + m₂) → Fin 2 :=
      Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) ∘ finSumFinEquiv.symm
    refine ⟨2, layer, fun y ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases y with ⟨_ | ⟨_ | _, hy⟩, hy⟩
      · refine ⟨finSumFinEquiv (.inl 0), ?_⟩
        dsimp only [layer, Function.comp_apply]; rw [finSumFinEquiv.symm_apply_apply]; rfl
      · refine ⟨finSumFinEquiv (.inr ⟨0, hm₂⟩), ?_⟩
        dsimp only [layer, Function.comp_apply]; rw [finSumFinEquiv.symm_apply_apply]; rfl
      · omega
    · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b
      · exact .inl (by simp [layer])
      · exfalso; apply hab
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, coalesceMatrix_castAdd_natAdd]
        split_ifs with hi
        · exact hff j
        · rfl
      · exact .inr (by simp [layer])
      · exact .inl (by simp [layer])

/-- A coalescence network `N₁ ∘ N₂` is an FFCN iff the first row of `L_{N₂}` is zero. -/
theorem isFFCN_iff_firstRow_outLaplacian_eq_zero {m₂ : ℕ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} :
    IsFFCN W₂ ↔ ∀ j : Fin (m₂ + 1), W₂.outLaplacian 0 j = 0 := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun k _ ↦ h k]
    · simp [Matrix.outLaplacian_apply, (Fin.succ_ne_zero k).symm, h k]
  · simpa [Matrix.outLaplacian_apply, (Fin.succ_ne_zero j).symm] using h j.succ

/-- Block lower-triangular decomposition of the Laplacian of a feedforward
coalescence network `N₁ ∘ N₂`. -/
theorem coalesceMatrix_outLaplacian_eq_fromBlocks {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂) :
    (coalesceMatrix W₁ W₂).outLaplacian.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks W₁.outLaplacian 0
        (Matrix.of fun i j ↦ if j = Fin.last m₁ then W₂.outLaplacian i.succ 0 else 0)
        (dropFirstSubmatrix W₂.outLaplacian) := by
  have hrow := isFFCN_iff_firstRow_outLaplacian_eq_zero.mp hff
  rw [coalesceMatrix_block_form]
  congr 1
  · ext i j; simp only [Matrix.add_apply, Matrix.single_apply, hrow 0]; split_ifs <;> simp
  · ext i j; change (if i = Fin.last m₁ then W₂.outLaplacian 0 j.succ else 0) = 0; split_ifs
    · exact hrow j.succ
    · rfl

/-- Coalescing two connected networks yields a connected network. -/
theorem isConnectedNetwork_coalesceMatrix {m₁ m₂ : ℕ}
    {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (h₁ : IsConnectedNetwork W₁) (h₂ : IsConnectedNetwork W₂) :
    IsConnectedNetwork (coalesceMatrix W₁ W₂) := by
  refine ⟨fun u v ↦ ?_⟩
  have hleft : ∀ a b : Fin (m₁ + 1),
      (couplingGraph (coalesceMatrix W₁ W₂)).Reachable (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) := by
    intro a b
    induction (h₁.preconnected a b) with | _ w =>
    induction w with
    | nil => exact .refl _
    | @cons x y z hxy _ ih =>
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
      rw [couplingGraph_adj] at hxy ⊢
      refine ⟨fun h ↦ hxy.1 (Fin.castAdd_injective (m₁ + 1) m₂ h), ?_⟩
      have hne1 : ¬(x = Fin.last m₁ ∧ y = Fin.last m₁) := fun hc ↦ hxy.1 (hc.1.trans hc.2.symm)
      have hne2 : ¬(y = Fin.last m₁ ∧ x = Fin.last m₁) := fun hc ↦ hxy.1 (hc.2.trans hc.1.symm)
      simpa [hne1, hne2] using hxy.2
  let f : Fin (m₂ + 1) → Fin (m₁ + 1 + m₂) :=
    Fin.cases (Fin.castAdd m₂ (Fin.last m₁)) (Fin.natAdd (m₁ + 1))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ y' =>
        have hv := congrArg Fin.val hxy
        simp only [f, Fin.cases_zero, Fin.cases_succ, Fin.val_castAdd, Fin.val_last,
          Fin.val_natAdd] at hv
        omega
    | succ x' =>
      cases y using Fin.cases with
      | zero =>
        have hv := congrArg Fin.val hxy
        simp only [f, Fin.cases_zero, Fin.cases_succ, Fin.val_castAdd, Fin.val_last,
          Fin.val_natAdd] at hv
        omega
      | succ y' =>
        simp only [f, Fin.cases_succ] at hxy
        exact congrArg Fin.succ (Fin.natAdd_injective _ _ hxy)
  have hadj_f : ∀ a b : Fin (m₂ + 1), (couplingGraph W₂).Adj a b →
      (couplingGraph (coalesceMatrix W₁ W₂)).Adj (f a) (f b) := by
    intro a b hab
    rw [couplingGraph_adj] at hab ⊢
    refine ⟨hf_inj.ne hab.1, ?_⟩
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hab.1 rfl).elim
    · simpa [f] using hab.2
    · simpa [f] using hab.2
    · simpa [f] using hab.2
  have hright : ∀ a b : Fin (m₂ + 1),
      (couplingGraph (coalesceMatrix W₁ W₂)).Reachable (f a) (f b) := fun a b ↦ by
    induction (h₂.preconnected a b) with | _ w =>
    induction w with
    | nil => exact .refl _
    | @cons x y z hxy _ ih => exact (hadj_f x y hxy).reachable.trans ih
  have hc : ∀ x : Fin (m₁ + 1 + m₂),
      (couplingGraph (coalesceMatrix W₁ W₂)).Reachable
        (Fin.castAdd m₂ (Fin.last m₁)) x := fun x ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x
    · exact hleft (Fin.last m₁) i
    · simpa [f, finSumFinEquiv_apply_right] using hright 0 j.succ
  exact (hc u).symm.trans (hc v)

end Coalescence

/-! ### Non-interacting eigenvectors of general coalescence Jacobians -/

section NonInteractingEigenvectors

/-- The block matrix of the Jacobian of an admissible system for a
coalescence network `N₁ ∘ N₂` when `J₁`, `J₂` are the component Jacobians and `g₀` is the internal
cell derivative. -/
def coalesceJacobianMatrix {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ : ℝ) :
    Matrix (Fin (m₁ + 1 + m₂)) (Fin (m₁ + 1 + m₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv <|
    Matrix.fromBlocks
      (J₁ + Matrix.single (Fin.last m₁) (Fin.last m₁) (J₂ 0 0 - g₀))
      (Matrix.of fun i j ↦ if i = Fin.last m₁ then J₂ 0 j.succ else 0)
      (Matrix.of fun i j ↦ if j = Fin.last m₁ then J₂ i.succ 0 else 0)
      (dropFirstSubmatrix J₂)

lemma coalesceJacobianMatrix_def {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ : ℝ) :
    coalesceJacobianMatrix J₁ J₂ g₀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (J₁ + Matrix.single (Fin.last m₁) (Fin.last m₁) (J₂ 0 0 - g₀))
          (Matrix.of fun i j ↦ if i = Fin.last m₁ then J₂ 0 j.succ else 0)
          (Matrix.of fun i j ↦ if j = Fin.last m₁ then J₂ i.succ 0 else 0)
          (dropFirstSubmatrix J₂)) := rfl

@[simp, grind =] theorem coalesceJacobianMatrix_castAdd_castAdd {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ : ℝ) (i j : Fin (m₁ + 1)) :
    coalesceJacobianMatrix J₁ J₂ g₀ (Fin.castAdd m₂ i) (Fin.castAdd m₂ j) =
      J₁ i j + if i = Fin.last m₁ ∧ j = Fin.last m₁ then J₂ 0 0 - g₀ else 0 := by
  change Matrix.fromBlocks (J₁ + Matrix.single (Fin.last m₁) (Fin.last m₁) (J₂ 0 0 - g₀))
    (Matrix.of fun i j ↦ if i = Fin.last m₁ then J₂ 0 j.succ else 0)
    (Matrix.of fun i j ↦ if j = Fin.last m₁ then J₂ i.succ 0 else 0) (dropFirstSubmatrix J₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp only [Equiv.symm_apply_apply, fromBlocks_apply₁₁, Matrix.add_apply, Matrix.single_apply,
    eq_comm]

@[simp, grind =] theorem coalesceJacobianMatrix_castAdd_natAdd {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ : ℝ) (i : Fin (m₁ + 1)) (j : Fin m₂) :
    coalesceJacobianMatrix J₁ J₂ g₀ (Fin.castAdd m₂ i) (Fin.natAdd (m₁ + 1) j) =
      if i = Fin.last m₁ then J₂ 0 j.succ else 0 := by
  change Matrix.fromBlocks (J₁ + Matrix.single (Fin.last m₁) (Fin.last m₁) (J₂ 0 0 - g₀))
    (Matrix.of fun i j ↦ if i = Fin.last m₁ then J₂ 0 j.succ else 0)
    (Matrix.of fun i j ↦ if j = Fin.last m₁ then J₂ i.succ 0 else 0) (dropFirstSubmatrix J₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp

@[simp, grind =] theorem coalesceJacobianMatrix_natAdd_castAdd {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ : ℝ) (i : Fin m₂) (j : Fin (m₁ + 1)) :
    coalesceJacobianMatrix J₁ J₂ g₀ (Fin.natAdd (m₁ + 1) i) (Fin.castAdd m₂ j) =
      if j = Fin.last m₁ then J₂ i.succ 0 else 0 := by
  change Matrix.fromBlocks (J₁ + Matrix.single (Fin.last m₁) (Fin.last m₁) (J₂ 0 0 - g₀))
    (Matrix.of fun i j ↦ if i = Fin.last m₁ then J₂ 0 j.succ else 0)
    (Matrix.of fun i j ↦ if j = Fin.last m₁ then J₂ i.succ 0 else 0) (dropFirstSubmatrix J₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  simp

@[simp, grind =] theorem coalesceJacobianMatrix_natAdd_natAdd {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ : ℝ) (i j : Fin m₂) :
    coalesceJacobianMatrix J₁ J₂ g₀ (Fin.natAdd (m₁ + 1) i) (Fin.natAdd (m₁ + 1) j) =
      J₂ i.succ j.succ := by
  change Matrix.fromBlocks (J₁ + Matrix.single (Fin.last m₁) (Fin.last m₁) (J₂ 0 0 - g₀))
    (Matrix.of fun i j ↦ if i = Fin.last m₁ then J₂ 0 j.succ else 0)
    (Matrix.of fun i j ↦ if j = Fin.last m₁ then J₂ i.succ 0 else 0) (dropFirstSubmatrix J₂)
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp

@[simp] theorem coalesceJacobianMatrix_mulVec_joinVec {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ : ℝ)
    (v₁ : Fin m₁ → ℝ) (c : ℝ) (v₂ : Fin m₂ → ℝ) :
    coalesceJacobianMatrix J₁ J₂ g₀ *ᵥ joinVec v₁ c v₂ =
      joinVec
        (Fin.init (J₁ *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v₁ c))
        ((J₁ *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v₁ c) (Fin.last m₁) +
          (J₂ *ᵥ Fin.cons (α := fun _ ↦ ℝ) c v₂) 0 - g₀ * c)
        (fun i ↦ (J₂ *ᵥ Fin.cons (α := fun _ ↦ ℝ) c v₂) i.succ) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, joinVec_castAdd, Matrix.mulVec, dotProduct,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, joinVec_castAdd,
      joinVec_natAdd, coalesceJacobianMatrix_castAdd_castAdd,
      coalesceJacobianMatrix_castAdd_natAdd]
    refine Fin.lastCases ?_ (fun p ↦ ?_) i
    · simp only [Fin.snoc_last, true_and, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    · simp [Fin.castSucc_ne_last p, Fin.init_def, Matrix.mulVec, dotProduct]
  · rw [finSumFinEquiv_apply_right, joinVec_natAdd, Matrix.mulVec, dotProduct,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]

/-- **Proposition 2.6 (i)**: an eigenvector `(v₁, 0)` of
`J_{N₁}` with eigenvalue `μ` vanishing at the coalescence cell extends to the eigenvector
`(v₁, 0, 0)` of `J_{N₁ ∘ N₂}` with eigenvalue `μ`. -/
theorem eigenvector_coalescence_of_zero_left {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ μ : ℝ)
    {v₁ : Fin m₁ → ℝ} (hv_ne : Fin.snoc (α := fun _ ↦ ℝ) v₁ 0 ≠ 0)
    (hv : J₁ *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v₁ 0 = μ • Fin.snoc (α := fun _ ↦ ℝ) v₁ 0) :
    joinVec v₁ 0 (0 : Fin m₂ → ℝ) ≠ 0 ∧
      coalesceJacobianMatrix J₁ J₂ g₀ *ᵥ joinVec v₁ 0 (0 : Fin m₂ → ℝ) =
        μ • joinVec v₁ 0 (0 : Fin m₂ → ℝ) := by
  refine ⟨?_, ?_⟩
  · intro h0
    obtain ⟨hv1, -, -⟩ := joinVec_eq_zero_iff.mp h0
    exact hv_ne (by ext i; exact Fin.lastCases (by simp) (fun p ↦ by simp [hv1]) i)
  · rw [coalesceJacobianMatrix_mulVec_joinVec, hv]
    have hcons : Fin.cons (α := fun _ ↦ ℝ) 0 (0 : Fin m₂ → ℝ) = 0 := by
      ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
    rw [hcons, Matrix.mulVec_zero, Pi.zero_apply, ← joinVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_last, mul_zero, sub_zero, add_zero, smul_zero]
    congr 1; ext p; simp [Fin.init_def]

/-- **Proposition 2.6 (ii)**: an eigenvector `(0, v₂)` of
`J_{N₂}` with eigenvalue `μ` vanishing at the coalescence cell extends to the eigenvector
`(0, 0, v₂)` of `J_{N₁ ∘ N₂}` with eigenvalue `μ`. -/
theorem eigenvector_coalescence_of_zero_right {m₁ m₂ : ℕ}
    (J₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (J₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ μ : ℝ)
    {v₂ : Fin m₂ → ℝ} (hv_ne : Fin.cons (α := fun _ ↦ ℝ) 0 v₂ ≠ 0)
    (hv : J₂ *ᵥ Fin.cons (α := fun _ ↦ ℝ) 0 v₂ = μ • Fin.cons (α := fun _ ↦ ℝ) 0 v₂) :
    joinVec (0 : Fin m₁ → ℝ) 0 v₂ ≠ 0 ∧
      coalesceJacobianMatrix J₁ J₂ g₀ *ᵥ joinVec (0 : Fin m₁ → ℝ) 0 v₂ =
        μ • joinVec (0 : Fin m₁ → ℝ) 0 v₂ := by
  refine ⟨?_, ?_⟩
  · intro h0
    obtain ⟨-, -, hv2⟩ := joinVec_eq_zero_iff.mp h0
    exact hv_ne (by ext i; exact Fin.cases (by simp) (fun p ↦ by simp [hv2]) i)
  · rw [coalesceJacobianMatrix_mulVec_joinVec, hv]
    have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin m₁ → ℝ) 0 = 0 := by
      ext i; exact Fin.lastCases (by simp) (fun p ↦ by simp) i
    rw [hsnoc, Matrix.mulVec_zero, Pi.zero_apply, ← joinVec_smul]
    simp [Fin.init_def]
    rfl

end NonInteractingEigenvectors

/-! ### Input-additive admissible systems, full synchrony, and origin Jacobians -/

section AdmissibleSystems

/-- The input-additive coupled cell vector field `\label{eq:parEDOsystem}` admissible by `W`,
with internal cell dynamics `g : ℝ × ℝ → ℝ` and coupling function `h : ℝ × ℝ × ℝ → ℝ`. -/
def admissibleSystem {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) : (Fin n → ℝ) × ℝ → Fin n → ℝ :=
  fun (x, lam) i ↦ g (x i, lam) + ∑ j : Fin n, W i j * h (x i, x j, lam)

lemma admissibleSystem_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) :
    admissibleSystem W g h =
      fun (x, lam) i ↦ g (x i, lam) + ∑ j : Fin n, W i j * h (x i, x j, lam) := rfl

@[simp, grind =] theorem admissibleSystem_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (x : Fin n → ℝ) (lam : ℝ) (i : Fin n) :
    admissibleSystem W g h (x, lam) i =
      g (x i, lam) + ∑ j : Fin n, W i j * h (x i, x j, lam) := rfl

/-- A coupling function `h : ℝ × ℝ × ℝ → ℝ` is **diffusive** if `h (z, z, λ) = 0` for all `z, λ`. -/
def IsDiffusive (h : ℝ × ℝ × ℝ → ℝ) : Prop := ∀ z lam : ℝ, h (z, z, lam) = 0

lemma isDiffusive_def (h : ℝ × ℝ × ℝ → ℝ) :
    IsDiffusive h ↔ ∀ z lam : ℝ, h (z, z, lam) = 0 := Iff.rfl

@[simp, grind =] theorem isDiffusive_iff {h : ℝ × ℝ × ℝ → ℝ} :
    IsDiffusive h ↔ ∀ z lam : ℝ, h (z, z, lam) = 0 := Iff.rfl

/-- If `h` is diffusive and differentiable at `(0, 0, 0)`, then `d_{x₁}h(0) + d_{x₂}h(0) = 0`, so
`h₂ = -h₁`. -/
theorem isDiffusive_deriv_add_eq_zero {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hd : DifferentiableAt ℝ h (0, 0, 0)) :
    fderiv ℝ h (0, 0, 0) (1, 0, 0) + fderiv ℝ h (0, 0, 0) (0, 1, 0) = 0 := by
  have hz : (fun z : ℝ ↦ h (z, z, 0)) = 0 := funext fun z ↦ hdiff z 0
  have hmap : HasDerivAt (fun z : ℝ ↦ (z, z, (0 : ℝ))) (1, 1, (0 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hcomp : HasDerivAt (fun z : ℝ ↦ h (z, z, 0)) (fderiv ℝ h (0, 0, 0) (1, 1, 0)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt 0 hmap
  rw [hz] at hcomp
  have h0 : fderiv ℝ h (0, 0, 0) (1, 1, 0) = 0 :=
    HasDerivAt.unique hcomp (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hsplit : ((1 : ℝ), (1 : ℝ), (0 : ℝ)) = (1, 0, 0) + (0, 1, 0) := by ext <;> simp
  rw [hsplit, map_add] at h0
  exact h0

/-- The full-synchrony subspace `Δ₀ = {x : Fin n → ℝ | ∀ i j, x i = x j}`. -/
def fullSynchronySubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ i j, x i = x j}
  zero_mem' _ _ := rfl
  add_mem' hx hy i j := by simp [hx i j, hy i j]
  smul_mem' c _ hx i j := by simp [hx i j]

@[simp, grind =] theorem mem_fullSynchronySubspace_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ fullSynchronySubspace n ↔ ∀ i j, x i = x j := Iff.rfl

/-- **Remark 2.11**: for every `g`, an input-additive admissible system
leaves the full-synchrony subspace invariant for all `λ` iff `h` is diffusive or `W` is regular. -/
theorem invariant_fullSynchronySubspace_iff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) :
    (∀ lam : ℝ, ∀ x ∈ fullSynchronySubspace n,
      admissibleSystem W g h (x, lam) ∈ fullSynchronySubspace n) ↔
      IsDiffusive h ∨ IsRegular W := by
  constructor
  · intro hinv
    by_cases hd : IsDiffusive h
    · exact .inl hd
    · right
      simp only [isDiffusive_iff, not_forall] at hd
      obtain ⟨z, lam, hne⟩ := hd
      intro i j
      have hij := hinv lam (fun _ ↦ z) (fun _ _ ↦ rfl) i j
      simp only [admissibleSystem_apply, ← Finset.sum_mul, ← Matrix.outWeight_def] at hij
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (W.outWeight i - W.outWeight j) * h (z, z, lam) = 0)).resolve_right hne)
  · rintro (hd | hreg) lam x hx i j
    · have hx' : x = fun _ ↦ x i := funext fun k ↦ hx k i
      rw [hx']
      simp [admissibleSystem_apply, hd (x i) lam]
    · have hx' : x = fun _ ↦ x i := funext fun k ↦ hx k i
      rw [hx']
      simp [admissibleSystem_apply, ← Finset.sum_mul, ← Matrix.outWeight_def, hreg i j]

/-- Coalescence decomposition of an admissible system for
`coalesceMatrix W₁ W₂` in terms of the admissible systems for `W₁` and `W₂`. -/
theorem admissibleSystem_coalesce {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ)
    (x₁ : Fin m₁ → ℝ) (xc : ℝ) (x₂ : Fin m₂ → ℝ) (lam : ℝ) :
    admissibleSystem (coalesceMatrix W₁ W₂) g h (joinVec x₁ xc x₂, lam) =
      joinVec
        (fun i ↦ admissibleSystem W₁ g h (Fin.snoc (α := fun _ ↦ ℝ) x₁ xc, lam) i.castSucc)
        (admissibleSystem W₁ g h (Fin.snoc (α := fun _ ↦ ℝ) x₁ xc, lam) (Fin.last m₁) +
          admissibleSystem W₂ g h (Fin.cons (α := fun _ ↦ ℝ) xc x₂, lam) 0 - g (xc, lam))
        (fun i ↦ admissibleSystem W₂ g h (Fin.cons (α := fun _ ↦ ℝ) xc x₂, lam) i.succ) := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, joinVec_castAdd, admissibleSystem_apply,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      coalesceMatrix_castAdd_castAdd, coalesceMatrix_castAdd_natAdd, joinVec_castAdd,
      joinVec_natAdd]
    refine Fin.lastCases ?_ (fun p ↦ ?_) i
    · simp only [Fin.snoc_last, true_and, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, add_mul, Finset.sum_add_distrib,
        admissibleSystem_apply, Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ]
      ring
    · simp [Fin.castSucc_ne_last p, admissibleSystem_apply]
  · rw [finSumFinEquiv_apply_right, joinVec_natAdd, admissibleSystem_apply,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.sum_univ_succ]

/-- The Fréchet derivative of `x ↦ admissibleSystem W g h (x, 0)` at `x = 0` equals the matrix
endomorphism `J^N = g₀ • I + h₁ • D_N + h₂ • W`. -/
theorem jacobianAtOrigin_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0)) :
    fderiv ℝ (fun x : Fin n → ℝ ↦ admissibleSystem W g h (x, 0)) 0 =
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • valencyMatrix W +
        fderiv ℝ h (0, 0, 0) (0, 1, 0) • W).toLin'.toContinuousLinearMap := by
  let g0 : ℝ := fderiv ℝ g (0, 0) (1, 0)
  let h1 : ℝ := fderiv ℝ h (0, 0, 0) (1, 0, 0)
  let h2 : ℝ := fderiv ℝ h (0, 0, 0) (0, 1, 0)
  have hcoord : ∀ i : Fin n, HasFDerivAt
      (fun x : Fin n → ℝ ↦ admissibleSystem W g h (x, 0) i)
      (g0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i +
        ∑ j : Fin n, W i j •
          (h1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i +
            h2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) 0 := fun i ↦ by
    have hg_i : HasFDerivAt (fun x : Fin n → ℝ ↦ g (x i, 0))
        (g0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) 0 := by
      have hp : HasFDerivAt (fun x : Fin n → ℝ ↦ (x i, (0 : ℝ)))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).prod 0) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.prodMk
          (hasFDerivAt_const (0 : ℝ) (0 : Fin n → ℝ))
      refine (hg.hasFDerivAt.comp (0 : Fin n → ℝ) hp).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.proj_apply, zero_apply, smul_apply, smul_eq_mul]
      rw [show (v i, (0 : ℝ)) = v i • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul,
        mul_comm]
    have hh_ij : ∀ j : Fin n, HasFDerivAt
        (fun x : Fin n → ℝ ↦ W i j * h (x i, x j, 0))
        (W i j • (h1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i +
          h2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) 0 := fun j ↦ by
      have hp : HasFDerivAt (fun x : Fin n → ℝ ↦ (x i, x j, (0 : ℝ)))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).prod
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).prod 0)) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.prodMk
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.prodMk
            (hasFDerivAt_const (0 : ℝ) (0 : Fin n → ℝ)))
      refine ((hh.hasFDerivAt.comp (0 : Fin n → ℝ) hp).const_mul (W i j)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      have hv : (v i, v j, (0 : ℝ)) = v i • (1, 0, 0) + v j • (0, 1, 0) := by ext <;> simp
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul, add_apply]
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      simp only [smul_eq_mul, h1, h2]; ring
    exact hg_i.fun_add (HasFDerivAt.fun_sum fun j _ ↦ hh_ij j)
  rw [(hasFDerivAt_pi.mpr hcoord).fderiv]
  ext v i
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Matrix.one_mulVec]
  rw [valencyMatrix, Matrix.mulVec_diagonal, Matrix.mulVec]
  simp only [dotProduct, Matrix.outWeight_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum : ∑ j : Fin n, W i j * (h2 * v j) = h2 * ∑ j : Fin n, W i j * v j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only [g0, h1, h2]
  rw [hsum]
  ring

/-- **Proposition 2.4 (i)**: matrix simplification for a regular network
of valency `v`. -/
theorem jacobianAtOrigin_of_isRegularOfValency {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {v : ℝ}
    (hreg : IsRegularOfValency W v) {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0)) :
    fderiv ℝ (fun x : Fin n → ℝ ↦ admissibleSystem W g h (x, 0)) 0 =
      ((fderiv ℝ g (0, 0) (1, 0) + v * fderiv ℝ h (0, 0, 0) (1, 0, 0)) •
        (1 : Matrix (Fin n) (Fin n) ℝ) +
        fderiv ℝ h (0, 0, 0) (0, 1, 0) • W).toLin'.toContinuousLinearMap := by
  rw [jacobianAtOrigin_eq W hg hh, hreg.valencyMatrix_eq]
  congr 2
  rw [add_smul, smul_smul, mul_comm v, add_assoc]

/-- **Proposition 2.4 (ii)**: matrix simplification when `h₂ = -h₁`
(e.g. for diffusive couplings), expressing the Jacobian in terms of `W.outLaplacian`. -/
theorem jacobianAtOrigin_of_diffusive {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : fderiv ℝ h (0, 0, 0) (0, 1, 0) = -fderiv ℝ h (0, 0, 0) (1, 0, 0)) :
    fderiv ℝ (fun x : Fin n → ℝ ↦ admissibleSystem W g h (x, 0)) 0 =
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W.outLaplacian).toLin'.toContinuousLinearMap := by
  rw [jacobianAtOrigin_eq W hg hh, hdiff, outLaplacian_eq_valencyMatrix_sub]
  congr 2
  ext i j; simp [sub_eq_add_neg, add_assoc]

private lemma charpoly_affine_eq {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (c a : K) :
    (c • (1 : Matrix (Fin n) (Fin n) K) + a • M).charpoly =
      (M.charpoly.scaleRoots a).comp (X - C c) := by
  have hsub : c • (1 : Matrix (Fin n) (Fin n) K) + a • M = a • M - Matrix.scalar (Fin n) (-c) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, add_comm]
  rw [hsub, Matrix.charpoly_sub_scalar, Matrix.charpoly_smul, map_neg, sub_eq_add_neg]

/-- Algebraic multiplicity transport under affine shift `M ↦ c • 1 + a • M` (`a ≠ 0`) over any
field `K`, establishing the real multiplicity clause of `\label{prop:Jac}` (i) and (ii). -/
theorem rootMultiplicity_charpoly_affine_eq {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (c a μ : K) (ha : a ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) K) + a • M).charpoly.rootMultiplicity (c + a * μ) =
      M.charpoly.rootMultiplicity μ := by
  rw [charpoly_affine_eq, show X - C c = C (1 : K) * X + C (-c) by simp [sub_eq_add_neg],
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ 1 (-c) _ isUnit_one, one_mul,
    ← sub_eq_add_neg, add_sub_cancel_left,
    Polynomial.rootMultiplicity_scaleRoots _ (IsRegular.of_ne_zero ha).left]

/-- Full complex eigenvalue multiset transport (`\label{prop:Jac}` (i) and (ii) over `ℂ`),
accounting for all `n` eigenvalues including non-real ones and the degenerate case `a = 0`. -/
theorem charpoly_roots_complex_affine_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c a : ℝ) :
    ((c • (1 : Matrix (Fin n) (Fin n) ℝ) + a • M).map (algebraMap ℝ ℂ)).charpoly.roots =
      (M.map (algebraMap ℝ ℂ)).charpoly.roots.map (fun μ : ℂ ↦ (c : ℂ) + (a : ℂ) * μ) := by
  set Mℂ : Matrix (Fin n) (Fin n) ℂ := M.map (algebraMap ℝ ℂ)
  have hmap : (c • (1 : Matrix (Fin n) (Fin n) ℝ) + a • M).map (algebraMap ℝ ℂ) =
      (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (a : ℂ) • Mℂ := by
    ext i j; by_cases hij : i = j <;> simp [Mℂ, hij]
  rw [hmap]
  by_cases ha : a = 0
  · subst ha
    have hdiag : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun _ : Fin n ↦ (c : ℂ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_mul]
    rw [hdiag, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.map_const']
    congr 1
    rw [(IsAlgClosed.splits Mℂ.charpoly).natDegree_eq_card_roots.symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · have haℂ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    rw [charpoly_affine_eq, show X - C (c : ℂ) = C (1 : ℂ) * X + C (-(c : ℂ)) by
        simp [sub_eq_add_neg],
      Polynomial.roots_comp_C_mul_X_add_C _ 1 (-(c : ℂ)) isUnit_one,
      Polynomial.roots_scaleRoots _ (Ne.isUnit haℂ), Multiset.map_map]
    refine Multiset.map_congr rfl fun μ _ ↦ ?_
    simp [Ring.inverse_one, add_comm]

end AdmissibleSystems

/-! ### Equilibrium and bifurcation branches -/

section Branches

/-- A local branch domain containing `0` of the form `(-ε, ε)`, `[0, ε)`, or `(-ε, 0]` for some
`ε > 0` (Section 2, L579). -/
def IsBranchDomain (D : Set ℝ) : Prop :=
  ∃ ε > 0, D = Set.Ioo (-ε) ε ∨ D = Set.Ico 0 ε ∨ D = Set.Ioc (-ε) 0

lemma isBranchDomain_def (D : Set ℝ) :
    IsBranchDomain D ↔ ∃ ε > 0, D = Set.Ioo (-ε) ε ∨ D = Set.Ico 0 ε ∨ D = Set.Ioc (-ε) 0 :=
  Iff.rfl

theorem IsBranchDomain.zero_mem {D : Set ℝ} (hD : IsBranchDomain D) : (0 : ℝ) ∈ D := by
  obtain ⟨ε, hε, rfl | rfl | rfl⟩ := hD
  · exact ⟨neg_lt_zero.mpr hε, hε⟩
  · exact ⟨le_rfl, hε⟩
  · exact ⟨neg_lt_zero.mpr hε, le_rfl⟩

theorem IsBranchDomain.Ioo {ε : ℝ} (hε : 0 < ε) : IsBranchDomain (Set.Ioo (-ε) ε) :=
  ⟨ε, hε, .inl rfl⟩

theorem IsBranchDomain.Ico {ε : ℝ} (hε : 0 < ε) : IsBranchDomain (Set.Ico 0 ε) :=
  ⟨ε, hε, .inr (.inl rfl)⟩

theorem IsBranchDomain.Ioc {ε : ℝ} (hε : 0 < ε) : IsBranchDomain (Set.Ioc (-ε) 0) :=
  ⟨ε, hε, .inr (.inr rfl)⟩

/-- Shrinking a branch domain by intersecting with `(-δ, δ)` (`δ > 0`) preserves its type and
its filter `𝓝[D] 0`. -/
theorem IsBranchDomain.inter_Ioo {D : Set ℝ} (hD : IsBranchDomain D) {δ : ℝ} (hδ : 0 < δ) :
    IsBranchDomain (D ∩ Set.Ioo (-δ) δ) := by
  obtain ⟨ε, hε, rfl | rfl | rfl⟩ := hD
  · refine ⟨min ε δ, lt_min hε hδ, .inl ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, lt_min_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨neg_lt.mp (lt_min (neg_lt.mpr h1) (neg_lt.mpr h3)), h2, h4⟩,
      fun ⟨h1, h2, h4⟩ ↦ ⟨⟨by linarith [min_le_left ε δ], h2⟩,
        ⟨by linarith [min_le_right ε δ], h4⟩⟩⟩
  · refine ⟨min ε δ, lt_min hε hδ, .inr (.inl ?_)⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo, lt_min_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, _, h4⟩ ↦ ⟨h1, h2, h4⟩,
      fun ⟨h1, h2, h4⟩ ↦ ⟨⟨h1, h2⟩, by linarith, h4⟩⟩
  · refine ⟨min ε δ, lt_min hε hδ, .inr (.inr ?_)⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨neg_lt.mp (lt_min (neg_lt.mpr h1) (neg_lt.mpr h3)), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [min_le_left ε δ], h2⟩,
        ⟨by linarith [min_le_right ε δ], by linarith⟩⟩⟩

theorem IsBranchDomain.nhdsWithin_inter_Ioo (D : Set ℝ) {δ : ℝ} (hδ : 0 < δ) :
    𝓝[D ∩ Set.Ioo (-δ) δ] (0 : ℝ) = 𝓝[D] 0 := by
  rw [Set.inter_comm]
  exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩))

/-- An equilibrium branch `b : D → ℝ^n` of `F` on a branch domain `D` (`b(0) = 0`, continuous on
`D`, and `F(b(λ), λ) = 0` for all `λ ∈ D`). -/
def IsEquilibriumBranch {n : ℕ} (F : (Fin n → ℝ) × ℝ → Fin n → ℝ)
    (D : Set ℝ) (b : ℝ → Fin n → ℝ) : Prop :=
  IsBranchDomain D ∧ b 0 = 0 ∧ ContinuousOn b D ∧ ∀ lam ∈ D, F (b lam, lam) = 0

lemma isEquilibriumBranch_def {n : ℕ} (F : (Fin n → ℝ) × ℝ → Fin n → ℝ)
    (D : Set ℝ) (b : ℝ → Fin n → ℝ) :
    IsEquilibriumBranch F D b ↔
      IsBranchDomain D ∧ b 0 = 0 ∧ ContinuousOn b D ∧ ∀ lam ∈ D, F (b lam, lam) = 0 := Iff.rfl

/-- A bifurcation branch `b : D → ℝ^n` of `F`: an equilibrium branch that is nontrivial in every
neighborhood of `λ = 0` within `D` (`b ≢ 0` near `0`). -/
def IsBifurcationBranch {n : ℕ} (F : (Fin n → ℝ) × ℝ → Fin n → ℝ)
    (D : Set ℝ) (b : ℝ → Fin n → ℝ) : Prop :=
  IsEquilibriumBranch F D b ∧ ∃ᶠ lam in 𝓝[D] 0, b lam ≠ 0

lemma isBifurcationBranch_def {n : ℕ} (F : (Fin n → ℝ) × ℝ → Fin n → ℝ)
    (D : Set ℝ) (b : ℝ → Fin n → ℝ) :
    IsBifurcationBranch F D b ↔
      IsEquilibriumBranch F D b ∧ ∃ᶠ lam in 𝓝[D] 0, b lam ≠ 0 := Iff.rfl

theorem IsBifurcationBranch.restrict_Ioo {n : ℕ} {F : (Fin n → ℝ) × ℝ → Fin n → ℝ}
    {D : Set ℝ} {b : ℝ → Fin n → ℝ} (hb : IsBifurcationBranch F D b)
    {δ : ℝ} (hδ : 0 < δ) :
    IsBifurcationBranch F (D ∩ Set.Ioo (-δ) δ) b := by
  refine ⟨⟨hb.1.1.inter_Ioo hδ, hb.1.2.1, hb.1.2.2.1.mono Set.inter_subset_left,
    fun lam hlam ↦ hb.1.2.2.2 lam hlam.1⟩, ?_⟩
  rw [IsBranchDomain.nhdsWithin_inter_Ioo D hδ]
  exact hb.2

end Branches

section Section2Corollaries

/-- Block structure of the diagonal valency matrix `D_{N₁ ∘ N₂}`. -/
theorem coalesceMatrix_valencyMatrix_block_form {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    (valencyMatrix (coalesceMatrix W₁ W₂)).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks
        (valencyMatrix W₁ +
          Matrix.single (Fin.last m₁) (Fin.last m₁) (valencyMatrix W₂ 0 0))
        0 0 (dropFirstSubmatrix (valencyMatrix W₂)) := by
  ext (i | i) (j | j)
  · simp only [reindex_apply, submatrix_apply, finSumFinEquiv.symm_symm,
      finSumFinEquiv_apply_left, valencyMatrix_apply, coalesceMatrix_outWeight_castAdd,
      fromBlocks_apply₁₁, Matrix.add_apply, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = Fin.last m₁ <;> simp [hi, Ne.symm]
    · by_cases hi : i = Fin.last m₁
      · have hj : j ≠ Fin.last m₁ := fun h ↦ hij (hi.trans h.symm)
        simp [hi, hj, Ne.symm]
      · simp [hij, hi, Ne.symm]
  · simp [valencyMatrix_apply, castAdd_ne_natAdd]
  · simp [valencyMatrix_apply, (castAdd_ne_natAdd j i).symm]
  · simp [valencyMatrix_apply]

/-- When `N₁` is regular of valency `v₁` and `N₂` is regular of valency `v₂`, the coalescence cell
has valency `v₁ + v₂` while all non-coalescence cells retain valency `v₁` or `v₂` (Remark L469). -/
theorem coalesceMatrix_outWeight_of_isRegularOfValency {m₁ m₂ : ℕ}
    {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} {v₁ v₂ : ℝ}
    (h₁ : IsRegularOfValency W₁ v₁) (h₂ : IsRegularOfValency W₂ v₂) :
    (coalesceMatrix W₁ W₂).outWeight (Fin.castAdd m₂ (Fin.last m₁)) = v₁ + v₂ ∧
      (∀ i : Fin m₁, (coalesceMatrix W₁ W₂).outWeight (Fin.castAdd m₂ i.castSucc) = v₁) ∧
      (∀ j : Fin m₂, (coalesceMatrix W₁ W₂).outWeight (Fin.natAdd (m₁ + 1) j) = v₂) :=
  ⟨by simp [h₁ (Fin.last m₁), h₂ 0],
   fun i ↦ by simp [Fin.castSucc_ne_last i, h₁ i.castSucc],
   fun j ↦ by simp [h₂ j.succ]⟩

/-- A coalescence `N₁ ∘ N₂` can be regular of valency `v` even if `N₂` is not regular, namely when
`N₁` is regular of valency `v`, every non-coalescence cell of `N₂` has valency `v`, and cell `0`
of `N₂` has zero input valency (Remark L472). -/
theorem isRegularOfValency_coalesceMatrix {m₁ m₂ : ℕ}
    {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} {v : ℝ}
    (h₁ : IsRegularOfValency W₁ v) (h₂₀ : W₂.outWeight 0 = 0)
    (h₂ : ∀ j : Fin m₂, W₂.outWeight j.succ = v) :
    IsRegularOfValency (coalesceMatrix W₁ W₂) v := by
  intro k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, coalesceMatrix_outWeight_castAdd, h₁ i, h₂₀]
    split_ifs <;> ring
  · rw [finSumFinEquiv_apply_right, coalesceMatrix_outWeight_natAdd, h₂ j]

/-- Exact block relation `\label{Eq:block_formJ}` equating the origin Jacobian matrix of
`admissibleSystem (coalesceMatrix W₁ W₂) g h` to `coalesceJacobianMatrix` of the component
origin Jacobians. -/
theorem jacobianMatrix_coalesceMatrix_eq {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) (g₀ h₁ h₂ : ℝ) :
    g₀ • (1 : Matrix (Fin (m₁ + 1 + m₂)) (Fin (m₁ + 1 + m₂)) ℝ) +
        h₁ • valencyMatrix (coalesceMatrix W₁ W₂) + h₂ • coalesceMatrix W₁ W₂ =
      coalesceJacobianMatrix
        (g₀ • (1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) + h₁ • valencyMatrix W₁ + h₂ • W₁)
        (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • valencyMatrix W₂ + h₂ • W₂)
        g₀ := by
  ext a b
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b
  · simp only [finSumFinEquiv_apply_left, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      valencyMatrix_apply, coalesceMatrix_outWeight_castAdd, coalesceMatrix_castAdd_castAdd,
      coalesceJacobianMatrix_castAdd_castAdd, Fin.castAdd_inj, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = Fin.last m₁ <;> simp [hi]; ring
    · have hne : ¬ (i = Fin.last m₁ ∧ j = Fin.last m₁) := fun h ↦ hij (h.1.trans h.2.symm)
      simp [hij, hne]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, valencyMatrix_apply, coalesceMatrix_castAdd_natAdd,
      coalesceJacobianMatrix_castAdd_natAdd, smul_eq_mul, castAdd_ne_natAdd, ↓reduceIte,
      mul_zero, add_zero]
    by_cases hi : i = Fin.last m₁ <;> simp [hi, (Fin.succ_ne_zero j).symm]
  · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, valencyMatrix_apply, coalesceMatrix_natAdd_castAdd,
      coalesceJacobianMatrix_natAdd_castAdd, smul_eq_mul, (castAdd_ne_natAdd j i).symm,
      ↓reduceIte, mul_zero, add_zero]
    by_cases hj : j = Fin.last m₁ <;> simp [hj, Fin.succ_ne_zero i]
  · by_cases hij : i = j <;> simp [finSumFinEquiv_apply_right, valencyMatrix_apply, hij]

end Section2Corollaries

section TailSystem

/-- The reduced `N₂ \ {c}` vector field `F^{\overline{N}_2}(x_c, x_2, λ)` on
`ℝ × (Fin m₂ → ℝ) × ℝ`. -/
def tailSystem {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) : ℝ × (Fin m₂ → ℝ) × ℝ → Fin m₂ → ℝ :=
  fun (xc, x₂, lam) i ↦ admissibleSystem W₂ g h (Fin.cons (α := fun _ ↦ ℝ) xc x₂, lam) i.succ

lemma tailSystem_def {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) :
    tailSystem W₂ g h =
      fun (xc, x₂, lam) i ↦
        admissibleSystem W₂ g h (Fin.cons (α := fun _ ↦ ℝ) xc x₂, lam) i.succ := rfl

@[simp, grind =] theorem tailSystem_apply {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (xc : ℝ) (x₂ : Fin m₂ → ℝ) (lam : ℝ) (i : Fin m₂) :
    tailSystem W₂ g h (xc, x₂, lam) i =
      g (x₂ i, lam) + W₂ i.succ 0 * h (x₂ i, xc, lam) +
        ∑ j : Fin m₂, W₂ i.succ j.succ * h (x₂ i, x₂ j, lam) := by
  simp [tailSystem, admissibleSystem_apply, Fin.sum_univ_succ, add_assoc]

theorem tailSystem_zero_right {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {lam : ℝ} (hg : g (0, lam) = 0) : tailSystem W₂ g h (0, 0, lam) = 0 := by
  ext i
  simp [tailSystem_apply, hg, hdiff 0 lam]

/-- For an FFCN `N = N₁ ∘ N₂` with a diffusive coupling `h`, zeros of `F^N` split cleanly into
zeros of `F^{N₁}` and zeros of `tailSystem W₂` (proof of Proposition 3.8). -/
theorem admissibleSystem_coalesce_eq_zero_iff_of_isFFCN {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (x₁ : Fin m₁ → ℝ) (xc : ℝ) (x₂ : Fin m₂ → ℝ) (lam : ℝ) :
    admissibleSystem (coalesceMatrix W₁ W₂) g h (joinVec x₁ xc x₂, lam) = 0 ↔
      admissibleSystem W₁ g h (Fin.snoc (α := fun _ ↦ ℝ) x₁ xc, lam) = 0 ∧
        tailSystem W₂ g h (xc, x₂, lam) = 0 := by
  rw [admissibleSystem_coalesce, joinVec_eq_zero_iff]
  have hc0 : admissibleSystem W₂ g h (Fin.cons (α := fun _ ↦ ℝ) xc x₂, lam) 0 = g (xc, lam) := by
    simp only [admissibleSystem_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hdiff xc lam, mul_zero, zero_add]
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [hff j], add_zero]
  rw [hc0, add_sub_cancel_right]
  constructor
  · rintro ⟨h1, hc, h2⟩
    refine ⟨funext fun i ↦ Fin.lastCases hc (fun p ↦ congrFun h1 p) i, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p ↦ congrFun h1 p.castSucc, congrFun h1 (Fin.last m₁), h2⟩

theorem contDiffAt_admissibleSystem {n : ℕ} {k : WithTop ℕ∞} (W : Matrix (Fin n) (Fin n) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (hg : ∀ i : Fin n, ContDiffAt ℝ k g (x i, lam))
    (hh : ∀ i j : Fin n, ContDiffAt ℝ k h (x i, x j, lam)) :
    ContDiffAt ℝ k (admissibleSystem W g h) (x, lam) := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hp : ∀ a : Fin n, ContDiffAt ℝ k (fun p : (Fin n → ℝ) × ℝ ↦ p.1 a) (x, lam) := fun a ↦
    (contDiffAt_pi.mp contDiffAt_fst a)
  refine ((hg i).comp (x, lam) ((hp i).prodMk contDiffAt_snd)).add ?_
  exact ContDiffAt.sum fun j _ ↦
    contDiffAt_const.mul ((hh i j).comp (x, lam) ((hp i).prodMk ((hp j).prodMk contDiffAt_snd)))

theorem contDiffAt_tailSystem {m₂ : ℕ} {k : WithTop ℕ∞}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {xc : ℝ} {x₂ : Fin m₂ → ℝ} {lam : ℝ}
    (hg : ∀ i : Fin m₂, ContDiffAt ℝ k g (x₂ i, lam))
    (hhc : ∀ i : Fin m₂, ContDiffAt ℝ k h (x₂ i, xc, lam))
    (hh : ∀ i j : Fin m₂, ContDiffAt ℝ k h (x₂ i, x₂ j, lam)) :
    ContDiffAt ℝ k (tailSystem W₂ g h) (xc, x₂, lam) := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hfn : (fun p : ℝ × (Fin m₂ → ℝ) × ℝ ↦ tailSystem W₂ g h p i) =
      fun p ↦ g (p.2.1 i, p.2.2) + W₂ i.succ 0 * h (p.2.1 i, p.1, p.2.2) +
        ∑ j : Fin m₂, W₂ i.succ j.succ * h (p.2.1 i, p.2.1 j, p.2.2) :=
    funext fun p ↦ tailSystem_apply W₂ g h p.1 p.2.1 p.2.2 i
  rw [hfn]
  have hxc : ContDiffAt ℝ k (fun p : ℝ × (Fin m₂ → ℝ) × ℝ ↦ p.1) (xc, x₂, lam) := contDiffAt_fst
  have hlam : ContDiffAt ℝ k (fun p : ℝ × (Fin m₂ → ℝ) × ℝ ↦ p.2.2) (xc, x₂, lam) :=
    contDiffAt_snd.comp (xc, x₂, lam) contDiffAt_snd
  have hx : ∀ a : Fin m₂, ContDiffAt ℝ k (fun p : ℝ × (Fin m₂ → ℝ) × ℝ ↦ p.2.1 a)
      (xc, x₂, lam) := fun a ↦
    (contDiffAt_pi.mp (contDiffAt_fst.comp (xc, x₂, lam) contDiffAt_snd) a)
  refine (((hg i).comp (xc, x₂, lam) ((hx i).prodMk hlam)).add
    (contDiffAt_const.mul
      ((hhc i).comp (xc, x₂, lam) ((hx i).prodMk (hxc.prodMk hlam))))).add ?_
  exact ContDiffAt.sum fun j _ ↦
    contDiffAt_const.mul ((hh i j).comp (xc, x₂, lam) ((hx i).prodMk ((hx j).prodMk hlam)))

/-- Spatial derivative `D_x φ = \underline{\overline{J}}_F^{N₂}` of `tailSystem W₂ g h` at
`(0, 0, 0)` for diffusive-derivative couplings (`h₂ = -h₁`). -/
theorem fderiv_tailSystem_x2 {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (0, 0)) (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : fderiv ℝ h (0, 0, 0) (0, 1, 0) = -fderiv ℝ h (0, 0, 0) (1, 0, 0)) :
    fderiv ℝ (fun x₂ : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, x₂, 0)) 0 =
      (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) •
          (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin'.toContinuousLinearMap := by
  let g0 : ℝ := fderiv ℝ g (0, 0) (1, 0)
  let h1 : ℝ := fderiv ℝ h (0, 0, 0) (1, 0, 0)
  let h2 : ℝ := fderiv ℝ h (0, 0, 0) (0, 1, 0)
  have hcoord : ∀ i : Fin m₂, HasFDerivAt (fun x₂ : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, x₂, 0) i)
      ((g0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i +
        W₂ i.succ 0 • (h1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i)) +
        ∑ j : Fin m₂, W₂ i.succ j.succ •
          (h1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i +
            h2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) j)) 0 := fun i ↦ by
    have hg_i : HasFDerivAt (fun x₂ : Fin m₂ → ℝ ↦ g (x₂ i, 0))
        (g0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i) 0 := by
      have hp : HasFDerivAt (fun x₂ : Fin m₂ → ℝ ↦ (x₂ i, (0 : ℝ)))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i).prod 0) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i).hasFDerivAt.prodMk
          (hasFDerivAt_const (0 : ℝ) (0 : Fin m₂ → ℝ))
      refine (hg.hasFDerivAt.comp (0 : Fin m₂ → ℝ) hp).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.proj_apply, zero_apply, smul_apply, smul_eq_mul]
      rw [show (v i, (0 : ℝ)) = v i • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul,
        mul_comm]
    have hhc_i : HasFDerivAt (fun x₂ : Fin m₂ → ℝ ↦ W₂ i.succ 0 * h (x₂ i, 0, 0))
        (W₂ i.succ 0 • (h1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i))
        0 := by
      have hp : HasFDerivAt (fun x₂ : Fin m₂ → ℝ ↦ (x₂ i, (0 : ℝ), (0 : ℝ)))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i).prod
            ((0 : (Fin m₂ → ℝ) →L[ℝ] ℝ).prod (0 : (Fin m₂ → ℝ) →L[ℝ] ℝ))) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i).hasFDerivAt.prodMk
          ((hasFDerivAt_const (0 : ℝ) (0 : Fin m₂ → ℝ)).prodMk
            (hasFDerivAt_const (0 : ℝ) (0 : Fin m₂ → ℝ)))
      refine ((hh.hasFDerivAt.comp (0 : Fin m₂ → ℝ) hp).const_mul _).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul]
      rw [show (v i, (0 : ℝ), (0 : ℝ)) = v i • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by ext <;> simp,
        map_smul, smul_eq_mul]
      dsimp only [h1]; ring
    have hh_ij : ∀ j : Fin m₂, HasFDerivAt
        (fun x₂ : Fin m₂ → ℝ ↦ W₂ i.succ j.succ * h (x₂ i, x₂ j, 0))
        (W₂ i.succ j.succ • (h1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i +
          h2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) j)) 0 := fun j ↦ by
      have hp : HasFDerivAt (fun x₂ : Fin m₂ → ℝ ↦ (x₂ i, x₂ j, (0 : ℝ)))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i).prod
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) j).prod 0)) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) i).hasFDerivAt.prodMk
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ) j).hasFDerivAt.prodMk
            (hasFDerivAt_const (0 : ℝ) (0 : Fin m₂ → ℝ)))
      refine ((hh.hasFDerivAt.comp (0 : Fin m₂ → ℝ) hp).const_mul _).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      have hv : (v i, v j, (0 : ℝ)) = v i • (1, 0, 0) + v j • (0, 1, 0) := by ext <;> simp
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul, add_apply]
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      simp only [smul_eq_mul, h1, h2]; ring
    exact ((hg_i.fun_add hhc_i).fun_add
      (HasFDerivAt.fun_sum fun j _ ↦ hh_ij j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x₂ ↦ tailSystem_apply W₂ g h 0 x₂ 0 i)
  rw [(hasFDerivAt_pi.mpr hcoord).fderiv]
  ext v i
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, dropFirstSubmatrix_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.succ_inj,
    Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_succ, mul_ite, mul_one, mul_zero]
  have hsum : ∑ j : Fin m₂, ((if i = j then g0 else 0) +
      h1 * ((if i = j then W₂ i.succ 0 + ∑ k : Fin m₂, W₂ i.succ k.succ else 0) -
        W₂ i.succ j.succ)) * v j =
      g0 * v i + h1 * (W₂ i.succ 0 + ∑ k : Fin m₂, W₂ i.succ k.succ) * v i -
        ∑ j : Fin m₂, h1 * W₂ i.succ j.succ * v j := by
    have hmul : ∀ j : Fin m₂, ((if i = j then g0 else 0) +
        h1 * ((if i = j then W₂ i.succ 0 + ∑ k : Fin m₂, W₂ i.succ k.succ else 0) -
          W₂ i.succ j.succ)) * v j =
        ((if i = j then g0 * v j else 0) +
          (if i = j then h1 * (W₂ i.succ 0 + ∑ k : Fin m₂, W₂ i.succ k.succ) * v j else 0)) -
          h1 * W₂ i.succ j.succ * v j := fun j ↦ by
      split_ifs <;> ring
    simp only [hmul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  dsimp only [g0, h1] at hsum
  rw [hsum]
  have hsum2 : ∑ j : Fin m₂, W₂ i.succ j.succ * (h1 * v i + h2 * v j) =
      (∑ j : Fin m₂, W₂ i.succ j.succ) * h1 * v i +
        ∑ j : Fin m₂, W₂ i.succ j.succ * (h2 * v j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  rw [hsum2]
  dsimp only [g0, h1, h2]; rw [hdiff]
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
  have hsum3 : ∑ j : Fin m₂, fderiv ℝ h (0, 0, 0) (1, 0, 0) * W₂ i.succ j.succ * v j =
      ∑ j : Fin m₂, W₂ i.succ j.succ * (fderiv ℝ h (0, 0, 0) (1, 0, 0) * v j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum3]; ring

/-- Derivative of `x_c ↦ tailSystem W₂ g h (x_c, 0, 0)` at `0` equals
`h₁ • firstCol W₂.outLaplacian` when `h₂ = -h₁` (which equals `[J_F^{N₂}]^c = h₁ L_{N₂}^c`). -/
theorem fderiv_tailSystem_xc {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hh : DifferentiableAt ℝ h (0, 0, 0))
    (hdiff : fderiv ℝ h (0, 0, 0) (0, 1, 0) = -fderiv ℝ h (0, 0, 0) (1, 0, 0)) :
    fderiv ℝ (fun xc : ℝ ↦ tailSystem W₂ g h (xc, 0, 0)) 0 1 =
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • firstCol W₂.outLaplacian := by
  have hcoord : ∀ i : Fin m₂, HasDerivAt (fun xc : ℝ ↦ tailSystem W₂ g h (xc, 0, 0) i)
      (fderiv ℝ h (0, 0, 0) (1, 0, 0) * W₂.outLaplacian i.succ 0) 0 := fun i ↦ by
    have hp : HasDerivAt (fun xc : ℝ ↦ ((0 : ℝ), xc, (0 : ℝ))) (0, 1, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hcomp := ((hh.hasFDerivAt.comp_hasDerivAt 0 hp).const_mul (W₂ i.succ 0)).const_add
      (g (0, 0) + ∑ j : Fin m₂, W₂ i.succ j.succ * h (0, 0, 0))
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun xc ↦ ?_) |>.congr_deriv ?_
    · simp [tailSystem_apply]; ring
    · rw [Matrix.outLaplacian_apply_of_ne _ (Fin.succ_ne_zero i), hdiff]
      ring
  have hpi : HasFDerivAt (fun xc : ℝ ↦ tailSystem W₂ g h (xc, 0, 0))
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          (fderiv ℝ h (0, 0, 0) (1, 0, 0) * W₂.outLaplacian i.succ 0)) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun t ↦ by simp [mul_comm])
  rw [hpi.fderiv]
  ext i
  simp [firstCol_apply]

/-- The quadratic Hessian vector `H = [v^T \underline{\overline{H}}_{f_j}^{N₂} v]` evaluated along
a vector `v : Fin m₂ → ℝ`. -/
noncomputable def hessianQuadH {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (v : Fin m₂ → ℝ) : Fin m₂ → ℝ :=
  fderiv ℝ (fun x₂ : Fin m₂ → ℝ ↦ fderiv ℝ (fun y : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, y, 0)) x₂ v)
    0 v

lemma hessianQuadH_def {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (v : Fin m₂ → ℝ) :
    hessianQuadH W₂ g h v =
      fderiv ℝ (fun x₂ : Fin m₂ → ℝ ↦
        fderiv ℝ (fun y : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, y, 0)) x₂ v) 0 v := rfl

end TailSystem

end Papers.arxiv_2311_13506
