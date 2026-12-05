/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Yan Li and Liping Zhang, "RIP-based Performance Guarantee for Low Rank Matrix Recovery via
L_{*-F} Minimization", arXiv:2308.03642v1 (2023-08-07), https://arxiv.org/abs/2308.03642v1.
Original paper copyright (c) 2023 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.RankRIP
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Core Definitions for $L_{*-F}$ Low-Rank Matrix Recovery (`arXiv:2308.03642v1`)

Core definitions, variational problem formulations, rectangular SVD diagonal embeddings,
best rank-$r$ approximations, top-$k$ singular-value magnitude supports, and shared API lemmas
for Yan Li and Liping Zhang, *RIP-based Performance Guarantee for Low Rank Matrix Recovery via
$L_{*-F}$ Minimization* (`arXiv:2308.03642v1`), inside `namespace LowRankLStarF`:

1. **$L_{*-F}$ objective & optimization problems**:
   - `LowRankLStarF.frobNorm`, `LowRankLStarF.lStarF` ($\|X\|_* - \|X\|_F$) with `_def`,
     nonnegativity, scaling, and `Matrix.rank ≤ 1` equality.
   - `LowRankLStarF.feasibleSet`, `LowRankLStarF.IsMinRankSol`, `LowRankLStarF.IsUniqueMinRankSol`,
     `LowRankLStarF.IsExactLStarFSol`, `LowRankLStarF.IsUniqueExactLStarFSol` (problems
     `(\ref{rank_pro})` and `(\ref{exact_pro})`).
   - `LowRankLStarF.noisyFeasibleSet`, `LowRankLStarF.IsNoisyLStarFSol` (problem
     `(\ref{unexact_pro})`).
   - `LowRankLStarF.regLStarFObj`, `LowRankLStarF.IsRegLStarFSol` (problem
     `(\ref{unonstrainpro})`).
2. **Rectangular diagonal embedding, singular values, and rank-$r$ truncations**:
   - `LowRankLStarF.rectDiag` ($\mathcal{D} : \mathbb{R}^t \to \mathbb{R}^{m \times n}$, with
     nuclear, Frobenius, rank, orthogonal-conjugation, and disjoint-support orthogonality laws).
   - `LowRankLStarF.singularValuesVec`, `LowRankLStarF.minPosSingularValueVec`,
     `LowRankLStarF.svdRankTrunc`, `LowRankLStarF.canonicalBestRankApprox`,
     `LowRankLStarF.IsBestRankApprox`, `LowRankLStarF.topKSupport`.

## Main declarations

* `LowRankLStarF.frobNorm`, `LowRankLStarF.lStarF`, `LowRankLStarF.lStarF_def`,
  `LowRankLStarF.lStarF_nonneg`, `LowRankLStarF.lStarF_zero`, `LowRankLStarF.lStarF_neg`,
  `LowRankLStarF.lStarF_smul_nonneg`, `LowRankLStarF.lStarF_eq_zero_iff_rank_le_one`,
  `LowRankLStarF.lStarF_le_of_rank_le`.
* `LowRankLStarF.feasibleSet`, `LowRankLStarF.IsMinRankSol`, `LowRankLStarF.IsUniqueMinRankSol`,
  `LowRankLStarF.IsExactLStarFSol`, `LowRankLStarF.IsUniqueExactLStarFSol`,
  `LowRankLStarF.noisyFeasibleSet`, `LowRankLStarF.IsNoisyLStarFSol`,
  `LowRankLStarF.regLStarFObj`, `LowRankLStarF.IsRegLStarFSol`.
* `LowRankLStarF.rectDiag`, `LowRankLStarF.mul_rectDiag_mul_transpose_injective`,
  `LowRankLStarF.frobNorm_sq_mul_rectDiag_mul_transpose`,
  `LowRankLStarF.nuclearNorm_mul_rectDiag_mul_transpose`,
  `LowRankLStarF.lStarF_mul_rectDiag_mul_transpose`,
  `LowRankLStarF.rank_mul_rectDiag_mul_transpose`,
  `LowRankLStarF.mul_transpose_rectDiag_eq_zero_of_disjoint`,
  `LowRankLStarF.singularValuesVec`, `LowRankLStarF.lStarF_eq_sum_sub_sqrt_singularValuesVec`,
  `LowRankLStarF.minPosSingularValueVec`,
  `LowRankLStarF.svdRankTrunc`, `LowRankLStarF.canonicalBestRankApprox`,
  `LowRankLStarF.IsBestRankApprox`, `LowRankLStarF.topKSupport`.
* `LowRankLStarF.isRestrictedIsometry_iff_submatrix`, `LowRankLStarF.vecIsometryConstant`,
  `LowRankLStarF.isLeast_isRestrictedIsometry_vecIsometryConstant`,
  `LowRankLStarF.isRestrictedIsometry_vecIsometryConstant`,
  `LowRankLStarF.vecIsometryConstant_le_iff`, `LowRankLStarF.monotone_vecIsometryConstant`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03642v1`), Section 1
(Introduction and Notation):
- `\label{no-noise}`, `\label{def_vec_rip}`
  (`Matrix.IsRestrictedIsometry`, `LowRankLStarF.isRestrictedIsometry_iff_submatrix`,
  `LowRankLStarF.vecIsometryConstant`), `\label{def_map_rip}` (`Matrix.HasRankRIP`,
  `Matrix.rankIsometryConstant`), and Section 1.2 (operator $\mathcal{D}$, $\sigma(\bm{X})$, and
  $\bm{h}_{\max(k)}$), plus Section 2.2 rank-$r$ approximation $\bm{X}^o_r$.

## Formalization Notes

None.
-/

@[expose] public section

namespace LowRankLStarF

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. The $L_{*-F}$ Functional and Optimization Formulations -/

section ObjectiveAndProblems

/-- Frobenius norm helper on finite matrices fixing `Matrix.Norms.Frobenius` without exposing
typeclass conflicts to downstream files. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm X

/-- Definitional unfolding of `LowRankLStarF.frobNorm`. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    frobNorm X = ‖X‖ := rfl

@[simp, grind =]
theorem frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobNorm_def]

@[simp, grind =]
theorem frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    frobNorm (-X) = frobNorm X := by
  simp [frobNorm_def]

@[simp, grind =]
theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (X : Matrix m n ℝ) :
    frobNorm (c • X) = |c| * frobNorm X := by
  simp [frobNorm_def, norm_smul, Real.norm_eq_abs]

/-- Nonnegativity of `LowRankLStarF.frobNorm`. -/
theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ frobNorm X :=
  norm_nonneg X

@[simp, grind =]
theorem frobNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] {X : Matrix m n ℝ} :
    frobNorm X = 0 ↔ X = 0 :=
  norm_eq_zero

/-- Triangle inequality for `LowRankLStarF.frobNorm` on matrix sums. -/
theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobNorm (X + Y) ≤ frobNorm X + frobNorm Y :=
  norm_add_le X Y

/-- Triangle inequality for `LowRankLStarF.frobNorm` on matrix differences. -/
theorem frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobNorm (X - Y) ≤ frobNorm X + frobNorm Y := by
  rw [sub_eq_add_neg]
  exact (frobNorm_add_le X (-Y)).trans_eq (by rw [frobNorm_neg])

/-- Symmetry `frobNorm (X - Y) = frobNorm (Y - X)` of the Frobenius distance. -/
theorem frobNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobNorm (X - Y) = frobNorm (Y - X) := by
  simpa only [neg_sub] using (frobNorm_neg (X - Y)).symm

/-- The nonconvex sparsity-promoting surrogate objective $L_{*-F}(X) = \|X\|_* - \|X\|_F$. -/
noncomputable def lStarF {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) : ℝ :=
  Matrix.nuclearNorm X - frobNorm X

/-- Definitional unfolding of `LowRankLStarF.lStarF`. -/
theorem lStarF_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    lStarF X = Matrix.nuclearNorm X - ‖X‖ := rfl

/-- Nonnegativity `0 ≤ lStarF X` (`‖X‖_F ≤ ‖X‖_*`). -/
theorem lStarF_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) : 0 ≤ lStarF X :=
  Matrix.nuclearNorm_sub_frobenius_nonneg X

@[simp, grind =]
theorem lStarF_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    lStarF (0 : Matrix m n ℝ) = 0 := by
  simp [lStarF_def]

@[simp, grind =]
theorem lStarF_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) : lStarF (-X) = lStarF X := by
  simp [lStarF_def]

@[simp, grind =]
theorem lStarF_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (X : Matrix m n ℝ) : lStarF (c • X) = |c| * lStarF X := by
  rw [lStarF_def, Matrix.nuclearNorm_smul, norm_smul, Real.norm_eq_abs, lStarF_def]
  ring

/-- Nonnegative homogeneity `lStarF (c • X) = c * lStarF X` for `0 ≤ c`. -/
theorem lStarF_smul_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : 0 ≤ c) (X : Matrix m n ℝ) : lStarF (c • X) = c * lStarF X := by
  rw [lStarF_smul, abs_of_nonneg hc]

/-- `lStarF X = 0` if and only if `X` has rank at most `1`. -/
theorem lStarF_eq_zero_iff_rank_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) : lStarF X = 0 ↔ X.rank ≤ 1 := by
  rw [lStarF_def, sub_eq_zero, Matrix.nuclearNorm_eq_frobenius_iff_rank_le_one]

/-- Rank-dependent upper bound `lStarF X ≤ (√r - 1) * frobNorm X` for `X.rank ≤ r`. -/
theorem lStarF_le_of_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {r : ℕ} (X : Matrix m n ℝ) (hr : X.rank ≤ r) :
    lStarF X ≤ (Real.sqrt (r : ℝ) - 1) * frobNorm X :=
  Matrix.nuclearNorm_sub_frobenius_le_of_rank_le X hr

/-- Continuity of `LowRankLStarF.lStarF` on finite-dimensional real matrices. -/
theorem continuous_lStarF {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Continuous (lStarF : Matrix m n ℝ → ℝ) :=
  Matrix.continuous_nuclearNorm.sub continuous_norm

/-- Exact equality feasible set $\mathcal{F} = \{X \in \mathbb{R}^{m \times n} \mid A(X) = b\}$. -/
def feasibleSet {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | A X = b}

/-- Definitional unfolding of `LowRankLStarF.feasibleSet`. -/
theorem feasibleSet_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) :
    feasibleSet A b = {X | A X = b} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ feasibleSet A b ↔ A X = b := Iff.rfl

/-- Global optimality predicate for equality-constrained matrix rank minimization
$\min_{X} \mathrm{rank}(X)$ subject to $A(X) = b$. -/
def IsMinRankSol {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, X.rank ≤ Y.rank

/-- Definitional unfolding of `LowRankLStarF.IsMinRankSol`. -/
theorem isMinRankSol_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) :
    IsMinRankSol A b X ↔ X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, X.rank ≤ Y.rank := Iff.rfl

/-- Strict unique global optimality predicate for equality-constrained matrix rank minimization
$\min_{X} \mathrm{rank}(X)$ subject to $A(X) = b$. -/
def IsUniqueMinRankSol {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, Y ≠ X → X.rank < Y.rank

/-- Definitional unfolding of `LowRankLStarF.IsUniqueMinRankSol`. -/
theorem isUniqueMinRankSol_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) :
    IsUniqueMinRankSol A b X ↔
      X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, Y ≠ X → X.rank < Y.rank := Iff.rfl

/-- Every unique minimum-rank solution is a minimum-rank solution. -/
theorem IsUniqueMinRankSol.isMinRankSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ}
    (h : IsUniqueMinRankSol A b X) : IsMinRankSol A b X :=
  ⟨h.1, fun Y hY ↦ by
    by_cases hYX : Y = X
    · subst hYX; exact le_rfl
    · exact (h.2 Y hY hYX).le⟩

/-- Global optimality predicate for exact equality-constrained $L_{*-F}$ minimization
$\min_{X} (\|X\|_* - \|X\|_F)$ subject to $A(X) = b$. -/
def IsExactLStarFSol {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, lStarF X ≤ lStarF Y

/-- Definitional unfolding of `LowRankLStarF.IsExactLStarFSol`. -/
theorem isExactLStarFSol_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) :
    IsExactLStarFSol A b X ↔ X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, lStarF X ≤ lStarF Y :=
  Iff.rfl

/-- Strict unique global optimality predicate for exact equality-constrained $L_{*-F}$ minimization
$\min_{X} (\|X\|_* - \|X\|_F)$ subject to $A(X) = b$. -/
def IsUniqueExactLStarFSol {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, Y ≠ X → lStarF X < lStarF Y

/-- Definitional unfolding of `LowRankLStarF.IsUniqueExactLStarFSol`. -/
theorem isUniqueExactLStarFSol_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (X : Matrix (Fin m) (Fin n) ℝ) :
    IsUniqueExactLStarFSol A b X ↔
      X ∈ feasibleSet A b ∧ ∀ Y ∈ feasibleSet A b, Y ≠ X → lStarF X < lStarF Y := Iff.rfl

/-- Every unique global minimizer of exact constrained $L_{*-F}$ minimization is a global
minimizer. -/
theorem IsUniqueExactLStarFSol.isExactLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ}
    (h : IsUniqueExactLStarFSol A b X) : IsExactLStarFSol A b X :=
  ⟨h.1, fun Y hY ↦ by
    by_cases hYX : Y = X
    · subst hYX; exact le_rfl
    · exact (h.2 Y hY hYX).le⟩

/-- Noisy residual-ball feasible set
$\{X \in \mathbb{R}^{m \times n} \mid \|A(X) - b\|_2 \le \varepsilon\}$. -/
def noisyFeasibleSet {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (ε : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | ‖A X - b‖ ≤ ε}

/-- Definitional unfolding of `LowRankLStarF.noisyFeasibleSet`. -/
theorem noisyFeasibleSet_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (ε : ℝ) :
    noisyFeasibleSet A b ε = {X | ‖A X - b‖ ≤ ε} := rfl

@[simp, grind =]
theorem mem_noisyFeasibleSet_iff {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {ε : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ noisyFeasibleSet A b ε ↔ ‖A X - b‖ ≤ ε := Iff.rfl

/-- Global optimality predicate for noisy residual-constrained $L_{*-F}$ minimization
$\min_{X} (\|X\|_* - \|X\|_F)$ subject to $\|A(X) - b\|_2 \le \varepsilon$. -/
def IsNoisyLStarFSol {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (ε : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X ∈ noisyFeasibleSet A b ε ∧ ∀ Y ∈ noisyFeasibleSet A b ε, lStarF X ≤ lStarF Y

/-- Definitional unfolding of `LowRankLStarF.IsNoisyLStarFSol`. -/
theorem isNoisyLStarFSol_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (ε : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    IsNoisyLStarFSol A b ε X ↔
      X ∈ noisyFeasibleSet A b ε ∧ ∀ Y ∈ noisyFeasibleSet A b ε, lStarF X ≤ lStarF Y := Iff.rfl

/-- Regularized unconstrained $L_{*-F}$ objective
$\mathcal{J}_\lambda(X) = \|X\|_* - \|X\|_F + \frac{1}{2\lambda}\|A(X) - b\|_2^2$. -/
noncomputable def regLStarFObj {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (lam : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  lStarF X + (1 / (2 * lam)) * ‖A X - b‖ ^ 2

/-- Definitional unfolding of `LowRankLStarF.regLStarFObj`. -/
theorem regLStarFObj_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (lam : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    regLStarFObj A b lam X = lStarF X + (1 / (2 * lam)) * ‖A X - b‖ ^ 2 := rfl

/-- Unconstrained global optimality predicate for regularized $L_{*-F}$ minimization
$\min_{X \in \mathbb{R}^{m \times n}} \mathcal{J}_\lambda(X)$. -/
def IsRegLStarFSol {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (lam : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ Y : Matrix (Fin m) (Fin n) ℝ, regLStarFObj A b lam X ≤ regLStarFObj A b lam Y

/-- Definitional unfolding of `LowRankLStarF.IsRegLStarFSol`. -/
theorem isRegLStarFSol_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (lam : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    IsRegLStarFSol A b lam X ↔
      ∀ Y : Matrix (Fin m) (Fin n) ℝ, regLStarFObj A b lam X ≤ regLStarFObj A b lam Y :=
  Iff.rfl

end ObjectiveAndProblems

/-! ### 2. Rectangular Diagonal Operator, Singular-Value Vector, and Rank-$r$ Approximations -/

section RectDiagAndSVD

/-- Rectangular main-diagonal linear embedding $\mathcal{D} : \mathbb{R}^{\min(m, n)} \to
\mathbb{R}^{m \times n}$ placing $x_i$ on $(i, i)$ and $0$ off the main diagonal. -/
def rectDiag (m n : ℕ) : (Fin (min m n) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun x := Matrix.of fun i j ↦ if h : i.1 = j.1 then x ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Definitional unfolding of `LowRankLStarF.rectDiag`. -/
theorem rectDiag_def (m n : ℕ) (x : Fin (min m n) → ℝ) :
    rectDiag m n x =
      Matrix.of fun i j ↦ if h : i.1 = j.1 then x ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 :=
  rfl

@[simp, grind =]
theorem rectDiag_apply (m n : ℕ) (x : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag m n x i j =
      if h : i.1 = j.1 then x ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 :=
  rfl

@[simp, grind =]
theorem rectDiag_transpose (m n : ℕ) (x : Fin (min m n) → ℝ) :
    (rectDiag m n x)ᵀ = rectDiag n m (x ∘ Fin.cast (min_comm n m)) := by
  ext j i
  simp only [Matrix.transpose_apply, rectDiag_apply, Function.comp_apply]
  by_cases h : j.1 = i.1
  · rw [dite_eq_left h, dite_eq_left h.symm]
    congr 1; exact Fin.ext h.symm
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h)]

@[simp, grind =]
theorem fullSVD_sigmaMatrix_eq_rectDiag {m n : ℕ} (D : Matrix.FullSVD m n) :
    D.sigmaMatrix = rectDiag m n D.s := rfl

/-- Reconstruction of `U * rectDiag m n σ * Vᵀ` as a compact SVD evaluation. -/
theorem mul_rectDiag_mul_transpose_eq_compact {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin (min m n) → ℝ) :
    U * rectDiag m n σ * Vᵀ =
      (⟨U, σ, V⟩ : Matrix.FullSVD m n).toThin.eval := by
  have heq : (⟨U, σ, V⟩ : Matrix.FullSVD m n).eval = U * rectDiag m n σ * Vᵀ := rfl
  rw [← heq, Matrix.FullSVD.toThin_eval]

private lemma submatrix_isOrthonormalCols_of_orthogonal {p q : ℕ} (hpq : q ≤ p)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (Q.submatrix id (Fin.castLE hpq))ᵀ * Q.submatrix id (Fin.castLE hpq) = 1 := by
  have hQgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ
  ext a b
  have hab : (Qᵀ * Q) (Fin.castLE hpq a) (Fin.castLE hpq b) =
      (1 : Matrix (Fin p) (Fin p) ℝ) (Fin.castLE hpq a) (Fin.castLE hpq b) :=
    congrFun (congrFun hQgram _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hpq).eq_iff] using hab

/-- Injectivity of `σ ↦ U * rectDiag m n σ * Vᵀ` when `U ∈ O(m)` and `V ∈ O(n)`. -/
theorem mul_rectDiag_mul_transpose_injective {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Injective (fun σ : Fin (min m n) → ℝ ↦ U * rectDiag m n σ * Vᵀ) := by
  intro σ₁ σ₂ heq
  dsimp only at heq
  have hUl : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVl : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hdiag : rectDiag m n σ₁ = rectDiag m n σ₂ := by
    calc rectDiag m n σ₁
        = (Uᵀ * U) * rectDiag m n σ₁ * (Vᵀ * V) := by rw [hUl, hVl, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * rectDiag m n σ₁ * Vᵀ) * V := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (U * rectDiag m n σ₂ * Vᵀ) * V := by rw [heq]
      _ = (Uᵀ * U) * rectDiag m n σ₂ * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = rectDiag m n σ₂ := by rw [hUl, hVl, Matrix.one_mul, Matrix.mul_one]
  ext k
  have hk := congrFun (congrFun hdiag (Fin.castLE (min_le_left m n) k))
    (Fin.castLE (min_le_right m n) k)
  simpa [rectDiag_apply] using hk

/-- Frobenius inner product of two matrices in simultaneous `(U, V)` diagonal coordinates. -/
theorem frobenius_inner_mul_rectDiag_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (σ γ : Fin (min m n) → ℝ) :
    ⟪U * rectDiag m n σ * Vᵀ, U * rectDiag m n γ * Vᵀ⟫_ℝ =
      ∑ k : Fin (min m n), σ k * γ k := by
  have hUgram := submatrix_isOrthonormalCols_of_orthogonal (min_le_left m n) hU
  have hVgram := submatrix_isOrthonormalCols_of_orthogonal (min_le_right m n) hV
  let U₁ := U.submatrix id (Fin.castLE (min_le_left m n))
  let V₁ := V.submatrix id (Fin.castLE (min_le_right m n))
  rw [mul_rectDiag_mul_transpose_eq_compact, mul_rectDiag_mul_transpose_eq_compact,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  change ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₁ * Matrix.diagonal γ * V₁ᵀ)).trace =
    ∑ k : Fin (min m n), σ k * γ k
  calc ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₁ * Matrix.diagonal γ * V₁ᵀ)).trace
      = (V₁ * (Matrix.diagonal σ * (U₁ᵀ * U₁) * Matrix.diagonal γ * V₁ᵀ)).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
    _ = ((Matrix.diagonal σ * Matrix.diagonal γ) * (V₁ᵀ * V₁)).trace := by
        rw [hUgram, Matrix.mul_one, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun k ↦ σ k * γ k)).trace := by
        rw [hVgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = ∑ k : Fin (min m n), σ k * γ k := Matrix.trace_diagonal _

/-- Squared Frobenius norm of `U * rectDiag m n σ * Vᵀ` for orthogonal `U, V`. -/
theorem frobNorm_sq_mul_rectDiag_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (σ : Fin (min m n) → ℝ) :
    frobNorm (U * rectDiag m n σ * Vᵀ) ^ 2 = ∑ k : Fin (min m n), σ k ^ 2 := by
  rw [frobNorm_def, ← real_inner_self_eq_norm_sq, frobenius_inner_mul_rectDiag_mul_transpose hU hV]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq (σ _)).symm

/-- Frobenius norm of `U * rectDiag m n σ * Vᵀ` equals `√(∑ k, σ k ^ 2)`. -/
theorem frobNorm_mul_rectDiag_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (σ : Fin (min m n) → ℝ) :
    frobNorm (U * rectDiag m n σ * Vᵀ) = Real.sqrt (∑ k : Fin (min m n), σ k ^ 2) := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [frobNorm_sq_mul_rectDiag_mul_transpose hU hV,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Nuclear norm of `U * rectDiag m n σ * Vᵀ` for orthogonal `U, V` and signed `σ`. -/
theorem nuclearNorm_mul_rectDiag_mul_transpose_abs {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (σ : Fin (min m n) → ℝ) :
    Matrix.nuclearNorm (U * rectDiag m n σ * Vᵀ) = ∑ k : Fin (min m n), |σ k| := by
  have hUgram := submatrix_isOrthonormalCols_of_orthogonal (min_le_left m n) hU
  have hVgram := submatrix_isOrthonormalCols_of_orthogonal (min_le_right m n) hV
  rw [mul_rectDiag_mul_transpose_eq_compact]
  change Matrix.nuclearNorm
    ((U.submatrix id (Fin.castLE (min_le_left m n))) * Matrix.diagonal σ *
      (V.submatrix id (Fin.castLE (min_le_right m n)))ᵀ) = ∑ k : Fin (min m n), |σ k|
  rw [Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hVgram,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hUgram, Matrix.nuclearNorm_diagonal]

/-- Nuclear norm of `U * rectDiag m n σ * Vᵀ` for orthogonal `U, V` and nonnegative `σ`. -/
theorem nuclearNorm_mul_rectDiag_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin (min m n) → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hσ : ∀ k, 0 ≤ σ k) :
    Matrix.nuclearNorm (U * rectDiag m n σ * Vᵀ) = ∑ k : Fin (min m n), σ k := by
  rw [nuclearNorm_mul_rectDiag_mul_transpose_abs hU hV]
  exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hσ k)

/-- $L_{*-F}$ objective on orthogonal rectangular diagonal matrices with nonnegative entries. -/
theorem lStarF_mul_rectDiag_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin (min m n) → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hσ : ∀ k, 0 ≤ σ k) :
    lStarF (U * rectDiag m n σ * Vᵀ) =
      (∑ k : Fin (min m n), σ k) - Real.sqrt (∑ k : Fin (min m n), σ k ^ 2) := by
  rw [lStarF, nuclearNorm_mul_rectDiag_mul_transpose hU hV hσ,
    frobNorm_mul_rectDiag_mul_transpose hU hV]

/-- Matrix rank of `U * rectDiag m n σ * Vᵀ` equals the support cardinality `|{k | σ k ≠ 0}|`. -/
theorem rank_mul_rectDiag_mul_transpose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (σ : Fin (min m n) → ℝ) :
    (U * rectDiag m n σ * Vᵀ).rank =
      (Finset.univ.filter fun k : Fin (min m n) ↦ σ k ≠ 0).card := by
  have hUgram := submatrix_isOrthonormalCols_of_orthogonal (min_le_left m n) hU
  have hVgram := submatrix_isOrthonormalCols_of_orthogonal (min_le_right m n) hV
  rw [mul_rectDiag_mul_transpose_eq_compact]
  change ((U.submatrix id (Fin.castLE (min_le_left m n))) * Matrix.diagonal σ *
      (V.submatrix id (Fin.castLE (min_le_right m n)))ᵀ).rank =
    (Finset.univ.filter fun k : Fin (min m n) ↦ σ k ≠ 0).card
  rw [Matrix.rank_mul_transpose_of_transpose_mul_self hVgram,
    Matrix.rank_mul_left_of_transpose_mul_self hUgram, Matrix.rank_diagonal, Fintype.card_subtype]

/-- Disjointly supported diagonal matrices in simultaneous `(U, V)` coordinates have
vanishing row and column cross-products `A * Bᵀ = 0` and `Aᵀ * B = 0`. -/
theorem mul_transpose_rectDiag_eq_zero_of_disjoint {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {σ γ : Fin (min m n) → ℝ} (hdisj : ∀ k, σ k * γ k = 0) :
    (U * rectDiag m n σ * Vᵀ) * (U * rectDiag m n γ * Vᵀ)ᵀ = 0 ∧
      (U * rectDiag m n σ * Vᵀ)ᵀ * (U * rectDiag m n γ * Vᵀ) = 0 := by
  have hUl : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVl : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hrect_mul : rectDiag m n σ * (rectDiag m n γ)ᵀ = 0 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.transpose_apply, rectDiag_apply, rectDiag_apply]
    by_cases h1 : i₁.1 = j.1 <;> by_cases h2 : i₂.1 = j.1
    · rw [dite_eq_left h1, dite_eq_left h2]
      have hidx : (⟨i₁.1, Nat.lt_min.2 ⟨i₁.2, h1 ▸ j.2⟩⟩ : Fin (min m n)) =
          ⟨i₂.1, Nat.lt_min.2 ⟨i₂.2, h2 ▸ j.2⟩⟩ := Fin.ext (h1.trans h2.symm)
      rw [hidx]
      exact hdisj _
    · rw [dite_eq_left h1, dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]
    · rw [dite_eq_right h1, zero_mul]
  have hrect_tmul : (rectDiag m n σ)ᵀ * rectDiag m n γ = 0 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.transpose_apply, rectDiag_apply, rectDiag_apply]
    by_cases h1 : i.1 = j₁.1 <;> by_cases h2 : i.1 = j₂.1
    · rw [dite_eq_left h1, dite_eq_left h2]
      have hidx : (⟨i.1, Nat.lt_min.2 ⟨i.2, h1 ▸ j₁.2⟩⟩ : Fin (min m n)) =
          ⟨i.1, Nat.lt_min.2 ⟨i.2, h2 ▸ j₂.2⟩⟩ := Fin.ext rfl
      rw [hidx]
      exact hdisj _
    · rw [dite_eq_left h1, dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]
    · rw [dite_eq_right h1, zero_mul]
  refine ⟨?_, ?_⟩
  · calc (U * rectDiag m n σ * Vᵀ) * (U * rectDiag m n γ * Vᵀ)ᵀ
        = U * rectDiag m n σ * (Vᵀ * V) * (rectDiag m n γ)ᵀ * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = U * (rectDiag m n σ * (rectDiag m n γ)ᵀ) * Uᵀ := by
          rw [hVl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hrect_mul, Matrix.mul_zero, Matrix.zero_mul]
  · calc (U * rectDiag m n σ * Vᵀ)ᵀ * (U * rectDiag m n γ * Vᵀ)
        = V * (rectDiag m n σ)ᵀ * (Uᵀ * U) * rectDiag m n γ * Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V * ((rectDiag m n σ)ᵀ * rectDiag m n γ) * Vᵀ := by
          rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hrect_tmul, Matrix.mul_zero, Matrix.zero_mul]

/-- The ordered singular-value vector $\sigma(X) : \mathrm{Fin}(\min(m, n)) \to \mathbb{R}$ of
`X : Matrix (Fin m) (Fin n) ℝ`, matching `Matrix.toEuclideanLin X |>.singularValues`. -/
noncomputable def singularValuesVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Fin (min m n) → ℝ :=
  fun i ↦ X.toEuclideanLin.singularValues i

/-- Definitional unfolding of `LowRankLStarF.singularValuesVec`. -/
theorem singularValuesVec_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    singularValuesVec X = fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i := rfl

@[simp, grind =]
theorem singularValuesVec_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    singularValuesVec X i = X.toEuclideanLin.singularValues i := rfl

/-- Nonnegativity `0 ≤ singularValuesVec X i` of ordered singular values. -/
theorem singularValuesVec_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    0 ≤ singularValuesVec X i :=
  X.toEuclideanLin.singularValues_nonneg i

/-- Nonincreasing monotonicity `Antitone (singularValuesVec X)` of ordered singular values. -/
theorem singularValuesVec_antitone {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (singularValuesVec X) :=
  fun _ _ hij ↦ X.toEuclideanLin.singularValues_antitone hij

/-- Every full ordered SVD `D` of `X` has singular-value vector `D.s = singularValuesVec X`. -/
theorem fullSVD_s_eq_singularValuesVec {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) :
    D.s = singularValuesVec X :=
  funext fun i ↦ hD.singularValues_eq i

/-- Existence of orthogonal frames `U ∈ O(m)` and `V ∈ O(n)` factoring
`X = U * rectDiag m n (singularValuesVec X) * Vᵀ`. -/
theorem exists_fullSVD_singularValuesVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      X = U * rectDiag m n (singularValuesVec X) * Vᵀ := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD X
  refine ⟨D.U, D.V, hD.1, hD.2.1, ?_⟩
  rw [← fullSVD_s_eq_singularValuesVec hD]
  exact hD.2.2.2.2

/-- Matrix rank equals the number of nonzero entries of `singularValuesVec X`. -/
theorem rank_eq_card_support_singularValuesVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    X.rank = (Finset.univ.filter fun i : Fin (min m n) ↦ singularValuesVec X i ≠ 0).card := by
  obtain ⟨U, V, hU, hV, hX⟩ := exists_fullSVD_singularValuesVec X
  conv_lhs => rw [hX]
  exact rank_mul_rectDiag_mul_transpose hU hV (singularValuesVec X)

/-- Index `i` belongs to `Function.support (singularValuesVec X)` if and only if `(i : ℕ) < X.rank`.
-/
theorem support_singularValuesVec_iff_lt_rank {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    i ∈ Function.support (singularValuesVec X) ↔ (i : ℕ) < X.rank := by
  rw [Function.mem_support, singularValuesVec_apply]
  have hpos_iff : 0 < X.toEuclideanLin.singularValues i ↔ X.toEuclideanLin.singularValues i ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (X.toEuclideanLin.singularValues_nonneg i) (Ne.symm hne)⟩
  rw [← hpos_iff]
  have hcan :=
    (Matrix.isFullSVD_canonicalFullSVD X).toOrderedThinSVD.singularValues_pos_iff_lt_rank i
  simpa only [Matrix.FullSVD.toThin_s,
    (Matrix.isFullSVD_canonicalFullSVD X).singularValues_eq i] using hcan

/-- Nuclear norm equals the sum of `singularValuesVec X`. -/
theorem nuclearNorm_eq_sum_singularValuesVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm X = ∑ i : Fin (min m n), singularValuesVec X i := by
  obtain ⟨U, V, hU, hV, hX⟩ := exists_fullSVD_singularValuesVec X
  conv_lhs => rw [hX]
  exact nuclearNorm_mul_rectDiag_mul_transpose hU hV (singularValuesVec_nonneg X)

/-- Frobenius norm equals the Euclidean $\ell_2$ norm of `singularValuesVec X`. -/
theorem frobNorm_eq_sqrt_sum_sq_singularValuesVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm X = Real.sqrt (∑ i : Fin (min m n), singularValuesVec X i ^ 2) := by
  obtain ⟨U, V, hU, hV, hX⟩ := exists_fullSVD_singularValuesVec X
  conv_lhs => rw [hX]
  exact frobNorm_mul_rectDiag_mul_transpose hU hV (singularValuesVec X)

/-- Squared Frobenius norm equals the sum of squares of `singularValuesVec X`. -/
theorem frobNorm_sq_eq_sum_sq_singularValuesVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm X ^ 2 = ∑ i : Fin (min m n), singularValuesVec X i ^ 2 := by
  obtain ⟨U, V, hU, hV, hX⟩ := exists_fullSVD_singularValuesVec X
  conv_lhs => rw [hX]
  exact frobNorm_sq_mul_rectDiag_mul_transpose hU hV (singularValuesVec X)

/-- Singular-value $\ell_1 - \ell_2$ identity
$\|X\|_* - \|X\|_F = \|\sigma(X)\|_1 - \|\sigma(X)\|_2$. -/
theorem lStarF_eq_sum_sub_sqrt_singularValuesVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    lStarF X = (∑ i : Fin (min m n), singularValuesVec X i) -
      Real.sqrt (∑ i : Fin (min m n), singularValuesVec X i ^ 2) := by
  rw [lStarF_def, ← frobNorm_def, nuclearNorm_eq_sum_singularValuesVec,
    frobNorm_eq_sqrt_sum_sq_singularValuesVec]

/-- Smallest positive singular value $\min_{i \in \mathrm{supp}(\sigma(X))} \sigma_i(X)$ for
nonzero $X$ (and $0$ when $X = 0$). -/
noncomputable def minPosSingularValueVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : 0 < X.rank then
    singularValuesVec X ⟨X.rank - 1, lt_of_lt_of_le (Nat.sub_lt h one_pos)
      (le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using X.rank_le_card_width))⟩
  else 0

/-- Definitional unfolding of `LowRankLStarF.minPosSingularValueVec`. -/
theorem minPosSingularValueVec_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    minPosSingularValueVec X =
      if h : 0 < X.rank then
        singularValuesVec X ⟨X.rank - 1, lt_of_lt_of_le (Nat.sub_lt h one_pos)
          (le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
            (by simpa only [Fintype.card_fin] using X.rank_le_card_width))⟩
      else 0 := rfl

/-- Strict positivity `0 < minPosSingularValueVec X` for any nonzero matrix `X ≠ 0`. -/
theorem minPosSingularValueVec_pos {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ≠ 0) :
    0 < minPosSingularValueVec X := by
  have hr : 0 < X.rank := Nat.pos_of_ne_zero fun h0 ↦ hX <| by
    have hs0 : ∀ i : Fin (min m n), singularValuesVec X i = 0 := fun i ↦ by
      by_contra hne
      have hlt := (support_singularValuesVec_iff_lt_rank X i).mp hne
      omega
    obtain ⟨U, V, _, _, hxeq⟩ := exists_fullSVD_singularValuesVec X
    have hD0 : rectDiag m n (singularValuesVec X) = 0 := by
      ext i j
      rw [rectDiag_apply]
      split_ifs with h
      · exact hs0 _
      · rfl
    rw [hxeq, hD0, Matrix.mul_zero, Matrix.zero_mul]
  rw [minPosSingularValueVec_def, dite_eq_left hr]
  have hsupp := (support_singularValuesVec_iff_lt_rank X
    ⟨X.rank - 1, lt_of_lt_of_le (Nat.sub_lt hr one_pos)
      (le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using X.rank_le_card_width))⟩).mpr (Nat.sub_lt hr one_pos)
  exact lt_of_le_of_ne (singularValuesVec_nonneg X _) (Ne.symm hsupp)

/-- `minPosSingularValueVec X` lower-bounds every nonzero singular value `singularValuesVec X i`. -/
theorem minPosSingularValueVec_le_of_mem_support {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin (min m n)} (hi : i ∈ Function.support (singularValuesVec X)) :
    minPosSingularValueVec X ≤ singularValuesVec X i := by
  have hlt := (support_singularValuesVec_iff_lt_rank X i).mp hi
  have hr : 0 < X.rank := lt_of_le_of_lt (Nat.zero_le _) hlt
  rw [minPosSingularValueVec_def, dite_eq_left hr]
  exact singularValuesVec_antitone X (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt))

/-- Rank-$r$ SVD truncation $U \mathcal{D}(x^r) V^\top$ of a full SVD `D`, keeping the leading
`r` singular values and zeroing all indices `≥ r`. -/
def svdRankTrunc {m n : ℕ} (D : Matrix.FullSVD m n) (r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  D.U * rectDiag m n (fun i ↦ if (i : ℕ) < r then D.s i else 0) * D.Vᵀ

/-- Definitional unfolding of `LowRankLStarF.svdRankTrunc`. -/
theorem svdRankTrunc_def {m n : ℕ} (D : Matrix.FullSVD m n) (r : ℕ) :
    svdRankTrunc D r =
      D.U * rectDiag m n (fun i ↦ if (i : ℕ) < r then D.s i else 0) * D.Vᵀ := rfl

/-- Canonical rank-$r$ approximation of `X` induced by `Matrix.canonicalFullSVD X`. -/
noncomputable def canonicalBestRankApprox {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  svdRankTrunc (Matrix.canonicalFullSVD X) r

/-- Definitional unfolding of `LowRankLStarF.canonicalBestRankApprox`. -/
theorem canonicalBestRankApprox_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    canonicalBestRankApprox X r = svdRankTrunc (Matrix.canonicalFullSVD X) r := rfl

/-- Best rank-$r$ approximation predicate: `Xr` equals the rank-$r$ truncation `svdRankTrunc D r`
for some full ordered orthogonal SVD `D` of `X`. -/
def IsBestRankApprox {m n : ℕ} (X Xr : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ D : Matrix.FullSVD m n, D.IsFullSVD X ∧ Xr = svdRankTrunc D r

/-- Definitional unfolding of `LowRankLStarF.IsBestRankApprox`. -/
theorem isBestRankApprox_def {m n : ℕ} (X Xr : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    IsBestRankApprox X Xr r ↔ ∃ D : Matrix.FullSVD m n, D.IsFullSVD X ∧ Xr = svdRankTrunc D r :=
  Iff.rfl

/-- For any full SVD `D` of `X`, `svdRankTrunc D r` satisfies `IsBestRankApprox X _ r`. -/
theorem isBestRankApprox_svdRankTrunc {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    IsBestRankApprox X (svdRankTrunc D r) r :=
  ⟨D, hD, rfl⟩

/-- `canonicalBestRankApprox X r` satisfies `IsBestRankApprox X (canonicalBestRankApprox X r) r`. -/
theorem isBestRankApprox_canonicalBestRankApprox {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    IsBestRankApprox X (canonicalBestRankApprox X r) r :=
  ⟨Matrix.canonicalFullSVD X, Matrix.isFullSVD_canonicalFullSVD X, rfl⟩

/-- Every rank-`r` SVD truncation `svdRankTrunc D r` has matrix rank at most `r`. -/
theorem rank_svdRankTrunc_le {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    (svdRankTrunc D r).rank ≤ r := by
  rw [svdRankTrunc_def, rank_mul_rectDiag_mul_transpose hD.1 hD.2.1]
  refine (Finset.card_le_card (t := Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < r)
    ?_).trans ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    exact hi.2 (ite_eq_right hnot)
  · rw [Fin.card_filter_val_lt]
    exact min_le_right _ _

private lemma sub_svdRankTrunc_eq {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    X - svdRankTrunc D r =
      D.U * rectDiag m n (fun i ↦ if r ≤ i.1 then singularValuesVec X i else 0) * D.Vᵀ := by
  have hX : X = D.U * rectDiag m n D.s * D.Vᵀ := hD.2.2.2.2
  conv_lhs => rw [hX]
  rw [svdRankTrunc_def, ← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub,
    fullSVD_s_eq_singularValuesVec hD]
  congr 2
  ext i
  by_cases hir : (i : ℕ) < r
  · simp [hir, Nat.not_le.mpr hir]
  · simp [hir, Nat.le_of_not_lt hir]

/-- Nuclear norm of the rank-`r` SVD truncation residual `X - svdRankTrunc D r` equals the tail
singular-value sum `∑_{i ≥ r} σ_i(X)`. -/
theorem nuclearNorm_sub_svdRankTrunc {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    Matrix.nuclearNorm (X - svdRankTrunc D r) =
      ∑ i : Fin (min m n) with r ≤ i.1, singularValuesVec X i := by
  rw [sub_svdRankTrunc_eq hD r, nuclearNorm_mul_rectDiag_mul_transpose hD.1 hD.2.1
    (fun i ↦ by split_ifs <;> first | exact singularValuesVec_nonneg X i | exact le_rfl)]
  rw [Finset.sum_filter]

/-- Frobenius norm of the rank-`r` SVD truncation residual `X - svdRankTrunc D r` equals
`√(∑_{i ≥ r} σ_i(X)^2)`. -/
theorem frobNorm_sub_svdRankTrunc {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    frobNorm (X - svdRankTrunc D r) =
      Real.sqrt (∑ i : Fin (min m n) with r ≤ i.1, singularValuesVec X i ^ 2) := by
  rw [sub_svdRankTrunc_eq hD r, frobNorm_mul_rectDiag_mul_transpose hD.1 hD.2.1,
    Finset.sum_filter]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  split_ifs <;> simp

/-- When `X.rank ≤ r`, the rank-`r` SVD truncation residual vanishes (`X - svdRankTrunc D r = 0`).
-/
theorem sub_svdRankTrunc_eq_zero_of_rank_le {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) {r : ℕ} (hr : X.rank ≤ r) :
    X - svdRankTrunc D r = 0 := by
  rw [← frobNorm_eq_zero_iff, frobNorm_sub_svdRankTrunc hD r]
  have hsum : ∑ i : Fin (min m n) with r ≤ i.1, singularValuesVec X i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hir : r ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hzero : singularValuesVec X i = 0 := by
      by_contra hne
      have hlt := (support_singularValuesVec_iff_lt_rank X i).mp hne
      omega
    rw [hzero]; ring
  rw [hsum, Real.sqrt_zero]

/-- Cauchy–Schwarz bound
`‖X - svdRankTrunc D r‖_* ≤ √(min m n - r) * frobNorm (X - svdRankTrunc D r)` relating the nuclear
and Frobenius norms of the rank-`r` SVD residual. -/
theorem nuclearNorm_sub_svdRankTrunc_le_sqrt_mul_frobNorm {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    Matrix.nuclearNorm (X - svdRankTrunc D r) ≤
      Real.sqrt ((min m n - r : ℕ) : ℝ) * frobNorm (X - svdRankTrunc D r) := by
  have htail_le : (X - svdRankTrunc D r).rank ≤ min m n - r := by
    rw [sub_svdRankTrunc_eq hD r, rank_mul_rectDiag_mul_transpose hD.1 hD.2.1]
    have hsub : (Finset.univ.filter fun k : Fin (min m n) ↦
        (if r ≤ k.1 then singularValuesVec X k else 0) ≠ 0) ⊆
        Finset.univ.filter fun k : Fin (min m n) ↦ r ≤ k.1 := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot
      exact hk.2 (ite_eq_right hnot)
    refine (Finset.card_le_card hsub).trans_eq ?_
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin (min m n) ↦ k.1 < r)
        (Finset.univ.filter fun k : Fin (min m n) ↦ r ≤ k.1) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
    have hunion : (Finset.univ.filter fun k : Fin (min m n) ↦ k.1 < r) ∪
        (Finset.univ.filter fun k : Fin (min m n) ↦ r ≤ k.1) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge k.1 r
    have htot : (Finset.univ.filter fun k : Fin (min m n) ↦ k.1 < r).card +
        (Finset.univ.filter fun k : Fin (min m n) ↦ r ≤ k.1).card = min m n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [Fin.card_filter_val_lt] at htot
    omega
  exact (Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius _).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr htail_le)) (frobNorm_nonneg _))

/-- Top-`k` magnitude coordinate support $x_{\max(k)}$ of a finite vector `x : Fin d → ℝ`,
choosing `{i : Fin d | i.1 < k}` directly when `x` is antitone and nonnegative, and using
`Matrix.exists_isTopMagnitudeSupport` in general. -/
noncomputable def topKSupport {d : ℕ} (k : ℕ) (x : Fin d → ℝ) : Finset (Fin d) := by
  classical
  exact if (Antitone x ∧ ∀ i, 0 ≤ x i) then Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k
  else Classical.choose (Matrix.exists_isTopMagnitudeSupport k x)

/-- Definitional unfolding of `LowRankLStarF.topKSupport`. -/
theorem topKSupport_def {d : ℕ} (k : ℕ) (x : Fin d → ℝ) :
    topKSupport k x =
      if (Antitone x ∧ ∀ i, 0 ≤ x i) then Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k
      else Classical.choose (Matrix.exists_isTopMagnitudeSupport k x) := by
  classical rfl

/-- On antitone nonnegative vectors `x : Fin d → ℝ`, `topKSupport k x` equals `{i | i.1 < k}`. -/
theorem topKSupport_eq_filter_of_antitone_nonneg {d : ℕ} (k : ℕ) {x : Fin d → ℝ}
    (hanti : Antitone x) (hnn : ∀ i, 0 ≤ x i) :
    topKSupport k x = Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k := by
  classical
  rw [topKSupport_def, ite_eq_left ⟨hanti, hnn⟩]

/-- `topKSupport k x` is a top-`k` magnitude support set for `x`. -/
theorem isTopMagnitudeSupport_topKSupport {d : ℕ} (k : ℕ) (x : Fin d → ℝ) :
    Matrix.IsTopMagnitudeSupport k x (topKSupport k x) := by
  classical
  by_cases h : Antitone x ∧ ∀ i, 0 ≤ x i
  · rw [topKSupport_def, ite_eq_left h, Matrix.isTopMagnitudeSupport_iff]
    refine ⟨?_, ?_⟩
    · rw [Fin.card_filter_val_lt, Fintype.card_fin, min_comm]
    · intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      have hij : i ≤ j := Fin.mk_le_mk.mpr (by
        have hi1 : i.1 < k := hi.2
        have hj1 : ¬ j.1 < k := fun hjlt ↦ hj ⟨Finset.mem_univ _, hjlt⟩
        omega)
      rw [abs_of_nonneg (h.2 j), abs_of_nonneg (h.2 i)]
      exact h.1 hij
  · rw [topKSupport_def, ite_eq_right h]
    exact Classical.choose_spec (Matrix.exists_isTopMagnitudeSupport k x)

/-- Exact cardinality `(topKSupport k x).card = min k d`. -/
theorem card_topKSupport {d : ℕ} (k : ℕ) (x : Fin d → ℝ) :
    (topKSupport k x).card = min k d := by
  simpa only [Fintype.card_fin] using
    (Matrix.isTopMagnitudeSupport_iff.mp (isTopMagnitudeSupport_topKSupport k x)).1

/-- Cardinality upper bound `(topKSupport k x).card ≤ k`. -/
theorem card_topKSupport_le {d : ℕ} (k : ℕ) (x : Fin d → ℝ) :
    (topKSupport k x).card ≤ k := by
  rw [card_topKSupport]; exact min_le_left _ _

end RectDiagAndSVD

/-! ### 3. Vector Restricted Isometry Constant -/

section VectorRIP

open PaperLib

/-- Column-submatrix characterization of `Matrix.IsRestrictedIsometry`: a matrix $A \in
\mathbb{R}^{m \times n}$ satisfies the $r$-RIP with $\delta \ge 0$ if and only if
$(1 - \delta)\|x\|_2^2 \le \|A_T x\|_2^2 \le (1 + \delta)\|x\|_2^2$ for every subset
$T \subseteq n$ with $|T| \le r$ and every $x \in \mathbb{R}^T$. -/
theorem isRestrictedIsometry_iff_submatrix {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {r : ℕ} {δ : ℝ} :
    A.IsRestrictedIsometry r δ ↔ 0 ≤ δ ∧
      ∀ (T : Finset n), T.card ≤ r → ∀ x : T → ℝ,
        (1 - δ) * Matrix.vecL2NormSq x ≤
          Matrix.vecL2NormSq ((A.submatrix id Subtype.val) *ᵥ x) ∧
        Matrix.vecL2NormSq ((A.submatrix id Subtype.val) *ᵥ x) ≤
          (1 + δ) * Matrix.vecL2NormSq x := by
  classical
  rw [Matrix.isRestrictedIsometry_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hT x ↦ ?_, fun h v hv ↦ ?_⟩
  · let v : n → ℝ := fun j ↦ if hj : j ∈ T then x ⟨j, hj⟩ else 0
    have hv : Matrix.IsSparseVec r v :=
      ⟨T, hT, fun j hj ↦ dite_eq_right hj⟩
    have hnorm : Matrix.vecL2NormSq v = Matrix.vecL2NormSq x := by
      rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
      symm
      calc ∑ j : T, x j ^ 2
          = ∑ j ∈ T.attach, v j.1 ^ 2 := by
            rw [Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.2]
        _ = ∑ j ∈ T, v j ^ 2 := T.sum_attach fun j ↦ v j ^ 2
        _ = ∑ j : n, v j ^ 2 :=
            Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [v, hj]
    have hmul : A *ᵥ v = (A.submatrix id Subtype.val) *ᵥ x := by
      ext i
      simp only [Matrix.mulVec, dotProduct]
      symm
      calc ∑ j : T, A.submatrix id Subtype.val i j * x j
          = ∑ j ∈ T.attach, A i j.1 * v j.1 := by
            rw [Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.2]
        _ = ∑ j ∈ T, A i j * v j := T.sum_attach fun j ↦ A i j * v j
        _ = ∑ j : n, A i j * v j :=
            Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [v, hj]
    simpa only [hnorm, hmul] using h v hv
  · rcases Matrix.isSparseVec_iff.mp hv with ⟨T, hT, hv0⟩
    let x : T → ℝ := fun j ↦ v j.1
    have hnorm : Matrix.vecL2NormSq x = Matrix.vecL2NormSq v := by
      rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def, Finset.univ_eq_attach]
      exact (T.sum_attach fun j ↦ v j ^ 2).trans
        (Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [hv0 j hj])
    have hmul : (A.submatrix id Subtype.val) *ᵥ x = A *ᵥ v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [Finset.univ_eq_attach]
      exact (T.sum_attach fun j ↦ A i j * v j).trans
        (Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [hv0 j hj])
    simpa only [hnorm, hmul] using h T hT x

/-- The $r$-restricted isometry constant $\delta_r(A)$ of a matrix $A \in \mathbb{R}^{m \times n}$,
defined as the smallest $\delta \ge 0$ satisfying `Matrix.IsRestrictedIsometry A r δ`. -/
noncomputable def vecIsometryConstant {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) : ℝ :=
  sInf {δ : ℝ | A.IsRestrictedIsometry r δ}

/-- Definitional unfolding of `LowRankLStarF.vecIsometryConstant`. -/
theorem vecIsometryConstant_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) :
    vecIsometryConstant A r = sInf {δ : ℝ | A.IsRestrictedIsometry r δ} := rfl

private lemma isClosed_isRestrictedIsometry {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) :
    IsClosed {δ : ℝ | A.IsRestrictedIsometry r δ} := by
  have heq : {δ : ℝ | A.IsRestrictedIsometry r δ} =
      Set.Ici (0 : ℝ) ∩ ⋂ v : {v : n → ℝ // Matrix.IsSparseVec r v},
        ({δ : ℝ | (1 - δ) * Matrix.vecL2NormSq v.1 ≤ Matrix.vecL2NormSq (A *ᵥ v.1)} ∩
          {δ : ℝ | Matrix.vecL2NormSq (A *ᵥ v.1) ≤ (1 + δ) * Matrix.vecL2NormSq v.1}) := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter,
      Subtype.forall, Matrix.isRestrictedIsometry_iff]
  rw [heq]
  refine isClosed_Ici.inter (isClosed_iInter fun v ↦ ?_)
  exact (isClosed_le ((continuous_const.sub continuous_id).mul continuous_const)
      continuous_const).inter
    (isClosed_le continuous_const ((continuous_const.add continuous_id).mul continuous_const))

private lemma isRestrictedIsometry_set_nonempty {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) :
    {δ : ℝ | A.IsRestrictedIsometry r δ}.Nonempty := by
  let C : ℝ := ∑ i : m, Matrix.vecL2NormSq (A i)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by
    rw [Matrix.vecL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨1 + C, Matrix.isRestrictedIsometry_iff.mpr ⟨by positivity, fun v _ ↦ ?_⟩⟩
  have hlo_v : 0 ≤ Matrix.vecL2NormSq v := by
    rw [Matrix.vecL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlo_Av : 0 ≤ Matrix.vecL2NormSq (A *ᵥ v) := by
    rw [Matrix.vecL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨(by nlinarith : (1 - (1 + C)) * Matrix.vecL2NormSq v ≤ 0).trans hlo_Av, ?_⟩
  have hrow : ∀ i : m, ((A *ᵥ v) i) ^ 2 ≤ Matrix.vecL2NormSq (A i) * Matrix.vecL2NormSq v := by
    intro i
    have hcs := Matrix.abs_dotProduct_le_vecL2Norm_mul (A i) v
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, Matrix.vecL2Norm_def, Matrix.vecL2Norm_def,
      Real.sq_sqrt (by rw [Matrix.vecL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt hlo_v] at hsq
    exact hsq
  have hsum : Matrix.vecL2NormSq (A *ᵥ v) ≤ C * Matrix.vecL2NormSq v := by
    rw [Matrix.vecL2NormSq_def]
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm
  nlinarith

/-- `vecIsometryConstant A r` is unconditionally the least element of
`{δ | A.IsRestrictedIsometry r δ}`. -/
theorem isLeast_isRestrictedIsometry_vecIsometryConstant {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) :
    IsLeast {δ : ℝ | A.IsRestrictedIsometry r δ} (vecIsometryConstant A r) := by
  have hne := isRestrictedIsometry_set_nonempty A r
  have hbdd : BddBelow {δ : ℝ | A.IsRestrictedIsometry r δ} := ⟨0, fun _ h ↦ h.delta_nonneg⟩
  exact ⟨(isClosed_isRestrictedIsometry A r).csInf_mem hne hbdd, fun _ h ↦ csInf_le hbdd h⟩

/-- Attainment: `A` satisfies `A.IsRestrictedIsometry r (vecIsometryConstant A r)`. -/
theorem isRestrictedIsometry_vecIsometryConstant {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) :
    A.IsRestrictedIsometry r (vecIsometryConstant A r) :=
  (isLeast_isRestrictedIsometry_vecIsometryConstant A r).1

/-- Nonnegativity of `vecIsometryConstant A r`. -/
theorem vecIsometryConstant_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) :
    0 ≤ vecIsometryConstant A r :=
  (isRestrictedIsometry_vecIsometryConstant A r).delta_nonneg

/-- Threshold equivalence `vecIsometryConstant A r ≤ δ ↔ A.IsRestrictedIsometry r δ`. -/
theorem vecIsometryConstant_le_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (r : ℕ) {δ : ℝ} :
    vecIsometryConstant A r ≤ δ ↔ A.IsRestrictedIsometry r δ :=
  ⟨fun h ↦ (isRestrictedIsometry_vecIsometryConstant A r).mono le_rfl h,
    fun h ↦ (isLeast_isRestrictedIsometry_vecIsometryConstant A r).2 h⟩

/-- Monotonicity of `vecIsometryConstant A` in the sparsity bound `r`. -/
theorem monotone_vecIsometryConstant {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    Monotone (vecIsometryConstant A) := fun _ _ hr ↦
  (vecIsometryConstant_le_iff A _).mpr
    ((isRestrictedIsometry_vecIsometryConstant A _).mono hr le_rfl)

end VectorRIP

end LowRankLStarF
