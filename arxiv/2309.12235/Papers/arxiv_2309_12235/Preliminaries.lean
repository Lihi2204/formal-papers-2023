module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ola Shorinwa and Mac Schwager, "Distributed Conjugate Gradient Method via Conjugate Direction
Tracking", arXiv:2309.12235 (v1), https://arxiv.org/abs/2309.12235. Original paper copyright
(c) 2023 Ola Shorinwa and Mac Schwager, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Preliminaries for Distributed Conjugate Gradient via Conjugate Direction Tracking

Foundational definitions and analytic, matrix-algebraic, and spectral-graph-theoretic
preliminaries for the Distributed Conjugate Gradient Method (`DC-Grad`).

## Main declarations

* **Row-mean and consensus violation**: `rowVec`, `ofRowVecs`, `replicateRowVec`, `avgMatrix`,
  `rowMean`, `rowMeanVec`, `consensusViolation`, `diagMean`, `diagMeanMatrix`, `diagViolation`,
  with idempotence, linearity, Frobenius/spectral norm bounds, trace inner-product identities,
  and diagonal-perturbation lower bounds.
* **Smoothness, conjugacy, coercivity, and stacked objectives**: `IsConjugate`, `IsLSmooth`,
  `IsCoercive`, `globalObj`, `aggObj`, `gradMatrix`, the descent lemma, convex first-order
  inequalities, the segment mean-value identity, and aggregate objective smoothness/coercivity.
* **Mixing matrices and graph weights**: `IsCompatibleMixingMatrix`, `IsMixingMatrix`,
  consensus convergence `IsMixingMatrix.tendsto_pow_avgMatrix`, `metropolisWeights`, and
  `laplacianWeights` with verification of double-stochasticity and strict spectral contraction.
* **Centralized CG parameters and Huber loss**: `betaHS`, `betaFR`, `betaPR`, `betaPRPlus`,
  and `huberLoss` with convexity, explicit derivative, `1`-Lipschitz derivative, and coercivity.

## Source correspondence

* `sections/preliminaries.tex` (`\label{sec:preliminaries}`,
  `arXiv:2309.12235v1`): row-mean and consensus violation notation, Definitions 1–4
  (`IsConjugate`, `ConvexOn`, `IsLSmooth`, `IsCoercive`), Assumption `\label{assm:mixing_matrix}`
  (`IsMixingMatrix`, `IsCompatibleMixingMatrix`), consensus convergence, and Metropolis–Hastings
  and Laplacian weight constructions.
* `sections/problem.tex`: global separable objective `globalObj`
  and centralized CG update parameters `betaHS`, `betaFR`, `betaPR`, `betaPRPlus`.
* `sections/distributed_algorithm.tex`: stacked objective `aggObj`, stacked gradient `gradMatrix`,
  Assumptions `\label{assm:convex_lipschitz}`–4, and Remark 1 (`isLSmooth_globalObj`).
* `sections/simulations.tex`:
  Huber loss `huberLoss` and its convexity, smoothness, and coercivity properties.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_12235

/-! ### 1. Row-Vector Conversions, Row-Mean, and Consensus Violation -/

section MatrixConsensus
variable {N n : ℕ}

/-- Extract the `i`-th row of an `N × n` real matrix as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def rowVec (X : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (X i)
/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def (X : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) : rowVec X i = WithLp.toLp 2 (X i) :=
  rfl
@[simp, grind =] theorem rowVec_apply (X : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) (j : Fin n) :
    rowVec X i j = X i j := rfl
@[simp, grind =] theorem rowVec_zero (i : Fin N) :
    rowVec (0 : Matrix (Fin N) (Fin n) ℝ) i = 0 := rfl
@[simp, grind =] theorem rowVec_add (X Y : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    rowVec (X + Y) i = rowVec X i + rowVec Y i := rfl
@[simp, grind =] theorem rowVec_sub (X Y : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    rowVec (X - Y) i = rowVec X i - rowVec Y i := rfl
@[simp, grind =] theorem rowVec_neg (X : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    rowVec (-X) i = -rowVec X i := rfl
@[simp, grind =] theorem rowVec_smul (c : ℝ) (X : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    rowVec (c • X) i = c • rowVec X i := rfl

/-- Stack `N` vectors in `EuclideanSpace ℝ (Fin n)` as the rows of an `N × n` real matrix. -/
def ofRowVecs (x : Fin N → EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x i j
/-- Definitional expansion of `ofRowVecs`. -/
theorem ofRowVecs_def (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ofRowVecs x = Matrix.of fun i j ↦ x i j := rfl
@[simp, grind =] theorem ofRowVecs_apply (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (j : Fin n) : ofRowVecs x i j = x i j := rfl
@[simp, grind =] theorem rowVec_ofRowVecs (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    rowVec (ofRowVecs x) i = x i := by ext j; rfl
@[simp, grind =] theorem ofRowVecs_rowVec (X : Matrix (Fin N) (Fin n) ℝ) :
    ofRowVecs (rowVec X) = X := by ext i j; rfl

/-- Replicate a vector `x ∈ ℝⁿ` across `N` rows, representing `1_N xᵀ`. -/
def replicateRowVec (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ x j
/-- Definitional expansion of `replicateRowVec`. -/
theorem replicateRowVec_def (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    replicateRowVec N x = Matrix.of fun _ j ↦ x j := rfl
@[simp, grind =] theorem replicateRowVec_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (j : Fin n) : replicateRowVec N x i j = x j := rfl
@[simp, grind =] theorem rowVec_replicateRowVec (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    rowVec (replicateRowVec N x) i = x := by ext j; rfl
@[simp, grind =] theorem replicateRowVec_zero (N : ℕ) :
    replicateRowVec N (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i j; rfl
@[simp, grind =] theorem replicateRowVec_add (N : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    replicateRowVec N (x + y) = replicateRowVec N x + replicateRowVec N y := by ext i j; rfl
@[simp, grind =] theorem replicateRowVec_sub (N : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    replicateRowVec N (x - y) = replicateRowVec N x - replicateRowVec N y := by ext i j; rfl
@[simp, grind =] theorem replicateRowVec_smul (N : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    replicateRowVec N (c • x) = c • replicateRowVec N x := by ext i j; rfl

/-- The `N × N` uniform averaging matrix `J = (1 / N) 1_N 1_Nᵀ`. -/
noncomputable def avgMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (N : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)
/-- Definitional expansion of `avgMatrix`. -/
theorem avgMatrix_def (N : ℕ) : avgMatrix N = (N : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
@[simp, grind =] theorem avgMatrix_apply (N : ℕ) (i j : Fin N) : avgMatrix N i j = (N : ℝ)⁻¹ := by
  simp [avgMatrix_def]
/-- The averaging matrix `avgMatrix N` is symmetric. -/
@[simp, grind =] theorem avgMatrix_transpose (N : ℕ) : (avgMatrix N)ᵀ = avgMatrix N := by
  ext i j; simp [avgMatrix_apply]
/-- For `N ≠ 0`, the averaging matrix `avgMatrix N` is idempotent: `J * J = J`. -/
@[simp, grind =] theorem avgMatrix_mul_self (N : ℕ) [NeZero N] :
    avgMatrix N * avgMatrix N = avgMatrix N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i j; simp only [Matrix.mul_apply, avgMatrix_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hN]

/-- The row-mean matrix `B̄ = avgMatrix N * B`, whose rows equal the row average of `B`. -/
noncomputable def rowMean (B : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  avgMatrix N * B
/-- Definitional expansion of `rowMean`. -/
theorem rowMean_def (B : Matrix (Fin N) (Fin n) ℝ) : rowMean B = avgMatrix N * B := rfl
@[simp, grind =] theorem rowMean_apply (B : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) (j : Fin n) :
    rowMean B i j = (N : ℝ)⁻¹ * ∑ k : Fin N, B k j := by
  simp [rowMean_def, Matrix.mul_apply, avgMatrix_apply, Finset.mul_sum]

/-- The common row vector `(1 / N) ∑ i, rowVec B i` of `rowMean B`. -/
noncomputable def rowMeanVec (B : Matrix (Fin N) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, rowVec B i
/-- Definitional expansion of `rowMeanVec`. -/
theorem rowMeanVec_def (B : Matrix (Fin N) (Fin n) ℝ) :
    rowMeanVec B = (N : ℝ)⁻¹ • ∑ i : Fin N, rowVec B i := rfl
@[simp, grind =] theorem rowMeanVec_apply (B : Matrix (Fin N) (Fin n) ℝ) (j : Fin n) :
    rowMeanVec B j = (N : ℝ)⁻¹ * ∑ i : Fin N, B i j := by simp [rowMeanVec_def, Finset.sum_apply]

/-- `rowMean B` is the row-replication of `rowMeanVec B`. -/
theorem rowMean_eq_replicateRowVec_rowMeanVec (B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean B = replicateRowVec N (rowMeanVec B) := by
  ext i j; simp [rowMean_apply, rowMeanVec_apply]
@[simp, grind =] theorem rowVec_rowMean (B : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    rowVec (rowMean B) i = rowMeanVec B := by
  rw [rowMean_eq_replicateRowVec_rowMeanVec, rowVec_replicateRowVec]
@[simp, grind =] theorem rowMeanVec_replicateRowVec [NeZero N] (x : EuclideanSpace ℝ (Fin n)) :
    rowMeanVec (replicateRowVec N x) = x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext j; simp only [rowMeanVec_apply, replicateRowVec_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hN]
@[simp, grind =] theorem rowMean_replicateRowVec [NeZero N] (x : EuclideanSpace ℝ (Fin n)) :
    rowMean (replicateRowVec N x) = replicateRowVec N x := by
  rw [rowMean_eq_replicateRowVec_rowMeanVec, rowMeanVec_replicateRowVec]
@[simp, grind =] theorem rowMean_rowMean [NeZero N] (B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (rowMean B) = rowMean B := by
  rw [rowMean_def, rowMean_def, ← Matrix.mul_assoc, avgMatrix_mul_self]
@[simp, grind =] theorem rowMean_zero : rowMean (0 : Matrix (Fin N) (Fin n) ℝ) = 0 := by
  simp [rowMean_def]
@[simp, grind =] theorem rowMean_add (A B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (A + B) = rowMean A + rowMean B := by simp [rowMean_def, Matrix.mul_add]
@[simp, grind =] theorem rowMean_sub (A B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (A - B) = rowMean A - rowMean B := by simp [rowMean_def, Matrix.mul_sub]
@[simp, grind =] theorem rowMean_neg (A : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (-A) = -rowMean A := by simp [rowMean_def]
@[simp, grind =] theorem rowMean_smul (c : ℝ) (A : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (c • A) = c • rowMean A := by simp [rowMean_def]

/-- The consensus violation matrix `B̃ = B - rowMean B`. -/
noncomputable def consensusViolation (B : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  B - rowMean B
/-- Definitional expansion of `consensusViolation`. -/
theorem consensusViolation_def (B : Matrix (Fin N) (Fin n) ℝ) :
    consensusViolation B = B - rowMean B := rfl
@[simp, grind =] theorem consensusViolation_apply (B : Matrix (Fin N) (Fin n) ℝ) (i : Fin N)
    (j : Fin n) : consensusViolation B i j = B i j - rowMean B i j := rfl
@[simp, grind =] theorem rowMean_add_consensusViolation (B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean B + consensusViolation B = B := by rw [consensusViolation_def, add_sub_cancel]
/-- Decomposition `consensusViolation B + rowMean B = B`. -/
theorem consensusViolation_add_rowMean (B : Matrix (Fin N) (Fin n) ℝ) :
    consensusViolation B + rowMean B = B := by rw [consensusViolation_def, sub_add_cancel]
@[simp, grind =] theorem rowMean_consensusViolation [NeZero N] (B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (consensusViolation B) = 0 := by
  rw [consensusViolation_def, rowMean_sub, rowMean_rowMean, sub_self]
@[simp, grind =] theorem consensusViolation_zero :
    consensusViolation (0 : Matrix (Fin N) (Fin n) ℝ) = 0 := by simp [consensusViolation_def]
@[simp, grind =] theorem consensusViolation_add (A B : Matrix (Fin N) (Fin n) ℝ) :
    consensusViolation (A + B) = consensusViolation A + consensusViolation B := by
  rw [consensusViolation_def, consensusViolation_def, consensusViolation_def, rowMean_add]; abel
@[simp, grind =] theorem consensusViolation_sub (A B : Matrix (Fin N) (Fin n) ℝ) :
    consensusViolation (A - B) = consensusViolation A - consensusViolation B := by
  rw [consensusViolation_def, consensusViolation_def, consensusViolation_def, rowMean_sub]; abel
@[simp, grind =] theorem consensusViolation_neg (A : Matrix (Fin N) (Fin n) ℝ) :
    consensusViolation (-A) = -consensusViolation A := by
  rw [consensusViolation_def, consensusViolation_def, rowMean_neg]; abel
@[simp, grind =] theorem consensusViolation_smul (c : ℝ) (A : Matrix (Fin N) (Fin n) ℝ) :
    consensusViolation (c • A) = c • consensusViolation A := by
  rw [consensusViolation_def, consensusViolation_def, rowMean_smul, smul_sub]
@[simp, grind =] theorem consensusViolation_replicateRowVec [NeZero N]
    (x : EuclideanSpace ℝ (Fin n)) : consensusViolation (replicateRowVec N x) = 0 := by
  rw [consensusViolation_def, rowMean_replicateRowVec, sub_self]

/-- The average of a scalar vector `v : Fin N → ℝ` across agents. -/
noncomputable def diagMean (v : Fin N → ℝ) : ℝ := (∑ i : Fin N, v i) / (N : ℝ)
/-- Definitional expansion of `diagMean`. -/
theorem diagMean_def (v : Fin N → ℝ) : diagMean v = (∑ i : Fin N, v i) / (N : ℝ) := rfl

/-- The scalar multiple of the identity matrix `(diagMean v) • I_N`. -/
noncomputable def diagMeanMatrix (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  diagMean v • (1 : Matrix (Fin N) (Fin N) ℝ)
/-- Definitional expansion of `diagMeanMatrix`. -/
theorem diagMeanMatrix_def (v : Fin N → ℝ) :
    diagMeanMatrix v = diagMean v • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl
@[simp, grind =] theorem diagMeanMatrix_mul (v : Fin N → ℝ) (B : Matrix (Fin N) (Fin n) ℝ) :
    diagMeanMatrix v * B = diagMean v • B := by
  rw [diagMeanMatrix_def, Matrix.smul_mul, Matrix.one_mul]

/-- The diagonal consensus-violation matrix `diag(v) - (diagMean v) • I_N`. -/
noncomputable def diagViolation (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal v - diagMeanMatrix v
/-- Definitional expansion of `diagViolation`. -/
theorem diagViolation_def (v : Fin N → ℝ) :
    diagViolation v = Matrix.diagonal v - diagMeanMatrix v := rfl
/-- `diagViolation v` is the diagonal matrix with entries `v i - diagMean v`. -/
theorem diagViolation_eq_diagonal (v : Fin N → ℝ) :
    diagViolation v = Matrix.diagonal fun i ↦ v i - diagMean v := by
  ext i j; by_cases h : i = j <;> simp [diagViolation_def, diagMeanMatrix_def, h]

/-- The row-mean of `diag(v) * B` decomposes into `diagMeanMatrix v * rowMean B` plus the
row-mean of the cross-violation product `diagViolation v * consensusViolation B`. -/
theorem rowMean_diagonal_mul_eq [NeZero N] (v : Fin N → ℝ) (B : Matrix (Fin N) (Fin n) ℝ) :
    rowMean (Matrix.diagonal v * B) =
      diagMeanMatrix v * rowMean B + rowMean (diagViolation v * consensusViolation B) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : ∑ k : Fin N, (v k - diagMean v) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      diagMean_def]; field_simp [hN]; ring
  have hcross1 : rowMean (diagMeanMatrix v * consensusViolation B) = 0 := by
    rw [diagMeanMatrix_mul, rowMean_smul, rowMean_consensusViolation, smul_zero]
  have hcross2 : rowMean (diagViolation v * rowMean B) = 0 := by
    ext i j
    simp only [rowMean_apply, diagViolation_eq_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
    rw [← Finset.sum_mul, hsum, zero_mul, mul_zero]
  conv_lhs =>
    rw [show Matrix.diagonal v = diagMeanMatrix v + diagViolation v by
          rw [diagViolation_def, add_sub_cancel],
        ← rowMean_add_consensusViolation B]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, rowMean_add, rowMean_add, rowMean_add,
    hcross1, hcross2, diagMeanMatrix_mul, rowMean_smul, rowMean_rowMean]; abel

/-! ### 2. Frobenius Norm, Spectral Norm, and Trace Identities -/

/-- The squared Frobenius norm of `B` equals the sum of squared Euclidean norms of its rows. -/
theorem frobenius_norm_sq_eq_sum_rowVec_sq (B : Matrix (Fin N) (Fin n) ℝ) :
    ‖B‖ ^ 2 = ∑ i : Fin N, ‖rowVec B i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [rowVec_apply, sq]

/-- The Frobenius norm of a replicated row `1_N xᵀ` equals `√N * ‖x‖`. -/
theorem frobenius_norm_replicateRowVec (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖replicateRowVec N x‖ = Real.sqrt N * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum_rowVec_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp [rowVec_replicateRowVec]

/-- The spectral norm of a replicated row `1_N xᵀ` equals `√N * ‖x‖`. -/
theorem spectralNorm_replicateRowVec (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.spectralNorm (replicateRowVec N x) = Real.sqrt N * ‖x‖ := by
  refine le_antisymm
    ((Matrix.spectralNorm_le_frobenius_norm _).trans_eq (frobenius_norm_replicateRowVec N x)) ?_
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero]; exact Matrix.spectralNorm_nonneg _
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm (replicateRowVec N x) x
    have hval : ‖(replicateRowVec N x).toEuclideanLin x‖ = Real.sqrt N * ‖x‖ ^ 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      have hcoord : ∀ i : Fin N, ((replicateRowVec N x).toEuclideanLin x).ofLp i = ‖x‖ ^ 2 := by
        intro i; change (replicateRowVec N x *ᵥ x.ofLp) i = ‖x‖ ^ 2
        rw [Matrix.mulVec, dotProduct, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [replicateRowVec_apply, sq]
      simp [hcoord, pow_succ]
    rw [hval] at hbound; nlinarith

/-- The spectral norm of `avgMatrix N` is at most `1`. -/
theorem spectralNorm_avgMatrix_le_one (N : ℕ) : Matrix.spectralNorm (avgMatrix N) ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
    have : x = 0 := Subsingleton.elim _ _; simp [this]
  · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcs : (∑ j : Fin N, x.ofLp j) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, (x.ofLp j) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ x.ofLp j)
    have hcoord : ∀ i : Fin N,
        ((avgMatrix N).toEuclideanLin x).ofLp i = (N : ℝ)⁻¹ * ∑ j : Fin N, x.ofLp j := fun i ↦ by
      change (avgMatrix N *ᵥ x.ofLp) i = _
      simp [Matrix.mulVec, dotProduct, avgMatrix_apply, Finset.mul_sum]
    calc
      ∑ i : Fin N, ‖((avgMatrix N).toEuclideanLin x).ofLp i‖ ^ 2
          = ∑ _i : Fin N, ((N : ℝ)⁻¹ * ∑ j : Fin N, x.ofLp j) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hcoord, Real.norm_eq_abs, sq_abs]
      _ = (N : ℝ)⁻¹ * (∑ j : Fin N, x.ofLp j) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
              field_simp [hN.ne']
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ∑ j : Fin N, (x.ofLp j) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := by
              rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- For `N ≠ 0`, the spectral norm of `avgMatrix N` equals `1`. -/
theorem spectralNorm_avgMatrix_eq_one (N : ℕ) [NeZero N] :
    Matrix.spectralNorm (avgMatrix N) = 1 := by
  refine le_antisymm (spectralNorm_avgMatrix_le_one N) ?_
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hu_pos : 0 < ‖u‖ := by
    have hsq : ‖u‖ ^ 2 = (N : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
    nlinarith [norm_nonneg u]
  have hfix : (avgMatrix N).toEuclideanLin u = u := by
    ext i; change (avgMatrix N *ᵥ u.ofLp) i = 1
    simp only [Matrix.mulVec, dotProduct, avgMatrix_apply, u, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_inv_cancel₀ hN.ne'
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (avgMatrix N) u
  rw [hfix] at hle; nlinarith

/-- Taking the row-mean does not increase the Frobenius norm. -/
theorem frobenius_norm_rowMean_le (B : Matrix (Fin N) (Fin n) ℝ) : ‖rowMean B‖ ≤ ‖B‖ := by
  rw [rowMean_def]
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul (avgMatrix N) B).trans
    ((mul_le_mul_of_nonneg_right (spectralNorm_avgMatrix_le_one N) (norm_nonneg B)).trans_eq
      (one_mul _))

/-- Orthogonal Pythagoras decomposition of the squared Frobenius norm into row-mean and
consensus-violation components. -/
theorem frobenius_norm_sq_eq_rowMean_add_consensusViolation [NeZero N]
    (B : Matrix (Fin N) (Fin n) ℝ) :
    ‖B‖ ^ 2 = ‖rowMean B‖ ^ 2 + ‖consensusViolation B‖ ^ 2 := by
  have horth : ⟪rowMean B, consensusViolation B⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hinner : ∑ i : Fin N, rowMean B i j * consensusViolation B i j =
        ((N : ℝ)⁻¹ * ∑ l : Fin N, B l j) * ∑ i : Fin N, consensusViolation B i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [rowMean_apply]
    have hrm : rowMean (consensusViolation B) ⟨0, NeZero.pos N⟩ j = 0 := by
      rw [rowMean_consensusViolation]; rfl
    rw [rowMean_apply] at hrm
    rw [hinner, (mul_eq_zero.mp hrm).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))), mul_zero]
  conv_lhs => rw [← rowMean_add_consensusViolation B]
  rw [norm_add_sq_real, horth]; ring

/-- The Frobenius norm of the consensus violation does not exceed `‖B‖`. -/
theorem frobenius_norm_consensusViolation_le (B : Matrix (Fin N) (Fin n) ℝ) :
    ‖consensusViolation B‖ ≤ ‖B‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Subsingleton.elim (consensusViolation B) 0, norm_zero]; exact norm_nonneg B
  · have : NeZero N := ⟨hN⟩
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    nlinarith [frobenius_norm_sq_eq_rowMean_add_consensusViolation B, sq_nonneg ‖rowMean B‖]

/-- The matrix trace inner product `(Aᵀ * B).trace` equals the sum of row inner products. -/
theorem trace_transpose_mul_eq_sum_inner (A B : Matrix (Fin N) (Fin n) ℝ) :
    (Aᵀ * B).trace = ∑ i : Fin N, ⟪rowVec A i, rowVec B i⟫_ℝ := by
  have hconj : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [← hconj, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, rowVec_apply, mul_comm]

/-- Cauchy–Schwarz inequality for the matrix trace inner product in Frobenius norm. -/
theorem abs_trace_transpose_mul_le (A B : Matrix (Fin N) (Fin n) ℝ) :
    |(Aᵀ * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have hconj : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [← hconj, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  exact abs_real_inner_le_norm A B

/-- Left multiplication by a bounded diagonal matrix scales the Frobenius norm by at most `C`. -/
theorem frobenius_norm_diagonal_mul_le {v : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, |v i| ≤ C) (B : Matrix (Fin N) (Fin n) ℝ) :
    ‖Matrix.diagonal v * B‖ ≤ C * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg B))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_rowVec_sq, frobenius_norm_sq_eq_sum_rowVec_sq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show rowVec (Matrix.diagonal v * B) i = v i • rowVec B i by
        ext j; simp [rowVec_apply, Matrix.diagonal_mul],
      norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2) (sq_nonneg _)

/-- The spectral norm of a diagonal matrix is bounded by any uniform bound `C ≥ 0` on its
diagonal entries. -/
theorem spectralNorm_diagonal_le {v : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, |v i| ≤ C) : Matrix.spectralNorm (Matrix.diagonal v) ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show ((Matrix.diagonal v).toEuclideanLin x).ofLp i = v i * x.ofLp i by
        change (Matrix.diagonal v *ᵥ x.ofLp) i = _; simp [Matrix.mulVec_diagonal],
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hv i) 2) (sq_nonneg _)

/-- If `0 ≤ v i ≤ C` for every `i`, then every deviation `|v i - diagMean v|` is bounded by `C`. -/
theorem abs_sub_diagMean_le [NeZero N] {v : Fin N → ℝ} {C : ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ C) (i : Fin N) : |v i - diagMean v| ≤ C := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hmean_nonneg : 0 ≤ diagMean v := div_nonneg (Finset.sum_nonneg fun k _ ↦ (hv k).1) hN.le
  have hmean_le : diagMean v ≤ C := by
    rw [diagMean_def, div_le_iff₀ hN]
    exact (Finset.sum_le_sum fun k _ ↦ (hv k).2).trans_eq (by simp [mul_comm])
  rw [abs_le]; constructor <;> linarith [(hv i).1, (hv i).2]

/-- Frobenius bound for multiplication by `diagViolation v` when `0 ≤ v i ≤ C`. -/
theorem frobenius_norm_diagViolation_mul_le [NeZero N] {v : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ C) (B : Matrix (Fin N) (Fin n) ℝ) :
    ‖diagViolation v * B‖ ≤ C * ‖B‖ := by
  rw [diagViolation_eq_diagonal]
  exact frobenius_norm_diagonal_mul_le hC (abs_sub_diagMean_le hv) B

/-- Reverse triangle inequality for the row-mean of a diagonal scaling `Matrix.diagonal v * B`
in Frobenius norm. -/
theorem frobenius_norm_rowMean_diagonal_mul_ge [NeZero N] (v : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) :
    |diagMean v| * ‖rowMean B‖ - ‖diagViolation v * consensusViolation B‖ ≤
      ‖rowMean (Matrix.diagonal v * B)‖ := by
  have htri : ‖diagMeanMatrix v * rowMean B‖ ≤
      ‖rowMean (Matrix.diagonal v * B)‖ + ‖rowMean (diagViolation v * consensusViolation B)‖ := by
    rw [show diagMeanMatrix v * rowMean B =
        rowMean (Matrix.diagonal v * B) - rowMean (diagViolation v * consensusViolation B) by
      rw [rowMean_diagonal_mul_eq v B, add_sub_cancel_right]]
    exact norm_sub_le _ _
  have hnorm1 : ‖diagMeanMatrix v * rowMean B‖ = |diagMean v| * ‖rowMean B‖ := by
    rw [diagMeanMatrix_mul, norm_smul, Real.norm_eq_abs]
  linarith [frobenius_norm_rowMean_le (diagViolation v * consensusViolation B)]

end MatrixConsensus

/-! ### 3. Conjugacy, Smoothness, Coercivity, and Stacked Objectives -/

section OptimizationPrelims
variable {N n : ℕ}

/-- Two vectors `a, b ∈ ℝⁿ` are conjugate with respect to `C ∈ ℝ^{n × n}` if `C` is symmetric
positive definite and `aᵀ C b = 0`. -/
def IsConjugate (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : Prop :=
  C.PosDef ∧ dotProduct a (C *ᵥ b) = 0
/-- Definitional expansion of `IsConjugate`. -/
theorem isConjugate_def (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    IsConjugate C a b = (C.PosDef ∧ dotProduct a (C *ᵥ b) = 0) := rfl
@[simp, grind =] theorem isConjugate_iff (C : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    IsConjugate C a b ↔ C.PosDef ∧ dotProduct a (C *ᵥ b) = 0 := Iff.rfl

/-- Conjugacy with respect to a symmetric positive-definite matrix is symmetric. -/
theorem IsConjugate.symm {C : Matrix (Fin n) (Fin n) ℝ} {a b : Fin n → ℝ}
    (h : IsConjugate C a b) : IsConjugate C b a := by
  refine ⟨h.1, ?_⟩
  have hsymm : Cᵀ = C := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.1.isHermitian
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsymm, h.2]

/-- A real-valued function `f : EuclideanSpace ℝ (Fin n) → ℝ` is `L`-smooth if `0 < L`,
`f` is differentiable everywhere, and its gradient is `L`-Lipschitz continuous. -/
def IsLSmooth (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖
/-- Definitional expansion of `IsLSmooth`. -/
theorem isLSmooth_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLSmooth L f =
      (0 < L ∧ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := rfl
@[simp, grind =] theorem isLSmooth_iff (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLSmooth L f ↔
      0 < L ∧ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- The gradient of an `L`-smooth function is continuous. -/
theorem IsLSmooth.continuous_gradient {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) : Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hf.1.le⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hf.2.2 x y).continuous

/-- Every `L`-smooth function is continuous. -/
theorem IsLSmooth.continuous {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) : Continuous f := hf.2.1.continuous

private theorem hasDerivAt_line_restriction {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪gradient f (x + t • v), v⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • v))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (x + t • v))) v) t :=
    (hf (x + t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa using hcomp

/-- **Descent lemma** for `L`-smooth functions:
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem IsLSmooth.apply_le_add_inner_add_half_mul_sq {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let v := y - x
  let ψ : ℝ → ℝ := fun t ↦
    f (x + t • v) - f x - t * ⟪gradient f x, v⟫_ℝ - (L / 2) * t ^ 2 * ‖v‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ - L * t * ‖v‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 := hasDerivAt_line_restriction hf.2.1 x v t
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, v⟫_ℝ) ⟪gradient f x, v⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient f x, v⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert (hp.const_mul (L / 2)).mul_const (‖v‖ ^ 2) using 1; ring
    convert ((h1.sub_const (f x)).sub h2).sub h3 using 1; simp only [ψ', inner_sub_left]
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := ψ') (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hlip := hf.2.2 (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hlip
    have hprod : ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ ≤ L * t * ‖v‖ ^ 2 := by
      calc
        ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ
            ≤ ‖gradient f (x + t • v) - gradient f x‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (L * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
        _ = L * t * ‖v‖ ^ 2 := by ring
    dsimp only [ψ']; linarith
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = f y - f x - ⟪gradient f x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 := by simp [ψ, v]
  linarith

/-- First-order convexity inequality for differentiable convex functions on `EuclideanSpace`. -/
theorem convex_firstOrder_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
    have hpt : x + (a * s + b * t) • (y - x) =
        a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
      calc
        x + (a * s + b * t) • (y - x)
            = (a + b) • x + (a * s) • (y - x) + (b * t) • (y - x) := by
                rw [hab, one_smul, add_smul, add_assoc]
        _ = a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
                simp only [smul_add, add_smul, mul_smul]; abel
    simpa [φ, hpt] using
      hconv.2 (Set.mem_univ (x + s • (y - x))) (Set.mem_univ (x + t • (y - x))) ha hb hab⟩
  have hderiv0 : HasDerivAt φ ⟪gradient f x, y - x⟫_ℝ 0 := by
    simpa [φ] using hasDerivAt_line_restriction hdiff x (y - x) 0
  have hslope :=
    hφ_conv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hderiv0
  simp only [slope_def_field, φ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero,
    div_one] at hslope
  linarith

/-- Segment mean-value identity for differentiable functions on `EuclideanSpace`. -/
theorem exists_segment_inner_gradient_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : Differentiable ℝ f) (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1, f y - f x = ⟪gradient f (x + ξ • (y - x)), y - x⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hφ_diff : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t :=
    fun t ↦ hasDerivAt_line_restriction hdiff x (y - x) t
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ) zero_lt_one
    (fun t _ ↦ (hφ_diff t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_diff t)
  refine ⟨ξ, ⟨hξ_mem.1.le, hξ_mem.2.le⟩, ?_⟩
  simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hξ_eq
  exact hξ_eq.symm

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is coercive if `f(x) → +∞` as `‖x‖ → ∞`. -/
def IsCoercive (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop
/-- Definitional expansion of `IsCoercive`. -/
theorem isCoercive_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCoercive f = Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop :=
  rfl

/-- Characterization of coercivity via explicit norm thresholds. -/
theorem isCoercive_iff_forall_exists (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCoercive f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → M ≤ f x := by
  rw [isCoercive_def, Filter.tendsto_atTop]
  constructor
  · intro h M
    rcases Filter.mem_cocompact.mp (h M) with ⟨K, hK, hKM⟩
    rcases hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) with ⟨R, hKR⟩
    refine ⟨R + 1, fun x hx ↦ hKM fun hmem ↦ ?_⟩
    have hball := hKR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball; linarith
  · intro h M
    rcases h M with ⟨R, hR⟩
    refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0),
      isCompact_closedBall _ _, fun x hx ↦ hR x ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact (le_max_left R 0).trans hx.le

/-- Any sequence on which a coercive function stays bounded above is norm-bounded. -/
theorem IsCoercive.exists_norm_le_of_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsCoercive f) {u : ℕ → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hu : ∀ k, f (u k) ≤ C) : ∃ R : ℝ, ∀ k, ‖u k‖ ≤ R := by
  rcases (isCoercive_iff_forall_exists f).mp hf (C + 1) with ⟨R, hR⟩
  exact ⟨R, fun k ↦ by by_contra hlt; linarith [hR (u k) (le_of_not_ge hlt), hu k]⟩

/-- The global separable objective `f(x) = (1 / N) ∑ i, f_i(x)`. -/
noncomputable def globalObj (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (∑ i : Fin N, f i x) / (N : ℝ)
/-- Definitional expansion of `globalObj`. -/
theorem globalObj_def (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : globalObj f x = (∑ i : Fin N, f i x) / (N : ℝ) := rfl

/-- The aggregate objective `f(X) = (1 / N) ∑ i, f_i(X_i)` evaluated on stacked local variables. -/
noncomputable def aggObj (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Matrix (Fin N) (Fin n) ℝ) : ℝ := (∑ i : Fin N, f i (rowVec X i)) / (N : ℝ)
/-- Definitional expansion of `aggObj`. -/
theorem aggObj_def (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Matrix (Fin N) (Fin n) ℝ) : aggObj f X = (∑ i : Fin N, f i (rowVec X i)) / (N : ℝ) := rfl
@[simp, grind =] theorem aggObj_replicateRowVec (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : aggObj f (replicateRowVec N x) = globalObj f x := by
  simp [aggObj_def, globalObj_def, rowVec_replicateRowVec]

/-- The stacked gradient matrix `g(X)` whose `i`-th row is `gradient (f i) (rowVec X i)`. -/
noncomputable def gradMatrix (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  ofRowVecs fun i ↦ gradient (f i) (rowVec X i)
/-- Definitional expansion of `gradMatrix`. -/
theorem gradMatrix_def (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Matrix (Fin N) (Fin n) ℝ) :
    gradMatrix f X = ofRowVecs fun i ↦ gradient (f i) (rowVec X i) := rfl
@[simp, grind =] theorem rowVec_gradMatrix (f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    rowVec (gradMatrix f X) i = gradient (f i) (rowVec X i) := by simp [gradMatrix_def]

/-- If every local objective `f i` is convex on `Set.univ`, then `globalObj f` is convex on
`Set.univ`. -/
theorem convexOn_globalObj {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) : ConvexOn ℝ Set.univ (globalObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [globalObj_def, div_eq_inv_mul]
  have hsum : ∑ i : Fin N, f i (a • x + b • y) ≤
      a * ∑ i : Fin N, f i x + b * ∑ i : Fin N, f i y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hf i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq (by ring)

/-- If every local objective `f i` is differentiable, then `globalObj f` is differentiable. -/
theorem differentiable_globalObj {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) : Differentiable ℝ (globalObj f) := fun x ↦ by
  rw [show globalObj f = fun y ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, f i y by
    ext y; rw [globalObj_def, div_eq_inv_mul]]
  exact (DifferentiableAt.fun_sum fun i _ ↦ hf i x).const_mul (N : ℝ)⁻¹

/-- The gradient of `globalObj f` equals the average of the local gradients. -/
theorem gradient_globalObj {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (globalObj f) x = (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (f i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin N, f i y)
      (∑ i : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (f i) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i x).hasGradientAt.hasFDerivAt
  have hmul : HasFDerivAt (globalObj f)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((N : ℝ)⁻¹ • ∑ i : Fin N, gradient (f i) x)) x := by
    rw [show globalObj f = (N : ℝ)⁻¹ • fun y ↦ ∑ i : Fin N, f i y by
          ext y; simp [globalObj_def, div_eq_inv_mul], map_smul, map_sum]
    exact hsum.const_smul (N : ℝ)⁻¹
  exact (hasGradientAt_iff_hasFDerivAt.mpr hmul).gradient

/-- At a consensus matrix `replicateRowVec N x`, the row-mean vector of `gradMatrix f` equals
`gradient (globalObj f) x`. -/
theorem rowMeanVec_gradMatrix_replicateRowVec {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : EuclideanSpace ℝ (Fin n)) :
    rowMeanVec (gradMatrix f (replicateRowVec N x)) = gradient (globalObj f) x := by
  rw [rowMeanVec_def, gradient_globalObj hf x]; simp [rowVec_gradMatrix, rowVec_replicateRowVec]

/-- If each local objective `f i` is `L_i`-smooth with `L_i ≤ L` and `0 < L`, then `globalObj f`
is `L`-smooth. -/
theorem isLSmooth_globalObj [NeZero N] {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_i : Fin N → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ i, IsLSmooth (L_i i) (f i)) (hL_le : ∀ i, L_i i ≤ L) :
    IsLSmooth L (globalObj f) := by
  have hdiff : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hf i).2.1
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨hL, differentiable_globalObj hdiff, fun x y ↦ ?_⟩
  rw [gradient_globalObj hdiff x, gradient_globalObj hdiff y, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN.le)]
  calc
    (N : ℝ)⁻¹ * ‖∑ i : Fin N, (gradient (f i) x - gradient (f i) y)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradient (f i) x - gradient (f i) y‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (L * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ ((hf i).2.2 x y).trans
                (mul_le_mul_of_nonneg_right (hL_le i) (norm_nonneg _)))
              (inv_nonneg.mpr hN.le)
    _ = L * ‖x - y‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-- The stacked gradient `gradMatrix f` is `L`-Lipschitz in Frobenius norm whenever each local
gradient is `L`-Lipschitz. -/
theorem frobenius_norm_gradMatrix_sub_le {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖)
    (X Y : Matrix (Fin N) (Fin n) ℝ) :
    ‖gradMatrix f X - gradMatrix f Y‖ ≤ L * ‖X - Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_rowVec_sq, frobenius_norm_sq_eq_sum_rowVec_sq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [rowVec_sub, rowVec_gradMatrix, rowVec_gradMatrix, rowVec_sub, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf i (rowVec X i) (rowVec Y i)) 2

/-- If `N ≠ 0` and every local objective `f i` is coercive, then `globalObj f` is coercive. -/
theorem isCoercive_globalObj [NeZero N] {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, IsCoercive (f i)) : IsCoercive (globalObj f) := by
  rw [isCoercive_iff_forall_exists]; intro M
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  choose R hR using fun i ↦ (isCoercive_iff_forall_exists (f i)).mp (hf i) M
  refine ⟨Finset.univ.sup' Finset.univ_nonempty R, fun x hx ↦ ?_⟩
  rw [globalObj_def, le_div_iff₀ hN]
  exact (by simp [mul_comm] : M * N = ∑ _i : Fin N, M).trans_le
    (Finset.sum_le_sum fun i _ ↦ hR i x ((Finset.le_sup' R (Finset.mem_univ i)).trans hx))

/-- Descent lemma for the aggregate objective `aggObj f` in Frobenius norm. -/
theorem aggObj_le_add_trace_add_half_mul_sq [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ∀ i, IsLSmooth L (f i))
    (X Y : Matrix (Fin N) (Fin n) ℝ) :
    aggObj f Y ≤ aggObj f X + ((N : ℝ)⁻¹) * ((gradMatrix f X)ᵀ * (Y - X)).trace +
      ((N : ℝ)⁻¹) * (L / 2) * ‖Y - X‖ ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [aggObj_def, aggObj_def, trace_transpose_mul_eq_sum_inner, frobenius_norm_sq_eq_sum_rowVec_sq]
  have hsum : ∑ i : Fin N, f i (rowVec Y i) ≤
      ∑ i : Fin N, f i (rowVec X i) +
        ∑ i : Fin N, ⟪rowVec (gradMatrix f X) i, rowVec (Y - X) i⟫_ℝ +
        (L / 2) * ∑ i : Fin N, ‖rowVec (Y - X) i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [rowVec_gradMatrix, rowVec_sub] using
        (hf i).apply_le_add_inner_add_half_mul_sq (rowVec X i) (rowVec Y i)
  simpa [div_eq_inv_mul, mul_add, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)

/-- Convex first-order upper bound for `aggObj f X - aggObj f Y` via the trace inner product. -/
theorem aggObj_sub_le_trace [NeZero N] {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hdiff : ∀ i, Differentiable ℝ (f i))
    (X Y : Matrix (Fin N) (Fin n) ℝ) :
    aggObj f X - aggObj f Y ≤ ((N : ℝ)⁻¹) * ((gradMatrix f X)ᵀ * (X - Y)).trace := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [aggObj_def, aggObj_def, trace_transpose_mul_eq_sum_inner]
  have hsum : ∑ i : Fin N, f i (rowVec X i) - ∑ i : Fin N, f i (rowVec Y i) ≤
      ∑ i : Fin N, ⟪rowVec (gradMatrix f X) i, rowVec (X - Y) i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := convex_firstOrder_le (hconv i) (hdiff i) (rowVec X i) (rowVec Y i)
    rw [rowVec_gradMatrix, rowVec_sub, ← neg_sub (rowVec Y i) (rowVec X i), inner_neg_right]
    linarith
  simpa [div_eq_inv_mul, mul_sub] using mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)

end OptimizationPrelims

/-! ### 4. Mixing Matrices, Consensus Convergence, and Concrete Graph Weights -/

section MixingMatrices
variable {N n : ℕ}

/-- A matrix `W : Matrix (Fin N) (Fin N) ℝ` is compatible with a graph `G` if `W i j = 0`
whenever `j ≠ i` and `i`, `j` are not adjacent in `G`. -/
def IsCompatibleMixingMatrix (G : SimpleGraph (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j, j ≠ i → ¬G.Adj i j → W i j = 0
/-- Definitional expansion of `IsCompatibleMixingMatrix`. -/
theorem isCompatibleMixingMatrix_def (G : SimpleGraph (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ) :
    IsCompatibleMixingMatrix G W = (∀ i j, j ≠ i → ¬G.Adj i j → W i j = 0) := rfl
@[simp, grind =] theorem isCompatibleMixingMatrix_iff (G : SimpleGraph (Fin N))
    (W : Matrix (Fin N) (Fin N) ℝ) :
    IsCompatibleMixingMatrix G W ↔ ∀ i j, j ≠ i → ¬G.Adj i j → W i j = 0 := Iff.rfl

/-- A matrix `W : Matrix (Fin N) (Fin N) ℝ` satisfies the mixing-matrix assumption if it is
doubly stochastic (`W *ᵥ 1 = 1` and `1 ᵥ* W = 1`) and `spectralNorm (W - avgMatrix N) < 1`. -/
def IsMixingMatrix (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) ∧ ((fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) ∧
    Matrix.spectralNorm (W - avgMatrix N) < 1
/-- Definitional expansion of `IsMixingMatrix`. -/
theorem isMixingMatrix_def (W : Matrix (Fin N) (Fin N) ℝ) :
    IsMixingMatrix W = ((W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) ∧ ((fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) ∧
      Matrix.spectralNorm (W - avgMatrix N) < 1) := rfl
@[simp, grind =] theorem isMixingMatrix_iff (W : Matrix (Fin N) (Fin N) ℝ) :
    IsMixingMatrix W ↔ (W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) ∧ ((fun _ ↦ 1) ᵥ* W = fun _ ↦ 1) ∧
      Matrix.spectralNorm (W - avgMatrix N) < 1 := Iff.rfl

/-- Right multiplication of a mixing matrix by `avgMatrix N` equals `avgMatrix N`. -/
theorem IsMixingMatrix.mul_avgMatrix {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsMixingMatrix W) :
    W * avgMatrix N = avgMatrix N := by
  ext i j; have hrow := congrFun hW.1 i; simp only [Matrix.mulVec, dotProduct, mul_one] at hrow
  simp only [Matrix.mul_apply, avgMatrix_apply, ← Finset.sum_mul, hrow, one_mul]

/-- Left multiplication of a mixing matrix by `avgMatrix N` equals `avgMatrix N`. -/
theorem IsMixingMatrix.avgMatrix_mul {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsMixingMatrix W) :
    avgMatrix N * W = avgMatrix N := by
  ext i j; have hcol := congrFun hW.2.1 j; simp only [Matrix.vecMul, dotProduct, one_mul] at hcol
  simp only [Matrix.mul_apply, avgMatrix_apply, ← Finset.mul_sum, hcol, mul_one]

/-- Left multiplication by a mixing matrix preserves the row-mean. -/
theorem IsMixingMatrix.rowMean_mul {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsMixingMatrix W)
    (B : Matrix (Fin N) (Fin n) ℝ) : rowMean (W * B) = rowMean B := by
  rw [rowMean_def, rowMean_def, ← Matrix.mul_assoc, hW.avgMatrix_mul]

/-- The consensus violation operator intertwines `W` with `W - avgMatrix N`. -/
theorem IsMixingMatrix.consensusViolation_mul [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) (B : Matrix (Fin N) (Fin n) ℝ) :
    consensusViolation (W * B) = (W - avgMatrix N) * consensusViolation B := by
  rw [consensusViolation_def, hW.rowMean_mul, consensusViolation_def, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, rowMean_def, ← Matrix.mul_assoc, hW.mul_avgMatrix,
    ← Matrix.mul_assoc, avgMatrix_mul_self]; abel

/-- `(W - avgMatrix N)` annihilates every row-mean matrix. -/
theorem IsMixingMatrix.sub_avgMatrix_mul_rowMean [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) (B : Matrix (Fin N) (Fin n) ℝ) :
    (W - avgMatrix N) * rowMean B = 0 := by
  rw [Matrix.sub_mul, rowMean_def, ← Matrix.mul_assoc, hW.mul_avgMatrix, ← Matrix.mul_assoc,
    avgMatrix_mul_self, sub_self]

/-- For every `k ≥ 1`, `W ^ k - avgMatrix N = (W - avgMatrix N) ^ k`. -/
theorem IsMixingMatrix.pow_sub_avgMatrix [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) :
    ∀ k : ℕ, 1 ≤ k → W ^ k - avgMatrix N = (W - avgMatrix N) ^ k := by
  have hpow_J : ∀ m : ℕ, W ^ (m + 1) * avgMatrix N = avgMatrix N := fun m ↦ by
    induction m with
    | zero => simpa using hW.mul_avgMatrix
    | succ r ihr => rw [pow_succ, Matrix.mul_assoc, hW.mul_avgMatrix, ihr]
  intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        W ^ (m + 1 + 1) - avgMatrix N
            = (W ^ (m + 1) - avgMatrix N) * (W - avgMatrix N) := by
                rw [pow_succ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpow_J m,
                  hW.avgMatrix_mul, avgMatrix_mul_self]; abel
        _ = (W - avgMatrix N) ^ (m + 1 + 1) := by
                rw [ih (Nat.succ_le_succ (Nat.zero_le m)), ← pow_succ]

/-- Consensus convergence: `spectralNorm (W ^ k - avgMatrix N) → 0` as `k → ∞`. -/
theorem IsMixingMatrix.tendsto_pow_avgMatrix [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) :
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (W ^ k - avgMatrix N)) Filter.atTop (nhds 0) := by
  have hρ_nonneg : 0 ≤ Matrix.spectralNorm (W - avgMatrix N) := Matrix.spectralNorm_nonneg _
  have hpow_le : ∀ m : ℕ, Matrix.spectralNorm ((W - avgMatrix N) ^ (m + 1)) ≤
      (Matrix.spectralNorm (W - avgMatrix N)) ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ r ihr =>
        rw [pow_succ, pow_succ]
        exact (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ihr hρ_nonneg)
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hW.2.2)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _), hW.pow_sub_avgMatrix k hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hpow_le m

private theorem dotProduct_avgMatrix_mulVec (x : Fin N → ℝ) :
    dotProduct x (avgMatrix N *ᵥ x) = (N : ℝ)⁻¹ * (∑ i : Fin N, x i) ^ 2 := by
  have hcoord : ∀ i : Fin N, (avgMatrix N *ᵥ x) i = (N : ℝ)⁻¹ * ∑ j : Fin N, x j := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, avgMatrix_apply, Finset.mul_sum]
  simp only [dotProduct, hcoord, ← Finset.sum_mul]; ring

private theorem dotProduct_self_pos_of_ne_zero {x : Fin N → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
    (Ne.symm fun h0 ↦ hx (funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (x k)).mp h0 i
        (Finset.mem_univ i))))

private theorem dotProduct_decomp_mean [NeZero N] (x : Fin N → ℝ) :
    (∑ i : Fin N, (x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j) = 0) ∧
      dotProduct x x =
        dotProduct (fun i ↦ x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j)
          (fun i ↦ x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j) +
        (N : ℝ) * ((N : ℝ)⁻¹ * ∑ j : Fin N, x j) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set xbar : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, x j
  set y : Fin N → ℝ := fun i ↦ x i - xbar
  have hsum_y : ∑ i : Fin N, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, xbar]; field_simp [hN]; ring
  refine ⟨hsum_y, ?_⟩
  conv_lhs => rw [show x = y + fun _ ↦ xbar by ext i; simp [y]]
  simp only [dotProduct, Pi.add_apply]
  have hrew : ∑ i : Fin N, (y i + xbar) * (y i + xbar) =
      ∑ i : Fin N, y i * y i + 2 * xbar * ∑ i : Fin N, y i + ∑ _i : Fin N, xbar ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, hsum_y, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem spectralNorm_lt_one_of_isHermitian_quadratic_lt {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian)
    (hquad : ∀ x : Fin N → ℝ, x ≠ 0 → |dotProduct x (M *ᵥ x)| < dotProduct x x) :
    Matrix.spectralNorm M < 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Subsingleton.elim M 0, Matrix.spectralNorm_zero]; exact zero_lt_one
  · have : NeZero N := ⟨hN⟩
    let c := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ |hM.eigenvalues i|
    have hc_nonneg : 0 ≤ c := (abs_nonneg _).trans
      (Finset.le_sup' (fun i : Fin N ↦ |hM.eigenvalues i|) (Finset.mem_univ ⟨0, NeZero.pos N⟩))
    have hc_lt : c < 1 := by
      rw [Finset.sup'_lt_iff]; intro i _
      let v : Fin N → ℝ := ⇑(hM.eigenvectorBasis i)
      have hnorm : dotProduct v v = 1 := by
        rw [show dotProduct v v = ‖hM.eigenvectorBasis i‖ ^ 2 by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, v, sq],
          hM.eigenvectorBasis.orthonormal.1 i, one_pow]
      have hq := hquad v fun h0 ↦ zero_ne_one (by rwa [h0, dotProduct_zero] at hnorm)
      have hmul : M *ᵥ v = hM.eigenvalues i • v := by simpa [v] using hM.mulVec_eigenvectorBasis i
      rwa [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hq
    refine lt_of_le_of_lt ((Matrix.spectralNorm_le_iff hc_nonneg).mpr fun x ↦ ?_) hc_lt
    let b := hM.eigenvectorBasis
    have hrepr : ∀ i : Fin N, b.repr (M.toEuclideanLin x) i =
        hM.eigenvalues i * b.repr x i := fun i ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply]
      have hsymm : Mᵀ = M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
      have hconj : Mᵀ = Mᴴ := by ext a d; simp [Matrix.conjTranspose_apply]
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← hconj, hsymm]
      have hbi : M.toEuclideanLin (b i) = hM.eigenvalues i • b i := by
        ext j; change (M *ᵥ ⇑(b i)) j = hM.eigenvalues i * (b i).ofLp j
        simpa [b] using congrFun (hM.mulVec_eigenvectorBasis i) j
      rw [hbi, inner_smul_left, RCLike.conj_to_real]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_nonneg (norm_nonneg x))).mp ?_
    rw [mul_pow, ← b.repr.norm_map (M.toEuclideanLin x), ← b.repr.norm_map x,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hrepr i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Finset.le_sup' (fun j : Fin N ↦ |hM.eigenvalues j|) (Finset.mem_univ i)) 2) (sq_nonneg _)

private theorem sum_weighted_sq_sub_and_add {W : Matrix (Fin N) (Fin N) ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (hsymm : W.IsSymm) (x : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 =
        2 * dotProduct x x - 2 * dotProduct x (W *ᵥ x)) ∧
      (∑ i : Fin N, ∑ j : Fin N, W i j * (x i + x j) ^ 2 =
        2 * dotProduct x x + 2 * dotProduct x (W *ᵥ x)) := by
  have ha : ∑ i : Fin N, ∑ j : Fin N, W i j * x i ^ 2 = dotProduct x x :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi := congrFun hrow i; simp only [Matrix.mulVec, dotProduct, mul_one] at hi
      rw [← Finset.sum_mul, hi, one_mul, sq]
  have hb : ∑ i : Fin N, ∑ j : Fin N, W i j * x j ^ 2 = dotProduct x x := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi := congrFun hrow j; simp only [Matrix.mulVec, dotProduct, mul_one] at hi
    rw [← Finset.sum_mul, show ∑ i : Fin N, W i j = 1 by simpa [hsymm.apply] using hi, one_mul, sq]
  have hc : ∑ i : Fin N, ∑ j : Fin N, 2 * (x i * (W i j * x j)) =
      2 * dotProduct x (W *ᵥ x) := by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  constructor
  · have hsq : ∀ i j : Fin N, W i j * (x i - x j) ^ 2 =
        W i j * x i ^ 2 + W i j * x j ^ 2 - 2 * (x i * (W i j * x j)) := fun i j ↦ by ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc]; ring
  · have hsq : ∀ i j : Fin N, W i j * (x i + x j) ^ 2 =
        W i j * x i ^ 2 + W i j * x j ^ 2 + 2 * (x i * (W i j * x j)) := fun i j ↦ by ring
    simp_rw [hsq, Finset.sum_add_distrib, ha, hb, hc]; ring

/-- The Metropolis–Hastings weight matrix for a simple graph `G` with parameter `ε > 0`. -/
noncomputable def metropolisWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 - ∑ r ∈ Finset.univ.filter (fun r ↦ G.Adj i r),
        ((max (G.degree i) (G.degree r) : ℝ) + ε)⁻¹
    else if G.Adj i j then ((max (G.degree i) (G.degree j) : ℝ) + ε)⁻¹ else 0

/-- Definitional expansion of `metropolisWeights`. -/
theorem metropolisWeights_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ε : ℝ) :
    metropolisWeights G ε = Matrix.of fun i j ↦
      if i = j then
        1 - ∑ r ∈ Finset.univ.filter (fun r ↦ G.Adj i r),
          ((max (G.degree i) (G.degree r) : ℝ) + ε)⁻¹
      else if G.Adj i j then ((max (G.degree i) (G.degree j) : ℝ) + ε)⁻¹ else 0 := rfl

@[simp, grind =] theorem metropolisWeights_apply_of_ne (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (ε : ℝ) {i j : Fin N} (hij : i ≠ j) :
    metropolisWeights G ε i j =
      if G.Adj i j then ((max (G.degree i) (G.degree j) : ℝ) + ε)⁻¹ else 0 := by
  simp [metropolisWeights_def, hij]

@[simp, grind =] theorem metropolisWeights_apply_self (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (ε : ℝ) (i : Fin N) :
    metropolisWeights G ε i i =
      1 - ∑ r ∈ Finset.univ.filter (fun r ↦ G.Adj i r),
        ((max (G.degree i) (G.degree r) : ℝ) + ε)⁻¹ := by simp [metropolisWeights_def]

/-- `metropolisWeights G ε` is symmetric. -/
theorem isSymm_metropolisWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ε : ℝ) :
    (metropolisWeights G ε).IsSymm := by
  ext i j; by_cases h : i = j
  · subst h; rfl
  · simp only [Matrix.transpose_apply, metropolisWeights_apply_of_ne G ε h,
      metropolisWeights_apply_of_ne G ε (Ne.symm h)]
    by_cases hadj : G.Adj i j
    · simp [hadj, (G.adj_comm i j).mp hadj, max_comm]
    · simp [hadj, show ¬G.Adj j i from fun h' ↦ hadj ((G.adj_comm j i).mp h')]

/-- `metropolisWeights G ε` is compatible with `G`. -/
theorem isCompatibleMixingMatrix_metropolisWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ε : ℝ) : IsCompatibleMixingMatrix G (metropolisWeights G ε) := fun _ _ hji hadj ↦ by
  rw [metropolisWeights_apply_of_ne G ε (Ne.symm hji), ite_eq_right_iff]
  exact fun h ↦ absurd h hadj

/-- Every row of `metropolisWeights G ε` sums to `1`. -/
theorem metropolisWeights_mulVec_one (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ε : ℝ) :
    metropolisWeights G ε *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i; simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), metropolisWeights_apply_self]
  have hrew : ∑ j ∈ Finset.univ.erase i, metropolisWeights G ε i j =
      ∑ j ∈ Finset.univ.erase i,
        if G.Adj i j then ((max (G.degree i) (G.degree j) : ℝ) + ε)⁻¹ else 0 :=
    Finset.sum_congr rfl fun j hj ↦
      metropolisWeights_apply_of_ne G ε (Finset.ne_of_mem_erase hj).symm
  rw [hrew, ← Finset.sum_filter, show (Finset.univ.erase i).filter (fun r ↦ G.Adj i r) =
      Finset.univ.filter (fun r ↦ G.Adj i r) by
    ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩]
  ring

/-- Every column of `metropolisWeights G ε` sums to `1`. -/
theorem one_vecMul_metropolisWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ε : ℝ) :
    (fun _ ↦ 1) ᵥ* metropolisWeights G ε = fun _ ↦ 1 := by
  rw [← Matrix.mulVec_transpose, (isSymm_metropolisWeights G ε).eq]
  exact metropolisWeights_mulVec_one G ε

/-- Every diagonal entry of `metropolisWeights G ε` is strictly positive when `0 < ε`. -/
theorem metropolisWeights_pos_diag (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) (i : Fin N) : 0 < metropolisWeights G ε i i := by
  rw [metropolisWeights_apply_self]
  have hcard : (Finset.univ.filter (fun r ↦ G.Adj i r)).card = G.degree i := by
    rw [SimpleGraph.degree]; congr 1; ext r; simp [SimpleGraph.mem_neighborFinset]
  have hsum_le : ∑ r ∈ Finset.univ.filter (fun r ↦ G.Adj i r),
      ((max (G.degree i) (G.degree r) : ℝ) + ε)⁻¹ ≤
      (G.degree i : ℝ) * ((G.degree i : ℝ) + ε)⁻¹ := by
    calc
      ∑ r ∈ Finset.univ.filter (fun r ↦ G.Adj i r),
          ((max (G.degree i) (G.degree r) : ℝ) + ε)⁻¹
          ≤ ∑ _r ∈ Finset.univ.filter (fun r ↦ G.Adj i r), ((G.degree i : ℝ) + ε)⁻¹ := by
            refine Finset.sum_le_sum fun r _ ↦ inv_anti₀ (by positivity) ?_
            have : (G.degree i : ℝ) ≤ (max (G.degree i) (G.degree r) : ℝ) := by
              exact_mod_cast le_max_left (G.degree i) (G.degree r)
            linarith
      _ = (G.degree i : ℝ) * ((G.degree i : ℝ) + ε)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hlt : (G.degree i : ℝ) * ((G.degree i : ℝ) + ε)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  linarith

/-- Every entry of `metropolisWeights G ε` is nonnegative for `0 < ε`. -/
theorem metropolisWeights_nonneg (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) (i j : Fin N) : 0 ≤ metropolisWeights G ε i j := by
  by_cases hij : i = j
  · subst hij; exact (metropolisWeights_pos_diag G hε i).le
  · rw [metropolisWeights_apply_of_ne G ε hij]; split_ifs <;> positivity

/-- For any connected graph `G` on `N > 0` vertices and `ε > 0`, `metropolisWeights G ε` is a
valid mixing matrix. -/
theorem isMixingMatrix_metropolisWeights [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hconn : G.Connected) {ε : ℝ} (hε : 0 < ε) :
    IsMixingMatrix (metropolisWeights G ε) := by
  let W := metropolisWeights G ε
  have hrow : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := metropolisWeights_mulVec_one G ε
  have hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1 := one_vecMul_metropolisWeights G ε
  have hsymm : W.IsSymm := isSymm_metropolisWeights G ε
  refine ⟨hrow, hcol, spectralNorm_lt_one_of_isHermitian_quadratic_lt (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      hsymm.eq, avgMatrix_transpose]) fun x hx ↦ ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxx_pos : 0 < dotProduct x x := dotProduct_self_pos_of_ne_zero hx
  have hupper : dotProduct x ((W - avgMatrix N) *ᵥ x) < dotProduct x x := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_avgMatrix_mulVec]
    have hq1 := (sum_weighted_sq_sub_and_add hrow hsymm x).1
    have hE_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (metropolisWeights_nonneg G hε i j) (sq_nonneg _)
    have hS_nonneg : 0 ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, x i) ^ 2 := by positivity
    by_contra hle
    have hE0 : ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 = 0 := by linarith
    have hS0 : ∑ i : Fin N, x i = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith : (N : ℝ)⁻¹ * (∑ i : Fin N, x i) ^ 2 = 0)).resolve_left (inv_ne_zero hN.ne'))
    have hconst_adj : ∀ i j : Fin N, G.Adj i j → x i = x j := fun i j hadj ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (metropolisWeights_nonneg G hε a b) (sq_nonneg _)).mp hE0 i (Finset.mem_univ i)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (metropolisWeights_nonneg G hε i b) (sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
      have hwpos : 0 < W i j := by
        change 0 < metropolisWeights G ε i j
        rw [metropolisWeights_apply_of_ne G ε (G.ne_of_adj hadj),
          ite_eq_left_iff.mpr fun h ↦ absurd hadj h]; positivity
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left hwpos.ne')]
    have hconst : ∀ i j : Fin N, x i = x j := fun i j ↦ by
      rcases hconn i j with ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hconst_adj _ _ hadj).trans ih
    refine hx (funext fun i ↦ (mul_eq_zero.mp ?_).resolve_left hN.ne')
    rwa [← nsmul_eq_mul, ← Fintype.card_fin N, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun j _ ↦ hconst j i]
  have hlower : -dotProduct x x < dotProduct x ((W - avgMatrix N) *ᵥ x) := by
    set xbar : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, x i
    set y : Fin N → ℝ := fun i ↦ x i - xbar
    obtain ⟨hsum_y, hpyth⟩ := dotProduct_decomp_mean x
    have hM_eq : dotProduct x ((W - avgMatrix N) *ᵥ x) = dotProduct y (W *ᵥ y) := by
      have hWy : (W - avgMatrix N) *ᵥ x = W *ᵥ y := by
        ext i
        have h1 : (avgMatrix N *ᵥ x) i = xbar := by
          simp [Matrix.mulVec, dotProduct, avgMatrix_apply, xbar, Finset.mul_sum]
        have hi := congrFun hrow i; simp only [Matrix.mulVec, dotProduct, mul_one] at hi
        have h2 : (W *ᵥ (fun _ ↦ xbar)) i = xbar := by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hi, one_mul]
        rw [Matrix.sub_mulVec, Pi.sub_apply, h1, show y = x - fun _ ↦ xbar from rfl,
          Matrix.mulVec_sub, Pi.sub_apply, h2]
      rw [hWy]
      have horth : dotProduct (fun _ ↦ xbar) (W *ᵥ y) = 0 := by
        rw [Matrix.dotProduct_mulVec]
        have hv : (fun _ ↦ xbar) ᵥ* W = fun _ ↦ xbar := by
          ext j; have hj := congrFun hcol j; simp only [Matrix.vecMul, dotProduct, one_mul] at hj
          simp only [Matrix.vecMul, dotProduct, ← Finset.mul_sum, hj, mul_one]
        rw [hv]; simp only [dotProduct, ← Finset.mul_sum]
        rw [show ∑ i : Fin N, y i = 0 from hsum_y, mul_zero]
      conv_lhs => rw [show x = y + fun _ ↦ xbar by ext i; simp [y]]
      rw [add_dotProduct, horth, add_zero]
    by_cases hy0 : y = 0
    · rw [hM_eq, hy0, zero_dotProduct]; linarith
    · have h1y : dotProduct y (W *ᵥ y) + dotProduct y y =
          2 * ∑ i : Fin N, W i i * (y i) ^ 2 +
            (1 / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, W i j * (y i + y j) ^ 2 := by
        have hsplit : ∑ i : Fin N, ∑ j : Fin N, W i j * (y i + y j) ^ 2 =
            4 * ∑ i : Fin N, W i i * (y i) ^ 2 +
              ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, W i j * (y i + y j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
        linarith [(sum_weighted_sq_sub_and_add hrow hsymm y).2, hsplit]
      have hdiag_y : 0 < ∑ i : Fin N, W i i * (y i) ^ 2 := by
        have hge : 0 ≤ ∑ i : Fin N, W i i * (y i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (metropolisWeights_pos_diag G hε i).le (sq_nonneg _)
        refine lt_of_le_of_ne hge (Ne.symm fun h0 ↦ hy0 (funext fun i ↦ ?_))
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (metropolisWeights_pos_diag G hε k).le (sq_nonneg _)).mp h0 i
            (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left
          (metropolisWeights_pos_diag G hε i).ne')
      have hoff_y : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, W i j * (y i + y j) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (metropolisWeights_nonneg G hε i j) (sq_nonneg _)
      have hxb_nonneg : 0 ≤ (N : ℝ) * xbar ^ 2 := by positivity
      have hpyth' : dotProduct x x = dotProduct y y + (N : ℝ) * xbar ^ 2 := hpyth
      rw [hM_eq, hpyth']; linarith
  exact abs_lt.mpr ⟨hlower, hupper⟩

/-- The Laplacian-based weight matrix `I - τ⁻¹ • L(G)` for a simple graph `G`. -/
noncomputable def laplacianWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (τ : ℝ) : Matrix (Fin N) (Fin N) ℝ := 1 - τ⁻¹ • G.lapMatrix ℝ
/-- Definitional expansion of `laplacianWeights`. -/
theorem laplacianWeights_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ : ℝ) :
    laplacianWeights G τ = 1 - τ⁻¹ • G.lapMatrix ℝ := rfl
/-- `laplacianWeights G τ` is symmetric. -/
theorem isSymm_laplacianWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ : ℝ) :
    (laplacianWeights G τ).IsSymm := by
  rw [laplacianWeights_def]; exact Matrix.isSymm_one.sub ((G.isSymm_lapMatrix ℝ).smul τ⁻¹)
/-- `laplacianWeights G τ` is compatible with `G`. -/
theorem isCompatibleMixingMatrix_laplacianWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (τ : ℝ) : IsCompatibleMixingMatrix G (laplacianWeights G τ) := fun _ _ hji hadj ↦ by
  simp [laplacianWeights_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Ne.symm hji, hadj]
/-- Every row of `laplacianWeights G τ` sums to `1`. -/
theorem laplacianWeights_mulVec_one (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ : ℝ) :
    laplacianWeights G τ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  have hL : G.lapMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := G.lapMatrix_mulVec_one_eq_zero ℝ
  rw [laplacianWeights_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hL,
    smul_zero, sub_zero]
/-- Every column of `laplacianWeights G τ` sums to `1`. -/
theorem one_vecMul_laplacianWeights (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ : ℝ) :
    (fun _ ↦ 1) ᵥ* laplacianWeights G τ = fun _ ↦ 1 := by
  rw [← Matrix.mulVec_transpose, (isSymm_laplacianWeights G τ).eq]
  exact laplacianWeights_mulVec_one G τ

/-- For a connected graph `G` on `N > 0` vertices and `τ > 0` strictly exceeding half the largest
Laplacian Rayleigh quotient (`xᵀ L x < 2 τ (xᵀ x)` for all `x ≠ 0`), `laplacianWeights G τ` is a
valid mixing matrix. -/
theorem isMixingMatrix_laplacianWeights [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hconn : G.Connected) {τ : ℝ} (hτ : 0 < τ)
    (hspec : ∀ x : Fin N → ℝ, x ≠ 0 → dotProduct x (G.lapMatrix ℝ *ᵥ x) < 2 * τ * dotProduct x x) :
    IsMixingMatrix (laplacianWeights G τ) := by
  let W := laplacianWeights G τ
  refine ⟨laplacianWeights_mulVec_one G τ, one_vecMul_laplacianWeights G τ,
    spectralNorm_lt_one_of_isHermitian_quadratic_lt (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        (isSymm_laplacianWeights G τ).eq, avgMatrix_transpose]) fun x hx ↦ ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hxx_pos : 0 < dotProduct x x := dotProduct_self_pos_of_ne_zero hx
  have hL_quad : dotProduct x (G.lapMatrix ℝ *ᵥ x) =
      (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
    simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ x
  have hL_nonneg : 0 ≤ dotProduct x (G.lapMatrix ℝ *ᵥ x) := by
    rw [hL_quad]; exact div_nonneg
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity)
      zero_le_two
  have hMx : dotProduct x ((W - avgMatrix N) *ᵥ x) =
      dotProduct x x - τ⁻¹ * dotProduct x (G.lapMatrix ℝ *ᵥ x) -
        (N : ℝ)⁻¹ * (∑ i : Fin N, x i) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_avgMatrix_mulVec]
    change dotProduct x ((1 - τ⁻¹ • G.lapMatrix ℝ) *ᵥ x) - _ = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hupper : dotProduct x ((W - avgMatrix N) *ᵥ x) < dotProduct x x := by
    rw [hMx]
    have h1 : 0 ≤ τ⁻¹ * dotProduct x (G.lapMatrix ℝ *ᵥ x) :=
      mul_nonneg (inv_nonneg.mpr hτ.le) hL_nonneg
    have h2 : 0 ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, x i) ^ 2 := by positivity
    by_contra hle
    have hL0 : dotProduct x (G.lapMatrix ℝ *ᵥ x) = 0 :=
      (mul_eq_zero.mp (by linarith : τ⁻¹ * dotProduct x (G.lapMatrix ℝ *ᵥ x) = 0)).resolve_left
        (inv_ne_zero hτ.ne')
    have hS0 : ∑ i : Fin N, x i = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith : (N : ℝ)⁻¹ * (∑ i : Fin N, x i) ^ 2 = 0)).resolve_left (inv_ne_zero hN.ne'))
    have hreach := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x).mp
      (by simpa [Matrix.toLinearMap₂'_apply'] using hL0)
    refine hx (funext fun i ↦ (mul_eq_zero.mp ?_).resolve_left hN.ne')
    rwa [← nsmul_eq_mul, ← Fintype.card_fin N, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun j _ ↦ hreach j i (hconn j i)]
  have hlower : -dotProduct x x < dotProduct x ((W - avgMatrix N) *ᵥ x) := by
    set xbar : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, x i
    set y : Fin N → ℝ := fun i ↦ x i - xbar
    have hpyth : dotProduct x x = dotProduct y y + (N : ℝ) * xbar ^ 2 :=
      (dotProduct_decomp_mean x).2
    have hL_y : dotProduct x (G.lapMatrix ℝ *ᵥ x) = dotProduct y (G.lapMatrix ℝ *ᵥ y) := by
      rw [hL_quad, show dotProduct y (G.lapMatrix ℝ *ᵥ y) =
            (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (y i - y j) ^ 2 else 0) / 2 by
          simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ y]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [show y i - y j = x i - x j by simp [y]]
    have havg_eq : (N : ℝ)⁻¹ * (∑ i : Fin N, x i) ^ 2 = (N : ℝ) * xbar ^ 2 := by
      simp only [xbar, mul_pow]; field_simp [hN.ne']
    rw [hMx, havg_eq, hpyth, hL_y]
    by_cases hy0 : y = 0
    · have hxb_pos : 0 < (N : ℝ) * xbar ^ 2 := by
        rw [hy0, zero_dotProduct, zero_add] at hpyth; linarith
      rw [hy0, zero_dotProduct, zero_dotProduct, mul_zero]; linarith
    · have hscaled : τ⁻¹ * dotProduct y (G.lapMatrix ℝ *ᵥ y) < 2 * dotProduct y y :=
        (mul_lt_mul_of_pos_left (hspec y hy0) (inv_pos.mpr hτ)).trans_eq (by field_simp [hτ.ne'])
      have hxb_nonneg : 0 ≤ (N : ℝ) * xbar ^ 2 := by positivity
      linarith
  exact abs_lt.mpr ⟨hlower, hupper⟩

/-- Corollary: if `τ` strictly exceeds the degree of every vertex of a connected graph `G`,
then `laplacianWeights G τ` is a valid mixing matrix. -/
theorem isMixingMatrix_laplacianWeights_of_degree_lt [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hconn : G.Connected) {τ : ℝ} (hτ : 0 < τ)
    (hdeg : ∀ i : Fin N, (G.degree i : ℝ) < τ) :
    IsMixingMatrix (laplacianWeights G τ) := by
  refine isMixingMatrix_laplacianWeights G hconn hτ fun x hx ↦ ?_
  have hL_quad : dotProduct x (G.lapMatrix ℝ *ᵥ x) =
      (∑ i : Fin N, ∑ j : Fin N, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
    simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ x
  have hle : dotProduct x (G.lapMatrix ℝ *ᵥ x) ≤ 2 * ∑ i : Fin N, (G.degree i : ℝ) * (x i) ^ 2 := by
    rw [hL_quad]
    have hterm : ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
        ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then 2 * (x i) ^ 2 + 2 * (x j) ^ 2 else 0) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        split_ifs
        · nlinarith [sq_nonneg (x i + x j)]
        · exact le_rfl
    have heq : ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then 2 * (x i) ^ 2 + 2 * (x j) ^ 2 else 0) =
        4 * ∑ i : Fin N, (G.degree i : ℝ) * (x i) ^ 2 := by
      have hsplit : ∀ i j : Fin N,
          (if G.Adj i j then 2 * (x i) ^ 2 + 2 * (x j) ^ 2 else (0 : ℝ)) =
            (if G.Adj i j then 2 * (x i) ^ 2 else 0) +
              (if G.Adj i j then 2 * (x j) ^ 2 else 0) := fun i j ↦ by split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have ha : ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then 2 * (x i) ^ 2 else 0) =
          2 * ∑ i : Fin N, (G.degree i : ℝ) * (x i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [G.degree_eq_sum_if_adj i, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      have hb : ∑ i : Fin N, ∑ j : Fin N, (if G.Adj i j then 2 * (x j) ^ 2 else 0) =
          2 * ∑ j : Fin N, (G.degree j : ℝ) * (x j) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [G.degree_eq_sum_if_adj j, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hadj : G.Adj i j
        · simp [hadj, (G.adj_comm i j).mp hadj]
        · simp [hadj, show ¬G.Adj j i from fun h ↦ hadj ((G.adj_comm j i).mp h)]
      rw [ha, hb]; ring
    linarith
  have hstrict : ∑ i : Fin N, (G.degree i : ℝ) * (x i) ^ 2 < τ * dotProduct x x := by
    rw [dotProduct, Finset.mul_sum]
    have hex : ∃ i : Fin N, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [← sq]; exact mul_le_mul_of_nonneg_right (hdeg i).le (sq_nonneg _)
    · rw [← sq]; exact mul_lt_mul_of_pos_right (hdeg i₀) (sq_pos_of_ne_zero hi₀)
  linarith

end MixingMatrices

/-! ### 5. Centralized Conjugate Gradient Update Parameters and Huber Loss -/

section CGAndHuber
variable {n : ℕ}

/-- Hestenes–Stiefel conjugate gradient update parameter
`β_HS = ⟪g_next - g_prev, g_next⟫ / ⟪g_next - g_prev, s_prev⟫`. -/
noncomputable def betaHS (gPrev gNext sPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gNext - gPrev, gNext⟫_ℝ / ⟪gNext - gPrev, sPrev⟫_ℝ
/-- Definitional expansion of `betaHS`. -/
theorem betaHS_def (gPrev gNext sPrev : EuclideanSpace ℝ (Fin n)) :
    betaHS gPrev gNext sPrev = ⟪gNext - gPrev, gNext⟫_ℝ / ⟪gNext - gPrev, sPrev⟫_ℝ := rfl

/-- Fletcher–Reeves conjugate gradient update parameter `β_FR = ‖g_next‖² / ‖g_prev‖²`. -/
noncomputable def betaFR (gPrev gNext : EuclideanSpace ℝ (Fin n)) : ℝ := ‖gNext‖ ^ 2 / ‖gPrev‖ ^ 2
/-- Definitional expansion of `betaFR`. -/
theorem betaFR_def (gPrev gNext : EuclideanSpace ℝ (Fin n)) :
    betaFR gPrev gNext = ‖gNext‖ ^ 2 / ‖gPrev‖ ^ 2 := rfl

/-- Polak–Ribière update parameter `β_PR = ⟪g_next - g_prev, g_next⟫ / ‖g_prev‖²`. -/
noncomputable def betaPR (gPrev gNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gNext - gPrev, gNext⟫_ℝ / ‖gPrev‖ ^ 2
/-- Definitional expansion of `betaPR`. -/
theorem betaPR_def (gPrev gNext : EuclideanSpace ℝ (Fin n)) :
    betaPR gPrev gNext = ⟪gNext - gPrev, gNext⟫_ℝ / ‖gPrev‖ ^ 2 := rfl

/-- Clamped Polak–Ribière conjugate gradient update parameter `β_PR⁺ = max 0 β_PR`. -/
noncomputable def betaPRPlus (gPrev gNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (betaPR gPrev gNext)
/-- Definitional expansion of `betaPRPlus`. -/
theorem betaPRPlus_def (gPrev gNext : EuclideanSpace ℝ (Fin n)) :
    betaPRPlus gPrev gNext = max 0 (betaPR gPrev gNext) := rfl

/-- `betaFR` is always nonnegative. -/
theorem betaFR_nonneg (gPrev gNext : EuclideanSpace ℝ (Fin n)) : 0 ≤ betaFR gPrev gNext := by
  rw [betaFR_def]; positivity
/-- `betaPRPlus` is always nonnegative. -/
theorem betaPRPlus_nonneg (gPrev gNext : EuclideanSpace ℝ (Fin n)) :
    0 ≤ betaPRPlus gPrev gNext := le_max_left 0 _

/-- The Huber loss function `f_{hub, ξ}(u)` with threshold parameter `ξ`. -/
noncomputable def huberLoss (ξ u : ℝ) : ℝ :=
  if |u| ≤ ξ then (1 / 2) * u ^ 2 else ξ * (|u| - (1 / 2) * ξ)
/-- Definitional expansion of `huberLoss`. -/
theorem huberLoss_def (ξ u : ℝ) :
    huberLoss ξ u = if |u| ≤ ξ then (1 / 2) * u ^ 2 else ξ * (|u| - (1 / 2) * ξ) := rfl
@[simp, grind =] theorem huberLoss_of_abs_le {ξ u : ℝ} (h : |u| ≤ ξ) :
    huberLoss ξ u = (1 / 2) * u ^ 2 := by
  rw [huberLoss_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn
@[simp, grind =] theorem huberLoss_of_gt {ξ u : ℝ} (h : ξ < |u|) :
    huberLoss ξ u = ξ * (|u| - (1 / 2) * ξ) := by
  rw [huberLoss_def, ite_eq_right_iff]; exact fun hle ↦ absurd hle (not_le.mpr h)

/-- The explicit derivative of `huberLoss ξ`, namely clamping `u` to `[-ξ, ξ]`. -/
noncomputable def huberDeriv (ξ u : ℝ) : ℝ := max (-ξ) (min ξ u)
/-- Definitional expansion of `huberDeriv`. -/
theorem huberDeriv_def (ξ u : ℝ) : huberDeriv ξ u = max (-ξ) (min ξ u) := rfl

/-- Explicit derivative of the Huber loss function `huberLoss ξ` for `0 < ξ`. -/
theorem hasDerivAt_huberLoss {ξ : ℝ} (hξ : 0 < ξ) (u : ℝ) :
    HasDerivAt (huberLoss ξ) (huberDeriv ξ u) u := by
  have hquad : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2) * t ^ 2) v v := fun v ↦ by
    convert (hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ) using 1; ring
  have hpos_lin : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ ξ * (t - (1 / 2) * ξ)) ξ v := fun v ↦ by
    simpa [id] using ((hasDerivAt_id v).sub_const ((1 / 2) * ξ)).const_mul ξ
  have hneg_lin : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ ξ * (-t - (1 / 2) * ξ)) (-ξ) v := fun v ↦ by
    simpa [id] using (((hasDerivAt_id v).neg).sub_const ((1 / 2) * ξ)).const_mul ξ
  by_cases hlt : |u| < ξ
  · rcases abs_lt.mp hlt with ⟨h1, h2⟩
    rw [huberDeriv_def, min_eq_right h2.le, max_eq_right h1.le]
    refine (hquad u).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with t ht
    exact huberLoss_of_abs_le (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  · by_cases hgt : ξ < |u|
    · rcases lt_or_ge 0 u with hu_pos | hu_nonpos
      · have hu_gt : ξ < u := by rwa [abs_of_pos hu_pos] at hgt
        rw [huberDeriv_def, min_eq_left hu_gt.le, max_eq_right (by linarith)]
        refine (hpos_lin u).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hu_gt] with t ht
        have ht_pos : 0 < t := hξ.trans ht
        rw [huberLoss_of_gt (by rwa [abs_of_pos ht_pos]), abs_of_pos ht_pos]
      · have hu_lt : u < -ξ := by rw [abs_of_nonpos hu_nonpos] at hgt; linarith
        rw [huberDeriv_def, min_eq_right (by linarith), max_eq_left hu_lt.le]
        refine (hneg_lin u).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hu_lt] with t ht
        have ht_lt : t < -ξ := ht
        have ht_neg : t < 0 := by linarith
        rw [huberLoss_of_gt (by rw [abs_of_neg ht_neg]; linarith), abs_of_neg ht_neg]
    · rcases eq_or_eq_neg_of_abs_eq (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)) with
        hu_eq | hu_eq
      · rw [hu_eq, huberDeriv_def, min_self, max_eq_right (by linarith),
          ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := ξ)]
        refine HasDerivWithinAt.union ?_ ?_
        · refine (hquad ξ).hasDerivWithinAt.congr_of_eventuallyEq ?_
            (huberLoss_of_abs_le (by rw [abs_of_pos hξ]))
          filter_upwards [Ioc_mem_nhdsLE (by linarith : -ξ < ξ)] with t ht
          exact huberLoss_of_abs_le (abs_le.mpr ⟨ht.1.le, ht.2⟩)
        · refine (hpos_lin ξ).hasDerivWithinAt.congr_of_eventuallyEq ?_
            (by rw [huberLoss_of_abs_le (by rw [abs_of_pos hξ])]; ring)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ge : ξ ≤ t := ht
          have ht_pos : 0 < t := lt_of_lt_of_le hξ ht_ge
          by_cases hteq : t = ξ
          · subst hteq; rw [huberLoss_of_abs_le (by rw [abs_of_pos hξ])]; ring
          · have ht_gt : ξ < t := lt_of_le_of_ne ht_ge (Ne.symm hteq)
            rw [huberLoss_of_gt (by rwa [abs_of_pos ht_pos]), abs_of_pos ht_pos]
      · rw [hu_eq, huberDeriv_def, min_eq_right (by linarith), max_self,
          ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := -ξ)]
        refine HasDerivWithinAt.union ?_ ?_
        · refine (hneg_lin (-ξ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
            (by rw [huberLoss_of_abs_le (by rw [abs_neg, abs_of_pos hξ])]; ring)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_le : t ≤ -ξ := ht
          have ht_neg : t < 0 := lt_of_le_of_lt ht_le (neg_lt_zero.mpr hξ)
          by_cases hteq : t = -ξ
          · subst hteq; rw [huberLoss_of_abs_le (by rw [abs_neg, abs_of_pos hξ])]; ring
          · have ht_lt : t < -ξ := lt_of_le_of_ne ht_le hteq
            rw [huberLoss_of_gt (by rw [abs_of_neg ht_neg]; linarith), abs_of_neg ht_neg]
        · refine (hquad (-ξ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
            (huberLoss_of_abs_le (by rw [abs_neg, abs_of_pos hξ]))
          filter_upwards [Ico_mem_nhdsGE (by linarith : -ξ < ξ)] with t ht
          exact huberLoss_of_abs_le (abs_le.mpr ⟨ht.1, ht.2.le⟩)

/-- `huberLoss ξ` is differentiable on `ℝ` for `0 < ξ`. -/
theorem differentiable_huberLoss {ξ : ℝ} (hξ : 0 < ξ) : Differentiable ℝ (huberLoss ξ) :=
  fun u ↦ (hasDerivAt_huberLoss hξ u).differentiableAt

/-- The derivative of `huberLoss ξ` equals `huberDeriv ξ` for `0 < ξ`. -/
theorem deriv_huberLoss {ξ : ℝ} (hξ : 0 < ξ) (u : ℝ) :
    deriv (huberLoss ξ) u = huberDeriv ξ u := (hasDerivAt_huberLoss hξ u).deriv

/-- The derivative of `huberLoss ξ` is `1`-Lipschitz continuous. -/
theorem abs_deriv_huberLoss_sub_le {ξ : ℝ} (hξ : 0 < ξ) (u v : ℝ) :
    |deriv (huberLoss ξ) u - deriv (huberLoss ξ) v| ≤ |u - v| := by
  rw [deriv_huberLoss hξ, deriv_huberLoss hξ, huberDeriv_def, huberDeriv_def]
  exact (show |max (-ξ) (min ξ u) - max (-ξ) (min ξ v)| ≤ |min ξ u - min ξ v| by
    simpa [abs_nonneg] using abs_max_sub_max_le_max (-ξ) (min ξ u) (-ξ) (min ξ v)).trans
    (by simpa [abs_nonneg] using abs_min_sub_min_le_max ξ u ξ v)

/-- `huberLoss ξ` is convex on `Set.univ` for `0 < ξ`. -/
theorem convexOn_huberLoss {ξ : ℝ} (hξ : 0 < ξ) : ConvexOn ℝ Set.univ (huberLoss ξ) := by
  refine Monotone.convexOn_univ_of_deriv (differentiable_huberLoss hξ) fun u v huv ↦ ?_
  rw [deriv_huberLoss hξ, deriv_huberLoss hξ, huberDeriv_def, huberDeriv_def]
  exact max_le_max_left (-ξ) (min_le_min_left ξ huv)

/-- `huberLoss ξ` is coercive (`huberLoss ξ u → +∞` as `|u| → ∞`) for `0 < ξ`. -/
theorem tendsto_huberLoss_cocompact {ξ : ℝ} (hξ : 0 < ξ) :
    Filter.Tendsto (huberLoss ξ) (Filter.cocompact ℝ) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let R : ℝ := max ξ (M / ξ + (1 / 2) * ξ) + 1
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall _ _,
    fun u hu ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hu
  change M ≤ huberLoss ξ u
  rw [huberLoss_of_gt (by linarith [le_max_left ξ (M / ξ + (1 / 2) * ξ)])]
  have hmul := mul_le_mul_of_nonneg_left
    (show M / ξ ≤ |u| - (1 / 2) * ξ by linarith [le_max_right ξ (M / ξ + (1 / 2) * ξ)]) hξ.le
  rwa [mul_div_cancel₀ _ hξ.ne'] at hmul

end CGAndHuber
end Papers.arxiv_2309_12235
