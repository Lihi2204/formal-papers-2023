module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v1), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Problem Setup, Deflation Operators, Spectral Tools, and Sequence Recurrences

This module formalizes the foundational definitions, matrix norms, spectral setup, deflation
operators, perturbation bounds, sequence recurrences, and spectral clustering definitions for the
error-propagation analysis of inexact Hotelling's deflation for Principal Component Analysis in
Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2310_04283.spectralNorm` and `Papers.arxiv_2310_04283.frobNorm`: the Euclidean
  operator norm `‖M‖₂` and Frobenius norm `‖M‖_F` on `Matrix (Fin d) (Fin d) ℝ`, exposed as
  explicit functions so both norms can appear simultaneously in the same statement without
  typeclass diamonds.
* `Papers.arxiv_2310_04283.rankOne`: the rank-one outer product matrix `u vᵀ` for vectors
  `u v : EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2310_04283.empiricalCov`, `Papers.arxiv_2310_04283.rayleighQuotient`, and
  `Papers.arxiv_2310_04283.multiPcaObjective`: the empirical covariance matrix `n⁻¹ Y Yᵀ`,
  single-component PCA Rayleigh objective `vᵀ M v`, and multi-component PCA trace objective
  `∑ k, vₖᵀ M vₖ`, together with their variational upper bounds and attainment at the leading
  eigenvectors.
* `Papers.arxiv_2310_04283.SpectrumSetup`, `Papers.arxiv_2310_04283.SpectrumSetup.eigengap`,
  and `Papers.arxiv_2310_04283.SpectrumSetup.minEigengap`: the standing spectral setup
  (`1 = λ₁* > λ₂* > ⋯ > λ_d* > 0` with orthonormal eigenvectors `u₁*, …, u_d*`), individual
  eigengaps `𝒯_j`, minimum eigengap `𝒯_{K,min}`, and the concrete 3-dimensional witness
  `Papers.arxiv_2310_04283.exampleSpectrumSetupFinThree`.
* `Papers.arxiv_2310_04283.deflateStep`, `Papers.arxiv_2310_04283.empiricalDeflation`, and
  `Papers.arxiv_2310_04283.idealDeflation`: Hotelling's rank-one deflation step, the empirical
  deflation sequence `Σ_k`, the ideal deflation sequence `Σ_k*`, and the spectral decomposition of
  `Σ_k*`.
* `Papers.arxiv_2310_04283.sortedEigenvalue`,
  `Papers.arxiv_2310_04283.abs_sortedEigenvalue_sub_le_spectralNorm`, and
  `Papers.arxiv_2310_04283.davis_kahan_sinTheta_top`: decreasingly sorted eigenvalues of real
  symmetric matrices, Weyl's perturbation inequality, and the Davis-Kahan `sin Θ` theorem for top
  eigenvectors.
* `Papers.arxiv_2310_04283.alignedUnitVec`,
  `Papers.arxiv_2310_04283.sum_acc_seq_growth_exact`,
  `Papers.arxiv_2310_04283.sum_acc_seq_growth_le`, `Papers.arxiv_2310_04283.prod_sum_seq_eq`,
  and `Papers.arxiv_2310_04283.prod_sum_seq_le_of_nonpos`: sign-aligned unit eigenvectors,
  error-vector triangle decompositions, and the cumulative-sum and linear sequence recurrences.
* `Papers.arxiv_2310_04283.rbfWeight`, `Papers.arxiv_2310_04283.normalizedLaplacian`, and
  `Papers.arxiv_2310_04283.clusteringMutualInfo`: the Gaussian radial basis function similarity
  weight, symmetric normalized graph Laplacian, and clustering mutual information metric.

## Source correspondence

* Single-component and multi-component PCA: `empiricalCov`, `rayleighQuotient`,
  `multiPcaObjective`, `rayleighQuotient_le_top`, `multiPcaObjective_le_sum_top`,
  `multiPcaObjective_attained`.
* Hotelling's deflation, Algorithm 1, and ideal deflation: `deflateStep`,
  `deflateStep_eq_sub_mul`, `empiricalDeflation`, `idealDeflation`.
* Numerical error vector and sign-aligned top eigenvector: `pcaErrorVec`, `alignedUnitVec`,
  `norm_alignedUnitVec_sub_le`, `norm_sub_le_norm_sub_add_norm_pcaErrorVec`.
* Standing spectral assumption: `SpectrumSetup`,
  `SpectrumSetup.eigengap`, `SpectrumSetup.minEigengap`, `exampleSpectrumSetupFinThree`.
* Weyl's inequality and Davis-Kahan `sin Θ` theorem: `abs_sortedEigenvalue_sub_le_spectralNorm`,
  `abs_sortedEigenvalue_sub_le_frobNorm`, `davis_kahan_sinTheta_top`,
  `norm_sub_sq_of_unit`, `norm_sub_le_sqrt_two_mul_sinTheta`.
* Spectral decomposition of ideal deflation:
  `idealDeflation_eq_sum`, `toEuclideanLin_idealDeflation_uStar`,
  `sortedEigenvalue_idealDeflation`, `spectralNorm_idealDeflation`.
* Cumulative and linear sequence recurrences: `sum_acc_seq_growth_exact_sum`,
  `sum_acc_seq_growth_exact`,
  `sum_acc_seq_growth_le_sum`, `sum_acc_seq_growth_le`, `prod_sum_seq_eq`,
  `prod_sum_seq_eq_of_zero`, `prod_sum_seq_le`, `prod_sum_seq_le_of_nonpos`.
* Spectral clustering similarity graph and mutual information: `rbfWeight`,
  `normalizedLaplacian`, `clusteringMutualInfo`.
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators

/-! ### Matrix Norms and Rank-One Outer Products -/

/-- The spectral norm (Euclidean `ℓ²` operator norm `‖M‖₂`) of a square real matrix `M`, defined
as the operator norm of the associated continuous linear endomorphism on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def spectralNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖

/-- The Frobenius norm `‖M‖_F = √(∑ i, ∑ j, (M i j)²)` of a square real matrix `M`, defined via
`Matrix.frobeniusSeminormedAddCommGroup`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M

/-- Unfolding lemma for `spectralNorm`. -/
theorem spectralNorm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm M = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by rfl

/-- Unfolding lemma for `frobNorm`. -/
theorem frobNorm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm M =
      @Norm.norm (Matrix (Fin d) (Fin d) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by
  rfl

/-- The spectral norm of any matrix is nonnegative. -/
theorem spectralNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ spectralNorm M :=
  norm_nonneg _

/-- The Frobenius norm of any matrix is nonnegative. -/
theorem frobNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNorm M := by
  open scoped Matrix.Norms.Frobenius in exact norm_nonneg M

/-- The spectral norm of the zero matrix is zero. -/
@[simp]
theorem spectralNorm_zero {d : ℕ} : spectralNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [spectralNorm]

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp]
theorem frobNorm_zero {d : ℕ} : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  open scoped Matrix.Norms.Frobenius in exact norm_zero

/-- The spectral norm is invariant under negation. -/
@[simp]
theorem spectralNorm_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (-M) = spectralNorm M := by simp [spectralNorm]

/-- The Frobenius norm is invariant under negation. -/
@[simp]
theorem frobNorm_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (-M) = frobNorm M := by
  open scoped Matrix.Norms.Frobenius in exact norm_neg M

/-- The spectral norm of a matrix difference is symmetric. -/
theorem spectralNorm_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (A - B) = spectralNorm (B - A) := by
  rw [spectralNorm, spectralNorm, map_sub, map_sub, norm_sub_rev]

/-- The Frobenius norm of a matrix difference is symmetric. -/
theorem frobNorm_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  open scoped Matrix.Norms.Frobenius in exact norm_sub_rev A B

/-- The spectral norm satisfies the triangle inequality. -/
theorem spectralNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  rw [spectralNorm, map_add]; exact norm_add_le _ _

/-- The Frobenius norm satisfies the triangle inequality. -/
theorem frobNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  open scoped Matrix.Norms.Frobenius in exact norm_add_le A B

/-- Triangle inequality for the spectral norm of differences. -/
theorem spectralNorm_sub_le {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (A - C) ≤ spectralNorm (A - B) + spectralNorm (B - C) := by
  rw [← sub_add_sub_cancel A B C]; exact spectralNorm_add_le (A - B) (B - C)

/-- Triangle inequality for the Frobenius norm of differences. -/
theorem frobNorm_sub_le {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  rw [← sub_add_sub_cancel A B C]; exact frobNorm_add_le (A - B) (B - C)

/-- The spectral norm is homogeneous with respect to scalar multiplication. -/
theorem spectralNorm_smul {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (c • M) = |c| * spectralNorm M := by
  rw [spectralNorm, map_smul, norm_smul, Real.norm_eq_abs, spectralNorm]

/-- The Frobenius norm is homogeneous with respect to scalar multiplication. -/
theorem frobNorm_smul {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (c • M) = |c| * frobNorm M := by
  open scoped Matrix.Norms.Frobenius in simpa [frobNorm, Real.norm_eq_abs] using norm_smul c M

/-- The spectral norm is submultiplicative. -/
theorem spectralNorm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  rw [spectralNorm, map_mul]; exact norm_mul_le _ _

/-- The Frobenius norm is submultiplicative. -/
theorem frobNorm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  open scoped Matrix.Norms.Frobenius in exact Matrix.frobenius_norm_mul A B

/-- The Euclidean norm of `M v` is bounded by `spectralNorm M * ‖v‖`. -/
theorem norm_toEuclideanLin_le_spectralNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖M.toEuclideanLin v‖ ≤ spectralNorm M * ‖v‖ := by
  simpa [spectralNorm, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v

/-- The bilinear form `|⟪u, M v⟫|` is bounded by `spectralNorm M * ‖u‖ * ‖v‖`. -/
theorem abs_inner_toEuclideanLin_le_spectralNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, M.toEuclideanLin v⟫| ≤ spectralNorm M * ‖u‖ * ‖v‖ := by
  calc |⟪u, M.toEuclideanLin v⟫|
      ≤ ‖u‖ * ‖M.toEuclideanLin v‖ := abs_real_inner_le_norm u (M.toEuclideanLin v)
    _ ≤ ‖u‖ * (spectralNorm M * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm M v) (norm_nonneg u)
    _ = spectralNorm M * ‖u‖ * ‖v‖ := by ring

/-- If `‖M v‖ ≤ C * ‖v‖` holds for all vectors `v` with `0 ≤ C`, then `spectralNorm M ≤ C`. -/
theorem spectralNorm_le_of_forall_norm_toEuclideanLin_le {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℝ (Fin d), ‖M.toEuclideanLin v‖ ≤ C * ‖v‖) :
    spectralNorm M ≤ C :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) M).opNorm_le_bound hC fun v ↦ by
    simpa [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using h v

/-- The squared Frobenius norm of a real matrix is the sum of the squares of its entries. -/
theorem frobNorm_sq_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm M ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  change ‖M‖ ^ 2 = _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- The Frobenius norm of a real matrix equals the square root of the sum of squared entries. -/
theorem frobNorm_eq_sqrt {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm M = Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2) := by
  rw [← frobNorm_sq_eq, Real.sqrt_sq (frobNorm_nonneg M)]

/-- Coordinate evaluation of `(M.toEuclideanLin w).ofLp l`. -/
private theorem toEuclideanLin_ofLp_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    (M.toEuclideanLin w).ofLp l = ∑ k : Fin d, M l k * w.ofLp k := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Each coordinate `(M v) i` of `M.toEuclideanLin v` is the inner product of `v` with the `i`-th
row of `M`. -/
private theorem toEuclideanLin_apply_eq_inner_row {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (M.toEuclideanLin v).ofLp i = ⟪v, WithLp.toLp 2 (fun j : Fin d ↦ M i j)⟫ := by
  simp only [toEuclideanLin_ofLp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- The squared Frobenius norm equals the sum of `‖M (b j)‖²` over any orthonormal basis `b` of
`EuclideanSpace ℝ (Fin d)`. -/
theorem frobNorm_sq_eq_sum_orthonormalBasis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    frobNorm M ^ 2 = ∑ j : Fin d, ‖M.toEuclideanLin (b j)‖ ^ 2 := by
  have hcol (j : Fin d) : ‖M.toEuclideanLin (b j)‖ ^ 2 =
      ∑ i : Fin d, ⟪b j, WithLp.toLp 2 (fun k : Fin d ↦ M i k)⟫ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_apply_eq_inner_row]
  simp_rw [hcol]
  rw [Finset.sum_comm, frobNorm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow := b.sum_sq_norm_inner_right (WithLp.toLp 2 (fun k : Fin d ↦ M i k))
  simp only [Real.norm_eq_abs, sq_abs] at hrow
  rw [hrow, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- The spectral norm of a matrix is bounded above by its Frobenius norm (`‖M‖₂ ≤ ‖M‖_F`). -/
theorem spectralNorm_le_frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm M ≤ frobNorm M := by
  refine spectralNorm_le_of_forall_norm_toEuclideanLin_le (frobNorm_nonneg M) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg M) (norm_nonneg v))).mp ?_
  rw [mul_pow, frobNorm_sq_eq, Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_apply_eq_inner_row]
  calc ⟪v, WithLp.toLp 2 (fun j : Fin d ↦ M i j)⟫ ^ 2
      = |⟪v, WithLp.toLp 2 (fun j : Fin d ↦ M i j)⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖v‖ * ‖WithLp.toLp 2 (fun j : Fin d ↦ M i j)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = (∑ j : Fin d, (M i j) ^ 2) * ‖v‖ ^ 2 := by
        rw [mul_comm ‖v‖, mul_pow, EuclideanSpace.norm_sq_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- The rank-one outer product matrix `u vᵀ` with `(i, j)`-entry `u_i v_j` for vectors
`u v : EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
def rankOne {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

/-- Entrywise evaluation of `rankOne u v`. -/
@[simp]
theorem rankOne_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rankOne u v i j = u.ofLp i * v.ofLp j := by rfl

/-- The transpose of `rankOne u v` is `rankOne v u`. -/
@[simp]
theorem transpose_rankOne {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    (rankOne u v)ᵀ = rankOne v u := by ext i j; simp [rankOne, mul_comm]

/-- Helper: real scalar multiplication preserves `Matrix.IsHermitian`. -/
private theorem isHermitian_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (c : ℝ) : (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, hM.eq]

/-- A symmetric rank-one matrix `u uᵀ` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_rankOne_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (rankOne u u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_rankOne]

/-- A symmetric rank-one matrix `u uᵀ` is positive semidefinite. -/
theorem posSemidef_rankOne_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (rankOne u u).PosSemidef := by
  have h : rankOne u u = Matrix.vecMulVec u.ofLp (star u.ofLp) := by
    ext i j; simp [rankOne, Matrix.vecMulVec_apply]
  rw [h]; exact Matrix.posSemidef_vecMulVec_self_star u.ofLp

/-- Action of a rank-one outer product matrix `u vᵀ` on a Euclidean vector `w`:
`(u vᵀ) w = ⟪v, w⟫ • u`. -/
@[simp]
theorem toEuclideanLin_rankOne {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    (rankOne u v).toEuclideanLin w = ⟪v, w⟫ • u := by
  apply PiLp.ext fun i ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOne_apply, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Frobenius norm of a rank-one outer product `u vᵀ` is `‖u‖ * ‖v‖`. -/
@[simp]
theorem frobNorm_rankOne {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    frobNorm (rankOne u v) = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp ?_
  rw [frobNorm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by
    simp only [rankOne_apply, Real.norm_eq_abs, sq_abs]; ring

/-- The spectral norm of a rank-one outer product `u vᵀ` is at most `‖u‖ * ‖v‖`. -/
theorem spectralNorm_rankOne_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    spectralNorm (rankOne u v) ≤ ‖u‖ * ‖v‖ :=
  (spectralNorm_le_frobNorm (rankOne u v)).trans_eq (frobNorm_rankOne u v)

/-- Rank-one decomposition `u uᵀ - w wᵀ = u (u - w)ᵀ + (u - w) wᵀ`. -/
theorem rankOne_self_sub_rankOne_self {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    rankOne u u - rankOne w w = rankOne u (u - w) + rankOne (u - w) w := by
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, rankOne_apply, PiLp.sub_apply]; ring

/-- The Frobenius norm of `u uᵀ - w wᵀ` is bounded by `(‖u‖ + ‖w‖) * ‖u - w‖`. -/
theorem frobNorm_rankOne_self_sub_le {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    frobNorm (rankOne u u - rankOne w w) ≤ (‖u‖ + ‖w‖) * ‖u - w‖ := by
  rw [rankOne_self_sub_rankOne_self]
  calc frobNorm (rankOne u (u - w) + rankOne (u - w) w)
      ≤ frobNorm (rankOne u (u - w)) + frobNorm (rankOne (u - w) w) := frobNorm_add_le _ _
    _ = ‖u‖ * ‖u - w‖ + ‖u - w‖ * ‖w‖ := by rw [frobNorm_rankOne, frobNorm_rankOne]
    _ = (‖u‖ + ‖w‖) * ‖u - w‖ := by ring

/-! ### Single-Component and Multi-Component PCA -/

/-- The empirical covariance matrix `n⁻¹ • (Y * Yᵀ)` of `n` centered `d`-dimensional data points
arranged as the columns of `Y : Matrix (Fin d) (Fin n) ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalCov {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • (Y * Yᵀ)

/-- The empirical covariance matrix `n⁻¹ • (Y * Yᵀ)` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_empiricalCov {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    (empiricalCov Y).IsHermitian := by
  have hY : Yᵀ = Yᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial Y).symm
  rw [empiricalCov, hY]
  exact isHermitian_smul_real (Matrix.isHermitian_mul_conjTranspose_self Y) (n : ℝ)⁻¹

/-- The empirical covariance matrix `n⁻¹ • (Y * Yᵀ)` is positive semidefinite. -/
theorem posSemidef_empiricalCov {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    (empiricalCov Y).PosSemidef := by
  have hY : Yᵀ = Yᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial Y).symm
  rw [empiricalCov, hY]; exact (Matrix.posSemidef_self_mul_conjTranspose Y).smul (by positivity)

/-- The single-component PCA Rayleigh quotient objective `vᵀ M v = ⟪v, M v⟫`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rayleighQuotient {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v, M.toEuclideanLin v⟫

/-- Unfolding lemma for `rayleighQuotient`. -/
theorem rayleighQuotient_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighQuotient M v = ⟪v, M.toEuclideanLin v⟫ := by rfl

/-- The multi-component PCA objective `⟨M V, V⟩ = ∑ k : Fin K, (V k)ᵀ M (V k)` for a family of `K`
component vectors `V : Fin K → EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def multiPcaObjective {d K : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (V : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, rayleighQuotient M (V k)

/-- Unfolding lemma for `multiPcaObjective`. -/
theorem multiPcaObjective_def {d K : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (V : Fin K → EuclideanSpace ℝ (Fin d)) :
    multiPcaObjective M V = ∑ k : Fin K, rayleighQuotient M (V k) := by rfl

/-- Diagonal expansion of `rayleighQuotient M v` in any orthonormal eigenbasis `uStar` of `M` with
eigenvalues `lamStar`. -/
theorem rayleighQuotient_eq_sum_of_eigenbasis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (uStar j) = lamStar j • uStar j)
    (v : EuclideanSpace ℝ (Fin d)) :
    rayleighQuotient M v = ∑ j : Fin d, lamStar j * ⟪uStar j, v⟫ ^ 2 := by
  rw [rayleighQuotient, real_inner_comm]
  have h := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis M.toEuclideanLin uStar heig v
  simpa only [RCLike.re_to_real, OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs,
    sq_abs] using h

/-- Value of the Rayleigh quotient on a basis eigenvector `uStar j`. -/
theorem rayleighQuotient_eigenbasis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (uStar j) = lamStar j • uStar j) (j : Fin d) :
    rayleighQuotient M (uStar j) = lamStar j := by
  rw [rayleighQuotient, heig j, inner_smul_right, real_inner_self_eq_norm_mul_norm,
    uStar.orthonormal.1 j, mul_one, mul_one]

/-- Variational optimality for single-component PCA: if `uStar` is an orthonormal eigenbasis of `M`
with antitone eigenvalues `lamStar`, then `vᵀ M v ≤ λ₁*` for every unit vector `v` (`‖v‖ = 1`),
with equality attained at the leading eigenvector `uStar ⟨0, hd⟩`. -/
theorem rayleighQuotient_le_top {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (uStar j) = lamStar j • uStar j)
    (hanti : Antitone lamStar) (hd : 0 < d) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    rayleighQuotient M v ≤ lamStar ⟨0, hd⟩ := by
  rw [rayleighQuotient_eq_sum_of_eigenbasis M uStar lamStar heig v]
  calc ∑ j : Fin d, lamStar j * ⟪uStar j, v⟫ ^ 2
      ≤ ∑ j : Fin d, lamStar ⟨0, hd⟩ * ⟪uStar j, v⟫ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hanti (Fin.mk_le_mk.mpr (Nat.zero_le j.1))) (sq_nonneg _)
    _ = lamStar ⟨0, hd⟩ * ∑ j : Fin d, ⟪uStar j, v⟫ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = lamStar ⟨0, hd⟩ := by
        have hparseval := uStar.sum_sq_norm_inner_right v
        simp only [Real.norm_eq_abs, sq_abs, hv, one_pow] at hparseval
        rw [hparseval, mul_one]

/-- Variational optimality for multi-component PCA (Ky Fan's trace inequality): for any symmetric
matrix `M` with orthonormal eigenbasis `uStar` and antitone eigenvalues `lamStar`, and any
orthonormal family `V : Fin K → EuclideanSpace ℝ (Fin d)` of `K ≤ d` vectors, the multi-component
PCA objective `∑ k, (V k)ᵀ M (V k)` is at most the sum `∑ k : Fin K, lamStar k` of the top `K`
eigenvalues. -/
theorem multiPcaObjective_le_sum_top {d K : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsHermitian)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (uStar j) = lamStar j • uStar j)
    (hanti : Antitone lamStar) (hK : K ≤ d) {V : Fin K → EuclideanSpace ℝ (Fin d)}
    (hV : Orthonormal ℝ V) :
    multiPcaObjective M V ≤ ∑ k : Fin K, lamStar (Fin.castLE hK k) := by
  have hSymm : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace.trans (Fintype.card_fin d)
  have heigvals : hSymm.eigenvalues hd = lamStar :=
    hSymm.eigenvalues_eq_of_eigenbasis hd uStar hanti heig
  have hky := hSymm.sum_re_inner_apply_self_le_sum_eigenvalues hd hV
  simp only [RCLike.re_to_real, Fintype.card_fin, heigvals] at hky
  have hobj : multiPcaObjective M V = ∑ i : Fin K, ⟪M.toEuclideanLin (V i), V i⟫ := by
    simp only [multiPcaObjective, rayleighQuotient, real_inner_comm]
  rw [hobj]
  refine hky.trans_eq ?_
  have hmap : Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < K) =
      Finset.univ.map ⟨Fin.castLE hK, Fin.castLE_injective hK⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩
    rintro ⟨k, rfl⟩; exact k.2
  rw [hmap, Finset.sum_map]; rfl

/-- The top `K` eigenvectors `fun k : Fin K ↦ uStar (Fin.castLE hK k)` form an orthonormal family
and attain the maximum value `∑ k : Fin K, lamStar (Fin.castLE hK k)` of `multiPcaObjective M`. -/
theorem multiPcaObjective_attained {d K : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (uStar j) = lamStar j • uStar j) (hK : K ≤ d) :
    Orthonormal ℝ (fun k : Fin K ↦ uStar (Fin.castLE hK k)) ∧
      multiPcaObjective M (fun k : Fin K ↦ uStar (Fin.castLE hK k)) =
        ∑ k : Fin K, lamStar (Fin.castLE hK k) := by
  refine ⟨uStar.orthonormal.comp _ (Fin.castLE_injective hK), ?_⟩
  simp [multiPcaObjective, rayleighQuotient_eigenbasis M uStar lamStar heig]

/-! ### Standing Spectral Setup and Eigengaps -/

/-- The standing spectral setup for Hotelling's deflation: a real symmetric `d × d` matrix `sigma`
with orthonormal eigenbasis `uStar` and strictly decreasing positive eigenvalues `lamStar`
normalized so that the top eigenvalue equals `1` when `0 < d`. -/
structure SpectrumSetup (d : ℕ) where
  /-- The target real symmetric matrix `Σ ∈ ℝ^{d × d}`. -/
  sigma : Matrix (Fin d) (Fin d) ℝ
  /-- Symmetry of `Σ` (`Σᵀ = Σ`). -/
  isHermitian_sigma : sigma.IsHermitian
  /-- The eigenvalues `λ₁*, …, λ_d*` of `Σ`, indexed 0-based by `Fin d`. -/
  lamStar : Fin d → ℝ
  /-- The orthonormal basis of eigenvectors `u₁*, …, u_d*` of `Σ`. -/
  uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))
  /-- Spectral decomposition `Σ = ∑ j, λ_j* u_j* (u_j*)ᵀ`. -/
  sigma_eq_sum : sigma = ∑ j : Fin d, lamStar j • rankOne (uStar j) (uStar j)
  /-- Normalization `λ₁* = 1` of the leading eigenvalue when `0 < d`. -/
  lamStar_zero : ∀ hd : 0 < d, lamStar ⟨0, hd⟩ = 1
  /-- Strict decay `λ₁* > λ₂* > ⋯ > λ_d*` of the eigenvalues. -/
  strictAnti_lamStar : StrictAnti lamStar
  /-- Strict positivity `λ_j* > 0` of every eigenvalue. -/
  lamStar_pos : ∀ j : Fin d, 0 < lamStar j

namespace SpectrumSetup

attribute [nolint defsWithUnderscore]
  SpectrumSetup.sigma SpectrumSetup.lamStar SpectrumSetup.uStar

variable {d : ℕ} (S : SpectrumSetup d)

/-- The eigenvalues `lamStar` are antitone (non-increasing). -/
theorem antitone_lamStar : Antitone S.lamStar := S.strictAnti_lamStar.antitone

/-- Every eigenvalue `λ_j*` is nonnegative. -/
theorem lamStar_nonneg (j : Fin d) : 0 ≤ S.lamStar j := (S.lamStar_pos j).le

/-- Every eigenvalue `λ_j*` is at most `1`. -/
theorem lamStar_le_one (j : Fin d) : S.lamStar j ≤ 1 := by
  have hd : 0 < d := j.pos
  rw [← S.lamStar_zero hd]
  exact S.antitone_lamStar (Fin.mk_le_mk.mpr (Nat.zero_le j.1))

/-- Each basis vector `S.uStar j` is an eigenvector of `S.sigma` with eigenvalue `S.lamStar j`. -/
@[simp]
theorem toEuclideanLin_sigma_uStar (j : Fin d) :
    S.sigma.toEuclideanLin (S.uStar j) = S.lamStar j • S.uStar j := by
  rw [S.sigma_eq_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [S.uStar.orthonormal.1 j]
  · intro i _ hij; simp [S.uStar.orthonormal.2 hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Under the standing spectral setup, `S.sigma` is positive definite. -/
theorem posDef_sigma : S.sigma.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨S.isHermitian_sigma, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv0 : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hinner : star x ⬝ᵥ S.sigma *ᵥ x = rayleighQuotient S.sigma v := by
    change star x ⬝ᵥ S.sigma *ᵥ x = ⟪v, S.sigma.toEuclideanLin v⟫
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
      star_trivial, dotProduct, v]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, rayleighQuotient_eq_sum_of_eigenbasis S.sigma S.uStar S.lamStar
    S.toEuclideanLin_sigma_uStar v]
  have hsum_pos : 0 < ∑ j : Fin d, ⟪S.uStar j, v⟫ ^ 2 := by
    have hparseval := S.uStar.sum_sq_norm_inner_right v
    simp only [Real.norm_eq_abs, sq_abs] at hparseval
    rw [hparseval]; exact pow_pos (norm_pos_iff.mpr hv0) 2
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (S.lamStar_nonneg i) (sq_nonneg _))
    ⟨j, Finset.mem_univ j, mul_pos (S.lamStar_pos j) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj))⟩

/-- Extension of `S.lamStar` to all `j : ℕ` by setting `S.lamStarExt j = 0` for `j ≥ d`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lamStarExt (j : ℕ) : ℝ :=
  if h : j < d then S.lamStar ⟨j, h⟩ else 0

/-- For `j : Fin d`, `S.lamStarExt j.1` agrees with `S.lamStar j`. -/
@[simp]
theorem lamStarExt_coe (j : Fin d) : S.lamStarExt j.1 = S.lamStar j := by simp [lamStarExt, j.2]

/-- For `j ≥ d`, `S.lamStarExt j = 0`. -/
theorem lamStarExt_of_le {j : ℕ} (hj : d ≤ j) : S.lamStarExt j = 0 := by
  have h : ¬ j < d := not_lt.mpr hj; simp [lamStarExt, h]

/-- The extended eigenvalue sequence `S.lamStarExt : ℕ → ℝ` is nonnegative. -/
theorem lamStarExt_nonneg (j : ℕ) : 0 ≤ S.lamStarExt j := by
  unfold lamStarExt; split_ifs with h; exacts [S.lamStar_nonneg ⟨j, h⟩, le_rfl]

/-- The extended eigenvalue sequence `S.lamStarExt : ℕ → ℝ` is antitone. -/
theorem antitone_lamStarExt : Antitone S.lamStarExt := by
  intro i j hij
  by_cases hi : i < d
  · by_cases hj : j < d
    · simp only [lamStarExt, hi, hj, dite_true]
      exact S.antitone_lamStar (Fin.mk_le_mk.mpr hij)
    · simp only [lamStarExt, hi, hj, dite_true, dite_false]
      exact S.lamStar_nonneg ⟨i, hi⟩
  · have hj : ¬ j < d := fun h ↦ hi (lt_of_le_of_lt hij h)
    simp [lamStarExt, hi, hj]

/-- The `j`-th eigengap `𝒯_j` of `S.sigma`: `λ_j* - λ_{j+1}*` when `j + 1 < d`, and `λ_d*` at the
last index `j + 1 = d`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eigengap (j : Fin d) : ℝ :=
  if h : j.1 + 1 < d then S.lamStar j - S.lamStar ⟨j.1 + 1, h⟩ else S.lamStar j

/-- The eigengap `S.eigengap j` equals `S.lamStar j - S.lamStarExt (j.1 + 1)`. -/
theorem eigengap_eq_sub_lamStarExt (j : Fin d) :
    S.eigengap j = S.lamStar j - S.lamStarExt (j.1 + 1) := by
  unfold eigengap lamStarExt; split_ifs <;> ring

/-- Every eigengap `𝒯_j` is strictly positive. -/
theorem eigengap_pos (j : Fin d) : 0 < S.eigengap j := by
  unfold eigengap
  split_ifs with h
  · exact sub_pos.mpr (S.strictAnti_lamStar (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))
  · exact S.lamStar_pos j

/-- Every eigengap `𝒯_j` is nonnegative. -/
theorem eigengap_nonneg (j : Fin d) : 0 ≤ S.eigengap j := (S.eigengap_pos j).le

/-- Each eigengap `𝒯_j` is at most the corresponding eigenvalue `λ_j*`. -/
theorem eigengap_le_lamStar (j : Fin d) : S.eigengap j ≤ S.lamStar j := by
  rw [eigengap_eq_sub_lamStarExt]; linarith [S.lamStarExt_nonneg (j.1 + 1)]

/-- Every eigengap `𝒯_j` is at most `1`. -/
theorem eigengap_le_one (j : Fin d) : S.eigengap j ≤ 1 :=
  (S.eigengap_le_lamStar j).trans (S.lamStar_le_one j)

/-- For any `m > j.1`, `S.lamStar j - S.lamStarExt m ≥ S.eigengap j`. -/
theorem eigengap_le_lamStar_sub_lamStarExt (j : Fin d) {m : ℕ} (hm : j.1 < m) :
    S.eigengap j ≤ S.lamStar j - S.lamStarExt m := by
  rw [eigengap_eq_sub_lamStarExt]
  have hle : S.lamStarExt m ≤ S.lamStarExt (j.1 + 1) := S.antitone_lamStarExt (by omega)
  linarith

/-- The minimum eigengap `𝒯_{K,min} = min_{j < K} 𝒯_j` over the first `K` principal components
(with totalized value `0` when `{j : Fin d | j.1 < K}` is empty). -/
@[expose, nolint defsWithUnderscore]
noncomputable def minEigengap (K : ℕ) : ℝ :=
  if h : ∃ j : Fin d, j.1 < K then
    (Finset.univ.filter (fun j : Fin d ↦ j.1 < K)).inf'
      (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      S.eigengap
  else 0

/-- Helper unfolding `minEigengap` when `{j : Fin d | j.1 < K}` is nonempty. -/
private theorem minEigengap_eq_inf' {K : ℕ} (h : ∃ j : Fin d, j.1 < K) :
    S.minEigengap K = (Finset.univ.filter (fun j : Fin d ↦ j.1 < K)).inf'
      (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      S.eigengap := by simp [minEigengap, h]

/-- For every index `j : Fin d` with `j.1 < K`, `S.minEigengap K ≤ S.eigengap j`. -/
theorem minEigengap_le_eigengap {K : ℕ} {j : Fin d} (hj : j.1 < K) :
    S.minEigengap K ≤ S.eigengap j := by
  rw [S.minEigengap_eq_inf' ⟨j, hj⟩]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- For `0 < K` and `0 < d`, `S.minEigengap K` is strictly positive. -/
theorem minEigengap_pos {K : ℕ} (hK : 0 < K) (hd : 0 < d) : 0 < S.minEigengap K := by
  rw [S.minEigengap_eq_inf' ⟨⟨0, hd⟩, hK⟩, Finset.lt_inf'_iff]
  intro j _; exact S.eigengap_pos j

/-- For any `K : ℕ`, `S.minEigengap K` is nonnegative. -/
theorem minEigengap_nonneg (K : ℕ) : 0 ≤ S.minEigengap K := by
  unfold minEigengap
  split_ifs
  · rw [Finset.le_inf'_iff]; intro j _; exact S.eigengap_nonneg j
  · exact le_rfl

/-- Increasing the horizon `K` can only decrease `S.minEigengap K` once `0 < K₁` and `0 < d`. -/
theorem minEigengap_anti {K₁ K₂ : ℕ} (h1 : 0 < K₁) (hd : 0 < d) (h12 : K₁ ≤ K₂) :
    S.minEigengap K₂ ≤ S.minEigengap K₁ := by
  rw [S.minEigengap_eq_inf' ⟨⟨0, hd⟩, h1.trans_le h12⟩,
    S.minEigengap_eq_inf' ⟨⟨0, hd⟩, h1⟩, Finset.le_inf'_iff]
  intro j hj; rw [Finset.mem_filter] at hj
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2.trans_le h12⟩)

/-- For every index `j : Fin d` with `j.1 < K`, `S.minEigengap K ≤ S.lamStar j`. -/
theorem minEigengap_le_lamStar {K : ℕ} {j : Fin d} (hj : j.1 < K) :
    S.minEigengap K ≤ S.lamStar j :=
  (S.minEigengap_le_eigengap hj).trans (S.eigengap_le_lamStar j)

/-- For `0 < K` and `0 < d`, `S.minEigengap K ≤ 1`. -/
theorem minEigengap_le_one {K : ℕ} (hK : 0 < K) (hd : 0 < d) : S.minEigengap K ≤ 1 :=
  (S.minEigengap_le_lamStar (j := ⟨0, hd⟩) hK).trans (S.lamStar_le_one ⟨0, hd⟩)

end SpectrumSetup

/-- Concrete 3-dimensional eigenvalue vector `![1, 1/2, 1/4]` for demonstrating joint
non-vacuity of the standing spectral setup. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exampleLamStarFinThree : Fin 3 → ℝ :=
  ![1, (1 / 2 : ℝ), (1 / 4 : ℝ)]

/-- Concrete 3-dimensional witness of `SpectrumSetup 3` with eigenvalues `1 > 1/2 > 1/4 > 0` and
the standard orthonormal basis of `EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleSpectrumSetupFinThree : SpectrumSetup 3 where
  sigma := ∑ j : Fin 3, exampleLamStarFinThree j •
    rankOne (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ j)
  isHermitian_sigma := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_smul, transpose_rankOne]
  lamStar := exampleLamStarFinThree
  uStar := EuclideanSpace.basisFun (Fin 3) ℝ
  sigma_eq_sum := by rfl
  lamStar_zero := fun _ ↦ by rfl
  strictAnti_lamStar := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | contradiction | norm_num [exampleLamStarFinThree]
  lamStar_pos := by intro j; fin_cases j <;> norm_num [exampleLamStarFinThree]

@[simp]
theorem exampleSpectrumSetupFinThree_lamStar :
    exampleSpectrumSetupFinThree.lamStar = exampleLamStarFinThree := by rfl

@[simp]
theorem exampleSpectrumSetupFinThree_uStar :
    exampleSpectrumSetupFinThree.uStar = EuclideanSpace.basisFun (Fin 3) ℝ := by rfl

/-! ### Hotelling's Deflation, Ideal Deflation, and Spectral Decomposition -/

/-- A single step of Hotelling's rank-one deflation:
`deflateStep M v = M - (vᵀ M v) • (v vᵀ) = M - v vᵀ M v vᵀ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def deflateStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  M - rayleighQuotient M v • rankOne v v

/-- Unfolding lemma for `deflateStep`. -/
theorem deflateStep_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    deflateStep M v = M - rayleighQuotient M v • rankOne v v := by rfl

/-- Product identity `(u vᵀ) M (w zᵀ) = ⟪v, M w⟫ • (u zᵀ)`. -/
theorem rankOne_mul_matrix_mul_rankOne {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v w z : EuclideanSpace ℝ (Fin d)) :
    rankOne u v * M * rankOne w z = ⟪v, M.toEuclideanLin w⟫ • rankOne u z := by
  ext i j
  simp only [Matrix.mul_apply, rankOne_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Hotelling's deflation step `M - (vᵀ M v) • (v vᵀ)` coincides with the matrix product form
`M - (v vᵀ) M (v vᵀ)`. -/
theorem deflateStep_eq_sub_mul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    deflateStep M v = M - rankOne v v * M * rankOne v v := by
  rw [deflateStep, rankOne_mul_matrix_mul_rankOne, rayleighQuotient]

/-- Hotelling's deflation preserves symmetry (`IsHermitian`). -/
theorem isHermitian_deflateStep {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (v : EuclideanSpace ℝ (Fin d)) : (deflateStep M v).IsHermitian :=
  hM.sub (isHermitian_smul_real (isHermitian_rankOne_self v) (rayleighQuotient M v))

/-- Action of `deflateStep M v` on a vector `w`:
`(deflateStep M v) w = M w - (vᵀ M v) * ⟪v, w⟫ • v`. -/
theorem toEuclideanLin_deflateStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    (deflateStep M v).toEuclideanLin w =
      M.toEuclideanLin w - (rayleighQuotient M v * ⟪v, w⟫) • v := by
  rw [deflateStep, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_rankOne, smul_smul]

/-- The empirical deflation sequence `Σ_k` produced by sequentially deflating `M` along a sequence
of approximate principal components `v : ℕ → EuclideanSpace ℝ (Fin d)`. Here 0-based index `k : ℕ`
corresponds to the `(k + 1)`-th deflation matrix `Σ_{k+1}` in 1-based paper notation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalDeflation {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => M
  | k + 1 => deflateStep (empiricalDeflation M v k) (v k)

/-- At step `0`, the empirical deflation matrix is the initial matrix `M`. -/
@[simp]
theorem empiricalDeflation_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) : empiricalDeflation M v 0 = M := by rfl

/-- Recursive step for `empiricalDeflation`. -/
@[simp]
theorem empiricalDeflation_succ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    empiricalDeflation M v (k + 1) = deflateStep (empiricalDeflation M v k) (v k) := by rfl

/-- Every matrix in the empirical deflation sequence is symmetric when `M` is symmetric. -/
theorem isHermitian_empiricalDeflation {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (empiricalDeflation M v k).IsHermitian := by
  induction k with
  | zero => exact hM
  | succ k ih => exact isHermitian_deflateStep ih (v k)

/-- Unrolled action of the `k`-th empirical deflation matrix `Σ_k` on any vector `w`:
`Σ_k w = M w - ∑ k' < k, (v_{k'}ᵀ Σ_{k'} v_{k'}) ⟪v_{k'}, w⟫ • v_{k'}`. -/
theorem toEuclideanLin_empiricalDeflation {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    (empiricalDeflation M v k).toEuclideanLin w =
      M.toEuclideanLin w -
        ∑ k' ∈ Finset.range k,
          (rayleighQuotient (empiricalDeflation M v k') (v k') * ⟪v k', w⟫) • v k' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [empiricalDeflation_succ, toEuclideanLin_deflateStep, ih, Finset.sum_range_succ, sub_sub]

/-- The ideal ("ground-truth") deflation sequence `Σ_k*` obtained by deflating `S.sigma` along the
exact ground-truth eigenvectors `S.uStar`. Here 0-based index `k : ℕ` corresponds to `Σ_{k+1}*` in
1-based paper notation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def idealDeflation {d : ℕ} (S : SpectrumSetup d) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => S.sigma
  | k + 1 =>
      if h : k < d then deflateStep (idealDeflation S k) (S.uStar ⟨k, h⟩)
      else idealDeflation S k

/-- At step `0`, the ideal deflation matrix is `S.sigma`. -/
@[simp]
theorem idealDeflation_zero {d : ℕ} (S : SpectrumSetup d) :
    idealDeflation S 0 = S.sigma := by rfl

/-- Recursive step for `idealDeflation` when `k < d`. -/
theorem idealDeflation_succ_of_lt {d : ℕ} (S : SpectrumSetup d) {k : ℕ} (hk : k < d) :
    idealDeflation S (k + 1) = deflateStep (idealDeflation S k) (S.uStar ⟨k, hk⟩) := by
  change (if h : k < d then deflateStep (idealDeflation S k) (S.uStar ⟨k, h⟩)
    else idealDeflation S k) = _
  simp [hk]

/-- Spectral decomposition of the ideal deflation matrices:
`Σ_k* = ∑_{j ≥ k} λ_j* u_j* (u_j*)ᵀ`. -/
theorem idealDeflation_eq_sum {d : ℕ} (S : SpectrumSetup d) (k : ℕ) :
    idealDeflation S k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1),
        S.lamStar j • rankOne (S.uStar j) (S.uStar j) := by
  induction k with
  | zero => simpa using S.sigma_eq_sum
  | succ k ih =>
    by_cases hk : k < d
    · rw [idealDeflation_succ_of_lt S hk, deflateStep]
      have hray : rayleighQuotient (idealDeflation S k) (S.uStar ⟨k, hk⟩) =
          S.lamStar ⟨k, hk⟩ := by
        rw [rayleighQuotient, ih, map_sum, LinearMap.sum_apply, Finset.sum_eq_single ⟨k, hk⟩]
        · simp [inner_smul_right, S.uStar.orthonormal.1 ⟨k, hk⟩]
        · intro j _ hj; simp [S.uStar.orthonormal.2 hj]
        · intro hmem; simp at hmem
      rw [hray, ih]
      have hsplit : Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1) =
          insert (⟨k, hk⟩ : Fin d) (Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.1) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, add_sub_cancel_left]
    · have hge : d ≤ k := not_lt.mp hk
      have hemp1 : Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        exact j.2.trans_le hge
      have hemp2 : Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        exact j.2.trans_le (hge.trans (Nat.le_succ k))
      have hstep : idealDeflation S (k + 1) = idealDeflation S k := by simp [idealDeflation, hk]
      rw [hstep, ih, hemp1, hemp2]

/-- Single-step rank-one subtraction formula for the ideal deflation sequence: for `k < d`,
`Σ_{k+1}* = Σ_k* - λ_k* u_k* (u_k*)ᵀ`. -/
theorem idealDeflation_succ_eq_sub {d : ℕ} (S : SpectrumSetup d) {k : ℕ} (hk : k < d) :
    idealDeflation S (k + 1) =
      idealDeflation S k - S.lamStar ⟨k, hk⟩ • rankOne (S.uStar ⟨k, hk⟩) (S.uStar ⟨k, hk⟩) := by
  rw [idealDeflation_eq_sum S (k + 1), idealDeflation_eq_sum S k]
  have hsplit : Finset.univ.filter (fun j : Fin d ↦ k ≤ j.1) =
      insert (⟨k, hk⟩ : Fin d) (Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d ↦ k + 1 ≤ j.1) := by simp
  rw [hsplit, Finset.sum_insert hnotmem, add_sub_cancel_left]

/-- Action of the `k`-th ideal deflation matrix `Σ_k*` on each ground-truth eigenvector `u_ℓ*`:
`Σ_k* u_ℓ* = λ_ℓ* • u_ℓ*` if `ℓ ≥ k`, and `0` if `ℓ < k`. -/
theorem toEuclideanLin_idealDeflation_uStar {d : ℕ} (S : SpectrumSetup d) (k : ℕ) (ℓ : Fin d) :
    (idealDeflation S k).toEuclideanLin (S.uStar ℓ) =
      if k ≤ ℓ.1 then S.lamStar ℓ • S.uStar ℓ else 0 := by
  rw [idealDeflation_eq_sum, map_sum, LinearMap.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ℓ]
    · simp [S.uStar.orthonormal.1 ℓ]
    · intro j _ hj; simp [S.uStar.orthonormal.2 hj]
    · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hne : j ≠ ℓ := fun heq ↦ h (heq ▸ hj.2)
    simp [S.uStar.orthonormal.2 hne]

/-- Every ideal deflation matrix `Σ_k*` is symmetric (`IsHermitian`). -/
theorem isHermitian_idealDeflation {d : ℕ} (S : SpectrumSetup d) (k : ℕ) :
    (idealDeflation S k).IsHermitian := by
  rw [idealDeflation_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (isHermitian_smul_real (isHermitian_rankOne_self _) (S.lamStar j)).eq

/-- Every ideal deflation matrix `Σ_k*` is positive semidefinite. -/
theorem posSemidef_idealDeflation {d : ℕ} (S : SpectrumSetup d) (k : ℕ) :
    (idealDeflation S k).PosSemidef := by
  rw [idealDeflation_eq_sum]
  exact posSemidef_sum _ fun j _ ↦ (posSemidef_rankOne_self _).smul (S.lamStar_nonneg j)

/-- For `k < d`, the spectral norm of the ideal deflation matrix `Σ_k*` equals its top eigenvalue
`λ_k*`. -/
theorem spectralNorm_idealDeflation {d : ℕ} (S : SpectrumSetup d) {k : ℕ} (hk : k < d) :
    spectralNorm (idealDeflation S k) = S.lamStar ⟨k, hk⟩ := by
  refine le_antisymm ?_ ?_
  · refine spectralNorm_le_of_forall_norm_toEuclideanLin_le (S.lamStar_nonneg ⟨k, hk⟩) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (S.lamStar_nonneg ⟨k, hk⟩) (norm_nonneg v))).mp ?_
    let μ : Fin d → ℝ := fun ℓ ↦ if k ≤ ℓ.1 then S.lamStar ℓ else 0
    have hμ : ∀ ℓ, (idealDeflation S k).toEuclideanLin (S.uStar ℓ) = μ ℓ • S.uStar ℓ := by
      intro ℓ; rw [toEuclideanLin_idealDeflation_uStar]; split_ifs <;> simp [μ, *]
    rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis
      (idealDeflation S k).toEuclideanLin S.uStar hμ v]
    have hparseval : ‖v‖ ^ 2 = ∑ ℓ : Fin d, ‖S.uStar.repr v ℓ‖ ^ 2 := by
      simp_rw [S.uStar.repr_apply_apply]; exact (S.uStar.sum_sq_norm_inner_right v).symm
    rw [mul_pow, hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hμ_nonneg : 0 ≤ μ ℓ := by dsimp [μ]; split_ifs; exacts [S.lamStar_nonneg ℓ, le_rfl]
    have hμ_le : μ ℓ ≤ S.lamStar ⟨k, hk⟩ := by
      dsimp [μ]
      split_ifs with h
      · exact S.antitone_lamStar (Fin.mk_le_mk.mpr h)
      · exact S.lamStar_nonneg ⟨k, hk⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hμ_nonneg]
    exact pow_le_pow_left₀ hμ_nonneg hμ_le 2
  · have hu : ‖S.uStar ⟨k, hk⟩‖ = 1 := S.uStar.orthonormal.1 ⟨k, hk⟩
    have hact : (idealDeflation S k).toEuclideanLin (S.uStar ⟨k, hk⟩) =
        S.lamStar ⟨k, hk⟩ • S.uStar ⟨k, hk⟩ := by simp [toEuclideanLin_idealDeflation_uStar]
    have hle := norm_toEuclideanLin_le_spectralNorm (idealDeflation S k) (S.uStar ⟨k, hk⟩)
    rw [hact, norm_smul, Real.norm_eq_abs, abs_of_nonneg (S.lamStar_nonneg ⟨k, hk⟩), hu,
      mul_one, mul_one] at hle
    exact hle

/-! ### Sorted Eigenvalues, Weyl's Inequality, and Davis-Kahan Theorem -/

/-- The `j`-th decreasingly sorted eigenvalue of a real symmetric `d × d` matrix `M`, indexed by
`j : Fin d`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sortedEigenvalue {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (j : Fin d) : ℝ :=
  hM.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j)

/-- Unfolding lemma for `sortedEigenvalue`. -/
theorem sortedEigenvalue_def {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (j : Fin d) :
    sortedEigenvalue hM j = hM.eigenvalues₀ (finCongr (Fintype.card_fin d).symm j) := by rfl

/-- The sorted eigenvalues `sortedEigenvalue hM` are antitone (non-increasing). -/
theorem sortedEigenvalue_antitone {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) : Antitone (sortedEigenvalue hM) :=
  fun _ _ hij ↦ hM.eigenvalues₀_antitone hij

/-- An orthonormal eigenbasis of `EuclideanSpace ℝ (Fin d)` corresponding to the decreasingly
sorted eigenvalues `sortedEigenvalue hM`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sortedEigenvectorBasis {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace).reindex
    (finCongr (Fintype.card_fin d))

/-- The `j`-th vector of `sortedEigenvectorBasis hM` is an eigenvector of `M` with eigenvalue
`sortedEigenvalue hM j`. -/
@[simp]
theorem toEuclideanLin_sortedEigenvectorBasis {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (j : Fin d) :
    M.toEuclideanLin (sortedEigenvectorBasis hM j) =
      sortedEigenvalue hM j • sortedEigenvectorBasis hM j := by
  rw [sortedEigenvectorBasis, OrthonormalBasis.reindex_apply, sortedEigenvalue,
    Matrix.IsHermitian.eigenvalues₀]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).apply_eigenvectorBasis
    finrank_euclideanSpace (finCongr (Fintype.card_fin d).symm j)

/-- Every symmetric matrix `M` admits an orthonormal basis of eigenvectors matching
`sortedEigenvalue hM`. -/
theorem exists_orthonormalBasis_eigenvectors {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ j : Fin d, M.toEuclideanLin (b j) = sortedEigenvalue hM j • b j :=
  ⟨sortedEigenvectorBasis hM, toEuclideanLin_sortedEigenvectorBasis hM⟩

/-- Uniqueness of sorted eigenvalues: if an orthonormal basis `w` diagonalizes a symmetric matrix
`M` with an antitone eigenvalue sequence `μ : Fin d → ℝ`, then `sortedEigenvalue hM = μ`. -/
theorem sortedEigenvalue_eq_of_eigenbasis {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (w : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {μ : Fin d → ℝ} (hμ : Antitone μ)
    (hw : ∀ i : Fin d, M.toEuclideanLin (w i) = μ i • w i) :
    sortedEigenvalue hM = μ := by
  have hSymm : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace.trans (Fintype.card_fin d)
  have heq := hSymm.eigenvalues_eq_of_eigenbasis hd w hμ hw
  funext j
  rw [sortedEigenvalue, Matrix.IsHermitian.eigenvalues₀,
    hSymm.eigenvalues_cast finrank_euclideanSpace hd (Fintype.card_fin d)]
  simpa using congrFun heq j

/-- Cyclic shift permutation on `Fin d` sending `j` to `(k + j) mod d` when `k < d`, used to sort
the eigenbasis of `idealDeflation S k` in descending eigenvalue order. -/
private def cyclicShiftEquivOfLt {d k : ℕ} (hk : k < d) : Fin d ≃ Fin d where
  toFun j :=
    if h : k + j.1 < d then ⟨k + j.1, h⟩
    else ⟨k + j.1 - d, by have := j.2; omega⟩
  invFun i :=
    if h : k ≤ i.1 then ⟨i.1 - k, by have := i.2; omega⟩
    else ⟨i.1 + d - k, by have := i.2; omega⟩
  left_inv j := by
    have hj : j.1 < d := j.2
    ext; dsimp only; split_ifs with h1 h2 h2 <;> simp only at h2 ⊢ <;> omega
  right_inv i := by
    have hi : i.1 < d := i.2
    ext; dsimp only; split_ifs with h1 h2 h2 <;> simp only at h2 ⊢ <;> omega

/-- Exact formula for the decreasingly sorted eigenvalues of the `k`-th ideal deflation matrix:
`λ_j(Σ_k*) = λ_{k+j}*` when `k + j < d`, and `0` when `k + j ≥ d`. -/
theorem sortedEigenvalue_idealDeflation {d : ℕ} (S : SpectrumSetup d) (k : ℕ) (j : Fin d) :
    sortedEigenvalue (isHermitian_idealDeflation S k) j = S.lamStarExt (k + j.1) := by
  by_cases hlt : k < d
  · let e := cyclicShiftEquivOfLt hlt
    let w := S.uStar.reindex e.symm
    let μ : Fin d → ℝ := fun i ↦ S.lamStarExt (k + i.1)
    have hμ : Antitone μ := fun i₁ i₂ h12 ↦ S.antitone_lamStarExt (by omega)
    have hw : ∀ i : Fin d, (idealDeflation S k).toEuclideanLin (w i) = μ i • w i := by
      intro i; dsimp only [w]
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, toEuclideanLin_idealDeflation_uStar]
      dsimp only [e, cyclicShiftEquivOfLt, μ]
      by_cases hi : k + i.1 < d
      · simp [hi, SpectrumSetup.lamStarExt]
      · have hnotle : ¬ (k ≤ k + i.1 - d) := by have := i.2; omega
        simp [hi, hnotle, SpectrumSetup.lamStarExt]
    exact congrFun (sortedEigenvalue_eq_of_eigenbasis
      (isHermitian_idealDeflation S k) w hμ hw) j
  · have hge : d ≤ k := not_lt.mp hlt
    let μ : Fin d → ℝ := fun _ ↦ 0
    have hμ : Antitone μ := fun _ _ _ ↦ le_rfl
    have hw : ∀ i : Fin d,
        (idealDeflation S k).toEuclideanLin (S.uStar i) = μ i • S.uStar i := by
      intro i; rw [toEuclideanLin_idealDeflation_uStar]
      have hnotle : ¬ (k ≤ i.1) := not_le.mpr (i.2.trans_le hge)
      simp [hnotle, μ]
    rw [congrFun (sortedEigenvalue_eq_of_eigenbasis
      (isHermitian_idealDeflation S k) S.uStar hμ hw) j]
    exact (S.lamStarExt_of_le (by omega)).symm

/-- For `k < d`, the top sorted eigenvalue of `idealDeflation S k` is `S.lamStar ⟨k, hk⟩`. -/
@[simp]
theorem sortedEigenvalue_idealDeflation_zero {d : ℕ} (S : SpectrumSetup d) {k : ℕ} (hk : k < d) :
    sortedEigenvalue (isHermitian_idealDeflation S k) ⟨0, by omega⟩ = S.lamStar ⟨k, hk⟩ := by
  rw [sortedEigenvalue_idealDeflation]; simp [SpectrumSetup.lamStarExt, hk]

/-- For `k < d` and any non-leading index `j ≠ ⟨0, _⟩`, the spectral gap between the top eigenvalue
`λ_k*` of `idealDeflation S k` and its `j`-th sorted eigenvalue is at least `S.eigengap ⟨k, hk⟩`. -/
theorem eigengap_le_lamStar_sub_sortedEigenvalue_idealDeflation {d : ℕ} (S : SpectrumSetup d)
    {k : ℕ} (hk : k < d) {j : Fin d} (hj : j ≠ ⟨0, by omega⟩) :
    S.eigengap ⟨k, hk⟩ ≤
      S.lamStar ⟨k, hk⟩ - sortedEigenvalue (isHermitian_idealDeflation S k) j := by
  rw [sortedEigenvalue_idealDeflation]
  have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
  exact S.eigengap_le_lamStar_sub_lamStarExt ⟨k, hk⟩ (by change k < k + j.1; omega)

/-- For any symmetric matrix `M` and `0 < d`, `vᵀ M v ≤ λ₁(M) * ‖v‖²`. -/
theorem rayleighQuotient_le_sortedEigenvalue_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    rayleighQuotient M v ≤ sortedEigenvalue hM ⟨0, hd⟩ * ‖v‖ ^ 2 := by
  rw [rayleighQuotient_eq_sum_of_eigenbasis M (sortedEigenvectorBasis hM) (sortedEigenvalue hM)
    (toEuclideanLin_sortedEigenvectorBasis hM) v]
  have hparseval : ‖v‖ ^ 2 = ∑ j : Fin d, ⟪sortedEigenvectorBasis hM j, v⟫ ^ 2 := by
    have h := (sortedEigenvectorBasis hM).sum_sq_norm_inner_right v
    simp only [Real.norm_eq_abs, sq_abs] at h; exact h.symm
  rw [hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (sortedEigenvalue_antitone hM (Fin.mk_le_mk.mpr (Nat.zero_le j.1))) (sq_nonneg _)

/-- Every sorted eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem sortedEigenvalue_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (j : Fin d) : 0 ≤ sortedEigenvalue hM.isHermitian j :=
  hM.eigenvalues₀_nonneg (finCongr (Fintype.card_fin d).symm j)

/-- **Weyl's Inequality**: for any two real symmetric `d × d` matrices `M` and `MStar`, their
`j`-th sorted eigenvalues differ by at most `spectralNorm (MStar - M)`. -/
theorem abs_sortedEigenvalue_sub_le_spectralNorm {d : ℕ} {M MStar : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hMStar : MStar.IsHermitian) (j : Fin d) :
    |sortedEigenvalue hMStar j - sortedEigenvalue hM j| ≤ spectralNorm (MStar - M) := by
  open scoped Matrix.Norms.L2Operator in
  simpa [sortedEigenvalue, spectralNorm, Matrix.cstar_norm_def] using
    hMStar.abs_eigenvalues₀_sub_le_norm hM (finCongr (Fintype.card_fin d).symm j)

/-- Corollary of Weyl's inequality using the Frobenius norm:
`|λ_j(M*) - λ_j(M)| ≤ ‖M* - M‖_F`. -/
theorem abs_sortedEigenvalue_sub_le_frobNorm {d : ℕ} {M MStar : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hMStar : MStar.IsHermitian) (j : Fin d) :
    |sortedEigenvalue hMStar j - sortedEigenvalue hM j| ≤ frobNorm (MStar - M) :=
  (abs_sortedEigenvalue_sub_le_spectralNorm hM hMStar j).trans (spectralNorm_le_frobNorm _)

/-- Eigenvector-perturbation inner-product identity: if `M = MStar + H` with `M` symmetric, `a` is
an eigenvector of `M` with eigenvalue `σ`, and `aStar` is an eigenvector of `MStar` with eigenvalue
`σStar`, then `(σ - σStar) * ⟪a, aStar⟫ = ⟪a, H aStar⟫`. -/
theorem mul_inner_eigenvector_eq_inner_perturbation {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (hdecomp : M = MStar + H)
    {a aStar : EuclideanSpace ℝ (Fin d)} {σ σStar : ℝ}
    (ha : M.toEuclideanLin a = σ • a) (haStar : MStar.toEuclideanLin aStar = σStar • aStar) :
    (σ - σStar) * ⟪a, aStar⟫ = ⟪a, H.toEuclideanLin aStar⟫ := by
  have hSymm : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have h1 : ⟪a, M.toEuclideanLin aStar⟫ = σ * ⟪a, aStar⟫ := by
    rw [← hSymm a aStar, ha, inner_smul_left, RCLike.conj_to_real]
  have h2 : ⟪a, M.toEuclideanLin aStar⟫ = σStar * ⟪a, aStar⟫ + ⟪a, H.toEuclideanLin aStar⟫ := by
    rw [hdecomp, map_add, LinearMap.add_apply, inner_add_right, haStar, inner_smul_right]
  linarith

/-- If `σ ≠ σStar` under the hypotheses of `mul_inner_eigenvector_eq_inner_perturbation`, then
`⟪a, aStar⟫ = ⟪a, H aStar⟫ / (σ - σStar)`. -/
theorem inner_eigenvector_eq_div_of_ne {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (hdecomp : M = MStar + H)
    {a aStar : EuclideanSpace ℝ (Fin d)} {σ σStar : ℝ}
    (ha : M.toEuclideanLin a = σ • a) (haStar : MStar.toEuclideanLin aStar = σStar • aStar)
    (hne : σ ≠ σStar) :
    ⟪a, aStar⟫ = ⟪a, H.toEuclideanLin aStar⟫ / (σ - σStar) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact mul_inner_eigenvector_eq_inner_perturbation hM hdecomp ha haStar

/-- Residual form of the **Davis-Kahan `sin Θ` Theorem** for a unit eigenvector `a1Star` of `MStar`:
if `M = MStar + H` is symmetric with orthonormal eigenbasis `b` and eigenvalues `σ`, and `0 ≤ gap`
satisfies `gap ≤ |σ1Star - σ j|` for all `j ≠ i₀`, then
`gap * √(1 - ⟪a1Star, b i₀⟫²) ≤ ‖H a1Star‖ ≤ ‖H‖₂`. -/
theorem davis_kahan_sinTheta_residual {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (hdecomp : M = MStar + H)
    {a1Star : EuclideanSpace ℝ (Fin d)} {σ1Star : ℝ}
    (ha1Star : MStar.toEuclideanLin a1Star = σ1Star • a1Star) (hnorm : ‖a1Star‖ = 1)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (hb : ∀ j : Fin d, M.toEuclideanLin (b j) = σ j • b j)
    (i₀ : Fin d) {gap : ℝ} (hgap_nonneg : 0 ≤ gap)
    (hgap : ∀ j : Fin d, j ≠ i₀ → gap ≤ |σ1Star - σ j|) :
    gap * Real.sqrt (1 - ⟪a1Star, b i₀⟫ ^ 2) ≤ ‖H.toEuclideanLin a1Star‖ := by
  have hparseval_H :
      ‖H.toEuclideanLin a1Star‖ ^ 2 = ∑ j : Fin d, ⟪b j, H.toEuclideanLin a1Star⟫ ^ 2 := by
    have h := b.sum_sq_norm_inner_right (H.toEuclideanLin a1Star)
    simp only [Real.norm_eq_abs, sq_abs] at h; exact h.symm
  have hparseval_a :
      1 - ⟪a1Star, b i₀⟫ ^ 2 = ∑ j ∈ Finset.univ.erase i₀, ⟪a1Star, b j⟫ ^ 2 := by
    have h := b.sum_sq_norm_inner_right a1Star
    have hcomm : ∀ j : Fin d, ⟪b j, a1Star⟫ = ⟪a1Star, b j⟫ := fun j ↦ real_inner_comm _ _
    simp only [Real.norm_eq_abs, sq_abs, hnorm, one_pow, hcomm] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h; linarith
  have hsq_nonneg : 0 ≤ 1 - ⟪a1Star, b i₀⟫ ^ 2 := by
    rw [hparseval_a]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (mul_nonneg hgap_nonneg (Real.sqrt_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt hsq_nonneg, hparseval_a, hparseval_H, Finset.mul_sum]
  calc ∑ j ∈ Finset.univ.erase i₀, gap ^ 2 * ⟪a1Star, b j⟫ ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i₀, ⟪b j, H.toEuclideanLin a1Star⟫ ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hrel := mul_inner_eigenvector_eq_inner_perturbation hM hdecomp (hb j) ha1Star
        have hsq : ⟪b j, H.toEuclideanLin a1Star⟫ ^ 2 =
            |σ1Star - σ j| ^ 2 * ⟪a1Star, b j⟫ ^ 2 := by
          rw [← hrel, sq_abs, real_inner_comm (b j)]; ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgap_nonneg (hgap j hjne) 2)
          (sq_nonneg _)
    _ ≤ ∑ j : Fin d, ⟪b j, H.toEuclideanLin a1Star⟫ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

/-- **Davis-Kahan `sin Θ` Theorem** for top/unit eigenvectors: under the hypotheses of
`davis_kahan_sinTheta_residual` with `0 < gap`,
`√(1 - ⟪a1Star, b i₀⟫²) ≤ spectralNorm H / gap`. -/
theorem davis_kahan_sinTheta_top {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (hdecomp : M = MStar + H)
    {a1Star : EuclideanSpace ℝ (Fin d)} {σ1Star : ℝ}
    (ha1Star : MStar.toEuclideanLin a1Star = σ1Star • a1Star) (hnorm : ‖a1Star‖ = 1)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (hb : ∀ j : Fin d, M.toEuclideanLin (b j) = σ j • b j)
    (i₀ : Fin d) {gap : ℝ} (hgap_pos : 0 < gap)
    (hgap : ∀ j : Fin d, j ≠ i₀ → gap ≤ |σ1Star - σ j|) :
    Real.sqrt (1 - ⟪a1Star, b i₀⟫ ^ 2) ≤ spectralNorm H / gap := by
  rw [le_div_iff₀ hgap_pos, mul_comm]
  refine (davis_kahan_sinTheta_residual hM hdecomp ha1Star hnorm b σ hb i₀ hgap_pos.le hgap).trans
    ?_
  simpa [hnorm] using norm_toEuclideanLin_le_spectralNorm H a1Star

/-- Squared Euclidean distance between two unit vectors: `‖u - u*‖² = 2 * (1 - ⟪u, u*⟫)`. -/
theorem norm_sub_sq_of_unit {d : ℕ} {u uStar : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (huStar : ‖uStar‖ = 1) :
    ‖u - uStar‖ ^ 2 = 2 * (1 - ⟪u, uStar⟫) := by rw [norm_sub_sq_real, hu, huStar]; ring

/-- For sign-aligned unit vectors (`‖u‖ = 1`, `‖u*‖ = 1`, `0 ≤ ⟪u, u*⟫`),
`‖u - u*‖² = (2 / (1 + ⟪u, u*⟫)) * (1 - ⟪u, u*⟫²)` and `‖u - u*‖² ≤ 2 * (1 - ⟪u, u*⟫²)`. -/
theorem norm_sub_sq_le_two_mul_one_sub_inner_sq {d : ℕ} {u uStar : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (huStar : ‖uStar‖ = 1) (halign : 0 ≤ ⟪u, uStar⟫) :
    ‖u - uStar‖ ^ 2 = (2 / (1 + ⟪u, uStar⟫)) * (1 - ⟪u, uStar⟫ ^ 2) ∧
      ‖u - uStar‖ ^ 2 ≤ 2 * (1 - ⟪u, uStar⟫ ^ 2) := by
  have hpos : 0 < 1 + ⟪u, uStar⟫ := by linarith
  have hcs : ⟪u, uStar⟫ ≤ 1 := by
    have h := abs_real_inner_le_norm u uStar
    rw [hu, huStar, mul_one] at h; exact (le_abs_self _).trans h
  rw [norm_sub_sq_of_unit hu huStar]
  refine ⟨?_, by nlinarith⟩
  field_simp [hpos.ne']; ring

/-- For sign-aligned unit vectors (`‖u‖ = 1`, `‖u*‖ = 1`, `0 ≤ ⟪u, u*⟫`),
`‖u - u*‖ ≤ √2 * √(1 - ⟪u, u*⟫²)`. -/
theorem norm_sub_le_sqrt_two_mul_sinTheta {d : ℕ} {u uStar : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (huStar : ‖uStar‖ = 1) (halign : 0 ≤ ⟪u, uStar⟫) :
    ‖u - uStar‖ ≤ Real.sqrt 2 * Real.sqrt (1 - ⟪u, uStar⟫ ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (norm_nonneg (u - uStar))]
  exact Real.sqrt_le_sqrt (norm_sub_sq_le_two_mul_one_sub_inner_sq hu huStar halign).2

/-! ### Sign-Aligned Top Eigenvectors, Error Decomposition, and Sequence Recurrences -/

/-- The sign-aligned eigenvector `u_k` chosen from `{±v}` so that `⟪u_k, u_k*⟫ ≥ 0`, minimizing
`‖s • v - u_k*‖` over `s ∈ {1, -1}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alignedUnitVec {d : ℕ} (v uStar : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ ⟪v, uStar⟫ then v else -v

/-- Unfolding lemma for `alignedUnitVec`. -/
theorem alignedUnitVec_def {d : ℕ} (v uStar : EuclideanSpace ℝ (Fin d)) :
    alignedUnitVec v uStar = if 0 ≤ ⟪v, uStar⟫ then v else -v := by rfl

/-- Sign alignment preserves the norm: `‖alignedUnitVec v uStar‖ = ‖v‖`. -/
@[simp]
theorem norm_alignedUnitVec {d : ℕ} (v uStar : EuclideanSpace ℝ (Fin d)) :
    ‖alignedUnitVec v uStar‖ = ‖v‖ := by unfold alignedUnitVec; split_ifs <;> simp

/-- The inner product of `alignedUnitVec v uStar` with `uStar` equals `|⟪v, uStar⟫|`. -/
@[simp]
theorem inner_alignedUnitVec_eq_abs {d : ℕ} (v uStar : EuclideanSpace ℝ (Fin d)) :
    ⟪alignedUnitVec v uStar, uStar⟫ = |⟪v, uStar⟫| := by
  unfold alignedUnitVec
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [inner_neg_left, abs_of_neg (lt_of_not_ge h)]

/-- The sign-aligned vector always has nonnegative inner product with `uStar`. -/
theorem inner_alignedUnitVec_nonneg {d : ℕ} (v uStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪alignedUnitVec v uStar, uStar⟫ := by rw [inner_alignedUnitVec_eq_abs]; exact abs_nonneg _

/-- If `v` is an eigenvector of `M` with eigenvalue `lam`, then `alignedUnitVec v uStar` is also
an eigenvector of `M` with eigenvalue `lam`. -/
theorem toEuclideanLin_alignedUnitVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hv : M.toEuclideanLin v = lam • v)
    (uStar : EuclideanSpace ℝ (Fin d)) :
    M.toEuclideanLin (alignedUnitVec v uStar) = lam • alignedUnitVec v uStar := by
  unfold alignedUnitVec; split_ifs; exacts [hv, by rw [map_neg, hv, smul_neg]]

/-- `alignedUnitVec v uStar` minimizes the distance `‖s • v - uStar‖` over signs `s ∈ {1, -1}`. -/
theorem norm_alignedUnitVec_sub_le {d : ℕ} (v uStar : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ‖alignedUnitVec v uStar - uStar‖ ≤ ‖s • v - uStar‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hnorm_s : ‖s • v‖ = ‖v‖ := by rcases hs with rfl | rfl <;> simp
  have hinner_s : ⟪s • v, uStar⟫ ≤ |⟪v, uStar⟫| := by
    rcases hs with rfl | rfl
    · simpa using le_abs_self ⟪v, uStar⟫
    · simpa using neg_le_abs ⟪v, uStar⟫
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_alignedUnitVec, hnorm_s,
    inner_alignedUnitVec_eq_abs]
  linarith

/-- The numerical error vector `δ_k = v_k - u_k` of an inexact PCA subroutine returning `v` as an
approximation to the true top eigenvector `u` of the current deflated matrix. -/
@[expose, nolint defsWithUnderscore]
def pcaErrorVec {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v - u

/-- Unfolding lemma for `pcaErrorVec`. -/
@[simp]
theorem pcaErrorVec_def {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    pcaErrorVec v u = v - u := by rfl

/-- Error decomposition triangle inequality:
`‖v_k - u_k*‖ ≤ ‖u_k - u_k*‖ + ‖δ_k‖` where `δ_k = v_k - u_k`. -/
theorem norm_sub_le_norm_sub_add_norm_pcaErrorVec {d : ℕ}
    (v u uStar : EuclideanSpace ℝ (Fin d)) :
    ‖v - uStar‖ ≤ ‖u - uStar‖ + ‖pcaErrorVec v u‖ := by
  rw [pcaErrorVec_def, add_comm]; exact norm_sub_le_norm_sub_add_norm_sub v u uStar

/-- Exact cumulative-sum formula for a sequence satisfying
`Q 0 = a 0` and `Q k = a k + b k * ∑_{k' < k} Q k'` for all `k ≥ 1`:
`∑_{k' ≤ k} Q k' = ∑_{k' ≤ k} a k' * ∏_{ℓ = k' + 1}^k (1 + b ℓ)`. -/
theorem sum_acc_seq_growth_exact_sum {Q a b : ℕ → ℝ} (h0 : Q 0 = a 0)
    (hrec : ∀ k : ℕ, 1 ≤ k → Q k = a k + b k * ∑ k' ∈ Finset.range k, Q k') (k : ℕ) :
    ∑ k' ∈ Finset.range (k + 1), Q k' =
      ∑ k' ∈ Finset.range (k + 1), a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) (k + 1), (1 + b ℓ) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, hrec (k + 1) (by omega)]
    calc (∑ x ∈ Finset.range (k + 1), Q x) +
          (a (k + 1) + b (k + 1) * ∑ k' ∈ Finset.range (k + 1), Q k')
        = (∑ x ∈ Finset.range (k + 1), Q x) * (1 + b (k + 1)) + a (k + 1) := by ring
      _ = (∑ k' ∈ Finset.range (k + 1),
            a k' * (∏ ℓ ∈ Finset.Ico (k' + 1) (k + 1), (1 + b ℓ)) * (1 + b (k + 1))) +
          a (k + 1) := by rw [ih, Finset.sum_mul]
      _ = (∑ k' ∈ Finset.range (k + 1),
            a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) (k + 2), (1 + b ℓ)) +
          a (k + 1) * ∏ ℓ ∈ Finset.Ico (k + 2) (k + 2), (1 + b ℓ) := by
          congr 1
          · refine Finset.sum_congr rfl fun k' hk' ↦ ?_
            have hk'le : k' + 1 ≤ k + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk')
            rw [mul_assoc, ← Finset.prod_Ico_succ_top hk'le]
          · simp
      _ = ∑ k' ∈ Finset.range (k + 2),
            a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) (k + 2), (1 + b ℓ) :=
          (Finset.sum_range_succ _ (k + 1)).symm

/-- Exact closed-form solution for a sequence satisfying
`Q 0 = a 0` and `Q k = a k + b k * ∑_{k' < k} Q k'` for all `k ≥ 1`:
`Q k = a k + b k * ∑_{k' < k} a k' * ∏_{ℓ = k' + 1}^{k - 1} (1 + b ℓ)`. -/
theorem sum_acc_seq_growth_exact {Q a b : ℕ → ℝ} (h0 : Q 0 = a 0)
    (hrec : ∀ k : ℕ, 1 ≤ k → Q k = a k + b k * ∑ k' ∈ Finset.range k, Q k') (k : ℕ) :
    Q k = a k + b k * ∑ k' ∈ Finset.range k, a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) k, (1 + b ℓ) := by
  rcases k with _ | k
  · simp [h0]
  · rw [hrec (k + 1) (by omega), sum_acc_seq_growth_exact_sum h0 hrec k]

/-- Upper-bound cumulative-sum version of `sum_acc_seq_growth_exact_sum`: if `0 ≤ b k` for all `k`,
`Q 0 ≤ a 0`, and `Q k ≤ a k + b k * ∑_{k' < k} Q k'` for all `k ≥ 1`, then
`∑_{k' < k} Q k' ≤ ∑_{k' < k} a k' * ∏_{ℓ = k' + 1}^{k - 1} (1 + b ℓ)`. -/
theorem sum_acc_seq_growth_le_sum {Q a b : ℕ → ℝ} (hb : ∀ k : ℕ, 0 ≤ b k) (h0 : Q 0 ≤ a 0)
    (hrec : ∀ k : ℕ, 1 ≤ k → Q k ≤ a k + b k * ∑ k' ∈ Finset.range k, Q k') (k : ℕ) :
    ∑ k' ∈ Finset.range k, Q k' ≤
      ∑ k' ∈ Finset.range k, a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) k, (1 + b ℓ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simpa using h0
    · rw [Finset.sum_range_succ]
      have hQ : Q (k + 1) ≤ a (k + 1) + b (k + 1) * ∑ k' ∈ Finset.range (k + 1), Q k' :=
        hrec (k + 1) (by omega)
      have hpos : 0 ≤ 1 + b (k + 1) := by linarith [hb (k + 1)]
      have hbound : (∑ x ∈ Finset.range (k + 1), Q x) + Q (k + 1) ≤
          (∑ k' ∈ Finset.range (k + 1),
            a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) (k + 1), (1 + b ℓ)) * (1 + b (k + 1)) +
          a (k + 1) := by linarith [mul_le_mul_of_nonneg_right ih hpos]
      refine hbound.trans_eq ?_
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        have hk'le : k' + 1 ≤ k + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk')
        rw [mul_assoc, ← Finset.prod_Ico_succ_top hk'le]
      · simp

/-- Upper-bound inequality version of `sum_acc_seq_growth_exact`: if `0 ≤ b k` for all `k`,
`Q 0 ≤ a 0`, and `Q k ≤ a k + b k * ∑_{k' < k} Q k'` for all `k ≥ 1`, then
`Q k ≤ a k + b k * ∑_{k' < k} a k' * ∏_{ℓ = k' + 1}^{k - 1} (1 + b ℓ)` for all `k : ℕ`. -/
theorem sum_acc_seq_growth_le {Q a b : ℕ → ℝ} (hb : ∀ k : ℕ, 0 ≤ b k) (h0 : Q 0 ≤ a 0)
    (hrec : ∀ k : ℕ, 1 ≤ k → Q k ≤ a k + b k * ∑ k' ∈ Finset.range k, Q k') (k : ℕ) :
    Q k ≤ a k + b k * ∑ k' ∈ Finset.range k, a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) k, (1 + b ℓ) := by
  rcases k with _ | k
  · simpa using h0
  · have hQ := hrec (k + 1) (by omega)
    have hsum := mul_le_mul_of_nonneg_left (sum_acc_seq_growth_le_sum hb h0 hrec (k + 1))
      (hb (k + 1))
    linarith

/-- Helper: push a factor `a k` into the partial product sum
`∑_{k' < k} b k' * ∏_{j = k'+1}^{k-1} a j`. -/
private theorem mul_sum_prod_Ico_eq {a b : ℕ → ℝ} (k : ℕ) :
    a k * (∑ k' ∈ Finset.range k, b k' * ∏ j ∈ Finset.Ico (k' + 1) k, a j) =
      ∑ k' ∈ Finset.range k, b k' * ∏ j ∈ Finset.Ico (k' + 1) (k + 1), a j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hk'le : k' + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hk')
  rw [Finset.prod_Ico_succ_top hk'le]; ring

/-- Exact solution of the first-order linear sequence recurrence `Q (k + 1) = a k * Q k + b k`:
`Q k = Q 0 * (∏_{j < k} a j) + ∑_{k' < k} b k' * ∏_{j = k' + 1}^{k - 1} a j`. -/
theorem prod_sum_seq_eq {Q a b : ℕ → ℝ} (hrec : ∀ k : ℕ, Q (k + 1) = a k * Q k + b k) (k : ℕ) :
    Q k = Q 0 * (∏ j ∈ Finset.range k, a j) +
      ∑ k' ∈ Finset.range k, b k' * ∏ j ∈ Finset.Ico (k' + 1) k, a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k, ih, mul_add, mul_sum_prod_Ico_eq, Finset.prod_range_succ, Finset.sum_range_succ]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]; ring

/-- Exact solution of `Q (k + 1) = a k * Q k + b k` with initial condition `Q 0 = 0`:
`Q k = ∑_{k' < k} b k' * ∏_{j = k' + 1}^{k - 1} a j`. -/
theorem prod_sum_seq_eq_of_zero {Q a b : ℕ → ℝ} (h0 : Q 0 = 0)
    (hrec : ∀ k : ℕ, Q (k + 1) = a k * Q k + b k) (k : ℕ) :
    Q k = ∑ k' ∈ Finset.range k, b k' * ∏ j ∈ Finset.Ico (k' + 1) k, a j := by
  rw [prod_sum_seq_eq hrec k, h0, zero_mul, zero_add]

/-- Inequality form of `prod_sum_seq_eq`: if `0 ≤ a k` and `Q (k + 1) ≤ a k * Q k + b k` for all
`k : ℕ`, then `Q k ≤ Q 0 * (∏_{j < k} a j) + ∑_{k' < k} b k' * ∏_{j = k' + 1}^{k - 1} a j`. -/
theorem prod_sum_seq_le {Q a b : ℕ → ℝ} (ha : ∀ k : ℕ, 0 ≤ a k)
    (hrec : ∀ k : ℕ, Q (k + 1) ≤ a k * Q k + b k) (k : ℕ) :
    Q k ≤ Q 0 * (∏ j ∈ Finset.range k, a j) +
      ∑ k' ∈ Finset.range k, b k' * ∏ j ∈ Finset.Ico (k' + 1) k, a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Q (k + 1) ≤ a k * (Q 0 * (∏ j ∈ Finset.range k, a j) +
        ∑ k' ∈ Finset.range k, b k' * ∏ j ∈ Finset.Ico (k' + 1) k, a j) + b k := by
      linarith [hrec k, mul_le_mul_of_nonneg_left ih (ha k)]
    refine h1.trans_eq ?_
    rw [mul_add, mul_sum_prod_Ico_eq, Finset.prod_range_succ, Finset.sum_range_succ]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]; ring

/-- Inequality form of `prod_sum_seq_eq_of_zero`: if `0 ≤ a k`, `Q 0 ≤ 0`, and
`Q (k + 1) ≤ a k * Q k + b k` for all `k : ℕ`, then
`Q k ≤ ∑_{k' < k} b k' * ∏_{j = k' + 1}^{k - 1} a j`. -/
theorem prod_sum_seq_le_of_nonpos {Q a b : ℕ → ℝ} (ha : ∀ k : ℕ, 0 ≤ a k) (h0 : Q 0 ≤ 0)
    (hrec : ∀ k : ℕ, Q (k + 1) ≤ a k * Q k + b k) (k : ℕ) :
    Q k ≤ ∑ k' ∈ Finset.range k, b k' * ∏ j ∈ Finset.Ico (k' + 1) k, a j := by
  refine (prod_sum_seq_le ha hrec k).trans ?_
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range k, a j := Finset.prod_nonneg fun j _ ↦ ha j
  have hterm_nonpos : Q 0 * (∏ j ∈ Finset.range k, a j) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h0 hprod_nonneg
  linarith

/-! ### Spectral Clustering Similarity Graph, Normalized Laplacian, and Mutual Information -/

/-- The Gaussian radial basis function (RBF) edge weight `exp(-1/2 * ‖x - y‖²)` with unit variance
between two sample points `x y : EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rbfWeight {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ‖x - y‖ ^ 2)

/-- The RBF edge weight is strictly positive. -/
theorem rbfWeight_pos {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : 0 < rbfWeight x y :=
  Real.exp_pos _

/-- The RBF edge weight is symmetric. -/
theorem rbfWeight_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    rbfWeight x y = rbfWeight y x := by simp [rbfWeight, norm_sub_rev]

/-- At identical points `x = y`, the RBF edge weight equals `1`. -/
@[simp]
theorem rbfWeight_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : rbfWeight x x = 1 := by
  simp [rbfWeight]

/-- The RBF edge weight is at most `1`. -/
theorem rbfWeight_le_one {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : rbfWeight x y ≤ 1 := by
  rw [rbfWeight, Real.exp_le_one_iff]; linarith [sq_nonneg ‖x - y‖]

/-- The degree-normalized graph Laplacian `L = I - D^{-1/2} A D^{-1/2}` of a graph with adjacency
matrix `A : Matrix (Fin n) (Fin n) ℝ` and vertex degrees `deg : Fin n → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def normalizedLaplacian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (deg : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.diagonal (fun i ↦ (Real.sqrt (deg i))⁻¹) * A *
    Matrix.diagonal (fun i ↦ (Real.sqrt (deg i))⁻¹)

/-- When the adjacency matrix `A` is symmetric (`IsHermitian`), the degree-normalized graph
Laplacian `normalizedLaplacian A deg` is also symmetric (`IsHermitian`). -/
theorem isHermitian_normalizedLaplacian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (deg : Fin n → ℝ) :
    (normalizedLaplacian A deg).IsHermitian := by
  refine isHermitian_one.sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hAT : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  rw [hAT, ← Matrix.mul_assoc]

/-- The empirical mutual information metric
`MI(C, C*) = ∑_{j, j'} P(C_j ∩ C*_{j'}) log (P(C_j ∩ C*_{j'}) / (P(C_j) P(C*_{j'})))`
evaluating a clustering `C : Fin k' → Finset (Fin n)` against a ground-truth clustering
`CStar : Fin k' → Finset (Fin n)` on `n` data points. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clusteringMutualInfo {n k' : ℕ}
    (C CStar : Fin k' → Finset (Fin n)) : ℝ :=
  ∑ j : Fin k', ∑ j' : Fin k',
    let p := ((C j ∩ CStar j').card : ℝ) / (n : ℝ)
    let pj := ((C j).card : ℝ) / (n : ℝ)
    let pj' := ((CStar j').card : ℝ) / (n : ℝ)
    p * Real.log (p / (pj * pj'))

/-- The empirical mutual information metric is symmetric in the two clusterings `C` and `CStar`. -/
theorem clusteringMutualInfo_comm {n k' : ℕ} (C CStar : Fin k' → Finset (Fin n)) :
    clusteringMutualInfo C CStar = clusteringMutualInfo CStar C := by
  unfold clusteringMutualInfo
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Finset.inter_comm, mul_comm (((CStar j').card : ℝ) / (n : ℝ))]

end Papers.arxiv_2310_04283
