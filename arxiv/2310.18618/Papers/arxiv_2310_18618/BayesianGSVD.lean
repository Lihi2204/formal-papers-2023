module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Subspace projection
   regularization for large-scale Bayesian linear inverse problems", arXiv:2310.18618 (v1),
   https://arxiv.org/abs/2310.18618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Bayesian MAP Regularization, Generalized SVD, and Subspace Projection Regularization

This module formalizes the foundational variational and spectral framework of Haibo Li,
*Subspace projection regularization for large-scale Bayesian linear inverse problems*
(`arXiv:2310.18618v1`) under standard Lean axioms:

1. **Weighted inner products, norms, and precision whitening**: coordinate-space weighted inner
   products `weightedInner`, weighted norms `weightedVecNorm`, `W`-orthonormal rectangular matrices
   `IsWeightedOrthonormal`, whitening linear equivalences `whitenEquiv`, Cholesky precision factor
   identities, and leading-column slicing `firstCols`.
2. **Bayesian Gaussian MAP estimation and Tikhonov regularization**: unnormalized Gaussian
   likelihood and prior kernels, exact posterior-to-Tikhonov order reversal, whitened Euclidean and
   priorconditioned `x = N x̄` objective equivalences, positive definiteness of the Bayesian normal
   matrix `Aᵀ M⁻¹ A + λ N⁻¹`, quadratic excess decomposition, and unique global MAP optimality of
   `mapEstimator`.
3. **Generalized singular value decomposition (GSVD), MAP spectral filtering, and TGSVD**:
   block singular matrices `gsvdSigmaA` and `gsvdSigmaL`, both unnormalized (`StandardPairGSVD`)
   and `N⁻¹`-orthonormal (`NormalizedPairGSVD`) GSVD structures with unconditional existence for
   arbitrary matrices of rank `r = A.rank`, generalized pencil eigenpair identities, closed-form
   filtered GSVD expansion of `mapEstimator`, and the truncated GSVD estimator `tgsvdSol`.
4. **Subspace projection regularization (SPR) framework**: two-stage weighted least-squares /
   minimum-`N⁻¹`-norm variational formulation (`sprLeastSquaresSet`, `IsSprSolution`), unconditional
   existence and uniqueness over arbitrary subspaces `S ≤ ℝⁿ`, closed-form Moore–Penrose
   pseudoinverse formula in any `N⁻¹`-orthonormal basis, and exact identification of `tgsvdSol` as
   the unique SPR solution on the dominant right generalized singular subspace.

## Main declarations

* `Papers.«arxiv-2310.18618».weightedInner`, `Papers.«arxiv-2310.18618».weightedVecNorm`,
  `Papers.«arxiv-2310.18618».IsWeightedOrthonormal`, `Papers.«arxiv-2310.18618».whitenEquiv`,
  `Papers.«arxiv-2310.18618».firstCols`: weighted Hilbert geometry and whitening equivalences.
* `Papers.«arxiv-2310.18618».gaussianLikelihoodKernel`,
  `Papers.«arxiv-2310.18618».gaussianPriorKernel`,
  `Papers.«arxiv-2310.18618».bayesianTikhonovObj`,
  `Papers.«arxiv-2310.18618».posDef_normalMatrix`,
  `Papers.«arxiv-2310.18618».mapEstimator`: Gaussian posterior kernels, Bayesian Tikhonov
  objective, normal-matrix positive definiteness, and unique MAP estimator.
* `Papers.«arxiv-2310.18618».gsvdSigmaA`, `Papers.«arxiv-2310.18618».gsvdSigmaL`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD`, `Papers.«arxiv-2310.18618».StandardPairGSVD`,
  `Papers.«arxiv-2310.18618».exists_normalizedPairGSVD`,
  `Papers.«arxiv-2310.18618».exists_standardPairGSVD`: GSVD structures, rescaling, and existence.
* `Papers.«arxiv-2310.18618».sprLeastSquaresSet`, `Papers.«arxiv-2310.18618».IsSprSolution`,
  `Papers.«arxiv-2310.18618».existsUnique_isSprSolution`,
  `Papers.«arxiv-2310.18618».isSprSolution_iff_eq_mulVec_pinv`: SPR variational characterization
  and TGSVD subspace optimality.

## Source correspondence

Corresponds to `manuscript.tex` (lines 196–358):
* Definition `\label{def:inner_prod}` and `\eqref{gen_regu}`: `weightedInner`, `weightedVecNorm`,
  `IsWeightedOrthonormal`, `whitenEquiv`, precision Cholesky factor identities, `firstCols`.
* Section 1 (`\label{inverse1}`, `\label{Bayes1}`, `\label{gen_regu}`, `\label{trans_tikh}`):
  `gaussianLikelihoodKernel`, `gaussianPriorKernel`, `bayesianTikhonovObj`, `mapEstimator`, and
  unique global MAP optimality.
* Section 2 (`\label{sec2}`, `\label{gsvd}`, `\label{gsvd1}`, `\label{gen_eig}`,
  `\label{Tikh_gsvd}`, `\label{2.17}`): `gsvdSigmaA`, `gsvdSigmaL`, `NormalizedPairGSVD`,
  `StandardPairGSVD`, `exists_normalizedPairGSVD`, `exists_standardPairGSVD`, pencil eigenpairs,
  filtered MAP GSVD expansion, and `tgsvdSol`.
* Section 3 opening and Remark `\label{rem_tgsvd}` (`\label{sec3}`, `\label{spr}`):
  `sprLeastSquaresSet`, `IsSprSolution`, `existsUnique_isSprSolution`,
  `isSprSolution_iff_eq_mulVec_pinv`, `NormalizedPairGSVD.isSprSolution_tgsvdSol`,
  `NormalizedPairGSVD.eq_tgsvdSol_of_isSprSolution`,
  `StandardPairGSVD.isSprSolution_tgsvdSol`,
  `StandardPairGSVD.eq_tgsvdSol_of_isSprSolution`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2310_18618

/-! ### 1. Weighted Inner Products, Norms, and Precision Whitening -/

private lemma isSymm_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M.IsSymm := by
  change Mᵀ = M
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.isHermitian

private lemma mulVec_dotProduct_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ)
    (v : Fin m → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Coordinate-space `W`-weighted bilinear pairing `⟨x, y⟩_W = xᵀ W y`. -/
def weightedInner {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ (W *ᵥ y)

/-- Definitional unfolding of `weightedInner`. -/
theorem weightedInner_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    weightedInner W x y = x ⬝ᵥ (W *ᵥ y) := rfl

@[simp, grind =] theorem weightedInner_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) : weightedInner W x y = x ⬝ᵥ (W *ᵥ y) := rfl
theorem weightedInner_zero_left {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    weightedInner W 0 y = 0 := by simp
theorem weightedInner_zero_right {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedInner W x 0 = 0 := by simp
theorem weightedInner_add_left {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ y : Fin n → ℝ) :
    weightedInner W (x₁ + x₂) y = weightedInner W x₁ y + weightedInner W x₂ y := by
  simp [add_dotProduct]
theorem weightedInner_add_right {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x y₁ y₂ : Fin n → ℝ) :
    weightedInner W x (y₁ + y₂) = weightedInner W x y₁ + weightedInner W x y₂ := by
  simp [Matrix.mulVec_add, dotProduct_add]
theorem weightedInner_smul_left {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x y : Fin n → ℝ) : weightedInner W (c • x) y = c * weightedInner W x y := by simp
theorem weightedInner_smul_right {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x y : Fin n → ℝ) : weightedInner W x (c • y) = c * weightedInner W x y := by
  simp [Matrix.mulVec_smul, dotProduct_smul]
theorem weightedInner_neg_left {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    weightedInner W (-x) y = -weightedInner W x y := by simp
theorem weightedInner_neg_right {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    weightedInner W x (-y) = -weightedInner W x y := by simp [Matrix.mulVec_neg]
theorem weightedInner_sub_left {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ y : Fin n → ℝ) :
    weightedInner W (x₁ - x₂) y = weightedInner W x₁ y - weightedInner W x₂ y := by
  simp [sub_dotProduct]
theorem weightedInner_sub_right {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x y₁ y₂ : Fin n → ℝ) :
    weightedInner W x (y₁ - y₂) = weightedInner W x y₁ - weightedInner W x y₂ := by
  simp [Matrix.mulVec_sub, dotProduct_sub]
theorem weightedInner_one {n : ℕ} (x y : Fin n → ℝ) :
    weightedInner (1 : Matrix (Fin n) (Fin n) ℝ) x y = x ⬝ᵥ y := by simp
/-- Symmetry of `weightedInner W` when `W` is symmetric. -/
theorem weightedInner_comm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (x y : Fin n → ℝ) : weightedInner W x y = weightedInner W y x := by
  rw [weightedInner_def, weightedInner_def, dotProduct_comm, mulVec_dotProduct_eq, hW.eq]
/-- Quadratic difference expansion of `weightedInner W (x - y) (x - y)` for symmetric `W`. -/
theorem weightedInner_sub_self_of_isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (x y : Fin n → ℝ) :
    weightedInner W (x - y) (x - y) =
      weightedInner W x x - 2 * weightedInner W x y + weightedInner W y y := by
  rw [weightedInner_sub_left, weightedInner_sub_right, weightedInner_sub_right,
    weightedInner_comm hW y x]; ring
/-- Nonnegativity of `weightedInner W x x` when `W` is positive semidefinite. -/
theorem weightedInner_self_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    (x : Fin n → ℝ) : 0 ≤ weightedInner W x x := by
  simpa only [weightedInner_def, star_trivial] using hW.dotProduct_mulVec_nonneg x
/-- Strict positivity of `weightedInner W x x` for `W.PosDef` and `x ≠ 0`. -/
theorem weightedInner_self_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weightedInner W x x := by
  simpa only [weightedInner_def, star_trivial] using hW.dotProduct_mulVec_pos hx
/-- Under `Lᵀ * L`, `weightedInner` coincides with the Euclidean inner product of `L *ᵥ ·`. -/
theorem weightedInner_transpose_mul_self {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    weightedInner (Lᵀ * L) x y = ⟪WithLp.toLp 2 (L *ᵥ x), WithLp.toLp 2 (L *ᵥ y)⟫_ℝ := by
  rw [weightedInner_def, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct_eq]
  simp [PiLp.inner_apply, dotProduct, mul_comm]
/-- Coordinate-space `W`-weighted vector norm `‖x‖_W = √(xᵀ W x)`. -/
noncomputable def weightedVecNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (weightedInner W x x)
/-- Definitional unfolding of `weightedVecNorm`. -/
theorem weightedVecNorm_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedVecNorm W x = Real.sqrt (weightedInner W x x) := rfl
/-- Nonnegativity of `weightedVecNorm`. -/
theorem weightedVecNorm_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ weightedVecNorm W x := Real.sqrt_nonneg _
@[simp, grind =] theorem weightedVecNorm_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    weightedVecNorm W 0 = 0 := by simp [weightedVecNorm_def]
@[simp, grind =] theorem weightedVecNorm_neg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : weightedVecNorm W (-x) = weightedVecNorm W x := by
  rw [weightedVecNorm_def, weightedInner_neg_left, weightedInner_neg_right, neg_neg,
    weightedVecNorm_def]
@[simp, grind =] theorem weightedVecNorm_smul {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : Fin n → ℝ) : weightedVecNorm W (c • x) = |c| * weightedVecNorm W x := by
  rw [weightedVecNorm_def, weightedInner_smul_left, weightedInner_smul_right,
    show c * (c * weightedInner W x x) = c ^ 2 * weightedInner W x x by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, weightedVecNorm_def]
/-- Squared weighted norm identity `‖x‖_W² = ⟨x, x⟩_W` when `W` is positive semidefinite. -/
theorem weightedVecNorm_sq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    (x : Fin n → ℝ) : weightedVecNorm W x ^ 2 = weightedInner W x x :=
  Real.sq_sqrt (weightedInner_self_nonneg hW x)

/-- Definiteness of `weightedVecNorm` when `W` is positive definite. -/
theorem weightedVecNorm_eq_zero_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {x : Fin n → ℝ} : weightedVecNorm W x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ weightedVecNorm_zero W⟩
  by_contra hne
  have hpos := weightedInner_self_pos hW hne
  have hsq := weightedVecNorm_sq hW.posSemidef x
  rw [hx, zero_pow two_ne_zero] at hsq; exact (hsq ▸ hpos).false

/-- Strict positivity of `weightedVecNorm W x` when `W.PosDef` and `x ≠ 0`. -/
theorem weightedVecNorm_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weightedVecNorm W x :=
  Real.sqrt_pos.mpr (weightedInner_self_pos hW hx)

/-- Under `Lᵀ * L`, `weightedVecNorm` equals the Euclidean `2`-norm of `L *ᵥ x`. -/
theorem weightedVecNorm_transpose_mul_self {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : weightedVecNorm (Lᵀ * L) x = ‖WithLp.toLp 2 (L *ᵥ x)‖ := by
  rw [weightedVecNorm_def, weightedInner_transpose_mul_self, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

@[simp, grind =] theorem weightedVecNorm_one {n : ℕ} (x : Fin n → ℝ) :
    weightedVecNorm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖WithLp.toLp 2 x‖ := by
  simpa using weightedVecNorm_transpose_mul_self (1 : Matrix (Fin n) (Fin n) ℝ) x

/-- Weighted Cauchy–Schwarz inequality for a positive-semidefinite weight matrix `W`. -/
theorem abs_weightedInner_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    (x y : Fin n → ℝ) : |weightedInner W x y| ≤ weightedVecNorm W x * weightedVecNorm W y := by
  obtain ⟨L, -, -, rfl⟩ := hW.exists_isLowerTriangular_transpose_mul_self
  rw [weightedInner_transpose_mul_self, weightedVecNorm_transpose_mul_self,
    weightedVecNorm_transpose_mul_self]
  exact abs_real_inner_le_norm _ _

/-- Triangle inequality for `weightedVecNorm` under a positive-semidefinite weight matrix `W`. -/
theorem weightedVecNorm_add_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    (x y : Fin n → ℝ) : weightedVecNorm W (x + y) ≤ weightedVecNorm W x + weightedVecNorm W y := by
  obtain ⟨L, -, -, rfl⟩ := hW.exists_isLowerTriangular_transpose_mul_self
  simp only [weightedVecNorm_transpose_mul_self, Matrix.mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Predicate asserting `Vᵀ * W * V = 1` (`W`-orthonormality of columns of `V`). -/
def IsWeightedOrthonormal {n k : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) : Prop := Vᵀ * W * V = 1

/-- Definitional unfolding of `IsWeightedOrthonormal`. -/
theorem isWeightedOrthonormal_def {n k : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) : IsWeightedOrthonormal W V ↔ Vᵀ * W * V = 1 := Iff.rfl

@[simp, grind =] theorem isWeightedOrthonormal_iff {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} : IsWeightedOrthonormal W V ↔ Vᵀ * W * V = 1 := Iff.rfl

/-- Columnwise `W`-inner product characterization of `IsWeightedOrthonormal`. -/
theorem isWeightedOrthonormal_iff_weightedInner_col {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} :
    IsWeightedOrthonormal W V ↔
      ∀ i j : Fin k, weightedInner W (V.col i) (V.col j) = if i = j then 1 else 0 := by
  rw [isWeightedOrthonormal_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.mul_assoc, Matrix.one_apply]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Pairwise `W`-orthonormality of columns of a `W`-orthonormal matrix `V`. -/
theorem IsWeightedOrthonormal.weightedInner_col {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : IsWeightedOrthonormal W V) (i j : Fin k) :
    weightedInner W (V.col i) (V.col j) = if i = j then 1 else 0 :=
  isWeightedOrthonormal_iff_weightedInner_col.mp hV i j

/-- Isometric preservation of inner products under `IsWeightedOrthonormal W V`. -/
theorem IsWeightedOrthonormal.weightedInner_mulVec {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : IsWeightedOrthonormal W V) (x y : Fin k → ℝ) :
    weightedInner W (V *ᵥ x) (V *ᵥ y) = ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ := by
  have h1 : (V *ᵥ x) ⬝ᵥ (W *ᵥ (V *ᵥ y)) = x ⬝ᵥ ((Vᵀ * W * V) *ᵥ y) := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [weightedInner_def, h1, isWeightedOrthonormal_iff.mp hV, Matrix.one_mulVec]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Isometric norm preservation `weightedVecNorm W (V *ᵥ y) = ‖WithLp.toLp 2 y‖`. -/
theorem IsWeightedOrthonormal.weightedVecNorm_mulVec {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : IsWeightedOrthonormal W V) (y : Fin k → ℝ) :
    weightedVecNorm W (V *ᵥ y) = ‖WithLp.toLp 2 y‖ := by
  rw [weightedVecNorm_def, hV.weightedInner_mulVec, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Injectivity of `V.mulVec` for any `W`-orthonormal matrix `V`. -/
theorem IsWeightedOrthonormal.mulVec_injective {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : IsWeightedOrthonormal W V) :
    Function.Injective V.mulVec := by
  intro x y hxy
  have hmul : (Vᵀ * W * V) *ᵥ x = (Vᵀ * W * V) *ᵥ y := by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hxy]
  simpa only [isWeightedOrthonormal_iff.mp hV, Matrix.one_mulVec] using hmul

/-- Linear independence of the columns of a `W`-orthonormal matrix `V`. -/
theorem IsWeightedOrthonormal.linearIndependent_col {n k : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : IsWeightedOrthonormal W V) :
    LinearIndependent ℝ V.col := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : V *ᵥ c = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  exact fun j ↦ congrFun (hV.mulVec_injective (hmul.trans (Matrix.mulVec_zero V).symm)) j

/-- Whitening linear equivalence `(Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` via `L *ᵥ ·`. -/
noncomputable def whitenEquiv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L) :
    (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (L *ᵥ x)
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' c x := by simp [Matrix.mulVec_smul]
  invFun y := L⁻¹ *ᵥ y.ofLp
  left_inv x := by
    simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det L).mp hL)]
  right_inv y := by
    ext i; simp [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL)]

@[simp] theorem whitenEquiv_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L)
    (x : Fin n → ℝ) : whitenEquiv L hL x = WithLp.toLp 2 (L *ᵥ x) := rfl
@[simp] theorem whitenEquiv_symm_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L)
    (y : EuclideanSpace ℝ (Fin n)) : (whitenEquiv L hL).symm y = L⁻¹ *ᵥ y.ofLp := rfl

/-- Inner-product preservation for `whitenEquiv`. -/
theorem inner_whitenEquiv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L)
    (x y : Fin n → ℝ) :
    ⟪whitenEquiv L hL x, whitenEquiv L hL y⟫_ℝ = weightedInner (Lᵀ * L) x y :=
  (weightedInner_transpose_mul_self L x y).symm

/-- Norm preservation for `whitenEquiv`. -/
theorem norm_whitenEquiv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : IsUnit L)
    (x : Fin n → ℝ) : ‖whitenEquiv L hL x‖ = weightedVecNorm (Lᵀ * L) x :=
  (weightedVecNorm_transpose_mul_self L x).symm

/-- Existence of an invertible lower-triangular precision Cholesky factor `M⁻¹ = L_Mᵀ * L_M`. -/
theorem exists_cholesky_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    ∃ L_M : Matrix (Fin m) (Fin m) ℝ, L_M.IsLowerTriangular ∧ IsUnit L_M ∧ M⁻¹ = L_Mᵀ * L_M :=
  ⟨hM.inv.posSemidef.choleskyLower, hM.inv.posSemidef.isLowerTriangular_choleskyLower,
    Matrix.isUnit_choleskyLower_of_posDef hM.inv,
    hM.inv.posSemidef.eq_transpose_choleskyLower_mul_self⟩

/-- Any square precision factor `L_M` satisfying `M⁻¹ = L_Mᵀ * L_M` for `M.PosDef` is invertible. -/
theorem isUnit_of_inv_eq_transpose_mul_self {m : ℕ} {M L_M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) : IsUnit L_M :=
  (Matrix.isUnit_iff_posDef_of_transpose_mul_self hLM.symm).mpr hM.inv

/-- Whitening covariance identity `L_M * M * L_Mᵀ = 1` for `M⁻¹ = L_Mᵀ * L_M` with `M.PosDef`. -/
theorem mul_self_mul_transpose_of_inv_eq_transpose_mul_self {m : ℕ}
    {M L_M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) :
    L_M * M * L_Mᵀ = 1 := by
  have hL_det : IsUnit L_M.det :=
    (Matrix.isUnit_iff_isUnit_det L_M).mp (isUnit_of_inv_eq_transpose_mul_self hM hLM)
  have hLt_det : IsUnit L_Mᵀ.det := by simpa [Matrix.det_transpose] using hL_det
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hM_eq : M = L_M⁻¹ * (L_Mᵀ)⁻¹ := by
    rw [← Matrix.nonsing_inv_nonsing_inv M hM_det, hLM, Matrix.mul_inv_rev]
  calc L_M * M * L_Mᵀ
      = (L_M * L_M⁻¹) * ((L_Mᵀ)⁻¹ * L_Mᵀ) := by rw [hM_eq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv L_M hL_det, Matrix.nonsing_inv_mul L_Mᵀ hLt_det,
                  Matrix.mul_one]

/-- Inverse-transpose precision identity `(L_Mᵀ)⁻¹ * M⁻¹ = L_M` for `M⁻¹ = L_Mᵀ * L_M`. -/
theorem inv_transpose_mul_inv_of_inv_eq_transpose_mul_self {m : ℕ}
    {M L_M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) :
    (L_Mᵀ)⁻¹ * M⁻¹ = L_M := by
  have hLt_det : IsUnit L_Mᵀ.det := by
    simpa [Matrix.det_transpose] using
      (Matrix.isUnit_iff_isUnit_det L_M).mp (isUnit_of_inv_eq_transpose_mul_self hM hLM)
  rw [hLM, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L_Mᵀ hLt_det, Matrix.one_mul]

/-- Leading `k` columns `X.submatrix id (Fin.castLE hk)` of a `p × q` matrix `X` for `k ≤ q`. -/
def firstCols {p q k : ℕ} (hk : k ≤ q) (X : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin k) ℝ := X.submatrix id (Fin.castLE hk)

/-- Definitional unfolding of `firstCols`. -/
theorem firstCols_def {p q k : ℕ} (hk : k ≤ q) (X : Matrix (Fin p) (Fin q) ℝ) :
    firstCols hk X = X.submatrix id (Fin.castLE hk) := rfl
@[simp, grind =] theorem firstCols_apply {p q k : ℕ} (hk : k ≤ q) (X : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) (j : Fin k) : firstCols hk X i j = X i (Fin.castLE hk j) := rfl
@[simp, grind =] theorem col_firstCols {p q k : ℕ} (hk : k ≤ q) (X : Matrix (Fin p) (Fin q) ℝ)
    (j : Fin k) : (firstCols hk X).col j = X.col (Fin.castLE hk j) := rfl

/-! ### 2. Bayesian Gaussian MAP Estimation and Tikhonov Equivalence -/

/-- Unnormalized Gaussian likelihood kernel `exp(-(1/2) ‖A x - b‖_{M⁻¹}²)`. -/
noncomputable def gaussianLikelihoodKernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(1 / 2) * weightedVecNorm M⁻¹ (A *ᵥ x - b) ^ 2)
/-- Definitional unfolding of `gaussianLikelihoodKernel`. -/
theorem gaussianLikelihoodKernel_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    gaussianLikelihoodKernel A b M x =
      Real.exp (-(1 / 2) * weightedVecNorm M⁻¹ (A *ᵥ x - b) ^ 2) := rfl

/-- Unnormalized zero-mean Gaussian prior kernel `exp(-(λ/2) ‖x‖_{N⁻¹}²)`. -/
noncomputable def gaussianPriorKernel {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : ℝ := Real.exp (-(lam / 2) * weightedVecNorm N⁻¹ x ^ 2)
/-- Definitional unfolding of `gaussianPriorKernel`. -/
theorem gaussianPriorKernel_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : Fin n → ℝ) :
    gaussianPriorKernel N lam x = Real.exp (-(lam / 2) * weightedVecNorm N⁻¹ x ^ 2) := rfl

/-- Bayesian Tikhonov regularization objective `‖A x - b‖_{M⁻¹}² + λ ‖x‖_{N⁻¹}²`. -/
noncomputable def bayesianTikhonovObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  weightedVecNorm M⁻¹ (A *ᵥ x - b) ^ 2 + lam * weightedVecNorm N⁻¹ x ^ 2
/-- Definitional unfolding of `bayesianTikhonovObj`. -/
theorem bayesianTikhonovObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : Fin n → ℝ) :
    bayesianTikhonovObj A b M N lam x =
      weightedVecNorm M⁻¹ (A *ᵥ x - b) ^ 2 + lam * weightedVecNorm N⁻¹ x ^ 2 := rfl

/-- Bayes posterior kernel factorization into `exp(-(1/2) * bayesianTikhonovObj ...)`. -/
theorem gaussianPriorKernel_mul_gaussianLikelihoodKernel {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    gaussianPriorKernel N lam x * gaussianLikelihoodKernel A b M x =
      Real.exp (-(1 / 2) * bayesianTikhonovObj A b M N lam x) := by
  rw [gaussianPriorKernel_def, gaussianLikelihoodKernel_def, ← Real.exp_add,
    bayesianTikhonovObj_def]; congr 1; ring

/-- Order-reversing equivalence between posterior density maximization and `bayesianTikhonovObj`. -/
theorem posteriorKernel_le_iff_bayesianTikhonovObj_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x y : Fin n → ℝ) :
    gaussianPriorKernel N lam y * gaussianLikelihoodKernel A b M y ≤
        gaussianPriorKernel N lam x * gaussianLikelihoodKernel A b M x ↔
      bayesianTikhonovObj A b M N lam x ≤ bayesianTikhonovObj A b M N lam y := by
  rw [gaussianPriorKernel_mul_gaussianLikelihoodKernel,
    gaussianPriorKernel_mul_gaussianLikelihoodKernel, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Strict order-reversing equivalence between posterior density and `bayesianTikhonovObj`. -/
theorem posteriorKernel_lt_iff_bayesianTikhonovObj_lt {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x y : Fin n → ℝ) :
    gaussianPriorKernel N lam y * gaussianLikelihoodKernel A b M y <
        gaussianPriorKernel N lam x * gaussianLikelihoodKernel A b M x ↔
      bayesianTikhonovObj A b M N lam x < bayesianTikhonovObj A b M N lam y := by
  rw [gaussianPriorKernel_mul_gaussianLikelihoodKernel,
    gaussianPriorKernel_mul_gaussianLikelihoodKernel, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- Standard Euclidean `2`-norm form of `bayesianTikhonovObj` under `M⁻¹ = L_Mᵀ L_M`,
`N⁻¹ = L_Nᵀ L_N`. -/
theorem bayesianTikhonovObj_eq_whitened {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M L_M : Matrix (Fin m) (Fin m) ℝ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N) (lam : ℝ) (x : Fin n → ℝ) :
    bayesianTikhonovObj A b M N lam x =
      ‖WithLp.toLp 2 (L_M *ᵥ (A *ᵥ x - b))‖ ^ 2 + lam * ‖WithLp.toLp 2 (L_N *ᵥ x)‖ ^ 2 := by
  rw [bayesianTikhonovObj_def, hLM, hLN, weightedVecNorm_transpose_mul_self,
    weightedVecNorm_transpose_mul_self]

/-- Priorconditioned substitution `x = N *ᵥ xBar` avoiding `N⁻¹`. -/
theorem bayesianTikhonovObj_mulVec_prior {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (lam : ℝ) (xBar : Fin n → ℝ) :
    bayesianTikhonovObj A b M N lam (N *ᵥ xBar) =
      weightedVecNorm M⁻¹ ((A * N) *ᵥ xBar - b) ^ 2 + lam * weightedVecNorm N xBar ^ 2 := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hN_symm : N.IsSymm := isSymm_of_posDef hN
  have hnorm : weightedVecNorm N⁻¹ (N *ᵥ xBar) ^ 2 = weightedVecNorm N xBar ^ 2 := by
    rw [weightedVecNorm_sq hN.inv.posSemidef, weightedVecNorm_sq hN.posSemidef,
      weightedInner_def, weightedInner_def, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul N hN_det, Matrix.one_mulVec, mulVec_dotProduct_eq, hN_symm.eq]
  rw [bayesianTikhonovObj_def, ← Matrix.mulVec_mulVec, hnorm]

/-- Bijection of global minimizers under priorconditioning `x = N *ᵥ xBar`. -/
theorem bayesianTikhonovObj_forall_le_iff_mulVec_prior {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (lam : ℝ) (xBar : Fin n → ℝ) :
    (∀ x : Fin n → ℝ,
        bayesianTikhonovObj A b M N lam (N *ᵥ xBar) ≤ bayesianTikhonovObj A b M N lam x) ↔
      ∀ yBar : Fin n → ℝ,
        weightedVecNorm M⁻¹ ((A * N) *ᵥ xBar - b) ^ 2 + lam * weightedVecNorm N xBar ^ 2 ≤
          weightedVecNorm M⁻¹ ((A * N) *ᵥ yBar - b) ^ 2 + lam * weightedVecNorm N yBar ^ 2 := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  refine ⟨fun h yBar ↦ ?_, fun h x ↦ ?_⟩
  · simpa only [bayesianTikhonovObj_mulVec_prior A b M hN lam] using h (N *ᵥ yBar)
  · have hx : N *ᵥ (N⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN_det, Matrix.one_mulVec]
    rw [← hx, bayesianTikhonovObj_mulVec_prior A b M hN lam,
      bayesianTikhonovObj_mulVec_prior A b M hN lam]
    exact h (N⁻¹ *ᵥ x)

/-- Closed-form Bayesian MAP / Tikhonov estimator `(Aᵀ M⁻¹ A + λ N⁻¹)⁻¹ ((Aᵀ M⁻¹) *ᵥ b)`. -/
noncomputable def mapEstimator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : Fin n → ℝ :=
  (Aᵀ * M⁻¹ * A + lam • N⁻¹)⁻¹ *ᵥ ((Aᵀ * M⁻¹) *ᵥ b)
/-- Definitional unfolding of `mapEstimator`. -/
theorem mapEstimator_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    mapEstimator A b M N lam = (Aᵀ * M⁻¹ * A + lam • N⁻¹)⁻¹ *ᵥ ((Aᵀ * M⁻¹) *ᵥ b) := rfl

/-- Positive semidefiniteness of `Aᵀ * M⁻¹ * A` when `M.PosDef`. -/
theorem posSemidef_transpose_mul_inv_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) : (Aᵀ * M⁻¹ * A).PosSemidef := by
  obtain ⟨L_M, -, -, hLM⟩ := exists_cholesky_inv hM
  have hEq : Aᵀ * M⁻¹ * A = (L_M * A)ᵀ * (L_M * A) := by
    rw [hLM, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hEq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (L_M * A)

/-- Positive definiteness of `Aᵀ * M⁻¹ * A + lam • N⁻¹` for `M.PosDef`, `N.PosDef`, `0 < lam`. -/
theorem posDef_normalMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hlam : 0 < lam) :
    (Aᵀ * M⁻¹ * A + lam • N⁻¹).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_transpose_mul_inv_mul A hM) (hN.inv.smul hlam)

/-- Normal equation `(Aᵀ * M⁻¹ * A + lam • N⁻¹) *ᵥ mapEstimator A b M N lam = (Aᵀ * M⁻¹) *ᵥ b`. -/
theorem normalMatrix_mulVec_mapEstimator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hlam : 0 < lam) :
    (Aᵀ * M⁻¹ * A + lam • N⁻¹) *ᵥ mapEstimator A b M N lam = (Aᵀ * M⁻¹) *ᵥ b := by
  have hdet : IsUnit (Aᵀ * M⁻¹ * A + lam • N⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_normalMatrix A hM hN hlam).isUnit
  rw [mapEstimator_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Exact quadratic excess identity around `mapEstimator`. -/
theorem bayesianTikhonovObj_eq_add_excess {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hlam : 0 < lam) (x : Fin n → ℝ) :
    let x_lam := mapEstimator A b M N lam
    bayesianTikhonovObj A b M N lam x =
      bayesianTikhonovObj A b M N lam x_lam +
        weightedVecNorm M⁻¹ (A *ᵥ (x - x_lam)) ^ 2 +
        lam * weightedVecNorm N⁻¹ (x - x_lam) ^ 2 := by
  intro x_lam; set d := x - x_lam
  have hx : x = x_lam + d := (add_sub_cancel x_lam x).symm
  have hMinv_symm : (M⁻¹).IsSymm := isSymm_of_posDef hM.inv
  have hNinv_symm : (N⁻¹).IsSymm := isSymm_of_posDef hN.inv
  have hnorm_eq := normalMatrix_mulVec_mapEstimator A b hM hN hlam
  have hstat : weightedInner M⁻¹ (A *ᵥ x_lam - b) (A *ᵥ d) +
      lam * weightedInner N⁻¹ x_lam d = 0 := by
    have h1 : weightedInner M⁻¹ (A *ᵥ x_lam - b) (A *ᵥ d) =
        d ⬝ᵥ ((Aᵀ * M⁻¹ * A) *ᵥ x_lam - (Aᵀ * M⁻¹) *ᵥ b) := by
      rw [weightedInner_comm hMinv_symm, weightedInner_def, Matrix.mulVec_sub M⁻¹, dotProduct_sub,
        mulVec_dotProduct_eq A d, mulVec_dotProduct_eq A d, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← dotProduct_sub]
    have h2 : lam * weightedInner N⁻¹ x_lam d = d ⬝ᵥ ((lam • N⁻¹) *ᵥ x_lam) := by
      rw [weightedInner_comm hNinv_symm, weightedInner_def, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    rw [h1, h2, ← dotProduct_add]
    have hsum : ((Aᵀ * M⁻¹ * A) *ᵥ x_lam - (Aᵀ * M⁻¹) *ᵥ b) + (lam • N⁻¹) *ᵥ x_lam =
        (Aᵀ * M⁻¹ * A + lam • N⁻¹) *ᵥ x_lam - (Aᵀ * M⁻¹) *ᵥ b := by rw [Matrix.add_mulVec]; abel
    rw [hsum, hnorm_eq, sub_self, dotProduct_zero]
  have hres : weightedVecNorm M⁻¹ (A *ᵥ x - b) ^ 2 =
      weightedVecNorm M⁻¹ (A *ᵥ x_lam - b) ^ 2 +
        2 * weightedInner M⁻¹ (A *ᵥ x_lam - b) (A *ᵥ d) + weightedVecNorm M⁻¹ (A *ᵥ d) ^ 2 := by
    simp only [weightedVecNorm_sq hM.inv.posSemidef]
    have hsplit : A *ᵥ x - b = (A *ᵥ x_lam - b) + A *ᵥ d := by rw [hx, Matrix.mulVec_add]; abel
    rw [hsplit, weightedInner_add_left, weightedInner_add_right, weightedInner_add_right,
      weightedInner_comm hMinv_symm (A *ᵥ d) (A *ᵥ x_lam - b)]; ring
  have hreg : weightedVecNorm N⁻¹ x ^ 2 = weightedVecNorm N⁻¹ x_lam ^ 2 +
      2 * weightedInner N⁻¹ x_lam d + weightedVecNorm N⁻¹ d ^ 2 := by
    simp only [weightedVecNorm_sq hN.inv.posSemidef]; conv_lhs => rw [hx]
    rw [weightedInner_add_left, weightedInner_add_right, weightedInner_add_right,
      weightedInner_comm hNinv_symm d x_lam]; ring
  simp only [bayesianTikhonovObj_def]; rw [hres, hreg]; linarith

/-- Global optimality: `mapEstimator` attains the least value of `bayesianTikhonovObj`. -/
theorem isLeast_bayesianTikhonovObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hlam : 0 < lam) :
    IsLeast (bayesianTikhonovObj A b M N lam '' Set.univ)
      (bayesianTikhonovObj A b M N lam (mapEstimator A b M N lam)) := by
  refine ⟨⟨mapEstimator A b M N lam, Set.mem_univ _, rfl⟩, ?_⟩; rintro _ ⟨x, -, rfl⟩
  have hex := bayesianTikhonovObj_eq_add_excess A b hM hN hlam x; dsimp only at hex
  have h1 : 0 ≤ weightedVecNorm M⁻¹ (A *ᵥ (x - mapEstimator A b M N lam)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * weightedVecNorm N⁻¹ (x - mapEstimator A b M N lam) ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- Unique global minimizer characterization of `mapEstimator`. -/
theorem bayesianTikhonovObj_eq_mapEstimator_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hlam : 0 < lam) (x : Fin n → ℝ) :
    bayesianTikhonovObj A b M N lam x =
        bayesianTikhonovObj A b M N lam (mapEstimator A b M N lam) ↔
      x = mapEstimator A b M N lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (bayesianTikhonovObj A b M N lam) h⟩
  have hex := bayesianTikhonovObj_eq_add_excess A b hM hN hlam x; dsimp only at hex; rw [heq] at hex
  have h1 : 0 ≤ weightedVecNorm M⁻¹ (A *ᵥ (x - mapEstimator A b M N lam)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ weightedVecNorm N⁻¹ (x - mapEstimator A b M N lam) ^ 2 := sq_nonneg _
  exact sub_eq_zero.mp ((weightedVecNorm_eq_zero_iff hN.inv).mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- Global minimizer equivalence for `mapEstimator` over `ℝⁿ`. -/
theorem forall_bayesianTikhonovObj_le_iff_eq_mapEstimator {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hM : M.PosDef) (hN : N.PosDef) (hlam : 0 < lam)
    (x : Fin n → ℝ) :
    (∀ y : Fin n → ℝ, bayesianTikhonovObj A b M N lam x ≤ bayesianTikhonovObj A b M N lam y) ↔
      x = mapEstimator A b M N lam := by
  refine ⟨fun hx ↦ (bayesianTikhonovObj_eq_mapEstimator_iff A b hM hN hlam x).mp ?_,
    fun h y ↦ h ▸ (isLeast_bayesianTikhonovObj A b hM hN hlam).2 ⟨y, Set.mem_univ y, rfl⟩⟩
  exact le_antisymm (hx (mapEstimator A b M N lam))
    ((isLeast_bayesianTikhonovObj A b hM hN hlam).2 ⟨x, Set.mem_univ x, rfl⟩)

/-! ### 3. GSVD, Generalized Eigenpairs, Filtered MAP Formula, and TGSVD -/

/-- Rectangular `m × n` GSVD block diagonal matrix `diag(σ_0, ..., σ_{r-1}) ⊕ 0`. -/
def gsvdSigmaA (m n r : ℕ) (hr_m : r ≤ m) (hr_n : r ≤ n) (σ : Fin r → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < r then
      if i = Fin.castLE hr_m ⟨i.1, h⟩ ∧ j = Fin.castLE hr_n ⟨i.1, h⟩ then σ ⟨i.1, h⟩ else 0
    else 0
/-- Definitional unfolding of `gsvdSigmaA`. -/
theorem gsvdSigmaA_def (m n r : ℕ) (hr_m : r ≤ m) (hr_n : r ≤ n) (σ : Fin r → ℝ) :
    gsvdSigmaA m n r hr_m hr_n σ = Matrix.of fun i j ↦
      if h : i.1 < r then
        if i = Fin.castLE hr_m ⟨i.1, h⟩ ∧ j = Fin.castLE hr_n ⟨i.1, h⟩ then σ ⟨i.1, h⟩ else 0
      else 0 := rfl
@[simp, grind =] theorem gsvdSigmaA_apply (m n r : ℕ) (hr_m : r ≤ m) (hr_n : r ≤ n)
    (σ : Fin r → ℝ) (i : Fin m) (j : Fin n) :
    gsvdSigmaA m n r hr_m hr_n σ i j =
      if h : i.1 = j.1 ∧ i.1 < r then σ ⟨i.1, h.2⟩ else 0 := by
  rw [gsvdSigmaA_def, Matrix.of_apply]
  by_cases hr : i.1 < r
  · rw [dite_eq_left hr]
    by_cases hij : i.1 = j.1
    · rw [ite_eq_left ⟨Fin.ext rfl, Fin.ext hij.symm⟩, dite_eq_left ⟨hij, hr⟩]
    · rw [ite_eq_right (fun h ↦ hij (congrArg Fin.val h.2).symm), dite_eq_right (fun h ↦ hij h.1)]
  · rw [dite_eq_right hr, dite_eq_right (fun h ↦ hr h.2)]

/-- Square `n × n` GSVD block diagonal matrix `diag(μ_0, ..., μ_{r-1}) ⊕ I_{n-r}`. -/
def gsvdSigmaL (n r : ℕ) (hr_n : r ≤ n) (μ : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦
    if h : i.1 < r then if i = Fin.castLE hr_n ⟨i.1, h⟩ then μ ⟨i.1, h⟩ else 1 else 1
/-- Definitional unfolding of `gsvdSigmaL`. -/
theorem gsvdSigmaL_def (n r : ℕ) (hr_n : r ≤ n) (μ : Fin r → ℝ) :
    gsvdSigmaL n r hr_n μ = Matrix.diagonal fun i ↦
      if h : i.1 < r then if i = Fin.castLE hr_n ⟨i.1, h⟩ then μ ⟨i.1, h⟩ else 1 else 1 := rfl
/-- Diagonal representation of `gsvdSigmaL`. -/
theorem gsvdSigmaL_eq_diagonal (n r : ℕ) (hr_n : r ≤ n) (μ : Fin r → ℝ) :
    gsvdSigmaL n r hr_n μ = Matrix.diagonal fun i ↦ if h : i.1 < r then μ ⟨i.1, h⟩ else 1 := by
  rw [gsvdSigmaL_def]; congr 1; ext i
  by_cases h : i.1 < r
  · rw [dite_eq_left h, ite_eq_left (show i = Fin.castLE hr_n ⟨i.1, h⟩ from Fin.ext rfl),
      dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]
@[simp, grind =] theorem gsvdSigmaL_apply (n r : ℕ) (hr_n : r ≤ n) (μ : Fin r → ℝ) (i j : Fin n) :
    gsvdSigmaL n r hr_n μ i j =
      if i = j then (if h : i.1 < r then μ ⟨i.1, h⟩ else 1) else 0 := by
  rw [gsvdSigmaL_eq_diagonal, Matrix.diagonal_apply]

/-- Gram identity `Σ_Aᵀ * Σ_A = diag(σ_0², ..., σ_{r-1}², 0, ..., 0)`. -/
theorem transpose_gsvdSigmaA_mul_self (m n r : ℕ) (hr_m : r ≤ m) (hr_n : r ≤ n)
    (σ : Fin r → ℝ) :
    (gsvdSigmaA m n r hr_m hr_n σ)ᵀ * gsvdSigmaA m n r hr_m hr_n σ =
      Matrix.diagonal fun j : Fin n ↦ if h : j.1 < r then σ ⟨j.1, h⟩ ^ 2 else 0 := by
  ext a b; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl]
    by_cases ha : a.1 < r
    · rw [dite_eq_left ha, Finset.sum_eq_single (Fin.castLE hr_m ⟨a.1, ha⟩)]
      · simp [gsvdSigmaA_apply, ha, sq]
      · intro i _ hne; simp [gsvdSigmaA_apply, show i.1 ≠ a.1 from fun h ↦ hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right ha]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp [gsvdSigmaA_apply, show ¬ (i.1 = a.1 ∧ i.1 < r) from fun h ↦ ha (h.1 ▸ h.2)]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i.1 = a.1
    · simp [gsvdSigmaA_apply, show i.1 ≠ b.1 from fun h ↦ hab (Fin.ext (hia.symm.trans h))]
    · simp [gsvdSigmaA_apply, hia]

private lemma isUnit_gsvdSigmaL {n r : ℕ} (hr_n : r ≤ n) {μ : Fin r → ℝ}
    (hμ : ∀ i, 0 < μ i) : IsUnit (gsvdSigmaL n r hr_n μ) := by
  rw [gsvdSigmaL_eq_diagonal, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    IsUnit.prod_univ_iff]; intro i; rw [isUnit_iff_ne_zero]; split_ifs with h
  · exact (hμ ⟨i.1, h⟩).ne'
  · exact one_ne_zero
private lemma inv_gsvdSigmaL {n r : ℕ} (hr_n : r ≤ n) {μ : Fin r → ℝ}
    (hμ : ∀ i, 0 < μ i) :
    (gsvdSigmaL n r hr_n μ)⁻¹ =
      Matrix.diagonal fun i ↦ if h : i.1 < r then (μ ⟨i.1, h⟩)⁻¹ else 1 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [gsvdSigmaL_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; split_ifs with h
  · exact mul_inv_cancel₀ (hμ ⟨i.1, h⟩).ne'
  · exact mul_one 1

/-- Standing `N⁻¹`-orthonormal GSVD of `{L_M A, L_N}` with `Σ_L = I` and `Zᵀ N⁻¹ Z = I`. -/
structure NormalizedPairGSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L_M : Matrix (Fin m) (Fin m) ℝ) (L_N N : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) where
  hr_m : r ≤ m
  hr_n : r ≤ n
  /-- Left orthogonal factor of `L_M * A`. -/
  U_A : Matrix (Fin m) (Fin m) ℝ
  /-- Left orthogonal factor of `L_N`. -/
  U_L : Matrix (Fin n) (Fin n) ℝ
  /-- Invertible `N⁻¹`-orthonormal right generalized singular vector matrix. -/
  Z : Matrix (Fin n) (Fin n) ℝ
  /-- Positive nonincreasing generalized singular values `σ_1 ≥ ⋯ ≥ σ_r > 0`. -/
  σ : Fin r → ℝ
  hU_A : U_Aᵀ * U_A = 1
  hU_L : U_Lᵀ * U_L = 1
  hZ_unit : IsUnit Z
  hZ_orth : Zᵀ * N⁻¹ * Z = 1
  hσ_pos : ∀ i, 0 < σ i
  hσ_anti : Antitone σ
  hLA : L_M * A = U_A * gsvdSigmaA m n r hr_m hr_n σ * Z⁻¹
  hLN : L_N = U_L * Z⁻¹
/-- Generalized singular values `γ_i = σ_i` (`i < r`) and `0` (`i ≥ r`) of `NormalizedPairGSVD`. -/
def NormalizedPairGSVD.genSingularVal {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (i : Fin n) : ℝ :=
  if h : i.1 < r then g.σ ⟨i.1, h⟩ else 0
/-- Definitional unfolding of `NormalizedPairGSVD.genSingularVal`. -/
theorem NormalizedPairGSVD.genSingularVal_def {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (i : Fin n) :
    g.genSingularVal i = if h : i.1 < r then g.σ ⟨i.1, h⟩ else 0 := rfl

/-- Standard unnormalized GSVD of `{L_M A, L_N}` with `σ_i² + μ_i² = 1` (`0 < σ_i, μ_i < 1`). -/
structure StandardPairGSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L_M : Matrix (Fin m) (Fin m) ℝ) (L_N : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) where
  hr_m : r ≤ m
  hr_n : r ≤ n
  /-- Left orthogonal factor of `L_M * A`. -/
  U_A : Matrix (Fin m) (Fin m) ℝ
  /-- Left orthogonal factor of `L_N`. -/
  U_L : Matrix (Fin n) (Fin n) ℝ
  /-- Invertible right generalized singular vector matrix. -/
  Z : Matrix (Fin n) (Fin n) ℝ
  /-- Cosine-sine diagonal entries `1 > σ_1 ≥ ⋯ ≥ σ_r > 0` for `L_M * A`. -/
  σ : Fin r → ℝ
  /-- Cosine-sine diagonal entries `0 < μ_1 ≤ ⋯ ≤ μ_r < 1` for `L_N`. -/
  μ : Fin r → ℝ
  hU_A : U_Aᵀ * U_A = 1
  hU_L : U_Lᵀ * U_L = 1
  hZ_unit : IsUnit Z
  hσ_pos : ∀ i, 0 < σ i
  hσ_lt_one : ∀ i, σ i < 1
  hσ_anti : Antitone σ
  hμ_pos : ∀ i, 0 < μ i
  hμ_lt_one : ∀ i, μ i < 1
  hμ_mono : Monotone μ
  h_pythag : ∀ i, σ i ^ 2 + μ i ^ 2 = 1
  hLA : L_M * A = U_A * gsvdSigmaA m n r hr_m hr_n σ * Z⁻¹
  hLN : L_N = U_L * gsvdSigmaL n r hr_n μ * Z⁻¹
/-- Generalized singular values `γ_i = σ_i / μ_i` (`i < r`) and `0` (`i ≥ r`). -/
noncomputable def StandardPairGSVD.genSingularVal {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N : Matrix (Fin n) (Fin n) ℝ}
    (g : StandardPairGSVD A L_M L_N r) (i : Fin n) : ℝ :=
  if h : i.1 < r then g.σ ⟨i.1, h⟩ / g.μ ⟨i.1, h⟩ else 0
/-- Definitional unfolding of `StandardPairGSVD.genSingularVal`. -/
theorem StandardPairGSVD.genSingularVal_def {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N : Matrix (Fin n) (Fin n) ℝ}
    (g : StandardPairGSVD A L_M L_N r) (i : Fin n) :
    g.genSingularVal i = if h : i.1 < r then g.σ ⟨i.1, h⟩ / g.μ ⟨i.1, h⟩ else 0 := rfl

/-- Generalized `N⁻¹`-Gram identity `Zᵀ N⁻¹ Z = Σ_L²` for any `StandardPairGSVD`. -/
theorem StandardPairGSVD.transpose_mul_inv_mul_Z {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : StandardPairGSVD A L_M L_N r) (hLN : N⁻¹ = L_Nᵀ * L_N) :
    g.Zᵀ * N⁻¹ * g.Z = gsvdSigmaL n r g.hr_n g.μ ^ 2 := by
  have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
  have hLZ : L_N * g.Z = g.U_L * gsvdSigmaL n r g.hr_n g.μ :=
    (congrArg (· * g.Z) g.hLN).trans
      (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g.Z hZ_det, Matrix.mul_one])
  calc g.Zᵀ * N⁻¹ * g.Z = (L_N * g.Z)ᵀ * (L_N * g.Z) := by
          rw [hLN, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (gsvdSigmaL n r g.hr_n g.μ)ᵀ * (g.U_Lᵀ * g.U_L) * gsvdSigmaL n r g.hr_n g.μ := by
          rw [hLZ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = gsvdSigmaL n r g.hr_n g.μ ^ 2 := by
          rw [g.hU_L, Matrix.mul_one, gsvdSigmaL_eq_diagonal, Matrix.diagonal_transpose, sq]

/-- Rescaling `Z` by `Σ_L⁻¹` converts `StandardPairGSVD` into `NormalizedPairGSVD`. -/
noncomputable def StandardPairGSVD.toNormalizedPairGSVD {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hLN : N⁻¹ = L_Nᵀ * L_N) : NormalizedPairGSVD A L_M L_N N r where
  hr_m := g.hr_m
  hr_n := g.hr_n
  U_A := g.U_A
  U_L := g.U_L
  Z := g.Z * (gsvdSigmaL n r g.hr_n g.μ)⁻¹
  σ i := g.σ i / g.μ i
  hU_A := by exact g.hU_A
  hU_L := by exact g.hU_L
  hZ_unit := by
    have hSL_det : IsUnit (gsvdSigmaL n r g.hr_n g.μ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gsvdSigmaL g.hr_n g.hμ_pos)
    exact g.hZ_unit.mul ((Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Matrix.det_nonsing_inv]; exact hSL_det.ringInverse))
  hZ_orth := by
    have hSL_inv := inv_gsvdSigmaL g.hr_n g.hμ_pos
    calc (g.Z * (gsvdSigmaL n r g.hr_n g.μ)⁻¹)ᵀ * N⁻¹ * (g.Z * (gsvdSigmaL n r g.hr_n g.μ)⁻¹)
        = ((gsvdSigmaL n r g.hr_n g.μ)⁻¹)ᵀ * (g.Zᵀ * N⁻¹ * g.Z) *
            (gsvdSigmaL n r g.hr_n g.μ)⁻¹ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [g.transpose_mul_inv_mul_Z hLN, hSL_inv, gsvdSigmaL_eq_diagonal,
              Matrix.diagonal_transpose, sq, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; ext i; split_ifs with h
            · field_simp [(g.hμ_pos ⟨i.1, h⟩).ne']
            · ring
  hσ_pos := by intro i; exact div_pos (g.hσ_pos i) (g.hμ_pos i)
  hσ_anti := by
    intro i j hij; exact div_le_div₀ (g.hσ_pos i).le (g.hσ_anti hij) (g.hμ_pos i) (g.hμ_mono hij)
  hLA := by
    have hSL_det : IsUnit (gsvdSigmaL n r g.hr_n g.μ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gsvdSigmaL g.hr_n g.hμ_pos)
    have hZ_inv : (g.Z * (gsvdSigmaL n r g.hr_n g.μ)⁻¹)⁻¹ = gsvdSigmaL n r g.hr_n g.μ * g.Z⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hSL_det]
    have hprod : gsvdSigmaA m n r g.hr_m g.hr_n (fun k ↦ g.σ k / g.μ k) *
        gsvdSigmaL n r g.hr_n g.μ = gsvdSigmaA m n r g.hr_m g.hr_n g.σ := by
      rw [gsvdSigmaL_eq_diagonal]; ext i j
      rw [Matrix.mul_diagonal, gsvdSigmaA_apply, gsvdSigmaA_apply]
      by_cases h : i.1 = j.1 ∧ i.1 < r
      · have hj : j.1 < r := h.1 ▸ h.2
        rw [dite_eq_left h, dite_eq_left h, dite_eq_left hj,
          show (⟨j.1, hj⟩ : Fin r) = ⟨i.1, h.2⟩ from Fin.ext h.1.symm,
          div_mul_cancel₀ _ (g.hμ_pos ⟨i.1, h.2⟩).ne']
      · rw [dite_eq_right h, dite_eq_right h, zero_mul]
    refine g.hLA.trans ?_
    calc g.U_A * gsvdSigmaA m n r g.hr_m g.hr_n g.σ * g.Z⁻¹
        = g.U_A * (gsvdSigmaA m n r g.hr_m g.hr_n (fun k ↦ g.σ k / g.μ k) *
            gsvdSigmaL n r g.hr_n g.μ) * g.Z⁻¹ := by rw [hprod]
      _ = g.U_A * gsvdSigmaA m n r g.hr_m g.hr_n (fun k ↦ g.σ k / g.μ k) *
            (g.Z * (gsvdSigmaL n r g.hr_n g.μ)⁻¹)⁻¹ := by rw [hZ_inv]; simp only [Matrix.mul_assoc]
  hLN := by
    have hSL_det : IsUnit (gsvdSigmaL n r g.hr_n g.μ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gsvdSigmaL g.hr_n g.hμ_pos)
    exact g.hLN.trans
      (by rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hSL_det, ← Matrix.mul_assoc])

@[simp] theorem StandardPairGSVD.toNormalizedPairGSVD_genSingularVal {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hLN : N⁻¹ = L_Nᵀ * L_N) (i : Fin n) :
    (g.toNormalizedPairGSVD hLN).genSingularVal i = g.genSingularVal i := rfl

private lemma StandardPairGSVD.col_toNormalizedPairGSVD_Z {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hLN : N⁻¹ = L_Nᵀ * L_N) (j : Fin n) :
    (g.toNormalizedPairGSVD hLN).Z.col j =
      (if h : j.1 < r then (g.μ ⟨j.1, h⟩)⁻¹ else 1) • g.Z.col j := by
  have hZ_eq : (g.toNormalizedPairGSVD hLN).Z =
      g.Z * Matrix.diagonal fun i ↦ if h : i.1 < r then (g.μ ⟨i.1, h⟩)⁻¹ else 1 := by
    change g.Z * (gsvdSigmaL n r g.hr_n g.μ)⁻¹ = _; rw [inv_gsvdSigmaL g.hr_n g.hμ_pos]
  ext p; have hentry := congrArg (fun X ↦ X p j) hZ_eq; rw [Matrix.mul_diagonal] at hentry
  simpa only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hentry

private lemma rank_mul_left_of_isUnit {m n : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsUnit P) (A : Matrix (Fin m) (Fin n) ℝ) : (P * A).rank = A.rank := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  refine le_antisymm (Matrix.rank_mul_le_right P A) ?_
  calc A.rank = (P⁻¹ * (P * A)).rank := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
    _ ≤ (P * A).rank := Matrix.rank_mul_le_right P⁻¹ (P * A)
private lemma rank_mul_right_of_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q) : (A * Q).rank = A.rank := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  refine le_antisymm (Matrix.rank_mul_le_left A Q) ?_
  calc A.rank = ((A * Q) * Q⁻¹).rank := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]
    _ ≤ (A * Q).rank := Matrix.rank_mul_le_left (A * Q) Q⁻¹

/-- Unconditional existence of an `N⁻¹`-orthonormal `NormalizedPairGSVD` with `r = A.rank`. -/
theorem exists_normalizedPairGSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M L_M : Matrix (Fin m) (Fin m) ℝ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N) :
    Nonempty (NormalizedPairGSVD A L_M L_N N A.rank) := by
  have hLM_unit : IsUnit L_M := isUnit_of_inv_eq_transpose_mul_self hM hLM
  have hLN_unit : IsUnit L_N := isUnit_of_inv_eq_transpose_mul_self hN hLN
  have hLN_det : IsUnit L_N.det := (Matrix.isUnit_iff_isUnit_det L_N).mp hLN_unit
  have hLN_inv_unit : IsUnit L_N⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_nonsing_inv]; exact hLN_det.ringInverse)
  let C : Matrix (Fin m) (Fin n) ℝ := L_M * A * L_N⁻¹
  have hCrank : C.rank = A.rank := by
    rw [rank_mul_right_of_isUnit _ hLN_inv_unit, rank_mul_left_of_isUnit hLM_unit A]
  have hr_m : A.rank ≤ m := by simpa using A.rank_le_card_height
  have hr_n : A.rank ≤ n := by simpa using A.rank_le_card_width
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD C
  have hthin := hD.toOrderedThinSVD
  rcases hD with ⟨hDU, hDV, hs_nonneg, hs_anti, hC_eval⟩
  have hU_orth : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hDU
  have hV_orth : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDV
  have hV_orth' : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hDV
  have hV_unit : IsUnit D.V := (Matrix.isUnit_iff_isUnit_det D.V).mpr <|
    IsUnit.of_mul_eq_one D.Vᵀ.det (by rw [← Matrix.det_mul, hV_orth', Matrix.det_one])
  obtain ⟨Z, hZ_def⟩ : ∃ Z : Matrix (Fin n) (Fin n) ℝ, Z = L_N⁻¹ * D.V := ⟨_, rfl⟩
  have hLZ : L_N * Z = D.V := by
    rw [hZ_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L_N hLN_det, Matrix.one_mul]
  have hZ_inv : Z⁻¹ = D.Vᵀ * L_N := Matrix.inv_eq_left_inv
    (by calc (D.Vᵀ * L_N) * Z = D.Vᵀ * (L_N * Z) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hLZ, hV_orth])
  let σ : Fin A.rank → ℝ := fun k ↦
    D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hr_m, lt_of_lt_of_le k.2 hr_n⟩⟩
  have hsigma_eq : D.sigmaMatrix = gsvdSigmaA m n A.rank hr_m hr_n σ := by
    ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, gsvdSigmaA_apply]
    by_cases hij : i.1 = j.1
    · let idx : Fin (min m n) := ⟨i.1, Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩⟩
      by_cases hi : i.1 < A.rank
      · rw [dite_eq_left hij, dite_eq_left ⟨hij, hi⟩]
      · rw [dite_eq_left hij, dite_eq_right (fun h ↦ hi h.2)]
        have hnotpos : ¬ 0 < D.s idx := by
          rw [show D.s idx = D.toThin.s idx from rfl, hthin.singularValues_pos_iff_lt_rank idx,
            hCrank]; exact hi
        exact le_antisymm (not_lt.mp hnotpos) (hs_nonneg idx)
    · rw [dite_eq_right hij, dite_eq_right (fun h ↦ hij h.1)]
  refine ⟨{
    hr_m := hr_m, hr_n := hr_n, U_A := D.U, U_L := D.V, Z := Z, σ := σ
    hU_A := hU_orth, hU_L := hV_orth, hZ_unit := hZ_def ▸ hLN_inv_unit.mul hV_unit
    hZ_orth := by
      calc Zᵀ * N⁻¹ * Z = (L_N * Z)ᵀ * (L_N * Z) := by
              rw [hLN, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLZ, hV_orth]
    hσ_pos := fun k ↦ (hthin.singularValues_pos_iff_lt_rank
      ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hr_m, lt_of_lt_of_le k.2 hr_n⟩⟩).mpr
      (hCrank.symm ▸ k.2)
    hσ_anti := fun a b hab ↦ hs_anti (show (⟨a.1, _⟩ : Fin (min m n)) ≤ ⟨b.1, _⟩ from hab)
    hLA := by
      rw [hZ_inv, ← hsigma_eq, ← Matrix.mul_assoc (D.U * D.sigmaMatrix), ← Matrix.FullSVD.eval_def,
        ← hC_eval]
      dsimp [C]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul L_N hLN_det, Matrix.mul_one]
    hLN := by rw [hZ_inv, ← Matrix.mul_assoc, hV_orth', Matrix.one_mul]
  }⟩

/-- Unconditional existence of an unnormalized `StandardPairGSVD` with `r = A.rank`. -/
theorem exists_standardPairGSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M L_M : Matrix (Fin m) (Fin m) ℝ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N) :
    Nonempty (StandardPairGSVD A L_M L_N A.rank) := by
  obtain ⟨g⟩ := exists_normalizedPairGSVD A hM hN hLM hLN
  let σ : Fin A.rank → ℝ := fun i ↦ g.σ i / Real.sqrt (1 + g.σ i ^ 2)
  let μ : Fin A.rank → ℝ := fun i ↦ 1 / Real.sqrt (1 + g.σ i ^ 2)
  have hden_pos : ∀ i, 0 < Real.sqrt (1 + g.σ i ^ 2) := fun i ↦ Real.sqrt_pos.mpr (by positivity)
  have hden_gt_one : ∀ i, 1 < Real.sqrt (1 + g.σ i ^ 2) := fun i ↦ by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (sq_pos_of_pos (g.hσ_pos i)))
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ div_pos zero_lt_one (hden_pos i)
  have hμ_lt_one : ∀ i, μ i < 1 := fun i ↦ (div_lt_one (hden_pos i)).mpr (hden_gt_one i)
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ div_pos (g.hσ_pos i) (hden_pos i)
  have hσ_lt_one : ∀ i, σ i < 1 := fun i ↦ by
    rw [div_lt_one (hden_pos i)]; conv_lhs => rw [← Real.sqrt_sq (g.hσ_pos i).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left (g.σ i ^ 2) zero_lt_one)
  have h_pythag : ∀ i, σ i ^ 2 + μ i ^ 2 = 1 := fun i ↦ by
    have hsq : Real.sqrt (1 + g.σ i ^ 2) ^ 2 = 1 + g.σ i ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [σ, μ]; rw [div_pow, div_pow, one_pow, ← add_div, hsq, add_comm,
      div_self (by positivity : 1 + g.σ i ^ 2 ≠ 0)]
  have hμ_mono : Monotone μ := fun i j hij ↦
    one_div_le_one_div_of_le (hden_pos j)
      (Real.sqrt_le_sqrt (by nlinarith [g.hσ_anti hij, g.hσ_pos i, g.hσ_pos j]))
  have hσ_anti : Antitone σ := fun i j hij ↦
    (sq_le_sq₀ (hσ_pos j).le (hσ_pos i).le).mp
      (by linarith [h_pythag i, h_pythag j, pow_le_pow_left₀ (hμ_pos i).le (hμ_mono hij) 2])
  have hSL_unit : IsUnit (gsvdSigmaL n A.rank g.hr_n μ) := isUnit_gsvdSigmaL g.hr_n hμ_pos
  refine ⟨{
    hr_m := g.hr_m, hr_n := g.hr_n, U_A := g.U_A, U_L := g.U_L
    Z := g.Z * gsvdSigmaL n A.rank g.hr_n μ, σ := σ, μ := μ
    hU_A := g.hU_A, hU_L := g.hU_L, hZ_unit := g.hZ_unit.mul hSL_unit
    hσ_pos := hσ_pos, hσ_lt_one := hσ_lt_one, hσ_anti := hσ_anti
    hμ_pos := hμ_pos, hμ_lt_one := hμ_lt_one, hμ_mono := hμ_mono, h_pythag := h_pythag
    hLA := by
      have hprod : gsvdSigmaA m n A.rank g.hr_m g.hr_n σ * (gsvdSigmaL n A.rank g.hr_n μ)⁻¹ =
          gsvdSigmaA m n A.rank g.hr_m g.hr_n g.σ := by
        rw [inv_gsvdSigmaL g.hr_n hμ_pos]; ext i j
        rw [Matrix.mul_diagonal, gsvdSigmaA_apply, gsvdSigmaA_apply]
        by_cases h : i.1 = j.1 ∧ i.1 < A.rank
        · have hj : j.1 < A.rank := h.1 ▸ h.2
          rw [dite_eq_left h, dite_eq_left h, dite_eq_left hj,
            show (⟨j.1, hj⟩ : Fin A.rank) = ⟨i.1, h.2⟩ from Fin.ext h.1.symm]
          dsimp [σ, μ]; field_simp [(hden_pos ⟨i.1, h.2⟩).ne']
        · rw [dite_eq_right h, dite_eq_right h, zero_mul]
      refine g.hLA.trans ?_
      calc g.U_A * gsvdSigmaA m n A.rank g.hr_m g.hr_n g.σ * g.Z⁻¹
          = g.U_A * (gsvdSigmaA m n A.rank g.hr_m g.hr_n σ *
              (gsvdSigmaL n A.rank g.hr_n μ)⁻¹) * g.Z⁻¹ := by rw [hprod]
        _ = g.U_A * gsvdSigmaA m n A.rank g.hr_m g.hr_n σ *
              (g.Z * gsvdSigmaL n A.rank g.hr_n μ)⁻¹ := by
              rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
    hLN := by
      have hSL_det : IsUnit (gsvdSigmaL n A.rank g.hr_n μ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hSL_unit
      exact g.hLN.trans (by rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc g.U_L,
        Matrix.mul_nonsing_inv _ hSL_det, Matrix.mul_one])
  }⟩

private lemma gram_mul_Z_of_hLA {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M M U_A : Matrix (Fin m) (Fin m) ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    {hr_m : r ≤ m} {hr_n : r ≤ n} {σ : Fin r → ℝ}
    (hLM : M⁻¹ = L_Mᵀ * L_M) (hU_A : U_Aᵀ * U_A = 1) (hZ : IsUnit Z)
    (hLA : L_M * A = U_A * gsvdSigmaA m n r hr_m hr_n σ * Z⁻¹) :
    Zᵀ * (Aᵀ * M⁻¹ * A) * Z =
      (gsvdSigmaA m n r hr_m hr_n σ)ᵀ * gsvdSigmaA m n r hr_m hr_n σ := by
  have hZ_det : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hLAZ : L_M * A * Z = U_A * gsvdSigmaA m n r hr_m hr_n σ :=
    (congrArg (· * Z) hLA).trans
      (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Z hZ_det, Matrix.mul_one])
  calc Zᵀ * (Aᵀ * M⁻¹ * A) * Z = (L_M * A * Z)ᵀ * (L_M * A * Z) := by
          rw [hLM, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (gsvdSigmaA m n r hr_m hr_n σ)ᵀ * (U_Aᵀ * U_A) * gsvdSigmaA m n r hr_m hr_n σ := by
          rw [hLAZ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (gsvdSigmaA m n r hr_m hr_n σ)ᵀ * gsvdSigmaA m n r hr_m hr_n σ := by
          rw [hU_A, Matrix.mul_one]

/-- Generalized Gram diagonalization `Zᵀ (Aᵀ M⁻¹ A) Z = Σ_Aᵀ Σ_A` for `NormalizedPairGSVD`. -/
theorem NormalizedPairGSVD.transpose_mul_gram_mul_Z {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hLM : M⁻¹ = L_Mᵀ * L_M) :
    g.Zᵀ * (Aᵀ * M⁻¹ * A) * g.Z =
      (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * gsvdSigmaA m n r g.hr_m g.hr_n g.σ :=
  gram_mul_Z_of_hLA hLM g.hU_A g.hZ_unit g.hLA
/-- Generalized Gram diagonalization `Zᵀ (Aᵀ M⁻¹ A) Z = Σ_Aᵀ Σ_A` for `StandardPairGSVD`. -/
theorem StandardPairGSVD.transpose_mul_gram_mul_Z {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hLM : M⁻¹ = L_Mᵀ * L_M) :
    g.Zᵀ * (Aᵀ * M⁻¹ * A) * g.Z =
      (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * gsvdSigmaA m n r g.hr_m g.hr_n g.σ :=
  gram_mul_Z_of_hLA hLM g.hU_A g.hZ_unit g.hLA

section
open PaperLib

/-- Generalized pencil eigenpair property of `g.Z.col i` for `NormalizedPairGSVD`. -/
theorem NormalizedPairGSVD.isPencilEigenpair {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hLM : M⁻¹ = L_Mᵀ * L_M) (i : Fin n) :
    Matrix.IsPencilEigenpair (Aᵀ * M⁻¹ * A) N⁻¹ (g.genSingularVal i ^ 2) (g.Z.col i) := by
  have hbasis : Matrix.IsPencilEigenbasis (Aᵀ * M⁻¹ * A) N⁻¹ g.Z
      (fun j ↦ g.genSingularVal j ^ 2) := by
    rw [Matrix.isPencilEigenbasis_iff]; refine ⟨g.hZ_orth, ?_⟩
    rw [g.transpose_mul_gram_mul_Z hLM, transpose_gsvdSigmaA_mul_self]
    congr 1; ext j; simp only [NormalizedPairGSVD.genSingularVal_def]; split_ifs <;> simp
  exact hbasis.isPencilEigenpair i

/-- Generalized pencil eigenpair property of `g.Z.col i` for `StandardPairGSVD`. -/
theorem StandardPairGSVD.isPencilEigenpair {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N) (i : Fin n) :
    Matrix.IsPencilEigenpair (Aᵀ * M⁻¹ * A) N⁻¹ (g.genSingularVal i ^ 2) (g.Z.col i) := by
  let gN := g.toNormalizedPairGSVD hLN
  have hp := gN.isPencilEigenpair hLM i
  let c : ℝ := if h : i.1 < r then (g.μ ⟨i.1, h⟩)⁻¹ else 1
  have hc_ne : c ≠ 0 := by
    dsimp [c]; split_ifs with h
    · exact inv_ne_zero (g.hμ_pos ⟨i.1, h⟩).ne'
    · exact one_ne_zero
  have hcol_N : gN.Z.col i = c • g.Z.col i := g.col_toNormalizedPairGSVD_Z hLN i
  have hcol : g.Z.col i = c⁻¹ • gN.Z.col i := by rw [hcol_N, inv_smul_smul₀ hc_ne]
  rw [Matrix.isPencilEigenpair_iff]
  refine ⟨fun h0 ↦ hp.ne_zero (by rw [hcol_N, h0, smul_zero]), ?_⟩
  rw [hcol, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ← g.toNormalizedPairGSVD_genSingularVal hLN, hp.mulVec_eq, smul_comm]

end

/-- Filtered GSVD expansion of `mapEstimator` for `NormalizedPairGSVD`. -/
theorem NormalizedPairGSVD.mapEstimator_eq_sum {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (b : Fin m → ℝ) {lam : ℝ} (hLM : M⁻¹ = L_Mᵀ * L_M) (hlam : 0 < lam) :
    mapEstimator A b M N lam = ∑ i : Fin r,
      ((g.genSingularVal (Fin.castLE g.hr_n i) ^ 2 /
          (g.genSingularVal (Fin.castLE g.hr_n i) ^ 2 + lam)) *
        ((g.U_A.col (Fin.castLE g.hr_m i) ⬝ᵥ (L_M *ᵥ b)) / g.σ i)) •
        g.Z.col (Fin.castLE g.hr_n i) := by
  have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
  let d : Fin n → ℝ := fun j ↦ g.genSingularVal j ^ 2 + lam
  have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ by dsimp [d]; positivity
  have hZ_gram : g.Zᵀ * (Aᵀ * M⁻¹ * A + lam • N⁻¹) * g.Z = Matrix.diagonal d := by
    rw [Matrix.mul_add, Matrix.add_mul, g.transpose_mul_gram_mul_Z hLM,
      transpose_gsvdSigmaA_mul_self, Matrix.mul_smul, Matrix.smul_mul, g.hZ_orth]
    ext a b; rcases eq_or_ne a b with rfl | hab
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, d, NormalizedPairGSVD.genSingularVal_def]; split_ifs <;> ring
    · simp [hab]
  have hinv : (Aᵀ * M⁻¹ * A + lam • N⁻¹)⁻¹ = g.Z * Matrix.diagonal (fun j ↦ (d j)⁻¹) * g.Zᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    have hdiag : Matrix.diagonal (fun j ↦ (d j)⁻¹) * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext j; exact inv_mul_cancel₀ (hd_ne j)
    calc (g.Z * Matrix.diagonal (fun j ↦ (d j)⁻¹) * g.Zᵀ) * (Aᵀ * M⁻¹ * A + lam • N⁻¹)
        = g.Z * (Matrix.diagonal (fun j ↦ (d j)⁻¹) *
            (g.Zᵀ * (Aᵀ * M⁻¹ * A + lam • N⁻¹) * g.Z)) * g.Z⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv g.Z hZ_det, Matrix.mul_one]
      _ = 1 := by rw [hZ_gram, hdiag, Matrix.mul_one, Matrix.mul_nonsing_inv g.Z hZ_det]
  have hZt_rhs : (g.Zᵀ * Aᵀ * M⁻¹) *ᵥ b = fun j : Fin n ↦ if hj : j.1 < r then
      g.σ ⟨j.1, hj⟩ * (g.U_A.col ⟨j.1, lt_of_lt_of_le hj g.hr_m⟩ ⬝ᵥ (L_M *ᵥ b)) else 0 := by
    have h1 : L_M * A * g.Z = g.U_A * gsvdSigmaA m n r g.hr_m g.hr_n g.σ :=
      (congrArg (· * g.Z) g.hLA).trans
        (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g.Z hZ_det, Matrix.mul_one])
    have hlhs : g.Zᵀ * Aᵀ * M⁻¹ = ((gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * g.U_Aᵀ) * L_M := by
      calc g.Zᵀ * Aᵀ * M⁻¹ = (L_M * A * g.Z)ᵀ * L_M := by
              rw [hLM, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = ((gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * g.U_Aᵀ) * L_M := by
              rw [h1, Matrix.transpose_mul]
    rw [hlhs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; ext j; rw [Matrix.mulVec, dotProduct]
    by_cases hj : j.1 < r
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le hj g.hr_m⟩]
      · simp [gsvdSigmaA_apply, hj, Matrix.mulVec, dotProduct]
      · intro k _ hne; simp [gsvdSigmaA_apply, show k.1 ≠ j.1 from fun h ↦ hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [gsvdSigmaA_apply, show ¬ (k.1 = j.1 ∧ k.1 < r) from fun h ↦ hj (h.1 ▸ h.2)]
  rw [mapEstimator_def, hinv]
  have hassoc : (g.Z * Matrix.diagonal (fun j ↦ (d j)⁻¹) * g.Zᵀ) *ᵥ ((Aᵀ * M⁻¹) *ᵥ b) =
      g.Z *ᵥ (Matrix.diagonal (fun j ↦ (d j)⁻¹) *ᵥ ((g.Zᵀ * Aᵀ * M⁻¹) *ᵥ b)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hassoc, hZt_rhs]; ext p; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin n ↦ j.1 < r) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun k _ ↦ Fin.castLE g.hr_n k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective g.hr_n h)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    have hk : (Fin.castLE g.hr_n k).1 < r := k.2
    have hgen : g.genSingularVal (Fin.castLE g.hr_n k) = g.σ k := by
      simp [NormalizedPairGSVD.genSingularVal_def]
    simp only [dite_eq_left hk, hgen, d, Matrix.col_apply,
      show (⟨(Fin.castLE g.hr_n k).1, lt_of_lt_of_le hk g.hr_m⟩ : Fin m) = Fin.castLE g.hr_m k from
        Fin.ext rfl,
      show (⟨(Fin.castLE g.hr_n k).1, hk⟩ : Fin r) = k from Fin.ext rfl]
    field_simp [(g.hσ_pos k).ne', (by positivity : g.σ k ^ 2 + lam ≠ 0)]
  · intro j _ hj; simp [show ¬ j.1 < r by simpa using hj]

/-- Filtered GSVD expansion of `mapEstimator` for `StandardPairGSVD`. -/
theorem StandardPairGSVD.mapEstimator_eq_sum {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (b : Fin m → ℝ) {lam : ℝ} (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (hlam : 0 < lam) :
    mapEstimator A b M N lam = ∑ i : Fin r,
      ((g.genSingularVal (Fin.castLE g.hr_n i) ^ 2 /
          (g.genSingularVal (Fin.castLE g.hr_n i) ^ 2 + lam)) *
        ((g.U_A.col (Fin.castLE g.hr_m i) ⬝ᵥ (L_M *ᵥ b)) / g.σ i)) •
        g.Z.col (Fin.castLE g.hr_n i) := by
  rw [(g.toNormalizedPairGSVD hLN).mapEstimator_eq_sum b hLM hlam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (Fin.castLE g.hr_n i).1 < r := i.2
  have hcol := g.col_toNormalizedPairGSVD_Z hLN (Fin.castLE g.hr_n i)
  rw [dite_eq_left hi, show (⟨(Fin.castLE g.hr_n i).1, hi⟩ : Fin r) = i from Fin.ext rfl] at hcol
  have hUA : (g.toNormalizedPairGSVD hLN).U_A = g.U_A := rfl
  have hσ_eq : (g.toNormalizedPairGSVD hLN).σ i = g.σ i / g.μ i := rfl
  rw [hcol, smul_smul, g.toNormalizedPairGSVD_genSingularVal hLN, hUA, hσ_eq]
  congr 1; field_simp [(g.hσ_pos i).ne', (g.hμ_pos i).ne']

/-- Truncated GSVD (TGSVD) estimator at truncation level `k ≤ r` for `NormalizedPairGSVD`. -/
noncomputable def NormalizedPairGSVD.tgsvdSol {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hk : k ≤ r) (b : Fin m → ℝ) : Fin n → ℝ :=
  ∑ i : Fin k,
    ((g.U_A.col (Fin.castLE (hk.trans g.hr_m) i) ⬝ᵥ (L_M *ᵥ b)) / g.σ (Fin.castLE hk i)) •
      g.Z.col (Fin.castLE (hk.trans g.hr_n) i)
/-- Definitional unfolding of `NormalizedPairGSVD.tgsvdSol`. -/
theorem NormalizedPairGSVD.tgsvdSol_def {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hk : k ≤ r) (b : Fin m → ℝ) :
    g.tgsvdSol hk b = ∑ i : Fin k,
      ((g.U_A.col (Fin.castLE (hk.trans g.hr_m) i) ⬝ᵥ (L_M *ᵥ b)) / g.σ (Fin.castLE hk i)) •
        g.Z.col (Fin.castLE (hk.trans g.hr_n) i) := rfl

/-- Truncated GSVD (TGSVD) estimator at truncation level `k ≤ r` for `StandardPairGSVD`. -/
noncomputable def StandardPairGSVD.tgsvdSol {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hk : k ≤ r) (b : Fin m → ℝ) : Fin n → ℝ :=
  ∑ i : Fin k,
    ((g.U_A.col (Fin.castLE (hk.trans g.hr_m) i) ⬝ᵥ (L_M *ᵥ b)) / g.σ (Fin.castLE hk i)) •
      g.Z.col (Fin.castLE (hk.trans g.hr_n) i)
/-- Definitional unfolding of `StandardPairGSVD.tgsvdSol`. -/
theorem StandardPairGSVD.tgsvdSol_def {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hk : k ≤ r) (b : Fin m → ℝ) :
    g.tgsvdSol hk b = ∑ i : Fin k,
      ((g.U_A.col (Fin.castLE (hk.trans g.hr_m) i) ⬝ᵥ (L_M *ᵥ b)) / g.σ (Fin.castLE hk i)) •
        g.Z.col (Fin.castLE (hk.trans g.hr_n) i) := rfl

/-- Normalization invariance of `tgsvdSol` under `StandardPairGSVD.toNormalizedPairGSVD`. -/
theorem StandardPairGSVD.toNormalizedPairGSVD_tgsvdSol {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hLN : N⁻¹ = L_Nᵀ * L_N) (hk : k ≤ r) (b : Fin m → ℝ) :
    (g.toNormalizedPairGSVD hLN).tgsvdSol hk b = g.tgsvdSol hk b := by
  rw [NormalizedPairGSVD.tgsvdSol_def, StandardPairGSVD.tgsvdSol_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (Fin.castLE (hk.trans g.hr_n) i).1 < r := (Fin.castLE hk i).2
  have hcol := g.col_toNormalizedPairGSVD_Z hLN (Fin.castLE (hk.trans g.hr_n) i)
  rw [dite_eq_left hi,
    show (⟨(Fin.castLE (hk.trans g.hr_n) i).1, hi⟩ : Fin r) = Fin.castLE hk i from Fin.ext rfl]
    at hcol
  have hUA : (g.toNormalizedPairGSVD hLN).U_A = g.U_A := rfl
  have hσ_eq : (g.toNormalizedPairGSVD hLN).σ (Fin.castLE hk i) =
      g.σ (Fin.castLE hk i) / g.μ (Fin.castLE hk i) := rfl
  rw [hcol, smul_smul, hUA, hσ_eq]
  congr 1; field_simp [(g.hσ_pos (Fin.castLE hk i)).ne', (g.hμ_pos (Fin.castLE hk i)).ne']

/-! ### 4. Subspace Projection Regularization (SPR) Variational Framework -/

/-- Set `{x ∈ S | ∀ x' ∈ S, ‖A x - b‖_{M⁻¹} ≤ ‖A x' - b‖_{M⁻¹}}` of `M⁻¹`-weighted least-squares
minimizers over `S ≤ ℝⁿ`. -/
def sprLeastSquaresSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (S : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ S | ∀ x' ∈ S, weightedVecNorm M⁻¹ (A *ᵥ x - b) ≤ weightedVecNorm M⁻¹ (A *ᵥ x' - b)}
/-- Definitional unfolding of `sprLeastSquaresSet`. -/
theorem sprLeastSquaresSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (S : Submodule ℝ (Fin n → ℝ)) :
    sprLeastSquaresSet A b M S =
      {x ∈ S | ∀ x' ∈ S, weightedVecNorm M⁻¹ (A *ᵥ x - b) ≤ weightedVecNorm M⁻¹ (A *ᵥ x' - b)} :=
  rfl
@[simp, grind =] theorem mem_sprLeastSquaresSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {S : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ sprLeastSquaresSet A b M S ↔
      x ∈ S ∧ ∀ x' ∈ S, weightedVecNorm M⁻¹ (A *ᵥ x - b) ≤ weightedVecNorm M⁻¹ (A *ᵥ x' - b) :=
  Iff.rfl

/-- Subspace projection regularization (SPR) optimality predicate on `S ≤ ℝⁿ`. -/
def IsSprSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (S : Submodule ℝ (Fin n → ℝ)) (x_k : Fin n → ℝ) : Prop :=
  x_k ∈ sprLeastSquaresSet A b M S ∧
    ∀ x ∈ sprLeastSquaresSet A b M S, weightedVecNorm N⁻¹ x_k ≤ weightedVecNorm N⁻¹ x
/-- Definitional unfolding of `IsSprSolution`. -/
theorem isSprSolution_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (S : Submodule ℝ (Fin n → ℝ)) (x_k : Fin n → ℝ) :
    IsSprSolution A b M N S x_k ↔ x_k ∈ sprLeastSquaresSet A b M S ∧
      ∀ x ∈ sprLeastSquaresSet A b M S, weightedVecNorm N⁻¹ x_k ≤ weightedVecNorm N⁻¹ x := Iff.rfl
@[simp, grind =] theorem isSprSolution_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {S : Submodule ℝ (Fin n → ℝ)} {x_k : Fin n → ℝ} :
    IsSprSolution A b M N S x_k ↔ x_k ∈ sprLeastSquaresSet A b M S ∧
      ∀ x ∈ sprLeastSquaresSet A b M S, weightedVecNorm N⁻¹ x_k ≤ weightedVecNorm N⁻¹ x := Iff.rfl

/-- Explicit Moore–Penrose pseudoinverse formula for the SPR solution in any `N⁻¹`-orthonormal
basis matrix `W_k` spanning `S` with `M⁻¹ = L_Mᵀ * L_M`. -/
theorem isSprSolution_iff_eq_mulVec_pinv {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {M L_M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {W_k : Matrix (Fin n) (Fin k) ℝ} {S : Submodule ℝ (Fin n → ℝ)}
    (hLM : M⁻¹ = L_Mᵀ * L_M) (hW : IsWeightedOrthonormal N⁻¹ W_k)
    (hS : LinearMap.range W_k.mulVecLin = S) (x_k : Fin n → ℝ) :
    IsSprSolution A b M N S x_k ↔ x_k = W_k *ᵥ ((L_M * A * W_k).pinv *ᵥ (L_M *ᵥ b)) := by
  let C : Matrix (Fin m) (Fin k) ℝ := L_M * A * W_k
  let bE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (L_M *ᵥ b)
  have hmemS : ∀ x, x ∈ S ↔ ∃ y : Fin k → ℝ, W_k *ᵥ y = x := fun x ↦ by
    rw [← hS, LinearMap.mem_range]; rfl
  have hres : ∀ y : Fin k → ℝ,
      weightedVecNorm M⁻¹ (A *ᵥ (W_k *ᵥ y) - b) = ‖C.toEuclideanLin (WithLp.toLp 2 y) - bE‖ := by
    intro y; rw [hLM, weightedVecNorm_transpose_mul_self, Matrix.mulVec_sub]
    congr 1; ext i; simp [C, bE, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hls : ∀ y : Fin k → ℝ,
      W_k *ᵥ y ∈ sprLeastSquaresSet A b M S ↔ C.IsLeastSquaresSol bE (WithLp.toLp 2 y) := by
    intro y; rw [mem_sprLeastSquaresSet_iff, Matrix.isLeastSquaresSol_iff]
    refine ⟨fun ⟨_, hmin⟩ zE ↦ ?_, fun h ↦ ⟨(hmemS _).mpr ⟨y, rfl⟩, fun x' hx' ↦ ?_⟩⟩
    · simpa only [hres, WithLp.toLp_ofLp] using
        hmin (W_k *ᵥ zE.ofLp) ((hmemS _).mpr ⟨zE.ofLp, rfl⟩)
    · obtain ⟨y', rfl⟩ := (hmemS x').mp hx'; simpa only [hres] using h (WithLp.toLp 2 y')
  obtain ⟨y₀E_check, ⟨hy₀_ls, hy₀_min⟩, hy₀_uniq⟩ :=
    Matrix.existsUnique_isLeastSquaresSol_norm_eq C bE
  have hy₀_eq : y₀E_check = C.pinv.toEuclideanLin bE :=
    (hy₀_uniq (C.pinv.toEuclideanLin bE)
      ⟨Matrix.isLeastSquaresSol_pinv C bE, fun _ hz ↦ Matrix.norm_pinv_toEuclideanLin_le hz⟩).symm
  subst hy₀_eq
  let y₀ : Fin k → ℝ := C.pinv *ᵥ (L_M *ᵥ b)
  have hy₀_toLp : WithLp.toLp 2 y₀ = C.pinv.toEuclideanLin bE := by
    ext i; simp [y₀, bE, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  refine ⟨fun ⟨hx_ls, hx_min⟩ ↦ ?_, fun hxeq ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (hmemS x_k).mp hx_ls.1
    have hyE : WithLp.toLp 2 y = C.pinv.toEuclideanLin bE := by
      refine hy₀_uniq (WithLp.toLp 2 y) ⟨(hls y).mp hx_ls, fun zE hzE ↦ ?_⟩
      simpa only [hW.weightedVecNorm_mulVec, WithLp.toLp_ofLp] using
        hx_min (W_k *ᵥ zE.ofLp) ((hls zE.ofLp).mpr (by simpa using hzE))
    rw [WithLp.toLp_injective 2 (hyE.trans hy₀_toLp.symm)]
  · subst hxeq
    refine ⟨(hls y₀).mpr (hy₀_toLp.symm ▸ hy₀_ls), fun x hx ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (hmemS x).mp hx.1
    rw [hW.weightedVecNorm_mulVec, hW.weightedVecNorm_mulVec, hy₀_toLp]
    exact hy₀_min (WithLp.toLp 2 y) ((hls y).mp hx)

/-- Every subspace `S ≤ ℝⁿ` admits a `W`-orthonormal basis matrix `W_k` spanning `S` under
`W.PosDef`. -/
theorem exists_isWeightedOrthonormal_range_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (S : Submodule ℝ (Fin n → ℝ)) :
    ∃ (k : ℕ) (W_k : Matrix (Fin n) (Fin k) ℝ),
      IsWeightedOrthonormal W W_k ∧ LinearMap.range W_k.mulVecLin = S := by
  obtain ⟨L, -, hL_unit, hW_eq⟩ := exists_cholesky_inv hW.inv
  rw [Matrix.nonsing_inv_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit)] at hW_eq
  let e := whitenEquiv L hL_unit
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := S.map e.toLinearMap
  let k := Module.finrank ℝ S'
  let bS : OrthonormalBasis (Fin k) ℝ S' := stdOrthonormalBasis ℝ S'
  let W_k : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of fun p j ↦ e.symm (bS j : EuclideanSpace ℝ (Fin n)) p
  have hcol_e : ∀ j : Fin k,
      WithLp.toLp 2 (L *ᵥ W_k.col j) = (bS j : EuclideanSpace ℝ (Fin n)) := fun j ↦ by
    have hcol : W_k.col j = e.symm (bS j : EuclideanSpace ℝ (Fin n)) := by ext p; rfl
    rw [hcol, ← whitenEquiv_apply L hL_unit, e.apply_symm_apply]
  refine ⟨k, W_k, isWeightedOrthonormal_iff_weightedInner_col.mpr fun i j ↦ ?_, ?_⟩
  · rw [hW_eq, weightedInner_transpose_mul_self, hcol_e i, hcol_e j, ← Submodule.coe_inner,
      orthonormal_iff_ite.mp bS.orthonormal i j]
  · apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hexp : W_k.mulVecLin y = ∑ j : Fin k, y j • W_k.col j := by
        ext p; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hexp]
      refine Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S (y j) ?_
      obtain ⟨x, hxS, hxe⟩ := (bS j).2
      have hcol : W_k.col j = x := by
        calc W_k.col j = e.symm (bS j : EuclideanSpace ℝ (Fin n)) := by ext p; rfl
          _ = e.symm (e x) := by rw [← hxe]; rfl
          _ = x := e.symm_apply_apply x
      exact hcol ▸ hxS
    · intro x hx
      let u : S' := ⟨e x, ⟨x, hx, rfl⟩⟩
      let y : Fin k → ℝ := bS.repr u
      refine ⟨y, ?_⟩
      have hsum_E : ∑ j : Fin k, y j • (bS j : EuclideanSpace ℝ (Fin n)) = e x := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (bS.sum_repr u)
      calc W_k.mulVecLin y
          = ∑ j : Fin k, y j • e.symm (bS j : EuclideanSpace ℝ (Fin n)) := by
              ext p; simp [W_k, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        _ = e.symm (∑ j : Fin k, y j • (bS j : EuclideanSpace ℝ (Fin n))) := by
              rw [map_sum]; simp only [map_smul]
        _ = x := by rw [hsum_E, e.symm_apply_apply]

/-- Unconditional existence and uniqueness of the SPR solution on every subspace `S ≤ ℝⁿ`. -/
theorem existsUnique_isSprSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (S : Submodule ℝ (Fin n → ℝ)) :
    ∃! x_k : Fin n → ℝ, IsSprSolution A b M N S x_k := by
  obtain ⟨L_M, -, -, hLM⟩ := exists_cholesky_inv hM
  obtain ⟨k, W_k, hW, hS⟩ := exists_isWeightedOrthonormal_range_eq hN.inv S
  exact ⟨W_k *ᵥ ((L_M * A * W_k).pinv *ᵥ (L_M *ᵥ b)),
    (isSprSolution_iff_eq_mulVec_pinv A b hLM hW hS _).mpr rfl,
    fun x hx ↦ (isSprSolution_iff_eq_mulVec_pinv A b hLM hW hS x).mp hx⟩

/-- For `NormalizedPairGSVD` and `k ≤ r`, `g.tgsvdSol hk b` is an SPR solution on `span(Z_k)`. -/
theorem NormalizedPairGSVD.isSprSolution_tgsvdSol {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hk : k ≤ r) (b : Fin m → ℝ) (hLM : M⁻¹ = L_Mᵀ * L_M) :
    IsSprSolution A b M N (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin)
      (g.tgsvdSol hk b) := by
  let Z_k := firstCols (hk.trans g.hr_n) g.Z
  let U_k := firstCols (hk.trans g.hr_m) g.U_A
  let σ_k : Fin k → ℝ := fun j ↦ g.σ (Fin.castLE hk j)
  have hZk_orth : IsWeightedOrthonormal N⁻¹ Z_k := by
    rw [isWeightedOrthonormal_iff]; ext i j
    have hentry : (g.Zᵀ * N⁻¹ * g.Z) (Fin.castLE (hk.trans g.hr_n) i)
        (Fin.castLE (hk.trans g.hr_n) j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE (hk.trans g.hr_n) i)
          (Fin.castLE (hk.trans g.hr_n) j) := by rw [g.hZ_orth]
    rw [Matrix.one_apply] at hentry ⊢
    simpa [Z_k, firstCols_def, Matrix.mul_apply,
      (Fin.castLE_injective (hk.trans g.hr_n)).eq_iff] using hentry
  have hUk_orth : U_kᵀ * U_k = 1 := by
    ext i j
    have hentry : (g.U_Aᵀ * g.U_A) (Fin.castLE (hk.trans g.hr_m) i)
        (Fin.castLE (hk.trans g.hr_m) j) =
        (1 : Matrix (Fin m) (Fin m) ℝ) (Fin.castLE (hk.trans g.hr_m) i)
          (Fin.castLE (hk.trans g.hr_m) j) := by rw [g.hU_A]
    rw [Matrix.one_apply] at hentry ⊢
    simpa [U_k, firstCols_def, Matrix.mul_apply,
      (Fin.castLE_injective (hk.trans g.hr_m)).eq_iff] using hentry
  have hLAZk : L_M * A * Z_k = U_k * Matrix.diagonal σ_k := by
    have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
    have hLAZ : L_M * A * g.Z = g.U_A * gsvdSigmaA m n r g.hr_m g.hr_n g.σ :=
      (congrArg (· * g.Z) g.hLA).trans
        (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g.Z hZ_det, Matrix.mul_one])
    ext p j
    have hentry := congrArg (fun X ↦ X p (Fin.castLE (hk.trans g.hr_n) j)) hLAZ
    have hprod : (L_M * A * Z_k) p j = (L_M * A * g.Z) p (Fin.castLE (hk.trans g.hr_n) j) := by
      simp [Z_k, Matrix.mul_apply]
    rw [hprod, hentry, Matrix.mul_apply, Matrix.mul_diagonal]
    have hj : (Fin.castLE (hk.trans g.hr_n) j).1 < r := (Fin.castLE hk j).2
    rw [Finset.sum_eq_single (Fin.castLE (hk.trans g.hr_m) j)]
    · rw [gsvdSigmaA_apply, dite_eq_left ⟨rfl, hj⟩]; rfl
    · intro q _ hne
      have hh : ¬ (q.1 = (Fin.castLE (hk.trans g.hr_n) j).1 ∧ q.1 < r) :=
        fun h ↦ hne (Fin.ext h.1)
      rw [gsvdSigmaA_apply, dite_eq_right hh, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let G : Matrix (Fin k) (Fin m) ℝ := Matrix.diagonal (fun j ↦ (σ_k j)⁻¹) * U_kᵀ
  have hGC : G * (U_k * Matrix.diagonal σ_k) = 1 := by
    calc Matrix.diagonal (fun j ↦ (σ_k j)⁻¹) * U_kᵀ * (U_k * Matrix.diagonal σ_k)
        = Matrix.diagonal (fun j ↦ (σ_k j)⁻¹) * (U_kᵀ * U_k) * Matrix.diagonal σ_k := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hUk_orth, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; ext j; exact inv_mul_cancel₀ (g.hσ_pos (Fin.castLE hk j)).ne'
  have hCG : (U_k * Matrix.diagonal σ_k) * G = U_k * U_kᵀ := by
    have hdiag : Matrix.diagonal σ_k * Matrix.diagonal (fun j ↦ (σ_k j)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext j; exact mul_inv_cancel₀ (g.hσ_pos (Fin.castLE hk j)).ne'
    calc (U_k * Matrix.diagonal σ_k) * (Matrix.diagonal (fun j ↦ (σ_k j)⁻¹) * U_kᵀ)
        = U_k * (Matrix.diagonal σ_k * Matrix.diagonal (fun j ↦ (σ_k j)⁻¹)) * U_kᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U_k * U_kᵀ := by rw [hdiag, Matrix.mul_one]
  have hpinv : (L_M * A * Z_k).pinv = G := by
    rw [hLAZk, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨by rw [Matrix.mul_assoc, hGC, Matrix.mul_one], by rw [hGC, Matrix.one_mul], ?_, ?_⟩
    · rw [hCG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · rw [hGC]; exact Matrix.isHermitian_one
  rw [isSprSolution_iff_eq_mulVec_pinv A b hLM hZk_orth rfl, hpinv,
    NormalizedPairGSVD.tgsvdSol_def]
  have hGv : G *ᵥ (L_M *ᵥ b) = fun j : Fin k ↦
      (g.σ (Fin.castLE hk j))⁻¹ *
        (g.U_A.col (Fin.castLE (hk.trans g.hr_m) j) ⬝ᵥ (L_M *ᵥ b)) := by
    ext j; change ((Matrix.diagonal (fun i ↦ (σ_k i)⁻¹) * U_kᵀ) *ᵥ (L_M *ᵥ b)) j = _
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]; simp [U_k, σ_k, Matrix.mulVec, dotProduct]
  rw [hGv]; ext p; rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Z_k, firstCols_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]; ring

/-- Uniqueness on `span(Z_k)`: any SPR solution for `NormalizedPairGSVD` equals `g.tgsvdSol`. -/
theorem NormalizedPairGSVD.eq_tgsvdSol_of_isSprSolution {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hk : k ≤ r) {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hLM : M⁻¹ = L_Mᵀ * L_M)
    (hx : IsSprSolution A b M N (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) x) :
    x = g.tgsvdSol hk b := by
  have hZk_orth : IsWeightedOrthonormal N⁻¹ (firstCols (hk.trans g.hr_n) g.Z) := by
    rw [isWeightedOrthonormal_iff]; ext i j
    have hentry : (g.Zᵀ * N⁻¹ * g.Z) (Fin.castLE (hk.trans g.hr_n) i)
        (Fin.castLE (hk.trans g.hr_n) j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE (hk.trans g.hr_n) i)
          (Fin.castLE (hk.trans g.hr_n) j) := by rw [g.hZ_orth]
    rw [Matrix.one_apply] at hentry ⊢
    simpa [firstCols_def, Matrix.mul_apply,
      (Fin.castLE_injective (hk.trans g.hr_n)).eq_iff] using hentry
  exact ((isSprSolution_iff_eq_mulVec_pinv A b hLM hZk_orth rfl x).mp hx).trans
    ((isSprSolution_iff_eq_mulVec_pinv A b hLM hZk_orth rfl (g.tgsvdSol hk b)).mp
      (g.isSprSolution_tgsvdSol hk b hLM)).symm

private lemma StandardPairGSVD.range_firstCols_toNormalizedPairGSVD {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hLN : N⁻¹ = L_Nᵀ * L_N) (hk : k ≤ r) :
    LinearMap.range (firstCols (hk.trans (g.toNormalizedPairGSVD hLN).hr_n)
        (g.toNormalizedPairGSVD hLN).Z).mulVecLin =
      LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin := by
  let Dk : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun j ↦ g.μ (Fin.castLE hk j)
  let Dk_inv : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun j ↦ (g.μ (Fin.castLE hk j))⁻¹
  have hrel : firstCols (hk.trans (g.toNormalizedPairGSVD hLN).hr_n)
      (g.toNormalizedPairGSVD hLN).Z = firstCols (hk.trans g.hr_n) g.Z * Dk_inv := by
    ext p j
    have hcol := congrFun (g.col_toNormalizedPairGSVD_Z hLN (Fin.castLE (hk.trans g.hr_n) j)) p
    have hj : (Fin.castLE (hk.trans g.hr_n) j).1 < r := (Fin.castLE hk j).2
    rw [dite_eq_left hj,
      show (⟨(Fin.castLE (hk.trans g.hr_n) j).1, hj⟩ : Fin r) = Fin.castLE hk j from Fin.ext rfl]
      at hcol
    simpa only [firstCols_apply, Dk_inv, Matrix.mul_diagonal, Matrix.col_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hcol
  have hrel' : firstCols (hk.trans g.hr_n) g.Z =
      firstCols (hk.trans (g.toNormalizedPairGSVD hLN).hr_n)
        (g.toNormalizedPairGSVD hLN).Z * Dk := by
    rw [hrel, Matrix.mul_assoc]
    have hmul : Dk_inv * Dk = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext j; exact inv_mul_cancel₀ (g.hμ_pos (Fin.castLE hk j)).ne'
    rw [hmul, Matrix.mul_one]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩; exact ⟨Dk_inv *ᵥ y, by simp [hrel, Matrix.mulVec_mulVec]⟩
  · rintro _ ⟨y, rfl⟩; exact ⟨Dk *ᵥ y, by simp [hrel', Matrix.mulVec_mulVec]⟩

/-- For `StandardPairGSVD` and `k ≤ r`, `g.tgsvdSol hk b` is an SPR solution on `span(Z_k)`. -/
theorem StandardPairGSVD.isSprSolution_tgsvdSol {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hk : k ≤ r) (b : Fin m → ℝ) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N) :
    IsSprSolution A b M N (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin)
      (g.tgsvdSol hk b) := by
  have h := (g.toNormalizedPairGSVD hLN).isSprSolution_tgsvdSol hk b hLM
  rwa [g.range_firstCols_toNormalizedPairGSVD hLN hk,
    g.toNormalizedPairGSVD_tgsvdSol hLN hk b] at h

/-- Uniqueness on `span(Z_k)`: any SPR solution for `StandardPairGSVD` equals `g.tgsvdSol`. -/
theorem StandardPairGSVD.eq_tgsvdSol_of_isSprSolution {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : StandardPairGSVD A L_M L_N r)
    (hk : k ≤ r) {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (hx : IsSprSolution A b M N (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) x) :
    x = g.tgsvdSol hk b := by
  rw [← g.toNormalizedPairGSVD_tgsvdSol hLN hk b]
  refine (g.toNormalizedPairGSVD hLN).eq_tgsvdSol_of_isSprSolution hk hLM ?_
  rwa [g.range_firstCols_toNormalizedPairGSVD hLN hk]

end Papers.arxiv_2310_18618
