module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Sorochan Armstrong, José Carlos Pérez-Girón, José Camacho, and Regino Zamora,
"A direct solution to the interpolative inverse non-uniform fast Fourier transform (i-iNFFT)
problem for spectral analyses of non-equidistant time-series data" (2023; arXiv:2310.15310v3,
updated 2024-02-27), https://arxiv.org/abs/2310.15310. Original paper copyright (c) 2023-2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2310_15310.Kernels
public import Papers.arxiv_2310_15310.Transforms

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

/-!
# Regularized Least-Squares iNFFT Optimization, Searle & Kailath Identities (§§4.1–4.2)

This module formalizes Sections 4.1–4.2 of `arXiv:2310.15310v3` (`main.tex`):

1. **Quadratic objective and expansion (Section 4.1, Eqs. (41)–(43))**:
   `infftObjective`, `infftObjectiveComplex`, `infftObjectiveComplex_eq_ofReal_infftObjective`,
   the exact complex quadratic expansion `infftObjectiveComplex_eq_quad`, and its real-part
   counterpart `infftObjective_eq_quad`.
2. **Real Fréchet calculus, Hessian strict convexity, and global optimality (Section 4.1,
   Eqs. (44)–(52); Section 4.2, Eqs. (59)–(61))**: `infftGradCLM`, `hasFDerivAt_infftObjective`,
   `fderiv_infftObjective_eq`, `fderiv_infftObjective_eq_zero_iff`, unconditional positive
   definiteness and invertibility `posDef_inv_add_self_mul_conjTranspose` /
   `isUnit_inv_add_self_mul_conjTranspose` for any `W.PosDef` and any `A`,
   `fderiv_infftObjective_eq_zero_iff_eq_inv`, the continuous bilinear Hessian `infftHessianCLM`,
   second derivative `hasFDerivAt_fderiv_infftObjective`, `fderiv_fderiv_infftObjective_eq`,
   strict positivity `infftHessianCLM_pos`, quadratic excess `infftObjective_sub_min`, and global
   uniqueness `isLeast_infftObjective` / `infftObjective_eq_min_iff`.
3. **Equispaced Searle push-through (Section 4.1.1, Eqs. (53)–(54))**:
   `posDef_smul_add_one`, `isUnit_smul_add_one`, `searle_inv_add_smul_one_eq_mul_inv`,
   `searle_inv_add_smul_one_eq_inv_mul` (connected via `Matrix.one_add_mul_inv_mul_eq`), the DFT
   specialization `equispaced_infft_sol_eq_searle`, and diagonal-weight coordinate form
   `equispaced_infft_sol_diagonal_apply`.
4. **Non-equispaced Kailath/Woodbury & complex Hermitian PSD `LDLᴴ` / `LU` (Section 4.1.2,
   Eqs. (55)–(58))**: `kailath_identity`, `kailath_identity_of_isUnit`, canonical complex
   Hermitian semidefinite `LDLᴴ` factorization `IsComplexSemidefLDLT` and existence
   `exists_isComplexSemidefLDLT`, unpivoted `LU` decomposition
   `exists_unitLower_mul_upper_eq_self_mul_conjTranspose` (and canonical factors
   `nonEquispacedLower` / `nonEquispacedUpper`), unconditional invertibility
   `isUnit_one_add_mul_mul_of_posSemidef` / `isUnit_one_add_mul_self_mul_conjTranspose` for any
   positive-semidefinite (even singular) `W`, the stabilized Kailath identity
   `stabilized_kailath_eq`, the positive-definite Kailath formula `posDef_inv_add_lu_eq_kailath` /
   `nonEquispaced_infft_sol_eq_kailath`, and the regularized normal equation
   `stabilized_kailath_mulVec_normal_eq`.
5. **Concrete `2 × 2` witnesses**:
   non-equispaced `ndftTypeIMatrix 1 2 ![0, 1 / 3]` with Sobolev weights `sobolevTrigWeight`,
   equispaced `dftMatrix 1 1` with Fejér weights `modifiedFejerWeight`, and a singular-weight
   stabilized Kailath witness.

## Main declarations

- `Papers.arxiv_2310_15310.infftObjective`, `Papers.arxiv_2310_15310.infftObjective_def`,
  `Papers.arxiv_2310_15310.infftObjective_zero_y_zero`,
  `Papers.arxiv_2310_15310.infftObjective_nonneg`,
  `Papers.arxiv_2310_15310.infftObjective_eq_toEuclideanLin`,
  `Papers.arxiv_2310_15310.infftObjectiveComplex`,
  `Papers.arxiv_2310_15310.infftObjectiveComplex_eq_ofReal_infftObjective`,
  `Papers.arxiv_2310_15310.infftObjectiveComplex_eq_quad`,
  `Papers.arxiv_2310_15310.infftObjective_eq_quad`,
  `Papers.arxiv_2310_15310.infftObjective_eq_re_quad`.
- `Papers.arxiv_2310_15310.infftGradCLM`, `Papers.arxiv_2310_15310.hasFDerivAt_infftObjective`,
  `Papers.arxiv_2310_15310.fderiv_infftObjective_eq`,
  `Papers.arxiv_2310_15310.fderiv_infftObjective_eq_zero_iff`,
  `Papers.arxiv_2310_15310.posDef_inv_add_self_mul_conjTranspose`,
  `Papers.arxiv_2310_15310.isUnit_inv_add_self_mul_conjTranspose`,
  `Papers.arxiv_2310_15310.fderiv_infftObjective_eq_zero_iff_eq_inv`,
  `Papers.arxiv_2310_15310.infftHessianCLM`,
  `Papers.arxiv_2310_15310.hasFDerivAt_fderiv_infftObjective`,
  `Papers.arxiv_2310_15310.fderiv_fderiv_infftObjective_eq`,
  `Papers.arxiv_2310_15310.infftHessianCLM_pos`, `Papers.arxiv_2310_15310.infftObjective_sub_min`,
  `Papers.arxiv_2310_15310.isLeast_infftObjective`,
  `Papers.arxiv_2310_15310.infftObjective_eq_min_iff`,
  `Papers.arxiv_2310_15310.existsUnique_isLeast_infftObjective`.
- `Papers.arxiv_2310_15310.posDef_smul_add_one`, `Papers.arxiv_2310_15310.isUnit_smul_add_one`,
  `Papers.arxiv_2310_15310.searle_inv_add_smul_one_eq_mul_inv`,
  `Papers.arxiv_2310_15310.searle_inv_add_smul_one_eq_inv_mul`,
  `Papers.arxiv_2310_15310.searle_inv_add_smul_one_eq_factor_inv`,
  `Papers.arxiv_2310_15310.equispaced_infft_sol_eq_searle`,
  `Papers.arxiv_2310_15310.isLeast_infftObjective_equispaced_searle`,
  `Papers.arxiv_2310_15310.equispaced_infft_sol_diagonal_apply`.
- `Papers.arxiv_2310_15310.kailath_identity`, `Papers.arxiv_2310_15310.kailath_identity_of_isUnit`,
  `Papers.arxiv_2310_15310.IsComplexSemidefLDLT`,
  `Papers.arxiv_2310_15310.exists_isComplexSemidefLDLT`,
  `Papers.arxiv_2310_15310.exists_unitLower_mul_upper_eq_of_posSemidef`,
  `Papers.arxiv_2310_15310.exists_unitLower_mul_upper_eq_self_mul_conjTranspose`,
  `Papers.arxiv_2310_15310.nonEquispacedLower`, `Papers.arxiv_2310_15310.nonEquispacedUpper`,
  `Papers.arxiv_2310_15310.nonEquispacedLower_nonEquispacedUpper_spec`,
  `Papers.arxiv_2310_15310.isUnit_one_add_mul_self_mul_conjTranspose`,
  `Papers.arxiv_2310_15310.isUnit_one_add_mul_mul_of_posSemidef`,
  `Papers.arxiv_2310_15310.stabilized_kailath_eq`,
  `Papers.arxiv_2310_15310.posDef_inv_add_lu_eq_kailath`,
  `Papers.arxiv_2310_15310.nonEquispaced_infft_sol_eq_kailath`,
  `Papers.arxiv_2310_15310.stabilized_kailath_mulVec_normal_eq`.
- `Papers.arxiv_2310_15310.nonEquispaced_two_by_two_sobolev_witness`,
  `Papers.arxiv_2310_15310.equispaced_two_by_two_fejer_witness`,
  `Papers.arxiv_2310_15310.singular_weight_kailath_witness`.

## Source correspondence

- `main.tex` (`arXiv:2310.15310v3`):
  - Section 4.1, Eqs. (41)–(43): `infftObjective`, `infftObjectiveComplex`,
    `infftObjectiveComplex_eq_ofReal_infftObjective`, `infftObjectiveComplex_eq_quad`,
    `infftObjective_eq_quad`, `infftObjective_eq_re_quad`.
  - Section 4.1, Eqs. (44)–(52): `infftGradCLM`, `hasFDerivAt_infftObjective`,
    `fderiv_infftObjective_eq_zero_iff`, `posDef_inv_add_self_mul_conjTranspose`,
    `isUnit_inv_add_self_mul_conjTranspose`, `fderiv_infftObjective_eq_zero_iff_eq_inv`,
    `infftObjective_sub_min`, `isLeast_infftObjective`, `infftObjective_eq_min_iff`.
  - Section 4.1.1, Eqs. (53)–(54): `posDef_smul_add_one`, `isUnit_smul_add_one`,
    `searle_inv_add_smul_one_eq_mul_inv`, `searle_inv_add_smul_one_eq_inv_mul`,
    `searle_inv_add_smul_one_eq_factor_inv`, `equispaced_infft_sol_eq_searle`,
    `isLeast_infftObjective_equispaced_searle`, `equispaced_infft_sol_diagonal_apply`.
  - Section 4.1.2, Eqs. (55)–(58): `kailath_identity`, `kailath_identity_of_isUnit`,
    `IsComplexSemidefLDLT`, `exists_isComplexSemidefLDLT`,
    `exists_unitLower_mul_upper_eq_self_mul_conjTranspose`, `nonEquispacedLower`,
    `nonEquispacedUpper`, `nonEquispacedLower_nonEquispacedUpper_spec`,
    `isUnit_one_add_mul_mul_of_posSemidef`, `stabilized_kailath_eq`,
    `posDef_inv_add_lu_eq_kailath`, `nonEquispaced_infft_sol_eq_kailath`,
    `stabilized_kailath_mulVec_normal_eq`.
  - Section 4.2, Eqs. (59)–(61): `infftHessianCLM`, `hasFDerivAt_fderiv_infftObjective`,
    `fderiv_fderiv_infftObjective_eq`, `infftHessianCLM_pos`,
    `posDef_inv_add_self_mul_conjTranspose`.

## Formalization notes

- Section 1.1 defines `||x||_{W_k^{-1}} := x^H W_k^{-1} x` (already quadratic, consistent with
  Eqs. (41)–(42)), while Eq. (41) uses the Frobenius subscript `F` on the vector `ℓ²` norm
  `||A^H h_k - f(x_j)||_F^2`.
- In Section 4.1, Eq. (43) writes `-2 f(x_j)^H A^H h_k` for `-2 Re(f(x_j)^H A^H h_k)`, Eq. (44)
  adds column `W_k^{-1} h_k` to row `h_k^H W_k^{-1}`, Eq. (46) swaps `A A^H` into `A^H A`,
  Eqs. (47)–(48) assign `A f(x_j)` to both cross-terms, and Eqs. (52)–(54) use fraction notation
  for matrix solves with Eq. (54) labeling the solution `\nabla h_k`. Formally, the objective has
  real Fréchet gradient `v ↦ 2 * Re ⟪(W⁻¹ + A * Aᴴ) fhat - A y, v⟫_ℂ`.
- In Section 4.1.2, Eq. (57) correctly includes `U W_k` via Eq. (55), while substituting
  `X = W_k^{-1}` requires invertible `W_k` despite boundary weights vanishing at `±N/2`, and
  Eq. (58) places the column vector `A f(x_j)` on the left of the `N × N` matrix. The stabilized
  identity `(1 + W (A Aᴴ))⁻¹ W = W - W L (1 + U W L)⁻¹ U W` (`stabilized_kailath_eq`) holds for
  every positive-semidefinite `W`, including singular weights, with left matrix-vector action.
- In Section 4.2, Eq. (61) writes `\nabla^2 h_k = A A^H W_k + I_N`, dropping the factor `2` and
  multiplying by `W_k` (which differs from the true real Fréchet Hessian and is not Hermitian in
  general unless `A A^H` and `W_k` commute). Formally, `W⁻¹ + A Aᴴ` is unconditionally strictly
  positive definite for every `W.PosDef` and every `A`, without requiring `rank(A) = N` or
  commutativity.
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2310_15310

/-! ### 1. Quadratic Objective and Expansion (Section 4.1, Eqs. (41)–(43)) -/

section Objective

private lemma dotProduct_star_self_eq_ofReal_norm_sq {M : Type*} [Fintype M] (u : M → ℂ) :
    star u ⬝ᵥ u = ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star u ⬝ᵥ u = ⟪WithLp.toLp 2 u, WithLp.toLp 2 u⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_pow]

private lemma hermitian_dotProduct_mulVec_eq_ofReal_re {N : Type*} [Fintype N]
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (x : N → ℂ) :
    star x ⬝ᵥ (H *ᵥ x) = ((RCLike.re (star x ⬝ᵥ (H *ᵥ x)) : ℝ) : ℂ) := by
  have hconj : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    calc star (star x ⬝ᵥ (H *ᵥ x))
        = star (H *ᵥ x) ⬝ᵥ x := (Matrix.star_dotProduct (H *ᵥ x) x).symm
      _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
      _ = (star x ᵥ* H) ⬝ᵥ x := by rw [hH.eq]
      _ = star x ⬝ᵥ (H *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Unconstrained regularized least-squares iNFFT objective (Section 4.1, Eqs. (41)–(42)):
`weightedSpectralEnergy W fhat + ‖WithLp.toLp 2 (Aᴴ *ᵥ fhat - y)‖ ^ 2`. -/
noncomputable def infftObjective {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) : ℝ :=
  weightedSpectralEnergy W fhat + ‖WithLp.toLp 2 (Aᴴ *ᵥ fhat - y)‖ ^ 2

/-- Definitional formula for `infftObjective`. -/
theorem infftObjective_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    infftObjective W A y fhat =
      weightedSpectralEnergy W fhat + ‖WithLp.toLp 2 (Aᴴ *ᵥ fhat - y)‖ ^ 2 := rfl

/-- Evaluating `infftObjective` at zero observation `y = 0` and zero spectrum `fhat = 0`
gives `0`. -/
@[simp, grind =]
theorem infftObjective_zero_y_zero {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) :
    infftObjective W A 0 0 = 0 := by
  simp [infftObjective_def]

/-- For positive-semidefinite `W`, `infftObjective W A y fhat` is always nonnegative. -/
theorem infftObjective_nonneg {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosSemidef) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    0 ≤ infftObjective W A y fhat :=
  add_nonneg (weightedSpectralEnergy_nonneg hW fhat) (sq_nonneg _)

/-- Euclidean linear-map representation of `infftObjective`. -/
theorem infftObjective_eq_toEuclideanLin {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    infftObjective W A y fhat =
      RCLike.re ⟪WithLp.toLp 2 fhat, (W⁻¹).toEuclideanLin (WithLp.toLp 2 fhat)⟫_ℂ +
        ‖Aᴴ.toEuclideanLin (WithLp.toLp 2 fhat) - WithLp.toLp 2 y‖ ^ 2 := by
  rw [infftObjective_def, weightedSpectralEnergy_def]
  have h1 : star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat) =
      ⟪WithLp.toLp 2 fhat, (W⁻¹).toEuclideanLin (WithLp.toLp 2 fhat)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h1]
  congr 2

/-- Complex-valued quadratic expression corresponding to Section 4.1, Eq. (42):
`star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat) + star (Aᴴ *ᵥ fhat - y) ⬝ᵥ (Aᴴ *ᵥ fhat - y)`. -/
noncomputable def infftObjectiveComplex {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) : ℂ :=
  star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat) + star (Aᴴ *ᵥ fhat - y) ⬝ᵥ (Aᴴ *ᵥ fhat - y)

/-- Definitional formula for `infftObjectiveComplex`. -/
theorem infftObjectiveComplex_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    infftObjectiveComplex W A y fhat =
      star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat) + star (Aᴴ *ᵥ fhat - y) ⬝ᵥ (Aᴴ *ᵥ fhat - y) := rfl

/-- Evaluating `infftObjectiveComplex` at `y = 0` and `fhat = 0` yields `0`. -/
@[simp, grind =]
theorem infftObjectiveComplex_zero_y_zero {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) :
    infftObjectiveComplex W A 0 0 = 0 := by
  simp [infftObjectiveComplex_def]

/-- When `W` is Hermitian, `infftObjectiveComplex W A y fhat` equals the real objective cast to
`ℂ`. -/
theorem infftObjectiveComplex_eq_ofReal_infftObjective {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ)
    (y : M → ℂ) (fhat : N → ℂ) :
    infftObjectiveComplex W A y fhat = (infftObjective W A y fhat : ℂ) := by
  conv_lhs =>
    rw [infftObjectiveComplex_def, hermitian_dotProduct_mulVec_eq_ofReal_re hW.inv fhat,
      dotProduct_star_self_eq_ofReal_norm_sq (Aᴴ *ᵥ fhat - y)]
  rw [infftObjective_def, weightedSpectralEnergy_def, Complex.ofReal_add]

/-- Exact unpacked polynomial expansion (Section 4.1, Eq. (43)) of `infftObjectiveComplex`. -/
theorem infftObjectiveComplex_eq_quad {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    infftObjectiveComplex W A y fhat =
      star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat) + star fhat ⬝ᵥ ((A * Aᴴ) *ᵥ fhat) -
        star fhat ⬝ᵥ (A *ᵥ y) - star y ⬝ᵥ (Aᴴ *ᵥ fhat) + star y ⬝ᵥ y := by
  rw [infftObjectiveComplex_def, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  have h1 : star (Aᴴ *ᵥ fhat) ⬝ᵥ (Aᴴ *ᵥ fhat) = star fhat ⬝ᵥ ((A * Aᴴ) *ᵥ fhat) := by
    calc star (Aᴴ *ᵥ fhat) ⬝ᵥ (Aᴴ *ᵥ fhat)
        = (star fhat ᵥ* A) ⬝ᵥ (Aᴴ *ᵥ fhat) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = star fhat ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ fhat)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star fhat ⬝ᵥ ((A * Aᴴ) *ᵥ fhat) := by rw [Matrix.mulVec_mulVec]
  have h2 : star (Aᴴ *ᵥ fhat) ⬝ᵥ y = star fhat ⬝ᵥ (A *ᵥ y) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.dotProduct_mulVec _ _ _).symm
  rw [h1, h2]
  ring

/-- Real-part quadratic expansion (Section 4.1, Eq. (43)) of `infftObjective` for Hermitian `W`. -/
theorem infftObjective_eq_quad {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    infftObjective W A y fhat =
      RCLike.re (star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat) + star fhat ⬝ᵥ ((A * Aᴴ) *ᵥ fhat) -
        star fhat ⬝ᵥ (A *ᵥ y) - star y ⬝ᵥ (Aᴴ *ᵥ fhat) + star y ⬝ᵥ y) := by
  have h := congrArg RCLike.re (infftObjectiveComplex_eq_ofReal_infftObjective hW A y fhat)
  rw [infftObjectiveComplex_eq_quad] at h
  simpa using h.symm

/-- Simplified real-part quadratic expansion (Section 4.1, Eq. (43)) combining conjugate cross terms
into `-2 * Re (star fhat ⬝ᵥ (A *ᵥ y))`. -/
theorem infftObjective_eq_re_quad {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    infftObjective W A y fhat =
      RCLike.re (star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat)) +
        RCLike.re (star fhat ⬝ᵥ ((A * Aᴴ) *ᵥ fhat)) -
        2 * RCLike.re (star fhat ⬝ᵥ (A *ᵥ y)) + ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [infftObjective_eq_quad hW]
  have hyf : RCLike.re (star y ⬝ᵥ (Aᴴ *ᵥ fhat)) = RCLike.re (star fhat ⬝ᵥ (A *ᵥ y)) := by
    have h1 : star y ⬝ᵥ (Aᴴ *ᵥ fhat) = star (star fhat ⬝ᵥ (A *ᵥ y)) := by
      calc star y ⬝ᵥ (Aᴴ *ᵥ fhat)
          = (star y ᵥ* Aᴴ) ⬝ᵥ fhat := Matrix.dotProduct_mulVec _ _ _
        _ = star (A *ᵥ y) ⬝ᵥ fhat := by rw [← Matrix.star_mulVec]
        _ = star (star fhat ⬝ᵥ (A *ᵥ y)) := Matrix.star_dotProduct (A *ᵥ y) fhat
    rw [h1]
    simp
  have hyy : RCLike.re (star y ⬝ᵥ y) = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [dotProduct_star_self_eq_ofReal_norm_sq, RCLike.re_eq_complex_re, Complex.ofReal_re]
  simp only [map_add, map_sub, hyf, hyy]
  ring

end Objective

/-! ### 2. Real Fréchet Calculus, Gradient, Hessian, and Global Optimality (§§4.1–4.2) -/

section CalculusAndOptimality

private lemma re_inner_conjTranspose_mulVec {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix N M ℂ) (u : M → ℂ) (v : N → ℂ) :
    RCLike.re ⟪WithLp.toLp 2 u, WithLp.toLp 2 (Aᴴ *ᵥ v)⟫_ℂ =
      RCLike.re ⟪WithLp.toLp 2 (A *ᵥ u), WithLp.toLp 2 v⟫_ℂ := by
  have h : ⟪WithLp.toLp 2 u, WithLp.toLp 2 (Aᴴ *ᵥ v)⟫_ℂ =
      ⟪WithLp.toLp 2 (A *ᵥ u), WithLp.toLp 2 v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm v]
    change star u ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [h]

private lemma inner_hermitian_mulVec {N : Type*} [Fintype N] {H : Matrix N N ℂ}
    (hH : H.IsHermitian) (x v : EuclideanSpace ℂ N) :
    ⟪x, WithLp.toLp 2 (H *ᵥ v.ofLp)⟫_ℂ = ⟪WithLp.toLp 2 (H *ᵥ x.ofLp), v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm v.ofLp, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hH.eq]

/-- Continuous `ℝ`-linear gradient functional of `infftObjective W A y` at `fhat`, given by
`v ↦ 2 * Re ⟪WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp - A *ᵥ y), v⟫_ℂ`. -/
noncomputable def infftGradCLM {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : EuclideanSpace ℂ N) :
    EuclideanSpace ℂ N →L[ℝ] ℝ :=
  (2 : ℝ) •
    (RCLike.reCLM.comp
      ((innerSL ℂ (WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp - A *ᵥ y))).restrictScalars ℝ))

/-- Definitional formula for `infftGradCLM`. -/
theorem infftGradCLM_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : EuclideanSpace ℂ N) :
    infftGradCLM W A y fhat =
      (2 : ℝ) •
        (RCLike.reCLM.comp
          ((innerSL ℂ
            (WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp - A *ᵥ y))).restrictScalars ℝ)) := rfl

/-- Evaluation formula for `infftGradCLM`. -/
@[simp, grind =]
theorem infftGradCLM_apply {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat v : EuclideanSpace ℂ N) :
    infftGradCLM W A y fhat v =
      2 * RCLike.re ⟪WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp - A *ᵥ y), v⟫_ℂ :=
  rfl

/-- Real Fréchet differentiability of `x ↦ infftObjective W A y x.ofLp` for Hermitian `W`, with
derivative `infftGradCLM W A y fhat`. -/
theorem hasFDerivAt_infftObjective {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ) (y : M → ℂ)
    (fhat : EuclideanSpace ℂ N) :
    HasFDerivAt (fun x : EuclideanSpace ℂ N ↦ infftObjective W A y x.ofLp)
      (infftGradCLM W A y fhat) fhat := by
  let T₁ : EuclideanSpace ℂ N →L[ℝ] EuclideanSpace ℂ N :=
    ((W⁻¹).toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ
  let T₂ : EuclideanSpace ℂ N →L[ℝ] EuclideanSpace ℂ M :=
    (Aᴴ.toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ
  have hT₁ : ∀ x : EuclideanSpace ℂ N, T₁ x = WithLp.toLp 2 (W⁻¹ *ᵥ x.ofLp) := fun _ ↦ rfl
  have hT₂ : ∀ x : EuclideanSpace ℂ N, T₂ x = WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp) := fun _ ↦ rfl
  have hd₁ : HasFDerivAt (fun x : EuclideanSpace ℂ N ↦ RCLike.re ⟪x, T₁ x⟫_ℂ)
      (RCLike.reCLM.comp
        ((fderivInnerCLM ℂ (fhat, T₁ fhat)).comp ((ContinuousLinearMap.id ℝ _).prod T₁)))
      fhat :=
    RCLike.reCLM.hasFDerivAt.comp fhat ((hasFDerivAt_id fhat).inner ℂ T₁.hasFDerivAt)
  have hd₂ : HasFDerivAt
      (fun x : EuclideanSpace ℂ N ↦ RCLike.re ⟪T₂ x - WithLp.toLp 2 y, T₂ x - WithLp.toLp 2 y⟫_ℂ)
      (RCLike.reCLM.comp
        ((fderivInnerCLM ℂ (T₂ fhat - WithLp.toLp 2 y, T₂ fhat - WithLp.toLp 2 y)).comp
          (T₂.prod T₂)))
      fhat := by
    have hg : HasFDerivAt (fun x : EuclideanSpace ℂ N ↦ T₂ x - WithLp.toLp 2 y) T₂ fhat :=
      T₂.hasFDerivAt.sub_const (WithLp.toLp 2 y)
    exact RCLike.reCLM.hasFDerivAt.comp fhat (hg.inner ℂ hg)
  have hfun : (fun x : EuclideanSpace ℂ N ↦ infftObjective W A y x.ofLp) =
      fun x : EuclideanSpace ℂ N ↦
        RCLike.re ⟪x, T₁ x⟫_ℂ + RCLike.re ⟪T₂ x - WithLp.toLp 2 y, T₂ x - WithLp.toLp 2 y⟫_ℂ := by
    ext x
    rw [infftObjective_eq_toEuclideanLin, inner_self_eq_norm_sq]
    rfl
  rw [hfun]
  refine (hd₁.add hd₂).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    RCLike.reCLM_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, infftGradCLM_apply]
  have hsym₁ : RCLike.re ⟪fhat, T₁ v⟫_ℂ + RCLike.re ⟪v, T₁ fhat⟫_ℂ =
      2 * RCLike.re ⟪WithLp.toLp 2 (W⁻¹ *ᵥ fhat.ofLp), v⟫_ℂ := by
    rw [hT₁ v, hT₁ fhat, inner_hermitian_mulVec hW.inv fhat v,
      inner_re_symm (𝕜 := ℂ) v (WithLp.toLp 2 (W⁻¹ *ᵥ fhat.ofLp))]
    ring
  have hsym₂ :
      RCLike.re ⟪T₂ fhat - WithLp.toLp 2 y, T₂ v⟫_ℂ +
          RCLike.re ⟪T₂ v, T₂ fhat - WithLp.toLp 2 y⟫_ℂ =
        2 * RCLike.re ⟪WithLp.toLp 2 ((A * Aᴴ) *ᵥ fhat.ofLp - A *ᵥ y), v⟫_ℂ := by
    rw [inner_re_symm (𝕜 := ℂ) (T₂ v), ← two_mul]
    congr 1
    rw [hT₂ fhat, hT₂ v]
    change RCLike.re ⟪WithLp.toLp 2 (Aᴴ *ᵥ fhat.ofLp - y), WithLp.toLp 2 (Aᴴ *ᵥ v.ofLp)⟫_ℂ = _
    rw [re_inner_conjTranspose_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [map_add, map_add, hsym₁, hsym₂, ← mul_add, ← map_add, ← inner_add_left]
  congr 3
  ext i
  simp [Matrix.add_mulVec, add_sub_assoc]

/-- Exact Fréchet derivative formula `fderiv ℝ ... fhat = infftGradCLM W A y fhat` for Hermitian
`W`. -/
theorem fderiv_infftObjective_eq {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ) (y : M → ℂ)
    (fhat : EuclideanSpace ℂ N) :
    fderiv ℝ (fun x : EuclideanSpace ℂ N ↦ infftObjective W A y x.ofLp) fhat =
      infftGradCLM W A y fhat :=
  (hasFDerivAt_infftObjective hW A y fhat).fderiv

/-- First-order criticality characterization: for Hermitian `W`, the Fréchet derivative of
`infftObjective W A y` at `fhat` vanishes if and only if `(W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp = A *ᵥ y`. -/
theorem fderiv_infftObjective_eq_zero_iff {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ) (y : M → ℂ)
    (fhat : EuclideanSpace ℂ N) :
    fderiv ℝ (fun x : EuclideanSpace ℂ N ↦ infftObjective W A y x.ofLp) fhat = 0 ↔
      (W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp = A *ᵥ y := by
  rw [fderiv_infftObjective_eq hW]
  let g : EuclideanSpace ℂ N := WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp - A *ᵥ y)
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have hv := congrArg (fun L : EuclideanSpace ℂ N →L[ℝ] ℝ ↦ L g) h0
    rw [zero_apply, infftGradCLM_apply] at hv
    have hg0 : g = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change RCLike.re ⟪g, g⟫_ℂ = 0
      linarith
    exact sub_eq_zero.mp (congrArg WithLp.ofLp hg0)
  · ext v
    rw [infftGradCLM_apply, heq, sub_self, zero_apply]
    change 2 * RCLike.re ⟪(0 : EuclideanSpace ℂ N), v⟫_ℂ = 0
    simp

/-- **Unconditional positive definiteness of `W⁻¹ + A * Aᴴ`**: for ANY positive-definite `W` and ANY
matrix `A` (equispaced or non-equispaced), `W⁻¹ + A * Aᴴ` is positive definite. -/
theorem posDef_inv_add_self_mul_conjTranspose {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ) :
    (W⁻¹ + A * Aᴴ).PosDef :=
  hW.inv.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose A)

/-- **Unconditional invertibility of `W⁻¹ + A * Aᴴ`**: for any positive-definite `W` and any
matrix `A`, `W⁻¹ + A * Aᴴ` is a unit. -/
theorem isUnit_inv_add_self_mul_conjTranspose {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ) :
    IsUnit (W⁻¹ + A * Aᴴ) :=
  (posDef_inv_add_self_mul_conjTranspose hW A).isUnit

/-- Closed-form unique critical-point characterization (Section 4.1, Eqs. (50)–(52)): for
positive-definite `W`, the Fréchet derivative vanishes at `fhat` if and only if
`fhat.ofLp = (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)`. -/
theorem fderiv_infftObjective_eq_zero_iff_eq_inv {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ) (y : M → ℂ)
    (fhat : EuclideanSpace ℂ N) :
    fderiv ℝ (fun x : EuclideanSpace ℂ N ↦ infftObjective W A y x.ofLp) fhat = 0 ↔
      fhat.ofLp = (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) := by
  rw [fderiv_infftObjective_eq_zero_iff hW.isHermitian]
  have hU : IsUnit (W⁻¹ + A * Aᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_add_self_mul_conjTranspose hW A)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc fhat.ofLp = ((W⁻¹ + A * Aᴴ)⁻¹ * (W⁻¹ + A * Aᴴ)) *ᵥ fhat.ofLp := by
          rw [Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
      _ = (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) := by
          conv_lhs => rw [← Matrix.mulVec_mulVec, h]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]

/-- Continuous `ℝ`-bilinear Hessian of `infftObjective W A y`:
`v ↦ w ↦ 2 * Re ⟪WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ v.ofLp), w⟫_ℂ`. -/
noncomputable def infftHessianCLM {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) :
    EuclideanSpace ℂ N →L[ℝ] EuclideanSpace ℂ N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (2 : ℝ) •
          (RCLike.reCLM.comp
            ((innerSL ℂ (WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ v.ofLp))).restrictScalars ℝ))
      map_add' := fun u v ↦ by
        ext w
        simp [Matrix.mulVec_add]
      map_smul' := fun r v ↦ by
        ext w
        have hsmul : WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ (r • v).ofLp) =
            (r : ℂ) • WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ v.ofLp) := by
          ext i
          simp [Matrix.mulVec_smul]
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          coe_innerSL_apply, RCLike.reCLM_apply]
        rw [hsmul, inner_smul_left]
        simp [mul_left_comm] }

/-- Definitional evaluation formula for `infftHessianCLM`. -/
theorem infftHessianCLM_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (v w : EuclideanSpace ℂ N) :
    infftHessianCLM W A v w =
      2 * RCLike.re ⟪WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ v.ofLp), w⟫_ℂ := rfl

/-- Evaluation formula for `infftHessianCLM`. -/
@[simp, grind =]
theorem infftHessianCLM_apply {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (v w : EuclideanSpace ℂ N) :
    infftHessianCLM W A v w =
      2 * RCLike.re ⟪WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ v.ofLp), w⟫_ℂ := rfl

/-- Affine decomposition of the gradient into its value at `0` plus the Hessian applied to
`fhat`. -/
theorem infftGradCLM_eq_add_infftHessianCLM {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : EuclideanSpace ℂ N) :
    infftGradCLM W A y fhat = infftGradCLM W A y 0 + infftHessianCLM W A fhat := by
  ext w
  simp only [infftGradCLM_apply, add_apply, infftHessianCLM_apply,
    WithLp.ofLp_zero, Matrix.mulVec_zero, zero_sub]
  have hsplit : WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp - A *ᵥ y) =
      WithLp.toLp 2 (-(A *ᵥ y)) + WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ fhat.ofLp) := by
    ext i
    simp [sub_eq_neg_add]
  rw [hsplit, inner_add_left, map_add, mul_add]

/-- Second Fréchet differentiability of `infftObjective`: for Hermitian `W`, the derivative of
`x ↦ fderiv ℝ (fun t ↦ infftObjective W A y t.ofLp) x` at `fhat` is `infftHessianCLM W A`. -/
theorem hasFDerivAt_fderiv_infftObjective {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ) (y : M → ℂ)
    (fhat : EuclideanSpace ℂ N) :
    HasFDerivAt
      (fun x : EuclideanSpace ℂ N ↦
        fderiv ℝ (fun t : EuclideanSpace ℂ N ↦ infftObjective W A y t.ofLp) x)
      (infftHessianCLM W A) fhat := by
  have hfun :
      (fun x : EuclideanSpace ℂ N ↦
          fderiv ℝ (fun t : EuclideanSpace ℂ N ↦ infftObjective W A y t.ofLp) x) =
        fun x : EuclideanSpace ℂ N ↦ infftGradCLM W A y 0 + infftHessianCLM W A x := by
    ext x w
    rw [fderiv_infftObjective_eq hW, infftGradCLM_eq_add_infftHessianCLM]
  rw [hfun]
  have hderiv := (hasFDerivAt_const (infftGradCLM W A y 0) fhat).add
    (infftHessianCLM W A).hasFDerivAt
  rw [zero_add] at hderiv
  exact hderiv

/-- Exact second Fréchet derivative `fderiv ℝ (fderiv ℝ ...) fhat = infftHessianCLM W A` for
Hermitian `W`. -/
theorem fderiv_fderiv_infftObjective_eq {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.IsHermitian) (A : Matrix N M ℂ) (y : M → ℂ)
    (fhat : EuclideanSpace ℂ N) :
    fderiv ℝ
      (fun x : EuclideanSpace ℂ N ↦
        fderiv ℝ (fun t : EuclideanSpace ℂ N ↦ infftObjective W A y t.ofLp) x) fhat =
      infftHessianCLM W A :=
  (hasFDerivAt_fderiv_infftObjective hW A y fhat).fderiv

/-- **Strict convexity everywhere (Section 4.2 repaired)**: for positive-definite `W` and any `A`
(equispaced or non-equispaced), `0 < infftHessianCLM W A v v` for every nonzero `v`. -/
theorem infftHessianCLM_pos {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ)
    {v : EuclideanSpace ℂ N} (hv : v ≠ 0) :
    0 < infftHessianCLM W A v v := by
  rw [infftHessianCLM_apply]
  have hH : (W⁻¹ + A * Aᴴ).PosDef := posDef_inv_add_self_mul_conjTranspose hW A
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_injective 2).eq_iff.mp h)
  have hre : RCLike.re ⟪WithLp.toLp 2 ((W⁻¹ + A * Aᴴ) *ᵥ v.ofLp), v⟫_ℂ =
      RCLike.re (star v.ofLp ⬝ᵥ ((W⁻¹ + A * Aᴴ) *ᵥ v.ofLp)) := by
    rw [← inner_hermitian_mulVec hH.isHermitian v v, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  rw [hre]
  exact mul_pos zero_lt_two (hH.re_dotProduct_pos hv')

/-- **Equispaced Hessian formula (Section 4.2 repaired)**: for `n0 ≤ m0`,
`infftHessianCLM W (dftMatrix m0 n0) v w = 2 * Re ⟪WithLp.toLp 2 ((W⁻¹ + (2 * m0) • 1) *ᵥ v.ofLp),
w⟫_ℂ` (preserving the factor `2` and `W⁻¹ + M • 1`). -/
theorem infftHessianCLM_equispaced_apply {m0 n0 : ℕ} (hnm : n0 ≤ m0)
    (W : Matrix (Fin (2 * n0)) (Fin (2 * n0)) ℂ) (v w : EuclideanSpace ℂ (Fin (2 * n0))) :
    infftHessianCLM W (dftMatrix m0 n0) v w =
      2 * RCLike.re ⟪WithLp.toLp 2 ((W⁻¹ + ((2 * m0 : ℕ) : ℂ) • 1) *ᵥ v.ofLp), w⟫_ℂ := by
  rw [infftHessianCLM_apply, dftMatrix_mul_conjTranspose_eq_smul_one hnm]

/-- **Exact quadratic excess identity**: for positive-definite `W` and
`fStar := (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)`, `infftObjective W A y fhat - infftObjective W A y fStar`
equals the positive-definite quadratic form `Re (star (fhat - fStar) ⬝ᵥ ((W⁻¹ + A * Aᴴ) *ᵥ
(fhat - fStar)))`. -/
theorem infftObjective_sub_min {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    let fStar := (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)
    infftObjective W A y fhat - infftObjective W A y fStar =
      RCLike.re (star (fhat - fStar) ⬝ᵥ ((W⁻¹ + A * Aᴴ) *ᵥ (fhat - fStar))) := by
  intro fStar
  let H : Matrix N N ℂ := W⁻¹ + A * Aᴴ
  have hH_pos : H.PosDef := posDef_inv_add_self_mul_conjTranspose hW A
  have hH_herm : H.IsHermitian := hH_pos.isHermitian
  have hU : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pos.isUnit
  have hHf : H *ᵥ fStar = A *ᵥ y := by
    dsimp [fStar, H]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hquad (z : N → ℂ) :
      infftObjectiveComplex W A y z =
        star z ⬝ᵥ (H *ᵥ z) - star z ⬝ᵥ (H *ᵥ fStar) - star fStar ⬝ᵥ (H *ᵥ z) +
          star y ⬝ᵥ y := by
    rw [infftObjectiveComplex_eq_quad]
    have hHmul : star z ⬝ᵥ (H *ᵥ z) =
        star z ⬝ᵥ (W⁻¹ *ᵥ z) + star z ⬝ᵥ ((A * Aᴴ) *ᵥ z) := by
      simp [H, Matrix.add_mulVec, dotProduct_add]
    have hyz : star y ⬝ᵥ (Aᴴ *ᵥ z) = star fStar ⬝ᵥ (H *ᵥ z) := by
      calc star y ⬝ᵥ (Aᴴ *ᵥ z)
          = (star y ᵥ* Aᴴ) ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
        _ = star (A *ᵥ y) ⬝ᵥ z := by rw [← Matrix.star_mulVec]
        _ = star (H *ᵥ fStar) ⬝ᵥ z := by rw [hHf]
        _ = (star fStar ᵥ* H) ⬝ᵥ z := by rw [Matrix.star_mulVec, hH_herm.eq]
        _ = star fStar ⬝ᵥ (H *ᵥ z) := (Matrix.dotProduct_mulVec _ _ _).symm
    rw [hHmul, hHf, hyz]
  have hdiffC :
      infftObjectiveComplex W A y fhat - infftObjectiveComplex W A y fStar =
        star (fhat - fStar) ⬝ᵥ (H *ᵥ (fhat - fStar)) := by
    rw [hquad fhat, hquad fStar, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub]
    ring
  have hdiffR := congrArg RCLike.re hdiffC
  rw [infftObjectiveComplex_eq_ofReal_infftObjective hW.isHermitian,
    infftObjectiveComplex_eq_ofReal_infftObjective hW.isHermitian,
    ← Complex.ofReal_sub] at hdiffR
  simpa using hdiffR

/-- **Global optimality (`IsLeast`)**: for any positive-definite `W` and any `A`,
`(W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)` globally minimizes `infftObjective W A y`. -/
theorem isLeast_infftObjective {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ) (y : M → ℂ) :
    IsLeast (Set.range (infftObjective W A y))
      (infftObjective W A y ((W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y))) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨fhat, rfl⟩
  have hsub := infftObjective_sub_min hW A y fhat
  dsimp only at hsub
  have hnn : 0 ≤ RCLike.re
      (star (fhat - (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)) ⬝ᵥ
        ((W⁻¹ + A * Aᴴ) *ᵥ (fhat - (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)))) :=
    (posDef_inv_add_self_mul_conjTranspose hW A).posSemidef.re_dotProduct_nonneg _
  linarith

/-- **Global uniqueness characterization**: for positive-definite `W` and any `A`, `fhat` attains
the minimum objective value if and only if `fhat = (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)`. -/
theorem infftObjective_eq_min_iff {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ) (y : M → ℂ) (fhat : N → ℂ) :
    infftObjective W A y fhat = infftObjective W A y ((W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)) ↔
      fhat = (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsub := infftObjective_sub_min hW A y fhat
  dsimp only at hsub
  rw [heq, sub_self] at hsub
  by_contra hne
  have hpos : 0 < RCLike.re
      (star (fhat - (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)) ⬝ᵥ
        ((W⁻¹ + A * Aᴴ) *ᵥ (fhat - (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)))) :=
    (posDef_inv_add_self_mul_conjTranspose hW A).re_dotProduct_pos (sub_ne_zero.mpr hne)
  linarith

/-- **Existence and uniqueness of the global iNFFT minimizer** for positive-definite `W` and any
(equispaced or non-equispaced) NDFT matrix `A`. -/
theorem existsUnique_isLeast_infftObjective {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) (A : Matrix N M ℂ) (y : M → ℂ) :
    ∃! fhat : N → ℂ, IsLeast (Set.range (infftObjective W A y)) (infftObjective W A y fhat) := by
  refine ⟨(W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y), isLeast_infftObjective hW A y, fun fhat hf ↦ ?_⟩
  have heq : infftObjective W A y fhat = infftObjective W A y ((W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)) :=
    le_antisymm (hf.2 ⟨_, rfl⟩) ((isLeast_infftObjective hW A y).2 ⟨_, rfl⟩)
  exact (infftObjective_eq_min_iff hW A y fhat).mp heq

end CalculusAndOptimality

/-! ### 3. Equispaced Searle Push-Through (Section 4.1.1, Eqs. (53)–(54)) -/

section EquispacedSearle

/-- For any positive-semidefinite `W` and `0 ≤ M : ℝ`, `(M : ℂ) • W + 1` is strictly positive
definite (strengthening Section 4.2's positive-semidefinite claim in the equispaced case). -/
theorem posDef_smul_add_one {N : Type*} [DecidableEq N] {W : Matrix N N ℂ}
    (hW : W.PosSemidef) {M : ℝ} (hM : 0 ≤ M) :
    ((M : ℂ) • W + 1).PosDef := by
  have hMC : (0 : ℂ) ≤ (M : ℂ) := by
    rw [RCLike.nonneg_iff]
    exact ⟨by simpa using hM, by simp⟩
  exact Matrix.PosDef.one.posSemidef_add (hW.smul hMC)

/-- For any positive-semidefinite `W` and `0 ≤ M : ℝ`, `(M : ℂ) • W + 1` is a unit. -/
theorem isUnit_smul_add_one {N : Type*} [Fintype N] [DecidableEq N] {W : Matrix N N ℂ}
    (hW : W.PosSemidef) {M : ℝ} (hM : 0 ≤ M) :
    IsUnit ((M : ℂ) • W + 1) :=
  (posDef_smul_add_one hW hM).isUnit

/-- Commutation of `W` with `((M : ℂ) • W + 1)⁻¹` via `Matrix.one_add_mul_inv_mul_eq`. -/
theorem mul_inv_smul_add_one_eq_inv_mul {N : Type*} [Fintype N] [DecidableEq N] {W : Matrix N N ℂ}
    (hW : W.PosSemidef) {M : ℝ} (hM : 0 ≤ M) :
    W * ((M : ℂ) • W + 1)⁻¹ = ((M : ℂ) • W + 1)⁻¹ * W := by
  have h1 : (1 : Matrix N N ℂ) + W * ((M : ℂ) • (1 : Matrix N N ℂ)) = (M : ℂ) • W + 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, add_comm]
  have h2 : (1 : Matrix N N ℂ) + ((M : ℂ) • (1 : Matrix N N ℂ)) * W = (M : ℂ) • W + 1 := by
    rw [Matrix.smul_mul, Matrix.one_mul, add_comm]
  have hU : IsUnit ((1 : Matrix N N ℂ) + W * ((M : ℂ) • (1 : Matrix N N ℂ))) := by
    rw [h1]
    exact isUnit_smul_add_one hW hM
  have hpush := Matrix.one_add_mul_inv_mul_eq hU
  rw [h1, h2] at hpush
  exact hpush.symm

/-- **Searle push-through identity (right factor form, Section 4.1.1, Eqs. (53)–(54))**: for
positive-definite `W` and `0 ≤ M : ℝ`, `(W⁻¹ + (M : ℂ) • 1)⁻¹ = W * ((M : ℂ) • W + 1)⁻¹`. -/
theorem searle_inv_add_smul_one_eq_mul_inv {N : Type*} [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {M : ℝ} (hM : 0 ≤ M) :
    (W⁻¹ + (M : ℂ) • 1)⁻¹ = W * ((M : ℂ) • W + 1)⁻¹ := by
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hM_det : IsUnit ((M : ℂ) • W + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_add_one hW.posSemidef hM)
  refine Matrix.inv_eq_right_inv ?_
  calc (W⁻¹ + (M : ℂ) • 1) * (W * ((M : ℂ) • W + 1)⁻¹)
      = ((W⁻¹ * W + (M : ℂ) • 1 * W) * ((M : ℂ) • W + 1)⁻¹) := by
          rw [Matrix.add_mul, ← Matrix.mul_assoc W⁻¹ W, ← Matrix.mul_assoc ((M : ℂ) • 1) W,
            ← Matrix.add_mul]
    _ = ((1 + (M : ℂ) • W) * ((M : ℂ) • W + 1)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.smul_mul, Matrix.one_mul]
    _ = ((M : ℂ) • W + 1) * ((M : ℂ) • W + 1)⁻¹ := by rw [add_comm]
    _ = 1 := Matrix.mul_nonsing_inv _ hM_det

/-- **Searle push-through identity (left-inverse form, Section 4.1.1, Eqs. (53)–(54))**: for
positive-definite `W` and `0 ≤ M : ℝ`, `(W⁻¹ + (M : ℂ) • 1)⁻¹ = ((M : ℂ) • W + 1)⁻¹ * W`. -/
theorem searle_inv_add_smul_one_eq_inv_mul {N : Type*} [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {M : ℝ} (hM : 0 ≤ M) :
    (W⁻¹ + (M : ℂ) • 1)⁻¹ = ((M : ℂ) • W + 1)⁻¹ * W :=
  (searle_inv_add_smul_one_eq_mul_inv hW hM).trans
    (mul_inv_smul_add_one_eq_inv_mul hW.posSemidef hM)

/-- Scaled Searle factoring (Section 4.1.1, Eq. (53)): for positive-definite `W` and `0 < M : ℝ`,
`(W⁻¹ + (M : ℂ) • 1)⁻¹ = (M : ℂ)⁻¹ • ((M : ℂ)⁻¹ • W⁻¹ + 1)⁻¹`. -/
theorem searle_inv_add_smul_one_eq_factor_inv {N : Type*} [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {M : ℝ} (hM : 0 < M) :
    (W⁻¹ + (M : ℂ) • 1)⁻¹ = (M : ℂ)⁻¹ • ((M : ℂ)⁻¹ • W⁻¹ + 1)⁻¹ := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hMinvC : (0 : ℂ) ≤ ((M⁻¹ : ℝ) : ℂ) := by
    rw [RCLike.nonneg_iff]
    exact ⟨by simpa using inv_nonneg.mpr hM.le, by simp⟩
  have hpd : ((M : ℂ)⁻¹ • W⁻¹ + 1).PosDef := by
    simpa only [Complex.ofReal_inv] using Matrix.PosDef.one.posSemidef_add
      (hW.inv.posSemidef.smul hMinvC)
  have hdet : IsUnit ((M : ℂ)⁻¹ • W⁻¹ + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  refine Matrix.inv_eq_right_inv ?_
  calc (W⁻¹ + (M : ℂ) • 1) * ((M : ℂ)⁻¹ • ((M : ℂ)⁻¹ • W⁻¹ + 1)⁻¹)
      = ((M : ℂ) • ((M : ℂ)⁻¹ • W⁻¹ + 1)) * ((M : ℂ)⁻¹ • ((M : ℂ)⁻¹ • W⁻¹ + 1)⁻¹) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hMC, one_smul]
    _ = ((M : ℂ) * (M : ℂ)⁻¹) • (((M : ℂ)⁻¹ • W⁻¹ + 1) * ((M : ℂ)⁻¹ • W⁻¹ + 1)⁻¹) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = 1 := by
          rw [mul_inv_cancel₀ hMC, one_smul, Matrix.mul_nonsing_inv _ hdet]

/-- **Equispaced iNFFT Searle formula (Section 4.1.1, Eqs. (53)–(54))**: specializing onto
`dftMatrix m0 n0` (`n0 ≤ m0`),
`(W⁻¹ + dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ)⁻¹ *ᵥ (dftMatrix m0 n0 *ᵥ y) =
  (((2 * m0 : ℕ) : ℂ) • W + 1)⁻¹ *ᵥ (W *ᵥ (dftMatrix m0 n0 *ᵥ y))`. -/
theorem equispaced_infft_sol_eq_searle {m0 n0 : ℕ} (hnm : n0 ≤ m0)
    {W : Matrix (Fin (2 * n0)) (Fin (2 * n0)) ℂ} (hW : W.PosDef) (y : Fin (2 * m0) → ℂ) :
    (W⁻¹ + dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ)⁻¹ *ᵥ (dftMatrix m0 n0 *ᵥ y) =
      (((2 * m0 : ℕ) : ℂ) • W + 1)⁻¹ *ᵥ (W *ᵥ (dftMatrix m0 n0 *ᵥ y)) := by
  rw [dftMatrix_mul_conjTranspose_eq_smul_one hnm]
  have hcast : ((2 * m0 : ℕ) : ℂ) = (((2 * m0 : ℕ) : ℝ) : ℂ) := by norm_cast
  rw [hcast, searle_inv_add_smul_one_eq_inv_mul hW (Nat.cast_nonneg _), ← Matrix.mulVec_mulVec]

/-- Global optimality of the equispaced Searle solution (Section 4.1.1, Eqs. (53)–(54)). -/
theorem isLeast_infftObjective_equispaced_searle {m0 n0 : ℕ} (hnm : n0 ≤ m0)
    {W : Matrix (Fin (2 * n0)) (Fin (2 * n0)) ℂ} (hW : W.PosDef) (y : Fin (2 * m0) → ℂ) :
    IsLeast (Set.range (infftObjective W (dftMatrix m0 n0) y))
      (infftObjective W (dftMatrix m0 n0) y
        ((((2 * m0 : ℕ) : ℂ) • W + 1)⁻¹ *ᵥ (W *ᵥ (dftMatrix m0 n0 *ᵥ y)))) := by
  rw [← equispaced_infft_sol_eq_searle hnm hW y]
  exact isLeast_infftObjective hW (dftMatrix m0 n0) y

/-- Coordinatewise diagonal Searle filter formula for nonnegative diagonal weights `w`. -/
theorem searle_diagonal_mulVec_apply {N : Type*} [Fintype N] [DecidableEq N] {w : N → ℝ}
    (hw : ∀ k, 0 ≤ w k) {M : ℝ} (hM : 0 ≤ M) (b : N → ℂ) (k : N) :
    (((M : ℂ) • Matrix.diagonal (fun i ↦ (w i : ℂ)) + 1)⁻¹ *ᵥ
        (Matrix.diagonal (fun i ↦ (w i : ℂ)) *ᵥ b)) k =
      ((w k : ℂ) / ((M : ℂ) * (w k : ℂ) + 1)) * b k := by
  have hdiag : (M : ℂ) • Matrix.diagonal (fun i ↦ (w i : ℂ)) + 1 =
      Matrix.diagonal (fun i ↦ (M : ℂ) * (w i : ℂ) + 1) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hne (i : N) : (M : ℂ) * (w i : ℂ) + 1 ≠ 0 := by
    have hpos : 0 < M * w i + 1 := by nlinarith [hw i]
    exact_mod_cast hpos.ne'
  have hinv : (Matrix.diagonal fun i ↦ (M : ℂ) * (w i : ℂ) + 1)⁻¹ =
      Matrix.diagonal fun i ↦ ((M : ℂ) * (w i : ℂ) + 1)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hne i))
  rw [hdiag, hinv, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, div_eq_mul_inv]
  ring

/-- **Diagonal-weight equispaced coordinate form (Section 4.1.1, Eqs. (53)–(54))**: for positive
diagonal weights `w`, the `k`-th optimal equispaced coefficient is
`(w k / ((2 * m0) * w k + 1)) * (dftMatrix m0 n0 *ᵥ y) k`. -/
theorem equispaced_infft_sol_diagonal_apply {m0 n0 : ℕ} (hnm : n0 ≤ m0)
    {w : Fin (2 * n0) → ℝ} (hw : ∀ k, 0 < w k) (y : Fin (2 * m0) → ℂ) (k : Fin (2 * n0)) :
    (((Matrix.diagonal fun i ↦ (w i : ℂ))⁻¹ + dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ)⁻¹ *ᵥ
        (dftMatrix m0 n0 *ᵥ y)) k =
      ((w k : ℂ) / (((2 * m0 : ℕ) : ℂ) * (w k : ℂ) + 1)) * (dftMatrix m0 n0 *ᵥ y) k := by
  have hW : (Matrix.diagonal fun i ↦ (w i : ℂ)).PosDef := posDef_diagonal_ofReal_iff.mpr hw
  rw [equispaced_infft_sol_eq_searle hnm hW y]
  have hcast : ((2 * m0 : ℕ) : ℂ) = (((2 * m0 : ℕ) : ℝ) : ℂ) := by norm_cast
  rw [hcast]
  exact searle_diagonal_mulVec_apply (fun i ↦ (hw i).le) (Nat.cast_nonneg _)
    (dftMatrix m0 n0 *ᵥ y) k

end EquispacedSearle

/-! ### 4. Non-Equispaced Kailath/Woodbury and Complex Semidefinite `LDLᴴ` / `LU` (§4.1.2) -/

section ComplexSemidefLDLT

/-- **Kailath matrix inversion identity (Section 4.1.2, Eq. (55))**:
`(X + Y * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * (1 + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹` when `X` and `1 + Z * X⁻¹ * Y`
are units. -/
theorem kailath_identity {n k R : Type*} [CommRing R] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {X : Matrix n n R} (Y : Matrix n k R) (Z : Matrix k n R)
    (hX : IsUnit X) (hC : IsUnit ((1 : Matrix k k R) + Z * X⁻¹ * Y)) :
    (X + Y * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * ((1 : Matrix k k R) + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹ :=
  Matrix.woodbury_inv_add_mul hX hC

/-- **Kailath matrix inversion identity (Section 4.1.2, Eq. (55))** assuming `IsUnit X` and
`IsUnit (X + Y * Z)`. -/
theorem kailath_identity_of_isUnit {n k R : Type*} [CommRing R] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {X : Matrix n n R} (Y : Matrix n k R) (Z : Matrix k n R)
    (hX : IsUnit X) (hM : IsUnit (X + Y * Z)) :
    (X + Y * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * ((1 : Matrix k k R) + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹ :=
  Matrix.woodbury_inv_add_mul_of_isUnit hX hM

/-- A complex `N × N` matrix `G` admits a canonical semidefinite `LDLᴴ` factorization `(L, d)`
if `L` is unit lower triangular, `d : Fin N → ℝ` is entrywise nonnegative, strictly sub-diagonal
entries of `L` in zero-pivot columns vanish (`d j = 0 → j < i → L i j = 0`), and
`G = L * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Lᴴ`. -/
def IsComplexSemidefLDLT {N : ℕ} (G L : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ) : Prop :=
  L.IsUnitLowerTriangular ∧ (∀ i, 0 ≤ d i) ∧
    (∀ i j, d j = 0 → j < i → L i j = 0) ∧
    G = L * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Lᴴ

/-- Definitional characterization of `IsComplexSemidefLDLT`. -/
theorem isComplexSemidefLDLT_def {N : ℕ} (G L : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ) :
    IsComplexSemidefLDLT G L d ↔
      L.IsUnitLowerTriangular ∧ (∀ i, 0 ≤ d i) ∧
        (∀ i j, d j = 0 → j < i → L i j = 0) ∧
        G = L * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Lᴴ := Iff.rfl

theorem IsComplexSemidefLDLT.isUnitLowerTriangular {N : ℕ} {G L : Matrix (Fin N) (Fin N) ℂ}
    {d : Fin N → ℝ} (h : IsComplexSemidefLDLT G L d) : L.IsUnitLowerTriangular := h.1

theorem IsComplexSemidefLDLT.diag_nonneg {N : ℕ} {G L : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℝ}
    (h : IsComplexSemidefLDLT G L d) (i : Fin N) : 0 ≤ d i := h.2.1 i

theorem IsComplexSemidefLDLT.apply_eq_zero_of_diag_eq_zero {N : ℕ} {G L : Matrix (Fin N) (Fin N) ℂ}
    {d : Fin N → ℝ} (h : IsComplexSemidefLDLT G L d) {i j : Fin N} (hd : d j = 0)
    (hji : j < i) : L i j = 0 := h.2.2.1 i j hd hji

theorem IsComplexSemidefLDLT.eq_mul_diagonal_mul_conjTranspose {N : ℕ}
    {G L : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℝ} (h : IsComplexSemidefLDLT G L d) :
    G = L * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Lᴴ := h.2.2.2

/-- Any complex matrix admitting a semidefinite `LDLᴴ` factorization is positive semidefinite. -/
theorem IsComplexSemidefLDLT.posSemidef {N : ℕ} {G L : Matrix (Fin N) (Fin N) ℂ} {d : Fin N → ℝ}
    (h : IsComplexSemidefLDLT G L d) : G.PosSemidef := by
  rw [h.eq_mul_diagonal_mul_conjTranspose]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same L
  rw [RCLike.nonneg_iff]
  exact ⟨by simpa using h.diag_nonneg i, by simp⟩

private def borderHerm {n : ℕ} (G₀ : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → ℂ) (a : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases a r j)
      (fun i' ↦ Fin.lastCases (star (r i')) (fun j' ↦ G₀ i' j') j) i

@[simp] private lemma borderHerm_castSucc_castSucc {n : ℕ} (G₀ : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → ℂ) (a : ℂ) (i j : Fin n) :
    borderHerm G₀ r a i.castSucc j.castSucc = G₀ i j := by simp [borderHerm]

@[simp] private lemma borderHerm_last_castSucc {n : ℕ} (G₀ : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → ℂ) (a : ℂ) (j : Fin n) :
    borderHerm G₀ r a (Fin.last n) j.castSucc = r j := by simp [borderHerm]

@[simp] private lemma borderHerm_castSucc_last {n : ℕ} (G₀ : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → ℂ) (a : ℂ) (i : Fin n) :
    borderHerm G₀ r a i.castSucc (Fin.last n) = star (r i) := by simp [borderHerm]

@[simp] private lemma borderHerm_last_last {n : ℕ} (G₀ : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → ℂ) (a : ℂ) : borderHerm G₀ r a (Fin.last n) (Fin.last n) = a := by
  simp [borderHerm]

private lemma eq_borderHerm_of_isHermitian {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hG : G.IsHermitian) :
    G = borderHerm (G.submatrix Fin.castSucc Fin.castSucc) (fun j ↦ G (Fin.last n) j.castSucc)
      (G (Fin.last n) (Fin.last n)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp only [borderHerm_castSucc_last]
    exact (hG.apply i'.castSucc (Fin.last n)).symm
  · simp

private def borderLowerC {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℂ) (ℓ : Fin n → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 ℓ j) (fun i' ↦ Fin.lastCases 0 (fun j' ↦ L₀ i' j') j) i

@[simp] private lemma borderLowerC_castSucc_castSucc {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℂ)
    (ℓ : Fin n → ℂ) (i j : Fin n) :
    borderLowerC L₀ ℓ i.castSucc j.castSucc = L₀ i j := by simp [borderLowerC]

@[simp] private lemma borderLowerC_last_castSucc {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℂ)
    (ℓ : Fin n → ℂ) (j : Fin n) :
    borderLowerC L₀ ℓ (Fin.last n) j.castSucc = ℓ j := by simp [borderLowerC]

@[simp] private lemma borderLowerC_castSucc_last {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℂ)
    (ℓ : Fin n → ℂ) (i : Fin n) :
    borderLowerC L₀ ℓ i.castSucc (Fin.last n) = 0 := by simp [borderLowerC]

@[simp] private lemma borderLowerC_last_last {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℂ)
    (ℓ : Fin n → ℂ) : borderLowerC L₀ ℓ (Fin.last n) (Fin.last n) = 1 := by simp [borderLowerC]

private lemma isUnitLowerTriangular_borderLowerC {n : ℕ} {L₀ : Matrix (Fin n) (Fin n) ℂ}
    (hL₀ : L₀.IsUnitLowerTriangular) (ℓ : Fin n → ℂ) :
    (borderLowerC L₀ ℓ).IsUnitLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_,
    fun i ↦ Fin.lastCases (by simp) (fun i' ↦ by simp [hL₀.apply_diag i']) i⟩
  revert hij
  refine Fin.lastCases (fun hlt ↦ False.elim ((Fin.le_last j).not_gt hlt)) (fun i' ↦ ?_) i
  refine Fin.lastCases (fun _ ↦ by simp) (fun j' hlt ↦ ?_) j
  simp only [borderLowerC_castSucc_castSucc]
  exact hL₀.apply_of_lt (Fin.castSucc_lt_castSucc_iff.mp hlt)

private noncomputable def complexLdltBorderRow {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℂ)
    (d₀ : Fin n → ℝ) (r : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ if d₀ j = 0 then 0 else star ((L₀⁻¹ *ᵥ star r) j) / (d₀ j : ℂ)

private lemma complexLdltBorderRow_star_mul_diag {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) ℂ)
    (d₀ : Fin n → ℝ) (r : Fin n → ℂ) {j : Fin n}
    (hj : d₀ j = 0 → (L₀⁻¹ *ᵥ star r) j = 0) :
    (d₀ j : ℂ) * star (complexLdltBorderRow L₀ d₀ r j) = (L₀⁻¹ *ᵥ star r) j := by
  by_cases hd : d₀ j = 0
  · simp [complexLdltBorderRow, hd, hj hd]
  · simp only [complexLdltBorderRow, hd, ↓reduceIte]
    rw [star_div₀, star_star]
    have hconj : star (d₀ j : ℂ) = (d₀ j : ℂ) := by simp
    have hne : (d₀ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    rw [hconj, mul_div_cancel₀ _ hne]

private lemma complex_mul_diagonal_mul_conjTranspose_apply {p : ℕ}
    (A B : Matrix (Fin p) (Fin p) ℂ) (d : Fin p → ℂ) (i j : Fin p) :
    (A * Matrix.diagonal d * Bᴴ) i j = ∑ k : Fin p, A i k * d k * star (B j k) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

private lemma inv_mul_complex_ldlt_mul_inv_conjTranspose {p : ℕ}
    {G L : Matrix (Fin p) (Fin p) ℂ} {d : Fin p → ℂ} (hL : L.IsUnitLowerTriangular)
    (hG : G = L * Matrix.diagonal d * Lᴴ) :
    L⁻¹ * G * (L⁻¹)ᴴ = Matrix.diagonal d := by
  have h1 : L⁻¹ * L = 1 := hL.inv_mul
  have h2 : Lᴴ * (L⁻¹)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  calc L⁻¹ * G * (L⁻¹)ᴴ
      = (L⁻¹ * L) * Matrix.diagonal d * (Lᴴ * (L⁻¹)ᴴ) := by
          rw [hG]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

private lemma complex_borderHerm_zero_pivot_consistent {n : ℕ}
    {G₀ L₀ : Matrix (Fin n) (Fin n) ℂ} {d₀ : Fin n → ℝ}
    (h₀ : IsComplexSemidefLDLT G₀ L₀ d₀) {r : Fin n → ℂ} {a : ℂ}
    (hG : (borderHerm G₀ r a).PosSemidef) {k : Fin n} (hdk : d₀ k = 0) :
    (L₀⁻¹ *ᵥ star r) k = 0 := by
  let u : Fin n → ℂ := (L₀⁻¹)ᴴ *ᵥ Pi.single k 1
  have hLHu : L₀ᴴ *ᵥ u = Pi.single k 1 := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, h₀.isUnitLowerTriangular.inv_mul,
      Matrix.conjTranspose_one, Matrix.one_mulVec]
  have hG₀u : G₀ *ᵥ u = 0 := by
    rw [h₀.eq_mul_diagonal_mul_conjTranspose, ← Matrix.mulVec_mulVec u _ L₀ᴴ, hLHu,
      ← Matrix.mulVec_mulVec]
    have hdiag : (Matrix.diagonal fun i ↦ (d₀ i : ℂ)) *ᵥ Pi.single k 1 = 0 := by
      ext i
      rw [Matrix.mulVec_diagonal]
      rcases eq_or_ne i k with rfl | hik
      · simp [hdk]
      · simp [hik]
    rw [hdiag, Matrix.mulVec_zero]
  let z : Fin (n + 1) → ℂ := Fin.snoc u 0
  have hmul : ∀ j : Fin n, (borderHerm G₀ r a *ᵥ z) j.castSucc = 0 := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, borderHerm_castSucc_castSucc,
      borderHerm_castSucc_last, z, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    simpa [Matrix.mulVec, dotProduct] using congrFun hG₀u j
  have hquad : star z ⬝ᵥ (borderHerm G₀ r a *ᵥ z) = 0 := by
    simp [dotProduct, Fin.sum_univ_castSucc, hmul, z]
  have hlast := congrFun (hG.dotProduct_mulVec_zero_iff.mp hquad) (Fin.last n)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, borderHerm_last_castSucc,
    borderHerm_last_last, z, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero,
    Pi.zero_apply] at hlast
  have hru : r ⬝ᵥ u = 0 := hlast
  calc (L₀⁻¹ *ᵥ star r) k
      = Pi.single k (1 : ℂ) ⬝ᵥ (L₀⁻¹ *ᵥ star r) := by simp
    _ = (Pi.single k (1 : ℂ) ᵥ* L₀⁻¹) ⬝ᵥ star r := Matrix.dotProduct_mulVec _ _ _
    _ = star u ⬝ᵥ star r := by
        have hsing : star (Pi.single k (1 : ℂ) : Fin n → ℂ) = Pi.single k (1 : ℂ) := by
          ext i
          by_cases hi : i = k <;> simp [hi]
        have hu : star u = star (Pi.single k (1 : ℂ) : Fin n → ℂ) ᵥ* L₀⁻¹ := by
          dsimp [u]
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [← hsing, ← hu]
    _ = star (r ⬝ᵥ u) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul, mul_comm]
    _ = 0 := by rw [hru, star_zero]

private lemma complex_borderHerm_eq_mul_diagonal_mul_conjTranspose {n : ℕ}
    {G₀ L₀ : Matrix (Fin n) (Fin n) ℂ} {d₀ : Fin n → ℝ}
    (h₀ : IsComplexSemidefLDLT G₀ L₀ d₀) {r : Fin n → ℂ} {a : ℂ} (ha : star a = a)
    (hcons : ∀ k : Fin n, d₀ k = 0 → (L₀⁻¹ *ᵥ star r) k = 0) :
    let ℓ := complexLdltBorderRow L₀ d₀ r
    let d_new : ℝ := a.re - ∑ k : Fin n, ‖ℓ k‖ ^ 2 * d₀ k
    borderHerm G₀ r a =
      borderLowerC L₀ ℓ * Matrix.diagonal (Fin.snoc (fun k ↦ (d₀ k : ℂ)) (d_new : ℂ)) *
        (borderLowerC L₀ ℓ)ᴴ := by
  intro ℓ d_new
  have ha_eq : ((a.re : ℝ) : ℂ) = a := Complex.conj_eq_iff_re.mp ha
  have hℓd : ∀ k : Fin n, (d₀ k : ℂ) * star (ℓ k) = (L₀⁻¹ *ᵥ star r) k :=
    fun k ↦ complexLdltBorderRow_star_mul_diag L₀ d₀ r (hcons k)
  have hLr : L₀ *ᵥ (L₀⁻¹ *ᵥ star r) = star r := by
    rw [Matrix.mulVec_mulVec, h₀.isUnitLowerTriangular.mul_inv, Matrix.one_mulVec]
  ext i j
  rw [complex_mul_diagonal_mul_conjTranspose_apply]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [borderHerm_last_last, borderLowerC_last_castSucc, borderLowerC_last_last,
      one_mul, star_one, mul_one]
    have hsq : ∑ k : Fin n, ℓ k * (d₀ k : ℂ) * star (ℓ k) =
        ((∑ k : Fin n, ‖ℓ k‖ ^ 2 * d₀ k : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : ℓ k * star (ℓ k) = ((‖ℓ k‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_right_comm, hmul, Complex.ofReal_pow]
    rw [hsq]
    dsimp [d_new]
    push_cast
    rw [ha_eq]
    ring
  · simp only [borderHerm_last_castSucc, borderLowerC_last_castSucc,
      borderLowerC_castSucc_castSucc, borderLowerC_last_last, borderLowerC_castSucc_last,
      star_zero, mul_zero, add_zero]
    have hj : (∑ k : Fin n, L₀ j' k * (d₀ k : ℂ) * star (ℓ k)) = star (r j') := by
      have hj' := congrFun hLr j'
      rw [Matrix.mulVec, dotProduct] at hj'
      simp only [Pi.star_apply] at hj'
      rw [← hj']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, hℓd k]
    have hstar := congrArg star hj
    rw [star_star, star_sum] at hstar
    rw [← hstar]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · simp only [borderHerm_castSucc_last, borderLowerC_castSucc_castSucc,
      borderLowerC_last_castSucc, borderLowerC_castSucc_last, borderLowerC_last_last,
      zero_mul, star_one, mul_one, add_zero]
    have hi := congrFun hLr i'
    rw [Matrix.mulVec, dotProduct] at hi
    simp only [Pi.star_apply] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, hℓd k]
  · simp only [borderHerm_castSucc_castSucc, borderLowerC_castSucc_castSucc,
      borderLowerC_castSucc_last, star_zero, mul_zero, add_zero]
    have hij := congrFun (congrFun h₀.eq_mul_diagonal_mul_conjTranspose i') j'
    rwa [complex_mul_diagonal_mul_conjTranspose_apply] at hij

/-- **Existence of canonical complex Hermitian semidefinite `LDLᴴ` factorization**: every complex
positive-semidefinite matrix `G : Matrix (Fin N) (Fin N) ℂ` admits a unit-lower-triangular `L`
and nonnegative real pivot vector `d` with zero-pivot normalization and `G = L * diag d * Lᴴ`. -/
theorem exists_isComplexSemidefLDLT {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.PosSemidef) :
    ∃ L d, IsComplexSemidefLDLT G L d := by
  induction N with
  | zero =>
    exact ⟨1, Fin.elim0, Matrix.isUnitLowerTriangular_one, fun i ↦ i.elim0, fun i _ ↦ i.elim0,
      Matrix.ext fun i ↦ i.elim0⟩
  | succ m ih =>
    let G₀ : Matrix (Fin m) (Fin m) ℂ := G.submatrix Fin.castSucc Fin.castSucc
    let r : Fin m → ℂ := fun j ↦ G (Fin.last m) j.castSucc
    let a : ℂ := G (Fin.last m) (Fin.last m)
    have hGeq : G = borderHerm G₀ r a := eq_borderHerm_of_isHermitian hG.isHermitian
    have hG' : (borderHerm G₀ r a).PosSemidef := hGeq ▸ hG
    obtain ⟨L₀, d₀, h₀⟩ := ih (hG.submatrix Fin.castSucc)
    have hcons : ∀ k : Fin m, d₀ k = 0 → (L₀⁻¹ *ᵥ star r) k = 0 :=
      fun _ hdk ↦ complex_borderHerm_zero_pivot_consistent h₀ hG' hdk
    let ℓ := complexLdltBorderRow L₀ d₀ r
    let d_new : ℝ := a.re - ∑ k : Fin m, ‖ℓ k‖ ^ 2 * d₀ k
    have ha : star a = a := hG.isHermitian.apply (Fin.last m) (Fin.last m)
    have hfac := complex_borderHerm_eq_mul_diagonal_mul_conjTranspose h₀ ha hcons
    dsimp only at hfac
    let L₁ := borderLowerC L₀ ℓ
    have hL₁ : L₁.IsUnitLowerTriangular :=
      isUnitLowerTriangular_borderLowerC h₀.isUnitLowerTriangular ℓ
    have hdiag : L₁⁻¹ * borderHerm G₀ r a * (L₁⁻¹)ᴴ =
        Matrix.diagonal (Fin.snoc (fun k ↦ (d₀ k : ℂ)) (d_new : ℂ)) :=
      inv_mul_complex_ldlt_mul_inv_conjTranspose hL₁ hfac
    have hDpsd : (Matrix.diagonal (Fin.snoc (fun k ↦ (d₀ k : ℂ)) (d_new : ℂ))).PosSemidef := by
      rw [← hdiag]
      exact hG'.mul_mul_conjTranspose_same L₁⁻¹
    have hd_new : 0 ≤ d_new := by
      have hnn := hDpsd.diag_nonneg (i := Fin.last m)
      simp only [Matrix.diagonal_apply_eq, Fin.snoc_last] at hnn
      exact (RCLike.nonneg_iff.mp hnn).1
    refine ⟨L₁, Fin.snoc d₀ d_new, hL₁,
      fun i ↦ Fin.lastCases (by simpa using hd_new) (fun i' ↦ by simpa using h₀.diag_nonneg i') i,
      fun i j hd hji ↦ ?_, ?_⟩
    · revert hd hji
      refine Fin.lastCases (fun _ hlt ↦ False.elim ((Fin.le_last i).not_gt hlt)) (fun j' ↦ ?_) j
      refine Fin.lastCases (fun hdj _ ↦ ?_) (fun i' hdj hlt ↦ ?_) i
      · simp only [Fin.snoc_castSucc] at hdj
        simp [L₁, ℓ, complexLdltBorderRow, hdj]
      · simp only [Fin.snoc_castSucc] at hdj
        simp only [L₁, borderLowerC_castSucc_castSucc]
        exact h₀.apply_eq_zero_of_diag_eq_zero hdj (Fin.castSucc_lt_castSucc_iff.mp hlt)
    · have hD :
          Matrix.diagonal (Fin.snoc (α := fun _ ↦ ℂ) (fun k ↦ (d₀ k : ℂ)) (d_new : ℂ)) =
            Matrix.diagonal (fun i ↦ ((Fin.snoc (α := fun _ ↦ ℝ) d₀ d_new i : ℝ) : ℂ)) := by
        congr 1
        ext i
        cases i using Fin.lastCases with
        | cast i' => simp
        | last => simp [d_new]
      rw [hGeq, hfac, hD]

/-- **Unconditional unpivoted `LU` factorization of any complex PSD matrix**: every
`G : Matrix (Fin N) (Fin N) ℂ` with `G.PosSemidef` factors as `G = L * U` with `L` unit lower
triangular and `U` upper triangular. -/
theorem exists_unitLower_mul_upper_eq_of_posSemidef {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.PosSemidef) :
    ∃ L U : Matrix (Fin N) (Fin N) ℂ,
      L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ G = L * U := by
  obtain ⟨L, d, hLDLT⟩ := exists_isComplexSemidefLDLT hG
  refine ⟨L, Matrix.diagonal (fun i ↦ (d i : ℂ)) * Lᴴ, hLDLT.isUnitLowerTriangular, ?_, ?_⟩
  · have hdiag : (Matrix.diagonal fun i ↦ (d i : ℂ)).IsUpperTriangular := by
      intro i j hij
      exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
    have hLH : Lᴴ.IsUpperTriangular := fun i j (hij : j < i) ↦ by
      rw [Matrix.conjTranspose_apply, hLDLT.isUnitLowerTriangular.apply_of_lt hij, star_zero]
    exact hdiag.mul hLH
  · rw [hLDLT.eq_mul_diagonal_mul_conjTranspose, Matrix.mul_assoc]

/-- **Unconditional unpivoted `LU` factorization of `A * Aᴴ`**: for any matrix
`A : Matrix (Fin N) M ℂ`, there exist unit-lower-triangular `L` and upper-triangular `U` with
`A * Aᴴ = L * U`. -/
theorem exists_unitLower_mul_upper_eq_self_mul_conjTranspose {N : ℕ} {M : Type*} [Fintype M]
    (A : Matrix (Fin N) M ℂ) :
    ∃ L U : Matrix (Fin N) (Fin N) ℂ,
      L.IsUnitLowerTriangular ∧ U.IsUpperTriangular ∧ A * Aᴴ = L * U :=
  exists_unitLower_mul_upper_eq_of_posSemidef (Matrix.posSemidef_self_mul_conjTranspose A)

/-- Canonical unit-lower-triangular factor `L` in the unpivoted factorization `A * Aᴴ = L * U`. -/
noncomputable def nonEquispacedLower {M : Type*} [Fintype M] {N : ℕ} (A : Matrix (Fin N) M ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (exists_unitLower_mul_upper_eq_self_mul_conjTranspose A).choose

/-- Canonical upper-triangular factor `U` in the unpivoted factorization `A * Aᴴ = L * U`. -/
noncomputable def nonEquispacedUpper {M : Type*} [Fintype M] {N : ℕ} (A : Matrix (Fin N) M ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (exists_unitLower_mul_upper_eq_self_mul_conjTranspose A).choose_spec.choose

/-- `nonEquispacedLower A` is unit lower triangular. -/
theorem nonEquispacedLower_isUnitLowerTriangular {M : Type*} [Fintype M] {N : ℕ}
    (A : Matrix (Fin N) M ℂ) : (nonEquispacedLower A).IsUnitLowerTriangular :=
  (exists_unitLower_mul_upper_eq_self_mul_conjTranspose A).choose_spec.choose_spec.1

/-- `nonEquispacedUpper A` is upper triangular. -/
theorem nonEquispacedUpper_isUpperTriangular {M : Type*} [Fintype M] {N : ℕ}
    (A : Matrix (Fin N) M ℂ) : (nonEquispacedUpper A).IsUpperTriangular :=
  (exists_unitLower_mul_upper_eq_self_mul_conjTranspose A).choose_spec.choose_spec.2.1

/-- Canonical unpivoted `LU` identity `A * Aᴴ = nonEquispacedLower A * nonEquispacedUpper A`. -/
theorem nonEquispacedLower_mul_nonEquispacedUpper {M : Type*} [Fintype M] {N : ℕ}
    (A : Matrix (Fin N) M ℂ) :
    A * Aᴴ = nonEquispacedLower A * nonEquispacedUpper A :=
  (exists_unitLower_mul_upper_eq_self_mul_conjTranspose A).choose_spec.choose_spec.2.2

/-- Joint specification of `nonEquispacedLower A` and `nonEquispacedUpper A`. -/
theorem nonEquispacedLower_nonEquispacedUpper_spec {M : Type*} [Fintype M] {N : ℕ}
    (A : Matrix (Fin N) M ℂ) :
    (nonEquispacedLower A).IsUnitLowerTriangular ∧ (nonEquispacedUpper A).IsUpperTriangular ∧
      A * Aᴴ = nonEquispacedLower A * nonEquispacedUpper A :=
  ⟨nonEquispacedLower_isUnitLowerTriangular A, nonEquispacedUpper_isUpperTriangular A,
    nonEquispacedLower_mul_nonEquispacedUpper A⟩

end ComplexSemidefLDLT

section StabilizedKailath

/-- **Unconditional invertibility of `1 + W * (A * Aᴴ)`**: holds for every positive-semidefinite
`W` (including singular weights) and every `A`. -/
theorem isUnit_one_add_mul_self_mul_conjTranspose {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosSemidef) (A : Matrix N M ℂ) :
    IsUnit (1 + W * (A * Aᴴ)) := by
  let S : Matrix N N ℂ := CFC.sqrt W
  have hSS : S * S = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have hSH : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian
  have hdet : (1 + W * (A * Aᴴ)).det = (1 + (S * A) * (S * A)ᴴ).det := by
    rw [← hSS, Matrix.mul_assoc S S (A * Aᴴ), Matrix.det_one_add_mul_comm,
      Matrix.conjTranspose_mul, hSH.eq]
    simp only [Matrix.mul_assoc]
  have hpos : (1 + (S * A) * (S * A)ᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose (S * A))
  rw [Matrix.isUnit_iff_isUnit_det, hdet, ← Matrix.isUnit_iff_isUnit_det]
  exact hpos.isUnit

/-- **Unconditional capacitance invertibility (`1 + U * W * L`)**: for every positive-semidefinite
(possibly singular) `W` and any factorization `A * Aᴴ = L * U`, `1 + U * W * L` is a unit. -/
theorem isUnit_one_add_mul_mul_of_posSemidef {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosSemidef) {A : Matrix N M ℂ} {L U : Matrix N N ℂ}
    (hLU : A * Aᴴ = L * U) :
    IsUnit (1 + U * W * L) := by
  have hdet : (1 + U * W * L).det = (1 + W * (A * Aᴴ)).det := by
    rw [Matrix.mul_assoc U W L, Matrix.det_one_add_mul_comm, Matrix.mul_assoc W L U, ← hLU]
  rw [Matrix.isUnit_iff_isUnit_det, hdet, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_one_add_mul_self_mul_conjTranspose hW A

/-- **Stabilized Kailath identity (Section 4.1.2, Eq. (57) extended to singular weights)**: for
every positive-semidefinite (possibly singular) `W` and any factorization `A * Aᴴ = L * U`,
`(1 + W * (A * Aᴴ))⁻¹ * W = W - W * L * (1 + U * W * L)⁻¹ * U * W`. -/
theorem stabilized_kailath_eq {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosSemidef) {A : Matrix N M ℂ} {L U : Matrix N N ℂ}
    (hLU : A * Aᴴ = L * U) :
    (1 + W * (A * Aᴴ))⁻¹ * W = W - W * L * (1 + U * W * L)⁻¹ * U * W := by
  have hM : IsUnit (1 + W * (A * Aᴴ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_self_mul_conjTranspose hW A)
  have hC : IsUnit (1 + U * W * L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_mul_of_posSemidef hW hLU)
  let K : Matrix N N ℂ := (1 + U * W * L)⁻¹
  have hCK : (1 + U * W * L) * K = 1 := Matrix.mul_nonsing_inv _ hC
  have hprod : (1 + W * (A * Aᴴ)) * (W - W * L * K * U * W) = W := by
    calc (1 + W * (A * Aᴴ)) * (W - W * L * K * U * W)
        = (W + W * (L * U) * W) -
            (W * L * K * U * W + W * (L * U) * (W * L * K * U * W)) := by
          rw [hLU, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.one_mul]
      _ = (W + W * L * U * W) - W * L * ((1 + U * W * L) * K) * U * W := by
          congr 1
          · simp only [Matrix.mul_assoc]
          · rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = (W + W * L * U * W) - W * L * U * W := by
          rw [hCK, Matrix.mul_one]
      _ = W := add_sub_cancel_right _ _
  calc (1 + W * (A * Aᴴ))⁻¹ * W
      = (1 + W * (A * Aᴴ))⁻¹ * ((1 + W * (A * Aᴴ)) * (W - W * L * K * U * W)) := by
          rw [hprod]
    _ = ((1 + W * (A * Aᴴ))⁻¹ * (1 + W * (A * Aᴴ))) * (W - W * L * K * U * W) :=
          (Matrix.mul_assoc _ _ _).symm
    _ = W - W * L * K * U * W := by rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]

/-- **Kailath/LU formula (Section 4.1.2, Eq. (57)) for positive-definite `W`**: whenever
`W.PosDef` and `A * Aᴴ = L * U`, `(W⁻¹ + A * Aᴴ)⁻¹ = W - W * L * (1 + U * W * L)⁻¹ * U * W`. -/
theorem posDef_inv_add_lu_eq_kailath {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {A : Matrix N M ℂ} {L U : Matrix N N ℂ}
    (hLU : A * Aᴴ = L * U) :
    (W⁻¹ + A * Aᴴ)⁻¹ = W - W * L * (1 + U * W * L)⁻¹ * U * W := by
  let _ : Invertible W := hW.isUnit.invertible
  have hWinv_inv : (W⁻¹)⁻¹ = W := Matrix.inv_inv_of_invertible W
  have hC : IsUnit (1 + U * (W⁻¹)⁻¹ * L) := by
    rw [hWinv_inv]
    exact isUnit_one_add_mul_mul_of_posSemidef hW.posSemidef hLU
  have hk := kailath_identity L U hW.inv.isUnit hC
  rw [hWinv_inv, ← hLU] at hk
  exact hk

/-- **Non-equispaced optimal iNFFT solution via Kailath/LU (Section 4.1.2, Eq. (58) with left
matrix-vector action)**: for positive-definite `W` and `A * Aᴴ = L * U`,
`(W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) = (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y)`. -/
theorem nonEquispaced_infft_sol_eq_kailath {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {A : Matrix N M ℂ} {L U : Matrix N N ℂ}
    (hLU : A * Aᴴ = L * U) (y : M → ℂ) :
    (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) = (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y) := by
  rw [posDef_inv_add_lu_eq_kailath hW hLU]

/-- Canonical `Fin N` specialization of `nonEquispaced_infft_sol_eq_kailath` using the unpivoted
`LDLᴴ`-derived factors `nonEquispacedLower A` and `nonEquispacedUpper A`. -/
theorem nonEquispaced_infft_sol_eq_kailath_canonical {M : Type*} [Fintype M] {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosDef) (A : Matrix (Fin N) M ℂ) (y : M → ℂ) :
    (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) =
      (W - W * nonEquispacedLower A *
        (1 + nonEquispacedUpper A * W * nonEquispacedLower A)⁻¹ *
        nonEquispacedUpper A * W) *ᵥ (A *ᵥ y) :=
  nonEquispaced_infft_sol_eq_kailath hW (nonEquispacedLower_mul_nonEquispacedUpper A) y

/-- **Regularized normal equation for singular or positive-semidefinite weights**: for ANY
`W.PosSemidef` (including weights vanishing on boundary frequencies) and `A * Aᴴ = L * U`, the
stabilized Kailath vector `fhat := (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y)` solves
`(1 + W * (A * Aᴴ)) *ᵥ fhat = W *ᵥ (A *ᵥ y)`. -/
theorem stabilized_kailath_mulVec_normal_eq {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosSemidef) {A : Matrix N M ℂ} {L U : Matrix N N ℂ}
    (hLU : A * Aᴴ = L * U) (y : M → ℂ) :
    let fhat := (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y)
    (1 + W * (A * Aᴴ)) *ᵥ fhat = W *ᵥ (A *ᵥ y) := by
  intro fhat
  have hM : IsUnit (1 + W * (A * Aᴴ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_self_mul_conjTranspose hW A)
  dsimp [fhat]
  rw [← stabilized_kailath_eq hW hLU, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]

/-- Uniqueness of the regularized normal equation solution for any positive-semidefinite `W`. -/
theorem stabilized_kailath_mulVec_normal_eq_iff {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosSemidef) {A : Matrix N M ℂ}
    {L U : Matrix N N ℂ} (hLU : A * Aᴴ = L * U) (y : M → ℂ) (fhat : N → ℂ) :
    (1 + W * (A * Aᴴ)) *ᵥ fhat = W *ᵥ (A *ᵥ y) ↔
      fhat = (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y) := by
  have hM : IsUnit (1 + W * (A * Aᴴ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_self_mul_conjTranspose hW A)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv_rhs =>
      rw [← stabilized_kailath_eq hW hLU, ← Matrix.mulVec_mulVec, ← h, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  · rw [h]
    exact stabilized_kailath_mulVec_normal_eq hW hLU y

end StabilizedKailath

/-! ### 5. Intended-Domain `2 × 2` Concrete Sanity Witnesses -/

section SanityWitnesses

private lemma nonEquispaced_witness_mul_conjTranspose_ne :
    let A := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
    A * Aᴴ ≠ ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) := by
  intro A hEq
  have h01 := congrFun (congrFun hEq 0) 1
  simp only [A, Matrix.mul_apply, Fin.sum_univ_two, ndftTypeIMatrix_apply,
    ndftTypeIMatrix_conjTranspose_apply, centeredIdx_apply, Matrix.smul_apply] at h01
  norm_num at h01
  have hpi : 2 * Real.pi * Complex.I * (1 / 6 : ℂ) = (((Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [hpi] at h01
  have hre := congrArg Complex.re h01
  rw [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three,
    Complex.zero_re] at hre
  norm_num at hre

/-- **Intended-domain `2 × 2` non-equispaced Sobolev iNFFT witness**: using
`A = ndftTypeIMatrix 1 2 ![0, 1 / 3]` and positive diagonal Sobolev weights
`W = diagonal (sobolevTrigWeight 1 1 (1 / 100) ∘ centeredIdx 1)`, `A * Aᴴ ≠ 2 • 1`, `W.PosDef`,
`(W⁻¹ + A * Aᴴ).PosDef`, `IsUnit (1 + nonEquispacedUpper A * W * nonEquispacedLower A)`, and the
Kailath solution uniquely minimizes `infftObjective W A ![1, 0]`. -/
theorem nonEquispaced_two_by_two_sobolev_witness :
    Nontrivial (Fin (2 * 1)) ∧
      let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
      let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
        Matrix.diagonal fun k ↦ (sobolevTrigWeight 1 1 (1 / 100) (centeredIdx 1 k) : ℂ)
      let y : Fin 2 → ℂ := ![1, 0]
      let L := nonEquispacedLower A
      let U := nonEquispacedUpper A
      let fStar := (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y)
      A * Aᴴ ≠ ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) ∧
        W.PosDef ∧
        (W⁻¹ + A * Aᴴ).PosDef ∧
        IsUnit (1 + U * W * L) ∧
        fStar = (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) ∧
        IsLeast (Set.range (infftObjective W A y)) (infftObjective W A y fStar) ∧
        ∀ fhat, infftObjective W A y fhat = infftObjective W A y fStar ↔ fhat = fStar := by
  refine ⟨inferInstance, ?_⟩
  let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
  let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
    Matrix.diagonal fun k ↦ (sobolevTrigWeight 1 1 (1 / 100) (centeredIdx 1 k) : ℂ)
  let y : Fin 2 → ℂ := ![1, 0]
  let L := nonEquispacedLower A
  let U := nonEquispacedUpper A
  let fStar := (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y)
  have hW : W.PosDef := posDef_diagonal_ofReal_iff.mpr fun k ↦
    sobolevTrigWeight_pos one_pos 1 (by norm_num : (0 : ℝ) < 1 / 100) (centeredIdx_mem_Ico 1 k)
  have hf : fStar = (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) :=
    (nonEquispaced_infft_sol_eq_kailath_canonical hW A y).symm
  refine ⟨nonEquispaced_witness_mul_conjTranspose_ne, hW,
    posDef_inv_add_self_mul_conjTranspose hW A,
    isUnit_one_add_mul_mul_of_posSemidef hW.posSemidef
      (nonEquispacedLower_mul_nonEquispacedUpper A),
    hf, ?_, ?_⟩
  · simpa only [← hf] using isLeast_infftObjective hW A y
  · intro fhat
    simpa only [← hf] using infftObjective_eq_min_iff hW A y fhat

/-- **Intended-domain `2 × 2` equispaced modified Fejér iNFFT witness**: using `dftMatrix 1 1`,
`modifiedFejerWeight 1` (`= diagonal ![1 / 2, 1 / 2]`), and `y = ![1, 3]`, the Searle formula
evaluates explicitly to `![1 / 2, 1]` and minimizes `infftObjective W (dftMatrix 1 1) ![1, 3]`. -/
theorem equispaced_two_by_two_fejer_witness :
    let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.diagonal fun k ↦ (modifiedFejerWeight 1 (centeredIdx 1 k) : ℂ)
    W = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] ∧
      W.PosDef ∧
      (W⁻¹ + dftMatrix 1 1 * (dftMatrix 1 1)ᴴ)⁻¹ *ᵥ (dftMatrix 1 1 *ᵥ ![1, 3]) =
        ![(1 / 2 : ℂ), 1] ∧
      IsLeast (Set.range (infftObjective W (dftMatrix 1 1) ![1, 3]))
        (infftObjective W (dftMatrix 1 1) ![1, 3] ![(1 / 2 : ℂ), 1]) := by
  let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
    Matrix.diagonal fun k ↦ (modifiedFejerWeight 1 (centeredIdx 1 k) : ℂ)
  have hw : ∀ k : Fin (2 * 1), modifiedFejerWeight 1 (centeredIdx 1 k) = 1 / 2 := by
    intro k
    fin_cases k <;> norm_num [modifiedFejerWeight_def, centeredIdx_apply]
  have hWeq : W = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
    have h0 : modifiedFejerWeight 1 (-1) = 1 / 2 := by norm_num [modifiedFejerWeight_def]
    have h1 : modifiedFejerWeight 1 0 = 1 / 2 := by norm_num [modifiedFejerWeight_def]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · fin_cases i <;> simp [W, centeredIdx_apply, h0, h1]
    · simp [W, hij]
  have hW : W.PosDef := posDef_diagonal_ofReal_iff.mpr fun k ↦
    modifiedFejerWeight_pos one_pos (centeredIdx_mem_Ico 1 k)
  have hsol : (W⁻¹ + dftMatrix 1 1 * (dftMatrix 1 1)ᴴ)⁻¹ *ᵥ (dftMatrix 1 1 *ᵥ ![1, 3]) =
      ![(1 / 2 : ℂ), 1] := by
    ext k
    rw [equispaced_infft_sol_diagonal_apply le_rfl (fun i ↦ by rw [hw i]; norm_num) ![1, 3] k,
      dftMatrix_one_one_mulVec_witness.1, hw k]
    fin_cases k <;> norm_num
  refine ⟨hWeq, hW, hsol, ?_⟩
  simpa only [hsol] using isLeast_infftObjective hW (dftMatrix 1 1) ![1, 3]

/-- **Intended-domain `2 × 2` singular-weight stabilized Kailath witness**: with singular diagonal
weight `W = diagonal ![1, 0]` (`W.PosSemidef`, `¬ W.PosDef`) and `A = ndftTypeIMatrix 1 2 ![0, 1 /
3]`, `1 + U * W * L` remains invertible and the stabilized Kailath solve satisfies the regularized
normal equation `(1 + W * (A * Aᴴ)) *ᵥ fhat = W *ᵥ (A *ᵥ ![1, 2])`. -/
theorem singular_weight_kailath_witness :
    let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
    let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
    let L := nonEquispacedLower A
    let U := nonEquispacedUpper A
    let fhat := (W - W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ ![1, 2])
    W.PosSemidef ∧ ¬ W.PosDef ∧ IsUnit (1 + U * W * L) ∧
      (1 + W * (A * Aᴴ)) *ᵥ fhat = W *ᵥ (A *ᵥ ![1, 2]) := by
  let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
  let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
  have hW_psd : W.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> simp
  have hW_not_pd : ¬ W.PosDef := by
    intro hpd
    have h1 : (0 : ℂ) < W 1 1 := hpd.diag_pos
    simp [W] at h1
  exact ⟨hW_psd, hW_not_pd,
    isUnit_one_add_mul_mul_of_posSemidef hW_psd (nonEquispacedLower_mul_nonEquispacedUpper A),
    stabilized_kailath_mulVec_normal_eq hW_psd (nonEquispacedLower_mul_nonEquispacedUpper A)
      ![1, 2]⟩

end SanityWitnesses

end Papers.arxiv_2310_15310
