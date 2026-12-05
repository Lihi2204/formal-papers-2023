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

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import Mathlib.Analysis.Matrix.Order

/-!
# Least-Squares iNFFT Objectives, Optimal Interpolation, and Admissible Kernels (§§2.3 & 2.5)

This module formalizes Sections 2.3 and 2.5 of `arXiv:2310.15310v3` (`main.tex`):

1. **Weighted least-squares residual (Section 2.3, Theorem 2.4, Eq. (13))**:
   `weightedResidualNormSq`, its diagonal-weight expansion `weightedResidualNormSq_diagonal`,
   direct equivalence with
   `Matrix.IsLeastSquaresSol (W * Aᴴ) (W.toEuclideanLin (WithLp.toLp 2 f)) (WithLp.toLp 2 h)`,
   the Moore–Penrose minimizer `isLeast_weightedResidualNormSq_pinv`, normal-equation
   characterization `weightedResidualNormSq_isLeast_iff_normal_eq`, and unique minimum-norm
   minimizer `existsUnique_weightedResidualNormSq_min_norm`.
2. **Constrained optimal interpolation (Section 2.3, Theorem 2.3, Eq. (12); Section 2.5,
   Eqs. (14)–(17))**: `weightedSpectralEnergy`, its diagonal form
   `weightedSpectralEnergy_diagonal_pos`, the constrained minimum-norm solves
   `constrainedMinNormSolPinv` and `constrainedMinNormSol`, exact feasibility
   `conjTranspose_mulVec_constrainedMinNormSolPinv` (proved over `ℂ` via the complex spectral
   square root `CFC.sqrt W` and `Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose`),
   Pythagorean energy splitting `weightedSpectralEnergy_eq_add_sub`, global constrained optimality
   and uniqueness (`isLeast_weightedSpectralEnergy_constrainedMinNormSolPinv`,
   `eq_constrainedMinNormSolPinv_iff_weightedSpectralEnergy_eq`), and Gram invertibility under
   injective `A.mulVec` (`isUnit_conjTranspose_mul_posDef_mul_of_mulVec_injective`).
3. **Admissible weight functions, modified Fejér kernel, and Sobolev kernel (Section 2.5,
   Eqs. (18)–(23))**: `IsAdmissibleWeight` (bounded variation of the `(β - 1)`-st derivative on
   `(-1 / 2, 1 / 2)`, support in `[-1 / 2, 1 / 2]`, nonnegativity, and unit `L^1` integral) with
   concrete witness `isAdmissibleWeight_tent_two`; the modified Fejér kernel `modifiedFejerKernel`
   defined via `AddCircle.circleFejerKernel` together with `modifiedFejerKernel_eq_formula`,
   positive Fourier weights `modifiedFejerWeight` on `Finset.Ico (-m) m` summing to `1`, and
   continuity; and the Sobolev weight `sobolevWeight` (Eq. (22)) and kernel `sobolevKernel`
   (Eq. (23)) with both the literal oscillatory normalization `kernelOscNorm` /
   `sobolevKernelLiteral` (and its collapse theorem `sobolevKernelLiteral_collapse`) and the
   repaired scalar discrete `L^1` normalization `sobolevDiscreteL1Norm` / `sobolevKernel`.

## Main declarations

- `Papers.arxiv_2310_15310.weightedResidualNormSq`,
  `Papers.arxiv_2310_15310.weightedResidualNormSq_diagonal`,
  `Papers.arxiv_2310_15310.isLeastSquaresSol_weightedResidualNormSq_iff`,
  `Papers.arxiv_2310_15310.isLeast_weightedResidualNormSq_pinv`,
  `Papers.arxiv_2310_15310.weightedResidualNormSq_isLeast_iff_normal_eq`,
  `Papers.arxiv_2310_15310.existsUnique_weightedResidualNormSq_min_norm`.
- `Papers.arxiv_2310_15310.weightedSpectralEnergy`,
  `Papers.arxiv_2310_15310.weightedSpectralEnergy_diagonal_pos`,
  `Papers.arxiv_2310_15310.constrainedMinNormSolPinv`,
  `Papers.arxiv_2310_15310.constrainedMinNormSol`,
  `Papers.arxiv_2310_15310.constrainedMinNormSolPinv_eq_constrainedMinNormSol`,
  `Papers.arxiv_2310_15310.conjTranspose_mulVec_constrainedMinNormSolPinv`,
  `Papers.arxiv_2310_15310.weightedSpectralEnergy_eq_add_sub`,
  `Papers.arxiv_2310_15310.isLeast_weightedSpectralEnergy_constrainedMinNormSolPinv`,
  `Papers.arxiv_2310_15310.eq_constrainedMinNormSolPinv_iff_weightedSpectralEnergy_eq`,
  `Papers.arxiv_2310_15310.isUnit_conjTranspose_mul_posDef_mul_of_mulVec_injective`.
- `Papers.arxiv_2310_15310.IsAdmissibleWeight`,
  `Papers.arxiv_2310_15310.isAdmissibleWeight_tent_two`,
  `Papers.arxiv_2310_15310.modifiedFejerFormula`, `Papers.arxiv_2310_15310.modifiedFejerWeight`,
  `Papers.arxiv_2310_15310.modifiedFejerKernel`,
  `Papers.arxiv_2310_15310.modifiedFejerKernel_eq_formula`,
  `Papers.arxiv_2310_15310.modifiedFejerKernel_eq_sum`,
  `Papers.arxiv_2310_15310.modifiedFejerKernel_zero`,
  `Papers.arxiv_2310_15310.sum_modifiedFejerWeight_eq_one`,
  `Papers.arxiv_2310_15310.continuous_modifiedFejerKernel`.
- `Papers.arxiv_2310_15310.sobolevRawWeight`, `Papers.arxiv_2310_15310.sobolevRawWeightGen`,
  `Papers.arxiv_2310_15310.sobolevNormConst`, `Papers.arxiv_2310_15310.sobolevWeight`,
  `Papers.arxiv_2310_15310.kernelOscNorm`, `Papers.arxiv_2310_15310.sobolevKernelLiteral`,
  `Papers.arxiv_2310_15310.sobolevKernelLiteral_collapse`,
  `Papers.arxiv_2310_15310.sobolevDiscreteL1Norm`, `Papers.arxiv_2310_15310.sobolevKernel`,
  `Papers.arxiv_2310_15310.sobolevKernel_zero`, `Papers.arxiv_2310_15310.sobolevTrigWeight`,
  `Papers.arxiv_2310_15310.sobolevKernel_eq_sum`,
  `Papers.arxiv_2310_15310.continuous_sobolevKernel`.

## Source correspondence

- `main.tex` (`arXiv:2310.15310v3`):
  - Section 2.3, Theorem 2.4, Eq. (13): `weightedResidualNormSq`,
    `weightedResidualNormSq_diagonal`, `isLeastSquaresSol_weightedResidualNormSq_iff`,
    `isLeast_weightedResidualNormSq_pinv`, `weightedResidualNormSq_isLeast_iff_normal_eq`,
    `existsUnique_weightedResidualNormSq_min_norm`.
  - Section 2.3, Theorem 2.3, Eq. (12), and Section 2.5, Eqs. (14)–(17): `weightedSpectralEnergy`,
    `weightedSpectralEnergy_diagonal_pos`, `constrainedMinNormSolPinv`, `constrainedMinNormSol`,
    `conjTranspose_mulVec_constrainedMinNormSolPinv`, `weightedSpectralEnergy_eq_add_sub`,
    `isLeast_weightedSpectralEnergy_constrainedMinNormSolPinv`,
    `eq_constrainedMinNormSolPinv_iff_weightedSpectralEnergy_eq`,
    `isUnit_conjTranspose_mul_posDef_mul_of_mulVec_injective`.
  - Section 2.5, Eqs. (18)–(23) (admissible weights, `B_{2,N}`, `||g||_{1,N}`,
    `g_{\alpha,\beta,\gamma}`, and `S_{\alpha,\beta,\gamma,N}`): `IsAdmissibleWeight`,
    `isAdmissibleWeight_tent_two`, `modifiedFejerFormula`, `modifiedFejerWeight`,
    `modifiedFejerKernel`, `sobolevRawWeight`, `sobolevRawWeightGen`, `sobolevNormConst`,
    `sobolevWeight`, `kernelOscNorm`, `sobolevKernelLiteral`, `sobolevKernelLiteral_collapse`,
    `sobolevDiscreteL1Norm`, `sobolevKernel`.

## Formalization notes

- In `main.tex` (Section 2.5, Eqs. (21) and (23)), the discrete kernel norm `||g||_{1,N}` is
  printed with the oscillatory factor `e^{2\pi \mathbf{i} k x}`, making `sobolevKernelLiteral`
  cancel the trigonometric sum and collapse to `(1 + e^{-2\pi \mathbf{i} x}) / 2` whenever
  `kernelOscNorm` is nonzero (`sobolevKernelLiteral_collapse`,
  `exists_sobolevKernelLiteral_ne_sobolevKernel`); we also formalize the repaired scalar
  `L^1`-normalized kernel `sobolevKernel` using `sobolevDiscreteL1Norm`.
- `sobolevRawWeightGen` formalizes the general exponent `β` in Eq. (22), while `sobolevRawWeight`
  and `sobolevWeight` specialize to `β = 2`.
- Throughout Sections 2.3 and 2.5, the frequency index range `k = -N/2, \dots, N/2 - 1` implicitly
  takes `N = 2m` (respectively `N = 2n_0`) to be even.
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2310_15310

/-! ### 1. Weighted Least-Squares Residual (Section 2.3, Theorem 2.4, Eq. (13)) -/

section WeightedLeastSquares

/-- Squared weighted Euclidean residual `‖W (Aᴴ h - f)‖_2^2` for the adjoint NDFT least-squares
objective (Section 2.3, Theorem 2.4, Eq. (13)). -/
noncomputable def weightedResidualNormSq {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) : ℝ :=
  ‖WithLp.toLp 2 (W *ᵥ (Aᴴ *ᵥ h - f))‖ ^ 2

/-- Definitional formula for `weightedResidualNormSq`. -/
theorem weightedResidualNormSq_def {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    weightedResidualNormSq W A f h = ‖WithLp.toLp 2 (W *ᵥ (Aᴴ *ᵥ h - f))‖ ^ 2 := rfl

/-- Euclidean linear-map form of `weightedResidualNormSq`. -/
theorem weightedResidualNormSq_eq_toEuclideanLin {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    weightedResidualNormSq W A f h =
      ‖W.toEuclideanLin (Aᴴ.toEuclideanLin (WithLp.toLp 2 h) - WithLp.toLp 2 f)‖ ^ 2 := by
  rw [weightedResidualNormSq_def]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_sub]

/-- Sign-reversed residual `‖W (f - Aᴴ h)‖_2^2` agrees with `weightedResidualNormSq`. -/
theorem weightedResidualNormSq_eq_sub {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    weightedResidualNormSq W A f h = ‖WithLp.toLp 2 (W *ᵥ (f - Aᴴ *ᵥ h))‖ ^ 2 := by
  rw [weightedResidualNormSq_def, ← neg_sub f (Aᴴ *ᵥ h), Matrix.mulVec_neg]
  change ‖-WithLp.toLp 2 (W *ᵥ (f - Aᴴ *ᵥ h))‖ ^ 2 = ‖WithLp.toLp 2 (W *ᵥ (f - Aᴴ *ᵥ h))‖ ^ 2
  rw [norm_neg]

/-- Zero weight matrix annihilates `weightedResidualNormSq`. -/
@[simp, grind =]
theorem weightedResidualNormSq_zero_weight {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    weightedResidualNormSq 0 A f h = 0 := by
  simp [weightedResidualNormSq_def]

/-- `weightedResidualNormSq` is always nonnegative. -/
theorem weightedResidualNormSq_nonneg {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    0 ≤ weightedResidualNormSq W A f h :=
  sq_nonneg _

/-- Diagonal-weight coordinate expansion of `weightedResidualNormSq`. -/
theorem weightedResidualNormSq_diagonal {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N]
    (w : M → ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    weightedResidualNormSq (Matrix.diagonal w) A f h =
      ∑ j : M, ‖w j‖ ^ 2 * ‖(Aᴴ *ᵥ h) j - f j‖ ^ 2 := by
  rw [weightedResidualNormSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mulVec_diagonal, mul_pow]

/-- Exact equivalence between minimizing `weightedResidualNormSq W A f` and
`Matrix.IsLeastSquaresSol (W * Aᴴ) (W.toEuclideanLin (WithLp.toLp 2 f)) (WithLp.toLp 2 h)`. -/
theorem isLeastSquaresSol_weightedResidualNormSq_iff {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    IsLeast (Set.range (weightedResidualNormSq W A f)) (weightedResidualNormSq W A f h) ↔
      Matrix.IsLeastSquaresSol (W * Aᴴ) (W.toEuclideanLin (WithLp.toLp 2 f))
        (WithLp.toLp 2 h) := by
  have hnorm (h' : N → ℂ) :
      weightedResidualNormSq W A f h' =
        ‖(W * Aᴴ).toEuclideanLin (WithLp.toLp 2 h') - W.toEuclideanLin (WithLp.toLp 2 f)‖ ^ 2 := by
    rw [weightedResidualNormSq_eq_toEuclideanLin]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub]
  refine ⟨fun ⟨_, hmin⟩ y ↦ ?_, fun hsol ↦ ⟨⟨h, rfl⟩, ?_⟩⟩
  · have hle : weightedResidualNormSq W A f h ≤ weightedResidualNormSq W A f y.ofLp :=
      hmin ⟨y.ofLp, rfl⟩
    have hy : WithLp.toLp 2 y.ofLp = y := WithLp.toLp_ofLp 2 y
    rw [hnorm h, hnorm y.ofLp, hy] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  · rintro _ ⟨h', rfl⟩
    rw [hnorm h, hnorm h']
    exact pow_le_pow_left₀ (norm_nonneg _) (hsol (WithLp.toLp 2 h')) 2

/-- The Moore–Penrose pseudoinverse solve `(W * Aᴴ).pinv *ᵥ (W *ᵥ f)` minimizes
`weightedResidualNormSq W A f`. -/
theorem isLeast_weightedResidualNormSq_pinv {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) :
    IsLeast (Set.range (weightedResidualNormSq W A f))
      (weightedResidualNormSq W A f ((W * Aᴴ).pinv *ᵥ (W *ᵥ f))) := by
  classical
  rw [isLeastSquaresSol_weightedResidualNormSq_iff]
  have hsol := Matrix.isLeastSquaresSol_pinv (W * Aᴴ) (W.toEuclideanLin (WithLp.toLp 2 f))
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hsol

/-- **Normal-equation characterization** of weighted least-squares minimizers: `h` minimizes
`weightedResidualNormSq W A f` if and only if `(A * Wᴴ * W * Aᴴ) *ᵥ h = (A * Wᴴ * W) *ᵥ f`. -/
theorem weightedResidualNormSq_isLeast_iff_normal_eq {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) (h : N → ℂ) :
    IsLeast (Set.range (weightedResidualNormSq W A f)) (weightedResidualNormSq W A f h) ↔
      (A * Wᴴ * W * Aᴴ) *ᵥ h = (A * Wᴴ * W) *ᵥ f := by
  classical
  rw [isLeastSquaresSol_weightedResidualNormSq_iff, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  have hmat : (W * Aᴴ)ᴴ * (W * Aᴴ) = A * Wᴴ * W * Aᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hrhs : (W * Aᴴ)ᴴ *ᵥ (W.toEuclideanLin (WithLp.toLp 2 f)).ofLp = (A * Wᴴ * W) *ᵥ f := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    change (A * Wᴴ) *ᵥ (W *ᵥ f) = (A * Wᴴ * W) *ᵥ f
    rw [Matrix.mulVec_mulVec]
  change ((W * Aᴴ)ᴴ * (W * Aᴴ)) *ᵥ h = (W * Aᴴ)ᴴ *ᵥ (W.toEuclideanLin (WithLp.toLp 2 f)).ofLp ↔ _
  rw [hmat, hrhs]

/-- Existence and uniqueness of the minimum Euclidean norm least-squares minimizer of
`weightedResidualNormSq W A f`. -/
theorem existsUnique_weightedResidualNormSq_min_norm {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) :
    ∃! h : N → ℂ,
      IsLeast (Set.range (weightedResidualNormSq W A f)) (weightedResidualNormSq W A f h) ∧
        ∀ h' : N → ℂ,
          IsLeast (Set.range (weightedResidualNormSq W A f)) (weightedResidualNormSq W A f h') →
            ‖WithLp.toLp 2 h‖ ≤ ‖WithLp.toLp 2 h'‖ := by
  classical
  obtain ⟨x, ⟨hx, hxmin⟩, hxuniq⟩ :=
    Matrix.existsUnique_isLeastSquaresSol_norm_eq (W * Aᴴ) (W.toEuclideanLin (WithLp.toLp 2 f))
  refine ⟨x.ofLp, ⟨?_, fun h' hh' ↦ ?_⟩, fun h' ⟨hh', h'min⟩ ↦ ?_⟩
  · rw [isLeastSquaresSol_weightedResidualNormSq_iff, WithLp.toLp_ofLp]
    exact hx
  · rw [WithLp.toLp_ofLp]
    exact hxmin (WithLp.toLp 2 h') ((isLeastSquaresSol_weightedResidualNormSq_iff W A f h').mp hh')
  · have hx' : WithLp.toLp 2 h' = x := hxuniq (WithLp.toLp 2 h')
      ⟨(isLeastSquaresSol_weightedResidualNormSq_iff W A f h').mp hh', fun y hy ↦ by
        have hy' := (isLeastSquaresSol_weightedResidualNormSq_iff W A f y.ofLp).mpr
          (by simpa only [WithLp.toLp_ofLp] using hy)
        simpa only [WithLp.toLp_ofLp] using h'min y.ofLp hy'⟩
    exact congrArg WithLp.ofLp hx'

/-- Among all minimizers of `weightedResidualNormSq W A f`, `(W * Aᴴ).pinv *ᵥ (W *ᵥ f)` has
minimum Euclidean norm. -/
theorem norm_pinv_le_of_isLeast_weightedResidualNormSq {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M M ℂ) (A : Matrix N M ℂ) (f : M → ℂ) {h : N → ℂ}
    (hh : IsLeast (Set.range (weightedResidualNormSq W A f)) (weightedResidualNormSq W A f h)) :
    ‖WithLp.toLp 2 ((W * Aᴴ).pinv *ᵥ (W *ᵥ f))‖ ≤ ‖WithLp.toLp 2 h‖ := by
  classical
  have hsol : Matrix.IsLeastSquaresSol (W * Aᴴ) (W.toEuclideanLin (WithLp.toLp 2 f))
      (WithLp.toLp 2 h) := (isLeastSquaresSol_weightedResidualNormSq_iff W A f h).mp hh
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    Matrix.norm_pinv_toEuclideanLin_le hsol

end WeightedLeastSquares

/-! ### 2. Constrained Optimal Interpolation (Section 2.3, Eq. (12); Section 2.5, Eq. (14)) -/

section OptimalInterpolation

/-- Weighted spectral energy `Re ⟨fhat, W⁻¹ fhat⟩ = Re (star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat))` appearing
in the optimal interpolation objective (Section 2.5, Eq. (14)). -/
noncomputable def weightedSpectralEnergy {N : Type*} [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (fhat : N → ℂ) : ℝ :=
  RCLike.re (star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat))

/-- Definitional formula for `weightedSpectralEnergy`. -/
theorem weightedSpectralEnergy_def {N : Type*} [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) (fhat : N → ℂ) :
    weightedSpectralEnergy W fhat = RCLike.re (star fhat ⬝ᵥ (W⁻¹ *ᵥ fhat)) := rfl

/-- Evaluating `weightedSpectralEnergy` at zero gives `0`. -/
@[simp, grind =]
theorem weightedSpectralEnergy_zero {N : Type*} [Fintype N] [DecidableEq N]
    (W : Matrix N N ℂ) : weightedSpectralEnergy W 0 = 0 := by
  simp [weightedSpectralEnergy_def]

/-- For positive semidefinite `W`, `weightedSpectralEnergy W fhat` is nonnegative. -/
theorem weightedSpectralEnergy_nonneg {N : Type*} [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosSemidef) (fhat : N → ℂ) :
    0 ≤ weightedSpectralEnergy W fhat :=
  hW.inv.re_dotProduct_nonneg fhat

/-- Diagonal formula for `weightedSpectralEnergy` with strictly positive diagonal weights `w`:
`weightedSpectralEnergy (Matrix.diagonal fun k ↦ (w k : ℂ)) fhat = ∑ k, ‖fhat k‖ ^ 2 / w k`. -/
theorem weightedSpectralEnergy_diagonal_pos {N : Type*} [Fintype N] [DecidableEq N]
    {w : N → ℝ} (hw : ∀ k, 0 < w k) (fhat : N → ℂ) :
    weightedSpectralEnergy (Matrix.diagonal fun k ↦ (w k : ℂ)) fhat =
      ∑ k, ‖fhat k‖ ^ 2 / w k := by
  have hinv : (Matrix.diagonal fun k ↦ (w k : ℂ))⁻¹ =
      Matrix.diagonal fun k ↦ ((w k : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun k ↦
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hw k).ne'))
  rw [weightedSpectralEnergy_def, hinv, dotProduct]
  simp_rw [Matrix.mulVec_diagonal]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, RCLike.re_eq_complex_re]
  have hcc : (starRingEnd ℂ) (fhat k) * fhat k = ((‖fhat k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [mul_left_comm, hcc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
    div_eq_mul_inv, mul_comm]

/-- Pseudoinverse constrained weighted minimum-norm solve `(W * A * (Aᴴ * W * A).pinv) *ᵥ y`
for `Aᴴ *ᵥ fhat = y`, valid without assuming nonsingularity of `Aᴴ * W * A`. -/
noncomputable def constrainedMinNormSolPinv {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) : N → ℂ :=
  (W * A * (Aᴴ * W * A).pinv) *ᵥ y

/-- Definitional formula for `constrainedMinNormSolPinv`. -/
theorem constrainedMinNormSolPinv_def {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) :
    constrainedMinNormSolPinv W A y = (W * A * (Aᴴ * W * A).pinv) *ᵥ y := rfl

/-- Zero observation vector maps to `0` under `constrainedMinNormSolPinv`. -/
@[simp, grind =]
theorem constrainedMinNormSolPinv_zero {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) :
    constrainedMinNormSolPinv W A 0 = 0 := by
  simp [constrainedMinNormSolPinv_def]

/-- Additivity of `constrainedMinNormSolPinv` in the observation vector `y`. -/
@[simp, grind =]
theorem constrainedMinNormSolPinv_add {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y₁ y₂ : M → ℂ) :
    constrainedMinNormSolPinv W A (y₁ + y₂) =
      constrainedMinNormSolPinv W A y₁ + constrainedMinNormSolPinv W A y₂ := by
  simp [constrainedMinNormSolPinv_def, Matrix.mulVec_add]

/-- Scalar homogeneity of `constrainedMinNormSolPinv` in the observation vector `y`. -/
@[simp, grind =]
theorem constrainedMinNormSolPinv_smul {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (c : ℂ) (y : M → ℂ) :
    constrainedMinNormSolPinv W A (c • y) = c • constrainedMinNormSolPinv W A y := by
  simp [constrainedMinNormSolPinv_def, Matrix.mulVec_smul]

/-- Nonsingular-Gram constrained weighted minimum-norm solve `(W * A * (Aᴴ * W * A)⁻¹) *ᵥ y`
for `Aᴴ *ᵥ fhat = y`. -/
noncomputable def constrainedMinNormSol {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) : N → ℂ :=
  (W * A * (Aᴴ * W * A)⁻¹) *ᵥ y

/-- Definitional formula for `constrainedMinNormSol`. -/
theorem constrainedMinNormSol_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y : M → ℂ) :
    constrainedMinNormSol W A y = (W * A * (Aᴴ * W * A)⁻¹) *ᵥ y := rfl

/-- Zero observation vector maps to `0` under `constrainedMinNormSol`. -/
@[simp, grind =]
theorem constrainedMinNormSol_zero {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) :
    constrainedMinNormSol W A 0 = 0 := by
  simp [constrainedMinNormSol_def]

/-- Additivity of `constrainedMinNormSol` in the observation vector `y`. -/
@[simp, grind =]
theorem constrainedMinNormSol_add {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (y₁ y₂ : M → ℂ) :
    constrainedMinNormSol W A (y₁ + y₂) =
      constrainedMinNormSol W A y₁ + constrainedMinNormSol W A y₂ := by
  simp [constrainedMinNormSol_def, Matrix.mulVec_add]

/-- Scalar homogeneity of `constrainedMinNormSol` in the observation vector `y`. -/
@[simp, grind =]
theorem constrainedMinNormSol_smul {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (W : Matrix N N ℂ) (A : Matrix N M ℂ) (c : ℂ) (y : M → ℂ) :
    constrainedMinNormSol W A (c • y) = c • constrainedMinNormSol W A y := by
  simp [constrainedMinNormSol_def, Matrix.mulVec_smul]

/-- When `Aᴴ * W * A` is a unit, `constrainedMinNormSolPinv` coincides with
`constrainedMinNormSol`. -/
theorem constrainedMinNormSolPinv_eq_constrainedMinNormSol {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] {W : Matrix N N ℂ} {A : Matrix N M ℂ} (hAWA : IsUnit (Aᴴ * W * A))
    (y : M → ℂ) :
    constrainedMinNormSolPinv W A y = constrainedMinNormSol W A y := by
  rw [constrainedMinNormSolPinv_def, constrainedMinNormSol_def, Matrix.IsUnit.pinv_eq_inv hAWA]

/-- When `Aᴴ * W * A` is invertible, `constrainedMinNormSol W A y` satisfies `Aᴴ *ᵥ fhat = y`. -/
theorem conjTranspose_mulVec_constrainedMinNormSol {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] {W : Matrix N N ℂ} {A : Matrix N M ℂ} (hAWA : IsUnit (Aᴴ * W * A))
    (y : M → ℂ) :
    Aᴴ *ᵥ constrainedMinNormSol W A y = y := by
  have hdet : IsUnit (Aᴴ * W * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAWA
  rw [constrainedMinNormSol_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Aᴴ (W * A),
    ← Matrix.mul_assoc Aᴴ W A, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- For complex positive-definite `W` and consistent `y` (`∃ x, Aᴴ *ᵥ x = y`),
`constrainedMinNormSolPinv W A y` satisfies `Aᴴ *ᵥ fhat = y` without assuming invertibility of
`Aᴴ * W * A`. -/
theorem conjTranspose_mulVec_constrainedMinNormSolPinv {M N : Type*} [Fintype M] [Fintype N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {A : Matrix N M ℂ} {y : M → ℂ}
    (hd : ∃ x : N → ℂ, Aᴴ *ᵥ x = y) :
    Aᴴ *ᵥ constrainedMinNormSolPinv W A y = y := by
  classical
  obtain ⟨v, rfl⟩ := hd
  let S : Matrix N N ℂ := CFC.sqrt W
  have hS_unit : IsUnit S := hW.isStrictlyPositive.isUnit_cfcSqrt W
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian
  have hS_mul : S * Sᴴ = W := by
    rw [hS_herm.eq]
    exact CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS_det
  let B : Matrix N M ℂ := Sᴴ * A
  have hBB : Bᴴ * B = Aᴴ * W * A := by
    calc Bᴴ * B
        = (Aᴴ * S) * (Sᴴ * A) := by simp [B, Matrix.conjTranspose_mul]
      _ = Aᴴ * (S * Sᴴ) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * W * A := by rw [hS_mul]
  have hB_pinv : B * (Bᴴ * B).pinv * Bᴴ = B * B.pinv :=
    Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose B
  have hA_eq : Aᴴ = Bᴴ * S⁻¹ := by
    calc Aᴴ = Aᴴ * (S * S⁻¹) := by rw [hSSinv, Matrix.mul_one]
      _ = (Aᴴ * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * S⁻¹ := by simp [B, Matrix.conjTranspose_mul]
  calc Aᴴ *ᵥ constrainedMinNormSolPinv W A (Aᴴ *ᵥ v)
      = (Aᴴ * W * A * (Aᴴ * W * A).pinv * Aᴴ) *ᵥ v := by
          rw [constrainedMinNormSolPinv_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
    _ = ((Bᴴ * B) * (Bᴴ * B).pinv * (Bᴴ * S⁻¹)) *ᵥ v := by
          rw [← hBB]
          conv_lhs => enter [1, 2]; rw [hA_eq]
    _ = (Bᴴ * (B * (Bᴴ * B).pinv * Bᴴ) * S⁻¹) *ᵥ v := by simp only [Matrix.mul_assoc]
    _ = (Bᴴ * (B * B.pinv) * S⁻¹) *ᵥ v := by rw [hB_pinv]
    _ = (Bᴴ * (B * B.pinv)ᴴ * S⁻¹) *ᵥ v := by rw [(Matrix.isHermitian_mul_pinv B).eq]
    _ = ((B * B.pinv * B)ᴴ * S⁻¹) *ᵥ v := by
          simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
    _ = (Bᴴ * S⁻¹) *ᵥ v := by rw [Matrix.mul_pinv_mul_self]
    _ = Aᴴ *ᵥ v := by rw [← hA_eq]

private lemma star_dotProduct_inv_mulVec_constrainedMinNormSolPinv_sub {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosDef)
    {A : Matrix N M ℂ} {y : M → ℂ} (hd : ∃ x : N → ℂ, Aᴴ *ᵥ x = y)
    {fhat : N → ℂ} (hf : Aᴴ *ᵥ fhat = y) :
    star (fhat - constrainedMinNormSolPinv W A y) ⬝ᵥ
        (W⁻¹ *ᵥ constrainedMinNormSolPinv W A y) = 0 := by
  let fStar := constrainedMinNormSolPinv W A y
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hWinv_fStar : W⁻¹ *ᵥ fStar = A *ᵥ ((Aᴴ * W * A).pinv *ᵥ y) := by
    dsimp [fStar]
    rw [constrainedMinNormSolPinv_def, Matrix.mulVec_mulVec,
      show W⁻¹ * (W * A * (Aᴴ * W * A).pinv) =
        (W⁻¹ * W) * A * (Aᴴ * W * A).pinv by simp only [Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have hAd : Aᴴ *ᵥ (fhat - fStar) = 0 := by
    rw [Matrix.mulVec_sub, hf, conjTranspose_mulVec_constrainedMinNormSolPinv hW hd, sub_self]
  calc star (fhat - fStar) ⬝ᵥ (W⁻¹ *ᵥ fStar)
      = star (fhat - fStar) ⬝ᵥ (A *ᵥ ((Aᴴ * W * A).pinv *ᵥ y)) := by rw [hWinv_fStar]
    _ = (star (fhat - fStar) ᵥ* A) ⬝ᵥ ((Aᴴ * W * A).pinv *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec]
    _ = star (Aᴴ *ᵥ (fhat - fStar)) ⬝ᵥ ((Aᴴ * W * A).pinv *ᵥ y) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    _ = 0 := by rw [hAd, star_zero, zero_dotProduct]

/-- **Pythagorean weighted-energy decomposition.** For complex positive-definite `W`, consistent
`y` (`∃ x, Aᴴ *ᵥ x = y`), `fStar = constrainedMinNormSolPinv W A y`, and any feasible
`fhat` (`Aᴴ *ᵥ fhat = y`), `weightedSpectralEnergy W fhat =
  weightedSpectralEnergy W fStar + weightedSpectralEnergy W (fhat - fStar)`. -/
theorem weightedSpectralEnergy_eq_add_sub {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {A : Matrix N M ℂ} {y : M → ℂ}
    (hd : ∃ x : N → ℂ, Aᴴ *ᵥ x = y) {fhat : N → ℂ} (hf : Aᴴ *ᵥ fhat = y) :
    let fStar := constrainedMinNormSolPinv W A y
    weightedSpectralEnergy W fhat =
      weightedSpectralEnergy W fStar + weightedSpectralEnergy W (fhat - fStar) := by
  intro fStar
  set d := fhat - fStar
  have horth1 : star d ⬝ᵥ (W⁻¹ *ᵥ fStar) = 0 :=
    star_dotProduct_inv_mulVec_constrainedMinNormSolPinv_sub hW hd hf
  have hWinv_herm : (W⁻¹)ᴴ = W⁻¹ := hW.inv.isHermitian.eq
  have horth2 : star fStar ⬝ᵥ (W⁻¹ *ᵥ d) = 0 := by
    have hstar : star (star d ⬝ᵥ (W⁻¹ *ᵥ fStar)) = 0 := by rw [horth1, star_zero]
    rwa [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hWinv_herm,
      ← Matrix.dotProduct_mulVec] at hstar
  have hf_eq : fhat = fStar + d := (add_sub_cancel fStar fhat).symm
  dsimp only [weightedSpectralEnergy]
  conv_lhs => rw [hf_eq]
  rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, horth1, horth2, add_zero, zero_add, map_add]

/-- **Variational constrained optimality (`IsLeast`).** For complex positive-definite `W` and
consistent `y`, `constrainedMinNormSolPinv W A y` minimizes `weightedSpectralEnergy W` over the
feasible subspace `{fhat | Aᴴ *ᵥ fhat = y}`. -/
theorem isLeast_weightedSpectralEnergy_constrainedMinNormSolPinv {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosDef)
    (A : Matrix N M ℂ) {y : M → ℂ} (hd : ∃ x : N → ℂ, Aᴴ *ᵥ x = y) :
    let fStar := constrainedMinNormSolPinv W A y
    IsLeast (weightedSpectralEnergy W '' {fhat | Aᴴ *ᵥ fhat = y})
      (weightedSpectralEnergy W fStar) := by
  intro fStar
  refine ⟨⟨fStar, conjTranspose_mulVec_constrainedMinNormSolPinv hW hd, rfl⟩, ?_⟩
  rintro _ ⟨fhat, hf, rfl⟩
  rw [weightedSpectralEnergy_eq_add_sub hW hd hf]
  exact le_add_of_nonneg_right (weightedSpectralEnergy_nonneg hW.posSemidef _)

/-- **Uniqueness of the constrained minimum-energy interpolant.** Among feasible `fhat`
(`Aᴴ *ᵥ fhat = y`),
`weightedSpectralEnergy W fhat = weightedSpectralEnergy W (constrainedMinNormSolPinv W A y)` holds
if and only if `fhat = constrainedMinNormSolPinv W A y`. -/
theorem eq_constrainedMinNormSolPinv_iff_weightedSpectralEnergy_eq {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosDef)
    {A : Matrix N M ℂ} {y : M → ℂ} (hd : ∃ x : N → ℂ, Aᴴ *ᵥ x = y)
    {fhat : N → ℂ} (hf : Aᴴ *ᵥ fhat = y) :
    let fStar := constrainedMinNormSolPinv W A y
    weightedSpectralEnergy W fhat = weightedSpectralEnergy W fStar ↔ fhat = fStar := by
  intro fStar
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdecomp := weightedSpectralEnergy_eq_add_sub hW hd hf
  dsimp only at hdecomp
  rw [heq] at hdecomp
  have hzero : weightedSpectralEnergy W (fhat - fStar) = 0 := by linarith
  by_contra hne
  have hpos : 0 < weightedSpectralEnergy W (fhat - fStar) :=
    hW.inv.re_dotProduct_pos (sub_ne_zero.mpr hne)
  exact hpos.ne' hzero

/-- When `W` is positive definite and `A.mulVec` is injective, the weighted Gram matrix
`Aᴴ * W * A` is positive definite. -/
theorem posDef_conjTranspose_mul_posDef_mul_of_mulVec_injective {M N : Type*} [Fintype M]
    [Fintype N] {W : Matrix N N ℂ} (hW : W.PosDef) {A : Matrix N M ℂ}
    (hA : Function.Injective A.mulVec) :
    (Aᴴ * W * A).PosDef :=
  hW.conjTranspose_mul_mul_same hA

/-- When `W` is positive definite and `A.mulVec` is injective, `Aᴴ * W * A` is nonsingular
(`IsUnit`). -/
theorem isUnit_conjTranspose_mul_posDef_mul_of_mulVec_injective {M N : Type*} [Fintype M]
    [Fintype N] [DecidableEq M] {W : Matrix N N ℂ} (hW : W.PosDef) {A : Matrix N M ℂ}
    (hA : Function.Injective A.mulVec) :
    IsUnit (Aᴴ * W * A) :=
  (posDef_conjTranspose_mul_posDef_mul_of_mulVec_injective hW hA).isUnit

/-- A real diagonal matrix `Matrix.diagonal (fun k ↦ (w k : ℂ))` is complex positive definite if
and only if `0 < w k` for every `k`. -/
theorem posDef_diagonal_ofReal_iff {N : Type*} [DecidableEq N] {w : N → ℝ} :
    (Matrix.diagonal fun k ↦ (w k : ℂ)).PosDef ↔ ∀ k, 0 < w k := by
  rw [Matrix.posDef_diagonal_iff]
  simp only [Complex.zero_lt_real]

/-- When `W` is positive definite and `A.mulVec` is injective, `constrainedMinNormSol W A y`
minimizes `weightedSpectralEnergy W` over `{fhat | Aᴴ *ᵥ fhat = y}`. -/
theorem isLeast_weightedSpectralEnergy_constrainedMinNormSol {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosDef)
    {A : Matrix N M ℂ} (hA : Function.Injective A.mulVec) (y : M → ℂ) :
    IsLeast (weightedSpectralEnergy W '' {fhat | Aᴴ *ᵥ fhat = y})
      (weightedSpectralEnergy W (constrainedMinNormSol W A y)) := by
  have hAWA := isUnit_conjTranspose_mul_posDef_mul_of_mulVec_injective hW hA
  have hd : ∃ x : N → ℂ, Aᴴ *ᵥ x = y :=
    ⟨constrainedMinNormSol W A y, conjTranspose_mulVec_constrainedMinNormSol hAWA y⟩
  simpa only [constrainedMinNormSolPinv_eq_constrainedMinNormSol hAWA y] using
    isLeast_weightedSpectralEnergy_constrainedMinNormSolPinv hW A hd

/-- When `W` is positive definite and `A.mulVec` is injective, `constrainedMinNormSol W A y` is the
unique minimizer of `weightedSpectralEnergy W` over `{fhat | Aᴴ *ᵥ fhat = y}`. -/
theorem eq_constrainedMinNormSol_iff_weightedSpectralEnergy_eq {M N : Type*}
    [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] {W : Matrix N N ℂ} (hW : W.PosDef)
    {A : Matrix N M ℂ} (hA : Function.Injective A.mulVec) {y : M → ℂ} {fhat : N → ℂ}
    (hf : Aᴴ *ᵥ fhat = y) :
    weightedSpectralEnergy W fhat = weightedSpectralEnergy W (constrainedMinNormSol W A y) ↔
      fhat = constrainedMinNormSol W A y := by
  have hAWA := isUnit_conjTranspose_mul_posDef_mul_of_mulVec_injective hW hA
  have hd : ∃ x : N → ℂ, Aᴴ *ᵥ x = y :=
    ⟨constrainedMinNormSol W A y, conjTranspose_mulVec_constrainedMinNormSol hAWA y⟩
  simpa only [constrainedMinNormSolPinv_eq_constrainedMinNormSol hAWA y] using
    eq_constrainedMinNormSolPinv_iff_weightedSpectralEnergy_eq hW hd hf

end OptimalInterpolation

/-! ### 3. Admissible Weight Functions, Modified Fejér Kernel, and Sobolev Kernel (§2.5) -/

section AdmissibleWeights

open MeasureTheory

/-- A weight function `g : ℝ → ℝ` is *admissible of order `β`* (Kunis–Potts / Section 2.5,
Eqs. (18)–(19)) if it is supported in `[-1 / 2, 1 / 2]`, everywhere nonnegative, its `(β - 1)`-st
derivative has bounded variation on `(-1 / 2, 1 / 2)`, and `∫ z in (-1 / 2, 1 / 2), g z = 1`. -/
def IsAdmissibleWeight (β : ℕ) (g : ℝ → ℝ) : Prop :=
  (∀ z, (1 / 2 : ℝ) < |z| → g z = 0) ∧
    (∀ z, 0 ≤ g z) ∧
    BoundedVariationOn (iteratedDeriv (β - 1) g) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
    (∫ z in Set.Ioo (-1 / 2 : ℝ) (1 / 2), g z) = 1

/-- Definitional formula for `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_def (β : ℕ) (g : ℝ → ℝ) :
    IsAdmissibleWeight β g ↔
      (∀ z, (1 / 2 : ℝ) < |z| → g z = 0) ∧
        (∀ z, 0 ≤ g z) ∧
        BoundedVariationOn (iteratedDeriv (β - 1) g) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
        (∫ z in Set.Ioo (-1 / 2 : ℝ) (1 / 2), g z) = 1 := Iff.rfl

/-- Simplification characterization of `IsAdmissibleWeight`. -/
@[simp, grind =]
theorem isAdmissibleWeight_iff {β : ℕ} {g : ℝ → ℝ} :
    IsAdmissibleWeight β g ↔
      (∀ z, (1 / 2 : ℝ) < |z| → g z = 0) ∧
        (∀ z, 0 ≤ g z) ∧
        BoundedVariationOn (iteratedDeriv (β - 1) g) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
        (∫ z in Set.Ioo (-1 / 2 : ℝ) (1 / 2), g z) = 1 := Iff.rfl

/-- An admissible weight function vanishes outside `[-1 / 2, 1 / 2]`. -/
theorem IsAdmissibleWeight.eq_zero_of_abs_gt {β : ℕ} {g : ℝ → ℝ} (hg : IsAdmissibleWeight β g)
    {z : ℝ} (hz : (1 / 2 : ℝ) < |z|) : g z = 0 := hg.1 z hz

/-- An admissible weight function is everywhere nonnegative. -/
theorem IsAdmissibleWeight.nonneg {β : ℕ} {g : ℝ → ℝ} (hg : IsAdmissibleWeight β g) (z : ℝ) :
    0 ≤ g z := hg.2.1 z

/-- An admissible weight function of order `β` has `(β - 1)`-st derivative of bounded variation on
`(-1 / 2, 1 / 2)`. -/
theorem IsAdmissibleWeight.boundedVariationOn {β : ℕ} {g : ℝ → ℝ} (hg : IsAdmissibleWeight β g) :
    BoundedVariationOn (iteratedDeriv (β - 1) g) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := hg.2.2.1

/-- An admissible weight function has unit integral on `(-1 / 2, 1 / 2)`. -/
theorem IsAdmissibleWeight.integral_eq_one {β : ℕ} {g : ℝ → ℝ} (hg : IsAdmissibleWeight β g) :
    (∫ z in Set.Ioo (-1 / 2 : ℝ) (1 / 2), g z) = 1 := hg.2.2.2

/-- The Fejér tent function `z ↦ if |z| ≤ 1 / 2 then 2 * (1 - 2 * |z|) else 0` is an admissible
weight function of order `β = 2`. -/
theorem isAdmissibleWeight_tent_two :
    IsAdmissibleWeight 2 (fun z : ℝ ↦ if |z| ≤ 1 / 2 then 2 * (1 - 2 * |z|) else 0) := by
  let g : ℝ → ℝ := fun z ↦ if |z| ≤ 1 / 2 then 2 * (1 - 2 * |z|) else 0
  refine ⟨fun z hz ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz), fun z ↦ ?_, ?_, ?_⟩
  · dsimp [g]
    split_ifs with hz
    · linarith
    · exact le_rfl
  · rw [show (2 - 1 : ℕ) = 1 from rfl, iteratedDeriv_one]
    have hneg {z : ℝ} (hz1 : -1 / 2 < z) (hz2 : z < 0) : deriv g z = 4 := by
      have hEq : g =ᶠ[𝓝 z] fun t : ℝ ↦ 2 + 4 * t := by
        filter_upwards [Ioo_mem_nhds hz1 hz2] with t ht
        rw [Set.mem_Ioo] at ht
        have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        dsimp [g]
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ht_abs nh), abs_of_neg ht.2]
        ring
      rw [hEq.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ 2 + 4 * t) 4 z := by
        simpa using (hasDerivAt_const z (2 : ℝ)).fun_add ((hasDerivAt_id' z).const_mul 4)
      exact hd.deriv
    have hpos {z : ℝ} (hz1 : 0 < z) (hz2 : z < 1 / 2) : deriv g z = -4 := by
      have hEq : g =ᶠ[𝓝 z] fun t : ℝ ↦ 2 - 4 * t := by
        filter_upwards [Ioo_mem_nhds hz1 hz2] with t ht
        rw [Set.mem_Ioo] at ht
        have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
        dsimp [g]
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ht_abs nh), abs_of_pos ht.1]
        ring
      rw [hEq.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ 2 - 4 * t) (-4) z := by
        simpa using (hasDerivAt_const z (2 : ℝ)).fun_sub ((hasDerivAt_id' z).const_mul 4)
      exact hd.deriv
    have hzero : deriv g 0 = 0 := by
      refine deriv_zero_of_not_differentiableAt fun hdiff ↦ ?_
      have hd := hdiff.hasDerivAt
      have hdr : HasDerivWithinAt g (-4) (Set.Ioi 0) 0 := by
        have hd0 : HasDerivWithinAt (fun t : ℝ ↦ 2 - 4 * t) (-4) (Set.Ioi 0) 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub
            ((hasDerivAt_id' (0 : ℝ)).const_mul 4)).hasDerivWithinAt
        refine hd0.congr_of_eventuallyEq ?_ (by dsimp [g]; norm_num)
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
        dsimp [g]
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ht_abs nh), abs_of_pos ht.1]
        ring
      have hdl : HasDerivWithinAt g 4 (Set.Iio 0) 0 := by
        have hd0 : HasDerivWithinAt (fun t : ℝ ↦ 2 + 4 * t) 4 (Set.Iio 0) 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add
            ((hasDerivAt_id' (0 : ℝ)).const_mul 4)).hasDerivWithinAt
        refine hd0.congr_of_eventuallyEq ?_ (by dsimp [g]; norm_num)
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
        have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        dsimp [g]
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ht_abs nh), abs_of_neg ht.2]
        ring
      have h1 : deriv g 0 = -4 :=
        (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv (Set.Ioi 0) hd.hasDerivWithinAt hdr
      have h2 : deriv g 0 = 4 :=
        (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv (Set.Iio 0) hd.hasDerivWithinAt hdl
      linarith
    have hmono : MonotoneOn (fun z ↦ -deriv g z) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
      intro x hx y hy hxy
      dsimp only
      rw [Set.mem_Ioo] at hx hy
      rcases lt_trichotomy x 0 with hxlt | rfl | hxgt <;>
        rcases lt_trichotomy y 0 with hylt | rfl | hygt
      · rw [hneg hx.1 hxlt, hneg hy.1 hylt]
      · rw [hneg hx.1 hxlt, hzero]; norm_num
      · rw [hneg hx.1 hxlt, hpos hygt hy.2]; norm_num
      · linarith
      · rw [hzero]
      · rw [hzero, hpos hygt hy.2]; norm_num
      · linarith
      · linarith
      · rw [hpos hxgt hx.2, hpos hygt hy.2]
    have hbd : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), |-deriv g z| ≤ (4 : ℝ) := by
      intro z hz
      rw [Set.mem_Ioo] at hz
      rcases lt_trichotomy z 0 with hzlt | rfl | hzgt
      · rw [hneg hz.1 hzlt]; norm_num
      · rw [hzero]; norm_num
      · rw [hpos hzgt hz.2]; norm_num
    have hbv : BoundedVariationOn (fun z ↦ -deriv g z) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      hmono.boundedVariationOn hbd
    simpa only [Function.comp_def, neg_neg] using
      isometry_neg.lipschitzWith.comp_boundedVariationOn hbv
  · have hmax : g = fun z : ℝ ↦ max 0 (2 * (1 - 2 * |z|)) := by
      ext z
      dsimp [g]
      split_ifs with hz
      · exact (max_eq_right (by linarith)).symm
      · exact (max_eq_left (by linarith [not_le.mp hz])).symm
    have hg_cont : Continuous g := by rw [hmax]; fun_prop
    have hcongrL : Set.EqOn g (fun z : ℝ ↦ 2 + 4 * z) (Set.uIcc (-1 / 2) 0) := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      have hz_abs : |z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      dsimp [g]
      rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hz_abs nh), abs_of_nonpos hz.2]
      ring
    have hcongrR : Set.EqOn g (fun z : ℝ ↦ 2 - 4 * z) (Set.uIcc 0 (1 / 2)) := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      have hz_abs : |z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      dsimp [g]
      rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hz_abs nh), abs_of_nonneg hz.1]
      ring
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-1 / 2) 0) (hg_cont.intervalIntegrable 0 (1 / 2))]
    have hl : ∫ z in (-1 / 2 : ℝ)..0, g z = 1 / 2 := by
      rw [intervalIntegral.integral_congr hcongrL,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun z : ℝ ↦ 2 * z + 2 * (z * z)) (f' := fun z : ℝ ↦ 2 + 4 * z)
          (fun z _ ↦ by
            convert ((hasDerivAt_id' z).const_mul 2).fun_add
              (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).const_mul 2) using 1
            ring)
          ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      norm_num
    have hr : ∫ z in (0 : ℝ)..(1 / 2), g z = 1 / 2 := by
      rw [intervalIntegral.integral_congr hcongrR,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun z : ℝ ↦ 2 * z - 2 * (z * z)) (f' := fun z : ℝ ↦ 2 - 4 * z)
          (fun z _ ↦ by
            convert ((hasDerivAt_id' z).const_mul 2).fun_sub
              (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).const_mul 2) using 1
            ring)
          ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      norm_num
    linarith

end AdmissibleWeights

section ModifiedFejer

/-- Closed-form trigonometric quotient for the modified Fejér kernel `B_{2, 2m}`
(Section 2.5, Eq. (20)). -/
noncomputable def modifiedFejerFormula (m : ℕ) (x : ℝ) : ℂ :=
  2 * (1 + Complex.exp (-2 * Real.pi * Complex.I * x)) / ((2 * (m : ℂ)) ^ 2) *
    (((Real.sin ((m : ℝ) * Real.pi * x) / Real.sin (Real.pi * x)) ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `modifiedFejerFormula`. -/
theorem modifiedFejerFormula_def (m : ℕ) (x : ℝ) :
    modifiedFejerFormula m x =
      2 * (1 + Complex.exp (-2 * Real.pi * Complex.I * x)) / ((2 * (m : ℂ)) ^ 2) *
        (((Real.sin ((m : ℝ) * Real.pi * x) / Real.sin (Real.pi * x)) ^ 2 : ℝ) : ℂ) := rfl

/-- Fourier weight `(1 / m) * (1 - |k + 1 / 2| / m)` of the modified Fejér kernel `B_{2, 2m}` on
`k ∈ Finset.Ico (-(m : ℤ)) m`. -/
noncomputable def modifiedFejerWeight (m : ℕ) (k : ℤ) : ℝ :=
  (1 / (m : ℝ)) * (1 - |(k : ℝ) + 1 / 2| / (m : ℝ))

/-- Definitional formula for `modifiedFejerWeight`. -/
theorem modifiedFejerWeight_def (m : ℕ) (k : ℤ) :
    modifiedFejerWeight m k = (1 / (m : ℝ)) * (1 - |(k : ℝ) + 1 / 2| / (m : ℝ)) := rfl

/-- For `0 < m` and `k ∈ Finset.Ico (-(m : ℤ)) m`, `modifiedFejerWeight m k` is strictly
positive. -/
theorem modifiedFejerWeight_pos {m : ℕ} (hm : 0 < m) {k : ℤ}
    (hk : k ∈ Finset.Ico (-(m : ℤ)) m) :
    0 < modifiedFejerWeight m k := by
  rw [Finset.mem_Ico] at hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlow : -(m : ℝ) < (k : ℝ) + 1 / 2 := by
    have : -(m : ℝ) ≤ k := by exact_mod_cast hk.1
    linarith
  have hhigh : (k : ℝ) + 1 / 2 < m := by
    have : k ≤ (m : ℤ) - 1 := Int.le_sub_one_of_lt hk.2
    have : (k : ℝ) ≤ m - 1 := by exact_mod_cast this
    linarith
  have habs : |(k : ℝ) + 1 / 2| < m := abs_lt.mpr ⟨hlow, hhigh⟩
  have hdiv : |(k : ℝ) + 1 / 2| / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr habs
  exact mul_pos (one_div_pos.mpr hm_pos) (sub_pos.mpr hdiv)

/-- The modified Fejér kernel `B_{2, 2m}`, defined continuously on all of `ℝ` via
`AddCircle.circleFejerKernel (T := 1)`. -/
noncomputable def modifiedFejerKernel (m : ℕ) (x : ℝ) : ℂ :=
  ((1 + fourier (T := (1 : ℝ)) (-1) (x : AddCircle (1 : ℝ))) / (2 * (m : ℂ))) *
    AddCircle.circleFejerKernel (T := (1 : ℝ)) m (x : AddCircle (1 : ℝ))

/-- Definitional formula for `modifiedFejerKernel`. -/
theorem modifiedFejerKernel_def (m : ℕ) (x : ℝ) :
    modifiedFejerKernel m x =
      ((1 + fourier (T := (1 : ℝ)) (-1) (x : AddCircle (1 : ℝ))) / (2 * (m : ℂ))) *
        AddCircle.circleFejerKernel (T := (1 : ℝ)) m (x : AddCircle (1 : ℝ)) := rfl

/-- At `m = 0`, `modifiedFejerKernel 0` vanishes identically. -/
@[simp, grind =]
theorem modifiedFejerKernel_zero_left (x : ℝ) : modifiedFejerKernel 0 x = 0 := by
  simp [modifiedFejerKernel_def]

private lemma fourier_one_coe_eq_exp (k : ℤ) (x : ℝ) :
    fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]

/-- Away from `sin (π x) = 0`, `modifiedFejerKernel m x` agrees with `modifiedFejerFormula m x`
for every `0 < m`. -/
theorem modifiedFejerKernel_eq_formula {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : Real.sin (Real.pi * x) ≠ 0) :
    modifiedFejerKernel m x = modifiedFejerFormula m x := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [modifiedFejerKernel_def, modifiedFejerFormula_def,
    AddCircle.circleFejerKernel_coe_of_sin_ne_zero (T := (1 : ℝ)) hm (by simpa using hx),
    fourier_one_coe_eq_exp]
  simp only [div_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_div]
  rw [show -2 * (Real.pi : ℂ) * Complex.I * x = 2 * (Real.pi : ℂ) * Complex.I * (-1) * x by ring]
  simp only [mul_neg, mul_one]
  field_simp [hm_ne]

/-- Value of `modifiedFejerKernel m` at `0` for `0 < m`: `modifiedFejerKernel m 0 = 1`. -/
theorem modifiedFejerKernel_zero {m : ℕ} (hm : 0 < m) : modifiedFejerKernel m 0 = 1 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [modifiedFejerKernel_def, show ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 by simp, fourier_eval_zero,
    AddCircle.circleFejerKernel_zero_right]
  field_simp [hm_ne]
  norm_num

private lemma abs_int_add_abs_int_add_one (k : ℤ) :
    |(k : ℝ)| + |(k : ℝ) + 1| = 2 * |(k : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 k with hk | hk
  · have h0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · have h1 : k ≤ -1 := Int.le_sub_one_of_lt hk
    have h1r : (k : ℝ) ≤ -1 := by exact_mod_cast h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- **Trigonometric polynomial expansion** of `modifiedFejerKernel m` over
`Finset.Ico (-(m : ℤ)) m` for `0 < m`. -/
theorem modifiedFejerKernel_eq_sum {m : ℕ} (hm : 0 < m) (x : ℝ) :
    modifiedFejerKernel m x =
      ∑ k ∈ Finset.Ico (-(m : ℤ)) m,
        (modifiedFejerWeight m k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let w0 : ℤ → ℝ := fun k ↦ 1 - |(k : ℝ)| / m
  have hm_nonneg : (0 : ℝ) ≤ m := by positivity
  have hw0_neg : w0 (-(m : ℤ)) = 0 := by
    simp [w0, abs_of_nonneg hm_nonneg, div_self hm_ne]
  have hw0_pos : w0 (m : ℤ) = 0 := by
    simp [w0, abs_of_nonneg hm_nonneg, div_self hm_ne]
  have hfejer : AddCircle.circleFejerKernel (T := (1 : ℝ)) m (x : AddCircle (1 : ℝ)) =
      ∑ k ∈ Finset.Ioo (-(m : ℤ)) m,
        (w0 k : ℂ) * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) := by
    rw [AddCircle.circleFejerKernel_def]
  have hsum1 :
      (∑ k ∈ Finset.Ioo (-(m : ℤ)) m,
          (w0 k : ℂ) * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ))) =
        ∑ k ∈ Finset.Ico (-(m : ℤ)) m,
          (w0 k : ℂ) * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) := by
    have hsplit : Finset.Ico (-(m : ℤ)) m = insert (-(m : ℤ)) (Finset.Ioo (-(m : ℤ)) m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hnot : -(m : ℤ) ∉ Finset.Ioo (-(m : ℤ)) m := by simp
    rw [hsplit, Finset.sum_insert hnot, hw0_neg, Complex.ofReal_zero, zero_mul, zero_add]
  have hsum2 :
      fourier (T := (1 : ℝ)) (-1) (x : AddCircle (1 : ℝ)) *
          (∑ k ∈ Finset.Ioo (-(m : ℤ)) m,
            (w0 k : ℂ) * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ))) =
        ∑ k ∈ Finset.Ico (-(m : ℤ)) m,
          (w0 (k + 1) : ℂ) * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm (k : ℤ) :
        fourier (T := (1 : ℝ)) (-1) (x : AddCircle (1 : ℝ)) *
            ((w0 k : ℂ) * fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ))) =
          (w0 k : ℂ) * fourier (T := (1 : ℝ)) (k - 1) (x : AddCircle (1 : ℝ)) := by
      rw [mul_left_comm, ← fourier_add, add_comm (-1 : ℤ) k, sub_eq_add_neg]
    simp_rw [hterm]
    have hbij :
        (∑ k ∈ Finset.Ioo (-(m : ℤ)) m,
            (w0 k : ℂ) * fourier (T := (1 : ℝ)) (k - 1) (x : AddCircle (1 : ℝ))) =
          ∑ j ∈ Finset.Ico (-(m : ℤ)) ((m : ℤ) - 1),
            (w0 (j + 1) : ℂ) * fourier (T := (1 : ℝ)) j (x : AddCircle (1 : ℝ)) := by
      refine Finset.sum_nbij (fun k ↦ k - 1) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_ ?_
      · intro k hk; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hk ⊢; omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Ico] at hj
        refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by omega)), by dsimp; omega⟩
      · intro k _; simp
    rw [hbij]
    have hsplit : Finset.Ico (-(m : ℤ)) m =
        insert ((m : ℤ) - 1) (Finset.Ico (-(m : ℤ)) ((m : ℤ) - 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : (m : ℤ) - 1 ∉ Finset.Ico (-(m : ℤ)) ((m : ℤ) - 1) := by simp
    rw [hsplit, Finset.sum_insert hnot, show (m : ℤ) - 1 + 1 = (m : ℤ) by omega, hw0_pos,
      Complex.ofReal_zero, zero_mul, zero_add]
  rw [modifiedFejerKernel_def, hfejer, add_div, one_div, add_mul,
    div_eq_mul_inv (fourier (T := (1 : ℝ)) (-1) (x : AddCircle (1 : ℝ))) (2 * (m : ℂ)),
    mul_assoc _ (2 * (m : ℂ))⁻¹ _, mul_comm (2 * (m : ℂ))⁻¹ _, ← mul_assoc _ _ (2 * (m : ℂ))⁻¹,
    hsum2, hsum1, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourier_one_coe_eq_exp, mul_right_comm (w0 k : ℂ), mul_right_comm (w0 (k + 1) : ℂ),
    ← add_mul, ← add_mul]
  congr 1
  have hweight : (w0 k + w0 (k + 1)) / (2 * (m : ℝ)) = modifiedFejerWeight m k := by
    dsimp [w0, modifiedFejerWeight]
    push_cast
    rw [show |(k : ℝ) + 1 / 2| = (|(k : ℝ)| + |(k : ℝ) + 1|) / 2 by
      linarith [abs_int_add_abs_int_add_one k]]
    field_simp [hm_ne]
    ring
  rw [← hweight]
  push_cast
  ring

/-- The Fourier weights of `modifiedFejerKernel m` sum to `1` for `0 < m`. -/
theorem sum_modifiedFejerWeight_eq_one {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.Ico (-(m : ℤ)) m, modifiedFejerWeight m k = 1 := by
  have h0 := modifiedFejerKernel_eq_sum hm 0
  rw [modifiedFejerKernel_zero hm] at h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_sum] at h0
  exact Complex.ofReal_inj.mp h0.symm

/-- Continuity of `modifiedFejerKernel m` on `ℝ`. -/
@[fun_prop]
theorem continuous_modifiedFejerKernel (m : ℕ) : Continuous (modifiedFejerKernel m) := by
  rw [funext (modifiedFejerKernel_def m)]
  have hmk : Continuous (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.continuous_mk
  exact ((continuous_const.add ((fourier (T := (1 : ℝ)) (-1)).continuous.comp hmk)).div_const
    _).mul ((AddCircle.continuous_circleFejerKernel (T := (1 : ℝ)) m).comp hmk)

/-- `1`-periodicity of `modifiedFejerKernel m` under integer shifts. -/
theorem modifiedFejerKernel_add_int (m : ℕ) (x : ℝ) (n : ℤ) :
    modifiedFejerKernel m (x + n) = modifiedFejerKernel m x := by
  have hcoe : ((x + (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add,
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (n : ℝ))).mpr ⟨n, by simp⟩, add_zero]
  simp only [modifiedFejerKernel_def, hcoe]

end ModifiedFejer

section SobolevKernel

/-- Generalized unnormalized Sobolev weight (Section 2.5, Eq. (22) with general exponent `β`),
supported in `[-1 / 2, 1 / 2]`. -/
noncomputable def sobolevRawWeightGen (α : ℝ) (β : ℕ) (γ z : ℝ) : ℝ :=
  if |z| ≤ 1 / 2 then (1 / 4 - z ^ 2) ^ β / (γ + |z| ^ (2 * α)) else 0

/-- Definitional formula for `sobolevRawWeightGen`. -/
theorem sobolevRawWeightGen_def (α : ℝ) (β : ℕ) (γ z : ℝ) :
    sobolevRawWeightGen α β γ z =
      if |z| ≤ 1 / 2 then (1 / 4 - z ^ 2) ^ β / (γ + |z| ^ (2 * α)) else 0 := rfl

/-- Nonnegativity of `sobolevRawWeightGen` whenever `0 ≤ γ`. -/
theorem sobolevRawWeightGen_nonneg (α : ℝ) (β : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    0 ≤ sobolevRawWeightGen α β γ z := by
  rw [sobolevRawWeightGen_def]
  split_ifs with hz
  · have hsq : z ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hsq) β)
      (add_nonneg hγ (Real.rpow_nonneg (abs_nonneg z) _))
  · exact le_rfl

/-- `sobolevRawWeightGen` vanishes outside `[-1 / 2, 1 / 2]`. -/
theorem sobolevRawWeightGen_eq_zero_of_abs_gt (α : ℝ) (β : ℕ) (γ : ℝ) {z : ℝ}
    (hz : 1 / 2 < |z|) :
    sobolevRawWeightGen α β γ z = 0 := by
  rw [sobolevRawWeightGen_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)

/-- Unnormalized Sobolev weight (Section 2.5, Eq. (22), `β = 2` specialization), supported in
`[-1 / 2, 1 / 2]`. -/
noncomputable def sobolevRawWeight (α γ z : ℝ) : ℝ :=
  sobolevRawWeightGen α 2 γ z

/-- Definitional formula for `sobolevRawWeight`. -/
theorem sobolevRawWeight_def (α γ z : ℝ) :
    sobolevRawWeight α γ z =
      if |z| ≤ 1 / 2 then (1 / 4 - z ^ 2) ^ 2 / (γ + |z| ^ (2 * α)) else 0 := rfl

/-- Agreement of `sobolevRawWeight` with `sobolevRawWeightGen α 2`. -/
theorem sobolevRawWeight_eq_gen (α γ z : ℝ) :
    sobolevRawWeight α γ z = sobolevRawWeightGen α 2 γ z := rfl

/-- On `[-1 / 2, 1 / 2]`, `sobolevRawWeight α γ z` equals
`(1 / 4 - z ^ 2) ^ 2 / (γ + |z| ^ (2 * α))`. -/
theorem sobolevRawWeight_eq_of_abs_le (α γ : ℝ) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    sobolevRawWeight α γ z = (1 / 4 - z ^ 2) ^ 2 / (γ + |z| ^ (2 * α)) := by
  rw [sobolevRawWeight_def]
  exact ite_eq_left_iff.mpr fun nh ↦ absurd hz nh

/-- Nonnegativity of `sobolevRawWeight` whenever `0 ≤ γ`. -/
theorem sobolevRawWeight_nonneg (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    0 ≤ sobolevRawWeight α γ z :=
  sobolevRawWeightGen_nonneg α 2 hγ z

/-- Strict positivity of `sobolevRawWeight` on `(-1 / 2, 1 / 2)` for `0 < γ`. -/
theorem sobolevRawWeight_pos_of_abs_lt (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {z : ℝ}
    (hz : |z| < 1 / 2) :
    0 < sobolevRawWeight α γ z := by
  rw [sobolevRawWeight_eq_of_abs_le α γ hz.le]
  have hsq : z ^ 2 < 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z]
  exact div_pos (pow_pos (sub_pos.mpr hsq) 2)
    (add_pos_of_pos_of_nonneg hγ (Real.rpow_nonneg (abs_nonneg z) _))

/-- `sobolevRawWeight` vanishes at `|z| = 1 / 2`. -/
theorem sobolevRawWeight_eq_zero_of_abs_eq (α γ : ℝ) {z : ℝ} (hz : |z| = 1 / 2) :
    sobolevRawWeight α γ z = 0 := by
  rw [sobolevRawWeight_eq_of_abs_le α γ hz.le]
  have hsq : z ^ 2 = 1 / 4 := by rw [← sq_abs, hz]; norm_num
  rw [hsq, sub_self, zero_pow two_ne_zero, zero_div]

/-- `sobolevRawWeight` vanishes for `1 / 2 < |z|`. -/
theorem sobolevRawWeight_eq_zero_of_abs_gt (α γ : ℝ) {z : ℝ} (hz : 1 / 2 < |z|) :
    sobolevRawWeight α γ z = 0 :=
  sobolevRawWeightGen_eq_zero_of_abs_gt α 2 γ hz

/-- Discrete normalization constant `c_{α,β,γ}` at half-bandwidth `n0` (`N = 2 * n0`), defined as
the inverse of the discrete sum of `sobolevRawWeight` over `k ∈ Finset.Icc (-(n0 : ℤ)) n0`. -/
noncomputable def sobolevNormConst (n0 : ℕ) (α γ : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, sobolevRawWeight α γ ((k : ℝ) / (2 * (n0 : ℝ))))⁻¹

/-- Definitional formula for `sobolevNormConst`. -/
theorem sobolevNormConst_def (n0 : ℕ) (α γ : ℝ) :
    sobolevNormConst n0 α γ =
      (∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, sobolevRawWeight α γ ((k : ℝ) / (2 * (n0 : ℝ))))⁻¹ :=
  rfl

private lemma sobolevRawWeight_sum_pos {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, sobolevRawWeight α γ ((k : ℝ) / (2 * (n0 : ℝ))) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(n0 : ℤ)) n0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h0_pos : 0 < sobolevRawWeight α γ (((0 : ℤ) : ℝ) / (2 * (n0 : ℝ))) := by
    rw [Int.cast_zero, zero_div]
    exact sobolevRawWeight_pos_of_abs_lt α hγ (by norm_num)
  exact Finset.sum_pos' (fun k _ ↦ sobolevRawWeight_nonneg α hγ.le _) ⟨0, h0_mem, h0_pos⟩

/-- Positivity of `sobolevNormConst n0 α γ` for `0 < n0` and `0 < γ`. -/
theorem sobolevNormConst_pos {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < sobolevNormConst n0 α γ :=
  inv_pos.mpr (sobolevRawWeight_sum_pos hn0 α hγ)

/-- Normalized Sobolev weight function `g_{α,β,γ}` (Section 2.5, Eq. (22), `β = 2` specialization)
at half-bandwidth `n0` (`N = 2 * n0`). -/
noncomputable def sobolevWeight (n0 : ℕ) (α γ z : ℝ) : ℝ :=
  sobolevNormConst n0 α γ * sobolevRawWeight α γ z

/-- Definitional formula for `sobolevWeight`. -/
theorem sobolevWeight_def (n0 : ℕ) (α γ z : ℝ) :
    sobolevWeight n0 α γ z = sobolevNormConst n0 α γ * sobolevRawWeight α γ z := rfl

/-- Nonnegativity of `sobolevWeight` whenever `0 ≤ γ`. -/
theorem sobolevWeight_nonneg (n0 : ℕ) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    0 ≤ sobolevWeight n0 α γ z := by
  rw [sobolevWeight_def]
  have hc : 0 ≤ sobolevNormConst n0 α γ :=
    inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sobolevRawWeight_nonneg α hγ _)
  exact mul_nonneg hc (sobolevRawWeight_nonneg α hγ z)

/-- Interior grid-point positivity: for `0 < n0`, `0 < γ`, and `k ∈ Finset.Ioo (-(n0 : ℤ)) n0`,
`0 < sobolevWeight n0 α γ (k / (2 * n0))`. -/
theorem sobolevWeight_grid_pos {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {k : ℤ}
    (hk : k ∈ Finset.Ioo (-(n0 : ℤ)) n0) :
    0 < sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) := by
  rw [Finset.mem_Ioo] at hk
  have hn0_pos : (0 : ℝ) < n0 := Nat.cast_pos.mpr hn0
  have h2n : (0 : ℝ) < 2 * (n0 : ℝ) := by positivity
  have habs : |(k : ℝ) / (2 * (n0 : ℝ))| < 1 / 2 := by
    rw [abs_div, abs_of_pos h2n]
    have hk_abs : |(k : ℝ)| < n0 := abs_lt.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    rw [div_lt_iff₀ h2n]
    linarith
  exact mul_pos (sobolevNormConst_pos hn0 α hγ) (sobolevRawWeight_pos_of_abs_lt α hγ habs)

/-- Boundary vanishing of `sobolevWeight` at the left endpoint `k = -n0` (`z = -1 / 2`) for
`0 < n0`. -/
theorem sobolevWeight_boundary_neg {n0 : ℕ} (hn0 : 0 < n0) (α γ : ℝ) :
    sobolevWeight n0 α γ ((-(n0 : ℤ) : ℝ) / (2 * (n0 : ℝ))) = 0 := by
  have hn0_pos : (0 : ℝ) < n0 := Nat.cast_pos.mpr hn0
  have hn0_ne : (n0 : ℝ) ≠ 0 := hn0_pos.ne'
  rw [sobolevWeight_def, sobolevRawWeight_eq_zero_of_abs_eq α γ
    (by simp [abs_div, abs_of_pos hn0_pos]; field_simp [hn0_ne]), mul_zero]

/-- Boundary vanishing of `sobolevWeight` at the right endpoint `k = n0` (`z = 1 / 2`) for
`0 < n0`. -/
theorem sobolevWeight_boundary_pos {n0 : ℕ} (hn0 : 0 < n0) (α γ : ℝ) :
    sobolevWeight n0 α γ (((n0 : ℤ) : ℝ) / (2 * (n0 : ℝ))) = 0 := by
  have hn0_pos : (0 : ℝ) < n0 := Nat.cast_pos.mpr hn0
  have hn0_ne : (n0 : ℝ) ≠ 0 := hn0_pos.ne'
  rw [sobolevWeight_def, sobolevRawWeight_eq_zero_of_abs_eq α γ
    (by simp [abs_div, abs_of_pos hn0_pos]; field_simp [hn0_ne]), mul_zero]

/-- `sobolevWeight` vanishes outside `[-1 / 2, 1 / 2]`. -/
theorem sobolevWeight_eq_zero_of_abs_gt (n0 : ℕ) (α γ : ℝ) {z : ℝ} (hz : 1 / 2 < |z|) :
    sobolevWeight n0 α γ z = 0 := by
  rw [sobolevWeight_def, sobolevRawWeight_eq_zero_of_abs_gt α γ hz, mul_zero]

/-- Normalization of `sobolevWeight` over the symmetric grid `Finset.Icc (-(n0 : ℤ)) n0`. -/
theorem sum_sobolevWeight_eq_one {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) = 1 := by
  simp_rw [sobolevWeight_def, ← Finset.mul_sum, sobolevNormConst_def]
  exact inv_mul_cancel₀ (sobolevRawWeight_sum_pos hn0 α hγ).ne'

/-- Literal oscillatory kernel "norm" `||g||_{1, 2 n0}` printed in `main.tex`
(Section 2.5, Eq. (21)): `∑ k ∈ Icc (-n0) n0, g (k / (2 * n0)) * exp (2π i k x)`. -/
noncomputable def kernelOscNorm (n0 : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
    (g ((k : ℝ) / (2 * (n0 : ℝ))) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x)

/-- Definitional formula for `kernelOscNorm`. -/
theorem kernelOscNorm_def (n0 : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    kernelOscNorm n0 g x =
      ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
        (g ((k : ℝ) / (2 * (n0 : ℝ))) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x) := rfl

/-- Literal Sobolev kernel expression `S_{α,β,γ, 2 n0}` printed in `main.tex`
(Section 2.5, Eq. (23)), dividing by the oscillatory `kernelOscNorm`. -/
noncomputable def sobolevKernelLiteral (n0 : ℕ) (α γ x : ℝ) : ℂ :=
  ((1 + Complex.exp (-2 * Real.pi * Complex.I * x)) /
      (2 * kernelOscNorm n0 (sobolevWeight n0 α γ) x)) *
    ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
      (sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * x)

/-- Definitional formula for `sobolevKernelLiteral`. -/
theorem sobolevKernelLiteral_def (n0 : ℕ) (α γ x : ℝ) :
    sobolevKernelLiteral n0 α γ x =
      ((1 + Complex.exp (-2 * Real.pi * Complex.I * x)) /
          (2 * kernelOscNorm n0 (sobolevWeight n0 α γ) x)) *
        ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
          (sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * k * x) := rfl

/-- **Collapse of the literal printed Sobolev kernel (Section 2.5, Eqs. (21) & (23))**: whenever
`kernelOscNorm n0 (sobolevWeight n0 α γ) x ≠ 0`, the trigonometric sum cancels and
`sobolevKernelLiteral n0 α γ x` reduces to the weight-independent factor
`(1 + Complex.exp (-2 * Real.pi * Complex.I * x)) / 2`. -/
theorem sobolevKernelLiteral_collapse (n0 : ℕ) (α γ x : ℝ)
    (hx : kernelOscNorm n0 (sobolevWeight n0 α γ) x ≠ 0) :
    sobolevKernelLiteral n0 α γ x = (1 + Complex.exp (-2 * Real.pi * Complex.I * x)) / 2 := by
  rw [sobolevKernelLiteral_def, ← kernelOscNorm_def]
  field_simp [hx]

/-- Repaired scalar discrete `L^1` norm `∑ k ∈ Icc (-n0) n0, |g (k / (2 * n0))|` of a weight
function `g` at half-bandwidth `n0` (`N = 2 * n0`). -/
noncomputable def sobolevDiscreteL1Norm (n0 : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, |g ((k : ℝ) / (2 * (n0 : ℝ)))|

/-- Definitional formula for `sobolevDiscreteL1Norm`. -/
theorem sobolevDiscreteL1Norm_def (n0 : ℕ) (g : ℝ → ℝ) :
    sobolevDiscreteL1Norm n0 g =
      ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, |g ((k : ℝ) / (2 * (n0 : ℝ)))| := rfl

/-- For `0 < n0` and `0 < γ`, the repaired scalar discrete `L^1` norm of `sobolevWeight n0 α γ`
equals `1`. -/
theorem sobolevDiscreteL1Norm_sobolevWeight_eq_one {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    sobolevDiscreteL1Norm n0 (sobolevWeight n0 α γ) = 1 := by
  rw [sobolevDiscreteL1Norm_def]
  calc ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, |sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ)))|
      = ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) :=
        Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (sobolevWeight_nonneg n0 α hγ.le _)
    _ = 1 := sum_sobolevWeight_eq_one hn0 α hγ

/-- Repaired scalar-normalized Sobolev kernel `S_{α,β,γ, 2 n0}` using `sobolevDiscreteL1Norm`
instead of the oscillatory `kernelOscNorm`. -/
noncomputable def sobolevKernel (n0 : ℕ) (α γ x : ℝ) : ℂ :=
  ((1 + Complex.exp (-2 * Real.pi * Complex.I * x)) /
      (2 * (sobolevDiscreteL1Norm n0 (sobolevWeight n0 α γ) : ℂ))) *
    ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
      (sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * k * x)

/-- Definitional formula for `sobolevKernel`. -/
theorem sobolevKernel_def (n0 : ℕ) (α γ x : ℝ) :
    sobolevKernel n0 α γ x =
      ((1 + Complex.exp (-2 * Real.pi * Complex.I * x)) /
          (2 * (sobolevDiscreteL1Norm n0 (sobolevWeight n0 α γ) : ℂ))) *
        ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
          (sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * k * x) := rfl

/-- Normalization at `x = 0`: `sobolevKernel n0 α γ 0 = 1` for `0 < n0` and `0 < γ`. -/
theorem sobolevKernel_zero {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    sobolevKernel n0 α γ 0 = 1 := by
  rw [sobolevKernel_def, sobolevDiscreteL1Norm_sobolevWeight_eq_one hn0 α hγ]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_one, ← Complex.ofReal_sum, sum_sobolevWeight_eq_one hn0 α hγ]
  norm_num

/-- Trigonometric Fourier coefficient `(w_k + w_{k+1}) / 2` of `sobolevKernel n0 α γ` at mode
`k ∈ Finset.Ico (-(n0 : ℤ)) n0`. -/
noncomputable def sobolevTrigWeight (n0 : ℕ) (α γ : ℝ) (k : ℤ) : ℝ :=
  (sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) +
      sobolevWeight n0 α γ (((k + 1 : ℤ) : ℝ) / (2 * (n0 : ℝ)))) / 2

/-- Definitional formula for `sobolevTrigWeight`. -/
theorem sobolevTrigWeight_def (n0 : ℕ) (α γ : ℝ) (k : ℤ) :
    sobolevTrigWeight n0 α γ k =
      (sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) +
          sobolevWeight n0 α γ (((k + 1 : ℤ) : ℝ) / (2 * (n0 : ℝ)))) / 2 := rfl

/-- For `0 < n0`, `0 < γ`, and `k ∈ Finset.Ico (-(n0 : ℤ)) n0`, `sobolevTrigWeight n0 α γ k`
is strictly positive. -/
theorem sobolevTrigWeight_pos {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) {k : ℤ}
    (hk : k ∈ Finset.Ico (-(n0 : ℤ)) n0) :
    0 < sobolevTrigWeight n0 α γ k := by
  rw [Finset.mem_Ico] at hk
  rw [sobolevTrigWeight_def]
  rcases hk.1.eq_or_lt with rfl | hlt
  · have hmem : -(n0 : ℤ) + 1 ∈ Finset.Ioo (-(n0 : ℤ)) n0 :=
      Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hw0 : 0 ≤ sobolevWeight n0 α γ (((-(n0 : ℤ) : ℤ) : ℝ) / (2 * (n0 : ℝ))) :=
      sobolevWeight_nonneg n0 α hγ.le _
    have hw1 := sobolevWeight_grid_pos hn0 α hγ hmem
    linarith
  · have hmem : k ∈ Finset.Ioo (-(n0 : ℤ)) n0 := Finset.mem_Ioo.mpr ⟨hlt, hk.2⟩
    have hw0 := sobolevWeight_grid_pos hn0 α hγ hmem
    have hw1 := sobolevWeight_nonneg n0 α hγ.le (((k + 1 : ℤ) : ℝ) / (2 * (n0 : ℝ)))
    linarith

/-- **Trigonometric sum expansion** of `sobolevKernel n0 α γ` on `Finset.Ico (-(n0 : ℤ)) n0` for
`0 < n0` and `0 < γ`. -/
theorem sobolevKernel_eq_sum {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    sobolevKernel n0 α γ x =
      ∑ k ∈ Finset.Ico (-(n0 : ℤ)) n0,
        (sobolevTrigWeight n0 α γ k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  let w : ℤ → ℂ := fun k ↦ (sobolevWeight n0 α γ ((k : ℝ) / (2 * (n0 : ℝ))) : ℂ)
  have hw_neg : w (-(n0 : ℤ)) = 0 := by
    simpa [w] using congrArg Complex.ofReal (sobolevWeight_boundary_neg hn0 α γ)
  have hw_pos : w (n0 : ℤ) = 0 := by
    simpa [w] using congrArg Complex.ofReal (sobolevWeight_boundary_pos hn0 α γ)
  have hdrop_pos :
      (∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0, w k * Complex.exp (2 * Real.pi * Complex.I * k * x)) =
        ∑ k ∈ Finset.Ico (-(n0 : ℤ)) n0, w k * Complex.exp (2 * Real.pi * Complex.I * k * x) := by
    have hsplit : Finset.Icc (-(n0 : ℤ)) n0 = insert (n0 : ℤ) (Finset.Ico (-(n0 : ℤ)) n0) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : (n0 : ℤ) ∉ Finset.Ico (-(n0 : ℤ)) n0 := by simp
    rw [hsplit, Finset.sum_insert hnot, hw_pos, zero_mul, zero_add]
  have hshift :
      Complex.exp (-2 * Real.pi * Complex.I * x) *
          (∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
            w k * Complex.exp (2 * Real.pi * Complex.I * k * x)) =
        ∑ k ∈ Finset.Ico (-(n0 : ℤ)) n0,
          w (k + 1) * Complex.exp (2 * Real.pi * Complex.I * k * x) := by
    rw [Finset.mul_sum]
    have hterm (k : ℤ) :
        Complex.exp (-2 * Real.pi * Complex.I * x) *
            (w k * Complex.exp (2 * Real.pi * Complex.I * k * x)) =
          w k * Complex.exp (2 * Real.pi * Complex.I * ((k - 1 : ℤ) : ℝ) * x) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hterm]
    have hbij :
        (∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
            w k * Complex.exp (2 * Real.pi * Complex.I * ((k - 1 : ℤ) : ℝ) * x)) =
          ∑ j ∈ Finset.Icc (-(n0 : ℤ) - 1) ((n0 : ℤ) - 1),
            w (j + 1) * Complex.exp (2 * Real.pi * Complex.I * j * x) := by
      refine Finset.sum_nbij (fun k ↦ k - 1) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩
      · intro k _; simp
    rw [hbij]
    have hsplit : Finset.Icc (-(n0 : ℤ) - 1) ((n0 : ℤ) - 1) =
        insert (-(n0 : ℤ) - 1) (Finset.Ico (-(n0 : ℤ)) n0) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : -(n0 : ℤ) - 1 ∉ Finset.Ico (-(n0 : ℤ)) n0 := by simp
    rw [hsplit, Finset.sum_insert hnot, show -(n0 : ℤ) - 1 + 1 = -(n0 : ℤ) by omega, hw_neg,
      zero_mul, zero_add]
  rw [sobolevKernel_def, sobolevDiscreteL1Norm_sobolevWeight_eq_one hn0 α hγ, Complex.ofReal_one,
    mul_one, add_div, add_mul, one_div, mul_comm (2 : ℂ)⁻¹ _,
    div_eq_mul_inv (Complex.exp (-2 * Real.pi * Complex.I * x)) 2,
    mul_assoc _ (2 : ℂ)⁻¹ _, mul_comm (2 : ℂ)⁻¹ _, ← mul_assoc _ _ (2 : ℂ)⁻¹]
  change (∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
      w k * Complex.exp (2 * Real.pi * Complex.I * k * x)) * (2 : ℂ)⁻¹ +
    (Complex.exp (-2 * Real.pi * Complex.I * x) *
      ∑ k ∈ Finset.Icc (-(n0 : ℤ)) n0,
        w k * Complex.exp (2 * Real.pi * Complex.I * k * x)) * (2 : ℂ)⁻¹ = _
  rw [hshift, hdrop_pos, ← add_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, sobolevTrigWeight_def]
  push_cast [w]
  ring

/-- The trigonometric coefficients `sobolevTrigWeight n0 α γ` sum to `1` over
`Finset.Ico (-(n0 : ℤ)) n0` for `0 < n0` and `0 < γ`. -/
theorem sum_sobolevTrigWeight_eq_one {n0 : ℕ} (hn0 : 0 < n0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∑ k ∈ Finset.Ico (-(n0 : ℤ)) n0, sobolevTrigWeight n0 α γ k = 1 := by
  have h0 := sobolevKernel_eq_sum hn0 α hγ 0
  rw [sobolevKernel_zero hn0 α hγ] at h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_sum] at h0
  exact Complex.ofReal_inj.mp h0.symm

/-- Continuity of `sobolevKernel n0 α γ` on `ℝ`. -/
@[fun_prop]
theorem continuous_sobolevKernel (n0 : ℕ) (α γ : ℝ) : Continuous (sobolevKernel n0 α γ) := by
  rw [funext (sobolevKernel_def n0 α γ)]
  fun_prop

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℂ)) = -Complex.I := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ) = -(Real.pi : ℂ) / 2 * Complex.I by ring]
  exact Complex.exp_neg_pi_div_two_mul_I

private lemma sobolevWeight_two_symm :
    sobolevWeight 2 1 (1 / 100) (((-1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) =
      sobolevWeight 2 1 (1 / 100) (((1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) := by
  have h1 : |((-1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))| ≤ 1 / 2 := by norm_num
  have h2 : |((1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))| ≤ 1 / 2 := by norm_num
  rw [sobolevWeight_def, sobolevWeight_def, sobolevRawWeight_eq_of_abs_le 1 (1 / 100) h1,
    sobolevRawWeight_eq_of_abs_le 1 (1 / 100) h2]
  norm_num

private lemma sum_Icc_neg_two_two {α : Type*} [AddCommMonoid α] (f : ℤ → α) :
    ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ), f k =
      f (-2) + (f (-1) + (f 0 + (f 1 + f 2))) := by
  have hIcc : Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) = {-2, -1, 0, 1, 2} := by decide
  rw [hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma kernelOscNorm_two_quarter :
    kernelOscNorm 2 (sobolevWeight 2 1 (1 / 100)) (1 / 4) =
      (sobolevWeight 2 1 (1 / 100) 0 : ℂ) := by
  have hn0 : (0 : ℕ) < 2 := by norm_num
  rw [kernelOscNorm_def, sum_Icc_neg_two_two]
  have hm2 : sobolevWeight 2 1 (1 / 100) (((-2 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 0 := by
    simpa using sobolevWeight_boundary_neg hn0 1 (1 / 100)
  have hp2 : sobolevWeight 2 1 (1 / 100) (((2 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 0 := by
    simpa using sobolevWeight_boundary_pos hn0 1 (1 / 100)
  have hexp_neg : Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) =
      -Complex.I := by
    simpa [mul_neg, mul_one] using exp_neg_pi_div_two_mul_I
  have hexp_pos : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) =
      Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have h0 : ((0 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 0 := by norm_num
  rw [hm2, hp2, sobolevWeight_two_symm, h0, hexp_neg, hexp_pos]
  push_cast
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_add, add_zero]
  ring

/-- Concrete separation witness showing that the literal oscillatory formula
`sobolevKernelLiteral` disagrees with the scalar-normalized `sobolevKernel` at
`n0 = 2`, `α = 1`, `γ = 1 / 100`, `x = 1 / 4`. -/
theorem exists_sobolevKernelLiteral_ne_sobolevKernel :
    ∃ (n0 : ℕ) (α γ x : ℝ), 0 < n0 ∧ 0 < γ ∧
      kernelOscNorm n0 (sobolevWeight n0 α γ) x ≠ 0 ∧
      sobolevKernelLiteral n0 α γ x ≠ sobolevKernel n0 α γ x := by
  have hn0 : (0 : ℕ) < 2 := by norm_num
  have hγ : (0 : ℝ) < 1 / 100 := by norm_num
  have hw0_pos : 0 < sobolevWeight 2 1 (1 / 100) 0 := by
    have h0 : ((0 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 0 := by norm_num
    nth_rewrite 2 [← h0]
    exact sobolevWeight_grid_pos hn0 1 hγ
      (Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩ : (0 : ℤ) ∈ Finset.Ioo (-((2 : ℕ) : ℤ)) 2)
  have hosc_ne : kernelOscNorm 2 (sobolevWeight 2 1 (1 / 100)) (1 / 4) ≠ 0 := by
    rw [kernelOscNorm_two_quarter]
    exact Complex.ofReal_ne_zero.mpr hw0_pos.ne'
  refine ⟨2, 1, 1 / 100, 1 / 4, hn0, hγ, hosc_ne, ?_⟩
  have hw1_pos : 0 < sobolevWeight 2 1 (1 / 100) (((1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) :=
    sobolevWeight_grid_pos hn0 1 hγ
      (Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩ : (1 : ℤ) ∈ Finset.Ioo (-((2 : ℕ) : ℤ)) 2)
  have hsum1 : sobolevWeight 2 1 (1 / 100) 0 +
      2 * sobolevWeight 2 1 (1 / 100) (((1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 1 := by
    have htot := sum_sobolevWeight_eq_one hn0 1 hγ
    rw [sum_Icc_neg_two_two] at htot
    have hm2 : sobolevWeight 2 1 (1 / 100) (((-2 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 0 := by
      simpa using sobolevWeight_boundary_neg hn0 1 (1 / 100)
    have hp2 : sobolevWeight 2 1 (1 / 100) (((2 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 0 := by
      simpa using sobolevWeight_boundary_pos hn0 1 (1 / 100)
    have h0 : ((0 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 0 := by norm_num
    rw [hm2, hp2, sobolevWeight_two_symm, h0] at htot
    linarith
  have hw0_lt_one : sobolevWeight 2 1 (1 / 100) 0 < 1 := by linarith
  rw [sobolevKernelLiteral_collapse 2 1 (1 / 100) (1 / 4) hosc_ne, sobolevKernel_def,
    sobolevDiscreteL1Norm_sobolevWeight_eq_one hn0 1 hγ, Complex.ofReal_one, mul_one,
    ← kernelOscNorm_def, kernelOscNorm_two_quarter]
  have hfac_ne : (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℂ))) / 2 ≠ 0 := by
    rw [exp_neg_pi_div_two_mul_I]
    intro h0
    have him := congrArg Complex.im h0
    norm_num at him
  intro heq
  have hmul : (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℂ))) / 2 * 1 =
      (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℂ))) / 2 *
        (sobolevWeight 2 1 (1 / 100) 0 : ℂ) := by
    simpa using heq
  have hc : (1 : ℂ) = (sobolevWeight 2 1 (1 / 100) 0 : ℂ) := mul_left_cancel₀ hfac_ne hmul
  have hr : (1 : ℝ) = sobolevWeight 2 1 (1 / 100) 0 := Complex.ofReal_inj.mp hc
  linarith

/-- `1`-periodicity of `sobolevKernel n0 α γ` under integer shifts. -/
theorem sobolevKernel_add_int (n0 : ℕ) (α γ x : ℝ) (n : ℤ) :
    sobolevKernel n0 α γ (x + n) = sobolevKernel n0 α γ x := by
  have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * ((x + (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * x) := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((x + (n : ℝ) : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * x + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp2 (k : ℤ) : Complex.exp (2 * Real.pi * Complex.I * k * ((x + (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * k * x) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * k * ((x + (n : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * k * x + ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [sobolevKernel_def, hexp1, hexp2]

end SobolevKernel

end Papers.arxiv_2310_15310
