module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2306_01278.ProjectionPath

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multivariate Normal Geodesic Velocity Approximations and Printed-Formula Erratum

This module formalizes the Taylor and component-wise / eigenvector velocity approximations from
Section 3.2 and Supplementary Section S.2 of Lawson, Burrage, Mengersen, and dos Santos
(`arXiv:2306.01278v1`), building on `Papers.arxiv_2306_01278.ProjectionPath` (which
formalizes the Calvo–Oller SPD embedding, projection path, and projection velocity):

1. **Small-`x` Taylor velocity approximation and Sherman–Morrison–Woodbury identity**
   (`\eqref{taylor_approximation}`, Supplement S.2): the zero-`x` hyperbolic identity,
   `(I - A⁻¹)⁻¹ = I - (I - A)⁻¹`, `mvnTaylorApproxVelocity`, equal-means exactness, and
   equivalence with the canonical-coordinate formula.
2. **Component-wise / eigenvector velocity approximation and printed-formula erratum**
   (`\eqref{MVNgeodesics_approx}`): `mvnEigenBasisApproxVelocity`, `mvnEigenApproxVelocity`,
   `Real.sign`-square-root form, symmetry, sign-flip invariance, equal-means and axis-aligned
   diagonal exactness, and a bivariate (`Fin 2`) counterexample to the printed `γ_j` formula.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_01278.mvnMatrixCosh_sinh_zero_mean_exp`,
  `Papers.arxiv_2306_01278.isUnit_one_sub_inv_of_isUnit`,
  `Papers.arxiv_2306_01278.inv_one_sub_inv_eq`,
  `Papers.arxiv_2306_01278.mvnTaylorApproxVelocity`,
  `Papers.arxiv_2306_01278.mvnTaylorApproxVelocity_fst_eq_canonical`.
- `Papers.arxiv_2306_01278.mvnEigenBasisApproxVelocity`,
  `Papers.arxiv_2306_01278.mvnEigenBasisApproxVelocity_fst_eq_sign_sqrt`,
  `Papers.arxiv_2306_01278.mvnEigenBasisApproxVelocity_sign_flip`,
  `Papers.arxiv_2306_01278.mvnEigenApproxVelocity`,
  `Papers.arxiv_2306_01278.mvnEigenApproxVelocity_zero_mean`,
  `Papers.arxiv_2306_01278.mvnOriginGeodesic_mvnEigenBasisApproxVelocity_diagonal`,
  `Papers.arxiv_2306_01278.mvnPaperEigenBasisApproxVelocity`,
  `Papers.arxiv_2306_01278.exists_counterexample_paperEigenApprox`.

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  - Small-`x` Taylor approximation and SMW identity: `\label{taylor_approximation}` (lines
    432–440, 766–799).
  - Eigenvector velocity approximation: `\label{MVNgeodesics_approx}` (lines 442–451).

## Formalization Notes

- Section 3.2 (`MVNgeodesics.tex`, `\eqref{MVNgeodesics_approx}`, line 449, `arXiv:2306.01278v1`)
  prints `\gamma_j = \sqrt{\alpha_j^2 + 8 (\mathbf{v}_j^T \boldsymbol{\delta}_t) \lambda_j^2}`,
  omitting the square on `(\mathbf{v}_j^T \boldsymbol{\delta}_t)` (present in Table 1 line 296
  and Supplement S.1 line 724). For `\mathbf{v}_0^T \boldsymbol{\delta}_t = 2` on `Fin 2` with
  `\Sigma_t = I`, the printed formula gives `\Delta_{00}(1) = 4 - 2\sqrt{3} \neq 1`
  (`exists_counterexample_paperEigenApprox`), whereas squaring restores axis-aligned exactness.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Private matrix and functional-calculus helpers -/

section PrivateHelpers

private lemma isSymm_iff_isHermitian_real {n : Type*} (A : Matrix n n ℝ) :
    A.IsSymm ↔ A.IsHermitian := by
  rw [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma isHermitian_cfc_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f A)

private lemma isSymm_cfc_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (f : ℝ → ℝ) : (cfc f A).IsSymm :=
  (isSymm_iff_isHermitian_real _).mpr (isHermitian_cfc_real f)

private lemma cfc_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (c : ι → ℝ) :
    cfc f (Matrix.diagonal c) = Matrix.diagonal (f ∘ c) := by
  have hdiag : (Matrix.diagonal c).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint c (funext fun _ ↦ IsSelfAdjoint.all _)
  apply Matrix.toEuclideanLin.injective; apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro j
  have heig : (Matrix.diagonal c).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
      c j • EuclideanSpace.single j (1 : ℝ) := by ext i; simp [Matrix.toLpLin_apply]
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    hdiag.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext i; simp [Matrix.toLpLin_apply, Function.comp_apply]

private lemma covariancePseudoInverse_diagonal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    (Matrix.diagonal c).covariancePseudoInverse = Matrix.diagonal (fun j ↦ (c j)⁻¹) := by
  rw [Matrix.covariancePseudoInverse_of_posSemidef (Matrix.PosSemidef.diagonal hc),
    cfc_diagonal_real]; rfl

private lemma inv_diagonal_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ j, 0 < d j) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [(hd i).ne']
  · simp [hij]

end PrivateHelpers

/-! ### 1. Small-`x` Taylor velocity approximation and Sherman–Morrison–Woodbury identity -/

section TaylorApproximation

/-- Zero-`x` hyperbolic matrix exponential identity: when `x = 0` and `G = B`, the hyperbolic
precision expression simplifies to `exp(-(t • B))`. -/
theorem mvnMatrixCosh_sinh_zero_mean_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (t : ℝ) :
    1 + (1 / 2 : ℝ) • (mvnMatrixCosh (t • B) - 1) +
        (1 / 2 : ℝ) • (mvnMatrixCosh (t • B) - 1) -
        (1 / 2 : ℝ) • mvnMatrixSinh (t • B) -
        (1 / 2 : ℝ) • mvnMatrixSinh (t • B) =
      NormedSpace.exp (-(t • B)) := by
  ext i j; simp only [mvnMatrixCosh_def, mvnMatrixSinh_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring

private lemma mul_one_sub_inv_one_sub_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (h1A : IsUnit (1 - A)) :
    (1 - A⁻¹) * (1 - (1 - A)⁻¹) = 1 := by
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hinv1A : (1 - A) * (1 - A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp h1A)
  have hX : 1 - (1 - A)⁻¹ = (-A) * (1 - A)⁻¹ := by
    calc 1 - (1 - A)⁻¹
      _ = (1 - A) * (1 - A)⁻¹ - 1 * (1 - A)⁻¹ := by rw [hinv1A, one_mul]
      _ = ((1 - A) - 1) * (1 - A)⁻¹ := (Matrix.sub_mul (1 - A) 1 (1 - A)⁻¹).symm
      _ = (-A) * (1 - A)⁻¹ := by simp
  calc (1 - A⁻¹) * (1 - (1 - A)⁻¹)
    _ = ((1 - A⁻¹) * (-A)) * (1 - A)⁻¹ := by rw [hX, Matrix.mul_assoc]
    _ = (1 - A) * (1 - A)⁻¹ := by rw [Matrix.sub_mul, one_mul, Matrix.mul_neg, hinvA]; abel_nf
    _ = 1 := hinv1A

/-- Invertibility of `1 - A⁻¹` when both `A` and `1 - A` are invertible. -/
theorem isUnit_one_sub_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (h1A : IsUnit (1 - A)) : IsUnit (1 - A⁻¹) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| IsUnit.of_mul_eq_one _ <| by
    simpa [Matrix.det_mul] using congrArg Matrix.det (mul_one_sub_inv_one_sub_eq_one hA h1A)

/-- Matrix Sherman–Morrison–Woodbury / Hua identity `(1 - A⁻¹)⁻¹ = 1 - (1 - A)⁻¹` when both `A`
and `1 - A` are invertible. -/
theorem inv_one_sub_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (h1A : IsUnit (1 - A)) :
    (1 - A⁻¹)⁻¹ = 1 - (1 - A)⁻¹ :=
  Matrix.inv_eq_right_inv (mul_one_sub_inv_one_sub_eq_one hA h1A)

/-- Small-`x` Taylor velocity approximation `(((I - (I - S_t)⁻¹) log(S_t) S_t⁻¹) μ_t, log(S_t))`
obtained from `G² ≈ B²`. -/
def mvnTaylorApproxVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (((1 - (1 - S_t)⁻¹) * cfc Real.log S_t * S_t⁻¹).toEuclideanLin μ_t, cfc Real.log S_t)

/-- Defining formula for `mvnTaylorApproxVelocity`. -/
theorem mvnTaylorApproxVelocity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    mvnTaylorApproxVelocity μ_t S_t =
      (((1 - (1 - S_t)⁻¹) * cfc Real.log S_t * S_t⁻¹).toEuclideanLin μ_t,
        cfc Real.log S_t) := by rfl

@[simp, grind =]
theorem mvnTaylorApproxVelocity_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnTaylorApproxVelocity μ_t S_t).1 =
      ((1 - (1 - S_t)⁻¹) * cfc Real.log S_t * S_t⁻¹).toEuclideanLin μ_t := by rfl

@[simp, grind =]
theorem mvnTaylorApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnTaylorApproxVelocity μ_t S_t).2 = cfc Real.log S_t := by rfl

/-- The matrix velocity component `(mvnTaylorApproxVelocity μ_t S_t).2` is symmetric. -/
theorem isSymm_mvnTaylorApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnTaylorApproxVelocity μ_t S_t).2.IsSymm := isSymm_cfc_real Real.log

/-- At equal means (`μ_t = 0`), `mvnTaylorApproxVelocity 0 S_t = (0, cfc Real.log S_t)`. -/
@[simp, grind =]
theorem mvnTaylorApproxVelocity_zero_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_t : Matrix ι ι ℝ) :
    mvnTaylorApproxVelocity (0 : EuclideanSpace ℝ ι) S_t = (0, cfc Real.log S_t) := by
  ext <;> simp [mvnTaylorApproxVelocity_fst, mvnTaylorApproxVelocity_snd]

/-- At `(0, 1)`, `mvnTaylorApproxVelocity 0 1 = (0, 0)`. -/
theorem mvnTaylorApproxVelocity_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    mvnTaylorApproxVelocity (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) = (0, 0) := by
  rw [mvnTaylorApproxVelocity_zero_mean, cfc_apply_one, Real.log_one, map_zero]

/-- Equal-means geodesic endpoint exactness: firing `mvnOriginGeodesic` at `t = 1` with
`mvnTaylorApproxVelocity 0 S_t` reaches `(0, S_t)`. -/
theorem mvnOriginGeodesic_mvnTaylorApproxVelocity_zero_mean {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) :
    mvnOriginGeodesic 1 (mvnTaylorApproxVelocity (0 : EuclideanSpace ℝ ι) S_t).1
      (mvnTaylorApproxVelocity (0 : EuclideanSpace ℝ ι) S_t).2 = (0, S_t) := by
  rw [mvnTaylorApproxVelocity_zero_mean, mvnOriginGeodesic_zero_mean_eq_exp, one_smul,
    hS_t.exp_cfc_log]

/-- Logarithm inversion identity `cfc Real.log S_t⁻¹ = -cfc Real.log S_t` for positive-definite
`S_t`. -/
theorem cfc_log_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) : cfc Real.log S_t⁻¹ = -cfc Real.log S_t := by
  let L := cfc Real.log S_t; have hL : L.IsHermitian := isHermitian_cfc_real Real.log
  have hnegL : (-L).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hL.eq]
  have hexp : NormedSpace.exp (-L) = S_t⁻¹ := by rw [Matrix.exp_neg, hS_t.exp_cfc_log]
  rw [← hexp, hnegL.cfc_log_exp]

/-- Equivalence of `(mvnTaylorApproxVelocity μ_t S_t).1` with the canonical-coordinate form
`((1 - Δ_t)⁻¹ * cfc Real.log S_t).toEuclideanLin δ_t` (`Δ_t = S_t⁻¹`,
`δ_t = S_t⁻¹.toEuclideanLin μ_t`) when `S_t` is positive definite and `1 - S_t` is invertible. -/
theorem mvnTaylorApproxVelocity_fst_eq_canonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (h1S_t : IsUnit (1 - S_t))
    (μ_t : EuclideanSpace ℝ ι) :
    let Δ_t := S_t⁻¹
    let δ_t := S_t⁻¹.toEuclideanLin μ_t
    (mvnTaylorApproxVelocity μ_t S_t).1 =
      ((1 - Δ_t)⁻¹ * cfc Real.log S_t).toEuclideanLin δ_t := by
  dsimp only
  rw [mvnTaylorApproxVelocity_fst, ← inv_one_sub_inv_eq hS_t.isUnit h1S_t, Matrix.mul_assoc]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

end TaylorApproximation

/-! ### 2. Component-wise / eigenvector velocity approximation and printed-formula erratum -/

section EigenApproximation

/-- Basis-explicit component-wise velocity approximation `(x, B)` with respect to an orthonormal
basis `v` and eigenvalue family `lam` (with repaired `γ_j = √(α_j² + 8 (v_jᵀ δ_t)² λ_j²)`). -/
def mvnEigenBasisApproxVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
  let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
  let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j ^ 2 * lam j ^ 2)
  let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
  (∑ j, (2 * g j * d j * lam j / γ j) • v j,
    ∑ j, ((α j / γ j) * g j) • mvnOuter (v j) (v j))

/-- Defining formula for `mvnEigenBasisApproxVelocity`. -/
theorem mvnEigenBasisApproxVelocity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    mvnEigenBasisApproxVelocity v lam μ_t S_t =
      (let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
       let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
       let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j ^ 2 * lam j ^ 2)
       let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
       (∑ j, (2 * g j * d j * lam j / γ j) • v j,
         ∑ j, ((α j / γ j) * g j) • mvnOuter (v j) (v j))) := by rfl

@[simp, grind =]
theorem mvnEigenBasisApproxVelocity_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnEigenBasisApproxVelocity v lam μ_t S_t).1 =
      let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
      let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
      let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j ^ 2 * lam j ^ 2)
      let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
      ∑ j, (2 * g j * d j * lam j / γ j) • v j := by rfl

@[simp, grind =]
theorem mvnEigenBasisApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnEigenBasisApproxVelocity v lam μ_t S_t).2 =
      let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
      let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
      let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j ^ 2 * lam j ^ 2)
      let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
      ∑ j, ((α j / γ j) * g j) • mvnOuter (v j) (v j) := by rfl

/-- Scalar equivalence of the repaired mean-velocity coefficient `2 * g * d * lam / γ` with
`Real.sign d * g * √((1 / 2) * (1 - (α / γ)²))` whenever `0 < lam`. -/
theorem eigenCoeffX_eq_sign_sqrt {d lam : ℝ} (hlam : 0 < lam) :
    let α := d ^ 2 - 2 * lam ^ 2 + 2 * lam
    let γ := Real.sqrt (α ^ 2 + 8 * d ^ 2 * lam ^ 2)
    let g := Real.arcosh (1 + γ ^ 2 / (8 * lam ^ 3))
    2 * g * d * lam / γ = Real.sign d * g * Real.sqrt ((1 / 2 : ℝ) * (1 - (α / γ) ^ 2)) := by
  dsimp only
  set α := d ^ 2 - 2 * lam ^ 2 + 2 * lam
  set γ := Real.sqrt (α ^ 2 + 8 * d ^ 2 * lam ^ 2)
  set g := Real.arcosh (1 + γ ^ 2 / (8 * lam ^ 3))
  by_cases hd : d = 0
  · subst hd; simp
  · have hrad_pos : 0 < α ^ 2 + 8 * d ^ 2 * lam ^ 2 := by positivity
    have hγ_ne : γ ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    have hγ_sq : γ ^ 2 = α ^ 2 + 8 * d ^ 2 * lam ^ 2 := Real.sq_sqrt hrad_pos.le
    have hsub : (1 / 2 : ℝ) * (1 - (α / γ) ^ 2) = (2 * |d| * lam / γ) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
      field_simp [hγ_ne]; rw [hγ_sq]; ring
    rw [hsub, Real.sqrt_sq (by positivity)]
    have hsign_abs : Real.sign d * |d| = d := by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
    conv_lhs => rw [← hsign_abs]
    ring

/-- Equivalence of `(mvnEigenBasisApproxVelocity v lam μ_t S_t).1` with the
`Real.sign`-square-root expression when all `lam j` are positive. -/
theorem mvnEigenBasisApproxVelocity_fst_eq_sign_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnEigenBasisApproxVelocity v lam μ_t S_t).1 =
      let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
      let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
      let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j ^ 2 * lam j ^ 2)
      let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
      ∑ j, (Real.sign (d j) * g j * Real.sqrt ((1 / 2 : ℝ) * (1 - (α j / γ j) ^ 2))) • v j := by
  rw [mvnEigenBasisApproxVelocity_fst]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eigenCoeffX_eq_sign_sqrt (hlam j)]

/-- The covariance velocity `(mvnEigenBasisApproxVelocity v lam μ_t S_t).2` is always
symmetric. -/
theorem isSymm_mvnEigenBasisApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnEigenBasisApproxVelocity v lam μ_t S_t).2.IsSymm := by
  rw [mvnEigenBasisApproxVelocity_snd]
  ext i k
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(isSymm_mvnOuter_self (v j)).apply i k]

/-- Sign-flip invariance of `mvnEigenBasisApproxVelocity`: negating any subset of basis vectors
`w j = ± v j` leaves both components `(x, B)` unchanged. -/
theorem mvnEigenBasisApproxVelocity_sign_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (hw : ∀ j, w j = v j ∨ w j = -v j)
    (lam : ι → ℝ) (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    mvnEigenBasisApproxVelocity w lam μ_t S_t = mvnEigenBasisApproxVelocity v lam μ_t S_t := by
  refine Prod.ext ?_ ?_
  · rw [mvnEigenBasisApproxVelocity_fst, mvnEigenBasisApproxVelocity_fst]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; rcases hw j with h | h
    · rw [h]
    · rw [h, inner_neg_left, neg_sq, mul_neg, neg_mul, neg_div, neg_smul, smul_neg, neg_neg]
  · rw [mvnEigenBasisApproxVelocity_snd, mvnEigenBasisApproxVelocity_snd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; rcases hw j with h | h
    · rw [h]
    · rw [h, inner_neg_left, neg_sq, mvnOuter_neg_left, mvnOuter_neg_right, neg_neg]

/-- The spectral eigenvector velocity approximation specializing `mvnEigenBasisApproxVelocity`
to the eigenpairs `(hS_t.inv.isHermitian.eigenvalues, hS_t.inv.isHermitian.eigenvectorBasis)` of
`S_t⁻¹`. -/
def mvnEigenApproxVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnEigenBasisApproxVelocity hS_t.inv.isHermitian.eigenvectorBasis
    hS_t.inv.isHermitian.eigenvalues μ_t S_t

/-- Defining formula for `mvnEigenApproxVelocity`. -/
theorem mvnEigenApproxVelocity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    mvnEigenApproxVelocity hS_t μ_t =
      mvnEigenBasisApproxVelocity hS_t.inv.isHermitian.eigenvectorBasis
        hS_t.inv.isHermitian.eigenvalues μ_t S_t := by rfl

@[simp, grind =]
theorem mvnEigenApproxVelocity_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    (mvnEigenApproxVelocity hS_t μ_t).1 =
      (mvnEigenBasisApproxVelocity hS_t.inv.isHermitian.eigenvectorBasis
        hS_t.inv.isHermitian.eigenvalues μ_t S_t).1 := by rfl

@[simp, grind =]
theorem mvnEigenApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    (mvnEigenApproxVelocity hS_t μ_t).2 =
      (mvnEigenBasisApproxVelocity hS_t.inv.isHermitian.eigenvectorBasis
        hS_t.inv.isHermitian.eigenvalues μ_t S_t).2 := by rfl

/-- Symmetry of `(mvnEigenApproxVelocity hS_t μ_t).2`. -/
theorem isSymm_mvnEigenApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) (μ_t : EuclideanSpace ℝ ι) :
    (mvnEigenApproxVelocity hS_t μ_t).2.IsSymm :=
  isSymm_mvnEigenBasisApproxVelocity_snd _ _ μ_t S_t

private lemma eigenCoeffB_zero_mean {lam : ℝ} (hlam : 0 < lam) :
    let α := (0 : ℝ) ^ 2 - 2 * lam ^ 2 + 2 * lam
    let γ := Real.sqrt (α ^ 2 + 8 * (0 : ℝ) ^ 2 * lam ^ 2)
    let g := Real.arcosh (1 + γ ^ 2 / (8 * lam ^ 3))
    (α / γ) * g = -Real.log lam := by
  dsimp only
  set α := (0 : ℝ) ^ 2 - 2 * lam ^ 2 + 2 * lam
  have hα : α = 2 * lam * (1 - lam) := by dsimp only [α]; ring
  rw [show Real.sqrt (α ^ 2 + 8 * (0 : ℝ) ^ 2 * lam ^ 2) = |α| by simp [Real.sqrt_sq_eq_abs]]
  have harg : 1 + |α| ^ 2 / (8 * lam ^ 3) = Real.cosh (Real.log lam) := by
    rw [sq_abs, hα, Real.cosh_eq, Real.exp_neg, Real.exp_log hlam]; field_simp [hlam.ne']; ring
  rw [harg]
  rcases lt_trichotomy lam 1 with hlt | rfl | hgt
  · have hα_pos : 0 < α := by rw [hα]; exact mul_pos (by positivity) (sub_pos.mpr hlt)
    rw [abs_of_pos hα_pos, div_self hα_pos.ne', one_mul, ← Real.cosh_neg,
      Real.arcosh_cosh (neg_nonneg.mpr (Real.log_neg hlam hlt).le)]
  · simp [hα]
  · have hα_neg : α < 0 := by
      rw [hα]; exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hgt)
    rw [abs_of_neg hα_neg, div_neg, div_self hα_neg.ne,
      Real.arcosh_cosh (Real.log_pos hgt).le]; ring

private lemma toEuclideanLin_sum_outer_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (c : ι → ℝ) (k : ι) :
    (∑ j, c j • mvnOuter (v j) (v j)).toEuclideanLin (v k) = c k • v k := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_mvnOuter]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [v.orthonormal.2 hjk, zero_smul, smul_zero])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  rw [real_inner_self_eq_norm_sq, v.orthonormal.1 k, one_pow, one_smul]

private lemma outer_basisFun_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    (∑ j, c j • mvnOuter (EuclideanSpace.basisFun ι ℝ j) (EuclideanSpace.basisFun ι ℝ j)) =
      Matrix.diagonal c := by
  apply Matrix.toEuclideanLin.injective; apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro k; rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_sum_outer_smul]
  ext i; simp [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]

/-- Equal-means exactness of `mvnEigenApproxVelocity`: for any positive-definite `S_t`,
`mvnEigenApproxVelocity hS_t 0 = (0, cfc Real.log S_t)`. -/
theorem mvnEigenApproxVelocity_zero_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) :
    mvnEigenApproxVelocity hS_t (0 : EuclideanSpace ℝ ι) = (0, cfc Real.log S_t) := by
  have hSinv := hS_t.inv; have hH := hSinv.isHermitian
  let v := hH.eigenvectorBasis; let lam := hH.eigenvalues
  have hlam_pos : ∀ j : ι, 0 < lam j := hSinv.eigenvalues_pos
  refine Prod.ext ?_ ?_
  · rw [mvnEigenApproxVelocity_fst, mvnEigenBasisApproxVelocity_fst]; simp [map_zero]
  · have hsum : (mvnEigenApproxVelocity hS_t (0 : EuclideanSpace ℝ ι)).2 =
        ∑ j, (-Real.log (lam j)) • mvnOuter (v j) (v j) := by
      rw [mvnEigenApproxVelocity_snd, mvnEigenBasisApproxVelocity_snd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_zero, inner_zero_right]; rw [eigenCoeffB_zero_mean (hlam_pos j)]
    rw [hsum]
    apply Matrix.toEuclideanLin.injective; apply v.toBasis.ext; intro k
    rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_sum_outer_smul]
    have hSeig : S_t.toEuclideanLin (v k) = (lam k)⁻¹ • v k := by
      have h1 := congrArg S_t.toEuclideanLin (hH.toEuclideanLin_eigenvectorBasis k)
      have hmul : S_t * S_t⁻¹ = 1 :=
        Matrix.mul_nonsing_inv S_t ((Matrix.isUnit_iff_isUnit_det S_t).mp hS_t.isUnit)
      rw [map_smul] at h1
      change (S_t.toEuclideanLin.comp S_t⁻¹.toEuclideanLin) (v k) = _ at h1
      rw [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one,
        LinearMap.id_apply] at h1
      have h1' : v k = lam k • S_t.toEuclideanLin (v k) := by simpa [v, lam] using h1
      rw [← inv_smul_eq_iff₀ (hlam_pos k).ne'] at h1'; exact h1'.symm
    rw [hS_t.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hSeig]
    have hli := Real.log_inv (lam k); erw [hli]; simp

/-- At `(0, 1)`, `mvnEigenApproxVelocity Matrix.PosDef.one 0 = (0, 0)`. -/
@[simp, grind =]
theorem mvnEigenApproxVelocity_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    mvnEigenApproxVelocity (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
      (0 : EuclideanSpace ℝ ι) = (0, 0) := by
  rw [mvnEigenApproxVelocity_zero_mean, cfc_apply_one, Real.log_one, map_zero]

/-- Equal-means geodesic endpoint exactness: firing `mvnOriginGeodesic` at `t = 1` with
`mvnEigenApproxVelocity hS_t 0` reaches `(0, S_t)`. -/
theorem mvnOriginGeodesic_mvnEigenApproxVelocity_zero_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_t : Matrix ι ι ℝ} (hS_t : S_t.PosDef) :
    mvnOriginGeodesic 1 (mvnEigenApproxVelocity hS_t (0 : EuclideanSpace ℝ ι)).1
      (mvnEigenApproxVelocity hS_t (0 : EuclideanSpace ℝ ι)).2 = (0, S_t) := by
  rw [mvnEigenApproxVelocity_zero_mean hS_t, mvnOriginGeodesic_zero_mean_eq_exp, one_smul,
    hS_t.exp_cfc_log]

private lemma mvnGeodesicG_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x_k : ℝ) (k : ι) (b g_diag : ι → ℝ) (hg_nonneg : ∀ j, 0 ≤ g_diag j)
    (hk : b k ^ 2 + 2 * x_k ^ 2 = g_diag k ^ 2)
    (hother : ∀ j, j ≠ k → b j ^ 2 = g_diag j ^ 2) :
    mvnGeodesicG (x_k • EuclideanSpace.single k (1 : ℝ)) (Matrix.diagonal b) =
      Matrix.diagonal g_diag := by
  rw [mvnGeodesicG_def]; refine CFC.sqrt_unique ?_ (Matrix.PosSemidef.diagonal hg_nonneg).nonneg
  rw [Matrix.diagonal_mul_diagonal, mvnGeodesicG2_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hik : i = k
    · subst hik
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, mvnOuter_apply,
        PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
      linear_combination -hk
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, mvnOuter_apply,
        PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne hik, smul_zero, mul_zero, add_zero]
      linear_combination -(hother i hik)
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
      mvnOuter_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul, mul_ite,
      ite_mul, zero_mul, mul_zero, zero_add]
    split_ifs with hik hjk
    · exact absurd (by simp_all) hij
    all_goals simp

private lemma mvnOriginCanonicalGeodesic_one_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x_k : ℝ) (k : ι) (b g_diag : ι → ℝ) (hg_nonneg : ∀ j, 0 ≤ g_diag j)
    (hk : b k ^ 2 + 2 * x_k ^ 2 = g_diag k ^ 2)
    (hother : ∀ j, j ≠ k → b j ^ 2 = g_diag j ^ 2) :
    mvnOriginCanonicalGeodesic 1 (x_k • EuclideanSpace.single k (1 : ℝ)) (Matrix.diagonal b) =
      (((-b k * (Real.cosh (g_diag k) - 1) * (g_diag k)⁻¹ ^ 2 +
          Real.sinh (g_diag k) * (g_diag k)⁻¹) * x_k) • EuclideanSpace.single k (1 : ℝ),
        Matrix.diagonal fun j ↦
          1 + (1 / 2 : ℝ) * (Real.cosh (g_diag j) - 1) +
            (1 / 2 : ℝ) * (b j ^ 2 * (Real.cosh (g_diag j) - 1) * (g_diag j)⁻¹ ^ 2) -
            Real.sinh (g_diag j) * (g_diag j)⁻¹ * b j) := by
  let x : EuclideanSpace ℝ ι := x_k • EuclideanSpace.single k (1 : ℝ)
  let B : Matrix ι ι ℝ := Matrix.diagonal b; have hB : B.IsSymm := Matrix.isSymm_diagonal b
  have hG : mvnGeodesicG x B = Matrix.diagonal g_diag :=
    mvnGeodesicG_diagonal x_k k b g_diag hg_nonneg hk hother
  have hW : (mvnGeodesicG x B).covariancePseudoInverse = Matrix.diagonal (fun j ↦ (g_diag j)⁻¹) :=
    by rw [hG, covariancePseudoInverse_diagonal_nonneg hg_nonneg]
  have hCosh : mvnMatrixCosh ((1 : ℝ) • mvnGeodesicG x B) =
      Matrix.diagonal (fun j ↦ Real.cosh (g_diag j)) := by
    rw [one_smul, hG, mvnMatrixCosh_def, Matrix.diagonal_neg, Matrix.exp_diagonal,
      Matrix.exp_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Real.cosh_eq, ← Real.exp_eq_exp_ℝ]; ring
    · simp [hij]
  have hSinh : mvnMatrixSinh ((1 : ℝ) • mvnGeodesicG x B) =
      Matrix.diagonal (fun j ↦ Real.sinh (g_diag j)) := by
    rw [one_smul, hG, mvnMatrixSinh_def, Matrix.diagonal_neg, Matrix.exp_diagonal,
      Matrix.exp_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Real.sinh_eq, ← Real.exp_eq_exp_ℝ]; ring
    · simp [hij]
  have hCsub : mvnMatrixCosh ((1 : ℝ) • mvnGeodesicG x B) - 1 =
      Matrix.diagonal (fun j ↦ Real.cosh (g_diag j) - 1) := by
    rw [hCosh, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  have hW2 : (mvnGeodesicG x B).covariancePseudoInverse ^ 2 =
      Matrix.diagonal (fun j ↦ (g_diag j)⁻¹ ^ 2) := by
    rw [hW, sq, Matrix.diagonal_mul_diagonal]; simp_rw [← sq]
  refine Prod.ext ?_ ?_
  · rw [mvnOriginCanonicalGeodesic_fst_eq_hyperbolic hB 1 x, hCsub, hW2, hSinh, hW]
    change ((-Matrix.diagonal b) * Matrix.diagonal (fun j ↦ Real.cosh (g_diag j) - 1) *
        Matrix.diagonal (fun j ↦ (g_diag j)⁻¹ ^ 2) +
        Matrix.diagonal (fun j ↦ Real.sinh (g_diag j)) *
        Matrix.diagonal (fun j ↦ (g_diag j)⁻¹)).toEuclideanLin x = _
    rw [Matrix.diagonal_neg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    ext i
    simp only [x, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.smul_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
    by_cases hik : i = k <;> simp [hik]
  · rw [mvnOriginCanonicalGeodesic_snd_eq_hyperbolic hB 1 x, hCsub, hW2, hSinh, hW]
    change 1 + (1 / 2 : ℝ) • Matrix.diagonal (fun j ↦ Real.cosh (g_diag j) - 1) +
        (1 / 2 : ℝ) • (Matrix.diagonal b * Matrix.diagonal (fun j ↦ Real.cosh (g_diag j) - 1) *
          Matrix.diagonal (fun j ↦ (g_diag j)⁻¹ ^ 2) * Matrix.diagonal b) -
        (1 / 2 : ℝ) • (Matrix.diagonal (fun j ↦ Real.sinh (g_diag j)) *
          Matrix.diagonal (fun j ↦ (g_diag j)⁻¹) * Matrix.diagonal b) -
        (1 / 2 : ℝ) • (Matrix.diagonal b * Matrix.diagonal (fun j ↦ Real.sinh (g_diag j)) *
          Matrix.diagonal (fun j ↦ (g_diag j)⁻¹)) = _
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul]; ring
    · simp [hij]

private lemma real_cosh_sinh_abs_inv_eq_id {b d : ℝ} (hd : 0 < d) (hb : b = Real.log d) :
    1 + (1 / 2 : ℝ) * (Real.cosh |b| - 1) +
      (1 / 2 : ℝ) * (b ^ 2 * (Real.cosh |b| - 1) * |b|⁻¹ ^ 2) -
      Real.sinh |b| * |b|⁻¹ * b = d⁻¹ := by
  by_cases hbi : b = 0
  · have hd1 : d = 1 := by
      have := congrArg Real.exp hbi; rwa [hb, Real.exp_log hd, Real.exp_zero] at this
    simp [hbi, hd1]
  · have hsq : b ^ 2 * |b|⁻¹ ^ 2 = 1 := by
      rw [← sq_abs b, ← mul_pow, mul_inv_cancel₀ (abs_ne_zero.mpr hbi), one_pow]
    have hlin : (1 / 2 : ℝ) * (Real.cosh |b| - 1) +
        (1 / 2 : ℝ) * (b ^ 2 * (Real.cosh |b| - 1) * |b|⁻¹ ^ 2) = Real.cosh |b| - 1 := by
      rw [show b ^ 2 * (Real.cosh |b| - 1) * |b|⁻¹ ^ 2 =
        (Real.cosh |b| - 1) * (b ^ 2 * |b|⁻¹ ^ 2) by ring, hsq, mul_one]; ring
    have hsinh_term : Real.sinh |b| * |b|⁻¹ * b = Real.sinh b := by
      rcases lt_or_gt_of_ne hbi with hneg | hpos
      · rw [abs_of_neg hneg, Real.sinh_neg]; field_simp [hneg.ne]
      · rw [abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    rw [add_assoc, hlin, add_sub_cancel, hsinh_term, Real.cosh_abs,
      Real.cosh_sub_sinh, hb, Real.exp_neg, Real.exp_log hd]

/-- Axis-aligned exactness of `mvnEigenBasisApproxVelocity`: when `S_t = Matrix.diagonal d` with
`0 < d j`, `v = EuclideanSpace.basisFun ι ℝ`, `lam j = (d j)⁻¹`, and `S_t⁻¹ μ_t = δ_t • e_k`,
firing `mvnOriginGeodesic` at `t = 1` with `mvnEigenBasisApproxVelocity v lam μ_t S_t` reaches
`(μ_t, Matrix.diagonal d)` exactly. -/
theorem mvnOriginGeodesic_mvnEigenBasisApproxVelocity_diagonal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ι → ℝ} (hd : ∀ j, 0 < d j)
    (μ_t : EuclideanSpace ℝ ι) (k : ι) (δ_t : ℝ)
    (halign : (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t = δ_t • EuclideanSpace.single k 1) :
    let v := EuclideanSpace.basisFun ι ℝ
    let lam : ι → ℝ := fun j ↦ (d j)⁻¹
    let vel := mvnEigenBasisApproxVelocity v lam μ_t (Matrix.diagonal d)
    mvnOriginGeodesic 1 vel.1 vel.2 = (μ_t, Matrix.diagonal d) := by
  let v := EuclideanSpace.basisFun ι ℝ; let lam : ι → ℝ := fun j ↦ (d j)⁻¹
  have hS_unit : IsUnit (Matrix.diagonal d) := (Matrix.PosDef.diagonal hd).isUnit
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ inv_pos.mpr (hd j)
  have hinner_d : ∀ j : ι, ⟪v j, (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t⟫ =
      if j = k then δ_t else 0 := fun j ↦ by
    rw [halign, real_inner_smul_right, ← EuclideanSpace.basisFun_apply (ι := ι) (𝕜 := ℝ) k]
    by_cases hjk : j = k
    · subst hjk; rw [real_inner_self_eq_norm_sq, v.orthonormal.1 j, one_pow, mul_one]; simp
    · rw [v.orthonormal.2 hjk, mul_zero]; simp [hjk]
  by_cases hδ : δ_t = 0
  · have hμ0 : μ_t = 0 := by
      have h1 : (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t = 0 := by rw [halign, hδ, zero_smul]
      have h2 := congrArg (Matrix.diagonal d).toEuclideanLin h1
      have hmul : Matrix.diagonal d * (Matrix.diagonal d)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
      simpa [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul]
        using h2
    have hvel : mvnEigenBasisApproxVelocity v lam μ_t (Matrix.diagonal d) =
        (0, Matrix.diagonal (fun j ↦ Real.log (d j))) := by
      refine Prod.ext ?_ ?_
      · rw [mvnEigenBasisApproxVelocity_fst]
        exact Finset.sum_eq_zero fun j _ ↦ by dsimp only; rw [hinner_d j, hδ, ite_self]; simp
      · rw [mvnEigenBasisApproxVelocity_snd,
          ← outer_basisFun_diagonal (fun j ↦ Real.log (d j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only; rw [hinner_d j, hδ, ite_self, eigenCoeffB_zero_mean (hlam_pos j)]
        simp [v, lam, Real.log_inv]
    dsimp only; rw [hvel, hμ0, mvnOriginGeodesic_zero_mean_eq_exp, one_smul, Matrix.exp_diagonal]
    congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp [← Real.exp_eq_exp_ℝ, Real.exp_log (hd i)]
    · simp [hij]
  · set Δ := lam k; have hΔ : 0 < Δ := hlam_pos k
    set α := δ_t ^ 2 - 2 * Δ ^ 2 + 2 * Δ; set γ := Real.sqrt (α ^ 2 + 8 * δ_t ^ 2 * Δ ^ 2)
    set g := Real.arcosh (1 + γ ^ 2 / (8 * Δ ^ 3))
    have hrad_pos : 0 < α ^ 2 + 8 * δ_t ^ 2 * Δ ^ 2 := by positivity
    have hγ_ne : γ ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    have hγ_sq : γ ^ 2 = α ^ 2 + 8 * δ_t ^ 2 * Δ ^ 2 := Real.sq_sqrt hrad_pos.le
    have harg_gt : 1 < 1 + γ ^ 2 / (8 * Δ ^ 3) := lt_add_of_pos_right 1 (by positivity)
    have hg_pos : 0 < g := Real.arcosh_pos harg_gt; have hg_ne : g ≠ 0 := hg_pos.ne'
    let x_k : ℝ := 2 * g * δ_t * Δ / γ
    let b : ι → ℝ := fun j ↦ if j = k then (α / γ) * g else Real.log (d j)
    have hvel_fst : (mvnEigenBasisApproxVelocity v lam μ_t (Matrix.diagonal d)).1 =
        x_k • EuclideanSpace.single k 1 := by
      have hk_in : ⟪v k, (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t⟫ = δ_t := by simp [hinner_d k]
      rw [mvnEigenBasisApproxVelocity_fst]; dsimp only; rw [Finset.sum_eq_single k]
      · rw [hk_in]; simp only [v, EuclideanSpace.basisFun_apply]; rfl
      · intro j _ hjk
        have hj : ⟪v j, (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t⟫ = 0 := by simp [hinner_d j, hjk]
        simp [hj]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hvel_snd : (mvnEigenBasisApproxVelocity v lam μ_t (Matrix.diagonal d)).2 =
        Matrix.diagonal b := by
      rw [mvnEigenBasisApproxVelocity_snd, ← outer_basisFun_diagonal b]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only; by_cases hjk : j = k
      · subst hjk; simp only [hinner_d j, ite_true, b]; rfl
      · have hj : ⟪v j, (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t⟫ = 0 := by simp [hinner_d j, hjk]
        rw [hj, eigenCoeffB_zero_mean (hlam_pos j)]; simp [v, lam, b, hjk, Real.log_inv]
    let g_diag : ι → ℝ := fun j ↦ if j = k then g else |b j|
    have hg_nonneg : ∀ j, 0 ≤ g_diag j := fun j ↦ by
      dsimp only [g_diag]; split_ifs; exacts [hg_pos.le, abs_nonneg _]
    have hk_eq : b k ^ 2 + 2 * x_k ^ 2 = g_diag k ^ 2 := by
      simp only [b, g_diag, ite_true, x_k]; field_simp [hγ_ne]; rw [hγ_sq]; ring
    have hother_eq : ∀ j, j ≠ k → b j ^ 2 = g_diag j ^ 2 := fun j hjk ↦ by
      simp only [g_diag, hjk, ite_false, sq_abs]
    have hcan := mvnOriginCanonicalGeodesic_one_diagonal x_k k b g_diag hg_nonneg hk_eq hother_eq
    have hcosh : Real.cosh g = 1 + γ ^ 2 / (8 * Δ ^ 3) := Real.cosh_arcosh harg_gt.le
    have hsinh : Real.sinh g = γ * (δ_t ^ 2 + 2 * Δ ^ 2 + 2 * Δ) / (8 * Δ ^ 3) := by
      rw [Real.sinh_arcosh harg_gt.le]
      have hrad_eq : (1 + γ ^ 2 / (8 * Δ ^ 3)) ^ 2 - 1 =
          (γ * (δ_t ^ 2 + 2 * Δ ^ 2 + 2 * Δ) / (8 * Δ ^ 3)) ^ 2 := by
        field_simp [hΔ.ne']; rw [hγ_sq]; dsimp only [α]; ring
      rw [hrad_eq, Real.sqrt_sq (by positivity)]
    have hcan_fst : ((-b k * (Real.cosh (g_diag k) - 1) * (g_diag k)⁻¹ ^ 2 +
        Real.sinh (g_diag k) * (g_diag k)⁻¹) * x_k) • EuclideanSpace.single k (1 : ℝ) =
        (Matrix.diagonal d)⁻¹.toEuclideanLin μ_t := by
      rw [halign]; congr 1; simp only [b, g_diag, ite_true, hcosh, hsinh, x_k]
      field_simp [hg_ne, hγ_ne, hΔ.ne']; dsimp only [α]; ring
    have hcan_snd : (Matrix.diagonal fun j ↦
        1 + (1 / 2 : ℝ) * (Real.cosh (g_diag j) - 1) +
          (1 / 2 : ℝ) * (b j ^ 2 * (Real.cosh (g_diag j) - 1) * (g_diag j)⁻¹ ^ 2) -
          Real.sinh (g_diag j) * (g_diag j)⁻¹ * b j) = (Matrix.diagonal d)⁻¹ := by
      rw [inv_diagonal_of_pos hd]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; by_cases hik : i = k
        · subst hik; simp only [b, g_diag, ite_true, hcosh, hsinh]
          change 1 + (1 / 2 : ℝ) * (1 + γ ^ 2 / (8 * Δ ^ 3) - 1) +
            (1 / 2 : ℝ) * ((α / γ * g) ^ 2 * (1 + γ ^ 2 / (8 * Δ ^ 3) - 1) * g⁻¹ ^ 2) -
            γ * (δ_t ^ 2 + 2 * Δ ^ 2 + 2 * Δ) / (8 * Δ ^ 3) * g⁻¹ * (α / γ * g) = Δ
          field_simp [hg_ne, hγ_ne, hΔ.ne']; rw [hγ_sq]; dsimp only [α]; ring
        · simp only [g_diag, hik, ite_false]
          exact real_cosh_sinh_abs_inv_eq_id (hd i) (by simp [b, hik])
      · simp [hij]
    have hcan_eq : mvnOriginCanonicalGeodesic 1
        (mvnEigenBasisApproxVelocity v lam μ_t (Matrix.diagonal d)).1
        (mvnEigenBasisApproxVelocity v lam μ_t (Matrix.diagonal d)).2 =
        mvnCanonicalCoord (μ_t, Matrix.diagonal d) := by
      rw [hvel_fst, hvel_snd, hcan, hcan_fst, hcan_snd, mvnCanonicalCoord_def]
    dsimp only
    rw [mvnOriginGeodesic_def, hcan_eq, mvnFromCanonicalCoord_mvnCanonicalCoord hS_unit]

/-- The printed component-wise formula `\eqref{MVNgeodesics_approx}` where `γ_j` omits the square
on `v_jᵀ δ_t`. -/
def mvnPaperEigenBasisApproxVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
  let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
  let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j * lam j ^ 2)
  let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
  (∑ j, (Real.sign (d j) * g j * Real.sqrt ((1 / 2 : ℝ) * (1 - (α j / γ j) ^ 2))) • v j,
    ∑ j, ((α j / γ j) * g j) • mvnOuter (v j) (v j))

/-- Defining formula for `mvnPaperEigenBasisApproxVelocity`. -/
theorem mvnPaperEigenBasisApproxVelocity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    mvnPaperEigenBasisApproxVelocity v lam μ_t S_t =
      (let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
       let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
       let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j * lam j ^ 2)
       let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
       (∑ j, (Real.sign (d j) * g j * Real.sqrt ((1 / 2 : ℝ) * (1 - (α j / γ j) ^ 2))) • v j,
         ∑ j, ((α j / γ j) * g j) • mvnOuter (v j) (v j))) := by rfl

@[simp, grind =]
theorem mvnPaperEigenBasisApproxVelocity_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnPaperEigenBasisApproxVelocity v lam μ_t S_t).1 =
      let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
      let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
      let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j * lam j ^ 2)
      let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
      ∑ j, (Real.sign (d j) * g j * Real.sqrt ((1 / 2 : ℝ) * (1 - (α j / γ j) ^ 2))) • v j :=
  by rfl

@[simp, grind =]
theorem mvnPaperEigenBasisApproxVelocity_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam : ι → ℝ)
    (μ_t : EuclideanSpace ℝ ι) (S_t : Matrix ι ι ℝ) :
    (mvnPaperEigenBasisApproxVelocity v lam μ_t S_t).2 =
      let d : ι → ℝ := fun j ↦ ⟪v j, S_t⁻¹.toEuclideanLin μ_t⟫
      let α : ι → ℝ := fun j ↦ d j ^ 2 - 2 * lam j ^ 2 + 2 * lam j
      let γ : ι → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + 8 * d j * lam j ^ 2)
      let g : ι → ℝ := fun j ↦ Real.arcosh (1 + γ j ^ 2 / (8 * lam j ^ 3))
      ∑ j, ((α j / γ j) * g j) • mvnOuter (v j) (v j) := by rfl

/-- Counterexample refuting exactness of the printed formula `mvnPaperEigenBasisApproxVelocity`:
on `Fin 2` with `S_t = 1`, standard orthonormal basis `v = EuclideanSpace.basisFun (Fin 2) ℝ`,
eigenvalues `lam = 1`, and `μ_t = (2, 0)` (where every square-root and `arcosh` argument is
strictly in domain), the printed velocity misses `(μ_t, 1)` (`Δ_{00}(1) = 4 - 2√3 ≠ 1`), whereas
the repaired `mvnEigenBasisApproxVelocity` hits `(μ_t, 1)` exactly. -/
theorem exists_counterexample_paperEigenApprox :
    ∃ (μ_t : EuclideanSpace ℝ (Fin 2)),
      let v := EuclideanSpace.basisFun (Fin 2) ℝ
      let lam : Fin 2 → ℝ := fun _ ↦ 1
      let vel_paper := mvnPaperEigenBasisApproxVelocity v lam μ_t (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let vel := mvnEigenBasisApproxVelocity v lam μ_t (1 : Matrix (Fin 2) (Fin 2) ℝ)
      mvnOriginGeodesic 1 vel_paper.1 vel_paper.2 ≠ (μ_t, (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        mvnOriginGeodesic 1 vel.1 vel.2 = (μ_t, (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let μ_t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  let v := EuclideanSpace.basisFun (Fin 2) ℝ; let lam : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨μ_t, ?_, ?_⟩
  · have hinner0 : ⟪v 0, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin μ_t⟫ = 2 := by
      simp [v, μ_t, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    have hinner1 : ⟪v 1, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin μ_t⟫ = 0 := by
      simp [v, μ_t, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    set γ₀ : ℝ := Real.sqrt (((2 : ℝ) ^ 2 - 2 * 1 ^ 2 + 2 * 1) ^ 2 + 8 * 2 * 1 ^ 2)
    set g₀ : ℝ := Real.arcosh (1 + γ₀ ^ 2 / (8 * 1 ^ 3))
    have hγ₀_val : γ₀ = Real.sqrt 32 := by dsimp only [γ₀]; congr 1; norm_num
    have hγ₀_ne : γ₀ ≠ 0 := by rw [hγ₀_val]; positivity
    have hγ₀_sq : γ₀ ^ 2 = 32 := by rw [hγ₀_val, Real.sq_sqrt (by norm_num)]
    have hg₀_val : g₀ = Real.arcosh 5 := by dsimp only [g₀]; rw [hγ₀_sq]; norm_num
    have hg₀_ne : g₀ ≠ 0 := (by rw [hg₀_val]; exact Real.arcosh_pos (by norm_num) : 0 < g₀).ne'
    let x₀ : ℝ := g₀ * Real.sqrt ((1 / 2 : ℝ) * (1 - (4 / γ₀) ^ 2))
    let b : Fin 2 → ℝ := ![((4 / γ₀) * g₀), 0]
    have hfst : (mvnPaperEigenBasisApproxVelocity v lam μ_t 1).1 =
        x₀ • EuclideanSpace.single (0 : Fin 2) 1 := by
      rw [mvnPaperEigenBasisApproxVelocity_fst]; dsimp only
      rw [Fin.sum_univ_two, hinner0, hinner1]
      have hsign : Real.sign (2 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
      simp only [lam, hsign, one_mul, Real.sign_zero, zero_mul, zero_smul, add_zero, v,
        EuclideanSpace.basisFun_apply]
      congr 2; dsimp only [x₀, g₀, γ₀]; norm_num
    have hsnd : (mvnPaperEigenBasisApproxVelocity v lam μ_t 1).2 = Matrix.diagonal b := by
      rw [mvnPaperEigenBasisApproxVelocity_snd]; dsimp only
      rw [Fin.sum_univ_two, hinner0, hinner1]; dsimp only [lam]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [v, b, γ₀, g₀, EuclideanSpace.basisFun_apply, mvnOuter_apply]; norm_num
    let g_diag : Fin 2 → ℝ := ![g₀, 0]
    have hg_nonneg : ∀ j : Fin 2, 0 ≤ g_diag j := Fin.forall_fin_two.mpr
      ⟨by dsimp [g_diag]; rw [hg₀_val]; exact (Real.arcosh_pos (by norm_num)).le,
       by simp [g_diag]⟩
    have hk_eq : b 0 ^ 2 + 2 * x₀ ^ 2 = g_diag 0 ^ 2 := by
      simp only [b, g_diag, x₀, Matrix.cons_val_zero]
      have hsub : 0 ≤ (1 / 2 : ℝ) * (1 - (4 / γ₀) ^ 2) := by rw [div_pow, hγ₀_sq]; norm_num
      simp_rw [mul_pow, Real.sq_sqrt hsub]; field_simp [hγ₀_ne]; ring
    have hother_eq : ∀ j : Fin 2, j ≠ 0 → b j ^ 2 = g_diag j ^ 2 := fun j hj ↦ by
      fin_cases j; exacts [(hj rfl).elim, by simp [b, g_diag]]
    have hcan := mvnOriginCanonicalGeodesic_one_diagonal x₀ 0 b g_diag hg_nonneg hk_eq hother_eq
    intro heq
    have hΔ1 : (mvnOriginCanonicalGeodesic 1
        (mvnPaperEigenBasisApproxVelocity v lam μ_t 1).1
        (mvnPaperEigenBasisApproxVelocity v lam μ_t 1).2).2 = 1 := by
      have hB : (mvnPaperEigenBasisApproxVelocity v lam μ_t 1).2.IsSymm :=
        hsnd ▸ Matrix.isSymm_diagonal b
      have hcc := mvnCanonicalCoord_mvnOriginGeodesic hB 1
        (mvnPaperEigenBasisApproxVelocity v lam μ_t 1).1
      rw [heq] at hcc; simpa using congrArg Prod.snd hcc.symm
    rw [hfst, hsnd, hcan] at hΔ1
    have h00 := congrFun (congrFun hΔ1 0) 0
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, b, g_diag,
      Matrix.cons_val_zero] at h00
    have hcosh5 : Real.cosh g₀ = 5 := by rw [hg₀_val, Real.cosh_arcosh (by norm_num)]
    have hsinh5 : Real.sinh g₀ = Real.sqrt 24 := by
      rw [hg₀_val, Real.sinh_arcosh (by norm_num)]; norm_num
    rw [hcosh5, hsinh5] at h00; field_simp [hg₀_ne, hγ₀_ne] at h00; rw [hγ₀_sq] at h00
    have hclear : γ₀ * Real.sqrt 24 = 24 := by linarith
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hclear
    rw [mul_pow, hγ₀_sq, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have halign : (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)))⁻¹.toEuclideanLin μ_t =
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
      rw [← h1, inv_one]; ext i; fin_cases i <;> simp [μ_t]
    simpa only [← h1, inv_one] using
      mvnOriginGeodesic_mvnEigenBasisApproxVelocity_diagonal
        (fun _ : Fin 2 ↦ zero_lt_one) μ_t 0 2 halign

end EigenApproximation

end Papers.arxiv_2306_01278

end
