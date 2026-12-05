module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2312_16585.MomentSystem

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Convection Matrix Symmetrization, Eigenbasis, Spectrum, and Spectral Radius

Formalization of the diagonal symmetrizability, explicit Hermite-root eigenbasis, real and complex
spectrum, and exact spectral radius of the directional convection matrix
`convectionMatrix D M uBar TBar d` (`\eqref{eq:moment1}`, `\eqref{eq:CFL}`, citing
`\cite{ZhichengHu2019}`) from Sections 3.1–3.2 of Li, Lu, and Wang (`arXiv:2312.16585v1`), proved
under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Diagonal symmetrization: `hermiteFactorialSqrt`, `hermiteFactorialSqrt_pos`,
  `hermiteFactorialSqrt_add_single`, `hermiteFactorialSqrtDiag`, `hermiteFactorialInvSqrtDiag`,
  `symmetrizedConvectionMatrix`, `hermiteFactorialSqrtDiag_mul_inv`,
  `hermiteFactorialInv_mul_sqrtDiag`, `isSymm_conj_convectionMatrix`,
  `isHermitian_conj_convectionMatrix`, `isHermitian_map_complex_conj_convectionMatrix`.
* 1D Jacobi block & Hermite eigenvectors: `hermiteJacobiMatrix`, `isSymm_hermiteJacobiMatrix`,
  `hermiteJacobiEigenvector`, `hermiteJacobiMatrix_mulVec_eigenvector`,
  `hermiteJacobiEigenvector_dotProduct_eq_zero`, `hermiteJacobiEigenvector_dotProduct_self_pos`,
  `linearIndependent_hermiteJacobiEigenvector`.
* Fiber decomposition & full eigenbasis: `MultiIndexFiber`, `multiIndexFiberFinset`, `fiberSize`,
  `zeroFiber`, `ConvectionEigenIndex`, `multiIndexBoundEquivFiber`, `convectionEigenvector`,
  `convectionEigenvalue`, `convectionMatrix_mulVec_convectionEigenvector`,
  `linearIndependent_convectionEigenvector`, `convectionEigenbasis`.
* Spectrum & exact CFL spectral radius: `toMatrix_toLin'_convectionMatrix_eq_diagonal`,
  `spectrum_convectionMatrix`, `spectrum_complex_convectionMatrix`,
  `probabilistsHermiteLargestZero_mono_le`, `abs_convectionEigenvalue_le`,
  `exists_zeroFiber_abs_convectionEigenvalue_eq`, `spectralRadius_convectionMatrix_eq`,
  `spectralRadius_complex_convectionMatrix_eq`, `spectralRadius_convectionMatrix_ne_top`,
  `toReal_spectralRadius_convectionMatrix`, `toReal_complex_spectralRadius_convectionMatrix`.

## Source correspondence

* `article_model.tex`: Section 3.1 (`\label{sec:Hermite}`, `\eqref{eq:moment1}`), Section 3.2
  (`\label{sec:discretize}`, `\eqref{eq:CFL}`, citing `\cite{ZhichengHu2019}`).

## Formalization Notes

None.
-/

public section

open Finset Polynomial
open scoped Matrix Nat

namespace Papers.arxiv_2312_16585

/-! ### Section 1: Diagonal Symmetrization of the Directional Convection Matrix -/

section DiagonalSymmetrization

private lemma prod_factorial_pos {D : ℕ} (α : Fin D → ℕ) :
    0 < ∏ k : Fin D, ((α k)! : ℝ) :=
  Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α k))

private lemma prod_factorial_add_single {D : ℕ} (α : Fin D → ℕ) (d : Fin D) :
    (∏ k : Fin D, (((α + (Pi.single d 1 : Fin D → ℕ)) k)! : ℝ)) =
      ((α d : ℝ) + 1) * ∏ k : Fin D, ((α k)! : ℝ) := by
  let e1 : Fin D → ℕ := Pi.single d 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (((α + e1) k)! : ℝ)) (Finset.mem_univ d),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ((α k)! : ℝ)) (Finset.mem_univ d)]
  have hrest : (∏ k ∈ Finset.univ.erase d, (((α + e1) k)! : ℝ)) =
      ∏ k ∈ Finset.univ.erase d, ((α k)! : ℝ) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp [e1, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Pi.add_apply, show e1 d = 1 from Pi.single_eq_same d 1, Nat.factorial_succ]
  push_cast
  ring

/-- Square-root factorial scaling factor $\sqrt{\alpha!} = \sqrt{\prod_{k=1}^D \alpha_k!}$. -/
noncomputable def hermiteFactorialSqrt {D : ℕ} (α : Fin D → ℕ) : ℝ :=
  Real.sqrt (∏ k : Fin D, ((α k)! : ℝ))

/-- Definitional characterization of `hermiteFactorialSqrt`. -/
theorem hermiteFactorialSqrt_def {D : ℕ} (α : Fin D → ℕ) :
    hermiteFactorialSqrt α = Real.sqrt (∏ k : Fin D, ((α k)! : ℝ)) := by rfl

/-- Positivity of `hermiteFactorialSqrt α` for every multi-index `α`. -/
theorem hermiteFactorialSqrt_pos {D : ℕ} (α : Fin D → ℕ) : 0 < hermiteFactorialSqrt α := by
  rw [hermiteFactorialSqrt_def]
  exact Real.sqrt_pos.mpr (prod_factorial_pos α)

/-- Single-coordinate shift recurrence for `hermiteFactorialSqrt`:
$\sqrt{(\alpha + e_d)!} = \sqrt{\alpha_d + 1}\sqrt{\alpha!}$. -/
theorem hermiteFactorialSqrt_add_single {D : ℕ} (α : Fin D → ℕ) (d : Fin D) :
    hermiteFactorialSqrt (α + Pi.single d 1) =
      Real.sqrt ((α d : ℝ) + 1) * hermiteFactorialSqrt α := by
  rw [hermiteFactorialSqrt_def, hermiteFactorialSqrt_def, prod_factorial_add_single]
  exact Real.sqrt_mul (by positivity) _

/-- Diagonal scaling matrix `diag(√(α!))` on `MultiIndexBound D M`. -/
noncomputable def hermiteFactorialSqrtDiag (D M : ℕ) :
    Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ :=
  Matrix.diagonal fun α ↦ hermiteFactorialSqrt α.1

/-- Definitional unfolding of `hermiteFactorialSqrtDiag`. -/
theorem hermiteFactorialSqrtDiag_def (D M : ℕ) :
    hermiteFactorialSqrtDiag D M = Matrix.diagonal fun α ↦ hermiteFactorialSqrt α.1 := by rfl

/-- Entry evaluation of `hermiteFactorialSqrtDiag`. -/
@[simp, grind =]
lemma hermiteFactorialSqrtDiag_apply (D M : ℕ) (α β : MultiIndexBound D M) :
    hermiteFactorialSqrtDiag D M α β = if α = β then hermiteFactorialSqrt α.1 else 0 := by
  rw [hermiteFactorialSqrtDiag_def, Matrix.diagonal_apply]

/-- Inverse diagonal scaling matrix `diag((√(α!))⁻¹)` on `MultiIndexBound D M`. -/
noncomputable def hermiteFactorialInvSqrtDiag (D M : ℕ) :
    Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ :=
  Matrix.diagonal fun α ↦ (hermiteFactorialSqrt α.1)⁻¹

/-- Definitional unfolding of `hermiteFactorialInvSqrtDiag`. -/
theorem hermiteFactorialInvSqrtDiag_def (D M : ℕ) :
    hermiteFactorialInvSqrtDiag D M =
      Matrix.diagonal fun α ↦ (hermiteFactorialSqrt α.1)⁻¹ := by rfl

/-- Entry evaluation of `hermiteFactorialInvSqrtDiag`. -/
@[simp, grind =]
lemma hermiteFactorialInvSqrtDiag_apply (D M : ℕ) (α β : MultiIndexBound D M) :
    hermiteFactorialInvSqrtDiag D M α β =
      if α = β then (hermiteFactorialSqrt α.1)⁻¹ else 0 := by
  rw [hermiteFactorialInvSqrtDiag_def, Matrix.diagonal_apply]

/-- `hermiteFactorialSqrtDiag` and `hermiteFactorialInvSqrtDiag` are right inverses. -/
theorem hermiteFactorialSqrtDiag_mul_inv (D M : ℕ) :
    hermiteFactorialSqrtDiag D M * hermiteFactorialInvSqrtDiag D M = 1 := by
  rw [hermiteFactorialSqrtDiag_def, hermiteFactorialInvSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  ext α β
  by_cases h : α = β
  · subst h
    simp [(hermiteFactorialSqrt_pos α.1).ne']
  · simp [h]

/-- `hermiteFactorialInvSqrtDiag` and `hermiteFactorialSqrtDiag` are left inverses. -/
theorem hermiteFactorialInv_mul_sqrtDiag (D M : ℕ) :
    hermiteFactorialInvSqrtDiag D M * hermiteFactorialSqrtDiag D M = 1 := by
  rw [hermiteFactorialSqrtDiag_def, hermiteFactorialInvSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  ext α β
  by_cases h : α = β
  · subst h
    simp [(hermiteFactorialSqrt_pos α.1).ne']
  · simp [h]

/-- Diagonally symmetrized directional convection matrix
$D_{\sqrt{\alpha!}} \mathbf{A}_d D_{\sqrt{\alpha!}}^{-1}$. -/
noncomputable def symmetrizedConvectionMatrix (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) : Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ :=
  hermiteFactorialSqrtDiag D M * convectionMatrix D M uBar TBar d *
    hermiteFactorialInvSqrtDiag D M

/-- Definitional unfolding of `symmetrizedConvectionMatrix`. -/
theorem symmetrizedConvectionMatrix_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    symmetrizedConvectionMatrix D M uBar TBar d =
      hermiteFactorialSqrtDiag D M * convectionMatrix D M uBar TBar d *
        hermiteFactorialInvSqrtDiag D M := by rfl

private lemma eq_add_single_iff_pos_and_eq_sub_single {D : ℕ} (α β : Fin D → ℕ) (d : Fin D) :
    α = β + (Pi.single d 1 : Fin D → ℕ) ↔
      0 < α d ∧ β = α - (Pi.single d 1 : Fin D → ℕ) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h, Pi.add_apply, Pi.single_eq_same]; omega
    · ext k
      rw [h, Pi.sub_apply, Pi.add_apply]
      omega
  · rintro ⟨hd, h⟩
    ext k
    rw [h, Pi.add_apply, Pi.sub_apply]
    by_cases hk : k = d
    · subst hk; rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hk]; omega

/-- Explicit symmetric entry formula for `symmetrizedConvectionMatrix`. -/
theorem symmetrizedConvectionMatrix_apply (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) (α β : MultiIndexBound D M) :
    symmetrizedConvectionMatrix D M uBar TBar d α β =
      (if β.1 = α.1 + Pi.single d 1 then Real.sqrt (β.1 d : ℝ) * Real.sqrt TBar else 0) +
        (if β.1 = α.1 then uBar d else 0) +
        (if α.1 = β.1 + Pi.single d 1 then Real.sqrt (α.1 d : ℝ) * Real.sqrt TBar else 0) := by
  rw [symmetrizedConvectionMatrix_def, hermiteFactorialSqrtDiag_def,
    hermiteFactorialInvSqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    convectionMatrix_apply]
  have h1 : hermiteFactorialSqrt α.1 *
        (if β.1 = α.1 + (Pi.single d 1 : Fin D → ℕ) then
          ((α.1 d : ℝ) + 1) * Real.sqrt TBar else 0) * (hermiteFactorialSqrt β.1)⁻¹ =
      if β.1 = α.1 + (Pi.single d 1 : Fin D → ℕ) then
        Real.sqrt (β.1 d : ℝ) * Real.sqrt TBar else 0 := by
    split_ifs with h
    · have hβd : (β.1 d : ℝ) = (α.1 d : ℝ) + 1 := by
        rw [h, Pi.add_apply, Pi.single_eq_same]; push_cast; ring
      have hfac : hermiteFactorialSqrt β.1 =
          Real.sqrt ((α.1 d : ℝ) + 1) * hermiteFactorialSqrt α.1 := by
        rw [h]; exact hermiteFactorialSqrt_add_single α.1 d
      have hspos : 0 < hermiteFactorialSqrt α.1 := hermiteFactorialSqrt_pos α.1
      have hsq_pos : 0 < Real.sqrt ((α.1 d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsq_eq : (α.1 d : ℝ) + 1 =
          Real.sqrt ((α.1 d : ℝ) + 1) * Real.sqrt ((α.1 d : ℝ) + 1) :=
        (Real.mul_self_sqrt (by positivity)).symm
      have hmul_inv : ((α.1 d : ℝ) + 1) * (Real.sqrt ((α.1 d : ℝ) + 1))⁻¹ =
          Real.sqrt ((α.1 d : ℝ) + 1) := by
        symm
        calc Real.sqrt ((α.1 d : ℝ) + 1)
            = Real.sqrt ((α.1 d : ℝ) + 1) *
                (Real.sqrt ((α.1 d : ℝ) + 1) * (Real.sqrt ((α.1 d : ℝ) + 1))⁻¹) := by
                rw [mul_inv_cancel₀ hsq_pos.ne', mul_one]
          _ = (Real.sqrt ((α.1 d : ℝ) + 1) * Real.sqrt ((α.1 d : ℝ) + 1)) *
                (Real.sqrt ((α.1 d : ℝ) + 1))⁻¹ := by ring
          _ = ((α.1 d : ℝ) + 1) * (Real.sqrt ((α.1 d : ℝ) + 1))⁻¹ := by
                rw [Real.mul_self_sqrt (by positivity)]
      rw [hβd, hfac, mul_inv_rev]
      calc hermiteFactorialSqrt α.1 * (((α.1 d : ℝ) + 1) * Real.sqrt TBar) *
            ((hermiteFactorialSqrt α.1)⁻¹ * (Real.sqrt ((α.1 d : ℝ) + 1))⁻¹)
          = (hermiteFactorialSqrt α.1 * (hermiteFactorialSqrt α.1)⁻¹) *
            (((α.1 d : ℝ) + 1) * (Real.sqrt ((α.1 d : ℝ) + 1))⁻¹) * Real.sqrt TBar := by ring
        _ = Real.sqrt ((α.1 d : ℝ) + 1) * Real.sqrt TBar := by
            rw [mul_inv_cancel₀ hspos.ne', one_mul, hmul_inv]
    · simp
  have h2 : hermiteFactorialSqrt α.1 * (if β.1 = α.1 then uBar d else 0) *
        (hermiteFactorialSqrt β.1)⁻¹ =
      if β.1 = α.1 then uBar d else 0 := by
    split_ifs with h
    · rw [h]
      have hspos : 0 < hermiteFactorialSqrt α.1 := hermiteFactorialSqrt_pos α.1
      rw [mul_comm _ (uBar d), mul_assoc, mul_inv_cancel₀ hspos.ne', mul_one]
    · simp
  have h3 : hermiteFactorialSqrt α.1 *
        (if 0 < α.1 d ∧ β.1 = α.1 - (Pi.single d 1 : Fin D → ℕ) then
          Real.sqrt TBar else 0) * (hermiteFactorialSqrt β.1)⁻¹ =
      if α.1 = β.1 + (Pi.single d 1 : Fin D → ℕ) then
        Real.sqrt (α.1 d : ℝ) * Real.sqrt TBar else 0 := by
    by_cases h : α.1 = β.1 + (Pi.single d 1 : Fin D → ℕ)
    · have h' : 0 < α.1 d ∧ β.1 = α.1 - (Pi.single d 1 : Fin D → ℕ) :=
        (eq_add_single_iff_pos_and_eq_sub_single α.1 β.1 d).mp h
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h' hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      have hαd : (α.1 d : ℝ) = (β.1 d : ℝ) + 1 := by
        rw [h, Pi.add_apply, Pi.single_eq_same]; push_cast; ring
      have hfac : hermiteFactorialSqrt α.1 =
          Real.sqrt ((β.1 d : ℝ) + 1) * hermiteFactorialSqrt β.1 := by
        rw [h]; exact hermiteFactorialSqrt_add_single β.1 d
      have hspos : 0 < hermiteFactorialSqrt β.1 := hermiteFactorialSqrt_pos β.1
      rw [hαd, hfac]
      calc Real.sqrt ((β.1 d : ℝ) + 1) * hermiteFactorialSqrt β.1 * Real.sqrt TBar *
            (hermiteFactorialSqrt β.1)⁻¹
          = (hermiteFactorialSqrt β.1 * (hermiteFactorialSqrt β.1)⁻¹) *
            (Real.sqrt ((β.1 d : ℝ) + 1) * Real.sqrt TBar) := by ring
        _ = Real.sqrt ((β.1 d : ℝ) + 1) * Real.sqrt TBar := by
            rw [mul_inv_cancel₀ hspos.ne', one_mul]
    · have h' : ¬ (0 < α.1 d ∧ β.1 = α.1 - (Pi.single d 1 : Fin D → ℕ)) := fun hc ↦
        h ((eq_add_single_iff_pos_and_eq_sub_single α.1 β.1 d).mpr hc)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h',
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h]; ring
  have hdist (x y z : ℝ) : hermiteFactorialSqrt α.1 * ((x + y) + z) *
        (hermiteFactorialSqrt β.1)⁻¹ =
      hermiteFactorialSqrt α.1 * x * (hermiteFactorialSqrt β.1)⁻¹ +
        hermiteFactorialSqrt α.1 * y * (hermiteFactorialSqrt β.1)⁻¹ +
        hermiteFactorialSqrt α.1 * z * (hermiteFactorialSqrt β.1)⁻¹ := by ring
  rw [hdist, h1, h2, h3]

/-- `symmetrizedConvectionMatrix` is real symmetric. -/
theorem isSymm_conj_convectionMatrix (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) : (symmetrizedConvectionMatrix D M uBar TBar d).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, symmetrizedConvectionMatrix_apply,
    eq_comm (a := α.1) (b := β.1)]
  ring

/-- `symmetrizedConvectionMatrix` is Hermitian over `ℝ`. -/
theorem isHermitian_conj_convectionMatrix (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) : (symmetrizedConvectionMatrix D M uBar TBar d).IsHermitian :=
  isSymm_conj_convectionMatrix D M uBar TBar d

/-- The complex embedding `(symmetrizedConvectionMatrix D M uBar TBar d).map Complex.ofReal` is
Hermitian over `ℂ`. -/
theorem isHermitian_map_complex_conj_convectionMatrix (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) :
    ((symmetrizedConvectionMatrix D M uBar TBar d).map Complex.ofReal).IsHermitian := by
  ext α β
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  have h := congrFun (congrFun (isSymm_conj_convectionMatrix D M uBar TBar d).eq α) β
  rw [Matrix.transpose_apply] at h
  exact congrArg Complex.ofReal h

end DiagonalSymmetrization

/-! ### Section 2: 1D Hermite Jacobi Block and Explicit Hermite Eigenvectors -/

section HermiteJacobiBlock

/-- Symmetric tridiagonal Jacobi matrix of size `N` associated with the probabilists' Hermite
three-term recurrence: `J_{m, m+1} = J_{m+1, m} = √(m + 1)`. -/
noncomputable def hermiteJacobiMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦
    (if n.1 = m.1 + 1 then Real.sqrt (n.1 : ℝ) else 0) +
      (if m.1 = n.1 + 1 then Real.sqrt (m.1 : ℝ) else 0)

/-- Definitional unfolding of `hermiteJacobiMatrix`. -/
theorem hermiteJacobiMatrix_def (N : ℕ) :
    hermiteJacobiMatrix N = Matrix.of fun m n ↦
      (if n.1 = m.1 + 1 then Real.sqrt (n.1 : ℝ) else 0) +
        (if m.1 = n.1 + 1 then Real.sqrt (m.1 : ℝ) else 0) := by rfl

/-- Entry evaluation of `hermiteJacobiMatrix`. -/
@[simp, grind =]
lemma hermiteJacobiMatrix_apply (N : ℕ) (m n : Fin N) :
    hermiteJacobiMatrix N m n =
      (if n.1 = m.1 + 1 then Real.sqrt (n.1 : ℝ) else 0) +
        (if m.1 = n.1 + 1 then Real.sqrt (m.1 : ℝ) else 0) := by rfl

/-- `hermiteJacobiMatrix N` is real symmetric. -/
theorem isSymm_hermiteJacobiMatrix (N : ℕ) : (hermiteJacobiMatrix N).IsSymm := by
  ext m n
  rw [Matrix.transpose_apply, hermiteJacobiMatrix_apply, hermiteJacobiMatrix_apply, add_comm]

/-- Normalized 1D Hermite eigenvector of `hermiteJacobiMatrix N` attached to the `k`-th
probabilists' Hermite root `Polynomial.probabilistsHermiteZero N k`. -/
noncomputable def hermiteJacobiEigenvector (N : ℕ) (k : Fin N) (m : Fin N) : ℝ :=
  Polynomial.aeval (Polynomial.probabilistsHermiteZero N k) (Polynomial.hermite m.1) /
    Real.sqrt ((m.1)! : ℝ)

/-- Definitional unfolding of `hermiteJacobiEigenvector`. -/
theorem hermiteJacobiEigenvector_def (N : ℕ) (k : Fin N) :
    hermiteJacobiEigenvector N k = fun m ↦
      Polynomial.aeval (Polynomial.probabilistsHermiteZero N k) (Polynomial.hermite m.1) /
        Real.sqrt ((m.1)! : ℝ) := by rfl

/-- Component evaluation of `hermiteJacobiEigenvector`. -/
@[simp, grind =]
lemma hermiteJacobiEigenvector_apply (N : ℕ) (k : Fin N) (m : Fin N) :
    hermiteJacobiEigenvector N k m =
      Polynomial.aeval (Polynomial.probabilistsHermiteZero N k) (Polynomial.hermite m.1) /
        Real.sqrt ((m.1)! : ℝ) := by rfl

/-- `hermiteJacobiEigenvector N k` is an eigenvector of `hermiteJacobiMatrix N` with eigenvalue
`Polynomial.probabilistsHermiteZero N k`. -/
theorem hermiteJacobiMatrix_mulVec_eigenvector (N : ℕ) (k : Fin N) :
    hermiteJacobiMatrix N *ᵥ hermiteJacobiEigenvector N k =
      Polynomial.probabilistsHermiteZero N k • hermiteJacobiEigenvector N k := by
  ext m
  let r : ℝ := Polynomial.probabilistsHermiteZero N k
  let v : Fin N → ℝ := hermiteJacobiEigenvector N k
  change (∑ n : Fin N, hermiteJacobiMatrix N m n * v n) = r * v m
  simp_rw [hermiteJacobiMatrix_apply, add_mul, Finset.sum_add_distrib]
  have hm_fac_pos : (0 : ℝ) < ((m.1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m.1)
  have hsqrt_m_pos : 0 < Real.sqrt ((m.1)! : ℝ) := Real.sqrt_pos.mpr hm_fac_pos
  have hup : (∑ n : Fin N, (if n.1 = m.1 + 1 then Real.sqrt (n.1 : ℝ) else 0) * v n) =
      Polynomial.aeval r (Polynomial.hermite (m.1 + 1)) / Real.sqrt ((m.1)! : ℝ) := by
    by_cases hlt : m.1 + 1 < N
    · let n₀ : Fin N := ⟨m.1 + 1, hlt⟩
      rw [Finset.sum_eq_single n₀
        (fun n _ hne ↦ by
          have hne1 : n.1 ≠ m.1 + 1 := fun h ↦ hne (Fin.ext h)
          simp [hne1])
        (fun hn ↦ absurd (Finset.mem_univ n₀) hn)]
      simp only [n₀, ↓reduceIte, v, hermiteJacobiEigenvector_apply, r]
      have hfac : (((m.1 + 1)! : ℕ) : ℝ) = ((m.1 : ℝ) + 1) * ((m.1)! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hsqrt_succ : Real.sqrt (((m.1 + 1)! : ℕ) : ℝ) =
          Real.sqrt ((m.1 : ℝ) + 1) * Real.sqrt ((m.1)! : ℝ) := by
        rw [hfac, Real.sqrt_mul (by positivity)]
      have hsq_pos : 0 < Real.sqrt ((m.1 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [Nat.cast_add, Nat.cast_one, hsqrt_succ]
      field_simp [hsqrt_m_pos.ne', hsq_pos.ne']
    · have hN : m.1 + 1 = N := by omega
      rw [Finset.sum_eq_zero]
      · simp [r, hN]
      · intro n _
        have hne : n.1 ≠ m.1 + 1 := by omega
        simp [hne]
  have hdown : (∑ n : Fin N, (if m.1 = n.1 + 1 then Real.sqrt (m.1 : ℝ) else 0) * v n) =
      (m.1 : ℝ) * Polynomial.aeval r (Polynomial.hermite (m.1 - 1)) /
        Real.sqrt ((m.1)! : ℝ) := by
    by_cases hpos : 0 < m.1
    · let n₁ : Fin N := ⟨m.1 - 1, by omega⟩
      rw [Finset.sum_eq_single n₁
        (fun n _ hne ↦ by
          have hne1 : m.1 ≠ n.1 + 1 := fun h ↦ hne (Fin.ext (by dsimp [n₁]; omega))
          simp [hne1])
        (fun hn ↦ absurd (Finset.mem_univ n₁) hn)]
      have hm1 : m.1 = n₁.1 + 1 := by simp only [n₁]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]
      dsimp only [v, r]
      rw [hermiteJacobiEigenvector_apply]
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hn₁_eq : n₁.1 = p := by simp [n₁, hp]
      have hfac : ((m.1 ! : ℕ) : ℝ) = (m.1 : ℝ) * ((n₁.1 ! : ℕ) : ℝ) := by
        rw [hp, hn₁_eq, Nat.factorial_succ]; push_cast; ring
      have hsqrt_eq : Real.sqrt ((m.1 ! : ℕ) : ℝ) =
          Real.sqrt (m.1 : ℝ) * Real.sqrt ((n₁.1 ! : ℕ) : ℝ) := by
        rw [hfac, Real.sqrt_mul (Nat.cast_nonneg m.1)]
      have hm_pos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr hpos
      have hsqrt_m_ne : Real.sqrt (m.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hsq_m : (m.1 : ℝ) = Real.sqrt (m.1 : ℝ) * Real.sqrt (m.1 : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg m.1)).symm
      rw [hsqrt_eq]
      change Real.sqrt (m.1 : ℝ) *
          (Polynomial.aeval r (Polynomial.hermite (m.1 - 1)) /
            Real.sqrt ((n₁.1 ! : ℕ) : ℝ)) =
        (m.1 : ℝ) * Polynomial.aeval r (Polynomial.hermite (m.1 - 1)) /
          (Real.sqrt (m.1 : ℝ) * Real.sqrt ((n₁.1 ! : ℕ) : ℝ))
      calc Real.sqrt (m.1 : ℝ) *
            (Polynomial.aeval r (Polynomial.hermite (m.1 - 1)) /
              Real.sqrt ((n₁.1 ! : ℕ) : ℝ))
          = (Real.sqrt (m.1 : ℝ) * (Real.sqrt (m.1 : ℝ))⁻¹) * Real.sqrt (m.1 : ℝ) *
              (Polynomial.aeval r (Polynomial.hermite (m.1 - 1)) /
                Real.sqrt ((n₁.1 ! : ℕ) : ℝ)) := by
              rw [mul_inv_cancel₀ hsqrt_m_ne, one_mul]
        _ = (Real.sqrt (m.1 : ℝ) * Real.sqrt (m.1 : ℝ)) *
              Polynomial.aeval r (Polynomial.hermite (m.1 - 1)) /
              (Real.sqrt (m.1 : ℝ) * Real.sqrt ((n₁.1 ! : ℕ) : ℝ)) := by ring
        _ = (m.1 : ℝ) * Polynomial.aeval r (Polynomial.hermite (m.1 - 1)) /
              (Real.sqrt (m.1 : ℝ) * Real.sqrt ((n₁.1 ! : ℕ) : ℝ)) := by
              rw [← hsq_m]
    · have hm0 : m.1 = 0 := Nat.eq_zero_of_not_pos hpos
      rw [Finset.sum_eq_zero]
      · simp [hm0]
      · intro n _
        have hne : m.1 ≠ n.1 + 1 := by omega
        simp [hne]
  rw [hup, hdown, ← add_div]
  have hrec := aeval_hermite_mul_X m.1 r
  rw [← hrec]
  simp only [v, hermiteJacobiEigenvector_apply, r]
  ring

/-- Distinct eigenvectors `hermiteJacobiEigenvector N j` and `hermiteJacobiEigenvector N k`
(`j ≠ k`) are orthogonal. -/
theorem hermiteJacobiEigenvector_dotProduct_eq_zero (N : ℕ) {j k : Fin N} (hjk : j ≠ k) :
    hermiteJacobiEigenvector N j ⬝ᵥ hermiteJacobiEigenvector N k = 0 := by
  let rj := Polynomial.probabilistsHermiteZero N j
  let rk := Polynomial.probabilistsHermiteZero N k
  let vj := hermiteJacobiEigenvector N j
  let vk := hermiteJacobiEigenvector N k
  have hj_eig : hermiteJacobiMatrix N *ᵥ vj = rj • vj :=
    hermiteJacobiMatrix_mulVec_eigenvector N j
  have hk_eig : hermiteJacobiMatrix N *ᵥ vk = rk • vk :=
    hermiteJacobiMatrix_mulVec_eigenvector N k
  have hsymm : vj ⬝ᵥ hermiteJacobiMatrix N *ᵥ vk = vk ⬝ᵥ hermiteJacobiMatrix N *ᵥ vj :=
    (isSymm_hermiteJacobiMatrix N).dotProduct_mulVec_comm
  rw [hk_eig, hj_eig, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm vk vj] at hsymm
  have hne : rk - rj ≠ 0 :=
    sub_ne_zero.mpr ((Polynomial.strictMono_probabilistsHermiteZero N).injective.ne hjk).symm
  have hmul : (rk - rj) * (vj ⬝ᵥ vk) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Every `hermiteJacobiEigenvector N k` has strictly positive self dot product (`≥ 1`). -/
theorem hermiteJacobiEigenvector_dotProduct_self_pos (N : ℕ) (k : Fin N) :
    0 < hermiteJacobiEigenvector N k ⬝ᵥ hermiteJacobiEigenvector N k := by
  let m0 : Fin N := ⟨0, k.pos⟩
  have hm0_val : hermiteJacobiEigenvector N k m0 = 1 := by
    simp [hermiteJacobiEigenvector_apply, m0]
  have hnonneg : ∀ m : Fin N,
      0 ≤ hermiteJacobiEigenvector N k m * hermiteJacobiEigenvector N k m := fun m ↦
    mul_self_nonneg _
  have hge : 1 ≤ hermiteJacobiEigenvector N k ⬝ᵥ hermiteJacobiEigenvector N k := by
    rw [dotProduct]
    calc (1 : ℝ) = hermiteJacobiEigenvector N k m0 * hermiteJacobiEigenvector N k m0 := by
          rw [hm0_val, mul_one]
      _ ≤ ∑ m : Fin N, hermiteJacobiEigenvector N k m * hermiteJacobiEigenvector N k m :=
          Finset.single_le_sum (fun m _ ↦ hnonneg m) (Finset.mem_univ m0)
  linarith

/-- The 1D Hermite eigenvectors `hermiteJacobiEigenvector N` are linearly independent over `ℝ`. -/
theorem linearIndependent_hermiteJacobiEigenvector (N : ℕ) :
    LinearIndependent ℝ (hermiteJacobiEigenvector N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hdot : (∑ j : Fin N, c j • hermiteJacobiEigenvector N j) ⬝ᵥ
      hermiteJacobiEigenvector N k = 0 := by
    rw [hc, zero_dotProduct]
  rw [sum_dotProduct] at hdot
  simp_rw [smul_dotProduct, smul_eq_mul] at hdot
  rw [Finset.sum_eq_single k
    (fun j _ hjk ↦ by rw [hermiteJacobiEigenvector_dotProduct_eq_zero N hjk, mul_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right
    (hermiteJacobiEigenvector_dotProduct_self_pos N k).ne'

end HermiteJacobiBlock

/-! ### Section 3: Fiber Decomposition and Full Hermite Eigenbasis -/

section EigenbasisDecomposition

/-- Multi-index fiber `{α' : {j : Fin D // j ≠ d} → ℕ // ∑ j, α' j ≤ M}` fixing all
coordinates other than `d`. -/
abbrev MultiIndexFiber (D M : ℕ) (d : Fin D) : Type :=
  {α' : {j : Fin D // j ≠ d} → ℕ // ∑ j : {j : Fin D // j ≠ d}, α' j ≤ M}

/-- Backing `Finset` of all fiber multi-indices `α' : {j : Fin D // j ≠ d} → ℕ` with
`∑ j, α' j ≤ M`. -/
def multiIndexFiberFinset (D M : ℕ) (d : Fin D) : Finset ({j : Fin D // j ≠ d} → ℕ) :=
  (Fintype.piFinset fun _ : {j : Fin D // j ≠ d} ↦ Finset.range (M + 1)).filter
    fun α' ↦ ∑ j : {j : Fin D // j ≠ d}, α' j ≤ M

/-- Definitional unfolding of `multiIndexFiberFinset`. -/
theorem multiIndexFiberFinset_def (D M : ℕ) (d : Fin D) :
    multiIndexFiberFinset D M d =
      (Fintype.piFinset fun _ : {j : Fin D // j ≠ d} ↦ Finset.range (M + 1)).filter
        fun α' ↦ ∑ j : {j : Fin D // j ≠ d}, α' j ≤ M := by rfl

/-- Membership characterization for `multiIndexFiberFinset`. -/
@[simp, grind =]
lemma mem_multiIndexFiberFinset_iff {D M : ℕ} {d : Fin D}
    {α' : {j : Fin D // j ≠ d} → ℕ} :
    α' ∈ multiIndexFiberFinset D M d ↔ ∑ j : {j : Fin D // j ≠ d}, α' j ≤ M := by
  rw [multiIndexFiberFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hj := Finset.single_le_sum (f := α') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Scoped computable `Fintype` instance on `MultiIndexFiber D M d`. -/
scoped instance instFintypeMultiIndexFiber (D M : ℕ) (d : Fin D) :
    Fintype (MultiIndexFiber D M d) :=
  Fintype.ofFinset (p := {α' : {j : Fin D // j ≠ d} → ℕ | ∑ j, α' j ≤ M})
    (multiIndexFiberFinset D M d) fun _ ↦ mem_multiIndexFiberFinset_iff

/-- Dimension `M - ∑_{j ≠ d} α'_j + 1` of the 1D Jacobi block on fiber `α'`. -/
def fiberSize {D M : ℕ} {d : Fin D} (α' : MultiIndexFiber D M d) : ℕ :=
  M - (∑ j : {j : Fin D // j ≠ d}, α'.1 j) + 1

/-- Definitional unfolding of `fiberSize`. -/
theorem fiberSize_def {D M : ℕ} {d : Fin D} (α' : MultiIndexFiber D M d) :
    fiberSize α' = M - (∑ j : {j : Fin D // j ≠ d}, α'.1 j) + 1 := by rfl

/-- Every fiber has strictly positive size `1 ≤ fiberSize α'`. -/
theorem fiberSize_pos {D M : ℕ} {d : Fin D} (α' : MultiIndexFiber D M d) :
    0 < fiberSize α' := by
  rw [fiberSize_def]
  exact Nat.succ_pos _

/-- Every fiber has size at most `M + 1`. -/
theorem fiberSize_le {D M : ℕ} {d : Fin D} (α' : MultiIndexFiber D M d) :
    fiberSize α' ≤ M + 1 := by
  rw [fiberSize_def]
  omega

/-- Scoped `NeZero` instance on `fiberSize α'`. -/
scoped instance instNeZeroFiberSize {D M : ℕ} {d : Fin D} (α' : MultiIndexFiber D M d) :
    NeZero (fiberSize α') :=
  ⟨(fiberSize_pos α').ne'⟩

/-- The zero fiber `α' = 0` in `MultiIndexFiber D M d`, having maximal block size `M + 1`. -/
def zeroFiber (D M : ℕ) (d : Fin D) : MultiIndexFiber D M d :=
  ⟨0, by simp⟩

/-- Definitional unfolding of `zeroFiber`. -/
theorem zeroFiber_def (D M : ℕ) (d : Fin D) :
    zeroFiber D M d = ⟨0, by simp⟩ := by rfl

/-- Coordinate evaluation of `zeroFiber`. -/
@[simp, grind =]
lemma zeroFiber_apply (D M : ℕ) (d : Fin D) (j : {j : Fin D // j ≠ d}) :
    (zeroFiber D M d).1 j = 0 := by rfl

/-- The zero fiber has maximal Jacobi block size `M + 1`. -/
@[simp]
theorem fiberSize_zeroFiber (D M : ℕ) (d : Fin D) :
    fiberSize (zeroFiber D M d) = M + 1 := by
  simp [fiberSize_def]

/-- Sigma index set `Σ α' : MultiIndexFiber D M d, Fin (fiberSize α')` enumerating the full
eigenbasis and eigenvalues of `convectionMatrix D M uBar TBar d`. -/
abbrev ConvectionEigenIndex (D M : ℕ) (d : Fin D) : Type :=
  Σ α' : MultiIndexFiber D M d, Fin (fiberSize α')

private lemma sum_subtype_ne_add {D : ℕ} (f : Fin D → ℕ) (d : Fin D) :
    (∑ j : {j : Fin D // j ≠ d}, f j.1) + f d = ∑ k : Fin D, f k := by
  have hsub : (∑ j : {j : Fin D // j ≠ d}, f j.1) = ∑ k ∈ Finset.univ.erase d, f k := by
    rw [← Finset.sum_subtype (Finset.univ.erase d) (fun k ↦ by simp) f]
  rw [hsub, Finset.sum_erase_add Finset.univ f (Finset.mem_univ d)]

/-- Canonical equivalence between `MultiIndexBound D M` and the fibered sigma index
`ConvectionEigenIndex D M d`. -/
def multiIndexBoundEquivFiber (D M : ℕ) (d : Fin D) :
    MultiIndexBound D M ≃ ConvectionEigenIndex D M d where
  toFun α :=
    let α' : {j : Fin D // j ≠ d} → ℕ := fun j ↦ α.1 j.1
    have hsum : ∑ j : {j : Fin D // j ≠ d}, α' j + α.1 d = ∑ k : Fin D, α.1 k :=
      sum_subtype_ne_add α.1 d
    have hα' : ∑ j : {j : Fin D // j ≠ d}, α' j ≤ M := by have := α.2; omega
    have hm : α.1 d < fiberSize ⟨α', hα'⟩ := by
      rw [fiberSize_def]
      change α.1 d < M - (∑ j : {j : Fin D // j ≠ d}, α' j) + 1
      have := α.2; omega
    ⟨⟨α', hα'⟩, ⟨α.1 d, hm⟩⟩
  invFun idx :=
    let β : Fin D → ℕ := fun k ↦ if h : k = d then idx.2.1 else idx.1.1 ⟨k, h⟩
    have hsub : (∑ j : {j : Fin D // j ≠ d}, β j.1) =
        ∑ j : {j : Fin D // j ≠ d}, idx.1.1 j :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [β]
        split_ifs with h
        · exact absurd h j.2
        · rfl
    have hsum : ∑ k : Fin D, β k ≤ M := by
      rw [← sum_subtype_ne_add β d, hsub]
      have hd : β d = idx.2.1 := by
        dsimp only [β]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      have hfin : idx.2.1 < M - (∑ j : {j : Fin D // j ≠ d}, idx.1.1 j) + 1 := by
        simpa [fiberSize_def] using idx.2.isLt
      have hle := idx.1.2
      omega
    ⟨β, hsum⟩
  left_inv α := by
    apply Subtype.ext
    ext k
    by_cases h : k = d
    · subst h; simp
    · simp [h]
  right_inv idx := by
    rcases idx with ⟨⟨α', hα'⟩, ⟨m, hm⟩⟩
    have hfn : (fun j : {j : Fin D // j ≠ d} ↦
        if h : j.1 = d then m else α' ⟨j.1, h⟩) = α' := by
      ext j
      split_ifs with h
      · exact absurd h j.2
      · rfl
    have hfst : (⟨fun j : {j : Fin D // j ≠ d} ↦
        if h : j.1 = d then m else α' ⟨j.1, h⟩, by
        rw [hfn]; exact hα'⟩ : MultiIndexFiber D M d) = ⟨α', hα'⟩ :=
      Subtype.ext hfn
    refine Sigma.ext hfst ?_
    rw [Fin.heq_ext_iff (congrArg fiberSize hfst)]
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd rfl h

/-- Forward action of `multiIndexBoundEquivFiber`. -/
@[simp]
theorem multiIndexBoundEquivFiber_apply (D M : ℕ) (d : Fin D) (α : MultiIndexBound D M) :
    (multiIndexBoundEquivFiber D M d α).1.1 = (fun j : {j : Fin D // j ≠ d} ↦ α.1 j.1) ∧
      (multiIndexBoundEquivFiber D M d α).2.1 = α.1 d :=
  ⟨rfl, rfl⟩

/-- Inverse coordinate evaluation of `multiIndexBoundEquivFiber`. -/
@[simp]
theorem multiIndexBoundEquivFiber_symm_apply (D M : ℕ) (d : Fin D)
    (idx : ConvectionEigenIndex D M d) (k : Fin D) :
    ((multiIndexBoundEquivFiber D M d).symm idx).1 k =
      if h : k = d then idx.2.1 else idx.1.1 ⟨k, h⟩ := by rfl

/-- Cardinality equality between `ConvectionEigenIndex D M d` and `MultiIndexBound D M`. -/
theorem card_convectionEigenIndex (D M : ℕ) (d : Fin D) :
    Fintype.card (ConvectionEigenIndex D M d) = Fintype.card (MultiIndexBound D M) :=
  Fintype.card_congr (multiIndexBoundEquivFiber D M d).symm

/-- Explicit eigenvector of `convectionMatrix D M uBar TBar d` indexed by
`idx : ConvectionEigenIndex D M d`: supported on fiber `idx.1` with entries
`He_{α_d}(ξ) / α_d!`. -/
noncomputable def convectionEigenvector (D M : ℕ) (d : Fin D)
    (idx : ConvectionEigenIndex D M d) (α : MultiIndexBound D M) : ℝ :=
  if ∀ j : {j : Fin D // j ≠ d}, α.1 j.1 = idx.1.1 j then
    Polynomial.aeval (Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2)
      (Polynomial.hermite (α.1 d)) / ((α.1 d)! : ℝ)
  else 0

/-- Definitional unfolding of `convectionEigenvector`. -/
theorem convectionEigenvector_def (D M : ℕ) (d : Fin D)
    (idx : ConvectionEigenIndex D M d) :
    convectionEigenvector D M d idx = fun α ↦
      if ∀ j : {j : Fin D // j ≠ d}, α.1 j.1 = idx.1.1 j then
        Polynomial.aeval (Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2)
          (Polynomial.hermite (α.1 d)) / ((α.1 d)! : ℝ)
      else 0 := by rfl

/-- Entry evaluation of `convectionEigenvector`. -/
@[simp, grind =]
lemma convectionEigenvector_apply (D M : ℕ) (d : Fin D)
    (idx : ConvectionEigenIndex D M d) (α : MultiIndexBound D M) :
    convectionEigenvector D M d idx α =
      if ∀ j : {j : Fin D // j ≠ d}, α.1 j.1 = idx.1.1 j then
        Polynomial.aeval (Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2)
          (Polynomial.hermite (α.1 d)) / ((α.1 d)! : ℝ)
      else 0 := by rfl

/-- Eigenvalue $\overline{u}_d + \sqrt{\overline{T}} \xi_{\text{fiber}(idx), idx_2}$ of
`convectionMatrix D M uBar TBar d`. -/
noncomputable def convectionEigenvalue (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) (idx : ConvectionEigenIndex D M d) : ℝ :=
  uBar d + Real.sqrt TBar * Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2

/-- Definitional unfolding of `convectionEigenvalue`. -/
theorem convectionEigenvalue_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) :
    convectionEigenvalue D M uBar TBar d = fun idx ↦
      uBar d + Real.sqrt TBar * Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2 := by
  rfl

/-- Evaluation of `convectionEigenvalue`. -/
@[simp, grind =]
lemma convectionEigenvalue_apply (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (d : Fin D) (idx : ConvectionEigenIndex D M d) :
    convectionEigenvalue D M uBar TBar d idx =
      uBar d + Real.sqrt TBar * Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2 := by
  rfl

/-- Every `convectionEigenvector D M d idx` is an exact eigenvector of
`convectionMatrix D M uBar TBar d` with eigenvalue `convectionEigenvalue D M uBar TBar d idx`
(valid for all `TBar : ℝ`). -/
theorem convectionMatrix_mulVec_convectionEigenvector (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D)
    (idx : ConvectionEigenIndex D M d) :
    convectionMatrix D M uBar TBar d *ᵥ convectionEigenvector D M d idx =
      convectionEigenvalue D M uBar TBar d idx • convectionEigenvector D M d idx := by
  ext α
  let v := convectionEigenvector D M d idx
  let N := fiberSize idx.1
  let r := Polynomial.probabilistsHermiteZero N idx.2
  rw [convectionMatrix_mulVec_eq_hermiteMomentFlux, hermiteMomentFlux_apply, Pi.smul_apply,
    smul_eq_mul, convectionEigenvalue_apply]
  change ((α.1 d : ℝ) + 1) * Real.sqrt TBar * extendMomentZero M v (α.1 + Pi.single d 1) +
      uBar d * extendMomentZero M v α.1 +
      (if 0 < α.1 d then Real.sqrt TBar * extendMomentZero M v (α.1 - Pi.single d 1) else 0) =
    (uBar d + Real.sqrt TBar * r) * v α
  have hcur : extendMomentZero M v α.1 = v α := extendMomentZero_of_le v α.2
  by_cases hfib : ∀ j : {j : Fin D // j ≠ d}, α.1 j.1 = idx.1.1 j
  · have hvα : v α = Polynomial.aeval r (Polynomial.hermite (α.1 d)) / ((α.1 d)! : ℝ) := by
      simp [v, convectionEigenvector_apply, hfib, r, N]
    have hsum_α : ∑ k : Fin D, α.1 k =
        (∑ j : {j : Fin D // j ≠ d}, idx.1.1 j) + α.1 d := by
      rw [← sum_subtype_ne_add α.1 d]
      exact congrArg (· + α.1 d) (Finset.sum_congr rfl fun j _ ↦ hfib j)
    have hfib_add : ∀ j : {j : Fin D // j ≠ d},
        (α.1 + (Pi.single d 1 : Fin D → ℕ)) j.1 = idx.1.1 j := fun j ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne j.2, add_zero, hfib j]
    have hfib_sub : ∀ j : {j : Fin D // j ≠ d},
        (α.1 - (Pi.single d 1 : Fin D → ℕ)) j.1 = idx.1.1 j := fun j ↦ by
      rw [Pi.sub_apply, Pi.single_eq_of_ne j.2, Nat.sub_zero, hfib j]
    have hadd_term : ((α.1 d : ℝ) + 1) * Real.sqrt TBar *
          extendMomentZero M v (α.1 + Pi.single d 1) =
        Real.sqrt TBar * (Polynomial.aeval r (Polynomial.hermite (α.1 d + 1)) /
          ((α.1 d)! : ℝ)) := by
      have hsum_add : ∑ k : Fin D, (α.1 + (Pi.single d 1 : Fin D → ℕ)) k =
          ∑ k : Fin D, α.1 k + 1 := by
        rw [← sum_subtype_ne_add (α.1 + Pi.single d 1) d, ← sum_subtype_ne_add α.1 d]
        have h1 : (∑ j : {j : Fin D // j ≠ d}, (α.1 + (Pi.single d 1 : Fin D → ℕ)) j.1) =
            ∑ j : {j : Fin D // j ≠ d}, α.1 j.1 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, Pi.single_eq_of_ne j.2, add_zero]
        rw [h1, Pi.add_apply, Pi.single_eq_same]; ring
      by_cases hle : ∑ k : Fin D, (α.1 + (Pi.single d 1 : Fin D → ℕ)) k ≤ M
      · rw [extendMomentZero_of_le v hle]
        dsimp only [v]
        rw [convectionEigenvector_apply, ite_eq_left_iff.mpr fun h ↦ absurd hfib_add h]
        simp only [Pi.add_apply, Pi.single_eq_same, r, N]
        have hfac : (((α.1 d + 1)! : ℕ) : ℝ) = ((α.1 d : ℝ) + 1) * ((α.1 d)! : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hpos1 : ((α.1 d : ℝ) + 1) ≠ 0 := by positivity
        have hpos2 : ((α.1 d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
        rw [hfac]; field_simp [hpos1, hpos2]
      · have hgt : M < ∑ k : Fin D, (α.1 + (Pi.single d 1 : Fin D → ℕ)) k :=
          Nat.lt_of_not_le hle
        rw [extendMomentZero_of_gt v hgt, mul_zero]
        have hN : α.1 d + 1 = N := by
          have := α.2
          dsimp only [N]
          rw [fiberSize_def]
          omega
        rw [hN, Polynomial.aeval_probabilistsHermiteZero]
        simp
    have hsub_term : (if 0 < α.1 d then
          Real.sqrt TBar * extendMomentZero M v (α.1 - Pi.single d 1) else 0) =
        Real.sqrt TBar * ((α.1 d : ℝ) *
          Polynomial.aeval r (Polynomial.hermite (α.1 d - 1)) / ((α.1 d)! : ℝ)) := by
      split_ifs with hd
      · have hsub_le : ∑ k : Fin D, (α.1 - (Pi.single d 1 : Fin D → ℕ)) k ≤ M := by
          exact (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _).trans α.2
        rw [extendMomentZero_of_le v hsub_le]
        dsimp only [v]
        rw [convectionEigenvector_apply, ite_eq_left_iff.mpr fun h ↦ absurd hfib_sub h]
        simp only [Pi.sub_apply, Pi.single_eq_same, r, N]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
        have hfac : ((α.1 d)! : ℝ) = (α.1 d : ℝ) * (((α.1 d - 1)! : ℕ) : ℝ) := by
          rw [hm, Nat.succ_sub_one, Nat.factorial_succ]; push_cast; ring
        have hpos1 : (α.1 d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hpos2 : (((α.1 d - 1)! : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
        rw [hfac]; field_simp [hpos1, hpos2]
      · have h0 : α.1 d = 0 := Nat.eq_zero_of_not_pos hd
        simp [h0]
    rw [hcur, hvα, hadd_term, hsub_term]
    have hrec := aeval_hermite_mul_X (α.1 d) r
    have hfac_ne : ((α.1 d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hdiv : Polynomial.aeval r (Polynomial.hermite (α.1 d + 1)) / ((α.1 d)! : ℝ) +
          (α.1 d : ℝ) * Polynomial.aeval r (Polynomial.hermite (α.1 d - 1)) / ((α.1 d)! : ℝ) =
        r * (Polynomial.aeval r (Polynomial.hermite (α.1 d)) / ((α.1 d)! : ℝ)) := by
      rw [← add_div, ← hrec]; ring
    linear_combination Real.sqrt TBar * hdiv
  · have hvα : v α = 0 := by
      dsimp only [v]
      rw [convectionEigenvector_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hfib]
    have hadd0 : extendMomentZero M v (α.1 + Pi.single d 1) = 0 := by
      rw [extendMomentZero_apply]
      split_ifs with h
      · have hnot : ¬ ∀ j : {j : Fin D // j ≠ d},
            (α.1 + (Pi.single d 1 : Fin D → ℕ)) j.1 = idx.1.1 j := by
          intro hf
          exact hfib fun j ↦ by
            have := hf j
            rwa [Pi.add_apply, Pi.single_eq_of_ne j.2, add_zero] at this
        dsimp only [v]
        rw [convectionEigenvector_apply, ite_eq_right_iff.mpr fun hf ↦ absurd hf hnot]
      · rfl
    have hsub0 : extendMomentZero M v (α.1 - Pi.single d 1) = 0 := by
      rw [extendMomentZero_apply]
      split_ifs with h
      · have hnot : ¬ ∀ j : {j : Fin D // j ≠ d},
            (α.1 - (Pi.single d 1 : Fin D → ℕ)) j.1 = idx.1.1 j := by
          intro hf
          exact hfib fun j ↦ by
            have := hf j
            rwa [Pi.sub_apply, Pi.single_eq_of_ne j.2, Nat.sub_zero] at this
        dsimp only [v]
        rw [convectionEigenvector_apply, ite_eq_right_iff.mpr fun hf ↦ absurd hf hnot]
      · rfl
    rw [hcur, hvα, hadd0, hsub0]
    simp

/-- The full family `convectionEigenvector D M d` is linearly independent over `ℝ`. -/
theorem linearIndependent_convectionEigenvector (D M : ℕ) (d : Fin D) :
    LinearIndependent ℝ (convectionEigenvector D M d) := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨α'₀, k₀⟩
  let N := fiberSize α'₀
  have hfiber : ∀ m : Fin N, ∑ k : Fin N, c ⟨α'₀, k⟩ * hermiteJacobiEigenvector N k m = 0 := by
    intro m
    let αm : MultiIndexBound D M := (multiIndexBoundEquivFiber D M d).symm ⟨α'₀, m⟩
    have hαm_fib : ∀ j : {j : Fin D // j ≠ d}, αm.1 j.1 = α'₀.1 j := fun j ↦ by
      simp [αm, j.2]
    have hαm_d : αm.1 d = m.1 := by simp [αm]
    have hev := congrFun hc αm
    rw [Finset.sum_apply] at hev
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Fintype.sum_sigma] at hev
    rw [Finset.sum_eq_single α'₀
      (fun α' _ hne ↦ Finset.sum_eq_zero fun k _ ↦ by
        have hnot : ¬ ∀ j : {j : Fin D // j ≠ d}, αm.1 j.1 = α'.1 j := fun hf ↦
          hne (Subtype.ext (funext fun j ↦ (hf j).symm.trans (hαm_fib j)))
        rw [convectionEigenvector_apply, ite_eq_right_iff.mpr fun hf ↦ absurd hf hnot, mul_zero])
      (fun hmem ↦ absurd (Finset.mem_univ α'₀) hmem)] at hev
    have hev' : (∑ k : Fin N, c ⟨α'₀, k⟩ *
        (Polynomial.aeval (Polynomial.probabilistsHermiteZero N k)
          (Polynomial.hermite m.1) / ((m.1)! : ℝ))) = 0 := by
      simpa [convectionEigenvector_apply, hαm_fib, hαm_d, N] using hev
    have hm_pos : (0 : ℝ) < Real.sqrt ((m.1)! : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m.1))
    have hmul := congrArg (· * Real.sqrt ((m.1)! : ℝ)) hev'
    rw [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hermiteJacobiEigenvector_apply]
    calc c ⟨α'₀, k⟩ *
          (Polynomial.aeval (Polynomial.probabilistsHermiteZero N k)
            (Polynomial.hermite m.1) / Real.sqrt ((m.1)! : ℝ))
        = c ⟨α'₀, k⟩ *
            (Polynomial.aeval (Polynomial.probabilistsHermiteZero N k)
              (Polynomial.hermite m.1) *
              (Real.sqrt ((m.1)! : ℝ) * (Real.sqrt ((m.1)! : ℝ))⁻¹) /
              Real.sqrt ((m.1)! : ℝ)) := by
            rw [mul_inv_cancel₀ hm_pos.ne', mul_one]
      _ = c ⟨α'₀, k⟩ *
            (Polynomial.aeval (Polynomial.probabilistsHermiteZero N k)
              (Polynomial.hermite m.1) /
              (Real.sqrt ((m.1)! : ℝ) * Real.sqrt ((m.1)! : ℝ))) *
              Real.sqrt ((m.1)! : ℝ) := by ring
      _ = c ⟨α'₀, k⟩ *
            (Polynomial.aeval (Polynomial.probabilistsHermiteZero N k)
              (Polynomial.hermite m.1) / ((m.1)! : ℝ)) *
              Real.sqrt ((m.1)! : ℝ) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg (m.1)!)]
  have hc_vec : (∑ k : Fin N, c ⟨α'₀, k⟩ • hermiteJacobiEigenvector N k) = 0 := by
    ext m
    rw [Finset.sum_apply]
    simpa [Pi.smul_apply, smul_eq_mul] using hfiber m
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_hermiteJacobiEigenvector N))
    (fun k ↦ c ⟨α'₀, k⟩) hc_vec k₀

/-- Complete eigenbasis of `MultiIndexBound D M → ℝ` formed by `convectionEigenvector D M d`. -/
noncomputable def convectionEigenbasis (D M : ℕ) (d : Fin D) :
    Module.Basis (ConvectionEigenIndex D M d) ℝ (MultiIndexBound D M → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (convectionEigenvector D M d)
    (linearIndependent_convectionEigenvector D M d)
    ((card_convectionEigenIndex D M d).trans (Module.finrank_fintype_fun_eq_card ℝ).symm)

/-- Basis vector evaluation for `convectionEigenbasis`. -/
@[simp]
theorem convectionEigenbasis_apply (D M : ℕ) (d : Fin D)
    (idx : ConvectionEigenIndex D M d) :
    convectionEigenbasis D M d idx = convectionEigenvector D M d idx := by
  rw [convectionEigenbasis, coe_basisOfLinearIndependentOfCardEqFinrank']

end EigenbasisDecomposition

/-! ### Section 4: Real and Complex Spectrum and Exact CFL Spectral Radius -/

section SpectrumAndSpectralRadius

/-- The matrix of `(convectionMatrix D M uBar TBar d).toLin'` in `convectionEigenbasis D M d` is
diagonal with entries `convectionEigenvalue D M uBar TBar d`. -/
theorem toMatrix_toLin'_convectionMatrix_eq_diagonal (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) :
    (convectionMatrix D M uBar TBar d).toLin'.toMatrix
        (convectionEigenbasis D M d) (convectionEigenbasis D M d) =
      Matrix.diagonal (convectionEigenvalue D M uBar TBar d) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, convectionEigenbasis_apply,
    convectionMatrix_mulVec_convectionEigenvector, ← convectionEigenbasis_apply, map_smul,
    Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Exact real spectrum of `convectionMatrix D M uBar TBar d`: the set of all eigenvalues
`convectionEigenvalue D M uBar TBar d idx`. -/
theorem spectrum_convectionMatrix (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    spectrum ℝ (convectionMatrix D M uBar TBar d) =
      Set.range (convectionEigenvalue D M uBar TBar d) := by
  rw [← Matrix.spectrum_toLin',
    ← LinearMap.spectrum_toMatrix (convectionMatrix D M uBar TBar d).toLin'
      (convectionEigenbasis D M d),
    toMatrix_toLin'_convectionMatrix_eq_diagonal, spectrum_diagonal]

private lemma complex_mem_spectrum_map_ofReal_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ↔ r ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  have hmap : algebraMap ℂ (Matrix n n ℂ) (r : ℂ) - A.map Complex.ofReal =
      (algebraMap ℝ (Matrix n n ℝ) r - A).map Complex.ofReal := by
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> rfl
  rw [hmap, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  change IsUnit (Complex.ofRealHom.mapMatrix (algebraMap ℝ (Matrix n n ℝ) r - A)).det ↔
    IsUnit (algebraMap ℝ (Matrix n n ℝ) r - A).det
  rw [← RingHom.map_det Complex.ofRealHom]
  change IsUnit ((algebraMap ℝ (Matrix n n ℝ) r - A).det : ℂ) ↔
    IsUnit (algebraMap ℝ (Matrix n n ℝ) r - A).det
  simp [isUnit_iff_ne_zero]

/-- Exact complex spectrum of `(convectionMatrix D M uBar TBar d).map Complex.ofReal`: all
complex eigenvalues are real and coincide with `Complex.ofReal '' spectrum ℝ A`. -/
theorem spectrum_complex_convectionMatrix (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    spectrum ℂ ((convectionMatrix D M uBar TBar d).map Complex.ofReal) =
      Complex.ofReal '' spectrum ℝ (convectionMatrix D M uBar TBar d) := by
  let A := convectionMatrix D M uBar TBar d
  let S := symmetrizedConvectionMatrix D M uBar TBar d
  let u : (Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ)ˣ :=
    ⟨hermiteFactorialSqrtDiag D M, hermiteFactorialInvSqrtDiag D M,
      hermiteFactorialSqrtDiag_mul_inv D M, hermiteFactorialInv_mul_sqrtDiag D M⟩
  have hSA : S = (u : Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ) * A *
      (u⁻¹ : (Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ)ˣ) := rfl
  let f : Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℝ →+*
      Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let uC : (Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℂ)ˣ := Units.map f.toMonoidHom u
  have hSC : S.map Complex.ofReal =
      (uC : Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℂ) * (A.map Complex.ofReal) *
        (uC⁻¹ : (Matrix (MultiIndexBound D M) (MultiIndexBound D M) ℂ)ˣ) := by
    change f S = f (u : Matrix _ _ ℝ) * f A * f (u⁻¹ : (Matrix _ _ ℝ)ˣ)
    rw [← map_mul, ← map_mul, ← hSA]
  have hspecC : spectrum ℂ (S.map Complex.ofReal) = spectrum ℂ (A.map Complex.ofReal) := by
    rw [hSC, spectrum.units_conjugate]
  have hHerm := isHermitian_map_complex_conj_convectionMatrix D M uBar TBar d
  ext z
  constructor
  · intro hz
    have hzS : z ∈ spectrum ℂ (S.map Complex.ofReal) := hspecC ▸ hz
    rw [hHerm.spectrum_eq_image_range] at hzS
    rcases hzS with ⟨x, _, rfl⟩
    exact ⟨x, (complex_mem_spectrum_map_ofReal_iff A x).mp hz, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (complex_mem_spectrum_map_ofReal_iff A r).mpr hr

/-- Weak monotonicity of the largest probabilists' Hermite zero with respect to degree: for
`0 < n ≤ m`, `probabilistsHermiteLargestZero n hn ≤ probabilistsHermiteLargestZero m hm`. -/
theorem probabilistsHermiteLargestZero_mono_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≤ m) :
    Polynomial.probabilistsHermiteLargestZero n hn ≤
      Polynomial.probabilistsHermiteLargestZero m hm := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hm' : 0 < n + k := by omega
    exact (ih hm' (by omega)).trans
      (Polynomial.probabilistsHermiteLargestZero_lt_succ hm').le

/-- Uniform magnitude bound for every eigenvalue of `convectionMatrix D M uBar TBar d`. -/
theorem abs_convectionEigenvalue_le (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) (idx : ConvectionEigenIndex D M d) :
    |convectionEigenvalue D M uBar TBar d idx| ≤
      |uBar d| + Real.sqrt TBar * Polynomial.probabilistsHermiteLargestZero (M + 1)
        (Nat.succ_pos M) := by
  rw [convectionEigenvalue_apply]
  have h1 : |uBar d + Real.sqrt TBar *
        Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2| ≤
      |uBar d| + Real.sqrt TBar *
        |Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2| := by
    calc |uBar d + Real.sqrt TBar *
            Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2|
        ≤ |uBar d| + |Real.sqrt TBar *
            Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2| := abs_add_le _ _
      _ = |uBar d| + Real.sqrt TBar *
            |Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg TBar)]
  have h2 : |Polynomial.probabilistsHermiteZero (fiberSize idx.1) idx.2| ≤
      Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M) :=
    (Polynomial.abs_probabilistsHermiteZero_le_largest (fiberSize_pos idx.1) idx.2).trans
      (probabilistsHermiteLargestZero_mono_le (fiberSize_pos idx.1) (Nat.succ_pos M)
        (fiberSize_le idx.1))
  exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg TBar)) _)

private lemma largestZero_nonneg (M : ℕ) :
    0 ≤ Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M) :=
  (abs_nonneg _).trans
    (Polynomial.abs_probabilistsHermiteZero_le_largest (Nat.succ_pos M) 0)

/-- Achievability of the maximum eigenvalue magnitude on the zero fiber `zeroFiber D M d`
(attained at the extremal root index `0` or `Fin.last M`). -/
theorem exists_zeroFiber_abs_convectionEigenvalue_eq (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) :
    ∃ k : Fin (fiberSize (zeroFiber D M d)),
      |convectionEigenvalue D M uBar TBar d ⟨zeroFiber D M d, k⟩| =
        |uBar d| + Real.sqrt TBar *
          Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M) := by
  let r := Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M)
  have hr_nonneg : 0 ≤ r := largestZero_nonneg M
  have hprod_nonneg : 0 ≤ Real.sqrt TBar * r := mul_nonneg (Real.sqrt_nonneg TBar) hr_nonneg
  let k_pos : Fin (fiberSize (zeroFiber D M d)) :=
    ⟨M, by rw [fiberSize_zeroFiber]; exact Nat.lt_succ_self M⟩
  let k_neg : Fin (fiberSize (zeroFiber D M d)) := 0
  have hzero_pos : Polynomial.probabilistsHermiteZero (fiberSize (zeroFiber D M d)) k_pos = r := by
    have hsz : fiberSize (zeroFiber D M d) = M + 1 := fiberSize_zeroFiber D M d
    dsimp only [r]
    rw [Polynomial.probabilistsHermiteLargestZero_def]
    have heq : ∀ {n m : ℕ} (h : n = m) (k₁ : Fin n) (k₂ : Fin m), k₁.1 = k₂.1 →
        Polynomial.probabilistsHermiteZero n k₁ = Polynomial.probabilistsHermiteZero m k₂ := by
      rintro n _ rfl k₁ k₂ hk
      exact congrArg (Polynomial.probabilistsHermiteZero n) (Fin.ext hk)
    exact heq hsz k_pos _ (by simp [k_pos])
  have hzero_neg : Polynomial.probabilistsHermiteZero (fiberSize (zeroFiber D M d)) k_neg = -r := by
    have hsz : fiberSize (zeroFiber D M d) = M + 1 := fiberSize_zeroFiber D M d
    have hrev : Fin.rev k_pos = k_neg := by
      ext
      simp [Fin.rev, k_pos, k_neg, hsz]
    rw [← hrev, Polynomial.probabilistsHermiteZero_rev, hzero_pos]
  by_cases hu : 0 ≤ uBar d
  · refine ⟨k_pos, ?_⟩
    rw [convectionEigenvalue_apply, hzero_pos, abs_of_nonneg (add_nonneg hu hprod_nonneg),
      abs_of_nonneg hu]
  · have hu_le : uBar d ≤ 0 := le_of_not_ge hu
    refine ⟨k_neg, ?_⟩
    rw [convectionEigenvalue_apply, hzero_neg, mul_neg, ← sub_eq_add_neg,
      abs_of_nonpos (sub_nonpos.mpr (hu_le.trans hprod_nonneg)), abs_of_nonpos hu_le]
    ring

/-- Exact `ℝ≥0∞`-valued spectral radius of `convectionMatrix D M uBar TBar d` (`\eqref{eq:CFL}`).
-/
theorem spectralRadius_convectionMatrix_eq (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    spectralRadius ℝ (convectionMatrix D M uBar TBar d) =
      ENNReal.ofReal (|uBar d| + Real.sqrt TBar *
        Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M)) := by
  rw [spectralRadius_eq_of_unital, spectrum_convectionMatrix]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ?_
    obtain ⟨idx, rfl⟩ := hk
    have hle := abs_convectionEigenvalue_le D M uBar TBar d idx
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hle
  · obtain ⟨k, hk⟩ := exists_zeroFiber_abs_convectionEigenvalue_eq D M uBar TBar d
    have hle : (‖convectionEigenvalue D M uBar TBar d ⟨zeroFiber D M d, k⟩‖₊ : ENNReal) ≤
        ⨆ x ∈ Set.range (convectionEigenvalue D M uBar TBar d), (‖x‖₊ : ENNReal) :=
      le_iSup₂ (f := fun x _ ↦ (‖x‖₊ : ENNReal))
        (convectionEigenvalue D M uBar TBar d ⟨zeroFiber D M d, k⟩) ⟨⟨zeroFiber D M d, k⟩, rfl⟩
    rwa [ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs, hk] at hle

/-- The complex and real spectral radii of `convectionMatrix D M uBar TBar d` coincide. -/
theorem spectralRadius_complex_convectionMatrix_eq (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) :
    spectralRadius ℂ ((convectionMatrix D M uBar TBar d).map Complex.ofReal) =
      spectralRadius ℝ (convectionMatrix D M uBar TBar d) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_complex_convectionMatrix]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨r, hr, rfl⟩ := hz
    have hle : (‖r‖₊ : ENNReal) ≤
        ⨆ x ∈ spectrum ℝ (convectionMatrix D M uBar TBar d), (‖x‖₊ : ENNReal) :=
      le_iSup₂ (f := fun x _ ↦ (‖x‖₊ : ENNReal)) r hr
    simpa [Complex.nnNorm_real] using hle
  · refine iSup₂_le fun r hr ↦ ?_
    have hle : (‖(r : ℂ)‖₊ : ENNReal) ≤
        ⨆ z ∈ Complex.ofReal '' spectrum ℝ (convectionMatrix D M uBar TBar d),
          (‖z‖₊ : ENNReal) :=
      le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ENNReal)) (r : ℂ) ⟨r, hr, rfl⟩
    simpa [Complex.nnNorm_real] using hle

/-- Finiteness of the spectral radius of `convectionMatrix D M uBar TBar d`. -/
theorem spectralRadius_convectionMatrix_ne_top (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    spectralRadius ℝ (convectionMatrix D M uBar TBar d) ≠ ⊤ := by
  rw [spectralRadius_convectionMatrix_eq]
  exact ENNReal.ofReal_ne_top

/-- Exact real-valued CFL spectral radius `\eqref{eq:CFL}` of `convectionMatrix D M uBar TBar d`:
$\lambda(\mathbf{A}_d) = |\overline{u}_d| + \sqrt{\overline{T}} \xi_{\max}^{(M+1)}$. -/
theorem toReal_spectralRadius_convectionMatrix (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (d : Fin D) :
    (spectralRadius ℝ (convectionMatrix D M uBar TBar d)).toReal =
      |uBar d| + Real.sqrt TBar *
        Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M) := by
  rw [spectralRadius_convectionMatrix_eq]
  exact ENNReal.toReal_ofReal
    (add_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg TBar) (largestZero_nonneg M)))

/-- Exact real-valued complex spectral radius of
`(convectionMatrix D M uBar TBar d).map Complex.ofReal`. -/
theorem toReal_complex_spectralRadius_convectionMatrix (D M : ℕ)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (d : Fin D) :
    (spectralRadius ℂ ((convectionMatrix D M uBar TBar d).map Complex.ofReal)).toReal =
      |uBar d| + Real.sqrt TBar *
        Polynomial.probabilistsHermiteLargestZero (M + 1) (Nat.succ_pos M) := by
  rw [spectralRadius_complex_convectionMatrix_eq]
  exact toReal_spectralRadius_convectionMatrix D M uBar TBar d

end SpectrumAndSpectralRadius

end Papers.arxiv_2312_16585
