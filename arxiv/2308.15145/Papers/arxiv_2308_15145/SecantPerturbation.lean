module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   "Limited memory gradient methods for unconstrained optimization", arXiv:2308.15145v1,
   https://arxiv.org/abs/2308.15145v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15145.KrylovBasis
public import PaperLib.NumericalAnalysis.LinearAlgebra.SymmetricLeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Multi-Secant Perturbations and Harmonic Cholesky Symmetrization for General Functions

This module formalizes Section 3 (intro), Section 3.1, and the
Curtis–Guo harmonic extension (`LMSD-H-CHOL`, `lmsd2.tex:937`) of Ferrandi and Hochstenbach,
extending LMSD from strictly convex quadratic functions to general unconstrained optimization.

## Main declarations

- **Theorem 4 / Schnabel's theorem**: `thm_sch_symm`, `thm_sch_posDef`,
  `thm_sch_non_symm_counterexample`.
- **Triangular-diagonal splitting and Schnabel perturbation**:
  `strictLowerPart`, `diagPart`, `strictUpperPart`, `schnabelLowerL`, `schnabelDeltaY`,
  `schnabelDeltaY_spec`, `eq_lmsd_pert0_of_mul_eq`, `eq_lmsd_pert0`, `eq_lmsd_pert_of_mul_eq`,
  `eq_lmsd_pert`.
- **Proposition 5 / Fletcher's tridiagonal symmetrization**:
  `fletcherDeltaY`, `prop_fletcher_transpose_stepMatrix_mul_of_eq`,
  `prop_fletcher_transpose_stepMatrix_mul`, `prop_fletcher`, `isUpperHessenberg_fletcherMatrixT`,
  `isTridiagonal_symmetrized_of_isUpperHessenberg`, `isTridiagonal_symmetrized_fletcher`,
  `fletcherDeltaY_l2_opNorm_le`, `prop_fletcher_non_symm_witness`.
- **Curtis–Guo harmonic Cholesky (`LMSD-H-CHOL`, `lmsd2.tex:937`)**:
  `curtisGuoXi`, `curtisGuoMChol`, `curtisGuoPTilde`, `curtisGuoP_eq_curtisGuoPTilde`,
  `isSymm_curtisGuoPTilde`, `posSemidef_curtisGuoPTilde`, `posDef_curtisGuoPTilde`,
  `posDef_curtisGuoPTilde_of_isUnit`, `curtisGuo_real_spectrum`, `curtisGuoPTilde_real_spectrum`,
  `curtisGuoPTilde_singular_posDef_witness`.

## Source correspondence

Read against `lmsd2.tex` (`arXiv:2308.15145v1`):
- `\label{thm:sch}` (`lmsd2.tex:573-576`): `thm_sch_symm`, `thm_sch_posDef`,
  `thm_sch_non_symm_counterexample`.
- `\label{sec:schnabel}`, `\label{eq:lmsd-pert}` (`lmsd2.tex:583-607`):
  `strictLowerPart`, `diagPart`, `strictUpperPart`, `schnabelLowerL`, `schnabelDeltaY`,
  `schnabelDeltaY_spec`, `eq_lmsd_pert0_of_mul_eq`, `eq_lmsd_pert0`, `eq_lmsd_pert_of_mul_eq`,
  `eq_lmsd_pert`.
- `\label{prop:fletcher}` and spectral norm bound (`lmsd2.tex:610-633`): `fletcherDeltaY`,
  `prop_fletcher_transpose_stepMatrix_mul_of_eq`, `prop_fletcher_transpose_stepMatrix_mul`,
  `prop_fletcher`, `isUpperHessenberg_fletcherMatrixT`,
  `isTridiagonal_symmetrized_of_isUpperHessenberg`, `isTridiagonal_symmetrized_fletcher`,
  `fletcherDeltaY_l2_opNorm_le`, `prop_fletcher_non_symm_witness`.
- `LMSD-H-CHOL` (`lmsd2.tex:937`): `curtisGuoXi`, `curtisGuoMChol`, `curtisGuoPTilde`,
  `curtisGuoP_eq_curtisGuoPTilde`, `isSymm_curtisGuoPTilde`, `posSemidef_curtisGuoPTilde`,
  `posDef_curtisGuoPTilde`, `posDef_curtisGuoPTilde_of_isUnit`, `curtisGuo_real_spectrum`,
  `curtisGuoPTilde_real_spectrum`, `curtisGuoPTilde_singular_posDef_witness`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_15145

open Matrix
open scoped MatrixOrder

/-! ### 1. Theorem 4 / Schnabel's Multi-Secant Theorem -/

/-- **Theorem 4 (`\label{thm:sch}`, symmetric case)**: when `S.mulVec` is injective, there exists
a symmetric matrix `A_plus` with `Y = A_plus * S` if and only if `Yᵀ * S` is symmetric. -/
theorem thm_sch_symm {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) :
    (∃ A_plus : Matrix (Fin n) (Fin n) ℝ, A_plus.IsSymm ∧ Y = A_plus * S) ↔
      (Yᵀ * S).IsSymm :=
  Matrix.exists_isSymm_mul_eq_iff_isSymm hS

/-- **Theorem 4 (`\label{thm:sch}`, positive-definite case)**: when `S.mulVec` is injective,
there exists a symmetric positive-definite matrix `A_plus` with `Y = A_plus * S` if and only if
`Yᵀ * S` is symmetric positive definite. -/
theorem thm_sch_posDef {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) :
    (∃ A_plus : Matrix (Fin n) (Fin n) ℝ, A_plus.PosDef ∧ Y = A_plus * S) ↔
      (Yᵀ * S).PosDef :=
  Matrix.exists_posDef_mul_eq_iff_posDef hS

/-- Concrete `n = 2, m = 2` full-rank counterexample for Theorem 4: both `S` and `Y` are
invertible (hence full column rank), `Yᵀ * S` is non-symmetric, and no symmetric `A_plus`
satisfies `Y = A_plus * S`. -/
theorem thm_sch_non_symm_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    Function.Injective S.mulVec ∧ Function.Injective Y.mulVec ∧ ¬ (Yᵀ * S).IsSymm ∧
      ¬ ∃ A_plus : Matrix (Fin 2) (Fin 2) ℝ, A_plus.IsSymm ∧ Y = A_plus * S := by
  dsimp only
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hS : Function.Injective S.mulVec := Matrix.mulVec_injective_of_isUnit isUnit_one
  have hdetY : Y.det = 1 := by simp [Y, Matrix.det_fin_two]
  have hY : Function.Injective Y.mulVec :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det Y).mpr (by rw [hdetY]; exact isUnit_one))
  have hnotSym : ¬ (Yᵀ * S).IsSymm := by
    intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    simp only [S, Y, Matrix.mul_one, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  have hno : ¬ ∃ A_plus : Matrix (Fin 2) (Fin 2) ℝ, A_plus.IsSymm ∧ Y = A_plus * S := by
    rw [thm_sch_symm hS]
    exact hnotSym
  exact ⟨hS, hY, hnotSym, hno⟩

/-! ### 2. Strict Triangular Splitting and Schnabel Perturbation -/

/-- Strict lower-triangular part of a square matrix `M` (`(i, j)`-entry `M i j` if `j < i`,
else `0`). -/
def strictLowerPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if j < i then M i j else 0

/-- Definitional expansion of `strictLowerPart`. -/
theorem strictLowerPart_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    strictLowerPart M = Matrix.of fun i j ↦ if j < i then M i j else 0 := by rfl

/-- Entrywise formula for `strictLowerPart`. -/
@[simp] theorem strictLowerPart_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    strictLowerPart M i j = if j < i then M i j else 0 := by rfl

/-- Diagonal part of a square matrix `M`. -/
def diagPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ M i i

/-- Definitional expansion of `diagPart`. -/
theorem diagPart_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    diagPart M = Matrix.diagonal fun i ↦ M i i := by rfl

/-- Entrywise formula for `diagPart`. -/
@[simp] theorem diagPart_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    diagPart M i j = if i = j then M i i else 0 := by
  rw [diagPart_def, Matrix.diagonal_apply]

/-- Strict upper-triangular part of a square matrix `M` (`(i, j)`-entry `M i j` if `i < j`,
else `0`). -/
def strictUpperPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i < j then M i j else 0

/-- Definitional expansion of `strictUpperPart`. -/
theorem strictUpperPart_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    strictUpperPart M = Matrix.of fun i j ↦ if i < j then M i j else 0 := by rfl

/-- Entrywise formula for `strictUpperPart`. -/
@[simp] theorem strictUpperPart_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    strictUpperPart M i j = if i < j then M i j else 0 := by rfl

/-- Additive triangular-diagonal decomposition
`M = strictLowerPart M + diagPart M + strictUpperPart M`. -/
theorem eq_strictLowerPart_add_diagPart_add_strictUpperPart {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) :
    M = strictLowerPart M + diagPart M + strictUpperPart M := by
  ext i j
  simp only [Matrix.add_apply, strictLowerPart_apply, diagPart_apply, strictUpperPart_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.ne, not_lt.mpr hij.le]
  · simp
  · simp [hij, hij.ne', not_lt.mpr hij.le]

/-- `strictUpperPart M` equals `(strictLowerPart Mᵀ)ᵀ`. -/
theorem strictUpperPart_eq_transpose_strictLowerPart_transpose {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) :
    strictUpperPart M = (strictLowerPart Mᵀ)ᵀ := by
  ext i j
  simp only [strictUpperPart_apply, Matrix.transpose_apply, strictLowerPart_apply]

/-- The symmetric lower-triangular reconstruction
`strictLowerPart M + diagPart M + (strictLowerPart M)ᵀ` is symmetric. -/
theorem isSymm_strictLowerPart_add_diagPart_add_transpose {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (strictLowerPart M + diagPart M + (strictLowerPart M)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_transpose,
    diagPart_def, Matrix.diagonal_transpose]
  abel

/-- Difference between `M` and its symmetric lower-triangular reconstruction:
`M - (L + Λ + Lᵀ) = strictUpperPart M - (strictLowerPart M)ᵀ`. -/
theorem sub_strictLowerPart_add_diagPart_add_transpose {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) :
    M - (strictLowerPart M + diagPart M + (strictLowerPart M)ᵀ) =
      strictUpperPart M - (strictLowerPart M)ᵀ := by
  nth_rw 1 [eq_strictLowerPart_add_diagPart_add_strictUpperPart M]
  abel

/-- The strict lower-triangular matrix `L = strictLowerPart (Sᵀ * Y - Yᵀ * S)` equal to the
strict negative lower triangle of `Yᵀ * S - Sᵀ * Y`. -/
def schnabelLowerL {n m : ℕ} (S Y : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  strictLowerPart (Sᵀ * Y - Yᵀ * S)

/-- Definitional expansion of `schnabelLowerL`. -/
theorem schnabelLowerL_def {n m : ℕ} (S Y : Matrix (Fin n) (Fin m) ℝ) :
    schnabelLowerL S Y = strictLowerPart (Sᵀ * Y - Yᵀ * S) := by rfl

/-- Entrywise formula for `schnabelLowerL`. -/
@[simp] theorem schnabelLowerL_apply {n m : ℕ} (S Y : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin m) :
    schnabelLowerL S Y i j = if j < i then (Sᵀ * Y - Yᵀ * S) i j else 0 := by rfl

/-- Skew-symmetric decomposition `Yᵀ * S - Sᵀ * Y = -(schnabelLowerL S Y) + (schnabelLowerL S Y)ᵀ`
(`lmsd2.tex:590`). -/
theorem transpose_mul_sub_eq_neg_add_transpose_schnabelLowerL {n m : ℕ}
    (S Y : Matrix (Fin n) (Fin m) ℝ) :
    Yᵀ * S - Sᵀ * Y = -(schnabelLowerL S Y) + (schnabelLowerL S Y)ᵀ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, schnabelLowerL_apply,
    Matrix.sub_apply]
  have hsym : (Yᵀ * S) i j = (Sᵀ * Y) j i := by
    have h := congr_fun (congr_fun (Matrix.transpose_mul Yᵀ S) j) i
    simpa only [Matrix.transpose_apply, Matrix.transpose_transpose] using h
  have hsym' : (Sᵀ * Y) i j = (Yᵀ * S) j i := by
    have h := congr_fun (congr_fun (Matrix.transpose_mul Sᵀ Y) j) i
    simpa only [Matrix.transpose_apply, Matrix.transpose_transpose] using h
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, not_lt.mpr hij.le, hsym, hsym']
  · simp [hsym]
  · simp [hij, not_lt.mpr hij.le]

/-- Adding `schnabelLowerL S Y` symmetrizes `Yᵀ * S` (`lmsd2.tex:590`). -/
theorem isSymm_transpose_mul_add_schnabelLowerL {n m : ℕ}
    (S Y : Matrix (Fin n) (Fin m) ℝ) :
    (Yᵀ * S + schnabelLowerL S Y).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hskew := transpose_mul_sub_eq_neg_add_transpose_schnabelLowerL S Y
  linear_combination (norm := abel) -hskew

private lemma transpose_pinv_eq_mul_inv {n m : ℕ} {S : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) :
    Sᵀ.pinv = S * (Sᵀ * S)⁻¹ := by
  have hpinv : S.pinv = (Sᵀ * S)⁻¹ * Sᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hS
  have hsymm : ((Sᵀ * S)⁻¹)ᵀ = (Sᵀ * S)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    Sᵀ.pinv = S.pinvᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose S
    _ = ((Sᵀ * S)⁻¹ * Sᵀ)ᵀ := by rw [hpinv]
    _ = S * (Sᵀ * S)⁻¹ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm]

/-- Schnabel's minimum Frobenius-norm perturbation `ΔY = S * (Sᵀ * S)⁻¹ * Lᵀ` solving
`ΔYᵀ * S = L` (`lmsd2.tex:591`), expressed canonically as `Sᵀ.pinv * Lᵀ`. -/
noncomputable def schnabelDeltaY {n m : ℕ} (S Y : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Sᵀ.pinv * (schnabelLowerL S Y)ᵀ

/-- Definitional expansion of `schnabelDeltaY`. -/
theorem schnabelDeltaY_def {n m : ℕ} (S Y : Matrix (Fin n) (Fin m) ℝ) :
    schnabelDeltaY S Y = Sᵀ.pinv * (schnabelLowerL S Y)ᵀ := by rfl

section SchnabelFrobenius

open scoped Matrix.Norms.Frobenius

/-- **Schnabel perturbation specification (`lmsd2.tex:590-592`)**: when `S.mulVec` is injective,
`(Y + ΔY)ᵀ * S = Yᵀ * S + L` is symmetric, `ΔY = schnabelDeltaY S Y` is the unique
minimum Frobenius-norm solution to `Zᵀ * S = L`, and there exists a symmetric `A_plus` with
`Y + ΔY = A_plus * S`. -/
theorem schnabelDeltaY_spec {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) :
    (Y + schnabelDeltaY S Y)ᵀ * S = Yᵀ * S + schnabelLowerL S Y ∧
      ((Y + schnabelDeltaY S Y)ᵀ * S).IsSymm ∧
      (schnabelDeltaY S Y)ᵀ * S = schnabelLowerL S Y ∧
      (∀ Z : Matrix (Fin n) (Fin m) ℝ, Zᵀ * S = schnabelLowerL S Y →
        ‖schnabelDeltaY S Y‖ ≤ ‖Z‖ ∧ (‖Z‖ = ‖schnabelDeltaY S Y‖ ↔ Z = schnabelDeltaY S Y)) ∧
      ∃ A_plus : Matrix (Fin n) (Fin n) ℝ, A_plus.IsSymm ∧ Y + schnabelDeltaY S Y = A_plus * S := by
  have hpd : (Sᵀ * S).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self S hS
  have hdet : IsUnit (Sᵀ * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hsymmGinv : ((Sᵀ * S)⁻¹)ᵀ = (Sᵀ * S)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hfeas : (schnabelDeltaY S Y)ᵀ * S = schnabelLowerL S Y := by
    rw [schnabelDeltaY_def, transpose_pinv_eq_mul_inv hS, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hsymmGinv, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hmin : ∀ Z : Matrix (Fin n) (Fin m) ℝ, Zᵀ * S = schnabelLowerL S Y →
      ‖schnabelDeltaY S Y‖ ≤ ‖Z‖ ∧ (‖Z‖ = ‖schnabelDeltaY S Y‖ ↔ Z = schnabelDeltaY S Y) := by
    intro Z hZ
    have hStZ : Sᵀ * Z = (schnabelLowerL S Y)ᵀ := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose hZ
    have hls : Sᵀ.IsFrobeniusLeastSquares (schnabelLowerL S Y)ᵀ Z :=
      Matrix.isFrobeniusLeastSquares_of_mul_eq hStZ
    refine ⟨?_, ?_⟩
    · simpa only [← schnabelDeltaY_def] using Matrix.norm_pinv_mul_le hls
    · simpa only [← schnabelDeltaY_def] using Matrix.norm_eq_norm_pinv_mul_iff_eq hls
  have hprod : (Y + schnabelDeltaY S Y)ᵀ * S = Yᵀ * S + schnabelLowerL S Y := by
    rw [Matrix.transpose_add, Matrix.add_mul, hfeas]
  have hsymm : ((Y + schnabelDeltaY S Y)ᵀ * S).IsSymm := by
    rw [hprod]
    exact isSymm_transpose_mul_add_schnabelLowerL S Y
  exact ⟨hprod, hsymm, hfeas, hmin, (thm_sch_symm hS).mpr hsymm⟩

end SchnabelFrobenius

private lemma isUnit_invStepDiag_inv {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    IsUnit (invStepDiag α)⁻¹ := by
  rw [invStepDiag_inv_eq_diagonal hα, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (hα j)

private lemma stepMatrix_mulVec_injective_of_qr {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0) :
    Function.Injective (stepMatrix g α).mulVec := by
  intro x y hxy
  have hzero : stepMatrix g α *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hmul : Qᵀ *ᵥ (stepMatrix g α *ᵥ (x - y)) = 0 := by rw [hzero, Matrix.mulVec_zero]
  have hQS : Qᵀ * stepMatrix g α = -(R * (invStepDiag α)⁻¹) := by
    rw [stepMatrix_def, Matrix.mul_neg, hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ,
      Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, hQS, Matrix.neg_mulVec] at hmul
  have hunit : IsUnit (R * (invStepDiag α)⁻¹) := hR.mul (isUnit_invStepDiag_inv hα)
  have hdiff : x - y = 0 := Matrix.mulVec_injective_of_isUnit hunit
    (by simpa only [Matrix.mulVec_zero] using neg_eq_zero.mp hmul)
  exact sub_eq_zero.mp hdiff

private lemma transpose_mul_gradDiffMatrix_of_qr {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0) :
    Qᵀ * gradDiffMatrix g =
      -(appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ * R * (invStepDiag α)⁻¹) := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hQD : Qᵀ * gradDiffMatrix g * invStepDiag α =
      -(appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α) := by
    rw [Matrix.mul_assoc, gradDiffMatrix_mul_invStepDiag, Matrix.mul_neg,
      extendedGradMatrix_eq_appendCol, ← Matrix.mul_assoc, transpose_mul_appendCol, hG,
      ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  calc
    Qᵀ * gradDiffMatrix g
        = (Qᵀ * gradDiffMatrix g * invStepDiag α) * (invStepDiag α)⁻¹ := by
            rw [Matrix.mul_assoc, invStepDiag_mul_inv hα, Matrix.mul_one]
    _ = -(appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * (invStepDiag α)⁻¹) := by
            rw [hQD, Matrix.neg_mul]
    _ = -(appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * (R⁻¹ * R) *
            (invStepDiag α)⁻¹) := by
            rw [Matrix.nonsing_inv_mul R hdetR, Matrix.mul_one]
    _ = -(appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ * R *
            (invStepDiag α)⁻¹) := by
            simp only [Matrix.mul_assoc]

/-- **Equation `\eqref{eq:lmsd-pert0}` (`lmsd2.tex:599`)**: algebraic form given an explicit
approximate Hessian `A_plus` satisfying `A_plus * stepMatrix g α = gradDiffMatrix g + ΔY`. -/
theorem eq_lmsd_pert0_of_mul_eq {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    {A_plus : Matrix (Fin n) (Fin n) ℝ} {ΔY : Matrix (Fin n) (Fin m) ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0)
    (hA : A_plus * stepMatrix g α = gradDiffMatrix g + ΔY) :
    Qᵀ * A_plus * Q =
      appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ -
        Qᵀ * ΔY * invStepDiag α * R⁻¹ := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hAG : A_plus * gradMatrix g = -(gradDiffMatrix g + ΔY) * invStepDiag α := by
    calc
      A_plus * gradMatrix g
          = A_plus * (gradMatrix g * ((invStepDiag α)⁻¹ * invStepDiag α)) := by
              rw [inv_mul_invStepDiag hα, Matrix.mul_one]
      _ = -(A_plus * stepMatrix g α * invStepDiag α) := by
              rw [stepMatrix_def, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
              simp only [Matrix.mul_assoc]
      _ = -(gradDiffMatrix g + ΔY) * invStepDiag α := by
              rw [hA, Matrix.neg_mul]
  have hQY : Qᵀ * (gradDiffMatrix g * invStepDiag α) =
      -(appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α) := by
    rw [gradDiffMatrix_mul_invStepDiag, Matrix.mul_neg, extendedGradMatrix_eq_appendCol,
      ← Matrix.mul_assoc, transpose_mul_appendCol, hG, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  calc
    Qᵀ * A_plus * Q
        = Qᵀ * A_plus * (Q * R * R⁻¹) := by
            rw [Matrix.mul_assoc Q R R⁻¹, Matrix.mul_nonsing_inv R hdetR, Matrix.mul_one]
    _ = Qᵀ * (A_plus * gradMatrix g) * R⁻¹ := by
            rw [hG]; simp only [Matrix.mul_assoc]
    _ = Qᵀ * (-(gradDiffMatrix g + ΔY) * invStepDiag α) * R⁻¹ := by rw [hAG]
    _ = (-(Qᵀ * (gradDiffMatrix g * invStepDiag α)) - Qᵀ * ΔY * invStepDiag α) * R⁻¹ := by
            rw [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_add, neg_add_rev,
              add_comm, ← sub_eq_add_neg]
            simp only [Matrix.mul_assoc]
    _ = appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ -
          Qᵀ * ΔY * invStepDiag α * R⁻¹ := by
            rw [hQY, neg_neg, Matrix.sub_mul]

/-- **Equation `\eqref{eq:lmsd-pert0}` (`lmsd2.tex:599`)**: for any symmetrizing perturbation
`ΔY`, Schnabel's theorem yields a symmetric `A_plus` with `gradDiffMatrix g + ΔY = A_plus * S`
and low-dimensional projection `Qᵀ * A_plus * Q = [R  r] * J * R⁻¹ - Qᵀ * ΔY * D * R⁻¹`. -/
theorem eq_lmsd_pert0 {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    {ΔY : Matrix (Fin n) (Fin m) ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0)
    (hsymm : ((gradDiffMatrix g + ΔY)ᵀ * stepMatrix g α).IsSymm) :
    ∃ A_plus : Matrix (Fin n) (Fin n) ℝ,
      A_plus.IsSymm ∧
      gradDiffMatrix g + ΔY = A_plus * stepMatrix g α ∧
      Qᵀ * A_plus * Q =
        appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ -
          Qᵀ * ΔY * invStepDiag α * R⁻¹ := by
  have hSinj := stepMatrix_mulVec_injective_of_qr hG hQ hR hα
  obtain ⟨A_plus, hAsym, hAeq⟩ := (thm_sch_symm hSinj).mpr hsymm
  exact ⟨A_plus, hAsym, hAeq, eq_lmsd_pert0_of_mul_eq hG hQ hR hα hAeq.symm⟩

private lemma transpose_mul_schnabelDeltaY_mul_of_qr {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0) :
    -(Qᵀ * schnabelDeltaY (stepMatrix g α) (gradDiffMatrix g) * invStepDiag α * R⁻¹) =
      R * (Rᵀ * R)⁻¹ * invStepDiag α *
        (schnabelLowerL (stepMatrix g α) (gradDiffMatrix g))ᵀ * invStepDiag α * R⁻¹ := by
  set S := stepMatrix g α
  set Y := gradDiffMatrix g
  set D := invStepDiag α
  set L := schnabelLowerL S Y
  have hQS : Qᵀ * S = -(R * D⁻¹) := by
    rw [show S = stepMatrix g α from rfl, stepMatrix_def, Matrix.mul_neg, hG, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hStS : Sᵀ * S = D⁻¹ * (Rᵀ * R) * D⁻¹ := by
    rw [show S = stepMatrix g α from rfl, transpose_stepMatrix_mul_stepMatrix, hG,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q (R * D⁻¹), hQ, Matrix.one_mul]
  have hunitRtR : IsUnit (Rᵀ * R) :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det R).mp hR)).mul hR
  have hdetRtR : IsUnit (Rᵀ * R).det := (Matrix.isUnit_iff_isUnit_det (Rᵀ * R)).mp hunitRtR
  have hStSinv : (Sᵀ * S)⁻¹ = D * (Rᵀ * R)⁻¹ * D := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hStS]
    calc
      D⁻¹ * (Rᵀ * R) * D⁻¹ * (D * (Rᵀ * R)⁻¹ * D)
          = D⁻¹ * ((Rᵀ * R) * ((D⁻¹ * D) * ((Rᵀ * R)⁻¹ * D))) := by
              simp only [Matrix.mul_assoc]
      _ = D⁻¹ * (((Rᵀ * R) * (Rᵀ * R)⁻¹) * D) := by
              rw [inv_mul_invStepDiag hα, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
      _ = D⁻¹ * D := by
              rw [Matrix.mul_nonsing_inv (Rᵀ * R) hdetRtR, Matrix.one_mul]
      _ = 1 := inv_mul_invStepDiag hα
  have hSinv : Sᵀ.pinv = S * (Sᵀ * S)⁻¹ :=
    transpose_pinv_eq_mul_inv (stepMatrix_mulVec_injective_of_qr hG hQ hR hα)
  rw [schnabelDeltaY_def]
  change -(Qᵀ * (Sᵀ.pinv * Lᵀ) * D * R⁻¹) = _
  rw [hSinv]
  calc
    -(Qᵀ * (S * (Sᵀ * S)⁻¹ * Lᵀ) * D * R⁻¹)
        = -((Qᵀ * S) * (Sᵀ * S)⁻¹ * Lᵀ * D * R⁻¹) := by simp only [Matrix.mul_assoc]
    _ = -(-(R * D⁻¹) * (D * (Rᵀ * R)⁻¹ * D) * Lᵀ * D * R⁻¹) := by rw [hQS, hStSinv]
    _ = R * (D⁻¹ * D) * (Rᵀ * R)⁻¹ * D * Lᵀ * D * R⁻¹ := by
          rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, neg_neg]
          simp only [Matrix.mul_assoc]
    _ = R * (Rᵀ * R)⁻¹ * D * Lᵀ * D * R⁻¹ := by
          rw [inv_mul_invStepDiag hα, Matrix.mul_one]

/-- **Equation `\eqref{eq:lmsd-pert}` (`lmsd2.tex:604`)**: algebraic form given `A_plus` with
`A_plus * stepMatrix g α = gradDiffMatrix g + schnabelDeltaY (stepMatrix g α) (gradDiffMatrix g)`.
The resulting projected matrix does not depend on `Q`. -/
theorem eq_lmsd_pert_of_mul_eq {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    {A_plus : Matrix (Fin n) (Fin n) ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0)
    (hA : A_plus * stepMatrix g α =
      gradDiffMatrix g + schnabelDeltaY (stepMatrix g α) (gradDiffMatrix g)) :
    Qᵀ * A_plus * Q =
      appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ +
        R * (Rᵀ * R)⁻¹ * invStepDiag α *
          (schnabelLowerL (stepMatrix g α) (gradDiffMatrix g))ᵀ * invStepDiag α * R⁻¹ := by
  rw [eq_lmsd_pert0_of_mul_eq hG hQ hR hα hA, sub_eq_add_neg,
    transpose_mul_schnabelDeltaY_mul_of_qr hG hQ hR hα]

/-- **Equation `\eqref{eq:lmsd-pert}` (`lmsd2.tex:604`)**: existence of symmetric `A_plus`
satisfying the Schnabel-perturbed secant equations and the `Q`-free low-dimensional projection
formula. -/
theorem eq_lmsd_pert {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0) :
    ∃ A_plus : Matrix (Fin n) (Fin n) ℝ,
      A_plus.IsSymm ∧
      gradDiffMatrix g + schnabelDeltaY (stepMatrix g α) (gradDiffMatrix g) =
        A_plus * stepMatrix g α ∧
      Qᵀ * A_plus * Q =
        appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ +
          R * (Rᵀ * R)⁻¹ * invStepDiag α *
            (schnabelLowerL (stepMatrix g α) (gradDiffMatrix g))ᵀ * invStepDiag α * R⁻¹ := by
  have hSinj := stepMatrix_mulVec_injective_of_qr hG hQ hR hα
  obtain ⟨-, hsymm, -, -, A_plus, hAsym, hAeq⟩ := schnabelDeltaY_spec hSinj
  exact ⟨A_plus, hAsym, hAeq, eq_lmsd_pert_of_mul_eq hG hQ hR hα hAeq.symm⟩

/-! ### 3. Proposition 5 / Fletcher's Tridiagonal Symmetrization -/

/-- Fletcher's perturbation `ΔY = Q * (U - Lᵀ) * R * D⁻¹` (`lmsd2.tex:613`), where `T = L + Λ + U`
is the decomposition of `T` into strict lower, diagonal, and strict upper parts. -/
noncomputable def fletcherDeltaY {n m : ℕ} (Q : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Q * (strictUpperPart T - (strictLowerPart T)ᵀ) * R * (invStepDiag α)⁻¹

/-- Definitional expansion of `fletcherDeltaY`. -/
theorem fletcherDeltaY_def {n m : ℕ} (Q : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) :
    fletcherDeltaY Q R α T =
      Q * (strictUpperPart T - (strictLowerPart T)ᵀ) * R * (invStepDiag α)⁻¹ := by rfl

/-- **Proposition 5, first identity (`lmsd2.tex:620-622`)**: generalized to any `T` matching
`Qᵀ * gradDiffMatrix g = -(T * R * (invStepDiag α)⁻¹)`. -/
theorem prop_fletcher_transpose_stepMatrix_mul_of_eq {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R T : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1)
    (hT : Qᵀ * gradDiffMatrix g = -(T * R * (invStepDiag α)⁻¹)) :
    let L := strictLowerPart T
    let Λ := diagPart T
    (stepMatrix g α)ᵀ * (gradDiffMatrix g + fletcherDeltaY Q R α T) =
      (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ ∧
    (gradDiffMatrix g + fletcherDeltaY Q R α T)ᵀ * stepMatrix g α =
      (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ ∧
    ((gradDiffMatrix g + fletcherDeltaY Q R α T)ᵀ * stepMatrix g α).IsSymm := by
  intro L Λ
  have hDinvT : ((invStepDiag α)⁻¹)ᵀ = (invStepDiag α)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, invStepDiag_def, Matrix.diagonal_transpose]
  have hST : (stepMatrix g α)ᵀ = -((invStepDiag α)⁻¹ * Rᵀ * Qᵀ) := by
    rw [stepMatrix_def, Matrix.transpose_neg, Matrix.transpose_mul, hDinvT, hG,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hQDelta : Qᵀ * fletcherDeltaY Q R α T =
      (strictUpperPart T - Lᵀ) * R * (invStepDiag α)⁻¹ := by
    rw [fletcherDeltaY_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  have hsymL : (L + Λ + Lᵀ).IsSymm :=
    isSymm_strictLowerPart_add_diagPart_add_transpose T
  have hmid : -T + (strictUpperPart T - Lᵀ) = -(L + Λ + Lᵀ) := by
    nth_rw 1 [eq_strictLowerPart_add_diagPart_add_strictUpperPart T]
    abel
  have hprod : (stepMatrix g α)ᵀ * (gradDiffMatrix g + fletcherDeltaY Q R α T) =
      (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ := by
    calc
      (stepMatrix g α)ᵀ * (gradDiffMatrix g + fletcherDeltaY Q R α T)
          = -((invStepDiag α)⁻¹ * Rᵀ * Qᵀ *
              (gradDiffMatrix g + fletcherDeltaY Q R α T)) := by
              rw [hST, Matrix.neg_mul]
      _ = -((invStepDiag α)⁻¹ * Rᵀ *
            (Qᵀ * gradDiffMatrix g + Qᵀ * fletcherDeltaY Q R α T)) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = -((invStepDiag α)⁻¹ * Rᵀ *
            ((-T + (strictUpperPart T - Lᵀ)) * (R * (invStepDiag α)⁻¹))) := by
            rw [hT, hQDelta, Matrix.add_mul, Matrix.neg_mul]
            simp only [Matrix.mul_assoc]
      _ = -((invStepDiag α)⁻¹ * Rᵀ * (-(L + Λ + Lᵀ) * (R * (invStepDiag α)⁻¹))) := by
            rw [hmid]
      _ = (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hsym_rhs : ((invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, hDinvT, hsymL.eq, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hprod2 : (gradDiffMatrix g + fletcherDeltaY Q R α T)ᵀ * stepMatrix g α =
      (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ := by
    calc
      (gradDiffMatrix g + fletcherDeltaY Q R α T)ᵀ * stepMatrix g α
          = ((stepMatrix g α)ᵀ * (gradDiffMatrix g + fletcherDeltaY Q R α T))ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ((invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹)ᵀ := by rw [hprod]
      _ = (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ := hsym_rhs.eq
  exact ⟨hprod, hprod2, by rw [hprod2]; exact hsym_rhs⟩

/-- **Proposition 5, first identity (`lmsd2.tex:620-622`)**: specialized to
`T = appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹`. -/
theorem prop_fletcher_transpose_stepMatrix_mul {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0) :
    let T := appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹
    let L := strictLowerPart T
    let Λ := diagPart T
    (stepMatrix g α)ᵀ * (gradDiffMatrix g + fletcherDeltaY Q R α T) =
      (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ ∧
    (gradDiffMatrix g + fletcherDeltaY Q R α T)ᵀ * stepMatrix g α =
      (invStepDiag α)⁻¹ * Rᵀ * (L + Λ + Lᵀ) * R * (invStepDiag α)⁻¹ ∧
    ((gradDiffMatrix g + fletcherDeltaY Q R α T)ᵀ * stepMatrix g α).IsSymm :=
  prop_fletcher_transpose_stepMatrix_mul_of_eq hG hQ
    (transpose_mul_gradDiffMatrix_of_qr hG hQ hR hα)

/-- **Proposition 5 (`\label{prop:fletcher}`, `lmsd2.tex:610-628`)**: for `T = [R  r] * J * R⁻¹`
and Fletcher's perturbation `ΔY = Q * (U - Lᵀ) * R * D⁻¹`, `(Y + ΔY)ᵀ * S` is symmetric and
there exists a symmetric `A_plus` such that `Y + ΔY = A_plus * S` and
`Qᵀ * A_plus * Q = L + Λ + Lᵀ`. -/
theorem prop_fletcher {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0) :
    let T := appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹
    let L := strictLowerPart T
    let Λ := diagPart T
    ((gradDiffMatrix g + fletcherDeltaY Q R α T)ᵀ * stepMatrix g α).IsSymm ∧
      ∃ A_plus : Matrix (Fin n) (Fin n) ℝ,
        A_plus.IsSymm ∧
        gradDiffMatrix g + fletcherDeltaY Q R α T = A_plus * stepMatrix g α ∧
        Qᵀ * A_plus * Q = L + Λ + Lᵀ := by
  intro T L Λ
  obtain ⟨-, -, hsymm⟩ := prop_fletcher_transpose_stepMatrix_mul hG hQ hR hα
  obtain ⟨A_plus, hAsym, hAeq, hproj⟩ := eq_lmsd_pert0 hG hQ hR hα hsymm
  have hQDelta : Qᵀ * fletcherDeltaY Q R α T * invStepDiag α * R⁻¹ =
      strictUpperPart T - Lᵀ := by
    have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
    rw [fletcherDeltaY_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc (invStepDiag α)⁻¹,
      inv_mul_invStepDiag hα, Matrix.one_mul, Matrix.mul_nonsing_inv R hdetR, Matrix.mul_one]
  rw [hQDelta] at hproj
  have hfinal : T - (strictUpperPart T - Lᵀ) = L + Λ + Lᵀ := by
    nth_rw 1 [eq_strictLowerPart_add_diagPart_add_strictUpperPart T]
    abel
  rw [hfinal] at hproj
  exact ⟨hsymm, A_plus, hAsym, hAeq, hproj⟩

private lemma isUpperHessenberg_appendCol_mul_fletcherMatrixJ {m : ℕ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsUpperTriangular) (r : Fin m → ℝ) (α : Fin m → ℝ) :
    (appendCol R r * fletcherMatrixJ α).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [fletcherMatrixJ_apply]
  by_cases hk1 : k = j.castSucc
  · subst hk1
    rw [appendCol_castSucc, hR (show j < i from Fin.lt_def.mpr (by omega)), zero_mul]
  · by_cases hk2 : k = j.succ
    · subst hk2
      have hjm : (j : ℕ) + 1 < m := by omega
      let j1 : Fin m := ⟨(j : ℕ) + 1, hjm⟩
      have hkeq : j.succ = j1.castSucc := Fin.ext rfl
      rw [hkeq, appendCol_castSucc, hR (show j1 < i from Fin.lt_def.mpr (by omega)), zero_mul]
    · simp [hk1, hk2]

private lemma isUpperHessenberg_mul_isUpperTriangular {m : ℕ}
    {H U : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsUpperHessenberg) (hU : U.IsUpperTriangular) :
    (H * U).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hH ⊢
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkj : (k : ℕ) ≤ (j : ℕ)
  · rw [hH i k (by omega), zero_mul]
  · have hlt : j < k := Fin.lt_def.mpr (by omega)
    rw [hU hlt, mul_zero]

/-- When `R` is upper triangular and invertible, `appendCol R r * fletcherMatrixJ α * R⁻¹` is
upper Hessenberg (`lmsd2.tex:608`). -/
theorem isUpperHessenberg_fletcherMatrixT {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hRtri : R.IsUpperTriangular) (hR : IsUnit R) (r : Fin m → ℝ) (α : Fin m → ℝ) :
    (appendCol R r * fletcherMatrixJ α * R⁻¹).IsUpperHessenberg := by
  let _ : Invertible R := Matrix.invertibleOfIsUnitDet R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hRinv : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hRtri
  exact isUpperHessenberg_mul_isUpperTriangular
    (isUpperHessenberg_appendCol_mul_fletcherMatrixJ hRtri r α) hRinv

/-- If `T` is upper Hessenberg, then its symmetrization `strictLowerPart T + diagPart T +
(strictLowerPart T)ᵀ` is tridiagonal (`lmsd2.tex:608`). -/
theorem isTridiagonal_symmetrized_of_isUpperHessenberg {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsUpperHessenberg) :
    (strictLowerPart T + diagPart T + (strictLowerPart T)ᵀ).IsTridiagonal := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hT
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  simp only [Matrix.add_apply, strictLowerPart_apply, diagPart_apply, Matrix.transpose_apply]
  rcases hij with hij | hij
  · have h1 : ¬ (j < i) := not_lt.mpr (Fin.le_def.mpr (by omega))
    have h2 : i ≠ j := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
    have h3 : i < j := Fin.lt_def.mpr (by omega)
    simp [h1, h2, h3, hT j i hij]
  · have h1 : j < i := Fin.lt_def.mpr (by omega)
    have h2 : i ≠ j := (Fin.ne_of_lt h1).symm
    have h3 : ¬ (i < j) := not_lt.mpr h1.le
    simp [h1, h2, h3, hT i j hij]

/-- Specialization to Fletcher's matrix `T = appendCol R r * fletcherMatrixJ α * R⁻¹` when `R` is
upper triangular and invertible: `L + Λ + Lᵀ` is symmetric and tridiagonal (`lmsd2.tex:608, 615`).
-/
theorem isTridiagonal_symmetrized_fletcher {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hRtri : R.IsUpperTriangular) (hR : IsUnit R) (r : Fin m → ℝ) (α : Fin m → ℝ) :
    let T := appendCol R r * fletcherMatrixJ α * R⁻¹
    let L := strictLowerPart T
    let Λ := diagPart T
    (L + Λ + Lᵀ).IsSymm ∧ (L + Λ + Lᵀ).IsTridiagonal := by
  intro T L Λ
  exact ⟨isSymm_strictLowerPart_add_diagPart_add_transpose T,
    isTridiagonal_symmetrized_of_isUpperHessenberg
      (isUpperHessenberg_fletcherMatrixT hRtri hR r α)⟩

section FletcherL2Norm

open scoped Matrix.Norms.L2Operator

/-- **Spectral-norm bound for Fletcher's perturbation (`lmsd2.tex:631`)**: when `[NeZero m]`,
`Qᵀ * Q = 1`, `∀ i, 0 < β i`, and `α i = (β i)⁻¹`,
`‖fletcherDeltaY Q R α T‖ ≤ (max_i β i) * ‖R‖ * ‖T - (L + Λ + Lᵀ)‖`. -/
theorem fletcherDeltaY_l2_opNorm_le {n m : ℕ} [NeZero m] {Q : Matrix (Fin n) (Fin m) ℝ}
    {R T : Matrix (Fin m) (Fin m) ℝ} {α β : Fin m → ℝ}
    (hQ : Qᵀ * Q = 1) (hβ : ∀ i, 0 < β i) (hα : ∀ i, α i = (β i)⁻¹) :
    let L := strictLowerPart T
    let Λ := diagPart T
    ‖fletcherDeltaY Q R α T‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty β) * ‖R‖ * ‖T - (L + Λ + Lᵀ)‖ := by
  intro L Λ
  have hQ_norm : ‖Q‖ ≤ 1 := by
    have hmul : ‖Q‖ * ‖Q‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q,
        Matrix.conjTranspose_eq_transpose_of_trivial, hQ]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg Q]
  have hα_ne : ∀ i, α i ≠ 0 := fun i ↦ by rw [hα i]; exact inv_ne_zero (hβ i).ne'
  have hDinv : (invStepDiag α)⁻¹ = Matrix.diagonal β := by
    rw [invStepDiag_inv_eq_diagonal hα_ne]
    congr 1
    ext i
    rw [hα i, inv_inv]
  have hDinv_norm : ‖(invStepDiag α)⁻¹‖ ≤ Finset.univ.sup' Finset.univ_nonempty β := by
    rw [hDinv, Matrix.l2_opNorm_diagonal]
    have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty β := by
      have i0 : Fin m := ⟨0, NeZero.pos m⟩
      exact (hβ i0).le.trans (Finset.le_sup' β (Finset.mem_univ i0))
    refine (pi_norm_le_iff_of_nonneg hsup_nonneg).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hβ i)]
    exact Finset.le_sup' β (Finset.mem_univ i)
  have hsub : strictUpperPart T - (strictLowerPart T)ᵀ = T - (L + Λ + Lᵀ) :=
    (sub_strictLowerPart_add_diagPart_add_transpose T).symm
  calc
    ‖fletcherDeltaY Q R α T‖
        = ‖Q * (T - (L + Λ + Lᵀ)) * R * (invStepDiag α)⁻¹‖ := by
            rw [fletcherDeltaY_def, hsub]
    _ ≤ ‖Q * (T - (L + Λ + Lᵀ)) * R‖ * ‖(invStepDiag α)⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Q * (T - (L + Λ + Lᵀ))‖ * ‖R‖) * ‖(invStepDiag α)⁻¹‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
    _ ≤ ((‖Q‖ * ‖T - (L + Λ + Lᵀ)‖) * ‖R‖) * ‖(invStepDiag α)⁻¹‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
    _ ≤ ((1 * ‖T - (L + Λ + Lᵀ)‖) * ‖R‖) * Finset.univ.sup' Finset.univ_nonempty β := by
          gcongr
    _ = (Finset.univ.sup' Finset.univ_nonempty β) * ‖R‖ * ‖T - (L + Λ + Lᵀ)‖ := by ring

end FletcherL2Norm

/-- Non-vacuity `n = 2, m = 2` witness for Proposition 5 on a non-symmetric secant pair:
`T` is genuinely non-symmetric upper Hessenberg, `fletcherDeltaY Q R α T ≠ 0`,
`L + Λ + Lᵀ` is symmetric tridiagonal, and `A_plus` satisfies the perturbed secant equation and
projection identity. -/
theorem prop_fletcher_non_symm_witness :
    let g : Fin 3 → Fin 2 → ℝ := fun k ↦ match k with
      | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![0, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : Fin 2 → ℝ := ![1, 1]
    let T := appendCol R (Qᵀ *ᵥ g (Fin.last 2)) * fletcherMatrixJ α * R⁻¹
    fletcherDeltaY Q R α T ≠ 0 ∧
      ¬ T.IsSymm ∧
      (strictLowerPart T + diagPart T + (strictLowerPart T)ᵀ).IsTridiagonal ∧
      ∃ A_plus : Matrix (Fin 2) (Fin 2) ℝ,
        A_plus.IsSymm ∧
        gradDiffMatrix g + fletcherDeltaY Q R α T = A_plus * stepMatrix g α ∧
        Qᵀ * A_plus * Q = strictLowerPart T + diagPart T + (strictLowerPart T)ᵀ := by
  dsimp only
  let g : Fin 3 → Fin 2 → ℝ := fun k ↦ match k with
    | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![0, 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let α : Fin 2 → ℝ := ![1, 1]
  let T := appendCol R (Qᵀ *ᵥ g (Fin.last 2)) * fletcherMatrixJ α * R⁻¹
  have hG : gradMatrix g = Q * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, Q, R]
  have hQ : Qᵀ * Q = 1 := by simp [Q]
  have hRtri : R.IsUpperTriangular := blockTriangular_one
  have hR : IsUnit R := isUnit_one
  have hα : ∀ j : Fin 2, α j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [α]
  have hRinv : R⁻¹ = 1 := by simp [R]
  have hT_eval : T = Matrix.of ![![1, 0], ![-1, -1]] := by
    have hvec : Qᵀ *ᵥ g (Fin.last 2) = ![0, 2] := by simp [Q, g]
    have hT1 : T = appendCol (1 : Matrix (Fin 2) (Fin 2) ℝ) ![0, 2] * fletcherMatrixJ ![1, 1] := by
      rw [show T = appendCol R (Qᵀ *ᵥ g (Fin.last 2)) * fletcherMatrixJ α * R⁻¹ from rfl,
        hRinv, Matrix.mul_one, hvec]
    rw [hT1]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_two, appendCol_castSucc,
      appendCol_castSucc, appendCol_last, fletcherMatrixJ_apply, fletcherMatrixJ_apply,
      fletcherMatrixJ_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]; norm_num
  have hnotSym : ¬ T.IsSymm := by
    intro hsym
    have h10 := congr_fun (congr_fun hsym 1) 0
    rw [Matrix.transpose_apply, hT_eval] at h10
    norm_num at h10
  have hDelta_ne : fletcherDeltaY Q R α T ≠ 0 := by
    intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    have hDinv : (invStepDiag α)⁻¹ = 1 := by
      rw [invStepDiag_inv_eq_diagonal hα]
      ext i j; fin_cases i <;> fin_cases j <;> simp [α]
    rw [fletcherDeltaY_def, hDinv] at h01
    simp only [Q, R, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, strictUpperPart_apply,
      Matrix.transpose_apply, strictLowerPart_apply, hT_eval, Matrix.of_apply] at h01
    norm_num at h01
  have hTri := (isTridiagonal_symmetrized_fletcher hRtri hR (Qᵀ *ᵥ g (Fin.last 2)) α).2
  obtain ⟨-, hA⟩ := prop_fletcher hG hQ hR hα
  exact ⟨hDelta_ne, hnotSym, hTri, hA⟩

/-! ### 4. Curtis–Guo Harmonic Cholesky Symmetrization (`LMSD-H-CHOL`, `lmsd2.tex:937`) -/

/-- The Curtis–Guo rank-one correction vector
`ξ = (R⁻¹)ᵀ *ᵥ (Jᵀ *ᵥ [0  ⋯  0  ρ]ᵀ)` (`lmsd2.tex:937`). -/
noncomputable def curtisGuoXi {m : ℕ} (ρ : ℝ) (α : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → ℝ :=
  (R⁻¹)ᵀ *ᵥ ((fletcherMatrixJ α)ᵀ *ᵥ fun i : Fin (m + 1) ↦ if (i : ℕ) = m then ρ else 0)

/-- Definitional expansion of `curtisGuoXi`. -/
theorem curtisGuoXi_def {m : ℕ} (ρ : ℝ) (α : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    curtisGuoXi ρ α R =
      (R⁻¹)ᵀ *ᵥ ((fletcherMatrixJ α)ᵀ *ᵥ fun i : Fin (m + 1) ↦ if (i : ℕ) = m then ρ else 0) :=
  by rfl

/-- The `(m + 1) × (m + 1)` Cholesky factor `M_ch = [[R, r], [0, ρ]]` of
`[G  g_{m+1}]ᵀ * [G  g_{m+1}]` (`lmsd2.tex:434-444, 937`). -/
def curtisGuoMChol {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) (ρ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases ρ (fun _ ↦ (0 : ℝ)) j)
      (fun i₀ ↦ Fin.lastCases (r i₀) (fun j₀ ↦ R i₀ j₀) j) i

/-- Definitional expansion of `curtisGuoMChol`. -/
theorem curtisGuoMChol_def {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) (ρ : ℝ) :
    curtisGuoMChol R r ρ =
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases ρ (fun _ ↦ (0 : ℝ)) j)
          (fun i₀ ↦ Fin.lastCases (r i₀) (fun j₀ ↦ R i₀ j₀) j) i := by rfl

@[simp] theorem curtisGuoMChol_castSucc_castSucc {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) (ρ : ℝ) (i₀ j₀ : Fin m) :
    curtisGuoMChol R r ρ i₀.castSucc j₀.castSucc = R i₀ j₀ := by
  simp [curtisGuoMChol_def]

@[simp] theorem curtisGuoMChol_castSucc_last {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) (ρ : ℝ) (i₀ : Fin m) :
    curtisGuoMChol R r ρ i₀.castSucc (Fin.last m) = r i₀ := by
  simp [curtisGuoMChol_def]

@[simp] theorem curtisGuoMChol_last_castSucc {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) (ρ : ℝ) (j₀ : Fin m) :
    curtisGuoMChol R r ρ (Fin.last m) j₀.castSucc = 0 := by
  simp [curtisGuoMChol_def]

@[simp] theorem curtisGuoMChol_last_last {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) (ρ : ℝ) :
    curtisGuoMChol R r ρ (Fin.last m) (Fin.last m) = ρ := by
  simp [curtisGuoMChol_def]

/-- The Curtis–Guo harmonic matrix `P_tilde = T_tildeᵀ * T_tilde + ξ * ξᵀ` (`lmsd2.tex:937`). -/
def curtisGuoPTilde {m : ℕ} (T_tilde : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  T_tildeᵀ * T_tilde + Matrix.vecMulVec ξ ξ

/-- Definitional expansion of `curtisGuoPTilde`. -/
theorem curtisGuoPTilde_def {m : ℕ} (T_tilde : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    curtisGuoPTilde T_tilde ξ = T_tildeᵀ * T_tilde + Matrix.vecMulVec ξ ξ := by rfl

/-- **Curtis–Guo Cholesky decomposition (`lmsd2.tex:937`)**:
`(M_ch * J * R⁻¹)ᵀ * (M_ch * J * R⁻¹) = Tᵀ * T + ξ * ξᵀ` where `T = [R  r] * J * R⁻¹`. -/
theorem curtisGuoP_eq_curtisGuoPTilde {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (ρ : ℝ) (α : Fin m → ℝ) :
    (curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹)ᵀ *
        (curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹) =
      curtisGuoPTilde (appendCol R r * fletcherMatrixJ α * R⁻¹) (curtisGuoXi ρ α R) := by
  set B := curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹
  set T := appendCol R r * fletcherMatrixJ α * R⁻¹
  have hB_cast (i₀ j : Fin m) : B i₀.castSucc j = T i₀ j := by
    simp only [B, T, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * R⁻¹ k j) ?_
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * fletcherMatrixJ α l k) ?_
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) l <;> simp
  have hB_last (j : Fin m) : B (Fin.last m) j = curtisGuoXi ρ α R j := by
    simp only [B, curtisGuoXi_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (R⁻¹ k j)]
    refine congrArg (· * R⁻¹ k j) ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Fin.lastCases ?_ (fun l₀ ↦ ?_) l
    · simp [mul_comm]
    · simp [Nat.ne_of_lt l₀.isLt]
  ext a b
  rw [curtisGuoPTilde_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_castSucc, Matrix.vecMulVec_apply]
  simp only [Matrix.transpose_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i₀ _ ↦ by rw [hB_cast i₀ a, hB_cast i₀ b]
  · rw [hB_last a, hB_last b]

/-- `curtisGuoPTilde T_tilde ξ` is always symmetric (`lmsd2.tex:937`). -/
theorem isSymm_curtisGuoPTilde {m : ℕ} (T_tilde : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    (curtisGuoPTilde T_tilde ξ).IsSymm := by
  rw [curtisGuoPTilde_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_vecMulVec]

/-- `curtisGuoPTilde T_tilde ξ` is always positive semidefinite. -/
theorem posSemidef_curtisGuoPTilde {m : ℕ} (T_tilde : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    (curtisGuoPTilde T_tilde ξ).PosSemidef := by
  rw [curtisGuoPTilde_def]
  have h1 : (T_tildeᵀ * T_tilde).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self T_tilde
  have h2 : (Matrix.vecMulVec ξ ξ).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star ξ
  exact h1.add h2

/-- `curtisGuoPTilde T_tilde ξ` is symmetric positive definite when
`ker T_tilde ∩ ker ξᵀ = {0}`, i.e., `∀ x ≠ 0, T_tilde *ᵥ x ≠ 0 ∨ ξ ⬝ᵥ x ≠ 0`
(`lmsd2.tex:937`). -/
theorem posDef_curtisGuoPTilde {m : ℕ} {T_tilde : Matrix (Fin m) (Fin m) ℝ} {ξ : Fin m → ℝ}
    (hker : ∀ x : Fin m → ℝ, x ≠ 0 → T_tilde *ᵥ x ≠ 0 ∨ ξ ⬝ᵥ x ≠ 0) :
    (curtisGuoPTilde T_tilde ξ).PosDef := by
  have hHerm : (curtisGuoPTilde T_tilde ξ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_curtisGuoPTilde T_tilde ξ)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have h1 : x ⬝ᵥ ((T_tildeᵀ * T_tilde) *ᵥ x) = (T_tilde *ᵥ x) ⬝ᵥ (T_tilde *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  have h2 : x ⬝ᵥ (Matrix.vecMulVec ξ ξ *ᵥ x) = (ξ ⬝ᵥ x) * (ξ ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum : star x ⬝ᵥ (curtisGuoPTilde T_tilde ξ *ᵥ x) =
      (T_tilde *ᵥ x) ⬝ᵥ (T_tilde *ᵥ x) + (ξ ⬝ᵥ x) * (ξ ⬝ᵥ x) := by
    rw [star_trivial, curtisGuoPTilde_def, Matrix.add_mulVec, dotProduct_add, h1, h2]
  rw [hsum]
  rcases hker x hx with hTx | hξx
  · have hpos : 0 < (T_tilde *ᵥ x) ⬝ᵥ (T_tilde *ᵥ x) :=
      dotProduct_self_star_pos_iff.mpr hTx
    linarith [mul_self_nonneg (ξ ⬝ᵥ x)]
  · have hnonneg : 0 ≤ (T_tilde *ᵥ x) ⬝ᵥ (T_tilde *ᵥ x) := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg (T_tilde *ᵥ x)
    have hpos : 0 < (ξ ⬝ᵥ x) * (ξ ⬝ᵥ x) := mul_self_pos.mpr hξx
    linarith

/-- In particular, `curtisGuoPTilde T_tilde ξ` is symmetric positive definite whenever `T_tilde` is
invertible (`lmsd2.tex:937`). -/
theorem posDef_curtisGuoPTilde_of_isUnit {m : ℕ} {T_tilde : Matrix (Fin m) (Fin m) ℝ}
    (hT : IsUnit T_tilde) (ξ : Fin m → ℝ) :
    (curtisGuoPTilde T_tilde ξ).PosDef :=
  posDef_curtisGuoPTilde fun _ hx ↦
    Or.inl fun h0 ↦ hx (Matrix.mulVec_injective_of_isUnit hT (by rw [h0, Matrix.mulVec_zero]))

/-- **Real spectrum of Curtis–Guo harmonic matrix (`lmsd2.tex:937`)**: whenever `P_tilde` is SPD
and `T_tilde` is symmetric, `P_tilde⁻¹ * T_tilde` is similar to the symmetric matrix
`(CFC.sqrt P_tilde)⁻¹ * T_tilde * (CFC.sqrt P_tilde)⁻¹`, hence has real eigenvalues. -/
theorem curtisGuo_real_spectrum {m : ℕ} {P_tilde T_tilde : Matrix (Fin m) (Fin m) ℝ}
    (hP : P_tilde.PosDef) (hT : T_tilde.IsSymm) :
    let W_tilde : Matrix (Fin m) (Fin m) ℝ :=
      (CFC.sqrt P_tilde)⁻¹ * T_tilde * (CFC.sqrt P_tilde)⁻¹
    ∃ hW_tilde : W_tilde.IsHermitian,
      W_tilde.IsSymm ∧
      P_tilde⁻¹ * T_tilde = (CFC.sqrt P_tilde)⁻¹ * W_tilde * CFC.sqrt P_tilde ∧
      spectrum ℝ (P_tilde⁻¹ * T_tilde) = spectrum ℝ W_tilde ∧
      spectrum ℝ W_tilde = Set.range hW_tilde.eigenvaluesInc :=
  Matrix.spectrum_inv_mul_eq_range_eigenvaluesInc hP hT

/-- Real spectrum specialization to `P_tilde = curtisGuoPTilde T_tilde ξ` when `T_tilde` is
symmetric and `∀ x ≠ 0, T_tilde *ᵥ x ≠ 0 ∨ ξ ⬝ᵥ x ≠ 0`. -/
theorem curtisGuoPTilde_real_spectrum {m : ℕ} {T_tilde : Matrix (Fin m) (Fin m) ℝ} {ξ : Fin m → ℝ}
    (hT : T_tilde.IsSymm) (hker : ∀ x : Fin m → ℝ, x ≠ 0 → T_tilde *ᵥ x ≠ 0 ∨ ξ ⬝ᵥ x ≠ 0) :
    let P_tilde := curtisGuoPTilde T_tilde ξ
    let W_tilde : Matrix (Fin m) (Fin m) ℝ :=
      (CFC.sqrt P_tilde)⁻¹ * T_tilde * (CFC.sqrt P_tilde)⁻¹
    ∃ hW_tilde : W_tilde.IsHermitian,
      W_tilde.IsSymm ∧
      P_tilde⁻¹ * T_tilde = (CFC.sqrt P_tilde)⁻¹ * W_tilde * CFC.sqrt P_tilde ∧
      spectrum ℝ (P_tilde⁻¹ * T_tilde) = spectrum ℝ W_tilde ∧
      spectrum ℝ W_tilde = Set.range hW_tilde.eigenvaluesInc :=
  curtisGuo_real_spectrum (posDef_curtisGuoPTilde hker) hT

/-- Sharpness witness for `posDef_curtisGuoPTilde`: `T_tilde = diagonal ![1, 0]` is singular
(`¬ IsUnit T_tilde`), yet with `ξ = ![0, 1]` the kernel intersection condition holds and
`curtisGuoPTilde T_tilde ξ = 1` is symmetric positive definite with real spectrum of
`P_tilde⁻¹ * T_tilde`. -/
theorem curtisGuoPTilde_singular_posDef_witness :
    let T_tilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let ξ : Fin 2 → ℝ := ![0, 1]
    T_tilde.IsSymm ∧ ¬ IsUnit T_tilde ∧
      (∀ x : Fin 2 → ℝ, x ≠ 0 → T_tilde *ᵥ x ≠ 0 ∨ ξ ⬝ᵥ x ≠ 0) ∧
      (curtisGuoPTilde T_tilde ξ).PosDef ∧
      curtisGuoPTilde T_tilde ξ = 1 := by
  dsimp only
  let T_tilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let ξ : Fin 2 → ℝ := ![0, 1]
  have hT : T_tilde.IsSymm := Matrix.diagonal_transpose _
  have hnotUnit : ¬ IsUnit T_tilde := by
    intro hu
    have hdet : T_tilde.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det T_tilde).mp hu)
    simp [T_tilde, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  have hker : ∀ x : Fin 2 → ℝ, x ≠ 0 → T_tilde *ᵥ x ≠ 0 ∨ ξ ⬝ᵥ x ≠ 0 := by
    intro x hx
    by_cases hx0 : x 0 = 0
    · right
      have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      simpa [ξ, dotProduct, Fin.sum_univ_two] using hx1
    · left
      intro hmul
      have h0 := congr_fun hmul 0
      simp only [T_tilde, Matrix.mulVec_diagonal, Matrix.cons_val_zero, one_mul,
        Pi.zero_apply] at h0
      exact hx0 h0
  have hPeq : curtisGuoPTilde T_tilde ξ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [curtisGuoPTilde_def, T_tilde, ξ]
  exact ⟨hT, hnotUnit, hker, posDef_curtisGuoPTilde hker, hPeq⟩

end Papers.arxiv_2308_15145
