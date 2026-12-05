module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v1,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.PosSemidefProjection
import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Coarse-Grained Linear SDE Matrix Infrastructure and Statistical Observables

Matrix-analytic infrastructure and statistical observable definitions for linear overdamped
Langevin SDEs `dq_t = -A q_t dt + √(2 β⁻¹) dw_t` with symmetric positive definite drift
`A : Matrix ι ι ℝ` projected along an orthonormal-row coarse-graining map `Φ : Matrix κ ι ℝ`
(`Φ * Φᵀ = 1`), over arbitrary finite index types over `ℝ` under standard Lean axioms.

## Main declarations

- `HasOrthonormalRows`, `mul_transpose_eq_one_comp`, `isSymm_conj`, `posSemidef_conj`,
  `posDef_conj_of_mul_transpose_eq_one`, `transpose_mul_self_idempotent`, `cgNormalize`,
  `posDef_mul_transpose_iff_mulVec_transpose_injective`, `cgNormalize_mul_transpose_self`,
  `transpose_cgNormalize_mul_cgNormalize`, `IsOrthogonalComplementRows`,
  `exists_orthogonalComplementRows`, `exists_orthogonalComplementRows_fintype`.
- `cgDirectDrift`, `cgOrthDrift`, `cgCoupling`, `cgEffectiveDrift`, `cgRescaling`,
  `cgEffectiveDrift_eq_schur`, `cgInvSq_eq`, `cgRescaling_eq_block`, `inv_cgRescaling_eq_block`,
  `cgEffectiveDrift_le_cgDirectDrift`, `cgRescaling_le_one`, `posDef_one_sub_cgRescaling_iff`.
- `exp_mul_eq_mul_exp_of_mul_eq`, `exp_smul_mul_comm_eq`, `posDef_exp_smul_mul_inv_eq`,
  `exp_smul_mul_exp_smul_eq`, `posSemidef_frobenius_norm_le_of_le`.
- `cgAutocovFull`, `cgAutocovApp1`, `cgAutocovApp2`, `cgMSDFullZero`, `cgMSDApp1`, `cgMSDApp2`.

## Source correspondence

Corresponds to `LinearCG_MMS_accepted.tex`:
- Section 2.2, `\eqref{matrix_Phi}`, `\eqref{eq:SubmatrixDefns}`: `HasOrthonormalRows`,
  `cgNormalize`, `IsOrthogonalComplementRows`, `cgDirectDrift`, `cgOrthDrift`, `cgCoupling`.
- Sections 3.2 and 4.1, `\eqref{eq:EffectiveMatrixDefns}`, `\eqref{eq:SchurInverse}`:
  `cgEffectiveDrift`, `cgRescaling`, `cgEffectiveDrift_eq_schur`, `cgInvSq_eq`,
  `cgRescaling_eq_block`, `cgEffectiveDrift_le_cgDirectDrift`, `cgRescaling_le_one`.
- Sections 4.3 and 4.4, `\eqref{covLag_full}`, `\eqref{covLag_App1}`, `\eqref{covLag_App2}`,
  Table 1: `exp_smul_mul_exp_smul_eq`, `cgAutocov*`, `cgMSD*`.
- Appendix `\label{sec:coarseningproof}`: `posSemidef_frobenius_norm_le_of_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_06535
open Matrix
open scoped MatrixOrder

/-! ### 1. Orthonormal-Row Coarse-Graining Maps, Normalization, and Orthogonal Complements -/

section OrthonormalRows

private lemma posDef_isSymm {κ : Type*} {M : Matrix κ κ ℝ} (hM : M.PosDef) : M.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.isHermitian
private lemma posDef_isUnit_det {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
private lemma posDef_vecMul_injective {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) : Function.Injective M.vecMul := by
  have hfun : M.vecMul = M.mulVec := by
    ext x i; rw [← Matrix.mulVec_transpose, (posDef_isSymm hM).eq]
  exact hfun ▸ hM.mulVec_injective
private lemma posDef_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) : (M ^ 2).PosDef := by
  rw [sq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, (posDef_isSymm hM).eq] using
    Matrix.PosDef.mul_conjTranspose_self M (posDef_vecMul_injective hM)

/-- Predicate expressing that `Φ : Matrix κ ι ℝ` has orthonormal rows (`Φ * Φᵀ = 1`). -/
def HasOrthonormalRows {ι κ : Type*} [Fintype ι] [DecidableEq κ] (Φ : Matrix κ ι ℝ) : Prop :=
  Φ * Φᵀ = 1
/-- Definitional expansion of `HasOrthonormalRows`. -/
theorem hasOrthonormalRows_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (Φ : Matrix κ ι ℝ) :
    HasOrthonormalRows Φ = (Φ * Φᵀ = 1) := by rfl
/-- Characterization of `HasOrthonormalRows` as `Φ * Φᵀ = 1`. -/
@[simp] theorem hasOrthonormalRows_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {Φ : Matrix κ ι ℝ} : HasOrthonormalRows Φ ↔ Φ * Φᵀ = 1 := Iff.rfl
/-- Composition of orthonormal-row coarse-graining maps preserves orthonormal rows. -/
theorem mul_transpose_eq_one_comp {ι κ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq ν] {X : Matrix ν κ ℝ} {Φ : Matrix κ ι ℝ}
    (hX : X * Xᵀ = 1) (hΦ : Φ * Φᵀ = 1) : (X * Φ) * (X * Φ)ᵀ = 1 := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X Φ Φᵀ, hΦ, Matrix.mul_one, hX]
/-- Congruence `Φ * A * Φᵀ` preserves symmetry for any matrix `Φ`. -/
theorem isSymm_conj {ι κ : Type*} [Fintype ι] (Φ : Matrix κ ι ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : (Φ * A * Φᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]
/-- Congruence `Φ * A * Φᵀ` preserves positive semidefiniteness for any matrix `Φ`. -/
theorem posSemidef_conj {ι κ : Type*} [Fintype ι] [Finite κ] (Φ : Matrix κ ι ℝ)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : (Φ * A * Φᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same Φ
/-- Row Gram matrix `Φ₀ * Φ₀ᵀ` is positive definite if and only if `Φ₀ᵀ.mulVec` is injective. -/
theorem posDef_mul_transpose_iff_mulVec_transpose_injective {ι κ : Type*} [Fintype ι]
    [Fintype κ] (Φ₀ : Matrix κ ι ℝ) : (Φ₀ * Φ₀ᵀ).PosDef ↔ Function.Injective Φ₀ᵀ.mulVec := by
  have hpsd : (Φ₀ * Φ₀ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Φ₀
  rw [hpsd.posDef_iff_mulVec_injective]
  refine ⟨fun hinj x y hxy ↦ hinj ?_, fun hinj ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  · refine (injective_iff_map_eq_zero (Φ₀ * Φ₀ᵀ).mulVecLin).mpr fun x hx ↦ ?_
    rw [Matrix.mulVecLin_apply] at hx
    have hsq : (Φ₀ᵀ *ᵥ x) ⬝ᵥ (Φ₀ᵀ *ᵥ x) = 0 := by
      calc (Φ₀ᵀ *ᵥ x) ⬝ᵥ (Φ₀ᵀ *ᵥ x)
          = (x ᵥ* Φ₀) ⬝ᵥ (Φ₀ᵀ *ᵥ x) := by conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
        _ = x ⬝ᵥ (Φ₀ *ᵥ (Φ₀ᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x Φ₀ (Φ₀ᵀ *ᵥ x)).symm
        _ = 0 := by rw [Matrix.mulVec_mulVec, hx, dotProduct_zero]
    exact (injective_iff_map_eq_zero Φ₀ᵀ.mulVecLin).mp hinj x
      (by rw [Matrix.mulVecLin_apply]; exact dotProduct_self_eq_zero.mp hsq)

section FintypeDecidableRows
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- If `Φ` has orthonormal rows, then right matrix-vector multiplication by `Φᵀ` is injective. -/
theorem mulVec_transpose_injective_of_mul_transpose_eq_one {Φ : Matrix κ ι ℝ}
    (hΦ : Φ * Φᵀ = 1) : Function.Injective Φᵀ.mulVec := fun x y hxy ↦ by
  have h1 : (Φ * Φᵀ) *ᵥ x = (Φ * Φᵀ) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa only [hΦ, Matrix.one_mulVec] using h1
/-- If `Φ` has orthonormal rows, left vector-matrix multiplication `vecMul Φ` is injective. -/
theorem vecMul_injective_of_mul_transpose_eq_one {Φ : Matrix κ ι ℝ}
    (hΦ : Φ * Φᵀ = 1) : Function.Injective Φ.vecMul := by
  have hfun : Φ.vecMul = Φᵀ.mulVec := by ext x i; exact (Matrix.mulVec_transpose Φ x).symm ▸ rfl
  exact hfun ▸ mulVec_transpose_injective_of_mul_transpose_eq_one hΦ
/-- An orthonormal-row matrix `Φ : Matrix κ ι ℝ` satisfies `Fintype.card κ ≤ Fintype.card ι`. -/
theorem card_le_of_mul_transpose_eq_one {Φ : Matrix κ ι ℝ}
    (hΦ : Φ * Φᵀ = 1) : Fintype.card κ ≤ Fintype.card ι := by
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective
    (f := Φᵀ.mulVecLin) (mulVec_transpose_injective_of_mul_transpose_eq_one hΦ)
/-- For an orthonormal-row matrix `Φ`, the orthogonal projector `Φᵀ * Φ` is idempotent. -/
theorem transpose_mul_self_idempotent {Φ : Matrix κ ι ℝ}
    (hΦ : Φ * Φᵀ = 1) : (Φᵀ * Φ) * (Φᵀ * Φ) = Φᵀ * Φ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ Φᵀ Φ, hΦ, Matrix.one_mul]
/-- Row-orthonormalizing normalization `(CFC.sqrt (Φ₀ * Φ₀ᵀ))⁻¹ * Φ₀` of `Φ₀ : Matrix κ ι ℝ`. -/
def cgNormalize (Φ₀ : Matrix κ ι ℝ) : Matrix κ ι ℝ := (CFC.sqrt (Φ₀ * Φ₀ᵀ))⁻¹ * Φ₀
/-- Definitional expansion of `cgNormalize`. -/
theorem cgNormalize_def (Φ₀ : Matrix κ ι ℝ) :
    cgNormalize Φ₀ = (CFC.sqrt (Φ₀ * Φ₀ᵀ))⁻¹ * Φ₀ := by rfl
/-- If `Φ₀ * Φ₀ᵀ` is positive definite, then `cgNormalize Φ₀` has orthonormal rows. -/
theorem cgNormalize_mul_transpose_self {Φ₀ : Matrix κ ι ℝ} (hΦ : (Φ₀ * Φ₀ᵀ).PosDef) :
    cgNormalize Φ₀ * (cgNormalize Φ₀)ᵀ = 1 := by
  set S := Φ₀ * Φ₀ᵀ; set R := CFC.sqrt S
  have hRpd : R.PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).posDef_iff_isUnit.mpr
      (hΦ.isStrictlyPositive.isUnit_cfcSqrt S)
  have hRunit : IsUnit R.det := posDef_isUnit_det hRpd
  have hRinv : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, (posDef_isSymm hRpd).eq]
  have hRR : Φ₀ * Φ₀ᵀ = R * R := (CFC.sqrt_mul_sqrt_self S hΦ.posSemidef.nonneg).symm
  rw [cgNormalize_def, Matrix.transpose_mul, hRinv]
  calc (R⁻¹ * Φ₀) * (Φ₀ᵀ * R⁻¹) = (R⁻¹ * R) * (R * R⁻¹) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Φ₀ Φ₀ᵀ R⁻¹, hRR, Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.nonsing_inv_mul R hRunit, Matrix.mul_nonsing_inv R hRunit, Matrix.one_mul]
/-- If `Φ₀ * Φ₀ᵀ` is positive definite, then `(cgNormalize Φ₀)ᵀ * cgNormalize Φ₀` equals the
orthogonal projector `Φ₀ᵀ * (Φ₀ * Φ₀ᵀ)⁻¹ * Φ₀` onto the row space of `Φ₀`. -/
theorem transpose_cgNormalize_mul_cgNormalize {Φ₀ : Matrix κ ι ℝ} (hΦ : (Φ₀ * Φ₀ᵀ).PosDef) :
    (cgNormalize Φ₀)ᵀ * cgNormalize Φ₀ = Φ₀ᵀ * (Φ₀ * Φ₀ᵀ)⁻¹ * Φ₀ := by
  set S := Φ₀ * Φ₀ᵀ; set R := CFC.sqrt S
  have hRsymm : Rᵀ = R := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hRinv : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRsymm]
  have hRinv_sq : R⁻¹ * R⁻¹ = S⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self S hΦ.posSemidef.nonneg, Matrix.mul_inv_rev]
  rw [cgNormalize_def, Matrix.transpose_mul, hRinv, Matrix.mul_assoc,
    ← Matrix.mul_assoc R⁻¹ R⁻¹ Φ₀, hRinv_sq, Matrix.mul_assoc]
end FintypeDecidableRows

/-- Congruence `Φ * A * Φᵀ` by an orthonormal-row matrix `Φ` preserves positive definiteness. -/
theorem posDef_conj_of_mul_transpose_eq_one {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    {Φ : Matrix κ ι ℝ} {A : Matrix ι ι ℝ} (hΦ : Φ * Φᵀ = 1) (hA : A.PosDef) :
    (Φ * A * Φᵀ).PosDef := by
  cases nonempty_fintype κ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.mul_mul_conjTranspose_same (vecMul_injective_of_mul_transpose_eq_one hΦ)

section OrthogonalComplement
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
/-- Predicate expressing that `Ψ : Matrix μ ι ℝ` is an orthonormal-row complement to `Φ`. -/
def IsOrthogonalComplementRows (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ) : Prop :=
  Φ * Φᵀ = 1 ∧ Ψ * Ψᵀ = 1 ∧ Φ * Ψᵀ = 0 ∧ Φᵀ * Φ + Ψᵀ * Ψ = 1
/-- Definitional expansion of `IsOrthogonalComplementRows`. -/
theorem isOrthogonalComplementRows_def (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ) :
    IsOrthogonalComplementRows Φ Ψ =
      (Φ * Φᵀ = 1 ∧ Ψ * Ψᵀ = 1 ∧ Φ * Ψᵀ = 0 ∧ Φᵀ * Φ + Ψᵀ * Ψ = 1) := by rfl
/-- Characterization of `IsOrthogonalComplementRows`. -/
@[simp] theorem isOrthogonalComplementRows_iff {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ} :
    IsOrthogonalComplementRows Φ Ψ ↔
      Φ * Φᵀ = 1 ∧ Ψ * Ψᵀ = 1 ∧ Φ * Ψᵀ = 0 ∧ Φᵀ * Φ + Ψᵀ * Ψ = 1 := Iff.rfl
/-- Symmetric row-orthogonality `Ψ * Φᵀ = 0` from `IsOrthogonalComplementRows Φ Ψ`. -/
theorem IsOrthogonalComplementRows.transpose_mul_eq_zero {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) : Ψ * Φᵀ = 0 := by
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
    congrArg Matrix.transpose (isOrthogonalComplementRows_iff.mp hΦΨ).2.2.1
/-- The stacked block matrix `U = Matrix.fromRows Φ Ψ` satisfies `U * Uᵀ = 1`. -/
theorem fromRows_mul_transpose_fromRows {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    Matrix.fromRows Φ Ψ * (Matrix.fromRows Φ Ψ)ᵀ = 1 := by
  obtain ⟨hΦ, hΨ, hΦΨ₀, _⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hΦ, hΦΨ₀,
    hΦΨ.transpose_mul_eq_zero, hΨ, Matrix.fromBlocks_one]
/-- The stacked block matrix `U = Matrix.fromRows Φ Ψ` satisfies `Uᵀ * U = 1`. -/
theorem transpose_fromRows_mul_fromRows {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    (Matrix.fromRows Φ Ψ)ᵀ * Matrix.fromRows Φ Ψ = 1 := by
  rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  exact (isOrthogonalComplementRows_iff.mp hΦΨ).2.2.2
end OrthogonalComplement

/-- Every orthonormal-row matrix `Φ : Matrix (Fin n) (Fin N) ℝ` admits an orthonormal-row
complement `Ψ : Matrix (Fin (N - n)) (Fin N) ℝ`. -/
theorem exists_orthogonalComplementRows {n N : ℕ} {Φ : Matrix (Fin n) (Fin N) ℝ}
    (hΦ : Φ * Φᵀ = 1) : ∃ Ψ : Matrix (Fin (N - n)) (Fin N) ℝ, IsOrthogonalComplementRows Φ Ψ := by
  have hle : n ≤ N := by simpa using card_le_of_mul_transpose_eq_one hΦ
  let e₁ : Fin n → Fin N := Fin.castLE hle
  obtain ⟨Q, hQ, hQsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq Φ
    (Fin.castLE_injective hle) (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΦ)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  have hQtQ : Qᵀ * Q = 1 := by
    have hdet1 : Q.det * Q.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hQ
    rw [← Matrix.inv_eq_right_inv hQ,
      Matrix.nonsing_inv_mul Q (IsUnit.of_mul_eq_one Q.det hdet1)]
  let e₂ : Fin (N - n) → Fin N := fun j ↦ ⟨n + j.1, by omega⟩
  have he₂ : Function.Injective e₂ := fun a b hab ↦ by
    simp only [e₂, Fin.mk.injEq] at hab; ext; omega
  have hΦ_eq : Φ = Q.submatrix e₁ (Equiv.refl _) := hQsub.symm
  refine ⟨Q.submatrix e₂ (Equiv.refl _), isOrthogonalComplementRows_iff.mpr ⟨hΦ, ?_, ?_, ?_⟩⟩
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hQ]
    ext i j; simp [Matrix.one_apply, he₂.eq_iff]
  · rw [hΦ_eq, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hQ]; ext i j
    have hne : e₁ i ≠ e₂ j := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [e₁, e₂, Fin.val_castLE] at hv; omega
    simp [hne]
  · let σ : Fin n ⊕ Fin (N - n) ≃ Fin N :=
      { toFun := Sum.elim e₁ e₂
        invFun := fun r ↦ if hr : r.1 < n then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - n, by omega⟩
        left_inv := fun s ↦ by rcases s with i | j <;> simp [e₁, e₂]
        right_inv := fun r ↦ by
          by_cases hr : r.1 < n <;> [ (ext; simp [hr, e₁]);
            (ext; simp only [hr, ↓reduceDIte, Sum.elim_inr, e₂]; omega) ] }
    have hU : Matrix.fromRows Φ (Q.submatrix e₂ (Equiv.refl _)) =
        Q.submatrix σ (Equiv.refl _) := by ext (i | j) k <;> simp [hΦ_eq, σ]
    rw [← Matrix.fromCols_mul_fromRows, ← Matrix.transpose_fromRows, hU,
      Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hQtQ]; ext; rfl
/-- Every orthonormal-row matrix `Φ : Matrix κ ι ℝ` over arbitrary finite index types admits an
orthonormal-row complement `Ψ : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι ℝ`. -/
theorem exists_orthogonalComplementRows_fintype {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) :
    ∃ Ψ : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι ℝ, IsOrthogonalComplementRows Φ Ψ := by
  let eκ := Fintype.equivFin κ; let eι := Fintype.equivFin ι
  let Φ' := Φ.submatrix eκ.symm eι.symm
  have hΦ' : Φ' * Φ'ᵀ = 1 := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hΦ]
    ext i j; simp [Matrix.one_apply, eκ.symm.injective.eq_iff]
  obtain ⟨Ψ', hΦΨ'⟩ := exists_orthogonalComplementRows hΦ'
  obtain ⟨_, hΨ', hΦΨ'₀, hΦΨ'₁⟩ := isOrthogonalComplementRows_iff.mp hΦΨ'
  have hΦ_sub : Φ = Φ'.submatrix eκ eι := by ext i l; simp [Φ']
  refine ⟨Ψ'.submatrix (Equiv.refl _) eι, isOrthogonalComplementRows_iff.mpr ⟨hΦ, ?_, ?_, ?_⟩⟩
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hΨ']; ext; rfl
  · rw [hΦ_sub, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hΦΨ'₀]; ext; rfl
  · have h1 : Φᵀ * Φ = (Φ'ᵀ * Φ').submatrix eι eι := by
      conv_lhs => rw [hΦ_sub]
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    have h2 : (Ψ'.submatrix (Equiv.refl _) eι)ᵀ * Ψ'.submatrix (Equiv.refl _) eι =
        (Ψ'ᵀ * Ψ').submatrix eι eι := by
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    rw [h1, h2]; ext l₁ l₂
    simpa [Matrix.one_apply, eι.injective.eq_iff] using congrFun (congrFun hΦΨ'₁ (eι l₁)) (eι l₂)
end OrthonormalRows

/-! ### 2. Submatrix Definitions, Effective Matrices, Schur Identities, and Loewner Bounds -/

section SubmatrixEffective
section RawBlocks
variable {ι κ μ : Type*} [Fintype ι]
/-- Direct projected drift `A₀ = Φ * A * Φᵀ` of `A : Matrix ι ι ℝ` along `Φ : Matrix κ ι ℝ`. -/
def cgDirectDrift (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Matrix κ κ ℝ := Φ * A * Φᵀ
/-- Definitional expansion of `cgDirectDrift`. -/
theorem cgDirectDrift_def (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgDirectDrift A Φ = Φ * A * Φᵀ := by rfl
/-- Entrywise evaluation of `cgDirectDrift`. -/
@[simp] theorem cgDirectDrift_apply (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (i j : κ) :
    cgDirectDrift A Φ i j = (Φ * A * Φᵀ) i j := by rfl
/-- Orthogonal-complement drift `A₁ = Ψ * A * Ψᵀ` of `A : Matrix ι ι ℝ` along `Ψ`. -/
def cgOrthDrift (A : Matrix ι ι ℝ) (Ψ : Matrix μ ι ℝ) : Matrix μ μ ℝ := Ψ * A * Ψᵀ
/-- Definitional expansion of `cgOrthDrift`. -/
theorem cgOrthDrift_def (A : Matrix ι ι ℝ) (Ψ : Matrix μ ι ℝ) :
    cgOrthDrift A Ψ = Ψ * A * Ψᵀ := by rfl
/-- Cross-coupling block `α = Φ * A * Ψᵀ` between coarse-grained and eliminated coordinates. -/
def cgCoupling (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ) : Matrix κ μ ℝ :=
  Φ * A * Ψᵀ
/-- Definitional expansion of `cgCoupling`. -/
theorem cgCoupling_def (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ) :
    cgCoupling A Φ Ψ = Φ * A * Ψᵀ := by rfl
/-- Symmetry of the direct projected drift `cgDirectDrift A Φ` whenever `A` is symmetric. -/
theorem isSymm_cgDirectDrift (Φ : Matrix κ ι ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (cgDirectDrift A Φ).IsSymm := cgDirectDrift_def A Φ ▸ isSymm_conj Φ hA
/-- Positive definiteness of `cgDirectDrift A Φ` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem posDef_cgDirectDrift [Finite κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) : (cgDirectDrift A Φ).PosDef :=
  cgDirectDrift_def A Φ ▸ posDef_conj_of_mul_transpose_eq_one hΦ hA
/-- Symmetry of the orthogonal-complement drift `cgOrthDrift A Ψ` whenever `A` is symmetric. -/
theorem isSymm_cgOrthDrift (Ψ : Matrix μ ι ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (cgOrthDrift A Ψ).IsSymm := cgOrthDrift_def A Ψ ▸ isSymm_conj Ψ hA
/-- Positive definiteness of `cgOrthDrift A Ψ` when `A.PosDef` and `Ψ * Ψᵀ = 1`. -/
theorem posDef_cgOrthDrift [Finite μ] [DecidableEq μ] {A : Matrix ι ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΨ : Ψ * Ψᵀ = 1) : (cgOrthDrift A Ψ).PosDef :=
  cgOrthDrift_def A Ψ ▸ posDef_conj_of_mul_transpose_eq_one hΨ hA
/-- Block decomposition of `U * A * Uᵀ` for `U = Matrix.fromRows Φ Ψ` and symmetric `A`. -/
theorem fromRows_mul_mul_transpose_fromRows (Φ : Matrix κ ι ℝ) (Ψ : Matrix μ ι ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Matrix.fromRows Φ Ψ * A * (Matrix.fromRows Φ Ψ)ᵀ =
      Matrix.fromBlocks (cgDirectDrift A Φ) (cgCoupling A Φ Ψ)
        (cgCoupling A Φ Ψ)ᵀ (cgOrthDrift A Ψ) := by
  have htr : Ψ * A * Φᵀ = (cgCoupling A Φ Ψ)ᵀ := by
    rw [cgCoupling_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols,
    ← cgDirectDrift_def, ← cgCoupling_def, ← cgOrthDrift_def, htr]
end RawBlocks

section EffectiveProps
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Intrinsic effective drift `B = (Φ * A⁻¹ * Φᵀ)⁻¹` for Markovian coarse-grained dynamics. -/
def cgEffectiveDrift (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Matrix κ κ ℝ := (Φ * A⁻¹ * Φᵀ)⁻¹
/-- Definitional expansion of `cgEffectiveDrift`. -/
theorem cgEffectiveDrift_def (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgEffectiveDrift A Φ = (Φ * A⁻¹ * Φᵀ)⁻¹ := by rfl
/-- Intrinsic rescaling `C = (B * (Φ * (A⁻¹ ^ 2) * Φᵀ) * B)⁻¹` for `B = cgEffectiveDrift A Φ`. -/
def cgRescaling (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : Matrix κ κ ℝ :=
  (cgEffectiveDrift A Φ * (Φ * (A⁻¹ ^ 2) * Φᵀ) * cgEffectiveDrift A Φ)⁻¹
/-- Definitional expansion of `cgRescaling`. -/
theorem cgRescaling_def (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgRescaling A Φ =
      (cgEffectiveDrift A Φ * (Φ * (A⁻¹ ^ 2) * Φᵀ) * cgEffectiveDrift A Φ)⁻¹ := by rfl
/-- Symmetry of `cgEffectiveDrift A Φ` whenever `A` is symmetric. -/
theorem isSymm_cgEffectiveDrift (Φ : Matrix κ ι ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (cgEffectiveDrift A Φ).IsSymm := by
  rw [cgEffectiveDrift_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv]
  exact congrArg Inv.inv (isSymm_conj Φ hA.inv).eq
/-- Inverse formula `(cgEffectiveDrift A Φ)⁻¹ = Φ * A⁻¹ * Φᵀ` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem inv_cgEffectiveDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) : (cgEffectiveDrift A Φ)⁻¹ = Φ * A⁻¹ * Φᵀ := by
  have hpd : (Φ * A⁻¹ * Φᵀ).PosDef := posDef_conj_of_mul_transpose_eq_one hΦ hA.inv
  rw [cgEffectiveDrift_def, Matrix.nonsing_inv_nonsing_inv _ (posDef_isUnit_det hpd)]
/-- Positive definiteness of `cgEffectiveDrift A Φ` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem posDef_cgEffectiveDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) : (cgEffectiveDrift A Φ).PosDef :=
  cgEffectiveDrift_def A Φ ▸ (posDef_conj_of_mul_transpose_eq_one hΦ hA.inv).inv
/-- Symmetry of `cgRescaling A Φ` whenever `A` is symmetric. -/
theorem isSymm_cgRescaling (Φ : Matrix κ ι ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (cgRescaling A Φ).IsSymm := by
  have hB : (cgEffectiveDrift A Φ)ᵀ = cgEffectiveDrift A Φ := (isSymm_cgEffectiveDrift Φ hA).eq
  have hsq : (A⁻¹ ^ 2).IsSymm := by rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hA.inv.eq]
  rw [cgRescaling_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv]
  congr 1; rw [Matrix.transpose_mul, Matrix.transpose_mul, hB, (isSymm_conj Φ hsq).eq,
    ← Matrix.mul_assoc]
/-- Positive definiteness of `cgRescaling A Φ` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem posDef_cgRescaling {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) : (cgRescaling A Φ).PosDef := by
  have hmid : (Φ * (A⁻¹ ^ 2) * Φᵀ).PosDef :=
    posDef_conj_of_mul_transpose_eq_one hΦ (posDef_sq hA.inv)
  have hB : (cgEffectiveDrift A Φ).PosDef := posDef_cgEffectiveDrift hA hΦ
  have hconj : (cgEffectiveDrift A Φ * (Φ * (A⁻¹ ^ 2) * Φᵀ) * cgEffectiveDrift A Φ).PosDef := by
    nth_rw 2 [← (posDef_isSymm hB).eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hmid.mul_mul_conjTranspose_same (posDef_vecMul_injective hB)
  exact cgRescaling_def A Φ ▸ hconj.inv

end EffectiveProps

section SchurBlock
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

private lemma schur_block_relations {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    cgDirectDrift A Φ * (Φ * A⁻¹ * Φᵀ) + cgCoupling A Φ Ψ * (Ψ * A⁻¹ * Φᵀ) = 1 ∧
      Ψ * A⁻¹ * Φᵀ = -((cgOrthDrift A Ψ)⁻¹ * (cgCoupling A Φ Ψ)ᵀ * (Φ * A⁻¹ * Φᵀ)) := by
  obtain ⟨hΦ, hΨ, _, hpart⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  have hAdet : IsUnit A.det := posDef_isUnit_det hA
  have h11 : cgDirectDrift A Φ * (Φ * A⁻¹ * Φᵀ) + cgCoupling A Φ Ψ * (Ψ * A⁻¹ * Φᵀ) = 1 := by
    calc _ = Φ * A * (Φᵀ * Φ + Ψᵀ * Ψ) * A⁻¹ * Φᵀ := by
          rw [cgDirectDrift_def, cgCoupling_def]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hpart, Matrix.mul_one, Matrix.mul_assoc Φ A A⁻¹,
          Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one, hΦ]
  have h21 : (cgCoupling A Φ Ψ)ᵀ * (Φ * A⁻¹ * Φᵀ) + cgOrthDrift A Ψ * (Ψ * A⁻¹ * Φᵀ) = 0 := by
    have htr : (cgCoupling A Φ Ψ)ᵀ = Ψ * A * Φᵀ := by
      rw [cgCoupling_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (posDef_isSymm hA).eq, Matrix.mul_assoc]
    calc _ = Ψ * A * (Φᵀ * Φ + Ψᵀ * Ψ) * A⁻¹ * Φᵀ := by
          rw [htr, cgOrthDrift_def]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hpart, Matrix.mul_one, Matrix.mul_assoc Ψ A A⁻¹,
          Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one, hΦΨ.transpose_mul_eq_zero]
  have hA₁det : IsUnit (cgOrthDrift A Ψ).det := posDef_isUnit_det (posDef_cgOrthDrift hA hΨ)
  refine ⟨h11, ?_⟩
  rw [← Matrix.one_mul (Ψ * A⁻¹ * Φᵀ), ← Matrix.nonsing_inv_mul _ hA₁det, Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_right h21, Matrix.mul_neg]; simp only [Matrix.mul_assoc]

/-- Schur complement formula `cgEffectiveDrift A Φ = A₀ - α * A₁⁻¹ * αᵀ`. -/
theorem cgEffectiveDrift_eq_schur {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    cgEffectiveDrift A Φ =
      cgDirectDrift A Φ - cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹ * (cgCoupling A Φ Ψ)ᵀ := by
  obtain ⟨h11, h21⟩ := schur_block_relations hA hΦΨ
  rw [cgEffectiveDrift_def]; refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.sub_mul, ← h11, h21, Matrix.mul_neg]; simp only [sub_eq_add_neg, Matrix.mul_assoc]
/-- Block expansion `Φ * (A⁻¹ ^ 2) * Φᵀ = B⁻¹ * (1 + α * (A₁⁻¹ ^ 2) * αᵀ) * B⁻¹`. -/
theorem cgInvSq_eq {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    Φ * (A⁻¹ ^ 2) * Φᵀ = (cgEffectiveDrift A Φ)⁻¹ *
      (1 + cgCoupling A Φ Ψ * ((cgOrthDrift A Ψ)⁻¹ ^ 2) * (cgCoupling A Φ Ψ)ᵀ) *
      (cgEffectiveDrift A Φ)⁻¹ := by
  let B := cgEffectiveDrift A Φ; let α := cgCoupling A Φ Ψ; let A₁ := cgOrthDrift A Ψ
  obtain ⟨hΦ, _, _, hpart⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  have hAsymm : A.IsSymm := posDef_isSymm hA
  have h11 : Φ * A⁻¹ * Φᵀ = B⁻¹ := (inv_cgEffectiveDrift hA hΦ).symm
  have h21 : Ψ * A⁻¹ * Φᵀ = -(A₁⁻¹ * αᵀ * B⁻¹) := by rw [(schur_block_relations hA hΦΨ).2, h11]
  have h12 : Φ * A⁻¹ * Ψᵀ = -(B⁻¹ * α * A₁⁻¹) := by
    have ht := congrArg Matrix.transpose h21
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (posDef_isSymm hA.inv).eq, Matrix.mul_assoc, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_cgOrthDrift Ψ hAsymm).inv.eq,
      (isSymm_cgEffectiveDrift Φ hAsymm).inv.eq] at ht
    simpa only [Matrix.mul_assoc] using ht
  calc Φ * (A⁻¹ ^ 2) * Φᵀ = Φ * A⁻¹ * (1 : Matrix ι ι ℝ) * A⁻¹ * Φᵀ := by
          rw [sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Φ * A⁻¹ * Φᵀ) * (Φ * A⁻¹ * Φᵀ) + (Φ * A⁻¹ * Ψᵀ) * (Ψ * A⁻¹ * Φᵀ) := by
          rw [← hpart]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = B⁻¹ * (1 + α * (A₁⁻¹ ^ 2) * αᵀ) * B⁻¹ := by
          rw [h11, h12, h21, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sq]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
/-- Block formula `cgRescaling A Φ = (1 + α * (A₁⁻¹ ^ 2) * αᵀ)⁻¹`. -/
theorem cgRescaling_eq_block {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    cgRescaling A Φ =
      (1 + cgCoupling A Φ Ψ * ((cgOrthDrift A Ψ)⁻¹ ^ 2) * (cgCoupling A Φ Ψ)ᵀ)⁻¹ := by
  let B := cgEffectiveDrift A Φ
  let K := 1 + cgCoupling A Φ Ψ * ((cgOrthDrift A Ψ)⁻¹ ^ 2) * (cgCoupling A Φ Ψ)ᵀ
  have hBdet : IsUnit B.det :=
    posDef_isUnit_det (posDef_cgEffectiveDrift hA (isOrthogonalComplementRows_iff.mp hΦΨ).1)
  rw [cgRescaling_def, cgInvSq_eq hA hΦΨ]; congr 1
  calc B * (B⁻¹ * K * B⁻¹) * B = (B * B⁻¹) * K * (B⁻¹ * B) := by simp only [Matrix.mul_assoc]
    _ = K := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.nonsing_inv_mul B hBdet,
        Matrix.one_mul, Matrix.mul_one]
/-- Inverse block formula `(cgRescaling A Φ)⁻¹ = 1 + α * (A₁⁻¹ ^ 2) * αᵀ`. -/
theorem inv_cgRescaling_eq_block {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    (cgRescaling A Φ)⁻¹ =
      1 + cgCoupling A Φ Ψ * ((cgOrthDrift A Ψ)⁻¹ ^ 2) * (cgCoupling A Φ Ψ)ᵀ := by
  have hA₁ := posDef_cgOrthDrift hA (isOrthogonalComplementRows_iff.mp hΦΨ).2.1
  have hMpd : (1 + cgCoupling A Φ Ψ * ((cgOrthDrift A Ψ)⁻¹ ^ 2) * (cgCoupling A Φ Ψ)ᵀ).PosDef :=
    Matrix.PosDef.one.add_posSemidef
      (posSemidef_conj (cgCoupling A Φ Ψ) (posDef_sq hA₁.inv).posSemidef)
  rw [cgRescaling_eq_block hA hΦΨ]
  exact Matrix.nonsing_inv_nonsing_inv _ (posDef_isUnit_det hMpd)
end SchurBlock

section LoewnerBounds
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Loewner bound `cgEffectiveDrift A Φ ≤ cgDirectDrift A Φ` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem cgEffectiveDrift_le_cgDirectDrift {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) : cgEffectiveDrift A Φ ≤ cgDirectDrift A Φ := by
  obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  rw [Matrix.le_iff, cgEffectiveDrift_eq_schur hA hΦΨ, sub_sub_cancel]
  exact posSemidef_conj (cgCoupling A Φ Ψ)
    (posDef_cgOrthDrift hA (isOrthogonalComplementRows_iff.mp hΦΨ).2.1).inv.posSemidef
/-- Loewner upper bound `cgRescaling A Φ ≤ 1` when `A.PosDef` and `Φ * Φᵀ = 1`. -/
theorem cgRescaling_le_one {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) : cgRescaling A Φ ≤ 1 := by
  obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  rw [cgRescaling_eq_block hA hΦΨ]
  have hA₁ := posDef_cgOrthDrift hA (isOrthogonalComplementRows_iff.mp hΦΨ).2.1
  have hle : (1 : Matrix κ κ ℝ) ≤
      1 + cgCoupling A Φ Ψ * ((cgOrthDrift A Ψ)⁻¹ ^ 2) * (cgCoupling A Φ Ψ)ᵀ := by
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact posSemidef_conj (cgCoupling A Φ Ψ) (posDef_sq hA₁.inv).posSemidef
  simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv hle
/-- `1 - cgRescaling A Φ` is SPD iff `(cgCoupling A Φ Ψ)ᵀ.mulVec` is injective. -/
theorem posDef_one_sub_cgRescaling_iff {μ : Type*} [Fintype μ] [DecidableEq μ]
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ}
    (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    (1 - cgRescaling A Φ).PosDef ↔ Function.Injective (cgCoupling A Φ Ψ)ᵀ.mulVec := by
  let C := cgRescaling A Φ; let α := cgCoupling A Φ Ψ; let A₁ := cgOrthDrift A Ψ
  let M : Matrix κ κ ℝ := α * (A₁⁻¹ ^ 2) * αᵀ
  obtain ⟨hΦ, hΨ, _, _⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  have hCpd : C.PosDef := posDef_cgRescaling hA hΦ
  have hA₁inv2 : (A₁⁻¹ ^ 2).PosDef := posDef_sq (posDef_cgOrthDrift hA hΨ).inv
  have h1sub : 1 - C = C * M := by
    have hmul : C * (1 + M) = 1 :=
      inv_cgRescaling_eq_block hA hΦΨ ▸ Matrix.mul_nonsing_inv C (posDef_isUnit_det hCpd)
    rw [← hmul, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]
  rw [(Matrix.le_iff.mp (cgRescaling_le_one hA hΦ)).posDef_iff_mulVec_injective, h1sub]
  refine ⟨fun hinj ↦ (injective_iff_map_eq_zero αᵀ.mulVecLin).mpr fun x hx ↦ hinj ?_, fun hinj ↦
    (injective_iff_map_eq_zero (C * M).mulVecLin).mpr fun x hx ↦ ?_⟩
  · rw [Matrix.mulVecLin_apply] at hx
    simp only [M, Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hx]
  · rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hx
    have hMx : M *ᵥ x = 0 := hCpd.mulVec_injective (by simpa only [Matrix.mulVec_zero] using hx)
    have hsq : (αᵀ *ᵥ x) ⬝ᵥ ((A₁⁻¹ ^ 2) *ᵥ (αᵀ *ᵥ x)) = 0 := by
      have hquad : x ⬝ᵥ (α *ᵥ ((A₁⁻¹ ^ 2) *ᵥ (αᵀ *ᵥ x))) = 0 := by
        simpa only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_zero] using
          congrArg (x ⬝ᵥ ·) hMx
      calc (αᵀ *ᵥ x) ⬝ᵥ ((A₁⁻¹ ^ 2) *ᵥ (αᵀ *ᵥ x))
          = (x ᵥ* α) ⬝ᵥ ((A₁⁻¹ ^ 2) *ᵥ (αᵀ *ᵥ x)) := by
            conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
        _ = 0 := (Matrix.dotProduct_mulVec x α ((A₁⁻¹ ^ 2) *ᵥ (αᵀ *ᵥ x))).symm.trans hquad
    refine (injective_iff_map_eq_zero αᵀ.mulVecLin).mp hinj x ?_
    rw [Matrix.mulVecLin_apply]
    have h0 := hA₁inv2.posSemidef.dotProduct_mulVec_zero_iff (x := αᵀ *ᵥ x)
    rw [star_trivial, hsq] at h0
    exact hA₁inv2.mulVec_injective (by simpa only [Matrix.mulVec_zero] using h0.mp rfl)
end LoewnerBounds
end SubmatrixEffective

/-! ### 3. Exponential Intertwining and Frobenius-Norm Loewner Monotonicity -/

section ExponentialIntertwining
private lemma mul_pow_eq_pow_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Z : Matrix m n ℝ} {X : Matrix n n ℝ} {Y : Matrix m m ℝ}
    (h : Z * X = Y * Z) : ∀ k : ℕ, Z * X ^ k = Y ^ k * Z
  | 0 => by simp
  | k + 1 => by rw [pow_succ, ← Matrix.mul_assoc, mul_pow_eq_pow_mul h k, Matrix.mul_assoc, h,
      ← Matrix.mul_assoc, ← pow_succ]

/-- Rectangular matrix-exponential intertwining: `Z * X = Y * Z → Z * exp X = exp Y * Z`. -/
theorem exp_mul_eq_mul_exp_of_mul_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Z : Matrix m n ℝ} {X : Matrix n n ℝ} {Y : Matrix m m ℝ}
    (h : Z * X = Y * Z) : Z * NormedSpace.exp X = NormedSpace.exp Y * Z := by
  open scoped Matrix.Norms.L2Operator in
  have hsumX : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (X ^ k)) (NormedSpace.exp X) := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) X
  open scoped Matrix.Norms.L2Operator in
  have hsumY : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Y ^ k)) (NormedSpace.exp Y) := by
    let : NormedAlgebra ℚ (Matrix m m ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) Y
  let leftMul : Matrix n n ℝ →+ Matrix m n ℝ :=
    { toFun := fun M ↦ Z * M, map_zero' := Matrix.mul_zero Z, map_add' := Matrix.mul_add Z }
  let rightMul : Matrix m m ℝ →+ Matrix m n ℝ :=
    { toFun := fun M ↦ M * Z, map_zero' := Matrix.zero_mul Z,
      map_add' := fun M N ↦ Matrix.add_mul M N Z }
  have hL := hsumX.map leftMul (continuous_const.matrix_mul continuous_id)
  have hR := hsumY.map rightMul (continuous_id.matrix_mul continuous_const)
  have hterm : (⇑leftMul ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (X ^ k)) =
      (⇑rightMul ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Y ^ k)) := by
    funext k; change Z * ((k.factorial⁻¹ : ℚ) • (X ^ k)) = ((k.factorial⁻¹ : ℚ) • (Y ^ k)) * Z
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_pow_eq_pow_mul h k]
  rw [hterm] at hL; exact hL.unique hR

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Exponential intertwining `exp (t • (C * B)) * C = C * exp (t • (B * C))`. -/
theorem exp_smul_mul_comm_eq (B C : Matrix κ κ ℝ) (t : ℝ) :
    NormedSpace.exp (t • (C * B)) * C = C * NormedSpace.exp (t • (B * C)) := by
  refine (exp_mul_eq_mul_exp_of_mul_eq ?_).symm
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
/-- Exponential intertwining `exp (t • (C * B)) * B⁻¹ = B⁻¹ * exp (t • (B * C))` for SPD `B`. -/
theorem posDef_exp_smul_mul_inv_eq {B : Matrix κ κ ℝ} (hB : B.PosDef) (C : Matrix κ κ ℝ) (t : ℝ) :
    NormedSpace.exp (t • (C * B)) * B⁻¹ = B⁻¹ * NormedSpace.exp (t • (B * C)) := by
  have hBdet : IsUnit B.det := posDef_isUnit_det hB
  refine (exp_mul_eq_mul_exp_of_mul_eq ?_).symm
  calc B⁻¹ * (t • (B * C)) = t • ((B⁻¹ * B) * C) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = t • (C * (B * B⁻¹)) := by rw [Matrix.nonsing_inv_mul B hBdet,
        Matrix.mul_nonsing_inv B hBdet, Matrix.one_mul, Matrix.mul_one]
    _ = (t • (C * B)) * B⁻¹ := by rw [Matrix.smul_mul, Matrix.mul_assoc]
/-- Product identity `exp (t • (C * B)) * C * exp (t • (B * C)) = C * exp ((2 * t) • (B * C))`. -/
theorem exp_smul_mul_exp_smul_eq (B C : Matrix κ κ ℝ) (t : ℝ) :
    NormedSpace.exp (t • (C * B)) * C * NormedSpace.exp (t • (B * C)) =
      C * NormedSpace.exp ((2 * t) • (B * C)) := by
  open scoped Matrix.Norms.L2Operator in
  have hexp : NormedSpace.exp (t • (B * C)) * NormedSpace.exp (t • (B * C)) =
      NormedSpace.exp ((2 * t) • (B * C)) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • (B * C))), ← two_smul ℝ, smul_smul]
  rw [exp_smul_mul_comm_eq B C t, Matrix.mul_assoc, hexp]
end ExponentialIntertwining

section FrobeniusMonotonicity
open scoped Matrix.Norms.Frobenius InnerProductSpace
/-- Loewner monotonicity of the Frobenius norm: `M₁.PosSemidef → M₁ ≤ M₂ → ‖M₁‖ ≤ ‖M₂‖`. -/
theorem posSemidef_frobenius_norm_le_of_le {κ : Type*} [Fintype κ] {M₁ M₂ : Matrix κ κ ℝ}
    (hM₁ : M₁.PosSemidef) (hM₁₂ : M₁ ≤ M₂) : ‖M₁‖ ≤ ‖M₂‖ := by
  have hD : (M₂ - M₁).PosSemidef := Matrix.le_iff.mp hM₁₂
  have hinner : 0 ≤ ⟪M₁, M₂ - M₁⟫_ℝ := by
    simpa only [RCLike.re_to_real] using Matrix.PosSemidef.re_frobenius_inner_nonneg hM₁ hD
  have hsq : ‖M₁‖ ^ 2 ≤ ‖M₂‖ ^ 2 := by
    have hexp : ‖M₂‖ ^ 2 = ‖M₁‖ ^ 2 + 2 * ⟪M₁, M₂ - M₁⟫_ℝ + ‖M₂ - M₁‖ ^ 2 := by
      conv_lhs => rw [(add_sub_cancel M₁ M₂).symm]
      simpa only [RCLike.re_to_real] using norm_add_sq (𝕜 := ℝ) M₁ (M₂ - M₁)
    linarith [sq_nonneg ‖M₂ - M₁‖]
  exact le_of_sq_le_sq hsq (norm_nonneg M₂)
end FrobeniusMonotonicity

/-! ### 4. Equilibrium Autocovariance and Zero-Initial-Condition Mean-Squared Displacement -/

section Observables
/-- Equilibrium lag-time autocovariance `R(τ) = β⁻¹ • (Φ * A⁻¹ * exp(-τ • A) * Φᵀ)`. -/
def cgAutocovFull {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) : Matrix κ κ ℝ :=
  β⁻¹ • (Φ * A⁻¹ * NormedSpace.exp ((-τ) • A) * Φᵀ)
/-- Function-level definitional expansion of `cgAutocovFull`. -/
theorem cgAutocovFull_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgAutocovFull β A Φ = fun τ ↦ β⁻¹ • (Φ * A⁻¹ * NormedSpace.exp ((-τ) • A) * Φᵀ) := by rfl
/-- Lag-time evaluation of `cgAutocovFull`. -/
@[simp] theorem cgAutocovFull_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) :
    cgAutocovFull β A Φ τ = β⁻¹ • (Φ * A⁻¹ * NormedSpace.exp (-(τ • A)) * Φᵀ) := by
  rw [← neg_smul]; rfl
/-- Zero-initial-condition MSD `D(τ) = β⁻¹ * tr(Φ * A⁻¹ * (1 - exp(-(2 * τ) • A)) * Φᵀ)`. -/
def cgMSDFullZero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) : ℝ :=
  β⁻¹ * (Φ * A⁻¹ * (1 - NormedSpace.exp ((-(2 * τ)) • A)) * Φᵀ).trace
/-- Function-level definitional expansion of `cgMSDFullZero`. -/
theorem cgMSDFullZero_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgMSDFullZero β A Φ =
      fun τ ↦ β⁻¹ * (Φ * A⁻¹ * (1 - NormedSpace.exp ((-(2 * τ)) • A)) * Φᵀ).trace := by rfl
/-- Lag-time evaluation of `cgMSDFullZero`. -/
@[simp] theorem cgMSDFullZero_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) :
    cgMSDFullZero β A Φ τ =
      β⁻¹ * (Φ * A⁻¹ * (1 - NormedSpace.exp (-((2 * τ) • A))) * Φᵀ).trace := by
  rw [← neg_smul]; rfl

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Equilibrium lag-time autocovariance `R₁(τ) = β⁻¹ • (B⁻¹ * exp(-τ • B))`. -/
def cgAutocovApp1 (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) : Matrix κ κ ℝ :=
  β⁻¹ • ((cgEffectiveDrift A Φ)⁻¹ * NormedSpace.exp ((-τ) • cgEffectiveDrift A Φ))
/-- Function-level definitional expansion of `cgAutocovApp1`. -/
theorem cgAutocovApp1_def (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) : cgAutocovApp1 β A Φ =
    fun τ ↦ β⁻¹ • ((cgEffectiveDrift A Φ)⁻¹ * NormedSpace.exp ((-τ) • cgEffectiveDrift A Φ)) := by
  rfl
/-- Lag-time evaluation of `cgAutocovApp1`. -/
@[simp] theorem cgAutocovApp1_apply (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) :
    cgAutocovApp1 β A Φ τ =
      β⁻¹ • ((cgEffectiveDrift A Φ)⁻¹ * NormedSpace.exp (-(τ • cgEffectiveDrift A Φ))) := by
  rw [← neg_smul]; rfl
/-- Equilibrium lag-time autocovariance `R₂(τ) = β⁻¹ • (B⁻¹ * exp(-τ • (B * C)))`. -/
def cgAutocovApp2 (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) : Matrix κ κ ℝ :=
  β⁻¹ • ((cgEffectiveDrift A Φ)⁻¹ *
    NormedSpace.exp ((-τ) • (cgEffectiveDrift A Φ * cgRescaling A Φ)))
/-- Function-level definitional expansion of `cgAutocovApp2`. -/
theorem cgAutocovApp2_def (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgAutocovApp2 β A Φ = fun τ ↦ β⁻¹ • ((cgEffectiveDrift A Φ)⁻¹ *
      NormedSpace.exp ((-τ) • (cgEffectiveDrift A Φ * cgRescaling A Φ))) := by rfl
/-- Lag-time evaluation of `cgAutocovApp2`. -/
@[simp] theorem cgAutocovApp2_apply (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) :
    cgAutocovApp2 β A Φ τ = β⁻¹ • ((cgEffectiveDrift A Φ)⁻¹ *
      NormedSpace.exp (-(τ • (cgEffectiveDrift A Φ * cgRescaling A Φ)))) := by
  rw [← neg_smul]; rfl
/-- Zero-initial-condition MSD `D₁(τ) = β⁻¹ * tr(B⁻¹ * (1 - exp(-(2 * τ) • B)))`. -/
def cgMSDApp1 (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) : ℝ :=
  β⁻¹ * ((cgEffectiveDrift A Φ)⁻¹ *
    (1 - NormedSpace.exp ((-(2 * τ)) • cgEffectiveDrift A Φ))).trace
/-- Function-level definitional expansion of `cgMSDApp1`. -/
theorem cgMSDApp1_def (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgMSDApp1 β A Φ = fun τ ↦ β⁻¹ * ((cgEffectiveDrift A Φ)⁻¹ *
      (1 - NormedSpace.exp ((-(2 * τ)) • cgEffectiveDrift A Φ))).trace := by rfl
/-- Lag-time evaluation of `cgMSDApp1`. -/
@[simp] theorem cgMSDApp1_apply (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) :
    cgMSDApp1 β A Φ τ = β⁻¹ * ((cgEffectiveDrift A Φ)⁻¹ *
      (1 - NormedSpace.exp (-((2 * τ) • cgEffectiveDrift A Φ)))).trace := by rw [← neg_smul]; rfl
/-- Zero-initial-condition MSD `D₂(τ) = β⁻¹ * tr(B⁻¹ * (1 - exp(-(2 * τ) • (B * C))))`. -/
def cgMSDApp2 (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) : ℝ :=
  β⁻¹ * ((cgEffectiveDrift A Φ)⁻¹ *
    (1 - NormedSpace.exp ((-(2 * τ)) • (cgEffectiveDrift A Φ * cgRescaling A Φ)))).trace
/-- Function-level definitional expansion of `cgMSDApp2`. -/
theorem cgMSDApp2_def (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) :
    cgMSDApp2 β A Φ = fun τ ↦ β⁻¹ * ((cgEffectiveDrift A Φ)⁻¹ *
      (1 - NormedSpace.exp ((-(2 * τ)) • (cgEffectiveDrift A Φ * cgRescaling A Φ)))).trace := by
  rfl
/-- Lag-time evaluation of `cgMSDApp2`. -/
@[simp] theorem cgMSDApp2_apply (β : ℝ) (A : Matrix ι ι ℝ) (Φ : Matrix κ ι ℝ) (τ : ℝ) :
    cgMSDApp2 β A Φ τ = β⁻¹ * ((cgEffectiveDrift A Φ)⁻¹ *
      (1 - NormedSpace.exp (-((2 * τ) • (cgEffectiveDrift A Φ * cgRescaling A Φ))))).trace := by
  rw [← neg_smul]; rfl
end Observables

end Papers.arxiv_2302_06535
