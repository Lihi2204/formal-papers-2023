module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Correlation Matrices and Spectral `ℓ₂` Condition-Number Bounds

This module formalizes Definition `Def_corr_matrix` (`IsCorrelationMatrix`), bridges it to
`Matrix.IsStandardized` and `Matrix.elliptope`, and proves the spectral, Gershgorin, and trace-based
`ℓ₂` condition-number bounds (`Eq_eta_wrt_eigmax`, Eq. (393), and Section 6.2 correlation-matrix
regularization) for nugget-regularized positive semidefinite real matrices.

## Main declarations

- `Papers.arxiv_2307_05855.IsCorrelationMatrix`,
  `Papers.arxiv_2307_05855.isCorrelationMatrix_iff_posSemidef_and_isStandardized`,
  `Papers.arxiv_2307_05855.isCorrelationMatrix_iff_mem_elliptope`.
- `Papers.arxiv_2307_05855.l2_opNorm_le_of_gershgorin_psd`,
  `Papers.arxiv_2307_05855.l2CondNumber_add_smul_one_eq_maxEigenvalue_div_minEigenvalue`,
  `Papers.arxiv_2307_05855.l2CondNumber_add_smul_one_le_div_add_one`,
  `Papers.arxiv_2307_05855.l2CondNumber_add_smul_one_le_opNorm`,
  `Papers.arxiv_2307_05855.l2CondNumber_sq_smul_add_smul_one_le_opNorm`,
  `Papers.arxiv_2307_05855.l2CondNumber_sq_smul_add_smul_one_le_trace`,
  `Papers.arxiv_2307_05855.l2CondNumber_correlationMatrix_le`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - `Def_corr_matrix` (l. 41–48).
  - `Eq_eta_wrt_eigmax` (l. 316–320), Gershgorin eigenvalue bound (l. 393).
  - General correlation-matrix condition-number bound (Sec. 6.2, l. 592–595).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace BigOperators

namespace Papers.arxiv_2307_05855

/-! ### Correlation matrices (Definition `Def_corr_matrix`) -/

section CorrelationMatrix

variable {n : Type*}

/-- A real square matrix is a correlation matrix if all entries lie in `[-1, 1]`, every diagonal
entry equals `1`, and the matrix is positive semidefinite (`Def_corr_matrix`). -/
def IsCorrelationMatrix (A : Matrix n n ℝ) : Prop :=
  (∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1) ∧ A.IsStandardized ∧ A.PosSemidef

/-- Definitional expansion of `IsCorrelationMatrix`. -/
theorem isCorrelationMatrix_def (A : Matrix n n ℝ) :
    IsCorrelationMatrix A ↔
      (∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1) ∧ A.IsStandardized ∧ A.PosSemidef :=
  Iff.rfl

/-- Entrywise characterization of `IsCorrelationMatrix`. -/
@[simp, grind =]
theorem isCorrelationMatrix_iff {A : Matrix n n ℝ} :
    IsCorrelationMatrix A ↔
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧ (∀ i, A i i = 1) ∧ A.PosSemidef :=
  Iff.rfl

/-- Every positive semidefinite standardized real matrix has all entries in `[-1, 1]`, hence is
a correlation matrix (`Def_corr_matrix` ↔ `PosSemidef ∧ IsStandardized`). -/
theorem isCorrelationMatrix_iff_posSemidef_and_isStandardized {A : Matrix n n ℝ} :
    IsCorrelationMatrix A ↔ A.PosSemidef ∧ A.IsStandardized := by
  constructor
  · rintro ⟨-, hstd, hpsd⟩
    exact ⟨hpsd, hstd⟩
  · rintro ⟨hpsd, hstd⟩
    refine ⟨fun i j ↦ ?_, hstd, hpsd⟩
    have hnorm := hpsd.norm_le_one_of_apply_self_eq_one (hstd i) (hstd j)
    rw [Real.norm_eq_abs] at hnorm
    exact abs_le.mp hnorm

/-- A `d × d` real matrix is a correlation matrix if and only if it belongs to
`Matrix.elliptope d`. -/
theorem isCorrelationMatrix_iff_mem_elliptope {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    IsCorrelationMatrix A ↔ A ∈ Matrix.elliptope d :=
  isCorrelationMatrix_iff_posSemidef_and_isStandardized

end CorrelationMatrix

/-! ### Spectral, Gershgorin, and `ℓ₂` condition-number bounds for PSD matrices -/

section PosSemidefConditionNumber

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Gershgorin upper bound for PSD matrices (Eq. (393))**: if every Gershgorin row disk right
endpoint `A i i + A.offDiagRowSum i` is bounded above by `M`, then `‖A‖ ≤ M`. -/
theorem l2_opNorm_le_of_gershgorin_psd {A : Matrix n n ℝ} (hA : A.PosSemidef) {M : ℝ}
    (hM : 0 ≤ M) (hrow : ∀ i, A i i + A.offDiagRowSum i ≤ M) :
    ‖A‖ ≤ M := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hA.isHermitian]
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A)
      (Matrix.IsHermitian.eigenvalues hA.isHermitian i) := by
    have hv := Matrix.IsHermitian.mulVec_eigenvectorBasis hA.isHermitian i
    have hne : (⇑(Matrix.IsHermitian.eigenvectorBasis hA.isHermitian i) : n → ℝ) ≠ 0 := by
      intro h0
      have hn := (Matrix.IsHermitian.eigenvectorBasis hA.isHermitian).norm_eq_one i
      have hv0 : Matrix.IsHermitian.eigenvectorBasis hA.isHermitian i = 0 :=
        WithLp.ofLp_injective 2 h0
      simp [hv0] at hn
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
      rw [Module.End.mem_eigenspace_iff]
      simpa [Matrix.toLin'_apply] using hv, hne⟩
  obtain ⟨k, hk⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue heig
  rw [Matrix.mem_gershgorinRowDisk_iff, Real.norm_eq_abs] at hk
  have hle : Matrix.IsHermitian.eigenvalues hA.isHermitian i - A k k ≤
      A.offDiagRowSum k := (le_abs_self _).trans hk
  linarith [hrow k]

/-- For any real matrix `A` and `η ≥ 0`, `‖A + η • 1‖ ≤ ‖A‖ + η`. -/
theorem l2_opNorm_add_smul_one_le (A : Matrix n n ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ‖A + η • (1 : Matrix n n ℝ)‖ ≤ ‖A‖ + η := by
  calc
    ‖A + η • (1 : Matrix n n ℝ)‖ ≤ ‖A‖ + ‖η • (1 : Matrix n n ℝ)‖ := norm_add_le _ _
    _ = ‖A‖ + ‖η‖ * ‖(1 : Matrix n n ℝ)‖ := by rw [norm_smul]
    _ ≤ ‖A‖ + η * 1 := by
      rw [Real.norm_of_nonneg hη]
      gcongr
      cases isEmpty_or_nonempty n with
      | inl _ =>
        have h1 : (1 : Matrix n n ℝ) = 0 := Subsingleton.elim _ _
        simp [h1]
      | inr _ =>
        have hone : ‖(1 : Matrix n n ℝ)‖ = 1 := by
          rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
        exact hone.le
    _ = ‖A‖ + η := by ring

/-- For a positive semidefinite real matrix `A` and `η > 0`, `‖(A + η • 1)⁻¹‖ ≤ η⁻¹`. -/
theorem l2_opNorm_inv_add_smul_one_le {A : Matrix n n ℝ} (hA : A.PosSemidef) {η : ℝ}
    (hη : 0 < η) : ‖(A + η • (1 : Matrix n n ℝ))⁻¹‖ ≤ η⁻¹ := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
    have h0 : (A + η • (1 : Matrix n n ℝ))⁻¹ = 0 := Subsingleton.elim _ _
    simp [h0, inv_nonneg.mpr hη.le]
  | inr _ =>
    set B := A + η • (1 : Matrix n n ℝ)
    have hB : B.PosDef := Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hη)
    rw [Matrix.PosDef.l2_opNorm_inv_eq_inv_minEigenvalue hB]
    have hmin_le : η ≤ hB.isHermitian.minEigenvalue := by
      obtain ⟨i, hi⟩ := hB.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      let v := hB.isHermitian.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hB.isHermitian.eigenvectorBasis.norm_eq_one i
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h := EuclideanSpace.norm_sq_eq v
        rw [hv_norm, one_pow] at h
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
      have hv_eig : B *ᵥ v.ofLp = hB.isHermitian.eigenvalues i • v.ofLp :=
        hB.isHermitian.mulVec_eigenvectorBasis i
      have hquad : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = hB.isHermitian.eigenvalues i := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
      have hA_nn : 0 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := hA.dotProduct_mulVec_nonneg v.ofLp
      have hexp : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) =
          v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) + η * (v.ofLp ⬝ᵥ v.ofLp) := by
        simp [B, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      rw [← hi, ← hquad, hexp, hv_dot, mul_one]
      linarith
    exact inv_anti₀ hη hmin_le

/-- Exact spectral expression for `κ₂(A + η • 1)` on a nonempty index type (`Eq_eta_wrt_eigmax`,
line 317): `(A + η • 1).l2CondNumber = (λ_max(A) + η) / (λ_min(A) + η)`. -/
theorem l2CondNumber_add_smul_one_eq_maxEigenvalue_div_minEigenvalue [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {η : ℝ} (hη : 0 < η) :
    (A + η • (1 : Matrix n n ℝ)).l2CondNumber =
      (hA.isHermitian.maxEigenvalue + η) / (hA.isHermitian.minEigenvalue + η) := by
  set B := A + η • (1 : Matrix n n ℝ)
  have hB : B.PosDef := Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hη)
  rw [Matrix.l2CondNumber_def, hB.l2_opNorm_mul_l2_opNorm_inv]
  have unit_dot : ∀ {M : Matrix n n ℝ} (hM : M.IsHermitian) (i : n),
      let v := hM.eigenvectorBasis i
      v.ofLp ⬝ᵥ v.ofLp = 1 ∧ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = hM.eigenvalues i := by
    intro M hM i
    let v := hM.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow] at h
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
    have hv_eig : M *ᵥ v.ofLp = hM.eigenvalues i • v.ofLp := hM.mulVec_eigenvectorBasis i
    refine ⟨hv_dot, ?_⟩
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have quad_B : ∀ x : n → ℝ, x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + η * (x ⬝ᵥ x) := fun x ↦ by
    simp [B, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hmax : hB.isHermitian.maxEigenvalue = hA.isHermitian.maxEigenvalue + η := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hB.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      obtain ⟨hd, hq⟩ := unit_dot hB.isHermitian i
      have hle := hA.isHermitian.dotProduct_le_maxEigenvalue_mul
        (hB.isHermitian.eigenvectorBasis i).ofLp
      have hB_eq := quad_B (hB.isHermitian.eigenvectorBasis i).ofLp
      rw [hd, mul_one] at hle hB_eq
      linarith
    · obtain ⟨i, hi⟩ := hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      obtain ⟨hd, hq⟩ := unit_dot hA.isHermitian i
      have hle := hB.isHermitian.dotProduct_le_maxEigenvalue_mul
        (hA.isHermitian.eigenvectorBasis i).ofLp
      have hB_eq := quad_B (hA.isHermitian.eigenvectorBasis i).ofLp
      rw [hd, mul_one] at hle hB_eq
      linarith
  have hmin : hB.isHermitian.minEigenvalue = hA.isHermitian.minEigenvalue + η := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      obtain ⟨hd, hq⟩ := unit_dot hA.isHermitian i
      have hle := hB.isHermitian.minEigenvalue_mul_dotProduct_le
        (hA.isHermitian.eigenvectorBasis i).ofLp
      have hB_eq := quad_B (hA.isHermitian.eigenvectorBasis i).ofLp
      rw [hd, mul_one] at hle hB_eq
      linarith
    · obtain ⟨i, hi⟩ := hB.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      obtain ⟨hd, hq⟩ := unit_dot hB.isHermitian i
      have hle := hA.isHermitian.minEigenvalue_mul_dotProduct_le
        (hB.isHermitian.eigenvectorBasis i).ofLp
      have hB_eq := quad_B (hB.isHermitian.eigenvectorBasis i).ofLp
      rw [hd, mul_one] at hle hB_eq
      linarith
  rw [hmax, hmin]

/-- **Core regularized condition number bound (`Eq_eta_wrt_eigmax`)**: for any positive semidefinite
real matrix `A` and any nugget `η > 0`, `(A + η • 1).l2CondNumber ≤ ‖A‖ / η + 1`. -/
theorem l2CondNumber_add_smul_one_le_div_add_one {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {η : ℝ} (hη : 0 < η) :
    (A + η • (1 : Matrix n n ℝ)).l2CondNumber ≤ ‖A‖ / η + 1 := by
  rw [Matrix.l2CondNumber_def]
  have h1 := l2_opNorm_add_smul_one_le A hη.le
  have h2 := l2_opNorm_inv_add_smul_one_le hA hη
  calc
    ‖A + η • (1 : Matrix n n ℝ)‖ * ‖(A + η • (1 : Matrix n n ℝ))⁻¹‖
      ≤ (‖A‖ + η) * η⁻¹ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ‖A‖ / η + 1 := by field_simp

/-- **Sufficient nugget criterion in terms of `‖A‖` (`Eq_eta_wrt_eigmax`)**: for any positive
semidefinite real matrix `A`, `κ_max > 1`, and nugget `η ≥ ‖A‖ / (κ_max - 1)` with `0 < η`,
`(A + η • 1).l2CondNumber ≤ κ_max`. -/
theorem l2CondNumber_add_smul_one_le_opNorm {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {κ_max η : ℝ} (hκ : 1 < κ_max) (hηpos : 0 < η) (hη : ‖A‖ / (κ_max - 1) ≤ η) :
    (A + η • (1 : Matrix n n ℝ)).l2CondNumber ≤ κ_max := by
  have hκsub : 0 < κ_max - 1 := sub_pos.mpr hκ
  have hdiv : ‖A‖ / η ≤ κ_max - 1 := by
    rw [div_le_iff₀ hηpos]
    have h1 := (div_le_iff₀ hκsub).mp hη
    linarith
  linarith [l2CondNumber_add_smul_one_le_div_add_one hA hηpos]

/-- Scaling by `σ ^ 2` (`σ ≠ 0`) preserves the `ℓ₂` condition-number bound
`(σ² • (A + η • 1)).l2CondNumber ≤ κ_max` whenever `η ≥ ‖A‖ / (κ_max - 1)`. -/
theorem l2CondNumber_sq_smul_add_smul_one_le_opNorm {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {σ κ_max η : ℝ} (hσ : σ ≠ 0) (hκ : 1 < κ_max) (hηpos : 0 < η)
    (hη : ‖A‖ / (κ_max - 1) ≤ η) :
    (σ ^ 2 • (A + η • (1 : Matrix n n ℝ))).l2CondNumber ≤ κ_max := by
  rw [Matrix.l2CondNumber_smul_of_ne_zero _ (pow_ne_zero 2 hσ)]
  exact l2CondNumber_add_smul_one_le_opNorm hA hκ hηpos hη

/-- **Trace-nugget criterion (`Eq_eta_wrt_eigmax` + `λ_max(A) ≤ tr(A)`)**: for any PSD real
matrix `A`, `σ ≠ 0`, `κ_max > 1`, and `η ≥ A.trace / (κ_max - 1)` with `0 < η`,
`(σ² • (A + η • 1)).l2CondNumber ≤ κ_max`. -/
theorem l2CondNumber_sq_smul_add_smul_one_le_trace {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {σ κ_max η : ℝ} (hσ : σ ≠ 0) (hκ : 1 < κ_max) (hηpos : 0 < η)
    (hη : A.trace / (κ_max - 1) ≤ η) :
    (σ ^ 2 • (A + η • (1 : Matrix n n ℝ))).l2CondNumber ≤ κ_max := by
  have hκsub : 0 < κ_max - 1 := sub_pos.mpr hκ
  have hbound : ‖A‖ / (κ_max - 1) ≤ η :=
    (div_le_div_of_nonneg_right hA.l2_opNorm_le_trace hκsub.le).trans hη
  exact l2CondNumber_sq_smul_add_smul_one_le_opNorm hA hσ hκ hηpos hbound

/-- **General trace-based condition-number bound for any correlation matrix `C`** (used in
Section 6.2 for non-Gaussian kernels such as Matérn `5/2` and rational quadratic):
for `[Nonempty n]`, `σ_K ≠ 0`, `κ_max > 1`, and `η ≥ |n| / (κ_max - 1)`,
`(σ_K² • (C + η • 1)).l2CondNumber ≤ κ_max`. -/
theorem l2CondNumber_correlationMatrix_le [Nonempty n] {C : Matrix n n ℝ}
    (hC : IsCorrelationMatrix C) {σ_K κ_max η : ℝ} (hσ : σ_K ≠ 0) (hκ : 1 < κ_max)
    (hη : (Fintype.card n : ℝ) / (κ_max - 1) ≤ η) :
    (σ_K ^ 2 • (C + η • (1 : Matrix n n ℝ))).l2CondNumber ≤ κ_max := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hηpos : 0 < η := lt_of_lt_of_le (div_pos hcard (sub_pos.mpr hκ)) hη
  have htr : C.trace = (Fintype.card n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hC.2.1.diag_apply]
  exact l2CondNumber_sq_smul_add_smul_one_le_trace hC.2.2 hσ hκ hηpos (htr ▸ hη)

end PosSemidefConditionNumber

end Papers.arxiv_2307_05855
