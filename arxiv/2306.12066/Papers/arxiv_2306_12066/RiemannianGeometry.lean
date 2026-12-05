module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Fout, Bailey K. Fosdick, "Fr\'echet
   Covariance and MANOVA Tests for Random Objects in Multiple Metric Spaces", arXiv:2306.12066,
   https://arxiv.org/abs/2306.12066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Riemannian Metrics and Geodesics on Symmetric Positive Definite Matrices

This module formalizes the symmetric positive definite (SPD) matrix geometries used in Section 5.2
and Appendices B–C of Fout and Fosdick (`arXiv:2306.12066`): the Euclidean ($d_{\mathrm{Euc}}$),
affine-invariant ($d_{\mathrm{AIRM}}$), and log-Euclidean ($d_{\mathrm{LERM}}$) metrics, the
principal matrix logarithm $\mathrm{Log}(A) = U \mathrm{Log}(D) U^T$, similarity between
$A^{-1/2} B A^{-1/2}$ and $A^{-1} B$, full metric axioms for $d_{\mathrm{Euc}}$ and
$d_{\mathrm{LERM}}$, and determinant preservation along AIRM/LERM geodesics versus determinant
swelling along Euclidean geodesics.

## Main declarations

* `Papers.arxiv_2306_12066.spdDistEuc`,
  `Papers.arxiv_2306_12066.spdDistEuc_eq_sqrt_sum_sq_eigenvalues`: Frobenius Euclidean SPD
  distance and spectral formula.
* `Papers.arxiv_2306_12066.spdDistAIRM`,
  `Papers.arxiv_2306_12066.spdDistAIRM_eq_sqrt_sum_sq_log_eigenvalues`,
  `Papers.arxiv_2306_12066.forstnerMiddle_similar_inv_mul`,
  `Papers.arxiv_2306_12066.charpoly_inv_mul_eq_forstnerMiddle`: affine-invariant Riemannian
  distance via `Matrix.forstnerDist` and eigenvalue similarity of $A^{-1/2} B A^{-1/2}$ and
  $A^{-1} B$.
* `Papers.arxiv_2306_12066.spdLog`, `Papers.arxiv_2306_12066.spdLog_eq_spectral`,
  `Papers.arxiv_2306_12066.spdLog_exp`, `Papers.arxiv_2306_12066.exp_spdLog`,
  `Papers.arxiv_2306_12066.spdDistLERM`, `Papers.arxiv_2306_12066.spdDistLERM_eq_zero_iff`:
  principal matrix logarithm and log-Euclidean Riemannian metric with full metric axioms on
  `PosDef` matrices.
* `Papers.arxiv_2306_12066.eucGeodesic`, `Papers.arxiv_2306_12066.lermGeodesic`,
  `Papers.arxiv_2306_12066.det_lermGeodesic`,
  `Papers.arxiv_2306_12066.det_airmGeodesic_eq_of_det_eq`,
  `Papers.arxiv_2306_12066.exists_eucGeodesic_det_swelling_fin_two`: constant-determinant
  geodesics in AIRM/LERM versus Euclidean determinant swelling.

## Source correspondence

* Section 5.2 (`main.tex` lines 443–448): $d_{\mathrm{Euc}}$, $d_{\mathrm{AIRM}}$,
  $d_{\mathrm{LERM}}$ definitions.
* Section 6.2 & Appendix B (`main.tex` lines 759–761, 882–943): Riemannian metrics on SPD
  matrices, determinant swelling vs determinant preservation, similarity of $A^{-1/2} B A^{-1/2}$
  and $A^{-1} B$ (line 936).
* Appendix C (`main.tex` lines 944–955): matrix exponential and spectral principal logarithm
  $\mathrm{Log}(A) = U \mathrm{Log}(D) U^T$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius BigOperators

variable {ι : Type*} [Fintype ι]

/-! ### 1. Euclidean SPD Metric ($d_{\mathrm{Euc}}$) -/

section EuclideanSPD

/-- The Euclidean Frobenius distance $d_{\mathrm{Euc}}(A, B) = \|A - B\|_F$ between real
`ι × ι` matrices. -/
def spdDistEuc (A B : Matrix ι ι ℝ) : ℝ :=
  ‖A - B‖

/-- Definitional unfolding of `spdDistEuc`. -/
theorem spdDistEuc_def (A B : Matrix ι ι ℝ) : spdDistEuc A B = ‖A - B‖ := by rfl

/-- `spdDistEuc` is nonnegative. -/
theorem spdDistEuc_nonneg (A B : Matrix ι ι ℝ) : 0 ≤ spdDistEuc A B :=
  norm_nonneg (A - B)

/-- `spdDistEuc` vanishes on identical matrices. -/
@[simp]
theorem spdDistEuc_self (A : Matrix ι ι ℝ) : spdDistEuc A A = 0 := by
  simp [spdDistEuc_def]

/-- `spdDistEuc` is symmetric. -/
theorem spdDistEuc_comm (A B : Matrix ι ι ℝ) : spdDistEuc A B = spdDistEuc B A := by
  rw [spdDistEuc_def, spdDistEuc_def, norm_sub_rev]

/-- `spdDistEuc` separates distinct matrices. -/
theorem spdDistEuc_eq_zero_iff (A B : Matrix ι ι ℝ) : spdDistEuc A B = 0 ↔ A = B := by
  rw [spdDistEuc_def, norm_eq_zero, sub_eq_zero]

/-- `spdDistEuc` satisfies the triangle inequality. -/
theorem spdDistEuc_triangle (A B C : Matrix ι ι ℝ) :
    spdDistEuc A C ≤ spdDistEuc A B + spdDistEuc B C := by
  simpa only [spdDistEuc_def, dist_eq_norm] using dist_triangle A B C

/-- Spectral formula for `spdDistEuc`: for symmetric (Hermitian) real matrices `A, B`,
$d_{\mathrm{Euc}}(A, B) = \sqrt{\sum_i \lambda_i(A - B)^2}$. -/
theorem spdDistEuc_eq_sqrt_sum_sq_eigenvalues [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    spdDistEuc A B =
      √(∑ i : ι, (isHermitian_iff_isSymm.mpr (hA.sub hB)).eigenvalues i ^ 2) := by
  set hAB : (A - B).IsHermitian := isHermitian_iff_isSymm.mpr (hA.sub hB)
  have htr : ((A - B)ᵀ * (A - B)).trace = ∑ i : ι, hAB.eigenvalues i ^ 2 := by
    rw [(hA.sub hB).eq, ← pow_two, hAB.trace_pow_eq_sum_eigenvalues_pow 2]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hsq : spdDistEuc A B ^ 2 = ((A - B)ᵀ * (A - B)).trace := by
    rw [spdDistEuc_def, frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← Real.sqrt_sq (spdDistEuc_nonneg A B), hsq, htr]

end EuclideanSPD

/-! ### 2. Affine-Invariant Riemannian Metric ($d_{\mathrm{AIRM}}$) -/

section AIRMSPD

variable [DecidableEq ι]

/-- The affine-invariant Riemannian distance
$d_{\mathrm{AIRM}}(A, B) = \|\mathrm{Log}(A^{-1/2} B A^{-1/2})\|_F$ between real matrices,
defined via `Matrix.forstnerDist`. -/
def spdDistAIRM (A B : Matrix ι ι ℝ) : ℝ :=
  Matrix.forstnerDist A B

/-- Definitional unfolding of `spdDistAIRM`. -/
theorem spdDistAIRM_def (A B : Matrix ι ι ℝ) :
    spdDistAIRM A B = Matrix.forstnerDist A B := by rfl

/-- `spdDistAIRM` is nonnegative. -/
theorem spdDistAIRM_nonneg (A B : Matrix ι ι ℝ) : 0 ≤ spdDistAIRM A B :=
  Matrix.forstnerDist_nonneg A B

/-- `spdDistAIRM` vanishes on positive definite `A`. -/
theorem spdDistAIRM_self {A : Matrix ι ι ℝ} (hA : A.PosDef) : spdDistAIRM A A = 0 :=
  Matrix.forstnerDist_self hA

/-- `spdDistAIRM` is symmetric on positive definite matrices. -/
theorem spdDistAIRM_comm {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    spdDistAIRM A B = spdDistAIRM B A :=
  Matrix.forstnerDist_comm hA hB

/-- `spdDistAIRM` separates distinct positive definite matrices. -/
theorem spdDistAIRM_eq_zero_iff {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    spdDistAIRM A B = 0 ↔ A = B :=
  Matrix.forstnerDist_eq_zero_iff hA hB

/-- Inversion invariance of `spdDistAIRM` on positive definite matrices. -/
theorem spdDistAIRM_inv {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    spdDistAIRM A⁻¹ B⁻¹ = spdDistAIRM A B :=
  Matrix.forstnerDist_inv hA hB

/-- Congruence invariance of `spdDistAIRM` under any invertible real matrix `N`. -/
theorem spdDistAIRM_conj_of_isUnit {A B N : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hN : IsUnit N) :
    spdDistAIRM (N * A * Nᵀ) (N * B * Nᵀ) = spdDistAIRM A B := by
  rw [spdDistAIRM_def, spdDistAIRM_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.forstnerDist_conj_of_isUnit hA hB hN

/-- Positive scaling invariance of `spdDistAIRM`. -/
theorem spdDistAIRM_smul_smul {c : ℝ} (hc : 0 < c) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    spdDistAIRM (c • A) (c • B) = spdDistAIRM A B :=
  Matrix.forstnerDist_smul_smul hc hA hB

/-- Spectral formula for `spdDistAIRM`: for positive definite `A, B`,
$d_{\mathrm{AIRM}}(A, B) = \sqrt{\sum_i \log^2 \lambda_i(A^{-1/2} B A^{-1/2})}$. -/
theorem spdDistAIRM_eq_sqrt_sum_sq_log_eigenvalues {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    spdDistAIRM A B =
      √(∑ i : ι,
        (Real.log ((Matrix.posDef_forstnerMiddle hA hB).isHermitian.eigenvalues i)) ^ 2) := by
  rw [spdDistAIRM_def, Matrix.forstnerDist_def,
    Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB]

/-- Similarity between the symmetric middle $A^{-1/2} B A^{-1/2}$ and $A^{-1} B$:
$(A^{-1/2}) \cdot (A^{-1/2} B A^{-1/2}) \cdot A^{1/2} = A^{-1} B$. -/
theorem forstnerMiddle_similar_inv_mul {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι ι ℝ) :
    (CFC.sqrt A)⁻¹ * Matrix.forstnerMiddle A B * CFC.sqrt A = A⁻¹ * B := by
  have hdet : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hR_inv_mul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 := Matrix.nonsing_inv_mul _ hdet
  have hR_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hinv_sq : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc
      A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
        = (CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹)) * (CFC.sqrt A)⁻¹ := by
            nth_rw 1 [← hR_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
  rw [Matrix.forstnerMiddle_def]
  calc
    (CFC.sqrt A)⁻¹ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A
      = ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
          simp only [Matrix.mul_assoc]
    _ = A⁻¹ * B := by rw [hinv_sq, hR_inv_mul, Matrix.mul_one]

/-- Because `forstnerMiddle A B` and `A⁻¹ * B` are similar, they have the exact same
characteristic polynomial (and hence eigenvalues). -/
theorem charpoly_inv_mul_eq_forstnerMiddle {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (B : Matrix ι ι ℝ) :
    (A⁻¹ * B).charpoly = (Matrix.forstnerMiddle A B).charpoly := by
  have hdet : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  rw [← forstnerMiddle_similar_inv_mul hA B, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

end AIRMSPD

/-! ### 3. Principal Matrix Logarithm and Log-Euclidean Metric ($d_{\mathrm{LERM}}$) -/

section LERMSPD

variable [DecidableEq ι]

/-- The principal matrix logarithm $\mathrm{Log}(A) = \mathrm{cfc}(\log, A)$ on `Matrix ι ι ℝ`. -/
def spdLog (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc Real.log A

/-- Definitional unfolding of `spdLog`. -/
theorem spdLog_def (A : Matrix ι ι ℝ) : spdLog A = cfc Real.log A := by rfl

/-- `spdLog A` is symmetric for every real square matrix `A`. -/
theorem isSymm_spdLog (A : Matrix ι ι ℝ) : (spdLog A).IsSymm := by
  rw [spdLog_def, ← isHermitian_iff_isSymm, isHermitian_iff_isSelfAdjoint]
  exact IsSelfAdjoint.cfc

/-- Spectral formula for the principal matrix logarithm (Appendix C): for positive definite
$A = U D U^T$, $\mathrm{Log}(A) = U \mathrm{Log}(D) U^T$. -/
theorem spdLog_eq_spectral {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    spdLog A =
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i : ι ↦ Real.log (hA.isHermitian.eigenvalues i)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [spdLog_def, hA.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def,
    RCLike.ofReal_real_eq_id, id_eq]

/-- `spdLog` inverts `NormedSpace.exp` on real symmetric matrices. -/
@[simp]
theorem spdLog_exp {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    spdLog (NormedSpace.exp X) = X := by
  rw [spdLog_def]
  exact (isHermitian_iff_isSymm.mpr hX).cfc_log_exp

/-- `NormedSpace.exp` inverts `spdLog` on positive definite real matrices. -/
@[simp]
theorem exp_spdLog {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    NormedSpace.exp (spdLog A) = A := by
  rw [spdLog_def]
  exact hA.exp_cfc_log

/-- Determinant of a positive definite matrix in terms of its principal logarithm:
$\det A = \exp(\mathrm{tr}(\mathrm{Log}(A)))$. -/
theorem det_eq_exp_trace_spdLog {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.det = Real.exp (spdLog A).trace := by
  calc
    A.det = (NormedSpace.exp (spdLog A)).det := by rw [exp_spdLog hA]
    _ = Real.exp (spdLog A).trace := by
          rw [Matrix.det_exp, ← Real.exp_eq_exp_ℝ]

/-- The log-Euclidean Riemannian distance
$d_{\mathrm{LERM}}(A, B) = \|\mathrm{Log}(A) - \mathrm{Log}(B)\|_F$. -/
def spdDistLERM (A B : Matrix ι ι ℝ) : ℝ :=
  spdDistEuc (spdLog A) (spdLog B)

/-- Definitional unfolding of `spdDistLERM`. -/
theorem spdDistLERM_def (A B : Matrix ι ι ℝ) :
    spdDistLERM A B = spdDistEuc (spdLog A) (spdLog B) := by rfl

/-- `spdDistLERM` is nonnegative. -/
theorem spdDistLERM_nonneg (A B : Matrix ι ι ℝ) : 0 ≤ spdDistLERM A B :=
  spdDistEuc_nonneg _ _

/-- `spdDistLERM` vanishes on identical matrices. -/
@[simp]
theorem spdDistLERM_self (A : Matrix ι ι ℝ) : spdDistLERM A A = 0 :=
  spdDistEuc_self _

/-- `spdDistLERM` is symmetric. -/
theorem spdDistLERM_comm (A B : Matrix ι ι ℝ) : spdDistLERM A B = spdDistLERM B A :=
  spdDistEuc_comm _ _

/-- `spdDistLERM` satisfies the triangle inequality. -/
theorem spdDistLERM_triangle (A B C : Matrix ι ι ℝ) :
    spdDistLERM A C ≤ spdDistLERM A B + spdDistLERM B C :=
  spdDistEuc_triangle _ _ _

/-- Zero-separation of `spdDistLERM` on positive definite matrices. -/
theorem spdDistLERM_eq_zero_iff {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    spdDistLERM A B = 0 ↔ A = B := by
  rw [spdDistLERM_def, spdDistEuc_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hexp := congrArg NormedSpace.exp h
  rwa [exp_spdLog hA, exp_spdLog hB] at hexp

/-- Spectral formula for `spdDistLERM`: for any real square matrices `A, B`,
$d_{\mathrm{LERM}}(A, B) = \sqrt{\sum_i \lambda_i(\mathrm{Log}(A) - \mathrm{Log}(B))^2}$. -/
theorem spdDistLERM_eq_sqrt_sum_sq_eigenvalues (A B : Matrix ι ι ℝ) :
    spdDistLERM A B =
      √(∑ i : ι,
        (isHermitian_iff_isSymm.mpr
          ((isSymm_spdLog A).sub (isSymm_spdLog B))).eigenvalues i ^ 2) :=
  spdDistEuc_eq_sqrt_sum_sq_eigenvalues (isSymm_spdLog A) (isSymm_spdLog B)

end LERMSPD

/-! ### 4. Geodesics, Determinant Preservation, and Determinant Swelling -/

section EucGeodesic

/-- Euclidean geodesic interpolation $(1 - t) A + t B$. -/
def eucGeodesic {ι' : Type*} (t : ℝ) (A B : Matrix ι' ι' ℝ) : Matrix ι' ι' ℝ :=
  (1 - t) • A + t • B

/-- Definitional unfolding of `eucGeodesic`. -/
theorem eucGeodesic_def {ι' : Type*} (t : ℝ) (A B : Matrix ι' ι' ℝ) :
    eucGeodesic t A B = (1 - t) • A + t • B := by rfl

end EucGeodesic

section Geodesics

variable [DecidableEq ι]

/-- Log-Euclidean geodesic interpolation $\exp((1 - t) \mathrm{Log}(A) + t \mathrm{Log}(B))$. -/
def lermGeodesic (t : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp ((1 - t) • spdLog A + t • spdLog B)

/-- Definitional unfolding of `lermGeodesic`. -/
theorem lermGeodesic_def (t : ℝ) (A B : Matrix ι ι ℝ) :
    lermGeodesic t A B = NormedSpace.exp ((1 - t) • spdLog A + t • spdLog B) := by rfl

/-- Every point along `lermGeodesic` between symmetric matrices (in particular, SPD matrices) is
positive definite. -/
theorem posDef_lermGeodesic (t : ℝ) (A B : Matrix ι ι ℝ) :
    (lermGeodesic t A B).PosDef := by
  rw [lermGeodesic_def]
  have hlogA : (spdLog A).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_spdLog A)
  have hlogB : (spdLog B).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_spdLog B)
  have hcomb : ((1 - t) • spdLog A + t • spdLog B).IsHermitian :=
    (hlogA.smul (IsSelfAdjoint.all _)).add (hlogB.smul (IsSelfAdjoint.all _))
  exact hcomb.posDef_exp

/-- **Determinant log-linearity along LERM geodesics**:
$\det(\gamma_{\mathrm{LERM}}(t)) = (\det A)^{1 - t} (\det B)^t$. -/
theorem det_lermGeodesic (t : ℝ) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (lermGeodesic t A B).det = A.det ^ (1 - t) * B.det ^ t := by
  rw [lermGeodesic_def, Matrix.det_exp, ← Real.exp_eq_exp_ℝ, trace_add, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, Real.exp_add, det_eq_exp_trace_spdLog hA,
    det_eq_exp_trace_spdLog hB, ← Real.exp_mul, ← Real.exp_mul, mul_comm (spdLog A).trace,
    mul_comm (spdLog B).trace]

/-- If `A` and `B` have equal determinant, every point on the LERM geodesic has the same
determinant. -/
theorem det_lermGeodesic_eq_of_det_eq (t : ℝ) {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (hdet : A.det = B.det) :
    (lermGeodesic t A B).det = A.det := by
  rw [det_lermGeodesic t hA hB, ← hdet, ← Real.rpow_add hA.det_pos, sub_add_cancel,
    Real.rpow_one]

/-- If `A` and `B` have equal determinant, every point on the AIRM geodesic
`Matrix.weightedGeometricMean t A B` has the same determinant. -/
theorem det_airmGeodesic_eq_of_det_eq (t : ℝ) {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (hdet : A.det = B.det) :
    (Matrix.weightedGeometricMean t A B).det = A.det := by
  simp only [hA.det_weightedGeometricMean hB t, RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq,
    ← hdet, ← Real.rpow_add hA.det_pos, sub_add_cancel, Real.rpow_one]

/-- **Euclidean determinant swelling vs AIRM/LERM determinant preservation**: there exist positive
definite `2 × 2` matrices `A` and `B` with `det A = 1 = det B` whose Euclidean midpoint
`eucGeodesic (1/2) A B` has strictly larger determinant (`289 / 64 > 1`), whereas both
`lermGeodesic t A B` and `Matrix.weightedGeometricMean t A B` preserve determinant `1` for all
`t : ℝ`. -/
theorem exists_eucGeodesic_det_swelling_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ B.PosDef ∧ A.det = 1 ∧ B.det = 1 ∧
      1 < (eucGeodesic (1 / 2) A B).det ∧
      (∀ t : ℝ, (lermGeodesic t A B).det = 1) ∧
      (∀ t : ℝ, (Matrix.weightedGeometricMean t A B).det = 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, (1 / 4 : ℝ)]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 / 4 : ℝ), 4]
  have hA : A.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hB : B.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hAdet : A.det = 1 := by
    rw [det_diagonal, Fin.prod_univ_two]; norm_num
  have hBdet : B.det = 1 := by
    rw [det_diagonal, Fin.prod_univ_two]; norm_num
  have hmid : (eucGeodesic (1 / 2) A B).det = (289 / 64 : ℝ) := by
    rw [eucGeodesic_def, show A = diagonal ![4, (1 / 4 : ℝ)] from rfl,
      show B = diagonal ![(1 / 4 : ℝ), 4] from rfl, ← diagonal_smul, ← diagonal_smul,
      diagonal_add, det_diagonal, Fin.prod_univ_two]
    norm_num
  refine ⟨A, B, hA, hB, hAdet, hBdet, by linarith, ?_, ?_⟩
  · intro t; rw [det_lermGeodesic_eq_of_det_eq t hA hB (hAdet.trans hBdet.symm), hAdet]
  · intro t; rw [det_airmGeodesic_eq_of_det_eq t hA hB (hAdet.trans hBdet.symm), hAdet]

end Geodesics

end Papers.arxiv_2306_12066
