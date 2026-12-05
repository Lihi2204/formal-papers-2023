module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_12035.ShiftSeq
public import Papers.arxiv_2302_12035.Bochner

/-!
# Hahn-Type Characterization, Shifted Cholesky Factorizations, and Higher-Order Derivatives

This module formalizes the Hahn-type characterization of classical moment sequences and orthogonal
polynomials via Cholesky factorizations of shifted Hankel matrices `G_n^{(1)}` and `G_n^{(k)}`,
together with the higher-order derivative orthogonality theorem for classical moment functionals.

## Main declarations

* `OrthogonalPolynomial.matrixN_transpose_mul_hankelMat_shiftSeq_mul_matrixN`:
  matrix identity `N_{n+1}ᵀ * G_n^{(1)} * N_{n+1} = -D_{n+1}ᵀ * G_{n+1}`.
* `OrthogonalPolynomial.sColShift`, `OrthogonalPolynomial.vecToPoly_sColShift`,
  `OrthogonalPolynomial.choleskySShift`,
  `OrthogonalPolynomial.isUnitLowerTriangular_choleskySShift`,
  `OrthogonalPolynomial.choleskyDiagShift`, `OrthogonalPolynomial.choleskyDiagShift_eq`,
  `OrthogonalPolynomial.choleskyDiagShift_ne_zero`:
  shifted Cholesky columns `s_{n,j}^{(1)}`, factor `S_{n,1}`, and pivots `h_j^{(1)}`.
* `OrthogonalPolynomial.isCholeskyFactorization_shiftSeq`,
  `OrthogonalPolynomial.isCholeskyFactorization_hankelMat_shiftSeq`,
  `OrthogonalPolynomial.det_hankelMat_shiftSeq_ne_zero`,
  `OrthogonalPolynomial.choleskyS_shiftSeq_eq`, `OrthogonalPolynomial.sCol_shiftSeq_eq`,
  `OrthogonalPolynomial.choleskyDiag_shiftSeq_eq`,
  `OrthogonalPolynomial.isClassicalSeq_shiftSeq`:
  Cholesky factorization, uniqueness, nonvanishing determinants, and classicality of `shiftSeq`.
* `OrthogonalPolynomial.isClassicalSeq_of_sColShift_orthogonal`,
  `OrthogonalPolynomial.isClassicalSeq_iff_sColShift_orthogonal`,
  `OrthogonalPolynomial.isClassicalSeq_iff_exists_sColShift_orthogonal`:
  Hahn-type characterization of classical moment sequences via `sColShift` orthogonality.
* `OrthogonalPolynomial.iterSColShift`, `OrthogonalPolynomial.vecToPoly_iterSColShift`,
  `OrthogonalPolynomial.iterCholeskySShift`, `OrthogonalPolynomial.iterCholeskyDiagShift`,
  `OrthogonalPolynomial.iterCholeskyDiagShift_eq`,
  `OrthogonalPolynomial.iterSColShift_eq_sCol_iterShiftSeq`,
  `OrthogonalPolynomial.isCholeskyFactorization_iterShiftSeq`,
  `OrthogonalPolynomial.isClassicalSeq_iterShiftSeq`,
  `OrthogonalPolynomial.hankelForm_iterShiftSeq_iterSColShift`:
  iterated shifted Cholesky vectors `s_{n,j}^{(k)}`, closed-form pivots `h_j^{(k)}`, Cholesky
  factorization and classicality of `iterShiftSeq`, and `k`-th order Hahn-type orthogonality.
* `OrthogonalPolynomial.isMonicOrthogonalFamily_iterDeriv_and_isClassicalFunctional`,
  `OrthogonalPolynomial.isClassicalSeq_iterShiftSeq_chebyshevUSeq`:
  MOPS property of `Q_{n,k}(x) = P_{n+k}^{(k)}(x) / (n + 1)_k` for the classical functional
  `φ^k u` satisfying `D (φ (φ^k u)) = (ψ + k φ') (φ^k u)`, plus a Chebyshev `U` witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12035v1`):
* Section 2, `\label{th:polynomials-Q}` (lines 219–229):
  `isMonicOrthogonalFamily_iterDeriv_and_isClassicalFunctional`.
* Section 5, `\label{prop:NGN}` (lines 990–1126):
  `matrixN_transpose_mul_hankelMat_shiftSeq_mul_matrixN`.
* Section 5, `\label{def:Sn1}` (lines 1128–1137):
  `sColShift`, `choleskySShift`, `choleskyDiagShift`.
* Section 5, `\label{th:choleskysigma}` and `\label{coro:sigmaclassical}` (lines 1138–1185):
  `isCholeskyFactorization_shiftSeq`, `isCholeskyFactorization_hankelMat_shiftSeq`,
  `det_hankelMat_shiftSeq_ne_zero`, `choleskyS_shiftSeq_eq`, `sCol_shiftSeq_eq`,
  `choleskyDiag_shiftSeq_eq`, `isClassicalSeq_shiftSeq`.
* Section 5, `\label{th:Hahn-type}` (lines 1192–1278):
  `isClassicalSeq_of_sColShift_orthogonal`, `isClassicalSeq_iff_sColShift_orthogonal`,
  `isClassicalSeq_iff_exists_sColShift_orthogonal`.
* Section 5, `\label{eq:orthogonalityk}`
  (lines 1314–1386): `iterSColShift`, `vecToPoly_iterSColShift`, `iterCholeskySShift`,
  `iterCholeskyDiagShift`, `iterCholeskyDiagShift_eq`, `iterSColShift_eq_sCol_iterShiftSeq`,
  `isCholeskyFactorization_iterShiftSeq`, `isClassicalSeq_iterShiftSeq`,
  `hankelForm_iterShiftSeq_iterSColShift`, `isClassicalSeq_iterShiftSeq_chebyshevUSeq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_12035

open PaperLib Polynomial
open scoped Matrix

namespace OrthogonalPolynomial

/-! ### Private Helpers -/

private theorem single_dotProduct_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    dotProduct (Pi.single i (1 : ℝ)) (A.mulVec (Pi.single j (1 : ℝ))) = A i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private theorem vecToPoly_single {n : ℕ} (i : Fin (n + 1)) :
    vecToPoly (Pi.single i (1 : ℝ)) = X ^ (i : ℕ) := by
  rw [vecToPoly_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem matrixN_mulVec_apply {n : ℕ} (v : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    (matrixN (n + 1)).mulVec v i = ((i : ℝ) + 1) * v i.succ := by
  simp only [Matrix.mulVec, dotProduct, matrixN_apply]
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro k _ hne
    simp [show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hne (Fin.ext (by simpa using h))]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_mul_transpose_apply {m : ℕ} (S A : Matrix (Fin m) (Fin m) ℝ) (j k : Fin m) :
    (S * A * Sᵀ) j k = dotProduct (S j) (A.mulVec (S k)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem quadratic_ne_zero_of_abs_pos {a b c : ℝ} (hpos : |a| + |b| + |c| > 0) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0 := by
  intro h0
  have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
  have h0' := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2 h1 h0'
  norm_num at h2 h1 h0'
  rw [h2, h1, h0'] at hpos; norm_num at hpos

private theorem abs_pos_of_quadratic_ne_zero {a b c : ℝ}
    (hφ : (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0) : |a| + |b| + |c| > 0 := by
  by_contra hle
  push Not at hle
  have ha : a = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hb : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hc : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  subst ha; subst hb; subst hc; exact hφ (by simp)

private theorem natDegree_quadratic_le_two (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
    ((by simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1 :
      (C b * X : ℝ[X]).natDegree ≤ 1).trans (by omega)))

private theorem eq_quadratic_of_natDegree_le_two {φ : ℝ[X]} (hdeg : φ.natDegree ≤ 2) :
    φ = C (φ.coeff 2) * X ^ 2 + C (φ.coeff 1) * X + C (φ.coeff 0) := by
  have h := Polynomial.as_sum_range_C_mul_X_pow' φ (Nat.lt_succ_of_le hdeg)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, mul_one, pow_one] at h; linear_combination h

private theorem pearson_X_pow_poly (a b c d e : ℝ) (n : ℕ) :
    (C a * X ^ 2 + C b * X + C c) * (X ^ n).derivative + (C d * X + C e) * X ^ n =
      C ((n : ℝ) * a + d) * X ^ (n + 1) + C ((n : ℝ) * b + e) * X ^ n +
        C ((n : ℝ) * c) * X ^ (n - 1) := by
  cases n with
  | zero =>
    simp only [pow_zero, Polynomial.derivative_one, mul_zero, zero_add, mul_one, Nat.cast_zero,
      zero_mul, Nat.zero_sub, C_0]
    ring
  | succ k =>
    rw [Polynomial.derivative_X_pow_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_mul]
    ring

private theorem distDeriv_eq_of_momentRecurrence {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hrec : ∀ n : ℕ, ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n +
      (n : ℝ) * c * μ (n - 1) = 0) :
    distDeriv (mulLeft (C a * X ^ 2 + C b * X + C c) (Polynomial.momentFunctional μ)) =
      mulLeft (C d * X + C e) (Polynomial.momentFunctional μ) := by
  rw [Polynomial.linearMap_ext_X_pow]
  intro n
  simp only [distDeriv_apply, mulLeft_apply]
  have hlin : Polynomial.momentFunctional μ ((C a * X ^ 2 + C b * X + C c) * (X ^ n).derivative) +
      Polynomial.momentFunctional μ ((C d * X + C e) * X ^ n) = 0 := by
    rw [← map_add, pearson_X_pow_poly, map_add, map_add]
    simp only [← smul_eq_C_mul, map_smul, Polynomial.momentFunctional_X_pow, smul_eq_mul]
    exact hrec n
  linarith

private theorem momentRecurrence_of_distDeriv_eq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hpear : distDeriv (mulLeft (C a * X ^ 2 + C b * X + C c) (Polynomial.momentFunctional μ)) =
      mulLeft (C d * X + C e) (Polynomial.momentFunctional μ)) (n : ℕ) :
    ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n + (n : ℝ) * c * μ (n - 1) = 0 := by
  have heval := DFunLike.congr_fun hpear (X ^ n)
  simp only [distDeriv_apply, mulLeft_apply] at heval
  have hlin : Polynomial.momentFunctional μ ((C a * X ^ 2 + C b * X + C c) * (X ^ n).derivative) +
      Polynomial.momentFunctional μ ((C d * X + C e) * X ^ n) = 0 := by linarith
  rw [← map_add, pearson_X_pow_poly, map_add, map_add] at hlin
  simpa only [← smul_eq_C_mul, map_smul, Polynomial.momentFunctional_X_pow, smul_eq_mul] using hlin

private theorem apply_bochnerOp_mul_of_distDeriv_eq {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]}
    (hpear : distDeriv (mulLeft φ u) = mulLeft ψ u) (p q : ℝ[X]) :
    u (bochnerOp φ ψ p * q) = -u (φ * p.derivative * q.derivative) := by
  have heval := DFunLike.congr_fun hpear (p.derivative * q)
  simp only [distDeriv_apply, mulLeft_apply, Polynomial.derivative_mul] at heval
  have hmul : φ * (p.derivative.derivative * q + p.derivative * q.derivative) =
      φ * p.derivative.derivative * q + φ * p.derivative * q.derivative := by ring
  rw [hmul, map_add] at heval
  rw [bochnerOp_def, add_mul, map_add]
  have hψ : ψ * (p.derivative * q) = ψ * p.derivative * q := by ring
  rw [hψ] at heval
  linarith

private theorem choleskyDiag_ne_zero_of_det {μ : ℕ → ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0) (k : ℕ) : choleskyDiag μ k ≠ 0 := by
  cases k with
  | zero =>
    have h0 := hdet 0
    simpa [choleskyDiag_zero, Matrix.det_unique] using h0
  | succ m =>
    rw [choleskyDiag_succ]
    exact div_ne_zero (by simpa [hankelMat_def] using hdet (m + 1))
      (by simpa [hankelMat_def] using hdet m)

/-! ### 1. Matrix Identity `N_{n+1}ᵀ * G_n^{(1)} * N_{n+1} = -D_{n+1}ᵀ * G_{n+1}` -/

/-- **Fundamental shifted-Hankel matrix identity**: whenever `μ` satisfies the second-order moment
recurrence with parameters `(a, b, c, d, e)`,
`(matrixN (n + 1))ᵀ * hankelMat (shiftSeq a b c μ) n * matrixN (n + 1) =
  -(matrixD a b c d e (n + 1))ᵀ * hankelMat μ (n + 1)` for all `n : ℕ`. -/
theorem matrixN_transpose_mul_hankelMat_shiftSeq_mul_matrixN {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    (matrixN (n + 1))ᵀ * hankelMat (shiftSeq a b c μ) n * matrixN (n + 1) =
      -(matrixD a b c d e (n + 1))ᵀ * hankelMat μ (n + 1) := by
  have hpear := distDeriv_eq_of_momentRecurrence h.2.2
  ext i j
  let ei : Fin (n + 2) → ℝ := Pi.single i 1
  let ej : Fin (n + 2) → ℝ := Pi.single j 1
  have hL : ((matrixN (n + 1))ᵀ * hankelMat (shiftSeq a b c μ) n * matrixN (n + 1)) i j =
      Polynomial.momentFunctional μ
        ((C a * X ^ 2 + C b * X + C c) * (vecToPoly ei).derivative *
          (vecToPoly ej).derivative) := by
    rw [← single_dotProduct_mulVec
      ((matrixN (n + 1))ᵀ * hankelMat (shiftSeq a b c μ) n * matrixN (n + 1)) i j,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hankelMat_def, ← momentFunctional_vecToPoly_mul,
      vecToPoly_matrixN_mulVec, vecToPoly_matrixN_mulVec, momentFunctional_shiftSeq,
      mulLeft_apply]
    exact congrArg (Polynomial.momentFunctional μ) (by ring)
  have hR : (-(matrixD a b c d e (n + 1))ᵀ * hankelMat μ (n + 1)) i j =
      -Polynomial.momentFunctional μ
        (bochnerOp (C a * X ^ 2 + C b * X + C c) (C d * X + C e) (vecToPoly ei) *
          vecToPoly ej) := by
    rw [Matrix.neg_mul, Matrix.neg_apply,
      ← single_dotProduct_mulVec ((matrixD a b c d e (n + 1))ᵀ * hankelMat μ (n + 1)) i j,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hankelMat_def,
      ← momentFunctional_vecToPoly_mul, vecToPoly_matrixD_mulVec]
  rw [hL, hR, apply_bochnerOp_mul_of_distDeriv_eq hpear, neg_neg]

/-! ### 2. Shifted Cholesky Vectors, `choleskySShift`, and `choleskyDiagShift` -/

/-- The `j`-th shifted Cholesky vector `s_{n,j}^{(1)} = (1 / (j + 1)) • N_{n+1} *ᵥ s_{n+1, j+1}`
in `ℝ^{n+1}`. -/
def sColShift (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  ((1 : ℝ) / ((j : ℝ) + 1)) • (matrixN (n + 1)).mulVec (sCol μ (n + 1) j.succ)

theorem sColShift_def (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    sColShift μ n j =
      ((1 : ℝ) / ((j : ℝ) + 1)) • (matrixN (n + 1)).mulVec (sCol μ (n + 1) j.succ) := rfl

theorem sColShift_apply (μ : ℕ → ℝ) (n : ℕ) (j i : Fin (n + 1)) :
    sColShift μ n j i =
      (((i : ℝ) + 1) / ((j : ℝ) + 1)) * sCol μ (n + 1) j.succ i.succ := by
  rw [sColShift_def, Pi.smul_apply, smul_eq_mul, matrixN_mulVec_apply]; ring

@[simp, grind =]
theorem sColShift_apply_diag (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    sColShift μ n j j = 1 := by
  rw [sColShift_apply, sCol_apply_diag, mul_one]
  exact div_self (by positivity)

theorem sColShift_apply_of_lt (μ : ℕ → ℝ) (n : ℕ) {i j : Fin (n + 1)} (hij : j < i) :
    sColShift μ n j i = 0 := by
  rw [sColShift_apply, sCol_apply_of_lt μ (n + 1) (Fin.succ_lt_succ_iff.mpr hij), mul_zero]

@[simp, grind =]
theorem sColShift_zero (μ : ℕ → ℝ) (n : ℕ) : sColShift μ n 0 = Pi.single 0 1 := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Pi.single_eq_of_ne hi]; exact sColShift_apply_of_lt μ n (Fin.pos_of_ne_zero hi)

@[simp, grind =]
theorem sColShift_succ_castSucc (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    sColShift μ (n + 1) j.castSucc = Fin.snoc (sColShift μ n j) 0 := by
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · rw [Fin.snoc_last]; exact sColShift_apply_of_lt μ (n + 1) (Fin.castSucc_lt_last j)
  · rw [Fin.snoc_castSucc, sColShift_apply, sColShift_apply, Fin.val_castSucc, Fin.val_castSucc,
      Fin.succ_castSucc, Fin.succ_castSucc, sCol_succ_castSucc, Fin.snoc_castSucc]

/-- Under `vecToPoly`, `sColShift μ n j` represents the monic scaled derivative
`(1 / (j + 1)) • (choleskyPoly μ (j + 1))'`. -/
@[simp, grind =]
theorem vecToPoly_sColShift (μ : ℕ → ℝ) {n : ℕ} (j : Fin (n + 1)) :
    vecToPoly (sColShift μ n j) =
      ((1 : ℝ) / ((j : ℝ) + 1)) • (choleskyPoly μ ((j : ℕ) + 1)).derivative := by
  rw [sColShift_def, vecToPoly_smul, vecToPoly_matrixN_mulVec, vecToPoly_sCol, Fin.val_succ,
    smul_eq_C_mul]

/-- The `(n + 1) × (n + 1)` unit-lower-triangular shifted Cholesky matrix `S_{n,1}` whose `j`-th
row (equivalently `j`-th column of `S_{n,1}ᵀ`) is `sColShift μ n j`. -/
def choleskySShift (μ : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (sColShift μ n)

theorem choleskySShift_def (μ : ℕ → ℝ) (n : ℕ) :
    choleskySShift μ n = Matrix.of (sColShift μ n) := rfl

@[simp, grind =]
theorem choleskySShift_apply (μ : ℕ → ℝ) (n : ℕ) (j i : Fin (n + 1)) :
    choleskySShift μ n j i = sColShift μ n j i := rfl

/-- The shifted Cholesky matrix `choleskySShift μ n` is unit lower triangular. -/
theorem isUnitLowerTriangular_choleskySShift (μ : ℕ → ℝ) (n : ℕ) :
    (choleskySShift μ n).IsUnitLowerTriangular :=
  ⟨fun _ _ hij ↦ sColShift_apply_of_lt μ n hij, fun j ↦ sColShift_apply_diag μ n j⟩

/-- The `j`-th shifted Cholesky diagonal pivot
`h_j^{(1)} = -((j + 1) * (j * a + d)) / (j + 1)^2 * h_{j+1}`. -/
def choleskyDiagShift (a d : ℝ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  -(((j : ℝ) + 1) * ((j : ℝ) * a + d)) / ((j : ℝ) + 1) ^ 2 * choleskyDiag μ (j + 1)

theorem choleskyDiagShift_def (a d : ℝ) (μ : ℕ → ℝ) (j : ℕ) :
    choleskyDiagShift a d μ j =
      -(((j : ℝ) + 1) * ((j : ℝ) * a + d)) / ((j : ℝ) + 1) ^ 2 * choleskyDiag μ (j + 1) := rfl

/-- Simplified form of `choleskyDiagShift` after cancelling `(j + 1)`. -/
theorem choleskyDiagShift_eq (a d : ℝ) (μ : ℕ → ℝ) (j : ℕ) :
    choleskyDiagShift a d μ j =
      -(((j : ℝ) * a + d) / ((j : ℝ) + 1)) * choleskyDiag μ (j + 1) := by
  rw [choleskyDiagShift_def]
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The shifted Cholesky diagonal pivot `choleskyDiagShift a d μ j` is nonzero whenever
`j * a + d ≠ 0` and `choleskyDiag μ (j + 1) ≠ 0`. -/
theorem choleskyDiagShift_ne_zero {a d : ℝ} {μ : ℕ → ℝ} {j : ℕ}
    (hnd : (j : ℝ) * a + d ≠ 0) (hh : choleskyDiag μ (j + 1) ≠ 0) :
    choleskyDiagShift a d μ j ≠ 0 := by
  rw [choleskyDiagShift_eq]
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hnd hj)) hh

/-! ### 3. Cholesky Factorization and Classicality of Shifted Sequences -/

/-- **Cholesky factorization of the shifted Hankel matrix `G_n^{(1)}`**: whenever every Hankel
matrix `hankelMat μ k` has nonzero determinant and `μ` satisfies the second-order moment recurrence
with parameters `(a, b, c, d, e)`, `(choleskySShift μ n, fun j ↦ choleskyDiagShift a d μ j)` is
the symmetric Cholesky factorization of
`Polynomial.hankelMatrix (Polynomial.momentFunctional (shiftSeq a b c μ)) (n + 1)`. -/
theorem isCholeskyFactorization_shiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    IsCholeskyFactorization
      (Polynomial.hankelMatrix (Polynomial.momentFunctional (shiftSeq a b c μ)) (n + 1))
      (choleskySShift μ n) (fun j : Fin (n + 1) ↦ choleskyDiagShift a d μ j) := by
  rw [isCholeskyFactorization_iff_mul]
  refine ⟨isUnitLowerTriangular_choleskySShift μ n,
    fun j ↦ choleskyDiagShift_ne_zero (hrec.2.1 j) (choleskyDiag_ne_zero_of_det hdet ((j : ℕ) + 1)),
    ?_⟩
  have hC : IsCholeskyFactorization (hankelMat μ (n + 1)) (choleskyS μ (n + 1))
      (fun j : Fin (n + 2) ↦ choleskyDiag μ j) := by
    simpa [hankelMat_def] using
      isCholeskyFactorization_choleskyS μ (n + 1) (fun k _ ↦ by
        simpa [hankelMat_def] using hdet k)
  ext j k
  rw [mul_mul_transpose_apply, ← hankelMat_def, Matrix.diagonal_apply]
  have hrowj : choleskySShift μ n j = sColShift μ n j := rfl
  have hrowk : choleskySShift μ n k = sColShift μ n k := rfl
  rw [hrowj, hrowk, sColShift_def, sColShift_def, smul_dotProduct, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    matrixN_transpose_mul_hankelMat_shiftSeq_mul_matrixN hrec n, Matrix.neg_mul,
    Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, matrixD_mulVec_sCol_of_isClassicalSeq hdet hrec (n + 1) j.succ,
    smul_dotProduct, smul_eq_mul]
  have horth := hC.columns_orthogonal.2 j.succ k.succ
  simp only [sCol_eq_row] at horth ⊢
  rw [horth]
  by_cases hjk : j = k
  · subst hjk
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    simp only [ite_true, Fin.val_succ, choleskyDiagShift_def]
    push_cast
    field_simp
    ring
  · have hne : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_inj.mp h)
    simp [hjk, hne]

/-- `hankelMat`-indexed variant of `isCholeskyFactorization_shiftSeq`. -/
theorem isCholeskyFactorization_hankelMat_shiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    IsCholeskyFactorization (hankelMat (shiftSeq a b c μ) n)
      (choleskySShift μ n) (fun j : Fin (n + 1) ↦ choleskyDiagShift a d μ j) := by
  simpa [hankelMat_def] using isCholeskyFactorization_shiftSeq hdet hrec n

/-- Every shifted Hankel matrix `hankelMat (shiftSeq a b c μ) n` has nonzero determinant whenever
`∀ k, (hankelMat μ k).det ≠ 0` and `SatisfiesMomentRecurrence μ a b c d e`. -/
theorem det_hankelMat_shiftSeq_ne_zero {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    (hankelMat (shiftSeq a b c μ) n).det ≠ 0 :=
  (isCholeskyFactorization_hankelMat_shiftSeq hdet hrec n).det_ne_zero

/-- Uniqueness identification of the Cholesky factor of `shiftSeq a b c μ`:
`choleskyS (shiftSeq a b c μ) n = choleskySShift μ n`. -/
theorem choleskyS_shiftSeq_eq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    choleskyS (shiftSeq a b c μ) n = choleskySShift μ n := by
  have h1 := isCholeskyFactorization_choleskyS (shiftSeq a b c μ) n
    (fun k _ ↦ by simpa [hankelMat_def] using det_hankelMat_shiftSeq_ne_zero hdet hrec k)
  have h2 := isCholeskyFactorization_shiftSeq hdet hrec n
  exact (h1.unique h2).1

/-- Uniqueness identification `sCol (shiftSeq a b c μ) n j = sColShift μ n j`. -/
theorem sCol_shiftSeq_eq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) (j : Fin (n + 1)) :
    sCol (shiftSeq a b c μ) n j = sColShift μ n j := by
  ext i; rw [sCol_apply, choleskyS_shiftSeq_eq hdet hrec n, choleskySShift_apply]

/-- Uniqueness identification `choleskyDiag (shiftSeq a b c μ) j = choleskyDiagShift a d μ j`. -/
theorem choleskyDiag_shiftSeq_eq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (j : ℕ) :
    choleskyDiag (shiftSeq a b c μ) j = choleskyDiagShift a d μ j := by
  have h1 := isCholeskyFactorization_choleskyS (shiftSeq a b c μ) j
    (fun k _ ↦ by simpa [hankelMat_def] using det_hankelMat_shiftSeq_ne_zero hdet hrec k)
  simpa using congrFun (h1.unique (isCholeskyFactorization_shiftSeq hdet hrec j)).2 (Fin.last j)

/-- **Inheritance of classicality by shifted sequences**: if `μ` is classical and satisfies the
second-order moment recurrence with `(a, b, c, d, e)`, then `shiftSeq a b c μ` is classical. -/
theorem isClassicalSeq_shiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hcls : IsClassicalSeq μ) (hrec : SatisfiesMomentRecurrence μ a b c d e) :
    IsClassicalSeq (shiftSeq a b c μ) := by
  have hdet' := det_hankelMat_shiftSeq_ne_zero hcls.2 hrec
  exact ⟨isPreClassicalSeq_shiftSeq hrec (by simpa [Matrix.det_unique] using hdet' 0), hdet'⟩

/-! ### 4. Hahn-Type Characterization of Classical Moment Sequences -/

private theorem choleskyPoly_one_eq (μ : ℕ → ℝ) :
    choleskyPoly μ 1 = X + C ((choleskyPoly μ 1).coeff 0) := by
  have hsum := Polynomial.as_sum_range_C_mul_X_pow' (choleskyPoly μ 1)
    (show (choleskyPoly μ 1).natDegree < 2 by rw [choleskyPoly_natDegree]; omega)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hlead : (choleskyPoly μ 1).coeff 1 = 1 := by
    simpa [Polynomial.leadingCoeff, choleskyPoly_natDegree] using
      (choleskyPoly_monic μ 1).leadingCoeff
  rwa [hlead, C_1, pow_zero, mul_one, pow_one, one_mul, add_comm] at hsum

/-- **Converse direction of the Hahn-type characterization**: if every Hankel matrix
`hankelMat μ n` has nonzero determinant, `|a| + |b| + |c| > 0`, and the shifted Cholesky columns
`sColShift μ n i` are pairwise orthogonal under `hankelForm (shiftSeq a b c μ) n`, then `μ` is a
classical sequence (in particular, the Pearson linear coefficient `d` and all `n * a + d` are
automatically nonzero). -/
theorem isClassicalSeq_of_sColShift_orthogonal {μ : ℕ → ℝ} {a b c : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) (hpos : |a| + |b| + |c| > 0)
    (horth : ∀ (n : ℕ) (i j : Fin (n + 1)), i ≠ j →
      hankelForm (shiftSeq a b c μ) n (sColShift μ n i) (sColShift μ n j) = 0) :
    IsClassicalSeq μ := by
  let u : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.momentFunctional μ
  let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
  have hQ : Polynomial.IsQuasiDefinite u := (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hP := isOrthogonalFamily_choleskyPoly μ hQ
  have hh1 : choleskyDiag μ 1 ≠ 0 := choleskyDiag_ne_zero_of_det hdet 1
  let d : ℝ := -(shiftSeq a b c μ 0) / choleskyDiag μ 1
  let e : ℝ := d * (choleskyPoly μ 1).coeff 0
  let ψ : ℝ[X] := C d * X + C e
  have hψ_eq : ψ = d • choleskyPoly μ 1 := by
    rw [choleskyPoly_one_eq, smul_add, smul_eq_C_mul, smul_eq_C_mul, ← C_mul]
  have hdist : distDeriv (mulLeft φ u) = mulLeft ψ u := by
    refine LinearMap.ext fun p ↦ ?_
    have hp : p ∈ Submodule.span ℝ (Set.range (choleskyPoly μ)) := by
      rw [isOrthogonalFamily_span_eq_top hP.1]; trivial
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun r x _ hx ↦ by rw [map_smul, map_smul, hx]) hp
    rintro _ ⟨m, rfl⟩
    cases m with
    | zero =>
      rw [distDeriv_apply, mulLeft_apply, mulLeft_apply, hψ_eq, smul_mul_assoc, map_smul,
        hP.1.apply_mul_eq_zero (show (1 : ℕ) ≠ 0 by omega), smul_zero, choleskyPoly_zero,
        Polynomial.derivative_one, mul_zero, map_zero, neg_zero]
    | succ m' =>
      cases m' with
      | zero =>
        have hderiv1 : (choleskyPoly μ 1).derivative = 1 := by
          rw [choleskyPoly_one_eq, Polynomial.derivative_add, Polynomial.derivative_X,
            Polynomial.derivative_C, add_zero]
        have huφ : u φ = shiftSeq a b c μ 0 := by
          simpa [u, φ, mulLeft_apply] using
            (DFunLike.congr_fun (momentFunctional_shiftSeq a b c μ) 1).symm
        rw [distDeriv_apply, mulLeft_apply, hderiv1, mul_one, huφ, mulLeft_apply, hψ_eq,
          smul_mul_assoc, map_smul, smul_eq_mul, hP.2 1 1]
        simp only [ite_true, d, div_mul_cancel₀ _ hh1]
      | succ k =>
        have horth_k := horth (k + 1) (Fin.last (k + 1)) 0 (fun h0 ↦ by
          have hv := congrArg Fin.val h0; simp at hv)
        rw [hankelForm_def, hankelMat_def, ← momentFunctional_vecToPoly_mul,
          momentFunctional_shiftSeq, mulLeft_apply, vecToPoly_sColShift, sColShift_zero,
          vecToPoly_single] at horth_k
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_last, smul_eq_C_mul] at horth_k
        have hzero : u (φ * (choleskyPoly μ (k + 2)).derivative) = 0 := by
          rw [show φ * (C (1 / (((k + 1 : ℕ) : ℝ) + 1)) * (choleskyPoly μ (k + 2)).derivative) =
              (1 / (((k + 1 : ℕ) : ℝ) + 1)) • (φ * (choleskyPoly μ (k + 2)).derivative) by
            rw [smul_eq_C_mul]; ring, map_smul, smul_eq_mul] at horth_k
          exact (mul_eq_zero.mp horth_k).resolve_left (by positivity)
        rw [distDeriv_apply, mulLeft_apply, hzero, neg_zero, mulLeft_apply, hψ_eq, smul_mul_assoc,
          map_smul, hP.1.apply_mul_eq_zero (by omega), smul_zero]
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [show ψ = 0 by rw [hψ_eq, hd0, zero_smul], mulLeft_zero] at hdist
    have hXm : ∀ m : ℕ, u (φ * X ^ m) = 0 := fun m ↦ by
      have h1 := DFunLike.congr_fun hdist (X ^ (m + 1))
      rw [distDeriv_apply, mulLeft_apply, LinearMap.zero_apply, Polynomial.derivative_X_pow_succ,
        ← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (by positivity)
    let v : Fin 3 → ℝ := ![c, b, a]
    have hv_poly : vecToPoly v = φ := by
      rw [vecToPoly_def, Fin.sum_univ_three]; simp [v, φ]; ring
    have hφ0 : φ ≠ 0 := quadratic_ne_zero_of_abs_pos hpos
    have hGv : (hankelMat μ 2).mulVec v = 0 := by
      ext i
      rw [Pi.zero_apply, show ((hankelMat μ 2).mulVec v) i =
          dotProduct (Pi.single i (1 : ℝ)) ((hankelMat μ 2).mulVec v) by
        simp [dotProduct, Pi.single_apply], hankelMat_def, ← momentFunctional_vecToPoly_mul,
        vecToPoly_single, hv_poly, mul_comm]
      exact hXm i
    have hinv : (hankelMat μ 2)⁻¹ * hankelMat μ 2 = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet 2))
    have hv0 : v = 0 := by
      rw [← Matrix.one_mulVec v, ← hinv, ← Matrix.mulVec_mulVec, hGv, Matrix.mulVec_zero]
    exact hφ0 (by rw [← hv_poly, hv0, vecToPoly_zero])
  have hpear : IsPearsonEquation u φ ψ :=
    ⟨quadratic_ne_zero_of_abs_pos hpos, natDegree_quadratic_le_two a b c,
      Polynomial.natDegree_eq_one.mpr ⟨d, hd_ne, e, rfl⟩, hdist⟩
  exact (isClassicalSeq_iff_isClassicalFunctional μ).mpr ⟨hQ, φ, ψ, hpear⟩

/-- **Hahn-type characterization of classical moment sequences**: assuming every Hankel matrix
`hankelMat μ n` has nonzero determinant, `μ` is classical if and only if there exist real
parameters `a, b, c` with `|a| + |b| + |c| > 0` such that the shifted Cholesky columns
`sColShift μ n j` form a nondegenerate orthogonal basis for `hankelForm (shiftSeq a b c μ) n`. -/
theorem isClassicalSeq_iff_sColShift_orthogonal {μ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
        (∀ (n : ℕ) (i j : Fin (n + 1)), i ≠ j →
          hankelForm (shiftSeq a b c μ) n (sColShift μ n i) (sColShift μ n j) = 0) ∧
        ∀ (n : ℕ) (j : Fin (n + 1)),
          hankelForm (shiftSeq a b c μ) n (sColShift μ n j) (sColShift μ n j) ≠ 0 := by
  constructor
  · intro hcls
    rcases hcls.1.2 with ⟨a, b, c, d, e, hrec⟩
    refine ⟨a, b, c, hrec.1, fun n i j hij ↦ ?_, fun n j ↦ ?_⟩
    · have hC := isCholeskyFactorization_hankelMat_shiftSeq hdet hrec n
      have horth : dotProduct (sColShift μ n i)
          ((hankelMat (shiftSeq a b c μ) n).mulVec (sColShift μ n j)) =
          if i = j then choleskyDiagShift a d μ i else 0 := hC.columns_orthogonal.2 i j
      rw [hankelForm_def, horth, ite_eq_right hij]
    · have hC := isCholeskyFactorization_hankelMat_shiftSeq hdet hrec n
      have horth : dotProduct (sColShift μ n j)
          ((hankelMat (shiftSeq a b c μ) n).mulVec (sColShift μ n j)) =
          if j = j then choleskyDiagShift a d μ j else 0 := hC.columns_orthogonal.2 j j
      rw [hankelForm_def, horth, ite_eq_left rfl]
      exact hC.diag_ne_zero j
  · rintro ⟨a, b, c, hpos, horth, _⟩
    exact isClassicalSeq_of_sColShift_orthogonal hdet hpos horth

/-- Weak-orthogonality variant of the Hahn-type characterization: pairwise orthogonality of
`sColShift μ n i` under `hankelForm (shiftSeq a b c μ) n` (without assuming nonvanishing diagonal
pairings) already characterizes classicality. -/
theorem isClassicalSeq_iff_exists_sColShift_orthogonal {μ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
        ∀ (n : ℕ) (i j : Fin (n + 1)), i ≠ j →
          hankelForm (shiftSeq a b c μ) n (sColShift μ n i) (sColShift μ n j) = 0 := by
  constructor
  · intro hcls
    rcases (isClassicalSeq_iff_sColShift_orthogonal hdet).mp hcls with ⟨a, b, c, hpos, horth, _⟩
    exact ⟨a, b, c, hpos, horth⟩
  · rintro ⟨a, b, c, hpos, horth⟩
    exact isClassicalSeq_of_sColShift_orthogonal hdet hpos horth

/-! ### 5. Higher-Order Hahn-Type Characterization and Classical Derivative MOPS -/

/-- The `k`-th iterated shifted Cholesky vector `s_{n,j}^{(k)}` defined recursively by
`s_{n,j}^{(0)} = s_{n,j}` and `s_{n,j}^{(k+1)} = (1 / (j + 1)) • N_{n+1} *ᵥ s_{n+1, j+1}^{(k)}`. -/
def iterSColShift (μ : ℕ → ℝ) : (k n : ℕ) → Fin (n + 1) → Fin (n + 1) → ℝ
  | 0, n, j => sCol μ n j
  | k + 1, n, j =>
    ((1 : ℝ) / ((j : ℝ) + 1)) • (matrixN (n + 1)).mulVec (iterSColShift μ k (n + 1) j.succ)

theorem iterSColShift_def (μ : ℕ → ℝ) (k n : ℕ) (j : Fin (n + 1)) :
    iterSColShift μ k n j = match k with
      | 0 => sCol μ n j
      | m + 1 =>
        ((1 : ℝ) / ((j : ℝ) + 1)) • (matrixN (n + 1)).mulVec (iterSColShift μ m (n + 1) j.succ) :=
  match k with | 0 => rfl | _ + 1 => rfl

@[simp, grind =]
theorem iterSColShift_zero (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    iterSColShift μ 0 n j = sCol μ n j := rfl

@[simp, grind =]
theorem iterSColShift_succ (μ : ℕ → ℝ) (k n : ℕ) (j : Fin (n + 1)) :
    iterSColShift μ (k + 1) n j =
      ((1 : ℝ) / ((j : ℝ) + 1)) • (matrixN (n + 1)).mulVec (iterSColShift μ k (n + 1) j.succ) :=
  rfl

theorem iterSColShift_one (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    iterSColShift μ 1 n j = sColShift μ n j := rfl

private theorem iterSColShift_succ_apply (μ : ℕ → ℝ) (k n : ℕ) (j i : Fin (n + 1)) :
    iterSColShift μ (k + 1) n j i =
      (((i : ℝ) + 1) / ((j : ℝ) + 1)) * iterSColShift μ k (n + 1) j.succ i.succ := by
  rw [iterSColShift_succ, Pi.smul_apply, smul_eq_mul, matrixN_mulVec_apply]; ring

@[simp, grind =]
theorem iterSColShift_apply_diag (μ : ℕ → ℝ) (k n : ℕ) (j : Fin (n + 1)) :
    iterSColShift μ k n j j = 1 := by
  induction k generalizing n with
  | zero => exact sCol_apply_diag μ n j
  | succ k ih =>
    rw [iterSColShift_succ_apply, ih (n + 1) j.succ, mul_one]; exact div_self (by positivity)

theorem iterSColShift_apply_of_lt (μ : ℕ → ℝ) (k n : ℕ) {i j : Fin (n + 1)} (hij : j < i) :
    iterSColShift μ k n j i = 0 := by
  induction k generalizing n with
  | zero => exact sCol_apply_of_lt μ n hij
  | succ k ih => rw [iterSColShift_succ_apply, ih (n + 1) (Fin.succ_lt_succ_iff.mpr hij), mul_zero]

/-- Under `vecToPoly`, the `k`-th iterated shifted Cholesky vector `iterSColShift μ k n j`
represents the normalized `k`-th derivative `(1 / (j + 1)_k) • (choleskyPoly μ (j + k))^{(k)}`. -/
@[simp, grind =]
theorem vecToPoly_iterSColShift (μ : ℕ → ℝ) (k : ℕ) {n : ℕ} (j : Fin (n + 1)) :
    vecToPoly (iterSColShift μ k n j) =
      (1 / (((j : ℕ) + 1).ascFactorial k : ℝ)) •
        (Polynomial.derivative^[k] (choleskyPoly μ ((j : ℕ) + k))) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [iterSColShift_succ, vecToPoly_smul, vecToPoly_matrixN_mulVec, ih (n := n + 1) j.succ,
      Polynomial.derivative_smul, ← smul_eq_C_mul, smul_smul,
      ← Function.iterate_succ_apply' (f := Polynomial.derivative), Fin.val_succ,
      show (j : ℕ) + 1 + k = (j : ℕ) + (k + 1) by omega]
    congr 1
    have hascR : (((j : ℝ) + 1) * (((j : ℕ) + 1 + 1).ascFactorial k : ℝ)) =
        (((j : ℕ) + 1).ascFactorial (k + 1) : ℝ) := by
      exact_mod_cast (show ((j : ℕ) + 1) * ((j : ℕ) + 1 + 1).ascFactorial k =
        ((j : ℕ) + 1).ascFactorial (k + 1) by rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ])
    rw [← hascR]
    have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (((j : ℕ) + 1 + 1).ascFactorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos ((j : ℕ) + 1) k).ne'
    field_simp

/-- The `(n + 1) × (n + 1)` unit-lower-triangular iterated shifted Cholesky matrix `S_{n,k}` whose
`j`-th row is `iterSColShift μ k n j`. -/
def iterCholeskySShift (μ : ℕ → ℝ) (k n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (iterSColShift μ k n)

theorem iterCholeskySShift_def (μ : ℕ → ℝ) (k n : ℕ) :
    iterCholeskySShift μ k n = Matrix.of (iterSColShift μ k n) := rfl

@[simp, grind =]
theorem iterCholeskySShift_apply (μ : ℕ → ℝ) (k n : ℕ) (j i : Fin (n + 1)) :
    iterCholeskySShift μ k n j i = iterSColShift μ k n j i := rfl

theorem iterCholeskySShift_zero (μ : ℕ → ℝ) (n : ℕ) :
    iterCholeskySShift μ 0 n = choleskyS μ n := by
  ext j i; rw [iterCholeskySShift_apply, iterSColShift_zero, sCol_apply]

theorem iterCholeskySShift_one (μ : ℕ → ℝ) (n : ℕ) :
    iterCholeskySShift μ 1 n = choleskySShift μ n := rfl

/-- Every iterated shifted Cholesky matrix `iterCholeskySShift μ k n` is unit lower triangular. -/
theorem isUnitLowerTriangular_iterCholeskySShift (μ : ℕ → ℝ) (k n : ℕ) :
    (iterCholeskySShift μ k n).IsUnitLowerTriangular :=
  ⟨fun _ _ hij ↦ iterSColShift_apply_of_lt μ k n hij, fun j ↦ iterSColShift_apply_diag μ k n j⟩

/-- The `k`-th iterated shifted Cholesky diagonal pivot `h_j^{(k)}` defined recursively by
`h_j^{(0)} = choleskyDiag μ j` and
`h_j^{(k+1)} = -((j + 1) * (j * a + d + 2 k a)) / (j + 1)^2 * h_{j+1}^{(k)}`. -/
def iterCholeskyDiagShift (a d : ℝ) (μ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => choleskyDiag μ j
  | k + 1, j =>
    -(((j : ℝ) + 1) * ((j : ℝ) * a + (d + 2 * (k : ℝ) * a))) / ((j : ℝ) + 1) ^ 2 *
      iterCholeskyDiagShift a d μ k (j + 1)

theorem iterCholeskyDiagShift_def (a d : ℝ) (μ : ℕ → ℝ) (k j : ℕ) :
    iterCholeskyDiagShift a d μ k j = match k with
      | 0 => choleskyDiag μ j
      | m + 1 =>
        -(((j : ℝ) + 1) * ((j : ℝ) * a + (d + 2 * (m : ℝ) * a))) / ((j : ℝ) + 1) ^ 2 *
          iterCholeskyDiagShift a d μ m (j + 1) :=
  match k with | 0 => rfl | _ + 1 => rfl

@[simp, grind =]
theorem iterCholeskyDiagShift_zero (a d : ℝ) (μ : ℕ → ℝ) (j : ℕ) :
    iterCholeskyDiagShift a d μ 0 j = choleskyDiag μ j := rfl

@[simp, grind =]
theorem iterCholeskyDiagShift_succ (a d : ℝ) (μ : ℕ → ℝ) (k j : ℕ) :
    iterCholeskyDiagShift a d μ (k + 1) j =
      -(((j : ℝ) + 1) * ((j : ℝ) * a + (d + 2 * (k : ℝ) * a))) / ((j : ℝ) + 1) ^ 2 *
        iterCholeskyDiagShift a d μ k (j + 1) := rfl

theorem iterCholeskyDiagShift_one (a d : ℝ) (μ : ℕ → ℝ) (j : ℕ) :
    iterCholeskyDiagShift a d μ 1 j = choleskyDiagShift a d μ j := by
  simp [choleskyDiagShift_def]

/-- Closed-form Pochhammer-product expression for the `k`-th iterated shifted Cholesky pivot:
`h_j^{(k)} = (-1)^k * (∏_{i < k} λ_{j + k - i}^{(i)}) / ((j + 1)_k)^2 * h_{j + k}`, where
`λ_m^{(i)} = m * ((m - 1) * a + (d + 2 i a))`. -/
theorem iterCholeskyDiagShift_eq (a d : ℝ) (μ : ℕ → ℝ) (k j : ℕ) :
    iterCholeskyDiagShift a d μ k j =
      (-1 : ℝ) ^ k *
        (∏ i ∈ Finset.range k,
          (((j + k - i : ℕ) : ℝ) *
            ((((j + k - i : ℕ) : ℝ) - 1) * a + (d + 2 * (i : ℝ) * a)))) /
        (((j + 1).ascFactorial k : ℝ) ^ 2) * choleskyDiag μ (j + k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [iterCholeskyDiagShift_succ, ih (j + 1), Finset.prod_range_succ,
      show j + (k + 1) - k = j + 1 by omega, show j + 1 + k = j + (k + 1) by omega]
    have hascR : (((j : ℝ) + 1) * ((j + 2).ascFactorial k : ℝ)) =
        ((j + 1).ascFactorial (k + 1) : ℝ) := by
      exact_mod_cast (show (j + 1) * (j + 2).ascFactorial k = (j + 1).ascFactorial (k + 1) by
        rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ])
    rw [← hascR, mul_pow, show (((j + 1 : ℕ) : ℝ) - 1) = (j : ℝ) by push_cast; ring]
    have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((j + 2).ascFactorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos (j + 1) k).ne'
    push_cast; field_simp; ring

/-- Nonvanishing of `iterCholeskyDiagShift a d μ k j` whenever `n * a + d ≠ 0` for all `n` and
`choleskyDiag μ (j + k) ≠ 0`. -/
theorem iterCholeskyDiagShift_ne_zero {a d : ℝ} {μ : ℕ → ℝ}
    (hnd : ∀ n : ℕ, (n : ℝ) * a + d ≠ 0) {k j : ℕ} (hh : choleskyDiag μ (j + k) ≠ 0) :
    iterCholeskyDiagShift a d μ k j ≠ 0 := by
  induction k generalizing j with
  | zero => simpa using hh
  | succ k ih =>
    rw [iterCholeskyDiagShift_succ]
    have hlin : (j : ℝ) * a + (d + 2 * (k : ℝ) * a) ≠ 0 := by
      have h := hnd (j + 2 * k); push_cast at h
      rwa [show (j : ℝ) * a + (d + 2 * (k : ℝ) * a) = ((j : ℝ) + 2 * (k : ℝ)) * a + d by ring]
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hj hlin)) (pow_ne_zero 2 hj))
      (ih (by rwa [show j + 1 + k = j + (k + 1) by omega]))

private theorem iterShiftSeq_cholesky_induction {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k : ℕ) :
    (∀ n : ℕ, (hankelMat (iterShiftSeq a b c k μ) n).det ≠ 0) ∧
      (∀ (n : ℕ) (j : Fin (n + 1)), iterSColShift μ k n j = sCol (iterShiftSeq a b c k μ) n j) ∧
      (∀ j : ℕ, iterCholeskyDiagShift a d μ k j = choleskyDiag (iterShiftSeq a b c k μ) j) := by
  induction k with
  | zero => exact ⟨hdet, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨hdet_k, hsCol_k, hdiag_k⟩
    have hrec_k := satisfiesMomentRecurrence_iterShiftSeq hrec k
    refine ⟨fun n ↦ ?_, fun n j ↦ ?_, fun j ↦ ?_⟩
    · rw [iterShiftSeq_succ]; exact det_hankelMat_shiftSeq_ne_zero hdet_k hrec_k n
    · rw [iterShiftSeq_succ, sCol_shiftSeq_eq hdet_k hrec_k n j, sColShift_def, iterSColShift_succ,
        hsCol_k (n + 1) j.succ]
    · rw [iterShiftSeq_succ, choleskyDiag_shiftSeq_eq hdet_k hrec_k j, choleskyDiagShift_def,
        iterCholeskyDiagShift_succ, hdiag_k (j + 1)]

/-- Nonvanishing of `det (hankelMat (iterShiftSeq a b c k μ) n)` for classical recurrences. -/
theorem det_hankelMat_iterShiftSeq_ne_zero {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k n : ℕ) :
    (hankelMat (iterShiftSeq a b c k μ) n).det ≠ 0 :=
  (iterShiftSeq_cholesky_induction hdet hrec k).1 n

/-- Identification of `iterSColShift μ k n j` with `sCol (iterShiftSeq a b c k μ) n j`. -/
theorem iterSColShift_eq_sCol_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k n : ℕ) (j : Fin (n + 1)) :
    iterSColShift μ k n j = sCol (iterShiftSeq a b c k μ) n j :=
  (iterShiftSeq_cholesky_induction hdet hrec k).2.1 n j

/-- Identification of `iterCholeskyDiagShift a d μ k j` with `choleskyDiag` of `iterShiftSeq`. -/
theorem iterCholeskyDiagShift_eq_choleskyDiag_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k j : ℕ) :
    iterCholeskyDiagShift a d μ k j = choleskyDiag (iterShiftSeq a b c k μ) j :=
  (iterShiftSeq_cholesky_induction hdet hrec k).2.2 j

/-- Identification of `iterCholeskySShift μ k n` with `choleskyS (iterShiftSeq a b c k μ) n`. -/
theorem iterCholeskySShift_eq_choleskyS_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k n : ℕ) :
    iterCholeskySShift μ k n = choleskyS (iterShiftSeq a b c k μ) n := by
  ext j i
  rw [iterCholeskySShift_apply, iterSColShift_eq_sCol_iterShiftSeq hdet hrec k n j, sCol_apply]

/-- **Cholesky factorization of the `k`-th iterated shifted Hankel matrix `G_n^{(k)}`**: whenever
`∀ n, (hankelMat μ n).det ≠ 0` and `SatisfiesMomentRecurrence μ a b c d e`,
`(iterCholeskySShift μ k n, fun j ↦ iterCholeskyDiagShift a d μ k j)` is the symmetric Cholesky
factorization of
`Polynomial.hankelMatrix (Polynomial.momentFunctional (iterShiftSeq a b c k μ)) (n + 1)`. -/
theorem isCholeskyFactorization_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k n : ℕ) :
    IsCholeskyFactorization
      (Polynomial.hankelMatrix (Polynomial.momentFunctional (iterShiftSeq a b c k μ)) (n + 1))
      (iterCholeskySShift μ k n) (fun j : Fin (n + 1) ↦ iterCholeskyDiagShift a d μ k j) := by
  have hC := isCholeskyFactorization_choleskyS (iterShiftSeq a b c k μ) n
    (fun m _ ↦ by simpa [hankelMat_def] using det_hankelMat_iterShiftSeq_ne_zero hdet hrec k m)
  rw [iterCholeskySShift_eq_choleskyS_iterShiftSeq hdet hrec k n]
  rwa [show (fun j : Fin (n + 1) ↦ iterCholeskyDiagShift a d μ k j) =
      (fun j : Fin (n + 1) ↦ choleskyDiag (iterShiftSeq a b c k μ) j) from
    funext fun j ↦ iterCholeskyDiagShift_eq_choleskyDiag_iterShiftSeq hdet hrec k j]

/-- `hankelMat`-indexed variant of `isCholeskyFactorization_iterShiftSeq`. -/
theorem isCholeskyFactorization_hankelMat_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k n : ℕ) :
    IsCholeskyFactorization (hankelMat (iterShiftSeq a b c k μ) n)
      (iterCholeskySShift μ k n) (fun j : Fin (n + 1) ↦ iterCholeskyDiagShift a d μ k j) := by
  simpa [hankelMat_def] using isCholeskyFactorization_iterShiftSeq hdet hrec k n

/-- **Higher-order inheritance of classicality**: if `μ` is classical and satisfies the
second-order moment recurrence with `(a, b, c, d, e)`, then `iterShiftSeq a b c k μ` is
classical. -/
theorem isClassicalSeq_iterShiftSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hcls : IsClassicalSeq μ) (hrec : SatisfiesMomentRecurrence μ a b c d e) (k : ℕ) :
    IsClassicalSeq (iterShiftSeq a b c k μ) := by
  have hdet' := det_hankelMat_iterShiftSeq_ne_zero hcls.2 hrec k
  exact ⟨isPreClassicalSeq_iterShiftSeq hrec (by simpa [Matrix.det_unique] using hdet' 0), hdet'⟩

/-- **Higher-order Hahn-type orthogonality**:
`hankelForm (iterShiftSeq a b c k μ) n (iterSColShift μ k n j) (iterSColShift μ k n i) =
  if j = i then iterCholeskyDiagShift a d μ k j else 0`. -/
theorem hankelForm_iterShiftSeq_iterSColShift {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k n : ℕ) (j i : Fin (n + 1)) :
    hankelForm (iterShiftSeq a b c k μ) n (iterSColShift μ k n j) (iterSColShift μ k n i) =
      if j = i then iterCholeskyDiagShift a d μ k j else 0 := by
  rw [hankelForm_def]
  exact (isCholeskyFactorization_hankelMat_iterShiftSeq hdet hrec k n).columns_orthogonal.2 j i

/-- **Higher-order derivatives of classical MOPS**: for any quasi-definite moment functional
`u : ℝ[X] →ₗ[ℝ] ℝ` satisfying `IsPearsonEquation u φ ψ` with MOPS `P`, the normalized `k`-th
derivative sequence `Q k n = (1 / (n + 1)_k) • (Polynomial.derivative^[k] (P (n + k)))` is the
MOPS for `mulLeft (φ ^ k) u`, which satisfies
`IsPearsonEquation (mulLeft (φ ^ k) u) φ (ψ + k • φ')` and is therefore classical. -/
theorem isMonicOrthogonalFamily_iterDeriv_and_isClassicalFunctional
    {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hpear : IsPearsonEquation u φ ψ)
    (hP : IsMonicOrthogonalFamily u P) (k : ℕ) :
    IsMonicOrthogonalFamily (mulLeft (φ ^ k) u)
      (fun n ↦ (1 / ((n + 1).ascFactorial k : ℝ)) • (Polynomial.derivative^[k] (P (n + k)))) ∧
    IsPearsonEquation (mulLeft (φ ^ k) u) φ (ψ + (k : ℝ) • φ.derivative) ∧
    IsClassicalFunctional (mulLeft (φ ^ k) u) := by
  let μ : ℕ → ℝ := fun n ↦ u (X ^ n)
  have hu_eq : u = Polynomial.momentFunctional μ := Polynomial.eq_momentFunctional u
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) := hu_eq ▸ hu
  have hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0 := (isQuasiDefinite_momentFunctional_iff μ).mp hQ
  have hP_eq : P = choleskyPoly μ :=
    hP.unique (hu_eq.symm ▸ ⟨(isOrthogonalFamily_choleskyPoly μ hQ).1, choleskyPoly_monic μ⟩)
  let a := φ.coeff 2; let b := φ.coeff 1; let c := φ.coeff 0
  have hφeq : φ = C a * X ^ 2 + C b * X + C c := eq_quadratic_of_natDegree_le_two hpear.2.1
  obtain ⟨d, _, e, hψeq⟩ := Polynomial.natDegree_eq_one.mp hpear.2.2.1
  have hpear' : IsPearsonEquation (Polynomial.momentFunctional μ)
      (C a * X ^ 2 + C b * X + C c) (C d * X + C e) := by simpa [hu_eq, hφeq, hψeq] using hpear
  have hnd : ∀ n : ℕ, (n : ℝ) * a + d ≠ 0 := hpear'.scalar_nondeg_of_isQuasiDefinite hQ
  have hrec : SatisfiesMomentRecurrence μ a b c d e :=
    ⟨abs_pos_of_quadratic_ne_zero hpear'.1, hnd, momentRecurrence_of_distDeriv_eq hpear'.2.2.2⟩
  have hvk : mulLeft (φ ^ k) u = Polynomial.momentFunctional (iterShiftSeq a b c k μ) := by
    rw [momentFunctional_iterShiftSeq, ← hφeq, ← hu_eq]
  have hQk : Polynomial.IsQuasiDefinite (mulLeft (φ ^ k) u) := by
    rw [hvk, isQuasiDefinite_momentFunctional_iff]
    exact det_hankelMat_iterShiftSeq_ne_zero hdet hrec k
  have hQpoly : (fun n ↦ (1 / ((n + 1).ascFactorial k : ℝ)) •
      (Polynomial.derivative^[k] (P (n + k)))) = choleskyPoly (iterShiftSeq a b c k μ) :=
    funext fun n ↦ by
      rw [choleskyPoly_def, ← iterSColShift_eq_sCol_iterShiftSeq hdet hrec k n (Fin.last n),
        vecToPoly_iterSColShift, Fin.val_last, hP_eq]
  have hmops : IsMonicOrthogonalFamily (mulLeft (φ ^ k) u)
      (fun n ↦ (1 / ((n + 1).ascFactorial k : ℝ)) • (Polynomial.derivative^[k] (P (n + k)))) := by
    rw [hvk, hQpoly]
    exact ⟨(isOrthogonalFamily_choleskyPoly _ (hvk ▸ hQk)).1, choleskyPoly_monic _⟩
  have hφ' : φ.derivative = C (2 * a) * X + C b := by
    rw [hφeq, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_sq, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
      add_zero, mul_comm a 2]
  have hψk_eq : C (d + 2 * (k : ℝ) * a) * X + C (e + (k : ℝ) * b) =
      ψ + (k : ℝ) • φ.derivative := by
    rw [← hψeq, hφ', smul_add, smul_eq_C_mul, smul_eq_C_mul]; simp only [map_add, map_mul]; ring
  have hdk_ne : d + 2 * (k : ℝ) * a ≠ 0 := by
    have h2k := hnd (2 * k); push_cast at h2k
    rwa [show d + 2 * (k : ℝ) * a = 2 * (k : ℝ) * a + d by ring]
  have hpear_k : IsPearsonEquation (mulLeft (φ ^ k) u) φ (ψ + (k : ℝ) • φ.derivative) :=
    ⟨hpear.1, hpear.2.1,
      Polynomial.natDegree_eq_one.mpr ⟨d + 2 * (k : ℝ) * a, hdk_ne, e + (k : ℝ) * b, hψk_eq⟩,
      hpear.mulLeft_phi_pow k⟩
  exact ⟨hmops, hpear_k, ⟨hQk, φ, ψ + (k : ℝ) • φ.derivative, hpear_k⟩⟩

/-- Concrete intended-domain non-vacuity witness: every iterated shifted Chebyshev `U` sequence
`iterShiftSeq (-1) 0 1 k chebyshevUSeq` is classical. -/
theorem isClassicalSeq_iterShiftSeq_chebyshevUSeq (k : ℕ) :
    IsClassicalSeq (iterShiftSeq (-1) 0 1 k chebyshevUSeq) :=
  isClassicalSeq_iterShiftSeq isClassicalSeq_chebyshevUSeq
    satisfiesMomentRecurrence_chebyshevUSeq k

end OrthogonalPolynomial

end Papers.arxiv_2302_12035

end
